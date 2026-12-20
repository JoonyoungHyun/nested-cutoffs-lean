import NestedVerification.ModelProof
noncomputable section
namespace Nested
open Real Set Filter
set_option maxHeartbeats 1800000

def correction (k x : ℝ) := x/(k+1)+5*x^2/(4*(k+1)*(k+2))
def superM (k : ℕ) (u : ℝ) := u - correction k (X u)
def derivM (k x : ℝ) := 1-(1-x)/(k+1)-10*x*(1-x)/(4*(k+1)*(k+2))

lemma diffM (k : ℕ) (u : ℝ) : HasDerivAt (superM k) (derivM k (X u)) u := by
  have a : HasDerivAt X (1-X u) u := by
    convert (hasDerivAt_id' u).neg.exp.const_sub 1 using 1
    unfold X;ring
  have a2 : HasDerivAt (fun x => X x ^ 2) ((1-X u)*X u+X u*(1-X u)) u := by simpa only [pow_two] using a.mul a
  convert (hasDerivAt_id' u).sub ((a.div_const (k+1:ℝ)).add
    ((a2.const_mul 5).div_const (4*((k:ℝ)+1)*(k+2)))) using 1
  unfold derivM;ring

lemma super_bound {k x b : ℝ} (hk : 1 ≤ k) (hx : 0 ≤ x) (hb : b ≤ k/(k+1)) :
    b*(k*(correction k x-correction (k+1) x)+1) ≤ derivM k x := by
  have hp : 0 < k := by linarith
  have e : correction k x - correction (k+1) x =
      x/((k+1)*(k+2))+5*x^2/(2*(k+1)*(k+2)*(k+3)) := by
    unfold correction;field_simp;ring
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_right hb (by positivity))
  apply sub_nonneg.mp
  have r : derivM k x - k/(k+1)*(k*(x/((k+1)*(k+2))+5*x^2/(2*(k+1)*(k+2)*(k+3)))+1) =
      (k-1)*x/(2*(k+1)^2*(k+2))+5*(4*k+3)*x^2/(2*(k+1)^2*(k+2)*(k+3)) := by
    unfold derivM;field_simp;ring
  rw [r]
  have := sub_nonneg.mpr hk
  positivity

lemma classic : Params 1 0 := ⟨by norm_num,le_rfl,by norm_num⟩
abbrev mOne (k : ℕ) (t : ℝ) := value 1 0 false k t/surv 1 0 k t
abbrev vOne (k : ℕ) (t : ℝ) := value 1 0 true k t/surv 1 0 k t

lemma upperOne (U : ℝ) (hu : 0 ≤ U) (j : ℕ) (hj : 1 ≤ j) :
    mOne j U ≤ superM j U := by
  have m : Next 1 (coef 1 0) mOne := classic.model.next
  have b (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : 0 ≤ t) :
      coef 1 0 k t ∈ Icc (0:ℝ) 1 := ⟨(classic.bunit k hk ht).1.le,(classic.bunit k hk ht).2⟩
  apply sub_nonpos.mp
  refine linear (f:=fun k t => mOne k t-superM k t)
    (g:=fun k t => coef 1 0 k t*(k*(mOne (k+1) t-mOne k t)+1)-derivM k (X t))
    U hu ?_ ?_ (fun k hk t ht => (m.ode k hk t ht).sub (diffM _ _)) b ?_ j hj
  · intro T hT
    obtain ⟨D,e⟩ := m.bd T hT
    refine ⟨D+6,?_⟩
    intro k hk t ht
    have x : 0 ≤ X t := by simpa [X] using X_mono.monotone ht.1
    have y : X t ≤ 1 := sub_le_self _ (exp_pos _).le
    have a : X t/((k:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have f : 5*X t^2/(4*((k:ℝ)+1)*(k+2)) ≤ 5 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(pow_le_one₀ x y : X t ^ 2 ≤ 1), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    dsimp only [superM,correction]
    linarith only [e k hk t ht,a,f,ht.1]
  · intro k hk
    simp [m.zero k hk,superM,correction,X]
  intro k hk t ht
  have x : 0 ≤ X t := by simpa [X] using X_mono.monotone ht.1
  have r := super_bound (by exact_mod_cast hk : (1:ℝ) ≤ k) x
    (show coef 1 0 k t ≤ k/((k:ℝ)+1) by simpa using (classic.bpos k hk ht.1).2)
  dsimp only [superM]
  push_cast
  linarith only [r]

theorem tenth_proved (u : ℝ) (hu : 0 ≤ u) (e : vOne 10 u = 1) :
    0.654 < X u := by
  let t := -log (1-327/500)
  have ht : 0 ≤ t := neg_nonneg.mpr (log_nonpos (by norm_num) (by norm_num))
  have hx : X t = 327/500 := by unfold X t;rw [neg_neg,exp_log (by norm_num)];ring
  have s := classic.model.system
  have a := s.gain classic.model.localBound classic.model.next 10 (by norm_num) t ht
  change _ ∧ vOne 10 t - mOne 10 t ≤ _ at a
  have r : vOne 10 t < 1 := by
    have g := a.2
    have v := upperOne t ht 10 (by norm_num)
    unfold superM correction at v
    rw [hx] at v
    norm_num at v
    by_cases h : t ≤ 1
    · rw [H,one_mul,if_pos h] at g; rw [sub_self] at g; exact (sub_nonpos.mp g).trans_lt (v.trans_lt (sub_lt_self _ (by norm_num) |>.trans_le h))
    have f : H 1 t = 1/(exp 1*(1-327/500)) := by
      unfold X at hx
      have z : exp (-t) = 1-327/500 := by linarith
      rw [H,one_mul,if_neg h,←z,←Real.exp_add,show 1 + -t = -(t-1) by ring,Real.exp_neg,one_div,inv_inv]
    rw [f,one_mul] at g
    have l := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.718*(1-327/500))
      (mul_le_mul_of_nonneg_right eLower.le (by norm_num : (0:ℝ) ≤ 1-327/500))
    linarith only [l,v,g]
  rw [show (0.654:ℝ)=327/500 by norm_num,←hx]
  apply X_mono.lt_iff_lt.mpr
  apply lt_of_not_ge
  intro h
  have l : vOne 10 u ≤ vOne 10 t := (s.increasing 10 (by norm_num)).monotoneOn hu ht h
  exact (not_lt_of_ge (e ▸ l)) r

#print axioms tenth_proved
end Nested
