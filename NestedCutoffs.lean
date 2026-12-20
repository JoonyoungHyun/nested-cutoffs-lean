import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Nested
open Set Real Filter
open scoped Topology
set_option maxHeartbeats 800000

abbrev Family := ℕ → ℝ → ℝ
def rhs (θ : ℝ) (b R : Family) (k : ℕ) (u : ℝ) :=
  b k u * (k * (R (k+1) u - R k u) + θ * max 1 (R (k+1) u))

structure System (θ : ℝ) (b R : Family) : Prop where
  theta : 0 < θ
  zero : ∀ k, 1 ≤ k → R k 0 = 0
  ode : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → HasDerivAt (R k) (rhs θ b R k u) u
  coeff : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    0 < b k u ∧ b k u < b (k+1) u ∧ b k u ≤ 1
  compact : ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U,
    R k u - R (k+1) u ≤ C ∧ (k : ℝ)*(1-b k u) ≤ C

-- Infinite comparison by a growing barrier, with no terminal condition at infinity.
theorem fence (f g : Family) (U C A : ℝ) (hu : 0 ≤ U) (ha : 0 ≤ A)
    (init : ∀ k, 1 ≤ k → f k 0 ≤ 0)
    (bd : ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U, f k u ≤ C)
    (diff : ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U, HasDerivAt (f k) (g k u) u)
    (contact : ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U, ∀ z : ℝ, 0 < z →
      f k u = k*z → f (k+1) u ≤ ((k : ℝ)+1)*z → g k u < k*z*A)
    (j : ℕ) (hj : 1 ≤ j) : f j U ≤ 0 := by
  by_contra! h
  have jp : 0 < (j : ℝ) := by exact_mod_cast hj
  let ε := f j U / (2*j*exp (A*U))
  have ep : 0 < ε := by unfold ε; positivity
  let Z := fun u => ε * exp (A*u)
  have zp (u) : 0 < Z u := by unfold Z; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  let P := fun k : ℕ => ∀ u ∈ Icc 0 U, f k u ≤ k * Z u
  have top : P (n+j) := by
    intro u hmem
    have hz : ε ≤ Z u := le_mul_of_one_le_right ep.le
      (Real.one_le_exp (mul_nonneg ha hmem.1))
    refine (bd _ (by omega) u hmem).trans ?_
    push_cast
    exact ((div_lt_iff₀ ep).mp hn).le.trans
      (mul_le_mul (by simp) hz ep.le (by positivity))
  have step (k : ℕ) (_ : k < n+j) (jk : j ≤ k) (ih : P (k+1)) : P k := by
    have hk := hj.trans jk
    have d := diff k hk
    have db (u : ℝ) : HasDerivAt (fun t => (k : ℝ)*Z t) (k*Z u*A) u := by
      have e := (((hasDerivAt_id' u).const_mul A).exp.const_mul ε).const_mul (k : ℝ)
      convert e using 1
      unfold Z
      ring
    intro u mem
    refine image_le_of_deriv_right_lt_deriv_boundary (B := fun t => (k : ℝ)*Z t) (B' := fun t => k*Z t*A) (f := f k) (f' := g k) (a := 0) (b := U)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      ((init k hk).trans (mul_nonneg (Nat.cast_nonneg k) (zp 0).le)) db ?_ mem
    intro x hx he
    have m := Ico_subset_Icc_self hx
    exact contact k hk x m _ (zp x) he (by simpa using ih x m)
  have fin := Nat.decreasingInduction' (P := P) step (Nat.le_add_left j n) top U ⟨hu,le_rfl⟩
  have eq : (j : ℝ)*Z U = f j U / 2 := by
    unfold Z ε
    field_simp; ring
  linarith


variable {θ : ℝ} {b R : Family}

lemma drift {a c k x y w z C : ℝ} (ht : 0 < θ) (hk : 1 ≤ k)
    (ha : 0 < a) (hac : a < c) (hc : c ≤ 1) (hC : k*(1-a) ≤ C)
    (hz : 0 < z) (eq : x-y = k*z) (le : y-w ≤ (k+1)*z) :
    a*(k*(y-x)+θ*max 1 y) - c*((k+1)*(w-y)+θ*max 1 w) <
      k*z*(C+4+2*θ) := by
  have kp : 0 < k := by linarith
  have cp := ha.trans hac
  have hmax : max 1 y ≤ max 1 w + (k+1)*z :=
    max_le (by linarith [le_max_left (1:ℝ) w, show 0 < (k+1)*z by positivity])
      (by linarith [le_max_right (1:ℝ) w])
  have p := mul_le_mul_of_nonneg_left le (show 0 ≤ c*(k+1) by positivity)
  have q := mul_le_mul_of_nonneg_left hmax (show 0 ≤ c*θ by positivity)
  have r := mul_le_mul_of_nonneg_right hac.le
    (show 0 ≤ θ*max 1 y from mul_nonneg ht.le (le_trans zero_le_one (le_max_left _ _)))
  have s := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ (k+1)*(k+1)*z+θ*(k+1)*z by positivity)
  have t := mul_le_mul_of_nonneg_right hC (show 0 ≤ k*z by positivity)
  have v := mul_le_mul_of_nonneg_right hk (show 0 ≤ (1+θ)*z by positivity)
  rw [show y-x = -(k*z) by linarith]
  linarith only [p,q,r,s,t,v,show 0 < k*z by positivity]

namespace System
variable (s : System θ b R)
include s

theorem weak (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hu : 0 ≤ U) : R j U ≤ R (j+1) U := by
  obtain ⟨C,hC,bd⟩ := s.compact U hu
  have ht := s.theta
  apply sub_nonpos.mp
  refine fence (fun k u => R k u - R (k+1) u)
    (fun k u => rhs θ b R k u - rhs θ b R (k+1) u) U C (C+4+2*θ) hu
    (by positivity) ?_ (fun k hk u h => (bd k hk u h).1) ?_ ?_ j hj
  · intro k hk
    simp [s.zero k hk,s.zero (k+1) (by omega)]
  · intro k hk u h
    exact (s.ode k hk u h.1).sub (s.ode (k+1) (by omega) u h.1)
  · intro k hk u h z hz he hl
    obtain ⟨a,c,_⟩ := s.coeff k hk u h.1
    simp only [rhs,Nat.cast_add,Nat.cast_one]
    exact drift ht (by exact_mod_cast hk) a c (s.coeff (k+1) (by omega) u h.1).2.2
      (bd k hk u h).2 hz he hl

theorem strict (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 < u) : R k u < R (k+1) u := by
  refine (s.weak k hk u hu.le).lt_of_ne ?_
  intro he
  have hn : 1 ≤ k+1 := by omega
  have loc : IsLocalMax (fun t => R k t - R (k+1) t) u := by
    filter_upwards [lt_mem_nhds hu] with t ht
    change R k t - R (k+1) t ≤ R k u - R (k+1) u
    rw [he,sub_self]
    exact sub_nonpos.mpr (s.weak k hk t (le_of_lt ht))
  have e := loc.deriv_eq_zero
  rw [((s.ode k hk u hu.le).sub (s.ode (k+1) hn u hu.le)).deriv] at e
  have ord := s.weak (k+1) hn u hu.le
  obtain ⟨a,c,_⟩ := s.coeff k hk u hu.le
  have ht := s.theta
  have h1 := mul_lt_mul_of_pos_right c
    (mul_pos ht (lt_of_lt_of_le zero_lt_one (le_max_left 1 (R (k+1) u))))
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (max_le_max (le_refl (1:ℝ)) ord) ht.le) (a.trans c).le
  have h3 := mul_nonneg (a.trans c).le
    (mul_nonneg (Nat.cast_nonneg (k+1) (α := ℝ)) (sub_nonneg.mpr ord))
  unfold rhs at e
  rw [he] at e
  linarith only [h1,h2,h3,e]

theorem increasing (k : ℕ) (hk : 1 ≤ k) : StrictMonoOn (R k) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun u hu => (s.ode k hk u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  have h : 0 ≤ u := interior_subset hu
  rw [(s.ode k hk u h).deriv]
  exact mul_pos (s.coeff k hk u h).1 (add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (s.weak k hk u h)))
    (mul_pos s.theta (zero_lt_one.trans_le (le_max_left _ _))))



end System

def X (u : ℝ) := 1 - exp (-u)
theorem X_mono : StrictMono X := by
  intro u v huv
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg huv)) 1

structure Roots (R : Family) (r : ℕ → ℝ) : Prop where
  pos : ∀ k, 1 ≤ k → 0 < r k
  eq : ∀ k, 1 ≤ k → R k (r k) = 1

namespace System
variable (s : System θ b R)
include s

theorem roots (high : ∀ k, 1 ≤ k → ∃ u : ℝ, 0 ≤ u ∧ 1 ≤ R k u) :
    ∃ r, Roots R r := by
  have ex (k : ℕ) : ∃ u : ℝ, 1 ≤ k → 0 < u ∧ R k u = 1 := by
    by_cases hk : 1 ≤ k
    · obtain ⟨U,hU,h⟩ := high k hk
      have hc : ContinuousOn (R k) (Icc 0 U) :=
        fun u hu => (s.ode k hk u hu.1).continuousAt.continuousWithinAt
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc hU hc
        (show (1:ℝ) ∈ Icc (R k 0) (R k U) from ⟨by rw [s.zero k hk]; norm_num,h⟩)
      refine ⟨u,fun _ => ⟨hu.1.lt_of_ne ?_,he⟩⟩
      intro e
      subst u
      linarith [s.zero k hk]
    · exact ⟨0,fun h => False.elim (hk h)⟩
  choose r hr using ex
  exact ⟨r,fun k hk => (hr k hk).1,fun k hk => (hr k hk).2⟩

variable {r : ℕ → ℝ} (hr : Roots R r)
include hr

theorem decision (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    (R k u < 1 ↔ X u < X (r k)) ∧ (R k u = 1 ↔ u = r k) ∧
    (1 < R k u ↔ X (r k) < X u) := by
  have a := s.increasing k hk
  have m : r k ∈ Ici 0 := (hr.pos k hk).le
  have n : u ∈ Ici 0 := hu
  rw [← hr.eq k hk,a.lt_iff_lt n m,a.lt_iff_lt m n,
    X_mono.lt_iff_lt,X_mono.lt_iff_lt]
  exact ⟨Iff.rfl,⟨a.injOn n m,fun e => congrArg _ e⟩,Iff.rfl⟩

theorem nested (k : ℕ) (hk : 1 ≤ k) :
    X (r (k+1)) < X (r k) ∧ X (r k) < 1 := by
  have h := s.strict k hk _ (hr.pos k hk)
  rw [hr.eq k hk] at h
  exact ⟨(s.decision hr (k+1) (by omega) _ (hr.pos k hk).le).2.2.mp h,
    sub_lt_self _ (exp_pos _)⟩

omit hr in
theorem lower (k : ℕ) (hk : 1 ≤ k) (U C : ℝ) (hu : 0 ≤ U)
    (bd : ∀ u ∈ Icc 0 U, (k : ℝ)*(1-b k u) ≤ C) :
    θ*(k-C)*U ≤ (k:ℝ)*R k U := by
  let f := fun u => (k:ℝ)*R k u - θ*(k-C)*u
  have d (u : ℝ) (h : u ∈ Icc 0 U) :
      HasDerivAt f (k*rhs θ b R k u - θ*(k-C)) u := by
    simpa [f] using ((s.ode k hk u h.1).const_mul (k:ℝ)).sub
      ((hasDerivAt_id' u).const_mul (θ*(k-C)))
  have mono : MonotoneOn f (Icc 0 U) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x h => (d x h).continuousAt.continuousWithinAt)
      (fun x h => (d x (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h : x ∈ Icc 0 U := interior_subset hx
    rw [(d x h).deriv]
    have ht := s.theta
    have hb := (s.coeff k hk x h.1).1
    have t : θ ≤ (k:ℝ)*(R (k+1) x-R k x)+θ*max 1 (R (k+1) x) :=
      le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (s.weak k hk x h.1)))
        (le_mul_of_one_le_right ht.le (le_max_left _ _))
    unfold rhs
    linarith only [mul_le_mul_of_nonneg_left (bd x h) ht.le,
      mul_le_mul_of_nonneg_left t (show 0 ≤ (k:ℝ)*b k x by positivity)]
  have h := mono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  simpa [f,s.zero k hk,sub_nonneg] using h
end System

theorem calendar {q t γ : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    q*(1-t) ≤ γ ↔ max 0 (1-γ/q) ≤ t := by
  rw [max_le_iff, and_iff_right ht, sub_le_comm, le_div_iff₀ hq,mul_comm]

theorem decimalCheck :
    (1:ℝ)/(2.718*(1-327/500)) -
    ((327/500)/11 + 3*(327/500)^2/(2*66)) /
    (1+(327/500)/11+(327/500)^2/(66*(1-327/500))) < 0.9992 := by norm_num


def H (θ u : ℝ) := if θ*u ≤ 1 then θ*u else exp (θ*u-1)
lemma Hzero : H θ 0 = 0 := by simp [H]
lemma Hge (u : ℝ) : θ*u ≤ H θ u := by
  unfold H
  split
  · exact le_rfl
  · linarith [Real.add_one_le_exp (θ*u-1)]

lemma Hdiff (u : ℝ) : HasDerivAt (H θ) (θ*max 1 (H θ u)) u := by
  have d := (hasDerivAt_id' u).const_mul θ
  rw [mul_one] at d
  have e := (d.sub_const 1).exp
  have ct : Continuous (fun t : ℝ => θ*t) := continuous_const.mul continuous_id
  rcases lt_trichotomy (θ*u) 1 with h|h|h
  · rw [show H θ u = θ*u by simp [H,h.le],max_eq_left h.le,mul_one]
    apply d.congr_of_eventuallyEq
    filter_upwards [ct.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact if_pos (le_of_lt ht)
  · have hu : H θ u = 1 := by simp [H,h]
    rw [hu,max_self,mul_one]
    have de : HasDerivAt (fun t => exp (θ*t-1)) θ u := by simpa [h] using e
    let S := {t : ℝ | θ*t ≤ 1}
    have l : HasDerivWithinAt (H θ) θ S u :=
      d.hasDerivWithinAt.congr (fun _ ht => if_pos ht) (if_pos h.le)
    have r : HasDerivWithinAt (H θ) θ Sᶜ u :=
      de.hasDerivWithinAt.congr (fun _ ht => if_neg ht) (by simp [hu,h])
    simpa using l.union r
  · rw [max_eq_right (h.le.trans (Hge u)),show H θ u = exp (θ*u-1) from if_neg (not_le_of_gt h),
      mul_comm θ]
    apply e.congr_of_eventuallyEq
    filter_upwards [ct.continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact if_neg (not_le_of_gt ht)

def BoundedAbove (R : Family) :=
  ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U, R k u ≤ C

-- Linear comparison, also used to remove the infinite boundary in the option gain.
theorem linear {f g b : Family} (U : ℝ) (hu : 0 ≤ U) (bd : BoundedAbove f)
    (init : ∀ k, 1 ≤ k → f k 0 ≤ 0)
    (diff : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → HasDerivAt (f k) (g k u) u)
    (coef : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → b k u ∈ Icc 0 1)
    (ineq : ∀ k, 1 ≤ k → ∀ u ∈ Icc 0 U,
      g k u ≤ k*b k u*(f (k+1) u-f k u)) (j : ℕ) (hj : 1 ≤ j) : f j U ≤ 0 := by
  obtain ⟨C,hC⟩ := bd U hu
  refine fence f g U C 2 hu (by norm_num) init hC (fun k hk u h => diff k hk u h.1) ?_ j hj
  intro k hk u h z hz he hl
  have cm := coef k hk u h.1
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have t : f (k+1) u-f k u ≤ z := by linarith
  have p := mul_le_mul_of_nonneg_left t (mul_nonneg kp.le cm.1)
  have q := mul_le_mul_of_nonneg_left cm.2 (mul_pos kp hz).le
  linarith only [ineq k hk u h,p,q,mul_pos kp hz]

namespace System
variable (s : System θ b R)
include s
theorem upper (bd : BoundedAbove R) (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hu : 0 ≤ U) :
    R j U ≤ H θ U := by
  obtain ⟨C,hC⟩ := bd U hu
  have ht := s.theta
  apply sub_nonpos.mp
  refine fence (fun k u => R k u-H θ u)
    (fun k u => rhs θ b R k u-θ*max 1 (H θ u)) U C (2+2*θ) hu
    (by positivity) ?_ ?_ (fun k hk u h => (s.ode k hk u h.1).sub (Hdiff _)) ?_ j hj
  · intro k hk
    simp [s.zero k hk,Hzero]
  · intro k hk u h
    exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (hC k hk u h)
      ((mul_nonneg ht.le h.1).trans (Hge _)))
  · intro k hk u h z hz eq le
    dsimp only at eq le ⊢
    obtain ⟨a,_,c⟩ := s.coeff k hk u h.1
    have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
    have d : R (k+1) u-R k u ≤ z := by linarith
    have m : max 1 (R (k+1) u) ≤ max 1 (H θ u) + ((k:ℝ)+1)*z :=
      max_le (by linarith [le_max_left (1:ℝ) (H θ u),show 0 < ((k:ℝ)+1)*z by positivity])
        (by linarith [le_max_right (1:ℝ) (H θ u)])
    have p : rhs θ b R k u ≤ (k:ℝ)*z+θ*(max 1 (H θ u)+((k:ℝ)+1)*z) :=
      mul_le_of_le_one_left (show 0 ≤ (k:ℝ)*z+θ*(max 1 (H θ u)+((k:ℝ)+1)*z) by positivity) c
        |>.trans' (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left m ht.le)) a.le)
    linarith only [p,mul_le_mul_of_nonneg_right kp (mul_pos ht hz).le,
      show 0 < (k:ℝ)*z by positivity]
end System


structure Next (θ : ℝ) (b M : Family) : Prop where
  zero : ∀ k, 1 ≤ k → M k 0 = 0
  nn : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → 0 ≤ M k u
  bd : BoundedAbove M
  ode : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    HasDerivAt (M k) (b k u * (k*(M (k+1) u-M k u)+θ)) u

namespace System
variable {M : Family} (s : System θ b R) (bd : BoundedAbove R) (m : Next θ b M)
include s bd m
theorem gain (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hu : 0 ≤ U) :
    0 ≤ R j U-M j U ∧ R j U-M j U ≤ H θ U-θ*U := by
  have c : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → b k u ∈ Icc 0 1 :=
    fun k hk u h => ⟨(s.coeff k hk u h).1.le,(s.coeff k hk u h).2.2⟩
  have ht := s.theta
  constructor
  · rw [sub_nonneg,← sub_nonpos]
    refine linear (f := fun k u => M k u-R k u)
      (g := fun k u => b k u*(k*(M (k+1) u-M k u)+θ)-rhs θ b R k u) U hu ?_ ?_
      (fun k hk u h => (m.ode k hk u h).sub (s.ode k hk u h)) c ?_ j hj
    · intro T hT
      obtain ⟨C,hC⟩ := m.bd T hT
      refine ⟨C,fun k hk u h => sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg (hC k hk u h) ?_)⟩
      rw [← s.zero k hk]
      exact (s.increasing k hk).monotoneOn (left_mem_Ici) h.1 h.1
    · intro k hk
      simp [s.zero k hk,m.zero k hk]
    · intro k hk u mem
      have h := mem.1
      dsimp only
      unfold rhs
      linarith only [mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) (R (k+1) u))
        (mul_nonneg (c k hk u h).1 ht.le)]
  · apply sub_nonpos.mp
    refine linear (f := fun k u => R k u-M k u-(H θ u-θ*u))
      (g := fun k u => rhs θ b R k u-b k u*(k*(M (k+1) u-M k u)+θ)-(θ*max 1 (H θ u)-θ))
      U hu ?_ ?_ ?_ c ?_ j hj
    · intro T hT
      obtain ⟨C,hC⟩ := bd T hT
      exact ⟨C,fun k hk u h => by dsimp only; linarith only [hC k hk u h,m.nn k hk u h.1,Hge (θ := θ) u]⟩
    · intro k hk
      simp [s.zero k hk,m.zero k hk,Hzero]
    · intro k hk u h
      simpa using ((s.ode k hk u h).sub (m.ode k hk u h)).sub
        ((Hdiff (θ := θ) u).sub ((hasDerivAt_id' u).const_mul θ))
    · intro k hk u mem
      have h := mem.1
      have a := max_le_max (le_refl (1:ℝ)) (s.upper bd (k+1) (by omega) u h)
      have e := mul_le_of_le_one_left (sub_nonneg.mpr (le_max_left (1:ℝ) (R (k+1) u)))
        (c k hk u h).2
      dsimp only
      unfold rhs
      linarith only [mul_le_mul_of_nonneg_left e ht.le,mul_le_mul_of_nonneg_left a ht.le]
end System



namespace System
variable {r : ℕ → ℝ} (s : System θ b R) (bd : BoundedAbove R) (hr : Roots R r)
include s bd hr

theorem above (k : ℕ) (hk : 1 ≤ k) : 1/θ < r k := by
  have a := s.strict k hk _ (hr.pos k hk)
  rw [hr.eq k hk] at a
  have v := a.trans_le (s.upper bd _ (by omega) _ (hr.pos k hk).le)
  rw [div_lt_iff₀ s.theta,mul_comm]
  by_contra! h
  simp [H,h] at v
  linarith

omit bd in
theorem cap (k : ℕ) (hk : 1 ≤ k) : r k ≤ r 1 := by
  induction k,hk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (X_mono.lt_iff_lt.mp (s.nested hr k hk).1).le.trans ih

omit bd in
theorem rate : ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k → (k:ℝ)*(r k-1/θ) ≤ D := by
  have a := hr.pos 1 le_rfl
  obtain ⟨C,hC,lim⟩ := s.compact (r 1) a.le
  refine ⟨C*r 1,mul_nonneg hC a.le,?_⟩
  intro k hk
  have h := s.lower k hk (r k) C (hr.pos k hk).le
    (fun u hu => (lim k hk u ⟨hu.1,hu.2.trans (s.cap hr k hk)⟩).2)
  rw [hr.eq k hk,mul_one] at h
  apply le_of_mul_le_mul_left _ s.theta
  have t : θ*(1/θ) = 1 := by field_simp [s.theta.ne']
  linarith only [h,show (k:ℝ)*(θ*(1/θ)) = k*1 by rw [t],
    mul_le_mul_of_nonneg_left (s.cap hr k hk) (mul_nonneg s.theta.le hC)]

theorem limit : Tendsto (fun k => X (r k)) atTop (𝓝 (X (1/θ))) := by
  have ct : Continuous X := continuous_const.sub (continuous_id.neg.rexp)
  apply ct.continuousAt.tendsto.comp
  obtain ⟨D,_,h⟩ := s.rate hr
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (D/ε))] with k hk ha
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (s.above bd hr k hk))]
  exact lt_of_mul_lt_mul_left ((h k hk).trans_lt ((div_lt_iff₀ he).mp ha))
    (Nat.cast_nonneg k)

end System

lemma xTaylor {u v : ℝ} (hv : 0 ≤ v) (h : v ≤ u) (d : u-v ≤ 1) :
    0 ≤ X u-X v ∧ X u-X v ≤ u-v ∧
    |X u-X v-exp (-v)*(u-v)| ≤ (u-v)^2 := by
  have e := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have a := Real.exp_pos (-v)
  have z : exp (-u) = exp (-v)*exp (-(u-v)) := by rw [← Real.exp_add]; ring_nf
  have t := Real.abs_exp_sub_one_sub_id_le (x := -(u-v)) (by
    rw [abs_neg,abs_of_nonneg (sub_nonneg.mpr h)]; exact d)
  refine ⟨sub_nonneg.mpr (X_mono.monotone h),?_,?_⟩
  · unfold X
    rw [z]
    linarith only [mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (u-v)) a.le,
      mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h)]
  · unfold X
    rw [z,abs_le]
    have b := mul_le_of_le_one_left (sq_nonneg (u-v)) e
    constructor <;> linarith only [b,mul_le_mul_of_nonneg_left (abs_le.mp t).1 a.le,
      mul_le_mul_of_nonneg_left (abs_le.mp t).2 a.le]




-- Uniform, scaled version of the page 5 estimate for the one-success ratio.
def MomentEstimate (M : Family) (θ d : ℝ) :=
  ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Icc 0 U,
    |(k:ℝ)^2*(M k u-θ*u) + k*θ*d*X u| ≤ C

lemma convertError {u v D C d m n : ℝ} (ht : 0 < θ) (hv : θ*v = 1)
    (hd : 0 ≤ d) (hn : 0 < n) (hl : v ≤ u) (hD : n*(u-v) ≤ D)
    (hu : u-v ≤ 1) (hu' : θ*(u-v) ≤ 1)
    (hm : |n^2*(m-θ*u)+n*θ*d*X u| ≤ C)
    (hg : 0 ≤ 1-m ∧ 1-m ≤ H θ u-θ*u) :
    n^2*|X u-X v-exp (-v)*d*X v/n| ≤ D^2 + (C+θ^2*D^2)/θ+d*D := by
  have vp : 0 ≤ v := by nlinarith
  have a := sub_nonneg.mpr hl
  have b := mul_nonneg hn.le a
  have sq : n^2*(u-v)^2 ≤ D^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ b hD 2
  have g : H θ u-θ*u ≤ (θ*(u-v))^2 := by
    unfold H
    split
    · rw [sub_self]; exact sq_nonneg _
    · have t := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
        (by rw [abs_of_nonneg (mul_nonneg ht.le a)]; exact hu' : |θ*(u-v)| ≤ 1))).2
      rw [show θ*u-1 = θ*(u-v) by linarith]
      linarith
  have p : n^2*(1-m) ≤ θ^2*D^2 := by
    linarith only [mul_le_mul_of_nonneg_left (hg.2.trans g) (sq_nonneg n),
      mul_le_mul_of_nonneg_left sq (sq_nonneg θ)]
  have q : |n^2*(u-v)-n*d*X u| ≤ (C+θ^2*D^2)/θ := by
    rw [le_div_iff₀ ht,← abs_of_pos ht,← abs_mul,abs_le,abs_of_pos ht]
    have t : n^2*(θ*v) = n^2 := by rw [hv,mul_one]
    constructor <;> linarith only [p,(abs_le.mp hm).1,(abs_le.mp hm).2,t,
      mul_nonneg (sq_nonneg n) hg.1,mul_nonneg (sq_nonneg θ) (sq_nonneg D)]
  obtain ⟨x,y,z⟩ := xTaylor vp hl hu
  have l : |n^2*(u-v)-n*d*X v| ≤ (C+θ^2*D^2)/θ+d*D := by
    rw [abs_le]
    have p1 := mul_le_mul_of_nonneg_left y (mul_nonneg hn.le hd)
    have p2 := mul_le_mul_of_nonneg_left hD hd
    constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,p1,p2,
      mul_nonneg (mul_nonneg hn.le hd) x,mul_nonneg hd (b.trans hD)]
  have t := mul_le_of_le_one_left (abs_nonneg (n^2*(u-v)-n*d*X v))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr vp))
  have e : n^2*(X u-X v-exp (-v)*d*X v/n) =
      n^2*(X u-X v-exp (-v)*(u-v))+exp (-v)*(n^2*(u-v)-n*d*X v) := by
    field_simp; ring
  rw [← abs_of_nonneg (sq_nonneg n),← abs_mul,e]
  rw [add_assoc (D^2)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (sq_nonneg n)]
    exact (mul_le_mul_of_nonneg_left z (sq_nonneg n)).trans sq
  · rw [abs_mul,abs_of_pos (exp_pos _)]
    linarith only [t,l]

theorem System.expansion {r : ℕ → ℝ} {M : Family} {ν : ℝ}
    (s : System θ b R) (bd : BoundedAbove R) (hr : Roots R r)
    (m : Next θ b M) (hν : ν < θ) (mom : MomentEstimate M θ (θ-ν)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
      |X (r k)-X (1/θ)-exp (-(1/θ))*(θ-ν)*X (1/θ)/k| ≤ B/(k:ℝ)^2 := by
  obtain ⟨D,hD,rate⟩ := s.rate hr
  obtain ⟨C,hC,h⟩ := mom (r 1) (hr.pos 1 le_rfl).le
  have ht := s.theta
  have hd := sub_pos.mpr hν
  refine ⟨D^2+(C+θ^2*D^2)/θ+(θ-ν)*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop D),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (θ*D))] with k hk a c
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have g := s.gain bd m k hk _ (hr.pos k hk).le
  rw [hr.eq k hk] at g
  rw [le_div_iff₀ (by positivity : 0 < (k:ℝ)^2),mul_comm]
  refine convertError ht (by field_simp) hd.le kp (s.above bd hr k hk).le (rate k hk) ?_ ?_
    (h k hk _ ⟨(hr.pos k hk).le,s.cap hr k hk⟩) g
  · apply le_of_mul_le_mul_left _ kp
    linarith only [rate k hk,a]
  · apply le_of_mul_le_mul_left _ kp
    linarith only [mul_le_mul_of_nonneg_left (rate k hk) ht.le,c]




def CoefficientEstimate (b : Family) (d : ℝ) :=
  ∀ U : ℝ, 0 ≤ U → ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Icc 0 U,
    |(k:ℝ)^2*(1-b k u)-k*d| ≤ L

def residual (θ d n a x : ℝ) :=
  θ*((n*d-n^2*(1-a))-d*x*(n/(n+1))*(1+n*(1-a)))

lemma resBound {n a x d L C : ℝ} (hn : 0 < n) (ht : 0 < θ) (hd : 0 ≤ d)
    (ha : a ≤ 1) (hx : x ∈ Icc 0 1) (hc : n*(1-a) ≤ C)
    (hl : |n^2*(1-a)-n*d| ≤ L) :
    |residual θ d n a x| ≤ θ*(L+d*(1+C)) := by
  have p : n/(n+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have q := mul_nonneg hn.le (sub_nonneg.mpr ha)
  have t := mul_le_of_le_one_right (mul_nonneg hd hx.1) p
  have ub := mul_le_mul (t.trans (mul_le_of_le_one_right hd hx.2))
    (add_le_add_left hc 1) (by linarith : 0 ≤ 1+n*(1-a)) hd
  have low := mul_nonneg (mul_nonneg (mul_nonneg hd hx.1)
    (show 0 ≤ n/(n+1) by positivity)) (by linarith : 0 ≤ 1+n*(1-a))
  unfold residual
  rw [abs_mul,abs_of_pos ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [abs_le]
  constructor <;> linarith only [ub,low,(abs_le.mp hl).1,(abs_le.mp hl).2]

def err (θ d σ B : ℝ) (M : Family) (k : ℕ) (u : ℝ) :=
  σ*(M k u-θ*u+θ*d*X u/k) - B*u/(k:ℝ)^2
def slope (θ d σ B : ℝ) (b M : Family) (k : ℕ) (u : ℝ) :=
  σ*(b k u*(k*(M (k+1) u-M k u)+θ)-θ+θ*d*exp (-u)/k)-B/(k:ℝ)^2

lemma errDiff {M : Family} (m : Next θ b M) (d σ B : ℝ)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (err θ d σ B M k) (slope θ d σ B b M k u) u := by
  have dx : HasDerivAt X (exp (-u)) u := by
    simpa [X] using ((hasDerivAt_id' u).neg.exp.const_sub (1:ℝ))
  have dm := (m.ode k hk u hu).sub ((hasDerivAt_id' u).const_mul θ)
  simpa [err,slope] using ((dm.add ((dx.const_mul (θ*d)).div_const (k:ℝ))).const_mul σ).sub
    (((hasDerivAt_id' u).const_mul B).div_const ((k:ℝ)^2))

lemma errIneq {M : Family} {d σ B u : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hu : 0 ≤ u) (hb : 0 ≤ b k u) (hp : 0 ≤ B)
    (h : σ*residual θ d k (b k u) (X u) ≤ B) :
    slope θ d σ B b M k u ≤ k*b k u*(err θ d σ B M (k+1) u-err θ d σ B M k u) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have aux : B*u/((k:ℝ)+1)^2 ≤ B*u/(k:ℝ)^2 :=
    div_le_div_of_nonneg_left (mul_nonneg hp hu) (by positivity)
      (pow_le_pow_left₀ kp.le (by linarith) 2)
  have id : slope θ d σ B b M k u =
      k*b k u*(err θ d σ B M (k+1) u-err θ d σ B M k u +
        (B*u/((k:ℝ)+1)^2-B*u/(k:ℝ)^2)) +
      (σ*residual θ d k (b k u) (X u)-B)/(k:ℝ)^2 := by
    unfold slope err residual X
    push_cast
    field_simp
    ring
  rw [id]
  exact add_le_of_le_of_nonpos (mul_le_mul_of_nonneg_left (add_le_of_nonpos_right
    (sub_nonpos.mpr aux)) (mul_nonneg kp.le hb))
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _))



theorem System.moments {d : ℝ} {M : Family} (s : System θ b R) (m : Next θ b M)
    (hd : 0 ≤ d) (est : CoefficientEstimate b d) : MomentEstimate M θ d := by
  intro U hu
  obtain ⟨L,hL,el⟩ := est U hu
  obtain ⟨C,hC,ec⟩ := s.compact U hu
  let B := θ*(L+d*(1+C))
  have ht := s.theta
  have bp : 0 ≤ B := by unfold B; positivity
  refine ⟨B*U,mul_nonneg bp hu,?_⟩
  intro j hj t mem
  have Xmem (u : ℝ) (h : 0 ≤ u) : X u ∈ Icc 0 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)),sub_le_self _ (exp_pos _).le⟩
  have cmp (σ : ℝ) (hs : |σ| = 1) : err θ d σ B M j t ≤ 0 := by
    refine linear (f := err θ d σ B M) (g := slope θ d σ B b M) (b := b)
      t mem.1 ?_ ?_ (errDiff m d σ B)
      (fun k hk u h => ⟨(s.coeff k hk u h).1.le,(s.coeff k hk u h).2.2⟩) ?_ j hj
    · intro T hT
      obtain ⟨A,hA⟩ := m.bd T hT
      refine ⟨A+θ*T+θ*d,?_⟩
      intro k hk u h
      have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
      have x := Xmem u h.1
      have y : θ*d*X u/k ≤ θ*d := by
        rw [div_le_iff₀ (by linarith : 0 < (k:ℝ))]
        exact mul_le_mul_of_nonneg_left (x.2.trans kp) (by positivity)
      have v := div_nonneg (mul_nonneg (mul_nonneg ht.le hd) x.1) (Nat.cast_nonneg k)
      unfold err
      have nn := m.nn k hk u h.1
      have a := hA k hk u h
      have l := mul_le_mul_of_nonneg_left h.2 ht.le
      have f := mul_nonneg ht.le h.1
      have q := div_nonneg (mul_nonneg bp h.1) (sq_nonneg (k:ℝ))
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with e|e <;> rw [e] <;> linarith
    · intro k hk
      simp [err,X,m.zero k hk]
    · intro k hk u h
      have p : u ∈ Icc 0 U := ⟨h.1,h.2.trans mem.2⟩
      have a := s.coeff k hk u h.1
      apply errIneq hk h.1 a.1.le bp
      apply (le_abs_self _).trans
      rw [abs_mul,hs,one_mul]
      exact resBound (by exact_mod_cast hk) ht hd a.2.2 (Xmem u h.1)
        (ec k hk u p).2 (el k hk u p)
  have jp : 0 < (j:ℝ) := by exact_mod_cast hj
  have pos := cmp 1 (by norm_num)
  have neg := cmp (-1) (by norm_num)
  unfold err at pos neg
  field_simp at pos neg
  rw [div_le_iff₀ (by positivity),zero_mul] at pos neg
  have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mem.2 bp) jp.le
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ jp <;> linarith only [pos,neg,z]




-- If the tilted beta integration-by-parts identity holds, its remainder
-- is the tilted mean of xY(1-Y)/(1-x+xY), between 0 and E[1-Y].
def Stein (θ d : ℝ) (b : Family) :=
  ∀ k : ℕ, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → ∃ a ∈ Icc 0 (1-b k u),
    ((k:ℝ)+θ)*(1-b k u) = d+θ*a

theorem Stein.bounds {d : ℝ} (h : Stein θ d b) (ht : 0 < θ)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    k*(1-b k u) ≤ d ∧ d ≤ ((k:ℝ)+θ)*(1-b k u) := by
  obtain ⟨a,ha,e⟩ := h k hk u hu
  constructor <;> linarith only [e,mul_nonneg ht.le ha.1,mul_le_mul_of_nonneg_left ha.2 ht.le]

theorem Stein.estimate {d : ℝ} (h : Stein θ d b) (ht : 0 < θ) (hd : 0 ≤ d) :
    CoefficientEstimate b d := by
  intro U _
  refine ⟨θ*d,mul_nonneg ht.le hd,?_⟩
  intro k hk u hu
  obtain ⟨a,c⟩ := h.bounds ht k hk u hu.1
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left a ht.le,
    mul_le_mul_of_nonneg_left c (Nat.cast_nonneg k),mul_le_mul_of_nonneg_left a (Nat.cast_nonneg k),
    mul_nonneg ht.le hd]

-- The hypotheses involve values, moments and dynamics only, never cutoffs.
structure Model (θ ν : ℝ) (b S V M : Family) : Prop where
  theta : 0 < θ
  nu : 0 ≤ ν
  gap : ν < θ
  survival : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → 0 < S k u
  start : ∀ k, 1 ≤ k → V k 0 = 0
  nn : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → 0 ≤ V k u
  -- M here is the unnormalized probability of exactly one success.
  vanish : ∀ k, 1 ≤ k → Tendsto (S k) atTop (𝓝 0)
  policy : ∀ k, 1 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ᶠ u in atTop, c ≤ V k u
  mean : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → b k u ∈ Ioc 0 1
  variance : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    0 < b k u*b (k+1) u-(b k u)^2
  beta : Stein θ (θ-ν) b
  startS : ∀ k, 1 ≤ k → S k 0 = 1
  startM : ∀ k, 1 ≤ k → M k 0 = 0
  probV : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → V k u ≤ 1
  probM : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → M k u ∈ Icc 0 1
  coeff : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    b k u = ((k:ℝ)+ν)*S (k+1) u/(((k:ℝ)+θ)*S k u)
  noSuccess : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    HasDerivAt (S k) ((k+ν)*((1-θ/(k+θ))*S (k+1) u-S k u)) u
  value : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    HasDerivAt (V k) ((k+ν)*((1-θ/(k+θ))*V (k+1) u+
      θ/(k+θ)*max (S (k+1) u) (V (k+1) u)-V k u)) u
  exactlyOne : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
    HasDerivAt (M k) ((k+ν)*((1-θ/(k+θ))*M (k+1) u+θ/(k+θ)*S (k+1) u-M k u)) u

variable {ν : ℝ} {S V M : Family}
namespace Model
variable (p : Model θ ν b S V M)
include p

theorem normalize {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u)
    {W : Family} {A : ℝ}
    (d : HasDerivAt (W k) ((k+ν)*((1-θ/(k+θ))*W (k+1) u+θ/(k+θ)*A-W k u)) u) :
    HasDerivAt (fun t => W k t/S k t)
      (b k u*(k*(W (k+1) u/S (k+1) u-W k u/S k u)+θ*(A/S (k+1) u))) u := by
  have a := p.survival k hk u hu
  have c := p.survival (k+1) (by omega) u hu
  have ht := p.theta
  rw [p.coeff k hk u hu]
  convert d.div (p.noSuccess k hk u hu) a.ne' using 1
  field_simp
  ring

theorem bellman (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : 0 ≤ u) :
    HasDerivAt (fun t => V k t/S k t) (rhs θ b (fun i t => V i t/S i t) k u) u := by
  have c := p.survival (k+1) (by omega) u hu
  have e : max (S (k+1) u) (V (k+1) u)/S (k+1) u = max 1 (V (k+1) u/S (k+1) u) := by
    by_cases h : V (k+1) u ≤ S (k+1) u
    · rw [max_eq_left h,div_self c.ne',max_eq_left ((div_le_one c).mpr h)]
    · rw [max_eq_right (le_of_not_ge h),max_eq_right ((one_le_div c).mpr (le_of_not_ge h))]
  simpa only [rhs,e] using p.normalize (W := V) hk hu (p.value k hk u hu)

theorem uniformBound {W : Family} (w : ∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u → W k u ≤ 1) :
    BoundedAbove (fun i t => W i t/S i t) := by
  intro U hU
  refine ⟨exp (θ*U),?_⟩
  intro k hk u hu
  let f := fun t => exp (θ*t)*S k t
  have diff (t : ℝ) (h : 0 ≤ t) : HasDerivAt f
      (exp (θ*t)*S k t*(θ-ν-k*(1-b k t))) t := by
    have a := p.survival k hk t h
    have ht := p.theta
    rw [p.coeff k hk t h]
    convert ((hasDerivAt_id' t).const_mul θ).exp.mul (p.noSuccess k hk t h) using 1
    field_simp
    ring
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t h => (diff t h).continuousAt.continuousWithinAt)
      (fun t h => (diff t (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro t h
    have a : 0 ≤ t := interior_subset h
    rw [(diff t a).deriv]
    exact mul_nonneg (mul_pos (exp_pos _) (p.survival k hk t a)).le
      (sub_nonneg.mpr (p.beta.bounds p.theta k hk t a).1)
  have z := mono left_mem_Ici hu.1 hu.1
  simp only [f,mul_zero,Real.exp_zero,p.startS k hk,one_mul] at z
  apply (div_le_iff₀ (p.survival k hk u hu.1)).mpr
  exact ((w k hk u hu.1).trans z).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 p.theta.le)) (p.survival k hk u hu.1).le)

theorem localBound : BoundedAbove (fun i t => V i t/S i t) := p.uniformBound p.probV

theorem next : Next θ b (fun i t => M i t/S i t) := by
  refine ⟨fun k hk => by simp [p.startM k hk],
    fun k hk u h => div_nonneg (p.probM k hk u h).1 (p.survival k hk u h).le,
    p.uniformBound (fun k hk u h => (p.probM k hk u h).2),?_⟩
  intro k hk u h
  simpa only [div_self (p.survival (k+1) (by omega) u h).ne',mul_one] using
    p.normalize (W := M) hk h (p.exactlyOne k hk u h)
end Model

theorem Model.system (p : Model θ ν b S V M) :
    System θ b (fun i t => V i t/S i t) := by
  refine ⟨p.theta,fun k hk => by simp [p.start k hk],p.bellman,?_,?_⟩
  · intro k hk u hu
    obtain ⟨a,c⟩ := p.mean k hk u hu
    refine ⟨a,lt_of_mul_lt_mul_left ?_ a.le,c⟩
    linarith only [p.variance k hk u hu]
  · intro U hu
    obtain ⟨C,hC⟩ := p.localBound U hu
    refine ⟨max C (θ-ν),(sub_nonneg.mpr p.gap.le).trans (le_max_right _ _),?_⟩
    intro k hk u h
    have hn : 1 ≤ k+1 := by omega
    exact ⟨(sub_le_self _ (div_nonneg (p.nn _ hn u h.1)
      (p.survival _ hn u h.1).le)).trans ((hC k hk u h).trans (le_max_left _ _)),
      (p.beta.bounds p.theta k hk u h.1).1.trans (le_max_right _ _)⟩

theorem nestedCutoffs (p : Model θ ν b S V M) :
    ∃ γ : ℕ → ℝ,
      (∀ k, 1 ≤ k → X (1/θ) < γ k ∧ γ k < 1 ∧ γ (k+1) < γ k) ∧
      (∀ k, 1 ≤ k → ∃! u : ℝ, 0 ≤ u ∧ S k u = V k u) ∧
      (∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
        (V k u < S k u ↔ X u < γ k) ∧ (S k u < V k u ↔ γ k < X u)) ∧
      Tendsto γ atTop (𝓝 (X (1/θ))) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
        |γ k-X (1/θ)-exp (-(1/θ))*(θ-ν)*X (1/θ)/k| ≤ B/(k:ℝ)^2 := by
  have s := p.system
  have high (k : ℕ) (hk : 1 ≤ k) : ∃ u : ℝ, 0 ≤ u ∧ 1 ≤ V k u/S k u := by
    obtain ⟨c,hc,h⟩ := p.policy k hk
    obtain ⟨u,hu,ha,hb⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (((p.vanish k hk).eventually (gt_mem_nhds hc)).and h)).exists
    exact ⟨u,hu,(one_le_div (p.survival k hk u hu)).mpr ((le_of_lt ha).trans hb)⟩
  obtain ⟨r,hr⟩ := s.roots high
  refine ⟨fun k => X (r k),?_,?_,?_,s.limit p.localBound hr,
    s.expansion p.localBound hr p.next p.gap
      (s.moments p.next (sub_nonneg.mpr p.gap.le) (p.beta.estimate p.theta (sub_nonneg.mpr p.gap.le)))⟩
  · intro k hk
    have h := s.nested hr k hk
    exact ⟨X_mono (s.above p.localBound hr k hk),h.2,h.1⟩
  · intro k hk
    have h := (hr.pos k hk).le
    refine ⟨r k,⟨h,((div_eq_one_iff_eq (p.survival k hk _ h).ne').mp (hr.eq k hk)).symm⟩,?_⟩
    intro u hu
    exact (s.decision hr k hk u hu.1).2.1.mp
      ((div_eq_one_iff_eq (p.survival k hk _ hu.1).ne').mpr hu.2.symm)
  · intro k hk u hu
    have v := p.survival k hk u hu
    have a := s.decision hr k hk u hu
    exact ⟨(div_lt_one v).symm.trans a.1,(one_lt_div v).symm.trans a.2.2⟩

theorem eLower : (2.718:ℝ) < exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith


theorem tenth {r : ℕ → ℝ} (s : System 1 b R) (bd : BoundedAbove R)
    (m : Next 1 b M) (hr : Roots R r) {u : ℝ} (hu : 0 ≤ u) (hx : X u = 327/500)
    (moment : M 10 u ≤ u -
      ((327/500)/11 + 3*(327/500)^2/(2*66)) /
      (1+(327/500)/11+(327/500)^2/(66*(1-327/500)))) :
    0.654 < X (r 10) := by
  rw [show (0.654:ℝ) = 327/500 by norm_num,← hx]
  by_cases h : u ≤ 1
  · exact X_mono (h.trans_lt (by simpa using s.above bd hr 10 (by norm_num)))
  have z : H 1 u = 1/(exp 1*(1-327/500)) := by
    unfold X at hx
    have a : exp (-u) = 1-327/500 := by linarith
    rw [H,one_mul,if_neg h,← a,← Real.exp_add,show 1 + -u = -(u-1) by ring,
      Real.exp_neg,one_div,inv_inv]
  have g := (s.gain bd m 10 (by norm_num) u hu).2
  rw [z,one_mul] at g
  have t := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2.718*(1-327/500))
    (mul_le_mul_of_nonneg_right eLower.le (by norm_num : (0:ℝ) ≤ 1-327/500))
  apply (s.decision hr 10 (by norm_num) u hu).1.mp
  linarith only [g,t,moment,decimalCheck]

#print axioms nestedCutoffs
#print axioms tenth
end Nested



