import NestedVerification.Raw
noncomputable section
namespace Nested
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1800000
def dc (b : Family) (k : ℕ) (u : ℝ) :=
  b k u*(((k:ℝ)+1)*b (k+1) u-k*b k u-1)
variable {θ ν : ℝ}
lemma initialB (k : ℕ) : coef θ ν k 0 = (k+ν)/(k+θ) := by simp [coef,surv,raw0]

namespace Params
variable (h : Params θ ν)
include h

lemma bpos (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    0 < coef θ ν k u ∧ coef θ ν k u ≤ (k+ν)/(k+θ) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have nk := h.hn
  have ht := h.ht
  have a := (h.sb k hu).1
  have b := (h.sb (k+1) hu).1
  unfold coef
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (h.decreasing k hk u hu)
    (by positivity : 0 ≤ ((k:ℝ)+θ)*(k+ν))]

lemma bunit (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    coef θ ν k u ∈ Ioc (0:ℝ) 1 :=
  ⟨(h.bpos k hk hu).1,(h.bpos k hk hu).2.trans
    ((div_le_one (by have := h.ht;positivity)).mpr (by linarith [h.gap]))⟩

lemma sform (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    driftS θ ν k u = surv θ ν k u*(k*coef θ ν k u-(k+ν)) := by
  have a := (h.sb k hu).1
  have t := h.ht
  unfold driftS coef hit
  field_simp;ring

lemma bd (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (coef θ ν k) (dc (coef θ ν) k u) u := by
  have a := (h.sb k hu).1
  have ht := h.ht
  convert ((h.sd (k+1) hu).const_mul ((k:ℝ)+ν)).div
    ((h.sd k hu).const_mul ((k:ℝ)+θ)) (by positivity) using 1
  rw [h.sform _ hu,h.sform _ hu]
  unfold dc
  generalize coef θ ν (k+1) u = z
  unfold coef
  push_cast;field_simp;ring

lemma weakB (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hu : 0 ≤ U) :
    coef θ ν j U ≤ coef θ ν (j+1) U := by
  let b := coef θ ν
  apply sub_nonpos.mp
  refine fence (fun k t => b k t-b (k+1) t) (fun k t => dc b k t-dc b (k+1) t)
    U 1 6 hu (by norm_num) ?_ ?_ (fun k _ u a => (h.bd k a.1).sub (h.bd _ a.1)) ?_ j hj
  · intro k _
    dsimp only [b];rw [initialB,initialB,sub_nonpos]
    have t := h.ht
    push_cast;rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.gap]
  · intro k hk u a
    exact (sub_le_self _ (h.bunit (k+1) (by omega) a.1).1.le).trans (h.bunit k hk a.1).2
  intro k hk u a z hz he hl
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have l : 0 < b (k+1) u := (h.bunit _ (by omega) a.1).1
  have m : b (k+1) u ≤ 1 := (h.bunit _ (by omega) a.1).2
  have n : b k u ≤ 1 := (h.bunit _ hk a.1).2
  have x : b k u - b (k+1) u = k*z := he
  have y := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ ((k:ℝ)+2)*b (k+1) u)
  dsimp only at y
  have e : b k u - b (k+1) u ≥ 0 := by rw [x];positivity
  have w := mul_nonneg e (by positivity : 0 ≤ ((k:ℝ)+1)*(k*z))
  have t := mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ (2*(k:ℝ)+2)*z)
  have s := mul_le_mul_of_nonneg_right (show b k u+b (k+1) u-1 ≤ 1 by linarith) (by positivity : 0 ≤ (k:ℝ)*z)
  have r := congrArg (fun v => v*(b k u+b (k+1) u-1-((k:ℝ)+1)*b k u)) x
  dsimp only at r
  unfold dc;push_cast
  linarith only [y,r,s,t,w,mul_le_mul_of_nonneg_right k1 hz.le,hz]

lemma strictB (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    coef θ ν k u < coef θ ν (k+1) u := by
  let b := coef θ ν
  let f := fun t => exp (((k:ℝ)+2)*t)*(b (k+1) t - b k t)
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f
      (exp (((k:ℝ)+2)*t)*(((k:ℝ)+2)*(b (k+1) t-b k t)+dc b (k+1) t-dc b k t)) t := by
    convert ((hasDerivAt_id' t).const_mul ((k:ℝ)+2)).exp.mul
      ((h.bd (k+1) ht).sub (h.bd k ht)) using 1
    unfold b;ring
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t a => (d t a).continuousAt.continuousWithinAt)
      (fun t a => (d t (interior_subset a)).differentiableAt.differentiableWithinAt) ?_
    intro t a
    have ht : 0 ≤ t := interior_subset a
    rw [(d t ht).deriv]
    apply mul_nonneg (exp_pos _).le
    have e : b k t ≤ b (k+1) t := h.weakB k hk t ht
    have r : b (k+1) t ≤ b (k+1+1) t := h.weakB _ (by omega) t ht
    have p : b k t ∈ Ioc (0:ℝ) 1 := h.bunit k hk ht
    have q : 0 < b (k+1) t := p.1.trans_le e
    have v : 0 ≤ ((k:ℝ)+1)*(1-b k t)+b k t+b (k+1) t :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr p.2)) p.1.le) q.le
    unfold dc; push_cast
    linarith only [mul_nonneg v (sub_nonneg.mpr e),
      mul_nonneg (by positivity : 0 ≤ ((k:ℝ)+2)*b (k+1) t) (sub_nonneg.mpr r)]
  have init : 0 < f 0 := by
    have x := h.ht
    unfold f b
    apply mul_pos (exp_pos _)
    rw [initialB,initialB,sub_pos]
    push_cast; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h.gap]
  exact sub_pos.mp (pos_of_mul_pos_right (init.trans_le (mono left_mem_Ici hu hu)) (exp_pos _).le)

lemma stein : Stein θ (θ-ν) (coef θ ν) := by
  intro j hj U hu
  let b := coef θ ν
  have upper : ((j:ℝ)+θ)*b j U ≤ j+ν := by
    rw [mul_comm]
    exact (le_div_iff₀ (by have := h.ht;positivity)).mp (h.bpos j hj hu).2
  have lower : (j:ℝ)*(1-b j U) ≤ θ-ν := by
    have jp : 0 < (j:ℝ) := by exact_mod_cast hj
    have r : 1-(θ-ν)/(j:ℝ)-b j U ≤ 0 := by
      refine fence (fun k t => 1-(θ-ν)/(k:ℝ)-b k t) (fun k t => -dc b k t)
        U 1 4 hu (by norm_num) ?_ ?_ ?_ ?_ j hj
      · intro k hk
        have kp : 0 < (k:ℝ) := by exact_mod_cast hk
        have t := h.ht
        dsimp only [b];rw [initialB];field_simp;apply div_nonpos_of_nonpos_of_nonneg _ (by positivity);linarith only [mul_pos t (sub_pos.mpr h.gap)]
      · intro k hk u a
        have e : 0 < b k u := (h.bunit k hk a.1).1
        linarith only [e,div_nonneg (sub_nonneg.mpr h.gap.le) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
      · intro k _ t a;simpa using (h.bd k a.1).const_sub (1-(θ-ν)/(k:ℝ))
      intro k hk t a z hz he hl
      have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have kp : 0 < (k:ℝ) := by linarith
      have p : b k t ∈ Ioc (0:ℝ) 1 := h.bunit k hk a.1
      dsimp only at he hl
      push_cast at hl
      have y := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k:ℝ)+1)
      have x := congrArg (fun v => (k:ℝ)*v) he
      dsimp only at x
      rw [mul_sub,mul_sub,mul_div_cancel₀ _ kp.ne'] at x
      rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)] at y
      have r : -(((k:ℝ)+1)*b (k+1) t-k*b k t-1) ≤ (2*k+1)*z := by linarith only [x,y]
      dsimp only [dc]
      linarith only [mul_le_mul_of_nonneg_left r p.1.le,
        mul_le_mul_of_nonneg_right p.2 (by positivity : 0 ≤ (2*(k:ℝ)+1)*z),
        mul_le_mul_of_nonneg_right k1 hz.le,hz]
    have x := mul_le_mul_of_nonneg_left r jp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ jp.ne'] at x
    linarith
  have t := h.ht
  refine ⟨((((j:ℝ)+θ)*(1-b j U)-(θ-ν))/θ),⟨div_nonneg (by linarith) t.le,
    (div_le_iff₀ t).mpr ?_⟩,?_⟩
  · change _ ≤ (1-b j U)*θ;linarith
  · rw [mul_div_cancel₀ _ t.ne'];unfold b;ring
end Params
end Nested
