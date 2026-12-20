import NestedVerification.Order
noncomputable section
namespace Nested
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

def dv (θ ν : ℝ) (k : ℕ) (u : ℝ) :=
  (k+ν)*((1-hit θ k)*value θ ν true (k+1) u+
    hit θ k*max (surv θ ν (k+1) u) (value θ ν true (k+1) u)-value θ ν true k u)

namespace Params
variable {θ ν : ℝ} (h : Params θ ν)
include h

lemma slow (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    exp (-(θ*u)) ≤ surv θ ν k u := by
  let f := fun t => exp (θ*t)*surv θ ν k t
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f
      (exp (θ*t)*(θ*surv θ ν k t+driftS θ ν k t)) t := by
    convert ((hasDerivAt_id' t).const_mul θ).exp.mul (h.sd k ht) using 1;ring
  have mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t a => (d t a).continuousAt.continuousWithinAt)
      (fun t a => (d t (interior_subset a)).differentiableAt.differentiableWithinAt) ?_
    intro t a
    have r : 0 ≤ t := interior_subset a
    rw [(d t r).deriv,h.sform k r]
    apply mul_nonneg (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_right (h.stein.bounds h.ht k hk t r).1 (h.sb k r).1.le]
  have e := mono left_mem_Ici hu hu
  simp only [f,mul_zero,exp_zero,surv,raw0,one_mul] at e
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _),mul_comm]
  exact e

lemma decay (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (surv θ ν k) atTop (𝓝 0) := by
  let r := rate θ ν 1
  have a := h.rateB k hk
  have p : 0 < r := a.1
  let f := fun t => exp (r*t)*surv θ ν k t
  have d (t : ℝ) (ht : 0 ≤ t) : HasDerivAt f
      (exp (r*t)*(r*surv θ ν k t+driftS θ ν k t)) t := by
    convert ((hasDerivAt_id' t).const_mul r).exp.mul (h.sd k ht) using 1;ring
  have mono : AntitoneOn f (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t e => (d t e).continuousAt.continuousWithinAt)
      (fun t e => (d t (interior_subset e)).differentiableAt.differentiableWithinAt) ?_
    intro t e
    have l : 0 ≤ t := interior_subset e
    rw [(d t l).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    have v := mul_le_mul_of_nonneg_left (h.decreasing k hk t l)
      (mul_nonneg (add_nonneg (Nat.cast_nonneg k) h.hn) (sub_nonneg.mpr (h.hp k).2))
    have z := mul_le_mul_of_nonneg_right a.2.1 (h.sb k l).1.le
    unfold r driftS;unfold rate at *
    linarith only [v,z]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop p)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (h.sb k ht).1.le
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  have e := mono left_mem_Ici ht ht
  simp only [f,mul_zero,exp_zero,surv,raw0,one_mul] at e
  change surv θ ν k t ≤ exp (-(r*t))
  rw [exp_neg,inv_eq_one_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact e

lemma line {a c d U : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ U) (hd : 0 ≤ d)
    (init : ∀ k, 1 ≤ k → c ≤ value θ ν true k a)
    (sub : ∀ k, 1 ≤ k → ∀ t ∈ Icc (0:ℝ) U,
      d ≤ rate θ ν k * (max (surv θ ν (k+1) (a+t)) (c+d*t) - (c+d*t)))
    (j : ℕ) (hj : 1 ≤ j) : c+d*U ≤ value θ ν true j (a+U) := by
  apply sub_nonpos.mp
  refine fence (fun k t => c+d*t-value θ ν true k (a+t))
    (fun k t => d-dv θ ν k (a+t)) U (c+d*U) (2+ν) hu (by linarith [h.hn])
    (fun k hk => by simpa using init k hk) ?_ ?_ ?_ j hj
  · intro k _ t e
    exact (sub_le_self _ (h.vb true k (add_nonneg ha e.1)).1).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left e.2 hd) _)
  · intro k _ t e
    have r : HasDerivAt (fun t => value θ ν true k (a+t)) (dv θ ν k (a+t)) t := by
      have s : HasDerivAt (value θ ν true k) (dv θ ν k (a+t)) (a+t) := h.vd true k (add_nonneg ha e.1)
      simpa [Function.comp_def] using s.comp t ((hasDerivAt_id' t).const_add a)
    simpa using (((hasDerivAt_id' t).const_mul d).const_add c).sub r
  intro k hk t e z hz he hl
  dsimp only at he hl ⊢
  have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have w := h.hp k
  have l := add_nonneg (Nat.cast_nonneg k) h.hn
  have y : max (surv θ ν (k+1) (a+t)) (c+d*t) ≤
      max (surv θ ν (k+1) (a+t)) (value θ ν true (k+1) (a+t)) + ((k:ℝ)+1)*z :=
    max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      (by linarith only [hl,le_max_right (surv θ ν (k+1) (a+t)) (value θ ν true (k+1) (a+t))])
  have r := mul_le_mul_of_nonneg_left y (mul_nonneg l w.1.le)
  have s := mul_le_mul_of_nonneg_left hl (mul_nonneg l (sub_nonneg.mpr w.2))
  have v := congrArg (fun x => ((k:ℝ)+ν)*x) he
  dsimp only at v
  have b := sub k hk t e
  unfold rate at b
  unfold dv
  linarith only [b,r,s,v,mul_le_mul_of_nonneg_right kp hz.le,hz,
    mul_nonneg (sub_nonneg.mpr kp) (mul_nonneg h.hn hz.le)]

lemma policy (j : ℕ) (hj : 1 ≤ j) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in atTop, c ≤ value θ ν true j t := by
  let r := rate θ ν 1
  have rp : 0 < r := (h.rateB j hj).1
  let c := exp (-θ)*r/(1+r)
  have cp : 0 < c := by unfold c;positivity
  have ce : c = r*(exp (-θ)-c) := by unfold c;field_simp;ring
  have start (k : ℕ) (hk : 1 ≤ k) : c ≤ value θ ν true k 1 := by
    have sub (i : ℕ) (hi : 1 ≤ i) (t : ℝ) (e : t ∈ Icc (0:ℝ) 1) :
        c ≤ rate θ ν i*(max (surv θ ν (i+1) (0+t)) (0+c*t)-(0+c*t)) := by
      rw [zero_add,zero_add]
      have s := (exp_le_exp.mpr (show -θ ≤ -(θ*t) from
        neg_le_neg (mul_le_of_le_one_right h.ht.le e.2))).trans (h.slow (i+1) (by omega) e.1)
      have q := s.trans (le_max_left _ (c*t))
      have l := mul_le_of_le_one_right cp.le e.2
      exact ce.le.trans (mul_le_mul (h.rateB i hi).2.1 (sub_le_sub q l)
        (le_of_mul_le_mul_left (by rw [mul_zero];linarith only [ce,cp] : r*0 ≤ r*(exp (-θ)-c)) rp)
        ((h.rateB i hi).1.trans_le (h.rateB i hi).2.1).le)
    simpa using h.line (le_refl (0:ℝ)) zero_le_one cp.le (fun i _ => (h.vb true i le_rfl).1) sub k hk
  refine ⟨c,cp,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have l := h.line zero_le_one (sub_nonneg.mpr ht) (le_refl (0:ℝ)) start
    (fun i hi _ _ => mul_nonneg ((h.rateB i hi).1.trans_le (h.rateB i hi).2.1).le
      (sub_nonneg.mpr (le_max_right _ _))) j hj
  simpa using l

theorem model : Model θ ν (coef θ ν) (surv θ ν) (value θ ν true) (value θ ν false) where
  theta := h.ht
  nu := h.hn
  gap := h.gap
  survival k _ _ hu := (h.sb k hu).1
  start k _ := raw0 k
  nn k _ _ hu := (h.vb true k hu).1
  vanish := h.decay
  policy := h.policy
  mean k hk _ hu := h.bunit k hk hu
  variance k hk u hu := by
    have e := mul_lt_mul_of_pos_left (h.strictB k hk hu) (h.bunit k hk hu).1
    rw [pow_two]; exact sub_pos.mpr e
  beta := h.stein
  startS k _ := raw0 k
  startM k _ := raw0 k
  probV k _ _ hu := (h.vb true k hu).2
  probM k _ _ hu := h.vb false k hu
  coeff _ _ _ _ := rfl
  noSuccess k _ _ hu := h.sd k hu
  value k _ _ hu := h.vd true k hu
  exactlyOne k _ _ hu := h.vd false k hu
end Params
#print axioms Params.model
end Nested
