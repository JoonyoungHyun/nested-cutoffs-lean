import NestedVerification.Limit
import NestedVerification.Tenth

noncomputable section
namespace Nested
open Set Real Filter
open scoped Topology

theorem verified {θ ν : ℝ} (ht : 0 < θ) (hn : 0 ≤ ν) (gap : ν < θ) :
    ∃ γ : ℕ → ℝ,
      (∀ k, 1 ≤ k → X (1/θ) < γ k ∧ γ k < 1 ∧ γ (k+1) < γ k) ∧
      (∀ k, 1 ≤ k → ∃! u : ℝ, 0 ≤ u ∧ surv θ ν k u = value θ ν true k u) ∧
      (∀ k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
        (value θ ν true k u < surv θ ν k u ↔ X u < γ k) ∧
        (surv θ ν k u < value θ ν true k u ↔ γ k < X u)) ∧
      Tendsto γ atTop (𝓝 (X (1/θ))) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k : ℕ in atTop,
        |γ k-X (1/θ)-exp (-(1/θ))*(θ-ν)*X (1/θ)/k| ≤ B/(k:ℝ)^2) ∧
      (∀ (q t : ℝ), q ∈ Ioo (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → ∀ l k,
        greedy θ ν l k (clock q t) = true ↔ max 0 (1-γ (k+1)/q) ≤ t) ∧
      (∀ l k, 1 ≤ k → ∀ u : ℝ, 0 ≤ u →
        Legal θ ν (greedy θ ν) ∧
        Tendsto (fun n => play θ ν (greedy θ ν) n l k u) atTop (𝓝 (value θ ν true k u)) ∧
        ∀ pol, Legal θ ν pol → ∀ n, play θ ν pol n l k u ≤ value θ ν true k u) ∧
      (θ = 1 → ν = 0 → 0.654 < γ 10) := by
  have h : Params θ ν := ⟨ht,hn,gap⟩
  obtain ⟨γ,ord,roots,dec,lim,asymp⟩ := nestedCutoffs h.model
  refine ⟨γ,ord,roots,dec,lim,asymp,?_,fun l k hk _ hu => h.optimal l k hk hu,?_⟩
  · intro q t hq ht' l k
    have hu := posclock hq ht'
    have e := (dec (k+1) (by omega) _ hu).2
    rw [xclock hq ht'] at e
    unfold greedy best
    rw [decide_eq_true_eq,rawEq hn (by simp) (h.admV true) _ hu,
      rawEq hn (by simp) h.admS _ hu,←calendar hq.1 ht'.1]
    exact (not_lt.symm.trans (not_congr e)).trans not_lt
  · intro et en;subst θ;subst ν
    obtain ⟨u,⟨hu,eq⟩,_⟩ := roots 10 (by decide)
    have r := dec 10 (by decide) u hu
    have x : X u = γ 10 := le_antisymm (le_of_not_gt fun e => (r.2.mpr e).ne eq)
      (le_of_not_gt fun e => (r.1.mpr e).ne eq.symm)
    rw [←x]
    exact tenth_proved u hu ((div_eq_one_iff_eq (classic.model.survival 10 (by decide) u hu).ne').mpr eq.symm)

#print axioms Params.competitor
#print axioms Params.calendarBellman
#print axioms firstLaw
#print axioms firstFactor
#print axioms arrivalPosterior
#print axioms verified
#print axioms prior_sum
#print axioms posterior
#print axioms historyFactor
#print axioms marginalFirst
#print axioms calendarKernel
#print axioms Params.survivalSeries
#print axioms Params.firstWinLimit
#print axioms Params.optimal
end Nested
