import NestedVerification.Marks
import NestedVerification.Histories
noncomputable section
namespace Nested
open Real Filter Set MeasureTheory intervalIntegral
open scoped Topology

variable {θ ν : ℝ}
namespace Params
variable (h : Params θ ν)
include h

lemma playMono {pol : Rule} (hp : Legal θ ν pol) (l : History) (k : ℕ) (u : ℝ) :
    Monotone (fun n => play θ ν pol n l k u) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing l k u with
  | zero =>
    change 0 ≤ integrate _ 0 _ (max u 0)
    apply div_nonneg _ (exp_pos _).le
    apply add_nonneg le_rfl
    apply integral_nonneg (le_max_right _ _)
    intro t _
    apply mul_nonneg (mul_nonneg (add_nonneg (Nat.cast_nonneg _) h.hn) (exp_pos _).le)
    simp only [branch,play,mul_zero,zero_add]
    apply mul_nonneg (h.hp k).1.le
    split
    · exact (sprob h.hn (by simp) h.admS _ _).1
    · exact le_rfl
  | succ n ih =>
    change integrate ((k:ℝ)+ν) 0 (branch θ ν pol (play θ ν pol n) l k) (max u 0) ≤
      integrate ((k:ℝ)+ν) 0 (branch θ ν pol (play θ ν pol (n+1)) l k) (max u 0)
    unfold integrate
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply add_le_add le_rfl
    apply integral_mono_on (le_max_right _ _) (hp n l k _ _) (hp (n+1) l k _ _)
    intro t _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) h.hn) (exp_pos _).le)
    unfold branch
    apply add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _) (sub_nonneg.mpr (h.hp k).2))
    apply mul_le_mul_of_nonneg_left _ (h.hp k).1.le
    split
    · exact le_rfl
    · exact ih _ _ _

theorem competitor {pol : Rule} (hp : Legal θ ν pol) (l : History) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∃ w ∈ Icc (0:ℝ) (value θ ν true k u),
      Tendsto (fun n => play θ ν pol n l k u) atTop (𝓝 w) := by
  have b : ∀ n, play θ ν pol n l k u ≤ value θ ν true k u := by
    unfold value;rw [←rawEq h.hn (by simp) (h.admV true) k hu]
    exact fun n => h.upperPlay hp n l k u
  have z : BddAbove (range (fun n => play θ ν pol n l k u)) :=
    ⟨_,forall_mem_range.mpr b⟩
  exact ⟨_,⟨le_ciSup z 0,ciSup_le b⟩,tendsto_atTop_ciSup (h.playMono hp l k u) z⟩

theorem calendarBellman {q t : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (k : ℕ) :
    value θ ν true k (clock q t) =
      ∫ s in t..(1:ℝ), arrival (k+ν) q t s *
        ((1-hit θ k)*value θ ν true (k+1) (clock q s) +
        hit θ k*max (surv θ ν (k+1) (clock q s)) (value θ ν true (k+1) (clock q s))) := by
  change integrate _ 0 (optimalBranch θ ν k) _ = _
  rw [calendarKernel hq ht _ _ (h.baseCont k),zero_mul,zero_add]
  apply integral_congr
  intro s hs
  rw [uIcc_of_le ht.2] at hs
  have hu := posclock hq (show s ∈ Icc (0:ℝ) 1 from ⟨ht.1.trans hs.1,hs.2⟩)
  simp only [optimalBranch,action,if_true,best,rawEq h.hn (by simp : (0:ℝ) ∈ Icc 0 1) (h.admV true) _ hu,
    rawEq h.hn (by simp : (1:ℝ) ∈ Icc 0 1) h.admS _ hu,value,surv]
end Params
end Nested
