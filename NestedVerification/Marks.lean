import NestedVerification.Policy
noncomputable section
namespace Nested
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 1200000

def misses (θ : ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (1-hit θ k)*misses θ (k+1) j

def accept : Rule := fun _ _ _ => true
variable {θ ν : ℝ}
namespace Params
variable (h : Params θ ν)
include h
lemma increment (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iter ν 1 (no θ) (n+1) k u - iter ν 1 (no θ) n k u =
    misses θ k n * count (k+ν) n u := by
  induction n generalizing k u with
  | zero => simp [iter,renew,no,integrate,misses,count,rise,hu,max_eq_left]
  | succ n ih =>
    let a := (k:ℝ)+ν
    let f := fun m t => density a t * no θ k t (iter ν 1 (no θ) m (k+1) t)
    have i (m : ℕ) : IntervalIntegrable (f m) volume 0 u :=
      ((density_cont a).mul (acomp h.admS k (itcont ν 1 h.admS m _))).intervalIntegrable _ _
    have eq : (∫ t in (0:ℝ)..u, f (n+1) t) - (∫ t in (0:ℝ)..u, f n t) =
        misses θ k (n+1) * (rise a (n+1) / (n+1).factorial * X u ^ (n+1)) := by
      rw [←integral_sub (i _) (i _),←birth,←intervalIntegral.integral_const_mul]
      apply integral_congr
      intro t ht
      rw [uIcc_of_le hu] at ht
      have d := ih (k+1) ht.1
      rw [show ((k+1:ℕ):ℝ)+ν=a+1 by unfold a;push_cast;ring] at d
      simp only [f,no,misses]
      linear_combination density a t * (1-hit θ k) * d
    change integrate a 1 (fun t => no θ k t (iter ν 1 (no θ) (n+1) (k+1) t)) (max u 0) -
      integrate a 1 (fun t => no θ k t (iter ν 1 (no θ) n (k+1) t)) (max u 0) = _
    rw [max_eq_left hu]
    unfold integrate count
    rw [←sub_div,add_sub_add_left_eq_sub,eq];unfold a;ring

theorem survivalSeries (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun j => misses θ k j * count (k+ν) j u) (surv θ ν k u) := by
  have nonneg (j : ℕ) : 0 ≤ misses θ k j * count (k+ν) j u := by
    rw [←h.increment j k hu];exact sub_nonneg.mpr (itmono h.hn (by simp) h.admS j k u)
  apply (hasSum_iff_tendsto_nat_of_nonneg nonneg _).mpr
  have eq (n : ℕ) : (∑ j ∈ Finset.range n, misses θ k j * count (k+ν) j u) = iter ν 1 (no θ) n k u := by
    induction n with
    | zero => simp [iter]
    | succ n ih => rw [Finset.sum_range_succ,ih,←h.increment n k hu];ring
  simp_rw [eq]
  unfold surv;rw [←rawEq h.hn (by simp) h.admS k hu]
  exact itlim h.hn (by simp) h.admS _ _

omit h in
lemma firstWin (n : ℕ) (l : History) (k : ℕ) :
    play θ ν accept n l k = iter ν 0 (action θ ν false) n k := by
  induction n generalizing l k with
  | zero => rfl
  | succ n ih => funext u;simp only [play,iter,renew];congr 1;funext t;simp [branch,accept,action,ih]

lemma acceptLegal : Legal θ ν accept := by
  intro n l k x y
  have c := ((density_cont ((k:ℝ)+ν)).mul (acomp (h.admV false) k
    (itcont ν 0 (h.admV false) n (k+1)))).intervalIntegrable (μ:=volume) x y
  simpa [branch,accept,action,firstWin] using c

theorem firstWinLimit (l : History) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => play θ ν accept n l k u) atTop (𝓝 (value θ ν false k u)) := by
  simp_rw [firstWin]
  unfold value;rw [←rawEq h.hn (by simp) (h.admV false) k hu]
  exact itlim h.hn (by simp) (h.admV false) _ _
end Params
end Nested
