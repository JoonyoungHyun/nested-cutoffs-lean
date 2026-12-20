import NestedVerification.ModelProof
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
noncomputable section
namespace Nested
open Set Real Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 1200000

def rise (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => a * rise (a+1) j

def count (a : ℝ) (j : ℕ) (u : ℝ) :=
  (rise a j / j.factorial * X u ^ j) / exp (a*u)

def total : Pay := fun _ _ x => x
lemma totalOK : Admissible total := ⟨fun _ => continuous_snd,fun _ _ => monotone_id,fun _ _ _ e => e⟩
lemma risePos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < rise a j := by
  induction j generalizing a with
  | zero => exact one_pos
  | succ j ih => rw [rise];exact mul_pos ha (ih (by linarith))

lemma countC (a : ℝ) (j : ℕ) : Continuous (count a j) := by
  unfold count X;apply Continuous.div; fun_prop;fun_prop;intro;positivity

lemma birth (a : ℝ) (j : ℕ) (u : ℝ) :
    (∫ t in (0:ℝ)..u, density a t * count (a+1) j t) =
      rise a (j+1) / (j+1).factorial * X u ^ (j+1) := by
  let f := fun t => rise a (j+1) / (j+1).factorial * X t ^ (j+1)
  have d (t : ℝ) : HasDerivAt f (density a t * count (a+1) j t) t := by
    have x : HasDerivAt X (exp (-t)) t := by
      convert (hasDerivAt_id' t).neg.exp.const_sub 1 using 1;ring
    convert (x.pow (j+1)).const_mul (rise a (j+1) / (j+1).factorial : ℝ) using 1
    unfold count density
    rw [Nat.factorial_succ,rise,Nat.add_sub_cancel,add_mul a 1,one_mul,Real.exp_add,exp_neg]
    push_cast
    have h := Nat.factorial_pos j
    field_simp;ring
  have v := integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    (((density_cont a).mul (countC (a+1) j)).intervalIntegrable (μ:=volume) 0 u)
  simpa [f,X] using v

def partialMass (a : ℝ) (n : ℕ) (u : ℝ) := ∑ j ∈ Finset.range n, count a j u
lemma pmC (a : ℝ) (n : ℕ) : Continuous (partialMass a n) := by
  unfold partialMass; exact continuous_finset_sum _ fun i _ => countC a i

lemma pmstep (a : ℝ) (n : ℕ) (u : ℝ) :
    partialMass a (n+1) u = integrate a 1 (partialMass (a+1) n) u := by
  induction n with
  | zero => simp [partialMass,count,integrate,rise]
  | succ n ih =>
    have e (b : ℝ) (m : ℕ) : partialMass b (m+1) = fun t => partialMass b m t + count b m t := by
      funext t; simp [partialMass,Finset.sum_range_succ]
    rw [e a (n+1)];dsimp only;rw [ih,e (a+1) n]
    unfold integrate
    simp only [mul_add]
    rw [integral_add (((density_cont a).mul (pmC (a+1) n)).intervalIntegrable _ _)
      (((density_cont a).mul (countC (a+1) n)).intervalIntegrable _ _),birth]
    unfold count;ring

lemma pmiter (a : ℝ) (n k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    iter a 1 total n k u = partialMass (k+a) n u := by
  induction n generalizing k u with
  | zero => simp [iter,partialMass]
  | succ n ih =>
    rw [iter,renew,pmstep,max_eq_left hu]
    unfold integrate
    congr 2
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hu] at ht
    simp only [total,ih _ ht.1,Nat.cast_add,Nat.cast_one]
    rw [show (k:ℝ)+1+a=k+a+1 by ring]

lemma completeMass {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    raw a 1 total 0 u = 1 := by
  have d : (1:ℝ) ∈ Icc 0 1 := by simp
  let F := raw a 1 total
  have e : 1-F (1-1) u ≤ 0 := by
    refine fence (fun k t => 1-F (k-1) t)
      (fun k t => -(((k-1:ℕ):ℝ)+a)*(F (k-1+1) t-F (k-1) t))
      u 1 (a+2) hu (by positivity) ?_ ?_ ?_ ?_ 1 le_rfl
    · intro k _;simp [F,raw0]
    · intro k _ t ht;exact sub_le_self _ (rawB ha.le d totalOK _ ht.1).1
    · intro k _ t ht
      simpa only [total,neg_mul,one_mul] using (rawD ha.le d totalOK (k-1) ht.1).const_sub 1
    intro k hk t ht z hz he hl
    dsimp only at he hl ⊢
    rw [Nat.add_sub_cancel] at hl
    rw [Nat.sub_add_cancel hk]
    have kp : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h : F (k-1) t - F k t ≤ z := by linarith
    have v := mul_le_mul_of_nonneg_left h (show 0 ≤ ((k-1:ℕ):ℝ)+a by positivity)
    rw [Nat.cast_sub hk,Nat.cast_one] at v ⊢
    linarith only [v,hz,mul_nonneg (sub_nonneg.mpr kp) (mul_pos ha hz).le,
      mul_le_mul_of_nonneg_right kp hz.le]
  exact le_antisymm (rawB ha.le d totalOK _ hu).2 (sub_nonpos.mp e)

lemma countSum {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun j => count a j u) 1 := by
  have e (j : ℕ) : 0 ≤ count a j u := by
    have x : 0 ≤ X u := by simpa [X] using X_mono.monotone hu
    have r := risePos ha j
    unfold count;positivity
  apply (hasSum_iff_tendsto_nat_of_nonneg e 1).mpr
  have l := itlim ha.le (by simp : (1:ℝ) ∈ Icc 0 1) totalOK 0 u
  rw [rawEq ha.le (by simp) totalOK 0 hu,completeMass ha hu] at l
  simpa only [pmiter a _ 0 hu,Nat.cast_zero,zero_add,partialMass] using l
end Nested
