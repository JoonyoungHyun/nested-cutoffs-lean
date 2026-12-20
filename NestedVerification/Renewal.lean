import NestedCutoffs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Nested
open Set Real Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 800000

abbrev Pay := ℕ → ℝ → ℝ → ℝ
structure Admissible (G : Pay) : Prop where
  cont : ∀ k, Continuous (fun x : ℝ × ℝ => G k x.1 x.2)
  mono : ∀ k t, Monotone (G k t)
  prob : ∀ k t x, x ∈ Icc (0:ℝ) 1 → G k t x ∈ Icc (0:ℝ) 1

def density (a t : ℝ) := a * exp (a*t)
def integrate (a d : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  (d + ∫ t in (0:ℝ)..u, density a t * f t) / exp (a*u)

lemma density_cont (a : ℝ) : Continuous (density a) := by unfold density; fun_prop
lemma mass (a u : ℝ) : (∫ t in (0:ℝ)..u, density a t) = exp (a*u)-1 := by
  have h (x : ℝ) : HasDerivAt (fun t => exp (a*t)) (density a x) x := by
    convert ((hasDerivAt_id' x).const_mul a).exp using 1
    unfold density;ring
  simpa using integral_eq_sub_of_hasDerivAt (a:=0) (b:=u) (fun x _ => h x)
    ((density_cont a).intervalIntegrable 0 u)

lemma bounds {f : ℝ → ℝ} {a d u : ℝ} (ha : 0 ≤ a) (hd : d ∈ Icc (0:ℝ) 1)
    (hu : 0 ≤ u) (hf : Continuous f) (hb : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    integrate a d f u ∈ Icc (0:ℝ) 1 ∧ d/exp (a*u) ≤ integrate a d f u := by
  have h (t : ℝ) := mul_nonneg ha (exp_pos (a*t)).le
  have l : 0 ≤ ∫ t in (0:ℝ)..u, density a t * f t :=
    integral_nonneg hu fun t _ => mul_nonneg (h t) (hb t).1
  have v := integral_mono_on (μ:=volume) hu (((density_cont a).mul hf).intervalIntegrable 0 u)
    ((density_cont a).intervalIntegrable 0 u) (fun t _ => mul_le_of_le_one_right (h t) (hb t).2)
  rw [mass] at v
  unfold integrate
  exact ⟨⟨div_nonneg (add_nonneg hd.1 l) (exp_pos _).le,
    (div_le_one (exp_pos _)).mpr (by linarith [hd.2])⟩,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right l) (exp_pos _).le⟩

lemma intdiff {f : ℝ → ℝ} (a d u : ℝ) (hf : Continuous f) :
    HasDerivAt (integrate a d f) (a*(f u-integrate a d f u)) u := by
  have c := (density_cont a).mul hf
  have r := integral_hasDerivAt_right (c.intervalIntegrable 0 u)
    (c.stronglyMeasurableAtFilter volume _) c.continuousAt
  convert (r.const_add d).div ((hasDerivAt_id' u).const_mul a).exp (exp_pos _).ne' using 1
  unfold integrate density;field_simp;ring

def renew (ν d : ℝ) (G : Pay) (v : Family) : Family :=
  fun k t => integrate (k+ν) d (fun s => G k s (v (k+1) s)) (max t 0)

def iter (ν d : ℝ) (G : Pay) : ℕ → Family
  | 0 => fun _ _ => 0
  | n+1 => renew ν d G (iter ν d G n)
def sol (ν d : ℝ) (G : Pay) : Family := fun k t => ⨆ n, iter ν d G n k t

variable {ν d : ℝ} {G : Pay}
lemma acomp (g : Admissible G) (k : ℕ) {f : ℝ → ℝ} (c : Continuous f) :
    Continuous (fun s => G k s (f s)) := (g.cont k).comp (continuous_id.prodMk c)

lemma itcont (ν d : ℝ) (g : Admissible G) (n k : ℕ) : Continuous (iter ν d G n k) := by
  induction n generalizing k with
  | zero => exact continuous_const
  | succ n ih =>
    exact (show Continuous (integrate (k+ν) d (fun s => G k s (iter ν d G n (k+1) s))) from
      continuous_iff_continuousAt.mpr fun u => (intdiff _ _ _ (acomp g k (ih _))).continuousAt).comp
        (continuous_id.max continuous_const)

lemma itprob (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (n k : ℕ) (u : ℝ) :
    iter ν d G n k u ∈ Icc (0:ℝ) 1 := by
  induction n generalizing k u with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ n ih =>
    exact (bounds (add_nonneg (Nat.cast_nonneg k) hn) hd (le_max_right u 0)
      (acomp g k (itcont ν d g n (k+1))) (fun t => g.prob _ _ _ (ih _ _))).1

lemma itmono (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (n k : ℕ) (u : ℝ) :
    iter ν d G n k u ≤ iter ν d G (n+1) k u := by
  induction n generalizing k u with
  | zero => exact (itprob hn hd g 1 k u).1
  | succ n ih =>
    change renew ν d G (iter ν d G n) k u ≤ renew ν d G (iter ν d G (n+1)) k u
    unfold renew integrate
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply add_le_add_left
    apply integral_mono_on (le_max_right _ _)
    · exact ((density_cont _).mul (acomp g k (itcont ν d g n _))).intervalIntegrable _ _
    · exact ((density_cont _).mul (acomp g k (itcont ν d g (n+1) _))).intervalIntegrable _ _
    · intro t _
      apply mul_le_mul_of_nonneg_left (g.mono k t (ih _ _))
      unfold density;positivity

lemma itlim (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) (u : ℝ) :
    Tendsto (fun n => iter ν d G n k u) atTop (𝓝 (sol ν d G k u)) := by
  apply tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => itmono hn hd g n k u))
  exact ⟨1, forall_mem_range.mpr fun n => (itprob hn hd g n k u).2⟩

lemma sprob (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) (u : ℝ) :
    sol ν d G k u ∈ Icc (0:ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (itlim hn hd g k u) (Eventually.of_forall fun n => itprob hn hd g n k u)

def raw (ν d : ℝ) (G : Pay) : Family :=
  fun k => integrate (k+ν) d (fun t => G k t (sol ν d G (k+1) t))

lemma fixed (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) (u : ℝ) :
    sol ν d G k u = raw ν d G k (max u 0) := by
  let a := (k:ℝ)+ν
  have ha : 0 ≤ a := add_nonneg (Nat.cast_nonneg _) hn
  have t := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ:=volume) (a:=0) (b:=max u 0) (l:=atTop)
    (F:=fun n t => density a t * G k t (iter ν d G n (k+1) t))
    (f:=fun t => density a t * G k t (sol ν d G (k+1) t))
    (density a)
    (Eventually.of_forall fun n => ((density_cont a).mul
      (acomp g k (itcont ν d g n _))).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
      have h := g.prob k t _ (itprob hn hd g n (k+1) t)
      have r : 0 ≤ density a t := mul_nonneg ha (exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg r h.1)]
      exact mul_le_of_le_one_right r h.2)
    ((density_cont a).intervalIntegrable _ _)
    (Eventually.of_forall fun t _ => tendsto_const_nhds.mul
      (((g.cont k).tendsto _).comp (tendsto_const_nhds.prodMk_nhds (itlim hn hd g (k+1) t))))
  exact tendsto_nhds_unique ((itlim hn hd g k u).comp (tendsto_add_atTop_nat 1))
    ((tendsto_const_nhds.add t).div_const (exp (a*max u 0)))

lemma solcont (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) :
    Continuous (sol ν d G k) := by
  let a := (k:ℝ)+ν
  let f := fun t => density a t * G k t (sol ν d G (k+1) t)
  have m : Measurable (sol ν d G (k+1)) :=
    measurable_of_tendsto_metrizable (fun n => (itcont ν d g n (k+1)).measurable)
      (tendsto_pi_nhds.mpr fun x => itlim hn hd g (k+1) x)
  have mf : Measurable f := (density_cont a).measurable.mul
    ((g.cont k).measurable.comp (measurable_id.prodMk m))
  have h (x y : ℝ) : IntervalIntegrable f volume x y := by
    apply ((density_cont a).intervalIntegrable x y).mono_fun' mf.aestronglyMeasurable
    filter_upwards with t
    have r : 0 ≤ density a t := mul_nonneg (add_nonneg (Nat.cast_nonneg k) hn) (exp_pos _).le
    have z := g.prob k t _ (sprob hn hd g (k+1) t)
    unfold f;rw [Real.norm_of_nonneg (mul_nonneg r z.1)]
    exact mul_le_of_le_one_right r z.2
  rw [show sol ν d G k = fun u => raw ν d G k (max u 0) from funext (fixed hn hd g k)]
  have c : Continuous (raw ν d G k) := (continuous_const.add (continuous_primitive h 0)).div
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (fun _ => (exp_pos _).ne')
  exact c.comp (continuous_id.max continuous_const)

lemma rawEq (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    sol ν d G k u = raw ν d G k u := by rw [fixed hn hd g k u,max_eq_left hu]

lemma rawD (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (raw ν d G k) ((k+ν)*(G k u (raw ν d G (k+1) u)-raw ν d G k u)) u := by
  rw [←rawEq hn hd g (k+1) hu]
  exact intdiff _ _ u (acomp g k (solcont hn hd g _))

lemma raw0 (k : ℕ) : raw ν d G k 0 = d := by simp [raw,integrate]
lemma rawB (hn : 0 ≤ ν) (hd : d ∈ Icc (0:ℝ) 1) (g : Admissible G) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    raw ν d G k u ∈ Icc (0:ℝ) 1 := by rw [←rawEq hn hd g k hu];exact sprob hn hd g _ _
end Nested
