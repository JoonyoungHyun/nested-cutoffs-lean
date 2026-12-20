import NestedVerification.Priors
noncomputable section
namespace Nested
open Real Set Filter
set_option maxHeartbeats 1600000

/-- For a chronological list of observed times and j unseen points, multiply
successive minimum densities, then require all unseen points to exceed t. -/
def likelihood (t : ℝ) (j : ℕ) : ℝ → List ℝ → ℝ
  | r, [] => ((1-t)/(1-r))^j
  | r, s::ss => firstDensity (ss.length+j) r s * likelihood t j s ss

lemma simplex (t : ℝ) (j : ℕ) (r : ℝ) (xs : List ℝ)
    (hr : r < 1) (hx : ∀ s ∈ xs, s < 1) :
    likelihood t j r xs = ((xs.length+j).factorial:ℝ)/j.factorial *
      (1-t)^j / (1-r)^(xs.length+j) := by
  have fj := Nat.factorial_pos j
  induction xs generalizing r with
  | nil => simp [likelihood,div_pow,div_self (by positivity : (j.factorial:ℝ) ≠ 0)]
  | cons s ss ih =>
    have hs := hx s (by simp)
    rw [likelihood,ih s hs (fun a ha => hx a (by simp [ha])),List.length_cons,
        show ss.length+1+j=ss.length+j+1 by omega,Nat.factorial_succ,pow_succ]
    unfold firstDensity
    rw [div_pow]
    have := sub_pos.mpr hr
    have := sub_pos.mpr hs
    push_cast;field_simp;ring

variable {ν q t : ℝ}
lemma historyFactor (ν : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (xs : List ℝ) (hx : ∀ s ∈ xs, s < 1) (hk : 1 ≤ xs.length) (j : ℕ) :
    prior ν q (xs.length+j) * likelihood t j 0 xs =
    (xs.length.factorial / t^xs.length * evidence ν q t xs.length) *
      count (xs.length+ν) j (clock q t) := by
  rw [mul_assoc,←joint_factor ν hq ⟨ht.1.le,ht.2⟩ _ hk,simplex t j 0 xs (by norm_num) hx]
  have e := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right xs.length j)
  rw [Nat.add_sub_cancel_left] at e
  rw [←e];unfold joint
  have a := ht.1
  have b := Nat.factorial_pos j
  push_cast;field_simp;ring

lemma marginalFirst (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc t 1) {a : ℝ} (ha : 0 < a) :
    HasSum (fun j => count a (j+1) (clock q t) * firstDensity j t s)
      (q*exp (clock q s) * (density a (clock q s)/exp (a*clock q t))) := by
  simp_rw [firstFactor hq ht hs]
  simpa using (countSum (by linarith : 0 < a+1) (posclock hq ⟨ht.1.trans hs.1,hs.2⟩)).mul_left
    (q*exp (clock q s) * (density a (clock q s)/exp (a*clock q t)))

lemma prior_nonneg (hn : 0 ≤ ν) (hq : q ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    0 ≤ prior ν q n := by
  cases n with
  | zero => unfold prior;split <;> simp [count,rise]; positivity
  | succ n => exact (prior_pos hn hq _ (by omega)).le

open intervalIntegral MeasureTheory
def arrival (a q t s : ℝ) :=
  q*exp (clock q s) * (density a (clock q s)/exp (a*clock q t))

theorem calendarKernel (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (a d : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    integrate a d f (clock q t) = d * count a 0 (clock q t) +
      ∫ s in t..(1:ℝ), arrival a q t s * f (clock q s) := by
  let F := fun s => -(∫ x in (0:ℝ)..clock q s, density a x * f x)/exp (a*clock q t)
  have c := (density_cont a).mul hf
  have sub : ∀ s ∈ uIcc t 1, s ∈ Icc (0:ℝ) 1 := by
    rw [uIcc_of_le ht.2];exact fun s h => ⟨ht.1.trans h.1,h.2⟩
  have dF (s : ℝ) (hs : s ∈ uIcc t 1) :
      HasDerivAt F (arrival a q t s * f (clock q s)) s := by
    have r := integral_hasDerivAt_right (c.intervalIntegrable 0 (clock q s))
      (c.stronglyMeasurableAtFilter volume _) c.continuousAt
    convert ((r.comp s (clockD hq (sub s hs))).neg.div_const (exp (a*clock q t))) using 1
    unfold arrival;ring
  have cc : ContinuousOn (clock q) (uIcc t 1) :=
    fun s hs => (clockD hq (sub s hs)).continuousAt.continuousWithinAt
  have ii : ContinuousOn (fun s => arrival a q t s * f (clock q s)) (uIcc t 1) :=
    ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn cc)).mul (((density_cont a).comp_continuousOn cc).div_const _)).mul
      (hf.comp_continuousOn cc)
  rw [integral_eq_sub_of_hasDerivAt dF ii.intervalIntegrable]
  unfold F integrate count
  rw [show clock q 1=0 by simp [clock]]
  simp [rise];ring

end Nested
