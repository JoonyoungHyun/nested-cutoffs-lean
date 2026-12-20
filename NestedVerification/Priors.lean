import NestedVerification.Counts
noncomputable section
namespace Nested
open Real Set Filter MeasureTheory intervalIntegral
set_option maxHeartbeats 1400000

def clock (q t : ℝ) := -log (1-q*(1-t))
def prior (ν q : ℝ) (n : ℕ) :=
  if ν=0 then (q^n/n)/(-log (1-q)) else count ν n (clock q 0)
def joint (ν q t : ℝ) (k j : ℕ) :=
  prior ν q (k+j) * (↑((k+j).choose k):ℝ) * t^k * (1-t)^j
def evidence (ν q t : ℝ) (k : ℕ) :=
  prior ν q k * t^k * exp ((k+ν)*clock q t)

variable {ν q t : ℝ}
lemma xclock (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    X (clock q t) = q*(1-t) := by
  unfold X clock
  rw [neg_neg,exp_log (by nlinarith [hq.1,hq.2,ht.1])];ring

lemma posclock (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ clock q t := by
  apply X_mono.le_iff_le.mp
  rw [xclock hq ht,show X 0=0 by simp [X]]
  exact mul_nonneg hq.1.le (sub_nonneg.mpr ht.2)

lemma prior_sum (hn : 0 ≤ ν) (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (prior ν q) 1 := by
  by_cases e : ν=0
  · have l := Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos hq.1]; exact hq.2 : |q| < 1)
    have nz : -log (1-q) ≠ 0 := neg_ne_zero.mpr (log_neg (by linarith [hq.2]) (by linarith [hq.1])).ne
    apply (hasSum_nat_add_iff' 1).mp
    simpa [prior,e,div_self nz] using l.div_const (-log (1-q))
  · have eq : prior ν q = fun n => count ν n (clock q 0) := by funext n;simp [prior,e]
    rw [eq];exact countSum (hn.lt_of_ne (Ne.symm e)) (posclock hq (show (0:ℝ) ∈ Icc 0 1 by simp))

lemma rise_last (ν : ℝ) (n : ℕ) : rise ν (n+1) = rise ν n*(n+ν) := by
  induction n generalizing ν with
  | zero => simp [rise]
  | succ n ih =>
    rw [rise,ih,show rise ν (n+1) = ν * rise (ν+1) n from rfl];push_cast;ring

lemma prior_step (hq : q ∈ Ioo (0:ℝ) 1) (ν : ℝ) (n : ℕ) (h : 1 ≤ n) :
    prior ν q (n+1)*(n+1:ℝ) = prior ν q n*(n+ν)*q := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast h
  unfold prior
  split
  · have ln := (log_neg (by linarith [hq.2] : 0 < 1-q) (by linarith [hq.1])).ne;subst ν;push_cast;rw [pow_succ];field_simp;ring
  · unfold count;rw [rise_last,Nat.factorial_succ,pow_succ,xclock hq (by simp)]
    have := Nat.factorial_pos n
    push_cast;field_simp;ring

lemma prior_pos (hn : 0 ≤ ν) (hq : q ∈ Ioo (0:ℝ) 1) (k : ℕ) (hk : 1 ≤ k) :
    0 < prior ν q k := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have e := hq.1
  unfold prior
  split
  · exact div_pos (by positivity) (neg_pos.mpr (log_neg (by linarith [hq.2]) (by linarith)))
  · rename_i h
    have r := risePos (hn.lt_of_ne (Ne.symm h)) k
    have l := Nat.factorial_pos k
    unfold count;rw [xclock hq (by simp),sub_zero];positivity

lemma joint_factor (ν : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    joint ν q t k j = evidence ν q t k * count (k+ν) j (clock q t) := by
  have r : prior ν q (k+j)*(↑((k+j).choose k):ℝ) =
      prior ν q k*(rise (k+ν) j / j.factorial)*q^j := by
    induction j with
    | zero => simp [rise]
    | succ j ih =>
      have a := prior_step hq ν (k+j) (by omega)
      have b := Nat.succ_mul_choose_eq (k+j) j
      rw [Nat.choose_symm_of_eq_add (show k+j=j+k by omega),
          Nat.choose_symm_of_eq_add (show (k+j).succ=j.succ+k by omega)] at b
      have d : ((k:ℝ)+j+1)*↑((k+j).choose k) =
          (↑((k+(j+1)).choose k):ℝ)*(j+1) := by exact_mod_cast b
      push_cast at a
      rw [rise_last,Nat.factorial_succ,pow_succ]
      push_cast
      have := Nat.factorial_pos j
      have w : (↑((k+(j+1)).choose k):ℝ) =
          ((k:ℝ)+j+1)*↑((k+j).choose k)/(j+1) := (eq_div_iff (by positivity)).mpr d.symm
      rw [w]
      calc
        _ = prior ν q (k+j)*↑((k+j).choose k)*((k:ℝ)+j+ν)*q/(j+1) := by
          rw [←mul_div_assoc,←mul_assoc,Nat.add_assoc k j 1 |>.symm,a];ring
        _ = _ := by rw [ih];field_simp;ring
  unfold joint evidence count
  rw [r,xclock hq ht,mul_pow]
  field_simp;ring

lemma posterior (hn : 0 ≤ ν) (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    0 < evidence ν q t k ∧ HasSum (joint ν q t k) (evidence ν q t k) ∧
    ∀ j, joint ν q t k j / evidence ν q t k = count (k+ν) j (clock q t) := by
  have a := prior_pos hn hq k hk
  have b := ht.1
  have p : 0 < evidence ν q t k := by unfold evidence;positivity
  have l : t ∈ Icc (0:ℝ) 1 := ⟨b.le,ht.2⟩
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  refine ⟨p,?_,?_⟩
  · have e := (countSum (add_pos_of_pos_of_nonneg kp hn) (posclock hq l)).mul_left (evidence ν q t k)
    rw [mul_one] at e
    simpa only [funext (joint_factor ν hq l k hk)] using e
  · intro j;rw [joint_factor ν hq l k hk,mul_div_cancel_left₀ _ p.ne']

def firstDensity (j : ℕ) (t s : ℝ) := ((j:ℝ)+1)/(1-t)*((1-s)/(1-t))^j

lemma firstLaw (j : ℕ) (ht : t < 1) (s : ℝ) :
    (∫ r in t..s, firstDensity j t r) = 1 - ((1-s)/(1-t))^(j+1) := by
  have d (r : ℝ) : HasDerivAt (fun x : ℝ => 1-((1-x)/(1-t))^(j+1)) (firstDensity j t r) r := by
    convert ((((hasDerivAt_id' r).const_sub 1).div_const (1-t)).pow (j+1)).const_sub 1 using 1
    unfold firstDensity;rw [Nat.add_sub_cancel];push_cast;ring
  have c : Continuous (firstDensity j t) := by unfold firstDensity;fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun r _ => d r) (c.intervalIntegrable t s)]
  simp [div_self (sub_ne_zero.mpr ht.ne')]

lemma clockD (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (clock q) (-(q*exp (clock q t))) t := by
  have p : 0 < 1-q*(1-t) := by nlinarith [hq.1,hq.2,ht.1]
  convert (((((hasDerivAt_id' t).const_sub 1).const_mul q).const_sub 1).log p.ne').neg using 1
  unfold clock;rw [exp_neg,exp_log p];ring

lemma firstFactor (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    {s : ℝ} (hs : s ∈ Icc t 1) (a : ℝ) (j : ℕ) :
    count a (j+1) (clock q t) * firstDensity j t s =
      q*exp (clock q s) * (density a (clock q s)/exp (a*clock q t)) *
        count (a+1) j (clock q s) := by
  unfold count firstDensity density
  rw [xclock hq ⟨ht.1,ht.2.le⟩,xclock hq ⟨ht.1.trans hs.1,hs.2⟩,rise,Nat.factorial_succ,
    pow_succ,mul_pow,mul_pow,div_pow,add_mul a 1,one_mul,Real.exp_add]
  have p := sub_pos.mpr ht.2
  have f := Nat.factorial_pos j
  push_cast;field_simp;ring

lemma arrivalPosterior (hn : 0 ≤ ν) (hq : q ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    ((k:ℝ)/t * joint ν q t k j) / (k/t * evidence ν q t k) = count (k+ν) j (clock q t) := by
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  rw [mul_div_mul_left _ _ (div_pos kp ht.1).ne']
  exact (posterior hn hq ht k hk).2.2 j
end Nested
