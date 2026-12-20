import NestedVerification.Counts
noncomputable section
namespace Nested
open Set Real Filter MeasureTheory intervalIntegral
open scoped Topology
set_option maxHeartbeats 1400000
abbrev History := List (ℝ × Bool)
abbrev Rule := History → ℕ → ℝ → Bool
abbrev Score := History → Family
def branch (θ ν : ℝ) (pol : Rule) (W : Score) (l : History) (k : ℕ) (t : ℝ) :=
  (1-hit θ k)*W ((t,false)::l) (k+1) t +
    hit θ k*(if pol l k t then sol ν 1 (no θ) (k+1) t else W ((t,true)::l) (k+1) t)

def play (θ ν : ℝ) (pol : Rule) : ℕ → Score
  | 0 => fun _ _ _ => 0
  | n+1 => fun l k u => integrate (k+ν) 0 (branch θ ν pol (play θ ν pol n) l k) (max u 0)

def Legal (θ ν : ℝ) (pol : Rule) := ∀ n l (k : ℕ) (x y : ℝ),
  IntervalIntegrable (fun t => density (k+ν) t * branch θ ν pol (play θ ν pol n) l k t) volume x y

abbrev best (θ ν : ℝ) := sol ν 0 (action θ ν true)
def greedy (θ ν : ℝ) : Rule := fun _ k t =>
  decide (best θ ν (k+1) t ≤ sol ν 1 (no θ) (k+1) t)
def optimalBranch (θ ν : ℝ) (k : ℕ) (t : ℝ) :=
  action θ ν true k t (best θ ν (k+1) t)

variable {θ ν : ℝ}
namespace Params
variable (h : Params θ ν)
include h

lemma baseCont (k : ℕ) : Continuous (optimalBranch θ ν k) :=
  acomp (h.admV true) k (solcont h.hn (by simp) (h.admV true) _)

lemma greedyFacts (n : ℕ) (l : History) (k : ℕ) :
    (∀ t, play θ ν (greedy θ ν) n l k t ∈ Icc (0:ℝ) 1) ∧
    Continuous (play θ ν (greedy θ ν) n l k) ∧
    (∀ l', play θ ν (greedy θ ν) n l k = play θ ν (greedy θ ν) n l' k) ∧
    ∀ m, n=m+1 → ∀ x y, IntervalIntegrable (fun t => density (k+ν) t * branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) m) l k t) volume x y := by
  induction n generalizing k l with
  | zero => simp [play,continuous_const]
  | succ n ih =>
    let a := (k:ℝ)+ν
    have ha : 0 ≤ a := add_nonneg (Nat.cast_nonneg k) h.hn
    let F := branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) n) l k
    let W := play θ ν (greedy θ ν) n [] (k+1)
    let S := sol ν 1 (no θ) (k+1)
    have e (b : History) (t : ℝ) : branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) n) b k t =
        (1-hit θ k)*W t+hit θ k*(if best θ ν (k+1) t ≤ S t then S t else W t) := by
      unfold branch
      rw [(ih ((t,false)::b) (k+1)).2.2.1 [],(ih ((t,true)::b) (k+1)).2.2.1 []]
      simp [S,W,greedy]
    have sc : Continuous S := solcont h.hn (by simp) h.admS _
    have wc : Continuous W := (ih [] _).2.1
    have bc : Continuous (best θ ν (k+1)) := solcont h.hn (by simp) (h.admV true) _
    have mf : Measurable F := by
      rw [show F = _ from funext (e l)]
      exact (measurable_const.mul wc.measurable).add (measurable_const.mul
        (sc.measurable.ite (measurableSet_le bc.measurable sc.measurable) wc.measurable))
    have fb (t : ℝ) : F t ∈ Icc (0:ℝ) 1 := by
      have p := (h.hp k).1.le
      have q := sub_nonneg.mpr (h.hp k).2
      have w : W t ∈ Icc (0:ℝ) 1 := (ih [] _).1 t
      have s : S t ∈ Icc (0:ℝ) 1 := sprob h.hn (by simp) h.admS _ _
      unfold F;rw [e];split
      · exact ⟨by exact add_nonneg (mul_nonneg q w.1) (mul_nonneg p s.1),
          by linarith [mul_le_of_le_one_right q w.2,mul_le_of_le_one_right p s.2]⟩
      · convert w using 1;ring_nf
    have ii (x y : ℝ) : IntervalIntegrable (fun t => density a t * F t) volume x y := by
      apply ((density_cont a).intervalIntegrable x y).mono_fun'
        (((density_cont a).measurable.mul mf).aestronglyMeasurable)
      filter_upwards with t
      have r : 0 ≤ density a t := mul_nonneg ha (exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg r (fb t).1)]
      exact mul_le_of_le_one_right r (fb t).2
    refine ⟨?_,?_,?_,?_⟩
    · intro u
      have hu := le_max_right u (0:ℝ)
      have r (t : ℝ) : 0 ≤ density a t := mul_nonneg ha (exp_pos _).le
      have z := integral_mono_on hu (ii 0 _) ((density_cont a).intervalIntegrable _ _)
        (fun t _ => mul_le_of_le_one_right (r t) (fb t).2)
      rw [mass] at z
      change integrate a 0 F (max u 0) ∈ _
      unfold integrate
      exact ⟨div_nonneg (add_nonneg le_rfl (integral_nonneg hu fun t _ => mul_nonneg (r t) (fb t).1))
        (exp_pos _).le,(div_le_one (exp_pos _)).mpr (by linarith)⟩
    · have c : Continuous (integrate a 0 F) := (continuous_const.add (continuous_primitive ii 0)).div
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)) (fun _ => (exp_pos _).ne')
      exact c.comp (continuous_id.max continuous_const)
    · intro l'
      have eq : branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) n) l k =
          branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) n) l' k :=
        funext fun t => (e l t).trans (e l' t).symm
      funext u;simp only [play,eq]
    · intro m hm;cases hm;exact ii

lemma legalGreedy : Legal θ ν (greedy θ ν) :=
  fun n l k => (h.greedyFacts (n+1) l k).2.2.2 n rfl

lemma upperPlay {pol : Rule} (hp : Legal θ ν pol) (n : ℕ) (l : History) (k : ℕ) (u : ℝ) :
    play θ ν pol n l k u ≤ best θ ν k u := by
  induction n generalizing k l u with
  | zero => exact (sprob h.hn (by simp) (h.admV true) k u).1
  | succ n ih =>
    unfold best
    rw [play,fixed h.hn (by simp) (h.admV true)]
    unfold raw integrate
    apply div_le_div_of_nonneg_right _ (exp_pos _).le
    apply add_le_add le_rfl
    apply integral_mono_on (le_max_right _ _) (hp n l k _ _)
      (((density_cont _).mul (h.baseCont k)).intervalIntegrable _ _)
    intro t _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) h.hn) (exp_pos _).le)
    simp only [branch,optimalBranch,action,if_true]
    apply add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _) (sub_nonneg.mpr (h.hp k).2))
    apply mul_le_mul_of_nonneg_left _ (h.hp k).1.le
    split
    · exact le_max_left _ _
    · exact (ih _ _ _).trans (le_max_right _ _)

lemma lowerPlay (n : ℕ) (l : History) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    best θ ν k u + partialMass (k+ν) n u ≤ play θ ν (greedy θ ν) n l k u + 1 := by
  induction n generalizing k l u with
  | zero => simpa [play,partialMass,best] using (sprob h.hn (by simp) (h.admV true) k u).2
  | succ n ih =>
    let a := (k:ℝ)+ν
    let F := branch θ ν (greedy θ ν) (play θ ν (greedy θ ν) n) l k
    have z := (density_cont a).intervalIntegrable (μ:=volume) 0 u
    have e : (∫ t in (0:ℝ)..u, density a t * optimalBranch θ ν k t) +
        (∫ t in (0:ℝ)..u, density a t * partialMass (a+1) n t) ≤
        (∫ t in (0:ℝ)..u, density a t * F t) + (∫ t in (0:ℝ)..u, density a t) := by
      have i := ((density_cont a).mul (h.baseCont k)).intervalIntegrable (μ:=volume) 0 u
      have j := ((density_cont a).mul (pmC (a+1) n)).intervalIntegrable (μ:=volume) 0 u
      have r : IntervalIntegrable (fun t => density a t * F t) volume 0 u := h.legalGreedy n l k 0 u
      rw [← integral_add i j,← integral_add r z]
      apply integral_mono_on hu (i.add j) (r.add z)
      intro t ht
      rw [←mul_add]
      apply le_trans (b := density a t * (F t + 1)) _ (by rw [mul_add,mul_one])
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (add_nonneg (Nat.cast_nonneg _) h.hn) (exp_pos _).le)
      have d := ih ((t,false)::l) (k+1) ht.1
      have b := ih ((t,true)::l) (k+1) ht.1
      have eq : ((k+1:ℕ):ℝ)+ν = a+1 := by unfold a;push_cast;ring
      rw [eq] at d b
      have p := (h.hp k).1.le
      have q := sub_nonneg.mpr (h.hp k).2
      have m : partialMass (a+1) n t ≤ 1 := by
        rw [←eq,←pmiter ν n (k+1) ht.1];exact (itprob h.hn (by simp) totalOK _ _ _).2
      have y : max (sol ν 1 (no θ) (k+1) t) (best θ ν (k+1) t) + partialMass (a+1) n t ≤
          (if greedy θ ν l k t then sol ν 1 (no θ) (k+1) t else
            play θ ν (greedy θ ν) n ((t,true)::l) (k+1) t) + 1 := by
        by_cases c : best θ ν (k+1) t ≤ sol ν 1 (no θ) (k+1) t
        · rw [max_eq_left c,if_pos (by simp [greedy,c])];exact add_le_add le_rfl m
        · rw [max_eq_right (le_of_not_ge c),if_neg (by simp [greedy,c])];exact b
      simp only [optimalBranch,action,if_true,F,branch]
      unfold best at y d
      linarith only [mul_le_mul_of_nonneg_left d q,mul_le_mul_of_nonneg_left y p]
    rw [mass] at e
    unfold best
    rw [rawEq h.hn (by simp) (h.admV true) k hu,pmstep];simp only [play,max_eq_left hu]
    change integrate a 0 (optimalBranch θ ν k) u + integrate a 1 (partialMass (a+1) n) u ≤ integrate a 0 F u + 1
    unfold integrate
    rw [←add_div,div_le_iff₀ (exp_pos _),add_mul,div_mul_cancel₀ _ (exp_pos _).ne']
    linarith

theorem optimal (l : History) (k : ℕ) (hk : 1 ≤ k) {u : ℝ} (hu : 0 ≤ u) :
    Legal θ ν (greedy θ ν) ∧
    Tendsto (fun n => play θ ν (greedy θ ν) n l k u) atTop (𝓝 (value θ ν true k u)) ∧
    ∀ pol, Legal θ ν pol → ∀ n, play θ ν pol n l k u ≤ value θ ν true k u := by
  have eq : value θ ν true k u = best θ ν k u := (rawEq h.hn (by simp) (h.admV true) k hu).symm
  rw [eq]
  refine ⟨h.legalGreedy,?_,fun _ hp n => h.upperPlay hp n l k u⟩
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have m : Tendsto (fun n => partialMass (k+ν) n u) atTop (𝓝 1) :=
    (countSum (add_pos_of_pos_of_nonneg kp h.hn) hu).tendsto_sum_nat
  have b := (m.const_add (best θ ν k u)).sub_const 1
  rw [add_sub_cancel_right] at b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le b tendsto_const_nhds
    (fun n => sub_le_iff_le_add.mpr (h.lowerPlay n l k hu))
    (fun n => h.upperPlay h.legalGreedy n l k u)
end Params
end Nested
