import NestedVerification.Renewal
noncomputable section
namespace Nested
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1200000

structure Params (θ ν : ℝ) : Prop where
  ht : 0 < θ
  hn : 0 ≤ ν
  gap : ν < θ

def hit (θ : ℝ) (k : ℕ) := θ / (k+θ)
def no (θ : ℝ) : Pay := fun k _ x => (1-hit θ k)*x
def surv (θ ν : ℝ) := raw ν 1 (no θ)
def action (θ ν : ℝ) (opt : Bool) : Pay := fun k t x =>
  (1-hit θ k)*x + hit θ k*(if opt then max (sol ν 1 (no θ) (k+1) t) x else sol ν 1 (no θ) (k+1) t)
def value (θ ν : ℝ) (opt : Bool) := raw ν 0 (action θ ν opt)
def coef (θ ν : ℝ) : Family := fun k u => (k+ν)*surv θ ν (k+1) u/((k+θ)*surv θ ν k u)
def rate (θ ν : ℝ) (k : ℕ) := (k+ν)*hit θ k
def driftS (θ ν : ℝ) (k : ℕ) (u : ℝ) :=
  (k+ν)*((1-hit θ k)*surv θ ν (k+1) u-surv θ ν k u)

variable {θ ν : ℝ}
namespace Params
variable (h : Params θ ν)
include h

lemma hp (k : ℕ) : 0 < hit θ k ∧ hit θ k ≤ 1 := by
  have t := h.ht
  unfold hit;exact ⟨by positivity,(div_le_one (by positivity)).mpr (by simp)⟩

lemma inc (k : ℕ) : rate θ ν k < rate θ ν (k+1) := by
  have t := h.ht
  unfold rate hit
  rw [←mul_div_assoc,←mul_div_assoc]
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos t (sub_pos.mpr h.gap)]

lemma rateB (k : ℕ) (hk : 1 ≤ k) : 0 < rate θ ν 1 ∧ rate θ ν 1 ≤ rate θ ν k ∧ rate θ ν k ≤ θ := by
  have t := h.ht
  have n := h.hn
  refine ⟨mul_pos (by norm_num;linarith) (h.hp 1).1,
    (strictMono_nat_of_lt_succ h.inc).monotone hk,?_⟩
  unfold rate hit;rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left h.gap t]

lemma admS : Admissible (no θ) where
  cont _ := continuous_const.mul continuous_snd
  mono k _ := fun _ _ a => mul_le_mul_of_nonneg_left a (sub_nonneg.mpr (h.hp k).2)
  prob k _ _ e := ⟨mul_nonneg (sub_nonneg.mpr (h.hp k).2) e.1,
      (mul_le_of_le_one_right (sub_nonneg.mpr (h.hp k).2) e.2).trans (sub_le_self _ (h.hp k).1.le)⟩

lemma admV (o : Bool) : Admissible (action θ ν o) where
  cont k := by
    have c := (solcont h.hn (show (1:ℝ) ∈ Icc 0 1 by simp) h.admS (k+1)).comp
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
    cases o
    · exact (continuous_const.mul continuous_snd).add (continuous_const.mul c)
    · exact (continuous_const.mul continuous_snd).add (continuous_const.mul (c.max continuous_snd))
  mono k t := by
    intro x y e
    apply add_le_add (mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (h.hp k).2))
    apply mul_le_mul_of_nonneg_left _ (h.hp k).1.le
    split
    · exact max_le_max le_rfl e
    · exact le_rfl
  prob k t x e := by
    have z := sprob h.hn (show (1:ℝ) ∈ Icc 0 1 by simp) h.admS (k+1) t
    have y : (if o then max (sol ν 1 (no θ) (k+1) t) x else sol ν 1 (no θ) (k+1) t) ∈ Icc (0:ℝ) 1 := by
      split
      · exact ⟨z.1.trans (le_max_left _ _),max_le z.2 e.2⟩
      · exact z
    have a := sub_nonneg.mpr (h.hp k).2
    have b := (h.hp k).1.le
    exact ⟨add_nonneg (mul_nonneg a e.1) (mul_nonneg b y.1),
      (add_le_add (mul_le_of_le_one_right a e.2) (mul_le_of_le_one_right b y.2)).trans (by linarith)⟩

lemma sb (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : surv θ ν k u ∈ Ioc (0:ℝ) 1 := by
  have n := h.hn
  have d : (1:ℝ) ∈ Icc 0 1 := by simp
  have e := (bounds (add_nonneg (Nat.cast_nonneg k) n) d hu
    (acomp h.admS k (solcont n d h.admS (k+1))) (fun t => h.admS.prob _ _ _ (sprob n d h.admS _ t))).2
  exact ⟨(div_pos one_pos (exp_pos _)).trans_le e,(rawB n d h.admS k hu).2⟩

lemma vb (o : Bool) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : value θ ν o k u ∈ Icc (0:ℝ) 1 :=
  rawB h.hn (by simp) (h.admV o) k hu

lemma sd (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (surv θ ν k) (driftS θ ν k u) u :=
  rawD h.hn (by simp) h.admS k hu

lemma vd (o : Bool) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (value θ ν o k) ((k+ν)*((1-hit θ k)*value θ ν o (k+1) u +
      hit θ k*(if o then max (surv θ ν (k+1) u) (value θ ν o (k+1) u)
      else surv θ ν (k+1) u) - value θ ν o k u)) u := by
  have e := rawD h.hn (show (0:ℝ) ∈ Icc 0 1 by simp) (h.admV o) k hu
  unfold action at e
  rw [rawEq h.hn (by simp) h.admS (k+1) hu] at e
  exact e

lemma decreasing (j : ℕ) (hj : 1 ≤ j) (U : ℝ) (hu : 0 ≤ U) :
    surv θ ν (j+1) U ≤ surv θ ν j U := by
  apply sub_nonpos.mp
  refine fence (fun k t => surv θ ν (k+1) t - surv θ ν k t)
    (fun k t => driftS θ ν (k+1) t - driftS θ ν k t) U 1 (4+ν) hu
    (by linarith [h.hn]) (fun k _ => by simp [surv,raw0]) ?_
    (fun k _ u a => (h.sd _ a.1).sub (h.sd _ a.1)) ?_ j hj
  · intro k _ u a; exact (sub_le_self _ (h.sb k a.1).1.le).trans (h.sb _ a.1).2
  intro k hk u a z hz he hl
  have c := h.inc k
  have r := h.rateB (k+1) (by omega)
  have p : 0 ≤ ((k+1:ℕ):ℝ)+ν-rate θ ν (k+1) := by
    unfold rate; exact sub_nonneg.mpr (mul_le_of_le_one_right (add_nonneg (Nat.cast_nonneg _) h.hn) (h.hp _).2)
  have x := mul_le_mul_of_nonneg_left hl p
  have y := mul_lt_mul_of_pos_right c (h.sb (k+1) a.1).1
  have l : (1:ℝ) ≤ k := by exact_mod_cast hk
  have zz := mul_nonneg (sub_nonneg.mpr l) (mul_nonneg h.hn hz.le)
  have t := mul_nonneg (r.1.trans_le r.2.1).le (mul_nonneg (add_nonneg (Nat.cast_nonneg k) zero_le_one) hz.le)
  unfold driftS
  unfold rate at x y t
  push_cast at x y t ⊢
  have ee := congrArg (fun w => ((k:ℝ)+ν)*w) he
  dsimp only at ee
  have zz2 : 0 ≤ (k:ℝ)*z := by positivity
  linarith only [x,y,zz,t,ee,zz2,mul_le_mul_of_nonneg_right l hz.le,hz]
end Params
end Nested
