-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Tests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace BandSum

variable {n d : ℕ} {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]

/-- Hölder for the counting measure, raised to the integral power before summing moments. -/
private theorem weighted_sum (w y z : ℕ → ℝ≥0∞)
    (h : ∀ j, z j ^ (d+1) ≤ w j ^ d * y j) :
    (∑' j, z j) ^ (d+1) ≤ (∑' j, w j) ^ d * ∑' j, y j := by
  let p := (d : ℝ) / (d+1 : ℕ)
  let q := 1 / ((d+1 : ℕ) : ℝ)
  have hq : ((d+1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← add_div, ← Nat.cast_succ, div_self hq]
  have hpow (a b : ℝ≥0∞) : (a ^ p * b ^ q) ^ (d+1) = a ^ d * b := by
    rw [mul_pow, ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast,
      div_mul_cancel₀ _ hq, div_mul_cancel₀ _ hq, ENNReal.rpow_natCast, ENNReal.rpow_one]
  have hsum := ENNReal.lintegral_mul_norm_pow_le
    (μ := Measure.count) (measurable_of_countable w).aemeasurable
    (measurable_of_countable y).aemeasurable (by unfold p; positivity)
    (by unfold q; positivity) hpq
  simp only [lintegral_count] at hsum
  rw [← hpow]
  apply pow_le_pow_left₀ bot_le
  refine le_trans (tsum_le_tsum ?_) hsum
  intro j
  change z j ≤ w j ^ p * y j ^ q
  apply (ENNReal.rpow_le_rpow_iff (show 0 < ((d+1 : ℕ) : ℝ) by positivity)).mp
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast, hpow]
  exact h j

private theorem sum_moments (μ : Measure X) (w c : ℕ → ℝ≥0∞) (K : ℝ≥0∞)
    (F : ℕ → X → ℝ≥0∞) (hw : ∀ j, w j < ⊤) (hm : ∀ j, Measurable (F j))
    (hz : ∀ j, w j = 0 → ∀ x, F j x = 0)
    (hb : ∀ j, (∫⁻ x, F j x ^ (d+1) ∂μ) ≤ K * c j * w j ^ d) :
    (∫⁻ x, (∑' j, F j x) ^ (d+1) ∂μ) ≤ K * (∑' j, w j) ^ d * ∑' j, c j := by
  let Y (j : ℕ) (x : X) := F j x ^ (d+1) / w j ^ d
  have hY (j : ℕ) : Measurable (Y j) := by
    simp only [Y, div_eq_mul_inv]
    exact ((hm j).pow_const _).mul measurable_const
  have hYint (j : ℕ) : (∫⁻ x, Y j x ∂μ) ≤ K * c j := by
    simp only [Y, div_eq_mul_inv, lintegral_mul_const _ ((hm j).pow_const (d+1))]
    exact ENNReal.div_le_of_le_mul (hb j)
  calc
    _ ≤ ∫⁻ x, (∑' j, w j) ^ d * ∑' j, Y j x ∂μ := by
      apply lintegral_mono
      intro x
      refine weighted_sum w (fun j => Y j x) (fun j => F j x) (fun j => ?_)
      dsimp only [Y]
      by_cases hj : w j = 0
      · simp [hz j hj x]
      rw [ENNReal.mul_div_cancel (pow_ne_zero _ hj) (ENNReal.pow_ne_top (hw j).ne)]
    _ = (∑' j, w j) ^ d * ∑' j, ∫⁻ x, Y j x ∂μ := by
      rw [lintegral_const_mul _ (Measurable.tsum hY),
        lintegral_tsum (fun j => (hY j).aemeasurable)]
    _ ≤ (∑' j, w j) ^ d * ∑' j, K * c j :=
      mul_le_mul_right (tsum_le_tsum hYint) _
    _ = _ := by rw [ENNReal.tsum_mul_left]; ac_rfl

private theorem edge_pos (j : ℕ) : 0 < edge j := by
  unfold edge
  positivity

private theorem edge_small (j : ℕ) : edge (j+1) < 1/2 :=
  pow_lt_self_of_lt_one₀ (by norm_num) (by norm_num) (Nat.one_lt_two_pow (Nat.succ_ne_zero j))

private theorem exists_band {r : ℝ} (hr : r ∈ menu) : ∃ j, r ∈ band j := by
  have hex : ∃ i, edge i < r := by
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hr.1 (by norm_num : (1/2 : ℝ) < 1)
    exact ⟨i, lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le) hi⟩
  have hlt := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro heq
    rw [heq] at hlt
    exact (not_lt_of_ge hr.2) (by simpa [edge] using hlt)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hne
  rw [hj] at hlt
  exact ⟨j, hlt, le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by omega))⟩

private def scale (j : ℕ) := ENNReal.ofReal (3 * (2:ℝ)^j)
private def factor (n d : ℕ) :=
  ENNReal.ofReal 3 ^ d * volume (Metric.ball (0 : E n) 3)

private theorem scale_ge_one (j : ℕ) : 1 ≤ scale j := by
  have h : (1:ℝ) ≤ 3 * 2^j := by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := j)]
  simpa [scale] using ENNReal.ofReal_le_ofReal h

private theorem log_bound (j : ℕ) :
    ENNReal.ofReal (Real.log (2 / edge (j+1))) ≤ scale j := by
  apply ENNReal.ofReal_le_ofReal
  rw [Real.log_div (by norm_num) (edge_pos _).ne', edge, Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), Real.log_one]
  push_cast
  rw [pow_succ]
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (2:ℝ)^j)]

/-- The logarithmic loss is charged to the weight at this diameter. -/
private theorem ball_bound [NeZero n] (hd : 0 < d) {h : ℝ → ℝ} (hh : Gauge h)
    {D : Set ℝ} {j : ℕ} {r : ℝ} (hr : r ∈ D ∩ band j) (x : E n) :
    scale j ^ d * volume (Metric.ball x (r * 3)) ≤
      factor n d * term n d h D j ^ d * ENNReal.ofReal (h r) := by
  have hr0 : 0 < r := lt_trans (edge_pos _) hr.2.1
  have hh0 := hh.pos r hr0
  have hw0 : 0 ≤ weight n d h j r := by unfold weight; positivity
  have hw : ENNReal.ofReal (weight n d h j r) ≤ term n d h D j :=
    le_iSup₂_of_le r hr le_rfl
  have he : weight n d h j r ^ d * h r = ((2:ℝ)^j) ^ d * r^n := by
    rw [weight, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hd.ne',
      mul_assoc, div_mul_cancel₀ _ hh0.ne']
  have he' := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_mul (pow_nonneg hw0 _), ENNReal.ofReal_pow hw0,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^j)] at he'
  calc
    _ = factor n d * ENNReal.ofReal (weight n d h j r) ^ d * ENNReal.ofReal (h r) := by
      rw [scale, ENNReal.ofReal_mul (by norm_num), mul_pow,
        Measure.addHaar_ball_mul volume x hr0.le, finrank_euclideanSpace_fin,
        mul_assoc (factor n d), he', factor]
      ac_rfl
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ bot_le hw d) _) _

/-- Assign each set a single index, so that summing the charges recovers the cost
exactly. Zero diameters give empty balls, and their centers are kept separately. -/
private theorem group_cover [NeZero n] (hd : 0 < d) {h : ℝ → ℝ} (hh : Gauge h)
    {D : Set ℝ} (hD : D ⊆ menu) {s : Set (E n)} {t : ℕ → Set (E n)}
    (ht : validCover D s t) :
    ∃ (G : ℕ → Set (E n)) (c : ℕ → ℝ≥0∞) (a : ℕ → E n),
      (∀ j, IsOpen (G j)) ∧
      (∀ j, scale j ^ d * volume (G j) ≤ factor n d * term n d h D j ^ d * c j) ∧
      (∑' j, c j) = cost h t ∧
      s ⊆ range a ∪ ⋃ j, inside (G j) (edge (j+1)) := by
  classical
  let r (i : ℕ) := Metric.diam (t i)
  have centers (i : ℕ) : ∃ x : E n, (t i).Nonempty → x ∈ t i := by
    by_cases hi : (t i).Nonempty
    · exact ⟨hi.choose, fun _ => hi.choose_spec⟩
    · exact ⟨0, fun ht => (hi ht).elim⟩
  choose a ha using centers
  have indices (i : ℕ) : ∃ j, r i ≠ 0 → r i ∈ D ∩ band j := by
    rcases (ht.2 i).2 with hi | hi
    · exact ⟨0, fun hne => (hne hi).elim⟩
    obtain ⟨j, hj⟩ := exists_band (hD hi)
    exact ⟨j, fun _ => ⟨hi, hj⟩⟩
  choose b hb using indices
  let B (j i : ℕ) := if j = b i then Metric.ball (a i) (r i * 3) else ∅
  let charge (j i : ℕ) := if j = b i then ENNReal.ofReal (h (r i)) else 0
  refine ⟨fun j => ⋃ i, B j i, fun j => ∑' i, charge j i, a, ?_, ?_, ?_, ?_⟩
  · intro j
    apply isOpen_iUnion
    intro i
    unfold B
    split
    · exact Metric.isOpen_ball
    · exact isOpen_empty
  · intro j
    refine le_trans (mul_le_mul_right (measure_iUnion_le (B j)) _) ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    apply tsum_le_tsum
    intro i
    by_cases hij : j = b i
    · subst j
      by_cases hi : r i = 0
      · simp [B, hi]
      simp only [B, charge, ite_eq_left rfl]
      exact ball_bound hd hh (hb i hi) (a i)
    · simp [B, hij]
  · rw [tsum_comm]
    simp [charge, cost, r]
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht.1 hy)
    have hdist : dist y (a i) ≤ r i :=
      Metric.dist_le_diam_of_mem (ht.2 i).1 hi (ha i ⟨y, hi⟩)
    by_cases he : r i = 0
    · left
      exact ⟨i, (dist_le_zero.mp (he ▸ hdist)).symm⟩
    right
    refine mem_iUnion.mpr ⟨b i, ?_⟩
    intro z hz
    refine mem_iUnion.mpr ⟨i, ?_⟩
    unfold B
    rw [ite_eq_left rfl, Metric.mem_ball]
    have hδ : edge (b i + 1) < r i := (hb i he).2.1
    have hzy := Metric.mem_ball.mp hz
    linarith [dist_triangle z y (a i), edge_pos (b i + 1)]

private theorem hit_cover (T : Test n X I U)
    (hz : ∀ x i, T.ok x i → ∀ p, T.ν {u | T.atPoint x i u = p} = 0)
    {s : Set (E n)} {a : ℕ → E n} {A : ℕ → Set (E n)}
    (hs : s ⊆ range a ∪ ⋃ j, A j) (x : X) (i : I) (hi : T.ok x i) :
    T.hit s x i ≤ ∑' j, T.hit (A j) x i := by
  let Z (k : ℕ) := {u | T.atPoint x i u = a k}
  let R (j : ℕ) := {u | u ∈ T.dom ∧ T.atPoint x i u ∈ A j}
  have hZ : T.ν (⋃ k, Z k) = 0 := measure_iUnion_null fun k => hz x i hi (a k)
  calc
    _ ≤ T.ν ((⋃ k, Z k) ∪ ⋃ j, R j) := by
      apply measure_mono
      rintro u ⟨hu, hy⟩
      rcases hs hy with ⟨k, hk⟩ | h
      · exact Or.inl (mem_iUnion.mpr ⟨k, hk.symm⟩)
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨j, hu, hj⟩)
    _ ≤ T.ν (⋃ k, Z k) + T.ν (⋃ j, R j) := measure_union_le _ _
    _ ≤ _ := by rw [hZ, zero_add]; exact measure_iUnion_le R

/-- In a band of weight zero the open set has volume zero, hence is empty.
Choosing zero there gives a pointwise majorant even off the support of the base measure. -/
private theorem on_bands (hd : 0 < d) {T : Test n X I U} (hT : SingleScale d T) :
    ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ (j : ℕ) (G : Set (E n)) (w c : ℝ≥0∞),
      IsOpen G → w < ⊤ → c < ⊤ → scale j ^ d * volume G ≤ factor n d * w ^ d * c →
      ∃ F : X → ℝ≥0∞, Measurable F ∧
        (∀ x i, T.ok x i → T.hit (inside G (edge (j+1))) x i ≤ F x) ∧
        (w = 0 → ∀ x, F x = 0) ∧
        (∫⁻ x, F x ^ (d+1) ∂T.μ) ≤ K * c * w ^ d := by
  obtain ⟨C, hC, hscale⟩ := hT
  have hf : factor n d < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) measure_ball_lt_top
  refine ⟨C * factor n d, ENNReal.mul_lt_top hC hf, ?_⟩
  intro j G w c hG hw hc hvol
  have hv : volume G ≤ factor n d * w ^ d * c := by
    refine le_trans ?_ hvol
    exact le_mul_of_one_le_left' (one_le_pow₀ (scale_ge_one j))
  by_cases hw0 : w = 0
  · have hg : volume G = 0 := by
      simpa [hw0, zero_pow hd.ne'] using hv
    have he : inside G (edge (j+1)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      exact (hG.measure_pos volume ⟨y, hy (Metric.mem_ball_self (edge_pos _))⟩).ne' hg
    refine ⟨fun _ => 0, measurable_const, ?_, fun _ _ => rfl, ?_⟩
    · intro x i _
      simp [Test.hit, he]
    · simp
  have hfin : volume G < ⊤ := hv.trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hf (ENNReal.pow_lt_top hw)) hc)
  obtain ⟨F, hm, hhit, hint⟩ := hscale _ (edge_pos _) (edge_small j) G hG hfin
  refine ⟨F, hm, hhit, fun h => (hw0 h).elim, ?_⟩
  calc
    _ ≤ C * ENNReal.ofReal (Real.log (2 / edge (j+1))) ^ d * volume G := hint
    _ ≤ C * scale j ^ d * volume G :=
      mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ bot_le (log_bound j) d) _) _
    _ = C * (scale j ^ d * volume G) := mul_assoc _ _ _
    _ ≤ C * (factor n d * w ^ d * c) := mul_le_mul_right hvol _
    _ = _ := by ac_rfl

end BandSum

open BandSum

theorem band_sum {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (T : Test n X I U) (hz : ∀ x i, T.ok x i → ∀ p, T.ν {u | T.atPoint x i u = p} = 0)
    (hT : SingleScale d T) : CoverEstimate d T := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨K, hK, hscale⟩ := on_bands hd hT
  refine ⟨K, hK, ?_⟩
  intro h hh D hD hseries s t ht hcost
  obtain ⟨G, c, a, hG, hvol, hc, hcover⟩ := group_cover hd hh hD ht
  let w := term n d h D
  have hw (j : ℕ) : w j < ⊤ := (le_tsum w j).trans_lt hseries
  have hc' (j : ℕ) : c j < ⊤ := (le_tsum c j).trans_lt (hc ▸ hcost)
  choose F hm hhit hzero hint using
    fun j => hscale j (G j) (w j) (c j) (hG j) (hw j) (hc' j) (hvol j)
  refine ⟨fun x => ∑' j, F j x, Measurable.tsum hm, ?_, ?_⟩
  · intro x i hi
    exact (hit_cover T hz hcover x i hi).trans (tsum_le_tsum fun j => hhit j x i hi)
  · rw [← hc]
    exact sum_moments T.μ w c K F hw hm hzero hint

end Gauges
