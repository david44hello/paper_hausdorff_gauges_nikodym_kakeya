-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private theorem diam_half_ball {n : ℕ} (hn : 0 < n) (x : E n) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.ball x (r / 2)) = r := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [Metric.diam_ball_eq x (div_nonneg hr (show (0 : ℝ) ≤ 2 by norm_num))]
  ring

/-- Append empty balls to a finite cover without increasing its cost. -/
private theorem pad_finCover {n : ℕ} {h : ℝ → ℝ} (hh : Gauge h)
    {D : Set ℝ} (hD : ∀ a ∈ D, 0 < a) {s : Set (E n)} {B : ℝ} (hc : FinCover h D s B) :
    ∃ (x : ℕ → E n) (r : ℕ → ℝ), (∀ i, r i ∈ insert 0 D) ∧
      (s ⊆ ⋃ i, Metric.ball (x i) (r i / 2)) ∧
      (∑' i, ENNReal.ofReal (h (r i))) ≤ ENNReal.ofReal B := by
  obtain ⟨N, x, r, hr, hcov, hcost⟩ := hc
  let X (i : ℕ) := if hi : i < N then x ⟨i, hi⟩ else 0
  let R (i : ℕ) := if hi : i < N then r ⟨i, hi⟩ else 0
  have hR (i : Fin N) : R i.val = r i := by simp [R]
  refine ⟨X, R, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < N
    · exact mem_insert_of_mem _ (by simpa [R, hi] using hr ⟨i, hi⟩)
    · simp [R, hi]
  · intro y hy
    obtain ⟨i, hi⟩ := hcov y hy
    exact mem_iUnion.mpr ⟨i.val, Metric.mem_ball.mpr (by simpa [X, hR] using hi)⟩
  · rw [tsum_eq_sum (s := Finset.range N) (fun i hi => by
          simp [R, Finset.mem_range.not.mp hi, hh.zero]),
        ← Fin.sum_univ_eq_sum_range]
    simp only [hR]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hh.pos (r i) (hD _ (hr i))).le)]
    exact ENNReal.ofReal_le_ofReal hcost

/-- Multiplication by the denominator lets us pass to the supremum even at infinity. -/
private theorem upper_of_lt {d : ℕ} (hd : 0 < d) {u S : ℝ≥0∞} {C : ℝ} (hC : 0 < C)
    (h : ∀ H : ℝ, 0 < H → ENNReal.ofReal H < S → u ≤ ENNReal.ofReal (C / H^d)) :
    u ≤ ENNReal.ofReal C * (S ^ d)⁻¹ := by
  have hC' := ENNReal.ofReal_ne_zero_iff.mpr hC
  change u ≤ ENNReal.ofReal C / S ^ d
  rw [ENNReal.le_div_iff_mul_le (Or.inr hC') (Or.inr ENNReal.ofReal_ne_top),
    ← ENNReal.iSup_lt_eq_self S]
  simp only [ENNReal.iSup_pow_of_ne_zero hd.ne', ENNReal.mul_iSup]
  refine iSup₂_le fun b hb => ?_
  obtain ⟨H, hH, hbH, hHS⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
  have hH' := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hbH)
  have hu := h H hH' hHS
  rw [ENNReal.ofReal_div_of_pos (pow_pos hH' d), ENNReal.ofReal_pow hH,
    ENNReal.le_div_iff_mul_le (Or.inr hC') (Or.inr ENNReal.ofReal_ne_top)] at hu
  exact (mul_le_mul_right (pow_le_pow_left hbH.le d) u).trans hu

theorem comparison_of_bounds {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P : Set (E n) → Prop) (lo : Lower P d) (hi : Upper P d) :
    Comparison P d := by
  obtain ⟨c, hc, hlo⟩ := lo
  obtain ⟨r₀, C, hr₀, hr₀', hC, hhi⟩ := hi
  refine ⟨r₀, c, C, hr₀, hr₀', hc, hC, ?_⟩
  intro h hh D hne hD
  have hmenu : D ⊆ menu := fun a ha => ⟨(hD ha).1, (hD ha).2.trans hr₀'⟩
  have lower := hlo h hh D hne hmenu
  refine ⟨⟨?_, ?_⟩, lower⟩
  · refine le_iInf₂ fun s hs => le_iInf₂ fun x r => le_iInf₂ fun hr hcov => ?_
    have hdiam (i : ℕ) : Metric.diam (Metric.ball (x i) (r i / 2)) = r i := by
      apply diam_half_ball hn
      rcases hr i with hi | hi
      · exact hi.ge
      · exact (hD hi).1.le
    have hv : validCover D s (fun i => Metric.ball (x i) (r i / 2)) := by
      refine ⟨hcov, fun i => ⟨Metric.isBounded_ball, ?_⟩⟩
      rw [hdiam]
      exact hr i
    simpa only [cost, hdiam] using lower s hs _ hv
  · unfold rate
    apply upper_of_lt hd hC
    intro H hH hHS
    obtain ⟨s, hs, hc⟩ := hhi h hh D hD H hH hHS
    obtain ⟨x, r, hr, hcov, hcost⟩ := pad_finCover hh (fun _ ha => (hD ha).1) hc
    exact iInf₂_le_of_le s hs (iInf₂_le_of_le x r (iInf₂_le_of_le hr hcov hcost))

theorem finCover_haus {n : ℕ} (hn : 0 < n) {h : ℝ → ℝ} (hh : Gauge h)
    {s : Set (E n)} (hc : ∀ ε : ℝ, 0 < ε → ∃ D : Set ℝ, D ⊆ Ioc 0 ε ∧ FinCover h D s ε) :
    haus h s = 0 := by
  rw [haus, Measure.mkMetric_apply]
  refine le_antisymm (iSup₂_le fun δ hδ => ?_) bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun q hq => ?_
  obtain ⟨ε, -, hε, hsmall⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hδ hq)
  have hε' := ENNReal.ofReal_pos.mp hε
  obtain ⟨D, hD, hfin⟩ := hc ε hε'
  obtain ⟨x, r, hr, hcov, hcost⟩ := pad_finCover hh (fun _ ha => (hD ha).1) hfin
  let t (i : ℕ) := Metric.ball (x i) (r i / 2)
  have hr' (i : ℕ) : 0 ≤ r i ∧ r i ≤ ε := by
    rcases hr i with hi | hi
    · exact ⟨hi.ge, hi.le.trans hε'.le⟩
    · exact ⟨(hD hi).1.le, (hD hi).2⟩
  have hed (i : ℕ) : Metric.ediam (t i) = ENNReal.ofReal (r i) := by
    have he : Metric.ediam (t i) ≠ ⊤ := Metric.isBounded_ball.ediam_ne_top
    exact (ENNReal.ofReal_toReal he).symm.trans
      (congrArg ENNReal.ofReal (diam_half_ball hn (x i) (hr' i).1))
  have ht (i : ℕ) : Metric.ediam (t i) ≤ δ := by
    rw [hed]
    exact (ENNReal.ofReal_le_ofReal (hr' i).2).trans (lt_min_iff.mp hsmall).1.le
  refine iInf₂_le_of_le t hcov (iInf_le_of_le ht ?_)
  refine le_trans ?_ (hcost.trans (lt_min_iff.mp hsmall).2.le)
  refine tsum_le_tsum fun i => iSup_le fun _ => ?_
  rw [hed, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (hr' i).1]

end Gauges
