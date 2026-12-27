-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Tests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

/-- Use the same finite cost budget at every positive diameter cutoff. -/
private theorem exists_fine_cover {n : ℕ} {h : ℝ → ℝ} (hh : Gauge h)
    {s : Set (E n)} (hs : haus h s < ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, validCover (Ioc 0 δ) s t ∧ cost h t < haus h s + 1 := by
  let m : ℝ≥0∞ → ℝ≥0∞ := fun r => if r = ⊤ then ⊤ else ENNReal.ofReal (h r.toReal)
  have hlt : (⨅ (t : ℕ → Set (E n)) (_ : s ⊆ ⋃ i, t i)
      (_ : ∀ i, Metric.ediam (t i) ≤ ENNReal.ofReal δ),
      ∑' i, ⨆ _ : (t i).Nonempty, m (Metric.ediam (t i))) < haus h s + 1 := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right hs.ne one_ne_zero)
    rw [haus, Measure.mkMetric_apply]
    exact le_iSup₂_of_le (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ) le_rfl
  simp only [iInf_lt_iff] at hlt
  obtain ⟨t, hst, ht, hc⟩ := hlt
  have hfin (i : ℕ) : Metric.ediam (t i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ht i)
  refine ⟨t, ⟨hst, fun i => ⟨Metric.isBounded_iff_ediam_ne_top.mpr (hfin i), ?_⟩⟩, ?_⟩
  · rcases Metric.diam_nonneg (s := t i) |>.eq_or_lt with hi | hi
    · exact Or.inl hi.symm
    · refine Or.inr ⟨hi, ?_⟩
      simpa only [Metric.diam, ENNReal.toReal_ofReal hδ.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht i)
  · refine lt_of_le_of_lt (tsum_le_tsum ?_) hc
    intro i
    rcases (t i).eq_empty_or_nonempty with hi | hi
    · simp [hi, hh.zero]
    · exact le_iSup_of_le hi (by simp [m, hfin i, Metric.diam])

private theorem limits_edge_antitone : Antitone edge := by
  intro j k hjk
  exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hjk)

private theorem limits_menu (N : ℕ) : Ioc 0 (edge N) ⊆ menu := by
  have hN : edge N ≤ 1 / 2 := by
    simpa [edge] using limits_edge_antitone (Nat.zero_le N)
  exact fun _ hr => ⟨hr.1, hr.2.trans hN⟩

private theorem limits_term_le {n d : ℕ} {h : ℝ → ℝ} (N j : ℕ) :
    term n d h (Ioc 0 (edge N)) j ≤ term n d h menu j := by
  unfold term
  refine iSup₂_le fun r hr => ?_
  exact le_iSup₂_of_le r ⟨limits_menu N hr.1, hr.2⟩ le_rfl

/-- The bands before N miss the cutoff interval since their lower endpoints are open. -/
private theorem limits_tail {n d : ℕ} {h : ℝ → ℝ} (hs : series n d h menu < ⊤) :
    Tendsto (fun N => series n d h (Ioc 0 (edge N))) atTop (𝓝 0) := by
  refine tendsto_nhds_bot_mono' (ENNReal.tendsto_sum_nat_add (term n d h menu) hs.ne) ?_
  intro N
  let f := term n d h (Ioc 0 (edge N))
  have hz : ∑ j ∈ Finset.range N, f j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    refine bot_unique (iSup₂_le fun r hr => ?_)
    exact False.elim (hr.2.1.not_ge (hr.1.2.trans
      (limits_edge_antitone (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))))
  change (∑' j, f j) ≤ ∑' j, term n d h menu (j + N)
  rw [← Summable.sum_add_tsum_nat_add' (f := f) (k := N) CompleteLattice.summable,
    hz, zero_add]
  exact tsum_le_tsum fun j => limits_term_le N (j + N)

private theorem null_tests_finite {n d : ℕ} (hd : 0 < d)
    {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (T : Test n X I U) (he : CoverEstimate d T)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series n d h menu < ⊤)
    {s : Set (E n)} (hf : haus h s < ⊤) :
    ∀ᵐ x ∂T.μ, ∀ i, T.ok x i → T.hit s x i = 0 := by
  obtain ⟨C, hC, hest⟩ := he
  have hbudget : haus h s + 1 < ⊤ := ENNReal.add_lt_top.mpr ⟨hf, ENNReal.one_lt_top⟩
  let a := fun N => series n d h (Ioc 0 (edge N))
  have hscale (N : ℕ) : ∃ F : X → ℝ≥0∞, Measurable F ∧
      (∀ x i, T.ok x i → T.hit s x i ≤ F x) ∧
      (∫⁻ x, F x ^ (d+1) ∂T.μ) ≤ C * a N ^ d * (haus h s + 1) := by
    have hsum : a N < ⊤ := lt_of_le_of_lt (tsum_le_tsum (limits_term_le N)) hs
    have hN : 0 < edge N := by unfold edge; positivity
    obtain ⟨t, ht, hcost⟩ := exists_fine_cover hh hf hN
    obtain ⟨F, hF, hdom, hbound⟩ :=
      hest h hh _ (limits_menu N) hsum s t ht (hcost.trans hbudget)
    exact ⟨F, hF, hdom, hbound.trans (mul_le_mul_right hcost.le _)⟩
  choose F hF hdom hbound using hscale
  have hlim : Tendsto (fun N => C * a N ^ d * (haus h s + 1)) atTop (𝓝 0) := by
    have hpow := ENNReal.Tendsto.pow (n := d) (limits_tail hs)
    rw [zero_pow hd.ne'] at hpow
    have hmul := ENNReal.Tendsto.const_mul hpow (Or.inr hC.ne)
    simpa only [mul_zero, zero_mul] using
      ENNReal.Tendsto.mul_const hmul (Or.inr hbudget.ne)
  -- One measurable majorant suffices simultaneously for all choices of i.
  let G := fun x => ⨅ N, F N x ^ (d+1)
  have hG : Measurable G := Measurable.iInf fun N => (hF N).pow_const (d+1)
  have hzero : (∫⁻ x, G x ∂T.μ) = 0 := by
    refine bot_unique (ge_of_tendsto' hlim fun N => ?_)
    exact (lintegral_mono fun x => iInf_le (fun j => F j x ^ (d+1)) N).trans (hbound N)
  filter_upwards [(lintegral_eq_zero_iff hG).mp hzero] with x hx
  intro i hi
  have hle : T.hit s x i ^ (d+1) ≤ G x :=
    le_iInf fun N => pow_le_pow_left₀ zero_le (hdom N x i hi) _
  exact (pow_eq_zero_iff (Nat.succ_ne_zero d)).mp (bot_unique (hle.trans_eq hx))

theorem null_tests {n d : ℕ} (hd : 0 < d)
    {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (T : Test n X I U) (he : CoverEstimate d T)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series n d h menu < ⊤)
    {s : Set (E n)} (hσ : SigmaFiniteOn h s) :
    ∀ᵐ x ∂T.μ, ∀ i, T.ok x i → T.hit s x i = 0 := by
  obtain ⟨t, hst, ht⟩ := hσ
  filter_upwards [ae_all_iff.mpr fun j => null_tests_finite hd T he hh hs (ht j)] with x hx
  intro i hi
  refine measure_mono_null (t := ⋃ j, {u | u ∈ T.dom ∧ T.atPoint x i u ∈ t j}) ?_
    (measure_iUnion_null fun j => hx j i hi)
  intro u hu
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hst hu.2)
  exact mem_iUnion.mpr ⟨j, hu.1, hj⟩

theorem lower_tests {n d : ℕ} (hd : 0 < d)
    {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (T : Test n X I U) (he : CoverEstimate d T) (P : Set (E n) → Prop)
    (hpos : ∃ B : Set X, 0 < T.μ B ∧ ∀ s, P s →
      ∀ x ∈ B, ∃ i, T.ok x i ∧ 1 ≤ T.hit s x i) :
    Lower P d := by
  obtain ⟨C, hC, hest⟩ := he
  obtain ⟨B, hB, hhit⟩ := hpos
  obtain ⟨c, _, hc, hcB⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (show 0 < T.μ B / C from ENNReal.div_pos_iff.mpr ⟨hB.ne', hC.ne⟩)
  refine ⟨c, ENNReal.ofReal_pos.mp hc, ?_⟩
  intro h hh D _ hD s hs t ht
  rcases eq_or_lt_of_le (le_top : series n d h D ≤ ⊤) with htop | hsum
  · simp [rate, htop, ENNReal.top_pow hd.ne']
  rcases eq_or_lt_of_le (le_top : cost h t ≤ ⊤) with htop | hcost
  · exact htop.symm ▸ le_top
  obtain ⟨F, hF, hdom, hbound⟩ := hest h hh D hD hsum s t ht hcost
  have hmass : T.μ B ≤ ∫⁻ x, F x ^ (d+1) ∂T.μ := by
    apply meas_le_lintegral₀ (hF.pow_const (d+1)).aemeasurable
    intro x hx
    obtain ⟨i, hi, hi'⟩ := hhit s hs x hx
    exact one_le_pow₀ (hi'.trans (hdom x i hi))
  rw [mul_assoc] at hbound
  -- These one-sided division inequalities also hold with zero denominators.
  rw [rate, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul'
    (hcB.le.trans (ENNReal.div_le_of_le_mul' (hmass.trans hbound)))

end Gauges
