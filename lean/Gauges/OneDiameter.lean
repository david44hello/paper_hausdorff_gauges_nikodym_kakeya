-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private theorem le_edge_iff_logb {r : ℝ} (hr : 0 < r) (j : ℕ) :
    r ≤ edge j ↔ (2 : ℝ)^j ≤ Real.logb 2 (1/r) := by
  have he : 0 < edge j := by unfold edge; positivity
  have h₂ : (1 : ℝ) < 2 := by norm_num
  rw [← one_div_le_one_div he hr,
    ← Real.logb_le_logb h₂ (by positivity) (by positivity),
    edge, div_pow, one_pow, one_div_one_div, Real.logb_pow,
    Real.logb_self_eq_one h₂, mul_one]
  norm_cast

/-- The closed upper endpoint of the diameter band becomes the closed lower
endpoint of the corresponding base-two logarithm interval. -/
theorem mem_band_iff_logb {r : ℝ} (hr : 0 < r) {j : ℕ} :
    r ∈ band j ↔ (2 : ℝ)^j ≤ Real.logb 2 (1/r) ∧ Real.logb 2 (1/r) < (2 : ℝ)^(j+1) := by
  rw [band, mem_Ioc, and_comm, le_edge_iff_logb hr, ← not_le, le_edge_iff_logb hr, not_le]

private theorem band_index_eq {r : ℝ} {j k : ℕ} (hj : r ∈ band j) (hk : r ∈ band k) :
    j = k := by
  have hr : 0 < r := lt_trans (by unfold edge; positivity) hj.1
  have h₂ : (1 : ℝ) < 2 := by norm_num
  rw [mem_band_iff_logb hr] at hj hk
  exact le_antisymm
    (Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h₂).mp (hj.1.trans_lt hk.2)))
    (Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h₂).mp (hk.1.trans_lt hj.2)))

theorem existsUnique_band_of_mem_menu {r : ℝ} (hr : r ∈ menu) : ∃! j, r ∈ band j := by
  have hlog : 1 ≤ Real.logb 2 (1/r) := by
    simpa only [pow_zero] using (le_edge_iff_logb hr.1 0).mp (by simpa [edge] using hr.2)
  obtain ⟨j, hj⟩ := exists_nat_pow_near hlog (by norm_num : (1 : ℝ) < 2)
  have hmem := (mem_band_iff_logb hr.1).mpr hj
  exact ⟨j, hmem, fun _ hk => band_index_eq hk hmem⟩

/-- Only the band containing the allowed diameter contributes to the series. -/
theorem series_singleton {n d : ℕ} {h : ℝ → ℝ} {r : ℝ} {j : ℕ} (hj : r ∈ band j) :
    series n d h {r} = ENNReal.ofReal (weight n d h j r) := by
  rw [series, tsum_eq_single j]
  · simp [term, singleton_inter_of_mem hj]
  · intro k hk
    have hne : r ∉ band k := fun hmem => hk (band_index_eq hmem hj)
    simp [term, singleton_inter_of_notMem hne]

private theorem band_log_ratio {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : r ∈ band j) :
    Real.log (1/r) / 2^j ∈ Ico (Real.log 2) (2 * Real.log 2) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 0 < (2 : ℝ)^j := by positivity
  rw [mem_band_iff_logb hr, Real.logb, le_div_iff₀ h₂, div_lt_iff₀ h₂, pow_succ] at hj
  rw [mem_Ico, le_div_iff₀ hp, div_lt_iff₀ hp]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hj

private theorem singleton_rate_eq {n d : ℕ} (hd : 0 < d) {h : ℝ → ℝ} (hh : Gauge h)
    {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : r ∈ band j) (hl : 0 < Real.log (1/r)) :
    rate n d h {r} = ENNReal.ofReal ((Real.log (1/r) / 2^j)^d *
      (h r / (r^n * Real.log (1/r)^d))) := by
  have hhr := hh.pos r hr
  have hw : 0 < weight n d h j r := by unfold weight; positivity
  rw [rate, series_singleton hj, ← ENNReal.ofReal_pow hw.le,
    ← ENNReal.ofReal_inv_of_pos (pow_pos hw d)]
  congr 1
  rw [weight, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) hd.ne', div_pow]
  field_simp

theorem singleton_comparison {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (P : Set (E n) → Prop) (hc : Comparison P d) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ h, Gauge h → ∀ r ∈ Ioc 0 r₀,
        let z := h r / (r^n * Real.log (1/r)^d)
        ENNReal.ofReal (c*z) ≤ infCost P h {r} ∧
        infCost P h {r} ≤ ENNReal.ofReal (C*z) := by
  obtain ⟨r₀, c, C, hr₀, hr₀', hc, hC, hcomp⟩ := hc
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨r₀, c * Real.log 2 ^ d, C * (2 * Real.log 2) ^ d, hr₀, hr₀',
    by positivity, by positivity, ?_⟩
  intro h hh r hr
  have hr' : r ∈ menu := ⟨hr.1, hr.2.trans hr₀'⟩
  obtain ⟨j, hj, -⟩ := existsUnique_band_of_mem_menu hr'
  have hratio := band_log_ratio hr.1 hj
  have hl : 0 < Real.log (1/r) := by
    simpa only [zero_mul] using
      (lt_div_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mp (hl₂.trans_le hratio.1)
  have hrn : 0 < r^n := by
    simpa only [zero_pow hn.ne'] using pow_lt_pow_left₀ hr.1 le_rfl hn.ne'
  have hz := (div_pos (hh.pos r hr.1) (mul_pos hrn (pow_pos hl d))).le
  have hb := (hcomp h hh {r} (singleton_nonempty r) (singleton_subset_iff.mpr hr)).1
  rw [singleton_rate_eq hd hh hr.1 hj hl] at hb
  refine ⟨le_trans ?_ hb.1, hb.2.trans ?_⟩
  · rw [mul_assoc c, ← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl₂.le hratio.1 d) hz) hc.le)
  · rw [mul_assoc C, ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl₂.le.trans hratio.1) hratio.2.le d) hz) hC.le)

end Gauges
