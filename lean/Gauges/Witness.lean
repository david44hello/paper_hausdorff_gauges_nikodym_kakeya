-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

theorem identity_gauge : Gauge (fun r => r) := by
  exact ⟨rfl, fun _ hr => hr, monotone_id.monotoneOn _, tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id⟩

theorem power_gauge {n : ℕ} (hn : 0 < n) : Gauge (fun r => r^n) := by
  refine ⟨zero_pow hn.ne', fun _ hr => pow_pos hr _, ?_, ?_⟩
  · exact fun _ ha _ _ hab => pow_le_pow_left₀ ha hab n
  · simpa only [zero_pow hn.ne'] using identity_gauge.tendsto.pow n

private theorem witness_edge_mem (j : ℕ) : edge j ∈ menu ∩ band j := by
  have hp : 0 < edge j := by unfold edge; positivity
  have hu : edge j ≤ 1/2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
  refine ⟨⟨hp, hu⟩, ?_, le_rfl⟩
  rw [show edge (j+1) = edge j ^ 2 by simp only [edge, pow_succ (2 : ℕ), pow_mul]]
  exact pow_lt_self_of_lt_one₀ hp (by linarith) (by decide)

theorem power_diverges {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    series n d (fun r => r^n) menu = ⊤ := by
  apply top_unique
  calc
    ⊤ = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ series n d (fun r => r^n) menu := by
      refine tsum_le_tsum fun j => le_iSup₂_of_le (edge j) (witness_edge_mem j) ?_
      have hp : 0 < edge j ^ n := (power_gauge hn).pos _ (witness_edge_mem j).1.1
      refine ENNReal.one_le_ofReal.mpr (one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (by norm_num)) (Real.one_le_rpow ?_ ?_))
      · exact (div_self hp.ne').ge
      · exact one_div_nonneg.mpr (Nat.cast_pos.mpr hd).le

/-- Restrict the summable series with terms m q^m to the indices m = 2^j. -/
private theorem summable_edges {a : ℝ} (ha : 0 < a) :
    Summable (fun j : ℕ => (2 : ℝ)^j * edge j ^ a) := by
  have hq : ‖(1/2 : ℝ) ^ a‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) ha
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hq).comp_injective
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective
  refine hs.congr fun j => ?_
  simp only [Function.comp_apply, pow_one, Nat.cast_pow, Nat.cast_ofNat, edge]
  rw [← Real.rpow_natCast_mul (by norm_num), mul_comm _ a,
    Real.rpow_mul_natCast (by norm_num)]

theorem identity_converges {n d : ℕ} (hn : 1 < n) (hd : 0 < d) :
    series n d (fun r => r) menu < ⊤ := by
  let a := ((n : ℝ) - 1) * (1 / (d : ℝ))
  have ha : 0 < a := mul_pos (sub_pos.mpr (by exact_mod_cast hn)) (by positivity)
  refine lt_of_le_of_lt ?_ (summable_edges ha).tsum_ofReal_lt_top
  refine tsum_le_tsum fun j => iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_
  have hp : 0 < r := hr.1.1
  have heq : r^n / r = r ^ ((n : ℝ) - 1) := by
    rw [Real.rpow_sub_one hp.ne', Real.rpow_natCast]
  simp only [weight, heq, ← Real.rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le hr.2.2 ha.le) (by positivity)

private theorem witness_cube_volume (k : ℕ) : volume (cube k) = 1 := by
  have he : cube k = (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Icc 0 (fun _ => 1) := by
    ext x
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
      fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [he, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

private theorem witness_cube_norm {n : ℕ} {x : E n} (hx : x ∈ cube n) :
    ‖x‖ ≤ Real.sqrt n := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => pow_le_one₀ (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
      exact (hx i).2
    _ = _ := by simp

/-- Include the last k coordinates with the Euclidean norm on both sides. -/
private def witness_axes (d k : ℕ) : E k →ₗᵢ[ℝ] E (d+k) :=
  let e : E (d+k) ≃ₗᵢ[ℝ] WithLp 2 (E d × E k) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 _)
  e.symm.toLinearIsometry.comp {
    toLinearMap := (WithLp.linearEquiv 2 ℝ (E d × E k)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (E d) (E k))
    norm_map' := WithLp.norm_toLp_snd 2 (E d) (E k) }

/-- The same compact ball contains every centered unit segment and a translate
of the unit k-cube through each base point, within the prescribed test radius. -/
theorem normalized_kak_nik {d k : ℕ} (hn : 0 < d+k) :
    Kak (Metric.closedBall (0 : E (d+k)) (testRadius (d+k))) ∧
    Nik k (Metric.closedBall (0 : E (d+k)) (testRadius (d+k))) := by
  have h1 : 1 ≤ Real.sqrt (d+k : ℕ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  refine ⟨⟨isCompact_closedBall _ _, ?_⟩, ⟨isCompact_closedBall _ _, ?_⟩⟩
  · intro ω hω
    refine ⟨0, fun t ht => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, zero_add, norm_smul, hω,
      mul_one, Real.norm_eq_abs, testRadius]
    linarith [abs_le.mpr ht]
  · intro x hx
    let L := witness_axes d k
    refine ⟨L, (witness_cube_volume k).symm.le.trans (measure_mono ?_)⟩
    intro u hu
    have hu' : ‖u‖ ≤ Real.sqrt (d+k : ℕ) :=
      (witness_cube_norm hu).trans (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_left k d))
    constructor
    · rw [Metric.mem_closedBall, dist_zero_right, testRadius]
      apply (norm_add_le x (L u)).trans
      rw [L.norm_map]
      linarith [witness_cube_norm hx]
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, L.norm_map, testRadius]
      linarith

example : Kak (Metric.closedBall (0 : E 2) (testRadius 2)) ∧
    Nik 1 (Metric.closedBall (0 : E 2) (testRadius 2)) :=
  normalized_kak_nik (d := 1) (k := 1) (by decide)

end Gauges
