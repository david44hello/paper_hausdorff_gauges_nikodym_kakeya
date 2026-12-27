-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SharpStrip
public import Gauges.WindowCompare
public import Gauges.WindowCoarse
public import Gauges.WindowGlobal
public import Gauges.GraphAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges
open Metric OAI.Geometry.Nikodym

variable {d k : ℕ}

theorem indicator_moment {S : Set (E (d+1))} (hS : MeasurableSet S) :
    eLpNorm (S.indicator (fun _ => (1:ℂ))) (d+1 : ℕ) volume ^ (d+1) = volume S := by
  rw [moment_norm (by omega) (measurable_const.indicator hS).aestronglyMeasurable]
  have he : (fun x => ‖S.indicator (fun _ => (1:ℂ)) x‖ₑ ^ (d+1)) =
      S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  rw [he, lintegral_indicator hS]
  simp

theorem local_window (hd : 0 < d) (hK : Lewko d) : LocalWindow d := by
  intro V hV
  have hD : 0 < stripDilation V := by unfold stripDilation; positivity
  obtain ⟨C, hC, hstrip⟩ := sharp_strip hK hV
  obtain ⟨A, hA, hlarge⟩ := window_large hd V hV (stripDilation V)⁻¹ (by positivity)
  let c := (volume (ball (0 : E d) 1))⁻¹
  have hc : c < ⊤ := ENNReal.inv_lt_top.mpr (measure_ball_pos volume _ one_pos)
  refine ⟨max A (c^(d+1) * C), max_lt hA (ENNReal.mul_lt_top (ENNReal.pow_lt_top hc) hC), ?_⟩
  intro δ hδ hδ' B hB
  rcases le_total (stripDilation V)⁻¹ δ with hbig|hsmall
  · exact (hlarge δ hbig hδ' B hB).trans
      (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
  have hδD : stripDilation V * δ ≤ 1 := by
    calc
      _ ≤ stripDilation V * (stripDilation V)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hD.ne'
  let box := closedBall (0 : E d) (2+2*V) ×ˢ Icc (1:ℝ) 2
  let T := B ∩ box
  let S := (projectiveJoin d).symm ⁻¹' T
  let f := S.indicator (fun _ => (1:ℂ))
  have hT : MeasurableSet T := hB.measurableSet.inter
    (measurableSet_closedBall.prod measurableSet_Icc)
  have hS : MeasurableSet S := hT.preimage (projectiveJoin d).symm.continuous.measurable
  have hvol : volume S = volume T :=
    (measurePreserving_projectiveJoin_symm d).measure_preimage hT.nullMeasurableSet
  have hfin : volume S ≠ ⊤ := by
    rw [hvol]
    have hbox : IsCompact box := (isCompact_closedBall _ _).prod isCompact_Icc
    exact (lt_of_le_of_lt (measure_mono inter_subset_right) hbox.measure_lt_top).ne
  have hf : Measurable f := measurable_const.indicator hS
  have hm : MemLp f (d+1 : ℕ) volume :=
    memLp_indicator_const _ hS.nullMeasurableSet _ (Or.inr hfin)
  have hbound := hstrip δ hδ hδ'.le hδD f hf hm
  rw [show eLpNorm f (d+1 : ℕ) volume ^ (d+1) = volume T from
    (indicator_moment hS).trans hvol] at hbound
  calc
    _ ≤ ∫⁻ y in closedBall 0 1, c^(d+1) * stripMaximal δ V f y ^ (d+1) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [← mul_pow]
      exact pow_le_pow_left (window_le_strip hV hδ hδ' hB (mem_closedBall_zero_iff.mp hy)) _
    _ = c^(d+1) * ∫⁻ y in closedBall 0 1, stripMaximal δ V f y ^ (d+1) :=
      lintegral_const_mul _ ((measurable_stripMaximal δ V hf).pow_const _)
    _ ≤ c^(d+1) * (C * ENNReal.ofReal (Real.log (2 / δ)) ^ d * volume T) :=
      mul_le_mul' le_rfl hbound
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' (le_max_right _ _) le_rfl)
        (measure_mono (inter_subset_inter_right _ (prod_mono_right (subset_univ _))))

/-- Global estimate for all graph parameters in the open ball. -/
theorem graph_estimate (hk : 0 < k) (hd : 0 < d) (hK : Lewko d) : GraphEstimate k d :=
  graph_of_window hk hd (window_of_local hd (local_window hd hK))

end Gauges
