-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.BandSum
public import Gauges.Frames
public import Gauges.Graph
public import Gauges.Lines
public import Gauges.Limits
public import Gauges.NikUpper

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {k d : ℕ}

theorem planes_estimate (hk : 0 < k) (hd : 0 < d) (hK : Lewko d)
    {R : ℝ} (hR : 0 < R) : CoverEstimate d (planes k d R) := by
  let : NeZero k := ⟨hk.ne'⟩
  refine band_sum (by omega) hd _ ?_ (planes_scale hk hd (graph_estimate hk hd hK) hR)
  intro x L _ p
  change volume {u | x + L u = p} = 0
  apply Subsingleton.measure_zero
  intro u hu v hv
  exact L.injective (add_left_cancel ((show x + L u = p from hu).trans
    (show x + L v = p from hv).symm))

theorem lines_estimate (hd : 0 < d) (hK : Lewko d) : CoverEstimate d (lines d) := by
  refine band_sum (by omega) hd _ ?_ (lines_scale hd hK)
  intro ω x hω p
  have hw : ω ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne (show ‖ω‖ = 1 from hω) one_ne_zero)
  change volume {u : ℝ | x + u • ω = p} = 0
  apply Subsingleton.measure_zero
  intro u hu v hv
  exact smul_left_injective ℝ hw (add_left_cancel ((show x + u • ω = p from hu).trans
    (show x + v • ω = p from hv).symm))

theorem nik_lower (hk : 0 < k) (hd : 0 < d) (hK : Lewko d) : Lower (n:=d+k) (Nik k) d := by
  have hr : 0 < testRadius (d+k) := by unfold testRadius; positivity
  refine lower_tests hd _ (planes_estimate hk hd hK hr) _ ⟨cube (d+k), ?_, ?_⟩
  · change 0 < volume (cube (d+k))
    rw [NikUpper.cube_volume]
    exact zero_lt_one
  intro s h x hx
  obtain ⟨L,hL⟩ := h.2 x hx
  refine ⟨L,trivial,hL.trans (measure_mono ?_)⟩
  intro u hu
  refine ⟨?_,hu.1⟩
  change u ∈ Metric.ball (0 : E k) (testRadius (d+k))
  simpa [Metric.mem_ball, dist_eq_norm] using hu.2

theorem sphere_pos (d : ℕ) : 0 < surface (d+1) univ := by
  unfold surface OAI.Analysis.Fourier.Restriction.sphereMeasure
  rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ,
    Measure.toSphere_apply_univ]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  exact ENNReal.mul_pos (by positivity) (Metric.measure_ball_pos volume _ one_pos).ne'

theorem kak_lower (hd : 0 < d) (hK : Lewko d) : Lower (n:=d+1) Kak d := by
  refine lower_tests hd _ (lines_estimate hd hK) _ ⟨{ω | ‖ω‖ = 1}, ?_, ?_⟩
  · have he : {ω : E (d+1) | ‖ω‖ = 1} =ᵐ[surface (d+1)] (univ : Set (E (d+1))) := by
      filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm (d+1)] with ω hω
      exact ⟨fun _ => mem_univ _,fun _ => hω⟩
    change 0 < surface (d+1) _
    rw [measure_congr he]
    exact sphere_pos d
  intro s h ω hω
  obtain ⟨x,hx⟩ := h.2 ω hω
  refine ⟨x,hω,?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ volume (Icc (-(1/2:ℝ)) (1/2)) := by
    rw [Real.volume_Icc]
    norm_num
  exact h1.trans (measure_mono fun t ht => ⟨ht,hx t ht⟩)

theorem nik_null (hk : 0 < k) (hd : 0 < d) (hK : Lewko d) {h : ℝ → ℝ} (hh : Gauge h)
    (hs : series (d+k) d h menu < ⊤) {s : Set (E (d+k))} (hσ : SigmaFiniteOn h s) :
    NullPlanes k s := by
  have haux (m : ℕ) := null_tests hd _
    (planes_estimate hk hd hK (R:=(m:ℝ)+1) (by positivity)) hh hs hσ
  unfold NullPlanes
  filter_upwards [ae_all_iff.mpr haux] with x hx
  intro L
  refine measure_mono_null (t := ⋃ m : ℕ, {u | u ∈ Metric.ball (0 : E k) ((m:ℝ)+1) ∧
    x + L u ∈ s}) ?_ (measure_iUnion_null fun m => hx m L trivial)
  intro u hu
  obtain ⟨m,hm⟩ := exists_nat_gt ‖u‖
  exact mem_iUnion.mpr ⟨m,by rw [Metric.mem_ball, dist_zero_right]; linarith,hu⟩

theorem kak_null (hd : 0 < d) (hK : Lewko d) {h : ℝ → ℝ} (hh : Gauge h)
    (hs : series (d+1) d h menu < ⊤) {s : Set (E (d+1))} (hσ : SigmaFiniteOn h s) :
    NullLines s := by
  unfold NullLines
  filter_upwards [null_tests hd _ (lines_estimate hd hK) hh hs hσ,
    OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm (d+1)] with ω hω hw
  intro x
  let T (m : ℤ) := {t : ℝ | t ∈ Icc (-(1/2:ℝ)) (1/2) ∧
    x + (m:ℝ) • ω + t • ω ∈ s}
  have hT (m : ℤ) : volume ((fun t : ℝ => -(m:ℝ) + t) ⁻¹' T m) = 0 := by
    rw [measure_preimage_add]
    exact hω _ hw
  refine measure_mono_null ?_ (measure_iUnion_null hT)
  intro t ht
  let m := ⌊t + 1/2⌋
  refine mem_iUnion.mpr ⟨m,?_,?_⟩
  · change -(m:ℝ) + t ∈ Icc (-(1/2:ℝ)) (1/2)
    constructor <;> dsimp [m] <;> linarith [Int.floor_le (t+1/2),Int.lt_floor_add_one (t+1/2)]
  · change x + (m:ℝ) • ω + (-(m:ℝ) + t) • ω ∈ s
    rw [add_assoc, ← add_smul, add_neg_cancel_left]
    exact ht

end Gauges
