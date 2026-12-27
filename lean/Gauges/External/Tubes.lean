-- Adapted from https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
-- Apache-2.0. Includes MeasureTheory/Kakeya/Definitions.lean and the modules identified below.
-- Modified imports, declaration selection and proofs for Lean 4.37.1. See NOTICE.
module
public import Gauges.Inputs.Published
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
open OAI.Analysis.Fourier.Wave
namespace OAI.MeasureTheory.Kakeya
def unitSegment {n : ℕ} (ω x : Space n) : Set (Space n) :=
  {y | ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), y = x + t • ω}

end OAI.MeasureTheory.Kakeya
end

-- Adapted from lean/OAI/MeasureTheory/Kakeya/Geometry.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace OAI.MeasureTheory.Kakeya

theorem isOpen_tube {n : ℕ} (δ : ℝ) (ω x : Space n) : IsOpen (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

theorem measurableSet_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    MeasurableSet (OAI.MeasureTheory.Kakeya.tube δ ω x) := (isOpen_tube δ ω x).measurableSet

theorem mem_tube_iff {n : ℕ} {δ : ℝ} {ω x y : Space n} :
    y ∈ OAI.MeasureTheory.Kakeya.tube δ ω x ↔
      ∃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), dist y (x + t • ω) < δ := by
  simp [OAI.MeasureTheory.Kakeya.tube, Metric.mem_ball]

theorem center_ball_subset_tube {n : ℕ} (δ : ℝ) (ω x : Space n) :
    Metric.ball x δ ⊆ OAI.MeasureTheory.Kakeya.tube δ ω x := by
  intro y hy
  apply mem_tube_iff.mpr
  exact ⟨0, by norm_num, by simpa using hy⟩

theorem tube_subset_ball {n : ℕ} (δ : ℝ) (ω x : Space n) :
    OAI.MeasureTheory.Kakeya.tube δ ω x ⊆ Metric.ball x (δ + ‖ω‖ / 2) := by
  intro y hy
  rcases mem_tube_iff.mp hy with ⟨t, ht, hyt⟩
  have hp : dist (x + t • ω) x ≤ ‖ω‖ / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hta : |t| ≤ 1 / 2 := abs_le.mpr ht
    nlinarith [mul_le_mul_of_nonneg_right hta (norm_nonneg ω)]
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add_of_lt_of_le hyt hp)

theorem volume_tube_lt_top {n : ℕ} (δ : ℝ) (ω x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ ω x) < ∞ :=
  (measure_mono (tube_subset_ball δ ω x)).trans_lt measure_ball_lt_top

theorem volume_tube_pos {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (ω x : Space n) :
    0 < volume (OAI.MeasureTheory.Kakeya.tube δ ω x) :=
  (Metric.measure_ball_pos volume x hδ).trans_le (measure_mono (center_ball_subset_tube δ ω x))
end OAI.MeasureTheory.Kakeya

-- Adapted from lean/OAI/MeasureTheory/Kakeya/Maximal.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya
theorem ae_sphereMeasure_norm (n : ℕ) :
    ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, ‖ω‖ = 1 := by
  unfold OAI.Analysis.Fourier.Restriction.sphereMeasure
  apply (ae_map_iff measurable_subtypeVal.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
  exact Eventually.of_forall fun ω ↦ by
    simpa only [Metric.mem_sphere, dist_zero_right] using ω.property
end OAI.MeasureTheory.Kakeya
end

-- Adapted from lean/OAI/Analysis/Fourier/Restriction/Polar.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

theorem lintegral_polar_sphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x) = ∫⁻ ω, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (n - 1)) * F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  let : NeZero n := ⟨by omega⟩
  let E := Space n
  let H := homeomorphUnitSphereProd E
  have h1 : (∫⁻ x, F x) = ∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have h2 : (∫⁻ x : ({(0 : E)}ᶜ : Set E), F x ∂volume.comap Subtype.val) =
      ∫⁻ z : sphere (0 : E) 1 × Ioi (0 : ℝ), F (z.2.1 • z.1.1)
        ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have h := (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      H.measurableEmbedding (fun z ↦ F (H.symm z))
    simpa only [H, Homeomorph.symm_apply_apply, homeomorphUnitSphereProd_symm_apply_coe,
      E, Space, finrank_euclideanSpace, Fintype.card_fin] using h
  rw [h1, h2, lintegral_prod _ (by fun_prop)]
  have hinner (ω : sphere (0 : E) 1) :
      (∫⁻ t : Ioi (0 : ℝ), F (t.1 • ω.1) ∂Measure.volumeIoiPow (n - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1) := by
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
    · exact lintegral_subtype_comap measurableSet_Ioi
        (fun t : ℝ ↦ ENNReal.ofReal (t ^ (n - 1)) * F (t • ω.1))
    · fun_prop
    · fun_prop
  simp_rw [hinner]
  rw [OAI.Analysis.Fourier.Restriction.sphereMeasure, lintegral_map]
  · fun_prop
  · exact measurable_subtypeVal

end OAI.Analysis.Fourier.Restriction
end

namespace OAI.Analysis.Fourier.Restriction
-- Adapted from lean/OAI/Analysis/Fourier/Restriction/Geometry.lean
theorem capCover_count_upper {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) :
    (⌊1 / δ⌋₊ + 1 : ℝ) ≤ 2 / δ := by
  have hfloor := Nat.floor_le (by positivity : 0 ≤ 1 / δ)
  have hge : (1 : ℝ) ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa)
  have heq : 2 / δ = 2 * (1 / δ) := by ring
  rw [heq]
  linarith
end OAI.Analysis.Fourier.Restriction

-- Adapted from lean/OAI/MeasureTheory/Kakeya/Volume.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Set Metric
open scoped ENNReal Pointwise

noncomputable section
namespace OAI.MeasureTheory.Kakeya

theorem preimage_add_tube_center {n : ℕ} (δ : ℝ) (v x : Space n) :
    (fun y ↦ x + y) ⁻¹' OAI.MeasureTheory.Kakeya.tube δ v x = OAI.MeasureTheory.Kakeya.tube δ v 0 := by
  ext y
  simp only [mem_preimage, mem_tube_iff, zero_add, dist_add_left]

theorem volume_tube_center_eq {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) = volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
  have h := measure_preimage_add (volume : Measure (Space n)) x (OAI.MeasureTheory.Kakeya.tube δ v x)
  rw [preimage_add_tube_center] at h
  exact h.symm

/-- A length-one tube is covered by at most floor(1/δ)+1 balls of radius 2δ. -/
theorem tube_subset_ball_cover {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    OAI.MeasureTheory.Kakeya.tube δ v x ⊆ ⋃ j ∈ Finset.range (⌊1 / δ⌋₊ + 1),
      ball (x + ((j : ℝ) * δ - 1 / 2) • v) (2 * δ) := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  let r : ℝ := t + 1 / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [ht.1]
  have hr1 : r ≤ 1 := by dsimp [r]; linarith [ht.2]
  let j : ℕ := ⌊r / δ⌋₊
  have hj : j < ⌊1 / δ⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hr1 hδ.le))
  have hjlo : (j : ℝ) * δ ≤ r :=
    (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hr0 hδ.le))
  have hjhi : r < (j : ℝ) * δ + δ := by
    have h := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (r / δ))
    dsimp [j]
    linarith
  have hdist : dist (x + t • v) (x + ((j : ℝ) * δ - 1 / 2) • v) < δ := by
    rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have hlo : 0 ≤ t - ((j : ℝ) * δ - 1 / 2) := by dsimp [r] at hjlo; linarith
    rw [abs_of_nonneg hlo]
    dsimp [r] at hjhi
    linarith
  exact mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj,
    (dist_triangle y (x + t • v) _).trans_lt (by linarith)⟩

theorem volume_tube_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) *
      ENNReal.ofReal ((2 * δ) ^ n) * volume (ball (0 : Space n) 1) := by
  have h := (measure_mono (tube_subset_ball_cover hδ hv x)).trans
    (measure_biUnion_finset_le (μ := (volume : Measure (Space n))) _ _)
  simp_rw [(volume : Measure (Space n)).addHaar_ball_of_pos _
    (show 0 < 2 * δ by positivity)] at h
  simpa [Space, nsmul_eq_mul, mul_assoc] using h

theorem volume_tube_real_upper_floor {n : ℕ} {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) *
      volume.real (ball (0 : Space n) 1) := by
  have hfin : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * δ) ^ n) *
      volume (ball (0 : Space n) 1) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono hfin (volume_tube_upper_floor hδ hv x)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_add,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * δ) ^ n by positivity), Measure.real] using h

theorem volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} {v : Space n}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hv : ‖v‖ = 1) (x : Space n) :
    volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
  have hfloor := OAI.Analysis.Fourier.Restriction.capCover_count_upper hδ hδone
  have hvol : 0 ≤ volume.real (ball (0 : Space n) 1) := ENNReal.toReal_nonneg
  have hmono : (⌊1 / δ⌋₊ + 1 : ℝ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) ≤
      (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) := by gcongr
  have hp : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 / δ) * ((2 * δ) ^ n) * volume.real (ball (0 : Space n) 1) =
      (2 ^ (n + 1) * volume.real (ball (0 : Space n) 1)) * δ ^ (n - 1) := by
    rw [mul_pow, hp, pow_succ]
    field_simp
  exact (volume_tube_real_upper_floor hδ hv x).trans (hmono.trans_eq heq)

theorem exists_volume_tube_real_upper {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℝ) (v x : Space n), 0 < δ → δ ≤ 1 → ‖v‖ = 1 →
      volume.real (OAI.MeasureTheory.Kakeya.tube δ v x) ≤ C * δ ^ (n - 1) := by
  refine ⟨2 ^ (n + 1) * volume.real (ball (0 : Space n) 1), ?_, ?_⟩
  · have hv : 0 < volume.real (ball (0 : Space n) 1) :=
      ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume _ zero_lt_one)) measure_ball_lt_top.ne
    positivity
  · intro δ v x hδ hδone hv
    exact volume_tube_real_upper hn hδ hδone hv x

end OAI.MeasureTheory.Kakeya
end

-- Adapted from lean/OAI/MeasureTheory/Kakeya/Measurability.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.MeasureTheory.Kakeya

/-- Fatou's lemma gives lower semicontinuity after integration in any
first-countable parameter space. -/
theorem lowerSemicontinuous_lintegral_family
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm

theorem isOpen_tube_parameter_set {n : ℕ} (δ : ℝ) (y : Space n) :
    IsOpen {z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} := by
  have heq : {z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : Space n × Space n | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, OAI.MeasureTheory.Kakeya.tube, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const

def tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (v x : Space n) : ℝ≥0∞ :=
  ∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ v x, ‖f y‖ₑ

theorem lowerSemicontinuous_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2) := by
  let F : (Space n × Space n) → Space n → ℝ≥0∞ :=
    fun z y ↦ (OAI.MeasureTheory.Kakeya.tube δ z.1 z.2).indicator (fun y ↦ ‖f y‖ₑ) y
  have hm (z : Space n × Space n) : AEMeasurable (F z) (volume : Measure (Space n)) :=
    hf.eNorm.indicator (measurableSet_tube _ _ _)
  have hl (y : Space n) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : Space n × Space n | y ∈ OAI.MeasureTheory.Kakeya.tube δ z.1 z.2}.indicator (fun _ ↦ ‖f y‖ₑ))
    exact (isOpen_tube_parameter_set δ y).lowerSemicontinuous_indicator bot_le
  have h := lowerSemicontinuous_lintegral_family F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (measurableSet_tube _ _ _) _).symm

theorem lowerSemicontinuous_iSup_slices {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P × X → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun p ↦ ⨆ x : X, F (p, x)) := by
  have hs (x : X) : LowerSemicontinuous (fun p : P ↦ F (p, x)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  exact lowerSemicontinuous_iSup hs

theorem lowerSemicontinuous_sup_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun v ↦ ⨆ x : Space n, tubeMass δ f v x) := by
  exact lowerSemicontinuous_iSup_slices (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2)
    (lowerSemicontinuous_tubeMass δ f hf)

theorem lowerSemicontinuous_volume_tube {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : Space n ↦ volume (OAI.MeasureTheory.Kakeya.tube δ v 0)) := by
  have h := (lowerSemicontinuous_tubeMass δ (fun _ : Space n ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : Space n ↦ (v, (0 : Space n))) by fun_prop)
  simpa [Function.comp_def, tubeMass] using h

/-- The genuine supremum over all tube centers is measurable. The numerator
is lower semicontinuous by Fatou, while the denominator is independent of the
center and is itself a measurable parameter integral. -/
theorem measurable_kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    Measurable (OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f) := by
  have heq : OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f = fun v ↦
      (⨆ x : Space n, tubeMass δ f v x) / volume (OAI.MeasureTheory.Kakeya.tube δ v 0) := by
    funext v
    change (⨆ x : Space n, tubeMass δ f v x / volume (OAI.MeasureTheory.Kakeya.tube δ v x)) = _
    simp_rw [volume_tube_center_eq]
    exact (ENNReal.iSup_div _ _).symm
  rw [heq]
  exact (lowerSemicontinuous_sup_tubeMass δ f hf).measurable.div
    (lowerSemicontinuous_volume_tube δ).measurable

end OAI.MeasureTheory.Kakeya
end

-- Adapted from lean/OAI/MeasureTheory/Kakeya/LineOccupancy.lean
open OAI.Analysis.Fourier.Wave

open _root_.MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.MeasureTheory.Kakeya

theorem line_ball_times_subset_interval {n : ℕ} {δ : ℝ} {ω x y : Space n}
    (hω : ‖ω‖ = 1) :
    {t : ℝ | y ∈ Metric.ball (x + t • ω) δ} ⊆
      Set.Ioo (inner ℝ (y - x) ω - δ) (inner ℝ (y - x) ω + δ) := by
  intro t ht
  change y ∈ Metric.ball (x + t • ω) δ at ht
  have he : inner ℝ (y - (x + t • ω)) ω = inner ℝ (y - x) ω - t := by
    rw [show y - (x + t • ω) = (y - x) - t • ω by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    ring
  have h := abs_real_inner_le_norm (y - (x + t • ω)) ω
  rw [he, hω, mul_one] at h
  have ha : |inner ℝ (y - x) ω - t| < δ := h.trans_lt (by
    simpa only [Metric.mem_ball, dist_eq_norm] using ht)
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha
  exact ⟨by linarith, by linarith⟩

/-- Thickening a measurable set of times on a unit segment occupies a
controlled amount of ambient volume. This Fubini estimate does not choose
coordinates transverse to the segment. -/
theorem line_ball_occupancy {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    volume E * volume (Metric.ball (0 : Space n) δ) ≤
      ENNReal.ofReal (2 * δ) * volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
  let S : Set (ℝ × Space n) :=
    {z | z.1 ∈ E ∧ z.2 ∈ Metric.ball (x + z.1 • ω) δ}
  have hS : MeasurableSet S := by
    change MeasurableSet ((Prod.fst ⁻¹' E) ∩ {z : ℝ × Space n | dist z.2 (x + z.1 • ω) < δ})
    apply (hE.preimage measurable_fst).inter
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let F : ℝ → Space n → ℝ≥0∞ := fun t y ↦ S.indicator (fun _ ↦ 1) (t, y)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hfirst (t : ℝ) : (∫⁻ y, F t y) =
      E.indicator (fun _ ↦ volume (Metric.ball (0 : Space n) δ)) t := by
    by_cases ht : t ∈ E
    · have heq : F t = (Metric.ball (x + t • ω) δ).indicator (fun _ ↦ 1) := by
        funext y
        simp [F, S, Set.indicator, ht]
      rw [heq, lintegral_indicator measurableSet_ball]
      simp [ht, Measure.addHaar_ball_center]
    · have heq : F t = 0 := by funext y; simp [F, S, Set.indicator, ht]
      simp [heq, ht]
  have hsecond (y : Space n) : (∫⁻ t, F t y) ≤
      (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
    by_cases hy : y ∈ A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x
    · rw [Set.indicator_of_mem hy]
      calc
        (∫⁻ t, F t y) ≤ ∫⁻ t, (Set.Ioo (inner ℝ (y - x) ω - δ)
            (inner ℝ (y - x) ω + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : (t, y) ∈ S
          · have hi := line_ball_times_subset_interval hω ht.2
            simp [F, ht, hi]
          · simp [F, ht]
        _ = ENNReal.ofReal (2 * δ) := by
          rw [lintegral_indicator measurableSet_Ioo]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          congr 1
          ring
    · have heq : (fun t ↦ F t y) = 0 := by
        funext t
        have ht : (t, y) ∉ S := by
          intro ht
          exact hy ⟨hthick t ht.1 ht.2, mem_tube_iff.mpr ⟨t, hEI ht.1, ht.2⟩⟩
        simp [F, ht]
      rw [heq, Set.indicator_of_notMem hy]
      change (∫⁻ t : ℝ, (0 : ℝ≥0∞)) ≤ 0
      simp
  calc
    volume E * volume (Metric.ball (0 : Space n) δ) = ∫⁻ t, ∫⁻ y, F t y := by
      simp_rw [hfirst]
      rw [lintegral_indicator hE]
      simp [mul_comm]
    _ = ∫⁻ y, ∫⁻ t, F t y := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ y, (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
      lintegral_mono hsecond
    _ = _ := by rw [lintegral_indicator (hA.inter (measurableSet_tube _ _ _))]; simp

def lineOccupancyConstant (n : ℕ) : ℝ := 1 / 2 ^ (n + 2)

theorem lineOccupancyConstant_pos (n : ℕ) : 0 < lineOccupancyConstant n := by
  unfold lineOccupancyConstant
  positivity

theorem scaled_occupancy_average_le {e b t a d c : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hocc : e * b ≤ d * a) (hscale : d * c * t ≤ b) : c * e ≤ a / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  calc
    d * (c * e * t) = e * (d * c * t) := by ring
    _ ≤ e * b := mul_le_mul' le_rfl hscale
    _ ≤ d * a := hocc

theorem lineOccupancyConstant_volume_bound {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {ω : Space n} (hω : ‖ω‖ = 1)
    (x : Space n) :
    ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤
      volume (Metric.ball (0 : Space n) δ) := by
  have hvol : volume (OAI.MeasureTheory.Kakeya.tube δ ω x) ≤ ENNReal.ofReal
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal (volume.real (OAI.MeasureTheory.Kakeya.tube δ ω x)) :=
        (ENNReal.ofReal_toReal (volume_tube_lt_top _ _ _).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (volume_tube_real_upper hn hδ hδone hω x)
  have hpow : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 * δ) * lineOccupancyConstant n *
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) =
      δ ^ n * volume.real (Metric.ball (0 : Space n) 1) := by
    unfold lineOccupancyConstant
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * ENNReal.ofReal
        ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by gcongr
    _ = ENNReal.ofReal (δ ^ n * volume.real (Metric.ball (0 : Space n) 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lineOccupancyConstant_pos n).le), heq]
    _ = volume (Metric.ball (0 : Space n) δ) := by
      rw [Measure.addHaar_ball_of_pos volume _ hδ]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_toReal measure_ball_lt_top.ne

theorem kakeya_indicator_ge_line_measure {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    ENNReal.ofReal (lineOccupancyConstant n) * volume E ≤
      OAI.MeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have h := scaled_occupancy_average_le
    (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
    (by positivity : ENNReal.ofReal (2 * δ) ≠ 0) ENNReal.ofReal_ne_top
    (line_ball_occupancy hδ hω hE hEI hA hthick)
    (lineOccupancyConstant_volume_bound hn hδ hδone hω x)
  have hmass : (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) := by
    have heq : (fun y ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, lintegral_indicator hA]
    simp [Measure.restrict_apply hA]
  calc
    _ ≤ volume (A ∩ OAI.MeasureTheory.Kakeya.tube δ ω x) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := h
    _ = (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x) := by rw [hmass]
    _ ≤ _ := le_iSup (fun x : Space n ↦
      (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω x)) x

end OAI.MeasureTheory.Kakeya
