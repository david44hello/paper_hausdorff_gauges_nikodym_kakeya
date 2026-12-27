-- Adapted from https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
-- Apache-2.0. Includes Geometry/Nikodym/Projective.lean and the modules identified below.
-- Modified imports, declaration selection and proofs for Lean 4.37.1. See NOTICE.
module
public import Gauges.External.Tubes

@[expose] public section

-- Adapted from lean/OAI/Geometry/Nikodym/Projective.lean
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projective involution exchanging a passing point on the hyperplane
`t = 0` with a line direction. It is used only off that hyperplane. -/
def projective (p : E × ℝ) : E × ℝ := (p.2⁻¹ • p.1,p.2⁻¹)

theorem projective_involutive {p : E × ℝ} (hp : p.2 ≠ 0) :
    projective (projective p) = p := by
  simp only [projective,inv_inv,smul_smul,mul_inv_cancel₀ hp,one_smul]

theorem projective_line (x v : E) {t : ℝ} (ht : t ≠ 0) :
    projective (x + t • v,t) = (v,0) + t⁻¹ • (x,1) := by
  ext <;> simp only [projective,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_add,smul_smul,inv_mul_cancel₀ ht,one_smul,smul_eq_mul,mul_one,zero_add]
  exact add_comm _ _

theorem projective_injectiveOn :
    InjOn (projective : E × ℝ → E × ℝ) {p | p.2 ≠ 0} := by
  intro p hp q hq he
  have h := congrArg projective he
  simpa only [projective_involutive hp,projective_involutive hq] using h

theorem projective_mapsTo :
    MapsTo (projective : E × ℝ → E × ℝ) {p | p.2 ≠ 0} {p | p.2 ≠ 0} :=
  fun _ h => inv_ne_zero h

theorem contDiffAt_projective {p : E × ℝ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (projective : E × ℝ → E × ℝ) p := by
  exact ((contDiffAt_snd.inv hp).smul contDiffAt_fst).prodMk (contDiffAt_snd.inv hp)

theorem contDiffOn_projective :
    ContDiffOn ℝ ∞ (projective : E × ℝ → E × ℝ) {p | p.2 ≠ 0} :=
  fun _ hp => (contDiffAt_projective hp).contDiffWithinAt

theorem projective_sub (p q : E × ℝ) :
    projective p - projective q =
      (p.2⁻¹ • (p.1-q.1) + (p.2⁻¹-q.2⁻¹) • q.1,p.2⁻¹-q.2⁻¹) := by
  ext <;> simp only [projective,Prod.fst_sub,Prod.snd_sub,smul_sub,sub_smul]
  abel

/-- Reciprocal distortion on a fixed annular strip. -/
theorem abs_inv_sub_inv_le {a t u : ℝ} (ha : 0 < a)
    (ht : a ≤ |t|) (hu : a ≤ |u|) :
    |t⁻¹-u⁻¹| ≤ |t-u| / a ^ 2 := by
  have ht0 : t ≠ 0 := abs_pos.mp (ha.trans_le ht)
  have hu0 : u ≠ 0 := abs_pos.mp (ha.trans_le hu)
  rw [inv_sub_inv ht0 hu0,abs_div,abs_mul,abs_sub_comm]
  apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos ha)
  nlinarith [mul_le_mul ht hu ha.le (abs_nonneg t)]

/-- The projective map has uniformly bounded distortion on bounded pieces
away from its pole, the precise fact required for tube neighborhoods. -/
theorem dist_projective_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (p q : E × ℝ) (hp : a ≤ |p.2|) (hq : a ≤ |q.2|) (hy : ‖q.1‖ ≤ R) :
    dist (projective p) (projective q) ≤
      (a⁻¹ + (R+1) / a^2) * dist p q := by
  have hd1 : ‖p.1-q.1‖ ≤ dist p q := by
    rw [dist_eq_norm,Prod.norm_def]
    exact le_max_left _ _
  have hd2 : |p.2-q.2| ≤ dist p q := by
    rw [dist_eq_norm,Prod.norm_def]
    exact le_max_right _ _
  have hi : |p.2⁻¹| ≤ a⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ ha hp
  have hs := abs_inv_sub_inv_le ha hp hq
  have hs' : |p.2⁻¹-q.2⁻¹| ≤ dist p q / a^2 :=
    hs.trans (div_le_div_of_nonneg_right hd2 (sq_nonneg a))
  rw [dist_eq_norm,projective_sub,Prod.norm_def]
  apply max_le
  · calc
      _ ≤ ‖p.2⁻¹ • (p.1-q.1)‖ + ‖(p.2⁻¹-q.2⁻¹) • q.1‖ := norm_add_le _ _
      _ = |p.2⁻¹| * ‖p.1-q.1‖ + |p.2⁻¹-q.2⁻¹| * ‖q.1‖ := by
        simp only [norm_smul,Real.norm_eq_abs]
      _ ≤ a⁻¹*dist p q + (dist p q/a^2)*R :=
        add_le_add (mul_le_mul hi hd1 (norm_nonneg _) (inv_nonneg.mpr ha.le))
          (mul_le_mul hs' hy (norm_nonneg _) (by positivity))
      _ ≤ _ := by
        have : 0 ≤ dist p q / a^2 := by positivity
        rw [show (a⁻¹ + (R+1)/a^2)*dist p q =
          a⁻¹*dist p q + (dist p q/a^2)*R + dist p q/a^2 by ring]
        nlinarith
  · rw [Real.norm_eq_abs]
    apply hs'.trans
    have hnon : 0 ≤ a⁻¹*dist p q := by positivity
    have hmul : 0 ≤ R*(dist p q/a^2) := by positivity
    rw [show (a⁻¹ + (R+1)/a^2)*dist p q =
      a⁻¹*dist p q + R*(dist p q/a^2) + dist p q/a^2 by ring]
    nlinarith

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/MeasureTransport.lean
noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A Lipschitz map changes any finite-dimensional Haar volume by at most
its Lipschitz constant to the ambient dimension. The normalization cancels
through the genuine Hausdorff/Haar comparison. -/
theorem haar_image_le_of_lipschitzOn (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : NNReal} {f : E → E} {s : Set E} (hf : LipschitzOnWith K f s) :
    μ (f '' s) ≤ (K : ℝ≥0∞) ^ finrank ℝ E * μ s := by
  let ν : Measure E := Measure.hausdorffMeasure (finrank ℝ E)
  let c : NNReal := Measure.addHaarScalarFactor ν μ
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ
  have he : ν = c • μ := Measure.isAddLeftInvariant_eq_smul ν μ
  have h := hf.hausdorffMeasure_image_le (by positivity : (0 : ℝ) ≤ finrank ℝ E)
  change ν (f '' s) ≤ (K : ℝ≥0∞) ^ (finrank ℝ E : ℝ) * ν s at h
  rw [he,smul_apply,smul_apply] at h
  change (c : ℝ≥0∞) * μ (f '' s) ≤
    (K : ℝ≥0∞) ^ (finrank ℝ E : ℝ) * ((c : ℝ≥0∞) * μ s) at h
  rw [ENNReal.rpow_natCast] at h
  apply (ENNReal.mul_le_mul_iff_left (by exact_mod_cast hc.ne') ENNReal.coe_ne_top).mp
  simpa only [mul_comm, mul_left_comm, mul_assoc] using h

/-- A local inverse with bounded Lipschitz constant controls the pullback
measure. Only inverse identities on the actual source set are required. -/
theorem map_restrict_le_of_lipschitz_inverse (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : NNReal} {f g : E → E} {s t : Set E}
    (hf : Measurable f) (hg : LipschitzOnWith K g t)
    (hmap : MapsTo f s t) (hinv : ∀ x ∈ s, g (f x) = x) :
    Measure.map f (μ.restrict s) ≤ (K : ℝ≥0∞) ^ finrank ℝ E • μ := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hf hA,Measure.restrict_apply (hf hA),smul_apply,smul_eq_mul]
  have hs : f ⁻¹' A ∩ s ⊆ g '' (A ∩ t) := by
    intro x hx
    exact ⟨f x,⟨hx.1,hmap hx.2⟩,hinv x hx.2⟩
  exact (measure_mono hs).trans ((haar_image_le_of_lipschitzOn μ
    (hg.mono inter_subset_right)).trans (mul_le_mul' le_rfl (measure_mono inter_subset_left)))

theorem lintegral_comp_restrict_le_of_lipschitz_inverse
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : NNReal} {f g : E → E} {s t : Set E}
    (hf : Measurable f) (hg : LipschitzOnWith K g t)
    (hmap : MapsTo f s t) (hinv : ∀ x ∈ s, g (f x) = x)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in s, F (f x) ∂μ) ≤ (K : ℝ≥0∞) ^ finrank ℝ E * ∫⁻ y, F y ∂μ := by
  rw [← lintegral_map hF hf]
  calc
    _ ≤ ∫⁻ y, F y ∂((K : ℝ≥0∞) ^ finrank ℝ E • μ) :=
      lintegral_mono' (map_restrict_le_of_lipschitz_inverse μ hf hg hmap hinv) le_rfl
    _ = _ := lintegral_smul_measure _ _

/-- Integral transport on actual source and target sets; the inverse is
required only along the source, not globally. -/
theorem lintegral_restrict_le_of_lipschitz_inverse
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : NNReal} {f g : E → E} {s t T : Set E}
    (hs : MeasurableSet s) (hT : MeasurableSet T)
    (hf : Measurable f) (hgmeas : Measurable g) (hg : LipschitzOnWith K g t)
    (hmap : MapsTo f s t) (hmapT : MapsTo f s T)
    (hinv : ∀ x ∈ s, g (f x) = x)
    {F : E → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x in s, F x ∂μ) ≤ (K : ℝ≥0∞) ^ finrank ℝ E * ∫⁻ y in T, F (g y) ∂μ := by
  have he : (∫⁻ x in s, F x ∂μ) =
      ∫⁻ x in s, T.indicator (F ∘ g) (f x) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    simp only [Set.indicator_of_mem (hmapT hx), Function.comp_apply, hinv x hx]
  rw [he]
  have h := lintegral_comp_restrict_le_of_lipschitz_inverse μ hf hg hmap hinv
    ((hF.comp hgmeas).indicator hT)
  simpa only [lintegral_indicator hT, Function.comp_apply] using h

theorem eLpNorm_indicator_comp_le_of_lipschitz_inverse
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {K : NNReal} {f g : E → E} {s t : Set E}
    (hs : MeasurableSet s) (hf : Measurable f) (hg : LipschitzOnWith K g t)
    (hmap : MapsTo f s t) (hinv : ∀ x ∈ s, g (f x) = x)
    {F : E → ℂ} (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (s.indicator (F ∘ f)) p μ ≤
      ((K : ℝ≥0∞) ^ finrank ℝ E) ^ (1/p).toReal * eLpNorm F p μ := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    ← eLpNorm_map_measure hF.aestronglyMeasurable hf.aemeasurable]
  exact eLpNorm_le_of_measure_le_smul (map_restrict_le_of_lipschitz_inverse μ hf hg hmap hinv)

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/ProjectiveIntegral.lean
noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_projective : Measurable (projective : E × ℝ → E × ℝ) := by
  unfold projective
  fun_prop

def projectiveDistortion (a R : ℝ) : ℝ := a⁻¹ + (R+1)/a^2

theorem projectiveDistortion_pos {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    0 < projectiveDistortion a R := by unfold projectiveDistortion; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lipschitzOn_projective {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨projectiveDistortion a R,(projectiveDistortion_pos ha hR).le⟩
      (projective : E × ℝ → E × ℝ) {p | a ≤ |p.2| ∧ ‖p.1‖ ≤ R} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  exact dist_projective_le ha hR p q hp.1 hq.1 hq.2

/-- Quantitative projective transport on a bounded strip away from the pole.
No Jacobian formula or unproved change-of-variables premise is used. -/
theorem lintegral_projective_strip
    (μ : Measure (E × ℝ)) [Measure.IsAddHaarMeasure μ]
    {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 ≤ R)
    {s T : Set (E × ℝ)} (hs : MeasurableSet s) (hT : MeasurableSet T)
    (hstrip : ∀ p ∈ s, a ≤ |p.2| ∧ |p.2| ≤ b ∧ ‖p.1‖ ≤ R)
    (himage : MapsTo projective s T) {F : E × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p in s, F p ∂μ) ≤
      ENNReal.ofReal (projectiveDistortion b⁻¹ (R/a)) ^ finrank ℝ (E × ℝ) *
        ∫⁻ q in T, F (projective q) ∂μ := by
  have hRa : 0 ≤ R/a := div_nonneg hR ha.le
  have hmap : MapsTo (projective : E × ℝ → E × ℝ) s
      {q | b⁻¹ ≤ |q.2| ∧ ‖q.1‖ ≤ R/a} := by
    intro p hp
    obtain ⟨hpa,hpb,hpR⟩ := hstrip p hp
    have hp0 : 0 < |p.2| := ha.trans_le hpa
    constructor
    · change b⁻¹ ≤ |p.2⁻¹|
      rw [abs_inv]
      exact inv_anti₀ hp0 hpb
    · change ‖p.2⁻¹ • p.1‖ ≤ R/a
      rw [norm_smul,Real.norm_eq_abs,abs_inv,div_eq_mul_inv]
      calc
        _ ≤ a⁻¹ * R := mul_le_mul (inv_anti₀ ha hpa) hpR
          (norm_nonneg _) (inv_nonneg.mpr ha.le)
        _ = R * a⁻¹ := mul_comm _ _
  have hi : ∀ p ∈ s, projective (projective p) = p := by
    intro p hp
    exact projective_involutive (abs_pos.mp (ha.trans_le (hstrip p hp).1))
  have h := lintegral_restrict_le_of_lipschitz_inverse μ hs hT
    measurable_projective measurable_projective
    (lipschitzOn_projective (inv_pos.mpr hb) hRa) hmap himage hi hF
  simpa only [ENNReal.ofReal_eq_coe_nnreal (projectiveDistortion_pos (inv_pos.mpr hb) hRa).le]
    using! h

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/ProjectiveLp.lean
noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A truncated projective pullback is bounded on every `Lᵖ`.
The norm distortion is derived from the actual inverse geometry. -/
theorem eLpNorm_projective_truncated
    (μ : Measure (E × ℝ)) [Measure.IsAddHaarMeasure μ]
    {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    {s : Set (E × ℝ)} (hs : MeasurableSet s)
    (hstrip : ∀ q ∈ s, a ≤ |q.2| ∧ ‖q.1‖ ≤ R)
    {F : E × ℝ → ℂ} (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (fun q => s.indicator F (projective q)) p μ ≤
      (ENNReal.ofReal (projectiveDistortion a R) ^ finrank ℝ (E × ℝ)) ^
        (1/p).toReal * eLpNorm F p μ := by
  let K : NNReal := ⟨projectiveDistortion a R,(projectiveDistortion_pos ha hR).le⟩
  have hLip : LipschitzOnWith K (projective : E × ℝ → E × ℝ) s :=
    (lipschitzOn_projective ha hR).mono hstrip
  have hmap : MapsTo (projective : E × ℝ → E × ℝ) (projective ⁻¹' s) s :=
    fun _ hq => hq
  have hi : ∀ q ∈ projective ⁻¹' s, projective (projective q) = q := by
    intro q hq
    have h := (hstrip (projective q) hq).1
    have hq0 : q.2 ≠ 0 := by
      intro hz
      simp only [projective,hz,inv_zero,abs_zero] at h
      linarith
    exact projective_involutive hq0
  have h := eLpNorm_indicator_comp_le_of_lipschitz_inverse μ
    (hs.preimage measurable_projective) measurable_projective hLip hmap hi hF p
  have he : (fun q => s.indicator F (projective q)) =
      (projective ⁻¹' s).indicator (F ∘ projective) := by
    ext q
    by_cases hq : projective q ∈ s <;> simp [hq]
  rw [he]
  simpa only [K,ENNReal.ofReal_eq_coe_nnreal (projectiveDistortion_pos ha hR).le] using! h

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/ProjectiveTube.lean
noncomputable section
open Set
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def linePiece (x v : E) (a b : ℝ) : Set (E × ℝ) :=
  {p | ∃ t ∈ Icc a b, p = (x+t • v,t)}

def transformedLinePiece (x v : E) (a b : ℝ) : Set (E × ℝ) :=
  {p | ∃ s ∈ Icc b⁻¹ a⁻¹, p = (v,0)+s • (x,1)}

def neighborhood {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (A : Set X) : Set X :=
  {p | ∃ q ∈ A, dist p q < δ}

theorem isOpen_neighborhood {X : Type*} [PseudoMetricSpace X] (δ : ℝ) (A : Set X) :
    IsOpen (neighborhood δ A) := by
  have he : neighborhood δ A = ⋃ q ∈ A, Metric.ball q δ := by
    ext p
    simp only [neighborhood, mem_ofPred_eq, mem_iUnion, Metric.mem_ball, exists_prop]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball

theorem projective_linePiece {x v : E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    projective '' linePiece x v a b = transformedLinePiece x v a b := by
  ext p
  constructor
  · rintro ⟨q,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨t⁻¹,⟨inv_anti₀ (ha.trans_le ht.1) ht.2,inv_anti₀ ha ht.1⟩,?_⟩
    exact projective_line x v (ha.trans_le ht.1).ne'
  · rintro ⟨s,hs,rfl⟩
    have hb : 0 < b := ha.trans_le hab
    have hs0 : 0 < s := (inv_pos.mpr hb).trans_le hs.1
    refine ⟨(x+s⁻¹ • v,s⁻¹),⟨s⁻¹,?_,rfl⟩,?_⟩
    · constructor
      · simpa only [inv_inv] using inv_anti₀ hs0 hs.2
      · simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hb) hs.1
    · simpa only [inv_inv] using projective_line x v (inv_ne_zero hs0.ne')

theorem norm_line_first_le {x v : E} {a b X V t : ℝ}
    (ha : 0 ≤ a) (ht : t ∈ Icc a b) (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ V) :
    ‖x+t • v‖ ≤ X+b*V := by
  have ht0 : 0 ≤ t := ha.trans ht.1
  calc
    _ ≤ ‖x‖+‖t • v‖ := norm_add_le _ _
    _ = ‖x‖+t*‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
    _ ≤ X+b*V := add_le_add hx (mul_le_mul ht.2 hv (norm_nonneg _) (ht0.trans ht.2))

/-- Rounded tubes on a positive time strip are sent into comparable
rounded tubes around the projectively transformed line piece. -/
theorem projective_neighborhood_linePiece {x v : E} {a b X V δ : ℝ}
    (ha : 0 < a) (hX : 0 ≤ X) (hV : 0 ≤ V) (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ V)
    (hδ : 0 < δ) (hδa : δ ≤ a/2) :
    projective '' neighborhood δ (linePiece x v a b) ⊆
      neighborhood (((a/2)⁻¹+(X+b*V+1)/(a/2)^2)*δ)
        (transformedLinePiece x v a b) := by
  rintro p ⟨q,⟨w,⟨t,ht,rfl⟩,hq⟩,rfl⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hat : a ≤ t := ht.1
  have hb0 : 0 ≤ b := ht0.le.trans ht.2
  have hqtime : |q.2-t| < δ := by
    apply lt_of_le_of_lt _ hq
    rw [dist_eq_norm,Prod.norm_def]
    exact le_max_right _ _
  have hqt : a/2 ≤ |q.2| := by
    have h := (abs_lt.mp hqtime).1
    have hqpos : 0 < q.2 := by linarith
    rw [abs_of_pos hqpos]
    linarith
  have htabs : a/2 ≤ |t| := by rw [abs_of_pos ht0]; linarith
  have hR : 0 ≤ X+b*V := by positivity
  have hC : 0 < (a/2)⁻¹+(X+b*V+1)/(a/2)^2 := by positivity
  refine ⟨projective (x+t • v,t),?_,?_⟩
  · refine ⟨t⁻¹,⟨inv_anti₀ ht0 ht.2,inv_anti₀ ha ht.1⟩,projective_line x v ht0.ne'⟩
  · exact (dist_projective_le (by linarith : 0 < a/2) hR q (x+t • v,t)
      hqt htabs (norm_line_first_le ha.le ht hx hv)).trans_lt
        (mul_lt_mul_of_pos_left hq hC)

theorem normalized_neighborhood_in_strip {x v : E} {X V δ : ℝ}
    (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ V) (hδ : δ ≤ 1/2) :
    ∀ p ∈ neighborhood δ (linePiece x v 1 2),
      (1/2 : ℝ) ≤ |p.2| ∧ |p.2| ≤ 3 ∧ ‖p.1‖ ≤ X+2*V+1 := by
  rintro p ⟨q,⟨t,ht,rfl⟩,hp⟩
  have ht1 : 1 ≤ t := ht.1
  have ht2 : t ≤ 2 := ht.2
  have htime : |p.2-t| < δ := by
    apply lt_of_le_of_lt _ hp
    rw [dist_eq_norm,Prod.norm_def]
    exact le_max_right _ _
  have hfst : ‖p.1-(x+t • v)‖ < δ := by
    apply lt_of_le_of_lt _ hp
    rw [dist_eq_norm,Prod.norm_def]
    exact le_max_left _ _
  have hlow := (abs_lt.mp htime).1
  have hhigh := (abs_lt.mp htime).2
  have hpos : 0 < p.2 := by linarith
  rw [abs_of_pos hpos]
  refine ⟨by linarith,by linarith,?_⟩
  calc
    ‖p.1‖ ≤ ‖p.1-(x+t • v)‖+‖x+t • v‖ := norm_le_norm_sub_add _ _
    _ ≤ δ+(X+2*V) := add_le_add hfst.le (norm_line_first_le (by norm_num) ht hx hv)
    _ ≤ X+2*V+1 := by linarith

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/Coordinates.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set
namespace OAI.Geometry.Nikodym

def projectiveJoinLinear (d : ℕ) : (Space d × ℝ) ≃ₗ[ℝ] Space (d+1) where
  toFun p := WithLp.toLp 2 (Fin.cases p.2 (fun i => p.1 i))
  invFun x := (WithLp.toLp 2 (fun i => x i.succ),x 0)
  map_add' p q := by ext i; cases i using Fin.cases <;> rfl
  map_smul' c p := by ext i; cases i using Fin.cases <;> rfl
  left_inv p := by
    apply Prod.ext
    · ext i
      rfl
    · rfl
  right_inv x := by ext i; cases i using Fin.cases <;> rfl

def projectiveJoin (d : ℕ) : (Space d × ℝ) ≃L[ℝ] Space (d+1) :=
  (projectiveJoinLinear d).toContinuousLinearEquiv

@[simp] theorem projectiveJoin_zero (d : ℕ) (p : Space d × ℝ) :
    projectiveJoin d p 0 = p.2 := rfl

@[simp] theorem projectiveJoin_succ (d : ℕ) (p : Space d × ℝ) (i : Fin d) :
    projectiveJoin d p i.succ = p.1 i := rfl

@[simp] theorem projectiveJoin_symm_first (d : ℕ) (x : Space (d+1)) (i : Fin d) :
    ((projectiveJoin d).symm x).1 i = x i.succ := rfl

@[simp] theorem projectiveJoin_symm_second (d : ℕ) (x : Space (d+1)) :
    ((projectiveJoin d).symm x).2 = x 0 := rfl

theorem projectiveJoin_norm_sq (d : ℕ) (p : Space d × ℝ) :
    ‖projectiveJoin d p‖^2 = ‖p.1‖^2 + |p.2|^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,EuclideanSpace.real_norm_sq_eq]
  simp only [projectiveJoin_zero,projectiveJoin_succ,sq_abs]
  ring

theorem projectiveJoin_norm_le (d : ℕ) (p : Space d × ℝ) :
    ‖projectiveJoin d p‖ ≤ ‖p.1‖+|p.2| := by
  have h := projectiveJoin_norm_sq d p
  nlinarith [norm_nonneg (projectiveJoin d p),norm_nonneg p.1,abs_nonneg p.2,
    mul_nonneg (norm_nonneg p.1) (abs_nonneg p.2)]

theorem norm_projectiveJoin_le_two (d : ℕ) :
    ‖(projectiveJoin d : (Space d × ℝ) →L[ℝ] Space (d+1))‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound (f := (projectiveJoin d).toContinuousLinearMap) (by norm_num)
  intro p
  apply (projectiveJoin_norm_le d p).trans
  rw [Prod.norm_def,Real.norm_eq_abs]
  nlinarith [le_max_left ‖p.1‖ |p.2|,le_max_right ‖p.1‖ |p.2|]

theorem projectiveJoin_symm_norm_le (d : ℕ) (x : Space (d+1)) :
    ‖(projectiveJoin d).symm x‖ ≤ ‖x‖ := by
  have h := projectiveJoin_norm_sq d ((projectiveJoin d).symm x)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [Prod.norm_def,Real.norm_eq_abs]
  apply max_le <;> nlinarith [norm_nonneg x,norm_nonneg ((projectiveJoin d).symm x).1,
    abs_nonneg ((projectiveJoin d).symm x).2,sq_nonneg ‖((projectiveJoin d).symm x).1‖,
    sq_nonneg |((projectiveJoin d).symm x).2|]

theorem norm_projectiveJoin_symm_le_one (d : ℕ) :
    ‖((projectiveJoin d).symm : Space (d+1) →L[ℝ] (Space d × ℝ))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound (f := (projectiveJoin d).symm.toContinuousLinearMap) zero_le_one
  intro x
  simpa only [one_mul] using! projectiveJoin_symm_norm_le d x

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/CoordinateMeasure.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set
namespace OAI.Geometry.Nikodym

def projectiveJoinIsometry (d : ℕ) : WithLp 2 (Space d × ℝ) ≃ₗᵢ[ℝ] Space (d+1) where
  toLinearEquiv := (WithLp.linearEquiv 2 ℝ (Space d × ℝ)).trans (projectiveJoinLinear d)
  norm_map' p := by
    change ‖projectiveJoin d (WithLp.ofLp p)‖ = ‖p‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [projectiveJoin_norm_sq,WithLp.prod_norm_sq_eq_of_L2]
    rfl

theorem measurePreserving_projectiveJoin (d : ℕ) :
    MeasurePreserving (projectiveJoin d) volume volume := by
  have h := (projectiveJoinIsometry d).measurePreserving.comp
    (WithLp.volume_preserving_toLp (U:=Space d) (V:=ℝ))
  convert h using 1
  funext p
  rfl

theorem measurePreserving_projectiveJoin_symm (d : ℕ) :
    MeasurePreserving (projectiveJoin d).symm volume volume := by
  have h := (WithLp.volume_preserving_ofLp (U:=Space d) (V:=ℝ)).comp
    (projectiveJoinIsometry d).symm.measurePreserving
  convert h using 1
  funext x
  rfl

@[simp] theorem map_projectiveJoin_symm_volume (d : ℕ) :
    Measure.map (projectiveJoin d).symm volume = volume :=
  (measurePreserving_projectiveJoin_symm d).map_eq

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/Cone.lean
noncomputable section
open Set
namespace OAI.Geometry.Nikodym

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def cone (p : E × ℝ) : E × ℝ := (p.2 • p.1,p.2)
def coneInverse (p : E × ℝ) : E × ℝ := (p.2⁻¹ • p.1,p.2)

theorem coneInverse_cone {p : E × ℝ} (hp : p.2 ≠ 0) :
    coneInverse (cone p) = p := by
  simp only [cone,coneInverse,smul_smul,inv_mul_cancel₀ hp,one_smul]

theorem dist_coneInverse_le {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (p q : E × ℝ) (hp : a ≤ |p.2|) (hq : a ≤ |q.2|) (hy : ‖q.1‖ ≤ R) :
    dist (coneInverse p) (coneInverse q) ≤
      (projectiveDistortion a R+1)*dist p q := by
  have hP := dist_projective_le ha hR p q hp hq hy
  change dist (projective p) (projective q) ≤ projectiveDistortion a R * dist p q at hP
  have hpos := (projectiveDistortion_pos ha hR).le
  rw [dist_eq_norm,Prod.norm_def]
  apply max_le
  · have hfst : ‖(coneInverse p-coneInverse q).1‖ ≤
        dist (projective p) (projective q) := by
      rw [dist_eq_norm,Prod.norm_def]
      exact le_max_left _ _
    exact (hfst.trans hP).trans (by nlinarith [dist_nonneg (x:=p) (y:=q)])
  · have hsnd : ‖(coneInverse p-coneInverse q).2‖ ≤ dist p q := by
      rw [dist_eq_norm,Prod.norm_def]
      exact le_max_right _ _
    exact hsnd.trans (by nlinarith [dist_nonneg (x:=p) (y:=q)])

theorem lipschitzOn_coneInverse {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    LipschitzOnWith ⟨projectiveDistortion a R+1,by linarith [projectiveDistortion_pos ha hR]⟩
      (coneInverse : E × ℝ → E × ℝ) {p | a ≤ |p.2| ∧ ‖p.1‖ ≤ R} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  exact dist_coneInverse_le ha hR p q hp.1 hq.1 hq.2

variable [MeasurableSpace E] [BorelSpace E]

theorem measurable_cone : Measurable (cone : E × ℝ → E × ℝ) := by
  unfold cone
  fun_prop

theorem measurable_coneInverse : Measurable (coneInverse : E × ℝ → E × ℝ) := by
  unfold coneInverse
  fun_prop

end OAI.Geometry.Nikodym
end
