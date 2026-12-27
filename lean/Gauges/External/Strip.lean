-- Adapted from https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
-- Apache-2.0. Includes Geometry/Nikodym/StripMass.lean and the modules identified below.
-- Modified imports, declaration selection and proofs for Lean 4.37.1. See NOTICE.
module
public import Gauges.External.Chart

@[expose] public section

-- Adapted from lean/OAI/Geometry/Nikodym/ProjectiveKakeya.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open Set Metric
namespace OAI.Geometry.Nikodym


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_interval_subset_unitSegment {n : ℕ} (c w : Space n)
    (hw : w ≠ 0) (hwn : ‖w‖ ≤ 2) :
    {y | ∃ t ∈ Icc (1/2 : ℝ) 1, y = c+t • w} ⊆
      OAI.MeasureTheory.Kakeya.unitSegment (‖w‖⁻¹ • w) (c+(3/4 : ℝ) • w) := by
  rintro y ⟨t,ht,rfl⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨(t-3/4)*‖w‖,?_,?_⟩
  · constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) hn.le,
      mul_nonneg (sub_nonneg.mpr ht.2) hn.le]
  · rw [smul_smul,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one,
      add_assoc,← add_smul]
    congr 1
    congr 1
    ring

theorem norm_normalized {n : ℕ} {w : Space n} (hw : w ≠ 0) :
    ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem neighborhood_unitSegment_eq_tube {n : ℕ} (δ : ℝ) (ω c : Space n) :
    neighborhood δ (OAI.MeasureTheory.Kakeya.unitSegment ω c) = OAI.MeasureTheory.Kakeya.tube δ ω c := by
  ext y
  constructor
  · rintro ⟨z,⟨t,ht,rfl⟩,hz⟩
    exact OAI.MeasureTheory.Kakeya.mem_tube_iff.mpr ⟨t,ht,hz⟩
  · rintro hy
    obtain ⟨t,ht,hz⟩ := OAI.MeasureTheory.Kakeya.mem_tube_iff.mp hy
    exact ⟨c+t • ω,⟨t,ht,rfl⟩,hz⟩

theorem linear_image_neighborhood {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {δ A : ℝ} (hA : 0 < A) (hL : ‖L‖ ≤ A) (s : Set E) :
    L '' neighborhood δ s ⊆ neighborhood (A*δ) (L '' s) := by
  rintro y ⟨x,⟨z,hz,hd⟩,rfl⟩
  refine ⟨L z,⟨z,hz,rfl⟩,?_⟩
  calc
    dist (L x) (L z) ≤ ‖L‖ * dist x z := L.lipschitzWith.dist_le_mul _ _
    _ ≤ A * dist x z := mul_le_mul_of_nonneg_right hL dist_nonneg
    _ < A * δ := mul_lt_mul_of_pos_left hd hA

/-- A projective line segment in the normalized positive strip fits into
one unit segment with direction determined only by its passing point. -/
theorem linear_transformedLinePiece_subset {n : ℕ}
    (L : (E × ℝ) →L[ℝ] Space n) (x v : E)
    (hw : L (x,1) ≠ 0) (hwn : ‖L (x,1)‖ ≤ 2) :
    L '' transformedLinePiece x v 1 2 ⊆
      OAI.MeasureTheory.Kakeya.unitSegment (‖L (x,1)‖⁻¹ • L (x,1))
        (L (v,0)+(3/4 : ℝ) • L (x,1)) := by
  rintro y ⟨q,⟨s,hs,rfl⟩,rfl⟩
  apply normalized_interval_subset_unitSegment (L (v,0)) (L (x,1)) hw hwn
  refine ⟨s,?_,?_⟩
  · norm_num at hs ⊢
    exact hs
  · simp only [map_add,map_smul]

theorem linear_projective_neighborhood_subset_tube {n : ℕ}
    (L : (E × ℝ) →L[ℝ] Space n) (x v : E) {A X V δ : ℝ}
    (hA : 0 < A) (hL : ‖L‖ ≤ A) (hX : 0 ≤ X) (hV : 0 ≤ V)
    (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ V)
    (hw : L (x,1) ≠ 0) (hwn : ‖L (x,1)‖ ≤ 2)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1/2) :
    L '' (projective '' neighborhood δ (linePiece x v 1 2)) ⊆
      OAI.MeasureTheory.Kakeya.tube (A*((2+4*(X+2*V+1))*δ)) (‖L (x,1)‖⁻¹ • L (x,1))
        (L (v,0)+(3/4 : ℝ) • L (x,1)) := by
  have hp := projective_neighborhood_linePiece (x:=x) (v:=v) (a:=1) (b:=2)
    (by norm_num) hX hV hx hv hδ hδhalf
  have hp' : projective '' neighborhood δ (linePiece x v 1 2) ⊆
      neighborhood ((2+4*(X+2*V+1))*δ) (transformedLinePiece x v 1 2) := by
    convert hp using 1 ; ring_nf
  have hi := linear_image_neighborhood L hA hL (transformedLinePiece x v 1 2)
    (δ:=((2+4*(X+2*V+1))*δ))
  rw [← neighborhood_unitSegment_eq_tube]
  intro q hq
  obtain ⟨z,hz,hd⟩ := hi (image_mono hp' hq)
  exact ⟨z,linear_transformedLinePiece_subset L x v hw hwn hz,hd⟩

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/StripMass.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def projectivePullback {n : ℕ} (L : (E × ℝ) ≃L[ℝ] Space n)
    (f : Space n → ℂ) (y : Space n) : ℂ := f (L (projective (L.symm y)))

theorem measurable_projectivePullback {n : ℕ} (L : (E × ℝ) ≃L[ℝ] Space n)
    {f : Space n → ℂ} (hf : Measurable f) : Measurable (projectivePullback L f) :=
  hf.comp (L.continuous.measurable.comp (measurable_projective.comp L.symm.continuous.measurable))

theorem tube_mass_le_kakeya {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : Space n → ℂ) (ω c : Space n) :
    (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω c, ‖f y‖ₑ) ≤ volume (OAI.MeasureTheory.Kakeya.tube δ ω c) * OAI.MeasureTheory.Kakeya.kakeyaMaximal δ f ω := by
  have h := le_iSup (fun c : Space n =>
    (∫⁻ y in OAI.MeasureTheory.Kakeya.tube δ ω c, ‖f y‖ₑ) / volume (OAI.MeasureTheory.Kakeya.tube δ ω c)) c
  have hv0 := (OAI.MeasureTheory.Kakeya.volume_tube_pos hδ ω c).ne'
  have hvtop := (OAI.MeasureTheory.Kakeya.volume_tube_lt_top δ ω c).ne
  have hh := (ENNReal.div_le_iff hv0 hvtop).mp h
  simpa only [OAI.MeasureTheory.Kakeya.kakeyaMaximal,mul_comm] using hh

/-- The concrete normalized strip is controlled by the actual Kakeya
maximal operator after the projective involution. -/
theorem normalized_strip_mass_le_kakeya {n : ℕ}
    (L : (E × ℝ) ≃L[ℝ] Space n) (x v : E) {A X V δ : ℝ}
    (hA : 0 < A) (hL : ‖(L : (E × ℝ) →L[ℝ] Space n)‖ ≤ A)
    (hX : 0 ≤ X) (hV : 0 ≤ V) (hx : ‖x‖ ≤ X) (hv : ‖v‖ ≤ V)
    (hwn : ‖L (x,1)‖ ≤ 2) (hδ : 0 < δ) (hδhalf : δ ≤ 1/2)
    {f : Space n → ℂ} (hf : Measurable f) :
    let η := A*((2+4*(X+2*V+1))*δ)
    let ω := ‖L (x,1)‖⁻¹ • L (x,1)
    let c := L (v,0)+(3/4 : ℝ) • L (x,1)
    (∫⁻ p in neighborhood δ (linePiece x v 1 2), ‖f (L p)‖ₑ
        ∂Measure.map L.symm volume) ≤
      ENNReal.ofReal (projectiveDistortion (3:ℝ)⁻¹ ((X+2*V+1)/(1/2))) ^
        finrank ℝ (E × ℝ) * volume (OAI.MeasureTheory.Kakeya.tube η ω c) *
          OAI.MeasureTheory.Kakeya.kakeyaMaximal η (projectivePullback L f) ω := by
  dsimp only
  let μ : Measure (E × ℝ) := Measure.map L.symm volume
  let : μ.IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  let η := A*((2+4*(X+2*V+1))*δ)
  let ω := ‖L (x,1)‖⁻¹ • L (x,1)
  let c := L (v,0)+(3/4 : ℝ) • L (x,1)
  let T := OAI.MeasureTheory.Kakeya.tube η ω c
  have hη : 0 < η := by dsimp [η]; positivity
  have hw : L (x,1) ≠ 0 := by
    intro he
    have hh : (x,(1:ℝ)) = 0 := L.injective (he.trans (map_zero L).symm)
    have := congrArg Prod.snd hh
    norm_num at this
  have hT : MeasurableSet T := OAI.MeasureTheory.Kakeya.measurableSet_tube _ _ _
  have hmap : MapsTo projective (neighborhood δ (linePiece x v 1 2)) (L ⁻¹' T) := by
    intro p hp
    exact linear_projective_neighborhood_subset_tube (L : (E × ℝ) →L[ℝ] Space n)
      x v hA hL hX hV hx hv hw hwn hδ hδhalf ⟨projective p,⟨p,hp,rfl⟩,rfl⟩
  have htrans := lintegral_projective_strip μ (a:=1/2) (b:=3) (R:=X+2*V+1)
    (by norm_num) (by norm_num) (by positivity)
    (isOpen_neighborhood _ _).measurableSet (hT.preimage L.continuous.measurable)
    (normalized_neighborhood_in_strip hx hv hδhalf) hmap
    ((hf.comp L.continuous.measurable).eNorm)
  have hchange : (∫⁻ q in L ⁻¹' T, ‖f (L (projective q))‖ₑ ∂μ) =
      ∫⁻ y in T, ‖projectivePullback L f y‖ₑ := by
    have hF : Measurable (fun q : E × ℝ => ‖f (L (projective q))‖ₑ) := by
      exact (hf.comp (L.continuous.measurable.comp measurable_projective)).eNorm
    have hpre : L.symm ⁻¹' (L ⁻¹' T) = T := by ext y; simp
    rw [show μ = Measure.map L.symm volume from rfl,
      setLIntegral_map (hT.preimage L.continuous.measurable) hF
        L.symm.continuous.measurable,hpre]
    rfl
  simp only [Function.comp_apply] at htrans
  rw [hchange] at htrans
  exact htrans.trans (by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (tube_mass_le_kakeya hη (projectivePullback L f) ω c))

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/TruncatedPullback.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym

def stripBox (d : ℕ) (V : ℝ) : Set (Space d × ℝ) :=
  {p | (1/2 : ℝ) ≤ |p.2| ∧ |p.2| ≤ 3 ∧ ‖p.1‖ ≤ 2+2*V}

theorem measurableSet_stripBox (d : ℕ) (V : ℝ) : MeasurableSet (stripBox d V) := by
  unfold stripBox
  measurability

def stripInput (d : ℕ) (V : ℝ) (f : Space (d+1) → ℂ) : Space (d+1) → ℂ :=
  ((projectiveJoin d).symm ⁻¹' stripBox d V).indicator f

def stripPullback (d : ℕ) (V : ℝ) (f : Space (d+1) → ℂ) : Space (d+1) → ℂ :=
  projectivePullback (projectiveJoin d) (stripInput d V f)

theorem measurable_stripInput {d : ℕ} (V : ℝ) {f : Space (d+1) → ℂ} (hf : Measurable f) :
    Measurable (stripInput d V f) :=
  hf.indicator ((measurableSet_stripBox d V).preimage (projectiveJoin d).symm.continuous.measurable)

theorem measurable_stripPullback {d : ℕ} (V : ℝ) {f : Space (d+1) → ℂ} (hf : Measurable f) :
    Measurable (stripPullback d V f) :=
  measurable_projectivePullback _ (measurable_stripInput V hf)

theorem stripInput_join {d : ℕ} (V : ℝ) (f : Space (d+1) → ℂ) (p : Space d × ℝ) :
    stripInput d V f (projectiveJoin d p) = (stripBox d V).indicator
      (fun q => f (projectiveJoin d q)) p := by
  by_cases hp : p ∈ stripBox d V <;> simp [stripInput,hp]

theorem stripInput_on_neighborhood {d : ℕ} (V : ℝ) (f : Space (d+1) → ℂ)
    {x v : Space d} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ V) (hδ : δ ≤ 1/2)
    {p : Space d × ℝ} (hp : p ∈ neighborhood δ (linePiece x v 1 2)) :
    stripInput d V f (projectiveJoin d p) = f (projectiveJoin d p) := by
  rw [stripInput_join]
  apply indicator_of_mem
  have h := normalized_neighborhood_in_strip hx hv hδ p hp
  refine ⟨h.1,h.2.1,?_⟩
  convert h.2.2 using 1 ; ring

theorem stripPullback_join {d : ℕ} (V : ℝ) (f : Space (d+1) → ℂ) (p : Space d × ℝ) :
    stripPullback d V f (projectiveJoin d p) =
      (stripBox d V).indicator (fun q => f (projectiveJoin d q)) (projective p) := by
  simp only [stripPullback,projectivePullback,ContinuousLinearEquiv.symm_apply_apply,stripInput_join]

theorem eLpNorm_stripPullback {d : ℕ} {V : ℝ} (hV : 0 ≤ V)
    {f : Space (d+1) → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (stripPullback d V f) p volume ≤
      (ENNReal.ofReal (projectiveDistortion (1/2) (2+2*V)) ^ (d+1)) ^
        (1/p).toReal * eLpNorm f p volume := by
  let : (volume : Measure (Space d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := eLpNorm_projective_truncated (volume : Measure (Space d × ℝ))
    (by norm_num : (0:ℝ)<1/2) (by positivity : 0 ≤ 2+2*V)
    (measurableSet_stripBox d V) (fun q hq => ⟨hq.1,hq.2.2⟩)
    (hf.comp (projectiveJoin d).continuous.measurable) p
  have hi : eLpNorm (fun q : Space d × ℝ => f (projectiveJoin d q)) p volume =
      eLpNorm f p volume := by
    exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (measurePreserving_projectiveJoin d)
  have ho : eLpNorm (fun q => (stripBox d V).indicator
      (fun y => f (projectiveJoin d y)) (projective q)) p volume =
      eLpNorm (stripPullback d V f) p volume := by
    have he : (fun q => (stripBox d V).indicator
        (fun y => f (projectiveJoin d y)) (projective q)) =
        stripPullback d V f ∘ projectiveJoin d := by
      funext q
      exact (stripPullback_join V f q).symm
    rw [he]
    exact eLpNorm_comp_measurePreserving (measurable_stripPullback V hf).aestronglyMeasurable
      (measurePreserving_projectiveJoin d)
  simp only [Function.comp_def] at h
  rw [ho,hi] at h
  simpa only [Module.finrank_prod,Space,finrank_euclideanSpace,Fintype.card_fin,
    Module.finrank_self] using! h

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/StripMaximal.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym


def stripDilation (V : ℝ) : ℝ := 2*(2+4*(1+2*V+1))
def stripMassConstant (V : ℝ) : ℝ := projectiveDistortion (3:ℝ)⁻¹ ((1+2*V+1)/(1/2))

def stripMaximal {d : ℕ} (δ V : ℝ) (f : Space (d+1) → ℂ) (x : Space d) : ℝ≥0∞ :=
  ⨆ v : Space d, ⨆ (_ : ‖v‖ ≤ V),
    (∫⁻ p in neighborhood δ (linePiece x v 1 2), ‖f (projectiveJoin d p)‖ₑ) /
      ENNReal.ofReal (δ^d)

theorem normalized_strip_mass_le_truncated {d : ℕ} {V δ : ℝ} (hV : 0 ≤ V)
    (hδ : 0 < δ) (hδhalf : δ ≤ 1/2) {x v : Space d} (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ V)
    {f : Space (d+1) → ℂ} (hf : Measurable f) :
    let c := projectiveJoin d (v,0)+(3/4 : ℝ) • projectiveJoin d (x,1)
    (∫⁻ p in neighborhood δ (linePiece x v 1 2), ‖f (projectiveJoin d p)‖ₑ) ≤
      ENNReal.ofReal (stripMassConstant V)^(d+1) *
        volume (OAI.MeasureTheory.Kakeya.tube (stripDilation V*δ) (chartDirection d x) c) *
          OAI.MeasureTheory.Kakeya.kakeyaMaximal (stripDilation V*δ) (stripPullback d V f) (chartDirection d x) := by
  have hnorm : ‖projectiveJoin d (x,1)‖ ≤ 2 :=
    (projectiveJoin_norm_le d (x,1)).trans (by simp only [abs_one]; linarith)
  have h := normalized_strip_mass_le_kakeya (projectiveJoin d) x v (by norm_num : (0:ℝ)<2)
    (norm_projectiveJoin_le_two d) (by norm_num : (0:ℝ)≤1) hV hx hv hnorm hδ hδhalf
    (measurable_stripInput V hf)
  have hi : (∫⁻ p in neighborhood δ (linePiece x v 1 2),
      ‖stripInput d V f (projectiveJoin d p)‖ₑ) =
      ∫⁻ p in neighborhood δ (linePiece x v 1 2), ‖f (projectiveJoin d p)‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_neighborhood _ _).measurableSet] with p hp
    rw [stripInput_on_neighborhood V f hx hv hδhalf hp]
  simp only [map_projectiveJoin_symm_volume,hi] at h
  simpa only [stripDilation,stripMassConstant,stripPullback,chartDirection,direction,
    Module.finrank_prod,Space,finrank_euclideanSpace,Fintype.card_fin,Module.finrank_self,
    mul_assoc] using! h

theorem divide_scaled_mass_bound {m k : ℝ≥0∞} {A U D δ : ℝ} (d : ℕ)
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hD : 0 ≤ D) (hδ : 0 < δ)
    (hm : m ≤ ENNReal.ofReal A * ENNReal.ofReal (U*(D*δ)^d) * k) :
    m / ENNReal.ofReal (δ^d) ≤ ENNReal.ofReal (A*U*D^d)*k := by
  apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hδ _))) ENNReal.ofReal_ne_top).mpr
  apply hm.trans_eq
  simp only [mul_pow,ENNReal.ofReal_mul hU,ENNReal.ofReal_mul (pow_nonneg hD _),
    ENNReal.ofReal_mul hA,ENNReal.ofReal_mul (mul_nonneg hA hU)]
  simp only [mul_comm,mul_assoc]

theorem exists_stripMaximal_pointwise_bound (d : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → stripDilation V*δ ≤ 1 →
      ∀ f : Space (d+1) → ℂ, Measurable f → ∀ x : Space d, ‖x‖ ≤ 1 →
        stripMaximal δ V f x ≤ ENNReal.ofReal C *
          OAI.MeasureTheory.Kakeya.kakeyaMaximal (stripDilation V*δ) (stripPullback d V f) (chartDirection d x) := by
  obtain ⟨U,hU,hvol⟩ := OAI.MeasureTheory.Kakeya.exists_volume_tube_real_upper (n:=d+1) (by omega)
  have hD : 0 < stripDilation V := by dsimp [stripDilation]; positivity
  have hA : 0 < stripMassConstant V := by
    apply projectiveDistortion_pos (by norm_num)
    positivity
  refine ⟨(stripMassConstant V)^(d+1)*U*(stripDilation V)^d,by positivity,?_⟩
  intro δ hδ hδhalf hη f hf x hx
  apply iSup_le
  intro v
  apply iSup_le
  intro hv
  have hω : ‖chartDirection d x‖ = 1 := by
    apply norm_normalized
    intro hz
    have he := congrArg (fun y : Space (d+1) => y 0) hz
    simp at he
  let c := projectiveJoin d (v,0)+(3/4 : ℝ) • projectiveJoin d (x,1)
  have hmass := normalized_strip_mass_le_truncated hV hδ hδhalf hx hv hf
  have htvol : volume (OAI.MeasureTheory.Kakeya.tube (stripDilation V*δ) (chartDirection d x) c) ≤
      ENNReal.ofReal (U*(stripDilation V*δ)^d) := by
    rw [← ENNReal.ofReal_toReal (OAI.MeasureTheory.Kakeya.volume_tube_lt_top _ _ _).ne]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.add_sub_cancel] using! hvol (stripDilation V*δ) (chartDirection d x) c
      (mul_pos hD hδ) hη hω
  apply divide_scaled_mass_bound d (pow_pos hA _).le hU.le hD.le hδ
  rw [ENNReal.ofReal_pow hA.le]
  exact hmass.trans (mul_le_mul' (mul_le_mul' le_rfl htvol) le_rfl)

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/StripMeasurability.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set
open scoped ENNReal
namespace OAI.Geometry.Nikodym


theorem isOpen_strip_parameter {d : ℕ} (δ : ℝ) (v : Space d) (p : Space d × ℝ) :
    IsOpen {x : Space d | p ∈ neighborhood δ (linePiece x v 1 2)} := by
  have he : {x : Space d | p ∈ neighborhood δ (linePiece x v 1 2)} =
      ⋃ t ∈ Icc (1:ℝ) 2, {x : Space d | dist p (x+t • v,t) < δ} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,exists_prop,neighborhood,linePiece]
    constructor
    · rintro ⟨q,⟨t,ht,rfl⟩,hp⟩
      exact ⟨t,ht,hp⟩
    · rintro ⟨t,ht,hp⟩
      exact ⟨(x+t • v,t),⟨t,ht,rfl⟩,hp⟩
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt (by fun_prop) continuous_const

theorem lowerSemicontinuous_strip_average {d : ℕ} (δ : ℝ) (v : Space d)
    {f : Space (d+1) → ℂ} (hf : Measurable f) :
    LowerSemicontinuous (fun x : Space d =>
      (∫⁻ p in neighborhood δ (linePiece x v 1 2), ‖f (projectiveJoin d p)‖ₑ) /
        ENNReal.ofReal (δ^d)) := by
  let F : Space d → (Space d × ℝ) → ℝ≥0∞ := fun x =>
    (neighborhood δ (linePiece x v 1 2)).indicator
      (fun p => ‖f (projectiveJoin d p)‖ₑ * (ENNReal.ofReal (δ^d))⁻¹)
  have hm (x : Space d) : AEMeasurable (F x) volume :=
    (((hf.comp (projectiveJoin d).continuous.measurable).eNorm.mul_const _).indicator
      (isOpen_neighborhood _ _).measurableSet).aemeasurable
  have hl (p : Space d × ℝ) : LowerSemicontinuous (fun x => F x p) := by
    change LowerSemicontinuous ({x : Space d | p ∈ neighborhood δ (linePiece x v 1 2)}.indicator
      (fun _ => ‖f (projectiveJoin d p)‖ₑ * (ENNReal.ofReal (δ^d))⁻¹))
    exact (isOpen_strip_parameter δ v p).lowerSemicontinuous_indicator bot_le
  have hh := OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family F hm hl
  convert hh using 1
  funext x
  rw [lintegral_indicator (isOpen_neighborhood _ _).measurableSet]
  have hm0 : Measurable (fun p : Space d × ℝ => ‖f (projectiveJoin d p)‖ₑ) :=
    (hf.comp (projectiveJoin d).continuous.measurable).eNorm
  rw [lintegral_mul_const _ hm0]
  rfl

theorem measurable_stripMaximal {d : ℕ} (δ V : ℝ)
    {f : Space (d+1) → ℂ} (hf : Measurable f) : Measurable (stripMaximal δ V f) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun v => lowerSemicontinuous_iSup fun _ =>
    lowerSemicontinuous_strip_average δ v hf

end OAI.Geometry.Nikodym
end
