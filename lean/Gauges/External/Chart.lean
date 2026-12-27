-- Adapted from https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI
-- Apache-2.0. Includes Geometry/Nikodym/DirectionChartIntegral.lean and the modules identified below.
-- Modified imports, declaration selection and proofs for Lean 4.37.1. See NOTICE.
module
public import Gauges.External.Tubes
public import Gauges.External.Projective

@[expose] public section

-- Adapted from lean/OAI/Geometry/Nikodym/RadialDirectionIntegral.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Geometry.Nikodym


def direction {n : ℕ} (x : Space n) : Space n := ‖x‖⁻¹ • x

theorem measurable_direction {n : ℕ} : Measurable (direction : Space n → Space n) := by
  unfold direction
  fun_prop

theorem direction_pos_smul {n : ℕ} (x : Space n) {t : ℝ} (ht : 0 < t) :
    direction (t • x) = direction x := by
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ ht.ne',mul_one]

theorem direction_pos_smul_unit {n : ℕ} {ω : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) : direction (t • ω) = ω := by
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,hω,mul_one,smul_smul,
    inv_mul_cancel₀ ht.ne',one_smul]

theorem radial_direction_inner_le {n : ℕ} (H : Space n → ℝ≥0∞)
    {R : ℝ} (hR : 0 < R) {ω : Space n} (hω : ‖ω‖ = 1) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(n-1)) *
      (closedBall 0 R).indicator (H ∘ direction) (t • ω)) ≤
        ENNReal.ofReal (R*R^(n-1)) * H ω := by
  let B := ENNReal.ofReal (R^(n-1))*H ω
  have hpt : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      ENNReal.ofReal (t^(n-1)) * (closedBall 0 R).indicator (H ∘ direction) (t • ω) ≤
        (Ioc (0:ℝ) R).indicator (fun _ => B) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnorm : ‖t • ω‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0,hω,mul_one]
    by_cases htR : t ≤ R
    · have hmem : t • ω ∈ closedBall 0 R := by simpa only [mem_closedBall_zero_iff,hnorm] using htR
      rw [indicator_of_mem hmem,indicator_of_mem (show t ∈ Ioc (0:ℝ) R from ⟨ht0,htR⟩),
        Function.comp_apply,direction_pos_smul_unit hω ht0]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0.le htR _)) le_rfl
    · have hnot : t • ω ∉ closedBall 0 R := by simpa only [mem_closedBall_zero_iff,hnorm] using htR
      simp only [indicator_of_notMem hnot,mul_zero]
      exact bot_le
  calc
    _ ≤ ∫⁻ t in Ioi (0:ℝ), (Ioc (0:ℝ) R).indicator (fun _ => B) t := lintegral_mono_ae hpt
    _ ≤ ∫⁻ t, (Ioc (0:ℝ) R).indicator (fun _ => B) t :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (R*R^(n-1))*H ω := by
      rw [lintegral_indicator measurableSet_Ioc]
      simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,B]
      rw [ENNReal.ofReal_mul hR.le]
      ac_rfl

/-- A radial lift over a bounded ball has its angular integral controlled
by the genuine sphere measure used in the Kakeya estimate. -/
theorem lintegral_radial_direction_ball {n : ℕ} (hn : 1 ≤ n)
    {R : ℝ} (hR : 0 < R) {H : Space n → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x in closedBall 0 R, H (direction x)) ≤
      ENNReal.ofReal (R*R^(n-1)) * ∫⁻ ω, H ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  rw [← lintegral_indicator (isClosed_closedBall.measurableSet)]
  have hmeas : Measurable ((closedBall (0:Space n) R).indicator (fun x => H (direction x))) :=
    (hH.comp measurable_direction).indicator isClosed_closedBall.measurableSet
  rw [OAI.Analysis.Fourier.Restriction.lintegral_polar_sphereMeasure hn hmeas]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (R*R^(n-1))*H ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono_ae
      filter_upwards [OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
      simpa only [Function.comp_apply] using! radial_direction_inner_le H hR hω
    _ = _ := lintegral_const_mul _ hH

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/DirectionChartIntegral.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Metric Module
open scoped ENNReal
namespace OAI.Geometry.Nikodym


def chartDirection (d : ℕ) (x : Space d) : Space (d+1) :=
  direction (projectiveJoin d (x,1))

theorem measurable_chartDirection (d : ℕ) : Measurable (chartDirection d) :=
  measurable_direction.comp ((projectiveJoin d).continuous.measurable.comp
    (measurable_id.prodMk measurable_const))

theorem cone_join_direction (d : ℕ) {p : Space d × ℝ} (hp : 0 < p.2) :
    direction (projectiveJoin d (cone p)) = chartDirection d p.1 := by
  have he : cone p = p.2 • (p.1,(1:ℝ)) := by ext <;> simp [cone]
  rw [he,map_smul,direction_pos_smul _ hp]
  rfl

theorem norm_cone_join_le (d : ℕ) {R : ℝ} (_ : 0 ≤ R)
    {p : Space d × ℝ} (hp : p ∈ closedBall 0 R ×ˢ Icc (1:ℝ) 2) :
    ‖projectiveJoin d (cone p)‖ ≤ 2*(R+1) := by
  have hx : ‖p.1‖ ≤ R := mem_closedBall_zero_iff.mp hp.1
  have ht0 : 0 ≤ p.2 := (by norm_num : (0:ℝ) ≤ 1).trans hp.2.1
  calc
    _ ≤ ‖(cone p).1‖+|(cone p).2| := projectiveJoin_norm_le d _
    _ = p.2*‖p.1‖+p.2 := by simp only [cone,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
    _ ≤ 2*R+2 := add_le_add (mul_le_mul hp.2.2 hx (norm_nonneg _) (by norm_num)) hp.2.2
    _ = _ := by ring

/-- The bounded affine chart of directions is quantitatively absolutely
continuous with respect to the actual sphere measure. This is proved by
coning, Haar measure distortion and polar integration. -/
theorem lintegral_chartDirection_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {H : Space (d+1) → ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ x in closedBall 0 R, H (chartDirection d x)) ≤
      (ENNReal.ofReal (projectiveDistortion 1 (2*R)+1) ^ (d+1)) *
        ENNReal.ofReal ((2*(R+1))*(2*(R+1))^d) *
          ∫⁻ ω, H ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure (d+1) := by
  let : (volume : Measure (Space d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let s : Set (Space d × ℝ) := closedBall 0 R ×ˢ Icc 1 2
  let B : ℝ := 2*(R+1)
  let F : Space (d+1) → ℝ≥0∞ := (closedBall 0 B).indicator (H ∘ direction)
  let G : Space d × ℝ → ℝ≥0∞ := F ∘ projectiveJoin d
  have hs : MeasurableSet s := isClosed_closedBall.measurableSet.prod measurableSet_Icc
  have hF : Measurable F := (hH.comp measurable_direction).indicator isClosed_closedBall.measurableSet
  have hG : Measurable G := hF.comp (projectiveJoin d).continuous.measurable
  have hmap : MapsTo (cone : Space d × ℝ → Space d × ℝ) s
      {q | 1 ≤ |q.2| ∧ ‖q.1‖ ≤ 2*R} := by
    intro p hp
    have hx : ‖p.1‖ ≤ R := mem_closedBall_zero_iff.mp hp.1
    have ht0 : 0 ≤ p.2 := (by norm_num : (0:ℝ) ≤ 1).trans hp.2.1
    change 1 ≤ |p.2| ∧ ‖p.2 • p.1‖ ≤ 2*R
    rw [abs_of_nonneg ht0,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0]
    exact ⟨hp.2.1,mul_le_mul hp.2.2 hx (norm_nonneg _) (by norm_num)⟩
  have hinv : ∀ p ∈ s, coneInverse (cone p) = p := by
    intro p hp
    exact coneInverse_cone (ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le hp.2.1))
  have htransport := lintegral_comp_restrict_le_of_lipschitz_inverse
    (volume : Measure (Space d × ℝ)) measurable_cone
    (lipschitzOn_coneInverse (by norm_num : (0:ℝ)<1) (by positivity : 0 ≤ 2*R))
    hmap hinv hG
  have hleft : (∫⁻ p in s, G (cone p)) = ∫⁻ x in closedBall 0 R, H (chartDirection d x) := by
    calc
      _ = ∫⁻ p in s, H (chartDirection d p.1) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem hs] with p hp
        have hp0 : 0 < p.2 := (by norm_num : (0:ℝ)<1).trans_le hp.2.1
        have hb : projectiveJoin d (cone p) ∈ closedBall 0 B :=
          mem_closedBall_zero_iff.mpr (norm_cone_join_le d hR.le hp)
        simp only [G,F,Function.comp_apply,indicator_of_mem hb,cone_join_direction d hp0]
      _ = _ := by
        rw [Measure.volume_eq_prod,setLIntegral_prod]
        · simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
          norm_num
        · exact ((hH.comp (measurable_chartDirection d)).comp measurable_fst).aemeasurable
  have hright : (∫⁻ p, G p) = ∫⁻ y in closedBall 0 B, H (direction y) := by
    rw [← lintegral_indicator isClosed_closedBall.measurableSet]
    have hm := (measurePreserving_projectiveJoin d).map_eq
    calc
      _ = ∫⁻ y, F y ∂Measure.map (projectiveJoin d) volume :=
        (lintegral_map hF (projectiveJoin d).continuous.measurable).symm
      _ = _ := by rw [hm]; rfl
  rw [hleft,hright] at htransport
  have hpole := lintegral_radial_direction_ball (n:=d+1) (by omega)
    (R:=B) (by dsimp [B]; positivity) hH
  have hk : 0 ≤ projectiveDistortion 1 (2*R)+1 := by
    have hh := projectiveDistortion_pos (by norm_num : (0:ℝ)<1) (by positivity : 0 ≤ 2*R)
    linarith
  have htransport' : (∫⁻ x in closedBall 0 R, H (chartDirection d x)) ≤
      ENNReal.ofReal (projectiveDistortion 1 (2*R)+1)^finrank ℝ (Space d × ℝ) *
        ∫⁻ y in closedBall 0 B, H (direction y) := by
    simpa only [ENNReal.ofReal_eq_coe_nnreal hk] using! htransport
  have hd : finrank ℝ (Space d × ℝ) = d+1 := by
    simp [Space,Module.finrank_prod]
  rw [hd] at htransport'
  exact htransport'.trans (by
    rw [mul_assoc]
    apply mul_le_mul' le_rfl
    simpa only [B,Nat.add_sub_cancel] using hpole)

end OAI.Geometry.Nikodym
end

-- Adapted from lean/OAI/Geometry/Nikodym/DirectionChartLp.lean
open OAI.Analysis.Fourier.Wave

noncomputable section
open _root_.MeasureTheory Set Metric
open scoped ENNReal
namespace OAI.Geometry.Nikodym


def directionChartFactor (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (projectiveDistortion 1 (2*R)+1)^(d+1) *
    ENNReal.ofReal ((2*(R+1))*(2*(R+1))^d)

theorem map_chartDirection_le {d : ℕ} {R : ℝ} (hR : 0 < R) :
    Measure.map (chartDirection d) (volume.restrict (closedBall 0 R)) ≤
      directionChartFactor d R • OAI.Analysis.Fourier.Restriction.sphereMeasure (d+1) := by
  apply Measure.le_iff.mpr
  intro A hA
  have h := lintegral_chartDirection_le hR (measurable_const.indicator hA :
    Measurable (A.indicator (fun _ : Space (d+1) => (1:ℝ≥0∞))))
  rw [← lintegral_map (measurable_const.indicator hA) (measurable_chartDirection d)] at h
  simp only [lintegral_indicator hA,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  simpa only [directionChartFactor,smul_apply,smul_eq_mul,mul_assoc] using h

theorem eLpNorm_chartDirection_le {d : ℕ} {R : ℝ} (hR : 0 < R)
    {H : Space (d+1) → ℝ≥0∞} (hH : Measurable H) (p : ℝ≥0∞) :
    eLpNorm (H ∘ chartDirection d) p (volume.restrict (closedBall 0 R)) ≤
      (directionChartFactor d R)^(1/p).toReal * eLpNorm H p (OAI.Analysis.Fourier.Restriction.sphereMeasure (d+1)) := by
  rw [← eLpNorm_map_measure hH.aestronglyMeasurable (measurable_chartDirection d).aemeasurable]
  exact eLpNorm_le_of_measure_le_smul (map_chartDirection_le hR)

end OAI.Geometry.Nikodym
end
