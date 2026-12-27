-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Slices
public import Gauges.External.Strip

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

open OAI.Geometry.Nikodym

-- Translate each horizontal slice, then integrate the majorant over the full product.
private theorem window_mass_le_lintegral {d : ℕ} {δ : ℝ} {y v : E d}
    {f g : E d × ℝ → ℝ≥0∞} (hg : Measurable g)
    (hle : ∀ t ∈ Icc (1:ℝ) 2, ∀ z ∈ Metric.ball (0 : E d) δ,
      f (y + t • v + z,t) ≤ g (y + t • v + z,t)) :
    (∫⁻ t in Icc (1:ℝ) 2, ∫⁻ z in Metric.ball (0 : E d) δ, f (y + t • v + z,t)) ≤
      ∫⁻ p, g p := by
  rw [Measure.volume_eq_prod, lintegral_prod_symm' _ hg]
  refine le_trans ?_ (setLIntegral_le_lintegral (Icc (1:ℝ) 2) _)
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  calc
    _ ≤ ∫⁻ z in Metric.ball (0 : E d) δ, g (y + t • v + z,t) :=
      setLIntegral_mono' measurableSet_ball (hle t ht)
    _ ≤ ∫⁻ z, g (y + t • v + z,t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, g (x,t) := lintegral_add_left_eq_self (fun x => g (x,t)) (y + t • v)

theorem window_le_strip {d : ℕ} {V δ : ℝ}
    (hV : 0 < V) (hδ : 0 < δ) (hδ' : δ < 1/2)
    {B : Set (E d × ℝ)} (hB : IsOpen B) {y : E d} (hy : ‖y‖ ≤ 1) :
    window V δ B y ≤
      (volume (Metric.ball (0 : E d) 1))⁻¹ *
        OAI.Geometry.Nikodym.stripMaximal δ V
          (((OAI.Geometry.Nikodym.projectiveJoin d).symm ⁻¹'
            (B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ Icc (1:ℝ) 2))).indicator
            (fun _ => (1:ℂ))) y := by
  let S := B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ Icc (1:ℝ) 2)
  let f : E (d+1) → ℂ := ((projectiveJoin d).symm ⁻¹' S).indicator (fun _ => 1)
  have hS : MeasurableSet S :=
    hB.measurableSet.inter (measurableSet_closedBall.prod measurableSet_Icc)
  have hf : Measurable f :=
    measurable_const.indicator (hS.preimage (projectiveJoin d).symm.continuous.measurable)
  refine iSup_le fun v => iSup_le fun hv => ?_
  let N := neighborhood δ (linePiece y v 1 2)
  have hN : MeasurableSet N := (isOpen_neighborhood _ _).measurableSet
  have hmass :
      (∫⁻ t in Icc (1:ℝ) 2, ∫⁻ z in Metric.ball (0 : E d) δ,
        B.indicator (fun _ => (1:ℝ≥0∞)) (y + t • v + z,t)) ≤
        ∫⁻ p in N, ‖f (projectiveJoin d p)‖ₑ := by
    rw [← lintegral_indicator hN]
    refine window_mass_le_lintegral
      ((hf.comp (projectiveJoin d).continuous.measurable).eNorm.indicator hN) ?_
    intro t ht z hz
    let p := (y + t • v + z,t)
    have hz' : ‖z‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hp : p ∈ N := by
      refine ⟨(y + t • v,t), ⟨t, ht, rfl⟩, ?_⟩
      dsimp only [p]
      rw [dist_prod_same_right, dist_eq_norm, add_sub_cancel_left]
      exact hz'
    rw [indicator_of_mem hp]
    by_cases hb : p ∈ B
    · have hball : p.1 ∈ Metric.closedBall 0 (2+2*V) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have ht0 : 0 ≤ t := zero_le_one.trans ht.1
        have htv : ‖t • v‖ ≤ V * 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, mul_comm]
          exact mul_le_mul hv ht.2 ht0 hV.le
        dsimp only [p]
        linarith [norm_add_le y (t • v), norm_add_le (y + t • v) z]
      have hjoin : projectiveJoin d p ∈ (projectiveJoin d).symm ⁻¹' S := by
        rw [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨hb, hball, ht⟩
      rw [indicator_of_mem hb, show f (projectiveJoin d p) = 1 from indicator_of_mem hjoin _]
      simp
    · rw [indicator_of_notMem hb]
      exact bot_le
  have hvol : volume (Metric.ball (0 : E d) δ) =
      ENNReal.ofReal (δ^d) * volume (Metric.ball (0 : E d) 1) := by
    simpa only [E, finrank_euclideanSpace, Fintype.card_fin] using
      Measure.addHaar_ball_of_pos volume (0 : E d) hδ
  have hpos := Metric.measure_ball_pos volume (0 : E d) hδ
  simp_rw [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hpos.ne')]
  refine (mul_le_mul' hmass le_rfl).trans ?_
  rw [hvol, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hδ d)).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, mul_comm]
  apply mul_le_mul' le_rfl
  unfold stripMaximal
  exact le_iSup₂_of_le v hv le_rfl

end Gauges
