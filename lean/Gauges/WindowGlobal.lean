-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Slices

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

open Metric

-- Move the normalizing factor inside the indicator to apply Fatou on the product.
private theorem window_average_lsc {d : ℕ} (δ : ℝ) (v : E d)
    {B : Set (E d × ℝ)} (hB : IsOpen B) :
    LowerSemicontinuous (fun y : E d => ∫⁻ t in Icc (1:ℝ) 2,
      (∫⁻ z in ball (0 : E d) δ,
        B.indicator (fun _ => (1:ℝ≥0∞)) (y + t • v + z, t)) /
          volume (ball (0 : E d) δ)) := by
  let D := ball (0 : E d) δ
  let F : E d → ℝ × E d → ℝ≥0∞ := fun y p =>
    B.indicator (fun _ => (volume D)⁻¹) (y + p.1 • v + p.2, p.1)
  have hI : Measurable (B.indicator (fun _ => (volume D)⁻¹)) :=
    measurable_const.indicator hB.measurableSet
  have hm (y : E d) : Measurable (F y) :=
    hI.comp (show Continuous (fun p : ℝ × E d =>
      (y + p.1 • v + p.2, p.1)) by fun_prop).measurable
  have hl (p : ℝ × E d) : LowerSemicontinuous (fun y => F y p) := by
    have ho : IsOpen {y : E d | (y + p.1 • v + p.2, p.1) ∈ B} :=
      hB.preimage (show Continuous (fun y : E d =>
        (y + p.1 • v + p.2, p.1)) by fun_prop)
    change LowerSemicontinuous
      ({y : E d | (y + p.1 • v + p.2, p.1) ∈ B}.indicator
        (fun _ => (volume D)⁻¹))
    exact ho.lowerSemicontinuous_indicator bot_le
  have h := OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
    (μ := (volume.restrict (Icc (1:ℝ) 2)).prod (volume.restrict D))
    F (fun y => (hm y).aemeasurable) hl
  convert h using 1
  funext y
  rw [lintegral_prod _ (hm y).aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun t => ?_)
  have hi : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hB.measurableSet
  have hz : Measurable (fun z : E d =>
      B.indicator (fun _ => (1:ℝ≥0∞)) (y + t • v + z, t)) :=
    hi.comp (show Continuous (fun z : E d =>
      (y + t • v + z, t)) by fun_prop).measurable
  change (∫⁻ z in D, B.indicator (fun _ => (1:ℝ≥0∞))
      (y + t • v + z, t)) * (volume D)⁻¹ =
    ∫⁻ z in D, B.indicator (fun _ => (volume D)⁻¹) (y + t • v + z, t)
  rw [← lintegral_mul_const _ hz]
  refine lintegral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hp : (y + t • v + z, t) ∈ B <;> simp [hp]

private theorem window_measurable {d : ℕ} (V δ : ℝ)
    {B : Set (E d × ℝ)} (hB : IsOpen B) :
    Measurable (window V δ B) := by
  apply LowerSemicontinuous.measurable
  exact lowerSemicontinuous_iSup fun v => lowerSemicontinuous_iSup fun _ =>
    window_average_lsc δ v hB

private def shiftWindowSet {d : ℕ} (B : Set (E d × ℝ)) (u : E d) :
    Set (E d × ℝ) :=
  (fun p : E d × ℝ => (u + p.1, p.2)) ⁻¹' B

private theorem window_shift {d : ℕ} (V δ : ℝ) (B : Set (E d × ℝ))
    (u y : E d) :
    window V δ (shiftWindowSet B u) y = window V δ B (y + u) := by
  have he (x : E d) (t : ℝ) :
      (shiftWindowSet B u).indicator (fun _ => (1:ℝ≥0∞)) (x,t) =
        B.indicator (fun _ => (1:ℝ≥0∞)) (u+x,t) := rfl
  rw [add_comm y u]
  simp only [window, he, add_assoc]

private theorem window_lintegral_add {d : ℕ} {f : E d → ℝ≥0∞}
    (hf : Measurable f) (y : E d) :
    (∫⁻ u : E d, f (y + u)) = ∫⁻ u, f u := by
  have ha : Measurable (fun u : E d => y + u) := by fun_prop
  have he : Measure.map (fun u : E d => y + u) volume = volume := by
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply ha hs]
    exact measure_preimage_add volume y s
  rw [← lintegral_map hf ha, he]

private theorem window_average_add {d : ℕ} (S : Set (E d))
    {f : E d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u : E d, ∫⁻ y in S, f (y + u)) =
      (∫⁻ y, f y) * volume S := by
  let F : E d → E d → ℝ≥0∞ := fun u y => f (y + u)
  have hF : Measurable (Function.uncurry F) :=
    hf.comp (show Continuous (fun p : E d × E d =>
      p.2 + p.1) by fun_prop).measurable
  calc
    (∫⁻ u, ∫⁻ y in S, F u y) = ∫⁻ y in S, ∫⁻ u, F u y :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ _y in S, (∫⁻ u, f u) :=
      lintegral_congr_ae (Eventually.of_forall fun y => window_lintegral_add hf y)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

private theorem window_average_volume {d : ℕ} (B : Set (E d × ℝ))
    (R : ℝ) (a : ℝ≥0∞) :
    (∫⁻ u : E d, a * volume (shiftWindowSet B u ∩
      (closedBall (0 : E d) R ×ˢ (univ : Set ℝ)))) =
      a * volume (closedBall (0 : E d) R) * volume B := by
  let : (volume : Measure (E d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let S := closedBall (0 : E d) R
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hI : Measurable (S.indicator (fun _ => a)) :=
    measurable_const.indicator hS
  let F : E d → E d × ℝ → ℝ≥0∞ := fun u p =>
    S.indicator (fun _ => a) (-p.1 + u)
  have hF : Measurable (Function.uncurry F) :=
    hI.comp (show Continuous (fun q : E d × (E d × ℝ) =>
      -q.2.1 + q.1) by fun_prop).measurable
  -- After translation, the cutoff tests whether u lies within R of p.1.
  have hfirst (u : E d) :
      a * volume (shiftWindowSet B u ∩ (S ×ˢ (univ : Set ℝ))) =
        ∫⁻ p in B, F u p := by
    let T : Set (E d × ℝ) := {p | -p.1 + u ∈ S}
    have hT : MeasurableSet T :=
      hS.preimage (show Continuous (fun p : E d × ℝ =>
        -p.1 + u) by fun_prop).measurable
    have hpre : shiftWindowSet B u ∩ (S ×ˢ (univ : Set ℝ)) =
        (fun p : E d × ℝ => (u, (0:ℝ)) + p) ⁻¹' (T ∩ B) := by
      apply Set.ext
      intro p
      change ((u + p.1, p.2) ∈ B ∧ p.1 ∈ S ∧ p.2 ∈ (univ : Set ℝ)) ↔
        (-(u + p.1) + u ∈ S ∧ (u + p.1, (0:ℝ) + p.2) ∈ B)
      rw [show -(u + p.1) + u = -p.1 by abel, zero_add]
      simp only [S, mem_closedBall_zero_iff, norm_neg, mem_univ, and_true]
      exact and_comm
    rw [hpre, measure_preimage_add]
    change a * volume (T ∩ B) = ∫⁻ p in B, T.indicator (fun _ => a) p
    rw [lintegral_indicator hT, lintegral_const, Measure.restrict_apply_univ,
      Measure.restrict_apply hT]
  have hsecond (p : E d × ℝ) : (∫⁻ u, F u p) = a * volume S := by
    calc
      _ = ∫⁻ x, S.indicator (fun _ => a) x :=
        window_lintegral_add hI (-p.1)
      _ = _ := by
        rw [lintegral_indicator hS, lintegral_const, Measure.restrict_apply_univ]
  calc
    _ = ∫⁻ u, ∫⁻ p in B, F u p :=
      lintegral_congr_ae (Eventually.of_forall hfirst)
    _ = ∫⁻ p in B, ∫⁻ u, F u p :=
      lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ _p in B, a * volume S :=
      lintegral_congr_ae (Eventually.of_forall hsecond)
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

theorem window_of_local {d : ℕ} (hd : 0 < d)
    (hl : LocalWindow d) : WindowBound d := by
  let : NeZero d := ⟨hd.ne'⟩
  intro V hV
  obtain ⟨C, hC, hlocal⟩ := hl V hV
  let U := closedBall (0 : E d) 1
  let R := 2 + 2 * V
  let S := closedBall (0 : E d) R
  have hU0 : volume U ≠ 0 := ne_of_gt <|
    (Metric.measure_ball_pos volume (0 : E d) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)
  have hUf : volume U < ⊤ :=
    (isCompact_closedBall (0 : E d) 1).measure_lt_top
  have hSf : volume S < ⊤ :=
    (isCompact_closedBall (0 : E d) R).measure_lt_top
  refine ⟨C * volume S * (volume U)⁻¹, ?_, ?_⟩
  · apply ENNReal.mul_lt_top (ENNReal.mul_lt_top hC hSf)
    simp [lt_top_iff_ne_top, hU0]
  intro δ hδ hδ' B hB
  let L := ENNReal.ofReal (Real.log (2 / δ)) ^ d
  let f : E d → ℝ≥0∞ := fun y => window V δ B y ^ (d+1)
  have hf : Measurable f := (window_measurable V δ hB).pow_const (d+1)
  have hbound (u : E d) :
      (∫⁻ y in U, f (y + u)) ≤
        C * L * volume (shiftWindowSet B u ∩ (S ×ˢ (univ : Set ℝ))) := by
    have ho : IsOpen (shiftWindowSet B u) :=
      hB.preimage (show Continuous (fun p : E d × ℝ =>
        (u + p.1, p.2)) by fun_prop)
    have ht := hlocal δ hδ hδ' _ ho
    simp_rw [window_shift] at ht
    exact ht
  change (∫⁻ y, f y) ≤ C * volume S * (volume U)⁻¹ * L * volume B
  apply (ENNReal.mul_le_mul_iff_left hU0 hUf.ne).mp
  calc
    (∫⁻ y, f y) * volume U = ∫⁻ u : E d, ∫⁻ y in U, f (y + u) :=
      (window_average_add U hf).symm
    _ ≤ ∫⁻ u : E d, C * L *
        volume (shiftWindowSet B u ∩ (S ×ˢ (univ : Set ℝ))) :=
      lintegral_mono hbound
    _ = C * L * volume S * volume B :=
      window_average_volume B R (C * L)
    _ = C * L * volume S * volume B * (volume U * (volume U)⁻¹) := by
      rw [ENNReal.mul_inv_cancel hU0 hUf.ne, mul_one]
    _ = C * volume S * (volume U)⁻¹ * L * volume B * volume U := by
      ac_rfl

end Gauges
