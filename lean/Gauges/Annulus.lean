-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Graph

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

def graphAnnulus {k d : ℕ} (M a R δ : ℝ) (G : Set (E k × E d))
    (x : E k × E d) : ℝ≥0∞ :=
  ⨆ A : E k →L[ℝ] E d, ⨆ _ : ‖A‖ ≤ M,
    ∫⁻ u in {u : E k | a ≤ ‖u‖ ∧ ‖u‖ ≤ R},
      (∫⁻ z in Metric.ball (0 : E d) δ,
        G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1 + u, x.2 + A u + z)) /
        volume (Metric.ball (0 : E d) δ)

private theorem graphAnnulus_measurable {k d : ℕ} {G : Set (E k × E d)}
    (hG : IsOpen G) (M a R δ : ℝ) : Measurable (graphAnnulus M a R δ G) := by
  let B := Metric.ball (0 : E d) δ
  let f (x : E k × E d) :=
    (∫⁻ z in B, G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, x.2 + z)) / volume B
  have hf : LowerSemicontinuous f := by
    let c := (volume B)⁻¹
    let F (x : E k × E d) (z : E d) :=
      G.indicator (fun _ => (1 : ℝ≥0∞) * c) (x.1, x.2 + z)
    have hm (x : E k × E d) : Measurable (F x) :=
      (measurable_const.indicator hG.measurableSet).comp (by fun_prop)
    have hl (z : E d) : LowerSemicontinuous (fun x => F x z) :=
      (hG.lowerSemicontinuous_indicator bot_le).comp (by fun_prop)
    convert OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
      (μ := volume.restrict B) F (fun x => (hm x).aemeasurable) hl using 1
    funext x
    have hmx : Measurable (fun z : E d =>
        G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, x.2 + z)) :=
      (measurable_const.indicator hG.measurableSet).comp (by fun_prop)
    change _ * c = ∫⁻ z in B, F x z
    rw [← lintegral_mul_const c hmx]
    exact lintegral_congr fun z => (Set.indicator_mul_const G (fun _ => 1) c _).symm
  apply LowerSemicontinuous.measurable
  unfold graphAnnulus
  refine lowerSemicontinuous_iSup fun A => lowerSemicontinuous_iSup fun _ => ?_
  exact OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
    (μ := volume.restrict {u : E k | a ≤ ‖u‖ ∧ ‖u‖ ≤ R})
    (fun x : E k × E d => fun u => f (x.1 + u, x.2 + A u))
    (fun x => (hf.comp (by fun_prop)).measurable.aemeasurable)
    (fun u => hf.comp (by fun_prop))

private theorem graphAnnulus_le_graphMax {k d : ℕ} (M a R δ : ℝ)
    (G : Set (E k × E d)) (x : E k × E d) :
    graphAnnulus M a R δ G x ≤ graphMax M (R+1) δ G x := by
  have hsub : {u : E k | a ≤ ‖u‖ ∧ ‖u‖ ≤ R} ⊆ Metric.ball (0 : E k) (R+1) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right]
    exact hu.2.trans_lt (lt_add_one R)
  unfold graphAnnulus graphMax
  exact iSup_mono fun A => iSup_mono fun _ => lintegral_mono_set hsub

theorem lemma_three {k d : ℕ} (hk : 0 < k) (hd : 0 < d) (hK : Lewko d)
    (M a R : ℝ) (hM : 0 < M) (ha : 0 < a) (haR : a < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
      ∀ G : Set (E k × E d), IsOpen G → volume G < ⊤ →
      Measurable (graphAnnulus M a R δ G) ∧ ∀ Q : Set (E k × E d),
      eLpNorm (graphAnnulus M a R δ G) (d+1 : ℕ) (volume.restrict Q) ≤
        ENNReal.ofReal (C * Real.log (2/δ) ^ ((d:ℝ) / (d+1))) *
          volume G ^ (1 / ((d:ℝ)+1)) := by
  obtain ⟨D, hD, hgraph⟩ := graph_estimate hk hd hK M (R+1) hM (by linarith)
  let C := D.toReal + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left ENNReal.toReal_nonneg
  have hCD : D ≤ ENNReal.ofReal C ^ (d+1) := by
    calc
      D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD.ne).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      _ ≤ _ := le_self_pow₀ (by simpa using ENNReal.ofReal_le_ofReal hC) (Nat.succ_ne_zero d)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro δ hδ hδ' G hG hfin
  have hm := graphAnnulus_measurable hG M a R δ
  refine ⟨hm, fun Q => ?_⟩
  have hlog : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hn : 0 < ((d+1 : ℕ) : ℝ) := by positivity
  apply (ENNReal.rpow_le_rpow_iff hn).mp
  rw [ENNReal.rpow_natCast, ENNReal.rpow_natCast,
    moment_norm (Nat.succ_pos d) hm.aestronglyMeasurable]
  calc
    _ ≤ ∫⁻ x, graphAnnulus M a R δ G x ^ (d+1) := setLIntegral_le_lintegral Q _
    _ ≤ ∫⁻ x, graphMax M (R+1) δ G x ^ (d+1) :=
      lintegral_mono fun x => pow_le_pow_left (graphAnnulus_le_graphMax M a R δ G x) _
    _ ≤ D * ENNReal.ofReal (Real.log (2/δ)) ^ d * volume G :=
      (hgraph δ hδ hδ' G hG hfin).2
    _ ≤ ENNReal.ofReal C ^ (d+1) * ENNReal.ofReal (Real.log (2/δ)) ^ d * volume G :=
      mul_le_mul' (mul_le_mul' hCD le_rfl) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (zero_le_one.trans hC),
        ← ENNReal.ofReal_rpow_of_nonneg hlog (by positivity), mul_pow, mul_pow,
        ← ENNReal.rpow_mul_natCast, ← ENNReal.rpow_mul_natCast, ← Nat.cast_succ,
        div_mul_cancel₀ _ hn.ne', div_mul_cancel₀ _ hn.ne', ENNReal.rpow_natCast,
        ENNReal.rpow_one]

end Gauges
