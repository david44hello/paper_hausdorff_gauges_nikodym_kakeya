-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The norm argument adapts StripLp and StripMoment from https://github.com/openai/math
-- Modified for the logarithmic estimate. See NOTICE for the Apache-2.0 sources.
public import Gauges.External.Strip
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges
open Metric OAI.Geometry.Nikodym

variable {d : ℕ}

/- The norm estimates below use the projective and direction change of variables
from the local smoothing library (see NOTICE at the repository root). Here the input is
the sharp logarithmic estimate, and we retain its power after taking moments. -/

theorem moment_norm {X F : Type*} [MeasurableSpace X] [TopologicalSpace F]
    [ESeminormedAddMonoid F] {μ : Measure X} {f : X → F} {n : ℕ} (hn : 0 < n)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f n μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (n : ℝ≥0))
    (by exact_mod_cast hn.ne') hf
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h

theorem log_growth (d : ℕ) {D δ : ℝ} (hD : 1 ≤ D) (hδ : 0 < δ)
    (hsmall : D * δ ≤ 1) :
    ENNReal.ofReal (Real.log (2 / (D * δ)) ^
      ((((d+1:ℕ):ℝ) - 1) / ((d+1:ℕ):ℝ))) ^ (d+1) ≤
        ENNReal.ofReal (Real.log (2 / δ)) ^ d := by
  have hD0 : 0 < D := by linarith
  have hL : 0 ≤ Real.log (2 / (D * δ)) :=
    Real.log_nonneg ((le_div_iff₀ (by positivity)).2 (by linarith))
  have hle : Real.log (2 / (D * δ)) ≤ Real.log (2 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ
      (le_mul_of_one_le_left hδ.le hD))
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hL _),
    ← Real.rpow_mul_natCast hL, div_mul_cancel₀ _ (by positivity : ((d+1:ℕ):ℝ) ≠ 0)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
  rw [ENNReal.ofReal_pow hL]
  exact pow_le_pow_left (ENNReal.ofReal_le_ofReal hle) _

theorem sharp_strip (hK : Lewko d) {V : ℝ} (hV : 0 < V) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → stripDilation V * δ ≤ 1 →
      ∀ f : E (d+1) → ℂ, Measurable f → MemLp f (d+1 : ℕ) volume →
        (∫⁻ y in closedBall 0 1, stripMaximal δ V f y ^ (d+1)) ≤
        C * ENNReal.ofReal (Real.log (2/δ)) ^ d * eLpNorm f (d+1 : ℕ) volume ^ (d+1) := by
  obtain ⟨A,hA,hpoint⟩ := exists_stripMaximal_pointwise_bound d hV.le
  obtain ⟨K,hKpos,hKbound⟩ := hK
  let p : ℝ≥0∞ := (d+1 : ℕ)
  let Q := directionChartFactor d 1 ^ (1/p).toReal
  let R := (ENNReal.ofReal (projectiveDistortion (1/2) (2+2*V)) ^ (d+1)) ^ (1/p).toReal
  let C := ENNReal.ofReal A * Q * ENNReal.ofReal K * R
  have hQ : Q < ⊤ := by dsimp [Q,directionChartFactor]; finiteness
  have hR : R < ⊤ := by dsimp [R]; finiteness
  have hC : C < ⊤ := by dsimp [C]; finiteness
  refine ⟨C^(d+1), by finiteness, ?_⟩
  intro δ hδ hδhalf hδD f hf hfp
  have hD : 1 ≤ stripDilation V := by unfold stripDilation; linarith
  have hD0 : 0 < stripDilation V := by linarith
  have hnorm := eLpNorm_stripPullback hV.le hf p
  have hmem : MemLp (stripPullback d V f) p volume :=
    (memLp_iff_eLpNorm_of_pos (show 0 < p by dsimp [p]; positivity)).mpr
      (hnorm.trans_lt (ENNReal.mul_lt_top hR hfp.eLpNorm_lt_top))
  have hk := (hKbound (stripDilation V * δ) (mul_pos hD0 hδ) hδD
    (stripPullback d V f) hmem).2
  have hdir := eLpNorm_chartDirection_le (by norm_num : (0:ℝ)<1)
    (OAI.MeasureTheory.Kakeya.measurable_kakeyaMaximal (stripDilation V*δ) _
      (measurable_stripPullback V hf).aestronglyMeasurable) p
  have hpw : eLpNorm (stripMaximal δ V f) p (volume.restrict (closedBall 0 1)) ≤
      ENNReal.ofReal A * eLpNorm
        (maximal (stripDilation V*δ) (stripPullback d V f) ∘ chartDirection d)
        p (volume.restrict (closedBall 0 1)) := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
      (measurable_stripMaximal δ V hf).aestronglyMeasurable
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with x hx
    simpa using hpoint δ hδ hδhalf hδD f hf x (by simpa using hx)
  let L := ENNReal.ofReal (Real.log (2 / (stripDilation V * δ)) ^
    ((((d+1:ℕ):ℝ) - 1) / ((d+1:ℕ):ℝ)))
  have bound : eLpNorm (stripMaximal δ V f) (d+1 : ℕ) (volume.restrict (closedBall 0 1)) ≤
      C * L * eLpNorm f p volume := by
    refine hpw.trans ((mul_le_mul' le_rfl hdir).trans ?_)
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hk)).trans ?_
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hnorm))).trans_eq ?_
    rw [ENNReal.ofReal_mul hKpos.le]
    dsimp only [C,Q,R,L,p]
    ac_rfl
  have hm := pow_le_pow_left bound (d+1)
  rw [mul_pow, mul_pow, moment_norm (by omega)
    (measurable_stripMaximal δ V hf).aestronglyMeasurable] at hm
  have hl : L ^ (d+1) ≤ ENNReal.ofReal (Real.log (2 / δ)) ^ d :=
    log_growth d hD hδ hδD
  simpa [p] using hm.trans (mul_le_mul' (mul_le_mul' le_rfl hl) le_rfl)

end Gauges
