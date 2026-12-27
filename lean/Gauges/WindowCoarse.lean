-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Slices

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private lemma window_le_one {d : ℕ} (V δ : ℝ) (B : Set (E d × ℝ)) (y : E d) :
    window V δ B y ≤ 1 := by
  unfold window
  refine iSup_le fun v => iSup_le fun _ => ?_
  refine le_trans (b := ∫⁻ _t in Icc (1 : ℝ) 2, (1 : ℝ≥0∞)) ?_ ?_
  · refine lintegral_mono fun t => ENNReal.div_le_of_le_mul ?_
    rw [one_mul, ← setLIntegral_one]
    exact lintegral_mono fun z => B.indicator_le_self (fun _ => (1 : ℝ≥0∞)) _
  · rw [setLIntegral_one, Real.volume_Icc]
    norm_num

private lemma window_le_local_volume {d : ℕ} {V η δ : ℝ}
    (hV : 0 < V) (hη : 0 < η) (hηδ : η ≤ δ) (hδ : δ < 1/2)
    {B : Set (E d × ℝ)} (hB : IsOpen B) {y : E d} (hy : ‖y‖ ≤ 1) :
    window V δ B y ≤
      volume (B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ (univ : Set ℝ))) /
        volume (Metric.ball (0 : E d) η) := by
  let S := B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ (univ : Set ℝ))
  have hS : MeasurableSet S :=
    hB.measurableSet.inter (measurableSet_closedBall.prod MeasurableSet.univ)
  let f := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hS
  have hvol : volume (Metric.ball (0 : E d) η) ≠ 0 :=
    (Metric.measure_ball_pos volume _ hη).ne'
  unfold window
  refine iSup_le fun v => iSup_le fun hv => ?_
  refine le_trans (b := ∫⁻ t in Icc (1 : ℝ) 2,
    (∫⁻ x, f (x,t)) / volume (Metric.ball (0 : E d) η)) ?_ ?_
  · refine setLIntegral_mono' measurableSet_Icc fun t ht =>
      ENNReal.div_le_div ?_ (measure_mono (Metric.ball_subset_ball hηδ))
    rw [← lintegral_add_left_eq_self (fun x => f (x,t)) (y + t • v)]
    refine le_trans ?_ (setLIntegral_le_lintegral (Metric.ball (0 : E d) δ) _)
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    have htv : ‖t • v‖ ≤ 2 * V := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact (mul_le_mul_of_nonneg_left hv ht0).trans (mul_le_mul_of_nonneg_right ht.2 hV.le)
    have hx : y + t • v + z ∈ Metric.closedBall (0 : E d) (2+2*V) := by
      rw [mem_closedBall_zero_iff]
      linarith [norm_add_le y (t • v), norm_add_le (y + t • v) z, mem_ball_zero_iff.mp hz]
    by_cases hb : (y + t • v + z,t) ∈ B
    · have hs : (y + t • v + z,t) ∈ S := ⟨hb, hx, mem_univ _⟩
      rw [indicator_of_mem hb, show f (y + t • v + z,t) = 1 from indicator_of_mem hs _]
    · rw [indicator_of_notMem hb]
      exact zero_le
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hvol),
      ← lintegral_prod_symm' f hf, ← Measure.volume_eq_prod]
    change (∫⁻ p, S.indicator (fun _ => (1 : ℝ≥0∞)) p) * _ ≤ volume S * _
    rw [lintegral_indicator_const hS, one_mul]

theorem window_large {d : ℕ} (hd : 0 < d) (V : ℝ) (hV : 0 < V)
    (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ, η ≤ δ → δ < 1/2 →
      ∀ B : Set (E d × ℝ), IsOpen B →
      (∫⁻ y in Metric.closedBall 0 1, window V δ B y ^ (d+1)) ≤
        C * ENNReal.ofReal (Real.log (2 / δ)) ^ d *
          volume (B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ (univ : Set ℝ))) := by
  let A := volume (Metric.closedBall (0 : E d) 1) * (volume (Metric.ball (0 : E d) η))⁻¹
  let L := ENNReal.ofReal (Real.log 2) ^ d
  have hA : A < ⊤ := ENNReal.mul_lt_top measure_closedBall_lt_top
    (ENNReal.inv_lt_top.mpr (Metric.measure_ball_pos volume _ hη))
  have hL : L ≠ 0 := pow_ne_zero d (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hL' : L ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  refine ⟨A / L, ENNReal.div_lt_top hA.ne hL, ?_⟩
  intro δ hηδ hδ B hB
  have hlog : L ≤ ENNReal.ofReal (Real.log (2 / δ)) ^ d := by
    refine pow_le_pow_left (ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) ?_)) d
    exact (le_div_iff₀ (hη.trans_le hηδ)).mpr (by linarith)
  let S := B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ (univ : Set ℝ))
  calc
    _ ≤ ∫⁻ _y in Metric.closedBall (0 : E d) 1,
        volume S / volume (Metric.ball (0 : E d) η) := by
      refine setLIntegral_mono' measurableSet_closedBall fun y hy => ?_
      exact (pow_le_of_le_one zero_le (window_le_one V δ B y)
        (Nat.ne_of_gt (Nat.lt_succ_of_lt hd))).trans
          (window_le_local_volume hV hη hηδ hδ hB (mem_closedBall_zero_iff.mp hy))
    _ = A * volume S := by
      rw [setLIntegral_const, div_eq_mul_inv]
      unfold A
      ac_rfl
    _ = A / L * L * volume S := by rw [ENNReal.div_mul_cancel hL hL']
    _ ≤ _ := mul_le_mul_left (mul_le_mul_right hlog _) _

end Gauges
