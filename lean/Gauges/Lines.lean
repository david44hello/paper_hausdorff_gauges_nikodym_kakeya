-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Graph

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private lemma isClosed_inside {n : ℕ} (G : Set (E n)) (δ : ℝ) :
    IsClosed (inside G δ) := by
  have h : inside G δ = ⋂ z ∈ Gᶜ, (Metric.ball z δ)ᶜ := by
    ext y
    simp only [inside, mem_ofPred_eq, mem_iInter, mem_compl_iff, Metric.mem_ball]
    constructor
    · intro hy z hz hdist
      exact hz (hy (Metric.mem_ball.mpr (by rw [dist_comm]; exact hdist)))
    · intro hy z hz
      by_contra hzg
      exact hy z hzg (by rw [dist_comm]; exact Metric.mem_ball.mp hz)
  rw [h]
  exact isClosed_biInter fun z _ => Metric.isOpen_ball.isClosed_compl

theorem lines_scale {d : ℕ} (_hd : 0 < d) (hK : Lewko d) :
    SingleScale d (lines d) := by
  obtain ⟨CK, hCK_pos, hCK⟩ := hK
  let c₀ : ℝ := OAI.MeasureTheory.Kakeya.lineOccupancyConstant (d + 1)
  have hc₀_pos : 0 < c₀ := OAI.MeasureTheory.Kakeya.lineOccupancyConstant_pos (d + 1)
  let c_inv : ℝ := c₀⁻¹
  have hc_inv_pos : 0 < c_inv := inv_pos.mpr hc₀_pos
  refine ⟨(ENNReal.ofReal c_inv * ENNReal.ofReal CK) ^ (d+1), by finiteness, ?_⟩
  intro δ hδ0 hδ1 G hGopen hGfin
  have hδ_le_one : δ ≤ 1 := by linarith
  let f : E (d + 1) → ℂ := G.indicator (fun _ => (1 : ℂ))
  have hf_meas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_const.indicator hGopen.measurableSet
  have hM_meas : Measurable (maximal δ f) :=
    OAI.MeasureTheory.Kakeya.measurable_kakeyaMaximal δ f hf_meas
  let F : E (d + 1) → ℝ≥0∞ := fun ω => ENNReal.ofReal c_inv * maximal δ f ω
  refine ⟨F, hM_meas.const_mul _, ?_, ?_⟩
  · intro ω x hω
    have hcont : Continuous (fun t : ℝ => x + t • ω) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hE_meas :
        MeasurableSet {t : ℝ | t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ x + t • ω ∈ inside G δ} :=
      measurableSet_Icc.inter ((isClosed_inside G δ).preimage hcont).measurableSet
    have h_occ :
        ENNReal.ofReal c₀ * (lines d).hit (inside G δ) ω x ≤ maximal δ f ω :=
      OAI.MeasureTheory.Kakeya.kakeya_indicator_ge_line_measure
        (Nat.succ_le_succ (Nat.zero_le d)) hδ0 hδ_le_one hω
        hE_meas (fun _ ht => ht.1) hGopen.measurableSet (fun _ ht => ht.2)
    have h1 : ENNReal.ofReal c_inv * ENNReal.ofReal c₀ = 1 := by
      dsimp only [c_inv]
      rw [← ENNReal.ofReal_mul hc_inv_pos.le, inv_mul_cancel₀ hc₀_pos.ne', ENNReal.ofReal_one]
    calc (lines d).hit (inside G δ) ω x
        = 1 * (lines d).hit (inside G δ) ω x := (one_mul _).symm
      _ = ENNReal.ofReal c_inv * (ENNReal.ofReal c₀ * (lines d).hit (inside G δ) ω x) := by
          rw [← h1, mul_assoc]
      _ ≤ F ω := by
          dsimp only [F]
          exact mul_le_mul' le_rfl h_occ
  · have hf : MemLp f (d+1 : ℕ) volume :=
      memLp_indicator_const _ hGopen.measurableSet.nullMeasurableSet _ (Or.inr hGfin.ne)
    have hk := pow_le_pow_left (hCK δ hδ0 hδ_le_one f hf).2 (d+1)
    have hlog := log_growth d (D:=1) le_rfl hδ0 (by simpa using hδ_le_one)
    rw [one_mul] at hlog
    rw [moment_norm (by omega) hM_meas.aestronglyMeasurable,
      ENNReal.ofReal_mul hCK_pos.le, mul_pow, mul_pow,
      show eLpNorm f (d+1 : ℕ) volume ^ (d+1) = volume G from
        indicator_moment hGopen.measurableSet] at hk
    simp only [show ∀ x : ℝ≥0∞, ‖x‖ₑ = x from fun _ => rfl] at hk
    simp only [F, lines, mul_pow]
    rw [lintegral_const_mul _ (hM_meas.pow_const _)]
    refine (mul_le_mul' le_rfl hk).trans ?_
    simp only [← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hlog) le_rfl

end Gauges
