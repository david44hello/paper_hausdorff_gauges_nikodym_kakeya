-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Slices

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace GraphAverage

variable {k d : ℕ} {G : Set (E k × E d)}

private def smooth (G : Set (E k × E d)) (δ : ℝ) (x : E k × E d) : ℝ≥0∞ :=
  (∫⁻ z in Metric.ball (0 : E d) δ,
    G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, x.2 + z)) / volume (Metric.ball (0 : E d) δ)

private theorem smooth_lsc (hG : IsOpen G) (δ : ℝ) :
    LowerSemicontinuous (smooth G δ) := by
  let c := (volume (Metric.ball (0 : E d) δ))⁻¹
  let F (x : E k × E d) (z : E d) :=
    G.indicator (fun _ => (1 : ℝ≥0∞) * c) (x.1, x.2 + z)
  have hm (x : E k × E d) : Measurable (F x) :=
    (measurable_const.indicator hG.measurableSet).comp (by fun_prop)
  have hl (z : E d) : LowerSemicontinuous (fun x => F x z) :=
    (hG.lowerSemicontinuous_indicator bot_le).comp (by fun_prop)
  have h := OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
    (μ := volume.restrict (Metric.ball (0 : E d) δ)) F (fun x => (hm x).aemeasurable) hl
  convert h using 1
  funext x
  have hmx : Measurable (fun z : E d =>
      G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1, x.2 + z)) :=
    (measurable_const.indicator hG.measurableSet).comp (by fun_prop)
  change _ * c = ∫⁻ z in Metric.ball (0 : E d) δ, F x z
  rw [← lintegral_mul_const c hmx]
  exact lintegral_congr fun z => (Set.indicator_mul_const G (fun _ => 1) c _).symm

private theorem graph_measurable (hG : IsOpen G) (M R δ : ℝ) :
    Measurable (graphMax M R δ G) := by
  apply LowerSemicontinuous.measurable
  unfold graphMax
  apply lowerSemicontinuous_iSup
  intro A
  apply lowerSemicontinuous_iSup
  intro _
  exact OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
    (μ := volume.restrict (Metric.ball (0 : E k) R))
    (fun x : E k × E d => fun u => smooth G δ (x.1 + u, x.2 + A u))
    (fun x => ((smooth_lsc hG δ).comp (by fun_prop)).measurable.aemeasurable)
    (fun u => (smooth_lsc hG δ).comp (by fun_prop))

private theorem rays_eq (G : Set (E k × E d)) (V δ : ℝ) (x : E k × E d) (w : E k) :
    rays G V δ x w = ⨆ v : E d, ⨆ _ : ‖v‖ ≤ V,
      ∫⁻ t in Icc (1 : ℝ) 2, smooth G δ (x.1 + t • w, x.2 + t • v) := by
  unfold rays window
  refine iSup_congr fun v => iSup_congr fun _ => setLIntegral_congr_fun measurableSet_Icc ?_
  intro t ht
  have ht' : t ∈ Ioo (0 : ℝ) 3 := ⟨lt_of_lt_of_le (by norm_num) ht.1,
    lt_of_le_of_lt ht.2 (by norm_num)⟩
  dsimp only [smooth]
  congr 1
  refine lintegral_congr fun z => ?_
  by_cases hz : (x.1 + t • w, x.2 + t • v + z) ∈ G
  · rw [Set.indicator_of_mem (show (x.2 + t • v + z, t) ∈ slice G x.1 w from ⟨ht', hz⟩),
      Set.indicator_of_mem hz]
  · rw [Set.indicator_of_notMem (show (x.2 + t • v + z, t) ∉ slice G x.1 w from
        fun h => hz h.2), Set.indicator_of_notMem hz]

private theorem rays_measurable (hG : IsOpen G) (V δ : ℝ) :
    Measurable (fun p : (E k × E d) × E k => rays G V δ p.1 p.2) := by
  simp_rw [rays_eq]
  apply LowerSemicontinuous.measurable
  apply lowerSemicontinuous_iSup
  intro v
  apply lowerSemicontinuous_iSup
  intro _
  exact OAI.MeasureTheory.Kakeya.lowerSemicontinuous_lintegral_family
    (μ := volume.restrict (Icc (1 : ℝ) 2))
    (fun p : (E k × E d) × E k => fun t =>
      smooth G δ (p.1.1 + t • p.2, p.1.2 + t • v))
    (fun p => ((smooth_lsc hG δ).comp (by fun_prop)).measurable.aemeasurable)
    (fun t => (smooth_lsc hG δ).comp (by fun_prop))

private theorem slice_open (hG : IsOpen G) (s w : E k) : IsOpen (slice G s w) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    (hG.preimage (show Continuous (fun p : E d × ℝ => (s + p.2 • w, p.1)) by fun_prop))

/-- For each fixed time, shifting the base point by t • w preserves volume. -/
private theorem slice_mass (hG : IsOpen G) (w : E k) :
    (∫⁻ s, volume (slice G s w)) = 3 * volume G := by
  let f (s : E k) := volume (Prod.mk s ⁻¹' G)
  have hf : Measurable f := measurable_measure_prodMk_left hG.measurableSet
  have hs (s : E k) :
      volume (slice G s w) = ∫⁻ t in Ioo (0 : ℝ) 3, f (s + t • w) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm (slice_open hG s w).measurableSet,
      ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo (0 : ℝ) 3
    · rw [Set.indicator_of_mem ht]
      simp only [slice, Set.preimage, mem_ofPred_eq, ht, true_and, f]
    · rw [Set.indicator_of_notMem ht]
      simp only [slice, Set.preimage, mem_ofPred_eq, ht, false_and, ofPred_false, measure_empty]
  simp_rw [hs]
  rw [lintegral_lintegral_swap]
  · simp_rw [lintegral_add_right_eq_self f]
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm, Measure.volume_eq_prod,
      Measure.prod_apply hG.measurableSet]
    norm_num [f]
  · exact (hf.comp (show Measurable (fun p : E k × ℝ => p.1 + p.2 • w) by
      fun_prop)).aemeasurable

/-- Pull back the ball along the inverse dilation. For 1 ≤ t ≤ 2 the pullback
contains the original ball, and the change of volume costs at most 2^k. -/
private theorem dilation_le (R : ℝ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (f : E k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in Metric.ball (0 : E k) R, f u) ≤
      2 ^ k * ∫⁻ w in Metric.ball (0 : E k) R, f (t • w) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
  have hsub : Metric.ball (0 : E k) R ⊆
      (fun u : E k => t⁻¹ • u) ⁻¹' Metric.ball (0 : E k) R := by
    intro u hu
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hu ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg u)
      (inv_le_one_of_one_le₀ ht.1)) hu
  calc
    _ ≤ ∫⁻ u in (fun u : E k => t⁻¹ • u) ⁻¹' Metric.ball (0 : E k) R, f u :=
      lintegral_mono_set hsub
    _ = ∫⁻ w in Metric.ball (0 : E k) R, f (t • w)
          ∂(Measure.map (fun u : E k => t⁻¹ • u) volume) := by
      rw [setLIntegral_map (f := fun w : E k => f (t • w)) measurableSet_ball
        (hf.comp (measurable_const_smul t))
        (measurable_const_smul t⁻¹)]
      simp only [smul_inv_smul₀ ht0.ne']
    _ = ENNReal.ofReal t ^ k * ∫⁻ w in Metric.ball (0 : E k) R, f (t • w) := by
      rw [Measure.map_addHaar_smul volume (inv_ne_zero ht0.ne'),
        setLIntegral_smul_measure, smul_eq_mul, inv_pow, inv_inv, abs_of_nonneg
          (pow_nonneg ht0.le _), ENNReal.ofReal_pow ht0.le]
      simp [E]
    _ ≤ _ := by
      have ht2 : ENNReal.ofReal t ≤ 2 := by
        simpa using ENNReal.ofReal_le_ofReal ht.2
      gcongr

private theorem average_le (R : ℝ) (f : E k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in Metric.ball (0 : E k) R, f u) ≤
      2 ^ k * ∫⁻ w in Metric.ball (0 : E k) R, ∫⁻ t in Icc (1 : ℝ) 2, f (t • w) := by
  calc
    _ = ∫⁻ _t in Icc (1 : ℝ) 2, ∫⁻ u in Metric.ball (0 : E k) R, f u := by
      rw [setLIntegral_const, Real.volume_Icc]
      norm_num
    _ ≤ ∫⁻ t in Icc (1 : ℝ) 2, 2 ^ k * ∫⁻ w in Metric.ball (0 : E k) R, f (t • w) :=
      setLIntegral_mono' measurableSet_Icc fun _ ht => dilation_le R ht f hf
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_lintegral_swap]
      exact (hf.comp (show Measurable (fun p : ℝ × E k => p.1 • p.2) by
        fun_prop)).aemeasurable

/-- Each linear graph supplies the admissible velocity A w in the window at w. -/
private theorem graph_le (hG : IsOpen G) {M : ℝ} (hM : 0 < M) (R δ : ℝ) (x : E k × E d) :
    graphMax M R δ G x ≤
      2 ^ k * ∫⁻ w in Metric.ball (0 : E k) R, rays G (M * R) δ x w := by
  refine iSup_le fun A => iSup_le fun hA => ?_
  let f (u : E k) := smooth G δ (x.1 + u, x.2 + A u)
  have hf : Measurable f := (smooth_lsc hG δ).measurable.comp (by fun_prop)
  refine (average_le R f hf).trans (mul_le_mul_right ?_ _)
  refine setLIntegral_mono' measurableSet_ball fun w hw => ?_
  have hw' : ‖w‖ ≤ R := le_of_lt (by simpa using hw)
  have hv : ‖A w‖ ≤ M * R :=
    (A.le_opNorm w).trans (mul_le_mul hA hw' (norm_nonneg _) hM.le)
  rw [rays_eq]
  refine le_iSup₂_of_le (A w) hv ?_
  simp [f, map_smul]

/-- Hölder with the constant one function, in natural powers. -/
private theorem average_pow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (hf : Measurable f) (d : ℕ) :
    (∫⁻ x, f x ∂μ) ^ (d + 1) ≤ (∫⁻ x, f x ^ (d + 1) ∂μ) * μ univ ^ d := by
  have hp : 0 < ((d + 1 : ℕ) : ℝ) := by positivity
  have hsum : ((d + 1 : ℕ) : ℝ)⁻¹ + (d : ℝ) / ((d + 1 : ℕ) : ℝ) = 1 := by
    rw [← one_div, ← add_div, Nat.cast_add, Nat.cast_one, add_comm 1]
    exact div_self (by positivity)
  have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun x => f x ^ (d + 1)) (g := fun _ => 1)
    (hf.pow_const _).aemeasurable measurable_const.aemeasurable
    (inv_nonneg.mpr hp.le) (by positivity) hsum
  simp only [ENNReal.pow_rpow_inv_natCast (Nat.succ_ne_zero d), ENNReal.one_rpow, mul_one,
    lintegral_const, one_mul] at h
  have hpow := pow_le_pow_left₀ (bot_le : (0 : ℝ≥0∞) ≤ _) h (d + 1)
  rwa [mul_pow, ENNReal.rpow_inv_natCast_pow (Nat.succ_ne_zero d),
    ← ENNReal.rpow_mul_natCast, div_mul_cancel₀ _ hp.ne', ENNReal.rpow_natCast] at hpow

private theorem rays_moment (hG : IsOpen G) {V δ : ℝ} {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (hw : ∀ B : Set (E d × ℝ), IsOpen B →
      (∫⁻ y, window V δ B y ^ (d + 1)) ≤ D * volume B) (w : E k) :
    (∫⁻ x, rays G V δ x w ^ (d + 1)) ≤ D * (3 * volume G) := by
  have hm := (rays_measurable hG V δ).comp
    (show Measurable (fun x : E k × E d => (x, w)) by fun_prop)
  rw [← slice_mass hG w, ← lintegral_const_mul' _ _ hD,
    Measure.volume_eq_prod (E k) (E d), lintegral_prod _]
  · exact lintegral_mono fun s => hw _ (slice_open hG s w)
  · exact (hm.pow_const (d + 1)).aemeasurable

private theorem graph_moment (hG : IsOpen G) {M : ℝ} (hM : 0 < M) (R δ : ℝ)
    {D : ℝ≥0∞} (hD : D ≠ ⊤) (hw : ∀ B : Set (E d × ℝ), IsOpen B →
      (∫⁻ y, window (M * R) δ B y ^ (d + 1)) ≤ D * volume B) :
    (∫⁻ x, graphMax M R δ G x ^ (d + 1)) ≤
      (2 ^ k) ^ (d + 1) * volume (Metric.ball (0 : E k) R) ^ d *
      (D * (3 * volume G) * volume (Metric.ball (0 : E k) R)) := by
  let B := Metric.ball (0 : E k) R
  let C := (2 ^ k : ℝ≥0∞) ^ (d + 1) * volume B ^ d
  have hm := rays_measurable hG (M * R) δ
  calc
    _ ≤ ∫⁻ x, C * ∫⁻ w in B, rays G (M * R) δ x w ^ (d + 1) := by
      refine lintegral_mono fun x => ?_
      have hmx := hm.comp (show Measurable (fun w : E k => (x, w)) by fun_prop)
      have hp := average_pow_le (volume.restrict B) (rays G (M * R) δ x) hmx d
      rw [Measure.restrict_apply_univ] at hp
      refine (pow_le_pow_left₀ bot_le (graph_le hG hM R δ x) (d + 1)).trans ?_
      rw [mul_pow]
      refine (mul_le_mul_right hp _).trans_eq ?_
      unfold C
      rw [mul_comm _ (volume B ^ d), ← mul_assoc]
    _ = C * ∫⁻ w in B, ∫⁻ x, rays G (M * R) δ x w ^ (d + 1) := by
      rw [lintegral_const_mul C, lintegral_lintegral_swap]
      · exact (hm.pow_const (d + 1)).aemeasurable
      · exact (hm.pow_const (d + 1)).lintegral_prod_right'
    _ ≤ C * ∫⁻ _w in B, D * (3 * volume G) :=
      mul_le_mul_right (lintegral_mono fun w => rays_moment hG hD hw w) _
    _ = _ := by rw [setLIntegral_const]

end GraphAverage

open GraphAverage

theorem graph_of_window {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hw : WindowBound d) : GraphEstimate k d := by
  let _ : NeZero k := ⟨hk.ne'⟩
  let _ : NeZero d := ⟨hd.ne'⟩
  intro M R hM hR
  obtain ⟨C, hC, hwin⟩ := hw (M * R) (mul_pos hM hR)
  let B := Metric.ball (0 : E k) R
  have hB : volume B < ⊤ := measure_ball_lt_top
  refine ⟨(2 ^ k) ^ (d + 1) * volume B ^ d * (C * 3 * volume B), by finiteness, ?_⟩
  intro δ hδ hδ' G hG _
  refine ⟨graph_measurable hG M R δ, ?_⟩
  refine (graph_moment hG hM R δ (by finiteness) (hwin δ hδ hδ')).trans_eq ?_
  unfold B
  ac_rfl

end Gauges
