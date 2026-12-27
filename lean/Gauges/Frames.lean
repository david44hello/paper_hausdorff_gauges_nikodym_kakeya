-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Tests
public import Gauges.External.Projective

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

open Module
open scoped InnerProductSpace

variable {k d : ℕ}

/-- A finite net in operator norm with centres that are themselves frames. -/
private theorem finite_frame_net (k d : ℕ) (hk : 0 < k) :
    ∃ (ι : Type) (_ : Finite ι) (B : ι → E k →ₗᵢ[ℝ] E (d+k)),
      ∀ L : E k →ₗᵢ[ℝ] E (d+k), ∃ i,
        ‖L.toContinuousLinearMap - (B i).toContinuousLinearMap‖ < 1 / 2 := by
  let f := fun L : E k →ₗᵢ[ℝ] E (d+k) => L.toContinuousLinearMap
  have ht : TotallyBounded (range f) := by
    refine (isCompact_closedBall (0 : E k →L[ℝ] E (d+k)) 1).totallyBounded.subset ?_
    rintro _ ⟨L, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have : NeZero k := ⟨hk.ne'⟩
    exact L.norm_toContinuousLinearMap.le
  obtain ⟨s, hs, hfin, hcov⟩ := Metric.finite_approx_of_totallyBounded ht
    (1 / 2) (by norm_num)
  choose B hB using fun i : s => hs i.property
  refine ⟨s, hfin.to_subtype, B, fun L => ?_⟩
  obtain ⟨y, hy, hdist⟩ := mem_iUnion₂.mp (hcov (mem_range_self L))
  refine ⟨⟨y, hy⟩, ?_⟩
  change ‖f L - f (B ⟨y, hy⟩)‖ < 1 / 2
  rw [hB, ← dist_eq_norm]
  exact hdist

/-- Orthogonal coordinates based at a reference frame. The product uses the
usual max norm, so we record the two contraction bounds separately. -/
private structure FrameChart (B : E k →ₗᵢ[ℝ] E (d+k)) where
  J : (E k × E d) ≃L[ℝ] E (d+k)
  mp : MeasurePreserving J volume volume
  mp_inv : MeasurePreserving J.symm volume volume
  axis : ∀ u, J (u, 0) = B u
  vertical : ∀ z, ‖J (0, z)‖ = ‖z‖
  fst_le : ∀ y, ‖(J.symm y).1‖ ≤ ‖y‖
  snd_le : ∀ y, ‖(J.symm y).2‖ ≤ ‖y‖

private def frameChart (B : E k →ₗᵢ[ℝ] E (d+k)) : FrameChart B := by
  let K := LinearMap.range B.toLinearMap
  have hdim : finrank ℝ Kᗮ = d := by
    have h := K.finrank_add_finrank_orthogonal
    have hK : finrank ℝ K = k := by
      rw [show K = LinearMap.range B.toLinearMap from rfl,
        LinearMap.finrank_range_of_inj B.injective, finrank_euclideanSpace_fin]
    rw [hK, finrank_euclideanSpace_fin] at h
    omega
  let V : E d ≃ₗᵢ[ℝ] Kᗮ :=
    ((stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hdim)).repr.symm
  let U : WithLp 2 (E k × E d) ≃ₗᵢ[ℝ] E (d+k) :=
    (LinearIsometryEquiv.withLpProdCongr 2 B.equivRange V).trans
      K.orthogonalDecomposition.symm
  let J := (WithLp.prodContinuousLinearEquiv 2 ℝ (E k) (E d)).symm.trans
    U.toContinuousLinearEquiv
  refine ⟨J, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact U.measurePreserving.comp (WithLp.volume_preserving_toLp (U := E k) (V := E d))
  · exact (WithLp.volume_preserving_ofLp (U := E k) (V := E d)).comp U.symm.measurePreserving
  · intro u
    change B u + (V 0 : E (d+k)) = B u
    rw [map_zero, Submodule.coe_zero, add_zero]
  · intro z
    change ‖U (WithLp.toLp 2 (0, z))‖ = ‖z‖
    rw [U.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  · intro y
    exact (WithLp.norm_fst_le (E k) (U.symm y)).trans_eq (U.symm.norm_map y)
  · intro y
    exact (WithLp.norm_snd_le (E k) (U.symm y)).trans_eq (U.symm.norm_map y)

/-- The first coordinate of a nearby frame is invertible. Expressing the
second coordinate in terms of the first gives a uniformly bounded slope. -/
private theorem frame_as_graph {B : E k →ₗᵢ[ℝ] E (d+k)} (c : FrameChart B)
    (L : E k →ₗᵢ[ℝ] E (d+k))
    (hL : ‖L.toContinuousLinearMap - B.toContinuousLinearMap‖ < 1 / 2) :
    ∃ (P : E k ≃L[ℝ] E k) (A : E k →L[ℝ] E d),
      (∀ u, ‖P u‖ ≤ ‖u‖) ∧ LipschitzWith 2 P.symm ∧ ‖A‖ ≤ 2 ∧
      ∀ u, c.J (P u, A (P u)) = L u := by
  let T := c.J.symm.toContinuousLinearMap.comp L.toContinuousLinearMap
  let H := (ContinuousLinearMap.fst ℝ (E k) (E d)).comp T
  let V := (ContinuousLinearMap.snd ℝ (E k) (E d)).comp T
  have hH (u : E k) : ‖u‖ ≤ 2 * ‖H u‖ := by
    have he : ‖H u - u‖ ≤ 1 / 2 * ‖u‖ := by
      have h := c.fst_le (L u - B u)
      rw [map_sub, ← c.axis u, c.J.symm_apply_apply, Prod.fst_sub] at h
      rw [c.axis u] at h
      exact h.trans ((L.toContinuousLinearMap - B.toContinuousLinearMap).le_of_opNorm_le hL.le u)
    rw [norm_sub_rev] at he
    linarith only [he, norm_sub_norm_le u (H u)]
  have hinj : Function.Injective H := by
    intro u v huv
    have h := hH (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  let P := (LinearEquiv.ofInjectiveEndo H.toLinearMap hinj).toContinuousLinearEquiv
  have hinv (u : E k) : ‖P.symm u‖ ≤ 2 * ‖u‖ := by
    have h : ‖P.symm u‖ ≤ 2 * ‖P (P.symm u)‖ := hH _
    rwa [P.apply_symm_apply] at h
  let A := V.comp P.symm.toContinuousLinearMap
  refine ⟨P, A, fun u => (c.fst_le (L u)).trans_eq (L.norm_map u), ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.lipschitzWith_of_opNorm_le (f := P.symm.toContinuousLinearMap)
    apply P.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro u
    simpa only [NNReal.coe_ofNat] using! hinv u
  · apply A.opNorm_le_bound (by norm_num)
    intro u
    exact ((c.snd_le (L (P.symm u))).trans_eq (L.norm_map _)).trans (hinv u)
  · intro u
    change c.J (P u, V (P.symm (P u))) = L u
    rw [P.symm_apply_apply]
    exact c.J.apply_symm_apply _

/-- Each parameter whose entire vertical ball is in the target contributes
one to the graph average. The parameter set itself need not be measurable. -/
private theorem volume_le_graphMax {R δ : ℝ} (hδ : 0 < δ)
    {G : Set (E k × E d)} (hG : IsOpen G) (x : E k × E d)
    (A : E k →L[ℝ] E d) (hA : ‖A‖ ≤ 2) {s : Set (E k)}
    (hs : s ⊆ Metric.ball 0 R)
    (hball : ∀ u ∈ s, ∀ z ∈ Metric.ball (0 : E d) δ,
      (x.1 + u, x.2 + A u + z) ∈ G) :
    volume s ≤ graphMax 2 R δ G x := by
  let f := fun (u : E k) (z : E d) =>
    G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1 + u, x.2 + A u + z)
  let F := fun u => (∫⁻ z in Metric.ball (0 : E d) δ, f u z) /
    volume (Metric.ball (0 : E d) δ)
  have hf : Measurable (Function.uncurry f) := by
    exact (measurable_const.indicator hG.measurableSet).comp
      (show Measurable fun p : E k × E d =>
        (x.1 + p.1, x.2 + A p.1 + p.2) from by fun_prop)
  have hF : Measurable F := by
    exact (hf.lintegral_prod_right (ν := volume.restrict (Metric.ball (0 : E d) δ))).div_const _
  unfold graphMax
  refine le_iSup₂_of_le A hA ?_
  calc
    volume s = ∫⁻ _ in s, 1 := (setLIntegral_one s).symm
    _ ≤ ∫⁻ u in s, F u := by
      apply setLIntegral_mono hF
      intro u hu
      have he : (∫⁻ z in Metric.ball (0 : E d) δ, f u z) =
          ∫⁻ _ in Metric.ball (0 : E d) δ, 1 := by
        apply setLIntegral_congr_fun measurableSet_ball
        exact fun z hz => indicator_of_mem (hball u hu z hz) _
      dsimp only [F]
      rw [he, setLIntegral_one, ENNReal.div_self
        (Metric.measure_ball_pos volume _ hδ).ne' measure_ball_lt_top.ne]
    _ ≤ ∫⁻ u in Metric.ball (0 : E k) R, F u := lintegral_mono_set hs

/-- Transfer the outer volume by the Lipschitz inverse of the horizontal
projection, and use the inner-point hypothesis for the transverse ball. -/
private theorem frame_hit_le {R δ : ℝ} (hδ : 0 < δ)
    {G : Set (E (d+k))} (hG : IsOpen G) (x : E (d+k))
    {B : E k →ₗᵢ[ℝ] E (d+k)} (c : FrameChart B)
    (L : E k →ₗᵢ[ℝ] E (d+k))
    (hL : ‖L.toContinuousLinearMap - B.toContinuousLinearMap‖ < 1 / 2) :
    (planes k d R).hit (inside G δ) x L ≤
      2 ^ k * graphMax 2 R δ (c.J ⁻¹' G) (c.J.symm x) := by
  obtain ⟨P, A, hP, hLip, hA, hgraph⟩ := frame_as_graph c L hL
  let s := {u : E k | u ∈ Metric.ball 0 R ∧ x + L u ∈ inside G δ}
  have hsub : P '' s ⊆ Metric.ball 0 R := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hP u).trans_lt (by simpa only [Metric.mem_ball, dist_zero_right] using hu.1)
  have him : P.symm '' (P '' s) = s := by
    rw [image_image]
    simp
  calc
    volume s = volume (P.symm '' (P '' s)) := by rw [him]
    _ ≤ 2 ^ k * volume (P '' s) := by
      have h := OAI.Geometry.Nikodym.haar_image_le_of_lipschitzOn volume
        (hLip.lipschitzOnWith (s := P '' s))
      simpa only [finrank_euclideanSpace_fin, ENNReal.coe_ofNat] using h
    _ ≤ _ := by
      refine mul_le_mul_right (volume_le_graphMax hδ (hG.preimage c.J.continuous)
        (c.J.symm x) A hA hsub ?_) _
      rintro _ ⟨u, hu, rfl⟩ z hz
      have he : ((c.J.symm x).1 + P u, (c.J.symm x).2 + A (P u) + z) =
          c.J.symm x + (P u, A (P u)) + (0, z) := by
        ext <;> simp
      rw [mem_preimage, he, map_add, map_add, c.J.apply_symm_apply, hgraph]
      apply hu.2
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, c.vertical]
      simpa only [Metric.mem_ball, dist_zero_right] using hz

/-- Integrate the finite supremum by bounding its positive power by the
sum of the corresponding powers, including when the index type is empty. -/
private theorem lintegral_finite_sup_pow {ι X : Type} [Fintype ι] [MeasurableSpace X]
    {μ : Measure X} {f : ι → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {p : ℕ} (hp : p ≠ 0) {D : ℝ≥0∞} (hD : ∀ i, (∫⁻ x, f i x ^ p ∂μ) ≤ D) :
    (∫⁻ x, (⨆ i, f i x) ^ p ∂μ) ≤ Fintype.card ι * D := by
  calc
    _ ≤ ∫⁻ x, ∑ i, f i x ^ p ∂μ := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [ENNReal.iSup_pow_of_ne_zero hp]
      exact iSup_le fun i => Finset.single_le_sum (f := fun j => f j x ^ p)
        (fun _ _ => bot_le) (Finset.mem_univ i)
    _ = ∑ i, ∫⁻ x, f i x ^ p ∂μ :=
      lintegral_finsetSum _ (f := fun i x => f i x ^ p) (fun i _ => (hf i).pow_const p)
    _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => hD i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem planes_scale {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hg : GraphEstimate k d) {R : ℝ} (hR : 0 < R) :
    SingleScale d (planes k d R) := by
  classical
  obtain ⟨ι, hι, B, hnet⟩ := finite_frame_net k d hk
  let := Fintype.ofFinite ι
  let c := fun i => frameChart (B i)
  obtain ⟨C, hC, hgraph⟩ := hg 2 R (by norm_num) hR
  refine ⟨(2 ^ k) ^ (d+1) * (Fintype.card ι * C), by finiteness, ?_⟩
  intro δ hδ hδ' G hG hG'
  let g := fun i => graphMax 2 R δ ((c i).J ⁻¹' G)
  let f := fun i (x : E (d+k)) => g i ((c i).J.symm x)
  have hvol (i : ι) : volume ((c i).J ⁻¹' G) = volume G :=
    (c i).mp.measure_preimage hG.measurableSet.nullMeasurableSet
  have hest (i : ι) := hgraph δ hδ hδ' ((c i).J ⁻¹' G)
    (hG.preimage (c i).J.continuous) ((hvol i).trans_lt hG')
  have hf (i : ι) : Measurable (f i) := (hest i).1.comp (c i).mp_inv.measurable
  have hs : Measurable (fun x => ⨆ i, f i x) := Measurable.iSup hf
  refine ⟨fun x => 2 ^ k * ⨆ i, f i x, measurable_const.mul hs, ?_, ?_⟩
  · intro x L _
    obtain ⟨i, hi⟩ := hnet L
    exact (frame_hit_le hδ hG x (c i) L hi).trans
      (mul_le_mul_right (le_iSup (fun j => f j x) i) _)
  · have hbound (i : ι) : (∫⁻ x, f i x ^ (d+1)) ≤
        C * ENNReal.ofReal (Real.log (2 / δ)) ^ d * volume G := by
      calc
        _ = ∫⁻ y, g i y ^ (d+1) :=
          (c i).mp_inv.lintegral_comp ((hest i).1.pow_const (d+1))
        _ ≤ _ := by simpa only [hvol i] using (hest i).2
    change (∫⁻ x, (2 ^ k * ⨆ i, f i x) ^ (d+1)) ≤ _
    simp_rw [mul_pow]
    rw [lintegral_const_mul _ (hs.pow_const (d+1))]
    exact (mul_le_mul_right
      (lintegral_finite_sup_pow hf (Nat.lt_succ_of_lt hd).ne' hbound) _).trans_eq
        (by simp only [mul_assoc])

end Gauges
