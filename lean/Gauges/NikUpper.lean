-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs
public import Gauges.External.Projective

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace NikUpper

variable {k d : ℕ}

private theorem cube_preimage (k : ℕ) :
    cube k = (@WithLp.ofLp 2 (Fin k → ℝ)) ⁻¹' Icc 0 (fun _ => 1) := by
  ext x
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

private theorem cube_compact (k : ℕ) : IsCompact (cube k) := by
  rw [cube_preimage]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toHomeomorph.isCompact_preimage.2
    isCompact_Icc

theorem cube_volume (k : ℕ) : volume (cube k) = 1 := by
  rw [cube_preimage, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

private abbrev coords (d k : ℕ) : E (d+k) ≃L[ℝ] E d × E k :=
  EuclideanSpace.finAddEquivProd

private theorem coords_cube {x : E (d+k)} (hx : x ∈ cube (d+k)) :
    (coords d k x).1 ∈ cube d ∧ (coords d k x).2 ∈ cube k := by
  exact ⟨fun i => hx (finSumFinEquiv (Sum.inl i)),
    fun i => hx (finSumFinEquiv (Sum.inr i))⟩

private theorem coords_norm (x : E (d+k)) :
    ‖x‖ ^ 2 = ‖(coords d k x).1‖ ^ 2 + ‖(coords d k x).2‖ ^ 2 := by
  let e : E (d+k) ≃ₗᵢ[ℝ] WithLp 2 (E d × E k) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp 2 _)
  rw [← e.norm_map x]
  exact WithLp.prod_norm_sq_eq_of_L2 (e x)

private theorem coords_snd_dist (x y : E (d+k)) :
    dist (coords d k x).2 (coords d k y).2 ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← Prod.snd_sub, ← map_sub]
  nlinarith [coords_norm (x - y), sq_nonneg ‖(coords d k (x - y)).1‖, norm_nonneg (x - y)]

private def center (d : ℕ) : E d := WithLp.toLp 2 fun _ => (1/2 : ℝ)

private def chart (p : E k × E d) : E (d+k) :=
  (coords d k).symm (center d + (1/2 : ℝ) • p.2, p.1)

private theorem chart_lipschitz (k d : ℕ) :
    ∃ K, LipschitzWith K (chart : E k × E d → E (d+k)) := by
  have h : LipschitzWith ‖(1/2 : ℝ)‖₊
      (fun z : E d => center d + (1/2 : ℝ) • z) := by
    apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← dist_eq_norm]
    exact dist_smul_le _ _ _
  have h₁ : LipschitzWith 1 (@Prod.fst (E k) (E d)) := LipschitzWith.prod_fst
  have h₂ : LipschitzWith 1 (@Prod.snd (E k) (E d)) := LipschitzWith.prod_snd
  exact ⟨_, (coords d k).symm.lipschitzWith.comp ((h.comp h₂).prodMk h₁)⟩

private def shift (i : Fin k) : E k := EuclideanSpace.single i 2

private theorem shift_mem_box (i : Fin k) {u : E k} (hu : u ∈ cube k) :
    u + shift i ∈ box i 2 3 1 := by
  constructor
  · simp only [PiLp.add_apply, shift, EuclideanSpace.single, PiLp.single_apply, ite_true,
      mem_Icc]
    constructor <;> linarith [(hu i).1, (hu i).2]
  · intro j hj
    simpa [shift, EuclideanSpace.single, hj, abs_of_nonneg (hu j).1] using (hu j).2

private def graph (i : Fin k) (m : E d) : E k →ₗ[ℝ] E (d+k) where
  toFun v := (coords d k).symm ((v i / 2) • m, v)
  map_add' v w := by
    rw [← map_add, Prod.mk_add_mk, PiLp.add_apply, add_div, add_smul]
  map_smul' a v := by
    rw [RingHom.id_apply, ← map_smul, Prod.smul_mk, PiLp.smul_apply, smul_eq_mul,
      smul_smul, mul_div_assoc]

private theorem coords_graph (i : Fin k) (m : E d) (v : E k) :
    coords d k (graph i m v) = ((v i / 2) • m, v) :=
  (coords d k).apply_symm_apply _

/-- Use orthonormal coordinates on the range of the graph map. -/
private theorem graph_frame (i : Fin k) (m : E d) :
    ∃ L : E k →ₗᵢ[ℝ] E (d+k), ∀ v, ∃ w, L w = graph i m v := by
  have hi : Function.Injective (graph i m) := by
    intro v w hvw
    have h := congrArg (fun z => (coords d k z).2) hvw
    simpa only [coords_graph] using h
  let V := LinearMap.range (graph i m)
  have hV : Module.finrank ℝ V = k :=
    (LinearMap.finrank_range_of_inj hi).trans finrank_euclideanSpace_fin
  let e : V ≃ₗᵢ[ℝ] E k := ((stdOrthonormalBasis ℝ V).reindex (finCongr hV)).repr
  refine ⟨V.subtypeₗᵢ.comp e.symm.toLinearIsometry, fun v => ?_⟩
  let z : V := ⟨graph i m v, v, rfl⟩
  exact ⟨e z, congrArg Subtype.val (e.symm_apply_apply z)⟩

/-- Project the section back to the unit cube, undoing the translation. -/
private theorem graph_volume (i : Fin k) (m : E d) (x : E (d+k)) (s : Set (E (d+k)))
    (hs : ∀ u ∈ cube k, x + graph i m (u + shift i - (coords d k x).2) ∈ s) :
    ∃ L : E k →ₗᵢ[ℝ] E (d+k), 1 ≤ volume {w | x + L w ∈ s} := by
  obtain ⟨L, hL⟩ := graph_frame i m
  let A := {w | x + L w ∈ s}
  let f := fun w => (coords d k (x + L w)).2 - shift i
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.mk_one
    intro v w
    dsimp only [f]
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    apply (coords_snd_dist _ _).trans
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, L.norm_map, dist_eq_norm]
  have hA : cube k ⊆ f '' A := by
    intro u hu
    obtain ⟨w, hw⟩ := hL (u + shift i - (coords d k x).2)
    refine ⟨w, ?_, ?_⟩
    · change x + L w ∈ s
      rw [hw]
      exact hs u hu
    · dsimp only [f]
      rw [hw, map_add, coords_graph, Prod.snd_add, add_sub_cancel, add_sub_cancel_right]
  refine ⟨L, ?_⟩
  calc
    1 = volume (cube k) := (cube_volume k).symm
    _ ≤ volume (f '' A) := measure_mono hA
    _ ≤ volume A := by
      simpa using OAI.Geometry.Nikodym.haar_image_le_of_lipschitzOn volume
        (hf.lipschitzOnWith (s := A))

private theorem norm_sq_bound {n : ℕ} {v : E n} (hv : ∀ j, |v j| ≤ 3) :
    ‖v‖ ^ 2 ≤ (n : ℝ) * 9 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin n, (9 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [sq_abs (v j), hv j, abs_nonneg (v j)]
    _ = _ := by simp

private theorem graph_mem_ball (hd : 0 < d) (i : Fin k) {m : E d} (hm : ∀ j, |m j| ≤ 1)
    (x : E (d+k)) {u z : E k} (hu : u ∈ cube k) (hz : z ∈ cube k) :
    x + graph i m (u + shift i - z) ∈ Metric.ball x (testRadius (d+k)) := by
  let v := u + shift i - z
  have hv : ∀ j, |v j| ≤ 3 := by
    intro j
    simp only [v, PiLp.sub_apply, PiLp.add_apply, shift, EuclideanSpace.single,
      PiLp.single_apply, abs_le]
    split <;> constructor <;> linarith [(hu j).1, (hu j).2, (hz j).1, (hz j).2]
  have hmv : ∀ j, |((v i / 2) • m) j| ≤ 3 := by
    intro j
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [hv i, hm j, abs_nonneg (v i)]
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, testRadius,
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity), coords_norm, coords_graph, mul_pow,
    Real.sq_sqrt (by positivity), Nat.cast_add]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  exact (add_le_add (norm_sq_bound hmv) (norm_sq_bound hv)).trans_lt
    (by linarith [Nat.cast_nonneg (α := ℝ) k])

private def window (i : Fin k) := (fun u => u + shift i) '' cube k

private theorem window_subset (i : Fin k) : window i ⊆ box i 2 3 1 := by
  rintro _ ⟨u, hu, rfl⟩
  exact shift_mem_box i hu

private theorem compact_family (i : Fin k) {t : ℕ → ℝ}
    (hc : Continuous (fun p : Digits d × ℝ => evalDigit t p.1 p.2)) :
    IsCompact (family (chart : E k × E d → E (d+k)) (window i) i t) := by
  obtain ⟨_, hchart⟩ := chart_lipschitz k d
  have hw : IsCompact (window i) :=
    (cube_compact k).image (continuous_id.add continuous_const)
  let F := fun p : E k × Digits d => chart (p.1, evalDigit t p.2 (p.1 i))
  have hF : Continuous F := by
    have hi : Continuous (fun u : E k => u i) := by fun_prop
    exact hchart.continuous.comp
      (continuous_fst.prodMk (hc.comp (continuous_snd.prodMk (hi.comp continuous_fst))))
  have hset : family chart (window i) i t = F '' (window i ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨u, hu, ε, rfl⟩
      exact ⟨(u, ε), ⟨hu, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨u, ε⟩, h, rfl⟩
      exact ⟨u, h.1, ε, rfl⟩
  rw [hset]
  exact (hw.prod isCompact_univ).image hF

/-- A single choice of digits determines a whole translated graph through x. -/
private theorem graph_chart (i : Fin k) (t : ℕ → ℝ) (ε : Digits d) (x : E (d+k))
    (haff : ∀ a b, evalDigit t ε b = evalDigit t ε a + (b-a) • slope ε)
    (hhit : center d + (1/2 : ℝ) • evalDigit t ε ((coords d k x).2 i) = (coords d k x).1)
    (w : E k) :
    x + graph i (slope ε) (w - (coords d k x).2) = chart (w, evalDigit t ε (w i)) := by
  apply (coords d k).injective
  rw [map_add, coords_graph, chart, ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · simp only [Prod.fst_add, PiLp.sub_apply]
    rw [haff ((coords d k x).2 i) (w i), smul_add, ← add_assoc, hhit, smul_smul,
      show (1/2 : ℝ) * (w i - (coords d k x).2 i) = (w i - (coords d k x).2 i) / 2 by ring]
  · simp only [Prod.snd_add, add_sub_cancel]

private theorem nik_family (hd : 0 < d) (hdf : DigitFacts d) (i : Fin k)
    {t : ℕ → ℝ} (ht : InInterval 2 3 t) (ho : Ordered true t) :
    Nik k (family (chart : E k × E d → E (d+k)) (window i) i t) := by
  obtain ⟨hc, haff, _, hext⟩ := hdf.2.2 2 3 t ht
  refine ⟨compact_family i hc, ?_⟩
  intro x hx
  obtain ⟨hy, hz⟩ := coords_cube hx
  let v := (2 : ℝ) • ((coords d k x).1 - center d)
  have hv : ∀ j, |v j| ≤ 1 := by
    intro j
    simp only [v, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, center, abs_le]
    constructor <;> linarith [(hy j).1, (hy j).2]
  have hs : (coords d k x).2 i + 1 ≤ 2 := by linarith [(hz i).2]
  obtain ⟨ε, hε⟩ := hext true ho ((coords d k x).2 i) 1 zero_lt_one hs v hv
  have hhit : center d + (1/2 : ℝ) • evalDigit t ε ((coords d k x).2 i) = (coords d k x).1 := by
    rw [hε]
    dsimp only [v]
    rw [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul, add_sub_cancel]
  apply graph_volume i (slope ε)
  intro u hu
  refine ⟨?_, graph_mem_ball hd i (hdf.2.1 ε) x hu hz⟩
  exact ⟨u + shift i, ⟨u, hu, rfl⟩, ε, graph_chart i t ε x (haff ε) hhit _⟩

end NikUpper

open NikUpper in
theorem nik_upper {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hsw : Sweep k d) (hdf : DigitFacts d) : Upper (n:=d+k) (Nik k) d := by
  let i : Fin k := ⟨0, hk⟩
  obtain ⟨K, hK⟩ := chart_lipschitz k d
  obtain ⟨r, hr, hr₂, hs⟩ := hsw
  obtain ⟨C, hC, hcover⟩ := hs i 2 3 1 (by norm_num) zero_lt_one K
  have he : 0 < edge 6 := by
    unfold edge
    positivity
  refine ⟨min r (edge 6), C, lt_min hr he, (min_le_left _ _).trans hr₂, hC, ?_⟩
  intro h hh D hD H hH hseries
  obtain ⟨t, M, ht, ho, _, hfin⟩ :=
    hcover chart hK true 0 h hh D hD H hH hseries
  refine ⟨_, nik_family hd hdf i ht ho, ?_⟩
  obtain ⟨N, c, r', hr', hballs, hcost⟩ := hfin t ht (fun _ _ _ => rfl)
  refine ⟨N, c, r', hr', ?_, hcost⟩
  rintro y ⟨u, hu, ε, hy⟩
  exact hballs y ⟨u, window_subset i hu, ε, hy⟩

end Gauges
