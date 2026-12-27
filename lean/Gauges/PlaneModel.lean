-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

theorem punctured_iff_affine {n k : ℕ} {s : Set (E n)} :
    Punctured k s ↔ ∀ x : E n, ∃ P : AffineSubspace ℝ (E n),
      x ∈ P ∧ Module.finrank ℝ P.direction = k ∧
      ∀ y ∈ P, y ≠ x → y ∈ s := by
  constructor
  · intro h x
    obtain ⟨L, hL⟩ := h x
    refine ⟨AffineSubspace.mk' x (LinearMap.range L.toLinearMap),
      AffineSubspace.self_mem_mk' _ _, ?_, ?_⟩
    · rw [AffineSubspace.direction_mk', LinearMap.finrank_range_of_inj L.injective,
        finrank_euclideanSpace_fin]
    · intro y hy hne
      change ∃ u, L u = y - x at hy
      obtain ⟨u, hu⟩ := hy
      have he : x + L u = y := by rw [hu, add_comm, sub_add_cancel]
      rw [← he]
      apply hL
      rintro rfl
      exact hne (by simpa using he.symm)
  · intro h x
    obtain ⟨P, hx, hdim, hP⟩ := h x
    let V : E k ≃ₗᵢ[ℝ] P.direction :=
      ((stdOrthonormalBasis ℝ P.direction).reindex (finCongr hdim)).repr.symm
    let L := P.direction.subtypeₗᵢ.comp V.toLinearIsometry
    refine ⟨L, fun u hu => hP _ ?_ ?_⟩
    · rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (V u).property hx
    · intro he
      apply hu
      apply L.injective
      rw [map_zero]
      exact add_left_cancel (he.trans (add_zero x).symm)

theorem orthonormal_volume {n k : ℕ} (x : E n) (s : Set (E n))
    (L L' : E k →ₗᵢ[ℝ] E n) (he : Set.range L = Set.range L') :
    volume {u | x + L u ∈ s} = volume {u | x + L' u ∈ s} := by
  have hr : LinearMap.range L.toLinearMap = LinearMap.range L'.toLinearMap :=
    SetLike.coe_injective he
  let e := LinearIsometryEquiv.ofEq _ _ hr
  let U := (L.equivRange.trans e).trans L'.equivRange.symm
  have hU (u : E k) : L' (U u) = L u :=
    congrArg Subtype.val (L'.equivRange.apply_symm_apply (e (L.equivRange u)))
  -- A measurable embedding gives the preimage formula for arbitrary sets.
  rw [← U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding
    {u | x + L' u ∈ s}]
  congr 1
  ext u
  simp only [mem_preimage, mem_ofPred_eq, hU]

end Gauges
