-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Sweep

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

def affinePlot {k d : ℕ} (A : E k →L[ℝ] E d) (z : E d) (c : ℝ) (x : E k × E d) : E (d+k) :=
  EuclideanSpace.finAddEquivProd.symm (z + A x.1 + c • x.2, x.1)

/-- A uniform bound for the plots, independent of the translation. -/
private theorem affinePlot_lipschitz (k d : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ K : ℝ≥0, ∀ A : E k →L[ℝ] E d, ‖A‖ ≤ M → ∀ (z : E d) (c : ℝ), 0 < c → c ≤ M →
      LipschitzWith K (affinePlot A z c) := by
  let B : ℝ≥0 := ⟨M, hM.le⟩
  let J : (E d × E k) ≃L[ℝ] E (d+k) := EuclideanSpace.finAddEquivProd.symm
  refine ⟨‖J.toContinuousLinearMap‖₊ * max (B + B) 1, ?_⟩
  intro A hA z c hc hcM
  have h₁ : LipschitzWith 1 (@Prod.fst (E k) (E d)) := LipschitzWith.prod_fst
  have h₂ : LipschitzWith 1 (@Prod.snd (E k) (E d)) := LipschitzWith.prod_snd
  have hlin : LipschitzWith B A := A.lipschitzWith.weaken hA
  have hscale : LipschitzWith B (fun y : E d => c • y) := by
    apply (lipschitzWith_smul c).weaken
    change ‖c‖ ≤ M
    rwa [Real.norm_eq_abs, abs_of_pos hc]
  have hfirst : LipschitzWith (B + B) (fun x : E k × E d => z + A x.1 + c • x.2) := by
    simpa only [mul_one, zero_add] using!
      ((LipschitzWith.const z).add (hlin.comp h₁)).add (hscale.comp h₂)
  exact J.lipschitzWith.comp (hfirst.prodMk h₁)

theorem lemma_four {k d : ℕ} (hk : 0 < k) (hd : 0 < d) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
      ∀ (i : Fin k) (a b R M : ℝ), a < b → 0 < R → 0 < M →
      ∃ C : ℝ, 0 < C ∧ ∀ h, Gauge h →
        ∀ (A : E k →L[ℝ] E d), ‖A‖ ≤ M → ∀ (z : E d) (c : ℝ), 0 < c → c ≤ M →
        ∀ (inc : Bool) (D : Set ℝ), D.Nonempty → D ⊆ Ioc 0 r₀ →
        ∀ H : ℝ, 0 < H → ENNReal.ofReal H < series (d+k) d h D →
          ∃ t, InInterval a b t ∧ Ordered inc t ∧ ∀ U ⊆ box i a b R,
            FinCover h D (family (affinePlot A z c) U i t) (C/H^d) := by
  obtain ⟨r, hr, hr', hs⟩ := sweep hk hd
  refine ⟨min r (edge 6), lt_min hr (by unfold edge; positivity), (min_le_left _ _).trans hr', ?_⟩
  intro i a b R M hab hR hM
  obtain ⟨K, hK⟩ := affinePlot_lipschitz k d hM
  obtain ⟨C, hC, hcover⟩ := hs i a b R hab hR K
  refine ⟨C, hC, ?_⟩
  intro h hh A hA z c hc hcM inc D _ hD H hH hseries
  obtain ⟨t, _, ht, ho, _, hfin⟩ :=
    hcover _ (hK A hA z c hc hcM) inc 0 h hh D hD H hH hseries
  refine ⟨t, ht, ho, ?_⟩
  intro U hU
  obtain ⟨m, x, ρ, hρ, hcov, hcost⟩ := hfin t ht (fun _ _ _ => rfl)
  refine ⟨m, x, ρ, hρ, ?_, hcost⟩
  rintro y ⟨u, hu, ε, hy⟩
  exact hcov y ⟨u, hU hu, ε, hy⟩

end Gauges
