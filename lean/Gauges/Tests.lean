-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {n d k : ℕ}

/-- A test specifies two measures, an admissibility condition, a parameter domain and a point map.
The definitions `lines` and `planes` give the geometric cases. -/
structure Test (n : ℕ) (X I U : Type) [MeasurableSpace X] [MeasurableSpace U] where
  μ : Measure X
  ν : Measure U
  ok : X → I → Prop
  dom : Set U
  atPoint : X → I → U → E n

variable {X I U : Type} [MeasurableSpace X] [MeasurableSpace U]

def Test.hit (T : Test n X I U) (s : Set (E n)) (x : X) (i : I) :=
  T.ν {u | u ∈ T.dom ∧ T.atPoint x i u ∈ s}

def inside (G : Set (E n)) (δ : ℝ) := {x | Metric.ball x δ ⊆ G}

def SingleScale (d : ℕ) (T : Test n X I U) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (δ : ℝ), 0 < δ → δ < 1/2 →
    ∀ G : Set (E n), IsOpen G → volume G < ⊤ →
    ∃ F : X → ℝ≥0∞, Measurable F ∧
      (∀ x i, T.ok x i → T.hit (inside G δ) x i ≤ F x) ∧
      (∫⁻ x, F x ^ (d+1) ∂T.μ) ≤ C * ENNReal.ofReal (Real.log (2 / δ)) ^ d * volume G

def CoverEstimate (d : ℕ) (T : Test n X I U) : Prop :=
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ h, Gauge h → ∀ D : Set ℝ, D ⊆ menu →
    series n d h D < ⊤ → ∀ (s : Set (E n)) (t : ℕ → Set (E n)), validCover D s t →
      cost h t < ⊤ → ∃ F : X → ℝ≥0∞, Measurable F ∧
        (∀ x i, T.ok x i → T.hit s x i ≤ F x) ∧
        (∫⁻ x, F x ^ (d+1) ∂T.μ) ≤ C * series n d h D ^ d * cost h t

def lines (d : ℕ) : Test (d+1) (E (d+1)) (E (d+1)) ℝ where
  μ := surface (d+1)
  ν := volume
  ok := fun ω _ => ‖ω‖ = 1
  dom := Icc (-(1/2:ℝ)) (1/2)
  atPoint := fun ω x t => x + t • ω

def planes (k d : ℕ) (R : ℝ) : Test (d+k) (E (d+k)) (E k →ₗᵢ[ℝ] E (d+k)) (E k) where
  μ := volume
  ν := volume
  ok := fun _ _ => True
  dom := Metric.ball 0 R
  atPoint := fun x L u => x + L u

/-- A stronger global form of Lemma 2.1 including the origin in the u integral. -/
def graphMax (M R δ : ℝ) (G : Set (E k × E d)) (x : E k × E d) : ℝ≥0∞ :=
  ⨆ A : E k →L[ℝ] E d, ⨆ _ : ‖A‖ ≤ M,
    ∫⁻ u in Metric.ball (0 : E k) R,
      (∫⁻ z in Metric.ball (0 : E d) δ,
        G.indicator (fun _ => (1 : ℝ≥0∞)) (x.1 + u, x.2 + A u + z)) /
        volume (Metric.ball (0 : E d) δ)

def GraphEstimate (k d : ℕ) : Prop :=
  ∀ M R : ℝ, 0 < M → 0 < R →
  ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∀ G : Set (E k × E d), IsOpen G → volume G < ⊤ →
    Measurable (graphMax M R δ G) ∧
    (∫⁻ x, graphMax M R δ G x ^ (d+1)) ≤
      C * ENNReal.ofReal (Real.log (2 / δ)) ^ d * volume G

end Gauges
