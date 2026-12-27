-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.External.Tubes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {n : ℕ}

def Lower (P : Set (E n) → Prop) (d : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ h, Gauge h → ∀ D : Set ℝ, D.Nonempty → D ⊆ menu →
    ∀ s, P s → ∀ t, validCover D s t → ENNReal.ofReal c * rate n d h D ≤ cost h t

def Comparison (P : Set (E n) → Prop) (d : ℕ) : Prop :=
  ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
    ∀ h, Gauge h → ∀ D : Set ℝ, D.Nonempty → D ⊆ Ioc 0 r₀ →
      (ENNReal.ofReal c * rate n d h D ≤ infCost P h D ∧
       infCost P h D ≤ ENNReal.ofReal C * rate n d h D) ∧
      ∀ s, P s → ∀ t, validCover D s t → ENNReal.ofReal c * rate n d h D ≤ cost h t

end Gauges
