-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

/-- For j ≥ 12, the digit window [2m,4m) is disjoint from its successor. -/
def depth (j : ℕ) : ℕ := 2^(j-3)
def allocation (n d : ℕ) (h : ℝ → ℝ) (D : Set ℝ) (N : ℕ) (H : ℝ)
    (s : Finset ℕ) (r ℓ : ℕ → ℝ) : Prop :=
  (∑ j ∈ s, ℓ j) = 1 ∧
  ∀ j ∈ s, 12 ≤ j ∧ N ≤ j ∧ r j ∈ D ∩ band j ∧
    1 / (2:ℝ)^j ≤ ℓ j ∧ H / 2 * ℓ j ≤ weight n d h j (r j)

def focus (t : ℕ → ℝ) (inc : Bool) (m : ℕ) (p L : ℝ) : Prop :=
  ∀ q : ℕ, q < 2*m →
    t (2*m+q) = if inc then p + L * ((min q m : ℕ) : ℝ) / m
      else p + L - L * ((min q m : ℕ) : ℝ) / m

def prefixTail (t : ℕ → ℝ) (x : ℝ) (l : ℕ) :=
  ∑' q : ℕ, (1/2 : ℝ)^(l+q+1) * |x-t (l+q)|

def concentrated (t : ℕ → ℝ) (m : ℕ) (p L A : ℝ) : Prop :=
  ∀ x ∈ Icc p (p+L), ∃ l : ℕ, 2*m ≤ l ∧ l ≤ 3*m ∧
    prefixTail t x l ≤ A * (1/2:ℝ)^l

def cellBox {k : ℕ} (i : Fin k) (p L R : ℝ) := box i p (p+L) R

/-- Uniform estimate for one digit window. -/
def OneBlock (k d : ℕ) : Prop :=
  ∀ (i : Fin k) (a b R : ℝ), a < b → 0 < R → ∀ K : ℝ≥0,
    ∃ C : ℝ, 0 < C ∧ ∀ Φ : E k × E d → E (d+k), LipschitzWith K Φ →
      ∀ (h : ℝ → ℝ), Gauge h → ∀ (j : ℕ), 12 ≤ j →
      ∀ r ∈ band j, ∀ (p ℓ : ℝ), a ≤ p → p + (b-a)*ℓ ≤ b → 1/(2:ℝ)^j ≤ ℓ →
      ∀ t : ℕ → ℝ, InInterval a b t →
        concentrated t (depth j) p ((b-a)*ℓ) (16*(b-a)*ℓ/(depth j)) →
        FinCover h {r} (family Φ (cellBox i p ((b-a)*ℓ) R) i t)
          (C * ℓ^(d+1) * h r / (((2:ℝ)^j)^d * r^(d+k)))

end Gauges
