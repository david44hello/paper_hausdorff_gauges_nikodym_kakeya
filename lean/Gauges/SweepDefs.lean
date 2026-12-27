-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

abbrev Digits (d : ℕ) := ℕ → Fin d → Bool

variable {k d n : ℕ}

def sgn (e : Bool) : ℝ := if e then 1 else -1

def evalDigit (b : ℕ → ℝ) (ε : Digits d) (t : ℝ) : E d :=
  WithLp.toLp 2 fun i => ∑' l : ℕ, (1/2 : ℝ)^(l+1) * sgn (ε l i) * (t - b l)

def slope (ε : Digits d) : E d :=
  WithLp.toLp 2 fun i => ∑' l : ℕ, (1/2 : ℝ)^(l+1) * sgn (ε l i)

def box (i : Fin k) (a b R : ℝ) : Set (E k) :=
  {u | u i ∈ Icc a b ∧ ∀ j, j ≠ i → |u j| ≤ R}

def Ordered (inc : Bool) (b : ℕ → ℝ) := if inc then Monotone b else Antitone b

def InInterval (a b : ℝ) (t : ℕ → ℝ) : Prop := ∀ l, t l ∈ Icc a b

def family (Φ : E k × E d → E n) (U : Set (E k)) (i : Fin k) (b : ℕ → ℝ) :=
  {x | ∃ u ∈ U, ∃ ε : Digits d, x = Φ (u, evalDigit b ε (u i))}

/-- The focused entries alone suffice. This allows disjoint blocks for one compact example. -/
def Sweep (k d : ℕ) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧
  ∀ (i : Fin k) (a b R : ℝ), a < b → 0 < R → ∀ K : ℝ≥0,
  ∃ C : ℝ, 0 < C ∧
    ∀ Φ : E k × E d → E (d+k), LipschitzWith K Φ →
    ∀ (inc : Bool) (N : ℕ) (h : ℝ → ℝ), Gauge h → ∀ D : Set ℝ,
    D ⊆ Ioc 0 (min r₀ (edge (N+6))) →
    ∀ H : ℝ, 0 < H → ENNReal.ofReal H < series (d+k) d h D →
    ∃ (t : ℕ → ℝ) (M : ℕ), InInterval a b t ∧ Ordered inc t ∧ N < M ∧
      ∀ t' : ℕ → ℝ, InInterval a b t' → (∀ l, N ≤ l → l < M → t' l = t l) →
        FinCover h D (family Φ (box i a b R) i t') (C / H^d)

def DigitFacts (d : ℕ) : Prop :=
  (∀ v : E d, (∀ i, |v i| ≤ 1) → ∃ ε : Digits d, slope ε = v) ∧
  (∀ ε : Digits d, ∀ i, |slope ε i| ≤ 1) ∧
  ∀ (a b : ℝ) (t : ℕ → ℝ), InInterval a b t →
    (Continuous (fun p : Digits d × ℝ => evalDigit t p.1 p.2)) ∧
    (∀ (ε : Digits d) (x y : ℝ), evalDigit t ε y = evalDigit t ε x + (y-x) • slope ε) ∧
    (∀ (ε : Digits d) (x : ℝ), x ∈ Icc a b → ∀ i, |evalDigit t ε x i| ≤ b-a) ∧
    (∀ (inc : Bool), Ordered inc t → ∀ (s ρ : ℝ), 0 < ρ →
      (if inc then s+ρ ≤ a else b+ρ ≤ s) →
      ∀ v : E d, (∀ i, |v i| ≤ ρ) → ∃ ε : Digits d, evalDigit t ε s = v)

def DivergentTails (n d : ℕ) : Prop :=
  ∀ h, Gauge h → series n d h menu = ⊤ →
    ∃ g, Gauge g ∧ (∀ r : ℝ, 0 ≤ r → h r ≤ g r ∧ r^n ≤ g r) ∧
      ∀ r : ℝ, 0 < r → series n d g (Ioc 0 r) = ⊤

end Gauges
