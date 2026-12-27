-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

def FiniteNik (k d : ℕ) : Prop :=
  Comparison (n:=d+k) (Nik k) d
def FiniteKak (d : ℕ) : Prop :=
  Comparison (n:=d+1) Kak d

/-- Theorem 1.2, including arbitrary covering sets in the lower bound. -/
def TheoremTwo : Prop :=
  ∀ d : ℕ, 0 < d → Lewko d → (∀ k : ℕ, 0 < k → FiniteNik k d) ∧ FiniteKak d

end Gauges
