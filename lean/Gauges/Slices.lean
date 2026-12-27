-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Tests

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {k d : ℕ}

def window (V δ : ℝ) (B : Set (E d × ℝ)) (y : E d) : ℝ≥0∞ :=
  ⨆ v : E d, ⨆ _ : ‖v‖ ≤ V, ∫⁻ t in Icc (1:ℝ) 2,
    (∫⁻ z in Metric.ball (0 : E d) δ, B.indicator (fun _ => (1:ℝ≥0∞)) (y + t • v + z,t)) /
      volume (Metric.ball (0 : E d) δ)

def WindowBound (d : ℕ) : Prop :=
  ∀ V : ℝ, 0 < V → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∀ B : Set (E d × ℝ), IsOpen B →
    (∫⁻ y, window V δ B y ^ (d+1)) ≤
      C * ENNReal.ofReal (Real.log (2 / δ)) ^ d * volume B

def slice (G : Set (E k × E d)) (s w : E k) : Set (E d × ℝ) :=
  {p | p.2 ∈ Ioo (0:ℝ) 3 ∧ (s + p.2 • w,p.1) ∈ G}

def rays (G : Set (E k × E d)) (V δ : ℝ) (x : E k × E d) (w : E k) :=
  window V δ (slice G x.1 w) x.2

def LocalWindow (d : ℕ) : Prop :=
  ∀ V : ℝ, 0 < V → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ < 1/2 →
    ∀ B : Set (E d × ℝ), IsOpen B →
    (∫⁻ y in Metric.closedBall 0 1, window V δ B y ^ (d+1)) ≤
      C * ENNReal.ofReal (Real.log (2 / δ)) ^ d *
        volume (B ∩ (Metric.closedBall 0 (2+2*V) ×ˢ (univ : Set ℝ)))

end Gauges
