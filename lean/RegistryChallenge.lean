-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- The OAI definitions below are adapted from https://github.com/openai/math under Apache-2.0. See NOTICE.
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff gauges for punctured planes and directed unit segments

The statements below use outer volume. A plane is parameterized in orthonormal
coordinates, so the measure in the parameter space is its ordinary volume.
The ambient dimension is d+k with k and d positive. Each dyadic band is open
on the left and closed on the right. The sharp maximal inequality is the only
named analytic input. Both existence results are also stated without it.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OAI.Analysis.Fourier.Wave
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
end OAI.Analysis.Fourier.Wave
open OAI.Analysis.Fourier.Wave
namespace OAI.Analysis.Fourier.Restriction


def sphereMeasure (n : ℕ) : Measure (Space n) :=
  (volume : Measure (Space n)).toSphere.map Subtype.val

end OAI.Analysis.Fourier.Restriction
namespace OAI.MeasureTheory.Kakeya

def tube {n : ℕ} (δ : ℝ) (ω x : Space n) : Set (Space n) :=
  ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ

def kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (ω : Space n) : ℝ≥0∞ :=
  ⨆ x : Space n,
    (∫⁻ y in tube δ ω x, ‖f y‖ₑ) / volume (tube δ ω x)

end OAI.MeasureTheory.Kakeya
namespace Gauges

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev surface := OAI.Analysis.Fourier.Restriction.sphereMeasure
abbrev maximal {n : ℕ} := @OAI.MeasureTheory.Kakeya.kakeyaMaximal n

/-- Lewko, KakeyaPalomar.sharpMaximalBound (Palomar 2026-11-15-000001 v1),
specialized to dimension d+1, with d positive. -/
def Lewko (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∀ f : E (d+1) → ℂ, MemLp f (d+1 : ℕ) volume →
      MemLp (maximal δ f) (d+1 : ℕ) (surface (d+1)) ∧
      eLpNorm (maximal δ f) (d+1 : ℕ) (surface (d+1)) ≤
        ENNReal.ofReal (C * Real.log (2 / δ) ^
          ((((d+1 : ℕ) : ℝ) - 1) / ((d+1 : ℕ) : ℝ))) *
          eLpNorm f (d+1 : ℕ) volume

/-- A gauge is positive on positive arguments and nondecreasing on [0,∞).
It vanishes at zero and tends to zero from the right. No continuity away from zero is required. -/
structure Gauge (h : ℝ → ℝ) : Prop where
  zero : h 0 = 0
  pos : ∀ r : ℝ, 0 < r → 0 < h r
  mono : MonotoneOn h (Ici 0)
  tendsto : Tendsto h (𝓝[>] 0) (𝓝 0)

def edge (j : ℕ) : ℝ := (1/2 : ℝ) ^ (2^j : ℕ)
def band (j : ℕ) : Set ℝ := Ioc (edge (j+1)) (edge j)
def menu : Set ℝ := Ioc 0 (1/2 : ℝ)
def weight (n d : ℕ) (h : ℝ → ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  (2:ℝ)^j * (r^n / h r) ^ (1 / (d : ℝ))
def term (n d : ℕ) (h : ℝ → ℝ) (D : Set ℝ) (j : ℕ) : ℝ≥0∞ :=
  ⨆ r ∈ D ∩ band j, ENNReal.ofReal (weight n d h j r)
def series (n d : ℕ) (h : ℝ → ℝ) (D : Set ℝ) := ∑' j, term n d h D j
def rate (n d : ℕ) (h : ℝ → ℝ) (D : Set ℝ) := (series n d h D ^ d)⁻¹

variable {n : ℕ}

/-- Carathéodory construction with costs evaluated at diameters. -/
def haus (h : ℝ → ℝ) : Measure (E n) :=
  Measure.mkMetric (fun r => if r = ⊤ then ⊤ else ENNReal.ofReal (h r.toReal))

def SigmaFiniteOn (h : ℝ → ℝ) (s : Set (E n)) : Prop :=
  ∃ t : ℕ → Set (E n), s ⊆ ⋃ i, t i ∧ ∀ i, haus h (t i) < ⊤

def cube (n : ℕ) : Set (E n) := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
def testRadius (n : ℕ) : ℝ := 10 * Real.sqrt n

/-- The normalized compact plane class. Through each point x of the closed unit cube
some k-plane meets the compact set within the open ball of radius 10√n centered at x
in k-volume at least one. The embedding gives orthonormal coordinates on the plane. -/
def Nik (k : ℕ) (s : Set (E n)) : Prop :=
  IsCompact s ∧ ∀ x ∈ cube n, ∃ L : E k →ₗᵢ[ℝ] E n,
    1 ≤ volume {u | x + L u ∈ s ∩ Metric.ball x (testRadius n)}

/-- The compact Kakeya class consists of compact sets containing a unit segment
in every unit direction. -/
def Kak (s : Set (E n)) : Prop :=
  IsCompact s ∧ ∀ ω : E n, ‖ω‖ = 1 → ∃ x : E n,
    ∀ t ∈ Icc (-(1/2:ℝ)) (1/2), x + t • ω ∈ s

def Punctured (k : ℕ) (s : Set (E n)) : Prop :=
  ∀ x : E n, ∃ L : E k →ₗᵢ[ℝ] E n, ∀ u : E k, u ≠ 0 → x + L u ∈ s

def NullPlanes (k : ℕ) (s : Set (E n)) : Prop :=
  ∀ᵐ x ∂(volume : Measure (E n)), ∀ L : E k →ₗᵢ[ℝ] E n,
    volume {u | x + L u ∈ s} = 0

def NullLines (s : Set (E n)) : Prop :=
  ∀ᵐ ω ∂surface n, ∀ x : E n, volume {t : ℝ | x + t • ω ∈ s} = 0

/-- Zero diameters pad a finite list with empty open balls. -/
def ballCost (h : ℝ → ℝ) (D : Set ℝ) (s : Set (E n)) : ℝ≥0∞ :=
  ⨅ (x : ℕ → E n) (r : ℕ → ℝ) (_ : ∀ i, r i ∈ insert 0 D)
    (_ : s ⊆ ⋃ i, Metric.ball (x i) (r i / 2)), ∑' i, ENNReal.ofReal (h (r i))

def validCover (D : Set ℝ) (s : Set (E n)) (t : ℕ → Set (E n)) : Prop :=
  s ⊆ ⋃ i, t i ∧ ∀ i, Bornology.IsBounded (t i) ∧ Metric.diam (t i) ∈ insert 0 D

def cost (h : ℝ → ℝ) (t : ℕ → Set (E n)) :=
  ∑' i, ENNReal.ofReal (h (Metric.diam (t i)))

/-- Infimum of the sums of h over diameters, taken over members of the class
and all countable covers by open balls of diameters in D. Padding by empty
balls costs zero for a gauge. -/
def infCost (P : Set (E n) → Prop) (h : ℝ → ℝ) (D : Set ℝ) :=
  ⨅ s, ⨅ _ : P s, ballCost h D s

/-- A finite open-ball cover with diameters in `D` and a real budget.
`Upper` requires `D` to consist of positive diameters. -/
def FinCover (h : ℝ → ℝ) (D : Set ℝ) (s : Set (E n)) (B : ℝ) : Prop :=
  ∃ (N : ℕ) (x : Fin N → E n) (r : Fin N → ℝ), (∀ i, r i ∈ D) ∧
    (∀ y ∈ s, ∃ i, dist y (x i) < r i / 2) ∧ (∑ i, h (r i)) ≤ B

def Upper (P : Set (E n) → Prop) (d : ℕ) : Prop :=
  ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < C ∧
    ∀ h, Gauge h → ∀ D : Set ℝ, D ⊆ Ioc 0 r₀ →
      ∀ H : ℝ, 0 < H → ENNReal.ofReal H < series n d h D →
        ∃ s, P s ∧ FinCover h D s (C / H^d)

def MainNik (k d : ℕ) : Prop :=
  ∀ h, Gauge h →
    ((series (d+k) d h menu < ⊤ →
      ∀ s : Set (E (d+k)), SigmaFiniteOn h s → NullPlanes k s) ∧
     (series (d+k) d h menu = ⊤ →
      ∃ s : Set (E (d+k)), (∃ t : ℕ → Set (E (d+k)), (∀ i, IsClosed (t i)) ∧ s = ⋃ i, t i) ∧
        haus h s = 0 ∧ volume s = 0 ∧ Punctured k s))

def MainKak (d : ℕ) : Prop :=
  ∀ h, Gauge h →
    ((series (d+1) d h menu < ⊤ →
      ∀ s : Set (E (d+1)), SigmaFiniteOn h s → NullLines s) ∧
     (series (d+1) d h menu = ⊤ →
      ∃ s : Set (E (d+1)), Kak s ∧ haus h s = 0))

/-- Theorem 1.1 for planes and for lines in specified directions. -/
def TheoremOne : Prop :=
  ∀ d : ℕ, 0 < d → Lewko d → (∀ k : ℕ, 0 < k → MainNik k d) ∧ MainKak d

def BoundsAt {m : ℕ} (P : Set (E m) → Prop) (d : ℕ) (r₀ c C : ℝ) : Prop :=
  ∀ h, Gauge h → ∀ D : Set ℝ, D.Nonempty → D ⊆ Ioc 0 r₀ →
    (ENNReal.ofReal c * rate m d h D ≤ infCost P h D ∧
     infCost P h D ≤ ENNReal.ofReal C * rate m d h D) ∧
    ∀ s, P s → ∀ t, validCover D s t → ENNReal.ofReal c * rate m d h D ≤ cost h t

/-- Theorem 1.1. For each d > 0 assume Lewko's bound in dimension d+1.
For k > 0 and a gauge h with convergent series, every set of σ-finite h-Hausdorff
measure has null k-plane sections through almost every base. For k = 1, all lines
in almost every direction have null intersections. Divergence gives the examples below. -/
theorem theorem_one : TheoremOne := by sorry

/-- Theorem 1.1, divergent case. For positive k and d and a gauge with divergent series, a single F-sigma set of zero h-Hausdorff measure and zero Lebesgue volume contains a punctured k-plane through every point. -/
theorem punctured_example {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+k) d h menu = ⊤) :
    ∃ s : Set (E (d+k)), (∃ t : ℕ → Set (E (d+k)), (∀ i, IsClosed (t i)) ∧ s = ⋃ i, t i) ∧
      haus h s = 0 ∧ volume s = 0 ∧ Punctured k s := by sorry

/-- Theorem 1.1, divergent case for k = 1. For d > 0 and a gauge with divergent series a compact set of zero h-Hausdorff measure contains a unit segment in each direction. -/
theorem compact_example {d : ℕ} (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+1) d h menu = ⊤) :
    ∃ s : Set (E (d+1)), Kak s ∧ haus h s = 0 := by sorry

/-- Theorem 1.2. For k,d > 0 with k+d = n assume Lewko's bound in dimension d+1.
For every gauge h and nonempty set D of sufficiently small positive diameters,
the infimum over the normalized compact plane class, and also over the compact Kakeya
class when k = 1, is comparable to the inverse d-th power of the sum. The constants
depend only on n. The lower bound also holds for countable covers by bounded sets
whose diameters lie in D or equal zero. -/
theorem dimension_constants (n : ℕ) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      (∀ d k : ℕ, d+k = n → 0 < d → 0 < k → Lewko d →
        BoundsAt (m:=d+k) (Nik k) d r₀ c C) ∧
      (∀ d : ℕ, d+1 = n → 0 < d → Lewko d →
        BoundsAt (m:=d+1) Kak d r₀ c C) := by sorry

/-- Theorem 1.2, upper bounds. For k,d > 0, a gauge h, a set D of sufficiently
small positive diameters, and 0 < H < S(D), some member of the normalized plane
class has a finite open-ball cover with diameters in D and cost at most C/H^d.
The same holds for the compact Kakeya class when k = 1. The constants depend only
on the dimensions. There is no maximal inequality hypothesis. -/
theorem upper_costs (d : ℕ) (hd : 0 < d) :
    (∀ k : ℕ, 0 < k → Upper (n:=d+k) (Nik k) d) ∧ Upper (n:=d+1) Kak d := by sorry

end Gauges
