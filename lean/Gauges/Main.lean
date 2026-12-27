-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Statements
public import Gauges.Lower
public import Gauges.NikConstruction
public import Gauges.KakConstruction
public import Gauges.Tails
public import Gauges.Sweep

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {k d : ℕ}

/-- The divergent Nikodym branch for a gauge in positive dimension and codimension. -/
theorem punctured_example (hk : 0 < k) (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+k) d h menu = ⊤) :
    ∃ s : Set (E (d+k)), (∃ t : ℕ → Set (E (d+k)), (∀ i, IsClosed (t i)) ∧ s = ⋃ i, t i) ∧
      haus h s = 0 ∧ volume s = 0 ∧ Punctured k s :=
  simultaneous_nik hk hd (sweep hk hd) (digit_facts d) (divergent_tails (by omega) hd) hh hs

/-- The divergent Kakeya branch for a gauge in dimension d+1, d positive. -/
theorem compact_example (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+1) d h menu = ⊤) :
    ∃ s : Set (E (d+1)), Kak s ∧ haus h s = 0 :=
  simultaneous_kak hd (sweep one_pos hd) (digit_facts d) (divergent_tails (by omega) hd) hh hs

theorem main_nik (hk : 0 < k) (hd : 0 < d) (hK : Lewko d) : MainNik k d :=
  fun _ hh => ⟨fun hs _ hσ => nik_null hk hd hK hh hs hσ, punctured_example hk hd hh⟩

theorem main_kak (hd : 0 < d) (hK : Lewko d) : MainKak d :=
  fun _ hh => ⟨fun hs _ hσ => kak_null hd hK hh hs hσ, compact_example hd hh⟩

/-- The finite-cover upper bounds require no maximal inequality. -/
theorem upper_costs (d : ℕ) (hd : 0 < d) :
    (∀ k : ℕ, 0 < k → Upper (n:=d+k) (Nik k) d) ∧ Upper (n:=d+1) Kak d :=
  ⟨fun _ hk => nik_upper hk hd (sweep hk hd) (digit_facts d),
    kak_upper hd (sweep one_pos hd) (digit_facts d)⟩

theorem finite_nik (hk : 0 < k) (hd : 0 < d) (hK : Lewko d) : FiniteNik k d :=
  comparison_of_bounds (by omega) hd _ (nik_lower hk hd hK)
    (nik_upper hk hd (sweep hk hd) (digit_facts d))

theorem finite_kak (hd : 0 < d) (hK : Lewko d) : FiniteKak d :=
  comparison_of_bounds (by omega) hd _ (kak_lower hd hK)
    (kak_upper hd (sweep one_pos hd) (digit_facts d))

/-- Theorem 1.1 for every positive codimension, assuming the sharp maximal inequality
in dimension one more than the codimension. -/
theorem theorem_one : TheoremOne :=
  fun _ hd hK => ⟨fun _ hk => main_nik hk hd hK, main_kak hd hK⟩

/-- Theorem 1.2 for every positive codimension, with the same analytic hypothesis. -/
theorem theorem_two : TheoremTwo :=
  fun _ hd hK => ⟨fun _ hk => finite_nik hk hd hK, finite_kak hd hK⟩

end Gauges
