-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private lemma placement_depth_pos (j : ℕ) : 0 < depth j := by
  unfold depth
  positivity

private lemma placement_separation {i j : ℕ} (hi : 12 ≤ i) (hij : i < j) :
    4 * depth i ≤ 2 * depth j := by
  have h : 2 ^ (i - 3 + 1) ≤ (2 : ℕ) ^ (j - 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h
  unfold depth
  omega

private def placementStart (s : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ s, if i < j then w i else 0

-- Inserting a new largest index preserves all old starts, and its own
-- interval starts at the old total.
private lemma placement_cover (s : Finset ℕ) (w : ℕ → ℝ) (hne : s.Nonempty)
    {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ ∑ i ∈ s, w i) :
    ∃ j ∈ s, x ∈ Icc (placementStart s w j) (placementStart s w j + w j) := by
  induction s using Finset.induction_on_max with
  | empty => simp at hne
  | insert j s hlt ih =>
    have hj : j ∉ s := fun h => (lt_irrefl j) (hlt j h)
    rw [Finset.sum_insert hj] at hx
    by_cases h : (∑ i ∈ s, w i) ≤ x
    · have hstart : placementStart (insert j s) w j = ∑ i ∈ s, w i := by
        unfold placementStart
        rw [Finset.sum_insert hj, ite_eq_right (lt_irrefl j), zero_add]
        exact Finset.sum_congr rfl fun i hi => ite_eq_left (hlt i hi)
      refine ⟨j, Finset.mem_insert_self .., ?_⟩
      rw [hstart, add_comm]
      exact ⟨h, hx⟩
    · have hs : s.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at h
        exact h hx₀
      obtain ⟨i, hi, hxi⟩ := ih hs (not_le.mp h).le
      refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
      simpa only [placementStart, Finset.sum_insert hj, ite_eq_right (hlt i hi).not_gt, zero_add]
        using hxi

private def placementRamp (i n : ℕ) : ℝ :=
  (min (n - 2 * depth i) (depth i) : ℕ) / (depth i : ℝ)

private def placementPath (s : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ s, w i * placementRamp i n

private lemma placement_path_mono {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) : Monotone (placementPath s w) := by
  intro n n' hnn'
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  unfold placementRamp
  gcongr

private lemma placement_path_mem {s : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (n : ℕ) :
    placementPath s w n ∈ Icc 0 (∑ i ∈ s, w i) := by
  constructor
  · apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (hw i hi) (by unfold placementRamp; positivity)
  · apply Finset.sum_le_sum
    intro i hi
    apply mul_le_of_le_one_right (hw i hi)
    have hd : (0 : ℝ) < depth i := by exact_mod_cast placement_depth_pos i
    apply (div_le_one hd).2
    exact_mod_cast min_le_right (n - 2 * depth i) (depth i)

-- On the j-th window all earlier ramps are 1 and all later ones are 0.
private lemma placement_path_window {s : Finset ℕ} (w : ℕ → ℝ)
    (hs : ∀ i ∈ s, 12 ≤ i) {j : ℕ} (hj : j ∈ s) {q : ℕ} (hq : q < 2 * depth j) :
    placementPath s w (2 * depth j + q) =
      placementStart s w j + w j * ((min q (depth j) : ℕ) : ℝ) / depth j := by
  let v := w j * ((min q (depth j) : ℕ) : ℝ) / depth j
  have hsingle : (∑ i ∈ s, if i = j then v else 0) = v := by simp [hj]
  change _ = placementStart s w j + v
  rw [← hsingle, placementStart, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hsep := placement_separation (hs i hi) hij
    have ht : depth i ≤ 2 * depth j + q - 2 * depth i := by omega
    have hd : (depth i : ℝ) ≠ 0 := by exact_mod_cast (placement_depth_pos i).ne'
    simp [placementRamp, min_eq_right ht, hd, hij, hij.ne]
  · simp [placementRamp, v, mul_div_assoc]
  · have hsep := placement_separation (hs j hj) hji
    have ht : 2 * depth j + q - 2 * depth i = 0 := by omega
    simp [placementRamp, ht, hji.not_gt, hji.ne']

theorem place {N : ℕ} {s : Finset ℕ} {ℓ : ℕ → ℝ}
    (hsum : (∑ j ∈ s, ℓ j) = 1) (hp : ∀ j ∈ s, 12 ≤ j ∧ N ≤ j ∧ 0 < ℓ j)
    {a b : ℝ} (hab : a < b) (inc : Bool) :
    ∃ (p : ℕ → ℝ) (t : ℕ → ℝ) (M : ℕ),
      InInterval a b t ∧ Ordered inc t ∧ N < M ∧
      (∀ j ∈ s, a ≤ p j ∧ p j + (b-a)*ℓ j ≤ b ∧
        N ≤ 2*depth j ∧ 4*depth j ≤ M ∧ focus t inc (depth j) (p j) ((b-a)*ℓ j)) ∧
      ∀ x ∈ Icc a b, ∃ j ∈ s, x ∈ Icc (p j) (p j + (b-a)*ℓ j) := by
  have hne : s.Nonempty := by
    by_contra h
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hsum
  let w (j : ℕ) := (b - a) * ℓ j
  have hw : ∀ j ∈ s, 0 ≤ w j :=
    fun j hj => mul_nonneg (sub_nonneg.mpr hab.le) (hp j hj).2.2.le
  have htotal : (∑ j ∈ s, w j) = b - a := by
    unfold w
    rw [← Finset.mul_sum, hsum, mul_one]
  have hpath (n : ℕ) : placementPath s w n ∈ Icc 0 (b - a) :=
    htotal ▸ placement_path_mem hw n
  have hmono := placement_path_mono hw
  have hwindow {j : ℕ} (hj : j ∈ s) {q : ℕ} (hq : q < 2 * depth j) :=
    placement_path_window w (fun i hi => (hp i hi).1) hj hq
  have hbounds (j : ℕ) (hj : j ∈ s) :
      0 ≤ placementStart s w j ∧ placementStart s w j + w j ≤ b - a := by
    have hd := placement_depth_pos j
    have hd' : (depth j : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hlo := (hpath (2 * depth j + 0)).1
    have hhi := (hpath (2 * depth j + depth j)).2
    rw [hwindow hj (q := 0) (by omega)] at hlo
    rw [hwindow hj (q := depth j) (by omega)] at hhi
    simpa [mul_div_assoc, hd'] using And.intro hlo hhi
  let M := max (N + 1) (s.sup fun j => 4 * depth j)
  have hM : N < M := (Nat.lt_succ_self N).trans_le (le_max_left ..)
  -- Reflect both the path and its intervals for the decreasing order.
  refine ⟨fun j => if inc then a + placementStart s w j else b - placementStart s w j - w j,
    fun n => if inc then a + placementPath s w n else b - placementPath s w n,
    M, ?_, ?_, hM, ?_, ?_⟩
  · intro n
    obtain ⟨hlo, hhi⟩ := hpath n
    split <;> constructor <;> linarith only [hlo, hhi]
  · cases inc
    · exact fun _ _ h => sub_le_sub_left (hmono h) b
    · exact fun _ _ h => add_le_add_right (hmono h) a
  · intro j hj
    obtain ⟨hlo, hhi⟩ := hbounds j hj
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · split <;> linarith only [hlo, hhi]
    · change _ + w j ≤ b
      split <;> linarith only [hlo, hhi]
    · have hjN := (hp j hj).2.1
      have hj12 := (hp j hj).1
      have hpow : j - 3 < 2 ^ (j - 3) := Nat.lt_two_pow_self
      unfold depth
      omega
    · exact le_trans (Finset.le_sup (f := fun i => 4 * depth i) hj) (le_max_right ..)
    · intro q hq
      simp only [hwindow hj hq]
      cases inc <;> simp [w] <;> ring
  · rintro x ⟨hax, hxb⟩
    obtain ⟨j, hj, hlo, hhi⟩ := placement_cover s w hne
      (x := if inc then x - a else b - x)
      (by split <;> linarith only [hax, hxb])
      (by rw [htotal]; split <;> linarith only [hax, hxb])
    refine ⟨j, hj, ?_⟩
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, w] at hlo hhi ⊢ <;>
      constructor <;> linarith only [hlo, hhi]

end Gauges
