-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

theorem greedy {a : ℕ → ℝ} (ha : Summable a) (hp : ∀ i, 0 ≤ a i)
    (ht : ∀ i, a i ≤ ∑' j : ℕ, a (i+1+j)) (x : ℝ) (hx : |x| ≤ ∑' i, a i) :
    ∃ e : ℕ → Bool, (∑' i, sgn (e i) * a i) = x := by
  classical
  let bit : ℝ → Bool := fun y => decide (0 ≤ y)
  let r : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) x (fun n rn => rn - sgn (bit rn) * a n)
  let e : ℕ → Bool := fun n => bit (r n)
  have hr0 : r 0 = x := rfl
  have hr_succ : ∀ n, r (n + 1) = r n - sgn (e n) * a n := fun _ => rfl
  have he_pos : ∀ n, 0 ≤ r n → sgn (e n) = 1 := by
    intro n h
    simp [e, bit, sgn, decide_eq_true h]
  have he_neg : ∀ n, ¬ 0 ≤ r n → sgn (e n) = -1 := by
    intro n h
    simp [e, bit, sgn, decide_eq_false h]
  have hsgn_abs : ∀ b : Bool, |sgn b| = 1 := by
    intro b
    cases b <;> simp [sgn]
  have hsum_eq : ∀ n, ∑ i ∈ Finset.range n, sgn (e i) * a i = x - r n := by
    intro n
    induction n with
    | zero =>
      simp [hr0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hr_succ]
      ring
  have htail : ∀ n, ∑' j : ℕ, a (n + j) = (∑' i, a i) - ∑ i ∈ Finset.range n, a i := by
    intro n
    have h := ha.sum_add_tsum_nat_add n
    have hcomm : (∑' j : ℕ, a (n + j)) = ∑' j : ℕ, a (j + n) := by
      congr 1
      ext j
      rw [Nat.add_comm]
    linarith
  have hsplit : ∀ n, ∑' j : ℕ, a (n + j) = a n + ∑' j : ℕ, a (n + 1 + j) := by
    intro n
    rw [htail n, htail (n + 1), Finset.sum_range_succ]
    ring
  have hbound : ∀ n, |r n| ≤ ∑' j : ℕ, a (n + j) := by
    intro n
    induction n with
    | zero =>
      simpa [hr0] using hx
    | succ n ih =>
      rw [hsplit n] at ih
      rcases abs_le.mp ih with ⟨ih1, ih2⟩
      have htn := ht n
      rw [hr_succ]
      by_cases h0 : 0 ≤ r n
      · rw [he_pos n h0, one_mul, abs_le]
        exact ⟨by linarith, by linarith⟩
      · have h0' : r n < 0 := not_le.mp h0
        rw [he_neg n h0, abs_le]
        exact ⟨by linarith, by linarith⟩
  have htendsto_tail : Tendsto (fun n => ∑' j : ℕ, a (n + j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 (∑' i, a i)) :=
      ha.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun n => (∑' i, a i) - ∑ i ∈ Finset.range n, a i) atTop
        (𝓝 ((∑' i, a i) - ∑' i, a i)) :=
      tendsto_const_nhds.sub h1
    rw [sub_self] at h2
    exact h2.congr (fun n => (htail n).symm)
  have htendsto_r : Tendsto r atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) htendsto_tail
  have htendsto_sum : Tendsto (fun n => ∑ i ∈ Finset.range n, sgn (e i) * a i) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n => x - r n) atTop (𝓝 (x - 0)) :=
      tendsto_const_nhds.sub htendsto_r
    rw [sub_zero] at h1
    exact h1.congr (fun n => (hsum_eq n).symm)
  have hnorm : Summable (fun i => ‖sgn (e i) * a i‖) := by
    have h_eq : (fun i => ‖sgn (e i) * a i‖) = a := by
      ext i
      rw [Real.norm_eq_abs, abs_mul, hsgn_abs, abs_of_nonneg (hp i), one_mul]
    rw [h_eq]
    exact ha
  have hs : Summable (fun i => sgn (e i) * a i) := hnorm.of_norm
  exact ⟨e, tendsto_nhds_unique hs.hasSum.tendsto_sum_nat htendsto_sum⟩

end Gauges
