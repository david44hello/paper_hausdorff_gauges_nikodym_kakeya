-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private theorem focus_pow_lower {m : ℕ} (hm : 16 ≤ m) :
    8 * (m : ℝ) * m ≤ (2 : ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hm' : (16 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Nat.cast_succ, pow_succ]
    nlinarith [sq_nonneg ((m : ℝ) - 16)]

private theorem focus_tail_scale {j : ℕ} (hj : 12 ≤ j) {ℓ : ℝ} (hl : 1/(2:ℝ)^j ≤ ℓ) :
    (1/2:ℝ)^(depth j) ≤ ℓ / depth j := by
  have hm : 16 ≤ depth j := by
    calc
      16 = (2:ℕ)^4 := by norm_num
      _ ≤ 2^(j-3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : 0 < depth j := by omega
  have heq : (2:ℝ)^j = 8 * depth j := by
    unfold depth
    push_cast
    calc
      (2:ℝ)^j = 2^(3 + (j-3)) := by rw [show 3 + (j-3) = j by omega]
      _ = _ := by rw [pow_add]; norm_num
  refine le_trans ?_ (div_le_div_of_nonneg_right hl (Nat.cast_nonneg (depth j)))
  rw [one_div_pow, div_div, heq]
  exact one_div_le_one_div_of_le (by positivity) (focus_pow_lower hm)

-- Measure the distance from the initial end of the grid, in either orientation.
private theorem focus_start {m : ℕ} (hm : 0 < m) {p L x : ℝ} (hL : 0 < L)
    (hx : x ∈ Icc p (p+L)) {t : ℕ → ℝ} {inc : Bool} (hf : focus t inc m p L) :
    ∃ l : ℕ, 2*m ≤ l ∧ l ≤ 3*m ∧
      ∀ i : ℕ, i < m → |x - t (l+i)| ≤ ((i:ℝ)+1) * (L/m) := by
  let y := if inc then x - p else p + L - x
  have hy : y ∈ Icc 0 L := by
    obtain ⟨h₁, h₂⟩ := hx
    unfold y
    split <;> constructor <;> linarith
  let s := L / m
  have hs : 0 < s := by unfold s; positivity
  let q := ⌊y/s⌋₊
  have hq : q ≤ m := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ hs, mul_comm, show s * m = L from div_mul_cancel₀ _ (by positivity)]
    exact hy.2
  have hlo : (q:ℝ) * s ≤ y := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hy.1 hs.le))
  have hhi : y < ((q:ℝ)+1) * s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)
  refine ⟨2*m+q, by omega, by omega, ?_⟩
  intro i hi
  calc
    _ = |y - (min (q+i) m : ℕ) * s| := by
      rw [Nat.add_assoc, hf (q+i) (by omega)]
      cases inc <;> simp only [y, s, Bool.false_eq_true, ↓reduceIte]
      · rw [← abs_neg (x - _)]
        congr 1
        ring
      · congr 1
        ring
    _ ≤ ((i:ℝ)+1) * s := by
      have hmin : (q:ℝ) ≤ (min (q+i) m : ℕ) := by
        exact_mod_cast (show q ≤ min (q+i) m by omega)
      have hmax : ((min (q+i) m : ℕ) : ℝ) ≤ (q:ℝ) + i := by
        exact_mod_cast min_le_left (q+i) m
      apply abs_le.mpr
      constructor
      · linarith only [hlo, hs, mul_le_mul_of_nonneg_right hmax hs.le]
      · linarith only [hhi, mul_le_mul_of_nonneg_right hmin hs.le,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hs.le]

-- The two terms of g account for the linear error and the unrestricted tail.
private theorem focus_prefix_bound {t : ℕ → ℝ} {x s D : ℝ} {l m : ℕ}
    (hs : 0 ≤ s) (hD : 0 ≤ D)
    (hnear : ∀ i : ℕ, i < m → |x - t (l+i)| ≤ ((i:ℝ)+1)*s)
    (hfar : ∀ i : ℕ, |x - t (l+i)| ≤ D) :
    prefixTail t x l ≤ (2*s + (1/2:ℝ)^m * D) * (1/2:ℝ)^l := by
  let g (i : ℕ) := (1/2:ℝ)^(l+i) * ((i:ℝ)+2) * s + (1/2:ℝ)^(l+max i m) * D
  have hstep (i : ℕ) : (1/2:ℝ)^(l+i+1) * |x - t (l+i)| ≤ g i - g (i+1) := by
    calc
      _ ≤ (1/2:ℝ)^(l+i+1) * (((i:ℝ)+1)*s + if i < m then 0 else D) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split
        · simpa using hnear i ‹i < m›
        · exact (hfar i).trans (le_add_of_nonneg_left (by positivity))
      _ = g i - g (i+1) := by
        unfold g
        rw [Nat.cast_add, Nat.cast_one]
        by_cases hi : i < m
        · rw [ite_eq_left hi, max_eq_right hi.le, max_eq_right (Nat.succ_le_of_lt hi)]
          rw [← Nat.add_assoc, pow_succ]
          ring
        · rw [ite_eq_right hi, max_eq_left (le_of_not_gt hi), max_eq_left (show m ≤ i+1 by omega)]
          rw [← Nat.add_assoc, pow_succ]
          ring
  unfold prefixTail
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) ?_
  intro n
  calc
    _ ≤ ∑ i ∈ Finset.range n, (g i - g (i+1)) := Finset.sum_le_sum fun i _ => hstep i
    _ = g 0 - g n := Finset.sum_range_sub' g n
    _ ≤ g 0 := sub_le_self _ (by unfold g; positivity)
    _ = _ := by
      simp only [g, Nat.cast_zero, zero_add, max_eq_right (Nat.zero_le m), pow_add]
      ring

theorem concentration {j : ℕ} (hj : 12 ≤ j)
    {a b p ℓ : ℝ} (hab : a < b) (ha : a ≤ p) (hb : p + (b-a)*ℓ ≤ b)
    (hl : 1/(2:ℝ)^j ≤ ℓ) {t : ℕ → ℝ} (ht : InInterval a b t)
    {inc : Bool} (hf : focus t inc (depth j) p ((b-a)*ℓ)) :
    concentrated t (depth j) p ((b-a)*ℓ) (16*(b-a)*ℓ/(depth j)) := by
  have hm : 0 < depth j := by unfold depth; positivity
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) hl
  have hD := sub_pos.mpr hab
  intro x hx
  obtain ⟨l, hlo, hhi, hnear⟩ := focus_start hm (mul_pos hD hℓ) hx hf
  have hfar (i : ℕ) : |x - t (l+i)| ≤ b-a := by
    have hi := ht (l+i)
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (hx.2.trans hb) hi.1, sub_le_sub hi.2 (ha.trans hx.1)⟩
  refine ⟨l, hlo, hhi, (focus_prefix_bound (by positivity) hD.le hnear hfar).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ 2 * ((b-a)*ℓ/depth j) + ℓ/depth j * (b-a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (focus_tail_scale hj hl) hD.le)
    _ = 3 * (b-a) * ℓ / depth j := by ring
    _ ≤ 16 * (b-a) * ℓ / depth j := by gcongr; norm_num

end Gauges
