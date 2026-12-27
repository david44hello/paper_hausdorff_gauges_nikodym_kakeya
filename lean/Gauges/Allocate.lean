-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

/-- On a finite set of bands one can choose the radii simultaneously, even when
some of the suprema are infinite. Invalid choices contribute zero. -/
private theorem allocate_radii {n d : ℕ} {h : ℝ → ℝ} {D : Set ℝ} {H : ℝ}
    (hw : ∀ j, ∀ x ∈ D ∩ band j, 0 ≤ weight n d h j x)
    (hs : ENNReal.ofReal H < series n d h D) :
    ∃ (s : Finset ℕ) (r : ℕ → ℝ), (∀ j ∈ s, r j ∈ D ∩ band j) ∧
      H < ∑ j ∈ s, weight n d h j (r j) := by
  classical
  rw [series, tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  let f (j : ℕ) (x : ℝ) :=
    if x ∈ D ∩ band j then ENNReal.ofReal (weight n d h j x) else 0
  have hup (j : ℕ) : term n d h D j ≤ ⨆ r : ℕ → ℝ, f j (r j) := by
    refine iSup₂_le fun x hx => le_iSup_of_le (fun _ => x) ?_
    simp only [f, ite_eq_left hx, le_refl]
  -- Taking the better of two radii in each band gives a common upper bound.
  have hdir : ∀ u v : ℕ → ℝ, ∃ w : ℕ → ℝ, ∀ j,
      f j (u j) ≤ f j (w j) ∧ f j (v j) ≤ f j (w j) := by
    intro u v
    refine ⟨fun j => if f j (u j) ≤ f j (v j) then v j else u j, fun j => ?_⟩
    dsimp only
    split
    · exact ⟨by assumption, le_rfl⟩
    · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩
  have hlt := ht.trans_le (Finset.sum_le_sum fun j _ => hup j)
  rw [ENNReal.finsetSum_iSup (f := fun j (r : ℕ → ℝ) => f j (r j)) hdir, lt_iSup_iff] at hlt
  obtain ⟨r, hr⟩ := hlt
  let s := t.filter fun j => r j ∈ D ∩ band j
  have hmem (j) (hj : j ∈ s) : r j ∈ D ∩ band j := (Finset.mem_filter.mp hj).2
  refine ⟨s, r, hmem, ?_⟩
  have heq : (∑ j ∈ t, f j (r j)) = ENNReal.ofReal (∑ j ∈ s, weight n d h j (r j)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j hj => hw j _ (hmem j hj))]
    simp only [s, Finset.sum_filter, f]
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp (hr.trans_eq heq)).1

private theorem allocate_index {j k : ℕ} {x : ℝ} (hx : x ∈ band j) (hk : x ≤ edge k) :
    k ≤ j := by
  by_contra! hj
  apply hx.1.not_ge
  exact hk.trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (Nat.succ_le_of_lt hj)))

/-- The first two terms already account for three quarters of the geometric series. -/
private theorem allocate_geometric (s : Finset ℕ) (hs : ∀ j ∈ s, 12 ≤ j) :
    (∑ j ∈ s, 1 / (2 : ℝ)^j) ≤ 1 / 2 := by
  have h₀ : 0 ∉ s := fun h => by have := hs 0 h; omega
  have h₁ : 1 ∉ s := fun h => by have := hs 1 h; omega
  have h := summable_geometric_two.sum_le_tsum (insert 0 (insert 1 s))
    (fun _ _ => pow_nonneg one_half_pos.le _)
  rw [Finset.sum_insert (by simp [h₀]), Finset.sum_insert h₁, pow_zero, pow_one,
    tsum_geometric_two] at h
  simp only [div_pow, one_pow] at h
  linarith

theorem allocate {n d : ℕ} (_hn : 0 < n) (_hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) {N : ℕ} {D : Set ℝ}
    (hD : D ⊆ Ioc 0 (min (edge 12) (edge (N+6))))
    {H : ℝ} (hH : 0 < H) (hs : ENNReal.ofReal H < series n d h D) :
    ∃ (s : Finset ℕ) (r ℓ : ℕ → ℝ), allocation n d h D N H s r ℓ := by
  -- The allocation uses only nonnegativity of the weights, in every dimension.
  have hw (j) (x) (hx : x ∈ D ∩ band j) : 0 ≤ weight n d h j x := by
    have hx₀ := (hD hx.1).1
    have hhx := hh.pos x hx₀
    unfold weight
    positivity
  obtain ⟨s, r, hr, hsum⟩ := allocate_radii hw hs
  have hidx (j) (hj : j ∈ s) : 12 ≤ j ∧ N ≤ j := by
    obtain ⟨hx, hb⟩ := hr j hj
    obtain ⟨h₁, h₂⟩ := le_min_iff.mp (hD hx).2
    exact ⟨allocate_index hb h₁, (Nat.le_add_right N 6).trans (allocate_index hb h₂)⟩
  let w (j : ℕ) := weight n d h j (r j)
  let W := ∑ j ∈ s, w j
  have hW : 0 < W := hH.trans hsum
  let t := s.filter fun j => 1 / (2 : ℝ)^j * W ≤ w j
  have ht : t ⊆ s := Finset.filter_subset _ _
  let V := ∑ j ∈ t, w j
  have hVW : V ≤ W :=
    Finset.sum_le_sum_of_subset_of_nonneg ht (fun j hj _ => hw j _ (hr j hj))
  -- The discarded bands cost at most half of the original weight.
  have hdrop : (∑ j ∈ s \ t, w j) ≤ W / 2 := by
    calc
      _ ≤ (∑ j ∈ s \ t, 1 / (2 : ℝ)^j) * W := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hjs, hjt⟩ := Finset.mem_sdiff.mp hj
        exact le_of_not_ge fun h => hjt (Finset.mem_filter.mpr ⟨hjs, h⟩)
      _ ≤ 1 / 2 * W := mul_le_mul_of_nonneg_right
        (allocate_geometric _ fun j hj => (hidx j (Finset.mem_sdiff.mp hj).1).1) hW.le
      _ = W / 2 := by ring
  have hsplit : (∑ j ∈ s \ t, w j) + V = W := Finset.sum_sdiff ht
  have hV : H / 2 ≤ V := by
    change H < W at hsum
    linarith
  have hV₀ : 0 < V := lt_of_lt_of_le (half_pos hH) hV
  refine ⟨t, r, fun j => w j / V, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hV₀.ne'
  · intro j hj
    obtain ⟨hjs, hjw⟩ := Finset.mem_filter.mp hj
    obtain ⟨h₁, h₂⟩ := hidx j hjs
    refine ⟨h₁, h₂, hr j hjs, (le_div_iff₀ hV₀).mpr ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left hVW (by positivity)).trans hjw
    · rw [← mul_div_assoc, div_le_iff₀ hV₀, mul_comm (H / 2)]
      exact mul_le_mul_of_nonneg_left hV (hw j _ (hr j hjs))

end Gauges
