-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Blocks

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

-- Rounding down from the left endpoint keeps even the last point in the interval.
private theorem grid_interval (a w δ : ℝ) (hw : 0 ≤ w) (hδ : 0 < δ) :
    ∃ f : Fin (⌊w / δ⌋₊ + 1) → ℝ,
      (∀ m, f m ∈ Icc a (a + w)) ∧
      ∀ u ∈ Icc a (a + w), ∃ m, dist u (f m) ≤ δ := by
  refine ⟨fun m => a + (m.val : ℝ) * δ, ?_, ?_⟩
  · intro m
    have hm : (m.val : ℝ) ≤ ⌊w / δ⌋₊ := by
      exact_mod_cast Nat.le_of_lt_succ m.isLt
    exact ⟨le_add_of_nonneg_right (by positivity), add_le_add_right
      ((le_div_iff₀ hδ).mp (hm.trans (Nat.floor_le (div_nonneg hw hδ.le)))) _⟩
  · rintro u ⟨hu, hu'⟩
    have hlo : 0 ≤ u - a := sub_nonneg.mpr hu
    have hhi : u - a ≤ w := by linarith
    refine ⟨⟨⌊(u - a) / δ⌋₊, Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hhi hδ.le))⟩, ?_⟩
    have h₁ := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg hlo hδ.le))
    have h₂ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one ((u - a) / δ))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

private theorem grid_dist {k : ℕ} (u v : E k) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j, dist (u j) (v j) ≤ δ) : dist u v ≤ δ * (k + 1 : ℝ) := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), EuclideanSpace.dist_sq_eq]
  calc
    _ ≤ ∑ _j : Fin k, δ ^ 2 :=
      Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (h j) 2
    _ = δ ^ 2 * k := by simp [mul_comm]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (sq_nonneg _)

-- The scale s j absorbs the extra endpoint in the count along coordinate j.
private theorem rectangular_grid {k : ℕ} (a w s : Fin k → ℝ) (M r : ℝ)
    (hr : 0 < r) (hw : ∀ j, 0 ≤ w j) (hs : ∀ j, r ≤ s j) (hM : ∀ j, w j ≤ M * s j) :
    ∃ S : Finset (E k), (S.card : ℝ) ≤ (M * (k + 1) + 1) ^ k * (∏ j, s j) / r ^ k ∧
      (∀ x ∈ S, ∀ j, x j ∈ Icc (a j) (a j + w j)) ∧
      ∀ u : E k, (∀ j, u j ∈ Icc (a j) (a j + w j)) → ∃ x ∈ S, dist u x ≤ r := by
  classical
  let δ : ℝ := r / (k + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  let N (j : Fin k) := ⌊w j / δ⌋₊ + 1
  choose f hf hcover using fun j => grid_interval (a j) (w j) δ (hw j) hδ
  let point (m : ∀ j, Fin (N j)) : E k := WithLp.toLp 2 fun j => f j (m j)
  refine ⟨Finset.univ.image point, ?_, ?_, ?_⟩
  · calc
      _ ≤ ((Finset.univ : Finset (∀ j, Fin (N j))).card : ℝ) :=
        Nat.cast_le.mpr Finset.card_image_le
      _ = ∏ j, (N j : ℝ) := by
        rw [Finset.card_univ, Fintype.card_pi, Nat.cast_prod]
        simp only [Fintype.card_fin]
      _ ≤ ∏ j, ((M * (k + 1) + 1) * s j / r) := by
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
        intro j _
        unfold N
        rw [Nat.cast_add, Nat.cast_one]
        calc
          _ ≤ w j / δ + 1 :=
            add_le_add_left (Nat.floor_le (div_nonneg (hw j) hδ.le)) _
          _ = (w j * (k + 1) + r) / r := by
            unfold δ
            rw [div_div_eq_mul_div, div_add_one hr.ne']
          _ ≤ ((M * s j) * (k + 1) + s j) / r := by
            gcongr
            · exact hM j
            · exact hs j
          _ = _ := by ring
      _ = _ := by
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
  · intro x hx j
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
    exact hf j (m j)
  · intro u hu
    choose m hm using fun j => hcover j (u j) (hu j)
    refine ⟨point m, Finset.mem_image_of_mem point (Finset.mem_univ m), ?_⟩
    exact (grid_dist u (point m) hδ.le hm).trans_eq (div_mul_cancel₀ r (by positivity))

theorem base_grid {k : ℕ} (i : Fin k) (A R : ℝ) (hA : 0 < A) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p ℓ r : ℝ), 0 < r → r ≤ 1 → r ≤ ℓ →
      ∃ S : Finset (E k), (S.card : ℝ) ≤ C * ℓ / r^k ∧
        (∀ x ∈ S, x i ∈ Icc p (p + A*ℓ)) ∧
        ∀ u ∈ cellBox i p (A*ℓ) R, ∃ x ∈ S, dist u x ≤ r := by
  let M := A + 2 * R
  refine ⟨(M * (k + 1 : ℝ) + 1) ^ k, by unfold M; positivity, ?_⟩
  intro p ℓ r hr hr₁ hrℓ
  have hℓ := hr.trans_le hrℓ
  let a (j : Fin k) := if j = i then p else -R
  let w (j : Fin k) := if j = i then A * ℓ else 2 * R
  let s (j : Fin k) := if j = i then ℓ else 1
  have hw (j) : 0 ≤ w j := by unfold w; split <;> positivity
  have hs (j) : r ≤ s j := by unfold s; split <;> assumption
  have hM (j) : w j ≤ M * s j := by
    by_cases hj : j = i
    · simp only [w, s, ite_eq_left hj, M]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hℓ.le
    · simp only [w, s, ite_eq_right hj, M, mul_one]
      exact le_add_of_nonneg_left hA.le
  obtain ⟨S, hcard, hmem, hcover⟩ := rectangular_grid a w s M r hr hw hs hM
  have hprod : ∏ j, s j = ℓ := Fintype.prod_ite_eq' i (fun _ => ℓ)
  rw [hprod] at hcard
  refine ⟨S, hcard, fun x hx => ?_, ?_⟩
  · simpa [a, w] using hmem x hx i
  · intro u hu
    apply hcover
    intro j
    by_cases hj : j = i
    · subst j
      simpa [a, w] using hu.1
    · have hjR := abs_le.mp (hu.2 j hj)
      simp only [a, w, ite_eq_right hj, mem_Icc]
      exact ⟨hjR.1, by linarith [hjR.2]⟩

theorem fiber_grid (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : E d) (L r : ℝ), 0 < r → r ≤ L →
      ∃ S : Finset (E d), (S.card : ℝ) ≤ C * (L/r)^d ∧
        ∀ u : E d, (∀ j, |u j - x j| ≤ L) → ∃ y ∈ S, dist u y ≤ r := by
  refine ⟨(2 * (d + 1 : ℝ) + 1) ^ d, by positivity, ?_⟩
  intro x L r hr hrL
  have hL := hr.trans_le hrL
  obtain ⟨S, hcard, _, hcover⟩ := rectangular_grid (fun j => x j - L)
    (fun _ => 2 * L) (fun _ => L) 2 r hr (fun _ => by positivity) (fun _ => hrL)
    (fun _ => le_rfl)
  refine ⟨S, ?_, ?_⟩
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow,
      ← mul_div_assoc] using hcard
  · intro u hu
    apply hcover
    intro j
    have hj := abs_le.mp (hu j)
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

end Gauges
