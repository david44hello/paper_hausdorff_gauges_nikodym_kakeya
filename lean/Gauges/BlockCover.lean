-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Grid

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace BlockCover
variable {k d : ℕ}

private def trunc (t : ℕ → ℝ) (x : ℝ) {l : ℕ} (w : Fin l → Fin d → Bool) : E d :=
  WithLp.toLp 2 fun i => ∑ n : Fin l, (1/2 : ℝ)^(n.val+1) * sgn (w n i) * (x - t n)

/-- Every extension of a word lies in the same coordinate box at the sample. -/
private lemma trunc_bound {a b x : ℝ} {t : ℕ → ℝ} (ht : InInterval a b t)
    (hx : x ∈ Icc a b) (ε : Digits d) (l : ℕ) (i : Fin d) :
    |evalDigit t ε x i - trunc t x (fun n : Fin l => ε n) i| ≤ prefixTail t x l := by
  let f := fun n : ℕ => (1/2 : ℝ)^(n+1) * sgn (ε n i) * (x - t n)
  have hn (n : ℕ) : ‖f n‖ = (1/2 : ℝ)^(n+1) * |x - t n| := by
    have hsign : |sgn (ε n i)| = 1 := by cases ε n i <;> norm_num [sgn]
    unfold f
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hsign, mul_one,
      abs_of_pos (by positivity : (0:ℝ) < (1/2 : ℝ)^(n+1))]
  have hs : Summable f := by
    refine Summable.of_norm_bounded
      ((summable_geometric_two.mul_right (1/2 : ℝ)).mul_right (b-a)) ?_
    intro n
    rw [hn, pow_succ]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_of_le_of_le hx.1 hx.2 (ht n).1 (ht n).2) (by positivity)
  change |(∑' n, f n) - ∑ n : Fin l, f n| ≤ _
  rw [Fin.sum_univ_eq_sum_range f, ← hs.sum_add_tsum_nat_add l, add_sub_cancel_left,
    ← Real.norm_eq_abs]
  have htail : Summable (fun q : ℕ => ‖f (q+l)‖) := (summable_nat_add_iff l).mpr hs.norm
  refine (norm_tsum_le_tsum_norm htail).trans_eq ?_
  unfold prefixTail
  exact tsum_congr fun q => by rw [hn, Nat.add_comm q l]

private lemma depth_eq {j : ℕ} (hj : 12 ≤ j) : 2^j = 8 * depth j := by
  unfold depth
  calc
    2^j = 2^(3+(j-3)) := by rw [Nat.add_sub_of_le (show 3 ≤ j by omega)]
    _ = _ := by rw [pow_add]; rfl

/-- The band is small enough to fit a whole grid step inside the enlarged fiber box. -/
private lemma band_step {j l : ℕ} {r ℓ : ℝ} (hj : 12 ≤ j) (hr : r ∈ band j)
    (hℓ : 1/(2:ℝ)^j ≤ ℓ) (hl : l ≤ 3 * depth j) :
    r ≤ ℓ / (2:ℝ)^j * (1/2 : ℝ)^l := by
  have hpow : j - 3 < depth j := Nat.lt_two_pow_self
  have hexp : j+j+l ≤ 2^j := by rw [depth_eq hj]; omega
  calc
    r ≤ (1/2 : ℝ)^(2^j : ℕ) := hr.2
    _ ≤ (1/2 : ℝ)^(j+j+l) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    _ = 1/(2:ℝ)^j / (2:ℝ)^j * (1/2 : ℝ)^l := by
      rw [pow_add, pow_add, div_pow, one_pow, div_eq_mul_inv (1 / (2:ℝ)^j)]
      simp [one_div]
    _ ≤ _ := by gcongr

/-- Group by prefix. Summing over words exactly cancels the dyadic factor
in the cost of a fiber grid, even when the stopping length varies by sample. -/
private lemma sample_grids (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} {t : ℕ → ℝ}, InInterval a b t →
      ∀ (x : ℝ), x ∈ Icc a b → ∀ (l : ℕ) (W ρ : ℝ), 0 < ρ →
      ρ ≤ W * (1/2 : ℝ)^l → prefixTail t x l ≤ W * (1/2 : ℝ)^l →
      ∃ S : Finset (E d), (S.card : ℝ) ≤ C * (W/ρ)^d ∧
        ∀ ε : Digits d, ∃ y ∈ S, dist (evalDigit t ε x) y ≤ ρ := by
  classical
  obtain ⟨C, hC, hg⟩ := fiber_grid d
  refine ⟨C, hC, ?_⟩
  intro a b t ht x hx l W ρ hρ hL htail
  let L := W * (1/2 : ℝ)^l
  choose T hT hcover using fun w : Fin l → Fin d → Bool =>
    hg (trunc t x w) L ρ hρ hL
  refine ⟨Finset.univ.biUnion T, ?_, ?_⟩
  · have hcard : (Fintype.card (Fin l → Fin d → Bool) : ℝ) = ((2:ℝ)^l)^d := by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Nat.cast_pow,
        Nat.cast_ofNat, ← pow_mul, Nat.mul_comm d l]
    have hcancel : (2:ℝ)^l * (L/ρ) = W/ρ := by
      dsimp [L]
      rw [div_pow, one_pow]
      field_simp
    calc
      ((Finset.univ.biUnion T).card : ℝ) ≤ ∑ w, ((T w).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _w : Fin l → Fin d → Bool, C * (L/ρ)^d :=
        Finset.sum_le_sum fun w _ => hT w
      _ = C * (W/ρ)^d := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_left_comm,
          ← mul_pow, hcancel]
  · intro ε
    let w : Fin l → Fin d → Bool := fun n => ε n
    obtain ⟨y, hy, hdist⟩ := hcover w (evalDigit t ε x)
      (fun i => (trunc_bound ht hx ε l i).trans htail)
    exact ⟨y, Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ _, hy⟩, hdist⟩

private lemma slope_bound (hf : DigitFacts d) (ε : Digits d) :
    ‖slope ε‖ ≤ Real.sqrt d := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin d, (1:ℝ)^2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs]
      exact hf.2.1 ε i
    _ = (d : ℝ) := by simp

/-- Moving to a nearby base sample and then to a fiber center. -/
private lemma sample_dist (hf : DigitFacts d) {a b : ℝ} {t : ℕ → ℝ} (ht : InInterval a b t)
    {K : ℝ≥0} {Φ : E k × E d → E (d+k)} (hΦ : LipschitzWith K Φ)
    (i : Fin k) (ε : Digits d) {u x : E k} {y : E d} {ρ : ℝ}
    (hx : dist u x ≤ ρ) (hy : dist (evalDigit t ε (x i)) y ≤ ρ) :
    dist (Φ (u, evalDigit t ε (u i))) (Φ (x,y)) ≤ (K : ℝ) * ((Real.sqrt d + 1) * ρ) := by
  have hi : |u i - x i| ≤ ρ := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le u x i).trans hx
  have he : dist (evalDigit t ε (u i)) (evalDigit t ε (x i)) ≤ Real.sqrt d * ρ := by
    rw [(hf.2.2 a b t ht).2.1 ε (x i) (u i), dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul (slope_bound hf ε) hi (abs_nonneg _) (Real.sqrt_nonneg _)
  refine (hΦ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  rw [Prod.dist_eq, add_mul, one_mul]
  have hρ : 0 ≤ ρ := dist_nonneg.trans hx
  exact max_le (hx.trans (le_add_of_nonneg_left (by positivity)))
    ((dist_triangle _ (evalDigit t ε (x i)) _).trans (add_le_add he hy))

private lemma widths {a b p ℓ x r : ℝ} {j : ℕ} {t : ℕ → ℝ} (hab : a < b)
    (hj : 12 ≤ j) (hr : r ∈ band j) (hℓ : 1/(2:ℝ)^j ≤ ℓ)
    (hc : concentrated t (depth j) p ((b-a)*ℓ) (16*(b-a)*ℓ/(depth j)))
    (hx : x ∈ Icc p (p+(b-a)*ℓ)) :
    ∃ l : ℕ, r ≤ (128*(b-a)+1) * ℓ / (2:ℝ)^j * (1/2 : ℝ)^l ∧
      prefixTail t x l ≤ (128*(b-a)+1) * ℓ / (2:ℝ)^j * (1/2 : ℝ)^l := by
  obtain ⟨l, _, hl, htail⟩ := hc x hx
  have hℓ0 : 0 < ℓ := lt_of_lt_of_le (by positivity) hℓ
  refine ⟨l, (band_step hj hr hℓ hl).trans ?_, htail.trans ?_⟩
  · have h : ℓ ≤ (128*(b-a)+1) * ℓ := le_mul_of_one_le_left hℓ0.le (by linarith)
    gcongr
  · have hJ : (2:ℝ)^j = 8 * (depth j : ℝ) := by exact_mod_cast depth_eq hj
    have hm : 0 < (depth j : ℝ) := by unfold depth; positivity
    have heq : 16*(b-a)*ℓ/(depth j) = 128*(b-a)*ℓ/(2:ℝ)^j := by
      rw [hJ]
      field_simp
      ring
    rw [heq]
    gcongr
    linarith

/-- Use one fixed diameter, indexing the centers by a base sample and a point
of its own fiber grid. -/
private lemma grid_cover (hf : DigitFacts d) {a b : ℝ} {t : ℕ → ℝ} (ht : InInterval a b t)
    {K : ℝ≥0} {Φ : E k × E d → E (d+k)} (hΦ : LipschitzWith K Φ)
    {h : ℝ → ℝ} {r ρ A B : ℝ} (hhr : 0 ≤ h r)
    (hstep : (K : ℝ) * ((Real.sqrt d + 1) * ρ) < r/2)
    {U : Set (E k)} (i : Fin k) (S : Finset (E k)) (hS : (S.card : ℝ) ≤ A)
    (hbase : ∀ u ∈ U, ∃ x ∈ S, dist u x ≤ ρ) (hB : 0 ≤ B)
    (hfib : ∀ x : ↥S, ∃ T : Finset (E d), (T.card : ℝ) ≤ B ∧
      ∀ ε : Digits d, ∃ y ∈ T, dist (evalDigit t ε (x.val i)) y ≤ ρ) :
    FinCover h {r} (family Φ U i t) (A * B * h r) := by
  classical
  choose T hT hcover using hfib
  let J := Σ x : ↥S, ↥(T x)
  let e := Fintype.equivFin J
  let center : J → E (d+k) := fun z => Φ (z.1.val, z.2.val)
  refine ⟨_, center ∘ e.symm, fun _ => r, fun _ => rfl, ?_, ?_⟩
  · rintro _ ⟨u, hu, ε, rfl⟩
    obtain ⟨x, hx, hux⟩ := hbase u hu
    obtain ⟨y, hy, hdy⟩ := hcover ⟨x, hx⟩ ε
    refine ⟨e ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ?_⟩
    rw [Function.comp_apply, e.symm_apply_apply]
    exact (sample_dist hf ht hΦ i ε hux hdy).trans_lt hstep
  · have hcard : (Fintype.card J : ℝ) ≤ A * B := by
      dsimp [J]
      rw [Fintype.card_sigma, Nat.cast_sum]
      simp only [Fintype.card_coe]
      calc
        _ ≤ ∑ _x : ↥S, B := Finset.sum_le_sum fun x _ => hT x
        _ = (S.card : ℝ) * B := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hS hB
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using mul_le_mul_of_nonneg_right hcard hhr

private lemma budget (k d j : ℕ) (X Y M D ℓ r c : ℝ) :
    X * ℓ / (r/D)^k * (Y * ((M * ℓ / 2^j)/(r/D))^d) * c =
      X * Y * M^d * D^(d+k) * ℓ^(d+1) * c / (((2:ℝ)^j)^d * r^(d+k)) := by
  simp only [mul_pow, pow_add, pow_one, div_eq_mul_inv, inv_pow, mul_inv_rev, inv_inv]
  ring

end BlockCover

open BlockCover

theorem block_cover {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hf : DigitFacts d) : OneBlock k d := by
  intro i a b R hab hR K
  obtain ⟨X, hX, hbase⟩ := base_grid i (b-a) R (sub_pos.mpr hab) hR
  obtain ⟨Y, hY, hfib⟩ := sample_grids d
  let M := 128 * (b-a) + 1
  let D := 2 * ((K : ℝ) * (Real.sqrt d + 1) + 1)
  have hM : 0 < M := by dsimp [M]; linarith
  have hD1 : 1 ≤ D := by
    have h : 0 ≤ (K : ℝ) * (Real.sqrt d + 1) := by positivity
    dsimp [D]
    linarith
  have hD : 0 < D := zero_lt_one.trans_le hD1
  have hpow : 0 < D^(d+k) := hD.trans_le (le_self_pow₀ hD1 (add_pos hd hk).ne')
  refine ⟨X * Y * M^d * D^(d+k), mul_pos (by positivity) hpow, ?_⟩
  intro Φ hΦ h hh j hj r hr p ℓ hap hpb hℓ t ht hc
  have hr0 : 0 < r := lt_trans (by unfold edge; positivity) hr.1
  have hr1 : r ≤ 1 := hr.2.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hrℓ : r ≤ ℓ := by
    calc
      r ≤ (1/2 : ℝ)^(2^j : ℕ) := hr.2
      _ ≤ (1/2 : ℝ)^j := pow_le_pow_of_le_one (by norm_num) (by norm_num) j.lt_two_pow_self.le
      _ ≤ ℓ := by rwa [div_pow, one_pow]
  let ρ := r / D
  have hρ : 0 < ρ := div_pos hr0 hD
  have hρr : ρ ≤ r := div_le_self hr0.le hD1
  have hstep : (K : ℝ) * ((Real.sqrt d + 1) * ρ) < r/2 := by
    have hprod : D * ρ = r := by dsimp [ρ]; field_simp
    dsimp [D] at hprod
    linarith only [hprod, hρ]
  obtain ⟨S, hS, hcoord, hnear⟩ := hbase p ℓ ρ hρ (hρr.trans hr1) (hρr.trans hrℓ)
  rw [← budget k d j X Y M D ℓ r (h r)]
  refine grid_cover hf ht hΦ (hh.pos r hr0).le hstep i S hS hnear ?_ ?_
  · have hℓ0 : 0 < ℓ := hr0.trans_le hrℓ
    positivity
  · intro x
    have hx := hcoord x.val x.property
    have hxab : x.val i ∈ Icc a b := ⟨hap.trans hx.1, hx.2.trans hpb⟩
    obtain ⟨l, hL, htail⟩ := widths hab hj hr hℓ hc hx
    exact hfib ht (x.val i) hxab l (M * ℓ / (2:ℝ)^j) ρ hρ (hρr.trans hL) htail

end Gauges
