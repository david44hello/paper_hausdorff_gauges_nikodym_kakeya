-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace LogCriterion

/-- The comparison series has a geometric factor and a real power of the index. -/
private def model (p q : ℝ) (j : ℕ) : ℝ := p ^ j * (j : ℝ) ^ q

private theorem model_nonneg {p : ℝ} (hp : 0 < p) (q : ℝ) (j : ℕ) :
    0 ≤ model p q j := by
  unfold model
  positivity

private theorem model_ratio {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Tendsto (fun j => ‖model p q (j + 1)‖ / ‖model p q j‖) atTop (𝓝 p) := by
  have h : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / j) atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).inv₀ one_ne_zero
  have h' : Tendsto (fun j : ℕ => p * (((j : ℝ) + 1) / j) ^ q) atTop (𝓝 p) := by
    simpa only [Real.one_rpow, mul_one] using
      (h.rpow_const (p := q) (Or.inl one_ne_zero)).const_mul p
  refine h'.congr' ?_
  filter_upwards with j
  rw [Real.norm_of_nonneg (model_nonneg hp _ _), Real.norm_of_nonneg (model_nonneg hp _ _),
      model, model, pow_succ, mul_div_mul_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne'),
      Nat.cast_succ, Real.div_rpow (by positivity) (by positivity)]

private theorem model_criterion {d : ℕ} (hd : 0 < d) (a b : ℝ) :
    ¬ Summable (model ((2 : ℝ) ^ (1 - a / d)) (-(b / d))) ↔
      a < d ∨ (a = d ∧ b ≤ d) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < (2 : ℝ) ^ (1 - a / d) := by positivity
  rcases lt_trichotomy a (d : ℝ) with ha | ha | ha
  · have hgt : 1 < (2 : ℝ) ^ (1 - a / d) :=
      Real.one_lt_rpow (by norm_num) (sub_pos.mpr ((div_lt_one hd').mpr ha))
    exact iff_of_true (not_summable_of_ratio_test_tendsto_gt_one hgt (model_ratio hp _))
      (Or.inl ha)
  · subst a
    unfold model
    simp only [div_self hd'.ne', sub_self, Real.rpow_zero, one_pow, one_mul,
      Real.summable_nat_rpow, not_lt, neg_le_neg_iff, div_le_one hd', lt_self_iff_false,
      true_and, false_or]
  · have hlt : (2 : ℝ) ^ (1 - a / d) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr ((one_lt_div hd').mpr ha))
    have hne : ∀ᶠ j in atTop, model ((2 : ℝ) ^ (1 - a / d)) (-(b / d)) j ≠ 0 := by
      filter_upwards [eventually_gt_atTop 0] with j hj
      unfold model
      positivity
    have hs := summable_of_ratio_test_tendsto_lt_one hlt hne (model_ratio hp _)
    simp [hs, ha.not_gt, ha.ne']

private theorem edge_pos (j : ℕ) : 0 < edge j := by
  unfold edge
  positivity

private theorem edge_mem (j : ℕ) : edge j ∈ menu ∩ band j := by
  refine ⟨⟨edge_pos j, ?_⟩, ?_, le_rfl⟩
  · exact pow_le_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by positivity)
  · exact pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (pow_lt_pow_right₀ (by norm_num : 1 < (2 : ℕ)) (Nat.lt_succ_self j))

/-- Gauge monotonicity controls even those bands where the formula need not hold. -/
private theorem term_finite {n d : ℕ} (hn : 0 < n) {h : ℝ → ℝ} (hh : Gauge h) (j : ℕ) :
    term n d h menu j ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r :=
    (2 : ℝ)^j * ((1/2) / h (edge (j+1))) ^ (1 / (d : ℝ)))) ?_
  refine iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_
  have hr0 := hr.1.1
  have hedge := edge_pos (j+1)
  unfold weight
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow (div_nonneg (pow_nonneg hr0.le _) (hh.pos r hr0).le) _ (by positivity)
  have hr1 : r ≤ 1 := hr.1.2.trans (by norm_num)
  exact div_le_div₀ (by norm_num) ((pow_le_of_le_one hr0.le hr1 hn.ne').trans hr.1.2)
    (hh.pos _ hedge) (hh.mono hedge.le hr0.le hr.2.1.le)

private theorem eventually_band {P : ℝ → Prop} (hP : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∀ᶠ j in atTop, ∀ r ∈ menu ∩ band j, P r := by
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hP
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop k] with j hj r hr
  have hle : edge j ≤ (1/2 : ℝ)^k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hj.trans Nat.lt_two_pow_self.le)
  exact hsub ⟨hr.1.1, hr.2.2.trans_lt (hle.trans_lt hk)⟩

private theorem log_edge (j : ℕ) :
    Real.log (1 / edge j) = (2 : ℝ)^j * Real.log 2 := by
  rw [one_div, Real.log_inv, edge, Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

/-- Uniform bounds allow both positive and negative real powers of the two logarithms. -/
private theorem log_bounds {j : ℕ} (hj : 2 ≤ j) {r : ℝ} (hr : r ∈ menu ∩ band j) :
    Real.log (1/r) ∈ Icc ((1/4 : ℝ) * 2^j) (2 * 2^j) ∧
    Real.log (Real.log (1/r)) ∈ Icc ((1/4 : ℝ) * j) (2 * j) := by
  have hl : (1/2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hl' : (1/2 : ℝ) * 2^j ≤ Real.log (1/r) := by
    calc
      _ ≤ (2 : ℝ)^j * Real.log 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
      _ = Real.log (1 / edge j) := (log_edge j).symm
      _ ≤ _ := Real.log_le_log (one_div_pos.mpr (edge_pos _))
        (one_div_le_one_div_of_le hr.1.1 hr.2.2)
  have hu' : Real.log (1/r) ≤ 2 * 2^j := by
    calc
      _ ≤ Real.log (1 / edge (j+1)) := Real.log_le_log (one_div_pos.mpr hr.1.1)
        (one_div_le_one_div_of_le (edge_pos _) hr.2.1.le)
      _ = (2 : ℝ)^(j+1) * Real.log 2 := log_edge _
      _ ≤ (2 : ℝ)^(j+1) := mul_le_of_le_one_right (by positivity) hu
      _ = _ := pow_succ' _ _
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  refine ⟨⟨le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hl', hu'⟩, ?_, ?_⟩
  · refine le_trans ?_ (Real.log_le_log (by positivity) hl')
    rw [Real.log_mul (by norm_num) (by positivity), one_div (2 : ℝ), Real.log_inv, Real.log_pow]
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 1 by linarith) (sub_nonneg.mpr hl)]
  · refine le_trans (Real.log_le_log (lt_of_lt_of_le (by positivity) hl') hu') ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ j by positivity)]

/-- Compare real powers on a fixed multiplicative interval, reversing endpoints
for a negative exponent. -/
private theorem rpow_bounds (p : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {x y : ℝ}, 0 < y →
      x ∈ Icc ((1/4 : ℝ) * y) (2 * y) → x^p ∈ Icc (c * y^p) (C * y^p) := by
  rcases le_total 0 p with hp | hp
  · refine ⟨(1/4 : ℝ)^p, 2^p, by positivity, by positivity, ?_⟩
    intro x y hy hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    rw [← Real.mul_rpow (by norm_num) hy.le, ← Real.mul_rpow (by norm_num) hy.le]
    exact ⟨Real.rpow_le_rpow (by positivity) hx.1 hp, Real.rpow_le_rpow hx0.le hx.2 hp⟩
  · refine ⟨2^p, (1/4 : ℝ)^p, by positivity, by positivity, ?_⟩
    intro x y hy hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    rw [← Real.mul_rpow (by norm_num) hy.le, ← Real.mul_rpow (by norm_num) hy.le]
    exact ⟨Real.rpow_le_rpow_of_nonpos hx0 hx.2 hp,
      Real.rpow_le_rpow_of_nonpos (by positivity) hx.1 hp⟩

private theorem weight_eq {n d j : ℕ} {h : ℝ → ℝ} {r x y a b : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (heq : h r = r^n * x^a * y^b) :
    weight n d h j r = (2 : ℝ)^j * x^(-(a / d)) * y^(-(b / d)) := by
  rw [weight, heq, mul_assoc (r^n), div_mul_cancel_left₀ (pow_ne_zero _ hr.ne'),
    Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le, mul_one_div, mul_one_div,
    mul_inv, Real.rpow_neg hx.le, Real.rpow_neg hy.le, mul_assoc]

private theorem scale_model (u v c C : ℝ) (j : ℕ) :
    (c * C) * model ((2 : ℝ) ^ (1 + u)) v j =
      2^j * (c * ((2 : ℝ)^j)^u) * (C * (j : ℝ)^v) := by
  rw [model, Real.rpow_add zero_lt_two, Real.rpow_one, mul_pow,
    ← Real.rpow_mul_natCast zero_lt_two.le, mul_comm u, Real.rpow_natCast_mul zero_lt_two.le]
  ring

private theorem weight_comparison {n : ℕ} (d : ℕ) {h : ℝ → ℝ} {a b : ℝ}
    (hform : ∀ᶠ r : ℝ in 𝓝[>] 0, h r = r^n * (Real.log (1/r))^a *
          (Real.log (Real.log (1/r)))^b) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ j in atTop, ∀ r ∈ menu ∩ band j,
      weight n d h j r ∈ Icc (c * model ((2 : ℝ)^(1 - a/d)) (-(b/d)) j)
        (C * model ((2 : ℝ)^(1 - a/d)) (-(b/d)) j) := by
  obtain ⟨c, C, hc, hC, hx⟩ := rpow_bounds (-(a / d))
  obtain ⟨e, E, he, hE, hy⟩ := rpow_bounds (-(b / d))
  refine ⟨c * e, C * E, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_band hform] with j hj heq r hr
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  obtain ⟨hx', hy'⟩ := log_bounds hj hr
  have hx0 : 0 < Real.log (1/r) := lt_of_lt_of_le (by positivity) hx'.1
  have hy0 : 0 < Real.log (Real.log (1/r)) := lt_of_lt_of_le (by positivity) hy'.1
  have h₁ := hx (by positivity) hx'
  have h₂ := hy hj0 hy'
  rw [weight_eq hr.1.1 hx0 hy0 (heq r hr), sub_eq_add_neg, scale_model, scale_model]
  exact ⟨mul_le_mul (mul_le_mul_of_nonneg_left h₁.1 (by positivity)) h₂.1
      (by positivity) (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_left h₁.2 (by positivity)) h₂.2
      (by positivity) (by positivity)⟩

/-- Evaluate the lower bound at the closed endpoint and take the supremum
of the upper bound. Finite exceptional terms disappear under summability. -/
private theorem series_iff {n d : ℕ} (hn : 0 < n) {h : ℝ → ℝ} (hh : Gauge h)
    {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hcomp : ∀ᶠ j in atTop, ∀ r ∈ menu ∩ band j,
      weight n d h j r ∈ Icc (c * f j) (C * f j)) :
    series n d h menu = ⊤ ↔ ¬ Summable f := by
  have ht (j : ℕ) : term n d h menu j ≠ ⊤ := term_finite hn hh j
  rw [series, ← not_iff_not, not_not]
  constructor
  · intro hs
    refine ((ENNReal.summable_toReal hs).mul_left c⁻¹).of_norm_bounded_eventually_nat ?_
    filter_upwards [hcomp] with j hj
    rw [Real.norm_of_nonneg (hf j), le_inv_mul_iff₀ hc]
    have hle : ENNReal.ofReal (c * f j) ≤ term n d h menu j :=
      le_iSup₂_of_le (edge j) (edge_mem j) (ENNReal.ofReal_le_ofReal (hj _ (edge_mem j)).1)
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hc.le (hf j))] using
      ENNReal.toReal_mono (ht j) hle
  · intro hs
    have hs' : Summable (fun j => (term n d h menu j).toReal) := by
      refine (hs.mul_left C).of_norm_bounded_eventually_nat ?_
      filter_upwards [hcomp] with j hj
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have hle : term n d h menu j ≤ ENNReal.ofReal (C * f j) :=
        iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal (hj r hr).2
      simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le (hf j))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    simpa only [ENNReal.ofReal_toReal (ht _)] using hs'.tsum_ofReal_ne_top

end LogCriterion

open LogCriterion in
theorem log_criterion {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h) (a b : ℝ)
    (hform : ∀ᶠ r : ℝ in 𝓝[>] 0, h r = r^n * (Real.log (1/r))^a *
          (Real.log (Real.log (1/r)))^b) :
    series n d h menu = ⊤ ↔ a < d ∨ (a = d ∧ b ≤ d) := by
  obtain ⟨c, C, hc, hC, hcomp⟩ := weight_comparison d hform
  exact (series_iff hn hh (model_nonneg (by positivity) _) hc hC hcomp).trans
    (model_criterion hd a b)

end Gauges
