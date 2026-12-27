-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs
public import Gauges.Greedy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace DigitSeries

variable {d : ℕ}

private def w (l : ℕ) : ℝ := (1 / 2 : ℝ) ^ (l + 1)

private lemma w_nonneg (l : ℕ) : 0 ≤ w l := by
  unfold w
  positivity

private lemma w_sum : HasSum w 1 := by
  have h := hasSum_geometric_two.mul_right (1 / 2 : ℝ)
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  exact h.congr_fun fun l => pow_succ _ l

private lemma w_scaled (r : ℝ) : HasSum (fun l => w l * r) r := by
  simpa only [one_mul] using w_sum.mul_right r

private def expansion (u : ℕ → ℝ) (ε : Digits d) : E d :=
  WithLp.toLp 2 fun i => ∑' l, w l * sgn (ε l i) * u l

private lemma slope_eq (ε : Digits d) : slope ε = expansion (fun _ => 1) ε := by
  simp only [expansion, mul_one, w, slope]

private lemma norm_signed (l : ℕ) (e : Bool) : ‖w l * sgn e‖ = w l := by
  have he : |sgn e| = 1 := by cases e <;> simp [sgn]
  rw [Real.norm_eq_abs, abs_mul, he, mul_one, abs_of_nonneg (w_nonneg l)]

private lemma term_bound {x C : ℝ} (hx : |x| ≤ C) (l : ℕ) (e : Bool) :
    ‖w l * sgn e * x‖ ≤ w l * C := by
  rw [norm_mul, norm_signed, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hx (w_nonneg l)

private lemma expansion_bound {u : ℕ → ℝ} {C : ℝ} (hu : ∀ l, |u l| ≤ C)
    (ε : Digits d) (i : Fin d) : |expansion u ε i| ≤ C := by
  rw [← Real.norm_eq_abs]
  exact tsum_of_norm_bounded (w_scaled C) (fun l => term_bound (hu l) l (ε l i))

private lemma expansion_continuous {u : ℕ → ℝ} {C : ℝ} (hu : ∀ l, |u l| ≤ C) :
    Continuous (expansion (d := d) u) := by
  unfold expansion
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp (continuous_pi fun i => ?_)
  refine continuous_tsum (f := fun l (ε : Digits d) => w l * sgn (ε l i) * u l)
    (fun l => ?_) (w_scaled C).summable (fun l ε => term_bound (hu l) l (ε l i))
  have hs : Continuous sgn := continuous_of_discreteTopology
  exact (continuous_const.mul (hs.comp ((continuous_apply i).comp
    (continuous_apply l)))).mul continuous_const

-- Each dyadic weight is the mass of its strict tail. Increasing absolute
-- coefficients therefore preserve the tail inequality required by greedy.
private lemma expansion_exists {u : ℕ → ℝ} {ρ C : ℝ}
    (hm : Monotone fun l => |u l|) (hlo : ∀ l, ρ ≤ |u l|) (hhi : ∀ l, |u l| ≤ C)
    (v : E d) (hv : ∀ i, |v i| ≤ ρ) : ∃ ε : Digits d, expansion u ε = v := by
  let a := fun l => w l * |u l|
  have hp : ∀ l, 0 ≤ a l := fun l => mul_nonneg (w_nonneg l) (abs_nonneg _)
  have ha : Summable a := Summable.of_nonneg_of_le hp
    (fun l => mul_le_mul_of_nonneg_left (hhi l) (w_nonneg l)) (w_scaled C).summable
  have htotal : ρ ≤ ∑' l, a l :=
    hasSum_le (fun l => mul_le_mul_of_nonneg_left (hlo l) (w_nonneg l))
      (w_scaled ρ) ha.hasSum
  have htail (l : ℕ) : a l ≤ ∑' j, a (l + 1 + j) := by
    have hs : Summable (fun j => a (l + 1 + j)) :=
      ha.comp_injective (i := fun j => l + 1 + j) (fun _ _ h => Nat.add_left_cancel h)
    refine hasSum_le (fun j => ?_) (w_scaled (a l)) hs.hasSum
    have hw : w (l + 1 + j) = w l * w j := by
      unfold w
      rw [Nat.add_assoc, pow_add]
    calc
      w j * a l = w (l + 1 + j) * |u l| := by rw [hw]; unfold a; ring
      _ ≤ a (l + 1 + j) :=
        mul_le_mul_of_nonneg_left (hm (by omega)) (w_nonneg _)
  choose e he using fun i => greedy ha hp htail (v i) ((hv i).trans htotal)
  -- Absorb the sign of each coefficient into the corresponding bit.
  have flip (b : Bool) (z : ℝ) : ∃ b' : Bool, sgn b' * z = sgn b * |z| := by
    rcases le_total 0 z with hz | hz
    · exact ⟨b, by rw [abs_of_nonneg hz]⟩
    · refine ⟨!b, ?_⟩
      rw [abs_of_nonpos hz]
      cases b <;> simp [sgn]
  choose bit hbit using flip
  refine ⟨fun l i => bit (e i l) (u l), PiLp.ext fun i => ?_⟩
  change (∑' l, w l * sgn (bit (e i l) (u l)) * u l) = v i
  rw [← he i]
  refine tsum_congr fun l => ?_
  rw [mul_assoc, hbit]
  unfold a
  ring

variable {a b : ℝ} {t : ℕ → ℝ}

private lemma distance_bound (ht : InInterval a b t) (x : ℝ) (l : ℕ) :
    |x - t l| ≤ max (x - a) (b - x) := by
  rw [abs_le]
  exact ⟨by linarith [(ht l).2, le_max_right (x - a) (b - x)],
         by linarith [(ht l).1, le_max_left (x - a) (b - x)]⟩

private lemma eval_affine (ht : InInterval a b t) (ε : Digits d) (x y : ℝ) :
    evalDigit t ε y = evalDigit t ε x + (y - x) • slope ε := by
  refine PiLp.ext fun i => ?_
  have hx : HasSum (fun l => w l * sgn (ε l i) * (x - t l)) (evalDigit t ε x i) := by
    apply Summable.hasSum
    exact Summable.of_norm_bounded (w_scaled (max (x - a) (b - x))).summable
      (fun l => term_bound (distance_bound ht x l) l (ε l i))
  have hs : HasSum (fun l => w l * sgn (ε l i)) (slope ε i) := by
    apply Summable.hasSum
    exact Summable.of_norm_bounded w_sum.summable (fun l => (norm_signed l (ε l i)).le)
  change (∑' l, w l * sgn (ε l i) * (y - t l)) = evalDigit t ε x i + (y - x) * slope ε i
  refine ((hx.add (hs.mul_left (y - x))).congr_fun ?_).tsum_eq
  intro l
  ring

private lemma eval_continuous (ht : InInterval a b t) :
    Continuous (fun p : Digits d × ℝ => evalDigit t p.1 p.2) := by
  have hbase : Continuous (fun ε : Digits d => evalDigit t ε a) :=
    expansion_continuous (u := fun l => a - t l) (distance_bound ht a)
  have hs : Continuous (fun ε : Digits d => slope ε) := by
    simp_rw [slope_eq]
    exact expansion_continuous (C := 1) (fun _ => by simp)
  have heq : (fun p : Digits d × ℝ => evalDigit t p.1 p.2) =
      fun p => evalDigit t p.1 a + (p.2 - a) • slope p.1 :=
    funext fun p => eval_affine ht p.1 a p.2
  rw [heq]
  exact (hbase.comp continuous_fst).add
    ((continuous_snd.sub continuous_const).smul (hs.comp continuous_fst))

private lemma eval_exists (ht : InInterval a b t) (inc : Bool) (ho : Ordered inc t)
    (s ρ : ℝ) (hρ : 0 < ρ) (hsep : if inc then s + ρ ≤ a else b + ρ ≤ s)
    (v : E d) (hv : ∀ i, |v i| ≤ ρ) : ∃ ε : Digits d, evalDigit t ε s = v := by
  refine expansion_exists (u := fun l => s - t l) ?_ ?_ (distance_bound ht s) v hv
  · intro i j hij
    change |s - t i| ≤ |s - t j|
    cases inc
    · change Antitone t at ho
      change b + ρ ≤ s at hsep
      rw [abs_of_nonneg (by linarith [(ht i).2] : 0 ≤ s - t i),
          abs_of_nonneg (by linarith [(ht j).2] : 0 ≤ s - t j)]
      exact sub_le_sub_left (ho hij) _
    · change Monotone t at ho
      change s + ρ ≤ a at hsep
      rw [abs_of_nonpos (by linarith [(ht i).1] : s - t i ≤ 0),
          abs_of_nonpos (by linarith [(ht j).1] : s - t j ≤ 0)]
      exact neg_le_neg (sub_le_sub_left (ho hij) _)
  · intro l
    cases inc
    · change b + ρ ≤ s at hsep
      exact le_trans (by linarith [(ht l).2]) (le_abs_self (s - t l))
    · change s + ρ ≤ a at hsep
      exact le_trans (by linarith [(ht l).1]) (neg_le_abs (s - t l))

end DigitSeries

open DigitSeries in
theorem digit_facts (d : ℕ) : DigitFacts d := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp_rw [slope_eq]
    exact expansion_exists (u := fun _ => 1) (C := 1) monotone_const
      (fun _ => by simp) (fun _ => by simp) v hv
  · intro ε i
    rw [slope_eq]
    exact expansion_bound (fun _ => by simp) ε i
  · intro a b t ht
    refine ⟨eval_continuous ht, eval_affine ht, ?_, eval_exists ht⟩
    intro ε x hx i
    refine expansion_bound (u := fun l => x - t l) (fun l => ?_) ε i
    exact (distance_bound ht x l).trans
      (max_le (sub_le_sub_right hx.2 a) (sub_le_sub_left hx.1 b))

end Gauges
