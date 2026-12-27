-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private lemma edge_pos (j : ℕ) : 0 < edge j := by
  unfold edge
  exact pow_pos (by norm_num) _

private lemma le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [Nat.pow_succ]
    omega

private lemma exists_edge_le {r : ℝ} (hr : 0 < r) :
    ∃ N : ℕ, ∀ j, N ≤ j → edge j ≤ r := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine ⟨N, fun j hj => ?_⟩
  have hj_le : j ≤ 2 ^ (2 ^ j) := le_trans (le_two_pow j) (le_two_pow (2 ^ j))
  have hreal : 1 / r < (2 : ℝ) ^ (2 ^ j) := by
    calc 1 / r < (N : ℝ) := hN
      _ ≤ (j : ℝ) := by exact_mod_cast hj
      _ ≤ ((2 ^ (2 ^ j) : ℕ) : ℝ) := by exact_mod_cast hj_le
      _ = (2 : ℝ) ^ (2 ^ j) := by push_cast; rfl
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ j) := pow_pos (by norm_num) _
  have h1 : 1 < r * (2 : ℝ) ^ (2 ^ j) := by
    have := (div_lt_iff₀ hr).mp hreal
    linarith
  have h2 : (1 : ℝ) / (2 : ℝ) ^ (2 ^ j) < r := by
    rw [div_lt_iff₀ hpos]
    exact h1
  have hedge_eq : edge j = (1 : ℝ) / (2 : ℝ) ^ (2 ^ j) := by
    unfold edge
    rw [one_div_pow]
  rw [hedge_eq]
  exact h2.le

private lemma term_lt_top {n d : ℕ} {h : ℝ → ℝ} (hh : Gauge h) (j : ℕ) :
    term n d h menu j < ⊤ := by
  let B : ℝ := (2 : ℝ) ^ j * ((edge j) ^ n / h (edge (j + 1))) ^ (1 / (d : ℝ))
  have hle : term n d h menu j ≤ ENNReal.ofReal B := by
    unfold term
    refine iSup₂_le fun a ha => ?_
    apply ENNReal.ofReal_le_ofReal
    unfold weight
    have hband : a ∈ band j := ha.2
    have ha_gt : edge (j + 1) < a := hband.1
    have ha_le : a ≤ edge j := hband.2
    have he_pos : 0 < edge (j + 1) := edge_pos (j + 1)
    have ha_pos : 0 < a := lt_trans he_pos ha_gt
    have hh_pos : 0 < h (edge (j + 1)) := hh.pos _ he_pos
    have hh_le : h (edge (j + 1)) ≤ h a :=
      hh.mono he_pos.le ha_pos.le ha_gt.le
    have hpow_le : a ^ n ≤ (edge j) ^ n := by
      have ha_nonneg : 0 ≤ a := ha_pos.le
      gcongr
    have hdiv_le : a ^ n / h a ≤ (edge j) ^ n / h (edge (j + 1)) := by
      rw [div_le_div_iff₀ (hh.pos a ha_pos) hh_pos]
      exact mul_le_mul hpow_le hh_le hh_pos.le (pow_nonneg (edge_pos j).le n)
    have hrpow_le : (a ^ n / h a) ^ (1 / (d : ℝ)) ≤
        ((edge j) ^ n / h (edge (j + 1))) ^ (1 / (d : ℝ)) :=
      Real.rpow_le_rpow (div_nonneg (pow_nonneg ha_pos.le n) (hh.pos a ha_pos).le)
        hdiv_le (by positivity)
    exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma eventually_lt_one_of_tsum_ne_top {f : ℕ → ℝ≥0∞} (hf : ∑' j, f j ≠ ⊤) :
    ∃ N : ℕ, ∀ j, N ≤ j → f j < 1 := by
  by_contra h
  push Not at h
  let φ : ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ) (h 0).choose (fun _ prev => (h (prev + 1)).choose)
  have hφ_ge : ∀ k, 1 ≤ f (φ k) := by
    intro k
    cases k with
    | zero => exact (h 0).choose_spec.2
    | succ k => exact (h (φ k + 1)).choose_spec.2
  have hφ_lt : ∀ k, φ k < φ (k + 1) := fun k =>
    Nat.lt_of_succ_le (h (φ k + 1)).choose_spec.1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
  obtain ⟨k, hk⟩ := exists_nat_gt (∑' j, f j).toReal
  have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt ENNReal.toReal_nonneg hk
  have hk_lt : ∑' j, f j < (k : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_natCast k]
    exact (ENNReal.ofReal_lt_ofReal_iff hk_pos).mpr hk
  let s : Finset ℕ := (Finset.range k).image φ
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injective _ hφ_mono.injective, Finset.card_range]
  have hsum : (k : ℝ≥0∞) ≤ ∑' j, f j := by
    calc (k : ℝ≥0∞)
        = ∑ _j ∈ s, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
      _ ≤ ∑ j ∈ s, f j := by
          apply Finset.sum_le_sum
          intro j hj
          rcases Finset.mem_image.mp hj with ⟨m, _, rfl⟩
          exact hφ_ge m
      _ ≤ ∑' j, f j := sum_le_tsum s
  exact not_lt_of_ge hsum hk_lt

private lemma term_h_le_term_g {n d : ℕ} {h : ℝ → ℝ} {r : ℝ} {j : ℕ}
    (hedge_le : edge j ≤ r)
    (hterm_lt : term n d (fun x => max (h x) (x ^ n)) (Ioc 0 r) j < 1) :
    term n d h menu j ≤ term n d (fun x => max (h x) (x ^ n)) (Ioc 0 r) j := by
  let g : ℝ → ℝ := fun x => max (h x) (x ^ n)
  change (⨆ a ∈ menu ∩ band j, ENNReal.ofReal (weight n d h j a)) ≤ term n d g (Ioc 0 r) j
  refine iSup₂_le fun a ha => ?_
  have hband : a ∈ band j := ha.2
  have ha_pos : 0 < a := lt_trans (edge_pos (j + 1)) hband.1
  have ha_mem : a ∈ Ioc 0 r ∩ band j := ⟨⟨ha_pos, le_trans hband.2 hedge_le⟩, hband⟩
  have hg_le : ENNReal.ofReal (weight n d g j a) ≤ term n d g (Ioc 0 r) j := by
    unfold term
    exact le_iSup_of_le a (le_iSup_of_le ha_mem le_rfl)
  have hg_lt : weight n d g j a < 1 := by
    have h1 : ENNReal.ofReal (weight n d g j a) < ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_one]
      exact lt_of_le_of_lt hg_le hterm_lt
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp h1
  have hpow_le_h : a ^ n ≤ h a := by
    by_contra hlt
    push Not at hlt
    have hga : g a = a ^ n := max_eq_right hlt.le
    have hpow_ne : a ^ n ≠ 0 := (pow_pos ha_pos n).ne'
    have hwg : weight n d g j a = (2 : ℝ) ^ j := by
      unfold weight
      rw [hga, div_self hpow_ne, Real.one_rpow, mul_one]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := by
      have hnat : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      exact_mod_cast hnat
    linarith
  have hga_eq : g a = h a := max_eq_left hpow_le_h
  have hw_eq : weight n d h j a = weight n d g j a := by
    unfold weight
    rw [hga_eq]
  rw [hw_eq]
  exact hg_le

theorem divergent_tails {n d : ℕ} (hn : 0 < n) (_hd : 0 < d) :
    DivergentTails n d := by
  intro h hh hdiv
  let g : ℝ → ℝ := fun r => max (h r) (r ^ n)
  have hg : Gauge g := by
    refine
      { zero := by
          change max (h 0) ((0 : ℝ) ^ n) = 0
          simp [hh.zero, zero_pow hn.ne']
        pos := fun r hr => lt_of_lt_of_le (hh.pos r hr) (le_max_left _ _)
        mono := by
          intro a ha b hb hab
          change max (h a) (a ^ n) ≤ max (h b) (b ^ n)
          have ha' : 0 ≤ a := ha
          exact max_le_max (hh.mono ha hb hab) (by gcongr)
        tendsto := by
          have hpow : Tendsto (fun r : ℝ => r ^ n) (𝓝[>] 0) (𝓝 0) := by
            have hcont : Tendsto (fun r : ℝ => r ^ n) (𝓝 0) (𝓝 ((0 : ℝ) ^ n)) :=
              (continuous_pow n).tendsto 0
            rw [zero_pow hn.ne'] at hcont
            exact hcont.mono_left nhdsWithin_le_nhds
          rw [Metric.tendsto_nhds]
          intro ε hε
          have h1 := (Metric.tendsto_nhds.mp hh.tendsto) ε hε
          have h2 := (Metric.tendsto_nhds.mp hpow) ε hε
          filter_upwards [h1, h2] with r hr1 hr2
          change dist (max (h r) (r ^ n)) 0 < ε
          rw [Real.dist_eq, sub_zero] at hr1 hr2 ⊢
          rw [abs_lt] at hr1 hr2 ⊢
          exact ⟨lt_of_lt_of_le hr1.1 (le_max_left _ _), max_lt hr1.2 hr2.2⟩ }
  refine ⟨g, hg, fun r _ => ⟨le_max_left _ _, le_max_right _ _⟩, fun r hr => ?_⟩
  by_contra hne
  obtain ⟨N₁, hN₁⟩ := exists_edge_le hr
  obtain ⟨N₂, hN₂⟩ := eventually_lt_one_of_tsum_ne_top (f := term n d g (Ioc 0 r)) hne
  let N : ℕ := max N₁ N₂
  have hterm_le : ∀ j, N ≤ j → term n d h menu j ≤ term n d g (Ioc 0 r) j := by
    intro j hj
    exact term_h_le_term_g
      (hN₁ j (le_trans (le_max_left _ _) hj))
      (hN₂ j (le_trans (le_max_right _ _) hj))
  have hle : ∀ j, term n d h menu j ≤
      (if j < N then term n d h menu j else 0) + term n d g (Ioc 0 r) j := by
    intro j
    by_cases hj : j < N
    · rw [ite_eq_left hj]
      exact le_self_add
    · rw [ite_eq_right hj, zero_add]
      exact hterm_le j (Nat.le_of_not_lt hj)
  have htsum_le : series n d h menu ≤
      (∑ j ∈ Finset.range N, term n d h menu j) + series n d g (Ioc 0 r) := by
    calc series n d h menu
        = ∑' j, term n d h menu j := rfl
      _ ≤ ∑' j, ((if j < N then term n d h menu j else 0) + term n d g (Ioc 0 r) j) :=
          tsum_le_tsum hle
      _ = (∑' j, if j < N then term n d h menu j else 0) + series n d g (Ioc 0 r) :=
          tsum_add
      _ = (∑ j ∈ Finset.range N, term n d h menu j) + series n d g (Ioc 0 r) := by
          congr 1
          rw [tsum_eq_sum (s := Finset.range N) (fun j hj => ite_eq_right (Finset.mem_range.not.mp hj))]
          apply Finset.sum_congr rfl
          intro j hj
          exact ite_eq_left (Finset.mem_range.mp hj)
  have hfin_sum : ∀ M : ℕ, (∑ j ∈ Finset.range M, term n d h menu j) ≠ ⊤ := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      exact ENNReal.add_ne_top.mpr ⟨ih, (term_lt_top hh m).ne⟩
  have hfin_rhs :
      (∑ j ∈ Finset.range N, term n d h menu j) + series n d g (Ioc 0 r) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfin_sum N, hne⟩
  rw [hdiv] at htsum_le
  exact hfin_rhs (top_le_iff.mp htsum_le)

end Gauges
