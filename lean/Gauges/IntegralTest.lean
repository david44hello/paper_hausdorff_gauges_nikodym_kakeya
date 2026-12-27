-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Defs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace IntegralTest

private theorem edge_pos (j : ℕ) : 0 < edge j := by
  unfold edge
  positivity

private theorem edge_anti : Antitone edge := by
  intro i j hij
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) hij)

private theorem edge_below {a : ℝ} (ha : 0 < a) : ∃ j, edge j < a := by
  have ht : Tendsto edge atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2 : ℕ)))
  exact (ht.eventually (gt_mem_nhds ha)).exists

private theorem band_subset (j : ℕ) : band j ⊆ menu := by
  intro r hr
  have h₀ : edge 0 = 1/2 := by norm_num [edge]
  exact ⟨(edge_pos _).trans hr.1, hr.2.trans ((edge_anti (Nat.zero_le j)).trans_eq h₀)⟩

private theorem menu_eq : menu = ⋃ j, band j := by
  refine Subset.antisymm ?_ (iUnion_subset band_subset)
  intro r hr
  obtain ⟨k, hk⟩ := edge_below hr.1
  by_contra h
  have hle (j : ℕ) : r ≤ edge j := by
    induction j with
    | zero => simpa [edge] using hr.2
    | succ j ih => exact le_of_not_gt fun hj => h (mem_iUnion.mpr ⟨j, hj, ih⟩)
  exact hk.not_ge (hle k)

private theorem bands_disjoint : Pairwise fun i j => Disjoint (band i) (band j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (Ioc_disjoint_Ioc_of_le (edge_anti (Nat.succ_le_of_lt h))).symm
  · exact Ioc_disjoint_Ioc_of_le (edge_anti (Nat.succ_le_of_lt h))

private def profile (n d : ℕ) (h : ℝ → ℝ) (r : ℝ) :=
  ENNReal.ofReal ((r^n / h r) ^ (1 / (d : ℝ)))

private def peak (f : ℝ → ℝ≥0∞) (j : ℕ) := ⨆ r ∈ band j, f r

private def mass (f : ℝ → ℝ≥0∞) (j : ℕ) :=
  ∫⁻ r in band j, f r * ENNReal.ofReal r⁻¹

private theorem mass_mono {f g : ℝ → ℝ≥0∞} {j : ℕ}
    (hfg : ∀ r ∈ band j, f r ≤ g r) : mass f j ≤ mass g j :=
  setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_mul_left (hfg r hr) _

/-- The exact logarithmic length of a band. -/
private theorem mass_const (c : ℝ≥0∞) (j : ℕ) :
    mass (fun _ => c) j = (2 : ℝ≥0∞)^j * c * ENNReal.ofReal (Real.log 2) := by
  have hc : ContinuousOn (fun r : ℝ => r⁻¹) (Icc (edge (j+1)) (edge j)) :=
    continuousOn_id.inv₀ fun r hr => ((edge_pos _).trans_le hr.1).ne'
  have hi : IntegrableOn (fun r : ℝ => r⁻¹) (band j) :=
    hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp : 0 ≤ᵐ[volume.restrict (band j)] (fun r : ℝ => r⁻¹) := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet (band j) from
      measurableSet_Ioc)] with r hr
    exact inv_nonneg.mpr (band_subset j hr).1.le
  have hv : (∫ r in band j, r⁻¹) = (2 : ℝ)^j * Real.log 2 := by
    rw [band, ← intervalIntegral.integral_of_le (edge_anti (Nat.le_succ j)),
      integral_inv_of_pos (edge_pos _) (edge_pos _),
      Real.log_div (edge_pos _).ne' (edge_pos _).ne']
    simp only [edge, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_div (one_ne_zero : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_one, pow_succ, Nat.cast_mul]
    ring
  unfold mass
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hi hp,
    hv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  ac_rfl

variable {n d : ℕ} {h : ℝ → ℝ}

private theorem term_eq (n d : ℕ) (h : ℝ → ℝ) (j : ℕ) :
    term n d h menu j = (2 : ℝ≥0∞)^j * peak (profile n d h) j := by
  rw [term, inter_eq_self_of_subset_right (band_subset j)]
  simp only [weight, peak, profile, ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ)^j),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.mul_iSup]

private theorem integral_eq (n d : ℕ) (h : ℝ → ℝ) :
    (∫⁻ r in menu, ENNReal.ofReal ((r^n / h r) ^ (1/(d:ℝ)) / r)) =
      ∑' j, mass (profile n d h) j := by
  rw [menu_eq, lintegral_iUnion (fun j => show MeasurableSet (band j) from measurableSet_Ioc)
    bands_disjoint]
  apply tsum_congr
  intro j
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro r hr
  dsimp only [profile]
  rw [div_eq_mul_inv _ r, ENNReal.ofReal_mul' (inv_nonneg.mpr (band_subset j hr).1.le)]

/-- A positive lower bound for the gauge on each fixed band controls the initial terms. -/
private theorem term_finite (hn : 0 < n) (hd : 0 < d) (hh : Gauge h) (j : ℕ) :
    term n d h menu j < ⊤ := by
  have hp := edge_pos (j+1)
  have hb := hh.pos _ hp
  refine lt_of_le_of_lt (b := ENNReal.ofReal
    ((2 : ℝ)^j * (1 / h (edge (j+1))) ^ (1 / (d : ℝ)))) ?_ ENNReal.ofReal_lt_top
  refine iSup₂_le fun r hr => ENNReal.ofReal_le_ofReal ?_
  have hr₀ : 0 < r := hr.1.1
  have hrh : h (edge (j+1)) ≤ h r := hh.mono hp.le hr₀.le hr.2.1.le
  have hr₁ : r < 1 := hr.1.2.trans_lt (by norm_num)
  have hq := div_le_div₀ zero_le_one (pow_lt_one₀ hr₀.le hr₁ hn.ne').le hb hrh
  have hhr := hh.pos r hr₀
  have he : 0 < 1 / (d : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hd)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hq he.le) (by positivity)

private theorem mass_le_term (n d : ℕ) (h : ℝ → ℝ) (j : ℕ) :
    mass (profile n d h) j ≤ term n d h menu j * ENNReal.ofReal (Real.log 2) := by
  rw [term_eq, ← mass_const]
  exact mass_mono fun r hr => le_iSup₂_of_le r hr le_rfl

private theorem profile_le (hh : Gauge h) (d : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrs : h s / s^n ≤ h r / r^n) : profile n d h r ≤ profile n d h s := by
  have hhr := hh.pos r hr
  have hhs := hh.pos s hs
  have hq := inv_anti₀ (by positivity : 0 < h s / s^n) hrs
  rw [inv_div, inv_div] at hq
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hq (by positivity))

/-- If every value on a neighboring band dominates this peak, its integral bounds the term.
The factor two covers either choice of neighbor. -/
private theorem term_le_mass {j k : ℕ} (hjk : j ≤ k+1)
    (hcmp : ∀ r ∈ band j, ∀ s ∈ band k, profile n d h r ≤ profile n d h s) :
    term n d h menu j * ENNReal.ofReal (Real.log 2) ≤ 2 * mass (profile n d h) k := by
  rw [term_eq]
  have hpow := pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℝ≥0∞)) hjk
  calc
    _ ≤ (2 : ℝ≥0∞)^(k+1) * peak (profile n d h) j * ENNReal.ofReal (Real.log 2) :=
      mul_le_mul_left (mul_le_mul_left hpow _) _
    _ = 2 * mass (fun _ => peak (profile n d h) j) k := by
      rw [mass_const, pow_succ]
      ac_rfl
    _ ≤ _ := mul_le_mul_right (mass_mono fun s hs => iSup₂_le fun r hr => hcmp r hr s hs) _

/-- Discard a finite prefix, then sum the comparison with shifted integral terms. -/
private theorem series_of_tail (hn : 0 < n) (hd : 0 < d) (hh : Gauge h) {A B : ℕ}
    (hi : (∑' j, mass (profile n d h) j) < ⊤)
    (hcmp : ∀ j, term n d h menu (j+A) * ENNReal.ofReal (Real.log 2) ≤
      2 * mass (profile n d h) (j+B)) : series n d h menu < ⊤ := by
  have hsum := tsum_le_tsum hcmp
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left] at hsum
  have hshift := tsum_comp_le_tsum_of_injective (f := fun j : ℕ => j+B)
    (fun _ _ he => Nat.add_right_cancel he) (mass (profile n d h))
  have hfin := hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top (hshift.trans_lt hi))
  unfold series
  rw [← Summable.sum_add_tsum_nat_add' (f := term n d h menu) (k := A)
    CompleteLattice.summable]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun j _ => term_finite hn hd hh j), ?_⟩
  have hlog : ENNReal.ofReal (Real.log 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  by_contra! htop
  rw [top_unique htop, ENNReal.top_mul hlog] at hfin
  exact lt_irrefl _ hfin

end IntegralTest

open IntegralTest

theorem integral_criterion {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {h : ℝ → ℝ} (hh : Gauge h)
    (hm : ∃ a : ℝ, 0 < a ∧ (MonotoneOn (fun r => h r / r^n) (Ioc 0 a) ∨
      AntitoneOn (fun r => h r / r^n) (Ioc 0 a))) :
    series n d h menu < ⊤ ↔
      (∫⁻ r in menu, ENNReal.ofReal ((r^n / h r) ^ (1/(d:ℝ)) / r)) < ⊤ := by
  rw [integral_eq]
  constructor
  · intro hs
    refine lt_of_le_of_lt (tsum_le_tsum (mass_le_term n d h)) ?_
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top hs ENNReal.ofReal_lt_top
  intro hi
  obtain ⟨a, ha, hm⟩ := hm
  obtain ⟨N, hN⟩ := edge_below ha
  have loc {j : ℕ} (hj : N ≤ j) {r : ℝ} (hr : r ∈ band j) : r ∈ Ioc 0 a :=
    ⟨(band_subset j hr).1, hr.2.trans ((edge_anti hj).trans hN.le)⟩
  rcases hm with hmono | hanti
  · refine series_of_tail (A := N) (B := N+1) hn hd hh hi fun j =>
      term_le_mass (by omega) ?_
    intro r hr s hs
    have hr' := loc (by omega) hr
    have hs' := loc (by omega) hs
    exact profile_le hh d hr'.1 hs'.1 (hmono hs' hr' (hs.2.trans hr.1.le))
  · refine series_of_tail (A := N+1) (B := N) hn hd hh hi fun j =>
      term_le_mass (by omega) ?_
    intro r hr s hs
    have hr' := loc (by omega) hr
    have hs' := loc (by omega) hs
    exact profile_le hh d hr'.1 hs'.1 (hanti hr' hs' (hr.2.trans hs.1.le))

end Gauges
