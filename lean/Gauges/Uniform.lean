-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Main
public import Gauges.AffineSweep

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

private theorem BoundsAt.mono {m d : ℕ} {P : Set (E m) → Prop} {r c C r' c' C' : ℝ}
    (hb : BoundsAt P d r c C) (hr : r' ≤ r) (hc : c' ≤ c) (hC : C ≤ C') :
    BoundsAt P d r' c' C' := by
  intro h hh D hne hD
  obtain ⟨⟨hlo, hhi⟩, hcover⟩ := hb h hh D hne (hD.trans (Ioc_subset_Ioc_right hr))
  have lo := mul_le_mul_left (ENNReal.ofReal_le_ofReal hc) (rate m d h D)
  have hi := mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) (rate m d h D)
  exact ⟨⟨lo.trans hlo, hhi.trans hi⟩, fun s hs t ht => lo.trans (hcover s hs t ht)⟩

/-- At fixed ambient dimension and plane dimension there is at most one
admissible codimension. If there is none, any positive constants suffice. -/
private theorem fixed_plane_dimension (n k : ℕ) (P : ∀ d, Set (E (d+k)) → Prop)
    (h : ∀ d, 0 < d → Lewko d → Comparison (P d) d) :
    ∃ r c C : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      ∀ d, d+k = n → 0 < d → Lewko d → BoundsAt (P d) d r c C := by
  by_cases hex : ∃ d, d+k = n ∧ 0 < d ∧ Lewko d
  · obtain ⟨d, he, hd, hK⟩ := hex
    obtain ⟨r, c, C, hr, hr', hc, hC, hb⟩ := h d hd hK
    refine ⟨r, c, C, hr, hr', hc, hC, ?_⟩
    intro d' he' _ _
    have : d' = d := Nat.add_right_cancel (he'.trans he.symm)
    subst d'
    exact hb
  · exact ⟨1/2, 1, 1, by norm_num, le_rfl, one_pos, one_pos,
      fun d he hd hK => (hex ⟨d, he, hd, hK⟩).elim⟩

theorem dimension_constants (n : ℕ) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      (∀ d k : ℕ, d+k = n → 0 < d → 0 < k → Lewko d →
        BoundsAt (m:=d+k) (Nik k) d r₀ c C) ∧
      (∀ d : ℕ, d+1 = n → 0 < d → Lewko d →
        BoundsAt (m:=d+1) Kak d r₀ c C) := by
  -- Start with Kakeya and include the Nikodym estimates one dimension at a time.
  suffices ∀ K : ℕ, ∃ r c C : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      (∀ d k : ℕ, k ≤ K → d+k = n → 0 < d → 0 < k → Lewko d →
        BoundsAt (m:=d+k) (Nik k) d r c C) ∧
      (∀ d : ℕ, d+1 = n → 0 < d → Lewko d →
        BoundsAt (m:=d+1) Kak d r c C) by
    obtain ⟨r, c, C, hr, hr', hc, hC, hnik, hkak⟩ := this n
    exact ⟨r, c, C, hr, hr', hc, hC, fun d k he => hnik d k (by omega) he, hkak⟩
  intro K
  induction K with
  | zero =>
    obtain ⟨r, c, C, hr, hr', hc, hC, hkak⟩ :=
      fixed_plane_dimension n 1 (fun _ => Kak) (fun _ hd hK => finite_kak hd hK)
    exact ⟨r, c, C, hr, hr', hc, hC, fun _ _ h _ _ hk => (hk.not_ge h).elim, hkak⟩
  | succ K ih =>
    obtain ⟨r, c, C, hr, hr', hc, hC, hnik, hkak⟩ := ih
    obtain ⟨s, b, B, hs, _, hb, hB, hnext⟩ :=
      fixed_plane_dimension n (K+1) (fun _ => Nik (K+1))
        (fun _ hd hK => finite_nik (Nat.succ_pos K) hd hK)
    refine ⟨min r s, min c b, max C B, lt_min hr hs, (min_le_left _ _).trans hr',
      lt_min hc hb, hC.trans_le (le_max_left _ _), ?_, ?_⟩
    · intro d k hle he hd hk hK
      rcases Nat.lt_or_eq_of_le hle with hlt | rfl
      · exact (hnik d k (Nat.le_of_lt_succ hlt) he hd hk hK).mono
          (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)
      · exact (hnext d he hd hK).mono
          (min_le_right _ _) (min_le_right _ _) (le_max_right _ _)
    · intro d he hd hK
      exact (hkak d he hd hK).mono (min_le_left _ _) (min_le_left _ _) (le_max_left _ _)

/-- The affine covering conclusion at a prescribed diameter cutoff. -/
def SweepAt (k d : ℕ) (r₀ : ℝ) : Prop :=
  ∀ (i : Fin k) (a b R M : ℝ), a < b → 0 < R → 0 < M →
    ∃ C : ℝ, 0 < C ∧ ∀ h, Gauge h →
      ∀ (A : E k →L[ℝ] E d), ‖A‖ ≤ M → ∀ (z : E d) (c : ℝ), 0 < c → c ≤ M →
      ∀ (inc : Bool) (D : Set ℝ), D.Nonempty → D ⊆ Ioc 0 r₀ →
      ∀ H : ℝ, 0 < H → ENNReal.ofReal H < series (d+k) d h D →
        ∃ t, InInterval a b t ∧ Ordered inc t ∧ ∀ U ⊆ box i a b R,
          FinCover h D (family (affinePlot A z c) U i t) (C/H^d)

private theorem SweepAt.shrink {k d : ℕ} {r s : ℝ} (hr : SweepAt k d r)
    (hs : s ≤ r) : SweepAt k d s := by
  intro i a b R M hab hR hM
  obtain ⟨C,hC,hcover⟩ := hr i a b R M hab hR hM
  exact ⟨C,hC,fun h hh A hA z c hc hcM inc D hne hD =>
    hcover h hh A hA z c hc hcM inc D hne (hD.trans (Ioc_subset_Ioc le_rfl hs))⟩

private theorem sweep_dimensions (n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ d k : ℕ, d+k = n → 0 < d → 0 < k → SweepAt k d r := by
  have aux (K : ℕ) : ∃ r : ℝ, 0 < r ∧
      ∀ d k : ℕ, k ≤ K → d+k = n → 0 < d → 0 < k → SweepAt k d r := by
    induction K with
    | zero => exact ⟨1,one_pos,fun _ _ he _ _ hk => (hk.not_ge he).elim⟩
    | succ K ih =>
      obtain ⟨r,hr,hprev⟩ := ih
      by_cases hkn : K+1 < n
      · obtain ⟨s,hs,_,hnew⟩ := lemma_four (Nat.succ_pos K) (show 0 < n - (K+1) by omega)
        refine ⟨min r s, lt_min hr hs, ?_⟩
        intro d k hk he hd hk'
        rcases Nat.lt_or_eq_of_le hk with hlt | rfl
        · exact (hprev d k (by omega) he hd hk').shrink (min_le_left _ _)
        · have hd' : d = n - (K+1) := by omega
          subst d
          exact SweepAt.shrink hnew (min_le_right _ _)
      · exact ⟨r,hr,fun d k _ he hd hk => hprev d k (by omega) he hd hk⟩
  obtain ⟨r,hr,h⟩ := aux n
  exact ⟨r,hr,fun d k he => h d k (by omega) he⟩

/-- The single dimensional cutoff used in Lemma 3.1 and Theorem 1.2. The
sweep needs no maximal inequality. The two-sided comparisons assume Lewko
in dimension d+1 for each splitting with positive d and k. -/
theorem shared_cutoff (n : ℕ) :
    ∃ r c C : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
      (∀ d k : ℕ, d+k = n → 0 < d → 0 < k → SweepAt k d r) ∧
      (∀ d k : ℕ, d+k = n → 0 < d → 0 < k → Lewko d →
        BoundsAt (m:=d+k) (Nik k) d r c C) ∧
      (∀ d : ℕ, d+1 = n → 0 < d → Lewko d →
        BoundsAt (m:=d+1) Kak d r c C) := by
  obtain ⟨r,c,C,hr,hr',hc,hC,hnik,hkak⟩ := dimension_constants n
  obtain ⟨s,hs,h⟩ := sweep_dimensions n
  exact ⟨min r s,c,C,lt_min hr hs,(min_le_left _ _).trans hr',hc,hC,
    fun d k he hd hk => (h d k he hd hk).shrink (min_le_right _ _),
    fun d k he hd hk hK => (hnik d k he hd hk hK).mono (min_le_left _ _) le_rfl le_rfl,
    fun d he hd hK => (hkak d he hd hK).mono (min_le_left _ _) le_rfl le_rfl⟩

end Gauges
