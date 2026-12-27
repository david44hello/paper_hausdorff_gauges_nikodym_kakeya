-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs
public import Gauges.External.Projective
public import Gauges.Compare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

namespace KakConstruction

open OAI.Geometry.Nikodym

variable {d : ℕ}

/-- The sweep parameter becomes the zeroth coordinate of the segment. -/
private def join (p : E 1 × E d) : E (d+1) :=
  projectiveJoin d (p.2, p.1 0)

private theorem lipschitz_join : LipschitzWith 2 (join (d := d)) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [join, dist_eq_norm, ← map_sub, NNReal.coe_ofNat]
  apply (projectiveJoin_norm_le d _).trans
  have h : |p.1 0 - q.1 0| ≤ ‖p.1 - q.1‖ := PiLp.norm_apply_le (p.1 - q.1) 0
  change ‖p.2 - q.2‖ + |p.1 0 - q.1 0| ≤ 2 * ‖p - q‖
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  linarith [le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
    le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]

private def patch (d : ℕ) (b : ℕ → ℝ) : Set (E (d+1)) :=
  family join (box 0 (-(1/2)) (1/2) 1) 0 b

private theorem mem_patch {b : ℕ → ℝ} {y : E (d+1)} :
    y ∈ patch d b ↔ ∃ ε : Digits d, ∃ x ∈ Icc (-(1/2 : ℝ)) (1/2),
      y = projectiveJoin d (evalDigit b ε x, x) := by
  constructor
  · rintro ⟨u, hu, ε, rfl⟩
    exact ⟨ε, u 0, hu.1, rfl⟩
  · rintro ⟨ε, x, hx, rfl⟩
    refine ⟨WithLp.toLp 2 (fun _ => x), ⟨hx, ?_⟩, ε, rfl⟩
    exact fun j hj => (hj (Subsingleton.elim _ _)).elim

private theorem compact_patch (hdf : DigitFacts d) {b : ℕ → ℝ}
    (hb : InInterval (-(1/2)) (1/2) b) : IsCompact (patch d b) := by
  let f : Digits d × ℝ → E (d+1) := fun p => projectiveJoin d (evalDigit b p.1 p.2, p.2)
  have hf : Continuous f :=
    (projectiveJoin d).continuous.comp ((hdf.2.2 _ _ b hb).1.prodMk continuous_snd)
  have he : patch d b = f '' (univ ×ˢ Icc (-(1/2)) (1/2)) := by
    ext y
    rw [mem_patch]
    constructor
    · rintro ⟨ε, x, hx, rfl⟩
      exact ⟨(ε, x), ⟨mem_univ _, hx⟩, rfl⟩
    · rintro ⟨⟨ε, x⟩, ⟨_, hx⟩, rfl⟩
      exact ⟨ε, x, hx, rfl⟩
  rw [he]
  exact (isCompact_univ.prod isCompact_Icc).image hf

/-- When the zeroth coordinate is maximal in absolute value, the direction
can be obtained by scaling a digit slope with a unit zeroth coordinate. -/
private theorem segment_patch (hdf : DigitFacts d) {b : ℕ → ℝ}
    (hb : InInterval (-(1/2)) (1/2) b) (ω : E (d+1)) (hω : ‖ω‖ = 1)
    (hmax : ∀ i, |ω i| ≤ |ω 0|) :
    ∃ x : E (d+1), ∀ t ∈ Icc (-(1/2 : ℝ)) (1/2), x + t • ω ∈ patch d b := by
  have h0 : ω 0 ≠ 0 := by
    intro hz
    have : ω = 0 := by
      ext i
      exact abs_nonpos_iff.mp (by simpa [hz] using hmax i)
    simp [this] at hω
  have h1 : |ω 0| ≤ 1 := (PiLp.norm_apply_le ω 0).trans hω.le
  let v : E d := WithLp.toLp 2 fun i => ω i.succ / ω 0
  have hv : ∀ i, |v i| ≤ 1 := by
    intro i
    change |ω i.succ / ω 0| ≤ 1
    rw [abs_div, div_le_iff₀ (abs_pos.mpr h0), one_mul]
    exact hmax _
  obtain ⟨ε, hε⟩ := hdf.1 v hv
  refine ⟨projectiveJoin d (evalDigit b ε 0, 0), ?_⟩
  intro t ht
  refine mem_patch.mpr ⟨ε, t * ω 0, ?_, ?_⟩
  · apply abs_le.mp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h1).trans (abs_le.mpr ht)
  · rw [(hdf.2.2 _ _ b hb).2.1 ε 0 (t * ω 0), sub_zero, hε]
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      change evalDigit b ε 0 i + t * ω i.succ =
        evalDigit b ε 0 i + (t * ω 0) * (ω i.succ / ω 0)
      field_simp

private def swap (i : Fin (d+1)) : E (d+1) ≃ₗᵢ[ℝ] E (d+1) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 i)

private def full (d : ℕ) (b : ℕ → ℝ) : Set (E (d+1)) :=
  ⋃ i : Fin (d+1), swap i '' patch d b

private theorem kak_full (hdf : DigitFacts d) {b : ℕ → ℝ}
    (hb : InInterval (-(1/2)) (1/2) b) : Kak (full d b) := by
  refine ⟨isCompact_iUnion fun i => (compact_patch hdf hb).image (swap i).continuous, ?_⟩
  intro ω hω
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |ω j|)
    Finset.univ_nonempty
  have hmax : ∀ j, |(swap i).symm ω j| ≤ |(swap i).symm ω 0| := by
    intro j
    unfold swap
    rw [LinearIsometryEquiv.piLpCongrLeft_symm]
    change |ω (Equiv.swap 0 i j)| ≤ |ω (Equiv.swap 0 i 0)|
    rw [Equiv.swap_apply_left]
    exact hi _ (Finset.mem_univ _)
  obtain ⟨x, hx⟩ := segment_patch hdf hb ((swap i).symm ω)
    (by rw [LinearIsometryEquiv.norm_map, hω]) hmax
  refine ⟨swap i x, fun t ht => mem_iUnion.mpr ⟨i, x + t • (swap i).symm ω, hx t ht, ?_⟩⟩
  rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply]

/-- Use the same ball list once in each isometric copy. -/
private theorem cover_full {b : ℕ → ℝ} {h : ℝ → ℝ} {D : Set ℝ} {B : ℝ}
    (hc : FinCover h D (patch d b) B) :
    FinCover h D (full d b) ((d+1 : ℕ) * B) := by
  obtain ⟨N, x, r, hr, hx, hcost⟩ := hc
  let e : Fin ((d+1)*N) ≃ Fin (d+1) × Fin N := finProdFinEquiv.symm
  refine ⟨(d+1)*N, fun j => swap (e j).1 (x (e j).2), fun j => r (e j).2,
    fun j => hr (e j).2, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hy
    obtain ⟨j, hj⟩ := hx z hz
    refine ⟨e.symm (i, j), ?_⟩
    simpa only [Equiv.apply_symm_apply, (swap i).isometry.dist_eq] using hj
  · calc
      _ = ∑ p : Fin (d+1) × Fin N, h (r p.2) := e.sum_comp (fun p => h (r p.2))
      _ = (d+1 : ℕ) * ∑ j, h (r j) := by simp [Fintype.sum_prod_type]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcost (by positivity)

/-- A single block of entries suffices for all the coordinate patches. -/
private theorem sweep_full (hd : 0 < d) (hsw : Sweep 1 d) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < C ∧
    ∀ (N : ℕ) (h : ℝ → ℝ), Gauge h → ∀ D : Set ℝ,
    D ⊆ Ioc 0 (min r₀ (edge (N+6))) →
    ∀ H : ℝ, 0 < H → ENNReal.ofReal H < series (d+1) d h D →
    ∃ (t : ℕ → ℝ) (M : ℕ), InInterval (-(1/2)) (1/2) t ∧ N < M ∧
      ∀ t' : ℕ → ℝ, InInterval (-(1/2)) (1/2) t' →
        (∀ l, N ≤ l → l < M → t' l = t l) →
        FinCover h D (full d t') (C / H^d) := by
  obtain ⟨r₀, hr, hr', sw⟩ := hsw
  obtain ⟨C, hC, hcov⟩ := sw 0 (-(1/2)) (1/2) 1 (by norm_num) zero_lt_one 2
  refine ⟨r₀, (d+1 : ℕ) * C, hr, hr',
    mul_pos (Nat.cast_pos.mpr (hd.trans (Nat.lt_succ_self _))) hC, ?_⟩
  intro N h hh D hD H hH hseries
  obtain ⟨t, M, ht, _, hM, hc⟩ :=
    hcov join lipschitz_join true N h hh D hD H hH hseries
  refine ⟨t, M, ht, hM, fun t' ht' hagree => ?_⟩
  rw [mul_div_assoc]
  exact cover_full (hc t' ht' hagree)

/-- Concatenate disjoint blocks. At stage k we ask for a witness to P k,
starting at the first unused index, then keep just the prescribed entries. -/
private theorem realize_blocks {a b : ℝ} {P : ℕ → (ℕ → ℝ) → Prop}
    (hs : ∀ k N : ℕ, ∃ (t : ℕ → ℝ) (M : ℕ), InInterval a b t ∧ N < M ∧
      ∀ u : ℕ → ℝ, InInterval a b u →
        (∀ l, N ≤ l → l < M → u l = t l) → P k u) :
    ∃ u : ℕ → ℝ, InInterval a b u ∧ ∀ k, P k u := by
  choose t M ht hM hP using hs
  let N : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 M
  have hN : StrictMono N := strictMono_nat_of_lt_succ fun k => hM k (N k)
  have intervals (l : ℕ) : ∃ i, N i ≤ l ∧ l < N (i+1) := by
    obtain ⟨i, _, hi⟩ :=
      hN.tendsto_atTop.exists_le_lt_succ (a := 0) (x := l) (Nat.zero_le _)
    exact ⟨i, hi⟩
  choose i hleft hright using intervals
  let u := fun l => t (i l) (N (i l)) l
  have hu : InInterval a b u := fun l => ht (i l) (N (i l)) l
  refine ⟨u, hu, fun k => hP k (N k) u hu ?_⟩
  intro l hl hl'
  change l < N (k+1) at hl'
  have he : i l = k := by
    apply le_antisymm
    · exact Nat.le_of_lt_succ (hN.lt_iff_lt.mp ((hleft l).trans_lt hl'))
    · exact Nat.le_of_lt_succ (hN.lt_iff_lt.mp (hl.trans_lt (hright l)))
  simp only [u, he]

end KakConstruction

open KakConstruction

theorem kak_upper {d : ℕ} (hd : 0 < d)
    (hsw : Sweep 1 d) (hdf : DigitFacts d) : Upper (n:=d+1) Kak d := by
  obtain ⟨r₀, C, hr, hr', hC, sw⟩ := sweep_full hd hsw
  have hedge : 0 < edge (0+6) := by unfold edge; positivity
  refine ⟨min r₀ (edge (0+6)), C, lt_min hr hedge,
    (min_le_left _ _).trans hr', hC, ?_⟩
  intro h hh D hD H hH hs
  obtain ⟨b, _, hb, _, hc⟩ := sw 0 h hh D hD H hH hs
  exact ⟨full d b, kak_full hdf hb, hc b hb (fun _ _ _ => rfl)⟩

theorem simultaneous_kak {d : ℕ} (hd : 0 < d)
    (hsw : Sweep 1 d) (hdf : DigitFacts d) (ht : DivergentTails (d+1) d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+1) d h menu = ⊤) :
    ∃ s : Set (E (d+1)), Kak s ∧ haus h s = 0 := by
  obtain ⟨g, hg, hdom, htails⟩ := ht h hh hs
  obtain ⟨r₀, C, hr, _, _, sw⟩ := sweep_full hd hsw
  let δ : ℕ → ℝ := fun k => 1 / (k + 1 : ℝ)
  let P := fun k b => ∃ D : Set ℝ, D ⊆ Ioc 0 (δ k) ∧ FinCover h D (full d b) (δ k)
  have blocks : ∀ k N : ℕ, ∃ (t : ℕ → ℝ) (M : ℕ),
      InInterval (-(1/2)) (1/2) t ∧ N < M ∧
      ∀ b : ℕ → ℝ, InInterval (-(1/2)) (1/2) b →
        (∀ l, N ≤ l → l < M → b l = t l) → P k b := by
    intro k N
    have hδ : 0 < δ k := by unfold δ; positivity
    let r := min (δ k) (min r₀ (edge (N+6)))
    have hr' : 0 < r := lt_min hδ (lt_min hr (by unfold edge; positivity))
    let H := max 1 (C / δ k)
    have hH : 1 ≤ H := le_max_left _ _
    have hH' := zero_lt_one.trans_le hH
    have hcost : C / H^d ≤ δ k :=
      (div_le_comm₀ (pow_pos hH' _) hδ).mpr
        ((le_max_right _ _).trans (le_self_pow₀ hH hd.ne'))
    have hD : Ioc 0 r ⊆ Ioc 0 (min r₀ (edge (N+6))) :=
      fun _ hx => ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
    obtain ⟨t, M, ht, hM, hc⟩ := sw N g hg (Ioc 0 r) hD H hH'
      (by rw [htails r hr']; exact ENNReal.ofReal_lt_top)
    refine ⟨t, M, ht, hM, ?_⟩
    intro b hb hagree
    obtain ⟨m, x, ρ, hρ, hx, hsum⟩ := hc b hb hagree
    refine ⟨Ioc 0 r, fun _ hy => ⟨hy.1, hy.2.trans (min_le_left _ _)⟩,
      m, x, ρ, hρ, hx, ?_⟩
    exact (Finset.sum_le_sum fun i _ => (hdom (ρ i) (hρ i).1.le).1).trans
      (hsum.trans hcost)
  obtain ⟨b, hb, hc⟩ := realize_blocks blocks
  refine ⟨full d b, kak_full hdf hb, finCover_haus (Nat.succ_pos _) hh ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨D, hD, m, x, ρ, hρ, hx, hsum⟩ := hc k
  exact ⟨D, fun _ hy => ⟨(hD hy).1, (hD hy).2.trans hk.le⟩,
    m, x, ρ, hρ, hx, hsum.trans hk.le⟩

end Gauges
