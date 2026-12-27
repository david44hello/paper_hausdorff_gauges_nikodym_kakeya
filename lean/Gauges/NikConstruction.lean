-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.SweepDefs
public import Gauges.Compare

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

/-!
For each compact base, keep a compact relation between points and graph slopes.
At every finite stage the projection of its interior contains the base. Each stage covers the
traces in one separated window and preserves the earlier covers by inclusion.
Intersecting the compact fibers gives a single slope at each point that works for
every window and every accuracy. The traces of the limiting relation are compact.
-/

namespace NikConstruction

open Metric
variable {k d n : ℕ}

abbrev Base (k d : ℕ) := E k × E d
abbrev Mat (k d : ℕ) := E k →L[ℝ] E d
abbrev Param (k d : ℕ) := Base k d × Mat k d

set_option synthInstance.maxHeartbeats 100000 in
def joinE (k d : ℕ) : Base k d ≃L[ℝ] E (d+k) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Base, Module.finrank_prod, add_comm])

def point (p : Param k d) (u : E k) : E (d+k) :=
  joinE k d (u, p.1.2 + p.2 (u - p.1.1))

lemma continuous_point : Continuous (fun z : Param k d × E k => point z.1 z.2) := by
  unfold point
  fun_prop

/-- Reparametrize the graph by an isometry onto its direction space. -/
lemma graph_plane (x : Base k d) (A : Mat k d) {S : Set (E (d+k))}
    (h : ∀ u, u ≠ x.1 → point (x, A) u ∈ S) :
    ∃ L : E k →ₗᵢ[ℝ] E (d+k), ∀ u : E k, u ≠ 0 → joinE k d x + L u ∈ S := by
  let T : E k →ₗ[ℝ] E (d+k) :=
    (joinE k d).toLinearEquiv.toLinearMap.comp (LinearMap.id.prod A.toLinearMap)
  have hT : Function.Injective T := by
    intro a b hab
    exact congrArg Prod.fst ((joinE k d).injective (show joinE k d (a, A a) =
      joinE k d (b, A b) from hab))
  have hr : Module.finrank ℝ (LinearMap.range T) = k := by
    rw [LinearMap.finrank_range_of_inj hT, finrank_euclideanSpace_fin]
  let B : OrthonormalBasis (Fin k) ℝ (LinearMap.range T) :=
    (stdOrthonormalBasis ℝ (LinearMap.range T)).reindex (finCongr hr)
  let L := (LinearMap.range T).subtypeₗᵢ.comp B.repr.symm.toLinearIsometry
  refine ⟨L, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := (B.repr.symm u).property
  change T v = L u at hv
  have hv0 : v ≠ 0 := by
    intro he
    rw [he, map_zero] at hv
    exact hu (L.injective (hv.symm.trans (map_zero L).symm))
  rw [← hv]
  convert h (v + x.1) (by simpa using hv0) using 1
  change joinE k d x + joinE k d (v, A v) =
    joinE k d (v + x.1, x.2 + A (v + x.1 - x.1))
  rw [← map_add, add_sub_cancel_right]
  exact congrArg (joinE k d) (Prod.ext (add_comm _ _) rfl)

/-- The enlarged gauge controls both requested measures. -/
lemma null_both {h g : ℝ → ℝ} (hg : ∀ r : ℝ, 0 ≤ r → h r ≤ g r ∧ r^n ≤ g r)
    {S : Set (E n)} (hS : haus g S = 0) : haus h S = 0 ∧ volume S = 0 := by
  have hle : (haus h : Measure (E n)) ≤ haus g := by
    apply Measure.mkMetric_mono
    refine Eventually.of_forall fun r => ?_
    dsimp
    split
    · exact le_rfl
    · exact ENNReal.ofReal_le_ofReal (hg _ ENNReal.toReal_nonneg).1
  refine ⟨hle.absolutelyContinuous hS, ?_⟩
  have hvol := Measure.absolutelyContinuous_isAddHaarMeasure
    (volume : Measure (E n)) (Measure.hausdorffMeasure (Module.finrank ℝ (E n)))
  apply hvol
  have hle' : (Measure.hausdorffMeasure (Module.finrank ℝ (E n)) : Measure (E n)) ≤
      haus g := by
    rw [finrank_euclideanSpace_fin]
    apply Measure.mkMetric_mono
    refine Eventually.of_forall fun r => ?_
    dsimp
    split
    · exact le_top
    · next hr =>
        rw [ENNReal.rpow_natCast]
        have hh := ENNReal.ofReal_le_ofReal (hg r.toReal ENNReal.toReal_nonneg).2
        rwa [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr] at hh
  exact hle'.absolutelyContinuous hS

section Recursion

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Projects (Q : Set X) (V : Set (X × Y)) := ∀ x ∈ Q, ∃ y, (x, y) ∈ V

variable [LocallyCompactSpace X] [LocallyCompactSpace Y]

/-- Finitely many compact neighborhoods preserve surjectivity of the interior. -/
lemma shrink {Q : Set X} (hQ : IsCompact Q) {V : Set (X × Y)}
    (hV : IsOpen V) (hp : Projects Q V) :
    ∃ F, IsCompact F ∧ F ⊆ V ∧ Projects Q (interior F) := by
  have hK : ∀ x : Q, ∃ K : Set (X × Y), IsCompact K ∧ K ⊆ V ∧
      x.val ∈ Prod.fst '' interior K := by
    intro x
    obtain ⟨y, hy⟩ := hp x x.property
    obtain ⟨K, hc, hi, hs⟩ := exists_compact_subset hV hy
    exact ⟨K, hc, hs, (x, y), hi, rfl⟩
  choose K hKc hKs hKi using hK
  obtain ⟨t, ht⟩ := hQ.elim_finite_subcover (fun x => Prod.fst '' interior (K x))
    (fun _ => isOpenMap_fst _ isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKi _⟩)
  refine ⟨⋃ x ∈ t, K x, t.isCompact_biUnion fun x _ => hKc x,
    iUnion₂_subset fun x _ => hKs x, ?_⟩
  intro x hx
  obtain ⟨i, hi, ⟨a, b⟩, hab, rfl⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨b, interior_mono (subset_iUnion₂ (s := fun i _ => K i) i hi) hab⟩

/-- Impose countably many conditions that pass to subsets by shrinking open
relations and then taking the intersection of the resulting compact sets. -/
lemma realize [T2Space X] [T2Space Y] [Nonempty Y] {I : Type} [Countable I] [Nonempty I]
    {Q : Set X} (hQ : IsCompact Q) (P : I → Set (X × Y) → Prop)
    (hmono : ∀ i V W, V ⊆ W → P i W → P i V)
    (hstep : ∀ i V, IsOpen V → Projects Q V →
      ∃ W, IsOpen W ∧ W ⊆ V ∧ Projects Q W ∧ P i W) :
    ∃ F, IsCompact F ∧ Projects Q F ∧ ∀ i, P i F := by
  obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable I)
  let State := {F : Set (X × Y) // IsCompact F ∧ Projects Q (interior F)}
  obtain ⟨F₀, hc₀, -, hp₀⟩ := shrink (Y := Y) hQ isOpen_univ
    (fun _ _ => ⟨Classical.arbitrary Y, mem_univ _⟩)
  have nextState : ∀ n : ℕ, ∀ F : State, ∃ G : State, G.val ⊆ F.val ∧ P (e n) G.val := by
    intro n F
    obtain ⟨W, ho, hs, hp, hw⟩ := hstep (e n) _ isOpen_interior F.property.2
    obtain ⟨G, hc, hg, hpg⟩ := shrink hQ ho hp
    exact ⟨⟨G, hc, hpg⟩, hg.trans (hs.trans interior_subset), hmono _ _ _ hg hw⟩
  choose step hsub hwork using nextState
  let seq : ℕ → State := Nat.rec ⟨F₀, hc₀, hp₀⟩ step
  let F : ℕ → Set (X × Y) := fun n => (seq n).val
  have hc : ∀ n, IsCompact (F n) := fun n => (seq n).property.1
  have hcl : ∀ n, IsClosed (F n) := fun n => (hc n).isClosed
  refine ⟨⋂ n, F n, (hc 0).of_isClosed_subset (isClosed_iInter hcl) (iInter_subset _ 0),
    ?_, ?_⟩
  · intro x hx
    let fiber : ℕ → Set (X × Y) := fun n => F n ∩ Prod.fst ⁻¹' {x}
    have hclosed : IsClosed (Prod.fst ⁻¹' {x} : Set (X × Y)) :=
      isClosed_singleton.preimage continuous_fst
    have hne : ∀ n, (fiber n).Nonempty := by
      intro n
      obtain ⟨y, hy⟩ := (seq n).property.2 x hx
      exact ⟨(x, y), interior_subset hy, rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      fiber (fun n => inter_subset_inter_left _ (hsub n (seq n))) hne
      ((hc 0).inter_right hclosed) (fun n => (hcl n).inter hclosed)
    have ha : a = x := (mem_iInter.mp hab 0).2
    subst a
    exact ⟨b, mem_iInter.mpr fun n => (mem_iInter.mp hab n).1⟩
  · intro i
    obtain ⟨n, rfl⟩ := he i
    exact hmono _ _ _ (iInter_subset F (n+1)) (hwork n (seq n))

end Recursion

section Covers

variable {g : ℝ → ℝ} {D : Set ℝ} {ε : ℝ}

lemma restrict_cover {s t : Set (E n)} (hst : s ⊆ t) {δ : ℝ} (hle : δ ≤ ε)
    (hc : FinCover g D t δ) : FinCover g D s ε := by
  obtain ⟨m, x, r, hr, h, hcost⟩ := hc
  exact ⟨m, x, r, hr, fun z hz => h z (hst hz), hcost.trans hle⟩

lemma open_cover {s : Set (E n)} (hc : FinCover g D s ε) :
    ∃ W, IsOpen W ∧ s ⊆ W ∧ FinCover g D W ε := by
  obtain ⟨m, x, r, hr, h, hcost⟩ := hc
  refine ⟨⋃ i, ball (x i) (r i / 2), isOpen_iUnion fun i => isOpen_ball,
    fun z hz => mem_iUnion.mpr (h z hz), m, x, r, hr, ?_, hcost⟩
  exact fun z hz => mem_iUnion.mp hz

lemma union_cover {ι : Type} [Fintype ι] (s : ι → Set (E n)) {δ : ℝ}
    (hc : ∀ i, FinCover g D (s i) δ) (hle : Fintype.card ι * δ ≤ ε) :
    FinCover g D (⋃ i, s i) ε := by
  choose m x r hr h hcost using hc
  let J := Σ i, Fin (m i)
  let e := Fintype.equivFin J
  let a : J → E n := fun j => x j.1 j.2
  let b : J → ℝ := fun j => r j.1 j.2
  refine ⟨_, a ∘ e.symm, b ∘ e.symm, fun j => hr _ _, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨j, hj⟩ := h i z hi
    refine ⟨e ⟨i, j⟩, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    exact hj
  · calc
      _ = ∑ j : J, g (b j) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = ∑ i, ∑ j, g (r i j) := Fintype.sum_sigma _
      _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum fun i _ => hcost i
      _ ≤ ε := by simpa using hle

/-- First select finitely many patches. Only then assign their individual budgets. -/
lemma collect {X : Type} [TopologicalSpace X] {B : Set X} (hc : IsCompact B)
    (hε : 0 < ε) (P : X → Set (E n) → Prop)
    (hmono : ∀ x U V, U ⊆ V → P x U → P x V)
    (hlocal : ∀ x ∈ B, ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ W, IsOpen W ∧ FinCover g D W δ ∧ ∀ y ∈ B, y ∈ U → P y W) :
    ∃ W, IsOpen W ∧ FinCover g D W ε ∧ ∀ y ∈ B, P y W := by
  classical
  choose U ho hu hw using fun x : B => hlocal x x.property
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hu _⟩)
  let δ := ε / ((Fintype.card t : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose W hWo hWc hWp using fun i : t => hw i.val δ hd
  refine ⟨⋃ i, W i, isOpen_iUnion hWo, union_cover W hWc ?_, ?_⟩
  · calc
      _ ≤ ((Fintype.card t : ℝ) + 1) * δ := by gcongr; linarith
      _ = ε := by unfold δ; field_simp
  · intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (ht hy)
    exact hmono _ _ _ (subset_iUnion W ⟨i, hi⟩) (hWp ⟨i, hi⟩ y hy hyi)

end Covers

/-- Each window specifies a separated halfspace of base points and a compact
portion of the target box. The separation gives a uniform exterior margin. -/
structure Window (k : ℕ) where
  i : Fin k
  a : ℚ
  b : ℚ
  ρ : ℚ
  R : ℕ
  inc : Bool
  hab : (a : ℝ) < b
  hρ : (0 : ℝ) < ρ
  hR : (0 : ℝ) < R

namespace Window

instance : Countable (Window k) := by
  let f := fun w : Window k => (w.i, w.a, w.b, w.ρ, w.R, w.inc)
  have hi : Function.Injective f := by
    rintro ⟨i, a, b, ρ, R, c, _, _, _⟩ ⟨j, e, f', τ, T, c', _, _, _⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact hi.countable

lemma inhabited_of_pos (hk : 0 < k) : Nonempty (Window k) :=
  ⟨⟨⟨0, hk⟩, 0, 1, 1, 1, true, by norm_num, by norm_num, by norm_num⟩⟩

variable (w : Window k)

def side (d : ℕ) : Set (Base k d) :=
  {x | if w.inc then x.1 w.i + (w.ρ : ℝ) ≤ w.a else (w.b : ℝ) + w.ρ ≤ x.1 w.i}

def target : Set (E k) :=
  closedBall 0 (w.R : ℝ) ∩ (EuclideanSpace.proj w.i : E k →L[ℝ] ℝ) ⁻¹'
    Icc (w.a : ℝ) w.b

lemma closed_side : IsClosed (w.side d) := by
  have hc : Continuous fun x : Base k d => x.1 w.i :=
    (EuclideanSpace.proj (𝕜 := ℝ) w.i).continuous.comp continuous_fst
  unfold side
  by_cases hi : w.inc = true
  · simp only [ite_eq_left hi]
    exact isClosed_le (hc.add continuous_const) continuous_const
  · simp only [ite_eq_right hi]
    exact isClosed_le continuous_const hc

lemma compact_target : IsCompact w.target :=
  (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) w.i).continuous)

lemma subset_box : w.target ⊆ box w.i w.a w.b w.R := by
  intro u hu
  refine ⟨hu.2, fun j _ => ?_⟩
  have h : ‖u‖ ≤ w.R := by simpa using hu.1
  exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u j : |u j| ≤ ‖u‖).trans h

lemma exists_window (x : Base k d) (u : E k) (hu : u ≠ x.1) :
    ∃ w : Window k, x ∈ w.side d ∧ u ∈ w.target := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ x.1 i := by
    by_contra! h
    exact hu (by ext i; exact h i)
  obtain ⟨R, hR⟩ := exists_nat_gt ‖u‖
  have huR : u ∈ closedBall (0 : E k) (R : ℝ) := by simpa using hR.le
  have hR' := (norm_nonneg _).trans_lt hR
  rcases lt_or_gt_of_ne hi with hi | hi
  · obtain ⟨b, hub, hbx⟩ := exists_rat_btwn hi
    obtain ⟨a, -, hau⟩ := exists_rat_btwn (sub_one_lt (u i))
    obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn (sub_pos.mpr hbx)
    refine ⟨⟨i, a, b, ρ, R, false, hau.trans hub, hρ, hR'⟩, ?_, huR, hau.le, hub.le⟩
    change (b : ℝ) + ρ ≤ x.1 i
    linarith
  · obtain ⟨a, hxa, hau⟩ := exists_rat_btwn hi
    obtain ⟨b, hub, -⟩ := exists_rat_btwn (lt_add_one (u i))
    obtain ⟨ρ, hρ, hρ'⟩ := exists_rat_btwn (sub_pos.mpr hxa)
    refine ⟨⟨i, a, b, ρ, R, true, hau.trans hub, hρ, hR'⟩, ?_, huR, hau.le, hub.le⟩
    change x.1 i + (ρ : ℝ) ≤ a
    linarith

end Window

/-- Containment on a compact target is an open condition in the parameters. -/
lemma open_all {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {K : Set Y} (hK : IsCompact K) {f : X × Y → Z} (hf : Continuous f)
    {W : Set Z} (hW : IsOpen W) :
    IsOpen {x : X | ∀ y ∈ K, f (x, y) ∈ W} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨U, V, hU, -, hxu, hkv, h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hK (hW.preimage hf) (by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      obtain rfl : a = x := ha
      exact hx b hb)
  exact mem_of_superset (hU.mem_nhds (hxu rfl)) fun a ha b hb =>
    h (show (a, b) ∈ U ×ˢ V from ⟨ha, hkv hb⟩)

/-- Use the whole focused block of a sweep with an arbitrarily large budget parameter. -/
lemma small_sweep (hd : 0 < d) (hsw : Sweep k d)
    {g : ℝ → ℝ} (hg : Gauge g) (ht : ∀ r : ℝ, 0 < r → series (d+k) d g (Ioc 0 r) = ⊤)
    (w : Window k) {Φ : Base k d → E (d+k)} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ t, InInterval w.a w.b t ∧ Ordered w.inc t ∧
      FinCover g (Ioc 0 ε) (family Φ (box w.i w.a w.b w.R) w.i t) δ := by
  obtain ⟨r₀, hr₀, -, hsw⟩ := hsw
  obtain ⟨C, hC, hsw⟩ := hsw w.i w.a w.b w.R w.hab w.hR K
  let r := min ε (min r₀ (edge (0+6)))
  have hr : 0 < r := by unfold r edge; positivity
  let H := max 1 (C/δ)
  have hH : 0 < H := by unfold H; positivity
  have hcost : C / H^d ≤ δ := by
    rw [div_le_iff₀ (by positivity : 0 < H^d), mul_comm, ← div_le_iff₀ hδ]
    exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) hd.ne')
  obtain ⟨t, M, hi, ho, -, hc⟩ := hsw Φ hΦ w.inc 0 g hg (Ioc 0 r)
    (Ioc_subset_Ioc_right (min_le_right _ _)) H hH (by rw [ht r hr]; exact ENNReal.ofReal_lt_top)
  obtain ⟨m, x, b, hb, hcov, hc⟩ := hc t hi (fun _ _ _ => rfl)
  exact ⟨t, hi, ho, m, x, b, fun i => Ioc_subset_Ioc_right (min_le_left _ _) (hb i),
    hcov, hc.trans hcost⟩

section Patch

def shear (x : Base k d) (A : Mat k d) (c : ℝ) (z : Base k d) : E (d+k) :=
  joinE k d (z.1, x.2 + A (z.1 - x.1) + c • z.2)

lemma shear_lipschitz (x : Base k d) (A : Mat k d) (c : ℝ) :
    ∃ K, LipschitzWith K (shear x A c) := by
  have h₁ : LipschitzWith 1 (Prod.fst : Base k d → E k) := LipschitzWith.prod_fst
  have h₂ : LipschitzWith 1 (Prod.snd : Base k d → E d) := LipschitzWith.prod_snd
  have hA := (LipschitzWith.const x.2).add (A.lipschitzWith.comp (h₁.sub (LipschitzWith.const x.1)))
  have hC := (lipschitzWith_smul c).comp h₂
  exact ⟨_, (joinE k d).toContinuousLinearMap.lipschitzWith.comp (h₁.prodMk (hA.add hC))⟩

def tilt (i : Fin k) (A : Mat k d) (c : ℝ) (e : Digits d) : Mat k d :=
  A + (EuclideanSpace.proj i).smulRight (c • slope e)

lemma continuous_slope (hdf : DigitFacts d) : Continuous (slope (d := d)) := by
  obtain ⟨hc, ha, -⟩ := hdf.2.2 0 1 (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
  have he : slope = fun e : Digits d => evalDigit (fun _ => 0) e 1 -
      evalDigit (fun _ => 0) e 0 := by
    funext e
    rw [ha e 0 1]
    simp
  rw [he]
  exact (hc.comp (continuous_id.prodMk continuous_const)).sub
    (hc.comp (continuous_id.prodMk continuous_const))

lemma continuous_tilt (hdf : DigitFacts d) (i : Fin k) (A : Mat k d) :
    Continuous (fun z : (Base k d × ℝ) × Digits d => (z.1.1, tilt i A z.1.2 z.2)) := by
  let L : E d →L[ℝ] Mat k d :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E k) (E d) (EuclideanSpace.proj i)
  have hc := (continuous_slope hdf).comp
    (continuous_snd (X := Base k d × ℝ))
  exact continuous_fst.fst.prodMk (continuous_const.add
    (L.continuous.comp (continuous_fst.snd.smul hc)))

/-- A single perturbation scale works for all digit strings, before the sweep is chosen. -/
lemma tilt_patch (hdf : DigitFacts d) (w : Window k) (x : Base k d) (A : Mat k d)
    {V : Set (Param k d)} (hV : IsOpen V) (hx : (x, A) ∈ V) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set (Base k d), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, (∀ e, (y, tilt w.i A c e) ∈ V) ∧
        ‖c⁻¹ • (y.2 - (x.2 + A (y.1 - x.1)))‖ < (w.ρ : ℝ) := by
  let T := {z : Base k d × ℝ | ∀ e ∈ (univ : Set (Digits d)), (z.1, tilt w.i A z.2 e) ∈ V}
  have hT : IsOpen T := open_all isCompact_univ (continuous_tilt hdf w.i A) hV
  have hxT : (x, 0) ∈ T := by
    intro e _
    simpa [tilt] using hx
  have hI : IsOpen {c : ℝ | (x, c) ∈ T} :=
    hT.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hI 0 hxT
  let c := r/2
  have hc : 0 < c := half_pos hr
  have hxc : (x, c) ∈ T := hs (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc]
    exact half_lt_self hr)
  let f := fun y : Base k d => c⁻¹ • (y.2 - (x.2 + A (y.1 - x.1)))
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨c, hc, {y | (y, c) ∈ T} ∩ {y | ‖f y‖ < (w.ρ : ℝ)},
    (hT.preimage (continuous_id.prodMk continuous_const)).inter
      (isOpen_lt hf.norm continuous_const), ⟨hxc, ?_⟩, ?_⟩
  · simpa [f] using w.hρ
  · exact fun y hy => ⟨fun e => hy.1 e (mem_univ _), hy.2⟩

lemma tilted_point (hdf : DigitFacts d) (w : Window k) (x y : Base k d)
    (A : Mat k d) {c : ℝ} (hc : 0 < c) {t : ℕ → ℝ} (hi : InInterval w.a w.b t)
    {e : Digits d}
    (he : evalDigit t e (y.1 w.i) = c⁻¹ • (y.2 - (x.2 + A (y.1 - x.1)))) (u : E k) :
    point (y, tilt w.i A c e) u = shear x A c (u, evalDigit t e (u w.i)) := by
  apply congrArg (joinE k d)
  refine Prod.ext rfl ?_
  change y.2 + (A (u - y.1) + (u w.i - y.1 w.i) • c • slope e) =
    x.2 + A (u - x.1) + c • evalDigit t e (u w.i)
  rw [(hdf.2.2 _ _ _ hi).2.1 e (y.1 w.i) (u w.i), he,
    smul_add, smul_inv_smul₀ hc.ne', smul_comm c (u w.i - y.1 w.i)]
  simp only [map_sub]
  abel

/-- The exterior projection through y selects a graph inside this patch's sweep. -/
lemma local_cover (hd : 0 < d) (hsw : Sweep k d) (hdf : DigitFacts d)
    {g : ℝ → ℝ} (hg : Gauge g) (ht : ∀ r : ℝ, 0 < r → series (d+k) d g (Ioc 0 r) = ⊤)
    (w : Window k) {ε : ℝ} (hε : 0 < ε)
    {V : Set (Param k d)} (hV : IsOpen V) {x : Base k d} {A : Mat k d} (hx : (x, A) ∈ V) :
    ∃ U : Set (Base k d), IsOpen U ∧ x ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ W, IsOpen W ∧ FinCover g (Ioc 0 ε) W δ ∧
        ∀ y ∈ w.side d, y ∈ U → ∃ B, (y, B) ∈ V ∧ ∀ u ∈ w.target, point (y, B) u ∈ W := by
  obtain ⟨c, hc, U, hU, hxU, hu⟩ := tilt_patch hdf w x A hV hx
  obtain ⟨K, hK⟩ := shear_lipschitz x A c
  refine ⟨U, hU, hxU, fun δ hδ => ?_⟩
  obtain ⟨t, hi, ho, hcov⟩ := small_sweep hd hsw hg ht w hK hε hδ
  obtain ⟨W, hW, hs, hcov'⟩ := open_cover hcov
  refine ⟨W, hW, hcov', fun y hy hyU => ?_⟩
  obtain ⟨hmem, hsmall⟩ := hu y hyU
  let v := c⁻¹ • (y.2 - (x.2 + A (y.1 - x.1)))
  have hv : ∀ j, |v j| ≤ (w.ρ : ℝ) := by
    intro j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le v j).trans hsmall.le
  obtain ⟨e, he⟩ := (hdf.2.2 _ _ _ hi).2.2.2 w.inc ho (y.1 w.i) w.ρ w.hρ hy v hv
  refine ⟨tilt w.i A c e, hmem e, fun u htu => ?_⟩
  exact hs ⟨u, w.subset_box htu, e, tilted_point hdf w x y A hc hi he u⟩

end Patch

/-- Trace all selected graphs, restricting the base and target to one window. -/
def traces (w : Window k) (F : Set (Param k d)) : Set (E (d+k)) :=
  (fun z : Param k d × E k => point z.1 z.2) ''
    ((F ∩ Prod.fst ⁻¹' w.side d) ×ˢ w.target)

lemma compact_traces (w : Window k) {F : Set (Param k d)} (hc : IsCompact F) :
    IsCompact (traces w F) :=
  ((hc.inter_right (w.closed_side.preimage continuous_fst)).prod w.compact_target).image
    continuous_point

lemma traces_mono (w : Window k) {F G : Set (Param k d)} (hs : F ⊆ G) :
    traces w F ⊆ traces w G :=
  image_mono (Set.prod_mono (inter_subset_inter_left _ hs) (Subset.refl _))

/-- Apply the finite collection of local covers only on the separated side.
Outside that closed halfspace all previously allowed slopes remain available. -/
lemma refine_window (hd : 0 < d) (hsw : Sweep k d) (hdf : DigitFacts d)
    {g : ℝ → ℝ} (hg : Gauge g) (ht : ∀ r : ℝ, 0 < r → series (d+k) d g (Ioc 0 r) = ⊤)
    {Q : Set (Base k d)} (hQ : IsCompact Q) (w : Window k) {ε : ℝ} (hε : 0 < ε)
    {V : Set (Param k d)} (hV : IsOpen V) (hp : Projects Q V) :
    ∃ V', IsOpen V' ∧ V' ⊆ V ∧ Projects Q V' ∧
      FinCover g (Ioc 0 ε) (traces w V') ε := by
  let P := fun y : Base k d => fun W : Set (E (d+k)) =>
    ∃ B, (y, B) ∈ V ∧ ∀ u ∈ w.target, point (y, B) u ∈ W
  have hmono : ∀ y S T, S ⊆ T → P y S → P y T := by
    rintro y S T hST ⟨B, hB, hu⟩
    exact ⟨B, hB, fun u h => hST (hu u h)⟩
  obtain ⟨W, hW, hc, hall⟩ := collect (g := g) (D := Ioc 0 ε) (hQ.inter_right w.closed_side)
    hε P hmono (by
      intro x hx
      obtain ⟨A, hA⟩ := hp x hx.1
      obtain ⟨U, hU, hxU, h⟩ := local_cover hd hsw hdf hg ht w hε hV hA
      refine ⟨U, hU, hxU, fun δ hδ => ?_⟩
      obtain ⟨W, hW, hc, hp'⟩ := h δ hδ
      exact ⟨W, hW, hc, fun y hy => hp' y hy.2⟩)
  let good := {p : Param k d | ∀ u ∈ w.target, point p u ∈ W}
  have hopen : IsOpen good := open_all w.compact_target continuous_point hW
  refine ⟨V ∩ ((Prod.fst ⁻¹' w.side d)ᶜ ∪ good),
    hV.inter ((w.closed_side.preimage continuous_fst).isOpen_compl.union hopen),
    inter_subset_left, ?_, restrict_cover ?_ le_rfl hc⟩
  · intro x hx
    by_cases hi : x ∈ w.side d
    · obtain ⟨B, hB, hg'⟩ := hall x ⟨hx, hi⟩
      exact ⟨B, hB, Or.inr hg'⟩
    · obtain ⟨B, hB⟩ := hp x hx
      exact ⟨B, hB, Or.inl hi⟩
  · rintro z ⟨⟨p, u⟩, ⟨⟨⟨-, hp'⟩, hx⟩, hu⟩, rfl⟩
    exact (hp'.resolve_left (not_not.mpr hx)) u hu

/-- Run the countably many window and accuracy requirements on one compact base. -/
lemma compact_base (hk : 0 < k) (hd : 0 < d) (hsw : Sweep k d) (hdf : DigitFacts d)
    {g : ℝ → ℝ} (hg : Gauge g) (ht : ∀ r : ℝ, 0 < r → series (d+k) d g (Ioc 0 r) = ⊤)
    {Q : Set (Base k d)} (hQ : IsCompact Q) :
    ∃ F : Set (Param k d), IsCompact F ∧ Projects Q F ∧
      ∀ w : Window k, haus g (traces w F) = 0 := by
  have : Nonempty (Window k) := Window.inhabited_of_pos hk
  let r := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have hr : ∀ m, 0 < r m := by intro m; unfold r; positivity
  let P := fun z : Window k × ℕ => fun F : Set (Param k d) =>
    FinCover g (Ioc 0 (r z.2)) (traces z.1 F) (r z.2)
  have hmono : ∀ i V W, V ⊆ W → P i W → P i V := fun i _ _ h h' =>
    restrict_cover (traces_mono i.1 h) le_rfl h'
  obtain ⟨F, hF, hp, hP⟩ := realize hQ P hmono
    (fun i _ ho h => refine_window hd hsw hdf hg ht hQ i.1 (hr i.2) ho h)
  refine ⟨F, hF, hp, fun w => finCover_haus (by omega) hg ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  exact ⟨Ioc 0 (r m), Ioc_subset_Ioc_right hm.le,
    restrict_cover (Subset.refl _) hm.le (hP (w, m))⟩

end NikConstruction

open NikConstruction

theorem simultaneous_nik {k d : ℕ} (hk : 0 < k) (hd : 0 < d)
    (hsw : Sweep k d) (hdf : DigitFacts d) (ht : DivergentTails (d+k) d)
    {h : ℝ → ℝ} (hh : Gauge h) (hs : series (d+k) d h menu = ⊤) :
    ∃ s : Set (E (d+k)), (∃ t : ℕ → Set (E (d+k)), (∀ i, IsClosed (t i)) ∧ s = ⋃ i, t i) ∧
      haus h s = 0 ∧ volume s = 0 ∧ Punctured k s := by
  obtain ⟨g, hg, hdom, htail⟩ := ht h hh hs
  have : Nonempty (Window k) := Window.inhabited_of_pos hk
  choose F hF hp hnull using fun m : ℕ => compact_base hk hd hsw hdf hg htail
    (isCompact_closedBall (0 : Base k d) (m : ℝ))
  obtain ⟨e, he⟩ := countable_iff_exists_surjective.mp
    (inferInstance : Countable (ℕ × Window k))
  let t := fun j : ℕ => traces (e j).2 (F (e j).1)
  have hc : ∀ j, IsClosed (t j) := fun j => (compact_traces _ (hF _)).isClosed
  have hn : haus g (⋃ j, t j) = 0 := measure_iUnion_null fun j => hnull _ _
  obtain ⟨hh₀, hv₀⟩ := null_both hdom hn
  refine ⟨⋃ j, t j, ⟨t, hc, rfl⟩, hh₀, hv₀, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := (joinE k d).surjective z
  obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
  obtain ⟨A, hA⟩ := hp m x (by simpa using hm.le)
  apply graph_plane x A
  intro u hu
  obtain ⟨w, hx, htu⟩ := Window.exists_window x u hu
  obtain ⟨j, hj⟩ := he (m, w)
  refine mem_iUnion.mpr ⟨j, ?_⟩
  unfold t
  rw [hj]
  exact ⟨((x, A), u), ⟨⟨hA, hx⟩, htu⟩, rfl⟩

end Gauges
