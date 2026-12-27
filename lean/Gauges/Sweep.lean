-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Allocate
public import Gauges.Placement
public import Gauges.Focus
public import Gauges.BlockCover
public import Gauges.DigitsProof

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {n k d : ℕ}

/-- Combine finite covers, retaining each of the selected diameters. -/
private theorem assemble {h : ℝ → ℝ} {D : Set ℝ} {s : Finset ℕ} {A : Set (E n)}
    (T : ℕ → Set (E n)) (r B : ℕ → ℝ) (hD : ∀ j ∈ s, r j ∈ D)
    (hc : ∀ j ∈ s, FinCover h {r j} (T j) (B j))
    (hu : ∀ y ∈ A, ∃ j ∈ s, y ∈ T j) {M : ℝ} (hb : ∑ j ∈ s, B j ≤ M) :
    FinCover h D A M := by
  classical
  choose m x ρ hρ hcov hcost using fun i : ↥s => hc i i.property
  let J := Σ i : ↥s, Fin (m i)
  let e := Fintype.equivFin J
  let a : J → E n := fun j => x j.1 j.2
  let b : J → ℝ := fun j => ρ j.1 j.2
  have hdiam (j : J) : b j ∈ D := by
    have he : b j = r j.1 := hρ j.1 j.2
    rw [he]
    exact hD _ j.1.property
  refine ⟨_, a ∘ e.symm, b ∘ e.symm, fun j => hdiam _, ?_, ?_⟩
  · intro y hy
    obtain ⟨j, hj, ht⟩ := hu _ hy
    obtain ⟨l, hl⟩ := hcov ⟨j,hj⟩ y ht
    refine ⟨e ⟨⟨j,hj⟩,l⟩, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, e.symm_apply_apply]
    exact hl
  · calc
      _ = ∑ j : J, h (b j) := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = ∑ i : ↥s, ∑ j, h (ρ i j) := Fintype.sum_sigma _
      _ ≤ ∑ i : ↥s, B i := Finset.sum_le_sum fun i _ => hcost i
      _ = ∑ i ∈ s, B i := Finset.sum_coe_sort s B
      _ ≤ M := hb

private theorem price (hd : 0 < d) {h : ℝ → ℝ} (hh : Gauge h)
    {C H ℓ r : ℝ} (hC : 0 < C) (hH : 0 < H) (hl : 0 < ℓ) (hr : 0 < r)
    (j : ℕ) (hw : H / 2 * ℓ ≤ weight n d h j r) :
    C * ℓ^(d+1) * h r / (((2:ℝ)^j)^d * r^n) ≤
      C * 2^d / H^d * ℓ := by
  have hhr := hh.pos r hr
  have hpow := pow_le_pow_left₀ (by positivity) hw d
  unfold weight at hpow
  rw [mul_pow, div_pow, mul_pow, ← Real.rpow_mul_natCast (by positivity),
      one_div, inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0), Real.rpow_one] at hpow
  have hpos : 0 < (2:ℝ)^d := by positivity
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_div_iff₀ hpos hhr] at hpow
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
  convert mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hl.le) using 1 <;> ring

/-- Lemma 3.1 with precise control of which entries affect the cover. -/
theorem sweep (hk : 0 < k) (hd : 0 < d) : Sweep k d := by
  obtain hblock := block_cover hk hd (digit_facts d)
  refine ⟨edge 12, by unfold edge; positivity, ?_, ?_⟩
  · unfold edge
    exact pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)
  intro i a b R hab hR K
  obtain ⟨C,hC,hfit⟩ := hblock i a b R hab hR K
  refine ⟨C * 2^d, by positivity, ?_⟩
  intro Φ hΦ inc N h hh D hD H hH hs
  obtain ⟨s,r,ℓ,hsum,hr⟩ := allocate (by omega) hd hh hD hH hs
  have hl (j) (hj : j ∈ s) : 0 < ℓ j :=
    lt_of_lt_of_le (by positivity : 0 < 1/(2:ℝ)^j) (hr j hj).2.2.2.1
  obtain ⟨p,t,M,ht,ho,hM,hp,hcover⟩ := place (N:=N) hsum
    (fun j hj => ⟨(hr j hj).1,(hr j hj).2.1,hl j hj⟩) hab inc
  refine ⟨t,M,ht,ho,hM,?_⟩
  intro t' ht' he
  let T j := family Φ (cellBox i (p j) ((b-a)*ℓ j) R) i t'
  let B j := C * ℓ j ^ (d+1) * h (r j) / (((2:ℝ)^j)^d * r j ^ (d+k))
  refine assemble (s:=s) T r B (fun j hj => (hr j hj).2.2.1.1) ?_ ?_ ?_
  · intro j hj
    obtain ⟨ha,hb,hlow,hhigh,hf⟩ := hp j hj
    have hf' : focus t' inc (depth j) (p j) ((b-a)*ℓ j) := by
      intro q hq
      rw [he _ (by omega) (by omega)]
      exact hf q hq
    obtain ⟨hj12,_,hrj,hlj,_⟩ := hr j hj
    exact hfit Φ hΦ h hh j hj12 (r j) hrj.2 (p j) (ℓ j) ha hb hlj t' ht'
      (concentration hj12 hab ha hb hlj ht' hf')
  · rintro y ⟨u,hu,ε,rfl⟩
    obtain ⟨j,hj,hp'⟩ := hcover (u i) hu.1
    exact ⟨j,hj,u,⟨hp',hu.2⟩,ε,rfl⟩
  · calc
      _ ≤ ∑ j ∈ s, C*2^d / H^d * ℓ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨_,_,hrj,_,hw⟩ := hr j hj
        exact price hd hh hC hH (hl j hj) (hD hrj.1).1 j hw
      _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]

end Gauges
