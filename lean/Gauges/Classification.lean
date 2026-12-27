-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Gauges.Main
public import Gauges.LogCriterion
public import Gauges.OneDiameter

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Gauges

variable {k d : ℕ}

private theorem sigma_of_zero {n : ℕ} {h : ℝ → ℝ} {s : Set (E n)}
    (hs : haus h s = 0) : SigmaFiniteOn h s := by
  exact ⟨fun _ => s, fun _ hx => mem_iUnion.mpr ⟨0,hx⟩, fun _ => hs ▸ bot_lt_top⟩

theorem punctured_iff (hk : 0 < k) (hd : 0 < d) (hK : Lewko d)
    {h : ℝ → ℝ} (hh : Gauge h) :
    (∃ s : Set (E (d+k)), haus h s = 0 ∧ Punctured k s) ↔ series (d+k) d h menu = ⊤ := by
  let : NeZero k := ⟨hk.ne'⟩
  constructor
  · rintro ⟨s,hs,hP⟩
    by_contra h
    obtain ⟨x,hx⟩ := (nik_null hk hd hK hh (lt_top_iff_ne_top.mpr h)
      (sigma_of_zero hs)).exists
    obtain ⟨L,hL⟩ := hP x
    have hz : volume ({0}ᶜ : Set (E k)) = 0 :=
      measure_mono_null (fun u hu => hL u hu) (hx L)
    have he : volume (univ : Set (E k)) = 0 := by
      refine measure_mono_null (t:={0} ∪ {0}ᶜ) (by simp) ?_
      exact measure_union_null (measure_singleton _) hz
    exact (Metric.measure_ball_pos volume (0 : E k) one_pos).not_ge
      ((measure_mono (subset_univ _)).trans_eq he)
  · intro hs
    obtain ⟨s,_,hz,_,hp⟩ := punctured_example hk hd hh hs
    exact ⟨s,hz,hp⟩

theorem kak_iff (hd : 0 < d) (hK : Lewko d) {h : ℝ → ℝ} (hh : Gauge h) :
    (∃ s : Set (E (d+1)), Kak s ∧ haus h s = 0) ↔ series (d+1) d h menu = ⊤ := by
  constructor
  · rintro ⟨s,hk,hs⟩
    by_contra h
    have : NeZero (surface (d+1)) := by
      refine ⟨fun hz => ?_⟩
      have hv : 0 < surface (d+1) univ := sphere_pos d
      simp [hz] at hv
    obtain ⟨ω,hω,hw⟩ := ((kak_null hd hK hh (lt_top_iff_ne_top.mpr h)
      (sigma_of_zero hs)).and (OAI.MeasureTheory.Kakeya.ae_sphereMeasure_norm (d+1))).exists
    obtain ⟨x,hx⟩ := hk.2 ω hw
    have hzero : volume (Icc (-(1/2:ℝ)) (1/2)) = 0 :=
      measure_mono_null (fun t ht => hx t ht) (hω x)
    norm_num [Real.volume_Icc] at hzero
  · exact compact_example hd hh

theorem log_punctured_iff (hk : 0 < k) (hd : 0 < d) (hK : Lewko d)
    {h : ℝ → ℝ} (hh : Gauge h) (a b : ℝ)
    (hform : ∀ᶠ r : ℝ in 𝓝[>] 0, h r = r^(d+k) * (Real.log (1/r))^a *
          (Real.log (Real.log (1/r)))^b) :
    (∃ s : Set (E (d+k)), haus h s = 0 ∧ Punctured k s) ↔
      a < d ∨ (a = d ∧ b ≤ d) :=
  (punctured_iff hk hd hK hh).trans (log_criterion (by omega) hd hh a b hform)

def SingleDiameter {n : ℕ} (d : ℕ) (P : Set (E n) → Prop) : Prop :=
  ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ ≤ 1/2 ∧ 0 < c ∧ 0 < C ∧
    ∀ h, Gauge h → ∀ r ∈ Ioc 0 r₀,
      let z := h r / (r^n * Real.log (1/r)^d)
      ENNReal.ofReal (c*z) ≤ infCost P h {r} ∧
      infCost P h {r} ≤ ENNReal.ofReal (C*z)

theorem one_diameter (hd : 0 < d) (hK : Lewko d) :
    (∀ k : ℕ, 0 < k → SingleDiameter (n:=d+k) d (Nik k)) ∧
    SingleDiameter (n:=d+1) d Kak :=
  ⟨fun _ hk => singleton_comparison (by omega) hd _ (finite_nik hk hd hK),
    singleton_comparison (by omega) hd _ (finite_kak hd hK)⟩

end Gauges
