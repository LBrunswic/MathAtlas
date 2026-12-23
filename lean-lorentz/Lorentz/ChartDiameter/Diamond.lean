import Lorentz.TimelikeDiameter

/-!
# The timelike diameter of a diamond is the distance of its vertices

Target T-loc-c0-chart-diameter (`programme/roadmap.toml`; layer 3, model C0). No label is marked: this is a sentence of the proof
of `schwthm:MinkInex`, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:538–542`:

> Clearly, we have $\mathrm{diam}_t\Big(I^-\big(0, (-\varepsilon, \varepsilon)^{d+1}\big) \cap I^+\big((-s_0, 0, \ldots, 0),
> (-\varepsilon, \varepsilon)^{d+1}\big)\Big) = d_{(-\varepsilon, \varepsilon)^{d+1}}\big((-s_0, 0, \ldots, 0),0\big)$

It holds in every time-oriented Lorentzian manifold with a continuous metric, for any two points `x`, `y`:

* `TimeOrientation.timelikeDiamond τ hn x y`: the open set `I⁺(x, M) ∩ I⁻(y, M)`, Definition 2.2.
* `TimeOrientation.timelikeDiam_timelikeDiamond`: its timelike diameter, as a spacetime with the restricted metric (Definition
  2.9), is `d(x, y)`.
* `TimeOrientation.restrict_timelikeDiamond_lorentzDist`: between two points of the diamond its distance is that of `M`; so the
  supremum of the distances of `M` between points of the diamond is the same number
  (`iSup_lorentzDist_timelikeDiamond`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| the box of the chart, `x = (-s₀, 0, …, 0)`, `y = 0` | ⚠ weakened: any manifold and points; if `x ≪ y` fails both sides are `0` |
| continuous metric | ✓ carried |
| piecewise smooth curves | ⚠ weakened: piecewise of class C^n, `n ≠ 0` |

## SCOPE (disclosed)

* « `diam_t` of the diamond » can be read with the distance of the diamond or with that of the box; the two agree, and both are here.
* `≤` is the reverse triangle inequality; for `≥` a curve from `x` to `y`, whose ends are not in the diamond, is shortened at both
  ends, and its length is the limit. The supremum need not be attained.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {a b : ℝ} {c : ℝ → M}

/-- **The length of a curve is the limit of the lengths of its shortenings** `[a + η, b - η]`, `η → 0⁺`. -/
theorem Metric.tendsto_lorentzLength_shorten (hn : n ≠ 0) (hab : a < b) (hc : IsPiecewiseContMDiff E n (Icc a b) c) :
    Tendsto (fun η ↦ g.lorentzLength c (a + η) (b - η)) (𝓝[>] 0) (𝓝 (g.lorentzLength c a b)) := by
  have hint := Metric.intervalIntegrable_speed (g := g) hn hab.le hc
  have hF : ContinuousOn (fun x ↦ ∫ t in a..x, g.speedOn c univ t) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b) (f := g.speedOn c univ) (μ := volume)
      (by rwa [uIcc_of_le hab.le, ← intervalIntegrable_iff_integrableOn_Icc_of_le hab.le])
    rwa [uIcc_of_le hab.le] at h1
  have hL : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b →
      g.lorentzLength c x y = (∫ t in a..y, g.speedOn c univ t) - ∫ t in a..x, g.speedOn c univ t := by
    intro x y hx hxy hy
    rw [Metric.lorentzLength_eq hxy, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxy]
    refine (intervalIntegral.integral_interval_sub_left ?_ ?_).symm
    · exact hint.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le (hx.trans hxy)]; exact Icc_subset_Icc le_rfl hy)
    · exact hint.mono_set (by rw [uIcc_of_le hab.le, uIcc_of_le hx]; exact Icc_subset_Icc le_rfl (hxy.trans hy))
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo 0 ((b - a) / 2) := Ioo_mem_nhdsGT (by linarith)
  have h1 : Tendsto (fun η : ℝ ↦ b - η) (𝓝[>] 0) (𝓝[Icc a b] b) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ ↦ b - η) (𝓝 0) (𝓝 (b - 0)) := (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with η hη using ⟨by linarith [hη.2, hη.1], by linarith [hη.1]⟩
  have h2 : Tendsto (fun η : ℝ ↦ a + η) (𝓝[>] 0) (𝓝[Icc a b] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ ↦ a + η) (𝓝 0) (𝓝 (a + 0)) := (continuous_const.add continuous_id).tendsto 0
      rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev] with η hη using ⟨by linarith [hη.1], by linarith [hη.2, hη.1]⟩
  rw [hL le_rfl hab.le le_rfl]
  refine Tendsto.congr' ?_ (((hF b (right_mem_Icc.2 hab.le)).tendsto.comp h1).sub
    ((hF a (left_mem_Icc.2 hab.le)).tendsto.comp h2))
  filter_upwards [hev] with η hη
  exact (hL (by linarith [hη.1]) (by linarith [hη.2]) (by linarith [hη.1])).symm

namespace TimeOrientation

variable [IsManifold 𝓘(ℝ, E) n M]

variable (τ) in
/-- The **chronological diamond** `I⁺(x, M) ∩ I⁻(y, M)`, an open set. -/
def timelikeDiamond (hn : n ≠ 0) (x y : M) : Opens M :=
  ⟨τ.timelikeFuture n x ∩ τ.timelikePast n y,
    (isOpen_timelikeFuture_and_timelikePast hn x).1.inter (isOpen_timelikeFuture_and_timelikePast hn y).2⟩

theorem coe_timelikeDiamond (hn : n ≠ 0) (x y : M) :
    (τ.timelikeDiamond hn x y : Set M) = τ.timelikeFuture n x ∩ τ.timelikePast n y := rfl

theorem mem_timelikeDiamond (hn : n ≠ 0) {x y p : M} :
    p ∈ τ.timelikeDiamond hn x y ↔ τ.CurveLt n x p ∧ τ.CurveLt n p y :=
  and_congr Iff.rfl (curveGt_iff_curveLt hn)

theorem CurveLt.trans (hn : n ≠ 0) {x y z : M} (h : τ.CurveLt n x y) (h' : τ.CurveLt n y z) : τ.CurveLt n x z :=
  (curveLt_iff hn).2 (τ.causality.lt_trans ((curveLt_iff hn).1 h) ((curveLt_iff hn).1 h'))

/-- A timelike curve between two points of the diamond stays in it. -/
theorem mapsTo_timelikeDiamond (hn : n ≠ 0) {x y : M} (hab : a < b) (hc : τ.IsFutureDirectedCurve n (Icc a b) c)
    (ha : c a ∈ τ.timelikeDiamond hn x y) (hb : c b ∈ τ.timelikeDiamond hn x y) :
    MapsTo c (Icc a b) (τ.timelikeDiamond hn x y) := by
  have h1 := ((isFutureDirectedCurve_iff hn).1 hc).2
  have hlt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → τ.CurveLt n (c s) (c t) := fun s hs t ht hst ↦
    (curveLt_iff hn).2 (h1.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
  intro t ht
  rcases ht.1.eq_or_lt with rfl | h2
  · exact ha
  rcases ht.2.eq_or_lt with rfl | h3
  · exact hb
  exact (mem_timelikeDiamond hn).2 ⟨((mem_timelikeDiamond hn).1 ha).1.trans hn (hlt _ (left_mem_Icc.2 hab.le) _ ht h2),
    (hlt _ ht _ (right_mem_Icc.2 hab.le) h3).trans hn ((mem_timelikeDiamond hn).1 hb).2⟩

/-- **Between two points of the diamond, its distance is the distance of `M`.** -/
theorem restrict_timelikeDiamond_lorentzDist (hn : n ≠ 0) (x y : M) (p q : τ.timelikeDiamond hn x y) :
    (τ.restrict (τ.timelikeDiamond hn x y)).lorentzDist n p q = τ.lorentzDist n p.1 q.1 := by
  refine le_antisymm (restrict_lorentzDist_le hn p q) (lorentzDist_le fun σ hσ h0 h1 ↦ ?_)
  have h2 := ofReal_lorentzLength_le_restrict hn zero_lt_one hσ
    (mapsTo_timelikeDiamond hn zero_lt_one hσ (h0 ▸ p.2) (h1 ▸ q.2))
  have e0 : (⟨σ 0, h0 ▸ p.2⟩ : τ.timelikeDiamond hn x y) = p := Subtype.ext h0
  have e1 : (⟨σ 1, h1 ▸ q.2⟩ : τ.timelikeDiamond hn x y) = q := Subtype.ext h1
  rwa [e0, e1] at h2

/-- **« Clearly »** (`:538–542`), in any time-oriented Lorentzian manifold with a continuous metric: the timelike diameter of the
diamond `I⁺(x) ∩ I⁻(y)`, with the restricted metric, is `d(x, y)`. -/
theorem timelikeDiam_timelikeDiamond (hn : n ≠ 0) (x y : M) :
    (τ.restrict (τ.timelikeDiamond hn x y)).timelikeDiam n = τ.lorentzDist n x y := by
  refine le_antisymm (timelikeDiam_le_iff.2 fun p q ↦ ?_) (lorentzDist_le ?_)
  · rw [restrict_timelikeDiamond_lorentzDist hn]
    by_cases h : τ.CurveLt n p.1 q.1
    · have h1 := (mem_timelikeDiamond hn).1 p.2
      have h2 := (mem_timelikeDiamond hn).1 q.2
      calc τ.lorentzDist n p.1 q.1 ≤ τ.lorentzDist n x p.1 + τ.lorentzDist n p.1 q.1 := le_add_self
        _ ≤ τ.lorentzDist n x q.1 := lorentzDist_add_le hn h1.1 h
        _ ≤ τ.lorentzDist n x q.1 + τ.lorentzDist n q.1 y := le_self_add
        _ ≤ τ.lorentzDist n x y := lorentzDist_add_le hn h2.1 h2.2
    · rw [lorentzDist_of_not_mem h]; exact zero_le
  · rintro σ hσ rfl rfl
    have h1 := ((isFutureDirectedCurve_iff hn).1 hσ).2
    refine le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      (Metric.tendsto_lorentzLength_shorten hn zero_lt_one h1.isPiecewiseContMDiff)) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η hη
    have hη1 : 0 + η < 1 - η := by linarith [hη.2]
    have hsub : Icc (0 + η) (1 - η) ⊆ Icc 0 1 := Icc_subset_Icc (by linarith [hη.1]) (by linarith [hη.1])
    have h2 : τ.IsFutureDirectedCurve n (Icc (0 + η) (1 - η)) σ := (isFutureDirectedCurve_iff hn).2
      ⟨⟨_, left_mem_Icc.2 hη1.le, _, right_mem_Icc.2 hη1.le, hη1.ne⟩, h1.mono hsub ordConnected_Icc⟩
    have h3 : MapsTo σ (Icc (0 + η) (1 - η)) (τ.timelikeDiamond hn (σ 0) (σ 1)) := fun t ht ↦
      (mem_timelikeDiamond hn).2
        ⟨(curveLt_iff hn).2 (h1.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (by simp) (hsub ht) (by linarith [ht.1, hη.1])),
          (curveLt_iff hn).2 (h1.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (hsub ht) (by simp) (by linarith [ht.2, hη.1]))⟩
    exact (ofReal_lorentzLength_le_restrict hn hη1 h2 h3).trans (lorentzDist_le_timelikeDiam _ _)

/-- The other reading of « `diam_t` of the diamond », with the distance of `M`: the same number. -/
theorem iSup_lorentzDist_timelikeDiamond (hn : n ≠ 0) (x y : M) :
    ⨆ (p : τ.timelikeDiamond hn x y) (q : τ.timelikeDiamond hn x y), τ.lorentzDist n p.1 q.1 = τ.lorentzDist n x y := by
  rw [← timelikeDiam_timelikeDiamond hn, timelikeDiam]
  simp only [restrict_timelikeDiamond_lorentzDist hn]

end TimeOrientation

end Lorentz
