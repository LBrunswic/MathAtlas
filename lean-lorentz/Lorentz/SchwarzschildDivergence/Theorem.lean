import Lorentz.SchwarzschildDivergence.Cases

/-!
# The distance diverges along the timelike curves of the Schwarzschild exterior with `v^* → ∞`

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. Certified:

* **`schwprop:LengthToInfty`** — Proposition 4.14, `:1000–1003`: `Lorentz.Schwarzschild.tendsto_lorentzDist_exterior`, at `n = ∞`.

The statement:

> Let $\gamma : [0,\infty) \to \Mext$ be a future directed timelike curve with $(v^* \circ \gamma)(s) \to \infty$ for $s \to \infty$. It then follows that
> $d_{\Mext}\big(\gamma(0), \gamma(s)\big) \to \infty$ for $s \to \infty$.

* **`tendsto_lorentzDist_exterior`**: the proposition, for every `d ≥ 3` and `m > 0`; the paper's curves and distance are `n = ∞`.
* `tendsto_lorentzDist_exterior_three`: `d = 3` with the coordinate `r^*(r) = r + 2m log (r/2m - 1)` of (RStar), `:683`.
* `tendsto_lorentzDist_exterior_Ici`: the same from every point `γ(s₀)` of the curve. `tendsto_lorentzDist_exterior_Ico`: over `[-1, 0)`, from every point, as `s → 0`: the hypothesis on
  the distance of `Lorentz.not_extends_of_tendsto_lorentzDist` and of `Lorentz.TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`, for Theorem 4.10.
* `isFutureDirectedCurve_of_vStar`: a timelike curve over an interval with a first point on which `v^*` is not bounded is future-directed; Theorem 4.10 does not ask the direction.
* **`exists_lt_lorentzDist_exterior`**: the general form: any interval `I`, any starting point, `v^*` not bounded along `γ`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| `γ : [0, ∞) → M_ext` future-directed timelike (Definitions 2.1, 2.2), piecewise smooth | ✓ carried at `n = ∞`; ⚠ weakened: class C^n, `n ≠ 0`, with the distance of the same class |
| `v^* → ∞` along `γ` | ✓ carried; `v^* = t + r^*`, `r^*` vanishing at some `c > r₊` in the paper, at any `c ≥ 0` here |

## SCOPE (disclosed)

* `→ ∞` is convergence to `⊤` in `[0, ∞]`. That `d` is finite in `M_ext` is not used and not proved.
* Case 1 of the paper goes through an equality (TDist), `:1031`, between a Lorentzian and a Riemannian distance. It is replaced by a curve (`exists_stretch`), and is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {n : ℕ∞ω} {c : ℝ} {I : Set ℝ} {γ : ℝ → Exterior d m}

/-- **The distance diverges along a future timelike curve of `M_ext` on which `v^*` is not bounded**, over any interval `I` and from every point `γ(s₀)`: for every `C`, after some time
`s` the distance from `γ(s₀)` is more than `C`. -/
theorem exists_lt_lorentzDist_exterior (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsFutureDirectedCurve n I γ)
    (hv : ∀ V : ℝ, ∃ s ∈ I, V < vStar d m c (γ s).1.1) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (C : ℝ) :
    ∃ s ∈ I, s₀ ≤ s ∧ ∀ s' ∈ I, s ≤ s' → ENNReal.ofReal C < (extTime d m).lorentzDist n (γ s₀) (γ s') := by
  have h := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2
  by_cases hr : ∀ R : ℝ, ∃ s ∈ I, ∀ s' ∈ I, s ≤ s' → R < (γ s').1.1.2
  · exact exists_lt_lorentzDist_of_radius_atTop hn h hr hs₀ C
  · push Not at hr
    obtain ⟨R, hR⟩ := hr
    refine exists_lt_lorentzDist_of_radius_frequently_lt hn hc h hv (R := R + 1) (fun s hs ↦ ?_) hs₀ C
    obtain ⟨s', h1, h2, h3⟩ := hR s hs
    exact ⟨s', h1, h2, h3.trans_lt (lt_add_one R)⟩

/-- **A timelike curve on which `v^*` is not bounded is future-directed**, over an interval `I` with a first point: along a past-directed one `v^*` decreases. Theorem 4.10 (`:787`) speaks of
timelike curves, Proposition 4.14 of future-directed ones. -/
theorem isFutureDirectedCurve_of_vStar (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extMetric d m).IsPiecewiseTimelikeCurve n I γ) {a : ℝ} (ha : IsLeast I a)
    (hv : ∀ V : ℝ, ∃ s ∈ I, V < vStar d m c (γ s).1.1) : (extTime d m).IsFutureDirectedCurve n I γ := by
  obtain ⟨h1, h2⟩ := (Metric.isPiecewiseTimelikeCurve_iff (extTime d m) hn).1 hγ
  refine (TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨h1, h2.resolve_right fun h3 ↦ ?_⟩
  obtain ⟨s, hs, h4⟩ := hv (vStar d m c (γ a).1.1)
  rcases (ha.2 hs).eq_or_lt with rfl | h5
  · exact lt_irrefl _ h4
  · have h6 := h3.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) ha.1 hs h5
    rw [TimeOrientation.reverse_lt_iff] at h6
    exact lt_asymm h4 (ext_lt_of_lt hc h6).2.1

/-- From every point of a curve over `[0, ∞)`: `d(γ(s₀), γ(s)) → ∞` as `s → ∞`. -/
theorem tendsto_lorentzDist_exterior_Ici (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsFutureDirectedCurve n (Ici 0) γ)
    (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) atTop atTop) {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    Tendsto (fun s ↦ (extTime d m).lorentzDist n (γ s₀) (γ s)) atTop (𝓝 ⊤) := by
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun C ↦ ?_
  obtain ⟨s, hs, -, h⟩ := exists_lt_lorentzDist_exterior hn hc hγ (fun V ↦ ((eventually_ge_atTop 0).and (hv.eventually_gt_atTop V)).exists) (mem_Ici.2 hs₀) C
  filter_upwards [eventually_ge_atTop s] with s' hs'
  simpa using h s' (le_trans (mem_Ici.1 hs) hs') hs'

/-- **Sbierski 1507.00601, Proposition 4.14.** `γ : [0, ∞) → M_ext` is a future-directed timelike curve with `v^*(γ(s)) → ∞` as `s → ∞`. Then `d(γ(0), γ(s)) → ∞` as `s → ∞`. The paper's
class of curves is `n = ∞`. -/
theorem tendsto_lorentzDist_exterior (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsFutureDirectedCurve n (Ici 0) γ)
    (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) atTop atTop) : Tendsto (fun s ↦ (extTime d m).lorentzDist n (γ 0) (γ s)) atTop (𝓝 ⊤) :=
  tendsto_lorentzDist_exterior_Ici hn hc hγ hv le_rfl

/-- **Proposition 4.14 for `d = 3`**, with the coordinate of (RStar), `:683`: `v^* = t + r + 2m log (r/2m - 1)`. -/
theorem tendsto_lorentzDist_exterior_three [Fact (3 ≤ 3)] (hn : n ≠ 0) {γ : ℝ → Exterior 3 m} (hγ : (extTime 3 m).IsFutureDirectedCurve n (Ici 0) γ)
    (hv : Tendsto (fun s ↦ (γ s).1.1.1 + ((γ s).1.1.2 + 2 * m * Real.log ((γ s).1.1.2 / (2 * m) - 1))) atTop atTop) :
    Tendsto (fun s ↦ (extTime 3 m).lorentzDist n (γ 0) (γ s)) atTop (𝓝 ⊤) := by
  have hm0 := hm.out
  refine tendsto_lorentzDist_exterior (c := 4 * m) hn (by positivity) hγ ((tendsto_atTop_add_const_right _ (-(4 * m + 2 * m * Real.log (4 * m / (2 * m) - 1))) hv).congr fun s ↦ ?_)
  have h1 : 2 * m < (γ s).1.1.2 := by rw [← rPlus_three]; exact (γ s).1.2
  rw [vStar, rStar_three (by linarith) h1.ne']
  ring

/-- **Over `[-1, 0)`, from every point**: if `v^*(γ(s)) → ∞` as `s → 0`, then `d(γ(s₀), γ(s)) → ∞` as `s → 0`, for every `s₀ ∈ [-1, 0)`. In this form the divergence excludes that `γ` extends
as a timelike curve of an extension (`TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`), for a future one-connected spacetime. -/
theorem tendsto_lorentzDist_exterior_Ico (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsFutureDirectedCurve n (Ico (-1) 0) γ)
    (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop) :
    ∀ s₀ ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (extTime d m).lorentzDist n (γ s₀) (γ s)) (𝓝[<] 0) (𝓝 ⊤) := by
  intro s₀ hs₀
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
  refine ENNReal.tendsto_nhds_top_iff_nnreal.2 fun C ↦ ?_
  obtain ⟨s, hs, -, h⟩ := exists_lt_lorentzDist_exterior hn hc hγ (fun V ↦ (h0.and (hv.eventually_gt_atTop V)).exists) hs₀ C
  filter_upwards [Ico_mem_nhdsLT hs.2] with s' hs'
  simpa using h s' ⟨hs.1.trans hs'.1, hs'.2⟩ hs'.1

end Schwarzschild
end Lorentz
