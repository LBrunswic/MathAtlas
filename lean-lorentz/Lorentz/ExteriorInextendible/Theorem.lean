import Lorentz.ExteriorOneConnected
import Lorentz.SchwarzschildDivergence
import Lorentz.MinkowskiInextendible

/-!
# No C⁰-extension of the Schwarzschild exterior through the end `v^* → ∞`

Programme target T-loc-schw-exterior-inextendible (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. Certified:

* **`schwthm:Exterior`** — Theorem 4.10, `:785–788`, proof `:1077–1079`: `Lorentz.Schwarzschild.sbierski_theorem_4_10`.

The statement:

> There does not exist a $C^0$-extension $\iota : \Mext \hookrightarrow \tilde{M}$  and a timelike curve $\gamma : [-1, 0) \to \Mext$ with $(v^* \circ \gamma)(s) \to \infty$ for
> $s \nearrow 0$ such that $\iota \circ \gamma : [-1,0) \to \tilde{M}$ can be extended as a timelike curve to $[-1,0]$.

* **`sbierski_theorem_4_10`**: the theorem, for every `d ≥ 3` and `m > 0`, for `M̃` in any universe and over any model space.
* `sbierski_theorem_4_10_three`: `d = 3`, with `r^*(r) = r + 2m log (r/2m - 1)` of (RStar), `:683`.
* `exterior_not_extends`: the same for one given C^k-extension, `k ≥ 0`.

## The proof

`v^*` decreases along past-directed curves, so `γ` is future-directed (`isFutureDirectedCurve_of_vStar`). By Proposition 4.14 `d(γ(r), γ(s)) → ∞` as `s → 0`, for every `r`
(`tendsto_lorentzDist_exterior_Ico`). By Proposition 4.12 `M_ext` is future one-connected (`exterior_isFutureOneConnected`). Steps 1.1–1.3 and 3 of the proof of Theorem 3.1 are, for any
future one-connected spacetime, `TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried, `[Fact (3 ≤ d)]`, `[Fact (0 < m)]` |
| `ι : M_ext → M̃` a C⁰-extension (Definition 2.15; `M̃` not asked to be time-orientable, `:417`) | ✓ carried, `IsCkExtension` with `k = 0` |
| `γ : [-1, 0) → M_ext` a timelike curve (Definition 2.1), no direction given | ✓ carried, `IsPiecewiseTimelikeCurve` with `n = ∞` |
| `v^* → ∞` along `γ` | ✓ carried; `r^*` vanishes at some `c > r₊` in the paper, at any `c ≥ 0` here |
| the extension of `ι ∘ γ` to `[-1, 0]` is a timelike curve | ✓ carried, with `n = ∞` |

## SCOPE (disclosed)

* The curves are piecewise smooth, the paper's class; other classes are not here.
* The end point of the extended curve is not asked to be outside `ι(M_ext)`; the paper does not ask it either.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Filter Topology
open scoped Manifold ContDiff Lorentz.WarpedProduct Lorentz.Schwarzschild

noncomputable section

namespace Lorentz

namespace Schwarzschild

universe u v

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Theorem 4.10 for a given C^k-extension** `ι : M_ext → M̃` (Definition 2.15), `k ≥ 0`: if `γ : [-1, 0) → M_ext` is a timelike curve with `v^*(γ(s)) → ∞` as `s → 0`, then `ι ∘ γ` does
not extend to `[-1, 0]` as a timelike curve. -/
theorem exterior_not_extends {g : Metric E M} {k : ℕ∞} {ι : Exterior d m → M} (h : (extTime d m).IsCkExtension g k ι) {c : ℝ} (hc : 0 ≤ c) {γ : ℝ → Exterior d m}
    (hγ : (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ) (hv : Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  have h0 : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Ico (-1 : ℝ) 0 := Ico_mem_nhdsLT (by norm_num)
  have h1 : (extTime d m).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ :=
    isFutureDirectedCurve_of_vStar (by simp) hc hγ (isLeast_Ico (by norm_num)) fun V ↦ (h0.and (hv.eventually_gt_atTop V)).exists
  exact h.not_extends_of_tendsto_lorentzDist (exterior_isFutureOneConnected (k := ⊤) (by simp)) h1 (tendsto_lorentzDist_exterior_Ico (by simp) hc h1 hv)

variable (d m) in
/-- **Sbierski 1507.00601, Theorem 4.10.** There are no C⁰-extension `ι : M_ext → M̃` and timelike curve `γ : [-1, 0) → M_ext` with `v^*(γ(s)) → ∞` as `s → 0` such that `ι ∘ γ` extends to
`[-1, 0]` as a timelike curve. `(M̃, g̃)` is any Lorentzian manifold with a continuous metric, in any universe, with no time orientation. -/
theorem sbierski_theorem_4_10 {c : ℝ} (hc : 0 ≤ c) (g : Metric E M) : ¬ ∃ (ι : Exterior d m → M) (γ : ℝ → Exterior d m), (extTime d m).IsCkExtension g 0 ι ∧
    (extMetric d m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop ∧
      ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) :=
  fun ⟨_, _, h, hγ, hv, h'⟩ ↦ exterior_not_extends h hc hγ hv h'

/-- **Theorem 4.10 for `d = 3`**, with the coordinate of (RStar), `:683`: `v^* = t + r + 2m log (r/2m - 1)`. -/
theorem sbierski_theorem_4_10_three [Fact (3 ≤ 3)] (g : Metric E M) : ¬ ∃ (ι : Exterior 3 m → M) (γ : ℝ → Exterior 3 m), (extTime 3 m).IsCkExtension g 0 ι ∧
    (extMetric 3 m).IsPiecewiseTimelikeCurve ∞ (Ico (-1) 0) γ ∧
      Tendsto (fun s ↦ (γ s).1.1.1 + ((γ s).1.1.2 + 2 * m * Real.log ((γ s).1.1.2 / (2 * m) - 1))) (𝓝[<] 0) atTop ∧
        ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  rintro ⟨ι, γ, h, hγ, hv, h'⟩
  have hm0 := hm.out
  refine exterior_not_extends (c := 4 * m) h (by positivity) hγ ((tendsto_atTop_add_const_right _ (-(4 * m + 2 * m * Real.log (4 * m / (2 * m) - 1))) hv).congr fun s ↦ ?_) h'
  have h1 : 2 * m < (γ s).1.1.2 := by rw [← rPlus_three]; exact (γ s).1.2
  rw [vStar, rStar_three (by linarith) h1.ne']
  ring

end Schwarzschild

end Lorentz
