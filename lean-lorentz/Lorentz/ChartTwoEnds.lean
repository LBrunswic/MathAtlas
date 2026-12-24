import Lorentz.ChartTwoEnds.Examples

/-!
# Two boundary points in one chart, and short curves in the Cauchy slices near them (Sbierski 2312.07443, § 4.2, Steps 1 and 3)

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, the proof of Theorem 1.6, `:1158–1301` and
`:1305–1384` of `references/sbierski/text/sbierski2023c.txt`, read against the PDF (pages 15–18).

> q̃ := (f(β, 0, …, 0), β, 0, …, 0) ∈ I⁻_{g̃_n}(s̃, Ũ) ∩ J⁺_{g̃_w}(t̃, Ũ) and r̃ := (β/10, −β, 0, …, 0) ∈ I⁻_{g̃_n}(s̃, Ũ). (4.6)
> I⁺(p̃, Ũ) ∩ I⁻(s̃, Ũ) and I⁺(q̃, Ũ) ∩ I⁻(s̃, Ũ) are non-empty and neither set is contained in the other (4.7)
> there exists C > 0, depending only on δ, ε₁ > 0, such that for any t₀ > 0 sufficiently small, one can connect Im(γ₁) ∩ Σ_{t₀} to Im(γ₂) ∩ Σ_{t₀} by a smooth curve σ_{t₀} : [0, 1] → Σ_{t₀} ∖ J⁻(r, M) of length
> L(σ_{t₀}) ≤ C. (4.13)

* `ChartTwoEnds.Cones`: the outer cone for `≤`, the slope `√2`, and `≤` of `N` against `≤` of the chart. `ChartTwoEnds.Points`: **`IsPastBoundaryChart.TwoEnds`**, **`IsPastBoundaryChart.exists_twoEnds`** (Step 1).
  `ChartTwoEnds.Reentry`: (4.10), (4.9), and the futures of the two curves in `N`. `ChartTwoEnds.Slices`: `TimeOrientation.IsCauchyTime`, **`IsPastBoundaryChart.exists_slices`** (Step 3, (4.14), the limit). `ChartTwoEnds.ShortCurves`:
  **`IsPastBoundaryChart.TwoEnds.exists_short_curves`**, `exists_short_curves_off` ((4.13)), **`exists_chartTwoEnds`**. `ChartTwoEnds.Examples`: `WarpedProduct.half_instance_twoEnds`.

## The slopes

The cones of `PastBoundaryChart.ConvexChart`, for `δ ≤ 7/(32(d+1))`, have the slopes `√11/5 > 0.66` (inner) and `√39/5 < 1.25` (outer), and the print's `g̃_n`, `g̃_w` have `1/√2` and `√2`. (4.6)–(4.8) hold with the first two, with the
printed `1/10`: `β ≤ α/4` gives (4.6); (4.7) and (4.8) are `β < (5/4)(β/5)`, `β + b < (5/4)(β/10 + b/10)`, both false. (4.14) needs `39/25 < 2`: a vector with `39 |x'|² ≤ 25 x₀²` is time-like. `g̃ = m` at `p̃` is not used.

## Hypothesis checklist

| paper | here |
|---|---|
| `d ≥ 2` | carried; it is used for Proposition 2.5 only |
| `(M, g)` an FLRW spacetime with `K = -1` and the hypotheses of Theorem 1.6 | ⚠ weakened: Step 1 for any spacetime with a set met once by every inextendible time-like curve; Step 3 with a time function `T`, `IsCauchyTime`, which `t` is for every FLRW metric on `]0, ∞[ × F` with Cauchy slices |
| `ι : M → M̃` a `C⁰`-extension, `∂⁻ι(M) ≠ ∅` | carried: `IsExtensionOfClass`, `q ∈ pastBoundary` |
| `g̃_n ≺ g̃ ≺ g̃_w` | the relations are those of `g̃` in the chart; (4.6) is stated for them, by the inner cone. `C' = σ.ambientCausality` stands for `g̃_w` in (4.10) |
| (4.4), (4.12) | not stated; used inside, for `ε₁` with `‖y‖ ≤ (297/1000) ε₀` on the base |

## SCOPE (disclosed)

* Of Step 2 only its beginning is here, `TwoEnds.iUnion_Iplus_not_subset`: nothing on limit angles or on Prop 3.13. (4.10) is a hypothesis of `TwoEnds.notMem_Jminus` and of `exists_short_curves_off`, and of no other
  statement; `TwoEnds.image_Jminus_inter_subset` proves it for `N` globally hyperbolic, with push-up and a hypothesis on null cones, the causal form of Proposition 3.11; for `K = -1` the three are proved in
  `Lorentz.FlrwHyperbolicModel` and `Lorentz.FlrwHyperbolicNull`.
* (4.8) is stated as disjointness, which is what (4.9) uses; the print says « does not contain ».
* The uniform convergence is stated on the compact subsets of the base, not on the open cube, where it holds too.
* The curves are run to the future, over `]0, 1]`, through `s` at `1/2`; the print has them past-directed over `[0, 1[` from `s`. That they have no past end point is in the sense of `IsPastEnd`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
