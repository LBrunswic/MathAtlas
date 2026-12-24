import Lorentz.FlrwHyperbolicDistance.Examples

/-!
# The distance in the early slices between two directions, `K = -1` (Sbierski 2312.07443, Proposition 3.13)

Programme target T-loc-flrw-hyperbolic-distance (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:932–1035` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

> **Proposition 3.13.** […] any (d + 1)-dimensional FLRW spacetime (M, g) […] with K = −1 and without particle horizons. Moreover, assume the scale factor satisfies a(t) · e^{∫_t^1 dt′/a(t′)} → ∞ for t → 0. […] Let
> γᵢ : (0, 1] → M, i = 1, 2, be two future directed and past inextendible timelike curves parametrised by the time coordinate t with lim_{s→0} u(γᵢ(s)) > −∞ for i = 1, 2 and lim_{s→0} ω(γᵢ(s)) = ωᵢ ∈ S^{d−1} with
> ω₁ ≠ ω₂. Finally, let q ∈ M be a point with Im(γᵢ) ⊆ M ∖ J⁻(q, M) for i = 1, 2. We then have d_{Σ_{t₀} ∖ J⁻(q,M)}(γ₁(t₀), γ₂(t₀)) → ∞ for t₀ → 0. (`:932–950`)

* `FlrwHyperbolicDistance.Angle`: `hypDir p`, the angle around `p`; the angular part of the length of a curve of a slice.
* `FlrwHyperbolicDistance.Distance`: **`WarpedProduct.sbierski_prop_3_13`**, the proposition; `WarpedProduct.flrwHyp_length_gt`, a bound for each curve; **`WarpedProduct.flrwHyp_length_integral_gt`**, the form of the proof of
  Theorem 1.6; `WarpedProduct.noParticleHorizons_of_growth`.
* `FlrwHyperbolicDistance.Examples`: `WarpedProduct.sq_instance`, `a(t) = t²`.

## Hypothesis checklist

| paper | here |
|---|---|
| `K = -1`, `M_{-1} = ℝ^d` | carried: `hypMetric V`, `V` a finite-dimensional inner product space |
| `d ≥ 2` | ⚠ not asked |
| `a > 0`, C², `a → 0` | ⚠ weakened: `a > 0` continuous |
| no particle horizons | carried: `NoParticleHorizons`. With `a → 0` it follows from the next one (`noParticleHorizons_of_growth`); here `a → 0` is not asked, so it is kept |
| `a(t) e^{∫_t^1 dt'/a} → ∞` | carried |
| polar normal coordinates centred at `p` | carried: `hypDir p`, by `hypForm_hypPolarMap_at` and `hypDir_hypPolarMap` |
| `γᵢ` over `]0, 1]`, parametrised by `t` | carried in `sbierski_prop_3_13`; time-like and any parameter in `flrwHyp_length_integral_gt` |
| `γᵢ` time-like and past inextendible (`sbierski_prop_3_13`), `lim u > -∞`, `Im γᵢ` off `J⁻(q)` | ⚠ not asked. If an end point is in `J⁻(q)` there is no curve and the distance is `∞` |
| `ω(γᵢ) → ωᵢ`, `ω₁ ≠ ω₂` | carried |
| `Σ_{t₀} ∖ J⁻(q)` with the induced metric | carried: `pathEDist` for the speed `√g(v, v)`, over the piecewise smooth curves of the spacetime that stay in the set |

## The proof, against the print

The print replaces `J⁻(q)` by `J⁻((t_p, p)) ⊆ J⁻(q)` (`:960–961`); here `cosh d(x, x_q) ≤ 2 cosh d(p, x) cosh d(p, x_q)` gives a bound on `r` from `J⁻(q)` itself, with a smaller constant. The distance of `ω₁`, `ω₂` on the sphere is replaced by
the chord.

## SCOPE (disclosed)

* `WarpedProduct.flrwHyp_length_integral_gt` is for curves smooth on `[0, 1]`; `flrwHyp_length_gt` is for piecewise smooth ones, with the length in `[0, ∞]`.
* That the limits `ωᵢ` exist is not here (Proposition 3.8).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
