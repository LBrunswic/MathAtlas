import Lorentz.ConeSplitting.Examples

/-!
# The smooth splitting of a hyperbolic closed cone field (Bernard–Suhr, Corollary 1.8)

Programme target T-cone-smooth-splitting (`programme/roadmap.toml`; DEC-343). **No label is marked**: the source is not ledgered. Source: P. Bernard, S. Suhr, *Lyapounov functions of closed cone fields*,
arXiv 1512.08410, read against the PDF (p. 8).

> **Corollary 1.8.** Let (M, C) be globally hyperbolic. Then there exists a manifold N and a diffeomorphism ψ : M → ℝ × N whose first component is a steep time function on M.

| file | what |
|---|---|
| `ConeSplitting.Flow` | a smooth field `V` in an open cone field with `dT(V) = 1`; its flow is complete if `|dρ(V)| ≤ 1`, `ρ` proper |
| `ConeSplitting.Level` | `N = T⁻¹(0)`, a smooth hypersurface; `M ≅ ℝ × N` by the flow |
| `ConeSplitting.Theorem` | **`ConePair.exists_smooth_splitting`**, `ConePair.exists_smooth_splitting_timelike`, the converse `IsConeSplitting.isHyperbolic`, `TimeOrientation.exists_smooth_splitting` |
| `ConeSplitting.Examples` | Minkowski's cones; a field with a splitting and none along causal lines (`fork_splitting`, `fork_no_causal_splitting`) |

## The lines

The field `∇τ/|∇τ|²` of the source is not causal in general, and the source does not say that the lines are. Here `V` is chosen in an open cone field `Ω`, by a partition of unity: `V ∈ Ω`, `dT(V) = 1` is a convex condition.

* The lines are timelike for the pair, if its open cones are nowhere empty; so for a Lorentzian metric.
* In general they are timelike for any open cone field `Ω ⊇ C` chosen in advance.
* They cannot be asked to have their velocity in `C`: a closed cone field, hyperbolic and nowhere empty, may contain no continuous vector field. For a pair whose open cones are nowhere empty this obstruction does not occur.

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| `C` globally hyperbolic: hyperbolic, with nowhere empty cones | ✓ `IsHyperbolic`, `hne` |
| `M` a smooth manifold, second countable | ✓ of class C^∞, Hausdorff, sigma-compact, without boundary, not asked connected |
| « steep » for a complete Riemannian metric | ⚠ another form: `dT > 0` and `|dρ| ≤ dT` on the cones, `ρ` smooth and proper (`Causal.IsSteep`; the comparison is in the SCOPE of `Causal.Cone.Time.Steep`, by hand) |
| « there exists a manifold N » | ✓ `N = T⁻¹(0)`, `Lorentz.RegularLevel`, modelled on any `K` with `dim K + 1 = dim M` |
| the flow is complete since `|V| ≤ 1` for a complete metric | ⚠ by the proper `ρ`: a line stays in a compact set in a finite time |

## SCOPE (disclosed)

* The pinned mathlib has no regular value theorem; the smooth structure of a level is that of `Lorentz.Hypersurface.LevelSet`, for which the inclusion is an immersion and an embedding.
* The converse is `IsConeSplitting.isHyperbolic`: a splitting whose first component is steep makes `C` hyperbolic. Nothing is stated for a product whose levels are Cauchy surfaces and whose first component is not asked to be steep.
* « If M is contractible, it is diffeomorphic to a Euclidean space » (p. 8) is not here.
* The singular flat spacetimes (`Causal.Remarks.SingularCone`) are covered when their closed cones are hyperbolic, in the smooth structure in which the cone field is given; no instance is written here, and nothing is said of
  the singular lines being lines of the splitting: that is `T-loc-singular-smooth-splitting`, in lean-causal, with another field.
* For a continuous metric `T` is a Cauchy time function of `TimeOrientation.coneCausality`; for a C² metric this is `TimeOrientation.causality` (`causality_eq_coneCausality`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
