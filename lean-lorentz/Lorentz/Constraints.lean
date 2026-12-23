import Lorentz.Constraints.Calculus
import Lorentz.Constraints.GaussCodazzi
import Lorentz.Constraints.Tensor
import Lorentz.Constraints.Hypersurface
import Lorentz.Constraints.Development
import Lorentz.Constraints.Examples

/-!
# The vacuum constraint equations of initial data `(ḡ, k̄)`

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked. Source: Sbierski,
arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:353–358` (the constraint equations), `:403` (Theorem 2.6).

| module | what |
|---|---|
| `Constraints/Calculus` | trace, norm, scalar curvature, divergence of fields of bilinear forms on a normed space; `d tr k = tr ∇k`; naturality |
| `Constraints/GaussCodazzi` | the equations of Gauss and Codazzi for a map `f : K → E` of codimension one, and their contractions |
| `Constraints/Tensor` | `R̄`, `tr k̄`, `|k̄|²`, `div k̄`, `d tr k̄` of `InitialData`, in every chart; `InitialData.SatisfiesVacuumConstraints` |
| `Constraints/Hypersurface` | the data induced on a spacelike hypersurface; those induced by a Ricci-flat metric satisfy the constraints |
| `Constraints/Development` | Theorem 2.6 as printed, a proposition; Theorems 2.7 and 2.8 as printed from it |
| `Constraints/Examples` | the flat data and those of the hyperboloid satisfy the constraints; two families that do not |

## SCOPE (disclosed)

* Theorem 2.6 (Choquet-Bruhat 1952) is not proved here. Its second half is proved in `Lorentz/VacuumUniqueness/`; its first half, existence, is cited.
* Vacuum only, without a cosmological constant. Data and metrics are smooth, manifolds of finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
