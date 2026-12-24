import Causal.Cone.Chart
import Causal.Remarks.SingularCone.Model
import Causal.Remarks.SingularCone.Flat
import Causal.Remarks.SingularCone.Order
import Causal.Remarks.SingularCone.Time
import Causal.Remarks.SingularCone.Misner
import Causal.Remarks.SingularCone.Manifold

/-!
# The singular flat spacetimes as closed cone fields

Target `T-loc-singular-cone-hull` (`programme/roadmap.toml`; layer 3, model `E_{≥0}`; DEC-343, the layer of cone field causality). No label of ETT is certified; cited:
`defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

The smooth structure is that of `Causal.Remarks.SingularSmooth`: `(t, r e^{2πiθ/κ})` on `E_κ`, `(τ, r e^{iθ})` on `E₀`. The causal cones are given on the regular part, by the flat
charts; the cone on the singular line is their closed hull, in the sense of Bernard–Suhr (arXiv 1512.08410, Definition 1.3).

| | what | where |
|---|---|---|
| (1) | the hull on the line is `|w| ≤ max(1, 2π/κ) dt` on `E_κ`, `|w| ≤ 2 dτ` on `E₀`; it is regular at every point | `hull_modelVec`, `modelField_isRegular`, `mem_modelCone_zero_iff` |
| | off the line the cones are those of the flat charts | `mem_modelCone_iff_flat` |
| (2) | the `≤` of its curves is that of ETT, on every open set | `modelField_le_iff` |
| (3) | on `E_κ` a cone pair gives `≤` and `≪`, line included, for every `κ > 0` | `massivePair_causality` |
| | on `E₀` no open cone fits on the line; off it the arcs give `≪` | `e0_openConeField_eq_empty`, `e0Pair_lt_iff` |
| (4) | at a Misner point, in the analogous coordinates `(x, T e^{2πiφ/β})`, the hull is the whole tangent space | `hull_misner_eq_univ` |
| (5) | on every `E_{≥0}`-manifold: the hull is regular, and its `≤` is that of ETT, on every open set | `hull_isRegular`, `hull_le_iff` |

## SCOPE (disclosed)

* No theorem of Bernard–Suhr is used or cited as a hypothesis: no Lyapunov function, no smooth Cauchy temporal function here.
* **The hull on the line depends on the smooth structure at the line**, and the regular part does not determine this structure. All the results are for the cylindrical coordinates,
  `AxisChange.refl`, the structure of the source of the models. By hand, in others:
  - on `E_κ` in `(t + r, z)` (`AxisChange.shear`), the vector `dt = 1`, `dr = -1` becomes `(0, -e)`, in every direction `e`: the hull is the whole tangent space on the line. In
    `(t + c r, z)` it is regular for `|c| < 1` only; on `E₀`, in `(τ + c r, z)`, for `c > -1/2` only;
  - on the Misner cone in `(x + 2T, z)` the hull is regular, and its curves relate the points of the line (`SingularCone.Misner`, SCOPE).

  So the regularity of the hull separates `E_{≥0}` from the Misner points in the cylindrical coordinates, not among all smooth structures.
* `≪` at a point of a BTZ line, for a cone pair, is an open question (OQ-217); nothing here decides it. `≪` is not globalised to an `E_{≥0}`-manifold.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
