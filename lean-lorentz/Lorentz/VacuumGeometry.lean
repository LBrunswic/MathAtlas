import Lorentz.VacuumGeometry.Opens
import Lorentz.VacuumGeometry.Geometry
import Lorentz.VacuumGeometry.Maximal
import Lorentz.VacuumGeometry.Complete
import Lorentz.VacuumGeometry.Flat
import Lorentz.VacuumGeometry.SlabsIn
import Lorentz.VacuumGeometry.FirstJet
import Lorentz.VacuumGeometry.JetData
import Lorentz.VacuumGeometry.TimelikeData

/-!
# The maximal globally hyperbolic development for smooth metrics of a class with local uniqueness

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked in these files.
Sbierski (arXiv:1309.7591), Theorems 2.7 and 2.8, from the abstract theorem `Causal.CBG.cbg`, for a class `P` of smooth
Lorentzian metrics that is local, kept by isometries, passes to open subsets, and has local uniqueness (a named hypothesis,
which for `Ric = 0` is a theorem, `vacuumLocalUniqueness`).

| module | what |
|---|---|
| `Opens` | `PassesToOpens`; the structure induced on an open subset |
| `Geometry` | **`classGeometry`, the `Causal.CBG.KGeometry` of the class** |
| `Maximal` | **the common extension and the maximal development of a globally hyperbolic spacetime of the class** |
| `Complete` | a geodesically complete development is the maximal one |
| `Flat` | the flat metrics: no hypothesis on the class; the half-space `{t < a}`, whose maximal development is Minkowski space |
| `SlabsIn` | points whose causal slabs over a Cauchy surface lie in an open set (model-free) |
| `FirstJet` | the same first jet along two hypersurfaces; one morphism near the whole hypersurface |
| `JetData` | **the common extension and the maximal development for data given by a first jet on a hypersurface** |
| `TimelikeData` | the same with the Cauchy surfaces of the paper's proofs, by timelike curves |

The theorems for the class `Ric = 0` are in `Lorentz/Ricci/Vacuum.lean`.

What separates these from the printed theorems: the data `(ḡ, k̄)`, with which they are in
`Lorentz/InitialData.lean`, and, for Theorem 2.8, the first half of Theorem 2.6, cited.
The Cauchy surfaces are ETT's; `TimelikeData` has those of the paper's proofs, by timelike curves. See the SCOPE of `Maximal` and of `JetData`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
