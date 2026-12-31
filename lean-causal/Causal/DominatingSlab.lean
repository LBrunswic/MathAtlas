import Causal.DominatingSlab.Growth
import Causal.DominatingSlab.Length
import Causal.DominatingSlab.Normed
import Causal.DominatingSlab.Riemannian
import Causal.DominatingSlab.RunDist
import Causal.DominatingSlab.Slab
import Causal.DominatingSlab.Strip

/-!
# Domination on a slab: a bound on the speed gives a static causality, whose slices are Cauchy surfaces

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes: `lectures/ett/16-dominating.tex`,
section « On a slab ». This module imports the others, and has no declaration.

| the text | theorem |
|---|---|
| `def:speed-cones` | `Slab.speedCone`; on `I × E`, `mem_speedCone_normedSlab` |
| `thm:slab` (1) | `Slab.leNested_staticCausality`, `Slab.exists_static_leNested`; `leNested_static_normedSlab`; `leNested_static_manifoldSlab`, **`exists_static_leNested_manifoldSlab`** |
| `thm:slab` (2) | `Slab.isCauchySurface_slice`; `isCauchySurface_slice_normedSlab`; **`isCauchySurface_slice_manifoldSlab`** |
| `thm:slab` (3), without the energy criterion | `Slab.eq_of_determined`; `eq_of_determined_normedSlab`; **`eq_of_determined_manifoldSlab`** |
| `ex:too-fast`, `ex:growing` | `Causal.Model.DominatingSlab` |

* `Strip`: a strip of a static spacetime over a complete geodesic space, its slices, and the slower causalities.
* `RunDist`, `Growth`: the distance `d'` of the speed `ω(ρ)`, as the smallest time of a path.
* `Length`: Hopf–Rinow for the distances given by lengths.
* `Slab`: the theorem, for `N` with a norm of the velocities which controls the distance.
* `Normed`, `Riemannian`: the two cases, `N` a normed space of finite dimension, and `N` a complete Riemannian manifold.

## Hypothesis checklist

| the text | here |
|---|---|
| `N` connected, `h` complete, class `C^∞` | ✓ or ⚠ weakened: see `Causal.DominatingSlab.Riemannian` |
| `I` an open interval, `λ`, `ω` continuous and positive, `∫ 1/ω = ∞` | ✓ see `Causal.DominatingSlab.Slab` and `Growth` |
| (2): a continuous vector field in `C` | ⚠ weakened: no fibre of `C` is empty |
| (3): a symmetric system whose energy current is in the cones | ⚠ replaced: `u` is determined by the past and by the future for the causality of `C` |

## SCOPE (disclosed)

* (3) for a symmetric system needs `thm:energy`, which says that the causality of `C` dominates the system at `u`; it is not here.
* The distance `d'` is the smallest time of a path at the speed `ω(ρ)`; that it is the infimum of the lengths for `ω(ρ)⁻² h` is by hand (`RunDist`, SCOPE).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
