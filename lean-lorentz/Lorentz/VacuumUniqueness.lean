import Lorentz.VacuumUniqueness.Local
import Lorentz.VacuumUniqueness.Theorems
import Lorentz.VacuumUniqueness.Examples

/-!
# Uniqueness for the vacuum Einstein equations, and Sbierski's theorems without a cited hypothesis

Target T-loc-vacuum-local-uniqueness (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). Marked: Theorems 2.7, 3.4, 3.6 and 3.13, in `Theorems`. Source: Sbierski, *On the existence of
a maximal Cauchy development* (arXiv:1309.7591), Theorems 2.6 (second half), 2.7, 3.4, 3.6, 3.13.

* `Local`: two smooth Ricci-flat metrics with the same `(ḡ, k̄)` near a point of a spacelike hypersurface are isometric near it
  (`Metric.IsSpacelikeHypersurface.exists_isometry_of_sameDataAt`); **`vacuumLocalUniqueness`**, **`vacuumCommonDevelopment`**: the second half of Theorem 2.6.
* `Theorems`: Theorems 2.7, 3.4, 3.6, 3.13 on the printed definitions, `GHD.exists_isExtension`, `GHD.existsUnique_isMCGHD`, `GHD.IsCGHDIn.exists_larger`,
  `GHD.IsMCGHD.not_corresponding`; Theorem 2.8 for initial data that have a development, `GHD.exists_isMGHD`.
* `Examples`: two developments of Kasner's data on a cube, neither an extension of the other; Minkowski space is the maximal GHD of the flat data.

## SCOPE (disclosed)

* The first half of Theorem 2.6, the existence of a development for all data that satisfy the constraint equations, is not proved; Theorem 2.8 as printed needs it.
* Smooth metrics, `Ric = 0`, finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
