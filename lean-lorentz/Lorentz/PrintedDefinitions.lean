import Lorentz.PrintedDefinitions.Basic
import Lorentz.PrintedDefinitions.Remark
import Lorentz.PrintedDefinitions.Theorems
import Lorentz.PrintedDefinitions.Examples

/-!
# The definitions of Sbierski's § 2 and Def 3.5 as printed, in vacuum

Target T-loc-vacuum-definitions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). Source: Sbierski, *On the existence of a maximal
Cauchy development* (arXiv:1309.7591). Marked: Definitions 2.1, 2.2, 2.3, 2.4 and 3.5, in `PrintedDefinitions.Basic`.

* `PrintedDefinitions.Basic`: initial data (`VacuumData`), Defs 2.1 (`GHD`), 2.2 (`GHD.IsExtension`), 2.3 (`GHD.IsCGHD`), 2.4 (`GHD.IsCGHDIn`), 3.5
  (`GHD.IsCorrespondingBoundaryPoints`).
* `PrintedDefinitions.Remark`: Remark 2.5: the isometry classes, the diffeomorphism invariance, the two notions of common development.
* `PrintedDefinitions.Theorems`: Theorems 2.7, 2.8, 3.4, 3.6, 3.13 on these definitions, from Theorem 2.6 as printed; without this hypothesis, but for
  Theorem 2.8, in `Lorentz/VacuumUniqueness/Theorems.lean`.
* `PrintedDefinitions.Examples`: Minkowski's data and half-spaces; the isometries of Remark 2.5 must commute with the embeddings of the data.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
