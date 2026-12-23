import Lorentz.C0Extension.Extension
import Lorentz.C0Extension.Cauchy
import Lorentz.C0Extension.Examples
import Lorentz.C0Extension.Universe

/-!
# Extensions and Cauchy hypersurfaces of Sbierski's paper on Schwarzschild, as printed

Target T-loc-c0-extension (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`. This module only gathers four others.
Marked: Definition 2.15 and Lemma 2.17, in `C0Extension.Extension`. Definition 2.12 is not marked: OQ-114.

* `C0Extension.Extension`: Definition 2.15 (`:403–411`), C^k-extensions, with no time orientation on the extension, and Lemma 2.17 (`:425–428`), a
  timelike curve that leaves `ι(M)`.
* `C0Extension.Cauchy`: Definition 2.12 (`:369–377`), Cauchy hypersurfaces and « globally hyperbolic », with the comparison to ETT's notion.
* `C0Extension.Examples`: instances of both, among them an extension that is not time-orientable and a smooth Cauchy hypersurface with a null piece.
* `C0Extension.Universe`: extendibility does not depend on the universes.

## SCOPE (disclosed)

* Remark 2.16 is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
