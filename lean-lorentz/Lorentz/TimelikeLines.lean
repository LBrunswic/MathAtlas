import Lorentz.TimelikeLines.Append
import Lorentz.TimelikeLines.EndPoints
import Lorentz.TimelikeLines.Instance
import Lorentz.TimelikeLines.IntegralCurves
import Lorentz.TimelikeLines.Lemma470
import Lorentz.TimelikeLines.MaximalCurves

/-!
# The integral curves of a timelike field, and ERS Lemma 4.70

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3, model `quasilinear`).

* `Append`: model-free; a causal curve with a causal end point is extensible.
* `IntegralCurves`: `fieldLines T`, the causality of the integral curves of a field, its gluing, and
  `InextensibleNestedOn` in any causality that contains its curves.
* `MaximalCurves`: maximal integral curves; a timelike one meets a Cauchy hypersurface; the direct proof of 4.70.
* `Lemma470`: (4.62) and ERS Lemma 4.70 for `g(u, du)`.
* `EndPoints`: an inextensible causal curve of a C² metric has no end point.
* `Instance`: a metric depending on `u` and `du`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
