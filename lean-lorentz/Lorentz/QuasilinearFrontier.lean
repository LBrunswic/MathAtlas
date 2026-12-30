import Lorentz.QuasilinearFrontier.Abstract
import Lorentz.QuasilinearFrontier.Component
import Lorentz.QuasilinearFrontier.Metric
import Lorentz.QuasilinearFrontier.Ers
import Lorentz.QuasilinearFrontier.Examples

/-!
# ERS, Theorem 4.64, Step 2: the frontier of a common development below a point of `U₁ ∩ U₂` stays in `U₂`

Programme target T-loc-quasilinear-frontier (`programme/roadmap.toml`; layer 3, model `quasilinear`). Source:
Eperon–Reall–Sbierski 1802.03020, `ghd_02_19.tex:873-880`. **No label is marked.**

* `Abstract`: the causal argument, for two causalities. lean-causal imports only.
* `Component`: the greatest common development is the component of `U₁ ∩ U₂` that contains `S`, and the criterion for a largest development, for an abstract equation whose solutions have their own causality. No metric.
* `Metric`: two metrics on two open sets of a manifold that agree on `V` (`Lorentz.TimeOrientation.frontierStaysIn`).
* `Ers`: `g(u, du)`; Theorem 4.64, Remark 4.67, Corollaries 4.68, 4.69, 4.71, 4.73 and the agreement in Theorem 4.75
  without the hypothesis `FrontierStaysIn`.
* `Examples`: a common development whose frontier contains a light cone; Theorem 4.64 with every hypothesis proved.
-/
