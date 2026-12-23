import Lorentz.AmbientReading.Abstract
import Lorentz.AmbientReading.Metric
import Lorentz.AmbientReading.Ers
import Lorentz.AmbientReading.Examples

/-!
# A metric on an open `U`, read in the ambient space

Programme target T-loc-quasilinear-reading (`programme/roadmap.toml`; layer 3, model `quasilinear`; provides
`causally_arc_connected`, `tarentin`, `absolutely_minimal`). **No label is marked.**

* `Abstract`: for any causality, the properties on an open `W ⊆ M` are those of the space `↥W`. lean-causal imports only.
* `Metric`: the corollaries for a continuous, locally Lipschitz or C² metric on `W`, and for `g(u, du)`.
* `Ers`: the ERS theorems of lean-causal applied to `g(u, du)`; the hypotheses that remain.
* `Examples`: the Schwarzschild half-plane `r > 2m`; `-dt² + (2 + t²) |dx|²`, the metric of `u = t`, on a band.
-/
