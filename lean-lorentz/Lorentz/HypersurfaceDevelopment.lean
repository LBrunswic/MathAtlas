import Lorentz.HypersurfaceDevelopment.Local
import Lorentz.HypersurfaceDevelopment.Theorems
import Lorentz.HypersurfaceDevelopment.Examples

/-!
# Globally hyperbolic neighbourhoods of an acausal hypersurface of Minkowski space

Programme target T-loc-minkowski-hypersurface-development (`programme/roadmap.toml`; layer 3, model `minkowski`). **No label is marked.**

* `HypersurfaceDevelopment.Local`: a small box around a point of the graph of `f`, `|f(x) - f(y)| < ‖x - y‖`, whose Cauchy surface is the part of
  the graph in it; inextensible causal curves of an open set of Minkowski space have no end point in it.
* `HypersurfaceDevelopment.Theorems`: every open `U` that contains an acausal hypersurface `S` contains a globally hyperbolic open `W ⊇ S` with Cauchy
  surface `S`; for an acausal set, the condition is that its projection to `F` is open; the hypothesis `hDm` of ERS Theorems 4.79 and 4.80.
* `HypersurfaceDevelopment.Examples`: a curved bounded cap; a curve with a null tangent vector; a segment with its end points, which has none.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
