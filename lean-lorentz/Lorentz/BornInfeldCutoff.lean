import Lorentz.BornInfeldCutoff.Symbol
import Lorentz.BornInfeldCutoff.Theorems

/-!
# ERS 1802.03020, Remark 3.58: the Born–Infeld equation, cut off

Programme target T-loc-born-infeld-cutoff (`programme/roadmap.toml`; layer 3, model `quasilinear`). Marked: Remark 3.58, in `BornInfeldCutoff.Theorems`.

* `BornInfeldCutoff.Symbol`: the principal symbol, changed where `det g̃⁻¹ ≥ -1/2`, so that it is Lorentz metric valued for every `dΦ`, and subluminal.
* `BornInfeldCutoff.Theorems`: the two developments of Theorem 3.45 are developments of the same data for the changed equation, and differ; what follows for unique and maximal developments.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
