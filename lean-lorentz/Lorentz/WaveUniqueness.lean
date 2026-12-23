import Lorentz.WaveUniqueness.Examples

/-!
# Uniqueness for wave equations across a spacelike hypersurface

Programme target T-lor-linear-wave-uniqueness (`programme/roadmap.toml`). **No label is marked.**

* `Carleman`: pure analysis; the weighted energy current and the vanishing theorem for a compactly supported function.
* `Local`: pure analysis; uniqueness across `{φ = 0}` for `|G^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)`.
* `Linear`: the linear equation `b^{ij} ∂_i ∂_j w + B^i ∂_i w + c w = 0`, `Quasilinear.uniqueNear`, `Quasilinear.smoothUniqueNear`.
* `Examples`: on a characteristic hypersurface uniqueness fails; two applications.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
