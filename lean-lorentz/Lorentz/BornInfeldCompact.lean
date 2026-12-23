import Lorentz.BornInfeldCompact.Profile
import Lorentz.BornInfeldCompact.Theorems

/-!
# Compactly supported data for the Born–Infeld equation with two globally hyperbolic developments that differ

Programme target T-loc-born-infeld-compact-data (`programme/roadmap.toml`; layer 3, model `quasilinear`): Eperon–Reall–Sbierski 1802.03020, the remark on compactly supported data after
Theorem 3.45 (`papers/ers-predictability/legacy/orig/ghd_02_19.tex:734–736`), marked in `Theorems`.

* `Profile`: the Gaussian profile cut off far away, with the same integrals up to the cut and `∫ φ' = 0`.
* `Theorems`: the remark: data with compact support, equal to those of the theorem in a ball as large as one wants, with two developments that differ.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
