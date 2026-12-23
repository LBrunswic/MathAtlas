import Lorentz.UniqueMaximalGhd.Theorems
import Lorentz.UniqueMaximalGhd.Examples
import Lorentz.UniqueMaximalGhd.LorentzValued

/-!
# ERS, Theorem 4.77 and Remark 4.78: the unique maximal globally hyperbolic development

Programme target T-loc-quasilinear-umghd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

* `UniqueMaximalGhd.Theorems`: the unique maximal GHD exists iff a GHD exists and the domains of any two have a connected intersection; Theorem 4.77, for data that have a GHD, and from
  the cited local existence; superluminal equations.
* `UniqueMaximalGhd.Examples`: computed instances; data whose GHDs all agree on the overlaps, with no unique maximal GHD.
* `UniqueMaximalGhd.LorentzValued`: such data in `ℝ³`, for an equation with `g` Lorentz metric valued and `F(0, 0) = 0`, as at `:812`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
