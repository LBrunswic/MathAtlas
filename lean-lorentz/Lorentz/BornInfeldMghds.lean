import Lorentz.BornInfeldMghds.Zorn
import Lorentz.BornInfeldMghds.Regions
import Lorentz.BornInfeldMghds.Theorems

/-!
# Maximal globally hyperbolic developments for the Born–Infeld equation, infinitely many for the same data

Programme target T-loc-born-infeld-mghds (`programme/roadmap.toml`; layer 3, model `quasilinear`): Eperon–Reall–Sbierski 1802.03020, the remark on maximal developments after Theorem 3.45
(`papers/ers-predictability/legacy/orig/ghd_02_19.tex:731–733`), marked in `Theorems`.

* `Zorn`: for a subluminal equation, every globally hyperbolic development is contained in a maximal one, by Zorn's lemma.
* `Regions`: regions strictly larger than `V_a` and `V_b`, and an infinite family of regions, two by two with a crossing.
* `Theorems`: the remark, for the developments constructed in the proof of the theorem.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
