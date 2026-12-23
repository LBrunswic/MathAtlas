import Lorentz.IsometryRigid.Morphism
import Lorentz.IsometryRigid.Rigid
import Lorentz.IsometryRigid.Examples

/-!
# Rigidity of the isometric maps of Lorentzian manifolds (A1 for smooth metrics)

Target T-loc-vacuum-rigid (`programme/roadmap.toml`).

* `IsometryRigid.Morphism`: the morphism predicate `TimeOrientation.IsMorOn` and its laws.
* `IsometryRigid.Rigid`: Sbierski's Lemma 3.1 and `Causal.CBG.IsRigidFor` for these morphisms.
* `IsometryRigid.Examples`: Minkowski space; the hypotheses that cannot be dropped.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
