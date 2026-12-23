import Lorentz.StructureGlue.Examples

/-!
# Gluing and transport of time-oriented Lorentzian structures

Target T-lor-structure-glue (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked. The
fields `transport`, `isMor_transport` and `glue` of `Causal.CBG.Geometry`, for `LorentzStructure`.

| module | what |
|---|---|
| `Regularity` | the pull-back of a C^n metric by a C^{n+1} map is C^n |
| `Atlas` | the atlas of a space covered by open embeddings of manifolds |
| `Descent` | metrics and time orientations descend along local diffeomorphisms |
| `Structure` | `LorentzStructure`, `transport`, `isMor_transport`, `glue` |
| `LocalClass` | local classes of metrics pass to glued and transported structures |
| `Examples` | two half planes of the Minkowski plane glued by a boost |

The hypotheses and what is not proved are in the headers of the modules.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
