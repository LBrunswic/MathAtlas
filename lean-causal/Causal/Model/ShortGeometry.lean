import Causal.CBG.ShortGeometry
import Causal.Flat.CBG
import Causal.Remarks.SingularRestart

/-!
# Two geometries by the short list: flat spacetimes, and flat spacetimes with particles

Target `T-abs-extend-one-end`, the instances of `Causal.CBG.ShortGeometry` (kb/0011). This file imports
models; the module of the definition does not. No label is marked.

* `CBG.ShortGeometry.exists_flat`: the flat spacetimes of dimension `d + 1`.
* `CBG.ShortGeometry.exists_massStr`: the `E_{≥0}`-manifolds, all angles together, with the structures,
  the causalities and the morphisms of `Causal.SingularRestart.massStr_geometry`. It is the first
  sentence of the proposition « Rigidity and restart » of the lecture notes `lectures/ett` (Chapter 8).

Both come from the `Geometry` which the library has, by `exists_geometry_iff`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace CBG.ShortGeometry

universe u

/-- **Flat spacetimes are a geometry in the sense of the short list**, rigid and with the restart
property. -/
theorem exists_flat (d : ℕ) : ∃ 𝔖 : ShortGeometry.{0}, 𝔖.toPreGeometry = (flatGeometry d).toPreGeometry ∧
    𝔖.Rigid ∧ 𝔖.RestartFuture ∧ 𝔖.RestartPast :=
  (exists_geometry_iff _).1 ⟨flatGeometry d, rfl⟩

/-- **Flat spacetimes with particles are a geometry in the sense of the short list**, rigid and with the
restart property. -/
theorem exists_massStr : ∃ 𝔖 : ShortGeometry.{u},
    𝔖.toPreGeometry = SingularRestart.massStr_geometry.{u}.toPreGeometry ∧
      𝔖.Rigid ∧ 𝔖.RestartFuture ∧ 𝔖.RestartPast :=
  (exists_geometry_iff _).1 ⟨SingularRestart.massStr_geometry.{u}, rfl⟩

end CBG.ShortGeometry

end Causal
