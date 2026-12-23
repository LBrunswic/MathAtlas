import Causal.GluingGeneric.Pullback
import Causal.NoGluing.Morphisms

/-!
# Restriction, pullback and chart transport of a precausality

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label of `ETT.tex` is certified by this file. ETT-layer imports only. It serves the
transparent-point line (`NoGluing.TransparentLine`), whose restriction to `ℝ ∖ {0}` is not absolutely
minimal, in each of the forms the library has for a restriction.

* **The constructors on precausalities**, their bridges to the causalities and their gluing are in the
  modules of the constructors (`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 1):
  `Precausality.restrict` in `Causal.Local`, `LocalPrecausality.toSubtype` and `Precausality.pullback`
  in `Causal.Morphism`, `Precausality.relativeTo` in `Causal.CurveComponents`, `Precausality.ChartIso`,
  `chartLocal` and `chartTransport` in `Causal.GXStructure`. This file keeps what relates them.
* **The three restrictions are absolutely minimal exactly when the open subset is**:
  `Precausality.restrict_toSubtype_absolutelyMinimal_iff`, `pullback_val_absolutelyMinimal_iff`,
  `chartTransport_subtypeCoe_absolutelyMinimal_iff`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a causality `C` | ⚠ weakened: any precausality |
| `Causality.pullback`: `φ` continuous | ⚠ dropped: it serves the openness of `≪` only, which a precausality does not have |

## SCOPE (disclosed)

* The statements are about one open subset, not about gluing on every open set.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Function GluingGeneric

universe u v w

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-! ### Restriction to an open subset -/

namespace Precausality

variable {P : Precausality M} {U W : Opens M}

/-- The restriction of `P` to `W`, as a spacetime of its own, is absolutely minimal on `V'` iff `P`
is absolutely minimal on the image of `V'`. -/
theorem restrict_toSubtype_absolutelyMinimalOn_iff (P : Precausality M) (W : Opens M)
    (V' : Opens W) :
    ((P.restrict W).toSubtype).AbsolutelyMinimalOn V' ↔ P.AbsolutelyMinimalOn (imageOpens V') := by
  exact ((P.restrict W).toSubtype_absolutelyMinimalOn_iff V').trans
    (relativeTo_absolutelyMinimalOn_iff (P := P) (imageOpens_le V'))

/-- **Restriction as a spacetime, M-only form**: it is absolute minimality of `P` on `W`. -/
theorem restrict_toSubtype_absolutelyMinimal_iff (P : Precausality M) (W : Opens M) :
    ((P.restrict W).toSubtype).AbsolutelyMinimal ↔ P.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, restrict_toSubtype_absolutelyMinimalOn_iff,
    imageOpens_top]

end Precausality

/-! ### The pullback along a map -/

section Pullback

namespace Precausality

/-- Along an injective map `e`, the pulled-back precausality reads
the relations of `P` on the image: for `U = e(V)`, `x ≤_V y` iff `e x ≤_U e y`, and likewise for
`≪`. -/
theorem pullback_le_lt_iff_of_injective {X : Type u} [TopologicalSpace X]
    {Z : Type w} [TopologicalSpace Z] (P : Precausality Z) {e : X → Z}
    (hi : Injective e) {V : Opens X} {U : Opens Z} (hU : (U : Set Z) = e '' V) (x y : X) :
    ((P.pullback e).le V x y ↔ P.le U (e x) (e y)) ∧
      ((P.pullback e).lt V x y ↔ P.lt U (e x) (e y)) := by
  have hmem : ∀ {a : X}, e a ∈ U → a ∈ V := fun {a} ha => by
    rw [← SetLike.mem_coe, hU] at ha
    obtain ⟨b, hb, e'⟩ := ha
    exact hi e' ▸ hb
  refine ⟨⟨?_, fun h => ?_⟩, ⟨PullLink.transGen_imp P.isRelFamily_lt hU, fun h => ?_⟩⟩
  · rintro (⟨rfl, hx⟩ | h)
    · exact P.le_refl (by rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem _ hx)
    · exact PullLink.transGen_imp P.isRelFamily_le hU h
  · exact Or.inr (Relation.TransGen.single ⟨V, le_rfl, hi.injOn, hmem (P.le_mem_left h),
      hmem (P.le_mem_right h), U, hU, h⟩)
  · exact Relation.TransGen.single ⟨V, le_rfl, hi.injOn, hmem (P.lt_mem_left h),
      hmem (P.lt_mem_right h), U, hU, h⟩

/-- The pullback along the inclusion of an open set `W` is the restriction to `W` read on `↥W`. -/
theorem pullback_val_agree (P : Precausality M) (W : Opens M) (V : Opens W) (x y : W) :
    ((P.pullback Subtype.val).le V x y ↔ ((P.restrict W).toSubtype).le V x y) ∧
      ((P.pullback Subtype.val).lt V x y ↔ ((P.restrict W).toSubtype).lt V x y) := by
  exact P.pullback_le_lt_iff_of_injective Subtype.val_injective
    (V := V) (U := imageOpens V) rfl x y

theorem pullback_val_absolutelyMinimalOn_iff (P : Precausality M) (W : Opens M) (V : Opens W) :
    (P.pullback Subtype.val).AbsolutelyMinimalOn V ↔
      P.AbsolutelyMinimalOn (imageOpens V) := by
  exact (Precausality.absolutelyMinimalOn_congr fun V' _ x y => P.pullback_val_agree W V' x y).trans
    (P.restrict_toSubtype_absolutelyMinimalOn_iff W V)

/-- **Pullback along an open embedding, M-only form**: along the inclusion of `W` it is absolute
minimality of `P` on `W`, which `P.AbsolutelyMinimal` does not give. -/
theorem pullback_val_absolutelyMinimal_iff (P : Precausality M) (W : Opens M) :
    (P.pullback (Subtype.val : W → M)).AbsolutelyMinimal ↔
      P.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, pullback_val_absolutelyMinimalOn_iff, imageOpens_top]

end Precausality

end Pullback

/-! ### The transport along a chart -/

section Chart

variable {X : Type w} [TopologicalSpace X]

namespace Precausality

/-- Along the chart of an open subset `W` of the model, the transported causality is the
restriction of the model to `W`, read on `↥W`. -/
theorem chartTransport_subtypeCoe_agree (Q : Precausality X) (W : Opens X) (hW : Nonempty W)
    (V : Opens W) (x y : W) :
    ((Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).le V x y ↔
        ((Q.restrict W).toSubtype).le V x y) ∧
      ((Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).lt V x y ↔
        ((Q.restrict W).toSubtype).lt V x y) := by
  set e := W.openPartialHomeomorphSubtypeCoe hW with he_def
  have he : ∀ z : W, e z = z.1 := fun z => by simp [e]
  have hsrc : V ≤ chartSource e := fun z _ => by simp [chartSource, e]
  have hiso := Q.chartTransport_chartIso e V hsrc
  have himg : chartImage e V = imageOpens V := by
    apply SetLike.coe_injective
    rw [coe_chartImage_of_le hsrc]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (he z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, he z⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := ((hiso x ((Q.chartTransport e).le_mem_left h) y
      ((Q.chartTransport e).le_mem_right h)).1).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((Q.restrict W).toSubtype).le_mem_left h
    have hy : y ∈ V := ((Q.restrict W).toSubtype).le_mem_right h
    refine ((hiso x hx y hy).1).2 ?_
    rw [himg, he, he]
    exact h
  · have := ((hiso x ((Q.chartTransport e).lt_mem_left h) y
      ((Q.chartTransport e).lt_mem_right h)).2).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((Q.restrict W).toSubtype).lt_mem_left h
    have hy : y ∈ V := ((Q.restrict W).toSubtype).lt_mem_right h
    refine ((hiso x hx y hy).2).2 ?_
    rw [himg, he, he]
    exact h

/-- **Chart transport, M-only form**: along the chart of `W` it is absolute minimality of the
model on `W`, which the model's absolute minimality does not give. -/
theorem chartTransport_subtypeCoe_absolutelyMinimal_iff (Q : Precausality X) (W : Opens X)
    (hW : Nonempty W) :
    (Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).AbsolutelyMinimal ↔
      Q.AbsolutelyMinimalOn W := by
  exact Precausality.absolutelyMinimal_iff.trans
    ((Precausality.absolutelyMinimalOn_congr fun V _ x y =>
      chartTransport_subtypeCoe_agree Q W hW V x y).trans
      (Precausality.absolutelyMinimal_iff.symm.trans
        (Precausality.restrict_toSubtype_absolutelyMinimal_iff Q W)))

end Precausality

end Chart

end Causal
