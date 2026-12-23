import Causal.GluingGeneric.Basic
import Causal.CausalIsoInvariance
import Causal.CBG.FamilyGluing
import Causal.ChronalNeighbourBridge

/-!
# Gluing in its hereditary form, generic constructions (2): pullback, transport, charts

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `transparentLine_pullback_val_not_absolutelyMinimal`,
`transparentLine_chartTransport_not_absolutelyMinimal`, in `Causal.NoGluing.TransparentLine`;
`sierpinski_pullback_not_absolutelyMinimal`, in `Causal.NoGluing.SierpinskiPullback`. Where the text
below calls one of them a causality, read a precausality with an open chronology.

No label of `ETT.tex` is marked by this file (target `T-abs-gluing-generic`, DEC-167 step 1a).
Cited, unmarked: `ex:open_subset` — `ETT.tex:259`, `prop:GX_espace_temps_topo` — `ETT.tex:589`.

> More generally, if $\phi:N\rightarrow M$ is a local homeomorphism onto a topological spacetime
> $M$, then $N$ carries a unique causality for which $\phi$ is a local isomorphism of topological
> spacetimes. (`ETT.tex:262`)

## What is proved (no `sorry` in this file)

* **Pullback along an open continuous map** (`Causality.pullback`, the existence half of
  `ex:open_subset`'s second sentence): if `D` is absolutely minimal on every open subset of the
  range, the pullback is hereditarily minimal (`pullback_absolutelyMinimalOn_all`); in particular
  along a local homeomorphism (`pullback_absolutelyMinimalOn_all_of_isLocalHomeomorph`) and an
  open embedding (`pullback_absolutelyMinimalOn_all_of_isOpenEmbedding`). The step is
  `pullLink_refine`; it and the precausality form `Precausality.pullback_absolutelyMinimalOn_all` are
  in `Causal.Morphism`, where `Causality.pullback` is defined.
* **The M-only form is not preserved, even along an open embedding**: the pullback along the
  inclusion of an open set `W` is the restriction to `W` as a spacetime
  (`pullback_val_absolutelyMinimalOn_iff`, `pullback_val_absolutelyMinimal_iff`), and the
  transparent-point line along `ℝ ∖ {0} → ℝ` gives a non absolutely minimal pullback
  (`transparentLine_pullback_val_not_absolutelyMinimal`).
* **Openness of the map cannot be dropped**: along the continuous bijection
  `Bool → Prop` (discrete onto Sierpiński space, not open, `not_isOpenMap_sierpinskiMap`) the
  pullback of a hereditarily minimal causality (the library's `sierpinskiCausality` of
  `Causal.ChronalNeighbourBridge`; every precausality on Sierpiński space is hereditarily minimal,
  `Precausality.absolutelyMinimalOn_prop`) is not absolutely minimal
  (`sierpinski_pullback_not_absolutelyMinimal`; as a statement about the precausality
  `Precausality.pullback`, `sierpinski_pullback_not_absolutelyMinimal`).
* **Transport by a homeomorphism / causal isomorphism**: both forms, both directions
  (`IsCausalIso.absolutelyMinimalOn_all_iff`, `Causality.transport_absolutelyMinimalOn_all_iff`,
  `Causality.transport_absolutelyMinimal_iff`; the M-only one for `IsCausalIso` is the library's
  `IsCausalIso.absolutelyMinimal_iff`).
* **Transport along a chart** (`Causality.chartTransport`, the local pieces of
  `prop:GX_espace_temps_topo`): hereditary on the chart images ⇒ hereditary
  (`chartTransport_absolutelyMinimalOn_all`); the M-only form fails, along the chart of an open
  subset (`chartTransport_subtypeCoe_absolutelyMinimal_iff`,
  `transparentLine_chartTransport_not_absolutelyMinimal`).

## Hypothesis checklist

| the construction | here |
|---|---|
| `ex:open_subset`: `φ` a local homeomorphism | ⚠ weakened: `φ` continuous and open, for the hereditary form; counterexample without openness |
| `N` second countable, Hausdorff | ⚠ weakened: not used |

## SCOPE (disclosed)

* The counterexamples live on subtypes (`↥realMinusZero`) and on `Bool`, `Prop`: they are the
  domains of the maps in question, not a statement indexed by a subtype of `M` (kb/0001).
* The Sierpiński witness (the space is not Hausdorff) shows the openness hypothesis of the
  pullback lemma is used, not that it fails for spacetimes.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Function GluingGeneric

universe u v w

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-! ### Pullback along an open map -/

namespace Causality

/-- **Pullback, hereditary form.** Along an open continuous map `φ`, the pullback of a causality
absolutely minimal on every open subset of the range of `φ` is absolutely minimal on every open
set. -/
theorem pullback_absolutelyMinimalOn_all (D : Causality M) {φ : N → M} (hφ : Continuous φ)
    (ho : IsOpenMap φ)
    (hD : ∀ U : Opens M, (U : Set M) ⊆ range φ → D.AbsolutelyMinimalOn U) (W : Opens N) :
    (D.pullback hφ ho).AbsolutelyMinimalOn W :=
  D.toPrecausality.pullback_absolutelyMinimalOn_all ho hD W

/-- `ex:open_subset`, second sentence, existence, hereditary form: along a local homeomorphism the
pullback of a hereditarily minimal causality is hereditarily minimal. -/
theorem pullback_absolutelyMinimalOn_all_of_isLocalHomeomorph (D : Causality M) {φ : N → M}
    (hφ : IsLocalHomeomorph φ) (hD : ∀ U : Opens M, D.AbsolutelyMinimalOn U) (W : Opens N) :
    (D.pullback hφ.continuous hφ.isOpenMap).AbsolutelyMinimalOn W :=
  D.pullback_absolutelyMinimalOn_all hφ.continuous hφ.isOpenMap (fun U _ => hD U) W

/-- Along an open embedding, absolute minimality of `D` on the open subsets of the image
suffices. -/
theorem pullback_absolutelyMinimalOn_all_of_isOpenEmbedding (D : Causality M) {φ : N → M}
    (hφ : IsOpenEmbedding φ) (hD : ∀ U : Opens M, (U : Set M) ⊆ range φ → D.AbsolutelyMinimalOn U)
    (W : Opens N) : (D.pullback hφ.continuous hφ.isOpenMap).AbsolutelyMinimalOn W :=
  D.pullback_absolutelyMinimalOn_all hφ.continuous hφ.isOpenMap hD W

/-- The pullback along the inclusion of an open set `W` is the restriction to `W` read on `↥W`. -/
theorem pullback_val_agree (C : Causality M) (W : Opens M) (V : Opens W) (x y : W) :
    ((C.pullback continuous_subtype_val W.isOpen.isOpenMap_subtype_val).le V x y ↔ ((C.restrict W).toSubtype).le V x y) ∧
      ((C.pullback continuous_subtype_val W.isOpen.isOpenMap_subtype_val).lt V x y ↔ ((C.restrict W).toSubtype).lt V x y) := by
  exact C.toPrecausality.pullback_le_lt_iff_of_injective Subtype.val_injective
    (V := V) (U := imageOpens V) rfl x y

theorem pullback_val_absolutelyMinimalOn_iff (C : Causality M) (W : Opens M) (V : Opens W) :
    (C.pullback continuous_subtype_val W.isOpen.isOpenMap_subtype_val).AbsolutelyMinimalOn V ↔
      C.AbsolutelyMinimalOn (imageOpens V) := by
  exact (Precausality.absolutelyMinimalOn_congr fun V' _ x y => C.pullback_val_agree W V' x y).trans
    (C.restrict_toSubtype_absolutelyMinimalOn_iff W V)

/-- **Pullback along an open embedding, M-only form**: along the inclusion of `W` it is absolute
minimality of `C` on `W`, which `C.AbsolutelyMinimal` does not give. -/
theorem pullback_val_absolutelyMinimal_iff (C : Causality M) (W : Opens M) :
    (C.pullback (continuous_subtype_val (p := (· ∈ W))) W.isOpen.isOpenMap_subtype_val).AbsolutelyMinimal ↔
      C.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, pullback_val_absolutelyMinimalOn_iff, imageOpens_top]

end Causality

/-! ### Openness of the map cannot be dropped: Sierpiński space -/

/-- Every precausality on Sierpiński space `Prop` is absolutely minimal on every open set: a cover
of an open set containing a point always has a member containing the whole set. -/
theorem Precausality.absolutelyMinimalOn_prop (P : Precausality Prop) (W : Opens Prop) :
    P.AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  have key : x ∈ V → ∃ O ∈ S, V ⊓ O = V := by
    intro hx
    by_cases hF : False ∈ V
    · obtain ⟨O, hO, hFO⟩ := hS False (hV hF)
      have hOu : (O : Set Prop) ∈ 𝓝 False := O.isOpen.mem_nhds hFO
      rw [nhds_false, Filter.mem_top] at hOu
      refine ⟨O, hO, inf_eq_left.2 fun z _ => ?_⟩
      show z ∈ (O : Set Prop)
      rw [hOu]
      trivial
    · have hT : ∀ z ∈ V, z = True := fun z hz => by
        by_cases h : z
        · exact eq_true h
        · have : z = False := eq_false h
          subst this
          exact absurd hz hF
      obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      refine ⟨O, hO, inf_eq_left.2 fun z hz => ?_⟩
      rw [hT z hz]
      rw [hT x hx] at hxO
      exact hxO
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨O, hO, hVO⟩ := key (P.le_mem_left hxy)
    exact TransGen.single ⟨O, hO, by rwa [hVO]⟩
  · obtain ⟨O, hO, hVO⟩ := key (P.lt_mem_left hxy)
    exact TransGen.single ⟨O, hO, by rwa [hVO]⟩

/-- The continuous bijection from the discrete `Bool` onto Sierpiński space. -/
def sierpinskiMap : Bool → Prop := fun b => b = true

theorem continuous_sierpinskiMap : Continuous sierpinskiMap := continuous_of_discreteTopology

theorem not_isOpenMap_sierpinskiMap : ¬ IsOpenMap sierpinskiMap := by
  intro h
  have ho := h {false} (isOpen_discrete _)
  have hF : (False : Prop) ∈ sierpinskiMap '' {false} := ⟨false, rfl, eq_false Bool.false_ne_true⟩
  have hu : sierpinskiMap '' {false} ∈ 𝓝 False := ho.mem_nhds hF
  rw [nhds_false, Filter.mem_top] at hu
  have hT : (True : Prop) ∈ sierpinskiMap '' {false} := by rw [hu]; trivial
  obtain ⟨b, hb, hbT⟩ := hT
  rw [mem_singleton_iff] at hb
  subst hb
  exact Bool.false_ne_true (of_eq_true hbT)

/-! ### Transport by a homeomorphism -/

/-- **Causal isomorphisms preserve the hereditary form, both ways.** -/
theorem IsCausalIso.absolutelyMinimalOn_all_iff {C : Causality M} {D : Causality N} {e : M ≃ₜ N}
    (h : IsCausalIso C D e) :
    (∀ W : Opens M, C.AbsolutelyMinimalOn W) ↔ ∀ W : Opens N, D.AbsolutelyMinimalOn W := by
  constructor
  · intro hC W
    have := h.absolutelyMinimalOn (hC (e.symm.opensCongr W))
    rwa [opensCongr_symm_opensCongr] at this
  · intro hD W
    exact h.absolutelyMinimalOn_iff.2 (hD _)

theorem Causality.transport_absolutelyMinimalOn_all_iff (C : Causality M) (e : M ≃ₜ N) :
    (∀ W : Opens N, (C.transport e).AbsolutelyMinimalOn W) ↔
      ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  (isCausalIso_transport C e).absolutelyMinimalOn_all_iff.symm

theorem Causality.transport_absolutelyMinimal_iff (C : Causality M) (e : M ≃ₜ N) :
    (C.transport e).AbsolutelyMinimal ↔ C.AbsolutelyMinimal :=
  (isCausalIso_transport C e).absolutelyMinimal_iff.symm

/-! ### Transport along a chart -/

namespace Causality

variable {X : Type w} [TopologicalSpace X]

/-- **Chart transport, hereditary form**: the causality of the model transported along a chart is
hereditarily minimal when the model is absolutely minimal on the images of the open subsets of the
source. -/
theorem chartTransport_absolutelyMinimalOn_all (D : Causality X) (e : OpenPartialHomeomorph M X)
    (hD : ∀ W : Opens M, W ≤ chartSource e → D.AbsolutelyMinimalOn (chartImage e W))
    (W : Opens M) : (D.chartTransport e).AbsolutelyMinimalOn W :=
  LocalCausality.extend_absolutelyMinimalOn_all (chartLocal D e)
    (fun W' hW' => (D.chartTransport_chartIso e).absolutelyMinimalOn hW' (hD W' hW')) W

/-- Along the chart of an open subset `W` of the model, the transported causality is the
restriction of the model to `W`, read on `↥W`. -/
theorem chartTransport_subtypeCoe_agree (D : Causality X) (W : Opens X) (hW : Nonempty W)
    (V : Opens W) (x y : W) :
    ((D.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).le V x y ↔
        ((D.restrict W).toSubtype).le V x y) ∧
      ((D.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).lt V x y ↔
        ((D.restrict W).toSubtype).lt V x y) := by
  set e := W.openPartialHomeomorphSubtypeCoe hW with he_def
  have he : ∀ z : W, e z = z.1 := fun z => by simp [e]
  have hsrc : V ≤ chartSource e := fun z _ => by simp [chartSource, e]
  have hiso := D.chartTransport_chartIso e V hsrc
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
  · have := ((hiso x ((D.chartTransport e).le_mem_left h) y
      ((D.chartTransport e).le_mem_right h)).1).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((D.restrict W).toSubtype).le_mem_left h
    have hy : y ∈ V := ((D.restrict W).toSubtype).le_mem_right h
    refine ((hiso x hx y hy).1).2 ?_
    rw [himg, he, he]
    exact h
  · have := ((hiso x ((D.chartTransport e).lt_mem_left h) y
      ((D.chartTransport e).lt_mem_right h)).2).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((D.restrict W).toSubtype).lt_mem_left h
    have hy : y ∈ V := ((D.restrict W).toSubtype).lt_mem_right h
    refine ((hiso x hx y hy).2).2 ?_
    rw [himg, he, he]
    exact h

/-- **Chart transport, M-only form**: along the chart of `W` it is absolute minimality of the
model on `W`, which the model's absolute minimality does not give. -/
theorem chartTransport_subtypeCoe_absolutelyMinimal_iff (D : Causality X) (W : Opens X)
    (hW : Nonempty W) :
    (D.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).AbsolutelyMinimal ↔
      D.AbsolutelyMinimalOn W := by
  exact Precausality.absolutelyMinimal_iff.trans
    ((Precausality.absolutelyMinimalOn_congr fun V _ x y =>
      chartTransport_subtypeCoe_agree D W hW V x y).trans
      (Precausality.absolutelyMinimal_iff.symm.trans
        (Causality.restrict_toSubtype_absolutelyMinimal_iff D W)))

end Causality

end Causal
