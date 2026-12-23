import Causal.Morphism
import Causal.CurveComponents
import Causal.TransparentLine

/-!
# Gluing in its hereditary form, generic constructions (1): restriction, extension, dual

No label of `ETT.tex` is marked by this file. It is the first module of the programme target
`T-abs-gluing-generic` (DEC-167, step 1a): for each generic construction of a causality in the
ETT layer, which form of the gluing clause it preserves. Cited, unmarked:
`defi:causalite` — `ETT.tex:237`, `def:topological_space_causality_absolutely` — `ETT.tex:397`,
`ex:open_subset` — `ETT.tex:259`, `cexemple:point_transparent` — `ETT.tex:472`,
`lem:precausalite_restriction_minimale` — `ETT.tex:491`.

> A causality $\mathscr{C}$ on $M$ is a sheaf on $M$ with values in the category $\mathbf{C}$.
> (`ETT.tex:238`)

> An open subset of a topological spacetime carries a unique topological spacetime structure for
> which the inclusion is a strong morphism. (`ETT.tex:260`)

DEC-167 reads the sheaf clause with gluing. The form of the clause is open (OQ-95): the
**hereditary form** `∀ W : Opens M, P.AbsolutelyMinimalOn W` (the sheaf condition on every open
set), or the **M-only form** `P.AbsolutelyMinimal` (`def:topological_space_causality_absolutely`
as printed). Every statement below is written with one of these two expressions, unabbreviated,
so that it serves whatever name the design gives the field.

## What is proved (no `sorry` in this file)

The tools and the precausality forms used to stand here. They are now below the constructors
(`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 1): `Causal.GluingTools` (congruence, locality,
the jump lemma, time reversal), `Causal.Local` (`LocalPrecausality.extend_absolutelyMinimalOn_all`),
`Causal.Morphism` (`traceOpens`, the `imageOpens` lemmas, `LocalPrecausality.toSubtype`). This file
keeps the statements about causalities.

* **Dual**: both forms, both directions (`dual_absolutelyMinimalOn_all`; the M-only one is the
  library's `Causality.dual_absolutelyMinimal`).
* **Extension of a causality given on `W`** (`LocalPrecausality.extend`, `LocalCausality.extend`):
  hereditary on the opens of `W` ⇒ hereditary (`extend_absolutelyMinimalOn_all`); minimal on `W`
  ⇒ minimal on every `W' ⊇ W`, in particular on `M` (`extend_absolutelyMinimal`). The diagonal
  causality of `W` extends to a hereditarily minimal one (`diagonal_extend_absolutelyMinimalOn`).
* **Restriction carried by `M`** (`Causality.relativeTo U`): hereditary ⇒ hereditary
  (`relativeTo_absolutelyMinimalOn_all`), **and M-only ⇒ M-only** (`relativeTo_absolutelyMinimal`).
* **Restriction as a spacetime of its own** (`(C.restrict W).toSubtype`, the bridge of
  `ex:open_subset`): its absolute minimality on `V'` is `C`'s on the image of `V'`
  (`LocalCausality.toSubtype_absolutelyMinimalOn_iff`,
  `Causality.restrict_toSubtype_absolutelyMinimalOn_iff`); so hereditary ⇒ hereditary
  (`restrict_toSubtype_absolutelyMinimalOn_all`), and the M-only form is `C.AbsolutelyMinimalOn W`
  (`restrict_toSubtype_absolutelyMinimal_iff`), **which the M-only form of `C` does not give**:
  `transparentLine_restrict_toSubtype_not_absolutelyMinimal` (the transparent-point line).
  The same line separates the two forms for the extension:
  `transparentLine_relativeTo_separates` (`relativeTo` absolutely minimal on `M`, not on `ℝ ∖ {0}`).
* **`ex:open_subset`, first sentence, uniqueness fails under gluing in either form**:
  `openSubset_not_unique_of_absolutelyMinimal` (the timelike line on `ℝ` and the diagonal
  causality are both hereditarily minimal and both make the inclusion a strong morphism).
* **Locally causally arc-connected causalities**: the two forms agree
  (`LocallyCausallyArcConnected.absolutelyMinimal_iff_all`, from the library's
  `lem:precausalite_restriction_minimale`).

## Hypothesis checklist

| DEC-167 / the target | here |
|---|---|
| the gluing clause, hereditary form | ✓ `∀ W : Opens M, P.AbsolutelyMinimalOn W`, written out |
| the gluing clause, M-only form | ✓ `P.AbsolutelyMinimal` (`= AbsolutelyMinimalOn ⊤`, `absolutelyMinimal_iff`) |
| `M` second countable, Hausdorff | ⚠ weakened: not used |

## SCOPE (disclosed)

* No definition of the library changes and no new notion is defined (the field is
  `T-abs-gluing-field`'s).
* The restriction to an open subset has two Lean forms: `relativeTo U` (a causality on `M`, the
  diagonal outside `U`) and `(C.restrict U).toSubtype` (a causality on `↥U`). They agree on the
  opens of `U` but not on the M-only form of gluing; the second is the paper's "the open subset
  carries a topological spacetime structure". The subtype appears only through the bridge
  `toSubtype` of `Causal.Morphism` (kb/0001).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

open GluingGeneric

/-! ### Extension of a causality given on an open set -/

namespace LocalCausality

variable {W : Opens M} (L : LocalCausality W)

theorem extend_absolutelyMinimalOn_all
    (hL : ∀ W' : Opens M, W' ≤ W → L.extend.AbsolutelyMinimalOn W') (W' : Opens M) :
    L.extend.AbsolutelyMinimalOn W' :=
  LocalPrecausality.extend_absolutelyMinimalOn_all L.toLocalPrecausality hL W'

theorem extend_absolutelyMinimal (hL : L.extend.AbsolutelyMinimalOn W) :
    L.extend.AbsolutelyMinimal :=
  LocalPrecausality.extend_absolutelyMinimal L.toLocalPrecausality hL

/-- The diagonal causality of `W` (`LocalCausality.diagonal`) extends to a causality absolutely
minimal on every open set. -/
theorem diagonal_extend_absolutelyMinimalOn (W W' : Opens M) :
    (LocalCausality.diagonal W).extend.AbsolutelyMinimalOn W' :=
  LocalPrecausality.diagonal_extend_absolutelyMinimalOn W W'

/-! ### The open subset as a spacetime of its own: the bridge `toSubtype` -/

/-- **Absolute minimality of the subspace is absolute minimality of the image**: the causality `L`
of `W`, read on `↥W`, is absolutely minimal on `V'` iff its extension is absolutely minimal on the
image of `V'` in `M`. -/
theorem toSubtype_absolutelyMinimalOn_iff (V' : Opens W) :
    L.toSubtype.AbsolutelyMinimalOn V' ↔ L.extend.AbsolutelyMinimalOn (imageOpens V') :=
  L.toLocalPrecausality.toSubtype_absolutelyMinimalOn_iff V'

theorem toSubtype_absolutelyMinimal_iff :
    L.toSubtype.AbsolutelyMinimal ↔ L.extend.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, toSubtype_absolutelyMinimalOn_iff, imageOpens_top]

theorem toSubtype_absolutelyMinimalOn_all_iff :
    (∀ V' : Opens W, L.toSubtype.AbsolutelyMinimalOn V') ↔
      ∀ W' : Opens M, W' ≤ W → L.extend.AbsolutelyMinimalOn W' := by
  constructor
  · intro h W' hW'
    have := (L.toSubtype_absolutelyMinimalOn_iff (traceOpens W W')).1 (h _)
    rwa [imageOpens_traceOpens hW'] at this
  · intro h V'
    exact (L.toSubtype_absolutelyMinimalOn_iff V').2 (h _ (imageOpens_le V'))

end LocalCausality

/-! ### Restriction -/

namespace Causality

variable {C : Causality M} {U W : Opens M}

/-- `relativeTo U` has the relations of `C` on the open subsets of `U`. -/
theorem relativeTo_agree (hV : W ≤ U) (x y : M) :
    ((C.relativeTo U).le W x y ↔ C.le W x y) ∧ ((C.relativeTo U).lt W x y ↔ C.lt W x y) :=
  ⟨relativeTo_le_iff hV, LocalCausality.extend_lt_iff hV⟩

theorem relativeTo_absolutelyMinimalOn_iff (hW : W ≤ U) :
    (C.relativeTo U).AbsolutelyMinimalOn W ↔ C.AbsolutelyMinimalOn W :=
  Precausality.absolutelyMinimalOn_congr fun _ hV x y => relativeTo_agree (hV.trans hW) x y

/-- **Restriction carried by `M`, hereditary form**: `C` hereditarily minimal ⇒ `C.relativeTo U`
hereditarily minimal. -/
theorem relativeTo_absolutelyMinimalOn_all (h : ∀ W : Opens M, C.AbsolutelyMinimalOn W)
    (U W : Opens M) : (C.relativeTo U).AbsolutelyMinimalOn W := by
  exact LocalCausality.extend_absolutelyMinimalOn_all (C.restrict U)
    (fun W' hW' => (relativeTo_absolutelyMinimalOn_iff hW').2 (h W')) W

/-- **Restriction carried by `M`, M-only form**: `C` absolutely minimal ⇒ `C.relativeTo U`
absolutely minimal, for every open `U`. -/
theorem relativeTo_absolutelyMinimal (h : C.AbsolutelyMinimal) (U : Opens M) :
    (C.relativeTo U).AbsolutelyMinimal := by
  rw [Precausality.absolutelyMinimal_iff] at h ⊢
  intro S hS V _ x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · have hxy' : (x = y ∧ x ∈ V) ∨ C.le (V ⊓ U) x y := hxy
    rcases hxy' with ⟨rfl, hx⟩ | hxy'
    · obtain ⟨O, hO, hxO⟩ := hS x trivial
      exact TransGen.single ⟨O, hO, Or.inl ⟨rfl, hx, hxO⟩⟩
    · refine TransGen.mono ?_ ((h S hS (V ⊓ U) le_top x y).1 hxy')
      rintro a b ⟨O, hO, hab⟩
      refine ⟨O, hO, Or.inr ?_⟩
      show C.le (V ⊓ O ⊓ U) a b
      rwa [inf_right_comm]
  · have hxy' : C.lt (V ⊓ U) x y := hxy
    refine TransGen.mono ?_ ((h S hS (V ⊓ U) le_top x y).2 hxy')
    rintro a b ⟨O, hO, hab⟩
    refine ⟨O, hO, ?_⟩
    show C.lt (V ⊓ O ⊓ U) a b
    rwa [inf_right_comm]

/-- The restriction of `C` to `W`, as a spacetime of its own, is absolutely minimal on `V'` iff `C`
is absolutely minimal on the image of `V'`. -/
theorem restrict_toSubtype_absolutelyMinimalOn_iff (C : Causality M) (W : Opens M)
    (V' : Opens W) :
    ((C.restrict W).toSubtype).AbsolutelyMinimalOn V' ↔ C.AbsolutelyMinimalOn (imageOpens V') := by
  exact ((C.restrict W).toSubtype_absolutelyMinimalOn_iff V').trans
    (relativeTo_absolutelyMinimalOn_iff (C := C) (imageOpens_le V'))

/-- **Restriction as a spacetime, hereditary form**: every open subset of a hereditarily minimal
causality is, with the restricted causality, a hereditarily minimal spacetime. -/
theorem restrict_toSubtype_absolutelyMinimalOn_all (h : ∀ W : Opens M, C.AbsolutelyMinimalOn W)
    (W : Opens M) (V' : Opens W) : ((C.restrict W).toSubtype).AbsolutelyMinimalOn V' := by
  exact (restrict_toSubtype_absolutelyMinimalOn_iff C W V').2 (h _)

/-- **Restriction as a spacetime, M-only form**: it is absolute minimality of `C` on `W`. -/
theorem restrict_toSubtype_absolutelyMinimal_iff (C : Causality M) (W : Opens M) :
    ((C.restrict W).toSubtype).AbsolutelyMinimal ↔ C.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, restrict_toSubtype_absolutelyMinimalOn_iff,
    imageOpens_top]

/-- For a locally causally arc-connected causality the two forms of gluing agree. -/
theorem LocallyCausallyArcConnected.absolutelyMinimal_iff_all
    (hloc : C.LocallyCausallyArcConnected) :
    C.AbsolutelyMinimal ↔ ∀ W : Opens M, C.AbsolutelyMinimalOn W :=
  ⟨fun h => hloc.absolutelyMinimalOn h, fun h => Precausality.absolutelyMinimal_iff.2 (h ⊤)⟩

end Causality

/-! ### The transparent-point line separates the two forms on restrictions -/

/-- **The M-only form is not preserved by restriction to an open subset, as a spacetime**: the
transparent-point line is absolutely minimal, its restriction to `ℝ ∖ {0}` is not. -/
theorem transparentLine_restrict_toSubtype_not_absolutelyMinimal :
    transparentLine.AbsolutelyMinimal ∧
      ¬ ((transparentLine.restrict realMinusZero).toSubtype).AbsolutelyMinimal := by
  refine ⟨transparentLine_absolutelyMinimal, fun h => ?_⟩
  exact transparentLine_not_absolutelyMinimalOn
    ((Causality.restrict_toSubtype_absolutelyMinimal_iff _ _).1 h)

/-- The extension of a causality given on `W` may be absolutely minimal on `M` without being so
on `W`: `relativeTo (ℝ ∖ {0})` of the transparent-point line. -/
theorem transparentLine_relativeTo_separates :
    (transparentLine.relativeTo realMinusZero).AbsolutelyMinimal ∧
      ¬ (transparentLine.relativeTo realMinusZero).AbsolutelyMinimalOn realMinusZero := by
  exact ⟨Causality.relativeTo_absolutelyMinimal transparentLine_absolutelyMinimal _,
    fun h => transparentLine_not_absolutelyMinimalOn
      ((Causality.relativeTo_absolutelyMinimalOn_iff le_rfl).1 h)⟩

/-! ### `ex:open_subset`, first sentence: uniqueness fails under gluing -/

/-- **`ex:open_subset`, first sentence, uniqueness is false under gluing, in either form**: the
open set `ℝ` of the timelike line carries two distinct causalities, both hereditarily minimal (so
absolutely minimal), for which the inclusion is a strong morphism: the restriction and the
diagonal one. -/
theorem openSubset_not_unique_of_absolutelyMinimal :
    ∃ L₁ L₂ : LocalCausality (⊤ : Opens ℝ), L₁.InclusionStrong timelikeLine ∧
      L₂.InclusionStrong timelikeLine ∧
      (∀ V' : Opens (⊤ : Opens ℝ), L₁.toSubtype.AbsolutelyMinimalOn V') ∧
      (∀ V' : Opens (⊤ : Opens ℝ), L₂.toSubtype.AbsolutelyMinimalOn V') ∧
      L₁.le ⊤ 0 1 ∧ ¬ L₂.le ⊤ 0 1 := by
  refine ⟨timelikeLine.restrict ⊤, LocalCausality.diagonal ⊤,
    timelikeLine.restrict_inclusionStrong ⊤, LocalCausality.diagonal_inclusionStrong _,
    Causality.restrict_toSubtype_absolutelyMinimalOn_all timelikeLine_absolutelyMinimalOn ⊤,
    fun V' => ((LocalCausality.diagonal ⊤).toSubtype_absolutelyMinimalOn_iff V').2
      (LocalCausality.diagonal_extend_absolutelyMinimalOn _ _), ?_, ?_⟩
  · exact ⟨zero_le_one, fun _ _ => trivial⟩
  · rintro ⟨h, -⟩
    exact zero_ne_one h

end Causal
