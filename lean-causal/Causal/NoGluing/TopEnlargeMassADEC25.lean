import Causal.Remarks.MassADEC25
import Causal.NoGluing.TopEnlarge

/-!
# The natural causality is unique only among gluing ones, under DEC-25 too

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). Not marked: `cor:massA_causalite` —
`ETT.tex:1396`. It restates
`Causal.twoLines_dec25_not_unique`, whose proof reads `Causal.GX_maximal_not_unique`: neither its
statement nor its proof names `topEnlarge`, but its second causality is one that does not glue.

**A module of its own**, because its statement is about the maximal a.e. atlases of DEC-25
(`IsAtlasCausalityDEC25`, `Causal.Remarks.MassADEC25`), a module which imports the port of the
model spaces (`Causal.Port.E0Axioms`).

> Every $\mass{\geq 0}$-manifold carries a natural absolutely minimal causality.
> (`cor:massA_causalite`, `ETT.tex:1396`)

* `twoLines_dec25_natural` — the gluing half: the natural causality of `ℝ ⊔ ℝ`, which glues.
* `twoLines_dec25_not_unique` — it, and a distinct precausality with an open chronology for which
  every chart is an isomorphism as well.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the second causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |

## SCOPE (disclosed)

* Among causalities, once they glue, uniqueness holds: `Causal.massA_causalite_unique_dec25`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

namespace NoGluing

attribute [local instance] continuousConstSMul_multiplicative_real lineSingularGX
  twoLinesSingularGX

/-- `ℝ ⊔ ℝ`, as a singular `(G,X)`-manifold for the translations, has no singular point, and its a.e.
charts into `ℝ` lie in its maximal a.e. atlas, which is the maximal atlas of `twoLinesAtlas`. -/
theorem twoLines_dec25_atlas :
    Sing (Multiplicative ℝ) ℝ (ℝ ⊕ ℝ) = ∅ ∧
      ∀ e : OpenPartialHomeomorph (ℝ ⊕ ℝ) ℝ, IsAEChart (Multiplicative ℝ) ℝ e →
        e ∈ aeAtlas (Multiplicative ℝ) ℝ (ℝ ⊕ ℝ) := by
  have hrefl : OpenPartialHomeomorph.refl ℝ ∈ aeAtlas (Multiplicative ℝ) ℝ ℝ := by
    rw [aeAtlas_line]
    exact StructureGroupoid.subset_maximalAtlas _ (chartedSpaceSelf_atlas.2 rfl)
  refine ⟨?_, fun e he => ?_⟩
  · letI := twoLinesAtlas
    haveI := twoLinesAtlas_hasGroupoid
    rw [Sing, compl_empty_iff]
    exact support_maximalAtlas
  · have := he.trans_chart_mem_aeAtlas hrefl
    rwa [OpenPartialHomeomorph.trans_refl] at this

/-- **Without gluing the natural causality is not unique, under DEC-25 too.** `ℝ ⊔ ℝ`, a singular
`(G,X)`-manifold for the translations of the timelike line with no singular point, and one model
space `ℝ` with the same structure and causality: the causality `C` of `GX_maximal_twoLines` is
natural (`IsAtlasCausalityDEC25`) and glues, and a precausality `P ≠ C` with an open chronology, which
does not glue, makes every chart of the maximal a.e. atlas and every `X_A`-chart an isomorphism as
well. -/
theorem twoLines_dec25_not_unique :
    Sing (Multiplicative ℝ) ℝ (ℝ ⊕ ℝ) = ∅ ∧
      ∃ (C : Causality (ℝ ⊕ ℝ)) (P : Precausality (ℝ ⊕ ℝ)), P.OpenChronology ∧
        C.toPrecausality ≠ P ∧
        IsAtlasCausalityDEC25 (Multiplicative ℝ) C timelikeLine (fun _ : Unit => timelikeLine) ∧
        ¬ P.AbsolutelyMinimal ∧ C.toPrecausality.Glues ∧ ¬ P.Glues ∧
        (∀ e ∈ aeAtlas (Multiplicative ℝ) ℝ (ℝ ⊕ ℝ),
          P.ChartIso timelikeLine.toPrecausality e) ∧
        ∀ (_ : Unit) (e : OpenPartialHomeomorph (ℝ ⊕ ℝ) ℝ), IsAEChart (Multiplicative ℝ) ℝ e →
          P.ChartIso timelikeLine.toPrecausality e := by
  obtain ⟨-, -, C, P, hP, hne, hmin, hmin', hg, hg', hiso⟩ := GX_maximal_not_unique
  obtain ⟨hsing, hA⟩ := twoLines_dec25_atlas
  exact ⟨hsing, C, P, hP, hne,
    ⟨fun e he => (hiso e he).1, fun _ e he => (hiso e (hA e he)).1, hmin⟩, hmin', hg, hg',
    fun e he => (hiso e he).2, fun _ e he => (hiso e (hA e he)).2⟩

/-- The gluing half, on causalities: a natural causality on `ℝ ⊔ ℝ`, which glues. -/
theorem twoLines_dec25_natural :
    Sing (Multiplicative ℝ) ℝ (ℝ ⊕ ℝ) = ∅ ∧
      ∃ C : Causality (ℝ ⊕ ℝ), C.toPrecausality.Glues ∧
        IsAtlasCausalityDEC25 (Multiplicative ℝ) C timelikeLine (fun _ : Unit => timelikeLine) :=
  let ⟨h, C, _, _, _, hC, _, hg, _⟩ := twoLines_dec25_not_unique
  ⟨h, C, hg, hC⟩

end NoGluing

end Causal
