import Causal.Port.E0SingularFlat
import Causal.NoGluing.TopEnlarge

/-!
# Read in a chart is not enough without gluing: `topTotal` at `E₀`

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). Not marked: `rem:btz_pas_tarentin` —
`ETT.tex:1358`. It restates `Causal.SFALocalE0.e0_topTotal_separates`.

**A module of its own**, because its witness needs the model `E₀` (`Causal.Port.*`), which the other
modules of `NoGluing` do not import.

> Every point of a $\mass{\geq 0}$-manifold is strongly tarentin in the future, and the points
> which fail to be strongly tarentin in the past are exactly the BTZ points: this is immediate
> from Definitions \ref{defi:causal_Ealpha} and \ref{defi:causal_E0} read in a chart.
> (`rem:btz_pas_tarentin`, `ETT.tex:1358–1362`)

* `Precausality.IsoChartsCover`: `Causal.SFATransfer.IsoChartsCover`, copied word for word on
  precausalities, with its bridge `Causality.isoChartsCover_iff_toPrecausality`.
* **`e0_topTotal_separates`**: `topTotal E0.causality` has an open chronology and an isomorphic chart
  into `E₀` at every point; every point, the axis included, is strongly tarentin in the past; it does
  not glue.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `topTotal E0.causality` as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the cover by isomorphic charts, into `E^{1,2}` or `E₀` | ✓ carried, on precausalities |

## SCOPE (disclosed)

* Among causalities that glue the BTZ half does hold in the charts: `Causal.SFATransfer` and
  `Causal.Port.SFALocalE0`, from absolute minimality. This witness says that gluing is what it uses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u v y z

section Cover

variable {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X]
  {A : Type z} {Xα : A → Type y} [∀ a, TopologicalSpace (Xα a)]

/-- **The isomorphic charts cover `M`**: at every point some chart into `X`, or into one of the
models `Xα a`, is an isomorphism for `P` (`Causal.SFATransfer.IsoChartsCover`, word for word). -/
def Precausality.IsoChartsCover (P : Precausality M) (QX : Precausality X)
    (QY : ∀ a, Precausality (Xα a)) : Prop :=
  ∀ x : M, (∃ e : OpenPartialHomeomorph M X, x ∈ e.source ∧ P.ChartIso QX e) ∨
    ∃ a, ∃ e : OpenPartialHomeomorph M (Xα a), x ∈ e.source ∧ P.ChartIso (QY a) e

theorem Causality.isoChartsCover_iff_toPrecausality (C : Causality M) (DX : Causality X)
    (DY : ∀ a, Causality (Xα a)) : Causal.SFATransfer.IsoChartsCover C DX DY ↔
      C.toPrecausality.IsoChartsCover DX.toPrecausality fun a => (DY a).toPrecausality := Iff.rfl

end Cover

namespace NoGluing

namespace SFALocalE0

open SFATransfer

/-- **Read in a chart is not enough for the BTZ half: gluing is needed.** `topTotal E0.causality`
(the relations of `E₀` on every open set `≠ E₀`, every pair related at `E₀`) has an open chronology
and an isomorphic chart into `E₀` at every point (the identity restricted to the complement of a
point), `Z⁺ = E₀`, and it is tarentin; yet every point, the axis included, is strongly tarentin in the
past, and it is not absolutely minimal, so does not glue. -/
theorem e0_topTotal_separates :
    (topTotal E0.causality.toPrecausality).OpenChronology ∧
      (topTotal E0.causality.toPrecausality).IsoChartsCover (minkowski 2).toPrecausality
        (fun _ : Unit => E0.causality.toPrecausality) ∧
      (∀ p, p ∈ (topTotal E0.causality.toPrecausality).Zplus) ∧
      (topTotal E0.causality.toPrecausality).Tarentin ∧
      (∀ p : E0, p ∈ (topTotal E0.causality.toPrecausality).Zminus) ∧
      ¬ (topTotal E0.causality.toPrecausality).AbsolutelyMinimal ∧
      ¬ (topTotal E0.causality.toPrecausality).Glues := by
  have hne : ∀ x : E0, ∃ y : E0, y ≠ x := fun x =>
    ⟨(x.1 + 1, x.2), fun h => by
      have h1 := congrArg Prod.fst h
      simp at h1⟩
  have hp : ((0 : ℝ), (0 : ℂ)) ∈ E0.axis := rfl
  have hnot : ¬ (topTotal E0.causality.toPrecausality).AbsolutelyMinimal :=
    topTotal_not_absolutelyMinimal_of_not_lt (x := ((0 : ℝ), (0 : ℂ))) (y := ((0 : ℝ), (0 : ℂ)))
      (E0LM.e0_locNoPast ⊤ _ hp _)
  refine ⟨topTotal_openChronology E0.causality.openChronology, fun x => ?_, topTotal_mem_Zplus _,
    topTotal_tarentin _, topTotal_mem_Zminus _, hnot,
    Precausality.not_glues_of_not_absolutelyMinimal hnot⟩
  obtain ⟨y, hyx⟩ := hne x
  refine Or.inr ⟨(), (OpenPartialHomeomorph.refl E0).restrOpen ({y}ᶜ) isOpen_compl_singleton,
    by simpa using hyx.symm,
    chartIso_topTotal (Causal.SFATransfer.chartIso_restrOpen_refl E0.causality _) ?_⟩
  intro h
  have hy : y ∈ chartSource
      ((OpenPartialHomeomorph.refl E0).restrOpen ({y}ᶜ) isOpen_compl_singleton) :=
    h ▸ (trivial : y ∈ (⊤ : Opens E0))
  simp [mem_chartSource] at hy

end SFALocalE0

end NoGluing

end Causal
