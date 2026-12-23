import Causal.Model.UnionGloballyHyperbolic
import Causal.NoGluing.TimelikeLineTop
import Causal.NoGluing.ChronalNeighboursOn

/-!
# The gluing of a union of globally hyperbolic open sets cannot be dropped: a precausality

Programme target `T-abs-gluing-witnesses` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 3). No label of `ETT.tex` is certified here. This is a model module: it imports
`Causal.Model.UnionGloballyHyperbolic`, for the half-lines `halfLines` and the Cauchy surface
`{0}` of their intersections; no ETT-layer module may import it. It restates, for the
precausality `NoGluing.timelikeLineTop`, the two theorems of that module on the causality
`Causal.timelikeLineTop`, under the same names with `NoGluing` after `Causal`.

> * `timelikeLineTop` does not glue. When gluing becomes a field of `Causality` (DEC-167,
>   `docs/GLUING-DESIGN.md`, step 3) it is a precausality only, and
>   `timelikeLineTop_union_counterexample` is to be restated about precausalities or removed.
> (`Causal.Model.UnionGloballyHyperbolic`, SCOPE)

* `NoGluing.timelikeLineTop_le_iff`: on an open set other than `ℝ`, its `≤` is the timelike line's.
* `NoGluing.timelikeLineTop_union_counterexample`: on `]-∞, 1[` and `]-1, +∞[`, with `S = {0}`,
  every hypothesis of `Causality.globallyHyperbolicOn_iSup` on the members and on their
  intersections holds; the union `ℝ` is not globally hyperbolic, and the precausality is not
  absolutely minimal on it.

## Hypothesis checklist

| `Causality.globallyHyperbolicOn_iSup` | here |
|---|---|
| a causality | ⚠ restated: a precausality with `OpenChronology` |
| `hW`: absolutely minimal on the union | ✗ fails |
| `ℝ` Hausdorff, second countable; `hG`, `hC`, `hP`, `hN`, `hS`, `hpair` | ✓ carried |

## SCOPE (disclosed)

* It says nothing about causalities that glue: for them `hW` always holds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

namespace NoGluing

theorem timelikeLineTop_le_iff {V : Opens ℝ} (hV : V ≠ ⊤) {x y : ℝ} :
    timelikeLineTop.le V x y ↔ timelikeLine.le V x y := (timelikeLineTop_agree hV x y).1

/-- **The gluing of the union cannot be dropped** (hypothesis `hW` of
`Causality.globallyHyperbolicOn_iSup`), among precausalities with an open chronology.
`timelikeLineTop` is the timelike line on every open set other than `ℝ`, and relates all the
points of `ℝ` in `ℝ`. On the half-lines `]-∞, 1[` and `]-1, +∞[`, whose union is `ℝ`, with
`S = {0}`, every other hypothesis of `Causality.globallyHyperbolicOn_iSup` holds, and the union
is not globally hyperbolic. -/
theorem timelikeLineTop_union_counterexample :
    timelikeLineTop.OpenChronology ∧
    (∀ b, timelikeLineTop.GloballyHyperbolicOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.CausallyArcConnectedOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.PushUpOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.ChronalNeighboursOn (halfLines b)) ∧
    (∀ b, timelikeLineTop.IsCauchySurfaceOn (halfLines b) {0}) ∧
    (∀ b b', timelikeLineTop.IsCauchySurfaceOn (halfLines b ⊓ halfLines b') {0}) ∧
    ¬ timelikeLineTop.GloballyHyperbolicOn (⨆ b, halfLines b) ∧
    ¬ timelikeLineTop.AbsolutelyMinimalOn (⨆ b, halfLines b) := by
  have hle : ∀ b, ∀ V : Opens ℝ, V ≤ halfLines b → ∀ x y,
      timelikeLine.le V x y ↔ timelikeLineTop.le V x y := fun b V hV x y =>
    (timelikeLineTop_le_iff (halfLines_ne_top hV)).symm
  have hS₂ : ∀ b b', timelikeLineTop.IsCauchySurfaceOn (halfLines b ⊓ halfLines b') {0} :=
    fun b b' => Precausality.isCauchySurfaceOn_of_agree (P := timelikeLine.toPrecausality)
      (fun V hV => hle b V (hV.trans inf_le_left))
      ((timelikeLine.isCauchySurfaceOn_iff_toPrecausality _ _).1 (halfLines_isCauchySurfaceOn b b'))
  refine ⟨timelikeLineTop_openChronology, fun b => ?_, fun b V hV p q => ?_, fun b V hV x y z => ?_,
    fun b => timelikeLine_chronalNeighbours.chronalNeighboursOn (halfLines b),
    fun b => by simpa using hS₂ b b, hS₂, ?_, ?_⟩
  · have h := timelikeLine_globallyHyperbolicOn (halfLines b)
    refine ⟨fun x y h₁ h₂ => h.1 ((hle b _ le_rfl x y).2 h₁) ((hle b _ le_rfl y x).2 h₂),
      fun p q => ?_⟩
    have : timelikeLineTop.diamond (halfLines b) p q = timelikeLine.diamond (halfLines b) p q := by
      ext z
      rw [Precausality.mem_diamond, Causality.mem_diamond, hle b _ le_rfl, hle b _ le_rfl]
    rw [this]; exact h.2 p q
  · have hC := timelikeLine_causallyArcConnected V le_top p q
    refine ⟨(hle b V hV p q).symm.trans (hC.1.trans (exists_congr fun c =>
      and_congr_left' ?_)), hC.2⟩
    exact ⟨Precausality.causalCurveOn_of_agree (P := timelikeLine.toPrecausality)
        fun O hO => hle b O (hO.trans hV),
      Precausality.causalCurveOn_of_agree (Q := timelikeLine.toPrecausality)
        fun O hO x y => (hle b O (hO.trans hV) x y).symm⟩
  · have hP := Causality.pushUp_iff.1 timelikeLine_pushUp V (x := x) (y := y) (z := z)
    exact ⟨fun h₁ h₂ => hP.1 h₁ ((hle b V hV y z).2 h₂),
      fun h₁ h₂ => hP.2 ((hle b V hV x y).2 h₁) h₂⟩
  · rw [iSup_halfLines]
    exact timelikeLine_isGloballyHyperbolicOn_not
  · rw [iSup_halfLines]
    exact fun h => timelikeLineTop_not_absolutelyMinimal (Precausality.absolutelyMinimal_iff.2 h)

end NoGluing

end Causal
