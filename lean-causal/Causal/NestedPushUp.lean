import Causal.NestedCausalities
import Causal.LadderLocal

/-!
# Push-up and causal plainness pass to a smaller `≤` with the same `≪`

Programme target `T-loc-lipschitz-plain`, its general step (layer 1: two causalities, no model, no
metric notion). Cited, **unmarked**: `defi:pushup`, `defi:causalement_plat` are definitions of
`Causal.Properties`; no statement of `ETT.tex` is proved here.

> A topological spacetime $M$ has the \emph{push-up property} if for every open subset $\U$ of $M$ and
> every $x\in \U$,
> $$J^\pm_\U\left(I^\pm_\U(x)\right)\subset I^\pm_\U(x) \qquad\text{and}\qquad I^\pm_\U\left(J^\pm_\U(x)\right)\subset I^\pm_\U(x)$$
> (`defi:pushup`, `ETT.tex:308–310`)

> A topological spacetime $M$ is \emph{causally plain} if for every open subset $\U$ of $M$ and every
> $A\subset \U$, $$\mathrm{Int}\left(J^\pm_\U(A)\right)\subset \overline{I^\pm_\U(A)}$$
> (`defi:causalement_plat`, `ETT.tex:284–285`)

## What is here (no `sorry`)

`C` is the causality with the smaller `≤`, `C'` the other: `LeNested C C'`
(`Causal.NestedCausalities`).

* `PushUp.of_leNested`, `LocallyPushUp.of_leNested`, `PushUpOn.of_leNested`: if moreover `C` and `C'`
  have the same `≪`, push-up of `C'`, global, local or on an open `W`, passes to `C`.
* `CausallyPlain.of_leNested`: if `≪` of `C'` is contained in `≪` of `C`, causal plainness of `C'`
  passes to `C`.
* `PushUpOn.of_map`: the same descent when the second causality lives on another space `X` and is
  compared with `C` along a map `f : M → X`, over the open subsets of one open `W`. The three push-up
  lemmas above are the case `f = id`. `ChartIso.pushUpOn` (`Causal.Remarks.MassiveManifold`) is the case of a chart with
  equal `≤`; here `≤` need only be sent into `≤`.

The use: the `≤` of piecewise C¹ causal curves of a Lipschitz Lorentzian metric is contained in the
one of its locally Lipschitz causal curves, and `≪` is the same, so push-up passes to it from
`LipschitzMetric.pushUp` without a proof that the two `≤` are equal (package `lean-lorentz`,
`Lorentz.TimeOrientation.causality_pushUp`).

## Hypothesis checklist

| hypothesis | `PushUp`, `LocallyPushUp`, `PushUpOn` | `CausallyPlain` |
|---|---|---|
| `LeNested C C'` | ✓ asked | ✓ asked |
| `LtNested C C'` | ✓ asked | ⚠ weakened: not used |
| `LtNested C' C` | ✓ asked | ✓ asked |
| separation, countability of `M` | ⚠ weakened: not used | ⚠ weakened: not used |

`PushUpOn.of_map` asks the same three over the open subsets `V` of `W`; the last one is asked only
between two points of `V`.

## SCOPE (disclosed)

* **One direction.** Nothing is claimed from the smaller `≤` to the larger.
* **Causal openness is not in the list.** `J⁺_U(V)` of `C` is only a subset of that of `C'`, so the
  argument does not apply. With chronal neighbours it follows from push-up
  (`PushUp.causallyOpen_of_chronalNeighbours`, `Causal.LadderLocal`).
* **Sharpness is not studied**: no counterexample shows that a nesting cannot be dropped.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace

universe u v

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {X : Type v} [TopologicalSpace X]
  {C C' : Causality M} {D : Causality X}

/-- **Push-up descends along a map**: over the open subsets `V` of `W`, if `f` sends `≤_V` into the
`≤` of an open `V'` of `W'` and `≪_V` into its `≪`, and reflects `≪` between points of `V`, then
push-up on `W'` gives push-up on `W`. Nothing is asked of the converse for `≤`. -/
theorem PushUpOn.of_map {f : M → X} {W : Opens M} {W' : Opens X} (h : D.PushUpOn W')
    (hf : ∀ V : Opens M, V ≤ W → ∃ V' : Opens X, V' ≤ W' ∧
      (∀ ⦃x y⦄, C.le V x y → D.le V' (f x) (f y)) ∧
      (∀ ⦃x y⦄, C.lt V x y → D.lt V' (f x) (f y)) ∧
      ∀ ⦃x y⦄, x ∈ V → y ∈ V → D.lt V' (f x) (f y) → C.lt V x y) : C.PushUpOn W := by
  intro V hV x y z
  obtain ⟨V', hV', hle, hlt, hlt'⟩ := hf V hV
  exact ⟨fun hxy hyz ↦ hlt' (C.lt_mem_left hxy) (C.le_mem_right hyz)
      ((h V' hV').1 (hlt hxy) (hle hyz)),
    fun hxy hyz ↦ hlt' (C.le_mem_left hxy) (C.lt_mem_right hyz)
      ((h V' hV').2 (hle hxy) (hlt hyz))⟩

/-- **Push-up on `W` passes to a smaller `≤` with the same `≪`.** -/
theorem PushUpOn.of_leNested {W : Opens M} (h : C'.PushUpOn W) (hle : LeNested C C')
    (hlt : LtNested C C') (hlt' : LtNested C' C) : C.PushUpOn W :=
  h.of_map (f := id) fun V hV ↦ ⟨V, hV, fun _ _ h ↦ hle h, fun _ _ h ↦ hlt h, fun _ _ _ _ h ↦ hlt' h⟩

/-- **Push-up passes to a smaller `≤` with the same `≪`.** -/
theorem PushUp.of_leNested (h : C'.PushUp) (hle : LeNested C C') (hlt : LtNested C C')
    (hlt' : LtNested C' C) : C.PushUp :=
  pushUpOn_top.1 ((pushUpOn_top.2 h).of_leNested hle hlt hlt')

/-- **Local push-up passes to a smaller `≤` with the same `≪`.** -/
theorem LocallyPushUp.of_leNested (h : C'.LocallyPushUp) (hle : LeNested C C')
    (hlt : LtNested C C') (hlt' : LtNested C' C) : C.LocallyPushUp := fun x ↦
  let ⟨W, hx, hW⟩ := h x
  ⟨W, hx, hW.of_leNested hle hlt hlt'⟩

/-- **Causal plainness passes to a smaller `≤` with a larger `≪`**: `int J_C ⊆ int J_C'` lies in the
closure of `I_C' ⊆ I_C`. -/
theorem CausallyPlain.of_leNested (h : C'.CausallyPlain) (hle : LeNested C C')
    (hlt' : LtNested C' C) : C.CausallyPlain := by
  intro U A
  have h1 : C.Jplus U A ⊆ C'.Jplus U A := by rintro y ⟨a, ha, hy⟩; exact ⟨a, ha, hle hy⟩
  have h2 : C.Jminus U A ⊆ C'.Jminus U A := by rintro y ⟨a, ha, hy⟩; exact ⟨a, ha, hle hy⟩
  have h3 : C'.Iplus U A ⊆ C.Iplus U A := by rintro y ⟨a, ha, hy⟩; exact ⟨a, ha, hlt' hy⟩
  have h4 : C'.Iminus U A ⊆ C.Iminus U A := by rintro y ⟨a, ha, hy⟩; exact ⟨a, ha, hlt' hy⟩
  exact ⟨(interior_mono h1).trans ((h U A).1.trans (closure_mono h3)),
    (interior_mono h2).trans ((h U A).2.trans (closure_mono h4))⟩

end Causal.Causality
