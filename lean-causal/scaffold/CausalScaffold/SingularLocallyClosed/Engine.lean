import Causal.Remarks.SingularLocallyClosed
import CausalScaffold.GerochIIIImpI

/-!
# The local causal closedness of `E_{≥0}`-manifolds, in the Geroch engine's vocabulary

Programme target T-loc-singular-locally-closed. **No label is marked.** Cited: `theo:geroch_sing` —
`ETT.tex:1771` (its step (iii)⇒(i), in the readings of DEC-14, DEC-18, DEC-25 and DEC-149).

`Causal.Remarks.SingularLocallyClosed` writes the property out; here it is read as the engine's
`Causality.IsCausallyClosedOn` and `Causality.LocallyCausallyClosed` (`CausalScaffold.GerochEquiv`),
by unfolding, and the engine is applied once, to check that the form is the one it takes. This module
is separate, and stays in the scaffold, because the first engine is there; `Causal.GerochClosedOnly` needs no such engine.

## What is proved (no `sorry` in this file, none beneath it)

* `isCausallyClosedOn_iff_chartImage`: the engine's property through a chart isomorphism, both ways.
* `exists_isCausallyClosedOn`, **`locallyCausallyClosed`**: every `E_{≥0}`-manifold is locally
  causally closed (basis form, and the engine's hypothesis).
* `exists_isOpen_closure_le_top`: at a strongly causal one, `≤_M` itself is closed on `W × W` for
  arbitrarily small open `W ∋ p`.
* `globallyHyperbolic_of_isCauchySurface`: (iii)⇒(i) of `theo:geroch_sing` at a strongly causal,
  Hausdorff, second countable `E_{≥0}`-manifold, with no closedness hypothesis.
* `puncture_locallyCausallyClosed`: `E₀` minus a point of its axis is strongly causal and locally
  causally closed and has no Cauchy surface (it is not globally hyperbolic).

## SCOPE (disclosed)

* The equivalence of `theo:geroch_sing` and its « Moreover » are left to T-loc-singular-geroch.
* `Causal.SingularRowsGeroch.geroch_sing_iii_imp_i` (`CausalScaffold.SingularRowsGerochEquiv`) is the
  same statement with a `ConnectedSpace` hypothesis, and has no `sorry` since DEC-384.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

namespace SingularLocallyClosed

open MassAModelsInstance

/-- The engine's property through a chart isomorphism, for `U` open in the source. -/
theorem isCausallyClosedOn_iff_chartImage {M : Type u} [TopologicalSpace M] {X : Type v}
    [TopologicalSpace X] {C : Causality M} {D : Causality X} {e : OpenPartialHomeomorph M X}
    (h : ChartIso C D e) {U : Opens M} (hU : U ≤ chartSource e) :
    C.IsCausallyClosedOn U ↔ D.IsCausallyClosedOn (chartImage e U) :=
  closure_le_inter_subset_iff h hU

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- `exists_opens_closure_le` with the engine's name for the property. -/
theorem exists_isCausallyClosedOn
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (p : M)
    {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ C.IsCausallyClosedOn U :=
  exists_opens_closure_le hC p hN

/-- **Every `E_{≥0}`-manifold is locally causally closed**, the hypothesis of the engine (DEC-149). -/
theorem locallyCausallyClosed
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.LocallyCausallyClosed := fun p =>
  let ⟨U, hp, _, hU⟩ := exists_isCausallyClosedOn hC p univ_mem
  ⟨U, hp, hU⟩

/-- At a strongly causal `E_{≥0}`-manifold the **global** relation `≤_M` is closed near every point,
on arbitrarily small open sets. -/
theorem exists_isOpen_closure_le_top (hmin : C.AbsolutelyMinimal)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hSC : C.StronglyCausal) (p : M) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ N ∧
      closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (W ×ˢ W) ⊆ {z : M × M | C.le ⊤ z.1 z.2} :=
  (locallyCausallyClosed hC).exists_isOpen hSC (SFALocal.causallyArcConnected hmin hC) hN

/-- **(iii)⇒(i) of `theo:geroch_sing`** at a strongly causal (DEC-18), Hausdorff, second countable
`E_{≥0}`-manifold: a Cauchy surface makes it globally hyperbolic. -/
theorem globallyHyperbolic_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hmin : C.AbsolutelyMinimal)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hSC : C.StronglyCausal) (h : ∃ S : Set M, C.IsCauchySurface S) : C.GloballyHyperbolic :=
  SingularRowsGeroch.geroch_sing_iii_imp_i_of_locallyCausallyClosed hmin hC hSC
    (locallyCausallyClosed hC) h

end Manifold

section Puncture

attribute [local instance] E0GX.singularGX

/-- **`E₀` minus a point of its axis**, natural causality: strongly causal, locally causally closed,
with `≤` not closed, and without a Cauchy surface. -/
theorem puncture_locallyCausallyClosed {C : Causality CupCapBTZCounterexample.puncture}
    (hC : SFALocalE0.IsE0Natural C) :
    C.StronglyCausal ∧ C.LocallyCausallyClosed ∧
      ¬ IsClosed {z : CupCapBTZCounterexample.puncture × CupCapBTZCounterexample.puncture |
        C.le ⊤ z.1 z.2} ∧
      ¬ ∃ S : Set CupCapBTZCounterexample.puncture, C.IsCauchySurface S := by
  have hiso := CupCapBTZCounterexample.isoChartsCoverDEC25 hC
  have hSC := CupCapBTZCounterexample.stronglyCausal hC
  exact ⟨hSC, locallyCausallyClosed hiso, (puncture_locally_not_globally_closed hC).2.1, fun h =>
    CupCapBTZCounterexample.not_globallyHyperbolic hC
      (globallyHyperbolic_of_isCauchySurface hC.2.2 hiso hSC h)⟩

end Puncture

end SingularLocallyClosed

end Causal
