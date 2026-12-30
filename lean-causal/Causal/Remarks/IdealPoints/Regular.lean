import Causal.IdealPoints.Away
import Causal.Remarks.SingularClosure.Manifolds

/-!
# A singular flat spacetime and its regular part have the same completion

Target `T-abs-ideal-points`, question (4). One statement for the two kinds of added points: the points of
a massive line, which a branched covering adds above the closed set, and the BTZ-points, which a
BTZ-extension adds. Both are indecomposable futures of the regular part.

## What is proved (no `sorry` in this file)

* **`idealFutureEquiv_reg`**: an `E_{≥0}`-manifold and its regular part have the same completion.
* `trace_reg_injective`: if it is strongly causal and Hausdorff, each of its points, singular or not,
  is given by the trace of its chronological future on the regular part.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

open Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

namespace SingularClosure

variable [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **An `E_{≥0}`-manifold and its regular part have the same completion**: the points of the massive
lines and the BTZ-points are, alike, indecomposable futures of the regular part. -/
def idealFutureEquiv_reg [T1Space M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    IdealFuture C ≃ IdealFuture (GluedCausality.onOpen C (away (isClosed_sing' (M := M)) ⊤)) :=
  idealFutureEquiv_away dense_reg (fun _ _ => isRegularLimit_sing hC)
    (SFALocal.pushUp C.absolutelyMinimal hC)

/-- Each point of a strongly causal Hausdorff `E_{≥0}`-manifold is given by the trace of its
chronological future on the regular part. -/
theorem trace_reg_injective [T2Space M] (hs : C.StronglyCausal)
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    Function.Injective fun x : M =>
      (Subtype.val : away (isClosed_sing' (M := M)) ⊤ → M) ⁻¹' C.Iplus ⊤ {x} :=
  trace_injective (Dense.denseRange_val (dense_reg.mono fun _ hx => ⟨trivial, hx⟩)) fun _ _ h =>
    Iplus_injOn_Zplus hs (SFALocal.mem_Zplus hC _) (SFALocal.mem_Zplus hC _) h

end SingularClosure

end Causal
