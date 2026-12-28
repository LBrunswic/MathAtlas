import Causal.CBG.SliceOrder
import Causal.CBG.FromModel

/-!
# The future slice A4 of every local model, BTZ points included

T-abs-cauchy-slice-order. **No label is marked.** For a `Causal.CBG.LocalModel`: `LocalModel.sliceFuture` is the field A4
of `Causal.CBG.GermGeometry` on the future side, from the facts A2 of the model alone; the cone slices `coneSliceFuture` are
not used. `LocalModel.sliceFutureBTZ` is the residual at BTZ points that `Causal.CBG.FromModel` leaves to the model. The past
side is already a theorem there, `LocalModel.slicePast`, from the field `coneSlicePast`.

## SCOPE (disclosed)

* The cone-slice fields of `LocalModel` are not removed. The germ extensions A3 at BTZ points stay hypotheses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

universe u

namespace CBG

namespace LocalModel

variable (𝔐 : LocalModel.{u})

/-- **A4 future for every local model**, BTZ points included: the cone slices `coneSliceFuture` are not used. -/
theorem sliceFuture : 𝔐.SliceFuture :=
  𝔐.toPreGeometry.slice_future_of_facts (fun s _ => (𝔐.singularFlatAxioms_str s).causallyArcConnected)
    (fun s _ => (𝔐.singularFlatAxioms_str s).tarentin)
    (fun s hG S hS p => by
      letI := s.1; haveI := s.2
      exact 𝔐.isCompact_Jplus_inter_Jminus hG S hS p)
    fun s hG S hS p => by
      letI := s.1; haveI := s.2
      exact 𝔐.isCompact_Jminus_inter_Jplus hG S hS p

/-- The residual A4 at BTZ points holds for every local model. -/
theorem sliceFutureBTZ : 𝔐.SliceFutureBTZ :=
  fun s U S h1 h2 h3 h4 h5 p h6 h7 h8 O h9 _ => 𝔐.sliceFuture s U S h1 h2 h3 h4 h5 p h6 h7 h8 O h9

end LocalModel

end CBG

end Causal
