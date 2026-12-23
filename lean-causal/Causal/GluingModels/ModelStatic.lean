import Causal.GluingModels.Tools
import Causal.Static
import Causal.Minkowski
import Causal.Model.Massive
import Causal.Model.EAlphaCauchy
import Causal.Model.FlatTimeCylinder
import Causal.Model.QuasilinearOneSided
import Causal.Flat.IsomCausal
import Causal.Flat.FlatSpacetime
import Causal.Flat.CBG
import Causal.ChainsCurves
import Causal.KBorelien
import Causal.CausalIsoInvariance

/-!
# Gluing inventory (DEC-167), model layer: static spacetimes and flat `(G,X)`-manifolds

No paper label is certified by this file. The models of the inventory of `T-abs-gluing-models`
that are static spacetimes over a geodesic space, or flat `(Isom 𝐄^{1,d}, 𝐄^{1,d})`-manifolds, all
glue **hereditarily** (`∀ W, C.AbsolutelyMinimalOn W`), hence on `M`:

* from causal arc-connectedness (`cor:causalement_connexe_minimal`, `ETT.tex:458`, on every
  open): `staticCausality X` (every geodesic `X`), so Minkowski space, the massive models `E_α`,
  Hörmann's cosmic string, the half-plane `staticCausality (Ioi 0)` of `Causal.ChainsCurves`, the
  slope-`δ` cone (a transport of a static causality), the flat time cylinder;
* the flat causality of a flat `(G,X)`-manifold and the transports by isometries:
  `Flat.flatCausality_absolutelyMinimalOn`, `Flat.isomTransport_absolutelyMinimalOn` (cited in the
  table, not restated);
* Minkowski space with spokes along a cone `A` (`Causal.KBorelien`, `rem:K_borelien`):
  `spokesPrecausality_glues`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| second countable, Hausdorff | ⚠ weakened: not used |
| spokes: `A` a cone (`c • z ∈ A` for `c > 0`) | ✓ carried, as in `spokes_absolutelyMinimal` |

## SCOPE (disclosed)

* Since the gluing field (DEC-308) the theorems of this file on a causality are instances of
  `Causality.absolutelyMinimalOn`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace GluingModels

open Set TopologicalSpace Topology Relation

/-! ### Static spacetimes -/

/-- **A static spacetime over a geodesic space glues hereditarily.** -/
theorem staticCausality_hereditary {X : Type*} [MetricSpace X] [GeodesicSpace X] :
    ∀ W : Opens (ℝ × X), (staticCausality X).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected staticCausality.causallyArcConnected

/-- Minkowski space glues hereditarily (also `Flat.minkowski_absolutelyMinimalOn`). -/
theorem minkowski_hereditary (n : ℕ) : ∀ W : Opens (Minkowski n), (minkowski n).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected minkowski_causallyArcConnected

/-- The massive model `E_α`, `α > 0`, glues hereditarily. -/
theorem massive_hereditary (α : ℝ) [Fact (0 < α)] :
    ∀ W : Opens (Massive α), (massive α).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected massive_causallyArcConnected

/-- Hörmann's cosmic string glues hereditarily. -/
theorem cosmicString_hereditary (α : ℝ) [Fact (0 < α)] :
    ∀ W : Opens (CosmicString α), (cosmicString α).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected cosmicString_causallyArcConnected

/-- The half-plane of `Causal.ChainsCurves` (`halfPlane_hypotheses`, the ladder's witness against
`… → causally_compact`) glues hereditarily. -/
theorem halfPlane_hereditary :
    ∀ W : Opens (ℝ × Ioi (0 : ℝ)), (staticCausality (Ioi (0 : ℝ))).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected staticCausality.causallyArcConnected

/-- The static cone of slope `δ` is causally arc-connected: a transport of a static causality. -/
theorem slopeCone_causallyArcConnected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (hδ : 0 < δ) : (slopeCone E δ hδ).CausallyArcConnected :=
  (isCausalIso_transport _ _).causallyArcConnected_iff.1 staticCausality.causallyArcConnected

/-- The static cone of slope `δ` glues hereditarily. -/
theorem slopeCone_hereditary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (hδ : 0 < δ) : ∀ W : Opens (ℝ × E), (slopeCone E δ hδ).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected (slopeCone_causallyArcConnected δ hδ)

theorem slopeCone_minimal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (hδ : 0 < δ) : (slopeCone E δ hδ).AbsolutelyMinimal :=
  absolutelyMinimal_of_forall (slopeCone_hereditary δ hδ)

/-! ### Flat manifolds -/

/-- The flat time cylinder glues hereditarily. -/
theorem timeCylinder_hereditary (d : ℕ) :
    ∀ W : Opens (Flat.TimeCylinder d), (Flat.timeCylinder d).AbsolutelyMinimalOn W :=
  forall_of_causallyArcConnected Flat.timeCylinder_causallyArcConnected

/-- The transport of Minkowski space by an isometry glues on `M`. -/
theorem isomTransport_minimal {d : ℕ} (g : Flat.isom d) : (Flat.isomTransport g).AbsolutelyMinimal :=
  absolutelyMinimal_of_forall (Flat.isomTransport_absolutelyMinimalOn g)

/-! ### Minkowski space with spokes -/

section Spokes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : Set E}

/-- **Minkowski space with spokes along a cone glues hereditarily**: `spokesPrecausality_glues`
(`Causal.KBorelien`), proved there on the precausality. -/
theorem spokes_hereditary (hA : ∀ z ∈ A, ∀ c : ℝ, 0 < c → c • z ∈ A) :
    ∀ W : Opens (ℝ × E), (spokesCausality A (Spokes.shrink_of_cone hA)).AbsolutelyMinimalOn W :=
  (spokesCausality A _).absolutelyMinimalOn

end Spokes

end GluingModels

end Causal
