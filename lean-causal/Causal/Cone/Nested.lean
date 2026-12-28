import Causal.NestedClosed
import Causal.Cone.Local
import Causal.Cone.Timelike

/-!
# Two cone pairs, one inside the other

ETT programme, cone layer (T-abs-nested-local-closedness). **No label is marked.** `Causal.NestedClosed`
for the causalities of two cone pairs `P`, `Q` on a Hausdorff `C¹` manifold of finite dimension, the closed cones of
`P` inside those of `Q`. `P` has no singular point; then its causality is locally closed
(`Causal.ConePair.exists_opens_closure_le`), so nothing global is asked of `P`.

* `ConePair.globallyHyperbolic_of_subset`: `Q` globally hyperbolic, with a timelike vector at every point ⇒ `P`
  globally hyperbolic. The open cones of `P` may be empty.
* `ConePair.inextensibleNestedOn_of_subset`, `ConePair.isCauchySurfaceOn_of_subset`,
  `ConePair.dependenceDomain_subset_of_subset`: on every open `W`, for a causal `P` with a timelike vector at every
  point.
* `ConePair.globallyHyperbolic_isCauchySurface_of_subset`: both. Instance: `Causal.Model.ConeFieldNested`, the cones
  `‖dx‖ ≤ a dt`, `a ≤ 1`, in Minkowski space.

## Hypothesis checklist

| | here |
|---|---|
| no singular point | ✓ asked of `P` only |
| a timelike vector at every point | ✓ of `Q` for the global hyperbolicity (tarentin); of `P` for the curves (no causal end) |
| inclusion | ✓ of the closed cones only |
| `M` Hausdorff, finite dimension | ✓ asked; second countability not used |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

namespace Causal

namespace ConePair

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {P Q : ConePair E M}
  {W : Opens M} {S : Set M}

/-- Limits of causal pairs near a regular point are causal pairs nearby. -/
theorem localLimitsAt {p : M} (hreg : IsRegularCone (coneAt P.causal.carrier p)) :
    NestedClosed.LocalLimitsAt P.causality W p := fun N _ hpN => by
  obtain ⟨U, V, h1, h2, h3, h4, -⟩ := P.exists_opens_closure_le hreg (N.isOpen.mem_nhds hpN)
  exact ⟨U, h1, fun _ hz => P.causality.le_mono (fun x hx => h3 (h2 hx)) (h4 hz)⟩

/-- Without singular point and with a timelike vector at every point, no point is a causal end. -/
theorem noCausalEndpoint (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : P.causality.NoCausalEndpoint :=
  ⟨Causality.noPastEndpoint_def.2 fun x => Jminus_ne_singleton (hne x) (hreg x),
    fun x => Jplus_ne_singleton (hne x) (hreg x)⟩

variable [T2Space M]

/-- **Closed cones inside those of a globally hyperbolic pair**: `P` is globally hyperbolic, if it has no singular
point. -/
theorem globallyHyperbolic_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier)
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hneQ : ∀ x, (coneAt Q.timelike.carrier x).Nonempty) (hG : Q.causality.GloballyHyperbolic) :
    P.causality.GloballyHyperbolic :=
  Causality.GloballyHyperbolic.of_nested_of_localLimits (fun _ _ hxy => leNested_of_subset h hxy) hG
    (tarentin hneQ) (P.localLimits_le hreg)

/-- **Inextensible curves are nested on every open set.** -/
theorem inextensibleNestedOn_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier)
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) (hcaus : P.causality.IsCausal) :
    Causality.InextensibleNestedOn P.causality Q.causality W :=
  Causality.inextensibleNestedOn_of_causallyArcConnected ((leNested_of_subset h).curveNestedOn W)
    P.causality_causallyArcConnected hcaus (noCausalEndpoint hreg hne) fun p _ => localLimitsAt (hreg p)

/-- **A Cauchy surface of `W` for the wider cones is one for the narrower.** -/
theorem isCauchySurfaceOn_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier)
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) (hcaus : P.causality.IsCausal)
    (hS : Q.causality.IsCauchySurfaceOn W S) : P.causality.IsCauchySurfaceOn W S :=
  hS.of_nested (inextensibleNestedOn_of_subset h hreg hne hcaus)

/-- **The domains of dependence of the narrower cones are larger.** -/
theorem dependenceDomain_subset_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier)
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) (hcaus : P.causality.IsCausal) (S : Set M) :
    Q.causality.dependenceDomain W S ⊆ P.causality.dependenceDomain W S :=
  Causality.dependenceDomainOn_subset_of_nested (inextensibleNestedOn_of_subset h hreg hne hcaus) S

/-- **Global hyperbolicity and the Cauchy surface pass to narrower cones.** -/
theorem globallyHyperbolic_isCauchySurface_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier)
    (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) (hneQ : ∀ x, (coneAt Q.timelike.carrier x).Nonempty)
    (hG : Q.causality.GloballyHyperbolic) (hS : Q.causality.IsCauchySurface S) :
    P.causality.GloballyHyperbolic ∧ P.causality.IsCauchySurface S := by
  have hGP := globallyHyperbolic_of_subset h hreg hneQ hG
  exact ⟨hGP, isCauchySurfaceOn_of_subset (W := ⊤) h hreg hne hGP.1 hS⟩

end ConePair

end Causal
