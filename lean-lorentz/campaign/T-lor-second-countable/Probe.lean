import Lorentz.SecondCountable
import Lorentz.IsometryRigid
import Causal.CBG.Geometry

/-! Probe: the field `secondCountable_of_cauchy` of `Causal.CBG.Geometry`, in its exact shape, for the
structures « smooth time-oriented Lorentzian metric modelled on `E` » (the `Str` and `pre` of
`campaign/T-loc-vacuum-rigid/Probe.lean`, copied). Not part of the library. -/

open Set TopologicalSpace
open scoped Manifold ContDiff

universe u
namespace Probe

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Str (M : Type u) [TopologicalSpace M] where
  [cs : ChartedSpace E M]
  [man : IsManifold 𝓘(ℝ, E) ∞ M]
  [man1 : IsManifold 𝓘(ℝ, E) 1 M]
  g : Lorentz.Metric E M
  smooth : g.IsCkMetric ∞
  τ : Lorentz.TimeOrientation g

noncomputable def pre : Causal.CBG.PreGeometry.{u} where
  Str M _ := Str E M
  causality s := letI := s.cs; haveI := s.man1; s.τ.causality
  IsMor s t W f := letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
    s.τ.IsMorOn t.τ ∞ W f

/-- The type of the field, copied from `Causal/CBG/Geometry.lean`, `Str` and `causality` being those of a
`PreGeometry`. -/
def Field (P : Causal.CBG.PreGeometry.{u}) : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (s : P.Str M), (P.causality s).GloballyHyperbolic → ∀ S : Set M,
    (P.causality s).IsCauchySurface S → SecondCountableTopology S → SecondCountableTopology M

/-- `Field` is the field: every `Geometry` has it by projection. -/
example (G : Causal.CBG.Geometry.{u}) : Field G.toPreGeometry := G.secondCountable_of_cauchy

theorem field [FiniteDimensional ℝ E] : Field (pre E) := by
  intro M _ _ _ s
  obtain ⟨g, hg, τ⟩ := s
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  exact τ.secondCountable_of_cauchy
    (hg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))

end Probe

set_option pp.fullNames true
#check @Lorentz.Metric.secondCountableTopology
#check @Lorentz.Metric.secondCountableTopology_of_isStrong
#print axioms Probe.field
#print axioms Lorentz.secondCountableTopology_of_isLindelof_reach
#print axioms Lorentz.Metric.secondCountableTopology
#print axioms Lorentz.Metric.secondCountableTopology_of_isStrong
#print axioms Lorentz.TimeOrientation.secondCountable_of_cauchy
#print axioms Lorentz.minkowski_secondCountableTopology
#print axioms Lorentz.minkowski_secondCountable_of_cauchy
