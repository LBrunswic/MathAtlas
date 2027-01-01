import Causal.Model.CollapseTools
import Causal.Model.MarginCones
import Lorentz.MetricCone.Lipschitz
import Lorentz.Osgood.PushUp

/-!
# The chronology of a metric is the opening of its causality

The collapses of `Causal.InducedChronology` and `Causal.Model.CollapseTools`, for the causality of the locally Lipschitz causal curves of a metric
and the chronology of its time-like curves. Lecture notes `lectures/ett`, Theorems `thm:lipschitz` and `thm:osgood`. No paper label is certified.

* `TimeOrientation.coneCausality_pushUp_iff`: for every continuous metric, push-up is the conjunction of two collapses: `≤` is its open core, and `≪` is the
  opening of this core.
* **`TimeOrientation.coneCausality_collapses`**: for a locally Lipschitz metric, the four collapses hold; **`coneCausality_openings`**: on every open set,
  `x ≪ y`, `y ∈ Int J⁺(x)`, `x ∈ Int J⁻(y)`, `(x, y) ∈ Int ≤`, `x ∈ K⁻(y)` and `y ∈ K⁺(x)` are equivalent.
* `coneCausality_collapses_of_osgood`, `coneCausality_openings_of_osgood`: the same for a continuous metric which has near each point, along one time-like
  direction, a modulus with Osgood's condition.

## SCOPE (disclosed)

* For a continuous metric with a causal bubble, one of the two collapses fails. Which one, and examples of both: `Causal.Model.CollapseBubble`,
  `Causal.Model.CollapseUpper`, for cones which are those of continuous metrics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace
open scoped Manifold

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- **Push-up is the conjunction of two collapses**, for every continuous metric. -/
theorem coneCausality_pushUp_iff :
    τ.coneCausality.PushUp ↔ τ.coneCausality.CoreCollapse ∧ τ.coneCausality.ChronologyCollapse :=
  Causal.Causality.pushUp_iff_collapses (Causal.ConePair.chronalNeighbours (P := τ.conePair) τ.conePair_nonempty)

section Main

variable [FirstCountableTopology M] {U : Opens M} {x y : M}

/-- With push-up, all the openings and the chronology of the metric are one relation. -/
theorem coneCausality_openings_of_pushUp (hP : τ.coneCausality.PushUp) :
    (τ.coneCausality.Margin U x y ↔ τ.coneCausality.lt U x y) ∧ (τ.coneCausality.dual.Margin U y x ↔ τ.coneCausality.lt U x y) ∧
      (τ.coneCausality.Inner U x y ↔ τ.coneCausality.lt U x y) ∧ (x ∈ τ.coneCausality.Kminus U {y} ↔ τ.coneCausality.lt U x y) ∧
      (y ∈ τ.coneCausality.Kplus U {x} ↔ τ.coneCausality.lt U x y) := by
  obtain ⟨-, hO, hI, hlt⟩ := Causal.ConePair.classical_of_pushUp (P := τ.conePair) hP τ.conePair_nonempty
  obtain ⟨h1, h2, -, h3, h4⟩ := Causal.Causality.openings_collapse (C := τ.coneCausality) (U := U) (x := x) (y := y) hO hI
  have h := (hlt U x y).symm
  exact ⟨h, h2.trans h, h1.trans h, h3.trans h, h4.trans h⟩

/-- With push-up, the four collapses hold. -/
theorem coneCausality_collapses_of_pushUp (hP : τ.coneCausality.PushUp) : τ.coneCausality.CoreCollapse ∧ τ.coneCausality.SidesCollapse ∧
    τ.coneCausality.ChronologyCollapse ∧ ∀ U, τ.coneCausality.ReachCollapse U := by
  obtain ⟨-, hO, hI, -⟩ := Causal.ConePair.classical_of_pushUp (P := τ.conePair) hP τ.conePair_nonempty
  obtain ⟨hA, hB, hD⟩ := Causal.Causality.collapses_of_classical (C := τ.coneCausality) hO hI
  exact ⟨hA, hB, (τ.coneCausality_pushUp_iff.1 hP).2, hD⟩

variable [FiniteDimensional ℝ E]

/-- **For a locally Lipschitz metric, the four collapses hold.** -/
theorem coneCausality_collapses [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsLocallyLipschitz) : τ.coneCausality.CoreCollapse ∧
    τ.coneCausality.SidesCollapse ∧ τ.coneCausality.ChronologyCollapse ∧ ∀ U, τ.coneCausality.ReachCollapse U :=
  τ.coneCausality_collapses_of_pushUp (coneCausality_pushUp hg τ)

/-- **For a locally Lipschitz metric, all the openings of `≤` are the relation of the time-like curves**, on every open set. -/
theorem coneCausality_openings [IsManifold 𝓘(ℝ, E) 2 M] (hg : g.IsLocallyLipschitz) :
    (τ.coneCausality.Margin U x y ↔ τ.coneCausality.lt U x y) ∧ (τ.coneCausality.dual.Margin U y x ↔ τ.coneCausality.lt U x y) ∧
      (τ.coneCausality.Inner U x y ↔ τ.coneCausality.lt U x y) ∧ (x ∈ τ.coneCausality.Kminus U {y} ↔ τ.coneCausality.lt U x y) ∧
      (y ∈ τ.coneCausality.Kplus U {x} ↔ τ.coneCausality.lt U x y) :=
  τ.coneCausality_openings_of_pushUp (coneCausality_pushUp hg τ)

/-- **The same under Osgood's condition.** -/
theorem coneCausality_collapses_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) :
    τ.coneCausality.CoreCollapse ∧ τ.coneCausality.SidesCollapse ∧ τ.coneCausality.ChronologyCollapse ∧
      ∀ U, τ.coneCausality.ReachCollapse U :=
  τ.coneCausality_collapses_of_pushUp (τ.coneCausality_pushUp_of_osgood h)

/-- The openings, under Osgood's condition. -/
theorem coneCausality_openings_of_osgood (h : ∀ x : M, ∃ ω, IsModulus ω ∧ Osgood ω ∧ g.HasTimeModulusAt ω x) :
    (τ.coneCausality.Margin U x y ↔ τ.coneCausality.lt U x y) ∧ (τ.coneCausality.dual.Margin U y x ↔ τ.coneCausality.lt U x y) ∧
      (τ.coneCausality.Inner U x y ↔ τ.coneCausality.lt U x y) ∧ (x ∈ τ.coneCausality.Kminus U {y} ↔ τ.coneCausality.lt U x y) ∧
      (y ∈ τ.coneCausality.Kplus U {x} ↔ τ.coneCausality.lt U x y) :=
  τ.coneCausality_openings_of_pushUp (τ.coneCausality_pushUp_of_osgood h)

end Main

end TimeOrientation

end Lorentz
