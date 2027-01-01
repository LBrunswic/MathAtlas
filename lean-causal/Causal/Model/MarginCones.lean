import Causal.Model.ConeFieldLadder
import Causal.Model.MarginConstantCone

/-!
# Cone fields and metrics: when `≪ = ≺`, and when causally open fails

Examples and general statements for the cone fields of `lectures/ett`, chapter 3, for the theory with one relation (`Causal.Margin`).
No paper label is certified. `P : ConePair E M` is a closed cone field with an open cone field inside it.

## What is proved

* `ConePair.tarentin_and_interiorNeighbours`: if the open cones are nowhere empty, `P` is tarentin and in the classical case. This needs no
  regularity, so it holds for each continuous Lorentzian metric.
* **`ConePair.pushUp_iff_causallyOpen_and_margin`, `ConePair.causallyPlain_iff_causallyOpen_and_margin`**: for such a pair, push-up, and
  plainness (T1), are each equivalent to « causally open, and `≪ = ≺` ».
* `ConePair.classical_of_pushUp`: with push-up, `P` is tarentin, causally open, in the classical case, and `≪ = ≺`. So is the
  causality of a locally Lipschitz metric, or of a metric with Osgood's condition (`thm:lipschitz`, `thm:osgood`): their push-up is a
  theorem of `lean-lorentz` (`Lorentz.TimeOrientation.coneCausality_pushUp`, `coneCausality_pushUp_of_osgood`).
* `constPair_classical`, `slopePair_self_classical`: constant cones, where the open cone is the interior of the closed one.
* **`bubblePair_margin_facts`**: a continuous field of matching cones with a causal bubble, `2√|u| dx ≤ du`: tarentin, in the classical case,
  and **not causally open**. The metric of `ex:bubble` itself is in `Causal.Model.MarginBubbleMetric`.
* Causally open without push-up, for the cones of a continuous metric: `Causal.Model.MarginBubble`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `Ω` without empty fibre (`sec:table`) | ✓ asked |
| finite dimension | ⚠ weakened: not used |
| `M` Hausdorff with a countable basis | ⚠ weakened: T1 for plainness |

## SCOPE (disclosed)

* That a locally Lipschitz metric has push-up is not proved in this package. Only its consequences are here, with push-up as a hypothesis.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

namespace ConePair

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {P : ConePair E M}

/-- **With an open cone at every point, a cone pair is tarentin and in the classical case**, whatever its regularity. -/
theorem tarentin_and_interiorNeighbours (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.Tarentin ∧ P.causality.InteriorNeighbours :=
  ⟨tarentin hne, Causality.interiorNeighbours_of_chronalNeighbours (chronalNeighbours hne)⟩

/-- **With push-up**: tarentin, causally open, classical case, `≪ = ≺`. -/
theorem classical_of_pushUp (hP : P.causality.PushUp) (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.Tarentin ∧ P.causality.CausallyOpen ∧ P.causality.InteriorNeighbours ∧
      ∀ U x y, P.causality.lt U x y ↔ P.causality.Margin U x y := hP.classical (chronalNeighbours hne)

/-- **Push-up is « causally open, and `≪ = ≺` »**, for a cone pair with an open cone at every point. -/
theorem pushUp_iff_causallyOpen_and_margin (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.PushUp ↔ P.causality.CausallyOpen ∧ ∀ U x y, P.causality.lt U x y ↔ P.causality.Margin U x y :=
  Causality.pushUp_iff_causallyOpen_and_margin (chronalNeighbours hne)

/-- **Plainness is « causally open, and `≪ = ≺` »**, for a cone pair with an open cone at every point of a T1 manifold. -/
theorem causallyPlain_iff_causallyOpen_and_margin [T1Space M] (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) :
    P.causality.CausallyPlain ↔ P.causality.CausallyOpen ∧ ∀ U x y, P.causality.lt U x y ↔ P.causality.Margin U x y :=
  Causality.causallyPlain_iff_causallyOpen_and_margin (chronalNeighbours hne)

end ConePair

/-! ## Constant cones -/

section Const

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {Ω K : Set V} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K}
  {hr : K = univ ∨ IsRegularCone K} {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}

/-- **Constant cones, where the open cone is the interior of the closed one**: push-up, tarentin, causally open, classical case, and
`≪ = ≺` on every open set. -/
theorem constPair_classical (hi : interior (K ∪ {0}) = Ω) (hne : Ω.Nonempty) :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.PushUp ∧ (constPair Ω K hΩ ho hK hr hcl hΩK).causality.Tarentin ∧
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.CausallyOpen ∧ (constPair Ω K hΩ ho hK hr hcl hΩK).causality.InteriorNeighbours ∧
      ∀ U x y, (constPair Ω K hΩ ho hK hr hcl hΩK).causality.lt U x y ↔
        (constPair Ω K hΩ ho hK hr hcl hΩK).causality.Margin U x y := by
  set C := (constPair Ω K hΩ ho hK hr hcl hΩK).causality with hC
  have hO : C.CausallyOpen := constPair_causallyOpen
  have hI : C.InteriorNeighbours := constPair_interiorNeighbours_iff.2 (by rw [hi]; exact hne)
  have e : C = C.chronology hO hI := constPair_causality_eq (fun U hU x y => constPair_le_iff_of_convex hU)
    (fun U hU x y => (constPair_margin_iff_of_convex hU).trans (by rw [hi]))
  have hP : C.PushUp := by rw [e]; exact Causality.chronology_pushUp hO hI
  have hN : C.ChronalNeighbours := by rw [e]; exact Causality.chronology_chronalNeighbours hO hI
  exact ⟨hP, hP.classical hN⟩

/-- **The cones `‖dx‖ ≤ a dt`**, for any norm and any dimension. -/
theorem slopePair_self_classical {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {a : ℝ} (ha : 0 < a) :
    (slopePair F a a ha le_rfl).causality.PushUp ∧ (slopePair F a a ha le_rfl).causality.Tarentin ∧
    (slopePair F a a ha le_rfl).causality.CausallyOpen ∧ (slopePair F a a ha le_rfl).causality.InteriorNeighbours ∧
      ∀ U x y, (slopePair F a a ha le_rfl).causality.lt U x y ↔ (slopePair F a a ha le_rfl).causality.Margin U x y :=
  constPair_classical (interior_slopeClosed ha) ⟨(1, 0), show ‖(0 : F)‖ < a * 1 by simpa using ha⟩

end Const

/-! ## A bubble for which causally open fails -/

/-- **A continuous field of matching cones with a causal bubble**: tarentin, in the classical case, and not causally open, already in the
future. -/
theorem bubblePair_margin_facts : bubblePair.IsMatched ∧ bubblePair.causality.Tarentin ∧ bubblePair.causality.InteriorNeighbours ∧
    ¬ bubblePair.causality.CausallyOpenFuture ∧ ¬ bubblePair.causality.CausallyOpen ∧ ¬ bubblePair.causality.CausallyPlain := by
  have h := ConePair.tarentin_and_interiorNeighbours bubblePair_isMatched.nonempty
  have hn : ¬ bubblePair.causality.CausallyOpen := fun hO => bubblePair_not_causallyOpenFuture hO.future
  exact ⟨bubblePair_isMatched, h.1, h.2, bubblePair_not_causallyOpenFuture, hn,
    fun hp => hn ((ConePair.causallyPlain_iff_causallyOpen_and_margin bubblePair_isMatched.nonempty).1 hp).1⟩

end Causal
