import Lorentz.MetricRegularity
import Causal.ChronalNeighbourBridge
import Causal.ChronalTarentin

/-!
# A continuous Lorentzian metric has chronal neighbours in every open set

Programme target `T-loc-c0-metric-causality`, part 1 (layer 3, model `C0`; DEC-310). Source:
Sbierski, arXiv 1507.00601, Lemma 2.4 and the first step of Lemma 2.17 ("let `q̃ ∈ I⁻(p̃, Ũ)`").
No label is marked.

For the causality `τ.causality` of a time-oriented metric that is only **continuous**:

* `TimeOrientation.causality_chronalNeighbours`: every point `v` of every open `V` has `p, p' ∈ V`
  with `p ≪_V v ≪_V p'`, by a short timelike segment of a chart along the orienting field
  (`TimeOrientation.exists_timelikeStep`) and time reversal;
* hence, by lean-causal's implications, `causality_hasChronalNeighbourEverywhere`,
  `causality_nonemptyChronalCones`, `causality_Zplus`, `causality_Zminus`, `causality_tarentin`.

They are the ladder's `chronal_neighbours`, `has_chronal_neighbour` and `tarentin`, on the
`Causal.Causality` of the metric, so abstract theorems apply without restatement:
`exists_leaving_of_isOpen` is lean-causal's `exists_leaving_of_chronalNeighbours` with every causal
hypothesis discharged. `exists_timelikeArc_leaving_of_isOpen` is the same with one C¹ timelike arc,
the curve of Sbierski's Lemma 2.17. The instance is Minkowski space.

## Hypothesis checklist

| hypothesis of the setting | here |
|---|---|
| the metric is `C⁰` | ✓ carried: nothing more is asked |
| the manifold is smooth | ⚠ weakened: C¹ |
| finite dimension, Hausdorff, second countable | ⚠ weakened: not used |
| connected | ⚠ weakened: preconnected, only in the two theorems on leaving an open set |
| time orientation | ✓ carried: a continuous timelike field |

## SCOPE (disclosed)

* Lemma 2.4's near-Minkowskian chart and its cone estimates are not here: they are in `Lorentz.C0ConeSandwich`.
* `exists_leaving_of_isOpen` gives a **chronal curve**, `Causal.Causality.ChronalCurveOn`:
  continuous and locally increasing for `≪`. `exists_timelikeArc_leaving_of_isOpen` gives a C¹ arc
  with timelike velocity.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Relation Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- Every point of an open `V` has a chronological future in `V`. -/
theorem causality_chronalFutureNeighbours : τ.causality.ChronalFutureNeighbours := by
  intro V v hv
  obtain ⟨p, hp⟩ := τ.exists_timelikeStep hv
  exact ⟨p, hp.causalStep.mem_right, TransGen.single hp⟩

/-- Every point of an open `V` has a chronological past in `V`: the future side for the opposite
time orientation. -/
theorem causality_chronalPastNeighbours : τ.causality.ChronalPastNeighbours := by
  have h := τ.reverse.causality_chronalFutureNeighbours
  rw [reverse_causality] at h
  exact h

/-- **A continuous Lorentzian metric has chronal neighbours in every open set** (ladder
`chronal_neighbours`). -/
theorem causality_chronalNeighbours : τ.causality.ChronalNeighbours :=
  ⟨τ.causality_chronalPastNeighbours, τ.causality_chronalFutureNeighbours⟩

/-- Every point has a chronal neighbour (ladder `has_chronal_neighbour`). -/
theorem causality_hasChronalNeighbourEverywhere : τ.causality.HasChronalNeighbourEverywhere :=
  τ.causality_chronalNeighbours.hasChronalNeighbourEverywhere

/-- `I⁺(x)` and `I⁻(x)` are never empty. -/
theorem causality_nonemptyChronalCones : τ.causality.NonemptyChronalCones :=
  τ.causality_chronalNeighbours.nonemptyChronalCones

/-- `Z⁺(M) = M`: every point is a limit of its chronological future. -/
theorem causality_Zplus : τ.causality.Zplus = univ :=
  eq_univ_of_forall τ.causality_chronalNeighbours.mem_Zplus

/-- `Z⁻(M) = M`: every point is a limit of its chronological past. -/
theorem causality_Zminus : τ.causality.Zminus = univ :=
  eq_univ_of_forall τ.causality_chronalPastNeighbours.mem_Zminus

/-- **The causality of a continuous Lorentzian metric is tarentin** (ladder `tarentin`). -/
theorem causality_tarentin : τ.causality.Tarentin :=
  τ.causality_chronalNeighbours.tarentin

/-- **An abstract theorem applied**: lean-causal's `exists_leaving_of_chronalNeighbours`, the
topological content of Sbierski's Lemma 2.17. On a connected manifold with a continuous
time-oriented metric, some chronal curve (`Causal.Causality.ChronalCurveOn`), future or past,
leaves a proper non-empty open set. -/
theorem exists_leaving_of_isOpen [PreconnectedSpace M] {O : Set M} (hO : IsOpen O)
    (hne : O.Nonempty) (hne' : O ≠ univ) :
    ∃ γ : ℝ → M,
      (τ.causality.ChronalCurveOn ⊤ γ 0 1 ∨ τ.causality.dual.ChronalCurveOn ⊤ γ 0 1) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O) ∧ γ 1 ∉ O ∧ γ 1 ∈ frontier O :=
  Causal.Causality.exists_leaving_of_chronalNeighbours τ.causality_causallyArcConnected
    τ.causality_chronalNeighbours hO hne hne'

/-- A timelike arc from a point of the open `O` to a point outside `O`, cut at its first exit
time. -/
theorem TimelikeStep.exists_isArc_leaving {O : Set M} (hO : IsOpen O) {a b : M} (ha : a ∈ O)
    (hb : b ∉ O) (h : τ.TimelikeStep ⊤ a b) :
    ∃ (γ : ℝ → M) (y : M), IsArc (fun v ↦ τ.IsFutureTimelike v) ⊤ γ a y ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O) ∧ y ∉ O := by
  obtain ⟨γ, h⟩ := h
  have hc : ContinuousOn γ (Icc 0 1) := h.contMDiffOn.continuousOn
  have hcp : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) inter_subset_left
  obtain ⟨s, ⟨hs, hsO⟩, hmin⟩ := hcp.exists_isLeast ⟨1, by simp, by simpa [h.target] using hb⟩
  have hs0 : 0 < s := by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0] at hsO; exact absurd ha (by simpa [h.source] using hsO)
    · exact h0
  have h1 := h.subarc (P := fun v ↦ τ.IsFutureTimelike v) (N := ⊤) (fun hk hv ↦ hv.smul hk)
    le_rfl hs0 hs.2 (fun _ _ ↦ trivial)
  rw [h.source] at h1
  refine ⟨_, _, h1, fun t ht ↦ ?_, hsO⟩
  by_contra hn
  have h2 := hmin ⟨⟨by nlinarith [ht.1], by nlinarith [ht.2, hs.2]⟩, hn⟩
  nlinarith [ht.2]

omit [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A chain from a point of `O` to a point outside `O` has a step which leaves `O`. -/
theorem _root_.Lorentz.exists_step_leaving {r : M → M → Prop} {O : Set M} {a b : M}
    (h : TransGen r a b) (ha : a ∈ O) (hb : b ∉ O) : ∃ x ∈ O, ∃ y ∉ O, r x y := by
  induction h with
  | single h => exact ⟨_, ha, _, hb, h⟩
  | @tail c d _ h ih =>
    by_cases hc : c ∈ O
    · exact ⟨_, hc, _, hb, h⟩
    · exact ih hc

/-- **A C¹ timelike arc leaves every proper non-empty open set** of a connected manifold with a
continuous time-oriented metric: the arc `γ` is future-directed for `τ` or for the opposite
orientation, lies in `O` on `[0, 1)`, and ends at a point `y` of the boundary, outside `O`. -/
theorem exists_timelikeArc_leaving_of_isOpen [PreconnectedSpace M] {O : Set M} (hO : IsOpen O)
    (hne : O.Nonempty) (hne' : O ≠ univ) :
    ∃ σ : TimeOrientation g, (σ = τ ∨ σ = τ.reverse) ∧ ∃ (γ : ℝ → M) (x y : M),
      IsArc (fun v ↦ σ.IsFutureTimelike v) ⊤ γ x y ∧
      (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O) ∧ y ∉ O ∧ y ∈ frontier O := by
  -- the end point is a limit of points of `O`
  have key : ∀ (σ : TimeOrientation g) (x : M), x ∈ O → ∀ z ∉ O, σ.TimelikeStep ⊤ x z →
      ∃ (γ : ℝ → M) (x y : M), IsArc (fun v ↦ σ.IsFutureTimelike v) ⊤ γ x y ∧
        (∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ O) ∧ y ∉ O ∧ y ∈ frontier O := by
    intro σ x hx z hz h
    obtain ⟨γ, y, h1, h2, h3⟩ := TimelikeStep.exists_isArc_leaving σ hO hx hz h
    refine ⟨γ, x, y, h1, h2, h3, ?_⟩
    rw [hO.frontier_eq]
    refine ⟨?_, h3⟩
    have h4 : ContinuousWithinAt γ (Ico 0 1) 1 :=
      (h1.contMDiffOn.continuousOn 1 (by simp)).mono Ico_subset_Icc_self
    have h5 := h4.mem_closure (by rw [closure_Ico zero_ne_one]; simp) h2
    rwa [h1.target] at h5
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨hne, hne'⟩
  have hpO : p ∉ O := (hO.frontier_eq ▸ hp).2
  obtain ⟨q, -, hq⟩ := τ.causality_chronalPastNeighbours ⊤ p trivial
  have hq : τ.causality.lt ⊤ q p := hq
  by_cases hqO : q ∈ O
  · obtain ⟨x, hx, y, hy, h⟩ := exists_step_leaving hq hqO hpO
    exact ⟨τ, Or.inl rfl, key τ x hx y hy h⟩
  · obtain ⟨r, hr, hrO⟩ := mem_closure_iff.1 (frontier_subset_closure hp) _
      (τ.causality.isOpen_lt_right ⊤ q) hq
    have hr : τ.causality.lt ⊤ q r := hr
    obtain ⟨x, hx, y, hy, h⟩ := exists_step_leaving (O := Oᶜ) hr hqO (by simpa using hrO)
    exact ⟨τ.reverse, Or.inr rfl, key τ.reverse y (by simpa using hy) x hx (h.reverse τ)⟩

end TimeOrientation

/-- **The instance**: Minkowski space `ℝ × F` has the three ladder properties, and `Z^± = M`. -/
theorem minkowskiTime_chronalNeighbours (F : Type u) [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] :
    (minkowskiTime F).causality.ChronalNeighbours ∧
      (minkowskiTime F).causality.HasChronalNeighbourEverywhere ∧
      (minkowskiTime F).causality.Tarentin ∧
      (minkowskiTime F).causality.Zplus = univ ∧ (minkowskiTime F).causality.Zminus = univ :=
  ⟨(minkowskiTime F).causality_chronalNeighbours,
    (minkowskiTime F).causality_hasChronalNeighbourEverywhere,
    (minkowskiTime F).causality_tarentin, (minkowskiTime F).causality_Zplus,
    (minkowskiTime F).causality_Zminus⟩

end Lorentz
