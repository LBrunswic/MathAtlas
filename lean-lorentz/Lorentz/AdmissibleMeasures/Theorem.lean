import Lorentz.AdmissibleMeasures.Causal
import Lorentz.AdmissibleMeasures.Null
import Lorentz.LipschitzPushUp
import Causal.StrongCausality

/-!
# A strongly causal Lorentzian manifold has a measure admissible in the past and in the future

Programme target T-loc-smooth-admissible-measures (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/orig/ETT.tex`, `prop:mesure_dieckmann_Lorentz`, `:1054–1061`, and
`defi:mesure_dieckmann`, `:1032–1041`. **No label is marked.**

> Let $M$ be a strongly causal Lorentzian manifold. Then $M$ admits a measure which is admissible both in the past and in the future. (`:1054–1055`)

* **`TimeOrientation.mesure_dieckmann_Lorentz`**: the statement.
* `TimeOrientation.mesure_dieckmann_Lorentz_of_isLocallyLipschitz`: for a locally Lipschitz metric. `TimeOrientation.exists_admissible_of_distinguishing`: with distinct pasts and distinct futures for strong causality.
* `TimeOrientation.admissible_of_frontier_null`: every finite regular measure, positive on the open sets and null on the frontiers of the open past and future sets, is admissible on both sides.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `M` a Lorentzian manifold: smooth, Hausdorff, second countable, with a smooth metric | ✓ carried; ⚠ weakened to class C² with a locally Lipschitz metric in the general forms |
| a time orientation (`:276`, implicit) | ✓ carried |
| strongly causal (`:662`) | ✓ `Causal.Causality.StronglyCausal` |
| admissible in the past, in the future (`:1032–1041`) | ✓ `Causal.Causality.AdmissiblePast`, `AdmissibleFuture`; condition 4 for every subset `A`, with the outer measure (`rem:mesure_bord`) |

## SCOPE (disclosed)

* No convex neighbourhood is used, and not `prop:mesure_dieckmann_topo`: the measure is built on `M` at once.
* The printed proof (`:1057–1060`) takes the measure of the classical proof (Sánchez, gr-qc/0411143, § 3.1), a finite measure of the class of the volume element. So does this one; the frontiers of
  `I^±(A)` are null for every subset `A`, by density points and not as Lipschitz graphs.
* For a metric that is only continuous nothing is said: push-up and `K = I` are used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]
  {g : Metric E M}

namespace TimeOrientation

/-- **A measure of the class of Lebesgue is admissible on both sides**, for a locally Lipschitz metric whose causality distinguishes the pasts and the futures: it is enough that `μ` is finite, regular, positive on the
non-empty open sets, and null on the frontiers of the open past sets and of the open future sets. -/
theorem admissible_of_frontier_null [IsManifold 𝓘(ℝ, E) 2 M] [MeasurableSpace M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz)
    (hD : ∀ p q, (∀ x, τ.causality.lt ⊤ x p ↔ τ.causality.lt ⊤ x q) → p = q) (hD' : ∀ p q, (∀ x, τ.causality.lt ⊤ p x ↔ τ.causality.lt ⊤ q x) → p = q)
    {μ : Measure M} (hreg : μ.Regular) (hfin : μ univ < ⊤) (hpos : ∀ O : Set M, IsOpen O → O.Nonempty → 0 < μ O)
    (hnull : ∀ P : Set M, IsOpen P → ((∀ x y, τ.causality.lt ⊤ x y → y ∈ P → x ∈ P) ∨ ∀ x y, τ.causality.lt ⊤ x y → x ∈ P → y ∈ P) → μ (frontier P) = 0) :
    τ.causality.AdmissiblePast μ ∧ τ.causality.AdmissibleFuture μ := by
  have hP := Causal.Causality.pushUp_iff.1 (τ.causality_pushUp hg) ⊤
  constructor
  · refine admissiblePast_of_frontier hreg hfin hpos (fun {x y z} h1 h2 ↦ (hP (x := x) (y := y) (z := z)).1 h1 h2) (fun x O hO ↦ ?_) (fun p ↦ (τ.causality_K_eq_I hg p).2) hD fun A ↦
      hnull _ Causal.Causality.isOpen_Iminus (.inl ?_)
    · obtain ⟨V, hVO, hV, hxV⟩ := mem_nhds_iff.1 hO
      obtain ⟨y, hy, hyx⟩ := τ.causality_chronalPastNeighbours ⟨V, hV⟩ x hxV
      exact ⟨y, hVO hy, τ.causality.lt_mono le_top hyx⟩
    · rintro x y hxy ⟨a, ha, hya⟩; exact ⟨a, ha, τ.causality.lt_trans hxy hya⟩
  · refine Causal.Causality.dual_admissiblePast.1 (admissiblePast_of_frontier (C := τ.causality.dual) hreg hfin hpos (fun {x y z} h1 h2 ↦ (hP (x := z) (y := y) (z := x)).2 h2 h1) (fun x O hO ↦ ?_)
      (fun p ↦ (τ.causality_K_eq_I hg p).1) hD' fun A ↦ hnull _ (Causal.Causality.isOpen_Iplus (C := τ.causality)) (.inr ?_))
    · obtain ⟨V, hVO, hV, hxV⟩ := mem_nhds_iff.1 hO
      obtain ⟨y, hy, hyx⟩ := τ.causality_chronalFutureNeighbours ⟨V, hV⟩ x hxV
      exact ⟨y, hVO hy, τ.causality.lt_mono le_top hyx⟩
    · rintro x y hxy ⟨a, ha, hya⟩; exact ⟨a, ha, τ.causality.lt_trans hya hxy⟩

omit [FiniteDimensional ℝ E] in
/-- **A strongly causal spacetime distinguishes the pasts and the futures of its points**, for a continuous metric: ETT's `prop:FZenon_injectif` (`Causal.StrongCausality`), with `Z^± = M`. -/
theorem eq_of_stronglyCausal (τ : TimeOrientation g) (hs : τ.causality.StronglyCausal) (p q : M) :
    ((∀ x, τ.causality.lt ⊤ x p ↔ τ.causality.lt ⊤ x q) → p = q) ∧ ((∀ x, τ.causality.lt ⊤ p x ↔ τ.causality.lt ⊤ q x) → p = q) := by
  refine ⟨fun h ↦ Causal.Causality.Iminus_injOn_Zminus hs (τ.causality_Zminus ▸ mem_univ p) (τ.causality_Zminus ▸ mem_univ q) (Set.ext fun x ↦ ?_),
    fun h ↦ Causal.Causality.Iplus_injOn_Zplus hs (τ.causality_Zplus ▸ mem_univ p) (τ.causality_Zplus ▸ mem_univ q) (Set.ext fun x ↦ ?_)⟩
  · simpa using h x
  · simpa using h x

/-- **The general form**: a second countable Hausdorff manifold with a time-oriented locally Lipschitz Lorentzian metric whose causality distinguishes the pasts and the futures carries one finite regular measure,
positive on the open sets, admissible in the past and in the future. -/
theorem exists_admissible_of_distinguishing [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz)
    (hD : ∀ p q, (∀ x, τ.causality.lt ⊤ x p ↔ τ.causality.lt ⊤ x q) → p = q) (hD' : ∀ p q, (∀ x, τ.causality.lt ⊤ p x ↔ τ.causality.lt ⊤ q x) → p = q) :
    ∃ μ : Measure M, (∀ O : Set M, IsOpen O → O.Nonempty → 0 < μ O) ∧ τ.causality.AdmissiblePast μ ∧ τ.causality.AdmissibleFuture μ := by
  obtain ⟨μ, h1, h2, h3, h4⟩ := exists_measure_frontier_null τ
  exact ⟨μ, h3, τ.admissible_of_frontier_null hg hD hD' h1 h2 h3 h4⟩

/-- **ETT, `prop:mesure_dieckmann_Lorentz`**, for a locally Lipschitz metric: a strongly causal Lorentzian manifold admits a measure which is admissible both in the past and in the future. -/
theorem mesure_dieckmann_Lorentz_of_isLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz)
    (hs : τ.causality.StronglyCausal) : ∃ μ : Measure M, τ.causality.AdmissiblePast μ ∧ τ.causality.AdmissibleFuture μ := by
  obtain ⟨μ, -, h⟩ := τ.exists_admissible_of_distinguishing hg (fun p q ↦ (τ.eq_of_stronglyCausal hs p q).1) fun p q ↦ (τ.eq_of_stronglyCausal hs p q).2
  exact ⟨μ, h⟩

/-- **ETT, `prop:mesure_dieckmann_Lorentz`** (`ETT.tex:1054–1055`): a strongly causal Lorentzian manifold `(M, g)`, smooth, Hausdorff, second countable, time-oriented, admits a measure which is admissible both in the
past and in the future (`defi:mesure_dieckmann`). -/
theorem mesure_dieckmann_Lorentz [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) (hs : τ.causality.StronglyCausal) :
    ∃ μ : Measure M, τ.causality.AdmissiblePast μ ∧ τ.causality.AdmissibleFuture μ :=
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  τ.mesure_dieckmann_Lorentz_of_isLocallyLipschitz (hg.isLocallyLipschitz_of_one_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hs

end TimeOrientation

end Lorentz
