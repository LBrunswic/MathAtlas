import CausalScaffold.GerochCauchy
import Causal.CompactSlabs

/-!
# Compact slabs fail without global hyperbolicity

Chronological Minkowski space (`chronoMinkowski`, `n ≥ 1`) has every hypothesis of
`Causal.Causality.compactSlabs_of_isCauchySurface` except global hyperbolicity, which fails: it is
Hausdorff and second countable, causally arc-connected with the Cauchy surface `{t = 0}` and not
globally hyperbolic (`chronoMinkowski_counterexample`), has push-up (`chronoMinkowski_robust`) and
chronal neighbours (`chronoMinkowski_chronalNeighbours`, here). The slabs under `{t = 0}` are not all
compact (`chronoMinkowski_not_compactSlabs`): the one below `(1, 0)` is not closed.
In the scaffold because `chronoMinkowski` is. From the audit of T-abs-compact-slabs. No label is marked.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Causality Set Topology TopologicalSpace Filter

/-- Chronological Minkowski space has chronal neighbours. -/
theorem chronoMinkowski_chronalNeighbours (n : ℕ) : (chronoMinkowski n).ChronalNeighbours :=
  (AbsolutelyMinimal.chronalNeighbours_iff_Z (chronoMinkowski_robust n).2.2.2.1).2
    ⟨eq_univ_of_forall (chronoMinkowski_singularFlatAxioms n).mem_Zplus,
     eq_univ_of_forall fun p => ((chronoMinkowski_singularFlatAxioms n).mem_Zminus_iff p).2 (notMem_empty p)⟩

/-- **The slabs under the Cauchy surface `{t = 0}` of chronological Minkowski space are not all
compact** (`n ≥ 1`): `J⁻(1, 0) ∩ J⁺({t = 0})` is not closed. -/
theorem chronoMinkowski_not_compactSlabs {n : ℕ} (hn : 0 < n) :
    ¬ (chronoMinkowski n).CompactSlabs ⊤ {p | p.1 = 0} := by
  intro h
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 := exists_norm_eq _ zero_le_one
  have hK := (h ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))).1.isClosed
  let c : ℝ → Minkowski n := fun s => (0, s • e)
  have hc : Continuous c := by fun_prop
  have hin : ∀ s ∈ Ioo (0:ℝ) 1, c s ∈ (chronoMinkowski n).Jminus ⊤ {((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))} ∩ (chronoMinkowski n).Jplus ⊤ {p | p.1 = 0} := by
    intro s hs
    refine ⟨Precausality.mem_Jminus_singleton.2 (Or.inr (staticCausality.lt_top_iff.2 ?_)), ⟨c s, rfl, (chronoMinkowski n).le_refl trivial⟩⟩
    simp [c, dist_eq_norm, norm_smul, he, abs_of_pos hs.1, hs.2]
  have h1 : c 1 ∈ closure (c '' Ioo 0 1) := by
    refine image_closure_subset_closure_image hc ⟨1, ?_, rfl⟩
    rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩
  have h2 := (hK.closure_subset_iff.2 (by rintro _ ⟨s, hs, rfl⟩; exact hin s hs)) h1
  rcases Precausality.mem_Jminus_singleton.1 h2.1 with ⟨h3, -⟩ | h3
  · have := congrArg Prod.fst h3; simp [c] at this
  · have := staticCausality.lt_top_iff.1 h3
    simp [c, dist_eq_norm, he] at this

end Causal
