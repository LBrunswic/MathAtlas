import Causal.GluedPgcd

/-!
# A Cauchy embedding matches the two orders

Programme target `T-loc-singular-cbg-rows` (layer 1: no model). No label of ETT is certified; cited: `def:cauchy_embedding_cauchy_extension` — `ETT.tex:1858`, `lem:corresponding_K` — `ETT.tex:2100`.

> A \emph{Cauchy embedding} of $M$ into $N$ is an injective $\mass{\geq0}$-morphism $\phi:M\rightarrow N$ carrying some Cauchy surface of $M$ onto a Cauchy surface of $N$. (`ETT.tex:1860–1861`)

* **`IsCauchyEmbedding.rel_iff`**: the image of a Cauchy embedding, in the sense of the causalities (DEC-17), is causally convex, and the embedding reflects `≤` and `≪` as well as preserving them.

## Hypothesis checklist

| here | why |
|---|---|
| the target Hausdorff and second countable | as the spacetimes of ETT (`ETT.tex:255`); causal curves then extend |
| the target causally arc-connected | a relation is carried by a causal curve |

## SCOPE (disclosed)

* The causalities glue (they are `Causality`, DEC-167); for precausalities nothing is claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace

universe u

/-- A Cauchy embedding of topological spacetimes (DEC-17) matches the two orders, and its image is causally convex. -/
theorem IsCauchyEmbedding.rel_iff {N M : Type u} [TopologicalSpace N] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {D : Causality N} {C : Causality M}
    {j : N → M} (hj : IsCauchyEmbedding D C j) (hC : C.CausallyArcConnected) :
    C.CausallyConvexIn (range j) ⊤ ∧ ∀ a b, (D.le ⊤ a b ↔ C.le ⊤ (j a) (j b)) ∧ (D.lt ⊤ a b ↔ C.lt ⊤ (j a) (j b)) := by
  obtain ⟨S, hS, hS'⟩ := hj.exists_cauchy
  have hr : (hj.rangeOpens : Set M) = range j := hj.coe_rangeOpens
  have hcv : C.CausallyConvexIn (hj.rangeOpens : Set M) ⊤ := Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hj.2.1 hC le_top
    (by rw [hr]; exact image_subset_range _ _) ((hj.isEMorphism.isCauchySurface_iff hj.injective S).1 hS) hS'
  have himg : (hj.rangeOpens : Set M) = j '' ((⊤ : Opens N) : Set N) := by rw [hr, Opens.coe_top, image_univ]
  have hmem : ∀ a, j a ∈ hj.rangeOpens := fun a ↦ by
    change j a ∈ (hj.rangeOpens : Set M); rw [hr]; exact mem_range_self a
  refine ⟨hr ▸ hcv, fun a b ↦ ⟨⟨fun h ↦ hj.isEMorphism.map_le ⊤ ⊤ le_top (fun _ _ ↦ trivial) h, fun h ↦ ?_⟩,
    ⟨fun h ↦ hj.isEMorphism.map_lt ⊤ ⊤ le_top (fun _ _ ↦ trivial) h, fun h ↦ ?_⟩⟩⟩
  · exact (IsEMorphismOn.rel_of_glues hj.isEMorphism hj.injective.injOn le_top himg (C.glues _) trivial trivial).1
      (Causality.le_of_causallyConvexIn hC hcv subset_rfl (hmem a) (hmem b) h)
  · exact (IsEMorphismOn.rel_of_glues hj.isEMorphism hj.injective.injOn le_top himg (C.glues _) trivial trivial).2
      (Causality.lt_of_causallyConvexIn hC hcv (hmem a) (hmem b) h)

end Causal
