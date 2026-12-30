import Causal.Transport
import Causal.Flat.IsomCausal
import Causal.Model.EAlphaPlain

/-!
# Transport of a causality: Minkowski space

Target `T-abs-transport-of-causality`. No label is marked. The instance of (1), (2) and (3) where the model is Minkowski
space `𝐌ⁿ = ℝ^{1,n}` with its causality `minkowski n` and `G = Isom(𝐌ⁿ)`. The general theorems,
which name no model, are in `Causal.Transport`.

## What is proved (no `sorry` in this file)

* `flat_exists_causality_plain_pushUp`: a `T1` space `M` with an `(Isom(𝐌ⁿ), 𝐌ⁿ)`-structure has one
  and only one causality for which every chart of the maximal atlas is an isomorphism; it is
  causally plain and has push-up. `flatCausality_causallyPlain`: this for the library's
  `flatCausality`.
* `minkowski_quotient_exists_causality_plain_pushUp`: the quotient of `𝐌ⁿ` by a group of isometries
  acting freely and discontinuously has one and only one causality for which the projection is a
  local isomorphism; it is causally plain and has push-up. Neither the quotient nor the action is
  asked to be Hausdorff or proper.

## SCOPE (disclosed)

* `M` is `T1`, not Hausdorff, not connected, not second countable. In the quotient `T1` is proved.
* Push-up of `flatCausality` is in the library already (`Causal.Flat.flatCausality_pushUp`, by
  curves).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Flat

open Set TopologicalSpace Topology

universe u

variable {n : ℕ}

section Manifold

variable {M : Type u} [TopologicalSpace M] [T1Space M] [ChartedSpace (Minkowski n) M]
  [HasGroupoid M (gxGroupoid (isom n) (Minkowski n))]

omit [HasGroupoid M (gxGroupoid (isom n) (Minkowski n))] in
/-- A causality for which the charts at the points are isomorphisms onto open sets of `𝐌ⁿ` is
causally plain. -/
theorem causallyPlain_of_chartAt {C : Causality M}
    (hC : ∀ e ∈ atlas (Minkowski n) M, ChartIso C (minkowski n) e) : C.CausallyPlain :=
  Causality.causallyPlain_of_forall_chartIso fun x => ⟨Minkowski n, inferInstance, minkowski n,
    chartAt (Minkowski n) x, minkowski_causallyPlain n, mem_chart_source _ x,
    hC _ (chart_mem_atlas _ x)⟩

/-- **Flat manifolds.** A `T1` `(Isom(𝐌ⁿ), 𝐌ⁿ)`-manifold has one and only one causality for which
every chart of the maximal atlas is an isomorphism; it is causally plain and has push-up. -/
theorem flat_exists_causality_plain_pushUp :
    ∃ C : Causality M, C.CausallyPlain ∧ C.PushUp ∧ ∀ C' : Causality M,
      (∀ e ∈ (gxGroupoid (isom n) (Minkowski n)).maximalAtlas M, ChartIso C' (minkowski n) e) ↔
        C' = C := by
  obtain ⟨C, hC, huniq⟩ := existsUnique_causality_GX_of_strongMorphism (M := M) (minkowski n)
    (isom_strongMorphism (d := n))
  have hP := causallyPlain_of_chartAt fun e he =>
    hC e ((gxGroupoid (isom n) (Minkowski n)).subset_maximalAtlas he)
  exact ⟨C, hP, Causality.pushUp_of_causallyPlain_of_absolutelyMinimal C.absolutelyMinimal hP, fun
    C' => ⟨huniq C', by rintro rfl; exact hC⟩⟩

/-- The causality of a flat `T1` manifold is causally plain. -/
theorem flatCausality_causallyPlain : (flatCausality n M).CausallyPlain :=
  causallyPlain_of_chartAt fun _ he =>
    flatCausality_chartIso ((gxGroupoid (isom n) (Minkowski n)).subset_maximalAtlas he)

end Manifold

/-- **Quotients of Minkowski space.** Let `Γ` be a group of isometries of `𝐌ⁿ`, each point having an
open neighbourhood `O` with `γO ∩ O = ∅` for `γ ≠ 1`. The quotient has one and only one causality
for which the projection is a local isomorphism; it is causally plain and has push-up. -/
theorem minkowski_quotient_exists_causality_plain_pushUp (Γ : Subgroup (isom n))
    (hdisc : ∀ x : Minkowski n, ∃ O : Opens (Minkowski n), x ∈ O ∧
      ∀ γ : Γ, γ ≠ 1 → Disjoint ((γ • ·) '' (O : Set (Minkowski n))) O) :
    ∃ D : Causality (MulAction.orbitRel.Quotient Γ (Minkowski n)), D.CausallyPlain ∧ D.PushUp ∧
      ∀ D' : Causality (MulAction.orbitRel.Quotient Γ (Minkowski n)),
        LocalIsomorphism (minkowski n) D' (Quotient.mk (MulAction.orbitRel Γ (Minkowski n))) ↔
          D' = D := by
  have : ContinuousConstSMul Γ (Minkowski n) := ⟨fun γ => continuous_const_smul (γ : isom n)⟩
  obtain ⟨D, hD, huniq⟩ := existsUnique_causality_quotient_of_strongMorphism (minkowski n)
    (fun γ : Γ => isom_strongMorphism (γ : isom n)) hdisc
  exact ⟨D, hD.causallyPlain Quotient.mk_surjective (minkowski_causallyPlain n),
    hD.pushUp Quotient.mk_surjective (minkowski_causallyPlain n), fun D' =>
      ⟨huniq D', by rintro rfl; exact hD⟩⟩

end Causal.Flat
