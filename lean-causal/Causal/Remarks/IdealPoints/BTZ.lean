import Causal.IdealPoints.Traces
import Causal.Remarks.SingularBTZExists
import Causal.Remarks.SingularComponents.Pieces

/-!
# The points of a BTZ-extension are ideal points

Target `T-abs-ideal-points`, question (3). `E` is a BTZ-extension of a globally hyperbolic singular flat
spacetime `M₀` (`BTZExtension`: `E` is globally hyperbolic, and the points missed are BTZ-points); a
point `x` of `E` is read in `M₀` by `E.fut x = I⁺(x) ∩ M₀`. `M₀` is not asked to be connected
(`SingularComponents.IsMassManifold`; an `IsMassSpacetime` is one).

## What is proved (no `sorry` in this file)

* `isIndecomposableFuture_fut`: `E.fut x` is an indecomposable future of `M₀`.
* `fut_ne_Iplus`: for a new point `x` it is not the future of a point of `M₀`; `commonPast_fut_eq_empty`:
  nothing of `M₀` is before it.
* `idealFutureEquiv_btz`: **a BTZ-extension does not change the completion**: `M₀` and `E` have the same
  indecomposable futures.
* **`exists_fut_eq_of_subset`**: an indecomposable future of `M₀` contained in `E.fut x` is `E.fut y`
  with `x ≤ y`. So the new points of a BTZ-extension make a set of ideal points of `M₀` which is
  closed upwards: every ideal point after a new point is a new point (`exists_new_of_subset`).

## SCOPE (disclosed)

* The converse, which ideal points are BTZ-points of an extension, is on paper only, in the notes of
  the campaign: those all of whose successors among the ideal points have a punctured
  neighbourhood isometric to that of a point of the axis of `E₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral

namespace SingularCBG.BTZExtension

universe u v

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀]
  {C₀ : Causality M₀} (E : BTZExtension.{u, v} C₀)

theorem fut_eq_preimage (x : E.carrier) : E.fut x = E.emb ⁻¹' E.causality.Iplus ⊤ {x} :=
  ext fun _ => Precausality.mem_Iplus_singleton.symm

theorem lt_emb_iff (h₀ : SingularComponents.IsMassManifold C₀) (m m' : M₀) :
    E.causality.lt ⊤ (E.emb m) (E.emb m') ↔ C₀.lt ⊤ m m' :=
  (rel_iff_of_btz h₀.covered E.covered h₀.causality_eq E.causality_eq E.isBTZ.3 E.isBTZ.4 E.isBTZ.1
    E.isBTZ.5 m m').2

/-- `fut_emb`, for `M₀` connected or not. -/
theorem fut_emb_of_manifold (h₀ : SingularComponents.IsMassManifold C₀) (m : M₀) :
    E.fut (E.emb m) = {m' | C₀.lt ⊤ m m'} := ext fun m' => E.lt_emb_iff h₀ m m'

theorem Iplus_nonempty (x : E.carrier) : (E.causality.Iplus ⊤ {x}).Nonempty :=
  Causality.Iplus_nonempty_of_mem_Zplus (E.axioms.mem_Zplus x)

/-- **A point of a BTZ-extension is an indecomposable future of the base.** -/
theorem isIndecomposableFuture_fut (h₀ : SingularComponents.IsMassManifold C₀) (x : E.carrier) :
    C₀.IsIndecomposableFuture (E.fut x) := by
  rw [fut_eq_preimage]
  exact Causality.isIndecomposableFuture_preimage E.denseRange (E.lt_emb_iff h₀)
    (Causality.isIndecomposableFuture_Iplus_iff.2 (E.Iplus_nonempty x))

/-- **A new point is an ideal point**: its future is not that of a point of the base. -/
theorem fut_ne_Iplus (h₀ : SingularComponents.IsMassManifold C₀) {x : E.carrier} (hx : x ∉ range E.emb)
    (m : M₀) : E.fut x ≠ C₀.Iplus ⊤ {m} := fun h => hx ⟨m, (E.fut_injective (by
  rw [h, E.fut_emb_of_manifold h₀]; ext m'; simp)).symm⟩

/-- **Nothing of the base is before a new point.** -/
theorem commonPast_fut_eq_empty (h₀ : SingularComponents.IsMassManifold C₀) {x : E.carrier}
    (hx : x ∉ range E.emb) :
    IdealFuture.commonPast ⟨E.fut x, E.isIndecomposableFuture_fut h₀ x⟩ = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro a ⟨a', -, ha'⟩
  refine hx (mem_range_of_le h₀.covered E.covered h₀.causality_eq E.causality_eq E.isBTZ.3 E.isBTZ.4
    E.isBTZ.1 E.isBTZ.5 (a := a') (E.fut_subset_iff.1 ?_))
  rw [E.fut_emb_of_manifold h₀]
  exact fun m hm => Precausality.mem_Iplus_singleton.1 (ha' hm)

/-- **A BTZ-extension does not change the completion.** -/
def idealFutureEquiv_btz (h₀ : SingularComponents.IsMassManifold C₀) :
    IdealFuture E.causality ≃ IdealFuture C₀ :=
  haveI := h₀.t2
  idealFutureEquiv E.denseRange (E.lt_emb_iff h₀)

/-- **What is after a point of `E` is a point of `E`**: an indecomposable future of the base contained
in `E.fut x` is `E.fut y`, `x ≤ y`. -/
theorem exists_fut_eq_of_subset (h₀ : SingularComponents.IsMassManifold C₀) {x : E.carrier} {G : Set M₀}
    (hG : C₀.IsIndecomposableFuture G) (hGx : G ⊆ E.fut x) :
    ∃ y, E.causality.le ⊤ x y ∧ G = E.fut y := by
  haveI := h₀.t2
  have h1 := Causality.isIndecomposableFuture_image (E.lt_emb_iff h₀) hG
  have h2 : E.causality.Iplus ⊤ (E.emb '' G) ⊆ E.causality.Jplus ⊤ {x} := by
    rintro p ⟨_, ⟨m, hm, rfl⟩, hmp⟩
    exact Precausality.mem_Jplus_singleton.2 (E.causality.le_of_lt (E.causality.lt_trans (hGx hm) hmp))
  have h3 : ∀ w, IsClosed (E.causality.Jminus ⊤ {w}) := fun w => by
    have h4 : E.causality.Jminus ⊤ {w} =
        (fun z => (z, w)) ⁻¹' {z : E.carrier × E.carrier | E.causality.le ⊤ z.1 z.2} := by ext z; simp
    rw [h4]
    exact E.isClosed_le.preimage (Continuous.prodMk_left w)
  obtain ⟨y, hxy, hy⟩ := h1.exists_eq_Iplus E.axioms.pushUp E.isBTZ.2.2 h3 h2
  refine ⟨y, hxy, ?_⟩
  rw [fut_eq_preimage, ← hy, hG.isFutureSet.preimage_image (E.lt_emb_iff h₀)]

/-- **The new points are closed upwards among the ideal points.** -/
theorem exists_new_of_subset (h₀ : SingularComponents.IsMassManifold C₀) {x : E.carrier} {G : Set M₀}
    (hG : C₀.IsIndecomposableFuture G) (hGx : G ⊆ E.fut x) (hi : ∀ m, G ≠ C₀.Iplus ⊤ {m}) :
    ∃ y, y ∉ range E.emb ∧ G = E.fut y := by
  obtain ⟨y, -, rfl⟩ := E.exists_fut_eq_of_subset h₀ hG hGx
  refine ⟨y, ?_, rfl⟩
  rintro ⟨m, rfl⟩
  exact hi m (by rw [E.fut_emb_of_manifold h₀]; ext m'; simp)

end SingularCBG.BTZExtension

end Causal
