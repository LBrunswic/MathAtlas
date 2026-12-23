import Lorentz.MinkowskiInextendible

/-!
# The time orientation of a spacetime read in an open set of an extension

Programme target T-loc-schw-interior-compact (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.**

`ι : N → M` is an isometric map, `N` has the time orientation `τ`, `M` has none, and the open set `U ⊆ M`, for instance the domain of a chart, has the time orientation `σ`.

* `TimeOrientation.agreeSet ι τ σ`: the points `q` of `N` with `ι(q) ∈ U` where `dι` sends the orienting vector of `τ` to a future-directed one of `σ`. `isOpen_agreeSet`; at each point of
  `ι⁻¹(U)`, `τ` agrees with `σ` or with the opposite orientation, not both (`mem_agreeSet_or`, `disjoint_agreeSet`).
* **`subset_agreeSet`**: on a connected subset of `ι⁻¹(U)` the orientations agree everywhere if they agree at one point. It is applied to curves.
* **`lt_of_lt_agreeSet`**: `≪` of `N` in an open set where they agree gives `≪` of `(U, σ)`.
* `Metric.IsIsometricMap.opensMap`: an isometric map is isometric between open sets with the restricted metrics.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `ι` isometric, of class C¹; the metrics continuous | ✓ carried |
| `ι` injective, an embedding; equal dimensions | not needed |

## SCOPE (disclosed)

* That `τ` and `σ` agree is a hypothesis at one point of a connected set. Nothing is said for two components of `ι⁻¹(U)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {O : Opens N} {U : Opens M}

/-- `ι` as a map of the open set `O` to the open set `U`. -/
def opensMap (ι : N → M) (hOU : ∀ x ∈ O, ι x ∈ U) (x : O) : U := ⟨ι x, hOU x x.2⟩

/-- An isometric map is isometric between open sets, with the restricted metrics. -/
theorem Metric.IsIsometricMap.opensMap (h : gN.IsIsometricMap gM ι) (hOU : ∀ x ∈ O, ι x ∈ U) :
    (gN.restrict O).IsIsometricMap (gM.restrict U) (Lorentz.opensMap ι hOU) := by
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 (Lorentz.opensMap ι hOU) := fun x ↦
    contMDiffAt_opens_val_comp_iff.1 ((h.contMDiff x.1).comp x (contMDiff_subtype_val x))
  have hd : ∀ (x : O) (v : E), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Lorentz.opensMap ι hOU) x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 v := fun x v ↦
    (mfderiv_opens_val_comp (hc.mdifferentiable one_ne_zero x) v).symm.trans (mfderiv_comp_opens_val (h.contMDiff.mdifferentiable one_ne_zero x.1) v)
  refine ⟨hc, fun x v w ↦ ?_⟩
  change gM.form (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Lorentz.opensMap ι hOU) x v : E') (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Lorentz.opensMap ι hOU) x w : E') = _
  rw [hd, hd]
  exact h.val_mfderiv x.1 v w

namespace TimeOrientation

variable (τ : TimeOrientation gN) (σ : TimeOrientation (gM.restrict U))

variable (ι) in
/-- **The points of `ι⁻¹(U)` where the time orientations `τ` of `N` and `σ` of `U` agree**: `dι` sends the orienting vector of `τ` to a future-directed vector of `σ`. -/
def agreeSet : Set N := {q | ∃ hq : ι q ∈ U, (gM.restrict U).val ⟨ι q, hq⟩ (σ.field ⟨ι q, hq⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι q (τ.field q) : E') < 0}

variable {τ σ}

theorem mem_of_mem_agreeSet {q : N} (h : q ∈ agreeSet ι τ σ) : ι q ∈ U := h.1

variable (h : gN.IsIsometricMap gM ι)
include h

/-- The function whose sign compares the orientations. -/
private theorem exists_sign (hO : (O : Set N) = ι ⁻¹' U) : ∃ f : O → ℝ, Continuous f ∧ (∀ x, f x ≠ 0) ∧ (∀ x : O, x.1 ∈ agreeSet ι τ σ ↔ f x < 0) ∧
    ∀ x : O, x.1 ∈ agreeSet ι τ σ.reverse ↔ 0 < f x := by
  have hOU : ∀ x ∈ O, ι x ∈ U := fun x hx ↦ (hO ▸ hx : x ∈ ι ⁻¹' U)
  have hκ := h.opensMap hOU
  have hd : ∀ (x : O) (v : E), (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (opensMap ι hOU) x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 v := fun x v ↦
    (mfderiv_opens_val_comp (hκ.contMDiff.mdifferentiable one_ne_zero x) v).symm.trans (mfderiv_comp_opens_val (h.contMDiff.mdifferentiable one_ne_zero x.1) v)
  let f : O → ℝ := fun x ↦ (gM.restrict U).val (opensMap ι hOU x) (σ.field (opensMap ι hOU x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (opensMap ι hOU) x ((τ.restrict O).field x))
  have hf : ∀ x : O, f x = (gM.restrict U).form ⟨ι x, hOU x x.2⟩ (σ.field ⟨ι x, hOU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') := fun x ↦
    congrArg (fun w : E' ↦ (gM.restrict U).form (opensMap ι hOU x) (σ.field (opensMap ι hOU x)) w) (hd x (τ.field x.1))
  refine ⟨f, σ.continuous_val_field.comp ((hκ.contMDiff.continuous_tangentMap le_rfl).comp (τ.restrict O).continuous_field), fun x ↦
    σ.val_field_ne_zero (hκ.isCausalVector_iff.2 ((τ.restrict O).isFutureTimelike_field x).isFutureCausal.1), fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hf]; exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨hOU x x.2, h1⟩⟩
  · rw [hf]
    have key : (gM.restrict U).form ⟨ι x, hOU x x.2⟩ (σ.reverse.field ⟨ι x, hOU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') =
        -(gM.restrict U).form ⟨ι x, hOU x x.2⟩ (σ.field ⟨ι x, hOU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') := by
      have h3 : ∀ (B : E' →L[ℝ] E' →L[ℝ] ℝ) (a w : E'), B (-a) w = -B a w := fun B a w ↦ by simp
      exact h3 _ _ _
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ⟨hOU x x.2, ?_⟩⟩
    · have h2 : (gM.restrict U).form ⟨ι x, hOU x x.2⟩ (σ.reverse.field ⟨ι x, hOU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') < 0 := h1.2
      rw [key] at h2; linarith
    · change (gM.restrict U).form ⟨ι x, hOU x x.2⟩ (σ.reverse.field ⟨ι x, hOU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') < 0
      rw [key]; linarith

private def preO (h : gN.IsIsometricMap gM ι) (U : Opens M) : Opens N := ⟨ι ⁻¹' U, U.isOpen.preimage h.contMDiff.continuous⟩

/-- The set where the orientations agree is open. -/
theorem isOpen_agreeSet : IsOpen (agreeSet ι τ σ) := by
  obtain ⟨f, hf, -, h1, -⟩ := exists_sign (τ := τ) (σ := σ) h (O := preO h U) rfl
  have h2 : agreeSet ι τ σ = Subtype.val '' {x : preO h U | f x < 0} := by
    ext q
    exact ⟨fun hq ↦ ⟨⟨q, hq.1⟩, (h1 ⟨q, hq.1⟩).1 hq, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact (h1 x).2 hx⟩
  rw [h2]
  exact (preO h U).isOpen.isOpenMap_subtype_val _ (isOpen_lt hf continuous_const)

/-- At each point of `ι⁻¹(U)` the orientation `τ` agrees with `σ` or with the opposite one. -/
theorem mem_agreeSet_or {q : N} (hq : ι q ∈ U) : q ∈ agreeSet ι τ σ ∨ q ∈ agreeSet ι τ σ.reverse := by
  obtain ⟨f, -, h0, h1, h2⟩ := exists_sign (τ := τ) (σ := σ) h (O := preO h U) rfl
  exact (h0 ⟨q, hq⟩).lt_or_gt.imp (h1 ⟨q, hq⟩).2 (h2 ⟨q, hq⟩).2

theorem disjoint_agreeSet : Disjoint (agreeSet ι τ σ) (agreeSet ι τ σ.reverse) := by
  obtain ⟨f, -, -, h1, h2⟩ := exists_sign (τ := τ) (σ := σ) h (O := preO h U) rfl
  exact Set.disjoint_left.2 fun q hq hq' ↦ lt_asymm ((h1 ⟨q, hq.1⟩).1 hq) ((h2 ⟨q, hq.1⟩).1 hq')

/-- **On a connected subset of `ι⁻¹(U)` the orientations agree everywhere if they agree at one point.** -/
theorem subset_agreeSet {S : Set N} (hS : IsPreconnected S) (hSU : MapsTo ι S U) {q : N} (hq : q ∈ S) (hqA : q ∈ agreeSet ι τ σ) : S ⊆ agreeSet ι τ σ :=
  hS.subset_left_of_subset_union (isOpen_agreeSet h) (isOpen_agreeSet h) (disjoint_agreeSet h) (fun _ hx ↦ mem_agreeSet_or h (hSU hx)) ⟨q, hq, hqA⟩

/-- **`≪` of `N` in the set where the orientations agree gives `≪` of `U`.** -/
theorem lt_of_lt_agreeSet {W : Opens N} (hW : (W : Set N) ⊆ agreeSet ι τ σ) {p q : N} (hpq : τ.causality.lt W p q) (hp : ι p ∈ U) (hq : ι q ∈ U) :
    σ.causality.lt ⊤ ⟨ι p, hp⟩ ⟨ι q, hq⟩ := by
  have hpW := τ.causality.lt_mem_left hpq
  have hqW := τ.causality.lt_mem_right hpq
  have hWU : ∀ x ∈ W, ι x ∈ U := fun x hx ↦ (hW hx).1
  have hκ := h.opensMap hWU
  have ho : (τ.restrict W).PreservesTimeOrientation σ (opensMap ι hWU) := fun x ↦ by
    have hd := (mfderiv_opens_val_comp (hκ.contMDiff.mdifferentiable one_ne_zero x) (τ.field x.1)).symm.trans
      (mfderiv_comp_opens_val (h.contMDiff.mdifferentiable one_ne_zero x.1) (τ.field x.1))
    have h1 : (gM.restrict U).form ⟨ι x, hWU x x.2⟩ (σ.field ⟨ι x, hWU x x.2⟩) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x.1 (τ.field x.1) : E') < 0 := (hW x.2).2
    rw [← hd] at h1
    exact h1
  have h1 := (τ.precausality_lt_iff_restrict W le_rfl ⟨p, hpW⟩ ⟨q, hqW⟩).1 hpq
  exact hκ.lt_map ho (W := ⊤) (fun _ _ ↦ trivial) h1

end TimeOrientation
end Lorentz
