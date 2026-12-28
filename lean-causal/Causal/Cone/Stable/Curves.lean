import Causal.Cone.Count.Limit
import Causal.Cone.Enlarge.Patch

/-!
# Curves with ends in a compact set, and closed relations

Target `T-cone-hyperbolic-stable`, tools. No label of ETT is certified.

* `exists_concat_three`: `x ≤ w ≤ y` in `U` is realised by one curve of `U` over `[0, 2]` through `w`.
* `IsLipCurve.coneLe_of_loop`: two points of a closed curve are related both ways inside its image.
* `IsLipCurve.exists_last_first`: around a parameter where a curve is off a closed set `A`, the longest interval off `A`; the curve avoids the
  interior of `A` on it, ends included.
* `isClosed_comp`: the composition of two closed relations through a compact set is closed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

/-- Composition of closed relations through a compact set. -/
theorem isClosed_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {A : Set (X × Y)} {B : Set (Y × Z)}
    (hA : IsClosed A) (hB : IsClosed B) {L : Set Y} (hL : IsCompact L) :
    IsClosed {z : X × Z | ∃ y ∈ L, (z.1, y) ∈ A ∧ (y, z.2) ∈ B} := by
  haveI := isCompact_iff_compactSpace.1 hL
  have h1 : IsClosed {q : (X × Z) × L | (q.1.1, (q.2 : Y)) ∈ A ∧ ((q.2 : Y), q.1.2) ∈ B} :=
    (hA.preimage (by fun_prop)).inter (hB.preimage (by fun_prop))
  have h2 := isClosedMap_fst_of_compactSpace (X := X × Z) (Y := L) _ h1
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨(z, ⟨y, hy⟩), h, rfl⟩
  · rintro ⟨⟨w, y⟩, h, rfl⟩
    exact ⟨y, y.2, h⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M}

theorem exists_concat_three [IsManifold 𝓘(ℝ, E) 1 M] {G : ClosedConeField E M} {x w y : M} (h : ConeLe G.withZero U x w)
    (h' : ConeLe G.withZero U w y) : ∃ γ : ℝ → M, IsLipCurve G.withZero U γ 0 2 ∧ γ 0 = x ∧ γ 1 = w ∧ γ 2 = y := by
  obtain ⟨γ, hγ, h0, h1⟩ := h.exists_unit
  obtain ⟨γ', hγ', h0', h1'⟩ := h'.exists_unit
  have h2 : IsLipCurve G.withZero U (γ' ∘ fun t ↦ 1 * t + (-1)) 1 2 := by
    refine hγ'.comp_affine one_ne_zero one_le_two (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) fun p hp ↦ ?_
    rwa [one_smul]
  exact ⟨_, hγ.concat h2 (by simp [h1, h0']), by simp [h0], by simp [h1], by norm_num [h1']⟩

/-- Two points of a closed curve are related inside its image. -/
theorem IsLipCurve.coneLe_of_loop {γ : ℝ → M} {a b : ℝ} (h : IsLipCurve S U γ a b) (hab : γ a = γ b) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) : ConeLe S (γ '' Icc a b) (γ s) (γ t) := by
  have h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ConeLe S (γ '' Icc a b) (γ s) (γ t) := fun s hs t ht hst ↦
    ⟨γ, s, t, h.subarc hs.1 hst ht.2 fun r hr ↦ mem_image_of_mem _ ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩, rfl, rfl⟩
  rcases le_total s t with hst | hst
  · exact h1 s hs t ht hst
  · have h2 := h1 s hs b ⟨h.le, le_rfl⟩ hs.2
    have h3 := h1 a ⟨le_rfl, h.le⟩ t ht ht.1
    rw [hab] at h3
    exact h2.trans h3

/-- **The longest interval off a closed set.** A curve with ends in the closed `A`, off `A` at `t₀`: around `t₀` there is an interval with ends in `A`
on which the curve avoids the interior of `A`. -/
theorem IsLipCurve.exists_last_first {γ : ℝ → M} {a b : ℝ} (h : IsLipCurve S U γ a b) {A : Set M} (hA : IsClosed A) (ha : γ a ∈ A)
    (hb : γ b ∈ A) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hoff : γ t₀ ∉ A) :
    ∃ s t, a ≤ s ∧ s < t₀ ∧ t₀ < t ∧ t ≤ b ∧ γ s ∈ A ∧ γ t ∈ A ∧ ∀ r ∈ Icc s t, γ r ∉ interior A := by
  have hT : IsClosed (Icc a b ∩ γ ⁻¹' A) := h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hA
  have hTc : IsCompact (Icc a b ∩ γ ⁻¹' A) := isCompact_Icc.of_isClosed_subset hT inter_subset_left
  obtain ⟨s, ⟨⟨hs, hsA⟩, hst⟩, hsmax⟩ := (hTc.inter_right (isClosed_Iic (a := t₀))).exists_isGreatest ⟨a, ⟨⟨le_rfl, h.le⟩, ha⟩, ht₀.1⟩
  obtain ⟨t, ⟨⟨ht, htA⟩, htt⟩, htmin⟩ := (hTc.inter_right (isClosed_Ici (a := t₀))).exists_isLeast ⟨b, ⟨⟨h.le, le_rfl⟩, hb⟩, ht₀.2⟩
  have hs0 : s < t₀ := lt_of_le_of_ne hst fun h ↦ hoff (h ▸ hsA)
  have ht0 : t₀ < t := lt_of_le_of_ne htt fun h ↦ hoff (h.symm ▸ htA)
  -- strictly between, the curve is off `A`
  have hin : ∀ r ∈ Ioo s t, γ r ∉ A := fun r hr hrA ↦ by
    have hrI : r ∈ Icc a b := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
    rcases le_total r t₀ with h' | h'
    · exact absurd (hsmax ⟨⟨hrI, hrA⟩, h'⟩) (not_le.2 hr.1)
    · exact absurd (htmin ⟨⟨hrI, hrA⟩, h'⟩) (not_le.2 hr.2)
  refine ⟨s, t, hs.1, hs0, ht0, ht.2, hsA, htA, fun r hr hrA ↦ ?_⟩
  -- the parameters where the curve is in the interior of `A` are open in `[s, t]`
  have hc : ContinuousWithinAt γ (Ioo s t) r :=
    (h.continuousOn r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩).mono fun q hq ↦ ⟨hs.1.trans hq.1.le, hq.2.le.trans ht.2⟩
  haveI : (𝓝[Ioo s t] r).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (hs0.trans ht0).ne]; exact hr
  obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem (inter_mem (show γ ⁻¹' interior A ∈ 𝓝[Ioo s t] r from hc (isOpen_interior.mem_nhds hrA)) self_mem_nhdsWithin)
  exact hin q hq2 (interior_subset hq1)

end Causal
