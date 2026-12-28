import Causal.Cone.Step.FutureSet
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# A proper smooth function on a manifold

Target `T-cone-smooth-cauchy-time`, a tool. No label of ETT is certified.

* `ClosedConeField.empty`: the closed cone field without vector.
* `locallyFinite_support_of_exhaustion`: functions `F i`, zero on `K i` for a compact exhaustion `K`, are locally finite.
* **`exists_contMDiff_isProperMap`**: a Hausdorff sigma-compact manifold of finite dimension and of class `C^n`, `1 ≤ n ≤ ∞`,
  has a proper function `ρ ≥ 0` of class `C^n`. It is `Σ F_i`, `F_i = 0` on `K_i` and `1` off `K_{i+1}`; the `F_i` are the
  step functions of `Causal.Cone.Step.FutureSet`, for the empty cones.

## SCOPE (disclosed)

* The pinned mathlib has the partitions of unity, and no proper smooth function.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

section Empty

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- The zero section is closed. -/
theorem isClosed_zeroVec : IsClosed (zeroVec E M) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  have hs : p.1 ∈ (chartAt E p.1).source := mem_chart_source E p.1
  refine mem_of_superset ((isOpen_chartCoord_preimage (E := E) p.1 (isOpen_compl_singleton (x := (0 : E)))).mem_nhds
    ⟨hs, fun h ↦ hp ((chartCoord_eq_zero hs).1 h)⟩) ?_
  rintro q ⟨h1, h2⟩ h3
  exact h2 ((chartCoord_eq_zero h1).2 h3)

variable (E M) in
/-- The closed cone field without vector. -/
def ClosedConeField.empty : ClosedConeField E M where
  carrier := ∅
  isCone _ := ⟨fun _ _ _ h ↦ h.elim, fun _ _ h _ ↦ h.elim⟩
  full_or_regular _ := Or.inr isRegularCone_empty
  isClosed := by rw [empty_union]; exact isClosed_zeroVec

end Empty

/-- Functions that vanish on the sets of a compact exhaustion have locally finite supports. -/
theorem locallyFinite_support_of_exhaustion {X : Type*} [TopologicalSpace X] (K : CompactExhaustion X)
    {F : ℕ → X → ℝ} {k : ℕ} (hF : ∀ i, ∀ z ∈ K i, F (i + k) z = 0) : LocallyFinite fun i ↦ Function.support (F i) := by
  intro x
  obtain ⟨m, hm⟩ := K.exists_mem_nhds x
  refine ⟨K m, hm, (finite_lt_nat (m + k)).subset ?_⟩
  rintro i ⟨z, hz1, hz2⟩
  by_contra hi
  have h1 : i - k + k = i := by simp only [mem_setOf_eq, not_lt] at hi; omega
  have h2 : m ≤ i - k := by simp only [mem_setOf_eq, not_lt] at hi; omega
  exact hz1 (h1 ▸ hF (i - k) z (K.subset h2 hz2))

variable [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

variable (E M) in
/-- **A proper function of the class of the manifold.** -/
theorem exists_contMDiff_isProperMap (hn1 : 1 ≤ n) (hn : n ≤ ∞) :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n ρ ∧ (∀ x, 0 ≤ ρ x) ∧ IsProperMap ρ := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  let K : CompactExhaustion M := default
  have hF : ∀ i, ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, 0 ≤ F z) ∧ (∀ z ∉ K (i + 1), F z = 1) ∧
      ∀ z ∈ K i, F z = 0 := fun i ↦ by
    have hA : IsFutureSet (OpenConeField.empty E M) (K (i + 1))ᶜ := fun a _ y hy ↦ by
      obtain ⟨_, ⟨γ, a, b, hγ, -, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hy
      exact (hγ.vel_mem a ⟨le_rfl, hγ.lt.le⟩).elim
    obtain ⟨F, h1, h2, h3, h4, -⟩ := hA.exists_step (n := n) (C := ClosedConeField.empty E M) hn1 hn
      (fun _ _ _ h ↦ h.elim) (K.isCompact i).isClosed.isOpen_compl (fun z hz hzK ↦ by
        rw [frontier_compl] at hz
        exact hz.2 (K.subset_interior_succ i hzK))
    exact ⟨F, h1, fun z ↦ (h2 z).1, fun z hz ↦ h3 z (subset_closure hz), fun z hz ↦
      h4 z (fun h ↦ h (K.subset_succ i hz)) fun h ↦ h hz⟩
  choose F h1 h2 h3 h4 using hF
  have hlf : LocallyFinite fun i ↦ Function.support (F i) :=
    locallyFinite_support_of_exhaustion K (k := 0) fun i z hz ↦ h4 i z hz
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n fun z ↦ ∑ᶠ i, F i z := contMDiff_finsum h1 hlf
  have hbig : ∀ m x, x ∉ K (m + 1) → (m : ℝ) + 1 ≤ ∑ᶠ i, F i x := fun m x hx ↦ by
    have hfin : (Function.support fun i ↦ F i x).Finite := hlf.point_finite x
    have h5 : ∑ i ∈ Finset.range (m + 1), F i x = m + 1 := by
      rw [Finset.sum_congr rfl fun i hi ↦ h3 i x fun h ↦ hx (K.subset (by have := Finset.mem_range.1 hi; omega) h)]
      simp
    rw [← h5, finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ Finset.range (m + 1)) _ (by
      intro i hi; simp only [Finset.coe_union, mem_union, Finite.coe_toFinset]; exact Or.inl hi)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun i _ _ ↦ h2 i x
  refine ⟨_, hsm, fun x ↦ finsum_nonneg fun i ↦ h2 i x, isProperMap_iff_isCompact_preimage.2 ⟨hsm.continuous, fun S hS ↦ ?_⟩⟩
  obtain ⟨R, hR⟩ := hS.bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt R
  refine (K.isCompact (m + 1)).of_isClosed_subset (hS.isClosed.preimage hsm.continuous) fun x hx ↦ ?_
  by_contra h
  have := hbig m x h
  have := hR hx
  linarith

end Causal
