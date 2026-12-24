import Causal.Cone.Causality
import Causal.Cone.Limit

/-!
# Cone fields through charts that are `C¹` with a `C¹` inverse

Target `T-loc-singular-cone-hull`, its model-free part. No label of ETT is certified. Source of the hull:
Bernard–Suhr, arXiv 1512.08410, Definition 1.3.

`a : M ⇀ N` is a partial homeomorphism, `C¹` with a `C¹` inverse (`IsC1Chart`); `S`, `T` are sets of tangent vectors of `M`, `N` which
correspond by `a` over its source (`Matches a S T`).

* **`hull_iff_of_matches`**: the closed hulls of `S` and `T` correspond by `a`. So the hull is local: it is computed in a chart.
* `coneLe_iff_of_matches`, `coneLt_iff_of_matches`: so do the relations of the curves, on the open subsets of the source.
* `le_imp_of_local`: two families of relations given by curves compare on every open set when they do on small ones.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w x

/-! ### Relations given by curves -/

/-- **Comparison of two families of relations on small open sets.** -/
theorem le_imp_of_local {M : Type u} [TopologicalSpace M] {r r' : Opens M → M → M → Prop} (hr' : IsRelFamily r')
    (harc : ∀ U x y, r U x y → ∃ c : ℝ → M, CurveOn r U c 0 1 ∧ c 0 = x ∧ c 1 = y)
    (hloc : ∀ p : M, ∃ W : Opens M, p ∈ W ∧ ∀ U ≤ W, ∀ x y, r U x y → r' U x y) {U : Opens M} {x y : M}
    (h : r U x y) : r' U x y := by
  obtain ⟨c, hc, rfl, rfl⟩ := harc U x y h
  have hc' : CurveOn r' U c 0 1 := by
    refine ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩
    obtain ⟨W, hW, hWr⟩ := hloc (c t)
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (N ⊓ W) (inf_le_left.trans hN) ⟨htN, hW⟩
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦
      hr'.mono inf_le_left (hWr _ inf_le_right _ _ (hrel s hs s' hs' h1 h2 h3))⟩
  exact hc'.rel_of_lt hr' le_rfl zero_lt_one le_rfl

/-! ### Charts -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type x} [TopologicalSpace N] [ChartedSpace F N]

variable (E F) in
/-- A partial homeomorphism which is `C¹` with a `C¹` inverse. -/
structure IsC1Chart (a : OpenPartialHomeomorph M N) : Prop where
  contMDiffAt : ∀ x ∈ a.source, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 a x
  contMDiffAt_symm : ∀ y ∈ a.target, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 1 a.symm y

variable {a : OpenPartialHomeomorph M N}

theorem IsC1Chart.symm (h : IsC1Chart E F a) : IsC1Chart F E a.symm :=
  ⟨h.contMDiffAt_symm, fun y hy ↦ by simpa using h.contMDiffAt y hy⟩

/-- The tangent maps of a chart and of its inverse are inverse to one another. -/
theorem IsC1Chart.tangentMap_symm (h : IsC1Chart E F a) {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ a.source) :
    tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) a.symm (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a p) = p := by
  have h1 := (h.contMDiffAt _ hp).mdifferentiableAt one_ne_zero
  have h2 := (h.contMDiffAt_symm _ (a.map_source hp)).mdifferentiableAt one_ne_zero
  rw [← tangentMap_comp_at p h2 h1]
  have he : a.symm ∘ a =ᶠ[𝓝 p.1] id := by
    filter_upwards [a.open_source.mem_nhds hp] with y hy using a.left_inv hy
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a.symm ∘ a) p.1 p.2 = p.2
  rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (a.symm ∘ a) p.1 = _ from he.mfderiv_eq, mfderiv_id]
  rfl

theorem IsC1Chart.injective_mfderiv (h : IsC1Chart E F a) {x : M} (hx : x ∈ a.source) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) a x) := by
  intro v w hvw
  have h1 := h.tangentMap_symm (p := ⟨x, v⟩) hx
  have h2 := h.tangentMap_symm (p := ⟨x, w⟩) hx
  have h3 : tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a ⟨x, v⟩ = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a ⟨x, w⟩ :=
    TotalSpace.ext rfl (heq_of_eq hvw)
  rw [h3, h2] at h1
  exact (eq_of_heq (TotalSpace.ext_iff.1 h1).2).symm

variable [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N]

theorem IsC1Chart.continuousOn_tangentMap (h : IsC1Chart E F a) :
    ContinuousOn (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a) {p | p.1 ∈ a.source} := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) 1 a a.source := fun x hx ↦ (h.contMDiffAt x hx).contMDiffWithinAt
  refine (h1.continuousOn_tangentMapWithin le_rfl a.open_source.uniqueMDiffOn).congr fun p hp ↦ ?_
  exact (tangentMapWithin_eq_tangentMap (a.open_source.uniqueMDiffOn p.1 hp)
    ((h.contMDiffAt p.1 hp).mdifferentiableAt one_ne_zero)).symm

/-! ### The hull in a chart -/

/-- The closed cone field of `M` which is that of `N` read by `a` over its source, and full elsewhere. -/
def ClosedConeField.pullChart (C : ClosedConeField F N) (h : IsC1Chart E F a) : ClosedConeField E M where
  carrier := {p | p.1 ∈ a.source → tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a p ∈ C.carrier}
  isCone x := by
    refine ⟨fun k v hk hv hx ↦ ?_, fun v w hv hw hx ↦ ?_⟩
    · have := (C.isCone (a x)).smul hk (hv hx)
      rw [← map_smul] at this
      exact this
    · have := (C.isCone (a x)).add (hv hx) (hw hx)
      rw [← map_add] at this
      exact this
  full_or_regular x := by
    by_cases hx : x ∈ a.source
    · refine (C.full_or_regular (a x)).imp (fun h' ↦ eq_univ_of_forall fun v _ ↦ ?_) ?_
      · exact eq_univ_iff_forall.1 h' (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) a x v)
      · rintro ⟨p, hp⟩
        exact ⟨p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) a x), fun v hv ↦ hp _ (hv hx)⟩
    · exact Or.inl (eq_univ_of_forall fun v hx' ↦ absurd hx' hx)
  isClosed := by
    have hz : ∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∈ a.source →
        (p.2 = 0 ↔ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a p).2 = 0) := fun p hp ↦ by
      change p.2 = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) a p.1 p.2 = 0
      exact ⟨fun h ↦ by rw [h, map_zero], fun h' ↦ h.injective_mfderiv hp (by rw [h', map_zero])⟩
    have : ({p | p.1 ∈ a.source → tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a p ∈ C.carrier} ∪ zeroVec E M)ᶜ =
        {p | p.1 ∈ a.source} ∩ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a ⁻¹' (C.carrier ∪ zeroVec F N)ᶜ := by
      ext p
      simp only [mem_compl_iff, mem_union, mem_setOf_eq, not_or, Classical.not_imp, mem_inter_iff, mem_preimage,
        zeroVec]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun h4 ↦ h3 ((hz p h1).2 h4)⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, fun h4 ↦ h3 ((hz p h1).1 h4)⟩⟩
    rw [← isOpen_compl_iff, this]
    exact h.continuousOn_tangentMap.isOpen_inter_preimage
      (a.open_source.preimage (FiberBundle.continuous_proj _ _)) C.isClosed.isOpen_compl

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- The sets of vectors `S` of `M` and `T` of `N` correspond by `a` over its source. -/
def Matches (a : OpenPartialHomeomorph M N) (S : Set (TangentBundle 𝓘(ℝ, E) M)) (T : Set (TangentBundle 𝓘(ℝ, F) N)) :
    Prop := ∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∈ a.source → (p ∈ S ↔ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) a p ∈ T)

variable {S : Set (TangentBundle 𝓘(ℝ, E) M)} {T : Set (TangentBundle 𝓘(ℝ, F) N)}

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
theorem Matches.symm (h : IsC1Chart E F a) (hST : Matches a S T) : Matches a.symm T S := by
  intro q hq
  have hq' : q.1 ∈ a.symm.source := hq
  have h1 := h.symm.tangentMap_symm hq'
  rw [OpenPartialHomeomorph.symm_symm] at h1
  have h2 := hST (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) a.symm q) (a.map_target hq)
  rw [h1] at h2
  exact h2.symm

/-- **The closed hull is computed in a chart.** -/
theorem hull_iff_of_matches (h : IsC1Chart E F a) (hST : Matches a S T) :
    Matches a (ClosedConeField.hull S).carrier (ClosedConeField.hull T).carrier := by
  intro p hp
  constructor
  · intro h1
    exact (ClosedConeField.hull_subset (C := (ClosedConeField.hull T).pullChart h) fun q hq hqs ↦
      ClosedConeField.subset_hull T ((hST q hqs).1 hq)) h1 hp
  · intro h1
    have h2 := (ClosedConeField.hull_subset (C := (ClosedConeField.hull S).pullChart h.symm) fun q hq hqs ↦
      ClosedConeField.subset_hull S ((hST.symm h q hqs).1 hq)) h1 (a.map_source hp)
    rwa [h.tangentMap_symm hp] at h2

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
theorem Matches.withZero (h : IsC1Chart E F a) (hST : Matches a S T) :
    Matches a (S ∪ zeroVec E M) (T ∪ zeroVec F N) := by
  intro p hp
  refine or_congr (hST p hp) ?_
  change p.2 = 0 ↔ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) a p.1 p.2 = 0
  exact ⟨fun h ↦ by rw [h, map_zero], fun h' ↦ h.injective_mfderiv hp (by rw [h', map_zero])⟩

/-! ### The curves in a chart -/

/-- A curve of the source is sent to a curve. -/
theorem coneLe_of_matches (h : IsC1Chart E F a) (hST : Matches a S T) {U : Set M} (hU : U ⊆ a.source) {x y : M}
    (hxy : ConeLe S U x y) : ConeLe T (a '' U) (a x) (a y) := by
  obtain ⟨γ, s, t, hγ, rfl, rfl⟩ := hxy
  exact ⟨a ∘ γ, s, t, hγ.map (fun r hr ↦ h.contMDiffAt _ (hU (hγ.mem r hr))) (fun r hr ↦ mem_image_of_mem _ (hγ.mem r hr))
    fun r hr hv ↦ (hST _ (hU (hγ.mem r hr))).1 hv, rfl, rfl⟩

/-- **`≤` of the curves is computed in a chart**, on the open subsets of its source. -/
theorem coneLe_iff_of_matches (h : IsC1Chart E F a) (hST : Matches a S T) {U : Set M} (hU : U ⊆ a.source) {x y : M}
    (hx : x ∈ U) (hy : y ∈ U) : ConeLe S U x y ↔ ConeLe T (a '' U) (a x) (a y) := by
  refine ⟨coneLe_of_matches h hST hU, fun h1 ↦ ?_⟩
  have h2 := coneLe_of_matches h.symm (hST.symm h) (U := a '' U)
    (by rintro _ ⟨z, hz, rfl⟩; exact a.map_source (hU hz)) h1
  have h3 : a.symm '' (a '' U) = U := a.toPartialEquiv.symm_image_image_of_subset_source hU
  rwa [a.left_inv (hU hx), a.left_inv (hU hy), h3] at h2

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
theorem coneLt_of_matches (h : IsC1Chart E F a) (hST : Matches a S T) {U : Set M} (hU : U ⊆ a.source) {x y : M}
    (hxy : ConeLt S U x y) : ConeLt T (a '' U) (a x) (a y) := by
  refine TransGen.lift a ?_ hxy
  rintro _ _ ⟨γ, s, t, hγ, rfl, rfl⟩
  exact ⟨a ∘ γ, s, t, hγ.map (fun r hr ↦ h.contMDiffAt _ (hU (hγ.mem r hr))) (fun r hr ↦ mem_image_of_mem _ (hγ.mem r hr))
    fun r hr hv ↦ (hST _ (hU (hγ.mem r hr))).1 hv, rfl, rfl⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- **`≪` of the arcs is computed in a chart**, on the open subsets of its source. -/
theorem coneLt_iff_of_matches (h : IsC1Chart E F a) (hST : Matches a S T) {U : Set M} (hU : U ⊆ a.source) {x y : M}
    (hx : x ∈ U) (hy : y ∈ U) : ConeLt S U x y ↔ ConeLt T (a '' U) (a x) (a y) := by
  refine ⟨coneLt_of_matches h hST hU, fun h1 ↦ ?_⟩
  have h2 := coneLt_of_matches h.symm (hST.symm h) (U := a '' U)
    (by rintro _ ⟨z, hz, rfl⟩; exact a.map_source (hU hz)) h1
  have h3 : a.symm '' (a '' U) = U := a.toPartialEquiv.symm_image_image_of_subset_source hU
  rwa [a.left_inv (hU hx), a.left_inv (hU hy), h3] at h2

end Causal
