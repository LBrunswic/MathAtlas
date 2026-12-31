import Causal.Cone.Causality
import Causal.OpenSetDictionary
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pullback of a cone pair along a local diffeomorphism, and restriction to an open set

Target `T-cone-causality`. No label of ETT is certified; cited: `ex:open_subset` — `ETT.tex:259`.

* `coneLe_pullback_iff`, `coneLt_pullback_iff`: `φ : N → M` a `C¹` local diffeomorphism injective on the open set
  `V`; the relations of the pulled-back cones on `V` are those of the cones on `φ(V)`.
* `ConePair.pullback_causality`: **the causality of the pulled-back cones is the pulled-back causality**
  (`Causal.Causality.pullback`), for every `C¹` local diffeomorphism, injective or not (coverings included).
* `ConePair.onOpen W`: the pair on the open submanifold `W`; `ConePair.onOpen_causality`: its causality is the
  restriction `(C.restrict W).toSubtype` of the causality of the pair.

## SCOPE (disclosed)

* A pullback along an immersion which is not a local diffeomorphism exists as a cone pair
  (`ConePair.pullback`); its causality is not compared with that of `M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type w} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] {φ : N → M}

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- The inverse of a local diffeomorphism injective on an open `V` is `C¹` on `φ(V)`, and its tangent map
inverts that of `φ`. -/
theorem exists_inverse_on [Nonempty N] (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) {V : Set N} (hV : IsOpen V)
    (hi : InjOn φ V) : ∃ ψ : M → N, (∀ x ∈ V, ψ (φ x) = x) ∧
      (∀ y ∈ φ '' V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 ψ y) ∧
      ∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∈ φ '' V →
        tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) ψ p) = p := by
  set ψ := Function.invFunOn φ V with hψ
  have h1 : ∀ x ∈ V, ψ (φ x) = x := fun x hx ↦ hi.leftInvOn_invFunOn hx
  have h2 : ∀ y ∈ φ '' V, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 ψ y := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hφ x
    refine hx'.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
    have hc := hx'.localInverse_contMDiffAt.continuousAt
    have hx1 : hx'.localInverse (φ x) = x := hx'.localInverse_left_inv hx'.localInverse_mem_target
    filter_upwards [hc (hV.mem_nhds (by rw [hx1]; exact hx)), hx'.localInverse_eventuallyEq_right] with y h3 h4
    have h5 : φ (hx'.localInverse y) = y := h4
    calc ψ y = ψ (φ (hx'.localInverse y)) := by rw [h5]
      _ = _ := h1 _ h3
  refine ⟨ψ, h1, h2, fun p hp ↦ ?_⟩
  have hp2 := (h2 _ hp).mdifferentiableAt one_ne_zero
  have hφd := (hφ.mdifferentiable one_ne_zero) (ψ p.1)
  rw [← tangentMap_comp_at p hφd hp2]
  have hopen : IsOpen (φ '' V) := hφ.isOpenMap V hV
  have he : φ ∘ ψ =ᶠ[𝓝 p.1] id := by
    filter_upwards [hopen.mem_nhds hp] with y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp [h1 x hx]
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ ψ) p.1 p.2 = p.2
  rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ ∘ ψ) p.1 = _ from he.mfderiv_eq, mfderiv_id]
  rfl

section Rel

variable {S : Set (TangentBundle 𝓘(ℝ, E) M)} {V : Set N} {x y : N}

/-- `≤` of the pulled-back cones on `V` is `≤` on `φ(V)`, when `φ` is injective on the open `V`. -/
theorem coneLe_pullback_iff (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) (hV : IsOpen V) (hi : InjOn φ V)
    (hx : x ∈ V) (hy : y ∈ V) :
    ConeLe (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ ⁻¹' S) V x y ↔ ConeLe S (φ '' V) (φ x) (φ y) := by
  constructor
  · rintro ⟨γ, a, b, hγ, rfl, rfl⟩
    exact ⟨φ ∘ γ, a, b, hγ.map (fun t _ ↦ hφ.contMDiff.contMDiffAt) (fun t ht ↦ mem_image_of_mem _ (hγ.mem t ht))
      fun t _ h ↦ h, rfl, rfl⟩
  · rintro ⟨γ, a, b, hγ, h1, h2⟩
    haveI : Nonempty N := ⟨x⟩
    obtain ⟨ψ, h3, h4, h5⟩ := exists_inverse_on hφ hV hi
    refine ⟨ψ ∘ γ, a, b, hγ.map (fun t ht ↦ h4 _ (hγ.mem t ht)) (fun t ht ↦ ?_) (fun t ht h ↦ ?_), ?_, ?_⟩
    · obtain ⟨z, hz, hz'⟩ := hγ.mem t ht
      rw [← hz', h3 z hz]; exact hz
    · rw [mem_preimage, h5 _ (hγ.mem t ht)]; exact h
    · simp [h1, h3 x hx]
    · simp [h2, h3 y hy]

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- `≪` of the pulled-back cones on `V` is `≪` on `φ(V)`, when `φ` is injective on the open `V`. -/
theorem coneLt_pullback_iff (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) (hV : IsOpen V) (hi : InjOn φ V)
    (hx : x ∈ V) (hy : y ∈ V) :
    ConeLt (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ ⁻¹' S) V x y ↔ ConeLt S (φ '' V) (φ x) (φ y) := by
  constructor
  · intro h
    refine TransGen.lift φ ?_ h
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
    exact ⟨φ ∘ γ, a, b, hγ.map (fun t _ ↦ hφ.contMDiff.contMDiffAt) (fun t ht ↦ mem_image_of_mem _ (hγ.mem t ht))
      fun t _ h ↦ h, rfl, rfl⟩
  · intro h
    haveI : Nonempty N := ⟨x⟩
    obtain ⟨ψ, h3, h4, h5⟩ := exists_inverse_on hφ hV hi
    have := TransGen.lift (p := TimeStep (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ ⁻¹' S) V) ψ (fun u v huv ↦ ?_) h
    · rwa [h3 x hx, h3 y hy] at this
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := huv
    refine ⟨ψ ∘ γ, a, b, hγ.map (fun t ht ↦ h4 _ (hγ.mem t ht)) (fun t ht ↦ ?_) (fun t ht h ↦ ?_), rfl, rfl⟩
    · obtain ⟨z, hz, hz'⟩ := hγ.mem t ht
      rw [← hz', h3 z hz]; exact hz
    · rw [mem_preimage, h5 _ (hγ.mem t ht)]; exact h

end Rel

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, F) 1 N] in
/-- A local diffeomorphism is an immersion. -/
theorem injective_mfderiv (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) (x : N) :
    Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ x) := by
  rw [← hφ.mfderivToContinuousLinearEquiv_coe one_ne_zero x]
  exact (hφ.mfderivToContinuousLinearEquiv one_ne_zero x).injective

namespace ConePair

/-- The pullback of a cone pair along a `C¹` local diffeomorphism. -/
def pullbackLocal (P : ConePair E M) (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ) : ConePair F N :=
  P.pullback hφ.contMDiff (injective_mfderiv hφ)

variable (P : ConePair E M) (hφ : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 φ)

theorem pullbackLocal_withZero :
    (P.pullbackLocal hφ).causal.withZero = tangentMap 𝓘(ℝ, F) 𝓘(ℝ, E) φ ⁻¹' P.causal.withZero := by
  ext p
  refine or_congr Iff.rfl ?_
  change p.2 = 0 ↔ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ p.1 p.2 = 0
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ injective_mfderiv hφ _ (by rw [h, map_zero])⟩

/-- `φ` is a local isomorphism from the causality of the pulled-back cones to that of the cones. -/
theorem pullbackLocal_localIsomorphism : LocalIsomorphism (P.pullbackLocal hφ).causality P.causality φ := by
  refine ⟨hφ.isLocalHomeomorph, fun x ↦ ?_⟩
  obtain ⟨e, hxe, rfl⟩ := hφ.isLocalHomeomorph x
  refine ⟨⟨e.source, e.open_source⟩, hxe, e.injOn, fun V' hV' U hU y hy z hz ↦ ⟨?_, ?_⟩⟩
  · change ConeLe _ (V' : Set N) y z ↔ ConeLe _ (U : Set M) _ _
    rw [hU, pullbackLocal_withZero]
    exact coneLe_pullback_iff hφ V'.isOpen (e.injOn.mono hV') hy hz
  · change ConeLt _ (V' : Set N) y z ↔ ConeLt _ (U : Set M) _ _
    rw [hU]
    exact coneLt_pullback_iff hφ V'.isOpen (e.injOn.mono hV') hy hz

/-- **The causality of the pulled-back cones is the pulled-back causality**, along every `C¹` local
diffeomorphism. -/
theorem pullback_causality : (P.pullbackLocal hφ).causality =
    P.causality.pullback hφ.isLocalHomeomorph.continuous hφ.isOpenMap :=
  (P.pullbackLocal_localIsomorphism hφ).unique
    (P.causality.pullback_localIsomorphism hφ.isLocalHomeomorph)
    (P.pullbackLocal hφ).causality.absolutelyMinimal
    (P.causality.pullback hφ.isLocalHomeomorph.continuous hφ.isOpenMap).absolutelyMinimal

end ConePair

/-! ### Restriction to an open set -/

section Restrict

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The inclusion of an open submanifold is a `C¹` local diffeomorphism. -/
theorem isLocalDiffeomorph_subtype_val (W : Opens M) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (Subtype.val : W → M) := by
  classical
  intro x
  haveI : Nonempty W := ⟨x⟩
  let e := TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe W ⟨x⟩
  have he : ∀ y : W, e.symm (y : M) = y := fun y ↦ e.left_inv (x := y) (by simp [e])
  refine ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, ?_, fun y hy ↦ ?_⟩, by simp [e], fun _ _ ↦ rfl⟩
  · exact contMDiff_subtype_val.contMDiffOn
  · have hy' : y ∈ W := by simpa [e] using hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (contMDiffAt_subtype_iff (U := W) (x := ⟨y, hy'⟩) (f := e.symm)).1 ?_
    exact contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall he)

namespace ConePair

variable (P : ConePair E M) (W : Opens M)

/-- **The cone pair of an open submanifold.** -/
def onOpen : ConePair E W := P.pullbackLocal (isLocalDiffeomorph_subtype_val W)

theorem onOpen_le_iff {U : Opens W} {x y : W} : (P.onOpen W).causality.le U x y ↔
    ConeLe P.causal.withZero (Subtype.val '' (U : Set W)) (x : M) y := by
  constructor
  · intro h
    have := h
    change ConeLe _ (U : Set W) x y at this
    unfold onOpen at this
    rw [pullbackLocal_withZero] at this
    exact (coneLe_pullback_iff (isLocalDiffeomorph_subtype_val W) U.isOpen Subtype.val_injective.injOn
      ((P.onOpen W).causality.le_mem_left h) ((P.onOpen W).causality.le_mem_right h)).1 this
  · intro h
    have hx : x ∈ U := by simpa using h.mem_left
    have hy : y ∈ U := by simpa using h.mem_right
    change ConeLe _ (U : Set W) x y
    unfold onOpen
    rw [pullbackLocal_withZero]
    exact (coneLe_pullback_iff (isLocalDiffeomorph_subtype_val W) U.isOpen Subtype.val_injective.injOn
      hx hy).2 h

theorem onOpen_lt_iff {U : Opens W} {x y : W} : (P.onOpen W).causality.lt U x y ↔
    ConeLt P.timelike.carrier (Subtype.val '' (U : Set W)) (x : M) y := by
  constructor
  · intro h
    exact (coneLt_pullback_iff (isLocalDiffeomorph_subtype_val W) U.isOpen Subtype.val_injective.injOn
      ((P.onOpen W).causality.lt_mem_left h) ((P.onOpen W).causality.lt_mem_right h)).1 h
  · intro h
    exact (coneLt_pullback_iff (isLocalDiffeomorph_subtype_val W) U.isOpen Subtype.val_injective.injOn
      (by simpa using h.mem_left) (by simpa using h.mem_right)).2 h

/-- **The causality of the cones restricted to `W` is the restriction to `W` of the causality.** -/
theorem onOpen_causality : (P.onOpen W).causality = (P.causality.restrict W).toSubtype := by
  refine causality_eq_of_toPrecausality (Precausality.ext ?_ ?_)
  · funext U x y
    exact propext (P.onOpen_le_iff W)
  · funext U x y
    exact propext (P.onOpen_lt_iff W)

end ConePair

end Restrict

/-- On an open set of a normed space, the inclusion does not change the tangent vectors. -/
theorem mfderiv_subtype_val_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Opens V) (p : W) (z : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) p z : V) = z := by
  have hd := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := W)).mdifferentiable one_ne_zero p
  rw [mfderiv, if_pos hd]
  have h1 : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p (Subtype.val : W → V) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, V) p p)] id := by
    have h2 : (extChartAt 𝓘(ℝ, V) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, V) p p) := extChartAt_target_mem_nhds p
    filter_upwards [h2] with q hq
    have h3 := (extChartAt 𝓘(ℝ, V) p).right_inv hq
    exact h3
  have h4 : range 𝓘(ℝ, V) = univ := by simp
  rw [h4, fderivWithin_univ, h1.fderiv_eq, fderiv_id]
  rfl

end Causal
