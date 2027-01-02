import GX.SingularII.Models
import GX.Singular.LeafCodim

/-!
# Tame is seen on the models; an isolated singular point in dimension at least three is wild

For `lectures/particles/03-developing.tex`, `cor:models` (2) and `thm:isolated` (3). 0 `sorry`, standard axioms only.
No row of a paper is claimed.

* `GX.isTame_of_forall_hasXAType`, from `GX.isTame_iff_isLocallyTame`: a manifold whose singular points have a type
  in a family of connected tame models is tame.
* `GX.wild_of_isolated`, from `GX.mem_support_iff_exists_tendsto`: no open neighbourhood of an isolated singular point
  of a manifold of dimension at least three is tame, in the sense of `GX.IsTame`.
-/

namespace GX

open Set Filter Topology TopologicalSpace

universe u v

variable {G : Type*} {X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
  [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [FaithfulSMul G X]

section Morphism

variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocPathConnectedSpace M]
  [FirstCountableTopology M] [ConnectedSpace M] [SingularGXStructure G X M]

omit [FaithfulSMul G X] in
/-- A connected singular manifold which has a morphism to the model is tame: the identity is a branched
covering of it. -/
theorem isTame_of_isAEMorphismOf_model {D : M → X}
    (hD : IsAEMorphismOf G (aeAtlas G X M) (gxModelAtlas G X) D) : IsTame G X M := by
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, id, isBranchedCovering_id, ?_, D, ?_⟩
  · intro y hy
    exact (hy ⟨univ, isOpen_univ, mem_univ y, ⟨y, mem_univ y⟩, fun x _ =>
      ⟨Homeomorph.setCongr (isPreconnected_univ.connectedComponentIn (mem_univ x)), fun _ => rfl⟩⟩).elim
  · exact (isDevelopingMapOf_iff (isMaximalAEAtlas_aeAtlas G X M)
      (isAEMorphismOf_id (isMaximalAEAtlas_aeAtlas G X M).1)).2 hD

end Morphism

section Models

variable {A : Type*} {Xα : A → Type u} [∀ a, TopologicalSpace (Xα a)] [∀ a, T2Space (Xα a)]
  [∀ a, LocPathConnectedSpace (Xα a)] [∀ a, FirstCountableTopology (Xα a)]
  [∀ a, SingularGXStructure G X (Xα a)] {S : ∀ a, Set (Xα a)}
  {M : Type v} [TopologicalSpace M] [T2Space M] [LocPathConnectedSpace M]
  [FirstCountableTopology M] [ConnectedSpace M] [SingularGXStructure G X M]

/-- **If the models are connected and tame, so is every connected manifold modelled on them.** Each singular point has a
type; nothing is asked at the regular points (`GX.isTame_of_isXAManifold` asks that charts of the models cover
the manifold). -/
theorem isTame_of_forall_hasXAType (hX : IsLocallyUnloopable X) [∀ a, ConnectedSpace (Xα a)]
    (htame : ∀ a, IsTame G X (Xα a))
    (hM : ∀ y ∈ Sing G X M, ∃ a, HasXAType (G := G) (X := X) (Xα := Xα) (S := S) a y) : IsTame G X M := by
  refine isTame_of_isLocallyTame hX fun y => ?_
  by_cases hy : y ∈ Sing G X M
  · obtain ⟨a, ⟨c⟩⟩ := hM y hy
    exact ⟨c.U, c.mem, c.isTame_U hX (htame a)⟩
  · obtain ⟨e, he, hye⟩ := mem_support.1 (not_not.1 hy : y ∈ support (aeAtlas G X M))
    obtain ⟨V, ⟨hVo, hyV, hVc⟩, hVe⟩ :=
      (LocallyConnectedSpace.open_connected_basis y).mem_iff.1 (e.open_source.mem_nhds hye)
    haveI : ConnectedSpace (⟨V, hVo⟩ : Opens M) := isConnected_iff_connectedSpace.1 hVc
    refine ⟨⟨V, hVo⟩, hyV, isTame_of_isAEMorphismOf_model (D := fun z => e z) ?_⟩
    have hreg : Reg G X (⟨V, hVo⟩ : Opens M) = univ := by
      rw [reg_opensSingular]
      exact eq_univ_of_forall fun z => mem_support.2 ⟨e, he, hVe z.2⟩
    have hval := isAEMorphism_opensSingular_val (G := G) (X := X) (⟨V, hVo⟩ : Opens M)
    refine (isAEMorphismOf_iff (isMaximalAEAtlas_gxModelAtlas (G := G) (X := X)).1).2 ⟨?_, univ, isPortly_univ, ?_⟩
    · exact continuousOn_iff_continuous_restrict.1 (e.continuousOn.mono hVe)
    · have h1 : IsRegularOn G (aeAtlas G X (⟨V, hVo⟩ : Opens M)) (aeAtlas G X M) Subtype.val univ := by
        have h2 := isRegularOn_regLocusOf (G := G) (aeAtlas G X (⟨V, hVo⟩ : Opens M)) (aeAtlas G X M) Subtype.val
        refine h2.mono (fun z _ => ?_) isOpen_univ
        rw [hval.regLocusOf_eq (isMaximalAEAtlas_aeAtlas G X _).1 (isMaximalAEAtlas_aeAtlas G X M).1]
        exact ⟨by have := hreg.ge (mem_univ z); exact this, mem_support.2 ⟨e, he, hVe z.2⟩⟩
      exact isRegularOn_model_of_eventually_comp (isMaximalAEAtlas_aeAtlas G X _).1.1 h1 fun z _ =>
        ⟨e, he, hVe z.2, 1, Eventually.of_forall fun _ => (one_smul _ _).symm⟩

end Models

section Wild

variable {M : Type u} [TopologicalSpace M] [T2Space M] [LocPathConnectedSpace M] [SecondCountableTopology M]
  [SingularGXStructure G X M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F X]

/-- A singular point `x` whose complement is regular and simply connected, in a connected manifold of
dimension at least three: the manifold is not tame. -/
theorem wild_of_simplyConnected_compl [ConnectedSpace M] [LocallyCompactSpace M] (hX : IsLocallyUnloopable X)
    (hF : 2 < Module.rank ℝ F) {x : M} (hx : Sing G X M = {x})
    [SimplyConnectedSpace ((Sing G X M)ᶜ : Set M)] : ¬ IsTame G X M := by
  intro h
  have hS := isSkeletal_sing G X M
  obtain ⟨y₀⟩ := (nonempty_compl_of_isSkeletal hS).to_subtype
  obtain ⟨⟨φ, hφ⟩, -⟩ := maxBranched_trivial_of_simplyConnected hS y₀
  obtain ⟨D, hD⟩ := (isTame_iff hX y₀).1 h
  have hm := isMaximalAEAtlas_aeAtlas G X M
  have hφe : (φ : _ → M) = SpreadEnd.base := funext hφ
  haveI : LocallyConnectedSpace (MaxBranchedCover (Sing G X M) y₀) := φ.isOpenEmbedding.locallyConnectedSpace
  have hloc : IsAELocalHomeomorph (aeAtlas G X M) (SpreadEnd.base : MaxBranchedCover (Sing G X M) y₀ → M) := by
    rw [← hφe]
    refine ⟨φ ⁻¹' Reg G X M, Reg G X M, ?_, isPortly_reg G X M, subset_rfl, fun _ hx => hx,
      φ.isLocalHomeomorph.isLocalHomeomorphOn⟩
    rw [← φ.image_symm]
    exact (isPortly_reg G X M).image_of_isOpenMap φ.symm.continuous φ.symm.isOpenMap φ.symm.surjective
  have hsp := aePullback_spec_of_isAELocalHomeomorph hm.1 (by rw [← hφe]; exact φ.continuous) hloc
  have hφm : IsAEMorphismOf G (aePullback G (aeAtlas G X M) SpreadEnd.base) (aeAtlas G X M) φ := by
    rw [hφe]; exact hsp.2
  have hD' : IsAEMorphismOf G (aeAtlas G X M) (gxModelAtlas G X) (D ∘ φ.symm) :=
    IsAEMorphismOf.comp hD (hφm.symm_of_homeomorph hsp.1 hm)
  have hr := isRegularOn_regLocusOf (G := G) (aeAtlas G X M) (gxModelAtlas G X) (D ∘ φ.symm)
  have hreq := hD'.regLocusOf_eq hm.1 (isMaximalAEAtlas_gxModelAtlas (G := G) (X := X)).1
  have hsing : x ∉ support (aeAtlas G X M) := by
    have : x ∈ Sing G X M := by rw [hx]; rfl
    exact this
  refine hsing ((mem_support_iff_exists_tendsto hm hF (O := univ) univ_mem (D := D ∘ φ.symm) fun y hy => ?_).2
    ⟨_, (hD'.continuous.tendsto x).mono_left nhdsWithin_le_nhds⟩)
  have hyr : y ∈ support (aeAtlas G X M) := by
    by_contra hn
    have : y ∈ Sing G X M := hn
    rw [hx] at this; exact hy.2 this
  obtain ⟨e, he, hye⟩ := mem_support.1 hyr
  exact ⟨e, he, hye, hr.eventually_eq_smul_model
    (by rw [hreq]; exact ⟨hyr, by rw [support_gxModelAtlas]; trivial⟩) he hye⟩

/-- **An isolated singular point, in dimension at least three, is wild**: none of its connected open
neighbourhoods is tame (a tame manifold is connected). Only a neighbourhood of `x` has to be homeomorphic
to an open set of `F`; `M` need not be locally compact elsewhere. -/
theorem wild_of_isolated [FiniteDimensional ℝ F] (hX : IsLocallyUnloopable X) (hF : 2 < Module.rank ℝ F) {x : M}
    (φ : OpenPartialHomeomorph M F) (hxφ : x ∈ φ.source) (hx : x ∈ Sing G X M)
    (hiso : ∀ᶠ y in 𝓝[≠] x, y ∈ Reg G X M) (U : Opens M) (hxU : x ∈ U) : ¬ IsTame G X U := by
  intro h
  haveI := h.connectedSpace
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hxφ))
    ((φ.continuousAt_symm (φ.map_source hxφ)) (by
      rw [φ.left_inv hxφ]; exact inter_mem hiso (U.isOpen.mem_nhds hxU))))
  set B := Metric.ball (φ x) r
  have hBt : B ⊆ φ.target := fun q hq => (hrN hq).1
  have hO : IsOpen (φ.symm '' B) := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hOU : φ.symm '' B ⊆ U := by rintro _ ⟨q, hq, rfl⟩; exact (hrN hq).2.2
  let V : Opens U := ⟨Subtype.val ⁻¹' (φ.symm '' B), hO.preimage continuous_subtype_val⟩
  have hxV : (⟨x, hxU⟩ : U) ∈ V := ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hxφ⟩
  let ι : V → M := fun v => ((v : U) : M)
  have hι : IsOpenEmbedding ι := U.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal
  have hιr : range ι = φ.symm '' B := by
    ext y; constructor
    · rintro ⟨v, rfl⟩; exact v.2
    · intro hy; exact ⟨⟨⟨y, hOU hy⟩, hy⟩, rfl⟩
  have hsing : Sing G X V = {⟨⟨x, hxU⟩, hxV⟩} := by
    rw [sing_opensSingular, sing_opensSingular]
    ext v
    constructor
    · intro hv
      obtain ⟨q, hq, hqv⟩ := v.2
      have h1 : (φ.symm q ∈ ({x} : Set M)ᶜ → φ.symm q ∈ Reg G X M) := (hrN hq).2.1
      by_contra hne
      have h3 : φ.symm q ∈ Reg G X M := h1 fun h4 => hne (Subtype.ext (Subtype.ext (hqv.symm.trans h4)))
      rw [hqv] at h3
      exact hv h3
    · rintro rfl; exact hx
  let e : B ≃ₜ V := (φ.symm.homeomorphOfImageSubsetSource (s := B) (t := φ.symm '' B) hBt rfl).trans
    ((Homeomorph.setCongr hιr.symm).trans hι.toHomeomorph.symm)
  have he : ∀ q : B, ι (e q) = φ.symm q := fun q =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply (Homeomorph.setCongr hιr.symm
      (φ.symm.homeomorphOfImageSubsetSource (s := B) (t := φ.symm '' B) hBt rfl q)))
  haveI : ConnectedSpace B := isConnected_iff_connectedSpace.1
    ((convex_ball (φ x) r).isConnected ⟨_, Metric.mem_ball_self hr⟩)
  haveI : ConnectedSpace V := e.surjective.connectedSpace e.continuous
  haveI : SimplyConnectedSpace ((Sing G X V)ᶜ : Set V) := by
    have h0 : IsSimplyConnected (B \ {φ x}) := by
      have h2 : Homeomorph.addRight (φ x) '' (Metric.ball (0 : F) r \ {0}) = B \ {φ x} := by
        rw [Set.image_sdiff (Homeomorph.addRight (φ x)).injective]
        simp [B]
      rw [← h2, Homeomorph.isSimplyConnected_image]
      exact isSimplyConnected_ball_diff_zero hF hr
    have h3 : IsSimplyConnected (e '' {q : B | (q : F) ≠ φ x}) := by
      rw [Homeomorph.isSimplyConnected_image]
      have h4 : (Subtype.val : B → F) '' {q : B | (q : F) ≠ φ x} = B \ {φ x} := by
        ext q; constructor
        · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩
        · rintro ⟨hq, hq'⟩; exact ⟨⟨q, hq⟩, hq', rfl⟩
      haveI := h0.simplyConnectedSpace
      exact ((Metric.isOpen_ball.isOpenEmbedding_subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr h4)).toHomotopyEquiv.simplyConnectedSpace
    have h5 : e '' {q : B | (q : F) ≠ φ x} = (Sing G X V)ᶜ := by
      rw [hsing]
      ext v
      constructor
      · rintro ⟨q, hq, rfl⟩ h6
        have h7 : φ.symm q = x := (he q).symm.trans (congrArg ι h6)
        exact hq (by rw [← φ.right_inv (hBt q.2), h7])
      · intro hv
        obtain ⟨q, rfl⟩ := e.surjective v
        refine ⟨q, fun h6 => hv ?_, rfl⟩
        refine hι.injective ((he q).trans ?_)
        rw [show (q : F) = φ x from h6, φ.left_inv hxφ]
    rw [← h5]; exact h3.simplyConnectedSpace
  haveI := FiniteDimensional.proper ℝ F
  haveI : LocallyCompactSpace B := Metric.isOpen_ball.locallyCompactSpace
  haveI : LocallyCompactSpace V := e.symm.isOpenEmbedding.locallyCompactSpace
  exact wild_of_simplyConnected_compl hX hF hsing (isTame_opens hX h V)

end Wild

end GX
