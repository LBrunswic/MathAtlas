import Causal.GXSingularDEC25

/-!
# A singular `(G,X)`-structure from local charts into a singular `(G,X)`-manifold

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`): the tool for its instance, a
model of `E_{≥0}` modulo a translation along its line. No model is used, but the atlases are those of
`Causal.Port.SingularAtlas`. **No label is marked.**

* `isAEChart_of_locally`: a chart which is near each point an a.e. isomorphism chart is one.
* **`exists_singularGXStructure_of_charts`**: `σ i : N ⇀ E` charts of a space `N` into a singular
  `(G,X)`-manifold `E`, whose changes `(σ i)⁻¹ ≫ σ j` are a.e. isomorphism charts of `E`, and
  such that the points some `σ i` sends to `Reg E` form a portly set. Then `N` has a singular `(G,X)`-structure for
  which every `σ i` is an a.e. isomorphism chart.

## SCOPE (disclosed)

* Existence only; the structure is not said to be the only one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v w y

variable {G : Type w} {X : Type v} [TopologicalSpace X] [Group G] [MulAction G X]
  [ContinuousConstSMul G X] [LocallyConnectedSpace X] {E : Type y} [TopologicalSpace E]
  [SingularGXStructure G X E]

omit [ContinuousConstSMul G X] [LocallyConnectedSpace X] in
/-- A chart which near each point of its source agrees with an a.e. isomorphism chart induces a
`(G,X)`-morphism on the regular part of its source. -/
theorem isRegularOn_of_locally {E' : Type*} [TopologicalSpace E'] [SingularGXStructure G X E']
    {ψ : OpenPartialHomeomorph E E'}
    (h : ∀ x ∈ ψ.source, ∃ χ : OpenPartialHomeomorph E E', IsAEChart G X χ ∧ x ∈ χ.source ∧
      ψ =ᶠ[𝓝 x] χ) :
    IsRegularOn G (aeAtlas G X E) (aeAtlas G X E') ψ (ψ.source ∩ Reg G X E) := by
  refine ⟨ψ.open_source.inter (isOpen_reg G X E), fun x hx => hx.2, fun x hx => ?_,
    ψ.continuousOn.mono inter_subset_left, fun x hx e he e' he' hxe hxe' => ?_⟩
  · obtain ⟨χ, hχ, hxχ, hev⟩ := h x hx.1
    rw [hev.self_of_nhds]
    exact hχ.regularOn.mapsTo ⟨hxχ, hx.2⟩
  · obtain ⟨χ, hχ, hxχ, hev⟩ := h x hx.1
    rw [hev.self_of_nhds] at hxe'
    obtain ⟨g, hg⟩ := hχ.regularOn.exists_smul_eq x ⟨hxχ, hx.2⟩ e he e' he' hxe hxe'
    exact ⟨g, by filter_upwards [hev, hg] with y h1 h2; rw [h1, h2]⟩

omit [ContinuousConstSMul G X] [LocallyConnectedSpace X] in
/-- **Being an a.e. isomorphism chart is local.** -/
theorem isAEChart_of_locally {E' : Type*} [TopologicalSpace E'] [SingularGXStructure G X E']
    {ψ : OpenPartialHomeomorph E E'}
    (h : ∀ x ∈ ψ.source, ∃ χ : OpenPartialHomeomorph E E', IsAEChart G X χ ∧ x ∈ χ.source ∧
      ψ =ᶠ[𝓝 x] χ) : IsAEChart G X ψ := by
  refine ⟨isRegularOn_of_locally h, isRegularOn_of_locally (ψ := ψ.symm) fun y hy => ?_⟩
  have hy' : y ∈ ψ.target := hy
  obtain ⟨χ, hχ, hxχ, hev⟩ := h _ (ψ.map_target hy')
  have hval : χ (ψ.symm y) = y := by rw [← hev.self_of_nhds, ψ.right_inv hy']
  refine ⟨χ.symm, hχ.symm, ?_, ?_⟩
  · have := χ.map_source hxχ
    rwa [hval] at this
  · have hc := (ψ.continuousAt_symm hy').tendsto
    filter_upwards [hc.eventually hev, hc.eventually (χ.open_source.mem_nhds hxχ),
      ψ.open_target.mem_nhds hy'] with z h1 h2 h3
    rw [ψ.right_inv h3] at h1
    have h4 := χ.left_inv h2
    rw [← h1] at h4
    exact h4.symm

/-- **The structure glued from charts into `E`.** -/
theorem exists_singularGXStructure_of_charts [T2Space X] [IsRigidAction G X] {N : Type u}
    [TopologicalSpace N] {ι : Type*} (σ : ι → OpenPartialHomeomorph N E)
    (hσ : ∀ i j, IsAEChart G X ((σ i).symm.trans (σ j)))
    (hreg : IsPortly {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X E}) :
    ∃ S : SingularGXStructure G X N, letI := S; ∀ i, IsAEChart G X (σ i) := by
  have hE := isMaximalAEAtlas_aeAtlas G X E
  set A : Set (OpenPartialHomeomorph N X) :=
    {c | ∃ i, ∃ e ∈ aeAtlas G X E, c = (σ i).trans e} with hA
  -- the changes of charts, read at a point of `N`
  have hchange : ∀ i j x, x ∈ (σ i).source → x ∈ (σ j).source → ∀ e ∈ aeAtlas G X E,
      ∀ e' ∈ aeAtlas G X E, σ i x ∈ e.source → σ j x ∈ e'.source →
        ∃ g : G, ∀ᶠ y in 𝓝 x, e' (σ j y) = g • e (σ i y) := by
    intro i j x hi hj e he e' he' hxe hxe'
    have hm : σ i x ∈ ((σ i).symm.trans (σ j)).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨(σ i).map_source hi, ?_⟩
      show (σ i).symm (σ i x) ∈ (σ j).source
      rwa [(σ i).left_inv hi]
    have hval : ((σ i).symm.trans (σ j)) (σ i x) = σ j x := by
      show σ j ((σ i).symm (σ i x)) = _
      rw [(σ i).left_inv hi]
    obtain ⟨g, hg⟩ := (hσ i j).regularOn.exists_smul_eq (σ i x) ⟨hm, mem_support.2 ⟨e, he, hxe⟩⟩
      e he e' he' hxe (by rwa [hval])
    refine ⟨g, ?_⟩
    filter_upwards [((σ i).continuousAt hi).eventually hg, (σ i).open_source.mem_nhds hi] with y h1 h2
    rw [← h1]
    show _ = e' (σ j ((σ i).symm (σ i y)))
    rw [(σ i).left_inv h2]
  have hmemA : ∀ {i : ι} {e : OpenPartialHomeomorph E X} {x : N}, x ∈ ((σ i).trans e).source ↔ x ∈ (σ i).source ∧ σ i x ∈ e.source := by
    intro i e x; rw [OpenPartialHomeomorph.trans_source]; rfl
  have hsupp : support A = {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X E} := by
    ext x
    rw [mem_support]
    constructor
    · rintro ⟨_, ⟨i, e, he, rfl⟩, hx⟩
      obtain ⟨h1, h2⟩ := hmemA.1 hx
      exact ⟨i, h1, mem_support.2 ⟨e, he, h2⟩⟩
    · rintro ⟨i, h1, h2⟩
      obtain ⟨e, he, hxe⟩ := mem_support.1 h2
      exact ⟨_, ⟨i, e, he, rfl⟩, hmemA.2 ⟨h1, hxe⟩⟩
  have hAE : IsAEAtlas G A := by
    refine ⟨isGXAtlas_of_eventually ?_, hsupp ▸ hreg⟩
    rintro _ ⟨i, e, he, rfl⟩ _ ⟨j, e', he', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨h1, h2⟩ := hmemA.1 hx
    obtain ⟨h3, h4⟩ := hmemA.1 hx'
    exact hchange i j x h1 h3 e he e' he' h2 h4
  let S : SingularGXStructure G X N := ⟨maximalAEAtlas G A, hAE.isMaximalAEAtlas_maximalAEAtlas⟩
  letI := S
  have hsub : A ⊆ aeAtlas G X N := hAE.subset_maximalAEAtlas
  have hregN : {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X E} ⊆ Reg G X N :=
    hsupp ▸ support_mono hsub
  have hN := (isMaximalAEAtlas_aeAtlas G X N).1.1
  -- a regular point of a chart is sent to a regular point
  have hregσ : ∀ i x, x ∈ (σ i).source → x ∈ Reg G X N → σ i x ∈ Reg G X E := by
    intro i x hi hx
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    -- `c`, read in `E` through `σ i`, is compatible with every chart of `E`
    have hφ : (σ i).symm.trans c ∈ aeAtlas G X E := by
      refine hE.mem_of_compatible fun e he z hz => ?_
      have hz1 := hz.1
      rw [OpenPartialHomeomorph.trans_source] at hz1
      have hzt : z ∈ (σ i).target := hz1.1
      have hzc : (σ i).symm z ∈ c.source := hz1.2
      obtain ⟨g, hg⟩ := hN.eventually_smul_eq hc (hsub ⟨i, e, he, rfl⟩) hzc
        (hmemA.2 ⟨(σ i).map_target hzt, by rw [(σ i).right_inv hzt]; exact hz.2⟩)
      refine ⟨g, ?_⟩
      filter_upwards [((σ i).continuousAt_symm hzt).eventually hg,
        (σ i).open_target.mem_nhds hzt] with w h1 h2
      have h3 : e (σ i ((σ i).symm w)) = g • c ((σ i).symm w) := h1
      rw [(σ i).right_inv h2] at h3
      exact h3
    refine mem_support.2 ⟨_, hφ, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(σ i).map_source hi, ?_⟩
    show (σ i).symm (σ i x) ∈ c.source
    rwa [(σ i).left_inv hi]
  refine ⟨S, fun i => ⟨?_, ?_⟩⟩
  · refine IsRegularOn.of_exists hN hE.1.1 ((σ i).open_source.inter (isOpen_reg G X N))
      (fun x hx => hx.2) (fun x hx => hregσ i x hx.1 hx.2)
      ((σ i).continuousOn.mono inter_subset_left) fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := mem_support.1 (hregσ i x hx.1 hx.2)
    exact ⟨(σ i).trans e, hsub ⟨i, e, he, rfl⟩, e, he, hmemA.2 ⟨hx.1, hxe⟩, hxe, 1,
      Eventually.of_forall fun y => by rw [one_smul]; rfl⟩
  · have hback : ∀ z ∈ (σ i).target, z ∈ Reg G X E → (σ i).symm z ∈ Reg G X N := by
      intro z hz hzr
      exact hregN ⟨i, (σ i).map_target hz, by rwa [(σ i).right_inv hz]⟩
    refine IsRegularOn.of_exists hE.1.1 hN ((σ i).open_target.inter (isOpen_reg G X E))
      (fun x hx => hx.2) (fun z hz => hback z hz.1 hz.2)
      ((σ i).continuousOn_symm.mono inter_subset_left) fun z hz => ?_
    obtain ⟨e, he, hze⟩ := mem_support.1 hz.2
    refine ⟨e, he, (σ i).trans e, hsub ⟨i, e, he, rfl⟩, hze,
      hmemA.2 ⟨(σ i).map_target hz.1, by rwa [(σ i).right_inv hz.1]⟩, 1, ?_⟩
    filter_upwards [(σ i).open_target.mem_nhds hz.1] with y hy
    rw [one_smul]
    show e (σ i ((σ i).symm y)) = e y
    rw [(σ i).right_inv hy]

end Causal
