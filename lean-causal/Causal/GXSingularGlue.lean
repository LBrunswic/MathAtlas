import Causal.GXSingularDEC25

/-!
# A singular `(G,X)`-structure from local charts into singular `(G,X)`-manifolds

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`): the tool for its instance, a
model of `E_{≥0}` modulo a translation along its line; and T-loc-singular-pregeometry: the field `glue` of
`Causal.CBG.Geometry` (`ETT.tex:2000`). No model is used, but the atlases are those of
`Causal.Port.SingularAtlas`. **No label is marked.**

* `isAEChart_of_locally`: a chart which is near each point an a.e. isomorphism chart is one.
* **`exists_singularGXStructure_of_charts_family`**: `σ i : N ⇀ F i` charts of a space `N` into singular
  `(G,X)`-manifolds `F i`, which may differ, whose changes `(σ i)⁻¹ ≫ σ j` are a.e. isomorphism charts, and
  such that the points some `σ i` sends to `Reg (F i)` form a portly set. Then `N` has a singular `(G,X)`-structure for
  which every `σ i` is an a.e. isomorphism chart. `exists_singularGXStructure_of_charts` is the case of one
  manifold `E`.
* `isPortly_of_charts`: the portliness is automatic when the `σ i` cover `N` and the `F i` are locally connected.
* `singularGXStructure_ext_of_charts`: the structure is the only one, when the charts cover `N`.

## SCOPE (disclosed)

* When the charts do not cover `N`, the structure is not said to be the only one.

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

section Family

variable {ι : Type*} {F : ι → Type y} [∀ i, TopologicalSpace (F i)] [∀ i, SingularGXStructure G X (F i)]
  {N : Type u} [TopologicalSpace N]

/-- **The structure glued from charts into the `F i`.** -/
theorem exists_singularGXStructure_of_charts_family [T2Space X] [IsRigidAction G X]
    (σ : ∀ i, OpenPartialHomeomorph N (F i))
    (hσ : ∀ i j, IsAEChart G X ((σ i).symm.trans (σ j)))
    (hreg : IsPortly {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X (F i)}) :
    ∃ S : SingularGXStructure G X N, letI := S; ∀ i, IsAEChart G X (σ i) := by
  have hE := fun i => isMaximalAEAtlas_aeAtlas G X (F i)
  set A : Set (OpenPartialHomeomorph N X) :=
    {c | ∃ i, ∃ e ∈ aeAtlas G X (F i), c = (σ i).trans e} with hA
  -- the changes of charts, read at a point of `N`
  have hchange : ∀ i j x, x ∈ (σ i).source → x ∈ (σ j).source → ∀ e ∈ aeAtlas G X (F i),
      ∀ e' ∈ aeAtlas G X (F j), σ i x ∈ e.source → σ j x ∈ e'.source →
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
  have hmemA : ∀ {i : ι} {e : OpenPartialHomeomorph (F i) X} {x : N},
      x ∈ ((σ i).trans e).source ↔ x ∈ (σ i).source ∧ σ i x ∈ e.source := by
    intro i e x; rw [OpenPartialHomeomorph.trans_source]; rfl
  have hsupp : support A = {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X (F i)} := by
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
  have hregN : {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X (F i)} ⊆ Reg G X N :=
    hsupp ▸ support_mono hsub
  have hN := (isMaximalAEAtlas_aeAtlas G X N).1.1
  -- a regular point of a chart is sent to a regular point
  have hregσ : ∀ i x, x ∈ (σ i).source → x ∈ Reg G X N → σ i x ∈ Reg G X (F i) := by
    intro i x hi hx
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    -- `c`, read in `F i` through `σ i`, is compatible with every chart of `F i`
    have hφ : (σ i).symm.trans c ∈ aeAtlas G X (F i) := by
      refine (hE i).mem_of_compatible fun e he z hz => ?_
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
  · refine IsRegularOn.of_exists hN (hE i).1.1 ((σ i).open_source.inter (isOpen_reg G X N))
      (fun x hx => hx.2) (fun x hx => hregσ i x hx.1 hx.2)
      ((σ i).continuousOn.mono inter_subset_left) fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := mem_support.1 (hregσ i x hx.1 hx.2)
    exact ⟨(σ i).trans e, hsub ⟨i, e, he, rfl⟩, e, he, hmemA.2 ⟨hx.1, hxe⟩, hxe, 1,
      Eventually.of_forall fun y => by rw [one_smul]; rfl⟩
  · have hback : ∀ z ∈ (σ i).target, z ∈ Reg G X (F i) → (σ i).symm z ∈ Reg G X N := by
      intro z hz hzr
      exact hregN ⟨i, (σ i).map_target hz, by rwa [(σ i).right_inv hz]⟩
    refine IsRegularOn.of_exists (hE i).1.1 hN ((σ i).open_target.inter (isOpen_reg G X (F i)))
      (fun x hx => hx.2) (fun z hz => hback z hz.1 hz.2)
      ((σ i).continuousOn_symm.mono inter_subset_left) fun z hz => ?_
    obtain ⟨e, he, hze⟩ := mem_support.1 hz.2
    refine ⟨e, he, (σ i).trans e, hsub ⟨i, e, he, rfl⟩, hze,
      hmemA.2 ⟨(σ i).map_target hz.1, by rwa [(σ i).right_inv hz.1]⟩, 1, ?_⟩
    filter_upwards [(σ i).open_target.mem_nhds hz.1] with y hy
    rw [one_smul]
    show e (σ i ((σ i).symm y)) = e y
    rw [(σ i).right_inv hy]

omit [ContinuousConstSMul G X] [LocallyConnectedSpace X] in
/-- **The points sent to regular points form a portly set**, when the charts cover `N`. -/
theorem isPortly_of_charts [∀ i, LocallyConnectedSpace (F i)] (σ : ∀ i, OpenPartialHomeomorph N (F i))
    (hcov : ∀ x, ∃ i, x ∈ (σ i).source) (hσ : ∀ i j, IsAEChart G X ((σ i).symm.trans (σ j))) :
    IsPortly {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X (F i)} := by
  set R := {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X (F i)} with hR
  -- one chart decides
  have hiff : ∀ i x, x ∈ (σ i).source → (x ∈ R ↔ σ i x ∈ Reg G X (F i)) := by
    intro i x hi
    refine ⟨?_, fun h => ⟨i, hi, h⟩⟩
    rintro ⟨j, hj, h⟩
    have hm : σ i x ∈ ((σ i).symm.trans (σ j)).source := by
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨(σ i).map_source hi, ?_⟩
      show (σ i).symm (σ i x) ∈ (σ j).source
      rwa [(σ i).left_inv hi]
    refine ((hσ i j).mem_reg_iff hm).2 ?_
    show σ j ((σ i).symm (σ i x)) ∈ _
    rwa [(σ i).left_inv hi]
  have hdense : Dense R := by
    intro x
    obtain ⟨i, hi⟩ := hcov x
    refine mem_closure_iff_nhds.2 fun t ht => ?_
    have h1 : (σ i).target ∩ (σ i).symm ⁻¹' t ∈ 𝓝 (σ i x) :=
      inter_mem ((σ i).open_target.mem_nhds ((σ i).map_source hi))
        (((σ i).continuousAt_symm ((σ i).map_source hi)).preimage_mem_nhds (by rwa [(σ i).left_inv hi]))
    obtain ⟨y, ⟨hyt, hy⟩, hyR⟩ := mem_closure_iff_nhds.1 ((isPortly_reg G X (F i)).dense (σ i x)) _ h1
    exact ⟨_, hy, i, (σ i).map_target hyt, by rwa [(σ i).right_inv hyt]⟩
  refine ⟨?_, hdense, fun W hW hWc => ?_⟩
  · have : R = ⋃ i, (σ i).source ∩ σ i ⁻¹' Reg G X (F i) := by
      ext x; simp only [hR, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    rw [this]
    exact isOpen_iUnion fun i => (σ i).isOpen_inter_preimage (isOpen_reg G X (F i))
  · refine isPreconnected_of_local hWc inter_subset_left
      (fun x hx => hW.inter_closure ⟨hx, hdense x⟩) fun x hx => ?_
    obtain ⟨i, hi⟩ := hcov x
    -- the component of `x` in `W` read in `F i`
    set D := (σ i).target ∩ (σ i).symm ⁻¹' W with hD
    have hDo : IsOpen D := (σ i).symm.isOpen_inter_preimage hW
    set K := connectedComponentIn D (σ i x)
    have hKo : IsOpen K := hDo.connectedComponentIn
    have hKD : K ⊆ D := connectedComponentIn_subset _ _
    have hKt : K ⊆ (σ i).target := fun y hy => (hKD hy).1
    have hxK : σ i x ∈ K := mem_connectedComponentIn ⟨(σ i).map_source hi, by
      show (σ i).symm (σ i x) ∈ W; rwa [(σ i).left_inv hi]⟩
    refine ⟨(σ i).symm '' K, (σ i).symm.isOpen_image_of_subset_source hKo hKt,
      ⟨_, hxK, (σ i).left_inv hi⟩, ?_⟩
    have himg : (σ i).symm '' K ∩ (W ∩ R) = (σ i).symm '' (K ∩ Reg G X (F i)) := by
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, -, hz⟩
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        have := (hiff i _ ((σ i).map_target (hKt hy))).1 hz
        rwa [(σ i).right_inv (hKt hy)] at this
      · rintro ⟨y, ⟨hy, hyR⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (hKD hy).2, i, (σ i).map_target (hKt hy), by rwa [(σ i).right_inv (hKt hy)]⟩
    rw [himg]
    exact ((isPortly_reg G X (F i)).isPreconnected_inter hKo isPreconnected_connectedComponentIn).image _
      ((σ i).continuousOn_symm.mono fun y hy => hKt hy.1)

/-- **The structure is determined by the charts**: two singular `(G,X)`-structures on `N` for which every `σ i`, the
`σ i` covering `N`, is an a.e. isomorphism chart are equal. -/
theorem singularGXStructure_ext_of_charts [IsRigidAction G X] (σ : ∀ i, OpenPartialHomeomorph N (F i))
    (hcov : ∀ x, ∃ i, x ∈ (σ i).source) {S S' : SingularGXStructure G X N}
    (h : ∀ i, @IsAEChart G X _ _ _ N _ S (F i) _ _ (σ i))
    (h' : ∀ i, @IsAEChart G X _ _ _ N _ S' (F i) _ _ (σ i)) : S = S' := by
  have key : ∀ {S S' : SingularGXStructure G X N}, (∀ i, @IsAEChart G X _ _ _ N _ S (F i) _ _ (σ i)) →
      (∀ i, @IsAEChart G X _ _ _ N _ S' (F i) _ _ (σ i)) →
      @aeAtlas G X _ _ _ N _ S ⊆ @aeAtlas G X _ _ _ N _ S' := by
    intro S S' h h' c hc
    refine (@isMaximalAEAtlas_aeAtlas G X _ _ _ N _ S').mem_of_compatible fun d hd x hx => ?_
    obtain ⟨i, hi⟩ := hcov x
    have hxS : x ∈ @Reg G X _ _ _ N _ S := mem_support.2 ⟨c, hc, hx.1⟩
    have hy := (@IsAEChart.mem_reg_iff G X _ _ _ N _ S (F i) _ _ _ (h i) x hi).1 hxS
    have hxS' := (@IsAEChart.mem_reg_iff G X _ _ _ N _ S' (F i) _ _ _ (h' i) x hi).2 hy
    obtain ⟨r, hr, hxr⟩ := mem_support.1 hy
    obtain ⟨a, ha⟩ := (@IsAEChart.regularOn G X _ _ _ N _ S (F i) _ _ _ (h i)).exists_smul_eq x ⟨hi, hxS⟩
      c hc r hr hx.1 hxr
    obtain ⟨b, hb⟩ := (@IsAEChart.regularOn G X _ _ _ N _ S' (F i) _ _ _ (h' i)).exists_smul_eq x ⟨hi, hxS'⟩
      d hd r hr hx.2 hxr
    refine ⟨b⁻¹ * a, ?_⟩
    filter_upwards [ha, hb] with z h1 h2
    rw [mul_smul, ← h1, h2, inv_smul_smul]
  have he : @aeAtlas G X _ _ _ N _ S = @aeAtlas G X _ _ _ N _ S' := Subset.antisymm (key h h') (key h' h)
  cases S; cases S'
  congr

end Family

/-- **The structure glued from charts into one manifold `E`.** -/
theorem exists_singularGXStructure_of_charts [T2Space X] [IsRigidAction G X] {N : Type u}
    [TopologicalSpace N] {ι : Type*} (σ : ι → OpenPartialHomeomorph N E)
    (hσ : ∀ i j, IsAEChart G X ((σ i).symm.trans (σ j)))
    (hreg : IsPortly {x | ∃ i, x ∈ (σ i).source ∧ σ i x ∈ Reg G X E}) :
    ∃ S : SingularGXStructure G X N, letI := S; ∀ i, IsAEChart G X (σ i) :=
  exists_singularGXStructure_of_charts_family (F := fun _ => E) σ hσ hreg
end Causal
