import Causal.GXSingularGlue
import Causal.GluedPgcd

/-!
# The morphisms of singular `(G,X)`-manifolds defined on an open set

Programme target `T-loc-singular-rigid`: the morphisms which the interface `Causal.CBG.Geometry` asks for,
for singular `(G,X)`-manifolds (DEC-25). **No label is marked.** Cited, `ETT.tex:1852–1855`:

> $\mass{\geq0}$-morphism means a map which reads as an element of $\isom(\mass{})$ in the charts […]; such a
> map is in particular a local homeomorphism and a morphism of topological spacetimes.

* **`IsMorOn G X W f`**: near each point of the open `W`, `f` is an a.e. `(G,X)`-isomorphism chart `M ⇀ N`
  (`IsAEChart`). It is the local form of DEC-60 (the thesis's morphisms), and on the whole space it is an a.e.
  `(G,X)`-morphism which is a local homeomorphism (`isMorOn_top_iff`), the reading (b) of OQ-207.
* The sheaf laws of `Causal.CBG.Geometry`, field by field: `IsMorOn.mono` (`isMor_mono`), `IsMorOn.of_locally`
  (`isMor_of_locally`), `isMorOn_id` (`isMor_id`), `IsMorOn.comp` (`isMor_comp`), `IsMorOn.congr` (`isMor_congr`),
  `IsMorOn.inv` (`isMor_inv`), `isMorOn_corestrict_iff` (`isMor_corestrict_iff`, for the structure induced on an open
  subset).
* `IsMorOn.mem_reg_iff`: a morphism keeps the regular and the singular points.
* **`IsMorOn.eqOn`**: rigidity on a connected open set, into a Hausdorff space, for every `(G,X)` with a rigid action;
  it is the strict `IsAEMorphism.eq_of_eqOn` read on the open set. The singular points need no model.
* **`isEMorphismOn_of_isMorOn`** (`isEMorphismOn_of_isMor`): it is an abstract `𝕄≥0`-morphism (DEC-17) for
  causalities for which the a.e. isomorphism charts `M ⇀ N` are chart isomorphisms.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function

namespace SingularRigid

universe u v w y z

variable {G : Type w} {X : Type v} [TopologicalSpace X] [Group G] [MulAction G X]
  {M : Type u} [TopologicalSpace M] [SingularGXStructure G X M]
  {N : Type y} [TopologicalSpace N] [SingularGXStructure G X N]
  {P : Type z} [TopologicalSpace P] [SingularGXStructure G X P]

variable (G X) in
/-- **A morphism on the open set `W`**: near each point of `W`, an a.e. `(G,X)`-isomorphism chart. -/
def IsMorOn (W : Opens M) (f : M → N) : Prop :=
  ∀ x ∈ W, ∃ χ : OpenPartialHomeomorph M N, IsAEChart G X χ ∧ x ∈ χ.source ∧ f =ᶠ[𝓝 x] χ

variable {W W' : Opens M} {f g : M → N}

theorem IsMorOn.mono (h : IsMorOn G X W f) (hW : W' ≤ W) : IsMorOn G X W' f := fun x hx => h x (hW hx)

theorem IsMorOn.of_locally (h : ∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ IsMorOn G X V f) :
    IsMorOn G X W f := fun x hx => by
  obtain ⟨V, -, hxV, hV⟩ := h x hx
  exact hV x hxV

theorem isMorOn_id [ContinuousConstSMul G X] [LocallyConnectedSpace X] (W : Opens M) :
    IsMorOn G X W (id : M → M) := fun _ _ =>
  ⟨OpenPartialHomeomorph.refl M, isAEChart_refl, trivial, Eventually.of_forall fun _ => rfl⟩

/-- An a.e. isomorphism chart is a morphism on its source. -/
theorem _root_.Causal.IsAEChart.isMorOn {χ : OpenPartialHomeomorph M N} (h : IsAEChart G X χ) :
    IsMorOn G X (chartSource χ) χ := fun _ hx => ⟨χ, h, hx, EventuallyEq.rfl⟩

theorem IsMorOn.continuousAt (h : IsMorOn G X W f) {x : M} (hx : x ∈ W) : ContinuousAt f x := by
  obtain ⟨χ, -, hxχ, he⟩ := h x hx
  exact (χ.continuousAt hxχ).congr he.symm

theorem IsMorOn.comp {V : Opens N} {k : N → P} (hk : IsMorOn G X V k) (hf : IsMorOn G X W f)
    (hWV : MapsTo f W V) : IsMorOn G X W (k ∘ f) := fun x hx => by
  obtain ⟨χ, hχ, hxχ, he⟩ := hf x hx
  obtain ⟨θ, hθ, hxθ, he'⟩ := hk (f x) (hWV hx)
  refine ⟨χ.trans θ, hχ.trans hθ, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hxχ, by rw [mem_preimage, ← he.self_of_nhds]; exact hxθ⟩
  · filter_upwards [he, (hf.continuousAt hx).eventually he'] with y h1 h2
    rw [comp_apply, h2, h1]; rfl

theorem IsMorOn.congr (h : IsMorOn G X W f) (he : EqOn f g W) : IsMorOn G X W g := fun x hx => by
  obtain ⟨χ, hχ, hxχ, he'⟩ := h x hx
  refine ⟨χ, hχ, hxχ, ?_⟩
  filter_upwards [he', W.isOpen.mem_nhds hx] with y h1 h2
  rw [← he h2, h1]

/-- A morphism on `W` is open on `W`. -/
theorem IsMorOn.isOpen_image (h : IsMorOn G X W f) {V : Opens M} (hV : V ≤ W) : IsOpen (f '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨χ, -, hxχ, he⟩ := h x (hV hx)
  have h1 : map f (𝓝 x) = 𝓝 (f x) := by
    rw [map_congr he, χ.map_nhds_eq hxχ, he.self_of_nhds]
  rw [← h1]
  exact image_mem_map (V.isOpen.mem_nhds hx)

/-- **The inverse of an injective morphism** is one on the image. -/
theorem IsMorOn.inv [Nonempty M] (h : IsMorOn G X W f) (hinj : InjOn f W) {V : Opens N}
    (hV : (V : Set N) = f '' W) : IsMorOn G X V (invFunOn f W) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ : y ∈ f '' W := hV ▸ hy
  obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
  have hfx := he.self_of_nhds
  refine ⟨χ.symm, hχ.symm, by rw [hfx]; exact χ.map_source hxχ, ?_⟩
  have hc : Tendsto χ.symm (𝓝 (f x)) (𝓝 x) := by
    have := (χ.continuousAt_symm (χ.map_source hxχ)).tendsto
    rwa [χ.left_inv hxχ, ← hfx] at this
  filter_upwards [hc.eventually he, hc.eventually (W.isOpen.mem_nhds hx),
    χ.open_target.mem_nhds (hfx ▸ χ.map_source hxχ)] with z h1 h2 h3
  rw [χ.right_inv h3] at h1
  have h4 : z ∈ f '' W := ⟨_, h2, h1⟩
  exact hinj (invFunOn_mem h4) h2 ((invFunOn_eq h4).trans h1.symm)

/-- **A morphism keeps the regular points and the singular points.** -/
theorem IsMorOn.mem_reg_iff (h : IsMorOn G X W f) {x : M} (hx : x ∈ W) :
    x ∈ Reg G X M ↔ f x ∈ Reg G X N := by
  obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
  rw [he.self_of_nhds]
  exact hχ.mem_reg_iff hxχ

section Opens

variable [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]

/-- **Morphisms into an open subset** `U` of `N`, with the structure induced by `N`, are the morphisms into `N`. -/
theorem isMorOn_corestrict_iff {U : Opens N} {k : M → U} :
    IsMorOn G X W k ↔ IsMorOn G X W ((Subtype.val : U → N) ∘ k) := by
  have hval : ∀ q : U, ∃ θ : OpenPartialHomeomorph U N, IsAEChart G X θ ∧ (∀ z, z ∈ θ.source) ∧
      ∀ z : U, θ z = z := fun q => by
    have : IsAEChart G X (U.openPartialHomeomorphSubtypeCoe ⟨q⟩) :=
      isAEChart_of_isAEMorphism_of_isLocalHomeomorph (isAEMorphism_opensSingular_val U)
        U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph rfl
    exact ⟨_, this, fun z => by simp, fun z => rfl⟩
  constructor
  · intro h x hx
    obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
    obtain ⟨θ, hθ, hθs, hθv⟩ := hval (k x)
    refine ⟨χ.trans θ, hχ.trans hθ, ?_, he.mono fun y hy => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxχ, hθs _⟩
    · rw [comp_apply, hy]; exact (hθv _).symm
  · intro h x hx
    obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
    obtain ⟨θ, hθ, hθs, hθv⟩ := hval (k x)
    have hx' : χ x = θ (k x) := by rw [← he.self_of_nhds, hθv]; rfl
    refine ⟨χ.trans θ.symm, hχ.trans hθ.symm, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨hxχ, ?_⟩
      show χ x ∈ θ.target
      rw [hx']; exact θ.map_source (hθs _)
    · filter_upwards [he] with y hy
      show k y = θ.symm (χ y)
      rw [← hy, comp_apply, ← hθv, θ.left_inv (hθs _)]

/-- **On the whole space the morphisms are the a.e. `(G,X)`-morphisms which are local homeomorphisms**
(DEC-25). -/
theorem isMorOn_top_iff : IsMorOn G X (⊤ : Opens M) f ↔ IsAEMorphism G X f ∧ IsLocalHomeomorph f := by
  constructor
  · intro h
    have hc : Continuous f := continuous_iff_continuousAt.2 fun x => h.continuousAt (x := x) trivial
    refine ⟨(isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas G X N).1).2 ⟨hc, Reg G X M, isPortly_reg G X M,
      isOpen_reg G X M, subset_rfl, fun x hx => (h.mem_reg_iff trivial).1 hx, hc.continuousOn, ?_⟩, ?_⟩
    · intro x hx e he e' he' hxe hxe'
      obtain ⟨χ, hχ, hxχ, hev⟩ := h x trivial
      rw [hev.self_of_nhds] at hxe'
      obtain ⟨a, ha⟩ := hχ.regularOn.exists_smul_eq x ⟨hxχ, hx⟩ e he e' he' hxe hxe'
      exact ⟨a, by filter_upwards [hev, ha] with y h1 h2; rw [h1, h2]⟩
    · refine IsLocalHomeomorph.mk f fun x => ?_
      obtain ⟨χ, -, hxχ, hev⟩ := h x trivial
      obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 hev
      exact ⟨χ.restrOpen t hto, ⟨hxχ, hxt⟩, fun y hy => ht hy.2⟩
  · rintro ⟨h, hl⟩ x -
    obtain ⟨χ, hxχ, he⟩ := hl x
    exact ⟨χ, isAEChart_of_isAEMorphism_of_isLocalHomeomorph h hl he, hxχ, by rw [he]⟩

/-- **Rigidity**: two morphisms on a preconnected open `W` into a Hausdorff space, equal on a non-empty open subset of
`W`, are equal on `W`. It is `IsAEMorphism.eq_of_eqOn` (gx, `rem:morphisms_analytical_two_equal`) on the space `W`. -/
theorem IsMorOn.eqOn [T2Space N] (hf : IsMorOn G X W f) (hg : IsMorOn G X W g)
    (hW : IsPreconnected (W : Set M)) {O : Set M} (hO : IsOpen O) (hOW : O ⊆ W) (hne : O.Nonempty)
    (he : EqOn f g O) : EqOn f g W := by
  haveI : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hW
  have hv : IsMorOn G X (⊤ : Opens W) (Subtype.val : W → M) :=
    isMorOn_corestrict_iff.1 (isMorOn_id (⊤ : Opens W))
  have key : ∀ {k : M → N}, IsMorOn G X W k → IsAEMorphism G X (k ∘ (Subtype.val : W → M)) := fun hk =>
    (isMorOn_top_iff.1 (hk.comp hv fun x _ => x.2)).1
  obtain ⟨x, hx⟩ := hne
  have h := (key hf).eq_of_eqOn (key hg) (hO.preimage continuous_subtype_val) ⟨⟨x, hOW hx⟩, hx⟩
    fun y hy => he hy
  exact fun y hy => congrFun h ⟨y, hy⟩

end Opens

/-! ### Morphisms and causalities -/

omit [SingularGXStructure G X M] [SingularGXStructure G X N] in
/-- A chart isomorphism of causalities is an abstract `𝕄≥0`-morphism on its source. -/
theorem _root_.Causal.ChartIso.isEMorphismOn {C : Causality M} {C' : Causality N}
    {χ : OpenPartialHomeomorph M N} (h : ChartIso C C' χ) : IsEMorphismOn C C' (chartSource χ) χ := by
  have himg : ∀ V : Opens M, V ≤ chartSource χ → ((chartImage χ V : Opens _) : Set _) = χ '' V :=
    fun V hV => coe_chartImage_of_le hV
  have hsub : ∀ (V : Opens M) (U : Opens N), V ≤ chartSource χ → MapsTo χ V U →
      chartImage χ V ≤ U := fun V U hV hmaps p hp => by
    rw [← SetLike.mem_coe, himg V hV] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    exact hmaps hz
  exact
  { continuousOn := χ.continuousOn
    isOpen_image := fun V hV => by rw [← himg V hV]; exact (chartImage χ V).isOpen
    map_le := fun V U hV hmaps y z hyz => C'.le_mono (hsub V U hV hmaps)
      (((h V hV y (C.le_mem_left hyz) z (C.le_mem_right hyz)).1).1 hyz)
    map_lt := fun V U hV hmaps y z hyz => C'.lt_mono (hsub V U hV hmaps)
      (((h V hV y (C.lt_mem_left hyz) z (C.lt_mem_right hyz)).2).1 hyz)
    locally := fun z hz => ⟨chartSource χ, le_rfl, hz, χ.injOn, fun V' hV' U hU y hy w hw => by
      have hU' : chartImage χ V' = U := SetLike.coe_injective (by rw [himg V' hV', hU])
      rw [← hU']; exact h V' hV' y hy w hw⟩ }

/-- **A morphism is an abstract `𝕄≥0`-morphism** (DEC-17) for causalities for which the a.e. isomorphism charts
`M ⇀ N` are chart isomorphisms. -/
theorem isEMorphismOn_of_isMorOn {C : Causality M} {C' : Causality N}
    (hiso : ∀ χ : OpenPartialHomeomorph M N, IsAEChart G X χ → ChartIso C C' χ) (h : IsMorOn G X W f) :
    IsEMorphismOn C C' W f := by
  refine IsEMorphismOn.of_locally C.glues fun x hx => ?_
  obtain ⟨χ, hχ, hxχ, he⟩ := h x hx
  obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 he
  exact ⟨W ⊓ chartSource χ ⊓ ⟨t, hto⟩, inf_le_left.trans inf_le_left, ⟨⟨hx, hxχ⟩, hxt⟩,
    ((hiso χ hχ).isEMorphismOn.mono (inf_le_left.trans inf_le_right)).congr fun y hy => (ht hy.2).symm⟩

end SingularRigid

end Causal
