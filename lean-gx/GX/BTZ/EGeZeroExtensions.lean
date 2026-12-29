import GX.BTZ.EGeZeroBridge
import GX.BTZ.IsomStrong
import GX.BTZ.HeadlineBridge
import GX.BTZ.Embeddings

/-!
# btz § 5: BTZ-extensions, common sub- and over-BTZ-extensions, for every `𝔼_{≥0}`-manifold

Target `T-btz-egezero-definitions` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**. The six definitions as printed:
no global hyperbolicity, massive particles and BTZ lines, manifolds not asked connected.

* **`btzdef:btz_extension_btz_embedding`** — `BTZ_1.tex:323` — `IsBTZEmbedding`, `BTZExtension`, on `EGeZeroMfd`.
* **`btzdef:common_sub_btz_extension`** — `BTZ_1.tex:1302` — `CommonSub`.
* **`btzdef:morphism_common_sub_extension`** — `BTZ_1.tex:1317` — `CommonSub.IsMorphism`, `CommonSub.Equivalent`.
* **`btzdef:maximal_common_sub_btz_extension`** — `BTZ_1.tex:1332` — `CommonSub.IsMaximal`.
* **`btzdef:common_over_btz_extension`** — `BTZ_1.tex:1381` — `CommonOver`.
* **`btzdef:morphism_common_over_btz_extension`** — `BTZ_1.tex:1397` — `CommonOver.IsMorphism`, `CommonOver.Equivalent`.

> A BTZ-extension of $M$ is an embedding of $M\xrightarrow{\iota} N$ where $N$ is a $\mass{\geq 0}$-manifold and $\iota$ an a.e $\mass{}$-morphism and
> such that the complement of the image of $\iota$ only contains singular points of type $\mass{0}$. (l.325)
>
> since any $\mass{\geq 0}$-manifold is a 3-manifold, an a.e $\mass{}$-morphism is an embedding if and only if it is injective. (l.1264)
>
> A common sub-BTZ-extension to $M_1$ and $M_2$ is BTZ-extension $M_0\rightarrow M$ together with two BTZ-embeddings $M\xrightarrow{a} M_1$,
> $M \rightarrow M_2$ such that the following diagram commutes (l.1305)
>
> A morphism of sub-BTZ-extension is a $\mass{\geq0}$-morphism $M\xrightarrow{~~\phi~~} M'$such that the following diagram commutes (l.1321)
> […] If $\phi$ is bijective, then $M$ and $M'$ are equivalent. (l.1330)
>
> $M$ is maximal if for all common sub-BTZ-extension $M'$ to $M_1$ and $M_2$, there exists an injective morphism of common sub-BTZ-extension from
> $M'$ to $M$. (l.1336)

## What is proved about them

* **l.1264** (`isEmbedding_iff_injective`): an a.e. morphism of `𝔼_{≥0}`-manifolds is an embedding iff it is injective, and its image is then open.
  `isOpenEmbedding_of_injOn_reg`: injective on `reg(M)` is enough. The proof does not use invariance of domain, nor causality: `reg(N)` cuts no connected
  open set, which gives the regular points (`nhds_le_map_of_mem_reg`), then `btzprop:isom_strong` gives the singular ones.
* **BTZ-embeddings**: the three forms, embedding, injective, open embedding, are the same; identity, composition, `of_comp`; the image is open, dense, contains `reg(N)` and
  cuts no connected open set; types are kept, massive points are not added; `N` is connected iff `M` is; a map from `N` is determined on `M`.
* **Morphisms**, sub and over, are unique and are BTZ-embeddings, so injective; for the over-extensions the text does not ask it and it is a theorem
  (`CommonOver.IsMorphism.isBTZEmbedding`). « Equivalent » is an equivalence relation.
* **Maximal**: « injective » is automatic; two maximal ones are equivalent; if the carriers in the universe of `M₁` are tested, all are (`IsMaximal.of_universe`).
  `CommonOver.exists_isMaximal`: if `M₁` and `M₂` have a common over-extension, their intersection in it is a maximal common sub-extension.
* **`GX.EGeZeroBridge`**: its `IsBTZEmbedding C D φ` is this one for `M` and `N` globally hyperbolic (`bridge_isBTZEmbedding_iff`); an `EGeZeroMfd` has one
  causality, and one only, that makes it a spacetime there.
* **`GX/BTZ/Embeddings.lean`**, the charted `𝔼₀`-manifolds: each is an `EGeZeroMfd` (`EGeZeroMfd.ofE0`), `sing₀` is the same set, its morphisms are the a.e. morphisms that
  are local homeomorphisms (`isE0Mor_iff`); BTZ-embeddings, morphisms, and « maximal » are the same (`charted_isBTZEmbedding_iff`, `isMorphism_ofE0_iff`, `isMaximal_ofE0_iff`).
* **Instance**: `exists_instance`, in `𝔼_α ⊔ 𝔼₀`, every definition at once.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold (l.261, l.273) | ✓ `EGeZeroMfd`: Hausdorff, second countable, each singular point of a type `α ≥ 0`; « of type `α` » as DEC-350 has it |
| « embedding » (l.325) | ✓ `IsEmbedding`, a homeomorphism onto the image; open is a theorem |
| « a.e. `𝕄`-morphism » (l.263, l.359), « `𝔼_{≥0}`-morphism » (l.1321, l.1401) | ✓ `GX.IsAEMorphism` for both; the second is the first between `𝔼_{≥0}`-manifolds |
| « singular points of type `𝔼₀` » | ✓ `singType N 0`: singular, and of type `0` (DEC-355 (a)) |
| the diagrams | ✓ all the triangles printed; with `M₀` in the two definitions of extensions, without it in those of morphisms |
| global hyperbolicity | ✓ not printed, not asked |

## SCOPE (disclosed)

* « `𝔼_{≥0}`-morphism » is defined nowhere in the text. To ask also that `φ` be injective, a local homeomorphism, or keep the types of the points would change
  nothing, for the sub- as for the over-extensions: theorems (`IsMorphism.isBTZEmbedding`, `IsBTZEmbedding.isOpenEmbedding`, `mem_singType_iff`).
* « Equivalent » is « there is a bijective morphism ». The text says « if `φ` is bijective »; symmetry is proved.
* « Maximal » is as printed, the greatest one. The other sense, that no morphism goes to a strictly larger one, follows (`IsMaximal.bijective`), and is
  the same as soon as a greatest one exists (`IsMaximal.of_bijective`). One always exists, global hyperbolicity or not:
  `GX/BTZ/EGeZeroPgcdPpcm.lean` (`exists_isMaximal`), with `btzprop:pgcd` (l.1341).
* « Minimal » for the over-extensions (l.1417) is not defined in the text, nor here; its senses are in `GX/BTZ/EGeZeroPgcdPpcm.lean`, and are the same.
* `EGeZeroMfd` is not compared with the charted class in the direction « all types `0` ⇒ charted »; for the common sub-extensions of two charted ones it is
  not needed (`CommonSub.exists_ofE0`).
* The manifolds of the instance are not connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `51cbb004`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroExtensions

open IsomFamily SingSubmanifold

attribute [local instance] btzE0Structure
attribute [local instance] EGeZeroBridge.causalStr

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w y z

/-! ## 1. An a.e. morphism that is injective on the regular part is an open embedding (l.1264) -/

section Open

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- **A regular point has every type**: it has a neighbourhood that embeds in each `𝔼_α`, as an open subset of `reg(𝔼_α)`. -/
theorem embedsIn_of_mem_reg {x : M} (hx : x ∈ Reg 𝐆 𝐗 M) (a : AIdx) : BTZType.EmbedsIn 𝐆 𝐗 (EAll a) x := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  obtain ⟨p, hp⟩ := (isPortly_reg 𝐆 𝐗 (EAll a)).dense.nonempty
  obtain ⟨d, hd, hpd⟩ := mem_support.1 hp
  set g : 𝐆 := Causal.Flat.isomTrans (d p - c x) with hg
  have hgx : g • c x = d p := sub_add_cancel (d p) (c x)
  set e : OpenPartialHomeomorph M (EAll a) := (c.transHomeomorph (Homeomorph.smul g)).trans d.symm with he
  have hes : ∀ y, y ∈ e.source ↔ y ∈ c.source ∧ g • c y ∈ d.target := fun y => Iff.rfl
  have hey : ∀ y, e y = d.symm (g • c y) := fun y => rfl
  have h1 : ∀ y ∈ e.source, d (e y) = g • c y := fun y hy => by rw [hey, d.right_inv ((hes y).1 hy).2]
  have h2 : ∀ q ∈ e.target, q ∈ d.source ∧ e.symm q ∈ c.source ∧ c (e.symm q) = g⁻¹ • d q := fun q hq => by
    have h3 := e.map_target hq
    have h4 := h1 _ h3
    rw [e.right_inv hq] at h4
    refine ⟨?_, ((hes _).1 h3).1, by rw [h4, inv_smul_smul]⟩
    rw [← e.right_inv hq, hey]
    exact d.map_target ((hes _).1 h3).2
  have hA := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1
  have hB := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll a)).1.1
  have h5 : ∀ y ∈ e.source, e y ∈ d.source := fun y hy => (h2 _ (e.map_source hy)).1
  have hch : EGeZeroBridge.IsIsoChart e := by
    constructor
    · refine IsRegularOn.of_exists hA hB (e.open_source.inter (isOpen_reg 𝐆 𝐗 M)) inter_subset_right
        (fun y hy => mem_support.2 ⟨d, hd, h5 y hy.1⟩) (e.continuousOn.mono inter_subset_left) fun y hy =>
        ⟨c, hc, d, hd, ((hes y).1 hy.1).1, h5 y hy.1, g, ?_⟩
      filter_upwards [e.open_source.mem_nhds hy.1] with q hq using h1 q hq
    · refine IsRegularOn.of_exists hB hA (e.open_target.inter (isOpen_reg 𝐆 𝐗 (EAll a))) inter_subset_right
        (fun y hy => mem_support.2 ⟨c, hc, (h2 y hy.1).2.1⟩) (e.continuousOn_symm.mono inter_subset_left) fun y hy =>
        ⟨d, hd, c, hc, (h2 y hy.1).1, (h2 y hy.1).2.1, g⁻¹, ?_⟩
      filter_upwards [e.open_target.mem_nhds hy.1] with q hq using (h2 q hq).2.2
  refine EGeZeroBridge.embedsIn_iff_exists_isAEChart.2 ⟨e, EGeZeroBridge.isIsoChart_iff.1 hch, (hes x).2 ⟨hxc, ?_⟩⟩
  rw [hgx]; exact d.map_source hpd

/-- Each point of an `𝔼_{≥0}`-manifold, regular or not, has a neighbourhood that embeds in one of the models. -/
theorem exists_embedsIn (hM : BTZType.IsEManifold M {α | 0 ≤ α}) (x : M) : ∃ a : AIdx, BTZType.EmbedsIn 𝐆 𝐗 (EAll a) x := by
  by_cases hx : x ∈ Reg 𝐆 𝐗 M
  · exact ⟨none, embedsIn_of_mem_reg hx none⟩
  · obtain ⟨α, -, h⟩ := hM x hx
    obtain ⟨a, -, ha⟩ := EGeZeroBridge.hasType_iff_embedsIn.1 h
    exact ⟨a, ha⟩

/-- At the regular points whose image is regular, an a.e. morphism is open. -/
theorem nhds_le_map_of_mem_regLocus {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) {p : M} (hp : p ∈ Reg 𝐆 𝐗 M) (hfp : f p ∈ Reg 𝐆 𝐗 N) :
    𝓝 (f p) ≤ map f (𝓝 p) :=
  ((isRegularOn_regLocusOf (G := 𝐆) (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) f).isLocalHomeomorphOn.map_nhds_eq
    (show p ∈ regLocus 𝐆 𝐗 f by rw [hf.regLocus_eq]; exact ⟨hp, hfp⟩)).ge

/-- **At a regular point.** The locus `reg(N)` cuts no connected open set, so the image of a small compact neighbourhood `B` of `x` fills a
connected neighbourhood of `f x` that does not meet the image of the boundary of `B`. No invariance of domain. -/
theorem nhds_le_map_of_mem_reg [T2Space N] [LocallyConnectedSpace N] {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (hinj : InjOn f (Reg 𝐆 𝐗 M))
    {x : M} (hx : x ∈ Reg 𝐆 𝐗 M) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  intro S hS
  rw [mem_map] at hS
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  -- a compact neighbourhood in the regular part
  obtain ⟨B, hBx, hBS, hBc⟩ : ∃ B ∈ 𝓝 x, B ⊆ f ⁻¹' S ∩ Reg 𝐆 𝐗 M ∧ IsCompact B := by
    have h1 : c.target ∩ c.symm ⁻¹' (f ⁻¹' S ∩ Reg 𝐆 𝐗 M) ∈ 𝓝 (c x) := by
      refine inter_mem (c.open_target.mem_nhds (c.map_source hxc)) ((c.continuousAt_symm (c.map_source hxc)).preimage_mem_nhds ?_)
      rw [c.left_inv hxc]
      exact inter_mem hS ((isOpen_reg 𝐆 𝐗 M).mem_nhds hx)
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds h1
    refine ⟨c.symm '' K, ?_, image_subset_iff.2 fun q hq => (hKs hq).2, hKc.image_of_continuousOn (c.continuousOn_symm.mono fun q hq => (hKs hq).1)⟩
    have := c.symm.image_mem_nhds (c.map_source hxc) hK
    rwa [c.left_inv hxc] at this
  have hBr : B ⊆ Reg 𝐆 𝐗 M := fun q hq => (hBS hq).2
  have hfc : Continuous f := hf.continuous
  -- `f x` is not in the image of the boundary
  set F : Set N := f '' (B \ interior B) with hF
  have hFc : IsClosed F := ((hBc.diff isOpen_interior).image hfc).isClosed
  have hxF : f x ∉ F := by
    rintro ⟨q, hq, hqx⟩
    obtain rfl := hinj (hBr hq.1) hx hqx
    exact hq.2 (mem_interior_iff_mem_nhds.2 hBx)
  set V := connectedComponentIn Fᶜ (f x) with hV
  have hVo : IsOpen V := hFc.isOpen_compl.connectedComponentIn
  have hxV : f x ∈ V := mem_connectedComponentIn hxF
  have hVF : V ⊆ Fᶜ := connectedComponentIn_subset _ _
  have hVR : IsPreconnected (V ∩ Reg 𝐆 𝐗 N) := (isPortly_reg 𝐆 𝐗 N).isPreconnected_inter hVo isPreconnected_connectedComponentIn
  have hKc : IsClosed (f '' B) := (hBc.image hfc).isClosed
  have hcov : V ∩ Reg 𝐆 𝐗 N ⊆ interior (f '' B) ∪ (f '' B)ᶜ := by
    rintro q ⟨hqV, hqR⟩
    by_cases hq : q ∈ f '' B
    · left
      obtain ⟨p, hpB, rfl⟩ := hq
      have hpi : p ∈ interior B := by_contra fun h => hVF hqV ⟨p, ⟨hpB, h⟩, rfl⟩
      exact mem_interior_iff_mem_nhds.2 (nhds_le_map_of_mem_regLocus hf (hBr hpB) hqR
        (mem_map.2 (mem_of_superset (mem_interior_iff_mem_nhds.1 hpi) (subset_preimage_image f B))))
    · exact Or.inr hq
  have hsub : V ∩ Reg 𝐆 𝐗 N ⊆ f '' B := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hVR _ _ isOpen_interior hKc.isOpen_compl hcov (by
      rw [← subset_empty_iff]; rintro q ⟨-, h1, h2⟩; exact h2 (interior_subset h1)) with h | h
    · exact h.trans interior_subset
    · exfalso
      obtain ⟨p, ⟨hpB, hpV⟩, hpR⟩ := (IsAEMorphismOf.isPortly_regLocusOf hf).dense.inter_open_nonempty (interior B ∩ f ⁻¹' V)
        (isOpen_interior.inter (hVo.preimage hfc)) ⟨x, mem_interior_iff_mem_nhds.2 hBx, hxV⟩
      have hpR' : p ∈ regLocus 𝐆 𝐗 f := hpR
      rw [hf.regLocus_eq] at hpR'
      exact h ⟨hpV, hpR'.2⟩ ⟨p, interior_subset hpB, rfl⟩
  have hVB : V ⊆ f '' B := fun q hq => hKc.closure_subset_iff.2 hsub (hVo.inter_closure ⟨hq, (isPortly_reg 𝐆 𝐗 N).dense q⟩)
  exact mem_of_superset (hVo.mem_nhds hxV) (hVB.trans (image_subset_iff.2 fun q hq => (hBS hq).1))

/-- The restriction to `reg(M)` of an a.e. morphism that is injective there has its values in `reg(N)`. -/
theorem mapsTo_reg [T2Space N] [LocallyConnectedSpace N] {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (hinj : InjOn f (Reg 𝐆 𝐗 M)) :
    MapsTo f (Reg 𝐆 𝐗 M) (Reg 𝐆 𝐗 N) := by
  haveI : LocallyConnectedSpace (⟨Reg 𝐆 𝐗 M, isOpen_reg 𝐆 𝐗 M⟩ : Opens M) :=
    (BTZType.isEManifold_of_sing_eq_empty (by rw [sing_opensSingular]; exact eq_empty_of_forall_notMem fun x hx => hx x.2) ∅).locallyConnectedSpace
  set R : Opens M := ⟨Reg 𝐆 𝐗 M, isOpen_reg 𝐆 𝐗 M⟩
  have h1 : IsAEMorphism 𝐆 𝐗 (f ∘ (Subtype.val : R → M)) := hf.comp (isAEMorphism_opensSingular_val R)
  have h2 : IsOpenEmbedding (f ∘ (Subtype.val : R → M)) := by
    refine .of_continuous_injective_isOpenMap (hf.continuous.comp continuous_subtype_val) (fun p q h => Subtype.ext (hinj p.2 q.2 h)) ?_
    refine isOpenMap_iff_nhds_le.2 fun p => ?_
    have h3 : map (Subtype.val : R → M) (𝓝 p) = 𝓝 (p : M) := R.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq p
    rw [← map_map, h3]
    exact nhds_le_map_of_mem_reg hf hinj p.2
  intro x hx
  have h3 : (⟨x, hx⟩ : R) ∈ (f ∘ (Subtype.val : R → M)) ⁻¹' Reg 𝐆 𝐗 N := by
    rw [(h1.preimage_reg_sing h2.isLocalHomeomorph).1, reg_opensSingular]; exact hx
  exact h3

/-- An open embedding that is an a.e. morphism keeps the regular part and the singular part. -/
theorem mem_reg_iff_of_isOpenEmbedding {k : M → N} (hk : IsOpenEmbedding k) (hka : IsAEMorphism 𝐆 𝐗 k) (x : M) :
    k x ∈ Reg 𝐆 𝐗 N ↔ x ∈ Reg 𝐆 𝐗 M := Set.ext_iff.1 (hka.preimage_reg_sing hk.isLocalHomeomorph).1 x

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The inclusion of an open set in a larger one is an open embedding. -/
theorem isOpenEmbedding_opensInclusion {W U : Opens M} (h : W ≤ U) : IsOpenEmbedding (fun w : W => (⟨w, h w.2⟩ : U)) :=
  IsOpenEmbedding.of_comp _ U.isOpen.isOpenEmbedding_subtypeVal W.isOpen.isOpenEmbedding_subtypeVal

/-- `btzprop:isom_strong` (l.468) for an a.e. morphism `ψ : 𝒰 → 𝔼_β`, injective on `reg(𝒰)` with values in `reg(𝔼_β)` there: it is a
rotation-translation, on the axis too. -/
theorem exists_isomE_of_injOn_reg {a b : AIdx} (ha : a ≠ twoPi) (P : Opens (EAll a)) (hPc : IsConnected (P : Set (EAll a)))
    (hP : ∃ x ∈ P, x ∉ Reg 𝐆 𝐗 (EAll a)) {ψ : P → EAll b} (hψ : IsAEMorphism 𝐆 𝐗 ψ) (hr : MapsTo ψ (Reg 𝐆 𝐗 P) (Reg 𝐆 𝐗 (EAll b)))
    (hi : InjOn ψ (Reg 𝐆 𝐗 P)) : ∃ h : a = b, ∃ t₀ θ₀ : ℝ, ∀ p : P, ψ p = h ▸ isomE a t₀ θ₀ p := by
  have hRP : IsomStrong.regOpens P ≤ P := fun p hp => hp.1
  have hreg : ∀ p : IsomStrong.regOpens P, (⟨p, hRP p.2⟩ : P) ∈ Reg 𝐆 𝐗 P := fun p => by rw [reg_opensSingular]; exact p.2.2
  have h1 : IsAEMorphism 𝐆 𝐗 (fun p : IsomStrong.regOpens P => (⟨p, hRP p.2⟩ : P)) := isAEMorphism_opensInclusion hRP
  haveI : LocallyConnectedSpace (IsomStrong.regOpens P) := (IsomStrong.regOpens P).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hφa : IsAEMorphism 𝐆 𝐗 (fun p : IsomStrong.regOpens P => ψ ⟨p, hRP p.2⟩) := hψ.comp h1
  have hφE := (IsomStrong.isEMorphism_iff (IsomStrong.reg_regOpens P)).2 ⟨hφa, fun p => hr (hreg p)⟩
  obtain ⟨hab, t₀, θ₀, hiso⟩ := IsomStrong.isom_strong_index ha P hPc hP _ hφE
    fun p q h => Subtype.ext (Subtype.mk.inj (hi (hreg p) (hreg q) h))
  subst hab
  refine ⟨rfl, t₀, θ₀, ?_⟩
  have hd : Dense (Reg 𝐆 𝐗 P) := (isPortly_reg 𝐆 𝐗 P).dense
  refine congrFun (Continuous.ext_on hd hψ.continuous ((isomE a t₀ θ₀).continuous.comp continuous_subtype_val) fun p hp => ?_)
  rw [reg_opensSingular] at hp
  exact hiso ⟨p, p.2, hp⟩

/-- **At a singular point.** Read in the models, `f` is a morphism `reg(𝒰) → 𝔼_β`, `𝒰 ⊆ 𝔼_α`, injective: by `btzprop:isom_strong` (l.468) it is the
restriction of a rotation-translation. -/
theorem nhds_le_map_of_mem_sing [T2Space N] (hM : BTZType.IsEManifold M {α | 0 ≤ α}) (hN : BTZType.IsEManifold N {α | 0 ≤ α}) {f : M → N}
    (hf : IsAEMorphism 𝐆 𝐗 f) (hinj : InjOn f (Reg 𝐆 𝐗 M)) {x : M} (hx : x ∈ Sing 𝐆 𝐗 M) : 𝓝 (f x) ≤ map f (𝓝 x) := by
  haveI := hM.locallyConnectedSpace
  haveI := hN.locallyConnectedSpace
  have hmaps := mapsTo_reg hf hinj
  obtain ⟨a, U, hxU, k, hk, hka⟩ := exists_embedsIn hM x
  obtain ⟨b, V, hxV, j, hj, hja⟩ := exists_embedsIn hN (f x)
  have hksing := BTZType.mem_sing_of_isOpenEmbedding hk hka hxU hx
  have ha : a ≠ twoPi := by
    rintro rfl; exact hksing (by rw [reg_twoPi]; trivial)
  -- the inverse of the chart at `x`
  set K : Opens (EAll a) := ⟨range k, hk.isOpen_range⟩ with hK
  set κ : U ≃ₜ K := hk.isEmbedding.toHomeomorph with hκdef
  have hκ : IsAEMorphism 𝐆 𝐗 (κ : U → K) := isAEMorphism_of_val_comp K hka
  set m : K → M := Subtype.val ∘ κ.symm with hm
  have hma : IsAEMorphism 𝐆 𝐗 m := (isAEMorphism_opensSingular_val U).comp hκ.symm_of_homeomorph
  have hmo : IsOpenEmbedding m := U.isOpen.isOpenEmbedding_subtypeVal.comp κ.symm.isOpenEmbedding
  have hmk : m ⟨k ⟨x, hxU⟩, mem_range_self _⟩ = x := by
    have : (⟨k ⟨x, hxU⟩, mem_range_self _⟩ : K) = κ ⟨x, hxU⟩ := rfl
    rw [this, hm, comp_apply, κ.symm_apply_apply]
  -- a connected open set around the image of `x`, sent in `V`
  set O : Set (EAll a) := Subtype.val '' ((f ∘ m) ⁻¹' (V : Set N)) with hO
  have hOo : IsOpen O := K.isOpen.isOpenMap_subtype_val _ (V.isOpen.preimage (hf.continuous.comp hmo.continuous))
  have hxO : k ⟨x, hxU⟩ ∈ O := ⟨⟨k ⟨x, hxU⟩, mem_range_self _⟩, by rw [mem_preimage, comp_apply, hmk]; exact hxV, rfl⟩
  set P : Opens (EAll a) := ⟨connectedComponentIn O (k ⟨x, hxU⟩), hOo.connectedComponentIn⟩ with hP
  have hPO : (P : Set (EAll a)) ⊆ O := connectedComponentIn_subset _ _
  have hxP : k ⟨x, hxU⟩ ∈ P := mem_connectedComponentIn hxO
  have hPc : IsConnected (P : Set (EAll a)) := isConnected_connectedComponentIn_iff.2 hxO
  have hPK : P ≤ K := fun p hp => by obtain ⟨q, -, rfl⟩ := hPO hp; exact q.2
  have hPV : ∀ p : P, f (m ⟨p, hPK p.2⟩) ∈ V := fun p => by
    obtain ⟨q, hq, hqp⟩ := hPO p.2
    have : (⟨p, hPK p.2⟩ : K) = q := Subtype.ext hqp.symm
    rw [this]; exact hq
  -- `f` read in the models
  haveI : LocallyConnectedSpace P := P.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace V := V.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hmP : IsAEMorphism 𝐆 𝐗 (fun p : P => m ⟨p, hPK p.2⟩) := hma.comp (isAEMorphism_opensInclusion hPK)
  have hmPo : IsOpenEmbedding (fun p : P => m ⟨p, hPK p.2⟩) := hmo.comp (isOpenEmbedding_opensInclusion hPK)
  have hmreg : ∀ p ∈ Reg 𝐆 𝐗 P, m ⟨p, hPK p.2⟩ ∈ Reg 𝐆 𝐗 M := fun p hp =>
    (mem_reg_iff_of_isOpenEmbedding hmPo hmP p).2 hp
  set θ : P → V := fun p => ⟨f (m ⟨p, hPK p.2⟩), hPV p⟩ with hθ
  have h0 : IsAEMorphism 𝐆 𝐗 (f ∘ fun p : P => m ⟨p, hPK p.2⟩) := hf.comp hmP
  have h1 : IsAEMorphism 𝐆 𝐗 θ := isAEMorphism_of_val_comp V h0
  have h1' : IsAEMorphism 𝐆 𝐗 (j ∘ θ) := hja.comp h1
  have hjreg : ∀ q : V, (q : N) ∈ Reg 𝐆 𝐗 N → j q ∈ Reg 𝐆 𝐗 (EAll b) := fun q hq =>
    (mem_reg_iff_of_isOpenEmbedding hj hja q).2 (by rw [reg_opensSingular]; exact hq)
  obtain ⟨hab, t₀, θ₀, hψe⟩ := exists_isomE_of_injOn_reg ha P hPc ⟨_, hxP, hksing⟩ h1'
    (fun p hp => hjreg _ (hmaps (hmreg p hp)))
    fun p hp q hq h => by
      have h2 := Subtype.mk.inj (hj.injective h)
      exact hmPo.injective (hinj (hmreg p hp) (hmreg q hq) h2)
  subst hab
  -- back to `f`
  intro S hS
  rw [mem_map] at hS
  set T : Set (EAll a) := Subtype.val '' (m ⁻¹' (f ⁻¹' S)) ∩ P with hT
  have hTx : T ∈ 𝓝 (k ⟨x, hxU⟩) := by
    refine inter_mem ?_ (P.isOpen.mem_nhds hxP)
    refine K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (x := (⟨k ⟨x, hxU⟩, mem_range_self _⟩ : K)) ?_
    exact hmo.continuous.continuousAt.preimage_mem_nhds (by rw [hmk]; exact hS)
  have h1 : isomE a t₀ θ₀ '' T ∈ 𝓝 (j ⟨f x, hxV⟩) := by
    have h2 := (isomE a t₀ θ₀).isOpenMap.image_mem_nhds hTx
    have h3 : isomE a t₀ θ₀ (k ⟨x, hxU⟩) = j ⟨f x, hxV⟩ := by
      exact (hψe ⟨k ⟨x, hxU⟩, hxP⟩).symm.trans (congrArg j (Subtype.ext (congrArg f hmk)))
    rwa [h3] at h2
  have h4 : Subtype.val '' (j ⁻¹' (isomE a t₀ θ₀ '' T)) ∈ 𝓝 (f x) :=
    V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (x := (⟨f x, hxV⟩ : V)) (hj.continuous.continuousAt.preimage_mem_nhds h1)
  refine mem_of_superset h4 ?_
  rintro _ ⟨q, ⟨p, ⟨⟨r, hr, hrp⟩, hpP⟩, hpq⟩, rfl⟩
  have h6 := congrArg Subtype.val (hj.injective ((hψe ⟨p, hpP⟩).trans hpq))
  have h7 : (⟨p, hPK hpP⟩ : K) = r := Subtype.ext hrp.symm
  have h8 : f (m ⟨p, hPK hpP⟩) = q := h6
  show (q : N) ∈ S
  rw [← h8, h7]; exact hr

/-- **An a.e. morphism of `𝔼_{≥0}`-manifolds that is injective on `reg(M)` is an open embedding**, `M` and `N` Hausdorff: it is injective on the whole
of `M`, a homeomorphism onto its image, and its image is open. -/
theorem isOpenEmbedding_of_injOn_reg [T2Space M] [T2Space N] (hM : BTZType.IsEManifold M {α | 0 ≤ α}) (hN : BTZType.IsEManifold N {α | 0 ≤ α})
    {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (hinj : InjOn f (Reg 𝐆 𝐗 M)) : IsOpenEmbedding f := by
  haveI := hN.locallyConnectedSpace
  have hopen : IsOpenMap f := isOpenMap_iff_nhds_le.2 fun x => by
    by_cases hx : x ∈ Reg 𝐆 𝐗 M
    · exact nhds_le_map_of_mem_reg hf hinj hx
    · exact nhds_le_map_of_mem_sing hM hN hf hinj hx
  refine .of_continuous_injective_isOpenMap hf.continuous (fun x x' h => ?_) hopen
  by_contra hne
  obtain ⟨U, U', hU, hU', hxU, hxU', hd⟩ := t2_separation hne
  have hR := isOpen_reg 𝐆 𝐗 M
  have hRd := (isPortly_reg 𝐆 𝐗 M).dense
  obtain ⟨p, ⟨hpU, hp⟩, hpR⟩ := hRd.inter_open_nonempty (U ∩ f ⁻¹' (f '' U')) (hU.inter ((hopen _ hU').preimage hf.continuous))
    ⟨x, hxU, x', hxU', h.symm⟩
  obtain ⟨p', hp', hpp⟩ := hp
  obtain ⟨q, ⟨hqU, hq⟩, hqR⟩ := hRd.inter_open_nonempty (U' ∩ f ⁻¹' (f '' (U ∩ Reg 𝐆 𝐗 M)))
    (hU'.inter ((hopen _ (hU.inter hR)).preimage hf.continuous)) ⟨p', hp', p, ⟨hpU, hpR⟩, hpp.symm⟩
  obtain ⟨q', ⟨hq', hq'R⟩, hqq⟩ := hq
  obtain rfl := hinj hq'R hqR hqq
  exact Set.disjoint_left.1 hd hq' hqU

/-- **l.1264, for every `𝔼_{≥0}`-manifold**: an a.e. morphism is an embedding if and only if it is injective; its image is then open. -/
theorem isEmbedding_iff_injective [T2Space M] [T2Space N] (hM : BTZType.IsEManifold M {α | 0 ≤ α}) (hN : BTZType.IsEManifold N {α | 0 ≤ α})
    {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) : (IsEmbedding f ↔ Injective f) ∧ (IsOpenEmbedding f ↔ Injective f) :=
  ⟨⟨fun h => h.injective, fun h => (isOpenEmbedding_of_injOn_reg hM hN hf h.injOn).isEmbedding⟩,
    ⟨fun h => h.injective, fun h => isOpenEmbedding_of_injOn_reg hM hN hf h.injOn⟩⟩

end Open

/-! ## 2. Open embeddings and types -/

section Types

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {P : Type w} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P]

/-- An open embedding that is an a.e. morphism keeps the type of each point, both ways. -/
theorem hasType_iff_of_isOpenEmbedding {ι : M → N} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {α : ℝ} {x : M} :
    BTZType.HasType α (ι x) ↔ BTZType.HasType α x := by
  refine ⟨fun h => ?_, EGeZeroBridge.hasType_image hι ho⟩
  obtain ⟨o, hα, e, he, hx⟩ := EGeZeroBridge.hasType_iff_exists_chart.1 h
  haveI : Nonempty M := ⟨x⟩
  have h2 := EGeZeroBridge.isAEChart_of_isOpenEmbedding hι ho (e := ho.toOpenPartialHomeomorph ι) rfl
  exact EGeZeroBridge.hasType_iff_exists_chart.2 ⟨o, hα, _, h2.trans he, by simpa using hx⟩

/-- … and the loci `sing_α`. -/
theorem mem_singType_iff_of_isOpenEmbedding {ι : M → N} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {α : ℝ} {x : M} :
    ι x ∈ singType N α ↔ x ∈ singType M α :=
  and_congr (Set.ext_iff.1 (hι.preimage_reg_sing ho.isLocalHomeomorph).2 x) (hasType_iff_of_isOpenEmbedding hι ho)

/-- An open subset of an `𝔼_A`-manifold is one. -/
theorem isEManifold_opens {A : Set ℝ} (hM : BTZType.IsEManifold M A) (W : Opens M) : BTZType.IsEManifold W A := by
  intro x hx
  rw [sing_opensSingular] at hx
  obtain ⟨α, hα, h⟩ := hM _ hx
  exact ⟨α, hα, (hasType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal).1 h⟩

/-- An a.e. morphism with its values in the image of an open embedding that is an a.e. morphism factors through it. -/
theorem exists_factor [LocallyConnectedSpace P] {h : N → M} (ho : IsOpenEmbedding h) (ha : IsAEMorphism 𝐆 𝐗 h) {k : P → M}
    (hk : IsAEMorphism 𝐆 𝐗 k) (hr : range k ⊆ range h) : ∃ g : P → N, IsAEMorphism 𝐆 𝐗 g ∧ h ∘ g = k := by
  set K : Opens M := ⟨range h, ho.isOpen_range⟩
  set κ : N ≃ₜ K := ho.isEmbedding.toHomeomorph
  have hκ : IsAEMorphism 𝐆 𝐗 (κ : N → K) := isAEMorphism_of_val_comp K ha
  set k' : P → K := fun p => ⟨k p, hr (mem_range_self p)⟩
  have hk' : IsAEMorphism 𝐆 𝐗 k' := isAEMorphism_of_val_comp K hk
  refine ⟨κ.symm ∘ k', hκ.symm_of_homeomorph.comp hk', funext fun p => ?_⟩
  exact congrArg Subtype.val (κ.apply_symm_apply (k' p))

end Types

/-! ## 3. `𝔼_{≥0}`-manifolds, BTZ-embeddings, BTZ-extensions (l.323) -/

/-- **An `𝔼_{≥0}`-manifold** (l.261, l.273): a second countable Hausdorff space with a singular `𝕄`-structure, each singular point having a type
`α ≥ 0`. Not asked connected, nor globally hyperbolic. -/
structure EGeZeroMfd where
  /-- The carrier. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [sc : SecondCountableTopology carrier]
  [str : SingularGXStructure 𝐆 𝐗 carrier]
  isEManifold : BTZType.IsEManifold carrier {α | 0 ≤ α}

attribute [instance] EGeZeroMfd.top EGeZeroMfd.t2 EGeZeroMfd.sc EGeZeroMfd.str

/-- The carrier. -/
instance : CoeSort EGeZeroMfd.{u} (Type u) := ⟨EGeZeroMfd.carrier⟩

/-- An `𝔼_{≥0}`-manifold is locally connected. -/
instance (M : EGeZeroMfd.{u}) : LocallyConnectedSpace M := M.isEManifold.locallyConnectedSpace

/-- **A BTZ-embedding** `ι : M → N` (l.325–327), as printed: an embedding, that is an a.e. `𝕄`-morphism, the complement of the image containing only
singular points of type `𝔼₀`. Nothing is asked of causality. « Embedding » is a homeomorphism onto the image; that the image is open is a theorem
(`IsBTZEmbedding.isOpenEmbedding`). -/
structure IsBTZEmbedding {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N]
    [SingularGXStructure 𝐆 𝐗 N] (ι : M → N) : Prop where
  isEmbedding : IsEmbedding ι
  isAEMorphism : IsAEMorphism 𝐆 𝐗 ι
  compl_range_subset : (range ι)ᶜ ⊆ singType N 0

/-- **A BTZ-extension** of `M` (l.325): an `𝔼_{≥0}`-manifold `N` with a BTZ-embedding `M → N`. -/
structure BTZExtension (M : EGeZeroMfd.{u}) where
  /-- The extension. -/
  N : EGeZeroMfd.{v}
  /-- The BTZ-embedding. -/
  ι : M → N
  isBTZ : IsBTZEmbedding ι

section Embedding

variable {M : EGeZeroMfd.{u}} {N : EGeZeroMfd.{v}} {P : EGeZeroMfd.{w}} {ι : M → N}

/-- **l.1264**: in the definition, « embedding » can be replaced by « injective map ». -/
theorem isBTZEmbedding_iff_injective : IsBTZEmbedding ι ↔ Injective ι ∧ IsAEMorphism 𝐆 𝐗 ι ∧ (range ι)ᶜ ⊆ singType N 0 :=
  ⟨fun h => ⟨h.1.injective, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ => ⟨(isEmbedding_iff_injective M.isEManifold N.isEManifold h2).1.2 h1, h2, h3⟩⟩

/-- … or by « embedding as an open subset ». -/
theorem isBTZEmbedding_iff_isOpenEmbedding : IsBTZEmbedding ι ↔ IsOpenEmbedding ι ∧ IsAEMorphism 𝐆 𝐗 ι ∧ (range ι)ᶜ ⊆ singType N 0 :=
  ⟨fun h => ⟨(isEmbedding_iff_injective M.isEManifold N.isEManifold h.2).2.2 h.1.injective, h.2, h.3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1.isEmbedding, h2, h3⟩⟩

namespace IsBTZEmbedding

/-- The image of a BTZ-embedding is open, and `M` is homeomorphic to it. -/
theorem isOpenEmbedding (h : IsBTZEmbedding ι) : IsOpenEmbedding ι := (isBTZEmbedding_iff_isOpenEmbedding.1 h).1

/-- A BTZ-embedding is injective. -/
theorem injective (h : IsBTZEmbedding ι) : Injective ι := h.1.injective

/-- A BTZ-embedding is continuous. -/
theorem continuous (h : IsBTZEmbedding ι) : Continuous ι := h.1.continuous

/-- The image contains the regular part. -/
theorem reg_subset_range (h : IsBTZEmbedding ι) : Reg 𝐆 𝐗 N ⊆ range ι := fun _ hx => by_contra fun hn => (h.3 hn).1 hx

/-- The image is open, dense, and cuts no connected open set. -/
theorem isPortly_range (h : IsBTZEmbedding ι) : IsPortly (range ι) :=
  (isPortly_reg 𝐆 𝐗 N).mono h.reg_subset_range h.isOpenEmbedding.isOpen_range

/-- The image is dense (l.1354). -/
theorem dense_range (h : IsBTZEmbedding ι) : Dense (range ι) := h.isPortly_range.dense

/-- A BTZ-extension of `M` is connected if and only if `M` is. -/
theorem connectedSpace_iff (h : IsBTZEmbedding ι) : ConnectedSpace N ↔ ConnectedSpace M := by
  constructor
  · intro hN
    have h1 : IsConnected (range ι) := h.isPortly_range.isConnected
    haveI := isConnected_iff_connectedSpace.1 h1
    exact h.1.toHomeomorph.symm.surjective.connectedSpace h.1.toHomeomorph.symm.continuous
  · intro hM
    exact connectedSpace_iff_univ.2 (h.dense_range.closure_eq ▸ (isConnected_range h.continuous).closure)

/-- A BTZ-embedding keeps the type of each singular point, massive or BTZ. -/
theorem mem_singType_iff (h : IsBTZEmbedding ι) {α : ℝ} {x : M} : ι x ∈ singType N α ↔ x ∈ singType M α :=
  mem_singType_iff_of_isOpenEmbedding h.2 h.isOpenEmbedding

/-- A BTZ-embedding keeps the regular part. -/
theorem mem_reg_iff (h : IsBTZEmbedding ι) {x : M} : ι x ∈ Reg 𝐆 𝐗 N ↔ x ∈ Reg 𝐆 𝐗 M := mem_reg_iff_of_isOpenEmbedding h.isOpenEmbedding h.2 x

/-- `N` has no other massive points than those of `M`. -/
theorem singType_eq_image (h : IsBTZEmbedding ι) {α : ℝ} (hα : α ≠ 0) : singType N α = ι '' singType M α := by
  ext y
  constructor
  · intro hy
    by_cases hr : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hr
      exact ⟨x, h.mem_singType_iff.1 hy, rfl⟩
    · exact absurd (hy.2.unique hy.1 (h.3 hr).2) hα
  · rintro ⟨x, hx, rfl⟩; exact h.mem_singType_iff.2 hx

/-- Two continuous maps in a Hausdorff space that agree on the image of a BTZ-embedding are equal (l.1352, « unique since it continuous and equal
to […] on `reg(M)` which is dense »). -/
theorem ext (h : IsBTZEmbedding ι) {Q : Type*} [TopologicalSpace Q] [T2Space Q] {f g : N → Q} (hf : Continuous f) (hg : Continuous g)
    (hfg : f ∘ ι = g ∘ ι) : f = g :=
  Continuous.ext_on h.dense_range hf hg (by rintro _ ⟨x, rfl⟩; exact congrFun hfg x)

/-- **BTZ-embeddings compose.** -/
theorem comp {κ : N → P} (hκ : IsBTZEmbedding κ) (hι : IsBTZEmbedding ι) : IsBTZEmbedding (κ ∘ ι) := by
  refine ⟨hκ.1.comp hι.1, hκ.2.comp hι.2, fun y hy => ?_⟩
  by_cases hyκ : y ∈ range κ
  · obtain ⟨x, rfl⟩ := hyκ
    exact hκ.mem_singType_iff.2 (hι.3 fun ⟨w, hw⟩ => hy ⟨w, congrArg κ hw⟩)
  · exact hκ.3 hyκ

/-- If `κ ∘ ι` and `κ` are BTZ-embeddings, `ι` an a.e. morphism, then `ι` is one. -/
theorem of_comp {κ : N → P} (hκ : IsBTZEmbedding κ) (hι : IsAEMorphism 𝐆 𝐗 ι) (h : IsBTZEmbedding (κ ∘ ι)) : IsBTZEmbedding ι :=
  isBTZEmbedding_iff_injective.2 ⟨h.injective.of_comp, hι, fun _ hy => hκ.mem_singType_iff.1 (h.3 fun ⟨x, hx⟩ => hy ⟨x, hκ.injective hx⟩)⟩

end IsBTZEmbedding

/-- The identity is a BTZ-embedding. -/
theorem isBTZEmbedding_id : IsBTZEmbedding (id : M → M) :=
  ⟨.id, isAEMorphism_id, by rw [range_id, compl_univ]; exact empty_subset _⟩

/-- A bijective a.e. morphism of `𝔼_{≥0}`-manifolds is a BTZ-embedding. -/
theorem isBTZEmbedding_of_bijective {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (hb : Bijective f) : IsBTZEmbedding f :=
  isBTZEmbedding_iff_injective.2 ⟨hb.1, hf, by rw [hb.2.range_eq, compl_univ]; exact empty_subset _⟩

/-- **A bijective a.e. morphism of `𝔼_{≥0}`-manifolds is an isomorphism**: its inverse is an a.e. morphism. -/
theorem exists_inverse {f : M → N} (hf : IsAEMorphism 𝐆 𝐗 f) (hb : Bijective f) :
    ∃ g : N → M, IsAEMorphism 𝐆 𝐗 g ∧ Bijective g ∧ g ∘ f = id ∧ f ∘ g = id := by
  set φ : M ≃ₜ N := (isBTZEmbedding_of_bijective hf hb).1.toHomeomorphOfSurjective hb.2
  have hφ : IsAEMorphism 𝐆 𝐗 φ := hf
  exact ⟨φ.symm, hφ.symm_of_homeomorph, φ.symm.bijective, funext φ.symm_apply_apply, funext φ.apply_symm_apply⟩

/-- An open subset of an `𝔼_{≥0}`-manifold, with the induced structure. -/
@[reducible] noncomputable def EGeZeroMfd.opens (M : EGeZeroMfd.{u}) (W : Opens M) : EGeZeroMfd.{u} := ⟨W, isEManifold_opens M.isEManifold W⟩

/-- **The inclusion of an open set** is a BTZ-embedding if and only if what is left out is made of BTZ points. -/
theorem isBTZEmbedding_val_iff (W : Opens M) : IsBTZEmbedding (Subtype.val : M.opens W → M) ↔ (W : Set M)ᶜ ⊆ singType M 0 :=
  ⟨fun h => by have := h.3; rwa [Subtype.range_coe] at this,
    fun h => ⟨.subtypeVal, isAEMorphism_opensSingular_val W, by rw [Subtype.range_coe]; exact h⟩⟩

/-- `reg_{>0}(M)`, the complement of the BTZ points: the regular points and the massive ones. -/
def regPos (M : EGeZeroMfd.{u}) : Opens M := ⟨(singType M 0)ᶜ, (isClosed_singType (M := M) M.isEManifold 0).isOpen_compl⟩

/-- Each `𝔼_{≥0}`-manifold is a BTZ-extension of `reg_{>0}(M)`, the smallest open set of which it is one. -/
theorem isBTZEmbedding_regPos : IsBTZEmbedding (Subtype.val : M.opens (regPos M) → M) :=
  (isBTZEmbedding_val_iff _).2 (by show (singType M 0)ᶜᶜ ⊆ _; rw [compl_compl])

/-- The trivial extension. -/
noncomputable def BTZExtension.refl (M : EGeZeroMfd.{u}) : BTZExtension.{u, u} M := ⟨M, id, isBTZEmbedding_id⟩

end Embedding

/-! ## 4. Common sub-BTZ-extensions (l.1302–1338) -/

section Sub

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- **A common sub-BTZ-extension** to `M₁` and `M₂` (l.1305), for `i : M₀ → M₁`, `j : M₀ → M₂` two BTZ-extensions of `M₀`: a BTZ-extension `M₀ → M`
with two BTZ-embeddings `a : M → M₁`, `b : M → M₂`, the diagram being commutative. -/
structure CommonSub (E₁ : BTZExtension.{u, v} M₀) (E₂ : BTZExtension.{u, w} M₀) where
  /-- The BTZ-extension `M₀ → M`. -/
  E : BTZExtension.{u, y} M₀
  /-- `M → M₁`. -/
  a : E.N → E₁.N
  /-- `M → M₂`. -/
  b : E.N → E₂.N
  ha : IsBTZEmbedding a
  hb : IsBTZEmbedding b
  comm₁ : a ∘ E.ι = E₁.ι
  comm₂ : b ∘ E.ι = E₂.ι

namespace CommonSub

/-- **A morphism of common sub-BTZ-extensions** (l.1321): an `𝔼_{≥0}`-morphism, that is an a.e. `𝕄`-morphism, `φ : M → M'`, the diagram over `M₁` and
`M₂` being commutative. Nothing is asked of `M₀` nor of injectivity: both are consequences. -/
def IsMorphism (X : CommonSub.{u, v, w, y} E₁ E₂) (Y : CommonSub.{u, v, w, z} E₁ E₂) (φ : X.E.N → Y.E.N) : Prop :=
  IsAEMorphism 𝐆 𝐗 φ ∧ Y.a ∘ φ = X.a ∧ Y.b ∘ φ = X.b

/-- **Equivalent** common sub-BTZ-extensions (l.1330): there is a bijective morphism. -/
def Equivalent (X : CommonSub.{u, v, w, y} E₁ E₂) (Y : CommonSub.{u, v, w, z} E₁ E₂) : Prop :=
  ∃ φ : X.E.N → Y.E.N, X.IsMorphism Y φ ∧ Bijective φ

/-- **A maximal common sub-BTZ-extension** (l.1336): for every common sub-BTZ-extension `M'` there is an injective morphism from `M'` to `M`. The
carriers of the `M'` are in one universe `z`; with that of `M₁`, `z = v`, the property holds for every other one (`IsMaximal.of_universe`). -/
def IsMaximal (X : CommonSub.{u, v, w, y} E₁ E₂) : Prop :=
  ∀ Y : CommonSub.{u, v, w, z} E₁ E₂, ∃ φ : Y.E.N → X.E.N, Y.IsMorphism X φ ∧ Injective φ

variable {X : CommonSub.{u, v, w, y} E₁ E₂} {Y : CommonSub.{u, v, w, z} E₁ E₂}

/-- The identity is a morphism. -/
theorem isMorphism_id (X : CommonSub.{u, v, w, y} E₁ E₂) : X.IsMorphism X id := ⟨isAEMorphism_id, rfl, rfl⟩

/-- Morphisms compose. -/
theorem IsMorphism.comp {Z : CommonSub E₁ E₂} {φ : X.E.N → Y.E.N} {ψ : Y.E.N → Z.E.N} (hψ : Y.IsMorphism Z ψ) (hφ : X.IsMorphism Y φ) :
    X.IsMorphism Z (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, by rw [← comp_assoc, hψ.2.1, hφ.2.1], by rw [← comp_assoc, hψ.2.2, hφ.2.2]⟩

/-- **A morphism of common sub-extensions is a BTZ-embedding**; so it is injective, and its image is open and dense. -/
theorem IsMorphism.isBTZEmbedding {φ : X.E.N → Y.E.N} (h : X.IsMorphism Y φ) : IsBTZEmbedding φ :=
  Y.ha.of_comp h.1 (by rw [h.2.1]; exact X.ha)

/-- It commutes with the embeddings of `M₀`. -/
theorem IsMorphism.comp_ι {φ : X.E.N → Y.E.N} (h : X.IsMorphism Y φ) : φ ∘ X.E.ι = Y.E.ι :=
  funext fun x => Y.ha.injective (by
    have h0 := congrFun h.2.1 (X.E.ι x)
    have h1 := congrFun X.comm₁ x
    have h2 := congrFun Y.comm₁ x
    simp only [comp_apply] at h0 h1 h2 ⊢
    rw [h0, h1, h2])

/-- **There is at most one morphism** from a common sub-extension to another. -/
theorem IsMorphism.unique {φ ψ : X.E.N → Y.E.N} (hφ : X.IsMorphism Y φ) (hψ : X.IsMorphism Y ψ) : φ = ψ :=
  funext fun x => Y.ha.injective ((congrFun hφ.2.1 x).trans (congrFun hψ.2.1 x).symm)

/-- « Equivalent » is reflexive. -/
theorem Equivalent.refl (X : CommonSub.{u, v, w, y} E₁ E₂) : X.Equivalent X := ⟨id, X.isMorphism_id, bijective_id⟩

/-- **« Equivalent » is symmetric**: the inverse of a bijective morphism is a morphism. -/
theorem Equivalent.symm (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨ψ, hψ, hψb, -, h2⟩ := exists_inverse hφ.1 hb
  exact ⟨ψ, ⟨hψ, by rw [← hφ.2.1, comp_assoc, h2, comp_id], by rw [← hφ.2.2, comp_assoc, h2, comp_id]⟩, hψb⟩

/-- « Equivalent » is transitive. -/
theorem Equivalent.trans {Z : CommonSub E₁ E₂} (h : X.Equivalent Y) (h' : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨ψ, hψ, hb'⟩ := h'
  exact ⟨ψ ∘ φ, hψ.comp hφ, hb'.comp hb⟩

/-- « Injective » can be left out of the definition of « maximal ». -/
theorem isMaximal_iff : IsMaximal.{u, v, w, y, z} X ↔ ∀ Y : CommonSub.{u, v, w, z} E₁ E₂, ∃ φ : Y.E.N → X.E.N, Y.IsMorphism X φ :=
  ⟨fun h Y => (h Y).imp fun _ hφ => hφ.1, fun h Y => (h Y).imp fun _ hφ => ⟨hφ, hφ.isBTZEmbedding.injective⟩⟩

/-- Morphisms in the two directions are inverse to each other. -/
theorem IsMorphism.bijective_of_isMorphism {φ : X.E.N → Y.E.N} {ψ : Y.E.N → X.E.N} (hφ : X.IsMorphism Y φ) (hψ : Y.IsMorphism X ψ) :
    Bijective φ :=
  ⟨hφ.isBTZEmbedding.injective, fun q => ⟨ψ q, congrFun ((hφ.comp hψ).unique Y.isMorphism_id) q⟩⟩

/-- **Two maximal common sub-BTZ-extensions are equivalent.** -/
theorem IsMaximal.equivalent (hX : IsMaximal.{u, v, w, y, z} X) (hY : IsMaximal.{u, v, w, z, y} Y) : X.Equivalent Y := by
  obtain ⟨φ, hφ, -⟩ := hY X
  obtain ⟨ψ, hψ, -⟩ := hX Y
  exact ⟨φ, hφ, hφ.bijective_of_isMorphism hψ⟩

/-- **Maximal in the sense of the order**: a morphism from a maximal common sub-extension is bijective. -/
theorem IsMaximal.bijective (hX : IsMaximal.{u, v, w, y, z} X) {φ : X.E.N → Y.E.N} (hφ : X.IsMorphism Y φ) : Bijective φ := by
  obtain ⟨ψ, hψ, -⟩ := hX Y
  exact hφ.bijective_of_isMorphism hψ

/-- Conversely, once there is one that is maximal, the two senses are the same. -/
theorem IsMaximal.of_bijective (hY : IsMaximal.{u, v, w, z, y} Y) (hY' : IsMaximal.{u, v, w, z, z} Y)
    (hX : ∀ φ : X.E.N → Y.E.N, X.IsMorphism Y φ → Bijective φ) : IsMaximal.{u, v, w, y, z} X := by
  obtain ⟨φ, hφ, -⟩ := hY X
  obtain ⟨ψ, hψ, -⟩ := Equivalent.symm ⟨φ, hφ, hX φ hφ⟩
  exact isMaximal_iff.2 fun Z => (hY' Z).elim fun θ hθ => ⟨ψ ∘ θ, hψ.comp hθ.1⟩

/-- **Each common sub-extension is equivalent to one that is an open subset of `M₁`**: the image of `a`, with the inclusion in `M₁`. -/
theorem exists_opens (Y : CommonSub.{u, v, w, z} E₁ E₂) : ∃ X : CommonSub.{u, v, w, v} E₁ E₂,
    X.E.N = E₁.N.opens ⟨range Y.a, Y.ha.isOpenEmbedding.isOpen_range⟩ ∧ Y.Equivalent X := by
  set W : Opens E₁.N := ⟨range Y.a, Y.ha.isOpenEmbedding.isOpen_range⟩ with hW
  have hWc : (W : Set E₁.N)ᶜ ⊆ singType E₁.N 0 := Y.ha.3
  have hv : IsBTZEmbedding (Subtype.val : E₁.N.opens W → E₁.N) := (isBTZEmbedding_val_iff W).2 hWc
  obtain ⟨g, hg, hgv⟩ := exists_factor (N := E₁.N.opens W) (h := Subtype.val) hv.isOpenEmbedding hv.2 Y.ha.2
    (by rw [Subtype.range_coe]; exact subset_rfl)
  have hgi : Bijective g := by
    have h0 : Injective (Subtype.val ∘ g) := by rw [hgv]; exact Y.ha.injective
    refine ⟨h0.of_comp, fun x => ?_⟩
    obtain ⟨q, hq⟩ := x.2
    exact ⟨q, Subtype.ext ((congrFun hgv q).trans hq)⟩
  obtain ⟨g', hg', hgb', h1, h2⟩ := exists_inverse (N := E₁.N.opens W) hg hgi
  refine ⟨⟨⟨E₁.N.opens W, g ∘ Y.E.ι, (isBTZEmbedding_of_bijective hg hgi).comp Y.E.isBTZ⟩, Subtype.val, Y.b ∘ g', hv,
    Y.hb.comp (isBTZEmbedding_of_bijective hg' hgb'), ?_, ?_⟩, rfl, g, ⟨hg, hgv, ?_⟩, hgi⟩
  · rw [← comp_assoc, hgv, Y.comm₁]
  · rw [comp_assoc, ← comp_assoc g', h1, id_comp, Y.comm₂]
  · rw [comp_assoc, h1, comp_id]

/-- **The universe of `M₁` is enough**: if `X` is maximal among the common sub-extensions with carrier in the universe of `M₁`, it is among all. -/
theorem IsMaximal.of_universe (hX : IsMaximal.{u, v, w, y, v} X) : IsMaximal.{u, v, w, y, z} X :=
  isMaximal_iff.2 fun Y => by
    obtain ⟨Z, -, φ, hφ, -⟩ := Y.exists_opens
    obtain ⟨ψ, hψ, -⟩ := hX Z
    exact ⟨ψ ∘ φ, hψ.comp hφ⟩

variable (E₁ E₂) in
/-- `M₀` itself is a common sub-BTZ-extension. -/
noncomputable def base : CommonSub.{u, v, w, u} E₁ E₂ := ⟨.refl M₀, E₁.ι, E₂.ι, E₁.isBTZ, E₂.isBTZ, rfl, rfl⟩

/-- `M₀` is the smallest one: it has a morphism to each. -/
theorem isMorphism_base (X : CommonSub.{u, v, w, y} E₁ E₂) : (base E₁ E₂).IsMorphism X X.E.ι := ⟨X.E.isBTZ.2, X.comm₁, X.comm₂⟩

end CommonSub

end Sub

/-! ## 5. Common over-BTZ-extensions (l.1381–1412) -/

section Over

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- **A common over-BTZ-extension** to `M₁` and `M₂` (l.1384): an `𝔼_{≥0}`-manifold `M` with BTZ-embeddings `a : M₁ → M`, `b : M₂ → M`, the diagram
being commutative, `a ∘ i = b ∘ j`. -/
structure CommonOver (E₁ : BTZExtension.{u, v} M₀) (E₂ : BTZExtension.{u, w} M₀) where
  /-- The manifold `M`. -/
  N : EGeZeroMfd.{y}
  /-- `M₁ → M`. -/
  a : E₁.N → N
  /-- `M₂ → M`. -/
  b : E₂.N → N
  ha : IsBTZEmbedding a
  hb : IsBTZEmbedding b
  comm : a ∘ E₁.ι = b ∘ E₂.ι

namespace CommonOver

/-- **A morphism of common over-BTZ-extensions** (l.1401): an `𝔼_{≥0}`-morphism `φ : M → M'`, the diagram under `M₁` and `M₂` being commutative. As
printed, `φ` is not asked to be injective; it is (`IsMorphism.isBTZEmbedding`). -/
def IsMorphism (X : CommonOver.{u, v, w, y} E₁ E₂) (Y : CommonOver.{u, v, w, z} E₁ E₂) (φ : X.N → Y.N) : Prop :=
  IsAEMorphism 𝐆 𝐗 φ ∧ φ ∘ X.a = Y.a ∧ φ ∘ X.b = Y.b

/-- **Equivalent** common over-BTZ-extensions (l.1411): there is a bijective morphism. -/
def Equivalent (X : CommonOver.{u, v, w, y} E₁ E₂) (Y : CommonOver.{u, v, w, z} E₁ E₂) : Prop :=
  ∃ φ : X.N → Y.N, X.IsMorphism Y φ ∧ Bijective φ

variable {X : CommonOver.{u, v, w, y} E₁ E₂} {Y : CommonOver.{u, v, w, z} E₁ E₂}

/-- The common over-extension is a BTZ-extension of `M₀`. -/
def toExtension (X : CommonOver.{u, v, w, y} E₁ E₂) : BTZExtension.{u, y} M₀ := ⟨X.N, X.a ∘ E₁.ι, X.ha.comp E₁.isBTZ⟩

/-- The identity is a morphism. -/
theorem isMorphism_id (X : CommonOver.{u, v, w, y} E₁ E₂) : X.IsMorphism X id := ⟨isAEMorphism_id, rfl, rfl⟩

/-- Morphisms compose. -/
theorem IsMorphism.comp {Z : CommonOver E₁ E₂} {φ : X.N → Y.N} {ψ : Y.N → Z.N} (hψ : Y.IsMorphism Z ψ) (hφ : X.IsMorphism Y φ) :
    X.IsMorphism Z (ψ ∘ φ) :=
  ⟨hψ.1.comp hφ.1, by rw [comp_assoc, hφ.2.1, hψ.2.1], by rw [comp_assoc, hφ.2.2, hψ.2.2]⟩

/-- **There is at most one morphism**: it is determined on the dense image of `M₁`. -/
theorem IsMorphism.unique {φ ψ : X.N → Y.N} (hφ : X.IsMorphism Y φ) (hψ : X.IsMorphism Y ψ) : φ = ψ :=
  X.ha.ext hφ.1.continuous hψ.1.continuous (hφ.2.1.trans hψ.2.1.symm)

/-- **A morphism of common over-extensions is a BTZ-embedding**, so it is injective: it is injective on the image of `M₁`, which contains `reg(M)`, and
`isOpenEmbedding_of_injOn_reg` gives the rest. -/
theorem IsMorphism.isBTZEmbedding {φ : X.N → Y.N} (h : X.IsMorphism Y φ) : IsBTZEmbedding φ := by
  refine isBTZEmbedding_iff_isOpenEmbedding.2 ⟨isOpenEmbedding_of_injOn_reg X.N.isEManifold Y.N.isEManifold h.1 fun p hp q hq hpq => ?_, h.1,
    (compl_subset_compl.2 ?_).trans Y.ha.3⟩
  · obtain ⟨s, rfl⟩ := X.ha.reg_subset_range hp
    obtain ⟨t, rfl⟩ := X.ha.reg_subset_range hq
    exact congrArg X.a (Y.ha.injective ((congrFun h.2.1 s).symm.trans (hpq.trans (congrFun h.2.1 t))))
  · rw [← h.2.1]; exact range_comp_subset_range _ _

/-- « Equivalent » is reflexive. -/
theorem Equivalent.refl (X : CommonOver.{u, v, w, y} E₁ E₂) : X.Equivalent X := ⟨id, X.isMorphism_id, bijective_id⟩

/-- **« Equivalent » is symmetric.** -/
theorem Equivalent.symm (h : X.Equivalent Y) : Y.Equivalent X := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨ψ, hψ, hψb, h1, -⟩ := exists_inverse hφ.1 hb
  exact ⟨ψ, ⟨hψ, by rw [← hφ.2.1, ← comp_assoc, h1, id_comp], by rw [← hφ.2.2, ← comp_assoc, h1, id_comp]⟩, hψb⟩

/-- « Equivalent » is transitive. -/
theorem Equivalent.trans {Z : CommonOver E₁ E₂} (h : X.Equivalent Y) (h' : Y.Equivalent Z) : X.Equivalent Z := by
  obtain ⟨φ, hφ, hb⟩ := h
  obtain ⟨ψ, hψ, hb'⟩ := h'
  exact ⟨ψ ∘ φ, hψ.comp hφ, hb'.comp hb⟩

/-- Morphisms in the two directions: the two common over-extensions are equivalent. -/
theorem IsMorphism.bijective_of_isMorphism {φ : X.N → Y.N} {ψ : Y.N → X.N} (hφ : X.IsMorphism Y φ) (hψ : Y.IsMorphism X ψ) : Bijective φ :=
  ⟨hφ.isBTZEmbedding.injective, fun q => ⟨ψ q, congrFun ((hφ.comp hψ).unique Y.isMorphism_id) q⟩⟩

/-- A common sub-extension and a common over-extension: the square `M → M₁, M₂ → M'` is commutative. -/
theorem comp_eq (Z : CommonOver.{u, v, w, y} E₁ E₂) (X : CommonSub.{u, v, w, z} E₁ E₂) : Z.a ∘ X.a = Z.b ∘ X.b := by
  refine X.E.isBTZ.ext (Z.ha.continuous.comp X.ha.continuous) (Z.hb.continuous.comp X.hb.continuous) ?_
  rw [comp_assoc, comp_assoc, X.comm₁, X.comm₂, Z.comm]

/-- **The intersection in a common over-extension is a maximal common sub-extension**: if `M₁` and `M₂` have a common over-BTZ-extension `M`, then
`a⁻¹(b(M₂)) ⊆ M₁` is a common sub-BTZ-extension, and it is maximal. No global hyperbolicity. -/
theorem exists_isMaximal (Z : CommonOver.{u, v, w, y} E₁ E₂) : ∃ X : CommonSub.{u, v, w, v} E₁ E₂, CommonSub.IsMaximal.{u, v, w, v, z} X ∧
    range X.a = Z.a ⁻¹' range Z.b := by
  set W : Opens E₁.N := ⟨Z.a ⁻¹' range Z.b, Z.hb.isOpenEmbedding.isOpen_range.preimage Z.ha.continuous⟩ with hW
  have hWc : (W : Set E₁.N)ᶜ ⊆ singType E₁.N 0 := fun x hx => Z.ha.mem_singType_iff.1 (Z.hb.3 hx)
  have hv : IsBTZEmbedding (Subtype.val : E₁.N.opens W → E₁.N) := (isBTZEmbedding_val_iff W).2 hWc
  obtain ⟨c, hc, hcv⟩ := exists_factor (P := W) Z.hb.isOpenEmbedding Z.hb.2 (Z.ha.2.comp hv.2) (by rintro _ ⟨x, rfl⟩; exact x.2)
  have hcv' : ∀ x : W, Z.b (c x) = Z.a x := congrFun hcv
  have h0 : Injective (Z.b ∘ c) := by rw [hcv]; exact Z.ha.injective.comp Subtype.val_injective
  have hcb : IsBTZEmbedding (M := E₁.N.opens W) c := by
    refine (isBTZEmbedding_iff_injective (M := E₁.N.opens W)).2 ⟨h0.of_comp, hc, fun q hq => ?_⟩
    refine Z.hb.mem_singType_iff.1 (Z.ha.3 ?_)
    rintro ⟨x, hx⟩
    exact hq ⟨⟨x, q, hx.symm⟩, Z.hb.injective ((hcv' _).trans hx)⟩
  have hιW : ∀ x, E₁.ι x ∈ W := fun x => ⟨E₂.ι x, (congrFun Z.comm x).symm⟩
  set i : M₀ → E₁.N.opens W := fun x => ⟨E₁.ι x, hιW x⟩
  have hia : IsAEMorphism 𝐆 𝐗 i := isAEMorphism_of_val_comp W E₁.isBTZ.2
  have hi : IsBTZEmbedding i := IsBTZEmbedding.of_comp (κ := Subtype.val) hv hia E₁.isBTZ
  refine ⟨⟨⟨E₁.N.opens W, i, hi⟩, Subtype.val, c, hv, hcb, rfl, funext fun x => Z.hb.injective ?_⟩, CommonSub.isMaximal_iff.2 fun Y => ?_,
    Subtype.range_coe⟩
  · exact (hcv' _).trans (congrFun Z.comm x)
  · have h1 := Z.comp_eq Y
    have h2 : ∀ q, Y.a q ∈ W := fun q => ⟨Y.b q, (congrFun h1 q).symm⟩
    exact ⟨fun q => ⟨Y.a q, h2 q⟩, isAEMorphism_of_val_comp W Y.ha.2, rfl, funext fun q => Z.hb.injective ((hcv' _).trans (congrFun h1 q))⟩

end CommonOver

end Over

/-! ## 6. With global hyperbolicity: the words of `GX.EGeZeroBridge` -/

section Bridge

/-- A spacetime of `GX.EGeZeroBridge`, without its causality, is an `𝔼_{≥0}`-manifold. -/
@[reducible] noncomputable def EGeZeroMfd.ofSpacetime {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
    (h : EGeZeroBridge.IsSpacetime C) : EGeZeroMfd.{u} :=
  { carrier := M, t2 := h.t2, sc := h.secondCountable, isEManifold := h.isEManifold }

/-- **Each `𝔼_{≥0}`-manifold has exactly one causality that makes it a spacetime of `GX.EGeZeroBridge`**: « globally hyperbolic » is a property of the
manifold, and there is no choice in it. -/
theorem EGeZeroMfd.existsUnique_isSpacetime (M : EGeZeroMfd.{u}) : ∃! C : Causal.Causality M, EGeZeroBridge.IsSpacetime C := by
  obtain ⟨C, hC, h⟩ := EGeZeroBridge.existsUnique_isNatural M.isEManifold
  exact ⟨C, ⟨M.t2, M.sc, M.isEManifold, hC.1, hC.2⟩, fun D hD => h D ⟨hD.4, hD.5⟩⟩

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N}

/-- **`GX.EGeZeroBridge.IsBTZEmbedding` is the printed BTZ-embedding between globally hyperbolic manifolds.** -/
theorem bridge_isBTZEmbedding_iff (hC : EGeZeroBridge.IsSpacetime C) (hD : EGeZeroBridge.IsSpacetime D) {φ : M → N} :
    EGeZeroBridge.IsBTZEmbedding C D φ ↔ C.GloballyHyperbolic ∧ D.GloballyHyperbolic ∧ IsBTZEmbedding φ := by
  have key := isBTZEmbedding_iff_injective (M := .ofSpacetime hC) (N := .ofSpacetime hD) (ι := φ)
  exact ⟨fun h => ⟨h.1, h.2, key.2 ⟨h.4, h.3, h.5⟩⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.2, h3.injective (M := .ofSpacetime hC) (N := .ofSpacetime hD), h3.3⟩⟩

/-- **`GX.EGeZeroBridge.IsBTZMaximal`** (l.1273), for `M` globally hyperbolic: every BTZ-extension `M → N` in a globally hyperbolic manifold is onto. -/
theorem bridge_isBTZMaximal_iff (hC : EGeZeroBridge.IsSpacetime C) (hG : C.GloballyHyperbolic) : EGeZeroBridge.IsBTZMaximal.{u, w} C ↔
    ∀ (E : BTZExtension.{u, w} (.ofSpacetime hC)) (D : Causal.Causality E.N), EGeZeroBridge.IsSpacetime D → D.GloballyHyperbolic → Surjective E.ι := by
  constructor
  · exact fun h E D hD hDG => h E.N D E.ι hD ((bridge_isBTZEmbedding_iff hC hD).2 ⟨hG, hDG, E.isBTZ⟩)
  · exact fun h N _ _ D φ hD hφ => h ⟨.ofSpacetime hD, φ, ((bridge_isBTZEmbedding_iff hC hD).1 hφ).2.2⟩ D hD hφ.2

end Bridge

/-! ## 7. The `𝔼₀`-manifolds of `GX/BTZ/Embeddings.lean` -/

section Charted

open E0CBG E0Spear

variable {M N : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] [TopologicalSpace N] [ChartedSpace E0Y N]
  [HasGroupoid N e0Groupoid]

/-- Each point of `sing₀(M)` has type `0`. -/
theorem charted_hasType {x : M} (hx : x ∈ S0 M) : letI := E0Bridge.e0SingularGXStructure M; BTZType.HasType 0 x := by
  letI := E0Bridge.e0SingularGXStructure M
  have h1 : chartAt E0Y x x ∉ e0Reg := fun h => ((E0LM.mem_e0RegM_iff (mem_chart_source E0Y x)).2 h) hx
  obtain ⟨s, hs⟩ : ∃ s : BTZE0, chartAt E0Y x x = Sum.inr s := by
    rcases hk : chartAt E0Y x x with m | s
    · exact absurd (hk ▸ inl_mem_e0Reg m) h1
    · exact ⟨s, rfl⟩
  have hst : s ∈ (Sum.inr ⁻¹' (chartAt E0Y x).target : Set BTZE0) := by
    rw [mem_preimage, ← hs]; exact (chartAt E0Y x).map_source (mem_chart_source E0Y x)
  refine Or.inl ⟨rfl, E0Bridge.xaU x s, ⟨mem_chart_source E0Y x, s, mem_connectedComponentIn hst, hs.symm⟩,
    Subtype.val ∘ E0Bridge.xaHomeo x s, (E0Bridge.isOpen_xaV x s).isOpenEmbedding_subtypeVal.comp (E0Bridge.xaHomeo x s).isOpenEmbedding, ?_⟩
  haveI := ChartedSpace.locallyConnectedSpace E0Y M
  haveI : LocallyConnectedSpace (E0Bridge.xaU x s) := (E0Bridge.xaU x s).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  exact (isAEMorphism_opensSingular_val _).comp (E0Bridge.isAEMorphism_xaHomeo x s)

attribute [local instance] E0Bridge.e0SingularGXStructure

/-- The regular part, for the two presentations. -/
theorem charted_reg (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] :
    Reg 𝐆 𝐗 M = (E0LM.e0RegM M : Set M) := E0Bridge.reg_e0SingularGXStructure

/-- **`sing₀(M)` is the same set.** -/
theorem charted_singType (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] : singType M 0 = S0 M := by
  have h : Sing 𝐆 𝐗 M = S0 M := E0Bridge.sing_e0SingularGXStructure
  ext x
  exact ⟨fun hx => h ▸ hx.1, fun hx => ⟨h ▸ hx, charted_hasType hx⟩⟩

/-- **An `𝔼₀`-manifold of `GX/BTZ/Embeddings.lean` is an `𝔼_{≥0}`-manifold**, all of whose singular points have type `0`. -/
@[reducible] noncomputable def EGeZeroMfd.ofE0 (M : E0Mfd) : EGeZeroMfd.{0} :=
  { carrier := M, str := E0Bridge.e0SingularGXStructure M,
    isEManifold := fun _ hx => ⟨0, le_refl (0 : ℝ), charted_hasType (by
      have h : Sing 𝐆 𝐗 M = S0 M := E0Bridge.sing_e0SingularGXStructure
      exact h ▸ hx)⟩ }

omit [HasGroupoid M e0Groupoid] [HasGroupoid N e0Groupoid] in
/-- A morphism of the charted class is, near each point, one local homeomorphism `chartAt⁻¹ ∘ e ∘ chartAt`. -/
theorem isLocalHomeomorph_of_isE0Mor {f : M → N} (hf : IsE0Mor f univ) : IsLocalHomeomorph f := by
  refine IsLocalHomeomorph.mk f fun x => ?_
  obtain ⟨O, hxO, -, hOo, hOs, hOm, -, e, -, hme, heq⟩ := (Causal.CBG.liftPropOn_iff_repOn isOpen_univ).1 hf x (mem_univ x)
  refine ⟨(((chartAt E0Y x).trans e).trans (chartAt E0Y (f x)).symm).restrOpen O hOo, ⟨⟨⟨hOs hxO, hme hxO⟩, ?_⟩, hxO⟩, fun y hy => ?_⟩
  · show e (chartAt E0Y x x) ∈ (chartAt E0Y (f x)).target
    rw [← heq x hxO]; exact (chartAt E0Y (f x)).map_source (hOm hxO)
  · show f y = (chartAt E0Y (f x)).symm (e (chartAt E0Y x y))
    rw [← heq y hy.2, (chartAt E0Y (f x)).left_inv (hOm hy.2)]

/-- A morphism of the charted class is an a.e. morphism. -/
theorem isAEMorphism_of_isE0Mor {f : M → N} (hf : IsE0Mor f univ) : IsAEMorphism 𝐆 𝐗 f := by
  refine EGeZeroBridge.isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1
    (E0AbsMax.continuous_of_isE0Mor hf) E0Bridge.isPortly_e0RegM fun x hx => ?_
  obtain ⟨O, hxO, -, hOo, hOs, hOm, -, e, he, hme, heq⟩ := (Causal.CBG.liftPropOn_iff_repOn isOpen_univ).1 hf x (mem_univ x)
  have hr := (E0LM.mem_e0RegM_iff (mem_chart_source E0Y x)).1 hx
  obtain ⟨hr', hc⟩ := ((mem_e0Groupoid_iff.1 he).1 _ (hme hxO)).2 hr
  obtain ⟨c, hcA, hxc⟩ := mem_support.1 hr
  obtain ⟨c', hcA', hxc'⟩ := mem_support.1 hr'
  obtain ⟨g, hg⟩ := hc c hcA c' hcA' hxc hxc'
  refine ⟨_, E0Bridge.flatCharts_subset_aeAtlas (E0Bridge.trans_mem_flatCharts x hcA), _,
    E0Bridge.flatCharts_subset_aeAtlas (E0Bridge.trans_mem_flatCharts (f x) hcA'), ⟨mem_chart_source E0Y x, hxc⟩,
    ⟨hOm hxO, show chartAt E0Y (f x) (f x) ∈ c'.source by rw [heq x hxO]; exact hxc'⟩, g, ?_⟩
  filter_upwards [((chartAt E0Y x).continuousAt (mem_chart_source E0Y x)).eventually hg, hOo.mem_nhds hxO] with y hy hyO
  show c' (chartAt E0Y (f x) (f y)) = g • c (chartAt E0Y x y)
  rw [heq y hyO]; exact hy

/-- **The morphisms of the charted class are the a.e. morphisms that are local homeomorphisms.** -/
theorem isE0Mor_iff {f : M → N} : IsE0Mor f univ ↔ IsAEMorphism 𝐆 𝐗 f ∧ IsLocalHomeomorph f := by
  refine ⟨fun h => ⟨isAEMorphism_of_isE0Mor h, isLocalHomeomorph_of_isE0Mor h⟩, fun ⟨hf, hl⟩ => ?_⟩
  refine (Causal.CBG.liftPropOn_iff_repOn isOpen_univ).2 fun x _ => ?_
  obtain ⟨h, hxh, rfl⟩ := hl x
  set κ := chartAt E0Y x
  set κ' := chartAt E0Y (h x)
  set O : Set M := κ.source ∩ (h.source ∩ h ⁻¹' κ'.source) with hO
  have hOo : IsOpen O := κ.open_source.inter (h.isOpen_inter_preimage κ'.open_source)
  have hxO : x ∈ O := ⟨mem_chart_source E0Y x, hxh, mem_chart_source E0Y (h x)⟩
  set e : OpenPartialHomeomorph E0Y E0Y := (κ.symm.trans h).trans κ' with he
  have hes : ∀ z ∈ e.source, z ∈ κ.target ∧ κ.symm z ∈ O := fun z hz =>
    ⟨hz.1.1, κ.map_target hz.1.1, hz.1.2, hz.2⟩
  have hez : ∀ z, e z = κ' (h (κ.symm z)) := fun z => rfl
  -- read in the charts at a regular point
  have key : ∀ z ∈ e.source, z ∈ e0Reg → ∃ c ∈ e0Atlas, ∃ c' ∈ e0Atlas, z ∈ c.source ∧ e z ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 z, c' (e y) = g • c y := by
    intro z hz hzr
    obtain ⟨hzt, hpO⟩ := hes z hz
    set p := κ.symm z with hp
    have hκp : κ p = z := κ.right_inv hzt
    have hpr : p ∈ Reg 𝐆 𝐗 M := by rw [charted_reg]; exact (E0LM.mem_e0RegM_iff hpO.1).2 (by rw [hκp]; exact hzr)
    have hqr : h p ∈ Reg 𝐆 𝐗 N := (Set.ext_iff.1 (hf.preimage_reg_sing hl).1 p).2 hpr
    have hezr : e z ∈ e0Reg := by rw [charted_reg] at hqr; exact (E0LM.mem_e0RegM_iff hpO.2.2).1 hqr
    obtain ⟨c, hc, hzc⟩ := mem_support.1 hzr
    obtain ⟨c', hc', hzc'⟩ := mem_support.1 hezr
    have hpl : p ∈ regLocus 𝐆 𝐗 h := by rw [hf.regLocus_eq]; exact ⟨hpr, hqr⟩
    obtain ⟨g, hg⟩ := (isRegularOn_regLocusOf (G := 𝐆) (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) h).exists_smul_eq p hpl _
      (E0Bridge.flatCharts_subset_aeAtlas (E0Bridge.trans_mem_flatCharts x hc)) _
      (E0Bridge.flatCharts_subset_aeAtlas (E0Bridge.trans_mem_flatCharts (h x) hc'))
      ⟨hpO.1, show κ p ∈ c.source by rw [hκp]; exact hzc⟩ ⟨hpO.2.2, hzc'⟩
    refine ⟨c, hc, c', hc', hzc, hzc', g, ?_⟩
    filter_upwards [(κ.continuousAt_symm hzt).eventually hg, κ.open_target.mem_nhds hzt] with y hy hyt
    have hy' : c' (κ' (h (κ.symm y))) = g • c (κ (κ.symm y)) := hy
    rw [κ.right_inv hyt] at hy'
    exact hy'
  have hreg : ∀ z ∈ e.source, e z ∈ e0Reg → z ∈ e0Reg := by
    intro z hz hzr
    obtain ⟨hzt, hpO⟩ := hes z hz
    have h1 : h (κ.symm z) ∈ Reg 𝐆 𝐗 N := by rw [charted_reg]; exact (E0LM.mem_e0RegM_iff hpO.2.2).2 hzr
    have h2 : κ.symm z ∈ Reg 𝐆 𝐗 M := (Set.ext_iff.1 (hf.preimage_reg_sing hl).1 _).1 h1
    rw [charted_reg] at h2
    have h3 := (E0LM.mem_e0RegM_iff hpO.1).1 h2
    rwa [κ.right_inv hzt] at h3
  have heG : e ∈ e0Groupoid := by
    refine mem_e0Groupoid_iff.2 ⟨fun z hz => ?_, fun z hz => ?_⟩
    · by_cases hzr : z ∈ e0Reg
      · exact e0RegAt_of_exists (e.continuousAt hz) (key z hz hzr)
      · exact ⟨e.continuousAt hz, fun h => absurd h hzr⟩
    · by_cases hzr : z ∈ e0Reg
      · have hs := e.map_target hz
        obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := key _ hs (hreg _ hs (by rw [e.right_inv hz]; exact hzr))
        refine e0RegAt_of_exists (e.continuousAt_symm hz) ⟨c', hc', c, hc, by rwa [e.right_inv hz] at h2, h1, g⁻¹, ?_⟩
        filter_upwards [(e.continuousAt_symm hz).eventually hg, e.open_target.mem_nhds hz] with y hy hyt
        rw [e.right_inv hyt] at hy
        rw [hy, inv_smul_smul]
      · exact ⟨e.continuousAt_symm hz, fun h => absurd h hzr⟩
  have hin : ∀ y ∈ O, κ.symm (κ y) = y := fun y hy => κ.left_inv hy.1
  refine ⟨O, hxO, subset_univ O, hOo, inter_subset_left, fun y hy => hy.2.2, h.continuousOn.mono fun y hy => hy.2.1, e, heG, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine ⟨⟨κ.map_source hy.1, ?_⟩, ?_⟩
    · show κ.symm (κ y) ∈ h.source; rw [hin y hy]; exact hy.2.1
    · show h (κ.symm (κ y)) ∈ κ'.source; rw [hin y hy]; exact hy.2.2
  · rw [hez, hin y hy]

/-- **`GX.IsBTZEmbedding`, for the charted `𝔼₀`-manifolds, is the printed BTZ-embedding** of the `𝔼_{≥0}`-manifolds they are. -/
theorem charted_isBTZEmbedding_iff {M N : E0Mfd} {ι : M → N} :
    GX.IsBTZEmbedding ι ↔ IsBTZEmbedding (M := EGeZeroMfd.ofE0 M) (N := EGeZeroMfd.ofE0 N) ι := by
  constructor
  · intro h
    exact ⟨h.1, isAEMorphism_of_isE0Mor h.2.1, by rw [charted_singType]; exact h.2.2⟩
  · intro h
    have h1 : IsOpenEmbedding ι := h.isOpenEmbedding (M := .ofE0 M) (N := .ofE0 N)
    refine ⟨h.1, isE0Mor_iff.2 ⟨h.2, h1.isLocalHomeomorph⟩, ?_⟩
    have h2 := h.3
    rwa [charted_singType] at h2

variable {M₀ : E0Mfd}

/-- A BTZ-extension of the charted class is a BTZ-extension. -/
noncomputable def BTZExtension.ofE0 (E : GX.BTZExtension M₀) : BTZExtension.{0, 0} (.ofE0 M₀) := ⟨.ofE0 E.N, E.ι, charted_isBTZEmbedding_iff.1 E.isBTZ⟩

variable {E₁ E₂ : GX.BTZExtension M₀}

/-- A common sub-extension of the charted class is one. -/
noncomputable def CommonSub.ofE0 (X : CommonSubBTZ E₁.ι E₂.ι) : CommonSub.{0, 0, 0, 0} (.ofE0 E₁) (.ofE0 E₂) :=
  ⟨.ofE0 ⟨X.X, X.a, X.ha⟩, X.b, X.c, charted_isBTZEmbedding_iff.1 X.hb, charted_isBTZEmbedding_iff.1 X.hc, X.comm₁, X.comm₂⟩

/-- **The morphisms of common sub-extensions are the same.** -/
theorem CommonSub.isMorphism_ofE0_iff {X Y : CommonSubBTZ E₁.ι E₂.ι} {φ : X.X → Y.X} :
    X.IsMorphism Y φ ↔ (CommonSub.ofE0 X).IsMorphism (CommonSub.ofE0 Y) φ := by
  constructor
  · exact fun h => ⟨isAEMorphism_of_isE0Mor (M := X.X) (N := Y.X) h.1, h.2⟩
  · intro h
    have h1 := (charted_isBTZEmbedding_iff (M := X.X) (N := Y.X) (ι := φ)).2 (IsMorphism.isBTZEmbedding h)
    exact ⟨h1.isE0Mor, h.2⟩

/-- A common over-extension of the charted class is one. -/
noncomputable def CommonOver.ofE0 (X : CommonOverBTZ E₁.ι E₂.ι) : CommonOver.{0, 0, 0, 0} (.ofE0 E₁) (.ofE0 E₂) :=
  ⟨.ofE0 X.X, X.a, X.b, charted_isBTZEmbedding_iff.1 X.ha, charted_isBTZEmbedding_iff.1 X.hb, X.comm⟩

/-- **The morphisms of common over-extensions are the same.** -/
theorem CommonOver.isMorphism_ofE0_iff {X Y : CommonOverBTZ E₁.ι E₂.ι} {φ : X.X → Y.X} :
    X.IsMorphism Y φ ↔ (CommonOver.ofE0 X).IsMorphism (CommonOver.ofE0 Y) φ := by
  constructor
  · exact fun h => ⟨isAEMorphism_of_isE0Mor (M := X.X) (N := Y.X) h.1, h.2⟩
  · intro h
    have h1 := (charted_isBTZEmbedding_iff (M := X.X) (N := Y.X) (ι := φ)).2 (IsMorphism.isBTZEmbedding h)
    exact ⟨h1.isE0Mor, h.2⟩

/-- Every common sub-extension of two charted ones is equivalent to a charted one: its image in `M₁`. -/
theorem CommonSub.exists_ofE0 (Y : CommonSub.{0, 0, 0, z} (.ofE0 E₁) (.ofE0 E₂)) : ∃ X : CommonSubBTZ E₁.ι E₂.ι, Y.Equivalent (CommonSub.ofE0 X) := by
  set W : Opens E₁.N := ⟨range Y.a, Y.ha.isOpenEmbedding.isOpen_range⟩ with hW
  have hWc : (W : Set E₁.N)ᶜ ⊆ S0 E₁.N := by rw [← charted_singType]; exact Y.ha.3
  have hv : GX.IsBTZEmbedding (Subtype.val : W → E₁.N) := (GX.isBTZEmbedding_subtypeVal_iff W).2 hWc
  have hv' := (charted_isBTZEmbedding_iff (M := .of W) (N := E₁.N)).1 hv
  obtain ⟨g, hg, hgv⟩ := exists_factor (N := EGeZeroMfd.ofE0 (.of W)) (M := EGeZeroMfd.ofE0 E₁.N) (h := Subtype.val) hv'.isOpenEmbedding hv'.2 Y.ha.2
    fun y hy => ⟨⟨y, hy⟩, rfl⟩
  have hgi : Bijective g := by
    refine ⟨fun p q h => Y.ha.injective ((congrFun hgv p).symm.trans ((congrArg Subtype.val h).trans (congrFun hgv q))), fun x => ?_⟩
    obtain ⟨q, hq⟩ := x.2
    exact ⟨q, Subtype.ext ((congrFun hgv q).trans hq)⟩
  obtain ⟨g', hg', hgb', h1, -⟩ := exists_inverse (N := .ofE0 (.of W)) hg hgi
  have ha := (isBTZEmbedding_of_bijective (N := .ofE0 (.of W)) hg hgi).comp Y.E.isBTZ
  have hc := Y.hb.comp (isBTZEmbedding_of_bijective (M := .ofE0 (.of W)) hg' hgb')
  refine ⟨⟨.of W, g ∘ Y.E.ι, Subtype.val, Y.b ∘ g', charted_isBTZEmbedding_iff.2 ha, hv, charted_isBTZEmbedding_iff.2 hc, ?_, ?_⟩, g,
    ⟨hg, hgv, ?_⟩, hgi⟩
  · exact funext fun x => (congrFun hgv _).trans (congrFun Y.comm₁ x)
  · exact funext fun x => (congrArg Y.b (congrFun h1 _)).trans (congrFun Y.comm₂ x)
  · exact funext fun x => congrArg Y.b (congrFun h1 x)

/-- **« Maximal » is the same**: a common sub-extension of the charted class is maximal there if and only if it is among all the common
sub-extensions; for other universes, `IsMaximal.of_universe`. -/
theorem CommonSub.isMaximal_ofE0_iff {X : CommonSubBTZ E₁.ι E₂.ι} : X.IsMaximal ↔ CommonSub.IsMaximal.{0, 0, 0, 0, 0} (CommonSub.ofE0 X) := by
  constructor
  · refine fun h => isMaximal_iff.2 fun Y => ?_
    obtain ⟨Z, φ, hφ, -⟩ := Y.exists_ofE0
    obtain ⟨ψ, hψ, -⟩ := h Z
    exact ⟨ψ ∘ φ, (isMorphism_ofE0_iff.1 hψ).comp hφ⟩
  · exact fun h => (CommonSubBTZ.isMaximal_iff X).2 fun Y => (h (.ofE0 Y)).imp fun _ hφ => isMorphism_ofE0_iff.2 hφ.1

end Charted

/-! ## 8. Instances -/

section Instance

attribute [local instance] sumStructure

/-- Between open sets with a BTZ complement, the inclusion is a BTZ-embedding. -/
theorem isBTZEmbedding_opensInclusion {M : EGeZeroMfd.{u}} {W W' : Opens M} (h : W ≤ W') (hW : (W : Set M)ᶜ ⊆ singType M 0) :
    IsBTZEmbedding (M := M.opens W) (N := M.opens W') fun w => ⟨w, h w.2⟩ :=
  IsBTZEmbedding.of_comp (N := M.opens W') (κ := Subtype.val) ((isBTZEmbedding_val_iff W').2 ((compl_subset_compl.2 h).trans hW))
    (isAEMorphism_opensInclusion h) ((isBTZEmbedding_val_iff W).2 hW)

/-- `𝔼_α ⊔ 𝔼₀`. -/
noncomputable def massBTZ (a : AIdx) : EGeZeroMfd.{0} :=
  haveI h := EGeZeroBridge.isSpacetime_sum (EGeZeroBridge.isSpacetime_model a) (EGeZeroBridge.isSpacetime_model none)
    (EGeZeroBridge.absolutelyMinimal_sum (EGeZeroBridge.isSpacetime_model a).4 (EGeZeroBridge.isSpacetime_model none).4)
  .ofSpacetime h

/-- The point `(τ, r) = (t, 0)` of the axis of `𝔼₀`, in `𝔼_α ⊔ 𝔼₀`. -/
noncomputable def axisPt (a : AIdx) (t : ℝ) : massBTZ a := Sum.inr ((eCoord none).symm (t, 0))

/-- Two parameters give two points. -/
theorem axisPt_injective (a : AIdx) : Injective (axisPt a) := fun s t h => by
  have h1 := (eCoord none).symm.injective (Sum.inr_injective h)
  exact congrArg Prod.fst h1

/-- These points are BTZ points. -/
theorem axisPt_mem (a : AIdx) (t : ℝ) : axisPt a t ∈ singType (massBTZ a) 0 := by
  have h0 : (eCoord none).symm (t, 0) ∈ singType (EAll none) 0 := by
    refine ⟨fun h => ?_, EGeZeroBridge.hasType_model none _⟩
    have h1 := (mem_reg_iff (a := none) (by simp [twoPi]) _).1 h
    simp at h1
  exact EGeZeroBridge.mem_singType_image (M := EAll none) (N := EAll a ⊕ EAll none) isAEMorphism_inr IsOpenEmbedding.inr h0

/-- `𝔼_α ⊔ 𝔼₀` without the points of the axis of `𝔼₀` with parameter in the finite set `F`. -/
noncomputable def without (a : AIdx) (F : Finset ℝ) : Opens (massBTZ a) :=
  ⟨(axisPt a '' F)ᶜ, (F.finite_toSet.image _).isClosed.isOpen_compl⟩

/-- Which of these points are left. -/
theorem axisPt_mem_without {a : AIdx} {F : Finset ℝ} {t : ℝ} : axisPt a t ∈ without a F ↔ t ∉ F := by
  show ¬ axisPt a t ∈ axisPt a '' F ↔ _
  rw [(axisPt_injective a).mem_set_image, Finset.mem_coe]

/-- What is taken off is made of BTZ points. -/
theorem compl_without (a : AIdx) (F : Finset ℝ) : (without a F : Set (massBTZ a))ᶜ ⊆ singType (massBTZ a) 0 := by
  show (axisPt a '' F)ᶜᶜ ⊆ _
  rw [compl_compl]; rintro _ ⟨t, -, rfl⟩; exact axisPt_mem a t

/-- `reg_{>0}` is contained in it. -/
theorem regPos_le_without (a : AIdx) (F : Finset ℝ) : regPos (massBTZ a) ≤ without a F := compl_subset_comm.1 (compl_without a F)

/-- The more is taken off, the less is left. -/
theorem without_anti (a : AIdx) {F F' : Finset ℝ} (h : F ⊆ F') : without a F' ≤ without a F :=
  compl_subset_compl.2 (image_mono (Finset.coe_subset.2 h))

/-- `reg_{>0}(𝔼_α ⊔ 𝔼₀) → 𝔼_α ⊔ 𝔼₀ ∖ F`. -/
noncomputable def extWithout (a : AIdx) (F : Finset ℝ) : BTZExtension.{0, 0} ((massBTZ a).opens (regPos (massBTZ a))) :=
  ⟨(massBTZ a).opens (without a F), _, isBTZEmbedding_opensInclusion (regPos_le_without a F) ((isBTZEmbedding_val_iff _).1 isBTZEmbedding_regPos)⟩

/-- The common over-extension `𝔼_α ⊔ 𝔼₀ ∖ F` of `𝔼_α ⊔ 𝔼₀ ∖ F₁` and `𝔼_α ⊔ 𝔼₀ ∖ F₂`, `F ⊆ F₁ ∩ F₂`. -/
noncomputable def overWithout (a : AIdx) {F F₁ F₂ : Finset ℝ} (h₁ : F ⊆ F₁) (h₂ : F ⊆ F₂) : CommonOver.{0, 0, 0, 0} (extWithout a F₁) (extWithout a F₂) :=
  ⟨(massBTZ a).opens (without a F), _, _, isBTZEmbedding_opensInclusion (without_anti a h₁) (compl_without a F₁),
    isBTZEmbedding_opensInclusion (without_anti a h₂) (compl_without a F₂), rfl⟩

/-- Membership in an open set, along an equality. -/
theorem mem_of_eq {M : Type u} [TopologicalSpace M] {S : Opens M} {x y : M} (hx : x ∈ S) (h : x = y) : y ∈ S := h ▸ hx

/-- **An instance of the six definitions**, for `α > 0`, `α ≠ 2π`. In `𝔼_α ⊔ 𝔼₀`, take four points `p₀, p₁, p₂, p₃` of the axis of `𝔼₀`;
`M₀ = reg_{>0}`, `M₁` is all but `p₀, p₂`, `M₂` all but `p₁, p₂`. Then `M₀` has massive points of type `α`; the two BTZ-extensions are not onto;
there is a maximal common sub-extension, whose two embeddings are not onto and which is not equivalent to `M₀`, so `M₀` is not maximal; there are
two common over-extensions with a morphism from one to the other and that are not equivalent; the embeddings in the first are not onto. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (M₀ : EGeZeroMfd.{0}) (E₁ E₂ : BTZExtension.{0, 0} M₀) (X : CommonSub.{0, 0, 0, 0} E₁ E₂) (Z Z' : CommonOver.{0, 0, 0, 0} E₁ E₂),
      (singType M₀ α).Nonempty ∧ ¬ Surjective E₁.ι ∧ ¬ Surjective E₂.ι ∧
      (CommonSub.IsMaximal.{0, 0, 0, 0, 0} X ∧ ¬ Surjective X.a ∧ ¬ Surjective X.b) ∧
      (¬ (CommonSub.base E₁ E₂).Equivalent X ∧ ¬ CommonSub.IsMaximal.{0, 0, 0, 0, 0} (CommonSub.base E₁ E₂)) ∧
      (¬ Surjective Z.a ∧ ¬ Surjective Z.b ∧ (∃ φ, Z.IsMorphism Z' φ) ∧ ¬ Z.Equivalent Z') := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  let Z := overWithout a (F := {2}) (F₁ := {0, 2}) (F₂ := {1, 2}) (by simp) (by simp)
  let Z' := overWithout a (F := ∅) (F₁ := {0, 2}) (F₂ := {1, 2}) (by simp) (by simp)
  obtain ⟨X, hX, hXr⟩ := Z.exists_isMaximal
  have hreg : ∀ t : ℝ, axisPt a t ∉ regPos (massBTZ a) := fun t h => h (axisPt_mem a t)
  let incl : (massBTZ a).opens (without a {2}) → (massBTZ a).opens (without a ∅) := fun w => ⟨w, without_anti a (Finset.empty_subset {2}) w.2⟩
  have hincl : Z.IsMorphism Z' incl :=
    ⟨(isBTZEmbedding_opensInclusion (without_anti a (Finset.empty_subset {2})) (compl_without a {2})).2, rfl, rfl⟩
  -- the points
  have hp1 : axisPt a 1 ∈ without a {0, 2} := axisPt_mem_without.2 (by norm_num)
  have hp0 : axisPt a 0 ∈ without a {1, 2} := axisPt_mem_without.2 (by norm_num)
  have hp3 : axisPt a 3 ∈ without a {0, 2} := axisPt_mem_without.2 (by norm_num)
  have hp3' : axisPt a 3 ∈ without a {1, 2} := axisPt_mem_without.2 (by norm_num)
  have hq1 : axisPt a 1 ∉ without a {1, 2} := fun h => axisPt_mem_without.1 h (by norm_num)
  have hq0 : axisPt a 0 ∉ without a {0, 2} := fun h => axisPt_mem_without.1 h (by norm_num)
  have hnE : ¬ (CommonSub.base (extWithout a {0, 2}) (extWithout a {1, 2})).Equivalent X := by
    rintro ⟨φ, hφ, hb⟩
    have h3 : (⟨axisPt a 3, hp3⟩ : without a {0, 2}) ∈ range X.a := by
      rw [hXr]; exact ⟨⟨axisPt a 3, hp3'⟩, rfl⟩
    obtain ⟨q, hq⟩ := h3
    obtain ⟨r, rfl⟩ := hb.2 q
    have h4 := (congrFun hφ.2.1 r).symm.trans hq
    exact hreg 3 (mem_of_eq r.2 (congrArg Subtype.val h4))
  refine ⟨_, extWithout a {0, 2}, extWithout a {1, 2}, X, Z, Z', ?_, ?_, ?_, ⟨hX, ?_, ?_⟩, ⟨hnE, fun h => hnE (h.equivalent hX)⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_mem_sing ha
    have h3 : (Sum.inl x : EAll a ⊕ EAll none) ∈ singType (massBTZ a) α :=
      EGeZeroBridge.mem_singType_image (M := EAll a) (N := EAll a ⊕ EAll none) isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, EGeZeroBridge.hasType_model a x⟩
    rw [IsBTZEmbedding.singType_eq_image (M := (massBTZ a).opens (regPos (massBTZ a))) isBTZEmbedding_regPos h0.ne'] at h3
    obtain ⟨y, hy, -⟩ := h3
    exact ⟨y, hy⟩
  · intro h
    obtain ⟨y, hy⟩ := h ⟨axisPt a 1, hp1⟩
    exact hreg 1 (mem_of_eq y.2 (congrArg Subtype.val hy))
  · intro h
    obtain ⟨y, hy⟩ := h ⟨axisPt a 0, hp0⟩
    exact hreg 0 (mem_of_eq y.2 (congrArg Subtype.val hy))
  · intro h
    have h3 : (⟨axisPt a 1, hp1⟩ : without a {0, 2}) ∈ range X.a := h _
    rw [hXr] at h3
    obtain ⟨y, hy⟩ := h3
    exact hq1 (mem_of_eq y.2 (congrArg Subtype.val hy))
  · intro h
    obtain ⟨y, hy⟩ := h ⟨axisPt a 0, hp0⟩
    have h3 := (congrFun (Z.comp_eq X) y).trans (congrArg Z.b hy)
    exact hq0 (mem_of_eq (X.a y).2 (congrArg Subtype.val h3))
  · intro h
    obtain ⟨y, hy⟩ := h ⟨axisPt a 0, axisPt_mem_without.2 (by norm_num)⟩
    exact hq0 (mem_of_eq y.2 (congrArg Subtype.val hy))
  · intro h
    obtain ⟨y, hy⟩ := h ⟨axisPt a 1, axisPt_mem_without.2 (by norm_num)⟩
    exact hq1 (mem_of_eq y.2 (congrArg Subtype.val hy))
  · exact ⟨incl, hincl⟩
  · rintro ⟨φ, hφ, hb⟩
    have h3 := hφ.unique hincl
    obtain ⟨y, hy⟩ := hb.2 ⟨axisPt a 2, axisPt_mem_without.2 (by norm_num)⟩
    rw [h3] at hy
    exact axisPt_mem_without.1 (mem_of_eq y.2 (congrArg Subtype.val hy)) (by norm_num)

end Instance

end EGeZeroExtensions

end GX
