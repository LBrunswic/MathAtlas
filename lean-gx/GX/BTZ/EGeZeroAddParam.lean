import GX.BTZ.EGeZeroSpears
import GX.BTZ.E0Class
import Causal.Model.EAlphaCauchy

/-!
# btz § 2.1, l.685: a Cauchy surface is a graph over a small spear, in every globally hyperbolic `𝔼_{≥0}`-manifold

Target `T-btz-egezero-add-param` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, l.685–691, proof l.719–742. 0 `sorry`, standard axioms.
Row **`btzlem:add_BTZ_param`**, in a corrected form (DEC-366), « smooth » being false for a `Σ` that is only topological: `add_BTZ_param` with `IsGraph.shaft`;
`add_BTZ_param_printed`, `Σ` smooth; `add_BTZ_param_spacelike`; `add_BTZ_param_chart`.

> Let $M$ be a globally hyperbolic $\mass{\geq0}$-manifold, let $\Sigma$ be Cauchy-surface of $M$ and let a BTZ line $\Delta$ of $M$ admitting a spear
> neighborhood. Then, for all $p\in \Delta\cap I^-(\Sigma)$, there exists a spear neighborhood $\phi:\mathcal S \rightarrow \mass{0}$ around $\Delta$ of
> vertex $p$ and some radius $R>0$ such that $\Sigma\cap \S$ lie in the shaft of $\Delta$ and $\phi(\Sigma\cap \mathcal S)\subset \mass{0}$ is the graph of
> a smooth positive function $\tau_\Sigma: \mathbb D_R\rightarrow \RR_+^*$. (l.686–690)

## Hypothesis checklist

| paper | here |
|---|---|
| `M` a globally hyperbolic `𝔼_{≥0}`-manifold | ✓ `GX.EGeZeroBridge.IsSpacetime C`, `C.GloballyHyperbolic` (DEC-358); massive particles allowed, `M` not asked connected |
| `Σ` a Cauchy surface | ✓ `C.IsCauchySurface Sig`, no more: nothing is asked on its topology or its smoothness |
| `Δ` a BTZ line that admits a spear neighbourhood | ✓ `∃ q R U, IsSpearNbhd C Δ q R U`, the definition of l.611; its `φ⁻¹` is not asked to extend |
| `p ∈ Δ ∩ I⁻(Σ)` | ✓ `p` may be in the past or in the future of the given vertex `q` |
| a spear neighbourhood `φ : S → 𝔼₀` around `Δ` of vertex `p`, « some radius `R > 0` » | ✓ `IsSpearMap`, for every `R` small enough; `φ(p) = (v, 0, 0)` with `v` prescribed, `−2R` (l.616) in `add_BTZ_param_printed` |
| « `φ(Σ ∩ S)` is the graph of a function `τ_Σ : 𝔻_R → ℝ` » | ✓ `IsGraph`, over the whole closed disc |
| « positive » | ✓ `τ_Σ > v + 2R`: so `τ_Σ > 0` for the vertex of l.616 and for the vertex `(−R/2, 0, 0)` of the proof |
| « `Σ ∩ S` lie in the shaft » | ✓ `IsGraph.shaft`: `τ > v + R/2` on `Σ ∩ S` (DEC-116 (c)); and `Σ` meets the boundary of `S` in the shaft only, along the graph over `r = R` (l.673) |
| « smooth » | ⚠ corrected (DEC-366): false for a `Σ` that is only topological, which is what l.224 has. `τ_Σ` is continuous (DEC-125 (c)); it is `C^n` as soon as `Σ` is a `C^n` surface, `n ≥ 1`, `∞` and `ω` included |

## « Smooth »

The lemma is as printed for a smooth `Σ`, a hypersurface of the smooth 3-manifold `M` (l.395): `IsSurface`, `add_BTZ_param_printed`. « Space-like » (l.227,
l.673, l.728) is not needed: that `Σ` is acausal is enough (`fderiv_axis_ne_zero`, `exists_contDiffAt`). At the centre of the disc the smooth structure is
that of the coordinates `(τ, r e^{iθ})`.
What the printed statement lacks is this word: `exists_nonsmooth`, `Σ = {τ = 1 − |Re z|/4}` in `𝔼₀`, a Cauchy surface that is a topological surface, and for no spear
neighbourhood of vertex `p`, however small, is `τ_Σ` differentiable on the disc without its centre. `exists_nonsmooth_center`, `Σ = {τ = 1 − r/4}`: a `Σ` that is
smooth and space-like at all its regular points does not give a `τ_Σ` that is differentiable at the centre. Off the centre it does:
`add_BTZ_param_spacelike`. There « space-like » is needed (by hand): for `Σ = {r = H(1 − τ)}`, `H` a smooth increasing bijection of
`[0, ∞[` with zeros of `H′` that accumulate at `0`, a Cauchy surface that is smooth off the axis, `τ_Σ` has an infinite slope on circles as small as one wants.

## The proof

* The vertex (l.723–726). A spear chart at `q` gives one at each point of `Δ`: to the future a spear contains the smaller ones; to the past the change of
  charts is a rotation-translation near `Δ` and the two charts are glued (`glue_below`). The chain of charts along `[p, q]` is a connectedness
  argument (`hasSpearChart_of_mem`). The gluing is injective because the image of a spear is closed in `M`.
* The graph (l.728–738, `exists_graph`): each vertical line of the spear starts in `I⁻(Σ)` and leaves it, or it would converge in `M`, against the closedness of
  the spear; it meets `Σ` once, `Σ` being acausal. The implicit function theorem comes after that, for the smoothness only.

An instance with a massive particle: `exists_instance`, `𝔼_α ⊔ 𝔼₀` with `Σ = {t = 0} ⊔ {τ = 0}`, for every `α > 0`, `α ≠ 2π`; `Σ` meets the massive line and `Δ`.

## SCOPE (disclosed)

* The radius is « some radius », as printed; how small depends on `Σ`.
* « Cauchy surface » is « met exactly once by each inextensible causal curve » (l.224), with `GX`'s causal curves.
* That a surface of class `C^n` is given near each point by an equation, in a chart into a model, is the local form of « submanifold »; no manifold
  structure is put on `Σ`.
* « Globally hyperbolic » is causal with compact diamonds (DEC-358), not the words of l.224.
* The manifold of `exists_instance` is not connected. In `𝔼₀`, connected, with no massive particle, the hypotheses hold by `hyps_gr` and `isCauchySurface_gr`.
* The blunt spears (l.693) are not here. `GX.E0Spear.lem_add_BTZ_param_line_e0`, for the charted spaces on `𝕄 ⊕ 𝔼₀`, is the form of this for that class,
  with `τ_Σ` continuous.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

namespace EGeZeroAddParam

open EGeZeroBridge EGeZeroCausality EGeZeroSpears IsomFamily SingSubmanifold

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u

attribute [local instance] causalStr

/-! ## 1. A chart into `𝔼₀` and its inverse -/

section Inverse

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The open subset of `𝔼₀` onto which a chart maps. -/
noncomputable def dom (e : OpenPartialHomeomorph M (ℝ × ℂ)) : Opens Mod0 := ⟨co ⁻¹' e.target, e.open_target.preimage co.continuous⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The inverse of a chart, as a map from an open subset of `𝔼₀` to `M`. -/
noncomputable def inv (e : OpenPartialHomeomorph M (ℝ × ℂ)) : dom e → M := fun w => e.symm (co w)

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem isOpenEmbedding_inv (e : OpenPartialHomeomorph M (ℝ × ℂ)) : IsOpenEmbedding (inv e) := by
  have h1 : IsOpenEmbedding (fun x : e.target => e.symm x) := by
    have : (fun x : e.target => e.symm x) = Subtype.val ∘ e.toHomeomorphSourceTarget.symm := by funext x; rfl
    rw [this]
    exact e.open_source.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding
  exact h1.comp (co.subtype (p := (· ∈ (dom e : Set Mod0))) (q := (· ∈ e.target)) fun x => Iff.rfl).isOpenEmbedding

theorem isAEMorphism_inv {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) : IsAEMorphism 𝐆 𝐗 (inv e) := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set f : S → Mod0 := fun y => co.symm (e y) with hf
  have hfm : IsAEMorphism 𝐆 𝐗 f := he
  have hfW : ∀ y : S, f y ∈ dom e := fun y => by
    show co (co.symm (e y)) ∈ e.target
    rw [co.apply_symm_apply]; exact e.map_source y.2
  set κ : S ≃ₜ dom e :=
    { toFun := fun y => ⟨f y, hfW y⟩
      invFun := fun w => ⟨e.symm (co w), e.map_target w.2⟩
      left_inv := fun y => Subtype.ext (by
        show e.symm (co (co.symm (e y))) = y
        rw [co.apply_symm_apply, e.left_inv y.2])
      right_inv := fun w => Subtype.ext (by
        show co.symm (e (e.symm (co w))) = w
        rw [e.right_inv w.2, co.symm_apply_apply])
      continuous_toFun := (co.symm.continuous.comp (continuousOn_iff_continuous_restrict.1 e.continuousOn)).subtype_mk _
      continuous_invFun := (e.continuousOn_symm.comp_continuous (co.continuous.comp continuous_subtype_val) fun w => w.2).subtype_mk _ } with hκ
  have hκm : IsAEMorphism 𝐆 𝐗 (κ : S → dom e) := isAEMorphism_of_val_comp _ hfm
  haveI : LocallyConnectedSpace (dom e) := (dom e).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  haveI : LocallyConnectedSpace S := κ.isOpenEmbedding.locallyConnectedSpace
  exact (isAEMorphism_opensSingular_val S).comp (IsAEMorphism.symm_of_homeomorph (φ := κ) hκm)

/-- **Near a point off the axis, the inverse of a chart into `𝔼₀` is, in flat charts of `𝔼₀` and of `M`, an isometry of `𝕄`.** -/
theorem exists_flat_charts {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {x : ℝ × ℂ} (hx : x ∈ e.target) (hx0 : x.2 ≠ 0) :
    ∃ c ∈ aeAtlas 𝐆 𝐗 M, ∃ c' ∈ aeAtlas 𝐆 𝐗 Mod0, e.symm x ∈ c.source ∧ co.symm x ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ z in 𝓝 x, c (e.symm z) = g • c' (co.symm z) := by
  have hxW : co.symm x ∈ dom e := by show co (co.symm x) ∈ e.target; rwa [co.apply_symm_apply]
  set w : dom e := ⟨co.symm x, hxW⟩ with hw
  haveI : LocallyConnectedSpace (dom e) := (dom e).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hwR : w ∈ Reg 𝐆 𝐗 (dom e) := by
    rw [reg_opensSingular]; exact mem_reg_iff0.2 (by rwa [co.apply_symm_apply])
  obtain ⟨c₀, hc₀, c, hc, hx₀, hxc, g, hg⟩ := exists_charts (isAEMorphism_inv he) (isOpenEmbedding_inv e) hwR
  obtain ⟨c₁, hc₁, c', hc', hx₁, hxc', g', hg'⟩ :=
    exists_charts (isAEMorphism_opensSingular_val (dom e)) (dom e).isOpen.isOpenEmbedding_subtypeVal hwR
  obtain ⟨k, hk⟩ := eventually_chart_eq hc₁ hc₀ hx₁ hx₀
  have h1 : inv e w = e.symm x := by show e.symm (co (co.symm x)) = _; rw [co.apply_symm_apply]
  rw [h1] at hxc
  refine ⟨c, hc, c', hc', hxc, hxc', g * k * g'⁻¹, ?_⟩
  have hall : ∀ᶠ z in 𝓝 (w : Mod0), ∀ hz : z ∈ dom e, c (inv e ⟨z, hz⟩) = g • c₀ ⟨z, hz⟩ ∧ c' z = g' • c₁ ⟨z, hz⟩ ∧ c₀ ⟨z, hz⟩ = k • c₁ ⟨z, hz⟩ := by
    rw [← (dom e).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w]
    exact eventually_map.2 ((hg.and (hg'.and hk)).mono fun z hz hz' => hz)
  have hT : Tendsto co.symm (𝓝 x) (𝓝 (w : Mod0)) := co.symm.continuous.tendsto x
  filter_upwards [hT.eventually hall, e.open_target.mem_nhds hx] with z h2 h3
  have h4 : co.symm z ∈ dom e := by show co (co.symm z) ∈ e.target; rwa [co.apply_symm_apply]
  obtain ⟨a1, a2, a3⟩ := h2 h4
  have h5 : inv e ⟨co.symm z, h4⟩ = e.symm z := by show e.symm (co (co.symm z)) = _; rw [co.apply_symm_apply]
  rw [h5] at a1
  rw [a1, a2, a3, mul_smul, mul_smul, inv_smul_smul]

/-- **A map from an open subset of `𝔼₀` that is near each point the inverse of a chart is an a.e. morphism.** -/
theorem isAEMorphism_of_locally {W : Opens Mod0} {F : W → M} (h : ∀ w : W, ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧
    co w ∈ e.target ∧ ∀ᶠ z in 𝓝 w, F z = e.symm (co z)) : IsAEMorphism 𝐆 𝐗 F := by
  haveI : LocallyConnectedSpace W := W.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hc : Continuous F := continuous_iff_continuousAt.2 fun w => by
    obtain ⟨e, -, hw, hF⟩ := h w
    refine ContinuousAt.congr ?_ (EventuallyEq.symm hF)
    exact ContinuousAt.comp (f := fun z : W => co z) (e.continuousAt_symm hw) (co.continuous.comp continuous_subtype_val).continuousAt
  have hA := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 W).1
  have hB := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1
  have key : ∀ w ∈ Reg 𝐆 𝐗 W, ∃ c ∈ aeAtlas 𝐆 𝐗 W, ∃ c' ∈ aeAtlas 𝐆 𝐗 M, w ∈ c.source ∧ F w ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ z in 𝓝 w, c' (F z) = g • c z := by
    intro w hw
    obtain ⟨e, he, hwt, hF⟩ := h w
    have hw0 : (co w).2 ≠ 0 := by rw [reg_opensSingular] at hw; exact mem_reg_iff0.1 hw
    obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := exists_flat_charts he hwt hw0
    obtain ⟨c₁, hc₁, c₂, hc₂, hx₁, hx₂, g', hg'⟩ :=
      exists_charts (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal hw
    rw [co.symm_apply_apply] at h2
    obtain ⟨k, hk⟩ := eventually_chart_eq hc₂ hc' hx₂ h2
    refine ⟨c₁, hc₁, c, hc, hx₁, by rw [hF.self_of_nhds]; exact h1, g * k * g', ?_⟩
    have hT : ContinuousAt (fun z : W => co z) w := (co.continuous.comp continuous_subtype_val).continuousAt
    filter_upwards [hF, hT.eventually hg, hg', continuous_subtype_val.continuousAt.eventually hk] with z a1 a2 a3 a4
    rw [a1, a2, co.symm_apply_apply, a4, a3, mul_smul, mul_smul]
  refine (isAEMorphismOf_iff hB).2 ⟨hc, _, isPortly_reg 𝐆 𝐗 W, IsRegularOn.of_exists hA.1 hB.1 (isOpen_reg 𝐆 𝐗 W) subset_rfl (fun w hw => ?_)
    hc.continuousOn key⟩
  obtain ⟨c, -, c', hc', -, h2, -⟩ := key w hw
  exact mem_support.2 ⟨c', hc', h2⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The image of a set by the inverse of a chart, in the two notations. -/
theorem img_inv (e : OpenPartialHomeomorph M (ℝ × ℂ)) {A : Set E0} (hA : A ⊆ e.target) : img (inv e) (co ⁻¹' A) = e.symm '' A := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨co w, hw, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨co.symm x, show co (co.symm x) ∈ e.target by rw [co.apply_symm_apply]; exact hA hx⟩, show co (co.symm x) ∈ A by rwa [co.apply_symm_apply], ?_⟩
    show e.symm (co (co.symm x)) = _
    rw [co.apply_symm_apply]

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem spear_subset_dom {e : OpenPartialHomeomorph M (ℝ × ℂ)} {v R : ℝ} (h : E0Spear.spear v R ⊆ e.target) : spear v R ⊆ dom e :=
  fun _ hx => h hx

/-- A chart followed by the isometry `(τ, z) ↦ (τ + t₀, e^{iθ₀} z)`. -/
theorem isEChart_trans {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) (t₀ θ₀ : ℝ) :
    IsEChart none (e.trans (BTZIsom.paperIsom t₀ θ₀).toOpenPartialHomeomorph) := by
  have hs : (e.trans (BTZIsom.paperIsom t₀ θ₀).toOpenPartialHomeomorph).source = e.source := by simp
  haveI : LocallyConnectedSpace (⟨e.source, e.open_source⟩ : Opens M) := (co.symm.isOpenEmbedding.comp
    (e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding)).locallyConnectedSpace
  have h1 : IsAEMorphism 𝐆 𝐗 (fun y : (⟨e.source, e.open_source⟩ : Opens M) => isomE none t₀ θ₀ (co.symm (e y))) :=
    (isAEMorphism_isomE none_ne_twoPi t₀ θ₀).comp he
  have key : ∀ S : Opens M, S = ⟨e.source, e.open_source⟩ → IsAEMorphism 𝐆 𝐗 (fun y : S => co.symm (BTZIsom.paperIsom t₀ θ₀ (e y))) := by
    rintro S rfl
    convert h1 using 2 with y
    apply co.injective
    rw [co.apply_symm_apply]
    show _ = eCoord none (isomE none t₀ θ₀ (co.symm (e y)))
    rw [eCoord_isomE]
    show _ = ((co (co.symm (e y))).1 + t₀, _ * (co (co.symm (e y))).2)
    rw [co.apply_symm_apply]; exact BTZIsom.paperIsom_apply _ _ _
  exact key _ (Opens.ext hs)

end Inverse

/-! ## 2. Spear charts, and their extension to the past -/

section Below

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **`p` is the vertex of a spear chart**: there is a chart into `𝔼₀` whose image contains a spear of positive radius, and `p` is the
point of the vertex. -/
def HasSpearChart (p : M) : Prop := ∃ (v R : ℝ) (e : OpenPartialHomeomorph M (ℝ × ℂ)), 0 < R ∧ IsEChart none e ∧
  E0Spear.spear v R ⊆ e.target ∧ e.symm (v, 0) = p

theorem isClosed_spear_image (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e)
    {v R : ℝ} (hR : 0 < R) (hs : E0Spear.spear v R ⊆ e.target) : IsClosed (e.symm '' E0Spear.spear v R) := by
  rw [← img_inv e hs]
  exact isClosed_img hM hG (isAEMorphism_inv he) (isOpenEmbedding_inv e) hR (spear_subset_dom hs)

/-- An injective map that is near each point the inverse of a chart is an open embedding. -/
theorem isOpenEmbedding_of_locally {W : Opens Mod0} {F : W → M} (hi : Injective F) (h : ∀ w : W, ∃ e : OpenPartialHomeomorph M (ℝ × ℂ),
    IsEChart none e ∧ co w ∈ e.target ∧ ∀ᶠ z in 𝓝 w, F z = e.symm (co z)) : IsOpenEmbedding F := by
  refine .of_continuous_injective_isOpenMap (isAEMorphism_of_locally h).continuous hi (isOpenMap_iff_nhds_le.2 fun w => ?_)
  obtain ⟨e, -, hw, hF⟩ := h w
  rw [Filter.map_congr hF, hF.self_of_nhds]
  have h1 : map (fun z : W => e.symm (co z)) (𝓝 w) = map e.symm (𝓝 (co (w : Mod0))) := by
    rw [← co.map_nhds_eq, ← W.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w, Filter.map_map, Filter.map_map]; rfl
  rw [h1, e.symm.map_nhds_eq hw]

/-- **The gluing of l.725.** `e₁` is a chart whose image contains the spear of vertex `(w, 0)` and radius `R`, `e₂` one whose image contains the
segment `[u, w]` of the axis, and the two charts agree near `(w, 0)`. If the part of the segment below `(w, 0)` is not in the spear, `e₂⁻¹(u, 0)` is
the vertex of a spear chart. -/
theorem glue_below {e₁ e₂ : OpenPartialHomeomorph M (ℝ × ℂ)} (he₁ : IsEChart none e₁) (he₂ : IsEChart none e₂) {u w R : ℝ} (hR : 0 < R)
    (hs : E0Spear.spear w R ⊆ e₁.target) (hcl : IsClosed (e₁.symm '' E0Spear.spear w R)) (huw : u ≤ w)
    (hax : ∀ t ∈ Icc u w, ((t, 0) : ℝ × ℂ) ∈ e₂.target) (hag : ∀ᶠ y in 𝓝 ((w, 0) : ℝ × ℂ), y ∈ e₁.target ∧ e₂.symm y = e₁.symm y)
    (hout : ∀ t ∈ Ico u w, e₂.symm (t, 0) ∉ e₁.symm '' E0Spear.spear w R) : HasSpearChart (e₂.symm (u, 0)) := by
  classical
  set K := e₁.symm '' E0Spear.spear w R with hK
  obtain ⟨G, hG, hGo, hwG⟩ := eventually_nhds_iff.1 hag
  set A : Set (ℝ × ℂ) := {x | w < E0.fcoord x ∧ E0.rad x < R} with hA
  have hAo : IsOpen A := (isOpen_lt continuous_const E0.continuous_fcoord).inter (isOpen_lt E0.continuous_rad continuous_const)
  have hAs : A ⊆ E0Spear.spear w R := fun x hx => ⟨hx.1.le, hx.2.le⟩
  set B : Set (ℝ × ℂ) := e₂.target ∩ G ∪ {x | E0.fcoord x < w} ∩ (e₂.target ∩ e₂.symm ⁻¹' Kᶜ) with hB
  have hBo : IsOpen B := (e₂.open_target.inter hGo).union
    ((isOpen_lt E0.continuous_fcoord continuous_const).inter (e₂.isOpen_inter_preimage_symm hcl.isOpen_compl))
  have hBt : B ⊆ e₂.target := by rintro x (h | h); exacts [h.1, h.2.1]
  have hAB : ∀ x ∈ A, x ∈ B → e₂.symm x = e₁.symm x := by
    rintro x hx (h | h)
    · exact (hG x h.2).2
    · exact absurd hx.1 (not_lt.2 (le_of_lt h.1))
  set W : Opens Mod0 := ⟨co ⁻¹' (A ∪ B), (hAo.union hBo).preimage co.continuous⟩ with hW
  set F : W → M := fun x => if co x ∈ A then e₁.symm (co x) else e₂.symm (co x) with hF
  have hFA : ∀ x : W, co x ∈ A → F x = e₁.symm (co x) := fun x hx => if_pos hx
  have hFB : ∀ x : W, co x ∈ B → F x = e₂.symm (co x) := fun x hx => by
    by_cases h : co x ∈ A
    · rw [hFA x h, hAB _ h hx]
    · exact if_neg h
  have hcv : Continuous (fun z : W => co z) := co.continuous.comp continuous_subtype_val
  have hloc : ∀ x : W, ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ co x ∈ e.target ∧ ∀ᶠ z in 𝓝 x, F z = e.symm (co z) := by
    intro x
    rcases x.2 with h | h
    · exact ⟨e₁, he₁, hs (hAs h), (hcv.continuousAt.eventually (hAo.mem_nhds h)).mono hFA⟩
    · exact ⟨e₂, he₂, hBt h, (hcv.continuousAt.eventually (hBo.mem_nhds h)).mono hFB⟩
  have hmix : ∀ x y : ℝ × ℂ, x ∈ A → y ∈ B → e₁.symm x = e₂.symm y → x = y := by
    rintro x y hx (hy | hy) h
    · obtain ⟨h1, h2⟩ := hG y hy.2
      rw [h2] at h
      exact e₁.symm.injOn (hs (hAs hx)) h1 h
    · exact absurd ⟨x, hAs hx, h⟩ hy.2.2
  have hi : Injective F := by
    intro x y h
    refine Subtype.ext (co.injective ?_)
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · rw [hFA x hx, hFA y hy] at h
      exact e₁.symm.injOn (hs (hAs hx)) (hs (hAs hy)) h
    · rw [hFA x hx, hFB y hy] at h
      exact hmix _ _ hx hy h
    · rw [hFB x hx, hFA y hy] at h
      exact (hmix _ _ hy hx h.symm).symm
    · rw [hFB x hx, hFB y hy] at h
      exact e₂.symm.injOn (hBt hx) (hBt hy) h
  -- the segment, and a neighbourhood of it
  have hseg : (fun t : ℝ => ((t, 0) : ℝ × ℂ)) '' Icc u w ⊆ B := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | rfl
    · refine Or.inr ⟨?_, hax t ht, hout t ⟨ht.1, h⟩⟩
      show E0.fcoord _ < w
      simpa [E0.fcoord, E0.rad] using h
    · exact Or.inl ⟨hax _ ht, hwG⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.image (continuous_id.prodMk continuous_const : Continuous fun t : ℝ =>
    ((t, 0) : ℝ × ℂ))).exists_thickening_subset_open hBo hseg
  set R' := min (R / 2) (δ / 2) with hR'
  have hsub : E0Spear.spear u R' ⊆ A ∪ B := by
    intro x hx
    have hrx : E0.rad x ≤ R' := hx.2
    by_cases hxf : w < E0.fcoord x
    · exact Or.inl ⟨hxf, hrx.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩
    · refine Or.inr (hthick (Metric.mem_thickening_iff.2 ⟨(E0.fcoord x, 0), ⟨E0.fcoord x, ⟨hx.1, not_lt.1 hxf⟩, rfl⟩, ?_⟩))
      have hr : E0.rad x ≤ δ / 2 := hrx.trans (min_le_right _ _)
      have h0 : 0 ≤ E0.rad x := norm_nonneg _
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Real.dist_eq, show x.1 - E0.fcoord x = E0.rad x / 2 by simp only [E0.fcoord]; ring, abs_of_nonneg (by linarith)]
        linarith
      · rw [dist_zero_right]; show E0.rad x < δ; linarith
  have huB : ((u, 0) : ℝ × ℂ) ∈ B := hseg ⟨u, ⟨le_rfl, huw⟩, rfl⟩
  have huW : co.symm (u, 0) ∈ W := by show co (co.symm _) ∈ A ∪ B; rw [co.apply_symm_apply]; exact Or.inr huB
  obtain ⟨e, he, -, htar, h1⟩ := exists_chart_of_map (isAEMorphism_of_locally hloc) (isOpenEmbedding_of_locally hi hloc) ⟨_, huW⟩
  refine ⟨u, R', e, lt_min (by linarith) (by linarith), he, fun x hx => ?_, ?_⟩
  · rw [htar]; show co (co.symm x) ∈ A ∪ B; rw [co.apply_symm_apply]; exact hsub hx
  · have h2 := (h1 ⟨_, huW⟩).2
    have h3 := hFB ⟨_, huW⟩ (by show co (co.symm _) ∈ B; rw [co.apply_symm_apply]; exact huB)
    simp only [co.apply_symm_apply] at h2 h3
    rw [h2, h3]

/-- **Along the axis of a chart, « vertex of a spear chart » goes from one point to every other**, to the future because a spear contains the smaller
ones, to the past by `glue_below`. -/
theorem HasSpearChart.of_axis (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e)
    {I : Set ℝ} (hI : I.OrdConnected) (hIt : ∀ t ∈ I, ((t, 0) : ℝ × ℂ) ∈ e.target) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (h : HasSpearChart (e.symm (a, 0))) : HasSpearChart (e.symm (b, 0)) := by
  obtain ⟨v, R, e₁, hR, he₁, hs, hp⟩ := h
  have hsing : ∀ t ∈ I, e.symm (t, 0) ∈ Sing 𝐆 𝐗 M := fun t ht =>
    (he.mem_sing_iff none_ne_twoPi (e.map_target (hIt t ht))).2 (by rw [e.right_inv (hIt t ht)])
  have hvt : ((v, 0) : ℝ × ℂ) ∈ e₁.target := hs (E0Spear.axis_mem_spear hR.le le_rfl)
  rcases le_or_gt a b with hab | hab
  · -- to the future
    by_cases hne : e.symm (b, 0) = e.symm (a, 0)
    · rw [hne]; exact ⟨v, R, e₁, hR, he₁, hs, hp⟩
    have hIcc := hI.out ha hb
    have hle := le_of_axis hM he hab fun s hs => hIt s (hIcc hs)
    have hvd : vertex v ∈ dom e₁ := by show co (vertex v) ∈ e₁.target; rwa [co_vertex]
    have hp' : inv e₁ ⟨vertex v, spear_subset_dom hs (vertex_mem_spear hR.le le_rfl)⟩ = e.symm (a, 0) := by
      show e₁.symm (co (vertex v)) = _; rw [co_vertex, hp]
    have h1 := openRay_subset hM hG.1 (isAEMorphism_inv he₁) (isOpenEmbedding_inv e₁) hR (spear_subset_dom hs)
    rw [hp'] at h1
    have h2 : e.symm (b, 0) ∈ connectedComponentIn (Sing 𝐆 𝐗 M) (e.symm (a, 0)) := by
      have hcont : ContinuousOn (fun t : ℝ => e.symm (t, 0)) (Icc a b) := e.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn fun t ht => hIt t (hIcc ht)
      exact (isPreconnected_Icc.image _ hcont).subset_connectedComponentIn ⟨a, left_mem_Icc.2 hab, rfl⟩
        (by rintro _ ⟨t, ht, rfl⟩; exact hsing t (hIcc ht)) ⟨b, right_mem_Icc.2 hab, rfl⟩
    have h3 := h1 ⟨h2, hle, hne⟩
    rw [interior_img (isOpenEmbedding_inv e₁)] at h3
    obtain ⟨w, hw, hwq⟩ := h3
    have hwt : co (w : Mod0) ∈ e₁.target := w.2
    have hw0 : (co (w : Mod0)).2 = 0 := by
      have := (he₁.mem_sing_iff none_ne_twoPi (e₁.map_target hwt)).1 (by
        show inv e₁ w ∈ _; rw [hwq]; exact hsing b hb)
      rwa [e₁.right_inv hwt] at this
    have hwe : co (w : Mod0) = ((co (w : Mod0)).1, 0) := Prod.ext rfl hw0
    have hvw : v ≤ (co (w : Mod0)).1 := by
      have := (mem_spear.1 (interior_subset hw)).1
      rw [E0.rad, hw0, norm_zero] at this
      linarith
    refine ⟨_, R, e₁, hR, he₁, (E0Spear.spear_mono hvw le_rfl).trans hs, ?_⟩
    rw [← hwe]; exact hwq
  · -- to the past
    have hIcc := hI.out hb ha
    have hpS : e₁.symm (v, 0) ∈ e.source := by rw [hp]; exact e.map_target (hIt a ha)
    obtain ⟨-, t₀, θ₀, hE⟩ := (btzcor_morphism_two_manifolds_charts (φ := (id : M → M)) isAEMorphism_id (Homeomorph.refl M).isLocalHomeomorph).2.2
      none none e e₁ he he₁ (e.symm (a, 0)) (hsing a ha) (e.map_target (hIt a ha)) (by rw [← hp]; exact e₁.map_target hvt)
    set k := BTZIsom.paperIsom t₀ θ₀ with hk
    set e' := e.trans k.toOpenPartialHomeomorph with he'
    have hE' : ∀ᶠ y in 𝓝 (e.symm (a, 0)), e₁ y = k (e y) := hE
    have hka : ∀ t : ℝ, k ((t, 0) : ℝ × ℂ) = (t + t₀, 0) := fun t => by
      rw [hk, BTZIsom.paperIsom_apply]; exact Prod.ext rfl (mul_zero _)
    have hsym : ∀ x, e'.symm x = e.symm (k.symm x) := fun x => rfl
    have hks : ∀ t : ℝ, k.symm ((t, 0) : ℝ × ℂ) = (t - t₀, 0) := fun t => by
      rw [Homeomorph.symm_apply_eq, hka, sub_add_cancel]
    have hva : v = a + t₀ := by
      have h1 := hE'.self_of_nhds
      rw [e.right_inv (hIt a ha), hka, ← hp, e₁.right_inv hvt] at h1
      exact congrArg Prod.fst h1
    have hax : ∀ t ∈ Icc (b + t₀) v, ((t, 0) : ℝ × ℂ) ∈ e'.target := fun t ht => by
      have h1 : k.symm ((t, 0) : ℝ × ℂ) ∈ e.target := by
        rw [hks]; exact hIt _ (hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      simpa [he'] using h1
    have hva' : e'.symm (v, 0) = e.symm (a, 0) := by rw [hsym, hks, hva, add_sub_cancel_right]
    have h1 := glue_below he₁ (isEChart_trans he t₀ θ₀) (u := b + t₀) hR hs (isClosed_spear_image hM hG he₁ hR hs) (by linarith) hax ?_ ?_
    · have h2 : e'.symm (b + t₀, 0) = e.symm (b, 0) := by rw [hsym, hks, add_sub_cancel_right]
      rwa [show (e.trans (BTZIsom.paperIsom t₀ θ₀).toOpenPartialHomeomorph).symm (b + t₀, 0) = _ from h2] at h1
    · have hvt' : ((v, 0) : ℝ × ℂ) ∈ e'.target := hax v ⟨by linarith, le_rfl⟩
      have hT : Tendsto e'.symm (𝓝 ((v, 0) : ℝ × ℂ)) (𝓝 (e.symm (a, 0))) := by
        have := (e'.continuousAt_symm hvt').tendsto; rwa [hva'] at this
      have hsrc : e.symm (a, 0) ∈ e₁.source := by rw [← hp]; exact e₁.map_target hvt
      filter_upwards [hT.eventually hE', hT.eventually (e₁.open_source.mem_nhds hsrc), e'.open_target.mem_nhds hvt', e₁.open_target.mem_nhds hvt]
        with y y1 y2 y3 y4
      have h5 : e₁ (e'.symm y) = y := by rw [y1]; exact e'.right_inv y3
      exact ⟨y4, by show e'.symm y = _; rw [← e₁.left_inv y2, h5]⟩
    · rintro t ht ⟨x, hx, hxt⟩
      have hxt' : e₁.symm x = e'.symm (t, 0) := hxt
      have htI : t - t₀ ∈ I := hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx0 : x.2 = 0 := by
        have := (he₁.mem_sing_iff none_ne_twoPi (e₁.map_target (hs hx))).1 (by rw [hxt', hsym, hks]; exact hsing _ htI)
        rwa [e₁.right_inv (hs hx)] at this
      have hxe : x = (x.1, 0) := Prod.ext rfl hx0
      have hvx : v ≤ x.1 := by have := hx.1; rwa [E0.fcoord, E0.rad, hx0, norm_zero, zero_div, sub_zero] at this
      have h2 : C.le ⊤ (e₁.symm (v, 0)) (e₁.symm (x.1, 0)) := le_of_axis hM he₁ hvx fun s hs' => hs (E0Spear.axis_mem_spear hR.le hs'.1)
      have h3 : C.le ⊤ (e'.symm (t, 0)) (e'.symm (v, 0)) := by
        rw [hsym, hsym, hks, hks]
        exact le_of_axis hM he (by linarith [ht.2]) fun s hs' => hIt s (hIcc ⟨by linarith [ht.1, hs'.1], by linarith [hs'.2]⟩)
      rw [← hxe, hxt', hp, ← hva'] at h2
      have h4 := hG.1 h3 h2
      have h5 := e'.symm.injOn (hax t ⟨ht.1, ht.2.le⟩) (hax v ⟨by linarith, le_rfl⟩) h4
      exact absurd (congrArg Prod.fst h5) (ne_of_lt ht.2)

/-- **« `Δ` admits a spear neighbourhood » gives a spear chart at every point of `Δ`** (l.723–726), in the past of the given vertex too. The chain
of charts along `[p, q]` is a connectedness argument on `Δ`. -/
theorem hasSpearChart_of_mem (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Δ : Set M} {q : M} {R : ℝ} {U : Set M}
    (h : IsSpearNbhd C Δ q R U) {p : M} (hp : p ∈ Δ) : HasSpearChart p := by
  haveI := hM.isEManifold.locallyConnectedSpace
  obtain ⟨v, φ, hφ, ⟨hqU, hq⟩, hfr⟩ := h.iso
  have hR := h.pos
  have hint := ((frontier_eq_iff hR φ).1 hfr).2
  have hq0 := h.isBTZLine.subset hM.isEManifold h.mem
  obtain ⟨e, he, -, htar, -, hsy⟩ := exists_chart hR hφ hint
  -- a spear chart inside the interior of `U`
  have hv1 : v ≤ v + 1 := by linarith
  have hvm : vertex (v + 1) ∈ spear v R := vertex_mem_spear hR.le hv1
  set q' : M := Subtype.val (φ.symm ⟨vertex (v + 1), hvm⟩) with hq'
  have hq'Δ : q' ∈ connectedComponentIn (Sing 𝐆 𝐗 M) q := (ray_mem hM hR hφ hint hqU hq hq0 hv1).1
  have h1 : HasSpearChart q' := by
    refine ⟨v + 1, R / 2, e, by linarith, he, fun x hx => ?_, ?_⟩
    · rw [htar]; show co.symm x ∈ interior (spear v R)
      rw [interior_spear hR]
      show E0.rad (co (co.symm x)) < _ ∧ _
      rw [co.apply_symm_apply]
      have h2 := hx.1
      have h3 := hx.2
      rw [E0.fcoord] at h2
      exact ⟨by linarith, by linarith⟩
    · have := hsy ⟨vertex (v + 1), vertex_mem_spear hR.le hv1⟩ ((vertex_mem_interior hR).2 (by linarith))
      rwa [co_vertex] at this
  -- along the line
  obtain ⟨γ, -, hγe, -, hγr⟩ := exists_line hM hq0.1
  have hγe := hγe hG.1
  have hγS : ∀ t, γ t ∈ singType M 0 := fun t => by
    have : γ t ∈ connectedComponentIn (Sing 𝐆 𝐗 M) q := hγr ▸ mem_range_self t
    rw [connectedComponentIn_sing hM.isEManifold hq0] at this
    exact connectedComponentIn_subset _ _ this
  have hlc : IsLocallyConstant (fun t : ℝ => HasSpearChart (γ t)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨e', ⟨b, he'⟩, hte⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold (γ t)
    have hb : b = none := by
      have h5 := (hasType_of_isEChart he' hte).unique (hγS t).1 (hγS t).2
      rcases b with _ | θ
      · rfl
      · exact absurd h5 (ne_of_gt θ.2)
    subst hb
    have h0 : ∀ s, γ s ∈ e'.source → e' (γ s) = ((e' (γ s)).1, 0) := fun s hs =>
      Prod.ext rfl ((he'.mem_sing_iff none_ne_twoPi hs).1 (hγS s).1)
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 e'.open_target _ (e'.map_source hte)
    set I : Set ℝ := Ioo ((e' (γ t)).1 - η) ((e' (γ t)).1 + η) with hI
    have hIt : ∀ s ∈ I, ((s, 0) : ℝ × ℂ) ∈ e'.target := fun s hs => hball (by
      rw [h0 t hte, Metric.mem_ball, Prod.dist_eq, dist_self]
      refine max_lt ?_ hη
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hc : ContinuousAt (fun s => (e' (γ s)).1) t :=
      continuous_fst.continuousAt.comp ((e'.continuousAt hte).comp hγe.continuous.continuousAt)
    have htI : (e' (γ t)).1 ∈ I := ⟨by linarith, by linarith⟩
    filter_upwards [hγe.continuous.continuousAt.eventually (e'.open_source.mem_nhds hte), hc.eventually (isOpen_Ioo.mem_nhds htI)] with s h2 h3
    have e1 : γ s = e'.symm ((e' (γ s)).1, 0) := by rw [← h0 s h2, e'.left_inv h2]
    have e2 : γ t = e'.symm ((e' (γ t)).1, 0) := by rw [← h0 t hte, e'.left_inv hte]
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · rw [e2]; rw [e1] at h; exact h.of_axis hM hG he' ordConnected_Ioo hIt h3 htI
    · rw [e1]; rw [e2] at h; exact h.of_axis hM hG he' ordConnected_Ioo hIt htI h3
  rw [h.isBTZLine.eq_of_mem h.mem, ← hγr] at hp
  rw [← hγr] at hq'Δ
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨s', hs'⟩ := hq'Δ
  rw [← hs'] at h1
  have := hlc.apply_eq_of_preconnectedSpace s s'
  exact this.mpr h1

end Below

/-! ## 3. The trace of a Cauchy surface on a small spear is a graph -/

section Graph

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

theorem curvesExtend (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) : C.CurvesExtend := by
  haveI := hM.t2
  haveI := hM.secondCountable
  exact Causal.Causality.curvesExtend_of_secondCountable (singularFlatAxioms hM).tarentin hG

/-- A Cauchy surface is acausal. -/
theorem isAcausal (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) : C.IsAcausal Sig :=
  hS.isAcausal (singularFlatAxioms hM).causallyArcConnected (curvesExtend hM hG)

/-- A Cauchy surface does not meet its chronological past. -/
theorem notMem_of_mem_Iminus (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) {x : M}
    (hx : x ∈ C.Iminus ⊤ Sig) : x ∉ Sig := by
  intro hxS
  obtain ⟨σ, hσ, hxσ⟩ := hx
  have := isAcausal hM hG hS x hxS σ hσ (C.le_of_lt hxσ)
  subst this
  have hO : IsOpen ({y | C.lt ⊤ x y} ∩ {y | C.lt ⊤ y x}) := (C.isOpen_lt_right ⊤ x).inter (C.isOpen_lt_left ⊤ x)
  have hsub : {y | C.lt ⊤ x y} ∩ {y | C.lt ⊤ y x} ⊆ {x} := fun y hy => hG.1 (C.le_of_lt hy.2) (C.le_of_lt hy.1)
  haveI := (singularFlatAxioms hM).noIsolated x
  have h1 : ({x} : Set M) ∈ 𝓝 x := Filter.mem_of_superset (hO.mem_nhds ⟨hxσ, hxσ⟩) hsub
  obtain ⟨y, hy1, hy2⟩ := Filter.nonempty_of_mem (Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds h1) : ({x}ᶜ ∩ {x} : Set M) ∈ 𝓝[≠] x)
  exact hy1 hy2

/-- In a spear chart, a vertical segment of the spear is causal. -/
theorem le_vertical (hM : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {v R : ℝ} (hs : E0Spear.spear v R ⊆ e.target)
    {z : ℂ} (hz : ‖z‖ ≤ R) {s t : ℝ} (h1 : v + ‖z‖ / 2 ≤ s) (h2 : s ≤ t) : C.le ⊤ (e.symm (s, z)) (e.symm (t, z)) := by
  have hmem : ∀ r, v + ‖z‖ / 2 ≤ r → ((r, z) : ℝ × ℂ) ∈ e.target := fun r hr => hs ⟨by simp only [E0.fcoord, E0.rad]; linarith, hz⟩
  refine le_of_chart hM he (O := ⟨e.target, e.open_target⟩) subset_rfl (hmem s h1) (hmem t (h1.trans h2)) (E0Spear.le_vertical h2 fun r hr => ?_)
  exact hmem _ (by nlinarith [hr.1, hr.2])

/-- **The trace of a Cauchy surface on a small spear** (l.728–738). In a chart whose image contains the spear of vertex `(v, 0)` and radius `R₀`, if the
vertex is in `I⁻(Σ)` then for a smaller radius `R` the points of `Σ` in the spear are the graph of a function `τ_Σ` over the closed disc of radius
`R`, continuous, with `τ_Σ > v + 2R`. -/
theorem exists_graph (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig)
    {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {v R₀ : ℝ} (hR₀ : 0 < R₀) (hs₀ : E0Spear.spear v R₀ ⊆ e.target)
    (hp : e.symm (v, 0) ∈ C.Iminus ⊤ Sig) : ∃ (R : ℝ) (τS : ℂ → ℝ), 0 < R ∧ R ≤ R₀ ∧ ContinuousOn τS (Metric.closedBall 0 R) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τS z) ∧ ∀ x ∈ E0Spear.spear v R, (e.symm x ∈ Sig ↔ x.1 = τS x.2) := by
  haveI := hM.t2
  haveI := hM.secondCountable
  have hA := singularFlatAxioms hM
  have hext := curvesExtend hM hG
  have hac := isAcausal hM hG hS
  obtain ⟨T, hTc, -, hT⟩ := Causal.Causality.exists_timeFunction_of_secondCountable hA.tarentin hG
  have hJp := E0LM.sfa_isClosed_Jplus_cauchy hA hG hext hS
  have hJm := E0LM.sfa_isClosed_Jminus_cauchy hA hG hext hS
  have hJJ : C.Jplus ⊤ Sig ∩ C.Jminus ⊤ Sig = Sig := Causal.Causality.Jplus_inter_Jminus_eq hG.1 hac
  -- the radius
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' C.Iminus ⊤ Sig) := e.isOpen_inter_preimage_symm C.isOpen_Iminus
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (v, 0) ⟨hs₀ (E0Spear.axis_mem_spear hR₀.le le_rfl), hp⟩
  set R := min R₀ (ε / 4) with hRdef
  have hR : 0 < R := lt_min hR₀ (by linarith)
  have hRε : R ≤ ε / 4 := min_le_right _ _
  have hs : E0Spear.spear v R ⊆ e.target := (E0Spear.spear_mono le_rfl (min_le_left _ _)).trans hs₀
  have hcl := isClosed_spear_image hM hG he hR hs
  have hmem : ∀ (t : ℝ) (z : ℂ), ‖z‖ ≤ R → v + ‖z‖ / 2 ≤ t → ((t, z) : ℝ × ℂ) ∈ E0Spear.spear v R := fun t z hz ht =>
    ⟨by simp only [E0.fcoord, E0.rad]; linarith, hz⟩
  have hlow : ∀ x ∈ E0Spear.spear v R, x.1 ≤ v + 2 * R → e.symm x ∈ C.Iminus ⊤ Sig := by
    intro x hx hτ
    have h1 := hx.1
    have h2 : E0.rad x ≤ R := hx.2
    have h0 : 0 ≤ E0.rad x := norm_nonneg _
    rw [E0.fcoord] at h1
    refine (hball ?_).2
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq, abs_lt]; constructor <;> simp only <;> linarith
    · rw [dist_zero_right]; show E0.rad x < ε; linarith
  have hhigh : ∀ x ∈ E0Spear.spear v R, e.symm x ∈ Sig → v + 2 * R < x.1 := fun x hx hxS => by
    by_contra h
    exact notMem_of_mem_Iminus hM hG hS (hlow x hx (not_lt.1 h)) hxS
  -- existence on a vertical line
  have hmeet : ∀ z : ℂ, ‖z‖ ≤ R → ∃ τ : ℝ, ((τ, z) : ℝ × ℂ) ∈ E0Spear.spear v R ∧ e.symm (τ, z) ∈ Sig := by
    intro z hz
    set t₀ : ℝ := v + 2 * R with ht₀
    have hz0 := norm_nonneg z
    have ht₀z : v + ‖z‖ / 2 ≤ t₀ := by linarith
    set γ : ℝ → M := fun t => e.symm (t, z) with hγ
    have hmono : ∀ s t, t₀ ≤ s → s ≤ t → C.le ⊤ (γ s) (γ t) := fun s t h1 h2 => le_vertical hM he hs hz (ht₀z.trans h1) h2
    have hγc : ContinuousOn γ (Ici t₀) := e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht => hs (hmem t z hz (ht₀z.trans ht))
    obtain ⟨t₁, ht₁, ht₁S⟩ : ∃ t₁, t₀ ≤ t₁ ∧ γ t₁ ∈ C.Jplus ⊤ Sig := by
      by_contra hcon
      push Not at hcon
      have hin : ∀ t, t₀ ≤ t → γ t ∈ C.Jminus ⊤ Sig ∩ C.Jplus ⊤ {γ t₀} := fun t ht =>
        ⟨(Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS (γ t)).resolve_left (hcon t ht), by simpa using hmono t₀ t le_rfl ht⟩
      have hK := E0LM.sfa_isCompact_Jminus_inter_Jplus hA hG hTc hT hS (γ t₀)
      have hev : ∀ᶠ t in atTop, γ t ∈ C.Jminus ⊤ Sig ∩ C.Jplus ⊤ {γ t₀} := eventually_atTop.2 ⟨t₀, hin⟩
      obtain ⟨q, -, hq⟩ := hK.exists_mapClusterPt (f := atTop) (u := γ) (le_principal_iff.2 hev)
      have hqK := E0Spear.mem_of_mapClusterPt_of_eventually hcl hq
        (eventually_atTop.2 ⟨t₀, fun t ht => ⟨_, hmem t z hz (ht₀z.trans ht), rfl⟩⟩)
      obtain ⟨x, hx, rfl⟩ := hqK
      -- near `x` the height is bounded, on the line it is not
      have h1 : {y : M | y ∈ e.source ∧ (e y).1 < x.1 + 1} ∈ 𝓝 (e.symm x) := by
        have h2 := e.map_target (hs hx)
        filter_upwards [e.open_source.mem_nhds h2, (continuous_fst.continuousAt.comp (e.continuousAt h2)).eventually
          (isOpen_Iio.mem_nhds (show (e (e.symm x)).1 < x.1 + 1 by rw [e.right_inv (hs hx)]; linarith))] with y h3 h4 using ⟨h3, h4⟩
      obtain ⟨t, ht1, ht2⟩ := ((hq.frequently h1).and_eventually (eventually_ge_atTop (max t₀ (x.1 + 1)))).exists
      have h3 := ht1.2
      rw [e.right_inv (hs (hmem t z hz (ht₀z.trans ((le_max_left _ _).trans ht2))))] at h3
      exact absurd h3 (not_lt.2 ((le_max_right _ _).trans ht2))
    have ht₀S : γ t₀ ∈ C.Jminus ⊤ Sig := by
      obtain ⟨σ, hσ, hlt⟩ := hlow _ (hmem t₀ z hz ht₀z) le_rfl
      exact ⟨σ, hσ, C.le_of_lt hlt⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hγt⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image γ (hγc.mono fun t (ht : t ∈ Icc t₀ t₁) => ht.1)) _ _ hJp hJm
      (fun _ ⟨t, _, ht⟩ => ht ▸ Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS _)
      ⟨γ t₁, ⟨t₁, ⟨ht₁, le_rfl⟩, rfl⟩, ht₁S⟩ ⟨γ t₀, ⟨t₀, ⟨le_rfl, ht₁⟩, rfl⟩, ht₀S⟩
    exact ⟨t, hmem t z hz (ht₀z.trans ht.1), by rw [← hJJ]; exact hγt⟩
  -- uniqueness
  have huniq : ∀ (z : ℂ) (a b : ℝ), ((a, z) : ℝ × ℂ) ∈ E0Spear.spear v R → ((b, z) : ℝ × ℂ) ∈ E0Spear.spear v R → a ≤ b →
      e.symm (a, z) ∈ Sig → e.symm (b, z) ∈ Sig → a = b := by
    intro z a b ha hb hab haS hbS
    have h1 : v + ‖z‖ / 2 ≤ a := by have := ha.1; simp only [E0.fcoord, E0.rad] at this; linarith
    have h2 := hac _ haS _ hbS (le_vertical hM he hs ha.2 h1 hab)
    exact congrArg Prod.fst (e.symm.injOn (hs ha) (hs hb) h2)
  classical
  let τS : ℂ → ℝ := fun z => if h : ‖z‖ ≤ R then (hmeet z h).choose else v
  have hτS : ∀ z (hz : ‖z‖ ≤ R), ((τS z, z) : ℝ × ℂ) ∈ E0Spear.spear v R ∧ e.symm (τS z, z) ∈ Sig := fun z hz => by
    simp only [τS, dif_pos hz]; exact (hmeet z hz).choose_spec
  have hpos : ∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τS z := fun z hz => hhigh _ (hτS z hz).1 (hτS z hz).2
  have hgraph : ∀ x ∈ E0Spear.spear v R, (e.symm x ∈ Sig ↔ x.1 = τS x.2) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hτS x.2 hx.2
    constructor
    · intro hxS
      rcases le_total x.1 (τS x.2) with h | h
      · exact huniq x.2 _ _ hx h1 h hxS h2
      · exact (huniq x.2 _ _ h1 hx h h2 hxS).symm
    · intro hx1
      have : x = (τS x.2, x.2) := Prod.ext hx1 rfl
      rw [this]; exact h2
  refine ⟨R, τS, hR, min_le_left _ _, fun z hz => ?_, hpos, hgraph⟩
  -- continuity
  have hz' := mem_closedBall_zero_iff.1 hz
  have hhalf : ∀ z : ℂ, ‖z‖ ≤ R → v + ‖z‖ / 2 ≤ v + 2 * R := fun z hz => by linarith [norm_nonneg z]
  have hcont : ∀ t, v + 2 * R ≤ t → ContinuousOn (fun z : ℂ => e.symm (t, z)) (Metric.closedBall 0 R) := fun t ht =>
    e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z hz => hs (hmem t z (mem_closedBall_zero_iff.1 hz) ((hhalf z (mem_closedBall_zero_iff.1 hz)).trans ht))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · by_cases hat : a < v + 2 * R
    · exact eventually_nhdsWithin_of_forall fun z' hz'' => hat.trans (hpos z' (mem_closedBall_zero_iff.1 hz''))
    push Not at hat
    have hnot : e.symm (a, z) ∉ C.Jplus ⊤ Sig := by
      intro h
      have hin : e.symm (a, z) ∈ Sig := by
        rw [← hJJ]; exact ⟨h, _, (hτS z hz').2, le_vertical hM he hs hz' ((hhalf z hz').trans hat) ha.le⟩
      have h1 : a = τS z := (hgraph _ (hmem a z hz' ((hhalf z hz').trans hat))).1 hin
      linarith
    filter_upwards [hcont a hat z hz (hJp.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin] with z' h1 h2
    have h2' := mem_closedBall_zero_iff.1 h2
    by_contra hle
    push Not at hle
    exact h1 ⟨_, (hτS z' h2').2, le_vertical hM he hs h2' ((hhalf z' h2').trans (hpos z' h2').le) hle⟩
  · have hbt : v + 2 * R ≤ b := ((hpos z hz').trans hb).le
    have hnot : e.symm (b, z) ∉ C.Jminus ⊤ Sig := by
      intro h
      have hin : e.symm (b, z) ∈ Sig := by
        rw [← hJJ]; exact ⟨⟨_, (hτS z hz').2, le_vertical hM he hs hz' ((hhalf z hz').trans (hpos z hz').le) hb.le⟩, h⟩
      have h1 : b = τS z := (hgraph _ (hmem b z hz' ((hhalf z hz').trans hbt))).1 hin
      linarith
    filter_upwards [hcont b hbt z hz (hJm.isOpen_compl.mem_nhds hnot), self_mem_nhdsWithin] with z' h1 h2
    have h2' := mem_closedBall_zero_iff.1 h2
    by_contra hle
    push Not at hle
    exact h1 ⟨_, (hτS z' h2').2, le_vertical hM he hs h2' ((hhalf z' h2').trans hbt) hle⟩

end Graph

/-! ## 4. Smooth surfaces, and the smoothness of the graph -/

section Implicit

/-- **The implicit function theorem, in the form used**: a function `τ`, continuous at `z₀`, whose graph is near `z₀` in the zero set of a `C^n`
function `F` with `∂F/∂τ ≠ 0`, is `C^n` at `z₀`. -/
theorem contDiffAt_implicit {n : ℕ∞ω} (hn : n ≠ 0) {F : ℝ × ℂ → ℝ} {τ : ℂ → ℝ} {z₀ : ℂ} (hF : ContDiffAt ℝ n F (τ z₀, z₀))
    (hd : fderiv ℝ F (τ z₀, z₀) (1, 0) ≠ 0) (hτ : ContinuousAt τ z₀) (h0 : ∀ᶠ z in 𝓝 z₀, F (τ z, z) = 0) : ContDiffAt ℝ n τ z₀ := by
  set L := fderiv ℝ F (τ z₀, z₀) with hL
  have hFd : HasFDerivAt F L (τ z₀, z₀) := (hF.differentiableAt hn).hasFDerivAt
  set Λ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := L.prod (ContinuousLinearMap.snd ℝ ℝ ℂ) with hΛ
  have hinj : Injective Λ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have hb : b = 0 := congrArg Prod.snd h
    subst hb
    have h1 : L (a, 0) = 0 := congrArg Prod.fst h
    have h2 : L (a, 0) = a * L (1, 0) := by
      rw [← smul_eq_mul, ← map_smul]; congr 1; simp
    rw [h2] at h1
    rw [(mul_eq_zero.1 h1).resolve_right hd]; rfl
  set E : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := (LinearEquiv.ofInjectiveEndo Λ.toLinearMap hinj).toContinuousLinearEquiv with hE
  have hE' : (E : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) = Λ := by ext v <;> rfl
  set Φ : ℝ × ℂ → ℝ × ℂ := fun w => (F w, w.2) with hΦ
  have hΦc : ContDiffAt ℝ n Φ (τ z₀, z₀) := hF.prodMk contDiffAt_snd
  have hΦd : HasFDerivAt Φ (E : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (τ z₀, z₀) := by rw [hE']; exact hFd.prodMk hasFDerivAt_snd
  obtain ⟨k, hk, -, hkl, -⟩ := exists_local_inverse hn hΦc hΦd
  have hz0 : Φ (τ z₀, z₀) = (0, z₀) := Prod.ext h0.self_of_nhds rfl
  rw [hz0] at hk
  have h1 : ContDiffAt ℝ n (fun z : ℂ => (k (0, z)).1) z₀ :=
    contDiffAt_fst.comp z₀ (hk.comp z₀ (contDiffAt_const.prodMk contDiffAt_id))
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ContinuousAt (fun z : ℂ => (τ z, z)) z₀ := hτ.prodMk continuousAt_id
  filter_upwards [h0, h2.eventually hkl] with z h3 h4
  have h5 : Φ (τ z, z) = (0, z) := Prod.ext h3 rfl
  rw [h5] at h4
  rw [h4]

/-- **A `C^1` surface through a point of the axis that is a graph near it, with `τ(ru) − τ(0) ≤ r/2` along the rays, is transverse to the axis.** The
bound is what acausality gives. If the axis were tangent, `τ` would have an infinite slope at the centre in two opposite directions, so by the bound
it would take on both sides, near the centre, one same value below `τ(0)`; but in the direction `u` across the surface each value is taken once. -/
theorem fderiv_axis_ne_zero {F : ℝ × ℂ → ℝ} {τ : ℂ → ℝ} (hF : ContDiffAt ℝ 1 F (τ 0, 0)) (hd : fderiv ℝ F (τ 0, 0) ≠ 0)
    (hτ : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt τ z) (h0 : ∀ᶠ z in 𝓝 (0 : ℂ), F (τ z, z) = 0)
    (hslope : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ u : ℂ, ‖u‖ = 1 → τ (r * u) - τ 0 ≤ r / 2) : fderiv ℝ F (τ 0, 0) (1, 0) ≠ 0 := by
  intro hA
  -- a unit vector across the surface
  obtain ⟨u, hu, hNu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ fderiv ℝ F (τ 0, 0) (0, u) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hd (ContinuousLinearMap.ext fun v => ?_)
    have h5 : v = v.1 • ((1, 0) : ℝ × ℂ) + ‖v.2‖ • ((0, (‖v.2‖⁻¹ : ℝ) • v.2) : ℝ × ℂ) := by
      refine Prod.ext (by simp) ?_
      by_cases hv : v.2 = 0
      · simp [hv]
      · have : ‖v.2‖ ≠ 0 := norm_ne_zero_iff.2 hv
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, smul_smul]
        rw [mul_inv_cancel₀ this, one_smul]
    rw [h5, map_add, map_smul, map_smul, hA]
    by_cases hv : v.2 = 0
    · simp [hv]
    · rw [hcon _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])]; simp
  set N := fderiv ℝ F (τ 0, 0) with hN
  set c := N (0, u) with hc
  -- near the point the derivative in the direction `u` does not vanish
  have hF1d : ContinuousAt (fun w => fderiv ℝ F w (0, u)) (τ 0, 0) :=
    (hF.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have hev : ∀ᶠ w in 𝓝 ((τ 0, 0) : ℝ × ℂ), DifferentiableAt ℝ F w ∧ fderiv ℝ F w (0, u) ≠ 0 :=
    ((hF.eventually (by simp)).mono fun w h => h.differentiableAt one_ne_zero).and (hF1d.eventually_ne hNu)
  have hlo : ∀ᶠ w in 𝓝 ((τ 0, 0) : ℝ × ℂ), ‖F w - F (τ 0, 0) - N (w - (τ 0, 0))‖ ≤ |c| / 2 * ‖w - (τ 0, 0)‖ :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.def (by positivity)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and hlo)
  have hτ0 : ContinuousAt τ 0 := hτ.self_of_nhds
  have hg : ContinuousAt (fun z : ℂ => (τ z, z)) 0 := hτ0.prodMk continuousAt_id
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff_ball.1 (hτ.and (h0.and (hg.eventually (Metric.ball_mem_nhds _ hδ))))
  obtain ⟨r, ⟨hr0, hrη⟩, hrs⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo 0 η from Ioo_mem_nhdsGT hη).and hslope).exists
  have hin : ∀ x : ℝ, |x| ≤ r → (x : ℂ) * u ∈ Metric.ball (0 : ℂ) η := fun x hx => by
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  have hF00 : F (τ 0, 0) = 0 := h0.self_of_nhds
  -- on both sides the graph goes down
  have hdown : ∀ σ : ℝ, |σ| = 1 → τ (((σ * r : ℝ) : ℂ) * u) < τ 0 := fun σ hσ => by
    have hx : |σ * r| = r := by rw [abs_mul, hσ, one_mul, abs_of_pos hr0]
    obtain ⟨-, h1, h2⟩ := hηb _ (hin _ hx.le)
    have h3 := (hball _ h2).2
    rw [h1, hF00] at h3
    have h4 : ((τ (((σ * r : ℝ) : ℂ) * u), ((σ * r : ℝ) : ℂ) * u) : ℝ × ℂ) - (τ 0, 0) =
        (τ (((σ * r : ℝ) : ℂ) * u) - τ 0) • ((1, 0) : ℝ × ℂ) + (σ * r) • ((0, u) : ℝ × ℂ) := by
      refine Prod.ext (by simp) ?_
      simp only [Prod.snd_sub, sub_zero, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Complex.real_smul]
    have h5 : N ((τ (((σ * r : ℝ) : ℂ) * u), ((σ * r : ℝ) : ℂ) * u) - (τ 0, 0)) = σ * r * c := by
      rw [h4, map_add, map_smul, map_smul, hA, smul_zero, zero_add, smul_eq_mul]
    have h6 : ‖((τ (((σ * r : ℝ) : ℂ) * u), ((σ * r : ℝ) : ℂ) * u) : ℝ × ℂ) - (τ 0, 0)‖ = max |τ (((σ * r : ℝ) : ℂ) * u) - τ 0| r := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, hx]
    rw [h5, h6, sub_self, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul, hx] at h3
    have hc0 : 0 < |c| := abs_pos.2 hNu
    have h7 : 2 * r ≤ max |τ (((σ * r : ℝ) : ℂ) * u) - τ 0| r := by
      by_contra h
      push Not at h
      have := mul_lt_mul_of_pos_left h (half_pos hc0)
      nlinarith
    have h8 : 2 * r ≤ |τ (((σ * r : ℝ) : ℂ) * u) - τ 0| := by
      rcases le_max_iff.1 h7 with h | h
      · exact h
      · linarith
    have h9 : τ (((σ * r : ℝ) : ℂ) * u) - τ 0 ≤ r / 2 := by
      have := hrs ((σ : ℂ) * u) (by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, hσ])
      rwa [← mul_assoc, ← Complex.ofReal_mul, mul_comm r σ] at this
    by_contra h
    push Not at h
    rw [abs_of_nonneg (by linarith)] at h8
    linarith
  have hp := hdown 1 (by simp)
  have hm := hdown (-1) (by simp)
  rw [one_mul] at hp
  rw [neg_one_mul] at hm
  -- a common value on the two sides
  set m := max (τ ((r : ℂ) * u)) (τ (((-r : ℝ) : ℂ) * u)) with hmdef
  have hm0 : m < τ 0 := max_lt hp hm
  have hcont : ContinuousOn (fun x : ℝ => τ ((x : ℂ) * u)) (Icc (-r) r) := fun x hx =>
    (ContinuousAt.comp (g := τ) (f := fun x : ℝ => (x : ℂ) * u) (hηb _ (hin x (abs_le.2 hx))).1 (by fun_prop)).continuousWithinAt
  have hτz : τ (((0 : ℝ) : ℂ) * u) = τ 0 := by simp
  obtain ⟨x₁, hx₁, hx₁m⟩ : m ∈ (fun x : ℝ => τ ((x : ℂ) * u)) '' Icc 0 r :=
    intermediate_value_Icc' hr0.le (hcont.mono (Icc_subset_Icc (by linarith) le_rfl)) ⟨le_max_left _ _, by rw [hτz]; exact hm0.le⟩
  obtain ⟨x₂, hx₂, hx₂m⟩ : m ∈ (fun x : ℝ => τ ((x : ℂ) * u)) '' Icc (-r) 0 :=
    intermediate_value_Icc (by linarith) (hcont.mono (Icc_subset_Icc le_rfl hr0.le)) ⟨le_max_right _ _, by rw [hτz]; exact hm0.le⟩
  have hx₁0 : x₁ ≠ 0 := fun h => by rw [h] at hx₁m; exact hm0.ne (hx₁m.symm.trans hτz)
  have hlt : x₂ < x₁ := lt_of_le_of_lt hx₂.2 (lt_of_le_of_ne hx₁.1 (Ne.symm hx₁0))
  have ha₁ : |x₁| ≤ r := abs_le.2 ⟨by linarith [hx₁.1], hx₁.2⟩
  have ha₂ : |x₂| ≤ r := abs_le.2 ⟨hx₂.1, by linarith [hx₂.2]⟩
  obtain ⟨-, b1, b2⟩ := hηb _ (hin x₁ ha₁)
  obtain ⟨-, c1, c2⟩ := hηb _ (hin x₂ ha₂)
  simp only at hx₁m hx₂m
  rw [hx₁m] at b1 b2
  rw [hx₂m] at c1 c2
  -- Rolle's theorem on the segment between them
  have hseg : ∀ x ∈ Icc x₂ x₁, ((m, (x : ℂ) * u) : ℝ × ℂ) ∈ Metric.ball ((τ 0, 0) : ℝ × ℂ) δ := fun x hx => by
    rw [Prod.dist_eq, max_lt_iff] at b2 c2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨b2.1, ?_⟩
    have b3 := b2.2
    have c3 := c2.2
    simp only [dist_zero_right, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs] at b3 c3 ⊢
    exact abs_lt.2 ⟨by linarith [hx.1, (abs_lt.1 c3).1], by linarith [hx.2, (abs_lt.1 b3).2]⟩
  have hder : ∀ x ∈ Icc x₂ x₁, HasDerivAt (fun x : ℝ => F (m, (x : ℂ) * u)) (fderiv ℝ F (m, (x : ℂ) * u) (0, u)) x := fun x hx => by
    have h1 : HasDerivAt (fun x : ℝ => ((m, (x : ℂ) * u) : ℝ × ℂ)) (0, u) x :=
      (hasDerivAt_const x m).prodMk (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const u)
    exact (hball _ (hseg x hx)).1.1.hasFDerivAt.comp_hasDerivAt x h1
  obtain ⟨x, hx, hx0⟩ := exists_hasDerivAt_eq_zero hlt (fun x hx => (hder x hx).continuousAt.continuousWithinAt) (by rw [b1, c1])
    fun x hx => hder x (Ioo_subset_Icc_self hx)
  exact (hball _ (hseg x (Ioo_subset_Icc_self hx))).1.2 hx0

end Implicit

section Surface

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **Near `x` the set `Σ` is a surface of class `C^n`**: in a chart into some model `𝔼_α`, in the printed coordinates `(t, r e^{iθ})`, the zero set of
a `C^n` function with a differential that is not zero. The charts into the models are the smooth structure of an `𝔼_{≥0}`-manifold (l.395,
`GX.IsomFamily.isManifold_eChartedSpace`), at the singular points too. -/
def IsSurfaceAt (n : ℕ∞ω) (Sig : Set M) (x : M) : Prop := ∃ (a : AIdx) (e : OpenPartialHomeomorph M (ℝ × ℂ)), IsEChart a e ∧ x ∈ e.source ∧
  ∃ F : ℝ × ℂ → ℝ, ContDiffAt ℝ n F (e x) ∧ fderiv ℝ F (e x) ≠ 0 ∧ ∀ᶠ y in 𝓝 x, (y ∈ Sig ↔ F (e y) = 0)

/-- **Near the regular point `x` the set `Σ` is a surface of class `C^n`, space-like at `x`**: in a flat chart into `𝕄`, the zero set of a `C^n`
function, and all the tangent vectors at `x`, the kernel of its differential, are space-like (`BTZ_1.tex:227`). It is used only off the axis, for a `Σ`
that is not smooth everywhere. -/
def IsSpacelikeAt (n : ℕ∞ω) (Sig : Set M) (x : M) : Prop := ∃ c ∈ aeAtlas 𝐆 𝐗 M, x ∈ c.source ∧
  ∃ G : 𝐗 → ℝ, ContDiffAt ℝ n G (c x) ∧ fderiv ℝ G (c x) ≠ 0 ∧ (∀ᶠ y in 𝓝 x, (y ∈ Sig ↔ G (c y) = 0)) ∧
    ∀ v : 𝐗, v ≠ 0 → fderiv ℝ G (c x) v = 0 → 0 < Causal.Flat.minkQ v

/-- **A surface of class `C^n`** of an `𝔼_{≥0}`-manifold: a hypersurface of class `C^n` of the smooth 3-manifold `M`. -/
def IsSurface (n : ℕ∞ω) (Sig : Set M) : Prop := ∀ x ∈ Sig, IsSurfaceAt n Sig x

/-- The equation of a surface can be read in any chart. -/
theorem IsSurfaceAt.exists_eq {n : ℕ∞ω} (hn : n ≠ 0) {Sig : Set M} {b : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart b e) {w : ℝ × ℂ}
    (hw : w ∈ e.target) (h : IsSurfaceAt n Sig (e.symm w)) :
    ∃ F : ℝ × ℂ → ℝ, ContDiffAt ℝ n F w ∧ fderiv ℝ F w ≠ 0 ∧ ∀ᶠ y in 𝓝 w, (e.symm y ∈ Sig ↔ F y = 0) := by
  obtain ⟨a, e', he', hx', F, hF, hFd, hFS⟩ := h
  have hD := diffeoAt_charts (φ := (id : M → M)) isAEMorphism_id (Homeomorph.refl M).isLocalHomeomorph he he' (e.map_target hw) hx'
  rw [e.right_inv hw] at hD
  obtain ⟨hD1, L, hL⟩ := hD
  refine ⟨F ∘ (e' ∘ id ∘ e.symm), ContDiffAt.comp w hF (hD1.of_le le_top), ?_, (e.continuousAt_symm hw).eventually hFS⟩
  have h2 := HasFDerivAt.comp w (hF.differentiableAt hn).hasFDerivAt hL
  rw [h2.fderiv]
  intro h3
  refine hFd (ContinuousLinearMap.ext fun w => ?_)
  have h4 := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (L.symm w)) h3
  simpa using h4

theorem IsSurfaceAt.of_le {m n : ℕ∞ω} (hmn : m ≤ n) {Sig : Set M} {x : M} (h : IsSurfaceAt n Sig x) : IsSurfaceAt m Sig x := by
  obtain ⟨a, e, he, hx, F, hF, h⟩ := h
  exact ⟨a, e, he, hx, F, hF.of_le hmn, h⟩

/-- A flat chart of `M`, read in a chart into a model, is the flat chart of the model up to an isometry. -/
theorem exists_flat_eq {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) {x : M} (hx : x ∈ e.source) (hx0 : (e x).2 ≠ 0)
    {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) (hxc : x ∈ c.source) : ∃ h : 𝐆, ∀ᶠ w in 𝓝 (e x), c (e.symm w) = h • flat a (e x) w := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have hfm : IsAEMorphism 𝐆 𝐗 f := he
  have hfo : IsOpenEmbedding f := (eCoord a).symm.isOpenEmbedding.comp
    (e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding)
  haveI : LocallyConnectedSpace (EAll a) := (isSpacetime_model a).isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace S := hfo.locallyConnectedSpace
  set y₀ : S := ⟨x, hx⟩ with hy₀
  have hxR : x ∈ Reg 𝐆 𝐗 M := mem_support.2 ⟨c, hc, hxc⟩
  have hyR : y₀ ∈ Reg 𝐆 𝐗 S := by rw [reg_opensSingular]; exact hxR
  obtain ⟨c₀, hc₀, c', hc', h0, h1, g, hg⟩ := exists_charts hfm hfo hyR
  obtain ⟨c₁, hc₁, c₂, hc₂, h2, h3, g', hg'⟩ := exists_charts (isAEMorphism_opensSingular_val S) S.isOpen.isOpenEmbedding_subtypeVal hyR
  obtain ⟨k, hk⟩ := eventually_chart_eq hc₀ hc₁ h0 h2
  obtain ⟨k', hk'⟩ := eventually_chart_eq hc₂ hc h3 hxc
  have hcoord : ∀ y : S, eCoord a (f y) = e y := fun y => (eCoord a).apply_symm_apply _
  obtain ⟨j, hj⟩ := flat_chart (x := f y₀) (by rw [hcoord]; exact hx0) hc' h1
  refine ⟨k' * g' * k * g⁻¹ * j⁻¹, ?_⟩
  have hall : ∀ᶠ y in 𝓝 x, c y = (k' * g' * k * g⁻¹ * j⁻¹) • flat a (e x) (e y) := by
    have hval : 𝓝 x = map (Subtype.val : S → M) (𝓝 y₀) := (S.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq y₀).symm
    rw [hval, eventually_map]
    filter_upwards [hg, hg', hk, continuous_subtype_val.continuousAt.eventually hk', hfm.continuous.continuousAt.eventually hj] with y a1 a2 a3 a4 a5
    rw [hcoord, hcoord] at a5
    rw [show flat a (e x) (e y) = j • c' (f y) from a5, a1, a4, a2, a3]
    simp only [mul_smul, inv_smul_smul]
  have hT : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := (e.continuousAt_symm (e.map_source hx)).tendsto; rwa [e.left_inv hx] at this
  filter_upwards [hT.eventually hall, e.open_target.mem_nhds (e.map_source hx)] with w h4 h5
  rw [h4, e.right_inv h5]

/-- The same map: its differential is invertible, and carries the printed metric to that of `𝕄`. -/
theorem exists_fderiv_chart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) {x : M} (hx : x ∈ e.source) (hx0 : (e x).2 ≠ 0)
    {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) (hxc : x ∈ c.source) : ContDiffAt ℝ ω (fun w => c (e.symm w)) (e x) ∧
      ∃ L : (ℝ × ℂ) ≃L[ℝ] 𝐗, HasFDerivAt (fun w => c (e.symm w)) (L : (ℝ × ℂ) →L[ℝ] 𝐗) (e x) ∧ ∀ v, Causal.Flat.minkQ (L v) = ds2 a (e x) v := by
  obtain ⟨h, hh⟩ := exists_flat_eq he hx hx0 hc hxc
  have hsl := div_self_mem_slit hx0
  have hsm : (fun v : 𝐗 => h • v) = fun v => (h : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.toContinuousLinearEquiv v + h • (0 : 𝐗) := by
    funext v
    have := Causal.Flat.isom_sub (h : 𝐗 ≃ᵃ[ℝ] 𝐗) 0 v
    rw [sub_zero] at this
    rw [Causal.Flat.isom_smul_def, Causal.Flat.isom_smul_def, eq_comm]
    exact (sub_eq_iff_eq_add.1 this).symm
  obtain ⟨K, hK⟩ := exists_equiv_fderiv_flat a hx0 hsl
  set H := (h : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.toContinuousLinearEquiv with hH
  have h1 : HasFDerivAt (fun v : 𝐗 => h • v) (H : 𝐗 →L[ℝ] 𝐗) (flat a (e x) (e x)) := by
    rw [hsm]; exact H.hasFDerivAt.add_const _
  refine ⟨?_, K.trans H, (h1.comp (e x) hK).congr_of_eventuallyEq hh, fun v => ?_⟩
  · exact ((diffeoAt_smul h _).1.comp (e x) (contDiffAt_flat a hx0 hsl)).congr_of_eventuallyEq hh
  · show Causal.Flat.minkQ ((h : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (K v)) = _
    rw [Causal.Flat.minkQ_isom_linear, ← minkQ_fderiv_flat a hx0 hsl v, hK.fderiv]; rfl

/-- The vertical direction `∂_τ` of `𝔼₀` is light-like. -/
theorem ds2_vertical (p : ℝ × ℂ) : ds2 none p (1, 0) = 0 := by simp [ds2, ds2Cyl, cylDiff]

/-- **Off the axis, the graph is `C^n` where `Σ` is a space-like surface of class `C^n`** (l.728–729): the vertical lines are light-like, hence
transverse to `Σ`. -/
theorem contDiffAt_of_spacelike {n : ℕ∞ω} (hn : n ≠ 0) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {Sig : Set M} {τ : ℂ → ℝ}
    {z : ℂ} (hz : z ≠ 0) (ht : ((τ z, z) : ℝ × ℂ) ∈ e.target) (hτ : ContinuousAt τ z) (hS : ∀ᶠ z' in 𝓝 z, e.symm (τ z', z') ∈ Sig)
    (h : IsSpacelikeAt n Sig (e.symm (τ z, z))) : ContDiffAt ℝ n τ z := by
  obtain ⟨c, hc, hxc, G, hG, -, hGS, hsp⟩ := h
  have hex : e (e.symm (τ z, z)) = (τ z, z) := e.right_inv ht
  obtain ⟨h1, L, hL, hLQ⟩ := exists_fderiv_chart he (e.map_target ht) (by rw [hex]; exact hz) hc hxc
  rw [hex] at h1 hL hLQ
  have hFd := (hG.differentiableAt hn).hasFDerivAt.comp (τ z, z) hL
  refine contDiffAt_implicit hn (F := fun w => G (c (e.symm w))) (hG.comp (τ z, z) (h1.of_le le_top)) ?_ hτ ?_
  · rw [show fderiv ℝ (fun w => G (c (e.symm w))) (τ z, z) = _ from hFd.fderiv]
    intro h2
    have h3 := hsp (L (1, 0)) (fun h4 => by
      have h5 : ((1, 0) : ℝ × ℂ) = 0 := L.injective (by rw [h4, map_zero])
      exact one_ne_zero (congrArg Prod.fst h5)) h2
    rw [hLQ, ds2_vertical] at h3
    exact lt_irrefl _ h3
  · have hT : Tendsto (fun z' : ℂ => e.symm (τ z', z')) (𝓝 z) (𝓝 (e.symm (τ z, z))) :=
      ContinuousAt.comp (f := fun z' : ℂ => ((τ z', z') : ℝ × ℂ)) (e.continuousAt_symm ht) (hτ.prodMk continuousAt_id)
    filter_upwards [hS, hT.eventually hGS] with z' h2 h3 using h3.1 h2

/-- On a ray from the axis, `(τ, r u) ≤ (τ', r' u)` as soon as `0 ≤ r' − r ≤ 2(τ' − τ)`. -/
theorem le_ray {u : ℂ} (hu : ‖u‖ = 1) {τ τ' r r' : ℝ} (hr : 0 ≤ r) (hrr : r ≤ r') (h : r' - r ≤ 2 * (τ' - τ)) :
    E0.Le ((τ, (r : ℂ) * u) : E0) (τ', (r' : ℂ) * u) := by
  have hue : u = Complex.exp (Complex.arg u * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I u; rw [hu] at this; simpa using this.symm
  have e : ∀ (τ : ℝ) {r : ℝ}, 0 ≤ r → E0.rad ((τ, (r : ℂ) * u) : E0) = r := fun τ r hr => by
    simp only [E0.rad, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hr' := hr.trans hrr
  refine E0.le_iff_closed.2 ⟨Complex.arg u, Complex.arg u, ?_, ?_, ?_, ?_, ?_⟩
  · unfold E0.Polar; rw [e τ hr]; exact congrArg (fun w => (r : ℂ) * w) hue
  · unfold E0.Polar; rw [e τ' hr']; exact congrArg (fun w => (r' : ℂ) * w) hue
  · simp only; linarith
  · rw [e τ hr, e τ' hr']; exact hrr
  · rw [e τ hr, e τ' hr']
    simp only [sub_self]
    nlinarith

/-- **Acausality bounds the slope of the graph along the rays from the axis by `1/2`.** -/
theorem slope_le (hM : IsSpacetime C) {Sig : Set M} (hac : C.IsAcausal Sig) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {v R : ℝ}
    (hs : E0Spear.spear v R ⊆ e.target) {τ : ℂ → ℝ} (hg : ∀ z : ℂ, ‖z‖ ≤ R → ((τ z, z) : ℝ × ℂ) ∈ E0Spear.spear v R ∧ e.symm (τ z, z) ∈ Sig)
    {u : ℂ} {r : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r) (hrR : r ≤ R) : τ (r * u) - τ 0 ≤ r / 2 := by
  have hnorm : ‖(r : ℂ) * u‖ = r := by rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  by_contra hcon
  push Not at hcon
  obtain ⟨a1, a2⟩ := hg 0 (by rw [norm_zero]; linarith)
  obtain ⟨b1, b2⟩ := hg (r * u) (by rw [hnorm]; exact hrR)
  have h1 := le_ray (τ := τ 0) (τ' := τ (r * u)) hu le_rfl hr.le (by linarith)
  rw [Complex.ofReal_zero, zero_mul] at h1
  have h3 : C.le ⊤ (e.symm (τ 0, 0)) (e.symm (τ (r * u), r * u)) :=
    le_of_chart hM he (O := ⟨e.target, e.open_target⟩) subset_rfl (hs a1) (hs b1) (E0Spear.le_of_le_top_of_mem_spear hs a1 b1 (E0.le_top_iff.2 h1))
  have h4 := e.symm.injOn (hs a1) (hs b1) (hac _ a2 _ b2 h3)
  have h5 : ‖(0 : ℂ)‖ = ‖(r : ℂ) * u‖ := congrArg norm (congrArg Prod.snd h4)
  rw [hnorm, norm_zero] at h5
  exact hr.ne h5

/-- **The graph is of class `C^n` near the axis if `Σ` is a surface of class `C^n`.** Nothing is asked on the tangent vectors of `Σ`: acausality is
enough. The disc is the same for all `n`. -/
theorem exists_contDiffAt (hM : IsSpacetime C) {Sig : Set M} (hac : C.IsAcausal Sig) {e : OpenPartialHomeomorph M (ℝ × ℂ)}
    (he : IsEChart none e) {v R : ℝ} (hR : 0 < R) (hs : E0Spear.spear v R ⊆ e.target) {τ : ℂ → ℝ} (hτ : ContinuousOn τ (Metric.closedBall 0 R))
    (hg : ∀ z : ℂ, ‖z‖ ≤ R → ((τ z, z) : ℝ × ℂ) ∈ E0Spear.spear v R ∧ e.symm (τ z, z) ∈ Sig) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ∞ω, n ≠ 0 → IsSurface n Sig → ∀ z : ℂ, ‖z‖ < δ → ContDiffAt ℝ n τ z := by
  by_cases hS1 : IsSurface 1 Sig
  swap
  · exact ⟨1, one_pos, fun n hn h => absurd (fun x hx => (h x hx).of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)) hS1⟩
  have hball : ∀ z : ℂ, ‖z‖ < R → ContinuousAt τ z := fun z hz =>
    (hτ z (mem_closedBall_zero_iff.2 hz.le)).continuousAt (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz))
  have hin : ∀ z : ℂ, ‖z‖ < R → ∀ᶠ z' in 𝓝 z, ‖z'‖ < R := fun z hz => continuous_norm.continuousAt.eventually (isOpen_Iio.mem_nhds hz)
  have hzero : ‖(0 : ℂ)‖ < R := by rwa [norm_zero]
  have hon : ∀ z : ℂ, ‖z‖ < R → ∀ F : ℝ × ℂ → ℝ, (∀ᶠ y in 𝓝 ((τ z, z) : ℝ × ℂ), (e.symm y ∈ Sig ↔ F y = 0)) → ∀ᶠ z' in 𝓝 z, F (τ z', z') = 0 :=
    fun z hz F hF => by
      filter_upwards [((hball z hz).prodMk continuousAt_id).eventually hF, hin z hz] with z' h1 h2 using h1.1 (hg z' h2.le).2
  -- class `C^1` near the centre
  have h1 : ContDiffAt ℝ 1 τ 0 := by
    obtain ⟨F, hF, hFd, hFS⟩ := (hS1 _ (hg 0 hzero.le).2).exists_eq one_ne_zero he (hs (hg 0 hzero.le).1)
    refine contDiffAt_implicit one_ne_zero hF (fderiv_axis_ne_zero hF hFd ((hin 0 hzero).mono hball) (hon 0 hzero F hFS) ?_) (hball 0 hzero) (hon 0 hzero F hFS)
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr u hu
    exact slope_le hM hac he hs hg hu hr.1 hr.2.le
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((h1.eventually (by simp)).and (hin 0 hzero))
  refine ⟨δ, hδ, fun n hn hS z hz => ?_⟩
  obtain ⟨h2, h3⟩ := hb z (mem_ball_zero_iff.2 hz)
  obtain ⟨F, hF, hFd, hFS⟩ := (hS _ (hg z h3.le).2).exists_eq hn he (hs (hg z h3.le).1)
  refine contDiffAt_implicit hn hF (fun h4 => hFd (ContinuousLinearMap.ext fun w => ?_)) (hball z h3) (hon z h3 F hFS)
  -- the graph is differentiable at `z`, so `∂F/∂τ = 0` would give `dF = 0`
  have h5 : HasFDerivAt (fun z : ℂ => F (τ z, z)) ((fderiv ℝ F (τ z, z)).comp ((fderiv ℝ τ z).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
    HasFDerivAt.comp z (hF.differentiableAt hn).hasFDerivAt ((h2.differentiableAt one_ne_zero).hasFDerivAt.prodMk (hasFDerivAt_id z))
  have h6 := congrArg (fun T : ℂ →L[ℝ] ℝ => T w.2) (h5.unique ((hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq (hon z h3 F hFS)))
  have h7 : fderiv ℝ F (τ z, z) (fderiv ℝ τ z w.2, w.2) = 0 := h6
  have h8 : ∀ t : ℝ, fderiv ℝ F (τ z, z) (t, w.2) = fderiv ℝ F (τ z, z) (0, w.2) := fun t => by
    have : ((t, w.2) : ℝ × ℂ) = t • ((1, 0) : ℝ × ℂ) + (0, w.2) := by simp
    rw [this, map_add, map_smul, h4, smul_zero, zero_add]
  show fderiv ℝ F (τ z, z) (w.1, w.2) = 0
  rw [h8, ← h8 (fderiv ℝ τ z w.2), h7]

end Surface

/-! ## 5. `btzlem:add_BTZ_param` -/

section Main

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- `φ : S → J⁺((v, 0, 0)) ∩ {r ≤ R}` is **a spear neighbourhood around `Δ` of vertex `p` and radius `R`**, with its isomorphism: the definition of
l.611–617 (`GX.EGeZeroSpears.IsSpearNbhd`), for this `φ`. -/
structure IsSpearMap (C : Causal.Causality M) (Δ : Set M) (p : M) {v R : ℝ} {S : Set M} (φ : S ≃ₜ spear v R) : Prop where
  isSpearNbhd : IsSpearNbhd C Δ p R S
  isSingIso : IsSingIso φ
  map_vertex : ∃ h : p ∈ S, (φ ⟨p, h⟩ : Mod0) = vertex v
  frontier_eq : frontier S = pull φ (EGeZeroSpears.head v R ∪ shaft v R)

omit [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] in
/-- **`φ(Σ ∩ S)` is the graph of `τ`** over the closed disc of radius `R`, in the coordinates `(τ, r e^{iθ})` of `𝔼₀`. -/
def IsGraph (Sig : Set M) {v R : ℝ} {S : Set M} (φ : S → spear v R) (τ : ℂ → ℝ) : Prop :=
  (fun q : S => co (φ q)) '' {q | (q : M) ∈ Sig} = (fun z : ℂ => (τ z, z)) '' Metric.closedBall 0 R

/-- **The lemma in a chart** of an open neighbourhood of the spear. -/
theorem exists_chart_graph (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) {Δ : Set M}
    (hΔ : ∃ (q : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ q R U) {p : M} (hp : p ∈ Δ) (hpS : p ∈ C.Iminus ⊤ Sig) :
    ∃ (v ρ : ℝ) (e : OpenPartialHomeomorph M (ℝ × ℂ)) (τ : ℂ → ℝ), 0 < ρ ∧ IsEChart none e ∧ E0Spear.spear v ρ ⊆ e.target ∧ e.symm (v, 0) = p ∧
      ContinuousOn τ (Metric.closedBall 0 ρ) ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → v + 2 * ρ < τ z) ∧
      (∀ x ∈ E0Spear.spear v ρ, (e.symm x ∈ Sig ↔ x.1 = τ x.2)) ∧
      ∀ n : ℕ∞ω, n ≠ 0 → ∀ z : ℂ, ‖z‖ ≤ ρ →
        (IsSurface n Sig → ContDiffAt ℝ n τ z) ∧ (z ≠ 0 → IsSpacelikeAt n Sig (e.symm (τ z, z)) → ContDiffAt ℝ n τ z) := by
  obtain ⟨q, R₁, U, hU⟩ := hΔ
  obtain ⟨v, R₀, e, hR₀, he, hs, rfl⟩ := hasSpearChart_of_mem hM hG hU hp
  obtain ⟨R, τ, hR, hRR, hc, hpos, hg⟩ := exists_graph hM hG hS he hR₀ hs hpS
  have hmem : ∀ z : ℂ, ‖z‖ ≤ R → ((τ z, z) : ℝ × ℂ) ∈ E0Spear.spear v R := fun z hz =>
    ⟨by simp only [E0.fcoord, E0.rad]; linarith [hpos z hz, norm_nonneg z], hz⟩
  have hsR := (E0Spear.spear_mono (le_refl v) hRR).trans hs
  have hgS : ∀ z : ℂ, ‖z‖ ≤ R → ((τ z, z) : ℝ × ℂ) ∈ E0Spear.spear v R ∧ e.symm (τ z, z) ∈ Sig := fun z hz => ⟨hmem z hz, (hg _ (hmem z hz)).2 rfl⟩
  obtain ⟨δ, hδ, hsm⟩ := exists_contDiffAt hM (isAcausal hM hG hS) he hR hsR hc hgS
  set ρ := min (R / 2) (δ / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρR : ρ ≤ R / 2 := min_le_left _ _
  have hρδ : ρ ≤ δ / 2 := min_le_right _ _
  have hsub : E0Spear.spear v ρ ⊆ E0Spear.spear v R := E0Spear.spear_mono le_rfl (by linarith)
  refine ⟨v, ρ, e, τ, hρ0, he, hsub.trans hsR, rfl, hc.mono (Metric.closedBall_subset_closedBall (by linarith)),
    fun z hz => by linarith [hpos z (by linarith)], fun x hx => hg x (hsub hx), fun n hn z hz => ⟨fun hSm => hsm n hn hSm z (by linarith), fun hz0 hSm => ?_⟩⟩
  have hzR : ‖z‖ < R := by linarith
  refine contDiffAt_of_spacelike hn he hz0 (hsR (hmem z hzR.le)) ((hc z (mem_closedBall_zero_iff.2 hzR.le)).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hzR))) ?_ hSm
  filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Iio.mem_nhds hzR)] with z' h
  exact (hgS z' (le_of_lt h)).2

/-- `btzlem:add_BTZ_param`, in the form in which `φ⁻¹` extends to an open neighbourhood of the spear (used at l.1078, l.1601): there are an a.e. morphism `f : W → M`, an open embedding
of an open subset `W` of `𝔼₀`, a vertex `(v, 0, 0)` and a radius `ρ > 0` with the spear of radius `ρ` in `W`, such that for every radius `R ≤ ρ` the
image of the spear is a spear neighbourhood of vertex `p` around `Δ` and `f(w) ∈ Σ` if and only if `w` is on the graph of `τ_Σ`. -/
theorem add_BTZ_param_chart (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) {Δ : Set M}
    (hΔ : ∃ (q : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ q R U) {p : M} (hp : p ∈ Δ) (hpS : p ∈ C.Iminus ⊤ Sig) :
    ∃ (v ρ : ℝ) (W : Opens Mod0) (f : W → M) (τ : ℂ → ℝ), 0 < ρ ∧ IsAEMorphism 𝐆 𝐗 f ∧ IsOpenEmbedding f ∧ spear v ρ ⊆ W ∧
      (∃ h : vertex v ∈ W, f ⟨vertex v, h⟩ = p) ∧ (∀ R, 0 < R → R ≤ ρ → IsSpearNbhd C Δ p R (img f (spear v R))) ∧
      ContinuousOn τ (Metric.closedBall 0 ρ) ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → v + 2 * ρ < τ z) ∧
      (∀ w : W, (w : Mod0) ∈ spear v ρ → (f w ∈ Sig ↔ (co w).1 = τ (co w).2)) ∧
      ∀ n : ℕ∞ω, n ≠ 0 → (IsSurface n Sig → ∀ z : ℂ, ‖z‖ ≤ ρ → ContDiffAt ℝ n τ z) ∧
        ∀ w : W, (w : Mod0) ∈ spear v ρ → (w : Mod0) ∈ Reg 𝐆 𝐗 Mod0 → f w ∈ Sig → IsSpacelikeAt n Sig (f w) → ContDiffAt ℝ n τ (co w).2 := by
  obtain ⟨v, ρ, e, τ, hρ, he, hs, hv, h1, h2, h3, h4⟩ := exists_chart_graph hM hG hS hΔ hp hpS
  have hvW : vertex v ∈ dom e := spear_subset_dom hs (vertex_mem_spear hρ.le le_rfl)
  have hfv : inv e ⟨vertex v, hvW⟩ = p := by show e.symm (co (vertex v)) = p; rw [co_vertex, hv]
  refine ⟨v, ρ, dom e, inv e, τ, hρ, isAEMorphism_inv he, isOpenEmbedding_inv e, spear_subset_dom hs, ⟨hvW, hfv⟩, fun R hR hRρ => ?_, h1, h2,
    fun w hw => h3 _ hw, fun n hn => ⟨fun hSm z hz => (h4 n hn z hz).1 hSm, fun w hw hwR hwS hSm => (h4 n hn _ hw.2).2 (mem_reg_iff0.1 hwR) ?_⟩⟩
  rotate_left
  · have h5 : co (w : Mod0) = (τ (co (w : Mod0)).2, (co (w : Mod0)).2) := Prod.ext ((h3 _ hw).1 hwS) rfl
    rw [← h5]; exact hSm
  have h5 := isSpearNbhd_of_chart hM hG (isAEMorphism_inv he) (isOpenEmbedding_inv e) hR
    (spear_subset_dom ((E0Spear.spear_mono (le_refl v) hRρ).trans hs))
  rw [hfv] at h5
  obtain ⟨q, R₁, U, hU⟩ := hΔ
  rwa [hU.isBTZLine.eq_of_mem hp]

/-- `btzlem:add_BTZ_param` (`BTZ_1.tex:685–691`), for every `𝔼_{≥0}`-manifold. `M` is globally hyperbolic, `Σ` is a Cauchy surface, the BTZ line `Δ` admits a
spear neighbourhood, and `p ∈ Δ ∩ I⁻(Σ)`. For every radius `R` small enough and every `v` there is a spear neighbourhood `φ : S → 𝔼₀` around `Δ`
of vertex `p` and radius `R`, `φ(p) = (v, 0, 0)`, such that `φ(Σ ∩ S)` is the graph of a function `τ_Σ` over the closed disc of radius `R`; `τ_Σ` is
continuous and `τ_Σ > v + 2R`; if `Σ` is a surface of class `C^n`, `n ≥ 1`, then `τ_Σ` is of class `C^n` near the closed disc, its centre
included; and, whatever `Σ` is, off the centre it is so at each point where `Σ` is a space-like surface of class `C^n`. The points of `S` off `Δ` are regular
points of `M`: no massive line meets `S`. -/
theorem add_BTZ_param (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) {Δ : Set M}
    (hΔ : ∃ (q : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ q R U) {p : M} (hp : p ∈ Δ) (hpS : p ∈ C.Iminus ⊤ Sig) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ R, 0 < R → R ≤ ρ → ∀ v : ℝ, ∃ (S : Set M) (φ : S ≃ₜ spear v R) (τ : ℂ → ℝ), IsSpearMap C Δ p φ ∧ IsGraph Sig φ τ ∧
      ContinuousOn τ (Metric.closedBall 0 R) ∧ (∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τ z) ∧
      (∀ q : S, (φ q : Mod0) ∈ Reg 𝐆 𝐗 Mod0 → (q : M) ∈ Reg 𝐆 𝐗 M) ∧
      ∀ n : ℕ∞ω, n ≠ 0 → (IsSurface n Sig → ∀ z : ℂ, ‖z‖ ≤ R → ContDiffAt ℝ n τ z) ∧
        ∀ q : S, (q : M) ∈ Sig → (φ q : Mod0) ∈ Reg 𝐆 𝐗 Mod0 → IsSpacelikeAt n Sig (q : M) → ContDiffAt ℝ n τ (co (φ q)).2 := by
  obtain ⟨v₀, ρ, e, τ, hρ, he, hs, hv, h1, h2, h3, h4⟩ := exists_chart_graph hM hG hS hΔ hp hpS
  refine ⟨ρ, hρ, fun R hR hRρ v => ?_⟩
  -- the chart followed by the translation that sends `v₀` to `v`
  set t₀ := v - v₀ with ht₀
  set k := BTZIsom.paperIsom t₀ 0 with hk
  set e' := e.trans k.toOpenPartialHomeomorph with he'
  have he'c : IsEChart none e' := isEChart_trans he t₀ 0
  have hks : ∀ x : ℝ × ℂ, k.symm x = (x.1 - t₀, x.2) := fun x => by
    rw [Homeomorph.symm_apply_eq, hk, BTZIsom.paperIsom_apply]; simp
  have hsym : ∀ x : ℝ × ℂ, e'.symm x = e.symm (x.1 - t₀, x.2) := fun x => by
    rw [← hks]; rfl
  have hback : ∀ x ∈ E0Spear.spear v R, ((x.1 - t₀, x.2) : ℝ × ℂ) ∈ E0Spear.spear v₀ ρ := fun x hx => by
    have h5 := hx.1
    simp only [E0.fcoord] at h5
    exact ⟨by simp only [E0.fcoord]; show v₀ ≤ x.1 - t₀ - E0.rad x / 2; linarith, hx.2.trans hRρ⟩
  have hs' : E0Spear.spear v R ⊆ e'.target := fun x hx => by
    have h5 : k.symm x ∈ e.target := by rw [hks]; exact hs (hback x hx)
    simpa [he'] using h5
  have hvW : vertex v ∈ dom e' := spear_subset_dom hs' (vertex_mem_spear hR.le le_rfl)
  have hfv : inv e' ⟨vertex v, hvW⟩ = p := by
    show e'.symm (co (vertex v)) = p
    rw [co_vertex, hsym, ← hv]; congr 2; simp only [ht₀]; ring
  obtain ⟨φ, hφ, hφs, hφv, hφi⟩ := exists_isSingIso (isAEMorphism_inv he'c) (isOpenEmbedding_inv e') hR (spear_subset_dom hs')
  have h5 := isSpearNbhd_of_chart hM hG (isAEMorphism_inv he'c) (isOpenEmbedding_inv e') hR (spear_subset_dom hs')
  rw [hfv] at h5 hφv
  have hΔ' : IsBTZLine Δ := by obtain ⟨q, R₁, U, hU⟩ := hΔ; exact hU.isBTZLine
  rw [← hΔ'.eq_of_mem hp] at h5
  have hgr : ∀ q : img (inv e') (spear v R), ((q : M) ∈ Sig ↔ (co (φ q)).1 = τ (co (φ q)).2 + t₀) := fun q => by
    have h6 : e'.symm (co (φ q)) = q := hφs q
    have h7 := h3 _ (hback _ (φ q).2)
    rw [← hsym, h6] at h7
    rw [h7]; exact sub_eq_iff_eq_add
  have hmem : ∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τ z + t₀ := fun z hz => by
    have := h2 z (hz.trans hRρ); simp only [ht₀]; linarith
  have hreg : ∀ q : img (inv e') (spear v R), (φ q : Mod0) ∈ Reg 𝐆 𝐗 Mod0 → (q : M) ∈ Reg 𝐆 𝐗 M := fun q hq => by
    by_contra h6
    have h7 : e'.symm (co (φ q)) = q := hφs q
    have h8 := (he'c.mem_sing_iff none_ne_twoPi (e'.map_target (hs' (φ q).2))).1 (by rw [h7]; exact h6)
    rw [e'.right_inv (hs' (φ q).2)] at h8
    exact mem_reg_iff0.1 hq h8
  refine ⟨_, φ, fun z => τ z + t₀, ⟨h5, hφ, hφv, (frontier_eq_iff hR φ).2 ⟨isClosed_img hM hG (isAEMorphism_inv he'c) (isOpenEmbedding_inv e') hR
    (spear_subset_dom hs'), hφi⟩⟩, ?_, (h1.mono (Metric.closedBall_subset_closedBall hRρ)).add continuousOn_const, hmem, hreg,
    fun n hn => ⟨fun hSm z hz => ((h4 n hn z (hz.trans hRρ)).1 hSm).add contDiffAt_const, fun q hq hqR hSm =>
      ((h4 n hn _ ((φ q).2.2.trans hRρ)).2 (mem_reg_iff0.1 hqR) ?_).add contDiffAt_const⟩⟩
  rotate_left
  · have h6 : e'.symm (co (φ q)) = q := hφs q
    rw [hsym, (hgr q).1 hq, add_sub_cancel_right] at h6
    rw [h6]; exact hSm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨(co (φ q)).2, mem_closedBall_zero_iff.2 (φ q).2.2, Prod.ext ((hgr q).1 hq).symm rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hz' := mem_closedBall_zero_iff.1 hz
    have h6 : co.symm (τ z + t₀, z) ∈ spear v R := by
      show co (co.symm _) ∈ E0Spear.spear v R
      rw [co.apply_symm_apply]
      exact ⟨by simp only [E0.fcoord, E0.rad]; linarith [hmem z hz', norm_nonneg z], hz'⟩
    refine ⟨φ.symm ⟨_, h6⟩, (hgr _).2 ?_, ?_⟩ <;> simp only [φ.apply_symm_apply, co.apply_symm_apply]

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- **« `Σ ∩ S` lies in the shaft » (l.689)**, in the two senses: on the whole of `Σ ∩ S`, `τ > v + R/2`, the lowest value on the shaft; and `Σ` meets the
boundary of `S` in the shaft only, in the points of the graph above the circle `r = R` (l.673, « along a smooth curve on the shaft »). -/
theorem IsGraph.shaft {Sig : Set M} {v R : ℝ} {S : Set M} {φ : S ≃ₜ spear v R} {τ : ℂ → ℝ} (hR : 0 < R) (h : IsGraph Sig φ τ)
    (hpos : ∀ z : ℂ, ‖z‖ ≤ R → v + 2 * R < τ z) : (∀ q : S, (q : M) ∈ Sig → v + R / 2 < (co (φ q)).1) ∧ Sig ∩ pull φ (EGeZeroSpears.head v R ∪ shaft v R) ⊆ pull φ (shaft v R) ∧
      Sig ∩ pull φ (EGeZeroSpears.head v R) = ∅ ∧
      (fun q : S => co (φ q)) '' {q | (q : M) ∈ Sig ∧ (φ q : Mod0) ∈ shaft v R} = (fun z : ℂ => (τ z, z)) '' Metric.sphere 0 R := by
  have hq : ∀ q : S, (q : M) ∈ Sig → ‖(co (φ q)).2‖ ≤ R ∧ (co (φ q)).1 = τ (co (φ q)).2 := fun q hq => by
    obtain ⟨z, hz, hzq⟩ := (h ▸ ⟨q, hq, rfl⟩ : co (φ q) ∈ (fun z : ℂ => (τ z, z)) '' Metric.closedBall 0 R)
    have h1 : co (φ q) = (τ z, z) := hzq.symm
    rw [h1]; exact ⟨mem_closedBall_zero_iff.1 hz, rfl⟩
  have hlow : ∀ q : S, (q : M) ∈ Sig → v + 2 * R < (co (φ q)).1 := fun q hqS => by
    rw [(hq q hqS).2]; exact hpos _ (hq q hqS).1
  have hhead : ∀ q : S, (q : M) ∈ Sig → (φ q : Mod0) ∉ EGeZeroSpears.head v R := fun q hqS hqh => by
    obtain ⟨h1, h2⟩ := mem_head_iff.1 hqh
    linarith [hlow q hqS]
  refine ⟨fun q hqS => by linarith [hlow q hqS], ?_, ?_, ?_⟩
  · rintro q ⟨hqS, hqU, h1 | h1⟩
    · exact absurd h1 (hhead ⟨q, hqU⟩ hqS)
    · exact ⟨hqU, h1⟩
  · exact eq_empty_of_forall_notMem fun q ⟨hqS, hqU, h1⟩ => hhead ⟨q, hqU⟩ hqS h1
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, ⟨hqS, hqs⟩, rfl⟩
      exact ⟨(co (φ q)).2, mem_sphere_zero_iff_norm.2 (mem_shaft_iff.1 hqs).1, Prod.ext (hq q hqS).2.symm rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hz' := mem_sphere_zero_iff_norm.1 hz
      obtain ⟨q, hqS, hqz⟩ := (h ▸ ⟨z, mem_closedBall_zero_iff.2 hz'.le, rfl⟩ : ((τ z, z) : ℝ × ℂ) ∈ (fun q : S => co (φ q)) '' {q | (q : M) ∈ Sig})
      have hqz' : co (φ q) = (τ z, z) := hqz
      exact ⟨q, ⟨hqS, mem_shaft_iff.2 (by rw [hqz']; exact ⟨hz', by show _ ≤ τ z; linarith [hpos z hz'.le]⟩)⟩, hqz⟩

/-- `btzlem:add_BTZ_param` **in the words of l.686–690**, `Σ` being a smooth Cauchy surface: `φ(p) = (−2R, 0, 0)`, the vertex of l.616; `φ(Σ ∩ S)` is the
graph of a function `τ_Σ : 𝔻_R → ℝ₊*`, the restriction of a function that is smooth near each point of the closed disc; and `Σ ∩ S` lies in the shaft. -/
theorem add_BTZ_param_printed (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig) (hSm : IsSurface ∞ Sig)
    {Δ : Set M} (hΔ : ∃ (q : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ q R U) {p : M} (hp : p ∈ Δ) (hpS : p ∈ C.Iminus ⊤ Sig) :
    ∃ (R : ℝ) (S : Set M) (φ : S ≃ₜ spear (-2 * R) R) (τ : ℂ → ℝ), 0 < R ∧ IsSpearMap C Δ p φ ∧ IsGraph Sig φ τ ∧
      (∀ z : ℂ, ‖z‖ ≤ R → 0 < τ z ∧ ContDiffAt ℝ ∞ τ z) ∧ Sig ∩ pull φ (EGeZeroSpears.head (-2 * R) R ∪ shaft (-2 * R) R) ⊆ pull φ (shaft (-2 * R) R) := by
  obtain ⟨ρ, hρ, h⟩ := add_BTZ_param hM hG hS hΔ hp hpS
  obtain ⟨S, φ, τ, h1, h2, -, h3, -, h4⟩ := h ρ hρ le_rfl (-2 * ρ)
  exact ⟨ρ, S, φ, τ, hρ, h1, h2, fun z hz => ⟨by linarith [h3 z hz], (h4 ∞ (by simp)).1 hSm z hz⟩, (h2.shaft hρ h3).2.1⟩

/-- `btzlem:add_BTZ_param` **for a `Σ` that is smooth and space-like at the regular points of `M`** (l.227, l.673, l.728), nothing being asked at the BTZ points: `τ_Σ` is
positive and continuous on the closed disc, and smooth off its centre. At the centre it need not be differentiable (`exists_nonsmooth_center`). -/
theorem add_BTZ_param_spacelike (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {Sig : Set M} (hS : C.IsCauchySurface Sig)
    (hSm : ∀ x ∈ Sig, x ∈ Reg 𝐆 𝐗 M → IsSpacelikeAt ∞ Sig x) {Δ : Set M} (hΔ : ∃ (q : M) (R : ℝ) (U : Set M), IsSpearNbhd C Δ q R U) {p : M}
    (hp : p ∈ Δ) (hpS : p ∈ C.Iminus ⊤ Sig) :
    ∃ (R : ℝ) (S : Set M) (φ : S ≃ₜ spear (-2 * R) R) (τ : ℂ → ℝ), 0 < R ∧ IsSpearMap C Δ p φ ∧ IsGraph Sig φ τ ∧ ContinuousOn τ (Metric.closedBall 0 R) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → 0 < τ z ∧ (z ≠ 0 → ContDiffAt ℝ ∞ τ z)) ∧
      Sig ∩ pull φ (EGeZeroSpears.head (-2 * R) R ∪ shaft (-2 * R) R) ⊆ pull φ (shaft (-2 * R) R) := by
  obtain ⟨ρ, hρ, h⟩ := add_BTZ_param hM hG hS hΔ hp hpS
  obtain ⟨S, φ, τ, h1, h2, h3, h4, h5, h6⟩ := h ρ hρ le_rfl (-2 * ρ)
  refine ⟨ρ, S, φ, τ, hρ, h1, h2, h3, fun z hz => ⟨by linarith [h4 z hz], fun hz0 => ?_⟩, (h2.shaft hρ h4).2.1⟩
  obtain ⟨q, hq, hqz⟩ := (h2 ▸ ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩ : ((τ z, z) : ℝ × ℂ) ∈ (fun q : S => co (φ q)) '' {q | (q : M) ∈ Sig})
  have hqz' : co (φ q) = (τ z, z) := hqz
  have hr : (φ q : Mod0) ∈ Reg 𝐆 𝐗 Mod0 := mem_reg_iff0.2 (by rw [hqz']; exact hz0)
  have h7 := (h6 ∞ (by simp)).2 q hq hr (hSm _ hq (h5 q hr))
  rwa [hqz'] at h7

end Main

/-! ## 6. An instance with a massive particle -/

section Instance

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- « Space-like surface » read in a chart into a model, with the printed metric `ds2` (`BTZ_1.tex:267–268`). -/
theorem isSpacelikeAt_of_chart {n : ℕ∞ω} {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) {Sig : Set M} {x : M}
    (hx : x ∈ e.source) (hxR : x ∈ Reg 𝐆 𝐗 M) (hx0 : (e x).2 ≠ 0) {F : ℝ × ℂ → ℝ} (hn : n ≠ 0) (hF : ContDiffAt ℝ n F (e x)) (hF0 : fderiv ℝ F (e x) ≠ 0)
    (hS : ∀ᶠ y in 𝓝 x, (y ∈ Sig ↔ F (e y) = 0)) (hpos : ∀ v : ℝ × ℂ, v ≠ 0 → fderiv ℝ F (e x) v = 0 → 0 < ds2 a (e x) v) :
    IsSpacelikeAt n Sig x := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hxR
  obtain ⟨h1, L, hL, hLQ⟩ := exists_fderiv_chart he hx hx0 hc hxc
  have hback : c (e.symm (e x)) = c x := by rw [e.left_inv hx]
  have hT : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hxc)).tendsto; rwa [c.left_inv hxc] at this
  have hB : DiffeoAt (fun m => e (c.symm m)) (c (e.symm (e x))) := by
    refine DiffeoAt.inverse (f := fun w => c (e.symm w)) (k := fun m => e (c.symm m)) (p := e x) ⟨h1, L, hL⟩ ?_ (by
      show e (c.symm (c (e.symm (e x)))) = e x; rw [hback, c.left_inv hxc]) ?_
    · show ContinuousAt (fun m => e (c.symm m)) (c (e.symm (e x)))
      rw [hback]
      exact ContinuousAt.comp (g := e) (f := c.symm) (by rw [c.left_inv hxc]; exact e.continuousAt hx) (c.continuousAt_symm (c.map_source hxc))
    · show ∀ᶠ m in 𝓝 (c (e.symm (e x))), c (e.symm (e (c.symm m))) = m
      rw [hback]
      filter_upwards [hT.eventually (e.open_source.mem_nhds hx), c.open_target.mem_nhds (c.map_source hxc)] with m h2 h3
      rw [e.left_inv h2, c.right_inv h3]
  rw [hback] at hB
  obtain ⟨hB1, K, hK⟩ := hB
  have hval : e (c.symm (c x)) = e x := by rw [c.left_inv hxc]
  have hLK : ∀ m, L (K m) = m := by
    have h2 : HasFDerivAt (fun m => c (e.symm (e (c.symm m)))) ((L : (ℝ × ℂ) →L[ℝ] 𝐗).comp (K : 𝐗 →L[ℝ] (ℝ × ℂ))) (c x) :=
      HasFDerivAt.comp (c x) (g := fun w => c (e.symm w)) (f := fun m => e (c.symm m)) (by rw [hval]; exact hL) hK
    have h3 : HasFDerivAt (fun m => c (e.symm (e (c.symm m)))) (ContinuousLinearMap.id ℝ 𝐗) (c x) := by
      refine (hasFDerivAt_id (c x)).congr_of_eventuallyEq ?_
      filter_upwards [hT.eventually (e.open_source.mem_nhds hx), c.open_target.mem_nhds (c.map_source hxc)] with m h2 h3
      rw [e.left_inv h2, c.right_inv h3]; rfl
    exact fun m => congrArg (fun T : 𝐗 →L[ℝ] 𝐗 => T m) (h2.unique h3)
  have hG : HasFDerivAt (fun m => F (e (c.symm m))) ((fderiv ℝ F (e x)).comp (K : 𝐗 →L[ℝ] (ℝ × ℂ))) (c x) :=
    HasFDerivAt.comp (c x) (g := F) (f := fun m => e (c.symm m)) (by rw [hval]; exact (hF.differentiableAt hn).hasFDerivAt) hK
  refine ⟨c, hc, hxc, fun m => F (e (c.symm m)), ContDiffAt.comp (c x) (by rw [hval]; exact hF) (hB1.of_le le_top), ?_, ?_, fun v hv h2 => ?_⟩
  · rw [hG.fderiv]
    intro h2
    refine hF0 (ContinuousLinearMap.ext fun w => ?_)
    have := congrArg (fun T : 𝐗 →L[ℝ] ℝ => T (K.symm w)) h2
    simpa using this
  · filter_upwards [hS, c.open_source.mem_nhds hxc] with y h2 h3
    rw [h2, c.left_inv h3]
  · rw [hG.fderiv] at h2
    have h3 := hpos (K v) (fun h => hv (by rw [← hLK v, h, map_zero])) h2
    rwa [← hLQ, hLK] at h3

theorem ds2_pos_of_fst_eq_zero (a : AIdx) {p v : ℝ × ℂ} (hp : p.2 ≠ 0) (hv : v ≠ 0) (h : v.1 = 0) : 0 < ds2 a p v := by
  have h0 : cylDiff p v ≠ 0 := fun h' => hv (cylDiff_eq_zero hp h')
  have hr : 0 < ‖p.2‖ := norm_pos_iff.2 hp
  have h1 : (cylDiff p v).1 = 0 := h
  have h2 : (cylDiff p v).2.1 ≠ 0 ∨ (cylDiff p v).2.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h0 (Prod.ext h1 (Prod.ext hcon.1 hcon.2))
  have key : ∀ k : ℝ, 0 < k → 0 < (cylDiff p v).2.1 ^ 2 + k ^ 2 * (cylDiff p v).2.2 ^ 2 := fun k hk => by
    rcases h2 with h2 | h2 <;> positivity
  rcases a with _ | θ
  · show 0 < -2 * (cylDiff p v).1 * (cylDiff p v).2.1 + (cylDiff p v).2.1 ^ 2 + ‖p.2‖ ^ 2 * (cylDiff p v).2.2 ^ 2
    rw [h1]; linarith [key _ hr]
  · show 0 < -(cylDiff p v).1 ^ 2 + (cylDiff p v).2.1 ^ 2 + (θ.1 / (2 * π) * ‖p.2‖) ^ 2 * (cylDiff p v).2.2 ^ 2
    rw [h1]
    have := key (θ.1 / (2 * π) * ‖p.2‖) (by have := θ.2; positivity)
    linarith

/-- The time of a model in the coordinates of lean-causal is the printed one. -/
theorem modelIso_fst (θ : {θ : ℝ // 0 < θ}) (x : EAll (some θ)) : (modelIso (some θ) x).1 = (eCoord (some θ) x).1 := by
  obtain ⟨y, rfl⟩ : ∃ y, eMk θ y = x := Quotient.exists_rep x
  rw [modelIso_some_eMk, eCoord_eMk]

/-- **`{t = 0}` is a Cauchy surface of every model `𝔼_α`**, `α ≥ 0`. -/
theorem isCauchySurface_slice (a : AIdx) : (modelCausality a).IsCauchySurface {x | (eCoord a x).1 = 0} := by
  rcases a with _ | θ
  · exact E0Class.isCauchySurface_tau 0
  · have h : (Causal.massAModelCausality (some θ)).IsCauchySurface {p | p.1 = 0} := @Causal.massive_isCauchySurface_zero θ.1 ⟨θ.2⟩
    have h1 := (isCausalIso_modelIso (some θ)).isCauchySurface_preimage_iff.1 h
    convert h1 using 1
    ext x
    show (eCoord (some θ) x).1 = 0 ↔ (modelIso (some θ) x).1 = 0
    rw [modelIso_fst]

/-- The disjoint union of two Cauchy surfaces is a Cauchy surface of the disjoint union. -/
theorem isCauchySurface_sum {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {C : Causal.Causality P} {D : Causal.Causality Q} {S : Set P}
    {T : Set Q} (hS : C.IsCauchySurface S) (hT : D.IsCauchySurface T) : (E0.sumCausality C D).IsCauchySurface (Sum.inl '' S ∪ Sum.inr '' T) := by
  intro I c hc
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (E0.sumCausality C D).le ⊤ (c s) (c t) := fun s hs t ht h => hc.1.le_of_le hs ht h
  set WL : Opens (P ⊕ Q) := ⟨range Sum.inl, isOpen_range_inl⟩
  set WR : Opens (P ⊕ Q) := ⟨range Sum.inr, isOpen_range_inr⟩
  rcases h0 : c t₀ with a | b
  · have hin : ∀ t ∈ I, c t ∈ WL := fun t ht => by
      rcases h1 : c t with a' | b'
      · exact ⟨a', rfl⟩
      · rcases le_total t₀ t with h | h
        · have := hle _ ht₀ _ ht h; rw [h0, h1] at this; exact this.elim
        · have := hle _ ht _ ht₀ h; rw [h0, h1] at this; exact this.elim
    have h2 := (E0.isEMorphismOn_inl (C₁ := C) (C₂ := D)).isCauchySurfaceOn_image_iff Sum.inl_injective.injOn (V := ⊤) (U := WL) le_rfl
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ S)
    obtain ⟨x, ⟨hx, hxS⟩, hu⟩ := h2.1 hS I c (hc.restrict le_top hin)
    refine ⟨x, ⟨hx, Or.inl hxS⟩, ?_⟩
    rintro y ⟨⟨t, ht, rfl⟩, hy | ⟨q, -, hq⟩⟩
    · exact hu _ ⟨⟨t, ht, rfl⟩, hy⟩
    · obtain ⟨p, hp⟩ := hin t ht
      rw [← hq] at hp; cases hp
  · have hin : ∀ t ∈ I, c t ∈ WR := fun t ht => by
      rcases h1 : c t with a' | b'
      · rcases le_total t₀ t with h | h
        · have := hle _ ht₀ _ ht h; rw [h0, h1] at this; exact this.elim
        · have := hle _ ht _ ht₀ h; rw [h0, h1] at this; exact this.elim
      · exact ⟨b', rfl⟩
    have h2 := (E0.isEMorphismOn_inr (C₁ := C) (C₂ := D)).isCauchySurfaceOn_image_iff Sum.inr_injective.injOn (V := ⊤) (U := WR) le_rfl
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ T)
    obtain ⟨x, ⟨hx, hxS⟩, hu⟩ := h2.1 hT I c (hc.restrict le_top hin)
    refine ⟨x, ⟨hx, Or.inr hxS⟩, ?_⟩
    rintro y ⟨⟨t, ht, rfl⟩, ⟨q, -, hq⟩ | hy⟩
    · obtain ⟨p, hp⟩ := hin t ht
      rw [← hq] at hp; cases hp
    · exact hu _ ⟨⟨t, ht, rfl⟩, hy⟩

/-- A set that is `{t = 0}` in a copy of a model `𝔼_α`, `α ≠ 2π`, is there a space-like surface of every class. -/
theorem slice_at {a : AIdx} (ha : a ≠ twoPi) {ι : EAll a → M} (hι : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {Sig : Set M}
    (hS : ∀ y, ι y ∈ Sig ↔ (eCoord a y).1 = 0) {n : ℕ∞ω} (hn : n ≠ 0) (y : EAll a) :
    IsSurfaceAt n Sig (ι y) ∧ (ι y ∈ Reg 𝐆 𝐗 M → IsSpacelikeAt n Sig (ι y)) := by
  haveI : LocallyConnectedSpace (EAll a) := (isSpacetime_model a).isEManifold.locallyConnectedSpace
  set O : Opens M := ⟨range ι, ho.isOpen_range⟩
  set κ : EAll a ≃ₜ O := ho.isEmbedding.toHomeomorph
  haveI : LocallyConnectedSpace O := κ.symm.isOpenEmbedding.locallyConnectedSpace
  have hκ : IsAEMorphism 𝐆 𝐗 κ := isAEMorphism_of_val_comp O hι
  obtain ⟨e, he, hs, h2⟩ := exists_isEChart (a := a) κ.symm.isOpenEmbedding (IsAEMorphism.symm_of_homeomorph (φ := κ) hκ)
    (x := ι y) (show _ ∈ O from ⟨_, rfl⟩)
  have h3 : ∀ z, e (ι z) = eCoord a z := fun z => by
    have := h2 (κ z); rw [κ.symm_apply_apply] at this; exact this
  have h4 : ∀ z, ι z ∈ e.source := fun z => by rw [hs]; exact ⟨z, rfl⟩
  have hF : ∀ p : ℝ × ℂ, HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := fun p => hasFDerivAt_fst
  have hF0 : fderiv ℝ (Prod.fst : ℝ × ℂ → ℝ) (e (ι y)) ≠ 0 := by
    rw [(hF _).fderiv]
    intro h; have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (1, 0)) h; simp at this
  have hSe : ∀ᶠ z in 𝓝 (ι y), (z ∈ Sig ↔ (e z).1 = 0) := by
    filter_upwards [ho.isOpen_range.mem_nhds ⟨y, rfl⟩]
    rintro _ ⟨z, rfl⟩; rw [h3]; exact hS z
  refine ⟨⟨a, e, he, h4 y, _, contDiffAt_fst, hF0, hSe⟩, fun hR => ?_⟩
  have h5 : (e (ι y)).2 ≠ 0 := by
    rw [h3]
    exact (IsomFamily.mem_reg_iff ha y).1 ((Set.ext_iff.1 (hι.preimage_reg_sing ho.isLocalHomeomorph).1 y).1 hR)
  exact isSpacelikeAt_of_chart he (h4 y) hR h5 hn contDiffAt_fst hF0 hSe fun v hv h6 => by
    rw [(hF _).fderiv] at h6; exact ds2_pos_of_fst_eq_zero a h5 hv h6

attribute [local instance] sumStructure

/-- **An instance of all the hypotheses at once, with a massive particle.** For `α > 0`, `α ≠ 2π`, in the globally hyperbolic `𝔼_{≥0}`-manifold
`N = 𝔼_α ⊔ 𝔼₀` the surface `Σ = {t = 0} ⊔ {τ = 0}` is a Cauchy surface, a surface of every class `C^n`, space-like at its regular points; it meets the massive line and the BTZ
line `Δ`; `Δ` admits a spear neighbourhood, and there are points `p ∈ Δ ∩ I⁻(Σ)`. So the conclusion of `add_BTZ_param` holds there with a `τ_Σ` of every
class. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (Sig Δ : Set N) (p : N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ D.IsCauchySurface Sig ∧ (∀ n : ℕ∞ω, n ≠ 0 → IsSurface n Sig ∧ ∀ x ∈ Sig, x ∈ Reg 𝐆 𝐗 N → IsSpacelikeAt n Sig x) ∧
      (Sig ∩ singType N α).Nonempty ∧ (Sig ∩ Δ).Nonempty ∧ (∃ (q : N) (R : ℝ) (U : Set N), IsSpearNbhd D Δ q R U) ∧ p ∈ Δ ∧ p ∈ D.Iminus ⊤ Sig ∧
      ∃ (R : ℝ) (S : Set N) (φ : S ≃ₜ spear (-2 * R) R) (τ : ℂ → ℝ), 0 < R ∧ IsSpearMap D Δ p φ ∧ IsGraph Sig φ τ ∧
        ∀ z : ℂ, ‖z‖ ≤ R → 0 < τ z ∧ ContDiffAt ℝ ∞ τ z := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  have hG : D.GloballyHyperbolic := globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  set Sig : Set (EAll a ⊕ Mod0) := Sum.inl '' {x | (eCoord a x).1 = 0} ∪ Sum.inr '' {x | (eCoord none x).1 = 0} with hSig
  have hS : D.IsCauchySurface Sig := isCauchySurface_sum (isCauchySurface_slice a) (isCauchySurface_slice none)
  have hSl : ∀ y : EAll a, (Sum.inl y : EAll a ⊕ Mod0) ∈ Sig ↔ (eCoord a y).1 = 0 := fun y => by simp [hSig]
  have hSr : ∀ y : Mod0, (Sum.inr y : EAll a ⊕ Mod0) ∈ Sig ↔ (eCoord none y).1 = 0 := fun y => by simp [hSig]
  have hSm : ∀ n : ℕ∞ω, n ≠ 0 → IsSurface n Sig ∧ ∀ x ∈ Sig, x ∈ Reg 𝐆 𝐗 (EAll a ⊕ Mod0) → IsSpacelikeAt n Sig x := fun n hn => by
    have hl := fun y => slice_at ha isAEMorphism_inl IsOpenEmbedding.inl hSl hn y
    have hr := fun y => slice_at none_ne_twoPi isAEMorphism_inr IsOpenEmbedding.inr hSr hn y
    exact ⟨by rintro (y | y) _; exacts [(hl y).1, (hr y).1], by rintro (y | y) _ hy; exacts [(hl y).2 hy, (hr y).2 hy]⟩
  let f : (⊤ : Opens Mod0) → EAll a ⊕ Mod0 := fun w => Sum.inr (w : Mod0)
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) :=
    (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have hf : IsAEMorphism 𝐆 𝐗 f := IsAEMorphismOf.comp isAEMorphism_inr (isAEMorphism_opensSingular_val (⊤ : Opens Mod0))
  have ho : IsOpenEmbedding f := IsOpenEmbedding.inr.comp (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal
  have hsp := isSpearNbhd_of_chart hD hG hf ho (v := -1) one_pos (fun _ _ => trivial : spear (-1) 1 ⊆ (⊤ : Opens Mod0))
  set p : EAll a ⊕ Mod0 := Sum.inr (vertex (-1)) with hp
  have hpI : p ∈ D.Iminus ⊤ Sig := by
    refine ⟨Sum.inr (co.symm (0, (1 : ℂ))), (hSr _).2 (congrArg Prod.fst (co.apply_symm_apply _)), ?_⟩
    show (modelCausality none).lt (E0.rightOpens ⊤) (vertex (-1)) (co.symm (0, (1 : ℂ)))
    have h1 : (modelCausality none).lt ⊤ (vertex (-1)) (co.symm (0, (1 : ℂ))) := by
      rw [(isCausalIso_modelIso none).lt_top_iff]
      show E0.causality.lt ⊤ (co (vertex (-1))) (co (co.symm (0, (1 : ℂ))))
      rw [co_vertex, co.apply_symm_apply, E0.lt_top_iff, E0.lt_axis_iff rfl]
      simp only [E0.fcoord, E0.rad, norm_one]; norm_num
    exact h1
  have hΔ : ∃ (q : EAll a ⊕ Mod0) (R : ℝ) (U : Set (EAll a ⊕ Mod0)), IsSpearNbhd D (connectedComponentIn (Sing 𝐆 𝐗 (EAll a ⊕ Mod0)) p) q R U :=
    ⟨_, _, _, hsp⟩
  have hinr : ∀ t : ℝ, (Sum.inr (vertex t) : EAll a ⊕ Mod0) ∈ Sing 𝐆 𝐗 (EAll a ⊕ Mod0) := fun t =>
    (map_vertex_mem hf ho (t := t) trivial).1
  obtain ⟨R, S, φ, τ, h3, h4, h5, h6, -⟩ := add_BTZ_param_printed hD hG hS (hSm ∞ (by simp)).1 hΔ hsp.mem hpI
  refine ⟨_, _, _, D, Sig, _, p, hD, hG, hS, hSm, ⟨Sum.inl ((eCoord a).symm (0, 0)), (hSl _).2 (by rw [Homeomorph.apply_symm_apply]), ?_⟩,
    ⟨Sum.inr (vertex 0), (hSr _).2 (congrArg Prod.fst (co_vertex 0)), ?_⟩, hΔ, hsp.mem, hpI, R, S, φ, τ, h3, h4, h5, h6⟩
  · refine mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨?_, hasType_model a _⟩
    show ¬ _ ∈ Reg 𝐆 𝐗 (EAll a)
    rw [IsomFamily.mem_reg_iff ha, Homeomorph.apply_symm_apply, not_not]
  · have hc : Continuous fun t : ℝ => (Sum.inr (vertex t) : EAll a ⊕ Mod0) :=
      continuous_inr.comp (co.symm.continuous.comp (continuous_id.prodMk continuous_const))
    exact (isPreconnected_range hc).subset_connectedComponentIn ⟨-1, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact hinr t) ⟨0, rfl⟩

end Instance

/-! ## 7. « Smooth » needs a smooth `Σ`: two Cauchy surfaces of `𝔼₀` -/

section Rough

/-- The surface `{τ = g(z)}` of `𝔼₀`. -/
def gr (g : ℂ → ℝ) : Set Mod0 := {x | (co x).1 = g (co x).2}

/-- It is a topological surface, homeomorphic to the plane. -/
noncomputable def grHomeo {g : ℂ → ℝ} (hg : Continuous g) : gr g ≃ₜ ℂ where
  toFun x := (co x).2
  invFun z := ⟨co.symm (g z, z), by show (co (co.symm _)).1 = g (co (co.symm _)).2; rw [co.apply_symm_apply]⟩
  left_inv x := Subtype.ext (co.injective (by
    rw [co.apply_symm_apply]; exact Prod.ext (show g (co (x : Mod0)).2 = (co (x : Mod0)).1 from (Eq.symm x.2)) rfl))
  right_inv z := congrArg Prod.snd (co.apply_symm_apply (g z, z))
  continuous_toFun := continuous_snd.comp (co.continuous.comp continuous_subtype_val)
  continuous_invFun := (co.symm.continuous.comp (hg.prodMk continuous_id)).subtype_mk _

/-- **The graph of a `1/4`-Lipschitz function on the plane is a Cauchy surface of `𝔼₀`.** -/
theorem isCauchySurface_gr {g : ℂ → ℝ} (hg : ∀ z w, |g z - g w| ≤ ‖z - w‖ / 4) : (modelCausality none).IsCauchySurface (gr g) := by
  have h0 : E0.causality.IsCauchySurface {x : E0 | x.1 = g x.2} := by
    set h : E0 → ℝ := fun x => x.1 - g x.2 with hh
    have hgc : Continuous g := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; linarith [hg z w, norm_nonneg (z - w)]
    have hhc : Continuous h := continuous_fst.sub (hgc.comp continuous_snd)
    have hinc : ∀ x y : E0, E0.causality.le ⊤ x y → (y.1 - x.1) / 4 ≤ h y - h x ∧ x.1 ≤ y.1 := fun x y hxy => by
      have h1 := (E0.le_top_iff.1 hxy).norm_sub_le
      have h2 := (abs_le.1 (hg y.2 x.2)).2
      have h3 := norm_nonneg (y.2 - x.2)
      simp only [hh]
      exact ⟨by linarith, by linarith⟩
    intro I γ hγ
    have hle := fun u (hu : u ∈ I) u' (hu' : u' ∈ I) h => hinc _ _ (hγ.1.le_of_le hu hu' h)
    obtain ⟨u₀, hu₀⟩ := hγ.1.nonempty
    obtain ⟨hpi, hfi⟩ := Causal.Causality.inextensible_iff.1 hγ
    obtain ⟨hd, hsub, htan, hpast, hfut⟩ := hγ.1.arctanReparam
    have hbb : BddBelow (Real.arctan '' I) := ⟨-(Real.pi / 2), fun u hu => (hsub hu).1.le⟩
    have hba : BddAbove (Real.arctan '' I) := ⟨Real.pi / 2, fun u hu => (hsub hu).2.le⟩
    obtain ⟨s₁, hs₁, h₁⟩ : ∃ s ∈ I, h (γ s) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have hb : ∀ s ∈ I, (γ u₀).1 - 4 * h (γ u₀) - 1 < (γ s).1 := fun s hs => by
        rcases le_total s u₀ with h' | h'
        · have := (hle s hs u₀ hu₀ h').1; linarith [hcon s hs]
        · have := (hle u₀ hu₀ s hs h').2; linarith [hcon u₀ hu₀]
      exact hpi.2 (hpast (E0Class.pastExtensible_top hd hbb fun u hu => hb _ (htan u hu)))
    obtain ⟨s₂, hs₂, h₂⟩ : ∃ s ∈ I, 0 ≤ h (γ s) := by
      by_contra hcon
      push Not at hcon
      have hb : ∀ s ∈ I, (γ s).1 < (γ u₀).1 - 4 * h (γ u₀) + 1 := fun s hs => by
        rcases le_total u₀ s with h' | h'
        · have := (hle u₀ hu₀ s hs h').1; linarith [hcon s hs]
        · have := (hle s hs u₀ hu₀ h').2; linarith [hcon u₀ hu₀]
      exact hfi.2 (hfut (E0Class.futureExtensible_top hd hba fun u hu => hb _ (htan u hu)))
    have huniq : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → h (γ s) = 0 → h (γ t) = 0 → γ s = γ t := fun s hs t ht hst h1 h2 => by
      by_contra hne
      have h3 := E0Class.fst_lt_of_le (hγ.1.le_of_le hs ht hst) hne
      have := (hle s hs t ht hst).1
      rw [h1, h2] at this; linarith
    obtain ⟨s, hs, hsc⟩ : ∃ s ∈ I, h (γ s) = 0 := by
      rcases le_total s₁ s₂ with h12 | h21
      · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h12 (hhc.comp_continuousOn (hγ.1.continuousOn_Icc hs₁ hs₂)) ⟨h₁, h₂⟩
        exact ⟨s, hγ.1.ordConnected.out hs₁ hs₂ hs, hs0⟩
      · have h3 := hle s₂ hs₂ s₁ hs₁ h21
        exact ⟨s₂, hs₂, le_antisymm (by linarith [h3.1, h3.2]) h₂⟩
    refine ⟨γ s, ⟨⟨s, hs, rfl⟩, sub_eq_zero.1 hsc⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, htc⟩
    have htc' : h (γ t) = 0 := sub_eq_zero.2 htc
    rcases le_total s t with h' | h'
    · exact (huniq s hs t ht h' hsc htc').symm
    · exact huniq t ht s hs h' htc' hsc
  exact (isCausalIso_modelIso none).isCauchySurface_preimage_iff.1 h0

/-- The interior of a spear is connected. -/
theorem isConnected_interior_spear (v : ℝ) {R : ℝ} (hR : 0 < R) : IsConnected (interior (spear v R)) := by
  have h : interior (spear v R) = shear ⁻¹' (Ioi v ×ˢ Metric.ball (0 : ℂ) R) := by
    ext x
    rw [interior_spear hR]
    show _ ∧ _ ↔ v < (co x).1 - ‖(co x).2‖ / 2 ∧ (co x).2 ∈ Metric.ball 0 R
    rw [mem_ball_zero_iff]
    show ‖(co x).2‖ < _ ∧ _ ↔ _
    exact and_congr ⟨fun h => by linarith, fun h => by linarith⟩ Iff.rfl
  rw [h, ← shear.image_symm]
  exact ⟨((nonempty_Ioi).prod ⟨0, Metric.mem_ball_self hR⟩).image _,
    (((convex_Ioi v).prod (convex_ball _ _)).isPreconnected).image _ shear.symm.continuous.continuousOn⟩

/-- **All the spear neighbourhoods of `𝔼₀` see the same graph**, up to a rotation and a translation: by `btzprop:isom` the isomorphism of a spear
neighbourhood is the restriction of an isometry of `𝔼₀`. -/
theorem graph_rigid {g : ℂ → ℝ} (hlow : ∀ z : ℂ, ‖z‖ < 1 → ‖z‖ / 2 ≤ g z) {Δ : Set Mod0} {v R : ℝ} {S : Set Mod0} {φ : S ≃ₜ spear v R} {τ : ℂ → ℝ}
    (h : IsSpearMap (modelCausality none) Δ (vertex 0) φ) (hgr : IsGraph (gr g) φ τ) :
    ∃ θ₀ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, ‖z‖ < ρ → τ z = g (Complex.exp (θ₀ * Complex.I) * z) + v := by
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  have hR := h.isSpearNbhd.pos
  obtain ⟨e, he, -, htar, -, hsy⟩ := exists_chart hR h.isSingIso ((frontier_eq_iff hR φ).1 h.frontier_eq).2
  have hdom : (dom e : Set Mod0) = interior (spear v R) := by
    ext x
    show co x ∈ e.target ↔ _
    rw [htar]; show co.symm (co x) ∈ interior (spear v R) ↔ _; rw [co.symm_apply_apply]
  have hOc : IsConnected (dom e : Set Mod0) := by rw [hdom]; exact isConnected_interior_spear v hR
  have hOv : vertex (v + 1) ∈ (dom e : Set Mod0) := by rw [hdom]; exact (vertex_mem_interior hR).2 (lt_add_one v)
  have hOs : vertex (v + 1) ∉ Reg 𝐆 𝐗 Mod0 := mem_sing_iff0.2 (by rw [co_vertex])
  have hem : IsAEMorphism 𝐆 𝐗 (inv e) := isAEMorphism_inv he
  obtain ⟨t₀, θ₀, hk⟩ : ∃ t₀ θ₀ : ℝ, ∀ x : dom e, inv e x = isomE none t₀ θ₀ (x : Mod0) :=
    BTZIsom.btzprop_isom_e0 (dom e) hOc ⟨_, hOv, hOs⟩ (inv e) hem (isOpenEmbedding_inv e).isLocalHomeomorph
  -- on the whole spear, by continuity
  have hall : ∀ x : spear v R, co (φ.symm x : Mod0) = ((co (x : Mod0)).1 + t₀, Complex.exp (θ₀ * Complex.I) * (co (x : Mod0)).2) := by
    refine congrFun (Continuous.ext_on (isPortly_interior_spear v hR).dense
      (co.continuous.comp (continuous_subtype_val.comp φ.symm.continuous)) ?_ fun x hx => ?_)
    · have : Continuous fun x : spear v R => co (x : Mod0) := co.continuous.comp continuous_subtype_val
      exact (this.fst.add continuous_const).prodMk (continuous_const.mul this.snd)
    · have hx' : (x : Mod0) ∈ dom e := by show _ ∈ (dom e : Set Mod0); rw [hdom]; exact hx
      have h1 := hk ⟨x, hx'⟩
      have h2 : inv e ⟨x, hx'⟩ = φ.symm x := hsy x hx
      rw [h2] at h1
      show co (φ.symm x : Mod0) = _
      rw [h1]
      exact eCoord_isomE none t₀ θ₀ _
  have hv : v + t₀ = 0 := by
    obtain ⟨hp, hpv⟩ := h.map_vertex
    have h1 := hall (φ ⟨vertex 0, hp⟩)
    rw [φ.symm_apply_apply, hpv, co_vertex, co_vertex] at h1
    exact (congrArg Prod.fst h1).symm
  refine ⟨θ₀, min R 1, lt_min hR one_pos, fun z hz => ?_⟩
  set w := Complex.exp (θ₀ * Complex.I) * z with hw
  have hnw : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : co.symm (g w + v, z) ∈ spear v R := by
    show co (co.symm _) ∈ E0Spear.spear v R
    rw [co.apply_symm_apply]
    have := hlow w (by rw [hnw]; exact hz.trans_le (min_le_right _ _))
    exact ⟨by simp only [E0.fcoord, E0.rad]; rw [hnw] at this; linarith, (hz.trans_le (min_le_left _ _)).le⟩
  have h2 := hall ⟨_, h1⟩
  simp only [co.apply_symm_apply] at h2
  have h3 : (φ.symm ⟨_, h1⟩ : Mod0) ∈ gr g := by
    show (co _).1 = g (co _).2
    rw [h2]; show g w + v + t₀ = g w; linarith
  obtain ⟨z', -, hz'⟩ := (hgr ▸ ⟨_, h3, rfl⟩ : co (φ (φ.symm ⟨_, h1⟩)) ∈ (fun z : ℂ => (τ z, z)) '' Metric.closedBall 0 R)
  rw [φ.apply_symm_apply] at hz'
  simp only [co.apply_symm_apply] at hz'
  have h4 : z' = z := congrArg Prod.snd hz'
  rw [← h4]; rw [← h4] at hz'
  exact (congrArg Prod.fst hz').trans (by rw [hw, h4])

/-- The two hypotheses on `Δ` and `p` of the lemma, for `p = (0, 0, 0)` and a surface above it. -/
theorem hyps_gr {g : ℂ → ℝ} (hlow : 1 / 2 < g 1) : (∃ (q : Mod0) (R : ℝ) (U : Set Mod0),
      IsSpearNbhd (modelCausality none) (connectedComponentIn (Sing 𝐆 𝐗 Mod0) (vertex 0)) q R U) ∧
    vertex 0 ∈ connectedComponentIn (Sing 𝐆 𝐗 Mod0) (vertex 0) ∧ vertex 0 ∈ (modelCausality none).Iminus ⊤ (gr g) := by
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) := (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have h1 := isSpearNbhd_of_chart (isSpacetime_model none) (globallyHyperbolic_model none) (isAEMorphism_opensSingular_val (⊤ : Opens Mod0))
    (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal (v := 0) one_pos (fun _ _ => trivial : spear 0 1 ⊆ (⊤ : Opens Mod0))
  refine ⟨⟨_, _, _, h1⟩, h1.mem, co.symm (g 1, 1), ?_, ?_⟩
  · show (co (co.symm _)).1 = g (co (co.symm _)).2
    rw [co.apply_symm_apply]
  · rw [(isCausalIso_modelIso none).lt_top_iff]
    show E0.causality.lt ⊤ (co (vertex 0)) (co (co.symm (g 1, 1)))
    rw [co_vertex, co.apply_symm_apply, E0.lt_top_iff, E0.lt_axis_iff rfl]
    simp only [E0.fcoord, E0.rad, norm_one]
    exact ⟨one_pos, by linarith⟩

/-- **« Smooth » is false as printed**: `Σ = {τ = 1 − |Re z|/4}` is a Cauchy surface of `𝔼₀`, a topological surface, and for every spear neighbourhood
`φ : S → 𝔼₀` of vertex `p = (0, 0, 0)`, whatever its radius, for which `φ(Σ ∩ S)` is the graph of a function `τ_Σ`, there are points as near as one
wants to the centre of the disc, other than the centre, at which `τ_Σ` is not differentiable. Such spear neighbourhoods exist, by
`add_BTZ_param`. -/
theorem exists_nonsmooth : ∃ Sig : Set Mod0, (modelCausality none).IsCauchySurface Sig ∧ Nonempty (Sig ≃ₜ ℂ) ∧
    ∃ (Δ : Set Mod0) (p : Mod0), (∃ (q : Mod0) (R : ℝ) (U : Set Mod0), IsSpearNbhd (modelCausality none) Δ q R U) ∧ p ∈ Δ ∧
      p ∈ (modelCausality none).Iminus ⊤ Sig ∧ ∀ (v R : ℝ) (S : Set Mod0) (φ : S ≃ₜ spear v R) (τ : ℂ → ℝ),
        IsSpearMap (modelCausality none) Δ p φ → IsGraph Sig φ τ → ∀ ε > 0, ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ < ε ∧ ¬ DifferentiableAt ℝ τ z := by
  set g : ℂ → ℝ := fun z => 1 - |z.re| / 4 with hg
  have hlip : ∀ z w, |g z - g w| ≤ ‖z - w‖ / 4 := fun z w => by
    have h1 : g z - g w = (|w.re| - |z.re|) / 4 := by simp only [hg]; ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h2 := abs_abs_sub_abs_le w.re z.re
    have h3 := Complex.abs_re_le_norm (w - z)
    rw [Complex.sub_re, norm_sub_rev] at h3
    linarith
  have hgc : Continuous g := by simp only [hg]; exact continuous_const.sub ((continuous_abs.comp Complex.continuous_re).div_const 4)
  obtain ⟨h1, h2, h3⟩ := hyps_gr (g := g) (by simp only [hg]; norm_num)
  refine ⟨gr g, isCauchySurface_gr hlip, ⟨grHomeo hgc⟩, _, _, h1, h2, h3, fun v R S φ τ hφ hτ ε hε => ?_⟩
  obtain ⟨θ₀, ρ, hρ, h4⟩ := graph_rigid (fun z hz => by
    simp only [hg]; linarith [Complex.abs_re_le_norm z, norm_nonneg z]) hφ hτ
  set s := min ε ρ / 2 with hs
  have hm : 0 < min ε ρ := lt_min hε hρ
  have hs0 : 0 < s := by linarith
  set u : ℂ := Complex.exp (((-θ₀ : ℝ) : ℂ) * Complex.I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have huv : Complex.exp (θ₀ * Complex.I) * u = 1 := by
    rw [hu, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel]; simp
  have hzn : ‖u * (s * Complex.I)‖ = s := by
    rw [norm_mul, hun, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨u * (s * Complex.I), ?_, by rw [hzn]; linarith [min_le_left ε ρ], fun hd => ?_⟩
  · intro h; rw [h, norm_zero] at hzn; exact hs0.ne hzn
  -- `τ_Σ` along the segment `x ↦ u (x + i s)`
  have h5 : HasDerivAt (fun x : ℝ => u * ((x : ℂ) + s * Complex.I)) u 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := 0)).add_const (s * Complex.I)).const_mul u
    simpa using this
  have h6 : DifferentiableAt ℝ (fun x : ℝ => τ (u * ((x : ℂ) + s * Complex.I))) 0 :=
    DifferentiableAt.comp (0 : ℝ) (g := τ) (f := fun x : ℝ => u * ((x : ℂ) + s * Complex.I)) (by simpa using hd) h5.differentiableAt
  refine not_differentiableAt_abs_zero ?_
  have h7 : DifferentiableAt ℝ (fun x : ℝ => 4 * (1 + v) - 4 * τ (u * ((x : ℂ) + s * Complex.I))) 0 := (h6.const_mul 4).const_sub _
  refine h7.congr_of_eventuallyEq ?_
  have h8 : ∀ᶠ x : ℝ in 𝓝 0, ‖u * ((x : ℂ) + s * Complex.I)‖ < ρ := by
    have hc : Continuous fun x : ℝ => ‖u * ((x : ℂ) + s * Complex.I)‖ := by fun_prop
    refine hc.continuousAt.eventually (isOpen_Iio.mem_nhds ?_)
    show ‖u * (((0 : ℝ) : ℂ) + s * Complex.I)‖ < ρ
    rw [Complex.ofReal_zero, zero_add, hzn]; linarith [min_le_right ε ρ]
  filter_upwards [h8] with x hx
  rw [h4 _ hx, ← mul_assoc, huv, one_mul]
  simp only [hg]
  have : ((x : ℂ) + s * Complex.I).re = x := by simp
  rw [this]; ring

/-- **Smooth and space-like off the BTZ line is not enough for the centre of the disc**: `Σ = {τ = 1 − r/4}` is a Cauchy surface of `𝔼₀`, a space-like
surface of every class at each of its regular points, and for every spear neighbourhood of vertex `p = (0, 0, 0)` as in the lemma, `τ_Σ` is not
differentiable at the centre. So `IsSurface`, which asks something at the BTZ points too, cannot be replaced by a condition on the regular points. -/
theorem exists_nonsmooth_center : ∃ Sig : Set Mod0, (modelCausality none).IsCauchySurface Sig ∧ Nonempty (Sig ≃ₜ ℂ) ∧
    (∀ n : ℕ∞ω, n ≠ 0 → ∀ x ∈ Sig, x ∈ Reg 𝐆 𝐗 Mod0 → IsSpacelikeAt n Sig x) ∧
    ∃ (Δ : Set Mod0) (p : Mod0), (∃ (q : Mod0) (R : ℝ) (U : Set Mod0), IsSpearNbhd (modelCausality none) Δ q R U) ∧ p ∈ Δ ∧
      p ∈ (modelCausality none).Iminus ⊤ Sig ∧ ∀ (v R : ℝ) (S : Set Mod0) (φ : S ≃ₜ spear v R) (τ : ℂ → ℝ),
        IsSpearMap (modelCausality none) Δ p φ → IsGraph Sig φ τ → ¬ DifferentiableAt ℝ τ 0 := by
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  set g : ℂ → ℝ := fun z => 1 - ‖z‖ / 4 with hg
  have hlip : ∀ z w, |g z - g w| ≤ ‖z - w‖ / 4 := fun z w => by
    have h1 : g z - g w = (‖w‖ - ‖z‖) / 4 := by simp only [hg]; ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), norm_sub_rev z w]
    linarith [abs_norm_sub_norm_le w z]
  have hgc : Continuous g := by simp only [hg]; exact continuous_const.sub (continuous_norm.div_const 4)
  obtain ⟨h1, h2, h3⟩ := hyps_gr (g := g) (by simp only [hg, norm_one]; norm_num)
  refine ⟨gr g, isCauchySurface_gr hlip, ⟨grHomeo hgc⟩, fun n hn x hx hxR => ?_, _, _, h1, h2, h3, fun v R S φ τ hφ hτ hd => ?_⟩
  · have hx0 : (co x).2 ≠ 0 := mem_reg_iff0.1 hxR
    have he : IsEChart none (co.toOpenPartialHomeomorph) := by
      show IsAEMorphism 𝐆 𝐗 (fun y : (⟨univ, _⟩ : Opens Mod0) => co.symm (co y))
      simp only [co.symm_apply_apply]
      exact isAEMorphism_opensSingular_val _
    obtain ⟨L, hL, hLv⟩ := hasFDerivAt_cylAt hx0 (div_self_mem_slit hx0)
    set F : ℝ × ℂ → ℝ := fun w => w.1 - 1 + ‖w.2‖ / 4 with hF
    have hFd : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp L + (4⁻¹ : ℝ) •
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp L) (co x) := by
      have h4 : HasFDerivAt (fun w => (cylAt (co x) w).1) ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp L) (co x) := hasFDerivAt_fst.comp _ hL
      have h5 : HasFDerivAt (fun w => (cylAt (co x) w).2.1) (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).comp L) (co x) :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp _ hL
      refine ((h4.sub_const 1).add (h5.const_smul (4⁻¹ : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      show w.1 - 1 + ‖w.2‖ / 4 = w.1 - 1 + 4⁻¹ * ‖w.2‖
      ring
    have hFv : ∀ w, fderiv ℝ F (co x) w = w.1 + 4⁻¹ * (cylDiff (co x) w).2.1 := fun w => by
      rw [hFd.fderiv]
      show (L w).1 + 4⁻¹ * (L w).2.1 = _
      rw [hLv]; rfl
    refine isSpacelikeAt_of_chart he (F := F) trivial hxR hx0 hn ?_ ?_ (Eventually.of_forall fun y => ?_) fun w hw h4 => ?_
    · exact ((contDiffAt_fst.sub contDiffAt_const).add (((contDiffAt_norm ℝ hx0).comp (co x) contDiffAt_snd).div_const 4)).of_le le_top
    · intro h4
      have h5 := hFv (1, 0)
      rw [show fderiv ℝ F (co x) = 0 from h4] at h5
      simp [cylDiff] at h5
    · show (co y).1 = g (co y).2 ↔ (co y).1 - 1 + ‖(co y).2‖ / 4 = 0
      simp only [hg]
      constructor <;> intro h <;> linarith
    · have h5 : w.1 = -(4⁻¹ * (cylDiff (co x) w).2.1) := by
        have := hFv w
        rw [show fderiv ℝ F (co x) w = 0 from h4] at this; linarith
      have hr : 0 < ‖(co x).2‖ := norm_pos_iff.2 hx0
      show 0 < -2 * w.1 * (cylDiff (co x) w).2.1 + (cylDiff (co x) w).2.1 ^ 2 + ‖(co x).2‖ ^ 2 * (cylDiff (co x) w).2.2 ^ 2
      by_cases h6 : (cylDiff (co x) w).2.1 = 0
      · have h7 : (cylDiff (co x) w).2.2 ≠ 0 := fun h7 => hw (cylDiff_eq_zero hx0 (Prod.ext (by
          show w.1 = 0; rw [h5, h6]; simp) (Prod.ext h6 h7)))
        rw [h6]; have : 0 < ‖(co x).2‖ ^ 2 * (cylDiff (co x) w).2.2 ^ 2 := by positivity
        linarith
      · have h7 : 0 < (cylDiff (co x) w).2.1 ^ 2 := by positivity
        have h8 : 0 ≤ ‖(co x).2‖ ^ 2 * (cylDiff (co x) w).2.2 ^ 2 := by positivity
        rw [h5]; nlinarith
  · obtain ⟨θ₀, ρ, hρ, h4⟩ := graph_rigid (fun z hz => by simp only [hg]; linarith [norm_nonneg z]) hφ hτ
    refine not_differentiableAt_norm_zero ℂ ?_
    have h7 : DifferentiableAt ℝ (fun z : ℂ => 4 * (1 + v) - 4 * τ z) 0 := (hd.const_mul 4).const_sub _
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    rw [h4 z (mem_ball_zero_iff.1 hz)]
    simp only [hg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    ring

end Rough

end EGeZeroAddParam
end GX
