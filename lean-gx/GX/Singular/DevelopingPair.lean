import GX.Singular.Compare

/-!
# A developing map and its holonomy determine a structure of singular `(G, X)`-manifold

For `lectures/particles/03-developing.tex`, `thm:pair` and `cor:same-image`. 0 `sorry`, standard axioms only. No row
of a paper is claimed.

* `GX.existsUnique_maximalAEAtlas_of_developing`: `p : E → M` is a local homeomorphism onto a portly set (for
  instance the universal covering of `M ∖ S`, `S` skeletal, followed by the inclusion), and `D : E → X` a local
  homeomorphism. Nothing is asked of `M`, neither Hausdorff nor connected, and the action need not be faithful.
  `GX.cylinder_existsUnique` is the case `E = ]0, +∞[ × ℝ × Z`, `M = ℂ × Z`, with the charts written down.
* `GX.exists_homeomorph_of_range_eq`: two manifolds without singular point, with injective developing maps, the
  same image and the same group, are isomorphic. For flat spacetimes, with the isomorphism of the universal
  coverings: `GX.BTZHolInj.exists_isometry_of_range_eq`.
-/

namespace GX

open Set Filter Topology

variable {G X E M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [TopologicalSpace E] [TopologicalSpace M]

/-- **The pair determines the structure, and every pair gives one.** Let `p : E → M` be a local homeomorphism
onto a portly set, and `D : E → X` a local homeomorphism. Suppose that two points `x`, `y` of `E` with the same
image in `M` are exchanged by a local automorphism `γ` of `p` near `x`, along which `D` is multiplied by an
element of `G`; for the universal covering of `M ∖ S` this is `D (γ z) = ρ γ • D z`. There is one and only one
maximal almost everywhere atlas on `M` for which `D` is a developing map, that is, near each point of `E` a chart
read through `p`, multiplied by an element of `G`. In particular the points of `p(E)` are regular for it. -/
theorem existsUnique_maximalAEAtlas_of_developing {p : E → M} {D : E → X} (hp : IsLocalHomeomorph p)
    (hO : IsPortly (range p)) (hD : IsLocalHomeomorph D)
    (h : ∀ x y, p x = p y → ∃ γ : E → E, ContinuousAt γ x ∧ γ x = y ∧
      ∃ g : G, ∀ᶠ z in 𝓝 x, p (γ z) = p z ∧ D (γ z) = g • D z) :
    ∃! 𝓜 : Set (OpenPartialHomeomorph M X), IsMaximalAEAtlas G 𝓜 ∧
      ∀ z, ∃ e ∈ 𝓜, p z ∈ e.source ∧ ∃ g : G, ∀ᶠ z' in 𝓝 z, D z' = g • e (p z') := by
  have push : ∀ (z : E) {P : M → Prop}, (∀ᶠ z' in 𝓝 z, P (p z')) → ∀ᶠ y in 𝓝 (p z), P y := by
    intro z P hP
    rw [← hp.map_nhds_eq z]; exact hP
  let 𝒜 : Set (OpenPartialHomeomorph M X) := {c | c.source ⊆ range p ∧
    ∀ z, p z ∈ c.source → ∃ g : G, ∀ᶠ z' in 𝓝 z, c (p z') = g • D z'}
  have h𝒜 : IsGXAtlas G 𝒜 := by
    refine isGXAtlas_of_eventually fun c hc c' hc' y hy => ?_
    obtain ⟨z, rfl⟩ := hc.1 hy.1
    obtain ⟨g, hg⟩ := hc.2 z hy.1
    obtain ⟨g', hg'⟩ := hc'.2 z hy.2
    refine ⟨g' * g⁻¹, push z ?_⟩
    filter_upwards [hg, hg'] with z' h1 h2
    rw [h1, h2, mul_smul, inv_smul_smul]
  have hcov : ∀ z, ∃ c ∈ 𝒜, p z ∈ c.source := by
    intro z
    obtain ⟨e, hze, rfl⟩ := hp z
    obtain ⟨d, hzd, rfl⟩ := hD z
    refine ⟨e.symm.trans d, ⟨?_, ?_⟩, ?_⟩
    · intro y hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact ⟨e.symm y, e.right_inv hy.1⟩
    · intro x hx
      rw [OpenPartialHomeomorph.trans_source] at hx
      have hex : e (e.symm (e x)) = e x := e.right_inv hx.1
      obtain ⟨γ, hγc, hγx, g, hg⟩ := h x (e.symm (e x)) hex.symm
      refine ⟨g, ?_⟩
      have hs : ∀ᶠ z' in 𝓝 x, γ z' ∈ e.source :=
        hγc.eventually (by rw [hγx]; exact e.open_source.mem_nhds (e.map_target hx.1))
      filter_upwards [hg, hs] with z' h1 h2
      rw [← h1.2, ← h1.1]
      show d (e.symm (e (γ z'))) = d (γ z')
      rw [e.left_inv h2]
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨e.map_source hze, by show e.symm (e z) ∈ d.source; rwa [e.left_inv hze]⟩
  have hsupp : support 𝒜 = ((range p)ᶜ)ᶜ := by
    rw [compl_compl]
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨c, hc, hyc⟩ := mem_support.1 hy
      exact hc.1 hyc
    · rintro _ ⟨z, rfl⟩
      obtain ⟨c, hc, hz⟩ := hcov z
      exact mem_support.2 ⟨c, hc, hz⟩
  have hS : IsSkeletal (range p)ᶜ := by
    show IsPortly ((range p)ᶜ)ᶜ
    rwa [compl_compl]
  obtain ⟨⟨𝓜, ⟨hm, hsub⟩, huniq⟩, -⟩ := existsUnique_maximalAEAtlas_of_isSkeletal hS h𝒜 hsupp
  refine ⟨𝓜, ⟨hm, fun z => ?_⟩, fun 𝓝' h𝓝' => huniq _ ⟨h𝓝'.1, fun c hc => ?_⟩⟩
  · obtain ⟨c, hc, hz⟩ := hcov z
    obtain ⟨g, hg⟩ := hc.2 z hz
    refine ⟨c, hsub hc, hz, g⁻¹, ?_⟩
    filter_upwards [hg] with z' h1
    rw [h1, inv_smul_smul]
  · refine h𝓝'.1.mem_of_compatible fun c' hc' y hy => ?_
    obtain ⟨z, rfl⟩ := hc.1 hy.1
    obtain ⟨e, he, hze, g, hg⟩ := h𝓝'.2 z
    obtain ⟨g', hg'⟩ := hc.2 z hy.1
    obtain ⟨a, ha⟩ := h𝓝'.1.1.1.eventually_smul_eq he hc' hze hy.2
    refine ⟨a * (g' * g)⁻¹, push z ?_⟩
    filter_upwards [hg, hg', hp.continuous.continuousAt.eventually ha] with z' h1 h2 h3
    rw [h3, h2, h1, mul_smul, ← mul_smul g' g, inv_smul_smul]

/-- **Same image and same group: isomorphic.** Let `p : E → M` and `p' : E' → M'` be surjective local
homeomorphisms, for instance two universal coverings, and let `D`, `D'` be injective local homeomorphisms to `X`
with the same image. Suppose that the fibres of `p` and those of `p'` are, read by `D` and by `D'`, the orbits of
one subgroup `H` of `G`, the image of the two holonomies. If `𝓜` and `𝓜'` are maximal almost everywhere atlases
for which `D` and `D'` are developing maps, there is a homeomorphism `M → M'` over `D'⁻¹ ∘ D`, and it is an
isomorphism of singular manifolds. -/
theorem exists_homeomorph_of_range_eq {E' M' : Type*} [TopologicalSpace E'] [TopologicalSpace M']
    {p : E → M} {p' : E' → M'} {D : E → X} {D' : E' → X} (hp : IsLocalHomeomorph p)
    (hp' : IsLocalHomeomorph p') (hs : Function.Surjective p) (hs' : Function.Surjective p')
    (hD : IsLocalHomeomorph D) (hD' : IsLocalHomeomorph D') (hi : Function.Injective D)
    (hi' : Function.Injective D') (hr : range D = range D') {H : Subgroup G}
    (h : ∀ x y, p x = p y ↔ ∃ g ∈ H, D y = g • D x) (h' : ∀ x y, p' x = p' y ↔ ∃ g ∈ H, D' y = g • D' x)
    {𝓜 : Set (OpenPartialHomeomorph M X)} {𝓜' : Set (OpenPartialHomeomorph M' X)}
    (hm : IsMaximalAEAtlas G 𝓜) (hm' : IsMaximalAEAtlas G 𝓜')
    (hdev : ∀ z, ∃ e ∈ 𝓜, p z ∈ e.source ∧ ∃ g : G, ∀ᶠ z' in 𝓝 z, D z' = g • e (p z'))
    (hdev' : ∀ z, ∃ e ∈ 𝓜', p' z ∈ e.source ∧ ∃ g : G, ∀ᶠ z' in 𝓝 z, D' z' = g • e (p' z')) :
    ∃ f : M ≃ₜ M', (∀ x x', D x = D' x' → f (p x) = p' x') ∧ IsAEMorphismOf G 𝓜 𝓜' f ∧
      IsAEMorphismOf G 𝓜' 𝓜 f.symm := by
  let L : E ≃ₜ E' := ((hD.isOpenEmbedding_of_injective hi).toHomeomorph.trans (Homeomorph.setCongr hr)).trans
    (hD'.isOpenEmbedding_of_injective hi').toHomeomorph.symm
  have hL : ∀ x, D' (L x) = D x := fun x =>
    congrArg Subtype.val ((hD'.isOpenEmbedding_of_injective hi').toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr ((hD.isOpenEmbedding_of_injective hi).toHomeomorph x)))
  have hLp : ∀ x y, p x = p y ↔ p' (L x) = p' (L y) := fun x y => by rw [h, h', hL, hL]
  have hq := hp.isOpenMap.isQuotientMap hp.continuous hs
  have hq' := hp'.isOpenMap.isQuotientMap hp'.continuous hs'
  let f₀ : M → M' := fun y => p' (L (Function.surjInv hs y))
  let f₁ : M' → M := fun y => p (L.symm (Function.surjInv hs' y))
  have hf₀ : ∀ x, f₀ (p x) = p' (L x) := fun x => (hLp _ _).1 (Function.surjInv_eq hs (p x))
  have hf₁ : ∀ x, f₁ (p' x) = p (L.symm x) := fun x => (hLp _ _).2 (by
    rw [L.apply_symm_apply, L.apply_symm_apply]; exact Function.surjInv_eq hs' (p' x))
  let f : M ≃ₜ M' :=
    { toFun := f₀
      invFun := f₁
      left_inv := fun y => by obtain ⟨x, rfl⟩ := hs y; rw [hf₀, hf₁, L.symm_apply_apply]
      right_inv := fun y => by obtain ⟨x, rfl⟩ := hs' y; rw [hf₁, hf₀, L.apply_symm_apply]
      continuous_toFun := hq.continuous_iff.2
        ((hp'.continuous.comp L.continuous).congr fun x => (hf₀ x).symm)
      continuous_invFun := hq'.continuous_iff.2
        ((hp.continuous.comp L.symm.continuous).congr fun x => (hf₁ x).symm) }
  have hf : ∀ x, f (p x) = p' (L x) := hf₀
  have hmor : IsAEMorphismOf G 𝓜 𝓜' f := by
    refine (isAEMorphismOf_iff hm'.1).2 ⟨f.continuous, univ, isPortly_univ, isOpen_univ, fun y _ => ?_,
      fun y _ => ?_, f.continuous.continuousOn, fun y _ c hc c' hc' hy hy' => ?_⟩
    · obtain ⟨z, rfl⟩ := hs y
      obtain ⟨e, he, hz, -⟩ := hdev z
      exact mem_support.2 ⟨e, he, hz⟩
    · obtain ⟨z, rfl⟩ := hs y
      obtain ⟨e, he, hz, -⟩ := hdev' (L z)
      exact mem_support.2 ⟨e, he, by rw [hf]; exact hz⟩
    · obtain ⟨z, rfl⟩ := hs y
      obtain ⟨e, he, hz, g, hg⟩ := hdev z
      obtain ⟨e', he', hz', g', hg'⟩ := hdev' (L z)
      rw [hf] at hy'
      obtain ⟨a, ha⟩ := hm.1.1.eventually_smul_eq hc he hy hz
      obtain ⟨b, hb⟩ := hm'.1.1.eventually_smul_eq he' hc' hz' hy'
      refine ⟨b * (g'⁻¹ * (g * a)), ?_⟩
      rw [← hp.map_nhds_eq z, eventually_map]
      filter_upwards [hg, hp.continuous.continuousAt.eventually ha, L.continuous.continuousAt.eventually hg',
        (hp'.continuous.comp L.continuous).continuousAt.eventually hb] with z' h1 h2 h3 h4
      have h4' : c' (p' (L z')) = b • e' (p' (L z')) := h4
      have h5 : e' (p' (L z')) = g'⁻¹ • D z' := by rw [← hL, h3, inv_smul_smul]
      rw [hf, h4', h5, h1, h2, mul_smul, mul_smul, mul_smul]
  exact ⟨f, fun x x' hx => by rw [hf, hi' ((hL x).trans hx)], hmor, hmor.symm_of_homeomorph hm hm'⟩

end GX
