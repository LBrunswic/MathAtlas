import GX.Singular.Compare
import GX.Singular.CylinderRegular
import GX.BTZ.PointTypes
import GX.Lorentz.LeafReduction

/-!
# The singular flat models along a leaf of `ℝ^{1,n}` are those of `ℝ^{1,2}` times `ℝ^{n−2}`

Target `T-gx-leaf-reduction` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label), (4) and (5).
Source, by hand: `lectures/particles/PLAN.md`, « The lemma which carries dimension n+1 »; `papers/bbs/REVIEW.md` § D.
0 `sorry`, standard axioms only. No row of a paper is claimed. The linear algebra, (1) to (3), is
`GX.Lorentz.LeafReduction`. The lecture notes say « sheet » for what is called a leaf here, the history of a particle.

## Main declarations (namespace `GX.Leaf`)

* **Products of models**, `ProdModel`: a homeomorphism `σ : X × E ≃ X'` and, for each `g ∈ G`, an element `ρ g` of `G'`
  which acts as `g × id`. `ProdModel.chart φ` is `σ ∘ (φ × id)`.
* **The product of a singular manifold by `E`**, for any rigid pairs `(G, X)`, `(G', X')`:
  `ProdModel.existsUnique_prod`, one and only one maximal almost everywhere atlas of `N × E` contains the charts `φ × id`, `φ` a
  chart of `N` (`prodStructure` is this structure; `eq_of_charts_subset`: an atlas of `N` with portly support is
  enough to determine it); **`ProdModel.sing_prod`, `Sing(N × E) = Sing(N) × E`**; `isAEMorphism_prodMap`, the
  product is functorial; `GX.IsPortly.prod_univ`, `GX.IsSkeletal.prod_univ`.
* **The key point**, `ProdModel.exists_chart_of_compatible`: a chart `ψ` of `N × E` around `(x, w)` compatible with the products
  gives a chart of `N` around `x`. On a box `B × C`, connected, the regular part `(B ∩ Reg N) × C` is connected, so there
  the element `g` of `G'` with `ψ = g ∘ σ ∘ (φ × id)` is one element, up to `ρ(G)`, by rigidity. So `σ⁻¹ ∘ g⁻¹ ∘ ψ` is
  `(y, v) ↦ (f(y, v), v)` with `f` locally constant in `v`; by density this holds on the whole box, where
  `σ⁻¹ ∘ g⁻¹ ∘ ψ = f × id`, and `f` is the chart.
* **(4) The flat case**, `flat_prod`: for `N` a singular `(Isom₀(ℝ^{1,k}), ℝ^{1,k})`-manifold, `N × ℝᵐ` has one structure of singular
  `(Isom₀(ℝ^{1,k+m}), ℝ^{1,k+m})`-manifold with the charts `φ × id`, and its singular set is `Sing(N) × ℝᵐ`. `k = 2`, `m = n − 2` is the
  case of the lecture notes; `N` may contain collisions. `flatProd_eq_comp`: the frames which differ by an isometry give the
  same structure.
* **The models along a leaf**, `leafDev P u (r, θ, v) = v + r u(θ)` on `ℂ × P`, with `u(θ + 1) = A u(θ)`, `A ∈ Γ_P`: the curve of the
  directions `[u(θ)]` of `S(V/P)` is the link. `existsUnique_leaf`: one and only one structure. `leaf_model`: for
  `P = F(L × ℝᵐ)`, this model is isomorphic to (the model along `L` in `ℝ^{1,k}`) `× ℝᵐ`, over the identity of `ℂ` and by `F` on the
  leaf; the link of the second has the same directions and the holonomy is the restriction of `A`. With
  `exists_frame_of_codim_two` (`L = ℝ p`, `k = 2`) this is every model `leafDev P u` along a subspace `P` of codimension `2`,
  time-like, space-like or degenerate; for the circles, see SCOPE (a). `exists_instance_leaf_model`: all the hypotheses at once.
* **(5)** `sing_string`: the string of angle `α`, `𝔼_α × ℝᵐ`, `𝔼_α = GX.MassModel α`, is homeomorphic to `ℂ × (ℝ × ℝᵐ)`, singular
  exactly along `{0} × ℝ × ℝᵐ` if `α ≠ 2π` and nowhere if `α = 2π`; for `m = 1` it is a singular spacetime of `ℝ^{1,3}`.
  `sing_btzLeaf`: `𝔼₀ × ℝᵐ` is singular exactly along `{0} × ℝ × ℝᵐ`.

## Hypothesis checklist

| target | here |
|---|---|
| `N` a singular flat manifold in the sense of the maximal atlas | ✓ `SingularGXStructure`, for any rigid pair |
| « if a hypothesis is needed » | `N` locally connected, which is in the definition of a singular manifold: it gives the connected boxes. `N` Hausdorff and second countable are not used |
| `E` | locally connected, Hausdorff for the singular set (« the second coordinate of `σ⁻¹ g⁻¹ ψ` is `v` » passes to the closure) |
| « one structure whose charts contain the products » | ✓ one and only one |
| « `Sing(N) × W` » | ✓ |
| « the models along `P` are the models of `ℝ^{1,2}` times `W` » | ✓ `leaf_model`, the structures developed by one formula; the section `u` need not be orthogonal to the leaf |
| the string, `α ≠ 2π` iff singular | ✓ and where |

## SCOPE (disclosed)

* **(a) The leaf model** is the one developed by a continuous lift `u` of the link with `u(θ + 1) = A u(θ)`. That each
  `(Γ_P, S(V/P))`-circle has such a lift is `nonempty_sheetDev`, in `GX.BBS.SheetType`.
* **(b) `ℂ × L`, `L = ℝ p`, is identified with the cone `e(𝔢(C))` of bbs**, `κ = 0`, over the link `C` in `GX.BBS.SheetType`, `exists_bridge`; for the
  time-like and the extreme BTZ-like links `GX.FlatCones` does it with `𝔼_α` and `𝔼₀`.
* **(c) Space-like leaves of codimension `3`**: `flat_prod` applied to a cone over a singular HS-sphere gives the junction. That
  every singular manifold which is a cone along such a leaf is of this form is not stated.
* **(d)** Nothing on the causal relations of `N × ℝᵐ`, and nothing for `κ ≠ 0`, where a product is not a model.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BTZ.PointTypes`.
-/

noncomputable section

open Set Filter Topology

namespace GX.Leaf

/-! ## 1. Products of a portly set and of a chart -/

section Portly

variable {N E : Type*} [TopologicalSpace N] [TopologicalSpace E] [LocallyConnectedSpace N]
  [LocallyConnectedSpace E]

/-- **The product of a portly subset of `N` by `E` is portly**, `N` and `E` locally connected. -/
theorem _root_.GX.IsPortly.prod_univ {U : Set N} (hU : IsPortly U) : IsPortly (U ×ˢ (univ : Set E)) := by
  have hd : Dense (U ×ˢ (univ : Set E)) := hU.dense.prod dense_univ
  refine ⟨hU.isOpen.prod isOpen_univ, hd, fun W hW hWc => ?_⟩
  refine isPreconnected_of_local hWc inter_subset_left (fun x hx => hW.inter_closure ⟨hx, hd x⟩)
    fun x hx => ?_
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hx)
  obtain ⟨B, hBu, hBo, hxB, hBc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x.1 u hu
  obtain ⟨C, hCv, hCo, hxC, hCc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x.2 v hv
  refine ⟨B ×ˢ C, hBo.prod hCo, ⟨hxB, hxC⟩, ?_⟩
  have h : (B ×ˢ C) ∩ (W ∩ U ×ˢ (univ : Set E)) = (B ∩ U) ×ˢ C := by
    ext y
    exact ⟨fun h => ⟨⟨h.1.1, h.2.2.1⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩,
      huv ⟨hBu h.1.1, hCv h.2⟩, h.1.2, trivial⟩⟩
  rw [h]
  exact (hU.isPreconnected_inter hBo hBc.isPreconnected).prod hCc.isPreconnected

/-- The product of a skeletal subset of `N` by `E` is skeletal. -/
theorem _root_.GX.IsSkeletal.prod_univ {S : Set N} (hS : IsSkeletal S) :
    IsSkeletal (S ×ˢ (univ : Set E)) := by
  have h := IsPortly.prod_univ (E := E) hS
  have he : (S ×ˢ (univ : Set E))ᶜ = Sᶜ ×ˢ univ := by ext; simp
  rw [IsSkeletal, he]; exact h

end Portly

/-- A function which is locally constant on a preconnected set is constant on it. -/
theorem eq_of_locally_const {α β : Type*} [TopologicalSpace α] {S : Set α} (hS : IsPreconnected S)
    {f : α → β} (h : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ S → f y = f x) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  haveI := isPreconnected_iff_preconnectedSpace.1 hS
  have hl : IsLocallyConstant (S.restrict f) := (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
    have := continuous_subtype_val.continuousAt.eventually (h z.1 z.2)
    exact this.mono fun y hy => hy y.2
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- **A model which is a product**: a homeomorphism `σ` of `X × E` onto `X'`, and for each `g ∈ G` an element `ρ g`
of `G'` whose action, read by `σ`, is `g × id`. For `(Isom₀(ℝ^{1,2}), ℝ^{1,2})`, `E = ℝᵐ` and
`(Isom₀(ℝ^{1,2+m}), ℝ^{1,2+m})` it is given by a frame, `GX.Leaf.Frame.model`. -/
structure ProdModel (G X E G' X' : Type*) [Group G] [Group G'] [TopologicalSpace X] [TopologicalSpace E]
    [TopologicalSpace X'] [MulAction G X] [MulAction G' X'] where
  /-- the homeomorphism -/
  σ : (X × E) ≃ₜ X'
  /-- the map on the groups -/
  ρ : G → G'
  smul_eq : ∀ g x w, σ (g • x, w) = ρ g • σ (x, w)

variable {G X E G' X' : Type*} [Group G] [Group G'] [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace X'] [MulAction G X] [MulAction G' X']
  {N : Type*} [TopologicalSpace N] (D : ProdModel G X E G' X')

namespace ProdModel

/-- The chart `φ × id` of `N × E`, followed by `σ`. -/
def chart (φ : OpenPartialHomeomorph N X) : OpenPartialHomeomorph (N × E) X' :=
  (φ.prod (OpenPartialHomeomorph.refl E)).transHomeomorph D.σ

theorem chart_source (φ : OpenPartialHomeomorph N X) : (D.chart φ).source = φ.source ×ˢ univ := rfl

theorem chart_apply (φ : OpenPartialHomeomorph N X) (x : N × E) : D.chart φ x = D.σ (φ x.1, x.2) := rfl

theorem mem_chart_source {φ : OpenPartialHomeomorph N X} {x : N × E} :
    x ∈ (D.chart φ).source ↔ x.1 ∈ φ.source := by rw [chart_source]; simp

/-- The charts `φ × id`, `φ` in a set of charts of `N`. -/
def charts (𝒜 : Set (OpenPartialHomeomorph N X)) : Set (OpenPartialHomeomorph (N × E) X') := D.chart '' 𝒜

/-- The charts `φ × id` cover `supp(𝒜) × E`. -/
theorem support_charts (𝒜 : Set (OpenPartialHomeomorph N X)) :
    support (D.charts 𝒜) = support 𝒜 ×ˢ (univ : Set E) := by
  ext x
  rw [mem_support, mem_prod, mem_support]
  constructor
  · rintro ⟨_, ⟨φ, hφ, rfl⟩, hx⟩
    exact ⟨⟨φ, hφ, D.mem_chart_source.1 hx⟩, trivial⟩
  · rintro ⟨⟨φ, hφ, hx⟩, -⟩
    exact ⟨_, ⟨φ, hφ, rfl⟩, D.mem_chart_source.2 hx⟩

variable [ContinuousConstSMul G X] [ContinuousConstSMul G' X'] [LocallyConnectedSpace X]

/-- The charts `φ × id` form a `(G', X')`-atlas. -/
theorem isGXAtlas_charts [IsRigidAction G' X'] {𝒜 : Set (OpenPartialHomeomorph N X)}
    (h : IsGXAtlas G 𝒜) : IsGXAtlas G' (D.charts 𝒜) := by
  refine isGXAtlas_of_eventually ?_
  rintro _ ⟨φ, hφ, rfl⟩ _ ⟨φ', hφ', rfl⟩ x ⟨hx, hx'⟩
  obtain ⟨g, hg⟩ := h.eventually_smul_eq hφ hφ' (D.mem_chart_source.1 hx) (D.mem_chart_source.1 hx')
  refine ⟨D.ρ g, ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hg] with z hz
  rw [D.chart_apply, D.chart_apply, hz, D.smul_eq]

section Descent

variable [LocallyConnectedSpace N] [LocallyConnectedSpace E] [T2Space X] [T2Space E]
  [IsRigidAction G' X']

/-- **The key point: a chart of `N × E` compatible with the products gives a chart of `N`.** Let `𝒜` be a
`(G, X)`-atlas of a portly subset of `N`, and `ψ` a homeomorphism from a neighbourhood of `(x, w)` in `N × E` onto an
open set of `X'`, which differs by elements of `G'` from the charts `φ × id`, `φ ∈ 𝒜`, near each point of
their domains. Then there is a homeomorphism from a neighbourhood of `x` onto an open set of `X` which differs
by elements of `G` from the charts of `𝒜`. -/
theorem exists_chart_of_compatible {𝒜 : Set (OpenPartialHomeomorph N X)} (h𝒜 : IsGXAtlas G 𝒜)
    (hP : IsPortly (support 𝒜)) {ψ : OpenPartialHomeomorph (N × E) X'}
    (hψ : ∀ e ∈ D.charts 𝒜, ∀ y ∈ ψ.source ∩ e.source, ∃ g : G', ∀ᶠ z in 𝓝 y, e z = g • ψ z)
    {x : N} {w : E} (hx : (x, w) ∈ ψ.source) :
    ∃ φ : OpenPartialHomeomorph N X, x ∈ φ.source ∧
      ∀ e ∈ 𝒜, ∀ y ∈ φ.source ∩ e.source, ∃ g : G, ∀ᶠ z in 𝓝 y, e z = g • φ z := by
  classical
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (ψ.open_source.mem_nhds hx)
  obtain ⟨B, hBu, hBo, hxB, hBc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x u hu
  obtain ⟨C, hCv, hCo, hwC, hCc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance w v hv
  have hBC : B ×ˢ C ⊆ ψ.source := (prod_mono hBu hCv).trans huv
  set U := support 𝒜 with hU
  set S : Set (N × E) := (B ∩ U) ×ˢ C with hS
  have hSc : IsPreconnected S := (hP.isPreconnected_inter hBo hBc.isPreconnected).prod hCc.isPreconnected
  have hSo : IsOpen S := (hBo.inter hP.isOpen).prod hCo
  have hSsub : S ⊆ B ×ˢ C := prod_mono inter_subset_left subset_rfl
  have hScl : B ×ˢ C ⊆ closure S := by
    rw [hS, closure_prod_eq]
    exact prod_mono (fun y hy => hBo.inter_closure ⟨hy, hP.dense y⟩) subset_closure
  -- `Q q g`: near `q`, `ψ` is `g ∘ σ ∘ (φ × id)`, `φ` a translate of a chart of `𝒜`
  let Q : N × E → G' → Prop := fun q g => ∃ e ∈ 𝒜, ∃ h : G, q.1 ∈ e.source ∧
    ∀ᶠ z in 𝓝 q, ψ z = g • D.σ (h • e z.1, z.2)
  have hloc : ∀ q ∈ S, ∃ e ∈ 𝒜, q.1 ∈ e.source ∧ ∃ k : G', ∀ᶠ z in 𝓝 q, ψ z = k • D.σ (e z.1, z.2) := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := mem_support.1 hq.1.2
    obtain ⟨g, hg⟩ := hψ _ ⟨e, he, rfl⟩ q ⟨hBC (hSsub hq), D.mem_chart_source.2 hqe⟩
    refine ⟨e, he, hqe, g⁻¹, hg.mono fun z hz => ?_⟩
    rw [← D.chart_apply, hz, inv_smul_smul]
  have hconst : ∀ g₀ : G', ∀ q ∈ S, ∀ᶠ q' in 𝓝 q, q' ∈ S → Q q' g₀ = Q q g₀ := by
    intro g₀ q hq
    obtain ⟨e, he, hqe, k, hk⟩ := hloc q hq
    have key : ∀ q', q'.1 ∈ e.source → (∀ᶠ z in 𝓝 q', ψ z = k • D.σ (e z.1, z.2)) →
        (Q q' g₀ ↔ ∃ h : G, ∀ p : X', k • p = (g₀ * D.ρ h) • p) := by
      intro q' hq'e hk'
      constructor
      · rintro ⟨e₁, he₁, h, hq'₁, hev⟩
        obtain ⟨a, ha⟩ := h𝒜.eventually_smul_eq he he₁ hq'e hq'₁
        have hall : ∀ᶠ z in 𝓝 q', k • D.chart e z = (g₀ * D.ρ (h * a)) • D.chart e z ∧
            z ∈ (D.chart e).source := by
          filter_upwards [hk', hev, continuous_fst.continuousAt.eventually ha,
            (D.chart e).open_source.mem_nhds (D.mem_chart_source.2 hq'e)] with z h1 h2 h3 h4
          refine ⟨?_, h4⟩
          rw [D.chart_apply, ← h1, h2, h3, ← mul_smul, D.smul_eq, mul_smul]
        obtain ⟨t, ht, hto, hqt⟩ := mem_nhds_iff.1 hall
        refine ⟨h * a, IsRigidAction.smul_eq_of_eqOn ((D.chart e).isOpen_image_of_subset_source hto
          fun z hz => (ht hz).2) ⟨_, mem_image_of_mem _ hqt⟩ ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact (ht hz).1
      · rintro ⟨h, hh⟩
        refine ⟨e, he, h, hq'e, hk'.mono fun z hz => ?_⟩
        rw [hz, D.smul_eq, hh, mul_smul]
    filter_upwards [eventually_eventually_nhds.2 hk,
      (e.open_source.preimage continuous_fst).mem_nhds hqe] with q' h1 h2 _
    exact propext ((key q' h2 h1).trans (key q hqe hk).symm)
  obtain ⟨y₀, hy₀B, hy₀U⟩ := hP.dense.inter_open_nonempty B hBo ⟨x, hxB⟩
  have hq₀ : ((y₀, w) : N × E) ∈ S := ⟨⟨hy₀B, hy₀U⟩, hwC⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, Q (y₀, w) g₀ := by
    obtain ⟨e, he, hqe, k, hk⟩ := hloc _ hq₀
    exact ⟨k, e, he, 1, hqe, hk.mono fun z hz => by rw [one_smul]; exact hz⟩
  have hQ : ∀ q ∈ S, Q q g₀ := fun q hq => by
    rw [eq_of_locally_const hSc (f := fun q => Q q g₀) (hconst g₀) hq hq₀]; exact hg₀
  -- `χ = σ⁻¹ ∘ g₀⁻¹ ∘ ψ`, on the box `B × C`, is `f × id`
  let χ : OpenPartialHomeomorph (N × E) (X × E) :=
    (ψ.restrOpen (B ×ˢ C) (hBo.prod hCo)).transHomeomorph
      ((Homeomorph.smul g₀⁻¹).trans D.σ.symm)
  have hχs : χ.source = B ×ˢ C := inter_eq_right.2 hBC
  have hχa : ∀ z, χ z = D.σ.symm (g₀⁻¹ • ψ z) := fun z => rfl
  have hχc : ContinuousOn χ (B ×ˢ C) := hχs ▸ χ.continuousOn
  have hχQ : ∀ q ∈ S, ∃ e ∈ 𝒜, ∃ h : G, q.1 ∈ e.source ∧ ∀ᶠ z in 𝓝 q, χ z = (h • e z.1, z.2) := by
    intro q hq
    obtain ⟨e, he, h, hqe, hev⟩ := hQ q hq
    refine ⟨e, he, h, hqe, hev.mono fun z hz => ?_⟩
    rw [hχa, hz, inv_smul_smul, Homeomorph.symm_apply_apply]
  have h2 : EqOn (fun q => (χ q).2) Prod.snd (B ×ˢ C) := by
    refine EqOn.of_subset_closure (fun q hq => ?_) (continuous_snd.comp_continuousOn hχc)
      continuous_snd.continuousOn hSsub hScl
    obtain ⟨e, -, h, -, hev⟩ := hχQ q hq
    exact congrArg Prod.snd hev.self_of_nhds
  have h1 : ∀ v ∈ C, EqOn (fun y => (χ (y, v)).1) (fun y => (χ (y, w)).1) B := by
    intro v hv
    have hc : ∀ v ∈ C, ContinuousOn (fun y => (χ (y, v)).1) B := fun v hv =>
      continuous_fst.comp_continuousOn (hχc.comp (by fun_prop) fun y hy => ⟨hy, hv⟩)
    refine EqOn.of_subset_closure (s := B ∩ U) (fun y hy => ?_) (hc v hv) (hc w hwC) inter_subset_left
      fun y hy => hBo.inter_closure ⟨hy, hP.dense y⟩
    refine eq_of_locally_const hCc.isPreconnected (f := fun v => (χ (y, v)).1) (fun v hv => ?_) hv hwC
    obtain ⟨e, -, h, -, hev⟩ := hχQ (y, v) ⟨hy, hv⟩
    have h3 : ∀ᶠ v' in 𝓝 v, χ (y, v') = (h • e y, v') :=
      (Continuous.prodMk_right y).continuousAt.eventually hev
    filter_upwards [h3] with v' hv' _
    rw [hv', hev.self_of_nhds]
  let f : N → X := fun y => (χ (y, w)).1
  have hχf : ∀ y ∈ B, ∀ v ∈ C, χ (y, v) = (f y, v) := fun y hy v hv =>
    Prod.ext (h1 v hv hy) (h2 (show (y, v) ∈ B ×ˢ C from ⟨hy, hv⟩))
  have hfi : InjOn f B := fun y hy y' hy' h => by
    have : χ (y, w) = χ (y', w) := by rw [hχf y hy w hwC, hχf y' hy' w hwC, h]
    exact congrArg Prod.fst (χ.injOn (by rw [hχs]; exact ⟨hy, hwC⟩) (by rw [hχs]; exact ⟨hy', hwC⟩) this)
  have hfc : ContinuousOn f B :=
    continuous_fst.comp_continuousOn (hχc.comp (by fun_prop) fun y hy => ⟨hy, hwC⟩)
  have hfo : ∀ O ⊆ B, IsOpen O → IsOpen (f '' O) := fun O hOB hO => by
    have h3 : IsOpen (χ '' (O ×ˢ C)) := χ.isOpen_image_of_subset_source (hO.prod hCo)
      (by rw [hχs]; exact prod_mono hOB subset_rfl)
    have h4 : f '' O = Prod.fst '' (χ '' (O ×ˢ C)) := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨(y, w), ⟨hy, hwC⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩, rfl⟩
        exact ⟨y, hy, by rw [hχf y (hOB hy) v hv]⟩
    rw [h4]; exact isOpenMap_fst _ h3
  haveI : Nonempty N := ⟨x⟩
  let φ : OpenPartialHomeomorph N X := OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hfi.toPartialEquiv f B) hfc (by
      intro O hO
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      have : (B.restrict f) '' (Subtype.val ⁻¹' O') = f '' (B ∩ O') := by
        rw [Set.restrict_eq, image_comp, Subtype.image_preimage_coe]
      show IsOpen ((B.restrict f) '' (Subtype.val ⁻¹' O'))
      rw [this]
      exact hfo _ inter_subset_left (hBo.inter hO')) hBo
  refine ⟨φ, hxB, fun e he y hy => ?_⟩
  have hyB : y ∈ B := hy.1
  have hyS : ((y, w) : N × E) ∈ S := ⟨⟨hyB, mem_support.2 ⟨e, he, hy.2⟩⟩, hwC⟩
  obtain ⟨e₁, he₁, h, hye₁, hev⟩ := hχQ _ hyS
  obtain ⟨a, ha⟩ := h𝒜.eventually_smul_eq he₁ he hye₁ hy.2
  have h3 : ∀ᶠ z in 𝓝 y, χ (z, w) = (h • e₁ z, w) := (Continuous.prodMk_left w).continuousAt.eventually hev
  refine ⟨a * h⁻¹, ?_⟩
  filter_upwards [ha, h3] with z hz hz'
  show e z = (a * h⁻¹) • (χ (z, w)).1
  rw [hz', hz, mul_smul, inv_smul_smul]

end Descent

/-! ## 2. The product of a singular manifold by `E` -/

section Structure

variable [LocallyConnectedSpace N] [LocallyConnectedSpace E] [IsRigidAction G' X'] [LocallyConnectedSpace X']
  [T2Space X']

omit [LocallyConnectedSpace X'] [T2Space X'] in
theorem isAEAtlas_charts {𝒜 : Set (OpenPartialHomeomorph N X)} (h : IsAEAtlas G 𝒜) :
    IsAEAtlas G' (D.charts 𝒜) :=
  ⟨D.isGXAtlas_charts h.1, by rw [D.support_charts]; exact h.2.prod_univ⟩

/-- **The singular `(G', X')`-manifold `N × E`**: the maximal almost everywhere atlas which contains the charts
`φ × id`, `φ` a chart of `N`. -/
@[reducible] def prodStructure [SingularGXStructure G X N] : SingularGXStructure G' X' (N × E) :=
  ⟨maximalAEAtlas G' (D.charts (aeAtlas G X N)),
    (D.isAEAtlas_charts (isMaximalAEAtlas_aeAtlas G X N).1).isMaximalAEAtlas_maximalAEAtlas⟩

end Structure

section Structure

variable [LocallyConnectedSpace N] [LocallyConnectedSpace E] [IsRigidAction G' X'] [LocallyConnectedSpace X']
  [T2Space X'] [SingularGXStructure G X N]

/-- The product charts are charts. -/
theorem charts_subset : D.charts (aeAtlas G X N) ⊆ (D.prodStructure (N := N)).aeAtlas :=
  (D.isAEAtlas_charts (isMaximalAEAtlas_aeAtlas G X N).1).subset_maximalAEAtlas

/-- Any atlas of `N` with portly support is enough to determine the product: a maximal atlas which
contains the charts `φ × id`, `φ ∈ 𝒜`, is the one of `N × E`. -/
theorem eq_of_charts_subset {𝒜 : Set (OpenPartialHomeomorph N X)} (h𝒜 : 𝒜 ⊆ aeAtlas G X N)
    (hP : IsPortly (support 𝒜)) {𝓜 : Set (OpenPartialHomeomorph (N × E) X')} (h𝓜 : IsMaximalAEAtlas G' 𝓜)
    (hsub : D.charts 𝒜 ⊆ 𝓜) : 𝓜 = (D.prodStructure (N := N)).aeAtlas := by
  have hae : IsAEAtlas G' (D.charts 𝒜) :=
    D.isAEAtlas_charts ⟨(isMaximalAEAtlas_aeAtlas G X N).1.1.mono h𝒜, hP⟩
  have huniq : ∀ 𝓝' : Set (OpenPartialHomeomorph (N × E) X'), IsMaximalAEAtlas G' 𝓝' → D.charts 𝒜 ⊆ 𝓝' →
      𝓝' = maximalAEAtlas G' (D.charts 𝒜) := fun 𝓝' h h' => by
    rw [maximalAEAtlas_eq_of_aeLe hae h.1 (h.1.1.isThinner_completion_of_subset h'), h.maximalAEAtlas_eq]
  rw [huniq 𝓜 h𝓜 hsub]
  exact (huniq _ (D.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas
    ((image_mono h𝒜).trans D.charts_subset)).symm

/-- **One and only one structure of singular `(G', X')`-manifold on `N × E` has the products `φ × id` among its
charts**, `φ` a chart of `N`. -/
theorem existsUnique_prod : ∃! 𝓜 : Set (OpenPartialHomeomorph (N × E) X'),
    IsMaximalAEAtlas G' 𝓜 ∧ D.charts (aeAtlas G X N) ⊆ 𝓜 :=
  ⟨_, ⟨(D.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas, D.charts_subset⟩, fun _ h =>
    D.eq_of_charts_subset subset_rfl (isPortly_reg G X N) h.1 h.2⟩

/-- **`Sing(N × E) = Sing(N) × E`.** -/
theorem sing_prod [IsRigidAction G X] [T2Space X] [T2Space E] :
    letI := D.prodStructure (N := N)
    Sing G' X' (N × E) = Sing G X N ×ˢ (univ : Set E) := by
  letI := D.prodStructure (N := N)
  have hN := isMaximalAEAtlas_aeAtlas G X N
  have hM := isMaximalAEAtlas_aeAtlas G' X' (N × E)
  ext ⟨x, w⟩
  rw [mem_prod, ← not_iff_not]
  simp only [mem_univ, and_true, Sing, mem_compl_iff, not_not]
  constructor
  · intro h
    obtain ⟨ψ, hψ, hx⟩ := mem_support.1 h
    obtain ⟨φ, hxφ, hφ⟩ := D.exists_chart_of_compatible hN.1.1 hN.1.2 (fun e he y hy =>
      hM.1.1.eventually_smul_eq hψ (D.charts_subset he) hy.1 hy.2) hx
    exact mem_support.2 ⟨φ, hN.mem_of_compatible hφ, hxφ⟩
  · intro h
    obtain ⟨φ, hφ, hx⟩ := mem_support.1 h
    exact mem_support.2 ⟨_, D.charts_subset ⟨φ, hφ, rfl⟩, D.mem_chart_source.2 hx⟩

/-- **The product does not depend on the homeomorphism `σ` up to an element of `G'`.** -/
theorem prodStructure_eq_of_smul (D' : ProdModel G X E G' X') {g₀ : G'} (h : ∀ x, D'.σ x = g₀ • D.σ x) :
    (D'.prodStructure (N := N)).aeAtlas = (D.prodStructure (N := N)).aeAtlas := by
  refine D.eq_of_charts_subset subset_rfl (isPortly_reg G X N)
    (D'.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hM := (D'.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas
  refine hM.mem_of_compatible fun c hc y hy => ?_
  obtain ⟨a, ha⟩ := hM.1.1.eventually_smul_eq (D'.charts_subset ⟨φ, hφ, rfl⟩) hc
    (D'.mem_chart_source.2 (D.mem_chart_source.1 hy.1)) hy.2
  refine ⟨a * g₀, ha.mono fun z hz => ?_⟩
  rw [hz, D'.chart_apply, h, mul_smul, D.chart_apply]

/-- **The product of an isomorphism by the identity is an isomorphism**: more generally for the
homeomorphisms which are a.e. `(G, X)`-morphisms. -/
theorem isAEMorphism_prodMap {N' : Type*} [TopologicalSpace N'] [LocallyConnectedSpace N']
    [SingularGXStructure G X N'] [IsRigidAction G X] {f : N → N'} (hf : IsAEMorphism G X f) :
    IsAEMorphismOf G' (D.prodStructure (N := N)).aeAtlas (D.prodStructure (N := N')).aeAtlas
      (Prod.map f (id : E → E)) := by
  obtain ⟨hc, U, hU, hr⟩ := (isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas G X N').1).1 hf
  have hA := (D.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas.1
  have hB := (D.prodStructure (N := N')).isMaximalAEAtlas_aeAtlas.1
  have hch : ∀ x ∈ U ×ˢ (univ : Set E), ∃ e ∈ aeAtlas G X N, ∃ e' ∈ aeAtlas G X N', x.1 ∈ e.source ∧
      f x.1 ∈ e'.source := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_support.1 (hr.subset_support hx.1)
    obtain ⟨e', he', hxe'⟩ := mem_support.1 (hr.mapsTo hx.1)
    exact ⟨e, he, e', he', hxe, hxe'⟩
  refine (isAEMorphismOf_iff hB).2 ⟨hc.prodMap continuous_id, U ×ˢ univ, hU.prod_univ,
    IsRegularOn.of_exists hA.1 hB.1 (hU.isOpen.prod isOpen_univ) (fun x hx => ?_) (fun x hx => ?_)
      (hc.prodMap continuous_id).continuousOn fun x hx => ?_⟩
  all_goals obtain ⟨e, he, e', he', hxe, hxe'⟩ := hch x hx
  · exact mem_support.2 ⟨_, D.charts_subset ⟨e, he, rfl⟩, D.mem_chart_source.2 hxe⟩
  · exact mem_support.2 ⟨_, D.charts_subset ⟨e', he', rfl⟩, D.mem_chart_source.2 hxe'⟩
  · obtain ⟨g, hg⟩ := hr.exists_smul_eq x.1 hx.1 e he e' he' hxe hxe'
    refine ⟨_, D.charts_subset ⟨e, he, rfl⟩, _, D.charts_subset ⟨e', he', rfl⟩, D.mem_chart_source.2 hxe,
      D.mem_chart_source.2 hxe', D.ρ g, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually hg] with z hz
    show D.σ (e' (f z.1), z.2) = _
    rw [hz, D.smul_eq]; rfl

end Structure

end ProdModel

/-! ## 3. The flat case: `N × ℝᵐ`, `N` a singular flat manifold -/

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

variable {k m : ℕ}

/-- **A frame is a product model**: `σ = F`, `ρ(g) = g × id`. -/
def Frame.model (F : Frame k m) : ProdModel (𝐈 k) (𝕄 k) (𝔼 m) (𝐈 (k + m)) (𝕄 (k + m)) where
  σ := F.homeo
  ρ := F.isomExtend
  smul_eq g x w := (F.isomExtend_smul g x w).symm

theorem Frame.model_chart_apply (F : Frame k m) (φ : OpenPartialHomeomorph N (𝕄 k)) (x : N × 𝔼 m) :
    F.model.chart φ x = F (φ x.1, x.2) := rfl

/-- **The singular flat manifold `N × ℝᵐ`**, `N` a singular flat manifold of dimension `k + 1`. -/
@[reducible] def flatProd (N : Type*) [TopologicalSpace N] [LocallyConnectedSpace N] (k m : ℕ)
    [SingularGXStructure (𝐈 k) (𝕄 k) N] : SingularGXStructure (𝐈 (k + m)) (𝕄 (k + m)) (N × 𝔼 m) :=
  (Frame.std k m).model.prodStructure

/-- The structure is the same in the frames `(Frame.std k m).comp g`, `g ∈ SO₀(1, k + m)`. In a frame which reverses the
orientation the structure is another one, isomorphic to this one by `id × S`, `S` a reflection of `ℝᵐ` (by hand). -/
theorem flatProd_eq_comp [LocallyConnectedSpace N] [SingularGXStructure (𝐈 k) (𝕄 k) N]
    (g : Causal.Flat.lorentz (k + m)) :
    (((Frame.std k m).comp g).model.prodStructure (N := N)).aeAtlas = (flatProd N k m).aeAtlas :=
  (Frame.std k m).model.prodStructure_eq_of_smul _
    (g₀ := ⟨g.1.toAffineEquiv, Causal.Flat.mem_isom_iff.2 g.2⟩) fun _ => rfl

/-- **(4)** Let `N` be a singular `(Isom₀(ℝ^{1,k}), ℝ^{1,k})`-manifold (for `k = 2`, a singular flat spacetime of
dimension `2+1`). One and only one structure of singular `(Isom₀(ℝ^{1,k+m}), ℝ^{1,k+m})`-manifold on
`N × ℝᵐ` has the charts `φ × id`; and its singular set is `Sing(N) × ℝᵐ`. -/
theorem flat_prod [LocallyConnectedSpace N] [SingularGXStructure (𝐈 k) (𝕄 k) N] :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (N × 𝔼 m) (𝕄 (k + m))), IsMaximalAEAtlas (𝐈 (k + m)) 𝓜 ∧
      ∀ φ ∈ aeAtlas (𝐈 k) (𝕄 k) N, (Frame.std k m).model.chart φ ∈ 𝓜) ∧
    ∀ 𝓜 : Set (OpenPartialHomeomorph (N × 𝔼 m) (𝕄 (k + m))), IsMaximalAEAtlas (𝐈 (k + m)) 𝓜 →
      (∀ φ ∈ aeAtlas (𝐈 k) (𝕄 k) N, (Frame.std k m).model.chart φ ∈ 𝓜) →
      (support 𝓜)ᶜ = Sing (𝐈 k) (𝕄 k) N ×ˢ (univ : Set (𝔼 m)) := by
  have h := (Frame.std k m).model.existsUnique_prod (N := N)
  have he : ∀ 𝓜 : Set (OpenPartialHomeomorph (N × 𝔼 m) (𝕄 (k + m))),
      (∀ φ ∈ aeAtlas (𝐈 k) (𝕄 k) N, (Frame.std k m).model.chart φ ∈ 𝓜) ↔
        (Frame.std k m).model.charts (aeAtlas (𝐈 k) (𝕄 k) N) ⊆ 𝓜 := fun 𝓜 => image_subset_iff.symm
  simp only [he]
  refine ⟨h, fun 𝓜 h1 h2 => ?_⟩
  rw [h.unique ⟨h1, h2⟩ ⟨(flatProd N k m).isMaximalAEAtlas_aeAtlas, (Frame.std k m).model.charts_subset⟩]
  exact (Frame.std k m).model.sing_prod (N := N)

/-! ## 4. The models along a leaf -/

section Cylinder

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z']

/-- Two cylinders, one the product of the other by `E`. `D` develops `ℂ × Z`, `D'` develops `ℂ × Z'`, and `Θ` is a
continuous map over a homeomorphism `Ψ` of `(ℂ × Z) × E` onto `ℂ × Z'` which reads `D'` as `σ ∘ (D × id)`. Then `Ψ` is an
isomorphism from the product of the structure of `D` by `E` onto the structure of `D'`. -/
theorem ProdModel.isAEMorphismOf_cylinder (D₀ : ProdModel G X E G' X') [ContinuousConstSMul G X]
    [ContinuousConstSMul G' X'] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]
    [LocallyConnectedSpace E] [IsRigidAction G' X'] [LocallyConnectedSpace X'] [T2Space X']
    [LocallyConnectedSpace Z] [LocallyConnectedSpace Z']
    [SingularGXStructure G X (ℂ × Z)] {D : Ioi (0 : ℝ) × ℝ × Z → X} (hD : IsLocalHomeomorph D)
    (hS : cylCharts D ⊆ aeAtlas G X (ℂ × Z))
    {𝓜' : Set (OpenPartialHomeomorph (ℂ × Z') X')} (h𝓜' : IsMaximalAEAtlas G' 𝓜')
    {D' : Ioi (0 : ℝ) × ℝ × Z' → X'} (hD' : IsLocalHomeomorph D') (hS' : cylCharts D' ⊆ 𝓜')
    (Ψ : ((ℂ × Z) × E) ≃ₜ ℂ × Z') {Θ : (Ioi (0 : ℝ) × ℝ × Z) × E → Ioi (0 : ℝ) × ℝ × Z'}
    (hΘ : Continuous Θ) (h1 : ∀ y w, cylProj Z' (Θ (y, w)) = Ψ (cylProj Z y, w))
    (h2 : ∀ y w, D' (Θ (y, w)) = D₀.σ (D y, w)) :
    IsAEMorphismOf G' (D₀.prodStructure (N := ℂ × Z)).aeAtlas 𝓜' Ψ := by
  have hA := (D₀.prodStructure (N := ℂ × Z)).isMaximalAEAtlas_aeAtlas.1
  have hP : IsPortly ({x : ℂ × Z | x.1 = 0}ᶜ ×ˢ (univ : Set E)) :=
    IsPortly.prod_univ (isSkeletal_axis (Z := Z))
  have key : ∀ x ∈ {x : ℂ × Z | x.1 = 0}ᶜ ×ˢ (univ : Set E),
      ∃ e ∈ (D₀.prodStructure (N := ℂ × Z)).aeAtlas, ∃ e' ∈ 𝓜', x ∈ e.source ∧ Ψ x ∈ e'.source ∧
        ∃ g : G', ∀ᶠ z in 𝓝 x, e' (Ψ z) = g • e z := by
    rintro ⟨x, w⟩ ⟨hx, -⟩
    obtain ⟨y, rfl⟩ := exists_cylProj_eq hx
    obtain ⟨c, hc, hyc, hcev⟩ := exists_mem_cylCharts_eventually hD y
    obtain ⟨c', hc', hyc', hcev'⟩ := exists_mem_cylCharts_eventually hD' (Θ (y, w))
    refine ⟨_, D₀.charts_subset ⟨c, hS hc, rfl⟩, c', hS' hc', D₀.mem_chart_source.2 hyc, h1 y w ▸ hyc', 1, ?_⟩
    have hn : 𝓝 (cylProj Z y, w) = map (Prod.map (cylProj Z) (id : E → E)) (𝓝 (y, w)) := by
      rw [nhds_prod_eq (x := cylProj Z y), nhds_prod_eq (x := y), ← Filter.prod_map_map_eq',
        isLocalHomeomorph_cylProj.map_nhds_eq, map_id]
    rw [hn, eventually_map]
    filter_upwards [hΘ.continuousAt.eventually hcev', continuous_fst.continuousAt.eventually hcev] with
      ⟨v, w'⟩ h3 h4
    show c' (Ψ (cylProj Z v, w')) = (1 : G') • D₀.σ (c (cylProj Z v), w')
    rw [one_smul, ← h1, h3, h4, h2]
  refine (isAEMorphismOf_iff h𝓜'.1).2 ⟨Ψ.continuous, _, hP, IsRegularOn.of_exists hA.1 h𝓜'.1.1 hP.isOpen
    (fun x hx => ?_) (fun x hx => ?_) Ψ.continuous.continuousOn key⟩
  · obtain ⟨e, he, -, -, hxe, -⟩ := key x hx
    exact mem_support.2 ⟨e, he, hxe⟩
  · obtain ⟨-, -, e', he', -, hxe, -⟩ := key x hx
    exact mem_support.2 ⟨e', he', hxe⟩

/-- If `f × id` is a local homeomorphism, so is `f`; and conversely. -/
theorem isLocalHomeomorph_prodMap_id_iff {A B E : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace E] [Nonempty E] {f : A → B} :
    IsLocalHomeomorph (Prod.map f (id : E → E)) ↔ IsLocalHomeomorph f := by
  constructor
  · intro h
    obtain ⟨w⟩ := ‹Nonempty E›
    have hc : Continuous f := continuous_fst.comp (h.continuous.comp (Continuous.prodMk_left w))
    have ho : IsOpenMap f := fun O hO => by
      have h1 := isOpenMap_fst _ (h.isOpenMap _ (hO.prod (isOpen_univ (X := E))))
      convert h1 using 1
      ext b
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ⟨(a, w), ⟨ha, trivial⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨a, v⟩, ⟨ha, -⟩, rfl⟩, rfl⟩
        exact ⟨a, ha, rfl⟩
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
    obtain ⟨e, hea, he⟩ := h (a, w)
    have hO : IsOpen {a' | (a', w) ∈ e.source} := e.open_source.preimage (Continuous.prodMk_left w)
    refine ⟨_, hO.mem_nhds hea, .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) ?_
      (ho.comp hO.isOpenMap_subtype_val)⟩
    rintro ⟨a₁, h₁⟩ ⟨a₂, h₂⟩ h12
    have h12 : f a₁ = f a₂ := h12
    have : e (a₁, w) = e (a₂, w) := by rw [← he]; exact Prod.ext h12 rfl
    exact Subtype.ext (congrArg Prod.fst (e.injOn h₁ h₂ this))
  · intro h x
    obtain ⟨e, hea, he⟩ := h x.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl E), ⟨hea, trivial⟩, by rw [he]; rfl⟩

/-- The function `r e^{2iπθ} ↦ r w(θ)` of `ℂ`, `w` of period `1`. -/
def twist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : ℝ → V) (z : ℂ) : V :=
  ‖z‖ • w (Complex.arg z / (2 * Real.pi))

section Twist

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : ℝ → V}

theorem twist_zero : twist w 0 = 0 := by simp [twist]

omit [TopologicalSpace Z] in
theorem twist_cylProj (hp : Function.Periodic w 1) (y : Ioi (0 : ℝ) × ℝ × Z) :
    twist w (cylProj Z y).1 = (y.1 : ℝ) • w y.2.1 := by
  have h0 := cylProj_fst_ne_zero y
  let y' : Ioi (0 : ℝ) × ℝ × Z :=
    (⟨‖(cylProj Z y).1‖, norm_pos_iff.2 h0⟩, Complex.arg (cylProj Z y).1 / (2 * Real.pi), y.2.2)
  have h1 : cylProj Z y = cylProj Z y' := by
    refine Prod.ext ?_ rfl
    show (cylProj Z y).1 = ((‖(cylProj Z y).1‖ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * (Complex.arg (cylProj Z y).1 / (2 * Real.pi)) : ℝ) * Complex.I)
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨n, hn⟩ := cylProj_eq_iff.1 h1
  have h2 : Complex.arg (cylProj Z y).1 / (2 * Real.pi) = y.2.1 + n := congrArg (fun v => v.2.1) hn
  rw [twist, norm_cylProj_fst, h2]
  congr 1
  simpa using hp.int_mul n y.2.1

/-- The function `r e^{2iπθ} ↦ r w(θ)` is continuous, at `0` too. -/
theorem continuous_twist (hc : Continuous w) (hp : Function.Periodic w 1) : Continuous (twist w) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z = 0
  · subst hz
    obtain ⟨K, hK⟩ := (hp.isBounded_of_continuous one_ne_zero hc).exists_norm_le
    have h1 : Tendsto (fun z : ℂ => ‖z‖ * K) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖z‖ * K := by fun_prop
      simpa using this.tendsto 0
    show Tendsto (twist w) (𝓝 0) (𝓝 (twist w 0))
    rw [twist_zero]
    refine squeeze_zero_norm (fun z => ?_) h1
    rw [twist, norm_smul, norm_norm]
    exact mul_le_mul_of_nonneg_left (hK _ (mem_range_self _)) (norm_nonneg z)
  · obtain ⟨y, hy⟩ := exists_cylProj_eq (x := (z, ())) hz
    have h1 : Tendsto (fun x : ℂ × Unit => twist w x.1) (𝓝 (z, ())) (𝓝 (twist w z)) := by
      rw [← hy, ← isLocalHomeomorph_cylProj.map_nhds_eq, tendsto_map'_iff]
      have h2 : (fun x : ℂ × Unit => twist w x.1) ∘ cylProj Unit = fun y => (y.1 : ℝ) • w y.2.1 :=
        funext fun v => twist_cylProj hp v
      have h3 : twist w z = (y.1 : ℝ) • w y.2.1 := by rw [← twist_cylProj hp y, hy]
      rw [h2, h3]
      exact Continuous.tendsto (by fun_prop) y
    exact h1.comp (Continuous.prodMk_left ()).continuousAt

end Twist

end Cylinder

section Leaf

variable {d : ℕ}

open Causal.Flat (minkOrth lorentz)

/-- **The developing map along a subspace `P`**, `(r, θ, v) ↦ v + r u(θ)`, `v ∈ P`: the half-plane, or half-space, of
angle `θ` is developed on `P + ℝ₊ u(θ)`. The link is the curve of the directions `[u(θ)]` of `S(V/P)`. -/
def leafDev (P : Submodule ℝ (𝕄 d)) (u : ℝ → 𝕄 d) (y : Ioi (0 : ℝ) × ℝ × P) : 𝕄 d :=
  (y.2.2 : 𝕄 d) + (y.1 : ℝ) • u y.2.1

/-- A linear isometry, as an affine one. -/
def toIsom (A : lorentz d) : 𝐈 d := ⟨A.1.toAffineEquiv, Causal.Flat.mem_isom_iff.2 A.2⟩

theorem toIsom_smul (A : lorentz d) (v : 𝕄 d) : toIsom A • v = A.1 v := rfl

/-- The holonomy of the developing map: if `u(θ + 1) = A u(θ)` with `A ∈ Γ_P`, one turn is `A`. -/
theorem leafDev_add_one {P : Submodule ℝ (𝕄 d)} {u : ℝ → 𝕄 d} (A : fixer P)
    (hu : ∀ θ, u (θ + 1) = A.1.1 (u θ)) (r : Ioi (0 : ℝ)) (θ : ℝ) (v : P) :
    leafDev P u (r, θ + 1, v) = toIsom A.1 • leafDev P u (r, θ, v) := by
  rw [toIsom_smul]
  simp only [leafDev]
  rw [hu, map_add, map_smul, A.2 v v.2]

/-- **The structure along `P`**: one and only one structure of singular flat manifold on `ℂ × P` is developed by
`leafDev P u`, and it is regular out of `{0} × P`. -/
theorem existsUnique_leaf {P : Submodule ℝ (𝕄 d)} {u : ℝ → 𝕄 d} (A : fixer P)
    (hu : ∀ θ, u (θ + 1) = A.1.1 (u θ)) (hD : IsLocalHomeomorph (leafDev P u)) :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (ℂ × P) (𝕄 d)), IsMaximalAEAtlas (𝐈 d) 𝓜 ∧
      cylCharts (leafDev P u) ⊆ 𝓜) ∧
    ∀ 𝓜 : Set (OpenPartialHomeomorph (ℂ × P) (𝕄 d)), IsMaximalAEAtlas (𝐈 d) 𝓜 →
      cylCharts (leafDev P u) ⊆ 𝓜 → (support 𝓜)ᶜ ⊆ ({0} : Set ℂ) ×ˢ (univ : Set P) :=
  cylinder_existsUnique hD (leafDev_add_one A hu)

variable (F : Frame k m) (L : Submodule ℝ (𝕄 k))

/-- `L × ℝᵐ` is homeomorphic to the leaf `F(L × ℝᵐ)`. -/
def Frame.leafHomeo : (L × 𝔼 m) ≃ₜ F.leaf L where
  toFun x := ⟨F (x.1, x.2), F.apply_mem_leaf.2 x.1.2⟩
  invFun v := (⟨(F.homeo.symm v).1, F.apply_mem_leaf.1 (by
    have := F.homeo.apply_symm_apply (v : 𝕄 (k + m))
    rw [F.homeo_apply] at this; rw [this]; exact v.2)⟩, (F.homeo.symm v).2)
  left_inv x := by
    have h : F.homeo.symm (F ((x.1 : 𝕄 k), x.2)) = ((x.1 : 𝕄 k), x.2) := F.homeo.symm_apply_apply _
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (F.homeo.symm (F ((x.1 : 𝕄 k), x.2))).1 = _
      rw [h]
    · show (F.homeo.symm (F ((x.1 : 𝕄 k), x.2))).2 = _
      rw [h]
  right_inv v := Subtype.ext (F.homeo.apply_symm_apply (v : 𝕄 (k + m)))
  continuous_toFun := (F.homeo.continuous.comp (by fun_prop : Continuous fun x : L × 𝔼 m =>
    ((x.1 : 𝕄 k), x.2))).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun v : F.leaf L => F.homeo.symm (v : 𝕄 (k + m)) :=
      F.homeo.symm.continuous.comp continuous_subtype_val
    exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)

theorem Frame.coe_leafHomeo (x : L × 𝔼 m) : (F.leafHomeo L x : 𝕄 (k + m)) = F (x.1, x.2) := rfl

/-- The part of `u` in the Lorentzian factor of the frame. -/
def Frame.fstPart (u : ℝ → 𝕄 (k + m)) (θ : ℝ) : 𝕄 k := (F.homeo.symm (u θ)).1

/-- The part of `u` in the Euclidean factor of the frame. -/
def Frame.sndPart (u : ℝ → 𝕄 (k + m)) (θ : ℝ) : 𝔼 m := (F.homeo.symm (u θ)).2

/-- `u(θ)` is the image of its two parts. -/
theorem Frame.parts (u : ℝ → 𝕄 (k + m)) (θ : ℝ) : F (F.fstPart u θ, F.sndPart u θ) = u θ :=
  F.homeo.apply_symm_apply (u θ)

/-- After one turn the part in the Lorentzian factor is followed by the restriction of `A`, and the other is unchanged. -/
theorem Frame.parts_add_one {u : ℝ → 𝕄 (k + m)} {A : fixer (F.leaf L)} (hu : ∀ θ, u (θ + 1) = A.1.1 (u θ))
    (θ : ℝ) : F.fstPart u (θ + 1) = ((F.fixerEquiv L).symm A).1.1 (F.fstPart u θ) ∧
      F.sndPart u (θ + 1) = F.sndPart u θ := by
  have h := F.fixerEquiv_apply L ((F.fixerEquiv L).symm A) (F.fstPart u θ) (F.sndPart u θ)
  rw [MulEquiv.apply_symm_apply, F.parts, ← hu, ← F.parts u (θ + 1)] at h
  have h1 := F.toEquiv.injective h
  exact ⟨(Prod.ext_iff.1 h1).1, (Prod.ext_iff.1 h1).2⟩

variable {F L} in
/-- The cylinder of `P = F(L × ℝᵐ)`, read on the product of the cylinder of `L` by `ℝᵐ`. -/
theorem Frame.leafDev_shear {u : ℝ → 𝕄 (k + m)} (y : Ioi (0 : ℝ) × ℝ × L) (w : 𝔼 m) :
    leafDev (F.leaf L) u (y.1, y.2.1, F.leafHomeo L (y.2.2, w - (y.1 : ℝ) • F.sndPart u y.2.1)) =
      F (leafDev L (F.fstPart u) y, w) := by
  have h1 : (y.1 : ℝ) • u y.2.1 = F ((y.1 : ℝ) • F.fstPart u y.2.1, (y.1 : ℝ) • F.sndPart u y.2.1) := by
    conv_lhs => rw [← F.parts u]
    exact (map_smul F.toEquiv (y.1 : ℝ) (F.fstPart u y.2.1, F.sndPart u y.2.1)).symm
  show F ((y.2.2 : 𝕄 k), w - (y.1 : ℝ) • F.sndPart u y.2.1) + (y.1 : ℝ) • u y.2.1 = _
  rw [h1, ← F.add_apply]
  congr 1
  exact Prod.ext rfl (sub_add_cancel _ _)

/-- **(4'), the flat models along a leaf are the models of the Lorentzian factor times the Euclidean one.** Let
`P = F(L × ℝᵐ)` (for `L = ℝ p`, `k = 2`, every subspace of codimension `2` is of this form, `exists_frame_of_codim_two`).
Let `u : ℝ → ℝ^{1,k+m}` be continuous and `A ∈ Γ_P` with `u(θ + 1) = A u(θ)`, and give `ℂ × P` the structure developed by
`(r, θ, v) ↦ v + r u(θ)`. Let `u₀` be the part of `u` in `ℝ^{1,k}` and `A₀ ∈ Γ_L` the restriction of `A`. Then `u₀` and `u`
have the same directions modulo `P`, `u₀(θ + 1) = A₀ u₀(θ)`, and there is an isomorphism `Ψ` of singular flat manifolds
from `(ℂ × L) × ℝᵐ`, `ℂ × L` with the structure developed by `(r, θ, l) ↦ l + r u₀(θ)`, onto `ℂ × P`. It is over the
identity of `ℂ`, and it is `(l, w) ↦ F(l, w)` on the leaf. The singular set of `ℂ × P` is the image of `Sing(ℂ × L) × ℝᵐ`.
The product is read in the frame `F` (`F.model.prodStructure`); it is `flatProd` for the frames of `exists_frame_of_codim_two`
(`flatProd_eq_comp`). The statement gives that `Ψ` is a morphism; its inverse is one too, `GX.IsAEMorphismOf.symm_of_homeomorph`. -/
theorem leaf_model {u : ℝ → 𝕄 (k + m)} (huc : Continuous u) (A : fixer (F.leaf L))
    (hu : ∀ θ, u (θ + 1) = A.1.1 (u θ)) :
    (∀ θ, F.fstPart u (θ + 1) = ((F.fixerEquiv L).symm A).1.1 (F.fstPart u θ)) ∧
    (∀ θ, (Submodule.Quotient.mk (u θ) : 𝕄 (k + m) ⧸ F.leaf L) =
      F.quotEquiv L (Submodule.Quotient.mk (F.fstPart u θ))) ∧
    (IsLocalHomeomorph (leafDev (F.leaf L) u) ↔ IsLocalHomeomorph (leafDev L (F.fstPart u))) ∧
    ∀ [SingularGXStructure (𝐈 k) (𝕄 k) (ℂ × L)] {𝓜 : Set (OpenPartialHomeomorph (ℂ × F.leaf L) (𝕄 (k + m)))},
      IsLocalHomeomorph (leafDev (F.leaf L) u) → IsMaximalAEAtlas (𝐈 (k + m)) 𝓜 →
      cylCharts (leafDev L (F.fstPart u)) ⊆ aeAtlas (𝐈 k) (𝕄 k) (ℂ × L) →
      cylCharts (leafDev (F.leaf L) u) ⊆ 𝓜 →
      ∃ Ψ : ((ℂ × L) × 𝔼 m) ≃ₜ ℂ × F.leaf L, (∀ x, (Ψ x).1 = x.1.1) ∧
        (∀ l w, Ψ ((0, l), w) = (0, F.leafHomeo L (l, w))) ∧
        IsAEMorphismOf (𝐈 (k + m)) (F.model.prodStructure (N := ℂ × L)).aeAtlas 𝓜 Ψ ∧
        (support 𝓜)ᶜ = Ψ '' (Sing (𝐈 k) (𝕄 k) (ℂ × L) ×ˢ (univ : Set (𝔼 m))) := by
  have hc0 : Continuous (F.fstPart u) := continuous_fst.comp (F.homeo.symm.continuous.comp huc)
  have hc1 : Continuous (F.sndPart u) := continuous_snd.comp (F.homeo.symm.continuous.comp huc)
  have hp : Function.Periodic (F.sndPart u) 1 := fun θ => (F.parts_add_one L hu θ).2
  -- the change of variables on the cylinders
  let Θ : ((Ioi (0 : ℝ) × ℝ × L) × 𝔼 m) ≃ₜ Ioi (0 : ℝ) × ℝ × F.leaf L :=
    { toFun := fun x => (x.1.1, x.1.2.1, F.leafHomeo L (x.1.2.2, x.2 - (x.1.1 : ℝ) • F.sndPart u x.1.2.1))
      invFun := fun y => ((y.1, y.2.1, ((F.leafHomeo L).symm y.2.2).1),
        ((F.leafHomeo L).symm y.2.2).2 + (y.1 : ℝ) • F.sndPart u y.2.1)
      left_inv := fun x => by
        simp only [Homeomorph.symm_apply_apply, sub_add_cancel]
      right_inv := fun y => by
        simp only [add_sub_cancel_right, Prod.mk.eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        have h := (F.leafHomeo L).continuous
        fun_prop
      continuous_invFun := by
        have h := (F.leafHomeo L).symm.continuous
        fun_prop }
  have hΘ : ∀ y w, leafDev (F.leaf L) u (Θ (y, w)) = F.homeo (leafDev L (F.fstPart u) y, w) :=
    fun y w => F.leafDev_shear y w
  have hloc : IsLocalHomeomorph (leafDev (F.leaf L) u) ↔ IsLocalHomeomorph (leafDev L (F.fstPart u)) := by
    rw [← isLocalHomeomorph_prodMap_id_iff (E := 𝔼 m) (f := leafDev L (F.fstPart u))]
    constructor
    · intro h
      have h1 : Prod.map (leafDev L (F.fstPart u)) (id : (𝔼 m) → 𝔼 m) =
          F.homeo.symm ∘ leafDev (F.leaf L) u ∘ Θ := funext fun x => by
        show _ = F.homeo.symm (leafDev (F.leaf L) u (Θ (x.1, x.2)))
        rw [hΘ, Homeomorph.symm_apply_apply]; rfl
      rw [h1]
      exact F.homeo.symm.isLocalHomeomorph.comp (h.comp Θ.isLocalHomeomorph)
    · intro h
      have h1 : leafDev (F.leaf L) u =
          F.homeo ∘ Prod.map (leafDev L (F.fstPart u)) (id : (𝔼 m) → 𝔼 m) ∘ Θ.symm := funext fun y => by
        obtain ⟨x, rfl⟩ := Θ.surjective y
        show leafDev (F.leaf L) u (Θ (x.1, x.2)) =
          F.homeo (Prod.map (leafDev L (F.fstPart u)) id (Θ.symm (Θ x)))
        rw [hΘ, Homeomorph.symm_apply_apply]; rfl
      rw [h1]
      exact F.homeo.isLocalHomeomorph.comp (h.comp Θ.symm.isLocalHomeomorph)
  refine ⟨fun θ => (F.parts_add_one L hu θ).1, fun θ => ?_, hloc, ?_⟩
  · rw [F.quotEquiv_mk]
    refine (Submodule.Quotient.eq _).2 ?_
    have h1 := F.parts u θ
    rw [F.apply_eq] at h1
    rw [← h1, add_sub_cancel_left]
    exact F.apply_mem_leaf.2 L.zero_mem
  intro _ 𝓜 hD h𝓜 hS hS'
  have hW := continuous_twist hc1 hp
  let Ψ : ((ℂ × L) × 𝔼 m) ≃ₜ ℂ × F.leaf L :=
    { toFun := fun x => (x.1.1, F.leafHomeo L (x.1.2, x.2 - twist (F.sndPart u) x.1.1))
      invFun := fun y => ((y.1, ((F.leafHomeo L).symm y.2).1),
        ((F.leafHomeo L).symm y.2).2 + twist (F.sndPart u) y.1)
      left_inv := fun x => by
        simp only [Homeomorph.symm_apply_apply, sub_add_cancel]
      right_inv := fun y => by
        simp only [add_sub_cancel_right, Prod.mk.eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        have h := (F.leafHomeo L).continuous
        fun_prop
      continuous_invFun := by
        have h := (F.leafHomeo L).symm.continuous
        fun_prop }
  have hiso : IsAEMorphismOf (𝐈 (k + m)) (F.model.prodStructure (N := ℂ × L)).aeAtlas 𝓜 Ψ := by
    refine F.model.isAEMorphismOf_cylinder (hloc.1 hD) hS h𝓜 hD hS' Ψ Θ.continuous (fun y w => ?_) hΘ
    show cylProj (F.leaf L) (Θ (y, w)) = ((cylProj L y).1, F.leafHomeo L ((cylProj L y).2,
      w - twist (F.sndPart u) (cylProj L y).1))
    rw [twist_cylProj hp]; rfl
  refine ⟨Ψ, fun _ => rfl, fun l w => ?_, hiso, ?_⟩
  · show (((0 : ℂ), F.leafHomeo L (l, w - twist (F.sndPart u) 0)) : ℂ × F.leaf L) = _
    rw [twist_zero, sub_zero]
  · have h1 := (hiso.preimage_support_eq (F.model.prodStructure (N := ℂ × L)).isMaximalAEAtlas_aeAtlas h𝓜
      Ψ.isLocalHomeomorph).1
    have h2 := F.model.sing_prod (N := ℂ × L)
    rw [← h2]
    show (support 𝓜)ᶜ = Ψ '' (support (F.model.prodStructure (N := ℂ × L)).aeAtlas)ᶜ
    rw [← h1, ← preimage_compl, Ψ.image_preimage]

end Leaf

/-! ## 5. Strings, and the product of `𝔼₀` by a Euclidean space -/

section Instances

open scoped Real

attribute [local instance] btzE0Structure

theorem locallyConnectedSpace_massModel {α : ℝ} (h : 0 < α) : LocallyConnectedSpace (MassModel α) := by
  haveI := (mass_instances h.ne').2.1
  infer_instance

/-- **The string of angle `α`** in `ℝ^{1,2+m}`: `𝔼_α × ℝᵐ`, `𝔼_α` the massive particle of angle `α`. For `m = 1`, the cosmic
string of `ℝ^{1,3}`. -/
@[reducible] def stringStructure {α : ℝ} (h : 0 < α) (m : ℕ) :
    SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) :=
  letI := BTZType.coneStructure h
  haveI := locallyConnectedSpace_massModel h
  flatProd (MassModel α) 2 m

/-- The coordinates `ℂ × (ℝ × ℝᵐ)` of `𝔼_α × ℝᵐ`. -/
def stringHomeo {α : ℝ} (h : 0 < α) (m : ℕ) : (MassModel α × 𝔼 m) ≃ₜ ℂ × ℝ × 𝔼 m :=
  ((cylHomeomorph h.ne' ℝ).prodCongr (Homeomorph.refl _)).trans (Homeomorph.prodAssoc _ _ _)

/-- **(5) The string of angle `α`.** `𝔼_α × ℝᵐ` is homeomorphic to `ℂ × (ℝ × ℝᵐ)`. Its singular set is the leaf
`{0} × ℝ × ℝᵐ` if `α ≠ 2π`, and is empty if `α = 2π`. -/
theorem sing_string {α : ℝ} (h : 0 < α) (m : ℕ) :
    letI := stringStructure h m
    (α ≠ 2 * π → stringHomeo h m '' Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) =
      ({0} : Set ℂ) ×ˢ (univ : Set (ℝ × 𝔼 m))) ∧
    (α = 2 * π → Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) = ∅) ∧
    ((Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m)).Nonempty ↔ α ≠ 2 * π) := by
  letI := BTZType.coneStructure h
  haveI := locallyConnectedSpace_massModel h
  letI := stringStructure h m
  have hS : Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) =
      Sing (𝐈 2) (𝕄 2) (MassModel α) ×ˢ (univ : Set (𝔼 m)) := (Frame.std 2 m).model.sing_prod
  have h1 : α ≠ 2 * π → stringHomeo h m '' Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) =
      ({0} : Set ℂ) ×ˢ (univ : Set (ℝ × 𝔼 m)) := fun hα => by
    have h2 : Sing (𝐈 2) (𝕄 2) (MassModel α) = massMk α '' {x : DInfty × ℝ | x.1 = DInfty.apex} :=
      mass_sing ⟨α, h, hα⟩
    rw [hS, h2]
    ext ⟨z, t, w⟩
    constructor
    · rintro ⟨⟨_, w'⟩, ⟨⟨⟨p, t'⟩, hp, rfl⟩, -⟩, he⟩
      refine ⟨?_, trivial⟩
      have h3 : DInfty.cplx α p = z := congrArg Prod.fst he
      have hp : p = DInfty.apex := hp
      rw [mem_singleton_iff, ← h3, hp, ← norm_eq_zero, DInfty.norm_cplx]; rfl
    · rintro ⟨hz, -⟩
      have hz : z = 0 := hz
      refine ⟨(massMk α (DInfty.apex, t), w), ⟨⟨_, rfl, rfl⟩, trivial⟩, ?_⟩
      have h3 : DInfty.cplx α DInfty.apex = 0 := by rw [← norm_eq_zero, DInfty.norm_cplx]; rfl
      show ((DInfty.cplx α DInfty.apex, t, w) : ℂ × ℝ × 𝔼 m) = _
      rw [h3, hz]
  have h2 : α = 2 * π → Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) = ∅ := fun hα => by
    subst hα
    rw [hS, mass_two_pi_sing_eq_empty (BTZType.isMassStructure_coneStructure h), empty_prod]
  refine ⟨h1, h2, fun hn hα => ?_, fun hα => ?_⟩
  · rw [h2 hα] at hn; exact not_nonempty_empty hn
  · rw [← image_nonempty (f := stringHomeo h m), h1 hα]
    exact ⟨(0, 0, 0), rfl, trivial⟩

/-- **`𝔼₀ × ℝᵐ`**, `𝔼₀` the extreme BTZ white hole of btz. -/
@[reducible] def btzLeafStructure (m : ℕ) : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (BTZE0 × 𝔼 m) :=
  flatProd BTZE0 2 m

/-- **(5) The product of `𝔼₀` by `ℝᵐ`**: homeomorphic to `ℂ × (ℝ × ℝᵐ)`, singular exactly along `{0} × ℝ × ℝᵐ`. -/
theorem sing_btzLeaf (m : ℕ) :
    letI := btzLeafStructure m
    ((cylHomeomorph btz_two_pi_ne_zero ℝ).prodCongr (Homeomorph.refl (𝔼 m))).trans
        (Homeomorph.prodAssoc _ _ _) '' Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (BTZE0 × 𝔼 m) =
      ({0} : Set ℂ) ×ˢ (univ : Set (ℝ × 𝔼 m)) := by
  letI := btzLeafStructure m
  have hS : Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (BTZE0 × 𝔼 m) =
      Sing (𝐈 2) (𝕄 2) BTZE0 ×ˢ (univ : Set (𝔼 m)) := (Frame.std 2 m).model.sing_prod
  have h1 : ∀ x : BTZE0, x ∈ Sing (𝐈 2) (𝕄 2) BTZE0 ↔ (cylHomeomorph btz_two_pi_ne_zero ℝ x).1 = 0 :=
    fun x => by rw [Sing, mem_compl_iff, btzE0_mem_reg_iff, not_not]
  rw [hS]
  ext ⟨z, t, w⟩
  constructor
  · rintro ⟨⟨x, w'⟩, ⟨hx, -⟩, he⟩
    exact ⟨(congrArg Prod.fst he).symm.trans ((h1 x).1 hx), trivial⟩
  · rintro ⟨hz, -⟩
    have hz : z = 0 := hz
    set H := cylHomeomorph btz_two_pi_ne_zero ℝ
    refine ⟨(H.symm (z, t), w), ⟨(h1 _).2 (by rw [Homeomorph.apply_symm_apply]; exact hz), trivial⟩, ?_⟩
    show (((H (H.symm (z, t))).1, (H (H.symm (z, t))).2, w) : ℂ × ℝ × 𝔼 m) = _
    rw [Homeomorph.apply_symm_apply]

/-- **An instance of all the hypotheses of `leaf_model`**: the time-like leaf `P = F(ℝ (1, 0) × ℝᵐ)`, `A` the rotation of
angle `α > 0` and `u(θ) = F((0, e^{iαθ}), cos(2πθ) v₀)`, for any `v₀ ∈ ℝᵐ`: a string of angle `α` whose sections are not
orthogonal to the leaf when `v₀ ≠ 0`. -/
theorem exists_instance_leaf_model (F : Frame 2 m) {α : ℝ} (hα : 0 < α) (v₀ : 𝔼 m) :
    ∃ (A : fixer (F.leaf (ℝ ∙ Causal.Flat.timeUnit 2))) (u : ℝ → 𝕄 (2 + m)), Continuous u ∧
      (∀ θ, u (θ + 1) = A.1.1 (u θ)) ∧ IsLocalHomeomorph (leafDev (F.leaf (ℝ ∙ Causal.Flat.timeUnit 2)) u) ∧
      (∀ θ, u θ = F ((0, massRepr (Complex.exp ((α * θ : ℝ) * Complex.I))), Real.cos (2 * π * θ) • v₀)) ∧
      ∀ v w, A.1.1 (F (v, w)) = F (massRotLin α v, w) := by
  set L : Submodule ℝ (𝕄 2) := ℝ ∙ Causal.Flat.timeUnit 2 with hL
  let R : Causal.Flat.lorentz 2 := ⟨massRotLin α, massRotLin_mem α⟩
  have hR : R ∈ fixer L := fun v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    show massRotLin α (c • Causal.Flat.timeUnit 2) = _
    rw [map_smul, massRotLin_apply]
    simp [Causal.Flat.timeUnit]
  let u₀ : ℝ → 𝕄 2 := fun θ => (0, massRepr (Complex.exp ((α * θ : ℝ) * Complex.I)))
  let u : ℝ → 𝕄 (2 + m) := fun θ => F (u₀ θ, Real.cos (2 * π * θ) • v₀)
  have hu₀ : ∀ θ, u₀ (θ + 1) = massRotLin α (u₀ θ) := fun θ => by
    rw [massRotLin_apply]
    refine Prod.ext rfl ?_
    simp only [u₀, LinearIsometryEquiv.symm_apply_apply]
    congr 1
    rw [show ((Circle.exp α : Circle) : ℂ) = Complex.exp (α * Complex.I) from Circle.coe_exp α,
      ← Complex.exp_add]
    congr 1
    push_cast; ring
  have huc : Continuous u := by
    have h1 : Continuous u₀ := continuous_const.prodMk (massRepr.continuous.comp (by fun_prop))
    exact F.homeo.continuous.comp (h1.prodMk (by fun_prop))
  have hu : ∀ θ, u (θ + 1) = (F.fixerEquiv L ⟨R, hR⟩).1.1 (u θ) := fun θ => by
    refine Eq.trans ?_ (F.fixerEquiv_apply L ⟨R, hR⟩ (u₀ θ) (Real.cos (2 * π * θ) • v₀)).symm
    show F (u₀ (θ + 1), _) = F (massRotLin α (u₀ θ), _)
    rw [hu₀, mul_add, mul_one, Real.cos_add_two_pi]
  refine ⟨F.fixerEquiv L ⟨R, hR⟩, u, huc, hu, (leaf_model F L huc _ hu).2.2.1.2 ?_, fun _ => rfl,
    fun v w => F.fixerEquiv_apply L ⟨R, hR⟩ v w⟩
  have h0 : F.fstPart u = u₀ := funext fun θ => by
    have h := F.homeo.symm_apply_apply (u₀ θ, Real.cos (2 * π * θ) • v₀)
    exact congrArg Prod.fst h
  rw [h0]
  let j : L ≃ₜ ℝ :=
    { toFun := fun l => (l : 𝕄 2).1
      invFun := fun t => ⟨t • Causal.Flat.timeUnit 2, Submodule.mem_span_singleton.2 ⟨t, rfl⟩⟩
      left_inv := fun ⟨l, hl⟩ => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hl
        simp [Causal.Flat.timeUnit]
      right_inv := fun t => by simp [Causal.Flat.timeUnit]
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (by fun_prop : Continuous fun t : ℝ => t • Causal.Flat.timeUnit 2).subtype_mk _ }
  have h1 : leafDev L u₀ = massSwapHomeo ∘ coneFormula ℝ α ∘
      ((Homeomorph.refl (Ioi (0 : ℝ))).prodCongr ((Homeomorph.refl ℝ).prodCongr j)) := funext fun y => by
    obtain ⟨r, θ, l⟩ := y
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 l.2
    show (l : 𝕄 2) + (r : ℝ) • u₀ θ = ((l : 𝕄 2).1, massRepr (coneFormula ℝ α (r, θ, (l : 𝕄 2).1)).1)
    rw [← hc]
    refine Prod.ext (by simp [u₀, Causal.Flat.timeUnit]) ?_
    show c • (0 : EuclideanSpace ℝ (Fin 2)) + (r : ℝ) • massRepr _ = massRepr _
    rw [smul_zero, zero_add, ← map_smul]
    congr 1
  rw [h1]
  exact massSwapHomeo.isLocalHomeomorph.comp ((isLocalHomeomorph_coneFormula hα).comp
    (Homeomorph.isLocalHomeomorph _))

end Instances

end GX.Leaf
