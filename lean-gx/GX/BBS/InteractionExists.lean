import GX.BBS.InteractionMaximalInstance
import GX.BBS.ExtensionChain
import GX.BBS.SurgerySlab

/-!
# BBS § 6.5: a spacetime with a Cauchy surface has a maximal globally hyperbolic extension when new interactions are allowed; it is not unique

Target `T-bbs-s6-max-exists` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; OQ-214, N73 § 3 and N75 § 2 of `papers/bbs/NOTES-3+1.md`), towards the first paragraph of `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2766–2771). `l.` is a line of that file. 0 `sorry`, standard axioms only.

* **`bbsrem:uniqueness_maximal_globally_hyperbolic`** — `colI_v1.tex:2766` — `exists_two_maximal_extensions`, for the first paragraph, l.2767–2771; the second is `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`; marked under DEC-352. Not certified: SCOPE (a), (b), (c).

> $(M, S)$ is maximal if every Cauchy embedding $i: M \to M'$ into a singular AdS spacetime is onto, i.e. an isometric homeomorphism. (l.2650–2652)

> The uniqueness of the maximal globally hyperbolic AdS extension is no longer true if we allow interactions. (l.2767–2768)

## Main declarations

* **The class** `IsCauchyExtension A S 𝒴 g`: a Cauchy embedding `g` of `(M, S)` in a singular AdS spacetime `Y`, second countable, whose lines are particles; nothing is asked of its interactions. `IsMaximalAll 𝒳 T`: every such extension of `(X, T)` is onto; then it is an isometric homeomorphism, `IsMaximalAll.exists_homeomorph`.
* **Existence** `exists_maximal_extension`: every `(M, S)`, with any interactions, finitely many or not, `S` compact or not, has an extension that is maximal.
* **Not unique** `exists_two_maximal_extensions`: `M₁` is any globally hyperbolic spacetime with particles only, `p` any point of a particle of angle `< 2π`. `N₀ = M₁ ∖ J⁻(p)` has a Cauchy surface `S` and two maximal extensions, `N ⊇ M₁` and `X`, which has an interaction, not isometric over `N₀` (`AreTwoMaximalAll`); no Hausdorff singular spacetime contains both over `N₀`. `instance_two_maximal_extensions`: `M₁ = ℝ × Q`, `Q` a hyperbolic sphere with three cone points, `S` compact, every point `p` of the particles.
* **The coincide lemma** `IsCauchyExtension.embedding_unique` (`bbslem:coincide`): two isometric embeddings of an extension that agree on `M` are equal, whatever its interactions. `exists_connected_reg`: near every point, an interaction included, the regular part is connected.
* **The union of a chain** `IsSystem.isCauchyExtension`: the union of a directed family of extensions is a Hausdorff singular AdS spacetime, causal, and `S` is a Cauchy surface of it if the family is countable. `IsSystem.exists_countable`: countably many extensions of a chain cover its union, so the union is second countable, whatever the chain. `Ext.bddAbove`, `Ext.exists_isMax`: the bound of a chain, and Zorn.
* **Tools** `isLindelof_reg`: the regular part of a Hausdorff spacetime with interactions is Lindelöf, if a second countable space meets all its components. `countable_isolated`: isolated points added to a second countable 3-manifold are countably many. `isInteraction_of_reg`: an extension with no new regular point has no new point but interactions. `exists_lift_universe`.

## The proof

*Zorn* on the extensions, ordered by « there is an isometric embedding over `M` » (l.2660–2671); it is unique, and an embedding between two extensions each below the other is onto.
*Coincide.* The set where two embeddings agree near the point is open, and closed because the regular part near any point is connected and dense; it contains `M`, and every point of `Y` is joined to `S` by a causal curve.
*Countable families.* A causal curve on a segment is in one member: the relation of the union is the union of the relations. So it is causal, its curves have the clause of record at the interactions, and `S` is a Cauchy surface of it (`causality_isCauchySurfaceOn_sSup_of_directedOn`).
*Uncountable chains.* The regular part of the union is Lindelöf, by the developing map and since `S` meets every component. So countably many members contain all the regular points. If they are not cofinal, one member `Y` contains them all. A new point after `S` with a regular point after it is in `Y`, by causal convexity; so what is not in `Y` is made of interactions, which are isolated. They are countably many: a component of `Y ∖ K`, `K` compact, that tends to one of them stays in a small ball about it. (By hand: such points exist. The vertex of `e(Σ)`, `Σ` a closed hyperbolic surface with cone points, has nothing before it.)
*Two of them.* `M₁` and the `M₂` of `GX.InteractionMaximalInstance.exists_two_extensions_before` have each a maximal extension. A spacetime that contains these two contains `M₁` and `M₂`; there is none.

## Hypothesis checklist

| the text | here |
|---|---|
| `(M, S)` a globally hyperbolic singular AdS spacetime (l.2578, l.2654) | ✓ `IsSingularAdSSpacetime`, `IsCauchySurfaceV A S`; `SecondCountableTopology` (DEC-274 (a)) |
| interactions allowed (l.2768) | ✓ in `M` and in the extensions |
| « only massive particules » (l.2277) | ⚠ `HasParticleLines`, any cone angle in the existence |
| compact Cauchy surfaces (l.2578) | ✓ weakened: not asked; compact in the instance |
| maximal (l.2650–2652) | ✓ `IsMaximalAll`, every Cauchy embedding in the class is onto |
| « given some singular AdS spacetime without interaction », « a point in a singular line », « arbitrary » (l.2769–2771) | ✓ every `M₁`, every `p`; ⚠ cone angle `< 2π` |

## SCOPE (disclosed)

* **(a) The spacetimes `M'` of l.2651** are here second countable, in the universe of `M`, and their singular lines are particles: nothing is said of extensions with a tachyon or a photon. The universe is no restriction, by hand: a second countable manifold has at most the cardinal of `ℝ`, so it has a copy in every universe.
* **(b) « Not isometric »** is over `N₀`, as « unique » is proved in `bbsprop:extension2`. That no other isometry exists between `N` and `X` is not said; by hand there is none in the instance, where every interaction of `N` has nothing before it or nothing after it.
* **(c)** Particles of cone angle `≥ 2π` at `p` are left out, and the interaction is not made by the surgery of l.3053–3059: only the past of `p` is replaced.
* **(d) `N`** is a maximal extension of `M₁` when interactions are allowed; that it has no interaction is not said, and may be false.
* **(e)** The second paragraph, l.2773–2779, is `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `exists_ball` follows the beginning of `GX.InteractionExtension.side_near`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open GX.SingularChartStructure GX.CollisionCauchy GX.InteractionExtension GX.InteractionMaximal GX.InteractionClauseCauchy GX.InteractionMaximalInstance

namespace GX.InteractionExists

/-! ## 1. Near every point the regular part is connected -/

section Local

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- In a 3-manifold a point has small open neighbourhoods that stay connected when it is taken off, and it is a limit of its neighbours. -/
theorem exists_ball (hM : IsTopologicalManifold 3 M) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V \ {x}) ∧ x ∈ closure (V \ {x}) := by
  obtain ⟨e, he⟩ := hM.exists_chart x
  have h2 : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ U :=
    (e.open_target.eventually_mem (e.map_source he)).and ((e.continuousAt_symm (e.map_source he)).eventually (by rw [e.left_inv he]; exact hU))
  obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hV' : e.symm '' Metric.ball (e x) r \ {x} = e.symm '' (Metric.ball (e x) r \ {e x}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, h4⟩
      exact ⟨z, ⟨hz, fun h5 => h4 (by rw [show z = e x from h5]; exact e.left_inv he)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, h4⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, fun h5 => h4 (by rw [← show e.symm z = x from h5, e.right_inv (h3 z hz).1]; rfl)⟩
  have hVo : IsOpen (e.symm '' Metric.ball (e x) r) := e.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun z hz => (h3 z hz).1
  refine ⟨e.symm '' Metric.ball (e x) r, by rintro _ ⟨z, hz, rfl⟩; exact (h3 z hz).2, hVo, ⟨e x, Metric.mem_ball_self hr, e.left_inv he⟩, ?_, ?_⟩
  · rw [hV']
    exact (isPreconnected_punctured _ _).image _ (e.continuousOn_symm.mono fun z hz => (h3 z hz.1).1)
  · have h4 : e x ∈ closure (Metric.ball (e x) r \ {e x}) := by
      exact (dense_compl_singleton (e x)).open_subset_closure_inter (Metric.isOpen_ball (x := e x) (ε := r)) (Metric.mem_ball_self hr)
    have h5 := (e.continuousAt_symm (e.map_source he)).continuousWithinAt.mem_closure_image h4
    rwa [e.left_inv he, ← hV'] at h5

/-- **Every point of a singular AdS spacetime whose lines are particles, an interaction included, has small open neighbourhoods with a connected regular part.** -/
theorem exists_connected_reg (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  haveI := hM.1.t2Space
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ (y ≠ x → ¬ A.IsInteraction y) := by
    refine Filter.Eventually.and hU ?_
    obtain ⟨W, hW, hs⟩ := IsSingularKSpacetime.exists_nhds_subsingleton hM x
    by_cases hx : A.IsInteraction x
    · filter_upwards [hW] with y hy hne hi using hne (hs ⟨hi, hy⟩ ⟨hx, mem_of_mem_nhds hW⟩)
    · filter_upwards [(InteractionMaximal.off A).isOpen.mem_nhds hx] with y hy _ using hy
  obtain ⟨V, hVU, hVo, hxV, hpre, hcl⟩ := exists_ball hM.1 x h1
  have hne : (V \ {x}).Nonempty := closure_nonempty_iff.1 ⟨x, hcl⟩
  set O : Opens M := ⟨V \ {x}, hVo.sdiff isClosed_singleton⟩ with hO
  haveI : ConnectedSpace O := isConnected_iff_connectedSpace.1 ⟨hne, hpre⟩
  have hOp : (A.restrictOpens O).IsParticleStructure := hP.restrictOpens fun y hy => (hVU hy.1).2 hy.2
  have hc := hOp.isConnected_compl_sing
  have e1 : (Subtype.val : O → M) '' (A.restrictOpens O).singᶜ = (V \ {x}) \ A.sing := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    · rintro ⟨h4, h5⟩; exact ⟨⟨y, h4⟩, h5, rfl⟩
  have hc' : IsConnected ((V \ {x}) \ A.sing) := e1 ▸ hc.image _ continuous_subtype_val.continuousOn
  refine ⟨V, fun y hy => (hVU hy).1, hVo, hxV, hc'.subset_closure (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ?_⟩
  by_cases h : y = x
  · subst h
    refine mem_closure_iff.2 fun P hP' hy' => ?_
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hcl _ (hP'.inter A.isOpen_compl_sing) ⟨hy', hy.2⟩
    exact ⟨z, hz.1, hz', hz.2⟩
  · exact subset_closure ⟨⟨hy.1, h⟩, hy.2⟩

/-- The regular part is dense. -/
theorem dense_reg (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) : Dense A.singᶜ := by
  refine dense_iff_inter_open.2 fun O hO ⟨x, hx⟩ => ?_
  obtain ⟨V, h1, -, -, h2⟩ := exists_connected_reg hM hP x (hO.mem_nhds hx)
  obtain ⟨y, hy⟩ := h2.nonempty
  exact ⟨y, h1 hy.1, hy.2⟩

end Local

/-! ## 2. The extensions, new interactions allowed; two embeddings that agree on `M` are equal -/

section Extension

/-- **An extension of `(M, S)`, new interactions allowed** (l.2582, l.2650–2652, l.2766–2768): a Cauchy embedding `g` in a singular AdS spacetime `Y`, Hausdorff and second
countable, whose singular lines are particles (l.2276); nothing is asked of its interactions. -/
structure IsCauchyExtension {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] (A : SingularKStructure (-1) M) (S : Set M) (𝒴 : SingularKStructure (-1) Y) (g : M → Y) : Prop where
  spacetime : IsSingularAdSSpacetime Y 𝒴
  countable : SecondCountableTopology Y
  lines : HasParticleLines 𝒴
  emb : A.IsIsometricEmbedding 𝒴 g
  cauchy : IsCauchySurfaceV 𝒴 (g '' S)

variable {M Y X : Type*} [TopologicalSpace M] [TopologicalSpace Y] [TopologicalSpace X] {A : SingularKStructure (-1) M} {S : Set M} {𝒴 : SingularKStructure (-1) Y}
  {𝒳 : SingularKStructure (-1) X} {g : M → Y}

theorem _root_.GX.InteractionMaximal.IsExtensionNoNew.isCauchyExtension (E : IsExtensionNoNew A S 𝒴 g) : IsCauchyExtension A S 𝒴 g :=
  ⟨E.spacetime, E.countable, E.lines, E.emb, E.cauchy⟩

namespace IsCauchyExtension

theorem t2 (E : IsCauchyExtension A S 𝒴 g) : T2Space Y := E.spacetime.1.t2Space

theorem clause (E : IsCauchyExtension A S 𝒴 g) : HasClause 𝒴 := hasClause_of_cauchy E.spacetime E.lines E.cauchy

/-- An extension of an extension is one. -/
theorem comp {k : Y → X} (E' : IsCauchyExtension 𝒴 (g '' S) 𝒳 k) (E : IsCauchyExtension A S 𝒴 g) : IsCauchyExtension A S 𝒳 (k ∘ g) :=
  ⟨E'.spacetime, E'.countable, E'.lines, E'.emb.comp E.emb, by rw [image_comp]; exact E'.cauchy⟩

/-- What is between two extensions: if `k ∘ g` is one, `k` is one of `(Y, g(S))`. -/
theorem of_comp {k : Y → X} (E' : IsCauchyExtension A S 𝒳 (k ∘ g)) (hk : 𝒴.IsIsometricEmbedding 𝒳 k) : IsCauchyExtension 𝒴 (g '' S) 𝒳 k :=
  ⟨E'.spacetime, E'.countable, E'.lines, hk, by rw [← image_comp]; exact E'.cauchy⟩

/-- The spacetime itself. -/
theorem refl [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hS : IsCauchySurfaceV A S) : IsCauchyExtension A S A id :=
  ⟨hM, inferInstance, hP, IsIsometricEmbedding.id A, by rw [image_id]; exact hS⟩

/-- Every point of an extension is joined to `S` by a causal curve. -/
theorem exists_curve (E : IsCauchyExtension A S 𝒴 g) (y : Y) : ∃ γ : ℝ → Y, ContinuousOn γ (Icc 0 1) ∧ (∃ s ∈ S, γ 0 = g s) ∧ γ 1 = y := by
  haveI := E.t2; haveI := E.countable
  have key : ∀ b, y ∈ reached b 𝒴 (g '' S) → ∃ γ : ℝ → Y, ContinuousOn γ (Icc 0 1) ∧ (∃ s ∈ S, γ 0 = g s) ∧ γ 1 = y := by
    rintro b ⟨γ, h1, ⟨s, hs, h2⟩, h3⟩
    exact ⟨γ, dir_continuousOn b h1, ⟨s, hs, h2.symm⟩, h3⟩
  rcases reached_or E.clause E.cauchy true y with h | h
  · exact key _ h
  · exact key _ h

/-- **Two isometric embeddings of an extension that agree on `M` are equal** (`bbslem:coincide`, l.2598–2602, for `M ⊆ Y`, new interactions allowed). -/
theorem embedding_unique [T2Space X] (E : IsCauchyExtension A S 𝒴 g) {φ φ' : Y → X} (hφ : 𝒴.IsIsometricEmbedding 𝒳 φ) (hφ' : 𝒴.IsIsometricEmbedding 𝒳 φ')
    (h : φ ∘ g = φ' ∘ g) : φ = φ' := by
  set W := interior {y | φ y = φ' y}
  have hWc : IsClopen W := ⟨hφ.isClosed_interior_eqSet hφ' (dense_reg E.spacetime E.lines) fun x _ => by
    obtain ⟨V, -, h1, h2, h3⟩ := exists_connected_reg E.spacetime E.lines x univ_mem
    exact ⟨V, h1, h2, h3.isPreconnected⟩, isOpen_interior⟩
  have hgW : range g ⊆ W := interior_maximal (by rintro _ ⟨m, rfl⟩; exact congrFun h m) E.emb.isOpenEmbedding.isOpen_range
  funext y
  obtain ⟨γ, h1, ⟨s, -, h2⟩, h3⟩ := E.exists_curve y
  have hy : y ∈ W := (isPreconnected_Icc.image γ h1).subset_isClopen hWc ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, h2 ▸ hgW ⟨s, rfl⟩⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, h3⟩
  exact interior_subset (s := {y | φ y = φ' y}) hy

/-- After (before) a point that is not an interaction there is a regular point. -/
theorem exists_reg (E : IsCauchyExtension A S 𝒴 g) (b : Bool) {y : Y} (hy : ¬ 𝒴.IsInteraction y) : ∃ z, z ∉ 𝒴.sing ∧ (dirC b (leCausality 𝒴)).le ⊤ y z := by
  have G := offC_inputs E.lines b
  obtain ⟨w, hw⟩ := G.static.exists_lt ⟨y, hy⟩
  obtain ⟨z, h1, h2⟩ := (dense_reg E.spacetime E.lines).inter_open_nonempty _ ((off 𝒴).isOpen.isOpenMap_subtype_val _ ((dirC b (offC E.lines)).isOpen_lt_right ⊤ ⟨y, hy⟩)) ⟨w, w, hw, rfl⟩
  obtain ⟨z', h3, rfl⟩ := h1
  exact ⟨z', h2, le_of_offC E.lines b ((dirC b (offC E.lines)).le_of_lt h3)⟩

omit [TopologicalSpace M] in
/-- **An extension of `Y` with no new regular point has no new point but interactions**: a new point of a particle would be, with a regular point after or before it, between two
points of `Y`. -/
theorem isInteraction_of_reg {k : Y → X} (hY : IsCauchySurfaceV 𝒴 (g '' S)) (hVY : HasClause 𝒴) (E' : IsCauchyExtension 𝒴 (g '' S) 𝒳 k) (hreg : ∀ x, x ∉ 𝒳.sing → x ∈ range k)
    {x : X} (hx : x ∉ range k) : 𝒳.IsInteraction x := by
  haveI := E'.t2; haveI := E'.countable
  by_contra hi
  have key : ∀ b, x ∈ reached b 𝒳 (k '' (g '' S)) → x ∈ range k := by
    intro b h
    obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := (mem_reached_iff E'.clause b).1 h
    obtain ⟨y, hy, h2⟩ := E'.exists_reg b hi
    exact mem_range_of_between hVY E'.clause E'.emb hY E'.cauchy b h1 h2 ⟨s, rfl⟩ (hreg y hy)
  rcases reached_or E'.clause E'.cauchy true x with h | h
  · exact hx (key _ h)
  · exact hx (key _ h)

end IsCauchyExtension

end Extension

/-! ## 3. The regular part is Lindelöf -/

section Lindelof

variable {W : Type*} [TopologicalSpace W] {B : SingularKStructure (-1) W}

/-- **Geroch's theorem for the regular part, with interactions** (κ = −1): `W` a Hausdorff singular AdS spacetime whose lines are particles, `Q` a second countable space and `q : Q → W` continuous whose
image meets every connected component. Then the regular part of `W` is Lindelöf. Nothing is said of `W` itself. -/
theorem isLindelof_reg (hW : IsSingularAdSSpacetime W B) (hP : HasParticleLines B) {Q : Type*} [TopologicalSpace Q] [SecondCountableTopology Q] {q : Q → W} (hq : Continuous q)
    (h : ∀ z, ∃ m, q m ∈ connectedComponent z) : IsLindelof B.singᶜ := by
  haveI := hW.1.t2Space
  have hopen : ∀ z : W, IsOpen (connectedComponent z) := fun z => isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨V, -, h1, h2, h3, h4⟩ := exists_ball hW.1 y univ_mem
    have h5 : IsPreconnected V := h3.subset_closure sdiff_subset fun w hw => by
      by_cases h : w = y
      · rw [h]; exact h4
      · exact subset_closure ⟨hw, h⟩
    filter_upwards [h1.mem_nhds h2] with w hw
    rw [connectedComponent_eq hy]
    exact h5.subset_connectedComponent h2 hw
  have hK : ∀ z : W, IsLindelof (connectedComponent z ∩ B.singᶜ) := by
    intro z
    set K : Opens W := ⟨connectedComponent z, hopen z⟩ with hKdef
    haveI : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    haveI := (B.restrictOpens K).secondCountableTopology_regOpens_of_isConnected (isConnected_compl_of_forall_nhds_isConnected_diff fun x _ U hU => by
      obtain ⟨U', hU', hsub⟩ := mem_nhds_induced _ _ _ |>.1 hU
      obtain ⟨V, h1, h2, h3, h4⟩ := exists_connected_reg hW hP (x : W) (inter_mem hU' (K.isOpen.mem_nhds x.2))
      refine ⟨Subtype.val ⁻¹' V, fun y hy => hsub (h1 hy).1, h2.preimage continuous_subtype_val, h3, ?_⟩
      have e : (Subtype.val : K → W) '' (Subtype.val ⁻¹' V \ (B.restrictOpens K).sing) = V \ B.sing := by
        ext y
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hy; exact ⟨⟨y, (h1 hy.1).2⟩, hy, rfl⟩
      exact by rw [← e] at h4; exact ⟨image_nonempty.1 h4.nonempty, Topology.IsInducing.subtypeVal.isPreconnected_image.1 h4.isPreconnected⟩)
    have h1 : IsLindelof (univ : Set (B.restrictOpens K).regOpens) := isLindelof_univ
    have h2 := (h1.image continuous_subtype_val).image (continuous_subtype_val (p := (· ∈ K)))
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨hy, hs⟩; exact ⟨⟨y, hy⟩, ⟨⟨⟨y, hy⟩, hs⟩, trivial, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨v, -, rfl⟩, rfl⟩; exact ⟨v.1.2, v.2⟩
  rcases isEmpty_or_nonempty W with hE | hE
  · rw [Set.eq_empty_of_isEmpty B.singᶜ]; exact isLindelof_empty
  haveI : Nonempty Q := let ⟨z⟩ := hE; let ⟨m, _⟩ := h z; ⟨m⟩
  have e : B.singᶜ = ⋃ n : ℕ, connectedComponent (q (denseSeq Q n)) ∩ B.singᶜ := by
    ext z
    simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun hz => ?_, fun ⟨_, h⟩ => h.2⟩
    obtain ⟨_, hm, n, rfl⟩ := (denseRange_denseSeq Q).inter_open_nonempty _ ((hopen z).preimage hq) (h z)
    exact ⟨n, connectedComponent_eq hm ▸ mem_connectedComponent, hz⟩
  rw [e]
  exact isLindelof_iUnion fun n => hK _

/-- **A manifold with isolated points added has only countably many of them.** `O` is an open second countable part of a Hausdorff 3-manifold `W`, and `W ∖ O` is discrete. Then
`W ∖ O` is countable: let `B` be a compact neighbourhood of a point `d` of it with no other one, `K` a compact set of `O` that contains the frontier of `B`; a component of `O ∖ K` that has `d` in its
closure is in `B`, so `d` is the only point of `W ∖ O` in its closure; there are countably many `K` and countably many components. -/
theorem countable_isolated (hW : IsTopologicalManifold 3 W) {O : Opens W} [SecondCountableTopology O] (hO : ∀ d ∉ O, ∃ U ∈ 𝓝 d, ∀ x ∈ U, x ≠ d → x ∈ O) :
    ((O : Set W)ᶜ).Countable := by
  haveI := hW.t2Space
  haveI := GX.SurgerySlab.locallyCompactSpace_of_manifold hW
  haveI : LocallyCompactSpace O := O.isOpen.locallyCompactSpace
  rcases isEmpty_or_nonempty O with hE | hE
  · -- then every point is isolated in a manifold: there is none
    have : ((O : Set W)ᶜ) = ∅ := by
      refine eq_empty_of_forall_notMem fun d hd => ?_
      obtain ⟨U, hU, h⟩ := hO d hd
      obtain ⟨V, h1, -, -, -, h5⟩ := exists_ball hW d hU
      obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨d, h5⟩
      exact hE.elim ⟨x, h x (h1 hx.1) hx.2⟩
    rw [this]; exact countable_empty
  set K := CompactExhaustion.choice O
  set T : ℕ × ℕ → Set W := fun p => connectedComponentIn ((O : Set W) \ Subtype.val '' K p.1) (denseSeq O p.2) with hT
  have key : ∀ d ∈ (O : Set W)ᶜ, ∃ p, d ∈ closure (T p) ∧ ∀ d' ∈ (O : Set W)ᶜ, d' ∈ closure (T p) → d' = d := by
    intro d hd
    obtain ⟨U, hU, h⟩ := hO d hd
    obtain ⟨B, hB, hBU, hBc⟩ := local_compact_nhds hU
    have hfr : frontier B ⊆ O := fun x hx => h x (hBU (hBc.isClosed.frontier_subset hx)) fun e => hx.2 (e ▸ mem_interior_iff_mem_nhds.2 hB)
    have hfB : IsCompact (frontier B) := hBc.of_isClosed_subset isClosed_frontier hBc.isClosed.frontier_subset
    have hfc : IsCompact ((Subtype.val : O → W) ⁻¹' frontier B) := by
      have e : (Subtype.val : O → W) '' ((Subtype.val : O → W) ⁻¹' frontier B) = frontier B := image_preimage_eq_of_subset fun z hz => ⟨⟨z, hfr hz⟩, rfl⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.2 (by rw [← e] at hfB; exact hfB)
    obtain ⟨n, hn⟩ := K.exists_superset_of_isCompact hfc
    have hKc : IsCompact ((Subtype.val : O → W) '' K n) := (K.isCompact n).image continuous_subtype_val
    have hdK : d ∉ (Subtype.val : O → W) '' K n := by rintro ⟨x, -, rfl⟩; exact hd x.2
    obtain ⟨V, h1, h2, h3, h4, h5⟩ := exists_ball hW d (inter_mem hU (inter_mem hB (hKc.isClosed.isOpen_compl.mem_nhds hdK)))
    have h6 : V \ {d} ⊆ (O : Set W) \ Subtype.val '' K n := fun x hx => ⟨h x (h1 hx.1).1 hx.2, (h1 hx.1).2.2⟩
    obtain ⟨x, hx⟩ := closure_nonempty_iff.1 ⟨d, h5⟩
    obtain ⟨_, hm, m, rfl⟩ := (denseRange_denseSeq O).inter_open_nonempty _ ((h2.sdiff isClosed_singleton).preimage continuous_subtype_val) ⟨⟨x, (h6 hx).1⟩, hx⟩
    have h7 : V \ {d} ⊆ T (n, m) := h4.subset_connectedComponentIn hm h6
    have h8 : T (n, m) ⊆ B := by
      have hpc : IsPreconnected (T (n, m)) := isPreconnected_connectedComponentIn
      by_contra hn'
      obtain ⟨y, hy, hyB⟩ := not_subset.1 hn'
      obtain ⟨z, -, hz1, hz2⟩ := hpc (interior B) Bᶜ isOpen_interior hBc.isClosed.isOpen_compl (fun z hz => by
        by_cases hzB : z ∈ B
        · by_cases hzi : z ∈ interior B
          · exact Or.inl hzi
          · have hzf : z ∈ frontier B := ⟨subset_closure hzB, hzi⟩
            exact ((connectedComponentIn_subset _ _ hz).2 ⟨⟨z, hfr hzf⟩, hn hzf, rfl⟩).elim
        · exact Or.inr hzB) ⟨_, h7 hm, interior_maximal (fun z hz => (h1 hz).2.1) h2 hm.1⟩ ⟨y, hy, hyB⟩
      exact hz2 (interior_subset hz1)
    refine ⟨(n, m), closure_mono h7 h5, fun d' hd' hd'T => ?_⟩
    by_contra hne
    exact hd' (h d' (hBU (hBc.isClosed.closure_subset_iff.2 h8 hd'T)) hne)
  choose! f hf hf' using key
  exact (mapsTo_univ f _).countable_of_injOn (fun d hd d' hd' e => hf' d' hd' d hd (e ▸ hf d hd)) countable_univ

end Lindelof

/-! ## 4. The union of a directed system of extensions -/

section Union

universe u v

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M} {I : Type v} [Preorder I] {Y : I → Type u} [∀ i, TopologicalSpace (Y i)]
  {𝒴 : ∀ i, SingularKStructure (-1) (Y i)} {g : ∀ i, M → Y i} (F : DirGlue.System I Y)

/-- **A directed system of extensions**: extensions `Y i` of `(M, S)`, the maps `Y i → Y j`, `i ≤ j`, isometric embeddings over `M`. -/
structure IsSystem (A : SingularKStructure (-1) M) (S : Set M) (𝒴 : ∀ i, SingularKStructure (-1) (Y i)) (g : ∀ i, M → Y i) (F : DirGlue.System I Y) : Prop where
  extension : ∀ i, IsCauchyExtension A S (𝒴 i) (g i)
  emb : ∀ {i j : I} (h : i ≤ j), (𝒴 i).IsIsometricEmbedding (𝒴 j) (F.map h)
  over_map : ∀ {i j : I} (h : i ≤ j), F.map h ∘ g i = g j

namespace IsSystem

variable {F} (H : IsSystem A S 𝒴 g F)

/-- **The union** of the extensions (« the inverse limit », l.2672–2673), with its structure. -/
def str : SingularKStructure (-1) F.glueData.Glued := familyGlue 𝒴 (F.isFamilyIso_glueData fun h => H.emb h)

variable [Nonempty M]

theorem emb_ι (i : I) : (𝒴 i).IsIsometricEmbedding H.str (F.glueData.ι i) :=
  haveI : Nonempty (Y i) := ‹Nonempty M›.map (g i)
  isIsometricEmbedding_familyGlue_ι _ i

omit [Nonempty M] in
include H in
theorem ι_comp (i j : I) : F.glueData.ι i ∘ g i = F.glueData.ι j ∘ g j := by
  obtain ⟨k, hi, hj⟩ := F.directed i j
  rw [← F.glueData_ι_comp_map hi, ← F.glueData_ι_comp_map hj, Function.comp_assoc, Function.comp_assoc, H.over_map, H.over_map]

omit [Nonempty M] in
include H in
theorem t2 : T2Space F.glueData.Glued := by
  haveI := fun i => (H.extension i).t2
  exact F.t2Space_glueData

/-- The union is a singular AdS spacetime. -/
theorem spacetime : IsSingularAdSSpacetime F.glueData.Glued H.str := by
  have key : ∀ z : F.glueData.Glued, (∃ e : OpenPartialHomeomorph F.glueData.Glued (EuclideanSpace ℝ (Fin 3)), z ∈ e.source) ∧
      (z ∈ H.str.sing → ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S),
        IsLiftedSingularHSSurface S B ∧ ∃ φ : OpenPartialHomeomorph F.glueData.Glued (Susp S), z ∈ φ.source ∧ H.str.IsIso (B.kSuspStructure (-1)) φ) := fun z => by
    obtain ⟨i, y, rfl⟩ := F.glueData.exists_ι z
    obtain ⟨ψ, h1, h2, h3⟩ := H.emb_ι i
    exact GX.SurgeryExample.local_of_isIso (H.extension i).spacetime h3 (by rw [← h2]; exact ψ.map_source (h1 ▸ mem_univ y))
  exact ⟨⟨H.t2, fun z => (key z).1⟩, fun z hz => (key z).2 hz⟩

/-- Its lines are particles. -/
theorem lines : HasParticleLines H.str := fun z hz hn => by
  obtain ⟨i, y, rfl⟩ := F.glueData.exists_ι z
  exact exists_line_image (H.emb_ι i) (H.extension i).lines hz hn

omit [Nonempty M] in
/-- A compact part of the union is in one of the extensions. -/
theorem exists_mem_forall {γ : ℝ → F.glueData.Glued} (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) : ∃ i, ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range (F.glueData.ι i) := by
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := exists_mem_forall_of_directedOn hγ F.directedOn_range_glueData_O F.sSup_range_glueData_O
  exact ⟨i, h⟩

/-- The causal curves of the union have the clause of record at the interactions. -/
theorem clause : HasClause H.str := fun γ hγ => by
  obtain ⟨i, hi⟩ := exists_mem_forall (F := F) hγ.1
  obtain ⟨δ, h1, h2⟩ := InteractionMaximal.exists_lift (H.emb_ι i) hγ hi
  exact isCurveV_congr (dir_comp true (H.emb_ι i) ((H.extension i).clause _ h1)) fun s hs => (h2 s hs).symm

/-- The causal relation of the union, read in one of the extensions. -/
theorem exists_le {z w : F.glueData.Glued} (h : (leCausality H.str).le ⊤ z w) (h' : (leCausality H.str).le ⊤ w z) :
    ∃ i x y, F.glueData.ι i x = z ∧ F.glueData.ι i y = w ∧ (leCausality (𝒴 i)).le ⊤ x y ∧ (leCausality (𝒴 i)).le ⊤ y x := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := (le_iff (by norm_num)).1 h
  obtain ⟨γ', hγ', -, h0', h1'⟩ := (le_iff (by norm_num)).1 h'
  obtain ⟨i, hi⟩ := exists_mem_forall (F := F) hγ.1
  obtain ⟨j, hj⟩ := exists_mem_forall (F := F) hγ'.1
  obtain ⟨k, hik, hjk⟩ := F.directed i j
  obtain ⟨δ, k1, k2⟩ := InteractionMaximal.exists_lift (H.emb_ι k) hγ fun s hs => F.glueData_O_mono hik (hi s hs)
  obtain ⟨δ', k1', k2'⟩ := InteractionMaximal.exists_lift (H.emb_ι k) hγ' fun s hs => F.glueData_O_mono hjk (hj s hs)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin := (H.emb_ι k).injective
  refine ⟨k, δ 0, δ 1, (k2 0 i0).trans h0, (k2 1 i1).trans h1, (le_iff (by norm_num)).2 ⟨δ, k1, fun _ _ => trivial, rfl, rfl⟩,
    (le_iff (by norm_num)).2 ⟨δ', k1', fun _ _ => trivial, hin ?_, hin ?_⟩⟩
  · rw [k2' 0 i0, h0', k2 1 i1, h1]
  · rw [k2' 1 i1, h1', k2 0 i0, h0]

/-- **The union is causal.** -/
theorem isCausal : (leCausality H.str).IsCausal := by
  intro z w h h'
  obtain ⟨i, x, y, rfl, rfl, h1, h2⟩ := H.exists_le h h'
  haveI := (H.extension i).t2
  exact congrArg _ (InteractionMaximal.isCausal (H.extension i).clause (H.extension i).cauchy h1 h2)

/-- **The surface `S` is a Cauchy surface of the union.** -/
theorem cauchy [SecondCountableTopology F.glueData.Glued] (i : I) : IsCauchySurfaceV H.str ((F.glueData.ι i ∘ g i) '' S) := by
  haveI := H.t2
  have hpre : ∀ j, F.glueData.ι j ⁻¹' ((F.glueData.ι i ∘ g i) '' S) = g j '' S := fun j => by
    rw [H.ι_comp i j, image_comp, preimage_image_eq _ (F.glueData.injective_ι j)]
  refine isCauchySurfaceV_of H.clause H.isCausal ?_ ?_
  · have hcl : IsClosed ((F.glueData.ι i ∘ g i) '' S) := by
      rw [← isOpen_compl_iff, F.glueData.isOpen_iff]
      intro j
      rw [preimage_compl, hpre j, isOpen_compl_iff]
      exact (H.extension j).cauchy.1.1
    obtain ⟨ψ, h1, e, h3⟩ := H.emb_ι i
    rw [image_comp] at hcl ⊢
    rw [← e] at hcl ⊢
    exact h3.isSpacelikeSurface_image (fun x _ => h1 ▸ mem_univ x) (H.extension i).cauchy.1 hcl
  · have h1 : (leCausality H.str).IsCauchySurfaceOn (sSup (range F.glueData.O)) ((F.glueData.ι i ∘ g i) '' S) := by
      refine causality_isCauchySurfaceOn_sSup_of_directedOn F.directedOn_range_glueData_O ?_ ?_
      · rw [F.sSup_range_glueData_O]; exact fun x y h h' => H.isCausal h h'
      · rintro _ ⟨j, rfl⟩
        haveI := (H.extension j).t2
        rw [H.ι_comp i j, image_comp]
        exact (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism (H.emb_ι j)) (H.emb_ι j).injective.injOn le_rfl
          (by simp [Causal.CBG.FamilyGlueData.O]) (fun _ _ => trivial)).1 (isCauchySurface_leCausality (H.extension j).clause (H.extension j).cauchy)
    rwa [F.sSup_range_glueData_O] at h1

/-- **The union of countably many extensions is one.** -/
theorem isCauchyExtension [Countable I] (i : I) : IsCauchyExtension A S H.str (F.glueData.ι i ∘ g i) := by
  haveI := fun j => (H.extension j).countable
  haveI : SecondCountableTopology F.glueData.Glued := familyGlue_secondCountable _
  exact ⟨H.spacetime, inferInstance, H.lines, (H.emb_ι i).comp (H.extension i).emb, H.cauchy i⟩

/-- **The regular part of the union is Lindelöf**, whatever the number of extensions. -/
theorem isLindelof_reg [SecondCountableTopology M] (i₀ : I) : IsLindelof H.str.singᶜ := by
  refine InteractionExists.isLindelof_reg H.spacetime H.lines (q := F.glueData.ι i₀ ∘ g i₀) ((H.emb_ι i₀).comp (H.extension i₀).emb).isOpenEmbedding.continuous fun z => ?_
  obtain ⟨i, y, rfl⟩ := F.glueData.exists_ι z
  obtain ⟨γ, h1, ⟨s, -, h2⟩, rfl⟩ := (H.extension i).exists_curve y
  refine ⟨s, ?_⟩
  rw [H.ι_comp i₀ i]
  show F.glueData.ι i (g i s) ∈ _
  rw [← h2]
  have hp : IsPreconnected ((F.glueData.ι i ∘ γ) '' Icc 0 1) := isPreconnected_Icc.image _ ((H.emb_ι i).isOpenEmbedding.continuous.comp_continuousOn h1)
  exact hp.subset_connectedComponent ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

include H in
/-- **Countably many of the extensions of a chain are enough to cover the union.** Countably many contain the regular points. If they are not cofinal, one extension `Y x` contains them all; what is missing in it is made of
isolated interactions, so is countable. -/
theorem exists_countable [SecondCountableTopology M] (htot : ∀ i j : I, i ≤ j ∨ j ≤ i) (i₀ : I) : ∃ t : Set I, t.Countable ∧ ∀ z, ∃ i ∈ t, z ∈ range (F.glueData.ι i) := by
  obtain ⟨t, h1, h2⟩ := (H.isLindelof_reg i₀).elim_countable_subcover (fun i => range (F.glueData.ι i)) (fun i => (F.glueData.O i).isOpen) fun z _ => by
    obtain ⟨i, hi⟩ := F.glueData.mem_O z
    exact mem_iUnion.2 ⟨i, hi⟩
  by_cases hcof : ∀ x, ∃ i ∈ t, x ≤ i
  · refine ⟨t, h1, fun z => ?_⟩
    obtain ⟨x, hx⟩ := F.glueData.mem_O z
    obtain ⟨i, hi, hxi⟩ := hcof x
    exact ⟨i, hi, F.glueData_O_mono hxi hx⟩
  push Not at hcof
  obtain ⟨x, hx⟩ := hcof
  have hreg : ∀ z ∉ H.str.sing, z ∈ range (F.glueData.ι x) := fun z hz => by
    obtain ⟨i, hi, hz'⟩ := mem_iUnion₂.1 (h2 hz)
    exact F.glueData_O_mono ((htot x i).resolve_left (hx i hi)) hz'
  -- what is not in `Y x` is an interaction
  have hint : ∀ z ∉ range (F.glueData.ι x), H.str.IsInteraction z := fun z hz => by
    obtain ⟨j, y, rfl⟩ := F.glueData.exists_ι z
    have hxj : x ≤ j := (htot x j).resolve_right fun h => hz (F.glueData_O_mono h ⟨y, rfl⟩)
    have hr : ∀ w, F.glueData.ι j w ∈ range (F.glueData.ι x) ↔ w ∈ range (F.map hxj) := fun w => by
      rw [← F.glueData_ι_comp_map hxj, range_comp, (F.glueData.injective_ι j).mem_set_image]
    refine (isInteraction_iff_of_embedding (H.emb_ι j) y).1 (IsCauchyExtension.isInteraction_of_reg (H.extension x).cauchy (H.extension x).clause
      (.of_comp ((H.over_map hxj).symm ▸ H.extension j) (H.emb hxj)) (fun w hw => ?_) fun h => hz ((hr y).2 h))
    exact (hr w).1 (hreg _ fun h => hw ((ι_mem_familyGlue_sing_iff _ _ _).1 h))
  haveI := (H.extension x).countable
  haveI : SecondCountableTopology (F.glueData.O x) := (F.glueData.isOpenEmbedding_ι x).isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hcount := countable_isolated H.spacetime.1 (O := F.glueData.O x) fun d _ => by
    obtain ⟨U, hU, hs⟩ := IsSingularKSpacetime.exists_nhds_subsingleton H.spacetime d
    refine ⟨U, hU, fun w hw hne => ?_⟩
    by_contra hw'
    exact hne (hs ⟨hint w hw', hw⟩ ⟨hint d ‹_›, mem_of_mem_nhds hU⟩)
  choose f hf using fun z => F.glueData.mem_O z
  refine ⟨insert x (f '' ((F.glueData.O x : Set F.glueData.Glued)ᶜ)), (hcount.image f).insert x, fun z => ?_⟩
  by_cases hz : z ∈ F.glueData.O x
  · exact ⟨x, mem_insert _ _, hz⟩
  · exact ⟨f z, mem_insert_of_mem _ ⟨z, hz, rfl⟩, hf z⟩

end IsSystem

end Union

/-! ## 5. The order on the extensions, the bound of a chain, and Zorn -/

section Order

universe u v

variable {M : Type u} [TopologicalSpace M]

/-- **The extensions of `(M, S)`** (« let $\mathcal M$ be the set of Cauchy embeddings », l.2660), new interactions allowed. -/
structure Ext (A : SingularKStructure (-1) M) (S : Set M) : Type (u + 1) where
  Y : Type u
  [top : TopologicalSpace Y]
  str : SingularKStructure (-1) Y
  map : M → Y
  prop : IsCauchyExtension A S str map

attribute [instance] Ext.top

variable {A : SingularKStructure (-1) M} {S : Set M}

namespace Ext

/-- **The relation of the text** (l.2661–2662). That `j` is a Cauchy embedding is `Mor.isCauchyExtension`. -/
def Mor (a b : Ext A S) (j : a.Y → b.Y) : Prop := a.str.IsIsometricEmbedding b.str j ∧ j ∘ a.map = b.map

theorem Mor.isCauchyExtension {a b : Ext A S} {j : a.Y → b.Y} (h : Mor a b j) : IsCauchyExtension a.str (a.map '' S) b.str j :=
  .of_comp (h.2 ▸ b.prop) h.1

theorem Mor.comp {a b c : Ext A S} {j : a.Y → b.Y} {k : b.Y → c.Y} (hk : Mor b c k) (hj : Mor a b j) : Mor a c (k ∘ j) :=
  ⟨hk.1.comp hj.1, by rw [Function.comp_assoc, hj.2, hk.2]⟩

theorem Mor.id (a : Ext A S) : Mor a a _root_.id := ⟨IsIsometricEmbedding.id _, rfl⟩

/-- There is at most one embedding over `M`. -/
theorem Mor.unique {a b : Ext A S} {j j' : a.Y → b.Y} (h : Mor a b j) (h' : Mor a b j') : j = j' :=
  haveI := b.prop.t2
  a.prop.embedding_unique h.1 h'.1 (h.2.trans h'.2.symm)

instance : Preorder (Ext A S) where
  le a b := ∃ j, Mor a b j
  le_refl a := ⟨_, Mor.id a⟩
  le_trans _ _ _ := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h'.comp h⟩

theorem le_def {a b : Ext A S} : a ≤ b ↔ ∃ j, Mor a b j := Iff.rfl

/-- « `≼` is a partial order » (l.2668–2671): an embedding over `M` of `a` in `b`, where `b ≤ a`, is onto. -/
theorem Mor.surjective {a b : Ext A S} {j : a.Y → b.Y} (h : Mor a b j) (hb : b ≤ a) : Function.Surjective j := by
  obtain ⟨k, hk⟩ := hb
  exact fun y => ⟨k y, congrFun ((h.comp hk).unique (Mor.id b)) y⟩

theorem le_of_surjective {a b : Ext A S} {j : a.Y → b.Y} (h : Mor a b j) (hs : Function.Surjective j) : b ≤ a := by
  obtain ⟨φ, h1, h2⟩ := h.1.surjective_iff.1 hs
  refine ⟨φ.symm, isIsometricEmbedding_homeomorph_symm φ h2, funext fun m => ?_⟩
  rw [← h.2, ← h1]; simp

/-- The system of an increasing family of extensions. -/
theorem exists_system {J : Type v} [Preorder J] (e : J → Ext A S) (hm : ∀ {i j}, i ≤ j → e i ≤ e j) (hd : ∀ i j : J, ∃ k, i ≤ k ∧ j ≤ k) :
    ∃ F : DirGlue.System J fun i => (e i).Y, IsSystem A S (fun i => (e i).str) (fun i => (e i).map) F := by
  choose f hf using fun (i j : J) (h : i ≤ j) => le_def.1 (hm h)
  exact ⟨⟨fun h => f _ _ h, fun h => (hf _ _ h).1.isOpenEmbedding, fun {i} h x => congrFun ((hf i i h).unique (Mor.id _)) x,
    fun h₁ h₂ h x => congrFun ((hf _ _ h).unique ((hf _ _ h₂).comp (hf _ _ h₁))) x, hd⟩, ⟨fun i => (e i).prop, fun h => (hf _ _ h).1, fun h => (hf _ _ h).2⟩⟩

variable [Nonempty M] [SecondCountableTopology M]

/-- **Every chain is bounded** (« any totally ordered subset admits an upper bound », l.2672): by its union if countably many extensions are cofinal, else by one of them. -/
theorem bddAbove {c : Set (Ext A S)} (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  obtain ⟨a₀, ha₀⟩ := hne
  have htot : ∀ i j : c, i ≤ j ∨ j ≤ i := fun i j => hc.total i.2 j.2
  obtain ⟨F, H⟩ := exists_system (fun i : c => i.1) (fun h => h) fun i j => (htot i j).elim (fun h => ⟨j, h, le_rfl⟩) fun h => ⟨i, le_rfl, h⟩
  obtain ⟨t, ht, hcov⟩ := H.exists_countable htot ⟨a₀, ha₀⟩
  by_cases hcof : ∀ x ∈ c, ∃ i ∈ t, x ≤ i.1
  · obtain ⟨i₁, hi₁, -⟩ := hcof a₀ ha₀
    obtain ⟨f, rfl⟩ := ht.exists_eq_range ⟨i₁, hi₁⟩
    have hd : Directed (· ≤ ·) fun n => (f n).1 := fun m n => (htot (f m) (f n)).elim (fun h => ⟨n, h, le_rfl⟩) fun h => ⟨m, le_rfl, h⟩
    obtain ⟨F', H'⟩ := exists_system (fun n : ℕ => (f (hd.sequence _ n)).1) (fun h => monotone_nat_of_le_succ hd.sequence_mono_nat h) fun i j => ⟨max i j, le_max_left _ _, le_max_right _ _⟩
    refine ⟨⟨F'.glueData.Glued, H'.str, _, H'.isCauchyExtension 0⟩, fun x hx => ?_⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hcof x hx
    exact hn.trans ((hd.rel_sequence n).trans ⟨F'.glueData.ι (Encodable.encode n + 1), H'.emb_ι _, H'.ι_comp _ _⟩)
  · push Not at hcof
    obtain ⟨x, hx, hxt⟩ := hcof
    refine ⟨x, fun z hz => ?_⟩
    rcases hc.total hz hx with h | ⟨j, hj⟩
    · exact h
    refine le_of_surjective hj fun w => ?_
    obtain ⟨i, hi, v, hv⟩ := hcov (F.glueData.ι ⟨z, hz⟩ w)
    have hix : i ≤ (⟨x, hx⟩ : c) := (htot i ⟨x, hx⟩).resolve_right (hxt i hi)
    have hxz : (⟨x, hx⟩ : c) ≤ ⟨z, hz⟩ := ⟨j, hj⟩
    refine ⟨F.map hix v, F.glueData.injective_ι ⟨z, hz⟩ ?_⟩
    rw [← hv, ← F.glueData_ι_comp_map hix, ← F.glueData_ι_comp_map hxz, Mor.unique hj ⟨H.emb hxz, H.over_map hxz⟩]
    rfl

/-- **Zorn's lemma** (l.2674). -/
theorem exists_isMax (a : Ext A S) : ∃ m, a ≤ m ∧ IsMax m :=
  zorn_le_nonempty_Ici₀ a (fun _ _ hc y hy => bddAbove hc ⟨y, hy⟩) a le_rfl

end Ext

end Order

/-! ## 6. The maximal extension -/

section Main

universe u v

/-- **Maximal** (l.2650–2652), among all the spacetimes with interactions, new ones allowed: every Cauchy embedding of `(X, T)` in a singular AdS spacetime, second countable, whose lines are particles, is
onto. -/
def IsMaximalAll {X : Type u} [TopologicalSpace X] (𝒳 : SingularKStructure (-1) X) (T : Set X) : Prop :=
  ∀ (Y : Type u) (_ : TopologicalSpace Y) (𝒴 : SingularKStructure (-1) Y) (k : X → Y), IsCauchyExtension 𝒳 T 𝒴 k → Function.Surjective k

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {S : Set M}

/-- « i.e. an isometric homeomorphism » (l.2651–2652). -/
theorem IsMaximalAll.exists_homeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {𝒳 : SingularKStructure (-1) X} {T : Set X} {𝒴 : SingularKStructure (-1) Y} {k : X → Y}
    (h : IsMaximalAll 𝒳 T) (hk : IsCauchyExtension 𝒳 T 𝒴 k) : ∃ ψ : X ≃ₜ Y, (ψ : X → Y) = k ∧ 𝒳.IsIso 𝒴 ψ.toOpenPartialHomeomorph :=
  hk.emb.surjective_iff.1 (h Y _ 𝒴 k hk)

/-- « Maximal » when new interactions are allowed is stronger than « maximal » when they are not. -/
theorem IsMaximalAll.isMaximalNoNew {X : Type u} [TopologicalSpace X] {𝒳 : SingularKStructure (-1) X} {T : Set X} (h : IsMaximalAll 𝒳 T) : IsMaximalNoNew 𝒳 T :=
  fun Y _ 𝒴 k E => h Y _ 𝒴 k E.isCauchyExtension

/-- **Every `(M, S)` has a maximal extension when interactions are allowed** (`bbsprop:extension1`, l.2654–2657, for the spacetimes with interactions). `M` is any singular AdS spacetime,
Hausdorff and second countable, whose lines are particles, with any interactions, finitely many or not, and `S` any Cauchy surface of it, compact or not. There are a singular AdS spacetime `X`, of the same kind, and a Cauchy
embedding `i` of `(M, S)` in it, such that `(X, i(S))` is maximal. It is not unique: `exists_two_maximal_extensions`. -/
theorem exists_maximal_extension [SecondCountableTopology M] (hM : IsSingularAdSSpacetime M A) (hP : HasParticleLines A) (hS : IsCauchySurfaceV A S) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (𝒳 : SingularKStructure (-1) X) (i : M → X), IsCauchyExtension A S 𝒳 i ∧ IsMaximalAll 𝒳 (i '' S) := by
  have E := IsCauchyExtension.refl hM hP hS
  rcases isEmpty_or_nonempty M with hE | hE
  · refine ⟨M, _, A, id, E, fun Y _ 𝒴 k Ek y => ?_⟩
    obtain ⟨ψ, -⟩ := Ek.emb
    exact hE.elim (ψ.symm y)
  obtain ⟨m, -, hm⟩ := Ext.exists_isMax (⟨M, A, id, E⟩ : Ext A S)
  refine ⟨m.Y, _, m.str, m.map, m.prop, fun Y _ 𝒴 k Ek => ?_⟩
  have hk : Ext.Mor m (⟨Y, 𝒴, k ∘ m.map, Ek.comp m.prop⟩ : Ext A S) k := ⟨Ek.emb, rfl⟩
  exact hk.surjective (hm ⟨k, hk⟩)

/-- A Hausdorff spacetime can be read in a larger universe. -/
theorem exists_lift_universe {Z : Type u} [TopologicalSpace Z] [T2Space Z] [Nonempty Z] (A₃ : SingularKStructure (-1) Z) :
    ∃ (Z' : Type (max v u)) (_ : TopologicalSpace Z') (_ : T2Space Z') (A₃' : SingularKStructure (-1) Z') (j : Z → Z'), A₃.IsIsometricEmbedding A₃' j := by
  let F : DirGlue.System PUnit.{v + 1} fun _ => Z := ⟨fun _ => id, fun _ => .id, fun _ _ => rfl, fun _ _ _ _ => rfl, fun i _ => ⟨i, le_rfl, le_rfl⟩⟩
  have hF : IsFamilyIso F.glueData fun _ => A₃ := F.isFamilyIso_glueData fun _ => IsIsometricEmbedding.id A₃
  exact ⟨F.glueData.Glued, inferInstance, F.t2Space_glueData, familyGlue (fun _ => A₃) hF, F.glueData.ι ⟨⟩, isIsometricEmbedding_familyGlue_ι hF ⟨⟩⟩

/-- **Two maximal extensions of `(W, S)`, new interactions allowed**: `N` and `X` are extensions of it, both maximal among all the spacetimes with interactions; `X` has an interaction; they are not isometric by an isometry that is the
identity on `W`. -/
structure AreTwoMaximalAll {W N X : Type u} [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace X] (Q : SingularKStructure (-1) W) (S : Set W) (𝒩 : SingularKStructure (-1) N)
    (𝒳 : SingularKStructure (-1) X) (f : W → N) (i : W → X) : Prop where
  first : IsCauchyExtension Q S 𝒩 f
  first_maximal : IsMaximalAll 𝒩 (f '' S)
  second : IsCauchyExtension Q S 𝒳 i
  second_maximal : IsMaximalAll 𝒳 (i '' S)
  second_interaction : ∃ x, 𝒳.IsInteraction x
  isometry_false : ¬ ∃ φ : N ≃ₜ X, 𝒩.IsIso 𝒳 φ.toOpenPartialHomeomorph ∧ φ ∘ f = i

/-- **The uniqueness of the maximal globally hyperbolic extension is no longer true if interactions are allowed** (l.2766–2771). `M₁` is any Hausdorff, second countable, globally hyperbolic particle structure at
κ = −1 and `p` any point of a particle of cone angle `< 2π`. The part `N₀ = M₁ ∖ J⁻(p)` of `M₁`, a spacetime of particles, has a Cauchy surface `S` and two extensions, `N`, that contains `M₁`, and `X`, that has an
interaction, both maximal among all the spacetimes with interactions, new ones allowed (`IsMaximalAll`). They are not isometric over `N₀`; more, no Hausdorff singular spacetime, with interactions or not, receives
both by isometric embeddings that agree on `N₀`. If `M₁` has a compact Cauchy surface (l.2578), `S` is compact. -/
theorem exists_two_maximal_extensions {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ ((Γ.pt : HS 2) : Causal.Minkowski 2) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (S : Set M₁) (N₀ : Opens M₁) (N X : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : M₁ → N) (i : N₀ → X),
      A₁.IsCauchySurfaceFor C S ∧ S ⊆ N₀ ∧ (∀ x, x ∈ N₀ ↔ ¬ C.le ⊤ x p) ∧ IsCauchySurfaceV (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) ∧ (A₁.restrictOpens N₀).IsParticleStructure ∧
      (∀ S₀, A₁.IsCauchySurfaceFor C S₀ → IsCompact S₀ → IsCompact S) ∧ IsCauchyExtension A₁ S 𝒩 f ∧
      AreTwoMaximalAll (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) i ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : N → M₃) (j₂ : X → M₃), 𝒩.IsIsometricEmbedding A₃ j₁ ∧ 𝒳.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ f ∘ Subtype.val = j₂ ∘ i := by
  obtain ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, h1, -, H, Z, h2, h3⟩ := exists_two_extensions_before.{u, max v u} hA hG hv hQ hθ
  obtain ⟨-, k2, k3, k4, -, k6, -, -⟩ := hypotheses H Z
  have hS := H.first_record.1
  have hSV : IsCauchySurfaceV A₁ S := (isCauchySurfaceV_iff (by norm_num) hA.not_isInteraction hS.1).2 hS
  obtain ⟨N, _, 𝒩, f, n1, n2⟩ := exists_maximal_extension hA.isSingularAdSSpacetime (.of_particles hA) hSV
  obtain ⟨X, _, 𝒳, i, m1, m2⟩ := exists_maximal_extension k3 k4 k6
  have e1 : (f ∘ Subtype.val) '' (Subtype.val ⁻¹' S : Set N₀) = f '' S := by
    rw [image_comp, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 H.subset]
  have e2 : (i ∘ e) '' (Subtype.val ⁻¹' S : Set N₀) = i '' (e '' (Subtype.val ⁻¹' S)) := image_comp _ _ _
  have hno : ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : N → M₃) (j₂ : X → M₃), 𝒩.IsIsometricEmbedding A₃ j₁ ∧ 𝒳.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ f ∘ Subtype.val = j₂ ∘ (i ∘ e) := by
    rintro M₃ _ _ A₃ ⟨j₁, j₂, g1, g2, g3⟩
    haveI : Nonempty M₃ := ⟨j₁ (f p)⟩
    obtain ⟨M₃', _, h4, A₃', j, hj⟩ := exists_lift_universe.{v, u} A₃
    exact h3 M₃' _ h4 A₃' ⟨j ∘ j₁ ∘ f, j ∘ j₂ ∘ i, hj.comp (g1.comp n1.emb), hj.comp (g2.comp m1.emb), congrArg (j ∘ ·) g3⟩
  refine ⟨S, N₀, N, X, _, _, 𝒩, 𝒳, f, i ∘ e, hS, H.subset, h1, H.common, hA.restrictOpens, fun S₀ g1 g2 => (h2 S₀ g1 g2).1, n1,
    ⟨⟨n1.spacetime, n1.countable, n1.lines, n1.emb.comp H.first_emb, by rw [e1]; exact n1.cauchy⟩, by rw [e1]; exact n2,
      ⟨m1.spacetime, m1.countable, m1.lines, m1.emb.comp H.second_emb, by rw [e2]; exact m1.cauchy⟩, by rw [e2]; exact m2,
      ⟨i p₀, (isInteraction_iff_of_embedding m1.emb p₀).1 H.second_spacetime.interaction⟩, ?_⟩, hno⟩
  rintro ⟨φ, hφ, hφ'⟩
  haveI := m1.t2
  haveI : Nonempty X := ⟨i p₀⟩
  obtain ⟨X', _, h4, 𝒳', j, hj⟩ := exists_lift_universe.{u, v} 𝒳
  have hφe : 𝒩.IsIsometricEmbedding 𝒳 φ := ⟨φ.toOpenPartialHomeomorph, by simp, rfl, hφ⟩
  exact h3 X' _ h4 𝒳' ⟨j ∘ φ ∘ f, j ∘ i, hj.comp (hφe.comp n1.emb), hj.comp m1.emb, congrArg (j ∘ ·) hφ'⟩

/-- **Instance**, every hypothesis at once, with a compact Cauchy surface (l.2578): `M₁ = ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`, `p` any point of its particles. -/
theorem instance_two_maximal_extensions :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (A₁ : SingularKStructure (-1) (ℝ × Q)) (C : Causal.Causality (ℝ × Q)),
      T2Space (ℝ × Q) ∧ SecondCountableTopology (ℝ × Q) ∧ A₁.IsMassiveParticleStructure ∧ A₁.IsGloballyHyperbolicFor C ∧ A₁.sing.Nonempty ∧
      ∀ p ∈ A₁.sing, ∃ (S : Set (ℝ × Q)) (N₀ : Opens (ℝ × Q)) (N X : Type) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X)
        (f : ℝ × Q → N) (i : N₀ → X), IsCompact S ∧ p ∉ N₀ ∧ (A₁.restrictOpens N₀).IsParticleStructure ∧ IsCauchySurfaceV (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) ∧ IsCauchyExtension A₁ S 𝒩 f ∧
          AreTwoMaximalAll (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) i := by
  obtain ⟨Q, _, A₁, C, S₀, h1, h2, h3, h4, h5, h6, h7, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance_compact
  haveI := h1; haveI := h2
  refine ⟨Q, _, A₁, C, h1, h2, h3, ⟨S₀, h6⟩, h5, fun p hp => ?_⟩
  obtain ⟨L, _, Γ, Δ, k1, k2, k3⟩ := h3 p hp
  obtain ⟨S, N₀, N, X, _, _, 𝒩, 𝒳, f, i, -, -, g3, g4, g5, g6, g7, g8, -⟩ := exists_two_maximal_extensions.{0, 0} h4 ⟨S₀, h6⟩ k1 k2 k3
  exact ⟨S, N₀, N, X, _, _, 𝒩, 𝒳, f, i, g6 S₀ h6 h7, fun h8 => (g3 _).1 h8 (C.le_refl trivial), g5, g4, g7, g8⟩

end Main

end GX.InteractionExists
