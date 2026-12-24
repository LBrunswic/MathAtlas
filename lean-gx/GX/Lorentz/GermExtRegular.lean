import GX.BBS.GerochRegular
import GX.BBS.FlatSheet
import GX.BBS.KStructureGlue
import Causal.CBG.FromModel

/-!
# BBS § 6.5, toward `bbsprop:extension2`: the germ extension at a regular corresponding pair (Sbierski's Lemma 3.8, lean-causal's A3), for singular `(G, X)`-structures with an analytic action, every κ

Target `T-bbs-s6-germ-ext-regular` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N36 §§ 2–3 (b), N35, N28; DEC-213, DEC-214, DEC-283). No ledger label of
its own: nothing is marked. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765) is marked in
`GX.Lorentz.CauchyGloballyHyperbolic`: this file
is the regular case of the step « it is an open subset, hence φ extends » of its Hausdorffness
argument (l.2716–2718), in the route of record of DEC-283 (Sbierski's Thm 3.13). Line points are
T-bbs-s6-germ-ext-line. This file lives under `GX/Lorentz`, so it imports
lean-causal's `Causal.CBG.FromModel` directly (DEC-33), for the model-free germ lemmas
`germ_exists_piece`, `germ_tendsto_of_corresponds`, `germ_exists_open_subset_connectedComponentIn`.

> Up to time reversal, we can assume that $x_1$ lies in $S^+_1$: it implies that all the
> $\varphi_1(y_n)$ lies in $I^-(S^+_1)$, and that, if $U_1$ is small enough, $U_1 \cap I^-(x_1)$
> is contained in $\varphi_1(M')$. It is an open subset, hence $\varphi$ extends to some AdS
> isometry $\overline{\varphi}$ between $U_1$ and $U_2$ (reducing the $U_i$ if necessary).
> (`colI_v1.tex` l.2716–2718)

## Main declarations

* § 1, every `(G, X)` with `G` acting analytically (`IsAnalyticAction`):
  `GX.SingularChartStructure.chartSmul e e' g` (`e'⁻¹ ∘ (g • ·) ∘ e`) and `isIso_chartSmul` (for
  charts of the atlases it is an isomorphism `IsIso` of the structures);
  `eq_of_eventually_eq_smul_chart` (rigidity read in one chart);
  `IsIso.exists_smul_eq_of_isPreconnected` (an isomorphism reads, on a preconnected set of a
  chart, as **one** element of `G`); `IsIso.eqOn_of_isPreconnected` (**the identity principle**
  for isomorphisms on a preconnected set of the regular part); `IsIso.restrOpen`.
* § 2 **`GX.SingularChartStructure.germExt_regular_future`** (A3 future at a regular pair): for
  `A`, `B` singular `(G, X)`-structures on `N₁`, `N₂` (`G` acting analytically on a Hausdorff `X`;
  κ-structures, every κ, by `isAnalyticAction_kGroup_kModel`), `Ψ` an isomorphism of the
  structures whose source contains `U`, `ψ = Ψ` on `U`, `IsCorrPair C D U V ψ g` with the causal
  hypotheses of lean-causal's `germ_exists_piece`, and `p`, `q` corresponding and regular: an
  isomorphism `Φ` defined on an open `O = Φ.source ∋ p` of the regular part with `Φ p = q` and
  `Φ = ψ` on `O ∩ U`. **`…germExt_regular_past`**: the same for `C.dual`, `D.dual`.
* § 3 `…IsIsometricEmbedding.exists_isIso_restrictOpens` (κ-structures): the map `f : W → N₂` of
  a common sub-extension is an isomorphism `Ψ` of source `W`, the form `germExt_regular_future`
  takes.
* § 4 `GX.germExtRegular_sheet_instance`: every hypothesis, and the conclusion, at κ = 0 on the
  flat sheet (`sheetStructure`, `sheetCausality = Causal.minkowski 2`), `U = V = {t < 0}`
  (`GX.germExtSheetHalf`), `ψ = g = id`, `Ψ` the identity, at the frontier point `p = q = 0`.

## Hypothesis checklist

| roadmap (N36 § 3 (b)) | here |
|---|---|
| `A₁`, `A₂` singular (−1)-structures | ⚠ weakened (generalised, DEC-214 delegation): singular `(G, X)`-structures, `G` acting analytically (`IsAnalyticAction`) on a Hausdorff `X`; every κ is an instance (`isAnalyticAction_kGroup_kModel`) |
| `N₁` locally connected, `N₂` T2 | ✓ carried (`germ_exists_piece` uses both) |
| Causalities `D₁`, `D₂` extending the precausalities | ⚠ weakened: not used (any Causalities `C`, `D`) |
| `ψ` an isometric embedding on `U` | ✓ carried in an equivalent form: an isomorphism `Ψ` of the structures (`IsIso`) whose source contains `U`, with `ψ = Ψ` on `U` (which forces `ψ` injective on `U`). An isometric embedding `f : U → N₂` of `A.restrictOpens U` gives such a `Ψ` (`exists_isIso_restrictOpens`) |
| `IsCorrPair`, `U`, `V` causally convex, `Corresponds U ψ p q` | ✓ carried |
| the hypotheses of `germ_exists_piece` | ✓ carried, named as in lean-causal |
| `p ∈ frontier U` | ⚠ weakened: not used (`Corresponds` alone) |
| `p ∉ A₁.sing`, `q ∉ A₂.sing` | ✓ carried |

## SCOPE (disclosed)

* The conclusion's open set is `Φ.source` (an open partial homeomorphism `Φ : N₁ → N₂`, an
  isomorphism of the structures, so an isometric embedding of `Φ.source` onto `Φ.target`).
* The instance is at κ = 0 (Minkowski), not at κ = −1: at the pin no strict κ = −1 Causality is
  proved globally hyperbolic and Tarentin in lean-causal's sense (N36 § 6), and the theorem's
  hypotheses are κ-free.
* Line points (type agreement, the static chart) are not here (T-bbs-s6-germ-ext-line).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
(`Causal.CBG.FromModel`) at lean-gx's pin.
-/

noncomputable section
open Set Filter Topology Function TopologicalSpace
namespace GX
namespace SingularChartStructure
variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
/-- **The map `e'⁻¹ ∘ (g • ·) ∘ e`** between the sources of two charts. -/
def chartSmul (e : OpenPartialHomeomorph M X) (e' : OpenPartialHomeomorph N X) (g : G) :
    OpenPartialHomeomorph M N :=
  e.trans ((Homeomorph.smul g).toOpenPartialHomeomorph.trans e'.symm)

theorem chartSmul_apply (e : OpenPartialHomeomorph M X) (e' : OpenPartialHomeomorph N X) (g : G)
    (x : M) : chartSmul e e' g x = e'.symm (g • e x) := rfl

theorem mem_chartSmul_source {e : OpenPartialHomeomorph M X} {e' : OpenPartialHomeomorph N X}
    {g : G} {x : M} : x ∈ (chartSmul e e' g).source ↔ x ∈ e.source ∧ g • e x ∈ e'.target := by
  simp [chartSmul]

variable {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}

/-- **`e'⁻¹ ∘ (g • ·) ∘ e` is an isomorphism of the structures**, for charts `e ∈ A.atlas`,
`e' ∈ B.atlas`. -/
theorem isIso_chartSmul {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas)
    {e' : OpenPartialHomeomorph N X} (he' : e' ∈ B.atlas) (g : G) :
    A.IsIso B (chartSmul e e' g) := by
  have hmaps : ∀ x ∈ (chartSmul e e' g).source, chartSmul e e' g x ∈ e'.source := fun x hx =>
    e'.map_target (mem_chartSmul_source.1 hx).2
  refine ⟨fun x hx => ?_, fun x hx _ e₁ he₁ hxe₁ e₂ he₂ hxe₂ => ?_⟩
  · have h1 := notMem_sing_of_mem_chartSource A he (mem_chartSmul_source.1 hx).1
    have h2 := notMem_sing_of_mem_chartSource B he' (hmaps x hx)
    exact iff_of_false h2 h1
  · have hxe := (mem_chartSmul_source.1 hx).1
    obtain ⟨h₁, hh₁⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) hxe₁ hxe
    obtain ⟨h₂, hh₂⟩ := eventually_smul_eq_of_mem_gxGroupoid (B.compatible e' he' e₂ he₂)
      (hmaps x hx) hxe₂
    refine ⟨h₂ * g * h₁, ?_⟩
    filter_upwards [hh₁, ((chartSmul e e' g).continuousAt hx).eventually hh₂,
      (chartSmul e e' g).open_source.mem_nhds hx] with y hy1 hy2 hy3
    rw [hy2, chartSmul_apply, e'.right_inv (mem_chartSmul_source.1 hy3).2, hy1, mul_smul,
      mul_smul]
omit [ContinuousConstSMul G X] in
/-- **Rigidity, read in one chart**: two elements `g`, `h` with `f = g • e` and `f = h • e` near a
point of `e.source` are equal (`G` acting analytically). -/
theorem eq_of_eventually_eq_smul_chart [IsAnalyticAction G X] {e : OpenPartialHomeomorph M X}
    {x : M} (hx : x ∈ e.source) {f : M → X} {g h : G} (hg : ∀ᶠ z in 𝓝 x, f z = g • e z)
    (hh : ∀ᶠ z in 𝓝 x, f z = h • e z) : g = h := by
  obtain ⟨s, hs, hsx⟩ := (hg.and hh).exists_mem
  set W := interior s ∩ e.source
  have hW : IsOpen W := isOpen_interior.inter e.open_source
  have hxW : x ∈ W := ⟨mem_interior_iff_mem_nhds.2 hs, hx⟩
  refine eq_of_eqOn (e.isOpen_image_of_subset_source hW inter_subset_right) ⟨e x, x, hxW, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have := hsx z (interior_subset hz.1)
  exact this.1.symm.trans this.2

/-- **An isomorphism reads as one element of `G` on a preconnected set** inside the source of a
chart `e` of `A`, mapped into the source of a chart `e'` of `B` (`G` acting analytically). -/
theorem IsIso.exists_smul_eq_of_isPreconnected [IsAnalyticAction G X]
    {Ψ : OpenPartialHomeomorph M N} (hΨ : A.IsIso B Ψ) {e : OpenPartialHomeomorph M X}
    (he : e ∈ A.atlas) {e' : OpenPartialHomeomorph N X} (he' : e' ∈ B.atlas) {W : Set M}
    (hWc : IsPreconnected W) (hWne : W.Nonempty) (hWs : W ⊆ Ψ.source ∩ e.source)
    (hWe' : MapsTo Ψ W e'.source) :
    ∃ g : G, ∀ z ∈ W, e' (Ψ z) = g • e z := by
  have hloc : ∀ z ∈ W, ∃ g : G, ∀ᶠ y in 𝓝 z, e' (Ψ y) = g • e y := fun z hz =>
    hΨ.2 z (hWs hz).1 (notMem_sing_of_mem_chartSource A he (hWs hz).2) e he (hWs hz).2 e' he'
      (hWe' hz)
  obtain ⟨z₀, hz₀⟩ := hWne
  obtain ⟨g, hg⟩ := hloc z₀ hz₀
  set u : Set M := {z | ∀ᶠ y in 𝓝 z, e' (Ψ y) = g • e y} ∩ e.source
  set v : Set M := (⋃ h : G, ⋃ (_ : h ≠ g), {z | ∀ᶠ y in 𝓝 z, e' (Ψ y) = h • e y}) ∩ e.source
  have hu : IsOpen u := isOpen_setOf_eventually_nhds.inter e.open_source
  have hv : IsOpen v :=
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_setOf_eventually_nhds).inter
      e.open_source
  have huv : Disjoint u v := by
    rw [Set.disjoint_left]
    rintro z ⟨hzu, hze⟩ ⟨hzv, -⟩
    simp only [mem_iUnion, mem_setOf_eq] at hzv
    obtain ⟨h, hne, hh⟩ := hzv
    exact hne (eq_of_eventually_eq_smul_chart hze hh hzu)
  have hcov : W ⊆ u ∪ v := by
    intro z hz
    obtain ⟨h, hh⟩ := hloc z hz
    by_cases hgh : h = g
    · subst hgh; exact Or.inl ⟨hh, (hWs hz).2⟩
    · exact Or.inr ⟨mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨hgh, hh⟩⟩, (hWs hz).2⟩
  have hWu := hWc.subset_left_of_subset_union hu hv huv hcov ⟨z₀, hz₀, hg, (hWs hz₀).2⟩
  exact ⟨g, fun z hz => (hWu hz).1.self_of_nhds⟩

/-- **The identity principle for isomorphisms**: two isomorphisms of the structures agreeing near
one point of a preconnected set `Ω` of the regular part, inside both sources, agree on `Ω` (`G`
acting analytically, `N` Hausdorff). -/
theorem IsIso.eqOn_of_isPreconnected [IsAnalyticAction G X] [T2Space N]
    {Φ₁ Φ₂ : OpenPartialHomeomorph M N} (h₁ : A.IsIso B Φ₁) (h₂ : A.IsIso B Φ₂) {Ω : Set M}
    (hΩc : IsPreconnected Ω) (hΩs : Ω ⊆ Φ₁.source ∩ Φ₂.source)
    (hΩr : Ω ⊆ A.singᶜ) {x₀ : M} (hx₀ : x₀ ∈ Ω) (heq : Φ₁ =ᶠ[𝓝 x₀] Φ₂) :
    EqOn Φ₁ Φ₂ Ω := by
  set u : Set M := {z | Φ₁ =ᶠ[𝓝 z] Φ₂}
  have hu : IsOpen u := isOpen_setOf_eventually_nhds
  have hsub : Ω ⊆ u := by
    refine hΩc.subset_of_closure_inter_subset hu ⟨x₀, hx₀, heq⟩ ?_
    rintro z ⟨hzc, hzΩ⟩
    have hz1 := (hΩs hzΩ).1
    have hz2 := (hΩs hzΩ).2
    haveI : (𝓝[u] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
    have hz12 : Φ₁ z = Φ₂ z := by
      have t1 : Tendsto Φ₁ (𝓝[u] z) (𝓝 (Φ₁ z)) :=
        (Φ₁.continuousAt hz1).tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Tendsto Φ₁ (𝓝[u] z) (𝓝 (Φ₂ z)) := by
        refine ((Φ₂.continuousAt hz2).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        exact (eventually_nhdsWithin_of_forall fun y (hy : y ∈ u) => hy.self_of_nhds).mono
          fun y hy => hy.symm
      exact tendsto_nhds_unique t1 t2
    have hzr : z ∉ A.sing := hΩr hzΩ
    obtain ⟨e, he, hze⟩ := A.exists_chart hzr
    have hy₁ : Φ₁ z ∉ B.sing := fun h => hzr ((h₁.1 z hz1).1 h)
    obtain ⟨e', he', hze'⟩ := B.exists_chart hy₁
    have hze'₂ : Φ₂ z ∈ e'.source := hz12 ▸ hze'
    obtain ⟨g₁, hg₁⟩ := h₁.2 z hz1 hzr e he hze e' he' hze'
    obtain ⟨g₂, hg₂⟩ := h₂.2 z hz2 hzr e he hze e' he' hze'₂
    have hc₁ : ∀ᶠ y in 𝓝 z, Φ₁ y ∈ e'.source :=
      (Φ₁.continuousAt hz1).preimage_mem_nhds (e'.open_source.mem_nhds hze')
    have hc₂ : ∀ᶠ y in 𝓝 z, Φ₂ y ∈ e'.source :=
      (Φ₂.continuousAt hz2).preimage_mem_nhds (e'.open_source.mem_nhds hze'₂)
    have hZ : {y | e' (Φ₁ y) = g₁ • e y} ∩ {y | e' (Φ₂ y) = g₂ • e y} ∩
        ({y | Φ₁ y ∈ e'.source} ∩ {y | Φ₂ y ∈ e'.source}) ∩ e.source ∈ 𝓝 z :=
      inter_mem (inter_mem (inter_mem hg₁ hg₂) (inter_mem hc₁ hc₂)) (e.open_source.mem_nhds hze)
    obtain ⟨Z, hZsub, hZo, hzZ⟩ := mem_nhds_iff.1 hZ
    obtain ⟨y₀, hy₀Z, hy₀u⟩ := mem_closure_iff.1 hzc Z hZo hzZ
    have hg : g₁ = g₂ := by
      refine eq_of_eventually_eq_smul_chart (f := fun y => e' (Φ₁ y)) (hZsub hy₀Z).2 ?_ ?_
      · filter_upwards [hZo.mem_nhds hy₀Z] with y hy
        exact (hZsub hy).1.1.1
      · filter_upwards [hZo.mem_nhds hy₀Z, hy₀u] with y hy hy'
        rw [hy']
        exact (hZsub hy).1.1.2
    filter_upwards [hZo.mem_nhds hzZ] with y hyZ
    have hy := hZsub hyZ
    exact e'.injOn hy.1.2.1 hy.1.2.2 (by rw [hy.1.1.1, hy.1.1.2, hg])
  exact fun z hz => (hsub hz).self_of_nhds
/-- **The restriction of an isomorphism to an open set is one.** -/
theorem IsIso.restrOpen {Φ : OpenPartialHomeomorph M N} (hΦ : A.IsIso B Φ) {s : Set M}
    (hs : IsOpen s) : A.IsIso B (Φ.restrOpen s hs) :=
  ⟨fun x hx => hΦ.1 x hx.1, fun x hx hxs e he hxe e' he' hxe' => hΦ.2 x hx.1 hxs e he hxe e' he' hxe'⟩

/-- **A3, future, at a regular corresponding pair** (Sbierski's Lemma 3.8; lean-causal's
`germExt_future`; `colI_v1.tex` l.2716–2718, « it is an open subset, hence φ extends », regular
case). `G` acts analytically on a Hausdorff `X` (every κ: `isAnalyticAction_kGroup_kModel`). The
route (NOTES-3+1 N36 § 3 (b)): the piece `W` of `germ_exists_piece` in the chart sources at `p`
and `q`; `Ψ` reads on it as one `γ ∈ G`; `Φ := e'⁻¹ ∘ (γ • ·) ∘ e` with `Φ p = q` by
`germ_tendsto_of_corresponds`; `Φ = Ψ` on `O ∩ U` by the identity principle on the component of
`germ_exists_open_subset_connectedComponentIn`. -/
theorem germExt_regular_future [LocallyConnectedSpace M] [T2Space N] [T2Space X]
    [IsAnalyticAction G X] {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M}
    {V : Opens N} {ψ : M → N} {g : N → M} {Ψ : OpenPartialHomeomorph M N}
    (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C D U V ψ g) (hcvU : C.CausallyConvexIn (U : Set M) ⊤)
    (hcvV : D.CausallyConvexIn (V : Set N) ⊤) (hGD : D.GloballyHyperbolic) (hTD : D.Tarentin)
    (hSC : C.StronglyCausal) (harc : C.CausallyArcConnected) {p : M} {q : N}
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {T : Set N} (hTV : T ⊆ V) (hsep : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) (hp : p ∉ A.sing) (hq : q ∉ B.sing) :
    ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ Φ.source ⊆ A.singᶜ ∧ A.IsIso B Φ ∧
      Φ p = q ∧ EqOn Φ ψ (Φ.source ∩ U) := by
  obtain ⟨e, he, hpe⟩ := A.exists_chart hp
  obtain ⟨e', he', hqe'⟩ := B.exists_chart hq
  -- the piece below `p` (model-free, lean-causal)
  obtain ⟨a, haU, hap, W, hWo, hWc, hdiam, hWsub⟩ := Causal.CBG.germ_exists_piece hcorr hcvU
    hcvV hGD hTD hSC harc hZp hZq hPC hPD hclC hclD hTV hsep hc (e.open_source.mem_nhds hpe)
    (e'.open_source.mem_nhds hqe')
  have hWU : W ⊆ U := fun z hz => (hWsub hz).1.1.1
  have hWe : W ⊆ e.source := fun z hz => (hWsub hz).1.1.2
  have hWe' : MapsTo Ψ W e'.source := fun z hz => by
    rw [← hψ (hWU hz)]; exact (hWsub hz).1.2
  have hpcl : p ∈ closure W := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨y, hyp, hyt, hya⟩ := hZp _ (inter_mem ht
      (C.isOpen_Iplus.mem_nhds (show p ∈ C.Iplus ⊤ {a} by simpa using hap)))
    exact ⟨y, hyt, hdiam ⟨hya, hyp⟩⟩
  have hWne : W.Nonempty := by
    obtain ⟨y, -, hy⟩ := mem_closure_iff_nhds.1 hpcl univ univ_mem
    exact ⟨y, hy⟩
  haveI : (𝓝[W] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hpcl
  have hT : Tendsto ψ (𝓝[W] p) (𝓝 q) :=
    (Causal.CBG.germ_tendsto_of_corresponds hcorr hcvU hcvV hGD hTD hZp hZq hPC hPD hclC hclD
      hTV hsep hc).mono_left (nhdsWithin_mono _ fun z hz => ⟨hWU hz, (hWsub hz).2⟩)
  -- one element `γ` of `G` on the piece
  obtain ⟨γ, hγ⟩ := hΨ.exists_smul_eq_of_isPreconnected he he' hWc hWne
    (fun z hz => ⟨hUΨ (hWU hz), hWe hz⟩) hWe'
  have hep : γ • e p = e' q := by
    have h1 : Tendsto (fun z => γ • e z) (𝓝[W] p) (𝓝 (γ • e p)) :=
      ((continuous_const_smul γ).continuousAt.comp (e.continuousAt hpe)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => γ • e z) (𝓝[W] p) (𝓝 (e' q)) := by
      refine ((e'.continuousAt hqe').tendsto.comp hT).congr' ?_
      refine eventually_nhdsWithin_of_forall fun z hz => ?_
      simp only [comp_apply]
      rw [hψ (hWU hz)]
      exact hγ z hz
    exact tendsto_nhds_unique h1 h2
  set Φ₀ := chartSmul e e' γ with hΦ₀
  have hΦ₀I : A.IsIso B Φ₀ := isIso_chartSmul he he' γ
  have hpΦ₀ : p ∈ Φ₀.source := mem_chartSmul_source.2 ⟨hpe, hep ▸ e'.map_source hqe'⟩
  have hΦ₀p : Φ₀ p = q := by rw [hΦ₀, chartSmul_apply, hep, e'.left_inv hqe']
  have hΦ₀s : Φ₀.source ⊆ A.singᶜ := fun z hz =>
    notMem_sing_of_mem_chartSource A he (mem_chartSmul_source.1 hz).1
  have hWΦ₀ : ∀ z ∈ W, z ∈ Φ₀.source ∧ Φ₀ z = Ψ z := fun z hz => by
    have h := hγ z hz
    refine ⟨mem_chartSmul_source.2 ⟨hWe hz, h ▸ e'.map_source (hWe' hz)⟩, ?_⟩
    rw [hΦ₀, chartSmul_apply, ← h, e'.left_inv (hWe' hz)]
  -- the identity principle on the component of `Φ₀.source ∩ U` through a point of the piece
  obtain ⟨x₃, -, hax₃, hx₃p, O, hOo, hpO, hO⟩ :=
    Causal.CBG.germ_exists_open_subset_connectedComponentIn hSC harc hcvU hZp
      (Causal.CBG.mem_closure_of_corresponds hc) haU hap Φ₀.open_source hpΦ₀
  have hx₃W : x₃ ∈ W := hdiam ⟨by simpa using hax₃, by simpa using hx₃p⟩
  set Ω := connectedComponentIn (Φ₀.source ∩ (U : Set M)) x₃
  have hΩsub : Ω ⊆ Φ₀.source ∩ U := connectedComponentIn_subset _ _
  have hx₃Ω : x₃ ∈ Ω := mem_connectedComponentIn ⟨(hWΦ₀ x₃ hx₃W).1, hWU hx₃W⟩
  have hEq : EqOn Φ₀ Ψ Ω := hΦ₀I.eqOn_of_isPreconnected hΨ isPreconnected_connectedComponentIn
    (fun z hz => ⟨(hΩsub hz).1, hUΨ (hΩsub hz).2⟩) (fun z hz => hΦ₀s (hΩsub hz).1) hx₃Ω
    (Filter.mem_of_superset (hWo.mem_nhds hx₃W) fun z hz => (hWΦ₀ z hz).2)
  refine ⟨Φ₀.restrOpen O hOo, ⟨hpΦ₀, hpO⟩, fun z hz => hΦ₀s hz.1, hΦ₀I.restrOpen hOo, hΦ₀p, ?_⟩
  rintro y ⟨⟨-, hyO⟩, hyU⟩
  show Φ₀ y = ψ y
  rw [hψ hyU]
  exact hEq (hO y ⟨hyO, hyU⟩)
/-- **A3, past, at a regular corresponding pair**: `germExt_regular_future` for `C.dual`,
`D.dual` (as lean-causal's `germExt_past`). -/
theorem germExt_regular_past [LocallyConnectedSpace M] [T2Space N] [T2Space X]
    [IsAnalyticAction G X] {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M}
    {V : Opens N} {ψ : M → N} {g : N → M} {Ψ : OpenPartialHomeomorph M N}
    (hΨ : A.IsIso B Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C.dual D.dual U V ψ g)
    (hcvU : C.dual.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.dual.CausallyConvexIn (V : Set N) ⊤)
    (hGD : D.dual.GloballyHyperbolic) (hTD : D.dual.Tarentin) (hSC : C.dual.StronglyCausal)
    (harc : C.dual.CausallyArcConnected) {p : M} {q : N}
    (hZp : p ∈ C.dual.Zminus) (hZq : q ∈ D.dual.Zminus) (hPC : C.dual.PushUp)
    (hPD : D.dual.PushUp) (hclC : ∀ x, IsClosed (C.dual.Jplus ⊤ {x}))
    (hclD : ∀ y, IsClosed (D.dual.Jplus ⊤ {y})) {T : Set N} (hTV : T ⊆ V)
    (hsep : D.dual.Jplus ⊤ T ∈ 𝓝 q) (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (hp : p ∉ A.sing) (hq : q ∉ B.sing) :
    ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ Φ.source ⊆ A.singᶜ ∧ A.IsIso B Φ ∧
      Φ p = q ∧ EqOn Φ ψ (Φ.source ∩ U) :=
  germExt_regular_future hΨ hUΨ hψ hcorr hcvU hcvV hGD hTD hSC harc hZp hZq hPC hPD hclC hclD
    hTV hsep hc hp hq

/-! ## 3. From a common sub-extension's map: an isometric embedding of an open set -/

/-- **An isometric embedding of an open set `W` is an isomorphism defined on `W`** (κ-structures):
`f : W → N` with `(A.restrictOpens W).IsIsometricEmbedding B f` is `Ψ = f ∘ ι⁻¹`, an open partial
homeomorphism of source `W` with `A.IsIso B Ψ`. This is the hypothesis `hΨ`, `hUΨ` of
`germExt_regular_future` for the map of a common sub-extension (`ExtensionFor.IsCommonSub`). -/
theorem IsIsometricEmbedding.exists_isIso_restrictOpens {κ : ℝ} {A : SingularKStructure κ M}
    {B : SingularKStructure κ N} {W : Opens M} [hW : Nonempty W] {f : W → N}
    (hf : (A.restrictOpens W).IsIsometricEmbedding B f) :
    ∃ Ψ : OpenPartialHomeomorph M N, Ψ.source = W ∧ A.IsIso B Ψ ∧ ∀ x : W, Ψ x = f x := by
  obtain ⟨ψ', hs, rfl, hI⟩ := hf
  refine ⟨(W.openPartialHomeomorphSubtypeCoe hW).symm.trans ψ', ?_,
    (A.isIso_restrictOpens_incl W hW).symm.trans hI, fun x => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hs, preimage_univ,
      inter_univ, W.openPartialHomeomorphSubtypeCoe_target]
  · show ψ' ((W.openPartialHomeomorphSubtypeCoe hW).symm x) = ψ' x
    congr 1
    have hl := (W.openPartialHomeomorphSubtypeCoe hW).left_inv (x := x)
      (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rw [W.openPartialHomeomorphSubtypeCoe_coe] at hl
    exact hl

end SingularChartStructure

/-! ## 4. Instance -/

section Instance

local notation "𝕄" => Causal.Minkowski 2

/-- The past half-space `{t < 0}` of `ℝ^{1,2}`. -/
def germExtSheetHalf : Opens 𝕄 :=
  ⟨{x | x.1 < 0}, isOpen_lt continuous_fst continuous_const⟩

theorem zero_mem_closure_germExtSheetHalf : (0 : 𝕄) ∈ closure (germExtSheetHalf : Set 𝕄) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(-(ε / 2), 0), show -(ε / 2) < 0 by linarith, ?_⟩
  rw [Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, dist_self, Real.dist_eq, zero_sub, neg_neg]
  rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
  linarith

open SingularChartStructure in
/-- **Instance of every hypothesis of `germExt_regular_future`, and its conclusion**: κ = 0, the flat
sheet `sheetStructure` on both sides with its Causality `sheetCausality` (`= Causal.minkowski 2`),
`U = V = {t < 0}`, `ψ = g = id`, `Ψ` the identity, `T = {(−1, 0)}`, at the frontier point
`p = q = 0`. -/
theorem germExtRegular_sheet_instance :
    Causal.CBG.IsCorrPair sheetCausality sheetCausality germExtSheetHalf germExtSheetHalf id id ∧
    sheetCausality.CausallyConvexIn (germExtSheetHalf : Set 𝕄) ⊤ ∧
    sheetCausality.GloballyHyperbolic ∧ sheetCausality.Tarentin ∧
    sheetCausality.StronglyCausal ∧ sheetCausality.CausallyArcConnected ∧
    (0 : 𝕄) ∈ sheetCausality.Zminus ∧ sheetCausality.PushUp ∧
    (∀ x, IsClosed (sheetCausality.Jplus ⊤ {x})) ∧
    ({((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))} : Set 𝕄) ⊆ germExtSheetHalf ∧
    sheetCausality.Jplus ⊤ {((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))} ∈ 𝓝 (0 : 𝕄) ∧
    Causal.CBG.Corresponds (germExtSheetHalf : Set 𝕄) id 0 0 ∧
    (0 : 𝕄) ∈ frontier (germExtSheetHalf : Set 𝕄) ∧ (0 : 𝕄) ∉ sheetStructure.sing ∧
    sheetStructure.IsIso sheetStructure (OpenPartialHomeomorph.refl 𝕄) ∧
    ∃ Φ : OpenPartialHomeomorph 𝕄 𝕄, (0 : 𝕄) ∈ Φ.source ∧ Φ.source ⊆ sheetStructure.singᶜ ∧
      sheetStructure.IsIso sheetStructure Φ ∧ Φ 0 = 0 ∧
      EqOn Φ id (Φ.source ∩ germExtSheetHalf) := by
  have hcl := zero_mem_closure_germExtSheetHalf
  rw [sheetCausality_eq_minkowski]
  have hG := Causal.minkowski_globallyHyperbolic (n := 2)
  have hT := Causal.minkowski_tarentin (n := 2)
  have hcorr : Causal.CBG.IsCorrPair (Causal.minkowski 2) (Causal.minkowski 2) germExtSheetHalf
      germExtSheetHalf id id :=
    ⟨fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, continuousOn_id, continuousOn_id,
      fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩
  have hcv : (Causal.minkowski 2).CausallyConvexIn (germExtSheetHalf : Set 𝕄) ⊤ := by
    refine ⟨fun _ _ => trivial, fun x _ y hy w hw => ?_⟩
    have h2 := (Causal.Causality.mem_diamond.1 hw).2
    rw [Causal.minkowski_le_top_iff] at h2
    show w.1 < 0
    have hy' : y.1 < 0 := hy
    linarith [norm_nonneg (y.2 - w.2)]
  have hZ : (0 : 𝕄) ∈ (Causal.minkowski 2).Zminus := by rw [Causal.minkowski_Zminus]; trivial
  have hcl' : ∀ x, IsClosed ((Causal.minkowski 2).Jplus ⊤ {x}) :=
    fun x => hG.isClosed_Jplus_singleton hT x
  have hTV : ({((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))} : Set 𝕄) ⊆ germExtSheetHalf := by
    rintro _ rfl
    show (-1 : ℝ) < 0
    norm_num
  have hsep : (Causal.minkowski 2).Jplus ⊤ {((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))} ∈
      𝓝 (0 : 𝕄) := by
    refine Filter.mem_of_superset (((Causal.minkowski 2).isOpen_Iplus (U := ⊤)
      (A := {((-1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))})).mem_nhds ?_) fun y hy => ?_
    · rw [Causal.Precausality.mem_Iplus_singleton, Causal.minkowski_lt_top_iff]
      simp
    · exact Causal.Precausality.mem_Jplus_singleton.2 ((Causal.minkowski 2).le_of_lt
        (Causal.Precausality.mem_Iplus_singleton.1 hy))
  have hc : Causal.CBG.Corresponds (germExtSheetHalf : Set 𝕄) id 0 0 := by
    intro O hO O' hO'
    obtain ⟨x, hx, hxU⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem hO hO')
    exact ⟨x, hxU, hx.1, hx.2⟩
  have hfr : (0 : 𝕄) ∈ frontier (germExtSheetHalf : Set 𝕄) := by
    rw [frontier, germExtSheetHalf.isOpen.interior_eq]
    exact ⟨hcl, fun h => lt_irrefl (0 : ℝ) h⟩
  have hsing : (0 : 𝕄) ∉ sheetStructure.sing := fun h => h
  have hI := isIso_refl sheetStructure
  refine ⟨hcorr, hcv, hG, hT, Causal.minkowski_stronglyCausal, Causal.minkowski_causallyArcConnected,
    hZ, Causal.minkowski_pushUp, hcl', hTV, hsep, hc, hfr, hsing, hI, ?_⟩
  exact germExt_regular_future hI (fun _ _ => trivial) (fun _ _ => rfl) hcorr hcv hcv hG hT
    Causal.minkowski_stronglyCausal Causal.minkowski_causallyArcConnected hZ hZ
    Causal.minkowski_pushUp Causal.minkowski_pushUp hcl' hcl' hTV hsep hc hsing hsing

end Instance

end GX
