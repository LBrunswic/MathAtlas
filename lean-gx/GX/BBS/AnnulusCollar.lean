import GX.BBS.SurgeryExample
import GX.BBS.GerochRegular

/-!
# The isometry of the key lemma of the surgery extends across the light cone (BBS § 7.2)

Research target `T-bbs-s7-annulus-collar` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N68 § 5 (ii)); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042–3050); no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only.

> There is a cylindrical neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the
> interaction point $p_0$ in $e(\Sigma)$ such that $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to
> $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. (l.3046–3050)

`Σ` is a causally regular HS-sphere with elliptic singularities only, `T` its de Sitter region, `C₊`, `C₋` its circles of photons, `C₊` elliptic or central of angle `θ`: the hypotheses of `GX.AnnulusIso.iso_suspension` and of `GX.SurgeryKey.surgery_key`. The isometry of the key lemma is defined on the closed set `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))`. Here it is extended to a neighbourhood.

## Main declarations

* **(i) The closed annuli.** `iso_suspension_collar`: every isomorphism `φ : closure T ≃ₜ closure T'` as in `iso_suspension`, `T'` the de Sitter region of `𝔢(L_θ)`, is the restriction of an isomorphism of record `Θ` between open neighbourhoods of `closure T` in `Σ` and of `closure T'` in `𝔢(L_θ)`. No singular point is in the neighbourhoods, `Θ` sends the outside of `closure T` outside `closure T'`, and `ℍ²±`, `dS²`, `∂ℍ²±` to the same pieces.
  `exists_annulus_extension`: for any two such annuli on compact Hausdorff surfaces. `extension_unique`: two extensions agree near `closure T`.
* **(ii) The suspension.** `surgery_key_collar`, for every lifted structure of `Σ` and every point `p = (t₀, c)` of the line of `𝒫_θ`:
  (1) there are an open `N ⊇ closure T` of `Σ` and an embedding of record `Ψ` of `{p₀} ∪ e(N)` in `𝒫_θ`, `p₀ ↦ p`, which extends an embedding of the key lemma (`GX.SurgeryExample.IsKeyEmbedding`); off `p₀` it is an isomorphism of record from the open `e(N)` onto an open neighbourhood of `{|t − t₀| ≤ σ}` less `p`. The future of `p₀` goes to `{t − t₀ > σ}`, its past to `{t₀ − t > σ}` (`IsKeyCollar`, `exists_keyCollar`);
  (2) every `Φ` as in `GX.SurgeryExample.IsKeyEmbedding`, which has one clause more than `GX.SurgeryKey.surgery_key`, on the light cone, extends in this way off `p₀`, to a neighbourhood which is not said to be conical (`exists_extension_of_keyEmbedding`; the proof does not use that clause).
* **The tool.** `exists_extension`: for a singular `(G, X)`-structure with an analytical action, an isomorphism between two closed sets without singular point, the first in the closure of its interior, extends to neighbourhoods. `exists_homeo_of_germs`, `exists_glue_nhds`: its topological part.
* `exists_particle_embedding_sided`: `GX.SurgeryKey.exists_particle_embedding_at` with the future and the past of the vertex. `exists_cone_embedding`: the rescaled suspension of an isomorphism of open sets.
* **Instance** `instance_collar`: every `θ > 0`, three singular lines through `p₀`.

## The proof

Near `p ∈ closure T` the map `φ` is one element of `SO₀(1,2)` in charts, which is defined on a neighbourhood `U_p` in `Σ`: a local extension `ψ_p`. At a point `q ∈ closure T ∩ U_p` the germs of `ψ_p` and `ψ_q` are equal, since an element of the group is determined on any open set, and `T` has points near `q` (`eventuallyEq_of_isIso`).
So the germs agree along `closure T`, and this is enough to glue them on a neighbourhood: on a closed locally finite refinement the set where all the `ψ_p` defined at a point agree is a neighbourhood of `closure T`. That the discs `U_p ∩ U_q` are connected, or meet `T`, is not used. The inverses are glued in the same way; the two maps are inverse to each other near `closure T`, whence the injectivity.
For (ii), `GX.AnnulusIso.IsAnnulusIso.exists_radius`, applied to an open `N` with `closure N` in the domain of `Θ`, gives the factor `ρ`, and `[σ, r] ↦ [Θ σ, ρ(σ) r]` is the map. For (2) the tool is applied in `e(Σ) ∖ {p₀}`.

## Hypothesis checklist

| BBS, or the roadmap | here |
|---|---|
| « the hypotheses of `iso_suspension` » (l.2951–2954) | ✓ the same terms: `IsRegularSphere`, `GX.Thierry.RegularPicture`, `HasHolonomy`, elliptic or central of real angle `θ` |
| « an isomorphism […] between an open neighbourhood of `closure T` in `Σ` and one of `closure T′` in `𝔢(L)` which extends `φ` » | ✓ `iso_suspension_collar`, every `φ`, every `L` of cone angle `θ` over a point of `ℍ²₊` |
| « an open neighbourhood of `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` less `p₀`, near `p₀` » | ✓ `e(N)`, whole rays: stronger than near `p₀` |
| « isometric to one of `{|t| ≤ σ}` less `p` in `𝒫_θ` » | ✓ `IsIso`, for the structures of record (DEC-331, DEC-335) |
| « the extension agrees with the map of `surgery_key` » | ✓ (1) for one `Φ`, conically; (2) for every `Φ` |

## SCOPE (disclosed)

* **(a) The corollary l.3042–3050 is not proved**: no cylindrical neighbourhood, slice or spacetime `M` is here.
* **(b) `N` is not explicit**, and no width is given. In (2) nothing is said on the domain of `Θ` near `p₀`, nor on continuity at `p₀` outside `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))`. In (1) the form of `Ψ`, `[σ, r] ↦ j [Θ σ, ρ(σ) r]`, is in the proof only; it is stated for its two factors, `exists_cone_embedding` and `exists_particle_embedding_sided`.
* **(c) `I^±(p₀)`** are those of the curves of record of `e(Σ)` itself (DEC-331 (a)); `{|t − t₀| > σ}` is the future and past of `p` for the static causality of `𝒫_θ` (`GX.SurgeryKey.static_offFutures`), and for the curves of record of `𝒫_θ` by `GX.ParticleChart.future_particle`, not used here.
* **(d) « Isometric »** is in the charts: one element of `G₋₁`, or of `SO₀(1,2)`; no metric is written.
* **(e) The instance** has two lines of cone angle `θ` and one of angle `2π` (DEC-252 (d)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Part of the proof of `exists_particle_embedding_sided` is the one of `GX.SurgeryKey.exists_particle_embedding`.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.AnnulusIso GX.DeSitterSide GX.EndsProjective GX.SurgeryKey GX.SurgeryExample GX.SphHemiCone
open GX.AnnulusNormalForm (leafSign)

namespace GX.AnnulusCollar

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Gluing germs along a closed set -/

section Glue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace Y] in
/-- **Local maps with the same germs along a closed set `K` glue on a neighbourhood of `K`.** `X` is paracompact Hausdorff, `f p` is defined on the open `U p ∋ p`, and at every point `q ∈ K ∩ U p` the maps `f p` and `f q` have the same germ. Then one map `F` has, near every point of an open `N ⊇ K`, the germ of one of the `f p`.
No connectedness of the overlaps is used. -/
theorem exists_glue_nhds [T2Space X] [ParacompactSpace X] {K : Set X} (hK : IsClosed K) (hne : K.Nonempty) {U : K → Set X} {f : K → X → Y} (hU : ∀ p, IsOpen (U p)) (hp : ∀ p : K, (p : X) ∈ U p)
    (h : ∀ p q : K, (q : X) ∈ U p → f p =ᶠ[𝓝 (q : X)] f q) : ∃ N, IsOpen N ∧ K ⊆ N ∧ ∃ F : X → Y, ∀ x ∈ N, ∃ p, x ∈ U p ∧ F =ᶠ[𝓝 x] f p := by
  classical
  obtain ⟨p₀⟩ := hne.to_subtype
  obtain ⟨v, hv, hKv, hlf, hvU⟩ := precise_refinement_set hK U hU fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  obtain ⟨w, hKw, hw, hwv⟩ := exists_subset_iUnion_closure_subset hK hv (fun x _ => hlf.point_finite x) hKv
  let W : Set X := {x | (∃ i, x ∈ w i) ∧ ∀ i j, x ∈ closure (w i) → x ∈ closure (w j) → f i x = f j x}
  let F : X → Y := fun x => if hx : ∃ i, x ∈ closure (w i) then f hx.choose x else f p₀ x
  refine ⟨interior W, isOpen_interior, fun q hq => ?_, F, fun x hx => ?_⟩
  · rw [mem_interior_iff_mem_nhds]
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hKw hq)
    obtain ⟨V, hV, hfin⟩ := hlf q
    have key : ∀ i, ∀ᶠ y in 𝓝 q, y ∈ closure (w i) → f i y = f ⟨q, hq⟩ y := fun i => by
      by_cases hi : q ∈ closure (w i)
      · exact (h i ⟨q, hq⟩ (hvU i (hwv i hi))).mono fun y hy _ => hy
      · exact (isClosed_closure.isOpen_compl.mem_nhds hi : (closure (w i))ᶜ ∈ 𝓝 q) |> fun h' => mem_of_superset h' fun y hy hy' => absurd hy' hy
    have key' := (hfin.eventually_all (l := 𝓝 q) (p := fun i y => y ∈ closure (w i) → f i y = f ⟨q, hq⟩ y)).2 fun i _ => key i
    filter_upwards [hV, key', (hw i₀).mem_nhds hi₀] with y h1 h2 h3
    have h4 : ∀ i, y ∈ closure (w i) → f i y = f ⟨q, hq⟩ y := fun i hi => h2 i ⟨y, hwv i hi, h1⟩ hi
    exact ⟨⟨i₀, h3⟩, fun i j hi hj => (h4 i hi).trans (h4 j hj).symm⟩
  · obtain ⟨⟨i, hi⟩, -⟩ := interior_subset hx
    refine ⟨i, hvU i (hwv i (subset_closure hi)), ?_⟩
    filter_upwards [isOpen_interior.mem_nhds hx, (hw i).mem_nhds hi] with y h1 h2
    have h3 : ∃ i, y ∈ closure (w i) := ⟨i, subset_closure h2⟩
    show dite _ _ _ = _
    rw [dif_pos h3]
    exact (interior_subset h1).2 _ _ h3.choose_spec (subset_closure h2)

omit [TopologicalSpace Y] in
/-- The same for `K` closed in an open `O ⊆ X` which is a paracompact Hausdorff space. -/
theorem exists_glue_nhds_of_isOpen [T2Space X] {O : Set X} (hO : IsOpen O) [ParacompactSpace O] {K : Set X} (hKO : K ⊆ O) (hK : IsClosed ((↑) ⁻¹' K : Set O)) (hne : K.Nonempty) {U : K → Set X} {f : K → X → Y} (hU : ∀ p, IsOpen (U p))
    (hp : ∀ p : K, (p : X) ∈ U p) (h : ∀ p q : K, (q : X) ∈ U p → f p =ᶠ[𝓝 (q : X)] f q) : ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ O ∧ ∃ F : X → Y, ∀ x ∈ N, ∃ p, x ∈ U p ∧ F =ᶠ[𝓝 x] f p := by
  classical
  let c : ((↑) ⁻¹' K : Set O) → K := fun p => ⟨p, p.2⟩
  obtain ⟨k, hk⟩ := id hne
  obtain ⟨N, h1, h2, F, h3⟩ := exists_glue_nhds (Y := Y) hK ⟨⟨k, hKO hk⟩, hk⟩ (U := fun p => {x : O | (x : X) ∈ U (c p)}) (f := fun p x => f (c p) x) (fun p => (hU _).preimage continuous_subtype_val) (fun p => hp (c p))
    fun p q hq => (continuous_subtype_val : Continuous ((↑) : O → X)).continuousAt.eventually (h (c p) (c q) hq)
  refine ⟨(↑) '' N, hO.isOpenMap_subtype_val _ h1, fun x hx => ⟨⟨x, hKO hx⟩, h2 hx, rfl⟩, Subtype.coe_image_subset _ _, fun x => if hx : x ∈ O then F ⟨x, hx⟩ else f ⟨k, hk⟩ x, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, h4, h5⟩ := h3 x hx
  refine ⟨c p, h4, ?_⟩
  rw [EventuallyEq, ← map_nhds_subtype_coe_eq_nhds x.2 (hO.mem_nhds x.2), eventually_map]
  filter_upwards [h5] with y hy
  rw [dif_pos y.2]; exact hy

/-- **Local homeomorphisms with the same germs along `K` glue to one homeomorphism between open neighbourhoods of `K` and of its image**, if on `K` they are one homeomorphism `φ` of `K` onto `K'`. `K` and `K'` are closed in open sets `O`, `O'` which are paracompact Hausdorff spaces.
Injectivity: the inverses are glued along `K'`, and the two maps are inverse to each other near `K`. -/
theorem exists_homeo_of_germs [T2Space X] [T2Space Y] {O : Set X} (hO : IsOpen O) [ParacompactSpace O] {O' : Set Y} (hO' : IsOpen O') [ParacompactSpace O'] {K : Set X} (hKO : K ⊆ O) (hK : IsClosed ((↑) ⁻¹' K : Set O))
    {K' : Set Y} (hKO' : K' ⊆ O') (hK' : IsClosed ((↑) ⁻¹' K' : Set O')) (hne : K.Nonempty) (φ : K ≃ₜ K') {ψ : K → OpenPartialHomeomorph X Y} (hp : ∀ p : K, (p : X) ∈ (ψ p).source) (hφ : ∀ p : K, ψ p p = φ p)
    (h : ∀ p q : K, (q : X) ∈ (ψ p).source → ψ p =ᶠ[𝓝 (q : X)] ψ q) :
    ∃ Θ : OpenPartialHomeomorph X Y, K ⊆ Θ.source ∧ Θ.source ⊆ O ∧ Θ.target ⊆ O' ∧ (∀ p : K, Θ p = φ p) ∧ ∀ x ∈ Θ.source, ∃ p, x ∈ (ψ p).source ∧ Θ =ᶠ[𝓝 x] ψ p := by
  classical
  have hval : ∀ p q : K, (q : X) ∈ (ψ p).source → ψ p q = φ q := fun p q hq => ((h p q hq).self_of_nhds).trans (hφ q)
  obtain ⟨N, n1, n2, n3, F, hF⟩ := exists_glue_nhds_of_isOpen hO hKO hK hne (f := fun p => ψ p) (fun p => (ψ p).open_source) hp h
  -- the inverses
  have hV : ∀ p : K, ∃ V : Set Y, IsOpen V ∧ ∀ q : K, (φ q : Y) ∈ V ↔ (q : X) ∈ (ψ p).source := fun p => by
    obtain ⟨V, hV, hV'⟩ := isOpen_induced_iff.1 (φ.isOpenMap _ ((ψ p).open_source.preimage continuous_subtype_val : IsOpen ((↑) ⁻¹' (ψ p).source : Set K)))
    refine ⟨V, hV, fun q => ?_⟩
    have : φ q ∈ ((↑) ⁻¹' V : Set K') ↔ φ q ∈ φ '' ((↑) ⁻¹' (ψ p).source) := by rw [hV']
    rw [φ.injective.mem_set_image] at this; exact this
  choose V hVo hV using hV
  have hinv : ∀ p q : K, (q : X) ∈ (ψ p).source → (ψ p).symm =ᶠ[𝓝 (φ q : Y)] (ψ q).symm := fun p q hq => by
    have h1 : (φ q : Y) ∈ (ψ q).target := hφ q ▸ (ψ q).map_source (hp q)
    have h2 : (ψ q).symm (φ q : Y) = q := by rw [← hφ q]; exact (ψ q).left_inv (hp q)
    have h3 : ContinuousAt (ψ q).symm (φ q : Y) := (ψ q).symm.continuousAt h1
    have h4 : ∀ᶠ y in 𝓝 (φ q : Y), ψ p ((ψ q).symm y) = ψ q ((ψ q).symm y) := h3.eventually (h2.symm ▸ h p q hq)
    filter_upwards [h4, (ψ q).open_target.mem_nhds h1, h3.preimage_mem_nhds (h2.symm ▸ (ψ p).open_source.mem_nhds hq)] with y k1 k2 k3
    rw [(ψ q).right_inv k2] at k1
    have := (ψ p).left_inv k3
    rwa [k1] at this
  have hne' : K'.Nonempty := by obtain ⟨k, hk⟩ := hne; exact ⟨_, (φ ⟨k, hk⟩).2⟩
  have hpV : ∀ p' : K', (p' : Y) ∈ V (φ.symm p') ∩ (ψ (φ.symm p')).target := fun p' => by
    have h1 := hφ (φ.symm p')
    have h2 := (hV (φ.symm p') (φ.symm p')).2 (hp _)
    rw [φ.apply_symm_apply] at h1 h2
    exact ⟨h2, h1 ▸ (ψ _).map_source (hp _)⟩
  obtain ⟨N', n1', n2', n3', F', hF'⟩ := exists_glue_nhds_of_isOpen hO' hKO' hK' hne' (U := fun p' => V (φ.symm p') ∩ (ψ (φ.symm p')).target) (f := fun p' => (ψ (φ.symm p')).symm)
    (fun p' => (hVo _).inter (ψ _).open_target) hpV fun p' q' hq' => by
      have h1 : (φ (φ.symm q') : Y) ∈ V (φ.symm p') := by rw [φ.apply_symm_apply]; exact hq'.1
      have h2 := hinv _ _ ((hV _ _).1 h1)
      rwa [φ.apply_symm_apply] at h2
  -- near `K` the two maps are inverse to each other
  have hFK : ∀ q : K, F =ᶠ[𝓝 (q : X)] ψ q := fun q => by
    obtain ⟨p, h1, h2⟩ := hF q (n2 q.2)
    exact h2.trans (h p q h1)
  have hFK' : ∀ q : K, F' =ᶠ[𝓝 (φ q : Y)] (ψ q).symm := fun q => by
    obtain ⟨p', h1, h2⟩ := hF' (φ q) (n2' (φ q).2)
    exact h2.trans (hinv _ _ ((hV _ _).1 h1.1))
  let W : Set X := N ∩ interior {x | F x ∈ N' ∧ F' (F x) = x}
  have hW : IsOpen W := n1.inter isOpen_interior
  have hKW : K ⊆ W := fun x hx => by
    refine ⟨n2 hx, mem_interior_iff_mem_nhds.2 ?_⟩
    set q : K := ⟨x, hx⟩
    have h1 : F x = φ q := (hFK q).self_of_nhds.trans (hφ q)
    have h2 : ContinuousAt F x := ((ψ q).continuousAt (hp q)).congr (hFK q).symm
    have h3 : ∀ᶠ y in 𝓝 x, F' (F y) = (ψ q).symm (F y) := h2.eventually (h1.symm ▸ hFK' q)
    filter_upwards [h2.preimage_mem_nhds (n1'.mem_nhds (h1.symm ▸ n2' (φ q).2)), h3, hFK q, (ψ q).open_source.mem_nhds (hp q)] with y k1 k2 k3 k4
    exact ⟨k1, by rw [k2, k3]; exact (ψ q).left_inv k4⟩
  have hinj : InjOn F W := fun x hx y hy hxy => by
    rw [← (interior_subset hx.2).2, ← (interior_subset hy.2).2, hxy]
  haveI : Nonempty X := ⟨hne.some⟩
  have hloc : ∀ x ∈ W, ∃ p, x ∈ (ψ p).source ∧ F =ᶠ[𝓝 x] ψ p := fun x hx => hF x hx.1
  have hcont : ContinuousOn F W := fun x hx => by
    obtain ⟨p, h1, h2⟩ := hloc x hx
    exact (((ψ p).continuousAt h1).congr h2.symm).continuousWithinAt
  have hopen : IsOpenMap (W.restrict F) := IsOpenMap.of_nhds_le fun x => by
    obtain ⟨p, h1, h2⟩ := hloc x x.2
    have h3 : Filter.map (W.restrict F) (𝓝 x) = 𝓝 (F x) := by
      rw [show W.restrict F = F ∘ (↑) from rfl, ← Filter.map_map, map_nhds_subtype_coe_eq_nhds x.2 (hW.mem_nhds x.2), Filter.map_congr h2, (ψ p).map_nhds_eq h1, h2.self_of_nhds]
    exact h3.ge
  let Θ := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv F W) hcont hopen hW
  refine ⟨Θ, hKW, fun x hx => n3 hx.1, ?_, fun p => (hFK p).self_of_nhds.trans (hφ p), hloc⟩
  rintro _ ⟨x, hx, rfl⟩
  exact n3' (interior_subset hx.2).1

end Glue

/-! ## 2. The extension of an isomorphism of closed sets to a neighbourhood -/

section Extension

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularChartStructure G X M} {A' : SingularChartStructure G X N}

theorem notMem_sing {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {x : M} (hx : x ∈ e.source) : x ∉ A.sing := by
  have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
  rwa [A.support_eq] at this

omit [ContinuousConstSMul G X] in
/-- An element of an analytic group is determined by its action on a chart near a point of the closure of an open set, read on this open set only. -/
theorem eq_of_eventually_on [IsAnalyticAction G X] {e : OpenPartialHomeomorph M X} {p : M} (hp : p ∈ e.source) {T : Set M} (hT : IsOpen T) (hpT : p ∈ closure T) {g g' : G} (h : ∀ᶠ q in 𝓝 p, q ∈ T → g • e q = g' • e q) : g = g' := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (h.and (e.open_source.mem_nhds hp))
  obtain ⟨q, hqU, hqT⟩ := mem_closure_iff.1 hpT U hUo hpU
  refine eq_of_eqOn (e.isOpen_image_of_subset_source (hUo.inter hT) fun y hy => (hU y hy.1).2) ⟨_, q, ⟨hqU, hqT⟩, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact (hU y hy.1).1 hy.2

/-- **Uniqueness of the extension**: two isomorphisms of record that agree on an open set `T` near a point `p` of its closure have the same germ at `p`. -/
theorem eventuallyEq_of_isIso [IsAnalyticAction G X] {ψ ψ' : OpenPartialHomeomorph M N} (h : A.IsIso A' ψ) (h' : A.IsIso A' ψ') {p : M} (hp : p ∈ ψ.source) (hp' : p ∈ ψ'.source) (hps : p ∉ A.sing) (hpp : ψ p = ψ' p)
    {T : Set M} (hT : IsOpen T) (hpT : p ∈ closure T) (hψ : ∀ᶠ q in 𝓝 p, q ∈ T → ψ q = ψ' q) : ψ =ᶠ[𝓝 p] ψ' := by
  obtain ⟨e, he, hpe⟩ := A.exists_chart hps
  obtain ⟨e', he', hpe'⟩ := A'.exists_chart fun hs => hps ((h.1 p hp).1 hs)
  obtain ⟨g, hg⟩ := h.2 p hp hps e he hpe e' he' hpe'
  obtain ⟨g', hg'⟩ := h'.2 p hp' hps e he hpe e' he' (hpp ▸ hpe')
  obtain rfl : g = g' := eq_of_eventually_on hpe hT hpT (by
    filter_upwards [hg, hg', hψ] with q h1 h2 h3 hq
    rw [← h1, ← h2, h3 hq])
  filter_upwards [hg, hg', (ψ.continuousAt hp).preimage_mem_nhds (e'.open_source.mem_nhds hpe'), (ψ'.continuousAt hp').preimage_mem_nhds (e'.open_source.mem_nhds (hpp ▸ hpe'))] with q h1 h2 h3 h4
  exact e'.injOn h3 h4 (h1.trans h2.symm)

/-- An element of `G` read in two charts is an isomorphism of record. -/
theorem isIso_of_chart {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {e' : OpenPartialHomeomorph N X} (he' : e' ∈ A'.atlas) (g : G) : A.IsIso A' ((e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm) := by
  set ψ := (e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm with hψ
  have h1 : ∀ x ∈ ψ.source, x ∈ e.source ∧ g • e x ∈ e'.target := fun x hx => by
    rw [hψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at hx
    exact ⟨hx.1.1, hx.2⟩
  have h2 : ∀ x ∈ ψ.source, ψ x ∈ e'.source ∧ e' (ψ x) = g • e x := fun x hx => ⟨e'.map_target (h1 x hx).2, e'.right_inv (h1 x hx).2⟩
  refine ⟨fun x hx => iff_of_false (notMem_sing he' (h2 x hx).1) (notMem_sing he (h1 x hx).1), fun x hx _ c hc hxc c' hc' hxc' => ?_⟩
  obtain ⟨k, hk⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible c hc e he) hxc (h1 x hx).1
  obtain ⟨k', hk'⟩ := eventually_smul_eq_of_mem_gxGroupoid (A'.compatible e' he' c' hc') (h2 x hx).1 hxc'
  refine ⟨k' * g * k, ?_⟩
  filter_upwards [hk, (ψ.continuousAt hx).eventually hk', ψ.open_source.mem_nhds hx] with y h3 h4 h5
  rw [h4, (h2 y h5).2, h3, mul_smul, mul_smul]

/-- **An isomorphism between closed sets extends to neighbourhoods.** `K` is a set without singular point, with `K ⊆ closure (interior K)`, closed in an open `O` which is paracompact Hausdorff; the same for `K'`; `φ : K ≃ₜ K'` is, near each point of `K`, the restriction to `K` of one element of `G` in the charts.
Then `φ` is the restriction of an isomorphism of record `Θ` between open neighbourhoods of `K` and `K'`. -/
theorem exists_extension [IsAnalyticAction G X] [T2Space M] [T2Space N] {O : Set M} (hO : IsOpen O) [ParacompactSpace O] {O' : Set N} (hO' : IsOpen O') [ParacompactSpace O'] {K : Set M} (hKO : K ⊆ O) (hK : IsClosed ((↑) ⁻¹' K : Set O))
    {K' : Set N} (hKO' : K' ⊆ O') (hK' : IsClosed ((↑) ⁻¹' K' : Set O')) (hne : K.Nonempty) (hKi : K ⊆ closure (interior K)) (φ : K ≃ₜ K') (hs : ∀ p ∈ K, p ∉ A.sing) (hs' : ∀ p ∈ K', p ∉ A'.sing)
    (hread : ∀ p : K, ∀ e ∈ A.atlas, (p : M) ∈ e.source → ∀ e' ∈ A'.atlas, (φ p : N) ∈ e'.source → ∃ g : G, ∀ᶠ q in 𝓝 p, e' (φ q) = g • e q) :
    ∃ Θ : OpenPartialHomeomorph M N, K ⊆ Θ.source ∧ Θ.source ⊆ O ∧ Θ.target ⊆ O' ∧ (∀ p : K, Θ p = φ p) ∧ A.IsIso A' Θ ∧ ∀ x ∈ Θ.source, x ∉ A.sing := by
  have ex : ∀ p : K, ∃ ψ : OpenPartialHomeomorph M N, (p : M) ∈ ψ.source ∧ A.IsIso A' ψ ∧ (∀ x ∈ ψ.source, x ∉ A.sing) ∧ ∀ q : K, (q : M) ∈ ψ.source → ψ q = φ q := fun p => by
    obtain ⟨e, he, hpe⟩ := A.exists_chart (hs p p.2)
    obtain ⟨e', he', hpe'⟩ := A'.exists_chart (hs' (φ p) (φ p).2)
    obtain ⟨g, hg⟩ := hread p e he hpe e' he' hpe'
    have hc : ∀ᶠ q : K in 𝓝 p, (φ q : N) ∈ e'.source := (continuous_subtype_val.comp φ.continuous).continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hpe')
    have h1 := hg.and hc
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    obtain ⟨V, hV, hVo, hpV⟩ := eventually_nhds_iff.1 h1
    let ψ₀ := (e.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e'.symm
    have h2 : A.IsIso A' ψ₀ := isIso_of_chart he he' g
    have h3 : (p : M) ∈ ψ₀.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hpe, trivial⟩, ?_⟩
      show g • e p ∈ e'.target
      rw [← hg.self_of_nhds]; exact e'.map_source hpe'
    refine ⟨ψ₀.restrOpen V hVo, ⟨h3, hpV⟩, ⟨fun x hx => h2.1 x hx.1, fun x hx => h2.2 x hx.1⟩, fun x hx => ?_, fun q hq => ?_⟩
    · have := hx.1
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source] at this
      exact notMem_sing he this.1.1
    · obtain ⟨h4, h5⟩ := hV q hq.2 q rfl
      show e'.symm (g • e q) = φ q
      rw [← h4]; exact e'.left_inv h5
  choose ψ h1 h2 h3 h4 using ex
  obtain ⟨Θ, k1, k2, k3, k4, k5⟩ := exists_homeo_of_germs hO hO' hKO hK hKO' hK' hne φ h1 (fun p => h4 p p (h1 p)) fun p q hq => by
    refine eventuallyEq_of_isIso (h2 p) (h2 q) hq (h1 q) (hs q q.2) ((h4 p q hq).trans (h4 q q (h1 q)).symm) isOpen_interior (hKi q.2) ?_
    filter_upwards [(ψ p).open_source.mem_nhds hq, (ψ q).open_source.mem_nhds (h1 q)] with y l1 l2 l3
    rw [h4 p ⟨y, interior_subset l3⟩ l1, h4 q ⟨y, interior_subset l3⟩ l2]
  refine ⟨Θ, k1, k2, k3, k4, ⟨fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨p, l1, l2⟩ := k5 x hx
    rw [l2.self_of_nhds]; exact (h2 p).1 x l1
  · obtain ⟨p, l1, l2⟩ := k5 x hx
    rw [l2.self_of_nhds] at hxe'
    obtain ⟨g, hg⟩ := (h2 p).2 x l1 hxs e he hxe e' he' hxe'
    refine ⟨g, ?_⟩
    filter_upwards [hg, l2] with y l3 l4
    rw [l4]; exact l3
  · obtain ⟨p, l1, -⟩ := k5 x hx
    exact h3 p x l1

end Extension

/-! ## 3. The extension of the isometry of closed annuli -/

section Annulus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {A : SingularHSStructure M} {A' : SingularHSStructure M'} {T Z Z₁ : Set M} {T' Z' Z₁' : Set M'}

theorem paracompactSpace_univ (X : Type*) [TopologicalSpace X] [ParacompactSpace X] : ParacompactSpace (univ : Set X) := (Homeomorph.Set.univ X).isClosedEmbedding.paracompactSpace

/-- An isomorphism of record matches the pieces `ℍ²±`, `dS²`, `∂ℍ²±` of the regular part. -/
theorem mem_regPiece_iff_of_isIso {Θ : OpenPartialHomeomorph M M'} (h : A.IsIso A' Θ) {x : M} (hx : x ∈ Θ.source) (P : HSPiece) : Θ x ∈ A'.regPiece P ↔ x ∈ A.regPiece P := by
  by_cases hs : x ∈ A.sing
  · exact iff_of_false (fun h1 => A'.regPiece_subset_compl_sing _ h1 ((h.1 x hx).2 hs)) fun h1 => A.regPiece_subset_compl_sing _ h1 hs
  · obtain ⟨e, he, hxe⟩ := A.exists_chart hs
    obtain ⟨e', he', hxe'⟩ := A'.exists_chart fun h1 => hs ((h.1 x hx).1 h1)
    obtain ⟨g, hg⟩ := h.2 x hx hs e he hxe e' he' hxe'
    rw [SingularHSStructure.mem_regPiece_iff_region he' hxe', SingularHSStructure.mem_regPiece_iff_region he hxe, ← HS.mem_piece_iff_region, ← HS.mem_piece_iff_region, hg.self_of_nhds, HS.smul_mem_piece_iff]

/-- **(i) An isomorphism of closed annuli extends across the circles of photons.** `φ : closure T ≃ₜ closure T'` as in `GX.AnnulusIso.IsAnnulusIso`, `T` open and not empty, no singular point in the two closures, on compact Hausdorff surfaces. Then there is an isomorphism of record `Θ` of an open neighbourhood of `closure T` onto an open neighbourhood of `closure T'`, equal to `φ` on `closure T`.
No singular point is in the two neighbourhoods; outside `closure T` the values are outside `closure T'`; the pieces `ℍ²±`, `dS²`, `∂ℍ²±` correspond. -/
theorem exists_annulus_extension [T2Space M] [CompactSpace M] [T2Space M'] [CompactSpace M'] {φ : closure T ≃ₜ closure T'} (h : IsAnnulusIso A A' T Z Z₁ T' Z' Z₁' φ) (hT : IsOpen T) (hne : T.Nonempty) (hs : closure T ∩ A.sing = ∅) (hs' : closure T' ∩ A'.sing = ∅) :
    ∃ Θ : OpenPartialHomeomorph M M', closure T ⊆ Θ.source ∧ closure T' ⊆ Θ.target ∧ (∀ p : closure T, Θ p = φ p) ∧ A.IsIso A' Θ ∧ (∀ x ∈ Θ.source, x ∉ A.sing) ∧ (∀ y ∈ Θ.target, y ∉ A'.sing) ∧
      (∀ x ∈ Θ.source, Θ x ∈ closure T' ↔ x ∈ closure T) ∧ ∀ x ∈ Θ.source, ∀ P, Θ x ∈ A'.regPiece P ↔ x ∈ A.regPiece P := by
  haveI := paracompactSpace_univ M
  haveI := paracompactSpace_univ M'
  obtain ⟨Θ, h1, -, -, h2, h3, h4⟩ := exists_extension (A := A.toChart) (A' := A'.toChart) isOpen_univ isOpen_univ (subset_univ _) (isClosed_closure.preimage continuous_subtype_val) (subset_univ _) (isClosed_closure.preimage continuous_subtype_val)
    hne.closure (closure_mono (interior_maximal subset_closure hT)) φ (fun p hp h1 => (hs ▸ (⟨hp, h1⟩ : p ∈ closure T ∩ A.sing) : p ∈ (∅ : Set M))) (fun p hp h1 => (hs' ▸ (⟨hp, h1⟩ : p ∈ closure T' ∩ A'.sing) : p ∈ (∅ : Set M'))) h.reads
  have h3 : A.IsIso A' Θ := h3
  have h5 : ∀ y (hy : y ∈ closure T'), Θ (φ.symm ⟨y, hy⟩) = y := fun y hy => by rw [h2, φ.apply_symm_apply]
  refine ⟨Θ, h1, fun y hy => ?_, h2, h3, h4, fun y hy hys => ?_, fun x hx => ⟨fun hy => ?_, fun hx' => ?_⟩, fun x hx P => mem_regPiece_iff_of_isIso h3 hx P⟩
  · rw [← h5 y hy]; exact Θ.map_source (h1 (φ.symm _).2)
  · refine h4 _ (Θ.map_target hy) ((h3.1 _ (Θ.map_target hy)).1 ?_)
    rwa [Θ.right_inv hy]
  · rw [← Θ.injOn (h1 (φ.symm ⟨_, hy⟩).2) hx (h5 _ hy)]; exact (φ.symm _).2
  · rw [h2 ⟨x, hx'⟩]; exact (φ _).2

/-- **The extension is unique near `closure T`.** -/
theorem extension_unique {φ : closure T ≃ₜ closure T'} (hT : IsOpen T) (hs : closure T ∩ A.sing = ∅) {Θ Θ' : OpenPartialHomeomorph M M'} (h : closure T ⊆ Θ.source) (h' : closure T ⊆ Θ'.source) (hφ : ∀ p : closure T, Θ p = φ p) (hφ' : ∀ p : closure T, Θ' p = φ p)
    (hi : A.IsIso A' Θ) (hi' : A.IsIso A' Θ') : ∃ U, IsOpen U ∧ closure T ⊆ U ∧ EqOn Θ Θ' U := by
  have key : ∀ p ∈ closure T, Θ =ᶠ[𝓝 p] Θ' := fun p hp => eventuallyEq_of_isIso (A := A.toChart) (A' := A'.toChart) hi hi' (h hp) (h' hp) (fun h1 => (hs ▸ (⟨hp, h1⟩ : p ∈ closure T ∩ A.sing) : p ∈ (∅ : Set M)))
    ((hφ ⟨p, hp⟩).trans (hφ' ⟨p, hp⟩).symm) hT hp (Eventually.of_forall fun q hq => (hφ ⟨q, subset_closure hq⟩).trans (hφ' ⟨q, subset_closure hq⟩).symm)
  exact ⟨interior {x | Θ x = Θ' x}, isOpen_interior, fun p hp => mem_interior_iff_mem_nhds.2 (key p hp), fun x hx => (interior_subset hx : x ∈ {x | Θ x = Θ' x})⟩

universe u

/-- **(i) for the lemma**, under the hypotheses of `GX.AnnulusIso.iso_suspension`: every isomorphism `φ` of closed annuli given there extends to an isomorphism of record between open neighbourhoods of `closure T` in `Σ` and of `closure T'` in `𝔢(L_θ)`. -/
theorem iso_suspension_collar {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Hm Hp Cm Cp : Set M} {θ : ℝ} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) {f : GTilde} (hf : HasHolonomy A Cp f)
    (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) :
    ∃ T' Hm' Hp' Cm' Cp' : Set (BiSusp L), Thierry.RegularPicture Δ.suspStructure T' Hm' Hp' Cm' Cp' ∧ (∃ φ : closure T ≃ₜ closure T', IsAnnulusIso A Δ.suspStructure T Cp Cm T' Cp' Cm' φ) ∧
      ∀ φ : closure T ≃ₜ closure T', IsAnnulusIso A Δ.suspStructure T Cp Cm T' Cp' Cm' φ →
        ∃ Θ : OpenPartialHomeomorph M (BiSusp L), closure T ⊆ Θ.source ∧ closure T' ⊆ Θ.target ∧ (∀ p : closure T, Θ p = φ p) ∧ A.IsIso Δ.suspStructure Θ ∧ (∀ x ∈ Θ.source, x ∉ A.sing) ∧ (∀ y ∈ Θ.target, y ∉ Δ.suspStructure.sing) ∧
          (∀ x ∈ Θ.source, Θ x ∈ closure T' ↔ x ∈ closure T) ∧ ∀ x ∈ Θ.source, ∀ P, Θ x ∈ Δ.suspStructure.regPiece P ↔ x ∈ A.regPiece P := by
  obtain ⟨-, hs, -, h⟩ := iso_suspension hA hP hf he hθ
  obtain ⟨T', Hm', Hp', Cm', Cp', φ, hP', hs', hφ⟩ := h L C Δ hp hC
  have hA' := isRegularSphere_susp Δ hp
  haveI := hA.surface.1.t2Space
  haveI := hA'.surface.1.t2Space
  haveI : CompactSpace M := hA.sphere.some.symm.compactSpace
  haveI : CompactSpace (BiSusp L) := hA'.sphere.some.symm.compactSpace
  have H := (hA.annulus hP).1
  have hne : T.Nonempty := by obtain ⟨p, hp, rfl⟩ := H.region; exact ⟨p, mem_connectedComponentIn hp⟩
  exact ⟨T', Hm', Hp', Cm', Cp', hP', ⟨φ, hφ⟩, fun φ hφ => exists_annulus_extension hφ (hA.surface.isOpen_of_mem_dsRegions H.region) hne hs hs'⟩

end Annulus

/-! ## 4. The suspension of the extension -/

section Cone

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}

/-- **The rescaled suspension of an isomorphism of record between open sets**, on a smaller open neighbourhood `N` of a closed `K`: `[σ, r] ↦ [Θ σ, ρ(σ) r]`, `ρ` continuous between two positive constants, is an embedding of `{x} ∪ e(N)` onto `{x'} ∪ e(Θ N)`, up to the vertex, every `κ`. The surfaces are compact and Hausdorff, and `Θ.source` has no singular point. -/
theorem exists_cone_embedding [T2Space S] [CompactSpace S] [T2Space S'] (κ : ℝ) {Θ : OpenPartialHomeomorph S S'} (hΘ : B.toSingular.IsIso B'.toSingular Θ) (hs : ∀ y ∈ Θ.source, y ∉ B.sing) {K : Set S} (hK : IsClosed K) (hne : K.Nonempty) (hKΘ : K ⊆ Θ.source)
    {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) {x' : Susp S'} (hx' : x' ∈ (Susp.O : Set (Susp S'))) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ N ⊆ Θ.source ∧ ∃ (ρ : N → ℝ≥0) (m m' : ℝ≥0), Continuous ρ ∧ 0 < m ∧ (∀ p, m ≤ ρ p ∧ ρ p ≤ m') ∧ ∃ Φ : (insert x (suspCone N) : Set (Susp S)) → Susp S', IsEmbeddingOn (B.kSuspStructure κ) (insert x (suspCone N)) (B'.kSuspStructure κ) Φ ∧
      range Φ = insert x' (suspCone (Θ '' N)) ∧ Φ ⟨x, mem_insert _ _⟩ = x' ∧ ∀ (q : N) (r : ℝ≥0) (z : (insert x (suspCone N) : Set (Susp S))), (z : Susp S) = Susp.mk ((q : S), r) → Φ z = Susp.mk (Θ q, ρ q * r) := by
  obtain ⟨N, hN, hKN, hNΘ⟩ := normal_exists_closure_subset hK Θ.open_source hKΘ
  have hc : IsCompact (closure N) := isClosed_closure.isCompact
  have hcl : Θ '' closure N = closure (Θ '' N) := by
    refine Subset.antisymm (Θ.continuousOn.mono hNΘ).image_closure (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn (Θ.continuousOn.mono hNΘ)).isClosed)
  let φ : closure N ≃ₜ closure (Θ '' N) := Θ.homeomorphOfImageSubsetSource hNΘ hcl
  have hφ : ∀ p : closure N, (φ p : S') = Θ p := fun _ => rfl
  have hiso : IsAnnulusIso B.toSingular B'.toSingular N ∅ ∅ (Θ '' N) ∅ ∅ φ := by
    refine ⟨fun p => ?_, fun _ => Iff.rfl, fun _ => Iff.rfl, fun p e he hpe e' he' hpe' => ?_⟩
    · rw [hφ]
      exact ⟨fun ⟨q, hq, hqp⟩ => Θ.injOn (hNΘ (subset_closure hq)) (hNΘ p.2) hqp ▸ hq, fun h => ⟨_, h, rfl⟩⟩
    · obtain ⟨g, hg⟩ := hΘ.2 p (hNΘ p.2) (hs _ (hNΘ p.2)) e he hpe e' he' hpe'
      exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  obtain ⟨ρ, m, m', h1, h2, h3, h4⟩ := hiso.exists_radius (B := B) (B' := B') rfl rfl hN hc (eq_empty_of_forall_notMem fun y hy => hs y (hNΘ hy.1) hy.2) (eq_empty_of_forall_notMem fun y hy => by
    rw [← hcl] at hy
    obtain ⟨⟨q, hq, rfl⟩, hy⟩ := hy
    exact hs q (hNΘ hq) ((hΘ.1 q (hNΘ hq)).1 hy))
  let i : N → closure N := inclusion subset_closure
  have hi : Continuous i := continuous_inclusion subset_closure
  let φ₁ : N ≃ₜ (Θ '' N : Set S') := Θ.homeomorphOfImageSubsetSource (subset_closure.trans hNΘ) rfl
  have hφ₁ : ∀ p : N, (φ₁ p : S') = Θ p := fun _ => rfl
  have hNe : N.Nonempty := hne.mono hKN
  obtain ⟨Φ, k1, k2⟩ := exists_partial_susp hNe (hNe.image Θ) φ₁ (ρ := ρ ∘ i) (h1.comp hi) h2 (fun p => (h3 _).1) (fun p => (h3 _).2) hx hx'
  have k3 := partial_susp_reads κ (B := B) (B' := B') φ₁ (ρ := ρ ∘ i) hx (fun p a ha hpa c hc hpc => by
    obtain ⟨g, hg⟩ := h4 (i p) a ha hpa c hc hpc
    exact ⟨g, hi.continuousAt.eventually hg⟩) Φ k2
  have hs1 : N ∩ B.toSingular.sing = ∅ := eq_empty_of_forall_notMem fun y hy => hs y (hNΘ (subset_closure hy.1)) hy.2
  have hs2 : (Θ '' N) ∩ B'.toSingular.sing = ∅ := eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨⟨q, hq, rfl⟩, hy⟩ := hy
    exact hs q (hNΘ (subset_closure hq)) ((hΘ.1 q (hNΘ (subset_closure hq))).1 hy)
  refine ⟨N, hN, hKN, subset_closure.trans hNΘ, ρ ∘ i, m, m', h1.comp hi, h2, fun p => h3 _, fun z => Φ z, ⟨IsEmbedding.subtypeVal.comp Φ.isEmbedding, fun z => ?_, k3⟩, ?_, k1, k2⟩
  · by_cases hz : (z : Susp S) = x
    · obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
      exact iff_of_true (Or.inl (k1.symm ▸ hx')) (Or.inl hx)
    · have h5 : (Φ z : Susp S') ≠ x' := fun h => hz (congrArg Subtype.val (Φ.injective (Subtype.ext (h.trans k1.symm) : Φ z = Φ ⟨x, mem_insert _ _⟩)))
      exact iff_of_false (notMem_sing_of_mem_suspCone _ hs2 _ ((Φ z).2.resolve_left h5)) (notMem_sing_of_mem_suspCone _ hs1 _ (z.2.resolve_left hz))
  · rw [show (fun z => (Φ z : Susp S')) = Subtype.val ∘ Φ from rfl, range_comp, Φ.range_coe, image_univ, Subtype.range_coe]

end Cone

/-! ## 5. The embedding of `e(Σ_θ)` in `𝒫_θ`, with the future and the past -/

section Sides

open AdSCover

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The static time of the point of `ũAdS₃` over a vector has the sign of its time coordinate. -/
theorem angle_sign (u : 𝕄) : (0 < (adsConeLift 1 u).angle ↔ 0 < u.1) ∧ ((adsConeLift 1 u).angle < 0 ↔ u.1 < 0) := by
  have hmem := adsConeLift_mem (η := 1) (Or.inl rfl) u
  have ht1 : |(adsConeLift 1 u).angle| < Real.pi := by have := hmem.1; rwa [Real.arccos_one, sub_zero] at this
  have hcov := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) u
  rw [one_smul] at hcov
  have hr := adsRad_pos (adsConeLift 1 u).space
  have hm := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have h2 : adsRad (adsConeLift 1 u).space * Real.sin (adsConeLift 1 u).angle = kStrM (-1 * Causal.Flat.minkQ u) * u.1 := congrArg (fun q : KAmb 2 => q.2.1) hcov
  rw [abs_lt] at ht1
  have p1 : 0 < (adsConeLift 1 u).angle → 0 < u.1 := fun h => by
    have := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi h ht1.2)
    rw [h2] at this; exact (mul_pos_iff_of_pos_left hm).1 this
  have p2 : (adsConeLift 1 u).angle < 0 → u.1 < 0 := fun h => by
    have := mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt h ht1.1)
    rw [h2] at this; rwa [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hm, neg_pos] at this
  have p3 : (adsConeLift 1 u).angle = 0 → u.1 = 0 := fun h => by
    rw [h, Real.sin_zero, mul_zero] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left hm.ne'
  rcases lt_trichotomy (adsConeLift 1 u).angle 0 with h | h | h
  · have := p2 h; constructor <;> constructor <;> intro <;> linarith
  · have := p3 h; constructor <;> constructor <;> intro <;> linarith
  · have := p1 h; constructor <;> constructor <;> intro <;> linarith

/-- A ray is in `ℍ²±` if and only if its vectors are time-like, of time coordinate of this sign. -/
theorem rayNormalize_mem_hypPiece_iff (b : Bool) (σ₀ : HS 2) {w : 𝕄} (hw : w ≠ 0) : rayNormalize σ₀ w ∈ HS.piece 2 (hypPiece b) ↔ Causal.Flat.minkQ w < 0 ∧ 0 < leafSign b * w.1 := by
  have hn : 0 < ‖w‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
  have hQ : Causal.Flat.minkQ (‖w‖⁻¹ • w) < 0 ↔ Causal.Flat.minkQ w < 0 := by
    rw [Causal.Flat.minkQ_smul]; rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (pow_pos hn 2), neg_pos]
  cases b
  · show (0 < (-((rayNormalize σ₀ w : HS 2) : 𝕄)).1 ∧ Causal.Flat.minkQ (-((rayNormalize σ₀ w : HS 2) : 𝕄)) < 0) ↔ _
    rw [Causal.Flat.minkQ_neg, coe_rayNormalize _ hw, hQ, and_comm]
    refine and_congr Iff.rfl ?_
    show 0 < -(‖w‖⁻¹ * w.1) ↔ 0 < (-1 : ℝ) * w.1
    rw [← mul_neg, mul_pos_iff_of_pos_left hn, neg_one_mul]
  · show (0 < (((rayNormalize σ₀ w : HS 2) : 𝕄)).1 ∧ Causal.Flat.minkQ (((rayNormalize σ₀ w : HS 2) : 𝕄)) < 0) ↔ _
    rw [coe_rayNormalize _ hw, hQ, and_comm]
    refine and_congr Iff.rfl ?_
    show 0 < ‖w‖⁻¹ * w.1 ↔ 0 < (1 : ℝ) * w.1
    rw [mul_pos_iff_of_pos_left hn, one_mul]

/-- **The two hyperbolic parts of `𝔢(L)`** are the points over a vector of `ℍ²₊`, respectively of `ℍ²₋`. -/
theorem mem_hypPart_iff_arcPt (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (b : Bool) (s : ℝ) (τ : Icc (0 : ℝ) Real.pi) :
    BiSusp.mk (Δ.E s) τ ∈ Δ.suspStructure.hypPart b ↔ arcPt C.pt (Δ.vlift s) τ ∈ HS.piece 2 (hypPiece b) := by
  haveI := C.nonempty
  have hd := Δ.suspStructure.disjoint_hypPart
  by_cases hy : BiSusp.mk (Δ.E s) τ ∈ BiSusp.poles L
  · have hN : BiSusp.north L ∈ Δ.suspStructure.hypPart true := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
    have hS : BiSusp.south L ∈ Δ.suspStructure.hypPart false := Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hp⟩
    have hp1 : 0 < (C.pt : 𝕄).1 ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hp
    have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) τ
    show _ ↔ rayNormalize C.pt _ ∈ _
    rw [rayNormalize_mem_hypPiece_iff b C.pt hne]
    have h1 : (τ : ℝ) = 0 ∨ (τ : ℝ) = Real.pi := by have := hy; simpa [BiSusp.poles, BiSusp.ht_mk] using this
    have hN' : (τ : ℝ) = 0 → BiSusp.mk (Δ.E s) τ = BiSusp.north L := fun h => by
      rw [BiSusp.north, BiSusp.mk_eq_mk]; exact Or.inr (Or.inl ⟨h, rfl⟩)
    have hS' : (τ : ℝ) = Real.pi → BiSusp.mk (Δ.E s) τ = BiSusp.south L := fun h => by
      rw [BiSusp.south, BiSusp.mk_eq_mk]; exact Or.inr (Or.inr ⟨h, rfl⟩)
    rcases h1 with h | h
    · rw [hN' h, h]
      have h2 : arcVec C.pt (Δ.vlift s) 0 = (C.pt : 𝕄) := by simp [arcVec]
      rw [h2]
      cases b
      · exact iff_of_false (Set.disjoint_left.1 hd hN) fun h3 => by
          have : 0 < (-1 : ℝ) * (C.pt : 𝕄).1 := h3.2
          linarith [hp1.1]
      · exact iff_of_true hN ⟨hp1.2, by show 0 < (1 : ℝ) * (C.pt : 𝕄).1; linarith [hp1.1]⟩
    · rw [hS' h, h]
      have h2 : arcVec C.pt (Δ.vlift s) Real.pi = -(C.pt : 𝕄) := by simp [arcVec]
      rw [h2, Causal.Flat.minkQ_neg]
      cases b
      · exact iff_of_true hS ⟨hp1.2, by show 0 < (-1 : ℝ) * -(C.pt : 𝕄).1; linarith [hp1.1]⟩
      · exact iff_of_false (Set.disjoint_right.1 hd hS) fun h3 => by
          have : 0 < (1 : ℝ) * -(C.pt : 𝕄).1 := h3.2
          linarith [hp1.1]
  · obtain ⟨e, he, hye⟩ := Δ.suspStructure.exists_chart (x := BiSusp.mk (Δ.E s) τ) hy
    have h0 := BiSusp.notMem_poles_iff.1 hy
    rw [BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s) continuous_const (τ := fun _ => τ) h0.1 h0.2 hye
    rw [← HS.smul_mem_piece_iff (g : Causal.Flat.lorentz 2), ← hg.self_of_nhds]
    exact ⟨fun h => (Δ.suspStructure.mem_regPiece_iff.1 (h.resolve_right fun h' => hy (Δ.suspStructure.singPiece_subset_sing _ h'))).2 e he hye, fun h => Or.inl ⟨e, he, hye, h⟩⟩

/-- **`e(Σ_θ)` is an open neighbourhood of `p = (t₀, c)` in `𝒫_θ`**, as in `GX.SurgeryKey.exists_particle_embedding_at`, with one more clause: the future of the vertex goes to `{t - t₀ > σ}` and its past to `{t₀ - t > σ}`. -/
theorem exists_particle_embedding_sided {θ : ℝ} [Fact (0 < θ)] (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) (hC : C.coneAngle = θ) (t₀ : ℝ) :
    ∃ j : Susp (BiSusp L) → ParticleSpace θ, (Δ.liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧ (∀ x ∈ (Susp.O : Set (Susp (BiSusp L))), j x = (t₀, apex)) ∧
      range j = {w | |w.1 - t₀| < Real.pi ∧ -1 < Real.cos (w.1 - t₀) / Real.cos (rad w.2)} ∧
      ∀ b z, z ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ rad (j z).2 < leafSign b * ((j z).1 - t₀) := by
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece (b := true) hp)
  obtain ⟨Φ, c, hc, hΦ, hΦ1, hΦi, -, hcone⟩ := Δ.exists_angle F
  have hcθ : θ = |c| := hC.symm.trans hcone
  obtain ⟨j, h1, h2, h3⟩ := exists_openEmbedding Δ F hΦ hΦ1 hΦi hcθ Fact.out hc
  have hv : ∀ q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0, q.2 = 0 → j (Δ.suspPt q) = (0, apex) := fun q hq => by
    have h4 : frameVec Δ F q = 0 := by
      have : Δ.suspDev q = 0 := by simp [GammaLinkCircle.DevData.suspDev, hq]
      rw [frameVec, this]; exact map_zero _
    have h5 : (0 : ℝ) ≤ Causal.Flat.minkQ (0 : 𝕄) := by simp [Causal.Flat.minkQ]
    have h6 : rayDist Δ F q = 0 := (rayDist_eq_zero_iff Δ F q).2 (by rw [hq]; simp)
    rw [← abs_angle_le_iff, ← h4] at h5
    change _ ≤ rayDist Δ F q at h5
    rw [h6] at h5
    rw [h3]
    exact Prod.ext (abs_nonpos_iff.1 h5) (mk_eq_apex h6)
  refine ⟨SurgeryKey.timeShift θ t₀ ∘ j, (isIsometricEmbedding_timeShift t₀).comp (isIsometricEmbedding_of_coord Δ F hΦ hc h1 h3), fun x hx => ?_, ?_, fun b z => ?_⟩
  · obtain ⟨q, rfl⟩ := surjective_suspPt Δ x
    rw [Function.comp_apply, hv q hx, SurgeryKey.timeShift_apply, zero_add]
  · rw [range_comp, h2]
    ext w
    constructor
    · rintro ⟨z, ⟨h5, h6⟩, rfl⟩
      rw [SurgeryKey.timeShift_apply]; simp only [mem_setOf_eq, add_sub_cancel_right]; exact ⟨h5, h6⟩
    · rintro ⟨h5, h6⟩
      exact ⟨(w.1 - t₀, w.2), ⟨h5, h6⟩, by rw [SurgeryKey.timeShift_apply]; exact Prod.ext (sub_add_cancel _ _) rfl⟩
  · rw [Function.comp_apply, SurgeryKey.timeShift_apply, add_sub_cancel_right, Δ.toSingular_liftedSusp, LiftedSingularHSStructure.mem_suspCone_iff]
    show _ ↔ rad (j z).2 < leafSign b * (j z).1
    obtain ⟨q, rfl⟩ := surjective_suspPt Δ z
    rcases eq_zero_or_pos q.2 with h | h
    · rw [hv q h]
      refine iff_of_false (fun h4 => h4.1.ne' h) ?_
      show ¬ rad (apex : SphHemiCone θ) < leafSign b * 0
      rw [rad_eq_zero.2 rfl, mul_zero]; exact lt_irrefl _
    · have h4 : (Δ.suspPt q).dir = BiSusp.mk (Δ.E q.1.1) q.1.2 := Susp.dir_mk_of_pos h
      have h5 : 0 < (Δ.suspPt q).r := h
      have hne := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne q.1.1) q.1.2
      have hne' : ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift q.1.1) q.1.2) ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 hne
      have h6 : frameVec Δ F q = (q.2 : ℝ) • ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift q.1.1) q.1.2) := map_smul ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) _ _
      have hr : (0 : ℝ) < q.2 := NNReal.coe_pos.2 h
      have h7 : frameVec Δ F q ≠ 0 := h6 ▸ smul_ne_zero hr.ne' hne'
      rw [h4, and_iff_right h5, mem_hypPart_iff_arcPt Δ hp, h3, ← HS.smul_mem_piece_iff (F.A⁻¹)]
      show F.A⁻¹ • rayNormalize C.pt _ ∈ _ ↔ rad (SphHemiCone.mk _) < leafSign b * (adsConeLift 1 (frameVec Δ F q)).angle
      rw [rad_mk, lorentz_smul_rayNormalize _ hne, ← rayNormalize_smul_of_pos C.pt hne' hr, ← h6, rayNormalize_mem_hypPiece_iff b C.pt h7, ← not_le (a := (0 : ℝ)), ← abs_angle_le_iff]
      show (¬ |(adsConeLift 1 (frameVec Δ F q)).angle| ≤ rayDist Δ F q) ∧ _ ↔ rayDist Δ F q < _
      have h8 := rayDist_nonneg Δ F q
      obtain ⟨h9, h10⟩ := angle_sign (frameVec Δ F q)
      rw [not_le, lt_abs]
      cases b
      · show _ ∧ 0 < (-1 : ℝ) * _ ↔ _ < (-1 : ℝ) * _
        rw [neg_one_mul, neg_one_mul, neg_pos, ← h10]
        constructor
        · rintro ⟨h11 | h11, h12⟩ <;> linarith
        · intro h11; exact ⟨Or.inr h11, by linarith⟩
      · show _ ∧ 0 < (1 : ℝ) * _ ↔ _ < (1 : ℝ) * _
        rw [one_mul, one_mul, ← h9]
        constructor
        · rintro ⟨h11 | h11, h12⟩ <;> linarith
        · intro h11; exact ⟨Or.inl h11, by linarith⟩

end Sides

/-! ## 6. The collar of `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` in `𝒫_θ` -/

section Collar

variable {κ : ℝ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularKStructure κ X} {A' : SingularKStructure κ Y}

/-- An embedding of a subset restricts to a smaller one. -/
theorem isEmbeddingOn_mono {K K₁ : Set X} {Φ : K → Y} (h : IsEmbeddingOn A K A' Φ) (hK : K₁ ⊆ K) : IsEmbeddingOn A K₁ A' (Φ ∘ inclusion hK) := by
  refine ⟨h.embedding.comp (IsEmbedding.inclusion hK), fun z => h.sing _, fun z e he hze e' he' hze' => ?_⟩
  obtain ⟨g, hg⟩ := h.reads (inclusion hK z) e he hze e' he' hze'
  exact ⟨g, (continuous_inclusion hK).continuousAt.eventually hg⟩

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- **A conical collar.** `N` is an open set of `Σ` without singular point, and `Ψ` an embedding of record (`GX.SurgeryKey.IsEmbeddingOn`) of `{x} ∪ e(N)`, `x` the vertex of `e(Σ)`, in `𝒫_θ`; `{x} ∪ e(N)` contains `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))`; `Ψ x = p = (t₀, c)`; the image contains `𝒫_θ ∖ (I⁺(p) ∪ I⁻(p)) = {|t - t₀| ≤ σ}` and, less `p`, is open;
the future of `x` goes to the future `{t - t₀ > σ}` of `p`, its past to the past, and what is in neither to what is in neither. -/
structure IsKeyCollar (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) : Prop where
  isOpen : IsOpen N
  regular : ∀ q ∈ N, q ∉ B.sing
  subset : offFutures B x ⊆ insert x (suspCone N)
  emb : IsEmbeddingOn (B.kSuspStructure (-1)) (insert x (suspCone N)) (particleStructure θ) Ψ
  vertex : ∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) = x → Ψ z = (t₀, apex)
  future : ∀ z : (insert x (suspCone N) : Set (Susp S)), rad (Ψ z).2 < (Ψ z).1 - t₀ ↔ (z : Susp S) ∈ B.ownChronFuture (-1) x
  past : ∀ z : (insert x (suspCone N) : Set (Susp S)), rad (Ψ z).2 < t₀ - (Ψ z).1 ↔ (z : Susp S) ∈ B.ownChronPast (-1) x
  range : (particleCones θ t₀)ᶜ ⊆ range Ψ
  isOpen_image : IsOpen (Ψ '' {z | (z : Susp S) ≠ x})

variable {N : Set S} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ}

omit hθ0 in
theorem mem_particleCones_iff {w : ParticleSpace θ} : w ∈ particleCones θ t₀ ↔ rad w.2 < w.1 - t₀ ∨ rad w.2 < t₀ - w.1 := by
  show rad w.2 < |w.1 - t₀| ↔ _
  rw [lt_abs, neg_sub]

theorem IsKeyCollar.notMem_cones_iff (h : IsKeyCollar B x t₀ N Ψ) (z : (insert x (suspCone N) : Set (Susp S))) : Ψ z ∈ (particleCones θ t₀)ᶜ ↔ (z : Susp S) ∈ offFutures B x := by
  rw [offFutures, mem_compl_iff, mem_compl_iff, mem_particleCones_iff, h.future, h.past, mem_union]

omit [TopologicalSpace S] in
theorem notMem_suspCone_of_mem_O (hx : x ∈ (Susp.O : Set (Susp S))) (N : Set S) : x ∉ suspCone N := fun h => (LiftedSingularHSStructure.mem_suspCone_iff.1 h).1.ne' hx

/-- **Off the vertex a conical collar is an isomorphism of record** `Θ` between open sets: from `e(N)`, a neighbourhood of `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` less `x`, onto a neighbourhood of `{|t - t₀| ≤ σ}` less `p`. -/
theorem IsKeyCollar.exists_isIso (h : IsKeyCollar B x t₀ N Ψ) (hx : x ∈ (Susp.O : Set (Susp S))) (hne : N.Nonempty) :
    ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone N ∧ offFutures B x \ {x} ⊆ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧
      (∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) ≠ x → Θ z = Ψ z) ∧ (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧
      ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x := by
  have hz : ∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) ≠ x ↔ (z : Susp S) ∈ suspCone N := fun z => ⟨fun h1 => z.2.resolve_left h1, fun h1 h2 => notMem_suspCone_of_mem_O hx N (h2 ▸ h1)⟩
  have hinj := h.emb.embedding.injective
  obtain ⟨Θ, h1, h2, h3, h4⟩ := h.emb.exists_isIso (SurgeryKey.isOpen_suspCone h.isOpen) h.isOpen_image (subset_insert _ _) (image_subset_range _ _) (fun z => by rw [hinj.mem_set_image]; exact hz z) (by obtain ⟨q, hq⟩ := hne; exact ⟨_, (q, 1), ⟨hq, mem_Ioi.2 one_pos⟩, rfl⟩)
  refine ⟨Θ, h1, fun z hz' => h1 ▸ (h.subset hz'.1).resolve_left hz'.2, fun w hw => ?_, ?_, fun z hz' => h3 z ((hz z).1 hz'), h4, fun z hz' => ?_⟩
  · obtain ⟨z, rfl⟩ := h.range hw.1
    rw [h2]
    exact ⟨z, fun h5 => hw.2 (h.vertex z h5), rfl⟩
  · rw [h2]
    rintro ⟨z, h5, h6⟩
    exact h5 (congrArg Subtype.val (hinj (h6.trans (h.vertex ⟨x, mem_insert _ _⟩ rfl).symm)))
  · rw [h1] at hz'
    rw [h3 ⟨z, Or.inr hz'⟩ hz']; exact h.notMem_cones_iff ⟨z, Or.inr hz'⟩

/-- **A conical collar extends an embedding of the key lemma**: its restriction to `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` is a `GX.SurgeryExample.IsKeyEmbedding`. -/
theorem IsKeyCollar.isKeyEmbedding (h : IsKeyCollar B x t₀ N Ψ) (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) : IsKeyEmbedding B x t₀ (Ψ ∘ inclusion h.subset) := by
  refine ⟨isEmbeddingOn_mono h.emb h.subset, fun z hz => h.vertex _ hz, ?_, fun z => ?_⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩; exact (h.notMem_cones_iff _).2 z.2
    · intro hw
      obtain ⟨z, rfl⟩ := h.range hw
      exact ⟨⟨z, (h.notMem_cones_iff z).1 hw⟩, rfl⟩
  · rw [Function.comp_apply]
    by_cases hzx : (z : Susp S) = x
    · rw [h.vertex _ hzx]
      refine iff_of_true ?_ (by rw [hzx]; exact mem_closedCones_of_eq_vertex hx)
      show rad (apex : SphHemiCone θ) ≤ _
      rw [show rad (apex : SphHemiCone θ) = 0 from dist_self _]; exact abs_nonneg _
    have hzN : (z : Susp S) ∈ suspCone N := (h.subset z.2).resolve_left hzx
    have hne : N.Nonempty := by obtain ⟨q, hq, -⟩ := hzN; exact ⟨q.1, hq.1⟩
    obtain ⟨Θ, h1, -, -, -, h2, -, h3⟩ := h.exists_isIso hx hne
    rw [← h1] at hzN
    rw [← h2 (inclusion h.subset z) hzx]
    show Θ z ∈ _ ↔ _
    have key : (particleCones θ t₀)ᶜ ∈ 𝓝 (Θ z) ↔ offFutures B x ∈ 𝓝 (z : Susp S) := by
      rw [← Θ.map_nhds_eq hzN, Filter.mem_map]
      refine Filter.congr_sets ?_
      filter_upwards [Θ.open_source.mem_nhds hzN] with y hy using h3 y hy
    refine not_iff_not.1 ⟨fun h4 => ?_, fun h4 => ?_⟩
    · rw [closedCones, notMem_compl_iff]
      exact mem_suspCone_of_mem_nhds hB hA hx hzx (key.1 (mem_of_superset ((isClosed_closedParticleCones θ t₀).isOpen_compl.mem_nhds h4) (compl_subset_compl.2 (particleCones_subset θ t₀))))
    · rw [closedCones, notMem_compl_iff] at h4
      exact notMem_closedParticleCones_of_mem_nhds (key.2 (mem_of_superset ((SurgeryKey.isOpen_suspCone (isOpen_dsPart hA).1).mem_nhds h4) (suspCone_dsPart_subset hB hx)))

end Collar

section Main

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {T Hm Hp Cm Cp : Set S} {f : GTilde} {x : Susp S} {θ : ℝ}

/-- **Conical collars exist**, for one lifted structure of `Σ` and every point `p = (t₀, c)` of the line of `𝒫_θ`; the open set `N` contains `closure T`. -/
theorem exists_keyCollar [Fact (0 < θ)] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp)
    (hf : HasHolonomy B.toSingular Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x t₀ N Ψ := by
  obtain ⟨-, -, ⟨L, _, C, ⟨Δ⟩, hp, hC⟩, -⟩ := iso_suspension hA hP hf he hθ
  haveI := C.nonempty
  obtain ⟨T', Hm', Hp', Cm', Cp', hP', ⟨φ, hφ⟩, hext⟩ := iso_suspension_collar hA hP hf he hθ C Δ hp hC
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hext φ hφ
  have hA' := isRegularSphere_susp Δ hp
  rw [← Δ.toSingular_liftedSusp] at hP' h4 h6 h8 hA'
  have hB' := Δ.isLiftedSingularHSSurface
  haveI := hA.surface.1.t2Space
  haveI := hA'.surface.1.t2Space
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  have H := (hA.annulus hP).1
  have hne : T.Nonempty := by obtain ⟨p, hp, rfl⟩ := H.region; exact ⟨p, mem_connectedComponentIn hp⟩
  set x' : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0) with hx'
  have hx' : x' ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  obtain ⟨N, n1, n2, n3, ρ, m, m', -, hm, hb, Φ, k1, k2, k3, k4⟩ := exists_cone_embedding (-1) h4 h5 isClosed_closure hne.closure h1 hx hx'
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_particle_embedding_sided Δ hp hC t₀
  have hjo := j1.isOpenEmbedding
  -- the hyperbolic parts correspond
  have side : ∀ b (z : (insert x (suspCone N) : Set (Susp S))), Φ z ∈ suspCone (Δ.liftedSusp.toSingular.hypPart b) ↔ (z : Susp S) ∈ suspCone (B.toSingular.hypPart b) := fun b z => by
    by_cases hz : (z : Susp S) = x
    · obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
      rw [k3]
      exact iff_of_false (notMem_suspCone_of_mem_O hx' _) (notMem_suspCone_of_mem_O hx _)
    · obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, hqz⟩ := z.2.resolve_left hz
      have hq : q ∈ N := hq
      have hr : 0 < r := hr
      rw [k4 ⟨q, hq⟩ r z hqz.symm, ← hqz, LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos (q := (Θ q, _)) (mul_pos (hm.trans_le (hb _).1) hr), Susp.dir_mk_of_pos hr]
      refine and_congr (iff_of_true (mul_pos (hm.trans_le (hb _).1) hr) hr) ?_
      have h9 := h5 q (n3 hq)
      have h10 : Θ q ∉ Δ.liftedSusp.toSingular.sing := h6 _ (Θ.map_source (n3 hq))
      constructor
      · rintro (h | h)
        · exact Or.inl ((h8 q (n3 hq) _).1 h)
        · exact absurd (Δ.liftedSusp.toSingular.singPiece_subset_sing _ h) h10
      · rintro (h | h)
        · exact Or.inl ((h8 q (n3 hq) _).2 h)
        · exact absurd (B.toSingular.singPiece_subset_sing _ h) h9
  have hoff' : ∀ y, |(j y).1 - t₀| ≤ rad (j y).2 → y ∈ insert x' (suspCone (Θ '' N)) := fun y hy => by
    have h9 : y ∈ offFutures Δ.liftedSusp x' := by
      rw [offFutures, LiftedSingularHSStructure.ownChronFuture_vertex hB' hx', LiftedSingularHSStructure.ownChronPast_vertex hB' hx', mem_compl_iff, mem_union, j4, j4]
      obtain ⟨a1, a2⟩ := abs_le.1 hy
      rintro (h | h)
      · have h : rad (j y).2 < 1 * ((j y).1 - t₀) := h
        linarith
      · have h : rad (j y).2 < (-1) * ((j y).1 - t₀) := h
        linarith
    rw [offFutures_eq hB' hA' hP' hx'] at h9
    refine h9.imp id ?_
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
    refine ⟨(q, r), ⟨⟨φ.symm ⟨q, hq⟩, n2 (φ.symm _).2, ?_⟩, hr⟩, rfl⟩
    rw [h3, φ.apply_symm_apply]
  refine ⟨N, j ∘ Φ, n2, n1, fun q hq => h5 q (n3 hq), ?_, k1.comp j1, fun z hz => ?_, fun z => ?_, fun z => ?_, fun w hw => ?_, ?_⟩
  · rw [offFutures_eq hB hA hP hx]
    exact insert_subset_insert (image_mono (prod_mono n2 subset_rfl))
  · obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
    rw [Function.comp_apply, k3]; exact j2 _ hx'
  · rw [LiftedSingularHSStructure.ownChronFuture_vertex hB hx, ← side true, j4]
    show _ ↔ _ < 1 * _
    rw [one_mul]; rfl
  · rw [LiftedSingularHSStructure.ownChronPast_vertex hB hx, ← side false, j4]
    show _ ↔ _ < (-1) * _
    rw [neg_one_mul, neg_sub]; rfl
  · have hw : |w.1 - t₀| ≤ rad w.2 := not_lt.1 hw
    have hπ := Real.pi_pos
    have h6 := rad_lt w.2
    obtain ⟨y, rfl⟩ : w ∈ range j := by
      rw [j3]
      have h7 : 0 ≤ Real.cos (w.1 - t₀) := by
        rw [← Real.cos_abs]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg (w.1 - t₀)], by linarith⟩
      have h8 : 0 < Real.cos (rad w.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2], h6⟩
      exact ⟨by linarith, by linarith [div_nonneg h7 h8.le]⟩
    obtain ⟨z, rfl⟩ : y ∈ range Φ := k2 ▸ hoff' y hw
    exact ⟨z, rfl⟩
  · have hinj := k1.embedding.injective
    have : (j ∘ Φ) '' {z | (z : Susp S) ≠ x} = j '' suspCone (Θ '' N) := by
      rw [image_comp]
      congr 1
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine (k2 ▸ mem_range_self z : Φ z ∈ insert x' (suspCone (Θ '' N))).resolve_left fun h => hz (congrArg Subtype.val (hinj (h.trans k3.symm)))
      · intro hy
        obtain ⟨z, rfl⟩ : y ∈ range Φ := k2 ▸ Or.inr hy
        refine ⟨z, fun hz => notMem_suspCone_of_mem_O hx' (Θ '' N) ?_, rfl⟩
        obtain rfl : z = ⟨x, mem_insert _ _⟩ := Subtype.ext hz
        rwa [k3] at hy
    rw [this]
    exact hjo.isOpenMap _ (SurgeryKey.isOpen_suspCone (Θ.isOpen_image_of_subset_source n1 n3))

/-- `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` is closed in `e(Σ)`. -/
theorem isClosed_offFutures (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) : IsClosed (offFutures B x) := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  have : offFutures B x = (suspCone (closure T)ᶜ)ᶜ := by
    rw [offFutures_eq hB hA hP hx]
    ext z
    rw [mem_compl_iff, LiftedSingularHSStructure.mem_suspCone_iff, mem_insert_iff, LiftedSingularHSStructure.mem_suspCone_iff, mem_compl_iff, not_and, not_not]
    rcases eq_zero_or_pos z.r with h | h
    · exact iff_of_true (Or.inl (Susp.eq_of_mem_O h hx)) fun h' => absurd h h'.ne'
    · have h1 : z ≠ x := by rintro rfl; exact h.ne' hx
      exact ⟨fun h2 _ => (h2.resolve_left h1).2, fun h2 => Or.inr ⟨h, h2 h⟩⟩
  rw [this]
  exact (SurgeryKey.isOpen_suspCone isClosed_closure.isOpen_compl).isClosed_compl

/-- **Every embedding of the key lemma extends across the light cone.** `Φ` any embedding as in `GX.SurgeryExample.IsKeyEmbedding`: the clauses of `GX.SurgeryKey.surgery_key` and one on the light cone, which the proof does not use. Then there is an isomorphism of record `Θ`, equal to `Φ` off the vertex, from an open neighbourhood of `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` less `x` onto an open neighbourhood of `{|t - t₀| ≤ σ}` less `p = (t₀, c)`;
what is not in the first set does not go to the second. The neighbourhood is not said to be conical. -/
theorem exists_extension_of_keyEmbedding [Fact (0 < θ)] {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} (h : IsKeyEmbedding B x t₀ Φ) (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) :
    ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), offFutures B x \ {x} ⊆ Θ.source ∧ x ∉ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧ (∀ z : offFutures B x, (z : Susp S) ≠ x → Θ z = Φ z) ∧
      (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧ (∀ z ∈ Θ.source, z ∉ (B.kSuspStructure (-1)).sing) ∧ ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := id hA.exists_picture
  have H := (hA.annulus hP).1
  have hTo : IsOpen T := hA.surface.isOpen_of_mem_dsRegions H.region
  have hoff := offFutures_eq hB hA hP hx
  haveI : TopologicalSpace.MetrizableSpace (Susp S) := (suspHomeoR3 hA.sphere.some).isEmbedding.metrizableSpace
  have hpar : ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] (O : Set X), ParacompactSpace O := fun X _ _ O => by
    letI := TopologicalSpace.metrizableSpaceMetric O
    infer_instance
  haveI := hpar _ ({x}ᶜ : Set (Susp S))
  haveI : ParacompactSpace ({(t₀, apex)}ᶜ : Set (ParticleSpace θ)) := inferInstance
  have hinj := h.emb.embedding.injective
  have hxo : x ∈ offFutures B x := vertex_mem_offFutures hB hx
  have hxv : Φ ⟨x, hxo⟩ = (t₀, apex) := h.vertex _ rfl
  have hsub : offFutures B x \ {x} ⊆ offFutures B x := sdiff_subset
  have hrange : range (Φ ∘ inclusion hsub) = (particleCones θ t₀)ᶜ \ {(t₀, apex)} := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨h.range ▸ mem_range_self _, fun h1 => z.2.2 ?_⟩
      exact congrArg Subtype.val (hinj (h1.trans hxv.symm))
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ : w ∈ range Φ := h.range ▸ h1
      exact ⟨⟨z, z.2, fun h3 => h2 (h.vertex z h3)⟩, rfl⟩
  let φ : (offFutures B x \ {x} : Set (Susp S)) ≃ₜ ((particleCones θ t₀)ᶜ \ {(t₀, apex)} : Set (ParticleSpace θ)) := (h.emb.embedding.comp (IsEmbedding.inclusion hsub)).toHomeomorph.trans (Homeomorph.setCongr hrange)
  have hφ : ∀ z, (φ z : ParticleSpace θ) = Φ (inclusion hsub z) := fun _ => rfl
  have hreg : ∀ z ∈ offFutures B x \ {x}, z ∉ (B.kSuspStructure (-1)).sing := fun z hz h1 => hz.2 ((mem_sing_iff_eq_vertex hB hA hx hz.1).1 h1)
  have hT : suspCone T ⊆ offFutures B x \ {x} := fun z hz => ⟨hoff ▸ Or.inr (image_mono (Set.prod_mono subset_closure subset_rfl) hz), fun h1 => notMem_suspCone_of_mem_O hx T (h1 ▸ hz)⟩
  have hTi : suspCone T ⊆ interior (offFutures B x \ {x}) := interior_maximal hT (SurgeryKey.isOpen_suspCone hTo)
  obtain ⟨Θ, h1, h2, h3, h4, h5, h6⟩ := exists_extension (A := B.kSuspStructure (-1)) (A' := particleStructure θ) (isOpen_compl_singleton (x := x)) (isOpen_compl_singleton (x := ((t₀, apex) : ParticleSpace θ))) (fun z hz => hz.2)
    (by
      have : ((↑) ⁻¹' (offFutures B x \ {x}) : Set ({x}ᶜ : Set (Susp S))) = (↑) ⁻¹' offFutures B x := by ext z; exact ⟨fun h => h.1, fun h => ⟨h, z.2⟩⟩
      rw [this]; exact (isClosed_offFutures hB hA hx).preimage continuous_subtype_val) (fun z hz => hz.2)
    (by
      have : ((↑) ⁻¹' ((particleCones θ t₀)ᶜ \ {(t₀, apex)}) : Set ({(t₀, apex)}ᶜ : Set (ParticleSpace θ))) = (↑) ⁻¹' (particleCones θ t₀)ᶜ := by ext z; exact ⟨fun h => h.1, fun h => ⟨h, z.2⟩⟩
      rw [this]; exact (isOpen_particleCones θ t₀).isClosed_compl.preimage continuous_subtype_val)
    (by obtain ⟨p, hp, h7⟩ := H.region; exact ⟨_, hT ⟨(p, 1), ⟨h7 ▸ mem_connectedComponentIn hp, mem_Ioi.2 one_pos⟩, rfl⟩⟩)
    (fun z hz => by
      have hz1 := hz.1
      rw [hoff] at hz1
      obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩ := hz1.resolve_left hz.2
      refine closure_mono hTi ?_
      exact image_closure_subset_closure_image (Susp.continuous_mk_left r) ⟨q, hq, rfl⟩ |> closure_mono (by rintro _ ⟨σ, hσ, rfl⟩; exact ⟨(σ, r), ⟨hσ, hr⟩, rfl⟩))
    φ hreg (fun w hw => by
      obtain ⟨z, rfl⟩ : w ∈ range (Φ ∘ inclusion hsub) := hrange ▸ hw
      exact fun h7 => hreg z z.2 ((h.emb.sing _).1 h7))
    (fun z e he hze e' he' hze' => by
      obtain ⟨g, hg⟩ := h.emb.reads (inclusion hsub z) e he hze e' he' hze'
      exact ⟨g, (continuous_inclusion hsub).continuousAt.eventually hg⟩)
  have hval : ∀ z : offFutures B x, (z : Susp S) ≠ x → Θ z = Φ z := fun z hz => h4 ⟨z, z.2, hz⟩
  refine ⟨Θ, h1, fun h7 => h2 h7 rfl, fun w hw => ?_, fun h7 => h3 h7 rfl, hval, h5, h6, fun z hz => ⟨fun h7 => ?_, fun h7 => ?_⟩⟩
  · obtain ⟨z, rfl⟩ : w ∈ range (Φ ∘ inclusion hsub) := hrange ▸ hw
    rw [show (Φ ∘ inclusion hsub) z = Θ z from (h4 z).symm]; exact Θ.map_source (h1 z.2)
  · obtain ⟨z', hz'⟩ : Θ z ∈ range (Φ ∘ inclusion hsub) := hrange ▸ ⟨h7, fun h8 => h3 (Θ.map_source hz) h8⟩
    rw [← Θ.injOn (h1 z'.2) hz ((h4 z').trans hz')]; exact z'.2.1
  · rw [hval ⟨z, h7⟩ (fun h8 => h2 hz h8), ← h.range]; exact mem_range_self _

/-- **The collar of `bbslem:surgery_key`**, under its hypotheses (those of `GX.SurgeryKey.surgery_key`). For every lifted structure `B` of `Σ` (they exist), `x` the vertex of `e(Σ)` and every point `p = (t₀, c)` of the line of `𝒫_θ`:
(1) there is an open `N ⊇ closure T` in `Σ` and a conical collar `Ψ` of `{x} ∪ e(N)` in `𝒫_θ` (`IsKeyCollar`); its restriction to `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` is an embedding of the key lemma, and off `x` it is an isomorphism of record from the open `e(N)` onto an open neighbourhood of `{|t - t₀| ≤ σ}` less `p`;
(2) every embedding `Φ` as in `GX.SurgeryExample.IsKeyEmbedding` is, off `x`, the restriction of an isomorphism of record between an open neighbourhood of `e(Σ) ∖ (I⁺(x) ∪ I⁻(x))` less `x` and one of `{|t - t₀| ≤ σ}` less `p`. -/
theorem surgery_key_collar {A : SingularHSStructure S} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ t₀ : ℝ,
        (∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x t₀ N Ψ ∧
          (∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ ∧ ∀ (z : Susp S) (hz : z ∈ offFutures B x) (hz' : z ∈ insert x (suspCone N)), Ψ ⟨z, hz'⟩ = Φ ⟨z, hz⟩) ∧
          ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), Θ.source = suspCone N ∧ offFutures B x \ {x} ⊆ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧
            (∀ z : (insert x (suspCone N) : Set (Susp S)), (z : Susp S) ≠ x → Θ z = Ψ z) ∧ (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧ ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x) ∧
        ∀ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ →
          ∃ Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ), offFutures B x \ {x} ⊆ Θ.source ∧ x ∉ Θ.source ∧ (particleCones θ t₀)ᶜ \ {(t₀, apex)} ⊆ Θ.target ∧ (t₀, apex) ∉ Θ.target ∧ (∀ z : offFutures B x, (z : Susp S) ≠ x → Θ z = Φ z) ∧
            (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ ∧ (∀ z ∈ Θ.source, z ∉ (B.kSuspStructure (-1)).sing) ∧ ∀ z ∈ Θ.source, Θ z ∈ (particleCones θ t₀)ᶜ ↔ z ∈ offFutures B x := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  refine ⟨hA.surface.exists_lifted, h0, ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  rintro B rfl hB x hx t₀
  obtain ⟨N, Ψ, h1, h2⟩ := exists_keyCollar hB hA hP hf he hθ hx t₀
  have H := (hA.annulus hP).1
  have hne : N.Nonempty := by obtain ⟨p, hp, h3⟩ := H.region; exact ⟨p, h1 (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  exact ⟨⟨N, Ψ, h1, h2, ⟨_, h2.isKeyEmbedding hB hA hx, fun _ _ _ => rfl⟩, h2.exists_isIso hx hne⟩, fun Φ hΦ => exists_extension_of_keyEmbedding hΦ hB hA hx⟩

/-- **Instance**, every `θ > 0`: a surface `Σ = (S, B)` with three singular points, all the hypotheses of `surgery_key_collar`, with a circle `L_θ` as in `iso_suspension_collar`, the vertex `x` of `e(Σ)` an interaction, and a conical collar `Ψ` for it. `Σ` is the one of `GX.SurgeryExample.instance_three_lines`: `𝔢(L_θ)` with a point of its future hyperbolic part declared singular. -/
theorem instance_collar {θ : ℝ} (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (f : GTilde) (x : Susp S), IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ HasHolonomy B.toSingular Cp f ∧
      (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ ∧ x ∈ (Susp.O : Set (Susp S)) ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧ (B.kSuspStructure (-1)).IsInteraction x ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), Nonempty C.DevData ∧ C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ) ∧
      ∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T ⊆ N ∧ IsKeyCollar B x 0 N Ψ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨S, _, B, x, hB, ⟨hA, T, Hm, Hp, Cm, Cp, f, hP, hf, he, ha⟩, h3, hI, hi, hx, -⟩ := instance_three_lines hθ
  have hx : x ∈ (Susp.O : Set (Susp S)) := hI.interaction.map_mem_O hB hi hx
  exact ⟨S, inferInstance, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3, hI.interaction, (iso_suspension hA hP hf he ha).2.2.1, exists_keyCollar hB hA hP hf he ha hx 0⟩

end Main

end GX.AnnulusCollar
