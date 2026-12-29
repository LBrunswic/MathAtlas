import GX.BTZ.EGeZeroCausality
import GX.BTZ.EGeZeroExtensions
import Causal.Remarks.SingularBTZExists.Future
import Causal.Remarks.SingularCauchyCausal.ClosedLine

/-!
# btz § 2.2: the causality of the BTZ-extensions, for every `𝔼_{≥0}`-manifold

Target `T-btz-extension-causality` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no added
hypothesis. The four statements are proved as printed, « globally hyperbolic » being « causal, with compact diamonds » (DEC-358, SCOPE), for every `𝔼_{≥0}`-manifold, massive particles included, connected or not, and for a
map `ι : M₀ → M₁`, not only for an open set of `M₁`.

* **`btzrem:embedding_manifold_globally_hyperbolic`** — l.994–996: `btzrem_embedding_globallyHyperbolic`, « globally hyperbolic » as in DEC-358 (SCOPE).
* **`btzlem:BTZext_caus_conv`** — l.999–1006: `btzlem_BTZext_caus_conv`; « globally hyperbolic » in (b) as in DEC-358 (SCOPE); the items are `…_a` and `…_b`.
* **`btzlem:btz_extension_manifolds_strongly_causal`** — l.1026–1029: `btzlem_isCausal_of_stronglyCausal`; with strong causality in the words of
  l.225, `btzlem_isCausal_of_basis`.
* **`btzcor:GH_causal`** — l.1038–1039: `btzcor_GH_causal`, « globally hyperbolic » as in DEC-358 (SCOPE).

> Let $M_0 \xrightarrow{\iota} M_1$ be an embedding of $\mass{\geq0}$-manifold. If $M_1$ is globally hyperbolic and $\iota(M_0)$ is causally convex in
> $M_1$, then $M_0$ is globally hyperbolic. (l.994)
>
> Let $M_0\xrightarrow{\iota} M_1$ be a BTZ-extension of $\mass{\geq0}$-manifolds. (a) $\iota(M_0)$ is causally convex in $M_1$ if and only if
> $\forall x\in \sing_0(M_0), \sing_0\left[J^+(\iota(x))\right] \subset \iota(M_0)$. (b) If $M_0$ is globally hyperbolic then $\iota(M_0)$ is causally convex
> in $M_1$. (l.1000–1004)
>
> Let $M_0\xrightarrow{\iota}M_1$ be a BTZ-extension of $\mass{\geq0}$-manifolds. If $M_0$ is strongly causal then $M_1$ is causal. (l.1026–1028)
>
> Any BTZ-extension of a globally hyperbolic $\mass{\geq0}$-manifold is causal. (l.1038)

**The proofs.** The relation `≤` of `M₀` is that of the open set `ι(M₀)` (`le_range_iff`). So the first two rows follow from their forms for an open
set, of `GX/BTZ/AbsMax.lean`, where the proofs of l.1002 and l.1003 are the printed ones; l.994, an « easy fact » (l.993), has none in the text. For l.1026 a causal loop is in `reg_{>0}(M₁)` or in `sing₀(M₁)`. The first case
is the printed one. In the second the paper describes a neighbourhood of the closed line as a quotient of a tube of `𝔼₀` by a screw motion; here
(`noCausalLoopIn_sing_zero`) a causal flow is taken that keeps the distance to the singular lines near them
(`Causal.SingularCauchyCausal.exists_flow_radius`). The orbit of a regular point near the closed line stays in a compact set of regular points, so in
`ι(M₀)`; it comes back near one of them, `y`; strong causality at `y` makes it converge to `y`, a fixed point, and the flow has none
(`false_of_orbit_subset`). The holonomy of the closed line, rational or not, plays no part. L.1038 follows, a globally hyperbolic manifold being
strongly causal.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold (l.261, l.273) | ✓ `GX.EGeZeroBridge.IsSpacetime`: Hausdorff, second countable, each singular point of a type `α ≥ 0`, with its natural causality, which is unique; not asked connected; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| « embedding of `𝔼_{≥0}`-manifold » (l.994) | ✓ `IsEmbedding`, and an a.e. morphism (l.263), which l.994 does not say; it is the sense of « embedding » at l.1044–1045 and l.1264. For a topological embedding only the remark is false (by hand): `ℝ × ]-1, 1[ × ℝ`, open in `𝔼`, is homeomorphic to `𝔼` and is not globally hyperbolic. That the image is open is a theorem |
| BTZ-extension (l.325) | ✓ `GX.EGeZeroExtensions.IsBTZEmbedding`, as printed; no global hyperbolicity |
| « causally convex » (l.225) | ✓ `IsSegmentConvex`, as printed: each causal segment with its extremities in `V` is in `V`; the same as with diamonds (`isSegmentConvex_iff`) |
| `sing₀[J⁺(ι(x))]` | ✓ the points of `J⁺(ι(x))`, in `M₁`, that are singular of type `0` in `M₁` |
| strongly causal (l.225) | ✓ `StronglyCausal`, DEC-7; the same as l.225 (`GX.EGeZeroCausality.stronglyCausal_iff_basis`), and `btzlem_isCausal_of_basis` |
| causal (l.223): `≤` is an order | ✓ `IsCausal`: `≤` is antisymmetric; it is always reflexive and transitive |
| globally hyperbolic (l.224) | ⚠ reading: `GloballyHyperbolic`, causal with compact diamonds (DEC-358), as the proof at l.1018 uses it |

## SCOPE (disclosed)

* l.224 defines « globally hyperbolic » by a Cauchy surface. For the rows here, the hypotheses of l.994, l.1003 and l.1038 in that sense need that an
  `𝔼_{≥0}`-manifold with a Cauchy surface has compact diamonds: it is proved, with no `sorry`, in the scaffold of lean-causal
  (`Causal.SingularBTZMaximalPaper.gh_iff`), on files that wait on OQ-202; on them the three compile in the words of l.224 (AUDIT-1, `probe_224`). The conclusion of l.994 in that sense, for a Cauchy surface as a set, is
  `GX.EGeZeroCausality.exists_isCauchySurface`.
* l.1002 and l.1026 say nothing of global hyperbolicity: no reading of it is in them.
* « Domain » (l.225): `ι(M₀)` is open; it is connected if and only if `M₀` is, and nothing here asks it.
* Instance: `exists_instance`, in `𝔼_α ⊔ 𝔼₀`: two `M₀` with massive and BTZ points, one on each side of (a). The second is strongly causal and not
  globally hyperbolic, so l.1026 says of it more than l.1038. In it `M₁` is globally hyperbolic, so known to be causal. That « causal » is not enough for `M₀`
  in l.1026 is by hand: the quotient of `𝔼₀` by `(τ, r, θ) ↦ (τ + 1, r, θ + θ₀)`, `θ₀ ∉ πℚ`, is not causal, and its regular part is causal. The manifolds are not connected; `exists_opens` gives the same in every globally hyperbolic `M₁` with a BTZ point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroExtensionCausality

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v

attribute [local instance] causalStr

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {ι : M → N}

/-! ## 1. « Causally convex », and the relations of `M₀` read in `ι(M₀)` -/

/-- **« Causally convex »**: that a causal segment with its extremities in `V` is in `V`, as l.225 says it, is that the diamonds of the points
of `V` are in `V`. -/
theorem isSegmentConvex_iff (h : IsSpacetime D) {V : Set N} : IsSegmentConvex D V ↔ D.CausallyConvexIn V ⊤ := by
  constructor
  · refine fun hV => ⟨fun _ _ => trivial, fun x hx y hy z hz => ?_⟩
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    have hS := (singularFlatAxioms h).causallyArcConnected
    obtain ⟨c₁, hc1, h10, h11⟩ := (hS ⊤ le_rfl x z).1.1 h1
    obtain ⟨c₂, hc2, h20, h21⟩ := (hS ⊤ le_rfl z y).1.1 h2
    have h2' : D.CausalCurveOn ⊤ (fun t => c₂ (1 * t + -1)) 1 2 := Causal.CurveOn.comp_affine one_pos (by norm_num; exact hc2)
    refine hV _ 0 2 zero_le_two (hc1.concat D.isRelFamily_le h2' zero_le_one one_le_two (by norm_num [h11, h20])) ?_ ?_ ⟨1, by norm_num, ?_⟩
    · simpa [h10] using hx
    · norm_num [h21]; exact hy
    · simp [h11]
  · rintro hV c a b hab hc ha hb _ ⟨t, ht, rfl⟩
    exact hV.2 _ ha _ hb (Causal.Causality.mem_diamond.2 ⟨hc.le_of_le le_rfl ht.1 ht.2, hc.le_of_le ht.1 ht.2 le_rfl⟩)

/-- An a.e. morphism of `𝔼_{≥0}`-manifolds that is injective is an open embedding (l.1264). -/
theorem isOpenEmbedding (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : Injective ι) : IsOpenEmbedding ι :=
  haveI := hC.t2
  haveI := hD.t2
  EGeZeroExtensions.isOpenEmbedding_of_injOn_reg hC.isEManifold hD.isEManifold hι hi.injOn

/-- **The relation `≤` of `M₀` is that of the open set `ι(M₀)`** of `M₁`, seen as a spacetime. -/
theorem le_range_iff (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : Injective ι) {V : Opens N}
    (hV : (V : Set N) = range ι) (a b : M) : D.le V (ι a) (ι b) ↔ C.le ⊤ a b := by
  obtain ⟨-, -, c3, -, c5⟩ := isSpacetime_iff.1 hC
  obtain ⟨-, -, d3, -, d5⟩ := isSpacetime_iff.1 hD
  have hc := Causal.SingularGeneral.massCovered_Ici.2 c3
  have hd := Causal.SingularGeneral.massCovered_Ici.2 d3
  exact (Causal.SingularCBG.rel_range_iff hc hd ((Causal.SingularGeneral.eq_atlasCausality_iff_isoChartsCover hc).2 c5)
    ((Causal.SingularGeneral.eq_atlasCausality_iff_isoChartsCover hd).2 d5) (isAEMorphism_iff_causal.1 hι) hi hV a b).1

/-- `M₀` strongly causal, the open set `ι(M₀)` is strongly causal as a spacetime. -/
theorem stronglyCausalOn_range (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsAEMorphism 𝐆 𝐗 ι) (hi : Injective ι) {V : Opens N}
    (hV : (V : Set N) = range ι) (hs : C.StronglyCausal) : E0AbsMax.StronglyCausalOn D V := by
  have ho := isOpenEmbedding hC hD hι hi
  have hr : ∀ {x}, x ∈ V → ∃ a, ι a = x := fun {x} hx => by
    have : x ∈ (V : Set N) := hx
    rwa [hV] at this
  intro p hp U hU
  obtain ⟨a, rfl⟩ := hr hp
  obtain ⟨W, hW, hWU, -, hc⟩ := hs a (ι ⁻¹' U) (ho.continuous.continuousAt.preimage_mem_nhds hU)
  refine ⟨ι '' W, ho.image_mem_nhds.2 hW, image_subset_iff.2 hWU, fun z hz => ?_, ?_⟩
  · rw [hV]; exact image_subset_range _ _ hz
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
    obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    obtain ⟨c, rfl⟩ := hr (D.le_mem_right h1)
    exact ⟨c, hc x hx y hy (Causal.Causality.mem_diamond.2
      ⟨(le_range_iff hC hD hι hi hV x c).1 h1, (le_range_iff hC hD hι hi hV c y).1 h2⟩), rfl⟩

/-! ## 2. `btzrem:embedding_manifold_globally_hyperbolic` -/

/-- `btzrem:embedding_manifold_globally_hyperbolic` (`BTZ_1.tex:994–996`): `ι : M₀ → M₁` an embedding of `𝔼_{≥0}`-manifolds; if `M₁` is
globally hyperbolic and `ι(M₀)` causally convex in `M₁`, then `M₀` is globally hyperbolic. -/
theorem btzrem_embedding_globallyHyperbolic (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : IsEmbedding ι) (ha : IsAEMorphism 𝐆 𝐗 ι)
    (hG : D.GloballyHyperbolic) (hc : IsSegmentConvex D (range ι)) : C.GloballyHyperbolic := by
  have hle := fun a b => le_range_iff hC hD ha hι.injective (V := ⟨range ι, (isOpenEmbedding hC hD ha hι.injective).isOpen_range⟩) rfl a b
  have hconv := (isSegmentConvex_iff hD).1 hc
  have hGV := E0AbsMax.globallyHyperbolicOn_of_causallyConvexIn (A := ⟨range ι, (isOpenEmbedding hC hD ha hι.injective).isOpen_range⟩) hG
    (singularFlatAxioms hD).causallyArcConnected hconv
  refine ⟨fun a b hab hba => hι.injective (hGV.1 ((hle a b).2 hab) ((hle b a).2 hba)), fun a b => ?_⟩
  have h1 : C.diamond ⊤ a b = ι ⁻¹' D.diamond ⟨range ι, (isOpenEmbedding hC hD ha hι.injective).isOpen_range⟩ (ι a) (ι b) := by
    ext z
    rw [mem_preimage, Causal.Causality.mem_diamond, Causal.Causality.mem_diamond, hle, hle]
  rw [h1]
  exact hι.isInducing.isCompact_preimage' (hGV.2 _ _) fun z hz => D.le_mem_right (Causal.Causality.mem_diamond.1 hz).1

/-! ## 3. `btzlem:BTZext_caus_conv` -/

/-- `btzlem:BTZext_caus_conv` (a) (`BTZ_1.tex:1002`): for a BTZ-extension `ι : M₀ → M₁`, `ι(M₀)` is causally convex in `M₁` if and only if
`sing₀[J⁺(ι(x))] ⊂ ι(M₀)` for every `x ∈ sing₀(M₀)`. -/
theorem btzlem_BTZext_caus_conv_a (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι) :
    IsSegmentConvex D (range ι) ↔ ∀ x ∈ singType M 0, D.Jplus ⊤ {ι x} ∩ singType N 0 ⊆ range ι := by
  have ho := isOpenEmbedding hC hD hι.2 hι.1.injective
  have key := E0AbsMax.btzExt_causallyConvexIn_iff (singularFlatAxioms hD) (A := ⟨range ι, ho.isOpen_range⟩) hι.3
  have hty : ∀ x : M, ι x ∈ singType N 0 ↔ x ∈ singType M 0 := fun x => by
    haveI := hC.isEManifold.locallyConnectedSpace
    haveI := hD.isEManifold.locallyConnectedSpace
    exact EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hι.2 ho
  rw [isSegmentConvex_iff hD]
  refine key.trans ⟨fun h x hx y hy => ?_, fun h y hy hyV z hz hyz => ?_⟩
  · exact h (ι x) ((hty x).2 hx) ⟨x, rfl⟩ y hy.2 (by simpa using hy.1)
  · obtain ⟨x, rfl⟩ := hyV
    exact h x ((hty x).1 hy) ⟨by simpa using hyz, hz⟩

/-- `btzlem:BTZext_caus_conv` (b) (`BTZ_1.tex:1003`): if moreover `M₀` is globally hyperbolic, `ι(M₀)` is causally convex in `M₁`. -/
theorem btzlem_BTZext_caus_conv_b (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι)
    (hG : C.GloballyHyperbolic) : IsSegmentConvex D (range ι) := by
  have ho := isOpenEmbedding hC hD hι.2 hι.1.injective
  exact (isSegmentConvex_iff hD).2 (E0AbsMax.btzExt_causallyConvexIn_of_globallyHyperbolicOn (singularFlatAxioms hD)
    (A := ⟨range ι, ho.isOpen_range⟩) hι.3 (E0AbsMax.globallyHyperbolicOn_of_le_iff hG ho.continuous rfl
      (le_range_iff hC hD hι.2 hι.1.injective rfl)))

/-- `btzlem:BTZext_caus_conv` (`BTZ_1.tex:999–1006`), the two items. -/
theorem btzlem_BTZext_caus_conv (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι) :
    (IsSegmentConvex D (range ι) ↔ ∀ x ∈ singType M 0, D.Jplus ⊤ {ι x} ∩ singType N 0 ⊆ range ι) ∧
      (C.GloballyHyperbolic → IsSegmentConvex D (range ι)) :=
  ⟨btzlem_BTZext_caus_conv_a hC hD hι, btzlem_BTZext_caus_conv_b hC hD hι⟩

/-! ## 4. `btzlem:btz_extension_manifolds_strongly_causal` and `btzcor:GH_causal` -/

omit [SingularGXStructure 𝐆 𝐗 N] in
/-- **An orbit that stays in a compact set of a strongly causal open set `A`**: there is none, for a causal flow. The orbit would come back near
one of the points `y` of the compact set, so by convexity it would stay near it, and `y` would be a fixed point of the flow. -/
theorem false_of_orbit_subset [T2Space N] {φ : Flow ℝ N} (hφ : D.IsCausalFlow φ) {A : Opens N} (hs : E0AbsMax.StronglyCausalOn D A) {K : Set N}
    (hK : IsCompact K) (hKA : K ⊆ A) {x : N} (hx : ∀ t, φ t x ∈ K) : False := by
  have hle : ∀ s t, s ≤ t → D.le A (φ s x) (φ t x) := fun s t hst =>
    have h1 : D.CausalCurveOn A (fun t => φ t x) s t :=
      Causal.CurveOn.restrict ((hφ.inextensible x).1.curve s trivial t trivial) le_rfl le_rfl le_top fun r _ => hKA (hx r)
    h1.le_of_le le_rfl hst le_rfl
  obtain ⟨y, hyK, hy⟩ := hK.exists_mapClusterPt (f := (atTop : Filter ℝ)) (u := fun t => φ t x)
    (tendsto_principal.2 (Eventually.of_forall hx))
  have hlim : Tendsto (fun t => φ t x) atTop (𝓝 y) := by
    intro U hU
    obtain ⟨V, hV, hVU, hconv⟩ := hs y (hKA hyK) U hU
    have hfr : ∃ᶠ t in atTop, φ t x ∈ V := hy.frequently hV
    obtain ⟨t₀, ht₀⟩ := hfr.exists
    refine eventually_atTop.2 ⟨t₀, fun t ht => hVU ?_⟩
    obtain ⟨t₁, ht₁, h1⟩ := frequently_atTop.1 hfr t
    exact hconv.2 _ ht₀ _ h1 (Causal.Causality.mem_diamond.2 ⟨hle _ _ ht, hle _ _ ht₁⟩)
  obtain ⟨t, ht⟩ := hφ.nonstationary y
  exact ht (Causal.Causality.flow_fixed_of_tendsto (fun τ => tendsto_atTop_add_const_left _ τ tendsto_id) hlim t)

/-- **No closed BTZ line** (l.1033–1036): if the points outside of the open set `A` are BTZ points and `A` is strongly causal as a spacetime, no
BTZ point is on a causal loop. -/
theorem noCausalLoopIn_sing_zero (hD : IsSpacetime D) {A : Opens N} (hA : (A : Set N)ᶜ ⊆ singType N 0) (hs : E0AbsMax.StronglyCausalOn D A) :
    E0AbsMax.NoCausalLoopIn D (singType N 0) := by
  haveI := hD.t2
  haveI := hD.secondCountable
  haveI := (singularFlatAxioms hD).locallyCompact
  have hiso := (isSpacetime_iff.1 hD).2.2.2.2
  intro s hs0 q _ hsq hqs
  by_contra hne
  obtain ⟨φ, R, O, hφ, hφS, hRc, hO, hSO, hOR, hkeep⟩ := Causal.SingularCauchyCausal.exists_flow_radius hiso
  obtain ⟨P, hP, hPs⟩ := Causal.SingularCauchyCausal.exists_period hiso hφ hφS (singType_eq_sing (M := N) 0 ▸ hs0) hsq hqs (Ne.symm hne)
  have hsing : s ∈ Causal.Sing 𝐆 𝐗 N := hs0.1
  -- the closed orbit `L`
  set L : Set N := (fun t => φ t s) '' Icc 0 P with hL
  have hLc : IsCompact L := isCompact_Icc.image (φ.continuous continuous_id continuous_const)
  have horb : ∀ t, φ t s ∈ L := by
    intro t
    have hper : Function.Periodic (fun t => φ t s) P := fun t => by
      show φ (t + P) s = φ t s
      rw [Flow.map_add, hPs]
    obtain ⟨t', ht', htt⟩ := hper.exists_mem_Ico₀ hP t
    exact ⟨t', Ico_subset_Icc_self ht', htt.symm⟩
  have hLS : ∀ z ∈ L, z ∈ Causal.Sing 𝐆 𝐗 N := by
    rintro _ ⟨t, -, rfl⟩; exact hφS s hsing t
  -- near `L` the singular points are on `L`
  have hnhds : ∀ z ∈ L, {y | (y ∈ Causal.Sing 𝐆 𝐗 N → y ∈ L) ∧ y ∈ O} ∈ 𝓝 z := by
    intro z hz
    have h2 : {y | y ∈ Causal.Sing 𝐆 𝐗 N → y ∈ L} ∈ 𝓝 z := by
      obtain ⟨e, B, hB, hzB, -, -, hBr⟩ := Causal.SingularCauchyCausal.exists_time_eq hiso hφ hφS (hLS z hz)
      filter_upwards [hB.mem_nhds hzB] with y hy hyS
      obtain ⟨t, -, rfl⟩ := hz
      rcases le_total (e (φ t s)).1 (e y).1 with h | h
      · obtain ⟨u, -, rfl⟩ := hBr _ hzB y hy (hφS s hsing t) hyS h
        rw [← Flow.map_add]; exact horb _
      · obtain ⟨u, -, hu⟩ := hBr y hy _ hzB hyS (hφS s hsing t) h
        have h3 : φ (-u) (φ u y) = y := by rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
        rw [hu, ← Flow.map_add] at h3
        rw [← h3]; exact horb _
    filter_upwards [h2, hO.mem_nhds (hSO (hLS z hz))] with y b c using ⟨b, c⟩
  obtain ⟨K, hK, hLK, hKG⟩ := exists_compact_between hLc isOpen_interior fun z hz => mem_interior_iff_mem_nhds.2 (hnhds z hz)
  have hKG' : ∀ y ∈ K, (y ∈ Causal.Sing 𝐆 𝐗 N → y ∈ L) ∧ y ∈ O := fun y hy =>
    (interior_subset (hKG hy) : y ∈ {y | (y ∈ Causal.Sing 𝐆 𝐗 N → y ∈ L) ∧ y ∈ O})
  have hs00 : R s = 0 := (hOR s (hSO hsing)).2.2 hsing
  have hsLm : s ∈ L := by simpa [Flow.map_zero_apply] using horb 0
  -- `R ≥ m > 0` on the frontier of `K`
  obtain ⟨m, hm, hmE⟩ : ∃ m, 0 < m ∧ ∀ y ∈ K \ interior K, m ≤ R y := by
    have hE : IsCompact (K \ interior K) := hK.diff isOpen_interior
    rcases (K \ interior K).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun y hy => absurd (h ▸ hy) (notMem_empty y)⟩
    · obtain ⟨y₀, hy₀, hmin⟩ := hE.exists_isMinOn h hRc.continuousOn
      obtain ⟨h2, h3⟩ := hKG' y₀ hy₀.1
      refine ⟨R y₀, (hOR y₀ h3).1.lt_of_ne fun h => hy₀.2 (hLK (h2 ((hOR y₀ h3).2.1 h.symm))), fun y hy => hmin hy⟩
  -- a regular point near `s`
  obtain ⟨x, ⟨hxK, hxm⟩, hxS⟩ : ∃ x, (x ∈ interior K ∧ R x < m) ∧ x ∉ Causal.Sing 𝐆 𝐗 N := by
    by_contra hcon
    push Not at hcon
    have hopen : IsOpen (interior K ∩ R ⁻¹' Iio m) := isOpen_interior.inter (isOpen_Iio.preimage hRc)
    have : s ∈ interior (Causal.Sing 𝐆 𝐗 N) :=
      mem_interior.2 ⟨_, fun y hy => hcon y hy, hopen, hLK hsLm, by
        show R s < m
        rw [hs00]; exact hm⟩
    rw [(Causal.isSkeletal_sing 𝐆 𝐗 N).interior_eq_empty] at this
    exact this
  have hxR : R x ≠ 0 := fun h => hxS ((hOR x (hKG' x (interior_subset hxK)).2).2.1 h)
  -- its orbit stays in `K`, at the same radius
  have hstay : ∀ t, φ t x ∈ K ∧ R (φ t x) = R x := by
    have hcont : Continuous fun t => φ t x := φ.continuous continuous_id continuous_const
    have hcl : IsClosed {t | φ t x ∈ K ∧ R (φ t x) = R x} :=
      (hK.isClosed.preimage hcont).inter (isClosed_eq (hRc.comp hcont) continuous_const)
    have hop : IsOpen {t | φ t x ∈ K ∧ R (φ t x) = R x} := by
      refine isOpen_iff_mem_nhds.2 fun t ht => ?_
      have hint : φ t x ∈ interior K := by
        by_contra h
        have := hmE _ ⟨ht.1, h⟩
        rw [ht.2] at this
        exact absurd hxm (not_lt.2 this)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
      refine mem_of_superset (Metric.ball_mem_nhds t hδ) fun t' ht' => ?_
      have hOt : ∀ r ∈ uIcc t t', φ r x ∈ interior K := fun r hr =>
        hsub ((convex_ball t δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) ht' hr)
      refine ⟨interior_subset (hOt t' right_mem_uIcc), ?_⟩
      rw [← ht.2]
      rcases le_total t t' with h | h
      · exact hkeep x t t' h fun r hr => (hKG' _ (interior_subset (hOt r (Icc_subset_uIcc hr)))).2
      · exact (hkeep x t' t h fun r hr => (hKG' _ (interior_subset (hOt r (Icc_subset_uIcc' hr)))).2).symm
    have huniv := IsClopen.eq_univ (⟨hcl, hop⟩ : IsClopen {t | φ t x ∈ K ∧ R (φ t x) = R x})
      ⟨0, by rw [mem_setOf_eq, Flow.map_zero_apply]; exact ⟨interior_subset hxK, rfl⟩⟩
    exact fun t => huniv.ge (mem_univ t)
  -- so it stays in a compact set of regular points
  refine false_of_orbit_subset hφ hs (K := K ∩ R ⁻¹' {R x}) (hK.inter_right (isClosed_singleton.preimage hRc)) (fun y hy => ?_) hstay
  by_contra hyA
  have hyS : y ∈ Causal.Sing 𝐆 𝐗 N := (hA hyA).1
  exact hxR ((show R y = R x from hy.2).symm.trans ((hOR y (hKG' y hy.1).2).2.2 hyS))

/-- `btzlem:btz_extension_manifolds_strongly_causal` (`BTZ_1.tex:1026–1029`): `ι : M₀ → M₁` a BTZ-extension of `𝔼_{≥0}`-manifolds; if `M₀` is
strongly causal then `M₁` is causal: `≤` is an order on it. -/
theorem btzlem_isCausal_of_stronglyCausal (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι)
    (hs : C.StronglyCausal) : D.IsCausal := by
  have hV := stronglyCausalOn_range hC hD hι.2 hι.1.injective (V := ⟨range ι, (isOpenEmbedding hC hD hι.2 hι.1.injective).isOpen_range⟩) rfl hs
  exact E0AbsMax.btzExt_isCausal_of_stronglyCausalOn (singularFlatAxioms hD) hι.3 hV (noCausalLoopIn_sing_zero hD hι.3 hV)

/-- The same, with strong causality in the words of l.225: the topology of `M₀` has a basis of causally convex open sets. -/
theorem btzlem_isCausal_of_basis (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι) {B : Set (Set M)}
    (hB : IsTopologicalBasis B) (hc : ∀ V ∈ B, IsSegmentConvex C V) : D.IsCausal :=
  btzlem_isCausal_of_stronglyCausal hC hD hι (stronglyCausal_of_basis hC fun p U hU => by
    obtain ⟨V, hV, hpV, hVU⟩ := hB.mem_nhds_iff.1 hU
    exact ⟨V, hB.isOpen hV, hpV, hVU, hc V hV⟩)

/-- `btzcor:GH_causal` (`BTZ_1.tex:1038–1039`): any BTZ-extension of a globally hyperbolic `𝔼_{≥0}`-manifold is causal. -/
theorem btzcor_GH_causal (hC : IsSpacetime C) (hD : IsSpacetime D) (hι : EGeZeroExtensions.IsBTZEmbedding ι) (hG : C.GloballyHyperbolic) :
    D.IsCausal :=
  haveI := hC.t2
  btzlem_isCausal_of_stronglyCausal hC hD hι (hG.stronglyCausal (singularFlatAxioms hC).tarentin)

/-! ## 5. Two instances -/

omit [SingularGXStructure 𝐆 𝐗 N] in
/-- An open set of a strongly causal spacetime is strongly causal. -/
theorem stronglyCausal_open (hs : D.StronglyCausal) (W : Opens N) : (openCausality D W).StronglyCausal := by
  have hle : ∀ x y : W, (openCausality D W).le ⊤ x y → D.le ⊤ x y := fun x y h => D.le_mono le_top h
  intro p U hU
  obtain ⟨V, hV, hVU, -, hc⟩ := hs p (Subtype.val '' U) (W.isOpen.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hU)
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, fun x hx => ?_, fun _ _ => trivial, fun x hx y hy z hz => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hVU hx
    rwa [← Subtype.ext hyx]
  · obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
    exact hc _ hx _ hy (Causal.Causality.mem_diamond.2 ⟨hle _ _ h1, hle _ _ h2⟩)

/-- Taking off BTZ points from an `𝔼_{≥0}`-manifold leaves an `𝔼_{≥0}`-manifold, and the inclusion is a BTZ-embedding. -/
theorem isBTZEmbedding_val (W : Opens N) (hW : (W : Set N)ᶜ ⊆ singType N 0) : EGeZeroExtensions.IsBTZEmbedding (Subtype.val : W → N) :=
  ⟨IsEmbedding.subtypeVal, isAEMorphism_opensSingular_val W, by rwa [show range (Subtype.val : W → N) = (W : Set N) from Subtype.range_coe]⟩

/-- **The two sides of l.1002, near any BTZ point** `p₀` of a globally hyperbolic `M₁`. Take a BTZ point `p < p₀`. The part `W₁` of `M₁` out of `J⁻(p)` is
globally hyperbolic and causally convex, and contains `p₀`. The part `W₂` of `M₁` out of `{p₀}` contains `p`; it is strongly causal, but neither
causally convex nor globally hyperbolic. Only BTZ points are taken off. -/
theorem exists_opens (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) {p₀ : N} (hp₀ : p₀ ∈ singType N 0) :
    ∃ W₁ W₂ : Opens N, (W₁ : Set N)ᶜ ⊆ singType N 0 ∧ (W₂ : Set N)ᶜ ⊆ singType N 0 ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊤ ∧
      ((W₁ : Set N) ∩ singType N 0).Nonempty ∧ ((W₂ : Set N) ∩ singType N 0).Nonempty ∧
      IsSegmentConvex D (W₁ : Set N) ∧ (openCausality D W₁).GloballyHyperbolic ∧
      ¬ IsSegmentConvex D (W₂ : Set N) ∧ ¬ (openCausality D W₂).GloballyHyperbolic ∧ (openCausality D W₂).StronglyCausal := by
  haveI := hD.t2
  have hS := singularFlatAxioms hD
  obtain ⟨⟨u, -, hu⟩, -⟩ := hS.singularPastAt p₀ hp₀
  obtain ⟨hp1, hp2⟩ := hu 0
  have hp0 := hS.mem_sing_zero_of_le hp₀ hp1
  set p := u 0
  let W₁ : Opens N := ⟨(D.Jminus ⊤ {p})ᶜ, (hG.isClosed_Jminus_singleton hS.tarentin p).isOpen_compl⟩
  let W₂ : Opens N := ⟨{p₀}ᶜ, isOpen_compl_singleton⟩
  have hm : ∀ x, x ∈ W₁ ↔ ¬ D.le ⊤ x p := fun x => by show ¬ x ∈ D.Jminus ⊤ {p} ↔ _; simp
  have h1 : (W₁ : Set N)ᶜ ⊆ singType N 0 := fun x hx => hS.mem_sing_zero_of_le hp0 (not_not.1 fun h => hx ((hm x).2 h))
  have h2 : (W₂ : Set N)ᶜ ⊆ singType N 0 := fun x hx => by
    have : x = p₀ := not_not.1 hx
    exact this ▸ hp₀
  have hpW₂ : p ∈ W₂ := hp2
  have hc1 : IsSegmentConvex D (W₁ : Set N) := (isSegmentConvex_iff hD).2 ⟨fun _ _ => trivial, fun x hx y _ z hz =>
    (hm z).2 fun h => (hm x).1 hx (D.le_trans (Causal.Causality.mem_diamond.1 hz).1 h)⟩
  have hc2 : ¬ IsSegmentConvex D (W₂ : Set N) := fun h => by
    obtain ⟨q, hq, hq0⟩ := E0AbsMax.exists_lt_notMem_sing hS p₀
    have hqW : q ∈ W₂ := fun h => hq0 ((show q = p₀ from h) ▸ hp₀)
    exact ((isSegmentConvex_iff hD).1 h).2 p hpW₂ q hqW (Causal.Causality.mem_diamond.2 ⟨hp1, D.le_of_lt hq⟩) rfl
  have hsp : ∀ W : Opens N, IsSpacetime (openCausality D W) := fun W => isSpacetime_opens hD W (hS.causallyArcConnected.absolutelyMinimalOn_all W)
  have hr : ∀ W : Opens N, range (Subtype.val : W → N) = (W : Set N) := fun W => Subtype.range_coe
  refine ⟨W₁, W₂, h1, h2, fun h => ?_, fun h => ?_, ⟨p₀, (hm p₀).2 fun h => hp2 (hG.1 hp1 h), hp₀⟩, ⟨p, hpW₂, hp0⟩, hc1, ?_, hc2, fun h => hc2 ?_,
    stronglyCausal_open (hG.stronglyCausal hS.tarentin) W₂⟩
  · exact (hm p).1 (h ▸ Opens.mem_top p) (D.le_refl trivial)
  · exact (h ▸ Opens.mem_top p₀ : p₀ ∈ W₂) rfl
  · exact btzrem_embedding_globallyHyperbolic (hsp W₁) hD (isBTZEmbedding_val W₁ h1).1 (isBTZEmbedding_val W₁ h1).2 hG ((hr W₁).symm ▸ hc1)
  · exact hr W₂ ▸ btzlem_BTZext_caus_conv_b (hsp W₂) hD (isBTZEmbedding_val W₂ h2) h

/-- **An instance of the hypotheses of the four rows**, for `α > 0`, `α ≠ 2π`: BTZ-extensions `W₁ → N` and `W₂ → N` of `𝔼_{≥0}`-manifolds with massive
points of type `α` and BTZ points, both not onto. `N` and `W₁` are globally hyperbolic, `W₁` causally convex in `N`. `W₂` is strongly causal, not
causally convex in `N`, not globally hyperbolic. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (W₁ W₂ : Opens N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧
      (IsSpacetime (openCausality D W₁) ∧ EGeZeroExtensions.IsBTZEmbedding (Subtype.val : W₁ → N) ∧ ¬ Surjective (Subtype.val : W₁ → N) ∧
        (singType W₁ α).Nonempty ∧ (singType W₁ 0).Nonempty ∧
        IsSegmentConvex D (range (Subtype.val : W₁ → N)) ∧ (openCausality D W₁).GloballyHyperbolic) ∧
      (IsSpacetime (openCausality D W₂) ∧ EGeZeroExtensions.IsBTZEmbedding (Subtype.val : W₂ → N) ∧ ¬ Surjective (Subtype.val : W₂ → N) ∧
        (singType W₂ α).Nonempty ∧ (singType W₂ 0).Nonempty ∧
        ¬ IsSegmentConvex D (range (Subtype.val : W₂ → N)) ∧ ¬ (openCausality D W₂).GloballyHyperbolic ∧ (openCausality D W₂).StronglyCausal) := by
  obtain ⟨N, _, _, D, hD, hG, -, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := EGeZeroCausality.exists_instance h0 h2
  obtain ⟨W₁, W₂, h1, h2, h3, h4, ⟨b₁, h5, h5'⟩, ⟨b₂, h6, h6'⟩, h7, h8, h9, h10, h11⟩ := exists_opens hD hG hb
  haveI := hD.isEManifold.locallyConnectedSpace
  have hsp : ∀ W : Opens N, IsSpacetime (openCausality D W) := fun W =>
    isSpacetime_opens hD W ((singularFlatAxioms hD).causallyArcConnected.absolutelyMinimalOn_all W)
  have hr : ∀ W : Opens N, range (Subtype.val : W → N) = (W : Set N) := fun W => Subtype.range_coe
  have hty : ∀ (W : Opens N) (β : ℝ) (x : N) (hx : x ∈ W), x ∈ singType N β → (singType W β).Nonempty := fun W β x hx h =>
    haveI := (hsp W).isEManifold.locallyConnectedSpace
    ⟨⟨x, hx⟩, (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal).1 h⟩
  have hsur : ∀ W : Opens N, W ≠ ⊤ → ¬ Surjective (Subtype.val : W → N) := fun W hW h => hW (Opens.ext (by
    rw [← hr W, h.range_eq]; rfl))
  have hmass : ∀ W : Opens N, (W : Set N)ᶜ ⊆ singType N 0 → a ∈ W := fun W hW => by_contra fun h => h0.ne' (ha.2.unique (hW h).1 (hW h).2)
  exact ⟨N, _, _, D, W₁, W₂, hD, hG,
    ⟨hsp W₁, isBTZEmbedding_val W₁ h1, hsur W₁ h3, hty W₁ α a (hmass W₁ h1) ha, hty W₁ 0 b₁ h5 h5', (hr W₁).symm ▸ h7, h8⟩,
    ⟨hsp W₂, isBTZEmbedding_val W₂ h2, hsur W₂ h4, hty W₂ α a (hmass W₂ h2) ha, hty W₂ 0 b₂ h6 h6', (hr W₂).symm ▸ h9, h10, h11⟩⟩

end EGeZeroExtensionCausality

end GX
