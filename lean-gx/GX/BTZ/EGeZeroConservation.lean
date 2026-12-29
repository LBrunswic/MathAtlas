import GX.BTZ.EGeZeroCaps

/-!
# btz § 5.4, l.1582, and its copy l.339: Cauchy-completeness and Cauchy-maximality are conserved by BTZ-extensions

`papers/btz/legacy/labeled/BTZ_1.tex`. Targets `T-btz-cauchy-conservation` and `T-btz-cauchy-step2-max`. 0 `sorry`, standard axioms, no hypothesis stands for a theorem.
* **`btzthm:BTZ_Cauchy-completness`** — l.1582–1589: `btzthm_BTZ_Cauchy_completness`; « globally hyperbolic » as in DEC-358, said of the extension in (ii) too (DEC-369).
* **`btzthm:BTZ_Cauchy-completness_intro`** — l.339–346: the same sentence, the same theorem.

> Let $M$ be a globally hyperbolic $\mass{\geq0}$-manifold. The following a then equivalent: (i) $\reg_{>0}(M)$ is Cauchy-complete and Cauchy-maximal; (ii) there exists a
> BTZ-extension of $M$ which is Cauchy-complete and Cauchy-maximal; (iii) $\BTZext(M)$ is Cauchy-complete and Cauchy-maximal. (l.1583–1588; l.340–345)

## Main declarations

* `btzthm_BTZ_Cauchy_completness`: the theorem, for any maximal BTZ-extension `D` of `M`. `btzthm_BTZ_Cauchy_completness'`: with no `D` given; (iii) for one maximal
  extension, and for all, are two items, and such an extension exists.
* `reg_of_extension`, (ii) ⇒ (i), and `btzExt_of_reg`, (i) ⇒ (iii), with the surfaces: the one obtained is the given one near each massive point (DEC-365 (c)),
  and `τ` = constant near each BTZ point.
* `surjective_of_cauchy`, `isCauchyMaximal_of_btz`: Step 2, second half, `M₂ = M₁`, for every Cauchy extension `M₂` of `M₁` (l.1611).
* `surface_of_iso`, `isCauchyMaximal_of_iso`, `isSurfaceAt_comap`: the notions pass through an isomorphism.
* `exists_instance`, `exists_instance_btz`, `exists_instance_infinite` (infinitely many BTZ lines): the three items hold; `exists_instance_false`: none does.

## The proof

(iii) ⇒ (ii): `D` itself. (ii) ⇒ (i): `M → N` restricts to an isomorphism of `reg_{>0}(M)` onto `reg_{>0}(N)`, and `GX.EGeZeroRegComplete.btzprop_reg_complete` is applied to
`N`. (i) ⇒ (iii): `D` is a maximal BTZ-extension of `M₀ = reg_{>0}(M)` too, by composition. It is Cauchy-complete by `GX.EGeZeroCaps.exists_capped`, and
Cauchy-maximal by `isCauchyMaximal_of_btz`, as follows.

Let `j : M₁ → M₂` be a Cauchy embedding and `V = reg_{>0}(M₂)`, open and causally convex. `M₀ → V` is a Cauchy embedding: an inextensible curve of `V` that meets `M₀`
crosses `Σ₀`; one that does not misses `j(M₁)`, so it stays on one side of `j(S₁)`, `S₁` any Cauchy surface of `M₁`. If it is after, its past from a point `y` is in
`(J⁺(j S₁) ∩ J⁻(y)) ∖ j(M₁)`, compact, and in `V`: a BTZ point after `j(s)`, `s ∈ S₁`, is on the line of `s` above it, and `s` is the vertex of a spear of `M₁` (Step 1),
so it is in `j(M₁)`. If it is before, `J⁻(j S₁) ∩ J⁺(y)` has no BTZ point, `y` being none. No curve stays in a compact set. So `V = M₀`, `M₀` being Cauchy-maximal; `M₂` is a
BTZ-extension of `M₁`, and `j` is onto. The printed proof uses here that `Σ₀` and `Σ₁` agree off the spears, and the corollary of l.910 on intersections: neither is needed.

## Hypothesis checklist

| paper | here |
|---|---|
| `M` an `𝔼_{≥0}`-manifold | ✓ `GX.EGeZeroBridge.IsSpacetime C`; connected or not |
| globally hyperbolic (l.224) | ⚠ reading (DEC-358): causal, with compact diamonds, for `M` and the extensions |
| `reg_{>0}(M)` (l.273, l.596) | ✓ an open set `O` equal to `regType M {β \| 0 < β}`, with the structure and the causality of `M` |
| Cauchy-complete (l.227) | ✓ `GX.SmoothCauchy.IsSmoothCauchyComplete`, smooth at the singular points too, in the three items (DEC-365 (b)) |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal`; for `reg_{>0}(M)` among the `𝔼_{>0}`-manifolds, which has no effect (`GX.E0Class.isCauchyMaximal_iff_of_subset`) |
| a BTZ-extension of `M` (l.325) | ⚠ reading: `GX.EGeZeroBridge.IsBTZEmbedding`, which says that `N` is globally hyperbolic (DEC-369); see SCOPE |
| `BTZext(M)` (l.331–334) | ✓ any globally hyperbolic BTZ-extension that is BTZ-maximal (DEC-362 (b)); one exists, `GX.EGeZeroBridge.btz_ext_nonneg` |

## SCOPE (disclosed)

* In (ii) the extension is globally hyperbolic. L.325 does not say it, but l.227 and l.233 define « Cauchy-complete » and « Cauchy-maximal » for such manifolds, and by l.224
  a manifold with a Cauchy surface is one. Only (ii) ⇒ (i) takes it as a hypothesis; for (i) ⇒ (ii) it is more than printed. With the form of DEC-358 that a Cauchy surface
  is enough is `Causal.SingularBTZMaximalPaper.gh_iff`, in the scaffold of lean-causal; there the theorem with l.325 word for word compiles
  (`campaign/T-btz-cauchy-step2-surface/AUDIT-1.json`, probe_l325).
* « Space-like » is asked at the regular points only (DEC-365 (c)); the last clauses of `reg_of_extension` and `btzExt_of_reg` carry any condition on the germ
  at a massive point, and `btzExt_of_reg` gives the germ at a BTZ point, horizontal.
* The carriers are in `Type`, as in `IsCauchyMaximal`. The first three instances are not connected.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroConservation

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroBluntInside
open EGeZeroSpears (none_ne_twoPi)
open EGeZeroAddParam (HasSpearChart IsSurface IsSurfaceAt)
open SmoothCauchy (IsSmoothCauchyComplete)
open CuspCauchy (IsSmoothCauchySurface IsMetricallyComplete)
open E0Class (IsCauchyMaximal IsCauchyEmb)

/-! ## 1. Step 2, second half: `M₂ = M₁` -/

section Max

variable {M₀ M₁ : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] [TopologicalSpace M₁] [SingularGXStructure 𝐆 𝐗 M₁]
  {C₀ : Causal.Causality M₀} {C₁ : Causal.Causality M₁} {ι : M₀ → M₁}
  {Y : Type} [TopologicalSpace Y] [SingularGXStructure 𝐆 𝐗 Y] {D : Causal.Causality Y} {j : M₁ → Y}

/-- A BTZ point of `M₂` above a BTZ point of `M₁` that is the vertex of a spear of `M₁` is in `M₁`. -/
theorem mem_range_of_le_btz (hD : IsSpacetime D) (hj : E0Class.IsCauchyEmb C₁ D j) {p : M₁} (hp : HasSpearChart p) {a : Y}
    (ha : a ∈ singType Y 0) (hpa : D.le ⊤ (j p) a) : a ∈ range j := by
  obtain ⟨v, R, e, hR, he, hsub, rfl⟩ := hp
  obtain ⟨W, f, hW, hf, hfo, hfe⟩ := CuspCauchy.exists_param he
  have hsW : EGeZeroSpears.spear v R ⊆ W := by
    rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear v R) => hsub hx
  haveI := (isSpacetime_model none).isEManifold.locallyConnectedSpace
  haveI := W.isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have h := EGeZeroSpears.isSpearNbhd_of_chart hD hj.globallyHyperbolic_target (hj.isAEMorphism.comp hf) (hj.isOpenEmbedding.comp hfo) hR hsW
  have hv : (j ∘ f) ⟨EGeZeroSpears.vertex v, hsW (EGeZeroSpears.vertex_mem_spear hR.le le_rfl)⟩ = j (e.symm (v, 0)) := by
    rw [comp_apply, hfe, EGeZeroSpears.co_vertex]
  rw [hv] at h
  by_cases hne : a = j (e.symm (v, 0))
  · exact ⟨_, hne.symm⟩
  have hc := (singularFlatAxioms hD).Jminus_subset_component ha hpa
  have ha' : a ∈ connectedComponentIn (Sing 𝐆 𝐗 Y) (j (e.symm (v, 0))) := by
    have h0 : j (e.symm (v, 0)) ∈ connectedComponentIn (Sing 𝐆 𝐗 Y) a := by rwa [connectedComponentIn_sing hD.isEManifold ha]
    rw [← connectedComponentIn_eq h0]; exact mem_connectedComponentIn ha.1
  obtain ⟨x, -, hx⟩ := interior_subset (subset_interior_iff_mem_nhdsSet.2 h.mem_nhdsSet ⟨ha', hpa, hne⟩)
  exact ⟨f x, hx⟩

/-- **`M₂ = M₁`** (l.1611), for every Cauchy extension `M₂` of `M₁`. -/
theorem surjective_of_cauchy (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁)
    (hD : IsSpacetime D) (hj : E0Class.IsCauchyEmb C₁ D j) : Surjective j := by
  haveI := hD.t2; haveI := hD.isEManifold.locallyConnectedSpace
  haveI := h₀.isEManifold.locallyConnectedSpace; haveI := h₁.isEManifold.locallyConnectedSpace
  have hG := hj.globallyHyperbolic_target
  have hA := singularFlatAxioms hD
  let A : Opens Y := ⟨range j, hj.isOpenEmbedding.isOpen_range⟩
  have h := isInner h₀ hE h₁ hι hD hj (A := A) rfl
  let V : Opens Y := ⟨(singType Y 0)ᶜ, (isClosed_singType hD.isEManifold 0).isOpen_compl⟩
  have hVs := EGeZeroTube.isSpacetime_open hD V
  have hVc : D.CausallyConvexIn (V : Set Y) ⊤ := ⟨subset_univ _, fun a ha b _ y hy h0 =>
    ha (hA.mem_sing_zero_of_le h0 (Causal.Causality.mem_diamond.1 hy).1)⟩
  have hVG := EGeZeroTube.globallyHyperbolic_open hD hG hVc
  haveI := hVs.t2
  have hleV : ∀ a b : V, (openCausality D V).le ⊤ a b ↔ D.le ⊤ (a : Y) b := EGeZeroTube.le_opens_iff hD hVc
  let kV : M₀ → V := fun m => ⟨j (ι m), ((h.mem_range_iff _).1 ⟨m, rfl⟩).2⟩
  have hmor : IsAEMorphism 𝐆 𝐗 kV := isAEMorphism_of_val_comp V h.mor
  have hemb : IsOpenEmbedding kV := IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal h.emb
  obtain ⟨S₀, hS₀⟩ := exists_isCauchySurface h₀ hι.globallyHyperbolic_source
  obtain ⟨S₁, hS₁⟩ := exists_isCauchySurface h₁ hι.globallyHyperbolic_target
  have hS := EGeZeroTube.image_cauchy h₁ hD hj hS₁
  have hside := EGeZeroTube.cauchySide hD hG hS
  obtain ⟨-, hJp, hJm, hcov, hint⟩ := CuspCauchy.cauchy_facts hD hG hS
  have hac := EGeZeroTube.isAcausal h₀ hι.globallyHyperbolic_source hS₀
  -- the BTZ points above `Σ₁` are in `M₁`
  have hsp : ∀ a ∈ singType Y 0, a ∈ D.Jplus ⊤ (j '' S₁) → a ∈ range j := by
    rintro a ha ⟨_, ⟨s, -, rfl⟩, hsa⟩
    exact mem_range_of_le_btz hD hj (hasSpearChart h₀ hE hc hmax h₁ hι hmax₁
      ((EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hj.isAEMorphism hj.isOpenEmbedding).1 (hA.mem_sing_zero_of_le ha hsa))) ha hsa
  have hcau : E0Class.IsCauchyEmb C₀ (openCausality D V) kV := by
    refine ⟨h.gh_source, hVG, hmor, hemb, S₀, hS₀, ?_⟩
    let B : Opens V := ⟨range kV, hemb.isOpen_range⟩
    have hB : (openCausality D V).IsCauchySurfaceOn B (kV '' S₀) :=
      (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism h₀ hVs hmor hemb.injective) hemb.injective.injOn (V := ⊤) le_rfl (U := B)
        (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ S₀)).1 hS₀
    intro I c hc'
    have hple : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (openCausality D V).le ⊤ (c s) (c t) := fun s hs t ht hst => hc'.1.le_of_le hs ht hst
    have hex : ∃ s ∈ I, c s ∈ kV '' S₀ := by
      by_cases hmeet : ∃ t₀ ∈ I, c t₀ ∈ B
      · obtain ⟨t₀, ht₀, hB₀⟩ := hmeet
        obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hB _ c
          (Causal.Causality.inextensible_ordConnectedComponent_of_le (U := ⊤) (fun x y h₁ h₂ => hVG.1 h₁ h₂) le_top hc' ht₀ hB₀)
        exact ⟨s, (ordConnectedComponent_subset hs).1, hsS⟩
      exfalso
      push Not at hmeet
      have hout : ∀ s ∈ I, (c s : Y) ∉ range j := fun s hs hr => hmeet s hs (by
        obtain ⟨m, hm⟩ := (h.mem_range_iff _).2 ⟨hr, (c s).2⟩
        exact ⟨m, Subtype.ext hm⟩)
      obtain ⟨t₀, ht₀⟩ := hc'.1.nonempty
      have hAV := singularFlatAxioms hVs
      have hS0 : ∀ s ∈ I, (c s : Y) ∉ j '' S₁ := fun s hs h' => hout s hs (image_subset_range _ _ h')
      have hcomp : ∀ K : Set Y, IsCompact K → K \ range j ⊆ V → IsCompact ((Subtype.val : V → Y) ⁻¹' (K \ range j)) := fun K hK hKV =>
        V.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' (hK.diff hj.isOpenEmbedding.isOpen_range) (by rwa [Subtype.range_coe])
      have hleave := fun K hK => hc'.forall_notMem_of_isCompact hAV.causallyArcConnected hVG.1 (hVG.stronglyCausal hAV.tarentin)
        (fun x => hVG.isClosed_Jplus_singleton hAV.tarentin x) (fun x => hVG.isClosed_Jminus_singleton hAV.tarentin x) hAV.Jminus_ne_singleton
        hAV.Jplus_ne_singleton (K := K) hK
      have hcD : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → D.le ⊤ (c s : Y) (c t) := fun s hs t ht hst => (hleV _ _).1 (hple s hs t ht hst)
      -- a curve that misses `Σ₁` stays on one side
      have hone : (∀ s ∈ I, (c s : Y) ∈ D.Jplus ⊤ (j '' S₁)) ∨ ∀ s ∈ I, (c s : Y) ∈ D.Jminus ⊤ (j '' S₁) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨s, hs, h1⟩, t, ht, h2⟩ := hcon
        have h1' := (hcov (c s)).resolve_left h1
        have h2' := (hcov (c t)).resolve_right h2
        have hcI : ContinuousOn (fun u => (c u : Y)) (uIcc s t) := continuous_subtype_val.comp_continuousOn (by
          rw [uIcc]
          exact hc'.1.continuousOn_Icc (by rcases min_choice s t with h' | h' <;> rw [h'] <;> assumption)
            (by rcases max_choice s t with h' | h' <;> rw [h'] <;> assumption))
        obtain ⟨u, hu, hu1, hu2⟩ := isPreconnected_closed_iff.1 (isPreconnected_uIcc.image _ hcI) _ _ hJp hJm (fun y _ => hcov y)
          ⟨_, ⟨t, right_mem_uIcc, rfl⟩, h2'⟩ ⟨_, ⟨s, left_mem_uIcc, rfl⟩, h1'⟩
        obtain ⟨u, hu, rfl⟩ := hu
        exact hS0 u (hc'.1.ordConnected.uIcc_subset hs ht hu) (hint _ hu1 hu2)
      rcases hone with hp | hm
      · obtain ⟨-, s₁, hs₁, hl⟩ := hleave _ (hcomp _ (hside.isCompact_future (c t₀)) fun a ha h0 => ha.2 (hsp a h0 ha.1.1))
        have hmI : min s₁ t₀ ∈ I := by rcases min_choice s₁ t₀ with h' | h' <;> rw [h'] <;> assumption
        exact hl _ hmI (min_le_left _ _) ⟨⟨hp _ hmI, _, rfl, hcD _ hmI _ ht₀ (min_le_right _ _)⟩, hout _ hmI⟩
      · obtain ⟨⟨s₁, hs₁, hl⟩, -⟩ := hleave _ (hcomp _ (hside.isCompact_past (c t₀)) fun a ha h0 => (c t₀).2 (by
          obtain ⟨_, rfl, h1⟩ := ha.1.2
          exact hA.mem_sing_zero_of_le h0 h1))
        have hmI : max s₁ t₀ ∈ I := by rcases max_choice s₁ t₀ with h' | h' <;> rw [h'] <;> assumption
        exact hl _ hmI (le_max_left _ _) ⟨⟨hm _ hmI, _, rfl, hcD _ ht₀ _ hmI (le_max_right _ _)⟩, hout _ hmI⟩
    have huniq : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → c s ∈ kV '' S₀ → c t ∈ kV '' S₀ → c s = c t := by
      rintro s hs t ht hst ⟨m, hm, hms⟩ ⟨m', hm', hmt⟩
      have h1 := (hleV _ _).1 (hple s hs t ht hst)
      rw [← hms, ← hmt] at h1
      rw [← hms, ← hmt, hac _ hm _ hm' ((h.le_iff _ _).1 h1)]
    obtain ⟨s, hs, h1⟩ := hex
    refine ⟨c s, ⟨⟨s, hs, rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    rcases le_total s t with h' | h'
    · exact (huniq s hs t ht h' h1 h2).symm
    · exact huniq t ht s hs h' h2 h1
  -- `reg_{>0}(M₂) = M₀`, and `M₂` is a BTZ-extension of `M₁`
  have hVE : BTZType.IsEManifold V {β | 0 < β} := fun x hx => by
    obtain ⟨α, hα, hxα⟩ := hVs.isEManifold x hx
    rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
    · exact ⟨α, h0, hxα⟩
    · exact absurd (mem_singType_image (isAEMorphism_opensSingular_val V) V.isOpen.isOpenEmbedding_subtypeVal ⟨hx, hxα⟩) x.2
  have hsurj := hmax V (openCausality D V) kV hVs hVE hcau
  refine hmax₁ Y D j hD ⟨hj.globallyHyperbolic_source, hG, hj.isAEMorphism, hj.isOpenEmbedding.injective, fun y hy => by_contra fun h0 => hy ?_⟩
  obtain ⟨m, hm⟩ := hsurj ⟨y, h0⟩
  exact ⟨ι m, congrArg Subtype.val hm⟩

/-- **`M₁` is Cauchy-maximal**, half of (iii) of l.1587. -/
theorem isCauchyMaximal_of_btz (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁) :
    E0Class.IsCauchyMaximal C₁ {α | 0 ≤ α} := fun _ _ _ _ _ hD _ hj => surjective_of_cauchy h₀ hE hc hmax h₁ hι hmax₁ hD hj

end Max

/-! ## 2. Isomorphisms -/

section Transport

variable {X Z : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] [TopologicalSpace Z] [SingularGXStructure 𝐆 𝐗 Z]
  {B : Causal.Causality X} {E : Causal.Causality Z}

/-- « `C^n` surface near `y` » passes through an open embedding that is a morphism. -/
theorem isSurfaceAt_comap {n : ℕ∞} (hn : 1 ≤ n) (hX : IsEGeZeroManifold X) {f : X → Z} (hf : IsAEMorphism 𝐆 𝐗 f) (hloc : IsOpenEmbedding f) {S : Set Z} {y : X}
    (h : EGeZeroAddParam.IsSurfaceAt n S (f y)) : EGeZeroAddParam.IsSurfaceAt n (f ⁻¹' S) y := by
  obtain ⟨a, e, he, hx, F, h1, h2, h3⟩ := h
  obtain ⟨e', ⟨b, he'⟩, hy⟩ := IsEGeZeroManifold.exists_chart hX y
  obtain ⟨h4, L, hL⟩ := diffeoAt_charts hf hloc.isLocalHomeomorph he' he hy hx
  have hp : (e ∘ f ∘ e'.symm) (e' y) = e (f y) := by simp only [comp_apply]; rw [e'.left_inv hy]
  have h1' : ContDiffAt ℝ n F ((e ∘ f ∘ e'.symm) (e' y)) := by rw [hp]; exact h1
  refine ⟨b, e', he', hy, fun q => F ((e ∘ f ∘ e'.symm) q), h1'.comp (e' y) (h4.of_le (by simp)), fun h0 => h2 ?_, ?_⟩
  · have h5 : HasFDerivAt (fun q => F ((e ∘ f ∘ e'.symm) q)) _ (e' y) := (h1'.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt.comp (e' y) hL
    rw [h5.fderiv, hp] at h0
    refine ContinuousLinearMap.ext fun w => ?_
    have := congrArg (fun T : (ℝ × ℂ) →L[ℝ] ℝ => T (L.symm w)) h0
    simpa using this
  · filter_upwards [hloc.continuous.continuousAt.eventually h3, e'.open_source.mem_nhds hy] with z hz hze
    simp only [comp_apply, mem_preimage]
    rw [hz, e'.left_inv hze]

/-- An isomorphism carries Cauchy surfaces back and forth. -/
theorem isCauchySurface_iff_of_iso (hB : IsSpacetime B) (hE : IsSpacetime E) (H : X ≃ₜ Z) (hH : IsAEMorphism 𝐆 𝐗 (H : X → Z)) (S : Set X) :
    B.IsCauchySurface S ↔ E.IsCauchySurface (H '' S) :=
  Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism hB hE hH H.injective) H.injective.injOn (V := ⊤) le_rfl (U := ⊤)
    (by show (univ : Set Z) = H '' univ; rw [image_univ, H.surjective.range_eq]) (subset_univ S)

/-- « Cauchy-maximal » passes through an isomorphism. -/
theorem isCauchyMaximal_of_iso {A : Set ℝ} (hB : IsSpacetime B) (hE : IsSpacetime E) (hG : E.GloballyHyperbolic) (H : X ≃ₜ Z) (hH : IsAEMorphism 𝐆 𝐗 (H : X → Z))
    (hmax : IsCauchyMaximal E A) : IsCauchyMaximal B A := by
  haveI := hB.isEManifold.locallyConnectedSpace; haveI := hE.isEManifold.locallyConnectedSpace
  intro P _ _ D ψ hD hP hψ
  have hH' : IsAEMorphism 𝐆 𝐗 (H.symm : Z → X) := IsAEMorphism.symm_of_homeomorph hH
  obtain ⟨S, hS, hS'⟩ := hψ.exists_cauchy
  refine (hmax P D (ψ ∘ H.symm) hD hP ⟨hG, hψ.globallyHyperbolic_target, hψ.isAEMorphism.comp hH', hψ.isOpenEmbedding.comp H.symm.isOpenEmbedding,
    H '' S, (isCauchySurface_iff_of_iso hB hE H hH S).1 hS, ?_⟩).of_comp
  rw [image_comp, ← image_comp H.symm H, H.symm_comp_self, image_id]; exact hS'

/-- An isomorphism carries back a smooth space-like complete Cauchy surface. -/
theorem surface_of_iso (hB : IsSpacetime B) (hE : IsSpacetime E) (H : X ≃ₜ Z) (hH : IsAEMorphism 𝐆 𝐗 (H : X → Z)) {S : Set Z}
    (h : IsSmoothCauchySurface E S ∧ IsSurface ∞ S ∧ IsMetricallyComplete S) :
    IsSmoothCauchySurface B (H ⁻¹' S) ∧ IsSurface ∞ (H ⁻¹' S) ∧ IsMetricallyComplete (H ⁻¹' S) := by
  haveI := hB.isEManifold.locallyConnectedSpace
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨(isCauchySurface_iff_of_iso hB hE H hH _).2 (by rw [H.image_preimage]; exact h1.cauchy), h1.spacelike.comap le_top hH H.isOpenEmbedding⟩, ?_,
    AbsMaxPrinted.isMetricallyComplete_preimage hH H.isOpenEmbedding (by rw [H.surjective.range_eq]; exact isClosed_univ) h3⟩
  exact fun x hx => isSurfaceAt_comap le_top hB.isEManifold hH H.isOpenEmbedding (h2 _ hx)

end Transport

/-! ## 3. The three items -/

section Assembly

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {O : Opens M}
  {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} {ι : M → N}

/-- `reg_{>0}(M) → N` is a BTZ-embedding, if `M → N` is one (l.1595–1596: the BTZ-extensions of `M` are extensions of `M₀`). -/
theorem isBTZEmbedding_comp_reg (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hO : (O : Set M) = regType M {β | 0 < β}) (hD : IsSpacetime D)
    (hι : EGeZeroBridge.IsBTZEmbedding C D ι) : EGeZeroBridge.IsBTZEmbedding (openCausality C O) D (ι ∘ (Subtype.val : O → M)) := by
  haveI := hM.isEManifold.locallyConnectedSpace
  haveI := (btzrem_reg_GH hM hG hO).2.1.isEManifold.locallyConnectedSpace
  refine ⟨(btzrem_reg_GH hM hG hO).1, hι.globallyHyperbolic_target, hι.isAEMorphism.comp (isAEMorphism_opensSingular_val O), hι.injective.comp Subtype.val_injective, ?_⟩
  intro y hy
  by_contra h0
  obtain ⟨x, rfl⟩ : y ∈ range ι := by_contra fun h => h0 (hι.compl_range_subset h)
  refine hy ⟨⟨x, ?_⟩, rfl⟩
  rw [← SetLike.mem_coe, hO, regType_pos_eq hM.isEManifold]
  exact fun hx => h0 (mem_singType_image hι.isAEMorphism (isOpenEmbedding_of_btz hM hD hι) hx)

/-- **(ii) ⇒ (i)** (l.1593), with the surface: `N` is a globally hyperbolic BTZ-extension of `M` that is Cauchy-maximal, and Cauchy-complete by `Σ`. Then
`reg_{>0}(M)` is Cauchy-maximal, and Cauchy-complete by a surface `Σ*` which is `Σ` near each massive point. -/
theorem reg_of_extension (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hO : (O : Set M) = regType M {β | 0 < β}) (hD : IsSpacetime D)
    (hι : EGeZeroBridge.IsBTZEmbedding C D ι) (hmax : IsCauchyMaximal D {α | 0 ≤ α}) {S : Set N} (hS : IsSmoothCauchySurface D S) (hS' : IsSurface ∞ S)
    (hc : IsMetricallyComplete S) : IsCauchyMaximal (openCausality C O) {β | 0 < β} ∧
      ∃ S₀ : Set O, (IsSmoothCauchySurface (openCausality C O) S₀ ∧ IsSurface ∞ S₀ ∧ IsMetricallyComplete S₀) ∧
        ∀ m : O, (m : M) ∈ Sing 𝐆 𝐗 M → ∀ᶠ z : O in 𝓝 m, z ∈ S₀ ↔ ι z ∈ S := by
  obtain ⟨g1, g2, g3, -⟩ := btzrem_reg_GH hM hG hO
  have hκ := isBTZEmbedding_comp_reg hM hG hO hD hι
  have hιo := isOpenEmbedding_of_btz hM hD hι
  obtain ⟨R, hR⟩ := exists_opens_regType hD
  obtain ⟨⟨r1, r2⟩, r3, r4, r5, r6⟩ := EGeZeroRegComplete.btzprop_reg_complete hD hι.globallyHyperbolic_target ⟨S, hS, hS', hc⟩ hmax hR
  have hmem : ∀ y, y ∈ R ↔ y ∈ range (ι ∘ (Subtype.val : O → M)) := fun y => by
    rw [mem_range_iff_of_btz g2 g3 hD hκ, ← SetLike.mem_coe, hR, regType_pos_eq hD.isEManifold]; rfl
  haveI := g2.isEManifold.locallyConnectedSpace
  haveI := hM.isEManifold.locallyConnectedSpace
  let φ : O → R := fun x => ⟨ι x, (hmem _).2 ⟨x, rfl⟩⟩
  have hφo : IsOpenEmbedding φ := IsOpenEmbedding.of_comp _ R.isOpen.isOpenEmbedding_subtypeVal (isOpenEmbedding_of_btz g2 hD hκ)
  have hφs : Surjective φ := fun y => by obtain ⟨x, hx⟩ := (hmem _).1 y.2; exact ⟨x, Subtype.ext hx⟩
  let H : O ≃ₜ R := (Equiv.ofBijective φ ⟨hφo.injective, hφs⟩).toHomeomorphOfIsInducing hφo.isInducing
  have hH : IsAEMorphism 𝐆 𝐗 (H : O → R) := isAEMorphism_of_val_comp R hκ.isAEMorphism
  obtain ⟨S₁, h1, h2, h3, h4⟩ := r6 S hS hS' hc
  refine ⟨isCauchyMaximal_of_iso g2 r1 r3 H hH ((E0Class.isCauchyMaximal_iff_of_subset (B := {α | 0 ≤ α}) r2 fun β (h : 0 < β) => h.le).1 r4),
    H ⁻¹' S₁, surface_of_iso g2 r1 H hH ⟨h1, h2, h3⟩, fun m hm => ?_⟩
  have h5 : ((H m : R) : N) ∈ Sing 𝐆 𝐗 N := fun h => hm ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hιo hι.isAEMorphism (m : M)).1 h)
  obtain ⟨h6, h7⟩ := h4 (H m) h5
  have h8 : ∀ᶠ z : R in 𝓝 (H m), z ∈ S₁ ↔ (z : N) ∈ S := by
    by_cases h9 : H m ∈ S₁
    · exact h7 h9
    · haveI := r1.t2; haveI := hD.t2
      have e1 := (CuspCauchy.isClosed_of_cauchy r1 r3 h1.cauchy).isOpen_compl.mem_nhds h9
      have e2 := ((CuspCauchy.isClosed_of_cauchy hD hι.globallyHyperbolic_target hS.cauchy).isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (show H m ∈ (Subtype.val : R → N) ⁻¹' Sᶜ from fun h => h9 (h6.2 h))
      filter_upwards [e1, e2] with z hz1 hz2 using iff_of_false hz1 hz2
  exact H.continuous.continuousAt.eventually h8

/-- **(i) ⇒ (iii)** (l.1595–1611), with the surface: if `reg_{>0}(M)` is Cauchy-maximal, and Cauchy-complete by `Σ₀`, any maximal globally hyperbolic BTZ-extension `D` of
`M` is Cauchy-maximal, and Cauchy-complete by a surface `Σ₁` which is `Σ₀` near each massive point, and `τ` = constant near each of its BTZ points. -/
theorem btzExt_of_reg (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hO : (O : Set M) = regType M {β | 0 < β}) (hD : IsSpacetime D)
    (hι : EGeZeroBridge.IsBTZEmbedding C D ι) (hmaxD : IsBTZMaximal.{0, 0} D) (hmax : IsCauchyMaximal (openCausality C O) {β | 0 < β}) {S₀ : Set O}
    (hS : IsSmoothCauchySurface (openCausality C O) S₀) (hS' : IsSurface ∞ S₀) (hc : IsMetricallyComplete S₀) : IsCauchyMaximal D {α | 0 ≤ α} ∧
      ∃ S₁ : Set N, (IsSmoothCauchySurface D S₁ ∧ IsSurface ∞ S₁ ∧ IsMetricallyComplete S₁) ∧
        (∀ m : O, (m : M) ∈ Sing 𝐆 𝐗 M → ∀ᶠ z : O in 𝓝 m, ι z ∈ S₁ ↔ z ∈ S₀) ∧
        ∀ b ∈ S₁, b ∈ singType N 0 → ∃ e : OpenPartialHomeomorph N (ℝ × ℂ), IsEChart none e ∧ b ∈ e.source ∧ ∀ᶠ y in 𝓝 b, y ∈ S₁ ↔ (e y).1 = (e b).1 := by
  obtain ⟨-, g2, g3, -⟩ := btzrem_reg_GH hM hG hO
  have hκ := isBTZEmbedding_comp_reg hM hG hO hD hι
  obtain ⟨S₁, h1, -, -, h2, h3⟩ := EGeZeroCaps.exists_capped g2 g3 hmax hS hS' hc hD hκ hmaxD one_pos
  refine ⟨isCauchyMaximal_of_btz g2 g3 ⟨S₀, hS, hc⟩ hmax hD hκ hmaxD, S₁, h1, fun m hm => h2 m ?_, h3⟩
  rwa [sing_opensSingular]

/-- **The theorem of l.1582–1589**, and its copy in the introduction (l.339–346). `M` is a globally hyperbolic `𝔼_{≥0}`-manifold, connected or not, with massive
particles and BTZ lines or not; `O` is `reg_{>0}(M)`, with its own causality; `D` is `BTZext(M)`, that is any maximal globally hyperbolic BTZ-extension of `M`. The
three items are equivalent. -/
theorem btzthm_BTZ_Cauchy_completness (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hO : (O : Set M) = regType M {β | 0 < β}) (hD : IsSpacetime D)
    (hι : EGeZeroBridge.IsBTZEmbedding C D ι) (hmaxD : IsBTZMaximal.{0, 0} D) :
    [IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β},
     ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (E : Causal.Causality N) (κ : M → N), IsSpacetime E ∧ EGeZeroBridge.IsBTZEmbedding C E κ ∧
        IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α},
     IsSmoothCauchyComplete D ∧ IsCauchyMaximal D {α | 0 ≤ α}].TFAE := by
  tfae_have 3 → 2 := fun h => ⟨N, _, _, D, ι, hD, hι, h.1, h.2⟩
  tfae_have 2 → 1 := by
    rintro ⟨N, _, _, E, κ, h1, h2, ⟨S, h3, h4, h5⟩, h6⟩
    obtain ⟨h7, S₀, h8, -⟩ := reg_of_extension hM hG hO h1 h2 h6 h3 h4 h5
    exact ⟨⟨S₀, h8⟩, h7⟩
  tfae_have 1 → 3 := by
    rintro ⟨⟨S₀, h1, h2, h3⟩, h4⟩
    obtain ⟨h5, S₁, h6, -⟩ := btzExt_of_reg hM hG hO hD hι hmaxD h4 h1 h2 h3
    exact ⟨⟨S₁, h6⟩, h5⟩
  tfae_finish

/-- **The same with no `D` given**: `BTZext(M)` exists (`GX.EGeZeroBridge.btz_ext_nonneg`), and (iii) for one maximal extension is (iii) for all. -/
theorem btzthm_BTZ_Cauchy_completness' (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hO : (O : Set M) = regType M {β | 0 < β}) :
    [IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β},
     ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (E : Causal.Causality N) (κ : M → N), IsSpacetime E ∧ EGeZeroBridge.IsBTZEmbedding C E κ ∧
        IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α},
     ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (E : Causal.Causality N) (κ : M → N), IsSpacetime E ∧ EGeZeroBridge.IsBTZEmbedding C E κ ∧
        IsBTZMaximal.{0, 0} E ∧ IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α},
     ∀ (N : Type) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (E : Causal.Causality N) (κ : M → N), IsSpacetime E → EGeZeroBridge.IsBTZEmbedding C E κ →
        IsBTZMaximal.{0, 0} E → IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α}].TFAE := by
  obtain ⟨N, _, _, D, ι, hD, hι, hmaxD, -⟩ := btz_ext_nonneg.{0, 0, 0} hM hG
  tfae_have 1 ↔ 2 := (btzthm_BTZ_Cauchy_completness hM hG hO hD hι hmaxD).out 0 1
  tfae_have 1 → 4 := fun h N _ _ E κ h1 h2 h3 => ((btzthm_BTZ_Cauchy_completness hM hG hO h1 h2 h3).out 0 2).1 h
  tfae_have 4 → 3 := fun h => ⟨N, _, _, D, ι, hD, hι, hmaxD, h N D ι hD hι hmaxD⟩
  tfae_have 3 → 2 := fun ⟨N, _, _, E, κ, h1, h2, _, h4⟩ => ⟨N, _, _, E, κ, h1, h2, h4⟩
  tfae_finish

end Assembly

/-! ## 4. Instances -/

section Instance

/-- **The three items hold**, for an `M` with a massive point of any angle `α ≠ 2π` and no BTZ line; `BTZext(M)` has one, so `M` is not its own maximal extension. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ (M N : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace N)
    (_ : SingularGXStructure 𝐆 𝐗 M) (_ : SingularGXStructure 𝐆 𝐗 N) (C : Causal.Causality M) (D : Causal.Causality N) (ι : M → N) (O : Opens M), IsSpacetime C ∧
      C.GloballyHyperbolic ∧ (O : Set M) = regType M {β | 0 < β} ∧ IsSpacetime D ∧ EGeZeroBridge.IsBTZEmbedding C D ι ∧ IsBTZMaximal.{0, 0} D ∧ ¬ Surjective ι ∧
      (singType M α).Nonempty ∧ (singType N 0).Nonempty ∧ (IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β}) ∧
      IsSmoothCauchyComplete D ∧ IsCauchyMaximal D {α | 0 ≤ α} := by
  obtain ⟨M, N, _, _, _, _, C, D, ι, S₀, h1, h3, h4, ⟨h5, h6, h7⟩, h8, h9, h10, ⟨y, hy⟩, x, -, hx⟩ := EGeZeroCaps.exists_instance h0 h2
  obtain ⟨O, hO⟩ := exists_opens_regType h1
  have key : IsSmoothCauchyComplete D ∧ IsCauchyMaximal D {α | 0 ≤ α} :=
    ⟨EGeZeroCaps.isSmoothCauchyComplete_of_btz h1 h3 ⟨S₀, h5, h6, h7⟩ h4 h8 h9 h10, isCauchyMaximal_of_btz h1 h3 ⟨S₀, h5, h7⟩ h4 h8 h9 h10⟩
  exact ⟨M, N, _, _, _, _, C, D, ι, O, h1, h9.globallyHyperbolic_source, hO, h8, h9, h10, fun h => (mem_range_iff_of_btz h1 h3 h8 h9 y).1 (h y) hy, ⟨x, hx⟩, ⟨y, hy⟩,
    ((btzthm_BTZ_Cauchy_completness h1 h9.globallyHyperbolic_source hO h8 h9 h10).out 0 2).2 key, key⟩

/-- **The three items hold for an `M` that has a massive point and a BTZ point.** -/
theorem exists_instance_btz {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M)
    (O : Opens M), IsSpacetime C ∧ C.GloballyHyperbolic ∧ (O : Set M) = regType M {β | 0 < β} ∧ (singType M α).Nonempty ∧ (singType M 0).Nonempty ∧
      IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β} := by
  obtain ⟨M, _, _, C, O, S, hC, hG, hc, hmax, hO, -, ⟨y, -, hy⟩, x, ⟨-, hx⟩, -⟩ := EGeZeroRegComplete.exists_instance h0 h2
  haveI := hC.isEManifold.locallyConnectedSpace
  have hid : EGeZeroBridge.IsBTZEmbedding C C (id : M → M) := ⟨hG, hG, isAEMorphism_id, injective_id, by simp⟩
  refine ⟨M, _, _, C, O, hC, hG, hO, ⟨y, hy⟩, ⟨x, hx⟩, ?_⟩
  have h : ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (E : Causal.Causality N) (κ : M → N), IsSpacetime E ∧
      EGeZeroBridge.IsBTZEmbedding C E κ ∧ IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α} := ⟨M, _, _, C, id, hC, hid, hc, hmax⟩
  exact ((btzthm_BTZ_Cauchy_completness' hC hG hO).out 0 1).2 h

attribute [local instance] causalStr in
/-- **The three items hold for an `M` with infinitely many BTZ lines**: a countable sum of copies of a connected one. So `reg_{>0}(M)` satisfies all the hypotheses of
`GX.EGeZeroCaps.exists_capped`, `BTZext(M)` having infinitely many lines. -/
theorem exists_instance_infinite : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M) (O : Opens M), IsSpacetime C ∧
    C.GloballyHyperbolic ∧ (O : Set M) = regType M {β | 0 < β} ∧
      (∃ p : ℕ → M, (∀ n, p n ∈ singType M 0) ∧ ∀ m n, p m ∈ connectedComponentIn (Sing 𝐆 𝐗 M) (p n) → m = n) ∧
      IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β} := by
  obtain ⟨M, _, _, C, -, S, hMc, hC, hG, -, hm, -, ⟨h1, h2, h3⟩, x, ⟨-, hx⟩, -⟩ := EGeZeroRegComplete.exists_instance_connected
  obtain ⟨s, D, hP⟩ := Causal.SingularComponents.exists_sum (J := ℕ) (X := fun _ => M) (CX := fun _ => C)
    fun _ => (isSpacetime_iff_isMassManifold.1 hC).space
  letI : SingularGXStructure 𝐆 𝐗 (Σ _ : ℕ, M) := (strEquiv 𝐆 𝐗 _).symm s
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 hP.manifold
  have hGD : D.GloballyHyperbolic := hP.globallyHyperbolic_iff.2 fun _ => hG
  have hmor : ∀ j : ℕ, IsAEMorphism 𝐆 𝐗 (@Sigma.mk ℕ (fun _ => M) j) := fun j =>
    (isAEMorphism_iff_causal (f := (@Sigma.mk ℕ (fun _ => M) j))).2 (hP.mor j)
  have ho : ∀ j : ℕ, IsOpenEmbedding (@Sigma.mk ℕ (fun _ => M) j) := fun j => IsOpenEmbedding.sigmaMk
  have hpre : ∀ j : ℕ, (@Sigma.mk ℕ (fun _ => M) j) ⁻¹' (⋃ i : ℕ, Sigma.mk i '' S) = S := fun j => by ext y; simp
  have hc : IsSmoothCauchyComplete D := by
    refine ⟨⋃ j : ℕ, Sigma.mk j '' S, ⟨hP.isCauchySurface_iff.2 fun j => by rw [hpre]; exact h1.cauchy, ?_⟩, ?_, ?_⟩
    · rintro ⟨j, y⟩ hy hr
      refine AbsMaxPrinted.isSpacelikeAt_map (g := @Sigma.mk ℕ (fun _ => M) j) (n := ⊤) le_top (hmor j) (ho j) (y := y) ?_
      rw [hpre]
      exact h1.spacelike y (by rw [← hpre j]; exact hy) ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding (k := @Sigma.mk ℕ (fun _ => M) j) (ho j) (hmor j) y).1 hr)
    · rintro ⟨j, y⟩ hy
      have h4 := EGeZeroCaps.isSurfaceAt_map (n := ⊤) le_top hD.isEManifold (hmor j) (ho j) (h2 y (by rw [← hpre j]; exact hy))
      refine SmoothCauchy.isSurfaceAt_congr h4 ?_
      filter_upwards [(ho j).isOpen_range.mem_nhds ⟨y, rfl⟩] with z ⟨w, hw⟩
      rw [← hw, (ho j).injective.mem_set_image]; exact Set.ext_iff.1 (hpre j) w
    · exact AbsMaxPrinted.isMetricallyComplete_of_cover hmor ho hP.isClosed_im (fun y _ => ⟨y.1, y.2, rfl⟩) fun j => by rw [hpre]; exact h3
  have hm' : IsCauchyMaximal D {α | 0 ≤ α} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hD.isEManifold).2 (Causal.SingularComponents.cauchyMax_of_pieces hP
    fun j Y _ _ B ψ hY hψ => (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).1 hm Y B ψ hY.manifold hψ)
  obtain ⟨O, hO⟩ := exists_opens_regType hD
  haveI := hD.isEManifold.locallyConnectedSpace
  have hid : EGeZeroBridge.IsBTZEmbedding D D (id : (Σ _ : ℕ, M) → Σ _ : ℕ, M) := ⟨hGD, hGD, isAEMorphism_id, injective_id, by simp⟩
  have h : ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (E : Causal.Causality N) (κ : (Σ _ : ℕ, M) → N), IsSpacetime E ∧
      EGeZeroBridge.IsBTZEmbedding D E κ ∧ IsSmoothCauchyComplete E ∧ IsCauchyMaximal E {α | 0 ≤ α} := ⟨_, _, _, D, id, hD, hid, hc, hm'⟩
  refine ⟨_, _, _, D, O, hD, hGD, hO, ⟨fun n => ⟨n, x⟩, fun n => mem_singType_image (hmor n) (ho n) hx, fun m n hmn => ?_⟩,
    ((btzthm_BTZ_Cauchy_completness' hD hGD hO).out 0 1).2 h⟩
  have h5 : (⟨m, x⟩ : Σ _ : ℕ, M) ∈ range (@Sigma.mk ℕ (fun _ => M) n) :=
    isPreconnected_connectedComponentIn.subset_isClopen (isClopen_range_sigmaMk (i := n) (X := fun _ : ℕ => M))
      ⟨_, mem_connectedComponentIn (mem_singType_image (hmor n) (ho n) hx).1, x, rfl⟩ hmn
  obtain ⟨y, hy⟩ := h5
  exact (congrArg Sigma.fst hy).symm

/-- **None of the three items holds**, for some globally hyperbolic `M` with a massive line of angle `π`, which is not Cauchy-maximal: (i) is false, so the two others are. -/
theorem exists_instance_false : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M) (O : Opens M), IsSpacetime C ∧
    C.GloballyHyperbolic ∧ (O : Set M) = regType M {β | 0 < β} ∧ (singType M π).Nonempty ∧
      ¬ (IsSmoothCauchyComplete (openCausality C O) ∧ IsCauchyMaximal (openCausality C O) {β | 0 < β}) := by
  obtain ⟨M, _, _, C, hC, -, hG, -, hA, hn, hm, -⟩ := EGeZeroAbsMax.exists_instance_false
  obtain ⟨O, hO⟩ := exists_opens_regType hC
  obtain ⟨g1, g2, g3, -⟩ := btzrem_reg_GH hC hG hO
  haveI := hC.isEManifold.locallyConnectedSpace
  have huniv : ∀ x : M, x ∈ O := fun x => by
    rw [← SetLike.mem_coe, hO, regType_pos_eq hC.isEManifold]
    intro hx
    obtain ⟨β, hβ, h⟩ := hA x hx.1
    have h1 := h.unique hx.1 hx.2
    rw [mem_singleton_iff.1 hβ] at h1; exact Real.pi_pos.ne' h1
  refine ⟨M, _, _, C, O, hC, hG, hO, hn, fun h => hm ?_⟩
  have hsub : ({π} : Set ℝ) ⊆ {β | 0 < β} := fun β hβ => by rw [mem_singleton_iff.1 hβ]; exact Real.pi_pos
  refine (E0Class.isCauchyMaximal_iff_of_subset hA hsub).1 ?_
  let φ : M → O := fun x => ⟨x, huniv x⟩
  have hφo : IsOpenEmbedding φ := IsOpenEmbedding.of_comp _ O.isOpen.isOpenEmbedding_subtypeVal IsOpenEmbedding.id
  let H : M ≃ₜ O := (Equiv.ofBijective φ ⟨hφo.injective, fun y => ⟨y, rfl⟩⟩).toHomeomorphOfIsInducing hφo.isInducing
  exact isCauchyMaximal_of_iso hC g2 g1 H (isAEMorphism_of_val_comp O isAEMorphism_id) h.2

end Instance

end EGeZeroConservation

end GX
