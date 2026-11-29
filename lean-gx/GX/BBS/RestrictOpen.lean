import GX.BBS.CauchyConvex

/-!
# BBS § 6.5 infrastructure, the restriction of a singular κ-structure to an open set: the subtype structure, its inclusion an isometric embedding, its Causality the restriction, particles and singular spacetimes restrict; instance: the slab `|t| < 1` of the flat sheet, a non-surjective Cauchy embedding

Target `T-bbs-s6-restrict` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-273 (b), DEC-274 (b);
`papers/bbs/NOTES-3+1.md` N17 § 2). Source `papers/bbs/legacy/labeled/colI_v1.tex`, § 6.5
(l.2577–2652: « open subset of a singular AdS spacetime », the Cauchy embeddings and their images).
Imports the strict `GX.BBS.CauchyConvex` (through it `GX.BBS.CauchyEmbedding`, `GX.BBS.GHNonGH` and,
by `GX.BTZ.CBG`, lean-causal's `Causal.Flat.Examples` with `Causal.Flat.isCauchySurfaceOn_timeSlab`;
DEC-33: no `Causal.*` import). 0 `sorry`, standard axioms only.

No label is marked: the target is infrastructure (kind `research`), not a paper statement. It
formalizes the reading DEC-274 (b): **the restriction to an open set of record is the subtype
structure**, its singular set the preimage and its charts `subtypeRestr`, the inclusion an
isometric embedding. The printed « open subset of a singular AdS spacetime » (l.2645 « causally
convex open subsets », l.2718, l.2757) is that structure on the open set.

## Main declarations

* § 1 `GX.SingularChartStructure.restrictOpens A U : SingularChartStructure G X U` (every `(G, X)`):
  `sing := Subtype.val ⁻¹' A.sing`, charts `e.subtypeRestr`, compatible as in `hasGroupoid_reg`;
  `…isIso_restrictOpens_incl`: the inclusion (`U.openPartialHomeomorphSubtypeCoe`) is an
  isomorphism of singular `(G, X)`-structures.
* § 2 every κ: `…isIsometricEmbedding_restrictOpens` (`Subtype.val` an isometric embedding of
  record, `U` nonempty); `…isCurve_restrictOpens_iff` (the curves of the restriction are the
  curves of `A` with values in `U`); `…precausality_restrictOpens_le_iff`, `…_lt_iff` (the
  precausality of the restriction on `V` is that of `A` on the image of `V`);
  `…toPrecausality_restrict_toSubtype`: for every Causality `C` of record of `A`, lean-causal's
  restriction `(C.restrict U).toSubtype` is a Causality of record of `A.restrictOpens U`.
* § 3 the standing hypotheses restrict: `…IsSingLinePointVia.restrictOpens`,
  `…IsParticleStructure.restrictOpens`, `…IsMassiveParticleStructure.restrictOpens`,
  `…HasTimelikeLines.restrictOpens`; `GX.IsTopologicalManifold.restrictOpens`,
  `GX.IsSingularKSpacetime.restrictOpens`, `…particleTargets_restrictOpens` (an open subset of a
  member of the printed class of targets is one); instance with singular points
  `GX.exists_restrictOpens_isMassiveParticleStructure` (the elliptic suspension of cone angle `π`,
  restricted to any open set containing a vertex).
* § 4 instance: the slab `U = {|t| < 1}` of the flat sheet (`GX.slabStructure`, κ = 0, no singular
  point, `GX.slabCausality`), the slice `t = 0` in it a Cauchy surface of record
  (`GX.slabStructure_isCauchySurfaceFor_slice`), **the inclusion a Cauchy embedding into the sheet
  which is not onto** (`GX.slab_isCauchyEmbeddingFor`, `GX.slab_not_surjective`: `(2, 0) ∉ U`),
  and its image, the slab, causally convex in the sheet (`GX.slab_causallyConvexIn`, the first
  instance of `bbslem:causalconvex` with a proper image).

## Hypothesis checklist

| BBS / N17 § 2 | here |
|---|---|
| « open subset » of a singular AdS spacetime | ✓ reading DEC-274 (b): `A.restrictOpens U`, every `(G, X)`, every κ, every open `U` |
| the inclusion an isometric embedding | ✓ `Subtype.val`, with `[Nonempty U]`: `IsIsometricEmbedding` is an `OpenPartialHomeomorph`, which needs an inverse into `U` (degenerate case only, `U = ∅`) |
| the Causality of the open subset | ✓ lean-causal's `(C.restrict U).toSubtype`, of record (`toPrecausality_restrict_toSubtype`) |
| « only massive particles », particle structure (l.2276–2277) | ✓ restricts (`IsParticleStructure`, `IsMassiveParticleStructure`, `HasTimelikeLines`) |
| singular AdS spacetime (l.957) | ✓ restricts (`IsSingularKSpacetime.restrictOpens`, `particleTargets_restrictOpens`) |

## SCOPE (disclosed)

* **(a) Reading DEC-274 (b).** The printed text never defines the restriction; the subtype
  structure is the definition of record, chosen as the one that serves § 6.5 (`bbscor:bordgh`,
  the uniqueness argument of l.2716–2718). The regular part `regChartedSpace` of `SingularAdS` is
  the special case `U = regOpens` at the level of charts (its atlas is the atlas of
  `A.restrictOpens A.regOpens`).
* **(b) Not here**: `bbscor:bordgh` (the boundary of the slab is `{t = ±1}`); maximality (no
  instance; it needs the maximal extension); a κ = −1 instance (no globally hyperbolic κ = −1
  example yet); the converse that every isometric embedding factors through the restriction to its
  image as an isomorphism (not needed here).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Relation Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The restriction of a singular `(G, X)`-structure to an open set -/

namespace SingularChartStructure

section ChartLevel

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M : Type*} [TopologicalSpace M]

/-- **The restriction of a singular `(G, X)`-structure to an open set `U`** (DEC-274 (b)): the
singular set is the preimage of `A.sing` and the charts are the charts of `A` restricted to `U`
(`OpenPartialHomeomorph.subtypeRestr`), as in `regChartedSpace`. -/
def restrictOpens (A : SingularChartStructure G X M) (U : TopologicalSpace.Opens M) :
    SingularChartStructure G X U where
  sing := Subtype.val ⁻¹' A.sing
  atlas := {f | ∃ e ∈ A.atlas, ∃ h : Nonempty U, f = e.subtypeRestr h}
  compatible := by
    rintro _ ⟨e, he, h, rfl⟩ _ ⟨e', he', h', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    have hx1 : (x : M) ∈ e.source := by
      have := hx.1
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
    have hx2 : (x : M) ∈ e'.source := by
      have := hx.2
      rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx1 hx2
    exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩
  support_eq := by
    ext x
    simp only [mem_support, mem_compl_iff, mem_preimage]
    constructor
    · rintro ⟨_, ⟨e, he, h, rfl⟩, hx⟩
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
      have : (x : M) ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
      rw [A.support_eq] at this
      exact this
    · intro hx
      obtain ⟨e, he, hxe⟩ := A.exists_chart hx
      exact ⟨e.subtypeRestr ⟨x⟩, ⟨e, he, ⟨x⟩, rfl⟩, by
        rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hxe⟩

variable (A : SingularChartStructure G X M) (U : TopologicalSpace.Opens M)

@[simp] theorem restrictOpens_sing : (A.restrictOpens U).sing = Subtype.val ⁻¹' A.sing := rfl

/-- **The inclusion of `U` is an isomorphism of singular `(G, X)`-structures** from the
restriction onto `A` (on its source, all of `U`): a chart change between a restricted chart and a
chart of `A` is a chart change of `A`. -/
theorem isIso_restrictOpens_incl (h : Nonempty U) :
    (A.restrictOpens U).IsIso A (U.openPartialHomeomorphSubtypeCoe h) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]; exact Iff.rfl
  · rintro x - - _ ⟨e, he, h', rfl⟩ hxe e' he' hxe'
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] at hxe' ⊢
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hxe hxe'
    refine ⟨g, (continuous_subtype_val.continuousAt.eventually hg).mono fun y hy => ?_⟩
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    exact hy

end ChartLevel

/-! ## 2. Every κ: the isometric embedding, the curves, the precausality, the Causality -/

section Kappa

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] (A : SingularKStructure κ M)
  (U : TopologicalSpace.Opens M)

/-- **The inclusion of an open set is an isometric embedding** (DEC-273 (b), DEC-274 (b)). -/
theorem isIsometricEmbedding_restrictOpens [h : Nonempty U] :
    (A.restrictOpens U).IsIsometricEmbedding A (Subtype.val : U → M) :=
  ⟨U.openPartialHomeomorphSubtypeCoe h, U.openPartialHomeomorphSubtypeCoe_source h,
    U.openPartialHomeomorphSubtypeCoe_coe h, A.isIso_restrictOpens_incl U h⟩

variable {A U}

/-- **The curves of the restriction are the curves of `A` with values in `U`** (every
`G_κ`-invariant relation: causal and time-like curves). -/
theorem isCurve_restrictOpens_iff {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {γ : ℝ → U} : (A.restrictOpens U).IsCurve R γ ↔ A.IsCurve R (Subtype.val ∘ γ) := by
  haveI : Nonempty U := ⟨γ 0⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty U)
  have hψ : (A.restrictOpens U).IsIso A ψ := A.isIso_restrictOpens_incl U _
  have hcoe : (ψ : U → M) = Subtype.val := U.openPartialHomeomorphSubtypeCoe_coe _
  have hsrc : ψ.source = univ := U.openPartialHomeomorphSubtypeCoe_source _
  constructor
  · intro h
    have := hψ.isCurve hR h (fun s _ => by rw [hsrc]; trivial)
    rwa [hcoe] at this
  · intro h
    have hU : (univ : Set U) ⊆ ψ.source := by rw [hsrc]
    have hm : ∀ s ∈ Icc (0 : ℝ) 1, (Subtype.val ∘ γ) s ∈ ψ '' univ := fun s _ =>
      ⟨γ s, trivial, by rw [hcoe]; rfl⟩
    obtain ⟨hc, -⟩ := hψ.isCurve_symm_comp hR hU h hm
    have heq : ψ.symm ∘ (Subtype.val ∘ γ) = γ := by
      funext s
      have := ψ.left_inv (x := γ s) (by rw [hsrc]; trivial)
      rw [hcoe] at this
      exact this
    rwa [heq] at hc

/-- **The relations of the restriction on `V` are those of `A` on the image of `V`**: chains of
curves inside `V ⊆ U` are chains of curves of `A` inside `V`. -/
theorem transGen_curveJoin_restrictOpens_iff {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) (V : Set U) (x y : U) :
    TransGen (CurveJoin ((A.restrictOpens U).IsCurve R) V) x y ↔
      TransGen (CurveJoin (A.IsCurve R) (Subtype.val '' V)) (x : M) (y : M) := by
  haveI : Nonempty U := ⟨x⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe (inferInstance : Nonempty U)
  have hψ : (A.restrictOpens U).IsIso A ψ := A.isIso_restrictOpens_incl U _
  have hcoe : (ψ : U → M) = Subtype.val := U.openPartialHomeomorphSubtypeCoe_coe _
  have hsrc : ψ.source = univ := U.openPartialHomeomorphSubtypeCoe_source _
  have hV : V ⊆ ψ.source := by rw [hsrc]; exact subset_univ _
  constructor
  · intro h
    have := hψ.transGen_curveJoin hR hV (U := Subtype.val '' V)
      (fun z hz => by rw [hcoe]; exact mem_image_of_mem _ hz) h
    rwa [hcoe] at this
  · intro h
    have h' : TransGen (CurveJoin (A.IsCurve R) (ψ '' V)) (ψ x) (ψ y) := by
      rw [hcoe]; exact h
    have := hψ.transGen_curveJoin_symm hR hV h'
    rwa [ψ.left_inv (show x ∈ ψ.source by rw [hsrc]; trivial),
      ψ.left_inv (show y ∈ ψ.source by rw [hsrc]; trivial)] at this

theorem precausality_restrictOpens_le_iff (V : TopologicalSpace.Opens U) (x y : U) :
    (A.restrictOpens U).precausality.le V x y ↔
      A.precausality.le (Causal.imageOpens V) (x : M) (y : M) := by
  rw [precausality_le_iff, precausality_le_iff]
  exact transGen_curveJoin_restrictOpens_iff (isKInvariant_kle κ) V x y

theorem precausality_restrictOpens_lt_iff (V : TopologicalSpace.Opens U) (x y : U) :
    (A.restrictOpens U).precausality.lt V x y ↔
      A.precausality.lt (Causal.imageOpens V) (x : M) (y : M) := by
  rw [precausality_lt_iff, precausality_lt_iff]
  exact transGen_curveJoin_restrictOpens_iff (isKInvariant_klt κ) V x y

/-- **The Causality of the restriction**: for every Causality `C` of record of `A`
(`C.toPrecausality = A.precausality`), lean-causal's restriction of `C` to `U`, read on the
subtype (`(C.restrict U).toSubtype`), is one of `A.restrictOpens U`. -/
theorem toPrecausality_restrict_toSubtype {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) :
    ((C.restrict U).toSubtype).toPrecausality = (A.restrictOpens U).precausality := by
  ext V x y
  · show C.le (Causal.imageOpens V) x y ↔ _
    rw [precausality_restrictOpens_le_iff, ← hC]
  · show C.lt (Causal.imageOpens V) x y ↔ _
    rw [precausality_restrictOpens_lt_iff, ← hC]

end Kappa

/-! ## 3. The standing hypotheses restrict -/

section Restrict

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {U : TopologicalSpace.Opens M}

/-- **A singular-line point of `A` in `U` is one of the restriction** (the same local model,
through the inclusion). -/
theorem IsSingLinePointVia.restrictOpens {x : U} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia (x : M) Δ) :
    (A.restrictOpens U).IsSingLinePointVia x Δ := by
  obtain ⟨φ, hx, hO, hφ⟩ := h
  have hne : Nonempty U := ⟨x⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe hne
  have hcoe : (ψ : U → M) = Subtype.val := U.openPartialHomeomorphSubtypeCoe_coe _
  refine ⟨ψ.trans φ, ?_, ?_, (A.isIso_restrictOpens_incl U hne).trans hφ⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by rw [U.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
    show ψ x ∈ φ.source
    rw [hcoe]; exact hx
  · rw [OpenPartialHomeomorph.coe_trans, comp_apply, hcoe]; exact hO

/-- **A particle structure restricts** to every open set. -/
theorem IsParticleStructure.restrictOpens (hA : A.IsParticleStructure) :
    (A.restrictOpens U).IsParticleStructure := by
  intro x hx
  obtain ⟨L, tL, C, Δ, hv, hp⟩ := hA x hx
  exact ⟨L, tL, C, Δ, hv.restrictOpens, hp⟩

/-- **A massive particle structure restricts** to every open set. -/
theorem IsMassiveParticleStructure.restrictOpens (hA : A.IsMassiveParticleStructure) :
    (A.restrictOpens U).IsMassiveParticleStructure := by
  intro x hx
  obtain ⟨L, tL, C, Δ, hv, hp, hθ⟩ := hA x hx
  exact ⟨L, tL, C, Δ, hv.restrictOpens, hp, hθ⟩

/-- **Time-like singular lines restrict** to every open set. -/
theorem HasTimelikeLines.restrictOpens (hA : A.HasTimelikeLines) :
    (A.restrictOpens U).HasTimelikeLines := by
  intro x hx
  obtain ⟨L, tL, C, Δ, φ, hxφ, hφ, hp⟩ := hA x hx
  have hne : Nonempty U := ⟨x⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe hne
  have hcoe : (ψ : U → M) = Subtype.val := U.openPartialHomeomorphSubtypeCoe_coe _
  refine ⟨L, tL, C, Δ, ψ.trans φ, ?_, (A.isIso_restrictOpens_incl U hne).trans hφ, hp⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [U.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
  show ψ x ∈ φ.source
  rw [hcoe]; exact hxφ

end Restrict

end SingularChartStructure

/-- **An open subset of a topological `n`-manifold is one.** -/
theorem IsTopologicalManifold.restrictOpens {n : ℕ} {M : Type*} [TopologicalSpace M]
    (h : IsTopologicalManifold n M) (U : TopologicalSpace.Opens M) : IsTopologicalManifold n U := by
  haveI := h.t2Space
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨e, he⟩ := h.exists_chart x
  exact ⟨e.subtypeRestr ⟨x⟩, by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact he⟩

/-- **An open subset of a singular κ-spacetime is one** (`bbsdef:singular_ads_spacetime_manifold`,
every κ): the same local models, through the inclusion. -/
theorem IsSingularKSpacetime.restrictOpens {κ : ℝ} {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure κ M} (h : IsSingularKSpacetime κ M A) (U : TopologicalSpace.Opens M) :
    IsSingularKSpacetime κ U (A.restrictOpens U) := by
  refine ⟨h.1.restrictOpens U, fun x hx => ?_⟩
  obtain ⟨S, tS, B, hB, φ, hxφ, hφ⟩ := h.2 x hx
  have hne : Nonempty U := ⟨x⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe hne
  have hcoe : (ψ : U → M) = Subtype.val := U.openPartialHomeomorphSubtypeCoe_coe _
  refine ⟨S, tS, B, hB, ψ.trans φ, ?_, (A.isIso_restrictOpens_incl U hne).trans hφ⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [U.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
  show ψ x ∈ φ.source
  rw [hcoe]; exact hxφ

/-- **An open subset of a member of the printed class of targets is one** (`particleTargets`:
a singular AdS spacetime whose singular points are time-like lines), with the restricted
Causality. -/
theorem SingularChartStructure.particleTargets_restrictOpens {M : Type*} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M}
    (h : SingularChartStructure.particleTargets M A C) (U : TopologicalSpace.Opens M) :
    SingularChartStructure.particleTargets U (A.restrictOpens U) ((C.restrict U).toSubtype) :=
  ⟨h.1.restrictOpens U, h.2.restrictOpens⟩

/-- **Instance of the restriction of a particle structure with singular points**, every `κ`: the
elliptic suspension of cone angle `π` (`GX.exists_isMassiveParticleStructure`), restricted to any
open set `U` containing one of its singular points, is a massive particle structure with a
singular point (`U = ⊤` among them). -/
theorem exists_restrictOpens_isMassiveParticleStructure :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (x : Susp (BiSusp L)), ∀ κ : ℝ, x ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∧
        ∀ U : TopologicalSpace.Opens (Susp (BiSusp L)), x ∈ U →
          ((Δ.liftedSusp.kSuspStructure κ).restrictOpens U).IsMassiveParticleStructure ∧
            ((Δ.liftedSusp.kSuspStructure κ).restrictOpens U).sing.Nonempty := by
  obtain ⟨L, tL, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  haveI : Nonempty L := C.nonempty
  refine ⟨L, tL, C, Δ, Susp.mk (BiSusp.north L, 0), fun κ => ?_⟩
  have hx : Susp.mk (BiSusp.north L, 0) ∈ (Δ.liftedSusp.kSuspStructure κ).sing :=
    Δ.mem_sing_of_mem_O (κ := κ) rfl
  exact ⟨hx, fun U hU => ⟨(h κ).1.restrictOpens, ⟨⟨_, hU⟩, hx⟩⟩⟩

/-! ## 4. Instance: the slab `|t| < 1` of the flat sheet, a non-surjective Cauchy embedding -/

section Slab

open SingularChartStructure

/-- The open slab `{−1 < t < 1}` of `ℝ^{1,2}` (lean-causal's `Causal.Flat.timeSlab`). -/
abbrev slabOpens : TopologicalSpace.Opens 𝕄 := Causal.Flat.timeSlab 2 (-1) 1

instance slabOpens_nonempty : Nonempty slabOpens :=
  ⟨⟨0, by constructor <;> norm_num⟩⟩

/-- **The slab of the flat sheet**: the sheet structure restricted to `|t| < 1` (κ = 0, no
singular point). -/
def slabStructure : SingularKStructure 0 slabOpens := sheetStructure.restrictOpens slabOpens

/-- The Causality of the slab: the sheet's, restricted (`Causal.minkowski 2` on the slab). -/
def slabCausality : Causal.Causality slabOpens := (sheetCausality.restrict slabOpens).toSubtype

/-- The slice `t = 0` of the slab. -/
def slabSlice : Set slabOpens := Subtype.val ⁻¹' {p : 𝕄 | p.1 = 0}

theorem slabStructure_sing : slabStructure.sing = ∅ := by
  show Subtype.val ⁻¹' sheetStructure.sing = ∅
  rw [show sheetStructure.sing = ∅ from rfl, preimage_empty]

theorem slabCausality_toPrecausality : slabCausality.toPrecausality = slabStructure.precausality :=
  toPrecausality_restrict_toSubtype (A := sheetStructure) sheetCausality_toPrecausality

theorem image_slabSlice : (Subtype.val : slabOpens → 𝕄) '' slabSlice = {p : 𝕄 | p.1 = 0} := by
  rw [slabSlice, image_preimage_eq_inter_range, Subtype.range_coe]
  refine inter_eq_left.2 fun p hp => ?_
  have hp0 : p.1 = 0 := hp
  show -1 < p.1 ∧ p.1 < 1
  rw [hp0]; constructor <;> norm_num

/-- **Instance of `bbsdef:space_like_surface_cauchy_surface` on an open subset**: the slice
`t = 0` is a Cauchy surface of record of the slab. -/
theorem slabStructure_isCauchySurfaceFor_slice :
    slabStructure.IsCauchySurfaceFor slabCausality slabSlice := by
  set ψ := slabOpens.openPartialHomeomorphSubtypeCoe slabOpens_nonempty
  have hψ : sheetStructure.IsIso slabStructure ψ.symm :=
    (sheetStructure.isIso_restrictOpens_incl slabOpens slabOpens_nonempty).symm
  have htgt : ψ.symm.source = (slabOpens : Set 𝕄) :=
    slabOpens.openPartialHomeomorphSubtypeCoe_target slabOpens_nonempty
  have himg : ∀ T : Set 𝕄, T ⊆ slabOpens → ψ.symm '' T = Subtype.val ⁻¹' T := by
    intro T hT
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (ψ (ψ.symm p) : 𝕄) ∈ T
      have hpt : p ∈ ψ.symm.source := by rw [htgt]; exact hT hp
      rw [ψ.right_inv hpt]; exact hp
    · intro hz
      refine ⟨z, hz, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [slabOpens.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have hT : {p : 𝕄 | p.1 = 0} ⊆ (slabOpens : Set 𝕄) := by
    rw [← image_slabSlice]; rintro _ ⟨z, -, rfl⟩; exact z.2
  have hTs : {p : 𝕄 | p.1 = 0} ⊆ ψ.symm.source := by rw [htgt]; exact hT
  have hS : ψ.symm '' {p : 𝕄 | p.1 = 0} = slabSlice := himg _ hT
  have hU : ψ.symm '' (slabOpens : Set 𝕄) = univ := by
    rw [himg _ subset_rfl, Subtype.coe_preimage_self]
  -- the space-like surface
  have hsp : slabStructure.IsSpacelikeSurface slabSlice := by
    have := hψ.isSpacelikeSurface_image hTs sheetStructure_isSpacelikeSurface_slice
      (by rw [hS]; exact isClosed_sheet_slice.preimage continuous_subtype_val)
    rwa [hS] at this
  -- FutPast's acausality
  have hac : slabStructure.IsAcausal slabSlice := by
    have := hψ.isAchronalFor_image (isKInvariant_kle 0) (U := (slabOpens : Set 𝕄))
      (by rw [htgt]) hTs (sheetStructure_isAcausal_slice.mono_open (subset_univ _))
    rw [hS, hU] at this
    exact this
  -- the relational clauses
  have hrel := hac.isAcausal_precausality slabStructure_sing isLocTrans_kle_zero
  have hrel' := hac.isAchronal_precausality slabStructure_sing isLocTrans_klt_zero
  -- the Cauchy property, through the inclusion
  have hφ : Causal.IsEMorphism slabCausality sheetCausality (Subtype.val : slabOpens → 𝕄) :=
    (isIsometricEmbedding_restrictOpens sheetStructure slabOpens).isEMorphism
      slabCausality_toPrecausality sheetCausality_toPrecausality
  have hcs := (hφ.isCauchySurface_iff Subtype.val_injective slabSlice).2
  have hop : hφ.imageOpens ⊤ le_rfl = slabOpens := by
    apply SetLike.coe_injective
    rw [Causal.IsEMorphismOn.coe_imageOpens, TopologicalSpace.Opens.coe_top, image_univ,
      Subtype.range_coe]
  rw [hop, image_slabSlice] at hcs
  have hts := Causal.Flat.isCauchySurfaceOn_timeSlab (d := 2) (a := -1) (b := 1) (c := 0)
    (by norm_num) (by norm_num)
  rw [← sheetCausality_eq_minkowski] at hts
  refine ⟨slabCausality_toPrecausality, hsp, hac, fun x hx y hy h => hrel x hx y hy ?_,
    fun x hx y hy h => hrel' x hx y hy ?_, hcs hts⟩
  · rw [← slabCausality_toPrecausality]; exact h
  · rw [← slabCausality_toPrecausality]; exact h

/-- **The inclusion of the slab into the sheet is a Cauchy embedding** (`bbsdef:isometric_embedding_cauchy_embedding`,
DEC-273 (b)), marked by the slice `t = 0`. -/
theorem slab_isCauchyEmbeddingFor :
    slabStructure.IsCauchyEmbeddingFor sheetStructure slabCausality sheetCausality
      (Subtype.val : slabOpens → 𝕄) slabSlice :=
  ⟨isIsometricEmbedding_restrictOpens sheetStructure slabOpens,
    slabStructure_isCauchySurfaceFor_slice, by
      rw [image_slabSlice]; exact sheetStructure_isCauchySurfaceFor_slice⟩

/-- **The Cauchy embedding of the slab is not onto**: `(2, 0)` is not in the slab. -/
theorem slab_not_surjective : ¬ Surjective (Subtype.val : slabOpens → 𝕄) := by
  intro h
  obtain ⟨⟨p, hp⟩, hpe⟩ := h ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  have h2 : p.1 < 1 := hp.2
  rw [show p = ((2 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) from hpe] at h2
  norm_num at h2

/-- **A Cauchy embedding which is not onto** (the first in the library): the slab in the sheet. -/
theorem exists_isCauchyEmbeddingFor_not_surjective :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularKStructure 0 M) (C : Causal.Causality M)
      (i : M → 𝕄) (S : Set M), A.IsCauchyEmbeddingFor sheetStructure C sheetCausality i S ∧
        ¬ Surjective i :=
  ⟨slabOpens, inferInstance, slabStructure, slabCausality, Subtype.val, slabSlice,
    slab_isCauchyEmbeddingFor, slab_not_surjective⟩

/-- **Instance of `bbslem:causalconvex` with a proper image**: the slab is causally convex in the
sheet (lean-causal's `CausallyConvexIn`), and a causal curve of record of the sheet with ends in
the slab stays in it. -/
theorem slab_causallyConvexIn :
    sheetCausality.CausallyConvexIn (range (Subtype.val : slabOpens → 𝕄)) ⊤ ∧
      ∀ {γ : ℝ → 𝕄}, sheetStructure.IsCurve (KLe 0) γ → γ 0 ∈ (slabOpens : Set 𝕄) →
        γ 1 ∈ (slabOpens : Set 𝕄) → ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (slabOpens : Set 𝕄) := by
  have hD : sheetCausality.IsCausal := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_isCausal
  refine ⟨slab_isCauchyEmbeddingFor.causallyConvexIn_range hD, fun {γ} hγ h0 h1 s hs => ?_⟩
  rw [← Subtype.range_coe (s := (slabOpens : Set 𝕄))] at h0 h1 ⊢
  exact slab_isCauchyEmbeddingFor.mem_range_of_isCurve hD hγ h0 h1 s hs

end Slab

end GX
