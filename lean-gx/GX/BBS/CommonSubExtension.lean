import GX.BBS.ExtensionSeq
import GX.BBS.RestrictCauchy

/-!
# BBS § 6.5, toward `bbsprop:extension2`: the maximal common sub-extension of two extensions, realised as an open set of the first one, exists (Zorn), its map is unique, and read as an extension it lies below both and cannot be simultaneously extended

Target `T-bbs-s6-common-sub` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N35 § 2; DEC-213, DEC-214, DEC-273 (b), DEC-277, DEC-279). No ledger
label of its own: nothing is marked; `bbsprop:extension2` (`colI_v1.tex` l.2686–2688) is proved
and marked in `GX.Lorentz.CauchyGloballyHyperbolic` (the gluing is `GX.Lorentz.ExtensionGlue`, the
Hausdorffness `GX.Lorentz.NoCorresponding`). Source `papers/bbs/legacy/labeled/colI_v1.tex` l.2691–2704, the first step of
the proof of `bbsprop:extension2`. Imports the strict `GX.BBS.ExtensionSeq` and
`GX.BBS.RestrictCauchy` only (lean-causal through them, DEC-33). 0 `sorry`, standard axioms only.

> Let $(\widehat{M}_1, S_1)$, $(\widehat{M}_2, S_2)$ be two maximal extensions of $(M,S)$.
> Consider the set of globally hyperbolic singular AdS spacetimes $(M', S')$ for which there
> is a commutative diagram as below, where arrows are Cauchy embeddings. (l.2691–2693; the
> diagram l.2695–2701: $(M,S) \to (M',S') \to (\widehat{M}_i, S_i)$ and
> $(M,S) \to (\widehat{M}_i, S_i)$)

> Reasoning as in the previous proposition, we get that this set admits a maximal element:
> there is a marked extension $(M', S')$ of $(M,S)$, and Cauchy embeddings
> $\varphi_i: M' \to \widehat{M}_i$ which cannot be simultaneously extended. (l.2703–2704)

## The realisation (definitional choice, DEC-213)

« As in the previous proposition » would be Zorn on the extensions below `e₁` and `e₂`, bounded
by the union of a chain; that union lives in `Type (u + 1)` (`ExtensionChain`'s checklist), so it
is no element of `ExtensionFor` at universe `u`. As lean-causal's `IsCGHD` (`Causal/CBG/Pgcd.lean`),
a common sub-extension is **realised in `e₁`**:
`GX.SingularChartStructure.ExtensionFor.IsCommonSub e₁ e₂ W` for an open `W` of `N₁`:
`i₁(M) ⊆ W`, `i₁(S)` a Cauchy surface of `W` for `D₁`, and an isometric embedding
`f : W → N₂` with `f ∘ i₁ = i₂`. The order is inclusion. **Relation to the printed set**: every
member `(M', φ₁, φ₂)` of the paper's set gives the common sub-extension `φ₁(M')` with
`φ₂ ∘ φ₁⁻¹` (`…isCommonSub_rangeOpens_of_cauchyEmbedding`), and every common sub-extension is
a member, `e₁` restricted to `W` (`…commonSubExt`, `…commonSubExt_le_left`,
`…commonSubExt_le_right`, the diagram commuting by construction).

## Main declarations

* § 0 every κ: `…IsIsometricEmbedding.isEmpty_of_isEmpty`, `…isIsometricEmbedding_of_isEmpty`,
  `…isCauchySurfaceFor_of_isEmpty` (the empty case, `M = ∅` being allowed);
  `…isIso_of_locally_eqOn` (**`IsIso` is local**); `…isIsometricEmbedding_inclusion`,
  `…IsIsometricEmbedding.codRestrict`, `…IsIsometricEmbedding.exists_range_comp`
  (`j₂ ∘ j₁⁻¹` on the range of `j₁`), `…IsCauchyEmbeddingFor.isCauchySurfaceOn_rangeOpens`.
* § 1 **(i)** `GX.SingularChartStructure.IsCauchySurfaceFor.restrictOpens`, every κ, **singular
  points allowed**: a Cauchy surface of record `T` of `B` for `D`, Cauchy in an open `W ⊇ T`, is a
  Cauchy surface of record of `B.restrictOpens W` for `(D.restrict W).toSubtype`;
  `…RestrictClosed` (a class closed under open restriction), `…restrictClosed_extensionTargets`,
  **`…restrictClosed_causalExtensionTargets`**; `…ExtensionFor.restrictCauchy` (an extension
  restricted to such a `W`) and `…restrictCauchy_le`.
* § 2 every κ: `…ExtensionFor.IsCommonSub`, the base `…isCommonSub_rangeOpens` (`i₁(M)`), the map
  a Cauchy embedding `…IsCommonSub.isCauchyEmbeddingFor`; **(iv)** `…commonSubExt`,
  `…commonSubExt_le_left`, `…commonSubExt_le_right`, `…isCommonSub_rangeOpens_of_cauchyEmbedding`,
  **`…IsCommonSub.range_eq_of_maximal`**, **`…IsCommonSub.surjective_of_maximal`** and
  **`…IsCommonSub.antisymmRel_of_maximal`** (« cannot be simultaneously extended »: a member
  above the maximal one through a map compatible with the inclusion into `e₁` is reached, and is
  isometric to it over `M`); `…isCommonSub_top_of_le`, `…maximal_top_of_le`.
* § 3 κ = −1: **(ii)** `…ExtensionFor.commonSubMap_eq` (the map is unique, `bbslem:coincide`
  through (i)), `…IsCommonSub.existsUnique_map`, `…commonSubMap_comp_inclusion` (the maps agree on
  the smaller open); **(iii)** `…isCommonSub_sSup` (the union of a non-empty chain, with the glued
  map, is a common sub-extension), **`…exists_maximal_isCommonSub`** (Zorn, above `i₁(M)`), and
  **`…exists_maximal_commonSub`**, the whole statement; `…isGreatest_rangeOpens_of_le`.
* § 4 instances.

## Hypothesis checklist

| BBS | here |
|---|---|
| `(\widehat{M}_i, S_i)` two **maximal** extensions (l.2691) | ⚠ weakened: any two extensions `e₁ e₂ : ExtensionFor P A C S`; maximality is not used |
| the class: « globally hyperbolic singular AdS spacetimes » (l.2692) | ⚠ reading (DEC-279): any class `P` contained in `causalExtensionTargets` for Zorn and uniqueness (only `extensionTargets` of `e₁` and `T2Space` of `N₂` for uniqueness), closed under open restriction (`RestrictClosed`) to read a common sub-extension as an extension; both hold for DEC-279's class |
| « arrows are Cauchy embeddings » (l.2693) | ✓ the map `f` of a common sub-extension is one (`IsCommonSub.isCauchyEmbeddingFor`), the inclusion too (`restrictCauchy_le`); for `φ₂` an isometric embedding over `M` suffices (`range_eq_of_maximal`) |
| « this set admits a maximal element » (l.2703) | ✓ `exists_maximal_isCommonSub`, realised in `e₁` (DEC-213) |
| « Cauchy embeddings $\varphi_i$ which cannot be simultaneously extended » (l.2704) | ✓ `range_eq_of_maximal`, `surjective_of_maximal`, `antisymmRel_of_maximal`: compatibility with `φ₁` alone forces it |
| `φ₂` (determined by the diagram) | ✓ unique: `existsUnique_map` (DEC-277) |

## Instances

The static pair of `ExtensionOrder` in DEC-279's class (`adsStaticCausalStepSeq 0` the base,
`… 1` its strictly larger extension `adsStaticExtVal`): `GX.adsStatic_maximal_commonSub_self`
(`e₁ = e₂`, `U = ⊤`), `GX.adsStatic_maximal_commonSub_lt` (`e₁ < e₂`, `U = ⊤`),
**`GX.adsStatic_greatest_commonSub_gt`** (`e₂ < e₁`: the greatest common sub-extension is the
proper open `j(N₂)`, not `⊤`), `GX.adsStatic_exists_maximal_commonSub` (the hypotheses of
`exists_maximal_commonSub`: `fun _ _ _ _ h => h` and `restrictClosed_causalExtensionTargets`).

## SCOPE (disclosed)

* **(a) Maximal, not greatest.** The paper asks a maximal element; Zorn gives one. Whether the
  maximal common sub-extension is unique (greatest) is not claimed here; it is when `e₁ ≤ e₂` or
  `e₂ ≤ e₁` (`maximal_top_of_le`, `isGreatest_rangeOpens_of_le`).
* **(b) Not here.** The gluing of `e₁` and `e₂` along `U` and its global hyperbolicity
  (T-bbs-s6-extension-glue), its Hausdorffness from the maximality of `U` (l.2708–2750,
  T-bbs-s6-glue-hausdorff), `bbsprop:extension2` itself (T-bbs-s6-extension2).
* **(c) Infrastructure.** (i) extends `RestrictCauchy`'s `isCauchySurfaceFor_restrictOpens` (which
  asks `A.sing ∩ U = ∅` and local transitivity) to singular points, when the surface is already a
  Cauchy surface of record of the whole space.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX` modules.
-/

noncomputable section

open Set Function TopologicalSpace Topology

universe u

namespace GX

namespace SingularChartStructure

/-! ## 0. Every κ: empty spaces, locality of `IsIso`, inclusions and ranges -/

section General

variable {κ : ℝ} {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- **An isometric embedding of an empty space has an empty target** (its inverse chart is a map
from the target to the source). -/
theorem IsIsometricEmbedding.isEmpty_of_isEmpty {i : M → N} (h : A.IsIsometricEmbedding B i)
    [IsEmpty M] : IsEmpty N := by
  obtain ⟨ψ, -, -, -⟩ := h
  exact ⟨fun y => isEmptyElim (ψ.symm y)⟩

/-- **Between empty spaces every map is an isometric embedding.** -/
theorem isIsometricEmbedding_of_isEmpty [IsEmpty M] [IsEmpty N] (i : M → N) :
    A.IsIsometricEmbedding B i := by
  let ψ : OpenPartialHomeomorph M N :=
    { toFun := i
      invFun := (fun y => isEmptyElim y)
      source := univ
      target := univ
      map_source' := (fun x => isEmptyElim x)
      map_target' := (fun y => isEmptyElim y)
      left_inv' := (fun x => isEmptyElim x)
      right_inv' := (fun y => isEmptyElim y)
      open_source := isOpen_univ
      open_target := isOpen_univ
      continuousOn_toFun := (fun x => isEmptyElim x)
      continuousOn_invFun := (fun y => isEmptyElim y) }
  refine ⟨ψ, rfl, rfl, ?_⟩
  exact ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **On an empty space every set is a Cauchy surface of record** of every Causality of record. -/
theorem isCauchySurfaceFor_of_isEmpty [IsEmpty M] {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) (S : Set M) : A.IsCauchySurfaceFor C S := by
  have hS : S = ∅ := eq_empty_of_isEmpty S
  subst hS
  exact ⟨hC, ⟨isClosed_empty, ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩,
    fun x => isEmptyElim x, fun x => isEmptyElim x⟩, fun γ _ _ _ _ => isEmptyElim (γ 0),
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun _ c _ => isEmptyElim (c 0)⟩

/-- **`IsIso` is local**: an open partial homeomorphism which near every point of its source
agrees with an isomorphism of the structures (on that isomorphism's source) is one. -/
theorem isIso_of_locally_eqOn {φ : OpenPartialHomeomorph M N}
    (h : ∀ x ∈ φ.source, ∃ φ' : OpenPartialHomeomorph M N, x ∈ φ'.source ∧
      EqOn φ φ' φ'.source ∧ A.IsIso B φ') : A.IsIso B φ := by
  refine ⟨fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  · obtain ⟨φ', hx', heq, hI⟩ := h x hx
    rw [heq hx']
    exact hI.1 x hx'
  · obtain ⟨φ', hx', heq, hI⟩ := h x hx
    obtain ⟨g, hg⟩ := hI.2 x hx' hxs e he hxe e' he' (by rw [← heq hx']; exact hxe')
    refine ⟨g, ?_⟩
    filter_upwards [hg, φ'.open_source.mem_nhds hx'] with y hy hys
    rw [heq hys]
    exact hy

/-- **The inclusion of a smaller open set is an isometric embedding** of the restricted
structures. -/
theorem isIsometricEmbedding_inclusion (B : SingularKStructure κ N) {W W' : Opens N}
    (h : W ≤ W') [hW : Nonempty W] :
    (B.restrictOpens W).IsIsometricEmbedding (B.restrictOpens W') (Set.inclusion h) := by
  have hW' : Nonempty W' := ⟨Set.inclusion h (Classical.arbitrary W)⟩
  refine ⟨(W.openPartialHomeomorphSubtypeCoe hW).trans (W'.openPartialHomeomorphSubtypeCoe hW').symm,
    ?_, ?_, (B.isIso_restrictOpens_incl W hW).trans (B.isIso_restrictOpens_incl W' hW').symm⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      W'.openPartialHomeomorphSubtypeCoe_target, W.openPartialHomeomorphSubtypeCoe_source,
      W.openPartialHomeomorphSubtypeCoe_coe, univ_inter]
    exact eq_univ_of_forall fun x => h x.2
  · funext w
    have hl := (W'.openPartialHomeomorphSubtypeCoe hW').left_inv (x := Set.inclusion h w)
      (by rw [W'.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rw [W'.openPartialHomeomorphSubtypeCoe_coe] at hl
    rw [OpenPartialHomeomorph.coe_trans, comp_apply, W.openPartialHomeomorphSubtypeCoe_coe]
    exact hl

/-- **An isometric embedding with values in an open set `W` is one into `W`.** -/
theorem IsIsometricEmbedding.codRestrict {i : M → N} (h : A.IsIsometricEmbedding B i)
    (W : Opens N) (hW : ∀ x, i x ∈ W) :
    A.IsIsometricEmbedding (B.restrictOpens W) (Set.codRestrict i W hW) := by
  rcases isEmpty_or_nonempty M with hM | hne
  · haveI : IsEmpty N := h.isEmpty_of_isEmpty
    haveI : IsEmpty W := ⟨fun w => isEmptyElim w.1⟩
    exact isIsometricEmbedding_of_isEmpty _
  obtain ⟨x₀⟩ := hne
  haveI hW' : Nonempty W := ⟨⟨i x₀, hW x₀⟩⟩
  obtain ⟨ψ, hs, rfl, hI⟩ := h
  refine ⟨ψ.trans (W.openPartialHomeomorphSubtypeCoe hW').symm, ?_, ?_,
    hI.trans (B.isIso_restrictOpens_incl W hW').symm⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      W.openPartialHomeomorphSubtypeCoe_target, hs, univ_inter]
    exact eq_univ_of_forall hW
  · funext x
    have hl := (W.openPartialHomeomorphSubtypeCoe hW').left_inv (x := Set.codRestrict ψ W hW x)
      (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
    rw [W.openPartialHomeomorphSubtypeCoe_coe] at hl
    rw [OpenPartialHomeomorph.coe_trans, comp_apply]
    exact hl

/-- **Two isometric embeddings `j₁ : M → N`, `j₂ : M → N₂` give an isometric embedding of the range
of `j₁` into `N₂`**, `j₂ ∘ j₁⁻¹`. -/
theorem IsIsometricEmbedding.exists_range_comp {N₂ : Type*} [TopologicalSpace N₂]
    {B₂ : SingularKStructure κ N₂} {j₁ : M → N} {j₂ : M → N₂}
    (h₁ : A.IsIsometricEmbedding B j₁) (h₂ : A.IsIsometricEmbedding B₂ j₂) :
    ∃ f : h₁.rangeOpens → N₂, (B.restrictOpens h₁.rangeOpens).IsIsometricEmbedding B₂ f ∧
      ∀ x, f ⟨j₁ x, mem_range_self x⟩ = j₂ x := by
  rcases isEmpty_or_nonempty M with hM | hne
  · haveI : IsEmpty N₂ := h₂.isEmpty_of_isEmpty
    haveI : IsEmpty h₁.rangeOpens := ⟨fun w => by obtain ⟨x, -⟩ := w.2; exact isEmptyElim x⟩
    exact ⟨fun w => isEmptyElim w, isIsometricEmbedding_of_isEmpty _, fun x => isEmptyElim x⟩
  obtain ⟨x₀⟩ := hne
  haveI hR : Nonempty h₁.rangeOpens := ⟨⟨j₁ x₀, mem_range_self x₀⟩⟩
  have h₁' := h₁
  obtain ⟨ψ₁, hs₁, hψ₁, hI₁⟩ := h₁'
  obtain ⟨ψ₂, hs₂, hψ₂, hI₂⟩ := h₂
  have htgt : ψ₁.target = range j₁ := by
    rw [← ψ₁.image_source_eq_target, hs₁, image_univ, hψ₁]
  refine ⟨(h₁.rangeOpens.openPartialHomeomorphSubtypeCoe hR).trans (ψ₁.symm.trans ψ₂),
    ⟨_, ?_, rfl, (B.isIso_restrictOpens_incl _ hR).trans (hI₁.symm.trans hI₂)⟩, fun x => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hs₂, preimage_univ, inter_univ, htgt,
      h₁.rangeOpens.openPartialHomeomorphSubtypeCoe_source,
      h₁.rangeOpens.openPartialHomeomorphSubtypeCoe_coe, univ_inter]
    exact eq_univ_of_forall fun w => w.2
  · show ψ₂ (ψ₁.symm (h₁.rangeOpens.openPartialHomeomorphSubtypeCoe hR ⟨j₁ x, mem_range_self x⟩)) = j₂ x
    rw [h₁.rangeOpens.openPartialHomeomorphSubtypeCoe_coe]
    show ψ₂ (ψ₁.symm (j₁ x)) = j₂ x
    rw [← hψ₁, ψ₁.left_inv (by rw [hs₁]; trivial), hψ₂]

/-- **The range of a Cauchy embedding carries the image surface as a Cauchy surface** (the
transport `Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff`). -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceOn_rangeOpens {C : Causal.Causality M}
    {D : Causal.Causality N} {i : M → N} {S : Set M} (h : A.IsCauchyEmbeddingFor B C D i S) :
    D.IsCauchySurfaceOn h.1.rangeOpens (i '' S) :=
  (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (h.1.isEMorphism h.2.1.1 h.2.2.1)
    h.1.injective.injOn le_rfl (U := h.1.rangeOpens)
    (by simp [IsIsometricEmbedding.rangeOpens]) (subset_univ S)).1 h.2.1.2.2.2.2.2

/-- The same, for a set `T` equal to the image surface. -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceOn_rangeOpens_of_eq {C : Causal.Causality M}
    {D : Causal.Causality N} {i : M → N} {S : Set M} (h : A.IsCauchyEmbeddingFor B C D i S)
    {T : Set N} (hT : i '' S = T) : D.IsCauchySurfaceOn h.1.rangeOpens T := by
  subst hT
  exact h.isCauchySurfaceOn_rangeOpens

/-! ## 1. (i) The particle form of the Cauchy surface of record of an open restriction -/

/-- **(i) The Cauchy surface of record of an open restriction, singular points allowed** (every
κ): if `T` is a Cauchy surface of record of `B` for `D` and a Cauchy surface of the open set
`W ⊇ T`, then `T`, read in `W`, is a Cauchy surface of record of `B.restrictOpens W` for
`(D.restrict W).toSubtype`. Unlike `isCauchySurfaceFor_restrictOpens`, no hypothesis on the
singular set and no local transitivity: the relational acausality of `T` in `N` is pulled back,
the curves and relations of `W` being those of `N`. -/
theorem IsCauchySurfaceFor.restrictOpens {D : Causal.Causality N} {T : Set N}
    (hT : B.IsCauchySurfaceFor D T) {W : Opens N} (hTW : T ⊆ W)
    (hW : D.IsCauchySurfaceOn W T) :
    (B.restrictOpens W).IsCauchySurfaceFor ((D.restrict W).toSubtype) (Subtype.val ⁻¹' T) := by
  have hCr := toPrecausality_restrict_toSubtype (A := B) (U := W) hT.1
  rcases isEmpty_or_nonempty W with hE | hne
  · exact isCauchySurfaceFor_of_isEmpty hCr _
  set ψ := W.openPartialHomeomorphSubtypeCoe hne
  have hψ : B.IsIso (B.restrictOpens W) ψ.symm := (B.isIso_restrictOpens_incl W hne).symm
  have htgt : ψ.symm.source = (W : Set N) := W.openPartialHomeomorphSubtypeCoe_target hne
  have himg : ∀ T' : Set N, T' ⊆ W → ψ.symm '' T' = Subtype.val ⁻¹' T' := by
    intro T' hT'
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      show (ψ (ψ.symm p) : N) ∈ T'
      have hpt : p ∈ ψ.symm.source := by rw [htgt]; exact hT' hp
      rw [ψ.right_inv hpt]; exact hp
    · intro hz
      refine ⟨z, hz, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have hTs : T ⊆ ψ.symm.source := by rw [htgt]; exact hTW
  have hS : ψ.symm '' T = Subtype.val ⁻¹' T := himg _ hTW
  have hU : ψ.symm '' (W : Set N) = univ := by
    rw [himg _ subset_rfl, Subtype.coe_preimage_self]
  have hsp' : (B.restrictOpens W).IsSpacelikeSurface (Subtype.val ⁻¹' T) := by
    have := hψ.isSpacelikeSurface_image hTs hT.2.1
      (by rw [hS]; exact hT.2.1.1.preimage continuous_subtype_val)
    rwa [hS] at this
  have hac' : (B.restrictOpens W).IsAcausal (Subtype.val ⁻¹' T) := by
    have := hψ.isAchronalFor_image (isKInvariant_kle κ) (U := (W : Set N))
      (by rw [htgt]) hTs (hT.2.2.1.mono_open (subset_univ _))
    rw [hS, hU] at this
    exact this
  have hcs' : ((D.restrict W).toSubtype).IsCauchySurface (Subtype.val ⁻¹' T) := by
    rw [isCauchySurface_restrict_toSubtype_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.2 hTW]
    exact hW
  exact ⟨hCr, hsp', hac',
    fun x hx y hy h => Subtype.ext (hT.2.2.2.1 x hx y hy (D.le_mono le_top h)),
    fun x hx y hy h => hT.2.2.2.2.1 x hx y hy (D.lt_mono le_top h), hcs'⟩

end General

/-- **A class of targets closed under open restriction**: with `(N, B, D)` it contains
`(W, B.restrictOpens W, (D.restrict W).toSubtype)` for every open `W`. -/
def RestrictClosed {κ : ℝ}
    (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop) :
    Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure κ N) (D : Causal.Causality N)
    (W : Opens N), P N B D → P W (B.restrictOpens W) ((D.restrict W).toSubtype)

/-- **The class of record is closed under open restriction** (a subspace of a Hausdorff, second
countable space is; `IsParticleStructure.restrictOpens`). -/
theorem restrictClosed_extensionTargets : RestrictClosed extensionTargets.{u} := by
  intro N _ B D W h
  obtain ⟨_, _, hp⟩ := h
  exact ⟨inferInstance, inferInstance, hp.restrictOpens⟩

/-- **DEC-279's class is closed under open restriction** (the restriction of a causal Causality is
causal, `isCausal_restrict_toSubtype`). -/
theorem restrictClosed_causalExtensionTargets : RestrictClosed causalExtensionTargets.{u} :=
  fun N _ B D W h => ⟨restrictClosed_extensionTargets N B D W h.1, isCausal_restrict_toSubtype h.2 W⟩

namespace ExtensionFor

/-! ## 2. Every κ: the restriction of an extension, common sub-extensions -/

section Kappa

variable {κ : ℝ} {M : Type u} [TopologicalSpace M]
  {P Q : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
  {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}

theorem image_codRestrict_eq (e : ExtensionFor P A C S) {W : Opens e.N} (hW : range e.i ⊆ W) :
    Set.codRestrict e.i W (fun x => hW ⟨x, rfl⟩) '' S = Subtype.val ⁻¹' (e.i '' S) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, hxw⟩
    exact ⟨x, hx, Subtype.ext hxw⟩

/-- **The Cauchy embedding of `M` into an open `W ⊇ i(M)` carrying `i(S)` as a Cauchy surface**
(through (i)). -/
theorem isCauchyEmbeddingFor_codRestrict (e : ExtensionFor P A C S) {W : Opens e.N}
    (hW : range e.i ⊆ W) (hc : e.D.IsCauchySurfaceOn W (e.i '' S)) :
    A.IsCauchyEmbeddingFor (e.B.restrictOpens W) C ((e.D.restrict W).toSubtype)
      (Set.codRestrict e.i W fun x => hW ⟨x, rfl⟩) S := by
  refine ⟨e.isCauchy.1.codRestrict W _, e.isCauchy.2.1, ?_⟩
  rw [e.image_codRestrict_eq hW]
  exact e.isCauchy.2.2.restrictOpens ((image_subset_range _ _).trans hW) hc

/-- **The restriction of an extension to an open `W ⊇ i(M)` carrying `i(S)` as a Cauchy surface**,
an extension in a class closed under restriction. -/
def restrictCauchy (e : ExtensionFor P A C S) (hP : RestrictClosed P) (W : Opens e.N)
    (hW : range e.i ⊆ W) (hc : e.D.IsCauchySurfaceOn W (e.i '' S)) : ExtensionFor P A C S where
  N := W
  B := e.B.restrictOpens W
  D := (e.D.restrict W).toSubtype
  i := Set.codRestrict e.i W fun x => hW ⟨x, rfl⟩
  mem := hP e.N e.B e.D W e.mem
  isCauchy := e.isCauchyEmbeddingFor_codRestrict hW hc

/-- **The restriction lies below the extension**, through the inclusion. -/
theorem restrictCauchy_le (e : ExtensionFor P A C S) (hP : RestrictClosed P) (W : Opens e.N)
    (hW : range e.i ⊆ W) (hc : e.D.IsCauchySurfaceOn W (e.i '' S)) : e.restrictCauchy hP W hW hc ≤ e := by
  refine ⟨Subtype.val, ⟨?_, (e.restrictCauchy hP W hW hc).isCauchy.2.2, ?_⟩, rfl⟩
  · rcases isEmpty_or_nonempty W with hE | hne
    · haveI : IsEmpty M := ⟨fun x => isEmptyElim (⟨e.i x, hW ⟨x, rfl⟩⟩ : W)⟩
      haveI : IsEmpty e.N := e.isCauchy.1.isEmpty_of_isEmpty
      haveI : IsEmpty (e.restrictCauchy hP W hW hc).N := hE
      exact isIsometricEmbedding_of_isEmpty _
    · exact isIsometricEmbedding_restrictOpens e.B W
  · rw [← image_comp]
    exact e.isCauchy.2.2

/-- **A common sub-extension of `e₁` and `e₂`, realised in `e₁`** (NOTES-3+1 N35 § 2, as
lean-causal's `IsCGHD`; DEC-213): an open `W ⊇ i₁(M)` of `N₁` of which `i₁(S)` is a Cauchy
surface, with an isometric embedding `f : W → N₂` such that `f ∘ i₁ = i₂`. -/
def IsCommonSub (e₁ e₂ : ExtensionFor P A C S) (W : Opens e₁.N) : Prop :=
  range e₁.i ⊆ W ∧ e₁.D.IsCauchySurfaceOn W (e₁.i '' S) ∧
    ∃ f : W → e₂.N, (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f ∧
      ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x

/-- **The base: `i₁(M)` is a common sub-extension** (with `i₂ ∘ i₁⁻¹`). -/
theorem isCommonSub_rangeOpens (e₁ e₂ : ExtensionFor P A C S) :
    IsCommonSub e₁ e₂ e₁.isCauchy.1.rangeOpens := by
  obtain ⟨f, hf, hfi⟩ := e₁.isCauchy.1.exists_range_comp e₂.isCauchy.1
  exact ⟨fun _ h => h, e₁.isCauchy.isCauchySurfaceOn_rangeOpens, f, hf, fun x _ => hfi x⟩

/-- **The map of a common sub-extension is a Cauchy embedding** `(W, i₁(S)) → (N₂, i₂(S))`. -/
theorem IsCommonSub.isCauchyEmbeddingFor {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x) :
    (e₁.B.restrictOpens W).IsCauchyEmbeddingFor e₂.B ((e₁.D.restrict W).toSubtype) e₂.D f
      (Subtype.val ⁻¹' (e₁.i '' S)) := by
  refine ⟨hf, e₁.isCauchy.2.2.restrictOpens ((image_subset_range _ _).trans hW.1) hW.2.1, ?_⟩
  have himg : f '' (Subtype.val ⁻¹' (e₁.i '' S)) = e₂.i '' S := by
    ext y
    constructor
    · rintro ⟨w, ⟨x, hx, hxw⟩, rfl⟩
      have : w = ⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩ := Subtype.ext hxw.symm
      subst this
      exact ⟨x, hx, (hfi x _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨e₁.i x, hW.1 ⟨x, rfl⟩⟩, ⟨x, hx, rfl⟩, hfi x _⟩
  rw [himg]
  exact e₂.isCauchy.2.2

/-- **(iv) A common sub-extension read as an extension** (by (i)): `e₁` restricted to `W`. -/
def commonSubExt (hP : RestrictClosed P) {e₁ e₂ : ExtensionFor P A C S} {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) : ExtensionFor P A C S :=
  e₁.restrictCauchy hP W hW.1 hW.2.1

/-- **(iv) It lies below `e₁`** (the inclusion). -/
theorem commonSubExt_le_left (hP : RestrictClosed P) {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) : commonSubExt hP hW ≤ e₁ :=
  e₁.restrictCauchy_le hP W hW.1 hW.2.1

/-- **(iv) It lies below `e₂`**, through any map `f` of `W`; the diagram commutes. -/
theorem commonSubExt_le_right (hP : RestrictClosed P) {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) : commonSubExt hP hW ≤ e₂ := by
  obtain ⟨f, hf, hfi⟩ := hW.2.2
  have hc := hW.isCauchyEmbeddingFor hf hfi
  refine ⟨f, ?_, funext fun x => hfi x _⟩
  show (e₁.B.restrictOpens W).IsCauchyEmbeddingFor e₂.B ((e₁.D.restrict W).toSubtype) e₂.D f
    (Set.codRestrict e₁.i W (fun x => hW.1 ⟨x, rfl⟩) '' S)
  rw [e₁.image_codRestrict_eq hW.1]
  exact hc

/-- **(iv) Every element of the paper's set is a common sub-extension** (l.2692–2701): an
extension `e` (of any class) with a Cauchy embedding `j₁` into `e₁` and an isometric embedding
`j₂` into `e₂`, both over `M`, gives the common sub-extension `j₁(N)` with the map `j₂ ∘ j₁⁻¹`.
(The converse is `commonSubExt_le_left`, `commonSubExt_le_right`.) -/
theorem isCommonSub_rangeOpens_of_cauchyEmbedding {e₁ e₂ : ExtensionFor P A C S}
    (e : ExtensionFor Q A C S) {j₁ : e.N → e₁.N} {j₂ : e.N → e₂.N}
    (hj₁ : e.B.IsCauchyEmbeddingFor e₁.B e.D e₁.D j₁ (e.i '' S)) (hj₁i : j₁ ∘ e.i = e₁.i)
    (hj₂ : e.B.IsIsometricEmbedding e₂.B j₂) (hj₂i : j₂ ∘ e.i = e₂.i) :
    IsCommonSub e₁ e₂ hj₁.1.rangeOpens := by
  obtain ⟨f, hf, hfi⟩ := hj₁.1.exists_range_comp hj₂
  refine ⟨?_, ?_, f, hf, fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨e.i x, congrFun hj₁i x⟩
  · exact hj₁.isCauchySurfaceOn_rangeOpens_of_eq (by rw [← image_comp, hj₁i])
  · have : (⟨e₁.i x, hx⟩ : hj₁.1.rangeOpens) = ⟨j₁ (e.i x), mem_range_self _⟩ :=
      Subtype.ext (congrFun hj₁i x).symm
    rw [this, hfi]
    exact congrFun hj₂i x

/-- **(iv) The maximal element cannot be extended** (l.2703–2704, « which cannot be
simultaneously extended »): if `U` is a maximal common sub-extension and an extension `e`
(of any class) has a Cauchy embedding `j₁` into `e₁` and an isometric embedding `j₂` into `e₂` over
`M` whose image `j₁(N)` contains `U`, then `j₁(N) = U`. -/
theorem IsCommonSub.range_eq_of_maximal {e₁ e₂ : ExtensionFor P A C S} {U : Opens e₁.N}
    (hU : Maximal (IsCommonSub e₁ e₂) U) (e : ExtensionFor Q A C S) {j₁ : e.N → e₁.N}
    {j₂ : e.N → e₂.N} (hj₁ : e.B.IsCauchyEmbeddingFor e₁.B e.D e₁.D j₁ (e.i '' S))
    (hj₁i : j₁ ∘ e.i = e₁.i) (hj₂ : e.B.IsIsometricEmbedding e₂.B j₂) (hj₂i : j₂ ∘ e.i = e₂.i)
    (hU' : (U : Set e₁.N) ⊆ range j₁) : range j₁ = U :=
  Subset.antisymm
    (hU.2 (isCommonSub_rangeOpens_of_cauchyEmbedding e hj₁ hj₁i hj₂ hj₂i) hU') hU'

/-- **(iv) The printed maximality** (l.2692–2704): for a maximal common sub-extension `U`, every
extension `e` with Cauchy embeddings into `e₁` and `e₂` over `M` which receives a map `k` from `U`
compatible with the inclusion into `e₁` (`j₁ ∘ k = val`) is reached: `k` is onto. -/
theorem IsCommonSub.surjective_of_maximal {e₁ e₂ : ExtensionFor P A C S} {U : Opens e₁.N}
    (hU : Maximal (IsCommonSub e₁ e₂) U) (e : ExtensionFor Q A C S) {j₁ : e.N → e₁.N}
    {j₂ : e.N → e₂.N} (hj₁ : e.B.IsCauchyEmbeddingFor e₁.B e.D e₁.D j₁ (e.i '' S))
    (hj₁i : j₁ ∘ e.i = e₁.i) (hj₂ : e.B.IsIsometricEmbedding e₂.B j₂) (hj₂i : j₂ ∘ e.i = e₂.i)
    (k : U → e.N) (hk : j₁ ∘ k = Subtype.val) : Surjective k := by
  have hU' : (U : Set e₁.N) ⊆ range j₁ := fun u hu => ⟨k ⟨u, hu⟩, congrFun hk ⟨u, hu⟩⟩
  have heq := IsCommonSub.range_eq_of_maximal hU e hj₁ hj₁i hj₂ hj₂i hU'
  intro y
  have hy : j₁ y ∈ (U : Set e₁.N) := heq ▸ mem_range_self y
  exact ⟨⟨j₁ y, hy⟩, hj₁.1.injective (congrFun hk ⟨j₁ y, hy⟩)⟩

/-- **(iv) The printed maximality, as an isometry** (l.2692–2704): if moreover `k` is an isometric
embedding over `M`, the extension `e` is isometric over `M` to the maximal common sub-extension
(`AntisymmRel` of the preorder of extensions, i.e. equality in $\overline{\mathcal M}$). -/
theorem IsCommonSub.antisymmRel_of_maximal (hR : RestrictClosed P) {e₁ e₂ : ExtensionFor P A C S}
    {U : Opens e₁.N} (hU : Maximal (IsCommonSub e₁ e₂) U) (e : ExtensionFor P A C S)
    {j₁ : e.N → e₁.N} {j₂ : e.N → e₂.N}
    (hj₁ : e.B.IsCauchyEmbeddingFor e₁.B e.D e₁.D j₁ (e.i '' S)) (hj₁i : j₁ ∘ e.i = e₁.i)
    (hj₂ : e.B.IsIsometricEmbedding e₂.B j₂) (hj₂i : j₂ ∘ e.i = e₂.i)
    {k : U → e.N} (hk : (e₁.B.restrictOpens U).IsIsometricEmbedding e.B k)
    (hki : k ∘ (commonSubExt hR hU.1).i = e.i) (hkv : j₁ ∘ k = Subtype.val) :
    AntisymmRel (· ≤ ·) (commonSubExt hR hU.1) e := by
  obtain ⟨φ, hφ, hφI⟩ := hk.surjective_iff.1
    (IsCommonSub.surjective_of_maximal hU e hj₁ hj₁i hj₂ hj₂i k hkv)
  exact le_of_isIso (e₁ := commonSubExt hR hU.1) (e₂ := e) φ hφI
    (funext fun x => (congrFun hφ _).trans (congrFun hki x))

/-- **Instance: if `e₁ ≤ e₂`, all of `N₁` is a common sub-extension.** -/
theorem isCommonSub_top_of_le {e₁ e₂ : ExtensionFor P A C S} (h : e₁ ≤ e₂) :
    IsCommonSub e₁ e₂ ⊤ := by
  obtain ⟨j, hj, hji⟩ := h
  refine ⟨fun _ _ => trivial, e₁.isCauchy.2.2.2.2.2.2.2, j ∘ Subtype.val, ?_,
    fun x _ => congrFun hji x⟩
  rcases isEmpty_or_nonempty e₁.N with hE | hne
  · haveI : IsEmpty M := ⟨fun x => isEmptyElim (e₁.i x)⟩
    haveI : IsEmpty e₂.N := e₂.isCauchy.1.isEmpty_of_isEmpty
    haveI : IsEmpty (⊤ : Opens e₁.N) := ⟨fun w => isEmptyElim w.1⟩
    exact isIsometricEmbedding_of_isEmpty _
  · obtain ⟨y⟩ := hne
    haveI : Nonempty (⊤ : Opens e₁.N) := ⟨⟨y, trivial⟩⟩
    exact hj.1.comp (isIsometricEmbedding_restrictOpens e₁.B ⊤)

/-- **Instance: if `e₁ ≤ e₂`, the maximal common sub-extension is all of `N₁`.** -/
theorem maximal_top_of_le {e₁ e₂ : ExtensionFor P A C S} (h : e₁ ≤ e₂) :
    Maximal (IsCommonSub e₁ e₂) ⊤ :=
  ⟨isCommonSub_top_of_le h, fun _ _ _ => le_top⟩

end Kappa

/-! ## 3. κ = −1: uniqueness of the map, agreement, the chain bound, Zorn -/

section Neg

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}

/-- **(ii) The map of a common sub-extension is unique** (`bbslem:coincide`, DEC-277, through
(i)): two isometric embeddings of `W` into a Hausdorff singular AdS structure agreeing on
`i₁(M)` are equal. -/
theorem commonSubMap_eq (e₁ : ExtensionFor P A C S)
    (h₁ : extensionTargets e₁.N e₁.B e₁.D) {W : Opens e₁.N} (hW : range e₁.i ⊆ W)
    (hc : e₁.D.IsCauchySurfaceOn W (e₁.i '' S)) {N' : Type*} [TopologicalSpace N'] [T2Space N']
    {B' : SingularKStructure (-1) N'} {f g : W → N'}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding B' f)
    (hg : (e₁.B.restrictOpens W).IsIsometricEmbedding B' g)
    (heq : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = g ⟨e₁.i x, hx⟩) : f = g := by
  rcases isEmpty_or_nonempty W with hE | hne
  · funext w
    exact isEmptyElim w
  obtain ⟨_, _, hpart⟩ := h₁
  have hS := e₁.isCauchy.2.2.restrictOpens ((image_subset_range _ _).trans hW) hc
  refine hf.eq_of_eqOn_isCauchySurfaceFor hpart.restrictOpens hg hS ?_
  rintro w ⟨x, -, hxw⟩
  have : w = ⟨e₁.i x, hW ⟨x, rfl⟩⟩ := Subtype.ext hxw.symm
  subst this
  exact heq x _

/-- **(ii) The maps agree on the smaller open**: for common sub-extensions `W ≤ W'` with maps `f`,
`f'`, `f' ∘ inclusion = f`. -/
theorem commonSubMap_comp_inclusion {e₁ e₂ : ExtensionFor P A C S}
    (h₁ : extensionTargets e₁.N e₁.B e₁.D) [T2Space e₂.N] {W W' : Opens e₁.N} (hWW' : W ≤ W')
    (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N} {f' : W' → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f)
    (hfi : ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x)
    (hf' : (e₁.B.restrictOpens W').IsIsometricEmbedding e₂.B f')
    (hfi' : ∀ x (hx : e₁.i x ∈ W'), f' ⟨e₁.i x, hx⟩ = e₂.i x) :
    f' ∘ Set.inclusion hWW' = f := by
  rcases isEmpty_or_nonempty W with hE | hne
  · funext w
    exact isEmptyElim w
  refine (e₁.commonSubMap_eq h₁ hW.1 hW.2.1 hf
    (hf'.comp (isIsometricEmbedding_inclusion e₁.B hWW')) fun x hx => ?_).symm
  rw [hfi x hx]
  exact (hfi' x (hWW' hx)).symm

/-- **(iii) A non-empty chain of common sub-extensions has its union as an upper bound** (the
union is a common sub-extension: the Cauchy clause by `causality_isCauchySurfaceOn_sSup_of_directedOn`
with antisymmetry from causality, the glued map an isometric embedding: local, injective along the
chain). The class is contained in DEC-279's. -/
theorem isCommonSub_sSup
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} {c : Set (Opens e₁.N)} (hc : ∀ W ∈ c, IsCommonSub e₁ e₂ W)
    (hch : IsChain (· ≤ ·) c) (hne : c.Nonempty) : IsCommonSub e₁ e₂ (sSup c) := by
  obtain ⟨W₀, hW₀⟩ := hne
  have h₁ : extensionTargets e₁.N e₁.B e₁.D := (hP _ _ _ e₁.mem).1
  have hcaus : e₁.D.IsCausal := (hP _ _ _ e₁.mem).2
  haveI : T2Space e₁.N := h₁.1
  haveI : T2Space e₂.N := (hP _ _ _ e₂.mem).1.1
  have hrange : range e₁.i ⊆ ((sSup c : Opens e₁.N) : Set e₁.N) :=
    (hc W₀ hW₀).1.trans (le_sSup hW₀ : W₀ ≤ sSup c)
  refine ⟨hrange, causality_isCauchySurfaceOn_sSup_of_directedOn hch.directedOn
    (fun x y hxy hyx => hcaus (e₁.D.le_mono le_top hxy) (e₁.D.le_mono le_top hyx))
    fun W hW => (hc W hW).2.1, ?_⟩
  choose fW hfW hfiW using fun W (hW : W ∈ c) => (hc W hW).2.2
  have hagree : ∀ W (hW : W ∈ c) W' (hW' : W' ∈ c) (x : e₁.N) (hx : x ∈ W) (hx' : x ∈ W'),
      fW W hW ⟨x, hx⟩ = fW W' hW' ⟨x, hx'⟩ := by
    intro W hW W' hW' x hx hx'
    rcases hch.total hW hW' with h | h
    · exact (congrFun (commonSubMap_comp_inclusion h₁ h (hc W hW) (hfW W hW) (hfiW W hW) (hfW W' hW')
        (hfiW W' hW')) ⟨x, hx⟩).symm
    · exact congrFun (commonSubMap_comp_inclusion h₁ h (hc W' hW') (hfW W' hW') (hfiW W' hW') (hfW W hW)
        (hfiW W hW)) ⟨x, hx'⟩
  choose Wx hWx hxW using fun x : ↥(sSup c) => Opens.mem_sSup.1 x.2
  let F : ↥(sSup c) → e₂.N := fun x => fW (Wx x) (hWx x) ⟨x, hxW x⟩
  have hF : ∀ W (hW : W ∈ c) (w : W), F ⟨w, (le_sSup hW : W ≤ sSup c) w.2⟩ = fW W hW w :=
    fun W hW w => hagree _ _ _ _ _ _ _
  refine ⟨F, ?_, fun x hx =>
    (hagree _ _ W₀ hW₀ _ _ ((hc W₀ hW₀).1 ⟨x, rfl⟩)).trans (hfiW W₀ hW₀ x _)⟩
  rcases isEmpty_or_nonempty ↥(sSup c) with hE | hne
  · haveI : IsEmpty M := ⟨fun x => isEmptyElim (⟨e₁.i x, hrange ⟨x, rfl⟩⟩ : ↥(sSup c))⟩
    haveI : IsEmpty e₂.N := e₂.isCauchy.1.isEmpty_of_isEmpty
    exact isIsometricEmbedding_of_isEmpty F
  have hloc : ∀ x : ↥(sSup c), ∃ φ' : OpenPartialHomeomorph ↥(sSup c) e₂.N,
      x ∈ φ'.source ∧ EqOn F φ' φ'.source ∧ (e₁.B.restrictOpens (sSup c)).IsIso e₂.B φ' := by
    intro x
    have hW := hWx x
    haveI : Nonempty (Wx x) := ⟨⟨x, hxW x⟩⟩
    obtain ⟨ι, hιs, hι, hιI⟩ := isIsometricEmbedding_inclusion e₁.B (le_sSup hW : Wx x ≤ sSup c)
    obtain ⟨ψ, hψs, hψ, hψI⟩ := hfW (Wx x) hW
    have htgt : ι.target = range (Set.inclusion (le_sSup hW : Wx x ≤ sSup c)) := by
      rw [← ι.image_source_eq_target, hιs, image_univ, hι]
    refine ⟨ι.symm.trans ψ, ?_, fun y hy => ?_, hιI.symm.trans hψI⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hψs,
        preimage_univ, inter_univ, htgt]
      exact ⟨⟨x, hxW x⟩, rfl⟩
    · have hy' : y ∈ ι.target := hy.1
      have h1 := ι.right_inv hy'
      rw [hι] at h1
      have hyw : y = ⟨(ι.symm y : e₁.N), (le_sSup hW : Wx x ≤ sSup c) (ι.symm y).2⟩ :=
        Subtype.ext (congrArg Subtype.val h1).symm
      show F y = ψ (ι.symm y)
      rw [hψ]
      calc F y = F ⟨(ι.symm y : e₁.N), (le_sSup hW : Wx x ≤ sSup c) (ι.symm y).2⟩ :=
            congrArg F hyw
        _ = fW (Wx x) hW (ι.symm y) := hF _ hW _
  have hinj : Injective F := by
    intro x y hxy
    rcases hch.total (hWx x) (hWx y) with h | h
    · have e1 : F x = fW (Wx y) (hWx y) ⟨x, h (hxW x)⟩ :=
        hagree _ _ _ _ _ _ _
      have := (hfW _ (hWx y)).injective (e1.symm.trans hxy)
      exact Subtype.ext (Subtype.mk.inj this)
    · have e2 : F y = fW (Wx x) (hWx x) ⟨y, h (hxW y)⟩ :=
        hagree _ _ _ _ _ _ _
      have := (hfW _ (hWx x)).injective (hxy.trans e2)
      exact Subtype.ext (Subtype.mk.inj this)
  have hlh : IsLocalHomeomorph F := IsLocalHomeomorph.mk F fun x => by
    obtain ⟨φ', h1, h2, -⟩ := hloc x
    exact ⟨φ', h1, h2⟩
  have hOE := hlh.isOpenEmbedding_of_injective hinj
  refine ⟨hOE.toOpenPartialHomeomorph F, IsOpenEmbedding.toOpenPartialHomeomorph_source _ hOE,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hOE,
    isIso_of_locally_eqOn fun x _ => ?_⟩
  obtain ⟨φ', h1, h2, h3⟩ := hloc x
  refine ⟨φ', h1, fun y hy => ?_, h3⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hOE]
  exact h2 hy

/-- **(iii) Zorn: a maximal common sub-extension exists** above `i₁(M)` (« Reasoning as in the
previous proposition, we get that this set admits a maximal element », l.2703), for every class
contained in DEC-279's. -/
theorem exists_maximal_isCommonSub
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (e₁ e₂ : ExtensionFor P A C S) :
    ∃ U, e₁.isCauchy.1.rangeOpens ≤ U ∧ Maximal (IsCommonSub e₁ e₂) U := by
  obtain ⟨U, hle, hmax⟩ := zorn_le_nonempty₀ {W | IsCommonSub e₁ e₂ W}
    (fun c hcs hch y hy => ⟨sSup c, isCommonSub_sSup hP (fun W hW => hcs hW) hch ⟨y, hy⟩,
      fun z hz => le_sSup hz⟩) _ (isCommonSub_rangeOpens e₁ e₂)
  exact ⟨U, hle, hmax⟩

/-- **(ii) Existence and uniqueness of the map** of a common sub-extension. -/
theorem IsCommonSub.existsUnique_map {e₁ e₂ : ExtensionFor P A C S}
    (h₁ : extensionTargets e₁.N e₁.B e₁.D) [T2Space e₂.N] {W : Opens e₁.N}
    (hW : IsCommonSub e₁ e₂ W) :
    ∃! f : W → e₂.N, (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f ∧
      ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x := by
  obtain ⟨f, hf, hfi⟩ := hW.2.2
  refine ⟨f, ⟨hf, hfi⟩, fun g ⟨hg, hgi⟩ => ?_⟩
  exact e₁.commonSubMap_eq h₁ hW.1 hW.2.1 hg hf fun x hx => by rw [hfi, hgi]

/-- **(iii) The whole statement**: a maximal common sub-extension `U ⊇ i₁(M)` with its unique map
`ψ`, read as an extension below `e₁` and `e₂` which no compatible extension enlarges. -/
theorem exists_maximal_commonSub
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hR : RestrictClosed P) (e₁ e₂ : ExtensionFor P A C S) :
    ∃ (U : Opens e₁.N) (hU : Maximal (IsCommonSub e₁ e₂) U),
      e₁.isCauchy.1.rangeOpens ≤ U ∧ commonSubExt hR hU.1 ≤ e₁ ∧ commonSubExt hR hU.1 ≤ e₂ ∧
      (∃! ψ : U → e₂.N, (e₁.B.restrictOpens U).IsIsometricEmbedding e₂.B ψ ∧
        ∀ x (hx : e₁.i x ∈ U), ψ ⟨e₁.i x, hx⟩ = e₂.i x) := by
  obtain ⟨U, hle, hU⟩ := exists_maximal_isCommonSub hP e₁ e₂
  haveI : T2Space e₂.N := (hP _ _ _ e₂.mem).1.1
  exact ⟨U, hU, hle, commonSubExt_le_left hR hU.1, commonSubExt_le_right hR hU.1,
    hU.1.existsUnique_map (hP _ _ _ e₁.mem).1⟩

/-- **Instance: if `e₂ ≤ e₁` through `j`, the greatest common sub-extension is `j(N₂)`.** -/
theorem isGreatest_rangeOpens_of_le {e₁ e₂ : ExtensionFor P A C S}
    (h₁ : extensionTargets e₁.N e₁.B e₁.D) {j : e₂.N → e₁.N}
    (hj : e₂.B.IsCauchyEmbeddingFor e₁.B e₂.D e₁.D j (e₂.i '' S)) (hji : j ∘ e₂.i = e₁.i) :
    IsGreatest {W | IsCommonSub e₁ e₂ W} hj.1.rangeOpens := by
  haveI : T2Space e₁.N := h₁.1
  refine ⟨?_, fun W hW => ?_⟩
  · obtain ⟨f, hf, hfi⟩ := hj.1.exists_range_comp (IsIsometricEmbedding.id e₂.B)
    refine ⟨?_, ?_, f, hf, fun x hx => ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨e₂.i x, congrFun hji x⟩
    · exact hj.isCauchySurfaceOn_rangeOpens_of_eq (by rw [← image_comp, hji])
    · have : (⟨e₁.i x, hx⟩ : hj.1.rangeOpens) = ⟨j (e₂.i x), mem_range_self _⟩ :=
        Subtype.ext (congrFun hji x).symm
      rw [this, hfi]
      rfl
  · rcases isEmpty_or_nonempty W with hE | hne
    · intro w hw
      exact isEmptyElim (⟨w, hw⟩ : W)
    obtain ⟨f, hf, hfi⟩ := hW.2.2
    have heq : j ∘ f = Subtype.val :=
      e₁.commonSubMap_eq h₁ hW.1 hW.2.1 (hj.1.comp hf)
        (isIsometricEmbedding_restrictOpens e₁.B W) fun x hx => by
          show j (f ⟨e₁.i x, hx⟩) = e₁.i x
          rw [hfi]
          exact congrFun hji x
    intro w hw
    exact ⟨f ⟨w, hw⟩, congrFun heq ⟨w, hw⟩⟩

end Neg

end ExtensionFor

end SingularChartStructure

/-! ## 4. Instances: the static base -/

section Instance

open SingularChartStructure SingularChartStructure.ExtensionFor

/-- **Instance, `e₁ = e₂`**: the static base with itself; the maximal common sub-extension is
everything. -/
theorem adsStatic_maximal_commonSub_self :
    Maximal (IsCommonSub (adsStaticCausalStepSeq 0) (adsStaticCausalStepSeq 0)) ⊤ :=
  maximal_top_of_le le_rfl

/-- **Instance, `e₁ < e₂`**: the static base and its strictly larger extension `adsStaticExtVal`;
the maximal common sub-extension is all of the base. -/
theorem adsStatic_maximal_commonSub_lt :
    Maximal (IsCommonSub (adsStaticCausalStepSeq 0) (adsStaticCausalStepSeq 1)) ⊤ :=
  maximal_top_of_le adsStaticCausalStepSeq_lt.le

/-- **Instance, `e₂ < e₁`**: `adsStaticExtVal` against the static base; the greatest common
sub-extension is a proper open set (the sub-domain), so the maximal element is not `⊤`. -/
theorem adsStatic_greatest_commonSub_gt :
    ∃ U : Opens (adsStaticCausalStepSeq 1).N,
      IsGreatest {W | IsCommonSub (adsStaticCausalStepSeq 1) (adsStaticCausalStepSeq 0) W} U ∧
        U ≠ ⊤ := by
  obtain ⟨j, hj, hji⟩ := adsStaticCausalStepSeq_lt.le
  refine ⟨hj.1.rangeOpens, isGreatest_rangeOpens_of_le (adsStaticCausalStepSeq 1).mem.1 hj hji,
    fun htop => ?_⟩
  have hsurj : Surjective j := fun y => by
    have : y ∈ (hj.1.rangeOpens : Set _) := by rw [htop]; trivial
    exact this
  obtain ⟨φ, hφ, hφI⟩ := hj.1.surjective_iff.1 hsurj
  exact adsStaticCausalStepSeq_lt.not_ge
    (ExtensionFor.le_of_isIso φ hφI (by rw [hφ]; exact hji)).2

/-- **Instance of the hypotheses of `exists_maximal_commonSub`**: DEC-279's class is contained in
itself and closed under restriction (`restrictClosed_causalExtensionTargets`); on the static base
against its larger extension. -/
theorem adsStatic_exists_maximal_commonSub :
    ∃ (U : Opens (adsStaticCausalStepSeq 1).N)
      (hU : Maximal (IsCommonSub (adsStaticCausalStepSeq 1) (adsStaticCausalStepSeq 0)) U),
      commonSubExt restrictClosed_causalExtensionTargets hU.1 ≤ adsStaticCausalStepSeq 0 :=
  let ⟨U, hU, _, _, h, _⟩ := exists_maximal_commonSub (fun _ _ _ _ h => h)
    restrictClosed_causalExtensionTargets (adsStaticCausalStepSeq 1) (adsStaticCausalStepSeq 0)
  ⟨U, hU, h⟩

end Instance

end GX
