import GX.BBS.CauchySurface
import GX.BBS.FutPastLine
import GX.BBS.ParticleStructure
import GX.BBS.AdSCoverCausality

/-!
# BBS § 6.5, Cauchy embeddings of singular κ-spacetimes: an isometric embedding is an abstract `𝕄≥0`-morphism of the Causalities (lean-causal's `Causal.IsEMorphism`), the image of every Cauchy surface is a Cauchy surface, and maximality relative to a class of targets

Target `T-bbs-s6-cauchy-embedding` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-269 (a),
DEC-273 (b); `papers/bbs/NOTES-3+1.md` N16 § 2). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.2577–2596 and l.2650–2652. Imports the strict `GX.BBS.CauchySurface`, `GX.BBS.FutPastLine`,
`GX.BBS.ParticleStructure`, `GX.BBS.AdSCoverCausality` (lean-causal's `Causal.CauchyExtension`
through them; DEC-33: no `Causal.*` import). 0 `sorry`, standard axioms only.

* **`bbsdef:isometric_embedding_cauchy_embedding`** — `colI_v1.tex:2582` — in the ruled reading
  DEC-273 (b): `GX.SingularChartStructure.IsCauchyEmbeddingFor A B C D i S`, every κ: `i` an
  isometric embedding (`IsIsometricEmbedding`: an open embedding along which `A` and `B` are
  isomorphic, `isIsometricEmbedding_iff`), `S` a Cauchy surface of `A` for `C` and `i(S)` one of `B`
  for `D` (`IsCauchySurfaceFor`, DEC-269 (a)). It is lean-causal's notion: `i` is an injective
  abstract `𝕄≥0`-morphism (`IsIsometricEmbedding.isEMorphism`, from `IsIso.isEMorphismOn`),
  `…isEMorphism_injective_isCauchySurface`, `…IsCauchyEmbeddingFor.isCauchyEmbedding`.
* `bbsrem:cauchy_embedding_image_cauchy` — `colI_v1.tex:2586` — partial, unmarked: the clause the
  paper argues, « $l$ intersects $i(S')$ in exactly one point », in full for `N` Hausdorff and `D`
  causal (`…IsCauchyEmbeddingFor.isCauchySurface_image`); the image a Cauchy surface of record
  (`…isCauchySurfaceFor_image`) when it is moreover closed and relationally acausal
  (`…_of_curvesExtend`: acausal when `D` is arc-connected and its curves extend;
  `…_of_isCompact`: closed when `S₂` is compact); the sentence after it,
  `…IsCauchyEmbeddingFor.of_isCauchySurfaceFor`.
* **`bbsdef:maximal_cauchy_embedding_singular`** — `colI_v1.tex:2650` — in the ruled reading
  DEC-273 (b): `GX.SingularChartStructure.IsMaximalFor P A C S` (every Cauchy embedding into a
  member of the class `P` is onto), the printed class `GX.SingularChartStructure.particleTargets`
  (a singular AdS spacetime whose singular points are all time-like lines, `IsParticleStructure`,
  no cone-angle condition: wider than « only massive particles », l.2276–2277, so the maximality
  is stronger) and
  `…IsMaximalCauchy`; « onto, i.e. an isometric homeomorphism »:
  `…IsIsometricEmbedding.surjective_iff`, `…isMaximalCauchy_iff`.

> An isometric embedding $i: (M, S) \to (M', S')$ is a Cauchy embedding if $S'=i(S)$ is a Cauchy
> surface of $M'$. (l.2582–2583)
>
> If $i: M \to M'$ is a Cauchy embedding then the image $i(S')$ of any Cauchy surface $S'$ of $M$ is
> also a Cauchy surface in $M'$. Indeed, for every inextendible causal curve $l$ in $M'$, every
> connected component of the preimage $i^{-1}(l)$ is an inextendible causal curve in $M$, and thus
> intersects $S$. Since $l$ intersects $i(S)$ in exactly one point, $i^{-1}(l)$ is connected. It
> follows that the intersection $l \cap i(S')$ is non-empty and reduced to a single point: $i(S')$
> is a Cauchy surface. (l.2587–2592)
>
> $(M, S)$ is maximal if every Cauchy embedding $i: M \to M'$ into a singular AdS spacetime is onto,
> i.e. an isometric homeomorphism. (l.2651)

## Main declarations

* § 1 `IsIsometricEmbedding`, `isIsometricEmbedding_iff`; **an isomorphism of singular κ-structures
  is an abstract `𝕄≥0`-morphism on its source** (`IsIso.isEMorphismOn`, every κ: chains of curves
  go forward by `IsIso.isCurve` and back by `IsIso.symm`, `IsIso.transGen_curveJoin`,
  `…_symm`), `IsIsometricEmbedding.isEMorphism`.
* § 2 the clauses of a space-like surface move along an isomorphism: `IsIso.isAchronalFor_image`,
  `…isLocallyAchronalFor_image`, `…isEdgeless_image`, `…isSpacelikeC1_image` (the chart change is
  `g ∈ G_κ`, which preserves `kMetric κ` on tangent vectors; `GX.kPolar_fderiv_eq_zero`: the
  differential of a map into `X_κ` is tangent), `…isSpacelikeSurface_image`.
* § 3 the relational clauses: `isAcausal_of_isAcausal` (FutPast's acausality from `D`'s, `D`
  causal), `IsIso.isAchronal_image`.
* § 4–6 the three labels, as above.
* § 7 instances: the identity of the flat sheet marked by `t = 0`
  (`GX.sheetStructure_isCauchyEmbeddingFor_id`, `…_isCauchyEmbedding_id`), every hypothesis of the
  remark at it (`GX.sheetStructure_cauchy_embedding_image_instance`), a member of the printed class
  (`GX.adsCoverStructure_particleTargets`: `ũAdS₃`, a topological 3-manifold,
  `GX.adsCover_isTopologicalManifold`); non-instance `GX.sheetStructure_not_isCauchyEmbeddingFor_insert`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « isometric embedding » (l.2582) | ✓ reading DEC-273 (b): an open embedding with `IsIso` along it (the printed smooth isometric embedding of 3-manifolds is open by invariance of domain) |
| « $(M, S)$ », `S` a Cauchy surface of `M` | ✓ `A.IsCauchySurfaceFor C S`, a clause |
| « a Cauchy surface of $M'$ » | ✓ `B.IsCauchySurfaceFor D (i '' S)` (DEC-269 (a)) |
| singular AdS spacetimes | ⚠ weakened: every κ, every singular κ-structure (DEC-214); the printed class at κ = −1 |
| remark: `M'` (Hausdorff, globally hyperbolic) | ⚠ strengthened: `T2Space N` (automatic in the printed class, `particleTargets_t2Space`) and lean-causal's `D.IsCausal`; for the definition of record also `i(S')` closed and `D`-acausal (or `D` arc-connected with `CurvesExtend`) |
| « into a singular AdS spacetime » (l.2651) | ✓ reading DEC-273 (b): a class `P`, in the universe of `M`; the printed one `particleTargets` = `IsSingularAdSSpacetime` ∧ `IsParticleStructure` |
| « only massive particles » (l.2277), the class of targets | ⚠ widened: `IsParticleStructure` has no cone-angle condition, so the class contains the massive class (`IsMassiveParticleStructure`) and `IsMaximalCauchy` implies maximality for it (`IsMaximalFor.mono`); it is contained in the literal class « singular AdS spacetime » (`IsSingularAdSSpacetime` alone), for which maximality would be stronger still |

## SCOPE (disclosed)

* **(a) The remark.** The paper argues that every inextensible causal curve meets `i(S')`
  exactly once (l.2587–2592) and leaves implicit that `i(S')` is a closed, acausal space-like
  surface; in the smooth Lorentzian setting closedness and acausality follow from « met exactly
  once » by standard arguments (O'Neill 14.29). They are hypotheses here only because the abstract
  Causality of record does not supply them. The local clauses are proved here along the
  isomorphism; closedness and the relational acausality of the image are hypotheses (closedness
  follows from compactness of `S'`, which § 6.5 assumes of `S` only, l.2578).
* **(b) Not here**: `bbslem:coincide`, `bbslem:causalconvex`, `bbscor:bordgh`,
  `bbsprop:extension1` (T-bbs-s6-extension); no instance of maximality (it needs the maximal
  extension) and no non-surjective Cauchy embedding (it needs the restriction of a structure to an
  open set, which the library does not have). Non-vacuity is shown only at κ = 0 (the flat
  sheet's Cauchy embedding). `ũAdS₃` is a member of the printed class but has no Cauchy surface,
  and no κ = −1 Cauchy surface of record exists yet, so the non-vacuity of `IsMaximalCauchy` for
  the printed class waits on a κ = −1 globally hyperbolic example.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Relation Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- **The differential of a map into `X_κ` is tangent**: if `f` takes its values in `X_κ` on an
open set `D`, then `kPolar κ (f u) (df_u v) = 0` (differentiate `F_κ ∘ f = 1` along
`t ↦ u + t v`). -/
theorem kPolar_fderiv_eq_zero {κ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → KAmb 2} {D : Set E} (hD : IsOpen D) (hf : DifferentiableOn ℝ f D)
    (h1 : ∀ u ∈ D, f u ∈ kModel κ 2) {u : E} (hu : u ∈ D) (v : E) :
    kPolar κ (f u) (fderiv ℝ f u v) = 0 := by
  set w := fderiv ℝ f u v
  have hfu : HasFDerivAt f (fderiv ℝ f u) u := (hf.differentiableAt (hD.mem_nhds hu)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hc : HasDerivAt (fun t : ℝ => f (u + t • v)) w 0 := by
    have hfu' : HasFDerivAt f (fderiv ℝ f u) (u + (0 : ℝ) • v) := by simpa using hfu
    exact hfu'.comp_hasDerivAt (0 : ℝ) hl
  set c := fun t : ℝ => f (u + t • v)
  have hc0 : c 0 = f u := by simp [c]
  have h1' : HasDerivAt (fun t => (c t).1) w.1 0 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := c 0)).comp_hasDerivAt (0 : ℝ) hc
  have h2' : HasDerivAt (fun t => (c t).2) w.2 0 :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := c 0)).comp_hasDerivAt (0 : ℝ) hc
  have h21 : HasDerivAt (fun t => (c t).2.1) w.2.1 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
      (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have h22 : HasDerivAt (fun t => (c t).2.2) w.2.2 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp
      (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hfun : (fun t => kForm κ (c t)) =
      fun t => (c t).1 * (c t).1 + κ * (-((c t).2.1 * (c t).2.1) + ‖(c t).2.2‖ ^ 2) := by
    funext t; simp only [kForm, Causal.Flat.minkQ]; ring
  have hg : HasDerivAt (fun t => kForm κ (c t))
      (2 * ((c 0).1 * w.1 + κ * (-((c 0).2.1 * w.2.1) + inner ℝ (c 0).2.2 w.2.2))) 0 := by
    rw [hfun]
    refine ((h1'.mul h1').add (((h21.mul h21).neg.add h22.norm_sq).const_mul κ)).congr_deriv ?_
    ring
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), kForm κ (c t) = 1 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), u + t • v ∈ D :=
      hl.continuousAt.preimage_mem_nhds (by simpa using hD.mem_nhds hu)
    filter_upwards [this] with t ht using h1 _ ht
  have hg0 : HasDerivAt (fun t => kForm κ (c t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
  have := hg.unique hg0
  rw [hc0] at this
  simp only [kPolar, Causal.Flat.minkB]
  linarith

namespace SingularChartStructure

universe u v

variable {κ : ℝ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-! ## 1. Isometric embeddings, and the abstract `𝕄≥0`-morphism of their Causalities -/

/-- **An isometric embedding of singular κ-structures** (l.2582, DEC-273 (b), the reading (a) of
the target): `i` is an open partial homeomorphism `ψ` with source all of `M` along which `A` and `B`
are isomorphic (`IsIso`). Equivalently (`isIsometricEmbedding_iff`, `M` nonempty) `i` is an open
embedding with `A.IsIso B hi.toOpenPartialHomeomorph`. -/
def IsIsometricEmbedding (A : SingularKStructure κ M) (B : SingularKStructure κ N) (i : M → N) :
    Prop :=
  ∃ ψ : OpenPartialHomeomorph M N, ψ.source = univ ∧ (ψ : M → N) = i ∧ A.IsIso B ψ

variable {A : SingularKStructure κ M} {B : SingularKStructure κ N}

/-- `IsIso` depends only on the source and the underlying map. -/
theorem isIso_congr {φ φ' : OpenPartialHomeomorph M N} (hs : φ.source = φ'.source)
    (hf : (φ : M → N) = φ') : A.IsIso B φ ↔ A.IsIso B φ' := by
  unfold IsIso; rw [hs, hf]

/-- **The form of DEC-273 (b)**: an isometric embedding is an open embedding `i` with
`A.IsIso B hi.toOpenPartialHomeomorph`. -/
theorem isIsometricEmbedding_iff [Nonempty M] {i : M → N} :
    A.IsIsometricEmbedding B i ↔
      ∃ hi : IsOpenEmbedding i, A.IsIso B (hi.toOpenPartialHomeomorph i) := by
  constructor
  · rintro ⟨ψ, hs, rfl, hI⟩
    have hi : IsOpenEmbedding ψ := ψ.to_isOpenEmbedding hs
    exact ⟨hi, (isIso_congr (hs.trans (IsOpenEmbedding.toOpenPartialHomeomorph_source _ hi).symm)
      (IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hi).symm).1 hI⟩
  · rintro ⟨hi, hI⟩
    exact ⟨_, IsOpenEmbedding.toOpenPartialHomeomorph_source _ hi,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply _ hi, hI⟩

/-- An isometric embedding is an open embedding. -/
theorem IsIsometricEmbedding.isOpenEmbedding {i : M → N} (h : A.IsIsometricEmbedding B i) :
    IsOpenEmbedding i := by
  obtain ⟨ψ, hs, rfl, -⟩ := h
  exact ψ.to_isOpenEmbedding hs

/-- An isometric embedding is injective. -/
theorem IsIsometricEmbedding.injective {i : M → N} (h : A.IsIsometricEmbedding B i) :
    Injective i :=
  h.isOpenEmbedding.injective

/-- The relations of a precausality equal to `A.precausality`, as chains of curves. -/
theorem le_iff_of_toPrecausality {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality)
    (V : TopologicalSpace.Opens M) (x y : M) :
    C.le V x y ↔ TransGen (CurveJoin (A.IsCurve (KLe κ)) V) x y := by
  rw [← A.precausality_le_iff, ← hC]

theorem lt_iff_of_toPrecausality {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality)
    (V : TopologicalSpace.Opens M) (x y : M) :
    C.lt V x y ↔ TransGen (CurveJoin (A.IsCurve (KLt κ)) V) x y := by
  rw [← A.precausality_lt_iff, ← hC]

/-- **An isomorphism carries chains of curves**: a chain inside `V ⊆ ψ.source` goes to a chain inside
every `U ⊇ ψ(V)`. -/
theorem IsIso.transGen_curveJoin {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {V : Set M} (hV : V ⊆ ψ.source)
    {U : Set N} (hVU : MapsTo ψ V U) {x y : M} (hxy : TransGen (CurveJoin (A.IsCurve R) V) x y) :
    TransGen (CurveJoin (B.IsCurve R) U) (ψ x) (ψ y) := by
  refine TransGen.lift ψ (fun a b hab => ?_) hxy
  obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hab
  exact ⟨ψ ∘ γ, hψ.isCurve hR hγ (fun s hs => hV (hγV s hs)), fun s hs => hVU (hγV s hs), rfl,
    rfl⟩

/-- **The chains of the image pull back**: a chain inside `ψ(V)`, `V ⊆ ψ.source`, goes by `ψ⁻¹`
to a chain inside `V`. -/
theorem IsIso.transGen_curveJoin_symm {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {V : Set M} (hV : V ⊆ ψ.source)
    {a b : N} (hab : TransGen (CurveJoin (B.IsCurve R) (ψ '' V)) a b) :
    TransGen (CurveJoin (A.IsCurve R) V) (ψ.symm a) (ψ.symm b) := by
  refine TransGen.lift ψ.symm (fun a b hab => ?_) hab
  obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hab
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.symm.source := fun s hs => by
    obtain ⟨u, hu, hue⟩ := hγV s hs
    rw [← hue]; exact ψ.map_source (hV hu)
  refine ⟨ψ.symm ∘ γ, hψ.symm.isCurve hR hγ hT, fun s hs => ?_, rfl, rfl⟩
  obtain ⟨u, hu, hue⟩ := hγV s hs
  show ψ.symm (γ s) ∈ V
  rw [← hue, ψ.left_inv (hV hu)]; exact hu

/-- **An isomorphism of singular κ-structures is an abstract `𝕄≥0`-morphism on its source.** -/
theorem IsIso.isEMorphismOn {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) :
    Causal.IsEMorphismOn C D ⟨ψ.source, ψ.open_source⟩ ψ where
  continuousOn := ψ.continuousOn
  isOpen_image V hV := ψ.isOpen_image_of_subset_source V.isOpen hV
  map_le V U hV hmaps x y hxy := (le_iff_of_toPrecausality hD U _ _).2
    (hψ.transGen_curveJoin (isKInvariant_kle κ) hV hmaps
      ((le_iff_of_toPrecausality hC V x y).1 hxy))
  map_lt V U hV hmaps x y hxy := (lt_iff_of_toPrecausality hD U _ _).2
    (hψ.transGen_curveJoin (isKInvariant_klt κ) hV hmaps
      ((lt_iff_of_toPrecausality hC V x y).1 hxy))
  locally x hx := by
    refine ⟨⟨ψ.source, ψ.open_source⟩, le_rfl, hx, ψ.injOn, fun V' hV' U hU y hy z hz => ?_⟩
    have hV's : (V' : Set M) ⊆ ψ.source := fun _ h => hV' h
    have hmaps : MapsTo ψ V' U := fun w hw => by rw [hU]; exact mem_image_of_mem _ hw
    refine ⟨⟨fun h => (le_iff_of_toPrecausality hD U _ _).2
      (hψ.transGen_curveJoin (isKInvariant_kle κ) hV's hmaps
        ((le_iff_of_toPrecausality hC V' y z).1 h)), fun h => ?_⟩,
      ⟨fun h => (lt_iff_of_toPrecausality hD U _ _).2
      (hψ.transGen_curveJoin (isKInvariant_klt κ) hV's hmaps
        ((lt_iff_of_toPrecausality hC V' y z).1 h)), fun h => ?_⟩⟩
    · have h' := (le_iff_of_toPrecausality hD U _ _).1 h
      rw [hU] at h'
      have := hψ.transGen_curveJoin_symm (isKInvariant_kle κ) hV's h'
      rw [ψ.left_inv (hV's hy), ψ.left_inv (hV's hz)] at this
      exact (le_iff_of_toPrecausality hC V' y z).2 this
    · have h' := (lt_iff_of_toPrecausality hD U _ _).1 h
      rw [hU] at h'
      have := hψ.transGen_curveJoin_symm (isKInvariant_klt κ) hV's h'
      rw [ψ.left_inv (hV's hy), ψ.left_inv (hV's hz)] at this
      exact (lt_iff_of_toPrecausality hC V' y z).2 this

/-- **An isometric embedding is a lean-causal abstract `𝕄≥0`-morphism** (`Causal.IsEMorphism`) of
any Causalities `C`, `D` extending `A.precausality`, `B.precausality`. -/
theorem IsIsometricEmbedding.isEMorphism {i : M → N} (h : A.IsIsometricEmbedding B i)
    {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) : Causal.IsEMorphism C D i := by
  obtain ⟨ψ, hs, rfl, hI⟩ := h
  have hW : (⟨ψ.source, ψ.open_source⟩ : TopologicalSpace.Opens M) = ⊤ := by
    ext x; simp [hs]
  have := hI.isEMorphismOn hC hD
  rw [hW] at this
  exact this

/-! ## 2. Transport of the clauses of a Cauchy surface along an isomorphism -/

section Transport

variable {ψ : OpenPartialHomeomorph M N}

/-- **A curve of the image pulls back**: a curve of `B` with values in `ψ(U)`, `U ⊆ ψ.source`, is
sent by `ψ⁻¹` to a curve of `A` with values in `U`. -/
theorem IsIso.isCurve_symm_comp (hψ : A.IsIso B ψ) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) {U : Set M} (hU : U ⊆ ψ.source) {γ : ℝ → N} (hγ : B.IsCurve R γ)
    (hγU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ '' U) :
    A.IsCurve R (ψ.symm ∘ γ) ∧ ∀ s ∈ Icc (0 : ℝ) 1, ψ.symm (γ s) ∈ U ∧ ψ (ψ.symm (γ s)) = γ s := by
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.symm.source := fun s hs => by
    obtain ⟨u, hu, hue⟩ := hγU s hs
    rw [← hue]; exact ψ.map_source (hU hu)
  refine ⟨hψ.symm.isCurve hR hγ hT, fun s hs => ?_⟩
  obtain ⟨u, hu, hue⟩ := hγU s hs
  rw [← hue, ψ.left_inv (hU hu)]
  exact ⟨hu, rfl⟩

/-- **Achronality inside an open set moves to the image.** -/
theorem IsIso.isAchronalFor_image (hψ : A.IsIso B ψ) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) {U T : Set M} (hU : U ⊆ ψ.source) (hTU : T ⊆ ψ.source)
    (h : IsAchronalFor (A.IsCurve R) U T) : IsAchronalFor (B.IsCurve R) (ψ '' U) (ψ '' T) := by
  rintro γ hγ hγU ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ ⟨s, hs, hne⟩
  obtain ⟨hc, hv⟩ := hψ.isCurve_symm_comp hR hU hγ hγU
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine h _ hc (fun t ht => (hv t ht).1) ?_ ?_ ⟨s, hs, fun he => hne ?_⟩
  · show ψ.symm (γ 0) ∈ T
    rw [← ha', ψ.left_inv (hTU ha)]; exact ha
  · show ψ.symm (γ 1) ∈ T
    rw [← hb', ψ.left_inv (hTU hb)]; exact hb
  · rw [← (hv s hs).2, ← (hv 0 h0).2]
    exact congrArg ψ he

/-- **Local achronality moves to the image** (every invariant `R`). -/
theorem IsIso.isLocallyAchronalFor_image (hψ : A.IsIso B ψ) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) {T : Set M} (hTU : T ⊆ ψ.source)
    (h : IsLocallyAchronalFor (A.IsCurve R) T) : IsLocallyAchronalFor (B.IsCurve R) (ψ '' T) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hUT⟩ := h x hx
  have hU' : U ∩ ψ.source ∈ 𝓝 x := inter_mem hU (ψ.open_source.mem_nhds (hTU hx))
  refine ⟨ψ '' (U ∩ ψ.source), ψ.image_mem_nhds (hTU hx) hU', ?_⟩
  have hsub : ψ '' (U ∩ ψ.source) ∩ ψ '' T ⊆ ψ '' ((U ∩ ψ.source) ∩ T) := by
    rintro _ ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have : b = a := ψ.injOn (hTU hb) ha.2 hab
    subst this
    exact ⟨b, ⟨ha, hb⟩, rfl⟩
  refine IsAchronalFor.mono_set ?_ hsub
  exact hψ.isAchronalFor_image hR inter_subset_right (fun _ h => h.1.2)
    ((hUT.mono_open inter_subset_left).mono_set fun _ h => ⟨h.1.1, h.2⟩)

/-- **The edge condition moves to the image.** -/
theorem IsIso.isEdgeless_image (hψ : A.IsIso B ψ) {T : Set M} (hTU : T ⊆ ψ.source)
    (h : A.IsEdgeless T) : B.IsEdgeless (ψ '' T) := by
  refine ⟨hψ.isLocallyAchronalFor_image (isKInvariant_klt κ) hTU h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨U, hU, hE⟩ := h.2 x hx
  have hxs := hTU hx
  refine ⟨ψ '' (U ∩ ψ.source),
    ψ.image_mem_nhds hxs (inter_mem hU (ψ.open_source.mem_nhds hxs)), ?_⟩
  have hUs : U ∩ ψ.source ⊆ ψ.source := inter_subset_right
  rintro γ hγ hγU ⟨δ, hδ, hδU, hδ0, hδ1⟩ ⟨η, hη, hηU, hη0, hη1⟩
  obtain ⟨hc, hv⟩ := hψ.isCurve_symm_comp (isKInvariant_kle κ) hUs hγ hγU
  obtain ⟨hcδ, hvδ⟩ := hψ.isCurve_symm_comp (isKInvariant_klt κ) hUs hδ hδU
  obtain ⟨hcη, hvη⟩ := hψ.isCurve_symm_comp (isKInvariant_klt κ) hUs hη hηU
  obtain ⟨s, hs, hsT⟩ := hE (ψ.symm ∘ γ) hc (fun t ht => (hv t ht).1.1)
    ⟨ψ.symm ∘ δ, hcδ, fun t ht => (hvδ t ht).1.1, by simp [hδ0],
      by simp [hδ1, ψ.left_inv hxs]⟩
    ⟨ψ.symm ∘ η, hcη, fun t ht => (hvη t ht).1.1, by simp [hη0, ψ.left_inv hxs],
      by simp [hη1]⟩
  exact ⟨s, hs, ⟨_, hsT, (hv s hs).2⟩⟩

/-- **The `C¹` space-like clause moves to the image**: in a chart `e'` of `B` at `ψ x`, `e' ∘ ψ`
is `g • e` near `x` for a chart `e` of `A`; the parametrisation `f` of `e(T)` is replaced by
`g ∘ f` on the part of its domain read in that neighbourhood. `g ∈ G_κ` preserves `kMetric κ` on
tangent vectors, and the differential of `f` is tangent (`kPolar_fderiv_eq_zero`). -/
theorem IsIso.isSpacelikeC1_image (hψ : A.IsIso B ψ) {T : Set M} (hTU : T ⊆ ψ.source)
    (hTreg : T ⊆ A.singᶜ) (h : A.IsSpacelikeC1 T) : B.IsSpacelikeC1 (ψ '' T) := by
  rintro _ ⟨x, hxT, rfl⟩ e' he' hxe'
  have hxs := hTU hxT
  obtain ⟨e, he, hxe⟩ := A.exists_chart (hTreg hxT)
  obtain ⟨g, hg⟩ := hψ.2 x hxs (hTreg hxT) e he hxe e' he' hxe'
  obtain ⟨V, hV, hVe, D, hDo, f, hf, hemb, himg, hpos⟩ := h x hxT e he hxe
  have hW : {y | e' (ψ y) = g • e y} ∩ (ψ.source ∩ ψ ⁻¹' e'.source) ∈ 𝓝 x :=
    inter_mem hg ((ψ.continuousAt hxs).preimage_mem_nhds
      (e'.open_source.mem_nhds hxe') |> inter_mem (ψ.open_source.mem_nhds hxs))
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.1 hW
  have hO : IsOpen (e '' (e.source ∩ W)) := e.isOpen_image_source_inter hWo
  obtain ⟨Ot, hOt, hOteq⟩ := isOpen_induced_iff.1 hO
  set G := (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).toContinuousLinearEquiv
  set D₁ := D ∩ f ⁻¹' Ot
  have hD₁ : IsOpen D₁ := hf.continuousOn.isOpen_inter_preimage hDo hOt
  have hfmem : ∀ u ∈ D, ∃ y ∈ T ∩ V, (e y : KAmb 2) = f u := fun u hu => by
    have : f u ∈ f '' D := ⟨u, hu, rfl⟩
    rw [himg] at this
    obtain ⟨y, hy, hye⟩ := this
    exact ⟨y, hy, hye⟩
  have hmod : ∀ u ∈ D, f u ∈ kModel κ 2 := fun u hu => by
    obtain ⟨y, -, hye⟩ := hfmem u hu
    rw [← hye]; exact (e y).2
  -- reading `f u ∈ Ot` back in `M`
  have hOt_iff : ∀ y ∈ e.source, ((e y : KAmb 2) ∈ Ot ↔ y ∈ W) := fun y hy => by
    constructor
    · intro hyO
      have : e y ∈ Subtype.val ⁻¹' Ot := hyO
      rw [hOteq] at this
      obtain ⟨y₀, ⟨hy₀s, hy₀W⟩, hy₀e⟩ := this
      rw [e.injOn hy₀s hy hy₀e] at hy₀W
      exact hy₀W
    · intro hyW
      have : e y ∈ e '' (e.source ∩ W) := ⟨y, ⟨hy, hyW⟩, rfl⟩
      rw [← hOteq] at this
      exact this
  have hgval : ∀ y ∈ W, (e' (ψ y) : KAmb 2) = G (e y : KAmb 2) := fun y hy => by
    rw [(hWsub hy).1]; rfl
  refine ⟨ψ '' (V ∩ W), ψ.image_mem_nhds hxs (inter_mem hV (hWo.mem_nhds hxW)), ?_, D₁, hD₁,
    fun u => G (f u), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hWsub hy.2).2.2
  · exact G.contDiff.comp_contDiffOn (hf.mono inter_subset_left)
  · exact G.toHomeomorph.isEmbedding.comp (hemb.comp (IsEmbedding.inclusion inter_subset_left))
  · ext z
    constructor
    · rintro ⟨u, ⟨huD, huO⟩, rfl⟩
      obtain ⟨y, ⟨hyT, hyV⟩, hye⟩ := hfmem u huD
      have hyW : y ∈ W := (hOt_iff y (hVe hyV)).1 (by rw [hye]; exact huO)
      refine ⟨ψ y, ⟨⟨y, hyT, rfl⟩, ⟨y, ⟨hyV, hyW⟩, rfl⟩⟩, ?_⟩
      show (e' (ψ y) : KAmb 2) = G (f u)
      rw [hgval y hyW, hye]
    · rintro ⟨_, ⟨⟨t, htT, rfl⟩, ⟨y, ⟨hyV, hyW⟩, hyt⟩⟩, rfl⟩
      have : y = t := ψ.injOn (hWsub hyW).2.1 (hTU htT) hyt
      subst this
      have : (e y : KAmb 2) ∈ (fun y => ((e y : kModel κ 2) : KAmb 2)) '' (T ∩ V) :=
        ⟨y, ⟨htT, hyV⟩, rfl⟩
      rw [← himg] at this
      obtain ⟨u, huD, hu⟩ := this
      refine ⟨u, ⟨huD, ?_⟩, ?_⟩
      · show f u ∈ Ot
        rw [hu]; exact (hOt_iff y (hVe hyV)).2 hyW
      · show G (f u) = (e' (ψ y) : KAmb 2)
        rw [hgval y hyW, hu]
  · intro u hu v hv
    have hdf : DifferentiableAt ℝ f u :=
      (hf.differentiableOn one_ne_zero).differentiableAt (hDo.mem_nhds hu.1)
    have hd : HasFDerivAt (fun u => G (f u)) ((G : KAmb 2 →L[ℝ] KAmb 2).comp (fderiv ℝ f u)) u :=
      (G : KAmb 2 →L[ℝ] KAmb 2).hasFDerivAt.comp u hdf.hasFDerivAt
    rw [hd.fderiv]
    have htan := kPolar_fderiv_eq_zero hDo (hf.differentiableOn one_ne_zero) hmod hu.1 v
    have := g.2.2.1 (f u) (hmod u hu.1) _ htan
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    show 0 < kMetric κ ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (fderiv ℝ f u v))
    rw [this]
    exact hpos u hu.1 v hv

/-- **A space-like surface moves to the image**, given that its image is closed. -/
theorem IsIso.isSpacelikeSurface_image (hψ : A.IsIso B ψ) {T : Set M} (hTU : T ⊆ ψ.source)
    (h : A.IsSpacelikeSurface T) (hcl : IsClosed (ψ '' T)) : B.IsSpacelikeSurface (ψ '' T) := by
  refine ⟨hcl, hψ.isEdgeless_image hTU h.2.1,
    hψ.isLocallyAchronalFor_image (isKInvariant_kle κ) hTU h.2.2.1, ?_⟩
  have heq : ψ '' T ∩ B.singᶜ = ψ '' (T ∩ A.singᶜ) := by
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      exact ⟨t, ⟨ht, fun hs => hz ((hψ.1 t (hTU ht)).2 hs)⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hs⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, fun hz => hs ((hψ.1 t (hTU ht)).1 hz)⟩
  rw [heq]
  exact hψ.isSpacelikeC1_image (fun _ h => hTU h.1) (fun _ h => h.2) h.2.2.2

end Transport

/-! ## 3. Sub-arcs, and the relational clauses -/

section Relational

/-- The initial sub-arc `[0, s]` of a curve relates its ends (reflexively). -/
theorem IsCurve.reflTransGen_zero {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (hγ : A.IsCurve R γ)
    {U : Set M} (hU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ReflTransGen (CurveJoin (A.IsCurve R) U) (γ 0) (γ s) := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h]
  · refine ReflTransGen.single ⟨fun t => γ (0 + (s - 0) * t), hγ.comp_affine le_rfl h hs.2,
      fun t ht => hU _ (affine_mem_Icc le_rfl h hs.2 ht), by simp, by simp⟩

/-- The final sub-arc `[s, 1]` of a curve relates its ends (reflexively). -/
theorem IsCurve.reflTransGen_one {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (hγ : A.IsCurve R γ)
    {U : Set M} (hU : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ReflTransGen (CurveJoin (A.IsCurve R) U) (γ s) (γ 1) := by
  rcases hs.2.eq_or_lt with h | h
  · rw [h]
  · refine ReflTransGen.single ⟨fun t => γ (s + (1 - s) * t), hγ.comp_affine hs.1 h le_rfl,
      fun t ht => hU _ (affine_mem_Icc hs.1 h le_rfl ht), by simp, by simp⟩

/-- **Antisymmetry for reflexive chains**, from the causality of a Causality extending
`B.precausality`. -/
theorem eq_of_reflTransGen {D : Causal.Causality N} (hD : D.toPrecausality = B.precausality)
    (hcaus : D.IsCausal) {x y : N}
    (h₁ : ReflTransGen (CurveJoin (B.IsCurve (KLe κ)) univ) x y)
    (h₂ : ReflTransGen (CurveJoin (B.IsCurve (KLe κ)) univ) y x) : x = y := by
  rcases h₁.cases_head with h | ⟨z, hz, hzy⟩
  · exact h
  rcases h₂.cases_head with h' | ⟨z', hz', hz'x⟩
  · exact h'.symm
  refine hcaus ((le_iff_of_toPrecausality hD ⊤ x y).2 ?_) ((le_iff_of_toPrecausality hD ⊤ y x).2 ?_)
  · exact TransGen.head' hz hzy
  · exact TransGen.head' hz' hz'x

/-- **FutPast's acausality from the relational one**, when `D` is causal: a causal curve with ends
on `T` has equal ends, and every point of it lies between them. -/
theorem isAcausal_of_isAcausal {D : Causal.Causality N} (hD : D.toPrecausality = B.precausality)
    (hcaus : D.IsCausal) {T : Set N} (hT : D.IsAcausal T) : B.IsAcausal T := by
  rintro γ hγ hγU h0 h1 ⟨s, hs, hne⟩
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (univ : Set N) := fun _ _ => trivial
  have h01 : γ 0 = γ 1 := hT _ h0 _ h1 ((le_iff_of_toPrecausality hD ⊤ _ _).2
    (TransGen.single ⟨γ, hγ, hu, rfl, rfl⟩))
  refine hne (eq_of_reflTransGen hD hcaus ?_ ?_).symm
  · exact hγ.reflTransGen_zero hu hs
  · rw [h01]; exact hγ.reflTransGen_one hu hs

/-- **Achronality of the image** of an achronal set `T ⊆ M`, for `D` causal: a closed chain of
time-like curves of `N` at `ψ x` is, by antisymmetry, constant at `ψ x` along its first curve,
which pulls back to a time-like curve of `M` from `x` to `x`. -/
theorem IsIso.isAchronal_image {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ)
    {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) (hcaus : D.IsCausal) {T : Set M}
    (hTU : T ⊆ ψ.source) (hT : C.IsAchronal T) (hTa : D.IsAcausal (ψ '' T)) :
    D.IsAchronal (ψ '' T) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have hle := D.le_of_lt hxy
  have hxs := hTU hx
  obtain rfl : x = y := ψ.injOn hxs (hTU hy) (hTa _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hle)
  obtain ⟨b, ⟨γ, hγ, -, hγ0, hγ1⟩, hb⟩ :=
    TransGen.head'_iff.1 ((lt_iff_of_toPrecausality hD ⊤ _ _).1 hxy)
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (univ : Set N) := fun _ _ => trivial
  have hγ' : B.IsCurve (KLe κ) γ := hγ.mono fun _ _ h => KLt.kle h
  have hbx : ReflTransGen (CurveJoin (B.IsCurve (KLe κ)) univ) b (ψ x) :=
    hb.mono fun _ _ h => h.mono_curves fun _ hc => hc.mono fun _ _ h => KLt.kle h
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, γ s = ψ x := fun s hs => by
    refine (eq_of_reflTransGen hD hcaus ?_ ?_).symm
    · rw [← hγ0]; exact hγ'.reflTransGen_zero hu hs
    · exact (hγ'.reflTransGen_one hu hs).trans (hγ1 ▸ hbx)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ '' ψ.source := fun s hs => by
    rw [hconst s hs]; exact ⟨x, hxs, rfl⟩
  obtain ⟨hc, hv⟩ := hψ.isCurve_symm_comp (isKInvariant_klt κ) subset_rfl hγ hmem
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine hT x hx x hx ((lt_iff_of_toPrecausality hC ⊤ x x).2 (TransGen.single
    ⟨ψ.symm ∘ γ, hc, fun _ _ => trivial, ?_, ?_⟩))
  · show ψ.symm (γ 0) = x; rw [hconst 0 h0, ψ.left_inv hxs]
  · show ψ.symm (γ 1) = x; rw [hconst 1 h1, ψ.left_inv hxs]

end Relational

/-! ## 4. Cauchy embeddings -/

/-- **`bbsdef:isometric_embedding_cauchy_embedding`** (l.2582–2583, DEC-273 (b)): the isometric
embedding `i : (M, S) → (N, i(S))` is a Cauchy embedding: `S` is a Cauchy surface of `A` for `C`
(the marking, « $(M, S)$ »), and `i(S)` a Cauchy surface of `B` for `D`
(`IsCauchySurfaceFor`, DEC-269 (a)). -/
def IsCauchyEmbeddingFor (A : SingularKStructure κ M) (B : SingularKStructure κ N)
    (C : Causal.Causality M) (D : Causal.Causality N) (i : M → N) (S : Set M) : Prop :=
  A.IsIsometricEmbedding B i ∧ A.IsCauchySurfaceFor C S ∧ B.IsCauchySurfaceFor D (i '' S)

variable {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}

/-- **A Cauchy embedding read in lean-causal**: an injective abstract `𝕄≥0`-morphism carrying the
lean-causal Cauchy surface `S` onto one of `D`. -/
theorem IsCauchyEmbeddingFor.isEMorphism_injective_isCauchySurface (h : A.IsCauchyEmbeddingFor B C D i S) :
    Causal.IsEMorphism C D i ∧ Injective i ∧ C.IsCauchySurface S ∧ D.IsCauchySurface (i '' S) :=
  ⟨h.1.isEMorphism h.2.1.1 h.2.2.1, h.1.injective, h.2.1.2.2.2.2.2, h.2.2.2.2.2.2.2⟩

/-- **lean-causal's `def:cauchy_embedding_cauchy_extension`** (`Causal.IsCauchyEmbedding`) when
`C` and `D` are globally hyperbolic in lean-causal's sense. -/
theorem IsCauchyEmbeddingFor.isCauchyEmbedding (h : A.IsCauchyEmbeddingFor B C D i S)
    (hC : C.GloballyHyperbolic) (hD : D.GloballyHyperbolic) : Causal.IsCauchyEmbedding C D i :=
  ⟨hC, hD, h.isEMorphism_injective_isCauchySurface.1, h.isEMorphism_injective_isCauchySurface.2.1, S, h.isEMorphism_injective_isCauchySurface.2.2.1, h.isEMorphism_injective_isCauchySurface.2.2.2⟩

/-! ## 5. The remark: the image of every Cauchy surface -/

/-- **`bbsrem:cauchy_embedding_image_cauchy`, the clause the paper argues** (l.2588–2592): the image
of every Cauchy surface `S₂` of `M` meets every inextensible causal curve of `N` exactly once
(lean-causal's `IsEMorphism.isCauchySurface_image`), for `N` Hausdorff and `D` causal. -/
theorem IsCauchyEmbeddingFor.isCauchySurface_image [T2Space N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) {S₂ : Set M}
    (h₂ : A.IsCauchySurfaceFor C S₂) : D.IsCauchySurface (i '' S₂) := by
  obtain ⟨he, hinj, hS, hS'⟩ := h.isEMorphism_injective_isCauchySurface
  exact he.isCauchySurface_image hinj hD hS hS' h₂.2.2.2.2.2

/-- **`bbsrem:cauchy_embedding_image_cauchy`, in the definition of record**: the image of every
Cauchy surface `S₂` of `M` is a Cauchy surface of `B` for `D` (`IsCauchySurfaceFor`, every clause),
given that `N` is Hausdorff, `D` causal, the image closed and relationally acausal. -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image [T2Space N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hcaus : D.IsCausal) {S₂ : Set M}
    (h₂ : A.IsCauchySurfaceFor C S₂) (hcl : IsClosed (i '' S₂)) (hac : D.IsAcausal (i '' S₂)) :
    B.IsCauchySurfaceFor D (i '' S₂) := by
  have hcs := h.isCauchySurface_image hcaus h₂
  obtain ⟨⟨ψ, hs, rfl, hI⟩, -, hDS⟩ := h
  have hsub : S₂ ⊆ ψ.source := by rw [hs]; exact subset_univ _
  exact ⟨hDS.1, hI.isSpacelikeSurface_image hsub h₂.2.1 hcl,
    isAcausal_of_isAcausal hDS.1 hcaus hac, hac,
    hI.isAchronal_image h₂.1 hDS.1 hcaus hsub h₂.2.2.2.2.1 hac, hcs⟩

/-- **The same, with the relational acausality from lean-causal** (`IsCauchySurface.isAcausal`):
when `D` is causally arc-connected and its causal curves extend. -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_curvesExtend [T2Space N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hcaus : D.IsCausal) (hconn : D.CausallyArcConnected)
    (hext : D.CurvesExtend) {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂)
    (hcl : IsClosed (i '' S₂)) : B.IsCauchySurfaceFor D (i '' S₂) :=
  h.isCauchySurfaceFor_image hcaus h₂ hcl ((h.isCauchySurface_image hcaus h₂).isAcausal hconn hext)

/-- **The same for a compact Cauchy surface** (§ 6.5 assumes one, l.2578): the image of a compact
set in a Hausdorff space is closed. -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_isCompact [T2Space N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hcaus : D.IsCausal) (hconn : D.CausallyArcConnected)
    (hext : D.CurvesExtend) {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂) (hK : IsCompact S₂) :
    B.IsCauchySurfaceFor D (i '' S₂) :=
  h.isCauchySurfaceFor_image_of_curvesExtend hcaus hconn hext h₂
    (hK.image h.1.isOpenEmbedding.continuous).isClosed

/-- **« Therefore, we can define Cauchy embeddings without reference to the selected Cauchy surface
`S` »** (l.2591–2592), under the hypotheses of `isCauchySurfaceFor_image_of_curvesExtend`:
a Cauchy embedding for `S` is one for every Cauchy surface `S₂` with closed image. -/
theorem IsCauchyEmbeddingFor.of_isCauchySurfaceFor [T2Space N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hcaus : D.IsCausal) (hconn : D.CausallyArcConnected)
    (hext : D.CurvesExtend) {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂)
    (hcl : IsClosed (i '' S₂)) : A.IsCauchyEmbeddingFor B C D i S₂ :=
  ⟨h.1, h₂, h.isCauchySurfaceFor_image_of_curvesExtend hcaus hconn hext h₂ hcl⟩

/-! ## 6. Maximality -/

/-- **`bbsdef:maximal_cauchy_embedding_singular`, relative to a class `P` of targets** (DEC-273 (b)):
`(M, S)` is maximal for `P` if every Cauchy embedding `i : (M, S) → (N, i(S))` into a member
`(N, B, D)` of `P` (in the universe of `M`) is onto. -/
def IsMaximalFor
    (P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop)
    (A : SingularKStructure κ M) (C : Causal.Causality M) (S : Set M) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure κ N) (D : Causal.Causality N)
    (i : M → N), P N B D → A.IsCauchyEmbeddingFor B C D i S → Surjective i

/-- **« onto, i.e. an isometric homeomorphism »** (l.2651): an isometric embedding is onto iff it is
a homeomorphism which is an isomorphism of the structures. -/
theorem IsIsometricEmbedding.surjective_iff (h : A.IsIsometricEmbedding B i) :
    Surjective i ↔ ∃ e : M ≃ₜ N, (e : M → N) = i ∧ A.IsIso B e.toOpenPartialHomeomorph := by
  constructor
  · intro hsurj
    obtain ⟨ψ, hs, hψi, hI⟩ := h
    have hoe : IsOpenEmbedding i := hψi ▸ ψ.to_isOpenEmbedding hs
    refine ⟨(Equiv.ofBijective i ⟨hoe.injective, hsurj⟩).toHomeomorphOfContinuousOpen
      hoe.continuous hoe.isOpenMap, rfl, ?_⟩
    refine (isIso_congr ?_ ?_).1 hI
    · rw [hs, Homeomorph.toOpenPartialHomeomorph_source]
    · rw [hψi]; rfl
  · rintro ⟨e, rfl, -⟩
    exact e.surjective

/-- Maximality for a larger class is stronger. -/
theorem IsMaximalFor.mono
    {P P' : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure κ N → Causal.Causality N → Prop}
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure κ N)
      (D : Causal.Causality N), P N B D → P' N B D)
    {C : Causal.Causality M} {S : Set M} (h : IsMaximalFor P' A C S) : IsMaximalFor P A C S :=
  fun N _ B D i hB hi => h N B D i (hP N B D hB) hi

/-- **The printed class of targets** (l.2651 in § 6, DEC-273 (b)): « a singular AdS spacetime »
(`IsSingularAdSSpacetime`, `bbsdef:singular_ads_spacetime_manifold`, `κ = −1`), with the standing
hypothesis of § 6 (l.2276–2277) in the form `IsParticleStructure`: every singular point a time-like
line, no interaction, **no cone-angle condition**. This is wider than the massive class
(`IsMassiveParticleStructure`, cone angle `< 2π`), so maximality for it is stronger and implies
maximality for the massive class (`IsMaximalFor.mono`, with
`IsMassiveParticleStructure.isParticleStructure`). -/
def particleTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B _ => IsSingularAdSSpacetime N B ∧ B.IsParticleStructure

/-- A member of the printed class is Hausdorff (a topological 3-manifold), the hypothesis
`T2Space N` of `bbsrem:cauchy_embedding_image_cauchy`. -/
theorem particleTargets_t2Space {N : Type u} [TopologicalSpace N] {B : SingularKStructure (-1) N}
    {D : Causal.Causality N} (h : particleTargets N B D) : T2Space N :=
  h.1.1.t2Space

/-- **`bbsdef:maximal_cauchy_embedding_singular` for the printed class**: `(M, S)` is maximal if
every Cauchy embedding into a singular AdS spacetime of § 6 is onto. -/
def IsMaximalCauchy (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M) : Prop :=
  IsMaximalFor particleTargets A C S

/-- The printed form: every Cauchy embedding into a singular AdS spacetime whose singular points
are time-like lines (`IsParticleStructure`, any cone angle) is an isometric homeomorphism. -/
theorem isMaximalCauchy_iff {A : SingularKStructure (-1) M} {C : Causal.Causality M}
    {S : Set M} :
    A.IsMaximalCauchy C S ↔ ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N) (i : M → N), IsSingularAdSSpacetime N B → B.IsParticleStructure →
        A.IsCauchyEmbeddingFor B C D i S →
          ∃ e : M ≃ₜ N, (e : M → N) = i ∧ A.IsIso B e.toOpenPartialHomeomorph := by
  constructor
  · intro h N _ B D i hB hB' hi
    exact (hi.1.surjective_iff).1 (h N B D i ⟨hB, hB'⟩ hi)
  · intro h N _ B D i hB hi
    exact (hi.1.surjective_iff).2 (h N B D i hB.1 hB.2 hi)

end SingularChartStructure

/-! ## 7. Instances -/

section Instance

open SingularChartStructure

/-- **Instance of an isometric embedding**: the identity of the flat sheet. -/
theorem sheetStructure_isIsometricEmbedding_id :
    sheetStructure.IsIsometricEmbedding sheetStructure (id : 𝕄 → 𝕄) :=
  ⟨OpenPartialHomeomorph.refl 𝕄, rfl, rfl, isIso_refl _⟩

/-- **Instance of `bbsdef:isometric_embedding_cauchy_embedding`**: the identity of the flat sheet,
marked by the slice `t = 0`, is a Cauchy embedding. -/
theorem sheetStructure_isCauchyEmbeddingFor_id :
    sheetStructure.IsCauchyEmbeddingFor sheetStructure sheetCausality sheetCausality
      (id : 𝕄 → 𝕄) {p : 𝕄 | p.1 = 0} :=
  ⟨sheetStructure_isIsometricEmbedding_id, sheetStructure_isCauchySurfaceFor_slice, by
    rw [image_id]; exact sheetStructure_isCauchySurfaceFor_slice⟩

/-- The instance is a lean-causal Cauchy embedding (`Causal.IsCauchyEmbedding`): the sheet's
Causality is `Causal.minkowski 2`, globally hyperbolic. -/
theorem sheetStructure_isCauchyEmbedding_id :
    Causal.IsCauchyEmbedding sheetCausality sheetCausality (id : 𝕄 → 𝕄) :=
  sheetStructure_isCauchyEmbeddingFor_id.isCauchyEmbedding
    (by rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_globallyHyperbolic)
    (by rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_globallyHyperbolic)

/-- **Instance of the hypotheses of `bbsrem:cauchy_embedding_image_cauchy`** (`T2Space`, causal,
closed and acausal image) at the sheet, and its conclusion in the definition of record. -/
theorem sheetStructure_cauchy_embedding_image_instance :
    sheetCausality.IsCausal ∧ sheetCausality.CausallyArcConnected ∧
      IsClosed ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) ∧
      sheetCausality.IsAcausal ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) ∧
      sheetStructure.IsCauchySurfaceFor sheetCausality ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) := by
  have hcaus : sheetCausality.IsCausal := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_isCausal
  have hac : sheetCausality.IsAcausal ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) := by
    rw [image_id]; exact sheetStructure_isCauchySurfaceFor_slice.2.2.2.1
  have hcl : IsClosed ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) := by
    rw [image_id]; exact isClosed_sheet_slice
  refine ⟨hcaus, by rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_causallyArcConnected,
    hcl, hac, ?_⟩
  exact sheetStructure_isCauchyEmbeddingFor_id.isCauchySurfaceFor_image hcaus
    sheetStructure_isCauchySurfaceFor_slice hcl hac

/-- `ũAdS₃ = ℝ × ℝ²` is a topological 3-manifold. -/
theorem adsCover_isTopologicalManifold : IsTopologicalManifold 3 (AdSCover 2) := by
  have hr : Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod]
  let e : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq hr
  let h : AdSCover 2 ≃ₜ EuclideanSpace ℝ (Fin 3) := e.toHomeomorph
  exact ⟨inferInstance, fun x => ⟨h.toOpenPartialHomeomorph, by simp⟩⟩

/-- `ũAdS₃` is a singular AdS spacetime (with no singular point). -/
theorem adsCoverStructure_isSingularAdSSpacetime :
    IsSingularAdSSpacetime (AdSCover 2) adsCoverStructure :=
  ⟨adsCover_isTopologicalManifold, fun x hx => absurd hx (by simp)⟩

/-- **Instance of the printed class of targets**: `ũAdS₃` (`adsCoverStructure`, no singular point),
a singular AdS spacetime and a particle structure, with any Causality. -/
theorem adsCoverStructure_particleTargets (D : Causal.Causality (AdSCover 2)) :
    particleTargets (AdSCover 2) adsCoverStructure D :=
  ⟨adsCoverStructure_isSingularAdSSpacetime, fun x hx => absurd hx (by simp)⟩

/-- **Non-instance**: the identity of the sheet marked by the slice with `(1, 0)` added is not a
Cauchy embedding. -/
theorem sheetStructure_not_isCauchyEmbeddingFor_insert :
    ¬ sheetStructure.IsCauchyEmbeddingFor sheetStructure sheetCausality sheetCausality
      (id : 𝕄 → 𝕄) (insert ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) {p : 𝕄 | p.1 = 0}) :=
  fun h => sheetStructure_not_isCauchySurfaceFor_insert h.2.1

end Instance

end GX
