import GX.Lorentz.ThierryRealised

/-!
# BBS `bbsthm:thierry` (3), research: the Big Crunch side — the antipodal singular HS-structure `A⁻`, and the double of a hyperbolic triangle as a Big Crunch

Target `T-bbs-thierry-crunch` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N52 § 5).
`papers/bbs/legacy/labeled/colI_v1.tex` l.2187–2189 (case (3) of `bbsthm:thierry`) and l.2232–2233
(`bbsrem:easy_construct_singular_hyperbolic`, first sentence). Imports the strict
`GX.Lorentz.ThierryRealised` only (DEC-33). **0 `sorry`**, standard axioms only.

**No label is marked in this file** (research, nothing curated under `bbsthm:thierry`; the mark of
`bbsrem:easy_construct_singular_hyperbolic`, DEC-294 and DEC-388, is in `GX.BBS.WhiteBlackCut`). This file
closes the Big Crunch sentence of `GX.Lorentz.ThierryRealised` SCOPE (c) and of
`GX.Lorentz.HypConeHSApex` SCOPE (d): the case predicates are those of `GX.BBS.HSThierryCases`,
read as ruled by **DEC-293**.

> (3) *Big Bang and Big Crunch:* There is no de Sitter region, and only one hyperbolic region,
> which is a singular hyperbolic sphere - if the time-like region is a future one, the
> singularity is called a Big Bang; if the time-like region is a past one, the singularity is a
> Big Crunch. (l.2187–2189)
>
> It is easy to construct singular hyperbolic spheres, *i.e.* Big Bang or Big Crunch: take for
> example the double of a hyperbolic triangle. (l.2232–2233)

## Main declarations (all proved, 0 `sorry`)

* **The antipodal structure.** `GX.SingularHSStructure.neg A` (`A⁻`): the same singular set, every
  chart followed by `σ ↦ −σ` (`GX.SingularHSStructure.negChart`; `−1` commutes with `SO₀(1,2)`,
  `GX.hs_smul_neg`, so the chart changes are those of `A`). `GX.SingularHSStructure.IsIso.neg`
  (an HS-isomorphism `A ≅ B` is one `A⁻ ≅ B⁻`), `…isIso_neg_neg`, `…isIso_neg_neg'` (`A⁻⁻ ≅ A`
  through the identity), `…IsApexLink.of_isIso_refl`.
* **Regions.** `GX.SingularHSStructure.regPiece_neg_hyp`, `…regDeSitter_neg`,
  `…singPiece_neg_hyp`, `…singPiece_neg_deSitter`; **`…hypPart_neg`** (`ℍ²_b(Σ⁻) = ℍ²_{!b}(Σ)`),
  **`…dsPart_neg`** (`dS²(Σ⁻) = dS²(Σ)`), `…hypRegions_neg`, `…dsRegions_neg`,
  **`…isBigBangCrunch_neg_iff`** (a Big Bang of `A` is a Big Crunch of `A⁻` and conversely),
  `…atMostOneHypRegion_neg_iff`.
* **Causality.** `GX.dsHat_neg`, `GX.dsLe_neg_iff` (the antipode reverses the causal order of
  `dS²`); `GX.SingularHSStructure.IsFutureCausalCurve.neg`, `…IsFutureCausalCurve.of_neg` (a future
  causal curve of one, reversed in time `s ↦ γ(−s)`, is one of the other), `…hasCCC_neg_iff`,
  `…hasHighDegreeAt_neg_iff`, **`…isCausal_neg_iff`**.
* **The link of `A⁻`.** `GX.linkOpp p : ℓ(p) ≃ₜ ℓ(−p)`, `[v] ↦ [−v]` (`GX.linkOpp_apply`:
  `linkNeg` followed by the antipodal map of the link; `Γ_p`-equivariant, `GX.linkOpp_smul`). The
  negated circle `GX.GammaLinkCircle.neg C` (point `−p`, charts followed by `linkOpp`; **not**
  `GX.GammaLinkCircle.antipode`, which keeps the lift and is the link at `−p̄`), its developing data
  `GX.GammaLinkCircle.DevData.neg` (lift `−w`); `GX.arcPt_negPt_neg`
  (`arcPt (−p) (−w) t = −arcPt p w t`), `GX.isConeLift_neg`, `…DevData.isLiftOf_neg`, and
  **`GX.GammaLinkCircle.DevData.isIso_neg`**: `𝔢(L)⁻ ≅ 𝔢(L⁻⁻)` through the identity of `BiSusp L`.
  Hence `GX.SingularHSStructure.IsApexLink.neg` (`A.IsApexLink x C → A⁻.IsApexLink x C.neg`),
  `…IsApexLink.of_neg`, **`GX.IsSingularHSSurface.neg`**, `…isSingularHSSurface_neg_iff`.
* **The invariants of the negated circle.** `GX.GammaLinkCircle.IsLiftedDev.neg` (lifted pair
  `(E(−·), −D(−·) + 1, mirror f⁻¹)` through `tangentNeg`), `GX.GammaLinkCircle.coneAngle_neg` (every
  `p`), `…minkQ_neg_pt`, `…isRegular_neg_iff_of_timelike`, `…isPositive_neg_iff_of_timelike`,
  `…isPositiveGlue_neg_iff_of_timelike`; the degree, `…linkType_degree_neg`,
  `…linkType_degree_of_neg` (degree `≥ 1`), `…isHighDegree_neg_iff`; the time orientation reversed,
  `GX.GammaLinkCircle.HasType.neg_timelike`, `…linkType_neg_of_timelike`
  (`.timelike b a ↦ .timelike (!b) a`). Surface level:
  `GX.SingularHSStructure.IsPositive.neg_of_timelike`, `…IsPositiveGlue.neg_of_timelike`.
* **The Big Crunch.** **`GX.HypTriangle.double_thierryBigCrunch`**: for every hyperbolic triangle,
  `A⁻` of its double is a singular HS-surface `≃ₜ 𝕊²`, causal, positive in both readings
  (`IsPositive`, `IsPositiveGlue`), with at most one hyperbolic region of each sign, in case (3) as a
  Big Crunch (`IsBigBangCrunch false`, not `IsBigBangCrunch true`), `hypRegions false = {univ}`,
  `hypRegions true = ∅`, `dsPart = ∅`. `GX.HypTriangle.exists_timelike_isApexLink` (every cone point
  has a time-like link: the hypothesis of `…neg_of_timelike`, as a term). Instance
  `GX.exists_double_thierryBigCrunch_pi_div_four` (`α = (π/4, π/4, π/4)`).

## Hypothesis checklist

| BBS / N52 § 5 | here |
|---|---|
| « singular causal positive HS-surface, homeomorphic to the sphere » (l.2176) | ✓ proved of the antipodal double, not assumed |
| « no de Sitter region » | ✓ `dsRegions = ∅`, indeed `dsPart = ∅` |
| « only one hyperbolic region » | ✓ `hypRegions false = {univ}`, `hypRegions true = ∅` (one connected region, the whole double) |
| « a singular hyperbolic sphere » | ✓ the complement of the region is empty; `IsBigBangCrunch.compl_subset_sing` applies |
| « if the time-like region is a past one … a Big Crunch » | ✓ `IsBigBangCrunch false` |
| « take for example the double of a hyperbolic triangle » (l.2232–2233) | ✓ the double, charted in `ℍ²₋` through the antipode |
| N52 § 5 « −1 central, the chart changes are those of `A` » | ✓ `neg` |
| « swaps `hypPart true` and `hypPart false`, fixes `dsPart` » | ✓ `hypPart_neg`, `dsPart_neg` |
| « reverses causal curves … keeps degrees » | ✓ `IsFutureCausalCurve.neg`/`.of_neg`; degrees `≥ 1` kept (`linkType_degree_neg`, `…_of_neg`), so causality both ways (`isCausal_neg_iff`) |
| « a link of `x` for `A` gives a link for `A⁻` with point `−p`, lift `−vlift` » | ✓ `IsApexLink.neg`, `DevData.neg` |
| « reverses the time orientation of the link » | ✓ time-like (`linkType_neg_of_timelike`); the other types: SCOPE (a) |
| « the cone angle is unchanged » | ✓ at every `p` (`coneAngle_neg`) |

## SCOPE (disclosed)

* **(a)** Positivity is transported at time-like links only (`isPositive_neg_iff_of_timelike`,
  `IsPositive.neg_of_timelike`), which is all case (3) needs. Whether the space-like and light-like
  clauses of positivity (l.915, l.919–920) are kept or exchanged by `C ↦ C.neg` (the time
  orientation of the link is reversed: `I⁺ ↔ I⁻`, `.btzPast ↔ .btzFuture` per N52 § 5) is not
  claimed, and the type map at non-time-like points (`.btzPast ↔ .btzFuture`,
  `.cuspidal b ↦ ?`) is not computed here; N52 § 5 states it as [r].
* **(b)** `bbsthm:thierry` itself (the classification) is not touched (`GX.BBS.HSThierryCases`
  SCOPE (a)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict import above (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The antipodal singular HS-structure -/

namespace SingularHSStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A chart followed by the antipodal map of `HS²`. -/
def negChart (e : OpenPartialHomeomorph M (HS 2)) : OpenPartialHomeomorph M (HS 2) :=
  e.trans (HS.negHomeomorph : HS 2 ≃ₜ HS 2).toOpenPartialHomeomorph

theorem negChart_source (e : OpenPartialHomeomorph M (HS 2)) : (negChart e).source = e.source := by
  rw [negChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    preimage_univ, inter_univ]

@[simp] theorem negChart_apply (e : OpenPartialHomeomorph M (HS 2)) (x : M) :
    negChart e x = -e x := rfl

/-- **The antipodal singular HS-structure** `A⁻`: the same singular set, every chart followed by
the antipodal map `σ ↦ −σ` of `HS²`. As `−1` commutes with `SO₀(1,2)`, the chart changes are those
of `A`. -/
def neg (A : SingularHSStructure M) : SingularHSStructure M where
  sing := A.sing
  atlas := negChart '' A.atlas
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    have hx1 : x ∈ e.source := by have := hx.1; rwa [negChart_source] at this
    have hx2 : x ∈ e'.source := by have := hx.2; rwa [negChart_source] at this
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx1 hx2
    exact ⟨g, hg.mono fun z hz => by rw [negChart_apply, negChart_apply, hz, hs_smul_neg]⟩
  support_eq := by
    rw [← A.support_eq]
    ext x
    simp only [mem_support]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
      exact ⟨e, he, by rwa [negChart_source] at hx⟩
    · rintro ⟨e, he, hx⟩
      exact ⟨negChart e, ⟨e, he, rfl⟩, by rwa [negChart_source]⟩

variable {A : SingularHSStructure M} {B : SingularHSStructure N}

@[simp] theorem neg_sing (A : SingularHSStructure M) : A.neg.sing = A.sing := rfl

theorem negChart_mem_neg {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) :
    negChart e ∈ A.neg.atlas := ⟨e, he, rfl⟩

/-- **An HS-isomorphism of `A` and `B` is one of `A⁻` and `B⁻`.** -/
theorem IsIso.neg {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ) : A.neg.IsIso B.neg φ := by
  refine ⟨h.1, fun x hx hxA e he hxe e' he' hxe' => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := he
  obtain ⟨e₀', he₀', rfl⟩ := he'
  rw [negChart_source] at hxe hxe'
  obtain ⟨g, hg⟩ := h.2 x hx hxA e₀ he₀ hxe e₀' he₀' hxe'
  exact ⟨g, hg.mono fun y hy => by rw [negChart_apply, negChart_apply, hy, hs_smul_neg]⟩

/-- **`A⁻⁻` is `A`** through the identity. -/
theorem isIso_neg_neg (A : SingularHSStructure M) :
    A.IsIso A.neg.neg (OpenPartialHomeomorph.refl M) := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ := he'
  rw [negChart_source, negChart_source] at hxe'
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e₀ he₀) hxe hxe'
  exact ⟨g, hg.mono fun y hy => by
    show negChart (negChart e₀) y = g • e y
    rw [negChart_apply, negChart_apply, neg_neg, hy]⟩

theorem isIso_neg_neg' (A : SingularHSStructure M) :
    A.neg.neg.IsIso A (OpenPartialHomeomorph.refl M) := by
  have h := (isIso_neg_neg A).symm
  rwa [OpenPartialHomeomorph.refl_symm] at h

/-- A link at `p̄` crosses an HS-isomorphism through the identity. -/
theorem IsApexLink.of_isIso_refl {A' : SingularHSStructure M}
    (h : A.IsIso A' (OpenPartialHomeomorph.refl M)) {x : M} {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hx : A'.IsApexLink x C) : A.IsApexLink x C := by
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  exact ⟨Δ, (OpenPartialHomeomorph.refl M).trans φ, ⟨trivial, hxφ⟩, h.trans hφ, h0⟩

/-- **`A⁻` reads `ℍ²_{!b}` where `A` reads `ℍ²_b`** (regular points). -/
theorem regPiece_neg_hyp (b : Bool) : A.neg.regPiece (hypPiece b) = A.regPiece (hypPiece (!b)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx, hp⟩
    refine ⟨e, he, by rwa [negChart_source] at hx, ?_⟩
    rw [negChart_apply] at hp
    cases b
    · exact HS.neg_mem_hypMinus_iff.1 hp
    · exact neg_mem_hypPlus_iff'.1 hp
  · rintro ⟨e, he, hx, hp⟩
    refine ⟨negChart e, negChart_mem_neg he, by rwa [negChart_source], ?_⟩
    rw [negChart_apply]
    cases b
    · exact HS.neg_mem_hypMinus_iff.2 hp
    · exact neg_mem_hypPlus_iff'.2 hp

theorem regDeSitter_neg : A.neg.regDeSitter = A.regDeSitter := by
  ext x
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx, hp⟩
    exact ⟨e, he, by rwa [negChart_source] at hx, neg_mem_deSitter_iff'.1 hp⟩
  · rintro ⟨e, he, hx, hp⟩
    exact ⟨negChart e, negChart_mem_neg he, by rwa [negChart_source], neg_mem_deSitter_iff'.2 hp⟩

end SingularHSStructure

/-- `dsHat (−σ) = −dsHat σ`. -/
theorem dsHat_neg (σ : HS 2) : dsHat (-σ) = -dsHat σ := by
  rw [dsHat, dsHat, coe_neg_hs, Causal.Flat.minkQ_neg, smul_neg]

/-- **The antipodal map reverses the causal order of `dS²`.** -/
theorem dsLe_neg_iff {σ τ : HS 2} : DSLe (-σ) (-τ) ↔ DSLe τ σ := by
  unfold DSLe
  rw [neg_mem_deSitter_iff', neg_mem_deSitter_iff', dsHat_neg, dsHat_neg, neg_sub_neg]
  exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨a, b, c⟩ => ⟨b, a, c⟩⟩

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **A future causal curve of `A`, reversed in time, is one of `A⁻`.** -/
theorem IsFutureCausalCurve.neg {γ : ℝ → M} (h : A.IsFutureCausalCurve γ) :
    A.neg.IsFutureCausalCurve (γ ∘ Neg.neg) := by
  obtain ⟨hc, hγ⟩ := h
  refine ⟨hc.comp continuous_neg, fun s => ?_⟩
  obtain ⟨e, he, ε, hε, h'⟩ := hγ (-s)
  refine ⟨negChart e, negChart_mem_neg he, ε, hε, fun s₁ hs₁ => ?_⟩
  have hs₁' : -s₁ ∈ Ioo (-s - ε) (-s + ε) := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  refine ⟨by rw [negChart_source]; exact (h' _ hs₁').1, fun s₂ hs₂ h12 => ?_⟩
  have hs₂' : -s₂ ∈ Ioo (-s - ε) (-s + ε) := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
  simp only [Function.comp_apply, negChart_apply]
  exact dsLe_neg_iff.2 ((h' _ hs₂').2 _ hs₁' (neg_le_neg h12))

/-- **A future causal curve of `A⁻`, reversed in time, is one of `A`.** -/
theorem IsFutureCausalCurve.of_neg {γ : ℝ → M} (h : A.neg.IsFutureCausalCurve γ) :
    A.IsFutureCausalCurve (γ ∘ Neg.neg) := by
  obtain ⟨hc, hγ⟩ := h
  refine ⟨hc.comp continuous_neg, fun s => ?_⟩
  obtain ⟨_, ⟨e, he, rfl⟩, ε, hε, h'⟩ := hγ (-s)
  refine ⟨e, he, ε, hε, fun s₁ hs₁ => ?_⟩
  have hs₁' : -s₁ ∈ Ioo (-s - ε) (-s + ε) := ⟨by linarith [hs₁.2], by linarith [hs₁.1]⟩
  refine ⟨by rw [← negChart_source]; exact (h' _ hs₁').1, fun s₂ hs₂ h12 => ?_⟩
  have hs₂' : -s₂ ∈ Ioo (-s - ε) (-s + ε) := ⟨by linarith [hs₂.2], by linarith [hs₂.1]⟩
  have := (h' _ hs₂').2 _ hs₁' (neg_le_neg h12)
  simp only [negChart_apply] at this
  exact dsLe_neg_iff.1 this

/-- **`A⁻` has a closed causal curve iff `A` has.** -/
theorem hasCCC_neg_iff : A.neg.HasCCC ↔ A.HasCCC := by
  constructor
  · rintro ⟨γ, ⟨hγ, hp, s₁, s₂, hne⟩⟩
    refine ⟨γ ∘ Neg.neg, ⟨hγ.of_neg, fun s => ?_, -s₁, -s₂, by simpa using hne⟩⟩
    show γ (-(s + 1)) = γ (-s)
    rw [show -(s + 1) = -s - 1 by ring]
    exact hp.sub_eq (-s)
  · rintro ⟨γ, ⟨hγ, hp, s₁, s₂, hne⟩⟩
    refine ⟨γ ∘ Neg.neg, ⟨hγ.neg, fun s => ?_, -s₁, -s₂, by simpa using hne⟩⟩
    show γ (-(s + 1)) = γ (-s)
    rw [show -(s + 1) = -s - 1 by ring]
    exact hp.sub_eq (-s)

end SingularHSStructure

/-! ## 2. The antipodal map of the link, and the negated circle -/

section LinkOpp

variable (p : HS 2)

/-- **The antipodal map of the link, read at `−p`**: `[v] ↦ [−v]`, `ℓ(p) → ℓ(−p)` (`ℓ(p)` and
`ℓ(−p)` are the rays of the same quotient `ℝ^{1,2}/ℝp`). -/
def linkOpp : Link p ≃ₜ Link (-p) := raySphereHomeomorph ((tpNeg p).trans (LinearEquiv.neg ℝ))

theorem linkOpp_apply (σ : Link p) : linkOpp p σ = -linkNeg p σ := by
  apply Subtype.ext
  show ‖-(tpNeg p σ)‖⁻¹ • (-(tpNeg p σ)) = -((linkNeg p σ : Link (-p)) : TpHS (-p))
  rw [coe_linkNeg, norm_neg, norm_tpNeg, norm_raySphere, inv_one, one_smul]

/-- `linkOpp` is `Γ_p`-equivariant (`Γ_{−p} = Γ_p`, and `Γ_p` commutes with `−1`). -/
theorem linkOpp_smul (A : GammaP p) (σ : Link p) :
    linkOpp p (A • σ) = gammaNeg p A • linkOpp p σ := by
  rw [linkOpp_apply, linkOpp_apply, linkNeg_smul, gammaP_smul_def, gammaP_smul_def,
    linRaySmul_neg]

/-- `ℓ(−p)` charted over `ℓ(p)` by the single chart `linkOpp`. -/
@[reducible] def linkOppChartedSpace : ChartedSpace (Link (-p)) (Link p) :=
  (linkOpp p).toOpenPartialHomeomorph.singletonChartedSpace (by simp)

theorem linkOpp_chart_eq :
    ∀ c ∈ @ChartedSpace.atlas (Link (-p)) _ (Link p) _ (linkOppChartedSpace p), ⇑c = linkOpp p := by
  rintro c rfl
  rfl

theorem tpMk_negPt_neg_ne_zero {w : 𝕄} (hw : tpMk p w ≠ 0) : tpMk (-p) (-w) ≠ 0 := by
  rw [show tpMk (-p) (-w) = -tpMk (-p) w from Submodule.Quotient.mk_neg _, neg_ne_zero]
  exact (tpMk_neg_ne_zero_iff p).2 hw

/-- The direction of `−w` at `−p` is the antipode of the direction of `w` at `p`. -/
theorem dirOf_negPt_neg {w : 𝕄} (hw : tpMk p w ≠ 0) : dirOf (-p) (-w) = linkOpp p (dirOf p w) := by
  rw [dirOf_neg (-p) ((tpMk_neg_ne_zero_iff p).2 hw), dirOf_negPt p hw, linkOpp_apply]

/-- **`cos t (−p) + sin t (−w) = −(cos t p + sin t w)`**: the segment from `−p` through `−w` is
the antipode of the segment from `p` through `w`, at the same angle. -/
theorem arcPt_negPt_neg {w : 𝕄} (hw : tpMk p w ≠ 0) (t : ℝ) :
    arcPt (-p) (-w) t = -arcPt p w t := by
  have hv : arcVec (-p) (-w) t = -arcVec p w t := by
    rw [arcVec, arcVec, coe_neg_hs, smul_neg, smul_neg, neg_add]
  apply Subtype.ext
  rw [coe_neg_sphere, arcPt, arcPt, hv,
    coe_rayNormalize _ (neg_ne_zero.2 (arcVec_ne_zero p hw t)),
    coe_rayNormalize _ (arcVec_ne_zero p hw t), norm_neg, smul_neg]

end LinkOpp

section NegCircle

variable {L : Type*} [TopologicalSpace L]

/-- **The negated circle** `L⁻⁻`: the `(Γ_{−p}, ℓ(−p))`-circle with the charts of `L` followed by
`linkOpp` (`[v] ↦ [−v]`). It is not `GX.GammaLinkCircle.antipode` (charts followed by `linkNeg`,
the link of `𝔢(L)` at `−p̄`): it is the link at `p̄` of the antipodal structure
(`GX.SingularHSStructure.IsApexLink.neg`). -/
def GammaLinkCircle.neg (C : GammaLinkCircle L) : GammaLinkCircle L where
  pt := -C.pt
  atlas := @ChartedSpace.comp (Link (-C.pt)) _ (Link C.pt) _ L _ (linkOppChartedSpace C.pt) C.atlas
  hasGroupoid :=
    @hasGroupoid_comp_of_equivariant (GammaP C.pt) (GammaP (-C.pt)) (Link C.pt) (Link (-C.pt)) L
      _ _ _ _ _ _ _ _ _ C.atlas C.hasGroupoid (linkOppChartedSpace C.pt) (linkOpp C.pt)
      (linkOpp_chart_eq C.pt) (gammaNeg C.pt) (linkOpp_smul C.pt)
  isCircle := C.isCircle

@[simp] theorem GammaLinkCircle.neg_pt (C : GammaLinkCircle L) : C.neg.pt = -C.pt := rfl

theorem GammaLinkCircle.neg_chartAt (C : GammaLinkCircle L) (x y : L) :
    @chartAt (Link C.neg.pt) _ L _ C.neg.atlas x y =
      linkOpp C.pt (@chartAt (Link C.pt) _ L _ C.atlas x y) := rfl

/-- A developing map of `C`, followed by `linkOpp`, is a developing map of `C.neg`. -/
theorem GammaLinkCircle.IsDevAlong.neg {C : GammaLinkCircle L} {M : Type*} [TopologicalSpace M]
    {E : M → L} {d : M → Link C.pt} (hd : C.IsDevAlong E d) :
    C.neg.IsDevAlong E (linkOpp C.pt ∘ d) := fun s => by
  obtain ⟨A, hA⟩ := hd s
  refine ⟨gammaNeg C.pt A, hA.mono fun s' hs' => ?_⟩
  show linkOpp C.pt (d s') = _
  rw [C.neg_chartAt, hs', linkOpp_smul]
  rfl

/-- **The developing data of the negated circle**: the same covering, the lift `−w`. -/
def GammaLinkCircle.DevData.neg {C : GammaLinkCircle L} (Δ : C.DevData) : C.neg.DevData where
  E := Δ.E
  periodic := Δ.periodic
  d := linkOpp C.pt ∘ Δ.d
  dev := Δ.dev.neg
  hol := gammaNeg C.pt Δ.hol
  d_add_one s := by
    show linkOpp C.pt (Δ.d (s + 1)) = _
    rw [Δ.d_add_one, linkOpp_smul]; rfl
  vlift := -Δ.vlift
  continuous_vlift := Δ.continuous_vlift.neg
  tpMk_vlift_ne s := tpMk_negPt_neg_ne_zero C.pt (Δ.tpMk_vlift_ne s)
  dirOf_vlift s := by
    show dirOf (-C.pt) (-Δ.vlift s) = linkOpp C.pt (Δ.d s)
    rw [dirOf_negPt_neg C.pt (Δ.tpMk_vlift_ne s), Δ.dirOf_vlift]
  vlift_add_one s := by
    show -Δ.vlift (s + 1) = _
    rw [Δ.vlift_add_one, ← map_neg]
    rfl

/-- A cone lift `W` over the chart `c` gives the cone lift `−W` over `c` followed by `linkOpp`. -/
theorem isConeLift_neg {p : HS 2} {c : OpenPartialHomeomorph L (Link p)} {W : L → 𝕄}
    (hW : IsConeLift c W) : IsConeLift (c.trans (linkOpp p).toOpenPartialHomeomorph) (-W) where
  continuousOn := hW.continuousOn.neg.mono inter_subset_left
  tpMk_ne σ hσ := tpMk_negPt_neg_ne_zero p (hW.tpMk_ne σ hσ.1)
  dirOf_eq σ hσ := by
    show dirOf (-p) (-W σ) = linkOpp p (c σ)
    rw [dirOf_negPt_neg p (hW.tpMk_ne σ hσ.1), hW.dirOf_eq σ hσ.1]

theorem GammaLinkCircle.DevData.isLiftOf_neg {C : GammaLinkCircle L} (Δ : C.DevData)
    {c : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hl : Δ.IsLiftOf c W) :
    Δ.neg.IsLiftOf (c.trans (linkOpp C.pt).toOpenPartialHomeomorph) (-W) := by
  intro σ hσ
  obtain ⟨s, hs, A, hA⟩ := hl σ hσ.1
  refine ⟨s, hs, gammaNeg C.pt A, hA.mono fun s' h => ?_⟩
  show -W (Δ.E s') = ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (-Δ.vlift s')
  rw [h, map_neg]

/-- **`𝔢(L)⁻` is `𝔢(L⁻⁻)`** through the identity of `BiSusp L`: the negated cone chart over `c`
with lift `W` is the cone chart over `c` followed by `linkOpp`, with lift `−W`
(`GX.arcPt_negPt_neg`). -/
theorem GammaLinkCircle.DevData.isIso_neg {C : GammaLinkCircle L} (Δ : C.DevData) :
    Δ.suspStructure.neg.IsIso Δ.neg.suspStructure (OpenPartialHomeomorph.refl (BiSusp L)) := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨_, ⟨c, W, hW, hl, rfl⟩, rfl⟩ := he
  rw [SingularHSStructure.negChart_source] at hxe
  have hW' := isConeLift_neg hW
  have hχ : suspChart _ _ hW' ∈ Δ.neg.suspAtlas := ⟨_, _, hW', Δ.isLiftOf_neg hl, rfl⟩
  have hx' : x ∈ (suspChart _ _ hW').source := by
    obtain ⟨q, hq, rfl⟩ := hxe
    exact ⟨q, ⟨⟨hq.1, trivial⟩, hq.2⟩, rfl⟩
  obtain ⟨g, hg⟩ := Δ.neg.suspAtlas_eventually_eq_smul hχ he' ⟨hx', hxe'⟩
  refine ⟨(g : Causal.Flat.lorentz 2), ?_⟩
  filter_upwards [hg, (suspChart _ _ hW').open_source.mem_nhds hx'] with y hy hys
  show e' y = _ • SingularHSStructure.negChart (suspChart c W hW) y
  rw [hy]
  congr 1
  obtain ⟨r, hr, rfl⟩ := hys
  show suspMap (-C.pt) (-W) (BiSusp.mk' r) = -suspMap C.pt W (BiSusp.mk' r)
  exact arcPt_negPt_neg C.pt (hW.tpMk_ne r.1 hr.1.1) r.2

end NegCircle

/-! ## 3. Links, regions and singular HS-surfaces of the antipodal structure -/

theorem neg_mem_hypPiece_iff {σ : HS 2} (b : Bool) :
    -σ ∈ HS.piece 2 (hypPiece b) ↔ σ ∈ HS.piece 2 (hypPiece (!b)) := by
  cases b
  · exact HS.neg_mem_hypMinus_iff
  · exact neg_mem_hypPlus_iff'

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {L : Type}
  [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A link `C` of `x` at `p̄` for `A` gives the link `C.neg` of `x` at `p̄` for `A⁻`.** -/
theorem IsApexLink.neg (h : A.IsApexLink x C) : A.neg.IsApexLink x C.neg := by
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  exact ⟨Δ.neg, φ.trans (OpenPartialHomeomorph.refl _), ⟨hx, trivial⟩,
    hφ.neg.trans Δ.isIso_neg, h0⟩

/-- **A link `C` of `x` at `p̄` for `A⁻` gives the link `C.neg` of `x` for `A`.** -/
theorem IsApexLink.of_neg (h : A.neg.IsApexLink x C) : A.IsApexLink x C.neg :=
  IsApexLink.of_isIso_refl (isIso_neg_neg A) h.neg

/-- **The antipodal structure of a singular HS-surface is a singular HS-surface.** -/
theorem _root_.GX.IsSingularHSSurface.neg {A : SingularHSStructure M}
    (h : IsSingularHSSurface M A) : IsSingularHSSurface M A.neg := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨L, _, C, Δ, φ, hx, hφ⟩ := h3 x hx
  exact ⟨L, inferInstance, C.neg, Δ.neg, φ.trans (OpenPartialHomeomorph.refl _), ⟨hx, trivial⟩,
    hφ.neg.trans Δ.isIso_neg⟩

theorem isSingularHSSurface_neg_iff : IsSingularHSSurface M A.neg ↔ IsSingularHSSurface M A := by
  refine ⟨fun h => ?_, fun h => h.neg⟩
  obtain ⟨h1, h2, h3⟩ := h.neg
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨L, _, C, Δ, φ, hx, hφ⟩ := h3 x hx
  exact ⟨L, inferInstance, C, Δ, (OpenPartialHomeomorph.refl M).trans φ, ⟨trivial, hx⟩,
    (isIso_neg_neg A).trans hφ⟩

theorem singPiece_neg_hyp (b : Bool) :
    A.neg.singPiece (hypPiece b) = A.singPiece (hypPiece (!b)) := by
  ext x
  constructor
  · rintro ⟨L, _, C, hC, hp⟩
    exact ⟨L, inferInstance, C.neg, hC.of_neg, (neg_mem_hypPiece_iff (!b)).2 (by rwa [Bool.not_not])⟩
  · rintro ⟨L, _, C, hC, hp⟩
    exact ⟨L, inferInstance, C.neg, hC.neg, (neg_mem_hypPiece_iff b).2 hp⟩

theorem singPiece_neg_deSitter : A.neg.singPiece .deSitter = A.singPiece .deSitter := by
  ext x
  constructor
  · rintro ⟨L, _, C, hC, hp⟩
    exact ⟨L, inferInstance, C.neg, hC.of_neg, neg_mem_deSitter_iff'.2 hp⟩
  · rintro ⟨L, _, C, hC, hp⟩
    exact ⟨L, inferInstance, C.neg, hC.neg, neg_mem_deSitter_iff'.2 hp⟩

/-- **`ℍ²_b(Σ⁻) = ℍ²_{!b}(Σ)`**: the antipodal structure exchanges the future and the past
hyperbolic parts. -/
theorem hypPart_neg (b : Bool) : A.neg.hypPart b = A.hypPart (!b) := by
  rw [hypPart, hypPart, regPiece_neg_hyp, singPiece_neg_hyp]

/-- **`dS²(Σ⁻) = dS²(Σ)`.** -/
theorem dsPart_neg : A.neg.dsPart = A.dsPart := by
  rw [dsPart, dsPart, regDeSitter_neg, singPiece_neg_deSitter]

theorem hypRegions_neg (b : Bool) : A.neg.hypRegions b = A.hypRegions (!b) := by
  show {U | ∃ x ∈ A.neg.hypPart b, U = connectedComponentIn (A.neg.hypPart b) x} = _
  rw [hypPart_neg]
  rfl

theorem dsRegions_neg : A.neg.dsRegions = A.dsRegions := by
  show {U | ∃ x ∈ A.neg.dsPart, U = connectedComponentIn A.neg.dsPart x} = _
  rw [dsPart_neg]
  rfl

/-- **A Big Bang of `A` is a Big Crunch of `A⁻`, and conversely** (case (3), l.2187–2189). -/
theorem isBigBangCrunch_neg_iff (b : Bool) : A.neg.IsBigBangCrunch b ↔ A.IsBigBangCrunch (!b) := by
  unfold IsBigBangCrunch
  rw [dsRegions_neg, hypRegions_neg, hypRegions_neg, Bool.not_not]

theorem atMostOneHypRegion_neg_iff : A.neg.AtMostOneHypRegion ↔ A.AtMostOneHypRegion := by
  refine ⟨fun h b => ?_, fun h b => ?_⟩
  · have := h (!b); rwa [hypRegions_neg, Bool.not_not] at this
  · rw [hypRegions_neg]; exact h (!b)

end SingularHSStructure

/-! ## 4. The negated circle: cone angle, positivity at a time-like point, degree -/

section NegLifted

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **The lifted developing pair of the negated circle**: `E'(s) = E(−s)`, `D'(s) = −D(−s) + 1`
through `tangentNeg`, with lifted holonomy the mirror of `f⁻¹` (that of the antipodal circle,
`D'` shifted by `δ`, the antipodal map of the link). -/
theorem GammaLinkCircle.IsLiftedDev.neg (h : C.IsLiftedDev θ E D f) :
    C.neg.IsLiftedDev (tangentNeg C.pt θ) (E ∘ Neg.neg) (fun s => -D (-s) + 1)
      (GTilde.mirror f⁻¹) := by
  obtain ⟨hE, hDc, hDm, hd, hDf⟩ := h
  refine ⟨hE.comp_neg, ((hDc.comp continuous_neg).neg).add continuous_const,
    fun a b hab => by simp only; linarith [hDm (neg_lt_neg hab)], ?_, fun s => ?_⟩
  · have hfun : (linkCover C.neg.pt (tangentNeg C.pt θ) ∘ fun s => -D (-s) + 1) =
        linkOpp C.pt ∘ ((linkCover C.pt θ ∘ D) ∘ Neg.neg) := funext fun s => by
      show linkCover (-C.pt) (tangentNeg C.pt θ) (-D (-s) + 1) = _
      rw [linkCover_add_one, linkCover_tangentNeg, neg_neg]
      show _ = linkOpp C.pt (linkCover C.pt θ (D (-s)))
      rw [linkOpp_apply]
    rw [hfun]
    exact (hd.comp_reparam continuous_neg).neg
  · show -D (-(s + 1)) + 1 = GTilde.mirror f⁻¹ (-D (-s) + 1)
    rw [GTilde.mirror_apply]
    have h1 := hDf (-(s + 1))
    rw [show -(s + 1) + 1 = -s by ring] at h1
    rw [h1, show -(-(f (D (-(s + 1)))) + 1) = f (D (-(s + 1))) + ((-1 : ℤ) : ℝ) by push_cast; ring,
      GTilde.map_add_int, GTilde.inv_apply_apply]
    push_cast
    ring

/-- **The cone angle of the negated circle is that of `C`.** -/
theorem GammaLinkCircle.coneAngle_neg (C : GammaLinkCircle L) : C.neg.coneAngle = C.coneAngle := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  have e1 := GammaLinkCircle.coneAngle_eq (C := C.neg) (isOrientedTangent_tangentNeg C.pt hθ)
    h.neg
  rw [e1, GammaLinkCircle.coneAngle_eq hθ h, GTilde.angle_mirror_inv]

theorem GammaLinkCircle.minkQ_neg_pt (C : GammaLinkCircle L) :
    Causal.Flat.minkQ (C.neg.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) := by
  show Causal.Flat.minkQ ((-C.pt : HS 2) : 𝕄) = _
  rw [coe_neg_hs, Causal.Flat.minkQ_neg]

theorem GammaLinkCircle.isRegular_neg_iff_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    C.neg.IsRegular ↔ C.IsRegular := by
  have hp' : Causal.Flat.minkQ (C.neg.pt : 𝕄) < 0 := by rwa [C.minkQ_neg_pt]
  rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp',
    GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, C.coneAngle_neg]

/-- **At a time-like point the negated circle is positive iff `C` is** (only the cone-angle clause
is live, and the cone angle and regularity are kept). -/
theorem GammaLinkCircle.isPositive_neg_iff_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    C.neg.IsPositive ↔ C.IsPositive := by
  have hp' : Causal.Flat.minkQ (C.neg.pt : 𝕄) < 0 := by rwa [C.minkQ_neg_pt]
  have hs : ∀ {q : HS 2}, Causal.Flat.minkQ (q : 𝕄) < 0 → q ∉ HS.piece 2 .deSitter :=
    fun hq h => absurd (show (0 : ℝ) < Causal.Flat.minkQ (_ : 𝕄) from h) (not_lt.2 hq.le)
  constructor
  · intro hC
    refine ⟨fun _ hreg => ?_, fun h => absurd h (hs hp), fun h => absurd h hp.ne⟩
    rw [← C.coneAngle_neg]
    exact hC.timelike hp' fun h => hreg ((C.isRegular_neg_iff_of_timelike hp).1 h)
  · intro hC
    refine ⟨fun _ hreg => ?_, fun h => absurd h (hs hp'), fun h => absurd h hp'.ne⟩
    rw [C.coneAngle_neg]
    exact hC.timelike hp fun h => hreg ((C.isRegular_neg_iff_of_timelike hp).2 h)

theorem GammaLinkCircle.isPositiveGlue_neg_iff_of_timelike
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : C.neg.IsPositiveGlue ↔ C.IsPositiveGlue := by
  have hp' : Causal.Flat.minkQ (C.neg.pt : 𝕄) < 0 := by rwa [C.minkQ_neg_pt]
  rw [GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike hp',
    GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike hp,
    C.isPositive_neg_iff_of_timelike hp]

theorem HS.region_neg_ne_hyp {p : HS 2} (h1 : HS.region p ≠ .hypPlus)
    (h2 : HS.region p ≠ .hypMinus) : HS.region (-p) ≠ .hypPlus ∧ HS.region (-p) ≠ .hypMinus := by
  constructor
  · intro h
    have hm : -p ∈ HS.piece 2 .hypPlus := h ▸ HS.mem_piece_region (-p)
    exact h2 (HS.region_eq_of_mem (neg_mem_hypPlus_iff'.1 hm))
  · intro h
    have hm : -p ∈ HS.piece 2 .hypMinus := h ▸ HS.mem_piece_region (-p)
    exact h1 (HS.region_eq_of_mem (HS.neg_mem_hypMinus_iff.1 hm))

/-- **The degree is kept** (degree `≥ 1`): `f = δᵏ g` gives `mirror f⁻¹ = δᵏ mirror g⁻¹`. -/
theorem GammaLinkCircle.linkType_degree_neg (hk : 1 ≤ C.linkType.degree) :
    C.neg.linkType.degree = C.linkType.degree := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  obtain ⟨g, hg, hfg, hr1, hr2⟩ := h.exists_of_one_le_degree hθ hk
  obtain ⟨hm, hg'⟩ := GTilde.mirror_inv_degree hfg hg
  have hr : HS.region C.neg.pt ≠ .hypPlus ∧ HS.region C.neg.pt ≠ .hypMinus :=
    HS.region_neg_ne_hyp hr1 hr2
  have hθ' := isOrientedTangent_tangentNeg C.pt hθ
  have h' := h.neg
  exact GammaLinkCircle.IsLiftedDev.linkType_degree (C := C.neg) hθ' h' hk hg' hm hr

theorem GammaLinkCircle.linkType_degree_of_neg (hk : 1 ≤ C.neg.linkType.degree) :
    C.linkType.degree = C.neg.linkType.degree := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  have hθ' := isOrientedTangent_tangentNeg C.pt hθ
  have h' := h.neg
  obtain ⟨g, hg, hfg, hr1, hr2⟩ :=
    GammaLinkCircle.IsLiftedDev.exists_of_one_le_degree (C := C.neg) hθ' h' hk
  obtain ⟨hm, hg'⟩ := GTilde.mirror_inv_degree hfg hg
  have hf : GTilde.mirror (GTilde.mirror f⁻¹)⁻¹ = f := by
    rw [← map_inv, inv_inv, GTilde.mirror_mirror]
  rw [hf] at hm
  have hr : HS.region C.pt ≠ .hypPlus ∧ HS.region C.pt ≠ .hypMinus := by
    have h2 := HS.region_neg_ne_hyp hr1 hr2
    have he : -C.neg.pt = C.pt := neg_neg C.pt
    rwa [he] at h2
  exact GammaLinkCircle.IsLiftedDev.linkType_degree hθ h hk hg' hm hr

/-- **Degree `≥ 4` is kept by the negated circle.** -/
theorem GammaLinkCircle.isHighDegree_neg_iff :
    C.neg.linkType.IsHighDegree ↔ C.linkType.IsHighDegree := by
  rw [LinkType.isHighDegree_iff, LinkType.isHighDegree_iff]
  constructor
  · intro h
    rw [C.linkType_degree_of_neg (by linarith)]
    exact h
  · intro h
    rw [C.linkType_degree_neg (by linarith)]
    exact h

/-- **The negated circle reverses the time orientation of a time-like link**: type
`.timelike b a` gives type `.timelike (!b) a` (the same cone angle, `−p` on the other sheet). -/
theorem GammaLinkCircle.HasType.neg_timelike {b : Bool} {a : ℝ} (ht : C.HasType (.timelike b a)) :
    C.neg.HasType (.timelike (!b) a) := by
  obtain ⟨θ, hθ, E, D, f, h, hr, ha⟩ := ht
  refine ⟨tangentNeg C.pt θ, isOrientedTangent_tangentNeg C.pt hθ, _, _, _, h.neg, ?_, ?_⟩
  · have hm : C.pt ∈ HS.piece 2 (hypPiece b) := hr ▸ HS.mem_piece_region C.pt
    exact HS.region_eq_of_mem ((neg_mem_hypPiece_iff (!b)).2 (by rwa [Bool.not_not]))
  · show GTilde.angle (GTilde.mirror f⁻¹) / 2 = a
    rw [GTilde.angle_mirror_inv]
    exact ha

theorem GammaLinkCircle.linkType_neg_of_timelike {b : Bool} {a : ℝ}
    (ht : C.linkType = .timelike b a) : C.neg.linkType = .timelike (!b) a :=
  GammaLinkCircle.hasType_iff.1 (GammaLinkCircle.hasType_iff.2 ht).neg_timelike

end NegLifted

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

theorem hasHighDegreeAt_neg_iff (x : M) : A.neg.HasHighDegreeAt x ↔ A.HasHighDegreeAt x := by
  constructor
  · rintro ⟨L, _, C, hC, hd⟩
    exact ⟨L, inferInstance, C.neg, hC.of_neg, C.isHighDegree_neg_iff.2 hd⟩
  · rintro ⟨L, _, C, hC, hd⟩
    exact ⟨L, inferInstance, C.neg, hC.neg, C.isHighDegree_neg_iff.2 hd⟩

/-- **`A⁻` is causal iff `A` is** (`bbsdef:Hcausal`'s two clauses: degrees and closed causal
curves are kept). -/
theorem isCausal_neg_iff : A.neg.IsCausal ↔ A.IsCausal := by
  unfold IsCausal
  rw [hasCCC_neg_iff]
  exact and_congr_left' (forall₂_congr fun x _ => not_congr (hasHighDegreeAt_neg_iff x))

/-- **Positivity is kept when every singular point has a time-like link** (library convention). -/
theorem IsPositive.neg_of_timelike (hA : A.IsPositive)
    (ht : ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0) : A.neg.IsPositive := by
  intro x hx
  obtain ⟨L, _, C, hC, hp⟩ := ht x hx
  obtain ⟨L₁, _, C₁, h₁, hpos⟩ := hA x hx
  exact ⟨L, inferInstance, C.neg, hC.neg,
    (C.isPositive_neg_iff_of_timelike hp).2 (h₁.isPositive hC hpos)⟩

/-- **Positivity is kept when every singular point has a time-like link** (paper's convention,
DEC-232). -/
theorem IsPositiveGlue.neg_of_timelike (hA : A.IsPositiveGlue)
    (ht : ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0) : A.neg.IsPositiveGlue := by
  intro x hx
  obtain ⟨L, _, C, hC, hp⟩ := ht x hx
  obtain ⟨L₁, _, C₁, h₁, hpos⟩ := hA x hx
  exact ⟨L, inferInstance, C.neg, hC.neg,
    (C.isPositiveGlue_neg_iff_of_timelike hp).2 (h₁.isPositiveGlue hC hpos)⟩

end SingularHSStructure

/-! ## 5. The double of a hyperbolic triangle, antipodal: a Big Crunch -/

/-- **Every singular point of the double of a hyperbolic triangle has a time-like link at `p̄`**
(the cone points, at the future pole): the hypothesis of
`GX.SingularHSStructure.IsPositive.neg_of_timelike` holds. -/
theorem HypTriangle.exists_timelike_isApexLink (t : HypTriangle) :
    ∀ x ∈ t.coneStructure.toHS.sing, ∃ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L), t.coneStructure.toHS.IsApexLink x C ∧
        Causal.Flat.minkQ (C.pt : 𝕄) < 0 := fun x hx => by
  obtain ⟨L, _, C, hC, hpt⟩ :=
    UnorientedHypConeStructure.mem_singPiece_hypPlus_toHS
      (A := t.coneStructure.toUnorientedHypConeStructure) hx
  exact ⟨L, inferInstance, C, hC, hpt.2⟩

/-- **The antipodal double of a hyperbolic triangle is in case (3) of `bbsthm:thierry`, a Big
Crunch** (l.2187–2189): a singular HS-surface homeomorphic to `𝕊²`, causal, positive in both
readings, with at most one hyperbolic region of each sign; no de Sitter region, no future
hyperbolic region, and the whole double as its one past hyperbolic region. -/
theorem HypTriangle.double_thierryBigCrunch (t : HypTriangle) :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS.neg ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      t.coneStructure.toHS.neg.IsCausal ∧ t.coneStructure.toHS.neg.IsPositive ∧
      t.coneStructure.toHS.neg.IsPositiveGlue ∧ t.coneStructure.toHS.neg.AtMostOneHypRegion ∧
      t.coneStructure.toHS.neg.ThierryBigBang ∧ t.coneStructure.toHS.neg.IsBigBangCrunch false ∧
      ¬ t.coneStructure.toHS.neg.IsBigBangCrunch true ∧
      t.coneStructure.toHS.neg.hypRegions false = {univ} ∧
      t.coneStructure.toHS.neg.hypRegions true = ∅ ∧ t.coneStructure.toHS.neg.dsPart = ∅ := by
  obtain ⟨h1, h2, hc, hp, hg, hm, -, hb, hr, hds⟩ := t.double_thierryBigBang
  have ht := t.exists_timelike_isApexLink
  have hcr : t.coneStructure.toHS.neg.IsBigBangCrunch false :=
    (SingularHSStructure.isBigBangCrunch_neg_iff false).2 hb
  refine ⟨h1.neg, h2, SingularHSStructure.isCausal_neg_iff.2 hc, hp.neg_of_timelike ht,
    hg.neg_of_timelike ht, SingularHSStructure.atMostOneHypRegion_neg_iff.2 hm, ⟨false, hcr⟩, hcr,
    fun h => SingularHSStructure.isBigBangCrunch_true_false_exclusive ⟨h, hcr⟩, ?_, ?_, ?_⟩
  · rw [SingularHSStructure.hypRegions_neg]; exact hr
  · rw [SingularHSStructure.hypRegions_neg]; exact hb.2.1
  · rw [SingularHSStructure.dsPart_neg]; exact hds

/-- **Instance**: the antipodal double of the triangle `α = (π/4, π/4, π/4)` is a Big Crunch
sphere in case (3). -/
theorem exists_double_thierryBigCrunch_pi_div_four :
    ∃ t : HypTriangle, t.α = (fun _ => Real.pi / 4) ∧ Function.Injective t.vertex ∧
      IsSingularHSSurface t.HypDouble t.coneStructure.toHS.neg ∧
      Nonempty (t.HypDouble ≃ₜ Sph2) ∧ t.coneStructure.toHS.neg.IsCausal ∧
      t.coneStructure.toHS.neg.IsPositive ∧ t.coneStructure.toHS.neg.IsPositiveGlue ∧
      t.coneStructure.toHS.neg.AtMostOneHypRegion ∧
      t.coneStructure.toHS.neg.IsBigBangCrunch false := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -⟩ := t.double_thierryBigCrunch
  exact ⟨t, ht, t.vertex_injective, h1, h2, h3, h4, h5, h6, h8⟩

end GX
