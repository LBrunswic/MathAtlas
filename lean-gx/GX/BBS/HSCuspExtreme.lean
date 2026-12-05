import GX.BBS.HSBTZSphere

/-!
# BBS, research: the cuspidal and extreme BTZ-like `(Γ_p, ℓ(p))`-circles occur at every light-like `p`, both signs, and the suspension `𝔢(L)` of each is a causal positive singular HS-sphere

Target `T-bbs-cusp-extreme-types` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N52 § 4). `papers/bbs/legacy/labeled/colI_v1.tex` l.880–891. Imports the strict
`GX.BBS.HSBTZSphere` only (no `Causal.*`, DEC-33).

No label is marked. This file closes HSClassification SCOPE (a) for the light-like degree-`0`
types (« that the [...] cuspidal / extreme BTZ-like types occur ») and HSBTZSphere SCOPE (c).

> If $I=i^+(\ell(p))$, then $L=i^+(L)$ and $i^-(L)=\emptyset$. The singularity is then called a
> \textit{future cuspidal singularity}. (l.884)

> If $I=i^-(\ell(p))$, then $L=i^-(L)$ and $i^+(L)=\emptyset$. The singularity is then called a
> \textit{extreme BTZ-like future singularity}. (l.887–888)

The types are read through `GX.LinkType.cuspidal b` and `GX.LinkType.extremeBTZ b`
(`GX.PairType`, HSClassification), with `b = true` at `∂ℍ²₊` and `b = false` at `∂ℍ²₋`; the
extreme BTZ-like image is `i^∓(ℓ(p))` minus the two tangent directions (OQ-116 (b), the printed
closed arc is never a developed image: `GX.GammaLinkCircle.IsLiftedDev.null_degree_zero_ne`).

## Main declarations (all proved, 0 `sorry`)

* **A lifted circle through every non-tangent direction.**
  `GX.exists_isLiftedDev_mem_image_of_null`: at a light-like `p`, for every direction `σ ∈ ℓ(p)`
  not tangent to `∂ℍ²±` (`σ ∉ tangentDirs p`), a `(Γ_p, ℓ(p))`-circle at `p` with an oriented
  lifted developing pair `(D, f)`, `f` parabolic with a fixed point, whose developed image contains
  `σ`: the null rotation `A = GammaP.nullBoost hp 1 ≠ 1`, a lift `g` with a fixed point
  (`GX.exists_lift_fixed`), parabolic (`GX.isParabolic_iff_ne_one_of_lift`); the directions `g`
  fixes are the tangent ones (`GX.GammaP.smul_eq_iff_of_null`), so a lift `t₀` of `σ` has
  `g t₀ ≠ t₀`; with `g` or `g⁻¹`, `t₀ < g t₀`, and the circle is the quotient of the component of
  `{x < g x}` through `t₀` (`GX.exists_gammaLinkCircle_quotient_of_lt_apply`).
* **The two developed images occur.** `GX.exists_image_nullPairing_neg`,
  `GX.exists_image_nullPairing_pos`: a circle with developed image `{B(p, ·) < 0}`, resp.
  `{B(p, ·) > 0}` (through `dirOf p w₀`, `B(p, w₀) < 0`, resp. its opposite;
  `GX.GammaLinkCircle.IsLiftedDev.null_degree_zero` leaves only that arc).
* **The four types occur.** `GX.exists_hasType_cuspidal`, `GX.exists_hasType_extremeBTZ`: for
  every `b : Bool` and every `p` with `HS.region p = bdPiece b`, circles at `p` of type
  `.cuspidal b` and `.extremeBTZ b`; `GX.exists_hasType_cusp_extreme` gathers them.
* **The suspensions.** For every circle `C` of type `.cuspidal b` or `.extremeBTZ b` and every
  developing data `Δ`: `GX.GammaLinkCircle.cuspExtreme_isPositive` (library reading,
  `GX.GammaLinkCircle.isPositive_of_fixed`), `…cuspExtreme_isPositiveGlue` (the paper's
  convention, DEC-232; every clause vacuous: `p` light-like, degree `0`),
  `…cuspExtreme_isCausalLine`, and the assembly `GX.GammaLinkCircle.DevData.cuspExtreme_hsSphere`:
  `IsSingularHSSurface`, `BiSusp L ≃ₜ 𝕊²`, causal, positive in both readings, `sing = {p̄, −p̄}`,
  the link at `p̄` is `C`, of type `t`, and the link at `−p̄` is `C.antipode`, of type
  `t.antipode` (future cuspidal ↔ past extreme BTZ-like, l.941).
* **Instance.** `GX.exists_cuspExtreme_hsSphere`: at a point of `∂ℍ²₊` and at a point of `∂ℍ²₋`
  (`HS.piece_nonempty`), each of the four types `.cuspidal b`, `.extremeBTZ b`, with developing
  data and its suspension a causal positive singular HS-sphere with exactly two singular points;
  `GX.exists_cuspExtreme_hsSphere_bdPlus_bdMinus` spells out `b = true` (`∂ℍ²₊`) and `b = false`
  (`∂ℍ²₋`).

## Hypothesis checklist

| N52 § 4 / BBS | here |
|---|---|
| `p` light-like, `∂ℍ²₊` or `∂ℍ²₋` | ✓ carried (`HS.region p = bdPiece b`; the lifted-circle lemma only needs `Q(p) = 0`) |
| « future cuspidal » (l.884), « extreme BTZ-like future » (l.887–888), past (l.889–891) | ✓ `LinkType.cuspidal b`, `.extremeBTZ b`, `GammaLinkCircle.HasType` (HSClassification); the extreme image is `i^∓ ∖ T` (OQ-116 (b)) |
| « every `Δ` » | ✓ the sphere statements hold for every `Δ : C.DevData`; one exists (`nonempty_devData`) |
| « positive » | ✓ both readings: `SingularHSStructure.IsPositive` and `…IsPositiveGlue` (DEC-232) |
| « causal » | ✓ given, not asked: `SingularHSStructure.IsCausal` (no Misner line, degree `0`) |
| « sphere » | ✓ `Nonempty (BiSusp L ≃ₜ Sph2)` |

## SCOPE (disclosed)

* **(a)** The geometric reading of the suspension of an extreme BTZ-like circle as case (2)'s
  second alternative of `bbsthm:thierry` (a disc with an extreme BTZ-like point removed, N52 § 4)
  is not formalized here (T-bbs-thierry-extreme-realised).
* **(b)** `exists_isLiftedDev_mem_image_of_null` returns the circle as
  `GammaLinkCircle.mk p cs hcs hL`; the existence statements repackage it with `C.pt = p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A lifted circle through a given non-tangent direction -/

/-- **A degree-`0` light-like `(Γ_p, ℓ(p))`-circle through a given non-tangent direction**: at a
light-like `p`, for every `σ ∈ ℓ(p)` with `σ ∉ tangentDirs p` there is a circle at `p` with an
oriented lifted developing pair `(D, f)`, `f` parabolic with a fixed point, whose developed image
contains `σ`. -/
theorem exists_isLiftedDev_mem_image_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    {σ : Link p} (hσ : σ ∉ tangentDirs p) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L)
      (θ : TpHS p ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent p θ ∧ (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D f ∧
        GTilde.IsParabolic f ∧ (∃ x, f x = x) ∧ σ ∈ linkCover p θ '' range D := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  set A := GammaP.nullBoost hp 1
  have hA1 : A ≠ 1 := fun h1 => by
    have h := congrArg (fun B : GammaP p => ((B : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) h1
    exact Causal.Flat.nullRot_ne_one hp (GammaP.nullFrame hp).1 (GammaP.nullFrame hp).2
      (raySphere_ne_zero p) one_ne_zero h
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed hp.symm.le θ A
  have hg1 : g ≠ 1 := fun h1 => hA1 ((GammaP.pslMk_gammaToSL_eq_one_iff_of_null hp θ A).1 (by
    rw [← toPSL_eq_of_linkCover hg, h1, map_one]))
  have hpar : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective p θ σ
  have main : ∀ (ρ : GammaP p) (f : GTilde),
      (∀ t, linkCover p θ (f t) = ρ • linkCover p θ t) → (∃ x, f x = x) →
      GTilde.IsParabolic f → t₀ < f t₀ →
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L)
        (θ' : TpHS p ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f' : GTilde),
          IsOrientedTangent p θ' ∧ (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ' E D f' ∧
          GTilde.IsParabolic f' ∧ (∃ x, f' x = x) ∧ σ ∈ linkCover p θ' '' range D := by
    intro ρ f hf hfix' hpar' hlt
    obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψr, hψf, hdev⟩ :=
      exists_gammaLinkCircle_quotient_of_lt_apply p (isCoveringMap_linkCover p θ).isLocalHomeomorph
        hlt hf
    refine ⟨L, inferInstance, cs, hcs, hL, θ, E, ψ, f, hθ, ⟨hE, hψc, hψm, hdev, hψf⟩, hpar',
      hfix', t₀, ?_, ht₀⟩
    rw [hψr]
    exact mem_connectedComponentIn (show t₀ ∈ {x : ℝ | x < f x} from hlt)
  have hne : g t₀ ≠ t₀ := fun h => hσ (by
    rw [← GammaP.smul_eq_iff_of_null hp hA1, ← ht₀, ← hg, h])
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hgi : ∀ t, linkCover p θ (g⁻¹ t) = A⁻¹ • linkCover p θ t := fun t => by
      rw [eq_inv_smul_iff, ← hg, GTilde.apply_inv_apply]
    have hfixi : ∃ x, g⁻¹ x = x := by
      obtain ⟨x, hx⟩ := hfix
      exact ⟨x, by have := GTilde.inv_apply_apply g x; rwa [hx] at this⟩
    refine main A⁻¹ g⁻¹ hgi hfixi ((isParabolic_iff_ne_one_of_lift hp hgi hfixi).2
      (inv_ne_one.2 hg1)) ?_
    have := (GTilde.strictMono g⁻¹) hlt
    rwa [GTilde.inv_apply_apply] at this
  · exact main A g hg hfix hpar hlt

/-! ## 2. The two developed images occur -/

/-- `B(p, ·)` changes sign under `σ ↦ −σ`. -/
theorem nullPairing_neg_link (p : HS 2) (σ : Link p) :
    nullPairing p ((-σ : Link p) : TpHS p) = -nullPairing p σ := by
  rw [coe_neg_sphere, map_neg]

/-- At a light-like `p`, a direction with `B(p, σ) < 0`. -/
theorem exists_nullPairing_neg {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    ∃ σ : Link p, nullPairing p σ < 0 := by
  obtain ⟨w₀, hw₀, hB₀⟩ := exists_minkB_neg hp
  refine ⟨dirOf p w₀, ?_⟩
  rw [nullPairing_dirOf p hp hw₀]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw₀)) hB₀

/-- **The arc `{B(p, ·) < 0}` is the developed image of a degree-`0` light-like circle**, at
every light-like `p`. -/
theorem exists_image_nullPairing_neg {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ)
      (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.pt = p ∧ IsOrientedTangent C.pt θ ∧
        C.IsLiftedDev θ E D f ∧ GTilde.IsParabolic f ∧ (∃ x, f x = x) ∧
        linkCover C.pt θ '' range D = {σ : Link C.pt | nullPairing C.pt σ < 0} := by
  obtain ⟨σ, hσ⟩ := exists_nullPairing_neg hp
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, hθ, h, hpar, hfix, hmem⟩ :=
    exists_isLiftedDev_mem_image_of_null hp (σ := σ) (fun h0 => hσ.ne h0)
  refine ⟨L, inferInstance, ⟨p, cs, hcs, hL⟩, θ, E, D, f, rfl, hθ, h, hpar, hfix, ?_⟩
  rcases GammaLinkCircle.IsLiftedDev.null_degree_zero (C := ⟨p, cs, hcs, hL⟩) h hp hpar hfix with
    hi | hi
  · exact hi
  · exfalso
    have : σ ∈ {σ : Link p | 0 < nullPairing p σ} := by
      have := hmem; rw [show linkCover p θ '' range D = {σ : Link p | 0 < nullPairing p σ}
        from hi] at this; exact this
    exact lt_asymm hσ this

/-- **The arc `{B(p, ·) > 0}` is the developed image of a degree-`0` light-like circle**, at
every light-like `p`. -/
theorem exists_image_nullPairing_pos {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ)
      (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.pt = p ∧ IsOrientedTangent C.pt θ ∧
        C.IsLiftedDev θ E D f ∧ GTilde.IsParabolic f ∧ (∃ x, f x = x) ∧
        linkCover C.pt θ '' range D = {σ : Link C.pt | 0 < nullPairing C.pt σ} := by
  obtain ⟨σ₀, hσ₀⟩ := exists_nullPairing_neg hp
  set σ : Link p := -σ₀
  have hσ : 0 < nullPairing p σ := by
    show 0 < nullPairing p ((-σ₀ : Link p) : TpHS p)
    rw [nullPairing_neg_link]; linarith
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, hθ, h, hpar, hfix, hmem⟩ :=
    exists_isLiftedDev_mem_image_of_null hp (σ := σ) (fun h0 => hσ.ne' h0)
  refine ⟨L, inferInstance, ⟨p, cs, hcs, hL⟩, θ, E, D, f, rfl, hθ, h, hpar, hfix, ?_⟩
  rcases GammaLinkCircle.IsLiftedDev.null_degree_zero (C := ⟨p, cs, hcs, hL⟩) h hp hpar hfix with
    hi | hi
  · exfalso
    have : σ ∈ {σ : Link p | nullPairing p σ < 0} := by
      have := hmem; rw [show linkCover p θ '' range D = {σ : Link p | nullPairing p σ < 0}
        from hi] at this; exact this
    exact lt_asymm hσ this
  · exact hi

/-! ## 3. The cuspidal and extreme BTZ-like types occur -/

/-- **A cuspidal singularity at every light-like `p`** (l.884, l.889–891): at `p ∈ ∂ℍ²₊`
(`b = true`) a future cuspidal circle, `I = i⁺(ℓ(p))`; at `p ∈ ∂ℍ²₋` (`b = false`) a past
cuspidal circle, `I = i⁻(ℓ(p))`. -/
theorem exists_hasType_cuspidal {b : Bool} {p : HS 2} (hr : HS.region p = bdPiece b) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType (.cuspidal b) := by
  have hp' : p ∈ HS.piece 2 (bdPiece b) := HS.mem_piece_iff_region.2 hr
  have hQ : Causal.Flat.minkQ (p : 𝕄) = 0 := by cases b <;> exact hp'.1
  obtain ⟨L, _, C, θ, E, D, f, rfl, hθ, h, hpar, hfix, hi⟩ := exists_image_nullPairing_neg hQ
  refine ⟨L, inferInstance, C, rfl, θ, hθ, E, D, f, h, ?_⟩
  cases b
  · refine ⟨hr, hpar, hfix, ?_⟩
    rw [hi, iMinus_of_bdMinus hp', lightDomain_hypMinus_eq hp']
  · refine ⟨hr, hpar, hfix, ?_⟩
    rw [hi, iPlus_of_bdPlus hp', lightDomain_hypPlus_eq hp']

/-- **An extreme BTZ-like singularity at every light-like `p`** (l.887–891): at `p ∈ ∂ℍ²₊`
(`b = true`) an extreme BTZ-like future circle, `I = i⁻(ℓ(p)) ∖ T`; at `p ∈ ∂ℍ²₋` (`b = false`)
an extreme BTZ-like past circle, `I = i⁺(ℓ(p)) ∖ T` (`T` the two tangent directions,
OQ-116 (b)). -/
theorem exists_hasType_extremeBTZ {b : Bool} {p : HS 2} (hr : HS.region p = bdPiece b) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType (.extremeBTZ b) := by
  have hp' : p ∈ HS.piece 2 (bdPiece b) := HS.mem_piece_iff_region.2 hr
  have hQ : Causal.Flat.minkQ (p : 𝕄) = 0 := by cases b <;> exact hp'.1
  obtain ⟨L, _, C, θ, E, D, f, rfl, hθ, h, hpar, hfix, hi⟩ := exists_image_nullPairing_pos hQ
  refine ⟨L, inferInstance, C, rfl, θ, hθ, E, D, f, h, ?_⟩
  cases b
  · refine ⟨hr, hpar, hfix, ?_⟩
    rw [hi, iPlus_of_bdMinus hp', lightDomain_deSitter_eq hQ, nullNonneg_sdiff]
  · refine ⟨hr, hpar, hfix, ?_⟩
    rw [hi, iMinus_of_bdPlus hp', lightDomain_deSitter_eq hQ, nullNonneg_sdiff]

/-- **Both light-like degree-`0` types occur at every light-like `p`** (HSClassification
SCOPE (a), the cuspidal / extreme BTZ-like half). -/
theorem exists_hasType_cusp_extreme {b : Bool} {p : HS 2} (hr : HS.region p = bdPiece b) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType (.cuspidal b)) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.HasType (.extremeBTZ b)) :=
  ⟨exists_hasType_cuspidal hr, exists_hasType_extremeBTZ hr⟩

/-! ## 4. The suspensions -/

/-- The light-like degree-`0` types: `.cuspidal b` and `.extremeBTZ b`. -/
def LinkType.IsCuspExtreme (t : LinkType) : Prop :=
  ∃ b : Bool, t = .cuspidal b ∨ t = .extremeBTZ b

theorem LinkType.IsCuspExtreme.antipode {t : LinkType} (ht : t.IsCuspExtreme) :
    t.antipode.IsCuspExtreme := by
  obtain ⟨b, rfl | rfl⟩ := ht <;> cases b
  exacts [⟨true, Or.inr rfl⟩, ⟨false, Or.inr rfl⟩, ⟨true, Or.inl rfl⟩, ⟨false, Or.inl rfl⟩]

namespace GammaLinkCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A cuspidal or extreme BTZ-like type at `p` makes `p` light-like and gives an oriented lifted
pair whose holonomy fixes a point. -/
theorem cuspExtreme_data {t : LinkType} (ht : t.IsCuspExtreme) (hC : C.HasType t) :
    Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ)
      (f : GTilde), IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D f ∧ ∃ x, f x = x := by
  obtain ⟨b, rfl | rfl⟩ := ht <;> cases b <;>
    obtain ⟨θ, hθ, E, D, f, h, hr, -, hfix, -⟩ := hC <;>
    exact ⟨(HS.mem_piece_iff_region.2 hr).1, θ, E, D, f, hθ, h, hfix⟩

/-- **A cuspidal or extreme BTZ-like circle is positive** (library reading; its clauses are
vacuous: `p` light-like and degree `0`). -/
theorem cuspExtreme_isPositive {t : LinkType} (ht : t.IsCuspExtreme) (hC : C.HasType t) :
    C.IsPositive := by
  obtain ⟨hp, θ, E, D, f, hθ, h, hfix⟩ := cuspExtreme_data ht hC
  exact isPositive_of_fixed hp.ge hθ h hfix

/-- **A cuspidal or extreme BTZ-like circle is positive in the paper's convention**
(`IsPositiveGlue`, DEC-232; its clauses are vacuous as well). -/
theorem cuspExtreme_isPositiveGlue {t : LinkType} (ht : t.IsCuspExtreme) (hC : C.HasType t) :
    C.IsPositiveGlue := by
  obtain ⟨hp, θ, E, D, f, hθ, h, hfix⟩ := cuspExtreme_data ht hC
  refine ⟨fun h' => absurd hp h'.ne, fun h' => absurd hp
    (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from h').ne',
    fun _ θ' hθ' E' D' f' h' k g hg hfg hk => ?_⟩
  exact (GTilde.degree_clash (h.fixed_of_fixed hθ hfix hθ' h') (by omega) hfg hg).elim

/-- **A cuspidal or extreme BTZ-like singular line is causal**: neither Misner nor of degree
`≥ 4`. -/
theorem cuspExtreme_isCausalLine {t : LinkType} (ht : t.IsCuspExtreme) (hC : C.HasType t) :
    C.IsCausalLine := by
  rw [isCausalLine_iff, hasType_iff.1 hC]
  obtain ⟨b, rfl | rfl⟩ := ht <;> exact ⟨by simp, fun h => h⟩

namespace DevData

/-- **The cuspidal / extreme BTZ-like HS-sphere** (N52 § 4): for a circle `C` of type
`t ∈ {cuspidal b, extremeBTZ b}` and every developing data `Δ`, `𝔢(L)` is a singular HS-surface
homeomorphic to `𝕊²`, causal, positive in both readings, whose singular set is the two apices
`p̄, −p̄`; the link at `p̄` is `C`, of type `t`, and the link at `−p̄` is `C.antipode`, of type
`t.antipode` (future cuspidal at `p̄` ↔ past extreme BTZ-like at `−p̄`, l.941). -/
theorem cuspExtreme_hsSphere (Δ : C.DevData) {t : LinkType} (ht : t.IsCuspExtreme)
    (hC : C.HasType t) :
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
      Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
      Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
      Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      Δ.suspStructure.IsApexLink (@BiSusp.south L C.nonempty) C.antipode ∧
      C.HasType t ∧ C.antipode.HasType t.antipode := by
  haveI := C.nonempty
  exact ⟨Δ.isSingularHSSurface, ⟨C.suspHomeomorph.trans hs2HomeomorphSph2⟩,
    cuspExtreme_isCausalLine ht hC Δ, (Δ.isPositive_iff).2 (cuspExtreme_isPositive ht hC),
    (Δ.isPositiveGlue_iff).2 (cuspExtreme_isPositiveGlue ht hC), BiSusp.poles_eq,
    Δ.isApexLink_north, Δ.isApexLink_south, hC, hC.antipode⟩

end DevData

end GammaLinkCircle

/-! ## 5. The instance -/

/-- **The four light-like degree-`0` HS-spheres, at a point of `∂ℍ²₊` and at a point of `∂ℍ²₋`**:
for each `b : Bool` there is a point `p` with `HS.region p = bdPiece b` such that, for each
`t ∈ {cuspidal b, extremeBTZ b}`, some circle `C` at `p` of type `t`, with developing data `Δ`,
has a suspension which is a causal positive (both readings) singular HS-surface homeomorphic to
`𝕊²` with exactly the two singular points `p̄, −p̄`. -/
theorem exists_cuspExtreme_hsSphere (b : Bool) :
    ∃ p : HS 2, HS.region p = bdPiece b ∧ ∀ t : LinkType, (t = .cuspidal b ∨ t = .extremeBTZ b) →
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        C.pt = p ∧ C.HasType t ∧
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧ Δ.suspStructure.IsPositiveGlue ∧
        Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  have hr := HS.region_eq_of_mem hp
  refine ⟨p, hr, fun t ht => ?_⟩
  obtain ⟨L, _, C, hCp, hC⟩ : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = p ∧ C.HasType t := by
    rcases ht with rfl | rfl
    · exact exists_hasType_cuspidal hr
    · exact exists_hasType_extremeBTZ hr
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, h2, h3, h4, h4', h5, -⟩ := Δ.cuspExtreme_hsSphere ⟨b, ht⟩ hC
  exact ⟨L, inferInstance, C, Δ, hCp, hC, h1, h2, h3, h4, h4', h5⟩

/-- **The instance requirement of N52 § 4**: all four light-like degree-`0` types, the future ones
(`.cuspidal true`, `.extremeBTZ true`) at a point of `∂ℍ²₊` and the past ones (`.cuspidal false`,
`.extremeBTZ false`) at a point of `∂ℍ²₋`, each with a causal positive singular HS-sphere. -/
theorem exists_cuspExtreme_hsSphere_bdPlus_bdMinus :
    (∃ p : HS 2, HS.region p = .bdPlus ∧
      ∀ t : LinkType, (t = .cuspidal true ∨ t = .extremeBTZ true) →
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          C.pt = p ∧ C.HasType t ∧
          IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
          Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧
          Δ.suspStructure.IsPositiveGlue ∧
          Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty}) ∧
    (∃ p : HS 2, HS.region p = .bdMinus ∧
      ∀ t : LinkType, (t = .cuspidal false ∨ t = .extremeBTZ false) →
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
          C.pt = p ∧ C.HasType t ∧
          IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
          Δ.suspStructure.IsCausal ∧ Δ.suspStructure.IsPositive ∧
          Δ.suspStructure.IsPositiveGlue ∧
          Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty}) :=
  ⟨exists_cuspExtreme_hsSphere true, exists_cuspExtreme_hsSphere false⟩

end GX
