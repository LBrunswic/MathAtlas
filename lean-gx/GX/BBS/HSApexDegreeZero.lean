import GX.BBS.LinkDeterminesOpposite
import GX.BBS.HSRegions
import GX.BBS.HSBTZSphere
import GX.BBS.LinkTypeMoved

/-!
# BBS l.850–853 in degree `0`: two links at `p̄` of one point lie in one piece of `HS²`, and the precedence of `dsPart` is a theorem

Target `T-bbs-apex-degree-zero-holonomy` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`). Route: `papers/bbs/NOTES-3+1.md`, N52 § 3. `papers/bbs/legacy/labeled/colI_v1.tex`,
l.850–853. No label is marked. Imports strict `GX.BBS` modules only (DEC-33).

> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## Main declarations

* **(1) The holonomy relation without `range D₀ = univ`.**
  `GX.SingularHSStructure.IsApexLink.exists_conj_hol`: two links at `p̄` of one point give developing
  data `Δ₁`, `Δ₂`, one `G ∈ SO₀(1,2)` and one `m ∈ ℤ` with `G ρ₁ = ρ₂ᵐ G` (the strict
  `GX.GammaLinkCircle.DevData.exists_conj_hol_of_isIso`, steps 1–5 of `apex_reading` and the deck
  step, which use neither `range D₀ = univ` nor `φ(p̄) = p̄′`).
* **(2) Fixed planes and degree `0`.** `GX.eq_one_of_apply_eq_self_of_linearIndependent`: an
  element of `SO₀(1,2)` fixing two linearly independent vectors is `1` (the plane they span meets
  `{t = 0}`, so it contains a space-like fixed vector `u`; then `GX.eq_one_of_apply_eq_self_of_deSitter`
  at `ū ∈ dS²`). `GX.GammaLinkCircle.DevData.hol_ne_one_of_degree_eq_zero`: a circle of degree `0` at a
  non-time-like point has `Δ.hol ≠ 1` for every developing data (with `Δ.hol = 1` a lift of the
  developing map is onto `ℝP̃¹` and translates by `2n`, while the type of degree `0` gives its
  lifted holonomy a fixed point, `GX.GammaLinkCircle.IsLiftedDev.exists_fixed_of_degree_eq_zero`).
* **(3) The ray.** `GX.smul_eq_or_eq_neg_of_conj`: `G ρ G⁻¹ = ρ′ᵐ` with `ρ ≠ 1` gives
  `G p = ±p′`; `GX.SingularHSStructure.IsApexLink.exists_conj_smul_eq_or_eq_neg` (two links at `p̄`,
  one of degree `0` at a non-time-like point); `…IsApexLink.mem_deSitter_iff`.
* **Beyond the dispatch (strict library assembled).** The sign is not open either:
  `GX.SingularHSStructure.IsApexLink.isIsoMoved` (any two links at `p̄` of one point are isomorphic
  through a move `B`, `B p₁ = p₂`, every degree and every kind; the strict
  `isIsoMoved_of_germIso_of_not_null` and `isIsoMoved_of_germIso_null_any`), hence
  `…IsApexLink.region_eq_all` (the same piece of `HS²`, all five pieces) and
  `…IsApexLink.linkType_eq` (the same type, `GX.GammaLinkCircle.IsIsoMoved.linkType_eq`): a
  point with a `.btzFuture` link at `p̄` has no `.btzPast` link there (N52 § 1, « exactly one »).
* **HSRegions SCOPE (a).** `GX.SingularHSStructure.mem_singPiece_iff_forall` (a singular point is
  in `singPiece P` iff it has a link at `p̄` and every such link is in `P`),
  `GX.SingularHSStructure.disjoint_singPiece`, and
  `GX.SingularHSStructure.IsApexLink.mem_deSitter_of_mem_dsPart`,
  `GX.SingularHSStructure.IsApexLink.minkQ_ne_zero_of_mem_dsPart`: a singular point of `dsPart`
  has every link at `p̄` at a point of `dS²`, none at a light-like point. The precedence that
  `dsPart` was given by definition is therefore never used.
* **Instances.** `GX.exists_btz_dsPart_isoBasePt`: the apex `p̄` of the BTZ-like sphere of
  `exists_btz_hsSphere_isoBasePt` lies in `dsPart`, every link at `p̄` is at a point of `dS²` and
  has non-trivial holonomy for every developing data and the type `t` (this inhabits the
  hypotheses of `exists_conj_smul_eq_or_eq_neg`: two links at `p̄`, degree `0`, a de Sitter point);
  `GX.exists_conj_hol_identity_germ`: for the
  identity germ, `(G, m) = (1, 1)` satisfies (1).

## Hypothesis checklist

| N52 § 3 / BBS | here |
|---|---|
| (1) « under the other hypotheses of `apex_reading` » | ✓ weakened: only `hN` and `IsIso` (strict `exists_conj_hol_of_isIso`) |
| (2) « fixes no two linearly independent vectors » | ✓ `eq_one_of_apply_eq_self_of_linearIndependent` |
| (2) « degree `0` at a non-time-like point: `Δ.hol ≠ 1` » | ✓ every `Δ` |
| (3) « `G • C₁.pt` is `C₂.pt` or `−C₂.pt` » | ✓ for the `G` of (1) |
| (3) « `C₁.pt ∈ dS² ↔ C₂.pt ∈ dS²` » | ✓ every degree (no degree hypothesis) |
| « Not asked: the sign » | ✓ beyond: `IsApexLink.isIsoMoved` (some move `B` with `B p₁ = p₂`), `IsApexLink.linkType_eq` |

All proved, 0 `sorry`, no axiom.

## SCOPE (disclosed)

* **(a)** The sign `G p = p′` is proved for *some* `G ∈ SO₀(1,2)` (`IsApexLink.isIsoMoved`, from the
  strict LinkDetermines chain), not for the particular `G` of (1); for that `G`, `G p = ±p′` is what
  (3) gives.
* **(b)** Nothing here edits `GX.BBS.HSRegions`: its `dsPart` keeps the definition with
  precedence, and the theorems above show the precedence is never exercised.
* **(c)** The dichotomy and the sign were already consequences of the strict
  `GX.BBS.LinkDeterminesTimelike` (`sign_minkQ_eq_of_germIso`) and `GX.BBS.LinkDeterminesOpposite`
  (`region_eq_of_germIso`, `isIsoMoved_of_germIso_null_any`), stated for germs of apices; the
  SCOPE (a) of `GX.BBS.HSApexDegree` and of `GX.BBS.HSRegions` do not draw on them.
  This file states them for links at `p̄` of one point and proves N52 § 3's own route beside them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. An element of `SO₀(1,2)` fixing a plane is `1` -/

/-- **An element of `SO₀(1,2)` fixing two linearly independent vectors is `1`** (N52 § 3). -/
theorem eq_one_of_apply_eq_self_of_linearIndependent {A : Causal.Flat.lorentz 2} {v w : 𝕄}
    (hvw : LinearIndependent ℝ ![v, w]) (hv : (A : 𝕄 ≃ₗ[ℝ] 𝕄) v = v)
    (hw : (A : 𝕄 ≃ₗ[ℝ] 𝕄) w = w) : A = 1 := by
  set A' : 𝕄 ≃ₗ[ℝ] 𝕄 := (A : 𝕄 ≃ₗ[ℝ] 𝕄)
  rw [LinearIndependent.pair_iff] at hvw
  have hv0 : v ≠ 0 := fun h => by
    have := hvw 1 0 (by rw [h]; simp)
    exact one_ne_zero this.1
  -- a space-like vector `u` of the plane: `u.1 = 0`
  obtain ⟨a, b, hab, hu1⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • v + b • w).1 = 0 := by
    by_cases h0 : v.1 = 0 ∧ w.1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0.1]⟩
    · refine ⟨w.1, -v.1, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        exact h0 ⟨by simpa using hc.2, hc.1⟩
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        ring
  set u : 𝕄 := a • v + b • w with hu
  have hu0 : u ≠ 0 := fun h => by
    have := hvw a b h
    rcases hab with h' | h'
    · exact h' this.1
    · exact h' this.2
  have hAu : A' u = u := by rw [hu, map_add, map_smul, map_smul, hv, hw]
  have hu2 : u.2 ≠ 0 := fun h => hu0 (Prod.ext hu1 h)
  have hQu : 0 < Causal.Flat.minkQ u := by
    have h2 := norm_pos_iff.2 hu2
    simp only [Causal.Flat.minkQ, hu1]
    nlinarith
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu0
  let q : HS 2 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self hu0)⟩
  have hq : q ∈ HS.piece 2 .deSitter := by
    show 0 < Causal.Flat.minkQ (‖u‖⁻¹ • u)
    rw [Causal.Flat.minkQ_smul]
    exact mul_pos (pow_pos (inv_pos.2 hn) 2) hQu
  have hAq : A' (q : 𝕄) = q := by
    show A' (‖u‖⁻¹ • u) = ‖u‖⁻¹ • u
    rw [map_smul, hAu]
  let B : GammaP q := ⟨A, hAq⟩
  have key : ∀ y : 𝕄, A' y = y → tpMk q y ≠ 0 → A = 1 := fun y hy hy0 => by
    have := eq_one_of_apply_eq_self_of_deSitter hq (A := B) hy hy0
    exact congrArg Subtype.val this
  by_cases hv' : tpMk q v = 0
  · refine key w hw fun hw' => ?_
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff q).1 hv'
    obtain ⟨d, hd⟩ := (tpMk_eq_zero_iff q).1 hw'
    have e1 : d • v = (d * c) • (q : 𝕄) := by rw [hc, smul_smul]
    have e2 : c • w = (d * c) • (q : 𝕄) := by rw [hd, smul_smul, mul_comm]
    have h3 := hvw d (-c) (by rw [neg_smul, e1, e2, add_neg_cancel])
    have hc0 : c = 0 := neg_eq_zero.1 h3.2
    exact hv0 (by rw [hc, hc0, zero_smul])
  · exact key v hv hv'

/-- **A conjugacy `G ρ G⁻¹ = ρ′ᵐ` with `ρ ≠ 1` moves `p` to `±p′`** (N52 § 3): `ρ′ᵐ` fixes the
vectors `G p` and `p′`, so they are linearly dependent. -/
theorem smul_eq_or_eq_neg_of_conj {p p' : HS 2} {ρ : GammaP p} {ρ' : GammaP p'}
    {G : Causal.Flat.lorentz 2} {m : ℤ}
    (hG : G * (ρ : Causal.Flat.lorentz 2) * G⁻¹ = ((ρ' ^ m : GammaP p') : Causal.Flat.lorentz 2))
    (hρ : ρ ≠ 1) : G • p = p' ∨ G • p = -p' := by
  set X : Causal.Flat.lorentz 2 := ((ρ' ^ m : GammaP p') : Causal.Flat.lorentz 2)
  have e : X * G = G * (ρ : Causal.Flat.lorentz 2) := by rw [← hG, inv_mul_cancel_right]
  have hX1 : (X : 𝕄 ≃ₗ[ℝ] 𝕄) ((G : 𝕄 ≃ₗ[ℝ] 𝕄) p) = (G : 𝕄 ≃ₗ[ℝ] 𝕄) p := by
    have h1 := congrArg (fun Y : Causal.Flat.lorentz 2 => (Y : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄)) e
    simp only [lorentz_mul_apply, gammaP_coe_apply_pt] at h1
    exact h1
  have hX2 : (X : 𝕄 ≃ₗ[ℝ] 𝕄) (p' : 𝕄) = p' := gammaP_coe_apply_pt _
  by_cases hli : LinearIndependent ℝ ![(G : 𝕄 ≃ₗ[ℝ] 𝕄) p, (p' : 𝕄)]
  · exfalso
    apply hρ
    have hX := eq_one_of_apply_eq_self_of_linearIndependent hli hX1 hX2
    rw [hX, one_mul] at e
    have h2 : (ρ : Causal.Flat.lorentz 2) = 1 := by
      have := congrArg (G⁻¹ * ·) e
      simp only [inv_mul_cancel, inv_mul_cancel_left] at this
      exact this.symm
    exact Subtype.ext h2
  · rw [LinearIndependent.pair_iff] at hli
    push Not at hli
    obtain ⟨s, t, hst, hne⟩ := hli
    have hp0 := raySphere_ne_zero p'
    have hGp0 : (G : 𝕄 ≃ₗ[ℝ] 𝕄) p ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p)
    have hs : s ≠ 0 := by
      intro hs
      rw [hs, zero_smul, zero_add] at hst
      exact hp0 ((smul_eq_zero.1 hst).resolve_left (hne hs))
    set c : ℝ := -t / s
    have hGp : (G : 𝕄 ≃ₗ[ℝ] 𝕄) p = c • (p' : 𝕄) := by
      have h1 : s • (G : 𝕄 ≃ₗ[ℝ] 𝕄) p = -(t • (p' : 𝕄)) := eq_neg_of_add_eq_zero_left hst
      have h2 := congrArg (s⁻¹ • ·) h1
      simp only [smul_smul, inv_mul_cancel₀ hs, one_smul, smul_neg] at h2
      rw [h2, ← neg_smul, show -(s⁻¹ * t) = c by
        show -(s⁻¹ * t) = -t / s
        rw [neg_div, div_eq_inv_mul]]
    have hc0 : c ≠ 0 := fun h => hGp0 (by rw [hGp, h, zero_smul])
    have hcoe : ((G • p : HS 2) : 𝕄) = (|c|⁻¹ * c) • (p' : 𝕄) := by
      rw [coe_hs_smul, hGp, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs, smul_smul]
    rcases lt_or_gt_of_ne hc0 with hc | hc
    · right
      apply Subtype.ext
      rw [hcoe, coe_neg_sphere, abs_of_neg hc, show (-c)⁻¹ * c = -1 by field_simp, neg_one_smul]
    · left
      apply Subtype.ext
      rw [hcoe, abs_of_pos hc, inv_mul_cancel₀ hc.ne', one_smul]

/-! ## 2. Degree `0` at a non-time-like point: non-trivial holonomy -/

namespace GammaLinkCircle

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The lifted holonomy of a circle of degree `0` at a non-time-like point has a fixed point**,
on every oriented lifted developing pair. -/
theorem IsLiftedDev.exists_fixed_of_degree_eq_zero {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}
    (h : C.IsLiftedDev θ E D f) (hk : C.linkType.degree = 0)
    (hp : ¬ Causal.Flat.minkQ (C.pt : 𝕄) < 0) : ∃ x, f x = x := by
  have ht := C.hasType_linkType.pairType hθ h
  generalize C.linkType = t at ht hk
  rcases t with ⟨_ | _, a⟩ | _ | _ | _ | (_ | _) | (_ | _) | ⟨_ | _, k⟩ | ⟨b, _ | _, k⟩ | k
  · exact absurd (minkQ_lt_zero_of_mem_hypPiece (b := false) (HS.mem_piece_iff_region.2 ht.1)) hp
  · exact absurd (minkQ_lt_zero_of_mem_hypPiece (b := true) (HS.mem_piece_iff_region.2 ht.1)) hp
  all_goals first
    | exact ht.2.2.1
    | (have hk0 : k = 0 := hk
       exact absurd ht.2.1 (by rw [hk0]; norm_num))
    | (have hk0 : k = 0 := hk
       exact ⟨0, by rw [ht.2.2, hk0, zpow_zero]; exact GTilde.one_apply 0⟩)

/-- **A circle of degree `0` at a non-time-like point has non-trivial holonomy**, for every
developing data (N52 § 3). -/
theorem DevData.hol_ne_one_of_degree_eq_zero (Δ : C.DevData) (hk : C.linkType.degree = 0)
    (hp : ¬ Causal.Flat.minkQ (C.pt : 𝕄) < 0) : Δ.hol ≠ 1 := by
  intro h1
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  obtain ⟨n, hn⟩ := linkCover_lift_eq (p := C.pt) (θ := θ) (hDc.comp (continuous_add_const 1))
    hDc (fun s => by
      simp only [Function.comp_apply]
      rw [hD, hD, Δ.d_add_one, h1, one_smul])
  have hn' : ∀ s, D (s + 1) = D s + 2 * n := fun s => hn s
  have key : ∀ {E' : ℝ → L} {D' : ℝ → ℝ} {f' : GTilde} (m : ℤ), C.IsLiftedDev θ E' D' f' →
      (∀ s, D' (s + 1) = D' s + 2 * m) → False := by
    intro E' D' f' m h' hm
    obtain ⟨x₀, hx₀⟩ := h'.exists_fixed_of_degree_eq_zero hθ hk hp
    have hm0 : 2 * m ≠ 0 := by
      intro h0
      have h2 := h'.lt_apply 0
      rw [← h'.2.2.2.2 0, hm 0] at h2
      have h3 : (2 : ℝ) * m = 0 := by exact_mod_cast h0
      linarith
    obtain ⟨s, hs⟩ := surjective_of_add_int h'.2.1 hm0 (fun r => by rw [hm]; push_cast; ring) x₀
    have h2 := h'.lt_apply s
    rw [hs, hx₀] at h2
    exact lt_irrefl _ h2
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · exact key n h hn'
  · refine key (-n) h fun s => ?_
    have h2 := hn' (-(s + 1))
    rw [show -(s + 1) + 1 = -s by ring] at h2
    simp only [Function.comp_apply]
    push_cast
    linarith

end GammaLinkCircle

/-! ## 3. Two links at `p̄` of one point -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}
  {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂] {C₁ : GammaLinkCircle L₁}
  {C₂ : GammaLinkCircle L₂}

/-- **Two links at `p̄` of one point have HS-isomorphic apex germs.** -/
theorem IsApexLink.germIso_north (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    haveI := C₁.nonempty; haveI := C₂.nonempty
    ∃ (Δ₁ : C₁.DevData) (Δ₂ : C₂.DevData),
      Δ₁.suspStructure.GermIso (BiSusp.north L₁) Δ₂.suspStructure (BiSusp.north L₂) := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  exact ⟨Δ₁, Δ₂, φ, hN, BiSusp.eq_north_of_ht h0, hφ⟩

/-- **(1) The holonomy relation** (N52 § 3): two links at `p̄` of one point carry developing data
`Δ₁`, `Δ₂`, some `G ∈ SO₀(1,2)` and some `m ∈ ℤ` with `G ρ₁ = ρ₂ᵐ G`. No degree hypothesis. -/
theorem IsApexLink.exists_conj_hol (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    ∃ (Δ₁ : C₁.DevData) (Δ₂ : C₂.DevData) (G : Causal.Flat.lorentz 2) (m : ℤ),
      G * (Δ₁.hol : Causal.Flat.lorentz 2) =
        ((Δ₂.hol ^ m : GammaP C₂.pt) : Causal.Flat.lorentz 2) * G := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, -⟩ := h₁.exists_isIso_north h₂
  obtain ⟨G, m, hG⟩ := Δ₁.exists_conj_hol_of_isIso Δ₂ hN hφ
  exact ⟨Δ₁, Δ₂, G, m, by rw [← hG, inv_mul_cancel_right]⟩

/-- **(3) The ray** (N52 § 3): for two links at `p̄` of one point, the first of degree `0` at a
non-time-like point, the `G` of the holonomy relation sends `p₁` to `p₂` or `−p₂`. -/
theorem IsApexLink.exists_conj_smul_eq_or_eq_neg (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hk : C₁.linkType.degree = 0)
    (hp : ¬ Causal.Flat.minkQ (C₁.pt : 𝕄) < 0) :
    ∃ (Δ₁ : C₁.DevData) (Δ₂ : C₂.DevData) (G : Causal.Flat.lorentz 2) (m : ℤ),
      G * (Δ₁.hol : Causal.Flat.lorentz 2) =
        ((Δ₂.hol ^ m : GammaP C₂.pt) : Causal.Flat.lorentz 2) * G ∧
      (G • C₁.pt = C₂.pt ∨ G • C₁.pt = -C₂.pt) := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, -⟩ := h₁.exists_isIso_north h₂
  obtain ⟨G, m, hG⟩ := Δ₁.exists_conj_hol_of_isIso Δ₂ hN hφ
  exact ⟨Δ₁, Δ₂, G, m, by rw [← hG, inv_mul_cancel_right],
    smul_eq_or_eq_neg_of_conj hG (Δ₁.hol_ne_one_of_degree_eq_zero hk hp)⟩

/-- **Two links at `p̄` of one point are isomorphic through a move** (every degree, every kind;
the strict converse of l.850–853 on the germs of `IsApexLink.germIso`). -/
theorem IsApexLink.isIsoMoved (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    C₁.IsIsoMoved C₂ := by
  obtain ⟨Δ₁, Δ₂, h⟩ := h₁.germIso_north h₂
  by_cases hn : Causal.Flat.minkQ (C₁.pt : 𝕄) = 0 ∧ Causal.Flat.minkQ (C₂.pt : 𝕄) = 0
  · exact Δ₁.isIsoMoved_of_germIso_null_any Δ₂ h hn.1 hn.2
  · exact Δ₁.isIsoMoved_of_germIso_of_not_null Δ₂ h hn

/-- **Two links at `p̄` of one point have the same type** (`GX.LinkType`; in particular a point
with a `.btzFuture` link at `p̄` has no `.btzPast` link there, N52 § 1 « exactly one »). -/
theorem IsApexLink.linkType_eq (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    C₂.linkType = C₁.linkType :=
  (h₁.isIsoMoved h₂).linkType_eq

/-- **Two links at `p̄` of one point lie in the same piece of `HS²`** (all five pieces; HSRegions'
`IsApexLink.region_eq` needed one of them time-like). -/
theorem IsApexLink.region_eq_all (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    HS.region C₂.pt = HS.region C₁.pt := by
  obtain ⟨Δ₁, Δ₂, h⟩ := h₁.germIso_north h₂
  exact Δ₁.region_eq_of_germIso Δ₂ h

/-- **(3) Two links at `p̄` of one point: one at a point of `dS²` iff the other** (N52 § 3, every
degree). -/
theorem IsApexLink.mem_deSitter_iff (h₁ : A.IsApexLink x C₁) (h₂ : A.IsApexLink x C₂) :
    C₁.pt ∈ HS.piece 2 .deSitter ↔ C₂.pt ∈ HS.piece 2 .deSitter := by
  rw [HS.mem_piece_iff_region, HS.mem_piece_iff_region, h₁.region_eq_all h₂]

/-- **A singular point is in `singPiece P` iff it has a link at `p̄` and every link at `p̄` is in
`P`.** -/
theorem mem_singPiece_iff_forall {P : HSPiece} :
    x ∈ A.singPiece P ↔
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C) ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C →
          C.pt ∈ HS.piece 2 P := by
  constructor
  · rintro ⟨L, _, C, hC, hp⟩
    refine ⟨⟨L, inferInstance, C, hC⟩, fun L' _ C' hC' => ?_⟩
    rw [HS.mem_piece_iff_region, hC.region_eq_all hC', HS.region_eq_of_mem hp]
  · rintro ⟨⟨L, _, C, hC⟩, h⟩
    exact ⟨L, inferInstance, C, hC, h L inferInstance C hC⟩

/-- **The `singPiece`s of distinct pieces are disjoint.** -/
theorem disjoint_singPiece {P Q : HSPiece} (hPQ : P ≠ Q) :
    Disjoint (A.singPiece P) (A.singPiece Q) := by
  refine Set.disjoint_left.2 fun y h₁ h₂ => hPQ ?_
  obtain ⟨L, _, C, hC, hp⟩ := h₁
  obtain ⟨L', _, C', hC', hq⟩ := h₂
  rw [← HS.region_eq_of_mem hp, ← HS.region_eq_of_mem hq]
  exact (hC.region_eq_all hC').symm

/-- **HSRegions SCOPE (a) settled**: every link at `p̄` of a singular point of `dS²(Σ)` is at a
point of `dS²`. -/
theorem IsApexLink.mem_deSitter_of_mem_dsPart {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hx : x ∈ A.dsPart) (hC : A.IsApexLink x C) :
    C.pt ∈ HS.piece 2 .deSitter := by
  rcases hx with hx | hx
  · exact absurd hC.mem_sing (A.mem_regDeSitter_iff.1 hx).1
  · obtain ⟨L', _, C', hC', hp⟩ := hx
    exact (hC'.mem_deSitter_iff hC).1 hp

/-- **A (degree-`0`) singular point of `dS²(Σ)` has no link at `p̄` at a light-like point.** -/
theorem IsApexLink.minkQ_ne_zero_of_mem_dsPart {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (hx : x ∈ A.dsPart) (hC : A.IsApexLink x C) :
    Causal.Flat.minkQ (C.pt : 𝕄) ≠ 0 := by
  intro h0
  have h1 : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hC.mem_deSitter_of_mem_dsPart hx
  exact h1.ne' h0

end SingularHSStructure

/-! ## 4. Instances -/

/-- **Instance of (1) on the identity germ**: for every circle and developing data, `L` is a link of
`p̄` in `𝔢(L)`, and `(G, m) = (1, 1)` satisfies the holonomy relation. -/
theorem exists_conj_hol_identity_germ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) :
    haveI := C.nonempty
    Δ.suspStructure.IsApexLink (BiSusp.north L) C ∧
      (1 : Causal.Flat.lorentz 2) * (Δ.hol : Causal.Flat.lorentz 2) =
        ((Δ.hol ^ (1 : ℤ) : GammaP C.pt) : Causal.Flat.lorentz 2) * 1 := by
  haveI := C.nonempty
  exact ⟨Δ.isApexLink_north, by rw [zpow_one, one_mul, mul_one]⟩

/-- **Instance: the apex of the BTZ-like sphere at `isoBasePt`.** For each BTZ-like type, the
circle `C` of `exists_btz_hsSphere_isoBasePt` has degree `0` at the de Sitter point `isoBasePt`,
non-trivial holonomy for every developing data, its apex `p̄` lies in `dS²(𝔢(L))`, and every link
at `p̄` of `𝔢(L)` is at a point of `dS²` and has the type `t`. -/
theorem exists_btz_dsPart_isoBasePt (t : LinkType) (ht : t = .btzPast ∨ t = .btzFuture) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType t ∧ C.linkType.degree = 0 ∧
      (∀ Δ' : C.DevData, Δ'.hol ≠ 1) ∧
      BiSusp.north L ∈ Δ.suspStructure.dsPart ∧
      ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
        Δ.suspStructure.IsApexLink (BiSusp.north L) C' →
          C'.pt ∈ HS.piece 2 .deSitter ∧ C'.linkType = t := by
  obtain ⟨L, _, C, Δ, hCp, hC, -, -, -, -, -, -⟩ := exists_btz_hsSphere_isoBasePt t ht
  haveI := C.nonempty
  have hdS : C.pt ∈ HS.piece 2 .deSitter := hCp ▸ SingularHSStructure.isoBasePt_mem
  have hnt : ¬ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := not_lt.2 (le_of_lt hdS)
  have hlt : C.linkType = t := C.hasType_linkType.unique hC
  have hk : C.linkType.degree = 0 := by rw [hlt]; rcases ht with rfl | rfl <;> rfl
  have hN : Δ.suspStructure.IsApexLink (BiSusp.north L) C := Δ.isApexLink_north
  refine ⟨L, inferInstance, C, Δ, hCp, hC, hk, fun Δ' => Δ'.hol_ne_one_of_degree_eq_zero hk hnt,
    Or.inr ⟨L, inferInstance, C, hN, hdS⟩, fun L' _ C' hC' => ?_⟩
  exact ⟨(hN.mem_deSitter_iff hC').1 hdS, (hN.linkType_eq hC').trans hlt⟩

end GX
