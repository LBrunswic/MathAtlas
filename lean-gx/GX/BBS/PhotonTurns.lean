import GX.BBS.PositiveDeflection

/-!
# BBS § 3.7: the wedge turning `k` times around a light-like line, read on the link

Target `T-bbs-photon-turns` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 2). Source
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms. Imports the strict
`GX.BBS.PositiveDeflection` only.

* **`bbsrem:case_tachyons_see_remark`** (marked under DEC-227, DEC-250 (a), DEC-258 (b) and DEC-329, with
  `GX.bbsrem_degk_link_hs`) — `colI_v1.tex:1466` — read on the link as `bbsrem:degk` is:
  `GX.exists_photon_link_turns`, at every light-like `p` and for every `k ≥ 1`; `GX.photon_wedge_turns`
  for every wedge whose arc of directions contains no direction tangent to `∂ℍ²±`. The first sentence of
  `bbsrem:degk` at a light-like `p` (every singularity of degree `2k` is the `k`-fold cover of one of
  degree `2`) is `GX.bbsrem_degk_link_hs`, in `GX.BBS.HSDegree`.

> As in the case of tachyons (see Remark~\ref{rk:degk}) one can construct light-like singularities
> of any degree $2k$ by considering a wedge turning $k$ times around $c$ before glueing its
> boundaries. (l.1467–1469)
>
> Glue the boundaries $P_1$ and $P_2$ of the component $D$ of $\uAdS_3 \setminus (P_1 \cup P_2)$
> containing the future of $c$ by an isometry of $\uAdS_3$ fixing every point in $c$ (and in $c_+$)
> [...] (l.1425–1426)
>
> space-like singularity of any (even) degree $2k$ can be constructed as $k$-branched cover of a
> space-like singularity of degree $2$. In other words, they are obtained by identifying $P_1$ and
> $P_2$, but now seen as the boundaries of a wedge turning $k$ times around $c$. (l.1334–1336)

## The remark, clause by clause

| l.1467–1469 | carried by |
|---|---|
| « As in the case of tachyons (see Remark degk) » | the definition and the theorems of that remark, `GX.GammaLinkCircle.IsWedgeLinkTurns`, `….factor`, `….cover`, `GX.exists_isWedgeLinkTurns`, which hold at every `p` with `0 ≤ Q(p)` (`GX.BBS.PositiveDeflection`) |
| « one can construct » | existence: `GX.exists_photon_link_turns` |
| « light-like singularities » | `Q(p) = 0`; `L` is not regular and the factor `g` of its lifted holonomy is parabolic, with a fixed point |
| « of any degree `2k` » | every `k ≥ 1`; the lifted holonomy is `δ^{2k} g` |
| « a wedge turning `k` times around `c` » | the kept arc `[b, a + 2k]` of `ℝP̃¹` (`IsWedgeLinkTurns`), over the ends `P₁`, `P₂` of the arc `[a, b]` |
| « before glueing its boundaries » | the ends of `[b, a + 2k]` are glued by `h ∈ Γ_p`, which sends the direction of `b` to that of `a` |

New here: the wedge turning `k` times at a light-like `p`. The definition and the general theorems are in
`GX.BBS.PositiveDeflection`; light-like wedges turning once are also in `GX.BBS.AdSPhotonLine`.

## Main declarations

* `GX.GammaP.existsUnique_smul_eq_of_null`: at a light-like `p`, two directions `σ`, `τ` with `B(p, σ)`
  and `B(p, τ)` not zero and of one sign are carried one to the other by exactly one element of `Γ_p`.
* `GX.existsUnique_photon_wedge_isometry`: the gluing isometry of a wedge exists and is unique.
* `GX.photon_wedge_moved_iff`: for `a < b` and `h` sending the direction of `b` to that of `a`, `h` fixes no
  direction of `[a, b]`, the hypothesis of the theorems of `GX.BBS.PositiveDeflection`, iff no direction
  of `[a, b]` is tangent to `∂ℍ²±`.
* `GX.photon_wedge_turns`: the construction, for every such wedge, every oriented `θ` and every `k ≥ 1`.
* `GX.exists_photon_wedge`: such a wedge exists at every light-like `p`, inside `i⁺(ℓ(p))` for
  `p ∈ ∂ℍ²₊` and inside `i⁻(ℓ(p))` for `p ∈ ∂ℍ²₋`.
* `GX.exists_photon_link_turns`: the remark. The instance `GX.photon_turns_instance`: `p = [(1, 1, 0)]`
  and its antipode, `k = 3`.

## Hypothesis checklist

| BBS | here |
|---|---|
| the light-like geodesic `c` (l.1409) | ⚠ read on its link: every `p : HS 2` with `Q(p) = 0`, in `∂ℍ²₊` or in `∂ℍ²₋` |
| `P₁`, `P₂` (l.1412–1423) | ⚠ read: the directions of `a` and `b`, `a < b`, any arc `[a, b]` with no direction tangent to `∂ℍ²±`; in `GX.exists_photon_link_turns` the arc lies in `i⁺(ℓ(p))`, resp. `i⁻(ℓ(p))` |
| « the component `D` [...] containing the future of `c` » (l.1425–1426) | ⚠ read: the arc kept is the one outside `[a, b]`. As printed the clause holds for no component (`GX.IsAdsPhotonData.future_not_subset`, `GX.BBS.AdSPhotonData`) |
| « an isometry [...] fixing every point in `c` » (l.1426) | ✓ `h ∈ Γ_p`, not chosen: the only one that sends the direction of `b` to that of `a` |
| « a wedge turning `k` times » (l.1468) | ⚠ read: DEC-258 (b), as for `bbsrem:degk` |
| « any degree `2k` » (l.1468) | ✓ `k ≥ 1` |

## SCOPE (disclosed)

* **(a) On the link.** The surgery is read on the link of the line (DEC-250 (a)). The singular
  AdS-spacetime glued from a wedge turning `k` times is not built, here or for `bbsrem:degk`. That the
  arc `[a, b]` can be that of the wedge between two given time-like planes through `c` is not stated here;
  for one turn that link is `GX.adsPhoton_lines_signs` (`GX.BBS.AdSPhotonLine`), and the glued
  spacetime `GX.adsPhotonSpace_singular` (`GX.BBS.AdSPhotonSingular`).
* **(b) A construction, not a classification.** The remark says that one can construct light-like
  singularities of every degree `2k` in this way. It does not say that each one is obtained so, and
  neither does this file. In the reading of DEC-258 (b), where the wedge removed has `a < b`, every link
  obtained is `IsPositiveGlue` (`GX.GammaLinkCircle.IsWedgeLinkTurns.lightlike`), while circles of the
  other sign exist in every degree `2k` (`GX.exists_lightlike_degree_two_mul`).
* **(c) The cover.** « `k`-branched cover » is a phrase of `bbsrem:degk` (l.1334), not of this remark. What
  is proved: `L` is a `k`-sheeted cover, by a `(Γ_p, ℓ(p))`-morphism, of the link `L₁` of a wedge
  `[a₁, b] ⊆ [a, b]` turning once, glued by `ρ₁` with `ρ₁ᵏ = h`, and not by `h` itself; the map of the
  suspensions is a morphism and a branched covering in the sense of `GX.IsBranchedCovering`, and for
  `k ≥ 2` its branching locus is the set of the two apices.
* **(d) The sign is not in the remark.** `IsPositiveGlue` is an extra clause, in the convention of record
  (DEC-250 (b)). The sign in the literal reading of l.917–921 is the opposite one, and is not the one meant
  (OQ-179, DEC-388). The remark does not depend on it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open HSCheminsing

/-! ## 1. The gluing isometry of a wedge -/

/-- **`Γ_p` is simply transitive on each side of the tangent directions**, at a light-like `p`: if
`B(p, σ)` and `B(p, τ)` are not zero and have the same sign, there is exactly one `A ∈ Γ_p` with
`A • σ = τ`. -/
theorem GammaP.existsUnique_smul_eq_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    {σ τ : Link p} (h : 0 < nullPairing p σ * nullPairing p τ) :
    ∃! A : GammaP p, A • σ = τ := by
  have hσ : nullPairing p (σ : TpHS p) ≠ 0 := fun e => by rw [e, zero_mul] at h; exact h.false
  have hτ : nullPairing p (τ : TpHS p) ≠ 0 := fun e => by rw [e, mul_zero] at h; exact h.false
  have hp1 := norm_snd_of_null hp
  have hj0 : nullPairing p (tpMk p (jVec p)) = 0 := by
    rw [nullPairing_mk p hp]; exact (GammaP.nullFrame hp).2
  set c := nullPairing p (σ : TpHS p) / nullPairing p (τ : TpHS p) with hc
  have hc0 : 0 < c := by
    rw [hc, div_eq_mul_inv]
    have : nullPairing p (σ : TpHS p) * (nullPairing p (τ : TpHS p))⁻¹ =
        (nullPairing p σ * nullPairing p τ) * ((nullPairing p (τ : TpHS p))⁻¹) ^ 2 := by
      field_simp
    rw [this]; positivity
  obtain ⟨r, hr⟩ := GammaP.eq_smul_of_nullPairing_eq_zero hp (tpMk_jVec_ne_zero p hp1) hj0
    (z := c • (τ : TpHS p) - σ) (by
      rw [map_sub, map_smul, smul_eq_mul, hc, div_mul_cancel₀ _ hτ, sub_self])
  have hw : tpMk p (liftT p σ) = σ := tpMk_liftT p σ
  set w := liftT p σ
  have hBw : Causal.Flat.minkB w (p : 𝕄) ≠ 0 := by
    rw [Causal.Flat.minkB_comm, ← nullPairing_mk p hp, hw]; exact hσ
  have hA : GammaP.nullBoost hp (r / Causal.Flat.minkB w (p : 𝕄)) • σ = τ := by
    rw [gammaP_smul_def, linRaySmul_eq_iff]
    refine ⟨c, hc0, ?_⟩
    have e : c • (τ : TpHS p) = σ + r • tpMk p (jVec p) := by rw [← hr]; abel
    rw [e, ← hw]
    show tpMk p ((((GammaP.nullBoost hp _ : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) = _
    rw [GammaP.nullBoost_apply, Causal.Flat.nullRotLin_apply, div_mul_cancel₀ r hBw]
    rw [show tpMk p w + r • tpMk p (jVec p) = tpMk p (w + r • jVec p) by
      show _ = (ℝ ∙ (p : 𝕄)).mkQ (w + r • jVec p)
      rw [map_add, map_smul]; rfl]
    exact (tpMk_eq_tpMk_iff p).2 ⟨_, rfl⟩
  refine ⟨_, hA, fun B hB => ?_⟩
  by_contra hne
  have h1 : (GammaP.nullBoost hp (r / Causal.Flat.minkB w (p : 𝕄)))⁻¹ * B ≠ 1 :=
    fun e => hne (inv_mul_eq_one.1 e).symm
  exact hσ ((GammaP.smul_eq_iff_of_null hp h1 σ).1 (by rw [mul_smul, hB, inv_smul_eq_iff, hA]))

namespace PhotonTurns

/-- On an arc of `ℝP̃¹` that contains no tangent direction, `B(p, ·)` keeps its sign. -/
theorem nullPairing_mul_pos {p : HS 2} (θ : TpHS p ≃ₗ[ℝ] ℂ) {a b : ℝ}
    (hside : ∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) :
    0 < nullPairing p (linkCover p θ s) * nullPairing p (linkCover p θ t) := by
  have hc : Continuous fun u => nullPairing p (linkCover p θ u : TpHS p) :=
    (continuous_nullPairing p).comp (isCoveringMap_linkCover p θ).continuous
  by_contra hcon
  have h0 : (0 : ℝ) ∈ uIcc (nullPairing p (linkCover p θ s : TpHS p))
      (nullPairing p (linkCover p θ t : TpHS p)) := by
    rw [mem_uIcc]
    rcases le_total 0 (nullPairing p (linkCover p θ s : TpHS p)) with h1 | h1 <;>
    rcases le_total 0 (nullPairing p (linkCover p θ t : TpHS p)) with h2 | h2
    · rcases h1.lt_or_eq with h1' | h1'
      · rcases h2.lt_or_eq with h2' | h2'
        · exact absurd (mul_pos h1' h2') hcon
        · exact Or.inr ⟨h2'.ge, h1⟩
      · exact Or.inl ⟨h1'.ge, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h1, h2⟩
    · rcases h1.lt_or_eq with h1' | h1'
      · rcases h2.lt_or_eq with h2' | h2'
        · exact absurd (mul_pos_of_neg_of_neg h1' h2') hcon
        · exact Or.inl ⟨h1, h2'.ge⟩
      · exact Or.inr ⟨h2, h1'.ge⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hc.continuousOn h0
  exact hside u (ordConnected_Icc.uIcc_subset hs ht hu) hu0

end PhotonTurns

open PhotonTurns

/-- **The gluing isometry of a light-like wedge** (l.1425–1426, « by an isometry [...] fixing every
point in `c` », on the link): at a light-like `p`, if no direction of the arc `[a, b]` is tangent to
`∂ℍ²±`, exactly one `h ∈ Γ_p` sends the direction of `b` to that of `a`. -/
theorem existsUnique_photon_wedge_isometry {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (θ : TpHS p ≃ₗ[ℝ] ℂ) {a b : ℝ} (hab : a ≤ b)
    (hside : ∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p) :
    ∃! h : GammaP p, h • linkCover p θ b = linkCover p θ a :=
  GammaP.existsUnique_smul_eq_of_null hp
    (nullPairing_mul_pos θ hside ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩)

/-- **The two forms of the condition on the wedge agree**: at a light-like `p`, for `a < b` and
`h ∈ Γ_p` sending the direction of `b` to that of `a`, `h` fixes no direction of `[a, b]` iff
`[a, b]` contains no direction tangent to `∂ℍ²±`. -/
theorem photon_wedge_moved_iff {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (θ : TpHS p ≃ₗ[ℝ] ℂ) {a b : ℝ} (hab : a < b) {h : GammaP p}
    (hh : h • linkCover p θ b = linkCover p θ a) :
    (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ↔
      ∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p := by
  refine ⟨fun H t ht hn => H t ht (smul_eq_of_null hp hn h), fun H t ht e => ?_⟩
  have h1 : h ≠ 1 := by
    rintro rfl
    rw [one_smul, linkCover_eq_linkCover_iff] at hh
    obtain ⟨n, hn⟩ := hh
    have hn' : (n : ℝ) < 0 := by linarith
    have hn1 : (n : ℝ) ≤ -1 := by
      have : n < 0 := by exact_mod_cast hn'
      exact_mod_cast (show n ≤ -1 by omega)
    have := nullPairing_mul_pos θ H (s := a) (t := a + 1) ⟨le_rfl, hab.le⟩
      ⟨by linarith, by linarith⟩
    rw [linkCover_add_one, coe_neg_sphere, map_neg, mul_neg] at this
    nlinarith [mul_self_nonneg (nullPairing p (linkCover p θ a : TpHS p))]
  exact H t ht ((GammaP.smul_eq_iff_of_null hp h1 _).1 e)

/-! ## 2. The wedge turning `k` times -/

/-- **A light-like wedge turning `k` times** (l.1467–1469 on the link, DEC-250 (a), DEC-258 (b)). Let
`Q(p) = 0`, `θ` oriented, `a < b` with no direction of `[a, b]` tangent to `∂ℍ²±`, and `k ≥ 1`. Some
`h ∈ Γ_p` sends the direction of `b` to that of `a` and fixes no direction of `[a, b]`, and there is a
circle `L` which is the link of the wedge turning `k` times, the kept arc `[b, a + 2k]` with its ends
glued by `h`. It is positive in the convention of record, not regular, and of degree `2k`: its lifted
holonomy is `δ^{2k} g`, `g` parabolic with a fixed point, lifting `h`, `g b = a`. It is a `k`-sheeted
cover, by a `(Γ_p, ℓ(p))`-morphism, of the link `L₁` of a wedge `[a₁, b] ⊆ [a, b]` turning once and glued
by a `k`-th root of `h`. For all developing data of `L₁`, which exist, and some of `L`, the map
`𝔢(L) → 𝔢(L₁)` is a morphism and a branched covering, branched exactly at the apices for `k ≥ 2`. -/
theorem photon_wedge_turns {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ) {a b : ℝ} (hab : a < b)
    (hside : ∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p) {k : ℕ} (hk : 1 ≤ k) :
    ∃ h : GammaP p, h • linkCover p θ b = linkCover p θ a ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
        (GammaLinkCircle.mk p cs hcs hL).IsWedgeLinkTurns θ a b h k ∧
        (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk p cs hcs hL).IsRegular ∧
        (∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g) ∧
          (∃ x, g x = x) ∧ g b = a ∧ (∀ t, linkCover p θ (g t) = h • linkCover p θ t) ∧
          GTilde.IsParabolic g) ∧
        ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (cs₁ : ChartedSpace (Link p) L₁)
          (hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP p) (Link p))) (hL₁ : IsCircle L₁)
          (a₁ : ℝ) (ρ₁ : GammaP p) (pr : L → L₁),
          (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsWedgeLink θ a₁ b ρ₁ ∧ ρ₁ ^ k = h ∧
          a ≤ a₁ ∧ a₁ < b ∧ (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsPositiveGlue ∧
          ¬ (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsRegular ∧ IsCoveringMap pr ∧
          (∀ y, Nat.card (pr ⁻¹' {y}) = k) ∧
          (letI := cs; letI := cs₁; IsGXMorphism (GammaP p) (Link p) pr) ∧
          Nonempty (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData ∧
          ∀ Δ₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData,
            ∃ Δ : (GammaLinkCircle.mk p cs hcs hL).DevData,
              Δ.suspStructure.IsMorphism Δ₁.suspStructure (BiSusp.map pr) ∧
              IsBranchedCovering (BiSusp.map pr) ∧
              (2 ≤ k → branchingLocus (BiSusp.map pr) = BiSusp.poles L₁) := by
  obtain ⟨h, hh, -⟩ := existsUnique_photon_wedge_isometry hp θ hab.le hside
  have hnf := (photon_wedge_moved_iff hp θ hab hh).2 hside
  obtain ⟨L, _, cs, hcs, hL, hC⟩ := exists_isWedgeLinkTurns p hθ hp.ge hab h hh hnf hk
  obtain ⟨-, hP, hreg⟩ := hC.lightlike hp hk hab hnf
  obtain ⟨E, D, g, hD, hfix, hgb, hg, hg1⟩ := hC.factor hp.ge hab hnf
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, ha, hb, hnf₁, hcov, hcard, hmor, hsign,
    hsusp⟩ := hC.cover hp.ge hk hab hnf
  exact ⟨h, hh, hnf, L, inferInstance, cs, hcs, hL, hC, hP, hreg,
    ⟨E, D, g, hD, hfix, hgb, hg, (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1⟩,
    L₁, inferInstance, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, ha, hb, hsign.1 hP,
    (hW.lightlike hp hb hnf₁).2.2.2.2, hcov, hcard, hmor,
    GammaLinkCircle.nonempty_devData _, hsusp⟩

/-- **Light-like wedges exist**: at every light-like `p` and for every `θ` there is an arc `[a, b]`,
`a < b`, with no direction tangent to `∂ℍ²±`; its directions are in `i⁺(ℓ(p))` if `p ∈ ∂ℍ²₊` (they enter
`ℍ²₊`), and in `i⁻(ℓ(p))` if `p ∈ ∂ℍ²₋` (they enter `ℍ²₋`). -/
theorem exists_photon_wedge {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    ∃ a b : ℝ, a < b ∧ (∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p) ∧
      (p ∈ HS.piece 2 .bdPlus → ∀ t ∈ Icc a b, linkCover p θ t ∈ iPlus p) ∧
      (p ∈ HS.piece 2 .bdMinus → ∀ t ∈ Icc a b, linkCover p θ t ∈ iMinus p) := by
  obtain ⟨w₀, -, hB₀⟩ := exists_minkB_neg hp
  have hw : tpMk p w₀ ≠ 0 := fun e => hB₀.ne (by rw [← nullPairing_mk p hp, e, map_zero])
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective p θ (dirOf p w₀)
  have hc : Continuous fun u => nullPairing p (linkCover p θ u : TpHS p) :=
    (continuous_nullPairing p).comp (isCoveringMap_linkCover p θ).continuous
  have h0 : nullPairing p (linkCover p θ t₀ : TpHS p) < 0 := by
    rw [ht₀, nullPairing_dirOf p hp hw]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw)) hB₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hc) t₀ h0
  have hneg : ∀ t ∈ Icc t₀ (t₀ + ε / 2), nullPairing p (linkCover p θ t : TpHS p) < 0 :=
    fun t ht => hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
  refine ⟨t₀, t₀ + ε / 2, by linarith, fun t ht e => (hneg t ht).ne e, fun hb t ht => ?_,
    fun hb t ht => ?_⟩
  · rw [iPlus_of_bdPlus hb, lightDomain_hypPlus_eq hb]; exact hneg t ht
  · rw [iMinus_of_bdMinus hb, lightDomain_hypMinus_eq hb]; exact hneg t ht

/-- **Light-like singularities of every degree `2k` from a wedge turning `k` times**
(l.1467–1469 on the link, DEC-250 (a), DEC-258 (b)): at every light-like `p` and for every `k ≥ 1` there
are an oriented `θ`, an arc `[a, b]`, `a < b`, inside `i⁺(ℓ(p))` if `p ∈ ∂ℍ²₊` and inside `i⁻(ℓ(p))` if
`p ∈ ∂ℍ²₋`, an `h ∈ Γ_p` that sends the direction of `b` to that of `a` and fixes no direction of
`[a, b]`, and a circle `L` which is the link of the wedge turning `k` times glued by `h`: positive in the
convention of record, not regular, of lifted holonomy `δ^{2k} g`, `g` parabolic with a fixed point. It
is a `k`-sheeted cover, by a `(Γ_p, ℓ(p))`-morphism, of the link `L₁` of a wedge turning once, glued by a
`k`-th root of `h`, and for some developing data `𝔢(L) → 𝔢(L₁)` is a morphism and a branched covering,
branched exactly at the apices for `k ≥ 2`. The twin of `GX.exists_tachyon_link_turns`. -/
theorem exists_photon_link_turns {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP p), IsOrientedTangent p θ ∧ a < b ∧
      (p ∈ HS.piece 2 .bdPlus → ∀ t ∈ Icc a b, linkCover p θ t ∈ iPlus p) ∧
      (p ∈ HS.piece 2 .bdMinus → ∀ t ∈ Icc a b, linkCover p θ t ∈ iMinus p) ∧
      h • linkCover p θ b = linkCover p θ a ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
        (GammaLinkCircle.mk p cs hcs hL).IsWedgeLinkTurns θ a b h k ∧
        (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk p cs hcs hL).IsRegular ∧
        (∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g) ∧
          (∃ x, g x = x) ∧ GTilde.IsParabolic g) ∧
        ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (cs₁ : ChartedSpace (Link p) L₁)
          (hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP p) (Link p))) (hL₁ : IsCircle L₁)
          (a₁ : ℝ) (ρ₁ : GammaP p) (pr : L → L₁),
          (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsWedgeLink θ a₁ b ρ₁ ∧ ρ₁ ^ k = h ∧
          (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsPositiveGlue ∧
          ¬ (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsRegular ∧ IsCoveringMap pr ∧
          (∀ y, Nat.card (pr ⁻¹' {y}) = k) ∧
          (letI := cs; letI := cs₁; IsGXMorphism (GammaP p) (Link p) pr) ∧
          ∃ (Δ : (GammaLinkCircle.mk p cs hcs hL).DevData)
            (Δ₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).DevData),
              Δ.suspStructure.IsMorphism Δ₁.suspStructure (BiSusp.map pr) ∧
              IsBranchedCovering (BiSusp.map pr) ∧
              (2 ≤ k → branchingLocus (BiSusp.map pr) = BiSusp.poles L₁) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  obtain ⟨a, b, hab, hside, hplus, hminus⟩ := exists_photon_wedge hp θ
  obtain ⟨h, hh, hnf, L, _, cs, hcs, hL, hC, hP, hreg, ⟨E, D, g, hD, hfix, -, -, hpar⟩,
    L₁, _, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, -, -, hP₁, hreg₁, hcov, hcard, hmor, ⟨Δ₁⟩, hsusp⟩ :=
    photon_wedge_turns hp hθ hab hside hk
  obtain ⟨Δ, hΔ⟩ := hsusp Δ₁
  exact ⟨θ, a, b, h, hθ, hab, hplus, hminus, hh, hnf, L, inferInstance, cs, hcs, hL, hC, hP, hreg,
    ⟨E, D, g, hD, hfix, hpar⟩, L₁, inferInstance, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, hP₁, hreg₁,
    hcov, hcard, hmor, Δ, Δ₁, hΔ⟩

/-! ## 3. Instances -/

/-- **The instance**: `p = [(1, 1, 0)] ∈ ∂ℍ²₊` and its antipode `−p ∈ ∂ℍ²₋`, `k = 3`. At each there is a
wedge `[a, b]` with no tangent direction, glued by an `h` that fixes no direction of `[a, b]`, whose link
turning `3` times is positive in the convention of record, not regular, and of degree `6`, with a
parabolic factor `g` that has a fixed point. -/
theorem photon_turns_instance :
    ((Cheminsing.qPt 0 : HS 2) : 𝕄) = mink3 1 1 0 ∧
      Cheminsing.qPt 0 ∈ HS.piece 2 .bdPlus ∧ -Cheminsing.qPt 0 ∈ HS.piece 2 .bdMinus ∧
      ∀ p : HS 2, p = Cheminsing.qPt 0 ∨ p = -Cheminsing.qPt 0 →
        ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP p), IsOrientedTangent p θ ∧ a < b ∧
          (∀ t ∈ Icc a b, linkCover p θ t ∉ tangentDirs p) ∧
          h • linkCover p θ b = linkCover p θ a ∧
          (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
            (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
            (GammaLinkCircle.mk p cs hcs hL).IsWedgeLinkTurns θ a b h 3 ∧
            (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue ∧
            ¬ (GammaLinkCircle.mk p cs hcs hL).IsRegular ∧
            ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
              (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (6 : ℤ) * g) ∧
              (∃ x, g x = x) ∧ GTilde.IsParabolic g := by
  have h0 : Cheminsing.qPt 0 ∈ HS.piece 2 .bdPlus := Cheminsing.qPt_mem 0
  have h1 : -Cheminsing.qPt 0 ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 h0
  refine ⟨by rw [Cheminsing.coe_qPt, Real.cos_zero, Real.sin_zero], h0, h1, fun p hp => ?_⟩
  have hq : Causal.Flat.minkQ (p : 𝕄) = 0 := by
    rcases hp with rfl | rfl
    exacts [h0.1, h1.1]
  obtain ⟨θ, a, b, h, hθ, hab, -, -, hh, hnf, L, _, cs, hcs, hL, hC, hP, hreg, ⟨E, D, g, hD, hr⟩, -⟩ :=
    exists_photon_link_turns hq (k := 3) (by norm_num)
  exact ⟨θ, a, b, h, hθ, hab, (photon_wedge_moved_iff hq θ hab hh).1 hnf, hh, hnf, L, inferInstance,
    cs, hcs, hL, hC, hP, hreg, E, D, g, by simpa using hD, hr⟩

end GX
