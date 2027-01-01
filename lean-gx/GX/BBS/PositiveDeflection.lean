import GX.BBS.HolonomyBridge

/-!
# BBS § 3.7 on the surgery links: positive tachyons and photons deflect towards the right extremity of `i⁺(L)`, and the wedge turning `k` times is the `k`-fold cover of the tachyon

Target `T-bbs-tachyon-links` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms. Imports the strict
`GX.BBS.HolonomyBridge` only (and through it `HSCheminsing`, `HSDegree`, `HSRemarkReadings`,
`HSPositive`, `HSSingularities`, `IPm`). Every surgery is read on its link (DEC-250 (a)) and
« positive » means attracting, by the author's answer to OQ-179 (DEC-388): `GX.GammaLinkCircle.IsPositiveGlue`; the
paper's holonomy is `g⁻¹` for the factor `g` of the library's lifted holonomy `f = δᵏ g`.

* **`bbsrem:positive_negative`** (marked under DEC-388, with DEC-250 (a), (b), DEC-258 (a)) — `colI_v1.tex:1240` — « the
  direction of `ℓ′` is closer to `L₂` than was `ℓ` », for every space-like circle with
  non-trivial holonomy and every oriented lifted pair: positive iff `g⁻¹` moves every direction of
  `I⁺` strictly towards the right extremity of its component
  `GX.GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect`, not positive iff towards the left
  one `…not_isPositiveGlue_iff_deflect`, l.1230–1233's repelling form `…isPositiveGlue_iff_repelling`,
  the extremities fixed and light-like (`L₁`, `L₂`) `…iPlusTilde_extremities`, the assembly
  `…bbsrem_positive_negative`; the instance, the tachyon link of `T_m` (a wedge of future
  time-like directions glued by `h`, `g⁻¹` sending `Q₁` onto `Q₂`) `GX.exists_tachyon_link`, and a
  negative tachyon deflecting the other way `GX.exists_negative_tachyon_link`.
* **`bbsrem:positive_negative2`** (marked under DEC-388, with DEC-250 (a), (b), DEC-258 (a)) — `colI_v1.tex:1474` — the photon
  twin: positive iff `g⁻¹` moves every direction it does not fix strictly to the right, inside its
  component of moved directions `…isPositiveGlue_iff_deflect_of_null`, not positive iff to the left
  `…not_isPositiveGlue_iff_deflect_of_null`; instances `GX.exists_photon_links`.
* **`bbsrem:degk`** (marked under DEC-250 (a), DEC-227, with `GX.bbsrem_degk_link_hs`) —
  `colI_v1.tex:1332` — the wedge sentence read on the link: the link of a wedge turning `k` times
  `GX.GammaLinkCircle.IsWedgeLinkTurns` (exists `GX.exists_isWedgeLinkTurns`, degree `2k`
  `…IsWedgeLinkTurns.factor`, positive `…spacelike`, `…lightlike`) is the `k`-fold cover of the
  wedge link turning once glued by a `k`-th root of `h`, suspending to gx's branched covering
  `…IsWedgeLinkTurns.cover`; the instance `GX.exists_tachyon_link_turns`.

> The direction of $\ell'$ is closer to $L_2$ than was $\ell$. In other words, the situation is as
> if the singular line $c$ were attracting the lightrays, \textit{i.e.} had positive mass.
> (l.1245–1248)
>
> Our choice of indexation implies that the left extremity of $i^+(L)$ is $L_1$. Since the
> holonomy send $Q_1$ onto $Q_2$, the left extremity $L_1$ is a repelling fixed point of the
> holonomy. Therefore, the singular line corresponding to $c$ is positive according to our
> terminology. (l.1231–1233)
>
> [...] one observes that positive photons attract lightrays, whereas negative photons have a
> repelling behavior. (l.1476–1477)
>
> space-like singularity of any (even) degree $2k$ can be constructed as $k$-branched cover of a
> space-like singularity of degree $2$. In other words, they are obtained by identifying $P_1$ and
> $P_2$, but now seen as the boundaries of a wedge turning $k$ times around $c$. (l.1334–1336)

## Hypothesis checklist

| BBS | here |
|---|---|
| the tachyon `c`, the surgery of l.1219–1227 | ✓ read on its link (DEC-250 (a)): `IsWedgeLink` of a wedge `[a, b]` of future time-like directions (`W`), `h` fixing none of them |
| « positive » | ✓ `IsPositiveGlue` (DEC-250 (b)) |
| the direction of `ℓ` (a time-like geodesic crossing `P₁`) | ⚠ read: a direction `y` of `I⁺` (lifted, `I⁺ = D(E⁻¹ i⁺(L))`); `ℓ′`'s direction is `g⁻¹ y`, the image by an element of `Γ_p` (`…inv_factor_lifts`) |
| « closer to `L₂` » | ⚠ read: `y < g⁻¹ y < sSup` of the component of `y` in `I⁺` (`L₂` its right extremity, `L₁` the left one, both fixed light-like directions) |
| the tachyon's degree `2` and hyperbolic holonomy | ⚠ weakened: every degree `k ≥ 1`, `g ≠ 1` (hyperbolic then follows); the weak form `y ≤ g⁻¹ y` also at `g = 1` (`…isPositiveGlue_iff_forall_le`) |
| photons (`p ∈ ∂ℍ²±`) | ⚠ weakened: `Q(p) = 0`; « attract lightrays »: every direction not fixed by `g` moved to the right in its component |
| « a wedge turning `k` times » | ⚠ read: the kept arc `[b, a + 2k]` of `ℝP̃¹`, its ends glued by `h` (`IsWedgeLinkTurns`); `k = 1` is `IsWedgeLink` |
| « `k`-branched cover of a space-like singularity of degree `2` » | ✓ as DEC-227: a `k`-sheeted `(Γ_p, ℓ(p))`-covering, `BiSusp.map pr` a branched covering, branched exactly at the apices for `k ≥ 2`; at every `0 ≤ Q(p)` |

## SCOPE (disclosed)

* **(a) Readings of record (DEC-258, delegated).** « `ℓ′` closer to `L₂` » and « attract lightrays »
  are read on the link as above (DEC-258 (a), under DEC-250 (a)), and « a wedge turning `k` times »
  as the kept domain `[b, a + 2k]` (DEC-258 (b)); the AdS geodesics `ℓ`, `ℓ′` and the
  half-planes `P₁`, `P₂` are not in this file: the statements on them, on the quadric, are in
  `GX.BBS.PositiveBridges` (`…IsWedgeLink.attracting`, `…IsLiftedDev.positive_iff_deflect_geodesics`). « Positive mass » of a tachyon (l.1248) is positivity
  (as `GX.BBS.HSCheminsing` SCOPE (b)); the physics sentences are informal.
* **(b) The base of the cover.** The degree-`2` link covered by the `k`-turn wedge link is the wedge
  `[a₁, b] ⊆ [a, b]` turning once glued by `ρ₁`, `ρ₁ᵏ = h`, not by `h` itself (the `k`-fold cover of
  the wedge glued by `h` has holonomy `hᵏ`).
* **(c) Not claimed.** The sign of `c₊` (l.1235–1237) is outside the labels' spans; the printed « negative » is corrected to « positive » (DEC-388 (b)). In the space `𝒯` of
  `GX.BBS.AdSTachyonSpace` the links of `c` and of `c₊` have the same sign in each convention: `IsPositiveGlue`, and
  not `IsPositive` (`GX.adsTachyon_lines_signs`, `GX.BBS.AdSTachyonLine`).
  `bbsrem:degk`'s first sentence for an arbitrary degree-`2k` singularity is `GX.bbsrem_degk_link_hs`
  (strict `HSDegree`), whose trivial-holonomy degeneracy (`GX.exists_kfold_cover_regular`) stands. l.1335–1336 is read as a construction: a `k`-turn
  wedge link has degree `2k` and is a `k`-fold cover; it is not claimed that every degree-`2k`
  space-like singularity is such a link, which would be false for the negative ones.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HolonomyBridge`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open HolonomyBridge HSCheminsing

namespace PositiveDeflection

/-- In `ℝ`, an open interval `]a, b[` inside `S` whose ends are not in `S` is the component in `S`
of each of its points. -/
theorem connectedComponentIn_eq_Ioo {S : Set ℝ} {a b y : ℝ} (hab : Ioo a b ⊆ S) (ha : a ∉ S)
    (hb : b ∉ S) (hy : y ∈ Ioo a b) : connectedComponentIn S y = Ioo a b := by
  refine Subset.antisymm (fun z hz => ?_) (isPreconnected_Ioo.subset_connectedComponentIn hy hab)
  have hyK : y ∈ connectedComponentIn S y := mem_connectedComponentIn (hab hy)
  have hK : IsPreconnected (connectedComponentIn S y) := isPreconnected_connectedComponentIn
  refine ⟨lt_of_not_ge fun hza => ha ?_, lt_of_not_ge fun hzb => hb ?_⟩
  · exact connectedComponentIn_subset S y (hK.Icc_subset hz hyK ⟨hza, hy.1.le⟩)
  · exact connectedComponentIn_subset S y (hK.Icc_subset hyK hz ⟨hy.2.le, hzb⟩)

/-- `g⁻¹` and `g` have the same fixed points. -/
theorem inv_apply_eq_self_iff (g : GTilde) (x : ℝ) : g⁻¹ x = x ↔ g x = x := by
  constructor
  · intro e
    have := GTilde.apply_inv_apply g x
    rwa [e] at this
  · intro e
    have := GTilde.inv_apply_apply g x
    rwa [e] at this

end PositiveDeflection

open PositiveDeflection

section Circle

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-! ## 1. The factor `g` of the lifted holonomy lifts an element of `Γ_p` -/

/-- At a non-time-like `p` the degree is even, so the factor `g` of `f = δᵏ g` lifts the
`Γ_p`-holonomy through `linkCover`. -/
theorem GammaLinkCircle.IsLiftedDev.factor_lifts (h : C.IsLiftedDev θ E D f)
    (hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {k : ℤ} {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, ∀ t, linkCover C.pt θ (g t) = ρ • linkCover C.pt θ t := by
  obtain ⟨ρ, hρ⟩ := h.exists_linkCover_apply
  obtain ⟨m, hm⟩ := h.even_of_nonneg hq hg hfg
  refine ⟨ρ, fun t => ?_⟩
  have e : f t = g t + k := by rw [hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
  rw [← hρ, e, hm, show g t + ((m + m : ℤ) : ℝ) = g t + 2 * (m : ℝ) by push_cast; ring,
    linkCover_add_two_mul]

/-- **The paper's holonomy moves directions by an element of `Γ_p`**: `g⁻¹` (the gluing-map
holonomy of record, DEC-232) lifts `ρ⁻¹`. -/
theorem GammaLinkCircle.IsLiftedDev.inv_factor_lifts (h : C.IsLiftedDev θ E D f)
    (hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) {k : ℤ} {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, (∀ t, linkCover C.pt θ (g t) = ρ • linkCover C.pt θ t) ∧
      ∀ t, linkCover C.pt θ (g⁻¹ t) = ρ⁻¹ • linkCover C.pt θ t := by
  obtain ⟨ρ, hρ⟩ := h.factor_lifts hq hg hfg
  refine ⟨ρ, hρ, fun t => ?_⟩
  rw [eq_inv_smul_iff, ← hρ, GTilde.apply_inv_apply]

/-- At `p ∈ dS²`, a non-trivial factor is hyperbolic. -/
theorem GammaLinkCircle.IsLiftedDev.isHyperbolic_factor (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) {k : ℤ} {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) (hg1 : g ≠ 1) : GTilde.IsHyperbolic g := by
  obtain ⟨ρ, hρ⟩ := h.factor_lifts (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from hp).le hg hfg
  exact (isHyperbolic_iff_ne_one_of_lift hp hρ hg).2 hg1

/-- At a light-like `p`, a non-trivial factor is parabolic. -/
theorem GammaLinkCircle.IsLiftedDev.isParabolic_factor (h : C.IsLiftedDev θ E D f)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {k : ℤ} {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) (hg1 : g ≠ 1) : GTilde.IsParabolic g := by
  obtain ⟨ρ, hρ⟩ := h.factor_lifts hp.ge hg hfg
  exact (isParabolic_iff_ne_one_of_lift hp hρ hg).2 hg1

/-- The factors of two oriented lifted developing pairs are conjugate, so one is `1` iff the
other is. -/
theorem GammaLinkCircle.IsLiftedDev.factor_ne_one {θ' : TpHS C.pt ≃ₗ[ℝ] ℂ} {E' : ℝ → L}
    {D' : ℝ → ℝ} {f' : GTilde} (hθ : IsOrientedTangent C.pt θ) (hθ' : IsOrientedTangent C.pt θ')
    (h : C.IsLiftedDev θ E D f) (h' : C.IsLiftedDev θ' E' D' f') {k k' : ℤ} {g g' : GTilde}
    (hg : ∃ x, g x = x) (hg' : ∃ x, g' x = x) (hfg : f = GTilde.delta ^ k * g)
    (hfg' : f' = GTilde.delta ^ k' * g') (hg1 : g ≠ 1) : g' ≠ 1 := by
  obtain ⟨-, κ, -, -, hf⟩ := h.relate hθ hθ' h'
  have e := GTilde.conj_factor hg hg' hfg hfg' hf
  intro h1
  apply hg1
  rw [h1] at e
  have e2 : κ⁻¹ * (κ * g * κ⁻¹) * κ = g := by group
  rw [← e2, ← e]
  group

/-! ## 2. Space-like links (`bbsrem:positive_negative`) -/

/-- **The structure of `I⁺`** (l.896–905), for one lifted pair at `p ∈ dS²` with hyperbolic
factor: `I⁺ = ⋃ᵢ ]x₀ + 2i, x₁ + 2i[`, `x₀ < x₁ < x₀ + 1` fixed by `g`, each interval the component
of each of its points, with no fixed point of `g` inside. -/
theorem GammaLinkCircle.IsLiftedDev.iPlusTilde_structure (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hh : GTilde.IsHyperbolic g) (hfg : f = GTilde.delta ^ k * g) :
    ∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ g x₀ = x₀ ∧ g x₁ = x₁ ∧
      C.iPlusTilde E D = ⋃ i : ℤ, Ioo (x₀ + 2 * i) (x₁ + 2 * i) ∧
      ∀ y ∈ C.iPlusTilde E D, ∃ i : ℤ, y ∈ Ioo (x₀ + 2 * i) (x₁ + 2 * i) ∧
        connectedComponentIn (C.iPlusTilde E D) y = Ioo (x₀ + 2 * i) (x₁ + 2 * i) ∧
        g (x₀ + 2 * i) = x₀ + 2 * i ∧ g (x₁ + 2 * i) = x₁ + 2 * i ∧
        ∀ z ∈ Ioo (x₀ + 2 * i) (x₁ + 2 * i), g z ≠ z := by
  have hD : range D = univ := h.range_eq_univ (by omega) hg hfg
  obtain ⟨x₀, x₁, h01, h10, hx₀, hx₁, hfe, hIp, -⟩ := h.iPlus_components hp hk hg hh hfg
  have hI : C.iPlusTilde E D = ⋃ i : ℤ, Ioo (x₀ + 2 * i) (x₁ + 2 * i) := by
    rw [h.iPlusTilde_eq hD, hIp]
  have hfix2 : ∀ {c : ℝ}, g c = c → ∀ i : ℤ, g (c + 2 * i) = c + 2 * i := fun {c} hc i => by
    have := GTilde.map_add_int g c (2 * i); push_cast at this; rw [this, hc]
  refine ⟨x₀, x₁, h01, h10, hx₀, hx₁, hI, fun y hy => ?_⟩
  rw [hI] at hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  refine ⟨i, hi, ?_, hfix2 hx₀ i, hfix2 hx₁ i, fun z hz hgz => ?_⟩
  · rw [hI]; exact connectedComponentIn_iUnion_Ioo_two (by linarith) hi
  · obtain ⟨j, hj | hj⟩ := hfe z hgz
    · have h1 : ((2 * i : ℤ) : ℝ) < j := by push_cast; linarith [hz.1]
      have h2 : (j : ℝ) < ((2 * i + 1 : ℤ) : ℝ) := by push_cast; linarith [hz.2]
      have h1' : 2 * i < j := by exact_mod_cast h1
      have h2' : j < 2 * i + 1 := by exact_mod_cast h2
      omega
    · have h1 : ((2 * i - 1 : ℤ) : ℝ) < j := by push_cast; linarith [hz.1]
      have h2 : (j : ℝ) < ((2 * i : ℤ) : ℝ) := by push_cast; linarith [hz.2]
      have h1' : 2 * i - 1 < j := by exact_mod_cast h1
      have h2' : j < 2 * i := by exact_mod_cast h2
      omega

/-- At `p ∈ dS²` and in degree `k ≥ 1`, `I⁺` is not empty. -/
theorem GammaLinkCircle.IsLiftedDev.iPlusTilde_nonempty (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) : (C.iPlusTilde E D).Nonempty := by
  have hD := h.range_eq_univ (by omega) hg hfg
  obtain ⟨σ, hσ⟩ := (isConnected_dsFutureDirs hp).nonempty
  obtain ⟨t, rfl⟩ := linkCover_surjective C.pt θ σ
  refine ⟨t, ?_⟩
  rw [h.iPlusTilde_eq hD, mem_preimage, iPlus_of_deSitter hp]; exact hσ

/-- **Positivity of record on one lifted pair, space-like** (DEC-250 (b)): for every oriented
lifted pair at `p ∈ dS²` of degree `k ≥ 1`, `C` is positive iff the paper's holonomy `g⁻¹` moves
no direction of `I⁺` to the left. Trivial holonomy (`g = 1`) included. -/
theorem GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_forall_le (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ∀ y ∈ C.iPlusTilde E D, y ≤ g⁻¹ y := by
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  by_cases hg1 : g = 1
  · subst hg1
    refine iff_of_true ⟨fun h' => absurd h' (not_lt.2 hq.le), fun _ θ' hθ' E' D' f' h' k' g' hg'
      hfg' _ s _ => ?_, fun h' => absurd h' hq.ne'⟩ fun y _ => by rw [inv_one, GTilde.one_apply]
    obtain ⟨-, κ, -, -, hf⟩ := h.relate hθ hθ' h'
    have e := GTilde.conj_factor hg hg' hfg hfg' hf
    rw [e, mul_one, mul_inv_cancel, inv_one, GTilde.one_apply]
  · have hh := h.isHyperbolic_factor hp hg hfg hg1
    rw [GammaLinkCircle.isPositiveGlue_iff_of_deSitter hp hθ h hk hg hh hfg,
      ← GammaLinkCircle.forall_iPlusL_iff (P := fun y => y ≤ g⁻¹ y)]
    constructor
    · intro hC s hs
      exact (le_inv_apply_iff g _).2 (hC.forall hθ h hg hfg s hs)
    · intro H
      exact ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hh, hfg,
        fun s hs => (le_inv_apply_iff g _).1 (H s hs)⟩

/-- **`bbsrem:positive_negative`, « the direction of `ℓ′` is closer to `L₂` than was `ℓ` »**
(l.1245): with non-trivial holonomy, `C` is positive iff the paper's holonomy `g⁻¹` moves every
time-like direction `y` of `I⁺` strictly towards the right extremity of its component, and not
beyond it. -/
theorem GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ∀ y ∈ C.iPlusTilde E D,
      y < g⁻¹ y ∧ g⁻¹ y < sSup (connectedComponentIn (C.iPlusTilde E D) y) := by
  have hh := h.isHyperbolic_factor hp hg hfg hg1
  obtain ⟨x₀, x₁, h01, -, -, -, -, hstr⟩ := h.iPlusTilde_structure hp hk hg hh hfg
  rw [h.isPositiveGlue_iff_forall_le hp hθ hk hg hfg]
  refine ⟨fun H y hy => ?_, fun H y hy => (H y hy).1.le⟩
  obtain ⟨i, hyi, hc, -, hx₁i, hnf⟩ := hstr y hy
  rw [hc, csSup_Ioo (by linarith)]
  have hne : g⁻¹ y ≠ y := fun e => hnf y hyi ((inv_apply_eq_self_iff g y).1 e)
  refine ⟨lt_of_le_of_ne (H y hy) hne.symm, ?_⟩
  have := GTilde.strictMono g⁻¹ hyi.2
  rwa [(inv_apply_eq_self_iff g _).2 hx₁i] at this

/-- **The other way**: `C` is not positive iff `g⁻¹` moves every direction of `I⁺` strictly towards
the left extremity of its component (no hypothesis on `g`: a non-positive circle has `g ≠ 1`). -/
theorem GammaLinkCircle.IsLiftedDev.not_isPositiveGlue_iff_deflect (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) :
    ¬ C.IsPositiveGlue ↔ ∀ y ∈ C.iPlusTilde E D,
      sInf (connectedComponentIn (C.iPlusTilde E D) y) < g⁻¹ y ∧ g⁻¹ y < y := by
  constructor
  · intro hn
    have hg1 : g ≠ 1 := by
      rintro rfl
      exact hn ((h.isPositiveGlue_iff_forall_le hp hθ hk hg hfg).2 fun y _ => by
        rw [inv_one, GTilde.one_apply])
    have hh := h.isHyperbolic_factor hp hg hfg hg1
    have hpos : C.IsSpacelikePositive := by
      rcases (h.spacelike_dichotomy hθ hp hk hg hh hfg).1 with h1 | h1
      · exact h1
      · exact absurd h1.isPositiveGlue hn
    have hle : ∀ y ∈ C.iPlusTilde E D, g⁻¹ y ≤ y := by
      rw [← GammaLinkCircle.forall_iPlusL_iff (P := fun y => g⁻¹ y ≤ y)]
      intro s hs
      exact (inv_apply_le_iff g _).2 (hpos.forall hθ h hg hfg s hs)
    obtain ⟨x₀, x₁, h01, -, -, -, -, hstr⟩ := h.iPlusTilde_structure hp hk hg hh hfg
    intro y hy
    obtain ⟨i, hyi, hc, hx₀i, -, hnf⟩ := hstr y hy
    rw [hc, csInf_Ioo (by linarith)]
    have hne : g⁻¹ y ≠ y := fun e => hnf y hyi ((inv_apply_eq_self_iff g y).1 e)
    refine ⟨?_, lt_of_le_of_ne (hle y hy) hne⟩
    have := GTilde.strictMono g⁻¹ hyi.1
    rwa [(inv_apply_eq_self_iff g _).2 hx₀i] at this
  · intro H hP
    obtain ⟨y, hy⟩ := h.iPlusTilde_nonempty hp hk hg hfg
    have h1 := (h.isPositiveGlue_iff_forall_le hp hθ hk hg hfg).1 hP y hy
    have h2 := (H y hy).2
    linarith

/-- **l.1230–1233 in the convention of record**: with non-trivial holonomy, `C` is positive iff the
left extremity of every component of `I⁺` is a repelling fixed point of the paper's holonomy
`g⁻¹`. -/
theorem GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_repelling (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ∀ t ∈ C.iPlusTilde E D,
      GTilde.IsRepellingAt g⁻¹ (sInf (connectedComponentIn (C.iPlusTilde E D) t)) := by
  have hh := h.isHyperbolic_factor hp hg hfg hg1
  have hhi : GTilde.IsHyperbolic g⁻¹ := by
    unfold GTilde.IsHyperbolic PSL2.IsHyperbolic
    rw [map_inv, GTilde.trSq_inv]
    exact hh
  obtain ⟨x₀, x₁, h01, h10, hx₀, hx₁, hI, -⟩ := h.iPlusTilde_structure hp hk hg hh hfg
  rw [h.isPositiveGlue_iff_forall_le hp hθ hk hg hfg, hI]
  exact (GTilde.forms_iff_of_consecutive hhi h01 h10 ((inv_apply_eq_self_iff g _).2 hx₀)
    ((inv_apply_eq_self_iff g _).2 hx₁)).1

/-- **The extremities of `i⁺(L)` are the light-like planes `L₁`, `L₂`** (l.1198–1205): with
non-trivial holonomy, both ends of the component of a direction of `I⁺` are fixed by `g` and are
light-like directions. -/
theorem GammaLinkCircle.IsLiftedDev.iPlusTilde_extremities (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) (y : ℝ) (hy : y ∈ C.iPlusTilde E D) :
    connectedComponentIn (C.iPlusTilde E D) y =
        Ioo (sInf (connectedComponentIn (C.iPlusTilde E D) y))
          (sSup (connectedComponentIn (C.iPlusTilde E D) y)) ∧
      g (sInf (connectedComponentIn (C.iPlusTilde E D) y)) =
        sInf (connectedComponentIn (C.iPlusTilde E D) y) ∧
      g (sSup (connectedComponentIn (C.iPlusTilde E D) y)) =
        sSup (connectedComponentIn (C.iPlusTilde E D) y) ∧
      Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ
        (sInf (connectedComponentIn (C.iPlusTilde E D) y)))) = 0 ∧
      Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ
        (sSup (connectedComponentIn (C.iPlusTilde E D) y)))) = 0 := by
  have hh := h.isHyperbolic_factor hp hg hfg hg1
  obtain ⟨x₀, x₁, h01, -, -, -, -, hstr⟩ := h.iPlusTilde_structure hp hk hg hh hfg
  obtain ⟨i, -, hc, hx₀i, hx₁i, -⟩ := hstr y hy
  obtain ⟨ρ, hρ⟩ := h.factor_lifts (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from hp).le hg hfg
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    exact hh.toPSL_ne_one (by rw [toPSL_eq_of_linkCover hρ, map_one]; rfl)
  have hn := fixed_iff_null hp hρ1 hρ hg
  rw [hc, csInf_Ioo (by linarith), csSup_Ioo (by linarith)]
  exact ⟨rfl, hx₀i, hx₁i, (hn _).1 hx₀i, (hn _).1 hx₁i⟩

/-- **`bbsrem:positive_negative`, assembled** (l.1240–1250, DEC-250 (a), (b)). -/
theorem GammaLinkCircle.IsLiftedDev.bbsrem_positive_negative (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    (∃ ρ : GammaP C.pt, ∀ t, linkCover C.pt θ (g⁻¹ t) = ρ • linkCover C.pt θ t) ∧
      (C.IsPositiveGlue ↔ ∀ y ∈ C.iPlusTilde E D,
        y < g⁻¹ y ∧ g⁻¹ y < sSup (connectedComponentIn (C.iPlusTilde E D) y)) ∧
      (¬ C.IsPositiveGlue ↔ ∀ y ∈ C.iPlusTilde E D,
        sInf (connectedComponentIn (C.iPlusTilde E D) y) < g⁻¹ y ∧ g⁻¹ y < y) ∧
      (C.IsPositiveGlue ↔ ∀ t ∈ C.iPlusTilde E D,
        GTilde.IsRepellingAt g⁻¹ (sInf (connectedComponentIn (C.iPlusTilde E D) t))) := by
  obtain ⟨ρ, -, hρi⟩ := h.inv_factor_lifts
    (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from hp).le hg hfg
  exact ⟨⟨ρ⁻¹, hρi⟩, h.isPositiveGlue_iff_deflect hp hθ hk hg hg1 hfg,
    h.not_isPositiveGlue_iff_deflect hp hθ hk hg hfg,
    h.isPositiveGlue_iff_repelling hp hθ hk hg hg1 hfg⟩

/-! ## 3. Light-like links (`bbsrem:positive_negative2`) -/

/-- **Positivity of record on one lifted pair, light-like**: `C` is positive iff the paper's
holonomy `g⁻¹` moves no direction to the left. Trivial holonomy included. -/
theorem GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_forall_le_of_null
    (h : C.IsLiftedDev θ E D f) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ∀ x, x ≤ g⁻¹ x := by
  by_cases hg1 : g = 1
  · subst hg1
    refine iff_of_true ⟨fun h' => absurd hp h'.ne, fun h' => absurd hp
      (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from h').ne', fun _ θ' hθ' E' D' f' h' k' g'
      hg' hfg' _ x => ?_⟩ fun x => by rw [inv_one, GTilde.one_apply]
    obtain ⟨-, κ, -, -, hf⟩ := h.relate hθ hθ' h'
    have e := GTilde.conj_factor hg hg' hfg hfg' hf
    rw [e, mul_one, mul_inv_cancel, inv_one, GTilde.one_apply]
  · have hpar := h.isParabolic_factor hp hg hfg hg1
    rw [GammaLinkCircle.isPositiveGlue_iff_of_null hp hθ h hk hg hpar hfg]
    constructor
    · intro hC x
      exact (le_inv_apply_iff g x).2 (hC.apply_le_of_isLiftedDev hθ h hg hfg x)
    · intro H
      exact ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hpar, hfg, fun x => (le_inv_apply_iff g x).1 (H x)⟩

/-- The directions not fixed by a parabolic `g`: the components are `]x₀ + n, x₀ + n + 1[`. -/
theorem GTilde.IsParabolic.connectedComponentIn_moved {g : GTilde} (hpar : GTilde.IsParabolic g)
    {x₀ : ℝ} (hx₀ : g x₀ = x₀) {y : ℝ} (hy : g y ≠ y) :
    connectedComponentIn {z | g z ≠ z} y =
      Ioo (x₀ + ⌊y - x₀⌋) (x₀ + ⌊y - x₀⌋ + 1) ∧ y ∈ Ioo (x₀ + ⌊y - x₀⌋) (x₀ + ⌊y - x₀⌋ + 1) ∧
      g (x₀ + ⌊y - x₀⌋) = x₀ + ⌊y - x₀⌋ ∧ g (x₀ + ⌊y - x₀⌋ + 1) = x₀ + ⌊y - x₀⌋ + 1 := by
  set n := ⌊y - x₀⌋ with hn
  have hfixn : ∀ m : ℤ, g (x₀ + m) = x₀ + m := fun m => by rw [GTilde.map_add_int, hx₀]
  have h0 : g (x₀ + n) = x₀ + n := hfixn n
  have h1 : g (x₀ + n + 1) = x₀ + n + 1 := by
    have := hfixn (n + 1); push_cast at this; rwa [← add_assoc] at this
  have hlo : x₀ + n ≤ y := by have := Int.floor_le (y - x₀); linarith
  have hhi : y < x₀ + n + 1 := by have := Int.lt_floor_add_one (y - x₀); linarith
  have hne : y ≠ x₀ + n := fun e => hy (by rw [e]; exact h0)
  have hyI : y ∈ Ioo (x₀ + n) (x₀ + n + 1) := ⟨lt_of_le_of_ne hlo (Ne.symm hne), hhi⟩
  refine ⟨connectedComponentIn_eq_Ioo (fun z hz hgz => ?_) (fun e => e h0) (fun e => e h1) hyI,
    hyI, h0, h1⟩
  obtain ⟨m, rfl⟩ := hpar.eq_add_int_of_fixed hx₀ hgz
  have e1 : ((n : ℤ) : ℝ) < m := by linarith [hz.1]
  have e2 : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by push_cast; linarith [hz.2]
  have e1' : n < m := by exact_mod_cast e1
  have e2' : m < n + 1 := by exact_mod_cast e2
  omega

/-- **`bbsrem:positive_negative2`, positive photons**: with non-trivial holonomy, a light-like `C`
is positive iff the paper's holonomy `g⁻¹` moves every direction it does not fix strictly towards
the right extremity of its component of moved directions, and not beyond. -/
theorem GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect_of_null
    (h : C.IsLiftedDev θ E D f) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ∀ y, g y ≠ y →
      y < g⁻¹ y ∧ g⁻¹ y < sSup (connectedComponentIn {z | g z ≠ z} y) := by
  have hpar := h.isParabolic_factor hp hg hfg hg1
  obtain ⟨x₀, hx₀⟩ := hg
  rw [h.isPositiveGlue_iff_forall_le_of_null hp hθ hk ⟨x₀, hx₀⟩ hfg]
  refine ⟨fun H y hy => ?_, fun H x => ?_⟩
  · obtain ⟨hc, hyI, -, hx1⟩ := hpar.connectedComponentIn_moved hx₀ hy
    rw [hc, csSup_Ioo (by linarith)]
    have hne : g⁻¹ y ≠ y := fun e => hy ((inv_apply_eq_self_iff g y).1 e)
    refine ⟨lt_of_le_of_ne (H y) hne.symm, ?_⟩
    have := GTilde.strictMono g⁻¹ hyI.2
    rwa [(inv_apply_eq_self_iff g _).2 hx1] at this
  · by_cases hx : g x = x
    · exact ((inv_apply_eq_self_iff g x).2 hx).ge
    · exact (H x hx).1.le

/-- **`bbsrem:positive_negative2`, negative photons**: with non-trivial holonomy, `C` is not
positive iff `g⁻¹` moves every direction it does not fix strictly towards the left extremity. -/
theorem GammaLinkCircle.IsLiftedDev.not_isPositiveGlue_iff_deflect_of_null
    (h : C.IsLiftedDev θ E D f) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    ¬ C.IsPositiveGlue ↔ ∀ y, g y ≠ y →
      sInf (connectedComponentIn {z | g z ≠ z} y) < g⁻¹ y ∧ g⁻¹ y < y := by
  have hpar := h.isParabolic_factor hp hg hfg hg1
  have hpari : GTilde.IsParabolic g⁻¹ := by
    unfold GTilde.IsParabolic PSL2.IsParabolic
    rw [map_inv, GTilde.trSq_inv]
    exact ⟨hpar.1, inv_ne_one.2 hpar.2⟩
  obtain ⟨x₀, hx₀⟩ := hg
  have hfixi : ∃ x, g⁻¹ x = x := ⟨x₀, (inv_apply_eq_self_iff g x₀).2 hx₀⟩
  rw [h.isPositiveGlue_iff_forall_le_of_null hp hθ hk ⟨x₀, hx₀⟩ hfg]
  constructor
  · intro hn
    have hle : ∀ x, g⁻¹ x ≤ x := by
      rcases (hpari.le_or_ge hfixi).1 with h1 | h1
      · exact absurd h1 hn
      · exact h1
    intro y hy
    obtain ⟨hc, hyI, hx0, -⟩ := hpar.connectedComponentIn_moved hx₀ hy
    rw [hc, csInf_Ioo (by linarith)]
    have hne : g⁻¹ y ≠ y := fun e => hy ((inv_apply_eq_self_iff g y).1 e)
    refine ⟨?_, lt_of_le_of_ne (hle y) hne⟩
    have := GTilde.strictMono g⁻¹ hyI.1
    rwa [(inv_apply_eq_self_iff g _).2 hx0] at this
  · intro H hP
    obtain ⟨y, hy⟩ : ∃ y, g y ≠ y := by
      by_contra hno
      push Not at hno
      exact hg1 (GTilde.ext' fun x => by rw [hno x, GTilde.one_apply])
    have := (H y hy).2
    have := hP y
    linarith

/-! ## 4. The wedge turning `k` times around `c` (`bbsrem:degk`) -/

/-- **The link of the wedge `[a, b]` removed from a domain turning `k` times around `c` and glued
back by `h`** (l.1335–1336, read on the link, DEC-250 (a)): in the coordinates `linkCover p θ`
the kept arc is `[b, a + 2k]`, its ends glued by `h` (which sends the direction of `b` to that of
`a`); `C` has a lifted developing pair whose lifted holonomy lifts `h` and sends `b` to `a + 2k`.
For `k = 1` it is `GX.GammaLinkCircle.IsWedgeLink`. -/
def GammaLinkCircle.IsWedgeLinkTurns (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (a b : ℝ)
    (h : GammaP C.pt) (k : ℕ) : Prop :=
  IsOrientedTangent C.pt θ ∧ ∃ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f ∧
    (∀ t, linkCover C.pt θ (f t) = h • linkCover C.pt θ t) ∧ f b = a + 2 * k

theorem GammaLinkCircle.isWedgeLinkTurns_one_iff {a b : ℝ} {h : GammaP C.pt} :
    C.IsWedgeLinkTurns θ a b h 1 ↔ C.IsWedgeLink θ a b h := by
  simp only [GammaLinkCircle.IsWedgeLinkTurns, GammaLinkCircle.IsWedgeLink, Nat.cast_one, mul_one]

/-- **The wedge turning `k` times has degree `2k`**: at a non-time-like `p`, for a wedge with no
direction fixed by `h`, the lifted holonomy is `δ^{2k} g`, `g` the lift of `h` with a fixed point,
`g b = a`, `g ≠ 1`. -/
theorem GammaLinkCircle.IsWedgeLinkTurns.factor {a b : ℝ} {h : GammaP C.pt} {k : ℕ}
    (hC : C.IsWedgeLinkTurns θ a b h k) (hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄))
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t) :
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
      C.IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g) ∧ (∃ x, g x = x) ∧ g b = a ∧
      (∀ t, linkCover C.pt θ (g t) = h • linkCover C.pt θ t) ∧ g ≠ 1 := by
  obtain ⟨-, E, D, f, hD, hf, hfb⟩ := hC
  set f₁ := GTilde.delta ^ (2 - 2 * (k : ℤ)) * f with hf₁def
  have hf₁app : ∀ t, f₁ t = f t + (2 - 2 * (k : ℝ)) := fun t => by
    rw [hf₁def, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
  have hf₁ : ∀ t, linkCover C.pt θ (f₁ t) = h • linkCover C.pt θ t := fun t => by
    rw [hf₁app, show f t + (2 - 2 * (k : ℝ)) = f t + 2 * ((1 - (k : ℤ) : ℤ) : ℝ) by push_cast; ring,
      linkCover_add_two_mul, hf]
  have hf₁b : f₁ b = a + 2 := by rw [hf₁app, hfb]; ring
  obtain ⟨-, g, hf₁g, hfix, hgb, hg, hg1⟩ := wedge_factor hq hf₁ hab hf₁b hnf
  have hfg : f = GTilde.delta ^ (2 * k : ℤ) * g := GTilde.ext' fun t => by
    have e1 := hf₁app t
    have e2 : f₁ t = g t + 2 := by
      rw [hf₁g, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
    rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; linarith
  exact ⟨E, D, g, hfg ▸ hD, hfix, hgb, hg, hg1⟩

/-- **Existence of the wedge link turning `k` times.** -/
theorem exists_isWedgeLinkTurns (p : HS 2) {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ)
    (hq : 0 ≤ Causal.Flat.minkQ (p : 𝕄)) {a b : ℝ} (hab : a < b) (h : GammaP p)
    (hh : h • linkCover p θ b = linkCover p θ a)
    (hnf : ∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
      (GammaLinkCircle.mk p cs hcs hL).IsWedgeLinkTurns θ a b h k := by
  obtain ⟨f₁, hf₁, hf₁b⟩ := exists_linkLift_through p θ h (s := b) (t := a + 2) (by
    rw [hh, show a + 2 = a + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul])
  obtain ⟨-, g, -, hfix, hgb, hg, -⟩ := wedge_factor hq hf₁ hab hf₁b hnf
  set F := GTilde.delta ^ (2 * k : ℤ) * g with hFdef
  have hFapp : ∀ t, F t = g t + 2 * (k : ℝ) := fun t => by
    rw [hFdef, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
  have hF : ∀ t, linkCover p θ (F t) = h • linkCover p θ t := fun t => by
    rw [hFapp, show g t + 2 * (k : ℝ) = g t + 2 * (((k : ℤ)) : ℝ) by push_cast; ring,
      linkCover_add_two_mul, hg]
  have hFb : F b = a + 2 * k := by rw [hFapp, hgb]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlt : ∀ x, x < F x := fun x => by
    have := GTilde.sub_one_lt_apply_of_fixed hfix x
    rw [hFapp]; linarith
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ :=
    exists_gammaLinkCircle_quotient_of_forall_lt p
      (isCoveringMap_linkCover p θ).isLocalHomeomorph hlt hF
  exact ⟨L, inferInstance, cs, hcs, hL, hθ, E, ψ, F, ⟨hE, hψc, hψm, hdev, hψf⟩, hF, hFb⟩

/-- **Tachyons turning `k` times are positive** (in the convention of record): at `p ∈ dS²`, a wedge
with no direction fixed by `h` and a time-like end. -/
theorem GammaLinkCircle.IsWedgeLinkTurns.spacelike {a b : ℝ} {h : GammaP C.pt} {k : ℕ}
    (hC : C.IsWedgeLinkTurns θ a b h k) (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : 1 ≤ k)
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t)
    (hbt : linkCover C.pt θ b ∈ dsFutureDirs C.pt ∪ dsPastDirs C.pt) :
    C.IsSpacelikePositiveGlue ∧ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  have hθ := hC.1
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  obtain ⟨E, D, g, hD, hfix, hgb, hg, hg1⟩ := hC.factor hq.le hab hnf
  have hh1 : h ≠ 1 := by
    rintro rfl
    exact hnf b ⟨hab.le, le_rfl⟩ (one_smul _ _)
  have hhyp : GTilde.IsHyperbolic g := (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  have hdown : ∀ t, linkCover C.pt θ t ∈ dsFutureDirs C.pt ∪ dsPastDirs C.pt → g t < t := by
    rcases timelike_spacelike_dir hp hh1 hg hfix with ⟨h1, -⟩ | ⟨h1, -⟩
    · exfalso; have := h1 b hbt; linarith
    · exact h1
  have hk' : (1 : ℤ) ≤ 2 * k := by omega
  have hneg : C.IsSpacelikeNegative :=
    ⟨hp, θ, hθ, E, D, _, 2 * k, g, hD, hk', hfix, hhyp, rfl,
      fun s hs => (hdown _ (Or.inl (hD.mem_dsFutureDirs hp hs))).le⟩
  exact ⟨GammaLinkCircle.isSpacelikePositiveGlue_iff.2 hneg, hneg.isPositiveGlue,
    fun hr => hneg.not_isPositive hr.isPositive⟩

/-- **Photons turning `k` times are positive** (in the convention of record). -/
theorem GammaLinkCircle.IsWedgeLinkTurns.lightlike {a b : ℝ} {h : GammaP C.pt} {k : ℕ}
    (hC : C.IsWedgeLinkTurns θ a b h k) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hk : 1 ≤ k)
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t) :
    C.IsLightlikePositiveGlue ∧ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  have hθ := hC.1
  obtain ⟨E, D, g, hD, hfix, hgb, hg, hg1⟩ := hC.factor hp.ge hab hnf
  have hpar : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  have hle : ∀ x, g x ≤ x := by
    rcases (hpar.le_or_ge hfix).1 with h1 | h1
    · exfalso; have := h1 b; linarith
    · exact h1
  have hk' : (1 : ℤ) ≤ 2 * k := by omega
  have hneg : C.IsLightlikeNegative :=
    ⟨hp, θ, hθ, E, D, _, 2 * k, g, hD, hk', hfix, hpar, rfl, hle⟩
  exact ⟨GammaLinkCircle.isLightlikePositiveGlue_iff.2 hneg, hneg.isPositiveGlue,
    fun hr => hg1 (hr.factor_eq hθ hD hfix rfl).2⟩

/-- **`bbsrem:degk`'s wedge sentence, read on the link** (l.1334–1336, DEC-250 (a)): the link of the
wedge `[a, b]` turning `k` times around `c`, glued by `h`, is the `k`-fold cover, by a
`(Γ_p, ℓ(p))`-morphism, of the link of the wedge `[a₁, b] ⊆ [a, b]` turning once, glued by a `k`-th
root `ρ₁` of `h` in `Γ_p`; the cover suspends to a branched covering `𝔢(L) → 𝔢(L₁)` (gx's notion,
DEC-227), branched exactly at the apices for `k ≥ 2`; positivity of record is kept. -/
theorem GammaLinkCircle.IsWedgeLinkTurns.cover {a b : ℝ} {h : GammaP C.pt} {k : ℕ}
    (hC : C.IsWedgeLinkTurns θ a b h k) (hq : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄)) (hk : 1 ≤ k)
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t) :
    ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (cs₁ : ChartedSpace (Link C.pt) L₁)
      (hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP C.pt) (Link C.pt))) (hL₁ : IsCircle L₁)
      (a₁ : ℝ) (ρ₁ : GammaP C.pt) (pr : L → L₁),
      (GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁).IsWedgeLink θ a₁ b ρ₁ ∧ ρ₁ ^ k = h ∧
      a ≤ a₁ ∧ a₁ < b ∧ (∀ t ∈ Icc a₁ b, ρ₁ • linkCover C.pt θ t ≠ linkCover C.pt θ t) ∧
      IsCoveringMap pr ∧ (∀ y, Nat.card (pr ⁻¹' {y}) = k) ∧
      (letI := C.atlas; letI := cs₁; IsGXMorphism (GammaP C.pt) (Link C.pt) pr) ∧
      (C.IsPositiveGlue ↔ (GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁).IsPositiveGlue) ∧
      ∀ Δ₁ : (GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁).DevData, ∃ Δ : C.DevData,
        Δ.suspStructure.IsMorphism Δ₁.suspStructure (BiSusp.map pr) ∧
        IsBranchedCovering (BiSusp.map pr) ∧
        (2 ≤ k → branchingLocus (BiSusp.map pr) = BiSusp.poles L₁) := by
  have hθ := hC.1
  obtain ⟨E, D, g, hD, hfix, hgb, hg, hg1⟩ := hC.factor hq hab hnf
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, E₁, D₁, g₁, pr, E', h₁, hg₁, hg₁k, -, -, hcov, hcard, hmor,
    hhyp, hpar, -, hsn, -, hln, hsusp⟩ := bbsrem_degk_link_hs hθ hD hq hk hfix rfl
  obtain ⟨ρ₁, hρ₁⟩ := h₁.exists_linkCover_apply
  have hg₁ρ : ∀ t, linkCover C.pt θ (g₁ t) = ρ₁ • linkCover C.pt θ t := fun t => by
    rw [← hρ₁, GTilde.coe_mul_apply, GTilde.delta_zpow_apply,
      show ((2 : ℤ) : ℝ) = 2 * ((1 : ℤ) : ℝ) by norm_num, linkCover_add_two_mul]
  have hρk : ρ₁ ^ k = h := by
    refine gammaP_eq_of_eqOn C.pt isOpen_univ univ_nonempty fun σ _ => ?_
    obtain ⟨t, rfl⟩ := linkCover_surjective C.pt θ σ
    show (ρ₁ ^ k) • linkCover C.pt θ t = h • linkCover C.pt θ t
    rw [← linkCover_pow_apply hg₁ρ k t, hg₁k, hg]
  have hk0 : k ≠ 0 := by omega
  have hlt : g₁ b < b := by
    by_contra hcon
    have := GTilde.le_pow_apply_of_le_apply (not_lt.1 hcon) k
    rw [hg₁k, hgb] at this
    linarith
  have hge : a ≤ g₁ b := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h2 : g₁ (g₁ b) ≤ g₁ b := (GTilde.strictMono g₁).monotone hlt.le
    have := GTilde.pow_apply_le_of_apply_le h2 m
    rw [← GTilde.pow_succ_apply, hg₁k, hgb] at this
    exact this
  have hnf₁ : ∀ t ∈ Icc (g₁ b) b, ρ₁ • linkCover C.pt θ t ≠ linkCover C.pt θ t := by
    intro t ht e
    have hpow : ∀ n : ℕ, (ρ₁ ^ n) • linkCover C.pt θ t = linkCover C.pt θ t := by
      intro n
      induction n with
      | zero => rw [pow_zero, one_smul]
      | succ n ih => rw [pow_succ, mul_smul, e, ih]
    exact hnf t ⟨hge.trans ht.1, ht.2⟩ (hρk ▸ hpow k)
  have hg₁1 : g₁ ≠ 1 := fun e => hg1 (by rw [← hg₁k, e, one_pow])
  have hsign : C.IsPositiveGlue ↔ (GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁).IsPositiveGlue := by
    have hk2 : (1 : ℤ) ≤ 2 * k := by omega
    rcases hq.lt_or_eq with hq' | hq'
    · have hp : C.pt ∈ HS.piece 2 .deSitter := hq'
      have hh : GTilde.IsHyperbolic g := (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1
      rw [GammaLinkCircle.isPositiveGlue_iff_of_deSitter hp hθ hD hk2 hfix hh rfl,
        GammaLinkCircle.isPositiveGlue_iff_of_deSitter (C := GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁)
          hp hθ h₁ (by norm_num) hg₁ ((hhyp hp).1 hh) rfl]
      exact hsn
    · have hh : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hq'.symm hg hfix).2 hg1
      rw [GammaLinkCircle.isPositiveGlue_iff_of_null hq'.symm hθ hD hk2 hfix hh rfl,
        GammaLinkCircle.isPositiveGlue_iff_of_null (C := GammaLinkCircle.mk C.pt cs₁ hcs₁ hL₁)
          hq'.symm hθ h₁ (by norm_num) hg₁ ((hpar hq'.symm).1 hh) rfl]
      exact hln
  refine ⟨L₁, inferInstance, cs₁, hcs₁, hL₁, g₁ b, ρ₁, pr, ⟨hθ, E₁, D₁, _, h₁, hρ₁, ?_⟩, hρk, hge,
    hlt, hnf₁, hcov, hcard, hmor, hsign, fun Δ₁ => ?_⟩
  · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
  · obtain ⟨Δ, -, -, -, -, hm, hb, -, hbl, -, -⟩ := hsusp Δ₁
    exact ⟨Δ, hm, hb, hbl⟩

end Circle

/-! ## 5. Instances -/

/-- **The tachyon wedge** (l.1196–1227 read on the link at `c`): at every `p ∈ dS²`, an oriented `θ`,
a wedge `[a, b]` of future time-like directions (`W`, between `Q₁` and `Q₂`, inside `i⁺`) and
`h ∈ Γ_p` sending the direction of `b` to that of `a` and fixing no direction of `[a, b]`. -/
theorem exists_tachyon_wedge {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP p), IsOrientedTangent p θ ∧ a < b ∧
      b < a + 1 ∧ h • linkCover p θ b = linkCover p θ a ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      ∀ t ∈ Icc a b, linkCover p θ t ∈ dsFutureDirs p := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  obtain ⟨A, g, hA1, hg, hfix, hh⟩ := exists_gammaP_lift_fixed hp θ
  obtain ⟨A', G, hA1', hG, hfix', hh', hT⟩ : ∃ (A' : GammaP p) (G : GTilde), A' ≠ 1 ∧
      (∀ t, linkCover p θ (G t) = A' • linkCover p θ t) ∧ (∃ x, G x = x) ∧
      GTilde.IsHyperbolic G ∧ ∀ t, linkCover p θ t ∈ dsFutureDirs p ∪ dsPastDirs p → G t < t := by
    rcases timelike_spacelike_dir hp hA1 hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩
    · have hgi : ∀ t, linkCover p θ (g⁻¹ t) = A⁻¹ • linkCover p θ t := fun t => by
        rw [eq_inv_smul_iff, ← hg, GTilde.apply_inv_apply]
      obtain ⟨x, hx⟩ := hfix
      have hhi : GTilde.IsHyperbolic g⁻¹ := isHyperbolic_of_linkCover hp hgi (by
        rw [map_inv]; exact inv_ne_one.2 hh.toPSL_ne_one)
      refine ⟨A⁻¹, g⁻¹, inv_ne_one.2 hA1, hgi, ⟨x, (inv_apply_eq_self_iff g x).2 hx⟩, hhi,
        fun t ht => ?_⟩
      have := GTilde.strictMono g⁻¹ (hT t ht)
      rwa [GTilde.inv_apply_apply] at this
    · exact ⟨A, g, hA1, hg, hfix, hh, hT⟩
  obtain ⟨σ, hσ⟩ := (isConnected_dsFutureDirs hp).nonempty
  obtain ⟨t, rfl⟩ := linkCover_surjective p θ σ
  have hGt : G t < t := hT t (Or.inl hσ)
  obtain ⟨a, b, hat, htb, hba, ha, hb, hfe⟩ := hh'.exists_consecutive hfix' hGt.ne
  obtain ⟨hFc, -, -⟩ := arc_structure_of_deSitter hp hA1' hG hfix' (hat.trans htb) hba ha hb hfe
    ⟨t, ⟨hat, htb⟩, hσ⟩
  have haG : a < G t := by have := GTilde.strictMono G hat; rwa [ha] at this
  have hfut : ∀ u ∈ Icc (G t) t, linkCover p θ u ∈ dsFutureDirs p := fun u hu =>
    (hFc u).2 ⟨0, by simp only [Int.cast_zero, mul_zero, add_zero]
                     exact ⟨haG.trans_le hu.1, hu.2.trans_lt htb⟩⟩
  refine ⟨θ, G t, t, A', hθ, hGt, by linarith, (hG t).symm, fun u hu e => ?_, hfut⟩
  have hGu : G u = u := by
    have hn : linkCover p θ (G u) = linkCover p θ u := by rw [hG, e]
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p θ).1 hn
    have h1 := GTilde.sub_one_lt_apply_of_fixed hfix' u
    have h2 := GTilde.apply_lt_delta_of_fixed hfix' u
    rw [GTilde.delta_apply] at h2
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [this, Int.cast_zero, mul_zero, add_zero] at hn
    exact hn.symm
  exact (minkQ_neg_of_timelike (Or.inl (hfut u hu))).ne ((fixed_iff_null hp hA1' hG hfix' u).1 hGu)

/-- **The tachyon link `c` of `T_m` is positive and deflects towards `L₂`** (l.1228–1250): at every
`p ∈ dS²` the link of the tachyon wedge is a non-regular positive space-like circle of degree `2`
(lifted holonomy `δ² g`, `g ≠ 1`); the paper's holonomy `g⁻¹` sends `Q₁` (`a`) onto `Q₂` (`b`);
and for **every** oriented lifted pair and decomposition, `g⁻¹` moves every direction of `I⁺`
strictly towards the right extremity of its component. -/
theorem exists_tachyon_link {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP p),
      a < b ∧ (∀ t ∈ Icc a b, linkCover p θ t ∈ dsFutureDirs p) ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
        (GammaLinkCircle.mk p cs hcs hL).IsWedgeLink θ a b h ∧
        (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk p cs hcs hL).IsRegular ∧
        (∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧
          (∃ x, g x = x) ∧ g ≠ 1 ∧ g⁻¹ a = b) ∧
        ∀ (θ' : TpHS p ≃ₗ[ℝ] ℂ) (E' : ℝ → L) (D' : ℝ → ℝ) (f' : GTilde) (k' : ℤ) (g' : GTilde),
          IsOrientedTangent p θ' → (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ' E' D' f' →
          1 ≤ k' → (∃ x, g' x = x) → f' = GTilde.delta ^ k' * g' →
          ∀ y ∈ (GammaLinkCircle.mk p cs hcs hL).iPlusTilde E' D', y < g'⁻¹ y ∧
            g'⁻¹ y < sSup (connectedComponentIn
              ((GammaLinkCircle.mk p cs hcs hL).iPlusTilde E' D') y) := by
  have hq : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  obtain ⟨θ, a, b, h, hθ, hab, hba, hh, hnf, hfut⟩ := exists_tachyon_wedge hp
  obtain ⟨L, _, cs, hcs, hL, hC⟩ :=
    exists_isWedgeLink p hθ hab (by linarith) h hh (Or.inr hnf)
  obtain ⟨hneg, -, -, -, hreg⟩ := hC.spacelike hp hab hnf (Or.inl (hfut b ⟨hab.le, le_rfl⟩))
  have hP := hneg.isPositiveGlue
  have hC' := hC
  obtain ⟨-, E, D, f, hD, hf, hfb⟩ := hC'
  obtain ⟨-, g, hfg, hfix, hgb, -, hg1⟩ := wedge_factor hq.le hf hab hfb hnf
  subst hfg
  refine ⟨θ, a, b, h, hab, hfut, hnf, L, inferInstance, cs, hcs, hL, hC,
    hP, hreg, ⟨E, D, g, hD, hfix, hg1, by rw [← hgb, GTilde.inv_apply_apply]⟩,
    fun θ' E' D' f' k' g' hθ' h' hk' hg' hfg' => ?_⟩
  have hg'1 := GammaLinkCircle.IsLiftedDev.factor_ne_one (C := GammaLinkCircle.mk p cs hcs hL)
    hθ hθ' hD h' hfix hg' rfl hfg' hg1
  exact (GammaLinkCircle.IsLiftedDev.isPositiveGlue_iff_deflect
    (C := GammaLinkCircle.mk p cs hcs hL) h' hp hθ' hk' hg' hg'1 hfg').1 hP

/-- **A negative tachyon deflects the other way**: at every `p ∈ dS²`, a space-like circle of degree
`2`, not positive, with an oriented lifted pair, and for every oriented lifted pair and
decomposition `g⁻¹` moves every direction of `I⁺` strictly towards the left extremity. -/
theorem exists_negative_tachyon_link {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ)
      (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), C.pt = p ∧ IsOrientedTangent C.pt θ ∧
      C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧
      GTilde.IsHyperbolic g ∧ ¬ C.IsPositiveGlue ∧
      ∀ (θ' : TpHS C.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L) (D' : ℝ → ℝ) (f' : GTilde) (k' : ℤ) (g' : GTilde),
        IsOrientedTangent C.pt θ' → C.IsLiftedDev θ' E' D' f' → 1 ≤ k' → (∃ x, g' x = x) →
        f' = GTilde.delta ^ k' * g' → ∀ y ∈ C.iPlusTilde E' D',
          sInf (connectedComponentIn (C.iPlusTilde E' D') y) < g'⁻¹ y ∧ g'⁻¹ y < y := by
  obtain ⟨⟨L, _, C, θ, E, D, g, hCp, hθ, hD, hfix, hh, hpos⟩, -⟩ :=
    exists_spacelike_degree_two_mul hp (k := 1) le_rfl
  have hD2 : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) := by simpa using hD
  have hp' : C.pt ∈ HS.piece 2 .deSitter := hCp ▸ hp
  have hn := hpos.not_isPositiveGlue
  exact ⟨L, inferInstance, C, θ, E, D, g, hCp, hθ, hD2, hfix, hh, hn,
    fun θ' E' D' f' k' g' hθ' h' hk' hg' hfg' =>
      (h'.not_isPositiveGlue_iff_deflect hp' hθ' hk' hg' hfg').1 hn⟩

/-- **A positive and a negative photon** (`bbsrem:positive_negative2`): at every light-like `p`, a
positive light-like circle of degree `2` whose holonomy moves every non-fixed direction to the right
(attracting), and a negative one moving them to the left (repelling). -/
theorem exists_photon_links {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ)
        (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), C.pt = p ∧ IsOrientedTangent C.pt θ ∧
        C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧
        GTilde.IsParabolic g ∧ C.IsPositiveGlue ∧ ∀ y, g y ≠ y →
          y < g⁻¹ y ∧ g⁻¹ y < sSup (connectedComponentIn {z | g z ≠ z} y)) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (θ : TpHS C.pt ≃ₗ[ℝ] ℂ)
        (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), C.pt = p ∧ IsOrientedTangent C.pt θ ∧
        C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧
        GTilde.IsParabolic g ∧ ¬ C.IsPositiveGlue ∧ ∀ y, g y ≠ y →
          sInf (connectedComponentIn {z | g z ≠ z} y) < g⁻¹ y ∧ g⁻¹ y < y) := by
  obtain ⟨⟨L, _, C, θ, E, D, g, hCp, hθ, hD, hfix, hpar, hlpos⟩,
    ⟨L', _, C', θ', E', D', g', hCp', hθ', hD', hfix', hpar', hlneg⟩⟩ :=
    exists_lightlike_degree_two_mul hp (k := 1) le_rfl
  have hD2 : C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) := by simpa using hD
  have hD2' : C'.IsLiftedDev θ' E' D' (GTilde.delta ^ (2 : ℤ) * g') := by simpa using hD'
  have hp₁ : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hCp ▸ hp
  have hp₂ : Causal.Flat.minkQ (C'.pt : 𝕄) = 0 := hCp' ▸ hp
  have hg1 : g ≠ 1 := fun e => hpar.2 (by rw [e, map_one])
  have hg1' : g' ≠ 1 := fun e => hpar'.2 (by rw [e, map_one])
  have hP := hlneg.isPositiveGlue
  have hN := hlpos.not_isPositiveGlue
  exact ⟨⟨L', inferInstance, C', θ', E', D', g', hCp', hθ', hD2', hfix', hpar', hP,
      (hD2'.isPositiveGlue_iff_deflect_of_null hp₂ hθ' (by norm_num) hfix' hg1' rfl).1 hP⟩,
    ⟨L, inferInstance, C, θ, E, D, g, hCp, hθ, hD2, hfix, hpar, hN,
      (hD2.not_isPositiveGlue_iff_deflect_of_null hp₁ hθ (by norm_num) hfix hg1 rfl).1 hN⟩⟩

/-- **The tachyon wedge turning `k` times** (`bbsrem:degk`): at every `p ∈ dS²` and every `k ≥ 1`,
the link of the tachyon wedge turning `k` times is positive, not regular, of degree `2k`, and the
`k`-fold cover of a tachyon wedge link turning once. -/
theorem exists_tachyon_link_turns {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP p), a < b ∧
      (∀ t ∈ Icc a b, linkCover p θ t ∈ dsFutureDirs p) ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
        (GammaLinkCircle.mk p cs hcs hL).IsWedgeLinkTurns θ a b h k ∧
        (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk p cs hcs hL).IsRegular ∧
        (∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E D (GTilde.delta ^ (2 * k : ℤ) * g) ∧
          (∃ x, g x = x) ∧ GTilde.IsHyperbolic g) ∧
        ∃ (L₁ : Type) (_ : TopologicalSpace L₁) (cs₁ : ChartedSpace (Link p) L₁)
          (hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP p) (Link p))) (hL₁ : IsCircle L₁)
          (a₁ : ℝ) (ρ₁ : GammaP p) (pr : L → L₁),
          (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsWedgeLink θ a₁ b ρ₁ ∧ ρ₁ ^ k = h ∧
          (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsPositiveGlue ∧ IsCoveringMap pr ∧
          (∀ y, Nat.card (pr ⁻¹' {y}) = k) ∧
          (letI := cs; letI := cs₁; IsGXMorphism (GammaP p) (Link p) pr) := by
  have hq : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  obtain ⟨θ, a, b, h, hθ, hab, -, hh, hnf, hfut⟩ := exists_tachyon_wedge hp
  obtain ⟨L, _, cs, hcs, hL, hC⟩ := exists_isWedgeLinkTurns p hθ hq.le hab h hh hnf hk
  obtain ⟨-, hP, hreg⟩ := hC.spacelike hp hk hab hnf (Or.inl (hfut b ⟨hab.le, le_rfl⟩))
  obtain ⟨E, D, g, hD, hfix, -, hg, hg1⟩ := hC.factor hq.le hab hnf
  obtain ⟨L₁, _, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, -, -, -, hcov, hcard, hmor, hsign, -⟩ :=
    hC.cover hq.le hk hab hnf
  exact ⟨θ, a, b, h, hab, hfut, hnf, L, inferInstance, cs, hcs, hL, hC, hP, hreg,
    ⟨E, D, g, hD, hfix, (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1⟩,
    L₁, inferInstance, cs₁, hcs₁, hL₁, a₁, ρ₁, pr, hW, hρk, hsign.1 hP, hcov, hcard, hmor⟩

/-- **The point hypotheses are inhabited at explicit points**: `[(1/2, 1, 0)] ∈ dS²` (the point of
`GX.cuttachyon2_instance`), where `GX.exists_tachyon_link`, `GX.exists_negative_tachyon_link` and
`GX.exists_tachyon_link_turns` apply, and `[(1, 1, 0)] ∈ ∂ℍ²₊`, light-like, where
`GX.exists_photon_links` applies. -/
theorem tachyon_photon_instances :
    Cheminsing.defPath (Cheminsing.qPt 0) (1 / 2) ∈ HS.piece 2 .deSitter ∧
      Causal.Flat.minkQ (Cheminsing.qPt 0 : 𝕄) = 0 := by
  exact ⟨cuttachyon2_instance.1, Cheminsing.bdPlus_null (Cheminsing.qPt_mem 0)⟩

end GX
