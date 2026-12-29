import GX.BTZ.CuspTube
import GX.BTZ.CuspFill
import GX.BTZ.EGeZeroCaps

/-!
# btz § 4.2: the filled manifold is Cauchy-compact

Target `T-btz-surj-fill-cauchy` (`roadmap/roadmap.toml`), step 6 of `campaign/T-btz-headline-repr/PLAN.md`, § 2. `papers/btz/legacy/labeled/BTZ_1.tex`.
0 `sorry`, standard axioms. No row is marked: this is one step of `btzprop:surjective` (l.1250); the whole is `GX/BTZ/Headline.lean`.

> Finally, the line `ℝ₊* × c ⊂ M` admits a spear neighborhood and is thus locally modeled on `𝔼₀`. We can conclude following the same arguments as before to show the
> `t` coordinate is a Cauchy time function and that `M` is globally hyperbolic. (l.1246)
>
> […] is called Cauchy-compact […] if there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is compact (l.227)

`B = Γ∖D(S)` is globally hyperbolic, with Cauchy surface `Γ∖S`; its cusps are filled by BTZ lines (`GX.CuspFill`). In each tube `Γ∖S` is the graph
`τ = r/2 + κ²/2r`, which goes up to infinity along the line. It is replaced there by a graph over the whole disc.

## Main declarations

* `exists_fill_cauchyCompact`: the steps 3 to 6 together. From `CCAction Γ S`, a projection `pr : D(S) → B`, `S` smooth and space-like (`EqAt ⊤ S`), finitely many cusps
  (`IsCusp`), none taken into another by `Γ`: the filling `M`; for every filling, the capped surface; and `IsSmoothCauchyCompact` when the rest of `Γ∖S` is compact.
* `exists_capped`: for any filling `E` of a family of cusps of a flat globally hyperbolic `B`, and any smooth Cauchy surface `S` of `B` that is
  `τ = r/2 + κ_j²/2r` in the tubes: caps `T_j` (`IsCap`), equal to `r/2 + κ_j²/2r` for `r ≥ ε_j`, and a smooth Cauchy surface of `M` that is their graphs.
* `isCompact_capped`, `isSmoothCauchyCompact_fill`: it is compact if `S ⊆ K ∪ ⋃ {r < ρ_j}`, `K` compact, `ρ_j < R_j`. `existsUnique_line`: it cuts each line once.
* `exists_cuspFamily`: the tubes of the cusps of `Γ∖D(S)` as a `GX.CuspFill.CuspFamily`, `φ_i = pr ∘ g_i ∘ 𝒟₀`, `R_i = λ_i r₀_i`, `a_i = κ_i²/2R_i`.
* `EqAt`, `isSmoothCauchySurface_surface`: `Γ∖S` is a smooth space-like Cauchy surface of `B` if `S` is, near each point, the zero set of a smooth function whose
  differential has a space-like kernel; `eqAt_hyperboloid`: `ℋ` is.
* `exists_level_four_capped`: an instance, with one cusp of level 4.

**The proof.** The cap, its Cauchy property and its smoothness are those of `GX.EGeZeroCaps` (`CapFamily`, `isCauchySurface_cap`, `isSpacelikeSurface_cap`,
`isSurface_cap`), which hold for a given finite family of spears with a cusp of the surface, when some Cauchy surface `S′` of `M` meets the lines in these spears. What is done
here is the choice of the spears (`exists_cuspSpear`): the radius `r_j ≤ κ_j, ε_j`, `r_j < R_j`; the vertex `v_j`, with `a_j < v_j < κ_j²/2r_j`, so that the spear is in the full
tube and its head under the cusp, and `v_j` under the point of the `j`-th line on `S′`, which exists since `M` is globally hyperbolic. Compactness: the capped
surface is closed, and is covered by the image of `K` and by the parts `r ≤ max(ρ_j, ε_j)` of the graphs of `T_j`, images of closed discs.

## Hypothesis checklist

| the title | here |
|---|---|
| « the surface `Γ∖S`, in each tube the graph `τ = r/2 + κ²/2r` » | ✓ proved for `Γ∖S` (`exists_cuspFamily`), hypothesis `hgr` for a general `B` |
| « smooth » | ✓ `IsSmoothCauchyCompact` (DEC-365 (b)): `C^∞` at the BTZ points too. ⚠ carried on `S`: `EqAt ⊤ S x`, `x ∈ S`; `S` is smooth in the text's sense, and its tangent planes space-like |
| « compact » | ⚠ hypothesis: `S ⊆ Γ(K ∪ ⋃ cusp parts of radii ρ_i)`, `K ⊆ S` compact, `ρ_i < r₀_i`. It is l.1159 (finite area) for `S`: steps 7, 9 |
| `ρ_i < r₀_i` strictly | ✓ no loss, by hand: `S` is closed, so it has the points `r = r₀_i` of `p_i + κ_iℋ`, and `ρ_i = r₀_i` comes down to `ρ_i = r₀_i/2` with a larger `K` |
| `ρ_j < R_j` strictly, in `isCompact_capped` | ⚠ needed for a general `B`, by hand: if `B` is one blunt tube, `S` its graph, `K = ∅` serves for `ρ = R`, and `S` capped is an open disc |
| finitely many cusps | ✓ `[Finite ι]`, the `s` of l.291 |
| globally hyperbolic | ✓ `GX.CuspFill.Filling.globallyHyperbolic` |

## SCOPE (disclosed)

* The compactness of the rest is a hypothesis. No instance of it is in this file: in `exists_level_four_capped` one cusp of six is filled. For the six it is
  `GX.LevelFour.exists_compact_rest`, and all the hypotheses hold together in `GX.LevelFour.exists_level_four_filling` (`GX/BTZ/LevelFourInstance.lean`).
* « Space-like » is asked at the regular points only (DEC-365 (c)); near the lines the surface is `τ` = constant (`IsCap.flat`).
* The capped surface is not shown here to be connected, nor `M` to be `Σ × ℝ`: `GX.SurjConstruct.exists_product_of_marking`, for a marked `M`.
* `M` is not shown to be Cauchy-maximal. Its maximal Cauchy extension, with the marking: `GX.SurjConstruct.exists_maximal_extension`.
* `B`, `ι`, `M` are in `Type`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real Pointwise ContDiff

namespace CuspFillCauchy

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold
open EGeZeroSpears (Mod0 co none_ne_twoPi)
open E0 (rad fcoord)
open CuspFill (tube bluntTube CuspFamily Filling)
open CuspCauchy (IsSmoothCauchySurface IsSpacelikeSurface dr)
open EGeZeroAddParam (IsSurface)
open EGeZeroBluntInside (CuspSpear IsInner mem_spear_vert)
open EGeZeroCaps (CapSpear CapFamily)
open SmoothCauchy (IsSmoothCauchyCompact)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr

/-! ## 1. The profile `τ = r/2 + κ²/2r` of a cusp -/

section Profile

/-- **The cusp of `Γ∖S`**, as a function on the punctured disc: `τ = r/2 + κ²/2r`. -/
noncomputable def prof (κ : ℝ) (z : ℂ) : ℝ := ‖z‖ / 2 + κ ^ 2 / (2 * ‖z‖)

variable {κ : ℝ}

theorem contDiffAt_prof (κ : ℝ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (prof κ) z := by
  have h : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz
  exact (h.div_const 2).add (contDiffAt_const.div (contDiffAt_const.mul h) (by simpa using hz))

/-- **It is space-like**: its metric is `κ² dr²/r² + r² dθ²`. -/
theorem ds2_prof (hκ : 0 < κ) {z : ℂ} (hz : z ≠ 0) (t : ℝ) {b : ℂ} (hb : b ≠ 0) : 0 < ds2 none (t, z) (fderiv ℝ (prof κ) z b, b) := by
  obtain ⟨L, hL, hLb⟩ := CuspCauchy.hasFDerivAt_norm hz
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : HasDerivAt (fun r : ℝ => r / 2 + κ ^ 2 / (2 * r)) (1 / 2 - κ ^ 2 / (2 * ‖z‖ ^ 2)) ‖z‖ := by
    have h2 := ((hasDerivAt_id ‖z‖).div_const 2).add ((hasDerivAt_const ‖z‖ (κ ^ 2)).div ((hasDerivAt_id ‖z‖).const_mul 2) (by simpa using hz))
    refine h2.congr_deriv ?_
    simp only [id]; field_simp; ring
  have h2 : HasFDerivAt (prof κ) ((1 / 2 - κ ^ 2 / (2 * ‖z‖ ^ 2)) • L) z := h1.comp_hasFDerivAt z hL
  rw [CuspCauchy.ds2_none hz, h2.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hLb]
  -- `dr² ≤ |b|²`, with `b = 0` when `dr = 0` and `|b| = 0`
  have h3 : dr z b ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [dr, mul_pow, ← sq_abs (b / z).re]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (b / z)) 2
    rw [norm_div, div_pow, le_div_iff₀ (by positivity)] at h4
    linarith
  have h5 : 0 < ‖b‖ ^ 2 := by have := norm_pos_iff.2 hb; positivity
  have h6 : 0 < κ ^ 2 / ‖z‖ ^ 2 := by positivity
  have e : -2 * ((1 / 2 - κ ^ 2 / (2 * ‖z‖ ^ 2)) * dr z b) * dr z b + ‖b‖ ^ 2 = ‖b‖ ^ 2 - dr z b ^ 2 + κ ^ 2 / ‖z‖ ^ 2 * dr z b ^ 2 := by
    field_simp; ring
  rw [e]
  rcases (sq_nonneg (dr z b)).eq_or_lt with h7 | h7
  · rw [← h7]; linarith
  · have := mul_pos h6 h7; linarith

theorem tendsto_prof (hκ : 0 < κ) : Tendsto (prof κ) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨by simpa using (continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz => norm_pos_iff.2 hz⟩
  have h2 : Tendsto (fun z : ℂ => κ ^ 2 / 2 * ‖z‖⁻¹) (𝓝[≠] 0) atTop := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono (fun z => ?_) h2
  have : κ ^ 2 / 2 * ‖z‖⁻¹ = κ ^ 2 / (2 * ‖z‖) := by rw [← div_eq_mul_inv, div_div]
  rw [prof, this]; linarith [norm_nonneg z]

/-- `τ − r/2 = κ²/2r` decreases. -/
theorem lt_prof {a R : ℝ} (hκ : 0 < κ) (ha : a ≤ κ ^ 2 / (2 * R)) {z : ℂ} (h0 : z ≠ 0) (h : ‖z‖ < R) : a + ‖z‖ / 2 < prof κ z := by
  have hr := norm_pos_iff.2 h0
  have : κ ^ 2 / (2 * R) < κ ^ 2 / (2 * ‖z‖) := div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  rw [prof]; linarith

/-- **A cap of the cusp** in the tube `{r < R, τ − r/2 > a}`: a smooth function on the whole plane, equal to `r/2 + κ²/2r` for `r ≥ ε`, not above it, constant near
`r = 0`, whose graph over the disc is in the tube. -/
structure IsCap (a R κ ε : ℝ) (T : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ T
  eq : ∀ z, ε ≤ ‖z‖ → T z = prof κ z
  le : ∀ z, z ≠ 0 → T z ≤ prof κ z
  flat : ∀ᶠ z in 𝓝 0, T z = T 0
  above : ∀ z, ‖z‖ < R → a + ‖z‖ / 2 < T z

end Profile

/-! ## 2. The surface with its cusps capped, in a filling -/

section Cap

variable {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] {ι : Type} {𝒯 : CuspFamily B ι} {M : Type} [TopologicalSpace M]
  [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality B} {D : Causal.Causality M} {S : Set B} {κ : ι → ℝ}

/-- The point `(t, z)` of a tube. -/
theorem mem_tube_iff {a R t : ℝ} {z : ℂ} : co.symm (t, z) ∈ tube a R ↔ a + ‖z‖ / 2 < t ∧ ‖z‖ < R := by
  show a < fcoord (co (co.symm (t, z))) ∧ rad (co (co.symm (t, z))) < R ↔ _
  rw [co.apply_symm_apply, fcoord, rad]
  exact and_congr ⟨fun h => by simp only at h; linarith, fun h => by simp only; linarith⟩ Iff.rfl

/-- `B` is the part of `M` off the BTZ lines. -/
theorem isInner (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) :
    IsInner C D ⊤ E.incl where
  source := hC
  target := hD
  gh_source := hG
  gh_target := E.globallyHyperbolic hC hG hreg hD
  mor := E.isBTZEmbedding.2
  emb := EGeZeroExtensionCausality.isOpenEmbedding hC hD E.isBTZEmbedding.2 E.isBTZEmbedding.1.injective
  conv := ⟨subset_univ _, fun _ _ _ _ _ _ => trivial⟩
  mem_range_iff y := by
    rw [E.range_incl hC hD (eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b))]
    exact (and_iff_right trivial).symm

/-- In the full tube too the image of `S` is the graph of the profile, off the axis. -/
theorem full_mem_iff (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D)
    (hgr : ∀ j x, 𝒯.φ j x ∈ S ↔ (co x.1).1 = prof (κ j) (co x.1).2) (j : ι) (x : tube (𝒯.a j) (𝒯.R j)) :
    E.full j x ∈ E.incl '' S ↔ (co (x : Mod0)).2 ≠ 0 ∧ (co (x : Mod0)).1 = prof (κ j) (co (x : Mod0)).2 := by
  have h0 : singType B 0 = ∅ := eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)
  by_cases hx : (co (x : Mod0)).2 = 0
  · refine ⟨?_, fun h => absurd hx h.1⟩
    rintro ⟨b, -, hb⟩
    have h1 : E.full j x ∈ singType M 0 := (CuspFill.mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).2 (E0.rad_eq_zero.2 hx)
    exact absurd h1 ((E.range_incl hC hD h0).subset ⟨b, hb⟩)
  · let y : bluntTube (𝒯.a j) (𝒯.R j) := ⟨x, x.2.1, norm_pos_iff.2 hx, x.2.2⟩
    have h1 : E.full j x = E.incl (𝒯.φ j y) := E.full_eq j y
    rw [h1, E.isBTZEmbedding.1.injective.mem_set_image, hgr j y]
    exact (and_iff_right hx).symm

/-- **The spear of a cusp**: with radius `R′`, `R′ < R`, `R′ ≤ κ`, and vertex `v`, `a < v < κ²/2R′`, it is in the full tube and `S` has in it the cusp `τ = r/2 + κ²/2r`. -/
theorem exists_cuspSpear (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D)
    (hgr : ∀ j x, 𝒯.φ j x ∈ S ↔ (co x.1).1 = prof (κ j) (co x.1).2) (j : ι) (hκ : 0 < κ j) {v r : ℝ} (hr : 0 < r) (hrR : r < 𝒯.R j) (hrκ : r ≤ κ j)
    (hv : 𝒯.a j < v) (hv' : v < κ j ^ 2 / (2 * r)) :
    ∃ Q : CuspSpear (E.incl '' S), Q.R = r ∧ Q.v = v ∧ Q.τ = prof (κ j) ∧ Q.e.source = range (E.full j) ∧
      ∀ x : tube (𝒯.a j) (𝒯.R j), Q.e (E.full j x) = co (x : Mod0) ∧ Q.e.symm (co (x : Mod0)) = E.full j x := by
  have hne : (tube (𝒯.a j) (𝒯.R j) : Set Mod0).Nonempty := ⟨co.symm (v, 0), mem_tube_iff.2 ⟨by simpa using hv, by simpa using 𝒯.R_pos j⟩⟩
  obtain ⟨e, he, hes, het, hea⟩ := EGeZeroSpears.exists_chart_of_map (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) hne
  have hsub : E0Spear.spear v r ⊆ e.target := fun x hx => by
    rw [het]
    show co.symm x ∈ tube (𝒯.a j) (𝒯.R j)
    refine ⟨?_, ?_⟩ <;> rw [co.apply_symm_apply]
    · exact hv.trans_le hx.1
    · exact hx.2.trans_lt hrR
  refine ⟨⟨e, v, r, prof (κ j), he, hr, hsub, fun z h0 h1 => ?_, fun z h0 _ => contDiffAt_prof _ (norm_pos_iff.1 h0),
    fun z h0 _ b hb => ds2_prof hκ (norm_pos_iff.1 h0) _ hb, tendsto_prof hκ, fun x hx => ?_⟩, rfl, rfl, rfl, hes, hea⟩
  · have h2 : κ j ^ 2 / (2 * ‖z‖) - κ j ^ 2 / (2 * r) = κ j ^ 2 * (r - ‖z‖) / (2 * (r * ‖z‖)) := by field_simp
    have h3 : (r - ‖z‖) / 2 ≤ κ j ^ 2 * (r - ‖z‖) / (2 * (r * ‖z‖)) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      have h4 : r * ‖z‖ ≤ κ j ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 h1)]
    rw [prof]; linarith
  · have hxt := hsub hx
    rw [het] at hxt
    have h1 := (hea ⟨co.symm x, hxt⟩).2
    simp only [co.apply_symm_apply] at h1
    rw [h1, full_mem_iff E hC hreg hD hgr]
    simp only [co.apply_symm_apply]

/-- **The surface of `B` with its cusps capped is a smooth Cauchy surface of the filled manifold.** `S` is a smooth space-like Cauchy surface of `B` that is
`τ = r/2 + κ_j²/2r` in the `j`-th tube, `ε_j > 0`; the tubes are finitely many. There are caps `T_j` and a surface `S₁` of `M`, smooth on the axes too, that is
`S` off the tubes and the graph of `T_j`, over the whole disc `r < R_j`, in the `j`-th one. -/
theorem exists_capped [Finite ι] (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D)
    (hS : IsSmoothCauchySurface C S) (hκ : ∀ j, 0 < κ j) (ha : ∀ j, 𝒯.a j ≤ κ j ^ 2 / (2 * 𝒯.R j))
    (hgr : ∀ j x, 𝒯.φ j x ∈ S ↔ (co x.1).1 = prof (κ j) (co x.1).2) {ε : ι → ℝ} (hε : ∀ j, 0 < ε j) :
    ∃ (T : ι → ℂ → ℝ) (S₁ : Set M), (∀ j, IsCap (𝒯.a j) (𝒯.R j) (κ j) (ε j) (T j)) ∧ (IsSmoothCauchySurface D S₁ ∧ IsSurface ∞ S₁) ∧
      (∀ j, ∀ x : tube (𝒯.a j) (𝒯.R j), E.full j x ∈ S₁ ↔ (co (x : Mod0)).1 = T j (co (x : Mod0)).2) ∧
      ∀ m ∉ ⋃ j, range (E.full j), m ∈ S₁ ↔ m ∈ E.incl '' S := by
  classical
  have hin := isInner E hC hG hreg hD
  have hGD := hin.gh_target
  have hac : ∀ {S₁ : Set M}, D.IsCauchySurface S₁ → D.IsAcausal S₁ := fun h => EGeZeroTube.isAcausal hD hGD h
  -- some Cauchy surface of `M`, and a height under its points on the lines
  obtain ⟨S', hS'⟩ := exists_isCauchySurface hD hGD
  have hlow : ∀ j, ∃ t, 𝒯.a j < t ∧ ∀ x : tube (𝒯.a j) (𝒯.R j), rad (co (x : Mod0)) = 0 → E.full j x ∈ S' → t ≤ (co (x : Mod0)).1 := fun j => by
    by_cases h : ∃ x : tube (𝒯.a j) (𝒯.R j), rad (co (x : Mod0)) = 0 ∧ E.full j x ∈ S'
    · obtain ⟨x, hx, hxS⟩ := h
      have h2 : ∀ y : tube (𝒯.a j) (𝒯.R j), rad (co (y : Mod0)) = 0 → 𝒯.a j < (co (y : Mod0)).1 := fun y hy => by
        have := y.2.1; rwa [E0.fcoord_of_axis (E0.rad_eq_zero.1 hy)] at this
      refine ⟨_, h2 x hx, fun y hy hyS => ?_⟩
      by_contra hlt
      have h3 : D.le ⊤ (E.full j y) (E.full j x) := CuspFill.tube_le hD (E.full_isAEMorphism j) (E.full_isOpenEmbedding j)
        ((E0.le_axis_iff (E0.rad_eq_zero.1 hy)).2 (by rw [E0.fcoord_of_axis (E0.rad_eq_zero.1 hx)]; exact (not_le.1 hlt).le))
      have h4 := (E.full_isOpenEmbedding j).injective (hac hS' _ hyS _ hxS h3)
      rw [h4] at hlt; exact hlt le_rfl
    · exact ⟨𝒯.a j + 1, by linarith, fun x hx hxS => absurd ⟨x, hx, hxS⟩ h⟩
  choose t hat ht using hlow
  -- the spears
  set r : ι → ℝ := fun j => min (𝒯.R j / 2) (min (κ j) (ε j)) with hr
  have hr0 : ∀ j, 0 < r j := fun j => lt_min (half_pos (𝒯.R_pos j)) (lt_min (hκ j) (hε j))
  have hrR : ∀ j, r j < 𝒯.R j := fun j => (min_le_left _ _).trans_lt (half_lt_self (𝒯.R_pos j))
  have hrκ : ∀ j, r j ≤ κ j := fun j => (min_le_right _ _).trans (min_le_left _ _)
  have hrε : ∀ j, r j ≤ ε j := fun j => (min_le_right _ _).trans (min_le_right _ _)
  have hv : ∀ j, ∃ v, 𝒯.a j < v ∧ v < min (t j) (κ j ^ 2 / (2 * r j)) := fun j => exists_between (lt_min (hat j) ((ha j).trans_lt
    (div_lt_div_of_pos_left (pow_pos (hκ j) 2) (by linarith [hr0 j]) (by linarith [hrR j]))))
  choose v hav hv using hv
  choose Q hQR hQv hQτ hQs hQe using fun j =>
    exists_cuspSpear E hC hreg hD hgr j (hκ j) (hr0 j) (hrR j) (hrκ j) (hav j) ((hv j).trans_le (min_le_right _ _))
  choose P hPQ hPρ using fun j => EGeZeroCaps.exists_capSpear (Q j) (ρ := r j / 2) (half_pos (hr0 j)) (by rw [hQR]; exact half_lt_self (hr0 j))
  have hbR : ∀ j, (P j).Q.body ⊆ range (E.full j) := fun j y hy => by
    rw [hPQ] at hy; rw [← hQs]; exact (EGeZeroCaps.mem_body.1 hy).1
  have hb : ∀ j, ∀ x : tube (𝒯.a j) (𝒯.R j), E.full j x ∈ (P j).Q.body ↔ v j ≤ fcoord (co (x : Mod0)) ∧ ‖(co (x : Mod0)).2‖ ≤ r j := fun j x => by
    rw [hPQ, EGeZeroCaps.mem_body, (hQe j x).1, hQv, hQR, hQs]
    exact and_iff_right ⟨x, rfl⟩
  let F : CapFamily (E.incl '' S) :=
    { ι := ι
      D := P
      disjoint := fun i j hij => (E.full_disjoint hij).mono (hbR i) (hbR j)
      locallyFinite := locallyFinite_of_finite _ }
  -- the caps
  have hPT : ∀ j z, z ≠ 0 → (P j).T z ≤ prof (κ j) z := fun j z hz => by have := (P j).T_le hz; rwa [hPQ, hQτ] at this
  have hPe : ∀ j z, r j / 2 ≤ ‖z‖ → ‖z‖ ≤ r j → (P j).T z = prof (κ j) z := fun j z h1 h2 => by
    have := (P j).T_eq (z := z) (by rw [hPρ]; exact h1) (by rw [hPQ, hQR]; exact h2); rwa [hPQ, hQτ] at this
  have hPa : ∀ j z, ‖z‖ ≤ r j → v j + r j / 2 < (P j).T z := fun j z h => by
    have := (P j).above (z := z) (by rw [hPQ, hQR]; exact h); rwa [hPQ, hQv, hQR] at this
  let T : ι → ℂ → ℝ := fun j z => if ‖z‖ ≤ r j then (P j).T z else prof (κ j) z
  have hT1 : ∀ j z, ‖z‖ ≤ r j → T j z = (P j).T z := fun j z h => if_pos h
  have hT2 : ∀ j z, r j / 2 ≤ ‖z‖ → T j z = prof (κ j) z := fun j z h => by
    by_cases h1 : ‖z‖ ≤ r j
    · rw [hT1 j z h1, hPe j z h h1]
    · exact if_neg h1
  have hcap : ∀ j, IsCap (𝒯.a j) (𝒯.R j) (κ j) (ε j) (T j) := fun j => by
    have hr0 := hr0 j
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ ≤ r j := by
      have : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < r j := continuous_norm.continuousAt.eventually (gt_mem_nhds (by simpa using hr0))
      exact this.mono fun _ h => h.le
    refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz => hT2 j z (by linarith [hrε j]), fun z hz => ?_, ?_, fun z hz => ?_⟩
    · by_cases h1 : ‖z‖ < r j
      · refine ((P j).contDiffAt_T (by rw [hPQ, hQR]; exact h1.le)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw using hT1 j w (le_of_lt hw)
      · have h2 : r j / 2 < ‖z‖ := by linarith [not_lt.1 h1]
        refine (contDiffAt_prof (κ j) (norm_pos_iff.1 (by linarith))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h2] with w hw using hT2 j w (le_of_lt hw)
    · by_cases h1 : ‖z‖ ≤ r j
      · rw [hT1 j z h1]; exact hPT j z hz
      · exact (if_neg h1).le
    · filter_upwards [hev, (P j).eventually_T_eq] with z h1 h2
      rw [hT1 j z h1, h2, hT1 j 0 (by simpa using hr0.le), (P j).T_zero]
    · by_cases h1 : ‖z‖ ≤ r j
      · rw [hT1 j z h1]; have := hPa j z h1; have := hav j; linarith
      · rw [show T j z = _ from if_neg h1]
        exact lt_prof (hκ j) (ha j) (norm_pos_iff.1 (hr0.trans (not_le.1 h1))) hz
  have hsp : IsSpacelikeSurface ⊤ (E.incl '' S) := by
    rintro _ ⟨b, hb, rfl⟩ -
    refine AbsMaxPrinted.isSpacelikeAt_map (n := ⊤) le_top hin.mor hin.emb ?_
    rw [preimage_image_eq _ hin.emb.injective]
    exact hS.spacelike b hb (hreg ▸ mem_univ b)
  have hsf : IsSurface ∞ (E.incl '' S) := by
    rintro _ ⟨b, hb, rfl⟩
    exact EGeZeroCaps.isSurfaceAt_map (n := ⊤) le_top hD.isEManifold hin.mor hin.emb
      (SmoothCauchy.isSurfaceAt_of_isSpacelikeAt (n := ⊤) le_top (hS.spacelike b hb (hreg ▸ mem_univ b)))
  have hcau : D.IsCauchySurface F.cap := EGeZeroCaps.isCauchySurface_cap hin hS.cauchy F hS' fun m hm => by
    obtain ⟨j, x, rfl, hx⟩ := E.exists_axis hC hD (eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)) hm.2
    refine mem_iUnion.2 ⟨j, (hb j x).2 ⟨?_, ?_⟩⟩
    · rw [E0.fcoord_of_axis (E0.rad_eq_zero.1 hx)]
      exact ((hv j).le.trans (min_le_left _ _)).trans (ht j x hx hm.1)
    · rw [show ‖(co (x : Mod0)).2‖ = 0 from hx]; exact (hr0 j).le
  refine ⟨T, F.cap, hcap, ⟨⟨hcau, EGeZeroCaps.isSpacelikeSurface_cap hD hGD hsp⟩, EGeZeroCaps.isSurface_cap hD hGD hsf⟩, fun j x => ?_, fun m hm => ?_⟩
  · by_cases h1 : E.full j x ∈ (P j).Q.body
    · rw [CapFamily.mem_cap_of_body (F := F) (i := j) h1, hT1 j _ ((hb j x).1 h1).2]
      show ((P j).Q.e _).1 = (P j).T ((P j).Q.e _).2 ↔ _
      rw [hPQ, (hQe j x).1]
    · have h2 : E.full j x ∉ ⋃ i, (F.D i).tube := fun h2 => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h2
        have h3 := (P i).tube_subset hi
        by_cases hij : i = j
        · subst hij; exact h1 h3
        · exact Set.disjoint_left.1 (E.full_disjoint hij) (hbR i h3) ⟨x, rfl⟩
      rw [CapFamily.mem_cap_of_not_tube h2, full_mem_iff E hC hreg hD hgr]
      rw [hb] at h1
      set z := (co (x : Mod0)).2 with hz
      have hf : fcoord (co (x : Mod0)) = (co (x : Mod0)).1 - ‖z‖ / 2 := rfl
      by_cases h3 : ‖z‖ ≤ r j
      · have h4 : fcoord (co (x : Mod0)) < v j := not_le.1 fun h => h1 ⟨h, h3⟩
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have h5 := lt_prof (hκ j) (a := v j) ((hv j).le.trans (min_le_right _ _)) h.1 (lt_of_le_of_ne h3 fun h6 => ?_)
          · rw [hf, h.2] at h4; linarith
          · rw [hf, h.2, prof, h6] at h4
            have := (hv j).trans_le (min_le_right _ _); linarith
        · rw [hT1 j z h3] at h
          have := hPa j z h3
          rw [hf, h] at h4; linarith
      · have h4 : z ≠ 0 := norm_pos_iff.1 ((hr0 j).trans (not_le.1 h3))
        rw [show T j z = _ from if_neg h3]
        exact and_iff_right h4
  · exact CapFamily.mem_cap_of_not_tube fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hm (mem_iUnion.2 ⟨i, hbR i ((P i).tube_subset hi)⟩)

/-- **The capped surface cuts each BTZ line in one point.** -/
theorem existsUnique_line (E : Filling 𝒯 M) {j : ι} {T : ℂ → ℝ} {ε : ℝ} (hT : IsCap (𝒯.a j) (𝒯.R j) (κ j) ε T) {S₁ : Set M}
    (h : ∀ x : tube (𝒯.a j) (𝒯.R j), E.full j x ∈ S₁ ↔ (co (x : Mod0)).1 = T (co (x : Mod0)).2) : ∃! m, m ∈ S₁ ∧ m ∈ E.line j := by
  have h0 : co.symm (T 0, 0) ∈ tube (𝒯.a j) (𝒯.R j) := mem_tube_iff.2 ⟨hT.above 0 (by simpa using 𝒯.R_pos j), by simpa using 𝒯.R_pos j⟩
  refine ⟨E.full j ⟨_, h0⟩, ⟨(h _).2 (by simp only [co.apply_symm_apply]), _, ?_, rfl⟩, ?_⟩
  · show rad (co (co.symm (T 0, 0))) = 0
    rw [co.apply_symm_apply]; exact E0.rad_eq_zero.2 rfl
  · rintro _ ⟨h1, x, hx, rfl⟩
    have h2 : (co (x : Mod0)).2 = 0 := E0.rad_eq_zero.1 hx
    refine congrArg (E.full j) (Subtype.ext (co.injective ?_))
    rw [h, h2] at h1
    rw [co.apply_symm_apply]; exact Prod.ext h1 h2

/-- **The part `r ≤ ρ` of a cap is compact**, `ρ < R`. -/
theorem isCompact_part (E : Filling 𝒯 M) {j : ι} {T : ℂ → ℝ} {ε ρ : ℝ} (hT : IsCap (𝒯.a j) (𝒯.R j) (κ j) ε T) (hρ : ρ < 𝒯.R j) :
    IsCompact (E.full j '' {x | (co (x : Mod0)).1 = T (co (x : Mod0)).2 ∧ ‖(co (x : Mod0)).2‖ ≤ ρ}) := by
  refine IsCompact.image ?_ (E.full_isOpenEmbedding j).continuous
  have h1 : IsCompact ((fun z : ℂ => co.symm (T z, z)) '' Metric.closedBall 0 ρ) :=
    (isCompact_closedBall _ _).image (co.symm.continuous.comp (hT.smooth.continuous.prodMk continuous_id))
  have h2 : (fun z : ℂ => co.symm (T z, z)) '' Metric.closedBall 0 ρ ⊆ tube (𝒯.a j) (𝒯.R j) := by
    rintro _ ⟨z, hz, rfl⟩
    have := (mem_closedBall_zero_iff.1 hz).trans_lt hρ
    exact mem_tube_iff.2 ⟨hT.above z this, this⟩
  have h3 : IsCompact (Subtype.val ⁻¹' ((fun z : ℂ => co.symm (T z, z)) '' Metric.closedBall 0 ρ) : Set (tube (𝒯.a j) (𝒯.R j))) :=
    IsInducing.subtypeVal.isCompact_preimage' h1 (by rw [Subtype.range_coe]; exact h2)
  convert h3 using 1
  ext x
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨(co (x : Mod0)).2, mem_closedBall_zero_iff.2 h4, ?_⟩
    simp only
    rw [← h3]; exact co.symm_apply_apply _
  · rintro ⟨z, hz, h3⟩
    have h4 : co (x : Mod0) = (T z, z) := by rw [← h3]; exact co.apply_symm_apply _
    show (co (x : Mod0)).1 = T (co (x : Mod0)).2 ∧ ‖(co (x : Mod0)).2‖ ≤ ρ
    rw [h4]; exact ⟨rfl, mem_closedBall_zero_iff.1 hz⟩

/-- **The capped surface is compact** if `S` is covered by a compact set and by the cusps `r < ρ_j`, with `ρ_j < R_j`. -/
theorem isCompact_capped [Finite ι] (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D)
    (hgr : ∀ j x, 𝒯.φ j x ∈ S ↔ (co x.1).1 = prof (κ j) (co x.1).2) {ε ρ : ι → ℝ} (hε : ∀ j, ε j < 𝒯.R j) (hε0 : ∀ j, 0 < ε j) (hρ : ∀ j, ρ j < 𝒯.R j) {K : Set B}
    (hK : IsCompact K) (hcov : S ⊆ K ∪ ⋃ j, 𝒯.φ j '' {x | rad (co (x : Mod0)) < ρ j}) {T : ι → ℂ → ℝ} {S₁ : Set M} (hT : ∀ j, IsCap (𝒯.a j) (𝒯.R j) (κ j) (ε j) (T j))
    (hS₁ : D.IsCauchySurface S₁) (h1 : ∀ j, ∀ x : tube (𝒯.a j) (𝒯.R j), E.full j x ∈ S₁ ↔ (co (x : Mod0)).1 = T j (co (x : Mod0)).2)
    (h2 : ∀ m ∉ ⋃ j, range (E.full j), m ∈ S₁ ↔ m ∈ E.incl '' S) : IsCompact S₁ := by
  have hc : IsCompact (E.incl '' K ∪ ⋃ j, E.full j '' {x | (co (x : Mod0)).1 = T j (co (x : Mod0)).2 ∧ ‖(co (x : Mod0)).2‖ ≤ max (ρ j) (ε j)}) :=
    (hK.image E.isBTZEmbedding.1.continuous).union (isCompact_iUnion fun j => isCompact_part E (hT j) (max_lt (hρ j) (hε j)))
  refine hc.of_isClosed_subset (CuspCauchy.isClosed_of_cauchy hD (E.globallyHyperbolic hC hG hreg hD) hS₁) fun m hm => ?_
  have hφ : ∀ i x, E.incl (𝒯.φ i x) ∈ range (E.full i) := fun i x => ⟨_, E.full_eq i x⟩
  by_cases hr : m ∈ ⋃ j, range (E.full j)
  · obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hr
    have h3 := (h1 j x).1 hm
    by_cases h4 : ‖(co (x : Mod0)).2‖ ≤ max (ρ j) (ε j)
    · exact Or.inr (mem_iUnion.2 ⟨j, x, ⟨h3, h4⟩, rfl⟩)
    · have h4 := not_le.1 h4
      let y : bluntTube (𝒯.a j) (𝒯.R j) := ⟨x, x.2.1, (hε0 j).trans ((le_max_right _ _).trans_lt h4), x.2.2⟩
      have h5 : E.full j x = E.incl (𝒯.φ j y) := E.full_eq j y
      have h6 : 𝒯.φ j y ∈ S := (hgr j y).2 (h3.trans ((hT j).eq _ ((le_max_right _ _).trans h4.le)))
      rcases hcov h6 with h7 | h7
      · exact Or.inl ⟨_, h7, h5.symm⟩
      · obtain ⟨i, w, hw, h8⟩ := mem_iUnion.1 h7
        exfalso
        by_cases hij : i = j
        · subst hij
          obtain rfl := 𝒯.injective _ h8
          exact absurd (show ‖(co (x : Mod0)).2‖ < ρ i from hw) (not_lt.2 ((le_max_left _ _).trans h4.le))
        · exact Set.disjoint_left.1 (𝒯.disjoint hij) ⟨w, h8⟩ ⟨y, rfl⟩
  · obtain ⟨b, hb, rfl⟩ := (h2 m hr).1 hm
    rcases hcov hb with h7 | h7
    · exact Or.inl ⟨b, h7, rfl⟩
    · obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 h7
      exact absurd (mem_iUnion.2 ⟨i, hφ i w⟩) hr

/-- **The filled manifold is Cauchy-compact** (l.227), in the strong sense: the surface is smooth at the BTZ points too. -/
theorem isSmoothCauchyCompact_fill [Finite ι] (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D)
    (hS : IsSmoothCauchySurface C S) (hκ : ∀ j, 0 < κ j) (ha : ∀ j, 𝒯.a j ≤ κ j ^ 2 / (2 * 𝒯.R j))
    (hgr : ∀ j x, 𝒯.φ j x ∈ S ↔ (co x.1).1 = prof (κ j) (co x.1).2) {ρ : ι → ℝ} (hρ : ∀ j, ρ j < 𝒯.R j) {K : Set B} (hK : IsCompact K)
    (hcov : S ⊆ K ∪ ⋃ j, 𝒯.φ j '' {x | rad (co (x : Mod0)) < ρ j}) : IsSmoothCauchyCompact D := by
  have h2 := fun j => half_pos (𝒯.R_pos j)
  obtain ⟨T, S₁, h3, h4, h5, h6⟩ := exists_capped E hC hG hreg hD hS hκ ha hgr h2
  exact ⟨S₁, h4.1, h4.2, isCompact_capped E hC hG hreg hD hgr (fun j => half_lt_self (𝒯.R_pos j)) h2 hρ hK hcov h3 h4.1.cauchy h5 h6⟩

end Cap

/-! ## 3. `Γ∖S` is smooth and space-like when `S` is -/

section Smooth

open Causal.Flat
open DomainQuotient (IsQuotProj domOpens preimage_surface isCauchySurface_surface)

universe u

variable {d : ℕ}

/-- `S` is near `p` the zero set of a `C^n` function with a space-like kernel. -/
def EqAt (n : ℕ∞) (S : Set (Causal.Minkowski d)) (p : Causal.Minkowski d) : Prop :=
  ∃ F : Causal.Minkowski d → ℝ, ContDiffAt ℝ n F p ∧
    (∀ w : Causal.Minkowski d, w ≠ 0 → fderiv ℝ F p w = 0 → 0 < Causal.Flat.minkQ w) ∧ ∀ᶠ y in 𝓝 p, y ∈ S ↔ F y = 0

theorem EqAt.smul {n : ℕ∞} (hn : 1 ≤ n) {S : Set (Causal.Minkowski d)} {p : Causal.Minkowski d} (h : EqAt n S p) (g : isom d) :
    EqAt n (g • S) (g • p) := by
  obtain ⟨F, hF, hk, hS⟩ := h
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  have hfun : (fun y : Causal.Minkowski d => g⁻¹ • y) = fun y => linOf g⁻¹ y + trOf g⁻¹ := funext fun y => smul_eq_lin_add _ _
  have hL : Continuous (linOf g⁻¹) := (linOf g⁻¹).toLinearMap.continuous_of_finiteDimensional
  let L : Causal.Minkowski d →L[ℝ] Causal.Minkowski d := ⟨(linOf g⁻¹).toLinearMap, hL⟩
  have hD : ∀ q, HasFDerivAt (fun y : Causal.Minkowski d => g⁻¹ • y) L q := fun q => by
    rw [hfun]; exact L.hasFDerivAt.add_const _
  have hC : ContDiff ℝ n (fun y : Causal.Minkowski d => g⁻¹ • y) := by
    rw [hfun]; exact L.contDiff.add contDiff_const
  have hp : g⁻¹ • g • p = p := inv_smul_smul g p
  have hF' : HasFDerivAt F (fderiv ℝ F p) (g⁻¹ • g • p) := by rw [hp]; exact (hF.differentiableAt hn0).hasFDerivAt
  refine ⟨fun y => F (g⁻¹ • y), ContDiffAt.comp (g • p) (by rw [hp]; exact hF) hC.contDiffAt, fun w hw h0 => ?_, ?_⟩
  · have h5 : HasFDerivAt (fun y : Causal.Minkowski d => F (g⁻¹ • y)) ((fderiv ℝ F p).comp L) (g • p) := hF'.comp (g • p) (hD _)
    rw [h5.fderiv] at h0
    have h1 : 0 < Causal.Flat.minkQ (linOf g⁻¹ w) := hk _ (fun e => hw ((linOf g⁻¹).map_eq_zero_iff.1 e)) h0
    rwa [lorentz.minkQ_apply (linOf_mem _)] at h1
  · have : Tendsto (fun y : Causal.Minkowski d => g⁻¹ • y) (𝓝 (g • p)) (𝓝 p) := by
      have := hC.continuous.tendsto (g • p); rwa [hp] at this
    filter_upwards [this.eventually hS] with y hy
    rw [Set.mem_smul_set_iff_inv_smul_mem, hy]

/-- **`Γ∖S` is smooth and space-like when `S` is**: in the chart of `B` at each point. -/
theorem eqAt_surface {n : ℕ∞} (hn : 1 ≤ n) {Γ : Subgroup (isom d)} {S : Set (Causal.Minkowski d)} {B : FlatSpacetime.{u} d}
    {pr : domOpens S → B} (h : CCAction Γ S) (hpr : IsQuotProj Γ pr) (hS : ∀ p ∈ S, EqAt n S p) {b : B}
    (hb : b ∈ pr '' (Subtype.val ⁻¹' S)) :
    ∃ F : Causal.Minkowski d → ℝ, ContDiffAt ℝ n F (chartAt (Causal.Minkowski d) b b) ∧
      (∀ w : Causal.Minkowski d, w ≠ 0 → fderiv ℝ F (chartAt (Causal.Minkowski d) b b) w = 0 → 0 < Causal.Flat.minkQ w) ∧
      ∀ᶠ y in 𝓝 b, y ∈ pr '' (Subtype.val ⁻¹' S) ↔ F (chartAt (Causal.Minkowski d) b y) = 0 := by
  obtain ⟨p, hp, rfl⟩ := hb
  obtain ⟨g, O, hpO, -, -, hO⟩ := hpr.isometry.exists_opens p
  have hc : ∀ q : domOpens S, chartAt (Causal.Minkowski d) p q = (q : Causal.Minkowski d) := fun q => rfl
  obtain ⟨F, h1, h2, h3⟩ := (hS _ hp).smul hn g
  have hgp : chartAt (Causal.Minkowski d) (pr p) (pr p) = g • (p : Causal.Minkowski d) := by rw [hO p hpO, hc]
  rw [hgp]
  refine ⟨F, h1, h2, ?_⟩
  have h4 : ∀ᶠ q : domOpens S in 𝓝 p, pr q ∈ pr '' (Subtype.val ⁻¹' S) ↔ F (chartAt (Causal.Minkowski d) (pr p) (pr q)) = 0 := by
    have hT : Tendsto (fun q : domOpens S => g • (q : Causal.Minkowski d)) (𝓝 p) (𝓝 (g • (p : Causal.Minkowski d))) :=
      ((continuous_const_smul g).comp continuous_subtype_val).tendsto p
    filter_upwards [hT.eventually h3, O.isOpen.mem_nhds hpO] with q hq hqO
    rw [hO q hqO, hc, ← hq, Set.smul_mem_smul_set_iff, ← mem_preimage, preimage_surface h hpr, mem_preimage]
  rw [← hpr.isometry.isLocalHomeomorph.map_nhds_eq p]
  exact h4

/-- `ℋ` satisfies the hypothesis: the equation is `⟨x, x⟩ + 1`. -/
theorem eqAt_hyperboloid (n : ℕ∞) {p : Causal.Minkowski d} (hp : p ∈ (Causal.Flat.graph (hyperboloid d) : Set (Causal.Minkowski d))) :
    EqAt n (Causal.Flat.graph (hyperboloid d)) p := by
  rw [graph_hyperboloid] at hp
  have hq : (Causal.Flat.minkQ : Causal.Minkowski d → ℝ) = fun y => ‖y.2‖ ^ 2 - y.1 ^ 2 := by
    funext y; simp only [Causal.Flat.minkQ]; try ring
  have hsm : ContDiff ℝ n fun y : Causal.Minkowski d => Causal.Flat.minkQ y + 1 := by
    rw [hq]; exact ((contDiff_snd.norm_sq ℝ).sub (contDiff_fst.pow 2)).add contDiff_const
  have hD : HasFDerivAt (fun y : Causal.Minkowski d => Causal.Flat.minkQ y + 1)
      ((2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ _)) - (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ _) p := by
    rw [hq]
    have h1 := (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := p))
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin d)) (p := p)).pow 2
    refine ((h1.sub h2).add_const 1).congr_fderiv ?_
    ext w <;> simp
  refine ⟨_, hsm.contDiffAt, fun w hw h0 => ?_, ?_⟩
  · rw [hD.fderiv] at h0
    have h3 : minkB p w = 0 := by
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul] at h0
      simp only [minkB]; push_cast at h0; linarith
    by_contra hle
    have hpt : IsFutureTimelike p := ⟨hp.2, by rw [hp.1]; norm_num⟩
    rcases le_total 0 w.1 with h4 | h4
    · exact (minkB_neg_of_isFutureTimelike hpt ⟨h4, not_lt.1 hle⟩ hw).ne h3
    · have h5 : IsFutureCausal (-w) := ⟨by simpa using h4, by simpa [Causal.Flat.minkQ] using not_lt.1 hle⟩
      have := minkB_neg_of_isFutureTimelike hpt h5 (neg_ne_zero.2 hw)
      rw [minkB_neg_right, h3] at this; simp at this
  · filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp.2] with y hy
    rw [graph_hyperboloid]
    exact ⟨fun h => by rw [h.1]; norm_num, fun h => ⟨by linarith, hy⟩⟩

/-- In the form of `GX.CuspCauchy`, for any singular structure on `B` whose atlas has the flat charts. -/
theorem isSpacelikeSurface_surface {n : ℕ∞} (hn : 1 ≤ n) {Γ : Subgroup (isom 2)} {S : Set (Causal.Minkowski 2)} {B : FlatSpacetime.{u} 2}
    [SingularGXStructure (isom 2) (Causal.Minkowski 2) B] (hA : atlas (Causal.Minkowski 2) B ⊆ aeAtlas (isom 2) (Causal.Minkowski 2) B)
    {pr : domOpens S → B} (h : CCAction Γ S) (hpr : IsQuotProj Γ pr) (hS : ∀ p ∈ S, EqAt n S p) :
    CuspCauchy.IsSpacelikeSurface n (pr '' (Subtype.val ⁻¹' S)) := fun b hb _ => by
  obtain ⟨F, h1, h2, h3⟩ := eqAt_surface hn h hpr hS hb
  exact ⟨_, hA (chart_mem_atlas _ b), mem_chart_source _ b, F, h1, h2, h3⟩

theorem isSmoothCauchySurface_surface {Γ : Subgroup (isom 2)} {S : Set (Causal.Minkowski 2)} {B : FlatSpacetime.{u} 2}
    [SingularGXStructure (isom 2) (Causal.Minkowski 2) B] (hA : atlas (Causal.Minkowski 2) B ⊆ aeAtlas (isom 2) (Causal.Minkowski 2) B)
    {pr : domOpens S → B} (h : CCAction Γ S) (hpr : IsQuotProj Γ pr) (hS : ∀ p ∈ S, EqAt ⊤ S p) :
    CuspCauchy.IsSmoothCauchySurface (flatCausality 2 B) (pr '' (Subtype.val ⁻¹' S)) :=
  ⟨isCauchySurface_surface h hpr, isSpacelikeSurface_surface le_top hA h hpr hS⟩

end Smooth

/-! ## 4. The cusps of `Γ∖D(S)` as the data of the filling -/

section Family

open CuspTube hiding co
open Causal.Flat (linOf minkB)
open DomainQuotient (IsQuotProj domOpens)

variable {B : Causal.Flat.FlatSpacetime.{0} 2}

/-- The regular part of the tube is one set in the two files. -/
def toReg {v R : ℝ} (x : CuspFill.bluntTube v R) : regTube v R :=
  ⟨⟨x.1, x.2.1, x.2.2.2⟩, fun h => x.2.2.1.ne' (norm_eq_zero.2 ((mem_singType_tubeMfd_iff _).1 h))⟩

theorem cd_toReg {v R : ℝ} (x : CuspFill.bluntTube v R) : cd (toReg x) = EGeZeroSpears.co x.1 := rfl

theorem toReg_injective {v R : ℝ} : Injective (toReg : CuspFill.bluntTube v R → regTube v R) := fun _ _ h =>
  Subtype.ext (EGeZeroSpears.co.injective (congrArg cd h))

/-- **The cusps of `Γ∖D(S)` as the data of the filling.** `S` with `CCAction Γ S`, `B = Γ∖D(S)`, `(p i, u i, κ i, r₀ i, c i)` cusps of `S`, no `γ ∈ Γ` taking a
point of one cusp part in another. -/
theorem exists_cuspFamily {ι : Type} {Γ : Subgroup (Causal.Flat.isom 2)} {S : Set (Causal.Minkowski 2)} {pr : domOpens S → B}
    (hS : Causal.Flat.CCAction Γ S) (hπ : IsQuotProj Γ pr) {p u : ι → Causal.Minkowski 2} {κ r₀ : ι → ℝ} {c : ι → Causal.Flat.isom 2}
    (h : ∀ i, IsCusp Γ S (p i) (u i) (κ i) (r₀ i) (c i))
    (hd : Pairwise fun i i' => ∀ γ ∈ Γ, Disjoint (γ • cuspPart (p i) (u i) (κ i) (r₀ i)) (cuspPart (p i') (u i') (κ i') (r₀ i'))) :
    letI := CuspFill.flatStr B
    ∃ (l : ι → ℝ) (g : ι → Causal.Flat.isom 2) (𝒯 : CuspFill.CuspFamily B ι),
      (∀ i, 0 < l i ∧ g i • (0 : Causal.Minkowski 2) = p i ∧ linOf (g i) u₀ = l i • u i ∧
        (c i = g i * btzHol 0 (2 * π) * (g i)⁻¹ ∨ c i = g i * btzHol 0 (-(2 * π)) * (g i)⁻¹)) ∧
      (∀ i, 𝒯.R i = l i * r₀ i ∧ 𝒯.a i = κ i ^ 2 / (2 * (l i * r₀ i))) ∧
      (∀ i x θ, E0.Polar (EGeZeroSpears.co x.1) θ →
        ∃ h, 𝒯.φ i x = pr ⟨g i • btzPaperDev ((EGeZeroSpears.co x.1).1, E0.rad (EGeZeroSpears.co x.1), θ), h⟩) ∧
      (∀ i, range (𝒯.φ i) = pr '' (Subtype.val ⁻¹' cuspTube (p i) (u i) (κ i) (r₀ i))) ∧
      ∀ i x, 𝒯.φ i x ∈ pr '' (Subtype.val ⁻¹' S) ↔
        (EGeZeroSpears.co x.1).1 = E0.rad (EGeZeroSpears.co x.1) / 2 + κ i ^ 2 / (2 * E0.rad (EGeZeroSpears.co x.1)) := by
  letI := CuspFill.flatStr B
  choose l hl g hg hgu hc j hj hr using fun i => exists_tubeEmbedding_domOpens hS hπ (h i)
  have hrange : ∀ i, range (fun x : CuspFill.bluntTube (κ i ^ 2 / (2 * (l i * r₀ i))) (l i * r₀ i) => (j i (toReg x) : B)) =
      pr '' (Subtype.val ⁻¹' cuspTube (p i) (u i) (κ i) (r₀ i)) := fun i => by
    rw [← hr i]
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨x.1.1, x.1.2.1, rad_cd_pos x, x.1.2.2⟩, congrArg (j i) (Subtype.ext rfl)⟩
  refine ⟨l, g, ⟨fun i => κ i ^ 2 / (2 * (l i * r₀ i)), fun i => l i * r₀ i, fun i => mul_pos (hl i) (h i).r₀_pos,
    fun i x => j i (toReg x), fun i => ?_, fun i => (hj i).isOpenEmbedding.injective.comp toReg_injective, fun i i' hii' => ?_⟩,
    fun i => ⟨hl i, hg i, hgu i, hc i⟩, fun i => ⟨rfl, rfl⟩, fun i x θ hθ => (hj i).apply (toReg x) θ hθ, hrange, fun i x => (hj i).mem_surface_iff (toReg x)⟩
  · refine CuspFill.isAEMorphism_of_quotient hπ.isometry (g i) fun P hP hw => ?_
    have hP' : 0 < hgt 0 u₀ P := by rw [hgt, sub_zero]; have := CuspFill.minkB_nu P; change minkB P u₀ = _ at this; rw [this, neg_neg]; exact hP
    obtain ⟨w, θ, hθ, -, hd⟩ := exists_dv_eq (g := 1) (p := 0) (u := u₀) (one_smul _ _) rfl hP'
    have hPw : CuspFill.wrap P = EGeZeroSpears.co.symm w := by
      rw [← CuspFill.wrap_dev hθ, ← hd, dv, one_smul, btzPaperDev_eq_nullToMink]; rfl
    have hco : cd (toReg ⟨CuspFill.wrap P, hw⟩) = w := by rw [cd_toReg]; show EGeZeroSpears.co (CuspFill.wrap P) = w; rw [hPw, Homeomorph.apply_symm_apply]
    obtain ⟨h1, h2⟩ := (hj i).apply (toReg ⟨CuspFill.wrap P, hw⟩) θ (by rw [hco]; exact hθ)
    have h3 : btzPaperDev ((cd (toReg ⟨CuspFill.wrap P, hw⟩)).1, E0.rad (cd (toReg ⟨CuspFill.wrap P, hw⟩)), θ) = P := by
      rw [hco, ← hd, dv, one_smul]
    refine ⟨by rw [← h3]; exact h1, h2.trans (congrArg pr (Subtype.ext ?_))⟩
    exact congrArg (g i • ·) h3
  · refine (Set.disjoint_of_subset (hrange i).le (hrange i').le ?_)
    exact disjoint_image_tube hS.cc.entire.acausal (fun γ hγ => (hS.inv γ hγ).subset) hπ (h i) (h i') (hd hii')

/-- **The filled manifold of `Γ∖D(S)` is Cauchy-compact** (steps 3 to 6 together). `S` entire, acausal, null-saturated, `Γ` free and proper on it; `S` of class `C^∞`,
space-like; `(p i, u i, κ i, r₀ i, c i)`, `i ∈ ι` finite, cusps of `S`, no `γ ∈ Γ` taking a point of one cusp part in another. Then the tubes of the cusps are a `CuspFamily`
of `B = Γ∖D(S)`, and it has a filling `M`, a globally hyperbolic `𝔼₀`-manifold, connected, `reg(M) = B`, with one BTZ line for each cusp; and for any filling `M`:
* for all `ε`, `Γ∖S`, with each cusp capped in `r < ε i`, is a smooth space-like Cauchy surface of `M`, smooth on the BTZ lines too, which cuts each line once;
* it is compact, so `M` is Cauchy-compact, if `S ⊆ Γ(K ∪ ⋃ cusp parts of radii ρ i)`, with `K ⊆ S` compact and `ρ i < r₀ i`. -/
theorem exists_fill_cauchyCompact {ι : Type} [Finite ι] {Γ : Subgroup (Causal.Flat.isom 2)} {S : Set (Causal.Minkowski 2)} {pr : domOpens S → B}
    (hS : Causal.Flat.CCAction Γ S) (hπ : IsQuotProj Γ pr) (hsm : ∀ x ∈ S, EqAt ⊤ S x) {p u : ι → Causal.Minkowski 2} {κ r₀ : ι → ℝ} {c : ι → Causal.Flat.isom 2}
    (h : ∀ i, IsCusp Γ S (p i) (u i) (κ i) (r₀ i) (c i))
    (hd : Pairwise fun i i' => ∀ γ ∈ Γ, Disjoint (γ • cuspPart (p i) (u i) (κ i) (r₀ i)) (cuspPart (p i') (u i') (κ i') (r₀ i'))) :
    letI := CuspFill.flatStr B
    ∃ (l : ι → ℝ) (g : ι → Causal.Flat.isom 2) (𝒯 : CuspFamily B ι),
      ((∀ i, 0 < l i ∧ g i • (0 : Causal.Minkowski 2) = p i ∧ linOf (g i) u₀ = l i • u i ∧
          (c i = g i * btzHol 0 (2 * π) * (g i)⁻¹ ∨ c i = g i * btzHol 0 (-(2 * π)) * (g i)⁻¹)) ∧
        (∀ i, 𝒯.R i = l i * r₀ i ∧ 𝒯.a i = κ i ^ 2 / (2 * (l i * r₀ i))) ∧
        ∀ i x θ, E0.Polar (co x.1) θ → ∃ h, 𝒯.φ i x = pr ⟨g i • btzPaperDev ((co x.1).1, rad (co x.1), θ), h⟩) ∧
      (∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (D : Causal.Causality M) (E : Filling 𝒯 M),
        IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ range E.incl = Reg 𝐆 𝐗 M ∧ ConnectedSpace M ∧
          ∃ L : ι ≃ HolonomyPrinted.SingLine M, ∀ j, (L j).1 = E.line j) ∧
      ∀ (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] (D : Causal.Causality M) (E : Filling 𝒯 M), IsSpacetime D →
        (∀ ε : ι → ℝ, (∀ i, 0 < ε i) → ∃ (T : ι → ℂ → ℝ) (S₁ : Set M), (∀ i, IsCap (𝒯.a i) (𝒯.R i) (κ i) (ε i) (T i)) ∧
          (IsSmoothCauchySurface D S₁ ∧ IsSurface ∞ S₁) ∧ (∀ i, ∃! m, m ∈ S₁ ∧ m ∈ E.line i) ∧
          (∀ i, ∀ x : tube (𝒯.a i) (𝒯.R i), E.full i x ∈ S₁ ↔ (co (x : Mod0)).1 = T i (co (x : Mod0)).2) ∧
          ∀ m ∉ ⋃ i, range (E.full i), m ∈ S₁ ↔ m ∈ E.incl '' (pr '' (Subtype.val ⁻¹' S))) ∧
        ∀ (K : Set (Causal.Minkowski 2)) (ρ : ι → ℝ), K ⊆ S → IsCompact K → (∀ i, ρ i < r₀ i) →
          (∀ x ∈ S, ∃ γ ∈ Γ, γ • x ∈ K ∨ ∃ i, γ • x ∈ cuspPart (p i) (u i) (κ i) (ρ i)) → IsSmoothCauchyCompact D := by
  letI := CuspFill.flatStr B
  obtain ⟨l, g, 𝒯, hl, hR, hφ, hrange, hgr⟩ := exists_cuspFamily hS hπ h hd
  have hB := CuspFill.isSpacetime_flatStr B
  have hG : (Causal.Flat.flatCausality 2 B).GloballyHyperbolic := DomainQuotient.globallyHyperbolic hS hπ
  have hreg := CuspFill.reg_flatStr B
  have hκ := fun i => (h i).κ_pos
  have ha : ∀ i, 𝒯.a i ≤ κ i ^ 2 / (2 * 𝒯.R i) := fun i => by rw [(hR i).1, (hR i).2]
  have hsc : IsSmoothCauchySurface (Causal.Flat.flatCausality 2 B) (pr '' (Subtype.val ⁻¹' S)) :=
    isSmoothCauchySurface_surface (fun e he => CuspFill.mem_aeAtlas_flatStr he) hS hπ hsm
  refine ⟨l, g, 𝒯, ⟨hl, hR, hφ⟩, ?_, fun M _ _ D E hD => ⟨fun ε hε => ?_, fun K ρ hKS hK hρ hcov => ?_⟩⟩
  · obtain ⟨M, i1, i2, D, E, h1, h2, h3, h4, h5, h6⟩ := CuspFill.exists_fill hB hG hreg 𝒯
    exact ⟨M, i1, i2, D, E, h1, h2, h3, h4, h5.2 inferInstance, h6⟩
  · obtain ⟨T, S₁, h1, h2, h3, h4⟩ := exists_capped E hB hG hreg hD hsc hκ ha hgr hε
    exact ⟨T, S₁, h1, h2, fun i => existsUnique_line E (h1 i) (h3 i), h3, h4⟩
  · have hsub := DomainQuotient.subset_domOpens hS.cc.entire
    refine isSmoothCauchyCompact_fill E hB hG hreg hD hsc hκ ha hgr (ρ := fun i => l i * ρ i)
      (fun i => by rw [(hR i).1]; exact mul_lt_mul_of_pos_left (hρ i) (hl i).1) (K := pr '' (Subtype.val ⁻¹' K)) ?_ ?_
    · refine IsCompact.image ?_ hπ.isometry.continuous
      exact IsInducing.subtypeVal.isCompact_preimage' hK (by rw [Subtype.range_coe]; exact hKS.trans hsub)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨γ, hγ, hy⟩ := hcov x hx
      have hyD : γ • (x : Causal.Minkowski 2) ∈ domOpens S := hsub (hS.smul_mem hγ hx)
      rw [(hπ.fibre x ⟨_, hyD⟩).2 ⟨γ, hγ, rfl⟩]
      rcases hy with hy | ⟨i, hy⟩
      · exact Or.inl ⟨_, hy, rfl⟩
      · -- the point of the `i`-th tube
        obtain ⟨hl0, hg0, hgu, -⟩ := hl i
        have hy' : γ • (x : Causal.Minkowski 2) ∈ cuspPart (p i) (l i • u i) (κ i) (l i * ρ i) := by rw [cuspPart_smul hl0]; exact hy
        obtain ⟨w, θ, hθ, hw, hwy⟩ := exists_dv_eq hg0 hgu hy'.1
        have h1 : dv (g i) w θ ∈ cuspTube (p i) (l i • u i) (κ i) (l i * r₀ i) := by
          rw [hwy]
          exact cuspPart_subset_cuspTube (hκ i) (cuspPart_mono (mul_le_mul_of_nonneg_left (hρ i).le hl0.le) hy')
        obtain ⟨h2, h3, h4⟩ := (dv_mem_cuspTube_iff hg0 hgu w θ).1 h1
        have h5 : co.symm w ∈ bluntTube (𝒯.a i) (𝒯.R i) := by
          show 𝒯.a i < fcoord (co (co.symm w)) ∧ 0 < rad (co (co.symm w)) ∧ rad (co (co.symm w)) < 𝒯.R i
          rw [co.apply_symm_apply, (hR i).1, (hR i).2]; exact ⟨h4, h2, h3⟩
        refine Or.inr (mem_iUnion.2 ⟨i, ⟨_, h5⟩, ?_, ?_⟩)
        · show rad (co (co.symm w)) < l i * ρ i
          rw [co.apply_symm_apply, hw]; exact hy'.2.1
        · obtain ⟨h6, h7⟩ := hφ i ⟨_, h5⟩ θ (by simp only [co.apply_symm_apply]; exact hθ)
          rw [h7]
          refine congrArg pr (Subtype.ext ?_)
          simp only [co.apply_symm_apply]; exact hwy

end Family

/-! ## 5. An instance: one cusp of level 4 filled and capped -/

section Instance

open CuspTube (u₀ isCusp_level_four)
open Causal.Flat (graph hyperboloid gamma4)
open DomainQuotient (IsQuotProj domOpens)

/-- `ℋ`. -/
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- **An instance**: `Γ∖I⁺(0)`, `Γ` of level 4, with the cusp at infinity filled; `Γ∖ℋ` with this cusp capped is a smooth Cauchy surface of it. All the hypotheses of
`exists_fill_cauchyCompact` but the one of the last clause: the other cusps being left, `Γ∖ℋ` is not compact off this one (by hand). -/
theorem exists_level_four_capped : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (D : Causal.Causality M) (S₁ : Set M),
    IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ ConnectedSpace M ∧ Nonempty (Unit ≃ HolonomyPrinted.SingLine M) ∧
      IsSmoothCauchySurface D S₁ ∧ IsSurface ∞ S₁ ∧ (S₁ ∩ singType M 0).Nonempty := by
  have h : Causal.Flat.CCAction (gamma4 0) ℋ := Causal.Flat.ccAction_gamma4
  obtain ⟨B, hB⟩ := DomainQuotient.exists_quotient_dependenceDomain h
  obtain ⟨pr, hπ⟩ := DomainQuotient.exists_isQuotProj hB
  letI := CuspFill.flatStr B
  obtain ⟨l, g, 𝒯, -, ⟨M, i1, i2, D, E, h1, h2, h3, -, h5, L, hL⟩, h7⟩ := exists_fill_cauchyCompact (ι := Unit) h hπ (fun x hx => eqAt_hyperboloid ⊤ hx)
    (fun _ => isCusp_level_four) fun i k hik => absurd (Subsingleton.elim i k) hik
  obtain ⟨T, S₁, -, h8, h9, -⟩ := (h7 M D E h1).1 (fun _ => 1) fun _ => one_pos
  obtain ⟨m, ⟨hm, x, hx, rfl⟩, -⟩ := h9 ()
  exact ⟨M, i1, i2, D, S₁, h1, h2, h3, h5, ⟨L⟩, h8.1, h8.2, _, hm, (CuspFill.mem_sing_tube (E.full_isAEMorphism ()) (E.full_isOpenEmbedding ()) x).2 hx⟩

end Instance

end CuspFillCauchy

end GX
