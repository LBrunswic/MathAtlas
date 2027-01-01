import GX.BBS.AdSCutGlue

/-!
# The insertion of a wedge `V` (BBS § 3.7): `ũAdS₃` cut along a space-like half-plane `S` bounded by `c`, with a wedge between two space-like half-planes inserted, is a singular AdS spacetime with one singular line, `c`, space-like of degree 2; its sign, in both conventions, is the opposite of that of the line obtained when `V` is removed

Target `T-bbs-ads-photon-cut`, second file (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1276–1278. No label
is marked. 0 `sorry`, standard axioms only.

> If instead of removing a wedge $V$ we insert it in the spacetime obtained by cutting $\uAdS_3$ along a space-like half-plane $S$, we obtain a spacetime with a positive space-like
> singularity of degree $2$. (l.1276–1278)

`V` is the « intersection […] between the past of $S_{2}$ and the future of $S_{1}$ » (l.1271–1272), `S₁`, `S₂` two space-like half-planes with boundary `c`, `S₂` in the future of `S₁`.

## Main declarations (namespace `GX.WedgeInsert`)

`c̃ = GX.adsInstLift`; `S_x = GX.misnerHalfPlane x`, the points of rapidity `x` of `U = GX.ShiftQuotient.misnerDomain = {|θ| < π/2, |t| < y₂}`; `S = S_a`, `S₁ = S_{a₁}`, `S₂ = S_{a₂}`, for all `a` and all `a₁ < a₂`;
`V = GX.SpacelikeWedge.wedge a₁ a₂`; `B_c` the boost of rapidity `c`.

* **The circle** `IsInsertLine Δ a a₁ a₂ τ s₀`, `exists_isInsertLine`: the period is `ℓ(p)` cut at the direction of `S`, then the arc of the directions of `V`, once more; `s₁ = τ a < s₀ + 1` in
  `GX.CutGlueAdS.IsConeGlue`.
* **The rule** `IsInsertLine.maps_spec`: the class map `w ↦ [w]` of `ũAdS₃ ∖ (S ∪ c̃)`, and `K = insertMap`, an isomorphism from `U ⊇ V ∪ S₁ ∪ S₂` into the space, with `K w = [B_{a−a₁} w]` below `S₁` and
  `K w = [B_{a−a₂} w]` above `S₂`: `S₁` is glued to the past copy of `S`, `S₂` to its future copy. The images of `V ∪ S₁ ∪ S₂` and of `ũAdS₃ ∖ (S ∪ c̃)` are disjoint and cover the space less its line.
  **`IsInsertLine.unique`**: a space with two maps that satisfy the rule, the image of `V` being new, contains the glued space less its line, by exactly one map. `IsInsertLine.str_unique`: on
  the glued space, the rule determines the structure, line included. `IsInsertLine.isCurve_insert`: the time-like curves of `U` go through the inserted wedge.
* **The neighbourhoods of the line** `IsInsertLine.tendsto_line_iff`: those of `c̃` in `ũAdS₃`, and those of `c̃` in the closure of `V`.
* **The spacetime** `IsInsertLine.insert_singular`; the signs `IsInsertLine.link_signs`; **the comparison** `IsInsertLine.compare`. **Instance** `insert_instance`.

## The sign, derived from the words

At the direction `p = (0; 1, 0)` of `c̃` the directions `(sinh x; 0, cosh x)` of `S_x` turn in the positive sense as `x` grows (`GX.SpacelikeWedge.exists_strictMono_lift_spaceDir`), so the positive sense crosses `S` from the past to the
future, and a period begins just above `S`, makes a full turn to the past copy of `S`, then crosses `V` from `S₁` to `S₂`. With `ζ = a₂ − a₁` the lifted map has made a full turn and the arc from `S_a` to `S_{a+ζ}`: the lifted holonomy is `δ² g`,
`g` the lift with fixed points of `B_ζ`. It moves the space-like directions to the right, hence the time-like ones to the left, `g x < x` on `I⁺`. In the letter of l.915 with `g` the factor of `ρ(γ₀)` (l.739), that is **not**
`IsPositive`, so negative; with `g` the gluing map, `B_{−ζ}`, which carries `S₂` onto `S₁`, it is `IsPositiveGlue` (the convention of record, DEC-232), positive. When `V` is removed (l.1268–1275) the holonomy is the
inverse: `.spacelike true 2`. So « negative » of l.1275 and « positive » of l.1278 are true in one same convention, and both false in the other.

## Hypothesis checklist: l.1276–1278

| BBS | here |
|---|---|
| « a wedge `V` » | ⚠ the wedge of l.1268–1272, on the side `y₂ > 0` of the geodesic of record: SCOPE (a) |
| « cutting `ũAdS₃` along a space-like half-plane `S` » | ⚠ every `S_a`, with the same boundary `c̃`; the text does not say that `S` has boundary `c`, and it is needed |
| « insert it » | ✓ `maps_spec`, `unique`; the text names no isometry; `B_{a−a₁}`, `B_{a−a₂}` are the only lifts of elements of `G₋₁` that fix `c̃` pointwise and carry `S₁`, `S₂` onto `S` (`GX.SpacelikeWedge.glue_unique`); ⚠ the space, with the line: SCOPE (b) |
| « a spacetime with a […] space-like singularity of degree `2` » | ✓ exactly one, every link |
| « positive » | ⚠ true for `IsPositiveGlue`, false for `IsPositive`: SCOPE (c) |

## SCOPE (disclosed)

* **(a) Normalisation.** `c̃` and the side `|t| < y₂`. A general `c` and the other side follow by isometries, not stated. By hand, the space depends on `ζ = a₂ − a₁` only.
* **(b) The space**, of record by DEC-375 (a). The rule says nothing of the neighbourhoods of the points of `c`. Here they are those of `e(𝔢(L))` (`tendsto_line_iff`). By hand, the space is the quotient of the disjoint union of `ũAdS₃` cut open along `S` and of the
  closure of `V` by the two gluings and the identification of the two copies of `c̃`.
* **(c) « Positive ».** The author means the convention of record (OQ-179, DEC-388), so « positive », l.1278, is right as printed. That insertion and removal have opposite signs depends on no convention.
* **(d) Not here**: a time orientation or a causality on the space, its homeomorphism type, second countability, the insertion of `W` in `ũAdS₃` cut along a time-like annulus (commented out in the source, l.1252–1260). The boosts fix `c̃₊` too; its points are regular here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `StrictMono.orderIsoOfSurjective`, `isProperMap_of_comp_of_t2`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover SpacelikeWedge ShiftQuotient CutGlueAdS

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The boost `B_c = HS.boost 1 c` as a linear map of `ℝ^{1,2}`. -/
local notation "𝐁" c => ((HS.boost (d := 2) 1 c : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- The direction `p = (0; 1, 0)` of `c̃` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

namespace WedgeInsert

/-! ## 1. The circle of the insertion -/

/-- **`S ∪ c̃` is closed**, for the space-like half-plane `S = S_a`. -/
theorem isClosed_halfPlane_union_line (a : ℝ) : IsClosed (misnerHalfPlane a ∪ adsInstLift) := by
  have h : misnerHalfPlane a ∪ adsInstLift = hull a a := by
    rw [hull, Icc_self]; rfl
  rw [h]; exact isClosed_hull a a

theorem domain_subset_range : misnerDomain ⊆ range (adsConeLift 1) := by
  rintro w ⟨h1, h2, -⟩
  have hw' : w ∈ adsConeSheet 1 := by
    refine ⟨?_, ?_⟩
    · rw [Real.arccos_one, sub_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]
    · rw [one_mul]
      have : 0 < (adsCoverMap w).1 := mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
      linarith
  exact ⟨(adsConeHomeo (Or.inl rfl)).symm ⟨w, hw'⟩, congrArg Subtype.val ((adsConeHomeo (Or.inl rfl)).apply_symm_apply ⟨w, hw'⟩)⟩

/-- **`Δ` is developing data of the circle of the insertion** of a wedge of rapidity `ζ = a₂ − a₁ > 0` in `ũAdS₃` cut along `S_a`, read in the chart `GX.adsConeLift 1`:

* the circle is at the direction `p` of `c̃`; from `s₀`, which is the direction of `S_a`, the developing map takes on `]s₀, τ a[` every direction once but that of `S_a` (`glue`), then
  on `[τ a, s₀ + 1]` the directions of `S_x`, `a ≤ x ≤ a + ζ`, once more: `τ x` is the parameter, after a full turn, of the direction of `S_x` (`dir`, `last`);
* the lifted holonomy, `d (s + 1) = h d(s)`, is the boost of rapidity `ζ` (`hol`);
* for an oriented `θ` it has a lifted developing pair of holonomy `δ² g`, `g` a lift of this boost with fixed points (`lifted`). -/
structure IsInsertLine {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (a a₁ a₂ : ℝ) (τ : ℝ → ℝ) (s₀ : ℝ) : Prop where
  lt : a₁ < a₂
  pt_eq : C.pt = p₁
  hol : ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 (a₂ - a₁)
  glue : IsConeGlue Δ (misnerHalfPlane a) adsInstLift (adsConeLift 1) s₀ (τ a)
  cont : Continuous τ
  mono : StrictMono τ
  dir : ∀ x, Δ.d (τ x) = dirOf C.pt (spaceVec x)
  last : τ (a + (a₂ - a₁)) = s₀ + 1
  first : ∀ x, s₀ < τ x
  lt_one : ∀ x x', τ x < τ x' + 1
  lifted : ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde) (k : GammaP C.pt), IsOrientedTangent C.pt θ ∧
    C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (k : Causal.Flat.lorentz 2) = HS.boost 1 (a₂ - a₁) ∧
    (∀ t, linkCover C.pt θ (g t) = k • linkCover C.pt θ t) ∧ ∃ x, g x = x

/-- **The circle of the insertion exists**, for all `a` and all `a₁ < a₂`. -/
theorem exists_isInsertLine (a : ℝ) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (τ : ℝ → ℝ) (s₀ : ℝ),
    IsInsertLine Δ a a₁ a₂ τ s₀ := by
  set ζ := a₂ - a₁ with hζ
  have hζ0 : 0 < ζ := sub_pos.2 h12
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  have hp : p₁ ∈ HS.piece 2 .deSitter := SingularHSStructure.isoBasePt_mem
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed (le_of_lt hp) θ (boostGammaP ζ)
  obtain ⟨T, hTc, hT, hTd, hTlt⟩ := exists_strictMono_lift_spaceDir hθ
  have hgT : ∀ x, g (T x) = T (x + ζ) := fun x => by
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 (show linkCover p₁ θ (g (T x)) = linkCover p₁ θ (T (x + ζ)) by
      rw [hg, hTd, boost_smul_spaceDir, hTd])
    obtain ⟨h1, h2⟩ := CutGlue.GTilde.sub_lt_one_of_fixed hfix (T x)
    have h3 := hTlt x (x + ζ)
    have h4 := hTlt (x + ζ) x
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    rw [hn]; simp
  obtain ⟨L, i, cs, hcs, hL, E, D, hl⟩ := exists_isLiftedDev_delta_sq_mul p₁ θ hg hfix
  have hsurj : range D = univ := hl.range_eq_univ two_ne_zero hfix rfl
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := id hl
  have happ : ∀ s, D (s + 1) = g (D s) + 2 := fun s => by
    rw [hDf, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; norm_num
  have hper : ∀ t, linkCover p₁ θ (t + 2) = linkCover p₁ θ t := fun t => by
    have := linkCover_add_two_mul p₁ θ t 1
    rwa [Int.cast_one, mul_one] at this
  obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData (GammaLinkCircle.mk p₁ cs hcs hL) hE hdev (ρ := boostGammaP ζ) (fun s => by
    show linkCover p₁ θ (D (s + 1)) = _
    rw [happ, hper, hg]; rfl)
  have hd : ∀ s, Δ.d s = linkCover p₁ θ (D s) := fun s => by rw [hΔd]; rfl
  -- the inverse of `D`
  let F := hDm.orderIsoOfSurjective D (range_eq_univ.1 hsurj)
  have hF : ∀ t, D (F.symm t) = t := fun t => F.apply_symm_apply t
  set τ : ℝ → ℝ := fun x => F.symm (T x + 2) with hτ
  have hDτ : ∀ x, D (τ x) = T x + 2 := fun x => hF _
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, D s₀ = T a := ⟨_, hF _⟩
  have hlast : τ (a + ζ) = s₀ + 1 := hDm.injective (by rw [hDτ, happ, hs₀, hgT])
  have hfirst : ∀ x, s₀ < τ x := fun x => hDm.lt_iff_lt.1 (by rw [hDτ, hs₀]; linarith [hTlt a x])
  have himg : D '' Ioo s₀ (τ a) = Ioo (T a) (T a + 2) := by
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨hs₀ ▸ hDm hs.1, hDτ a ▸ hDm hs.2⟩
    · obtain ⟨s, rfl⟩ := hsurj.symm.subset (mem_univ t)
      exact ⟨s, ⟨hDm.lt_iff_lt.1 (hs₀ ▸ ht.1), hDm.lt_iff_lt.1 (hDτ a ▸ ht.2)⟩, rfl⟩
  have hmono : StrictMono τ := fun x y h => F.symm.strictMono (by have := hT h; linarith)
  refine ⟨L, i, _, Δ, τ, s₀, h12, rfl, by rw [hΔh]; rfl, ⟨?_, ⟨1, fun u => ?_⟩, isClosed_halfPlane_union_line a, ?_, coneLift_mem_line_iff, hfirst a, ?_, ?_, ?_⟩,
    ?_, hmono, fun x => ?_, hlast, hfirst, fun x x' => ?_, θ, E, D, g, boostGammaP ζ, hθ, hl, rfl, hg, hfix⟩
  · exact (isOpen_adsConeSheet 1).isOpenEmbedding_subtypeVal.comp (adsConeHomeo (Or.inl rfl)).isOpenEmbedding
  · rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl
  · rintro w (hw | hw)
    · exact domain_subset_range hw.1
    · exact line_subset_range hw
  · rw [← hlast]; exact (hmono (by linarith)).le
  · intro s hs s' hs' e
    rw [hd, hd] at e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 e
    have h1 := himg ▸ mem_image_of_mem D hs
    have h2 := himg ▸ mem_image_of_mem D hs'
    have e1 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have e2 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    exact hDm.injective (by rw [hn]; simp)
  · intro u hu
    rw [coneLift_mem_halfPlane_iff, and_iff_right hu, show Δ.d '' Ioo s₀ (τ a) = linkCover p₁ θ '' Ioo (T a) (T a + 2) by
      rw [← himg, ← image_comp]; exact image_congr fun s _ => hd s]
    constructor
    · rintro e ⟨t, ht, e'⟩
      rw [show dirOf p₁ u = _ from e, ← hTd] at e'
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 e'
      have e1 : (-1 : ℝ) < n := by linarith [ht.2]
      have e2 : (n : ℝ) < 0 := by linarith [ht.1]
      have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (0 : ℤ) := by exact_mod_cast e2
      omega
    · intro e
      obtain ⟨t₀, ht₀⟩ := linkCover_surjective p₁ θ (dirOf p₁ u)
      obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ (T a) t₀
      rcases h1.eq_or_lt with h5 | h5
      · rw [← ht₀, h3, ← h5, hTd]
      · exact absurd ⟨_, ⟨h5, h2⟩, h3.symm.trans ht₀⟩ e
  · exact F.symm.toHomeomorph.continuous.comp (hTc.add continuous_const)
  · rw [hd, hDτ, hper, hTd]; rfl
  · refine hDm.lt_iff_lt.1 ?_
    have h1 : g (T x' + 2) = T (x' + ζ) + 2 := by
      have := GTilde.map_add_int g (T x') 2
      rwa [Int.cast_two, hgT] at this
    rw [hDτ, happ, hDτ, h1]; linarith [hTlt x (x' + ζ)]

namespace IsInsertLine

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {a a₁ a₂ : ℝ} {τ : ℝ → ℝ} {s₀ : ℝ}

theorem pt_mem (h : IsInsertLine Δ a a₁ a₂ τ s₀) : C.pt ∈ HS.piece 2 .deSitter := h.pt_eq ▸ SingularHSStructure.isoBasePt_mem

theorem hol_ne_one (h : IsInsertLine Δ a a₁ a₂ τ s₀) : Δ.hol ≠ 1 := fun h1 => by
  have h2 := h.hol
  rw [h1] at h2
  have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) nullVec).1) h2
  obtain ⟨b0, -, -⟩ := adsBTZBoost_coords (a₂ - a₁) nullVec
  obtain ⟨h0, -, h4⟩ := nullVec_coords
  change nullVec.1 = ((𝐁 (a₂ - a₁)) nullVec).1 at h3
  rw [b0, h0, h4] at h3
  have := Real.exp_eq_one_iff (a₂ - a₁) |>.1 (by rw [← Real.cosh_add_sinh]; linarith)
  linarith [h.lt]

/-- **The sign of the circle of the insertion, computed on the developing map.** The lifted holonomy is `δ² g`, `g` a lift with fixed points of the boost of rapidity `ζ = a₂ − a₁ > 0`; it sends
the time-like direction `(1; 0, 0)` to `(cosh ζ; 0, sinh ζ)`, and the oriented angle from the first to the second is negative. So the time-like directions are moved down (the
space-like ones up, by `d(τ x)`): the type is `.spacelike false 2`. -/
theorem hasType (h : IsInsertLine Δ a a₁ a₂ τ s₀) : C.HasType (.spacelike false 2) := by
  obtain ⟨θ, E, D, g, k, hθ, hl, hk, hg, hfix⟩ := h.lifted
  have hp := h.pt_mem
  have hζ : 0 < a₂ - a₁ := sub_pos.2 h.lt
  obtain ⟨p0, p1, p2⟩ : (C.pt : 𝕄).1 = 0 ∧ (C.pt : 𝕄).2 0 = 1 ∧ (C.pt : 𝕄).2 1 = 0 := h.pt_eq ▸ adsBTZ_isoBasePt_coords
  set e₀ : 𝕄 := mink3 1 0 0
  have he : tpMk C.pt e₀ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff C.pt).1 h0
    have h1 : e₀.1 = c * (C.pt : 𝕄).1 := by rw [hc]; rfl
    rw [p0, mul_zero] at h1; simp [e₀] at h1
  obtain ⟨b0, b1, b2⟩ := adsBTZBoost_coords (a₂ - a₁) e₀
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ (dirOf C.pt e₀)
  have key : ∀ v : 𝕄, tpMk C.pt v ≠ 0 → ∃ k : ℝ, 0 < k ∧ tpMk C.pt (k • v) = ((dirOf C.pt v : Link C.pt) : TpHS C.pt) := fun v h0 =>
    ⟨‖tpMk C.pt v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), by rw [coe_dirOf C.pt h0]; exact Submodule.Quotient.mk_smul _ _ _⟩
  obtain ⟨r, hr, e1⟩ := key _ he
  obtain ⟨r', hr', e2⟩ := key _ (tpMk_gammaP_ne_zero k he)
  rw [dirOf_gammaP C.pt _ he, ← ht₀] at e2
  rw [← ht₀] at e1
  obtain ⟨s1, -⟩ := CutGlue.sign_of_lift hθ hg hfix e1 e2
  have hv : vol3 C.pt (r • e₀) (r' • ((k : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) e₀) = -(r * r' * Real.sinh (a₂ - a₁)) := by
    rw [hk, vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq, p0, p1, p2, b0, b1, b2]
    simp [e₀]; ring
  rw [hv] at s1
  have hneg := mul_pos (mul_pos hr hr') (Real.sinh_pos_iff.2 hζ)
  have hf : linkCover C.pt θ t₀ ∈ dsFutureDirs C.pt := by
    rw [ht₀]
    have hh : ∀ p : HS 2, p = p₁ → tpMk p e₀ ≠ 0 → dirOf p e₀ ∈ dsFutureDirs p := by
      rintro p rfl h0
      have := (isFutureTimelike_dsProj_isoBasePt_iff (Or.inl rfl) h0).2 (by simp [e₀])
      rwa [one_smul] at this
    exact hh _ h.pt_eq he
  have hne : k ≠ 1 := fun h1 => by
    have h2 := hk
    rw [h1] at h2
    have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) nullVec).1) h2
    obtain ⟨c0, -, -⟩ := adsBTZBoost_coords (a₂ - a₁) nullVec
    obtain ⟨h0, -, h5⟩ := nullVec_coords
    change nullVec.1 = ((𝐁 (a₂ - a₁)) nullVec).1 at h3
    rw [c0, h0, h5] at h3
    have := Real.exp_eq_one_iff (a₂ - a₁) |>.1 (by rw [← Real.cosh_add_sinh]; linarith)
    exact hζ.ne' this
  have hg1 : g ≠ 1 := fun h1 => by
    rcases timelike_spacelike_dir hp hne hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩ <;> have := hT t₀ (Or.inl hf) <;>
      rw [h1, GTilde.one_apply] at this <;> exact lt_irrefl _ this
  rcases timelike_spacelike_dir hp hne hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩
  · exact absurd (s1 (hT t₀ (Or.inl hf))) (not_lt.2 (by linarith))
  · refine ⟨θ, hθ, E, D, _, hl, HS.region_eq_of_mem hp, by norm_num, g, hfix, (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1, rfl, fun s hs => ?_⟩
    rw [iPlus_of_deSitter hp] at hs
    exact (hT (D s) (Or.inl hs)).le

/-! ## 2. The insertion of `V`: the gluing rule -/

variable (h : IsInsertLine Δ a a₁ a₂ τ s₀)

/-- **The space of the insertion**, of record by DEC-375 (a): `ũAdS₃ ∖ (S_a ∪ c̃)` glued to `e(𝔢(L))`, which contains the inserted wedge. -/
abbrev Space : Type := h.glue.Space

/-- Its singular AdS structure, of record by DEC-375 (b). -/
abbrev str : SingularKStructure (-1) h.Space := h.glue.str

include h in
theorem mem_rest_of_ne {w : AdSCover 2} (hw : w ∈ misnerDomain) (h1 : misnerRapidity w ≠ a) : w ∈ h.glue.rest := by
  rintro (h2 | h2)
  · exact h1 h2.2
  · exact line_notMem_domain h2 hw

include h in
/-- The points of `U` are the developed ones of parameter `τ x`, `x` the rapidity. -/
theorem exists_param {w : AdSCover 2} (hw : w ∈ misnerDomain) : ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = τ (misnerRapidity w) ∧ 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
    adsConeLift 1 (Δ.suspDev q) = w := by
  obtain ⟨u, rfl⟩ := domain_subset_range hw
  have h1 : adsConeLift 1 u ∈ misnerHalfPlane (misnerRapidity (adsConeLift 1 u)) := ⟨hw, rfl⟩
  obtain ⟨h0, h2⟩ := (coneLift_mem_halfPlane_iff _ u).1 h1
  have h0' : tpMk C.pt u ≠ 0 := by
    have key : ∀ p : HS 2, p = p₁ → tpMk p u ≠ 0 := by rintro p rfl; exact h0
    exact key _ h.pt_eq
  have h2' : dirOf C.pt u = Δ.d (τ (misnerRapidity (adsConeLift 1 u))) := by
    have key : ∀ p : HS 2, p = p₁ → dirOf p u = dirOf p (spaceVec (misnerRapidity (adsConeLift 1 u))) := by rintro p rfl; exact h2
    rw [h.dir]; exact key _ h.pt_eq
  obtain ⟨t, r, e⟩ := Δ.exists_suspDev_eq_of_dirOf (u := u) (s := τ (misnerRapidity (adsConeLift 1 u))) fun _ => h2'
  refine ⟨((_, t), r), rfl, lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((τ (misnerRapidity (adsConeLift 1 u)), t), r)) fun h3 => h0' ?_, by rw [e]⟩
  rw [← e, Δ.suspDev_of_eq_zero h3.symm]
  exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩

include h in
theorem param_mem {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} {x : ℝ} (hs : q.1.1 = τ x) (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    adsConeLift 1 (Δ.suspDev q) ∈ misnerHalfPlane x := by
  obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
  rw [hs, h.dir] at d2
  have key : ∀ (p : HS 2) (u : 𝕄), p = p₁ → tpMk p u ≠ 0 → dirOf p u = dirOf p (spaceVec x) → adsConeLift 1 u ∈ misnerHalfPlane x := by
    rintro p u rfl h1 h2; exact (coneLift_mem_halfPlane_iff _ u).2 ⟨h1, h2⟩
  exact key _ _ h.pt_eq d1 d2

/-- **The second sheet over `U`**: an isomorphism `k` from `U` into the glued space, `Φ (r (cos t p + sin t w(τ x))) ↦ [[E (τ x), t], r]`; it is `w ↦ [w]` below `S_a`, `w ↦ [B_{−ζ} w]` above `S_{a+ζ}`, and
between, the edges included, its values are not classes `[w]`. -/
theorem exists_sheet : ∃ k : OpenPartialHomeomorph (AdSCover 2) h.Space, k.source = misnerDomain ∧ adsCoverStructure.IsIso h.str k ∧
    (∀ (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (x : ℝ), q.1.1 = τ x → 0 < (q.2 : ℝ) * Real.sin q.1.2 → k (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q)) ∧
    (∀ w (hw : w ∈ misnerDomain) (h1 : misnerRapidity w < a), k w = h.glue.cls ⟨w, h.mem_rest_of_ne hw h1.ne⟩) ∧
    (∀ w ∈ misnerDomain, a + (a₂ - a₁) < misnerRapidity w → ∃ hw', k w = h.glue.cls ⟨adsBoost (a₁ - a₂) w, hw'⟩) ∧
    ∀ w ∈ misnerDomain, misnerRapidity w ∈ Icc a (a + (a₂ - a₁)) → ∀ v, h.glue.cls v ≠ k w := by
  classical
  haveI := h.glue.nonempty_rest
  let f : AdSCover 2 → h.Space := fun w => if hw : w ∈ misnerDomain then h.glue.cone (Δ.suspPt (h.exists_param hw).choose) else h.glue.cls (Classical.arbitrary _)
  have f1 : ∀ (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (x : ℝ), q.1.1 = τ x → 0 < (q.2 : ℝ) * Real.sin q.1.2 → f (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q) := by
    intro q x hs hq
    have hw := h.param_mem hs hq
    simp only [f]
    rw [dif_pos hw.1]
    obtain ⟨c1, -, c3⟩ := (h.exists_param hw.1).choose_spec
    have c1 := c1.trans (congrArg τ hw.2)
    exact congrArg _ (Δ.suspPt_eq_of_suspDev_eq_of_injOn (S := {τ x}) (injOn_singleton _ _) c1 hs (h.glue.isOpenEmbedding.injective c3))
  have hinj : InjOn f misnerDomain := by
    intro w hw w' hw' e
    obtain ⟨q, hs, hq, e1⟩ := h.exists_param hw
    obtain ⟨q', hs', hq', e1'⟩ := h.exists_param hw'
    rw [← e1, ← e1', f1 q _ hs hq, f1 q' _ hs' hq'] at e
    obtain ⟨n, hn⟩ := suspPt_eq_regular hq (h.glue.isIsoEmbedding_cone.isOpenEmbedding.injective e)
    have e2 : q'.1.1 = q.1.1 + n := by rw [hn]
    rw [hs, hs'] at e2
    have h1 := h.lt_one (misnerRapidity w) (misnerRapidity w')
    have h2 := h.lt_one (misnerRapidity w') (misnerRapidity w)
    have h3 : (-1 : ℝ) < n := by linarith
    have h4 : (n : ℝ) < 1 := by linarith
    have h3 : (-1 : ℤ) < n := by exact_mod_cast h3
    have h4 : n < (1 : ℤ) := by exact_mod_cast h4
    obtain rfl : n = 0 := by omega
    rw [← e1, ← e1', hn]; simp
  obtain ⟨χ, b1, b2, b3, -⟩ := h.glue.exists_isIso_cone
  obtain ⟨k, k1, k2, k3⟩ := exists_isIso_of_local (A := adsCoverStructure) (B := h.str) isOpen_misnerDomain hinj (by
    intro w hw
    obtain ⟨q, hs, hq, rfl⟩ := h.exists_param hw
    set x := misnerRapidity (adsConeLift 1 (Δ.suspDev q))
    obtain ⟨ψ, c1, c2, -, c4⟩ := exists_isIso_susp (Δ := Δ) h.glue.isOpenEmbedding.continuous h.glue.covers hq
    refine ⟨ψ.trans χ, ?_, c2.trans b3, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, b1]; exact ⟨c1, trivial⟩
    · have hN : {q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 | q'.1.1 ∈ Ioo (τ (x - 1)) (τ (x + 1)) ∧ 0 < (q'.2 : ℝ) * Real.sin q'.1.2} ∈ 𝓝 q :=
        ((isOpen_Ioo.preimage continuous_fst.fst).inter (isOpen_lt continuous_const continuous_radius)).mem_nhds
          ⟨by rw [mem_preimage, hs]; exact ⟨h.mono (by linarith), h.mono (by linarith)⟩, hq⟩
      filter_upwards [c4 _ hN] with w' ⟨q', ⟨d1, d0⟩, e1, e2⟩
      obtain ⟨x', -, hx'⟩ := intermediate_value_Ioo (by linarith : x - 1 ≤ x + 1) h.cont.continuousOn d1
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e2, b2, ← e1]
      exact f1 q' x' hx'.symm d0)
  refine ⟨k, k1, k3, k2 ▸ f1, fun w hw h1 => ?_, fun w hw h1 => ?_, fun w hw h1 v e => ?_⟩
  · obtain ⟨q, hs, hq, e⟩ := h.exists_param hw
    have h2 : q.1.1 ∈ Ioo s₀ (τ a) := by rw [hs]; exact ⟨h.first _, h.mono h1⟩
    rw [k2]
    refine Eq.trans ?_ ((h.glue.cls_eq_cone_iff _ (Δ.suspPt q)).2 ⟨(h.glue.mem_lap_iff _).2 ⟨q, h2, hq, e⟩, ?_⟩).symm
    · rw [← f1 q _ hs hq, e]
    · show h.glue.toSusp w = _
      rw [← e]; exact h.glue.toSusp_eq h2 hq
  · obtain ⟨⟨⟨s, t⟩, r⟩, hs, hq, e⟩ := h.exists_param hw
    simp only at hs hq
    have h2 : s - 1 ∈ Ioo s₀ (τ a) := by
      have h3 := h.mono h1
      rw [h.last] at h3
      constructor <;> linarith [h.lt_one (misnerRapidity w) a]
    have e1 : Δ.suspDev ((s, t), r) = (𝐁 (a₂ - a₁)) (Δ.suspDev ((s - 1, t), r)) := by
      have := Δ.suspDev_add_one (s - 1) t r
      rwa [sub_add_cancel, h.hol] at this
    have e2 : adsBoost (a₁ - a₂) w = adsConeLift 1 (Δ.suspDev ((s - 1, t), r)) := by
      rw [← e, adsBoost_coneLift, e1, ← adsBTZBoost_add, show a₁ - a₂ + (a₂ - a₁) = 0 by ring, adsBTZBoost_zero]
    have e3 : Δ.suspPt ((s, t), r) = Δ.suspPt ((s - 1, t), r) := by
      have := Δ.suspPt_add_int 1 (s - 1) t r
      rwa [Int.cast_one, sub_add_cancel] at this
    have hm := (h.glue.mem_lap_iff (adsBoost (a₁ - a₂) w)).2 ⟨((s - 1, t), r), h2, hq, e2.symm⟩
    refine ⟨h.glue.lap_le hm, ?_⟩
    rw [k2]
    refine Eq.trans ?_ ((h.glue.cls_eq_cone_iff _ (Δ.suspPt ((s, t), r))).2 ⟨hm, ?_⟩).symm
    · rw [← f1 _ _ hs hq, e]
    · show h.glue.toSusp (adsBoost (a₁ - a₂) w) = _
      rw [e2, e3]; exact h.glue.toSusp_eq (q := ((s - 1, t), r)) h2 hq
  · obtain ⟨q, hs, hq, e'⟩ := h.exists_param hw
    rw [k2, ← e', f1 q _ hs hq, h.glue.cls_eq_cone_iff] at e
    obtain ⟨q', hs', hq', e''⟩ := (h.glue.mem_lap_iff _).1 e.1
    have e2 := e.2
    rw [← e'', h.glue.toSusp_eq hs' hq'] at e2
    obtain ⟨n, hn⟩ := suspPt_eq_regular hq' e2
    have hn : τ (misnerRapidity w) = q'.1.1 + n := by rw [← hs, hn]
    have h3 := h.mono.monotone h1.1
    have h4 := h.mono.monotone h1.2
    rw [h.last] at h4
    have e1 : (0 : ℝ) < n := by linarith [hs'.2]
    have e2 : (n : ℝ) < 1 := by linarith [hs'.1]
    have e1 : (0 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    omega

/-- **The rule of the insertion** (l.1276–1278). There are an isomorphism `K₁` from `ũAdS₃ ∖ (S ∪ c̃)`, `S = S_a`, the class map, and an isomorphism `K` from `U = {|t| < y₂, |θ| < π/2}`, which contains the
wedge `V` between `S₁ = S_{a₁}` and `S₂ = S_{a₂}` with its two edges, into the glued space, such that

* `K w = [B w]` below `S₁`, `B` the boost that carries `S₁` onto `S`: `S₁` is glued to the past copy of `S`;
* `K w = [B' w]` above `S₂`, `B'` the boost that carries `S₂` onto `S`: `S₂` is glued to the future copy of `S`;
* the images of `V ∪ S₁ ∪ S₂` by `K` and of `ũAdS₃ ∖ (S ∪ c̃)` by `K₁` are disjoint, and cover the space less its line. -/
theorem exists_rule : ∃ K₁ K : OpenPartialHomeomorph (AdSCover 2) h.Space,
    (K₁.source = h.glue.rest ∧ (∀ w : h.glue.rest, K₁ w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str K₁) ∧
    (K.source = misnerDomain ∧ adsCoverStructure.IsIso h.str K) ∧
    ((∀ w ∈ misnerDomain, misnerRapidity w < a₁ → adsBoost (a - a₁) w ∈ h.glue.rest ∧ K w = K₁ (adsBoost (a - a₁) w)) ∧
      ∀ w ∈ misnerDomain, a₂ < misnerRapidity w → adsBoost (a - a₂) w ∈ h.glue.rest ∧ K w = K₁ (adsBoost (a - a₂) w)) ∧
    ((∀ w ∈ h.glue.rest, ∀ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ → K₁ w ≠ K x) ∧
      ∀ z ∉ h.glue.line, (∃ w ∈ h.glue.rest, K₁ w = z) ∨ ∃ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ ∧ K x = z) ∧
    ∀ (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (x : ℝ), q.1.1 = τ x → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K (adsBoost (a₁ - a) (adsConeLift 1 (Δ.suspDev q))) = h.glue.cone (Δ.suspPt q) := by
  haveI := h.glue.nonempty_rest
  haveI : Nonempty L := C.nonempty
  obtain ⟨K₁, a1, a2, a3⟩ := exists_isIso_of_isIsoEmbedding h.glue.isIsoEmbedding_cls
  obtain ⟨k, k1, k2, k3, k4, k5, k6⟩ := h.exists_sheet
  have hK : ∀ w, ((adsBoost (a - a₁)).toOpenPartialHomeomorph.trans k) w = k (adsBoost (a - a₁) w) := fun _ => rfl
  have hb : ∀ w, adsBoost (a - a₁) (adsBoost (a₁ - a) w) = w := fun w => by
    rw [← adsBoost_add, show a - a₁ + (a₁ - a) = 0 by ring, adsBoost_zero]; rfl
  have hm : ∀ {w}, w ∈ misnerDomain → adsBoost (a - a₁) w ∈ misnerDomain ∧ misnerRapidity (adsBoost (a - a₁) w) = misnerRapidity w + (a - a₁) := fun hw =>
    ⟨adsBoost_mem_misner _ hw, misnerRapidity_adsBoost _ hw⟩
  refine ⟨K₁, (adsBoost (a - a₁)).toOpenPartialHomeomorph.trans k, ⟨a1, a2, a3⟩, ⟨?_, (isAdsLift_adsBoost _).isIso.trans k2⟩, ⟨fun w hw h1 => ?_, fun w hw h1 => ?_⟩,
    ⟨fun w hw x hx h1 e => ?_, fun z hz => ?_⟩, fun q x hs hq => by rw [hK, hb]; exact k3 q x hs hq⟩
  · ext w
    rw [OpenPartialHomeomorph.trans_source, k1]
    show True ∧ adsBoost (a - a₁) w ∈ misnerDomain ↔ _
    rw [true_and]
    refine ⟨fun h1 => ?_, fun h1 => (hm h1).1⟩
    have := adsBoost_mem_misner (a₁ - a) h1
    rwa [← adsBoost_add, show a₁ - a + (a - a₁) = 0 by ring, adsBoost_zero] at this
  · obtain ⟨m1, m2⟩ := hm hw
    have h2 : misnerRapidity (adsBoost (a - a₁) w) < a := by rw [m2]; linarith
    exact ⟨h.mem_rest_of_ne m1 h2.ne, by rw [hK, k4 _ m1 h2]; exact (a2 _).symm⟩
  · obtain ⟨m1, m2⟩ := hm hw
    obtain ⟨m3, m4⟩ := k5 _ m1 (by rw [m2]; linarith)
    have e1 : adsBoost (a₁ - a₂) (adsBoost (a - a₁) w) = adsBoost (a - a₂) w := by
      rw [← adsBoost_add]; congr 2; ring
    refine ⟨e1 ▸ m3, ?_⟩
    rw [hK, m4, ← e1]; exact (a2 ⟨_, m3⟩).symm
  · obtain ⟨m1, m2⟩ := hm hx
    rw [hK, a2 ⟨w, hw⟩] at e
    exact k6 _ m1 (by rw [m2]; constructor <;> linarith [h1.1, h1.2]) _ e
  · rcases Causal.Gluing.exists_ι z with ⟨w, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨w, w.2, a2 w⟩
    · obtain ⟨q, -, rfl⟩ := Δ.exists_suspPt_Ico y
      -- a parameter in `]s₀, s₀ + 1]`
      obtain ⟨m, hm', -⟩ := existsUnique_add_zsmul_mem_Ioc one_pos q.1.1 s₀
      rw [zsmul_eq_mul, mul_one] at hm'
      obtain ⟨⟨s, t⟩, r⟩ := q
      have e := Δ.suspPt_add_int m s t r
      have hr : 0 < (r : ℝ) * Real.sin t := by
        refine lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s, t), r)) fun h0 => hz ?_
        exact ⟨_, ⟨_, rfl⟩, congrArg _ (singLine_eq_suspPt (Δ := Δ) (q := ((s, t), r)) h0.symm)⟩
      rcases lt_or_ge (s + m) (τ a) with h3 | h3
      · have h4 := h.glue.lap_le ((h.glue.mem_lap_iff _).2 ⟨((s + m, t), r), ⟨hm'.1, h3⟩, hr, rfl⟩)
        refine Or.inl ⟨adsConeLift 1 (Δ.suspDev ((s + m, t), r)), h4, ?_⟩
        rw [← e]
        exact (a2 ⟨_, h4⟩).trans (h.glue.cls_eq (q := ((s + m, t), r)) ⟨hm'.1, h3⟩ hr _)
      · obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc (by linarith [h.lt] : a ≤ a + (a₂ - a₁)) h.cont.continuousOn
          (show s + m ∈ Icc (τ a) (τ (a + (a₂ - a₁))) from ⟨h3, h.last ▸ hm'.2⟩)
        have h5 := h.param_mem (q := ((s + m, t), r)) (x := x) hx'.symm hr
        refine Or.inr ⟨adsBoost (a₁ - a) (adsConeLift 1 (Δ.suspDev ((s + m, t), r))), adsBoost_mem_misner _ h5.1, ?_, ?_⟩
        · rw [misnerRapidity_adsBoost _ h5.1, h5.2]; constructor <;> linarith [hx.1, hx.2]
        · rw [hK, hb, k3 _ x hx'.symm hr, e]

/-- **The class map** `w ↦ [w]` of `ũAdS₃ ∖ (S ∪ c̃)`, an isomorphism onto an open part of the glued space. -/
def classMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose

/-- **The inserted wedge**: an isomorphism from `U ⊇ V ∪ S₁ ∪ S₂` onto an open part of the glued space. -/
def insertMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose_spec.choose

theorem maps_spec : (h.classMap.source = h.glue.rest ∧ (∀ w : h.glue.rest, h.classMap w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str h.classMap) ∧
    (h.insertMap.source = misnerDomain ∧ adsCoverStructure.IsIso h.str h.insertMap) ∧
    ((∀ w ∈ misnerDomain, misnerRapidity w < a₁ → adsBoost (a - a₁) w ∈ h.glue.rest ∧ h.insertMap w = h.classMap (adsBoost (a - a₁) w)) ∧
      ∀ w ∈ misnerDomain, a₂ < misnerRapidity w → adsBoost (a - a₂) w ∈ h.glue.rest ∧ h.insertMap w = h.classMap (adsBoost (a - a₂) w)) ∧
    ((∀ w ∈ h.glue.rest, ∀ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ → h.classMap w ≠ h.insertMap x) ∧
      ∀ z ∉ h.glue.line, (∃ w ∈ h.glue.rest, h.classMap w = z) ∨ ∃ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ ∧ h.insertMap x = z) ∧
    ∀ (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (x : ℝ), q.1.1 = τ x → 0 < (q.2 : ℝ) * Real.sin q.1.2 →
      h.insertMap (adsBoost (a₁ - a) (adsConeLift 1 (Δ.suspDev q))) = h.glue.cone (Δ.suspPt q) := h.exists_rule.choose_spec.choose_spec

theorem maps_off_line : (∀ w ∈ h.glue.rest, h.classMap w ∉ h.glue.line) ∧ ∀ w ∈ misnerDomain, h.insertMap w ∉ h.glue.line := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -⟩ := h.maps_spec
  rw [← h.glue.str_sing]
  exact ⟨fun w hw h1 => absurd ((a3.1 w (a1 ▸ hw)).1 h1) (notMem_empty _), fun w hw h1 => absurd ((b2.1 w (b1 ▸ hw)).1 h1) (notMem_empty _)⟩

/-- A point of `S₁` is a limit of points of `U` below `S₁`, a point of `S₂` a limit of points of `U` above `S₂`. -/
theorem frequently_side {x : AdSCover 2} (hx : x ∈ misnerDomain) : (∃ᶠ w in 𝓝 x, w ∈ misnerDomain ∧ misnerRapidity w < misnerRapidity x) ∧
    ∃ᶠ w in 𝓝 x, w ∈ misnerDomain ∧ misnerRapidity x < misnerRapidity w := by
  have hc := tendsto_adsBoost hx
  have h1 : ∃ᶠ t in 𝓝 (0 : ℝ), t < 0 := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0)).frequently.filter_mono nhdsWithin_le_nhds
  have h2 : ∃ᶠ t in 𝓝 (0 : ℝ), 0 < t := (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).frequently.filter_mono nhdsWithin_le_nhds
  refine ⟨hc.frequently (h1.mono fun t ht => ?_), hc.frequently (h2.mono fun t ht => ?_)⟩ <;>
    exact ⟨adsBoost_mem_misner t hx, by rw [misnerRapidity_adsBoost t hx]; linarith⟩

/-- **The rule determines the space off the line.** Let `Y` be a space with a singular AdS structure `S`, `f` an isomorphism from `ũAdS₃ ∖ (S_a ∪ c̃)` onto an open part of `Y`, and `k` an
isomorphism from an open `N`, `V ∪ S₁ ∪ S₂ ⊆ N ⊆ U`, onto an open part of `Y`, with `k w = f (B w)` below `S₁`, `k w = f (B' w)` above `S₂`, and `k(V)` disjoint from the image of `f` (« insert »; by hand,
this last hypothesis follows from the others when `Y` is Hausdorff). Then there
is an isomorphism `F` from the complement of the line in the glued space onto the union of the two images, with `F [w] = f w` and `F (K w) = k w`; and every map that has these two
properties is equal to `F` off the line. -/
theorem unique {Y : Type*} [TopologicalSpace Y] {S : SingularKStructure (-1) Y} {f k : OpenPartialHomeomorph (AdSCover 2) Y}
    (hfs : f.source = h.glue.rest) (hf : adsCoverStructure.IsIso S f) (hN : ∀ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ → x ∈ k.source) (hN' : k.source ⊆ misnerDomain)
    (hk : adsCoverStructure.IsIso S k) (r₁ : ∀ w ∈ k.source, misnerRapidity w < a₁ → k w = f (adsBoost (a - a₁) w))
    (r₂ : ∀ w ∈ k.source, a₂ < misnerRapidity w → k w = f (adsBoost (a - a₂) w)) (hd : ∀ w ∈ h.glue.rest, ∀ x ∈ wedge a₁ a₂, f w ≠ k x) :
    ∃ F : OpenPartialHomeomorph h.Space Y, F.source = h.glue.lineᶜ ∧ F.target = f.target ∪ k.target ∧ h.str.IsIso S F ∧
      ((∀ w ∈ h.glue.rest, F (h.classMap w) = f w) ∧ ∀ w ∈ k.source, F (h.insertMap w) = k w) ∧
      ∀ F' : h.Space → Y, (∀ w ∈ h.glue.rest, F' (h.classMap w) = f w) → (∀ w ∈ k.source, F' (h.insertMap w) = k w) → EqOn F' F h.glue.lineᶜ := by
  classical
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨c4, hcov⟩, -⟩ := h.maps_spec
  obtain ⟨l1, l2⟩ := h.maps_off_line
  haveI := h.glue.nonempty_rest
  haveI : Nonempty h.Space := ⟨h.glue.cls (Classical.arbitrary _)⟩
  let φ : h.Space → Y := fun z => if z ∈ h.classMap.target then f (h.classMap.symm z) else k (h.insertMap.symm z)
  have p1 : ∀ w ∈ h.glue.rest, φ (h.classMap w) = f w := fun w hw => by
    have hw' : w ∈ h.classMap.source := a1 ▸ hw
    simp only [φ]; rw [if_pos (h.classMap.map_source hw'), h.classMap.left_inv hw']
  have p2 : ∀ w ∈ k.source, φ (h.insertMap w) = k w := fun w hw => by
    have hw' := hN' hw
    rcases lt_or_ge (misnerRapidity w) a₁ with h1 | h1
    · obtain ⟨m1, m2⟩ := c1 w hw' h1
      rw [m2, p1 _ m1, r₁ w hw h1]
    · rcases lt_or_ge a₂ (misnerRapidity w) with h2 | h2
      · obtain ⟨m1, m2⟩ := c2 w hw' h2
        rw [m2, p1 _ m1, r₂ w hw h2]
      · simp only [φ]
        rw [if_neg, h.insertMap.left_inv (b1 ▸ hw')]
        intro h3
        refine c4 _ ?_ w hw' ⟨h1, h2⟩ (h.classMap.right_inv h3)
        have := h.classMap.map_target h3
        rwa [a1] at this
  -- a point of the inserted wedge, edges included, does not go to the image of `f`
  have p3 : ∀ w ∈ h.glue.rest, ∀ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ → f w ≠ k x := by
    -- the limit argument at an edge, for a boost `B_c` that carries the edge onto `S_a`
    have edge : ∀ w ∈ h.glue.rest, ∀ x ∈ misnerDomain, x ∈ k.source → ∀ c : ℝ, misnerRapidity x + c = a →
        (∃ᶠ v in 𝓝 x, v ∈ misnerDomain ∧ adsBoost c v ∈ h.glue.rest ∧ (v ∈ k.source → k v = f (adsBoost c v))) → f w ≠ k x := by
      intro w hw x hx hxk c hc h4 e
      have hw' : w ∈ f.source := hfs ▸ hw
      have h1 : Tendsto (fun v => f.symm (k v)) (𝓝 x) (𝓝 w) := by
        have h2 := (f.symm.continuousAt (f.map_source hw')).tendsto
        rw [f.left_inv hw', e] at h2
        exact h2.comp (k.continuousAt hxk)
      have h3 : ∀ᶠ v in 𝓝 x, v ∈ k.source := k.open_source.mem_nhds hxk
      have h5 : adsBoost c x = w := by
        by_contra hne
        obtain ⟨V, V', hV, hV', hxV, hwV', hdis⟩ := t2_separation hne
        obtain ⟨v, ⟨⟨-, m1, m2⟩, m3⟩, m4, m5⟩ := ((h4.and_eventually h3).and_eventually ((h1.eventually (hV'.mem_nhds hwV')).and
          ((adsBoost c).continuous.continuousAt.eventually (hV.mem_nhds hxV)))).exists
        rw [m2 m3, f.left_inv (hfs ▸ m1)] at m4
        exact Set.disjoint_left.1 hdis m5 m4
      refine hw (Or.inl ?_)
      rw [← h5]
      exact ⟨adsBoost_mem_misner c hx, by rw [misnerRapidity_adsBoost c hx, hc]⟩
    intro w hw x hx h1
    rcases h1.1.eq_or_lt with h2 | h2
    · refine edge w hw x hx (hN x hx h1) (a - a₁) (by linarith) ((frequently_side hx).1.mono fun v ⟨m1, m2⟩ => ?_)
      rw [← h2] at m2
      exact ⟨m1, (c1 v m1 m2).1, fun m3 => r₁ v m3 m2⟩
    · rcases h1.2.eq_or_lt with h3 | h3
      · refine edge w hw x hx (hN x hx h1) (a - a₂) (by linarith) ((frequently_side hx).2.mono fun v ⟨m1, m2⟩ => ?_)
        rw [h3] at m2
        exact ⟨m1, (c2 v m1 m2).1, fun m3 => r₂ v m3 m2⟩
      · exact hd w hw x ⟨hx, h2, h3⟩
  have hinj : InjOn φ h.glue.lineᶜ := by
    intro z hz z' hz' e
    rcases hcov z hz with ⟨w, hw, rfl⟩ | ⟨x, hx, hx1, rfl⟩ <;> rcases hcov z' hz' with ⟨w', hw', rfl⟩ | ⟨x', hx', hx1', rfl⟩
    · rw [p1 w hw, p1 w' hw'] at e
      rw [f.injOn (hfs ▸ hw) (hfs ▸ hw') e]
    · rw [p1 w hw, p2 x' (hN x' hx' hx1')] at e; exact absurd e (p3 w hw x' hx' hx1')
    · rw [p2 x (hN x hx hx1), p1 w' hw'] at e; exact absurd e.symm (p3 w' hw' x hx hx1)
    · rw [p2 x (hN x hx hx1), p2 x' (hN x' hx' hx1')] at e
      rw [k.injOn (hN x hx hx1) (hN x' hx' hx1') e]
  have hop : IsOpen h.glue.lineᶜ := by rw [← h.glue.str_sing]; exact h.str.isClosed_sing.isOpen_compl
  obtain ⟨F, g1, g2, g3⟩ := exists_isIso_of_local (A := h.str) (B := S) hop hinj (by
    intro z hz
    rcases hcov z hz with ⟨w, hw, rfl⟩ | ⟨x, hx, hx1, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans f, ?_, a3.symm.trans hf, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw', hfs]; exact hw⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with z hz
        exact if_pos hz
    · have hx' : x ∈ h.insertMap.source := b1 ▸ hx
      have hsrc : h.insertMap x ∈ (h.insertMap.symm.trans k).source := by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.insertMap.map_source hx', by rw [mem_preimage, h.insertMap.left_inv hx']; exact hN x hx hx1⟩
      refine ⟨h.insertMap.symm.trans k, hsrc, b2.symm.trans hk, ?_⟩
      filter_upwards [(h.insertMap.symm.trans k).open_source.mem_nhds hsrc] with z hz
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      have := p2 _ hz.2
      rw [h.insertMap.right_inv hz.1] at this
      exact this)
  refine ⟨F, g1, ?_, g3, ⟨fun w hw => by rw [g2]; exact p1 w hw, fun w hw => by rw [g2]; exact p2 w hw⟩, fun F' q1 q2 z hz => ?_⟩
  · rw [← F.image_source_eq_target, g1, g2]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hcov z hz with ⟨w, hw, rfl⟩ | ⟨x, hx, hx1, rfl⟩
      · rw [p1 w hw]; exact Or.inl (f.map_source (hfs ▸ hw))
      · rw [p2 x (hN x hx hx1)]; exact Or.inr (k.map_source (hN x hx hx1))
    · rintro (hy | hy)
      · have h1 := f.map_target hy
        rw [hfs] at h1
        exact ⟨_, l1 _ h1, by rw [p1 _ h1, f.right_inv hy]⟩
      · have h1 := k.map_target hy
        exact ⟨_, l2 _ (hN' h1), by rw [p2 _ h1, k.right_inv hy]⟩
  · rw [g2]
    rcases hcov z hz with ⟨w, hw, rfl⟩ | ⟨x, hx, hx1, rfl⟩
    · rw [q1 w hw, p1 w hw]
    · rw [q2 x (hN x hx hx1), p2 x (hN x hx hx1)]

/-- **On the glued space the structure is determined by the rule**, line included: a structure `S` for which the class map, and the map `K` on one open `N` with `V ∪ S₁ ∪ S₂ ⊆ N`, are
isomorphisms has singular set the line, and is the structure of the space up to the identity. -/
theorem str_unique {S : SingularKStructure (-1) h.Space} (h₁ : adsCoverStructure.IsIso S h.classMap) {N : Opens (AdSCover 2)}
    (hN : ∀ x ∈ misnerDomain, misnerRapidity x ∈ Icc a₁ a₂ → x ∈ N) (h₂ : adsCoverStructure.IsIso S (h.insertMap.restrOpen N N.isOpen)) :
    S.sing = h.glue.line ∧ h.str.IsIso S (OpenPartialHomeomorph.refl _) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -, ⟨-, hcov⟩, -⟩ := h.maps_spec
  have hloc : ∀ x ∉ h.str.sing, ∃ ψ : OpenPartialHomeomorph h.Space h.Space, x ∈ ψ.source ∧ (∀ᶠ y in 𝓝 x, y = ψ y) ∧ h.str.IsIso S ψ := by
    intro x hx
    rw [h.glue.str_sing] at hx
    rcases hcov x hx with ⟨w, hw, rfl⟩ | ⟨w, hw, hw1, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans h.classMap, ?_, ?_, a3.symm.trans h₁⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw']; exact hw'⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with y hy
        exact (h.classMap.right_inv hy).symm
    · have hw' : w ∈ h.insertMap.source := b1 ▸ hw
      refine ⟨h.insertMap.symm.trans (h.insertMap.restrOpen N N.isOpen), ?_, ?_, b2.symm.trans h₂⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source]
        exact ⟨h.insertMap.map_source hw', by rw [mem_preimage, h.insertMap.left_inv hw']; exact ⟨hw', hN w hw hw1⟩⟩
      · filter_upwards [h.insertMap.open_target.mem_nhds (h.insertMap.map_source hw')] with y hy
        exact (h.insertMap.right_inv hy).symm
  have hs : S.sing = h.glue.line := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_contra hx'
      obtain ⟨ψ, k1, k2, k3⟩ := hloc x (by rwa [h.glue.str_sing])
      have k4 := k2.self_of_nhds
      rw [← h.glue.str_sing] at hx'
      exact hx' ((k3.1 x k1).1 (k4 ▸ hx))
    · by_contra hx'
      obtain ⟨e, he, hxe⟩ := S.exists_chart hx'
      refine h.glue.no_regular_extension h.hol_ne_one hx ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy hys e' he' hye' => ?_⟩
      obtain ⟨ψ, k1, k2, k3⟩ := hloc y hys
      have k4 := k2.self_of_nhds
      obtain ⟨g, hg⟩ := k3.2 y k1 hys e' he' hye' e he (k4 ▸ hy)
      exact ⟨g, (k2.and hg).mono fun z hz => by rw [← hz.2, ← hz.1]⟩
  refine ⟨hs, SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => hloc x hx⟩
  rw [hs, h.glue.str_sing]; rfl

/-! ## 3. The neighbourhoods of the line -/

omit h in
/-- **On one period, the coordinates tend to the point of abscissa `b` of the axis iff the developed vectors tend to `b p`.** -/
theorem tendsto_period_iff {ι : Type*} {l : Filter ι} {y : ι → Susp (BiSusp L)} {u : ι → 𝕄} (s : ℝ)
    (hx : ∀ i, ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Icc s (s + 1) ∧ Δ.suspPt q = y i ∧ Δ.suspDev q = u i) (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    Tendsto y l (𝓝 (singLine L b)) ↔ Tendsto u l (𝓝 (b • (C.pt : 𝕄))) := by
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_susp
  let T := Δ.suspPt ∘ GammaLinkCircle.DevData.periodIncl s
  let D := Δ.suspDev ∘ GammaLinkCircle.DevData.periodIncl s
  have hD : IsProperMap D := Δ.isProperMap_suspDev_period s
  have hTc : Continuous T := Δ.continuous_suspPt.comp (GammaLinkCircle.DevData.continuous_periodIncl s)
  have hT : IsProperMap T := isProperMap_of_comp_of_t2 hTc Susp.continuous_r
    (isProperMap_snd_of_compactSpace (X := Icc s (s + 1) × Icc (0 : ℝ) π) (Y := ℝ≥0))
  have hTD : ∀ x, T x = singLine L b ↔ D x = b • (C.pt : 𝕄) := fun x => suspPt_eq_singLine_iff _ b
  have hx' : ∀ i, ∃ x, T x = y i ∧ D x = u i := fun i => by
    obtain ⟨q, h1, h2, h3⟩ := hx i
    exact ⟨((⟨q.1.1, h1⟩, q.1.2), q.2), h2, h3⟩
  constructor
  · intro h1
    rw [tendsto_nhds]
    intro V hV hb
    have hB : IsClosed (T '' (D ⁻¹' Vᶜ)) := hT.isClosedMap _ (hV.isClosed_compl.preimage hD.continuous)
    filter_upwards [h1 (hB.isOpen_compl.mem_nhds fun ⟨x, hx, e⟩ => hx ((hTD x).1 e ▸ hb))] with i hi
    obtain ⟨x, k1, k2⟩ := hx' i
    by_contra h2
    exact hi ⟨x, fun h3 => h2 (by rw [mem_preimage, ← k2]; exact h3), k1⟩
  · intro h1
    rw [tendsto_nhds]
    intro V hV hb
    have hB : IsClosed (D '' (T ⁻¹' Vᶜ)) := hD.isClosedMap _ (hV.isClosed_compl.preimage hTc)
    filter_upwards [h1 (hB.isOpen_compl.mem_nhds fun ⟨x, hx, e⟩ => hx ((hTD x).2 e ▸ hb))] with i hi
    obtain ⟨x, k1, k2⟩ := hx' i
    by_contra h2
    exact hi ⟨x, fun h3 => h2 (by rw [mem_preimage, ← k1]; exact h3), k2⟩

include h in
theorem lift_pt (b : ℝ) : adsConeLift 1 (b • (C.pt : 𝕄)) = adsGeodPt b := by
  rw [h.pt_eq, adsConeLift_smul_pt (Or.inl rfl), Real.arccos_one, one_mul]; rfl

/-- **The neighbourhoods of the points of the line are those of `c̃`**, on each of the two parts of the space: the classes `[w]`, `w ∉ S ∪ c̃`, tend to the point of abscissa `b` of the line iff `w` tends to
`c̃(b)`; and the points `K w` of the inserted wedge, edges included, tend to it iff `w` tends to `c̃(b)` in the closure of `V`. -/
theorem tendsto_line_iff (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (∀ l : Filter h.glue.rest, Tendsto h.glue.cls l (𝓝 (h.glue.cone (singLine L b))) ↔ Tendsto (fun w : h.glue.rest => (w : AdSCover 2)) l (𝓝 (adsGeodPt b))) ∧
    ∀ l : Filter {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂},
      Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => h.insertMap (w : AdSCover 2)) l (𝓝 (h.glue.cone (singLine L b))) ↔
        Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => (w : AdSCover 2)) l (𝓝 (adsGeodPt b)) := by
  haveI : Nonempty L := C.nonempty
  have hco := h.glue.isIsoEmbedding_cone.isOpenEmbedding
  have hΦ := h.glue.isOpenEmbedding
  refine ⟨fun l => ?_, fun l => ?_⟩
  · -- on the lap
    let l' : Filter {w : h.glue.rest // (w : AdSCover 2) ∈ h.glue.lap} := comap Subtype.val l
    have hx : ∀ w : {w : h.glue.rest // (w : AdSCover 2) ∈ h.glue.lap}, ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Icc s₀ (s₀ + 1) ∧
        h.glue.cone (Δ.suspPt q) = h.glue.cls w.1 ∧ adsConeLift 1 (Δ.suspDev q) = w.1 := fun w => by
      obtain ⟨q, hs, hq, e⟩ := (h.glue.mem_lap_iff _).1 w.2
      refine ⟨q, ⟨hs.1.le, hs.2.le.trans h.glue.le⟩, ?_, e⟩
      exact ((h.glue.cls_eq_cone_iff _ _).2 ⟨w.2, by rw [← e]; exact h.glue.toSusp_eq hs hq⟩).symm
    choose q q1 q2 q3 using hx
    have key := tendsto_period_iff (Δ := Δ) (l := l') (y := fun w => Δ.suspPt (q w)) (u := fun w => Δ.suspDev (q w)) s₀ (fun w => ⟨q w, q1 w, rfl, rfl⟩) b
    have key2 : Tendsto (fun w => h.glue.cls w.1) l' (𝓝 (h.glue.cone (singLine L b))) ↔
        Tendsto (fun w : {w : h.glue.rest // (w : AdSCover 2) ∈ h.glue.lap} => ((w.1 : h.glue.rest) : AdSCover 2)) l' (𝓝 (adsGeodPt b)) := by
      rw [← funext q2, ← funext q3, ← h.lift_pt b]
      exact (hco.isInducing.tendsto_nhds_iff (f := fun w => Δ.suspPt (q w))).symm.trans (key.trans (hΦ.isInducing.tendsto_nhds_iff (f := fun w => Δ.suspDev (q w))))
    constructor
    · intro h1
      have h2 : ∀ᶠ w : h.glue.rest in l, (w : AdSCover 2) ∈ h.glue.lap := by
        filter_upwards [h1 (hco.isOpen_range.mem_nhds (mem_range_self _))] with w ⟨y, hy⟩
        exact ((h.glue.cls_eq_cone_iff w y).1 hy.symm).1
      have h3 : map Subtype.val l' = l := map_comap_of_mem (by filter_upwards [h2] with w hw using ⟨⟨w, hw⟩, rfl⟩)
      rw [← h3, tendsto_map'_iff]
      exact key2.1 (h1.comp tendsto_comap)
    · intro h1
      have h2 : ∀ᶠ w : h.glue.rest in l, (w : AdSCover 2) ∈ h.glue.lap := by
        filter_upwards [h1 (hΦ.isOpen_range.mem_nhds (h.lift_pt b ▸ mem_range_self _))] with w hw
        exact ⟨hw, w.2⟩
      have h3 : map Subtype.val l' = l := map_comap_of_mem (by filter_upwards [h2] with w hw using ⟨⟨w, hw⟩, rfl⟩)
      rw [← h3, tendsto_map'_iff]
      exact key2.2 (h1.comp tendsto_comap)
  · obtain ⟨-, -, -, -, k3⟩ := h.maps_spec
    have hx : ∀ w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂}, ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Icc s₀ (s₀ + 1) ∧
        h.glue.cone (Δ.suspPt q) = h.insertMap w ∧ adsConeLift 1 (Δ.suspDev q) = adsBoost (a - a₁) w := fun w => by
      have h1 := adsBoost_mem_misner (a - a₁) w.2.1
      have h2 := misnerRapidity_adsBoost (a - a₁) w.2.1
      obtain ⟨q, hs, hq, e⟩ := h.exists_param h1
      refine ⟨q, ?_, ?_, e⟩
      · rw [hs, h2, ← h.last]
        exact ⟨(h.first _).le, h.mono.monotone (by linarith [w.2.2.2])⟩
      · rw [← k3 q _ hs hq, e, ← adsBoost_add, show a₁ - a + (a - a₁) = 0 by ring, adsBoost_zero]; rfl
    choose q q1 q2 q3 using hx
    have key := tendsto_period_iff (Δ := Δ) (l := l) (y := fun w => Δ.suspPt (q w)) (u := fun w => Δ.suspDev (q w)) s₀ (fun w => ⟨q w, q1 w, rfl, rfl⟩) b
    have hB : adsBoost (a - a₁) (adsGeodPt b) = adsGeodPt b := adsBoost_line _ (Or.inl (by rw [adsInstLift_eq_range]; exact ⟨b, rfl⟩))
    have h4 : Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => (w : AdSCover 2)) l (𝓝 (adsGeodPt b)) ↔
        Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => adsBoost (a - a₁) (w : AdSCover 2)) l (𝓝 (adsGeodPt b)) := by
      conv_rhs => rw [← hB]
      exact (adsBoost (a - a₁)).isInducing.tendsto_nhds_iff
    rw [h4, ← funext q2, ← funext q3, ← h.lift_pt b]
    exact (hco.isInducing.tendsto_nhds_iff (f := fun w => Δ.suspPt (q w))).symm.trans (key.trans (hΦ.isInducing.tendsto_nhds_iff (f := fun w => Δ.suspDev (q w))))

/-- **A curve through the inserted wedge**: a future time-like curve `α` of `U` gives a future time-like curve `K ∘ α` of the glued space, which is `[B α]` below `S₁`, is in the wedge between, and is
`[B' α]` above `S₂`. -/
theorem isCurve_insert {α : ℝ → AdSCover 2} (hα : AdSCover.IsCausalCurve (KLt (-1)) α) (h1 : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ misnerDomain) :
    h.str.IsCurve (KLt (-1)) (h.insertMap ∘ α) :=
  h.maps_spec.2.1.2.isCurve (isKInvariant_klt (-1)) ((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).2 hα) fun s hs => h.maps_spec.2.1.1 ▸ h1 s hs

/-! ## 4. The singular AdS spacetime and its sign -/

variable {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData}

/-- **The type and the two signs of every link** of a point of the line, whatever the circle and the local model: `.spacelike false 2`; `IsPositiveGlue` (the gluing map, the
convention of record, DEC-232), not `IsPositive` (the factor of the lifted holonomy of the developing map, the letter of l.739 and l.915); not regular. -/
theorem link_signs {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    C'.HasType (.spacelike false 2) ∧ C'.linkType.degree = 2 ∧ C'.IsPositiveGlue ∧ ¬ C'.IsPositive ∧ ¬ C'.IsRegular := by
  have h0 : h.str.HasLineClass x (LinkType.spacelike false 2).antiClass :=
    ⟨L, inferInstance, C, Δ, h.glue.isSingLinePointVia hx, by rw [GammaLinkCircle.hasType_iff.1 h.hasType]⟩
  have h1 := h0.unique ⟨L', inferInstance, C', Δ', h', rfl⟩
  have h2 := C'.linkType.mem_antiClass_self
  rw [← h1, antiClass_spacelike] at h2
  have h3 : C'.HasType (.spacelike false 2) := GammaLinkCircle.hasType_iff.2 h2
  have h4 := h3.isSpacelikeNegative
  exact ⟨h3, by rw [GammaLinkCircle.hasType_iff.1 h3]; rfl, h4.isPositiveGlue, h4.not_isPositive, fun hr => h4.not_isPositive hr.isPositive⟩

/-- **BBS § 3.7, l.1276–1278: the insertion of `V`**, at the space-like geodesic of record `c̃`, for `ũAdS₃` cut along any `S = S_a` and any wedge `V`, between `S₁ = S_{a₁}` and `S₂ = S_{a₂}`, `a₁ < a₂`.
The space, with its structure:

* it is Hausdorff, a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form;
* its singular set is the line `c`, a closed embedded line, whose neighbourhoods are those of `c̃` in `ũAdS₃` and in the closure of `V`;
* `c` is a singular line, every singular line lies in it, and no point is an interaction;
* every point of `c` has a link, and every link of it, in any local model, is space-like of degree `2`, not regular, `IsPositiveGlue` and not `IsPositive`: « positive », as printed, in the
  convention of record, and negative in the literal one;
* no point of `c` is regular in fact. -/
theorem insert_singular :
    haveI : Nonempty L := C.nonempty
    (T2Space h.Space ∧ IsSingularAdSSpacetime h.Space h.str ∧ IsSingularKSpacetimeCentred (-1) h.Space h.str ∧
      IsSingularKSpacetimeLiteral (-1) h.Space h.str) ∧
    (h.str.sing = h.glue.line ∧ IsClosedEmbedding (fun b : ℝ => h.glue.cone (singLine L b)) ∧
      range (fun b : ℝ => h.glue.cone (singLine L b)) = h.glue.line ∧
      ∀ b : ℝ, (∀ l : Filter h.glue.rest, Tendsto h.glue.cls l (𝓝 (h.glue.cone (singLine L b))) ↔
          Tendsto (fun w : h.glue.rest => (w : AdSCover 2)) l (𝓝 (adsGeodPt b))) ∧
        ∀ l : Filter {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂},
          Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => h.insertMap (w : AdSCover 2)) l (𝓝 (h.glue.cone (singLine L b))) ↔
            Tendsto (fun w : {w : AdSCover 2 // w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} => (w : AdSCover 2)) l (𝓝 (adsGeodPt b))) ∧
    (h.str.IsSingularLine h.glue.line ∧ (∀ l, h.str.IsSingularLine l → l ⊆ h.glue.line) ∧ ∀ x, ¬ h.str.IsInteraction x) ∧
    (∀ x ∈ h.glue.line, h.str.IsSingLinePointVia x Δ ∧ ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ' : C'.DevData),
      h.str.IsSingLinePointVia x Δ' → C'.HasType (.spacelike false 2) ∧ C'.linkType.degree = 2 ∧ C'.IsPositiveGlue ∧ ¬ C'.IsPositive ∧ ¬ C'.IsRegular) ∧
    ∀ x ∈ h.glue.line, ¬ h.str.IsRegularInFact x := by
  obtain ⟨h1, -, ⟨h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, h10⟩ := h.glue.coneGlue_singular
  exact ⟨h1, ⟨h3, h4, h5, h.tendsto_line_iff⟩, ⟨h6, h7, h9⟩, fun x hx => ⟨h8 x hx, fun L' _ C' Δ' h' => h.link_signs hx h'⟩, h10 h.hol_ne_one⟩

/-- **The insertion of `V` compared with the other two constructions.** Every link of a point of the line of the insertion has the type `.spacelike false 2`, that of every link of a point of the lines `c`,
`c₊` of the first construction (l.1218–1229); and every link of a point of the line obtained when `V` is removed (l.1268–1275) has the type `.spacelike true 2`. So the insertion of `V` has the sign
opposite to its removal, as printed (l.1275–1278), in each convention. -/
theorem compare (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    (∀ x ∈ h.glue.line, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), h.str.IsSingLinePointVia x Δ →
      C.linkType = .spacelike false 2 ∧ ¬ C.IsPositive ∧ C.IsPositiveGlue) ∧
    (∀ x ∈ SpacelikeWedge.line a₁ a₂, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), (SpacelikeWedge.str h.lt).IsSingLinePointVia x Δ →
      C.linkType = .spacelike true 2 ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue) ∧
    ∀ y ∈ AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      (adsTachyonSpaceStructure φ₁ hζ).IsSingLinePointVia y Δ → C.linkType = .spacelike false 2 ∧ ¬ C.IsPositive ∧ C.IsPositiveGlue := by
  obtain ⟨h1, h2, -⟩ := compare_tachyon h.lt φ₁ hζ
  refine ⟨fun x hx L _ C Δ h' => ?_, h1, h2⟩
  obtain ⟨k1, -, k2, k3, -⟩ := h.link_signs hx h'
  exact ⟨GammaLinkCircle.hasType_iff.1 k1, k3, k2⟩

end IsInsertLine

/-! ## 5. Instance -/

/-- The orbits of the boosts in `U` are future time-like curves. -/
theorem isCausalCurve_boost {w : AdSCover 2} (hw : w ∈ misnerDomain) {s : ℝ} (hs : 0 < s) :
    AdSCover.IsCausalCurve (KLt (-1)) fun u => adsBoost (u * s) w := by
  obtain ⟨δ, hδ, h⟩ := exists_klt_misner hw
  have hc : Continuous fun u : ℝ => adsBoost (u * s) w := by
    have := (ShiftQuotient.misnerCoord.continuous_flow (ζ := 1) (Datum.Dom.mk w hw)).comp (continuous_id.mul (continuous_const (y := s)))
    exact Datum.Dom.continuous_pt.comp this
  refine ⟨hc.continuousOn, fun u _ => ⟨δ / (2 * s), by positivity, fun a ha b hb hab => h _ _ (by nlinarith) ?_⟩⟩
  have h3 : b - a < δ / s := by
    have h5 : δ / s = δ / (2 * s) + δ / (2 * s) := by field_simp; ring
    linarith [ha.1.1, hb.1.2]
  rw [lt_div_iff₀ hs] at h3
  linarith

/-- **Instance: `S = S₀`, and `V` between `S₁` (rapidity `1`) and `S₂` (rapidity `2`).** With `u = (0, e₂)`, a point of `S₀` over `(√2; 0, 0, 1)`, and `B_c` the boost of rapidity `c`: the point of abscissa `2` of the line
is singular and has a link, of type `.spacelike false 2`, `IsPositiveGlue` and not `IsPositive`; the points `B₁ u`, `B_{3/2} u`, `B₂ u` are on `S₁`, in `V` and on `S₂`, their images in the space are regular points, and are the class
of no point of `ũAdS₃ ∖ (S₀ ∪ c̃)`; and there is a future time-like curve `Γ` of the space from `[B₋₁ u]`, below `S₀`, through the inserted point `K (B_{3/2} u)`, to `[B₁ u]`, above `S₀`. -/
theorem insert_instance :
    let u : AdSCover 2 := AdSCover.mk 0 (eSp 1)
    (u ∈ misnerHalfPlane 0 ∧ adsBoost 1 u ∈ misnerHalfPlane 1 ∧ adsBoost (3 / 2) u ∈ wedge 1 2 ∧ adsBoost 2 u ∈ misnerHalfPlane 2) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L) (Δ : C.DevData) (τ : ℝ → ℝ) (s₀ : ℝ) (h : IsInsertLine Δ 0 1 2 τ s₀),
      IsSingularAdSSpacetime h.Space h.str ∧
      (h.glue.cone (singLine L 2) ∈ h.str.sing ∧ h.str.IsSingLinePointVia (h.glue.cone (singLine L 2)) Δ ∧ C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
      (∀ c ∈ ({1, 3 / 2, 2} : Set ℝ), h.insertMap (adsBoost c u) ∉ h.str.sing ∧ ∀ v, h.glue.cls v ≠ h.insertMap (adsBoost c u)) ∧
      ∃ Γ : ℝ → h.Space, h.str.IsCurve (KLt (-1)) Γ ∧ Γ 0 = h.classMap (adsBoost (-1) u) ∧ Γ (1 / 2) = h.insertMap (adsBoost (3 / 2) u) ∧ Γ 1 = h.classMap (adsBoost 1 u) := by
  intro u
  have hu : u ∈ misnerHalfPlane 0 := by
    have hpi := Real.pi_pos
    rw [mem_misnerHalfPlane_iff]
    refine ⟨⟨show -(π / 2) < (0 : ℝ) by linarith, show (0 : ℝ) < π / 2 by linarith⟩, ?_, ?_⟩
    · show 0 < (eSp 1 : EuclideanSpace ℝ (Fin 2)) 1
      simp [eSp]
    · simp [adsCoverMap, u]
  have hc : ∀ c, adsBoost c u ∈ misnerDomain ∧ misnerRapidity (adsBoost c u) = c := fun c =>
    ⟨adsBoost_mem_misner c hu.1, by rw [misnerRapidity_adsBoost c hu.1, hu.2, zero_add]⟩
  refine ⟨⟨hu, hc 1, ⟨(hc _).1, by rw [(hc _).2]; constructor <;> norm_num⟩, hc 2⟩, ?_⟩
  obtain ⟨L, i, C, Δ, τ, s₀, h⟩ := exists_isInsertLine 0 (show (1 : ℝ) < 2 by norm_num)
  haveI : Nonempty L := C.nonempty
  have hl : h.glue.cone (singLine L 2) ∈ h.glue.line := ⟨_, ⟨2, rfl⟩, rfl⟩
  obtain ⟨⟨a1, a2, -⟩, -, ⟨c1, c2⟩, ⟨c3, -⟩, -⟩ := h.maps_spec
  obtain ⟨k1, -, k2, k3, -⟩ := h.link_signs hl (h.glue.isSingLinePointVia hl)
  refine ⟨L, i, inferInstance, C, Δ, τ, s₀, h, h.glue.isSingularKSpacetimeCentred.isSingularKSpacetime, ⟨h.glue.str_sing.symm ▸ hl, h.glue.isSingLinePointVia hl, k1, k2, k3⟩,
    fun c hc' => ⟨?_, fun v e => ?_⟩, h.insertMap ∘ fun t => adsBoost (t * 3) u, h.isCurve_insert (isCausalCurve_boost hu.1 (by norm_num)) fun t _ => (hc _).1, ?_, ?_, ?_⟩
  · rw [h.glue.str_sing]; exact h.maps_off_line.2 _ (hc c).1
  · refine c3 v v.2 _ (hc c).1 ?_ ((a2 v).trans e)
    rw [(hc c).2]
    rcases hc' with rfl | rfl | rfl <;> constructor <;> norm_num
  · show h.insertMap (adsBoost (0 * 3) u) = _
    rw [(c1 _ (hc _).1 (by rw [(hc _).2]; norm_num)).2, ← adsBoost_add]; norm_num
  · show h.insertMap (adsBoost (1 / 2 * 3) u) = _
    norm_num
  · show h.insertMap (adsBoost (1 * 3) u) = _
    rw [(c2 _ (hc _).1 (by rw [(hc _).2]; norm_num)).2, ← adsBoost_add]; norm_num

end WedgeInsert

end GX
