import GX.BBS.AdSMisnerSingular

/-!
# The glued wedge `W` of a light-like geodesic (BBS § 3.7): with `P₁` glued to `P₂` by the parabolic isometry that fixes `c`, it is a singular AdS spacetime with two singular lines of degree 0, `c`, extreme BTZ-like past, and `c₊`, extreme BTZ-like future

Target `T-bbs-ads-wedge-chart`, part `W` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, § 3.7, l.1450–1454, and l.880–891 for the types. No label is marked. 0 `sorry`, standard axioms only.

> Finally, extreme BTZ-like singularities can be described in a way similar to what we have done for (non extreme) BTZ-like
> singularities. As a matter of fact, when we glue the wedge $W$ between $P_1$ and $P_2$ we obtain a (static) extreme BTZ black-holes as
> described in \cite{BTZ} (see also \cite[section~3.2, section~10.3]{barbtz2}). Further comments and details are left to the reader
> (l.1450–1454)

## Main declarations (namespace `GX.ExtremeWedge`)

Everything is for the data `(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃` (`GX.IsAdsPhotonData`), `P₁ = P_a`, `P₂ = P_{a+ζ}`, all `a`, all `ζ > 0`;
`W = GX.adsLineWedge c Q a (a + ζ)`, `c₊ = GX.adsConjGeod c`. A flag `b` names a line: `false` for `c`, `true` for `c₊`.

* **The space** `Space c Q U a ζ`, the quotient of `closure W` by `p ∼ U_ζ p`, `p ∈ P₁`, and **its structure** `str h a hζ`: the glued regular structure of the
  complement of the two lines (`GX.WedgeGlue.IsSlabGlue.regStr`), carried by the inclusion.
* **The statement: `extremeWedge_singular`.** The space is a singular AdS spacetime, also in the literal form; its singular set is `c ∪ c₊`, a disjoint
  union of two closed embedded lines; both are singular lines and every singular line lies in one of them; no interaction. No point of the
  lines is regular in fact. The structure is determined by its regular part, and (`str_unique_of_glue`) by the class map on `W` and the gluing
  map on one strip around `P₁`.
* **The types.** At a point of `c` the line type is `.extremeBTZ false`, extreme BTZ-like past; every link, in any local model, has type `.extremeBTZ false`
  or `.cuspidal true`, degree `0`, `L = i⁺(L)`, `i⁻(L) = ∅`. At a point of `c₊`: `.extremeBTZ true`, extreme BTZ-like future; every link has type
  `.extremeBTZ true` or `.cuspidal false`, degree `0`, `L = i⁻(L)`, `i⁺(L) = ∅`. See « Two types for one line ».
* **The links: `IsLine`, `exists_isLine`**: at `p = [(1; 1, 0)]`, the arc of the directions of the `P_x`, `a ≤ x ≤ a + ζ`, on the future side of `c`, on the past
  side of `c₊`, glued along its ends (`exists_slope_devData`). **`isIso_lineChart`**: for each such `L` the cone chart is an isomorphism from
  the whole of `e(𝔢(L))` onto an open set that contains the whole line and does not meet the other.
* **Instance** `extremeWedge_instance`, at the geodesic of record, `a = 0`, `ζ = 1`.

## Two types for one line

A point of a singular line has a link at each of the two directions of the line, `p` and `−p`, and their types are antipodal. For a light-like line, one
is on `∂ℍ²₊` and the other on `∂ℍ²₋`. In the paper's words (l.882–891) the link of `c` at its future direction is a future cuspidal singularity,
and at its past direction an extreme BTZ-like past singularity: « what could have been called a cuspidal singular line, is actually included
an extreme BTZ-like singular line » (l.1011–1012). The type of the line (`GX.LinkType.toLine`) is one of the two, `.extremeBTZ false`. The same for `c₊`.

## Hypothesis checklist: l.1450–1454, sentence by sentence

| BBS | here |
|---|---|
| « extreme BTZ-like singularities can be described in a way similar to […] (non extreme) BTZ-like singularities » (l.1450–1451) | ✓ `c` is extreme BTZ-like past and `c₊` extreme BTZ-like future, as in l.1376–1377 for the space-like `c` (`GX.BBS.AdSBTZSingular`) |
| « we glue the wedge `W` between `P₁` and `P₂` » (l.1451–1452) | ⚠ readings: `P₁`, `P₂`, `W`, `c₊` of `GX.BBS.AdSPhotonData`; the space is the quotient of `closure W`, which contains `c` and `c₊`, of record by DEC-372 (a). The gluing isometry, not named in the sentence, is `U_ζ`, the only element of `G₋₁`, up to lift, that fixes `c` pointwise and carries `P₁` onto `P₂` (`GX.IsAdsPhotonData.existsUnique_glue`) |
| « we obtain a (static) extreme BTZ black-holes » (l.1452) | ⚠ not here: `GX.WedgeGlue.photon_glue_printed`, on the complement of the two lines, with `M = J = 0` |
| « Further comments and details are left to the reader » (l.1454) | the two singular lines are such a detail; the text does not name them here |

## SCOPE (disclosed)

* **(a) The structure is a choice**, of record by DEC-372 (b), defined by its regular part. The two uniqueness theorems say what the choice is. That the points of `c ∪ c₊` are
  singular is not part of it.
* **(b)** The degree is `0`, so there is no sign to state, and OQ-179 is not concerned.
* **(c)** The closed curves of the regular part along the orbits of `U_s` are space-like (by hand, from the metric `r² dφ²` of
  `GX.WedgeGlue.photon_glue_printed`), unlike those of the Misner gluing. That the space has no closed causal curve is not stated.
* **(d)** Not here: l.1443–1447 (the cut along `L⁺`, `GX.BBS.AdSPhotonCut`); the lines and comments of [barbtz2]; a time orientation of the space, that all its points are in the
  future of `c` and in the past of `c₊` (that `c` has a future and no past, and `c₊` a past and no future, follows from the line types by
  `GX.SingularChartStructure.HasLineType.hasNoFuture_iff`, `GX.BBS.ClassisingPrinted`), its homeomorphism type, second countability; the dependence on `a`, `Q`, `U`.
* **(e)** That the axis of the chart is directed to the future along `c`, on which « future direction » rests, is `C.pt ∈ ∂ℍ²₊` and `covers`: the elements
  of `G₋₁` preserve the time orientation (by hand).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `isPreconnected_iff_subset_of_disjoint_closed`, `image_const_mul_uIcc`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSPhotonSpace ShiftQuotient HSCheminsing

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

local notation "pᵥ" => adsPhotonRay

namespace ExtremeWedge

open WedgeGlue

/-! ## 1. The circles at the light-like point `p`: the slopes between two values, glued -/

/-- The sign of a line: `1` for `c` (`b = false`), `−1` for `c₊` (`b = true`). -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

theorem sgn_eq (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- **The type of the link read at the future direction of the line**: `.cuspidal true` for `c` (`b = false`), `.extremeBTZ true` for `c₊`
(`b = true`). Its antipode, the type read at the past direction, is `.extremeBTZ false` for `c`, `.cuspidal false` for `c₊`. -/
def futureType (b : Bool) : LinkType := if b then .extremeBTZ true else .cuspidal true

/-- The line type is `.extremeBTZ b`: extreme BTZ-like past for `c`, extreme BTZ-like future for `c₊`. -/
theorem futureType_toLine (b : Bool) : (futureType b).toLine = .extremeBTZ b := by cases b <;> rfl

theorem adsPhotonP_inv (s : ℝ) : (adsPhotonP s)⁻¹ = adsPhotonP (-s) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_)))
  show (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) ((adsPhotonLor (-s) : 𝕄 ≃ₗ[ℝ] 𝕄) v) = v
  rw [adsPhotonLor_apply, adsPhotonLor_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp <;> ring

/-- `B(p, ·)` on the direction of slope `a` on the side `η`: negative for `η = 1`, the future side, positive for `η = −1`. -/
theorem nullPairing_slopeDir (b : Bool) (a : ℝ) : nullPairing pᵥ (adsSlopeDir (sgn b) a) * sgn b < 0 := by
  have h0 := tpMk_adsSlopeVec_ne (sgn_eq b) a
  have h1 : Causal.Flat.minkB (pᵥ : 𝕄) (adsSlopeVec (sgn b) a) = -sgn b := by
    rw [minkB_two]; simp [adsSlopeVec, coe_adsPhotonRay]
  rw [adsSlopeDir, nullPairing_dirOf pᵥ adsPhotonRay_mem.1 h0, h1]
  have h2 := inv_pos.2 (norm_pos_iff.2 h0)
  have h3 := adsBTZ_sign_mul_self (sgn_eq b)
  nlinarith

/-- **The circle of the slopes between `x` and `y`, glued along its ends**, `x ≠ y`, on the side of `b`: at `p`, of degree `0` and type
`GX.ExtremeWedge.futureType b`; it has developing data that begin at the direction of slope `x`, of holonomy `A_{y−x}`, injective on the period
`[0, 1]`, onto the directions of slope between `x` and `y`. -/
theorem exists_slope_devData (b : Bool) {x y : ℝ} (hxy : x ≠ y) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link pᵥ) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP pᵥ) (Link pᵥ))) (hL : IsCircle L)
      (Δ : (GammaLinkCircle.mk pᵥ cs hcs hL).DevData),
      (GammaLinkCircle.mk pᵥ cs hcs hL).HasType (futureType b) ∧ Δ.d 0 = adsSlopeDir (sgn b) x ∧ Δ.hol = adsPhotonP (y - x) ∧
        InjOn Δ.d (Icc 0 1) ∧ Δ.d '' Icc 0 1 = adsSlopeDir (sgn b) '' uIcc x y := by
  have hη := sgn_eq b
  have hp : Causal.Flat.minkQ (pᵥ : 𝕄) = 0 := adsPhotonRay_mem.1
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent pᵥ
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictAnti_lift_adsSlopeDir hη hθ
  have himg : ∀ {u v : ℝ}, u < v → linkCover pᵥ θ '' Icc (T v) (T u) = adsSlopeDir (sgn b) '' Icc u v := by
    intro u v huv
    ext σ; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc' huv.le hTc.continuousOn ht
      exact ⟨z, hz, (hd z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨T z, ⟨hT.antitone hz.2, hT.antitone hz.1⟩, hd z⟩
  -- the type, from one direction of the image
  have hty : ∀ {L : Type} [TopologicalSpace L] (cs : ChartedSpace (Link pᵥ) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP pᵥ) (Link pᵥ))) (hL : IsCircle L) {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde} {ρ : GammaP pᵥ} {z : ℝ},
      (GammaLinkCircle.mk pᵥ cs hcs hL).IsLiftedDev θ E D f → (∃ x, f x = x) → f ≠ 1 →
      (∀ t, linkCover pᵥ θ (f t) = ρ • linkCover pᵥ θ t) → T z ∈ range D →
      (GammaLinkCircle.mk pᵥ cs hcs hL).HasType (futureType b) := by
    intro L _ cs hcs hL E D f ρ z hD hfix hf1 hf ⟨t, ht⟩
    have hpar : GTilde.IsParabolic f := (isParabolic_iff_ne_one_of_lift hp hf hfix).2 hf1
    have hσ : adsSlopeDir (sgn b) z ∈ linkCover pᵥ θ '' range D := ⟨_, ⟨t, ht⟩, hd z⟩
    have hs := nullPairing_slopeDir b z
    have hr := HS.region_eq_of_mem adsPhotonRay_mem
    have hi := GammaLinkCircle.IsLiftedDev.null_degree_zero (C := ⟨pᵥ, cs, hcs, hL⟩) hD hp hpar hfix
    refine ⟨θ, hθ, E, D, f, hD, ?_⟩
    cases b
    · refine ⟨hr, hpar, hfix, ?_⟩
      have hs : nullPairing pᵥ (adsSlopeDir (sgn false) z) < 0 := by simpa [sgn] using hs
      rcases hi with hi | hi
      · exact hi.trans (by rw [iPlus_of_bdPlus adsPhotonRay_mem, lightDomain_hypPlus_eq adsPhotonRay_mem])
      · exact (lt_asymm hs (hi.subset hσ)).elim
    · refine ⟨hr, hpar, hfix, ?_⟩
      have hs : 0 < nullPairing pᵥ (adsSlopeDir (sgn true) z) := by simpa [sgn] using hs
      rcases hi with hi | hi
      · exact (lt_asymm hs (hi.subset hσ)).elim
      · exact hi.trans (by rw [iMinus_of_bdPlus adsPhotonRay_mem, lightDomain_deSitter_eq hp, nullNonneg_sdiff])
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨L, i, cs, hcs, hL, E, D, f, ⟨hD, hfix, hf1, hf, hm⟩, -, Δ, d1, d2, d3, d4⟩ :=
      exists_arc_devData hp.ge θ (hT h) (hlt _ _) (ρ := adsPhotonP (x - y)) (by
        rw [hd, hd, adsPhotonP_smul_adsSlopeDir hη, add_sub_cancel])
    exact ⟨L, i, cs, hcs, hL, Δ, hty cs hcs hL hD hfix hf1 hf hm, d1.trans (hd x), by rw [d2, adsPhotonP_inv, neg_sub], d3,
      by rw [d4, himg h, uIcc_of_le h.le]⟩
  · obtain ⟨L, i, cs, hcs, hL, E, D, f, ⟨hD, hfix, hf1, hf, hm⟩, ⟨Δ, d1, d2, d3, d4⟩, -⟩ :=
      exists_arc_devData hp.ge θ (hT h) (hlt _ _) (ρ := adsPhotonP (y - x)) (by
        rw [hd, hd, adsPhotonP_smul_adsSlopeDir hη, add_sub_cancel])
    exact ⟨L, i, cs, hcs, hL, Δ, hty cs hcs hL hD hfix hf1 hf hm, d1.trans (hd x), d2, d3, by rw [d4, himg h, uIcc_of_ge h.le]⟩

/-! ## 2. The space, its lines, its structure -/

/-- **The space `𝒲`**: the quotient of `closure W`, `W` the wedge between `P₁ = P_a` and `P₂ = P_{a+ζ}`, by `p ∼ U_ζ p`, `p ∈ P₁`; the quotient
topology. -/
abbrev Space (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a ζ : ℝ) : Type :=
  LeafQuot (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (U ζ)

/-- The class map `closure W → 𝒲`. -/
abbrev mk (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a ζ : ℝ) :
    closure (adsLineWedge c Q a (a + ζ)) → Space c Q U a ζ := cls _ _ _

/-- `c` for `b = false`, `c₊` for `b = true`. -/
def edge (c : Set (AdSCover 2)) (b : Bool) : Set (AdSCover 2) := if b then adsConjGeod c else c

/-- **The lines of `𝒲`**: the classes of the points of `c` (`b = false`), of `c₊` (`b = true`). -/
def line (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a ζ : ℝ) (b : Bool) :
    Set (Space c Q U a ζ) := mk c Q U a ζ '' {p | (p : AdSCover 2) ∈ edge c b}

variable {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} {a ζ : ℝ}

theorem edge_subset (c : Set (AdSCover 2)) (b : Bool) : edge c b ⊆ c ∪ adsConjGeod c := by
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem lines_eq (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a ζ : ℝ) :
    mk c Q U a ζ '' {p | (p : AdSCover 2) ∈ c ∪ adsConjGeod c} = line c Q U a ζ false ∪ line c Q U a ζ true := by
  rw [line, line, ← image_union]; rfl

theorem nonempty_between (h : IsAdsPhotonData c Q U) : ((lineDatum h).U : Set (AdSCover 2)).Nonempty :=
  ⟨_, (h.leaf_nonempty 0).some_mem.2⟩

/-- **The singular AdS structure of `𝒲`**, of record by DEC-372 (b): the glued regular structure of the complement of the two lines, `GX.WedgeGlue.IsSlabGlue.regStr`,
carried by the inclusion; the points of `c` and `c₊` have no chart. -/
def str (h : IsAdsPhotonData c Q U) (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : SingularKStructure (-1) (Space c Q U a ζ) :=
  (isSlabGlue_line h a hζ).spaceStr (nonempty_between h)

/-- **Its singular set is `c ∪ c₊`.** -/
theorem str_sing (h : IsAdsPhotonData c Q U) (hζ : 0 < ζ) :
    (str h a hζ).sing = line c Q U a ζ false ∪ line c Q U a ζ true :=
  ((isSlabGlue_line h a hζ).spaceStr_sing _).trans (lines_eq c Q U a ζ)

/-- `closure W` is the union of the closed leaves `P_x ∪ c ∪ c₊`, `a ≤ x ≤ a + ζ`. -/
theorem mem_closure_iff_leaf (h : IsAdsPhotonData c Q U) (a : ℝ) (hζ : 0 < ζ) (w : AdSCover 2) :
    w ∈ closure (adsLineWedge c Q a (a + ζ)) ↔ (∃ x ∈ Icc a (a + ζ), w ∈ adsLineLeaf c (Q x)) ∨ w ∈ c ∪ adsConjGeod c := by
  rw [mem_closure_wedge_iff h (by linarith)]
  simp only [mem_leaf_iff h]
  refine or_congr ⟨fun ⟨h1, h2⟩ => ⟨_, h2, h1, rfl⟩, fun ⟨x, hx, h1, h2⟩ => ⟨h1, h2 ▸ hx⟩⟩ Iff.rfl

/-! ## 3. The circles of the two lines -/

/-- **`Δ` is developing data of the link of the line `edge c b` of `𝒲`, read in the chart `Φ`**: the circle is at a light-like future point,
the future direction of the line in the chart, and has the type `GX.ExtremeWedge.futureType b`; `Φ` covers the whole line and none of the other;
and `Δ` reads the quotient (`GX.GammaLinkCircle.DevData.IsGlueLine`): the period begins at the direction of `P_a`, covers the directions of
`closure W` once, and the holonomy is `U_ζ` read in `Φ`. -/
structure IsLine {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (c : Set (AdSCover 2))
    (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a ζ : ℝ) (b : Bool) (Φ : 𝕄 → AdSCover 2) : Prop where
  pt_mem : C.pt ∈ HS.piece 2 .bdPlus
  type : C.HasType (futureType b)
  subset_range : edge c b ⊆ range Φ
  line : ∀ u, Φ u ∈ edge c b ↔ tpMk C.pt u = 0
  other : ∀ u, Φ u ∉ edge c (!b)
  glue : Δ.IsGlueLine (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (c ∪ adsConjGeod c) (U ζ) Φ

theorem edge_record (b : Bool) : edge adsPhotonGeod b = adsPhotonEdge (sgn b) := by
  cases b
  · simp [edge, sgn, adsPhotonEdge_one]
  · simp [edge, sgn, adsPhotonEdge_neg_one]

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- **The circles of the two lines exist**, for the data `(c, Q, U)` of every light-like geodesic, all `a` and all `ζ > 0`. -/
theorem exists_isLine (h : IsAdsPhotonData c Q U) (a : ℝ) (hζ : 0 < ζ) (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2),
      IsLine Δ c Q U a ζ b Φ := by
  have hη := sgn_eq b
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 h.geod
  obtain ⟨l, m, hl, hQ, hU⟩ := h.exists_affine (isAdsPhotonData_record.image hφ)
  have hxy : l * a + m ≠ l * (a + ζ) + m := fun e => mul_ne_zero hl hζ.ne' (by linarith)
  obtain ⟨L, i, cs, hcs, hL, Δ, hty, d1, d2, d3, d4⟩ := exists_slope_devData b hxy
  have hi : ∀ (S : Set (AdSCover 2)) u, (φ ∘ adsConeLift (sgn b)) u ∈ φ '' S ↔ adsConeLift (sgn b) u ∈ S := fun S u =>
    φ.injective.mem_set_image
  have hleaf : ∀ x u, (φ ∘ adsConeLift (sgn b)) u ∈ adsLineLeaf (φ '' adsPhotonGeod) (Q x) ↔
      tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u = adsSlopeDir (sgn b) (l * x + m) := fun x u => by
    rw [hQ, ← hφ.image_adsLineLeaf, hi, adsConeLift_mem_leaf_iff hη]
  have hedge : ∀ b', edge (φ '' adsPhotonGeod) b' = φ '' adsPhotonEdge (sgn b') := fun b' => by
    rw [← edge_record]
    cases b'
    · rfl
    · exact (hφ.image_adsConjGeod _).symm
  have haxis : ∀ u, (φ ∘ adsConeLift (sgn b)) u ∈ φ '' adsPhotonGeod ∪ adsConjGeod (φ '' adsPhotonGeod) ↔ tpMk pᵥ u = 0 := fun u => by
    rw [← hφ.image_adsConjGeod, ← image_union, hi, adsConeLift_mem_edges_iff hη]
  have huI : adsSlopeDir (sgn b) '' uIcc (l * a + m) (l * (a + ζ) + m) =
      (fun x => adsSlopeDir (sgn b) (l * x + m)) '' Icc a (a + ζ) := by
    rw [show (fun x => adsSlopeDir (sgn b) (l * x + m)) = adsSlopeDir (sgn b) ∘ (fun x => x + m) ∘ (fun x => l * x) from rfl, image_comp,
      image_comp, ← uIcc_of_le (show a ≤ a + ζ by linarith), image_const_mul_uIcc, image_add_const_uIcc]
  refine ⟨L, i, _, Δ, φ ∘ adsConeLift (sgn b), adsPhotonRay_mem, hty, ?_, fun u => ?_, fun u hu => ?_, ?_, ?_, haxis, d3, fun u hu => ?_,
    fun u => ?_, fun u => ?_⟩
  · rw [hedge, adsPhotonEdge_eq hη]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, rfl⟩
  · rw [hedge, hi]; exact adsConeLift_mem_edge_iff hη u
  · rw [hedge, hi, sgn_not] at hu; exact adsConeLift_notMem_other hη u hu
  · exact φ.isOpenEmbedding.comp ((isOpen_adsConeSheet _).isOpenEmbedding_subtypeVal.comp (adsConeHomeo hη).isOpenEmbedding)
  · obtain ⟨k, hk⟩ : ∃ k : kGroup (-1) 2, ∀ u, (adsCover (adsConeLift (sgn b) u) : KAmb 2) =
        (k : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u) := by
      rcases hη with e | e <;> rw [e]
      · exact ⟨1, fun u => by rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl⟩
      · exact ⟨kNegOne even_two, fun u => by rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inr rfl), neg_one_smul]; rfl⟩
    refine ⟨g * k, fun u => ?_⟩
    show (adsCover (φ (adsConeLift (sgn b) u)) : KAmb 2) = _
    rw [hφ.coe, hk]; rfl
  · rw [mem_closure_iff_leaf h a hζ, or_iff_left fun h' => hu ((haxis u).1 h'), d4, huI]
    simp only [hleaf]
    exact ⟨fun ⟨x, hx, _, e⟩ => ⟨x, hx, e.symm⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, hu, e.symm⟩⟩
  · rw [hleaf, d1]
  · rw [d2, hU]
    simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    rw [adsPhotonU_adsConeLift hη, show l * (a + ζ) + m - (l * a + m) = l * ζ by ring]; rfl

section Lines

variable (h : IsAdsPhotonData c Q U) (hζ : 0 < ζ) {b : Bool} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
  {Φ : 𝕄 → AdSCover 2}

/-- **The cone chart of `𝒲` along the line of `b`**, `e(𝔢(L)) ⇀ 𝒲`, everywhere defined. -/
def lineChart (H : IsLine Δ c Q U a ζ b Φ) : OpenPartialHomeomorph (Susp (BiSusp L)) (Space c Q U a ζ) :=
  (isSlabGlue_line h a hζ).lineChart H.glue

include h hζ in
/-- The neighbourhood `GX.glueNhd` contains the whole line and does not meet the other. -/
theorem nhd_spec (H : IsLine Δ c Q U a ζ b Φ) :
    line c Q U a ζ b ⊆ glueNhd (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (U ζ) Φ ∧
      Disjoint (glueNhd (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (U ζ) Φ) (line c Q U a ζ (!b)) := by
  have hG := isSlabGlue_line h a hζ
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, H.subset_range hp, rfl⟩
  · rw [Set.disjoint_left]
    rintro _ hz ⟨p, hp, rfl⟩
    obtain ⟨u, hu⟩ := (H.glue.cls_mem_glueNhd_iff hG.isLeafGlue p).1 hz
    exact H.other u (hu ▸ hp)

/-- **The cone chart along a line is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto an open neighbourhood of the
whole line, which does not meet the other line. -/
theorem isIso_lineChart (H : IsLine Δ c Q U a ζ b Φ) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (str h a hζ) (lineChart h hζ H) ∧ (lineChart h hζ H).source = univ ∧
      line c Q U a ζ b ⊆ (lineChart h hζ H).target ∧ Disjoint (lineChart h hζ H).target (line c Q U a ζ (!b)) := by
  have e : (lineChart h hζ H).target = glueNhd (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (U ζ) Φ :=
    H.glue.leafChart_target _ _
  rw [e]
  exact ⟨(isSlabGlue_line h a hζ).isIso_lineChart _ H.glue, rfl, nhd_spec h hζ H⟩

theorem line_subset (b : Bool) : line c Q U a ζ b ⊆ mk c Q U a ζ '' {p | (p : AdSCover 2) ∈ c ∪ adsConjGeod c} :=
  image_mono fun _ hp => edge_subset c b hp

theorem isSingLinePointVia (H : IsLine Δ c Q U a ζ b Φ) {x : Space c Q U a ζ} (hx : x ∈ line c Q U a ζ b) :
    (str h a hζ).IsSingLinePointVia x Δ :=
  (isSlabGlue_line h a hζ).isSingLinePointVia _ H.glue (line_subset b hx) ((nhd_spec h hζ H).1 hx)

include h hζ in
theorem exists_glueLine (x : Space c Q U a ζ) (hx : x ∈ mk c Q U a ζ '' {p | (p : AdSCover 2) ∈ c ∪ adsConjGeod c}) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2),
      Δ.IsGlueLine (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (c ∪ adsConjGeod c) (U ζ) Φ ∧
        x ∈ glueNhd (closure (adsLineWedge c Q a (a + ζ))) (adsLineLeaf c (Q a)) (U ζ) Φ := by
  obtain ⟨b, hb⟩ : ∃ b, x ∈ line c Q U a ζ b := by
    rw [lines_eq] at hx; exact hx.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
  obtain ⟨L, i, C, Δ, Φ, H⟩ := exists_isLine h a hζ b
  exact ⟨L, i, C, Δ, Φ, H.glue, (nhd_spec h hζ H).1 hb⟩

/-- **The type of every link** of a point of the line of `b`, whatever the circle and the local model: at a point of `c`, `.cuspidal true` or
`.extremeBTZ false`; at a point of `c₊`, `.extremeBTZ true` or `.cuspidal false`. The first is read at the future direction of the line, the
second at the past one. -/
theorem linkType_eq {x : Space c Q U a ζ} (hx : x ∈ line c Q U a ζ b) (hv : (str h a hζ).IsSingLinePointVia x Δ) :
    C.linkType = futureType b ∨ C.linkType = (futureType b).antipode := by
  obtain ⟨L', _, C', Δ', Φ', H⟩ := exists_isLine h a hζ b
  have e : C'.linkType = futureType b := GammaLinkCircle.hasType_iff.1 H.type
  exact e ▸ (isSingLinePointVia h hζ H hx).linkType_eq_or_antipode hv

include h hζ in
/-- **`c` and `c₊` are closed embedded lines of `𝒲`**, and are disjoint. -/
theorem lines_spec (a : ℝ) : (∀ b, IsClosed (line c Q U a ζ b) ∧ Nonempty (ℝ ≃ₜ line c Q U a ζ b)) ∧
    Disjoint (line c Q U a ζ false) (line c Q U a ζ true) := by
  have hG := isSlabGlue_line h a hζ
  obtain ⟨⟨γ, h1, h2, h3, h4⟩, h5⟩ := h.geod.exists_param
  constructor
  · intro b
    obtain ⟨γ, h1, h2⟩ : ∃ γ : ℝ → AdSCover 2, IsClosedEmbedding γ ∧ range γ = edge c b := by
      cases b
      · exact ⟨_, h1, h2⟩
      · exact ⟨_, h3, h4⟩
    have hc : ∀ t, γ t ∈ c ∪ adsConjGeod c := fun t => edge_subset c b (h2 ▸ mem_range_self t)
    have k1 : IsClosedEmbedding fun t => mk c Q U a ζ ⟨γ t, hG.subset_F (hc t)⟩ :=
      hG.isLeafGlue.isClosedEmbedding_cls_comp h1 _ (fun t h' => hG.disj _ (hc t) ((hG.mem_P _).1 h').1)
        fun t h' => hG.disj _ (hc t) ((hG.mem_image_P _).1 h').1
    have k2 : range (fun t => mk c Q U a ζ ⟨γ t, hG.subset_F (hc t)⟩) = line c Q U a ζ b := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨_, h2.subset (mem_range_self t), rfl⟩
      · rintro ⟨⟨w, hw⟩, hwc, rfl⟩
        obtain ⟨t, rfl⟩ := h2.symm.subset hwc
        exact ⟨t, rfl⟩
    exact ⟨k2 ▸ k1.isClosed_range, ⟨k1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr k2)⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    have := (hG.cls_eq_iff_of_mem_Λ (Or.inl hp) q).1 e.symm
    exact Set.disjoint_left.1 h5 hp (by rw [this]; exact hq)

/-- **No point of the lines is regular in fact**: the holonomy of its links is not `1`. -/
theorem no_regular_extension {x : Space c Q U a ζ} (hx : x ∈ line c Q U a ζ false ∪ line c Q U a ζ true) :
    ¬ (str h a hζ).IsRegularInFact x :=
  (((isSlabGlue_line h a hζ).singular_of_lines (nonempty_between h) (exists_glueLine h hζ)).2.1 x (lines_eq c Q U a ζ ▸ hx)).2

theorem mem_band_iff {w : AdSCover 2} : w ∈ band (lineDatum h) a (a + ζ) ↔ w ∈ adsLineWedge c Q a (a + ζ) :=
  (mem_wedge_iff h _ _ w).symm

/-- **The structure is determined by the gluing**: a structure `S` on `𝒲` for which the class map on `W`, and on one strip `|x − a| < δ`,
`δ ≤ ζ/2`, around `P_a` the map `k`, `k w = [w]` for `w ∈ P_x`, `x ≥ a`, and `k w = [U_ζ w]` for `w ∈ P_x`, `x ≤ a`, are embeddings has singular
set exactly `c ∪ c₊`, and is `GX.ExtremeWedge.str` up to the identity. That the points of the lines are singular for `S` is not a hypothesis. -/
theorem str_unique_of_glue {S : SingularKStructure (-1) (Space c Q U a ζ)} {δ : ℝ} (hδ : 0 < δ) (hδζ : δ ≤ ζ / 2)
    {i : band (lineDatum h) a (a + ζ) → Space c Q U a ζ} {k : band (lineDatum h) (a - δ) (a + δ) → Space c Q U a ζ}
    (hi : ∀ w, ∃ hw, i w = mk c Q U a ζ ⟨w, hw⟩)
    (hk : ∀ w : band (lineDatum h) (a - δ) (a + δ), ∀ x ≥ a, (w : AdSCover 2) ∈ adsLineLeaf c (Q x) → ∃ hw, k w = mk c Q U a ζ ⟨w, hw⟩)
    (hk' : ∀ w : band (lineDatum h) (a - δ) (a + δ), ∀ x ≤ a, (w : AdSCover 2) ∈ adsLineLeaf c (Q x) →
      ∃ hw, k w = mk c Q U a ζ ⟨U ζ w, hw⟩)
    (h₁ : (adsCoverStructure.restrictOpens (band (lineDatum h) a (a + ζ))).IsIsoEmbedding S i)
    (h₂ : (adsCoverStructure.restrictOpens (band (lineDatum h) (a - δ) (a + δ))).IsIsoEmbedding S k) :
    S.sing = line c Q U a ζ false ∪ line c Q U a ζ true ∧ (str h a hζ).IsIso S (OpenPartialHomeomorph.refl _) := by
  rw [← lines_eq]
  exact (isSlabGlue_line h a hζ).spaceStr_unique_of_glue _ (fun _ hx => no_regular_extension h hζ (lines_eq c Q U a ζ ▸ hx)) hδ hδζ hi
    (fun w hw => hk w _ hw ((mem_leaf_iff h _ _).2 ⟨w.2.1, rfl⟩)) (fun w hw => hk' w _ hw ((mem_leaf_iff h _ _).2 ⟨w.2.1, rfl⟩)) h₁ h₂

end Lines

/-! ## 4. The statement -/

/-- **BBS § 3.7, l.1450–1453: the gluing of `W`**, for the data `(c, Q, U)` of any light-like geodesic `c` of `ũAdS₃` (`GX.IsAdsPhotonData`), `P₁ = P_a`,
`P₂ = P_{a+ζ}`, all `a` and all `ζ > 0`. `𝒲 = GX.ExtremeWedge.Space c Q U a ζ` is `closure W` with `P₁` glued to `P₂` by `U_ζ`, and
`A = GX.ExtremeWedge.str h a hζ`. Write `line b` for the line `c` (`b = false`) or `c₊` (`b = true`).

* The singular set of `A` is `c ∪ c₊`, the disjoint union of two closed embedded lines; the complement with the glued regular structure embeds in
  `(𝒲, A)` by the inclusion, and so does `W ⊂ ũAdS₃` by `w ↦ [w]`.
* `(𝒲, A)` is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form.
* `c` and `c₊` are singular lines, every singular line lies in one of them, and no point is an interaction.
* For each of the two lines there are circles `L` with data `GX.ExtremeWedge.IsLine`, and for each of them the cone chart is an isomorphism from
  the whole of `e(𝔢(L))` onto an open set that contains the whole line and does not meet the other.
* At every point of `c` the line type is `.extremeBTZ false`, extreme BTZ-like past, and a link of type `.extremeBTZ false` exists; every link, in
  any local model, has type `.extremeBTZ false` or, if it is read at the direction of the line on `∂ℍ²₊`, `.cuspidal true`, its antipode; so
  degree `0`, `L = i⁺(L)` and `i⁻(L) = ∅`. The two types are of one line: « Two types for one line » above.
* At every point of `c₊` the line type is `.extremeBTZ true`, extreme BTZ-like future, and a link of type `.extremeBTZ true` exists; every link has
  type `.extremeBTZ true`, read on `∂ℍ²₊`, or `.cuspidal false`, read on `∂ℍ²₋`, degree `0`, `L = i⁻(L)` and `i⁺(L) = ∅`.
* No point of `c ∪ c₊` is regular in fact; and every structure on `𝒲` in which the complement of the lines, with the glued structure, embeds
  by the inclusion has singular set `c ∪ c₊`, and is `A` up to the identity. -/
theorem extremeWedge_singular (h : IsAdsPhotonData c Q U) (a : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    let A := str h a hζ
    let ℓ := line c Q U a ζ
    ((A.sing = ℓ false ∪ ℓ true ∧ Disjoint (ℓ false) (ℓ true)) ∧ ∀ b, IsClosed (ℓ b) ∧ Nonempty (ℝ ≃ₜ ℓ b)) ∧
    ((isSlabGlue_line h a hζ).regStr.IsIsoEmbedding A Subtype.val ∧
      (adsCoverStructure.restrictOpens (band (lineDatum h) a (a + ζ))).IsIsoEmbedding A
        fun w => mk c Q U a ζ ⟨w, subset_closure ((mem_band_iff h).1 w.2)⟩) ∧
    (IsSingularAdSSpacetime (Space c Q U a ζ) A ∧ IsSingularKSpacetimeCentred (-1) (Space c Q U a ζ) A ∧
      IsSingularKSpacetimeLiteral (-1) (Space c Q U a ζ) A) ∧
    ((∀ b, A.IsSingularLine (ℓ b)) ∧ ∀ l, A.IsSingularLine l → l ⊆ ℓ false ∨ l ⊆ ℓ true) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    (∀ b, (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2), IsLine Δ c Q U a ζ b Φ) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (Φ : 𝕄 → AdSCover 2) (H : IsLine Δ c Q U a ζ b Φ),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso A (lineChart h hζ H) ∧ (lineChart h hζ H).source = univ ∧
          ℓ b ⊆ (lineChart h hζ H).target ∧ Disjoint (lineChart h hζ H).target (ℓ (!b))) ∧
    (∀ x ∈ ℓ false, (A.IsSingLinePoint x ∧ A.HasLineType x (.extremeBTZ false)) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧
        C.HasType (.extremeBTZ false)) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        (C.HasType (.extremeBTZ false) ∨ C.HasType (.cuspidal true)) ∧ C.linkType.degree = 0 ∧ C.iPlusL = univ ∧ C.iMinusL = ∅) ∧
    (∀ x ∈ ℓ true, (A.IsSingLinePoint x ∧ A.HasLineType x (.extremeBTZ true)) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ ∧
        C.HasType (.extremeBTZ true)) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        (C.HasType (.extremeBTZ true) ∨ C.HasType (.cuspidal false)) ∧ C.linkType.degree = 0 ∧ C.iMinusL = univ ∧ C.iPlusL = ∅) ∧
    (∀ x ∈ ℓ false ∪ ℓ true, ¬ A.IsRegularInFact x) ∧
    ∀ S : SingularKStructure (-1) (Space c Q U a ζ), (isSlabGlue_line h a hζ).regStr.IsIsoEmbedding S Subtype.val →
      S.sing = ℓ false ∪ ℓ true ∧ A.IsIso S (OpenPartialHomeomorph.refl _) := by
  intro A ℓ
  have hG := isSlabGlue_line h a hζ
  obtain ⟨h1, h2, h3, h4⟩ := hG.singular_of_lines (nonempty_between h) (exists_glueLine h hζ)
  obtain ⟨k1, k2⟩ := lines_spec h hζ a
  have hs : A.sing = ℓ false ∪ ℓ true := str_sing h hζ
  have hp : ∀ {b x}, x ∈ ℓ b → A.IsSingLinePoint x := fun {b x} hx => (h2 x (line_subset b hx)).1
  have hbs : ∀ b, ℓ b ⊆ A.sing := fun b => by
    rw [hs]; cases b
    · exact subset_union_left
    · exact subset_union_right
  have hlt : ∀ {b x}, x ∈ ℓ b → A.HasLineType x (.extremeBTZ b) := fun {b x} hx => by
    obtain ⟨L, _, C, Δ, Φ, H⟩ := exists_isLine h a hζ b
    exact ⟨L, inferInstance, C, Δ, isSingLinePointVia h hζ H hx, by
      rw [GammaLinkCircle.hasType_iff.1 H.type, futureType_toLine]⟩
  refine ⟨⟨⟨hs, k2⟩, k1⟩, ⟨hG.isIsoEmbedding_coe _, hG.isIsoEmbedding_wedge _ fun w => ⟨_, rfl⟩⟩, h1,
    ⟨fun b => ⟨?_, hbs b, fun x hx => hp hx⟩, fun l hl => ?_⟩, h3,
    fun b => ⟨exists_isLine h a hζ b, fun L _ C Δ Φ H => isIso_lineChart h hζ H⟩, fun x hx => ⟨⟨hp hx, hlt hx⟩, ?_, ?_⟩,
    fun x hx => ⟨⟨hp hx, hlt hx⟩, ?_, ?_⟩, fun x hx => no_regular_extension h hζ hx, fun S hS => ?_⟩
  · obtain ⟨e⟩ := (k1 b).2
    have := isConnected_range (continuous_subtype_val.comp e.continuous)
    rwa [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe] at this
  · exact isPreconnected_iff_subset_of_disjoint_closed.1 hl.1.isPreconnected _ _ (k1 false).1 (k1 true).1 (hs ▸ hl.2.1)
      (by rw [k2.inter_eq, inter_empty])
  · obtain ⟨L, _, C, Δ, Φ, H⟩ := exists_isLine h a hζ false
    have hv := (isSingLinePointVia h hζ H hx).linkType_antipode
    exact ⟨L, inferInstance, C.antipode, _, hv.1, GammaLinkCircle.hasType_iff.2 (by
      rw [hv.2.1, GammaLinkCircle.hasType_iff.1 H.type]; rfl)⟩
  · intro L _ C Δ hv
    have hi := GammaLinkCircle.HasType.iPlusL_iMinusL (C := C)
    rcases linkType_eq h hζ hx hv with e | e
    · have e' : C.HasType (.cuspidal true) := GammaLinkCircle.hasType_iff.2 e
      exact ⟨Or.inr e', by rw [e]; rfl, hi.2.2.2.1 e'⟩
    · have e' : C.HasType (.extremeBTZ false) := GammaLinkCircle.hasType_iff.2 e
      exact ⟨Or.inl e', by rw [e]; rfl, hi.2.2.2.2.2.2 e'⟩
  · obtain ⟨L, _, C, Δ, Φ, H⟩ := exists_isLine h a hζ true
    exact ⟨L, inferInstance, C, Δ, isSingLinePointVia h hζ H hx, H.type⟩
  · intro L _ C Δ hv
    have hi := GammaLinkCircle.HasType.iPlusL_iMinusL (C := C)
    rcases linkType_eq h hζ hx hv with e | e
    · have e' : C.HasType (.extremeBTZ true) := GammaLinkCircle.hasType_iff.2 e
      exact ⟨Or.inl e', by rw [e]; rfl, hi.2.2.2.2.1 e'⟩
    · have e' : C.HasType (.cuspidal false) := GammaLinkCircle.hasType_iff.2 e
      exact ⟨Or.inr e', by rw [e]; rfl, hi.2.2.2.2.2.1 e'⟩
  · rw [← lines_eq]; exact h4 S hS

/-- **Instance** (`c̃` of record, `a = 0`, `ζ = 1`). `𝒲` is a singular AdS spacetime. The classes of `c̃(2)`, on `c̃`, and of `c̃(2)⁺`, on `c̃₊`,
are distinct singular points, neither of them regular in fact, the first with a link of type `.extremeBTZ false`, the second with one of type
`.extremeBTZ true`. The point `u` over `(0, 1, 0, 0)` of `P₀` and its image `v = U₁ u ≠ u` on `P₁` have one class, a regular point; the point `w`
of coordinates `(0, 1, 1/2)` is in `W`, and its class is regular and is alone. -/
theorem extremeWedge_instance :
    let A := str isAdsPhotonData_record 0 one_pos
    let F := closure (adsLineWedge adsPhotonGeod adsPhotonPlane 0 (0 + 1))
    let m := mk adsPhotonGeod adsPhotonPlane adsPhotonU 0 1
    IsSingularAdSSpacetime (Space adsPhotonGeod adsPhotonPlane adsPhotonU 0 1) A ∧
    (∃ x y : F, (x : AdSCover 2) = adsPhotonPt 2 ∧ (y : AdSCover 2) = adsNegLift (adsPhotonPt 2) ∧ m x ≠ m y ∧
      (m x ∈ A.sing ∧ ¬ A.IsRegularInFact (m x) ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        A.IsSingLinePointVia (m x) Δ ∧ C.HasType (.extremeBTZ false)) ∧
      m y ∈ A.sing ∧ ¬ A.IsRegularInFact (m y) ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        A.IsSingLinePointVia (m y) Δ ∧ C.HasType (.extremeBTZ true)) ∧
    ∃ u v w : F, (u : AdSCover 2) = photonPoint.pt ∧ (v : AdSCover 2) = adsPhotonU 1 u ∧ (w : AdSCover 2) = adsPhotonLift (0, 1, 1 / 2) ∧
      (u : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧ (v : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧
      (w : AdSCover 2) ∈ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 ∧ u ≠ v ∧ m u = m v ∧ (∀ q, m w = m q ↔ w = q) ∧
      m u ∉ A.sing ∧ m w ∉ A.sing := by
  intro A F m
  have hd := isAdsPhotonData_record
  have hG := isSlabGlue_line hd 0 one_pos
  obtain ⟨⟨⟨hs, hdis⟩, -⟩, -, ⟨hA, -⟩, -, -, -, h1, h2, hn, -⟩ := extremeWedge_singular hd 0 one_pos
  obtain ⟨⟨u, v, eu, ev, hu, hv, huv, huv', -⟩, ⟨w, ew, hw, -, hw'⟩, ⟨x, y, ex, ey, -⟩, -⟩ := photon_glue_instance
  have hx : (x : AdSCover 2) ∈ adsPhotonGeod := by rw [ex]; exact mem_range_self 2
  have hy : (y : AdSCover 2) ∈ adsConjGeod adsPhotonGeod := by rw [ey]; exact mem_image_of_mem _ (mem_range_self 2)
  have hx' : m x ∈ line adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 false := ⟨x, hx, rfl⟩
  have hy' : m y ∈ line adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 true := ⟨y, hy, rfl⟩
  have hns : ∀ q : F, (q : AdSCover 2) ∈ adsBetween adsPhotonGeod → m q ∉ A.sing := fun q hq => by
    rw [hs, ← lines_eq]; exact (hG.cls_mem_reg_iff q).2 hq
  exact ⟨hA, ⟨x, y, ex, ey, fun e => Set.disjoint_left.1 hdis hx' (e ▸ hy'), ⟨hs.symm.subset (Or.inl hx'), hn _ (Or.inl hx'), (h1 _ hx').2.1⟩,
    hs.symm.subset (Or.inr hy'), hn _ (Or.inr hy'), (h2 _ hy').2.1⟩, u, v, w, eu, ev, ew, hu, hv, hw, huv, huv', hw', hns u hu.2,
    hns w (adsLineWedge_subset_between _ _ _ _ hw)⟩

end ExtremeWedge

end GX
