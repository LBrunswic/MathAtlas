import GX.BBS.AdSPhotonData
import GX.BBS.AdSTachyonLine
import GX.BBS.HSCheminsing
import GX.BBS.PositiveEvery

/-!
# The signs of the two light-like singular lines (BBS § 3.7): for every light-like geodesic `c` of `ũAdS₃`, the links at `c` and at `c₊` of the wedge `W` removed and glued by `U_{a₂ − a₁}` are both light-like of degree 2, both positive in the gluing-map convention and both negative in the literal one

Target `T-bbs-ads-photon-lines` (`roadmap/roadmap.toml`, kind `research`, no ledger label; route
`papers/bbs/NOTES-3+1.md` N65 § 7, N66 § 7; DEC-232, DEC-250 (a)–(b), DEC-273 (a)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1423–1429, and l.917–921 for « positive ». No label is marked. 0 `sorry`,
standard axioms only.

> Glue the boundaries $P_1$ and $P_2$ of the component $D$ of $\uAdS_3 \setminus (P_1 \cup P_2)$ containing the
> future of $c$ by an isometry of $\uAdS_3$ fixing every point in $c$ (and in $c_+$): the resulting space is a
> singular AdS-spacetime, containing two singular lines, abusely denoted by $c$, $c_+$. As in the case of
> tachyons, we can see that these singular lines have degree $2$, but they are light-like instead of space-like. The
> line $c$ is called \textit{positive,} and $c_+$ is \textit{negative.} (l.1425–1429)
>
> Similarly, parabolic $(\Gamma_p, \ell(p))$-circles have even degree, and the dichotomy past/future among parabolic
> $(\Gamma_p, \ell(p))$-circles of degree $\geq 2$ splits into two subcases: the positive case for which the
> parabolic element $g$ satisfies $gx \geq x$ on $\tilde{L}_p$, and the negative case satisfying the reverse
> inequality [...] (l.918–921)

## Main declarations

`c̃ = GX.adsPhotonGeod`, `Q_a`, `U_s`, `P_a`, `W`, `D` as in `GX.BBS.AdSPhotonData`. `p = [(1; 1, 0)]` (`GX.adsPhotonRay`), a
light-like point of `HS²` (`GX.adsPhotonRay_mem`); `n(u) = u_t − u₁` (`GX.adsVecN`); `Ξ = kStraight (−1)` the cone map at
`p₀ = (1; 0)`. One construction with a sign `η`: `η = 1` is the line `c̃`, `η = −1` the line `c̃₊` (`GX.adsPhotonEdge`).

* **Directions at `p`.** `GX.adsSlopeDir η a` is the direction of `η (1; 0, a)`, that is, of the vectors with `η n > 0` and
  `u₂ = a n` (`GX.dirOf_eq_adsSlopeDir_iff`). `A_s` moves slope `a` to slope `a + s` (`GX.adsPhotonP_smul_adsSlopeDir`). For
  `θ` oriented these directions have lifts through `linkCover` which are strictly **decreasing** in `a`, for both `η`
  (**`GX.exists_strictAnti_lift_adsSlopeDir`**). So the arc of the slopes `[a₁, a₂]` is an `[a, b]`, `b < a + 1`, with `a` over
  `a₂` and `b` over `a₁` at both lines, and `A_{a₂ − a₁}` sends the direction of `b` to that of `a` and fixes none of the
  directions of `[a, b]` (**`GX.exists_slope_arc`**).
* **The chart along each line**, `GX.adsConeLift η : ℝ^{1,2} → ũAdS₃`, over `η Ξ` (`GX.BBS.AdSTachyonLine`). The chart at `c̃₊` is
  the chart at `c̃` followed by the lift `(θ, y) ↦ (θ + π, −y)` of `−1` (`GX.adsConeLift_neg_one`). In it the line is the axis
  `ℝ p` (`GX.adsConeLift_mem_edge_iff`), the other line is absent (`GX.adsConeLift_notMem_other`),
  `I⁺(c̃) ∩ I⁻(c̃₊)` is `{η n > 0}` (**`GX.adsConeLift_mem_between_iff`**), `P_a` is the set of the vectors of direction
  `GX.adsSlopeDir η a` (`GX.adsConeLift_mem_leaf_iff`), `W` that of the slopes in `]a₁, a₂[` (`GX.adsConeLift_mem_wedge_iff`), and
  `U_s` is the linear map `A_s` (**`GX.adsPhotonU_adsConeLift`**).
* **The link of `W` at a line `ℓ`**, `ℓ = c` or `ℓ = c₊`: **`GX.GammaLinkCircle.IsPhotonLineLink`**. `C` is a circle at a light-like
  future point `C.pt`, and a chart `Φ : ℝ^{1,2} → ũAdS₃`, an open embedding over `g ∘ Ξ` with `g ∈ G₋₁`, whose image contains
  `ℓ`, has `ℓ` as its axis `ℝ C.pt`; `C` is the link of the wedge `[a, b]` (`GX.GammaLinkCircle.IsWedgeLink`) for which
  `]a, b[` is the set of the directions of `W`, the ends are the directions of `P_{a₁}` and `P_{a₂}`, in one order or the other,
  the directions off `[a, b]` are those of `D`, and the gluing element is, in the chart, the `U_s` that carries one face to
  the other. An isometry carries links to links (`GX.GammaLinkCircle.IsPhotonLineLink.image`).
* **They exist.** At `c̃` and `c̃₊`, for every `a₁ < a₂` and every `θ` oriented at `p`
  (**`GX.exists_isPhotonLineLink_record`**, `GX.exists_isPhotonLineLink_two`); at `c` and `c₊` for every light-like geodesic
  `c`, for some data of `c` (**`GX.IsAdsLightlikeGeod.exists_links`**).
* **The signs.** **`GX.GammaLinkCircle.IsPhotonLineLink.signs`**: for all data of `c` (`GX.IsAdsPhotonData`), all `a₁ < a₂` and
  every link `C` of `W` at a line `ℓ`, `C` has type `.lightlike true false 2`, so degree `2`; it is `IsPositiveGlue`
  (convention of record) and not `IsPositive` (literal convention); the antipodal circle, which is the link read from the
  other direction of the line, has the same two signs. The gluing element fixes no direction of the wedge, since `U_s`,
  `s = ±(a₂ − a₁)`, carries each `P_x`, `x ∈ [a₁, a₂]`, to another leaf (`….exists_wedge`); the sign then comes from
  `GX.GammaLinkCircle.IsWedgeLink.lightlike`.
* **The printed pair.** **`GX.adsPhoton_printed_pair`**: for every link `C` at `c` and `Cp` at `c₊`, of « `C` is positive » and
  « `Cp` is negative » exactly one holds in each convention: the first in the convention of record, the second in the
  literal one.
* **In the names of the paper**: **`GX.adsPhoton_lines_signs`**, for every light-like `c` and every two distinct time-like planes
  through it. **Instances**: `GX.adsPhoton_lines_instance` (`a₁ = 0`, `a₂ = 1`, both lines, with a point on `P₀`, on `P₁`, in `W`
  and in `D`); the hypotheses of `adsPhoton_lines_signs` hold at `c̃` with `Q₀` and `Q₁` (`GX.adsPhoton_lines_signs_hyps`).

## Which « holonomy »

As in `GX.BBS.AdSTachyonLine`: `GX.GammaLinkCircle.IsLiftedDev` has `D (s + 1) = f (D s)`, `f = δ² g`; l.919 is read on `g` by
`GX.GammaLinkCircle.IsPositive`, and on `g⁻¹`, the gluing map, by `GX.GammaLinkCircle.IsPositiveGlue` (DEC-232). The choice between the
two is OQ-179, for the author; nothing here takes a side. « Negative » is `GX.GammaLinkCircle.IsLightlikeNegative` (`g x ≤ x`) in the
literal convention and `GX.GammaLinkCircle.IsLightlikeNegativeGlue` (`g⁻¹ x ≤ x`) in that of record.

Argued, not formalized: the printed pair comes out if the one isometry `P₁ → P₂` is taken at both lines, `c` and `c₊` being
directed by one vector `v`, so that `c₊` is directed to the past. That is the gluing map at one line and its inverse at the
other, and the result changes when `c₊` is directed to the future. The sign of l.919–921 does not depend on the direction of
the line (the last clause of `GX.GammaLinkCircle.IsPhotonLineLink.signs`).

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| « a light-like geodesic `c` in `ũAdS₃` » (l.1409) | ✓ every one (`IsAdsLightlikeGeod`) |
| `c₊` (l.1412, l.1420) | ⚠ reading: `adsConjGeod c`, as in `GX.BBS.AdSPhotonData`, SCOPE (a) there |
| « two disjoint time-like totally geodesic annuli `P₁`, `P₂` » (l.1412–1413) | ✓ `P_{a₁}`, `P_{a₂}` for any two distinct time-like planes through `c`; named so that `a₁ < a₂` |
| « the component `D` … containing the future of `c` » (l.1425–1426) | ⚠ reading: `D` is the component other than `W ⊆ I⁺(c) ∩ I⁻(c₊)`; no component contains `I⁺(c)` (`GX.IsAdsPhotonData.future_not_subset`) |
| « an isometry of `ũAdS₃` fixing every point in `c` (and in `c₊`) » (l.1426) | ⚠ reading: the `U_s` carrying `P₁` to `P₂`, a lift of an element of `kGroup (−1) 2`; the orientation-reversing one is not considered, and gives the same identification of `P₁` with `P₂` (argued), SCOPE (b) |
| « the resulting space », its « singular lines » (l.1426–1427) | ⚠ weakened: the links of the wedge of `W`, SCOPE (a) |
| « these singular lines have degree `2` » (l.1428) | ✓ for these links |
| « positive », « negative » (l.917–921) | ✓ both conventions, side by side |
| the roadmap: « instance `a₁ = 0`, `a₂ = 1` » | ✓ |

## SCOPE (disclosed)

* **(a) The glued spacetime is not built here.** It is in `GX.BBS.AdSPhotonSpace`, `GX.BBS.AdSPhotonChart` and `GX.BBS.AdSPhotonSingular`,
  where every link of a point of the two lines has these signs (`GX.signs_adsPhotonLine`). « The link of the line `c` in the glued spacetime » needs: the quotient of
  `closure D` by `P₁ ∼ P₂` through `U_{a₂ − a₁}`; for a circle `C` as here, a homeomorphism of the suspension `e(𝔢(L))` onto an open
  neighbourhood of the image of the line, induced by `Φ` on the vectors whose direction is off `]a, b[`, and its reading across the
  glued face; the singular AdS structure on the quotient. The quotient, with its
  AdS structure off the two lines, is in `GX.BBS.AdSPhotonSpace`; the homeomorphism is
  `GX.adsPhoton_lineChart`, and the structure `GX.adsPhotonSpaceStructure`. For the space-like lines these are
  `GX.BBS.AdSTachyonSpace`, `GX.GammaLinkCircle.DevData.IsTachyonLine.lineHomeo` with its two readings, and
  `GX.BBS.AdSTachyonSingular`. Here the type and the signs are those of the link of the surgery (DEC-250 (a)).
* **(b) The gluing map** is in the group: the isometry over an orientation-reversing map that exchanges `P₁` and `P₂` and
  fixes `c` pointwise (SCOPE (c) of `GX.BBS.AdSPhotonData`) is not considered. Argued, not formalized: this loses nothing.
  At `c̃` such an isometry keeps `x₀` and `n = t − y₁`, which determine a point of `P_{a₂}`; so on `P_{a₁}` it is
  `U_{a₂ − a₁}`, and `P₁` is identified with `P₂` in the same way.
* **(c) The parameter.** `IsAdsLightlikeGeod.exists_links` gives the links for one choice of data `(Q, U)` of `c`; `signs` holds for
  every choice, whichever of `P_{a₁}`, `P_{a₂}` comes first. That the links exist for every choice of data is in
  `GX.BBS.AdSPhotonChart` (`GX.IsAdsPhotonData.exists_isPhotonLineLink`);
  that they exist for every two distinct time-like planes through `c` is here (`GX.adsPhoton_lines_signs`).
* **(d)** `HasType (.lightlike true false 2)` is the type in the literal convention, `true` for « future »: `C.pt` is the future
  direction of the line, at `c` and at `c₊` (`….pt_mem`; and, argued, `….covers`: the elements of `G₋₁` preserve the time
  orientation).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsCoveringMap.existsUnique_continuousMap_lifts`, `IsCoveringMap.eq_of_comp_eq`.
-/

noncomputable section

open Set Filter Topology Real Module

namespace GX

open AdSCover HSCheminsing

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The light-like point `p = [(1; 1, 0)]` of `HS²` and the directions of the half-planes `P_a` -/

/-- **The light-like point `p = [(1; 1, 0)]` of `HS²`**, the direction `v = e₀ + e₁` of `c̃` at `p₀`. -/
def adsPhotonRay : HS 2 :=
  ⟨mink3 1 1 0, mem_sphere_zero_iff_norm.2 (by
    simp [mink3, Prod.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two])⟩

local notation "pᵥ" => adsPhotonRay

theorem coe_adsPhotonRay : (pᵥ : 𝕄) = mink3 1 1 0 := rfl

theorem adsPhotonRay_mem : pᵥ ∈ HS.piece 2 .bdPlus := by
  refine ⟨?_, ?_⟩
  · show Causal.Flat.minkQ (mink3 1 1 0) = 0
    rw [minkQ_coords]; simp
  · show 0 < (mink3 1 1 0).1
    simp

/-- `n(u) = u_t − u₁`. -/
def adsVecN (u : 𝕄) : ℝ := u.1 - u.2 0

theorem tpMk_adsPhotonRay_eq_zero_iff {u : 𝕄} :
    tpMk pᵥ u = 0 ↔ adsVecN u = 0 ∧ u.2 1 = 0 := by
  rw [tpMk_eq_zero_iff]
  constructor
  · rintro ⟨c, rfl⟩
    simp [adsVecN, coe_adsPhotonRay]
  · rintro ⟨h1, h2⟩
    refine ⟨u.1, mink3_ext ?_ ?_ ?_⟩
    · simp [coe_adsPhotonRay]
    · simp only [coe_adsPhotonRay, Prod.smul_snd, PiLp.smul_apply, mink3_snd_zero, smul_eq_mul, mul_one]
      exact (sub_eq_zero.1 h1).symm
    · simp [coe_adsPhotonRay, h2]

/-- The vector `η (1; 0, a)`: `n = η`, `y₂ = a n`. -/
def adsSlopeVec (η a : ℝ) : 𝕄 := mink3 η 0 (η * a)

theorem adsVecN_adsSlopeVec (η a : ℝ) : adsVecN (adsSlopeVec η a) = η := by
  simp [adsVecN, adsSlopeVec]

/-- **The direction at `p` of the half-plane `{y₂ = a n, η n > 0}`.** -/
def adsSlopeDir (η a : ℝ) : Link pᵥ := dirOf pᵥ (adsSlopeVec η a)

/-- The element `A_s` of `Γ_p`. -/
def adsPhotonP (s : ℝ) : GammaP pᵥ := ⟨adsPhotonLor s, by
  show (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 1 0) = mink3 1 1 0
  rw [adsPhotonLor_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp⟩

section Slope

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

include hη in
theorem tpMk_adsSlopeVec_ne (a : ℝ) : tpMk pᵥ (adsSlopeVec η a) ≠ 0 := fun h => by
  have := (tpMk_adsPhotonRay_eq_zero_iff.1 h).1
  rw [adsVecN_adsSlopeVec] at this
  rcases hη with rfl | rfl <;> norm_num at this

include hη in
/-- The direction of `u` is that of slope `a` on the side `η` iff `η n(u) > 0` and `u₂ = a n(u)`. -/
theorem dirOf_eq_adsSlopeDir_iff {u : 𝕄} (hu : tpMk pᵥ u ≠ 0) (a : ℝ) :
    dirOf pᵥ u = adsSlopeDir η a ↔ 0 < η * adsVecN u ∧ u.2 1 = a * adsVecN u := by
  have hs := adsBTZ_sign_mul_self hη
  have hv := tpMk_adsSlopeVec_ne hη a
  constructor
  · intro h
    obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq pᵥ hu hv h
    have e0 : adsVecN u = k * η := by
      rw [e]; simp [adsVecN, adsSlopeVec, coe_adsPhotonRay]
    have e2 : u.2 1 = k * (η * a) := by
      rw [e]; simp [adsSlopeVec, coe_adsPhotonRay]
    refine ⟨?_, by rw [e0, e2]; ring⟩
    rw [e0]; linear_combination hk - k * hs
  · rintro ⟨h0, h2⟩
    rw [adsSlopeDir, ← dirOf_smul_of_pos pᵥ hv h0]
    refine dirOf_congr pᵥ ((tpMk_eq_tpMk_iff pᵥ).2 ⟨u.2 0, mink3_ext ?_ ?_ ?_⟩)
    · simp [adsSlopeVec, coe_adsPhotonRay, adsVecN] ; linear_combination (-(u.1 - u.2 0)) * hs
    · simp [adsSlopeVec, coe_adsPhotonRay]
    · simp [adsSlopeVec, coe_adsPhotonRay]
      linear_combination h2 - (a * adsVecN u) * hs

include hη in
theorem adsSlopeDir_injective : Function.Injective (adsSlopeDir η) := fun a a' h => by
  have := ((dirOf_eq_adsSlopeDir_iff hη (tpMk_adsSlopeVec_ne hη a) a').1 h).2
  rw [adsVecN_adsSlopeVec] at this
  have h1 : η * a = η * a' := by
    have e : (adsSlopeVec η a).2 1 = η * a := by simp [adsSlopeVec]
    rw [← e, this]; ring
  rcases hη with rfl | rfl <;> linarith

include hη in
theorem adsSlopeDir_ne_neg (a a' : ℝ) : adsSlopeDir η a ≠ -adsSlopeDir η a' := fun h => by
  have h1 : -adsSlopeDir η a' = dirOf pᵥ (-adsSlopeVec η a') := by
    refine (dirOf_eq pᵥ ?_).symm.trans (dirOf_smul_of_pos pᵥ (w := -adsSlopeVec η a') ?_
      (inv_pos.2 (norm_pos_iff.2 (tpMk_adsSlopeVec_ne hη a'))))
    · rw [coe_neg_sphere, adsSlopeDir, coe_dirOf pᵥ (tpMk_adsSlopeVec_ne hη a')]
      show (ℝ ∙ (pᵥ : 𝕄)).mkQ _ = -(_ • (ℝ ∙ (pᵥ : 𝕄)).mkQ _)
      rw [map_smul, map_neg, smul_neg]
    · show (ℝ ∙ (pᵥ : 𝕄)).mkQ _ ≠ 0
      rw [map_neg]; exact neg_ne_zero.2 (tpMk_adsSlopeVec_ne hη a')
  have h2 : tpMk pᵥ (-adsSlopeVec η a') ≠ 0 := by
    show (ℝ ∙ (pᵥ : 𝕄)).mkQ _ ≠ 0
    rw [map_neg]; exact neg_ne_zero.2 (tpMk_adsSlopeVec_ne hη a')
  have h3 := ((dirOf_eq_adsSlopeDir_iff hη h2 a).1 (h1.symm.trans h.symm)).1
  have h4 : adsVecN (-adsSlopeVec η a') = -η := by simp [adsVecN, adsSlopeVec]
  rw [h4] at h3
  have := adsBTZ_sign_mul_self hη
  linarith

include hη in
theorem continuous_adsSlopeDir : Continuous (adsSlopeDir η) := by
  refine (continuousOn_dirOf pᵥ).comp_continuous ?_ fun a => tpMk_adsSlopeVec_ne hη a
  exact continuous_mink3 continuous_const continuous_const (by fun_prop)

theorem adsPhotonLor_adsSlopeVec (η s a : ℝ) :
    ∃ c : ℝ, (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) (adsSlopeVec η a) =
      adsSlopeVec η (a + s) + c • (pᵥ : 𝕄) := by
  refine ⟨s * (η * a) + s ^ 2 / 2 * η, ?_⟩
  rw [adsPhotonLor_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp [adsSlopeVec, coe_adsPhotonRay] <;> ring

include hη in
/-- **`A_s` moves the direction of slope `a` to that of slope `a + s`**, for `η = 1` and `η = −1`. -/
theorem adsPhotonP_smul_adsSlopeDir (s a : ℝ) :
    adsPhotonP s • adsSlopeDir η a = adsSlopeDir η (a + s) := by
  rw [adsSlopeDir, ← dirOf_gammaP pᵥ (adsPhotonP s) (tpMk_adsSlopeVec_ne hη a)]
  exact dirOf_congr pᵥ ((tpMk_eq_tpMk_iff pᵥ).2 (adsPhotonLor_adsSlopeVec η s a))

include hη in
/-- **The sense of the slope on the oriented circle of directions at `p`**: for `θ` oriented, the
directions of slope `a` on the side `η` have lifts `T a` through `linkCover`, `T` continuous and **strictly
decreasing**, of total variation at most `1`, for `η = 1` and for `η = −1` alike. -/
theorem exists_strictAnti_lift_adsSlopeDir {θ : TpHS pᵥ ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent pᵥ θ) :
    ∃ T : ℝ → ℝ, Continuous T ∧ StrictAnti T ∧ (∀ a, linkCover pᵥ θ (T a) = adsSlopeDir η a) ∧
      ∀ a a', T a < T a' + 1 := by
  obtain ⟨e₀, he₀⟩ := linkCover_surjective pᵥ θ (adsSlopeDir η 0)
  obtain ⟨T, ⟨-, hT⟩, -⟩ := (isCoveringMap_linkCover pᵥ θ).existsUnique_continuousMap_lifts
    ⟨adsSlopeDir η, continuous_adsSlopeDir hη⟩ 0 e₀ he₀
  have hT : ∀ a, linkCover pᵥ θ (T a) = adsSlopeDir η a := fun a => congrFun hT a
  have hTc := T.continuous
  have hinj : Function.Injective T := fun a a' h => adsSlopeDir_injective hη (by rw [← hT, ← hT, h])
  have hlt : ∀ a a', T a < T a' + 1 := by
    intro a a'
    by_contra hcon
    rw [not_lt] at hcon
    have hc : Continuous fun x => T x - T a' := hTc.sub continuous_const
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := a') (b := a) hc.continuousOn
      (show (1 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc.2 (Or.inl ⟨by simp, by linarith⟩))
    refine adsSlopeDir_ne_neg hη x a' ?_
    rw [← hT, ← hT, ← linkCover_add_one, show T a' + 1 = T x by simp only at hx; linarith]
  refine ⟨T, hTc, ?_, hT, hlt⟩
  have hv : ∀ a, ∃ k : ℝ, 0 < k ∧ tpMk pᵥ (k • adsSlopeVec η a) =
      ((adsSlopeDir η a : Link pᵥ) : TpHS pᵥ) := fun a => by
    have h0 := tpMk_adsSlopeVec_ne hη a
    refine ⟨‖tpMk pᵥ (adsSlopeVec η a)‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), ?_⟩
    rw [adsSlopeDir, coe_dirOf pᵥ h0]; exact Submodule.Quotient.mk_smul _ _ _
  have key : ∀ a a', T a < T a' → a' < a := by
    intro a a' h
    obtain ⟨k, hk, e⟩ := hv a
    obtain ⟨k', hk', e'⟩ := hv a'
    have hpos := CutGlue.vol3_linkCover_pos hθ h (hlt a' a) (e.trans (congrArg _ (hT a).symm))
      (e'.trans (congrArg _ (hT a').symm))
    have e3 : vol3 pᵥ (k • adsSlopeVec η a) (k' • adsSlopeVec η a') = (k * k') * (a - a') := by
      rw [vol3_eq]
      simp [adsSlopeVec, coe_adsPhotonRay]
      linear_combination (k * k' * (a - a')) * adsBTZ_sign_mul_self hη
    rw [e3] at hpos
    linarith [(mul_pos_iff_of_pos_left (mul_pos hk hk')).1 hpos]
  intro a a' h
  rcases lt_trichotomy (T a) (T a') with h1 | h1 | h1
  · exact absurd (key _ _ h1) (not_lt.2 h.le)
  · exact absurd (hinj h1) h.ne
  · exact h1

include hη in
/-- **The arc of the slopes in `[a₁, a₂]`**: for `θ` oriented there are `a < b < a + 1` with `a` over the slope
`a₂` and `b` over the slope `a₁`, **in this order for `η = 1` and `η = −1`**; the directions over `[a, b]` and over
`]a, b[` are those of slope in `[a₁, a₂]` and in `]a₁, a₂[`; `A_{a₂ − a₁}` sends the direction of `b` to that of `a`
and fixes none of the directions of `[a, b]`. -/
theorem exists_slope_arc {θ : TpHS pᵥ ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent pᵥ θ) {a₁ a₂ : ℝ}
    (h12 : a₁ < a₂) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ linkCover pᵥ θ a = adsSlopeDir η a₂ ∧
      linkCover pᵥ θ b = adsSlopeDir η a₁ ∧
      linkCover pᵥ θ '' Icc a b = adsSlopeDir η '' Icc a₁ a₂ ∧
      linkCover pᵥ θ '' Ioo a b = adsSlopeDir η '' Ioo a₁ a₂ ∧
      adsPhotonP (a₂ - a₁) • linkCover pᵥ θ b = linkCover pᵥ θ a ∧
      ∀ t ∈ Icc a b, adsPhotonP (a₂ - a₁) • linkCover pᵥ θ t ≠ linkCover pᵥ θ t := by
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictAnti_lift_adsSlopeDir hη hθ
  have h1 : linkCover pᵥ θ '' Icc (T a₂) (T a₁) = adsSlopeDir η '' Icc a₁ a₂ := by
    ext σ; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Icc' h12.le hTc.continuousOn ht
      exact ⟨x, hx, (hd x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨hT.antitone hx.2, hT.antitone hx.1⟩, hd x⟩
  refine ⟨T a₂, T a₁, hT h12, hlt _ _, hd _, hd _, h1, ?_, ?_, ?_⟩
  · ext σ; constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo' h12.le hTc.continuousOn ht
      exact ⟨x, hx, (hd x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨hT hx.2, hT hx.1⟩, hd x⟩
  · rw [hd, hd, adsPhotonP_smul_adsSlopeDir hη, add_sub_cancel]
  · intro t ht e
    obtain ⟨x, -, hx⟩ := h1.subset (mem_image_of_mem _ ht)
    rw [← hx, adsPhotonP_smul_adsSlopeDir hη] at e
    have := adsSlopeDir_injective hη e
    linarith

end Slope

/-! ## 2. The cone chart of `ũAdS₃` along `c̃` (`η = 1`) and along `c̃₊` (`η = −1`) -/

section Chart

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

/-- `c̃` for `η = 1`, `c̃₊` for `η = −1`. -/
def adsPhotonEdge (η : ℝ) : Set (AdSCover 2) :=
  if η = 1 then adsPhotonGeod else adsConjGeod adsPhotonGeod

theorem adsPhotonEdge_one : adsPhotonEdge 1 = adsPhotonGeod := if_pos rfl

theorem adsPhotonEdge_neg_one : adsPhotonEdge (-1) = adsConjGeod adsPhotonGeod :=
  if_neg (by norm_num)

/-- **The chart at `c̃₊` is the chart at `c̃` followed by the lift `ν` of `−1`.** -/
theorem adsConeLift_neg_one (u : 𝕄) : adsConeLift (-1) u = adsNegLift (adsConeLift 1 u) := by
  refine ext_iff'.2 ⟨?_, ?_⟩
  · simp only [adsConeLift, adsNegLift, angle_mk, Real.arccos_neg_one, Real.arccos_one]; ring
  · simp [adsConeLift, adsNegLift]

include hη in
theorem adsPhotonN_adsConeLift (u : 𝕄) : adsPhotonN (adsConeLift η u) =
    kStrM (-1 * Causal.Flat.minkQ u) * (η * adsVecN u) := by
  have h : (adsConeLift η u).space = (adsCoverMap (adsConeLift η u)).2.2 := rfl
  rw [adsPhotonN, h, adsCoverMap_adsConeLift hη]
  simp [kStraight, adsVecN]; ring

include hη in
theorem adsConeLift_space_one (u : 𝕄) : (adsConeLift η u).space 1 =
    kStrM (-1 * Causal.Flat.minkQ u) * (η * u.2 1) := by
  have h : (adsConeLift η u).space = (adsCoverMap (adsConeLift η u)).2.2 := rfl
  rw [h, adsCoverMap_adsConeLift hη]
  simp [kStraight]; ring

include hη in
/-- On the sheet of the line, `n > 0` only between `c̃` and `c̃₊`. -/
theorem mem_adsBetween_of_sheet {w : AdSCover 2} (hw : w ∈ adsConeSheet η) (hn : 0 < adsPhotonN w) :
    w ∈ adsBetween adsPhotonGeod := by
  have hr := adsRad_pos w.space
  have hr2 : adsRad w.space ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
    rw [adsRad_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; ring
  have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  have hcs : (adsCoverMap w).1 ^ 2 + (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
    rw [hx, ht, ← hr2]; linear_combination adsRad w.space ^ 2 * Real.sin_sq_add_cos_sq w.angle
  obtain ⟨h1, h2⟩ := abs_lt.1 hw.1
  have h3 := hw.2
  have hπ := Real.pi_pos
  -- `t < 0` and `η x₀ < 0` are impossible
  have key : ¬ ((adsCoverMap w).2.1 < 0 ∧ η * (adsCoverMap w).1 < 0) := by
    rintro ⟨k1, k2⟩
    have k3 : w.space 0 < (adsCoverMap w).2.1 := sub_pos.1 hn
    have k4 : (η * (adsCoverMap w).1) ^ 2 = (adsCoverMap w).1 ^ 2 := by
      rcases hη with rfl | rfl <;> ring
    nlinarith [sq_nonneg (w.space 1)]
  refine (adsPhotonN_pos_iff ?_ ?_).1 hn
  · by_contra hcon
    rw [not_le] at hcon
    rcases hη with rfl | rfl
    · rw [Real.arccos_one] at h1 h2
      refine key ⟨?_, ?_⟩
      · rw [ht]; exact mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · rw [hx, one_mul]
        refine mul_neg_of_pos_of_neg hr ?_
        rw [← Real.cos_neg]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    · rw [Real.arccos_neg_one] at h1 h2; linarith
  · by_contra hcon
    rw [not_le] at hcon
    rcases hη with rfl | rfl
    · rw [Real.arccos_one] at h1 h2; linarith
    · rw [Real.arccos_neg_one] at h1 h2
      refine key ⟨?_, ?_⟩
      · rw [ht, ← Real.sin_sub_two_pi]
        exact mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
      · rw [hx, ← Real.cos_sub_two_pi]
        have := mul_pos hr (Real.cos_pos_of_mem_Ioo (x := w.angle - 2 * π) ⟨by linarith, by linarith⟩)
        linarith

include hη in
/-- **The slab between `c̃` and `c̃₊` in the chart**: `η n(u) > 0`. In the coordinates at `p`, the future side of
`c̃` and the past side of `c̃₊`. -/
theorem adsConeLift_mem_between_iff (u : 𝕄) :
    adsConeLift η u ∈ adsBetween adsPhotonGeod ↔ 0 < η * adsVecN u := by
  have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
  constructor
  · intro h
    have := adsPhotonN_pos h
    rw [adsPhotonN_adsConeLift hη] at this
    exact (mul_pos_iff_of_pos_left hM).1 this
  · intro h
    refine mem_adsBetween_of_sheet hη (adsConeLift_mem hη u) ?_
    rw [adsPhotonN_adsConeLift hη]; exact mul_pos hM h

include hη in
/-- **`P_a` in the chart**: the point is in `P_a` iff the direction of `u` is that of slope `a` on the side
`η`. -/
theorem adsConeLift_mem_leaf_iff (a : ℝ) (u : 𝕄) :
    adsConeLift η u ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane a) ↔
      tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u = adsSlopeDir η a := by
  have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have h1 : ∀ h : 0 < η * adsVecN u, tpMk pᵥ u ≠ 0 := fun h h' => by
    rw [(tpMk_adsPhotonRay_eq_zero_iff.1 h').1, mul_zero] at h; exact lt_irrefl _ h
  have h2 : ∀ h : 0 < η * adsVecN u, adsPhotonSlope (adsConeLift η u) = u.2 1 / adsVecN u := fun h => by
    have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    rw [adsPhotonSlope, adsPhotonN_adsConeLift hη, adsConeLift_space_one hη,
      mul_div_mul_left _ _ hM.ne', mul_div_mul_left _ _ hη0]
  rw [mem_adsLineLeaf_photon, adsConeLift_mem_between_iff hη]
  constructor
  · rintro ⟨h, e⟩
    have hn : adsVecN u ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
    refine ⟨h1 h, (dirOf_eq_adsSlopeDir_iff hη (h1 h) a).2 ⟨h, ?_⟩⟩
    rw [h2 h, div_eq_iff hn] at e; exact e
  · rintro ⟨h, e⟩
    obtain ⟨h3, h4⟩ := (dirOf_eq_adsSlopeDir_iff hη h a).1 e
    have hn : adsVecN u ≠ 0 := fun h0 => by rw [h0, mul_zero] at h3; exact lt_irrefl _ h3
    exact ⟨h3, by rw [h2 h3, div_eq_iff hn]; exact h4⟩

include hη in
/-- **`W` in the chart**: the directions of slope in `]a₁, a₂[` on the side `η`. -/
theorem adsConeLift_mem_wedge_iff (a₁ a₂ : ℝ) (u : 𝕄) :
    adsConeLift η u ∈ adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ ↔
      tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u ∈ adsSlopeDir η '' Ioo a₁ a₂ := by
  simp only [adsLineWedge, mem_iUnion, exists_prop, adsConeLift_mem_leaf_iff hη, mem_image]
  exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1, a, ha, h2.symm⟩, fun ⟨h1, a, ha, h2⟩ => ⟨a, ha, h1, h2.symm⟩⟩

include hη in
/-- The point of abscissa `s` of the line. -/
theorem adsConeLift_smul_ray (s : ℝ) :
    adsConeLift η (s • (pᵥ : 𝕄)) = if η = 1 then adsPhotonPt s else adsNegLift (adsPhotonPt s) := by
  have hk : kStraight (-1) (s • (pᵥ : 𝕄)) = kBase 2 + s • adsPhotonDir := by
    have hQ : -1 * Causal.Flat.minkQ (s • (pᵥ : 𝕄)) = 0 := by
      rw [Causal.Flat.minkQ_smul, show Causal.Flat.minkQ (pᵥ : 𝕄) = 0 from adsPhotonRay_mem.1]; ring
    rw [kStraight, hQ, kStrX_of_nonpos le_rfl, kStrM_of_nonpos le_rfl]
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, coe_adsPhotonRay, eSp]
  have h1 : adsConeLift 1 (s • (pᵥ : 𝕄)) = adsPhotonPt s := by
    refine adsCoverMap_injOn_sheet 1 (adsConeLift_mem (Or.inl rfl) _) ⟨?_, ?_⟩ ?_
    · simp only [adsPhotonPt, angle_mk, Real.arccos_one, sub_zero]
      exact abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan s, Real.pi_pos],
        by linarith [Real.arctan_lt_pi_div_two s, Real.pi_pos]⟩
    · rw [adsCoverMap_adsPhotonPt]; simp [kBase, adsPhotonDir]
    · rw [adsCoverMap_adsConeLift (Or.inl rfl), hk, adsCoverMap_adsPhotonPt, one_smul]
  rcases hη with rfl | rfl
  · rw [if_pos rfl, h1]
  · rw [if_neg (by norm_num), adsConeLift_neg_one, h1]

include hη in
theorem adsPhotonEdge_eq : adsPhotonEdge η = range fun s : ℝ => adsConeLift η (s • (pᵥ : 𝕄)) := by
  rcases hη with rfl | rfl
  · simp only [adsConeLift_smul_ray (Or.inl rfl), if_true, adsPhotonEdge]; rfl
  · simp only [adsConeLift_smul_ray (Or.inr rfl), adsPhotonEdge, if_neg (show ¬ (-1 : ℝ) = 1 by norm_num)]
    rw [adsConjGeod, adsPhotonGeod, ← range_comp]; rfl

include hη in
/-- **The line in the chart**: the multiples of `p`. The whole line is in the image of the chart. -/
theorem adsConeLift_mem_edge_iff (u : 𝕄) : adsConeLift η u ∈ adsPhotonEdge η ↔ tpMk pᵥ u = 0 := by
  rw [adsPhotonEdge_eq hη, tpMk_eq_zero_iff]
  constructor
  · rintro ⟨s, h⟩; exact ⟨s, (adsConeLift_injective hη h).symm⟩
  · rintro ⟨s, rfl⟩; exact ⟨s, rfl⟩

include hη in
/-- The other line does not meet the image of the chart. -/
theorem adsConeLift_notMem_other (u : 𝕄) : adsConeLift η u ∉ adsPhotonEdge (-η) := by
  have h0 := (adsConeLift_mem hη u).2
  rcases hη with rfl | rfl
  · rw [adsPhotonEdge_neg_one]
    rintro ⟨_, ⟨s, rfl⟩, h⟩
    have h1 := congrArg Prod.fst (adsCover_adsNegLift (adsPhotonPt s))
    rw [h, coe_adsCover, coe_adsCover, adsCoverMap_adsPhotonPt] at h1
    simp [kBase, adsPhotonDir] at h1
    rw [h1] at h0; norm_num at h0
  · rw [neg_neg, adsPhotonEdge_one]
    rintro ⟨s, h⟩
    rw [← h, adsCoverMap_adsPhotonPt] at h0
    simp [kBase, adsPhotonDir] at h0

include hη in
theorem adsConeLift_mem_edges_iff (u : 𝕄) :
    adsConeLift η u ∈ adsPhotonGeod ∪ adsConjGeod adsPhotonGeod ↔ tpMk pᵥ u = 0 := by
  have h1 := adsConeLift_mem_edge_iff hη u
  have h2 := adsConeLift_notMem_other hη u
  rcases hη with rfl | rfl
  · rw [adsPhotonEdge_neg_one] at h2; rw [adsPhotonEdge_one] at h1
    rw [mem_union, h1]; tauto
  · rw [neg_neg, adsPhotonEdge_one] at h2; rw [adsPhotonEdge_neg_one] at h1
    rw [mem_union, h1]; tauto

include hη in
/-- **`U_s` in the chart is the linear map `A_s`.** -/
theorem adsPhotonU_adsConeLift (s : ℝ) (u : 𝕄) :
    adsPhotonU s (adsConeLift η u) = adsConeLift η ((adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) u) := by
  have hA : Continuous fun u : 𝕄 => (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) u :=
    LinearMap.continuous_of_finiteDimensional (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄).toLinearMap
  refine congrFun (isCoveringMap_adsCover.eq_of_comp_eq
    (g₁ := fun u => adsPhotonU s (adsConeLift η u))
    (g₂ := fun u => adsConeLift η ((adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) u))
    ((adsPhotonU s).continuous.comp (continuous_adsConeLift η))
    ((continuous_adsConeLift η).comp hA) (funext fun u => Subtype.ext ?_) 0 ?_) u
  · show (adsCover (adsPhotonU s (adsConeLift η u)) : KAmb 2) = adsCoverMap (adsConeLift η _)
    rw [(isAdsLift_adsPhotonU s).coe, coe_adsCover, adsCoverMap_adsConeLift hη,
      adsCoverMap_adsConeLift hη, map_smul, kStraight_lorentz _ (adsPhotonLor s).2]
    rfl
  · show adsPhotonU s (adsConeLift η 0) = adsConeLift η ((adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) 0)
    rw [map_zero]
    have h0 : adsConeLift η 0 ∈ adsPhotonGeod ∪ adsConjGeod adsPhotonGeod :=
      (adsConeLift_mem_edges_iff hη 0).2 ((tpMk_eq_zero_iff pᵥ).2 ⟨0, by simp⟩)
    rcases h0 with h0 | h0
    · exact adsPhotonU_fix h0
    · exact isAdsPhotonData_record.fix_conj s _ h0

end Chart

/-! ## 3. The link of the wedge of `W` at a line, for any light-like geodesic with its data -/

section Link

variable {L : Type} [TopologicalSpace L]

/-- **`C` is the link at the line `ℓ` of the wedge `W` removed and glued back by `U_{a₂ − a₁}`**, read in the
chart `Φ`, with the data `Q_a`, `U_s` of `c`. The directions of `D` are kept and those of `W` removed. `ℓ` is meant to be
`c` or `c₊`; this is not a clause, and `….signs` does not need it. -/
structure GammaLinkCircle.IsPhotonLineLink (C : GammaLinkCircle L) (c : Set (AdSCover 2))
    (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a₁ a₂ : ℝ)
    (ℓ : Set (AdSCover 2)) (Φ : 𝕄 → AdSCover 2) : Prop where
  /-- `C.pt` is light-like and future. -/
  pt_mem : C.pt ∈ HS.piece 2 .bdPlus
  /-- `Φ` is an open embedding of `ℝ^{1,2}`. -/
  isOpenEmbedding : IsOpenEmbedding Φ
  /-- `Φ` covers the cone map `Ξ` at `p₀`, followed by an element of `G₋₁`. -/
  covers : ∃ g : kGroup (-1) 2, ∀ u, (adsCover (Φ u) : KAmb 2) =
    (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u)
  /-- The image contains the whole of `ℓ`. -/
  subset_range : ℓ ⊆ range Φ
  /-- `ℓ` is the axis `ℝ p`. -/
  line : ∀ u, Φ u ∈ ℓ ↔ tpMk C.pt u = 0
  /-- The wedge `]a, b[` is the set of the directions of `W`, its ends are the directions of `P_{a₁}` and
  `P_{a₂}`, **in one order or the other**; the directions of `D` are those off `[a, b]`; and `C` is the link of the
  wedge `[a, b]` removed and glued by the element `h` of `Γ_p` which is, in the chart, the `U_s` that carries the
  face at `b` to the face at `a`. -/
  wedge : ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP C.pt) (a' a'' : ℝ),
    a < b ∧ b < a + 2 ∧ C.IsWedgeLink θ a b h ∧ ((a' = a₁ ∧ a'' = a₂) ∨ (a' = a₂ ∧ a'' = a₁)) ∧
    (∀ u, Φ u ∈ adsLineWedge c Q a₁ a₂ ↔
      tpMk C.pt u ≠ 0 ∧ dirOf C.pt u ∈ linkCover C.pt θ '' Ioo a b) ∧
    (∀ u, Φ u ∈ adsLineLeaf c (Q a') ↔ tpMk C.pt u ≠ 0 ∧ dirOf C.pt u = linkCover C.pt θ b) ∧
    (∀ u, Φ u ∈ adsLineLeaf c (Q a'') ↔ tpMk C.pt u ≠ 0 ∧ dirOf C.pt u = linkCover C.pt θ a) ∧
    (∀ u, Φ u ∈ adsLineRest c Q a₁ a₂ ↔
      tpMk C.pt u ≠ 0 ∧ dirOf C.pt u ∉ linkCover C.pt θ '' Icc a b) ∧
    ∀ u, U (a'' - a') (Φ u) = Φ (((h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) u)

namespace GammaLinkCircle.IsPhotonLineLink

variable {C : GammaLinkCircle L} {c ℓ : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)}
  {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} {a₁ a₂ : ℝ} {Φ : 𝕄 → AdSCover 2}

/-- **The gluing element fixes no direction of the wedge**: `U_s`, `s = ±(a₂ − a₁)`, carries `P_x`, `x ∈ [a₁, a₂]`,
to `P_{x+s}`, which is another leaf. -/
theorem exists_wedge (hC : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ) (hd : IsAdsPhotonData c Q U)
    (h12 : a₁ < a₂) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP C.pt), a < b ∧ C.IsWedgeLink θ a b h ∧
      ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t := by
  obtain ⟨θ, a, b, h, a', a'', hab, -, hw, ha, hW, hb', ha', -, hU⟩ := hC.wedge
  refine ⟨θ, a, b, h, hab, hw, fun t ht e => ?_⟩
  -- a vector `u` of direction `t`, and its image
  set u := liftT C.pt (linkCover C.pt θ t) with hu
  have hu1 : dirOf C.pt u = linkCover C.pt θ t := dirOf_eq C.pt (tpMk_liftT C.pt _)
  have hu0 : tpMk C.pt u ≠ 0 := by rw [hu, tpMk_liftT]; exact raySphere_ne_zero _
  set w := ((h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) u with hw'
  have hw1 : dirOf C.pt w = linkCover C.pt θ t := by
    rw [hw', dirOf_gammaP C.pt h hu0, hu1, e]
  have hw0 : tpMk C.pt w ≠ 0 := by
    have h1 : tpMk C.pt w = GammaP.tangent h (tpMk C.pt u) := rfl
    rw [h1]; exact (LinearEquiv.map_ne_zero_iff _).2 hu0
  -- `Φ u ∈ P_x` gives `Φ w ∈ P_{x + s}`
  have hmove : ∀ x, Φ u ∈ adsLineLeaf c (Q x) → Φ w ∈ adsLineLeaf c (Q (x + (a'' - a'))) := fun x hx => by
    rw [← hd.image_leaf, hw', ← hU]; exact mem_image_of_mem _ hx
  have huniq : ∀ x y, Φ w ∈ adsLineLeaf c (Q x) → Φ w ∈ adsLineLeaf c (Q y) → x = y := fun x y hx hy => by
    by_contra hne; exact Set.disjoint_left.1 (hd.disjoint_leaf x y hne) hx hy
  have hne : a' ≠ a'' := by rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h12.ne; exact h12.ne']
  rcases eq_or_lt_of_le ht.1 with h1 | h1
  · subst h1
    have h2 := huniq _ _ (hmove _ ((ha' u).2 ⟨hu0, hu1⟩)) ((ha' w).2 ⟨hw0, hw1⟩)
    exact hne (by linarith)
  rcases eq_or_lt_of_le ht.2 with h2 | h2
  · subst h2
    have h2 := huniq _ _ (hmove _ ((hb' u).2 ⟨hu0, hu1⟩)) ((hb' w).2 ⟨hw0, hw1⟩)
    exact hne (by linarith)
  have h3 : linkCover C.pt θ t ∈ linkCover C.pt θ '' Ioo a b := mem_image_of_mem _ ⟨h1, h2⟩
  have h4 := (hW u).2 ⟨hu0, hu1 ▸ h3⟩
  have h5 := (hW w).2 ⟨hw0, hw1 ▸ h3⟩
  simp only [adsLineWedge, mem_iUnion, exists_prop] at h4 h5
  obtain ⟨x, hx, h4⟩ := h4
  obtain ⟨y, hy, h5⟩ := h5
  have h6 := huniq _ _ (hmove _ h4) h5
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]

/-- **The type and the signs of a light-like singular line**, for `c` and for `c₊` alike, whichever of `P_{a₁}`,
`P_{a₂}` comes first on the oriented circle of directions. -/
theorem signs (hC : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ) (hd : IsAdsPhotonData c Q U) (h12 : a₁ < a₂) :
    C.HasType (.lightlike true false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      (C.IsPositiveGlue ∧ C.IsLightlikePositiveGlue ∧ ¬ C.IsLightlikeNegativeGlue) ∧
      (¬ C.IsPositive ∧ ¬ C.IsLightlikePositive ∧ C.IsLightlikeNegative) ∧
      (C.antipode.IsPositiveGlue ∧ ¬ C.antipode.IsPositive) := by
  obtain ⟨θ, a, b, h, hab, hw, hnf⟩ := hC.exists_wedge hd h12
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hC.pt_mem.1
  obtain ⟨hneg, hpg, hnp, hnP, hreg⟩ := hw.lightlike hp hab hnf
  have hPG := hpg.isPositiveGlue
  obtain ⟨hθ, E, D, f, hD, hf, hfb⟩ := hw
  obtain ⟨-, g, hfg, hfix, hgb, hg, hg1⟩ := wedge_factor hp.ge hf hab hfb hnf
  have hpar : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  have ht : C.HasType (.lightlike true false 2) :=
    ⟨θ, hθ, E, D, f, hD, HS.mem_piece_iff_region.1 hC.pt_mem, by norm_num, g, hfix, hpar, hfg,
      fun x => hneg.apply_le_of_isLiftedDev hθ hD hfix hfg x⟩
  exact ⟨ht, by rw [GammaLinkCircle.hasType_iff.1 ht]; rfl, hreg,
    ⟨hPG, hpg, fun h' => hnp (GammaLinkCircle.isLightlikeNegativeGlue_iff.1 h')⟩, ⟨hnP, hnp, hneg⟩,
    C.isPositiveGlue_antipode_iff.2 hPG, fun h' => hnP (C.isPositive_antipode_iff.1 h')⟩

/-- An isometry carries the link of a line to that of its image. -/
theorem image {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ)
    (hC : C.IsPhotonLineLink c Q U a₁ a₂ ℓ Φ) :
    C.IsPhotonLineLink (φ '' c) (fun a => kMap g (Q a)) (fun s => (φ.symm.trans (U s)).trans φ) a₁ a₂
      (φ '' ℓ) (φ ∘ Φ) := by
  have hi : ∀ (S : Set (AdSCover 2)) u, (φ ∘ Φ) u ∈ φ '' S ↔ Φ u ∈ S := fun S u =>
    φ.injective.mem_set_image
  obtain ⟨k, hk⟩ := hC.covers
  obtain ⟨θ, a, b, h, a', a'', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hC.wedge
  refine ⟨hC.pt_mem, φ.isOpenEmbedding.comp hC.isOpenEmbedding, ⟨g * k, fun u => ?_⟩, ?_, fun u => ?_,
    ⟨θ, a, b, h, a', a'', h1, h2, h3, h4, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩⟩
  · show (adsCover (φ (Φ u)) : KAmb 2) = _
    rw [hφ.coe, hk]; rfl
  · rw [range_comp]; exact image_mono hC.subset_range
  · rw [hi]; exact hC.line u
  · rw [← hφ.image_adsLineWedge, hi]; exact h5 u
  · rw [← hφ.image_adsLineLeaf, hi]; exact h6 u
  · rw [← hφ.image_adsLineLeaf, hi]; exact h7 u
  · rw [← hφ.image_adsLineRest, hi]; exact h8 u
  · simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply, h9]

end GammaLinkCircle.IsPhotonLineLink

/-! ## 4. The links exist: at the geodesic of record, then for every light-like geodesic -/

/-- **The link at `c̃` (`η = 1`) and at `c̃₊` (`η = −1`)**, for every `θ` oriented at `p`: there are `a < b < a + 1`,
`a` over the slope `a₂` and `b` over the slope `a₁` on the side `η`, and a circle `C` at `p` which is the link of the
wedge `[a, b]` glued by `A_{a₂ − a₁}`; and `C` is the link of `W` at the line of `η`, in the chart
`GX.adsConeLift η`. -/
theorem exists_isPhotonLineLink_record {η : ℝ} (hη : η = 1 ∨ η = -1) {a₁ a₂ : ℝ} (h12 : a₁ < a₂)
    {θ : TpHS pᵥ ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent pᵥ θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link pᵥ) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP pᵥ) (Link pᵥ))) (hL : IsCircle L) (a b : ℝ),
      (a < b ∧ b < a + 1 ∧ linkCover pᵥ θ a = adsSlopeDir η a₂ ∧ linkCover pᵥ θ b = adsSlopeDir η a₁ ∧
        (GammaLinkCircle.mk pᵥ cs hcs hL).IsWedgeLink θ a b (adsPhotonP (a₂ - a₁))) ∧
      (GammaLinkCircle.mk pᵥ cs hcs hL).IsPhotonLineLink adsPhotonGeod adsPhotonPlane adsPhotonU a₁ a₂
        (adsPhotonEdge η) (adsConeLift η) := by
  obtain ⟨a, b, hab, hba, ha, hb, hc, ho, hh, hnf⟩ := exists_slope_arc hη hθ h12
  obtain ⟨L, i, cs, hcs, hL, hw⟩ := exists_isWedgeLink pᵥ hθ hab (by linarith) (adsPhotonP (a₂ - a₁)) hh
    (Or.inr hnf)
  refine ⟨L, i, cs, hcs, hL, a, b, ⟨hab, hba, ha, hb, hw⟩, adsPhotonRay_mem, ?_, ?_, ?_,
    adsConeLift_mem_edge_iff hη, θ, a, b, adsPhotonP (a₂ - a₁), a₁, a₂, hab, by linarith, hw,
    Or.inl ⟨rfl, rfl⟩, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · exact (isOpen_adsConeSheet η).isOpenEmbedding_subtypeVal.comp (adsConeHomeo hη).isOpenEmbedding
  · rcases hη with rfl | rfl
    · exact ⟨1, fun u => by rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl⟩
    · exact ⟨kNegOne even_two, fun u => by
        rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inr rfl), neg_one_smul]; rfl⟩
  · rw [adsPhotonEdge_eq hη]; rintro _ ⟨s, rfl⟩; exact mem_range_self _
  · rw [adsConeLift_mem_wedge_iff hη]; show _ ↔ _ ∧ _ ∈ linkCover pᵥ θ '' _; rw [ho]
  · rw [adsConeLift_mem_leaf_iff hη]; show _ ↔ _ ∧ _ = linkCover pᵥ θ b; rw [hb]
  · rw [adsConeLift_mem_leaf_iff hη]; show _ ↔ _ ∧ _ = linkCover pᵥ θ a; rw [ha]
  · show _ ↔ tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u ∉ linkCover pᵥ θ '' _
    rw [hc, adsLineRest, adsLineCut, closure_adsLineLeaf_photon, closure_adsLineLeaf_photon, Set.mem_sdiff,
      mem_compl_iff, mem_union, mem_union, mem_union _ (adsLineLeaf _ _), adsConeLift_mem_edges_iff hη,
      adsConeLift_mem_wedge_iff hη, adsConeLift_mem_leaf_iff hη, adsConeLift_mem_leaf_iff hη,
      ← Ioo_union_both h12.le, image_union, image_pair, mem_union]
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  · exact adsPhotonU_adsConeLift hη _ u

/-- **Both links of record**, in one statement: at `c̃` and at `c̃₊`. -/
theorem exists_isPhotonLineLink_two {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
      C.IsPhotonLineLink adsPhotonGeod adsPhotonPlane adsPhotonU a₁ a₂ adsPhotonGeod Φ) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
      C.IsPhotonLineLink adsPhotonGeod adsPhotonPlane adsPhotonU a₁ a₂ (adsConjGeod adsPhotonGeod) Φ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent pᵥ
  constructor
  · obtain ⟨L, i, cs, hcs, hL, a, b, -, h⟩ := exists_isPhotonLineLink_record (Or.inl rfl) h12 hθ
    exact ⟨L, i, _, _, adsPhotonEdge_one ▸ h⟩
  · obtain ⟨L, i, cs, hcs, hL, a, b, -, h⟩ := exists_isPhotonLineLink_record (Or.inr rfl) h12 hθ
    exact ⟨L, i, _, _, adsPhotonEdge_neg_one ▸ h⟩

/-- **Every light-like geodesic has data `Q_a`, `U_s` for which both links exist**, for all `a₁ < a₂`. -/
theorem IsAdsLightlikeGeod.exists_links {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) :
    ∃ (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2), IsAdsPhotonData c Q U ∧
      ∀ a₁ a₂, a₁ < a₂ →
        (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
          C.IsPhotonLineLink c Q U a₁ a₂ c Φ) ∧
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
          C.IsPhotonLineLink c Q U a₁ a₂ (GX.adsConjGeod c) Φ := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  refine ⟨_, _, isAdsPhotonData_record.image hφ, fun a₁ a₂ h12 => ?_⟩
  obtain ⟨⟨L, i, C, Φ, h⟩, L', i', C', Φ', h'⟩ := exists_isPhotonLineLink_two h12
  exact ⟨⟨L, i, C, _, h.image hφ⟩, L', i', C', _, hφ.image_adsConjGeod _ ▸ h'.image hφ⟩

/-! ## 5. The signs of the two lines, and the printed pair -/

/-- **The pair of l.1429 against the two conventions.** Let `C` be a link of `W` at `c` and `Cp` one at `c₊`.
* In the convention of record (`…Glue`: the holonomy is the gluing map), `C` is positive, `Cp` is positive and
  not negative.
* In the literal convention (the factor `g` of the holonomy of the developing map), neither is positive, and `Cp` is
  negative (so is `C`, by `GX.GammaLinkCircle.IsPhotonLineLink.signs`).
So in each convention exactly one of « `c` is positive », « `c₊` is negative » holds: the first in the convention
of record, the second in the literal one. -/
theorem adsPhoton_printed_pair {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)}
    {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} (hd : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂)
    {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
    {Cp : GammaLinkCircle L'} {Φ Ψ : 𝕄 → AdSCover 2} (hC : C.IsPhotonLineLink c Q U a₁ a₂ c Φ)
    (hCp : Cp.IsPhotonLineLink c Q U a₁ a₂ (adsConjGeod c) Ψ) :
    (C.linkType = .lightlike true false 2 ∧ Cp.linkType = .lightlike true false 2) ∧
    ((C.IsPositiveGlue ∧ Cp.IsPositiveGlue) ∧ C.IsLightlikePositiveGlue ∧ ¬ Cp.IsLightlikeNegativeGlue) ∧
    ((¬ C.IsPositive ∧ ¬ Cp.IsPositive) ∧ ¬ C.IsLightlikePositive ∧ Cp.IsLightlikeNegative) ∧
    Xor C.IsLightlikePositiveGlue Cp.IsLightlikeNegativeGlue ∧
    Xor C.IsLightlikePositive Cp.IsLightlikeNegative := by
  obtain ⟨h1, -, -, ⟨h2, h3, h4⟩, ⟨h5, h6, h7⟩, -⟩ := hC.signs hd h12
  obtain ⟨k1, -, -, ⟨k2, k3, k4⟩, ⟨k5, k6, k7⟩, -⟩ := hCp.signs hd h12
  exact ⟨⟨GammaLinkCircle.hasType_iff.1 h1, GammaLinkCircle.hasType_iff.1 k1⟩, ⟨⟨h2, k2⟩, h3, k4⟩,
    ⟨⟨h5, k5⟩, h6, k7⟩, Or.inl ⟨h3, k4⟩, Or.inr ⟨k7, h6⟩⟩

/-- **The signs of the two light-like lines, in the names of the paper.** Let `c` be a light-like geodesic and
`V₁ ≠ V₂` time-like totally geodesic planes containing it. There are data `Q_a`, `U_s` of `c` and `a₁ < a₂` with
`{V₁, V₂} = {Q_{a₁}, Q_{a₂}}`, a link `C` of `W` at `c` and a link `Cp` of `W` at `c₊`, both light-like of degree `2`;
both are `IsPositiveGlue` (convention of record) and neither is `IsPositive` (literal). -/
theorem adsPhoton_lines_signs {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c)
    {V₁ V₂ : Submodule ℝ (KAmb 2)} (hne : V₁ ≠ V₂)
    (h₁ : finrank ℝ V₁ = 3 ∧ IsKTimelikeTGPlane (-1) V₁ ∧ ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₁)
    (h₂ : finrank ℝ V₂ = 3 ∧ IsKTimelikeTGPlane (-1) V₂ ∧
      ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V₂) :
    ∃ (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) (a₁ a₂ : ℝ),
      IsAdsPhotonData c Q U ∧ a₁ < a₂ ∧ ((V₁ = Q a₁ ∧ V₂ = Q a₂) ∨ (V₁ = Q a₂ ∧ V₂ = Q a₁)) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
        C.IsPhotonLineLink c Q U a₁ a₂ c Φ ∧ C.HasType (.lightlike true false 2) ∧
        C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (Cp : GammaLinkCircle L) (Φ : 𝕄 → AdSCover 2),
        Cp.IsPhotonLineLink c Q U a₁ a₂ (adsConjGeod c) Φ ∧ Cp.HasType (.lightlike true false 2) ∧
        Cp.IsPositiveGlue ∧ ¬ Cp.IsPositive := by
  obtain ⟨Q, U, hd, hl⟩ := hc.exists_links
  obtain ⟨x, hx, -⟩ := hd.plane_unique V₁ h₁.1 h₁.2.1 h₁.2.2
  obtain ⟨y, hy, -⟩ := hd.plane_unique V₂ h₂.1 h₂.2.1 h₂.2.2
  obtain ⟨a₁, a₂, h12, hV⟩ : ∃ a₁ a₂, a₁ < a₂ ∧ ((V₁ = Q a₁ ∧ V₂ = Q a₂) ∨ (V₁ = Q a₂ ∧ V₂ = Q a₁)) := by
    rcases lt_trichotomy x y with h | h | h
    · exact ⟨x, y, h, Or.inl ⟨hx, hy⟩⟩
    · exact absurd (by rw [hx, hy, h]) hne
    · exact ⟨y, x, h, Or.inr ⟨hx, hy⟩⟩
  obtain ⟨⟨L, i, C, Φ, h⟩, L', i', C', Φ', h'⟩ := hl a₁ a₂ h12
  have s := h.signs hd h12
  have s' := h'.signs hd h12
  exact ⟨Q, U, a₁, a₂, hd, h12, hV, ⟨L, i, C, Φ, h, s.1, s.2.2.2.1.1, s.2.2.2.2.1.1⟩,
    L', i', C', Φ', h', s'.1, s'.2.2.2.1.1, s'.2.2.2.2.1.1⟩

/-- **The hypotheses of `GX.adsPhoton_lines_signs` hold** for `c = c̃`, `V₁ = Q₀ = {y₂ = 0}`,
`V₂ = Q₁ = {y₂ = t − y₁}`. -/
theorem adsPhoton_lines_signs_hyps :
    IsAdsLightlikeGeod adsPhotonGeod ∧ adsPhotonPlane 0 ≠ adsPhotonPlane 1 ∧
      ∀ a : ℝ, finrank ℝ (adsPhotonPlane a) = 3 ∧ IsKTimelikeTGPlane (-1) (adsPhotonPlane a) ∧
        ∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) (adsPhotonPlane a) :=
  ⟨isAdsLightlikeGeod_adsPhotonGeod, adsPhotonPlane_injective.ne zero_ne_one, fun a =>
    ⟨(adsPhotonPlane_spec a).1, (adsPhotonPlane_spec a).2.2.1, (adsPhotonPlane_spec a).2.2.2⟩⟩

/-- **Instance** (`c̃`, `a₁ = 0`, `a₂ = 1`), for `η = 1` and `η = −1`: the chart `GX.adsConeLift η` carries `η (1; 0, 0)`
to a point of `P₀`, over `(3η/5; 4/5; 0, 0)`, and `η (1; 0, 1)` to a point of `P₁`; `η (1; 0, 1/2)` to a point of `W` and
`−η (1; 0, 0)` to a point of `D`; and there is a link of `W` at the line of `η`, of degree `2`, positive in the
convention of record, not positive in the literal one. (Not a clause here: `W ⊆ I⁺(c̃) ∩ I⁻(c̃₊)`, so the wedge is on the
future side of `c̃` and on the past side of `c̃₊`; in the chart this set is `{η n > 0}`, `GX.adsConeLift_mem_between_iff`.) -/
theorem adsPhoton_lines_instance {η : ℝ} (hη : η = 1 ∨ η = -1) :
    adsCoverMap (adsConeLift η (adsSlopeVec η 0)) = (3 * η / 5, mink3 (4 / 5) 0 0) ∧
    adsConeLift η (adsSlopeVec η 0) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧
    adsConeLift η (adsSlopeVec η 1) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧
    adsConeLift η (adsSlopeVec η (1 / 2)) ∈ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 ∧
    adsConeLift η (-adsSlopeVec η 0) ∈ adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.IsPhotonLineLink adsPhotonGeod adsPhotonPlane adsPhotonU 0 1 (adsPhotonEdge η) (adsConeLift η) ∧
      C.HasType (.lightlike true false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive := by
  have hs := adsBTZ_sign_mul_self hη
  have hv := tpMk_adsSlopeVec_ne hη
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent pᵥ
  obtain ⟨L, i, cs, hcs, hL, a, b, -, h⟩ := exists_isPhotonLineLink_record hη one_pos hθ
  have s := h.signs isAdsPhotonData_record one_pos
  refine ⟨?_, (adsConeLift_mem_leaf_iff hη _ _).2 ⟨hv _, rfl⟩, (adsConeLift_mem_leaf_iff hη _ _).2 ⟨hv _, rfl⟩,
    (adsConeLift_mem_wedge_iff hη _ _ _).2 ⟨hv _, _, by constructor <;> norm_num, rfl⟩, ?_,
    L, i, _, h, s.1, s.2.2.2.1.1, s.2.2.2.2.1.1⟩
  · have hQ : -1 * Causal.Flat.minkQ (adsSlopeVec η 0) = 1 := by
      rw [minkQ_coords]; simp [adsSlopeVec]; exact hη
    rw [adsCoverMap_adsConeLift hη, kStraight, hQ, kStrX_of_pos one_pos, kStrM_of_pos one_pos]
    refine kAmb2_ext ?_ ?_ ?_ ?_
    · show η * ((4 - 1) / (4 + 1)) = 3 * η / 5; ring
    · simp [adsSlopeVec]; linear_combination (4 / 5) * hs
    · simp [adsSlopeVec]
    · simp [adsSlopeVec]
  · have h0 : tpMk pᵥ (-adsSlopeVec η 0) ≠ 0 := by
      show (ℝ ∙ (pᵥ : 𝕄)).mkQ _ ≠ 0
      rw [map_neg]; exact neg_ne_zero.2 (hv 0)
    have hn : ¬ 0 < η * adsVecN (-adsSlopeVec η 0) := by
      have : adsVecN (-adsSlopeVec η 0) = -η := by simp [adsVecN, adsSlopeVec]
      rw [this]; linarith
    have hnl : ∀ x, adsConeLift η (-adsSlopeVec η 0) ∉ adsLineLeaf adsPhotonGeod (adsPhotonPlane x) :=
      fun x hx => hn ((adsConeLift_mem_between_iff hη _).1 hx.2)
    rw [adsLineRest, adsLineCut, closure_adsLineLeaf_photon, closure_adsLineLeaf_photon]
    refine ⟨?_, fun hW => ?_⟩
    · have := fun h => h0 ((adsConeLift_mem_edges_iff hη _).1 h)
      rintro ((h | h) | (h | h))
      · exact hnl _ h
      · exact this h
      · exact hnl _ h
      · exact this h
    · simp only [adsLineWedge, mem_iUnion] at hW
      obtain ⟨x, -, hx⟩ := hW
      exact hnl x hx

end Link

end GX
