import GX.BBS.AdSGeneralGeodesic
import GX.BBS.HSPosposLink

/-!
# The data of the light-like singular lines (BBS § 3.7): for every light-like geodesic `c` of `ũAdS₃`, `c₊` is a light-like geodesic, the isometries that fix `c` pointwise and preserve orientation and time orientation are a parabolic one-parameter group `U_s`, the time-like planes through `c` are a family `Q_a` with `U_s Q_a = Q_{a+s}`, `I⁺(c) ∩ I⁻(c₊)` is the disjoint union of the strips `P_a ⊆ Q_a`, and the complement of `closure P_{a₁} ∪ closure P_{a₂}`, `a₁ < a₂`, has exactly two components, neither of which contains `I⁺(c)`

Target `T-bbs-ads-photon-data` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own; route
`papers/bbs/NOTES-3+1.md` N65 § 7, N66 § 7; DEC-263 (b), DEC-273 (a)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1407–1426 (section `sub.graviton`). No label is marked. 0 `sorry`, standard
axioms only.

> The definition of a light-like singularity is similar to that of space-like singularities of degree $2$
> (tachyons), but starts with the choice of a \textit{light-like} geodesic $c$ in $\uAdS_3$. Given such a
> geodesic, we consider another light-like geodesic $c_+$ in the future of $c$, and two disjoint time-like totally
> geodesic annuli $P_1$, $P_2$ with boundary $c \cup c_+$. (l.1407–1413)
>
> The time-like planes $Q^n_1$, $Q^n_2$ converge to time-like planes $Q_1$, $Q_2$ containing $c$ and $c_+$. Then
> $P_i$ is the annulus bounded in $Q_i$ by $c$ and $c_+$. Glue the boundaries $P_1$ and $P_2$ of the component $D$ of
> $\uAdS_3 \setminus (P_1 \cup P_2)$ containing the future of $c$ by an isometry of $\uAdS_3$ fixing every point in
> $c$ (and in $c_+$). (l.1421–1426)

## Main declarations

Coordinates of the ambient space: `(x₀, (t, (y₁, y₂)))`, `p₀ = (1, 0)`, `v = e₀ + e₁ = (0, (1, e₁))`; `n = t − y₁`.
In `ũAdS₃`, `(θ, y)`, `r = √(1 + |y|²)`, `t = r sin θ`, and `α(y) = arcsin (y₁/r)` (`GX.adsPhotonHt`).

* **The geodesics.** `GX.IsAdsLightlikeGeod c`: `c` is a component of `π⁻¹(X₋₁ ∩ P)`, `P` a degenerate 2-plane;
  equivalently the image of `c̃ = GX.adsPhotonGeod` by an isometry (**`GX.isAdsLightlikeGeod_iff_exists_lift`**, from
  the transitivity **`GX.exists_kGroup_nullFrame`**). For `v ≠ 0` light-like and tangent at `π z`, the lift through `z`
  of the line `{π z + s v}` (`GX.adsNullLine z v`) is one, and is the range of a continuous lift of the whole line
  (**`GX.adsNullLine_spec`**). If `c` is a light-like geodesic, so is `c₊ = adsConjGeod c`
  (**`GX.IsAdsLightlikeGeod.adsConjGeod`**), the set of the first conjugate points in the future of the points of `c`
  (`GX.adsConjGeod_eq_firstConj`).
* **The futures**, at `c̃`: `I⁺(c̃) = {θ > α}`, `I⁻(c̃) = {θ < α}`, `I⁺(c̃₊) = {θ > π − α}`, `I⁻(c̃₊) = {θ < π − α}`
  (`GX.mem_iplus_adsPhotonGeod`, `GX.mem_iminus_adsPhotonGeod`, `GX.mem_iplus_conj_adsPhotonGeod`,
  `GX.mem_iminus_conj_adsPhotonGeod`), so `E = I⁺(c̃) ∩ I⁻(c̃₊)` (`GX.adsBetween`) is the slab `α < θ < π − α`
  (`GX.mem_adsBetween_photon`), where `n > 0`, and `(x₀, n, y₂/n)` are coordinates on it with values in
  `ℝ × ]0, ∞[ × ℝ` (`GX.adsPhotonLift_spec`, `GX.adsPhotonLift_coord`).
* **The planes**, at `c̃`: `Q_a = {y₂ = a (t − y₁)}` (`GX.adsPhotonPlane`) is a time-like totally geodesic plane containing
  `c̃` (`GX.adsPhotonPlane_spec`), and every such plane is `Q_a` for exactly one `a` (**`GX.eq_adsPhotonPlane`**).
* **The group**, at `c̃`: `γ_s = diag(1, A_s)` (`GX.adsPhotonGamma`), `A_s` parabolic for `s ≠ 0`
  (`GX.adsPhotonLor_isParabolic`); the elements of `G₋₁` fixing `p₀` and `v` are the `γ_s`
  (`GX.exists_adsPhotonGamma_of_fix`); `U_s` (`GX.adsPhotonU`) is the lift of `γ_s` fixing the base point; a lift
  of an element of `G₋₁` that fixes `c̃` pointwise is `U_s` for exactly one `s` (**`GX.exists_eq_adsPhotonU`**); `(s, w) ↦ U_s w` is continuous
  (`GX.continuous_adsPhotonU`).
* **The data of `c`.** `GX.IsAdsPhotonData c Q U`: the list of the properties of the planes `Q_a`, of the isometries
  `U_s`, of the leaves `P_a = π⁻¹(Q_a) ∩ I⁺(c) ∩ I⁻(c₊)` (`GX.adsLineLeaf`), of `W = ⋃_{a₁ < a < a₂} P_a` (`GX.adsLineWedge`)
  and of `D`, the complement of `W` in the complement of the cut `closure P_{a₁} ∪ closure P_{a₂}` (`GX.adsLineRest`,
  `GX.adsLineCut`). It holds at `c̃` (**`GX.isAdsPhotonData_record`**), an isometry carries it to its image
  (**`GX.IsAdsPhotonData.image`**), so every light-like geodesic has data
  (**`GX.IsAdsLightlikeGeod.exists_data`**). Its consequences: `U_s` fixes `c₊` pointwise (`….fix_conj`);
  `U_s P_a = P_{a+s}` (`….image_leaf`), and exactly one `U_s` carries `P_{a₁}` onto `P_{a₂}` (`….existsUnique_glue`); the
  frontier of `P_a` in `π⁻¹(Q_a)` is `c ∪ c₊` (**`….frontier_leaf`**); for `a₁ < a₂` the components of the complement of
  the cut are `W` and `D` (**`….components`**).
* **« containing the future of `c` » (l.1426).** `I⁺(c) ∩ N` is contained neither in `W` nor in `D`, for every
  neighbourhood `N` of every point of `c` (**`GX.IsAdsPhotonData.future_not_subset`**), since `P_{a₁} ⊆ I⁺(c)` accumulates on
  `c`. For `a₁ < a₂`, `D` contains `I⁻(c)` and `I⁺(c₊)` (`GX.IsAdsPhotonData.rest`).
* **« `ũAdS₃ ∖ (P₁ ∪ P₂)` » (l.1425).** With the leaves `P_{a₁}`, `P_{a₂}`, which are disjoint and do not contain `c` and
  `c₊`, this complement is connected, for `a₁ < a₂` (**`GX.IsAdsPhotonData.isConnected_compl_leaves`**).
* **In one theorem: `GX.adsPhotonData_printed`**, for every `z ∈ ũAdS₃` and every `v ≠ 0` light-like and tangent at `π z`.
  **Instance `GX.adsPhotonData_instance`**: `v = e₀ + e₁` at the base point, `a₁ = 0`, `a₂ = 1`, with one point on `P₀`, one on
  `P₁`, one in `W` and three in `D`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a light-like geodesic `c` in `ũAdS₃` » (l.1409) | ✓ every one: `IsAdsLightlikeGeod` (DEC-263 (b), geodesics are plane sections, l.414), in `IsAdsLightlikeGeod.exists_data`; the lift through any `z` of any line `{π z + s v}` in `adsPhotonData_printed` |
| « another light-like geodesic `c₊` in the future of `c` » (l.1412) | ⚠ reading: `c₊ = adsConjGeod c`, the first conjugate points in the future (DEC-273 (a)), as the paper says for a space-like `c` (l.1213–1214); here the paper defines `c₊` as a limit (l.1418–1421), SCOPE (a) |
| « time-like planes `Q₁`, `Q₂` containing `c` and `c₊` » (l.1421–1422) | ✓ every time-like totally geodesic plane containing `c` (`plane`, `plane_unique`); they contain `c₊` (`frontier_leaf`) |
| « `P_i` is the annulus bounded in `Q_i` by `c` and `c₊` » (l.1423) | ⚠ reading: `P_a = π⁻¹(Q_a) ∩ I⁺(c) ∩ I⁻(c₊)`, without `c` and `c₊`; its frontier in `π⁻¹(Q_a)` is `c ∪ c₊`; it is homeomorphic to `ℝ × ]0, ∞[` (`leafHomeo`): a strip, not an annulus (argued) |
| « the component `D` of `ũAdS₃ ∖ (P₁ ∪ P₂)` » (l.1425) | ⚠ reading: a component of the complement of `closure P₁ ∪ closure P₂ = c ∪ c₊ ∪ P₁ ∪ P₂`, as at l.1216–1218 |
| « containing the future of `c` » (l.1426) | ✗ holds for neither component (`future_not_subset`); `D` is the component containing `I⁻(c)` and `I⁺(c₊)`, as at l.1219–1220. The source keeps, commented out, a version with a second line `c₋` in the past of `c` (l.1410–1411); for it the sentence holds (`rest` at `c₋`, whose `(c₋)₊` is `c`) |
| « an isometry of `ũAdS₃` fixing every point in `c` (and in `c₊`) » (l.1426) | ⚠ reading: an isometry in the sense of the next row. These are the `U_s` (`stab`), which fix `c₊` pointwise (`fix_conj`); exactly one of them carries `P₁` onto `P₂` (`existsUnique_glue`). Without that reading there is a second one, which reverses the orientation: SCOPE (c) |
| `Isom₀` (l.393–394) | ⚠ reading: `kGroup (−1) 2` (KappaModel, SCOPE (a)) and its lifts `IsAdsLift` |

## SCOPE (disclosed)

* **(a) The limit.** The pairs `(cⁿ, cⁿ₊)` of space-like geodesics, their convergence and « whose past extremity in the
  boundary of `ũAdS₃` coincide with the future extremity of `c` » (l.1418–1421) are not formalized: that the limit of the
  `cⁿ₊` is `adsConjGeod c` is not proved here. (Argued: `cⁿ₊ = ν(cⁿ)` for one homeomorphism `ν = adsNegLift` of `ũAdS₃`, so
  the limit is `ν(c)`.)
* **(b) The gluing.** The spacetime obtained from `D`, its singular lines, their degree and their signs (l.1425–1429) are
  not here. The links at `c` and at `c₊` of the wedge `W` removed and glued by `U_{a₂ − a₁}`, `a₁ < a₂`, with their degree and
  their signs, are in `GX.BBS.AdSPhotonLine` (`GX.GammaLinkCircle.IsPhotonLineLink.signs`); the spacetime is not built there.
  The quotient of `closure D`, with its AdS structure off `c` and `c₊`, is in `GX.BBS.AdSPhotonSpace`; that it is a singular
  AdS spacetime with the two singular lines `c` and `c₊` is `GX.adsPhotonSpace_singular` (`GX.BBS.AdSPhotonSingular`).
* **(c) The group.** That `kGroup (−1) 2` is the identity component of the isometry group of `AdS₃` is not proved
  (KappaModel, SCOPE (a)), nor that every isometry of `ũAdS₃` in the connected group is an `IsAdsLift`. The
  elements of `kGroup (−1) 2` preserve orientation and time orientation, and « isometry » is used here for their lifts. Other
  isometries fix `c` pointwise (argued): over `y₂ ↦ −y₂` one fixes `c̃` and `c̃₊` pointwise and carries `P_a` onto `P_{−a}`;
  composed with `U_{a₁ + a₂}` it exchanges `P_{a₁}` and `P_{a₂}`. On `P_{a₁}` this composite is `U_{a₂ − a₁}`, since both keep
  `x₀` and `n` (argued): the identification of `P₁` with `P₂` is the same.
* **(d) The parameter.** `Q` and `U` are not unique (argued): `(Q_{a+b}, U_s)` and `(Q_{la}, U_{ls})`, `l ≠ 0`, have the same
  properties. The
  statement is for one choice; `IsAdsPhotonData.image` gives it from the choice of record and an isometry.
* **(e)** Of the intersection `Q_a ∩ Q_b` only `c` and `c₊` are considered.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Complex.continuousAt_arg`,
`IsCoveringMap.existsUnique_continuousMap_lifts`, `IsCoveringMap.eq_of_comp_eq`, `IsPreconnected.subset_closure`,
`Submodule.exists_le_ker_of_lt_top`; lean-causal's `Causal.Flat.stdNullRot` through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real Module

namespace GX

open AdSCover

/-! ## 1. The light-like geodesic of record `c̃ = {p₀ + s (e₀ + e₁)}` and its conjugate -/

/-- The light-like vector `v = e₀ + e₁ = (0, (1, e₁))`, tangent to `X₋₁` at `p₀`. -/
def adsPhotonDir : KAmb 2 := ((0 : ℝ), ((1 : ℝ), eSp 0))

/-- The point `(arctan s, s e₁)` of `ũAdS₃`, over `p₀ + s v`. -/
def adsPhotonPt (s : ℝ) : AdSCover 2 := mk (Real.arctan s) (s • eSp 0)

/-- **The light-like geodesic of record** `c̃`. -/
def adsPhotonGeod : Set (AdSCover 2) := range adsPhotonPt

theorem adsPhoton_smul_zero (s : ℝ) : (s • eSp 0 : EuclideanSpace ℝ (Fin 2)) 0 = s := by simp [eSp]

theorem adsPhoton_smul_one (s : ℝ) : (s • eSp 0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [eSp]

theorem kAmb2_ext {q q' : KAmb 2} (h0 : q.1 = q'.1) (h1 : q.2.1 = q'.2.1) (h2 : q.2.2 0 = q'.2.2 0)
    (h3 : q.2.2 1 = q'.2.2 1) : q = q' := Prod.ext h0 (mink3_ext h1 h2 h3)

/-- `π (arctan s, s e₁) = p₀ + s v`. -/
theorem adsCoverMap_adsPhotonPt (s : ℝ) :
    adsCoverMap (adsPhotonPt s) = kBase 2 + s • adsPhotonDir := by
  have h : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine kAmb2_ext ?_ ?_ ?_ ?_
  · simp only [adsCoverMap, adsPhotonPt, angle_mk, space_mk, adsRad_smul_eSp, Real.cos_arctan]
    simp [kBase, adsPhotonDir, h.ne']
  · simp only [adsCoverMap, adsPhotonPt, angle_mk, space_mk, adsRad_smul_eSp, Real.sin_arctan]
    simp [kBase, adsPhotonDir]
    field_simp
  · simp [adsCoverMap, adsPhotonPt, kBase, adsPhotonDir]
  · simp [adsCoverMap, adsPhotonPt, kBase, adsPhotonDir]

theorem continuous_adsPhotonPt : Continuous adsPhotonPt :=
  continuous_mk.comp (Real.continuous_arctan.prodMk (continuous_id.smul continuous_const))

theorem adsPhotonPt_zero : adsPhotonPt 0 = adsCentre 0 := by
  simp [adsPhotonPt, adsCentre]

/-- The height `α(y) = arcsin (y₁/r)` of the null surface through `c̃`. -/
def adsPhotonHt (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Real.arcsin (y 0 / adsRad y)

theorem abs_div_adsRad_lt (y : EuclideanSpace ℝ (Fin 2)) : |y 0 / adsRad y| < 1 := by
  have hr := adsRad_pos y
  rw [abs_div, abs_of_pos hr, div_lt_one hr]
  refine abs_lt_of_sq_lt_sq ?_ hr.le
  rw [adsRad_sq_two]; nlinarith [sq_nonneg (y 1)]

theorem sin_adsPhotonHt (y : EuclideanSpace ℝ (Fin 2)) : Real.sin (adsPhotonHt y) = y 0 / adsRad y :=
  Real.sin_arcsin (abs_lt.1 (abs_div_adsRad_lt y)).1.le (abs_lt.1 (abs_div_adsRad_lt y)).2.le

theorem adsPhotonHt_mem (y : EuclideanSpace ℝ (Fin 2)) :
    -(π / 2) < adsPhotonHt y ∧ adsPhotonHt y < π / 2 :=
  ⟨Real.neg_pi_div_two_lt_arcsin.2 (abs_lt.1 (abs_div_adsRad_lt y)).1,
    Real.arcsin_lt_pi_div_two.2 (abs_lt.1 (abs_div_adsRad_lt y)).2⟩

theorem inv_adsRad_le_cos (y : EuclideanSpace ℝ (Fin 2)) :
    (adsRad y)⁻¹ ≤ Real.cos (adsPhotonHt y) := by
  have hr := adsRad_pos y
  rw [adsPhotonHt, Real.cos_arcsin]
  refine Real.le_sqrt_of_sq_le ?_
  have h := adsRad_sq_two y
  rw [inv_pow, div_pow, ← sub_nonneg]
  have : 1 - y 0 ^ 2 / adsRad y ^ 2 - (adsRad y ^ 2)⁻¹ = y 1 ^ 2 / adsRad y ^ 2 := by
    field_simp; linarith
  rw [this]; positivity

theorem adsPhotonHt_neg (y : EuclideanSpace ℝ (Fin 2)) : adsPhotonHt (-y) = -adsPhotonHt y := by
  simp [adsPhotonHt, adsRad_neg, neg_div, Real.arcsin_neg]

theorem continuous_adsPhotonHt : Continuous adsPhotonHt := by
  unfold adsPhotonHt
  refine Real.continuous_arcsin.comp (Continuous.div ?_ continuous_adsRad fun y => (adsRad_pos y).ne')
  exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous

theorem adsPhotonHt_smul (s : ℝ) : adsPhotonHt (s • eSp 0) = Real.arctan s := by
  rw [adsPhotonHt, adsRad_smul_eSp, adsPhoton_smul_zero, Real.arctan_eq_arcsin]

/-- The distance on the hemisphere from the points of `c̃`. -/
theorem adsSphDist_adsPhotonPt (s : ℝ) (w : AdSCover 2) :
    adsSphDist (adsPhotonPt s) w = Real.arccos (Real.cos (Real.arctan s) * (adsRad w.space)⁻¹ +
      Real.sin (Real.arctan s) * Real.sin (adsPhotonHt w.space)) := by
  rw [← Real.arccos_cos (adsSphDist_nonneg (adsPhotonPt s) w) (adsSphDist_le_pi _ _)]
  congr 1
  have h : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hr := adsRad_pos w.space
  have hi : inner ℝ (s • eSp 0) w.space = s * w.space 0 := by
    rw [inner_smul_left]; simp [eSp, EuclideanSpace.inner_single_left]
  rw [cos_adsSphDist, sin_adsPhotonHt, Real.cos_arctan, Real.sin_arctan]
  simp only [adsPhotonPt, space_mk, adsRad_smul_eSp]
  rw [hi]
  field_simp

theorem abs_sub_le_adsSphDist (s : ℝ) (w : AdSCover 2) :
    |Real.arctan s - adsPhotonHt w.space| ≤ adsSphDist (adsPhotonPt s) w := by
  have h1 := Real.neg_pi_div_two_lt_arctan s
  have h2 := Real.arctan_lt_pi_div_two s
  obtain ⟨h3, h4⟩ := adsPhotonHt_mem w.space
  have hab : |Real.arctan s - adsPhotonHt w.space| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
  rw [← Real.arccos_cos (abs_nonneg _) hab, adsSphDist_adsPhotonPt]
  refine Real.arccos_le_arccos ?_
  rw [Real.cos_abs, Real.cos_sub]
  have := mul_le_mul_of_nonneg_left (inv_adsRad_le_cos w.space) (Real.cos_arctan_pos s).le
  linarith

/-- **`I⁺(c̃) = {θ > α(y)}`.** -/
theorem mem_iplus_adsPhotonGeod {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iplus ⊤ adsPhotonGeod ↔ adsPhotonHt w.space < w.angle := by
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    have h1 := adsSphDist_lt_of_adsCoverCausality_lt h
    have h2 := abs_sub_le_adsSphDist s w
    have h3 := neg_abs_le (Real.arctan s - adsPhotonHt w.space)
    have h4 : (adsPhotonPt s).angle = Real.arctan s := rfl
    linarith
  · intro h
    obtain ⟨h3, h4⟩ := adsPhotonHt_mem w.space
    set F : ℝ → ℝ := fun a => Real.arccos (Real.cos a * (adsRad w.space)⁻¹ +
      Real.sin a * Real.sin (adsPhotonHt w.space)) + a
    have hF : Continuous F := by
      refine (Real.continuous_arccos.comp ?_).add continuous_id
      exact (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
    have hF0 : F (-(π / 2)) = adsPhotonHt w.space := by
      simp only [F, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [show (0 : ℝ) * (adsRad w.space)⁻¹ + -1 * Real.sin (adsPhotonHt w.space) =
        Real.cos (adsPhotonHt w.space + π / 2) by rw [Real.cos_add_pi_div_two]; ring,
        Real.arccos_cos (by linarith) (by linarith)]
      ring
    have hev : ∀ᶠ a in 𝓝[>] (-(π / 2)), F a < w.angle :=
      nhdsWithin_le_nhds (hF.continuousAt.eventually_lt continuousAt_const (by rw [hF0]; exact h))
    have hev2 : ∀ᶠ a in 𝓝[>] (-(π / 2)), a ∈ Ioo (-(π / 2)) (π / 2) :=
      Ioo_mem_nhdsGT (by linarith [pi_pos])
    obtain ⟨a, ha, ha1, ha2⟩ := (hev.and hev2).exists
    refine ⟨_, ⟨Real.tan a, rfl⟩, adsCoverCausality_lt_of_adsSphDist_lt (fun _ _ _ => trivial) ?_⟩
    rw [adsSphDist_adsPhotonPt]
    have h5 : (adsPhotonPt (Real.tan a)).angle = Real.arctan (Real.tan a) := rfl
    rw [h5, Real.arctan_tan ha1 ha2]
    simp only [F] at ha
    linarith

/-- **`I⁻(c̃) = {θ < α(y)}`.** -/
theorem mem_iminus_adsPhotonGeod {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iminus ⊤ adsPhotonGeod ↔ w.angle < adsPhotonHt w.space := by
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, h⟩
    have h1 := adsSphDist_lt_of_adsCoverCausality_lt h
    rw [adsSphDist_comm] at h1
    have h2 := abs_sub_le_adsSphDist s w
    have h3 := le_abs_self (Real.arctan s - adsPhotonHt w.space)
    have h4 : (adsPhotonPt s).angle = Real.arctan s := rfl
    linarith
  · intro h
    obtain ⟨h3, h4⟩ := adsPhotonHt_mem w.space
    set F : ℝ → ℝ := fun a => a - Real.arccos (Real.cos a * (adsRad w.space)⁻¹ +
      Real.sin a * Real.sin (adsPhotonHt w.space))
    have hF : Continuous F := by
      refine continuous_id.sub (Real.continuous_arccos.comp ?_)
      exact (Real.continuous_cos.mul continuous_const).add (Real.continuous_sin.mul continuous_const)
    have hF0 : F (π / 2) = adsPhotonHt w.space := by
      simp only [F, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [show (0 : ℝ) * (adsRad w.space)⁻¹ + 1 * Real.sin (adsPhotonHt w.space) =
        Real.cos (π / 2 - adsPhotonHt w.space) by rw [Real.cos_pi_div_two_sub]; ring,
        Real.arccos_cos (by linarith) (by linarith)]
      ring
    have hev : ∀ᶠ a in 𝓝[<] (π / 2), w.angle < F a :=
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt hF.continuousAt (by rw [hF0]; exact h))
    have hev2 : ∀ᶠ a in 𝓝[<] (π / 2), a ∈ Ioo (-(π / 2)) (π / 2) :=
      Ioo_mem_nhdsLT (by linarith [pi_pos])
    obtain ⟨a, ha, ha1, ha2⟩ := (hev.and hev2).exists
    refine ⟨_, ⟨Real.tan a, rfl⟩, adsCoverCausality_lt_of_adsSphDist_lt (fun _ _ _ => trivial) ?_⟩
    rw [adsSphDist_comm, adsSphDist_adsPhotonPt]
    have h5 : (adsPhotonPt (Real.tan a)).angle = Real.arctan (Real.tan a) := rfl
    rw [h5, Real.arctan_tan ha1 ha2]
    simp only [F] at ha
    linarith

theorem adsNegLift_injective : Function.Injective (adsNegLift (d := 2)) := by
  obtain ⟨ν, -, hν⟩ := exists_isAdsLift_adsNegLift
  intro a b h
  rw [← hν, ← hν] at h
  exact ν.injective h

/-- Every point is `z⁺` for one `z`. -/
theorem adsNegLift_sub (w : AdSCover 2) : adsNegLift (mk (w.angle - π) (-w.space)) = w :=
  ext_iff'.2 ⟨by simp [adsNegLift], by simp [adsNegLift]⟩

theorem mem_adsConjGeod_iff {c : Set (AdSCover 2)} {w : AdSCover 2} :
    w ∈ adsConjGeod c ↔ mk (w.angle - π) (-w.space) ∈ c := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    have : mk ((adsNegLift z).angle - π) (-(adsNegLift z).space) = z :=
      adsNegLift_injective (adsNegLift_sub _)
    rwa [this]
  · exact fun h => ⟨_, h, adsNegLift_sub w⟩

theorem mem_iplus_adsConjGeod_iff' {c : Set (AdSCover 2)} {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod c) ↔
      mk (w.angle - π) (-w.space) ∈ adsCoverCausality.Iplus ⊤ c := by
  obtain ⟨ν, hν, h⟩ := exists_isAdsLift_adsNegLift
  have e : ∀ A : Set (AdSCover 2), ν '' A = adsConjGeod A := fun A => image_congr fun z _ => h z
  rw [← e, ← hν.image_iplus, e, mem_adsConjGeod_iff]

theorem mem_iminus_adsConjGeod_iff' {c : Set (AdSCover 2)} {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iminus ⊤ (adsConjGeod c) ↔
      mk (w.angle - π) (-w.space) ∈ adsCoverCausality.Iminus ⊤ c := by
  obtain ⟨ν, hν, h⟩ := exists_isAdsLift_adsNegLift
  have e : ∀ A : Set (AdSCover 2), ν '' A = adsConjGeod A := fun A => image_congr fun z _ => h z
  rw [← e, ← hν.image_iminus, e, mem_adsConjGeod_iff]

/-- **`I⁺(c̃₊) = {θ > π − α(y)}`.** -/
theorem mem_iplus_conj_adsPhotonGeod {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod adsPhotonGeod) ↔
      π - adsPhotonHt w.space < w.angle := by
  rw [mem_iplus_adsConjGeod_iff', mem_iplus_adsPhotonGeod, space_mk, angle_mk, adsPhotonHt_neg]
  constructor <;> intro h <;> linarith

/-- **`I⁻(c̃₊) = {θ < π − α(y)}`.** -/
theorem mem_iminus_conj_adsPhotonGeod {w : AdSCover 2} :
    w ∈ adsCoverCausality.Iminus ⊤ (adsConjGeod adsPhotonGeod) ↔
      w.angle < π - adsPhotonHt w.space := by
  rw [mem_iminus_adsConjGeod_iff', mem_iminus_adsPhotonGeod, space_mk, angle_mk, adsPhotonHt_neg]
  constructor <;> intro h <;> linarith

/-- `w ∈ c̃` iff `θ = α(y)` and `y₂ = 0`. -/
theorem mem_adsPhotonGeod_iff {w : AdSCover 2} :
    w ∈ adsPhotonGeod ↔ w.angle = adsPhotonHt w.space ∧ w.space 1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(adsPhotonHt_smul s).symm, adsPhoton_smul_one s⟩
  · rintro ⟨h, h1⟩
    refine ⟨w.space 0, ext_iff'.2 ⟨?_, (adsBTZ_space_eq h1).symm⟩⟩
    rw [h]
    conv_rhs => rw [adsBTZ_space_eq h1]
    exact (adsPhotonHt_smul _).symm

/-- `w ∈ c̃₊` iff `θ = π − α(y)` and `y₂ = 0`. -/
theorem mem_conj_adsPhotonGeod_iff {w : AdSCover 2} :
    w ∈ adsConjGeod adsPhotonGeod ↔ w.angle = π - adsPhotonHt w.space ∧ w.space 1 = 0 := by
  rw [mem_adsConjGeod_iff, mem_adsPhotonGeod_iff, space_mk, angle_mk, adsPhotonHt_neg]
  constructor
  · rintro ⟨h, h1⟩; exact ⟨by linarith, by simpa using h1⟩
  · rintro ⟨h, h1⟩; exact ⟨by linarith, by simpa using h1⟩

/-! ## 2. The region `E = I⁺(c̃) ∩ I⁻(c̃₊)` and its coordinates -/

/-- **The region between `c` and `c₊`**: `I⁺(c) ∩ I⁻(c₊)`. -/
def adsBetween (c : Set (AdSCover 2)) : Set (AdSCover 2) :=
  adsCoverCausality.Iplus ⊤ c ∩ adsCoverCausality.Iminus ⊤ (adsConjGeod c)

/-- **`E = {α(y) < θ < π − α(y)}`.** -/
theorem mem_adsBetween_photon {w : AdSCover 2} :
    w ∈ adsBetween adsPhotonGeod ↔
      adsPhotonHt w.space < w.angle ∧ w.angle < π - adsPhotonHt w.space := by
  rw [adsBetween, mem_inter_iff, mem_iplus_adsPhotonGeod, mem_iminus_conj_adsPhotonGeod]

/-- The coordinate `n = t − y₁`. -/
def adsPhotonN (w : AdSCover 2) : ℝ := (adsCoverMap w).2.1 - w.space 0

theorem adsPhotonN_eq (w : AdSCover 2) :
    adsPhotonN w = adsRad w.space * (Real.sin w.angle - Real.sin (adsPhotonHt w.space)) := by
  have hr := adsRad_pos w.space
  rw [sin_adsPhotonHt, mul_sub, mul_div_cancel₀ _ hr.ne']; rfl

/-- `n = B₋₁(π w, v)`, `B₋₁` the polar form of `x₀² + t² − |y|²`. -/
theorem kPolar_adsPhotonDir (w : AdSCover 2) :
    kPolar (-1) (adsCover w : KAmb 2) adsPhotonDir = adsPhotonN w := by
  simp only [kPolar, minkB_coords, coe_adsCover]
  simp [adsPhotonDir, adsPhotonN, adsCoverMap, eSp]
  ring

theorem continuous_space_apply (i : Fin 2) : Continuous fun w : AdSCover 2 => w.space i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_space

theorem continuous_adsPhotonN : Continuous adsPhotonN :=
  (continuous_snd.fst.comp continuous_adsCoverMap).sub (continuous_space_apply 0)

/-- For `−π/2 ≤ θ ≤ 3π/2`: `n > 0` iff `α < θ < π − α`. -/
theorem adsPhotonN_pos_iff {w : AdSCover 2} (h1 : -(π / 2) ≤ w.angle) (h2 : w.angle ≤ 3 * π / 2) :
    0 < adsPhotonN w ↔ w ∈ adsBetween adsPhotonGeod := by
  have hr := adsRad_pos w.space
  obtain ⟨h3, h4⟩ := adsPhotonHt_mem w.space
  rw [mem_adsBetween_photon, adsPhotonN_eq, mul_pos_iff_of_pos_left hr, sub_pos]
  constructor
  · intro h
    constructor
    · by_contra hn; push Not at hn
      exact absurd h (not_lt.2 (Real.sin_le_sin_of_le_of_le_pi_div_two h1 h4.le hn))
    · by_contra hn; push Not at hn
      rw [← Real.sin_pi_sub w.angle] at h
      exact absurd h (not_lt.2 (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h4.le (by linarith)))
  · rintro ⟨h5, h6⟩
    rcases le_total w.angle (π / 2) with h | h
    · exact Real.sin_lt_sin_of_lt_of_le_pi_div_two h3.le h h5
    · rw [← Real.sin_pi_sub w.angle]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two h3.le (by linarith) (by linarith)

theorem adsBetween_angle {w : AdSCover 2} (hw : w ∈ adsBetween adsPhotonGeod) :
    -(π / 2) < w.angle ∧ w.angle < 3 * π / 2 := by
  obtain ⟨h1, h2⟩ := mem_adsBetween_photon.1 hw
  obtain ⟨h3, h4⟩ := adsPhotonHt_mem w.space
  constructor <;> linarith

theorem adsPhotonN_pos {w : AdSCover 2} (hw : w ∈ adsBetween adsPhotonGeod) : 0 < adsPhotonN w :=
  (adsPhotonN_pos_iff (adsBetween_angle hw).1.le (adsBetween_angle hw).2.le).2 hw

/-- The section of `π` with `−π/2 < θ ≤ 3π/2`. -/
def adsPhotonSec (q : KAmb 2) : AdSCover 2 := mk (π / 2 + Complex.arg ⟨q.2.1, -q.1⟩) q.2.2

theorem adsPhotonSec_angle (q : KAmb 2) :
    -(π / 2) < (adsPhotonSec q).angle ∧ (adsPhotonSec q).angle ≤ 3 * π / 2 := by
  have h1 := Complex.neg_pi_lt_arg ⟨q.2.1, -q.1⟩
  have h2 := Complex.arg_le_pi ⟨q.2.1, -q.1⟩
  constructor
  · show _ < π / 2 + _; linarith
  · show π / 2 + _ ≤ _; linarith

theorem adsCoverMap_adsPhotonSec {q : KAmb 2} (hq : q ∈ kModel (-1) 2) :
    adsCoverMap (adsPhotonSec q) = q := by
  have hr := adsRad_pos q.2.2
  have hq' := fst_sq_add_sq_of_mem hq
  set z : ℂ := ⟨q.2.1, -q.1⟩ with hz
  have hn : ‖z‖ = adsRad q.2.2 := by
    rw [← abs_of_pos hr, ← abs_of_nonneg (norm_nonneg z)]
    refine (sq_eq_sq_iff_abs_eq_abs _ _).1 ?_
    rw [← hq', Complex.sq_norm, Complex.normSq_apply]; simp only [hz]; ring
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hn]; exact hr
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change adsRad q.2.2 * Real.cos (π / 2 + z.arg) = q.1
    rw [add_comm, Real.cos_add_pi_div_two, Complex.sin_arg, hn]
    simp only [hz]; field_simp
  · change adsRad q.2.2 * Real.sin (π / 2 + z.arg) = q.2.1
    rw [add_comm, Real.sin_add_pi_div_two, Complex.cos_arg hz0, hn]
    field_simp
    rfl

/-- `adsPhotonSec` inverts `π` on `−π/2 < θ < 3π/2`. -/
theorem adsPhotonSec_adsCoverMap {w : AdSCover 2} (h1 : -(π / 2) < w.angle)
    (h2 : w.angle ≤ 3 * π / 2) : adsPhotonSec (adsCoverMap w) = w := by
  obtain ⟨h3, h4⟩ := adsPhotonSec_angle (adsCoverMap w)
  have h : adsCover (adsPhotonSec (adsCoverMap w)) = adsCover w :=
    Subtype.ext (adsCoverMap_adsPhotonSec (adsCover w).2)
  obtain ⟨hs, n, hn⟩ := adsCover_eq_iff.1 h
  have hpi := pi_pos
  have hn0 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by
      by_contra hc; push Not at hc; nlinarith
    have a2 : (-1 : ℝ) < n := by
      by_contra hc; push Not at hc; nlinarith
    have b1 : n < 1 := by exact_mod_cast a1
    have b2 : -1 < n := by exact_mod_cast a2
    omega
  rw [hn0] at hn
  exact ext_iff'.2 ⟨by simpa using hn.symm, hs⟩

theorem continuousAt_adsPhotonSec {q : KAmb 2} (hq : 0 < q.2.1 ∨ q.1 ≠ 0) :
    ContinuousAt adsPhotonSec q := by
  have hf : Continuous fun q : KAmb 2 => (⟨q.2.1, -q.1⟩ : ℂ) := by
    have : (fun q : KAmb 2 => (⟨q.2.1, -q.1⟩ : ℂ)) =
        fun q => (q.2.1 : ℂ) + ((-q.1 : ℝ) : ℂ) * Complex.I := by
      funext q; apply Complex.ext <;> simp
    rw [this]; fun_prop
  have ha : ContinuousAt (fun q : KAmb 2 => Complex.arg ⟨q.2.1, -q.1⟩) q :=
    (Complex.continuousAt_arg (x := ⟨q.2.1, -q.1⟩) (by
      rw [Complex.mem_slitPlane_iff]
      rcases hq with h | h
      · exact Or.inl h
      · exact Or.inr (neg_ne_zero.2 h))).comp (f := fun q : KAmb 2 => (⟨q.2.1, -q.1⟩ : ℂ)) hf.continuousAt
  exact continuous_mk.continuousAt.comp ((continuousAt_const.add ha).prodMk
    continuous_snd.snd.continuousAt)

/-- The slope `a = y₂/n` of a point of `E`. -/
def adsPhotonSlope (w : AdSCover 2) : ℝ := w.space 1 / adsPhotonN w

/-- The ambient point of coordinates `(x₀, n, a)`. -/
def adsPhotonAmb (p : ℝ × ℝ × ℝ) : KAmb 2 :=
  (p.1, mink3 (((1 - p.1 ^ 2 + p.2.2 ^ 2 * p.2.1 ^ 2) / p.2.1 + p.2.1) / 2)
    (((1 - p.1 ^ 2 + p.2.2 ^ 2 * p.2.1 ^ 2) / p.2.1 - p.2.1) / 2) (p.2.2 * p.2.1))

theorem mem_kModel_coords (q : KAmb 2) : q ∈ kModel (-1) 2 ↔
    q.1 ^ 2 + q.2.1 ^ 2 = 1 + q.2.2 0 ^ 2 + q.2.2 1 ^ 2 := by
  rw [mem_kModel_neg_one_two_iff, adsRad_sq_two]

theorem adsPhotonAmb_mem {p : ℝ × ℝ × ℝ} (hp : p.2.1 ≠ 0) : adsPhotonAmb p ∈ kModel (-1) 2 := by
  rw [mem_kModel_coords]
  simp only [adsPhotonAmb, mink3_fst, mink3_snd_zero, mink3_snd_one]
  field_simp; ring

/-- The point of `E` of coordinates `(x₀, n, a)`. -/
def adsPhotonLift (p : ℝ × ℝ × ℝ) : AdSCover 2 := adsPhotonSec (adsPhotonAmb p)

theorem adsPhotonLift_spec {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    adsPhotonLift p ∈ adsBetween adsPhotonGeod ∧ (adsCoverMap (adsPhotonLift p)).1 = p.1 ∧
      adsPhotonN (adsPhotonLift p) = p.2.1 ∧ adsPhotonSlope (adsPhotonLift p) = p.2.2 := by
  have h := adsCoverMap_adsPhotonSec (adsPhotonAmb_mem hp.ne')
  have hN : adsPhotonN (adsPhotonLift p) = p.2.1 := by
    change (adsCoverMap (adsPhotonSec (adsPhotonAmb p))).2.1 - (adsPhotonAmb p).2.2 0 = _
    rw [h]; simp only [adsPhotonAmb, mink3_fst, mink3_snd_zero]; ring
  obtain ⟨h1, h2⟩ := adsPhotonSec_angle (adsPhotonAmb p)
  refine ⟨(adsPhotonN_pos_iff h1.le h2).1 (hN ▸ hp), ?_, hN, ?_⟩
  · change (adsCoverMap (adsPhotonSec (adsPhotonAmb p))).1 = _
    rw [h]; rfl
  · rw [adsPhotonSlope, hN]
    change (adsPhotonAmb p).2.2 1 / _ = _
    simp only [adsPhotonAmb, mink3_snd_one]; field_simp

/-- **Every point of `E` is the point of its coordinates.** -/
theorem adsPhotonLift_coord {w : AdSCover 2} (hw : w ∈ adsBetween adsPhotonGeod) :
    adsPhotonLift ((adsCoverMap w).1, adsPhotonN w, adsPhotonSlope w) = w := by
  have hn := adsPhotonN_pos hw
  have hq := (mem_kModel_coords _).1 (adsCoverMap_mem w)
  have e : adsPhotonAmb ((adsCoverMap w).1, adsPhotonN w, adsPhotonSlope w) = adsCoverMap w := by
    have hs : adsPhotonSlope w * adsPhotonN w = (adsCoverMap w).2.2 1 := div_mul_cancel₀ _ hn.ne'
    have hn' : adsPhotonN w = (adsCoverMap w).2.1 - (adsCoverMap w).2.2 0 := rfl
    have hm : (1 - (adsCoverMap w).1 ^ 2 + adsPhotonSlope w ^ 2 * adsPhotonN w ^ 2) / adsPhotonN w =
        (adsCoverMap w).2.1 + (adsCoverMap w).2.2 0 := by
      rw [div_eq_iff hn.ne', ← mul_pow, hs, hn']; linarith
    refine kAmb2_ext rfl ?_ ?_ ?_
    · simp only [adsPhotonAmb, mink3_fst]; rw [hm, hn']; ring
    · simp only [adsPhotonAmb, mink3_snd_zero]; rw [hm, hn']; ring
    · simp only [adsPhotonAmb, mink3_snd_one]; exact hs
  rw [adsPhotonLift, e]
  exact adsPhotonSec_adsCoverMap (adsBetween_angle hw).1 (adsBetween_angle hw).2.le

theorem continuousOn_adsPhotonLift : ContinuousOn adsPhotonLift {p | 0 < p.2.1} := by
  rintro p (hp : 0 < p.2.1)
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt adsPhotonAmb p := by
    have hd : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
        (1 - p.1 ^ 2 + p.2.2 ^ 2 * p.2.1 ^ 2) / p.2.1) p :=
      ContinuousAt.div (by fun_prop) (by fun_prop) hp.ne'
    have hG : Continuous fun u : ℝ × ℝ × ℝ × ℝ =>
        ((u.1, mink3 ((u.2.1 + u.2.2.1) / 2) ((u.2.1 - u.2.2.1) / 2) (u.2.2.2 * u.2.2.1)) : KAmb 2) :=
      continuous_fst.prodMk (continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop))
    exact hG.continuousAt.comp (f := fun p : ℝ × ℝ × ℝ =>
      (p.1, (1 - p.1 ^ 2 + p.2.2 ^ 2 * p.2.1 ^ 2) / p.2.1, p.2.1, p.2.2))
      (continuousAt_fst.prodMk (hd.prodMk (by fun_prop)))
  refine ContinuousAt.comp (continuousAt_adsPhotonSec ?_) h1
  by_cases h0 : p.1 = 0
  · left
    simp only [adsPhotonAmb, mink3_fst, h0]
    positivity
  · exact Or.inr h0

/-- **Every part `{a ∈ A}` of `E`, `A` preconnected, is preconnected.** -/
theorem isPreconnected_adsPhotonSlope {A : Set ℝ} (hA : IsPreconnected A) :
    IsPreconnected {w | w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ A} := by
  have e : {w | w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ A} =
      adsPhotonLift '' (univ ×ˢ Ioi 0 ×ˢ A) := by
    ext w
    constructor
    · rintro ⟨hw, hs⟩
      exact ⟨((adsCoverMap w).1, adsPhotonN w, adsPhotonSlope w), ⟨trivial, adsPhotonN_pos hw, hs⟩,
        adsPhotonLift_coord hw⟩
    · rintro ⟨p, ⟨-, hp, hs⟩, rfl⟩
      obtain ⟨h1, -, -, h2⟩ := adsPhotonLift_spec hp
      exact ⟨h1, by rw [h2]; exact hs⟩
  rw [e]
  exact (isPreconnected_univ.prod (isPreconnected_Ioi.prod hA)).image _
    (continuousOn_adsPhotonLift.mono fun p hp => hp.2.1)

theorem continuousOn_adsPhotonSlope : ContinuousOn adsPhotonSlope (adsBetween adsPhotonGeod) :=
  (continuous_space_apply 1).continuousOn.div continuous_adsPhotonN.continuousOn
    fun _ hw => (adsPhotonN_pos hw).ne'

theorem isOpen_adsBetween_photon : IsOpen (adsBetween adsPhotonGeod) := by
  have e : adsBetween adsPhotonGeod = {w | adsPhotonHt w.space < w.angle} ∩
      {w | w.angle < π - adsPhotonHt w.space} := by
    ext w; exact mem_adsBetween_photon
  have hα := continuous_adsPhotonHt.comp (continuous_space (d := 2))
  rw [e]
  exact (isOpen_lt hα continuous_angle).inter (isOpen_lt continuous_angle (continuous_const.sub hα))

/-! ## 3. The time-like planes `Q_a` through `c̃` and the leaves `P_a = Q_a ∩ E` -/

/-- The linear form `y₂ − a (t − y₁)`. -/
def adsPhotonForm (a : ℝ) : KAmb 2 →ₗ[ℝ] ℝ where
  toFun w := w.2.2 1 - a * (w.2.1 - w.2.2 0)
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply]; ring
  map_smul' c w := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **The 3-plane `Q_a = {y₂ = a (t − y₁)}`.** -/
def adsPhotonPlane (a : ℝ) : Submodule ℝ (KAmb 2) := LinearMap.ker (adsPhotonForm a)

theorem mem_adsPhotonPlane {a : ℝ} {w : KAmb 2} :
    w ∈ adsPhotonPlane a ↔ w.2.2 1 = a * (w.2.1 - w.2.2 0) := sub_eq_zero

theorem adsPhotonPlane_injective : Function.Injective adsPhotonPlane := by
  intro a b h
  have h1 : ((0 : ℝ), mink3 1 0 a) ∈ adsPhotonPlane a := by simp [mem_adsPhotonPlane]
  rw [h, mem_adsPhotonPlane] at h1
  simpa using h1

theorem adsPhotonGeod_subset_iff {V : Submodule ℝ (KAmb 2)} :
    (∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) V) ↔
      kBase 2 ∈ V ∧ adsPhotonDir ∈ V := by
  constructor
  · intro h
    have h0 := (h _ ⟨0, rfl⟩).2
    have h1 := (h _ ⟨1, rfl⟩).2
    rw [coe_adsCover, adsCoverMap_adsPhotonPt] at h0 h1
    have h0' : kBase 2 ∈ V := by simpa using h0
    refine ⟨h0', ?_⟩
    have := V.sub_mem h1 h0'
    simpa using this
  · rintro ⟨h0, h1⟩ _ ⟨s, rfl⟩
    refine ⟨(adsCover _).2, ?_⟩
    rw [coe_adsCover, adsCoverMap_adsPhotonPt]
    exact V.add_mem h0 (V.smul_mem _ h1)

/-- **`Q_a` is a time-like totally geodesic plane containing `c̃`.** -/
theorem adsPhotonPlane_spec (a : ℝ) :
    finrank ℝ (adsPhotonPlane a) = 3 ∧ IsKTotGeodPlane (-1) (kSection (-1) (adsPhotonPlane a)) ∧
      IsKTimelikeTGPlane (-1) (adsPhotonPlane a) ∧
      ∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) (adsPhotonPlane a) := by
  have hrange : LinearMap.range (adsPhotonForm a) = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨((0 : ℝ), mink3 0 0 c), ?_⟩
    change (mink3 0 0 c).2 1 - a * ((mink3 0 0 c).1 - (mink3 0 0 c).2 0) = c
    simp
  have h3 : finrank ℝ (adsPhotonPlane a) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (adsPhotonForm a)
    rw [hrange, finrank_top, Module.finrank_self, finrank_kAmb_two] at h
    change finrank ℝ (LinearMap.ker (adsPhotonForm a)) = 3
    omega
  have hb : kBase 2 ∈ adsPhotonPlane a := by simp [mem_adsPhotonPlane, kBase]
  have hd : adsPhotonDir ∈ adsPhotonPlane a := by simp [mem_adsPhotonPlane, adsPhotonDir, eSp]
  refine ⟨h3, ⟨_, h3, ⟨_, kBase_mem _, hb⟩, rfl⟩, ?_, adsPhotonGeod_subset_iff.2 ⟨hb, hd⟩⟩
  refine ((kTGPlane_type_iff (by norm_num) ⟨kBase_mem _, hb⟩).2).2
    ⟨((0 : ℝ), mink3 (1 + a ^ 2 / 2) (a ^ 2 / 2) a), mem_kTangentAt.2 ⟨?_, by simp⟩, ?_⟩
  · simp [mem_adsPhotonPlane]
  · rw [kMetric_neg_one]
    simp only [minkQ_coords, mink3_fst, mink3_snd_zero, mink3_snd_one]
    nlinarith

/-- **Every time-like totally geodesic plane containing `c̃` is `Q_a` for exactly one `a`.** -/
theorem eq_adsPhotonPlane {V : Submodule ℝ (KAmb 2)} (h3 : finrank ℝ V = 3)
    (hT : IsKTimelikeTGPlane (-1) V)
    (hc : ∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) V) :
    ∃! a : ℝ, V = adsPhotonPlane a := by
  obtain ⟨h0, h1⟩ := adsPhotonGeod_subset_iff.1 hc
  obtain ⟨v, hv, hneg⟩ := ((kTGPlane_type_iff (by norm_num) ⟨kBase_mem _, h0⟩).2).1 hT
  obtain ⟨hvV, hv0⟩ := mem_kTangentAt.1 hv
  rw [kMetric_neg_one, minkQ_coords] at hneg
  rw [kPolar_kBase] at hv0
  have hlt : V < ⊤ := lt_top_iff_ne_top.2 fun h => by
    rw [h, finrank_top, finrank_kAmb_two] at h3; omega
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top V hlt
  have key : ∀ w : KAmb 2, f w = (w.2.1 - w.2.2 0) * f ((0 : ℝ), mink3 1 0 0) +
      w.2.2 1 * f ((0 : ℝ), mink3 0 0 1) := by
    intro w
    have e : w = w.1 • kBase 2 + w.2.2 0 • adsPhotonDir +
        (w.2.1 - w.2.2 0) • (((0 : ℝ), mink3 1 0 0) : KAmb 2) +
        w.2.2 1 • (((0 : ℝ), mink3 0 0 1) : KAmb 2) := by
      refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, eSp]
    have k0 : f (kBase 2) = 0 := hf h0
    have k1 : f adsPhotonDir = 0 := hf h1
    conv_lhs => rw [e]
    simp only [map_add, map_smul, k0, k1, smul_eq_mul]
    ring
  set β := f ((0 : ℝ), mink3 1 0 0)
  set γ := f ((0 : ℝ), mink3 0 0 1)
  have hvf : (v.2.1 - v.2.2 0) * β + v.2.2 1 * γ = 0 := by rw [← key]; exact hf hvV
  have hγ : γ ≠ 0 := by
    intro hγ
    rw [hγ, mul_zero, add_zero] at hvf
    rcases mul_eq_zero.1 hvf with h | h
    · have : v.2.1 = v.2.2 0 := by linarith
      rw [this] at hneg; nlinarith [sq_nonneg (v.2.2 1), sq_nonneg v.1]
    · exact hf0 (LinearMap.ext fun w => by rw [key, h, hγ]; simp)
  have hV : V = adsPhotonPlane (-β / γ) := by
    refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_)
      (h3.trans (adsPhotonPlane_spec _).1.symm)
    have : (w.2.1 - w.2.2 0) * β + w.2.2 1 * γ = 0 := by rw [← key]; exact hf hw
    rw [mem_adsPhotonPlane]; field_simp; linarith
  exact ⟨_, hV, fun b hb => adsPhotonPlane_injective (hb.symm.trans hV)⟩

/-- **The leaf `P = π⁻¹(V) ∩ I⁺(c) ∩ I⁻(c₊)`** of a plane `V`. -/
def adsLineLeaf (c : Set (AdSCover 2)) (V : Submodule ℝ (KAmb 2)) : Set (AdSCover 2) :=
  {w | (adsCover w : KAmb 2) ∈ V} ∩ adsBetween c

theorem mem_adsLineLeaf_photon {a : ℝ} {w : AdSCover 2} :
    w ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane a) ↔
      w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w = a := by
  rw [adsLineLeaf, mem_inter_iff, and_comm, mem_setOf_eq, mem_adsPhotonPlane]
  refine and_congr_right fun hw => ?_
  rw [adsPhotonSlope, div_eq_iff (adsPhotonN_pos hw).ne']; rfl

/-- `P_a ≃ₜ ℝ × ]0, ∞[` by `(x₀, n)`. -/
def adsPhotonLeafHomeo (a : ℝ) :
    adsLineLeaf adsPhotonGeod (adsPhotonPlane a) ≃ₜ ℝ × Ioi (0 : ℝ) where
  toFun w := ((adsCoverMap w.1).1, ⟨adsPhotonN w.1, adsPhotonN_pos w.2.2⟩)
  invFun p := ⟨adsPhotonLift (p.1, p.2.1, a), by
    obtain ⟨h1, -, -, h2⟩ := adsPhotonLift_spec (p := (p.1, p.2.1, a)) p.2.2
    exact mem_adsLineLeaf_photon.2 ⟨h1, h2⟩⟩
  left_inv w := Subtype.ext (by
    have h := mem_adsLineLeaf_photon.1 w.2
    have := adsPhotonLift_coord h.1
    rw [h.2] at this; exact this)
  right_inv p := by
    obtain ⟨-, h1, h2, -⟩ := adsPhotonLift_spec (p := (p.1, p.2.1, a)) p.2.2
    exact Prod.ext h1 (Subtype.ext h2)
  continuous_toFun := (continuous_fst.comp (continuous_adsCoverMap.comp
    continuous_subtype_val)).prodMk ((continuous_adsPhotonN.comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuousOn_adsPhotonLift.comp_continuous
      (f := fun p : ℝ × Ioi (0 : ℝ) => (p.1, p.2.1, a)) (by fun_prop) fun p => p.2.2) _

/-- **`E` is the union of the leaves.** -/
theorem iUnion_adsLineLeaf_photon :
    ⋃ a, adsLineLeaf adsPhotonGeod (adsPhotonPlane a) = adsBetween adsPhotonGeod := by
  ext w
  simp only [mem_iUnion, mem_adsLineLeaf_photon]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

/-! ## 4. The parabolic group `U_s` -/

/-- **The parabolic isometry `γ_s = diag(1, A_s)`**, `A_s` the null rotation about `v`. -/
def adsPhotonLor (s : ℝ) : Causal.Flat.lorentz 2 :=
  ⟨Causal.Flat.stdNullRot (d := 2) (i := 0) (j := 1) (by decide) (-s),
    Causal.Flat.stdNullRot_mem_lorentz _ _⟩

theorem adsPhotonLor_apply (s : ℝ) (v : Causal.Minkowski 2) :
    (adsPhotonLor s : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) v =
      mink3 (v.1 + s * v.2 1 + s ^ 2 / 2 * (v.1 - v.2 0))
        (v.2 0 + s * v.2 1 + s ^ 2 / 2 * (v.1 - v.2 0)) (v.2 1 + s * (v.1 - v.2 0)) := by
  change Causal.Flat.nullRotLin _ _ (-s) v = _
  rw [Causal.Flat.nullRotLin_apply]
  refine mink3_ext ?_ ?_ ?_ <;>
  simp [minkB_coords, Causal.Flat.timeUnit, Causal.Flat.spaceUnit] <;> ring

/-- `A_s` is parabolic for `s ≠ 0`. -/
theorem adsPhotonLor_isParabolic {s : ℝ} (hs : s ≠ 0) :
    Causal.Flat.IsParabolic (adsPhotonLor s : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) :=
  Causal.Flat.stdNullRot_isParabolic (by decide) (neg_ne_zero.2 hs)

/-- `γ_s ∈ G₋₁`. -/
def adsPhotonGamma (s : ℝ) : kGroup (-1) 2 := kLinGroup (-1) 2 (adsPhotonLor s)

theorem adsPhotonGamma_apply (s : ℝ) (q : KAmb 2) :
    (adsPhotonGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) q =
      (q.1, mink3 (q.2.1 + s * q.2.2 1 + s ^ 2 / 2 * (q.2.1 - q.2.2 0))
        (q.2.2 0 + s * q.2.2 1 + s ^ 2 / 2 * (q.2.1 - q.2.2 0))
        (q.2.2 1 + s * (q.2.1 - q.2.2 0))) := by
  rw [adsPhotonGamma, kLinGroup_apply, adsPhotonLor_apply]

theorem adsPhotonGamma_add (s t : ℝ) :
    adsPhotonGamma (s + t) = adsPhotonGamma s * adsPhotonGamma t := by
  refine kGroup_ext fun q => ?_
  rw [kGroup_mul_apply, adsPhotonGamma_apply, adsPhotonGamma_apply, adsPhotonGamma_apply]
  refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp <;> ring

theorem adsPhotonGamma_zero : adsPhotonGamma 0 = 1 := by
  refine kGroup_ext fun q => ?_
  rw [adsPhotonGamma_apply]
  refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp

theorem adsPhotonGamma_injective : Function.Injective adsPhotonGamma := by
  intro s t h
  have h1 := congrArg (fun g : kGroup (-1) 2 =>
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), mink3 1 0 0)).2.2 1) h
  simpa [adsPhotonGamma_apply] using h1

theorem adsPhotonGamma_fix (s : ℝ) :
    (adsPhotonGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 ∧
      (adsPhotonGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsPhotonDir = adsPhotonDir := by
  constructor <;> rw [adsPhotonGamma_apply] <;> refine kAmb2_ext rfl ?_ ?_ ?_ <;>
  simp [kBase, adsPhotonDir, eSp]

/-- **The elements of `G₋₁` fixing `p₀` and `v` are the `γ_s`.** -/
theorem exists_adsPhotonGamma_of_fix {γ : kGroup (-1) 2}
    (h0 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2)
    (h1 : (γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsPhotonDir = adsPhotonDir) : ∃! s : ℝ, γ = adsPhotonGamma s := by
  obtain ⟨A, hA, h⟩ := exists_kLin_of_mem_kStab (κ := -1) (mem_kStab_iff.2 ⟨γ.2, h0⟩)
  rw [h, adsPhotonDir, kLin_apply] at h1
  have h2 : A ((1 : ℝ), eSp 0) = ((1 : ℝ), eSp 0) := congrArg Prod.snd h1
  have h3 : A ((PosposLink.xPt : HS 2) : Causal.Minkowski 2) =
      ((PosposLink.xPt : HS 2) : Causal.Minkowski 2) := by
    have e : ((PosposLink.xPt : HS 2) : Causal.Minkowski 2) =
        (-1 : ℝ) • (((1 : ℝ), eSp 0) : Causal.Minkowski 2) := by
      rw [PosposLink.coe_xPt]; refine mink3_ext ?_ ?_ ?_ <;> simp [eSp]
    rw [e, map_smul, h2]
  obtain ⟨u, hu⟩ := GammaP.exists_eq_nullBoost (PosposLink.minkQ_neg_u PosposGlue.baseU)
    (⟨⟨A, hA⟩, h3⟩ : GammaP PosposLink.xPt)
  have hu2 := PosposLink.gammaPar_eq_nullBoost (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hu2
  have h4 : A = ((PosposGlue.parab (u / 2) : Causal.Flat.lorentz 2) :
      Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) :=
    congrArg (fun B : GammaP PosposLink.xPt => ((B : Causal.Flat.lorentz 2) :
      Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)) (hu.trans hu2.symm)
  have hg : γ = adsPhotonGamma (-u) := by
    refine kGroup_ext fun q => ?_
    rw [h, kLin_apply, h4, PosposLink.parab_apply, adsPhotonGamma_apply]
    refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp <;> ring
  exact ⟨_, hg, fun t ht => adsPhotonGamma_injective (ht.symm.trans hg)⟩

theorem adsPhotonU_exists (s : ℝ) : ∃ φ : AdSCover 2 ≃ₜ AdSCover 2,
    IsAdsLift (adsPhotonGamma s) φ ∧ φ (adsCentre 0) = adsCentre 0 :=
  exists_isAdsLift _ (Subtype.ext (by
    show _ = (adsPhotonGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCover (adsCentre 0 : AdSCover 2) : KAmb 2)
    rw [adsCover_adsCentre_zero, (adsPhotonGamma_fix s).1]))

/-- **The isometry `U_s` of `ũAdS₃`**: the lift of `γ_s` fixing the base point. -/
def adsPhotonU (s : ℝ) : AdSCover 2 ≃ₜ AdSCover 2 := (adsPhotonU_exists s).choose

theorem isAdsLift_adsPhotonU (s : ℝ) : IsAdsLift (adsPhotonGamma s) (adsPhotonU s) :=
  (adsPhotonU_exists s).choose_spec.1

theorem adsPhotonU_centre (s : ℝ) : adsPhotonU s (adsCentre 0) = adsCentre 0 :=
  (adsPhotonU_exists s).choose_spec.2

theorem adsPhotonU_add (s t : ℝ) (w : AdSCover 2) :
    adsPhotonU (s + t) w = adsPhotonU s (adsPhotonU t w) := by
  have h := (isAdsLift_adsPhotonU t).trans (isAdsLift_adsPhotonU s)
  rw [← adsPhotonGamma_add] at h
  exact DFunLike.congr_fun ((isAdsLift_adsPhotonU (s + t)).eq_of_apply_eq h (z := adsCentre 0)
    (by rw [Homeomorph.trans_apply, adsPhotonU_centre, adsPhotonU_centre, adsPhotonU_centre])) w

theorem adsPhotonU_zero (w : AdSCover 2) : adsPhotonU 0 w = w := by
  have h := isAdsLift_adsPhotonU 0
  rw [adsPhotonGamma_zero] at h
  rw [h.eq_refl_of_fix (adsPhotonU_centre 0)]; rfl

/-- A lift of `γ_s` fixing one point of `c̃` fixes `c̃` pointwise. -/
theorem IsAdsLift.fix_adsPhotonGeod {s : ℝ} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift (adsPhotonGamma s) φ) (h0 : φ (adsCentre 0) = adsCentre 0) :
    ∀ w ∈ adsPhotonGeod, φ w = w := by
  have hc : Continuous fun u => φ (adsPhotonPt u) := φ.continuous.comp continuous_adsPhotonPt
  have h := isCoveringMap_adsCover.eq_of_comp_eq hc continuous_adsPhotonPt (funext fun u => by
    show adsCover (φ (adsPhotonPt u)) = adsCover (adsPhotonPt u)
    refine Subtype.ext ?_
    rw [hφ.coe, coe_adsCover, adsCoverMap_adsPhotonPt, map_add, map_smul,
      (adsPhotonGamma_fix s).1, (adsPhotonGamma_fix s).2]) 0 (by
        show φ (adsPhotonPt 0) = adsPhotonPt 0
        rw [adsPhotonPt_zero, h0])
  rintro _ ⟨u, rfl⟩
  exact congrFun h u

theorem adsPhotonU_fix {s : ℝ} {w : AdSCover 2} (hw : w ∈ adsPhotonGeod) : adsPhotonU s w = w :=
  (isAdsLift_adsPhotonU s).fix_adsPhotonGeod (adsPhotonU_centre s) w hw

/-- **The lifts of elements of `G₋₁` that fix `c̃` pointwise are the `U_s`.** -/
theorem exists_eq_adsPhotonU {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ)
    (hfix : ∀ w ∈ adsPhotonGeod, φ w = w) : ∃! s : ℝ, φ = adsPhotonU s := by
  have key : ∀ u, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2 + u • adsPhotonDir) =
      kBase 2 + u • adsPhotonDir := fun u => by
    rw [← adsCoverMap_adsPhotonPt, ← coe_adsCover, ← hφ.coe, hfix _ ⟨u, rfl⟩]
  have h0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by simpa using key 0
  have h1 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsPhotonDir = adsPhotonDir := by
    have := key 1
    rw [map_add, h0, one_smul] at this
    exact add_left_cancel this
  obtain ⟨s, rfl, -⟩ := exists_adsPhotonGamma_of_fix h0 h1
  have hc : adsCentre 0 ∈ adsPhotonGeod := ⟨0, adsPhotonPt_zero⟩
  refine ⟨s, hφ.eq_of_apply_eq (isAdsLift_adsPhotonU s) (z := adsCentre 0)
    (by rw [hfix _ hc, adsPhotonU_centre]), fun t ht => ?_⟩
  exact adsPhotonGamma_injective ((isAdsLift_adsPhotonU t).gElt_unique (ht ▸ hφ))

/-- **`γ_s Q_a = Q_{a+s}`.** -/
theorem kMap_adsPhotonGamma_plane (s a : ℝ) :
    kMap (adsPhotonGamma s) (adsPhotonPlane a) = adsPhotonPlane (a + s) := by
  refine Submodule.eq_of_le_of_finrank_eq ?_
    (by rw [finrank_kMap, (adsPhotonPlane_spec a).1, (adsPhotonPlane_spec _).1])
  rintro _ ⟨q, hq, rfl⟩
  have hq' := mem_adsPhotonPlane.1 hq
  change (adsPhotonGamma s : KAmb 2 ≃ₗ[ℝ] KAmb 2) q ∈ _
  rw [mem_adsPhotonPlane, adsPhotonGamma_apply]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  rw [hq']; ring

/-! ## 5. The closure and the frontier of the leaves -/

theorem adsPhotonN_eq_zero {w : AdSCover 2}
    (h : w.angle = adsPhotonHt w.space ∨ w.angle = π - adsPhotonHt w.space) : adsPhotonN w = 0 := by
  rw [adsPhotonN_eq]
  rcases h with h | h <;> rw [h]
  · simp
  · rw [Real.sin_pi_sub]; simp

/-- The closed set `{α ≤ θ ≤ π − α, a₁ n ≤ y₂ ≤ a₂ n}`. -/
def adsPhotonHull (a₁ a₂ : ℝ) : Set (AdSCover 2) :=
  {w | adsPhotonHt w.space ≤ w.angle ∧ w.angle ≤ π - adsPhotonHt w.space ∧
    a₁ * adsPhotonN w ≤ w.space 1 ∧ w.space 1 ≤ a₂ * adsPhotonN w}

theorem isClosed_adsPhotonHull (a₁ a₂ : ℝ) : IsClosed (adsPhotonHull a₁ a₂) := by
  have hα := continuous_adsPhotonHt.comp (continuous_space (d := 2))
  have hn := continuous_adsPhotonN
  have hy := continuous_space_apply 1
  exact (isClosed_le hα continuous_angle).inter ((isClosed_le continuous_angle
    (continuous_const.sub hα)).inter ((isClosed_le (continuous_const.mul hn) hy).inter
      (isClosed_le hy (continuous_const.mul hn))))

theorem mem_adsPhotonHull_iff {a₁ a₂ : ℝ} {w : AdSCover 2} : w ∈ adsPhotonHull a₁ a₂ ↔
    (w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ Icc a₁ a₂) ∨
      w ∈ adsPhotonGeod ∪ adsConjGeod adsPhotonGeod := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hE : w ∈ adsBetween adsPhotonGeod
    · have hn := adsPhotonN_pos hE
      exact Or.inl ⟨hE, (le_div_iff₀ hn).2 h3, (div_le_iff₀ hn).2 h4⟩
    · right
      have hor : w.angle = adsPhotonHt w.space ∨ w.angle = π - adsPhotonHt w.space := by
        rw [mem_adsBetween_photon, not_and_or, not_lt, not_lt] at hE
        rcases hE with h | h
        · exact Or.inl (le_antisymm h h1)
        · exact Or.inr (le_antisymm h2 h)
      have hy : w.space 1 = 0 := by
        rw [adsPhotonN_eq_zero hor, mul_zero] at h3 h4; exact le_antisymm h4 h3
      rcases hor with h | h
      · exact Or.inl (mem_adsPhotonGeod_iff.2 ⟨h, hy⟩)
      · exact Or.inr (mem_conj_adsPhotonGeod_iff.2 ⟨h, hy⟩)
  · rintro (⟨hE, h1, h2⟩ | h)
    · have hn := adsPhotonN_pos hE
      obtain ⟨h3, h4⟩ := mem_adsBetween_photon.1 hE
      exact ⟨h3.le, h4.le, (le_div_iff₀ hn).1 h1, (div_le_iff₀ hn).1 h2⟩
    · have hα := adsPhotonHt_mem w.space
      rcases h with h | h
      · obtain ⟨h, hy⟩ := mem_adsPhotonGeod_iff.1 h
        refine ⟨h.ge, by linarith, ?_, ?_⟩ <;> rw [adsPhotonN_eq_zero (Or.inl h), hy, mul_zero]
      · obtain ⟨h, hy⟩ := mem_conj_adsPhotonGeod_iff.1 h
        refine ⟨by linarith, h.le, ?_, ?_⟩ <;> rw [adsPhotonN_eq_zero (Or.inr h), hy, mul_zero]

/-- A point over `(σ, (s, (s, 0)))`, `σ = ±1`, is a limit of points of `P_a`. -/
theorem mem_closure_leaf_aux (a : ℝ) {σ s : ℝ} (hσ : σ ^ 2 = 1) {z : AdSCover 2}
    (hz : adsCoverMap z = (σ, mink3 s s 0)) (h1 : -(π / 2) < z.angle) (h2 : z.angle ≤ 3 * π / 2) :
    z ∈ closure (adsLineLeaf adsPhotonGeod (adsPhotonPlane a)) := by
  set q : ℝ → KAmb 2 := fun ε => (σ * √(1 - 2 * s * ε + a ^ 2 * ε ^ 2),
    mink3 (s + ε / 2) (s - ε / 2) (a * ε)) with hq
  have hqc : Continuous q :=
    (by fun_prop : Continuous fun ε : ℝ => σ * √(1 - 2 * s * ε + a ^ 2 * ε ^ 2)).prodMk
      (continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop))
  have hq0 : q 0 = adsCoverMap z := by rw [hz]; simp [hq]
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hc : ContinuousAt (fun ε => adsPhotonSec (q ε)) 0 :=
    ContinuousAt.comp (f := q) (g := adsPhotonSec) (continuousAt_adsPhotonSec (Or.inr (by
      rw [hq0, hz]; exact hσ0))) hqc.continuousAt
  have ht : Tendsto (fun ε => adsPhotonSec (q ε)) (𝓝[>] 0) (𝓝 z) := by
    have := hc.tendsto
    rw [hq0, adsPhotonSec_adsCoverMap h1 h2] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < 1 - 2 * s * ε + a ^ 2 * ε ^ 2 :=
    nhdsWithin_le_nhds ((by fun_prop : Continuous fun ε : ℝ =>
      1 - 2 * s * ε + a ^ 2 * ε ^ 2).continuousAt.eventually_const_lt (by norm_num))
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [hr, self_mem_nhdsWithin] with ε hε (hε0 : 0 < ε)
  have hX : q ε ∈ kModel (-1) 2 := by
    rw [mem_kModel_coords]
    simp only [hq, mink3_fst, mink3_snd_zero, mink3_snd_one]
    rw [mul_pow, hσ, Real.sq_sqrt hε.le]; ring
  have hs := adsCoverMap_adsPhotonSec hX
  have hN : adsPhotonN (adsPhotonSec (q ε)) = ε := by
    change (adsCoverMap (adsPhotonSec (q ε))).2.1 - (q ε).2.2 0 = ε
    rw [hs]; simp only [hq, mink3_fst, mink3_snd_zero]; ring
  obtain ⟨h3, h4⟩ := adsPhotonSec_angle (q ε)
  refine mem_adsLineLeaf_photon.2 ⟨(adsPhotonN_pos_iff h3.le h4).1 (by rw [hN]; exact hε0), ?_⟩
  rw [adsPhotonSlope, hN]
  change (q ε).2.2 1 / ε = a
  simp only [hq, mink3_snd_one]; field_simp

theorem lines_subset_closure_leaf (a : ℝ) : adsPhotonGeod ∪ adsConjGeod adsPhotonGeod ⊆
    closure (adsLineLeaf adsPhotonGeod (adsPhotonPlane a)) := by
  rintro _ (⟨s, rfl⟩ | ⟨_, ⟨s, rfl⟩, rfl⟩)
  · have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    refine mem_closure_leaf_aux a (σ := 1) (s := s) (by norm_num) ?_ h1 ?_
    · rw [adsCoverMap_adsPhotonPt]
      refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, eSp]
    · change Real.arctan s ≤ _; linarith [pi_pos]
  · have h1 := Real.neg_pi_div_two_lt_arctan s
    have h2 := Real.arctan_lt_pi_div_two s
    refine mem_closure_leaf_aux a (σ := -1) (s := -s) (by norm_num) ?_ ?_ ?_
    · rw [← coe_adsCover, adsCover_adsNegLift, coe_adsCover, adsCoverMap_adsPhotonPt]
      refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, eSp]
    · change _ < Real.arctan s + π; linarith [pi_pos]
    · change Real.arctan s + π ≤ _; linarith [pi_pos]

/-- **`closure P_a = P_a ∪ c̃ ∪ c̃₊`.** -/
theorem closure_adsLineLeaf_photon (a : ℝ) :
    closure (adsLineLeaf adsPhotonGeod (adsPhotonPlane a)) =
      adsLineLeaf adsPhotonGeod (adsPhotonPlane a) ∪ (adsPhotonGeod ∪ adsConjGeod adsPhotonGeod) := by
  refine Subset.antisymm ?_ (union_subset subset_closure (lines_subset_closure_leaf a))
  refine (closure_minimal (fun w hw => ?_) (isClosed_adsPhotonHull a a)).trans fun w hw => ?_
  · obtain ⟨h1, h2⟩ := mem_adsLineLeaf_photon.1 hw
    exact mem_adsPhotonHull_iff.2 (Or.inl ⟨h1, h2.ge, h2.le⟩)
  · rcases mem_adsPhotonHull_iff.1 hw with ⟨h1, h2, h3⟩ | h
    · exact Or.inl (mem_adsLineLeaf_photon.2 ⟨h1, le_antisymm h3 h2⟩)
    · exact Or.inr h

theorem lines_disjoint_between : Disjoint (adsPhotonGeod ∪ adsConjGeod adsPhotonGeod)
    (adsBetween adsPhotonGeod) := by
  rw [Set.disjoint_left]
  intro w hw hE
  have h1 := adsPhotonN_pos hE
  rcases hw with h | h
  · rw [adsPhotonN_eq_zero (Or.inl (mem_adsPhotonGeod_iff.1 h).1)] at h1; exact lt_irrefl _ h1
  · rw [adsPhotonN_eq_zero (Or.inr (mem_conj_adsPhotonGeod_iff.1 h).1)] at h1; exact lt_irrefl _ h1

/-- The frontier of a leaf in the plane that carries it, from its closure in `ũAdS₃`. -/
theorem frontier_leaf_of_closure {c : Set (AdSCover 2)} {V : Submodule ℝ (KAmb 2)}
    (hE : IsOpen (adsBetween c)) (hd : Disjoint (c ∪ adsConjGeod c) (adsBetween c))
    (hcl : closure (adsLineLeaf c V) = adsLineLeaf c V ∪ (c ∪ adsConjGeod c)) :
    frontier ((↑) ⁻¹' adsLineLeaf c V : Set {w : AdSCover 2 // (adsCover w : KAmb 2) ∈ V}) =
      (↑) ⁻¹' (c ∪ adsConjGeod c) := by
  set S := {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ V}
  have e : ((↑) ⁻¹' adsLineLeaf c V : Set S) = (↑) ⁻¹' adsBetween c := by
    ext w; exact ⟨fun h => h.2, fun h => ⟨w.2, h⟩⟩
  have hO : IsOpen ((↑) ⁻¹' adsLineLeaf c V : Set S) := by
    rw [e]; exact hE.preimage continuous_subtype_val
  have hi : ((↑) : S → AdSCover 2) '' ((↑) ⁻¹' adsLineLeaf c V) = adsLineLeaf c V := by
    rw [Subtype.image_preimage_coe, inter_eq_right]; exact fun w hw => hw.1
  change frontier ((↑) ⁻¹' adsLineLeaf c V : Set S) = _
  rw [hO.frontier_eq, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hi, hcl]
  ext w
  constructor
  · rintro ⟨h | h, hn⟩
    · exact absurd h hn
    · exact h
  · exact fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.1 hd h h'.2⟩

/-! ## 6. The two components of the complement of `closure P_{a₁} ∪ closure P_{a₂}` -/

/-- **The cut `closure P ∪ closure P'`** of the leaves of two planes. -/
def adsLineCut (c : Set (AdSCover 2)) (V V' : Submodule ℝ (KAmb 2)) : Set (AdSCover 2) :=
  closure (adsLineLeaf c V) ∪ closure (adsLineLeaf c V')

/-- **The wedge `W = ⋃_{a₁ < a < a₂} P_a`.** -/
def adsLineWedge (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (a₁ a₂ : ℝ) :
    Set (AdSCover 2) := ⋃ a ∈ Ioo a₁ a₂, adsLineLeaf c (Q a)

/-- **The rest `D`**: the complement of the cut and of `W`. -/
def adsLineRest (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2)) (a₁ a₂ : ℝ) :
    Set (AdSCover 2) := (adsLineCut c (Q a₁) (Q a₂))ᶜ \ adsLineWedge c Q a₁ a₂

theorem mem_adsLineWedge_photon {a₁ a₂ : ℝ} {w : AdSCover 2} :
    w ∈ adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ ↔
      w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ Ioo a₁ a₂ := by
  simp only [adsLineWedge, mem_iUnion, mem_adsLineLeaf_photon, exists_prop]
  exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1, h2 ▸ ha⟩, fun ⟨h1, h2⟩ => ⟨_, h2, h1, rfl⟩⟩

/-- **`W` is open.** -/
theorem isOpen_adsLineWedge_photon (a₁ a₂ : ℝ) :
    IsOpen (adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂) := by
  have e : adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ =
      adsBetween adsPhotonGeod ∩ adsPhotonSlope ⁻¹' Ioo a₁ a₂ := by
    ext w; exact mem_adsLineWedge_photon
  rw [e]
  exact continuousOn_adsPhotonSlope.isOpen_inter_preimage isOpen_adsBetween_photon isOpen_Ioo

/-- **`W` is connected**, `a₁ < a₂`. -/
theorem isConnected_adsLineWedge_photon {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    IsConnected (adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂) := by
  have e : adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ =
      {w | w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ Ioo a₁ a₂} := by
    ext w; exact mem_adsLineWedge_photon
  rw [e]
  refine ⟨⟨adsPhotonLift (0, 1, (a₁ + a₂) / 2), ?_⟩, isPreconnected_adsPhotonSlope isPreconnected_Ioo⟩
  obtain ⟨h1, -, -, h2⟩ := adsPhotonLift_spec (p := (0, 1, (a₁ + a₂) / 2)) one_pos
  exact ⟨h1, by rw [h2]; constructor <;> simp only <;> linarith⟩

/-- **`W ∪ cut` is the closed set `{α ≤ θ ≤ π − α, a₁ n ≤ y₂ ≤ a₂ n}`.** -/
theorem wedge_union_cut_eq_hull {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ ∪
      adsLineCut adsPhotonGeod (adsPhotonPlane a₁) (adsPhotonPlane a₂) = adsPhotonHull a₁ a₂ := by
  ext w
  rw [mem_adsPhotonHull_iff, mem_union, mem_adsLineWedge_photon, adsLineCut,
    closure_adsLineLeaf_photon, closure_adsLineLeaf_photon]
  simp only [mem_union, mem_adsLineLeaf_photon]
  constructor
  · rintro (⟨h1, h2⟩ | ((⟨h1, h2⟩ | h1) | (⟨h1, h2⟩ | h1)))
    · exact Or.inl ⟨h1, h2.1.le, h2.2.le⟩
    · exact Or.inl ⟨h1, by rw [h2], by rw [h2]; exact h.le⟩
    · exact Or.inr h1
    · exact Or.inl ⟨h1, by rw [h2]; exact h.le, by rw [h2]⟩
    · exact Or.inr h1
  · rintro (⟨h1, h2, h3⟩ | h1)
    · rcases h2.lt_or_eq with h2 | h2
      · rcases h3.lt_or_eq with h3 | h3
        · exact Or.inl ⟨h1, h2, h3⟩
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h3⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨h1, h2.symm⟩))
    · exact Or.inr (Or.inl (Or.inr h1))

/-- **`D` is the complement of that closed set.** -/
theorem adsLineRest_photon_eq {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    adsLineRest adsPhotonGeod adsPhotonPlane a₁ a₂ = (adsPhotonHull a₁ a₂)ᶜ := by
  rw [adsLineRest, ← wedge_union_cut_eq_hull h, compl_union, Set.sdiff_eq, inter_comm]

/-- `{θ < f(y)}` and `{f(y) < θ}` are preconnected. -/
theorem isPreconnected_graph_sides {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Continuous f) :
    IsPreconnected {w : AdSCover 2 | w.angle < f w.space} ∧
      IsPreconnected {w : AdSCover 2 | f w.space < w.angle} := by
  have hg : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (mk (f p.2 + p.1) p.2 : AdSCover 2) :=
    continuous_mk.comp (((hf.comp continuous_snd).add continuous_fst).prodMk continuous_snd)
  constructor
  · have e : {w : AdSCover 2 | w.angle < f w.space} =
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (mk (f p.2 + p.1) p.2 : AdSCover 2)) ''
          (Iio 0 ×ˢ univ) := by
      ext w
      constructor
      · intro h
        exact ⟨(w.angle - f w.space, w.space), ⟨mem_Iio.2 (sub_neg.2 h), trivial⟩, ext_iff'.2 ⟨by simp, rfl⟩⟩
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        change f p.2 + p.1 < f p.2
        linarith [show p.1 < 0 from hp]
    rw [e]
    exact (isPreconnected_Iio.prod isPreconnected_univ).image _ hg.continuousOn
  · have e : {w : AdSCover 2 | f w.space < w.angle} =
        (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (mk (f p.2 + p.1) p.2 : AdSCover 2)) ''
          (Ioi 0 ×ˢ univ) := by
      ext w
      constructor
      · intro h
        exact ⟨(w.angle - f w.space, w.space), ⟨mem_Ioi.2 (sub_pos.2 h), trivial⟩, ext_iff'.2 ⟨by simp, rfl⟩⟩
      · rintro ⟨p, ⟨hp, -⟩, rfl⟩
        change f p.2 < f p.2 + p.1
        linarith [show 0 < p.1 from hp]
    rw [e]
    exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ hg.continuousOn

/-- A point is in the closure of a set containing the points just above it (`σ = 1`) or just
below it (`σ = −1`) on its vertical. -/
theorem mem_closure_vertical {S : Set (AdSCover 2)} {w : AdSCover 2} (σ : ℝ)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), mk (w.angle + σ * δ) w.space ∈ S) : w ∈ closure S := by
  have hc : Continuous fun δ : ℝ => (mk (w.angle + σ * δ) w.space : AdSCover 2) :=
    continuous_mk.comp ((by fun_prop : Continuous fun δ : ℝ => w.angle + σ * δ).prodMk continuous_const)
  have ht : Tendsto (fun δ : ℝ => (mk (w.angle + σ * δ) w.space : AdSCover 2)) (𝓝[>] 0) (𝓝 w) := by
    have := hc.tendsto 0
    simp only [mul_zero, add_zero, mk_angle_space] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht h

/-- `w` lies on one of the two null surfaces bounding `E`. -/
def adsPhotonOnNull (w : AdSCover 2) : Prop :=
  w.angle = adsPhotonHt w.space ∨ w.angle = π - adsPhotonHt w.space

/-- A point `w` of the null surfaces bounding `E` (there `n = 0`) is in the closure of `S` when an open
condition `P (y₂, n)` holds at `w` and every point of `E` satisfying it is in `S`. -/
theorem mem_closure_side {S : Set (AdSCover 2)} {w : AdSCover 2} (hw : adsPhotonOnNull w)
    {P : ℝ → ℝ → Prop} (hP : IsOpen {p : ℝ × ℝ | P p.1 p.2}) (h0 : P (w.space 1) 0)
    (hS : ∀ v ∈ adsBetween adsPhotonGeod, P (v.space 1) (adsPhotonN v) → v ∈ S) : w ∈ closure S := by
  obtain ⟨h1, h2⟩ := adsPhotonHt_mem w.space
  have key : ∀ σ : ℝ, (∀ᶠ δ in 𝓝[>] (0 : ℝ), mk (w.angle + σ * δ) w.space ∈ adsBetween adsPhotonGeod) →
      w ∈ closure S := by
    intro σ hσ
    refine mem_closure_vertical σ ?_
    have hc : Continuous fun δ : ℝ => (w.space 1, adsPhotonN (mk (w.angle + σ * δ) w.space)) :=
      continuous_const.prodMk (continuous_adsPhotonN.comp (continuous_mk.comp
        ((by fun_prop : Continuous fun δ : ℝ => w.angle + σ * δ).prodMk continuous_const)))
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (w.space 1) (adsPhotonN (mk (w.angle + σ * δ) w.space)) :=
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (hP.mem_nhds (by
        simp only [mul_zero, add_zero, mk_angle_space, adsPhotonN_eq_zero hw]; exact h0)))
    filter_upwards [hσ, hev] with δ h3 h4 using hS _ h3 h4
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < π - 2 * adsPhotonHt w.space :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  rcases hw with h | h
  · refine key 1 ?_
    filter_upwards [hsmall, self_mem_nhdsWithin] with δ h3 (h4 : 0 < δ)
    refine mem_adsBetween_photon.2 ⟨?_, ?_⟩ <;> simp only [angle_mk, space_mk] <;> linarith
  · refine key (-1) ?_
    filter_upwards [hsmall, self_mem_nhdsWithin] with δ h3 (h4 : 0 < δ)
    refine mem_adsBetween_photon.2 ⟨?_, ?_⟩ <;> simp only [angle_mk, space_mk] <;> linarith

/-- **`D` is connected**: it is the union of `I⁻(c̃)` and `I⁺(c̃₊)`, each with the points `y₂ ≠ 0` of
its null surface, and of the parts `{a < a₁}` and `{a > a₂}` of `E`, each with the points of the
two null surfaces adherent to it. -/
theorem isConnected_adsLineRest_photon {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    IsConnected (adsLineRest adsPhotonGeod adsPhotonPlane a₁ a₂) := by
  set L : Set (AdSCover 2) := {w | w.angle < adsPhotonHt w.space}
  set R : Set (AdSCover 2) := {w | π - adsPhotonHt w.space < w.angle}
  set L' : Set (AdSCover 2) := {w | w ∈ L ∨ (w.angle = adsPhotonHt w.space ∧ w.space 1 ≠ 0)}
  set R' : Set (AdSCover 2) := {w | w ∈ R ∨ (w.angle = π - adsPhotonHt w.space ∧ w.space 1 ≠ 0)}
  set A : Set (AdSCover 2) := {w | w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ Ioi a₂}
  set B : Set (AdSCover 2) := {w | w ∈ adsBetween adsPhotonGeod ∧ adsPhotonSlope w ∈ Iio a₁}
  set A' : Set (AdSCover 2) := {w | w ∈ A ∨ (adsPhotonOnNull w ∧ 0 < w.space 1)}
  set B' : Set (AdSCover 2) := {w | w ∈ B ∨ (adsPhotonOnNull w ∧ w.space 1 < 0)}
  have hL : IsPreconnected L' := by
    refine (isPreconnected_graph_sides continuous_adsPhotonHt).1.subset_closure (fun w hw => Or.inl hw) ?_
    rintro w (hw | ⟨hw, -⟩)
    · exact subset_closure hw
    · refine mem_closure_vertical (-1) ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      show w.angle + -1 * δ < adsPhotonHt w.space
      linarith
  have hR : IsPreconnected R' := by
    refine (isPreconnected_graph_sides (continuous_const.sub continuous_adsPhotonHt)).2.subset_closure
      (fun w hw => Or.inl hw) ?_
    rintro w (hw | ⟨hw, -⟩)
    · exact subset_closure hw
    · refine mem_closure_vertical 1 ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      show π - adsPhotonHt w.space < w.angle + 1 * δ
      linarith
  have hA : IsPreconnected A' := by
    refine (isPreconnected_adsPhotonSlope isPreconnected_Ioi).subset_closure (fun w hw => Or.inl hw) ?_
    rintro w (hw | ⟨hw, hy⟩)
    · exact subset_closure hw
    · refine mem_closure_side hw (P := fun y n => a₂ * n < y)
        (isOpen_lt (by fun_prop) (by fun_prop)) (by simpa using hy) fun v hv h1 => ⟨hv, ?_⟩
      exact (lt_div_iff₀ (adsPhotonN_pos hv)).2 h1
  have hB : IsPreconnected B' := by
    refine (isPreconnected_adsPhotonSlope isPreconnected_Iio).subset_closure (fun w hw => Or.inl hw) ?_
    rintro w (hw | ⟨hw, hy⟩)
    · exact subset_closure hw
    · refine mem_closure_side hw (P := fun y n => y < a₁ * n)
        (isOpen_lt (by fun_prop) (by fun_prop)) (by simpa using hy) fun v hv h1 => ⟨hv, ?_⟩
      exact (div_lt_iff₀ (adsPhotonN_pos hv)).2 h1
  have e1 : ∀ i : ℝ, adsPhotonHt (i • eSp 1) = 0 := fun i => by simp [adsPhotonHt, eSp]
  have e2 : ∀ i : ℝ, (i • eSp 1 : EuclideanSpace ℝ (Fin 2)) 1 = i := fun i => by simp [eSp]
  have hU : IsPreconnected ((L' ∪ A') ∪ (R' ∪ B')) := by
    have p1 : IsPreconnected (L' ∪ A') := hL.union (mk 0 ((1 : ℝ) • eSp 1))
      (Or.inr ⟨(e1 1).symm, by rw [space_mk, e2]; norm_num⟩)
      (Or.inr ⟨Or.inl (e1 1).symm, by rw [space_mk, e2]; norm_num⟩) hA
    have p2 : IsPreconnected (R' ∪ B') := hR.union (mk π ((-1 : ℝ) • eSp 1))
      (Or.inr ⟨by rw [space_mk, e1]; simp, by rw [space_mk, e2]; norm_num⟩)
      (Or.inr ⟨Or.inr (by rw [space_mk, e1]; simp), by rw [space_mk, e2]; norm_num⟩) hB
    exact p1.union (mk π ((1 : ℝ) • eSp 1))
      (Or.inr (Or.inr ⟨Or.inr (by rw [space_mk, e1]; simp), by rw [space_mk, e2]; norm_num⟩))
      (Or.inl (Or.inr ⟨by rw [space_mk, e1]; simp, by rw [space_mk, e2]; norm_num⟩)) p2
  have hD : adsLineRest adsPhotonGeod adsPhotonPlane a₁ a₂ = (L' ∪ A') ∪ (R' ∪ B') := by
    rw [adsLineRest_photon_eq h]
    ext w
    obtain ⟨hα1, hα2⟩ := adsPhotonHt_mem w.space
    rw [mem_compl_iff, mem_adsPhotonHull_iff, not_or, mem_union, mem_adsPhotonGeod_iff,
      mem_conj_adsPhotonGeod_iff, mem_adsBetween_photon]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy w.angle (adsPhotonHt w.space) with h3 | h3 | h3
      · exact Or.inl (Or.inl (Or.inl h3))
      · exact Or.inl (Or.inl (Or.inr ⟨h3, fun h4 => h2 (Or.inl ⟨h3, h4⟩)⟩))
      rcases lt_trichotomy w.angle (π - adsPhotonHt w.space) with h5 | h5 | h5
      · have hE := mem_adsBetween_photon.2 ⟨h3, h5⟩
        by_cases h6 : a₁ ≤ adsPhotonSlope w
        · exact Or.inl (Or.inr (Or.inl ⟨hE, not_le.1 fun h7 => h1 ⟨⟨h3, h5⟩, h6, h7⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hE, not_le.1 h6⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨h5, fun h4 => h2 (Or.inr ⟨h5, h4⟩)⟩))
      · exact Or.inr (Or.inl (Or.inl h5))
    · have hside : adsPhotonOnNull w → w.space 1 ≠ 0 →
          ¬ ((adsPhotonHt w.space < w.angle ∧ w.angle < π - adsPhotonHt w.space) ∧
            adsPhotonSlope w ∈ Icc a₁ a₂) ∧
          ¬ (w.angle = adsPhotonHt w.space ∧ w.space 1 = 0 ∨
            w.angle = π - adsPhotonHt w.space ∧ w.space 1 = 0) := by
        intro h3 h4
        refine ⟨fun h5 => ?_, fun h5 => h5.elim (fun h => h4 h.2) fun h => h4 h.2⟩
        rcases h3 with h3 | h3 <;> linarith [h5.1.1, h5.1.2]
      have hmid : w ∈ adsBetween adsPhotonGeod →
          ¬ (w.angle = adsPhotonHt w.space ∧ w.space 1 = 0 ∨
            w.angle = π - adsPhotonHt w.space ∧ w.space 1 = 0) := by
        intro h3 h4
        obtain ⟨h5, h6⟩ := mem_adsBetween_photon.1 h3
        rcases h4 with h4 | h4 <;> linarith [h4.1]
      rintro (((h1 | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)) | ((h1 | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)))
      · have h1 : w.angle < adsPhotonHt w.space := h1
        exact ⟨fun h3 => by linarith [h3.1.1], fun h3 => by rcases h3 with h3 | h3 <;> linarith [h3.1]⟩
      · exact hside (Or.inl h1) h2
      · exact ⟨fun h3 => not_lt.2 h3.2.2 h2, hmid h1⟩
      · exact hside h1 h2.ne'
      · have h1 : π - adsPhotonHt w.space < w.angle := h1
        exact ⟨fun h3 => by linarith [h3.1.2], fun h3 => by rcases h3 with h3 | h3 <;> linarith [h3.1]⟩
      · exact hside (Or.inr h1) h2
      · exact ⟨fun h3 => not_lt.2 h3.2.1 h2, hmid h1⟩
      · exact hside h1 h2.ne
  rw [hD]
  exact ⟨⟨mk 0 ((1 : ℝ) • eSp 1), Or.inl (Or.inl (Or.inr
    ⟨(e1 1).symm, by rw [space_mk, e2]; norm_num⟩))⟩, hU⟩

/-- **Two disjoint open connected sets are the components of their union.** -/
theorem components_of_union {X : Type*} [TopologicalSpace X] {F W D : Set X} (hW : IsOpen W)
    (hWc : IsConnected W) (hD : IsOpen D) (hDc : IsConnected D) (hd : Disjoint W D)
    (hF : F = W ∪ D) :
    (∀ x ∈ W, connectedComponentIn F x = W) ∧ (∀ x ∈ D, connectedComponentIn F x = D) ∧
      (fun x => connectedComponentIn F x) '' F = {W, D} ∧ W ≠ D := by
  have key : ∀ {W D : Set X}, IsOpen W → IsConnected W → IsOpen D → Disjoint W D → F = W ∪ D →
      ∀ x ∈ W, connectedComponentIn F x = W := by
    intro W D hW hWc hD hd hF x hx
    have hsub : W ⊆ F := hF ▸ subset_union_left
    refine Subset.antisymm ?_ (hWc.isPreconnected.subset_connectedComponentIn hx hsub)
    exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hD hd
      (hF ▸ connectedComponentIn_subset F x) ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
  have h1 := key hW hWc hD hd hF
  have h2 := key hD hDc hW hd.symm (hF.trans (union_comm _ _))
  refine ⟨h1, h2, Subset.antisymm ?_ ?_, fun h => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hF] at hx
    rcases hx with hx | hx
    · exact Or.inl (h1 x hx)
    · exact Or.inr (h2 x hx)
  · obtain ⟨x, hx⟩ := hWc.nonempty
    obtain ⟨y, hy⟩ := hDc.nonempty
    rintro _ (rfl | rfl)
    · exact ⟨x, hF ▸ Or.inl hx, h1 x hx⟩
    · exact ⟨y, hF ▸ Or.inr hy, h2 y hy⟩
  · obtain ⟨x, hx⟩ := hWc.nonempty
    exact Set.disjoint_left.1 hd hx (h ▸ hx)

/-! ## 7. The light-like geodesics of `ũAdS₃` -/

/-- **A (complete) light-like geodesic of `ũAdS₃`**: a connected component of `π⁻¹(X₋₁ ∩ P)`, `P` a
degenerate 2-plane (DEC-263 (b), as `GX.IsAdsSpacelikeGeod`). -/
def IsAdsLightlikeGeod (c : Set (AdSCover 2)) : Prop :=
  ∃ P : Submodule ℝ (KAmb 2), finrank ℝ P = 2 ∧ IsKDegenerate (-1) P ∧
    ∃ z : AdSCover 2, (adsCover z : KAmb 2) ∈ kSection (-1) P ∧
      c = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z

/-- The degenerate 2-plane `span(p₀, v)`. -/
def adsPhotonSpan : Submodule ℝ (KAmb 2) := kSpan ((1 : ℝ), eSp 0)

theorem finrank_adsPhotonSpan : finrank ℝ adsPhotonSpan = 2 :=
  finrank_kSpan fun h => by have := congrArg Prod.fst h; simp at this

theorem isKDegenerate_adsPhotonSpan : IsKDegenerate (-1) adsPhotonSpan := adsInst_lightlike.1

theorem kBase_mem_adsPhotonSpan : kBase 2 ∈ adsPhotonSpan := Submodule.subset_span (by simp)

theorem adsPhotonDir_mem_adsPhotonSpan : adsPhotonDir ∈ adsPhotonSpan :=
  Submodule.subset_span (by simp [adsPhotonDir])

theorem adsPhotonGeod_subset_section :
    adsPhotonGeod ⊆ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsPhotonSpan} :=
  adsPhotonGeod_subset_iff.2 ⟨kBase_mem_adsPhotonSpan, adsPhotonDir_mem_adsPhotonSpan⟩

theorem adsCentre_mem_adsPhotonGeod : adsCentre 0 ∈ adsPhotonGeod := ⟨0, adsPhotonPt_zero⟩

theorem isConnected_adsPhotonGeod : IsConnected adsPhotonGeod :=
  isConnected_range continuous_adsPhotonPt

/-- **`c̃` is the component of `p̃₀` in `π⁻¹(X₋₁ ∩ span(p₀, v))`.** -/
theorem connectedComponentIn_adsPhotonSpan :
    connectedComponentIn {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsPhotonSpan}
      (adsCentre 0) = adsPhotonGeod := by
  have hpi := pi_pos
  have h0 := adsCentre_mem_adsPhotonGeod
  refine Subset.antisymm ?_ (isConnected_adsPhotonGeod.isPreconnected.subset_connectedComponentIn h0
    adsPhotonGeod_subset_section)
  set S := {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ kSection (-1) adsPhotonSpan}
  have hS : ∀ w ∈ S, ∃ a b : ℝ, a ^ 2 = 1 ∧ adsCoverMap w = (a, b • ((1 : ℝ), eSp 0)) := by
    rintro w ⟨hX, hP⟩
    obtain ⟨a, b, hq⟩ := mem_kSpan.1 hP
    refine ⟨a, b, ?_, hq⟩
    have := (mem_kModel_coords _).1 hX
    rw [hq] at this
    simp [eSp] at this
    rcases this with h | h <;> rw [h] <;> norm_num
  have hO : IsOpen {w : AdSCover 2 | w.angle < -(π / 2) ∨ π / 2 < w.angle} :=
    (isOpen_lt continuous_angle continuous_const).union (isOpen_lt continuous_const continuous_angle)
  have hI : IsOpen {w : AdSCover 2 | -(π / 2) < w.angle ∧ w.angle < π / 2} :=
    (isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const)
  have h1 : connectedComponentIn S (adsCentre 0) ⊆
      {w : AdSCover 2 | -(π / 2) < w.angle ∧ w.angle < π / 2} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hI hO ?_ ?_
      ⟨_, mem_connectedComponentIn (adsPhotonGeod_subset_section h0), ?_⟩
    · rw [Set.disjoint_left]
      rintro w ⟨h1, h2⟩ (h | h) <;> linarith
    · intro w hw
      obtain ⟨a, b, ha, hq⟩ := hS w (connectedComponentIn_subset _ _ hw)
      have hx : adsRad w.space * Real.cos w.angle = a := congrArg Prod.fst hq
      have hc : Real.cos w.angle ≠ 0 := by
        intro h; rw [h, mul_zero] at hx; rw [← hx] at ha; norm_num at ha
      by_cases h1 : w.angle < -(π / 2)
      · exact Or.inr (Or.inl h1)
      by_cases h2 : π / 2 < w.angle
      · exact Or.inr (Or.inr h2)
      refine Or.inl ⟨lt_of_le_of_ne (not_lt.1 h1) fun h => hc ?_,
        lt_of_le_of_ne (not_lt.1 h2) fun h => hc ?_⟩
      · rw [← h, Real.cos_neg, Real.cos_pi_div_two]
      · rw [h, Real.cos_pi_div_two]
    · constructor <;> simp [adsCentre, pi_pos]
  intro w hw
  obtain ⟨h2, h3⟩ := h1 hw
  obtain ⟨a, b, ha, hq⟩ := hS w (connectedComponentIn_subset _ _ hw)
  have hx : adsRad w.space * Real.cos w.angle = a := congrArg Prod.fst hq
  have ha0 : 0 < a := hx ▸ mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo ⟨h2, h3⟩)
  have ha1 : a = 1 := by nlinarith
  refine ⟨b, ?_⟩
  have e : adsCoverMap (adsPhotonPt b) = adsCoverMap w := by
    rw [hq, ha1, adsCoverMap_adsPhotonPt]
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, eSp]
  have h4 := Real.neg_pi_div_two_lt_arctan b
  have h5 := Real.arctan_lt_pi_div_two b
  have h6 := adsPhotonSec_adsCoverMap (w := adsPhotonPt b) h4 (by change Real.arctan b ≤ _; linarith)
  exact h6.symm.trans ((congrArg adsPhotonSec e).trans
    (adsPhotonSec_adsCoverMap (w := w) h2 (by linarith)))

/-- **`G₋₁` is transitive on the light-like directions of `X₋₁`**: for `p ∈ X₋₁` and `v ≠ 0`
light-like, tangent at `p`, some `g ∈ G₋₁` maps `(p₀, e₀ + e₁)` to `(p, l v)`, `l ≠ 0`. -/
theorem exists_kGroup_nullFrame {p v : KAmb 2} (hp : p ∈ kModel (-1) 2) (hv0 : v ≠ 0)
    (hv : kForm (-1) v = 0) (hpv : kPolar (-1) p v = 0) : ∃ (g : kGroup (-1) 2) (l : ℝ), l ≠ 0 ∧
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = p ∧
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsPhotonDir = l • v := by
  obtain ⟨g, hg⟩ := exists_kGroup_kBase hp
  set v' := (g : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm v with hv'
  have hgv : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) v' = v := LinearEquiv.apply_symm_apply _ _
  have h1 : v'.1 = 0 := by
    have := kPolar_kGroup g (kBase 2) v'
    rw [hg, hgv, hpv, kPolar_kBase] at this
    exact this.symm
  have h2 : v'.2.1 ^ 2 = ‖v'.2.2‖ ^ 2 := by
    have := kForm_kGroup g v'
    rw [hgv, hv, kForm, h1, Causal.Flat.minkQ] at this
    linarith
  have ht : v'.2.1 ≠ 0 := by
    intro ht
    rw [ht] at h2
    have hy : v'.2.2 = 0 := by
      have : ‖v'.2.2‖ ^ 2 = 0 := by rw [← h2]; norm_num
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    exact hv0 (by rw [← hgv, show v' = 0 from Prod.ext h1 (Prod.ext ht hy), map_zero])
  have hn : ‖v'.2.1⁻¹ • v'.2.2‖ = 1 := by
    have h3 : ‖v'.2.2‖ = |v'.2.1| := by
      rw [← abs_of_nonneg (norm_nonneg v'.2.2)]; exact (sq_eq_sq_iff_abs_eq_abs _ _).1 h2.symm
    rw [norm_smul, h3, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_ne_zero.2 ht)]
  obtain ⟨R, hR⟩ := HS.exists_rot_axis (d := 2) le_rfl ⟨_, mem_sphere_zero_iff_norm.2 hn⟩
  refine ⟨g * kLinGroup (-1) 2 (HS.rot R), v'.2.1⁻¹, inv_ne_zero ht, ?_, ?_⟩
  · rw [kGroup_mul_apply, kLinGroup_apply]
    simpa [kBase] using hg
  · rw [kGroup_mul_apply, kLinGroup_apply, ← hgv, ← map_smul]
    refine congrArg _ (Prod.ext (by simp [adsPhotonDir, h1]) ?_)
    rw [adsPhotonDir, HS.rot_apply]
    exact Prod.ext (by simp [ht]) hR

/-- **Every light-like geodesic with a point `z` on it is the image of `c̃` by an isometry carrying the
base point to `z`.** -/
theorem exists_isAdsLift_nullPlane {P : Submodule ℝ (KAmb 2)} (hP2 : finrank ℝ P = 2)
    (hP : IsKDegenerate (-1) P) {z : AdSCover 2} (hz : (adsCover z : KAmb 2) ∈ kSection (-1) P) :
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ (adsCentre 0) = z ∧
      kMap g adsPhotonSpan = P ∧
      φ '' adsPhotonGeod = connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) P} z := by
  obtain ⟨v, hvP, hv0, hv⟩ := hP
  obtain ⟨g, l, -, hg0, hg1⟩ := exists_kGroup_nullFrame hz.1 hv0
    (by rw [← kPolar_self]; exact hv v hvP) (by rw [kPolar_comm]; exact hv _ hz.2)
  obtain ⟨φ, hφ, hφ0⟩ := exists_isAdsLift g (adsCover_eq_smul_centre hg0.symm)
  have hmap : kMap g adsPhotonSpan = P := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_kMap, finrank_adsPhotonSpan, hP2])
    rw [kMap, Submodule.map_le_iff_le_comap, adsPhotonSpan, kSpan, Submodule.span_le]
    rintro _ (rfl | rfl)
    · change (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) ∈ P
      rw [hg0]; exact hz.2
    · change (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsPhotonDir ∈ P
      rw [hg1]; exact P.smul_mem _ hvP
  refine ⟨g, φ, hφ, hφ0, hmap, ?_⟩
  rw [← connectedComponentIn_adsPhotonSpan, φ.image_connectedComponentIn
    (adsPhotonGeod_subset_section adsCentre_mem_adsPhotonGeod), hφ.image_section, hmap, hφ0]

/-- **The light-like geodesics of `ũAdS₃` are the images of `c̃` by the isometries.** -/
theorem isAdsLightlikeGeod_iff_exists_lift {c : Set (AdSCover 2)} : IsAdsLightlikeGeod c ↔
    ∃ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ ∧ φ '' adsPhotonGeod = c := by
  constructor
  · rintro ⟨P, hP2, hP, z, hz, rfl⟩
    obtain ⟨g, φ, hφ, -, -, h⟩ := exists_isAdsLift_nullPlane hP2 hP hz
    exact ⟨g, φ, hφ, h⟩
  · rintro ⟨g, φ, hφ, rfl⟩
    have h0 := adsPhotonGeod_subset_section adsCentre_mem_adsPhotonGeod
    refine ⟨kMap g adsPhotonSpan, by rw [finrank_kMap, finrank_adsPhotonSpan],
      isKDegenerate_kMap g isKDegenerate_adsPhotonSpan, φ (adsCentre 0), ?_, ?_⟩
    · have := mem_image_of_mem φ h0
      rwa [hφ.image_section] at this
    · rw [← connectedComponentIn_adsPhotonSpan, φ.image_connectedComponentIn h0, hφ.image_section]

theorem isAdsLightlikeGeod_adsPhotonGeod : IsAdsLightlikeGeod adsPhotonGeod :=
  ⟨adsPhotonSpan, finrank_adsPhotonSpan, isKDegenerate_adsPhotonSpan, adsCentre 0,
    adsPhotonGeod_subset_section adsCentre_mem_adsPhotonGeod, connectedComponentIn_adsPhotonSpan.symm⟩

theorem IsAdsLift.isAdsLightlikeGeod {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift g φ) {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) :
    IsAdsLightlikeGeod (φ '' c) := by
  obtain ⟨g', ψ, hψ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  exact isAdsLightlikeGeod_iff_exists_lift.2 ⟨_, _, hψ.trans hφ, by
    rw [← image_comp]; rfl⟩

/-- **`c₊` is a light-like geodesic** when `c` is. -/
theorem IsAdsLightlikeGeod.adsConjGeod {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) :
    IsAdsLightlikeGeod (adsConjGeod c) := by
  obtain ⟨ν, hν, h⟩ := exists_isAdsLift_adsNegLift
  have e : ν '' c = GX.adsConjGeod c := image_congr fun z _ => h z
  exact e ▸ hν.isAdsLightlikeGeod hc

/-- **The lift through `z` of the line `{π z + s v : s ∈ ℝ}`**: the component of `z` in its preimage. -/
def adsNullLine (z : AdSCover 2) (v : KAmb 2) : Set (AdSCover 2) :=
  connectedComponentIn
    {w : AdSCover 2 | ∃ s : ℝ, (adsCover w : KAmb 2) = (adsCover z : KAmb 2) + s • v} z

/-- **For `v ≠ 0` light-like and tangent at `π z`, the lift through `z` of the line `{π z + s v}` is a
light-like geodesic**, the range of a continuous `γ` with `γ 0 = z` and `π (γ s) = π z + s v`. -/
theorem adsNullLine_spec {z : AdSCover 2} {v : KAmb 2} (hv0 : v ≠ 0)
    (hv : kForm (-1) v = 0) (hpv : kPolar (-1) (adsCover z : KAmb 2) v = 0) :
    IsAdsLightlikeGeod (adsNullLine z v) ∧ ∃ γ : ℝ → AdSCover 2, Continuous γ ∧ γ 0 = z ∧
      (∀ s, (adsCover (γ s) : KAmb 2) = (adsCover z : KAmb 2) + s • v) ∧ adsNullLine z v = range γ := by
  obtain ⟨g, l, hl, hg0, hg1⟩ := exists_kGroup_nullFrame (adsCover z).2 hv0 hv hpv
  obtain ⟨φ, hφ, hφ0⟩ := exists_isAdsLift g (adsCover_eq_smul_centre hg0.symm)
  have key : φ '' adsPhotonGeod = adsNullLine z v := ?_
  · refine ⟨isAdsLightlikeGeod_iff_exists_lift.2 ⟨g, φ, hφ, key⟩, fun s => φ (adsPhotonPt (s * l⁻¹)),
      φ.continuous.comp (continuous_adsPhotonPt.comp (by fun_prop)), ?_, fun s => ?_, ?_⟩
    · simp only [zero_mul, adsPhotonPt_zero, hφ0]
    · rw [hφ.coe, coe_adsCover, adsCoverMap_adsPhotonPt, map_add, map_smul, hg0, hg1, smul_smul,
        inv_mul_cancel_right₀ hl]
    · rw [← key]
      ext w
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s * l, by simp only [mul_inv_cancel_right₀ hl]⟩
      · rintro ⟨s, rfl⟩
        exact mem_image_of_mem φ ⟨_, rfl⟩
  have h0 := adsPhotonGeod_subset_section adsCentre_mem_adsPhotonGeod
  have hpp : kForm (-1) (adsCover z : KAmb 2) = 1 := (adsCover z).2
  refine Subset.antisymm (IsPreconnected.subset_connectedComponentIn
    (isConnected_adsPhotonGeod.image φ φ.continuous.continuousOn).isPreconnected
    ⟨_, adsCentre_mem_adsPhotonGeod, hφ0⟩ ?_) ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    refine ⟨s * l, ?_⟩
    rw [hφ.coe, coe_adsCover, adsCoverMap_adsPhotonPt, map_add, map_smul, hg0, hg1, smul_smul]
  · rw [← connectedComponentIn_adsPhotonSpan, φ.image_connectedComponentIn h0, hφ.image_section, hφ0]
    refine connectedComponentIn_mono _ ?_
    rintro w ⟨s, hs⟩
    refine ⟨(adsCover w).2, ?_⟩
    rw [hs]
    have hmem : v ∈ kMap g adsPhotonSpan := by
      have h1 : l • v ∈ kMap g adsPhotonSpan := hg1 ▸ mem_kMap.2 adsPhotonDir_mem_adsPhotonSpan
      have := (kMap g adsPhotonSpan).smul_mem l⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hl, one_smul] at this
    exact Submodule.add_mem _ (hg0 ▸ mem_kMap.2 kBase_mem_adsPhotonSpan) (Submodule.smul_mem _ _ hmem)

/-- **`(s, w) ↦ U_s w` is continuous.** -/
theorem continuous_adsPhotonU : Continuous fun p : ℝ × AdSCover 2 => adsPhotonU p.1 p.2 := by
  have hf : Continuous fun p : ℝ × AdSCover 2 =>
      (adsPhotonGamma p.1 : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap p.2) := by
    have h1 : Continuous fun p : ℝ × AdSCover 2 => adsCoverMap p.2 :=
      continuous_adsCoverMap.comp continuous_snd
    have h2 : Continuous fun p : ℝ × AdSCover 2 => (adsCoverMap p.2).2.1 := h1.snd.fst
    have h3 : ∀ i, Continuous fun p : ℝ × AdSCover 2 => (adsCoverMap p.2).2.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp h1.snd.snd
    have h4 := h3 0
    have h5 := h3 1
    simp only [adsPhotonGamma_apply]
    exact h1.fst.prodMk (continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop))
  let f : C(ℝ × AdSCover 2, kModel (-1) 2) :=
    ⟨fun p => adsPhotonGamma p.1 • adsCover p.2, continuous_induced_rng.2 hf⟩
  haveI : SimplyConnectedSpace (ℝ × AdSCover 2) := inferInstance
  haveI : LocPathConnectedSpace (ℝ × AdSCover 2) :=
    inferInstanceAs (LocPathConnectedSpace (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))
  have hfix : ∀ s, adsPhotonGamma s • adsCover (adsCentre 0 : AdSCover 2) = adsCover (adsCentre 0) :=
    fun s => by rw [← isAdsLift_adsPhotonU s, adsPhotonU_centre]
  obtain ⟨Φ, ⟨h0, h⟩, -⟩ := isCoveringMap_adsCover.existsUnique_continuousMap_lifts f
    (0, adsCentre 0) (adsCentre 0) (hfix 0).symm
  have h' : ∀ p, adsCover (Φ p) = adsPhotonGamma p.1 • adsCover p.2 := fun p => congrFun h p
  have hΦ0 : ∀ s, Φ (s, adsCentre 0) = adsCentre 0 := fun s =>
    congrFun (isCoveringMap_adsCover.eq_of_comp_eq
      (g₁ := fun s : ℝ => Φ (s, adsCentre 0)) (g₂ := fun _ => adsCentre 0)
      (Φ.continuous.comp (by fun_prop)) continuous_const
      (funext fun s => (h' (s, adsCentre 0)).trans (hfix s)) 0 h0) s
  refine Φ.continuous.congr fun p => ?_
  exact congrFun (isCoveringMap_adsCover.eq_of_comp_eq
    (g₁ := fun w => Φ (p.1, w)) (g₂ := adsPhotonU p.1)
    (Φ.continuous.comp (by fun_prop)) (adsPhotonU p.1).continuous
    (funext fun w => (h' (p.1, w)).trans (isAdsLift_adsPhotonU p.1 w).symm) (adsCentre 0)
    ((hΦ0 _).trans (adsPhotonU_centre _).symm)) p.2

/-! ## 8. The data of a light-like geodesic -/

/-- **The data of a light-like geodesic `c` of `ũAdS₃`**: the family `Q_a` of the time-like totally
geodesic planes containing `c` and the group `U_s` of the lifts of elements of `G₋₁` fixing `c` pointwise, with
`P_a = π⁻¹(Q_a) ∩ I⁺(c) ∩ I⁻(c₊)`, `W = ⋃_{a₁ < a < a₂} P_a` and `D` the rest of the complement of
`closure P_{a₁} ∪ closure P_{a₂}`. -/
structure IsAdsPhotonData (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2))
    (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2) : Prop where
  /-- `c` is a light-like geodesic. -/
  geod : IsAdsLightlikeGeod c
  /-- The `U_s` lift the conjugates by one `h` of the parabolic `γ_s = diag(1, A_s)`. -/
  lift : ∃ h : kGroup (-1) 2, ∀ s, IsAdsLift (h * adsPhotonGamma s * h⁻¹) (U s)
  /-- `U_{s+t} = U_s U_t`. -/
  add : ∀ s t w, U (s + t) w = U s (U t w)
  /-- `(s, w) ↦ U_s w` is continuous. -/
  continuous : Continuous fun p : ℝ × AdSCover 2 => U p.1 p.2
  /-- `U_s` fixes `c` pointwise. -/
  fix : ∀ s, ∀ w ∈ c, U s w = w
  /-- Every lift of an element of `G₋₁` that fixes `c` pointwise is `U_s` for exactly one `s`. -/
  stab : ∀ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ → (∀ w ∈ c, φ w = w) →
    ∃! s, φ = U s
  /-- `Q_a` is a time-like totally geodesic plane containing `c`. -/
  plane : ∀ a, finrank ℝ (Q a) = 3 ∧ IsKTotGeodPlane (-1) (kSection (-1) (Q a)) ∧
    IsKTimelikeTGPlane (-1) (Q a) ∧ ∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) (Q a)
  /-- Every such plane is one `Q_a`. -/
  plane_unique : ∀ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 → IsKTimelikeTGPlane (-1) V →
    (∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V) → ∃! a, V = Q a
  /-- `U_s Q_a = Q_{a+s}`. -/
  image_plane : ∀ s a, U s '' {w | (adsCover w : KAmb 2) ∈ Q a} = {w | (adsCover w : KAmb 2) ∈ Q (a + s)}
  /-- `E = I⁺(c) ∩ I⁻(c₊)` is open. -/
  isOpen_between : IsOpen (adsBetween c)
  /-- `E` misses `c ∪ c₊`. -/
  disjoint_lines : Disjoint (c ∪ adsConjGeod c) (adsBetween c)
  /-- `E = ⋃ P_a`. -/
  iUnion_leaf : ⋃ a, adsLineLeaf c (Q a) = adsBetween c
  /-- The `P_a` are disjoint. -/
  disjoint_leaf : ∀ a b, a ≠ b → Disjoint (adsLineLeaf c (Q a)) (adsLineLeaf c (Q b))
  /-- `P_a` is an open strip. -/
  leafHomeo : ∀ a, Nonempty (adsLineLeaf c (Q a) ≃ₜ ℝ × Ioi (0 : ℝ))
  /-- `closure P_a = P_a ∪ c ∪ c₊`. -/
  closure_leaf : ∀ a, closure (adsLineLeaf c (Q a)) = adsLineLeaf c (Q a) ∪ (c ∪ adsConjGeod c)
  /-- `W` is open and connected. -/
  wedge : ∀ a₁ a₂, a₁ < a₂ → IsOpen (adsLineWedge c Q a₁ a₂) ∧ IsConnected (adsLineWedge c Q a₁ a₂)
  /-- `D` is open and connected and contains `I⁻(c)` and `I⁺(c₊)`. -/
  rest : ∀ a₁ a₂, a₁ < a₂ → IsOpen (adsLineRest c Q a₁ a₂) ∧ IsConnected (adsLineRest c Q a₁ a₂) ∧
    adsCoverCausality.Iminus ⊤ c ⊆ adsLineRest c Q a₁ a₂ ∧
    adsCoverCausality.Iplus ⊤ (adsConjGeod c) ⊆ adsLineRest c Q a₁ a₂

/-- **The data of record.** -/
theorem isAdsPhotonData_record : IsAdsPhotonData adsPhotonGeod adsPhotonPlane adsPhotonU where
  geod := isAdsLightlikeGeod_adsPhotonGeod
  lift := ⟨1, fun s => by simpa using isAdsLift_adsPhotonU s⟩
  add := adsPhotonU_add
  continuous := continuous_adsPhotonU
  fix := fun _ _ hw => adsPhotonU_fix hw
  stab := fun _ _ hφ hfix => exists_eq_adsPhotonU hφ hfix
  plane := adsPhotonPlane_spec
  plane_unique := fun _ h3 hT hc => eq_adsPhotonPlane h3 hT hc
  image_plane := fun s a => by
    rw [(isAdsLift_adsPhotonU s).image_plane, kMap_adsPhotonGamma_plane]
  isOpen_between := isOpen_adsBetween_photon
  disjoint_lines := lines_disjoint_between
  iUnion_leaf := iUnion_adsLineLeaf_photon
  disjoint_leaf := fun a b hab => Set.disjoint_left.2 fun w h1 h2 =>
    hab ((mem_adsLineLeaf_photon.1 h1).2.symm.trans (mem_adsLineLeaf_photon.1 h2).2)
  leafHomeo := fun a => ⟨adsPhotonLeafHomeo a⟩
  closure_leaf := closure_adsLineLeaf_photon
  wedge := fun a₁ a₂ h => ⟨isOpen_adsLineWedge_photon a₁ a₂, isConnected_adsLineWedge_photon h⟩
  rest := fun a₁ a₂ h => by
    refine ⟨?_, isConnected_adsLineRest_photon h, ?_, ?_⟩
    · rw [adsLineRest_photon_eq h]; exact (isClosed_adsPhotonHull a₁ a₂).isOpen_compl
    · intro w hw
      rw [mem_iminus_adsPhotonGeod] at hw
      rw [adsLineRest_photon_eq h]
      exact fun h' => absurd hw (not_lt.2 h'.1)
    · intro w hw
      rw [mem_iplus_conj_adsPhotonGeod] at hw
      rw [adsLineRest_photon_eq h]
      exact fun h' => absurd hw (not_lt.2 h'.2.1)

namespace IsAdsLift

variable {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}

theorem image_adsBetween (hφ : IsAdsLift g φ) (c : Set (AdSCover 2)) :
    φ '' adsBetween c = adsBetween (φ '' c) := by
  rw [adsBetween, image_inter φ.injective, hφ.image_iplus, hφ.image_iminus, hφ.image_adsConjGeod]; rfl

theorem image_adsLineLeaf (hφ : IsAdsLift g φ) (c : Set (AdSCover 2)) (V : Submodule ℝ (KAmb 2)) :
    φ '' adsLineLeaf c V = adsLineLeaf (φ '' c) (kMap g V) := by
  rw [adsLineLeaf, image_inter φ.injective, hφ.image_plane, hφ.image_adsBetween]; rfl

theorem image_adsLineCut (hφ : IsAdsLift g φ) (c : Set (AdSCover 2)) (V V' : Submodule ℝ (KAmb 2)) :
    φ '' adsLineCut c V V' = adsLineCut (φ '' c) (kMap g V) (kMap g V') := by
  rw [adsLineCut, image_union, φ.image_closure, φ.image_closure, hφ.image_adsLineLeaf,
    hφ.image_adsLineLeaf]; rfl

theorem image_adsLineWedge (hφ : IsAdsLift g φ) (c : Set (AdSCover 2))
    (Q : ℝ → Submodule ℝ (KAmb 2)) (a₁ a₂ : ℝ) :
    φ '' adsLineWedge c Q a₁ a₂ = adsLineWedge (φ '' c) (fun a => kMap g (Q a)) a₁ a₂ := by
  simp only [adsLineWedge, image_iUnion, hφ.image_adsLineLeaf]

theorem image_adsLineRest (hφ : IsAdsLift g φ) (c : Set (AdSCover 2))
    (Q : ℝ → Submodule ℝ (KAmb 2)) (a₁ a₂ : ℝ) :
    φ '' adsLineRest c Q a₁ a₂ = adsLineRest (φ '' c) (fun a => kMap g (Q a)) a₁ a₂ := by
  rw [adsLineRest, image_sdiff φ.injective, image_compl_eq φ.bijective, hφ.image_adsLineCut,
    hφ.image_adsLineWedge]; rfl

end IsAdsLift

/-- **An isometry `φ` over `g` carries the data `(c, Q_a, U_s)` to `(φ(c), g Q_a, φ U_s φ⁻¹)`.** -/
theorem IsAdsPhotonData.image {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2}
    (hφ : IsAdsLift g φ) {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)}
    {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2} (h : IsAdsPhotonData c Q U) :
    IsAdsPhotonData (φ '' c) (fun a => kMap g (Q a)) (fun s => (φ.symm.trans (U s)).trans φ) := by
  have hsub : ∀ (V : Submodule ℝ (KAmb 2)) (z : AdSCover 2),
      (adsCover (φ z) : KAmb 2) ∈ kSection (-1) (kMap g V) ↔ (adsCover z : KAmb 2) ∈ kSection (-1) V :=
    fun V z => by rw [adsCover_mem_kSection_iff, adsCover_mem_kSection_iff, hφ.coe, mem_kMap]
  constructor
  · exact hφ.isAdsLightlikeGeod h.geod
  · obtain ⟨k, hk⟩ := h.lift
    refine ⟨g * k, fun s => ?_⟩
    have := (hφ.symm.trans (hk s)).trans hφ
    convert this using 1
    group
  · intro s t w
    simp only [Homeomorph.trans_apply, h.add, Homeomorph.symm_apply_apply]
  · have := φ.continuous.comp (h.continuous.comp (continuous_fst.prodMk
      (φ.symm.continuous.comp continuous_snd)))
    exact this
  · rintro s _ ⟨w, hw, rfl⟩
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, h.fix s w hw]
  · intro g' ψ hψ hfix
    obtain ⟨s, hs, hu⟩ := h.stab _ _ ((hφ.trans hψ).trans hφ.symm) fun w hw => by
      simp only [Homeomorph.trans_apply, hfix _ (mem_image_of_mem φ hw), Homeomorph.symm_apply_apply]
    refine ⟨s, Homeomorph.ext fun w => ?_, fun t ht => hu t (Homeomorph.ext fun w => ?_)⟩
    · have := DFunLike.congr_fun hs (φ.symm w)
      simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply] at this ⊢
      rw [← this, Homeomorph.apply_symm_apply]
    · simp only [Homeomorph.trans_apply, ht, Homeomorph.symm_apply_apply]
  · intro a
    obtain ⟨h1, ⟨H, hH, ⟨q, hq⟩, -⟩, h3, h4⟩ := h.plane a
    obtain ⟨g', ψ, hψ, hc⟩ := isAdsLightlikeGeod_iff_exists_lift.1 h.geod
    have hz : ψ (adsCentre 0) ∈ c := hc ▸ mem_image_of_mem ψ adsCentre_mem_adsPhotonGeod
    have h1' : finrank ℝ (kMap g (Q a)) = 3 := by rw [finrank_kMap, h1]
    refine ⟨h1', ⟨_, h1', ⟨_, (hsub _ _).2 (h4 _ hz)⟩, rfl⟩, isKTimelikeTGPlane_kMap g h3, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub _ _).2 (h4 z hz)
  · intro V hV3 hVT hVc
    have e : ∀ V, kMap g (kMap g⁻¹ V) = V := fun V => by
      rw [← kMap_mul, mul_inv_cancel, kMap_one]
    obtain ⟨a, ha, hu⟩ := h.plane_unique (kMap g⁻¹ V) (by rw [finrank_kMap, hV3])
      (isKTimelikeTGPlane_kMap g⁻¹ hVT) fun z hz => by
        rw [← hsub, e]; exact hVc _ (mem_image_of_mem φ hz)
    exact ⟨a, by simp only [← ha, e], fun b hb => hu b (kMap_injective g (by rw [e]; exact hb))⟩
  · intro s a
    rw [← hφ.image_plane, ← hφ.image_plane, ← h.image_plane s a]
    ext w
    simp only [mem_image, Homeomorph.trans_apply, exists_exists_and_eq_and,
      Homeomorph.symm_apply_apply]
  · rw [← hφ.image_adsBetween]; exact φ.isOpenMap _ h.isOpen_between
  · rw [← hφ.image_adsConjGeod, ← image_union, ← hφ.image_adsBetween]
    exact (disjoint_image_iff φ.injective).2 h.disjoint_lines
  · rw [← hφ.image_adsBetween, ← h.iUnion_leaf, image_iUnion]
    exact iUnion_congr fun a => (hφ.image_adsLineLeaf _ _).symm
  · intro a b hab
    rw [← hφ.image_adsLineLeaf, ← hφ.image_adsLineLeaf]
    exact (disjoint_image_iff φ.injective).2 (h.disjoint_leaf a b hab)
  · intro a
    obtain ⟨e⟩ := h.leafHomeo a
    exact ⟨(Homeomorph.setCongr (hφ.image_adsLineLeaf c (Q a)).symm).trans ((φ.image _).symm.trans e)⟩
  · intro a
    rw [← hφ.image_adsLineLeaf, ← φ.image_closure, h.closure_leaf, ← hφ.image_adsConjGeod,
      image_union, image_union]
  · intro a₁ a₂ h12
    rw [← hφ.image_adsLineWedge]
    exact ⟨φ.isOpenMap _ (h.wedge a₁ a₂ h12).1,
      (h.wedge a₁ a₂ h12).2.image φ φ.continuous.continuousOn⟩
  · intro a₁ a₂ h12
    obtain ⟨h1, h2, h3, h4⟩ := h.rest a₁ a₂ h12
    rw [← hφ.image_adsLineRest, ← hφ.image_adsConjGeod, ← hφ.image_iminus, ← hφ.image_iplus]
    exact ⟨φ.isOpenMap _ h1, h2.image φ φ.continuous.continuousOn, image_mono h3, image_mono h4⟩

namespace IsAdsPhotonData

variable {c : Set (AdSCover 2)} {Q : ℝ → Submodule ℝ (KAmb 2)} {U : ℝ → AdSCover 2 ≃ₜ AdSCover 2}

/-- **`U_s` fixes `c₊` pointwise.** -/
theorem fix_conj (h : IsAdsPhotonData c Q U) (s : ℝ) : ∀ w ∈ adsConjGeod c, U s w = w := by
  obtain ⟨k, hk⟩ := h.lift
  rintro _ ⟨z, hz, rfl⟩
  rw [(hk s).adsNegLift_comm, h.fix s z hz]

/-- `U_s(c) = c`. -/
theorem image_line (h : IsAdsPhotonData c Q U) (s : ℝ) : U s '' c = c := by
  rw [image_congr (h.fix s), image_id']

/-- **`U_s P_a = P_{a+s}`.** -/
theorem image_leaf (h : IsAdsPhotonData c Q U) (s a : ℝ) :
    U s '' adsLineLeaf c (Q a) = adsLineLeaf c (Q (a + s)) := by
  obtain ⟨k, hk⟩ := h.lift
  rw [adsLineLeaf, image_inter (U s).injective, h.image_plane, (hk s).image_adsBetween, h.image_line]
  rfl

/-- **The frontier of `P_a` in the lift `π⁻¹(Q_a)` of `Q_a` is `c ∪ c₊`.** -/
theorem frontier_leaf (h : IsAdsPhotonData c Q U) (a : ℝ) :
    frontier ((↑) ⁻¹' adsLineLeaf c (Q a) : Set {w : AdSCover 2 // (adsCover w : KAmb 2) ∈ Q a}) =
      (↑) ⁻¹' (c ∪ adsConjGeod c) ∧
    c ∪ adsConjGeod c ⊆ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ Q a} := by
  refine ⟨frontier_leaf_of_closure h.isOpen_between h.disjoint_lines (h.closure_leaf a), ?_⟩
  have h1 := (h.plane a).2.2.2
  rintro w (hw | hw)
  · exact (h1 w hw).2
  · exact ((adsConjGeod_subset_kSection_iff c (Q a)).1 h1 w hw).2

/-- The leaves are non-empty. -/
theorem leaf_nonempty (h : IsAdsPhotonData c Q U) (a : ℝ) : (adsLineLeaf c (Q a)).Nonempty := by
  obtain ⟨e⟩ := h.leafHomeo a
  exact ⟨_, (e.symm (0, ⟨1, mem_Ioi.2 one_pos⟩)).2⟩

/-- **For all `a₁`, `a₂`, exactly one `U_s` carries `P_{a₁}` onto `P_{a₂}`**: `s = a₂ − a₁`. With `stab`, it is
the only lift of an element of `G₋₁` fixing `c` pointwise that does. -/
theorem existsUnique_glue (h : IsAdsPhotonData c Q U) (a₁ a₂ : ℝ) :
    ∃! s, U s '' adsLineLeaf c (Q a₁) = adsLineLeaf c (Q a₂) := by
  refine ⟨a₂ - a₁, by simp only [h.image_leaf, add_sub_cancel], fun s hs => ?_⟩
  simp only [h.image_leaf] at hs
  by_contra hne
  have hd := h.disjoint_leaf (a₁ + s) a₂ fun e => hne (by linarith)
  rw [hs, disjoint_self] at hd
  exact (h.leaf_nonempty a₂).ne_empty hd

/-- `P_a ⊆ D` for `a ∉ [a₁, a₂]`. -/
theorem leaf_subset_rest (h : IsAdsPhotonData c Q U) {a₁ a₂ a : ℝ} (h1 : a ≠ a₁) (h2 : a ≠ a₂)
    (h3 : a ∉ Ioo a₁ a₂) : adsLineLeaf c (Q a) ⊆ adsLineRest c Q a₁ a₂ := by
  intro w hw
  refine ⟨?_, ?_⟩
  · rw [mem_compl_iff, adsLineCut, h.closure_leaf, h.closure_leaf]
    rintro ((h4 | h4) | (h4 | h4))
    · exact Set.disjoint_left.1 (h.disjoint_leaf _ _ h1) hw h4
    · exact Set.disjoint_left.1 h.disjoint_lines h4 hw.2
    · exact Set.disjoint_left.1 (h.disjoint_leaf _ _ h2) hw h4
    · exact Set.disjoint_left.1 h.disjoint_lines h4 hw.2
  · intro h4
    simp only [adsLineWedge, mem_iUnion] at h4
    obtain ⟨b, hb, h5⟩ := h4
    exact Set.disjoint_left.1 (h.disjoint_leaf _ _ (fun e => h3 (by rw [e]; exact hb))) hw h5

/-- `W` misses the cut. -/
theorem wedge_subset_compl_cut (h : IsAdsPhotonData c Q U) (a₁ a₂ : ℝ) :
    adsLineWedge c Q a₁ a₂ ⊆ (adsLineCut c (Q a₁) (Q a₂))ᶜ := by
  intro w hw
  simp only [adsLineWedge, mem_iUnion] at hw
  obtain ⟨b, hb, hw⟩ := hw
  rw [mem_compl_iff, adsLineCut, h.closure_leaf, h.closure_leaf]
  rintro ((h4 | h4) | (h4 | h4))
  · exact Set.disjoint_left.1 (h.disjoint_leaf _ _ hb.1.ne') hw h4
  · exact Set.disjoint_left.1 h.disjoint_lines h4 hw.2
  · exact Set.disjoint_left.1 (h.disjoint_leaf _ _ hb.2.ne) hw h4
  · exact Set.disjoint_left.1 h.disjoint_lines h4 hw.2

/-- `W ⊆ E`. -/
theorem _root_.GX.adsLineWedge_subset_between (c : Set (AdSCover 2)) (Q : ℝ → Submodule ℝ (KAmb 2))
    (a₁ a₂ : ℝ) : adsLineWedge c Q a₁ a₂ ⊆ adsBetween c :=
  iUnion₂_subset fun _ _ _ hw => hw.2

/-- **The complement of `closure P_{a₁} ∪ closure P_{a₂}` has exactly two components, `W` and `D`.** -/
theorem components (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    (adsLineCut c (Q a₁) (Q a₂))ᶜ = adsLineWedge c Q a₁ a₂ ∪ adsLineRest c Q a₁ a₂ ∧
      Disjoint (adsLineWedge c Q a₁ a₂) (adsLineRest c Q a₁ a₂) ∧
      (fun x => connectedComponentIn (adsLineCut c (Q a₁) (Q a₂))ᶜ x) ''
          (adsLineCut c (Q a₁) (Q a₂))ᶜ = {adsLineWedge c Q a₁ a₂, adsLineRest c Q a₁ a₂} ∧
      adsLineWedge c Q a₁ a₂ ≠ adsLineRest c Q a₁ a₂ := by
  have hd : Disjoint (adsLineWedge c Q a₁ a₂) (adsLineRest c Q a₁ a₂) := disjoint_sdiff_right
  have hF : (adsLineCut c (Q a₁) (Q a₂))ᶜ = adsLineWedge c Q a₁ a₂ ∪ adsLineRest c Q a₁ a₂ :=
    (union_sdiff_cancel (h.wedge_subset_compl_cut a₁ a₂)).symm
  obtain ⟨-, -, h1, h2⟩ := components_of_union (h.wedge a₁ a₂ h12).1 (h.wedge a₁ a₂ h12).2
    (h.rest a₁ a₂ h12).1 (h.rest a₁ a₂ h12).2.1 hd hF
  exact ⟨hF, hd, h1, h2⟩

/-- **Neither component contains the future of `c`, even near one point of `c`**: in every
neighbourhood `N` of every point `z ∈ c` there are points of `I⁺(c)` on `P_{a₁}`. -/
theorem future_not_subset (h : IsAdsPhotonData c Q U) (a₁ a₂ : ℝ) {z : AdSCover 2} (hz : z ∈ c)
    {N : Set (AdSCover 2)} (hN : N ∈ 𝓝 z) :
    ¬ adsCoverCausality.Iplus ⊤ c ∩ N ⊆ adsLineWedge c Q a₁ a₂ ∧
      ¬ adsCoverCausality.Iplus ⊤ c ∩ N ⊆ adsLineRest c Q a₁ a₂ := by
  have hzc : z ∈ closure (adsLineLeaf c (Q a₁)) := by rw [h.closure_leaf]; exact Or.inr (Or.inl hz)
  obtain ⟨w, hwN, hw⟩ := mem_closure_iff_nhds.1 hzc N hN
  have hcut : w ∈ adsLineCut c (Q a₁) (Q a₂) := Or.inl (subset_closure hw)
  exact ⟨fun h1 => h.wedge_subset_compl_cut a₁ a₂ (h1 ⟨hw.2.1, hwN⟩) hcut,
    fun h1 => (h1 ⟨hw.2.1, hwN⟩).1 hcut⟩

/-- **The complement of `P_{a₁} ∪ P_{a₂}`, without `c` and `c₊`, is connected.** -/
theorem isConnected_compl_leaves (h : IsAdsPhotonData c Q U) {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    IsConnected (adsLineLeaf c (Q a₁) ∪ adsLineLeaf c (Q a₂))ᶜ := by
  have hl : ∀ {S : Set (AdSCover 2)} (a : ℝ), adsLineLeaf c (Q a) ⊆ S → c ∪ adsConjGeod c ⊆ closure S :=
    fun a hS => (by rw [h.closure_leaf]; exact subset_union_right :
      c ∪ adsConjGeod c ⊆ closure (adsLineLeaf c (Q a))).trans (closure_mono hS)
  have hW := hl ((a₁ + a₂) / 2) (S := adsLineWedge c Q a₁ a₂)
    (subset_biUnion_of_mem (u := fun a => adsLineLeaf c (Q a)) (x := (a₁ + a₂) / 2)
      (show (a₁ + a₂) / 2 ∈ Ioo a₁ a₂ from ⟨by linarith, by linarith⟩))
  have hD := hl (a₂ + 1) (h.leaf_subset_rest (a₁ := a₁) (a₂ := a₂) (by linarith) (by linarith)
    fun h' => by linarith [h'.2])
  have h1 := (h.wedge a₁ a₂ h12).2.subset_closure subset_union_left (union_subset subset_closure hW)
  have h2 := (h.rest a₁ a₂ h12).2.1.subset_closure subset_union_left (union_subset subset_closure hD)
  obtain ⟨z, hz⟩ : (c ∪ adsConjGeod c).Nonempty := by
    obtain ⟨g', ψ, -, hc⟩ := isAdsLightlikeGeod_iff_exists_lift.1 h.geod
    exact ⟨_, Or.inl (hc ▸ mem_image_of_mem ψ adsCentre_mem_adsPhotonGeod)⟩
  have h3 := h1.union ⟨z, Or.inr hz, Or.inr hz⟩ h2
  convert h3 using 1
  have hcomp := (h.components h12).1
  rw [adsLineCut, h.closure_leaf, h.closure_leaf] at hcomp
  ext w
  have h4 := Set.ext_iff.1 hcomp w
  have h5 : w ∈ c ∪ adsConjGeod c → ∀ a, w ∉ adsLineLeaf c (Q a) := fun h5 a h6 =>
    Set.disjoint_left.1 h.disjoint_lines h5 h6.2
  simp only [mem_compl_iff, mem_union] at h4 h5 ⊢
  have h6 := h5
  by_cases h7 : w ∈ c ∨ w ∈ adsConjGeod c
  · have := h5 h7 a₁
    have := h5 h7 a₂
    tauto
  · tauto

end IsAdsPhotonData

/-- **Every light-like geodesic of `ũAdS₃` has its data.** -/
theorem IsAdsLightlikeGeod.exists_data {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) :
    ∃ (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2), IsAdsPhotonData c Q U := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  exact ⟨_, _, isAdsPhotonData_record.image hφ⟩

/-! ## 9. The statement in one piece, and an instance -/

/-- **BBS § 3.7, the data of the light-like lines (l.1408–1426)**, for the lift `c` through `z ∈ ũAdS₃` of
the line `{π z + s v}`, `v ≠ 0` light-like and tangent to `X₋₁` at `π z`. `c` and `c₊`, the set of the
first conjugate points in the future of the points of `c`, are light-like geodesics; and there are
`Q_a` and `U_s` (`a, s ∈ ℝ`) such that: `(s, w) ↦ U_s w` is continuous and `U_{s+t} = U_s U_t`; each `U_s`,
`s ≠ 0`, is the lift of an element of `G₋₁` conjugate to `diag(1, A)`, `A` parabolic; the `U_s` fix `c` and
`c₊` pointwise and are, each for one `s`, the lifts of elements of `G₋₁` fixing `c` pointwise; the `Q_a`
are, each for one `a`, the time-like totally geodesic planes containing `c`; `U_s Q_a = Q_{a+s}`;
`E = I⁺(c) ∩ I⁻(c₊)` is the disjoint union of the `P_a = Q_a ∩ E`, `U_s P_a = P_{a+s}`, and the frontier of
`P_a` in the lift of `Q_a` is `c ∪ c₊`; for `a₁ < a₂` the complement of `closure P_{a₁} ∪ closure P_{a₂}` has
exactly two components, `W = ⋃_{a₁ < a < a₂} P_a ⊆ E` and `D`; `D` contains `I⁻(c)` and `I⁺(c₊)`; neither
contains `I⁺(c)`. -/
theorem adsPhotonData_printed {z : AdSCover 2} {v : KAmb 2} (hv0 : v ≠ 0) (hv : kForm (-1) v = 0)
    (hpv : kPolar (-1) (adsCover z : KAmb 2) v = 0) :
    let c := adsNullLine z v
    IsAdsLightlikeGeod c ∧ IsAdsLightlikeGeod (adsConjGeod c) ∧
    adsConjGeod c = {w | ∃ x ∈ c, IsAdsFirstConj x w} ∧
    ∃ (Q : ℝ → Submodule ℝ (KAmb 2)) (U : ℝ → AdSCover 2 ≃ₜ AdSCover 2),
      ((Continuous fun p : ℝ × AdSCover 2 => U p.1 p.2) ∧ (∀ s t w, U (s + t) w = U s (U t w)) ∧
        (∀ s, s ≠ 0 → ∃ (h : kGroup (-1) 2) (A : Causal.Flat.lorentz 2),
          Causal.Flat.IsParabolic (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ∧
            IsAdsLift (h * kLinGroup (-1) 2 A * h⁻¹) (U s)) ∧
        (∀ s, ∀ w ∈ c ∪ adsConjGeod c, U s w = w) ∧
        (∀ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ → (∀ w ∈ c, φ w = w) →
          ∃! s, φ = U s)) ∧
      ((∀ a, finrank ℝ (Q a) = 3 ∧ IsKTotGeodPlane (-1) (kSection (-1) (Q a)) ∧
          IsKTimelikeTGPlane (-1) (Q a) ∧ ∀ x ∈ c, (adsCover x : KAmb 2) ∈ kSection (-1) (Q a)) ∧
        (∀ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 → IsKTimelikeTGPlane (-1) V →
          (∀ x ∈ c, (adsCover x : KAmb 2) ∈ kSection (-1) V) → ∃! a, V = Q a) ∧
        ∀ s a, U s '' {w | (adsCover w : KAmb 2) ∈ Q a} = {w | (adsCover w : KAmb 2) ∈ Q (a + s)}) ∧
      (⋃ a, adsLineLeaf c (Q a) = adsBetween c ∧
        (∀ a b, a ≠ b → Disjoint (adsLineLeaf c (Q a)) (adsLineLeaf c (Q b))) ∧
        (∀ s a, U s '' adsLineLeaf c (Q a) = adsLineLeaf c (Q (a + s))) ∧
        (∀ a, Nonempty (adsLineLeaf c (Q a) ≃ₜ ℝ × Ioi (0 : ℝ))) ∧
        ∀ a, closure (adsLineLeaf c (Q a)) = adsLineLeaf c (Q a) ∪ (c ∪ adsConjGeod c) ∧
          c ∪ adsConjGeod c ⊆ {w : AdSCover 2 | (adsCover w : KAmb 2) ∈ Q a} ∧
          frontier ((↑) ⁻¹' adsLineLeaf c (Q a) :
              Set {w : AdSCover 2 // (adsCover w : KAmb 2) ∈ Q a}) = (↑) ⁻¹' (c ∪ adsConjGeod c)) ∧
      ∀ a₁ a₂, a₁ < a₂ →
        (adsLineCut c (Q a₁) (Q a₂))ᶜ = adsLineWedge c Q a₁ a₂ ∪ adsLineRest c Q a₁ a₂ ∧
        (fun x => connectedComponentIn (adsLineCut c (Q a₁) (Q a₂))ᶜ x) ''
          (adsLineCut c (Q a₁) (Q a₂))ᶜ = {adsLineWedge c Q a₁ a₂, adsLineRest c Q a₁ a₂} ∧
        adsLineWedge c Q a₁ a₂ ≠ adsLineRest c Q a₁ a₂ ∧
        adsLineWedge c Q a₁ a₂ ⊆ adsBetween c ∧
        adsCoverCausality.Iminus ⊤ c ⊆ adsLineRest c Q a₁ a₂ ∧
        adsCoverCausality.Iplus ⊤ (adsConjGeod c) ⊆ adsLineRest c Q a₁ a₂ ∧
        ¬ adsCoverCausality.Iplus ⊤ c ⊆ adsLineWedge c Q a₁ a₂ ∧
        ¬ adsCoverCausality.Iplus ⊤ c ⊆ adsLineRest c Q a₁ a₂ := by
  intro c
  obtain ⟨hc, γ, -, hγ0, -, hγ⟩ := adsNullLine_spec hv0 hv hpv
  obtain ⟨Q, U, h⟩ := hc.exists_data
  have hz : z ∈ c := by change z ∈ adsNullLine z v; rw [hγ]; exact ⟨0, hγ0⟩
  refine ⟨hc, hc.adsConjGeod, adsConjGeod_eq_firstConj c, Q, U,
    ⟨h.continuous, h.add, fun s hs => ?_, fun s w hw => hw.elim (h.fix s w) (h.fix_conj s w), h.stab⟩,
    ⟨h.plane, h.plane_unique, h.image_plane⟩,
    ⟨h.iUnion_leaf, h.disjoint_leaf, h.image_leaf, h.leafHomeo,
      fun a => ⟨h.closure_leaf a, (h.frontier_leaf a).2, (h.frontier_leaf a).1⟩⟩, fun a₁ a₂ h12 => ?_⟩
  · obtain ⟨k, hk⟩ := h.lift
    exact ⟨k, adsPhotonLor s, adsPhotonLor_isParabolic hs, hk s⟩
  · obtain ⟨h1, -, h2, h3⟩ := h.components h12
    have h4 := h.future_not_subset a₁ a₂ hz univ_mem
    rw [inter_univ] at h4
    exact ⟨h1, h2, h3, adsLineWedge_subset_between c Q a₁ a₂, (h.rest a₁ a₂ h12).2.2.1,
      (h.rest a₁ a₂ h12).2.2.2, h4.1, h4.2⟩

/-- `v = e₀ + e₁` satisfies the hypotheses at the base point, and the lift of its line is `c̃`. -/
theorem adsPhotonDir_props : adsPhotonDir ≠ 0 ∧ kForm (-1) adsPhotonDir = 0 ∧
    kPolar (-1) (adsCover (adsCentre 0 : AdSCover 2) : KAmb 2) adsPhotonDir = 0 ∧
    adsNullLine (adsCentre 0) adsPhotonDir = adsPhotonGeod := by
  have h0 : adsPhotonDir ≠ 0 := fun h => by
    have := congrArg (fun q : KAmb 2 => q.2.1) h; simp [adsPhotonDir] at this
  have h1 : kForm (-1) adsPhotonDir = 0 := by simp [kForm, adsPhotonDir, Causal.Flat.minkQ, eSp]
  have h2 : kPolar (-1) (adsCover (adsCentre 0 : AdSCover 2) : KAmb 2) adsPhotonDir = 0 := by
    rw [adsCover_adsCentre_zero, kPolar_kBase]; rfl
  refine ⟨h0, h1, h2, ?_⟩
  obtain ⟨-, γ, hγ, hγ0, hγs, hr⟩ := adsNullLine_spec h0 h1 h2
  rw [hr]
  refine congrArg range (isCoveringMap_adsCover.eq_of_comp_eq hγ continuous_adsPhotonPt
    (funext fun s => Subtype.ext ?_) 0 (hγ0.trans adsPhotonPt_zero.symm))
  change (adsCover (γ s) : KAmb 2) = adsCoverMap (adsPhotonPt s)
  rw [hγs, adsCover_adsCentre_zero, adsCoverMap_adsPhotonPt]

/-- **Instance** (`v = e₀ + e₁`, `a₁ = 0`, `a₂ = 1`): the data of record is the data of the lift of the line
of `v` through the base point; `(π/2, 0)` lies on `P₀ ⊆ I⁺(c̃)`, in neither component, and `U₁` carries it to
`P₁`; the point of coordinates `(0, 1, 1/2)` lies in `W`; `(4, 0) ∈ I⁺(c̃₊)`, `(−1, 0) ∈ I⁻(c̃)` and the point
of coordinates `(0, 1, 2)`, which is in `I⁺(c̃)`, lie in `D`. -/
theorem adsPhotonData_instance :
    IsAdsPhotonData (adsNullLine (adsCentre 0) adsPhotonDir) adsPhotonPlane adsPhotonU ∧
    (mk (π / 2) 0 : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) ∧
    (mk (π / 2) 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ adsPhotonGeod ∧
    (mk (π / 2) 0 : AdSCover 2) ∉ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 ∪
      adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
    adsPhotonU 1 (mk (π / 2) 0) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1) ∧
    adsPhotonLift (0, 1, 1 / 2) ∈ adsLineWedge adsPhotonGeod adsPhotonPlane 0 1 ∧
    (mk 4 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod adsPhotonGeod) ∩
      adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
    (mk (-1) 0 : AdSCover 2) ∈ adsCoverCausality.Iminus ⊤ adsPhotonGeod ∩
      adsLineRest adsPhotonGeod adsPhotonPlane 0 1 ∧
    adsPhotonLift (0, 1, 2) ∈ adsCoverCausality.Iplus ⊤ adsPhotonGeod ∩
      adsLineRest adsPhotonGeod adsPhotonPlane 0 1 := by
  have h := isAdsPhotonData_record
  have hR := h.rest 0 1 one_pos
  have e0 : adsPhotonHt (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by simp [adsPhotonHt]
  have hpi := pi_pos
  have hE : (mk (π / 2) 0 : AdSCover 2) ∈ adsBetween adsPhotonGeod := by
    rw [mem_adsBetween_photon, space_mk, angle_mk, e0]; constructor <;> linarith
  have hP : (mk (π / 2) 0 : AdSCover 2) ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0) :=
    mem_adsLineLeaf_photon.2 ⟨hE, by simp [adsPhotonSlope]⟩
  have h4 : (mk 4 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod adsPhotonGeod) := by
    rw [mem_iplus_conj_adsPhotonGeod, space_mk, angle_mk, e0]; linarith [Real.pi_lt_four]
  have h5 : (mk (-1) 0 : AdSCover 2) ∈ adsCoverCausality.Iminus ⊤ adsPhotonGeod := by
    rw [mem_iminus_adsPhotonGeod, space_mk, angle_mk, e0]; norm_num
  obtain ⟨h6, -, -, h7⟩ := adsPhotonLift_spec (p := (0, 1, 1 / 2)) one_pos
  obtain ⟨h8, -, -, h9⟩ := adsPhotonLift_spec (p := (0, 1, 2)) one_pos
  refine ⟨by rw [adsPhotonDir_props.2.2.2]; exact h, hP, hE.1, ?_, ?_,
    mem_adsLineWedge_photon.2 ⟨h6, by rw [h7]; constructor <;> norm_num⟩, ⟨h4, hR.2.2.2 h4⟩,
    ⟨h5, hR.2.2.1 h5⟩, h8.1, h.leaf_subset_rest (a := 2) (by norm_num) (by norm_num)
      (fun h' => by linarith [h'.2]) (mem_adsLineLeaf_photon.2 ⟨h8, h9⟩)⟩
  · rw [← (h.components one_pos).1]
    exact fun h' => h' (Or.inl (subset_closure hP))
  · have := h.image_leaf 1 0
    rw [zero_add] at this
    exact this ▸ mem_image_of_mem _ hP

end GX
