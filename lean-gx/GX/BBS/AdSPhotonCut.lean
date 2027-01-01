import GX.BBS.AdSCutGlue

/-!
# `ũAdS₃` cut along a light-like half-plane bounded by a light-like geodesic `c` and glued back (BBS § 3.7): a singular AdS spacetime with one singular line, `c`, light-like of degree 2, with the criterion for its sign: the printed one when `g` is the gluing map, the opposite one when `g` is the factor of `ρ(γ₀)`; there are two such half-planes, and each is space-like to `c`

Target `T-bbs-ads-photon-cut`, first file (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1443–1447. No label is marked. 0 `sorry`, standard axioms only.

> Similarly to what happens for tachyons, there is an alternative way to construct light-like singularities. Let $L^+$ be the unique light-like half-plane bounded by $c$ and contained in the
> causal future of $c$. Cut $\uAdS_3$ along $L^+$, and glue back by an isometry $\gamma$ fixing pointwise $c$: the result is a singular spacetime containing a light-like singularity of degree $2$.
> Furthermore, this light-like singularity is positive if and only if $\gamma$ sends every point of $L^+$ in its own causal past. (l.1443–1447)

## The first sentence

It is not right as printed, and the rest does not need it. **`light_halfPlanes`**, for every light-like geodesic `c`: `c` bounds exactly **two** light-like half-planes, the parts into which it cuts the only totally geodesic plane through it that is not time-like (`lightHyper_spec`, at `c̃`), and each point of
either is **space-like to every point of `c`**; so neither half-plane is in the causal future of `c`, and there are two, not one. Both are in the closure of `I⁺(c)`, and of `I⁻(c)`. (For a space-like `c` the half-plane `L₁⁺` of l.1283–1284 is in the causal
future of `c`, `GX.CutGlueAdS.nullPlane_causal`; by hand, when `c` becomes light-like, the light-like segments that join its points to `c` go to infinity.) The sentence stands in this form: « Let `L⁺` be one of the two light-like half-planes bounded by `c`; both are in the closure of the causal future of `c` ». The
construction and the criterion are proved below for **each** of the two.

## Main declarations (namespace `GX.PhotonCut`)

`c̃ = GX.adsPhotonGeod = {p₀ + s (e₀ + e₁)}`; the light-like plane is `t = y₁, |θ| < π/2`; `lightHalf ε`, `ε = ±1`, its halves `ε y₂ > 0`; `γ = U_s = GX.adsPhotonU s`.

* **The half-planes**: `IsLightHalfPlane c H`, from the text; `isLightHalfPlane_iff`; `light_halfPlanes`. `lightHeight`, `θ − α(y)`: `> 0` on `I⁺(c̃)`, `< 0` on `I⁻(c̃)`; it increases along the chronological order.
* **`push_iff`**: on the plane `U_s` is `(x₀; t, y₁, y₂) ↦ (x₀; t + s y₂, y₁ + s y₂, y₂)`; `γ x ≤ x` iff `ε s ≤ 0`, `x ≤ γ x` iff `0 ≤ ε s`, on the half `ε`: one `γ` moves the two halves in opposite senses.
* **The circle** `IsLightCut Δ ε s s₀`, `exists_isLightCut`. **The space** `IsLightCut.Space`, `IsLightCut.str`, a case of `GX.CutGlueAdS.IsConeGlue`.
* **The rule** `IsLightCut.maps_spec`: the class map `w ↦ [w]`, and `K = crossMap`, with `K w = [w]` on the past side and `K w = [γ w]` on the future side. `IsLightCut.continuation`, on curves: a time-like curve that ends at `x` is
  continued by one that starts at a point of `L⁺` iff this point is `γ x`. `IsLightCut.unique`, `unique_circle`, `str_unique`: the rule determines the space off the line, and the structure, line included.
* **The spacetime** `IsLightCut.cut_singular`. **The criterion** `IsLightCut.criterion`, `IsLightCut.link_signs`.
* **Every light-like geodesic** `cut_every`: every `c`, every light-like half-plane bounded by `c`, every isometry `γ ≠ 1` fixing `c` pointwise; `exists_cut_data`. **Instances** `cut_instance`, `ε = ±1`, `s = ±1`.

## The sign, derived from the rule

A time-like curve crosses `L⁺` from the past side (`t < y₁`) to the future side, and is continued from `γ x`: `[x]` on the past copy is `[γ x]` on the future copy. At `p = (1; 1, 0)`, with the orientation `(t, y₁, y₂)`, `vol(p, u, ε e₂) = −ε n(u)`, `n = t − y₁`: the positive sense
crosses the half `y₂ > 0` from the past side to the future side, and the half `y₂ < 0` the other way (`IsLightCut.side`). So the lifted holonomy, the factor of `ρ(γ₀)` (l.739), is `γ⁻¹ = U_{−s}` for `ε = 1` and `γ = U_s` for `ε = −1`; `U_r` moves `(1; 0, 0)` by `r e₂`, in the
positive sense iff `r < 0`. Hence `g x ≥ x` (l.919–921) iff `ε s > 0`, iff `γ` sends every point of `L⁺` to its causal **future**: `IsPositive`. With `g` the gluing map, the inverse, iff `γ` sends every point of `L⁺` in its causal **past**, as printed: `IsPositiveGlue`.

## Hypothesis checklist: l.1443–1447

| BBS | here |
|---|---|
| « the unique light-like half-plane bounded by `c` » | ✗ there are two (`light_halfPlanes`); each is treated |
| « contained in the causal future of `c` » | ✗ no point of either is; in the closure of it |
| « cut `ũAdS₃` along `L⁺`, and glue back » | ✓ the rule of l.1286–1288, « similarly to what happens for tachyons »: `maps_spec`, `continuation`, `unique`; ⚠ the space, with the line: SCOPE (b) |
| « an isometry `γ` fixing pointwise `c` » | ⚠ reading: a lift of an element of `G₋₁`; these are the `U_s` (`GX.exists_eq_adsPhotonU`); by hand, no other isometry that fixes `c` pointwise carries `L⁺` onto itself; `γ ≠ 1` |
| « a singular spacetime containing a light-like singularity of degree `2` » | ✓ exactly one line, every link |
| « positive if and only if `γ` sends every point of `L⁺` in its own causal past » | ⚠ true for `IsPositiveGlue`, false for `IsPositive`: SCOPE (c) |

## SCOPE (disclosed)

* **(a)** The maps are given at the geodesic of record, and by `cut_every` for every light-like `c`. An isometry that reverses the orientation and fixes `c` pointwise exchanges the two halves (by hand), so it does not glue `L⁺` back.
* **(b) The space**, of record by DEC-375 (a). The rule says nothing of the neighbourhoods of the points of `c`; here they are those of `ũAdS₃` (`cut_singular`). By hand, the space is the quotient of `ũAdS₃` cut open along `L⁺` by `x ∼ γ x`. `unique` takes the rule as two maps, not on curves.
* **(c) « Positive ».** The author means the convention of record (OQ-179, DEC-388), so l.1446–1447 is right as printed.
* **(d) Not here**: a time orientation or a causality on the space, second countability, the degrees `2k`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Convex.isConnected`, `isPreconnected_iff_subset_of_disjoint_closed`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal Module

namespace GX

open AdSCover CutGlueAdS

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The direction `p = (1; 1, 0)` of `c̃` at `p₀`, `GX.adsPhotonRay`. -/
local notation "pᵥ" => adsPhotonRay

namespace PhotonCut

/-! ## 1. The two light-like half-planes bounded by `c̃` -/

section HalfPlane

/-- The **height** `θ − α(y)`, `α(y) = arcsin (y₁/√(1 + |y|²))`, of a point `(θ, y)` above the light-like plane through the light-like geodesic `c̃`. -/
def lightHeight (w : AdSCover 2) : ℝ := w.angle - adsPhotonHt w.space

/-- **The light-like totally geodesic plane through `c̃`**, `{t = y₁, |θ| < π/2}` (`GX.PhotonCut.mem_lightPlane_iff`). -/
def lightPlane : Set (AdSCover 2) := {w | lightHeight w = 0}

/-- **Its two halves**, `y₂ > 0` for `ε = 1` and `y₂ < 0` for `ε = −1`: the printed `L⁺` is one of them. -/
def lightHalf (ε : ℝ) : Set (AdSCover 2) := {w | lightHeight w = 0 ∧ 0 < ε * w.space 1}

theorem continuous_lightHeight : Continuous lightHeight := continuous_angle.sub (continuous_adsPhotonHt.comp continuous_space)

/-- **The points above the plane are those of `I⁺(c̃)`, the points below it those of `I⁻(c̃)`.** -/
theorem lightHeight_sign_iff (w : AdSCover 2) : (0 < lightHeight w ↔ w ∈ adsCoverCausality.Iplus ⊤ adsPhotonGeod) ∧
    (lightHeight w < 0 ↔ w ∈ adsCoverCausality.Iminus ⊤ adsPhotonGeod) := by
  rw [mem_iplus_adsPhotonGeod, mem_iminus_adsPhotonGeod, lightHeight, sub_pos, sub_neg]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem mem_geod_iff (w : AdSCover 2) : w ∈ adsPhotonGeod ↔ lightHeight w = 0 ∧ w.space 1 = 0 := by
  rw [mem_adsPhotonGeod_iff, lightHeight, sub_eq_zero]

theorem lightHalf_union_geod {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : lightHalf ε ∪ adsPhotonGeod = {w | lightHeight w = 0 ∧ 0 ≤ ε * w.space 1} := by
  ext w
  have h0 : ε * w.space 1 = 0 ↔ w.space 1 = 0 := by rcases hε with rfl | rfl <;> simp
  rw [mem_union, mem_geod_iff, mem_setOf_eq, lightHalf, mem_setOf_eq, le_iff_eq_or_lt, eq_comm (a := (0 : ℝ)), h0]
  tauto

/-- **`L⁺ ∪ c̃` is closed in `ũAdS₃`**, for each half. -/
theorem isClosed_lightHalf_union_geod {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : IsClosed (lightHalf ε ∪ adsPhotonGeod) := by
  rw [lightHalf_union_geod hε]
  exact (isClosed_eq continuous_lightHeight continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul (continuous_space_apply 1)))

theorem coords_sq (w : AdSCover 2) : (adsCoverMap w).1 ^ 2 + (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
  have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  rw [hx, ht, ← adsRad_sq_two]; linear_combination adsRad w.space ^ 2 * Real.sin_sq_add_cos_sq w.angle

/-- **The sign of the height, for `|θ| < π/2`, is that of `n = t − y₁`.** -/
theorem lightHeight_sign {w : AdSCover 2} (h1 : -(π / 2) < w.angle) (h2 : w.angle < π / 2) :
    (lightHeight w < 0 ↔ (adsCoverMap w).2.1 < w.space 0) ∧ (0 < lightHeight w ↔ w.space 0 < (adsCoverMap w).2.1) := by
  have hr := adsRad_pos w.space
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  have h3 := adsPhotonHt_mem w.space
  have h4 := sin_adsPhotonHt w.space
  have hm := Real.strictMonoOn_sin.lt_iff_lt (a := w.angle) (b := adsPhotonHt w.space) ⟨h1.le, h2.le⟩ ⟨h3.1.le, h3.2.le⟩
  have hm' := Real.strictMonoOn_sin.lt_iff_lt (b := w.angle) (a := adsPhotonHt w.space) ⟨h3.1.le, h3.2.le⟩ ⟨h1.le, h2.le⟩
  rw [h4] at hm hm'
  rw [lightHeight, sub_neg, sub_pos, ← hm, ← hm', ht, lt_div_iff₀ hr, div_lt_iff₀ hr, mul_comm]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The light-like plane is the part `|θ| < π/2` of the light-like hyperplane `t = y₁`. -/
theorem mem_lightPlane_iff (w : AdSCover 2) :
    w ∈ lightPlane ↔ (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 0 := by
  show lightHeight w = 0 ↔ _
  constructor
  · intro h
    have h1 : w.angle = adsPhotonHt w.space := sub_eq_zero.1 h
    have h2 := adsPhotonHt_mem w.space
    rw [← h1] at h2
    obtain ⟨k1, k2⟩ := lightHeight_sign h2.1 h2.2
    exact ⟨h2, le_antisymm (not_lt.1 (k2.not.1 (by rw [h]; exact lt_irrefl _))) (not_lt.1 (k1.not.1 (by rw [h]; exact lt_irrefl _)))⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨k1, k2⟩ := lightHeight_sign h2.1 h2.2
    exact le_antisymm (not_lt.1 (k2.not.2 (by rw [h3]; exact lt_irrefl _))) (not_lt.1 (k1.not.2 (by rw [h3]; exact lt_irrefl _)))

/-- On the light-like plane, `x₀ = √(1 + y₂²)` and `tan θ = y₁/x₀`. -/
theorem lightPlane_coords {w : AdSCover 2} (hw : w ∈ lightPlane) : (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 0 ∧
    0 < (adsCoverMap w).1 ∧ (adsCoverMap w).1 ^ 2 = 1 + w.space 1 ^ 2 ∧ Real.tan w.angle = w.space 0 / (adsCoverMap w).1 := by
  obtain ⟨h1, h2⟩ := (mem_lightPlane_iff w).1 hw
  have hr := adsRad_pos w.space
  have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  have hc := Real.cos_pos_of_mem_Ioo h1
  refine ⟨h1, h2, hx ▸ mul_pos hr hc, ?_, ?_⟩
  · have h4 := coords_sq w
    rw [h2] at h4; linarith
  · rw [← h2, hx, ht, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hr.ne']

/-- The height is `θ` less `π/2`, plus the spherical distance to `e₁`. -/
theorem lightHeight_eq (w : AdSCover 2) : lightHeight w = w.angle - π / 2 +
    InnerProductGeometry.angle (adsConfVec w) (WithLp.toLp 2 ((0 : ℝ), (eSp 0 : EuclideanSpace ℝ (Fin 2)))) := by
  have h1 : ‖(WithLp.toLp 2 ((0 : ℝ), (eSp 0 : EuclideanSpace ℝ (Fin 2))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [eSp]
  rw [lightHeight, adsPhotonHt, Real.arcsin_eq_pi_div_two_sub_arccos, InnerProductGeometry.angle, h1, norm_adsConfVec, mul_one]
  have h2 : inner ℝ (adsConfVec w) (WithLp.toLp 2 ((0 : ℝ), (eSp 0 : EuclideanSpace ℝ (Fin 2)))) = w.space 0 := by
    simp [adsConfVec, eSp, EuclideanSpace.inner_single_right]
  rw [h2]; ring

/-- **The height increases along the chronological order, and does not decrease along the causal one.** -/
theorem lightHeight_mono {z w : AdSCover 2} : (adsCoverCausality.lt ⊤ z w → lightHeight z < lightHeight w) ∧
    (adsCoverCausality.le ⊤ z w → lightHeight z ≤ lightHeight w) := by
  have h : lightHeight z + (w.angle - z.angle) - adsSphDist z w ≤ lightHeight w := by
    rw [lightHeight_eq, lightHeight_eq, adsSphDist_eq_angle]
    have := InnerProductGeometry.angle_le_angle_add_angle (adsConfVec z) (adsConfVec w)
      (WithLp.toLp 2 ((0 : ℝ), (eSp 0 : EuclideanSpace ℝ (Fin 2))))
    linarith
  exact ⟨fun h1 => by linarith [adsSphDist_lt_of_adsCoverCausality_lt h1], fun h1 => by linarith [adsSphDist_le_of_adsCoverCausality_le h1]⟩

theorem lightHeight_mk (θ : ℝ) (w : AdSCover 2) : lightHeight (AdSCover.mk θ w.space) = lightHeight w + (θ - w.angle) := by
  show θ - _ = w.angle - _ + _
  rw [show (AdSCover.mk θ w.space : AdSCover 2).space = w.space from rfl]; ring

/-- Every point of the light-like plane is a limit of points of `I⁺(c̃)` and of points of `I⁻(c̃)`. -/
theorem lightPlane_subset_closure : lightPlane ⊆ closure (adsCoverCausality.Iplus ⊤ adsPhotonGeod) ∩ closure (adsCoverCausality.Iminus ⊤ adsPhotonGeod) := by
  intro w hw
  have hw : lightHeight w = 0 := hw
  refine ⟨mem_closure_vertical 1 ?_, mem_closure_vertical (-1) ?_⟩ <;> filter_upwards [self_mem_nhdsWithin] with δ hδ
  · refine (lightHeight_sign_iff _).1.1 ?_
    rw [lightHeight_mk, hw]; have : 0 < δ := hδ; linarith
  · refine (lightHeight_sign_iff _).2.1 ?_
    rw [lightHeight_mk, hw]; have : 0 < δ := hδ; linarith

/-- **Every point of the light-like plane off `c̃` is space-like to every point of `c̃`**: `⟨c̃(s), w⟩ = √(1 + y₂²) > 1`, and neither point is in the causal
future of the other. -/
theorem lightPlane_spacelike {w z : AdSCover 2} (hw : w ∈ lightPlane) (h0 : w.space 1 ≠ 0) (hz : z ∈ adsPhotonGeod) :
    kPolar (-1) (adsCover z : KAmb 2) (adsCover w : KAmb 2) = √(1 + w.space 1 ^ 2) ∧ 1 < kPolar (-1) (adsCover z : KAmb 2) (adsCover w : KAmb 2) ∧
      ¬ adsCoverCausality.le ⊤ z w ∧ ¬ adsCoverCausality.le ⊤ w z := by
  obtain ⟨a1, a2, a3, a4, -⟩ := lightPlane_coords hw
  obtain ⟨b1, -, -⟩ := lightPlane_coords ((mem_geod_iff z).1 hz).1
  have hP : kPolar (-1) (adsCover z : KAmb 2) (adsCover w : KAmb 2) = (adsCoverMap w).1 := by
    obtain ⟨s, rfl⟩ := hz
    rw [coe_adsCover, coe_adsCover, adsCoverMap_adsPhotonPt, kPolar, minkB_two]
    have e : (adsCoverMap w).2.2 0 = w.space 0 := rfl
    simp [kBase, adsPhotonDir, eSp, a2, e]
  have hx : (adsCoverMap w).1 = √(1 + w.space 1 ^ 2) := by rw [← a4, Real.sqrt_sq a3.le]
  have h1 : 1 < (adsCoverMap w).1 := by
    have := sq_pos_of_ne_zero h0
    nlinarith
  have h2 : Real.cos (adsSphDist z w) < Real.cos (w.angle - z.angle) := by
    have h3 := kPolar_adsCover z w
    rw [hP] at h3
    have h4 := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
    by_contra h5
    nlinarith [not_lt.1 h5]
  have hd := adsSphDist_nonneg z w
  refine ⟨hP.trans hx, hP ▸ h1, fun h => ?_, fun h => ?_⟩
  · have h3 := adsSphDist_le_of_adsCoverCausality_le h
    exact absurd h2 (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi hd (by linarith [a1.1, a1.2, b1.1, b1.2]) h3))
  · have h3 := adsSphDist_le_of_adsCoverCausality_le h
    rw [adsSphDist_comm] at h3
    rw [← Real.cos_neg (w.angle - z.angle)] at h2
    exact absurd h2 (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi hd (by linarith [a1.1, a1.2, b1.1, b1.2]) (by linarith)))

/-- **The causal order along the light-like geodesics of the plane**, those `y₂ = const`: two points `x`, `x'` of the plane with the same `y₂` have
`⟨x, x'⟩ = 1`, neither is in the chronological past of the other, and `x ≤ x'` iff `y₁ ≤ y₁'`. -/
theorem lightPlane_order {x x' : AdSCover 2} (hx : x ∈ lightPlane) (hx' : x' ∈ lightPlane) (h : x.space 1 = x'.space 1) :
    kPolar (-1) (adsCover x : KAmb 2) (adsCover x' : KAmb 2) = 1 ∧ ¬ adsCoverCausality.lt ⊤ x x' ∧
      (adsCoverCausality.le ⊤ x x' ↔ x.space 0 ≤ x'.space 0) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := lightPlane_coords hx
  obtain ⟨b1, b2, b3, b4, b5⟩ := lightPlane_coords hx'
  have e : (adsCoverMap x).1 = (adsCoverMap x').1 := (sq_eq_sq₀ a3.le b3.le).1 (by rw [a4, b4, h])
  have hP : kPolar (-1) (adsCover x : KAmb 2) (adsCover x' : KAmb 2) = 1 := by
    rw [kPolar, minkB_two]
    show (adsCoverMap x).1 * (adsCoverMap x').1 + -1 * (-((adsCoverMap x).2.1 * (adsCoverMap x').2.1) + x.space 0 * x'.space 0 +
      x.space 1 * x'.space 1) = 1
    rw [← e, a2, b2, ← h]; linear_combination a4
  have hd : adsSphDist x x' = |x'.angle - x.angle| := by
    have h1 := kPolar_adsCover x x'
    rw [hP] at h1
    have h2 := (mul_eq_zero.1 (by linarith : adsRad x.space * adsRad x'.space * (Real.cos (x'.angle - x.angle) - Real.cos (adsSphDist x x')) = 0)).resolve_left
      (mul_pos (adsRad_pos _) (adsRad_pos _)).ne'
    refine Real.injOn_cos ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩ ⟨abs_nonneg _, ?_⟩ ?_
    · rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
    · rw [Real.cos_abs]; linarith
  refine ⟨hP, fun h1 => ?_, ?_⟩
  · have := adsSphDist_lt_of_adsCoverCausality_lt h1
    rw [hd] at this
    exact absurd (le_abs_self _) (not_le.2 this)
  · rw [adsCoverCausality_le_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial, hd,
      show |x'.angle - x.angle| ≤ x'.angle - x.angle ↔ 0 ≤ x'.angle - x.angle from
        ⟨fun h => (abs_nonneg _).trans h, fun h => (abs_of_nonneg h).le⟩, sub_nonneg,
      ← Real.strictMonoOn_tan.le_iff_le a1 b1, a5, b5, e, div_le_div_iff_of_pos_right b3]

/-! ### The light-like plane as a totally geodesic plane, and for every light-like geodesic -/

/-- The linear form `n = t − y₁`. -/
def lightForm : KAmb 2 →ₗ[ℝ] ℝ where
  toFun w := w.2.1 - w.2.2 0
  map_add' v w := by simp; ring
  map_smul' c w := by simp; ring

/-- The linear hyperplane `t = y₁`. -/
def lightHyper : Submodule ℝ (KAmb 2) := LinearMap.ker lightForm

theorem mem_lightHyper {w : KAmb 2} : w ∈ lightHyper ↔ w.2.1 = w.2.2 0 := sub_eq_zero

/-- **The totally geodesic plane `t = y₁` contains `c̃`, is not time-like, and is the only one.** -/
theorem lightHyper_spec : finrank ℝ lightHyper = 3 ∧ IsKTotGeodPlane (-1) (kSection (-1) lightHyper) ∧ ¬ IsKTimelikeTGPlane (-1) lightHyper ∧
    (∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) lightHyper) ∧
    ∀ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 → ¬ IsKTimelikeTGPlane (-1) V → (∀ z ∈ adsPhotonGeod, (adsCover z : KAmb 2) ∈ kSection (-1) V) →
      V = lightHyper := by
  have h3 : finrank ℝ lightHyper = 3 := by
    have hrange : LinearMap.range lightForm = ⊤ := by
      refine LinearMap.range_eq_top.2 fun c => ⟨((0 : ℝ), mink3 c 0 0), ?_⟩
      change (mink3 c 0 0).1 - (mink3 c 0 0).2 0 = c
      simp
    have h := LinearMap.finrank_range_add_finrank_ker lightForm
    rw [hrange, finrank_top, Module.finrank_self, finrank_kAmb_two] at h
    change finrank ℝ (LinearMap.ker lightForm) = 3
    omega
  have hb : kBase 2 ∈ lightHyper := by simp [mem_lightHyper, kBase]
  have hd : adsPhotonDir ∈ lightHyper := by simp [mem_lightHyper, adsPhotonDir, eSp]
  refine ⟨h3, ⟨_, h3, ⟨_, kBase_mem _, hb⟩, rfl⟩, fun hT => ?_, adsPhotonGeod_subset_iff.2 ⟨hb, hd⟩, fun V hV hT hc => ?_⟩
  · obtain ⟨v, hv, hneg⟩ := ((kTGPlane_type_iff (by norm_num) ⟨kBase_mem _, hb⟩).2).1 hT
    obtain ⟨h1, h2⟩ := mem_kTangentAt.1 hv
    rw [kPolar_kBase] at h2
    rw [kMetric_neg_one, minkQ_coords, mem_lightHyper.1 h1, h2] at hneg
    nlinarith [sq_nonneg (v.2.2 1)]
  · obtain ⟨h0, h1⟩ := adsPhotonGeod_subset_iff.1 hc
    have hlt : V < ⊤ := lt_top_iff_ne_top.2 fun h => by
      rw [h, finrank_top, finrank_kAmb_two] at hV; omega
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top V hlt
    have key : ∀ w : KAmb 2, f w = (w.2.1 - w.2.2 0) * f ((0 : ℝ), mink3 1 0 0) + w.2.2 1 * f ((0 : ℝ), mink3 0 0 1) := by
      intro w
      have e : w = w.1 • kBase 2 + w.2.2 0 • adsPhotonDir + (w.2.1 - w.2.2 0) • (((0 : ℝ), mink3 1 0 0) : KAmb 2) +
          w.2.2 1 • (((0 : ℝ), mink3 0 0 1) : KAmb 2) := by
        refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [kBase, adsPhotonDir, eSp]
      have k0 : f (kBase 2) = 0 := hf h0
      have k1 : f adsPhotonDir = 0 := hf h1
      conv_lhs => rw [e]
      simp only [map_add, map_smul, k0, k1, smul_eq_mul]
      ring
    set β := f ((0 : ℝ), mink3 1 0 0)
    set γ := f ((0 : ℝ), mink3 0 0 1)
    have hle : V ≤ LinearMap.ker f := hf
    by_cases hγ : γ = 0
    · have hβ : β ≠ 0 := fun hβ => hf0 (LinearMap.ext fun w => by rw [key, hβ, hγ]; simp)
      refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) (hV.trans h3.symm)
      have h2 : f w = 0 := hf hw
      rw [key, hγ, mul_zero, add_zero] at h2
      exact mem_lightHyper.2 (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hβ))
    · have e : V = adsPhotonPlane (-β / γ) := by
        refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) (hV.trans (adsPhotonPlane_spec _).1.symm)
        have : (w.2.1 - w.2.2 0) * β + w.2.2 1 * γ = 0 := by rw [← key]; exact hf hw
        rw [mem_adsPhotonPlane]; field_simp; linarith
      exact absurd (e ▸ (adsPhotonPlane_spec _).2.2.1) hT

theorem mem_section_iff (w : AdSCover 2) : (adsCover w : KAmb 2) ∈ kSection (-1) lightHyper ↔ (adsCoverMap w).2.1 = w.space 0 := by
  rw [adsCover_mem_kSection_iff, mem_lightHyper]; rfl

/-- A graph `θ = α(y)` over a convex set of `y` is connected. -/
theorem isConnected_graph {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsConnected A) : IsConnected {w : AdSCover 2 | lightHeight w = 0 ∧ w.space ∈ A} := by
  have h := hA.image (fun y => (AdSCover.mk (adsPhotonHt y) y : AdSCover 2))
    (continuous_mk.comp (continuous_adsPhotonHt.prodMk continuous_id)).continuousOn
  convert h using 1
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨w.space, h2, ?_⟩
    show AdSCover.mk (adsPhotonHt w.space) w.space = w
    rw [← sub_eq_zero.1 h1]; rfl
  · rintro ⟨y, hy, rfl⟩
    exact ⟨sub_self _, hy⟩

/-- **The two halves at `c̃`.** The component of `c̃` in the section `t = y₁` is the light-like plane; it is the disjoint union of `c̃` and of the two
halves; each half is connected, and `c̃` is its boundary. -/
theorem lightHalf_spec : (∀ z ∈ adsPhotonGeod, connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) lightHyper} z = lightPlane) ∧
    lightPlane = lightHalf 1 ∪ lightHalf (-1) ∪ adsPhotonGeod ∧ Disjoint (lightHalf 1) (lightHalf (-1)) ∧
    ∀ ε : ℝ, ε = 1 ∨ ε = -1 → IsConnected (lightHalf ε) ∧ closure (lightHalf ε) = lightHalf ε ∪ adsPhotonGeod ∧ Disjoint (lightHalf ε) adsPhotonGeod := by
  refine ⟨fun z hz => ?_, ?_, ?_, fun ε hε => ⟨?_, ?_, ?_⟩⟩
  · have hc : IsConnected lightPlane := by
      have := isConnected_graph (A := univ) isConnected_univ
      convert this using 1
      ext w; simp [lightPlane]
    have hz' := ((mem_geod_iff z).1 hz).1
    refine Subset.antisymm ?_ (hc.isPreconnected.subset_connectedComponentIn hz' fun w hw =>
      (mem_section_iff w).2 ((mem_lightPlane_iff w).1 hw).2)
    set T := connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) lightHyper} z with hT
    have hTS : T ⊆ {w | (adsCover w : KAmb 2) ∈ kSection (-1) lightHyper} := connectedComponentIn_subset _ _
    have hTc : IsPreconnected T := isPreconnected_connectedComponentIn
    have hU : IsOpen {w : AdSCover 2 | |w.angle| < π / 2} := isOpen_lt (continuous_abs.comp continuous_angle) continuous_const
    have hV : IsOpen {w : AdSCover 2 | π / 2 < |w.angle|} := isOpen_lt continuous_const (continuous_abs.comp continuous_angle)
    have h1 : T ⊆ {w : AdSCover 2 | |w.angle| < π / 2} := by
      refine hTc.subset_left_of_subset_union hU hV ?_ (fun w hw => ?_) ⟨z, mem_connectedComponentIn ?_, ?_⟩
      · exact Set.disjoint_left.2 fun w (h1 : |w.angle| < π / 2) (h2 : π / 2 < |w.angle|) => lt_asymm h1 h2
      · have h2 := (mem_section_iff w).1 (hTS hw)
        have h3 := coords_sq w
        rw [h2] at h3
        rcases lt_trichotomy |w.angle| (π / 2) with h | h | h
        · exact Or.inl h
        · have h4 : Real.cos w.angle = 0 := by rw [← Real.cos_abs, h, Real.cos_pi_div_two]
          have h5 : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
          rw [h5, h4] at h3
          nlinarith [sq_nonneg (w.space 1)]
        · exact Or.inr h
      · exact (mem_section_iff z).2 ((mem_lightPlane_iff z).1 hz').2
      · have := ((mem_lightPlane_iff z).1 hz').1
        exact abs_lt.2 this
    exact fun w hw => (mem_lightPlane_iff w).2 ⟨abs_lt.1 (h1 hw), (mem_section_iff w).1 (hTS hw)⟩
  · ext w
    simp only [mem_union, mem_geod_iff, lightPlane, lightHalf, mem_setOf_eq, one_mul, neg_mul, neg_pos]
    rcases lt_trichotomy (w.space 1) 0 with h | h | h
    · simp [h, h.ne, h.le]
    · simp [h]
    · simp [h, h.ne', h.le]
  · refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have := h1.2; have := h2.2; linarith
  · have hA : Convex ℝ {y : EuclideanSpace ℝ (Fin 2) | 0 < ε * y 1} := by
      intro a ha b hb s t hs ht hst
      have ha : 0 < ε * a 1 := ha
      have hb : 0 < ε * b 1 := hb
      show 0 < ε * (s * a 1 + t * b 1)
      rcases hs.eq_or_lt with h | h
      · have : t = 1 := by linarith
        rw [← h, this]; linarith
      · have := mul_pos h ha; have := mul_nonneg ht hb.le
        nlinarith
    refine isConnected_graph (A := {y | 0 < ε * y 1}) (hA.isConnected ⟨ε • eSp 1, ?_⟩)
    show 0 < ε * (ε • (eSp 1 : EuclideanSpace ℝ (Fin 2))) 1
    rcases hε with rfl | rfl <;> simp [eSp]
  · refine Subset.antisymm ((isClosed_lightHalf_union_geod hε).closure_subset_iff.2 subset_union_left) (union_subset subset_closure ?_)
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_geod_iff w).1 hw
    -- the points of the plane over `y + δ ε e₂`
    let f : ℝ → AdSCover 2 := fun δ => AdSCover.mk (adsPhotonHt (w.space + (δ * ε) • eSp 1)) (w.space + (δ * ε) • eSp 1)
    have hf : Continuous f := by
      have h3 : Continuous fun δ : ℝ => w.space + (δ * ε) • (eSp 1 : EuclideanSpace ℝ (Fin 2)) := by fun_prop
      exact continuous_mk.comp ((continuous_adsPhotonHt.comp h3).prodMk h3)
    have hf0 : f 0 = w := by
      show AdSCover.mk (adsPhotonHt (w.space + (0 * ε) • eSp 1)) (w.space + (0 * ε) • eSp 1) = w
      rw [zero_mul, zero_smul, add_zero, ← sub_eq_zero.1 h1]; rfl
    refine mem_closure_of_tendsto (f := f) (b := 𝓝[>] (0 : ℝ)) ((hf.tendsto' 0 w hf0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine ⟨sub_self _, ?_⟩
    show 0 < ε * (w.space + (δ * ε) • (eSp 1 : EuclideanSpace ℝ (Fin 2))) 1
    have hδ : 0 < δ := hδ
    have : (w.space + (δ * ε) • (eSp 1 : EuclideanSpace ℝ (Fin 2))) 1 = δ * ε := by simp [eSp, h2]
    rw [this]
    rcases hε with rfl | rfl <;> linarith
  · refine Set.disjoint_left.2 fun w h1 h2 => ?_
    have := h1.2
    rw [((mem_geod_iff w).1 h2).2, mul_zero] at this; exact lt_irrefl _ this

/-- **A light-like half-plane bounded by `c`**, in the words of the text: a component of `L ∖ c`, where `L` is the component through `c` of a totally geodesic plane that
contains `c` and is not time-like. -/
def IsLightHalfPlane (c H : Set (AdSCover 2)) : Prop :=
  ∃ V : Submodule ℝ (KAmb 2), finrank ℝ V = 3 ∧ ¬ IsKTimelikeTGPlane (-1) V ∧ (∀ z ∈ c, (adsCover z : KAmb 2) ∈ kSection (-1) V) ∧
    ∃ z ∈ c, ∃ w ∈ connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) V} z \ c,
      H = connectedComponentIn (connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) V} z \ c) w

/-- Two connected sets separated by `c` are the components of their union. -/
theorem component_of_separated {X : Type*} [TopologicalSpace X] {A B c : Set X} (hA : IsConnected A) (hAc : closure A = A ∪ c) (hBc : closure B = B ∪ c)
    (hAB : Disjoint A B) (h1 : Disjoint A c) (h2 : Disjoint B c) {w : X} (hw : w ∈ A) : connectedComponentIn (A ∪ B) w = A := by
  refine Subset.antisymm ?_ (hA.isPreconnected.subset_connectedComponentIn hw subset_union_left)
  have hT : connectedComponentIn (A ∪ B) w ⊆ A ∪ B := connectedComponentIn_subset _ _
  have hwT : w ∈ connectedComponentIn (A ∪ B) w := mem_connectedComponentIn (Or.inl hw)
  have h3 := isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_connectedComponentIn (F := A ∪ B) (x := w)) (closure A) (closure B) isClosed_closure isClosed_closure
    (hT.trans (union_subset_union subset_closure subset_closure)) (by
      refine eq_empty_of_forall_notMem fun x ⟨hx, h4, h5⟩ => ?_
      rw [hAc] at h4; rw [hBc] at h5
      rcases hT hx with h6 | h6
      · rcases h5 with h5 | h5
        exacts [Set.disjoint_left.1 hAB h6 h5, Set.disjoint_left.1 h1 h6 h5]
      · rcases h4 with h4 | h4
        exacts [Set.disjoint_left.1 hAB h4 h6, Set.disjoint_left.1 h2 h6 h4])
  rcases h3 with h3 | h3
  · intro x hx
    have h4 := h3 hx
    rw [hAc] at h4
    refine h4.resolve_right fun h5 => ?_
    rcases hT hx with h6 | h6
    exacts [Set.disjoint_left.1 h1 h6 h5, Set.disjoint_left.1 h2 h6 h5]
  · have h4 := h3 hwT
    rw [hBc] at h4
    rcases h4 with h4 | h4
    exacts [absurd h4 (Set.disjoint_left.1 hAB hw), absurd h4 (Set.disjoint_left.1 h1 hw)]

/-- **The light-like half-planes bounded by a light-like geodesic `c`, up to an isometry**: for `φ` an isometry with `φ(c̃) = c`, they are the images by `φ` of the two halves
`y₂ > 0`, `y₂ < 0`. So there are exactly two. -/
theorem isLightHalfPlane_iff {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) {H : Set (AdSCover 2)} :
    IsLightHalfPlane (φ '' adsPhotonGeod) H ↔ H = φ '' lightHalf 1 ∨ H = φ '' lightHalf (-1) := by
  have hsub : ∀ (V : Submodule ℝ (KAmb 2)) (z : AdSCover 2),
      (adsCover (φ z) : KAmb 2) ∈ kSection (-1) (kMap g V) ↔ (adsCover z : KAmb 2) ∈ kSection (-1) V :=
    fun V z => by rw [adsCover_mem_kSection_iff, adsCover_mem_kSection_iff, hφ.coe, mem_kMap]
  have e : ∀ V, kMap g (kMap g⁻¹ V) = V := fun V => by rw [← kMap_mul, mul_inv_cancel, kMap_one]
  have e' : ∀ V, kMap g⁻¹ (kMap g V) = V := fun V => by rw [← kMap_mul, inv_mul_cancel, kMap_one]
  obtain ⟨h1, -, h3, h4, h5⟩ := lightHyper_spec
  obtain ⟨k1, k2, k3, k4⟩ := lightHalf_spec
  have hP := k4 1 (Or.inl rfl)
  have hN := k4 (-1) (Or.inr rfl)
  have h6 : {w | (adsCover w : KAmb 2) ∈ kSection (-1) (kMap g lightHyper)} = φ '' {w | (adsCover w : KAmb 2) ∈ kSection (-1) lightHyper} := by
    ext w
    constructor
    · intro hw
      exact ⟨φ.symm w, (hsub _ _).1 (by rw [φ.apply_symm_apply]; exact hw), φ.apply_symm_apply w⟩
    · rintro ⟨v, hv, rfl⟩; exact (hsub _ _).2 hv
  -- the plane less `c`
  have h7 : ∀ z ∈ adsPhotonGeod, connectedComponentIn {w | (adsCover w : KAmb 2) ∈ kSection (-1) (kMap g lightHyper)} (φ z) \ φ '' adsPhotonGeod =
      φ '' lightHalf 1 ∪ φ '' lightHalf (-1) := fun z hz => by
    rw [h6, ← φ.image_connectedComponentIn (h4 z hz), k1 z hz, k2, ← image_sdiff φ.injective, ← image_union, union_sdiff_right]
    congr 1
    exact (disjoint_union_left.2 ⟨hP.2.2, hN.2.2⟩).sdiff_eq_left
  have hc : ∀ {A B : Set (AdSCover 2)}, IsConnected A ∧ closure A = A ∪ adsPhotonGeod ∧ Disjoint A adsPhotonGeod →
      IsConnected B ∧ closure B = B ∪ adsPhotonGeod ∧ Disjoint B adsPhotonGeod → Disjoint A B → ∀ w ∈ φ '' A, connectedComponentIn (φ '' A ∪ φ '' B) w = φ '' A :=
    fun {A B} ⟨a1, a2, a3⟩ ⟨_, b2, b3⟩ hAB w hw => component_of_separated (c := φ '' adsPhotonGeod) (a1.image φ φ.continuous.continuousOn)
      (by rw [← φ.image_closure, a2, image_union]) (by rw [← φ.image_closure, b2, image_union]) ((disjoint_image_iff φ.injective).2 hAB)
      ((disjoint_image_iff φ.injective).2 a3) ((disjoint_image_iff φ.injective).2 b3) hw
  constructor
  · rintro ⟨V, hV, hT, hVc, _, ⟨z, hz, rfl⟩, w, hw, rfl⟩
    have e1 : V = kMap g lightHyper := by
      rw [← h5 (kMap g⁻¹ V) (by rw [finrank_kMap, hV]) (fun h => hT (e V ▸ isKTimelikeTGPlane_kMap g h)) fun z hz => by
        rw [← hsub, e]; exact hVc _ (mem_image_of_mem φ hz), e]
    rw [e1, h7 z hz] at hw ⊢
    rcases hw with hw | hw
    · exact Or.inl (hc hP hN k3 w hw)
    · rw [union_comm]; exact Or.inr (hc hN hP k3.symm w hw)
  · intro h
    have hz := adsCentre_mem_adsPhotonGeod
    refine ⟨kMap g lightHyper, by rw [finrank_kMap, h1], fun hT => h3 (e' lightHyper ▸ isKTimelikeTGPlane_kMap g⁻¹ hT), ?_, _, mem_image_of_mem φ hz, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩; exact (hsub _ _).2 (h4 z hz)
    · rw [h7 _ hz]
      rcases h with rfl | rfl
      · obtain ⟨w, hw⟩ := hP.1.nonempty
        exact ⟨φ w, Or.inl (mem_image_of_mem φ hw), (hc hP hN k3 _ (mem_image_of_mem φ hw)).symm⟩
      · obtain ⟨w, hw⟩ := hN.1.nonempty
        refine ⟨φ w, Or.inr (mem_image_of_mem φ hw), ?_⟩
        rw [union_comm]; exact (hc hN hP k3.symm _ (mem_image_of_mem φ hw)).symm

/-- **« The unique light-like half-plane bounded by `c` and contained in the causal future of `c` » (l.1443–1444), for every light-like geodesic `c` of `ũAdS₃`.** There are exactly
**two** light-like half-planes bounded by `c`, disjoint. Each is connected, has boundary `c`, and is in the closure of `I⁺(c)` and in that of `I⁻(c)`; **each of its points is
space-like to every point of `c`**: `⟨π z, π w⟩ > 1`, and neither `z ≤ w` nor `w ≤ z`. So no point of a light-like half-plane bounded by `c` is in the causal future of `c`. -/
theorem light_halfPlanes {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) :
    (∃ H₁ H₂, Disjoint H₁ H₂ ∧ H₁ ≠ H₂ ∧ ∀ H, IsLightHalfPlane c H ↔ H = H₁ ∨ H = H₂) ∧
    ∀ H, IsLightHalfPlane c H → (IsConnected H ∧ closure H = H ∪ c ∧ Disjoint H c) ∧
      (H ⊆ closure (adsCoverCausality.Iplus ⊤ c) ∧ H ⊆ closure (adsCoverCausality.Iminus ⊤ c)) ∧
      ∀ w ∈ H, ∀ z ∈ c, 1 < kPolar (-1) (adsCover z : KAmb 2) (adsCover w : KAmb 2) ∧ ¬ adsCoverCausality.le ⊤ z w ∧ ¬ adsCoverCausality.le ⊤ w z := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  obtain ⟨-, -, k3, k4⟩ := lightHalf_spec
  have hd := (disjoint_image_iff φ.injective).2 k3
  refine ⟨⟨_, _, hd, fun h => ?_, fun H => isLightHalfPlane_iff hφ⟩, fun H hH => ?_⟩
  · rw [← h, disjoint_self] at hd
    exact ((k4 1 (Or.inl rfl)).1.nonempty.image φ).ne_empty hd
  · obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ H = φ '' lightHalf ε := by
      rcases (isLightHalfPlane_iff hφ).1 hH with h | h
      exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
    obtain ⟨a1, a2, a3⟩ := k4 ε hε
    refine ⟨⟨a1.image φ φ.continuous.continuousOn, by rw [← φ.image_closure, a2, image_union], (disjoint_image_iff φ.injective).2 a3⟩, ?_, ?_⟩
    · rw [← hφ.image_iplus, ← hφ.image_iminus, ← φ.image_closure, ← φ.image_closure]
      exact ⟨image_mono fun w hw => (lightPlane_subset_closure hw.1).1, image_mono fun w hw => (lightPlane_subset_closure hw.1).2⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨z, hz, rfl⟩
      have h0 : w.space 1 ≠ 0 := fun h0 => by have := hw.2; rw [h0, mul_zero] at this; exact lt_irrefl _ this
      obtain ⟨-, m1, m2, m3⟩ := lightPlane_spacelike hw.1 h0 hz
      refine ⟨?_, fun h => m2 ((hφ.le_top_iff _ _).1 h), fun h => m3 ((hφ.le_top_iff _ _).1 h)⟩
      rw [hφ.coe, hφ.coe, kPolar_kGroup]; exact m1

end HalfPlane

/-! ## 2. The isometries that fix `c̃` pointwise, on the light-like plane -/

section Parabolic

/-- `U_s` in the ambient coordinates. -/
theorem U_coords (s : ℝ) (w : AdSCover 2) : (adsCoverMap (adsPhotonU s w)).1 = (adsCoverMap w).1 ∧
    (adsCoverMap (adsPhotonU s w)).2.1 = (adsCoverMap w).2.1 + s * w.space 1 + s ^ 2 / 2 * ((adsCoverMap w).2.1 - w.space 0) ∧
    (adsPhotonU s w).space 0 = w.space 0 + s * w.space 1 + s ^ 2 / 2 * ((adsCoverMap w).2.1 - w.space 0) ∧
    (adsPhotonU s w).space 1 = w.space 1 + s * ((adsCoverMap w).2.1 - w.space 0) := by
  have h : adsCoverMap (adsPhotonU s w) = _ := ((isAdsLift_adsPhotonU s).coe w).trans (adsPhotonGamma_apply s (adsCoverMap w))
  have h2 : (adsPhotonU s w).space = (adsCoverMap (adsPhotonU s w)).2.2 := rfl
  rw [h2, h]
  refine ⟨rfl, by simp [adsCoverMap], by simp [adsCoverMap], by simp [adsCoverMap]⟩

theorem U_neg_apply (s : ℝ) (w : AdSCover 2) : adsPhotonU (-s) (adsPhotonU s w) = w := by
  rw [← adsPhotonU_add, neg_add_cancel, adsPhotonU_zero]

theorem U_apply_neg (s : ℝ) (w : AdSCover 2) : adsPhotonU s (adsPhotonU (-s) w) = w := by
  rw [← adsPhotonU_add, add_neg_cancel, adsPhotonU_zero]

/-- **`U_s` keeps the two sides of the light-like plane**, `I⁺(c̃)` and `I⁻(c̃)`. -/
theorem lightHeight_U (s : ℝ) (w : AdSCover 2) : (0 < lightHeight (adsPhotonU s w) ↔ 0 < lightHeight w) ∧
    (lightHeight (adsPhotonU s w) < 0 ↔ lightHeight w < 0) := by
  have hφ := isAdsLift_adsPhotonU s
  have h1 : adsPhotonU s '' adsPhotonGeod = adsPhotonGeod := isAdsPhotonData_record.image_line s
  rw [(lightHeight_sign_iff _).1, (lightHeight_sign_iff _).2, (lightHeight_sign_iff w).1, (lightHeight_sign_iff w).2]
  constructor
  · conv_lhs => rw [← h1, ← hφ.image_iplus]
    exact (adsPhotonU s).injective.mem_set_image
  · conv_lhs => rw [← h1, ← hφ.image_iminus]
    exact (adsPhotonU s).injective.mem_set_image

theorem U_mem_lightPlane (s : ℝ) {w : AdSCover 2} (hw : w ∈ lightPlane) : adsPhotonU s w ∈ lightPlane := by
  have hw : lightHeight w = 0 := hw
  obtain ⟨h1, h2⟩ := lightHeight_U s w
  exact le_antisymm (not_lt.1 (h1.not.2 (by rw [hw]; exact lt_irrefl _))) (not_lt.1 (h2.not.2 (by rw [hw]; exact lt_irrefl _)))

/-- **On the light-like plane, `U_s` is `(x₀; t, y₁, y₂) ↦ (x₀; t + s y₂, y₁ + s y₂, y₂)`**; so each half goes onto itself. -/
theorem U_lightHalf (s : ℝ) {ε : ℝ} {w : AdSCover 2} (hw : w ∈ lightHalf ε) : adsPhotonU s w ∈ lightHalf ε ∧
    (adsCoverMap (adsPhotonU s w)).1 = (adsCoverMap w).1 ∧ (adsCoverMap (adsPhotonU s w)).2.1 = (adsCoverMap w).2.1 + s * w.space 1 ∧
    (adsPhotonU s w).space 0 = w.space 0 + s * w.space 1 ∧ (adsPhotonU s w).space 1 = w.space 1 := by
  have h1 := ((mem_lightPlane_iff w).1 hw.1).2
  obtain ⟨k0, k1, k2, k3⟩ := U_coords s w
  rw [h1, sub_self, mul_zero, add_zero] at k1 k2 k3
  exact ⟨⟨U_mem_lightPlane s hw.1, by rw [k3]; exact hw.2⟩, k0, by rw [k1, h1], k2, k3⟩

theorem image_U_lightHalf (s ε : ℝ) : adsPhotonU s '' lightHalf ε = lightHalf ε :=
  Subset.antisymm (image_subset_iff.2 fun _ hw => (U_lightHalf s hw).1) fun w hw => ⟨_, (U_lightHalf (-s) hw).1, U_apply_neg s w⟩

/-- **When `γ = U_s` sends a point of a half in its own causal past**: for `x` in the half `ε`, `x` and `γ x` are light-like related, `⟨x, γ x⟩ = 1`; `γ x ≤ x` iff
`ε s ≤ 0`; `x ≤ γ x` iff `0 ≤ ε s`; and `γ x ≠ x` for `s ≠ 0`. So for one `γ ≠ 1`, the two halves are moved in opposite senses. -/
theorem push_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) {x : AdSCover 2} (hx : x ∈ lightHalf ε) :
    kPolar (-1) (adsCover x : KAmb 2) (adsCover (adsPhotonU s x) : KAmb 2) = 1 ∧ ¬ adsCoverCausality.lt ⊤ x (adsPhotonU s x) ∧
      ¬ adsCoverCausality.lt ⊤ (adsPhotonU s x) x ∧ (adsCoverCausality.le ⊤ (adsPhotonU s x) x ↔ ε * s ≤ 0) ∧
      (adsCoverCausality.le ⊤ x (adsPhotonU s x) ↔ 0 ≤ ε * s) ∧ (s ≠ 0 → adsPhotonU s x ≠ x) := by
  obtain ⟨h1, -, -, h2, h3⟩ := U_lightHalf s hx
  obtain ⟨k1, k2, k3⟩ := lightPlane_order hx.1 h1.1 h3.symm
  obtain ⟨-, k5, k6⟩ := lightPlane_order h1.1 hx.1 h3
  have hy := hx.2
  have e : (ε * s) * (ε * x.space 1) = s * x.space 1 := by rcases hε with rfl | rfl <;> ring
  rw [h2, ← e] at k3 k6
  refine ⟨k1, k2, k5, k6.trans ⟨fun h => ?_, fun h => ?_⟩, k3.trans ⟨fun h => ?_, fun h => ?_⟩, fun h h4 => h ?_⟩
  · exact nonpos_of_mul_nonpos_left (by linarith) hy
  · have := mul_nonpos_of_nonpos_of_nonneg h hy.le; linarith
  · exact nonneg_of_mul_nonneg_left (by linarith) hy
  · have := mul_nonneg h hy.le; linarith
  · rw [h4, ← e] at h2
    have h5 : ε * s = 0 := (mul_eq_zero.1 (by linarith : (ε * s) * (ε * x.space 1) = 0)).resolve_right hy.ne'
    rcases hε with rfl | rfl <;> linarith

end Parabolic

/-! ## 3. The chart -/

section Chart

theorem lightPlane_subset_range : lightPlane ⊆ range (adsConeLift 1) := by
  intro w hw
  obtain ⟨⟨h1, h2⟩, -, h3, -⟩ := lightPlane_coords hw
  have hw' : w ∈ adsConeSheet 1 := by
    refine ⟨?_, ?_⟩
    · rw [Real.arccos_one, sub_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]
    · rw [one_mul]; linarith
  exact ⟨(adsConeHomeo (Or.inl rfl)).symm ⟨w, hw'⟩, congrArg Subtype.val ((adsConeHomeo (Or.inl rfl)).apply_symm_apply ⟨w, hw'⟩)⟩

theorem coneLift_mem_geod_iff (u : 𝕄) : adsConeLift 1 u ∈ adsPhotonGeod ↔ tpMk pᵥ u = 0 := by
  rw [← adsPhotonEdge_one]; exact adsConeLift_mem_edge_iff (Or.inl rfl) u

theorem geod_subset_range : adsPhotonGeod ⊆ range (adsConeLift 1) := fun w hw => lightPlane_subset_range ((mem_geod_iff w).1 hw).1

/-- `n` and `y₂` of the point of the chart at `u`, up to one positive factor. -/
theorem coneLift_light_coords (u : 𝕄) : ∃ M : ℝ, 0 < M ∧ (adsCoverMap (adsConeLift 1 u)).2.1 - (adsConeLift 1 u).space 0 = M * adsVecN u ∧
    (adsConeLift 1 u).space 1 = M * u.2 1 := by
  refine ⟨_, kStrM_pos (-1 * Causal.Flat.minkQ u), ?_, ?_⟩
  · have := adsPhotonN_adsConeLift (Or.inl rfl) u
    rwa [one_mul] at this
  · have := adsConeLift_space_one (Or.inl rfl) u
    rwa [one_mul] at this

/-- The light-like plane and its halves in the chart: `n(u) = 0`, and `n(u) = 0`, `ε u₂ > 0`. -/
theorem coneLift_mem_light_iff (u : 𝕄) : (adsConeLift 1 u ∈ lightPlane ↔ adsVecN u = 0) ∧
    ∀ ε, adsConeLift 1 u ∈ lightHalf ε ↔ adsVecN u = 0 ∧ 0 < ε * u.2 1 := by
  obtain ⟨M, hM, h1, h2⟩ := coneLift_light_coords u
  have h3 : (adsCoverMap (adsConeLift 1 u)).2.1 = (adsConeLift 1 u).space 0 ↔ adsVecN u = 0 := by
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hM.ne']
  have key : adsVecN u = 0 → -(π / 2) < (adsConeLift 1 u).angle ∧ (adsConeLift 1 u).angle < π / 2 := fun h => by
    have h4 := coords_sq (adsConeLift 1 u)
    rw [h3.2 h] at h4
    obtain ⟨h5, h6⟩ := adsConeLift_mem (Or.inl rfl) u
    set w := adsConeLift 1 u with hw
    have hr := adsRad_pos w.space
    have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
    rw [one_mul] at h6
    have h7 : 0 < (adsCoverMap w).1 := by
      by_contra hc
      nlinarith [sq_nonneg (w.space 1)]
    rw [Real.arccos_one, sub_zero, abs_lt] at h5
    rw [hx] at h7
    have h9 : 0 < Real.cos w.angle := (mul_pos_iff_of_pos_left hr).1 h7
    constructor
    · by_contra hc
      refine absurd h9 (not_lt.2 ?_)
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    · by_contra hc
      exact absurd h9 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc) (by linarith [Real.pi_pos])))
  have h4 : adsConeLift 1 u ∈ lightPlane ↔ adsVecN u = 0 := by
    rw [mem_lightPlane_iff, h3]; exact ⟨fun h => h.2, fun h => ⟨key h, h⟩⟩
  refine ⟨h4, fun ε => ?_⟩
  show adsConeLift 1 u ∈ lightPlane ∧ _ ↔ _
  rw [h4, h2, show ε * (M * u.2 1) = M * (ε * u.2 1) by ring, mul_pos_iff_of_pos_left hM]

/-- The sign of the height in the chart, for `|θ| < π/2`: that of `n(u)`. -/
theorem lightHeight_coneLift {u : 𝕄} (h : -(π / 2) < (adsConeLift 1 u).angle ∧ (adsConeLift 1 u).angle < π / 2) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (ε * lightHeight (adsConeLift 1 u) < 0 ↔ ε * adsVecN u < 0) ∧ (0 < ε * lightHeight (adsConeLift 1 u) ↔ 0 < ε * adsVecN u) := by
  obtain ⟨M, hM, h1, -⟩ := coneLift_light_coords u
  obtain ⟨k1, k2⟩ := lightHeight_sign h.1 h.2
  rw [← sub_neg (a := (adsCoverMap (adsConeLift 1 u)).2.1), h1, show M * adsVecN u < 0 ↔ adsVecN u < 0 from ⟨fun h => by by_contra h'; nlinarith [mul_nonneg hM.le (not_lt.1 h')], fun h => mul_neg_of_pos_of_neg hM h⟩] at k1
  rw [← sub_pos (a := (adsCoverMap (adsConeLift 1 u)).2.1), h1, mul_pos_iff_of_pos_left hM] at k2
  rcases hε with rfl | rfl
  · simp only [one_mul]; exact ⟨k1, k2⟩
  · simp only [neg_mul, one_mul, neg_lt_zero, neg_pos]; exact ⟨k2, k1⟩

/-- The vector `(0; 0, ε)`, orthogonal to `p`: the direction of the half `ε`. -/
def seamVec (ε : ℝ) : 𝕄 := mink3 0 0 ε

theorem tpMk_ne_of_sign {ε : ℝ} {u : 𝕄} (h : 0 < ε * u.2 1) : tpMk pᵥ u ≠ 0 := fun h0 => by
  rw [(tpMk_adsPhotonRay_eq_zero_iff.1 h0).2, mul_zero] at h; exact lt_irrefl _ h

theorem seamVec_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : 0 < ε * (seamVec ε).2 1 := by
  rcases hε with rfl | rfl <;> simp [seamVec]

theorem tpMk_seamVec_ne {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : tpMk pᵥ (seamVec ε) ≠ 0 := tpMk_ne_of_sign (seamVec_sign hε)

/-- `u` has the direction of the half `ε` at `p` iff `n(u) = 0` and `ε u₂ > 0`. -/
theorem dirOf_eq_seam_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u : 𝕄} (hu : tpMk pᵥ u ≠ 0) :
    dirOf pᵥ u = dirOf pᵥ (seamVec ε) ↔ adsVecN u = 0 ∧ 0 < ε * u.2 1 := by
  have hs : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · intro h
    obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq pᵥ hu (tpMk_seamVec_ne hε) h
    have e1 : adsVecN u = 0 := by rw [e]; simp [adsVecN, seamVec, coe_adsPhotonRay]
    have e2 : u.2 1 = k * ε := by rw [e]; simp [seamVec, coe_adsPhotonRay]
    exact ⟨e1, by rw [e2, show ε * (k * ε) = k * (ε * ε) by ring, hs, mul_one]; exact hk⟩
  · rintro ⟨h3, h4⟩
    have h3 : u.1 = u.2 0 := sub_eq_zero.1 h3
    rw [← dirOf_smul_of_pos pᵥ (tpMk_seamVec_ne hε) h4]
    refine dirOf_congr pᵥ ((tpMk_eq_tpMk_iff pᵥ).2 ⟨u.2 0, mink3_ext ?_ ?_ ?_⟩)
    · simp [seamVec, coe_adsPhotonRay, h3]
    · simp [seamVec, coe_adsPhotonRay]
    · simp [seamVec, coe_adsPhotonRay]; linear_combination -(u.2 1) * hs

theorem coneLift_mem_lightHalf_iff {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : 𝕄) :
    adsConeLift 1 u ∈ lightHalf ε ↔ tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u = dirOf pᵥ (seamVec ε) := by
  rw [(coneLift_mem_light_iff u).2]
  exact ⟨fun h => ⟨tpMk_ne_of_sign h.2, (dirOf_eq_seam_iff hε (tpMk_ne_of_sign h.2)).2 h⟩, fun h => (dirOf_eq_seam_iff hε h.1).1 h.2⟩

/-- `U_s` fixes the two directions. -/
theorem U_smul_seamDir {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) : adsPhotonP s • dirOf pᵥ (seamVec ε) = dirOf pᵥ (seamVec ε) := by
  rw [← dirOf_gammaP pᵥ (adsPhotonP s) (tpMk_seamVec_ne hε)]
  refine dirOf_congr pᵥ ((tpMk_eq_tpMk_iff pᵥ).2 ⟨s * ε, ?_⟩)
  show (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) (seamVec ε) = _
  rw [adsPhotonLor_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp [seamVec, coe_adsPhotonRay]

theorem lor_apply_neg (s : ℝ) (v : 𝕄) : (adsPhotonLor s : 𝕄 ≃ₗ[ℝ] 𝕄) ((adsPhotonLor (-s) : 𝕄 ≃ₗ[ℝ] 𝕄) v) = v := by
  rw [adsPhotonLor_apply, adsPhotonLor_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp <;> ring

end Chart

/-! ## 4. The circle of the cut -/

section Circle

/-- **`Δ` is developing data of the circle of the cut along the half `ε`, glued back by `γ = U_s`**, read in the chart `GX.adsConeLift 1`:

* the circle is at the direction `p = (1; 1, 0)` of `c̃`; on `]s₀, s₀ + 1[` the developing map takes every direction once but that of the half, which it
  takes at `s₀` and at `s₀ + 1` (`glue`, `face`);
* just before `s₀ + 1` the directions have `ε n(u) < 0`, just after `ε n(u) > 0` (`side`): the positive sense crosses the half `y₂ > 0` from the past side
  to the future side, and the half `y₂ < 0` from the future side to the past side;
* the lifted holonomy, `d (s + 1) = h d(s)`, is `U_{−ε s}` (`hol`): `γ⁻¹` for the half `y₂ > 0`, and `γ` for the half `y₂ < 0`;
* for an oriented `θ` it has a lifted developing pair of holonomy `δ² g`, `g` a lift of `U_{−ε s}` with fixed points (`lifted`). -/
structure IsLightCut {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (ε s s₀ : ℝ) : Prop where
  sign : ε = 1 ∨ ε = -1
  pt_eq : C.pt = pᵥ
  hol : ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = adsPhotonLor (-(ε * s))
  glue : IsConeGlue Δ (lightHalf ε) adsPhotonGeod (adsConeLift 1) s₀ (s₀ + 1)
  face : ∀ u, adsConeLift 1 u ∈ lightHalf ε ↔ tpMk C.pt u ≠ 0 ∧ dirOf C.pt u = Δ.d (s₀ + 1)
  side : ∀ᶠ t in 𝓝 (s₀ + 1), ∀ u, tpMk C.pt u ≠ 0 → dirOf C.pt u = Δ.d t →
    (t < s₀ + 1 → ε * adsVecN u < 0) ∧ (s₀ + 1 < t → 0 < ε * adsVecN u)
  lifted : ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde) (k : GammaP C.pt), IsOrientedTangent C.pt θ ∧
    C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (k : Causal.Flat.lorentz 2) = adsPhotonLor (-(ε * s)) ∧
    (∀ t, linkCover C.pt θ (g t) = k • linkCover C.pt θ t) ∧ ∃ x, g x = x

/-- **The circle of the cut exists**, for each half and every `s`. -/
theorem exists_isLightCut {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (s₀ : ℝ),
    IsLightCut Δ ε s s₀ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent pᵥ
  have hp : Causal.Flat.minkQ (pᵥ : 𝕄) = 0 := adsPhotonRay_mem.1
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed hp.ge θ (adsPhotonP (-(ε * s)))
  obtain ⟨td, htd⟩ := linkCover_surjective pᵥ θ (dirOf pᵥ (seamVec ε))
  have hgt : g td = td := by
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff pᵥ θ).1 (show linkCover pᵥ θ td = linkCover pᵥ θ (g td) by
      rw [hg, htd, U_smul_seamDir hε])
    obtain ⟨h1, h2⟩ := CutGlue.GTilde.sub_lt_one_of_fixed hfix td
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    rw [hn]; simp
  obtain ⟨L, i, cs, hcs, hL, E, D, hl⟩ := exists_isLiftedDev_delta_sq_mul pᵥ θ hg hfix
  have hsurj : range D = univ := hl.range_eq_univ two_ne_zero hfix rfl
  obtain ⟨s₀, hs₀⟩ := hsurj.symm.subset (mem_univ td)
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := id hl
  have happ : ∀ s, D (s + 1) = g (D s) + 2 := fun s => by
    rw [hDf, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; norm_num
  have hs₁ : D (s₀ + 1) = td + 2 := by rw [happ, hs₀, hgt]
  have hper : ∀ t, linkCover pᵥ θ (t + 2) = linkCover pᵥ θ t := fun t => by
    have := linkCover_add_two_mul pᵥ θ t 1
    rwa [Int.cast_one, mul_one] at this
  obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData (GammaLinkCircle.mk pᵥ cs hcs hL) hE hdev (ρ := adsPhotonP (-(ε * s))) (fun s => by
    show linkCover pᵥ θ (D (s + 1)) = _
    rw [happ, hper, hg]; rfl)
  have hd : ∀ s, Δ.d s = linkCover pᵥ θ (D s) := fun s => by rw [hΔd]; rfl
  have hd₁ : Δ.d (s₀ + 1) = dirOf pᵥ (seamVec ε) := by rw [hd, hs₁, hper, htd]
  have himg : D '' Ioo s₀ (s₀ + 1) = Ioo td (td + 2) := by
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨hs₀ ▸ hDm hs.1, hs₁ ▸ hDm hs.2⟩
    · obtain ⟨s, rfl⟩ := hsurj.symm.subset (mem_univ t)
      exact ⟨s, ⟨hDm.lt_iff_lt.1 (hs₀ ▸ ht.1), hDm.lt_iff_lt.1 (hs₁ ▸ ht.2)⟩, rfl⟩
  have hface : ∀ u, adsConeLift 1 u ∈ lightHalf ε ↔ tpMk pᵥ u ≠ 0 ∧ dirOf pᵥ u = Δ.d (s₀ + 1) := fun u => by
    rw [hd₁, coneLift_mem_lightHalf_iff hε]
  refine ⟨L, i, _, Δ, s₀, hε, rfl, by rw [hΔh]; rfl, ⟨?_, ⟨1, fun u => ?_⟩, isClosed_lightHalf_union_geod hε, ?_, coneLift_mem_geod_iff, by linarith, le_rfl, ?_, ?_⟩,
    hface, ?_, θ, E, D, g, adsPhotonP (-(ε * s)), hθ, hl, rfl, hg, hfix⟩
  · exact (isOpen_adsConeSheet 1).isOpenEmbedding_subtypeVal.comp (adsConeHomeo (Or.inl rfl)).isOpenEmbedding
  · rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl
  · rintro w (hw | hw)
    · exact lightPlane_subset_range hw.1
    · exact geod_subset_range hw
  · intro s hs s' hs' e
    rw [hd, hd] at e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff pᵥ θ).1 e
    have h1 := himg ▸ mem_image_of_mem D hs
    have h2 := himg ▸ mem_image_of_mem D hs'
    have e1 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have e2 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    exact hDm.injective (by rw [hn]; simp)
  · intro u hu
    rw [hface, and_iff_right hu, hd₁, show Δ.d '' Ioo s₀ (s₀ + 1) = linkCover pᵥ θ '' Ioo td (td + 2) by
      rw [← himg, ← image_comp]; exact image_congr fun s _ => hd s]
    constructor
    · rintro e ⟨t, ht, e'⟩
      rw [e, ← htd] at e'
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff pᵥ θ).1 e'
      have e1 : (-1 : ℝ) < n := by linarith [ht.2]
      have e2 : (n : ℝ) < 0 := by linarith [ht.1]
      have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (0 : ℤ) := by exact_mod_cast e2
      omega
    · intro e
      obtain ⟨t₀, ht₀⟩ := linkCover_surjective pᵥ θ (dirOf pᵥ u)
      obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ td t₀
      rcases h1.eq_or_lt with h5 | h5
      · rw [← ht₀, h3, ← h5, htd]
      · exact absurd ⟨_, ⟨h5, h2⟩, h3.symm.trans ht₀⟩ e
  · have hnear : ∀ᶠ s in 𝓝 (s₀ + 1), D s ∈ Ioo (D (s₀ + 1) - 1) (D (s₀ + 1) + 1) :=
      hDc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    filter_upwards [hnear] with s hs u hu e
    have hu' : tpMk pᵥ u ≠ 0 := hu
    have e : dirOf pᵥ u = Δ.d s := e
    have key : ∀ v : 𝕄, tpMk pᵥ v ≠ 0 → ∃ k : ℝ, 0 < k ∧ tpMk pᵥ (k • v) = ((dirOf pᵥ v : Link pᵥ) : TpHS pᵥ) := fun v h0 =>
      ⟨‖tpMk pᵥ v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), by rw [coe_dirOf pᵥ h0]; exact Submodule.Quotient.mk_smul _ _ _⟩
    obtain ⟨k, hk, e1⟩ := key u hu'
    obtain ⟨k', hk', e2⟩ := key (seamVec ε) (tpMk_seamVec_ne hε)
    rw [e, hd] at e1
    rw [← hd₁, hd] at e2
    have hv : ∀ a b : ℝ, vol3 pᵥ (a • u) (b • seamVec ε) = a * b * -(ε * adsVecN u) := fun a b => by
      rw [vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq]; simp [seamVec, coe_adsPhotonRay, adsVecN]; ring
    have hv' : ∀ a b : ℝ, vol3 pᵥ (b • seamVec ε) (a • u) = a * b * (ε * adsVecN u) := fun a b => by
      rw [vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq]; simp [seamVec, coe_adsPhotonRay, adsVecN]; ring
    have hkk := mul_pos hk hk'
    constructor <;> intro h
    · have hpos := CutGlue.vol3_linkCover_pos hθ (hDm h) (by linarith [hs.1]) e1 e2
      rw [hv] at hpos
      linarith [(mul_pos_iff_of_pos_left hkk).1 hpos]
    · have hpos := CutGlue.vol3_linkCover_pos hθ (hDm h) (by linarith [hs.2]) e2 e1
      rw [hv'] at hpos
      exact (mul_pos_iff_of_pos_left hkk).1 hpos

namespace IsLightCut

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ε s s₀ : ℝ}

theorem minkQ_pt (h : IsLightCut Δ ε s s₀) : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := h.pt_eq ▸ adsPhotonRay_mem.1

theorem eps_mul_ne (h : IsLightCut Δ ε s s₀) (hs : s ≠ 0) : ε * s ≠ 0 := by
  rcases h.sign with rfl | rfl <;> simpa using hs

theorem hol_ne_one (h : IsLightCut Δ ε s s₀) (hs : s ≠ 0) : Δ.hol ≠ 1 := fun h1 => by
  have h2 := h.hol
  rw [h1] at h2
  have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).2 1) h2
  simp only [adsPhotonLor_apply] at h3
  change (mink3 1 0 0).2 1 = _ at h3
  simp at h3
  exact h.eps_mul_ne hs (by rcases h3 with h3 | h3 <;> simp [h3])

/-- **The sign of the circle of the cut, computed on the developing map.** The lifted holonomy is `δ² g`, `g` a lift with fixed points of `U_{−ε s}`; it sends
the direction `(1; 0, 0)` to that of `(1; 0, −ε s)`, and the oriented angle at `p` from the first to the second has the sign of `ε s`. So `g` moves the directions up iff
`ε s > 0`: the type is `.lightlike true true 2` for `ε s > 0`, `.lightlike true false 2` for `ε s < 0`. -/
theorem hasType (h : IsLightCut Δ ε s s₀) : (0 < ε * s → C.HasType (.lightlike true true 2)) ∧ (ε * s < 0 → C.HasType (.lightlike true false 2)) := by
  obtain ⟨θ, E, D, g, k, hθ, hl, hk, hg, hfix⟩ := h.lifted
  have hp := h.minkQ_pt
  have hcoe : (C.pt : 𝕄) = mink3 1 1 0 := by rw [h.pt_eq]; rfl
  set e₀ : 𝕄 := mink3 1 0 0
  have he : tpMk C.pt e₀ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff C.pt).1 h0
    rw [hcoe] at hc
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg (fun v : 𝕄 => v.2 0) hc
    simp [e₀] at h1 h2
    rw [← h2] at h1; exact one_ne_zero h1
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ (dirOf C.pt e₀)
  have key : ∀ v : 𝕄, tpMk C.pt v ≠ 0 → ∃ k : ℝ, 0 < k ∧ tpMk C.pt (k • v) = ((dirOf C.pt v : Link C.pt) : TpHS C.pt) := fun v h0 =>
    ⟨‖tpMk C.pt v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), by rw [coe_dirOf C.pt h0]; exact Submodule.Quotient.mk_smul _ _ _⟩
  obtain ⟨a, ha, e1⟩ := key _ he
  obtain ⟨a', ha', e2⟩ := key _ (tpMk_gammaP_ne_zero k he)
  rw [dirOf_gammaP C.pt _ he, ← ht₀] at e2
  rw [← ht₀] at e1
  obtain ⟨s1, s2⟩ := CutGlue.sign_of_lift hθ hg hfix e1 e2
  have hv : vol3 C.pt (a • e₀) (a' • ((k : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) e₀) = a * a' * (ε * s) := by
    rw [hk, adsPhotonLor_apply, vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq, hcoe]
    simp [e₀]; ring
  rw [hv] at s1 s2
  have haa := mul_pos ha ha'
  have hreg : HS.region C.pt = .bdPlus := HS.region_eq_of_mem (h.pt_eq ▸ adsPhotonRay_mem)
  have hgt : ε * s ≠ 0 → g t₀ ≠ t₀ := fun h0 h1 => by
    have h2 : (dirOf C.pt e₀ : Link C.pt) = k • dirOf C.pt e₀ := by rw [← ht₀, ← hg, h1]
    rw [← dirOf_gammaP C.pt _ he] at h2
    obtain ⟨c, r, hc, e⟩ := exists_eq_smul_add_of_dirOf_eq C.pt he (tpMk_gammaP_ne_zero k he) h2
    rw [hk, adsPhotonLor_apply, hcoe] at e
    have h3 := congrArg (fun v : 𝕄 => v.2 1) e
    simp [e₀] at h3
    rcases h3 with h3 | h3
    · exact hc.ne' h3
    · exact h0 (by rcases h3 with h3 | h3 <;> simp [h3])
  have hg1 : ε * s ≠ 0 → g ≠ 1 := fun h0 h1 => hgt h0 (by rw [h1, GTilde.one_apply])
  constructor
  · intro h0
    have hpar := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 (hg1 h0.ne')
    refine ⟨θ, hθ, E, D, _, hl, hreg, by norm_num, g, hfix, hpar, rfl, (hpar.le_or_ge hfix).1.resolve_right fun h1 => ?_⟩
    rcases (h1 t₀).lt_or_eq with h2 | h2
    · exact absurd (s2 h2) (not_lt.2 (mul_pos haa h0).le)
    · exact hgt h0.ne' h2
  · intro h0
    have hpar := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 (hg1 h0.ne)
    refine ⟨θ, hθ, E, D, _, hl, hreg, by norm_num, g, hfix, hpar, rfl, (hpar.le_or_ge hfix).1.resolve_left fun h1 => ?_⟩
    rcases (h1 t₀).lt_or_eq with h2 | h2
    · exact absurd (s1 h2) (not_lt.2 (mul_neg_of_pos_of_neg haa h0).le)
    · exact hgt h0.ne h2.symm

end IsLightCut

end Circle

/-! ## 5. The cut along one half: the gluing rule -/

section Cut

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ε s s₀ : ℝ}

/-- `ũAdS₃` less the part `ε y₂ ≤ 0` of the light-like plane: an open set that contains the half `ε` and both sides of the plane. -/
def crossing (ε : ℝ) : Opens (AdSCover 2) := ⟨{w | lightHeight w ≠ 0 ∨ 0 < ε * w.space 1},
  (isOpen_ne_fun continuous_lightHeight continuous_const).union (isOpen_lt continuous_const (continuous_const.mul (continuous_space_apply 1)))⟩

theorem mem_crossing_iff {ε : ℝ} (w : AdSCover 2) : w ∈ crossing ε ↔ lightHeight w < 0 ∨ 0 < lightHeight w ∨ w ∈ lightHalf ε := by
  show lightHeight w ≠ 0 ∨ 0 < ε * w.space 1 ↔ _
  rw [← lt_or_lt_iff_ne, lightHalf, mem_setOf_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases lt_trichotomy (lightHeight w) 0 with h1 | h1 | h1
      exacts [Or.inl h1, Or.inr (Or.inr ⟨h1, h⟩), Or.inr (Or.inl h1)]
  · tauto

theorem lightHalf_subset_crossing {ε : ℝ} : lightHalf ε ⊆ crossing ε := fun w hw => (mem_crossing_iff w).2 (Or.inr (Or.inr hw))

/-- The same with the height counted in the positive sense at `c̃`. -/
theorem mem_crossing_iff' {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (w : AdSCover 2) :
    w ∈ crossing ε ↔ ε * lightHeight w < 0 ∨ 0 < ε * lightHeight w ∨ w ∈ lightHalf ε := by
  rw [mem_crossing_iff]
  rcases hε with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_mul, one_mul, neg_lt_zero, neg_pos]; tauto

theorem eps_height_U {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) (w : AdSCover 2) : (0 < ε * lightHeight (adsPhotonU s w) ↔ 0 < ε * lightHeight w) ∧
    (ε * lightHeight (adsPhotonU s w) < 0 ↔ ε * lightHeight w < 0) := by
  obtain ⟨h1, h2⟩ := lightHeight_U s w
  rcases hε with rfl | rfl
  · simp only [one_mul]; exact ⟨h1, h2⟩
  · simp only [neg_mul, one_mul, neg_lt_zero, neg_pos]; exact ⟨h2, h1⟩

namespace IsLightCut

variable (h : IsLightCut Δ ε s s₀)

/-- **The space of the cut**, of record by DEC-375 (a): `ũAdS₃ ∖ (L⁺ ∪ c̃)`, `L⁺` the half `ε`, glued to `e(𝔢(L))`. -/
abbrev Space : Type := h.glue.Space

/-- Its singular AdS structure, of record by DEC-375 (b). -/
abbrev str : SingularKStructure (-1) h.Space := h.glue.str

include h in
theorem mem_rest_of_ne {w : AdSCover 2} (hw : lightHeight w ≠ 0) : w ∈ h.glue.rest := by
  show w ∉ lightHalf ε ∪ adsPhotonGeod
  rw [lightHalf_union_geod h.sign]; exact fun h1 => hw h1.1

theorem mem_rest_iff (w : AdSCover 2) : w ∈ h.glue.rest ↔ lightHeight w ≠ 0 ∨ ε * w.space 1 < 0 := by
  show w ∉ lightHalf ε ∪ adsPhotonGeod ↔ _
  rw [lightHalf_union_geod h.sign, mem_setOf_eq, not_and_or, not_le]

include h in
theorem mem_rest_of_eps {w : AdSCover 2} (hw : ε * lightHeight w ≠ 0) : w ∈ h.glue.rest := h.mem_rest_of_ne (right_ne_zero_of_mul hw)

include h in
/-- The points of `L⁺` are the developed ones of parameter `s₀ + 1`. -/
theorem exists_param {w : AdSCover 2} (hw : w ∈ lightHalf ε) : ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 ∧ 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
    adsConeLift 1 (Δ.suspDev q) = w := by
  obtain ⟨u, rfl⟩ := lightPlane_subset_range hw.1
  obtain ⟨h1, h2⟩ := (h.face u).1 hw
  obtain ⟨t, r, e⟩ := Δ.exists_suspDev_eq_of_dirOf (u := u) (s := s₀ + 1) fun _ => h2
  refine ⟨((s₀ + 1, t), r), rfl, lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s₀ + 1, t), r)) fun h0 => h1 ?_, by rw [e]⟩
  rw [← e, Δ.suspDev_of_eq_zero h0.symm]
  exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩

/-- **Across `L⁺`, in the positive sense at `c̃`**: near a regular parameter `q₀` with `s = s₀ + 1`, the class of the points `Φ (r (cos t p + sin t w(s)))` with
`s < s₀ + 1` is `[[E s, t], r]`, and so is the class of the image by `U_{ε s}` of those with `s > s₀ + 1`. -/
theorem eventually_across {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hs : q₀.1.1 = s₀ + 1) (hq₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) :
    ∀ᶠ q in 𝓝 q₀, 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
      (q.1.1 < s₀ + 1 → ε * lightHeight (adsConeLift 1 (Δ.suspDev q)) < 0 ∧
        ∃ hw, h.glue.cls ⟨adsConeLift 1 (Δ.suspDev q), hw⟩ = h.glue.cone (Δ.suspPt q)) ∧
      (s₀ + 1 < q.1.1 → 0 < ε * lightHeight (adsConeLift 1 (Δ.suspDev q)) ∧
        ∃ hw, h.glue.cls ⟨adsPhotonU (ε * s) (adsConeLift 1 (Δ.suspDev q)), hw⟩ = h.glue.cone (Δ.suspPt q)) ∧
      (q.1.1 = s₀ + 1 → adsConeLift 1 (Δ.suspDev q) ∈ lightHalf ε) := by
  have hcd : Continuous fun q => adsConeLift 1 (Δ.suspDev q) := (continuous_adsConeLift 1).comp Δ.continuous_suspDev
  have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
  have hw₀ : adsConeLift 1 (Δ.suspDev q₀) ∈ lightHalf ε := by
    obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev hq₀
    exact (h.face _).2 ⟨h1, by rw [h2, hs]⟩
  have ha := ((mem_lightPlane_iff _).1 hw₀.1).1
  have hside := h.side
  rw [← hs] at hside
  filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hq₀, hsc.continuousAt.eventually hside,
    hcd.continuousAt.eventually (((isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const)).mem_nhds ha),
    hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds (show q₀.1.1 ∈ Ioo s₀ (s₀ + 2) by rw [hs]; constructor <;> linarith))]
    with q hq k1 k2 k3
  have hq : 0 < (q.2 : ℝ) * Real.sin q.1.2 := hq
  obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
  obtain ⟨n1, n2⟩ := lightHeight_coneLift k2 h.sign
  obtain ⟨m1, m2⟩ := k1 _ d1 d2
  rw [hs] at m1 m2
  refine ⟨hq, fun h1 => ?_, fun h1 => ?_, fun h1 => (h.face _).2 ⟨d1, by rw [d2, h1]⟩⟩
  · have h2 := n1.2 (m1 h1)
    exact ⟨h2, h.mem_rest_of_eps h2.ne, h.glue.cls_eq ⟨k3.1, h1⟩ hq _⟩
  · have h2 := n2.2 (m2 h1)
    refine ⟨h2, h.mem_rest_of_eps ((eps_height_U h.sign (ε * s) _).1.2 h2).ne', ?_⟩
    obtain ⟨⟨a, t⟩, r⟩ := q
    simp only at h1 k3 hq
    -- the parameter one period before
    have e1 : Δ.suspDev ((a, t), r) = (adsPhotonLor (-(ε * s)) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.suspDev ((a - 1, t), r)) := by
      have := Δ.suspDev_add_one (a - 1) t r
      rwa [sub_add_cancel, h.hol] at this
    have e2 : adsPhotonU (ε * s) (adsConeLift 1 (Δ.suspDev ((a, t), r))) = adsConeLift 1 (Δ.suspDev ((a - 1, t), r)) := by
      rw [adsPhotonU_adsConeLift (Or.inl rfl), e1, lor_apply_neg]
    have e3 : Δ.suspPt ((a, t), r) = Δ.suspPt ((a - 1, t), r) := by
      have := Δ.suspPt_add_int 1 (a - 1) t r
      rwa [Int.cast_one, sub_add_cancel] at this
    rw [h.glue.cls_eq_cone_iff, e3]
    have e4 : a - 1 ∈ Ioo s₀ (s₀ + 1) := ⟨by linarith, by linarith [k3.2]⟩
    show adsPhotonU (ε * s) _ ∈ h.glue.lap ∧ h.glue.toSusp (adsPhotonU (ε * s) _) = _
    rw [e2]
    exact ⟨(h.glue.mem_lap_iff _).2 ⟨((a - 1, t), r), e4, hq, rfl⟩, h.glue.toSusp_eq e4 hq⟩

/-- The map across `L⁺`, in the positive sense at `c̃`: `[w]` on the side met first, `[U_{ε s} w]` on the other side. -/
theorem exists_cross : ∃ K₁ K : OpenPartialHomeomorph (AdSCover 2) h.Space,
    (K₁.source = h.glue.rest ∧ (∀ w : h.glue.rest, K₁ w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str K₁) ∧
    (K.source = crossing ε ∧ adsCoverStructure.IsIso h.str K) ∧
    (∀ w, ε * lightHeight w < 0 → K w = K₁ w) ∧ (∀ w, 0 < ε * lightHeight w → K w = K₁ (adsPhotonU (ε * s) w)) ∧
    (∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q)) ∧
    ∀ w ∈ h.glue.rest, ∀ x ∈ lightHalf ε, K₁ w ≠ K x := by
  haveI := h.glue.nonempty_rest
  obtain ⟨K₁, a1, a2, a3⟩ := exists_isIso_of_isIsoEmbedding h.glue.isIsoEmbedding_cls
  obtain ⟨χ, b1, b2, b3, -⟩ := h.glue.exists_isIso_cone
  have hmem : ∀ {w}, w ∈ h.glue.rest → w ∈ K₁.source := fun hw => by rw [a1]; exact hw
  -- the map
  classical
  let f : AdSCover 2 → h.Space := fun w => if ε * lightHeight w < 0 then K₁ w else if 0 < ε * lightHeight w then K₁ (adsPhotonU (ε * s) w) else
    if hw : w ∈ lightHalf ε then h.glue.cone (Δ.suspPt (h.exists_param hw).choose) else K₁ w
  have f1 : ∀ w, ε * lightHeight w < 0 → f w = K₁ w := fun w hw => if_pos hw
  have f2 : ∀ w, 0 < ε * lightHeight w → f w = K₁ (adsPhotonU (ε * s) w) := fun w hw => by simp only [f]; rw [if_neg (not_lt.2 hw.le), if_pos hw]
  have f3 : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → f (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q) := by
    intro q hs hq
    obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
    have hw : adsConeLift 1 (Δ.suspDev q) ∈ lightHalf ε := (h.face _).2 ⟨d1, by rw [d2, hs]⟩
    simp only [f]
    have h0 : ε * lightHeight (adsConeLift 1 (Δ.suspDev q)) = 0 := mul_eq_zero_of_right _ hw.1
    rw [if_neg (by rw [h0]; exact lt_irrefl _), if_neg (by rw [h0]; exact lt_irrefl _), dif_pos hw]
    obtain ⟨c1, -, c3⟩ := (h.exists_param hw).choose_spec
    exact congrArg _ (Δ.suspPt_eq_of_suspDev_eq_of_injOn (S := {s₀ + 1}) (injOn_singleton _ _) c1 hs (h.glue.isOpenEmbedding.injective c3))
  -- a class off `L₁⁺` is not a point of the seam
  have hseam : ∀ w ∈ h.glue.rest, ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K₁ w ≠ h.glue.cone (Δ.suspPt q) := by
    intro w hw q hs hq e
    rw [a2 ⟨w, hw⟩, h.glue.cls_eq_cone_iff] at e
    obtain ⟨q', hs', hq', e'⟩ := (h.glue.mem_lap_iff w).1 e.1
    have e2 := e.2
    change h.glue.toSusp w = _ at e2
    rw [← e', h.glue.toSusp_eq hs' hq'] at e2
    obtain ⟨n, hn⟩ := suspPt_eq_regular hq' e2
    have hn : s₀ + 1 = q'.1.1 + n := by rw [← hs, hn]
    have e1 : (0 : ℝ) < n := by linarith [hs'.2]
    have e2 : (n : ℝ) < 1 := by linarith [hs'.1]
    have e1 : (0 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    omega
  have hinj : InjOn f (crossing ε) := by
    have hr : ∀ {w}, 0 < ε * lightHeight w → adsPhotonU (ε * s) w ∈ h.glue.rest := fun h1 => h.mem_rest_of_eps ((eps_height_U h.sign (ε * s) _).1.2 h1).ne'
    have key : ∀ w ∈ crossing ε, ∀ w' ∈ crossing ε, f w = f w' → (ε * lightHeight w < 0 → w = w') ∧ (0 < ε * lightHeight w → w = w') := by
      intro w _ w' hw' e
      constructor <;> intro h1 <;> [rw [f1 w h1] at e; rw [f2 w h1] at e] <;> rcases (mem_crossing_iff' h.sign w').1 hw' with h2 | h2 | h2
      · rw [f1 w' h2] at e
        exact K₁.injOn (hmem (h.mem_rest_of_eps h1.ne)) (hmem (h.mem_rest_of_eps h2.ne)) e
      · rw [f2 w' h2] at e
        have := K₁.injOn (hmem (h.mem_rest_of_eps h1.ne)) (hmem (hr h2)) e
        rw [this] at h1
        exact absurd h1 (not_lt.2 ((eps_height_U h.sign (ε * s) _).1.2 h2).le)
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h2
        rw [f3 q hs hq] at e
        exact absurd e (hseam w (h.mem_rest_of_eps h1.ne) q hs hq)
      · rw [f1 w' h2] at e
        have := K₁.injOn (hmem (hr h1)) (hmem (h.mem_rest_of_eps h2.ne)) e
        rw [← this] at h2
        exact absurd h2 (not_lt.2 ((eps_height_U h.sign (ε * s) _).1.2 h1).le)
      · rw [f2 w' h2] at e
        exact (adsPhotonU (ε * s)).injective (K₁.injOn (hmem (hr h1)) (hmem (hr h2)) e)
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h2
        rw [f3 q hs hq] at e
        exact absurd e (hseam _ (hr h1) q hs hq)
    intro w hw w' hw' e
    rcases (mem_crossing_iff' h.sign w).1 hw with h1 | h1 | h1
    · exact (key w hw w' hw' e).1 h1
    · exact (key w hw w' hw' e).2 h1
    · rcases (mem_crossing_iff' h.sign w').1 hw' with h2 | h2 | h2
      · exact ((key w' hw' w hw e.symm).1 h2).symm
      · exact ((key w' hw' w hw e.symm).2 h2).symm
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h1
        obtain ⟨q', hs', hq', rfl⟩ := h.exists_param h2
        rw [f3 q hs hq, f3 q' hs' hq'] at e
        obtain ⟨n, hn⟩ := suspPt_eq_regular hq (h.glue.isIsoEmbedding_cone.isOpenEmbedding.injective e)
        have e1 : q'.1.1 = q.1.1 + n := by rw [hn]
        rw [hs, hs', left_eq_add] at e1
        rw [hn, e1]; simp
  obtain ⟨K, k1, k2, k3⟩ := exists_isIso_of_local (A := adsCoverStructure) (B := h.str) (crossing ε).isOpen hinj (by
    intro w hw
    rcases (mem_crossing_iff' h.sign w).1 hw with h1 | h1 | h1
    · exact ⟨K₁, hmem (h.mem_rest_of_eps h1.ne), a3,
        eventually_of_mem ((isOpen_lt (continuous_const.mul continuous_lightHeight) continuous_const).mem_nhds h1) fun w' hw' => f1 w' hw'⟩
    · refine ⟨(adsPhotonU (ε * s)).toOpenPartialHomeomorph.trans K₁, ?_, (isAdsLift_adsPhotonU (ε * s)).isIso.trans a3,
        eventually_of_mem ((isOpen_lt continuous_const (continuous_const.mul continuous_lightHeight)).mem_nhds h1) fun w' hw' => f2 w' hw'⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨trivial, hmem (h.mem_rest_of_eps ((eps_height_U h.sign (ε * s) _).1.2 h1).ne')⟩
    · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h1
      obtain ⟨ψ, c1, c2, -, c4⟩ := exists_isIso_susp (Δ := Δ) h.glue.isOpenEmbedding.continuous h.glue.covers hq
      refine ⟨ψ.trans χ, ?_, c2.trans b3, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, b1]; exact ⟨c1, trivial⟩
      · filter_upwards [c4 _ (h.eventually_across hs hq)] with w' ⟨q', ⟨d0, d1, d2, d3⟩, e1, e2⟩
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e2, b2, ← e1]
        rcases lt_trichotomy q'.1.1 (s₀ + 1) with h2 | h2 | h2
        · obtain ⟨k1, k2, k3⟩ := d1 h2
          rw [f1 _ k1, ← k3]; exact a2 ⟨_, k2⟩
        · exact f3 q' h2 d0
        · obtain ⟨k1, k2, k3⟩ := d2 h2
          rw [f2 _ k1, ← k3]; exact a2 ⟨_, k2⟩)
  refine ⟨K₁, K, ⟨a1, a2, a3⟩, ⟨k1, k3⟩, k2 ▸ f1, k2 ▸ f2, k2 ▸ f3, fun w hw x hx e => ?_⟩
  obtain ⟨q, hs, hq, rfl⟩ := h.exists_param hx
  rw [k2, f3 q hs hq] at e
  exact hseam w hw q hs hq e

/-- **The rule of l.1286–1288, for `L⁺` and `γ = U_s`.** There are an isomorphism `K₁` from `ũAdS₃ ∖ (L⁺ ∪ c̃)`, the class map, and an isomorphism `K` from the open set
`GX.PhotonCut.crossing`, which contains `L⁺`, into the glued space, with `K w = [w]` on the past side of the light-like plane and `K w = [γ w]` on its future side, for each half. -/
theorem exists_rule : ∃ K₁ K : OpenPartialHomeomorph (AdSCover 2) h.Space,
    (K₁.source = h.glue.rest ∧ (∀ w : h.glue.rest, K₁ w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str K₁) ∧
    (K.source = crossing ε ∧ adsCoverStructure.IsIso h.str K) ∧
    (∀ w, lightHeight w < 0 → K w = K₁ w) ∧ (∀ w, 0 < lightHeight w → K w = K₁ (adsPhotonU s w)) ∧
    (∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → ∃ x ∈ lightHalf ε, K x = h.glue.cone (Δ.suspPt q)) ∧
    ∀ w ∈ h.glue.rest, ∀ x ∈ lightHalf ε, K₁ w ≠ K x := by
  obtain ⟨K₁, K, h1, ⟨h2, h3⟩, h4, h5, h6, h7⟩ := h.exists_cross
  have hseam : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → adsConeLift 1 (Δ.suspDev q) ∈ lightHalf ε := fun q hs hq => by
    obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
    exact (h.face _).2 ⟨d1, by rw [d2, hs]⟩
  rcases h.sign with hε | hε
  · have e : ε * s = s := by rw [hε, one_mul]
    rw [e] at h5
    exact ⟨K₁, K, h1, ⟨h2, h3⟩, fun w hw => h4 w (by rw [hε, one_mul]; exact hw), fun w hw => h5 w (by rw [hε, one_mul]; exact hw), fun q hs hq => ⟨_, hseam q hs hq, h6 q hs hq⟩, h7⟩
  · -- the half `y₂ < 0` is met from the future side: compose with `γ`
    have h4' : ∀ w, 0 < lightHeight w → K w = K₁ w := fun w hw => h4 w (by rw [hε]; linarith)
    have h5' : ∀ w, lightHeight w < 0 → K w = K₁ (adsPhotonU (-s) w) := fun w hw => by
      have := h5 w (by rw [hε]; linarith)
      rwa [show ε * s = -s by rw [hε, neg_one_mul]] at this
    refine ⟨K₁, (adsPhotonU s).toOpenPartialHomeomorph.trans K, h1, ⟨?_, (isAdsLift_adsPhotonU s).isIso.trans h3⟩, fun w hw => ?_, fun w hw => ?_,
      fun q hs hq => ⟨adsPhotonU (-s) (adsConeLift 1 (Δ.suspDev q)), (U_lightHalf (-s) (hseam q hs hq)).1, ?_⟩, fun w hw x hx => ?_⟩
    · ext w
      rw [OpenPartialHomeomorph.trans_source, h2]
      show True ∧ adsPhotonU s w ∈ crossing ε ↔ w ∈ crossing ε
      rw [true_and, mem_crossing_iff, mem_crossing_iff, (lightHeight_U s w).1, (lightHeight_U s w).2]
      refine or_congr Iff.rfl (or_congr Iff.rfl ⟨fun h8 => ?_, fun h8 => (U_lightHalf s h8).1⟩)
      have := (U_lightHalf (-s) h8).1
      rwa [U_neg_apply] at this
    · show K (adsPhotonU s w) = _
      rw [h5' _ ((lightHeight_U s w).2.2 hw), U_neg_apply]
    · exact h4' _ ((lightHeight_U s w).1.2 hw)
    · show K (adsPhotonU s (adsPhotonU (-s) _)) = _
      rw [U_apply_neg]; exact h6 q hs hq
    · exact h7 w hw _ (U_lightHalf s hx).1

/-- Every point off the line is a class of a point of `ũAdS₃ ∖ (L⁺ ∪ c̃)` or a point of the seam, `K x`, `x ∈ L⁺`. -/
theorem cover {K₁ K : AdSCover 2 → h.Space} (h1 : ∀ w : h.glue.rest, K₁ w = h.glue.cls w)
    (h2 : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → ∃ x ∈ lightHalf ε, K x = h.glue.cone (Δ.suspPt q))
    {z : h.Space} (hz : z ∉ h.glue.line) : (∃ w ∈ h.glue.rest, K₁ w = z) ∨ ∃ x ∈ lightHalf ε, K x = z := by
  haveI : Nonempty L := C.nonempty
  rcases Causal.Gluing.exists_ι z with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨w, w.2, h1 w⟩
  · obtain ⟨q, hq, rfl⟩ := Δ.exists_suspPt_Ico y
    -- a parameter in `]s₀, s₀ + 1]`
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc one_pos q.1.1 s₀
    rw [zsmul_eq_mul, mul_one] at hm
    obtain ⟨⟨s, t⟩, r⟩ := q
    have e := Δ.suspPt_add_int m s t r
    have hr : 0 < (r : ℝ) * Real.sin t := by
      refine lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s, t), r)) fun h0 => hz ?_
      exact ⟨_, ⟨_, rfl⟩, congrArg _ (singLine_eq_suspPt (Δ := Δ) (q := ((s, t), r)) h0.symm)⟩
    rcases hm.2.lt_or_eq with h3 | h3
    · have h4 := h.glue.lap_le ((h.glue.mem_lap_iff _).2 ⟨((s + m, t), r), ⟨hm.1, h3⟩, hr, rfl⟩)
      refine Or.inl ⟨adsConeLift 1 (Δ.suspDev ((s + m, t), r)), h4, ?_⟩
      rw [← e]
      exact (h1 ⟨_, h4⟩).trans (h.glue.cls_eq (q := ((s + m, t), r)) ⟨hm.1, h3⟩ hr _)
    · obtain ⟨x, hx, e'⟩ := h2 ((s + m, t), r) h3 hr
      exact Or.inr ⟨x, hx, e'.trans (congrArg _ e)⟩

/-- **The class map** `w ↦ [w]` of `ũAdS₃ ∖ (L⁺ ∪ c̃)`, an isomorphism onto an open part of the glued space. -/
def classMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose

/-- **The map across `L⁺`**: `[w]` on the past side of the light-like plane, `[γ w]` on its future side; an isomorphism from `GX.PhotonCut.crossing` onto an open part
of the glued space. -/
def crossMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose_spec.choose

theorem maps_spec : (h.classMap.source = h.glue.rest ∧ (∀ w : h.glue.rest, h.classMap w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str h.classMap) ∧
    (h.crossMap.source = crossing ε ∧ adsCoverStructure.IsIso h.str h.crossMap) ∧
    (∀ w, lightHeight w < 0 → h.crossMap w = h.classMap w) ∧ (∀ w, 0 < lightHeight w → h.crossMap w = h.classMap (adsPhotonU s w)) ∧
    (∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 →
      ∃ x ∈ lightHalf ε, h.crossMap x = h.glue.cone (Δ.suspPt q)) ∧
    ∀ w ∈ h.glue.rest, ∀ x ∈ lightHalf ε, h.classMap w ≠ h.crossMap x := h.exists_rule.choose_spec.choose_spec

theorem cover_maps {z : h.Space} (hz : z ∉ h.glue.line) : (∃ w ∈ h.glue.rest, h.classMap w = z) ∨ ∃ x ∈ lightHalf ε, h.crossMap x = z :=
  h.cover h.maps_spec.1.2.1 h.maps_spec.2.2.2.2.1 hz

theorem maps_notMem_line : (∀ w ∈ h.glue.rest, h.classMap w ∉ h.glue.line) ∧ ∀ w ∈ crossing ε, h.crossMap w ∉ h.glue.line := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -⟩ := h.maps_spec
  rw [← h.glue.str_sing]
  exact ⟨fun w hw h1 => absurd ((a3.1 w (a1 ▸ hw)).1 h1) (notMem_empty _), fun w hw h1 => absurd ((b2.1 w (b1 ▸ hw)).1 h1) (notMem_empty _)⟩

/-- A point of `L⁺` is a limit of points of the past side of the light-like plane. -/
theorem frequently_past {x : AdSCover 2} (hx : x ∈ lightHalf ε) : ∃ᶠ w in 𝓝 x, lightHeight w < 0 := by
  have hc : Tendsto (fun θ : ℝ => (AdSCover.mk θ x.space : AdSCover 2)) (𝓝 x.angle) (𝓝 x) :=
    (continuous_mk.comp (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  refine hc.frequently ?_
  have h1 : ∃ᶠ θ in 𝓝 x.angle, θ < x.angle := (eventually_mem_nhdsWithin (a := x.angle) (s := Iio x.angle)).frequently.filter_mono nhdsWithin_le_nhds
  refine h1.mono fun θ hθ => ?_
  rw [lightHeight_mk, hx.1]; linarith

/-- **The printed rule, in the form of the two maps of `maps_spec`, determines the space off the line.** Let `Y` be a space with a singular AdS structure `S`, `f` an isomorphism from
`ũAdS₃ ∖ (L⁺ ∪ c̃)` onto an open part of `Y`, and `k` an isomorphism from an open `N`, `L⁺ ⊆ N ⊆ crossing`, onto an open part of `Y`, with `k w = f w` on the
past side of the light-like plane and `k w = f (γ w)` on its future side. Then there is an isomorphism `F` from the complement of the line in the glued space onto the
union of the two images, with `F [w] = f w` and `F (K w) = k w`; and every map that has these two properties is equal to `F` off the line. -/
theorem unique {Y : Type*} [TopologicalSpace Y] {S : SingularKStructure (-1) Y} {f k : OpenPartialHomeomorph (AdSCover 2) Y}
    (hfs : f.source = h.glue.rest) (hf : adsCoverStructure.IsIso S f) (hN : lightHalf ε ⊆ k.source) (hN' : k.source ⊆ crossing ε)
    (hk : adsCoverStructure.IsIso S k) (r₁ : ∀ w ∈ k.source, lightHeight w < 0 → k w = f w)
    (r₂ : ∀ w ∈ k.source, 0 < lightHeight w → k w = f (adsPhotonU s w)) :
    ∃ F : OpenPartialHomeomorph h.Space Y, F.source = h.glue.lineᶜ ∧ F.target = f.target ∪ k.target ∧ h.str.IsIso S F ∧
      ((∀ w ∈ h.glue.rest, F (h.classMap w) = f w) ∧ ∀ w ∈ k.source, F (h.crossMap w) = k w) ∧
      ∀ F' : h.Space → Y, (∀ w ∈ h.glue.rest, F' (h.classMap w) = f w) → (∀ w ∈ k.source, F' (h.crossMap w) = k w) → EqOn F' F h.glue.lineᶜ := by
  classical
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1, c2, -, c4⟩ := h.maps_spec
  obtain ⟨l1, l2⟩ := h.maps_notMem_line
  haveI := h.glue.nonempty_rest
  haveI : Nonempty h.Space := ⟨h.glue.cls (Classical.arbitrary _)⟩
  have hr : ∀ {w}, 0 < lightHeight w → adsPhotonU s w ∈ h.glue.rest := fun h1 => h.mem_rest_of_ne ((lightHeight_U s _).1.2 h1).ne'
  let φ : h.Space → Y := fun z => if z ∈ h.classMap.target then f (h.classMap.symm z) else k (h.crossMap.symm z)
  have p1 : ∀ w ∈ h.glue.rest, φ (h.classMap w) = f w := fun w hw => by
    have hw' : w ∈ h.classMap.source := a1 ▸ hw
    simp only [φ]; rw [if_pos (h.classMap.map_source hw'), h.classMap.left_inv hw']
  have p2 : ∀ w ∈ k.source, φ (h.crossMap w) = k w := fun w hw => by
    rcases (mem_crossing_iff w).1 (hN' hw) with h1 | h1 | h1
    · rw [c1 w h1, p1 w (h.mem_rest_of_ne h1.ne), r₁ w hw h1]
    · rw [c2 w h1, p1 _ (hr h1), r₂ w hw h1]
    · simp only [φ]
      rw [if_neg, h.crossMap.left_inv (b1 ▸ hN' hw)]
      intro h2
      refine c4 _ ?_ w h1 (h.classMap.right_inv h2)
      have := h.classMap.map_target h2
      rwa [a1] at this
  -- a point of the seam does not go to the image of `f`
  have p3 : ∀ w ∈ h.glue.rest, ∀ x ∈ lightHalf ε, f w ≠ k x := by
    intro w hw x hx e
    have hw' : w ∈ f.source := hfs ▸ hw
    have h1 : Tendsto (fun v => f.symm (k v)) (𝓝 x) (𝓝 w) := by
      have h2 := (f.symm.continuousAt (f.map_source hw')).tendsto
      rw [f.left_inv hw', e] at h2
      exact h2.comp (k.continuousAt (hN hx))
    have h3 : ∀ᶠ v in 𝓝 x, v ∈ k.source := k.open_source.mem_nhds (hN hx)
    have h4 : ∃ᶠ v in 𝓝 x, f.symm (k v) = v := ((frequently_past hx).and_eventually h3).mono fun v ⟨k1, k2⟩ => by
      rw [r₁ v k2 k1, f.left_inv (hfs ▸ h.mem_rest_of_ne k1.ne)]
    have h5 : x = w := by
      by_contra hne
      obtain ⟨V, V', hV, hV', hxV, hwV', hd⟩ := t2_separation hne
      obtain ⟨v, k1, k2, k3⟩ := (h4.and_eventually ((h1.eventually (hV'.mem_nhds hwV')).and (hV.eventually_mem hxV))).exists
      rw [k1] at k2
      exact Set.disjoint_left.1 hd k3 k2
    exact ((h.mem_rest_iff w).1 hw).elim (fun h6 => h6 (h5 ▸ hx.1)) fun h6 => absurd hx.2 (not_lt.2 (h5 ▸ h6.le))
  have hinj : InjOn φ h.glue.lineᶜ := by
    intro z hz z' hz' e
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases h.cover_maps hz' with ⟨w', hw', rfl⟩ | ⟨x', hx', rfl⟩
    · rw [p1 w hw, p1 w' hw'] at e
      rw [f.injOn (hfs ▸ hw) (hfs ▸ hw') e]
    · rw [p1 w hw, p2 x' (hN hx')] at e; exact absurd e (p3 w hw x' hx')
    · rw [p2 x (hN hx), p1 w' hw'] at e; exact absurd e.symm (p3 w' hw' x hx)
    · rw [p2 x (hN hx), p2 x' (hN hx')] at e
      rw [k.injOn (hN hx) (hN hx') e]
  have hop : IsOpen h.glue.lineᶜ := by rw [← h.glue.str_sing]; exact h.str.isClosed_sing.isOpen_compl
  obtain ⟨F, g1, g2, g3⟩ := exists_isIso_of_local (A := h.str) (B := S) hop hinj (by
    intro z hz
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans f, ?_, a3.symm.trans hf, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw', hfs]; exact hw⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with z hz
        exact if_pos hz
    · have hx' : x ∈ h.crossMap.source := b1 ▸ lightHalf_subset_crossing hx
      have hsrc : h.crossMap x ∈ (h.crossMap.symm.trans k).source := by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.crossMap.map_source hx', by rw [mem_preimage, h.crossMap.left_inv hx']; exact hN hx⟩
      refine ⟨h.crossMap.symm.trans k, hsrc, b2.symm.trans hk, ?_⟩
      filter_upwards [(h.crossMap.symm.trans k).open_source.mem_nhds hsrc] with z hz
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      have := p2 _ hz.2
      rw [h.crossMap.right_inv hz.1] at this
      exact this)
  refine ⟨F, g1, ?_, g3, ⟨fun w hw => by rw [g2]; exact p1 w hw, fun w hw => by rw [g2]; exact p2 w hw⟩, fun F' q1 q2 z hz => ?_⟩
  · rw [← F.image_source_eq_target, g1, g2]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [p1 w hw]; exact Or.inl (f.map_source (hfs ▸ hw))
      · rw [p2 x (hN hx)]; exact Or.inr (k.map_source (hN hx))
    · rintro (hy | hy)
      · have h1 := f.map_target hy
        rw [hfs] at h1
        exact ⟨_, l1 _ h1, by rw [p1 _ h1, f.right_inv hy]⟩
      · have h1 := k.map_target hy
        exact ⟨_, l2 _ (hN' h1), by rw [p2 _ h1, k.right_inv hy]⟩
  · rw [g2]
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [q1 w hw, p1 w hw]
    · rw [q2 x (hN hx), p2 x (hN hx)]

/-- **The choice of the circle `L` and of its developing data does not matter**: for one `ε` and one `s`, the glued spaces of two of them are isomorphic off their lines, by the isomorphism
`[w] ↦ [w]`, `K w ↦ K w`. -/
theorem unique_circle {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData} {s₀' : ℝ} (h' : IsLightCut Δ' ε s s₀') :
    ∃ F : OpenPartialHomeomorph h.Space h'.Space, F.source = h.glue.lineᶜ ∧ F.target = h'.glue.lineᶜ ∧ h.str.IsIso h'.str F ∧
      (∀ w ∈ h.glue.rest, F (h.classMap w) = h'.classMap w) ∧ ∀ w ∈ crossing ε, F (h.crossMap w) = h'.crossMap w := by
  obtain ⟨⟨a1, -, a3⟩, ⟨b1, b2⟩, c1, c2, -⟩ := h'.maps_spec
  obtain ⟨F, g1, g2, g3, ⟨g4, g5⟩, -⟩ := h.unique (f := h'.classMap) (k := h'.crossMap) a1 a3 (b1 ▸ lightHalf_subset_crossing) b1.subset b2
    (fun w _ hw => c1 w hw) fun w _ hw => c2 w hw
  refine ⟨F, g1, g2.trans (Subset.antisymm ?_ fun z hz => ?_), g3, g4, fun w hw => g5 w (b1 ▸ hw)⟩
  · rintro z (hz | hz)
    · have := h'.maps_notMem_line.1 _ (a1 ▸ h'.classMap.map_target hz)
      rwa [h'.classMap.right_inv hz] at this
    · have := h'.maps_notMem_line.2 _ (b1 ▸ h'.crossMap.map_target hz)
      rwa [h'.crossMap.right_inv hz] at this
  · rcases h'.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl (h'.classMap.map_source (a1 ▸ hw))
    · exact Or.inr (h'.crossMap.map_source (b1 ▸ lightHalf_subset_crossing hx))

/-- **On the glued space the structure is determined by the rule**, line included, for `s ≠ 0`: a structure `S` for which the class map, and the map across `L⁺` on
one open `N` with `L⁺ ⊆ N`, are isomorphisms has singular set the line, and is the structure of the space up to the identity. -/
theorem str_unique (hs0 : s ≠ 0) {S : SingularKStructure (-1) h.Space} (h₁ : adsCoverStructure.IsIso S h.classMap) {N : Opens (AdSCover 2)}
    (hN : lightHalf ε ⊆ N) (h₂ : adsCoverStructure.IsIso S (h.crossMap.restrOpen N N.isOpen)) :
    S.sing = h.glue.line ∧ h.str.IsIso S (OpenPartialHomeomorph.refl _) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -⟩ := h.maps_spec
  have hloc : ∀ x ∉ h.str.sing, ∃ ψ : OpenPartialHomeomorph h.Space h.Space, x ∈ ψ.source ∧ (∀ᶠ y in 𝓝 x, y = ψ y) ∧ h.str.IsIso S ψ := by
    intro x hx
    rw [h.glue.str_sing] at hx
    rcases h.cover_maps hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans h.classMap, ?_, ?_, a3.symm.trans h₁⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw']; exact hw'⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with y hy
        exact (h.classMap.right_inv hy).symm
    · have hw' : w ∈ h.crossMap.source := b1 ▸ lightHalf_subset_crossing hw
      refine ⟨h.crossMap.symm.trans (h.crossMap.restrOpen N N.isOpen), ?_, ?_, b2.symm.trans h₂⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source]
        exact ⟨h.crossMap.map_source hw', by rw [mem_preimage, h.crossMap.left_inv hw']; exact ⟨hw', hN hw⟩⟩
      · filter_upwards [h.crossMap.open_target.mem_nhds (h.crossMap.map_source hw')] with y hy
        exact (h.crossMap.right_inv hy).symm
  have hs : S.sing = h.glue.line := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_contra hx'
      obtain ⟨ψ, k1, k2, k3⟩ := hloc x (by rwa [h.glue.str_sing])
      have k4 := k2.self_of_nhds
      rw [← h.glue.str_sing] at hx'
      exact hx' ((k3.1 x k1).1 (k4 ▸ hx))
    · by_contra hx'
      obtain ⟨e, he, hxe⟩ := S.exists_chart hx'
      refine h.glue.no_regular_extension (h.hol_ne_one hs0) hx ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy hys e' he' hye' => ?_⟩
      obtain ⟨ψ, k1, k2, k3⟩ := hloc y hys
      have k4 := k2.self_of_nhds
      obtain ⟨g, hg⟩ := k3.2 y k1 hys e' he' hye' e he (k4 ▸ hy)
      exact ⟨g, (k2.and hg).mono fun z hz => by rw [← hz.2, ← hz.1]⟩
  refine ⟨hs, SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => hloc x hx⟩
  rw [hs, h.glue.str_sing]; rfl

end IsLightCut

/-! ## 6. The rule on curves -/

namespace IsLightCut

variable (h : IsLightCut Δ ε s s₀)

/-- **The rule of l.1286–1288 on curves.** Let `α` be a future time-like curve of `ũAdS₃` that ends at a point `x = α 1` of `L⁺`.

* `α` stays, before `x`, in `ũAdS₃ ∖ (L⁺ ∪ c̃)`, on the past side of the light-like plane.
* Let `β` be a future time-like curve that starts at `γ x`. After `γ x` it stays in `ũAdS₃ ∖ (L⁺ ∪ c̃)`, on the future side of the light-like plane, and there is a
  future time-like curve `Γ` of the glued space that is `[α]`, then passes through the point `K x` of the seam, then is `[β]`.
* `γ x` is the only point of `L⁺` with this property: for a future time-like `β` that starts at a point of `L⁺`, `[β]` starts where `[α]` ends iff `β 0 = γ x`. -/
theorem continuation {α : ℝ → AdSCover 2} (hα : AdSCover.IsCausalCurve (KLt (-1)) α) (hx : α 1 ∈ lightHalf ε) :
    (∀ τ ∈ Ico (0 : ℝ) 1, α τ ∈ h.glue.rest ∧ lightHeight (α τ) < 0) ∧
    Tendsto (fun τ => h.classMap (α τ)) (𝓝[<] 1) (𝓝 (h.crossMap (α 1))) ∧
    ∀ β : ℝ → AdSCover 2, AdSCover.IsCausalCurve (KLt (-1)) β → β 0 ∈ lightHalf ε →
      (∀ τ ∈ Ioc (0 : ℝ) 1, β τ ∈ h.glue.rest ∧ 0 < lightHeight (β τ)) ∧
      (Tendsto (fun τ => h.classMap (β τ)) (𝓝[>] 0) (𝓝 (h.crossMap (α 1))) ↔ β 0 = adsPhotonU s (α 1)) ∧
      (β 0 = adsPhotonU s (α 1) → ∃ Γ : ℝ → h.Space, h.str.IsCurve (KLt (-1)) Γ ∧ (∀ τ ∈ Ico (0 : ℝ) 1, Γ (τ / 2) = h.classMap (α τ)) ∧
        Γ (1 / 2) = h.crossMap (α 1) ∧ ∀ τ ∈ Ioc (0 : ℝ) 1, Γ ((1 + τ) / 2) = h.classMap (β τ)) := by
  obtain ⟨-, ⟨b1, b2⟩, c1, c2, -⟩ := h.maps_spec
  haveI := h.glue.t2Space
  have hR := isKInvariant_klt (-1)
  have a1 : ∀ τ ∈ Ico (0 : ℝ) 1, lightHeight (α τ) < 0 := fun τ hs => by
    have := lightHeight_mono.1 (curve_lt hα hs.1 hs.2 le_rfl); rwa [hx.1] at this
  have a2 : ∀ τ ∈ Icc (0 : ℝ) 1, α τ ∈ h.crossMap.source := fun τ hs => by
    rw [b1]
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1]; exact lightHalf_subset_crossing hx
    · exact (mem_crossing_iff _).2 (Or.inl (a1 τ ⟨hs.1, h1⟩))
  have a3 : h.str.IsCurve (KLt (-1)) (h.crossMap ∘ α) := b2.isCurve hR ((adsCoverStructure_isCurve_iff hR).2 hα) a2
  refine ⟨fun τ hs => ⟨h.mem_rest_of_ne (a1 τ hs).ne, a1 τ hs⟩, ?_, fun β hβ hβ0 => ?_⟩
  · have h1 : Tendsto (h.crossMap ∘ α) (𝓝[<] 1) (𝓝 (h.crossMap (α 1))) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one (α := ℝ))]
      exact (a3.1 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with τ hs
    exact c1 _ (a1 τ hs)
  have d1 : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 < lightHeight (β τ) := fun τ hs => by
    have := lightHeight_mono.1 (curve_lt hβ le_rfl hs.1 hs.2); rwa [hβ0.1] at this
  -- the curve `γ⁻¹ β`
  have e0 : ∀ w, adsPhotonU s (adsPhotonU (-s) w) = w := fun w => by have := U_neg_apply (-s) w; rwa [neg_neg] at this
  have hβ' : AdSCover.IsCausalCurve (KLt (-1)) (fun τ => adsPhotonU (-s) (β τ)) := (isAdsLift_adsPhotonU (-s)).isCausalCurve hR hβ
  have hβ0' : adsPhotonU (-s) (β 0) ∈ lightHalf ε := (U_lightHalf (-s) hβ0).1
  have d2 : ∀ τ ∈ Ioc (0 : ℝ) 1, 0 < lightHeight (adsPhotonU (-s) (β τ)) := fun τ hs => (lightHeight_U _ _).1.2 (d1 τ hs)
  have d3 : ∀ τ ∈ Icc (0 : ℝ) 1, adsPhotonU (-s) (β τ) ∈ h.crossMap.source := fun τ hs => by
    rw [b1]
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact lightHalf_subset_crossing hβ0'
    · exact (mem_crossing_iff _).2 (Or.inr (Or.inl (d2 τ ⟨h1, hs.2⟩)))
  have d4 : h.str.IsCurve (KLt (-1)) (h.crossMap ∘ fun τ => adsPhotonU (-s) (β τ)) := b2.isCurve hR ((adsCoverStructure_isCurve_iff hR).2 hβ') d3
  have d5 : ∀ τ ∈ Ioc (0 : ℝ) 1, h.crossMap (adsPhotonU (-s) (β τ)) = h.classMap (β τ) := fun τ hs => by rw [c2 _ (d2 τ hs), e0]
  have d6 : Tendsto (fun τ => h.classMap (β τ)) (𝓝[>] 0) (𝓝 (h.crossMap (adsPhotonU (-s) (β 0)))) := by
    have h1 : Tendsto (h.crossMap ∘ fun τ => adsPhotonU (-s) (β τ)) (𝓝[>] 0) (𝓝 (h.crossMap (adsPhotonU (-s) (β 0)))) := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact (d4.1 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with τ hs
    exact d5 τ hs
  refine ⟨fun τ hs => ⟨h.mem_rest_of_ne (d1 τ hs).ne', d1 τ hs⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩
  · have h2 := h.crossMap.injOn (d3 0 ⟨le_rfl, zero_le_one⟩) (a2 1 ⟨zero_le_one, le_rfl⟩) (tendsto_nhds_unique d6 h1)
    rw [← h2, e0]
  · rw [h1, U_neg_apply] at d6; exact d6
  · have hj : (h.crossMap ∘ α) 1 = (h.crossMap ∘ fun τ => adsPhotonU (-s) (β τ)) 0 := by
      show _ = h.crossMap (adsPhotonU (-s) (β 0)); rw [h1, U_neg_apply]; rfl
    refine ⟨_, CauchyPrinted.isCurve_concat hR (isLocTrans_klt_neg (by norm_num)) a3 d4 hj, fun τ hs => ?_, concatPath_half, fun τ hs => ?_⟩
    · rw [concatPath_of_le (by linarith [hs.2]), show 2 * (τ / 2) = τ by ring]
      exact c1 _ (a1 τ hs)
    · rw [concatPath_of_lt (by linarith [hs.1]), show 2 * ((1 + τ) / 2) - 1 = τ by ring]
      exact d5 τ hs

end IsLightCut

/-! ## 7. The singular AdS spacetime and the criterion -/

/-- The two signs of a light-like type: `true` is positive for the factor of the lifted holonomy, and not for the gluing map; `false` the opposite. Neither is regular. -/
theorem lightlike_signs {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b : Bool} {k : ℤ} :
    (C.HasType (.lightlike b true k) → C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular) ∧
    (C.HasType (.lightlike b false k) → ¬ C.IsPositive ∧ C.IsPositiveGlue ∧ ¬ C.IsRegular) :=
  ⟨fun h => ⟨h.isLightlikePositive.isPositive, h.isLightlikePositive.not_isPositiveGlue, fun hr => h.isLightlikePositive.not_isPositiveGlue hr.isPositiveGlue⟩,
    fun h => ⟨h.isLightlikeNegative.compl_isPositive.2, h.isLightlikeNegative.isPositiveGlue, fun hr => h.isLightlikeNegative.compl_isPositive.2 hr.isPositive⟩⟩

theorem lightHalf_nonempty {ε : ℝ} (hε : ε = 1 ∨ ε = -1) : (lightHalf ε).Nonempty :=
  (lightHalf_spec.2.2.2 ε hε).1.nonempty

namespace IsLightCut

variable (h : IsLightCut Δ ε s s₀) {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData}

/-- **The type of every link** of a point of the line, whatever the circle and the local model: `.lightlike b true 2` for `ε s > 0`, `.lightlike b false 2` for `ε s < 0`; `b` is the
time orientation of the direction from which the line is read. -/
theorem link_hasType {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (0 < ε * s → ∃ b, C'.HasType (.lightlike b true 2)) ∧ (ε * s < 0 → ∃ b, C'.HasType (.lightlike b false 2)) := by
  have key : ∀ b : Bool, C.HasType (.lightlike true b 2) → ∃ a, C'.HasType (.lightlike a b 2) := fun b hb => by
    have h0 : h.str.HasLineClass x (LinkType.lightlike true b 2).antiClass :=
      ⟨L, inferInstance, C, Δ, h.glue.isSingLinePointVia hx, by rw [GammaLinkCircle.hasType_iff.1 hb]⟩
    have h1 := h0.unique ⟨L', inferInstance, C', Δ', h', rfl⟩
    have h2 := C'.linkType.mem_antiClass_self
    rw [← h1, antiClass_lightlike] at h2
    rcases h2 with h2 | h2
    · exact ⟨true, GammaLinkCircle.hasType_iff.2 h2⟩
    · exact ⟨false, GammaLinkCircle.hasType_iff.2 h2⟩
  exact ⟨fun hs0 => key _ (h.hasType.1 hs0), fun hs0 => key _ (h.hasType.2 hs0)⟩

/-- **The two signs of every link** of a point of the line, for `s ≠ 0`: `IsPositive` (the factor of the lifted holonomy of the developing map, the letter of l.739 and
l.919–921) iff `0 < ε s`; `IsPositiveGlue` (the gluing map, the convention of record, DEC-232) iff `ε s < 0`; light-like of degree `2`; not regular. -/
theorem link_signs (hs0 : s ≠ 0) {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (∃ a b, C'.HasType (.lightlike a b 2)) ∧ C'.linkType.degree = 2 ∧ ¬ C'.IsRegular ∧ (C'.IsPositive ↔ 0 < ε * s) ∧ (C'.IsPositiveGlue ↔ ε * s < 0) := by
  obtain ⟨h1, h2⟩ := h.link_hasType hx h'
  rcases lt_or_gt_of_ne (h.eps_mul_ne hs0) with h0 | h0
  · obtain ⟨b, h3⟩ := h2 h0
    obtain ⟨h4, h5, h6⟩ := lightlike_signs.2 h3
    exact ⟨⟨_, _, h3⟩, by rw [GammaLinkCircle.hasType_iff.1 h3]; rfl, h6, iff_of_false h4 (not_lt.2 h0.le), iff_of_true h5 h0⟩
  · obtain ⟨b, h3⟩ := h1 h0
    obtain ⟨h4, h5, h6⟩ := lightlike_signs.1 h3
    exact ⟨⟨_, _, h3⟩, by rw [GammaLinkCircle.hasType_iff.1 h3]; rfl, h6, iff_of_true h4 h0, iff_of_false h5 (not_lt.2 h0.le)⟩

/-- **« This light-like singularity is positive if and only if `γ` sends every point of `L⁺` in its own causal past »** (l.1445–1447), for `γ ≠ 1` and for **each** of the two halves,
in the two conventions. For every link of every point of the line:

* `IsPositiveGlue` (the convention of record, DEC-232: the gluing map) iff `γ x ≤ x` for every `x ∈ L⁺`: the printed criterion;
* `IsPositive` (the letter: the factor of the lifted holonomy of the developing map) iff `x ≤ γ x` for every `x ∈ L⁺`: the opposite one, and the printed criterion is
  false in this convention, for every `γ ≠ 1`. -/
theorem criterion (hs0 : s ≠ 0) {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (C'.IsPositiveGlue ↔ ∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ (adsPhotonU s y) y) ∧
    (C'.IsPositive ↔ ∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ y (adsPhotonU s y)) ∧
    ¬ (C'.IsPositive ↔ ∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ (adsPhotonU s y) y) := by
  obtain ⟨-, -, -, h1, h2⟩ := h.link_signs hs0 hx h'
  obtain ⟨y₀, hy₀⟩ := lightHalf_nonempty h.sign
  have hne := h.eps_mul_ne hs0
  have h3 : (∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ (adsPhotonU s y) y) ↔ ε * s < 0 :=
    ⟨fun h3 => lt_of_le_of_ne ((push_iff h.sign s hy₀).2.2.2.1.1 (h3 y₀ hy₀)) hne, fun h3 y hy => (push_iff h.sign s hy).2.2.2.1.2 h3.le⟩
  have h4 : (∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ y (adsPhotonU s y)) ↔ 0 < ε * s :=
    ⟨fun h3 => lt_of_le_of_ne ((push_iff h.sign s hy₀).2.2.2.2.1.1 (h3 y₀ hy₀)) (Ne.symm hne), fun h3 y hy => (push_iff h.sign s hy).2.2.2.2.1.2 h3.le⟩
  rw [h1, h2, h3, h4]
  refine ⟨Iff.rfl, Iff.rfl, fun h5 => ?_⟩
  rcases lt_or_gt_of_ne hne with h0 | h0
  · exact lt_asymm h0 (h5.2 h0)
  · exact lt_asymm h0 (h5.1 h0)

/-- **BBS § 3.7, l.1443–1447: `ũAdS₃` cut along a light-like half-plane bounded by a light-like `c` and glued back by an isometry `γ` that fixes `c` pointwise**, at the light-like
geodesic of record `c̃`, for each of the two halves `L⁺` and `γ = U_s`, `s ≠ 0`. The space, with its structure:

* it is Hausdorff, a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form;
* its singular set is the line `c`, a closed embedded line; the classes `[w]` tend to the point of parameter `b` of `c` iff `w` tends to `c̃(b)` in `ũAdS₃`;
* `c` is a singular line, every singular line lies in it, and no point is an interaction;
* every point of `c` has a link, and every link of it, in any local model, is light-like of degree `2` and not regular; it is `IsPositiveGlue` iff `γ` sends every
  point of `L⁺` in its own causal past, and `IsPositive` iff `γ` sends every point of `L⁺` in its own causal future;
* no point of `c` is regular in fact. -/
theorem cut_singular (hs0 : s ≠ 0) :
    haveI : Nonempty L := C.nonempty
    (T2Space h.Space ∧ IsSingularAdSSpacetime h.Space h.str ∧ IsSingularKSpacetimeCentred (-1) h.Space h.str ∧
      IsSingularKSpacetimeLiteral (-1) h.Space h.str) ∧
    (h.str.sing = h.glue.line ∧ IsClosedEmbedding (fun b : ℝ => h.glue.cone (singLine L b)) ∧
      range (fun b : ℝ => h.glue.cone (singLine L b)) = h.glue.line ∧
      ∀ (l : Filter h.glue.rest) (b : ℝ), Tendsto h.glue.cls l (𝓝 (h.glue.cone (singLine L b))) ↔
        Tendsto (fun w : h.glue.rest => (w : AdSCover 2)) l (𝓝 (adsPhotonPt b))) ∧
    (h.str.IsSingularLine h.glue.line ∧ (∀ l, h.str.IsSingularLine l → l ⊆ h.glue.line) ∧ ∀ x, ¬ h.str.IsInteraction x) ∧
    (∀ x ∈ h.glue.line, h.str.IsSingLinePointVia x Δ ∧ ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ' : C'.DevData),
      h.str.IsSingLinePointVia x Δ' → (∃ a b, C'.HasType (.lightlike a b 2)) ∧ C'.linkType.degree = 2 ∧ ¬ C'.IsRegular ∧
        (C'.IsPositiveGlue ↔ ∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ (adsPhotonU s y) y) ∧
        (C'.IsPositive ↔ ∀ y ∈ lightHalf ε, adsCoverCausality.le ⊤ y (adsPhotonU s y))) ∧
    ∀ x ∈ h.glue.line, ¬ h.str.IsRegularInFact x := by
  obtain ⟨h1, -, ⟨h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, h10⟩ := h.glue.coneGlue_singular
  refine ⟨h1, ⟨h3, h4, h5, fun l b => ?_⟩, ⟨h6, h7, h9⟩, fun x hx => ⟨h8 x hx, fun L' _ C' Δ' h' => ?_⟩, h10 (h.hol_ne_one hs0)⟩
  · rw [h.glue.tendsto_cls_line_iff b, h.pt_eq, adsConeLift_smul_ray (Or.inl rfl), if_pos rfl]
  · obtain ⟨k1, k2, k3, -⟩ := h.link_signs hs0 hx h'
    exact ⟨k1, k2, k3, (h.criterion hs0 hx h').1, (h.criterion hs0 hx h').2.1⟩

end IsLightCut

end Cut

/-! ## 8. Every light-like geodesic -/

section General

/-- **BBS § 3.7, l.1443–1447, for every light-like geodesic `c` of `ũAdS₃`, each light-like half-plane `L⁺` bounded by `c`, and every isometry `γ ≠ 1` that fixes `c` pointwise**
(a lift of an element of `G₋₁`). There is a space `Y` with a singular AdS structure `S` such that:

* it is a singular AdS spacetime, in the centred and in the literal form too;
* `K₁`, defined on `ũAdS₃ ∖ (L⁺ ∪ c)`, and `K`, defined on `I⁺(c) ∪ I⁻(c) ∪ L⁺`, are isomorphisms onto open parts of `Y`, with `K = K₁` on `I⁻(c)` and `K w = K₁ (γ w)` on `I⁺(c)`: a
  curve that crosses `L⁺` at `x` from the past side is continued from `γ x`; the image of `K₁` and `K(L⁺)` are disjoint, and cover `Y` less the line;
* the singular set is a copy `i(c)` of `c`, closed and embedded, whose neighbourhoods are those of `c` in `ũAdS₃`; it is a singular line, it contains every other, and no
  point is an interaction or, on the line, regular in fact;
* every point of the line has a link, and every link of it is light-like of degree `2`, not regular; it is `IsPositiveGlue` iff `γ` sends every point of `L⁺` in its own causal past,
  and `IsPositive` iff `γ` sends every point of `L⁺` in its own causal future. -/
theorem cut_every {c H : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) (hH : IsLightHalfPlane c H) {g₀ : kGroup (-1) 2} {γ : AdSCover 2 ≃ₜ AdSCover 2}
    (hγ : IsAdsLift g₀ γ) (hfix : ∀ w ∈ c, γ w = w) (hne : γ ≠ Homeomorph.refl _) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (S : SingularKStructure (-1) Y) (K₁ K : OpenPartialHomeomorph (AdSCover 2) Y) (i : c → Y),
      (T2Space Y ∧ IsSingularAdSSpacetime Y S ∧ IsSingularKSpacetimeCentred (-1) Y S ∧ IsSingularKSpacetimeLiteral (-1) Y S) ∧
      ((K₁.source = (H ∪ c)ᶜ ∧ adsCoverStructure.IsIso S K₁) ∧
        (K.source = adsCoverCausality.Iplus ⊤ c ∪ adsCoverCausality.Iminus ⊤ c ∪ H ∧ adsCoverStructure.IsIso S K) ∧
        (∀ w ∈ adsCoverCausality.Iminus ⊤ c, K w = K₁ w) ∧ (∀ w ∈ adsCoverCausality.Iplus ⊤ c, K w = K₁ (γ w)) ∧
        S.singᶜ = K₁.target ∪ K '' H ∧ Disjoint K₁.target (K '' H)) ∧
      (IsClosedEmbedding i ∧ range i = S.sing ∧ ∀ (l : Filter (AdSCover 2)), K₁.source ∈ l → ∀ z : c, Tendsto K₁ l (𝓝 (i z)) ↔ l ≤ 𝓝 (z : AdSCover 2)) ∧
      (S.IsSingularLine S.sing ∧ (∀ l, S.IsSingularLine l → l ⊆ S.sing) ∧ (∀ x, ¬ S.IsInteraction x) ∧ ∀ x ∈ S.sing, ¬ S.IsRegularInFact x) ∧
      ∀ x ∈ S.sing, (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), S.IsSingLinePointVia x Δ) ∧
        ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), S.IsSingLinePointVia x Δ →
          (∃ a b, C.HasType (.lightlike a b 2)) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
          (C.IsPositiveGlue ↔ ∀ y ∈ H, adsCoverCausality.le ⊤ (γ y) y) ∧ (C.IsPositive ↔ ∀ y ∈ H, adsCoverCausality.le ⊤ y (γ y)) := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ H = φ '' lightHalf ε := by
    rcases (isLightHalfPlane_iff hφ).1 hH with h | h
    exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  -- `γ` read at `c̃`
  obtain ⟨s, hs, -⟩ := exists_eq_adsPhotonU ((hφ.trans hγ).trans hφ.symm) fun w hw => by
    simp only [Homeomorph.trans_apply, hfix _ (mem_image_of_mem φ hw), Homeomorph.symm_apply_apply]
  have hγφ : ∀ w, γ (φ w) = φ (adsPhotonU s w) := fun w => by
    rw [← hs]; simp only [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hs0 : s ≠ 0 := fun h0 => hne (Homeomorph.ext fun w => by
    have := hγφ (φ.symm w)
    rw [h0, adsPhotonU_zero, φ.apply_symm_apply] at this; exact this)
  obtain ⟨L, _, C, Δ, s₀, h⟩ := exists_isLightCut hε s
  haveI : Nonempty L := C.nonempty
  obtain ⟨m1, ⟨n1, n2, n3, n4⟩, ⟨q1, q2, q3⟩, q4, q5⟩ := h.cut_singular hs0
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1, c2, -, c4⟩ := h.maps_spec
  obtain ⟨l1, l2⟩ := h.maps_notMem_line
  have hψ := hφ.symm.isIso
  have hsrc : ∀ (K : OpenPartialHomeomorph (AdSCover 2) h.Space), (φ.symm.toOpenPartialHomeomorph.trans K).source = φ '' K.source := fun K => by
    rw [OpenPartialHomeomorph.trans_source]
    show univ ∩ φ.symm ⁻¹' K.source = _
    rw [univ_inter, φ.image_eq_preimage_symm]
  have happ : ∀ (K : OpenPartialHomeomorph (AdSCover 2) h.Space) (w : AdSCover 2), (φ.symm.toOpenPartialHomeomorph.trans K) w = K (φ.symm w) := fun _ _ => rfl
  have htar : (φ.symm.toOpenPartialHomeomorph.trans h.classMap).target = h.classMap '' h.glue.rest := by
    rw [← OpenPartialHomeomorph.image_source_eq_target, hsrc, image_image, a1]
    exact image_congr fun w _ => by rw [happ, φ.symm_apply_apply]
  have himg : (φ.symm.toOpenPartialHomeomorph.trans h.crossMap) '' (φ '' lightHalf ε) = h.crossMap '' lightHalf ε := by
    rw [image_image]; exact image_congr fun w _ => by rw [happ, φ.symm_apply_apply]
  have hcross : (crossing ε : Set (AdSCover 2)) = adsCoverCausality.Iplus ⊤ adsPhotonGeod ∪ adsCoverCausality.Iminus ⊤ adsPhotonGeod ∪ lightHalf ε := by
    ext w
    rw [mem_union, mem_union, ← (lightHeight_sign_iff w).1, ← (lightHeight_sign_iff w).2, SetLike.mem_coe, mem_crossing_iff]; tauto
  -- the line
  let e : adsPhotonGeod ≃ₜ ℝ :=
    { toFun := fun w => (w : AdSCover 2).space 0
      invFun := fun b => ⟨adsPhotonPt b, mem_range_self b⟩
      left_inv := by rintro ⟨_, b, rfl⟩; exact Subtype.ext (congrArg adsPhotonPt (adsPhoton_smul_zero b))
      right_inv := fun b => adsPhoton_smul_zero b
      continuous_toFun := (continuous_space_apply 0).comp continuous_subtype_val
      continuous_invFun := continuous_adsPhotonPt.subtype_mk _ }
  let i : φ '' adsPhotonGeod → h.Space := fun z => h.glue.cone (singLine L (e ((φ.image adsPhotonGeod).symm z)))
  have hi : i = (fun b => h.glue.cone (singLine L b)) ∘ ((φ.image adsPhotonGeod).symm.trans e) := rfl
  refine ⟨h.Space, inferInstance, h.str, φ.symm.toOpenPartialHomeomorph.trans h.classMap, φ.symm.toOpenPartialHomeomorph.trans h.crossMap, i, m1,
    ⟨⟨?_, hψ.trans a3⟩, ⟨?_, hψ.trans b2⟩, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, fun l hl z => ?_⟩, ⟨n1.symm ▸ q1, n1.symm ▸ q2, q3, n1.symm ▸ q5⟩, fun x hx => ?_⟩
  · rw [hsrc, a1, ← image_union, ← image_compl_eq φ.bijective]; rfl
  · rw [hsrc, b1, hcross, image_union, image_union, hφ.image_iplus, hφ.image_iminus]
  · intro w hw
    rw [← hφ.image_iminus] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [happ, happ, φ.symm_apply_apply]
    exact c1 v ((lightHeight_sign_iff v).2.2 hv)
  · intro w hw
    rw [← hφ.image_iplus] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [happ, happ, hγφ, φ.symm_apply_apply, φ.symm_apply_apply]
    exact c2 v ((lightHeight_sign_iff v).1.2 hv)
  · rw [n1, htar, himg]
    ext z
    constructor
    · intro hz; exact h.cover_maps hz
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      exacts [l1 w hw, l2 w (lightHalf_subset_crossing hw)]
  · rw [htar, himg]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ ⟨x, hx, e⟩
    exact c4 w hw x hx e.symm
  · rw [hi]; exact n2.comp (Homeomorph.isClosedEmbedding _)
  · rw [hi, EquivLike.range_comp (fun b => h.glue.cone (singLine L b)) ((φ.image adsPhotonGeod).symm.trans e), n3, n1]
  · obtain ⟨_, w, ⟨b, rfl⟩, rfl⟩ := z
    have hb : i ⟨φ (adsPhotonPt b), mem_image_of_mem φ ⟨b, rfl⟩⟩ = h.glue.cone (singLine L b) := by
      show h.glue.cone (singLine L (e ((φ.image adsPhotonGeod).symm _))) = _
      rw [show (φ.image adsPhotonGeod).symm ⟨φ (adsPhotonPt b), mem_image_of_mem φ ⟨b, rfl⟩⟩ = ⟨adsPhotonPt b, mem_range_self b⟩ from
        (φ.image adsPhotonGeod).symm_apply_apply ⟨adsPhotonPt b, mem_range_self b⟩]
      exact congrArg _ (congrArg _ (adsPhoton_smul_zero b))
    rw [hb]
    rw [hsrc, a1] at hl
    -- the filter on `ũAdS₃ ∖ (L⁺ ∪ c̃)`
    let l' : Filter h.glue.rest := comap (fun w => φ w) l
    have hl' : map (fun w : h.glue.rest => φ w) l' = l := by
      refine map_comap_of_mem ?_
      convert hl using 1
      ext w; simp [mem_image]
    have h8 := n4 l' b
    have h9 : Tendsto (φ.symm.toOpenPartialHomeomorph.trans h.classMap) l (𝓝 (h.glue.cone (singLine L b))) ↔ Tendsto h.glue.cls l' (𝓝 (h.glue.cone (singLine L b))) := by
      rw [← hl', tendsto_map'_iff]
      refine iff_of_eq (congrArg (fun f => Tendsto f l' _) (funext fun w => ?_))
      show h.classMap (φ.symm (φ w)) = _
      rw [φ.symm_apply_apply]; exact a2 w
    have h10 : l ≤ 𝓝 (φ (adsPhotonPt b)) ↔ Tendsto (fun w : h.glue.rest => (w : AdSCover 2)) l' (𝓝 (adsPhotonPt b)) := by
      rw [← hl', φ.isInducing.tendsto_nhds_iff]; exact Iff.rfl
    rw [h9, h8, h10]
  · rw [n1] at hx
    obtain ⟨r1, r2⟩ := q4 x hx
    refine ⟨⟨L, inferInstance, C, Δ, r1⟩, fun L' _ C' Δ' h' => ?_⟩
    obtain ⟨t1, t2, t3, t4, t5⟩ := r2 L' _ C' Δ' h'
    refine ⟨t1, t2, t3, t4.trans ?_, t5.trans ?_⟩ <;> rw [forall_mem_image] <;> refine forall₂_congr fun y _ => ?_ <;> rw [hγφ, hφ.le_top_iff]

/-- **The hypotheses of `GX.PhotonCut.cut_every` hold for every light-like geodesic `c`**: `c` bounds a light-like half-plane, and some isometry `γ ≠ 1` fixes `c` pointwise; there is one that
sends every point of the half-plane in its causal past, and one that sends every point in its causal future. -/
theorem exists_cut_data {c : Set (AdSCover 2)} (hc : IsAdsLightlikeGeod c) : ∃ H, IsLightHalfPlane c H ∧ ∀ H, IsLightHalfPlane c H →
    ∃ (g₁ g₂ : kGroup (-1) 2) (γ₁ γ₂ : AdSCover 2 ≃ₜ AdSCover 2), (IsAdsLift g₁ γ₁ ∧ (∀ w ∈ c, γ₁ w = w) ∧ γ₁ ≠ Homeomorph.refl _ ∧ ∀ y ∈ H, adsCoverCausality.le ⊤ (γ₁ y) y) ∧
      IsAdsLift g₂ γ₂ ∧ (∀ w ∈ c, γ₂ w = w) ∧ γ₂ ≠ Homeomorph.refl _ ∧ ∀ y ∈ H, adsCoverCausality.le ⊤ y (γ₂ y) := by
  obtain ⟨g, φ, hφ, rfl⟩ := isAdsLightlikeGeod_iff_exists_lift.1 hc
  refine ⟨_, (isLightHalfPlane_iff hφ).2 (Or.inl rfl), fun H hH => ?_⟩
  obtain ⟨ε, hε, rfl⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ H = φ '' lightHalf ε := by
    rcases (isLightHalfPlane_iff hφ).1 hH with h | h
    exacts [⟨1, Or.inl rfl, h⟩, ⟨-1, Or.inr rfl, h⟩]
  have he : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have h0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have key : ∀ s : ℝ, s ≠ 0 → IsAdsLift (g * adsPhotonGamma s * g⁻¹) ((φ.symm.trans (adsPhotonU s)).trans φ) ∧
      (∀ w ∈ φ '' adsPhotonGeod, ((φ.symm.trans (adsPhotonU s)).trans φ) w = w) ∧ (φ.symm.trans (adsPhotonU s)).trans φ ≠ Homeomorph.refl _ ∧
      ∀ w, ((φ.symm.trans (adsPhotonU s)).trans φ) (φ w) = φ (adsPhotonU s w) := fun s hs => by
    have h1 : ∀ w, ((φ.symm.trans (adsPhotonU s)).trans φ) (φ w) = φ (adsPhotonU s w) := fun w => by simp only [Homeomorph.trans_apply, φ.symm_apply_apply]
    refine ⟨?_, ?_, fun h2 => ?_, h1⟩
    · have := (hφ.symm.trans (isAdsLift_adsPhotonU s)).trans hφ
      convert this using 1
      group
    · rintro _ ⟨w, hw, rfl⟩; rw [h1, adsPhotonU_fix hw]
    · obtain ⟨y, hy⟩ := lightHalf_nonempty hε
      have h3 := h1 y
      rw [h2] at h3
      exact (push_iff hε s hy).2.2.2.2.2 hs (φ.injective h3).symm
  obtain ⟨a1, a2, a3, a4⟩ := key (-ε) (neg_ne_zero.2 h0)
  obtain ⟨b1, b2, b3, b4⟩ := key ε h0
  refine ⟨_, _, _, _, ⟨a1, a2, a3, ?_⟩, b1, b2, b3, ?_⟩ <;> rintro _ ⟨y, hy, rfl⟩
  · rw [a4, hφ.le_top_iff]; exact (push_iff hε _ hy).2.2.2.1.2 (by linarith)
  · rw [b4, hφ.le_top_iff]; exact (push_iff hε _ hy).2.2.2.2.1.2 (by linarith)

end General

/-! ## 9. Instance -/

/-- **Instance: the four cases `ε = ±1`, `s = ±1`.** The point `x = (0, ε e₂)`, over `(√2; 0, 0, ε)`, is on the half `ε`, is space-like to `c̃(0) = p₀`, with `⟨p₀, x⟩ = √2`, and is in the closure of
`I⁺(c̃)`; `γ x` is over `(√2; s ε, s ε, ε)`.

* `ε s = 1`: `x ≤ γ x` and not `γ x ≤ x`; every link of every point of the line is `IsPositive` and not `IsPositiveGlue`.
* `ε s = −1`: `γ x ≤ x` and not `x ≤ γ x`; every link is `IsPositiveGlue` and not `IsPositive`.

In each case the line has a point, at the parameter `2`, with a link; and there is a future time-like curve `Γ` of the glued space from the class of `(−1, ε e₂)`, in the
past of `x`, through the point `K x` of the seam, to the class of the point one unit of `θ` above `γ x`. -/
theorem cut_instance (ε s : ℝ) (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1) :
    let x : AdSCover 2 := AdSCover.mk 0 (ε • eSp 1)
    (x ∈ lightHalf ε ∧ adsCoverMap x = (√2, mink3 0 0 ε) ∧ kPolar (-1) (adsCover (adsPhotonPt 0) : KAmb 2) (adsCover x : KAmb 2) = √2 ∧
      ¬ adsCoverCausality.le ⊤ (adsPhotonPt 0) x ∧ x ∈ closure (adsCoverCausality.Iplus ⊤ adsPhotonGeod)) ∧
    adsCoverMap (adsPhotonU s x) = (√2, mink3 (s * ε) (s * ε) ε) ∧
    (ε * s = 1 → adsCoverCausality.le ⊤ x (adsPhotonU s x) ∧ ¬ adsCoverCausality.le ⊤ (adsPhotonU s x) x) ∧
    (ε * s = -1 → adsCoverCausality.le ⊤ (adsPhotonU s x) x ∧ ¬ adsCoverCausality.le ⊤ x (adsPhotonU s x)) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L) (Δ : C.DevData) (s₀ : ℝ) (h : IsLightCut Δ ε s s₀),
      IsSingularAdSSpacetime h.Space h.str ∧
      (h.glue.cone (singLine L 2) ∈ h.str.sing ∧ h.str.IsSingLinePointVia (h.glue.cone (singLine L 2)) Δ) ∧
      (∀ z ∈ h.glue.line, ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ' : C'.DevData), h.str.IsSingLinePointVia z Δ' →
        (ε * s = 1 → (∃ b, C'.HasType (.lightlike b true 2)) ∧ C'.IsPositive ∧ ¬ C'.IsPositiveGlue) ∧
        (ε * s = -1 → (∃ b, C'.HasType (.lightlike b false 2)) ∧ ¬ C'.IsPositive ∧ C'.IsPositiveGlue)) ∧
      ∃ Γ : ℝ → h.Space, h.str.IsCurve (KLt (-1)) Γ ∧ Γ 0 = h.classMap (AdSCover.mk (-1) (ε • eSp 1)) ∧ Γ (1 / 2) = h.crossMap x ∧
        Γ 1 = h.classMap (AdSCover.mk ((adsPhotonU s x).angle + 1) (adsPhotonU s x).space) := by
  intro x
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hx0 : x.space 0 = 0 := by show (ε • (eSp 1 : EuclideanSpace ℝ (Fin 2))) 0 = 0; simp [eSp]
  have hx1 : x.space 1 = ε := by show (ε • (eSp 1 : EuclideanSpace ℝ (Fin 2))) 1 = ε; simp [eSp]
  have hr : adsRad x.space = √2 := by
    have h1 := adsRad_sq_two x.space
    rw [hx0, hx1, hε2] at h1
    rw [← Real.sqrt_sq (adsRad_pos x.space).le, h1]; norm_num
  have hm : adsCoverMap x = (√2, mink3 0 0 ε) := by
    refine kAmb2_ext ?_ ?_ ?_ ?_
    · show adsRad x.space * Real.cos 0 = √2; rw [hr, Real.cos_zero, mul_one]
    · show adsRad x.space * Real.sin 0 = _; rw [Real.sin_zero, mul_zero]; simp
    · show x.space 0 = _; rw [hx0]; simp
    · show x.space 1 = _; rw [hx1]; simp
  have hx : x ∈ lightHalf ε := by
    refine ⟨?_, by rw [hx1]; nlinarith⟩
    refine (mem_lightPlane_iff x).2 ⟨⟨?_, ?_⟩, ?_⟩
    · show -(π / 2) < (0 : ℝ); linarith [Real.pi_pos]
    · show (0 : ℝ) < π / 2; linarith [Real.pi_pos]
    · rw [hm, hx0]; simp
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨k1, k2, k3, k4, k5⟩ := U_lightHalf s hx
  obtain ⟨-, -, -, p1, p2, -⟩ := push_iff hε s hx
  obtain ⟨m1, -, m2, -⟩ := lightPlane_spacelike hx.1 (by rw [hx1]; rcases hε with rfl | rfl <;> norm_num) (mem_range_self (f := adsPhotonPt) 0)
  refine ⟨⟨hx, hm, by rw [m1, hx1, hε2]; norm_num, m2, (lightPlane_subset_closure hx.1).1⟩, ?_, fun h1 => ?_, fun h1 => ?_, ?_⟩
  · refine kAmb2_ext (by rw [k2, hm]) (by rw [k3, hm, hx1]; simp) ?_ ?_
    · show (adsPhotonU s x).space 0 = _; rw [k4, hx0, hx1]; simp
    · show (adsPhotonU s x).space 1 = _; rw [k5, hx1]; simp
  · rw [p1, p2, h1]; norm_num
  · rw [p1, p2, h1]; norm_num
  obtain ⟨L, i, C, Δ, s₀, h⟩ := exists_isLightCut hε s
  haveI : Nonempty L := C.nonempty
  have hl : h.glue.cone (singLine L 2) ∈ h.glue.line := ⟨_, ⟨2, rfl⟩, rfl⟩
  refine ⟨L, i, inferInstance, C, Δ, s₀, h, h.glue.isSingularKSpacetimeCentred.isSingularKSpacetime, ⟨h.glue.str_sing.symm ▸ hl, h.glue.isSingLinePointVia hl⟩,
    fun z hz L' _ C' Δ' h' => ⟨fun h1 => ?_, fun h1 => ?_⟩, ?_⟩
  · have h0 : 0 < ε * s := by rw [h1]; exact one_pos
    obtain ⟨b, hb⟩ := (h.link_hasType hz h').1 h0
    exact ⟨⟨b, hb⟩, (lightlike_signs.1 hb).1, (lightlike_signs.1 hb).2.1⟩
  · have h0 : ε * s < 0 := by rw [h1]; norm_num
    obtain ⟨b, hb⟩ := (h.link_hasType hz h').2 h0
    exact ⟨⟨b, hb⟩, (lightlike_signs.2 hb).1, (lightlike_signs.2 hb).2.1⟩
  · -- the vertical curves
    have hα : adsSphDist (AdSCover.mk (-1) (ε • eSp 1)) x < x.angle - (AdSCover.mk (-1) (ε • eSp 1) : AdSCover 2).angle := by
      have : adsSphDist (AdSCover.mk (-1) x.space) x = 0 := by rw [adsSphDist_mk_left, adsSphDist_self]
      refine this.trans_lt ?_
      show (0 : ℝ) < 0 - (-1); norm_num
    have hβ : adsSphDist (adsPhotonU s x) (AdSCover.mk ((adsPhotonU s x).angle + 1) (adsPhotonU s x).space) <
        (AdSCover.mk ((adsPhotonU s x).angle + 1) (adsPhotonU s x).space : AdSCover 2).angle - (adsPhotonU s x).angle := by
      rw [adsSphDist_mk_right, adsSphDist_self]
      show (0 : ℝ) < (adsPhotonU s x).angle + 1 - (adsPhotonU s x).angle; linarith
    obtain ⟨-, -, hc⟩ := h.continuation (isCausalCurve_adsFutCurve_klt hα) (by rw [adsFutCurve_one]; exact hx)
    obtain ⟨-, -, hc⟩ := hc _ (isCausalCurve_adsFutCurve_klt hβ) (by rw [adsFutCurve_zero]; exact k1)
    obtain ⟨Γ, g1, g2, g3, g4⟩ := hc (by rw [adsFutCurve_zero, adsFutCurve_one])
    refine ⟨Γ, g1, ?_, by rw [g3, adsFutCurve_one], ?_⟩
    · have := g2 0 ⟨le_rfl, one_pos⟩
      rwa [zero_div, adsFutCurve_zero] at this
    · have := g4 1 ⟨one_pos, le_rfl⟩
      rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, adsFutCurve_one] at this

end PhotonCut

end GX
