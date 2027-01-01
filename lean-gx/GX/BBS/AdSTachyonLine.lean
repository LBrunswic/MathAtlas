import GX.BBS.AdSTachyonSpace
import GX.BBS.AdSBTZLineChart
import GX.BBS.PositiveDeflection
import GX.BBS.PositiveEvery
import GX.BBS.HSApexDegree

/-!
# The cone charts of the tachyon spacetime `𝒯` along its two lines (BBS § 3.7): each line has an open neighbourhood homeomorphic to the suspension `e(𝔢(L))` of a space-like circle `L` of degree 2, the link of the wedge of `W` glued by `B_ζ`; at `c` and at `c₊` alike `L` is positive in the gluing-map convention and not in the literal one

Target `T-bbs-ads-tachyon-line` (`roadmap/roadmap.toml`, kind `research`, no ledger label; route
`papers/bbs/NOTES-3+1.md` N63 § 3; DEC-214, DEC-275 (b), DEC-320 (a), DEC-232, DEC-250 (b)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1194–1237, and l.896–915 for « positive ». No label is marked.
0 `sorry`, standard axioms only.

> Clearly, these singular lines are space-like singularities, isometric to the singularities associated to
> a space-like $(\Gamma_p, \ell(p))$-circle $L$ of degree two. We claim futhermore that $c$ is positive.
> Indeed, the $(\Gamma_p, \ell(p))$-circle $L$ is naturally identified with $\mathcal P$. Our choice of
> indexation implies that the left extremity of $i^+(L)$ is $L_1$. Since the holonomy send $Q_1$ onto $Q_2$,
> the left extremity $L_1$ is a repelling fixed point of the holonomy. Therefore, the singular line
> corresponding to $c$ is positive according to our terminology. (l.1228–1233)
>
> On the other hand, a similar reasoning shows that the space-like singular line $c_+$ is
> \textit{negative}. Indeed, the totally geodesic plane $L_1$ does not correspond anymore to the left
> extremities of the time-like components in the $(\Gamma_p, \ell(p))$-circle associated to $c_+$, but to
> the right extremities. (l.1235–1237)
>
> In other words, the singularity is positive if and only if for every $x$ in $I^+$ we have $gx \geq x$.
> (l.915)

## Main declarations

One construction with a sign `η = ±1` (DEC-214): `η = 1` is the line `c`, `η = −1` the line `c₊`.
`p = (0; 1, 0)` (`GX.SingularHSStructure.isoBasePt`), `Ξ = kStraight (−1)` the cone map at `p₀ = (1; 0)`,
`B_c = HS.boost 1 c`, as in `GX.BBS.AdSBTZLineChart`. `P₁ = P(φ₁)`, `P₂ = γ₀ P₁ = P(φ₁ + ζ)`.

* **Rapidities at `p`.** `GX.adsRapidityDir η φ` is the direction of `η (cosh φ; 0, sinh φ)`. For `θ`
  oriented these directions have lifts `T φ` through `linkCover`, `T` strictly **decreasing** for both `η`
  (**`GX.exists_strictAnti_lift_adsRapidityDir`**), filling an arc whose left extremity is in the plane
  `y₂ = t` and whose right extremity is in the plane `y₂ = −t` (`GX.exists_arc_adsRapidityDir`).
* **The cone at `±p₀`, all directions.** `GX.adsConeLift η u` is the point of `ũAdS₃` over `η Ξ(u)` on the
  sheet of the line (`GX.adsCoverMap_adsConeLift`); it is a homeomorphism from `ℝ^{1,2}` onto the open set
  `GX.adsConeSheet η` (`GX.adsConeHomeo`). The point is in `W` iff `u` is in the wedge
  `GX.adsWedgeVec φ₁ ζ η` (`GX.adsConeLift_mem_W_iff`), in `D̄` iff it is not
  (`GX.adsConeLift_mem_closure_other_iff`).
* **The circles.** `Δ.IsTachyonLine φ₁ ζ η` (`GX.GammaLinkCircle.DevData.IsTachyonLine`): over a period the
  developing map is injective onto the directions other than the `η`-time-like ones of rapidity in
  `]φ₁, φ₁ + ζ[`, and the ends are glued by `B_ζ^{±1}`, the sign following from the end at which the period
  begins. Such data exist (**`GX.exists_isTachyonLine`**).
* **The homeomorphism.** **`GX.GammaLinkCircle.DevData.IsTachyonLine.lineHomeo`**
  `: Susp (BiSusp L) ≃ₜ GX.adsTachyonNhd φ₁ ζ η`, `[[E s, t], r] ↦` the class of the point over
  `η Ξ(r (cos t p + sin t w(s)))` for `s ∈ [0, 1]` (`…lineHomeo_suspPt`). The target is open
  (`GX.isOpen_adsTachyonNhd`), contains the whole line (`GX.adsTachyonLine_subset`) and does not meet the
  other (`GX.disjoint_adsTachyonLine_neg`). The point of abscissa `b` of the singular line goes to
  `[(arccos η, η b e₁)]` (`…lineHomeo_singLine`), the singular line goes onto the line and only it goes there
  (`…lineHomeo_image_singLine`, `…lineHomeo_mem_line_iff`).
* **Off the lines, in the glued `D`** (DEC-320 (a)). Under `GX.adsTachyonSpaceRegularHomeo` a point of
  parameter `0 < s < 1` goes to `ι₁` of the point of `D` over `η Ξ(…)` (**`…lineHomeo_reads_ι₁`**); near a point
  whose parameter is the end of rapidity `φ₁`, on both sides of it, to `ι₂` of the point of the strip
  around `P₁` over `η Ξ(…)` (**`…lineHomeo_reads_ι₂`**). Every regular point has a parameter of one of the
  two kinds (`…exists_param`).
* **The link.** For `θ` oriented, `L` is the link of the wedge `[a, b]` of the directions of rapidity in
  `[φ₁, φ₁ + ζ]`, `a` over rapidity `φ₁ + ζ` and `b` over `φ₁`, removed and glued by `B_ζ`, which sends the
  direction of `b` to that of `a` and fixes no direction of the wedge (**`…exists_isWedgeLink`**). Its lifted
  holonomy is `δ² g`, `g` hyperbolic with fixed points, `g b = a`, `g⁻¹ a = b` (`…exists_factor`).
* **The signs.** **`…signs`**: for every such `Δ`, for `η = 1` and `η = −1`, `L` has type `.spacelike false 2`;
  it is `IsSpacelikePositiveGlue` and `IsPositiveGlue` (convention of record); it is `IsSpacelikeNegative`, not
  `IsSpacelikePositive` and not `IsPositive` (literal convention); the antipodal circle has the same signs.
  **`…exists_holonomy_moves_right`**: at both lines, on the arcs of future and of past time-like directions,
  `g⁻¹` moves every direction away from the left extremity, in the plane `y₂ = t`, towards the right one.
* **The symmetry.** `GX.adsTachyonFlip : 𝒯 ≃ₜ 𝒯`, `[(θ, y)] ↦ [(π − θ, y)]`, covered by
  `(x₀; t, y) ↦ (−x₀; t, y)` (`GX.adsCoverMap_adsTimeFlip`), exchanges `c` and `c₊`
  (`GX.adsTachyonFlip_line`).
* **In one piece**: **`GX.adsTachyon_lineChart`**; the four signs in the names of the paper:
  **`GX.adsTachyon_lines_signs`**. **Instance** (`GX.adsTachyon_lineChart_instance`): `φ₁ = 0`, `ζ = 1`, both
  lines, with a point of the line, a point of `P₁ ∼ P₂` and a point of `D ∖ E`.

## Which « holonomy »

`GX.GammaLinkCircle.IsLiftedDev` reads a developing pair with `D (s + 1) = f (D s)`, `f = δ² g`. The literal
reading of l.915 is on `g` (`GX.GammaLinkCircle.IsPositive`), the convention of record on `g⁻¹`
(`GX.GammaLinkCircle.IsPositiveGlue`, DEC-232). In the oriented order the wedge begins at `a` and ends at `b`:
if `Q₁`, `Q₂` are the first and the second time-like plane met by a loop turning in the sense of `θ`
(l.1203–1205), the direction of `Q₁` is that of `a` and the direction of `Q₂` that of `b`, and « the holonomy
send `Q₁` onto `Q₂` » (l.1232) is true of `g⁻¹`, not of `g`. With the names of the library this `Q₁` contains
`P₂ = P(φ₁ + ζ)` and this `Q₂` contains `P₁ = P(φ₁)`. The author means the second convention
(OQ-179, DEC-388), so both lines are positive.

This is about `c`, directed by `p`. At `c₊` the chart is `−Ξ`, and `−id ∈ G₋₁` (`GX.neg_mem_kGroup`): it preserves the
orientation and the time orientation. The abscissa `b` at the direction `p` goes to the abscissa `−b` of `c₊`
(`…lineHomeo_singLine`), so what is said here of `c₊` is for `c₊` directed against `c`; by the last clause of `…signs` the
signs are the same for the circle read from the other direction, `−p`. Argued, not formalized: for `c₊` directed as
`c` the oriented loop turns the other way, the plane `y₂ = t` carries the right extremities, as l.1235–1237 say of `L₁`,
and the loop meets the directions of `P₁ = P(φ₁)` before those of `P₂ = P(φ₁ + ζ)`, so its holonomy (the gluing map) is
`B_ζ` and no longer `B_{−ζ}`: the two changes cancel.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `𝒯` (l.1220–1223) | ✓ `GX.AdSTachyonSpace φ₁ ζ` (DEC-320 (a)) |
| `c`, `c₊`, `P₁`, `P₂`, `W`, `D` (l.1209–1220) | ⚠ strengthened: at the geodesic of record (DEC-275 (b)), `P₁ = P(φ₁)`, `P₂ = P(φ₁ + ζ)`: SCOPE (b) |
| « a hyperbolic isometry of `ũAdS₃` fixing every point in `c` and `c₊` » (l.1221–1223) | ⚠ strengthened: rapidity `ζ > 0`: SCOPE (c) |
| « isometric to the singularities associated to a space-like circle of degree two » (l.1228–1229) | ⚠ weakened: a homeomorphism, with its reading in the two pieces of the glued `D`: SCOPE (a) |
| degree `2` | ✓ lifted holonomy `δ² g`, `g ≠ 1` with fixed points; type `.spacelike false 2` |
| « positive », « negative » (l.906–915) | ✓ both conventions, side by side |
| the circle `L` | ✓ the signs hold of every circle with data `IsTachyonLine`; existence proved |
| `δ > 0` | ✓ every one, a parameter of the glued `D`, only in the two readings |

## SCOPE (disclosed)

* **(a) Not here**: the singular κ-structure on `𝒯`, that `lineHomeo` is an isomorphism for it, and that the
  points of the lines are singular-line points of it: `GX.BBS.AdSTachyonSingular`
  (`GX.adsTachyonSpaceStructure`, `GX.GammaLinkCircle.DevData.IsTachyonLine.isIso_lineChart`).
  `…lineHomeo_reads_ι₁` and `…lineHomeo_reads_ι₂` are the local statements it needs, `ι₁` and `ι₂` being
  embeddings of structures (`GX.SingularChartStructure.isIsoEmbedding_glue_ι₁`, `…_ι₂`). The signs are those of
  the links of these charts (DEC-320 (a)); every link of a point of the lines, in any local model of that
  structure, has the same type and the same signs (`GX.signs_adsTachyonLine`, `GX.BBS.AdSTachyonSingular`).
* **(b) Normalisation.** Everything is at the geodesic of record.
* **(c)** `ζ < 0` is not stated.
* **(d)** The formula for `lineHomeo` is given for `s` in the period `[0, 1]`; for another `s` one uses
  `E (s + 1) = E s`.
* **(e)** `adsTachyonFlip` is stated as a homeomorphism only.
* **(f)** The planes `Q₁`, `Q₂`, `L₁`, `L₂` of l.1196–1205 are not objects of this file: the paragraph « Which
  holonomy » is a reading. Of the printed sentences on the signs, the one on `c₊` is to be
  corrected (OQ-187, DEC-388).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Complex.continuousAt_arg`,
`IsClosedMap.isQuotientMap`, `IsQuotientMap.restrictPreimage_isOpen`, `tendsto_atTop_ciInf`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSBTZDomain

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The boost `B_c = HS.boost 1 c` as a linear map of `ℝ^{1,2}`. -/
local notation "𝐁" c => ((HS.boost (d := 2) 1 c : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- The direction `p = (0; 1, 0)` of `c` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

/-! ## 1. Rapidities of vectors and of directions at `p` -/

/-- The rapidity `½ log((u_t + u₂)/(u_t − u₂))` of a vector `u ∈ ℝ^{1,2}` (meaningful for `|u₂| < |u_t|`). -/
def adsVecRapidity (u : 𝕄) : ℝ := Real.log ((u.1 + u.2 1) / (u.1 - u.2 1)) / 2

/-- **The `η`-time-like vector of rapidity `φ`** normal to `p`: `η (cosh φ; 0, sinh φ)`, future for
`η = 1`, past for `η = −1`. -/
def adsRapidityVec (η φ : ℝ) : 𝕄 := (η * Real.cosh φ, (η * Real.sinh φ) • eSp 1)

theorem adsRapidityVec_coords (η φ : ℝ) : (adsRapidityVec η φ).1 = η * Real.cosh φ ∧
    (adsRapidityVec η φ).2 0 = 0 ∧ (adsRapidityVec η φ).2 1 = η * Real.sinh φ := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [adsRapidityVec, eSp]

section Rapidity

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

include hη in
theorem adsRapidityVec_timelike (φ : ℝ) :
    |(adsRapidityVec η φ).2 1| < η * (adsRapidityVec η φ).1 := by
  obtain ⟨h0, -, h2⟩ := adsRapidityVec_coords η φ
  have ha : |η| = 1 := by rcases hη with rfl | rfl <;> simp
  rw [h0, h2, ← mul_assoc, adsBTZ_sign_mul_self hη, one_mul, abs_mul, ha, one_mul]
  exact abs_lt.2 ⟨by linarith [Real.cosh_add_sinh φ, Real.exp_pos φ],
    by linarith [Real.cosh_sub_sinh φ, Real.exp_pos (-φ)]⟩

include hη in
/-- **Polar form**: an `η`-time-like `u` is `ρ η (cosh φ, sinh φ)` in the coordinates `(u_t, u₂)`, `ρ > 0`,
`φ` its rapidity. -/
theorem exists_polar_of_timelike {u : 𝕄} (hu : |u.2 1| < η * u.1) :
    ∃ ρ : ℝ, 0 < ρ ∧ u.1 = ρ * (η * Real.cosh (adsVecRapidity u)) ∧
      u.2 1 = ρ * (η * Real.sinh (adsVecRapidity u)) := by
  have hs := adsBTZ_sign_mul_self hη
  have hu' : |η * u.2 1| < η * u.1 := by
    have ha : |η| = 1 := by rcases hη with rfl | rfl <;> simp
    rwa [abs_mul, ha, one_mul]
  rw [abs_lt] at hu'
  set A := η * u.1 + η * u.2 1 with hA
  set B := η * u.1 - η * u.2 1 with hB
  have hA0 : 0 < A := by linarith [hu'.1]
  have hB0 : 0 < B := by linarith [hu'.2]
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hr : adsVecRapidity u = Real.log A / 2 - Real.log B / 2 := by
    rw [adsVecRapidity, ← mul_div_mul_left (u.1 + u.2 1) _ hη0, mul_add, mul_sub, ← hA, ← hB,
      Real.log_div hA0.ne' hB0.ne']
    ring
  have e1 : Real.exp (Real.log A / 2 + Real.log B / 2) * Real.exp (adsVecRapidity u) = A := by
    rw [hr, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hA0]
    congr 1; ring
  have e2 : Real.exp (Real.log A / 2 + Real.log B / 2) * Real.exp (-adsVecRapidity u) = B := by
    rw [hr, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hB0]
    congr 1; ring
  refine ⟨_, Real.exp_pos (Real.log A / 2 + Real.log B / 2), ?_, ?_⟩
  · rw [Real.cosh_eq]
    linear_combination (-(η / 2)) * e1 - (η / 2) * e2 + (-u.1) * hs
  · rw [Real.sinh_eq]
    linear_combination (-(η / 2)) * e1 + (η / 2) * e2 + (-u.2 1) * hs

include hη in
theorem adsVecRapidity_of_polar {u : 𝕄} {ρ φ : ℝ} (hρ : 0 < ρ) (h1 : u.1 = ρ * (η * Real.cosh φ))
    (h2 : u.2 1 = ρ * (η * Real.sinh φ)) : adsVecRapidity u = φ := by
  have hη0 : ρ * η ≠ 0 := mul_ne_zero hρ.ne' (by rcases hη with rfl | rfl <;> norm_num)
  have e1 : u.1 + u.2 1 = ρ * η * Real.exp φ := by rw [h1, h2, ← Real.cosh_add_sinh]; ring
  have e2 : u.1 - u.2 1 = ρ * η * Real.exp (-φ) := by rw [h1, h2, ← Real.cosh_sub_sinh]; ring
  rw [adsVecRapidity, e1, e2, mul_div_mul_left _ _ hη0, ← Real.exp_sub, Real.log_exp]
  ring

include hη in
theorem adsVecRapidity_vec (φ : ℝ) : adsVecRapidity (adsRapidityVec η φ) = φ := by
  obtain ⟨h0, -, h2⟩ := adsRapidityVec_coords η φ
  exact adsVecRapidity_of_polar hη one_pos (by rw [h0, one_mul]) (by rw [h2, one_mul])

/-- `B_c` adds `c` to the rapidity of the vectors `η (cosh φ; 0, sinh φ)`. -/
theorem boost_adsRapidityVec (η c φ : ℝ) :
    (𝐁 c) (adsRapidityVec η φ) = adsRapidityVec η (φ + c) := by
  obtain ⟨h0, h1, h2⟩ := adsRapidityVec_coords η φ
  obtain ⟨g0, g1, g2⟩ := adsRapidityVec_coords η (φ + c)
  obtain ⟨b0, b1, b2⟩ := adsBTZBoost_coords c (adsRapidityVec η φ)
  refine adsBTZ_mink_ext ?_ ?_ ?_
  · rw [b0, g0, h0, h2, Real.cosh_add]; ring
  · rw [b1, g1, h1]
  · rw [b2, g2, h0, h2, Real.sinh_add]; ring

theorem tpMk_ne_zero_of_timelike {u : 𝕄} (hu : |u.2 1| < η * u.1) : tpMk p₁ u ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p₁).1 h
  have h1 : u.1 = 0 := by rw [hc]; show c * (0 : ℝ) = 0; ring
  have := (abs_nonneg _).trans_lt hu
  rw [h1, mul_zero] at this; exact lt_irrefl _ this

/-- Two vectors with one direction at `p` are positive multiples of each other modulo `p`. -/
theorem exists_eq_smul_add_of_dirOf_eq (p : HS 2) {u v : 𝕄} (hu : tpMk p u ≠ 0) (hv : tpMk p v ≠ 0)
    (h : dirOf p u = dirOf p v) : ∃ k c : ℝ, 0 < k ∧ u = k • v + c • (p : 𝕄) := by
  have h1 := congrArg Subtype.val h
  rw [coe_dirOf p hu, coe_dirOf p hv] at h1
  have h2 : tpMk p u = tpMk p ((‖tpMk p u‖ * ‖tpMk p v‖⁻¹) • v) := by
    rw [show tpMk p ((‖tpMk p u‖ * ‖tpMk p v‖⁻¹) • v) = (‖tpMk p u‖ * ‖tpMk p v‖⁻¹) • tpMk p v from
      Submodule.Quotient.mk_smul _ _ _, mul_smul, ← h1, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hu), one_smul]
  obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff p).1 h2
  exact ⟨_, c, mul_pos (norm_pos_iff.2 hu) (inv_pos.2 (norm_pos_iff.2 hv)), hc⟩

/-- **The direction at `p` of the `η`-time-like half-plane of rapidity `φ`**: the ray of
`η (cosh φ; 0, sinh φ)` in `T_p HS²`. -/
def adsRapidityDir (η φ : ℝ) : Link p₁ := dirOf p₁ (adsRapidityVec η φ)

include hη in
theorem dirOf_eq_adsRapidityDir_iff {u : 𝕄} (hu : tpMk p₁ u ≠ 0) (φ : ℝ) :
    dirOf p₁ u = adsRapidityDir η φ ↔ |u.2 1| < η * u.1 ∧ adsVecRapidity u = φ := by
  obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
  obtain ⟨h0, h1, h2⟩ := adsRapidityVec_coords η φ
  have hv := tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ)
  constructor
  · intro h
    obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq p₁ hu hv h
    have e0 : u.1 = k * (η * Real.cosh φ) := by
      rw [e]; show k * (adsRapidityVec η φ).1 + c * (p₁ : 𝕄).1 = _; rw [h0, p0]; ring
    have e2 : u.2 1 = k * (η * Real.sinh φ) := by
      rw [e]; show k * (adsRapidityVec η φ).2 1 + c * (p₁ : 𝕄).2 1 = _; rw [h2, p2]; ring
    refine ⟨?_, adsVecRapidity_of_polar hη hk e0 e2⟩
    have := mul_lt_mul_of_pos_left (adsRapidityVec_timelike hη φ) hk
    rw [h0, h2] at this
    rw [e0, e2, abs_mul, abs_of_pos hk]
    linarith
  · rintro ⟨h, rfl⟩
    obtain ⟨ρ, hρ, e0, e2⟩ := exists_polar_of_timelike hη h
    rw [adsRapidityDir, ← dirOf_smul_of_pos p₁ hv hρ]
    refine dirOf_congr p₁ ((tpMk_eq_tpMk_iff p₁).2 ⟨u.2 0, adsBTZ_mink_ext ?_ ?_ ?_⟩)
    · show u.1 = ρ * (adsRapidityVec η _).1 + u.2 0 * (p₁ : 𝕄).1; rw [h0, p0, ← e0]; ring
    · show u.2 0 = ρ * (adsRapidityVec η _).2 0 + u.2 0 * (p₁ : 𝕄).2 0; rw [h1, p1]; ring
    · show u.2 1 = ρ * (adsRapidityVec η _).2 1 + u.2 0 * (p₁ : 𝕄).2 1; rw [h2, p2, ← e2]; ring

include hη in
theorem adsRapidityDir_injective : Function.Injective (adsRapidityDir η) := fun φ φ' h => by
  have := (dirOf_eq_adsRapidityDir_iff hη (tpMk_ne_zero_of_timelike
    (adsRapidityVec_timelike hη φ)) φ').1 h
  rw [adsVecRapidity_vec hη] at this
  exact this.2

include hη in
theorem adsRapidityDir_ne_neg (φ φ' : ℝ) : adsRapidityDir η φ ≠ -adsRapidityDir η φ' := fun h => by
  have hv := fun φ => tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ)
  have h1 := congrArg (fun σ : Link p₁ => (dsProj p₁ σ).1) h
  have key : ∀ φ, 0 < η * (dsProj p₁ (adsRapidityDir η φ)).1 := fun φ => by
    rw [adsRapidityDir, dsProj_dirOf p₁ (hv φ)]
    show 0 < η * (‖tpMk p₁ (adsRapidityVec η φ)‖⁻¹ * (perpLin p₁ (adsRapidityVec η φ)).1)
    rw [(perpLin_isoBasePt _).1]
    have := mul_pos (inv_pos.2 (norm_pos_iff.2 (hv φ)))
      ((abs_nonneg _).trans_lt (adsRapidityVec_timelike hη φ))
    linarith
  have h2 : (dsProj p₁ (-adsRapidityDir η φ' : Link p₁)).1 = -(dsProj p₁ (adsRapidityDir η φ')).1 := by
    rw [coe_neg_sphere, map_neg]; rfl
  have h3 : (dsProj p₁ (adsRapidityDir η φ)).1 = -(dsProj p₁ (adsRapidityDir η φ')).1 := h1.trans h2
  have := key φ
  rw [h3] at this
  linarith [key φ']

theorem continuous_adsRapidityDir (hη : η = 1 ∨ η = -1) : Continuous (adsRapidityDir η) := by
  refine (continuousOn_dirOf p₁).comp_continuous ?_ fun φ =>
    tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ)
  exact (continuous_const.mul Real.continuous_cosh).prodMk
    ((continuous_const.mul Real.continuous_sinh).smul continuous_const)

/-- `B_c` moves the direction of rapidity `φ` to that of rapidity `φ + c`. -/
theorem boostGammaP_smul_adsRapidityDir (hη : η = 1 ∨ η = -1) (c φ : ℝ) :
    boostGammaP c • adsRapidityDir η φ = adsRapidityDir η (φ + c) := by
  rw [adsRapidityDir, ← dirOf_gammaP p₁ (boostGammaP c)
    (tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ))]
  exact congrArg (dirOf p₁) (boost_adsRapidityVec η c φ)

include hη in
theorem adsRapidityDir_mem (φ : ℝ) :
    adsRapidityDir η φ ∈ dsFutureDirs p₁ ∪ dsPastDirs p₁ := by
  have hv := tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ)
  have h := (isFutureTimelike_dsProj_isoBasePt_iff hη hv).2 (adsRapidityVec_timelike hη φ)
  rcases hη with rfl | rfl
  · rw [one_smul] at h; exact Or.inl h
  · rw [neg_one_smul] at h; exact Or.inr h

include hη in
/-- **The direction of the rapidities on the oriented circle of directions at `p`**: for `θ` oriented,
the directions of rapidity `φ` have lifts `T φ` through `linkCover`, `T` continuous and **strictly
decreasing**, of total variation at most `1`, for `η = 1` and for `η = −1` alike. -/
theorem exists_strictAnti_lift_adsRapidityDir {θ : TpHS p₁ ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p₁ θ) :
    ∃ T : ℝ → ℝ, Continuous T ∧ StrictAnti T ∧ (∀ φ, linkCover p₁ θ (T φ) = adsRapidityDir η φ) ∧
      ∀ φ φ', T φ < T φ' + 1 := by
  obtain ⟨e₀, he₀⟩ := linkCover_surjective p₁ θ (adsRapidityDir η 0)
  obtain ⟨T, ⟨-, hT⟩, -⟩ := (isCoveringMap_linkCover p₁ θ).existsUnique_continuousMap_lifts
    ⟨adsRapidityDir η, continuous_adsRapidityDir hη⟩ 0 e₀ he₀
  have hT : ∀ φ, linkCover p₁ θ (T φ) = adsRapidityDir η φ := fun φ => congrFun hT φ
  have hTc := T.continuous
  have hinj : Function.Injective T := fun φ φ' h =>
    adsRapidityDir_injective hη (by rw [← hT, ← hT, h])
  have hlt : ∀ φ φ', T φ < T φ' + 1 := by
    intro φ φ'
    by_contra hcon
    rw [not_lt] at hcon
    have hc : Continuous fun x => T x - T φ' := hTc.sub continuous_const
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := φ') (b := φ) hc.continuousOn
      (show (1 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc.2 (Or.inl ⟨by simp, by linarith⟩))
    refine adsRapidityDir_ne_neg hη x φ' ?_
    rw [← hT, ← hT, ← linkCover_add_one, show T φ' + 1 = T x by simp only at hx; linarith]
  refine ⟨T, hTc, ?_, hT, hlt⟩
  -- the sense, from `vol3 p v v' > 0`
  have hv : ∀ φ, ∃ k : ℝ, 0 < k ∧ tpMk p₁ (k • adsRapidityVec η φ) =
      ((adsRapidityDir η φ : Link p₁) : TpHS p₁) := fun φ => by
    have h0 := tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη φ)
    refine ⟨‖tpMk p₁ (adsRapidityVec η φ)‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), ?_⟩
    rw [adsRapidityDir, coe_dirOf p₁ h0]; exact Submodule.Quotient.mk_smul _ _ _
  have key : ∀ φ φ', T φ < T φ' → φ' < φ := by
    intro φ φ' h
    obtain ⟨k, hk, e⟩ := hv φ
    obtain ⟨k', hk', e'⟩ := hv φ'
    have hpos := CutGlue.vol3_linkCover_pos hθ h (hlt φ' φ) (e.trans (congrArg _ (hT φ).symm))
      (e'.trans (congrArg _ (hT φ').symm))
    obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
    obtain ⟨h0, h1, h2⟩ := adsRapidityVec_coords η φ
    obtain ⟨g0, g1, g2⟩ := adsRapidityVec_coords η φ'
    rw [vol3_eq, p0, p1, p2] at hpos
    have hpos : 0 < 0 * (_) - 1 * (k * (adsRapidityVec η φ).1 * (k' * (adsRapidityVec η φ').2 1) -
        k * (adsRapidityVec η φ).2 1 * (k' * (adsRapidityVec η φ').1)) + 0 * _ := hpos
    rw [h0, h2, g0, g2] at hpos
    have hs := adsBTZ_sign_mul_self hη
    have h3 : 0 < (k * k') * Real.sinh (φ - φ') := by
      rw [Real.sinh_sub]
      linear_combination hpos + (k * k' * (Real.sinh φ * Real.cosh φ' - Real.cosh φ * Real.sinh φ')) * hs
    have h4 := (mul_pos_iff_of_pos_left (mul_pos hk hk')).1 h3
    linarith [Real.sinh_pos_iff.1 h4]
  intro φ φ' h
  rcases lt_trichotomy (T φ) (T φ') with h1 | h1 | h1
  · exact absurd (key _ _ h1) (not_lt.2 h.le)
  · exact absurd (hinj h1) h.ne
  · exact h1

end Rapidity

/-! ## 2. The cone at `±p₀`, all directions: `u ↦` the point of `ũAdS₃` over `η Ξ(u)` near the line -/

section Cone

variable {η : ℝ} (hη : η = 1 ∨ η = -1)

/-- **The point of `ũAdS₃` over `η Ξ(u)`** on the sheet of the line of `η`, for every `u ∈ ℝ^{1,2}`:
`Ξ = kStraight (−1)`, the angle within `π` of `arccos η` (`0` on `c̃`, `π` on `c̃₊`). On the closed
wedge `GX.adsBTZCone η` it is `GX.adsBTZConePt η` (`GX.adsConeLift_eq_adsBTZConePt`). -/
def adsConeLift (η : ℝ) (u : 𝕄) : AdSCover 2 :=
  AdSCover.mk (Real.arccos η + Complex.arg ⟨(kStraight (-1) u).1, (kStraight (-1) u).2.1⟩)
    (η • (kStraight (-1) u).2.2)

/-- `x₀ + i t` of a point of `X₋₁` with `x₀ > −1` is off the negative real axis. -/
theorem mem_slitPlane_of_mem_kE {q : KAmb 2} (hq : q ∈ kE (-1) 2) :
    (⟨q.1, q.2.1⟩ : ℂ) ∈ Complex.slitPlane := by
  by_cases h : q.2.1 = 0
  · left
    have h1 := (mem_kModel_neg_one_two_iff q).1 hq.1
    rw [h, adsRad_sq] at h1
    have h2 : (1 : ℝ) ≤ q.1 ^ 2 := by nlinarith [sq_nonneg ‖q.2.2‖]
    have h3 := hq.2
    show 0 < q.1
    nlinarith
  · exact Or.inr h

/-- The angle of a point of `ũAdS₃` over `q` with `x₀(q) > −1`. -/
theorem adsRad_mul_cos_arg {q : KAmb 2} (hq : q ∈ kModel (-1) 2) :
    adsRad q.2.2 * Real.cos (Complex.arg ⟨q.1, q.2.1⟩) = q.1 ∧
      adsRad q.2.2 * Real.sin (Complex.arg ⟨q.1, q.2.1⟩) = q.2.1 := by
  have h1 := (mem_kModel_neg_one_two_iff q).1 hq
  have hn : ‖(⟨q.1, q.2.1⟩ : ℂ)‖ = adsRad q.2.2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (adsRad_pos _).le, ← h1, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_mk]
    ring
  rw [← hn]
  exact ⟨Complex.norm_mul_cos_arg _, Complex.norm_mul_sin_arg _⟩

include hη in
theorem cos_sin_arccos_add (α : ℝ) : Real.cos (Real.arccos η + α) = η * Real.cos α ∧
    Real.sin (Real.arccos η + α) = η * Real.sin α := by
  rcases hη with rfl | rfl
  · simp
  · rw [Real.arccos_neg_one, add_comm, Real.cos_add_pi, Real.sin_add_pi]; constructor <;> ring

include hη in
theorem adsRad_sign_smul (y : EuclideanSpace ℝ (Fin 2)) : adsRad (η • y) = adsRad y := by
  rcases hη with rfl | rfl
  · rw [one_smul]
  · rw [neg_one_smul, adsRad_neg]

include hη in
/-- `adsConeLift η u` covers `η Ξ(u)`. -/
theorem adsCoverMap_adsConeLift (u : 𝕄) : adsCoverMap (adsConeLift η u) = η • kStraight (-1) u := by
  obtain ⟨h1, h2⟩ := adsRad_mul_cos_arg (kStraight_mem_kE (-1) u).1
  obtain ⟨c, s⟩ := cos_sin_arccos_add hη
    (Complex.arg ⟨(kStraight (-1) u).1, (kStraight (-1) u).2.1⟩)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show adsRad (η • _) * Real.cos (Real.arccos η + _) = η * _
    rw [adsRad_sign_smul hη, c]; linear_combination η * h1
  · show adsRad (η • _) * Real.sin (Real.arccos η + _) = η * _
    rw [adsRad_sign_smul hη, s]; linear_combination η * h2

/-- **The sheet of the line of `η`**: the points of `ũAdS₃` with `η x₀ > −1` and angle within `π` of
that of the line. -/
def adsConeSheet (η : ℝ) : Set (AdSCover 2) :=
  {w | |w.angle - Real.arccos η| < π ∧ -1 < η * (adsCoverMap w).1}

theorem isOpen_adsConeSheet (η : ℝ) : IsOpen (adsConeSheet η) :=
  (isOpen_lt (continuous_angle.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_adsCoverMap)))

include hη in
theorem adsConeLift_mem (u : 𝕄) : adsConeLift η u ∈ adsConeSheet η := by
  constructor
  · show |Real.arccos η + _ - Real.arccos η| < π
    rw [add_sub_cancel_left]
    exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.1 (mem_slitPlane_of_mem_kE (kStraight_mem_kE (-1) u))).1⟩
  · rw [adsCoverMap_adsConeLift hη]
    show -1 < η * (η * _)
    rw [← mul_assoc, adsBTZ_sign_mul_self hη, one_mul]
    exact (kStraight_mem_kE (-1) u).2

/-- Two points of one sheet with one image in `X₋₁` are equal. -/
theorem adsCoverMap_injOn_sheet (η : ℝ) : InjOn adsCoverMap (adsConeSheet η) := by
  intro w hw w' hw' h
  obtain ⟨hs, n, hn⟩ := adsCover_eq_iff.1 (Subtype.ext h : adsCover w = adsCover w')
  have h1 := abs_lt.1 hw.1
  have h2 := abs_lt.1 hw'.1
  have hπ := Real.pi_pos
  have e1 : (-1 : ℝ) < n := by nlinarith
  have e2 : (n : ℝ) < 1 := by nlinarith
  have h0 : n = 0 := by
    have : (-1 : ℤ) < n := by exact_mod_cast e1
    have : n < (1 : ℤ) := by exact_mod_cast e2
    omega
  rw [h0] at hn
  exact ext_iff'.2 ⟨by rw [hn]; simp, hs⟩

theorem continuous_adsConeLift (η : ℝ) : Continuous (adsConeLift η) := by
  have hk := continuous_kStraight (d := 2) (-1)
  refine continuous_mk.comp (Continuous.prodMk (continuous_const.add ?_)
    (continuous_const.smul hk.snd.snd))
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hz : Continuous fun u : 𝕄 =>
      (⟨(kStraight (-1) u).1, (kStraight (-1) u).2.1⟩ : ℂ) := by
    have : (fun u : 𝕄 => (⟨(kStraight (-1) u).1, (kStraight (-1) u).2.1⟩ : ℂ)) =
        fun u => ((kStraight (-1) u).1 : ℂ) + ((kStraight (-1) u).2.1 : ℂ) * Complex.I :=
      funext fun u => Complex.mk_eq_add_mul_I _ _
    rw [this]
    exact (Complex.continuous_ofReal.comp hk.fst).add
      ((Complex.continuous_ofReal.comp hk.snd.fst).mul continuous_const)
  exact (Complex.continuousAt_arg (mem_slitPlane_of_mem_kE (kStraight_mem_kE (-1) u))).comp
    (f := fun u : 𝕄 => (⟨(kStraight (-1) u).1, (kStraight (-1) u).2.1⟩ : ℂ)) hz.continuousAt

include hη in
theorem sign_smul_mem_kE {w : AdSCover 2} (hw : w ∈ adsConeSheet η) :
    η • adsCoverMap w ∈ kE (-1) 2 := by
  have hs := adsBTZ_sign_mul_self hη
  refine ⟨?_, hw.2⟩
  have h := adsCoverMap_mem w
  simp only [kModel, mem_setOf_eq, kForm, Prod.smul_fst, Prod.smul_snd,
    Causal.Flat.minkQ_smul, smul_eq_mul] at h ⊢
  linear_combination h + ((adsCoverMap w).1 ^ 2 + -1 * Causal.Flat.minkQ (adsCoverMap w).2) * hs

/-- **The cone chart of `ũAdS₃` along the line of `η`**: `u ↦` the point over `η Ξ(u)` is a
homeomorphism from `ℝ^{1,2}` onto the sheet of the line. -/
def adsConeHomeo : 𝕄 ≃ₜ adsConeSheet η where
  toFun u := ⟨adsConeLift η u, adsConeLift_mem hη u⟩
  invFun w := kStraightInv (η • adsCoverMap (w : AdSCover 2))
  left_inv u := by
    show kStraightInv (η • adsCoverMap (adsConeLift η u)) = u
    rw [adsCoverMap_adsConeLift hη, smul_smul, adsBTZ_sign_mul_self hη, one_smul,
      kStraightInv_kStraight]
  right_inv w := by
    refine Subtype.ext (adsCoverMap_injOn_sheet η (adsConeLift_mem hη _) w.2 ?_)
    show adsCoverMap (adsConeLift η _) = _
    rw [adsCoverMap_adsConeLift hη, kStraight_kStraightInv (sign_smul_mem_kE hη w.2), smul_smul,
      adsBTZ_sign_mul_self hη, one_smul]
  continuous_toFun := (continuous_adsConeLift η).subtype_mk _
  continuous_invFun := continuousOn_kStraightInv.comp_continuous
    (continuous_const.smul (continuous_adsCoverMap.comp continuous_subtype_val))
    fun w => (sign_smul_mem_kE hη w.2).2

@[simp] theorem coe_adsConeHomeo (u : 𝕄) : (adsConeHomeo hη u : AdSCover 2) = adsConeLift η u := rfl

include hη in
theorem adsConeLift_injective : Function.Injective (adsConeLift η) := fun _ _ h =>
  (adsConeHomeo hη).injective (Subtype.ext h)

include hη in
/-- The points of `E ∪ c̃ ∪ c̃₊` with `η x₀ > −1` are on the sheet. -/
theorem mem_adsConeSheet_of_mem_hat {w : AdSCover 2} (hw : w ∈ adsBTZHat)
    (h0 : -1 < η * (adsCoverMap w).1) : w ∈ adsConeSheet η := by
  refine ⟨?_, h0⟩
  obtain ⟨a0, aπ⟩ := angle_mem_of_mem_hat hw
  have hr := adsRad_pos w.space
  have hr1 : 1 ≤ adsRad w.space := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖w.space‖])
  have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
  rw [hx] at h0
  have hπ := Real.pi_pos
  rcases hη with rfl | rfl
  · rw [Real.arccos_one, sub_zero, abs_of_nonneg a0]
    refine lt_of_le_of_ne aπ fun h => ?_
    rw [h, Real.cos_pi] at h0; linarith
  · rw [Real.arccos_neg_one]
    refine abs_lt.2 ⟨?_, by linarith⟩
    have : w.angle ≠ 0 := fun h => by rw [h, Real.cos_zero] at h0; linarith
    have := lt_of_le_of_ne a0 this.symm
    linarith

include hη in
/-- **On the closed wedge the two cone maps agree.** -/
theorem adsConeLift_eq_adsBTZConePt {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    adsConeLift η u = adsBTZConePt η u := by
  refine adsCoverMap_injOn_sheet η (adsConeLift_mem hη u)
    (mem_adsConeSheet_of_mem_hat hη (adsBTZConePt_mem_hat hη hu) ?_) ?_
  · rw [adsCoverMap_adsBTZConePt hη hu, ← adsCoverMap_adsConeLift hη]
    exact (adsConeLift_mem hη u).2
  · rw [adsCoverMap_adsBTZConePt hη hu, adsCoverMap_adsConeLift hη]

include hη in
/-- **The point over `η Ξ(u)` is in `E` iff `u` is `η`-time-like in the plane normal to `p`.** -/
theorem adsConeLift_mem_domain_iff (u : 𝕄) :
    adsConeLift η u ∈ adsGeodDomain ↔ |u.2 1| < η * u.1 := by
  constructor
  · intro h
    have h1 := ((mem_adsGeodDomain_iff_time _).1 h).2.2
    rw [coe_adsCover, adsCoverMap_adsConeLift hη] at h1
    have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
    have h1 : |η * (kStrM (-1 * Causal.Flat.minkQ u) * u.2 1)| <
      η * (kStrM (-1 * Causal.Flat.minkQ u) * u.1) := h1
    have ha : |η| = 1 := by rcases hη with rfl | rfl <;> simp
    rw [abs_mul, abs_mul, ha, abs_of_pos hM, one_mul] at h1
    exact lt_of_mul_lt_mul_left (by linarith) hM.le
  · intro h
    rw [adsConeLift_eq_adsBTZConePt hη (Or.inl h)]
    exact adsBTZConePt_mem hη h

include hη in
theorem adsRapidity_adsConeLift {u : 𝕄} (hu : |u.2 1| < η * u.1) :
    adsRapidity (adsConeLift η u) = adsVecRapidity u := by
  rw [adsConeLift_eq_adsBTZConePt hη (Or.inl hu), adsRapidity_adsBTZConePt hη hu, adsVecRapidity]

include hη in
/-- `γ_c` maps the point over `η Ξ(u)` to the point over `η Ξ(B_c u)`, on the closed wedge. -/
theorem adsBTZMap_adsConeLift (c : ℝ) {u : 𝕄} (hu : u ∈ adsBTZCone η) :
    adsBTZMap c (adsConeLift η u) = adsConeLift η ((𝐁 c) u) := by
  rw [adsConeLift_eq_adsBTZConePt hη hu, adsBTZMap_adsBTZConePt hη c hu,
    adsConeLift_eq_adsBTZConePt hη (boost_mem_adsBTZCone hη c hu)]

/-- **The removed wedge of vectors**: `u` is `η`-time-like in the plane normal to `p`, of rapidity in
`]φ₁, φ₁ + ζ[`. -/
def adsWedgeVec (φ₁ ζ η : ℝ) : Set 𝕄 :=
  {u | |u.2 1| < η * u.1 ∧ adsVecRapidity u ∈ Ioo φ₁ (φ₁ + ζ)}

include hη in
/-- The point over `η Ξ(u)` is in `W` iff `u` is in the removed wedge. -/
theorem adsConeLift_mem_W_iff (φ₁ ζ : ℝ) (u : 𝕄) :
    adsConeLift η u ∈ adsBTZW φ₁ ζ ↔ u ∈ adsWedgeVec φ₁ ζ η := by
  show _ ∧ _ ↔ _ ∧ _
  rw [adsConeLift_mem_domain_iff hη]
  exact and_congr_right fun h => by rw [adsRapidity_adsConeLift hη h]

/-- **`D̄ = Wᶜ`.** -/
theorem mem_closure_adsBTZOther_iff (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (w : AdSCover 2) :
    w ∈ closure (adsBTZOther φ₁ ζ) ↔ w ∉ adsBTZW φ₁ ζ := by
  constructor
  · intro h hW
    have hWo : IsOpen (adsBTZW φ₁ ζ) :=
      continuousOn_adsRapidity.isOpen_inter_preimage isOpen_adsGeodDomain isOpen_Ioo
    obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 h _ hWo hW
    rw [adsBTZOther_eq φ₁ hζ] at hv'
    exact hv' (subset_closure hv)
  · intro h
    rw [closure_adsBTZOther_eq φ₁ hζ]
    by_cases hc : w ∈ closure (adsBTZW φ₁ ζ)
    · rcases (mem_closure_adsBTZW_iff φ₁ hζ).1 hc with ⟨hE, h1, h2⟩ | ⟨b, ε, hε, rfl⟩
      · rcases h1.eq_or_lt with h1 | h1
        · exact Or.inl (Or.inl (Or.inr ⟨hE, h1.symm⟩))
        · rcases h2.eq_or_lt with h2 | h2
          · exact Or.inl (Or.inr ⟨hE, h2⟩)
          · exact absurd ⟨hE, h1, h2⟩ h
      · right
        rw [adsConjGeod_adsInstLift_eq_range, adsInstLift_eq_range]
        rcases hε with rfl | rfl
        · exact Or.inl ⟨b, by rw [Real.arccos_one]; rfl⟩
        · exact Or.inr ⟨b, by rw [Real.arccos_neg_one]⟩
    · exact Or.inl (Or.inl (Or.inl (by rw [adsBTZOther_eq φ₁ hζ]; exact hc)))

include hη in
/-- **`D̄` in the cone chart**: the point over `η Ξ(u)` is in `D̄` iff `u` is not in the removed wedge. -/
theorem adsConeLift_mem_closure_other_iff (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (u : 𝕄) :
    adsConeLift η u ∈ closure (adsBTZOther φ₁ ζ) ↔ u ∉ adsWedgeVec φ₁ ζ η := by
  rw [mem_closure_adsBTZOther_iff φ₁ hζ, adsConeLift_mem_W_iff hη]

end Cone

/-! ## 3. The developed vectors of any circle -/

section AnyCircle

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

theorem suspDev_eq (Δ : C.DevData) (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspDev q = ((q.2 : ℝ) * Real.sin q.1.2) • Δ.vlift q.1.1 +
      ((q.2 : ℝ) * Real.cos q.1.2) • (C.pt : 𝕄) := by
  rw [suspDev, arcVec, smul_add, smul_smul, smul_smul, add_comm]

theorem suspDev_nonneg (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) : 0 ≤ (q.2 : ℝ) * Real.sin q.1.2 :=
  mul_nonneg q.2.coe_nonneg (Real.sin_nonneg_of_mem_Icc q.1.2.2)

/-- Off the poles and the vertex, the direction at `p` of the developed vector is `d s`. -/
theorem dirOf_suspDev (Δ : C.DevData) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    tpMk C.pt (Δ.suspDev q) ≠ 0 ∧ dirOf C.pt (Δ.suspDev q) = Δ.d q.1.1 := by
  have h1 : tpMk C.pt (Δ.suspDev q) = tpMk C.pt (((q.2 : ℝ) * Real.sin q.1.2) • Δ.vlift q.1.1) :=
    (tpMk_eq_tpMk_iff C.pt).2 ⟨_, Δ.suspDev_eq q⟩
  have h2 := Δ.tpMk_vlift_ne q.1.1
  refine ⟨?_, ?_⟩
  · rw [h1, show tpMk C.pt (((q.2 : ℝ) * Real.sin q.1.2) • Δ.vlift q.1.1) =
      ((q.2 : ℝ) * Real.sin q.1.2) • tpMk C.pt (Δ.vlift q.1.1) from Submodule.Quotient.mk_smul _ _ _]
    exact smul_ne_zero hq.ne' h2
  · rw [dirOf_congr C.pt h1, dirOf_smul_of_pos C.pt h2 hq, Δ.dirOf_vlift]

/-- On the poles and at the vertex the developed vector is a multiple of `p`. -/
theorem suspDev_of_eq_zero (Δ : C.DevData) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : (q.2 : ℝ) * Real.sin q.1.2 = 0) :
    Δ.suspDev q = ((q.2 : ℝ) * Real.cos q.1.2) • (C.pt : 𝕄) := by
  rw [Δ.suspDev_eq, hq, zero_smul, zero_add]

theorem exists_polar {A : ℝ} (B : ℝ) (hA : 0 ≤ A) : ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0),
    (r : ℝ) * Real.sin t = A ∧ (r : ℝ) * Real.cos t = B :=
  ⟨⟨(Complex.mk B A).arg, Complex.arg_nonneg_iff.2 hA, Complex.arg_le_pi _⟩, ‖Complex.mk B A‖₊,
    Complex.norm_mul_sin_arg _, Complex.norm_mul_cos_arg _⟩

/-- **A vector whose direction at `p` is `d s` is developed at the parameter `s`**; a multiple of `p` is
developed at every parameter. -/
theorem exists_suspDev_eq_of_dirOf (Δ : C.DevData) {u : 𝕄} {s : ℝ}
    (h : tpMk C.pt u ≠ 0 → dirOf C.pt u = Δ.d s) :
    ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0), Δ.suspDev ((s, t), r) = u := by
  obtain ⟨k, c, hk, e⟩ : ∃ k c : ℝ, 0 ≤ k ∧ u = k • Δ.vlift s + c • (C.pt : 𝕄) := by
    by_cases h0 : tpMk C.pt u = 0
    · obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff C.pt).1 h0
      exact ⟨0, c, le_rfl, by rw [zero_smul, zero_add]; exact hc⟩
    · obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq C.pt h0 (Δ.tpMk_vlift_ne s)
        ((h h0).trans (Δ.dirOf_vlift s).symm)
      exact ⟨k, c, hk.le, e⟩
  obtain ⟨t, r, h1, h2⟩ := exists_polar c hk
  exact ⟨t, r, by rw [Δ.suspDev_eq, e]; simp only [h1, h2]⟩

/-- **Injectivity on a set of parameters where the developing map is injective**: equal developed
vectors have the same coordinates in `e(𝔢(L))`. -/
theorem suspPt_eq_of_suspDev_eq_of_injOn (Δ : C.DevData) {S : Set ℝ} (hS : InjOn Δ.d S)
    {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ S) (hq' : q'.1.1 ∈ S)
    (e : Δ.suspDev q = Δ.suspDev q') : Δ.suspPt q = Δ.suspPt q' := by
  have hp0 : (C.pt : 𝕄) ≠ 0 := fun h => by
    have h1 := Δ.tpMk_vlift_ne 0
    have := arcVec_ne_zero C.pt h1 0
    rw [arcVec, h, Real.sin_zero, zero_smul, smul_zero, add_zero] at this
    exact this rfl
  have hA := suspDev_nonneg q
  have hA' := suspDev_nonneg q'
  rw [Δ.suspPt_eq_iff]
  -- both on the axis or both off it
  have hiff : 0 < (q.2 : ℝ) * Real.sin q.1.2 ↔ 0 < (q'.2 : ℝ) * Real.sin q'.1.2 := by
    have key : ∀ q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, Δ.suspDev q = Δ.suspDev q' →
        0 < (q.2 : ℝ) * Real.sin q.1.2 → 0 < (q'.2 : ℝ) * Real.sin q'.1.2 := by
      intro q q' e h
      refine lt_of_le_of_ne (suspDev_nonneg q') fun h0 => ?_
      refine (Δ.dirOf_suspDev h).1 ?_
      rw [e, Δ.suspDev_of_eq_zero h0.symm]
      exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩
    exact ⟨key _ _ e, key _ _ e.symm⟩
  obtain ⟨⟨s, t⟩, r⟩ := q
  obtain ⟨⟨s', t'⟩, r'⟩ := q'
  simp only at hq hq' hA hA' hiff ⊢
  have hsq : ∀ (t : Icc (0 : ℝ) π) (r : ℝ≥0),
      ((r : ℝ) * Real.sin t) ^ 2 + ((r : ℝ) * Real.cos t) ^ 2 = (r : ℝ) ^ 2 := fun t r => by
    linear_combination (r : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (t : ℝ)
  -- the coordinates agree
  obtain ⟨h1, h2, h3⟩ : (r : ℝ) * Real.sin t = r' * Real.sin t' ∧
      (r : ℝ) * Real.cos t = r' * Real.cos t' ∧ (0 < (r : ℝ) * Real.sin t → s = s') := by
    rcases hA.lt_or_eq with h | h
    · have h' := hiff.1 h
      have hs : s = s' := hS hq hq' (by
        have e1 := (Δ.dirOf_suspDev (q := ((s, t), r)) h).2
        have e2 := (Δ.dirOf_suspDev (q := ((s', t'), r')) h').2
        rw [← e] at e2; exact e1.symm.trans e2)
      subst hs
      rw [Δ.suspDev_eq, Δ.suspDev_eq] at e
      simp only at e
      have e3 : ((r : ℝ) * Real.sin t - r' * Real.sin t') • Δ.vlift s =
          ((r' : ℝ) * Real.cos t' - r * Real.cos t) • (C.pt : 𝕄) := by
        rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, e]; abel
      have e4 : (r : ℝ) * Real.sin t - r' * Real.sin t' = 0 := by
        by_contra hne
        refine Δ.tpMk_vlift_ne s ((tpMk_eq_zero_iff C.pt).2
          ⟨((r : ℝ) * Real.sin t - r' * Real.sin t')⁻¹ * ((r' : ℝ) * Real.cos t' - r * Real.cos t), ?_⟩)
        rw [mul_smul, ← e3, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [e4, zero_smul] at e3
      have e5 := (smul_eq_zero.1 e3.symm).resolve_right hp0
      exact ⟨by linarith, by linarith, fun _ => rfl⟩
    · have h' : (r' : ℝ) * Real.sin t' = 0 := by
        rcases hA'.lt_or_eq with h' | h'
        · exact absurd (hiff.2 h') (h ▸ lt_irrefl _)
        · exact h'.symm
      rw [Δ.suspDev_of_eq_zero (q := ((s, t), r)) h.symm,
        Δ.suspDev_of_eq_zero (q := ((s', t'), r')) h'] at e
      exact ⟨by rw [← h, h'], smul_left_injective ℝ hp0 e, fun h0 => absurd h0 (h ▸ lt_irrefl _)⟩
  have hrr : (r : ℝ) = r' := (sq_eq_sq₀ r.coe_nonneg r'.coe_nonneg).1 (by
    rw [← hsq t r, ← hsq t' r', h1, h2])
  have hrr' : r = r' := NNReal.coe_injective hrr
  subst hrr'
  rcases eq_zero_or_pos r with hr | hr
  · exact Or.inl ⟨hr, hr⟩
  · have hr : (0 : ℝ) < r := NNReal.coe_pos.2 hr
    have ht : t = t' := Subtype.ext (Real.injOn_cos t.2 t'.2 (mul_left_cancel₀ hr.ne' h2))
    subst ht
    refine Or.inr ⟨rfl, ?_⟩
    rcases hA.lt_or_eq with h | h
    · exact Or.inl ⟨⟨0, by rw [h3 h]; simp⟩, rfl⟩
    · have h0 : Real.sin t = 0 := (mul_eq_zero.1 h.symm).resolve_left hr.ne'
      rcases t.2.1.eq_or_lt with ht | ht
      · exact Or.inr (Or.inl ⟨ht.symm, ht.symm⟩)
      · rcases t.2.2.eq_or_lt with ht' | ht'
        · exact Or.inr (Or.inr ⟨ht', ht'⟩)
        · exact absurd h0 (Real.sin_pos_of_pos_of_lt_pi ht ht').ne'

end GammaLinkCircle.DevData

end AnyCircle

/-! ## 4. The circles of the two lines, and the homeomorphism -/

/-- The boost `B_c` moves an `η`-time-like vector of rapidity `φ` to one of rapidity `φ + c`. -/
theorem boost_timelike {η : ℝ} (hη : η = 1 ∨ η = -1) (c : ℝ) {u : 𝕄} (hu : |u.2 1| < η * u.1) :
    |((𝐁 c) u).2 1| < η * ((𝐁 c) u).1 ∧ adsVecRapidity ((𝐁 c) u) = adsVecRapidity u + c := by
  obtain ⟨ρ, hρ, e0, e2⟩ := exists_polar_of_timelike hη hu
  obtain ⟨b0, -, b2⟩ := adsBTZBoost_coords c u
  have h0 : ((𝐁 c) u).1 = ρ * (η * Real.cosh (adsVecRapidity u + c)) := by
    rw [b0, Real.cosh_add]; linear_combination Real.cosh c * e0 + Real.sinh c * e2
  have h2 : ((𝐁 c) u).2 1 = ρ * (η * Real.sinh (adsVecRapidity u + c)) := by
    rw [b2, Real.sinh_add]; linear_combination Real.cosh c * e2 + Real.sinh c * e0
  refine ⟨?_, adsVecRapidity_of_polar hη hρ h0 h2⟩
  obtain ⟨v0, -, v2⟩ := adsRapidityVec_coords η (adsVecRapidity u + c)
  have := mul_lt_mul_of_pos_left (adsRapidityVec_timelike hη (adsVecRapidity u + c)) hρ
  rw [v0, v2] at this
  rw [h0, h2, abs_mul, abs_of_pos hρ]; linarith

/-- **The line of `𝒯`**: `c` for `η = 1`, `c₊` for `η = −1`. -/
def adsTachyonLine (φ₁ ζ η : ℝ) : Set (AdSTachyonSpace φ₁ ζ) :=
  if η = 1 then AdSTachyonSpace.pastLine φ₁ ζ else AdSTachyonSpace.futureLine φ₁ ζ

/-- **The neighbourhood of the line of `η` in `𝒯`** covered by the chart: the classes of the points of
`D̄` with `η x₀ > −1` and angle within `π` of that of the line. -/
def adsTachyonNhd (φ₁ ζ η : ℝ) : Set (AdSTachyonSpace φ₁ ζ) :=
  AdSTachyonSpace.mk φ₁ ζ '' {p | (p : AdSCover 2) ∈ adsConeSheet η}

/-- `u ∼ u′` when `u = u′`, or `u` is on the face of rapidity `φ₁` and `u′ = B_ζ u`, or conversely. -/
def adsFaceGlue (φ₁ ζ η : ℝ) (u u' : 𝕄) : Prop :=
  u = u' ∨ ((|u.2 1| < η * u.1 ∧ adsVecRapidity u = φ₁) ∧ u' = (𝐁 ζ) u) ∨
    ((|u'.2 1| < η * u'.1 ∧ adsVecRapidity u' = φ₁) ∧ u = (𝐁 ζ) u')

theorem adsFaceGlue.symm {φ₁ ζ η : ℝ} {u u' : 𝕄} (h : adsFaceGlue φ₁ ζ η u u') :
    adsFaceGlue φ₁ ζ η u' u := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

section Space

variable {η : ℝ} (hη : η = 1 ∨ η = -1) (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

include hη in
theorem adsTachyonGlueRel_mem_sheet_iff {x y : closure (adsBTZOther φ₁ ζ)}
    (h : adsTachyonGlueRel φ₁ ζ x y) :
    (x : AdSCover 2) ∈ adsConeSheet η ↔ (y : AdSCover 2) ∈ adsConeSheet η := by
  have hx : (x : AdSCover 2) ∈ adsGeodDomain := h.1.1
  have hy : (y : AdSCover 2) ∈ adsGeodDomain := h.2 ▸ adsBTZMap_mem ζ hx
  have h0 : (adsCoverMap (y : AdSCover 2)).1 = (adsCoverMap (x : AdSCover 2)).1 := by
    rw [h.2, adsCoverMap_fst_adsBTZMap _ hx]
  exact ⟨fun h' => mem_adsConeSheet_of_mem_hat hη (Or.inl hy) (by rw [h0]; exact h'.2),
    fun h' => mem_adsConeSheet_of_mem_hat hη (Or.inl hx) (by rw [← h0]; exact h'.2)⟩

include hη hζ in
theorem mk_mem_adsTachyonNhd_iff (p : closure (adsBTZOther φ₁ ζ)) :
    AdSTachyonSpace.mk φ₁ ζ p ∈ adsTachyonNhd φ₁ ζ η ↔ (p : AdSCover 2) ∈ adsConeSheet η := by
  constructor
  · rintro ⟨q, hq, h⟩
    rcases (AdSTachyonSpace.mk_eq_mk_iff φ₁ hζ _ _).1 h with rfl | h | h
    · exact hq
    · exact (adsTachyonGlueRel_mem_sheet_iff hη φ₁ h).1 hq
    · exact (adsTachyonGlueRel_mem_sheet_iff hη φ₁ h).2 hq
  · exact fun h => ⟨p, h, rfl⟩

include hη hζ in
theorem isOpen_adsTachyonNhd : IsOpen (adsTachyonNhd φ₁ ζ η) := by
  rw [← (AdSTachyonSpace.isQuotientMap_mk φ₁ ζ).isOpen_preimage]
  have : AdSTachyonSpace.mk φ₁ ζ ⁻¹' adsTachyonNhd φ₁ ζ η = Subtype.val ⁻¹' adsConeSheet η :=
    Set.ext fun p => mk_mem_adsTachyonNhd_iff hη φ₁ hζ p
  rw [this]
  exact (isOpen_adsConeSheet η).preimage continuous_subtype_val

/-- The class in `𝒯` of the point over `η Ξ(u)`, `u` outside the removed wedge. -/
def adsTachyonConeClass {u : 𝕄} (hu : u ∉ adsWedgeVec φ₁ ζ η) : AdSTachyonSpace φ₁ ζ :=
  AdSTachyonSpace.mk φ₁ ζ ⟨adsConeLift η u, (adsConeLift_mem_closure_other_iff hη φ₁ hζ u).2 hu⟩

/-- **The identifications of `𝒯` in the cone chart.** -/
theorem adsTachyonConeClass_eq_iff {u u' : 𝕄} (hu : u ∉ adsWedgeVec φ₁ ζ η)
    (hu' : u' ∉ adsWedgeVec φ₁ ζ η) :
    adsTachyonConeClass hη φ₁ hζ hu = adsTachyonConeClass hη φ₁ hζ hu' ↔
      adsFaceGlue φ₁ ζ η u u' := by
  have key : ∀ u u' : 𝕄, (adsConeLift η u ∈ adsBTZHalfPlane φ₁ ∧
      adsConeLift η u' = adsBTZMap ζ (adsConeLift η u)) ↔
        ((|u.2 1| < η * u.1 ∧ adsVecRapidity u = φ₁) ∧ u' = (𝐁 ζ) u) := by
    intro u u'
    have h1 : adsConeLift η u ∈ adsBTZHalfPlane φ₁ ↔ |u.2 1| < η * u.1 ∧ adsVecRapidity u = φ₁ := by
      show _ ∧ _ ↔ _
      rw [adsConeLift_mem_domain_iff hη]
      exact and_congr_right fun h => by rw [adsRapidity_adsConeLift hη h]
    rw [h1]
    refine and_congr_right fun h => ?_
    rw [adsBTZMap_adsConeLift hη ζ (Or.inl h.1), (adsConeLift_injective hη).eq_iff]
  rw [adsTachyonConeClass, adsTachyonConeClass, AdSTachyonSpace.mk_eq_mk_iff φ₁ hζ, adsFaceGlue,
    Subtype.ext_iff, ← key u u', ← key u' u]
  exact or_congr (adsConeLift_injective hη).eq_iff Iff.rfl

end Space

section Line

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **`Δ` is developing data of a circle of the line `c` (`η = 1`) or `c₊` (`η = −1`) of `𝒯`**: the
circle is at the direction `p` of `c`; over one period `[0, 1]` the developing map is injective and its
image is the set of the directions other than the `η`-time-like ones of rapidity in `]φ₁, φ₁ + ζ[`;
the period begins at the direction of rapidity `φ₁` and the holonomy is `B_ζ`, or it begins at that of
rapidity `φ₁ + ζ` and the holonomy is `B_{−ζ}` (the two parametrisations). Such data exist
(`GX.exists_isTachyonLine`). -/
structure GammaLinkCircle.DevData.IsTachyonLine (Δ : C.DevData) (φ₁ ζ η : ℝ) : Prop where
  sign : η = 1 ∨ η = -1
  pt_eq : C.pt = p₁
  injOn : InjOn Δ.d (Icc 0 1)
  image : Δ.d '' Icc 0 1 =
    {σ | ∀ φ ∈ Ioo φ₁ (φ₁ + ζ), σ ≠ dirOf C.pt (adsRapidityVec η φ)}
  ends : (Δ.d 0 = dirOf C.pt (adsRapidityVec η φ₁) ∧
      ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 ζ) ∨
    (Δ.d 0 = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧
      ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 (-ζ))

/-- `GX.dirOf_eq_adsRapidityDir_iff` at `C.pt = p`. -/
theorem dirOf_eq_dirOf_rapidityVec_iff {p : HS 2} (hp : p = p₁) {η : ℝ} (hη : η = 1 ∨ η = -1)
    {u : 𝕄} (hu : tpMk p u ≠ 0) (φ : ℝ) :
    dirOf p u = dirOf p (adsRapidityVec η φ) ↔ |u.2 1| < η * u.1 ∧ adsVecRapidity u = φ := by
  subst hp; exact dirOf_eq_adsRapidityDir_iff hη hu φ

theorem boost_smul_pt {p : HS 2} (hp : p = p₁) (c x : ℝ) :
    (𝐁 c) (x • (p : 𝕄)) = x • (p : 𝕄) := by
  subst hp; rw [map_smul, adsBTZBoost_isoBasePt]

namespace GammaLinkCircle.DevData.IsTachyonLine

variable {Δ : C.DevData} {φ₁ ζ η : ℝ}

/-- `d s` is the direction of rapidity `φ` iff the developed lift `w(s)` is `η`-time-like of rapidity
`φ`. -/
theorem d_eq_iff (h : Δ.IsTachyonLine φ₁ ζ η) (s φ : ℝ) :
    Δ.d s = dirOf C.pt (adsRapidityVec η φ) ↔
      |(Δ.vlift s).2 1| < η * (Δ.vlift s).1 ∧ adsVecRapidity (Δ.vlift s) = φ := by
  rw [← Δ.dirOf_vlift s]
  exact dirOf_eq_dirOf_rapidityVec_iff h.pt_eq h.sign (Δ.tpMk_vlift_ne s) φ

/-- The multiples of `p` are not time-like. -/
theorem not_timelike_smul_pt (h : Δ.IsTachyonLine φ₁ ζ η) (x : ℝ) :
    ¬ |(x • (C.pt : 𝕄)).2 1| < η * (x • (C.pt : 𝕄)).1 := by
  obtain ⟨p0, -, -⟩ := adsBTZ_isoBasePt_coords
  rw [h.pt_eq]
  intro h1
  have h2 := (abs_nonneg _).trans_lt h1
  rw [show (x • (p₁ : 𝕄)).1 = x * (p₁ : 𝕄).1 from rfl, p0, mul_zero, mul_zero] at h2
  exact lt_irrefl _ h2

/-- A time-like developed vector is off the poles and the vertex, and its rapidity is read on `d s`. -/
theorem of_timelike (h : Δ.IsTachyonLine φ₁ ζ η) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : |(Δ.suspDev q).2 1| < η * (Δ.suspDev q).1) : 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
      Δ.d q.1.1 = dirOf C.pt (adsRapidityVec η (adsVecRapidity (Δ.suspDev q))) := by
  have h1 : 0 < (q.2 : ℝ) * Real.sin q.1.2 := by
    refine lt_of_le_of_ne (suspDev_nonneg q) fun h0 => ?_
    rw [Δ.suspDev_of_eq_zero h0.symm] at hq
    exact h.not_timelike_smul_pt _ hq
  obtain ⟨h2, h3⟩ := Δ.dirOf_suspDev h1
  exact ⟨h1, h3 ▸ (dirOf_eq_dirOf_rapidityVec_iff h.pt_eq h.sign h2 _).2 ⟨hq, rfl⟩⟩

/-- Over a period the developed vectors are outside the removed wedge. -/
theorem suspDev_notMem (h : Δ.IsTachyonLine φ₁ ζ η) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : q.1.1 ∈ Icc (0 : ℝ) 1) : Δ.suspDev q ∉ adsWedgeVec φ₁ ζ η := by
  rintro ⟨h1, h2⟩
  have h3 := (h.image.subset (mem_image_of_mem Δ.d hq)) _ h2
  exact h3 (h.of_timelike h1).2

/-- Every vector outside the removed wedge is developed over a period. -/
theorem exists_suspDev_eq (h : Δ.IsTachyonLine φ₁ ζ η) {u : 𝕄} (hu : u ∉ adsWedgeVec φ₁ ζ η) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0), Δ.suspDev ((s, t), r) = u := by
  by_cases h0 : tpMk C.pt u = 0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, Δ.exists_suspDev_eq_of_dirOf fun h1 => absurd h0 h1⟩
  · obtain ⟨s, hs, e⟩ := h.image.symm.subset (show dirOf C.pt u ∈ _ from fun φ hφ e => by
      obtain ⟨h1, h2⟩ := (dirOf_eq_dirOf_rapidityVec_iff h.pt_eq h.sign h0 φ).1 e
      exact hu ⟨h1, h2 ▸ hφ⟩)
    exact ⟨s, hs, Δ.exists_suspDev_eq_of_dirOf fun _ => e.symm⟩

/-- **The deck translation is the boost**: `B_ζ` or `B_{−ζ}`, by the end at which the period begins;
the other end follows. -/
theorem ends_cases (h : Δ.IsTachyonLine φ₁ ζ η) :
    (Δ.d 0 = dirOf C.pt (adsRapidityVec η φ₁) ∧ Δ.d 1 = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧
      ∀ s t r, Δ.suspDev ((s + 1, t), r) = (𝐁 ζ) (Δ.suspDev ((s, t), r))) ∨
    (Δ.d 0 = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧ Δ.d 1 = dirOf C.pt (adsRapidityVec η φ₁) ∧
      ∀ s t r, Δ.suspDev ((s + 1, t), r) = (𝐁 (-ζ)) (Δ.suspDev ((s, t), r))) := by
  have key : ∀ c : ℝ, ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 c →
      (∀ φ, Δ.d 0 = dirOf C.pt (adsRapidityVec η φ) →
        Δ.d 1 = dirOf C.pt (adsRapidityVec η (φ + c))) ∧
      ∀ s t r, Δ.suspDev ((s + 1, t), r) = (𝐁 c) (Δ.suspDev ((s, t), r)) := by
    intro c hc
    have hv : ∀ s, Δ.vlift (s + 1) = (𝐁 c) (Δ.vlift s) := fun s => by rw [Δ.vlift_add_one, hc]
    refine ⟨fun φ h0 => ?_, fun s t r => ?_⟩
    · obtain ⟨h1, h2⟩ := (h.d_eq_iff 0 φ).1 h0
      obtain ⟨h3, h4⟩ := boost_timelike h.sign c h1
      refine (h.d_eq_iff 1 _).2 ?_
      rw [show (1 : ℝ) = 0 + 1 by ring, hv]
      exact ⟨h3, by rw [h4, h2]⟩
    · rw [Δ.suspDev_eq, Δ.suspDev_eq, map_add, map_smul, boost_smul_pt h.pt_eq, hv]
  rcases h.ends with ⟨h0, hc⟩ | ⟨h0, hc⟩
  · exact Or.inl ⟨h0, (key _ hc).1 _ h0, (key _ hc).2⟩
  · refine Or.inr ⟨h0, ?_, (key _ hc).2⟩
    have := (key _ hc).1 _ h0
    rwa [add_neg_cancel_right] at this

variable (Δ) in
theorem _root_.GX.GammaLinkCircle.DevData.suspPt_add_int (n : ℤ) (s : ℝ) (t : Icc (0 : ℝ) π) (r : ℝ≥0) :
    Δ.suspPt ((s + n, t), r) = Δ.suspPt ((s, t), r) := by
  unfold suspPt; simp only; rw [Δ.periodic.add_int]

theorem zero_mem_period : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
theorem one_mem_period : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- The two ends of the period are glued as the faces of `𝒯`. -/
theorem faceGlue_ends (h : Δ.IsTachyonLine φ₁ ζ η) (t : Icc (0 : ℝ) π) (r : ℝ≥0) :
    adsFaceGlue φ₁ ζ η (Δ.suspDev ((0, t), r)) (Δ.suspDev ((1, t), r)) := by
  have h01 : (1 : ℝ) = 0 + 1 := by ring
  rcases (suspDev_nonneg (((0 : ℝ), t), r)).lt_or_eq with hpos | h0
  · have hread : ∀ (s φ : ℝ), Δ.d s = dirOf C.pt (adsRapidityVec η φ) →
        |(Δ.suspDev ((s, t), r)).2 1| < η * (Δ.suspDev ((s, t), r)).1 ∧
          adsVecRapidity (Δ.suspDev ((s, t), r)) = φ := fun s φ hd => by
      obtain ⟨h2, h3⟩ := Δ.dirOf_suspDev (q := ((s, t), r)) hpos
      exact (dirOf_eq_dirOf_rapidityVec_iff h.pt_eq h.sign h2 φ).1 (h3.trans hd)
    rcases h.ends_cases with ⟨h0, -, hB⟩ | ⟨-, h1, hB⟩
    · exact Or.inr (Or.inl ⟨hread 0 _ h0, by conv_lhs => rw [h01, hB]⟩)
    · refine Or.inr (Or.inr ⟨hread 1 _ h1, ?_⟩)
      conv_rhs => rw [h01, hB, ← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]
  · left
    rw [Δ.suspDev_of_eq_zero (q := (((0 : ℝ), t), r)) h0.symm,
      Δ.suspDev_of_eq_zero (q := (((1 : ℝ), t), r)) h0.symm]

/-- **The fibres over a period**: two points of the period have the same coordinates in `e(𝔢(L))` iff
their developed vectors are identified in `𝒯`. -/
theorem suspPt_eq_iff_faceGlue (h : Δ.IsTachyonLine φ₁ ζ η) {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : q.1.1 ∈ Icc (0 : ℝ) 1) (hq' : q'.1.1 ∈ Icc (0 : ℝ) 1) :
    Δ.suspPt q = Δ.suspPt q' ↔ adsFaceGlue φ₁ ζ η (Δ.suspDev q) (Δ.suspDev q') := by
  constructor
  · intro e
    rcases (Δ.suspPt_eq_iff _ _).1 e with ⟨h1, h2⟩ | ⟨h1, ⟨⟨n, hn⟩, h2⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩⟩
    · left; rw [suspDev, suspDev, h1, h2]; simp
    · obtain ⟨⟨s, t⟩, r⟩ := q
      obtain ⟨⟨s', t'⟩, r'⟩ := q'
      simp only at h1 h2 hn hq hq'
      subst h1 h2
      have e1 : (-2 : ℝ) < n := by linarith [hq.2, hq'.1]
      have e2 : (n : ℝ) < 2 := by linarith [hq.1, hq'.2]
      have e1 : (-2 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (2 : ℤ) := by exact_mod_cast e2
      obtain rfl | rfl | rfl : n = -1 ∨ n = 0 ∨ n = 1 := by omega
      · have hs : s = 1 := by push_cast at hn; linarith [hq.2, hq'.1]
        have hs' : s' = 0 := by push_cast at hn; linarith [hq.2, hq'.1]
        rw [hs, hs']; exact (h.faceGlue_ends t r).symm
      · left; rw [hn]; simp
      · have hs : s = 0 := by push_cast at hn; linarith [hq.1, hq'.2]
        have hs' : s' = 1 := by push_cast at hn; linarith [hq.1, hq'.2]
        rw [hs, hs']; exact h.faceGlue_ends t r
    · left; rw [suspDev, suspDev, arcVec, arcVec, h1, h2, h3]; simp
    · left; rw [suspDev, suspDev, arcVec, arcVec, h1, h2, h3]; simp
  · have key : ∀ q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Icc (0 : ℝ) 1 →
        q'.1.1 ∈ Icc (0 : ℝ) 1 → (|(Δ.suspDev q).2 1| < η * (Δ.suspDev q).1 ∧
          adsVecRapidity (Δ.suspDev q) = φ₁) → Δ.suspDev q' = (𝐁 ζ) (Δ.suspDev q) →
            Δ.suspPt q = Δ.suspPt q' := by
      rintro ⟨⟨s, t⟩, r⟩ ⟨⟨s', t'⟩, r'⟩ hs hs' ⟨h1, h2⟩ e
      simp only at hs hs'
      have d1 := (h.of_timelike h1).2
      obtain ⟨g1, g2⟩ := boost_timelike h.sign ζ h1
      rw [← e] at g1 g2
      have d2 := (h.of_timelike g1).2
      rw [g2] at d2
      rw [h2] at d1 d2
      simp only at d1 d2
      rcases h.ends_cases with ⟨h0, h1', hB⟩ | ⟨h0, h1', hB⟩
      · obtain rfl : s = 0 := h.injOn hs zero_mem_period (d1.trans h0.symm)
        obtain rfl : s' = 1 := h.injOn hs' one_mem_period (d2.trans h1'.symm)
        have e3 := Δ.suspPt_add_int 1 0 t r
        rw [show (0 : ℝ) + (1 : ℤ) = 1 by simp] at e3
        rw [← e3]
        refine Δ.suspPt_eq_of_suspDev_eq_of_injOn h.injOn one_mem_period one_mem_period ?_
        rw [e, ← hB, zero_add]
      · obtain rfl : s = 1 := h.injOn hs one_mem_period (d1.trans h1'.symm)
        obtain rfl : s' = 0 := h.injOn hs' zero_mem_period (d2.trans h0.symm)
        have e3 := Δ.suspPt_add_int 1 0 t' r'
        rw [show (0 : ℝ) + (1 : ℤ) = 1 by simp] at e3
        rw [← e3]
        refine Δ.suspPt_eq_of_suspDev_eq_of_injOn h.injOn one_mem_period one_mem_period ?_
        have e4 := hB 0 t' r'
        rw [zero_add, e, ← adsBTZBoost_add, neg_add_cancel, adsBTZBoost_zero] at e4
        exact e4.symm
    rintro (e | ⟨h1, e⟩ | ⟨h1, e⟩)
    · exact Δ.suspPt_eq_of_suspDev_eq_of_injOn h.injOn hq hq' e
    · exact key _ _ hq hq' h1 e
    · exact (key _ _ hq' hq h1 e).symm

variable (hζ : 0 < ζ)

/-- The map of one period to the points of `D̄` on the sheet of the line:
`((s, t), r) ↦` the point over `η Ξ(r (cos t p + sin t w(s)))`. -/
def toClosure (h : Δ.IsTachyonLine φ₁ ζ η) (q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) :
    (AdSTachyonSpace.mk φ₁ ζ ⁻¹' adsTachyonNhd φ₁ ζ η) :=
  ⟨⟨adsConeLift η (Δ.suspDev (periodIncl 0 q)),
    (adsConeLift_mem_closure_other_iff h.sign φ₁ hζ _).2 (h.suspDev_notMem
      ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩)⟩,
    (mk_mem_adsTachyonNhd_iff h.sign φ₁ hζ _).2 (adsConeLift_mem h.sign _)⟩

/-- **One period is a quotient map onto the points of `D̄` on the sheet.** -/
theorem isQuotientMap_toClosure (h : Δ.IsTachyonLine φ₁ ζ η) : IsQuotientMap (h.toClosure hζ) := by
  have hp := Δ.isProperMap_suspDev_period 0
  have hc : Continuous (h.toClosure hζ) :=
    (((continuous_adsConeLift η).comp hp.continuous).subtype_mk _).subtype_mk _
  -- the inclusion of the target in the sheet
  let j : (AdSTachyonSpace.mk φ₁ ζ ⁻¹' adsTachyonNhd φ₁ ζ η) → adsConeSheet η := fun w =>
    ⟨((w : closure (adsBTZOther φ₁ ζ)) : AdSCover 2),
      (mk_mem_adsTachyonNhd_iff h.sign φ₁ hζ _).1 w.2⟩
  have hjc : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun w w' e =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : adsConeSheet η → AdSCover 2) e))
  have hcl : IsClosedMap (j ∘ h.toClosure hζ) := by
    have : j ∘ h.toClosure hζ = adsConeHomeo h.sign ∘ (Δ.suspDev ∘ periodIncl 0) := rfl
    rw [this]
    exact (adsConeHomeo h.sign).isClosedMap.comp hp.isClosedMap
  refine IsClosedMap.isQuotientMap (fun A hA => ?_) hc ?_
  · have : h.toClosure hζ '' A = j ⁻¹' ((j ∘ h.toClosure hζ) '' A) := by
      rw [image_comp, preimage_image_eq _ hji]
    rw [this]
    exact (hcl A hA).preimage hjc
  · intro w
    set u := (adsConeHomeo h.sign).symm (j w) with hu
    have hw : adsConeLift η u = ((w : closure (adsBTZOther φ₁ ζ)) : AdSCover 2) :=
      congrArg Subtype.val ((adsConeHomeo h.sign).apply_symm_apply (j w))
    have hu' : u ∉ adsWedgeVec φ₁ ζ η := by
      rw [← adsConeLift_mem_closure_other_iff h.sign φ₁ hζ, hw]; exact w.1.2
    obtain ⟨s, hs, t, r, e⟩ := h.exists_suspDev_eq hu'
    refine ⟨((⟨s, by rwa [zero_add]⟩, t), r), Subtype.ext (Subtype.ext ?_)⟩
    show adsConeLift η (Δ.suspDev ((s, t), r)) = _
    rw [e, hw]

theorem isQuotientMap_toSpace (h : Δ.IsTachyonLine φ₁ ζ η) :
    IsQuotientMap ((adsTachyonNhd φ₁ ζ η).restrictPreimage (AdSTachyonSpace.mk φ₁ ζ) ∘
      h.toClosure hζ) :=
  ((AdSTachyonSpace.isQuotientMap_mk φ₁ ζ).restrictPreimage_isOpen
    (isOpen_adsTachyonNhd h.sign φ₁ hζ)).comp (h.isQuotientMap_toClosure hζ)

theorem toSpace_eq_iff (h : Δ.IsTachyonLine φ₁ ζ η)
    (q q' : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0) :
    Δ.suspPt (periodIncl 0 q) = Δ.suspPt (periodIncl 0 q') ↔
      ((adsTachyonNhd φ₁ ζ η).restrictPreimage (AdSTachyonSpace.mk φ₁ ζ) ∘ h.toClosure hζ) q =
        ((adsTachyonNhd φ₁ ζ η).restrictPreimage (AdSTachyonSpace.mk φ₁ ζ) ∘ h.toClosure hζ) q' := by
  have hm : ∀ q : (Icc (0 : ℝ) (0 + 1) × Icc (0 : ℝ) π) × ℝ≥0,
      (periodIncl 0 q).1.1 ∈ Icc (0 : ℝ) 1 := fun q =>
    ⟨q.1.1.2.1, q.1.1.2.2.trans_eq (zero_add 1)⟩
  rw [h.suspPt_eq_iff_faceGlue (hm q) (hm q'), Subtype.ext_iff,
    ← adsTachyonConeClass_eq_iff h.sign φ₁ hζ (h.suspDev_notMem (hm q)) (h.suspDev_notMem (hm q'))]
  exact Iff.rfl

/-- **The cone chart of `𝒯` along the line `c` (`η = 1`) or `c₊` (`η = −1`)**: `e(𝔢(L))` is homeomorphic
to the open neighbourhood `GX.adsTachyonNhd φ₁ ζ η` of the line, `[[E s, t], r] ↦` the class of the point
over `η Ξ(r (cos t p + sin t w(s)))` for `s` in the period `[0, 1]`. -/
def lineHomeo (h : Δ.IsTachyonLine φ₁ ζ η) : Susp (BiSusp L) ≃ₜ adsTachyonNhd φ₁ ζ η :=
  Δ.periodHomeo 0 (h.isQuotientMap_toSpace hζ) (h.toSpace_eq_iff hζ)

/-- **The formula**, for `s` in the period `[0, 1]`. -/
theorem lineHomeo_suspPt (h : Δ.IsTachyonLine φ₁ ζ η) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : q.1.1 ∈ Icc (0 : ℝ) 1) :
    (h.lineHomeo hζ (Δ.suspPt q) : AdSTachyonSpace φ₁ ζ) =
      adsTachyonConeClass h.sign φ₁ hζ (h.suspDev_notMem hq) :=
  congrArg Subtype.val (Δ.periodHomeo_suspPt 0 (h.isQuotientMap_toSpace hζ) (h.toSpace_eq_iff hζ)
    ((⟨q.1.1, by rwa [zero_add]⟩, q.1.2), q.2))

end GammaLinkCircle.DevData.IsTachyonLine

end Line

/-! ## 5. The lines, and the reading off the lines in the structure of the glued `D` -/

section Reading

variable {η : ℝ} (hη : η = 1 ∨ η = -1) (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

include hη hζ in
theorem adsTachyonEdge_mem (b : ℝ) :
    (AdSCover.mk (Real.arccos η) (b • eSp 0) : AdSCover 2) ∈ closure (adsBTZOther φ₁ ζ) :=
  (mem_closure_adsBTZOther_iff φ₁ hζ _).2 fun h => adsBTZEdge_notMem b hη h.1

/-- **The point of abscissa `b` of the line of `η` in `𝒯`**: `[(arccos η, b e₁)]`. -/
def adsTachyonLinePt (b : ℝ) : AdSTachyonSpace φ₁ ζ :=
  AdSTachyonSpace.mk φ₁ ζ ⟨_, adsTachyonEdge_mem hη φ₁ hζ b⟩

/-- The two parametrisations are those of `GX.BBS.AdSTachyonSpace`. -/
theorem adsTachyonLinePt_eq (b : ℝ) :
    adsTachyonLinePt (Or.inl rfl) φ₁ hζ b = AdSTachyonSpace.pastPt φ₁ hζ b ∧
      adsTachyonLinePt (Or.inr rfl) φ₁ hζ b = AdSTachyonSpace.futurePt φ₁ hζ b := by
  constructor
  · refine congrArg (AdSTachyonSpace.mk φ₁ ζ) (Subtype.ext ?_)
    show AdSCover.mk (Real.arccos 1) _ = AdSCover.mk 0 _
    rw [Real.arccos_one]
  · refine congrArg (AdSTachyonSpace.mk φ₁ ζ) (Subtype.ext ?_)
    show AdSCover.mk (Real.arccos (-1)) _ = AdSCover.mk π _
    rw [Real.arccos_neg_one]

theorem range_adsTachyonLinePt : range (adsTachyonLinePt hη φ₁ hζ) = adsTachyonLine φ₁ ζ η := by
  rcases hη with rfl | rfl
  · rw [adsTachyonLine, if_pos rfl, ← AdSTachyonSpace.range_pastPt φ₁ hζ]
    exact congrArg range (funext fun b => (adsTachyonLinePt_eq φ₁ hζ b).1)
  · rw [adsTachyonLine, if_neg (by norm_num), ← AdSTachyonSpace.range_futurePt φ₁ hζ]
    exact congrArg range (funext fun b => (adsTachyonLinePt_eq φ₁ hζ b).2)

include hη in
/-- The point over `η Ξ(b p)` is the point of abscissa `η b` of the line of `η` of `ũAdS₃`. -/
theorem adsConeLift_smul_pt (b : ℝ) : adsConeLift η (b • (p₁ : 𝕄)) =
    AdSCover.mk (Real.arccos η) ((η * b) • eSp 0) := by
  obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
  have h0 : (b • (p₁ : 𝕄)).1 = 0 := by show b * (p₁ : 𝕄).1 = 0; rw [p0, mul_zero]
  have h1 : (b • (p₁ : 𝕄)).2 0 = b := by show b * (p₁ : 𝕄).2 0 = b; rw [p1, mul_one]
  have h2 : (b • (p₁ : 𝕄)).2 1 = 0 := by show b * (p₁ : 𝕄).2 1 = 0; rw [p2, mul_zero]
  rw [adsConeLift_eq_adsBTZConePt hη (Or.inr ⟨h0, h2⟩), adsBTZConePt_line hη h0 h2, h1]

include hη in
/-- The other line does not meet the sheet of the line of `η`. -/
theorem adsEdge_neg_notMem_sheet (b : ℝ) :
    (AdSCover.mk (Real.arccos (-η)) (b • eSp 0) : AdSCover 2) ∉ adsConeSheet η := by
  intro h
  have h1 : |Real.arccos (-η) - Real.arccos η| < π := h.1
  rcases hη with rfl | rfl
  · rw [Real.arccos_neg_one, Real.arccos_one, sub_zero, abs_of_pos Real.pi_pos] at h1
    exact lt_irrefl _ h1
  · rw [neg_neg, Real.arccos_neg_one, Real.arccos_one, zero_sub, abs_neg,
      abs_of_pos Real.pi_pos] at h1
    exact lt_irrefl _ h1

include hη in
/-- The point over `η Ξ(u)` is on one of the lines of `ũAdS₃` iff `u` is a multiple of `p`. -/
theorem adsConeLift_mem_lines_iff (u : 𝕄) :
    adsConeLift η u ∈ adsInstLift ∪ adsConjGeod adsInstLift ↔ tpMk p₁ u = 0 := by
  have hl : ∀ w : AdSCover 2, w ∈ adsInstLift ∪ adsConjGeod adsInstLift ↔
      ∃ b : ℝ, w = AdSCover.mk (Real.arccos η) (b • eSp 0) ∨
        w = AdSCover.mk (Real.arccos (-η)) (b • eSp 0) := by
    intro w
    rw [adsConjGeod_adsInstLift_eq_range, adsInstLift_eq_range]
    have e : ∀ b : ℝ, adsGeodPt b = AdSCover.mk 0 (b • eSp 0) := fun _ => rfl
    constructor
    · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩) <;> refine ⟨b, ?_⟩ <;> rcases hη with rfl | rfl <;> simp [e]
    · rintro ⟨b, h⟩
      rcases hη with rfl | rfl <;> simp only [neg_neg, Real.arccos_one, Real.arccos_neg_one] at h
      · exact h.imp (fun h => ⟨b, h.symm⟩) (fun h => ⟨b, h.symm⟩)
      · exact h.symm.imp (fun h => ⟨b, h.symm⟩) (fun h => ⟨b, h.symm⟩)
  rw [hl, tpMk_eq_zero_iff]
  constructor
  · rintro ⟨b, h | h⟩
    · refine ⟨η * b, adsConeLift_injective hη ?_⟩
      rw [adsConeLift_smul_pt hη, h, ← mul_assoc, adsBTZ_sign_mul_self hη, one_mul]
    · exact absurd (h ▸ adsConeLift_mem hη u) (adsEdge_neg_notMem_sheet hη b)
  · rintro ⟨b, rfl⟩
    exact ⟨η * b, Or.inl (adsConeLift_smul_pt hη b)⟩

include hη hζ in
/-- The chart covers the whole line of `η`. -/
theorem adsTachyonLine_subset : adsTachyonLine φ₁ ζ η ⊆ adsTachyonNhd φ₁ ζ η := by
  rw [← range_adsTachyonLinePt hη φ₁ hζ]
  rintro _ ⟨b, rfl⟩
  refine (mk_mem_adsTachyonNhd_iff hη φ₁ hζ _).2 ?_
  have h := adsConeLift_mem hη ((η * b) • (p₁ : 𝕄))
  rwa [adsConeLift_smul_pt hη, ← mul_assoc, adsBTZ_sign_mul_self hη, one_mul] at h

include hη hζ in
/-- The chart does not meet the other line. -/
theorem disjoint_adsTachyonLine_neg :
    Disjoint (adsTachyonLine φ₁ ζ (-η)) (adsTachyonNhd φ₁ ζ η) := by
  have hη' : -η = 1 ∨ -η = -1 := by
    rcases hη with rfl | rfl
    · right; norm_num
    · left; norm_num
  rw [← range_adsTachyonLinePt hη' φ₁ hζ, Set.disjoint_left]
  rintro _ ⟨b, rfl⟩ h
  exact adsEdge_neg_notMem_sheet hη b ((mk_mem_adsTachyonNhd_iff hη φ₁ hζ _).1 h)

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

namespace GammaLinkCircle.DevData.IsTachyonLine

variable {φ₁}

/-- **The singular line of `e(𝔢(L))` goes to the line of `𝒯`, point by point**: the point at abscissa
`b` goes to the point of abscissa `η b`. -/
theorem lineHomeo_singLine (h : Δ.IsTachyonLine φ₁ ζ η) (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    (h.lineHomeo hζ (singLine L b) : AdSTachyonSpace φ₁ ζ) =
      adsTachyonLinePt h.sign φ₁ hζ (η * b) := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨t, r, h1, h2, h3⟩ : ∃ (t : Icc (0 : ℝ) π) (r : ℝ≥0),
      Δ.suspPt ((0, t), r) = singLine L b ∧ (r : ℝ) * Real.sin t = 0 ∧
        (r : ℝ) * Real.cos t = b := by
    obtain ⟨s, hs⟩ := Δ.periodic.surjective (Classical.arbitrary L)
    unfold singLine
    split_ifs with hb
    · refine ⟨⟨π, Real.pi_pos.le, le_rfl⟩, Real.toNNReal (-b), ?_, ?_, ?_⟩
      · refine ((Δ.suspPt_eq_iff ((0, ⟨π, Real.pi_pos.le, le_rfl⟩), Real.toNNReal (-b)) ((s, ⟨π, Real.pi_pos.le, le_rfl⟩), Real.toNNReal (-b))).2
          (Or.inr ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩)).trans ?_
        show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
        rw [hs]; rfl
      · simp only [Real.sin_pi, mul_zero]
      · simp only [Real.cos_pi]; rw [Real.coe_toNNReal _ (by linarith)]; ring
    · refine ⟨⟨0, le_rfl, Real.pi_pos.le⟩, Real.toNNReal b, ?_, ?_, ?_⟩
      · refine ((Δ.suspPt_eq_iff ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), Real.toNNReal b) ((s, ⟨0, le_rfl, Real.pi_pos.le⟩), Real.toNNReal b)).2
          (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)).trans ?_
        show Susp.mk (BiSusp.mk (Δ.E s) _, _) = _
        rw [hs]; rfl
      · simp only [Real.sin_zero, mul_zero]
      · simp only [Real.cos_zero, mul_one]; rw [Real.coe_toNNReal _ (by linarith)]
  have h4 : Δ.suspDev ((0, t), r) = b • (p₁ : 𝕄) := by
    rw [Δ.suspDev_of_eq_zero h2, h.pt_eq, h3]
  rw [← h1, h.lineHomeo_suspPt hζ (q := ((0, t), r)) zero_mem_period]
  refine congrArg (AdSTachyonSpace.mk φ₁ ζ) (Subtype.ext ?_)
  show adsConeLift η (Δ.suspDev ((0, t), r)) = _
  rw [h4, adsConeLift_smul_pt h.sign]

/-- **The vertex goes to the point of the line over `η p₀`.** -/
theorem lineHomeo_vertex (h : Δ.IsTachyonLine φ₁ ζ η) {x : Susp (BiSusp L)}
    (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    (h.lineHomeo hζ x : AdSTachyonSpace φ₁ ζ) = adsTachyonLinePt h.sign φ₁ hζ 0 := by
  haveI : Nonempty L := C.nonempty
  have h0 : x = singLine L 0 := by
    refine Susp.eq_of_mem_O hx ?_
    rw [singLine, if_pos le_rfl, Susp.mk_mem_O]; simp
  rw [h0, h.lineHomeo_singLine hζ, mul_zero]

/-- **Only the singular line goes to the line.** -/
theorem lineHomeo_mem_line_iff (h : Δ.IsTachyonLine φ₁ ζ η) (x : Susp (BiSusp L)) :
    haveI : Nonempty L := C.nonempty
    (h.lineHomeo hζ x : AdSTachyonSpace φ₁ ζ) ∈ adsTachyonLine φ₁ ζ η ↔ x ∈ range (singLine L) := by
  haveI : Nonempty L := C.nonempty
  rw [← range_adsTachyonLinePt h.sign φ₁ hζ]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨η * b, (h.lineHomeo hζ).injective (Subtype.ext ?_)⟩
    rw [h.lineHomeo_singLine hζ, ← hb, ← mul_assoc, adsBTZ_sign_mul_self h.sign, one_mul]
  · rintro ⟨b, rfl⟩
    exact ⟨_, (h.lineHomeo_singLine hζ b).symm⟩

/-- **The singular line goes onto the whole line.** -/
theorem lineHomeo_image_singLine (h : Δ.IsTachyonLine φ₁ ζ η) :
    haveI : Nonempty L := C.nonempty
    (fun x => (h.lineHomeo hζ x : AdSTachyonSpace φ₁ ζ)) '' range (singLine L) =
      adsTachyonLine φ₁ ζ η := by
  haveI : Nonempty L := C.nonempty
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.lineHomeo_mem_line_iff hζ x).2 hx
  · intro hz
    refine ⟨(h.lineHomeo hζ).symm ⟨z, adsTachyonLine_subset h.sign φ₁ hζ hz⟩, ?_, by simp⟩
    rw [← h.lineHomeo_mem_line_iff hζ]
    simpa using hz

/-- A regular point of `e(𝔢(L))` (`r > 0`, `0 < t < π`) has a parameter `s` in the period which is
interior, or the end where the direction is that of rapidity `φ₁`. -/
theorem exists_param (h : Δ.IsTachyonLine φ₁ ζ η) (s : ℝ) : ∃ s' ∈ Icc (0 : ℝ) 1, Δ.E s' = Δ.E s ∧
    (s' ∈ Ioo (0 : ℝ) 1 ∨ Δ.d s' = dirOf C.pt (adsRapidityVec η φ₁)) := by
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico one_pos s 0
  have e : Δ.E (s + m • (1 : ℝ)) = Δ.E s := by
    rw [show s + m • (1 : ℝ) = s + m by simp, Δ.periodic.add_int]
  rw [zero_add] at hm
  rcases hm.1.eq_or_lt with h0 | h0
  · rw [← h0] at e
    rcases h.ends_cases with ⟨h1, -, -⟩ | ⟨-, h1, -⟩
    · exact ⟨0, zero_mem_period, e, Or.inr h1⟩
    · exact ⟨1, one_mem_period, by rw [← e, ← Δ.periodic.add_one 0, zero_add], Or.inr h1⟩
  · exact ⟨_, Ico_subset_Icc_self hm, e, Or.inl ⟨h0, hm.2⟩⟩

/-- A regular point goes off the two lines. -/
theorem lineHomeo_mem_compl (h : Δ.IsTachyonLine φ₁ ζ η) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    (h.lineHomeo hζ (Δ.suspPt q) : AdSTachyonSpace φ₁ ζ) ∈
      (AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ)ᶜ := by
  obtain ⟨s', hs', e, -⟩ := h.exists_param q.1.1
  have e' : Δ.suspPt q = Δ.suspPt ((s', q.1.2), q.2) := by unfold suspPt; simp only; rw [e]
  rw [e', h.lineHomeo_suspPt hζ (q := ((s', q.1.2), q.2)) hs', adsTachyonConeClass,
    AdSTachyonSpace.mk_mem_compl_lines_iff φ₁ hζ]
  intro h1
  have h2 := (Δ.dirOf_suspDev (q := ((s', q.1.2), q.2)) hr).1
  rw [h.pt_eq] at h2
  exact h2 ((adsConeLift_mem_lines_iff h.sign _).1 h1)

variable {δ : ℝ} (hδ : 0 < δ)

/-- The image in the glued `D` of a regular point of the period, as a picture. -/
theorem regularHomeo_lineHomeo_eq_picture (h : Δ.IsTachyonLine φ₁ ζ η)
    {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : q.1.1 ∈ Icc (0 : ℝ) 1)
    (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    ∃ hc : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).closed,
      adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨_, h.lineHomeo_mem_compl hζ hr⟩ =
        (adsTachyonD φ₁ hζ hδ).picture ⟨_, hc⟩ := by
  have h0 := h.lineHomeo_mem_compl hζ hr
  rw [h.lineHomeo_suspPt hζ hq] at h0
  have h1 := (AdSTachyonSpace.mk_mem_compl_lines_iff φ₁ hζ _).1 h0
  have h2 := (adsConeLift_mem_closure_other_iff h.sign φ₁ hζ _).2 (h.suspDev_notMem hq)
  have hc : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).closed :=
    (adsTachyonD_closed_eq_diff φ₁ hζ hδ).symm.subset ⟨h2, h1⟩
  refine ⟨hc, Eq.trans ?_ (adsTachyonSpaceRegularHomeo_mk φ₁ hζ hδ ⟨_, hc⟩ h2 h0)⟩
  exact congrArg _ (Subtype.ext (h.lineHomeo_suspPt hζ hq))

/-- **The reading inside the period**: for `0 < s < 1`, `r > 0`, `0 < t < π`, the point
`[[E s, t], r]` goes, under the homeomorphism of `𝒯 ∖ (c ∪ c₊)` with the glued `D`, to the point of `D`
over `η Ξ(r (cos t p + sin t w(s)))`, in the piece `ι₁ : D → glued D`. -/
theorem lineHomeo_reads_ι₁ (h : Δ.IsTachyonLine φ₁ ζ η) {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq : q.1.1 ∈ Ioo (0 : ℝ) 1) (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    ∃ hZ : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).Z,
      adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨_, h.lineHomeo_mem_compl hζ hr⟩ =
        Causal.Gluing.ι₁ _ _ ⟨_, hZ⟩ := by
  have hq' := Ioo_subset_Icc_self hq
  obtain ⟨hc, e⟩ := h.regularHomeo_lineHomeo_eq_picture hζ hδ hq' hr
  have hface : ∀ φ, Δ.d 0 = dirOf C.pt (adsRapidityVec η φ) ∨
      Δ.d 1 = dirOf C.pt (adsRapidityVec η φ) →
      adsConeLift η (Δ.suspDev q) ∉ adsBTZHalfPlane φ := by
    rintro φ hφ ⟨h1, h2⟩
    have h3 := (adsConeLift_mem_domain_iff h.sign _).1 h1
    rw [adsRapidity_adsConeLift h.sign h3] at h2
    have h4 := (h.of_timelike h3).2
    rw [h2] at h4
    rcases hφ with hφ | hφ
    · exact hq.1.ne' (h.injOn hq' zero_mem_period (h4.trans hφ.symm))
    · exact hq.2.ne (h.injOn hq' one_mem_period (h4.trans hφ.symm))
  have hZ : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).Z := by
    have h1 := (adsTachyonD_closed φ₁ hζ hδ).subset hc
    rcases h.ends_cases with ⟨h0, h0', -⟩ | ⟨h0, h0', -⟩
    · exact (h1.resolve_right (hface _ (Or.inr h0'))).resolve_right (hface _ (Or.inl h0))
    · exact (h1.resolve_right (hface _ (Or.inl h0))).resolve_right (hface _ (Or.inr h0'))
  exact ⟨hZ, e.trans (AdSTachyonData.picture_Z _ ⟨_, hc⟩ hZ)⟩

/-- **The reading across the glued face**: at a regular point whose parameter `s₀` is the end of the
period of rapidity `φ₁`, for every `q` near `((s₀, t₀), r₀)`, on both sides of the end, the point
`[[E s, t], r]` goes to the point of the strip around `P₁` over `η Ξ(r (cos t p + sin t w(s)))`, in the
piece `ι₂ : strip → glued D`. -/
theorem lineHomeo_reads_ι₂ (h : Δ.IsTachyonLine φ₁ ζ η) {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0}
    (hq₀ : q₀.1.1 ∈ Icc (0 : ℝ) 1) (hd : Δ.d q₀.1.1 = dirOf C.pt (adsRapidityVec η φ₁))
    (hr₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) :
    ∀ᶠ q in 𝓝 q₀, ∃ (hr : 0 < (q.2 : ℝ) * Real.sin q.1.2)
      (hS : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).strip),
      adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨_, h.lineHomeo_mem_compl hζ hr⟩ =
        Causal.Gluing.ι₂ _ _ ⟨_, hS⟩ := by
  -- the two sides
  have lo : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Icc (0 : ℝ) 1 →
      ∀ hr : 0 < (q.2 : ℝ) * Real.sin q.1.2,
      ∀ hS : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).strip,
      adsRapidity (adsConeLift η (Δ.suspDev q)) < φ₁ + ζ →
      adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨_, h.lineHomeo_mem_compl hζ hr⟩ =
        Causal.Gluing.ι₂ _ _ ⟨_, hS⟩ := by
    intro q hq hr hS hlt
    obtain ⟨hc, e⟩ := h.regularHomeo_lineHomeo_eq_picture hζ hδ hq hr
    have hle : adsRapidity (adsConeLift η (Δ.suspDev q)) ≤ φ₁ := by
      by_contra hcon
      exact h.suspDev_notMem hq ((adsConeLift_mem_W_iff h.sign φ₁ ζ _).1
        ⟨hS.1, not_le.1 hcon, hlt⟩)
    obtain ⟨h1, e1⟩ := (adsTachyonD φ₁ hζ hδ).ι₂_eq_picture_lo ⟨_, hS⟩ hle
    rw [e, e1]
    exact congrArg _ (Subtype.ext (adsBTZMap_zero hS.1).symm)
  have hi : ∀ q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q'.1.1 ∈ Icc (0 : ℝ) 1 →
      Δ.suspPt q = Δ.suspPt q' → Δ.suspDev q' = (𝐁 ζ) (Δ.suspDev q) →
      ∀ hr : 0 < (q.2 : ℝ) * Real.sin q.1.2, 0 < (q'.2 : ℝ) * Real.sin q'.1.2 →
      ∀ hS : adsConeLift η (Δ.suspDev q) ∈ (adsTachyonD φ₁ hζ hδ).strip,
      φ₁ - ζ < adsRapidity (adsConeLift η (Δ.suspDev q)) →
      adsTachyonSpaceRegularHomeo φ₁ hζ hδ ⟨_, h.lineHomeo_mem_compl hζ hr⟩ =
        Causal.Gluing.ι₂ _ _ ⟨_, hS⟩ := by
    intro q q' hq' e0 hB hr hr' hS hlt
    obtain ⟨hc, e⟩ := h.regularHomeo_lineHomeo_eq_picture hζ hδ hq' hr'
    have ht := (adsConeLift_mem_domain_iff h.sign _).1 hS.1
    have hmap : adsBTZMap ζ (adsConeLift η (Δ.suspDev q)) = adsConeLift η (Δ.suspDev q') := by
      rw [adsBTZMap_adsConeLift h.sign ζ (Or.inl ht), hB]
    have hrap := adsRapidity_adsBTZMap ζ hS.1
    have hle : φ₁ ≤ adsRapidity (adsConeLift η (Δ.suspDev q)) := by
      by_contra hcon
      rw [not_le] at hcon
      refine h.suspDev_notMem hq' ((adsConeLift_mem_W_iff h.sign φ₁ ζ _).1 ?_)
      rw [← hmap]
      exact ⟨adsBTZMap_mem ζ hS.1, by rw [hrap]; constructor <;> linarith⟩
    obtain ⟨h1, e1⟩ := (adsTachyonD φ₁ hζ hδ).ι₂_eq_picture_hi ⟨_, hS⟩ hle
    rw [e1]
    refine Eq.trans (congrArg _ (Subtype.ext ?_)) (e.trans (congrArg _ (Subtype.ext hmap.symm)))
    exact congrArg (fun x => (h.lineHomeo hζ x : AdSTachyonSpace φ₁ ζ)) e0
  -- the conditions valid near `q₀`
  have hrc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
    (NNReal.continuous_coe.comp continuous_snd).mul
      (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))
  have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
  have hLc : Continuous fun q => adsConeLift η (Δ.suspDev q) :=
    (continuous_adsConeLift η).comp Δ.continuous_suspDev
  have hband : adsConeLift η (Δ.suspDev q₀) ∈
      adsTachyonBand (φ₁ - min δ ζ) (φ₁ + min δ ζ) := by
    obtain ⟨h2, h3⟩ := Δ.dirOf_suspDev hr₀
    obtain ⟨h4, h5⟩ := (dirOf_eq_dirOf_rapidityVec_iff h.pt_eq h.sign h2 φ₁).1 (h3.trans hd)
    refine ⟨(adsConeLift_mem_domain_iff h.sign _).2 h4, ?_⟩
    rw [adsRapidity_adsConeLift h.sign h4, h5]
    have := lt_min hδ hζ
    constructor <;> linarith
  have hS : ∀ {w : AdSCover 2}, w ∈ adsTachyonBand (φ₁ - min δ ζ) (φ₁ + min δ ζ) →
      w ∈ (adsTachyonD φ₁ hζ hδ).strip := fun {w} hw =>
    ⟨hw.1, show φ₁ - δ < _ by linarith [hw.2.1, min_le_left δ ζ],
      show _ < φ₁ + δ by linarith [hw.2.2, min_le_left δ ζ]⟩
  have hs : ∀ᶠ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 in 𝓝 q₀, q.1.1 ∈ Ioo (q₀.1.1 - 1) (q₀.1.1 + 1) :=
    hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  filter_upwards [hrc.continuousAt.eventually (lt_mem_nhds hr₀), hs,
    hLc.continuousAt.eventually ((isOpen_adsTachyonBand _ _).mem_nhds hband)] with q hr hsq hb
  refine ⟨hr, hS hb, ?_⟩
  have hb1 := hb.2.1
  have hb2 := hb.2.2
  have hmin := min_le_right δ ζ
  by_cases hq : q.1.1 ∈ Icc (0 : ℝ) 1
  · exact lo q hq hr (hS hb) (by linarith)
  · obtain ⟨⟨s, t⟩, r⟩ := q
    simp only at hq hsq hr
    rcases h.ends_cases with ⟨h0, -, hB⟩ | ⟨-, h1, hB⟩
    · have hs₀ : q₀.1.1 = 0 := h.injOn hq₀ zero_mem_period (hd.trans h0.symm)
      rw [hs₀] at hsq
      have hneg : s < 0 := by
        by_contra hcon
        exact hq ⟨not_lt.1 hcon, by linarith [hsq.2]⟩
      refine hi ((s, t), r) ((s + 1, t), r) ⟨by linarith [hsq.1], by linarith⟩ ?_ (hB s t r) hr hr
        (hS hb) (by linarith)
      have := Δ.suspPt_add_int 1 s t r
      rw [Int.cast_one] at this
      exact this.symm
    · have hs₀ : q₀.1.1 = 1 := h.injOn hq₀ one_mem_period (hd.trans h1.symm)
      rw [hs₀] at hsq
      have hgt : 1 < s := by
        by_contra hcon
        exact hq ⟨by linarith [hsq.1], not_lt.1 hcon⟩
      refine hi ((s, t), r) ((s - 1, t), r) ⟨by linarith, by linarith [hsq.2]⟩ ?_ ?_ hr hr
        (hS hb) (by linarith)
      · have := Δ.suspPt_add_int 1 (s - 1) t r
        rwa [Int.cast_one, sub_add_cancel] at this
      · have := hB (s - 1) t r
        rw [sub_add_cancel] at this
        rw [this, ← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]

end GammaLinkCircle.DevData.IsTachyonLine

end Reading

/-! ## 6. The link: the wedge of the directions of `W`, glued by `B_ζ`; type and signs -/

section Link

open HSCheminsing

/-- `η (1; 0, σ)`: the light-like vector of the end `σ·∞` of the rapidities. -/
def adsNullVec (η σ : ℝ) : 𝕄 := (η, (η * σ) • eSp 1)

theorem tpMk_ne_zero_of_fst {u : 𝕄} (hu : u.1 ≠ 0) : tpMk p₁ u ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p₁).1 h
  exact hu (by rw [hc]; show c * (0 : ℝ) = 0; ring)

/-- The directions of rapidity `σ φ` tend, as `φ → +∞`, to that of `η (1; 0, σ)`. -/
theorem tendsto_adsRapidityDir {η σ : ℝ} (hη : η = 1 ∨ η = -1) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun φ => adsRapidityDir η (σ * φ)) atTop (𝓝 (dirOf p₁ (adsNullVec η σ))) := by
  have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hlim : Tendsto (fun φ : ℝ => (2 * Real.exp (-φ)) • adsRapidityVec η (σ * φ)) atTop
      (𝓝 (adsNullVec η σ)) := by
    have he : Tendsto (fun φ : ℝ => Real.exp (-φ) ^ 2) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero).pow 2
      simpa using this
    have e : (fun φ : ℝ => (2 * Real.exp (-φ)) • adsRapidityVec η (σ * φ)) = fun φ =>
        ((η * (1 + Real.exp (-φ) ^ 2), (η * (σ * (1 - Real.exp (-φ) ^ 2))) • eSp 1) : 𝕄) := by
      funext φ
      have h1 : Real.exp (-φ) * Real.exp φ = 1 := by rw [← Real.exp_add]; simp
      have hc : 2 * Real.exp (-φ) * Real.cosh (σ * φ) = 1 + Real.exp (-φ) ^ 2 := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Real.cosh_eq]; linear_combination h1
        · rw [neg_one_mul, Real.cosh_neg, Real.cosh_eq]; linear_combination h1
      have hs : 2 * Real.exp (-φ) * Real.sinh (σ * φ) = σ * (1 - Real.exp (-φ) ^ 2) := by
        rcases hσ with rfl | rfl
        · rw [one_mul, Real.sinh_eq]; linear_combination h1
        · rw [neg_one_mul, Real.sinh_neg, Real.sinh_eq]; linear_combination -h1
      refine Prod.ext ?_ ?_
      · show 2 * Real.exp (-φ) * (η * Real.cosh (σ * φ)) = η * _
        linear_combination η * hc
      · show (2 * Real.exp (-φ)) • (η * Real.sinh (σ * φ)) • eSp 1 = _
        rw [smul_smul]; congr 1
        linear_combination η * hs
    rw [e]
    have h1 : Tendsto (fun φ : ℝ => η * (1 + Real.exp (-φ) ^ 2)) atTop (𝓝 η) := by
      have := (he.const_add 1).const_mul η
      simpa using this
    have h2 : Tendsto (fun φ : ℝ => (η * (σ * (1 - Real.exp (-φ) ^ 2))) • eSp 1) atTop
        (𝓝 ((η * σ) • eSp 1)) := by
      have := ((he.const_sub 1).const_mul σ).const_mul η
      simp only [sub_zero, mul_one] at this
      exact this.smul_const _
    exact h1.prodMk_nhds h2
  have h3 : adsNullVec η σ ∈ {w : 𝕄 | tpMk p₁ w ≠ 0} :=
    tpMk_ne_zero_of_fst (show η ≠ 0 from hη0)
  have hopen : IsOpen {w : 𝕄 | tpMk p₁ w ≠ 0} := isOpen_ne_fun (continuous_tpMk p₁) continuous_const
  have h4 := (((continuousOn_dirOf p₁).continuousAt (hopen.mem_nhds h3)).tendsto).comp hlim
  refine h4.congr fun φ => ?_
  exact dirOf_smul_of_pos p₁ (tpMk_ne_zero_of_timelike (adsRapidityVec_timelike hη _))
    (mul_pos two_pos (Real.exp_pos _))

/-- **The oriented arc of the `η`-time-like directions at `p`** (`θ` oriented): the lifts `T φ` of the
directions of rapidity `φ` fill an interval `]x₀, x₁[`, `x₁ < x₀ + 1`, `T` decreasing. Its left extremity
is the direction of `η (1; 0, 1)`, in the light-like plane `y₂ = t`; its right extremity is that of
`η (1; 0, −1)`, in the light-like plane `y₂ = −t`. The planes are the same for `η = 1` and `η = −1`. -/
theorem exists_arc_adsRapidityDir {η : ℝ} (hη : η = 1 ∨ η = -1) {θ : TpHS p₁ ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent p₁ θ) :
    ∃ (T : ℝ → ℝ) (x₀ x₁ : ℝ), Continuous T ∧ StrictAnti T ∧
      (∀ φ, linkCover p₁ θ (T φ) = adsRapidityDir η φ) ∧ x₀ < x₁ ∧ x₁ < x₀ + 1 ∧
      range T = Ioo x₀ x₁ ∧ linkCover p₁ θ x₀ = dirOf p₁ (adsNullVec η 1) ∧
      linkCover p₁ θ x₁ = dirOf p₁ (adsNullVec η (-1)) := by
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictAnti_lift_adsRapidityDir hη hθ
  have hbb : BddBelow (range T) := ⟨T 0 - 1, by rintro _ ⟨φ, rfl⟩; linarith [hlt 0 φ]⟩
  have hba : BddAbove (range T) := ⟨T 0 + 1, by rintro _ ⟨φ, rfl⟩; exact (hlt φ 0).le⟩
  have t0 := tendsto_atTop_ciInf hT.antitone hbb
  have t1 : Tendsto (fun φ => T (-1 * φ)) atTop (𝓝 (⨆ φ, T φ)) := by
    have := (tendsto_atBot_ciSup hT.antitone hba).comp tendsto_neg_atTop_atBot
    refine this.congr fun φ => ?_
    simp
  have hc := (isCoveringMap_linkCover p₁ θ).continuous
  have e0 : linkCover p₁ θ (⨅ φ, T φ) = dirOf p₁ (adsNullVec η 1) := by
    refine tendsto_nhds_unique ((hc.tendsto _).comp t0) ?_
    refine (tendsto_adsRapidityDir hη (Or.inl rfl)).congr fun φ => ?_
    rw [one_mul, Function.comp_apply, hd]
  have e1 : linkCover p₁ θ (⨆ φ, T φ) = dirOf p₁ (adsNullVec η (-1)) := by
    refine tendsto_nhds_unique ((hc.tendsto _).comp t1) ?_
    refine (tendsto_adsRapidityDir hη (Or.inr rfl)).congr fun φ => ?_
    rw [Function.comp_apply, hd]
  have hlo : ∀ φ, (⨅ φ, T φ) < T φ := fun φ =>
    (ciInf_le hbb (φ + 1)).trans_lt (hT (by linarith))
  have hhi : ∀ φ, T φ < ⨆ φ, T φ := fun φ =>
    (hT (by linarith : φ - 1 < φ)).trans_le (le_ciSup hba (φ - 1))
  refine ⟨T, _, _, hTc, hT, hd, (hlo 0).trans (hhi 0), ?_, ?_, e0, e1⟩
  · -- not `≤` only: the two extremities are not antipodal
    have hle : (⨆ φ, T φ) ≤ (⨅ φ, T φ) + 1 := by
      refine ciSup_le fun φ => ?_
      have : T φ - 1 ≤ ⨅ φ', T φ' := le_ciInf fun φ' => by linarith [hlt φ φ']
      linarith
    refine lt_of_le_of_ne hle fun h => ?_
    rw [h, linkCover_add_one, e0] at e1
    have hη0 : η ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
    have hn : ∀ σ, tpMk p₁ (adsNullVec η σ) ≠ 0 := fun σ =>
      tpMk_ne_zero_of_fst (show η ≠ 0 from hη0)
    have h2 := congrArg (fun σ : Link p₁ => (dsProj p₁ σ).1) e1
    have key : ∀ σ, (dsProj p₁ (dirOf p₁ (adsNullVec η σ))).1 =
        ‖tpMk p₁ (adsNullVec η σ)‖⁻¹ * η := fun σ => by
      rw [dsProj_dirOf p₁ (hn σ)]
      show _ * (perpLin p₁ (adsNullVec η σ)).1 = _
      rw [(perpLin_isoBasePt _).1]; rfl
    have h3 : (dsProj p₁ (-(dirOf p₁ (adsNullVec η 1)) : Link p₁)).1 =
        -(dsProj p₁ (dirOf p₁ (adsNullVec η 1))).1 := by rw [coe_neg_sphere, map_neg]; rfl
    have h4 := h3.symm.trans h2
    rw [key 1, key (-1)] at h4
    have p1 := inv_pos.2 (norm_pos_iff.2 (hn 1))
    have p2 := inv_pos.2 (norm_pos_iff.2 (hn (-1)))
    have h5 : (‖tpMk p₁ (adsNullVec η 1)‖⁻¹ + ‖tpMk p₁ (adsNullVec η (-1))‖⁻¹) * η = 0 := by
      linarith
    exact (mul_ne_zero (by linarith) hη0) h5
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨φ, rfl⟩; exact ⟨hlo φ, hhi φ⟩
    · rintro x ⟨h1, h2⟩
      obtain ⟨φ, hφ⟩ := exists_lt_of_ciInf_lt h1
      obtain ⟨φ', hφ'⟩ := exists_lt_of_lt_ciSup h2
      exact (isPreconnected_range hTc).Icc_subset (mem_range_self φ) (mem_range_self φ')
        ⟨hφ.le, hφ'.le⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- The position of the ends of a period, on the oriented circle of directions. -/
theorem tachyon_ends_aux {η φ₁ ζ : ℝ} (hζ : 0 < ζ)
    {θ : TpHS p₁ ≃ₗ[ℝ] ℂ} {T : ℝ → ℝ} (hT : StrictAnti T)
    (hd : ∀ φ, linkCover p₁ θ (T φ) = adsRapidityDir η φ) (hlt : ∀ φ φ', T φ < T φ' + 1)
    {x y : ℝ} (hxy : x < y) (hinj : InjOn (linkCover p₁ θ) (Icc x y))
    (himg : ∀ t ∈ Icc x y, ∀ φ ∈ Ioo φ₁ (φ₁ + ζ), linkCover p₁ θ t ≠ adsRapidityDir η φ)
    (hends : (linkCover p₁ θ x = adsRapidityDir η φ₁ ∧
        linkCover p₁ θ y = adsRapidityDir η (φ₁ + ζ)) ∨
      (linkCover p₁ θ x = adsRapidityDir η (φ₁ + ζ) ∧ linkCover p₁ θ y = adsRapidityDir η φ₁)) :
    linkCover p₁ θ x = adsRapidityDir η φ₁ ∧
      ∃ m : ℤ, x = T φ₁ + 2 * m ∧ y - 2 = T (φ₁ + ζ) + 2 * m := by
  have hy2 : y < x + 2 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : linkCover p₁ θ (x + 2) = linkCover p₁ θ x := by
      have := linkCover_add_two_mul p₁ θ x 1; rwa [Int.cast_one, mul_one] at this
    have := hinj ⟨by linarith, hcon⟩ ⟨le_rfl, hxy.le⟩ h1
    linarith
  have h12 : T (φ₁ + ζ) < T φ₁ := hT (by linarith)
  have h21 := hlt φ₁ (φ₁ + ζ)
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h1, ?_⟩
    obtain ⟨m, hm⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 ((hd φ₁).trans h1.symm)
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 ((hd (φ₁ + ζ)).trans h2.symm)
    have e1 : (0 : ℝ) < n - m := by linarith
    have e2 : (n : ℝ) - m < 2 := by linarith
    have e3 : n = m + 1 := by
      have : (0 : ℤ) < n - m := by exact_mod_cast e1
      have : n - m < (2 : ℤ) := by exact_mod_cast e2
      omega
    refine ⟨m, hm, ?_⟩
    rw [hn, e3]; push_cast; ring
  · exfalso
    obtain ⟨m, hm⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 ((hd (φ₁ + ζ)).trans h1.symm)
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 ((hd φ₁).trans h2.symm)
    have e1 : (-1 : ℝ) < n - m := by linarith
    have e2 : (n : ℝ) - m < 1 := by linarith
    have e3 : n = m := by
      have : (-1 : ℤ) < n - m := by exact_mod_cast e1
      have : n - m < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [e3] at hn
    have h3 : T (φ₁ + ζ) < T (φ₁ + ζ / 2) := hT (by linarith)
    have h4 : T (φ₁ + ζ / 2) < T φ₁ := hT (by linarith)
    refine himg (T (φ₁ + ζ / 2) + 2 * m) ⟨by linarith, by linarith⟩ (φ₁ + ζ / 2)
      ⟨by linarith, by linarith⟩ ?_
    rw [linkCover_add_two_mul, hd]

namespace GammaLinkCircle.DevData.IsTachyonLine

variable {φ₁ ζ η : ℝ}

/-- **The link of the line of `η` is the link of the wedge of `W`, glued by `B_ζ`**: for `θ` oriented,
there are `a < b < a + 1` such that the directions over `[a, b]` are those of the `η`-time-like
half-planes of rapidity in `[φ₁, φ₁ + ζ]`, the direction over `a` is that of rapidity `φ₁ + ζ` and the
direction over `b` that of rapidity `φ₁` (**the same order for `η = 1` and `η = −1`**), and `L` is the link
of the wedge `[a, b]` removed and glued back by `B_ζ`, which sends the direction of `b` to that of `a` and
fixes no direction of `[a, b]`. -/
theorem exists_isWedgeLink (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) :
    ∃ (a b : ℝ) (g : GammaP C.pt), a < b ∧ b < a + 1 ∧
      (g : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧ C.IsWedgeLink θ a b g ∧
      linkCover C.pt θ a = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧
      linkCover C.pt θ b = dirOf C.pt (adsRapidityVec η φ₁) ∧
      g • linkCover C.pt θ b = linkCover C.pt θ a ∧
      linkCover C.pt θ '' Icc a b =
        (fun φ => dirOf C.pt (adsRapidityVec η φ)) '' Icc φ₁ (φ₁ + ζ) ∧
      ∀ t ∈ Icc a b, g • linkCover C.pt θ t ≠ linkCover C.pt θ t := by
  obtain ⟨p, atl, gr, ci⟩ := C
  have hpt : p = p₁ := h.pt_eq
  subst hpt
  have hη := h.sign
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictAnti_lift_adsRapidityDir hη hθ
  obtain ⟨D, f₀, hDc, hD, hf₀⟩ := Δ.exists_lift θ
  have hD : ∀ s, linkCover p₁ θ (D s) = Δ.d s := hD
  obtain ⟨f, hf, hf0⟩ := exists_linkLift_through p₁ θ Δ.hol (s := D 0) (t := D 1) (by
    rw [hD, hD]
    have := Δ.d_add_one 0
    rw [zero_add] at this; exact this.symm)
  have hDf : ∀ s, D (s + 1) = f (D s) := by
    obtain ⟨n, hn⟩ := linkCover_lift_eq p₁ (hDc.comp (continuous_add_const 1))
      ((GTilde.continuous f).comp hDc) (θ := θ) (fun s => by
        simp only [Function.comp_apply]; rw [hD, hf, hD]; exact Δ.d_add_one s)
    have h0 := hn 0
    simp only [Function.comp_apply, zero_add] at h0
    rw [hf0] at h0
    have hn0 : (2 : ℝ) * n = 0 := by linarith
    intro s
    have := hn s
    simp only [Function.comp_apply] at this
    rw [this, hn0, add_zero]
  -- the ends
  have hends : (Δ.d 0 = adsRapidityDir η φ₁ ∧ Δ.d 1 = adsRapidityDir η (φ₁ + ζ)) ∨
      (Δ.d 0 = adsRapidityDir η (φ₁ + ζ) ∧ Δ.d 1 = adsRapidityDir η φ₁) :=
    h.ends_cases.imp (fun x => ⟨x.1, x.2.1⟩) (fun x => ⟨x.1, x.2.1⟩)
  have hne : adsRapidityDir η φ₁ ≠ adsRapidityDir η (φ₁ + ζ) := fun e => by
    have := adsRapidityDir_injective hη e; linarith
  -- the conclusion from the position of the ends and the element glueing
  have fin : ∀ (g : GammaP p₁) (a b : ℝ), (g : Causal.Flat.lorentz 2) = HS.boost 1 ζ →
      (GammaLinkCircle.mk p₁ atl gr ci).IsWedgeLink θ a b g →
      (∃ m : ℤ, b = T φ₁ + 2 * m ∧ a = T (φ₁ + ζ) + 2 * m) →
      ∃ (a b : ℝ) (g : GammaP p₁), a < b ∧ b < a + 1 ∧
        (g : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧
        (GammaLinkCircle.mk p₁ atl gr ci).IsWedgeLink θ a b g ∧
        linkCover p₁ θ a = dirOf p₁ (adsRapidityVec η (φ₁ + ζ)) ∧
        linkCover p₁ θ b = dirOf p₁ (adsRapidityVec η φ₁) ∧
        g • linkCover p₁ θ b = linkCover p₁ θ a ∧
        linkCover p₁ θ '' Icc a b =
          (fun φ => dirOf p₁ (adsRapidityVec η φ)) '' Icc φ₁ (φ₁ + ζ) ∧
        ∀ t ∈ Icc a b, g • linkCover p₁ θ t ≠ linkCover p₁ θ t := by
    rintro g a b hg hw ⟨m, hb, ha⟩
    have hgB : g = boostGammaP ζ := Subtype.ext hg
    have hcov : ∀ t ∈ Icc a b, ∃ φ ∈ Icc φ₁ (φ₁ + ζ), t = T φ + 2 * m := by
      intro t ht
      obtain ⟨φ, hφ, e⟩ := intermediate_value_Icc' (by linarith : φ₁ ≤ φ₁ + ζ) hTc.continuousOn
        (show t - 2 * m ∈ Icc (T (φ₁ + ζ)) (T φ₁) from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      exact ⟨φ, hφ, by linarith⟩
    have la : linkCover p₁ θ a = adsRapidityDir η (φ₁ + ζ) := by
      rw [ha, linkCover_add_two_mul, hd]
    have lb : linkCover p₁ θ b = adsRapidityDir η φ₁ := by rw [hb, linkCover_add_two_mul, hd]
    have h12 : T (φ₁ + ζ) < T φ₁ := hT (by linarith)
    have h21 := hlt φ₁ (φ₁ + ζ)
    refine ⟨a, b, g, by linarith, by linarith, hg, hw, la, lb, ?_, ?_, ?_⟩
    · rw [la, lb, hgB, boostGammaP_smul_adsRapidityDir hη]
    · ext σ
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨φ, hφ, rfl⟩ := hcov t ht
        exact ⟨φ, hφ, by rw [linkCover_add_two_mul, hd]; rfl⟩
      · rintro ⟨φ, hφ, rfl⟩
        have h1 := hT.antitone hφ.1
        have h2 := hT.antitone hφ.2
        exact ⟨T φ + 2 * m, ⟨by linarith, by linarith⟩, by rw [linkCover_add_two_mul, hd]; rfl⟩
    · intro t ht e
      obtain ⟨φ, -, rfl⟩ := hcov t ht
      rw [linkCover_add_two_mul, hd, hgB, boostGammaP_smul_adsRapidityDir hη] at e
      have := adsRapidityDir_injective hη e
      linarith
  have himg0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ φ ∈ Ioo φ₁ (φ₁ + ζ), Δ.d s ≠ adsRapidityDir η φ :=
    fun s hs φ hφ => (h.image.subset (mem_image_of_mem Δ.d hs)) φ hφ
  rcases Δ.isLiftedDev_or hDc hD hDf with hL | hL
  · -- `D` increasing
    have hm := hL.2.2.1
    have hsub : ∀ t ∈ Icc (D 0) (D 1), ∃ s ∈ Icc (0 : ℝ) 1, D s = t := fun t ht =>
      intermediate_value_Icc zero_le_one hDc.continuousOn ht
    obtain ⟨h1, m, hx, hy⟩ := tachyon_ends_aux hζ hT hd hlt (hm zero_lt_one)
      (fun t ht t' ht' e => by
        obtain ⟨s, hs, rfl⟩ := hsub t ht
        obtain ⟨s', hs', rfl⟩ := hsub t' ht'
        rw [hD, hD] at e
        rw [h.injOn hs hs' e])
      (fun t ht φ hφ => by
        obtain ⟨s, hs, rfl⟩ := hsub t ht
        rw [hD]; exact himg0 s hs φ hφ)
      (by rw [hD, hD]; exact hends)
    rw [hD] at h1
    have hhol : ((Δ.hol : GammaP p₁) : Causal.Flat.lorentz 2) = HS.boost 1 ζ := by
      rcases h.ends with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact h2
      · exact absurd (h1.symm.trans h2) hne
    exact fin Δ.hol (D 1 - 2) (D 0) hhol
      ⟨hθ, _, _, f, hL, hf, by rw [hf0]; ring⟩ ⟨m, hx, hy⟩
  · -- `D` decreasing: the period is read backwards
    have hm : StrictAnti D := fun s s' hs => by
      have := hL.2.2.1 (neg_lt_neg hs)
      simpa using this
    have hsub : ∀ t ∈ Icc (D 1) (D 0), ∃ s ∈ Icc (0 : ℝ) 1, D s = t := fun t ht =>
      intermediate_value_Icc' zero_le_one hDc.continuousOn ht
    obtain ⟨h1, m, hx, hy⟩ := tachyon_ends_aux hζ hT hd hlt (hm zero_lt_one)
      (fun t ht t' ht' e => by
        obtain ⟨s, hs, rfl⟩ := hsub t ht
        obtain ⟨s', hs', rfl⟩ := hsub t' ht'
        rw [hD, hD] at e
        rw [h.injOn hs hs' e])
      (fun t ht φ hφ => by
        obtain ⟨s, hs, rfl⟩ := hsub t ht
        rw [hD]; exact himg0 s hs φ hφ)
      (by rw [hD, hD]; exact hends.symm.imp And.symm And.symm)
    rw [hD] at h1
    have hhol : ((Δ.hol : GammaP p₁) : Causal.Flat.lorentz 2) = HS.boost 1 (-ζ) := by
      rcases h.ends_cases with ⟨-, h2, -⟩ | ⟨h2, -, -⟩
      · exact absurd (h1.symm.trans h2) hne
      · rcases h.ends with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact absurd (h3.symm.trans h2) hne
        · exact h3
    have hinv : ((Δ.hol⁻¹ : GammaP p₁) : Causal.Flat.lorentz 2) = HS.boost 1 ζ := by
      have h2 : HS.boost (d := 2) 1 ζ * HS.boost 1 (-ζ) = 1 := by
        refine Subtype.ext (LinearEquiv.ext fun v => ?_)
        show (𝐁 ζ) ((𝐁 (-ζ)) v) = v
        rw [← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]
      rw [← hhol] at h2
      exact (eq_inv_of_mul_eq_one_left h2).symm
    refine fin Δ.hol⁻¹ (D 0 - 2) (D 1) hinv ⟨hθ, _, _, f⁻¹, hL, fun t => ?_, ?_⟩ ⟨m, hx, hy⟩
    · show linkCover p₁ θ (f⁻¹ t) = Δ.hol⁻¹ • linkCover p₁ θ t
      rw [eq_inv_smul_iff, ← hf, GTilde.apply_inv_apply]
    · rw [← hf0, GTilde.inv_apply_apply]; ring

theorem pt_mem (h : Δ.IsTachyonLine φ₁ ζ η) : C.pt ∈ HS.piece 2 .deSitter :=
  h.pt_eq ▸ SingularHSStructure.isoBasePt_mem

/-- **The lifted holonomy is `δ² g`, `g` hyperbolic with fixed points** (degree `2`, l.1228–1229), for
every oriented `θ`. The factor `g` lifts `B_ζ` and sends the direction of `P₁ = P(φ₁)` to that of
`P₂ = P(φ₁ + ζ)`; `g⁻¹`, the holonomy of record, sends `P₂` to `P₁`. -/
theorem exists_factor (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
    (hθ : IsOrientedTangent C.pt θ) :
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde) (a b : ℝ),
      C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧ g ≠ 1 ∧
      GTilde.IsHyperbolic g ∧ a < b ∧ b < a + 1 ∧
      linkCover C.pt θ a = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧
      linkCover C.pt θ b = dirOf C.pt (adsRapidityVec η φ₁) ∧ g b = a ∧ g⁻¹ a = b ∧
      ∃ k : GammaP C.pt, (k : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧
        ∀ t, linkCover C.pt θ (g t) = k • linkCover C.pt θ t := by
  obtain ⟨a, b, k, hab, hba, hk, ⟨-, E, D, f, hD, hf, hfb⟩, la, lb, -, -, hnf⟩ :=
    h.exists_isWedgeLink hζ hθ
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := h.pt_mem
  obtain ⟨-, g, rfl, hfix, hgb, hg, hg1⟩ := wedge_factor hq.le hf hab hfb hnf
  exact ⟨E, D, g, a, b, hD, hfix, hg1, (isHyperbolic_iff_ne_one_of_lift h.pt_mem hg hfix).2 hg1,
    hab, hba, la, lb, hgb, by rw [← hgb, GTilde.inv_apply_apply], k, hk, hg⟩

/-- **The argument of l.1231–1233, at both lines.** For `θ` oriented there is an oriented lifted pair of
holonomy `δ² g`, `g` the lift of `B_ζ` with fixed points, such that for `κ = 1` (the future time-like
directions at `p`) and `κ = −1` (the past ones) the `κ`-time-like directions are those of an arc
`]x₀, x₁[`, `x₁ < x₀ + 1`, whose left extremity `x₀` is the direction of `κ (1; 0, 1)`, in the plane
`y₂ = t`, and whose right extremity `x₁` is that of `κ (1; 0, −1)`, in the plane `y₂ = −t`; `g` fixes `x₀` and
`x₁`, and **`g⁻¹`, the holonomy of record, moves every direction of the arc to the right**: away from
`x₀`, towards `x₁`. So the left extremity is repelling for `g⁻¹` and attracting for `g`, for `η = 1` and
`η = −1` alike, and the plane that contains it is the same. -/
theorem exists_holonomy_moves_right (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ)
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent C.pt θ) :
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧
      ∀ κ : ℝ, (κ = 1 ∨ κ = -1) → ∃ x₀ x₁ : ℝ, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧
        linkCover C.pt θ '' Ioo x₀ x₁ = range (fun φ => dirOf C.pt (adsRapidityVec κ φ)) ∧
        linkCover C.pt θ x₀ = dirOf C.pt (adsNullVec κ 1) ∧
        linkCover C.pt θ x₁ = dirOf C.pt (adsNullVec κ (-1)) ∧ g x₀ = x₀ ∧ g x₁ = x₁ ∧
        ∀ y ∈ Ioo x₀ x₁, y < g⁻¹ y ∧ g⁻¹ y < x₁ := by
  obtain ⟨E, D, g, -, -, hD, hfix, -, -, -, -, -, -, -, -, k, hk, hg⟩ := h.exists_factor hζ hθ
  refine ⟨E, D, g, hD, fun κ hκ => ?_⟩
  clear hD
  have hpt := h.pt_eq
  clear h
  generalize C.pt = p at θ hθ k hk hg hpt
  subst hpt
  obtain ⟨T, x₀, x₁, hTc, hT, hd, h01, h10, hr, e0, e1⟩ := exists_arc_adsRapidityDir hκ hθ
  have hkB : k = boostGammaP ζ := Subtype.ext hk
  have hgT : ∀ φ, g (T φ) = T (φ + ζ) := by
    intro φ
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1
      (show linkCover p₁ θ (T (φ + ζ)) = linkCover p₁ θ (g (T φ)) by
        rw [hg, hd, hd, hkB, boostGammaP_smul_adsRapidityDir hκ])
    have h1 := GTilde.sub_one_lt_apply_of_fixed hfix (T φ)
    have h2 := GTilde.apply_lt_delta_of_fixed hfix (T φ)
    rw [GTilde.delta_apply] at h2
    have h3 : T (φ + ζ) < T φ := hT (by linarith)
    have h4 : T φ ∈ Ioo x₀ x₁ := hr ▸ mem_range_self φ
    have h5 : T (φ + ζ) ∈ Ioo x₀ x₁ := hr ▸ mem_range_self (φ + ζ)
    have e1 : (-1 : ℝ) < n := by linarith [h4.1, h5.2]
    have e2 : (n : ℝ) < 1 := by linarith [h4.2, h5.1]
    have h0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [hn, h0]; simp
  have hgT' : ∀ φ, g⁻¹ (T φ) = T (φ - ζ) := fun φ => by
    have := hgT (φ - ζ)
    rw [sub_add_cancel] at this
    rw [← this, GTilde.inv_apply_apply]
  have hmem : ∀ z, z ∈ Ioo x₀ x₁ → g z ∈ Ioo x₀ x₁ ∧ g⁻¹ z ∈ Ioo x₀ x₁ := by
    intro z hz
    obtain ⟨φ, rfl⟩ := hr.symm.subset hz
    rw [hgT, hgT']
    exact ⟨hr.subset (mem_range_self _), hr.subset (mem_range_self _)⟩
  -- a homeomorphism whose inverse keeps the arc does not move its ends inwards
  have hends : ∀ f : GTilde, (∀ z ∈ Ioo x₀ x₁, f⁻¹ z ∈ Ioo x₀ x₁) → f x₀ ≤ x₀ ∧ x₁ ≤ f x₁ := by
    intro f hf
    constructor
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min hcon h01)
      have h1 := (hf z ⟨hz1, hz2.trans_le (min_le_right _ _)⟩).1
      have h2 := GTilde.strictMono f h1
      rw [GTilde.apply_inv_apply] at h2
      linarith [hz2.trans_le (min_le_left _ _)]
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt hcon h01)
      have h1 := (hf z ⟨(le_max_right _ _).trans_lt hz1, hz2⟩).2
      have h2 := GTilde.strictMono f h1
      rw [GTilde.apply_inv_apply] at h2
      linarith [(le_max_left _ _).trans_lt hz1]
  have a1 := hends g fun z hz => (hmem z hz).2
  have a2 := hends g⁻¹ fun z hz => by rw [inv_inv]; exact (hmem z hz).1
  have b0 : g x₀ = x₀ := le_antisymm a1.1 (by
    have := (GTilde.strictMono g).monotone a2.1; rwa [GTilde.apply_inv_apply] at this)
  have b1 : g x₁ = x₁ := le_antisymm (by
    have := (GTilde.strictMono g).monotone a2.2; rwa [GTilde.apply_inv_apply] at this) a1.2
  refine ⟨x₀, x₁, h01, h10, ?_, e0, e1, b0, b1, fun y hy => ?_⟩
  · rw [← hr, ← range_comp]
    exact congrArg range (funext hd)
  · obtain ⟨φ, rfl⟩ := hr.symm.subset hy
    rw [hgT']
    exact ⟨hT (by linarith), (hr.subset (mem_range_self (φ - ζ))).2⟩

/-- **The type and the signs of the two lines of `𝒯`**, for `η = 1` (the line `c`) and `η = −1` (the line
`c₊`) alike: the link is a space-like circle of degree `2`, not regular;
* **in the convention of record** (DEC-232, DEC-250 (b): the holonomy is the gluing map,
  `GX.GammaLinkCircle.IsPositiveGlue`) **it is positive**;
* **in the literal convention** (the factor of the holonomy of the developing map,
  `GX.GammaLinkCircle.IsPositive`) **it is negative, and not positive**.
The same signs hold of the antipodal circle `C.antipode`, at the opposite direction `−p` of the line. -/
theorem signs (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) :
    C.HasType (.spacelike false 2) ∧ ¬ C.IsRegular ∧
      (C.IsSpacelikePositiveGlue ∧ C.IsPositiveGlue) ∧
      (C.IsSpacelikeNegative ∧ ¬ C.IsSpacelikePositive ∧ ¬ C.IsPositive) ∧
      (C.antipode.IsPositiveGlue ∧ ¬ C.antipode.IsPositive) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨a, b, k, hab, -, -, hw, -, lb, -, -, hnf⟩ := h.exists_isWedgeLink hζ hθ
  have hbt : linkCover C.pt θ b ∈ dsFutureDirs C.pt ∪ dsPastDirs C.pt := by
    rw [lb]
    have key : ∀ p : HS 2, p = p₁ →
        dirOf p (adsRapidityVec η φ₁) ∈ dsFutureDirs p ∪ dsPastDirs p := by
      rintro p rfl; exact adsRapidityDir_mem h.sign φ₁
    exact key _ h.pt_eq
  obtain ⟨hneg, hpg, hnp, hnP, hreg⟩ := hw.spacelike h.pt_mem hab hnf hbt
  have hPG := hpg.isPositiveGlue
  obtain ⟨E, D, g, a', b', hD, hfix, hg1, hh, -⟩ := h.exists_factor hζ hθ
  refine ⟨⟨θ, hθ, E, D, _, hD, HS.mem_piece_iff_region.1 h.pt_mem, by norm_num, g, hfix, hh, rfl,
    fun s hs => hneg.forall hθ hD hfix rfl s ((hD.mem_iPlusL_iff s).2 hs)⟩, hreg, ⟨hpg, hPG⟩,
    ⟨hneg, hnp, hnP⟩, C.isPositiveGlue_antipode_iff.2 hPG, fun h' => hnP (C.isPositive_antipode_iff.1 h')⟩

/-- The type of the link is `.spacelike false 2`: space-like of degree `2`, negative in the literal
convention (that of the library's types), for `η = 1` and `η = −1`. -/
theorem linkType_eq (h : Δ.IsTachyonLine φ₁ ζ η) (hζ : 0 < ζ) : C.linkType = .spacelike false 2 :=
  C.hasType_iff.1 (h.signs hζ).1

end GammaLinkCircle.DevData.IsTachyonLine

end Link

/-! ## 7. The circles exist -/

section Existence

open HSCheminsing

/-- **The circles of the two lines exist**, for every `φ₁` and `ζ > 0`, for `η = 1` and `η = −1`. -/
theorem exists_isTachyonLine (φ₁ : ℝ) {ζ η : ℝ} (hη : η = 1 ∨ η = -1) (hζ : 0 < ζ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Δ.IsTachyonLine φ₁ ζ η := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictAnti_lift_adsRapidityDir hη hθ
  set a := T (φ₁ + ζ) with ha
  set b := T φ₁ with hb
  have hab : a < b := hT (by linarith)
  have hba : b < a + 1 := hlt _ _
  have hq : 0 < Causal.Flat.minkQ (p₁ : 𝕄) := SingularHSStructure.isoBasePt_mem
  have hh : boostGammaP ζ • linkCover p₁ θ b = linkCover p₁ θ a := by
    rw [hd, hd, boostGammaP_smul_adsRapidityDir hη]
  have hnf : ∀ t ∈ Icc a b, boostGammaP ζ • linkCover p₁ θ t ≠ linkCover p₁ θ t := by
    intro t ht e
    obtain ⟨φ, -, rfl⟩ := intermediate_value_Icc' (by linarith : φ₁ ≤ φ₁ + ζ) hTc.continuousOn ht
    rw [hd, boostGammaP_smul_adsRapidityDir hη] at e
    have := adsRapidityDir_injective hη e
    linarith
  obtain ⟨L, _, cs, hcs, hL, -, E, D, f, hLD, hf, hfb⟩ :=
    exists_isWedgeLink p₁ hθ hab (by linarith) (boostGammaP ζ) hh (Or.inr hnf)
  -- `D` is onto
  have hsurj : range D = univ := by
    obtain ⟨-, g, hfg, hfix, -⟩ := wedge_factor hq.le hf hab hfb hnf
    exact hLD.range_eq_univ two_ne_zero hfix hfg
  obtain ⟨s₀, hs₀⟩ := hsurj.symm.subset (mem_univ b)
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := hLD
  have hE' : IsPeriodicCover (E ∘ fun s => s + s₀) := by
    refine ⟨hE.isCoveringMap.comp_homeomorph (Homeomorph.addRight s₀),
      hE.surjective.comp (Homeomorph.addRight s₀).surjective, fun s => ?_, fun s t hst => ?_⟩
    · simp only [Function.comp_apply]
      rw [add_right_comm, hE.add_one]
    · obtain ⟨m, hm⟩ := hE.fiber _ _ hst
      exact ⟨m, by linarith⟩
  have hD1 : D (1 + s₀) = a + 2 := by rw [add_comm, hDf, hs₀, hfb]
  have hD0 : D (0 + s₀) = b := by rw [zero_add, hs₀]
  obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData (GammaLinkCircle.mk p₁ cs hcs hL) hE'
    (hdev.comp_reparam (continuous_add_const s₀)) (ρ := boostGammaP ζ) (fun s => by
      show linkCover p₁ θ (D (s + 1 + s₀)) = boostGammaP ζ • linkCover p₁ θ (D (s + s₀))
      rw [add_right_comm, hDf]; exact hf _)
  have hdd : ∀ s, Δ.d s = linkCover p₁ θ (D (s + s₀)) := fun s => congrFun hΔd s
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, D (s + s₀) ∈ Icc b (a + 2) := fun s hs =>
    ⟨hD0 ▸ hDm.monotone (by linarith [hs.1]), hD1 ▸ hDm.monotone (by linarith [hs.2])⟩
  refine ⟨L, inferInstance, _, Δ, hη, rfl, ?_, ?_, Or.inl ⟨?_, by rw [hΔh]; rfl⟩⟩
  · intro s hs s' hs' e
    rw [hdd, hdd] at e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 e
    have h1 := hmem s hs
    have h2 := hmem s' hs'
    have e1 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have e2 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have h0 : n = 0 := by
      have : (-1 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    rw [h0, Int.cast_zero, mul_zero, add_zero] at hn
    have := hDm.injective hn
    linarith
  · ext σ
    constructor
    · rintro ⟨s, hs, rfl⟩ φ hφ e
      rw [hdd] at e
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 ((hd φ).trans e.symm)
      have h1 := hmem s hs
      have h2 : T φ < b := hT hφ.1
      have h3 : a < T φ := hT hφ.2
      have e1 : (0 : ℝ) < n := by linarith [h1.1]
      have e2 : (n : ℝ) < 1 := by linarith [h1.2]
      have : (0 : ℤ) < n := by exact_mod_cast e1
      have : n < (1 : ℤ) := by exact_mod_cast e2
      omega
    · intro hσ
      obtain ⟨t₀, rfl⟩ := linkCover_surjective p₁ θ σ
      obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ a t₀
      generalize t₀ - 2 * (n : ℝ) = t at h1 h2 h3
      have hDc' : Continuous fun s => D (s + s₀) := hDc.comp (continuous_add_const s₀)
      rcases lt_or_ge t b with h4 | h4
      · rcases h1.eq_or_lt with h5 | h5
        · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
          rw [hdd, hD1, h3, ← h5]
          have := linkCover_add_two_mul p₁ θ a 1
          rwa [Int.cast_one, mul_one] at this
        · obtain ⟨φ, hφ, e⟩ := intermediate_value_Ioo' (by linarith : φ₁ ≤ φ₁ + ζ)
            hTc.continuousOn (show t ∈ Ioo (T (φ₁ + ζ)) (T φ₁) from ⟨h5, h4⟩)
          exact absurd (by rw [h3, ← e, hd]; rfl) (hσ φ hφ)
      · obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hDc'.continuousOn
          (show t ∈ Icc (D (0 + s₀)) (D (1 + s₀)) by rw [hD0, hD1]; exact ⟨h4, h2.le⟩)
        exact ⟨s, hs, by rw [hdd, h3]; exact congrArg _ e⟩
  · rw [hdd, hD0, hd]; rfl

end Existence

/-! ## 8. The symmetry of `𝒯` exchanging its two lines -/

section Flip

/-- The reflection `(θ, y) ↦ (π − θ, y)` of `ũAdS₃`, over `(x₀; t, y) ↦ (−x₀; t, y)`. -/
def adsTimeFlip : AdSCover 2 ≃ₜ AdSCover 2 where
  toFun w := AdSCover.mk (π - w.angle) w.space
  invFun w := AdSCover.mk (π - w.angle) w.space
  left_inv w := ext_iff'.2 ⟨by simp, rfl⟩
  right_inv w := ext_iff'.2 ⟨by simp, rfl⟩
  continuous_toFun := continuous_mk.comp
    ((continuous_const.sub continuous_angle).prodMk continuous_space)
  continuous_invFun := continuous_mk.comp
    ((continuous_const.sub continuous_angle).prodMk continuous_space)

theorem adsTimeFlip_apply (w : AdSCover 2) :
    adsTimeFlip w = AdSCover.mk (π - w.angle) w.space := rfl

theorem adsTimeFlip_involutive (w : AdSCover 2) : adsTimeFlip (adsTimeFlip w) = w :=
  adsTimeFlip.left_inv w

theorem adsCoverMap_adsTimeFlip (w : AdSCover 2) : adsCoverMap (adsTimeFlip w) =
    (-(adsCoverMap w).1, (adsCoverMap w).2) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show adsRad w.space * Real.cos (π - w.angle) = -(adsRad w.space * Real.cos w.angle)
    rw [Real.cos_pi_sub]; ring
  · show adsRad w.space * Real.sin (π - w.angle) = adsRad w.space * Real.sin w.angle
    rw [Real.sin_pi_sub]

theorem adsTimeFlip_mem_domain_iff (w : AdSCover 2) :
    adsTimeFlip w ∈ adsGeodDomain ↔ w ∈ adsGeodDomain := by
  rw [mem_adsGeodDomain_iff_time, mem_adsGeodDomain_iff_time, coe_adsCover, coe_adsCover,
    adsCoverMap_adsTimeFlip]
  show 0 < π - w.angle ∧ π - w.angle < π ∧ _ ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩

theorem adsRapidity_adsTimeFlip (w : AdSCover 2) : adsRapidity (adsTimeFlip w) = adsRapidity w := by
  unfold adsRapidity; rw [adsCoverMap_adsTimeFlip]; rfl

/-- The reflection commutes with `γ₀` on `E`. -/
theorem adsTimeFlip_adsBTZMap (ζ : ℝ) {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    adsTimeFlip (adsBTZMap ζ w) = adsBTZMap ζ (adsTimeFlip w) := by
  have hw' := (adsTimeFlip_mem_domain_iff w).2 hw
  refine eq_adsBTZMap_of_adsCover_eq ζ hw' ((adsTimeFlip_mem_domain_iff _).2 (adsBTZMap_mem ζ hw))
    (Subtype.ext ?_)
  show adsCoverMap (adsTimeFlip (adsBTZMap ζ w)) =
    ((adsBTZGamma ζ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap (adsTimeFlip w))
  rw [adsCoverMap_adsTimeFlip, adsCoverMap_adsTimeFlip, adsCoverMap_adsBTZMap ζ hw,
    adsBTZGamma_apply, adsBTZGamma_apply]

variable (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ)

/-- The reflection of `D̄`. -/
def adsClosureFlip : closure (adsBTZOther φ₁ ζ) ≃ₜ closure (adsBTZOther φ₁ ζ) :=
  adsTimeFlip.subtype fun w => by
    rw [mem_closure_adsBTZOther_iff φ₁ hζ, mem_closure_adsBTZOther_iff φ₁ hζ, not_iff_not]
    show w ∈ adsGeodDomain ∧ _ ↔ adsTimeFlip w ∈ adsGeodDomain ∧ _
    rw [adsTimeFlip_mem_domain_iff, adsRapidity_adsTimeFlip]

/-- **The symmetry of `𝒯`**: the homeomorphism `[(θ, y)] ↦ [(π − θ, y)]`. -/
def adsTachyonFlip : AdSTachyonSpace φ₁ ζ ≃ₜ AdSTachyonSpace φ₁ ζ where
  toEquiv := Quot.congr (adsClosureFlip φ₁ hζ).toEquiv fun x y => by
    show (_ ∧ _) ↔ (adsTimeFlip x ∈ adsBTZHalfPlane φ₁ ∧ adsTimeFlip y = adsBTZMap ζ (adsTimeFlip x))
    have h1 : adsTimeFlip x ∈ adsBTZHalfPlane φ₁ ↔ (x : AdSCover 2) ∈ adsBTZHalfPlane φ₁ := by
      show _ ∧ _ ↔ _ ∧ _
      rw [adsTimeFlip_mem_domain_iff, adsRapidity_adsTimeFlip]
    rw [h1]
    refine and_congr_right fun hx => ?_
    rw [← adsTimeFlip_adsBTZMap ζ hx.1, adsTimeFlip.injective.eq_iff]
  continuous_toFun := continuous_quot_lift _
    (continuous_quot_mk.comp (adsClosureFlip φ₁ hζ).continuous)
  continuous_invFun := continuous_quot_lift _
    (continuous_quot_mk.comp (adsClosureFlip φ₁ hζ).symm.continuous)

theorem adsTachyonFlip_mk (p : closure (adsBTZOther φ₁ ζ)) :
    ∃ h : adsTimeFlip p ∈ closure (adsBTZOther φ₁ ζ),
      adsTachyonFlip φ₁ hζ (AdSTachyonSpace.mk φ₁ ζ p) = AdSTachyonSpace.mk φ₁ ζ ⟨_, h⟩ :=
  ⟨(adsClosureFlip φ₁ hζ p).2, rfl⟩

/-- **The symmetry exchanges the two lines of `𝒯`**, abscissa by abscissa. It is covered by the
reflection `(x₀; t, y) ↦ (−x₀; t, y)` of `X₋₁`, which commutes with `γ₀`. -/
theorem adsTachyonFlip_line (b : ℝ) :
    adsTachyonFlip φ₁ hζ (AdSTachyonSpace.pastPt φ₁ hζ b) = AdSTachyonSpace.futurePt φ₁ hζ b ∧
      adsTachyonFlip φ₁ hζ (AdSTachyonSpace.futurePt φ₁ hζ b) = AdSTachyonSpace.pastPt φ₁ hζ b := by
  constructor
  · refine congrArg (AdSTachyonSpace.mk φ₁ ζ) (Subtype.ext (ext_iff'.2 ⟨?_, rfl⟩))
    show π - 0 = π; ring
  · refine congrArg (AdSTachyonSpace.mk φ₁ ζ) (Subtype.ext (ext_iff'.2 ⟨?_, rfl⟩))
    show π - π = 0; ring

end Flip

/-! ## 9. The statements in one piece, and the instance -/

/-- **The cone chart of `𝒯` along `c` (`η = 1`) and along `c₊` (`η = −1`), the link, its type and its
signs**, at the geodesic of record, for every `φ₁` and `ζ > 0`: a circle `L` at the direction `p` of `c`
with developing data `Δ` as in `GX.GammaLinkCircle.DevData.IsTachyonLine`, and an open embedding
`H : e(𝔢(L)) → 𝒯` such that
* its image is the open set `GX.adsTachyonNhd φ₁ ζ η`, which contains the whole line of `η` and no point
  of the other line;
* for `s` in the period `[0, 1]`, `H [[E s, t], r]` is the class of a point of `D̄` over
  `η Ξ(r (cos t p + sin t w(s)))`, on the sheet of the line;
* the point of abscissa `b` of the singular line goes to `[(arccos η, η b e₁)]`; the singular line goes
  onto the whole line, and only it goes there;
* for `θ` oriented, `L` is the link of the wedge `[a, b]` of the directions of `W`, from that of rapidity
  `φ₁ + ζ` to that of rapidity `φ₁`, glued by `B_ζ`; its lifted holonomy is `δ² g`, `g ≠ 1` with fixed
  points;
* `L` is **positive in the convention of record** and **negative, not positive, in the literal one**. -/
theorem adsTachyon_lineChart (φ₁ : ℝ) {ζ η : ℝ} (hζ : 0 < ζ) (hη : η = 1 ∨ η = -1) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (H : Susp (BiSusp L) → AdSTachyonSpace φ₁ ζ),
      Δ.IsTachyonLine φ₁ ζ η ∧
      (IsOpenEmbedding H ∧ range H = adsTachyonNhd φ₁ ζ η ∧
        adsTachyonLine φ₁ ζ η ⊆ range H ∧ Disjoint (adsTachyonLine φ₁ ζ (-η)) (range H)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ (t : Icc (0 : ℝ) π) (r : ℝ≥0),
        ∃ z : closure (adsBTZOther φ₁ ζ), H (Susp.mk (BiSusp.mk (Δ.E s) t, r)) =
            AdSTachyonSpace.mk φ₁ ζ z ∧
          adsCoverMap (z : AdSCover 2) =
            η • kStraight (-1) ((r : ℝ) • arcVec C.pt (Δ.vlift s) t) ∧
          |(z : AdSCover 2).angle - Real.arccos η| < π) ∧
      ((∀ b : ℝ, H (singLine L b) = AdSTachyonSpace.mk φ₁ ζ ⟨_, adsTachyonEdge_mem hη φ₁ hζ (η * b)⟩) ∧
        (∀ x, H x ∈ adsTachyonLine φ₁ ζ η ↔ x ∈ range (singLine L)) ∧
        H '' range (singLine L) = adsTachyonLine φ₁ ζ η) ∧
      (∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ →
        (∃ (a b : ℝ) (g : GammaP C.pt), a < b ∧ b < a + 1 ∧
          (g : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧ C.IsWedgeLink θ a b g ∧
          linkCover C.pt θ a = dirOf C.pt (adsRapidityVec η (φ₁ + ζ)) ∧
          linkCover C.pt θ b = dirOf C.pt (adsRapidityVec η φ₁)) ∧
        ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde),
          C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧ g ≠ 1) ∧
      C.HasType (.spacelike false 2) ∧ (C.IsSpacelikePositiveGlue ∧ C.IsPositiveGlue) ∧
      (C.IsSpacelikeNegative ∧ ¬ C.IsPositive) := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine φ₁ hη hζ
  have ho := isOpen_adsTachyonNhd hη φ₁ hζ
  have hr : range (fun x => (h.lineHomeo hζ x : AdSTachyonSpace φ₁ ζ)) = adsTachyonNhd φ₁ ζ η := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩; exact (h.lineHomeo hζ x).2
    · intro hz; exact ⟨(h.lineHomeo hζ).symm ⟨z, hz⟩, by simp⟩
  obtain ⟨s1, -, s2, ⟨s3, -, s4⟩, -⟩ := h.signs hζ
  refine ⟨L, inferInstance, C.nonempty, C, Δ, fun x => h.lineHomeo hζ x, h,
    ⟨ho.isOpenEmbedding_subtypeVal.comp (h.lineHomeo hζ).isOpenEmbedding, hr,
      by rw [hr]; exact adsTachyonLine_subset hη φ₁ hζ,
      by rw [hr]; exact disjoint_adsTachyonLine_neg hη φ₁ hζ⟩,
    fun s hs t r => ⟨_, h.lineHomeo_suspPt hζ (q := ((s, t), r)) hs,
      adsCoverMap_adsConeLift hη _, (adsConeLift_mem hη _).1⟩,
    ⟨h.lineHomeo_singLine hζ, h.lineHomeo_mem_line_iff hζ, h.lineHomeo_image_singLine hζ⟩,
    fun θ hθ => ⟨?_, ?_⟩, s1, s2, s3, s4⟩
  · obtain ⟨a, b, g, h1, h2, h3, h4, h5, h6, -⟩ := h.exists_isWedgeLink hζ hθ
    exact ⟨a, b, g, h1, h2, h3, h4, h5, h6⟩
  · obtain ⟨E, D, g, -, -, h1, h2, h3, -⟩ := h.exists_factor hζ hθ
    exact ⟨E, D, g, h1, h2, h3⟩

/-- **Both signs of both lines, in both conventions, in the names of the paper.** For every `φ₁` and
`ζ > 0` there are open embeddings `H : e(𝔢(L)) → 𝒯` and `H₊ : e(𝔢(L₊)) → 𝒯` taking the singular lines
onto `c` and onto `c₊`, `L` and `L₊` being space-like circles of degree `2`, and
* the link `L` of `c` is `IsPositiveGlue` (convention of record) and not `IsPositive` (literal);
* the link `L₊` of `c₊` is `IsPositiveGlue` (convention of record) and not `IsPositive` (literal).
By itself this statement is topological in `H` and `H₊`; what makes `L`, `L₊` the links of the lines are the
clauses of `GX.adsTachyon_lineChart` on the developed vectors, and
`GX.GammaLinkCircle.DevData.IsTachyonLine.lineHomeo_reads_ι₁`, `…lineHomeo_reads_ι₂`. -/
theorem adsTachyon_lines_signs (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    (∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (H : Susp (BiSusp L) → AdSTachyonSpace φ₁ ζ),
      Δ.IsTachyonLine φ₁ ζ 1 ∧ IsOpenEmbedding H ∧
      H '' range (singLine L) = AdSTachyonSpace.pastLine φ₁ ζ ∧
      C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (H : Susp (BiSusp L) → AdSTachyonSpace φ₁ ζ),
      Δ.IsTachyonLine φ₁ ζ (-1) ∧ IsOpenEmbedding H ∧
      H '' range (singLine L) = AdSTachyonSpace.futureLine φ₁ ζ ∧
      C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) := by
  constructor
  · obtain ⟨L, i1, i2, C, Δ, H, h, ⟨ho, -⟩, -, ⟨-, -, hl⟩, -, ht, hp, hn⟩ :=
      adsTachyon_lineChart φ₁ hζ (η := 1) (Or.inl rfl)
    rw [adsTachyonLine, if_pos rfl] at hl
    exact ⟨L, i1, i2, C, Δ, H, h, ho, hl, ht, hp.2, hn.2⟩
  · obtain ⟨L, i1, i2, C, Δ, H, h, ⟨ho, -⟩, -, ⟨-, -, hl⟩, -, ht, hp, hn⟩ :=
      adsTachyon_lineChart φ₁ hζ (η := -1) (Or.inr rfl)
    rw [adsTachyonLine, if_neg (by norm_num)] at hl
    exact ⟨L, i1, i2, C, Δ, H, h, ho, hl, ht, hp.2, hn.2⟩

/-- **Instance** (`φ₁ = 0`, `ζ = 1`, both signs `η`). There are data `Δ` for the line of `η`, of positive
link in the convention of record and not in the literal one; the point of abscissa `2` of the singular line
goes to the class of `(arccos η, 2η e₁)`; a point of `e(𝔢(L))` off the singular line goes to the class of the
point `w` of `P₁` over `(3η/5; 4/5; 0, 0) = η Ξ(η; 0, 0)`, which is also the class of the other point
`γ₀ w` of `P₂`; and another goes to the class of the point `v` of `D`, outside `E`, over
`(3η/5; −4/5; 0, 0) = η Ξ(−η; 0, 0)`. -/
theorem adsTachyon_lineChart_instance {η : ℝ} (hη : η = 1 ∨ η = -1) :
    ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L)
      (Δ : C.DevData) (h : Δ.IsTachyonLine 0 1 η),
      (C.HasType (.spacelike false 2) ∧ C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
      (∃ hp : (AdSCover.mk (Real.arccos η) ((η * 2) • eSp 0) : AdSCover 2) ∈
          closure (adsBTZOther 0 1),
        (h.lineHomeo one_pos (singLine L 2) : AdSTachyonSpace 0 1) =
          AdSTachyonSpace.mk 0 1 ⟨_, hp⟩) ∧
      (∃ x ∉ range (singLine L), ∃ w w' : closure (adsBTZOther 0 1),
        adsCoverMap (w : AdSCover 2) = (3 * η / 5, (4 / 5, 0)) ∧
        (w : AdSCover 2) ∈ adsBTZHalfPlane 0 ∧ (w' : AdSCover 2) = adsBTZMap 1 w ∧
        (w' : AdSCover 2) ∈ adsBTZHalfPlane (0 + 1) ∧ w ≠ w' ∧
        (h.lineHomeo one_pos x : AdSTachyonSpace 0 1) = AdSTachyonSpace.mk 0 1 w ∧
        (h.lineHomeo one_pos x : AdSTachyonSpace 0 1) = AdSTachyonSpace.mk 0 1 w') ∧
      ∃ x ∉ range (singLine L), ∃ v : closure (adsBTZOther 0 1),
        adsCoverMap (v : AdSCover 2) = (3 * η / 5, (-4 / 5, 0)) ∧
        (v : AdSCover 2) ∈ adsBTZOther 0 1 ∧ (v : AdSCover 2) ∉ adsGeodDomain ∧
        (h.lineHomeo one_pos x : AdSTachyonSpace 0 1) = AdSTachyonSpace.mk 0 1 v := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isTachyonLine 0 hη one_pos
  haveI := C.nonempty
  have hs := adsBTZ_sign_mul_self hη
  obtain ⟨s1, -, s2, s3, -⟩ := h.signs one_pos
  -- the point of the chart over a vector `(x; 0, 0)`, `x = ±η`
  have hpt : ∀ x : ℝ, x * x = 1 → ((x, 0) : 𝕄) ∉ adsWedgeVec 0 1 η →
      ∃ z ∉ range (singLine L), ∃ v : closure (adsBTZOther 0 1),
        (v : AdSCover 2) = adsConeLift η (x, 0) ∧
        adsCoverMap (v : AdSCover 2) = (3 * η / 5, (4 / 5 * (η * x), 0)) ∧
        (h.lineHomeo one_pos z : AdSTachyonSpace 0 1) = AdSTachyonSpace.mk 0 1 v := by
    intro x hx hw
    obtain ⟨s, hs', t, r, e⟩ := h.exists_suspDev_eq hw
    have hx0 : x ≠ 0 := fun h0 => by rw [h0] at hx; norm_num at hx
    have hH := h.lineHomeo_suspPt one_pos (q := ((s, t), r)) hs'
    have hv := (adsConeLift_mem_closure_other_iff hη 0 one_pos (x, 0)).2 hw
    have e2 : adsTachyonConeClass h.sign 0 one_pos (h.suspDev_notMem (q := ((s, t), r)) hs') =
        AdSTachyonSpace.mk 0 1 ⟨_, hv⟩ :=
      congrArg (AdSTachyonSpace.mk 0 1) (Subtype.ext (congrArg (adsConeLift η) e))
    refine ⟨Δ.suspPt ((s, t), r), fun hz => ?_, ⟨_, hv⟩, rfl, ?_, hH.trans e2⟩
    · have h1 := (h.lineHomeo_mem_line_iff one_pos _).2 hz
      rw [hH, e2, ← range_adsTachyonLinePt hη 0 one_pos] at h1
      obtain ⟨b, hb⟩ := h1
      have hl : (AdSCover.mk (Real.arccos η) (b • eSp 0) : AdSCover 2) ∈
          adsInstLift ∪ adsConjGeod adsInstLift := by
        have := (adsConeLift_mem_lines_iff hη ((η * b) • (p₁ : 𝕄))).2
          ((tpMk_eq_zero_iff p₁).2 ⟨_, rfl⟩)
        rwa [adsConeLift_smul_pt hη, ← mul_assoc, hs, one_mul] at this
      have h2 := (AdSTachyonSpace.mk_eq_mk_iff_of_mem_line 0 one_pos hl _).1 hb
      have h3 : adsConeLift η (x, 0) ∈ adsInstLift ∪ adsConjGeod adsInstLift := by
        have h4 : AdSCover.mk (Real.arccos η) (b • eSp 0) = adsConeLift η (x, 0) :=
          congrArg Subtype.val h2
        rw [← h4]; exact hl
      exact tpMk_ne_zero_of_fst (u := (x, 0)) hx0 ((adsConeLift_mem_lines_iff hη _).1 h3)
    · show adsCoverMap (adsConeLift η (x, 0)) = _
      have hQ : -1 * Causal.Flat.minkQ ((x, 0) : 𝕄) = 1 := by
        rw [minkQ_two]
        show -1 * (-x ^ 2 + (0 : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
          (0 : EuclideanSpace ℝ (Fin 2)) 1 ^ 2) = 1
        simp only [PiLp.zero_apply]
        linear_combination hx
      rw [adsCoverMap_adsConeLift hη]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show η * kStrX (-1 * Causal.Flat.minkQ ((x, 0) : 𝕄)) = 3 * η / 5
        rw [hQ, kStrX_of_pos one_pos]; ring
      · show η * (kStrM (-1 * Causal.Flat.minkQ ((x, 0) : 𝕄)) * x) = 4 / 5 * (η * x)
        rw [hQ, kStrM_of_pos one_pos]; ring
      · show η • (kStrM _ • (0 : EuclideanSpace ℝ (Fin 2))) = 0
        simp
  have hu : ((η, 0) : 𝕄) = adsRapidityVec η 0 := by
    refine Prod.ext ?_ ?_
    · show η = η * Real.cosh 0; simp
    · show (0 : EuclideanSpace ℝ (Fin 2)) = (η * Real.sinh 0) • eSp 1; simp
  have hut : |((η, 0) : 𝕄).2 1| < η * ((η, 0) : 𝕄).1 := hu ▸ adsRapidityVec_timelike hη 0
  have hur : adsVecRapidity ((η, 0) : 𝕄) = 0 := hu ▸ adsVecRapidity_vec hη 0
  refine ⟨L, inferInstance, inferInstance, C, Δ, h, ⟨s1, s2.2, s3.2.2⟩,
    ⟨_, h.lineHomeo_singLine one_pos 2⟩, ?_, ?_⟩
  · obtain ⟨x, hx, w, hw, hwc, hxw⟩ := hpt η hs (fun h' => by
      have := h'.2.1; rw [hur] at this; exact lt_irrefl _ this)
    have hP₁ : (w : AdSCover 2) ∈ adsBTZHalfPlane 0 := by
      rw [hw]
      exact ⟨(adsConeLift_mem_domain_iff hη _).2 hut, by rw [adsRapidity_adsConeLift hη hut, hur]⟩
    have hP₂ : adsBTZMap 1 (w : AdSCover 2) ∈ adsBTZHalfPlane (0 + 1) :=
      ⟨adsBTZMap_mem _ hP₁.1, by rw [adsRapidity_adsBTZMap _ hP₁.1, hP₁.2]⟩
    have hw' := adsBTZHalfPlane_subset_closure_other 0 one_pos (Or.inr hP₂)
    refine ⟨x, hx, w, ⟨_, hw'⟩, by rw [hwc, hs, mul_one], hP₁, rfl, hP₂, fun he => ?_, hxw,
      hxw.trans ((AdSTachyonSpace.mk_eq_mk_iff 0 one_pos _ _).2 (Or.inr (Or.inl ⟨hP₁, rfl⟩)))⟩
    have h1 := congrArg (fun z : closure (adsBTZOther 0 1) => adsRapidity (z : AdSCover 2)) he
    simp only [hP₁.2, hP₂.2] at h1
    norm_num at h1
  · have hnt : ¬ |((-η, 0) : 𝕄).2 1| < η * ((-η, 0) : 𝕄).1 := by
      intro h'
      have h1 := (abs_nonneg _).trans_lt h'
      have h2 : (0 : ℝ) < η * -η := h1
      linarith
    obtain ⟨x, hx, v, hv, hvc, hxv⟩ := hpt (-η) (by linarith) (fun h' => hnt h'.1)
    have hvE : (v : AdSCover 2) ∉ adsGeodDomain := by
      rw [hv, adsConeLift_mem_domain_iff hη]; exact hnt
    have hvl : (v : AdSCover 2) ∉ adsInstLift ∪ adsConjGeod adsInstLift := by
      rw [hv, adsConeLift_mem_lines_iff hη]
      exact tpMk_ne_zero_of_fst (u := (-η, 0)) (show -η ≠ 0 by
        rcases hη with rfl | rfl <;> norm_num)
    refine ⟨x, hx, v, ?_, ?_, hvE, hxv⟩
    · rw [hvc]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show 4 / 5 * (η * -η) = -4 / 5
      linear_combination (-4 / 5) * hs
    · have h1 := (closure_adsBTZOther_eq 0 one_pos).subset v.2
      rcases h1 with ((h1 | h1) | h1) | h1
      · exact h1
      · exact absurd h1.1 hvE
      · exact absurd h1.1 hvE
      · exact absurd h1 hvl

end GX
