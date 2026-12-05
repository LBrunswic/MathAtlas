import GX.Lorentz.HypConeBall
import GX.BBS.SingularLines

/-!
# BBS § 7, small balls about a regular point of a hyperbolic cone surface are discs: the boosts of `S_n` centring a point of the upper sheet, apex-ball charts, and small discs at every point of a hyperbolic cone surface of record

Target `T-bbs-s7-regular-ball` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N47 § 4, last item). No ledger label of `colI_v1.tex` is certified here
and nothing is marked: with `GX.Lorentz.HypConeBall` (cone points) this is the two-dimensional input,
at every point of the surface, of « $U$ is topologically a ball » and « $\partial_\pm C$ is a
spacelike disk » in `bbsdef:singular_spacetime_homeomorphic_neighborhood` (l.3019–3029), and of the
fundamental family of `bbsrem:itemize_spacelike_slice_through` (l.3031–3036).
**0 `sorry`**, standard axioms only.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A
> neighborhood $U$ of $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball;
> […] $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; (`colI_v1.tex` l.3019–3025)

> At a regular point the same holds through the chart into the upper sheet, but it needs balls of
> `S_n` about an arbitrary point. They are transported to the apex of `HypPlaneCone (2π)` by an
> element of `G_n` and `hypPlaneInv`. (N47 § 4, **[r]**)

## Main declarations

* **(i) Local isometries carry balls**: `GX.exists_ball_image_eq_ball_of_dist_eq` (an open partial
  homeomorphism isometric on a neighbourhood of `x` maps every `ball x R`, `R ≤ R₀`, onto
  `ball (χ x) R`), metric spaces in general.
* **(ii) The boost centring `z ∈ hypUpper`**: `GX.hypSnBoost z hz ∈ G_n`, the translation `R_μ` of
  `GX.kTrLin` (strict, `GX.BBS.SingularLines`) along `P = (0, y_z)` with `μ = 1/(1 + z₀)`
  (`D = 2/(1 + z₀) > 0`), fixing `n`; **`GX.hypSnBoost_smul_self`**: it sends `z` to `(1, 0, 0)`
  `= hypPlaneEmb apex`; `G_n` preserves `kPolar` and `hypSnDist` (`GX.kPolar_hypGn_smul`,
  `GX.hypSnDist_hypGn_smul`); the boost keeps the upper sheet (`GX.hypSnBoost_smul_mem_hypUpper`,
  through `GX.one_le_kPolar_of_mem_hypUpper`); **`G_n` is transitive on the upper sheet**
  (`GX.exists_hypGn_smul_eq`). The centring chart `GX.hypSnCentre z hz : S_n → HypPlaneCone (2π)`
  (`z ↦ apex`, isometric on `hypUpper`, `GX.dist_hypSnCentre`).
* **(iii) Apex-ball charts** `GX.IsApexBallChart x χ R₀` (`IsConeBallChart` without the isomorphism
  clause; a cone-ball chart is one, `…IsConeBallChart.isApexBallChart`); its balls are discs
  (`GX.IsApexBallChart.ball_homeomorph_complex`); an upper chart isometric near `x` gives one onto
  `HypPlaneCone (2π)` (`GX.exists_isApexBallChart_of_upperChart`).
* **(iv) Regular points**: **`GX.HypConeStructure.exists_isApexBallChart_of_notMem_sing`** and
  **`GX.HypConeStructure.exists_ball_homeomorph_complex_of_notMem_sing`**: for `A : HypConeStructure S`,
  `A.IsConeMetric`, `x ∉ A.sing`, some `R₀ > 0` has `ball x R ≃ₜ ℂ` for every `R ∈ (0, R₀]`, whichever
  disjunct of `IsConeMetric` holds at `x` (an atlas chart, upper by the field `upper`; or a cone
  chart at a non-apex point, followed by a sector chart). **Every point**:
  `GX.HypConeStructure.exists_isApexBallChart`, `GX.HypConeStructure.forall_exists_ball_homeomorph_complex`.
* **Instances**: `GX.isConeMetric_hypPlaneUpperStructure` (new: the upper plane's metric is
  compatible); `GX.exists_ball_homeomorph_complex_regular_instances` (every point of
  `hypPlaneUpperStructure`, every non-apex point of `selfConeStructure θ`, and the point of radius `1`
  of `HypPlaneCone π` is regular); `GX.HypPlaneCone.isApexBallChart_refl` (the definition inhabited).

## Hypothesis checklist

| the note (N47 § 4) / the paper | here |
|---|---|
| a hyperbolic cone surface of record | ✓ `A : HypConeStructure S` (the field `upper` is used: the boost argument needs the upper sheet) |
| its metric compatible | ✓ `A.IsConeMetric` (`[MetricSpace S]`) |
| `x` a regular point | ✓ `x ∉ A.sing`; and every point in `forall_exists_ball_homeomorph_complex` |
| « for `δ` small » | ✓ an `R₀ > 0`, every `R ∈ (0, R₀]`, one chart for all |
| « topologically a disk » in dimension 2 | ✓ read `≃ₜ ℂ` |

## SCOPE (disclosed)

* Only the surface layer. The three-dimensional cylinder `U ≃ₜ ℝ³` and the slices `S±` are
  `T-bbs-s7-static-cylinder` and `T-bbs-s7-cylindrical`.
* The unoriented layer is not treated at regular points: an atlas chart into the lower sheet would
  need the antipodal map first (`GX.hypSnNeg`); the structures of record are upper.
* Transitivity is proved on the upper sheet only, which is all the route uses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.HypConeBall`, `GX.BBS.SingularLines` (DEC-33).
-/

noncomputable section

namespace GX

open Set Real Metric Topology Filter

/-! ## 1. Balls carried by a local isometry -/

/-- **An open partial homeomorphism isometric on a neighbourhood `V` of `x`** maps every small
ball about `x` onto the ball of the same radius about the image (one radius `R₀` for all). -/
theorem exists_ball_image_eq_ball_of_dist_eq {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (χ : OpenPartialHomeomorph X Y) {x : X} {V : Set X} (hV : V ∈ 𝓝 x) (hVχ : V ⊆ χ.source)
    (hdist : ∀ a ∈ V, ∀ b ∈ V, dist a b = dist (χ a) (χ b)) :
    ∃ R₀ > 0, ball x R₀ ⊆ V ∧ ∀ R ≤ R₀, χ '' ball x R = ball (χ x) R := by
  have hxV : x ∈ V := mem_of_mem_nhds hV
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.1 hV
  have himg : χ '' ball x r₁ ∈ 𝓝 (χ x) := χ.image_mem_nhds (hVχ hxV) (ball_mem_nhds x hr₁)
  obtain ⟨r₂, hr₂, hr₂img⟩ := Metric.mem_nhds_iff.1 himg
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hr₁V,
    fun R hR => ?_⟩
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hyV : y ∈ V := hr₁V (ball_subset_ball (hR.trans (min_le_left _ _)) hy)
    rw [mem_ball, ← hdist y hyV x hxV]
    exact hy
  · intro hw
    obtain ⟨y, hy, rfl⟩ := hr₂img (ball_subset_ball (hR.trans (min_le_right _ _)) hw)
    have hyV : y ∈ V := hr₁V hy
    refine ⟨y, ?_, rfl⟩
    rw [mem_ball, hdist y hyV x hxV]
    exact hw

/-! ## 2. The boost of `S_n` centring a point of the upper sheet -/

/-- The direction `P = (0, y_z)` of the boost centring `z = (z₀, 0, y_z)`. -/
def hypSnBoostDir (z : HypSn) : Causal.Minkowski 2 := (0, (z : KAmb 2).2.2)

/-- The parameter `μ = 1/(1 + z₀)` of the boost centring `z`. -/
def hypSnBoostParam (z : HypSn) : ℝ := 1 / (1 + (z : KAmb 2).1)

theorem minkQ_hypSnBoostDir (z : HypSn) :
    Causal.Flat.minkQ (hypSnBoostDir z) = (z : KAmb 2).1 ^ 2 - 1 := by
  obtain ⟨-, hn⟩ := mem_hypSnSet_iff.1 z.2
  simp only [Causal.Flat.minkQ, hypSnBoostDir]
  linarith

theorem kTrD_hypSnBoost {z : HypSn} (hz : z ∈ hypUpper) :
    kTrD (-1) (hypSnBoostDir z) (hypSnBoostParam z) = 2 / (1 + (z : KAmb 2).1) := by
  have h1 := one_le_fst_of_mem_hypUpper hz
  rw [kTrD, minkQ_hypSnBoostDir, hypSnBoostParam]
  have : (1 + (z : KAmb 2).1) ≠ 0 := by linarith
  field_simp
  ring

theorem kTrD_hypSnBoost_pos {z : HypSn} (hz : z ∈ hypUpper) :
    0 < kTrD (-1) (hypSnBoostDir z) (hypSnBoostParam z) := by
  have h1 := one_le_fst_of_mem_hypUpper hz
  rw [kTrD_hypSnBoost hz]
  exact div_pos two_pos (by linarith)

/-- **The boost centring `z`**, an element of `G_n`: the translation `R_μ` of `GX.kTrLin` along
the direction `(0, y_z)`, `μ = 1/(1 + z₀)`, which fixes the normal `n`. -/
def hypSnBoost (z : HypSn) (hz : z ∈ hypUpper) : hypGn :=
  ⟨kTrEquiv (-1) (hypSnBoostDir z) (hypSnBoostParam z) (kTrD_hypSnBoost_pos hz).ne',
    kTrEquiv_mem_kGroup (kTrD_hypSnBoost_pos hz), by
      show kTrLin (-1) (hypSnBoostDir z) (hypSnBoostParam z) adsNormalVec = adsNormalVec
      simp [kTrLin_apply, adsNormalVec, hypSnBoostDir, Causal.Flat.minkB]⟩

theorem hypPlaneEmb_apex_coe : (hypPlaneEmb HypPlaneCone.apex : KAmb 2) = kBase 2 := by
  rw [HypPlaneCone.apex, hypPlaneEmb_mk]
  simp [hypPlanePt, kBase]

/-- **The boost sends `z` to the base point** `(1, 0, 0)`, the image of the apex. -/
theorem hypSnBoost_smul_self {z : HypSn} (hz : z ∈ hypUpper) :
    hypSnBoost z hz • z = hypPlaneEmb HypPlaneCone.apex := by
  have h1 := one_le_fst_of_mem_hypUpper hz
  obtain ⟨ht, hn⟩ := mem_hypSnSet_iff.1 z.2
  apply Subtype.ext
  rw [hypGn_smul_coe, hypPlaneEmb_apex_coe]
  show kTrLin (-1) (hypSnBoostDir z) (hypSnBoostParam z) (z : KAmb 2) = kBase 2
  have hB : Causal.Flat.minkB (hypSnBoostDir z) (z : KAmb 2).2 = (z : KAmb 2).1 ^ 2 - 1 := by
    simp only [Causal.Flat.minkB, hypSnBoostDir, zero_mul, neg_zero, zero_add,
      real_inner_self_eq_norm_sq]
    linarith
  have hne : (1 + (z : KAmb 2).1) ≠ 0 := by linarith
  have hc : 1 + -(2 * hypSnBoostParam z / kTrD (-1) (hypSnBoostDir z) (hypSnBoostParam z)) *
      ((z : KAmb 2).1 + -1 * hypSnBoostParam z * ((z : KAmb 2).1 ^ 2 - 1)) = 0 := by
    rw [kTrD_hypSnBoost hz, hypSnBoostParam]
    field_simp
    ring
  rw [kTrLin_apply, hB, minkQ_hypSnBoostDir]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (z : KAmb 2).1 + 2 * -1 * hypSnBoostParam z /
        kTrD (-1) (hypSnBoostDir z) (hypSnBoostParam z) *
        ((z : KAmb 2).1 ^ 2 - 1 - ((z : KAmb 2).1 ^ 2 - 1) * hypSnBoostParam z * (z : KAmb 2).1) = 1
    rw [kTrD_hypSnBoost hz, hypSnBoostParam]
    field_simp
    ring
  · show (z : KAmb 2).2.1 + _ * (0 : ℝ) = 0
    rw [ht, mul_zero, add_zero]
  · show (z : KAmb 2).2.2 + _ • (z : KAmb 2).2.2 = 0
    have e : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)), y + c • y = (1 + c) • y := fun c y => by
      rw [add_smul, one_smul]
    rw [e, hc, zero_smul]

/-- **`G_n` preserves the polar form** of `S_n`. -/
theorem kPolar_hypGn_smul (g : hypGn) (a b : HypSn) :
    kPolar (-1) ((g • a : HypSn) : KAmb 2) (g • b : HypSn) = kPolar (-1) (a : KAmb 2) b := by
  rw [hypGn_smul_coe, hypGn_smul_coe]
  have h := kPolar_map (g := ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)) g.2.1.1 a b
  simpa using h

/-- **`G_n` preserves the distance** `GX.hypSnDist`. -/
theorem hypSnDist_hypGn_smul (g : hypGn) (a b : HypSn) :
    hypSnDist (g • a) (g • b) = hypSnDist a b := by
  rw [hypSnDist, hypSnDist, kPolar_hypGn_smul]

/-- On the upper sheet, `⟨a, b⟩ = cosh d ≥ 1`. -/
theorem one_le_kPolar_of_mem_hypUpper {a b : HypSn} (ha : a ∈ hypUpper) (hb : b ∈ hypUpper) :
    1 ≤ kPolar (-1) (a : KAmb 2) b := by
  have e := kPolar_hypPlaneEmb (hypPlaneInv a) (hypPlaneInv b)
  rw [hypPlaneEmb_hypPlaneInv ha, hypPlaneEmb_hypPlaneInv hb] at e
  rw [e]
  exact one_le_cosh _

/-- **The boost centring a point of the upper sheet keeps the upper sheet**:
`(g w)₀ = ⟨g z, g w⟩ = ⟨z, w⟩ ≥ 1`. -/
theorem hypSnBoost_smul_mem_hypUpper {z : HypSn} (hz : z ∈ hypUpper) {w : HypSn}
    (hw : w ∈ hypUpper) : hypSnBoost z hz • w ∈ hypUpper := by
  have h := kPolar_hypGn_smul (hypSnBoost z hz) z w
  rw [hypSnBoost_smul_self hz, hypPlaneEmb_apex_coe, kPolar_kBase] at h
  show 0 < ((hypSnBoost z hz • w : HypSn) : KAmb 2).1
  rw [h]
  linarith [one_le_kPolar_of_mem_hypUpper hz hw]

/-- **`G_n` is transitive on the upper sheet**: `g = R_w⁻¹ R_z` sends `z` to `w`. -/
theorem exists_hypGn_smul_eq {z w : HypSn} (hz : z ∈ hypUpper) (hw : w ∈ hypUpper) :
    ∃ g : hypGn, g • z = w := by
  refine ⟨(hypSnBoost w hw)⁻¹ * hypSnBoost z hz, ?_⟩
  rw [mul_smul, hypSnBoost_smul_self hz, ← hypSnBoost_smul_self hw, inv_smul_smul]

/-- **The centring chart** of `z ∈ hypUpper`: the boost, then the inverse of
`GX.hypPlaneOPH`, an open partial homeomorphism `S_n → HypPlaneCone (2π)` sending `z` to the apex,
defined on the upper sheet and isometric there. -/
def hypSnCentre (z : HypSn) (hz : z ∈ hypUpper) :
    OpenPartialHomeomorph HypSn (HypPlaneCone (2 * π)) :=
  (Homeomorph.smul (hypSnBoost z hz)).toOpenPartialHomeomorph.trans hypPlaneOPH.symm

theorem hypSnCentre_apply {z : HypSn} (hz : z ∈ hypUpper) (w : HypSn) :
    hypSnCentre z hz w = hypPlaneInv (hypSnBoost z hz • w) := rfl

theorem hypUpper_subset_hypSnCentre_source {z : HypSn} (hz : z ∈ hypUpper) :
    hypUpper ⊆ (hypSnCentre z hz).source := fun w hw => by
  rw [hypSnCentre, OpenPartialHomeomorph.trans_source]
  exact ⟨trivial, hypSnBoost_smul_mem_hypUpper hz hw⟩

theorem hypSnCentre_self {z : HypSn} (hz : z ∈ hypUpper) :
    hypSnCentre z hz z = HypPlaneCone.apex := by
  rw [hypSnCentre_apply, hypSnBoost_smul_self hz, hypPlaneInv_hypPlaneEmb]

/-- **The centring chart is isometric on the upper sheet.** -/
theorem dist_hypSnCentre {z : HypSn} (hz : z ∈ hypUpper) {a b : HypSn} (ha : a ∈ hypUpper)
    (hb : b ∈ hypUpper) : dist (hypSnCentre z hz a) (hypSnCentre z hz b) = hypSnDist a b := by
  rw [hypSnCentre_apply, hypSnCentre_apply,
    dist_hypPlaneInv (hypSnBoost_smul_mem_hypUpper hz ha) (hypSnBoost_smul_mem_hypUpper hz hb),
    kPolar_hypGn_smul, hypSnDist]

/-! ## 3. Apex-ball charts -/

/-- **An apex-ball chart** at `x` of radius `R₀`: a chart `χ` onto the model cone of angle `α`,
`x ↦ apex`, isometric on `ball x R₀ ⊆ χ.source`, mapping every `ball x R`, `R ≤ R₀`, onto
`ball apex R`. It is `GX.UnorientedHypConeStructure.IsConeBallChart` without the isomorphism
clause, so it makes sense at a regular point (with `α = 2π`). -/
def IsApexBallChart {S : Type*} [MetricSpace S] (x : S) {α : ℝ}
    (χ : OpenPartialHomeomorph S (HypPlaneCone α)) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧ χ x = HypPlaneCone.apex ∧ ball x R₀ ⊆ χ.source ∧
    (∀ a ∈ ball x R₀, ∀ b ∈ ball x R₀, dist a b = dist (χ a) (χ b)) ∧
      ∀ R ≤ R₀, χ '' ball x R = ball HypPlaneCone.apex R

namespace IsApexBallChart

variable {S : Type*} [MetricSpace S] {x : S} {α : ℝ} {χ : OpenPartialHomeomorph S (HypPlaneCone α)}
  {R₀ : ℝ}

/-- **The balls of an apex-ball chart are discs**: `ball x R ≃ₜ ℂ`, `0 < R ≤ R₀`. -/
theorem ball_homeomorph_complex [Fact (0 < α)] (h : IsApexBallChart x χ R₀) {R : ℝ} (hR : 0 < R)
    (hRR₀ : R ≤ R₀) : Nonempty (ball x R ≃ₜ ℂ) :=
  ⟨(χ.homeomorphOfImageSubsetSource ((ball_subset_ball hRR₀).trans h.2.2.1) (h.2.2.2.2 R hRR₀)).trans
    (HypPlaneCone.ballApexHomeoComplex hR)⟩

end IsApexBallChart

/-- A cone-ball chart is an apex-ball chart. -/
theorem UnorientedHypConeStructure.IsConeBallChart.isApexBallChart {S : Type*} [MetricSpace S]
    {A : UnorientedHypConeStructure S} {x : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} {R₀ : ℝ} (h : A.IsConeBallChart x φ R₀) :
    IsApexBallChart x φ R₀ :=
  ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **An upper chart isometric near `x` gives an apex-ball chart at `x`** (angle `2π`): compose
with the centring chart of `e x`. -/
theorem exists_isApexBallChart_of_upperChart {S : Type*} [MetricSpace S]
    (e : OpenPartialHomeomorph S HypSn) {x : S} {V : Set S} (hV : V ∈ 𝓝 x) (hVe : V ⊆ e.source)
    (hup : ∀ a ∈ V, e a ∈ hypUpper) (hdist : ∀ a ∈ V, ∀ b ∈ V, dist a b = hypSnDist (e a) (e b)) :
    ∃ (χ : OpenPartialHomeomorph S (HypPlaneCone (2 * π))) (R₀ : ℝ), IsApexBallChart x χ R₀ := by
  have hxV : x ∈ V := mem_of_mem_nhds hV
  have hz := hup x hxV
  set χ := e.trans (hypSnCentre (e x) hz) with hχ
  have hVχ : V ⊆ χ.source := fun a ha => by
    rw [hχ, OpenPartialHomeomorph.trans_source]
    exact ⟨hVe ha, hypUpper_subset_hypSnCentre_source hz (hup a ha)⟩
  have hχa : ∀ a, χ a = hypSnCentre (e x) hz (e a) := fun a => rfl
  have hdχ : ∀ a ∈ V, ∀ b ∈ V, dist a b = dist (χ a) (χ b) := fun a ha b hb => by
    rw [hχa, hχa, dist_hypSnCentre hz (hup a ha) (hup b hb), hdist a ha b hb]
  have hχx : χ x = HypPlaneCone.apex := by rw [hχa, hypSnCentre_self]
  obtain ⟨R₀, hR₀, hsub, himg⟩ := exists_ball_image_eq_ball_of_dist_eq χ hV hVχ hdχ
  refine ⟨χ, R₀, hR₀, hχx, hsub.trans hVχ,
    fun a ha b hb => hdχ a (hsub ha) b (hsub hb), fun R hR => ?_⟩
  rw [himg R hR, hχx]

/-! ## 4. Small balls about a regular point -/

namespace HypConeStructure

variable {S : Type*} [MetricSpace S]

open HypPlaneCone in
/-- **Every regular point of a hyperbolic cone surface of record with a compatible metric has an
apex-ball chart** onto `HypPlaneCone (2π)`: through an atlas chart (in the upper sheet by the field
`upper`), or through a cone chart at a non-apex point followed by a sector chart. -/
theorem exists_isApexBallChart_of_notMem_sing (A : HypConeStructure S) (hA : A.IsConeMetric)
    {x : S} (hx : x ∉ A.sing) :
    ∃ (χ : OpenPartialHomeomorph S (HypPlaneCone (2 * π))) (R₀ : ℝ), IsApexBallChart x χ R₀ := by
  obtain ⟨V, hV, h⟩ := hA x
  have hxV : x ∈ V := mem_of_mem_nhds hV
  rcases h with ⟨e, he, hVe, hdist⟩ | ⟨α, hα, φ, hVφ, hiso, hdist⟩
  · exact exists_isApexBallChart_of_upperChart e hV hVe
      (fun a ha => A.upper e he a (hVe ha)) hdist
  · have hφx : φ x ≠ apex := fun h =>
      hx ((hiso.1 x (hVφ hxV)).1 (show φ x ∈ ({apex} : Set (HypPlaneCone α)) from h))
    have hr : 0 < rad (φ x) :=
      lt_of_le_of_ne (rad_nonneg _) (fun h => hφx (rad_eq_zero.1 h.symm))
    have hαpos : 0 < α := hα.out
    have hδ : 0 < min (α / 4) (π / 2) := lt_min (by linarith) (by linarith [pi_pos])
    set sc := hypSectorChart α (angRep α (HypPlaneCone.dirOf (φ x))) (min (α / 4) (π / 2))
      (min_le_left _ _) (min_le_right _ _) with hsc
    set V' := V ∩ φ ⁻¹' sector α (angRep α (HypPlaneCone.dirOf (φ x))) (min (α / 4) (π / 2)) with hV'
    have hV'n : V' ∈ 𝓝 x :=
      inter_mem hV ((φ.continuousAt (hVφ hxV)).preimage_mem_nhds
        ((isOpen_sector _ _).mem_nhds (mem_sector_self hr hδ)))
    refine exists_isApexBallChart_of_upperChart (φ.trans sc) hV'n (fun a ha => ?_)
      (fun a _ => ?_) (fun a ha b hb => ?_)
    · rw [OpenPartialHomeomorph.trans_source, hsc, hypSectorChart_source]
      exact ⟨hVφ ha.1, ha.2⟩
    · show sc (φ a) ∈ hypUpper
      rw [hsc, hypSectorChart_apply]
      exact hypPlaneEmb_fst_pos _
    · show dist a b = hypSnDist (sc (φ a)) (sc (φ b))
      rw [hsc, hypSnDist_hypSectorChart ha.2 hb.2]
      exact hdist a ha.1 b hb.1

/-- **Small balls about a regular point are discs** (N47 § 4, last item): for a hyperbolic cone
structure of record with a compatible metric and `x ∉ A.sing`, some `R₀ > 0` has
`ball x R ≃ₜ ℂ` for every `R ∈ (0, R₀]`. -/
theorem exists_ball_homeomorph_complex_of_notMem_sing (A : HypConeStructure S)
    (hA : A.IsConeMetric) {x : S} (hx : x ∉ A.sing) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ) := by
  haveI : Fact (0 < 2 * π) := ⟨by positivity⟩
  obtain ⟨χ, R₀, h⟩ := A.exists_isApexBallChart_of_notMem_sing hA hx
  exact ⟨R₀, h.1, fun R hR hRR₀ => h.ball_homeomorph_complex hR hRR₀⟩

/-- **Every point of a hyperbolic cone surface of record with a compatible metric has an apex-ball
chart** (onto the model cone of its angle at a cone point, onto `HypPlaneCone (2π)` elsewhere). -/
theorem exists_isApexBallChart (A : HypConeStructure S) (hA : A.IsConeMetric) (x : S) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (χ : OpenPartialHomeomorph S (HypPlaneCone α)) (R₀ : ℝ),
      IsApexBallChart x χ R₀ := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, φ, R₀, h⟩ := A.toUnorientedHypConeStructure.exists_isConeBallChart hA hx
    exact ⟨α, hα, φ, R₀, h.isApexBallChart⟩
  · obtain ⟨χ, R₀, h⟩ := A.exists_isApexBallChart_of_notMem_sing hA hx
    exact ⟨2 * π, ⟨by positivity⟩, χ, R₀, h⟩

/-- **Small balls are discs at every point** of a hyperbolic cone surface of record with a
compatible metric (cone points by `GX.UnorientedHypConeStructure.exists_ball_homeomorph_complex`,
regular points by `exists_ball_homeomorph_complex_of_notMem_sing`). -/
theorem forall_exists_ball_homeomorph_complex (A : HypConeStructure S) (hA : A.IsConeMetric)
    (x : S) : ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ) := by
  obtain ⟨α, hα, χ, R₀, h⟩ := A.exists_isApexBallChart hA x
  exact ⟨R₀, h.1, fun R hR hRR₀ => h.ball_homeomorph_complex hR hRR₀⟩

end HypConeStructure

/-! ## 5. Instances -/

/-- **The metric of the upper plane is compatible** with `GX.hypPlaneUpperStructure`. -/
theorem isConeMetric_hypPlaneUpperStructure : hypPlaneUpperStructure.IsConeMetric := fun _ =>
  ⟨univ, univ_mem, Or.inl ⟨hypPlaneOPH, rfl, fun _ _ => trivial,
    fun a _ b _ => (hypSnDist_hypPlaneEmb a b).symm⟩⟩

/-- **The identity is an apex-ball chart at the apex of `HypPlaneCone α`**, every `R₀ > 0`. -/
theorem HypPlaneCone.isApexBallChart_refl (α : ℝ) [Fact (0 < α)] {R₀ : ℝ} (hR₀ : 0 < R₀) :
    IsApexBallChart (HypPlaneCone.apex : HypPlaneCone α) (OpenPartialHomeomorph.refl _) R₀ :=
  (HypPlaneCone.isConeBallChart_self α hR₀).isApexBallChart

/-- **Instances.** (1) Every point of the upper plane `hypPlaneUpperStructure` (no cone point) and
(2) every point of `selfConeStructure θ` off the apex (`θ > 0`), e.g. the point of radius `1` and
direction `0` of `HypPlaneCone π`, is regular, the metric is compatible, and small balls about it
are discs. -/
theorem exists_ball_homeomorph_complex_regular_instances :
    letI : Fact (0 < π) := ⟨pi_pos⟩
    (∀ x : HypPlaneCone (2 * π), x ∉ hypPlaneUpperStructure.sing ∧
      ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ)) ∧
    (∀ (θ : ℝ) [Fact (0 < θ)] (x : HypPlaneCone θ), x ≠ HypPlaneCone.apex →
      x ∉ (HypPlaneCone.selfConeStructure θ).sing ∧
      ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ)) ∧
    (HypPlaneCone.mk ⟨1, 0, zero_le_one⟩ : HypPlaneCone π) ∉
        (HypPlaneCone.selfConeStructure π).sing := by
  letI : Fact (0 < π) := ⟨pi_pos⟩
  refine ⟨fun x => ⟨notMem_empty x, hypPlaneUpperStructure.exists_ball_homeomorph_complex_of_notMem_sing
      isConeMetric_hypPlaneUpperStructure (notMem_empty x)⟩, fun θ _ x hx => ?_, ?_⟩
  · have hxs : x ∉ (HypPlaneCone.selfConeStructure θ).sing := hx
    exact ⟨hxs, (HypPlaneCone.selfConeStructure θ).exists_ball_homeomorph_complex_of_notMem_sing
      (HypPlaneCone.isConeMetric_self θ) hxs⟩
  · intro h
    have h1 : HypPlaneCone.rad (HypPlaneCone.mk ⟨1, 0, zero_le_one⟩ : HypPlaneCone π) = 0 :=
      HypPlaneCone.rad_eq_zero.2 h
    rw [HypPlaneCone.rad_mk] at h1
    exact one_ne_zero h1

end GX
