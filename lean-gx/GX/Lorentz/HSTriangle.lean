import GX.Lorentz.HSTorusPillowApex
import GX.Lorentz.DSTriangleDouble
import GX.BBS.SurgerySlice
import GX.BBS.SurgeryCorollary

/-!
# BBS § 7.1, « Let `T` be a triangle in `HS²` … Doubling `T` »: the double `Σ` of a triangle with one future and two past vertices, a causally regular HS-sphere with three elliptic singularities, and its collision `e(Σ)`

Targets `T-bbs-s7-hs-triangle-double` and `T-bbs-s7-hs-triangle-sphere` (`roadmap/roadmap.toml`, kind
`research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N73 § 3). **No label is marked here.** The file gives
the only surface `Σ` that § 7.1 exhibits (`colI_v1.tex` l.2844–2848), towards
`bbsrem:uniqueness_maximal_globally_hyperbolic` (l.2767–2771) and as an instance, with a true
interaction, of the hypotheses of `bbslem:surgery_key`, of its corollary and of `bbsprop:example`.
0 `sorry`, standard axioms only.

> Let $T$ be a triangle in $HS^2$, with one vertex in the future hyperbolic region and
> two vertices in the past hyperbolic region. Doubling $T$, we obtain
>  a causally regular HS-sphere $\Sigma$ with an elliptic future
> singularity at $p$  and two elliptic past
> singularities, $q_1,q_2$. (l.2844–2848)
>
> in $\hat M$, two particles collide producing one particle only, (l.2934)

## Main declarations (namespace `GX.HSTri`)

* **The space** `Dbl` is `𝕊²` with a height and barycentric coordinates `bary`, the same for all triangles
  (`mkD`, `ext_bary`, `continuousOn_mkD`); the vertices `vertex i`.
* **The structure** `SideTriangle`: vertices `v i`, inward unit space-like normals `n k`. For every one,
  `SideTriangle.double : SingularHSStructure Dbl`, singular exactly at the three vertices
  (`ncard_sing`), charts the fold on the upper copy and `σ_k ∘ fold` on the lower one, changes `1` and
  `σ_l σ_k ∈ SO₀(1,2)`. Moving or negating the triangle changes nothing or negates the structure
  (`isIso_map`, `isIso_neg`).
* **Polar coordinates**: `SideTriangle.IsPolar.isIso_polar`. At a vertex put at the pole, with sides in
  the directions `0` and `γ`, the double less the opposite side is HS-isomorphic to the open part of
  `𝔢(ℝ/2γℤ)` over the triangle. `exists_isPolar`: every future vertex can be put there.
  `isApexLink_vertex`: a time-like vertex of interior angle `γ` is an apex of cone angle `2γ`.
* **The triangle of the text** `HSTriangle`: `v 0 ∈ ℍ²₊`, `v 1, v 2 ∈ ℍ²₋`.
  `HSTriangle.existsUnique_of_vertices`: any three independent such vectors are the vertices of exactly
  one. `HSTriangle.exists_angles_iff`: the angles `(γ, β₁, β₂)` are those of one iff `0 < γ`,
  `β₁, β₂ < π`, `γ + π < β₁ + β₂`; `HSTriangle.angle_ofHyp`: `β_i = π − α_i`, `α_i` the angles of the
  hyperbolic triangle `(v₀, −v₁, −v₂)`. `HSTriangle.exists_angle`: every `γ ∈ ]0, π[`.
* **`Σ`**: `HSTriangle.isApexLink`, three elliptic apices of cone angles `2γ`, `2β₁`, `2β₂`, all
  `< 2π`, none a regular point (`link_not_isRegular`), the first over `ℍ²₊`, the others over `ℍ²₋`;
  **`HSTriangle.isRegularSphere`**, causal and causally regular, by the classification
  `GX.Thierry.thierry`; **`HSTriangle.isKeySphere`**, `GX.SurgeryExample.IsKeySphere` of angle `2γ`.
* **`Σ` and `Σ_θ`**, `θ = 2γ`: **`HSTriangle.exists_iso`**, an HS-isomorphism from `Σ` less the side
  `[v₁, v₂]` onto the suspension `Σ_θ = 𝔢(ℝ/θℤ)` less a compact set of `ℍ²₋(Σ_θ)`, homeomorphic to
  the closed disc, that contains the past apex; `v₀` to the future apex. The side is in `ℍ²₋(Σ)`
  (`side_subset_hypPart`), and is the geodesic arc from `v₁` to `v₂` (`mem_side_iff`).
  **`HSTriangle.exists_iso_fold`**: the same isomorphism `ψ` covers the folds, `foldC (ψ y) = g • fold y`
  for one `g ∈ SO₀(1,2)`, and the set left out is the inverse image by the fold `foldC` of the
  hyperbolic triangle `(−v₀, v₁, v₂)` moved by `g`: this triangle doubled along its sides through `−v₀`.
  **`isSingLinePointVia_particle`**: `Σ_θ` is the link of every point `(t₀, apex)` of the line of `𝒫_θ`.
* **The collision**: `HSTriangle.interaction`. In `e(Σ)`, at `κ = −1`, the vertex is the only
  interaction, the singular lines through it are one massive particle in its future and two in its past.
  **`instance_slice_triangle`** and **`surgery_corollary_triangle`**: all the hypotheses of
  `GX.SurgerySlice.example_slice`, and the corollary `GX.SurgeryCorollary.surgery_corollary_smooth`,
  for every `θ ∈ ]0, 2π[`.

## Hypothesis checklist

| the paper / the targets | here |
|---|---|
| « a triangle in `HS²`, with one vertex in the future hyperbolic region and two vertices in the past » (l.2844–2845) | ✓ `HSTriangle`, every one (`existsUnique_of_vertices`), linearly independent vertices |
| « Doubling `T`, we obtain a … HS-sphere » (l.2845–2846) | ✓ `double` on `𝕊²`, `isSingularHSSurface` |
| « causally regular » | ✓ `isRegularSphere` (`IsCausal`, `ThierryRegular`) |
| « an elliptic future singularity at `p` and two elliptic past singularities » | ✓ `isApexLink`, `link_not_isRegular` |
| every angle `γ ∈ ]0, π[` at `v₀` (target) | ✓ `exists_angle`, `exists_angles_iff` |
| cone angles `2γ`, `2(π − α₁)`, `2(π − α₂)` (target) | ✓ `isApexLink` with `angle_ofHyp` |
| `Σ` less `[v₁, v₂]` is `Σ_θ` less a compact disc of `ℍ²₋`, a doubled triangle (target) | ✓ `exists_iso`, `exists_iso_fold` |
| `Σ_θ` is « the link sphere of `𝒫_θ` » (target) | ✓ `isSingLinePointVia_particle` |
| « two particles collide producing one particle only » (l.2934) | ✓ `interaction`, for `e(Σ)` itself |

## SCOPE (disclosed)

* **(a) `Σ_θ`** is the suspension of `GX.coneApexCircle θ`, and `𝒫_θ` is
  `GX.SurgeryKey.particleStructure θ`; the link is read by `IsSingLinePointVia`, near the point.
* **(b) `Σ ∖ [v₁, v₂]`.** `ψ` is an isomorphism of HS-structures; no metric is written, so « isometric »
  and « geodesic » are said by the group and by the vectors of `ℝ^{1,2}`.
* **(c) What is not here**: the spacetime with the past cone of a point of a particle replaced, and its
  Cauchy surface (T-bbs-s6-collision-glue, T-bbs-s6-collision-cauchy).
* **(d) Orientation** (« oriented », l.949) is not a field of `GX.IsSingularHSSurface`; the chart changes
  are in `SO₀(1,2)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports; the method is that of `GX.Lorentz.DSTriangleDouble` and
`GX.Lorentz.HSTorusPillowApex`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX.HSTri

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The standard triangle of the plane and its double, the sphere -/

section Space

/-- The barycentric coordinates of the standard triangle of `ℂ`. -/
def bc (i : Fin 3) (k : ℂ) : ℝ := ![1 - k.re - k.im, k.re, k.im] i

@[simp] theorem bc_zero (k : ℂ) : bc 0 k = 1 - k.re - k.im := rfl
@[simp] theorem bc_one (k : ℂ) : bc 1 k = k.re := rfl
@[simp] theorem bc_two (k : ℂ) : bc 2 k = k.im := rfl

theorem sum_bc (k : ℂ) : ∑ i, bc i k = 1 := by
  simp [Fin.sum_univ_three]; ring

theorem continuous_bc (i : Fin 3) : Continuous (bc i) := by
  fin_cases i
  · show Continuous fun k : ℂ => 1 - k.re - k.im
    fun_prop
  · exact Complex.continuous_re
  · exact Complex.continuous_im

theorem isOpenMap_bc (i : Fin 3) : IsOpenMap (bc i) := by
  fin_cases i
  · let l : ℂ →ₗ[ℝ] ℝ := Complex.reLm + Complex.imLm
    have hl : Function.Surjective l := fun x => ⟨(x : ℂ), by simp [l]⟩
    have h := (Homeomorph.subLeft (1 : ℝ)).isOpenMap.comp (l.isOpenMap_of_finiteDimensional hl)
    have e : bc 0 = (Homeomorph.subLeft (1 : ℝ)) ∘ l := funext fun k => by
      show 1 - k.re - k.im = 1 - (k.re + k.im); ring
    show IsOpenMap (bc 0)
    rw [e]; exact h
  · exact Complex.isOpenMap_re
  · exact Complex.isOpenMap_im

/-- The standard triangle of `ℂ`. -/
def K : Set ℂ := {k | ∀ i, 0 ≤ bc i k}

theorem convex_K : Convex ℝ K := by
  intro x hx y hy a b ha hb hab i
  have e : bc i (a • x + b • y) = a * bc i x + b * bc i y := by
    obtain rfl : b = 1 - a := by linarith
    fin_cases i
    · simp; ring
    · simp
    · simp
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem isClosed_K : IsClosed K := by
  simp only [K, setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_bc i)

theorem isBounded_K : Bornology.IsBounded K := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun k hk => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [bc_zero, bc_one, bc_two] at h0 h1 h2
  have := Complex.norm_le_abs_re_add_abs_im k
  rw [abs_of_nonneg h1, abs_of_nonneg h2] at this
  linarith

theorem mem_interior_K_iff (k : ℂ) : k ∈ interior K ↔ ∀ i, 0 < bc i k := by
  have e : interior K = ⋂ i, bc i ⁻¹' Ioi 0 := by
    have : K = ⋂ i, bc i ⁻¹' Ici 0 := by ext; simp [K]
    rw [this, interior_iInter_of_finite]
    refine iInter_congr fun i => ?_
    rw [← (isOpenMap_bc i).preimage_interior_eq_interior_preimage (continuous_bc i), interior_Ici]
  rw [e]; simp

theorem interior_K_nonempty : (interior K).Nonempty :=
  ⟨⟨1 / 3, 1 / 3⟩, (mem_interior_K_iff _).2 fun i => by
    fin_cases i
    · norm_num
    · norm_num
    · show (0 : ℝ) < 1 / 3
      norm_num⟩

/-- A homeomorphism of the plane that takes the standard triangle onto the closed unit disc
(mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`). -/
def eK : ℂ ≃ₜ ℂ :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_K interior_K_nonempty
    isBounded_K).choose

theorem eK_spec : eK '' interior K = Metric.ball 0 1 ∧ eK '' closure K = Metric.closedBall 0 1 ∧
    eK '' frontier K = Metric.sphere 0 1 :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall convex_K interior_K_nonempty
    isBounded_K).choose_spec

theorem norm_eK_le_iff (k : ℂ) : ‖eK k‖ ≤ 1 ↔ k ∈ K := by
  rw [← mem_closedBall_zero_iff, ← eK_spec.2.1, eK.injective.mem_set_image, isClosed_K.closure_eq]

theorem norm_eK_lt_iff (k : ℂ) : ‖eK k‖ < 1 ↔ ∀ i, 0 < bc i k := by
  rw [← mem_interior_K_iff, ← mem_ball_zero_iff, ← eK_spec.1, eK.injective.mem_set_image]

theorem norm_eK_eq_one_iff {k : ℂ} (hk : k ∈ K) : ‖eK k‖ = 1 ↔ ∃ i, bc i k = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := (norm_eK_lt_iff k).2 fun j => lt_of_le_of_ne (hk j) (hne j).symm
    linarith
  · rintro ⟨j, hj⟩
    refine le_antisymm ((norm_eK_le_iff k).2 hk) ?_
    by_contra hlt
    rw [not_le, norm_eK_lt_iff] at hlt
    exact absurd (hlt j) (by rw [hj]; exact lt_irrefl 0)

/-- **The double of a triangle**, as a space: the round sphere `𝕊²`. A point `(s, w)`, `s ∈ ℝ`,
`|w| ≤ 1`, lies over the point `e_K⁻¹ w` of the standard triangle, on the upper copy if `s ≥ 0`, on
the lower copy if `s ≤ 0`. The space, the height and the barycentric coordinates are the same for all
triangles. -/
def Dbl : Type := Sph2

instance : TopologicalSpace Dbl := inferInstanceAs (TopologicalSpace Sph2)
instance : T2Space Dbl := inferInstanceAs (T2Space Sph2)
instance : CompactSpace Dbl := inferInstanceAs (CompactSpace Sph2)
instance : ConnectedSpace Dbl := inferInstanceAs (ConnectedSpace Sph2)
instance : LocallyConnectedSpace Dbl := inferInstanceAs (LocallyConnectedSpace Sph2)
instance : SecondCountableTopology Dbl := inferInstanceAs (SecondCountableTopology Sph2)

/-- **The double is `𝕊²`.** -/
def homeoSph2 : Dbl ≃ₜ Sph2 := Homeomorph.refl Sph2

/-- The height `s` of a point of the double. -/
def height (y : Dbl) : ℝ := ((homeoSph2 y : Sph2) : Euc3).fst

/-- The disc coordinate `w` of a point of the double. -/
def disc (y : Dbl) : ℂ := ((homeoSph2 y : Sph2) : Euc3).snd

theorem height_sq_add (y : Dbl) : height y ^ 2 + ‖disc y‖ ^ 2 = 1 := by
  rw [height, disc, ← norm_polarSum_sq, norm_raySphere, one_pow]

theorem continuous_height : Continuous height :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.fst).comp continuous_subtype_val

theorem continuous_disc : Continuous disc :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.snd).comp continuous_subtype_val

theorem norm_disc_le (y : Dbl) : ‖disc y‖ ≤ 1 := by
  have := height_sq_add y
  nlinarith [norm_nonneg (disc y), sq_nonneg (height y)]

theorem ext_height_disc {y y' : Dbl} (h1 : height y = height y') (h2 : disc y = disc y') :
    y = y' := by
  have : ((homeoSph2 y : Sph2) : Euc3) = ((homeoSph2 y' : Sph2) : Euc3) := by
    have e : ∀ z : Dbl, ((homeoSph2 z : Sph2) : Euc3) = WithLp.toLp 2 (height z, disc z) :=
      fun z => rfl
    rw [e, e, h1, h2]
  exact Subtype.ext this

/-- The point of the standard triangle under a point of the double. -/
def pt (y : Dbl) : ℂ := eK.symm (disc y)

theorem continuous_pt : Continuous pt := eK.symm.continuous.comp continuous_disc

theorem pt_mem (y : Dbl) : pt y ∈ K := by
  rw [← norm_eK_le_iff, pt, Homeomorph.apply_symm_apply]; exact norm_disc_le y

/-- **The barycentric coordinates** of a point of the double. -/
def bary (y : Dbl) (i : Fin 3) : ℝ := bc i (pt y)

theorem continuous_bary (i : Fin 3) : Continuous fun y => bary y i :=
  (continuous_bc i).comp continuous_pt

theorem bary_nonneg (y : Dbl) (i : Fin 3) : 0 ≤ bary y i := pt_mem y i

theorem sum_bary (y : Dbl) : ∑ i, bary y i = 1 := sum_bc _

theorem complex_ext_bc {k k' : ℂ} (h : ∀ i, bc i k = bc i k') : k = k' :=
  Complex.ext (h 1) (h 2)

/-- **A point of the double is determined by its height and its barycentric coordinates.** -/
theorem ext_bary {y y' : Dbl} (h1 : height y = height y') (h2 : ∀ i, bary y i = bary y' i) :
    y = y' := by
  refine ext_height_disc h1 (eK.symm.injective ?_)
  exact complex_ext_bc h2

/-- **The height vanishes exactly over the sides.** -/
theorem height_eq_zero_iff (y : Dbl) : height y = 0 ↔ ∃ i, bary y i = 0 := by
  have h := norm_eK_eq_one_iff (pt_mem y)
  rw [show eK (pt y) = disc y from Homeomorph.apply_symm_apply _ _] at h
  show _ ↔ ∃ i, bc i (pt y) = 0
  rw [← h]
  have := height_sq_add y
  constructor
  · intro h; rw [h] at this; nlinarith [norm_nonneg (disc y)]
  · intro h; rw [h] at this; nlinarith

theorem bary_pos {y : Dbl} (hy : height y ≠ 0) (i : Fin 3) : 0 < bary y i :=
  lt_of_le_of_ne (bary_nonneg y i) fun h => hy ((height_eq_zero_iff y).2 ⟨i, h.symm⟩)

/-- The signed height over a point of the standard triangle. -/
def sht (k : ℂ) (s : ℝ) : ℝ := if 0 ≤ s then √(1 - ‖eK k‖ ^ 2) else -√(1 - ‖eK k‖ ^ 2)

theorem norm_shtVec {k : ℂ} (hk : ‖eK k‖ ≤ 1) (s : ℝ) :
    ‖(WithLp.toLp 2 (sht k s, eK k) : Euc3)‖ = 1 := by
  have h := norm_toLp_sq (sht k s) (eK k)
  have h1 : 0 ≤ 1 - ‖eK k‖ ^ 2 := by nlinarith [norm_nonneg (eK k)]
  have h2 : sht k s ^ 2 = 1 - ‖eK k‖ ^ 2 := by
    unfold sht; split_ifs <;> simp [Real.sq_sqrt h1]
  rw [h2, sub_add_cancel] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (sht k s, eK k) : Euc3)]

/-- **The point of the double** over `k`, on the upper copy if `0 ≤ s`, on the lower if `s < 0`. -/
def mkD (k : ℂ) (s : ℝ) : Dbl :=
  if h : ‖eK k‖ ≤ 1 then
    homeoSph2.symm ⟨WithLp.toLp 2 (sht k s, eK k), mem_sphere_zero_iff_norm.2 (norm_shtVec h s)⟩
  else homeoSph2.symm northPole

theorem height_mkD {k : ℂ} (hk : k ∈ K) (s : ℝ) : height (mkD k s) = sht k s := by
  rw [mkD, dif_pos ((norm_eK_le_iff k).2 hk)]; rfl

theorem disc_mkD {k : ℂ} (hk : k ∈ K) (s : ℝ) : disc (mkD k s) = eK k := by
  rw [mkD, dif_pos ((norm_eK_le_iff k).2 hk)]; rfl

theorem pt_mkD {k : ℂ} (hk : k ∈ K) (s : ℝ) : pt (mkD k s) = k := by
  rw [pt, disc_mkD hk, Homeomorph.symm_apply_apply]

theorem bary_mkD {k : ℂ} (hk : k ∈ K) (s : ℝ) (i : Fin 3) : bary (mkD k s) i = bc i k := by
  rw [bary, pt_mkD hk]

theorem sqrt_pos_of_bc {k : ℂ} (h : ∀ i, 0 < bc i k) : 0 < √(1 - ‖eK k‖ ^ 2) := by
  have := (norm_eK_lt_iff k).2 h
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (eK k)])

theorem height_mkD_pos {k : ℂ} (h : ∀ i, 0 < bc i k) {s : ℝ} (hs : 0 ≤ s) :
    0 < height (mkD k s) := by
  rw [height_mkD fun i => (h i).le, sht, if_pos hs]; exact sqrt_pos_of_bc h

theorem height_mkD_neg {k : ℂ} (h : ∀ i, 0 < bc i k) {s : ℝ} (hs : s < 0) :
    height (mkD k s) < 0 := by
  rw [height_mkD fun i => (h i).le, sht, if_neg (not_le.2 hs)]
  exact neg_neg_of_pos (sqrt_pos_of_bc h)

theorem height_mkD_nonneg {k : ℂ} (hk : k ∈ K) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ height (mkD k s) := by
  rw [height_mkD hk, sht, if_pos hs]; exact Real.sqrt_nonneg _

theorem height_mkD_nonpos {k : ℂ} (hk : k ∈ K) {s : ℝ} (hs : s < 0) : height (mkD k s) ≤ 0 := by
  rw [height_mkD hk, sht, if_neg (not_le.2 hs)]; exact neg_nonpos.2 (Real.sqrt_nonneg _)

/-- **A point of the double is `mkD` of its data**, for every `s` with the sign of its height. -/
theorem mkD_eq {y : Dbl} {s : ℝ} (h1 : 0 < height y → 0 ≤ s) (h2 : height y < 0 → s < 0) :
    mkD (pt y) s = y := by
  refine ext_bary ?_ fun i => bary_mkD (pt_mem y) s i
  have e : √(1 - ‖eK (pt y)‖ ^ 2) = |height y| := by
    have := height_sq_add y
    rw [show eK (pt y) = disc y from Homeomorph.apply_symm_apply _ _,
      show 1 - ‖disc y‖ ^ 2 = height y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rw [height_mkD (pt_mem y), sht, e]
  rcases lt_trichotomy (height y) 0 with h | h | h
  · rw [if_neg (not_le.2 (h2 h)), abs_of_neg h, neg_neg]
  · rw [h]; simp
  · rw [if_pos (h1 h), abs_of_pos h]

/-- **Continuity of `mkD`**, if `s` vanishes over the sides only. -/
theorem continuousOn_mkD {X : Type*} [TopologicalSpace X] {S : Set X} {k : X → ℂ} {s : X → ℝ}
    (hk : ContinuousOn k S) (hs : ContinuousOn s S) (hK : ∀ x ∈ S, k x ∈ K)
    (h0 : ∀ x ∈ S, s x = 0 → ∃ i, bc i (k x) = 0) : ContinuousOn (fun x => mkD (k x) (s x)) S := by
  rw [continuousOn_iff_continuous_restrict] at hk hs ⊢
  have hw : Continuous fun x : S => eK (k x) := eK.continuous.comp hk
  have hq : Continuous fun x : S => √(1 - ‖eK (k x)‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hw.norm.pow 2))
  have hh : Continuous fun x : S => sht (k x) (s x) := by
    unfold sht
    refine continuous_if_le continuous_const hs hq.continuousOn hq.neg.continuousOn fun x h => ?_
    have := (norm_eK_eq_one_iff (hK x x.2)).2 (h0 x x.2 h.symm)
    show √(1 - ‖eK (k x)‖ ^ 2) = -√(1 - ‖eK (k x)‖ ^ 2)
    rw [this]; norm_num
  have hv : Continuous fun x : S => (WithLp.toLp 2 (sht (k x) (s x), eK (k x)) : Euc3) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (hh.prodMk hw)
  have heq : S.restrict (fun x => mkD (k x) (s x)) = fun x : S => homeoSph2.symm
      ⟨WithLp.toLp 2 (sht (k x) (s x), eK (k x)),
        mem_sphere_zero_iff_norm.2 (norm_shtVec ((norm_eK_le_iff _).2 (hK x x.2)) _)⟩ := by
    funext x
    show mkD (k x) (s x) = _
    rw [mkD, dif_pos ((norm_eK_le_iff _).2 (hK x x.2))]
  rw [heq]
  exact homeoSph2.symm.continuous.comp (hv.subtype_mk _)

/-- The point of the plane with given barycentric coordinates. -/
def ofBary (β : Fin 3 → ℝ) : ℂ := ⟨β 1, β 2⟩

theorem bc_ofBary {β : Fin 3 → ℝ} (h : ∑ i, β i = 1) (i : Fin 3) : bc i (ofBary β) = β i := by
  rw [Fin.sum_univ_three] at h
  fin_cases i
  · simp [ofBary]; linarith
  · rfl
  · rfl

theorem continuous_ofBary : Continuous ofBary := by
  have e : ofBary = fun β => Complex.equivRealProdCLM.symm (β 1, β 2) :=
    funext fun β => Complex.ext (by simp [ofBary]) (by simp [ofBary])
  rw [e]; fun_prop

/-- **The vertices of the double.** -/
def vertex (i : Fin 3) : Dbl := mkD (ofBary (Pi.single i 1)) 0

theorem ofBary_single_mem (i : Fin 3) : ofBary (Pi.single i 1) ∈ K := fun j => by
  rw [bc_ofBary (by simp)]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem bary_vertex (i j : Fin 3) : bary (vertex i) j = if j = i then 1 else 0 := by
  rw [vertex, bary_mkD (ofBary_single_mem i), bc_ofBary (by simp), Pi.single_apply]

theorem vertex_injective : Function.Injective vertex := fun i j h => by
  by_contra hij
  have := bary_vertex i i
  rw [h, bary_vertex, if_neg hij, if_pos rfl] at this
  exact zero_ne_one this

theorem height_vertex (i : Fin 3) : height (vertex i) = 0 := by
  have : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨j, hj⟩ := this
  exact (height_eq_zero_iff _).2 ⟨j, by rw [bary_vertex, if_neg hj]⟩

/-- **A point is the vertex `i` iff its other barycentric coordinates vanish.** -/
theorem eq_vertex_iff (y : Dbl) (i : Fin 3) : y = vertex i ↔ ∀ j ≠ i, bary y j = 0 := by
  constructor
  · rintro rfl j hj
    rw [bary_vertex, if_neg hj]
  · intro h
    have h1 : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
    obtain ⟨j, hj⟩ := h1
    refine ext_bary ?_ fun j => ?_
    · rw [height_vertex]; exact (height_eq_zero_iff y).2 ⟨j, h j hj⟩
    · rw [bary_vertex]
      split_ifs with hj
      · have := sum_bary y
        rw [Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp)] at this
        rw [hj, this]
      · exact h j hj

/-- **The side chart domain** `U_k`: the points that can lie over the side `k` only. -/
def U (k : Fin 3) : Set Dbl := {y | ∀ j ≠ k, 0 < bary y j}

theorem isOpen_U (k : Fin 3) : IsOpen (U k) := by
  simp only [U, setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const (continuous_bary j)

theorem eq_of_mem_U {k j : Fin 3} {y : Dbl} (hy : y ∈ U k) (hj : bary y j = 0) : j = k := by
  by_contra h
  exact (hy j h).ne' hj

/-- **The three side charts cover exactly the complement of the vertices.** -/
theorem exists_mem_U_iff (y : Dbl) : (∃ k, y ∈ U k) ↔ y ∉ range vertex := by
  constructor
  · rintro ⟨k, hk⟩ ⟨i, rfl⟩
    have h1 : ∃ j j' : Fin 3, j ≠ i ∧ j' ≠ i ∧ j ≠ j' := ⟨i + 1, i + 2, by fin_cases i <;> decide⟩
    obtain ⟨j, j', hj, hj', hne⟩ := h1
    have e1 := eq_of_mem_U hk ((eq_vertex_iff _ i).1 rfl j hj)
    have e2 := eq_of_mem_U hk ((eq_vertex_iff _ i).1 rfl j' hj')
    exact hne (e1.trans e2.symm)
  · intro hv
    by_contra hc
    push Not at hc
    have h : ∀ k, ∃ j ≠ k, bary y j = 0 := fun k => by
      by_contra h'
      push Not at h'
      exact hc k fun j hj => lt_of_le_of_ne (bary_nonneg y j) (h' j hj).symm
    obtain ⟨j, -, hj⟩ := h 0
    obtain ⟨j', hj', hj0'⟩ := h j
    have h3 : ∃ i : Fin 3, i ≠ j ∧ i ≠ j' ∧ ∀ l, l ≠ i → l = j ∨ l = j' := by
      revert hj'; clear hj hj0'; revert j j'; decide
    obtain ⟨i, -, -, hi⟩ := h3
    refine hv ⟨i, ((eq_vertex_iff y i).2 fun l hl => ?_).symm⟩
    rcases hi l hl with rfl | rfl
    · exact hj
    · exact hj0'

theorem height_ne_zero_of_mem_U {k l : Fin 3} (hkl : k ≠ l) {y : Dbl} (hk : y ∈ U k)
    (hl : y ∈ U l) : height y ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := (height_eq_zero_iff y).1 h
  exact hkl ((eq_of_mem_U hk hj).symm.trans (eq_of_mem_U hl hj))

end Space

open Causal.Flat

set_option linter.unusedSectionVars false

/-! ## 2. Triangles of `HS²` with their sides on time-like planes, and the structure of the double -/

/-- **A triangle of `HS²` whose three sides are on time-like planes**: vertices `v i`, inward unit
space-like normals `n k` (the side `k` is opposite `v k`), `⟨n_j, v_i⟩ = 0` for `j ≠ i`,
`⟨n_i, v_i⟩ > 0`. The triangle is the set of the rays of the simplicial cone of the `v i`. -/
structure SideTriangle where
  /-- The inward unit normals of the sides. -/
  n : Fin 3 → 𝕄
  /-- The vertices. -/
  v : Fin 3 → 𝕄
  unit : ∀ k, Causal.Flat.minkQ (n k) = 1
  orth : ∀ i j, j ≠ i → minkB (n j) (v i) = 0
  inside : ∀ i, 0 < minkB (n i) (v i)

namespace SideTriangle

variable (t : SideTriangle)

/-- The reflection in the side `k`. -/
def σ (k : Fin 3) : 𝕄 ≃ₗ[ℝ] 𝕄 := minkRefl (t.n k) (t.unit k)

theorem σ_apply (k : Fin 3) (x : 𝕄) : t.σ k x = x - (2 * minkB (t.n k) x) • t.n k := rfl

theorem σ_σ (k : Fin 3) (x : 𝕄) : t.σ k (t.σ k x) = x := minkRefl_minkRefl _ _ _

theorem minkB_n_σ (k : Fin 3) (z : 𝕄) : minkB (t.n k) (t.σ k z) = -minkB (t.n k) z := by
  rw [σ_apply, minkB_sub_right, minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, t.unit]; ring

theorem σ_of_minkB_eq_zero {k : Fin 3} {z : 𝕄} (h : minkB (t.n k) z = 0) : t.σ k z = z :=
  minkRefl_of_minkB_eq_zero _ h

theorem continuous_σ (k : Fin 3) : Continuous (t.σ k) :=
  LinearMap.continuous_of_finiteDimensional (t.σ k : 𝕄 →ₗ[ℝ] 𝕄)

/-- The coordinates in the basis `v`: `μ_i(z) = ⟨n_i, z⟩ / ⟨n_i, v_i⟩`. -/
def μ (i : Fin 3) (z : 𝕄) : ℝ := minkB (t.n i) z / minkB (t.n i) (t.v i)

theorem μ_smul (i : Fin 3) (c : ℝ) (z : 𝕄) : t.μ i (c • z) = c * t.μ i z := by
  rw [μ, μ, minkB_smul_right, mul_div_assoc]

theorem μ_pos_iff {i : Fin 3} {z : 𝕄} : 0 < t.μ i z ↔ 0 < minkB (t.n i) z :=
  div_pos_iff_of_pos_right (t.inside i)

theorem μ_nonneg_iff {i : Fin 3} {z : 𝕄} : 0 ≤ t.μ i z ↔ 0 ≤ minkB (t.n i) z :=
  ⟨fun h => by
    have := mul_nonneg h (t.inside i).le
    rwa [μ, div_mul_cancel₀ _ (t.inside i).ne'] at this, fun h => div_nonneg h (t.inside i).le⟩

theorem μ_eq_zero_iff {i : Fin 3} {z : 𝕄} : t.μ i z = 0 ↔ minkB (t.n i) z = 0 := by
  rw [μ, div_eq_zero_iff, or_iff_left (t.inside i).ne']

theorem continuous_μ (i : Fin 3) : Continuous (t.μ i) :=
  (HypTriangle.continuous_minkB_fixLeft _).div_const _

/-- The linear map `z ↦ (⟨n_j, z⟩)_j`. -/
def nCoord : 𝕄 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z j := minkB (t.n j) z
  map_add' a b := funext fun j => minkB_add_right _ _ _
  map_smul' c a := funext fun j => by simp [minkB_smul_right]

theorem minkB_n_sum (j : Fin 3) (β : Fin 3 → ℝ) :
    minkB (t.n j) (∑ i, β i • t.v i) = β j * minkB (t.n j) (t.v j) := by
  have e : minkB (t.n j) (∑ i, β i • t.v i) = ∑ i, β i * minkB (t.n j) (t.v i) := by
    simp only [Fin.sum_univ_three, minkB_add_right, minkB_smul_right]
  rw [e, Finset.sum_eq_single j (fun i _ hi => by rw [t.orth i j hi.symm, mul_zero]) (by simp)]

theorem μ_sum (j : Fin 3) (β : Fin 3 → ℝ) : t.μ j (∑ i, β i • t.v i) = β j := by
  rw [μ, minkB_n_sum, mul_div_cancel_right₀ _ (t.inside j).ne']

theorem nCoord_surjective : Function.Surjective t.nCoord := by
  intro f
  refine ⟨∑ i, (f i / minkB (t.n i) (t.v i)) • t.v i, funext fun j => ?_⟩
  show minkB (t.n j) _ = _
  rw [minkB_n_sum, div_mul_cancel₀ _ (t.inside j).ne']

theorem nCoord_injective : Function.Injective t.nCoord := by
  have h : Module.finrank ℝ 𝕄 = Module.finrank ℝ (Fin 3 → ℝ) := by
    simp [Module.finrank_prod, finrank_euclideanSpace]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 t.nCoord_surjective

/-- A vector is determined by its coordinates `μ_i`. -/
theorem ext_μ {y z : 𝕄} (h : ∀ i, t.μ i y = t.μ i z) : y = z := by
  refine t.nCoord_injective (funext fun j => ?_)
  have := h j
  rwa [μ, μ, div_left_inj' (t.inside j).ne'] at this

theorem eq_sum (z : 𝕄) : z = ∑ i, t.μ i z • t.v i := 
  t.ext_μ fun i => (t.μ_sum i fun i => t.μ i z).symm

/-- The closed cone on the triangle. -/
def T : Set 𝕄 := {z | ∀ i, 0 ≤ t.μ i z}

/-- The sum of the coordinates. -/
def tot (z : 𝕄) : ℝ := ∑ i, t.μ i z

theorem continuous_tot : Continuous t.tot := continuous_finsetSum _ fun i _ => t.continuous_μ i

theorem tot_pos {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) : 0 < t.tot z := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hz i) fun h => h0 ?_
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz i).1 h.symm
  exact t.ext_μ fun i => by rw [this i (Finset.mem_univ i), μ, minkB_zero_right, zero_div]

/-- The point of the standard triangle under a vector of the cone. -/
def nrm (z : 𝕄) : ℂ := ofBary fun i => t.μ i z / t.tot z

theorem bc_nrm {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) (i : Fin 3) :
    bc i (t.nrm z) = t.μ i z / t.tot z := by
  refine bc_ofBary (β := fun i => t.μ i z / t.tot z) ?_ i
  rw [← Finset.sum_div]; exact div_self (t.tot_pos hz h0).ne'

theorem nrm_mem {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) : t.nrm z ∈ K := fun i => by
  rw [t.bc_nrm hz h0]; exact div_nonneg (hz i) (t.tot_pos hz h0).le

theorem bc_nrm_pos_iff {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) (i : Fin 3) :
    0 < bc i (t.nrm z) ↔ 0 < t.μ i z := by
  rw [t.bc_nrm hz h0, div_pos_iff_of_pos_right (t.tot_pos hz h0)]

theorem bc_nrm_eq_zero_iff {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) (i : Fin 3) :
    bc i (t.nrm z) = 0 ↔ t.μ i z = 0 := by
  rw [t.bc_nrm hz h0, div_eq_zero_iff, or_iff_left (t.tot_pos hz h0).ne']

theorem nrm_smul {c : ℝ} (hc : c ≠ 0) (z : 𝕄) : t.nrm (c • z) = t.nrm z := by
  have e : t.tot (c • z) = c * t.tot z := by simp only [tot, μ_smul, Finset.mul_sum]
  simp only [nrm, μ_smul, e, mul_div_mul_left _ _ hc]

theorem continuousOn_nrm {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → 𝕄}
    (hf : ContinuousOn f S) (hT : ∀ x ∈ S, f x ∈ t.T) (h0 : ∀ x ∈ S, f x ≠ 0) :
    ContinuousOn (fun x => t.nrm (f x)) S := by
  refine continuous_ofBary.comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  exact ((t.continuous_μ i).comp_continuousOn hf).div (t.continuous_tot.comp_continuousOn hf)
    fun x hx => (t.tot_pos (hT x hx) (h0 x hx)).ne'

/-- Two points of `HS²` over the same point of the standard triangle are equal. -/
theorem eq_of_nrm_eq {r r' : HS 2} (hr : (r : 𝕄) ∈ t.T) (hr' : (r' : 𝕄) ∈ t.T)
    (h : t.nrm r = t.nrm r') : r = r' := by
  have h0 := t.tot_pos hr (raySphere_ne_zero r)
  have h0' := t.tot_pos hr' (raySphere_ne_zero r')
  refine DSTriangle.hs_eq_of_eq_smul (c := t.tot r / t.tot r') (div_pos h0 h0')
    (t.ext_μ fun i => ?_)
  have := congrArg (bc i) h
  rw [t.bc_nrm hr (raySphere_ne_zero r), t.bc_nrm hr' (raySphere_ne_zero r')] at this
  rw [μ_smul]
  field_simp at this ⊢
  linarith

/-! ### The fold -/

/-- **The fold of the double onto the cone**: `Σ b_i(y) v_i`, `b` the barycentric coordinates. -/
def foldV (y : Dbl) : 𝕄 := ∑ i, bary y i • t.v i

theorem μ_foldV (y : Dbl) (i : Fin 3) : t.μ i (t.foldV y) = bary y i := t.μ_sum i _

theorem foldV_mem (y : Dbl) : t.foldV y ∈ t.T := fun i => by
  rw [t.μ_foldV]; exact bary_nonneg y i

theorem tot_foldV (y : Dbl) : t.tot (t.foldV y) = 1 := by
  simp only [tot, μ_foldV]; exact sum_bary y

theorem foldV_ne_zero (y : Dbl) : t.foldV y ≠ 0 := fun h => by
  have := t.tot_foldV y
  rw [h] at this
  simp [tot, μ] at this

theorem continuous_foldV : Continuous t.foldV :=
  continuous_finsetSum _ fun i _ => (continuous_bary i).smul continuous_const

theorem nrm_foldV (y : Dbl) : t.nrm (t.foldV y) = pt y :=
  complex_ext_bc fun i => by
    rw [t.bc_nrm (t.foldV_mem y) (t.foldV_ne_zero y), μ_foldV, tot_foldV, div_one]; rfl

/-- **The fold of the double onto the triangle of `HS²`.** -/
def fold (y : Dbl) : HS 2 := DSTriangle.ray (t.foldV y)

theorem continuous_fold : Continuous t.fold := continuous_iff_continuousAt.2 fun y =>
  (DSTriangle.continuousAt_ray (t.foldV_ne_zero y)).comp t.continuous_foldV.continuousAt

theorem coe_fold (y : Dbl) : (t.fold y : 𝕄) = ‖t.foldV y‖⁻¹ • t.foldV y :=
  DSTriangle.coe_ray (t.foldV_ne_zero y)

theorem fold_mem (y : Dbl) : (t.fold y : 𝕄) ∈ t.T := fun i => by
  rw [coe_fold, μ_smul]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (t.foldV_mem y i)

theorem nrm_fold (y : Dbl) : t.nrm (t.fold y) = pt y := by
  rw [coe_fold, t.nrm_smul (inv_ne_zero (norm_ne_zero_iff.2 (t.foldV_ne_zero y))), nrm_foldV]

theorem ray_smul {c : ℝ} (hc : 0 < c) (z : 𝕄) : DSTriangle.ray (c • z) = DSTriangle.ray z := by
  by_cases h : z = 0
  · rw [h, smul_zero]
  · exact rayNormalize_smul_of_pos _ h hc

/-- **A point of the double over the ray `r`**: its fold is `r`. -/
theorem fold_mkD {r : HS 2} (hr : (r : 𝕄) ∈ t.T) (s : ℝ) : t.fold (mkD (t.nrm r) s) = r := by
  have h := t.nrm_fold (mkD (t.nrm r) s)
  rw [pt_mkD (t.nrm_mem hr (raySphere_ne_zero r))] at h
  exact t.eq_of_nrm_eq (t.fold_mem _) hr h

theorem foldV_vertex (i : Fin 3) : t.foldV (vertex i) = t.v i := by
  refine t.ext_μ fun j => ?_
  rw [μ_foldV, bary_vertex]
  split_ifs with h
  · subst h; exact (div_self (t.inside j).ne').symm
  · rw [μ, t.orth i j h, zero_div]

/-- **The vertex `i` of the double lies over `v_i`.** -/
theorem fold_vertex (i : Fin 3) : t.fold (vertex i) = DSTriangle.ray (t.v i) := by
  rw [fold, foldV_vertex]

/-! ### Unfolding across a side -/

/-- **The unfolding of `ℝ^{1,2}` across the side `k`.** -/
def rfold (k : Fin 3) (z : 𝕄) : 𝕄 := if 0 ≤ minkB (t.n k) z then z else t.σ k z

theorem continuous_rfold (k : Fin 3) : Continuous (t.rfold k) :=
  continuous_if_le continuous_const (HypTriangle.continuous_minkB_fixLeft _)
    continuous_id.continuousOn
    (t.continuous_σ k).continuousOn fun _ h => (t.σ_of_minkB_eq_zero h.symm).symm

theorem minkB_n_rfold (k : Fin 3) (z : 𝕄) : minkB (t.n k) (t.rfold k z) = |minkB (t.n k) z| := by
  unfold rfold
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [minkB_n_σ, abs_of_neg (not_le.1 h)]

theorem rfold_ne_zero (k : Fin 3) (r : HS 2) : t.rfold k r ≠ 0 := by
  unfold rfold
  split_ifs
  · exact raySphere_ne_zero r
  · exact (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero r)

/-- The open set of `HS²` on which the chart `k` takes its values. -/
def Vv (k : Fin 3) : Set (HS 2) := {r | ∀ j ≠ k, 0 < t.μ j (t.rfold k r)}

/-- A compact set of `HS²` that contains it. -/
def Kv (k : Fin 3) : Set (HS 2) := {r | ∀ j ≠ k, 0 ≤ t.μ j (t.rfold k r)}

theorem continuous_rfold_coe (k : Fin 3) : Continuous fun r : HS 2 => t.rfold k r :=
  (t.continuous_rfold k).comp continuous_subtype_val

theorem isOpen_Vv (k : Fin 3) : IsOpen (t.Vv k) := by
  simp only [Vv, setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((t.continuous_μ j).comp (t.continuous_rfold_coe k))

theorem isCompact_Kv (k : Fin 3) : IsCompact (t.Kv k) := by
  simp only [Kv, setOf_forall]
  exact (isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((t.continuous_μ j).comp (t.continuous_rfold_coe k))).isCompact

theorem Vv_subset_Kv (k : Fin 3) : t.Vv k ⊆ t.Kv k := fun _ h j hj => (h j hj).le

theorem rfold_mem {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : t.rfold k r ∈ t.T := fun j => by
  by_cases h : j = k
  · subst h; rw [μ_nonneg_iff, minkB_n_rfold]; exact abs_nonneg _
  · exact hr j h

/-- **The inverse of the side chart**: the point over the ray of `rfold_k r`, on the upper copy iff
`⟨n_k, r⟩ ≥ 0`. -/
def chartMap (k : Fin 3) (r : HS 2) : Dbl := mkD (t.nrm (t.rfold k r)) (minkB (t.n k) r)

theorem nrm_rfold_mem {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : t.nrm (t.rfold k r) ∈ K :=
  t.nrm_mem (t.rfold_mem hr) (t.rfold_ne_zero k r)

theorem continuousOn_chartMap (k : Fin 3) : ContinuousOn (t.chartMap k) (t.Kv k) := by
  refine continuousOn_mkD (t.continuousOn_nrm (t.continuous_rfold_coe k).continuousOn
    (fun r hr => t.rfold_mem hr) fun r _ => t.rfold_ne_zero k r)
    ((HypTriangle.continuous_minkB_fixLeft _).comp continuous_subtype_val).continuousOn
    (fun r hr => t.nrm_rfold_mem hr) fun r hr h => ⟨k, ?_⟩
  rw [t.bc_nrm_eq_zero_iff (t.rfold_mem hr) (t.rfold_ne_zero k r), μ_eq_zero_iff, minkB_n_rfold, h,
    abs_zero]

theorem chartMap_mem_U_iff {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.chartMap k r ∈ U k ↔ r ∈ t.Vv k := by
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [chartMap, bary_mkD (t.nrm_rfold_mem hr),
    t.bc_nrm_pos_iff (t.rfold_mem hr) (t.rfold_ne_zero k r)]

/-- The vector of the side chart. -/
def devV (k : Fin 3) (y : Dbl) : 𝕄 := if 0 ≤ height y then t.foldV y else t.σ k (t.foldV y)

theorem devV_ne_zero (k : Fin 3) (y : Dbl) : t.devV k y ≠ 0 := by
  unfold devV
  split_ifs
  · exact t.foldV_ne_zero y
  · exact (LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y)

/-- **The side chart**: the ray of `foldV y` on the upper copy, of `σ_k (foldV y)` on the lower. -/
def devRay (k : Fin 3) (y : Dbl) : HS 2 := DSTriangle.ray (t.devV k y)

theorem coe_devRay (k : Fin 3) (y : Dbl) :
    (t.devRay k y : 𝕄) = ‖t.devV k y‖⁻¹ • t.devV k y := DSTriangle.coe_ray (t.devV_ne_zero k y)

theorem minkB_n_foldV_pos {y : Dbl} (hy : height y ≠ 0) (k : Fin 3) :
    0 < minkB (t.n k) (t.foldV y) := by
  rw [← μ_pos_iff, μ_foldV]; exact bary_pos hy k

theorem devRay_key (k : Fin 3) (y : Dbl) : ∃ a : ℝ, 0 < a ∧ t.rfold k (t.devRay k y) = a • t.foldV y ∧
    (0 ≤ height y ↔ 0 ≤ minkB (t.n k) (t.devRay k y)) := by
  have ha : 0 < ‖t.devV k y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (t.devV_ne_zero k y))
  refine ⟨‖t.devV k y‖⁻¹, ha, ?_⟩
  rw [coe_devRay]
  generalize ‖t.devV k y‖⁻¹ = c at ha
  rcases le_or_gt 0 (height y) with h | h
  · have hB : 0 ≤ minkB (t.n k) (c • t.foldV y) := by
      rw [minkB_smul_right]; exact mul_nonneg ha.le (t.μ_nonneg_iff.1 (t.foldV_mem y k))
    simp only [devV, if_pos h]
    exact ⟨if_pos hB, iff_of_true h hB⟩
  · have hB : minkB (t.n k) (c • t.σ k (t.foldV y)) < 0 := by
      rw [minkB_smul_right, minkB_n_σ]
      exact mul_neg_of_pos_of_neg ha (neg_neg_of_pos (t.minkB_n_foldV_pos h.ne k))
    simp only [devV, if_neg (not_le.2 h)]
    refine ⟨?_, iff_of_false (not_le.2 h) (not_le.2 hB)⟩
    rw [rfold, if_neg (not_le.2 hB), map_smul, t.σ_σ]

theorem devRay_mem_iff (k : Fin 3) (y : Dbl) : t.devRay k y ∈ t.Vv k ↔ y ∈ U k := by
  obtain ⟨a, ha, hR, -⟩ := t.devRay_key k y
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  rw [hR, μ_smul, μ_foldV, mul_pos_iff_of_pos_left ha]

theorem chartMap_devRay (k : Fin 3) (y : Dbl) : t.chartMap k (t.devRay k y) = y := by
  obtain ⟨a, ha, hR, hs⟩ := t.devRay_key k y
  rw [chartMap, hR, t.nrm_smul ha.ne', nrm_foldV]
  exact mkD_eq (fun h => hs.1 h.le) fun h => not_le.1 fun h' => not_le.2 h (hs.2 h')

/-- On `Kv k` the sheet of the unfolding is read on the height, off the side `k`. -/
theorem devRay_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Vv k) :
    t.devRay k (t.chartMap k r) = r := by
  have hK := t.Vv_subset_Kv k hr
  set y := t.chartMap k r with hy
  have hsheet : 0 ≤ height y ↔ 0 ≤ minkB (t.n k) r := by
    constructor
    · intro h
      by_contra hc
      rw [not_le] at hc
      refine not_lt.2 h (height_mkD_neg (fun j => ?_) hc)
      rw [t.bc_nrm_pos_iff (t.rfold_mem hK) (t.rfold_ne_zero k r)]
      by_cases hj : j = k
      · subst hj; rw [μ_pos_iff, minkB_n_rfold]; exact abs_pos.2 hc.ne
      · exact hr j hj
    · exact fun h => height_mkD_nonneg (t.nrm_rfold_mem hK) h
  have hF : t.foldV y = (t.tot (t.rfold k r))⁻¹ • t.rfold k r := t.ext_μ fun j => by
    rw [μ_foldV, μ_smul, hy, chartMap, bary_mkD (t.nrm_rfold_mem hK),
      t.bc_nrm (t.rfold_mem hK) (t.rfold_ne_zero k r), div_eq_inv_mul]
  have hc := inv_pos.2 (t.tot_pos (t.rfold_mem hK) (t.rfold_ne_zero k r))
  have hV : t.devV k y = (t.tot (t.rfold k r))⁻¹ • (r : 𝕄) := by
    unfold devV
    by_cases h : 0 ≤ minkB (t.n k) r
    · rw [if_pos (hsheet.2 h), hF, rfold, if_pos h]
    · rw [if_neg (mt hsheet.1 h), hF, map_smul, rfold, if_neg h, t.σ_σ]
  rw [devRay, hV, ray_smul hc]
  exact rayNormalize_raySphere _ r

theorem injOn_chartMap (k : Fin 3) : InjOn (t.chartMap k) (t.Vv k) := fun r hr r' hr' h => by
  rw [← t.devRay_chartMap hr, h, t.devRay_chartMap hr']

theorem chartMap_image_Vv (k : Fin 3) : t.chartMap k '' t.Vv k = U k := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact (t.chartMap_mem_U_iff (t.Vv_subset_Kv k hr)).2 hr
  · exact fun hy => ⟨t.devRay k y, (t.devRay_mem_iff k y).2 hy, t.chartMap_devRay k y⟩

theorem isOpenMap_chartMap (k : Fin 3) : IsOpenMap ((t.Vv k).restrict (t.chartMap k)) :=
  isOpenMap_restrict_of_isCompact (t.isCompact_Kv k) (t.isOpen_Vv k) (t.Vv_subset_Kv k)
    (t.continuousOn_chartMap k) (t.injOn_chartMap k)
    (by rw [t.chartMap_image_Vv]; exact isOpen_U k)
    (fun r hK hV hU => by
      rw [t.chartMap_image_Vv] at hU
      exact hV ((t.chartMap_mem_U_iff hK).1 hU))

/-- **The side chart `k`** of the double, an open partial homeomorphism with source `U_k`. -/
def devK (k : Fin 3) : OpenPartialHomeomorph Dbl (HS 2) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict ((t.injOn_chartMap k).toPartialEquiv _ _)
    ((t.continuousOn_chartMap k).mono (t.Vv_subset_Kv k)) (t.isOpenMap_chartMap k)
    (t.isOpen_Vv k)).symm

theorem devK_source (k : Fin 3) : (t.devK k).source = U k := t.chartMap_image_Vv k

/-- **The side chart in formulas.** -/
theorem devK_apply {k : Fin 3} {y : Dbl} (hy : y ∈ U k) : t.devK k y = t.devRay k y := by
  have hV := (t.devRay_mem_iff k y).2 hy
  conv_lhs => rw [← t.chartMap_devRay k y]
  exact (t.devK k).right_inv (x := t.devRay k y) hV

/-- **The chart change on the lower copy**, `σ_l σ_k ∈ SO₀(1,2)`. -/
def chg (k l : Fin 3) : Causal.Flat.lorentz 2 := ⟨t.σ l * t.σ k, minkRefl_mul_mem_lorentz _ _⟩

/-- **The chart change on the upper copy is `1`.** -/
theorem devK_eq_of_nonneg {k l : Fin 3} {y : Dbl} (hk : y ∈ U k) (hl : y ∈ U l)
    (h : 0 ≤ height y) : t.devK l y = t.devK k y := by
  rw [t.devK_apply hk, t.devK_apply hl, devRay, devRay, devV, devV, if_pos h, if_pos h]

/-- **The chart change on the lower copy is `σ_l σ_k`.** -/
theorem devK_eq_of_neg {k l : Fin 3} {y : Dbl} (hk : y ∈ U k) (hl : y ∈ U l)
    (h : height y < 0) : t.devK l y = t.chg k l • t.devK k y := by
  rw [t.devK_apply hk, t.devK_apply hl, devRay, devRay, devV, devV, if_neg (not_le.2 h),
    if_neg (not_le.2 h), hs_smul_def,
    DSTriangle.linRaySmul_ray _ ((LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y))]
  show _ = DSTriangle.ray ((t.σ l * t.σ k) (t.σ k (t.foldV y)))
  rw [LinearEquiv.mul_apply, t.σ_σ]

theorem exists_chartChange (k l : Fin 3) {y : Dbl} (hy : y ∈ U k ∩ U l) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, t.devK l z = g • t.devK k z := by
  by_cases hkl : k = l
  · subst hkl
    exact ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  have hO : ∀ᶠ z in 𝓝 y, z ∈ U k ∩ U l := ((isOpen_U k).inter (isOpen_U l)).mem_nhds hy
  rcases lt_or_gt_of_ne (height_ne_zero_of_mem_U hkl hy.1 hy.2) with h | h
  · refine ⟨t.chg k l, ?_⟩
    filter_upwards [hO, (isOpen_lt continuous_height continuous_const).mem_nhds h] with z hz hz'
    exact t.devK_eq_of_neg hz.1 hz.2 hz'
  · refine ⟨1, ?_⟩
    filter_upwards [hO, (isOpen_lt continuous_const continuous_height).mem_nhds h] with z hz hz'
    rw [one_smul]
    exact t.devK_eq_of_nonneg hz.1 hz.2 (le_of_lt hz')

/-- **The double of the triangle, a singular HS-structure on `𝕊²`**: singular set the three vertices,
atlas the three side charts, whose changes are `1` on the upper copy and `σ_l σ_k` on the lower. -/
def double : SingularHSStructure Dbl where
  sing := range vertex
  atlas := range t.devK
  compatible := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact symm_trans_mem_gxGroupoid fun y hy =>
      t.exists_chartChange k l (by rwa [t.devK_source, t.devK_source] at hy)
  support_eq := by
    ext y
    rw [mem_support, mem_compl_iff, ← exists_mem_U_iff]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, hy⟩
      exact ⟨k, by rw [← t.devK_source]; exact hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨t.devK k, ⟨k, rfl⟩, by rw [t.devK_source]; exact hk⟩

theorem double_sing : t.double.sing = range vertex := rfl

/-- **Exactly three singular points.** -/
theorem ncard_sing : t.double.sing.ncard = 3 := by
  rw [double_sing, ← image_univ, ncard_image_of_injective _ vertex_injective, ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **On the upper copy the side chart is the fold.** -/
theorem devK_eq_fold {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (h : 0 ≤ height y) :
    t.devK k y = t.fold y := by
  rw [t.devK_apply hy, devRay, devV, if_pos h]; rfl

theorem devK_eq_σ_fold {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (h : height y < 0) :
    t.devK k y = linRaySmul (t.σ k) (t.fold y) := by
  rw [t.devK_apply hy, devRay, devV, if_neg (not_le.2 h), fold,
    DSTriangle.linRaySmul_ray _ (t.foldV_ne_zero y)]

end SideTriangle

/-! ## 3. Polar coordinates at a vertex: the double less a side is a part of the suspension -/

open TorusPillow (polarPt polarPt_zero continuous_polarPt coe_polarPt polarPt_inj exists_polarPt)

section Circle

variable {γ : ℝ} [hF : Fact (0 < 2 * γ)]

theorem γ_pos : 0 < γ := by linarith [hF.out]

theorem polarPt_pi (a : ℝ) : polarPt a π = -HS.pole 2 := arcPt_pi _ _

/-- **The fold of the suspension of `ℝ/2γℤ` onto the lune of angle `γ`** from the pole to its
antipode: `[φ, t] ↦` the point at angle `t` from the pole in the direction `|φ|`, `|φ| ≤ γ`. -/
def foldC : BiSusp (AddCircle (2 * γ)) → HS 2 :=
  BiSusp.lift (fun σ t => polarPt ‖σ‖ t) (fun σ σ' => by rw [polarPt_zero, polarPt_zero])
    (fun σ σ' => by rw [polarPt_pi, polarPt_pi])

theorem foldC_mk (σ : AddCircle (2 * γ)) (t : Icc (0 : ℝ) π) :
    foldC (BiSusp.mk σ t) = polarPt ‖σ‖ t := rfl

theorem continuous_foldC : Continuous (foldC (γ := γ)) := by
  refine BiSusp.continuous_lift _ _ ?_
  exact continuous_polarPt.comp (f := fun q : AddCircle (2 * γ) × Icc (0 : ℝ) π => (‖q.1‖, (q.2 : ℝ)))
    ((continuous_norm.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))

/-- `φ ↦ sin (π φ / γ)` on `ℝ/2γℤ`: it has the sign of `φ ∈ ]−γ, γ[`. -/
def sgC (σ : AddCircle (2 * γ)) : ℝ := sin (π * angRep (2 * γ) σ / γ)

theorem sgC_coe (a : ℝ) : sgC (a : AddCircle (2 * γ)) = sin (π * a / γ) := by
  have h : ((angRep (2 * γ) (a : AddCircle (2 * γ)) : ℝ) : AddCircle (2 * γ)) = a := coe_angRep _
  rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul] at hn
  have hγ := (γ_pos (γ := γ)).ne'
  have e : π * a / γ = π * angRep (2 * γ) (a : AddCircle (2 * γ)) / γ + n * (2 * π) := by
    field_simp; linear_combination -hn
  rw [sgC, e, sin_add_int_mul_two_pi]

theorem continuous_sgC : Continuous (sgC (γ := γ)) := by
  refine (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ)
    (N := AddSubgroup.zmultiples (2 * γ))).continuous_comp_iff.1 ?_
  have e : (sgC (γ := γ)) ∘ (QuotientAddGroup.mk : ℝ → AddCircle (2 * γ)) =
    fun a => sin (π * a / γ) := funext fun a => sgC_coe a
  rw [e]; fun_prop

theorem sgC_pos {a : ℝ} (h0 : 0 < a) (h : a < γ) : 0 < sgC (a : AddCircle (2 * γ)) := by
  rw [sgC_coe]
  refine sin_pos_of_pos_of_lt_pi (by have := γ_pos (γ := γ); positivity) ?_
  rw [div_lt_iff₀ γ_pos]; exact mul_lt_mul_of_pos_left h pi_pos

theorem sgC_neg {a : ℝ} (h0 : a < 0) (h : -γ < a) : sgC (a : AddCircle (2 * γ)) < 0 := by
  have := sgC_pos (γ := γ) (a := -a) (by linarith) (by linarith)
  rw [sgC_coe] at this ⊢
  rw [mul_neg, neg_div, sin_neg] at this
  linarith

/-- The sheet function of the suspension: positive over `]0, γ[`, negative over `]−γ, 0[`. -/
def sheet : BiSusp (AddCircle (2 * γ)) → ℝ :=
  BiSusp.lift (fun σ t => sin t * sgC σ) (fun σ σ' => by simp) (fun σ σ' => by simp)

theorem sheet_mk (σ : AddCircle (2 * γ)) (t : Icc (0 : ℝ) π) :
    sheet (BiSusp.mk σ t) = sin t * sgC σ := rfl

theorem continuous_sheet : Continuous (sheet (γ := γ)) := by
  refine BiSusp.continuous_lift _ _ ?_
  exact (continuous_sin.comp (continuous_subtype_val.comp continuous_snd)).mul
    (continuous_sgC.comp continuous_fst)

theorem norm_coe_of_abs_le {a : ℝ} (h : |a| ≤ γ) : ‖(a : AddCircle (2 * γ))‖ = |a| := by
  have hγ := γ_pos (γ := γ)
  rw [AddCircle.norm_coe_eq_abs_iff (2 * γ) hF.out.ne', abs_of_pos hF.out]; linarith

theorem norm_coe_reflect {a : ℝ} (h : |2 * γ - a| ≤ γ) :
    ‖(a : AddCircle (2 * γ))‖ = |2 * γ - a| := by
  rw [← norm_coe_of_abs_le h, AddCircle.coe_sub, AddCircle.coe_period, zero_sub, norm_neg]

/-- Every point of the suspension is `[a, t]`, `−γ ≤ a < γ`. -/
theorem exists_rep (x : BiSusp (AddCircle (2 * γ))) :
    ∃ a : ℝ, ∃ t : Icc (0 : ℝ) π, a ∈ Ico (-γ) γ ∧ x = BiSusp.mk (a : AddCircle (2 * γ)) t := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  have := angRep_mem σ
  exact ⟨angRep (2 * γ) σ, t, ⟨by linarith [this.1], by linarith [this.2]⟩, by rw [coe_angRep]⟩

/-- `polarPt a t` is a positive multiple of `(cos t, sin t cos a, sin t sin a)`. -/
theorem polarPt_eq_smul (a t : ℝ) : ∃ c : ℝ, 0 < c ∧
    (polarPt a t : 𝕄) = c • mink3 (cos t) (sin t * cos a) (sin t * sin a) := by
  obtain ⟨c, hc, h1, h2⟩ := coe_polarPt a t
  refine ⟨c, hc, mink3_ext ?_ ?_ ?_⟩
  · rw [h1]; simp
  · rw [h2]
    simp [Complex.orthonormalBasisOneI_repr_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      mul_assoc]
  · rw [h2]
    simp [Complex.orthonormalBasisOneI_repr_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      mul_assoc]

/-- `⟨(0, p, q), polarPt a t⟩ = c sin t (p cos a + q sin a)`, `c > 0`. -/
theorem minkB_polarPt (a t : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ p q : ℝ,
    minkB (mink3 0 p q) (polarPt a t) = c * (sin t * (p * cos a + q * sin a)) := by
  obtain ⟨c, hc, e⟩ := polarPt_eq_smul a t
  refine ⟨c, hc, fun p q => ?_⟩
  rw [e, minkB_smul_right, minkB_coords]
  simp [-mul_eq_mul_left_iff]
  ring

end Circle

theorem fin3_cases : ∀ i j j' l : Fin 3, i ≠ j → i ≠ j' → j ≠ j' → l = i ∨ l = j ∨ l = j' := by
  decide

namespace SideTriangle

variable {t : SideTriangle}

/-- **The vertex `i` is in normal position**: `v_i` is the pole `(1, 0, 0)`, and the sides `j`, `j'`
through it are in the directions `0` and `γ ∈ ]0, π[`. -/
structure IsPolar (t : SideTriangle) (i j j' : Fin 3) (γ : ℝ) : Prop where
  hj : i ≠ j
  hj' : i ≠ j'
  hjj' : j ≠ j'
  pos : 0 < γ
  lt : γ < π
  pole : t.v i = ((HS.pole 2 : HS 2) : 𝕄)
  side : t.n j = mink3 0 0 1
  side' : t.n j' = mink3 0 (sin γ) (-cos γ)

namespace IsPolar

variable {i j j' : Fin 3} {γ : ℝ} [hF : Fact (0 < 2 * γ)] (h : t.IsPolar i j j' γ)

include h

theorem μ_signs (a s : ℝ) : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ t.μ j (polarPt a s) = c * (sin s * sin a) ∧
    t.μ j' (polarPt a s) = c' * (sin s * sin (γ - a)) := by
  obtain ⟨c, hc, H⟩ := minkB_polarPt a s
  refine ⟨c / minkB (t.n j) (t.v j), c / minkB (t.n j') (t.v j'), div_pos hc (t.inside j),
    div_pos hc (t.inside j'), ?_, ?_⟩
  · rw [μ]; nth_rewrite 1 [h.side]; rw [H]; ring
  · rw [μ]; nth_rewrite 1 [h.side']; rw [H, sin_sub]; ring

theorem forall_iff {P : Fin 3 → Prop} : (∀ l, P l) ↔ P i ∧ P j ∧ P j' :=
  ⟨fun H => ⟨H i, H j, H j'⟩, fun ⟨h1, h2, h3⟩ l => by
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl <;> assumption⟩

/-- The lune: the points in a direction `a ∈ [0, γ]` are on the good side of the sides `j`, `j'`. -/
theorem polarPt_mem {a s : ℝ} (ha : a ∈ Icc 0 γ) (hs : s ∈ Icc (0 : ℝ) π)
    (h0 : 0 ≤ t.μ i (polarPt a s)) : (polarPt a s : 𝕄) ∈ t.T := by
  obtain ⟨c, c', hc, hc', h1, h2⟩ := h.μ_signs a s
  have hs' := sin_nonneg_of_mem_Icc hs
  refine h.forall_iff.2 ⟨h0, ?_, ?_⟩
  · rw [h1]; exact mul_nonneg hc.le (mul_nonneg hs' (sin_nonneg_of_mem_Icc ⟨ha.1, ha.2.trans h.lt.le⟩))
  · rw [h2]; exact mul_nonneg hc'.le (mul_nonneg hs' (sin_nonneg_of_mem_Icc
      ⟨by linarith [ha.2], by linarith [ha.1, h.lt]⟩))

theorem μ_pole : t.μ i ((HS.pole 2 : HS 2) : 𝕄) = 1 := by
  rw [← h.pole, μ, div_self (t.inside i).ne']

theorem μ_neg_pole : t.μ i ((-HS.pole 2 : HS 2) : 𝕄) = -1 := by
  rw [coe_neg_hs, ← neg_one_smul ℝ, μ_smul, h.μ_pole]; norm_num

omit hF in
theorem abs_mem {a : ℝ} (ha : a ∈ Ico (-γ) γ) : |a| ∈ Icc 0 γ :=
  ⟨abs_nonneg a, abs_le.2 ⟨ha.1, ha.2.le⟩⟩

/-- The closed part of the suspension over the triangle. -/
def _root_.GX.HSTri.SideTriangle.Pk (t : SideTriangle) (i : Fin 3) (γ : ℝ) [Fact (0 < 2 * γ)] :
    Set (BiSusp (AddCircle (2 * γ))) := {x | 0 ≤ t.μ i (foldC x)}

/-- **The open part of the suspension over the triangle less the side `i`.** -/
def _root_.GX.HSTri.SideTriangle.Pv (t : SideTriangle) (i : Fin 3) (γ : ℝ) [Fact (0 < 2 * γ)] :
    Set (BiSusp (AddCircle (2 * γ))) := {x | 0 < t.μ i (foldC x)}

/-- **The polar map**: the point of the double over `foldC x`, on the upper copy over `[0, γ]`, on
the lower copy over `[−γ, 0]`. -/
def _root_.GX.HSTri.SideTriangle.polar (t : SideTriangle) (γ : ℝ) [Fact (0 < 2 * γ)]
    (x : BiSusp (AddCircle (2 * γ))) : Dbl := mkD (t.nrm (foldC x)) (sheet x)

omit h in
theorem isOpen_Pv : IsOpen (t.Pv i γ) := isOpen_lt continuous_const
  ((t.continuous_μ i).comp (continuous_subtype_val.comp continuous_foldC))

omit h in
theorem isCompact_Pk : IsCompact (t.Pk i γ) := by
  haveI : CompactSpace (BiSusp (AddCircle (2 * γ))) := Quotient.compactSpace
  exact (isClosed_le continuous_const
    ((t.continuous_μ i).comp (continuous_subtype_val.comp continuous_foldC))).isCompact

omit h in
theorem Pv_subset : t.Pv i γ ⊆ t.Pk i γ := fun x hx =>
  le_of_lt (show 0 < t.μ i (foldC x) from hx)

theorem foldC_mem {x : BiSusp (AddCircle (2 * γ))} (hx : x ∈ t.Pk i γ) : (foldC x : 𝕄) ∈ t.T := by
  obtain ⟨a, s, ha, rfl⟩ := exists_rep x
  have hx' : 0 ≤ t.μ i (foldC (BiSusp.mk (a : AddCircle (2 * γ)) s)) := hx
  rw [foldC_mk, norm_coe_of_abs_le (abs_mem h ha).2] at hx' ⊢
  exact h.polarPt_mem (abs_mem h ha) s.2 hx'

theorem nrm_foldC_mem {x : BiSusp (AddCircle (2 * γ))} (hx : x ∈ t.Pk i γ) :
    t.nrm (foldC x) ∈ K := t.nrm_mem (h.foldC_mem hx) (raySphere_ne_zero _)

/-- **The polar map covers the fold.** -/
theorem fold_polar {x : BiSusp (AddCircle (2 * γ))} (hx : x ∈ t.Pk i γ) :
    t.fold (t.polar γ x) = foldC x := t.fold_mkD (h.foldC_mem hx) _

theorem bary_polar_pos_iff {x : BiSusp (AddCircle (2 * γ))} (hx : x ∈ t.Pk i γ) (l : Fin 3) :
    0 < bary (t.polar γ x) l ↔ 0 < t.μ l (foldC x) := by
  rw [polar, bary_mkD (h.nrm_foldC_mem hx), t.bc_nrm_pos_iff (h.foldC_mem hx) (raySphere_ne_zero _)]

theorem continuousOn_polar : ContinuousOn (t.polar γ) (t.Pk i γ) := by
  refine continuousOn_mkD (t.continuousOn_nrm (continuous_subtype_val.comp continuous_foldC).continuousOn
    (fun x hx => h.foldC_mem hx) fun x _ => raySphere_ne_zero _) continuous_sheet.continuousOn
    (fun x hx => h.nrm_foldC_mem hx) fun x hx h0 => ?_
  obtain ⟨a, s, ha, rfl⟩ := exists_rep x
  obtain ⟨c, c', -, -, h1, h2⟩ := h.μ_signs |a| s
  have hi := t.bc_nrm_eq_zero_iff (h.foldC_mem hx) (raySphere_ne_zero _)
  rw [foldC_mk, norm_coe_of_abs_le (abs_mem h ha).2] at hi ⊢
  rw [sheet_mk, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact ⟨j, (hi j).2 (by rw [h1, h0]; ring)⟩
  · rcases lt_trichotomy a 0 with h3 | h3 | h3
    · rcases ha.1.eq_or_lt with h4 | h4
      · refine ⟨j', (hi j').2 ?_⟩
        rw [h2, ← h4, abs_neg, abs_of_pos h.pos, sub_self, sin_zero]; ring
      · exact absurd h0 (sgC_neg h3 h4).ne
    · exact ⟨j, (hi j).2 (by rw [h1, h3, abs_zero, sin_zero]; ring)⟩
    · exact absurd h0 (sgC_pos h3 ha.2).ne'

/-- On the open part, `t < π`. -/
theorem lt_pi {a : ℝ} {s : Icc (0 : ℝ) π} (hx : BiSusp.mk (a : AddCircle (2 * γ)) s ∈ t.Pv i γ) :
    (s : ℝ) < π := by
  refine lt_of_le_of_ne s.2.2 fun h' => ?_
  have hx' : 0 < t.μ i (foldC (BiSusp.mk (a : AddCircle (2 * γ)) s)) := hx
  rw [foldC_mk, h', polarPt_pi, h.μ_neg_pole] at hx'
  linarith

theorem height_polar {a : ℝ} {s : Icc (0 : ℝ) π} (hx : BiSusp.mk (a : AddCircle (2 * γ)) s ∈ t.Pv i γ)
    (hs : 0 < (s : ℝ)) (ha : a ∈ Ioo (-γ) γ) :
    (0 < a → 0 < height (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s))) ∧
      (a < 0 → height (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) < 0) := by
  have hsin := sin_pos_of_pos_of_lt_pi hs (h.lt_pi hx)
  have hb : a ≠ 0 → ∀ l, 0 < bc l (t.nrm (foldC (BiSusp.mk (a : AddCircle (2 * γ)) s))) := fun h0 l => by
    rw [t.bc_nrm_pos_iff (h.foldC_mem (Pv_subset hx)) (raySphere_ne_zero _)]
    revert l
    refine h.forall_iff.2 ⟨hx, ?_, ?_⟩
    all_goals
      obtain ⟨c, c', hc, hc', h1, h2⟩ := h.μ_signs |a| s
      have habs := abs_lt.2 ha
      have h0' := abs_pos.2 h0
      rw [foldC_mk, norm_coe_of_abs_le habs.le]
    · rw [h1]; exact mul_pos hc (mul_pos hsin (sin_pos_of_pos_of_lt_pi h0' (habs.trans h.lt)))
    · rw [h2]; exact mul_pos hc' (mul_pos hsin (sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [h.lt])))
  constructor
  · intro h0
    refine height_mkD_pos (hb h0.ne') ?_
    rw [sheet_mk]; exact (mul_pos hsin (sgC_pos h0 ha.2)).le
  · intro h0
    refine height_mkD_neg (hb h0.ne) ?_
    rw [sheet_mk]; exact mul_neg_of_pos_of_neg hsin (sgC_neg h0 ha.1)

theorem injOn_polar : InjOn (t.polar γ) (t.Pv i γ) := by
  intro x hx x' hx' he
  have hf : foldC x = foldC x' := by
    rw [← h.fold_polar (Pv_subset hx), he, h.fold_polar (Pv_subset hx')]
  obtain ⟨a, s, ha, rfl⟩ := exists_rep x
  obtain ⟨a', s', ha', rfl⟩ := exists_rep x'
  have hs := h.lt_pi hx
  have hs' := h.lt_pi hx'
  have hA := abs_mem h ha
  have hA' := abs_mem h ha'
  rw [foldC_mk, foldC_mk, norm_coe_of_abs_le hA.2, norm_coe_of_abs_le hA'.2] at hf
  obtain ⟨h1, h2⟩ := polarPt_inj ⟨s.2.1, hs⟩ ⟨s'.2.1, hs'⟩ hf
  obtain rfl : s = s' := Subtype.ext h1
  rcases s.2.1.eq_or_lt with h0 | h0
  · rw [BiSusp.mk_eq_mk]; exact Or.inr (Or.inl ⟨h0.symm, h0.symm⟩)
  have h3 : |a| = |a'| := by
    have h4 := h2 h0
    have e : ∀ b : ℝ, |b| ∈ Icc 0 γ → angRep (2 * π) ((|b| : ℝ) : AddCircle (2 * π)) = |b| := fun b hb =>
      angRep_coe (by rw [abs_abs]; linarith [hb.2, h.lt])
    rw [← e a hA, h4, e a' hA']
  rcases abs_eq_abs.1 h3 with h4 | h4
  · rw [h4]
  · -- opposite angles
    subst h4
    rcases eq_or_ne a' 0 with h5 | h5
    · rw [h5, neg_zero]
    rcases ha'.1.eq_or_lt with h6 | h6
    · linarith [ha.2]
    have k1 := h.height_polar hx h0 ⟨by linarith [ha'.2], ha.2⟩
    have k2 := h.height_polar hx' h0 ⟨h6, ha'.2⟩
    rw [he] at k1
    rcases lt_or_gt_of_ne h5 with h7 | h7
    · linarith [k1.1 (by linarith), k2.2 h7]
    · linarith [k1.2 (by linarith), k2.1 h7]

/-- **The polar map is onto the double less the side `i`.** -/
theorem image_polar : t.polar γ '' t.Pv i γ = {y | 0 < bary y i} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h.bary_polar_pos_iff (Pv_subset hx) i).2 hx
  · intro hy
    have hr : (t.fold y : 𝕄) ∈ t.T := t.fold_mem y
    have hri : 0 < t.μ i (t.fold y) := by
      rw [← t.bc_nrm_pos_iff hr (raySphere_ne_zero _), nrm_fold]; exact hy
    -- an angle in `[0, γ]`
    have key : ∃ b ∈ Icc 0 γ, ∃ s : Icc (0 : ℝ) π, t.fold y = polarPt b s := by
      obtain ⟨b₀, s, hs, e⟩ := exists_polarPt (t.fold y)
      rcases hs.1.eq_or_lt with h0 | h0
      · exact ⟨0, ⟨le_rfl, h.pos.le⟩, ⟨s, hs⟩, by
          rw [e]; show polarPt b₀ s = polarPt 0 s; rw [← h0, polarPt_zero, polarPt_zero]⟩
      rcases hs.2.eq_or_lt with h1 | h1
      · rw [e, h1, polarPt_pi, h.μ_neg_pole] at hri; linarith
      set b := angRep (2 * π) (b₀ : AddCircle (2 * π)) with hb
      have eb : t.fold y = polarPt b s := by
        rw [e]; exact TorusPillow.polarPt_periodic (coe_angRep _).symm s
      have hbm := angRep_mem (b₀ : AddCircle (2 * π))
      rw [← hb] at hbm
      have hsin := sin_pos_of_pos_of_lt_pi h0 h1
      obtain ⟨c, c', hc, hc', h2, h3⟩ := h.μ_signs b s
      have k1 := hr j
      have k2 := hr j'
      rw [eb, h2, mul_nonneg_iff_of_pos_left hc, mul_nonneg_iff_of_pos_left hsin] at k1
      rw [eb, h3, mul_nonneg_iff_of_pos_left hc', mul_nonneg_iff_of_pos_left hsin] at k2
      have hγπ := h.lt
      have hγ0 := h.pos
      have m1 : -π ≤ b := by linarith [hbm.1]
      have m2 : b < π := by linarith [hbm.2]
      rcases le_or_gt 0 b with m3 | m3
      · refine ⟨b, ⟨m3, ?_⟩, ⟨s, hs⟩, eb⟩
        by_contra hc
        rw [not_le] at hc
        have := sin_neg_of_neg_of_neg_pi_lt (x := γ - b) (by linarith) (by linarith)
        linarith
      · rcases m1.eq_or_lt with m4 | m4
        · -- `b = −π`: excluded by the side `j'`
          rw [← m4, sub_neg_eq_add, sin_add_pi] at k2
          linarith [sin_pos_of_pos_of_lt_pi hγ0 hγπ]
        · linarith [sin_neg_of_neg_of_neg_pi_lt m3 m4]
    obtain ⟨b, hb, s, e⟩ := key
    have hbabs : |b| = b := abs_of_nonneg hb.1
    -- the sign of the sheet
    have main : ∀ a : ℝ, |a| = b → (0 < height y → 0 ≤ sheet (BiSusp.mk (a : AddCircle (2 * γ)) s)) →
        (height y < 0 → sheet (BiSusp.mk (a : AddCircle (2 * γ)) s) < 0) →
        y ∈ t.polar γ '' t.Pv i γ := by
      intro a ha h1 h2
      have hfo : foldC (BiSusp.mk (a : AddCircle (2 * γ)) s) = t.fold y := by
        rw [foldC_mk, norm_coe_of_abs_le (ha.le.trans hb.2), ha, e]
      refine ⟨BiSusp.mk (a : AddCircle (2 * γ)) s, ?_, ?_⟩
      · show 0 < t.μ i (foldC _)
        rw [hfo]; exact hri
      · rw [polar, hfo, nrm_fold]
        exact mkD_eq h1 h2
    have hint : height y ≠ 0 → 0 < sin (s : ℝ) ∧ b ∈ Ioo 0 γ := fun hne => by
      have hp : ∀ l, 0 < t.μ l (polarPt b s) := fun l => by
        rw [← e, ← t.bc_nrm_pos_iff hr (raySphere_ne_zero _), nrm_fold]; exact bary_pos hne l
      obtain ⟨c, c', hc, hc', h2, h3⟩ := h.μ_signs b s
      have k1 := hp j
      have k2 := hp j'
      rw [h2, mul_pos_iff_of_pos_left hc] at k1
      rw [h3, mul_pos_iff_of_pos_left hc'] at k2
      have hs0 : 0 < sin (s : ℝ) := lt_of_le_of_ne (sin_nonneg_of_mem_Icc s.2) fun h' => by
        rw [← h', zero_mul] at k1; exact lt_irrefl _ k1
      refine ⟨hs0, lt_of_le_of_ne hb.1 fun h' => ?_, lt_of_le_of_ne hb.2 fun h' => ?_⟩
      · rw [← h', sin_zero, mul_zero] at k1; exact lt_irrefl _ k1
      · rw [h', sub_self, sin_zero, mul_zero] at k2; exact lt_irrefl _ k2
    rcases lt_or_ge (height y) 0 with h0 | h0
    · obtain ⟨hs0, hb1, hb2⟩ := hint h0.ne
      exact main (-b) (by rw [abs_neg, hbabs]) (fun h' => absurd h0 h'.not_gt) fun _ => by
        rw [sheet_mk]; exact mul_neg_of_pos_of_neg hs0 (sgC_neg (by linarith) (by linarith))
    · refine main b hbabs (fun h' => ?_) fun h' => absurd h' (not_lt.2 h0)
      obtain ⟨hs0, hb1, hb2⟩ := hint h'.ne'
      rw [sheet_mk]; exact (mul_pos hs0 (sgC_pos hb1 hb2)).le

theorem isOpenMap_polar : IsOpenMap ((t.Pv i γ).restrict (t.polar γ)) :=
  isOpenMap_restrict_of_isCompact isCompact_Pk isOpen_Pv Pv_subset h.continuousOn_polar h.injOn_polar
    (by rw [h.image_polar]; exact isOpen_lt continuous_const (continuous_bary i))
    (fun x hK hV hU => by
      rw [h.image_polar] at hU
      exact hV ((h.bary_polar_pos_iff hK i).1 hU))

instance : Nonempty (BiSusp (AddCircle (2 * γ))) := ⟨BiSusp.north _⟩

/-- **The polar chart**, an open partial homeomorphism from the suspension of `ℝ/2γℤ` to the double. -/
def polarPH : OpenPartialHomeomorph (BiSusp (AddCircle (2 * γ))) Dbl :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (h.injOn_polar.toPartialEquiv _ _)
    (h.continuousOn_polar.mono Pv_subset) h.isOpenMap_polar isOpen_Pv

theorem polarPH_source : h.polarPH.source = t.Pv i γ := rfl

theorem polarPH_target : h.polarPH.target = {y | 0 < bary y i} := h.image_polar

theorem polarPH_apply (x : BiSusp (AddCircle (2 * γ))) : h.polarPH x = t.polar γ x := rfl

theorem north_mem : BiSusp.north (AddCircle (2 * γ)) ∈ t.Pv i γ := by
  show 0 < t.μ i (polarPt _ 0)
  rw [polarPt_zero, h.μ_pole]; exact one_pos

/-- **The apex goes to the vertex.** -/
theorem polar_north : t.polar γ (BiSusp.north (AddCircle (2 * γ))) = vertex i := by
  have hN := Pv_subset h.north_mem
  refine (eq_vertex_iff _ i).2 fun l hl => ?_
  have hf : foldC (BiSusp.north (AddCircle (2 * γ))) = HS.pole 2 := polarPt_zero _
  refine le_antisymm (not_lt.1 fun h' => ?_) (bary_nonneg _ _)
  rw [h.bary_polar_pos_iff hN, hf, ← h.pole, μ_pos_iff, t.orth i l hl] at h'
  exact lt_irrefl _ h'

/-- Off the apex, over the open sector `]−γ, γ[` the point is in the domain of the side chart `j`,
which reads `[a, s]` as the point at angle `s` in the direction `a`. -/
theorem read_side {a : ℝ} (ha : a ∈ Ioo (-γ) γ) {s : Icc (0 : ℝ) π}
    (hx : BiSusp.mk (a : AddCircle (2 * γ)) s ∈ t.Pv i γ) (hs : 0 < (s : ℝ)) :
    t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U j ∧
      t.devK j (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) = polarPt a s := by
  have habs := abs_lt.2 ha
  have hsin := sin_pos_of_pos_of_lt_pi hs (h.lt_pi hx)
  obtain ⟨c, c', hc, hc', h1, h2⟩ := h.μ_signs |a| s
  have hfC : foldC (BiSusp.mk (a : AddCircle (2 * γ)) s) = polarPt |a| s := by
    rw [foldC_mk, norm_coe_of_abs_le habs.le]
  have hU : t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U j := fun l hl => by
    rw [h.bary_polar_pos_iff (Pv_subset hx)]
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · exact hx
    · exact absurd rfl hl
    · rw [hfC, h2]
      exact mul_pos hc' (mul_pos hsin (sin_pos_of_pos_of_lt_pi (by linarith)
        (by linarith [abs_nonneg a, h.lt])))
  refine ⟨hU, ?_⟩
  obtain ⟨k1, k2⟩ := h.height_polar hx hs ha
  have hfo := h.fold_polar (Pv_subset hx)
  rw [hfC] at hfo
  rcases lt_trichotomy a 0 with h3 | h3 | h3
  · rw [t.devK_eq_σ_fold hU (k2 h3), hfo, abs_of_neg h3, linRaySmul_eq_iff]
    obtain ⟨d, hd, e1⟩ := polarPt_eq_smul (-a) s
    obtain ⟨d', hd', e2⟩ := polarPt_eq_smul a s
    refine ⟨d / d', div_pos hd hd', ?_⟩
    have hn : t.n j = mink3 0 0 1 := h.side
    rw [σ_apply, hn, minkB_coords, e1, e2, smul_smul, div_mul_cancel₀ _ hd'.ne']
    apply mink3_ext
    · simp
    · simp
    · simp; ring
  · subst h3
    have hz : 0 ≤ height (t.polar γ (BiSusp.mk ((0 : ℝ) : AddCircle (2 * γ)) s)) :=
      height_mkD_nonneg (h.nrm_foldC_mem (Pv_subset hx)) (by rw [sheet_mk, sgC_coe]; simp)
    rw [t.devK_eq_fold hU hz, hfo, abs_zero]
  · rw [t.devK_eq_fold hU (k1 h3).le, hfo, abs_of_pos h3]

end IsPolar

end SideTriangle

namespace SideTriangle

variable {t : SideTriangle}

namespace IsPolar

variable {i j j' : Fin 3} {γ : ℝ} [hF : Fact (0 < 2 * γ)] (h : t.IsPolar i j j' γ)

include h

/-- Over the open sector `]0, 2γ[` the point is in the domain of the side chart `j'`, which reads
`[a, s]` as the point at angle `s` in the direction `a`. -/
theorem read_side' {a : ℝ} (ha : a ∈ Ioo 0 (2 * γ)) {s : Icc (0 : ℝ) π}
    (hx : BiSusp.mk (a : AddCircle (2 * γ)) s ∈ t.Pv i γ) (hs : 0 < (s : ℝ)) :
    t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U j' ∧
      t.devK j' (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) = polarPt a s := by
  have hsin := sin_pos_of_pos_of_lt_pi hs (h.lt_pi hx)
  -- the angle `b ∈ ]0, γ]` of the fold
  obtain ⟨b, hb, hbn, hba⟩ : ∃ b ∈ Ioc 0 γ, ‖(a : AddCircle (2 * γ))‖ = b ∧
      ((a = b) ∨ (γ < a ∧ b = 2 * γ - a)) := by
    rcases le_or_gt a γ with h1 | h1
    · exact ⟨a, ⟨ha.1, h1⟩, by rw [norm_coe_of_abs_le (by rw [abs_of_pos ha.1]; exact h1),
        abs_of_pos ha.1], Or.inl rfl⟩
    · have : |2 * γ - a| = 2 * γ - a := abs_of_pos (by linarith [ha.2])
      exact ⟨2 * γ - a, ⟨by linarith [ha.2], by linarith⟩,
        by rw [norm_coe_reflect (by rw [this]; linarith), this], Or.inr ⟨h1, rfl⟩⟩
  obtain ⟨c, c', hc, hc', h1, h2⟩ := h.μ_signs b s
  have hfC : foldC (BiSusp.mk (a : AddCircle (2 * γ)) s) = polarPt b s := by rw [foldC_mk, hbn]
  have hU : t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U j' := fun l hl => by
    rw [h.bary_polar_pos_iff (Pv_subset hx)]
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · exact hx
    · rw [hfC, h1]
      exact mul_pos hc (mul_pos hsin (sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans_lt h.lt)))
    · exact absurd rfl hl
  refine ⟨hU, ?_⟩
  have hfo := h.fold_polar (Pv_subset hx)
  rw [hfC] at hfo
  rcases hba with h3 | ⟨h3, h4⟩
  · subst h3
    have hz : 0 ≤ height (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) := by
      refine height_mkD_nonneg (h.nrm_foldC_mem (Pv_subset hx)) ?_
      rw [sheet_mk]
      rcases hb.2.eq_or_lt with h5 | h5
      · rw [sgC_coe, h5, mul_div_cancel_right₀ _ h.pos.ne', sin_pi, mul_zero]
      · exact (mul_pos hsin (sgC_pos ha.1 h5)).le
    rw [t.devK_eq_fold hU hz, hfo]
  · have ea : (a : AddCircle (2 * γ)) = ((a - 2 * γ : ℝ) : AddCircle (2 * γ)) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    have hneg : height (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) < 0 := by
      rw [ea] at hx ⊢
      exact (h.height_polar hx hs ⟨by linarith, by linarith [ha.2, h.pos]⟩).2 (by linarith [ha.2])
    rw [t.devK_eq_σ_fold hU hneg, hfo, linRaySmul_eq_iff]
    obtain ⟨d, hd, e1⟩ := polarPt_eq_smul b s
    obtain ⟨d', hd', e2⟩ := polarPt_eq_smul a s
    refine ⟨d / d', div_pos hd hd', ?_⟩
    have hn : t.n j' = mink3 0 (sin γ) (-cos γ) := h.side'
    rw [σ_apply, hn, minkB_coords, e1, e2, smul_smul, div_mul_cancel₀ _ hd'.ne']
    have ha' : a = 2 * γ - b := by linarith
    have ec : cos a = cos (2 * γ) * cos b + sin (2 * γ) * sin b := by rw [ha', cos_sub]
    have es : sin a = sin (2 * γ) * cos b - cos (2 * γ) * sin b := by rw [ha', sin_sub]
    rw [cos_two_mul, sin_two_mul] at ec es
    have hg := sin_sq_add_cos_sq γ
    apply mink3_ext
    · simp
    · simp only [Prod.snd_sub, Prod.smul_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst]
      rw [ec]; linear_combination (-(2 * d * sin (s : ℝ) * cos b)) * hg
    · simp only [Prod.snd_sub, Prod.smul_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst]
      rw [es]; ring

/-- **The polar chart is an HS-isomorphism** from the open part `{μ_i > 0}` of the suspension of the
elliptic circle `ℝ/2γℤ` onto the double less the side `i`. -/
theorem isIso_polar : (coneApexDevData (2 * γ)).suspStructure.IsIso t.double h.polarPH := by
  -- a reading in one sector
  have key : ∀ (a₀ : ℝ) (I : Set ℝ) (k : Fin 3), IsOpen I → a₀ ∈ I →
      (∀ a ∈ I, ∀ s : Icc (0 : ℝ) π, BiSusp.mk (a : AddCircle (2 * γ)) s ∈ t.Pv i γ → 0 < (s : ℝ) →
        t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s) ∈ U k ∧
          t.devK k (t.polar γ (BiSusp.mk (a : AddCircle (2 * γ)) s)) = polarPt a s) →
      ∀ s : Icc (0 : ℝ) π, BiSusp.mk (a₀ : AddCircle (2 * γ)) s ∈ t.Pv i γ → 0 < (s : ℝ) →
        ∃ e ∈ (coneApexDevData (2 * γ)).suspStructure.atlas,
          BiSusp.mk (a₀ : AddCircle (2 * γ)) s ∈ e.source ∧ ∃ e' ∈ t.double.atlas,
          h.polarPH (BiSusp.mk (a₀ : AddCircle (2 * γ)) s) ∈ e'.source ∧
          ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 (BiSusp.mk (a₀ : AddCircle (2 * γ)) s),
            e' (h.polarPH y) = g • e y := by
    intro a₀ I k hI ha₀ hr s hx hs
    have hsπ := h.lt_pi hx
    have h0 : ‖((a₀ : AddCircle (2 * γ)) - (a₀ : AddCircle (2 * γ)))‖ < coneApexδ (2 * γ) := by
      rw [sub_self, norm_zero]; exact coneApexδ_pos _
    refine ⟨suspChart (coneApexChart (2 * γ) a₀) (coneApexW (2 * γ) a₀) (isConeLift_coneApexW a₀),
      ⟨_, _, isConeLift_coneApexW a₀, isLiftOf_coneApexW a₀, rfl⟩, ?_, t.devK k, ⟨k, rfl⟩, ?_, 1, ?_⟩
    · rw [suspChart_source]
      exact ⟨((a₀ : AddCircle (2 * γ)), s), ⟨by rw [coneApexChart_source]; exact h0, hs, hsπ⟩, rfl⟩
    · rw [t.devK_source]; exact (hr a₀ ha₀ s hx hs).1
    · have hq : ((a₀ : AddCircle (2 * γ)), s) ∈ BiSusp.regSet univ := ⟨trivial, hs, hsπ⟩
      have hev : ∀ᶠ q in 𝓝 ((a₀ : AddCircle (2 * γ)), s), BiSusp.mk' q ∈ t.Pv i γ :=
        BiSusp.continuous_mk'.continuousAt.eventually (isOpen_Pv.mem_nhds hx)
      have hang : ContinuousAt (fun q : AddCircle (2 * γ) × Icc (0 : ℝ) π =>
          a₀ + angRep (2 * γ) (q.1 - a₀)) ((a₀ : AddCircle (2 * γ)), s) :=
        continuousAt_chartAngle continuousAt_fst (by
          show ‖((a₀ : AddCircle (2 * γ)) - (a₀ : AddCircle (2 * γ)))‖ < _
          rw [sub_self, norm_zero]; linarith [h.pos])
      have hmem : a₀ + angRep (2 * γ) (((a₀ : AddCircle (2 * γ)), s).1 - (a₀ : AddCircle (2 * γ))) ∈ I := by
        have : angRep (2 * γ) ((a₀ : AddCircle (2 * γ)) - a₀) = 0 := by
          rw [sub_self, ← AddCircle.coe_zero, angRep_coe (by rw [abs_zero]; linarith [h.pos])]
        show a₀ + angRep (2 * γ) ((a₀ : AddCircle (2 * γ)) - a₀) ∈ I
        rw [this, add_zero]; exact ha₀
      have hspos : ∀ᶠ q : AddCircle (2 * γ) × Icc (0 : ℝ) π in 𝓝 ((a₀ : AddCircle (2 * γ)), s),
          0 < (q.2 : ℝ) := (isOpen_lt continuous_const
            (continuous_subtype_val.comp continuous_snd)).mem_nhds hs
      show ∀ᶠ y in 𝓝 (BiSusp.mk' ((a₀ : AddCircle (2 * γ)), s)), _
      rw [BiSusp.nhds_mk hq, eventually_map]
      filter_upwards [hev, hspos, hang.eventually (hI.mem_nhds hmem)] with q h1 h2 h3
      obtain ⟨σ, s'⟩ := q
      have e : ((a₀ + angRep (2 * γ) (σ - a₀) : ℝ) : AddCircle (2 * γ)) = σ := coe_chartAngle a₀ σ
      have h1' : BiSusp.mk ((a₀ + angRep (2 * γ) (σ - a₀) : ℝ) : AddCircle (2 * γ)) s' ∈ t.Pv i γ := by
        rw [e]; exact h1
      have := (hr _ h3 s' h1' h2).2
      rw [e] at this
      rw [one_smul]
      exact this
  have hreg : ∀ x ∈ t.Pv i γ, x ∉ BiSusp.poles (AddCircle (2 * γ)) →
      ∃ e ∈ (coneApexDevData (2 * γ)).suspStructure.atlas, x ∈ e.source ∧ ∃ e' ∈ t.double.atlas,
          h.polarPH x ∈ e'.source ∧ ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x,
            e' (h.polarPH y) = g • e y := by
    intro x hx hxp
    obtain ⟨a, s, ha, rfl⟩ := exists_rep x
    have hs := (BiSusp.notMem_poles_iff.1 hxp).1
    rcases ha.1.eq_or_lt with h1 | h1
    · have e : (a : AddCircle (2 * γ)) = (γ : AddCircle (2 * γ)) := by
        rw [← h1, ← sub_eq_zero, ← AddCircle.coe_sub, show -γ - γ = -(2 * γ) by ring,
          AddCircle.coe_neg, AddCircle.coe_period, neg_zero]
      rw [e] at hx ⊢
      exact key γ (Ioo 0 (2 * γ)) j' isOpen_Ioo ⟨h.pos, by linarith [h.pos]⟩
        (fun a ha s hx hs => h.read_side' ha hx hs) s hx hs
    · exact key a (Ioo (-γ) γ) j isOpen_Ioo ⟨h1, ha.2⟩
        (fun a ha s hx hs => h.read_side ha hx hs) s hx hs
  refine SingularHSStructure.isIso_of_exists_chart (fun x hx => ?_) fun x hx hxs => hreg x hx hxs
  constructor
  · intro hs
    by_contra hp
    obtain ⟨-, -, -, e', he', h2, -⟩ := hreg x hx hp
    have : h.polarPH x ∈ support t.double.atlas := mem_support.2 ⟨e', he', h2⟩
    rw [t.double.support_eq] at this
    exact this hs
  · intro hp
    obtain ⟨σ, s, rfl⟩ := BiSusp.mk_surjective x
    rcases hp with h1 | h1
    · have e : BiSusp.mk σ s = BiSusp.north (AddCircle (2 * γ)) :=
        BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h1, rfl⟩))
      exact ⟨i, by rw [e, polarPH_apply, h.polar_north]⟩
    · have hx' : 0 < t.μ i (polarPt ‖σ‖ s) := hx
      rw [show (s : ℝ) = π from h1, polarPt_pi, h.μ_neg_pole] at hx'
      linarith

/-- **The vertex in normal position is the apex of the suspension of `ℝ/2γℤ`**: cone angle `2γ`. -/
theorem isApexLink : t.double.IsApexLink (vertex i) (coneApexCircle (2 * γ)) := by
  have hN : BiSusp.north (AddCircle (2 * γ)) ∈ h.polarPH.source := h.north_mem
  have hv : h.polarPH (BiSusp.north (AddCircle (2 * γ))) = vertex i := h.polar_north
  refine ⟨coneApexDevData (2 * γ), h.polarPH.symm, ?_, h.isIso_polar.symm, ?_⟩
  · rw [← hv]; exact h.polarPH.map_source hN
  · rw [← hv, h.polarPH.left_inv hN]; rfl

end IsPolar

end SideTriangle

/-! ## 4. Moving a triangle; the angles; every time-like vertex is an apex -/

/-- A non-zero vector orthogonal to a unit time-like one is space-like. -/
theorem minkQ_pos_of_orth {u v : 𝕄} (hv : Causal.Flat.minkQ v = -1) (h : minkB u v = 0)
    (hu : u ≠ 0) : 0 < Causal.Flat.minkQ u := by
  rw [minkQ_coords] at hv ⊢
  rw [minkB_coords] at h
  set a := u.1; set b := u.2 0; set c := u.2 1
  set x := v.1; set y := v.2 0; set z := v.2 1
  have hx : 0 < x ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
  have e : x ^ 2 * (-a ^ 2 + b ^ 2 + c ^ 2) = b ^ 2 + c ^ 2 + (b * z - c * y) ^ 2 := by
    have h1 : a * x = b * y + c * z := by linarith
    have h2 : x ^ 2 = 1 + y ^ 2 + z ^ 2 := by linarith
    calc x ^ 2 * (-a ^ 2 + b ^ 2 + c ^ 2) = -(a * x) ^ 2 + (b ^ 2 + c ^ 2) * x ^ 2 := by ring
      _ = _ := by rw [h1, h2]; ring
  have hpos : 0 < b ^ 2 + c ^ 2 := by
    by_contra hc
    have hb0 : b = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
    have hc0 : c = 0 := by nlinarith [sq_nonneg b, sq_nonneg c]
    have ha0 : a = 0 := by
      rw [hb0, hc0] at h
      have : a * x = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact h'
      · rw [h'] at hx; norm_num at hx
    exact hu (mink3_ext ha0 hb0 hc0)
  have : 0 < x ^ 2 * (-a ^ 2 + b ^ 2 + c ^ 2) := by rw [e]; positivity
  exact (mul_pos_iff_of_pos_left hx).1 this

theorem minkB_neg_neg (u v : 𝕄) : minkB (-u) (-v) = minkB u v := by
  rw [minkB_coords, minkB_coords]; simp

namespace SideTriangle

variable (t : SideTriangle)

/-- The triangle moved by an element of `SO₀(1,2)`. -/
def map (g : Causal.Flat.lorentz 2) : SideTriangle where
  n k := (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.n k)
  v k := (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.v k)
  unit k := by rw [g.2.1]; exact t.unit k
  orth i j h := by rw [minkB_map g.2.1]; exact t.orth i j h
  inside i := by rw [minkB_map g.2.1]; exact t.inside i

theorem foldV_map (g : Causal.Flat.lorentz 2) (y : Dbl) :
    (t.map g).foldV y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.foldV y) := by
  simp only [foldV, map_sum, map_smul]; rfl

theorem devRay_map (g : Causal.Flat.lorentz 2) (k : Fin 3) (y : Dbl) :
    (t.map g).devRay k y = g • t.devRay k y := by
  have e : (t.map g).devV k y = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.devV k y) := by
    unfold devV
    rw [foldV_map]
    split_ifs
    · rfl
    · exact minkRefl_map _ (fun x y => minkB_map g.2.1 x y) (t.unit k) _ _
  rw [devRay, devRay, e, hs_smul_def, DSTriangle.linRaySmul_ray _ (t.devV_ne_zero k y)]

/-- The fold of the triangle moved by `g`. -/
theorem fold_map (g : Causal.Flat.lorentz 2) (y : Dbl) :
    (t.map g).fold y = g • t.fold y := by
  rw [fold, fold, foldV_map, hs_smul_def,
    DSTriangle.linRaySmul_ray _ (t.foldV_ne_zero y)]

/-- **Moving the triangle does not change the double**: the identity is an HS-isomorphism. -/
theorem isIso_map (g : Causal.Flat.lorentz 2) :
    t.double.IsIso (t.map g).double (OpenPartialHomeomorph.refl Dbl) := by
  refine SingularHSStructure.isIso_of_exists_chart (fun x _ => Iff.rfl) fun x _ hx => ?_
  obtain ⟨k, hk⟩ := (exists_mem_U_iff x).2 hx
  refine ⟨t.devK k, ⟨k, rfl⟩, by rw [devK_source]; exact hk, (t.map g).devK k, ⟨k, rfl⟩,
    by rw [devK_source]; exact hk, g, ?_⟩
  filter_upwards [(isOpen_U k).mem_nhds hk] with y hy
  show (t.map g).devK k y = _
  rw [devK_apply _ hy, devK_apply _ hy, devRay_map]

/-- The antipodal triangle. -/
def neg : SideTriangle where
  n k := -t.n k
  v k := -t.v k
  unit k := by rw [Causal.Flat.minkQ_neg]; exact t.unit k
  orth i j h := by rw [minkB_neg_neg]; exact t.orth i j h
  inside i := by rw [minkB_neg_neg]; exact t.inside i

theorem foldV_neg (y : Dbl) : t.neg.foldV y = -t.foldV y := by
  simp only [foldV, neg, smul_neg, Finset.sum_neg_distrib]

theorem devRay_neg (k : Fin 3) (y : Dbl) : t.neg.devRay k y = -t.devRay k y := by
  have e : t.neg.devV k y = -t.devV k y := by
    unfold devV
    rw [foldV_neg]
    split_ifs
    · rfl
    · rw [map_neg, σ_apply, σ_apply]
      show -(_ - (2 * minkB (-t.n k) (t.foldV y)) • -t.n k) = _
      rw [show minkB (-t.n k) (t.foldV y) = -minkB (t.n k) (t.foldV y) by
        rw [minkB_coords, minkB_coords]; simp; ring]
      module
  apply Subtype.ext
  rw [coe_devRay, e, norm_neg, smul_neg, coe_neg_hs, coe_devRay]

/-- **The double of the antipodal triangle is the antipodal structure of the double.** -/
theorem isIso_neg : t.neg.double.IsIso t.double.neg (OpenPartialHomeomorph.refl Dbl) := by
  refine SingularHSStructure.isIso_of_exists_chart (fun x _ => Iff.rfl) fun x _ hx => ?_
  obtain ⟨k, hk⟩ := (exists_mem_U_iff x).2 hx
  refine ⟨t.neg.devK k, ⟨k, rfl⟩, by rw [devK_source]; exact hk, _,
    SingularHSStructure.negChart_mem_neg ⟨k, rfl⟩,
    by rw [SingularHSStructure.negChart_source, devK_source]; exact hk, 1, ?_⟩
  filter_upwards [(isOpen_U k).mem_nhds hk] with y hy
  show SingularHSStructure.negChart (t.devK k) y = _
  rw [SingularHSStructure.negChart_apply, devK_apply _ hy, devK_apply _ hy, devRay_neg, one_smul]

/-- **The interior angle at the vertex `i`**: `cos α_i = −⟨n_j, n_k⟩`, `{i, j, k} = {0, 1, 2}`. -/
def angle (i : Fin 3) : ℝ := arccos (-minkB (t.n (i + 1)) (t.n (i + 2)))

theorem angle_neg (i : Fin 3) : t.neg.angle i = t.angle i := by
  show arccos (-minkB (-_) (-_)) = _
  rw [minkB_neg_neg]; rfl

/-- At a time-like vertex the two normals are not collinear. -/
theorem abs_gram_lt {i j j' : Fin 3} (hv : Causal.Flat.minkQ (t.v i) = -1) (hj : i ≠ j) (hj' : i ≠ j')
    (hjj' : j ≠ j') : minkB (t.n j) (t.n j') ^ 2 < 1 := by
  set c := minkB (t.n j) (t.n j') with hc
  have h0 : t.n j' - c • t.n j ≠ 0 := fun h => by
    have := t.inside j'
    rw [sub_eq_zero.1 h, minkB_smul_left, t.orth j' j hjj', mul_zero] at this
    exact lt_irrefl _ this
  have h1 : minkB (t.n j' - c • t.n j) (t.v i) = 0 := by
    rw [minkB_sub_left, minkB_smul_left, t.orth i j' hj'.symm, t.orth i j hj.symm]; ring
  have h2 := minkQ_pos_of_orth hv h1 h0
  have u : ∀ k, minkB (t.n k) (t.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, t.unit]
  rw [Causal.Flat.minkQ_eq_minkB, minkB_sub_left, minkB_sub_right, minkB_sub_right, minkB_smul_left,
    minkB_smul_left, minkB_smul_right, minkB_smul_right, u, u, minkB_comm (t.n j') (t.n j), ← hc] at h2
  nlinarith

theorem angle_eq {i j j' : Fin 3} (hj : i ≠ j) (hj' : i ≠ j') (hjj' : j ≠ j') :
    t.angle i = arccos (-minkB (t.n j) (t.n j')) := by
  have h : (j = i + 1 ∧ j' = i + 2) ∨ (j = i + 2 ∧ j' = i + 1) := by
    revert i j j'; decide
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [angle, minkB_comm]

theorem angle_mem {i : Fin 3} (hv : Causal.Flat.minkQ (t.v i) = -1) : t.angle i ∈ Ioo 0 π := by
  have h1 : i ≠ i + 1 := by clear * -; revert i; decide
  have h2 : i ≠ i + 2 := by clear * -; revert i; decide
  have h3 : i + 1 ≠ i + 2 := by clear * -; revert i; decide
  have h := (sq_lt_one_iff_abs_lt_one _).1 (t.abs_gram_lt hv h1 h2 h3)
  rw [abs_lt] at h
  exact ⟨arccos_pos.2 (by linarith), arccos_lt_pi.2 (by linarith)⟩

theorem cos_angle {i j j' : Fin 3} (hv : Causal.Flat.minkQ (t.v i) = -1) (hj : i ≠ j) (hj' : i ≠ j')
    (hjj' : j ≠ j') : cos (t.angle i) = -minkB (t.n j) (t.n j') := by
  have h := (sq_lt_one_iff_abs_lt_one _).1 (t.abs_gram_lt hv hj hj' hjj')
  rw [abs_lt] at h
  rw [t.angle_eq hj hj' hjj', cos_arccos (by linarith) (by linarith)]

/-- **Every future time-like vertex can be put in normal position** by an element of `SO₀(1,2)`,
with `γ` the interior angle. -/
theorem exists_isPolar {i : Fin 3} (hv : Causal.Flat.minkQ (t.v i) = -1) (h0 : 0 < (t.v i).1) :
    ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), (t.map g).IsPolar i j j' (t.angle i) := by
  -- one order of the two sides gives a direct frame
  have main : ∀ j j' : Fin 3, i ≠ j → i ≠ j' → j ≠ j' → 0 < vol3 (t.v i) (t.n j') (t.n j) →
      ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), (t.map g).IsPolar i j j' (t.angle i) := by
    intro j j' hj hj' hjj' hvol
    have hγ := t.angle_mem hv
    have hs := sin_pos_of_mem_Ioo hγ
    have hc := t.cos_angle hv hj hj' hjj'
    set γ := t.angle i
    have u : ∀ k, minkB (t.n k) (t.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, t.unit]
    have hcs := sin_sq_add_cos_sq γ
    set e₁ : 𝕄 := (sin γ)⁻¹ • t.n j' + ((sin γ)⁻¹ * cos γ) • t.n j with he₁
    have hjg : minkB (t.n j) (t.n j') = -cos γ := by linarith
    have F : IsOrthoFrame2 (t.v i) e₁ (t.n j) := by
      refine ⟨by rw [← Causal.Flat.minkQ_eq_minkB, hv], ?_, u j, ?_, ?_, ?_⟩
      · simp only [he₁, minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, u,
          minkB_comm (t.n j') (t.n j), hjg]
        field_simp
        linear_combination -hcs
      · rw [minkB_comm, he₁, minkB_add_left, minkB_smul_left, minkB_smul_left, t.orth i j' hj'.symm,
          t.orth i j hj.symm]; ring
      · rw [minkB_comm]; exact t.orth i j hj.symm
      · rw [he₁, minkB_add_left, minkB_smul_left, minkB_smul_left, u, minkB_comm (t.n j') (t.n j), hjg]
        ring
    have hv1 : vol3 (t.v i) e₁ (t.n j) = 1 := by
      refine F.vol3_eq_one ?_
      rw [he₁, vol3_comb_mid]; exact mul_pos (inv_pos.2 hs) hvol
    have hG := F.toLin_mem_lorentz h0 hv1
    let G : Causal.Flat.lorentz 2 := ⟨F.toLin, hG⟩
    have hinv : ∀ w z : 𝕄, F.toLin w = z → ((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) z = w :=
      fun w z h => by
        show F.toLin.symm z = w
        rw [← h, LinearEquiv.symm_apply_apply]
    refine ⟨G⁻¹, j, j', hj, hj', hjj', hγ.1, hγ.2, ?_, ?_, ?_⟩
    · have hp : ((HS.pole 2 : HS 2) : 𝕄) = mink3 1 0 0 := by
        apply mink3_ext <;> simp [HS.pole]
      refine hinv _ _ ?_
      rw [hp, F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3, he₁, zero_smul, zero_add, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ hs.ne', ← mul_assoc, mul_inv_cancel₀ hs.ne']
      module
  have h1 : i ≠ i + 1 := by clear * -; revert i; decide
  have h2 : i ≠ i + 2 := by clear * -; revert i; decide
  have h3 : i + 1 ≠ i + 2 := by clear * -; revert i; decide
  have hsq : 0 < vol3 (t.v i) (t.n (i + 2)) (t.n (i + 1)) ^ 2 := by
    have u : ∀ k, minkB (t.n k) (t.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, t.unit]
    have o : ∀ k, i ≠ k → minkB (t.v i) (t.n k) = 0 := fun k hk => by
      rw [minkB_comm]; exact t.orth i k hk.symm
    rw [vol3_sq_eq_neg_gram, u, u, o _ h1, o _ h2, ← Causal.Flat.minkQ_eq_minkB, hv,
      minkB_comm (t.n (i + 2)) (t.n (i + 1))]
    nlinarith [t.abs_gram_lt hv h1 h2 h3]
  rcases lt_trichotomy (vol3 (t.v i) (t.n (i + 2)) (t.n (i + 1))) 0 with h | h | h
  · refine main (i + 2) (i + 1) h2 h1 h3.symm ?_
    have : vol3 (t.v i) (t.n (i + 1)) (t.n (i + 2)) = -vol3 (t.v i) (t.n (i + 2)) (t.n (i + 1)) := by
      rw [vol3_eq, vol3_eq]; ring
    linarith
  · rw [h] at hsq; norm_num at hsq
  · exact main (i + 1) (i + 2) h1 h2 h3 h

/-- The elliptic circle of cone angle `θ`, over the pole or over its antipode. -/
def _root_.GX.HSTri.ellLink (b : Bool) (θ : ℝ) [Fact (0 < θ)] : GammaLinkCircle (AddCircle θ) :=
  bif b then coneApexCircle θ else (coneApexCircle θ).neg

section Ell

variable (b : Bool) (θ : ℝ) [Fact (0 < θ)]

theorem _root_.GX.HSTri.coneAngle_ellLink : (ellLink b θ).coneAngle = θ := by
  cases b
  · exact (GammaLinkCircle.coneAngle_neg _).trans coneAngle_coneApexCircle
  · exact coneAngle_coneApexCircle

theorem _root_.GX.HSTri.ellLink_pt_mem : (ellLink b θ).pt ∈ HS.piece 2 (hypPiece b) := by
  cases b
  · exact (neg_mem_hypPiece_iff false).2 HS.pole_mem_hypPlus
  · exact HS.pole_mem_hypPlus

theorem _root_.GX.HSTri.minkQ_ellLink : Causal.Flat.minkQ ((ellLink b θ).pt : 𝕄) < 0 :=
  minkQ_lt_zero_of_mem_hypPiece (ellLink_pt_mem b θ)

/-- An elliptic point of cone angle `< 2π` is not a regular point. -/
theorem _root_.GX.HSTri.ellLink_not_isRegular (h : θ < 2 * π) : ¬ (ellLink b θ).IsRegular := by
  rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike (minkQ_ellLink b θ), coneAngle_ellLink]
  exact h.ne

theorem _root_.GX.HSTri.ellLink_isPositive (h : θ < 2 * π) : (ellLink b θ).IsPositive := by
  have h' : (coneApexCircle θ).IsPositive := isPositive_coneApexCircle h
  cases b
  · exact (GammaLinkCircle.isPositive_neg_iff_of_timelike (minkQ_ellLink true θ)).2 h'
  · exact h'

end Ell

/-- **A time-like vertex of the double is an apex of cone angle twice the interior angle**, over the
future hyperbolic plane if it is future, over the past one if it is past. -/
theorem isApexLink_vertex {i : Fin 3} {b : Bool} (hv : Causal.Flat.minkQ (t.v i) = -1)
    (h0 : bif b then 0 < (t.v i).1 else (t.v i).1 < 0) [Fact (0 < 2 * t.angle i)] :
    t.double.IsApexLink (vertex i) (ellLink b (2 * t.angle i)) := by
  cases b
  · have hv' : Causal.Flat.minkQ (t.neg.v i) = -1 := by
      show Causal.Flat.minkQ (-_) = _
      rw [Causal.Flat.minkQ_neg, hv]
    have h0' : (t.v i).1 < 0 := h0
    have h1 : 0 < (t.neg.v i).1 := by
      show 0 < (-t.v i).1
      rw [Prod.fst_neg]; linarith
    obtain ⟨g, j, j', H⟩ := t.neg.exists_isPolar hv' h1
    rw [t.angle_neg] at H
    refine SingularHSStructure.IsApexLink.of_neg (C := coneApexCircle (2 * t.angle i)) ?_
    have h2 := (t.isIso_neg.symm.trans (t.neg.isIso_map g))
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h2
    exact SingularHSStructure.IsApexLink.of_isIso_refl h2 H.isApexLink
  · obtain ⟨g, j, j', H⟩ := t.exists_isPolar hv h0
    exact SingularHSStructure.IsApexLink.of_isIso_refl (t.isIso_map g) H.isApexLink

end SideTriangle

/-! ## 5. Triangles with one future vertex and two past vertices -/

/-- **« A triangle in `HS²`, with one vertex in the future hyperbolic region and two vertices in the
past hyperbolic region »** (l.2844–2845): `v 0 ∈ ℍ²₊`, `v 1, v 2 ∈ ℍ²₋`. -/
structure HSTriangle extends SideTriangle where
  v_unit : ∀ i, Causal.Flat.minkQ (v i) = -1
  future : 0 < (v 0).1
  past₁ : (v 1).1 < 0
  past₂ : (v 2).1 < 0

/-- The side of the vertex `i`: future for `i = 0`, past for `i = 1, 2`. -/
def sgV (i : Fin 3) : Bool := decide (i = 0)

theorem isTopologicalSurface_dbl : IsTopologicalSurface Dbl :=
  isTopologicalSurface_hs2.of_homeomorph (homeoSph2.trans hs2HomeomorphSph2.symm)

namespace HSTriangle

variable (T : HSTriangle)

theorem time_v (i : Fin 3) : bif sgV i then 0 < (T.v i).1 else (T.v i).1 < 0 := by
  fin_cases i
  · exact T.future
  · exact T.past₁
  · exact T.past₂

theorem angle_mem (i : Fin 3) : T.angle i ∈ Ioo 0 π := T.toSideTriangle.angle_mem (T.v_unit i)

instance factAngle (i : Fin 3) : Fact (0 < 2 * T.angle i) := ⟨by linarith [(T.angle_mem i).1]⟩

/-- **The three vertices are elliptic apices**, of cone angle twice the interior angle, the first over
`ℍ²₊`, the others over `ℍ²₋`. -/
theorem isApexLink (i : Fin 3) :
    T.double.IsApexLink (vertex i) (ellLink (sgV i) (2 * T.angle i)) :=
  T.toSideTriangle.isApexLink_vertex (T.v_unit i) (T.time_v i)

theorem cone_lt (i : Fin 3) : 2 * T.angle i < 2 * π := by linarith [(T.angle_mem i).2]

theorem vertex_mem_singPiece (i : Fin 3) : vertex i ∈ T.double.singPiece (hypPiece (sgV i)) :=
  ⟨_, inferInstance, _, T.isApexLink i, ellLink_pt_mem _ _⟩

theorem isSingularHSSurface : IsSingularHSSurface Dbl T.double := by
  refine ⟨isTopologicalSurface_dbl, ?_, ?_⟩
  · have : T.double.sing.Finite := finite_range _
    haveI := this.to_subtype
    infer_instance
  · rintro _ ⟨i, rfl⟩
    obtain ⟨Δ, φ, h1, h2, -⟩ := T.isApexLink i
    exact ⟨_, inferInstance, _, Δ, φ, h1, h2⟩

/-- **No vertex is a regular point.** -/
theorem link_not_isRegular (i : Fin 3) : ¬ (ellLink (sgV i) (2 * T.angle i)).IsRegular :=
  ellLink_not_isRegular _ _ (T.cone_lt i)

/-- `v 0`, `−v 1`, `−v 2` are future time-like. -/
def u (i : Fin 3) : 𝕄 := if i = 0 then T.v 0 else -T.v i

theorem u_future (i : Fin 3) : IsFutureTimelike (T.u i) := by
  have h : ∀ i, Causal.Flat.minkQ (T.v i) < 0 := fun i => by rw [T.v_unit]; norm_num
  have key : ∀ i, (T.v i).1 < 0 → IsFutureTimelike (-T.v i) := fun i hi => by
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_neg]; linarith
    · rw [Causal.Flat.minkQ_neg]; exact h i
  fin_cases i
  · exact ⟨T.future, h 0⟩
  · exact key 1 T.past₁
  · exact key 2 T.past₂

theorem minkB_u_neg (i j : Fin 3) : minkB (T.u i) (T.u j) < 0 :=
  minkB_neg_of_future ⟨(T.u_future i).1.le, (T.u_future i).2.le⟩
    (fun h => by have := (T.u_future i).1; rw [h] at this; exact lt_irrefl _ this) (T.u_future j)

theorem u_one : T.u 1 = -T.v 1 := if_neg (by decide)
theorem u_two : T.u 2 = -T.v 2 := if_neg (by decide)

/-- **The hyperbolic triangle `(−v₀, v₁, v₂)` is in `ℍ²₋`**: a non-zero vector of the lune with
`μ₀ ≤ 0` is past time-like. -/
theorem past_of_μ {z : 𝕄} (h0 : T.μ 0 z ≤ 0) (h1 : 0 ≤ T.μ 1 z) (h2 : 0 ≤ T.μ 2 z) (hz : z ≠ 0) :
    IsFutureTimelike (-z) := by
  set a := -T.μ 0 z with ha
  set b := T.μ 1 z
  set c := T.μ 2 z
  have ha0 : 0 ≤ a := by linarith
  have e : -z = a • T.u 0 + b • T.u 1 + c • T.u 2 := by
    rw [T.u_one, T.u_two, show T.u 0 = T.v 0 from if_pos rfl]
    conv_lhs => rw [T.eq_sum z, Fin.sum_univ_three]
    rw [ha]; module
  have hpos : 0 < a + b + c := by
    refine lt_of_le_of_ne (by positivity) fun h => hz ?_
    have h3 : a = 0 := by linarith
    have h4 : b = 0 := by linarith
    have h5 : c = 0 := by linarith
    rw [h3, h4, h5] at e
    simpa using e
  have f0 := (T.u_future 0).1
  have f1 := (T.u_future 1).1
  have f2 := (T.u_future 2).1
  have hor : 0 < a ∨ 0 < b ∨ 0 < c := by
    by_contra hc
    push Not at hc
    linarith [hc.1, hc.2.1, hc.2.2]
  constructor
  · rw [e]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rcases hor with h | h | h
    · linarith [mul_pos h f0, mul_nonneg h1 f1.le, mul_nonneg h2 f2.le]
    · linarith [mul_nonneg ha0 f0.le, mul_pos h f1, mul_nonneg h2 f2.le]
    · linarith [mul_nonneg ha0 f0.le, mul_nonneg h1 f1.le, mul_pos h f2]
  · have hu : ∀ i, minkB (T.u i) (T.u i) = -1 := fun i => by
      rw [← Causal.Flat.minkQ_eq_minkB]
      fin_cases i
      · exact T.v_unit 0
      · show Causal.Flat.minkQ (-_) = _
        rw [Causal.Flat.minkQ_neg]; exact T.v_unit 1
      · show Causal.Flat.minkQ (-_) = _
        rw [Causal.Flat.minkQ_neg]; exact T.v_unit 2
    have g01 := T.minkB_u_neg 0 1
    have g02 := T.minkB_u_neg 0 2
    have g12 := T.minkB_u_neg 1 2
    rw [e, Causal.Flat.minkQ_eq_minkB]
    simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, hu,
      minkB_comm (T.u 1) (T.u 0), minkB_comm (T.u 2) (T.u 0), minkB_comm (T.u 2) (T.u 1)]
    have k1 := mul_nonneg (mul_nonneg ha0 h1) (neg_nonneg.2 g01.le)
    have k2 := mul_nonneg (mul_nonneg ha0 h2) (neg_nonneg.2 g02.le)
    have k3 := mul_nonneg (mul_nonneg h1 h2) (neg_nonneg.2 g12.le)
    have k4 : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
      rcases hor with h | h | h <;> positivity
    nlinarith

/-- **The side `[v₁, v₂]` is in `ℍ²₋`**: a point of the double which is not read in `ℍ²₋` is off the
side `0`. -/
theorem bary_zero_pos {y : Dbl} (h : 0 ≤ Causal.Flat.minkQ (T.foldV y)) : 0 < bary y 0 := by
  refine lt_of_le_of_ne (bary_nonneg y 0) fun h0 => ?_
  have h1 := T.past_of_μ (z := T.foldV y) (by rw [T.μ_foldV, ← h0]) (by rw [T.μ_foldV]; exact bary_nonneg y 1)
    (by rw [T.μ_foldV]; exact bary_nonneg y 2) (T.foldV_ne_zero y)
  have h2 := h1.2
  rw [Causal.Flat.minkQ_neg] at h2
  linarith

/-- The triangle moved by an element of `SO₀(1,2)`. -/
def map (g : Causal.Flat.lorentz 2) : HSTriangle where
  toSideTriangle := T.toSideTriangle.map g
  v_unit i := by
    show Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v i)) = _
    rw [g.2.1]; exact T.v_unit i
  future := (lorentz.isFutureTimelike_apply g.2 (T.u_future 0)).1
  past₁ := by
    have := (lorentz.isFutureTimelike_apply g.2 (T.u_future 1)).1
    rw [T.u_one, map_neg, Prod.fst_neg] at this
    show ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 1)).1 < 0
    linarith
  past₂ := by
    have := (lorentz.isFutureTimelike_apply g.2 (T.u_future 2)).1
    rw [T.u_two, map_neg, Prod.fst_neg] at this
    show ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.v 2)).1 < 0
    linarith

end HSTriangle

section Fold

variable {γ : ℝ} [hF : Fact (0 < 2 * γ)]

/-- The signs of `polarPt b s` depend on `s` only. -/
theorem polarPt_past_iff (b s : ℝ) :
    IsFutureTimelike (-(polarPt b s : 𝕄)) ↔ cos s < 0 ∧ sin s ^ 2 < cos s ^ 2 := by
  obtain ⟨c, hc, e⟩ := polarPt_eq_smul b s
  have h1 : (-(polarPt b s : 𝕄)).1 = c * -cos s := by rw [e]; simp
  have h2 : Causal.Flat.minkQ (-(polarPt b s : 𝕄)) = c ^ 2 * (sin s ^ 2 - cos s ^ 2) := by
    rw [Causal.Flat.minkQ_neg, e, Causal.Flat.minkQ_smul, minkQ_coords]
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    linear_combination (c ^ 2 * sin s ^ 2) * sin_sq_add_cos_sq b
  show 0 < _ ∧ _ < 0 ↔ _
  rw [h1, h2, mul_pos_iff_of_pos_left hc, neg_pos]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hc'
    have := mul_nonneg (pow_pos hc 2).le (show 0 ≤ sin s ^ 2 - cos s ^ 2 by linarith)
    linarith
  · exact mul_neg_of_pos_of_neg (pow_pos hc 2) (by linarith)

/-- A point of the suspension over a past time-like vector is in its past hyperbolic part. -/
theorem mem_hypPart_false_of_foldC {x : BiSusp (AddCircle (2 * γ))}
    (h : IsFutureTimelike (-(foldC x : 𝕄))) :
    x ∈ (coneApexDevData (2 * γ)).suspStructure.hypPart false := by
  obtain ⟨a, s, ha, rfl⟩ := exists_rep x
  have e : (a : AddCircle (2 * γ)) = (coneApexDevData (2 * γ)).E (a / (2 * γ)) := by
    show _ = ((2 * γ * (a / (2 * γ)) : ℝ) : AddCircle (2 * γ))
    rw [mul_div_cancel₀ _ hF.out.ne']
  rw [foldC_mk, polarPt_past_iff] at h
  rw [e, AnnulusCollar.mem_hypPart_iff_arcPt _ coneApexCircle_pt_mem]
  exact (polarPt_past_iff _ _).2 h

theorem SideTriangle.IsPolar.lune_nonneg {t : SideTriangle} {i j j' : Fin 3} (h : t.IsPolar i j j' γ)
    (x : BiSusp (AddCircle (2 * γ))) (l : Fin 3) (hl : l ≠ i) : 0 ≤ t.μ l (foldC x) := by
  obtain ⟨a, s, ha, rfl⟩ := exists_rep x
  have hA := SideTriangle.IsPolar.abs_mem h ha
  obtain ⟨c, c', hc, hc', h1, h2⟩ := h.μ_signs |a| s
  have hs := sin_nonneg_of_mem_Icc s.2
  rw [foldC_mk, norm_coe_of_abs_le hA.2]
  rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
  · exact absurd rfl hl
  · rw [h1]
    exact mul_nonneg hc.le (mul_nonneg hs (sin_nonneg_of_mem_Icc ⟨hA.1, hA.2.trans h.lt.le⟩))
  · rw [h2]
    exact mul_nonneg hc'.le (mul_nonneg hs (sin_nonneg_of_mem_Icc
      ⟨by linarith [hA.2], by linarith [hA.1, h.lt]⟩))

end Fold

/-! ## 6. The compact disc of `ℍ²₋` left out -/

section Disc

variable {γ : ℝ} [hF : Fact (0 < 2 * γ)] {t : SideTriangle} {i j j' : Fin 3}

/-- The circle `ℝ/2γℤ` on the unit circle of `ℂ`. -/
def dirC (σ : AddCircle (2 * γ)) : ℂ := (AddCircle.toCircle σ : ℂ)

theorem norm_dirC (σ : AddCircle (2 * γ)) : ‖dirC σ‖ = 1 := Circle.norm_coe _

theorem dirC_injective : Function.Injective (dirC (γ := γ)) := fun _ _ h =>
  AddCircle.injective_toCircle hF.out.ne' (Circle.ext h)

/-- `⟨n, (1, cos |a|, sin |a|)⟩` without its time term, on the circle. -/
def sideL (n : 𝕄) (σ : AddCircle (2 * γ)) : ℝ := n.2 0 * cos ‖σ‖ + n.2 1 * sin ‖σ‖

theorem minkB_foldC (n : 𝕄) (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π) : ∃ c : ℝ, 0 < c ∧
    minkB n (foldC (BiSusp.mk σ s)) = c * (-n.1 * cos s + sin s * sideL n σ) := by
  obtain ⟨c, hc, e⟩ := polarPt_eq_smul ‖σ‖ s
  refine ⟨c, hc, ?_⟩
  rw [foldC_mk, e, minkB_smul_right, minkB_coords, sideL]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  ring

/-- The vector map `[σ, s] ↦ sin s · L(σ) e(σ)`. -/
def discNum (n : 𝕄) : BiSusp (AddCircle (2 * γ)) → ℂ :=
  BiSusp.lift (fun σ s => ((sin s * sideL n σ : ℝ) : ℂ) * dirC σ) (fun σ σ' => by simp)
    (fun σ σ' => by simp)

theorem continuous_discNum (n : 𝕄) : Continuous (discNum (γ := γ) n) := by
  refine BiSusp.continuous_lift _ _ ?_
  unfold sideL dirC
  have h1 : Continuous fun q : AddCircle (2 * γ) × Icc (0 : ℝ) π => ‖q.1‖ :=
    continuous_norm.comp continuous_fst
  have h2 : Continuous fun q : AddCircle (2 * γ) × Icc (0 : ℝ) π => (AddCircle.toCircle q.1 : ℂ) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  fun_prop

/-- **The part of the suspension left out by the polar chart is a closed disc**, if it is read in the
past cone: in the Klein model of `ℍ²₋` about `−v_i`, the two copies of the triangle `(−v_i, v_j, v_j')`
glued along the sides through `−v_i`. -/
theorem SideTriangle.IsPolar.compl_homeo_closedBall (h : t.IsPolar i j j' γ)
    (hD : ∀ x : BiSusp (AddCircle (2 * γ)), t.μ i (foldC x) ≤ 0 → IsFutureTimelike (-(foldC x : 𝕄))) :
    Nonempty (((t.Pv i γ)ᶜ : Set (BiSusp (AddCircle (2 * γ)))) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  haveI : CompactSpace (BiSusp (AddCircle (2 * γ))) := Quotient.compactSpace
  -- the normal of the side `i`
  set m := -(t.n i).1 with hm
  have hm0 : 0 < m := by
    have := t.inside i
    rw [h.pole, show ((HS.pole 2 : HS 2) : 𝕄) = mink3 1 0 0 by apply mink3_ext <;> simp [HS.pole],
      minkB_coords] at this
    simp at this; linarith
  have hmem : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π), BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ ↔
      m * cos s + sin s * sideL (t.n i) σ ≤ 0 := fun σ s => by
    obtain ⟨c, hc, e⟩ := minkB_foldC (t.n i) σ s
    show ¬ 0 < t.μ i _ ↔ _
    rw [t.μ_pos_iff, e, mul_pos_iff_of_pos_left hc, not_lt]
  have hcos : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π), BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ →
      cos (s : ℝ) < 0 := fun σ s hx => by
    have := hD _ (not_lt.1 hx)
    rw [foldC_mk, polarPt_past_iff] at this
    exact this.1
  -- the disc does not reach the light cone
  have hL : ∀ σ : AddCircle (2 * γ), 0 < sideL (t.n i) σ := fun σ => by
    by_contra hc
    rw [not_lt] at hc
    have hs : (3 * π / 4) ∈ Icc (0 : ℝ) π := ⟨by positivity, by linarith [pi_pos]⟩
    have e1 : cos (3 * π / 4) = -(√2 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
    have e2 : sin (3 * π / 4) = √2 / 2 := by
      rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
    have hq : (0 : ℝ) < √2 / 2 := by positivity
    have hx : BiSusp.mk σ ⟨3 * π / 4, hs⟩ ∈ (t.Pv i γ)ᶜ := by
      rw [hmem]
      show m * cos (3 * π / 4) + sin (3 * π / 4) * _ ≤ 0
      rw [e1, e2]
      nlinarith [mul_pos hm0 hq, mul_nonneg hq.le (neg_nonneg.2 hc)]
    have := hD _ (not_lt.1 hx)
    rw [foldC_mk, polarPt_past_iff] at this
    have h3 := this.2
    change sin (3 * π / 4) ^ 2 < cos (3 * π / 4) ^ 2 at h3
    rw [e1, e2] at h3
    linarith [neg_sq (√2 / 2)]
  -- the map
  let f : ((t.Pv i γ)ᶜ : Set (BiSusp (AddCircle (2 * γ)))) → ℂ := fun x =>
    discNum (t.n i) x.1 / ((-m * cos (BiSusp.ht x.1) : ℝ) : ℂ)
  have hf : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π) (hx : BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ),
      f ⟨_, hx⟩ = ((sin s * sideL (t.n i) σ / (-m * cos s) : ℝ) : ℂ) * dirC σ := fun σ s hx => by
    show (((sin s * sideL (t.n i) σ : ℝ) : ℂ) * dirC σ) / ((-m * cos s : ℝ) : ℂ) = _
    push_cast; ring
  have hden : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π), BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ →
      0 < -m * cos (s : ℝ) := fun σ s hx => by nlinarith [hcos σ s hx]
  have hr0 : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π), BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ →
      0 ≤ sin s * sideL (t.n i) σ / (-m * cos s) := fun σ s hx =>
    div_nonneg (mul_nonneg (sin_nonneg_of_mem_Icc s.2) (hL σ).le) (hden σ s hx).le
  have hnorm : ∀ (σ : AddCircle (2 * γ)) (s : Icc (0 : ℝ) π) (hx : BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ),
      ‖f ⟨_, hx⟩‖ = sin s * sideL (t.n i) σ / (-m * cos s) := fun σ s hx => by
    rw [hf, norm_mul, norm_dirC, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 σ s hx)]
  have hfc : Continuous f := by
    refine ((continuous_discNum _).comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_cos.comp (BiSusp.continuous_ht.comp continuous_subtype_val)))) fun x => ?_
    obtain ⟨x, hx⟩ := x
    obtain ⟨σ, s, rfl⟩ := BiSusp.mk_surjective x
    exact Complex.ofReal_ne_zero.2 (hden σ s hx).ne'
  have hball : ∀ x, f x ∈ Metric.closedBall (0 : ℂ) 1 := by
    rintro ⟨x, hx⟩
    obtain ⟨σ, s, rfl⟩ := BiSusp.mk_surjective x
    rw [mem_closedBall_zero_iff, hnorm, div_le_one (hden σ s hx)]
    linarith [(hmem σ s).1 hx]
  have hinj : Function.Injective f := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ he
    obtain ⟨σ, s, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨σ', s', rfl⟩ := BiSusp.mk_surjective x'
    have h1 := congrArg norm he
    rw [hnorm, hnorm] at h1
    have hs := hcos σ s hx
    have hs' := hcos σ' s' hx'
    refine Subtype.ext (BiSusp.mk_eq_mk.2 ?_)
    have hπ : ∀ {σ : AddCircle (2 * γ)} {s : Icc (0 : ℝ) π}, cos (s : ℝ) < 0 →
        sin s * sideL (t.n i) σ / (-m * cos s) = 0 → (s : ℝ) = π := fun {σ s} h2 h3 => by
      have hne : -m * cos (s : ℝ) ≠ 0 := by nlinarith
      have h4 := (div_eq_zero_iff.1 h3).resolve_right hne
      have h5 := (mul_eq_zero.1 h4).resolve_right (hL σ).ne'
      rcases s.2.1.eq_or_lt with h6 | h6
      · rw [← h6, cos_zero] at h2; linarith
      · rcases s.2.2.eq_or_lt with h7 | h7
        · exact h7
        · exact absurd h5 (sin_pos_of_pos_of_lt_pi h6 h7).ne'
    rcases (hr0 σ s hx).eq_or_lt with h2 | h2
    · exact Or.inr (Or.inr ⟨hπ hs h2.symm, hπ hs' (h1 ▸ h2.symm)⟩)
    · left
      rw [hf, hf, ← h1] at he
      have hσ : σ = σ' := dirC_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h2.ne') he)
      subst hσ
      refine ⟨rfl, ?_⟩
      have h3 : tan (s : ℝ) = tan (s' : ℝ) := by
        rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
        have hLs := (hL σ).ne'
        rw [div_eq_div_iff (by nlinarith) (by nlinarith)] at h1
        rw [div_eq_div_iff hs.ne hs'.ne]
        have : (m * sideL (t.n i) σ) * (sin s * cos s' - sin s' * cos s) = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero hm0.ne' hLs)
        linarith
      have hrange : ∀ s : Icc (0 : ℝ) π, cos (s : ℝ) < 0 → (s : ℝ) - π ∈ Ioo (-(π / 2)) (π / 2) :=
        fun s hs => by
          refine ⟨?_, by linarith [s.2.2, pi_pos]⟩
          by_contra hc
          have := cos_nonneg_of_mem_Icc (x := (s : ℝ)) ⟨by linarith [s.2.1, pi_pos], by linarith⟩
          linarith
      have h4 : (s : ℝ) - π = (s' : ℝ) - π := by
        refine injOn_tan (hrange s hs) (hrange s' hs') ?_
        rw [tan_sub_pi, tan_sub_pi, h3]
      exact Subtype.ext (by linarith)
  have hsurj : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ∃ x, f x = w := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    -- the direction
    obtain ⟨σ, hσ⟩ : ∃ σ : AddCircle (2 * γ), w = (‖w‖ : ℂ) * dirC σ := by
      by_cases h0 : w = 0
      · exact ⟨0, by simp [h0]⟩
      · have hu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
        obtain ⟨σ, hσ⟩ := (AddCircle.homeomorphCircle hF.out.ne').surjective
          ⟨w / (‖w‖ : ℂ), mem_sphere_zero_iff_norm.2 hu⟩
        refine ⟨σ, ?_⟩
        have : dirC σ = w / (‖w‖ : ℂ) := by
          rw [dirC, ← AddCircle.homeomorphCircle_apply hF.out.ne', hσ]
        rw [this, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))]
    set L := sideL (t.n i) σ
    have hLσ : 0 < L := hL σ
    set ρ := ‖w‖ * m / L with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have ha := arctan_lt_pi_div_two ρ
    have ha0 : 0 ≤ arctan ρ := arctan_nonneg.2 hρ0
    let s : Icc (0 : ℝ) π := ⟨π - arctan ρ, by linarith [pi_pos], by linarith⟩
    have ec : cos (s : ℝ) = -cos (arctan ρ) := cos_pi_sub _
    have es : sin (s : ℝ) = sin (arctan ρ) := sin_pi_sub _
    have hC := cos_arctan_pos ρ
    have eT : sin (arctan ρ) = ρ * cos (arctan ρ) := by
      rw [← tan_mul_cos hC.ne', tan_arctan]
    have hρL : ρ * L = ‖w‖ * m := by rw [hρ]; field_simp
    have hx : BiSusp.mk σ s ∈ (t.Pv i γ)ᶜ := by
      rw [hmem, ec, es, eT]
      have : m * -cos (arctan ρ) + ρ * cos (arctan ρ) * L = -(cos (arctan ρ) * m * (1 - ‖w‖)) := by
        linear_combination cos (arctan ρ) * hρL
      show m * -cos (arctan ρ) + ρ * cos (arctan ρ) * L ≤ 0
      rw [this]
      exact neg_nonpos.2 (mul_nonneg (mul_pos hC hm0).le (by linarith))
    refine ⟨⟨_, hx⟩, ?_⟩
    rw [hf, ec, es, eT]
    have : ρ * cos (arctan ρ) * L / (-m * -cos (arctan ρ)) = ‖w‖ := by
      rw [div_eq_iff (by nlinarith)]
      linear_combination cos (arctan ρ) * hρL
    rw [this]; exact hσ.symm
  haveI : CompactSpace ((t.Pv i γ)ᶜ : Set (BiSusp (AddCircle (2 * γ)))) :=
    isCompact_iff_compactSpace.1 SideTriangle.IsPolar.isOpen_Pv.isClosed_compl.isCompact
  let F : ((t.Pv i γ)ᶜ : Set (BiSusp (AddCircle (2 * γ)))) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, hball x⟩
  have hFb : Function.Bijective F := ⟨fun x y e => hinj (congrArg Subtype.val e), fun w => by
    obtain ⟨x, hx⟩ := hsurj w w.2
    exact ⟨x, Subtype.ext hx⟩⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hFb) (hfc.subtype_mk _)⟩

end Disc

/-! ## 7. `Σ` less the segment `[v₁, v₂]` is a part of `Σ_θ` -/

theorem SideTriangle.minkQ_devRay_nonneg_iff (t : SideTriangle) (k : Fin 3) (y : Dbl) :
    0 ≤ Causal.Flat.minkQ (t.devRay k y : 𝕄) ↔ 0 ≤ Causal.Flat.minkQ (t.foldV y) := by
  have hc : 0 < ‖t.devV k y‖⁻¹ ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 (t.devV_ne_zero k y))) 2
  have e : Causal.Flat.minkQ (t.devV k y) = Causal.Flat.minkQ (t.foldV y) := by
    unfold SideTriangle.devV
    split_ifs
    · rfl
    · exact minkQ_minkRefl _ _
  rw [t.coe_devRay, Causal.Flat.minkQ_smul, e, mul_nonneg_iff_of_pos_left hc]

namespace HSTriangle

variable (T : HSTriangle)

/-- A regular point read in `dS²` or on a circle of photons is off the side `[v₁, v₂]`. -/
theorem bary_pos_of_reads {e : OpenPartialHomeomorph Dbl (HS 2)} (he : e ∈ T.double.atlas) {y : Dbl}
    (hy : y ∈ e.source) (h : 0 ≤ Causal.Flat.minkQ (e y : 𝕄)) : 0 < bary y 0 := by
  obtain ⟨k, rfl⟩ := he
  rw [SideTriangle.devK_source] at hy
  rw [SideTriangle.devK_apply _ hy, SideTriangle.minkQ_devRay_nonneg_iff] at h
  exact T.bary_zero_pos h

/-- **The isomorphism of `exists_iso` with its values**: besides what `exists_iso` says, `ψ` covers the
folds up to one `g ∈ SO₀(1,2)`, so that `foldC ∘ ψ` extends to the continuous map `y ↦ g • fold y` of
all of `Σ`; and the set left out is the inverse image by the fold `foldC` of the triangle
`(−v₀, v₁, v₂)` moved by `g`, i.e. that triangle doubled along its two sides through `−v₀`. -/
theorem exists_iso_fold : ∃ (g : Causal.Flat.lorentz 2)
    (ψ : OpenPartialHomeomorph Dbl (BiSusp (AddCircle (2 * T.angle 0)))),
    (ψ.source = {y | 0 < bary y 0} ∧
      T.double.IsIso (coneApexDevData (2 * T.angle 0)).suspStructure ψ ∧
      ψ (vertex 0) = BiSusp.north (AddCircle (2 * T.angle 0)) ∧ IsCompact ψ.targetᶜ ∧
      ψ.targetᶜ ⊆ (coneApexDevData (2 * T.angle 0)).suspStructure.hypPart false ∧
      BiSusp.south (AddCircle (2 * T.angle 0)) ∈ ψ.targetᶜ ∧
      Nonempty ((ψ.targetᶜ : Set (BiSusp (AddCircle (2 * T.angle 0)))) ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
    (∀ y ∈ ψ.source, foldC (ψ y) = g • T.fold y) ∧
    ∀ x, x ∈ ψ.targetᶜ ↔ ∃ a : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧
      (foldC x : 𝕄) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a 0 • (-T.v 0) + a 1 • T.v 1 + a 2 • T.v 2) := by
  obtain ⟨g, j, j', H⟩ := T.toSideTriangle.exists_isPolar (T.v_unit 0) T.future
  haveI : CompactSpace (BiSusp (AddCircle (2 * T.angle 0))) := Quotient.compactSpace
  have hsouth : foldC (BiSusp.south (AddCircle (2 * T.angle 0))) = -HS.pole 2 := polarPt_pi _
  have hD : ∀ x : BiSusp (AddCircle (2 * T.angle 0)), (T.toSideTriangle.map g).μ 0 (foldC x) ≤ 0 →
      IsFutureTimelike (-(foldC x : 𝕄)) := fun x hx =>
    (T.map g).past_of_μ hx (H.lune_nonneg x 1 (by decide)) (H.lune_nonneg x 2 (by decide))
      (raySphere_ne_zero _)
  refine ⟨g, (OpenPartialHomeomorph.refl Dbl).trans H.polarPH.symm, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.symm_source, H.polarPH_target]
  · exact (T.toSideTriangle.isIso_map g).trans H.isIso_polar.symm
  · show H.polarPH.symm (vertex 0) = _
    rw [← H.polar_north]
    exact H.polarPH.left_inv H.north_mem
  · rw [OpenPartialHomeomorph.refl_trans]
    exact H.polarPH.open_source.isClosed_compl.isCompact
  · rw [OpenPartialHomeomorph.refl_trans]
    exact fun x hx => mem_hypPart_false_of_foldC (hD x (not_lt.1 hx))
  · rw [OpenPartialHomeomorph.refl_trans]
    intro h
    have h' : 0 < (T.toSideTriangle.map g).μ 0 (foldC (BiSusp.south (AddCircle (2 * T.angle 0)))) := h
    rw [hsouth, H.μ_neg_pole] at h'
    linarith
  · rw [OpenPartialHomeomorph.refl_trans]
    exact H.compl_homeo_closedBall hD
  · rw [OpenPartialHomeomorph.refl_trans]
    intro y hy
    have hx := H.polarPH.map_target hy
    have h1 := H.fold_polar (SideTriangle.IsPolar.Pv_subset hx)
    have h2 : (T.toSideTriangle.map g).polar (T.angle 0) (H.polarPH.symm y) = y :=
      H.polarPH.right_inv hy
    rw [h2, SideTriangle.fold_map] at h1
    exact h1.symm
  · rw [OpenPartialHomeomorph.refl_trans]
    intro x
    set t := T.toSideTriangle.map g with ht
    have e : ∀ a : Fin 3 → ℝ, (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a 0 • (-T.v 0) + a 1 • T.v 1 + a 2 • T.v 2) =
        ∑ i, (![-a 0, a 1, a 2] : Fin 3 → ℝ) i • t.v i := fun a => by
      rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, map_neg, smul_neg,
        ← neg_smul]
      rfl
    constructor
    · intro hx
      have hx' : t.μ 0 (foldC x) ≤ 0 := not_lt.1 hx
      refine ⟨![-t.μ 0 (foldC x), t.μ 1 (foldC x), t.μ 2 (foldC x)], fun i => ?_, ?_⟩
      · fin_cases i
        · exact neg_nonneg.2 hx'
        · exact H.lune_nonneg x 1 (by decide)
        · exact H.lune_nonneg x 2 (by decide)
      · rw [e, Fin.sum_univ_three]
        conv_lhs => rw [t.eq_sum (foldC x), Fin.sum_univ_three]
        simp
    · rintro ⟨a, ha, h⟩ (h' : 0 < t.μ 0 (foldC x))
      rw [h, e, t.μ_sum] at h'
      have := ha 0
      simp at h'
      linarith

/-- **`Σ` less the side `[v₁, v₂]` is a part of `Σ_θ`**, `θ` twice the angle at `v₀`: an
HS-isomorphism from `Σ ∖ [v₁, v₂]` onto an open subset of the suspension of the elliptic circle of
cone angle `θ`, `v₀` to the future apex; what is left of the suspension is a compact disc of `ℍ²₋`, the hyperbolic
triangle `(−v₀, v₁, v₂)` doubled along the two sides through `−v₀`, the past apex. -/
theorem exists_iso : ∃ ψ : OpenPartialHomeomorph Dbl (BiSusp (AddCircle (2 * T.angle 0))),
    ψ.source = {y | 0 < bary y 0} ∧
      T.double.IsIso (coneApexDevData (2 * T.angle 0)).suspStructure ψ ∧
      ψ (vertex 0) = BiSusp.north (AddCircle (2 * T.angle 0)) ∧ IsCompact ψ.targetᶜ ∧
      ψ.targetᶜ ⊆ (coneApexDevData (2 * T.angle 0)).suspStructure.hypPart false ∧
      BiSusp.south (AddCircle (2 * T.angle 0)) ∈ ψ.targetᶜ ∧
      Nonempty ((ψ.targetᶜ : Set (BiSusp (AddCircle (2 * T.angle 0)))) ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨_, ψ, h, -⟩ := T.exists_iso_fold
  exact ⟨ψ, h⟩

/-- **The side `[v₁, v₂]`** is the set of the points over the rays of `b₁ v₁ + b₂ v₂`, `b₁, b₂ ≥ 0`: the
geodesic arc from `v₁` to `v₂`. -/
theorem mem_side_iff (y : Dbl) : bary y 0 = 0 ↔ ∃ b₁ b₂ : ℝ, 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
    T.foldV y = b₁ • T.v 1 + b₂ • T.v 2 := by
  constructor
  · intro h
    exact ⟨_, _, bary_nonneg y 1, bary_nonneg y 2, by
      rw [SideTriangle.foldV, Fin.sum_univ_three, h, zero_smul, zero_add]⟩
  · rintro ⟨b₁, b₂, -, -, h⟩
    have := T.μ_foldV y 0
    rw [h, show b₁ • T.v 1 + b₂ • T.v 2 = ∑ i, (![0, b₁, b₂] : Fin 3 → ℝ) i • T.v i by
      simp [Fin.sum_univ_three], T.μ_sum] at this
    exact this.symm

/-- **The side `[v₁, v₂]`** of `Σ`, the set left out by `exists_iso`, is in `ℍ²₋(Σ)`. -/
theorem side_subset_hypPart : {y : Dbl | 0 < bary y 0}ᶜ ⊆ T.double.hypPart false := by
  intro y hy
  have h0 : bary y 0 = 0 := le_antisymm (not_lt.1 hy) (bary_nonneg y 0)
  by_cases hs : y ∈ range vertex
  · obtain ⟨i, rfl⟩ := hs
    have hi : i ≠ 0 := fun h => by
      subst h; rw [bary_vertex, if_pos rfl] at h0; exact one_ne_zero h0
    have := T.vertex_mem_singPiece i
    rw [sgV, decide_eq_false hi] at this
    exact Or.inr this
  · obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    refine Or.inl ⟨T.devK k, ⟨k, rfl⟩, by rw [SideTriangle.devK_source]; exact hk, ?_⟩
    have hz : 0 ≤ height y := ((height_eq_zero_iff y).2 ⟨0, h0⟩).ge
    rw [T.devK_eq_fold hk hz]
    have h1 := T.past_of_μ (z := T.foldV y) (by rw [T.μ_foldV, h0])
      (by rw [T.μ_foldV]; exact bary_nonneg y 1) (by rw [T.μ_foldV]; exact bary_nonneg y 2)
      (T.foldV_ne_zero y)
    have hn := inv_pos.2 (norm_pos_iff.2 (T.foldV_ne_zero y))
    show IsFutureTimelike (-(T.fold y : 𝕄))
    rw [T.coe_fold, ← smul_neg]
    refine ⟨?_, ?_⟩
    · rw [Prod.smul_fst, smul_eq_mul]; exact mul_pos hn h1.1
    · rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos hn 2) h1.2

end HSTriangle

/-- **`Σ_θ` is the link of every point of the line of `𝒫_θ`**, every `θ > 0`. -/
theorem isSingLinePointVia_particle {θ : ℝ} [Fact (0 < θ)] (t₀ : ℝ) :
    (SurgeryKey.particleStructure θ).IsSingLinePointVia (t₀, SphHemiCone.apex) (coneApexDevData θ) := by
  have hv : ((coneApexDevData θ).liftedSusp.kSuspStructure (-1)).IsSingLinePointVia
      (Susp.mk (BiSusp.north (AddCircle θ), 0)) (coneApexDevData θ) :=
    ⟨OpenPartialHomeomorph.refl _, trivial, rfl, SingularChartStructure.isIso_refl _⟩
  obtain ⟨g, h1, -, h2, h3⟩ := ParticleChart.exists_isIso_particle hv
    (minkQ_lt_zero_of_mem_hypPiece (b := true) coneApexCircle_pt_mem) coneAngle_coneApexCircle univ_mem t₀
  exact ⟨g.symm, h2 ▸ g.map_source h1, by rw [← h2, g.left_inv h1]; rfl, h3.symm⟩

/-! ## 8. The holonomy of the circles and the closed causal curves pass through an isomorphism -/

section Transport

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N} {φ : OpenPartialHomeomorph M N}

/-- **A future causal curve in the domain of an HS-isomorphism goes to a future causal curve.** -/
theorem isFutureCausalCurve_comp (h : A.IsIso B φ) {c : ℝ → M} (hc : A.IsFutureCausalCurve c)
    (hs : ∀ s, c s ∈ φ.source) : B.IsFutureCausalCurve (φ ∘ c) := by
  refine ⟨φ.continuousOn.comp_continuous hc.1 hs, fun s => ?_⟩
  obtain ⟨e, he, ε, hε, h1⟩ := hc.2 s
  have hse : c s ∈ e.source := (h1 s ⟨by linarith, by linarith⟩).1
  have hzA : c s ∉ A.sing := by
    have : c s ∈ support A.atlas := mem_support.2 ⟨e, he, hse⟩
    rwa [A.support_eq] at this
  obtain ⟨e', he', hze'⟩ := B.exists_chart (mt (h.1 _ (hs s)).1 hzA)
  obtain ⟨g, hg⟩ := h.2 _ (hs s) hzA e he hse e' he' hze'
  have hW : ∀ᶠ a in 𝓝 s, φ (c a) ∈ e'.source ∧ e' (φ (c a)) = g • e (c a) :=
    ((φ.continuousOn.comp_continuous hc.1 hs).continuousAt.eventually
      (e'.open_source.mem_nhds hze')).and (hc.1.continuousAt.eventually hg)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hmem : ∀ a ∈ Ioo (s - min ε δ) (s + min ε δ), a ∈ Ioo (s - ε) (s + ε) ∧
      (φ (c a) ∈ e'.source ∧ e' (φ (c a)) = g • e (c a)) := fun a ha =>
    ⟨⟨by linarith [min_le_left ε δ, ha.1], by linarith [min_le_left ε δ, ha.2]⟩,
      hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        exact abs_lt.2 ⟨by linarith [min_le_right ε δ, ha.1], by linarith [min_le_right ε δ, ha.2]⟩)⟩
  refine ⟨e', he', min ε δ, lt_min hε hδ, fun a ha => ⟨(hmem a ha).2.1, fun b hb hab => ?_⟩⟩
  show DSLe (e' (φ (c a))) (e' (φ (c b)))
  rw [(hmem a ha).2.2, (hmem b hb).2.2, dsLe_smul_iff]
  exact (h1 a (hmem a ha).1).2 b (hmem b hb).1 hab

/-- **A lifted holonomy of a circle of future photons passes through an HS-isomorphism.** -/
theorem hasHolonomy_image (h : A.IsIso B φ) {Z : Set M} {Z' : Set N} (hZ : Z ⊆ φ.source)
    (hZZ : φ '' Z = Z') (hb : Z ⊆ A.regPiece (bdPiece true)) (hb' : Z' ⊆ B.regPiece (bdPiece true))
    {f f' : GTilde} (hf : EndsProjective.HasHolonomy A Z f) (hf' : EndsProjective.HasHolonomy B Z' f') :
    EndsProjective.HasHolonomy B Z' f := by
  have hns : ∀ z ∈ Z, z ∉ A.sing := fun z hz => A.regPiece_subset_compl_sing _ (hb hz)
  have hns' : ∀ z ∈ Z', z ∉ B.sing := fun z hz => B.regPiece_subset_compl_sing _ (hb' hz)
  have hZt : ∀ z ∈ Z', z ∈ φ.target := by
    rintro _ hz
    rw [← hZZ] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    exact φ.map_source (hZ hw)
  have hinv : ∀ z ∈ Z', φ.symm z ∈ Z := fun z hz => by
    obtain ⟨w, hw, e⟩ : z ∈ φ '' Z := hZZ.symm ▸ hz
    rw [← e, φ.left_inv (hZ hw)]; exact hw
  -- the homeomorphism of the circles
  let F : Z ≃ₜ Z' :=
    { toFun := fun z => ⟨φ z, hZZ ▸ mem_image_of_mem φ z.2⟩
      invFun := fun z => ⟨φ.symm z, hinv z z.2⟩
      left_inv := fun z => Subtype.ext (φ.left_inv (hZ z.2))
      right_inv := fun z => Subtype.ext (φ.right_inv (hZt z z.2))
      continuous_toFun :=
        (φ.continuousOn.comp_continuous continuous_subtype_val fun z => hZ z.2).subtype_mk _
      continuous_invFun :=
        (φ.continuousOn_symm.comp_continuous continuous_subtype_val fun z => hZt z z.2).subtype_mk _ }
  obtain ⟨G, hG⟩ : ∃ G : AnnulusFullTurn.regSet A Z ≃ₜ AnnulusFullTurn.regSet B Z',
      ∀ x, ((G x : B.regOpens) : N) = φ ((x : A.regOpens) : M) :=
    ⟨(AnnulusFullTurn.regSetHomeo hns).trans (F.trans (AnnulusFullTurn.regSetHomeo hns').symm),
      fun x => rfl⟩
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := B.regChartedSpace
  haveI := B.hasGroupoid_reg
  obtain ⟨hC', -⟩ := hf'
  obtain ⟨hC, E, D, h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨-, -, hR⟩ := (AnnulusFullTurn.isDev_iff hC hb).1 ⟨hC, h1, h2, h4⟩
  have hdev : AnnulusFullTurn.IsDev B Z' (G ∘ E) D := by
    refine (AnnulusFullTurn.isDev_iff hC' hb').2
      ⟨EndsProjective.isPeriodicCover_homeomorph_comp G h1, h2, fun e' he' a ha => ?_⟩
    have hza : ((E a : A.regOpens) : M) ∈ φ.source := hZ (E a).2
    have hzs : ((E a : A.regOpens) : M) ∉ A.sing := (E a : A.regOpens).2
    have ha : φ ((E a : A.regOpens) : M) ∈ e'.source := by rw [← hG]; exact ha
    obtain ⟨e, he, hze⟩ := A.exists_chart hzs
    obtain ⟨g, hg⟩ := h.2 _ hza hzs e he hze e' he' ha
    obtain ⟨g', hg'⟩ := hR e he a hze
    refine ⟨g * g', ?_⟩
    have hEc : Continuous fun a' => ((E a' : A.regOpens) : M) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp h1.isCoveringMap.continuous)
    filter_upwards [hg', hEc.continuousAt.eventually hg] with a' k1 k2
    rw [mul_smul, ← k1, ← k2]
    exact congrArg e' (hG (E a'))
  obtain ⟨hC'', k1, k2, k3⟩ := hdev
  exact ⟨hC'', _, D, k1, k2, h3, k3, h5⟩

end Transport

section Circles

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Hm Hp Cm Cp : Set M}

/-- On a causally regular sphere with time-like singularities `C₊` is the set of the regular points
read in `∂ℍ²₊`. -/
theorem future_circle_eq (hA : AnnulusIso.IsRegularSphere A)
    (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) : Cp = A.regPiece (bdPiece true) := by
  obtain ⟨h1, h2, h3, h4⟩ := hA.annulus hP
  have hns : ∀ z ∈ Cp, z ∉ A.sing := fun z hz hs =>
    (h3 ▸ (⟨h4 ▸ Or.inr hz, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set M))
  ext z
  constructor
  · exact fun hz => (h2.photon.2 hz).resolve_right fun h' => hns z hz (A.singPiece_subset_sing _ h')
  · intro hz
    have hzs := A.regPiece_subset_compl_sing _ hz
    have hph : z ∈ A.photonPart := (TorusAdjacent.mem_photonPart_iff_regPiece hzs).2 ⟨true, hz⟩
    have : z ∈ Cm ∪ Cp := hP.photons ▸ hph
    refine this.resolve_left fun hm => ?_
    exact absurd (PhotonSides.bdPart_sign_unique hph (h1.photon.2 hm) (Or.inl hz)) (by decide)

end Circles

/-! ## 9. The double is a sphere as in the key lemma -/

namespace HSTriangle

variable (T : HSTriangle)

theorem no_highDegree (x : Dbl) (hx : x ∈ T.double.sing) : ¬ T.double.HasHighDegreeAt x := by
  obtain ⟨i, rfl⟩ := hx
  rintro ⟨L, _, C, hC, hd⟩
  obtain ⟨c, hc⟩ := GammaLinkCircle.exists_linkType_eq_timelike (minkQ_ellLink (sgV i) (2 * T.angle i))
  rw [(T.isApexLink i).linkType_eq hC, hc] at hd
  simp [LinkType.IsHighDegree] at hd

theorem isRegularSphere_model :
    AnnulusIso.IsRegularSphere (coneApexDevData (2 * T.angle 0)).suspStructure :=
  AnnulusIso.isRegularSphere_susp _ coneApexCircle_pt_mem

/-- **`Σ` has no closed causal curve**: it would be in the part common with `Σ_θ`. -/
theorem no_ccc : ¬ T.double.HasCCC := by
  rintro ⟨c, ⟨hc, hper, s₁, s₂, hne⟩⟩
  obtain ⟨ψ, h1, h2, -⟩ := T.exists_iso
  have hs : ∀ s, c s ∈ ψ.source := fun s => by
    obtain ⟨e, he, ε, hε, h⟩ := hc.2 s
    have hm : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    obtain ⟨h3, h4⟩ := h s hm
    rw [h1]
    exact T.bary_pos_of_reads he h3 (show 0 < Causal.Flat.minkQ (e (c s) : 𝕄) from
      (h4 s hm le_rfl).1).le
  refine T.isRegularSphere_model.causal.2 ⟨ψ ∘ c, isFutureCausalCurve_comp h2 hc hs, fun s => ?_,
    s₁, s₂, fun h => hne (ψ.injOn (hs s₁) (hs s₂) h)⟩
  show ψ (c (s + 1)) = ψ (c s)
  rw [hper s]

/-- **`Σ` is causal.** -/
theorem isCausal : T.double.IsCausal := ⟨T.no_highDegree, T.no_ccc⟩

theorem isPositiveGlue : T.double.IsPositiveGlue := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, inferInstance, _, T.isApexLink i,
    (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike (minkQ_ellLink _ _)).2
      (ellLink_isPositive _ _ (T.cone_lt i))⟩

theorem isPositive : T.double.IsPositive := by
  rintro _ ⟨i, rfl⟩
  exact ⟨_, inferInstance, _, T.isApexLink i, ellLink_isPositive _ _ (T.cone_lt i)⟩

/-- **« A causally regular HS-sphere »** (l.2846), with time-like singularities only: `Σ` is as in the
key lemma. The case (1) of the classification `GX.Thierry.thierry` is the only one with hyperbolic
regions of both signs. -/
theorem isRegularSphere : AnnulusIso.IsRegularSphere T.double := by
  have hA := T.isSingularHSSurface
  have ht : ∀ x ∈ T.double.sing, ∃ b, x ∈ T.double.singPiece (hypPiece b) := by
    rintro _ ⟨i, rfl⟩; exact ⟨_, T.vertex_mem_singPiece i⟩
  refine ⟨hA, T.isCausal, ⟨homeoSph2⟩, ?_, ht⟩
  have hS := Thierry.surface_of_sphere hA T.isCausal ⟨homeoSph2⟩
  have hs2 : LeafExtended.sTwo T.double = ∅ := Thierry.sTwo_eq_empty fun x hx hd => by
    obtain ⟨b, hb⟩ := ht x hx
    exact absurd hd (Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart b) (Or.inr hb))
  obtain ⟨-, i, hi, -⟩ := Thierry.thierry hS T.isPositiveGlue fun x hx => by
    rw [hs2] at hx; exact absurd hx (notMem_empty x)
  have e1 : (T.double.hypRegions true).Nonempty :=
    ⟨_, vertex 0, Or.inr (T.vertex_mem_singPiece 0), rfl⟩
  have e2 : (T.double.hypRegions false).Nonempty :=
    ⟨_, vertex 1, Or.inr (T.vertex_mem_singPiece 1), rfl⟩
  fin_cases i
  · exact hi
  · rcases (show T.double.ThierryHoles from hi).1 with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd h e1.ne_empty
    · exact absurd h e2.ne_empty
  · obtain ⟨b, -, h, -⟩ := (show T.double.ThierryBigBang from hi)
    cases b
    · exact absurd h e1.ne_empty
    · exact absurd h e2.ne_empty
  · exact absurd (show T.double.ThierryWhiteBlack from
      ThierryAssembly.ThierryWhiteBlackOne.whiteBlack hi).1 e1.ne_empty

/-- **The circle of photons `C₊` of `Σ` has the holonomy of the rotation of angle `θ`**, `θ` twice the
angle at `v₀`. -/
theorem hasHolonomy {U Hm Hp Cm Cp : Set Dbl} (hP : Thierry.RegularPicture T.double U Hm Hp Cm Cp) :
    EndsProjective.HasHolonomy T.double Cp (GTilde.rot (2 * T.angle 0)) := by
  obtain ⟨ψ, h1, h2, -, -, h5, -⟩ := T.exists_iso
  have hA := T.isRegularSphere
  have hB := T.isRegularSphere_model
  obtain ⟨U', Hm', Hp', Cm', Cp', hP'⟩ := hB.exists_picture
  obtain ⟨-, k2, k3, k4⟩ := hA.annulus hP
  obtain ⟨-, m2, m3, m4⟩ := hB.annulus hP'
  have e := future_circle_eq hA hP
  have e' := future_circle_eq hB hP'
  have hns : ∀ z ∈ Cp, z ∉ T.double.sing := fun z hz => by
    rw [e] at hz; exact T.double.regPiece_subset_compl_sing _ hz
  have hns' : ∀ z ∈ Cp', z ∉ (coneApexDevData (2 * T.angle 0)).suspStructure.sing := fun z hz => by
    rw [e'] at hz; exact SingularHSStructure.regPiece_subset_compl_sing _ hz
  -- the holonomy of the model
  have hf' := (AnnulusIso.hasSideHolonomy_iff_hasHolonomy m2 hns').1
    (AnnulusIso.hasSideHolonomy_susp _ (minkQ_lt_zero_of_mem_hypPiece (b := true) coneApexCircle_pt_mem) m2)
  rw [coneAngle_coneApexCircle] at hf'
  obtain ⟨f, hf⟩ := AnnulusIso.exists_hasSideHolonomy k2
  have hf := (AnnulusIso.hasSideHolonomy_iff_hasHolonomy k2 hns).1 hf
  -- the circles correspond
  have hq : ∀ {y : Dbl}, y ∈ T.double.regPiece (bdPiece true) → y ∈ ψ.source := fun {y} hy => by
    obtain ⟨k, hk, h3, h4⟩ := hy
    rw [h1]
    exact T.bary_pos_of_reads hk h3 (show Causal.Flat.minkQ (k y : 𝕄) = 0 from h4.1).ge
  have hq' : ∀ {x}, x ∈ (coneApexDevData (2 * T.angle 0)).suspStructure.regPiece (bdPiece true) →
      x ∈ ψ.target := fun {x} hx => by
    by_contra hc
    have hph := (TorusAdjacent.mem_photonPart_iff_regPiece
      (SingularHSStructure.regPiece_subset_compl_sing _ hx)).2 ⟨true, hx⟩
    exact hph (Or.inl (Or.inr (h5 hc)))
  refine hasHolonomy_image h2.symm (Z := Cp') (Z' := Cp) ?_ ?_ (e' ▸ Subset.rfl) (e ▸ Subset.rfl) hf' hf
  · rw [e']; exact fun x hx => hq' hx
  · rw [e, e']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (ConeRecut.regPiece_iff_of_isIso h2.symm (hq' hx) _).2 hx
    · intro hy
      refine ⟨ψ y, ?_, ψ.left_inv (hq hy)⟩
      exact (ConeRecut.regPiece_iff_of_isIso h2 (hq hy) _).2 hy

end HSTriangle

namespace HSTriangle

variable (T : HSTriangle)

/-- **`Σ` is a sphere as in the key lemma**, of angle `θ` twice the angle at `v₀`. -/
theorem isKeySphere : SurgeryExample.IsKeySphere T.double (2 * T.angle 0) := by
  obtain ⟨U, Hm, Hp, Cm, Cp, hP⟩ := T.isRegularSphere.exists_picture
  exact ⟨T.isRegularSphere, U, Hm, Hp, Cm, Cp, _, hP, T.hasHolonomy hP,
    AnnulusIso.isElliptic_or_central_rot _, GTilde.angle_rot _⟩

end HSTriangle

/-! ## 10. The triangles that exist -/

namespace HSTriangle

/-- **From a hyperbolic triangle**: `(v₀, −v₁, −v₂)`. -/
def ofHyp (t : HypTriangle) : HSTriangle where
  n i := if i = 0 then t.n 0 else -t.n i
  v i := if i = 0 then t.v 0 else -t.v i
  unit i := by
    split_ifs
    · exact t.unit 0
    · rw [Causal.Flat.minkQ_neg]; exact t.unit i
  orth i j h := by
    have hn := fun i j h => t.n_v i j h
    have h1 : ∀ u v : 𝕄, minkB (-u) v = -minkB u v := fun u v => minkB_neg_left u v
    have h2 : ∀ u v : 𝕄, minkB u (-v) = -minkB u v := fun u v => by
      rw [minkB_comm, h1, minkB_comm]
    split_ifs with a b b
    · exact absurd (a.trans b.symm) h
    · rw [h2, hn i 0 (by rintro rfl; exact b rfl), neg_zero]
    · rw [h1, hn 0 j a, neg_zero]
    · rw [h1, h2, hn i j h, neg_zero, neg_zero]
  inside i := by
    split_ifs
    · exact t.v_inside 0
    · rw [minkB_neg_neg]; exact t.v_inside i
  v_unit i := by
    show Causal.Flat.minkQ (if i = 0 then t.v 0 else -t.v i) = -1
    split_ifs
    · exact t.v_unit 0
    · rw [Causal.Flat.minkQ_neg]; exact t.v_unit i
  future := t.v_fst_pos 0
  past₁ := by
    show (-t.v 1).1 < 0
    rw [Prod.fst_neg]; linarith [t.v_fst_pos 1]
  past₂ := by
    show (-t.v 2).1 < 0
    rw [Prod.fst_neg]; linarith [t.v_fst_pos 2]

/-- **The angles of the triangle**: `α₀`, `π − α₁`, `π − α₂`, with `α_i` those of the hyperbolic
triangle `(v₀, −v₁, −v₂)`. -/
theorem angle_ofHyp (t : HypTriangle) :
    (ofHyp t).angle 0 = t.α 0 ∧ (ofHyp t).angle 1 = π - t.α 1 ∧ (ofHyp t).angle 2 = π - t.α 2 := by
  have h1 : ∀ u v : 𝕄, minkB (-u) v = -minkB u v := fun u v => minkB_neg_left u v
  have h2 : ∀ u v : 𝕄, minkB u (-v) = -minkB u v := fun u v => by
    rw [minkB_comm, h1, minkB_comm]
  have g0 : minkB (t.n 1) (t.n 2) = -cos (t.α 0) := t.gram 0
  have g1 : minkB (t.n 2) (t.n 0) = -cos (t.α 1) := t.gram 1
  have g2 : minkB (t.n 0) (t.n 1) = -cos (t.α 2) := t.gram 2
  refine ⟨?_, ?_, ?_⟩
  · show arccos (-minkB (-t.n 1) (-t.n 2)) = _
    rw [minkB_neg_neg, g0, neg_neg, arccos_cos (t.α_pos 0).le (t.α_lt_pi 0).le]
  · show arccos (-minkB (-t.n 2) (t.n 0)) = _
    rw [h1, g1, neg_neg, arccos_neg, arccos_cos (t.α_pos 1).le (t.α_lt_pi 1).le]
  · show arccos (-minkB (t.n 0) (-t.n 1)) = _
    rw [h2, g2, neg_neg, arccos_neg, arccos_cos (t.α_pos 2).le (t.α_lt_pi 2).le]

/-- The vector `a × b` of `ℝ^{1,2}`: `⟨a × b, z⟩ = vol(a, b, z)`. -/
def cross (a b : 𝕄) : 𝕄 := mink3 (-(a.2 0 * b.2 1 - a.2 1 * b.2 0)) (-(a.1 * b.2 1 - a.2 1 * b.1))
  (a.1 * b.2 0 - a.2 0 * b.1)

theorem minkB_cross (a b z : 𝕄) : minkB (cross a b) z = vol3 a b z := by
  rw [minkB_coords, vol3_eq]; simp [cross]; ring

/-- **The angles of every triangle**: `α₀ + π < α₁ + α₂`, the sum of the angles of the hyperbolic
triangle `(v₀, −v₁, −v₂)` being `< π`. -/
theorem angle_add_pi_lt (T : HSTriangle) : T.angle 0 + π < T.angle 1 + T.angle 2 := by
  have h1 : ∀ u v : 𝕄, minkB (-u) v = -minkB u v := fun u v => minkB_neg_left u v
  have h2 : ∀ u v : 𝕄, minkB u (-v) = -minkB u v := fun u v => by
    rw [minkB_comm, h1, minkB_comm]
  have c0 : cos (T.angle 0) = -minkB (T.n 1) (T.n 2) :=
    T.cos_angle (T.v_unit 0) (by decide) (by decide) (by decide)
  have c1 : cos (T.angle 1) = -minkB (T.n 2) (T.n 0) :=
    T.cos_angle (T.v_unit 1) (by decide) (by decide) (by decide)
  have c2 : cos (T.angle 2) = -minkB (T.n 0) (T.n 1) :=
    T.cos_angle (T.v_unit 2) (by decide) (by decide) (by decide)
  have m := T.angle_mem
  -- the hyperbolic triangle with an order `p, q` of the past vertices
  have main : ∀ p q : Fin 3, p ≠ 0 → q ≠ 0 → p ≠ q → cos (T.angle p) = -minkB (T.n q) (T.n 0) →
      cos (T.angle q) = -minkB (T.n 0) (T.n p) → cos (T.angle 0) = -minkB (T.n p) (T.n q) →
      vol3 (T.n 0) (T.n p) (T.n q) < 0 → T.angle 0 + π < T.angle p + T.angle q := by
    intro p q hp hq hpq e1 e2 e0 hv
    have k0 : ∀ i j : Fin 3, j ≠ i → minkB (T.n j) (T.v i) = 0 := T.orth
    have hpast : ∀ i : Fin 3, i ≠ 0 → 0 < (-T.v i).1 := fun i hi => by
      have := (T.u_future i).1
      rwa [HSTriangle.u, if_neg hi] at this
    let t : HypTriangle :=
      { α := ![T.angle 0, π - T.angle p, π - T.angle q]
        n := ![T.n 0, -T.n p, -T.n q]
        v := ![T.v 0, -T.v p, -T.v q]
        α_pos := fun i => by
          fin_cases i
          · exact (m 0).1
          · exact sub_pos.2 (m p).2
          · exact sub_pos.2 (m q).2
        α_lt_pi := fun i => by
          fin_cases i
          · exact (m 0).2
          · exact sub_lt_self _ (m p).1
          · exact sub_lt_self _ (m q).1
        unit := fun i => by
          fin_cases i
          · exact T.unit 0
          · exact (Causal.Flat.minkQ_neg _).trans (T.unit p)
          · exact (Causal.Flat.minkQ_neg _).trans (T.unit q)
        gram := fun i => by
          fin_cases i
          · show minkB (-T.n p) (-T.n q) = -cos (T.angle 0)
            rw [minkB_neg_neg, e0, neg_neg]
          · show minkB (-T.n q) (T.n 0) = -cos (π - T.angle p)
            rw [h1, cos_pi_sub, neg_neg, e1]
          · show minkB (T.n 0) (-T.n p) = -cos (π - T.angle q)
            rw [h2, cos_pi_sub, neg_neg, e2]
        v_unit := fun i => by
          fin_cases i
          · exact T.v_unit 0
          · exact (Causal.Flat.minkQ_neg _).trans (T.v_unit p)
          · exact (Causal.Flat.minkQ_neg _).trans (T.v_unit q)
        v_fst_pos := fun i => by
          fin_cases i
          · exact T.future
          · exact hpast p hp
          · exact hpast q hq
        v_orth₁ := fun i => by
          fin_cases i
          · show minkB (-T.n p) (T.v 0) = 0
            rw [h1, k0 0 p hp, neg_zero]
          · show minkB (-T.n q) (-T.v p) = 0
            rw [minkB_neg_neg, k0 p q hpq.symm]
          · show minkB (T.n 0) (-T.v q) = 0
            rw [h2, k0 q 0 hq.symm, neg_zero]
        v_orth₂ := fun i => by
          fin_cases i
          · show minkB (-T.n q) (T.v 0) = 0
            rw [h1, k0 0 q hq, neg_zero]
          · show minkB (T.n 0) (-T.v p) = 0
            rw [h2, k0 p 0 hp.symm, neg_zero]
          · show minkB (-T.n p) (-T.v q) = 0
            rw [minkB_neg_neg, k0 q p hpq]
        v_inside := fun i => by
          fin_cases i
          · exact T.inside 0
          · show 0 < minkB (-T.n p) (-T.v p)
            rw [minkB_neg_neg]; exact T.inside p
          · show 0 < minkB (-T.n q) (-T.v q)
            rw [minkB_neg_neg]; exact T.inside q
        orient := by
          show vol3 (T.n 0) (-T.n p) (-T.n q) < 0
          have : vol3 (T.n 0) (-T.n p) (-T.n q) = vol3 (T.n 0) (T.n p) (T.n q) := by
            rw [vol3_eq, vol3_eq]; simp
          rwa [this] }
    have hs := t.angle_sum_lt_pi
    have hs' : T.angle 0 + (π - T.angle p) + (π - T.angle q) < π := hs
    linarith
  -- the normals are independent
  have hne : vol3 (T.n 0) (T.n 1) (T.n 2) ≠ 0 := by
    intro h
    have hz : cross (T.n 1) (T.n 2) = 0 := T.nCoord_injective (by
      rw [map_zero]
      funext j
      show minkB (T.n j) _ = 0
      rw [minkB_comm, minkB_cross]
      fin_cases j
      · show vol3 (T.n 1) (T.n 2) (T.n 0) = 0
        rw [vol3_cyc]; exact h
      · show vol3 (T.n 1) (T.n 2) (T.n 1) = 0
        rw [vol3_eq]; ring
      · show vol3 (T.n 1) (T.n 2) (T.n 2) = 0
        rw [vol3_eq]; ring)
    have h3 : vol3 (T.v 0) (T.n 1) (T.n 2) = 0 := by
      rw [← vol3_cyc, ← minkB_cross, hz, minkB_zero_left]
    have hu : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by
      rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
    have ho : ∀ k, k ≠ 0 → minkB (T.v 0) (T.n k) = 0 := fun k hk => by
      rw [minkB_comm]; exact T.orth 0 k hk
    have h4 := vol3_sq_eq_neg_gram (T.v 0) (T.n 1) (T.n 2)
    rw [h3, hu, hu, ho 1 (by decide), ho 2 (by decide), ← Causal.Flat.minkQ_eq_minkB, T.v_unit] at h4
    nlinarith [T.abs_gram_lt (T.v_unit 0) (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide)]
  have hsw : vol3 (T.n 0) (T.n 2) (T.n 1) = -vol3 (T.n 0) (T.n 1) (T.n 2) := by
    rw [vol3_eq, vol3_eq]; ring
  rcases lt_or_gt_of_ne hne with h | h
  · exact main 1 2 (by decide) (by decide) (by decide) c1 c2 c0 h
  · have := main 2 1 (by decide) (by decide) (by decide) (by rw [minkB_comm]; exact c2)
      (by rw [minkB_comm]; exact c1) (by rw [minkB_comm]; exact c0) (by rw [hsw]; linarith)
    linarith

/-- **The triangles that exist**: the angles `(γ, β₁, β₂)` are those of a triangle with one future
and two past vertices if and only if `0 < γ`, `β₁, β₂ < π` and `γ + π < β₁ + β₂`. -/
theorem exists_angles_iff (γ β₁ β₂ : ℝ) :
    (∃ T : HSTriangle, T.angle 0 = γ ∧ T.angle 1 = β₁ ∧ T.angle 2 = β₂) ↔
      0 < γ ∧ β₁ < π ∧ β₂ < π ∧ γ + π < β₁ + β₂ := by
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    exact ⟨(T.angle_mem 0).1, (T.angle_mem 1).2, (T.angle_mem 2).2, T.angle_add_pi_lt⟩
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨t, ht⟩ := exists_hypTriangle ![γ, π - β₁, π - β₂] (fun i => by
      fin_cases i
      · exact h0
      · exact sub_pos.2 h1
      · exact sub_pos.2 h2) (by
      show γ + (π - β₁) + (π - β₂) < π
      linarith)
    obtain ⟨k0, k1, k2⟩ := angle_ofHyp t
    refine ⟨ofHyp t, by rw [k0, ht]; rfl, ?_, ?_⟩
    · rw [k1, ht]; show π - (π - β₁) = β₁; ring
    · rw [k2, ht]; show π - (π - β₂) = β₂; ring

/-- **For every angle `γ ∈ ]0, π[` at `v₀`** there is a triangle. -/
theorem exists_angle (γ : ℝ) (h0 : 0 < γ) (h : γ < π) : ∃ T : HSTriangle, T.angle 0 = γ := by
  obtain ⟨T, h1, -⟩ := (exists_angles_iff γ (π - (π - γ) / 3) (π - (π - γ) / 3)).2
    ⟨h0, by linarith, by linarith, by linarith⟩
  exact ⟨T, h1⟩

/-- **« Let `T` be a triangle »**: any three linearly independent vectors `v₀ ∈ ℍ²₊`, `v₁, v₂ ∈ ℍ²₋`
are the vertices of one, and of one only. -/
theorem existsUnique_of_vertices (v : Fin 3 → 𝕄) (hv : ∀ i, Causal.Flat.minkQ (v i) = -1)
    (h0 : 0 < (v 0).1) (h1 : (v 1).1 < 0) (h2 : (v 2).1 < 0) (hvol : vol3 (v 0) (v 1) (v 2) ≠ 0) :
    ∃! T : HSTriangle, T.v = v := by
  set d := vol3 (v 0) (v 1) (v 2) with hd
  -- the normals before normalisation
  let W : Fin 3 → 𝕄 := ![cross (v 1) (v 2), cross (v 2) (v 0), cross (v 0) (v 1)]
  have hWd : ∀ k, minkB (W k) (v k) = d := fun k => by
    fin_cases k
    · show minkB (cross (v 1) (v 2)) (v 0) = d
      rw [minkB_cross, vol3_cyc]
    · show minkB (cross (v 2) (v 0)) (v 1) = d
      rw [minkB_cross, vol3_cyc, vol3_cyc]
    · exact minkB_cross _ _ _
  have hW0 : ∀ i j, j ≠ i → minkB (W j) (v i) = 0 := fun i j hij => by
    have a : ∀ a b : 𝕄, minkB (cross a b) a = 0 := fun a b => by rw [minkB_cross, vol3_eq]; ring
    have b : ∀ a b : 𝕄, minkB (cross a b) b = 0 := fun a b => by rw [minkB_cross, vol3_eq]; ring
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact b (v 2) (v 0)
    · exact a (v 0) (v 1)
    · exact a (v 1) (v 2)
    · exact absurd rfl hij
    · exact b (v 0) (v 1)
    · exact b (v 1) (v 2)
    · exact a (v 2) (v 0)
    · exact absurd rfl hij
  have hWQ : ∀ k, 0 < Causal.Flat.minkQ (W k) := fun k => by
    obtain ⟨i, hi⟩ : ∃ i : Fin 3, k ≠ i := ⟨k + 1, by clear * -; revert k; decide⟩
    refine minkQ_pos_of_orth (hv i) (hW0 i k hi) fun h => hvol ?_
    rw [← hWd k, h, minkB_zero_left]
  have hs0 : 0 < |d| := abs_pos.2 hvol
  let c : Fin 3 → ℝ := fun k => d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹
  have hc2 : ∀ k, c k ^ 2 * Causal.Flat.minkQ (W k) = 1 := fun k => by
    show (d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹) ^ 2 * _ = 1
    rw [mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hvol), one_mul, inv_pow,
      Real.sq_sqrt (hWQ k).le, inv_mul_cancel₀ (hWQ k).ne']
  let T : HSTriangle :=
    { n := fun k => c k • W k
      v := v
      unit := fun k => by rw [Causal.Flat.minkQ_smul]; exact hc2 k
      orth := fun i j h => by rw [minkB_smul_left, hW0 i j h, mul_zero]
      inside := fun k => by
        rw [minkB_smul_left, hWd]
        show 0 < d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d
        have : d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d =
            |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ := by
          field_simp
          rw [sq_abs]
        rw [this]
        exact mul_pos hs0 (inv_pos.2 (Real.sqrt_pos.2 (hWQ k)))
      v_unit := hv
      future := h0
      past₁ := h1
      past₂ := h2 }
  refine ⟨T, rfl, fun T' hT' => ?_⟩
  -- the normals are determined
  have key : ∀ k, T'.n k = T.n k := fun k => by
    have hTv : ∀ i, T'.v i = T.v i := fun i => congrFun hT' i
    set a := minkB (T'.n k) (T.v k) / minkB (T.n k) (T.v k) with ha
    have hin : 0 < minkB (T'.n k) (T.v k) := by rw [← hTv]; exact T'.inside k
    have ha0 : 0 < a := div_pos hin (T.inside k)
    have hw : ∀ i, minkB (T'.n k - a • T.n k) (T.v i) = 0 := fun i => by
      rw [minkB_sub_left, minkB_smul_left]
      by_cases h : k = i
      · subst h; rw [ha, div_mul_cancel₀ _ (T.inside k).ne', sub_self]
      · rw [T.orth i k h, ← hTv, T'.orth i k h]; ring
    have hz : T'.n k - a • T.n k = 0 := by
      have hall : ∀ z, minkB (T'.n k - a • T.n k) z = 0 := fun z => by
        rw [T.eq_sum z, Fin.sum_univ_three, minkB_add_right, minkB_add_right, minkB_smul_right,
          minkB_smul_right, minkB_smul_right, hw, hw, hw]; ring
      exact T.nCoord_injective (funext fun j => by
        rw [map_zero]
        show minkB (T.n j) _ = 0
        rw [minkB_comm]; exact hall _)
    have he : T'.n k = a • T.n k := sub_eq_zero.1 hz
    have h3 := T'.unit k
    rw [he, Causal.Flat.minkQ_smul, T.unit, mul_one] at h3
    have : a = 1 := by nlinarith
    rw [he, this, one_smul]
  have hn : T'.n = T.n := funext key
  obtain ⟨⟨n', v', _, _, _⟩, _, _, _, _⟩ := T'
  obtain rfl : v' = v := hT'
  obtain rfl : n' = T.n := hn
  rfl

end HSTriangle

/-! ## 11. The key lemma, the example and the corollary for `Σ` the double of a triangle -/

section Consumers

open SurgeryExample SurgerySlice SurgeryCorollary
open scoped NNReal

namespace HSTriangle

variable (T : HSTriangle)

/-- **`e(Σ)` with its true interaction**: « two particles collide producing one particle only »
(l.2934). For every triangle `T`, `Σ` its double, `θ` twice the angle at `v₀`: `Σ` has lifted
structures, and for each one `B`, `x` the vertex of `e(Σ)`, `κ = −1`:
`Σ` is as in the key lemma; the singular lines through `x` are the three half-lines over the vertices
`v₀`, `v₁`, `v₂`, massive particles of cone angles `2γ`, `2β₁`, `2β₂`, all in `]0, 2π[` (none is
regular), the first in the future of `x`, the two others in its past; `x` is an interaction, the only
one, and `e(Σ) ≃ₜ ℝ³`. -/
theorem interaction :
    (∃ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B) ∧
      ∀ B : LiftedSingularHSStructure Dbl, B.toSingular = T.double → IsLiftedSingularHSSurface Dbl B →
        ∀ x ∈ (Susp.O : Set (Susp Dbl)),
          IsKeySphere B.toSingular (2 * T.angle 0) ∧ B.sing = range vertex ∧
          (∀ i, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
            C.coneAngle = 2 * T.angle i ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ¬ C.IsRegular ∧
              ∀ r : ℝ≥0, 0 < r →
                (B.kSuspStructure (-1)).IsSingLinePointVia (Susp.mk (vertex i, r)) Δ) ∧
          (∀ r : ℝ≥0, 0 < r → ownLt B x (Susp.mk (vertex 0, r)) ∧
            ownLt B (Susp.mk (vertex 1, r)) x ∧ ownLt B (Susp.mk (vertex 2, r)) x) ∧
          (B.kSuspStructure (-1)).IsInteraction x ∧
          IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧
          Nonempty (Susp Dbl ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨T.isSingularHSSurface.exists_lifted, fun B hB hB' x hx => ?_⟩
  have hs : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have hm : ∀ i, vertex i ∈ B.sing := fun i => hs ▸ mem_range_self i
  have hI : (B.kSuspStructure (-1)).IsInteraction x :=
    isInteraction_vertex_of_three (-1) (hm 0) (hm 1) (hm 2) (vertex_injective.ne (by decide))
      (vertex_injective.ne (by decide)) (vertex_injective.ne (by decide)) hx
  have hK : IsKeySphere B.toSingular (2 * T.angle 0) := hB ▸ T.isKeySphere
  refine ⟨hK, hs, fun i => ?_, fun r hr => ⟨?_, ?_, ?_⟩, hI,
    isOneInteractionSpacetime_susp hB' hK.regular hI hx, ⟨suspHomeoR3 homeoSph2⟩⟩
  · obtain ⟨L, _, C, Δ, h1, h2⟩ := BigBangFuture.exists_ray_link hB' (-1) (hm i)
    rw [hB] at h1
    have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece
      ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 (T.vertex_mem_singPiece i)).2 L inferInstance C h1)
    have hang : C.coneAngle = 2 * T.angle i :=
      (h1.coneAngle_eq (T.isApexLink i) (minkQ_ellLink _ _)).trans (coneAngle_ellLink _ _)
    refine ⟨L, inferInstance, C, Δ, hang, hq, ?_, fun r hr => h2 _ ⟨(vertex i, r), ⟨rfl, hr⟩, rfl⟩⟩
    rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hq, hang]
    exact (T.cone_lt i).ne
  · show _ ∈ B.ownChronFuture (-1) x
    rw [LiftedSingularHSStructure.ownChronFuture_vertex hB' hx, hB]
    exact ⟨(vertex 0, r), ⟨Or.inr (T.vertex_mem_singPiece 0), hr⟩, rfl⟩
  · show _ ∈ B.ownChronPast (-1) x
    rw [LiftedSingularHSStructure.ownChronPast_vertex hB' hx, hB]
    exact ⟨(vertex 1, r), ⟨Or.inr (T.vertex_mem_singPiece 1), hr⟩, rfl⟩
  · show _ ∈ B.ownChronPast (-1) x
    rw [LiftedSingularHSStructure.ownChronPast_vertex hB' hx, hB]
    exact ⟨(vertex 2, r), ⟨Or.inr (T.vertex_mem_singPiece 2), hr⟩, rfl⟩

end HSTriangle

/-- **All the hypotheses of the example with a slice at once, with a true interaction**
(`GX.SurgeryExample.example_surgery`, `GX.SurgerySlice.example_slice`): for every `θ ∈ ]0, 2π[`,
`M̂ = e(Σ)` with `Σ` the double of a triangle of angle `θ/2` at `v₀`, `φ` the identity, `x` the vertex,
and a slice `S₀ ≃ₜ ℂ` through `x`. Compare `GX.SurgerySlice.instance_slice`, where one of the three
singular points is a regular point declared singular. -/
theorem instance_slice_triangle {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) :
    ∃ (T : HSTriangle) (B : LiftedSingularHSStructure Dbl) (x : Susp Dbl) (S₀ : Set (Susp Dbl)),
      2 * T.angle 0 = θ ∧ B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B ∧
      x ∈ (Susp.O : Set (Susp Dbl)) ∧ IsKeySphere B.toSingular θ ∧
      SecondCountableTopology (Susp Dbl) ∧
      IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧
      (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp Dbl)) ∧
      x ∈ (OpenPartialHomeomorph.refl (Susp Dbl)).source ∧
      IsInteractionSlice (B.kSuspStructure (-1)) B (OpenPartialHomeomorph.refl (Susp Dbl)) x S₀ ∧
      Nonempty (S₀ ≃ₜ ℂ) ∧ Nonempty (Susp Dbl ≃ₜ ℂ × ℝ) := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨T, hT⟩ := HSTriangle.exists_angle (θ / 2) (by linarith) (by linarith)
  have hθ : 2 * T.angle 0 = θ := by rw [hT]; ring
  obtain ⟨⟨B, hB, hB'⟩, H⟩ := T.interaction
  have hx : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  obtain ⟨hK, -, -, -, -, hI, -⟩ := H B hB hB' _ hx
  rw [hθ] at hK
  obtain ⟨U, Hm, Hp, Cm, Cp, f, hP, hf, he, ha⟩ := hK.angle
  obtain ⟨Φ, key⟩ := exists_keyEmbedding hB' hK.regular hP hf he ha hx 0
  obtain ⟨h1, h3⟩ := isInteractionSlice_levelSlice hB' hK.regular hx key
  obtain ⟨e⟩ := nonempty_susp_homeo hK.regular.sphere.some
  exact ⟨T, B, _, levelSlice Φ 0, hθ, hB, hB', hx, hK, e.secondCountableTopology, hI,
    SingularChartStructure.isIso_refl _, trivial, h1, h3, ⟨e⟩⟩

/-- **The corollary with a true interaction** (l.3042–3050): `θ ∈ ]0, 2π[`, `M = ℝ × HypPlaneCone θ`,
`S₀ = {t = 0}`, `p = (0, apex)` on the particle of cone angle `θ`; `Σ` the double of a triangle of
angle `θ/2` at `v₀`. In every neighbourhood of `p` and of the vertex `x` of `e(Σ)` there is a pair as in
`GX.SurgeryCorollary.surgery_corollary_smooth`. -/
theorem surgery_corollary_triangle {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * π) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (T : HSTriangle) (B : LiftedSingularHSStructure Dbl) (x : Susp Dbl), 2 * T.angle 0 = θ ∧
      B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B ∧ x ∈ (Susp.O : Set (Susp Dbl)) ∧
      (B.kSuspStructure (-1)).IsInteraction x ∧
      ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x, ∃ (U : Set (ℝ × HypPlaneCone θ)) (C₀ : Set (Susp Dbl)),
        U ⊆ O ∧ closure C₀ ⊆ O₀ ∧
          SingularChartStructure.IsSmoothCylindricalFor A (C.lt ⊤) S₀ p U ∧
          SingularChartStructure.IsSmoothCylindricalFor (B.kSuspStructure (-1)) (ownLt B) ℂ x C₀ ∧
          IsSurgeryPair (CauchySmoothing.IsSmoothCauchySurfaceFor A C)
            (SmoothGraph.IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C S₀ p B x U C₀ := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A C S₀ p
  obtain ⟨a1, a2, a3, a4, -, -, a5, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := surgery_corollary_smooth_instance θ h0
  haveI := a1; haveI := a2
  obtain ⟨T, hT⟩ := HSTriangle.exists_angle (θ / 2) (by linarith) (by linarith)
  have hθ : 2 * T.angle 0 = θ := by rw [hT]; ring
  obtain ⟨⟨B, hB, hB'⟩, H⟩ := T.interaction
  have hx : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  obtain ⟨hK, -, -, -, hI, -⟩ := H B hB hB' _ hx
  rw [hθ] at hK
  obtain ⟨U, Hm, Hp, Cm, Cp, f, hP, hf, he, ha⟩ := hK.angle
  obtain ⟨-, k⟩ := surgery_corollary_smooth hK.regular hP hf he ha a3 a4 ⟨Homeomorph.refl S₀⟩ a5 a6 a7 a8
  exact ⟨T, B, _, hθ, hB, hB', hx, hI, fun O hO O₀ hO₀ => k B rfl hB' _ hx O hO O₀ hO₀⟩

end Consumers

end GX.HSTri
