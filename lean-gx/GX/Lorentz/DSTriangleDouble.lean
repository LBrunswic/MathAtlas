import GX.Lorentz.DSTriangle
import GX.Spherical.TroyanovTriangle
import GX.BBS.HSIsotropic

/-!
# BBS § 7, the double of a de Sitter triangle: a singular HS-structure on `𝕊²`, three singular points

Target `T-bbs-wbh-double` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N52 § 1, step (b); DEC-213, DEC-214). **No label is marked here.**
This is step (b) of five toward the second sentence of `bbsrem:easy_construct_singular_hyperbolic`
(`colI_v1.tex` l.2233–2253) and case (4) of `bbsthm:thierry` (l.2191–2192): the white
hole–black hole quadrilateral of N52 § 1 is the double of the de Sitter triangle
`GX.DSTriangle` (T-bbs-wbh-data), built here as `GX.HypTriangle.HypDouble` was, on `𝕊²` with a
fold and no quotient. **0 `sorry`**, standard axioms only.

> If $\bar{q}'$ is well-chosen, $l'_{1}$ and $l'_{2}$ have the same proper time. Then we can glue
> one to the other by a hyperbolic isometry. (`colI_v1.tex` l.2250)

## Main declarations

* **(1) The affine chart `x = 1`**: `GX.DSTriangle.kx k = (Re k, 1, Im k)` with inverse
  `GX.DSTriangle.affOf`; the triangle `GX.DSTriangle.K = {k : ⟨n_i, kx k⟩ ≥ 0}` is convex,
  compact (`GX.DSTriangle.isCompact_K`, bounded through `T ⊂ {x > 0}`) with non-empty interior
  (`GX.DSTriangle.interior_K_nonempty`); `GX.DSTriangle.eK` takes it onto the closed unit disc
  (mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`), the open triangle
  onto the open disc (`GX.DSTriangle.norm_eK_lt_iff`), its sides onto the circle
  (`GX.DSTriangle.norm_eK_eq_one_iff`).
* **(2) The double** `GX.DSTriangle.DSDouble t = 𝕊²` (`GX.DSTriangle.homeoSph2`; compact, T2,
  connected), with `height`, `disc`, the fold `GX.DSTriangle.foldV y = kx (e_K⁻¹ (disc y)) ∈ T`
  and its ray `GX.DSTriangle.fold`; `GX.DSTriangle.ext_height_disc`; the height vanishes exactly
  over `∂T` (`GX.DSTriangle.height_eq_zero_iff`); the vertices `GX.DSTriangle.vertex i` lie over
  `v_i` (`GX.DSTriangle.fold_vertex`), are distinct (`GX.DSTriangle.vertex_injective`) and are the
  points over two sides (`GX.DSTriangle.eq_vertex_iff`).
* **(3) The side charts** `GX.DSTriangle.devK k`, open partial homeomorphisms `DSDouble ⇀ HS²`
  with source `U_k = {⟨n_{k+1}, fold⟩ > 0, ⟨n_{k+2}, fold⟩ > 0}` (`GX.DSTriangle.devK_source`):
  the ray of `fold y` on the upper copy, of `σ_k (fold y)` on the lower one
  (`GX.DSTriangle.devK_apply`, `GX.DSTriangle.devK_eq_fold`). They are the inverses of
  `GX.DSTriangle.chartPH k : HS² ⇀ DSDouble`, open by `GX.isOpenMap_restrict_of_isCompact` through
  a compact `K_k ⊂ HS²`, written with the unfolding `GX.DSTriangle.rfold` of `ℝ^{1,2}` across the
  side `k`. The three `U_k` cover exactly the complement of the vertices
  (`GX.DSTriangle.exists_mem_U_iff`); the chart changes are `1` on the upper copy
  (`GX.DSTriangle.devK_eq_of_height_nonneg`) and `σ_l σ_k ∈ SO₀(1,2)` on the lower one
  (`GX.DSTriangle.chg`, `GX.DSTriangle.devK_eq_of_height_neg`); two distinct charts meet off the
  circle `s = 0` (`GX.DSTriangle.height_ne_zero_of_mem_U`).
* **(4) The structure** `GX.DSTriangle.dsDoubleStructure t : SingularHSStructure (DSDouble t)`:
  `sing = range vertex`, three points (`GX.DSTriangle.ncard_dsDoubleStructure_sing`), every chart
  value in `dS²` (`GX.DSTriangle.dsDoubleStructure_chart_mem_deSitter`), so the regular de Sitter
  part is the whole regular part (`GX.DSTriangle.dsDoubleStructure_regDeSitter`); the assembly
  `GX.DSTriangle.exists_dsDoubleStructure`.
* **(5) The instance** `GX.dsKiteDouble`, the double of `GX.dsKite`, with `GX.dsKiteDouble_spec`
  (three singular points, the one over `p` at `isoBasePt`, regular part de Sitter).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « glue one to the other by a hyperbolic isometry » (l.2250), read as the double (N52 § 1) | ✓ the double of `T` on `𝕊²`; chart changes `1` and `σ_l σ_k ∈ SO₀(1,2)` |
| a de Sitter triangle with time-like sides (T-bbs-wbh-data) | ✓ any `GX.DSTriangle`; instance `GX.dsKite` |
| the singular set (the target) | ✓ exactly the three vertices; no vertex chart is needed, since `SingularHSStructure` charts only the regular part |

## SCOPE (disclosed)

* **(a) The vertices are not shown singular in the strong sense.** `sing = range vertex` is the
  structure's datum; that no HS-chart extends across a vertex, the links `(Γ_{v_i}, ℓ(v_i))` and
  their types (black hole at `p`, white hole at `q′`, tachyon at `q`) are T-bbs-wbh-circles and
  T-bbs-wbh-apex; `IsSingularHSSurface` and case (4) of `bbsthm:thierry` are T-bbs-wbh-apex and
  T-bbs-wbh-realised.
* **(b) The quadrilateral is not built.** The reading « the quadrilateral `Q = T ∪ sT` with its
  two side pairings is the double of `T` » (N52 § 1) is not a Lean statement here; for the paper's
  construction (removing a component of `Σ_m ∖ (l′₁ ∪ l′₂)` and gluing) it is `GX.PrintedCut.glued_isIso`
  (`GX.BBS.WhiteBlackCut`).
* **(c) The atlas** is the three side charts, not a maximal atlas; their changes are germs of
  `SO₀(1,2)` (`gxGroupoid`), as `GX.SingularHSStructure` asks.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.DSTriangle` (`DSTriangle`, `dsKite`,
`minkRefl`), `GX.Spherical.TroyanovTriangle` (`isOpenMap_restrict_of_isCompact`,
`SphTriangle.fin3_cases`, mathlib's `GaugeRescale`), `GX.BBS.HSIsotropic` (`regDeSitter`)
(DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace DSTriangle

open Causal.Flat

/-! ## 1. The affine chart `x = 1` and the triangle `K` -/

section Affine

/-- **The affine chart `x = 1`** of the projective plane: `k ↦ (Re k, 1, Im k)`. -/
def kx (k : ℂ) : 𝕄 := mink3 k.re 1 k.im

/-- The affine coordinate `(t/x, y/x)` of a point of `ℝ^{1,2}`. -/
def affOf (z : 𝕄) : ℂ := ⟨z.1 / z.2 0, z.2 1 / z.2 0⟩

@[simp] theorem kx_fst (k : ℂ) : (kx k).1 = k.re := rfl

@[simp] theorem kx_snd_zero (k : ℂ) : (kx k).2 0 = 1 := by simp [kx]

@[simp] theorem kx_snd_one (k : ℂ) : (kx k).2 1 = k.im := by simp [kx]

theorem minkB_kx (w : 𝕄) (k : ℂ) :
    minkB w (kx k) = -(w.1 * k.re) + w.2 0 + w.2 1 * k.im := by
  rw [minkB_coords]; simp

theorem continuous_kx : Continuous kx := by
  unfold kx mink3
  refine Complex.continuous_re.prodMk ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact continuous_const
    · exact Complex.continuous_im)

theorem kx_ne_zero (k : ℂ) : kx k ≠ 0 := fun h => by
  have := congrArg (fun z : 𝕄 => z.2 0) h
  simp at this

theorem affOf_kx (k : ℂ) : affOf (kx k) = k := by
  apply Complex.ext <;> simp [affOf]

theorem kx_injective : Injective kx := fun a b h => by
  rw [← affOf_kx a, h, affOf_kx]

theorem kx_affOf {z : 𝕄} (h : z.2 0 ≠ 0) : kx (affOf z) = (z.2 0)⁻¹ • z := by
  apply mink3_ext
  · simp [affOf, div_eq_inv_mul]
  · simp [h]
  · simp [affOf, div_eq_inv_mul]

theorem affOf_smul {c : ℝ} (hc : c ≠ 0) (z : 𝕄) : affOf (c • z) = affOf z := by
  apply Complex.ext
  · simp only [affOf, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc]
  · simp only [affOf, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ hc]

theorem continuousOn_affOf : ContinuousOn affOf {z : 𝕄 | z.2 0 ≠ 0} := by
  have e : affOf = fun z : 𝕄 => Complex.equivRealProdCLM.symm (z.1 / z.2 0, z.2 1 / z.2 0) :=
    funext fun z => Complex.ext (by simp [affOf]) (by simp [affOf])
  rw [e]
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ?_
  refine ContinuousOn.prodMk ?_ ?_
  · exact continuous_fst.continuousOn.div
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousOn fun z hz => hz
  · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_snd).continuousOn.div
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousOn fun z hz => hz

theorem minkB_eq_affOf (w : 𝕄) {z : 𝕄} (h : 0 < z.2 0) :
    minkB w z = z.2 0 * minkB w (kx (affOf z)) := by
  rw [kx_affOf h.ne', minkB_smul_right, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

variable (t : DSTriangle)

/-- **The triangle in the affine chart**: `K = {k : ⟨n_i, kx k⟩ ≥ 0 ∀ i}`. -/
def K : Set ℂ := {k | ∀ i, 0 ≤ minkB (t.n i) (kx k)}

theorem kx_mem_T_iff (k : ℂ) : kx k ∈ t.T ↔ k ∈ t.K := Iff.rfl

theorem convex_K : Convex ℝ t.K := by
  intro x hx y hy a b ha hb hab i
  have e : minkB (t.n i) (kx (a • x + b • y)) =
      a * minkB (t.n i) (kx x) + b * minkB (t.n i) (kx y) := by
    simp only [minkB_kx, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    obtain rfl : b = 1 - a := by linarith
    ring
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem continuous_minkB_fix (w : 𝕄) : Continuous fun z : 𝕄 => minkB w z :=
  HypTriangle.continuous_minkB_fixLeft w

theorem continuous_minkB_kx (w : 𝕄) : Continuous fun k => minkB w (kx k) := by
  simp only [minkB_kx]
  fun_prop

theorem isClosed_K : IsClosed t.K := by
  simp only [K, setOf_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_minkB_kx _)

/-- On `T`, `μ_i(z) x_i ≤ x(z)`. -/
theorem μ_mul_x_le {z : 𝕄} (hz : z ∈ t.T) (i : Fin 3) : t.μ z i * (t.v i).2 0 ≤ z.2 0 := by
  have e := congrArg (fun w : 𝕄 => w.2 0) (t.eq_sum z)
  simp only [Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at e
  have m0 := mul_nonneg (t.μ_nonneg hz 0) (t.v_x_pos 0).le
  have m1 := mul_nonneg (t.μ_nonneg hz 1) (t.v_x_pos 1).le
  have m2 := mul_nonneg (t.μ_nonneg hz 2) (t.v_x_pos 2).le
  fin_cases i <;> simp <;> linarith

theorem norm_kx_le {k : ℂ} (hk : k ∈ t.K) :
    ‖kx k‖ ≤ ∑ i, ‖t.v i‖ / (t.v i).2 0 := by
  have hz : kx k ∈ t.T := hk
  have hb : ∀ i, t.μ (kx k) i ≤ 1 / (t.v i).2 0 := fun i => by
    rw [le_div_iff₀ (t.v_x_pos i)]
    simpa using t.μ_mul_x_le hz i
  rw [t.eq_sum (kx k)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (t.μ_nonneg hz i), div_eq_mul_inv, mul_comm (‖t.v i‖)]
  exact mul_le_mul_of_nonneg_right (by simpa using hb i) (norm_nonneg _)

theorem isBounded_K : Bornology.IsBounded t.K := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := 2 * ∑ i, ‖t.v i‖ / (t.v i).2 0)).subset fun k hk => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := t.norm_kx_le hk
  have h1 : |k.re| ≤ ‖kx k‖ := by
    have := norm_fst_le (kx k); rwa [kx_fst, Real.norm_eq_abs] at this
  have h2 : |k.im| ≤ ‖kx k‖ := by
    have a := PiLp.norm_apply_le (kx k).2 1
    have b := norm_snd_le (kx k)
    have c : ‖(kx k).2.ofLp 1‖ = |k.im| := by
      rw [Real.norm_eq_abs]; congr 1
    linarith
  linarith [Complex.norm_le_abs_re_add_abs_im k]

theorem isCompact_K : IsCompact t.K :=
  Metric.isCompact_of_isClosed_isBounded t.isClosed_K t.isBounded_K

theorem x_pos_sum : 0 < (t.v 0 + t.v 1 + t.v 2).2 0 := by
  have := t.v_x_pos 0; have := t.v_x_pos 1; have := t.v_x_pos 2
  simp only [Prod.snd_add, PiLp.add_apply]; linarith

theorem minkB_n_sum_pos (j : Fin 3) : 0 < minkB (t.n j) (t.v 0 + t.v 1 + t.v 2) := by
  have h01 := t.n_v 0 1 (by decide)
  have h02 := t.n_v 0 2 (by decide)
  have h10 := t.n_v 1 0 (by decide)
  have h12 := t.n_v 1 2 (by decide)
  have h20 := t.n_v 2 0 (by decide)
  have h21 := t.n_v 2 1 (by decide)
  have := t.v_inside j
  simp only [minkB_add_right]
  fin_cases j <;> simp at this ⊢ <;> linarith

theorem interior_K_nonempty : (interior t.K).Nonempty := by
  set w := t.v 0 + t.v 1 + t.v 2
  have hpos : ∀ j, 0 < minkB (t.n j) (kx (affOf w)) := fun j => by
    have := t.minkB_n_sum_pos j
    rw [minkB_eq_affOf _ t.x_pos_sum] at this
    exact pos_of_mul_pos_right this t.x_pos_sum.le
  set U : Set ℂ := ⋂ j, {k : ℂ | 0 < minkB (t.n j) (kx k)}
  have hUo : IsOpen U :=
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_minkB_kx _)
  have hUK : U ⊆ t.K := fun k hk j => (mem_iInter.1 hk j).le
  exact ⟨affOf w, interior_maximal hUK hUo (mem_iInter.2 hpos)⟩

/-- The homeomorphism of the plane taking the triangle `K` onto the closed unit disc
(mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`), as
`GX.HypTriangle.eK`. -/
def eK : ℂ ≃ₜ ℂ :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall t.convex_K t.interior_K_nonempty
    t.isBounded_K).choose

theorem eK_spec : t.eK '' interior t.K = Metric.ball 0 1 ∧
    t.eK '' closure t.K = Metric.closedBall 0 1 ∧
    t.eK '' frontier t.K = Metric.sphere 0 1 :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall t.convex_K t.interior_K_nonempty
    t.isBounded_K).choose_spec

theorem eK_image_K : t.eK '' t.K = Metric.closedBall 0 1 := by
  rw [← t.isClosed_K.closure_eq]; exact t.eK_spec.2.1

/-- **The open triangle**: `interior K = {k | ⟨n_i, kx k⟩ > 0 ∀ i}`. -/
theorem mem_interior_K_iff_pos (v : ℂ) :
    v ∈ interior t.K ↔ ∀ k, 0 < minkB (t.n k) (kx v) := by
  constructor
  · intro hv k
    by_contra hk
    push Not at hk
    have hvK : v ∈ t.K := interior_subset hv
    have h0 : minkB (t.n k) (kx v) = 0 := le_antisymm hk (hvK k)
    set g : ℂ := ⟨-(t.n k).1, (t.n k).2 1⟩
    have hgn : ‖g‖ ^ 2 = (t.n k).1 ^ 2 + (t.n k).2 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [g]; ring
    have hg : 0 < ‖g‖ := by
      rw [norm_pos_iff]
      intro hg0
      have e1 : (t.n k).1 = 0 := by
        have := congrArg Complex.re hg0; simpa [g] using this
      have e2 : (t.n k).2 1 = 0 := by
        have := congrArg Complex.im hg0; simpa [g] using this
      have hu := t.unit k
      rw [minkQ_coords, e1, e2] at hu
      rw [minkB_kx, e1, e2] at h0
      have : (t.n k).2 0 = 0 := by linarith
      rw [this] at hu; norm_num at hu
    have ht : Tendsto (fun δ : ℝ => v + (-(δ : ℂ)) * g) (𝓝[>] 0) (𝓝 v) := by
      have : Continuous fun δ : ℝ => v + (-(δ : ℂ)) * g := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((ht.eventually (isOpen_interior.mem_nhds hv)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hK := interior_subset h1 k
    rw [minkB_kx] at hK h0
    have hδ : (0 : ℝ) < δ := h2
    have hre : (v + (-(δ : ℂ)) * g).re = v.re + δ * (t.n k).1 := by simp [g]
    have him : (v + (-(δ : ℂ)) * g).im = v.im - δ * (t.n k).2 1 := by simp [g]; ring
    rw [hre, him] at hK
    have : 0 < δ * ‖g‖ ^ 2 := by positivity
    nlinarith
  · intro hv
    set U : Set ℂ := ⋂ k, {w : ℂ | 0 < minkB (t.n k) (kx w)}
    have hUo : IsOpen U :=
      isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_minkB_kx _)
    have hUK : U ⊆ t.K := fun w hw k => (mem_iInter.1 hw k).le
    exact interior_maximal hUK hUo (mem_iInter.2 hv)

theorem mem_interior_K_iff (v : ℂ) : v ∈ interior t.K ↔ ‖t.eK v‖ < 1 := by
  rw [← mem_ball_zero_iff, ← t.eK_spec.1, t.eK.injective.mem_set_image]

theorem norm_eK_le {k : ℂ} (hk : k ∈ t.K) : ‖t.eK k‖ ≤ 1 := by
  have : t.eK k ∈ t.eK '' t.K := ⟨_, hk, rfl⟩
  rw [t.eK_image_K, mem_closedBall_zero_iff] at this
  exact this

/-- **The disc coordinate is interior exactly over the open triangle.** -/
theorem norm_eK_lt_iff (k : ℂ) : ‖t.eK k‖ < 1 ↔ ∀ j, 0 < minkB (t.n j) (kx k) := by
  rw [← t.mem_interior_K_iff, t.mem_interior_K_iff_pos]

theorem norm_eK_eq_one_iff {k : ℂ} (hk : k ∈ t.K) :
    ‖t.eK k‖ = 1 ↔ ∃ j, minkB (t.n j) (kx k) = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := (t.norm_eK_lt_iff k).2 fun j => lt_of_le_of_ne (hk j) (hne j).symm
    linarith
  · rintro ⟨j, hj⟩
    refine le_antisymm (t.norm_eK_le hk) ?_
    by_contra hlt
    rw [not_le, t.norm_eK_lt_iff] at hlt
    exact absurd (hlt j) (by rw [hj]; exact lt_irrefl 0)

/-- `T ∖ {0}` in the affine chart: the affine coordinate of a non-zero point of `T` is in `K`. -/
theorem affOf_mem_K {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) : affOf z ∈ t.K := fun j => by
  have hx := t.x_pos_of_mem_T hz h0
  have h := hz j
  rw [minkB_eq_affOf _ hx] at h
  exact (mul_nonneg_iff_of_pos_left hx).1 h

end Affine

/-! ## 2. The double, as a space: the round sphere `𝕊²` -/

section Double

variable (t : DSTriangle)

/-- **The double of the de Sitter triangle**, as a space: the round sphere `𝕊²` (as
`GX.HypTriangle.HypDouble`). A point `(s, w)` (`s ∈ ℝ`, `|w| ≤ 1`) lies over the point
`kx (e_K⁻¹ w)` of the cone `T` (`GX.DSTriangle.foldV`), on the upper copy if `s ≥ 0`, on the lower
copy if `s ≤ 0`: the closed unit disc is the triangle in the affine chart `x = 1` (`e_K`), and
`𝕊²` is the double of the closed disc along its boundary circle `s = 0`. -/
def DSDouble (_t : DSTriangle) : Type := Sph2

instance : TopologicalSpace t.DSDouble := inferInstanceAs (TopologicalSpace Sph2)

instance : T2Space t.DSDouble := inferInstanceAs (T2Space Sph2)

instance : CompactSpace t.DSDouble := inferInstanceAs (CompactSpace Sph2)

instance : ConnectedSpace t.DSDouble := inferInstanceAs (ConnectedSpace Sph2)

instance : LocallyConnectedSpace t.DSDouble := inferInstanceAs (LocallyConnectedSpace Sph2)

instance : SecondCountableTopology t.DSDouble := inferInstanceAs (SecondCountableTopology Sph2)

/-- The underlying point of `𝕊²`. -/
def toSph2 (y : t.DSDouble) : Sph2 := y

/-- A point of `𝕊²` as a point of the double. -/
def ofSph2 (y : Sph2) : t.DSDouble := y

/-- **The double is `𝕊²`.** -/
def homeoSph2 : t.DSDouble ≃ₜ Sph2 := Homeomorph.refl Sph2

/-- The height `s` of a point of the double: `≥ 0` on the upper copy, `≤ 0` on the lower. -/
def height (y : t.DSDouble) : ℝ := ((t.toSph2 y : Sph2) : Euc3).fst

/-- The disc coordinate `w` of a point of the double. -/
def disc (y : t.DSDouble) : ℂ := ((t.toSph2 y : Sph2) : Euc3).snd

theorem height_sq_add (y : t.DSDouble) : t.height y ^ 2 + ‖t.disc y‖ ^ 2 = 1 := by
  rw [height, disc, ← norm_polarSum_sq, norm_raySphere, one_pow]

theorem continuous_height : Continuous t.height :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.fst).comp continuous_subtype_val

theorem continuous_disc : Continuous t.disc :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.snd).comp continuous_subtype_val

theorem norm_disc_le (y : t.DSDouble) : ‖t.disc y‖ ≤ 1 := by
  have := t.height_sq_add y
  nlinarith [norm_nonneg (t.disc y), sq_nonneg (t.height y)]

theorem eK_symm_disc_mem_K (y : t.DSDouble) : t.eK.symm (t.disc y) ∈ t.K := by
  have h : t.disc y ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (t.norm_disc_le y)
  rw [← t.eK_image_K] at h
  obtain ⟨v, hv, hve⟩ := h
  rw [← hve, Homeomorph.symm_apply_apply]; exact hv

/-- **The folding map of the double onto the cone `T`**, read in the affine chart `x = 1`. -/
def foldV (y : t.DSDouble) : 𝕄 := kx (t.eK.symm (t.disc y))

/-- The ray of a vector of `ℝ^{1,2}`, a point of `HS²` (the pole at `0`). -/
def ray (v : 𝕄) : HS 2 := rayNormalize (HS.pole 2) v

/-- **The folding map of the double onto the triangle of `HS²`**: the ray of `foldV`. -/
def fold (y : t.DSDouble) : HS 2 := ray (t.foldV y)

theorem foldV_mem_T (y : t.DSDouble) : t.foldV y ∈ t.T := t.eK_symm_disc_mem_K y

theorem foldV_ne_zero (y : t.DSDouble) : t.foldV y ≠ 0 := kx_ne_zero _

theorem foldV_x (y : t.DSDouble) : (t.foldV y).2 0 = 1 := kx_snd_zero _

theorem continuous_foldV : Continuous t.foldV :=
  continuous_kx.comp (t.eK.symm.continuous.comp t.continuous_disc)

theorem coe_ray {v : 𝕄} (hv : v ≠ 0) : (ray v : 𝕄) = ‖v‖⁻¹ • v := coe_rayNormalize _ hv

theorem continuousAt_ray {v : 𝕄} (hv : v ≠ 0) : ContinuousAt ray v :=
  continuousAt_rayNormalize _ hv

theorem continuous_fold : Continuous t.fold :=
  continuous_iff_continuousAt.2 fun y =>
    (continuousAt_ray (t.foldV_ne_zero y)).comp t.continuous_foldV.continuousAt

/-- **The fold lands in the cone `T`** (its ray is a positive multiple of `foldV`). -/
theorem fold_mem_T (y : t.DSDouble) : (t.fold y : 𝕄) ∈ t.T := fun j => by
  rw [fold, coe_ray (t.foldV_ne_zero y), minkB_smul_right]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (t.foldV_mem_T y j)

theorem eK_affOf_foldV (y : t.DSDouble) : t.eK (affOf (t.foldV y)) = t.disc y := by
  rw [foldV, affOf_kx, Homeomorph.apply_symm_apply]

/-- A point of the double is determined by its height and its disc coordinate. -/
theorem ext_height_disc {y y' : t.DSDouble} (h1 : t.height y = t.height y')
    (h2 : t.disc y = t.disc y') : y = y' := by
  have : ((t.toSph2 y : Sph2) : Euc3) = ((t.toSph2 y' : Sph2) : Euc3) := by
    have e : ∀ z : t.DSDouble,
        ((t.toSph2 z : Sph2) : Euc3) = WithLp.toLp 2 (t.height z, t.disc z) :=
      fun z => rfl
    rw [e, e, h1, h2]
  exact Subtype.ext this

/-- **The height vanishes exactly over the boundary of `T`.** -/
theorem height_eq_zero_iff (y : t.DSDouble) :
    t.height y = 0 ↔ ∃ j, minkB (t.n j) (t.foldV y) = 0 := by
  rw [foldV, ← t.norm_eK_eq_one_iff (t.eK_symm_disc_mem_K y), Homeomorph.apply_symm_apply]
  have := t.height_sq_add y
  constructor
  · intro h; rw [h] at this; nlinarith [norm_nonneg (t.disc y)]
  · intro h; rw [h] at this; nlinarith

/-- **On the circle `s = 0` the point lies over a side.** -/
theorem exists_side_of_height_eq_zero {y : t.DSDouble} (hy : t.height y = 0) :
    ∃ k, minkB (t.n k) (t.foldV y) = 0 :=
  (t.height_eq_zero_iff y).1 hy

/-- **Off the circle `s = 0` the point lies over the open triangle.** -/
theorem minkB_foldV_pos {y : t.DSDouble} (hy : t.height y ≠ 0) (j : Fin 3) :
    0 < minkB (t.n j) (t.foldV y) := by
  rcases lt_or_eq_of_le (t.foldV_mem_T y j) with h | h
  · exact h
  · exact absurd ((t.height_eq_zero_iff y).2 ⟨j, h.symm⟩) hy

/-- A point of the double over a vertex: `foldV` of it is `v_i / x(v_i)`. -/
theorem norm_eK_affOf_v (i : Fin 3) : ‖t.eK (affOf (t.v i))‖ = 1 := by
  have hK : affOf (t.v i) ∈ t.K := by
    refine t.affOf_mem_K (fun j => ?_) (t.v_ne_zero i)
    by_cases h : j = i
    · subst h; exact (t.v_inside j).le
    · rw [t.n_v i j h]
  refine (t.norm_eK_eq_one_iff hK).2 ⟨i + 1, ?_⟩
  rw [kx_affOf (t.v_x_pos i).ne', minkB_smul_right, t.n_v i (i + 1) (by fin_cases i <;> decide),
    mul_zero]

theorem norm_vertexVec (i : Fin 3) :
    ‖(WithLp.toLp 2 ((0 : ℝ), t.eK (affOf (t.v i))) : Euc3)‖ = 1 := by
  have h := norm_toLp_sq (0 : ℝ) (t.eK (affOf (t.v i)))
  rw [t.norm_eK_affOf_v, zero_pow two_ne_zero, zero_add, one_pow] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 ((0 : ℝ), t.eK (affOf (t.v i))) : Euc3)]

/-- **The vertex `i` of the double**, on the circle `s = 0` over `v_i`. -/
def vertex (i : Fin 3) : t.DSDouble :=
  t.ofSph2 ⟨WithLp.toLp 2 ((0 : ℝ), t.eK (affOf (t.v i))),
    mem_sphere_zero_iff_norm.2 (t.norm_vertexVec i)⟩

theorem height_vertex (i : Fin 3) : t.height (t.vertex i) = 0 := rfl

theorem disc_vertex (i : Fin 3) : t.disc (t.vertex i) = t.eK (affOf (t.v i)) := rfl

/-- **The vertex `i` lies over `v_i`.** -/
theorem foldV_vertex (i : Fin 3) : t.foldV (t.vertex i) = ((t.v i).2 0)⁻¹ • t.v i := by
  rw [foldV, disc_vertex, Homeomorph.symm_apply_apply, kx_affOf (t.v_x_pos i).ne']

theorem fold_vertex (i : Fin 3) : t.fold (t.vertex i) = t.vRay i := by
  apply Subtype.ext
  have hx := t.v_x_pos i
  have hne : ((t.v i).2 0)⁻¹ • t.v i ≠ 0 := smul_ne_zero (inv_ne_zero hx.ne') (t.v_ne_zero i)
  rw [fold, foldV_vertex, coe_ray hne, coe_vRay, norm_smul, smul_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hx), mul_inv, inv_inv]
  congr 1
  field_simp

theorem minkB_foldV_vertex (i j : Fin 3) :
    minkB (t.n j) (t.foldV (t.vertex i)) = ((t.v i).2 0)⁻¹ * minkB (t.n j) (t.v i) := by
  rw [foldV_vertex, minkB_smul_right]

/-- **The three vertices are distinct.** -/
theorem vertex_injective : Injective t.vertex := by
  intro i j h
  by_contra hij
  have e := t.minkB_foldV_vertex i i
  rw [h, t.minkB_foldV_vertex j i, t.n_v j i hij, mul_zero] at e
  have := mul_pos (inv_pos.2 (t.v_x_pos i)) (t.v_inside i)
  linarith

/-- **A point of the double is the vertex `i` iff it lies over both sides through `v_i`.** -/
theorem eq_vertex_iff (y : t.DSDouble) (i : Fin 3) :
    y = t.vertex i ↔
      minkB (t.n (i + 1)) (t.foldV y) = 0 ∧ minkB (t.n (i + 2)) (t.foldV y) = 0 := by
  constructor
  · rintro rfl
    rw [t.minkB_foldV_vertex, t.minkB_foldV_vertex, t.n_v i _ (by fin_cases i <;> decide),
      t.n_v i _ (by fin_cases i <;> decide)]
    simp
  · rintro ⟨h1, h2⟩
    have hμ1 : t.μ (t.foldV y) (i + 1) = 0 := by rw [μ, h1, zero_div]
    have hμ2 : t.μ (t.foldV y) (i + 2) = 0 := by rw [μ, h2, zero_div]
    have hsum : t.foldV y = t.μ (t.foldV y) i • t.v i := by
      conv_lhs => rw [t.eq_sum (t.foldV y)]
      fin_cases i <;> simp_all [Fin.sum_univ_three]
    have hx : t.μ (t.foldV y) i * (t.v i).2 0 = 1 := by
      have := congrArg (fun w : 𝕄 => w.2 0) hsum
      simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, t.foldV_x] at this
      linarith
    have hμ : t.μ (t.foldV y) i = ((t.v i).2 0)⁻¹ := eq_inv_of_mul_eq_one_left hx
    have hF : t.foldV y = t.foldV (t.vertex i) := by rw [foldV_vertex, ← hμ, ← hsum]
    have hd : t.disc y = t.disc (t.vertex i) := by
      have := congrArg affOf hF
      rw [foldV, foldV, affOf_kx, affOf_kx] at this
      exact t.eK.symm.injective this
    refine t.ext_height_disc ?_ hd
    rw [height_vertex, t.height_eq_zero_iff]
    exact ⟨i + 1, h1⟩

end Double

/-! ## 3. The side charts -/

section SideCharts

variable (t : DSTriangle)

/-- **The side chart domain** `U_k`: the points of the double over `T` minus the two sides
through `v_k`'s opposite ends, i.e. `⟨n_{k+1}, fold⟩ > 0` and `⟨n_{k+2}, fold⟩ > 0`. -/
def U (k : Fin 3) : Set t.DSDouble :=
  {y | 0 < minkB (t.n (k + 1)) (t.foldV y) ∧ 0 < minkB (t.n (k + 2)) (t.foldV y)}

theorem isOpen_U (k : Fin 3) : IsOpen (t.U k) := by
  simp only [U, setOf_and]
  exact (isOpen_lt continuous_const ((continuous_minkB_fix _).comp t.continuous_foldV)).inter
    (isOpen_lt continuous_const ((continuous_minkB_fix _).comp t.continuous_foldV))

/-- On `U_k`, the only side the point can lie over is the side `k`. -/
theorem eq_of_mem_U {k j : Fin 3} {y : t.DSDouble} (hy : y ∈ t.U k)
    (hj : minkB (t.n j) (t.foldV y) = 0) : j = k := by
  rcases SphTriangle.fin3_cases k j with rfl | rfl | rfl
  · rfl
  · exact absurd hj hy.1.ne'
  · exact absurd hj hy.2.ne'

/-- **The three side charts cover exactly the complement of the vertices.** -/
theorem exists_mem_U_iff (y : t.DSDouble) : (∃ k, y ∈ t.U k) ↔ y ∉ range t.vertex := by
  constructor
  · rintro ⟨k, hk⟩ ⟨i, rfl⟩
    obtain ⟨h1, h2⟩ := (t.eq_vertex_iff (t.vertex i) i).1 rfl
    have e1 := t.eq_of_mem_U hk h1
    have e2 := t.eq_of_mem_U hk h2
    rw [← e2] at e1
    fin_cases i <;> simp at e1
  · intro hv
    have hB := t.foldV_mem_T y
    by_contra hc
    push Not at hc
    have h0 : minkB (t.n 0) (t.foldV y) = 0 ∨ minkB (t.n 0) (t.foldV y) ≠ 0 := em _
    have nv : ∀ i, ¬ (minkB (t.n (i + 1)) (t.foldV y) = 0 ∧
        minkB (t.n (i + 2)) (t.foldV y) = 0) := fun i h => hv ⟨i, ((t.eq_vertex_iff y i).2 h).symm⟩
    have c0 := hc 0
    have c1 := hc 1
    have c2 := hc 2
    have n0 := nv 0
    have n1 := nv 1
    have n2 := nv 2
    simp only [U, mem_setOf_eq, not_and, not_lt] at c0 c1 c2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at c0 c1 c2 n0 n1 n2
    have b0 := hB 0
    have b1 := hB 1
    have b2 := hB 2
    rcases lt_or_eq_of_le b0 with p0 | p0 <;> rcases lt_or_eq_of_le b1 with p1 | p1 <;>
      rcases lt_or_eq_of_le b2 with p2 | p2
    · linarith [c0 p1]
    · linarith [c2 p0]
    · linarith [c1 p2]
    · exact n0 ⟨p1.symm, p2.symm⟩ |>.elim
    · linarith [c0 p1]
    · exact n1 ⟨p2.symm, p0.symm⟩ |>.elim
    · exact n2 ⟨p0.symm, p1.symm⟩ |>.elim
    · exact n0 ⟨p1.symm, p2.symm⟩ |>.elim

/-! ### Unfolding across the side `k` -/

/-- **The unfolding of `ℝ^{1,2}` across the side `k`**: the identity on `⟨n_k, ·⟩ ≥ 0` and the
reflection `σ_k` on `⟨n_k, ·⟩ < 0`. -/
def rfold (k : Fin 3) (z : 𝕄) : 𝕄 := if 0 ≤ minkB (t.n k) z then z else t.σ k z

theorem continuous_σ (k : Fin 3) : Continuous (t.σ k) :=
  LinearMap.continuous_of_finiteDimensional (t.σ k : 𝕄 →ₗ[ℝ] 𝕄)

theorem minkB_n_σ (k : Fin 3) (z : 𝕄) : minkB (t.n k) (t.σ k z) = -minkB (t.n k) z := by
  rw [σ_apply, minkB_sub_right, minkB_smul_right, ← minkQ_eq_minkB, t.unit]; ring

theorem σ_of_minkB_eq_zero {k : Fin 3} {z : 𝕄} (h : minkB (t.n k) z = 0) : t.σ k z = z :=
  minkRefl_of_minkB_eq_zero _ h

theorem continuous_rfold (k : Fin 3) : Continuous (t.rfold k) :=
  continuous_if_le continuous_const (continuous_minkB_fix _)
    continuous_id.continuousOn
    (t.continuous_σ k).continuousOn fun _ h => (t.σ_of_minkB_eq_zero h.symm).symm

theorem minkB_n_rfold (k : Fin 3) (z : 𝕄) : minkB (t.n k) (t.rfold k z) = |minkB (t.n k) z| := by
  unfold rfold
  split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [minkB_n_σ, abs_of_neg (not_le.1 h)]

theorem rfold_of_nonneg {k : Fin 3} {z : 𝕄} (h : 0 ≤ minkB (t.n k) z) : t.rfold k z = z :=
  if_pos h

theorem rfold_of_neg {k : Fin 3} {z : 𝕄} (h : minkB (t.n k) z < 0) : t.rfold k z = t.σ k z :=
  if_neg (not_le.2 h)

theorem rfold_ne_zero (k : Fin 3) {z : 𝕄} (h : z ≠ 0) : t.rfold k z ≠ 0 := by
  unfold rfold
  split_ifs
  · exact h
  · exact (LinearEquiv.map_ne_zero_iff _).2 h

theorem minkQ_rfold (k : Fin 3) (z : 𝕄) :
    Causal.Flat.minkQ (t.rfold k z) = Causal.Flat.minkQ z := by
  unfold rfold
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

/-! ### The inverse chart `HS² ⇀ DSDouble` -/

/-- The open set `V_k ⊂ HS²` of the side chart `k`. -/
def Vv (k : Fin 3) : Set (HS 2) :=
  {r | 0 < minkB (t.n (k + 1)) (t.rfold k r) ∧ 0 < minkB (t.n (k + 2)) (t.rfold k r)}

/-- Its compact closure-like companion `K_k ⊂ HS²`. -/
def Kv (k : Fin 3) : Set (HS 2) :=
  {r | 0 ≤ minkB (t.n (k + 1)) (t.rfold k r) ∧ 0 ≤ minkB (t.n (k + 2)) (t.rfold k r)}

theorem continuous_rfold_coe (k : Fin 3) : Continuous fun r : HS 2 => t.rfold k r :=
  (t.continuous_rfold k).comp continuous_subtype_val

theorem isOpen_Vv (k : Fin 3) : IsOpen (t.Vv k) := by
  simp only [Vv, setOf_and]
  exact (isOpen_lt continuous_const
    ((continuous_minkB_fix _).comp (t.continuous_rfold_coe k))).inter
    (isOpen_lt continuous_const ((continuous_minkB_fix _).comp (t.continuous_rfold_coe k)))

theorem isCompact_Kv (k : Fin 3) : IsCompact (t.Kv k) := by
  simp only [Kv, setOf_and]
  exact ((isClosed_le continuous_const ((continuous_minkB_fix _).comp
    (t.continuous_rfold_coe k))).inter (isClosed_le continuous_const
      ((continuous_minkB_fix _).comp (t.continuous_rfold_coe k)))).isCompact

theorem Vv_subset_Kv (k : Fin 3) : t.Vv k ⊆ t.Kv k := fun _ h => ⟨h.1.le, h.2.le⟩

theorem rfold_mem_T {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : t.rfold k r ∈ t.T := fun j => by
  rcases SphTriangle.fin3_cases k j with rfl | rfl | rfl
  · rw [minkB_n_rfold]; exact abs_nonneg _
  · exact hr.1
  · exact hr.2

theorem rfold_coe_ne_zero (k : Fin 3) (r : HS 2) : t.rfold k r ≠ 0 :=
  t.rfold_ne_zero k (raySphere_ne_zero r)

theorem rfold_x_pos {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : 0 < (t.rfold k r).2 0 :=
  t.x_pos_of_mem_T (t.rfold_mem_T hr) (t.rfold_coe_ne_zero k r)

/-- The disc coordinate of the point of the double read by the chart `k` at `r`. -/
def wv (k : Fin 3) (r : HS 2) : ℂ := t.eK (affOf (t.rfold k r))

theorem affOf_rfold_mem_K {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    affOf (t.rfold k r) ∈ t.K :=
  t.affOf_mem_K (t.rfold_mem_T hr) (t.rfold_coe_ne_zero k r)

theorem norm_wv_le {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : ‖t.wv k r‖ ≤ 1 :=
  t.norm_eK_le (t.affOf_rfold_mem_K hr)

theorem norm_wv_eq_one_iff {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    ‖t.wv k r‖ = 1 ↔ ∃ j, minkB (t.n j) (t.rfold k r) = 0 := by
  rw [wv, t.norm_eK_eq_one_iff (t.affOf_rfold_mem_K hr)]
  refine exists_congr fun j => ?_
  rw [minkB_eq_affOf _ (t.rfold_x_pos hr)]
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left (t.rfold_x_pos hr).ne'

/-- The height of the point of the double read by the chart `k` at `r`: on the upper copy when
`⟨n_k, r⟩ ≥ 0`. -/
def hv (k : Fin 3) (r : HS 2) : ℝ :=
  if 0 ≤ minkB (t.n k) r then √(1 - ‖t.wv k r‖ ^ 2) else -√(1 - ‖t.wv k r‖ ^ 2)

theorem sqrt_wv_eq_zero {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) (h : minkB (t.n k) r = 0) :
    √(1 - ‖t.wv k r‖ ^ 2) = 0 := by
  have : ‖t.wv k r‖ = 1 :=
    (t.norm_wv_eq_one_iff hr).2 ⟨k, by rw [minkB_n_rfold, h, abs_zero]⟩
  rw [this]; norm_num

theorem hv_sq {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.hv k r ^ 2 = 1 - ‖t.wv k r‖ ^ 2 := by
  have h1 : 0 ≤ 1 - ‖t.wv k r‖ ^ 2 := by
    have := t.norm_wv_le hr; nlinarith [norm_nonneg (t.wv k r)]
  unfold hv
  split_ifs <;> simp [Real.sq_sqrt h1]

/-- The point of the double read by the chart `k` at `r`, as a vector of `ℝ ⊕ ℂ`. -/
def chartVec (k : Fin 3) (r : HS 2) : Euc3 := WithLp.toLp 2 (t.hv k r, t.wv k r)

theorem norm_chartVec {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) : ‖t.chartVec k r‖ = 1 := by
  have h := norm_toLp_sq (t.hv k r) (t.wv k r)
  rw [t.hv_sq hr, sub_add_cancel] at h
  have : ‖t.chartVec k r‖ ^ 2 = 1 := h
  nlinarith [norm_nonneg (t.chartVec k r)]

/-- **The inverse side chart** `HS² → DSDouble`: `r` goes to the point over the ray of
`rfold_k r`, on the upper copy iff `⟨n_k, r⟩ ≥ 0`. -/
def chartMap (k : Fin 3) (r : HS 2) : t.DSDouble :=
  if hh : ‖t.chartVec k r‖ = 1 then t.ofSph2 ⟨t.chartVec k r, mem_sphere_zero_iff_norm.2 hh⟩
  else t.ofSph2 northPole

theorem coe_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    ((t.toSph2 (t.chartMap k r) : Sph2) : Euc3) = t.chartVec k r := by
  rw [chartMap, dif_pos (t.norm_chartVec hr)]; rfl

theorem disc_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.disc (t.chartMap k r) = t.wv k r := by
  rw [disc, t.coe_chartMap hr]; rfl

theorem height_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.height (t.chartMap k r) = t.hv k r := by
  rw [height, t.coe_chartMap hr]; rfl

theorem foldV_chartMap {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.foldV (t.chartMap k r) = ((t.rfold k r).2 0)⁻¹ • t.rfold k r := by
  rw [foldV, t.disc_chartMap hr, wv, Homeomorph.symm_apply_apply,
    kx_affOf (t.rfold_x_pos hr).ne']

theorem continuousOn_wv (k : Fin 3) : ContinuousOn (t.wv k) (t.Kv k) :=
  t.eK.continuous.comp_continuousOn (continuousOn_affOf.comp
    (t.continuous_rfold_coe k).continuousOn fun _ hr => (t.rfold_x_pos hr).ne')

theorem continuousOn_chartMap (k : Fin 3) : ContinuousOn (t.chartMap k) (t.Kv k) := by
  rw [continuousOn_iff_continuous_restrict]
  have hw : Continuous fun r : t.Kv k => t.wv k r :=
    (continuousOn_iff_continuous_restrict.1 (t.continuousOn_wv k))
  have hs : Continuous fun r : t.Kv k => √(1 - ‖t.wv k r‖ ^ 2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hw.norm.pow 2))
  have hh : Continuous fun r : t.Kv k => t.hv k r := by
    unfold hv
    exact continuous_if_le continuous_const
      ((continuous_minkB_fix _).comp
        (continuous_subtype_val.comp continuous_subtype_val))
      hs.continuousOn hs.neg.continuousOn fun r h => by
        show √(1 - ‖t.wv k r‖ ^ 2) = -√(1 - ‖t.wv k r‖ ^ 2)
        rw [t.sqrt_wv_eq_zero r.2 h.symm, neg_zero]
  have hv : Continuous fun r : t.Kv k => t.chartVec k r :=
    (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (hh.prodMk hw)
  have heq : (t.Kv k).restrict (t.chartMap k) = fun r : t.Kv k =>
      t.ofSph2 ⟨t.chartVec k r, mem_sphere_zero_iff_norm.2 (t.norm_chartVec r.2)⟩ := by
    funext r; simp only [Set.restrict, chartMap, dif_pos (t.norm_chartVec r.2)]
  rw [heq]
  exact hv.subtype_mk _

/-- Two points of `HS²` that are positive multiples of each other are equal. -/
theorem hs_eq_of_eq_smul {r r' : HS 2} {c : ℝ} (hc : 0 < c) (h : (r : 𝕄) = c • (r' : 𝕄)) :
    r = r' := by
  have hn := congrArg norm h
  rw [norm_smul, norm_raySphere, norm_raySphere, Real.norm_eq_abs, abs_of_pos hc, mul_one] at hn
  apply Subtype.ext
  rw [h, ← hn, one_smul]

/-- On `V_k`, the circle `s = 0` is read on the side `k` only. -/
theorem minkB_eq_zero_of_sqrt {k : Fin 3} {r : HS 2} (hr : r ∈ t.Vv k)
    (h : √(1 - ‖t.wv k r‖ ^ 2) = 0) : minkB (t.n k) r = 0 := by
  have hK := t.Vv_subset_Kv k hr
  have h1 : ‖t.wv k r‖ = 1 := by
    have := Real.sqrt_eq_zero'.1 h
    have := t.norm_wv_le hK
    nlinarith [norm_nonneg (t.wv k r)]
  obtain ⟨j, hj⟩ := (t.norm_wv_eq_one_iff hK).1 h1
  rcases SphTriangle.fin3_cases k j with rfl | rfl | rfl
  · rw [minkB_n_rfold] at hj; exact abs_eq_zero.1 hj
  · exact absurd hj hr.1.ne'
  · exact absurd hj hr.2.ne'

/-- **The inverse side chart is injective on `V_k`.** -/
theorem injOn_chartMap (k : Fin 3) : InjOn (t.chartMap k) (t.Vv k) := by
  intro r hr r' hr' he
  have hK := t.Vv_subset_Kv k hr
  have hK' := t.Vv_subset_Kv k hr'
  have hx := t.rfold_x_pos hK
  have hx' := t.rfold_x_pos hK'
  have hF : t.rfold k r = (((t.rfold k r).2 0) / (t.rfold k r').2 0) • t.rfold k r' := by
    have e := congrArg t.foldV he
    rw [t.foldV_chartMap hK, t.foldV_chartMap hK'] at e
    have e2 := congrArg (fun w : 𝕄 => ((t.rfold k r).2 0) • w) e
    simp only [smul_smul, mul_inv_cancel₀ hx.ne', one_smul] at e2
    rw [div_eq_mul_inv]; exact e2
  set c := ((t.rfold k r).2 0) / (t.rfold k r').2 0
  have hc : 0 < c := div_pos hx hx'
  have hH : t.hv k r = t.hv k r' := by
    rw [← t.height_chartMap hK, ← t.height_chartMap hK', he]
  -- the sheets agree
  have hsq : ∀ {r : HS 2}, r ∈ t.Vv k → minkB (t.n k) r < 0 → 0 < √(1 - ‖t.wv k r‖ ^ 2) :=
    fun {r} hr hneg => lt_of_le_of_ne (Real.sqrt_nonneg _)
      fun h => (t.minkB_eq_zero_of_sqrt hr h.symm ▸ hneg).false
  rcases le_or_gt 0 (minkB (t.n k) r) with h0 | h0 <;>
    rcases le_or_gt 0 (minkB (t.n k) r') with h0' | h0'
  · rw [t.rfold_of_nonneg h0, t.rfold_of_nonneg h0'] at hF
    exact hs_eq_of_eq_smul hc hF
  · exfalso
    have p := hsq hr' h0'
    simp only [hv, if_pos h0, if_neg (not_le.2 h0')] at hH
    linarith [Real.sqrt_nonneg (1 - ‖t.wv k r‖ ^ 2)]
  · exfalso
    have p := hsq hr h0
    simp only [hv, if_neg (not_le.2 h0), if_pos h0'] at hH
    linarith [Real.sqrt_nonneg (1 - ‖t.wv k r'‖ ^ 2)]
  · rw [t.rfold_of_neg h0, t.rfold_of_neg h0'] at hF
    have e := congrArg (t.σ k) hF
    rw [t.σ_σ, map_smul, t.σ_σ] at e
    exact hs_eq_of_eq_smul hc e

/-- **The side chart at a point of `U_k`**: the ray of `fold y` on the upper copy, of
`σ_k (fold y)` on the lower copy. -/
def devRay (k : Fin 3) (y : t.DSDouble) : HS 2 :=
  ray (if 0 ≤ t.height y then t.foldV y else t.σ k (t.foldV y))

theorem devVec_ne_zero (k : Fin 3) (y : t.DSDouble) :
    (if 0 ≤ t.height y then t.foldV y else t.σ k (t.foldV y)) ≠ 0 := by
  split_ifs
  · exact t.foldV_ne_zero y
  · exact (LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y)

theorem coe_devRay (k : Fin 3) (y : t.DSDouble) :
    (t.devRay k y : 𝕄) = ‖(if 0 ≤ t.height y then t.foldV y else t.σ k (t.foldV y))‖⁻¹ •
      (if 0 ≤ t.height y then t.foldV y else t.σ k (t.foldV y)) :=
  coe_ray (t.devVec_ne_zero k y)

/-- **`devRay` inverts the inverse side chart on `U_k`.** -/
theorem devRay_spec {k : Fin 3} {y : t.DSDouble} (hy : y ∈ t.U k) :
    t.devRay k y ∈ t.Vv k ∧ t.chartMap k (t.devRay k y) = y := by
  set z := t.foldV y with hz
  have hzT : z ∈ t.T := t.foldV_mem_T y
  -- the unfolded vector is a positive multiple of `z`, and the sheet is read on `⟨n_k, ·⟩`
  have key : ∃ a : ℝ, 0 < a ∧ t.rfold k (t.devRay k y) = a • z ∧
      (0 ≤ t.height y ↔ 0 ≤ minkB (t.n k) (t.devRay k y)) := by
    rw [coe_devRay]
    rcases le_or_gt 0 (t.height y) with h | h
    · simp only [if_pos h]
      have ha0 : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (t.foldV_ne_zero y))
      have hB : 0 ≤ minkB (t.n k) (‖z‖⁻¹ • z) := by
        rw [minkB_smul_right]; exact mul_nonneg ha0.le (hzT k)
      exact ⟨‖z‖⁻¹, ha0, t.rfold_of_nonneg hB, iff_of_true h hB⟩
    · simp only [if_neg (not_le.2 h)]
      have ha0 : 0 < ‖t.σ k z‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y)))
      have hB : minkB (t.n k) (‖t.σ k z‖⁻¹ • t.σ k z) < 0 := by
        rw [minkB_smul_right, minkB_n_σ]
        exact mul_neg_of_pos_of_neg ha0 (neg_neg_iff_pos.2 (t.minkB_foldV_pos h.ne k))
      refine ⟨‖t.σ k z‖⁻¹, ha0, ?_, iff_of_false (not_le.2 h) (not_le.2 hB)⟩
      rw [t.rfold_of_neg hB, map_smul, t.σ_σ]
  obtain ⟨a, ha0, hR, hsheet⟩ := key
  have hV : t.devRay k y ∈ t.Vv k := by
    refine ⟨?_, ?_⟩ <;> rw [hR, minkB_smul_right]
    · exact mul_pos ha0 hy.1
    · exact mul_pos ha0 hy.2
  refine ⟨hV, ?_⟩
  have hK := t.Vv_subset_Kv k hV
  have hw : t.wv k (t.devRay k y) = t.disc y := by
    rw [wv, hR, affOf_smul ha0.ne', hz, eK_affOf_foldV]
  have hsq : √(1 - ‖t.disc y‖ ^ 2) = |t.height y| := by
    have := t.height_sq_add y
    rw [show 1 - ‖t.disc y‖ ^ 2 = t.height y ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  refine t.ext_height_disc ?_ (by rw [t.disc_chartMap hK, hw])
  rw [t.height_chartMap hK, hv, hw, hsq]
  rcases le_or_gt 0 (t.height y) with h | h
  · rw [if_pos (hsheet.1 h), abs_of_nonneg h]
  · rw [if_neg (fun h' => (not_le.2 h) (hsheet.2 h')), abs_of_neg h, neg_neg]

/-- **The image of `V_k` under the inverse side chart is `U_k`.** -/
theorem chartMap_image_Vv (k : Fin 3) : t.chartMap k '' t.Vv k = t.U k := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hK := t.Vv_subset_Kv k hr
    have hx := inv_pos.2 (t.rfold_x_pos hK)
    refine ⟨?_, ?_⟩ <;> rw [t.foldV_chartMap hK, minkB_smul_right]
    · exact mul_pos hx hr.1
    · exact mul_pos hx hr.2
  · intro hy
    exact ⟨t.devRay k y, (t.devRay_spec hy).1, (t.devRay_spec hy).2⟩

theorem chartMap_mem_U_of_mem_Kv {k : Fin 3} {r : HS 2} (hr : r ∈ t.Kv k) :
    t.chartMap k r ∈ t.U k ↔ r ∈ t.Vv k := by
  have hx := inv_pos.2 (t.rfold_x_pos hr)
  simp only [U, mem_setOf_eq, t.foldV_chartMap hr, minkB_smul_right]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨pos_of_mul_pos_right h1 hx.le, pos_of_mul_pos_right h2 hx.le⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_pos hx h1, mul_pos hx h2⟩

theorem isOpenMap_chartMap (k : Fin 3) : IsOpenMap ((t.Vv k).restrict (t.chartMap k)) :=
  isOpenMap_restrict_of_isCompact (t.isCompact_Kv k) (t.isOpen_Vv k) (t.Vv_subset_Kv k)
    (t.continuousOn_chartMap k) (t.injOn_chartMap k)
    (by rw [t.chartMap_image_Vv]; exact t.isOpen_U k)
    (fun r hK hV hU => by
      rw [t.chartMap_image_Vv] at hU
      exact hV ((t.chartMap_mem_U_of_mem_Kv hK).1 hU))

/-- **The inverse side chart** `HS² ⇀ DSDouble`, an open partial homeomorphism with source `V_k`
and target `U_k` (`isOpenMap_restrict_of_isCompact`, through `K_k`). -/
def chartPH (k : Fin 3) : OpenPartialHomeomorph (HS 2) t.DSDouble :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((t.injOn_chartMap k).toPartialEquiv _ _)
    ((t.continuousOn_chartMap k).mono (t.Vv_subset_Kv k)) (t.isOpenMap_chartMap k)
    (t.isOpen_Vv k)

theorem chartPH_source (k : Fin 3) : (t.chartPH k).source = t.Vv k := rfl

theorem chartPH_target (k : Fin 3) : (t.chartPH k).target = t.U k := by
  show t.chartMap k '' t.Vv k = _
  exact t.chartMap_image_Vv k

theorem chartPH_apply (k : Fin 3) (r : HS 2) : t.chartPH k r = t.chartMap k r := rfl

/-- **The side chart `k`** of the double, `DSDouble ⇀ HS²`, with source `U_k`. -/
def devK (k : Fin 3) : OpenPartialHomeomorph t.DSDouble (HS 2) := (t.chartPH k).symm

theorem devK_source (k : Fin 3) : (t.devK k).source = t.U k := t.chartPH_target k

/-- **The side chart in formulas**: on `U_k`, the ray of `fold y` on the upper copy and of
`σ_k (fold y)` on the lower copy. -/
theorem devK_apply {k : Fin 3} {y : t.DSDouble} (hy : y ∈ t.U k) : t.devK k y = t.devRay k y := by
  obtain ⟨hV, he⟩ := t.devRay_spec hy
  show (t.chartPH k).symm y = _
  conv_lhs => rw [← he]
  exact (t.chartPH k).left_inv hV

end SideCharts

/-! ## 4. The chart values and the chart changes -/

section Changes

variable (t : DSTriangle)

/-- **Every chart value is in `dS²`**: `T ∖ {0} ⊂ dS²` and `σ_k` keeps `Q`. -/
theorem devRay_mem_deSitter (k : Fin 3) (y : t.DSDouble) :
    t.devRay k y ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ (t.devRay k y : 𝕄)
  have hQ : 0 < Causal.Flat.minkQ (if 0 ≤ t.height y then t.foldV y else t.σ k (t.foldV y)) := by
    have h := t.minkQ_pos_of_mem_T (t.foldV_mem_T y) (t.foldV_ne_zero y)
    split_ifs
    · exact h
    · rw [σ, minkQ_minkRefl]; exact h
  rw [coe_devRay, Causal.Flat.minkQ_smul]
  have := norm_pos_iff.2 (t.devVec_ne_zero k y)
  positivity

/-- The normalised action on a ray is the ray of the image. -/
theorem linRaySmul_ray (A : 𝕄 ≃ₗ[ℝ] 𝕄) {v : 𝕄} (hv : v ≠ 0) :
    linRaySmul A (ray v) = ray (A v) := by
  have hAv : A v ≠ 0 := (LinearEquiv.map_ne_zero_iff A).2 hv
  rw [linRaySmul_eq_iff]
  refine ⟨‖v‖⁻¹ * ‖A v‖, mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) (norm_pos_iff.2 hAv), ?_⟩
  rw [coe_ray hv, coe_ray hAv, map_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_pos_iff.2 hAv).ne', mul_one]

/-- **The chart change on the lower copy**, `σ_l σ_k ∈ SO₀(1,2)`. -/
def chg (k l : Fin 3) : Causal.Flat.lorentz 2 :=
  ⟨t.σ l * t.σ k, minkRefl_mul_mem_lorentz _ _⟩

/-- **The chart change on the upper copy is `1`.** -/
theorem devK_eq_of_height_nonneg {k l : Fin 3} {y : t.DSDouble} (hk : y ∈ t.U k)
    (hl : y ∈ t.U l) (h : 0 ≤ t.height y) : t.devK l y = t.devK k y := by
  rw [t.devK_apply hk, t.devK_apply hl, devRay, devRay, if_pos h, if_pos h]

/-- **The chart change on the lower copy is `σ_l σ_k`.** -/
theorem devK_eq_of_height_neg {k l : Fin 3} {y : t.DSDouble} (hk : y ∈ t.U k)
    (hl : y ∈ t.U l) (h : t.height y < 0) : t.devK l y = t.chg k l • t.devK k y := by
  rw [t.devK_apply hk, t.devK_apply hl, devRay, devRay, if_neg (not_le.2 h),
    if_neg (not_le.2 h), hs_smul_def,
    linRaySmul_ray _ ((LinearEquiv.map_ne_zero_iff _).2 (t.foldV_ne_zero y))]
  show _ = ray ((t.σ l * t.σ k) (t.σ k (t.foldV y)))
  rw [LinearEquiv.mul_apply, t.σ_σ]

/-- On the overlap of two distinct side charts, the point is off the circle `s = 0`. -/
theorem height_ne_zero_of_mem_U {k l : Fin 3} (hkl : k ≠ l) {y : t.DSDouble} (hk : y ∈ t.U k)
    (hl : y ∈ t.U l) : t.height y ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := t.exists_side_of_height_eq_zero h
  exact hkl ((t.eq_of_mem_U hk hj).symm.trans (t.eq_of_mem_U hl hj))

/-- **Two side charts differ, near every point of their overlap, by one element of
`SO₀(1,2)`**: `1` on the upper copy, `σ_l σ_k` on the lower copy. -/
theorem exists_chartChange (k l : Fin 3) {y : t.DSDouble} (hy : y ∈ t.U k ∩ t.U l) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, t.devK l z = g • t.devK k z := by
  by_cases hkl : k = l
  · subst hkl
    exact ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  have hO : ∀ᶠ z in 𝓝 y, z ∈ t.U k ∩ t.U l :=
    ((t.isOpen_U k).inter (t.isOpen_U l)).mem_nhds hy
  rcases lt_or_gt_of_ne (t.height_ne_zero_of_mem_U hkl hy.1 hy.2) with h | h
  · refine ⟨t.chg k l, ?_⟩
    filter_upwards [hO, (isOpen_lt t.continuous_height continuous_const).mem_nhds h]
      with z hz hz'
    exact t.devK_eq_of_height_neg hz.1 hz.2 hz'
  · refine ⟨1, ?_⟩
    filter_upwards [hO, (isOpen_lt continuous_const t.continuous_height).mem_nhds h]
      with z hz hz'
    rw [one_smul]
    exact t.devK_eq_of_height_nonneg hz.1 hz.2 (le_of_lt hz')

end Changes

/-! ## 5. The singular HS-structure of the double -/

section Structure

variable (t : DSTriangle)

theorem support_devK : support (range t.devK) = (range t.vertex)ᶜ := by
  ext y
  rw [mem_support, mem_compl_iff, ← t.exists_mem_U_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hy⟩
    exact ⟨k, by rw [← t.devK_source]; exact hy⟩
  · rintro ⟨k, hk⟩
    exact ⟨t.devK k, ⟨k, rfl⟩, by rw [t.devK_source]; exact hk⟩

/-- **The double of a de Sitter triangle as a singular HS-structure** on `𝕊²`
(`GX.SingularHSStructure`): the singular set is the three vertices, the atlas the three side
charts `devK k`, whose changes are `1` on the upper copy and `σ_l σ_k` on the lower one. -/
def dsDoubleStructure : SingularHSStructure t.DSDouble where
  sing := range t.vertex
  atlas := range t.devK
  compatible := by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact symm_trans_mem_gxGroupoid fun y hy =>
      t.exists_chartChange k l (by rwa [t.devK_source, t.devK_source] at hy)
  support_eq := t.support_devK

theorem dsDoubleStructure_sing : t.dsDoubleStructure.sing = range t.vertex := rfl

theorem dsDoubleStructure_atlas : t.dsDoubleStructure.atlas = range t.devK := rfl

/-- **Exactly three singular points.** -/
theorem ncard_dsDoubleStructure_sing : t.dsDoubleStructure.sing.ncard = 3 := by
  rw [dsDoubleStructure_sing, ← image_univ, ncard_image_of_injective _ t.vertex_injective,
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Every chart value is in `dS²`**, so the regular de Sitter part is the whole regular
part. -/
theorem dsDoubleStructure_chart_mem_deSitter {e : OpenPartialHomeomorph t.DSDouble (HS 2)}
    (he : e ∈ t.dsDoubleStructure.atlas) {y : t.DSDouble} (hy : y ∈ e.source) :
    e y ∈ HS.piece 2 .deSitter := by
  obtain ⟨k, rfl⟩ := he
  rw [t.devK_source] at hy
  rw [t.devK_apply hy]
  exact t.devRay_mem_deSitter k y

theorem dsDoubleStructure_regDeSitter :
    t.dsDoubleStructure.regDeSitter = (range t.vertex)ᶜ := by
  ext y
  constructor
  · rintro ⟨e, he, hy, -⟩
    have : y ∈ support t.dsDoubleStructure.atlas := mem_support.2 ⟨e, he, hy⟩
    rwa [t.dsDoubleStructure.support_eq] at this
  · intro hy
    obtain ⟨e, he, hye⟩ := t.dsDoubleStructure.exists_chart hy
    exact ⟨e, he, hye, t.dsDoubleStructure_chart_mem_deSitter he hye⟩

/-- **On the upper copy the side chart is the fold.** -/
theorem devK_eq_fold {k : Fin 3} {y : t.DSDouble} (hy : y ∈ t.U k) (h : 0 ≤ t.height y) :
    t.devK k y = t.fold y := by
  rw [t.devK_apply hy, devRay, if_pos h]; rfl

/-- **The assembly**: the double of a de Sitter triangle with time-like sides is a compact
Hausdorff space homeomorphic to `𝕊²`, carrying a singular HS-structure whose singular set is
three distinct points over the vertices, every chart of which takes values in `dS²`. -/
theorem exists_dsDoubleStructure :
    Nonempty (t.DSDouble ≃ₜ Sph2) ∧ CompactSpace t.DSDouble ∧ T2Space t.DSDouble ∧
      ∃ A : SingularHSStructure t.DSDouble,
        A.sing = range t.vertex ∧ A.sing.ncard = 3 ∧ (∀ i, t.fold (t.vertex i) = t.vRay i) ∧
          A.regDeSitter = A.singᶜ ∧
          ∀ e ∈ A.atlas, ∀ y ∈ e.source, e y ∈ HS.piece 2 .deSitter :=
  ⟨⟨t.homeoSph2⟩, inferInstance, inferInstance, t.dsDoubleStructure, rfl,
    t.ncard_dsDoubleStructure_sing, t.fold_vertex, t.dsDoubleStructure_regDeSitter,
    fun _ he _ hy => t.dsDoubleStructure_chart_mem_deSitter he hy⟩

end Structure

end DSTriangle

/-! ## 6. The instance: the double of the kite triangle `dsKite` -/

/-- **The double of the kite triangle** `(p, q, q′)` of N52 § 1, a singular HS-structure on
`𝕊²`. -/
def dsKiteDouble : SingularHSStructure dsKite.DSDouble := dsKite.dsDoubleStructure

/-- **The instance** (N52 § 1): the double of `dsKite` is a singular HS-structure on `𝕊²` with
exactly three singular points, over `p` (whose ray is `isoBasePt`), `q` and `q′`, and its regular
part is de Sitter. -/
theorem dsKiteDouble_spec :
    dsKiteDouble.sing = range dsKite.vertex ∧ dsKiteDouble.sing.ncard = 3 ∧
      dsKite.fold (dsKite.vertex 0) = SingularHSStructure.isoBasePt ∧
      dsKiteDouble.regDeSitter = dsKiteDouble.singᶜ :=
  ⟨rfl, dsKite.ncard_dsDoubleStructure_sing, by rw [dsKite.fold_vertex, dsKite_vRay_zero],
    dsKite.dsDoubleStructure_regDeSitter⟩

end GX
