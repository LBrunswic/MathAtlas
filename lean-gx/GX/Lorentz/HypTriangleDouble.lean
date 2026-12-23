import GX.Lorentz.HypTriangle
import GX.Lorentz.FuchsianParticle
import GX.Lorentz.HypConeBall
import GX.Spherical.TroyanovTriangle

/-!
# BBS § 7.1, the double of a hyperbolic triangle: a hyperbolic cone structure of record on `𝕊²` with three cone points of angles `2α_i`, and its spacetime `M` with three massive particles

Target `T-bbs-hyp-triangle-double` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N49 § 1, N45 § 7; DEC-213, DEC-214, DEC-288, DEC-290). **No label is
marked here.** This is research toward `bbsrem:easy_construct_singular_hyperbolic`
(`colI_v1.tex` l.2231–2233), whose first sentence it builds in the hyperbolic cone surfaces of
record, and the first closed instance of § 7 (`GX.Lorentz.FuchsianSpacetime` SCOPE: « A closed cone
surface instance is not built »). **0 `sorry`**, standard axioms only.

> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (`colI_v1.tex` l.2232–2233)

## Main declarations

* **The double as a space**: `GX.HypTriangle.HypDouble t` is the round sphere `𝕊² = GX.Sph2`
  (`GX.HypTriangle.homeoSph2`; compact, Hausdorff, connected); a point `(s, w)` lies over
  `GX.HypTriangle.fold (s, w) = hypPt (e_K⁻¹ w) ∈ T`, on the upper copy for `s ≥ 0` and the lower one
  for `s ≤ 0` (the Klein triangle `K` is the closed disc through `GX.HypTriangle.eK`, kb 0015).
* **Polar coordinates of `ℍ²`**: `GX.HypTriangle.ex v` (`hypPlaneEmb ∘ polarHomeo⁻¹` of
  `HypPlaneCone (2π)`), rotations `GX.HypTriangle.minkSpaceRot_ex`, the reflection
  `GX.HypTriangle.refl_ex`, onto `ℍ²₊` (`GX.HypTriangle.exists_ex_eq`).
* **The cone charts** `GX.HypTriangle.Φ i : HypPlaneCone (2α_i) ⇀ HypDouble` (the polar
  homeomorphism, then the folded polar chart `GX.HypTriangle.chartPH i` at `v_i`, an open embedding
  by `GX.isOpenMap_restrict_of_isCompact`), apex to `GX.HypTriangle.vertex i`.
* **The comparison lemma** `GX.HypTriangle.compare_cone` / `GX.HypTriangle.compare`: a sector chart
  of a cone chart is, near each point, `g ∘ devK k` with `g ∈ SO₀(1,2)` and `devK k` the fold on the
  upper copy and `σ_k ∘ fold` on the lower one (the chart changes across the sides are
  `R_i σ_{i+2} R_i⁻¹ = ρ`, `σ_{i+1} σ_{i+2} = R_i rot(2α_i) R_i⁻¹`: `GX.HypTriangle.W_up`, `W_down`,
  `W_across`); hence `GX.HypTriangle.exists_smul_eq` (two atlas charts differ by one element of
  `G_n`, through `GX.hypGnOfLorentz`).
* **The structure of record** `GX.HypTriangle.coneStructure t : HypConeStructure (HypDouble t)`:
  `sing = range vertex` (`GX.HypTriangle.coneStructure_sing`, three distinct points,
  `GX.HypTriangle.vertex_injective`), the cone chart `Φ_i⁻¹` of angle `2α_i` at `v_i`
  (`GX.HypTriangle.isConePoint_vertex`), and no other angle (`GX.HypTriangle.coneAngle_vertex`), every
  atlas chart in the upper sheet (DEC-290's field `upper`).
* **The spacetime** `M(D(t))`: a singular AdS spacetime (`GX.HypTriangle.isSingularAdSSpacetime_fuchsK`),
  a particle structure (`GX.HypTriangle.fuchsK_isParticleStructure`), massive
  (`GX.HypTriangle.fuchsK_isMassiveParticleStructure`), singular along the three lines
  `ℝ × {v_i}` (`GX.HypTriangle.fuchsK_sing`) of cone angles `2α_i`
  (`GX.HypTriangle.fuchsK_coneAngle_vertex`).
* **The assembly** `GX.exists_hypConeStructure_double` (every `α_i > 0` with `Σ α_i < π`) and the
  instance `GX.exists_hypConeStructure_double_pi_div_four` (`α = (π/4, π/4, π/4)`: three cone
  points of angle `π/2`).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « a hyperbolic triangle » (l.2233) | ✓ `GX.HypTriangle` (DEC-213 definitional choice of T-bbs-hyp-triangle): every `α_i > 0` with `Σ α_i < π` (`GX.exists_hypTriangle_iff`) |
| « singular hyperbolic sphere » (l.2232) | ✓ read as a `GX.HypConeStructure` (DEC-288, DEC-290) on a compact Hausdorff space homeomorphic to `𝕊²`, singular exactly at the cone points |
| « the double » | ✓ two copies of `T` glued along `∂T` by the identity: `𝕊²` as the double of the closed disc, no quotient |
| cone points of angle `2α_i` (the target) | ✓ cone charts onto `HypPlaneCone (2α_i)`, and the angle is unique |
| `M(D(t))` (the target) | ✓ singular AdS spacetime, particle structure, massive, three particles |

## SCOPE (disclosed)

* **(a) The metric is elsewhere.** This file uses only the topology of `HypDouble` (that of `𝕊²`).
  The distance of the double, complete, proper and geodesic, is `GX.HypTriangle.instMetricSpaceHypDouble`
  (`GX.Lorentz.HypTriangleDoubleMetric`, topology of record unchanged); `IsConeMetric`, hence the
  Cauchy class of `M(D(t))` through `GX.Lorentz.FuchsianSpacetime` and the `M(S)` forms of
  `bbsrem:itemize_spacelike_slice_through` in `GX.Lorentz.CylindricalEvery`, is
  T-bbs-hyp-double-cone-metric.
* **(b) The row is not marked here** but in `GX.Lorentz.ThierryWhiteBlack` (DEC-294), which has its
  second sentence (l.2233–2253, the interaction of a white hole with a black hole); « Big Bang or Big
  Crunch » is read on HS-surfaces in `GX.Lorentz.ThierryRealised` and `GX.Lorentz.ThierryCrunch`.
* **(c) `𝕊²`** is the library's round sphere `GX.Sph2` (the unit sphere of `ℝ ⊕ ℂ`), as for the
  spherical double `GX.SphTriangle.TriDouble`.
* **(d) The atlas** is every sector chart of every cone chart, so the regular points are charted
  only through the cone charts at the vertices (the three domains `U_i = {⟨n_i, fold⟩ > 0}` cover
  the double).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypTriangle`, `GX.Lorentz.FuchsianParticle`,
`GX.Lorentz.HypConeBall`, `GX.Spherical.TroyanovTriangle` (the generic fold `GX.polarFold`, the open
embedding lemma `GX.isOpenMap_restrict_of_isCompact`, `GX.SphTriangle.sheet`) (DEC-33).
-/

noncomputable section

open Set Filter Topology Function Real

namespace GX

namespace HypTriangle

/-! ## 1. Polar coordinates of `ℍ²` -/

section Polar

open Causal.Flat

/-- **The point of `ℍ²₊ ⊂ ℝ^{1,2}` with polar coordinates `v ∈ ℂ`** about `e_t = (1, 0, 0)`: the
hyperbolic distance `‖v‖` in the direction `arg v` (`hypPlaneEmb` of the polar homeomorphism of
`HypPlaneCone (2π)`, read in `ℝ^{1,2}`). -/
def ex (v : ℂ) : Causal.Minkowski 2 :=
  ((hypPlaneEmb (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π)) : KAmb 2).1,
    (hypPlaneEmb (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π)) : KAmb 2).2.2)

theorem continuous_ex : Continuous ex := by
  have h : Continuous fun v : ℂ =>
      (hypPlaneEmb (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π)) : KAmb 2) :=
    continuous_subtype_val.comp (continuous_hypPlaneEmb.comp HypPlaneCone.polarHomeo.symm.continuous)
  exact (continuous_fst.comp h).prodMk (continuous_snd.comp (continuous_snd.comp h))

theorem snEmb_ex (v : ℂ) :
    snEmb (ex v) = (hypPlaneEmb (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π)) : KAmb 2) := by
  have h := (mem_hypSnSet_iff.1
    (hypPlaneEmb (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π))).2).1
  simp only [snEmb, ex]
  rw [← h]

/-- The polar homeomorphism of `HypPlaneCone (2π)`, inverted: `v ↦ (‖v‖, arg v)`. -/
theorem polarHomeo_symm_two_pi (v : ℂ) :
    (HypPlaneCone.polarHomeo.symm v : HypPlaneCone (2 * π)) =
      HypPlaneCone.mk ⟨‖v‖, ((Complex.arg v : ℝ) : AddCircle (2 * π)), norm_nonneg v⟩ := by
  apply HypPlaneCone.polarHomeo.injective
  rw [Homeomorph.apply_symm_apply]
  by_cases hv : v = 0
  · subst hv
    rw [HypPlaneCone.mk_eq_apex (by simp), HypPlaneCone.polarHomeo_apex]
  · rw [HypPlaneCone.polarHomeo_apply, HypPlaneCone.polarMap_mk (norm_pos_iff.2 hv),
      AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : 2 * π / (2 * π) * Complex.arg v = Complex.arg v := by field_simp
    simp only [this]
    exact (Complex.norm_mul_exp_arg_mul_I v).symm

/-- `ex` in coordinates. -/
theorem ex_eq (v : ℂ) :
    ex v = mink3 (cosh ‖v‖) (sinh ‖v‖ * Real.cos (Complex.arg v))
      (sinh ‖v‖ * Real.sin (Complex.arg v)) := by
  have e := snEmb_ex v
  rw [polarHomeo_symm_two_pi, hypPlaneEmb_mk] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg (fun p : KAmb 2 => p.2.2) e
  simp only [snEmb, hypPlanePt] at e1 e2
  apply mink3_ext
  · rw [e1]; rfl
  · rw [e2]
    simp [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.orthonormalBasisOneI_repr_apply,
      Complex.exp_ofReal_mul_I_re]
  · rw [e2]
    simp [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.orthonormalBasisOneI_repr_apply,
      Complex.exp_ofReal_mul_I_im]

theorem ex_fst (v : ℂ) : (ex v).1 = cosh ‖v‖ := by rw [ex_eq]; rfl

theorem norm_mul_ex_re (v : ℂ) : ‖v‖ * (ex v).2 0 = sinh ‖v‖ * v.re := by
  rw [ex_eq, mink3_snd_zero, ← Complex.norm_mul_cos_arg]; ring

theorem norm_mul_ex_im (v : ℂ) : ‖v‖ * (ex v).2 1 = sinh ‖v‖ * v.im := by
  rw [ex_eq, mink3_snd_one, ← Complex.norm_mul_sin_arg]; ring

@[simp] theorem ex_zero : ex 0 = mink3 1 0 0 := by
  rw [ex_eq]; simp

theorem minkQ_ex (v : ℂ) : Causal.Flat.minkQ (ex v) = -1 := by
  rw [ex_eq, minkQ_coords]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  have := cosh_sq ‖v‖
  have hc := Real.sin_sq_add_cos_sq (Complex.arg v)
  linear_combination (-1 : ℝ) * this + sinh ‖v‖ ^ 2 * hc

theorem ex_fst_pos (v : ℂ) : 0 < (ex v).1 := by rw [ex_fst]; exact cosh_pos _

theorem ex_isFutureTimelike (v : ℂ) : IsFutureTimelike (ex v) :=
  ⟨ex_fst_pos v, by rw [minkQ_ex]; norm_num⟩

/-- Two points with the same `‖v‖ ≠ 0` and the same coordinates are equal. -/
theorem ex_ext_of_norm {v w : ℂ} (hn : ‖v‖ = ‖w‖) (h1 : sinh ‖v‖ * v.re = sinh ‖w‖ * w.re)
    (h2 : sinh ‖v‖ * v.im = sinh ‖w‖ * w.im) : ex v = ex w := by
  by_cases hv : v = 0
  · have hw : w = 0 := norm_eq_zero.1 (by rw [← hn, hv, norm_zero])
    rw [hv, hw]
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  apply mink3_ext
  · rw [ex_fst, ex_fst, hn]
  · apply mul_left_cancel₀ hp.ne'
    rw [norm_mul_ex_re, h1, hn, ← norm_mul_ex_re]
  · apply mul_left_cancel₀ hp.ne'
    rw [norm_mul_ex_im, h2, hn, ← norm_mul_ex_im]

/-- **Rotations act on polar coordinates by multiplication.** -/
theorem minkSpaceRot_ex (c : ℝ) (v : ℂ) :
    minkSpaceRot (Circle.exp c) (ex v) = ex (Complex.exp (c * Complex.I) * v) := by
  have hn : ‖Complex.exp (c * Complex.I) * v‖ = ‖v‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  by_cases hv : v = 0
  · subst hv
    rw [mul_zero, ex_zero, minkSpaceRot_mink3]; simp
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [minkSpaceRot_mink3, Circle.coe_exp]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  apply mink3_ext
  · simp only [mink3_fst, ex_fst, hn]
  · apply mul_left_cancel₀ hp.ne'
    rw [mink3_snd_zero, ← hn, norm_mul_ex_re, hn]
    have h1 := norm_mul_ex_re v
    have h2 := norm_mul_ex_im v
    simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.cos c * h1 - Real.sin c * h2
  · apply mul_left_cancel₀ hp.ne'
    rw [mink3_snd_one, ← hn, norm_mul_ex_im, hn]
    have h1 := norm_mul_ex_re v
    have h2 := norm_mul_ex_im v
    simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin c * h1 + Real.cos c * h2

/-- **The reflection `y ↦ −y` acts on polar coordinates by conjugation.** -/
theorem refl_ex (v : ℂ) :
    mink3 (ex v).1 ((ex v).2 0) (-(ex v).2 1) = ex ((starRingEnd ℂ) v) := by
  have hn : ‖(starRingEnd ℂ) v‖ = ‖v‖ := Complex.norm_conj v
  by_cases hv : v = 0
  · subst hv; simp
  have hp : 0 < ‖v‖ := norm_pos_iff.2 hv
  apply mink3_ext
  · simp only [mink3_fst, ex_fst, hn]
  · apply mul_left_cancel₀ hp.ne'
    rw [mink3_snd_zero, norm_mul_ex_re, ← hn, norm_mul_ex_re, hn, Complex.conj_re]
  · apply mul_left_cancel₀ hp.ne'
    rw [mink3_snd_one, mul_neg, norm_mul_ex_im, ← hn, norm_mul_ex_im, hn, Complex.conj_im]; ring

theorem ex_injective : Injective ex := by
  intro v w h
  have h' := congrArg snEmb h
  rw [snEmb_ex, snEmb_ex] at h'
  exact HypPlaneCone.polarHomeo.symm.injective (hypPlaneEmb_injective (Subtype.ext h'))

/-- **Every point of `ℍ²₊` has polar coordinates.** -/
theorem exists_ex_eq {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (h1 : 0 < z.1) :
    ∃ v : ℂ, ex v = z := by
  refine ⟨HypPlaneCone.polarHomeo (hypPlaneInv (hypSnPt z hz)), ?_⟩
  have e := hypPlaneEmb_hypPlaneInv (hypSnPt_mem_hypUpper hz h1)
  simp only [ex, Homeomorph.symm_apply_apply, e]
  rfl

end Polar

/-! ## 2. The Klein coordinate and the interior of `K` -/

section Klein

open Causal.Flat

variable (t : HypTriangle)

/-- The Klein coordinate `(x/t, y/t)` of a point of `ℝ^{1,2}`. -/
def kleinOf (z : Causal.Minkowski 2) : ℂ := ⟨z.2 0 / z.1, z.2 1 / z.1⟩

theorem kleinPt_kleinOf {z : Causal.Minkowski 2} (h1 : z.1 ≠ 0) :
    kleinPt (kleinOf z) = z.1⁻¹ • z := by
  apply mink3_ext
  · simp [kleinPt, h1]
  · simp [kleinPt, kleinOf, div_eq_inv_mul]
  · simp [kleinPt, kleinOf, div_eq_inv_mul]

theorem minkB_eq_kleinOf (w : Causal.Minkowski 2) {z : Causal.Minkowski 2} (h1 : 0 < z.1) :
    minkB w z = z.1 * minkB w (kleinPt (kleinOf z)) := by
  rw [kleinPt_kleinOf h1.ne', minkB_smul_right, ← mul_assoc, mul_inv_cancel₀ h1.ne', one_mul]

theorem hypPt_kleinOf {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1) (h1 : 0 < z.1) :
    hypPt (kleinOf z) = z := by
  have hQ := hz
  rw [minkQ_coords] at hQ
  have hn : ‖kleinOf z‖ ^ 2 = 1 - (z.1⁻¹) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [kleinOf]
    field_simp
    linarith
  have hs : √(1 - ‖kleinOf z‖ ^ 2) = z.1⁻¹ := by
    rw [hn, sub_sub_cancel, Real.sqrt_sq (inv_pos.2 h1).le]
  rw [hypPt, hs, kleinPt_kleinOf h1.ne', inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

theorem kleinOf_hypPt {k : ℂ} (hk : ‖k‖ < 1) : kleinOf (hypPt k) = k := by
  have h1 : 0 < 1 - ‖k‖ ^ 2 := by nlinarith [norm_nonneg k]
  have hr0 : 0 < √(1 - ‖k‖ ^ 2) := Real.sqrt_pos.2 h1
  apply Complex.ext
  · simp only [kleinOf, hypPt, kleinPt, Prod.smul_fst, Prod.smul_snd, mink3_fst, PiLp.smul_apply,
      mink3_snd_zero, smul_eq_mul, mul_one]
    field_simp
  · simp only [kleinOf, hypPt, kleinPt, Prod.smul_fst, Prod.smul_snd, mink3_fst, PiLp.smul_apply,
      mink3_snd_one, smul_eq_mul, mul_one]
    field_simp

theorem hypPt_fst_pos {k : ℂ} (hk : ‖k‖ < 1) : 0 < (hypPt k).1 := by
  have h1 : 0 < 1 - ‖k‖ ^ 2 := by nlinarith [norm_nonneg k]
  simp only [hypPt, Prod.smul_fst, kleinPt, mink3_fst, smul_eq_mul, mul_one]
  exact inv_pos.2 (Real.sqrt_pos.2 h1)

theorem minkQ_hypPt {k : ℂ} (hk : ‖k‖ < 1) : Causal.Flat.minkQ (hypPt k) = -1 := by
  have h1 : 0 < 1 - ‖k‖ ^ 2 := by nlinarith [norm_nonneg k]
  have hr2 : √(1 - ‖k‖ ^ 2) ^ 2 = 1 - ‖k‖ ^ 2 := Real.sq_sqrt h1.le
  rw [hypPt, minkQ_smul, minkQ_kleinPt, inv_pow, hr2]
  field_simp
  ring

theorem continuousOn_kleinOf : ContinuousOn kleinOf {z | z.1 ≠ 0} := by
  have e : kleinOf = fun z : Causal.Minkowski 2 =>
      Complex.equivRealProdCLM.symm (z.2 0 / z.1, z.2 1 / z.1) :=
    funext fun z => Complex.ext (by simp [kleinOf]) (by simp [kleinOf])
  rw [e]
  refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ?_
  refine ContinuousOn.prodMk ?_ ?_
  · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_snd).continuousOn.div
      continuous_fst.continuousOn fun z hz => hz
  · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_snd).continuousOn.div
      continuous_fst.continuousOn fun z hz => hz

/-- **The open triangle**: `interior K = {k | ⟨n_i, (1, k)⟩ > 0 ∀ i}`. -/
theorem mem_interior_K_iff_pos (v : ℂ) :
    v ∈ interior t.K ↔ ∀ k, 0 < minkB (t.n k) (kleinPt v) := by
  constructor
  · intro hv k
    by_contra hk
    push Not at hk
    have hvK : v ∈ t.K := interior_subset hv
    have h0 : minkB (t.n k) (kleinPt v) = 0 := le_antisymm hk (hvK k)
    set g : ℂ := ⟨(t.n k).2 0, (t.n k).2 1⟩
    have hg : 0 < ‖g‖ := by
      rw [norm_pos_iff]
      intro hg0
      have e1 : (t.n k).2 0 = 0 := by have := congrArg Complex.re hg0; simpa [g] using this
      have e2 : (t.n k).2 1 = 0 := by have := congrArg Complex.im hg0; simpa [g] using this
      have hu := t.unit k
      rw [minkQ_coords, e1, e2] at hu
      nlinarith [sq_nonneg (t.n k).1]
    have ht : Tendsto (fun δ : ℝ => v + (-(δ : ℂ)) * g) (𝓝[>] 0) (𝓝 v) := by
      have : Continuous fun δ : ℝ => v + (-(δ : ℂ)) * g := by fun_prop
      have h := this.tendsto 0
      simp only [Complex.ofReal_zero, neg_zero, zero_mul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨δ, h1, h2⟩ := ((ht.eventually (isOpen_interior.mem_nhds hv)).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    have hK := interior_subset h1 k
    rw [minkB_kleinPt] at hK h0
    have hδ : (0 : ℝ) < δ := h2
    have hgn : ‖g‖ ^ 2 = (t.n k).2 0 ^ 2 + (t.n k).2 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [g]; ring
    have hre : (v + (-(δ : ℂ)) * g).re = v.re - δ * (t.n k).2 0 := by simp [g]; ring
    have him : (v + (-(δ : ℂ)) * g).im = v.im - δ * (t.n k).2 1 := by simp [g]; ring
    rw [hre, him] at hK
    have : 0 < δ * ‖g‖ ^ 2 := by positivity
    nlinarith
  · intro hv
    set U : Set ℂ := ⋂ k, {w : ℂ | 0 < minkB (t.n k) (kleinPt w)}
    have hUo : IsOpen U :=
      isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (t.continuous_minkB_kleinPt k)
    have hUK : U ⊆ t.K := fun w hw k => (mem_iInter.1 hw k).le
    exact interior_maximal hUK hUo (mem_iInter.2 hv)

theorem mem_interior_K_iff (v : ℂ) : v ∈ interior t.K ↔ ‖t.eK v‖ < 1 := by
  rw [← mem_ball_zero_iff, ← t.eK_spec.1, t.eK.injective.mem_set_image]

/-- The disc coordinate of a point of `ℍ²₊`. -/
def wK (z : Causal.Minkowski 2) : ℂ := t.eK (kleinOf z)

theorem continuousOn_wK : ContinuousOn t.wK {z | z.1 ≠ 0} :=
  t.eK.continuous.comp_continuousOn continuousOn_kleinOf

theorem kleinOf_mem_K {z : Causal.Minkowski 2} (hz : z ∈ t.T) : kleinOf z ∈ t.K := fun k => by
  have h := hz.2.2 k
  rw [minkB_eq_kleinOf _ hz.2.1] at h
  exact (mul_nonneg_iff_of_pos_left hz.2.1).1 h

theorem norm_wK_le {z : Causal.Minkowski 2} (hz : z ∈ t.T) : ‖t.wK z‖ ≤ 1 := by
  have : t.wK z ∈ t.eK '' t.K := ⟨_, t.kleinOf_mem_K hz, rfl⟩
  rw [t.eK_image_K, mem_closedBall_zero_iff] at this
  exact this

/-- **Interior points have disc coordinate in the open disc, and conversely.** -/
theorem norm_wK_lt_iff {z : Causal.Minkowski 2} (h1 : 0 < z.1) :
    ‖t.wK z‖ < 1 ↔ ∀ k, 0 < minkB (t.n k) z := by
  rw [wK, ← t.mem_interior_K_iff, t.mem_interior_K_iff_pos]
  refine forall_congr' fun k => ?_
  rw [minkB_eq_kleinOf _ h1]
  exact (mul_pos_iff_of_pos_left h1).symm

theorem one_le_norm_wK {z : Causal.Minkowski 2} (h1 : 0 < z.1) {k : Fin 3}
    (hk : minkB (t.n k) z ≤ 0) : 1 ≤ ‖t.wK z‖ := by
  by_contra hlt
  rw [not_le, t.norm_wK_lt_iff h1] at hlt
  exact absurd (hlt k) (not_lt.2 hk)

theorem norm_wK_eq_one_iff {z : Causal.Minkowski 2} (hz : z ∈ t.T) :
    ‖t.wK z‖ = 1 ↔ ∃ k, minkB (t.n k) z = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have := (t.norm_wK_lt_iff hz.2.1).2 fun k => lt_of_le_of_ne (hz.2.2 k) (hne k).symm
    linarith
  · rintro ⟨k, hk⟩
    exact le_antisymm (t.norm_wK_le hz) (t.one_le_norm_wK hz.2.1 hk.le)

/-- **No point of `T` lies on all three sides**: `⟨n_k, z⟩ > 0` for some `k` (else `z = 0`,
`eq_sum`). -/
theorem exists_minkB_pos {z : Causal.Minkowski 2} (hz : z ∈ t.T) : ∃ k, 0 < minkB (t.n k) z := by
  by_contra h
  push Not at h
  have h0 : ∀ k, t.μ z k = 0 := fun k => by
    simp only [μ]
    rw [le_antisymm (h k) (hz.2.2 k), zero_div]
  have hz0 : z = 0 := by rw [t.eq_sum z]; simp [h0]
  have := hz.2.1
  rw [hz0] at this
  exact lt_irrefl _ this

end Klein

/-! ## 3. The double, as a space: the round sphere `𝕊²` -/

section Double

open Causal.Flat

variable (t : HypTriangle)

/-- **The double of the hyperbolic triangle**, as a space: the round sphere `𝕊²` (as for the
spherical double `GX.SphTriangle.TriDouble`). A point `(s, w)` (`s ∈ ℝ`, `|w| ≤ 1`) lies over the
point `hypPt (e_K⁻¹ w)` of the triangle (`HypTriangle.fold`), on the upper copy if `s ≥ 0`, on the
lower copy if `s ≤ 0`: the closed unit disc is the triangle in the Klein model (`e_K`), and `𝕊²`
is the double of the closed disc along its boundary circle `s = 0`. -/
def HypDouble (_t : HypTriangle) : Type := Sph2

instance : TopologicalSpace t.HypDouble := inferInstanceAs (TopologicalSpace Sph2)

instance : T2Space t.HypDouble := inferInstanceAs (T2Space Sph2)

instance : CompactSpace t.HypDouble := inferInstanceAs (CompactSpace Sph2)

instance : ConnectedSpace t.HypDouble := inferInstanceAs (ConnectedSpace Sph2)

instance : LocallyConnectedSpace t.HypDouble := inferInstanceAs (LocallyConnectedSpace Sph2)

instance : SecondCountableTopology t.HypDouble := inferInstanceAs (SecondCountableTopology Sph2)

/-- The underlying point of `𝕊²`. -/
def toSph2 (y : t.HypDouble) : Sph2 := y

/-- A point of `𝕊²` as a point of the double. -/
def ofSph2 (y : Sph2) : t.HypDouble := y

/-- **The double is `𝕊²`.** -/
def homeoSph2 : t.HypDouble ≃ₜ Sph2 := Homeomorph.refl Sph2

theorem continuous_ofSph2 : Continuous t.ofSph2 := continuous_id

/-- The height `s` of a point of the double: `≥ 0` on the upper copy, `≤ 0` on the lower. -/
def height (y : t.HypDouble) : ℝ := ((t.toSph2 y : Sph2) : Euc3).fst

/-- The disc coordinate `w` of a point of the double. -/
def disc (y : t.HypDouble) : ℂ := ((t.toSph2 y : Sph2) : Euc3).snd

theorem height_sq_add (y : t.HypDouble) : t.height y ^ 2 + ‖t.disc y‖ ^ 2 = 1 := by
  rw [height, disc, ← norm_polarSum_sq, norm_raySphere, one_pow]

theorem continuous_height : Continuous t.height :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.fst).comp continuous_subtype_val

theorem continuous_disc : Continuous t.disc :=
  (WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.snd).comp continuous_subtype_val

theorem norm_disc_le (y : t.HypDouble) : ‖t.disc y‖ ≤ 1 := by
  have := t.height_sq_add y
  nlinarith [norm_nonneg (t.disc y), sq_nonneg (t.height y)]

theorem eK_symm_disc_mem_K (y : t.HypDouble) : t.eK.symm (t.disc y) ∈ t.K := by
  have h : t.disc y ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (t.norm_disc_le y)
  rw [← t.eK_image_K] at h
  obtain ⟨v, hv, hve⟩ := h
  rw [← hve, Homeomorph.symm_apply_apply]; exact hv

theorem norm_eK_symm_disc_lt (y : t.HypDouble) : ‖t.eK.symm (t.disc y)‖ < 1 :=
  mem_ball_zero_iff.1 (t.K_subset_ball (t.eK_symm_disc_mem_K y))

/-- **The folding map of the double onto the triangle** `T ⊆ ℍ²₊`. -/
def fold (y : t.HypDouble) : Causal.Minkowski 2 := hypPt (t.eK.symm (t.disc y))

theorem fold_mem_T (y : t.HypDouble) : t.fold y ∈ t.T :=
  (t.hypPt_mem_T_iff (t.norm_eK_symm_disc_lt y)).2 (t.eK_symm_disc_mem_K y)

theorem continuous_fold : Continuous t.fold := by
  have hc : ContinuousOn hypPt (Metric.ball (0 : ℂ) 1) := by
    intro k hk
    have h1 : 0 < 1 - ‖k‖ ^ 2 := by
      have := mem_ball_zero_iff.1 hk; nlinarith [norm_nonneg k]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.smul ?_ continuous_kleinPt.continuousAt
    exact ((Real.continuous_sqrt.comp (continuous_const.sub
      (continuous_norm.pow 2))).continuousAt).inv₀ (Real.sqrt_pos.2 h1).ne'
  exact hc.comp_continuous (t.eK.symm.continuous.comp t.continuous_disc)
    fun y => mem_ball_zero_iff.2 (t.norm_eK_symm_disc_lt y)

theorem wK_fold (y : t.HypDouble) : t.wK (t.fold y) = t.disc y := by
  rw [wK, fold, kleinOf_hypPt (t.norm_eK_symm_disc_lt y), Homeomorph.apply_symm_apply]

/-- A point of the double is determined by its height and its disc coordinate. -/
theorem ext_height_disc {y y' : t.HypDouble} (h1 : t.height y = t.height y')
    (h2 : t.disc y = t.disc y') : y = y' := by
  have : ((t.toSph2 y : Sph2) : Euc3) = ((t.toSph2 y' : Sph2) : Euc3) := by
    have e : ∀ z : t.HypDouble,
        ((t.toSph2 z : Sph2) : Euc3) = WithLp.toLp 2 (t.height z, t.disc z) :=
      fun z => rfl
    rw [e, e, h1, h2]
  exact Subtype.ext this

/-- **On the circle `s = 0` the point lies on a side.** -/
theorem exists_side_of_height_eq_zero {y : t.HypDouble} (hy : t.height y = 0) :
    ∃ k, minkB (t.n k) (t.fold y) = 0 := by
  refine (t.norm_wK_eq_one_iff (t.fold_mem_T y)).1 ?_
  rw [wK_fold]
  have := t.height_sq_add y
  rw [hy] at this
  nlinarith [norm_nonneg (t.disc y)]

end Double

/-! ## 4. The charts of the double at the vertices -/

section VertexCharts

open Causal.Flat

/-- The sign of a linear form in polar coordinates is the sign of the form in `ℂ`. -/
theorem ex_lin_pos_iff (a b : ℝ) (u : ℂ) :
    0 < a * (ex u).2 0 + b * (ex u).2 1 ↔ 0 < a * u.re + b * u.im := by
  by_cases hu : u = 0
  · subst hu; simp
  have hp : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hs : 0 < sinh ‖u‖ := sinh_pos_iff.2 hp
  have e : ‖u‖ * (a * (ex u).2 0 + b * (ex u).2 1) = sinh ‖u‖ * (a * u.re + b * u.im) := by
    linear_combination a * norm_mul_ex_re u + b * norm_mul_ex_im u
  constructor
  · intro h; have := mul_pos hp h; rw [e] at this; exact (mul_pos_iff_of_pos_left hs).1 this
  · intro h; have := mul_pos hs h; rw [← e] at this; exact (mul_pos_iff_of_pos_left hp).1 this

theorem ex_lin_nonneg_iff (a b : ℝ) (u : ℂ) :
    0 ≤ a * (ex u).2 0 + b * (ex u).2 1 ↔ 0 ≤ a * u.re + b * u.im := by
  have h := ex_lin_pos_iff (-a) (-b) u
  constructor
  · intro h1; by_contra h2; push Not at h2
    have := h.2 (by linarith); linarith
  · intro h1; by_contra h2; push Not at h2
    have := h.1 (by linarith); linarith

theorem ex_lin_eq_zero_iff (a b : ℝ) (u : ℂ) :
    a * (ex u).2 0 + b * (ex u).2 1 = 0 ↔ a * u.re + b * u.im = 0 := by
  have h1 := ex_lin_nonneg_iff a b u
  have h2 := ex_lin_nonneg_iff (-a) (-b) u
  constructor
  · intro h
    have := h1.1 (by rw [h]); have := h2.1 (by linarith); linarith
  · intro h
    have := h1.2 (by rw [h]); have := h2.2 (by linarith); linarith

variable (t : HypTriangle)

/-- The pairings with the sides through `v_i`, read in the frame `R_i`. -/
theorem minkB_n_add_two_R (i : Fin 3) (z : Causal.Minkowski 2) :
    minkB (t.n (i + 2)) (t.R i z) = z.2 1 := by
  rw [← t.R_ey, t.minkB_R, minkB_coords]; simp

theorem minkB_n_add_one_R (i : Fin 3) (z : Causal.Minkowski 2) :
    minkB (t.n (i + 1)) (t.R i z) = Real.sin (t.α i) * z.2 0 - Real.cos (t.α i) * z.2 1 := by
  rw [← t.R_side, t.minkB_R, minkB_coords]; simp; ring

theorem minkB_v_R (i : Fin 3) (z : Causal.Minkowski 2) : minkB (t.v i) (t.R i z) = -z.1 := by
  rw [← t.R_et, t.minkB_R, minkB_coords]; simp

theorem R_symm_mem (i : Fin 3) : (t.R i).symm ∈ lorentz 2 := by
  have := (lorentz 2).inv_mem (t.R_mem i)
  exact this

/-- **The point of the triangle with polar coordinates `h` at `v_i`**: `h = r e^{iφ}` goes to the
point at hyperbolic distance `r` from `v_i` in the direction of angle `α_i |φ| / π` from the side
`e_{i+2}`. -/
def xv (i : Fin 3) (h : ℂ) : Causal.Minkowski 2 := t.R i (ex (polarFold (t.α i) h))

theorem continuous_R (i : Fin 3) : Continuous (t.R i) :=
  LinearMap.continuous_of_finiteDimensional (t.R i : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2)

theorem continuous_xv (i : Fin 3) : Continuous (t.xv i) :=
  (t.continuous_R i).comp (continuous_ex.comp continuous_polarFold)

theorem minkQ_xv (i : Fin 3) (h : ℂ) : Causal.Flat.minkQ (t.xv i h) = -1 := by
  rw [xv, lorentz.minkQ_apply (t.R_mem i), minkQ_ex]

theorem xv_fst_pos (i : Fin 3) (h : ℂ) : 0 < (t.xv i h).1 :=
  (lorentz.isFutureTimelike_apply (t.R_mem i) (ex_isFutureTimelike _)).1

theorem xv_zero (i : Fin 3) : t.xv i 0 = t.v i := by
  rw [xv, polarFold_zero, ex_zero, t.R_et]

theorem minkB_xv_add_two_nonneg (i : Fin 3) (h : ℂ) : 0 ≤ minkB (t.n (i + 2)) (t.xv i h) := by
  rw [xv, minkB_n_add_two_R]
  have := (ex_lin_nonneg_iff 0 1 (polarFold (t.α i) h)).2 (by
    have := (polarFold_mem_sector (t.α_pos i) (t.α_lt_pi i) h).1; linarith)
  linarith

theorem minkB_xv_add_one_nonneg (i : Fin 3) (h : ℂ) : 0 ≤ minkB (t.n (i + 1)) (t.xv i h) := by
  rw [xv, minkB_n_add_one_R]
  have := (ex_lin_nonneg_iff (Real.sin (t.α i)) (-Real.cos (t.α i)) (polarFold (t.α i) h)).2 (by
    have := (polarFold_mem_sector (t.α_pos i) (t.α_lt_pi i) h).2; linarith)
  linarith

theorem minkB_xv_pos_of_im_ne_zero (i : Fin 3) {h : ℂ} (hh : h.im ≠ 0) :
    0 < minkB (t.n (i + 1)) (t.xv i h) ∧ 0 < minkB (t.n (i + 2)) (t.xv i h) := by
  have hs := polarFold_mem_sector_strict (t.α_pos i) (t.α_lt_pi i) hh
  rw [xv, minkB_n_add_one_R, minkB_n_add_two_R]
  constructor
  · have := (ex_lin_pos_iff (Real.sin (t.α i)) (-Real.cos (t.α i)) (polarFold (t.α i) h)).2
      (by linarith [hs.2])
    linarith
  · have := (ex_lin_pos_iff 0 1 (polarFold (t.α i) h)).2 (by linarith [hs.1])
    linarith

theorem im_eq_zero_of_minkB_xv (i : Fin 3) {h : ℂ}
    (hb : minkB (t.n (i + 1)) (t.xv i h) = 0 ∨ minkB (t.n (i + 2)) (t.xv i h) = 0) : h.im = 0 := by
  by_contra hh
  have := t.minkB_xv_pos_of_im_ne_zero i hh
  rcases hb with hb | hb <;> linarith [this.1, this.2]

theorem minkB_xv_boundary (i : Fin 3) {h : ℂ} (hh : h.im = 0) :
    minkB (t.n (i + 1)) (t.xv i h) = 0 ∨ minkB (t.n (i + 2)) (t.xv i h) = 0 := by
  rw [xv, minkB_n_add_one_R, minkB_n_add_two_R]
  rcases polarFold_boundary (α := t.α i) hh with h1 | h1
  · right
    have := (ex_lin_eq_zero_iff 0 1 (polarFold (t.α i) h)).2 (by rw [h1]; ring)
    linarith
  · left
    have := (ex_lin_eq_zero_iff (Real.sin (t.α i)) (-Real.cos (t.α i)) (polarFold (t.α i) h)).2
      (by linarith)
    linarith

theorem xv_mem_T_iff (i : Fin 3) (h : ℂ) : t.xv i h ∈ t.T ↔ 0 ≤ minkB (t.n i) (t.xv i h) := by
  refine ⟨fun hx => hx.2.2 i, fun hx => ?_⟩
  rw [t.T_eq]
  refine ⟨t.minkQ_xv i h, fun k => ?_⟩
  rcases SphTriangle.fin3_cases i k with rfl | rfl | rfl
  · exact hx
  · exact t.minkB_xv_add_one_nonneg i h
  · exact t.minkB_xv_add_two_nonneg i h

/-- The domain `V_i ⊆ ℂ` of the chart at `v_i`: the points away from the opposite side. -/
def Vv (i : Fin 3) : Set ℂ := {h | 0 < minkB (t.n i) (t.xv i h)}

/-- Its compact closure `K_i`, the preimage of the triangle. -/
def Kv (i : Fin 3) : Set ℂ := {h | 0 ≤ minkB (t.n i) (t.xv i h)}

theorem isOpen_Vv (i : Fin 3) : IsOpen (t.Vv i) :=
  isOpen_lt continuous_const ((continuous_minkB_fixLeft _).comp (t.continuous_xv i))

theorem Vv_subset_Kv (i : Fin 3) : t.Vv i ⊆ t.Kv i :=
  fun h (hx : 0 < minkB (t.n i) (t.xv i h)) => hx.le

theorem xv_mem_T {i : Fin 3} {h : ℂ} (hh : h ∈ t.Kv i) : t.xv i h ∈ t.T :=
  (t.xv_mem_T_iff i h).2 hh

theorem isCompact_Kv (i : Fin 3) : IsCompact (t.Kv i) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const ((continuous_minkB_fixLeft _).comp (t.continuous_xv i))) ?_
  obtain ⟨C, hC⟩ := t.isCompact_T.exists_bound_of_continuousOn
    (continuous_minkB_fixLeft (t.v i)).continuousOn
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset fun h hh => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hb := hC _ (t.xv_mem_T hh)
  rw [xv, minkB_v_R, ex_fst, norm_polarFold, Real.norm_eq_abs, abs_neg,
    abs_of_pos (cosh_pos _)] at hb
  have h1 := (self_le_sinh_iff (x := ‖h‖)).2 (norm_nonneg h)
  have h2 := sinh_lt_cosh ‖h‖
  linarith

theorem zero_mem_Vv (i : Fin 3) : (0 : ℂ) ∈ t.Vv i := by
  show 0 < minkB (t.n i) (t.xv i 0)
  rw [xv_zero]; exact t.v_inside i

/-- The point of the double, as a vector of `ℝ ⊕ ℂ`. -/
def chartVec (i : Fin 3) (h : ℂ) : Euc3 :=
  WithLp.toLp 2 (SphTriangle.sheet h * √(1 - ‖t.wK (t.xv i h)‖ ^ 2), t.wK (t.xv i h))

/-- On the real axis of the chart, the point is on a side through `v_i`, so it is on the circle
`s = 0` of the double. -/
theorem sqrt_eq_zero_of_im_eq_zero (i : Fin 3) {h : ℂ} (hh : h.im = 0) :
    √(1 - ‖t.wK (t.xv i h)‖ ^ 2) = 0 := by
  rw [Real.sqrt_eq_zero']
  rcases t.minkB_xv_boundary i hh with hb | hb
  · have := t.one_le_norm_wK (t.xv_fst_pos i h) hb.le; nlinarith
  · have := t.one_le_norm_wK (t.xv_fst_pos i h) hb.le; nlinarith

theorem norm_chartVec (i : Fin 3) {h : ℂ} (hh : h ∈ t.Kv i) : ‖t.chartVec i h‖ = 1 := by
  have hx := t.xv_mem_T hh
  have hle := t.norm_wK_le hx
  have hsq : ‖t.chartVec i h‖ ^ 2 = 1 := by
    rw [chartVec, norm_polarSum_sq]
    simp only [WithLp.fst, WithLp.snd]
    by_cases him : h.im = 0
    · rw [t.sqrt_eq_zero_of_im_eq_zero i him, mul_zero]
      have : ‖t.wK (t.xv i h)‖ = 1 := by
        have h0 := Real.sqrt_eq_zero'.1 (t.sqrt_eq_zero_of_im_eq_zero i him)
        nlinarith [norm_nonneg (t.wK (t.xv i h))]
      rw [this]; norm_num
    · rw [mul_pow, SphTriangle.sheet_sq, one_mul,
        Real.sq_sqrt (by nlinarith [norm_nonneg (t.wK (t.xv i h))])]
      ring
  nlinarith [norm_nonneg (t.chartVec i h)]

/-- **The chart map at `v_i`**, `ℂ → HypDouble`: `h` goes to the point over `x_i(h)`, on the
sheet of `h` (the upper copy of the triangle for `Im h ≥ 0`). -/
def chartMap (i : Fin 3) (h : ℂ) : t.HypDouble :=
  if hh : ‖t.chartVec i h‖ = 1 then t.ofSph2 ⟨t.chartVec i h, mem_sphere_zero_iff_norm.2 hh⟩
  else t.ofSph2 northPole

theorem coe_chartMap (i : Fin 3) {h : ℂ} (hh : h ∈ t.Kv i) :
    ((t.toSph2 (t.chartMap i h) : Sph2) : Euc3) = t.chartVec i h := by
  rw [chartMap, dif_pos (t.norm_chartVec i hh)]; rfl

theorem disc_chartMap (i : Fin 3) {h : ℂ} (hh : h ∈ t.Kv i) :
    t.disc (t.chartMap i h) = t.wK (t.xv i h) := by
  rw [disc, t.coe_chartMap i hh]; rfl

theorem height_chartMap (i : Fin 3) {h : ℂ} (hh : h ∈ t.Kv i) :
    t.height (t.chartMap i h) = SphTriangle.sheet h * √(1 - ‖t.wK (t.xv i h)‖ ^ 2) := by
  rw [height, t.coe_chartMap i hh]; rfl

theorem fold_chartMap (i : Fin 3) {h : ℂ} (hh : h ∈ t.Kv i) :
    t.fold (t.chartMap i h) = t.xv i h := by
  have hx := t.xv_mem_T hh
  rw [fold, t.disc_chartMap i hh, wK, Homeomorph.symm_apply_apply,
    hypPt_kleinOf (t.minkQ_xv i h) (t.xv_fst_pos i h)]

theorem continuous_wK_xv (i : Fin 3) : Continuous fun h => t.wK (t.xv i h) :=
  t.continuousOn_wK.comp_continuous (t.continuous_xv i) fun h => (t.xv_fst_pos i h).ne'

theorem continuous_chartVec (i : Fin 3) : Continuous (t.chartVec i) := by
  set f : ℂ → ℝ := fun h => √(1 - ‖t.wK (t.xv i h)‖ ^ 2)
  have hf : Continuous f :=
    Real.continuous_sqrt.comp (continuous_const.sub
      ((continuous_norm.comp (t.continuous_wK_xv i)).pow 2))
  have hfs : Continuous fun h => SphTriangle.sheet h * f h := by
    have heq : (fun h => SphTriangle.sheet h * f h) =
        fun h : ℂ => if (0 : ℝ) ≤ h.im then f h else -f h := by
      funext h; simp only [SphTriangle.sheet]; split_ifs <;> ring
    rw [heq]
    refine continuous_if_le continuous_const Complex.continuous_im
      hf.continuousOn hf.neg.continuousOn fun h heq => ?_
    have h0 : f h = 0 := t.sqrt_eq_zero_of_im_eq_zero i heq.symm
    show f h = -f h
    rw [h0, neg_zero]
  exact (WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (hfs.prodMk (t.continuous_wK_xv i))

theorem continuousOn_chartMap (i : Fin 3) : ContinuousOn (t.chartMap i) (t.Kv i) := by
  rw [continuousOn_iff_continuous_restrict]
  have heq : (t.Kv i).restrict (t.chartMap i) = fun h : t.Kv i =>
      t.ofSph2 ⟨t.chartVec i h, mem_sphere_zero_iff_norm.2 (t.norm_chartVec i h.2)⟩ := by
    funext h; simp only [Set.restrict, chartMap, dif_pos (t.norm_chartVec i h.2)]
  rw [heq]
  exact t.continuous_ofSph2.comp
    (((t.continuous_chartVec i).comp continuous_subtype_val).subtype_mk _)

/-- **The chart map is injective on `V_i`.** -/
theorem injOn_chartMap (i : Fin 3) : InjOn (t.chartMap i) (t.Vv i) := by
  intro h hh h' hh' he
  have hK := t.Vv_subset_Kv i hh
  have hK' := t.Vv_subset_Kv i hh'
  have hx : t.xv i h = t.xv i h' := by
    rw [← t.fold_chartMap i hK, ← t.fold_chartMap i hK', he]
  have hF : polarFold (t.α i) h = polarFold (t.α i) h' :=
    ex_injective ((t.R i).injective hx)
  rcases polarFold_eq_iff (t.α_pos i) (t.α_lt_pi i) hF with rfl | hc
  · rfl
  · have hheight := congrArg t.height he
    rw [t.height_chartMap i hK, t.height_chartMap i hK', ← hx] at hheight
    have him : h.im = 0 := by
      by_cases h0 : √(1 - ‖t.wK (t.xv i h)‖ ^ 2) = 0
      · have hT := t.xv_mem_T hK
        have h1 : ‖t.wK (t.xv i h)‖ = 1 := by
          have := Real.sqrt_eq_zero'.1 h0
          nlinarith [t.norm_wK_le hT, norm_nonneg (t.wK (t.xv i h))]
        obtain ⟨k, hk⟩ := (t.norm_wK_eq_one_iff hT).1 h1
        rcases SphTriangle.fin3_cases i k with rfl | rfl | rfl
        · exact absurd hk (ne_of_gt hh)
        · exact t.im_eq_zero_of_minkB_xv i (Or.inl hk)
        · exact t.im_eq_zero_of_minkB_xv i (Or.inr hk)
      · have hs : SphTriangle.sheet h = SphTriangle.sheet h' := mul_right_cancel₀ h0 hheight
        rw [hc] at hs
        unfold SphTriangle.sheet at hs
        rw [Complex.conj_im] at hs
        split_ifs at hs with h1 h2 h2 <;> linarith
    rw [hc]; exact Complex.ext rfl (by simp [him])

/-- The image of `V_i`: the points of the double over the triangle minus the side `e_i`. -/
def Uv (i : Fin 3) : Set t.HypDouble := {y | 0 < minkB (t.n i) (t.fold y)}

theorem isOpen_Uv (i : Fin 3) : IsOpen (t.Uv i) :=
  isOpen_lt continuous_const ((continuous_minkB_fixLeft _).comp t.continuous_fold)

/-- **The image of `V_i` under the chart map is `U_i`**: polar coordinates at `v_i`. -/
theorem chartMap_image_Vv (i : Fin 3) : t.chartMap i '' t.Vv i = t.Uv i := by
  ext y
  constructor
  · rintro ⟨h, hh, rfl⟩
    show 0 < minkB (t.n i) (t.fold (t.chartMap i h))
    rw [t.fold_chartMap i (t.Vv_subset_Kv i hh)]; exact hh
  · intro hy
    set x := t.fold y with hxdef
    have hxT : x ∈ t.T := t.fold_mem_T y
    set z := (t.R i).symm x with hz
    have hzQ : Causal.Flat.minkQ z = -1 := by
      rw [hz, lorentz.minkQ_apply (t.R_symm_mem i)]; exact hxT.1
    have hz1 : 0 < z.1 := (lorentz.isFutureTimelike_apply (t.R_symm_mem i)
      (⟨hxT.2.1, by rw [hxT.1]; norm_num⟩ : IsFutureTimelike x)).1
    obtain ⟨u, hu⟩ := exists_ex_eq hzQ hz1
    have hxu : x = t.R i (ex u) := by rw [hu, hz, LinearEquiv.apply_symm_apply]
    have hB2 : minkB (t.n (i + 2)) x = 0 * (ex u).2 0 + 1 * (ex u).2 1 := by
      rw [hxu, minkB_n_add_two_R]; ring
    have hB1 : minkB (t.n (i + 1)) x =
        Real.sin (t.α i) * (ex u).2 0 + (-Real.cos (t.α i)) * (ex u).2 1 := by
      rw [hxu, minkB_n_add_one_R]; ring
    have hzi : 0 ≤ u.im := by
      have := (ex_lin_nonneg_iff 0 1 u).1 (hB2 ▸ hxT.2.2 (i + 2)); linarith
    have hzr : 0 ≤ Real.sin (t.α i) * u.re - Real.cos (t.α i) * u.im := by
      have := (ex_lin_nonneg_iff _ _ u).1 (hB1 ▸ hxT.2.2 (i + 1)); linarith
    -- the preimage `h`, on the sheet of `y`
    have hpre : ∃ h : ℂ, polarFold (t.α i) h = u ∧ (0 ≤ t.height y → 0 ≤ h.im) ∧
        (t.height y < 0 → h.im < 0) := by
      rcases le_or_gt 0 (t.height y) with hy0 | hy0
      · obtain ⟨h, h1, h2⟩ := exists_polarFold_eq (t.α_pos i) (t.α_lt_pi i) hzi hzr
        exact ⟨h, h1, fun _ => h2, fun h' => absurd hy0 (not_le.2 h')⟩
      · have hlt : ‖t.disc y‖ < 1 := by
          have := t.height_sq_add y
          nlinarith [norm_nonneg (t.disc y)]
        have hint : ∀ k, 0 < minkB (t.n k) x := by
          rw [← t.norm_wK_lt_iff hxT.2.1, hxdef, t.wK_fold]; exact hlt
        have hzi' : 0 < u.im := by
          have := (ex_lin_pos_iff 0 1 u).1 (hB2 ▸ hint (i + 2)); linarith
        have hzr' : 0 < Real.sin (t.α i) * u.re - Real.cos (t.α i) * u.im := by
          have := (ex_lin_pos_iff _ _ u).1 (hB1 ▸ hint (i + 1)); linarith
        obtain ⟨h, h1, h2⟩ := exists_polarFold_eq_neg (t.α_pos i) (t.α_lt_pi i) hzi' hzr'
        exact ⟨h, h1, fun h' => absurd h' (not_le.2 hy0), fun _ => h2⟩
    obtain ⟨h, hF, hup, hdown⟩ := hpre
    have hxv : t.xv i h = x := by rw [xv, hF, hxu]
    have hhV : h ∈ t.Vv i := by show 0 < minkB (t.n i) (t.xv i h); rw [hxv]; exact hy
    refine ⟨h, hhV, ?_⟩
    have hK := t.Vv_subset_Kv i hhV
    refine t.ext_height_disc ?_ ?_
    · rw [t.height_chartMap i hK, hxv, hxdef, t.wK_fold]
      have hsq : 1 - ‖t.disc y‖ ^ 2 = t.height y ^ 2 := by
        have := t.height_sq_add y; linarith
      rw [hsq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (t.height y) with hy0 | hy0
      · rw [SphTriangle.sheet, if_pos (hup hy0), one_mul, abs_of_nonneg hy0]
      · rw [SphTriangle.sheet, if_neg (not_le.2 (hdown hy0)), abs_of_neg hy0]; ring
    · rw [t.disc_chartMap i hK, hxv, hxdef, t.wK_fold]

theorem chartMap_mem_Uv_of_mem_Kv {i : Fin 3} {h : ℂ} (hh : h ∈ t.Kv i) :
    t.chartMap i h ∈ t.Uv i ↔ h ∈ t.Vv i := by
  show 0 < minkB (t.n i) (t.fold (t.chartMap i h)) ↔ _
  rw [t.fold_chartMap i hh]; rfl

theorem isOpenMap_chartMap (i : Fin 3) : IsOpenMap ((t.Vv i).restrict (t.chartMap i)) :=
  isOpenMap_restrict_of_isCompact (t.isCompact_Kv i) (t.isOpen_Vv i) (t.Vv_subset_Kv i)
    (t.continuousOn_chartMap i) (t.injOn_chartMap i)
    (by rw [t.chartMap_image_Vv]; exact t.isOpen_Uv i)
    (fun h hK hV hU => by
      rw [t.chartMap_image_Vv] at hU
      exact hV ((t.chartMap_mem_Uv_of_mem_Kv hK).1 hU))

/-- **The chart of the double at `v_i`**, an open partial homeomorphism `ℂ → HypDouble` with
source `V_i` and target `U_i` (`isOpenMap_restrict_of_isCompact`, through `K_i`). -/
def chartPH (i : Fin 3) : OpenPartialHomeomorph ℂ t.HypDouble :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((t.injOn_chartMap i).toPartialEquiv _ _)
    ((t.continuousOn_chartMap i).mono (t.Vv_subset_Kv i)) (t.isOpenMap_chartMap i)
    (t.isOpen_Vv i)

theorem chartPH_source (i : Fin 3) : (t.chartPH i).source = t.Vv i := rfl

theorem chartPH_target (i : Fin 3) : (t.chartPH i).target = t.Uv i := by
  show t.chartMap i '' t.Vv i = _
  exact t.chartMap_image_Vv i

theorem chartPH_apply (i : Fin 3) (h : ℂ) : t.chartPH i h = t.chartMap i h := rfl

/-- On the open lower half-plane of the chart, the point is on the open lower copy. -/
theorem height_chartMap_neg (i : Fin 3) {h : ℂ} (hV : h ∈ t.Vv i) (him : h.im < 0) :
    t.height (t.chartMap i h) < 0 := by
  have hK := t.Vv_subset_Kv i hV
  rw [t.height_chartMap i hK, SphTriangle.sheet, if_neg (not_le.2 him), neg_one_mul, neg_neg_iff_pos]
  have hpos := t.minkB_xv_pos_of_im_ne_zero i him.ne
  have hlt : ‖t.wK (t.xv i h)‖ < 1 := by
    rw [t.norm_wK_lt_iff (t.xv_fst_pos i h)]
    intro k
    rcases SphTriangle.fin3_cases i k with rfl | rfl | rfl
    · exact hV
    · exact hpos.1
    · exact hpos.2
  exact Real.sqrt_pos.2 (by nlinarith [norm_nonneg (t.wK (t.xv i h))])

/-- On the closed upper half-plane of the chart, the point is on the closed upper copy. -/
theorem height_chartMap_nonneg (i : Fin 3) {h : ℂ} (hK : h ∈ t.Kv i) (him : 0 ≤ h.im) :
    0 ≤ t.height (t.chartMap i h) := by
  rw [t.height_chartMap i hK, SphTriangle.sheet, if_pos him, one_mul]
  exact Real.sqrt_nonneg _

end VertexCharts

/-! ## 5. The cone charts `Φ_i : HypPlaneCone (2α_i) ⇀ HypDouble`, and polar angles -/

section ConeCharts

open Causal.Flat

variable (t : HypTriangle)

/-- The cone angle `2α_i > 0`. -/
instance factTwoAlpha (i : Fin 3) : Fact (0 < 2 * t.α i) := ⟨by have := t.α_pos i; positivity⟩

/-- **The cone chart of the double at `v_i`**: the model cone `HypPlaneCone (2α_i)`, through its
polar homeomorphism onto `ℂ`, then the chart `chartPH i`; the apex goes to `v_i`. -/
def Φ (i : Fin 3) : OpenPartialHomeomorph (HypPlaneCone (2 * t.α i)) t.HypDouble :=
  HypPlaneCone.polarHomeo.toOpenPartialHomeomorph.trans (t.chartPH i)

theorem Φ_apply (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) :
    t.Φ i x = t.chartMap i (HypPlaneCone.polarHomeo x) := rfl

theorem Φ_source (i : Fin 3) :
    (t.Φ i).source = HypPlaneCone.polarHomeo ⁻¹' t.Vv i := by
  rw [Φ, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
    univ_inter]; rfl

theorem Φ_target (i : Fin 3) : (t.Φ i).target = t.Uv i := by
  rw [Φ, OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
    preimage_univ, inter_univ, chartPH_target]

/-- **The vertex `v_i` of the double.** -/
def vertex (i : Fin 3) : t.HypDouble := t.chartMap i 0

theorem fold_vertex (i : Fin 3) : t.fold (t.vertex i) = t.v i := by
  rw [vertex, t.fold_chartMap i (t.Vv_subset_Kv i (t.zero_mem_Vv i)), xv_zero]

theorem vertex_mem_Uv_iff (i j : Fin 3) : t.vertex j ∈ t.Uv i ↔ j = i := by
  show 0 < minkB (t.n i) (t.fold (t.vertex j)) ↔ j = i
  rw [fold_vertex]
  constructor
  · intro h
    by_contra hne
    rw [t.n_v j i (Ne.symm hne)] at h
    exact lt_irrefl _ h
  · rintro rfl; exact t.v_inside j

theorem vertex_injective : Injective t.vertex := by
  intro i j h
  have := (t.vertex_mem_Uv_iff j i).1 (by rw [h]; exact (t.vertex_mem_Uv_iff j j).2 rfl)
  exact this

theorem apex_mem_Φ_source (i : Fin 3) : HypPlaneCone.apex ∈ (t.Φ i).source := by
  rw [Φ_source, mem_preimage, HypPlaneCone.polarHomeo_apex]; exact t.zero_mem_Vv i

theorem Φ_apex (i : Fin 3) : t.Φ i HypPlaneCone.apex = t.vertex i := by
  rw [Φ_apply, HypPlaneCone.polarHomeo_apex]; rfl

theorem vertex_mem_Φ_target (i : Fin 3) : t.vertex i ∈ (t.Φ i).target := by
  rw [Φ_target]; exact (t.vertex_mem_Uv_iff i i).2 rfl

theorem Φ_symm_vertex (i : Fin 3) : (t.Φ i).symm (t.vertex i) = HypPlaneCone.apex := by
  rw [← t.Φ_apex i, (t.Φ i).left_inv (t.apex_mem_Φ_source i)]

/-- Off the apex, `Φ_i` misses the vertex `v_i`. -/
theorem Φ_ne_vertex (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    (hr : x ≠ HypPlaneCone.apex) : t.Φ i x ≠ t.vertex i := by
  intro h
  apply hr
  rw [← t.Φ_symm_vertex i, ← h, (t.Φ i).left_inv hx]

/-! ### Polar angles on the cone -/

/-- **The polar homeomorphism in an angle lift**: if `μ` lifts the direction of `x`, then
`polarHomeo x = rad x · e^{iπμ/α}`. -/
theorem polarHomeo_eq_of_lift {α : ℝ} [Fact (0 < 2 * α)]
    {x : HypPlaneCone (2 * α)} {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * α)) = HypPlaneCone.dirOf x) :
    HypPlaneCone.polarHomeo x =
      (HypPlaneCone.rad x : ℂ) * Complex.exp (((π * μ / α : ℝ) : ℂ) * Complex.I) := by
  rw [HypPlaneCone.polarHomeo_apply, HypPlaneCone.polarMap, ← hμ, AddCircle.toCircle_apply_mk,
    Circle.coe_exp]
  congr 3
  field_simp

/-- The fold angle of `r e^{iπμ/α}` is `μ` for `μ ∈ [0, α]`. -/
theorem foldAngle_of_mem {α : ℝ} (hα : 0 < α) {r μ : ℝ} (hr : 0 < r) (h0 : 0 ≤ μ) (h1 : μ ≤ α) :
    foldAngle α ((r : ℂ) * Complex.exp (((π * μ / α : ℝ) : ℂ) * Complex.I)) = μ := by
  rw [foldAngle_ofReal_mul hr, foldAngle, Complex.norm_exp_ofReal_mul_I, div_one,
    Complex.exp_ofReal_mul_I_re, Real.arccos_cos (by positivity) (by
      rw [div_le_iff₀ hα]; nlinarith [Real.pi_pos])]
  field_simp

/-- The fold angle of `r e^{iπμ/α}` is `−μ` for `μ ∈ [−α, 0]`. -/
theorem foldAngle_of_mem_neg {α : ℝ} (hα : 0 < α) {r μ : ℝ} (hr : 0 < r) (h0 : -α ≤ μ)
    (h1 : μ ≤ 0) :
    foldAngle α ((r : ℂ) * Complex.exp (((π * μ / α : ℝ) : ℂ) * Complex.I)) = -μ := by
  have e : π * μ / α = -(π * (-μ) / α) := by ring
  rw [foldAngle_ofReal_mul hr, foldAngle, Complex.norm_exp_ofReal_mul_I, div_one,
    Complex.exp_ofReal_mul_I_re, e, Real.cos_neg, Real.arccos_cos (by
      have : 0 ≤ -μ := by linarith
      positivity) (by rw [div_le_iff₀ hα]; nlinarith [Real.pi_pos])]
  field_simp

theorem im_exp_lift {α r μ : ℝ} :
    ((r : ℂ) * Complex.exp (((π * μ / α : ℝ) : ℂ) * Complex.I)).im = r * Real.sin (π * μ / α) := by
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- The point `R_i (ex (r e^{iμ}))` of `ℍ²`, `r = rad x`: polar coordinates at `v_i`. -/
def W (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ : ℝ) : Causal.Minkowski 2 :=
  t.R i (ex ((HypPlaneCone.rad x : ℂ) * Complex.exp ((μ : ℂ) * Complex.I)))

/-- **(P1) On the upper sheet** (`μ ∈ [0, α_i]`), `W` is the fold of `Φ_i x`, and `Φ_i x` is on the
closed upper copy. -/
theorem W_up (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    (hr : 0 < HypPlaneCone.rad x) {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : 0 ≤ μ) (h1 : μ ≤ t.α i) :
    t.W i x μ = t.fold (t.Φ i x) ∧ 0 ≤ t.height (t.Φ i x) := by
  have hα := t.α_pos i
  have hV : HypPlaneCone.polarHomeo x ∈ t.Vv i := by rw [Φ_source] at hx; exact hx
  have hK := t.Vv_subset_Kv i hV
  have hp := polarHomeo_eq_of_lift hμ
  refine ⟨?_, ?_⟩
  · rw [Φ_apply, t.fold_chartMap i hK, xv, W]
    congr 2
    rw [polarFold, HypPlaneCone.norm_polarHomeo, hp, foldAngle_of_mem hα hr h0 h1]
  · rw [Φ_apply]
    refine t.height_chartMap_nonneg i hK ?_
    rw [hp, im_exp_lift]
    refine mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_)
    rw [div_le_iff₀ hα]; nlinarith [Real.pi_pos]

/-- **(P2) On the lower sheet** (`μ ∈ [−α_i, 0]`), `W` is `σ_{i+2}` of the fold of `Φ_i x`; for
`μ ∈ ]−α_i, 0[` the point `Φ_i x` is on the open lower copy. -/
theorem W_down (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    (hr : 0 < HypPlaneCone.rad x) {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : -t.α i ≤ μ)
    (h1 : μ ≤ 0) :
    t.W i x μ = t.σ (i + 2) (t.fold (t.Φ i x)) ∧
      (-t.α i < μ → μ < 0 → t.height (t.Φ i x) < 0) := by
  have hα := t.α_pos i
  have hV : HypPlaneCone.polarHomeo x ∈ t.Vv i := by rw [Φ_source] at hx; exact hx
  have hK := t.Vv_subset_Kv i hV
  have hp := polarHomeo_eq_of_lift hμ
  refine ⟨?_, fun h2 h3 => ?_⟩
  · rw [Φ_apply, t.fold_chartMap i hK, xv, W, t.R_σ_add_two]
    congr 1
    have e : polarFold (t.α i) (HypPlaneCone.polarHomeo x) =
        (starRingEnd ℂ) ((HypPlaneCone.rad x : ℂ) * Complex.exp ((μ : ℂ) * Complex.I)) := by
      rw [polarFold, HypPlaneCone.norm_polarHomeo, hp, foldAngle_of_mem_neg hα hr h0 h1, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      push_cast; ring
    rw [e, refl_ex, Complex.conj_conj]
  · rw [Φ_apply]
    refine t.height_chartMap_neg i hV ?_
    rw [hp, im_exp_lift]
    refine mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
    · exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos h3) hα
    · rw [lt_div_iff₀ hα]; nlinarith [Real.pi_pos]

/-- `W` turns with the angle: `W(μ + c) = R_i rot(c) R_i⁻¹ W(μ)`. -/
theorem W_add (i : Fin 3) (x : HypPlaneCone (2 * t.α i)) (μ c : ℝ) :
    t.W i x (μ + c) = t.R i (minkSpaceRot (Circle.exp c) ((t.R i).symm (t.W i x μ))) := by
  rw [W, W, LinearEquiv.symm_apply_apply, minkSpaceRot_ex]
  congr 2
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **(P3) Across the side `e_{i+1}`** (`μ ∈ [α_i, 2α_i]`), `W` is `σ_{i+1}` of the fold of
`Φ_i x`; for `μ ∈ ]α_i, 2α_i[` the point `Φ_i x` is on the open lower copy. -/
theorem W_across (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    (hr : 0 < HypPlaneCone.rad x) {μ : ℝ}
    (hμ : ((μ : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x) (h0 : t.α i ≤ μ)
    (h1 : μ ≤ 2 * t.α i) :
    t.W i x μ = t.σ (i + 1) (t.fold (t.Φ i x)) ∧
      (t.α i < μ → μ < 2 * t.α i → t.height (t.Φ i x) < 0) := by
  have hμ' : (((μ - 2 * t.α i : ℝ)) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero, hμ]
  obtain ⟨hW, hh⟩ := t.W_down i hx hr hμ' (by linarith) (by linarith)
  refine ⟨?_, fun h2 h3 => hh (by linarith) (by linarith)⟩
  have e : μ = (μ - 2 * t.α i) + 2 * t.α i := by ring
  rw [e, W_add, hW]
  have := t.σ_σ_R i ((t.R i).symm (t.σ (i + 2) (t.fold (t.Φ i x))))
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← this, σ, σ, minkRefl_minkRefl]

end ConeCharts

/-! ## 6. The sector charts read through the fold: the comparison lemma -/

section Compare

open Causal.Flat

/-- The polar homeomorphism of `HypPlaneCone (2π)` on a point given by a real angle. -/
theorem polarHomeo_mk_two_pi {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) :
    HypPlaneCone.polarHomeo (HypPlaneCone.mk ⟨r, ((ψ : ℝ) : AddCircle (2 * π)), hr⟩) =
      (r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := by
  rcases hr.lt_or_eq with hr' | hr'
  · rw [HypPlaneCone.polarHomeo_apply, HypPlaneCone.polarMap_mk hr', AddCircle.toCircle_apply_mk,
      Circle.coe_exp]
    congr 3
    field_simp
  · subst hr'
    rw [HypPlaneCone.mk_eq_apex rfl, HypPlaneCone.polarHomeo_apex]; simp

theorem hypPlaneEmb_mk_eq_snEmb {r : ℝ} (hr : 0 ≤ r) (ψ : ℝ) :
    (hypPlaneEmb (HypPlaneCone.mk ⟨r, ((ψ : ℝ) : AddCircle (2 * π)), hr⟩) : KAmb 2) =
      snEmb (ex ((r : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I))) := by
  rw [snEmb_ex, ← polarHomeo_mk_two_pi hr ψ, Homeomorph.symm_apply_apply]

/-- **A sector chart of `HypPlaneCone α` in polar coordinates**: `x ↦ ex (rad x · e^{iψ})`, `ψ` the
lift of the direction of `x` about `φ₀`. -/
theorem hypSectorChart_eq {α : ℝ} [Fact (0 < α)] {φ₀ δ : ℝ} (hδα : δ ≤ α / 4) (hδπ : δ ≤ π / 2)
    (x : HypPlaneCone α) :
    (HypPlaneCone.hypSectorChart α φ₀ δ hδα hδπ x : KAmb 2) =
      snEmb (ex ((HypPlaneCone.rad x : ℂ) * Complex.exp
        (((φ₀ + angRep α (HypPlaneCone.dirOf x - φ₀) : ℝ) : ℂ) * Complex.I))) := by
  rw [HypPlaneCone.hypSectorChart_apply, hypPlaneEmb_mk_eq_snEmb]

variable (t : HypTriangle)

/-- **The local developing map** with the side `e_k`: the fold on the closed upper copy, `σ_k`
after the fold on the open lower copy. Near a point of the side `e_k` it is continuous (`σ_k` fixes
`e_k`); near a point off the circle `s = 0` it is the fold or `σ_k ∘ fold` for any `k`. -/
def devK (k : Fin 3) (y : t.HypDouble) : Causal.Minkowski 2 :=
  if 0 ≤ t.height y then t.fold y else t.σ k (t.fold y)

theorem devK_of_nonneg (k : Fin 3) {y : t.HypDouble} (hy : 0 ≤ t.height y) :
    t.devK k y = t.fold y := if_pos hy

theorem devK_of_neg (k : Fin 3) {y : t.HypDouble} (hy : t.height y < 0) :
    t.devK k y = t.σ k (t.fold y) := if_neg (not_le.2 hy)

theorem σ_σ (k : Fin 3) (z : Causal.Minkowski 2) : t.σ k (t.σ k z) = z :=
  minkRefl_minkRefl _ _ z

theorem σ_mem_mul (k l : Fin 3) : t.σ k * t.σ l ∈ lorentz 2 := minkRefl_mul_mem_lorentz _ _

/-- At a point of the real axis of the chart the height vanishes. -/
theorem height_Φ_eq_zero (i : Fin 3) {x : HypPlaneCone (2 * t.α i)} (hx : x ∈ (t.Φ i).source)
    (him : (HypPlaneCone.polarHomeo x).im = 0) : t.height (t.Φ i x) = 0 := by
  have hV : HypPlaneCone.polarHomeo x ∈ t.Vv i := by rw [Φ_source] at hx; exact hx
  rw [Φ_apply, t.height_chartMap i (t.Vv_subset_Kv i hV), t.sqrt_eq_zero_of_im_eq_zero i him,
    mul_zero]

/-- **The comparison lemma, on the cone**: near a point `x₀ ≠ apex` of a sector chart `S` of the
cone at `v_i`, `S = g ∘ devK k ∘ Φ_i` for one `g ∈ SO₀(1,2)`, whenever `k` is the side through
`Φ_i x₀` if that point lies on the circle `s = 0`. -/
theorem compare_cone (i : Fin 3) {φ₀ δ : ℝ} (hδα : δ ≤ 2 * t.α i / 4) (hδπ : δ ≤ π / 2)
    {x₀ : HypPlaneCone (2 * t.α i)} (hx₀ : x₀ ∈ (t.Φ i).source)
    (hs : x₀ ∈ HypPlaneCone.sector (2 * t.α i) φ₀ δ) (k : Fin 3)
    (hk : t.height (t.Φ i x₀) ≠ 0 ∨ minkB (t.n k) (t.fold (t.Φ i x₀)) = 0) :
    ∃ g : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2, g ∈ lorentz 2 ∧ ∀ᶠ x in 𝓝 x₀,
      (HypPlaneCone.hypSectorChart (2 * t.α i) φ₀ δ hδα hδπ x : KAmb 2) =
        snEmb (g (t.devK k (t.Φ i x))) := by
  have hα := t.α_pos i
  have h2α : 0 < 2 * t.α i := by positivity
  set ψ : HypPlaneCone (2 * t.α i) → ℝ :=
    fun x => φ₀ + angRep (2 * t.α i) (HypPlaneCone.dirOf x - φ₀) with hψdef
  have hψc : ContinuousAt ψ x₀ :=
    continuousAt_const.add (ContinuousAt.comp (g := angRep (2 * t.α i))
      (f := fun z => HypPlaneCone.dirOf z - ((φ₀ : ℝ) : AddCircle (2 * t.α i)))
      (continuousAt_angRep (by linarith [hs.2]))
      ((HypPlaneCone.continuousAt_dirOf hs.1).sub continuousAt_const))
  set m := toIocDiv h2α (-t.α i) (ψ x₀) with hm
  set c : ℝ := (m : ℝ) * (2 * t.α i) with hc
  set μ : HypPlaneCone (2 * t.α i) → ℝ := fun x => ψ x - c with hμdef
  have hμc : ContinuousAt μ x₀ := hψc.sub continuousAt_const
  have hμl : ∀ x, ((μ x : ℝ) : AddCircle (2 * t.α i)) = HypPlaneCone.dirOf x := fun x => by
    have hc0 : ((c : ℝ) : AddCircle (2 * t.α i)) = 0 :=
      (AddCircle.coe_eq_zero_iff _).2 ⟨m, by rw [hc, zsmul_eq_mul]⟩
    simp only [hμdef, hψdef, AddCircle.coe_sub, AddCircle.coe_add, coe_angRep, hc0, sub_zero]
    abel
  have hμ₀ : μ x₀ ∈ Ioc (-t.α i) (t.α i) := by
    have h := toIocMod_mem_Ioc h2α (-t.α i) (ψ x₀)
    rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul] at h
    have e : -t.α i + 2 * t.α i = t.α i := by ring
    rw [e] at h
    exact h
  -- the sector chart through `W`
  set rot := minkSpaceRot (Circle.exp c) with hrot
  have hval : ∀ x, (HypPlaneCone.hypSectorChart (2 * t.α i) φ₀ δ hδα hδπ x : KAmb 2) =
      snEmb (rot ((t.R i).symm (t.W i x (μ x)))) := fun x => by
    rw [hypSectorChart_eq]
    congr 1
    rw [hrot, ← (t.R i).symm_apply_apply (minkSpaceRot (Circle.exp c) _), ← t.W_add, W,
      LinearEquiv.symm_apply_apply]
    congr 4
    simp only [hμdef, sub_add_cancel]
    rfl
  have hrotL : rot ∈ lorentz 2 := minkSpaceRot_mem_lorentz _
  -- eventually in the source, off the apex
  have hsrc : ∀ᶠ x in 𝓝 x₀, x ∈ (t.Φ i).source := (t.Φ i).open_source.mem_nhds hx₀
  have hrad : ∀ᶠ x in 𝓝 x₀, 0 < HypPlaneCone.rad x :=
    HypPlaneCone.continuous_rad.continuousAt.eventually (lt_mem_nhds hs.1)
  have hr₀ : 0 < HypPlaneCone.rad x₀ := hs.1
  have hU : t.Φ i x₀ ∈ t.Uv i := by rw [← Φ_target]; exact (t.Φ i).map_source hx₀
  -- four cases
  rcases lt_or_ge (μ x₀) 0 with hneg | hnn
  · -- the open lower copy
    refine ⟨rot * (t.R i).symm * (t.σ (i + 2) * t.σ k),
      mul_mem (mul_mem hrotL (t.R_symm_mem i)) (t.σ_mem_mul _ _), ?_⟩
    have hev : ∀ᶠ x in 𝓝 x₀, μ x ∈ Ioo (-t.α i) 0 :=
      hμc.eventually (Ioo_mem_nhds hμ₀.1 hneg)
    filter_upwards [hev, hsrc, hrad] with x hx hxs hxr
    obtain ⟨hW, hh⟩ := t.W_down i hxs hxr (hμl x) hx.1.le hx.2.le
    rw [hval, hW, t.devK_of_neg k (hh hx.1 hx.2)]
    simp only [LinearEquiv.mul_apply, t.σ_σ]
  rcases hnn.lt_or_eq with hpos | hzero
  · rcases lt_or_eq_of_le hμ₀.2 with hlt | heq
    · -- the open upper copy
      refine ⟨rot * (t.R i).symm, mul_mem hrotL (t.R_symm_mem i), ?_⟩
      have hev : ∀ᶠ x in 𝓝 x₀, μ x ∈ Ioo 0 (t.α i) := hμc.eventually (Ioo_mem_nhds hpos hlt)
      filter_upwards [hev, hsrc, hrad] with x hx hxs hxr
      obtain ⟨hW, hh⟩ := t.W_up i hxs hxr (hμl x) hx.1.le hx.2.le
      rw [hval, hW, t.devK_of_nonneg k hh]
      rfl
    · -- the side `e_{i+1}`
      have hp := polarHomeo_eq_of_lift (hμl x₀)
      have him : (HypPlaneCone.polarHomeo x₀).im = 0 := by
        rw [hp, im_exp_lift, heq, mul_div_assoc, div_self hα.ne', mul_one, Real.sin_pi, mul_zero]
      have hk' : minkB (t.n k) (t.fold (t.Φ i x₀)) = 0 :=
        hk.resolve_left (not_not.2 (t.height_Φ_eq_zero i hx₀ him))
      have hkk : k = i + 1 := by
        have hW₀ := (t.W_up i hx₀ hr₀ (hμl x₀) hpos.le heq.le).1
        rcases SphTriangle.fin3_cases i k with rfl | rfl | rfl
        · exact absurd hk' (ne_of_gt hU)
        · rfl
        · exfalso
          rw [← hW₀, W, minkB_n_add_two_R] at hk'
          have := (ex_lin_pos_iff 0 1 ((HypPlaneCone.rad x₀ : ℂ) *
            Complex.exp ((μ x₀ : ℂ) * Complex.I))).2 (by
              rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, heq]
              have := Real.sin_pos_of_pos_of_lt_pi hα (t.α_lt_pi i)
              nlinarith)
          linarith
      subst hkk
      refine ⟨rot * (t.R i).symm, mul_mem hrotL (t.R_symm_mem i), ?_⟩
      have hev : ∀ᶠ x in 𝓝 x₀, μ x ∈ Ioo 0 (2 * t.α i) :=
        hμc.eventually (Ioo_mem_nhds hpos (by linarith))
      filter_upwards [hev, hsrc, hrad] with x hx hxs hxr
      rw [hval]
      rcases le_or_gt (μ x) (t.α i) with hle | hgt
      · obtain ⟨hW, hh⟩ := t.W_up i hxs hxr (hμl x) hx.1.le hle
        rw [hW, t.devK_of_nonneg _ hh]; rfl
      · obtain ⟨hW, hh⟩ := t.W_across i hxs hxr (hμl x) hgt.le hx.2.le
        rw [hW, t.devK_of_neg _ (hh hgt hx.2)]; rfl
  · -- the side `e_{i+2}`
    have hp := polarHomeo_eq_of_lift (hμl x₀)
    have him : (HypPlaneCone.polarHomeo x₀).im = 0 := by
      rw [hp, im_exp_lift, ← hzero, mul_zero, zero_div, Real.sin_zero, mul_zero]
    have hk' : minkB (t.n k) (t.fold (t.Φ i x₀)) = 0 :=
      hk.resolve_left (not_not.2 (t.height_Φ_eq_zero i hx₀ him))
    have hkk : k = i + 2 := by
      have hW₀ := (t.W_up i hx₀ hr₀ (hμl x₀) hzero.le (by rw [← hzero]; exact hα.le)).1
      rcases SphTriangle.fin3_cases i k with rfl | rfl | rfl
      · exact absurd hk' (ne_of_gt hU)
      · exfalso
        rw [← hW₀, W, minkB_n_add_one_R] at hk'
        have := (ex_lin_pos_iff (Real.sin (t.α i)) (-Real.cos (t.α i))
          ((HypPlaneCone.rad x₀ : ℂ) * Complex.exp ((μ x₀ : ℂ) * Complex.I))).2 (by
            rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
              Complex.exp_ofReal_mul_I_im, ← hzero, Real.cos_zero, Real.sin_zero]
            have := t.sin_pos i
            nlinarith)
        linarith
      · rfl
    subst hkk
    refine ⟨rot * (t.R i).symm, mul_mem hrotL (t.R_symm_mem i), ?_⟩
    have hev : ∀ᶠ x in 𝓝 x₀, μ x ∈ Ioo (-t.α i) (t.α i) :=
      hμc.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hev, hsrc, hrad] with x hx hxs hxr
    rw [hval]
    rcases le_or_gt 0 (μ x) with hle | hgt
    · obtain ⟨hW, hh⟩ := t.W_up i hxs hxr (hμl x) hle hx.2.le
      rw [hW, t.devK_of_nonneg _ hh]; rfl
    · obtain ⟨hW, hh⟩ := t.W_down i hxs hxr (hμl x) hx.1.le hgt.le
      rw [hW, t.devK_of_neg _ (hh hx.1 hgt)]; rfl

end Compare

/-! ## 7. The hyperbolic cone structure of the double -/

section Structure

open Causal.Flat

variable (t : HypTriangle)

/-- **An atlas chart of the double**: a sector chart of the cone at `v_i`, through `Φ_i⁻¹`. -/
def atlasChart (i : Fin 3) (φ₀ δ : ℝ) (hδα : δ ≤ 2 * t.α i / 4) (hδπ : δ ≤ π / 2) :
    OpenPartialHomeomorph t.HypDouble HypSn :=
  (t.Φ i).symm.trans (HypPlaneCone.hypSectorChart (2 * t.α i) φ₀ δ hδα hδπ)

/-- **The atlas of the double**: every sector chart of every cone chart. -/
def atlas : Set (OpenPartialHomeomorph t.HypDouble HypSn) :=
  {e | ∃ (i : Fin 3) (φ₀ δ : ℝ) (hδα : δ ≤ 2 * t.α i / 4) (hδπ : δ ≤ π / 2),
    e = t.atlasChart i φ₀ δ hδα hδπ}

/-- **The comparison lemma**: near a point `y₀` of an atlas chart `e`, `e = g ∘ devK k` for one
`g ∈ SO₀(1,2)`, `k` the side through `y₀` if `y₀` lies on the circle `s = 0`. -/
theorem compare (i : Fin 3) {φ₀ δ : ℝ} (hδα : δ ≤ 2 * t.α i / 4) (hδπ : δ ≤ π / 2)
    {y₀ : t.HypDouble} (hy : y₀ ∈ (t.atlasChart i φ₀ δ hδα hδπ).source) (k : Fin 3)
    (hk : t.height y₀ ≠ 0 ∨ minkB (t.n k) (t.fold y₀) = 0) :
    ∃ g : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2, g ∈ lorentz 2 ∧ ∀ᶠ y in 𝓝 y₀,
      (t.atlasChart i φ₀ δ hδα hδπ y : KAmb 2) = snEmb (g (t.devK k y)) := by
  rw [atlasChart, OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨hy1, hy2⟩ := hy
  rw [OpenPartialHomeomorph.symm_source] at hy1
  have hx₀ : (t.Φ i).symm y₀ ∈ (t.Φ i).source := (t.Φ i).map_target hy1
  have hΦ : t.Φ i ((t.Φ i).symm y₀) = y₀ := (t.Φ i).right_inv hy1
  have hs : (t.Φ i).symm y₀ ∈ HypPlaneCone.sector (2 * t.α i) φ₀ δ := by
    rw [← HypPlaneCone.hypSectorChart_source (hδα := hδα) (hδπ := hδπ)]; exact hy2
  obtain ⟨g, hg, hev⟩ := t.compare_cone i hδα hδπ hx₀ hs k (by rw [hΦ]; exact hk)
  refine ⟨g, hg, ?_⟩
  have hc : ContinuousAt (t.Φ i).symm y₀ := (t.Φ i).continuousAt_symm hy1
  filter_upwards [hc.eventually hev, (t.Φ i).open_target.mem_nhds hy1] with y hy hyt
  rw [atlasChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hy, (t.Φ i).right_inv hyt]

/-- Every point has an admissible side index for `devK`. -/
theorem exists_dev_index (y₀ : t.HypDouble) :
    ∃ k, t.height y₀ ≠ 0 ∨ minkB (t.n k) (t.fold y₀) = 0 := by
  by_cases h : t.height y₀ = 0
  · obtain ⟨k, hk⟩ := t.exists_side_of_height_eq_zero h; exact ⟨k, Or.inr hk⟩
  · exact ⟨0, Or.inl h⟩

/-- **Two atlas charts differ near every common point by one element of `G_n`.** -/
theorem exists_smul_eq {e e' : OpenPartialHomeomorph t.HypDouble HypSn} (he : e ∈ t.atlas)
    (he' : e' ∈ t.atlas) {y₀ : t.HypDouble} (h : y₀ ∈ e.source) (h' : y₀ ∈ e'.source) :
    ∃ g : hypGn, ∀ᶠ y in 𝓝 y₀, e' y = g • e y := by
  obtain ⟨i, φ₀, δ, h1, h2, rfl⟩ := he
  obtain ⟨i', φ₀', δ', h1', h2', rfl⟩ := he'
  obtain ⟨k, hk⟩ := t.exists_dev_index y₀
  obtain ⟨g, hg, hev⟩ := t.compare i h1 h2 h k hk
  obtain ⟨g', hg', hev'⟩ := t.compare i' h1' h2' h' k hk
  refine ⟨hypGnOfLorentz (⟨g', hg'⟩ * (⟨g, hg⟩ : lorentz 2)⁻¹), ?_⟩
  filter_upwards [hev, hev'] with y hy hy'
  apply Subtype.ext
  rw [hypGn_smul_coe, hy', hy, hypGnOfLorentz_snEmb]
  congr 1
  show g' (t.devK k y) = g' (g.symm (g (t.devK k y)))
  rw [LinearEquiv.symm_apply_apply]

theorem mem_atlasChart_source {i : Fin 3} {φ₀ δ : ℝ} {hδα : δ ≤ 2 * t.α i / 4} {hδπ : δ ≤ π / 2}
    {y : t.HypDouble} :
    y ∈ (t.atlasChart i φ₀ δ hδα hδπ).source ↔
      y ∈ t.Uv i ∧ (t.Φ i).symm y ∈ HypPlaneCone.sector (2 * t.α i) φ₀ δ := by
  rw [atlasChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, Φ_target,
    mem_inter_iff, mem_preimage, HypPlaneCone.hypSectorChart_source]

theorem support_atlas : support t.atlas = (range t.vertex)ᶜ := by
  ext y
  rw [mem_support, mem_compl_iff, mem_range, not_exists]
  constructor
  · rintro ⟨e, ⟨i, φ₀, δ, h1, h2, rfl⟩, hy⟩ j rfl
    rw [mem_atlasChart_source] at hy
    obtain rfl := (t.vertex_mem_Uv_iff i j).1 hy.1
    rw [Φ_symm_vertex] at hy
    exact HypPlaneCone.apex_notMem_sector _ _ hy.2
  · intro hy
    obtain ⟨i, hi⟩ := t.exists_minkB_pos (t.fold_mem_T y)
    have hyt : y ∈ (t.Φ i).target := by rw [Φ_target]; exact hi
    set x := (t.Φ i).symm y
    have hxa : x ≠ HypPlaneCone.apex := fun h => hy i (by
      rw [← t.Φ_apex i, ← h]; exact (t.Φ i).right_inv hyt)
    have hr : 0 < HypPlaneCone.rad x := lt_of_le_of_ne (HypPlaneCone.rad_nonneg x)
      (fun h => hxa (HypPlaneCone.rad_eq_zero.1 h.symm))
    have hα := t.α_pos i
    have hδ : 0 < min (2 * t.α i / 4) (π / 2) := lt_min (by positivity) (by positivity)
    refine ⟨t.atlasChart i (angRep (2 * t.α i) (HypPlaneCone.dirOf x)) (min (2 * t.α i / 4) (π / 2))
      (min_le_left _ _) (min_le_right _ _), ⟨i, _, _, _, _, rfl⟩, ?_⟩
    rw [mem_atlasChart_source]
    exact ⟨hi, HypPlaneCone.mem_sector_self hr hδ⟩

theorem upper_atlas : ∀ e ∈ t.atlas, ∀ y ∈ e.source, e y ∈ hypUpper := by
  rintro _ ⟨i, φ₀, δ, h1, h2, rfl⟩ y -
  rw [atlasChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    HypPlaneCone.hypSectorChart_apply]
  exact hypPlaneEmb_fst_pos _

/-- **The double as a singular `(G_n, S_n)`-structure**, singular exactly at the three vertices. -/
def chartStructure : SingularChartStructure hypGn HypSn t.HypDouble where
  sing := range t.vertex
  atlas := t.atlas
  compatible _ he _ he' := symm_trans_mem_gxGroupoid fun _ hy => t.exists_smul_eq he he' hy.1 hy.2
  support_eq := t.support_atlas

theorem chartStructure_sing : t.chartStructure.sing = range t.vertex := rfl

/-- **The cone chart at `v_i` is an isomorphism onto the model cone of angle `2α_i`.** -/
theorem isIso_Φ_symm (i : Fin 3) :
    t.chartStructure.IsIso (hypConeStructure (2 * t.α i)) (t.Φ i).symm := by
  refine ⟨fun x hx => ?_, fun x hx _ e he hxe e' he' hxe' => ?_⟩
  · rw [OpenPartialHomeomorph.symm_source] at hx
    rw [hypConeStructure_sing, mem_singleton_iff, chartStructure_sing, mem_range]
    constructor
    · intro h
      exact ⟨i, by rw [← t.Φ_apex i, ← h]; exact (t.Φ i).right_inv hx⟩
    · rintro ⟨j, rfl⟩
      rw [Φ_target] at hx
      obtain rfl := (t.vertex_mem_Uv_iff i j).1 hx
      exact t.Φ_symm_vertex j
  · obtain ⟨φ₀, δ, h1, h2, rfl⟩ := he'
    have hmem : t.atlasChart i φ₀ δ h1 h2 ∈ t.atlas := ⟨i, φ₀, δ, h1, h2, rfl⟩
    have hxs : x ∈ (t.atlasChart i φ₀ δ h1 h2).source := by
      rw [atlasChart, OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxe'⟩
    exact t.exists_smul_eq he hmem hxe hxs

/-- **The double of a hyperbolic triangle as a hyperbolic cone surface of record**
(`GX.HypConeStructure`): the singular `(G_n, S_n)`-structure `chartStructure`, a cone chart of
angle `2α_i` at each vertex `v_i` (`Φ_i⁻¹`), every atlas chart in the upper sheet of `S_n`. -/
def coneStructure : HypConeStructure t.HypDouble where
  toSingularChartStructure := t.chartStructure
  cone p hp := by
    obtain ⟨i, rfl⟩ := hp
    exact ⟨2 * t.α i, inferInstance, (t.Φ i).symm, t.vertex_mem_Φ_target i, t.Φ_symm_vertex i,
      t.isIso_Φ_symm i⟩
  upper := t.upper_atlas

theorem coneStructure_sing : t.coneStructure.sing = range t.vertex := rfl

/-- **Each vertex is a cone point of angle `2α_i`**: the cone chart `Φ_i⁻¹`. -/
theorem isConePoint_vertex (i : Fin 3) :
    t.vertex i ∈ (t.Φ i).symm.source ∧ (t.Φ i).symm (t.vertex i) = HypPlaneCone.apex ∧
      t.coneStructure.toSingularChartStructure.IsIso (hypConeStructure (2 * t.α i)) (t.Φ i).symm :=
  ⟨t.vertex_mem_Φ_target i, t.Φ_symm_vertex i, t.isIso_Φ_symm i⟩

/-- **The cone angle at `v_i` is `2α_i`, and only `2α_i`**: every cone chart at `v_i` has angle
`2α_i` (`UnorientedHypConeStructure.coneAngle_unique`). -/
theorem coneAngle_vertex (i : Fin 3) {β : ℝ} [Fact (0 < β)]
    {φ : OpenPartialHomeomorph t.HypDouble (HypPlaneCone β)} (hp : t.vertex i ∈ φ.source)
    (hφ : φ (t.vertex i) = HypPlaneCone.apex)
    (hiso : t.coneStructure.toSingularChartStructure.IsIso (hypConeStructure β) φ) :
    β = 2 * t.α i :=
  (t.coneStructure.coneAngle_unique (t.isConePoint_vertex i).1 (t.isConePoint_vertex i).2.1
    (t.isConePoint_vertex i).2.2 hp hφ hiso).symm

end Structure

/-! ## 8. `M(D(t))`: three massive particles in a singular AdS spacetime -/

section Spacetime

variable (t : HypTriangle)

/-- **`M(D(t))` is a singular AdS spacetime** (the double is Hausdorff). -/
theorem isSingularAdSSpacetime_fuchsK :
    IsSingularAdSSpacetime (ℝ × t.HypDouble) t.coneStructure.fuchsK :=
  t.coneStructure.isSingularAdSSpacetime_fuchsK

/-- **`M(D(t))` is a particle structure.** -/
theorem fuchsK_isParticleStructure : t.coneStructure.fuchsK.IsParticleStructure :=
  t.coneStructure.fuchsK_isParticleStructure

/-- **The particle `ℝ × {v_i}` has cone angle `2α_i`**: every vertex reading of a point of it is
time-like of cone angle `2α_i`. -/
theorem fuchsK_coneAngle_vertex (i : Fin 3) (s : ℝ) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData}
    (h : t.coneStructure.fuchsK.IsSingLinePointVia (s, t.vertex i) Δ) :
    Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0 ∧ C.coneAngle = 2 * t.α i :=
  t.coneStructure.fuchsK_coneAngle (t.isConePoint_vertex i).1 (t.isConePoint_vertex i).2.1
    (t.isConePoint_vertex i).2.2 s h

/-- **The three particles are massive**: every cone angle `2α_i` is `< 2π`. -/
theorem fuchsK_isMassiveParticleStructure : t.coneStructure.fuchsK.IsMassiveParticleStructure := by
  rw [UnorientedHypConeStructure.fuchsK_isMassiveParticleStructure_iff]
  rintro p ⟨i, rfl⟩ β _ φ hp hφ hiso
  rw [t.coneAngle_vertex i hp hφ hiso]
  linarith [t.α_lt_pi i]

/-- **The singular lines of `M(D(t))` are the three lines `ℝ × {v_i}`.** -/
theorem fuchsK_sing : t.coneStructure.fuchsK.sing = univ ×ˢ range t.vertex := by
  ext ⟨s, p⟩
  exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨trivial, h.2⟩⟩

end Spacetime

end HypTriangle

/-! ## 9. The double of a hyperbolic triangle with angles `α_i` -/

/-- **A closed hyperbolic cone surface with three cone points** (`bbsrem:easy_construct_singular_hyperbolic`,
l.2232, the first closed instance of § 7): for angles `α_i > 0` with `α_0 + α_1 + α_2 < π`, a
compact Hausdorff space `S` homeomorphic to `𝕊²` carries a hyperbolic cone structure of record,
singular exactly at three distinct points `p_i`, each a cone point of angle `2α_i` (and of no other
angle); `M(S)` is a singular AdS spacetime and a massive particle structure, singular along the
three lines `ℝ × {p_i}`. -/
theorem exists_hypConeStructure_double (α : Fin 3 → ℝ) (hpos : ∀ i, 0 < α i)
    (hsum : α 0 + α 1 + α 2 < π) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (A : HypConeStructure S) (p : Fin 3 → S),
      Nonempty (S ≃ₜ Sph2) ∧ Injective p ∧ A.sing = range p ∧
      (∀ i, ∃ (_ : Fact (0 < 2 * α i)) (φ : OpenPartialHomeomorph S (HypPlaneCone (2 * α i))),
        p i ∈ φ.source ∧ φ (p i) = HypPlaneCone.apex ∧
          A.toSingularChartStructure.IsIso (hypConeStructure (2 * α i)) φ) ∧
      (∀ i (β : ℝ) (_ : Fact (0 < β)) (φ : OpenPartialHomeomorph S (HypPlaneCone β)),
        p i ∈ φ.source → φ (p i) = HypPlaneCone.apex →
          A.toSingularChartStructure.IsIso (hypConeStructure β) φ → β = 2 * α i) ∧
      IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧ A.fuchsK.IsParticleStructure ∧
      A.fuchsK.IsMassiveParticleStructure := by
  obtain ⟨t, rfl⟩ := exists_hypTriangle α hpos hsum
  exact ⟨t.HypDouble, inferInstance, inferInstance, inferInstance, t.coneStructure, t.vertex,
    ⟨t.homeoSph2⟩, t.vertex_injective, rfl,
    fun i => ⟨inferInstance, (t.Φ i).symm, t.isConePoint_vertex i⟩,
    fun i _ _ _ hp hφ hiso => t.coneAngle_vertex i hp hφ hiso,
    t.isSingularAdSSpacetime_fuchsK, t.fuchsK_isParticleStructure,
    t.fuchsK_isMassiveParticleStructure⟩

/-- **The instance `α = (π/4, π/4, π/4)`**: a hyperbolic cone sphere with three cone points of
angle `π/2`, and its spacetime `M` with three massive particles. -/
theorem exists_hypConeStructure_double_pi_div_four :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : CompactSpace S)
      (A : HypConeStructure S) (p : Fin 3 → S),
      Nonempty (S ≃ₜ Sph2) ∧ Injective p ∧ A.sing = range p ∧
      (∀ i, ∃ (_ : Fact (0 < 2 * (π / 4))) (φ : OpenPartialHomeomorph S (HypPlaneCone (2 * (π / 4)))),
        p i ∈ φ.source ∧ φ (p i) = HypPlaneCone.apex ∧
          A.toSingularChartStructure.IsIso (hypConeStructure (2 * (π / 4))) φ) ∧
      IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧ A.fuchsK.IsParticleStructure ∧
      A.fuchsK.IsMassiveParticleStructure := by
  obtain ⟨S, i1, i2, i3, A, p, h1, h2, h3, h4, -, h6, h7, h8⟩ :=
    exists_hypConeStructure_double (fun _ => π / 4) (fun _ => by positivity)
      (by linarith [Real.pi_pos])
  exact ⟨S, i1, i2, i3, A, p, h1, h2, h3, h4, h6, h7, h8⟩

end GX
