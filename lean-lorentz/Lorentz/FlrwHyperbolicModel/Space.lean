import Lorentz.FlrwCausal
import Lorentz.FlrwOneConnected

/-!
# Hyperbolic space, as a vector space with `|dx|² - (x·dx)²/(1 + |x|²)`

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

`V` is a real inner product space; `ℍ^d` is the case `V = ℝ^d`. The model is the **hyperboloid** `{(X₀, x) : X₀² = 1 + |x|², X₀ > 0}` of Minkowski space `ℝ × V`, read in its one global chart `x ↦ (√(1 + |x|²), x)`.

* `hypMetric V`: the metric, analytic (mathlib's `Bundle.ContMDiffRiemannianMetric`). `hypForm_eq_minkowskiForm`: it is induced by Minkowski space on the hyperboloid (`range_hypPoint`).
* `hypCosh x y = √(1 + |x|²) √(1 + |y|²) - x·y`, minus the Minkowski product of the two points: `≥ 1`, and `= 1` for `x = y` only.
* `norm_sq_le_hypForm`, `hypForm_le_norm_sq`: `|b|²/(1 + |x|²) ≤ h_x(b, b) ≤ |b|²`. `hypRoot x`: a linear map with `|T_x b|² = h_x(b, b)`, which gives the triangle and Cauchy–Schwarz inequalities.

**Why this model.** The manifold is `ℝ^d`, as printed (`:86`), with one chart; the map to the light cone is `(t, x) ↦ ρ(t) (√(1 + |x|²), x)`, with no denominator and no boundary at a finite distance as in the ball;
the ray in the direction `ω` is `r ↦ sinh(r) ω`, so the limits of `u` and `ω` in Proposition 3.8 are limits in Minkowski space; the isometries are the Lorentz maps.

## Hypothesis checklist

| paper | here |
|---|---|
| `M_{-1} = ℝ^d` with `dr² + sinh²(r) g_{S^{d-1}}` around any point (`:84–110`) | ✓ `FlrwHyperbolicModel.Geometry`, by polar coordinates and boosts |
| `d` finite | ⚠ weakened: any inner product space, complete or not |

## SCOPE (disclosed)

* That the sectional curvature is `-1` and that the metric is complete is not proved. (1.1) is proved around every point, and it determines the metric: the polar coordinates cover all points but one, and the metric is continuous.
* That `hypCosh` is `cosh` of the Riemannian distance is not proved as a statement on lengths; `hypCosh_hypPolarMap` gives it in polar coordinates, as `cosh r`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The hyperboloid as a graph over `V` -/

/-- The height `√(1 + |x|²)` of the hyperboloid over `x`. For `V = ℝ^d` it is `Causal.Flat.hyperboloid d x` of lean-causal (`Causal.Flat.Achronal`). -/
def hypW {V : Type w} [NormedAddCommGroup V] (x : V) : ℝ := √(1 + ‖x‖ ^ 2)

omit [InnerProductSpace ℝ V] in
theorem hypW_sq (x : V) : hypW x ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)

omit [InnerProductSpace ℝ V] in
theorem one_le_hypW (x : V) : 1 ≤ hypW x := by
  rw [hypW, Real.one_le_sqrt]; nlinarith [sq_nonneg ‖x‖]

omit [InnerProductSpace ℝ V] in
theorem hypW_pos (x : V) : 0 < hypW x := zero_lt_one.trans_le (one_le_hypW x)

omit [InnerProductSpace ℝ V] in
theorem norm_lt_hypW (x : V) : ‖x‖ < hypW x := by
  refine lt_of_pow_lt_pow_left₀ 2 (hypW_pos x).le ?_
  rw [hypW_sq]; linarith

omit [InnerProductSpace ℝ V] in
@[simp] theorem hypW_zero : hypW (0 : V) = 1 := by simp [hypW]

omit [InnerProductSpace ℝ V] in
@[simp] theorem hypW_neg (x : V) : hypW (-x) = hypW x := by simp [hypW]

theorem contDiff_hypW {n : ℕ∞ω} : ContDiff ℝ n (hypW (V := V)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x ↦ by positivity

theorem hasFDerivAt_hypW (x : V) : HasFDerivAt (hypW (V := V)) ((hypW x)⁻¹ • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun x : V ↦ 1 + ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).congr_fderiv (by ext v; simp)
  refine (h1.sqrt (by positivity)).congr_fderiv ?_
  ext v
  have := (hypW_pos x).ne'
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  change 1 / (2 * hypW x) * (2 * inner ℝ x v) = _
  field_simp

/-- The point `(√(1 + |x|²), x)` of the hyperboloid. -/
def hypPoint (x : V) : ℝ × V := (hypW x, x)

/-- Its differential `b ↦ (x·b/√(1 + |x|²), b)`. -/
def hypTan (x : V) : V →L[ℝ] ℝ × V := ((hypW x)⁻¹ • innerSL ℝ x).prod (ContinuousLinearMap.id ℝ V)

@[simp] theorem hypTan_apply (x b : V) : hypTan x b = ((hypW x)⁻¹ * inner ℝ x b, b) := rfl

theorem hasFDerivAt_hypPoint (x : V) : HasFDerivAt (hypPoint (V := V)) (hypTan x) x := (hasFDerivAt_hypW x).prodMk (hasFDerivAt_id x)

theorem contDiff_hypPoint {n : ℕ∞ω} : ContDiff ℝ n (hypPoint (V := V)) := contDiff_hypW.prodMk contDiff_id

/-- **The points `(√(1 + |x|²), x)` are the future unit timelike vectors of Minkowski space.** -/
theorem range_hypPoint : range (hypPoint (V := V)) = {X | 0 < X.1 ∧ minkowskiForm V X X = -1} := by
  ext ⟨t, x⟩
  simp only [mem_range, mem_setOf_eq, minkowskiForm_apply, real_inner_self_eq_norm_sq]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hy
    refine ⟨hypW_pos y, ?_⟩
    change -(hypW y * hypW y) + ‖y‖ ^ 2 = -1
    rw [← sq, hypW_sq]; ring
  · rintro ⟨h0, h1⟩
    refine ⟨x, Prod.ext ?_ rfl⟩
    change √(1 + ‖x‖ ^ 2) = t
    rw [show 1 + ‖x‖ ^ 2 = t ^ 2 by linarith [sq t], Real.sqrt_sq h0.le]

/-! ### The metric -/

/-- **The metric of hyperbolic space** at `x`: `|b|² - (x·b)²/(1 + |x|²)`. -/
def hypForm (x : V) : V →L[ℝ] V →L[ℝ] ℝ := innerForm V - (1 + ‖x‖ ^ 2)⁻¹ • (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem hypForm_apply (x b c : V) : hypForm x b c = inner ℝ b c - inner ℝ x b * inner ℝ x c / (1 + ‖x‖ ^ 2) := by
  simp only [hypForm, sub_apply, smul_apply, innerForm_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **It is the metric induced by Minkowski space on the hyperboloid.** -/
theorem hypForm_eq_minkowskiForm (x b c : V) : hypForm x b c = minkowskiForm V (hypTan x b) (hypTan x c) := by
  have h := (hypW_pos x).ne'
  rw [hypForm_apply, minkowskiForm_apply, ← hypW_sq]
  simp only [hypTan_apply]
  field_simp
  ring

/-- `(1 + |x|²)⁻¹ |b|² ≤ h_x(b, b)`. -/
theorem norm_sq_le_hypForm (x b : V) : ‖b‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ hypForm x b b := by
  have h0 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [hypForm_apply, real_inner_self_eq_norm_sq, div_le_iff₀ h0, sub_mul, div_mul_cancel₀ _ h0.ne']
  have h1 := abs_real_inner_le_norm x b
  have h2 : inner ℝ x b * inner ℝ x b ≤ (‖x‖ * ‖b‖) ^ 2 := by
    rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

/-- `h_x(b, b) ≤ |b|²`. -/
theorem hypForm_le_norm_sq (x b : V) : hypForm x b b ≤ ‖b‖ ^ 2 := by
  rw [hypForm_apply, real_inner_self_eq_norm_sq]
  have : 0 ≤ inner ℝ x b * inner ℝ x b / (1 + ‖x‖ ^ 2) := div_nonneg (mul_self_nonneg _) (by positivity)
  linarith

theorem hypForm_symm (x b c : V) : hypForm x b c = hypForm x c b := by
  rw [hypForm_apply, hypForm_apply, real_inner_comm, mul_comm (inner ℝ x b)]

theorem hypForm_pos (x : V) {b : V} (hb : b ≠ 0) : 0 < hypForm x b b :=
  (div_pos (pow_pos (norm_pos_iff.2 hb) 2) (by positivity)).trans_le (norm_sq_le_hypForm x b)

theorem contDiff_hypForm {n : ℕ∞ω} : ContDiff ℝ n (hypForm (V := V)) := by
  have h1 : ContDiff ℝ n fun x : V ↦ innerSL ℝ x := (innerSL ℝ (E := V)).contDiff
  have h2 : ContDiff ℝ n fun x : V ↦ (1 + ‖x‖ ^ 2)⁻¹ := (contDiff_const.add (contDiff_norm_sq ℝ)).inv fun x ↦ by positivity
  exact contDiff_const.sub (h2.smul (h1.smulRight h1))

/-- The same as a field of forms on the tangent spaces. -/
def hypField (x : V) : TangentSpace 𝓘(ℝ, V) x →L[ℝ] TangentSpace 𝓘(ℝ, V) x →L[ℝ] ℝ := (hypForm x : V →L[ℝ] V →L[ℝ] ℝ)

theorem isCkForm_hypField (n : ℕ∞ω) : IsCkForm (E := V) (B := V) hypField n := fun x ↦
  (contMDiffAt_formSection_model (hypForm (V := V)) n x).2 contDiff_hypForm.contDiffAt

variable (V) in
/-- **Hyperbolic space**: the vector space `V` with the metric `|dx|² - (x·dx)²/(1 + |x|²)`, analytic. For `ℍ^d` take `V = EuclideanSpace ℝ (Fin d)`. -/
def hypMetric : ContMDiffRiemannianMetric 𝓘(ℝ, V) ω V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) where
  inner := hypField
  symm x b c := hypForm_symm (V := V) x b c
  pos x _ hb := hypForm_pos (V := V) x hb
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {b : V | hypForm x b b < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ V (1 + ‖x‖ ^ 2)).subset fun b hb ↦ mem_ball_zero_iff.2 ?_
    have h0 : 1 ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have h1 := (div_lt_iff₀ (zero_lt_one.trans_le h0)).1 ((norm_sq_le_hypForm x b).trans_lt hb)
    nlinarith [norm_nonneg b]
  contMDiff := isCkForm_hypField ω

theorem hypMetric_formAt (x : V) : formAt (hypMetric V).inner x = hypForm x := rfl

theorem isCkForm_hypMetric (n : ℕ∞ω) : IsCkForm (hypMetric V).inner n := isCkForm_hypField n

/-! ### `cosh` of the distance -/

/-- `C(x, y) = √(1 + |x|²) √(1 + |y|²) - x·y`, minus the Minkowski product of the points of the hyperboloid: `cosh` of the distance. -/
def hypCosh (x y : V) : ℝ := hypW x * hypW y - inner ℝ x y

theorem hypCosh_eq (x y : V) : hypCosh x y = -minkowskiForm V (hypPoint x) (hypPoint y) := by
  rw [minkowskiForm_apply]; simp only [hypPoint, hypCosh]; ring

theorem hypCosh_comm (x y : V) : hypCosh x y = hypCosh y x := by rw [hypCosh, hypCosh, real_inner_comm, mul_comm]

@[simp] theorem hypCosh_self (x : V) : hypCosh x x = 1 := by
  rw [hypCosh, ← sq, hypW_sq, real_inner_self_eq_norm_sq]; ring

@[simp] theorem hypCosh_zero_left (x : V) : hypCosh 0 x = hypW x := by simp [hypCosh]

/-- `h_x(b, y - C x) = -(dι_x b)·ι(y)`: the component of `ι(y)` orthogonal to `ι(x)`. -/
theorem hypForm_sub_smul (x y b : V) : hypForm x b (y - hypCosh x y • x) = minkowskiForm V (hypTan x b) (hypPoint y) := by
  have h := (hypW_pos x).ne'
  have h2 := hypW_sq x
  have h3 : ‖x‖ ^ 2 = hypW x ^ 2 - 1 := by linarith
  rw [hypForm_apply, minkowskiForm_apply, ← hypW_sq, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, h3, real_inner_comm x b]
  simp only [hypTan_apply, hypPoint, hypCosh]
  field_simp
  ring

/-- Its square is `C² - 1`. -/
theorem hypForm_sub_smul_self (x y : V) : hypForm x (y - hypCosh x y • x) (y - hypCosh x y • x) = hypCosh x y ^ 2 - 1 := by
  have h := (hypW_pos x).ne'
  have h3 : ‖x‖ ^ 2 = hypW x ^ 2 - 1 := by linarith [hypW_sq x]
  have h4 : ‖y‖ ^ 2 = hypW y ^ 2 - 1 := by linarith [hypW_sq y]
  rw [hypForm_sub_smul, minkowskiForm_apply]
  simp only [hypTan_apply, hypPoint, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq, h3, h4, hypCosh]
  simp only [conj_trivial]
  field_simp
  ring

theorem one_le_hypCosh (x y : V) : 1 ≤ hypCosh x y := by
  have h1 : 0 ≤ hypForm x (y - hypCosh x y • x) (y - hypCosh x y • x) := (div_nonneg (by positivity) (by positivity)).trans (norm_sq_le_hypForm x _)
  rw [hypForm_sub_smul_self] at h1
  have h2 : 0 < hypCosh x y := by
    have := real_inner_le_norm x y
    have h3 := mul_lt_mul'' (norm_lt_hypW x) (norm_lt_hypW y) (norm_nonneg _) (norm_nonneg _)
    rw [hypCosh]; linarith
  nlinarith

/-- `C(x, y) = 1` for `x = y` only. -/
theorem hypCosh_eq_one_iff {x y : V} : hypCosh x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hypCosh_self x⟩
  have h1 := hypForm_sub_smul_self x y
  rw [h] at h1
  by_contra hne
  have := hypForm_pos x (b := y - (1 : ℝ) • x) (by rw [one_smul]; exact sub_ne_zero.2 (Ne.symm hne))
  rw [h1] at this
  norm_num at this

/-! ### A square root of the metric, and Cauchy–Schwarz -/

/-- A linear map with `|T_x b|² = h_x(b, b)`. -/
def hypRoot (x : V) : V →ₗ[ℝ] V := LinearMap.id - ((hypW x * (1 + hypW x))⁻¹ • (innerSL ℝ x : V →L[ℝ] ℝ).toLinearMap).smulRight x

theorem hypRoot_apply (x b : V) : hypRoot x b = b - ((hypW x * (1 + hypW x))⁻¹ * inner ℝ x b) • x := by
  simp [hypRoot]

theorem inner_hypRoot (x b c : V) : inner ℝ (hypRoot x b) (hypRoot x c) = hypForm x b c := by
  have h := hypW_pos x
  have h0 : 1 + hypW x ≠ 0 := by positivity
  have h' := h.ne'
  have h3 : ‖x‖ ^ 2 = hypW x ^ 2 - 1 := by linarith [hypW_sq x]
  rw [hypForm_apply, ← hypW_sq, hypRoot_apply, hypRoot_apply]
  simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq, h3, conj_trivial, real_inner_comm b x]
  field_simp
  ring

theorem norm_hypRoot_sq (x b : V) : ‖hypRoot x b‖ ^ 2 = hypForm x b b := by rw [← real_inner_self_eq_norm_sq, inner_hypRoot]

theorem hypForm_mul_self_le (x b c : V) : hypForm x b c ^ 2 ≤ hypForm x b b * hypForm x c c := by
  rw [← inner_hypRoot, ← norm_hypRoot_sq, ← norm_hypRoot_sq, ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end WarpedProduct

end Lorentz
