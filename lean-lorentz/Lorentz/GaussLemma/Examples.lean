import Lorentz.GaussLemma.Causal

/-!
# The radial function of Minkowski space and of a conformally flat metric

* `minkowski_isNormalNbhd`: `ℝ × F` is a normal neighbourhood of each of its points; `minkowski_radialSq`.
  An example derives `x ≪ y ↔ |y₂ - x₂| < y₁ - x₁` from `Metric.IsNormalNbhd.lt_iff`; the theorem is
  `minkowskiTime_lt_iff` (`Lorentz.GloballyHyperbolic`).
* `rindlerMetric`, the metric `e^{2x} (-dt² + dx²)` on `ℝ × ℝ`: `rindler_isNormalNbhd`, the plane is a normal
  neighbourhood of the origin; `rindler_radialSq`, the radial function is
  `(e^{x + t} - 1) (e^{x - t} - 1)`; `rindler_lt_iff`, `0 ≪ (t, x) ↔ |x| < t`.
* `rindler_gauss_by_hand`: the Gauss lemma for the explicit derivative of `exp`, by computation and without
  `Metric.gauss_lemma`; `rindler_gauss`: the instance of `Metric.gauss_lemma`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` a Hilbert space | ✓ carried, so that Minkowski space is strong |

## SCOPE (disclosed)

* `rindlerMetric` is flat: its `Γ` is not zero and its `exp` is not affine in the coordinates `(t, x)`, but
  its curvature is. It tests the formula, not the influence of the curvature.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem minkowski_expAt [CompleteSpace F] (x : ℝ × F) :
    (minkowski F).expAt x = fun v ↦ x + v := funext fun v ↦ (minkowski_exp x v).2

/-- In Minkowski space the translation `v ↦ x + v` is `exp_x`: the whole space is a normal neighbourhood
of `x`. -/
theorem minkowski_isNormalNbhd [CompleteSpace F] (x : ℝ × F) :
    (minkowski F).IsNormalNbhd x (Homeomorph.addLeft x).toOpenPartialHomeomorph where
  subset v _ := (minkowski_exp x v).1
  eqOn v _ := by rw [minkowski_expAt]; rfl
  mdifferentiableAt_symm q _ := by
    have h : DifferentiableAt ℝ (fun y : ℝ × F ↦ -x + y) q := by fun_prop
    exact h.mdifferentiableAt
  zero_mem := mem_univ _
  smul_mem _ _ _ _ := mem_univ _

/-- The radial function of Minkowski space is `-(t - t₀)² + |y - y₀|²`. -/
theorem minkowski_radialSq (x q : ℝ × F) :
    (minkowski F).radialSq x (Homeomorph.addLeft x).toOpenPartialHomeomorph q =
      -(q.1 - x.1) ^ 2 + ‖q.2 - x.2‖ ^ 2 := by
  change minkowskiForm F (-x + q) (-x + q) = _
  have h : -x + q = q - x := by abel
  rw [h, minkowskiForm_apply, real_inner_self_eq_norm_sq]
  simp only [Prod.fst_sub, Prod.snd_sub]
  ring

/-- **The chronology of Minkowski space**, from `Metric.IsNormalNbhd.lt_iff`: `x ≪ y` if and only if
`|y₂ - x₂| < y₁ - x₁`. -/
example [CompleteSpace F] (x y : ℝ × F) :
    (minkowskiTime F).causality.lt ⊤ x y ↔ ‖y.2 - x.2‖ < y.1 - x.1 := by
  have h := (minkowski_isNormalNbhd x).lt_iff (τ := minkowskiTime F) (V := ⊤) (y := y)
    (minkowski_isCkMetric F 2) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _) trivial
  rw [h]
  have h1 := minkowski_radialSq x y
  change minkowskiForm F (-x + y) (-x + y) = _ at h1
  change minkowskiForm F (-x + y) (-x + y) < 0 ∧ minkowskiForm F (1, 0) (-x + y) < 0 ↔ _
  rw [h1]
  have h2 : minkowskiForm F (1, 0) (-x + y) = -(y.1 - x.1) := by simp; ring
  rw [h2]
  have h3 := norm_nonneg (y.2 - x.2)
  constructor
  · rintro ⟨h4, h5⟩
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)
  · intro h4
    exact ⟨by nlinarith, by linarith⟩

end Minkowski

section Conformal

/-- The time orientation of `e^{2f} (-dt² + |dx|²)` by `∂_t`. -/
def conformalTime (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : ℝ × F → ℝ)
    (hf : Continuous f) : TimeOrientation (conformalMinkowski F f hf) where
  field _ := ((1, 0) : ℝ × F)
  continuous_field := (minkowskiTime F).continuous_field
  timelike x := mul_neg_of_pos_of_neg (Real.exp_pos _) ((minkowskiTime F).timelike x)

/-- The metric `e^{2x} (-dt² + dx²)`. -/
abbrev rindlerMetric : Metric (ℝ × ℝ) (ℝ × ℝ) := conformalMinkowski ℝ Prod.snd continuous_snd

/-- `exp` at the origin of `e^{2x} (-dt² + dx²)`, a diffeomorphism of the wedge `1 + w ± u > 0` onto the
plane, of inverse `(t, x) ↦ ((e^{x + t} - e^{x - t}) / 2, (e^{x + t} + e^{x - t}) / 2 - 1)`. -/
def rindlerExp : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun v := ((Real.log (1 + (v.2 + v.1)) - Real.log (1 + (v.2 - v.1))) / 2,
    (Real.log (1 + (v.2 + v.1)) + Real.log (1 + (v.2 - v.1))) / 2)
  invFun q := ((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2,
    (Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1)
  source := {v | 0 < 1 + (v.2 + v.1) ∧ 0 < 1 + (v.2 - v.1)}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' q _ := by
    have h1 := Real.exp_pos (q.2 + q.1)
    have h2 := Real.exp_pos (q.2 - q.1)
    constructor <;> dsimp only <;> linarith
  left_inv' v hv := by
    have h1 := Real.exp_log hv.1
    have h2 := Real.exp_log hv.2
    ext
    · dsimp only
      ring_nf at h1 h2 ⊢
      rw [h1, h2]; ring
    · dsimp only
      ring_nf at h1 h2 ⊢
      rw [h1, h2]; ring
  right_inv' q _ := by
    have h1 : 1 + ((Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1 +
      (Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2) = Real.exp (q.2 + q.1) := by ring
    have h2 : 1 + ((Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1 -
      (Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2) = Real.exp (q.2 - q.1) := by ring
    dsimp only
    rw [h1, h2, Real.log_exp, Real.log_exp]
    ext <;> dsimp only <;> ring
  open_source := by
    have h1 : Continuous fun v : ℝ × ℝ ↦ 1 + (v.2 + v.1) := by fun_prop
    have h2 : Continuous fun v : ℝ × ℝ ↦ 1 + (v.2 - v.1) := by fun_prop
    exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)
  open_target := isOpen_univ
  continuousOn_toFun := by
    have h1 : ContinuousOn (fun v : ℝ × ℝ ↦ Real.log (1 + (v.2 + v.1)))
        {v | 0 < 1 + (v.2 + v.1) ∧ 0 < 1 + (v.2 - v.1)} :=
      ContinuousOn.log (by fun_prop) fun v hv ↦ hv.1.ne'
    have h2 : ContinuousOn (fun v : ℝ × ℝ ↦ Real.log (1 + (v.2 - v.1)))
        {v | 0 < 1 + (v.2 + v.1) ∧ 0 < 1 + (v.2 - v.1)} :=
      ContinuousOn.log (by fun_prop) fun v hv ↦ hv.2.ne'
    exact ((h1.sub h2).div_const 2).prodMk ((h1.add h2).div_const 2)
  continuousOn_invFun := by fun_prop

theorem rindler_isCkMetric (n : ℕ∞ω) : rindlerMetric.IsCkMetric n :=
  conformalMinkowski_isCkMetric _ contDiff_snd

/-- **The whole plane is a normal neighbourhood of the origin** for `e^{2x} (-dt² + dx²)`. -/
theorem rindler_isNormalNbhd : rindlerMetric.IsNormalNbhd (0, 0) rindlerExp where
  subset v hv := (conformalMinkowski_exp hv.1 hv.2).1
  eqOn v hv := (conformalMinkowski_exp hv.1 hv.2).2.symm
  mdifferentiableAt_symm q _ := by
    have h : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ ((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2,
      (Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1)) q := by fun_prop
    exact h.mdifferentiableAt
  zero_mem := by constructor <;> norm_num
  smul_mem v hv t ht := by
    obtain ⟨h1, h2⟩ := hv
    obtain ⟨h3, h4⟩ := ht
    constructor
    · change 0 < 1 + (t * v.2 + t * v.1)
      nlinarith [mul_nonneg h3 h1.le]
    · change 0 < 1 + (t * v.2 - t * v.1)
      nlinarith [mul_nonneg h3 h2.le]

/-- The radial function at the origin of `e^{2x} (-dt² + dx²)`. -/
theorem rindler_radialSq (q : ℝ × ℝ) : rindlerMetric.radialSq (0, 0) rindlerExp q =
    (Real.exp (q.2 + q.1) - 1) * (Real.exp (q.2 - q.1) - 1) := by
  change Real.exp (2 * 0) * minkowskiForm ℝ (rindlerExp.symm q) (rindlerExp.symm q) = _
  rw [mul_zero, Real.exp_zero, one_mul, minkowskiForm_apply]
  change -((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2 *
    ((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2)) +
      ((Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1) *
        ((Real.exp (q.2 + q.1) + Real.exp (q.2 - q.1)) / 2 - 1) = _
  ring

/-- **The chronological future of the origin** for `e^{2x} (-dt² + dx²)`, from
`Metric.IsNormalNbhd.lt_iff`: it is the one of Minkowski space, as it must be for a conformal metric. -/
theorem rindler_lt_iff (q : ℝ × ℝ) :
    (conformalTime ℝ Prod.snd continuous_snd).causality.lt ⊤ (0, 0) q ↔ |q.2| < q.1 := by
  haveI : rindlerMetric.IsStrong := Metric.isStrong_of_finiteDimensional rindlerMetric
  have h := rindler_isNormalNbhd.lt_iff (τ := conformalTime ℝ Prod.snd continuous_snd) (V := ⊤) (y := q)
    (rindler_isCkMetric 2) (fun _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _) trivial
  rw [h]
  have h1 := rindler_radialSq q
  change rindlerMetric.form (0, 0) (rindlerExp.symm q) (rindlerExp.symm q) = _ at h1
  change rindlerMetric.form (0, 0) (rindlerExp.symm q) (rindlerExp.symm q) < 0 ∧
    Real.exp (2 * 0) * minkowskiForm ℝ (1, 0) (rindlerExp.symm q) < 0 ↔ _
  have h2 : Real.exp (2 * 0) * minkowskiForm ℝ (1, 0) (rindlerExp.symm q) =
      -((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2) := by
    rw [mul_zero, Real.exp_zero, one_mul, minkowskiForm_apply]
    change -(1 * ((Real.exp (q.2 + q.1) - Real.exp (q.2 - q.1)) / 2)) + inner ℝ (0 : ℝ) _ = _
    rw [inner_zero_left]; ring
  rw [h1, h2, abs_lt, mul_neg_iff]
  have h3 : 0 < Real.exp (q.2 + q.1) - 1 ↔ 0 < q.2 + q.1 := by
    rw [sub_pos, Real.one_lt_exp_iff]
  have h4 : Real.exp (q.2 - q.1) - 1 < 0 ↔ q.2 - q.1 < 0 := by
    rw [sub_neg, Real.exp_lt_one_iff]
  constructor
  · rintro ⟨h5 | h5, h6⟩
    · have := h3.1 h5.1; have := h4.1 h5.2
      constructor <;> linarith
    · linarith
  · rintro ⟨h5, h6⟩
    have h7 := h3.2 (by linarith); have h8 := h4.2 (by linarith)
    exact ⟨.inl ⟨h7, h8⟩, by linarith⟩

/-- The derivative of `exp` at the origin of `e^{2x} (-dt² + dx²)`: with `r = w + u`, `s = w - u` the two
null components, `dr ↦ dr / (1 + r)` and `ds ↦ ds / (1 + s)`. -/
theorem rindler_fderiv_expAt {v : ℝ × ℝ} (hv : v ∈ rindlerExp.source) (a : ℝ × ℝ) :
    fderiv ℝ (rindlerMetric.expAt (0, 0)) v a =
      (((a.2 + a.1) / (1 + (v.2 + v.1)) - (a.2 - a.1) / (1 + (v.2 - v.1))) / 2,
        ((a.2 + a.1) / (1 + (v.2 + v.1)) + (a.2 - a.1) / (1 + (v.2 - v.1))) / 2) := by
  have h0 : rindlerMetric.expAt (0, 0) =ᶠ[𝓝 v] rindlerExp :=
    eventually_of_mem (rindlerExp.open_source.mem_nhds hv) fun u hu ↦ (rindler_isNormalNbhd.eqOn hu).symm
  have h1 : HasFDerivAt (fun v : ℝ × ℝ ↦ 1 + (v.2 + v.1)) (.snd ℝ ℝ ℝ + .fst ℝ ℝ ℝ) v :=
    (hasFDerivAt_snd.add hasFDerivAt_fst).const_add 1
  have h2 : HasFDerivAt (fun v : ℝ × ℝ ↦ 1 + (v.2 - v.1)) (.snd ℝ ℝ ℝ - .fst ℝ ℝ ℝ) v :=
    (hasFDerivAt_snd.sub hasFDerivAt_fst).const_add 1
  have h3 := h1.log hv.1.ne'
  have h4 := h2.log hv.2.ne'
  have h5 := ((h3.sub h4).mul_const (1 / 2 : ℝ)).prodMk ((h3.add h4).mul_const (1 / 2 : ℝ))
  have h6 : HasFDerivAt rindlerExp _ v := h5.congr_of_eventuallyEq (.of_forall fun v ↦ by
    change ((Real.log _ - Real.log _) / 2, (Real.log _ + Real.log _) / 2) = _
    ext <;> simp <;> ring)
  rw [h0.fderiv_eq, h6.fderiv]
  ext
  · simp; ring
  · simp; ring

/-- **The Gauss lemma, checked by hand** for `e^{2x} (-dt² + dx²)` at the origin, where `Γ ≠ 0` and `exp` is
not affine: the explicit derivative of `exp` satisfies it. `Metric.gauss_lemma` is not used. -/
theorem rindler_gauss_by_hand {v : ℝ × ℝ} (hv : v ∈ rindlerExp.source) (a : ℝ × ℝ) :
    rindlerMetric.form (rindlerExp v) (fderiv ℝ (rindlerMetric.expAt (0, 0)) v v)
      (fderiv ℝ (rindlerMetric.expAt (0, 0)) v a) =
      rindlerMetric.form (0, 0) v a := by
  have hr : 0 < 1 + (v.2 + v.1) := hv.1
  have hs : 0 < 1 + (v.2 - v.1) := hv.2
  have h1 : Real.exp (2 * (rindlerExp v).2) = (1 + (v.2 + v.1)) * (1 + (v.2 - v.1)) := by
    change Real.exp (2 * ((Real.log (1 + (v.2 + v.1)) + Real.log (1 + (v.2 - v.1))) / 2)) = _
    rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_add, Real.exp_log hr, Real.exp_log hs]
  change Real.exp (2 * (rindlerExp v).2) * minkowskiForm ℝ _ _ = Real.exp (2 * 0) * minkowskiForm ℝ _ _
  rw [h1, rindler_fderiv_expAt hv, rindler_fderiv_expAt hv]
  simp only [minkowskiForm_apply, mul_zero, Real.exp_zero, one_mul, RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-- The same as an instance of `Metric.gauss_lemma`. -/
theorem rindler_gauss {v : ℝ × ℝ} (hv : v ∈ rindlerExp.source) (a : ℝ × ℝ) :
    rindlerMetric.form (rindlerMetric.expAt (0, 0) v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (rindlerMetric.expAt (0, 0)) v v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (rindlerMetric.expAt (0, 0)) v a) = rindlerMetric.form (0, 0) v a :=
  haveI : rindlerMetric.IsStrong := Metric.isStrong_of_finiteDimensional rindlerMetric
  Metric.gauss_lemma (rindler_isCkMetric 2) (rindler_isNormalNbhd.subset hv) a

end Conformal

end Lorentz
