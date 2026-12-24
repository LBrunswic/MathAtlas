import Lorentz.FlrwHyperbolicModel.Space

/-!
# Hyperbolic space in polar normal coordinates, and its isometries

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 5. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (`:84–110`) The metric in polar normal coordinates is given by […] dr² + sinh²(r) g_{S^{d-1}} for K = -1 […] around any point in M_K

* **`hypForm_hypPolarMap`**: `(r, ω) ↦ sinh(r) ω` pulls `hypMetric V` back to `dr² + sinh²(r) g_{S^{d-1}}`; `hypPolar`: it is a diffeomorphism of `]0, ∞[ × S^{d-1}` onto `ℍ^d ∖ {0}`.
* **`hypForm_hypPolarMap_at`**: the same around any point `p`, by the isometry `hypTrans p`.
* `hypTransDiffeo p`, **`hypForm_hypTrans`**: `x ↦ x + (√(1 + |x|²) + p·x/(1 + √(1 + |p|²))) p` is an analytic isometry that takes `0` to `p`. It is the Lorentz map `boost p` read on the hyperboloid (`boost_hypPoint`), and keeps
  `hypCosh` (`hypCosh_hypTrans`).
* `hypDir p x`: the coordinate `ω` of `x` around `p` (`hypDir_hypPolarMap`); `hypDir 0 x = ‖x‖⁻¹ • x`.
* `hypCosh_hypPolarMap`: `C(p, q) = cosh r`, `r` the radial coordinate of `q` around `p`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g_{S^{d-1}}` the round metric | ✓ `roundMetric V n`, of the unit sphere of `V`, `dim V = n + 1 = d` |
| `d ≥ 1` | ✓ |
| `r` from zero to infinity | ✓ `0 < r`; `r = 0` is the point `p` |

## SCOPE (disclosed)

* That `r` is the Riemannian distance to `p`, and that the rays are geodesics, is not proved.
* The maps `hypTrans p` and the linear isometries of `V` generate all the isometries; this is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The boosts -/

/-- The Lorentz boost of `ℝ × V` that takes `(1, 0)` to `(√(1 + |p|²), p)`. For `V = ℝ` it is `Lorentz.boost (√(1 + p²)) p` (`Lorentz.IsometryRigid.Examples`). -/
def boost (p : V) : ℝ × V →L[ℝ] ℝ × V :=
  (hypW p • ContinuousLinearMap.fst ℝ ℝ V + (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ V)).prod
    (ContinuousLinearMap.snd ℝ ℝ V + (ContinuousLinearMap.fst ℝ ℝ V + (1 + hypW p)⁻¹ • (innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ V)).smulRight p)

theorem boost_apply (p : V) (X : ℝ × V) : boost p X = (hypW p * X.1 + inner ℝ p X.2, X.2 + (X.1 + (1 + hypW p)⁻¹ * inner ℝ p X.2) • p) := rfl

theorem minkowskiForm_boost (p : V) (X Y : ℝ × V) : minkowskiForm V (boost p X) (boost p Y) = minkowskiForm V X Y := by
  have h0 : 1 + hypW p ≠ 0 := by have := hypW_pos p; positivity
  have h2 : ‖p‖ ^ 2 = hypW p ^ 2 - 1 := by linarith [hypW_sq p]
  simp only [minkowskiForm_apply, boost_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, h2, real_inner_comm p X.2]
  field_simp
  ring

theorem boost_neg_boost (p : V) (X : ℝ × V) : boost (-p) (boost p X) = X := by
  have h0 : 1 + hypW p ≠ 0 := by have := hypW_pos p; positivity
  have h2 : ‖p‖ ^ 2 = hypW p ^ 2 - 1 := by linarith [hypW_sq p]
  simp only [boost_apply, hypW_neg, inner_neg_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h2]
  refine Prod.ext ?_ ?_
  · field_simp
    ring
  · rw [smul_neg, ← sub_eq_add_neg, add_sub_assoc, ← sub_smul]
    convert add_zero X.2 using 2
    convert zero_smul ℝ p using 2
    field_simp
    ring

/-- The isometry `x ↦ x + (√(1 + |x|²) + p·x/(1 + √(1 + |p|²))) p` of hyperbolic space, which takes `0` to `p`. -/
def hypTrans (p x : V) : V := (boost p (hypPoint x)).2

theorem boost_hypPoint (p x : V) : boost p (hypPoint x) = hypPoint (hypTrans p x) := by
  have h1 : boost p (hypPoint x) ∈ range (hypPoint (V := V)) := by
    rw [range_hypPoint]
    refine ⟨?_, ?_⟩
    · change 0 < hypW p * hypW x + inner ℝ p x
      have h2 := (abs_le.1 (abs_real_inner_le_norm p x)).1
      have h3 := mul_lt_mul'' (norm_lt_hypW p) (norm_lt_hypW x) (norm_nonneg _) (norm_nonneg _)
      linarith
    · rw [minkowskiForm_boost]; linarith [hypCosh_eq x x, hypCosh_self x]
  obtain ⟨y, hy⟩ := h1
  rw [hypTrans, ← hy]; rfl

@[simp] theorem hypTrans_zero (p : V) : hypTrans p 0 = p := by
  simp [hypTrans, boost_apply, hypPoint]

theorem hypTrans_neg_hypTrans (p x : V) : hypTrans (-p) (hypTrans p x) = x := by
  change (boost (-p) (hypPoint (hypTrans p x))).2 = x
  rw [← boost_hypPoint, boost_neg_boost]; rfl

theorem contDiff_hypTrans {n : ℕ∞ω} (p : V) : ContDiff ℝ n (hypTrans p) := contDiff_snd.comp ((boost p).contDiff.comp contDiff_hypPoint)

/-- `hypTrans p` as an analytic diffeomorphism. -/
def hypTransDiffeo (p : V) : V ≃ₘ^ω⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V where
  toFun := hypTrans p
  invFun := hypTrans (-p)
  left_inv := hypTrans_neg_hypTrans p
  right_inv x := by have := hypTrans_neg_hypTrans (-p) x; rwa [neg_neg] at this
  contMDiff_toFun := (contDiff_hypTrans p).contMDiff
  contMDiff_invFun := (contDiff_hypTrans (-p)).contMDiff

theorem hasFDerivAt_hypTrans (p x : V) : HasFDerivAt (hypTrans p) (((ContinuousLinearMap.snd ℝ ℝ V).comp (boost p)).comp (hypTan x)) x :=
  ((ContinuousLinearMap.snd ℝ ℝ V).comp (boost p)).hasFDerivAt.comp x (hasFDerivAt_hypPoint x)

/-- **`hypTrans p` is an isometry of hyperbolic space**, so the isometries act transitively. -/
theorem hypForm_hypTrans (p x b c : V) : hypForm (hypTrans p x) (fderiv ℝ (hypTrans p) x b) (fderiv ℝ (hypTrans p) x c) = hypForm x b c := by
  have h1 : (hypTan (hypTrans p x)).comp (fderiv ℝ (hypTrans p) x) = (boost p).comp (hypTan x) := by
    have d1 := (hasFDerivAt_hypPoint (hypTrans p x)).comp x (hasFDerivAt_hypTrans p x)
    have d2 := (boost p).hasFDerivAt.comp x (hasFDerivAt_hypPoint x)
    rw [(hasFDerivAt_hypTrans p x).fderiv]
    refine d1.unique (d2.congr_of_eventuallyEq (.of_forall fun y ↦ (boost_hypPoint p y).symm))
  have h2 := fun b ↦ congrArg (fun L : V →L[ℝ] ℝ × V ↦ L b) h1
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [hypForm_eq_minkowskiForm, h2, h2, minkowskiForm_boost, ← hypForm_eq_minkowskiForm]

theorem hypCosh_hypTrans (p x y : V) : hypCosh (hypTrans p x) (hypTrans p y) = hypCosh x y := by
  rw [hypCosh_eq, ← boost_hypPoint, ← boost_hypPoint, minkowskiForm_boost, hypCosh_eq]

/-! ### Polar normal coordinates -/

section Polar

variable {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- The map `(r, ω) ↦ sinh(r) ω`. -/
def hypPolarMap (z : posLine × Metric.sphere (0 : V) 1) : V := Real.sinh z.1 • (z.2 : V)

variable (V n) in
/-- **Polar coordinates**: `]0, ∞[ × S^{d-1}` is diffeomorphic to `ℍ^d ∖ {0}` by `(r, ω) ↦ sinh(r) ω`. -/
def hypPolar : (posLine × Metric.sphere (0 : V) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)), 𝓘(ℝ, V)⟯ (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens V) where
  toFun z := ⟨hypPolarMap z, smul_ne_zero (Real.sinh_pos_iff.2 z.1.2).ne' (ne_zero_of_mem_unit_sphere z.2)⟩
  invFun x := (⟨Real.arsinh ‖x.1‖, Real.arsinh_pos_iff.2 (norm_pos_iff.2 x.2)⟩, ⟨‖x.1‖⁻¹ • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)]⟩)
  left_inv z := by
    have h1 : 0 < Real.sinh z.1 := Real.sinh_pos_iff.2 z.1.2
    have h2 : ‖hypPolarMap z‖ = Real.sinh z.1 := by
      rw [hypPolarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h1.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Real.arsinh ‖hypPolarMap z‖ = z.1
      rw [h2, Real.arsinh_sinh]
    · change ‖hypPolarMap z‖⁻¹ • (Real.sinh z.1 • (z.2 : V)) = z.2
      rw [h2, inv_smul_smul₀ h1.ne']
  right_inv x := by
    refine Subtype.ext ?_
    change Real.sinh (Real.arsinh ‖x.1‖) • (‖x.1‖⁻¹ • x.1) = x.1
    rw [Real.sinh_arsinh, smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]
  contMDiff_toFun z := by
    refine contMDiffAt_opens_val_comp_iff.1 ?_
    have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ fun z : posLine × Metric.sphere (0 : V) 1 ↦ Real.sinh z.1 :=
      (Real.contDiff_sinh.contMDiff.comp contMDiff_subtype_val).comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) ∞ fun z : posLine × Metric.sphere (0 : V) 1 ↦ (z.2 : V) := contMDiff_coe_sphere.comp contMDiff_snd
    exact (h1.smul h2) z
  contMDiff_invFun := by
    have hv : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (Subtype.val : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : Opens V) → V) := contMDiff_subtype_val
    refine contMDiff_prodMk (fun x ↦ contMDiffAt_opens_val_comp_iff.1 ?_) (ContMDiff.codRestrict_sphere (fun x ↦ ?_) _)
    · exact (Real.contDiff_arsinh.contDiffAt.comp x.1 (contDiffAt_norm ℝ x.2)).contMDiffAt.comp x (hv x)
    · exact (((contDiffAt_norm ℝ x.2).inv (norm_ne_zero_iff.2 x.2)).smul contDiffAt_id).contMDiffAt.comp x (hv x)

/-- The differential of `(r, ω) ↦ sinh(r) ω`. -/
theorem mfderiv_hypPolarMap (z : posLine × Metric.sphere (0 : V) 1) (v : ℝ × EuclideanSpace ℝ (Fin n)) :
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (hypPolarMap (V := V)) z v : V) =
      (Real.cosh z.1 * v.1) • (z.2 : V) + Real.sinh z.1 • diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) z.2 v.2 := by
  have h1 : HasFDerivAt (fun y : ℝ × V ↦ Real.sinh y.1 • y.2) _ (z.1.1, (z.2 : V)) :=
    HasFDerivAt.fun_smul (HasFDerivAt.comp (g := Real.sinh) (f := (Prod.fst : ℝ × V → ℝ)) (z.1.1, (z.2 : V)) (Real.hasDerivAt_sinh z.1).hasFDerivAt hasFDerivAt_fst) hasFDerivAt_snd
  have h2 := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := posLine)).mdifferentiable one_ne_zero z.1).hasMFDerivAt
  have h2' : HasMFDerivAt (𝓡 n) 𝓘(ℝ, V) (Subtype.val : Metric.sphere (0 : V) 1 → V) z.2 _ := ((contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero z.2).hasMFDerivAt
  have h3 := hasMFDerivAt_prodMk_space (h2.comp z (hasMFDerivAt_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin n)) z)) (h2'.comp z (hasMFDerivAt_snd (E := ℝ) (E' := EuclideanSpace ℝ (Fin n)) z))
  have h4 := (HasMFDerivAt.comp z h1.hasMFDerivAt h3).mfderiv
  refine (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] V ↦ L v) h4).trans ?_
  have key : ∀ s : ℝ, s = v.1 → ∀ X : V, Real.sinh z.1 • X + (s • Real.cosh z.1) • (z.2 : V) = (Real.cosh z.1 * v.1) • (z.2 : V) + Real.sinh z.1 • X := by
    rintro _ rfl X; rw [add_comm, smul_eq_mul, mul_comm v.1]
  exact key _ (mfderiv_opens_val posLine z.1 v.1) _

/-- The position is orthogonal to the tangent vectors of the sphere. -/
theorem inner_diffAt_sphere (q : Metric.sphere (0 : V) 1) (b : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (q : V) (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q b) = 0 := by
  have h : diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q b ∈ (ℝ ∙ (q : V))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := n) q]; exact ⟨b, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

/-- **(1.1) for `K = -1`**: in the coordinates `(r, ω)` the metric is `dr² + sinh²(r) g_{S^{d-1}}`. -/
theorem hypForm_hypPolarMap (z : posLine × Metric.sphere (0 : V) 1) (v w : ℝ × EuclideanSpace ℝ (Fin n)) :
    hypForm (hypPolarMap z) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (hypPolarMap (V := V)) z v) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (hypPolarMap (V := V)) z w) =
      v.1 * w.1 + Real.sinh z.1 ^ 2 * formAt (roundMetric V n).inner z.2 v.2 w.2 := by
  have h1 := norm_eq_of_mem_sphere z.2
  have h2 := inner_diffAt_sphere (n := n) z.2
  have h3 : 1 + ‖hypPolarMap z‖ ^ 2 = Real.cosh z.1 ^ 2 := by
    rw [hypPolarMap, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs, Real.cosh_sq]; ring
  have h4 : ∀ b, inner ℝ (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) z.2 b) (z.2 : V) = 0 := fun b ↦ by rw [real_inner_comm, h2]
  have h5 := (Real.cosh_pos z.1).ne'
  rw [mfderiv_hypPolarMap, mfderiv_hypPolarMap, hypForm_apply, h3, roundMetric_inner]
  simp only [hypPolarMap, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial, h2, h4, real_inner_self_eq_norm_sq, h1]
  field_simp
  have := Real.cosh_sq z.1
  linear_combination (v.1 * w.1 * Real.cosh z.1 ^ 2) * this

/-- **(1.1) around any point `p`**: the same in the coordinates `(r, ω) ↦ T_p(sinh(r) ω)`, `T_p` an isometry with `T_p(0) = p`. -/
theorem hypForm_hypPolarMap_at (p : V) (z : posLine × Metric.sphere (0 : V) 1) (v w : ℝ × EuclideanSpace ℝ (Fin n)) :
    hypForm (hypTrans p (hypPolarMap z)) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (fun z ↦ hypTrans p (hypPolarMap (V := V) z)) z v)
        (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (fun z ↦ hypTrans p (hypPolarMap (V := V) z)) z w) =
      v.1 * w.1 + Real.sinh z.1 ^ 2 * formAt (roundMetric V n).inner z.2 v.2 w.2 := by
  refine Eq.trans ?_ ((hypForm_hypTrans p (hypPolarMap z) _ _).trans (hypForm_hypPolarMap z v w))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, V) (hypPolarMap (V := V)) z :=
    (contMDiffAt_opens_val_comp_iff.2 ((hypPolar V n).contMDiff z)).mdifferentiableAt (by simp)
  have h2 := (HasMFDerivAt.comp z (hasFDerivAt_hypTrans p (hypPolarMap z)).hasMFDerivAt h1.hasMFDerivAt).mfderiv
  rw [(hasFDerivAt_hypTrans p (hypPolarMap z)).fderiv]
  have h3 := fun v : ℝ × EuclideanSpace ℝ (Fin n) ↦ congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin n) →L[ℝ] V ↦ L v) h2
  exact congrArg₂ (fun b c : V ↦ hypForm (hypTrans p (hypPolarMap z)) b c) (h3 v) (h3 w)

/-- `cosh` of the distance to `p` is `cosh r`. -/
theorem hypCosh_hypPolarMap (p : V) (z : posLine × Metric.sphere (0 : V) 1) : hypCosh p (hypTrans p (hypPolarMap z)) = Real.cosh z.1 := by
  have h := hypCosh_hypTrans p 0 (hypPolarMap z)
  rw [hypTrans_zero] at h
  rw [h, hypCosh_zero_left, hypW, hypPolarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos _).le]

end Polar

/-! ### The direction from a point -/

/-- **The angle `ω` of `x` around `p`**: `x = T_p(sinh(r) ω)`, `T_p = hypTrans p`. It is `0` for `x = p`. -/
def hypDir (p x : V) : V := ‖hypTrans (-p) x‖⁻¹ • hypTrans (-p) x

@[simp] theorem hypTrans_zero_left (x : V) : hypTrans 0 x = x := by simp [hypTrans, boost_apply, hypPoint]

@[simp] theorem hypDir_zero (x : V) : hypDir 0 x = ‖x‖⁻¹ • x := by rw [hypDir, neg_zero, hypTrans_zero_left]

/-- It is the coordinate `ω` of `hypPolarMap` around `p`. -/
theorem hypDir_hypPolarMap (p : V) (z : posLine × Metric.sphere (0 : V) 1) : hypDir p (hypTrans p (hypPolarMap z)) = z.2 := by
  have h1 : 0 < Real.sinh z.1 := Real.sinh_pos_iff.2 z.1.2
  rw [hypDir, hypTrans_neg_hypTrans, hypPolarMap, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h1.le, inv_smul_smul₀ h1.ne']

end WarpedProduct

end Lorentz
