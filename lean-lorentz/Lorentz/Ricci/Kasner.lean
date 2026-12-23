import Lorentz.Ricci.Examples

/-!
# Kasner's metrics: Ricci-flat and not flat

Target T-lor-ricci (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`kasner p q r` is `-e^{2s} ds² + e^{2ps} dx² + e^{2qs} dy² + e^{2rs} dz²` on `ℝ × ℝ × ℝ × ℝ`: Kasner's metric
`-dt² + t^{2p} dx² + t^{2q} dy² + t^{2r} dz²` on the whole of `t > 0`, with `t = e^s`. The change of variable is by hand.

* `kasner_ricci`: **its Ricci tensor, for all `p, q, r`**. In dimension four, so that an error of index would show.
* `isRicciFlat_kasner`: **it is Ricci-flat when `p + q + r = 1` and `p² + q² + r² = 1`.**
* `kasner_riemann_ne_zero`, `kasner_not_isLocallyIsometricTo`: if `p ∉ {0, 1}`, and for any `q`, `r`, its Riemann tensor is
  nowhere `0`, and the metric is not locally isometric to Minkowski space by maps of class C².
* `exists_isRicciFlat_not_flat`: so **the class of the Ricci-flat metrics is not that of the flat ones**; the exponents are
  `(2/3, 2/3, -1/3)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| none printed: these are instances | the exponents are any real numbers in `kasner_ricci` |

## SCOPE (disclosed)

* Nothing is said of the causality of these metrics, nor of a development of them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Kasner

/-- The coordinates `(s, x, y, z)`. -/
abbrev Space := ℝ × ℝ × ℝ × ℝ

/-- `(v, w) ↦ φ(v) ψ(w)`. -/
def tensor (φ ψ : Space →L[ℝ] ℝ) : Space →L[ℝ] Space →L[ℝ] ℝ := φ.smulRight ψ

/-- `(v, w) ↦ φ(v) ψ(w) u`. -/
def tensorVec (φ ψ : Space →L[ℝ] ℝ) (u : Space) : Space →L[ℝ] Space →L[ℝ] Space := φ.smulRight (ψ.smulRight u)

theorem tensor_apply (φ ψ : Space →L[ℝ] ℝ) (v w : Space) : tensor φ ψ v w = φ v * ψ w := rfl

theorem tensorVec_apply (φ ψ : Space →L[ℝ] ℝ) (u v w : Space) : tensorVec φ ψ u v w = φ v • ψ w • u := rfl

/-- `ds`. -/
def ds : Space →L[ℝ] ℝ := fst ℝ ℝ _
/-- `dx`. -/
def dx : Space →L[ℝ] ℝ := fst ℝ ℝ _ ∘L snd ℝ ℝ _
/-- `dy`. -/
def dy : Space →L[ℝ] ℝ := fst ℝ ℝ _ ∘L snd ℝ ℝ _ ∘L snd ℝ ℝ _
/-- `dz`. -/
def dz : Space →L[ℝ] ℝ := snd ℝ ℝ _ ∘L snd ℝ ℝ _ ∘L snd ℝ ℝ _

theorem ds_apply (v : Space) : ds v = v.1 := rfl
theorem dx_apply (v : Space) : dx v = v.2.1 := rfl
theorem dy_apply (v : Space) : dy v = v.2.2.1 := rfl
theorem dz_apply (v : Space) : dz v = v.2.2.2 := rfl

variable (p q r : ℝ)

/-- The coefficients of `-e^{2s} ds² + e^{2ps} dx² + e^{2qs} dy² + e^{2rs} dz²`. -/
def form (a : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (-Real.exp (2 * a.1)) • tensor ds ds + Real.exp (2 * p * a.1) • tensor dx dx + Real.exp (2 * q * a.1) • tensor dy dy +
    Real.exp (2 * r * a.1) • tensor dz dz

theorem form_apply (a v w : Space) : form p q r a v w = -Real.exp (2 * a.1) * (v.1 * w.1) +
    Real.exp (2 * p * a.1) * (v.2.1 * w.2.1) + Real.exp (2 * q * a.1) * (v.2.2.1 * w.2.2.1) +
      Real.exp (2 * r * a.1) * (v.2.2.2 * w.2.2.2) := rfl

theorem contDiff_form (n : ℕ∞ω) : ContDiff ℝ n (form p q r) := by
  have h : ∀ (c : ℝ), ContDiff ℝ n fun a : Space ↦ Real.exp (c * a.1) := fun c ↦ (contDiff_const.mul contDiff_fst).exp
  exact ((((h 2).neg.smul contDiff_const).add ((h (2 * p)).smul contDiff_const)).add
    ((h (2 * q)).smul contDiff_const)).add ((h (2 * r)).smul contDiff_const)

/-- The part of the Christoffel map that does not depend on the point. -/
def christoffelConst : Space →L[ℝ] Space →L[ℝ] Space :=
  tensorVec ds ds (1, 0, 0, 0) + p • (tensorVec ds dx (0, 1, 0, 0) + tensorVec dx ds (0, 1, 0, 0)) +
    q • (tensorVec ds dy (0, 0, 1, 0) + tensorVec dy ds (0, 0, 1, 0)) +
      r • (tensorVec ds dz (0, 0, 0, 1) + tensorVec dz ds (0, 0, 0, 1))

/-- The Christoffel map of Kasner's metric. -/
def christoffelMap (a : Space) : Space →L[ℝ] Space →L[ℝ] Space :=
  christoffelConst p q r + (p * Real.exp (2 * (p - 1) * a.1)) • tensorVec dx dx (1, 0, 0, 0) +
    (q * Real.exp (2 * (q - 1) * a.1)) • tensorVec dy dy (1, 0, 0, 0) +
      (r * Real.exp (2 * (r - 1) * a.1)) • tensorVec dz dz (1, 0, 0, 0)

theorem hasFDerivAt_exp (c : ℝ) (a : Space) :
    HasFDerivAt (fun a : Space ↦ Real.exp (c * a.1)) ((Real.exp (c * a.1) * c) • ds) a := by
  have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := a)).const_mul c).exp
  refine h.congr_fderiv ?_
  rw [smul_smul]
  rfl

/-- The trace of an endomorphism of `ℝ × ℝ × ℝ × ℝ`. -/
theorem trace_space (A : Space →ₗ[ℝ] Space) : LinearMap.trace ℝ Space A =
    (A (1, 0, 0, 0)).1 + (A (0, 1, 0, 0)).2.1 + (A (0, 0, 1, 0)).2.2.1 + (A (0, 0, 0, 1)).2.2.2 := by
  let b : Module.Basis (Fin 1 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 1) ℝ Space :=
    (Module.Basis.singleton (Fin 1) ℝ).prod ((Module.Basis.singleton (Fin 1) ℝ).prod
      ((Module.Basis.singleton (Fin 1) ℝ).prod (Module.Basis.singleton (Fin 1) ℝ)))
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
  simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_apply, add_assoc]
  rfl

end Kasner

open Kasner

variable (p q r : ℝ)

/-- **Kasner's metric** `-e^{2s} ds² + e^{2ps} dx² + e^{2qs} dy² + e^{2rs} dz²` on `ℝ × ℝ × ℝ × ℝ`; with `t = e^s` it is
`-dt² + t^{2p} dx² + t^{2q} dy² + t^{2r} dz²`. -/
def kasner : Metric Kasner.Space Kasner.Space where
  val := Kasner.form p q r
  symm a v w := by
    change Kasner.form p q r a v w = Kasner.form p q r a w v
    rw [form_apply, form_apply]; ring
  signature a := by
    refine ⟨((1, 0, 0, 0) : Kasner.Space), ?_, fun v hv hv0 ↦ ?_⟩
    · change Kasner.form p q r a (1, 0, 0, 0) (1, 0, 0, 0) < 0
      rw [form_apply]; simp [Real.exp_pos]
    · change Kasner.form p q r a (1, 0, 0, 0) v = 0 at hv
      change 0 < Kasner.form p q r a v v
      rw [form_apply] at hv ⊢
      obtain ⟨t, x, y, z⟩ := v
      have ht : t = 0 := by simpa using hv
      subst ht
      have h1 := Real.exp_pos (2 * p * a.1)
      have h2 := Real.exp_pos (2 * q * a.1)
      have h3 := Real.exp_pos (2 * r * a.1)
      have h4 : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
        by_contra h
        push Not at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact hv0 rfl
      have k1 := mul_nonneg h1.le (mul_self_nonneg x)
      have k2 := mul_nonneg h2.le (mul_self_nonneg y)
      have k3 := mul_nonneg h3.le (mul_self_nonneg z)
      simp only [mul_zero, zero_add]
      rcases h4 with h | h | h
      · linarith [mul_pos h1 (mul_self_pos.2 h)]
      · linarith [mul_pos h2 (mul_self_pos.2 h)]
      · linarith [mul_pos h3 (mul_self_pos.2 h)]
  contMDiff_zero := contMDiff_form (contDiff_form p q r 0)

/-- Kasner's metric is analytic. -/
theorem kasner_isCkMetric (n : ℕ∞ω) : (kasner p q r).IsCkMetric n := contMDiff_form (contDiff_form p q r n)

theorem kasner_christoffelIn :
    (kasner p q r).christoffelIn (OpenPartialHomeomorph.refl Kasner.Space) = Kasner.christoffelMap p q r := by
  have h1 : (kasner p q r).coordIn (OpenPartialHomeomorph.refl Kasner.Space) = Kasner.form p q r := by
    funext y
    have h : Metric.dsymm (OpenPartialHomeomorph.refl Kasner.Space) y = .id ℝ Kasner.Space := mfderiv_id
    rw [Metric.coordIn, h]
    rfl
  haveI : (kasner p q r).IsStrong := Metric.isStrong_of_finiteDimensional _
  funext a
  rw [Metric.christoffelIn, h1]
  have hB : HasFDerivAt (Kasner.form p q r) _ a :=
    (((((hasFDerivAt_exp 2 a).neg.smul_const (tensor ds ds)).add ((hasFDerivAt_exp (2 * p) a).smul_const (tensor dx dx))).add
      ((hasFDerivAt_exp (2 * q) a).smul_const (tensor dy dy))).add ((hasFDerivAt_exp (2 * r) a).smul_const (tensor dz dz)))
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ Eq.symm ?_
  refine (eq_christoffel_iff (Metric.IsStrong.isInvertible (g := kasner p q r) a) v w _).2 fun u ↦ ?_
  change Kasner.form p q r a (Kasner.christoffelMap p q r a v w) u = 1 / 2 * (fderiv ℝ (Kasner.form p q r) a v w u +
    fderiv ℝ (Kasner.form p q r) a w v u - fderiv ℝ (Kasner.form p q r) a u v w)
  rw [hB.fderiv]
  have e : ∀ c : ℝ, Real.exp (2 * c * a.1) = Real.exp (2 * a.1) * Real.exp (2 * (c - 1) * a.1) := fun c ↦ by
    rw [← Real.exp_add]; ring_nf
  simp [form_apply, Kasner.christoffelMap, Kasner.christoffelConst, tensor_apply, tensorVec_apply, ds_apply, dx_apply, dy_apply,
    dz_apply]
  rw [e p, e q, e r]
  ring

theorem kasner_riemann (a : Kasner.Space) : ((kasner p q r).riemann a : Kasner.Space →L[ℝ] Kasner.Space →L[ℝ]
    Kasner.Space →L[ℝ] Kasner.Space) = curvature (Kasner.christoffelMap p q r) a := by
  change (kasner p q r).curvatureIn (chartAt Kasner.Space a) (chartAt Kasner.Space a a) = _
  rw [chartAt_self_eq, Metric.curvatureIn, kasner_christoffelIn]
  rfl

theorem Kasner.fderiv_christoffelMap (a : Kasner.Space) : fderiv ℝ (Kasner.christoffelMap p q r) a =
    ((p * (Real.exp (2 * (p - 1) * a.1) * (2 * (p - 1)))) • ds).smulRight (tensorVec dx dx (1, 0, 0, 0)) +
      ((q * (Real.exp (2 * (q - 1) * a.1) * (2 * (q - 1)))) • ds).smulRight (tensorVec dy dy (1, 0, 0, 0)) +
      ((r * (Real.exp (2 * (r - 1) * a.1) * (2 * (r - 1)))) • ds).smulRight (tensorVec dz dz (1, 0, 0, 0)) := by
  have h : ∀ c : ℝ, HasFDerivAt (fun a : Kasner.Space ↦ c * Real.exp (2 * (c - 1) * a.1))
      ((c * (Real.exp (2 * (c - 1) * a.1) * (2 * (c - 1)))) • ds) a := fun c ↦
    ((hasFDerivAt_exp (2 * (c - 1)) a).const_mul c).congr_fderiv (smul_smul _ _ _)
  have h1 : HasFDerivAt (Kasner.christoffelMap p q r) _ a :=
    ((((hasFDerivAt_const (Kasner.christoffelConst p q r) a).add ((h p).smul_const (tensorVec dx dx (1, 0, 0, 0)))).add
      ((h q).smul_const (tensorVec dy dy (1, 0, 0, 0)))).add ((h r).smul_const (tensorVec dz dz (1, 0, 0, 0))))
  rw [h1.fderiv, zero_add]

/-- **The Ricci tensor of Kasner's metric**, for all exponents. -/
theorem kasner_ricci (a v w : Kasner.Space) :
    ((kasner p q r).ricci a : Kasner.Space →ₗ[ℝ] Kasner.Space →ₗ[ℝ] ℝ) v w =
      (p + q + r - (p ^ 2 + q ^ 2 + r ^ 2)) * (v.1 * w.1) +
        (p + q + r - 1) * (p * Real.exp (2 * (p - 1) * a.1) * (v.2.1 * w.2.1) +
          q * Real.exp (2 * (q - 1) * a.1) * (v.2.2.1 * w.2.2.1) + r * Real.exp (2 * (r - 1) * a.1) * (v.2.2.2 * w.2.2.2)) := by
  change ricciTrace ((kasner p q r).riemann a : Kasner.Space →L[ℝ] Kasner.Space →L[ℝ] Kasner.Space →L[ℝ] Kasner.Space) v w = _
  rw [kasner_riemann, ricciTrace_apply, trace_space]
  simp only [ricciEndo_apply, curvature_apply, Kasner.fderiv_christoffelMap]
  simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  ring

variable {p q r}

/-- **Kasner's metric is Ricci-flat** when `p + q + r = 1` and `p² + q² + r² = 1`. -/
theorem isRicciFlat_kasner (h1 : p + q + r = 1) (h2 : p ^ 2 + q ^ 2 + r ^ 2 = 1) :
    IsRicciFlat Kasner.Space (kasner p q r) :=
  ⟨kasner_isCkMetric p q r 2, fun a ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦
    (kasner_ricci p q r a v w).trans (by rw [h1, h2]; simp)⟩

/-- **Kasner's metric is curved at every point** for `p ∉ {0, 1}`: `R(∂_s, ∂_x)∂_s = p (p - 1) ∂_x`. -/
theorem kasner_riemann_ne_zero (h0 : p ≠ 0) (h1 : p ≠ 1) (a : Kasner.Space) : (kasner p q r).riemann a ≠ 0 := by
  intro h
  have h2 := kasner_riemann p q r a
  rw [h] at h2
  have h3 := congrArg (fun R : Kasner.Space →L[ℝ] Kasner.Space →L[ℝ] Kasner.Space →L[ℝ] Kasner.Space ↦
    (R (1, 0, 0, 0) (0, 1, 0, 0) (1, 0, 0, 0)).2.1) h2
  have h4 : (0 : ℝ) = p * p - p := by
    refine h3.trans ?_
    simp only [curvature_apply, Kasner.fderiv_christoffelMap]
    simp [Kasner.christoffelMap, Kasner.christoffelConst, tensorVec_apply, ds_apply, dx_apply, dy_apply, dz_apply]
  have h5 : p * (1 - p) = 0 := by linarith
  rcases mul_eq_zero.1 h5 with h | h
  · exact h0 h
  · exact h1 (by linarith)

/-- **Kasner's metric is not locally isometric to Minkowski space** by maps of class C^k, `k ≥ 2`, for `p ∉ {0, 1}`. -/
theorem kasner_not_isLocallyIsometricTo (h0 : p ≠ 0) (h1 : p ≠ 1) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 3) {k : ℕ∞ω} (hk : 2 ≤ k) :
    ¬ (minkowski F).IsLocallyIsometricTo k Kasner.Space (kasner p q r) := by
  intro h
  haveI : (kasner p q r).IsStrong := Metric.isStrong_of_finiteDimensional _
  haveI : (minkowski F).IsStrong := Metric.isStrong_of_finiteDimensional _
  obtain ⟨W, f, hx, hf⟩ := h 0
  have hf2 := hf.of_le hk
  have hd : Module.finrank ℝ Kasner.Space = Module.finrank ℝ (ℝ × F) := by simp [Kasner.Space, Module.finrank_prod, hF]
  have hs : ∀ x ∈ W, Function.Surjective (mfderiv 𝓘(ℝ, Kasner.Space) 𝓘(ℝ, ℝ × F) f x) := fun x hx ↦ by
    let A : Kasner.Space →L[ℝ] ℝ × F := mfderiv 𝓘(ℝ, Kasner.Space) 𝓘(ℝ, ℝ × F) f x
    have hA : Function.Injective (A : Kasner.Space →ₗ[ℝ] ℝ × F) := hf2.mfderiv_injective hx
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hA
  refine kasner_riemann_ne_zero (q := q) (r := r) h0 h1 0 ?_
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  refine hf2.mfderiv_injective hx ?_
  rw [hf2.mfderiv_riemann (kasner_isCkMetric p q r 2) (minkowski_isCkMetric F 2) hs hx, minkowski_riemann]
  exact (map_zero _).symm

/-- **The class of the Ricci-flat metrics is larger than that of the flat ones**: Kasner's metric with the exponents
`(2/3, 2/3, -1/3)`. -/
theorem exists_isRicciFlat_not_flat : ∃ g : Metric Kasner.Space Kasner.Space, g.IsCkMetric ω ∧ IsRicciFlat Kasner.Space g ∧
    ∀ {k : ℕ∞ω}, 2 ≤ k → ¬ (minkowski (EuclideanSpace ℝ (Fin 3))).IsLocallyIsometricTo k Kasner.Space g :=
  ⟨kasner (2 / 3) (2 / 3) (-1 / 3), kasner_isCkMetric _ _ _ ω, isRicciFlat_kasner (by norm_num) (by norm_num),
    fun hk ↦ kasner_not_isLocallyIsometricTo (by norm_num) (by norm_num) (by simp) hk⟩

end Lorentz
