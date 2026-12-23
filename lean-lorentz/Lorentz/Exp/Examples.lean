import Lorentz.Exp.Causal
import Lorentz.Exp.Isometry

/-!
# The exponential map of Minkowski space and of a conformally flat metric

* `minkowski_exp`: in Minkowski space `ℝ × F`, `exp (x, v) = x + v` for every `v`;
  `minkowski_expIn`: the same for `expIn` in the global chart, `minkowski_lt_exp`: an instance of
  `Metric.lt_exp`.
* `conformalMinkowski_exp`: for `e^{2x} (-dt² + dx²)` on `ℝ × ℝ`, where `Γ ≠ 0`, the exponential map at
  the origin is
  `exp (u, w) = (½ log ((1 + w + u) / (1 + w - u)), ½ log ((1 + w + u) (1 + w - u)))`
  for `1 + w ± u > 0`.
* `conformalMinkowski_notMem_expDomain`: there `(1, 0)` is not in the domain of `exp`, so the domain
  cannot be dropped from the statements.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` a Hilbert space | ✓ carried for `exp`, `minkowski F` being strong then; `F` an inner product space for `expIn` |

## SCOPE (disclosed)

* The metric `e^{2x} (-dt² + dx²)` is `-dT² + dX²` in the coordinates `X ± T = e^{x ± t}` (Rindler's), so it
  is flat and incomplete; only its Christoffel map in these coordinates is not zero. It tests signs and
  factors, not curvature.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- In the global chart of Minkowski space `expIn (x, v) = x + v`, defined everywhere. -/
theorem minkowski_expIn (x v : ℝ × F) :
    (x, v) ∈ (minkowski F).expDomainIn (OpenPartialHomeomorph.refl (ℝ × F)) ∧
      (minkowski F).expIn (OpenPartialHomeomorph.refl (ℝ × F)) (x, v) = x + v := by
  obtain ⟨h1, h2⟩ := minkowski_geodesicFlowIn 1 x v
  refine ⟨h1, ?_⟩
  rw [Metric.expIn, h2, one_smul]

/-- **The exponential map of Minkowski space**: `exp (x, v) = x + v`, defined everywhere. -/
theorem minkowski_exp [CompleteSpace F] (x v : ℝ × F) :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ (minkowski F).expDomain ∧
      (minkowski F).exp ⟨x, v⟩ = x + v := by
  have hg : (minkowski F).IsGeodesicOn (fun t : ℝ ↦ x + t • v) (Icc 0 1) :=
    (minkowski_isGeodesicOn_iff ordConnected_Icc).2 ⟨x, v, fun _ _ ↦ rfl⟩
  have hv : (Metric.velocityOn (E := ℝ × F) (fun t : ℝ ↦ x + t • v) (Icc 0 1) 0 : ℝ × F) = v := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one 0 (by simp)) ?_
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivWithinAt (s := Icc 0 1)
    rw [one_smul] at h
    exact h.hasFDerivWithinAt.hasMFDerivWithinAt
  have h := hg.exp_eq (minkowski_isCkMetric F 2)
  have h0 : ∀ r : ℝ × F, r = x →
      (⟨r, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) = ⟨x, v⟩ := by rintro r rfl; rfl
  rw [hv, h0 _ (by simp)] at h
  simpa only [one_smul] using h

theorem minkowski_expDomain [CompleteSpace F] : (minkowski F).expDomain = univ :=
  eq_univ_of_forall fun p ↦ (minkowski_exp p.1 p.2).1

/-- `x ≪ x + v` in Minkowski space for `v` timelike and future-directed: an instance of
`Metric.lt_exp`. -/
theorem minkowski_lt_exp [CompleteSpace F] (x v : ℝ × F)
    (hv : (minkowskiTime F).IsFutureTimelike (x := x) v) :
    (minkowskiTime F).causality.lt ⊤ x (x + v) := by
  have h := Metric.lt_exp (minkowski_isCkMetric F 2) (minkowski_exp x v).1 hv (U := ⊤)
    fun _ _ ↦ trivial
  rwa [(minkowski_exp x v).2] at h

end Minkowski

section Conformal

/-- For `e^{2x} (-dt² + dx²)`, `Γ(v, v) = (2 v₀ v₁, v₀² + v₁²)`. -/
theorem conformalMinkowski_christoffelIn_self (y v : ℝ × ℝ) :
    (conformalMinkowski ℝ Prod.snd continuous_snd).christoffelIn
      (OpenPartialHomeomorph.refl (ℝ × ℝ)) y v v = (2 * v.1 * v.2, v.1 ^ 2 + v.2 ^ 2) := by
  have h1 : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) y = .snd ℝ ℝ ℝ := fderiv_snd
  have h2 : (minkowskiForm ℝ).inverse (.snd ℝ ℝ ℝ) = ((0, 1) : ℝ × ℝ) := by
    have hinv : (minkowskiForm ℝ).IsInvertible := (minkowski_isStrong ℝ).isInvertible y
    refine hinv.injective ?_
    rw [hinv.self_apply_inverse]
    ext <;> simp
  rw [conformalMinkowski_christoffelIn continuous_snd differentiableAt_snd, h1, h2]
  ext
  · simp; ring
  · simp; ring

/-- **The exponential map at the origin of `e^{2x} (-dt² + dx²)`.** -/
theorem conformalMinkowski_exp {u w : ℝ} (h1 : 0 < 1 + (w + u)) (h2 : 0 < 1 + (w - u)) :
    (⟨(0, 0), (u, w)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈
        (conformalMinkowski ℝ Prod.snd continuous_snd).expDomain ∧
      (conformalMinkowski ℝ Prod.snd continuous_snd).exp ⟨(0, 0), (u, w)⟩ =
        ((Real.log (1 + (w + u)) - Real.log (1 + (w - u))) / 2,
          (Real.log (1 + (w + u)) + Real.log (1 + (w - u))) / 2) := by
  set g := conformalMinkowski ℝ Prod.snd continuous_snd
  haveI : g.IsStrong := Metric.isStrong_of_finiteDimensional g
  have hg : ∀ n : ℕ∞ω, g.IsCkMetric n := fun n ↦ conformalMinkowski_isCkMetric _ contDiff_snd
  -- `r = w + u`, `s = w - u`: the two null components
  set γ : ℝ → ℝ × ℝ := fun t ↦ ((Real.log (1 + (w + u) * t) - Real.log (1 + (w - u) * t)) / 2,
    (Real.log (1 + (w + u) * t) + Real.log (1 + (w - u) * t)) / 2) with hγdef
  set c : ℝ → ℝ × ℝ := fun t ↦ (((w + u) / (1 + (w + u) * t) - (w - u) / (1 + (w - u) * t)) / 2,
    ((w + u) / (1 + (w + u) * t) + (w - u) / (1 + (w - u) * t)) / 2) with hcdef
  have hpos : ∀ a : ℝ, 0 < 1 + a → ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + a * t := fun a ha t ht ↦ by
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 ha.le]
  have hlin : ∀ a t : ℝ, HasDerivAt (fun t ↦ 1 + a * t) a t := fun a t ↦ by
    simpa using ((hasDerivAt_id t).const_mul a).const_add 1
  have hlog : ∀ a : ℝ, 0 < 1 + a → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.log (1 + a * t)) (a / (1 + a * t)) t := fun a ha t ht ↦
    (hlin a t).log (hpos a ha t ht).ne'
  have hdiv : ∀ a : ℝ, 0 < 1 + a → ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ a / (1 + a * t)) (-(a / (1 + a * t)) ^ 2) t := fun a ha t ht ↦ by
    have hne := (hpos a ha t ht).ne'
    refine ((hasDerivAt_const t a).div (hlin a t) hne).congr_deriv ?_
    field_simp
    ring
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (c t) t := fun t ht ↦
    (((hlog _ h1 t ht).sub (hlog _ h2 t ht)).div_const 2).prodMk
      (((hlog _ h1 t ht).add (hlog _ h2 t ht)).div_const 2)
  have hchart : OpenPartialHomeomorph.refl (ℝ × ℝ) ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) 2 (ℝ × ℝ) :=
    chartAt_self_eq (H := ℝ × ℝ) (x := 0) ▸ IsManifold.chart_mem_maximalAtlas (0 : ℝ × ℝ)
  have hin : g.IsGeodesicIn (OpenPartialHomeomorph.refl (ℝ × ℝ)) γ (Icc 0 1) := by
    refine ⟨fun _ _ ↦ mem_univ _, c, Metric.isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦
      ⟨(hder t ht).hasDerivWithinAt, ?_⟩⟩
    have h3 := (((hdiv _ h1 t ht).sub (hdiv _ h2 t ht)).div_const 2).prodMk
      (((hdiv _ h1 t ht).add (hdiv _ h2 t ht)).div_const 2)
    refine (h3.congr_deriv ?_).hasDerivWithinAt
    rw [conformalMinkowski_christoffelIn_self]
    ext
    · simp only [hcdef, Prod.fst_neg]; ring
    · simp only [hcdef, Prod.snd_neg]; ring
  have hv : (Metric.velocityOn (E := ℝ × ℝ) γ (Icc 0 1) 0 : ℝ × ℝ) = (u, w) := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one 0 (by simp)) ?_
    have h3 := (hder 0 (by simp)).hasDerivWithinAt (s := Icc 0 1)
    have h4 : c 0 = (u, w) := by
      ext
      · simp only [hcdef]; ring
      · simp only [hcdef]; ring
    rw [h4] at h3
    exact h3.hasFDerivWithinAt.hasMFDerivWithinAt
  have h := (hin.isGeodesicOn (hg 1) hchart).exp_eq (hg 2)
  have h0 : γ 0 = (0, 0) := by simp [hγdef]
  rw [hv, h0] at h
  simpa only [hγdef, mul_one] using h

/-- **The domain of `exp` is not all of `TM` in general**: for `e^{2x} (-dt² + dx²)` the geodesic of
initial velocity `∂_t` at the origin does not reach the time `1`. -/
theorem conformalMinkowski_notMem_expDomain :
    (⟨(0, 0), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∉
      (conformalMinkowski ℝ Prod.snd continuous_snd).expDomain := by
  intro hp
  set g := conformalMinkowski ℝ Prod.snd continuous_snd
  haveI : g.IsStrong := Metric.isStrong_of_finiteDimensional g
  have hg : g.IsCkMetric 2 := conformalMinkowski_isCkMetric _ contDiff_snd
  have h1 := (Metric.isGeodesicOn_exp_smul hg hp).2.1.continuousOn
  -- the second coordinate is bounded below on `[0, 1]`
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn
    (continuous_snd.comp_continuousOn h1)).bddBelow
  -- but it is `½ log (1 - t²)`
  have h2 : ∀ t ∈ Ico (0 : ℝ) 1, m ≤ Real.log (1 - t) / 2 + 1 / 2 := by
    intro t ht
    have h3 := hm ⟨t, Ico_subset_Icc_self ht, rfl⟩
    have h4 := (conformalMinkowski_exp (u := t) (w := 0) (by linarith [ht.1])
      (by linarith [ht.2])).2
    have h5 : (t • ((1 : ℝ), (0 : ℝ)) : ℝ × ℝ) = (t, 0) := by simp
    change m ≤ (g.exp ⟨(0, 0), (t • ((1 : ℝ), (0 : ℝ)) : ℝ × ℝ)⟩).2 at h3
    rw [h5, h4] at h3
    have h6 : Real.log (1 + (0 + t)) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + (0 + t) by linarith [ht.1])
      linarith [ht.2]
    have h7 : (1 : ℝ) + (0 - t) = 1 - t := by ring
    simp only [h7] at h3
    linarith
  -- take `t = 1 - e^{-k}` with `k` large
  set k : ℝ := |m| * 2 + 2 with hk
  have hk0 : 0 < k := by positivity
  have h3 := h2 (1 - Real.exp (-k)) ⟨by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hk0.le)],
    by linarith [Real.exp_pos (-k)]⟩
  rw [sub_sub_cancel, Real.log_exp] at h3
  linarith [neg_abs_le m]

end Conformal

end Lorentz
