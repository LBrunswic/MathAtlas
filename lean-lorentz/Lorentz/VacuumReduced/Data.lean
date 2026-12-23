import Lorentz.VacuumReduced.Equations

/-!
# The data of the reduced system at `t = 0`

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

`B₁`, `B₂` are Ricci-flat metrics `-dt² + h(t, y)` of class C³, equal with their time derivatives on the slice `t = 0` near `(0, y₀)`.

* `fderiv_eq_of_slice`: the whole first jets are then equal on the slice. `christoffel_eq_slice`: so are the connections.
* `curvatureTensor_eq`: the algebra. The difference of the curvatures is `u_t M(v, w) - v_t M(u, w)`, `M` the difference of the `∂_t Γ`. `Ric = 0` says that
  `M(v, w)` has no time component for `v` tangent to the slice, and the pair symmetry then gives `M = 0`.
* **`curvature_eq_slice`**: the curvatures are equal on the slice. **`frame_data_eq_slice`**: so are `A`, `ω`, `𝓡` for the parallel frames.

## Hypothesis checklist

| the target | here |
|---|---|
| the same first jet at `t = 0` | ⚠ weakened: `B₁ = B₂` and `∂_t B₁ = ∂_t B₂` on the slice |
| `Ric = 0` | ⚠ weakened: on the slice |
| the constraint equations | not used, not assumed |

## SCOPE (disclosed)

* The components of `R` are not written in terms of `h` and `∂_t h`; two metrics are compared.
* `K` is of finite dimension from `curvatureTensor_eq` on, `christoffel_eq_slice` excepted.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- `v = v_t ∂_t + v_K`. -/
theorem prod_split (v : ℝ × K) : v = v.1 • ((1 : ℝ), (0 : K)) + (0, v.2) := by ext <;> simp

/-- Two maps equal on the slice near `(0, y)`: their derivatives there differ by `u ↦ u_t (∂_t f₁ - ∂_t f₂)`. -/
theorem fderiv_sub_of_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f₁ f₂ : ℝ × K → W} {y : K}
    (h₁ : DifferentiableAt ℝ f₁ (0, y)) (h₂ : DifferentiableAt ℝ f₂ (0, y)) (h : ∀ᶠ z in 𝓝 y, f₁ (0, z) = f₂ (0, z)) (u : ℝ × K) :
    fderiv ℝ f₁ (0, y) u - fderiv ℝ f₂ (0, y) u = u.1 • (fderiv ℝ f₁ (0, y) (1, 0) - fderiv ℝ f₂ (0, y) (1, 0)) := by
  have h1 := (h₁.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)).unique
    ((h₂.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)).congr_of_eventuallyEq h)
  have h2 : fderiv ℝ f₁ (0, y) (0, u.2) = fderiv ℝ f₂ (0, y) (0, u.2) := congrArg (fun L : K →L[ℝ] W ↦ L u.2) h1
  conv_lhs => rw [prod_split u, map_add, map_add, map_smul, map_smul, h2]
  rw [smul_sub]; abel

/-- **The first jet along the slice is `(h, ∂_t h)`**: two fields equal on the slice, with equal time derivatives, have the same first jet there. -/
theorem fderiv_eq_of_slice {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f₁ f₂ : ℝ × K → W} {y : K}
    (h₁ : DifferentiableAt ℝ f₁ (0, y)) (h₂ : DifferentiableAt ℝ f₂ (0, y)) (h : ∀ᶠ z in 𝓝 y, f₁ (0, z) = f₂ (0, z))
    (h' : fderiv ℝ f₁ (0, y) (1, 0) = fderiv ℝ f₂ (0, y) (1, 0)) : fderiv ℝ f₁ (0, y) = fderiv ℝ f₂ (0, y) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [← sub_eq_zero, fderiv_sub_of_slice h₁ h₂ h, h', sub_self, smul_zero]

/-- **The Ricci equation determines the components `β(R(∂_t, k)∂_t, k')` of the curvature from the others**, by algebra. `R₁`, `R₂` have the pair symmetry for the same
form `β = -dt² + h` and the same Ricci contraction; their difference is `u_t M(v, w) - v_t M(u, w)`, with `M` symmetric and `M(∂_t, ∂_t) = 0`, as when the
connections agree on the slice. Then `R₁ = R₂`. -/
theorem curvatureTensor_eq [FiniteDimensional ℝ K] {β : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ} (hβ : ∀ v w, β v w = β w v) (hβt : ∀ v, β (1, 0) v = -v.1)
    (hβi : β.IsInvertible) {R₁ R₂ : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K} {M : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K} (hM : ∀ v w, M v w = M w v)
    (hM0 : M (1, 0) (1, 0) = 0) (hD : ∀ u v w, R₁ u v w - R₂ u v w = u.1 • M v w - v.1 • M u w)
    (hp₁ : ∀ a b c d, β (R₁ a b c) d = β (R₁ c d a) b) (hp₂ : ∀ a b c d, β (R₂ a b c) d = β (R₂ c d a) b)
    (hRic : ricciTrace R₁ = ricciTrace R₂) : R₁ = R₂ := by
  have hp : ∀ a b c d, β (R₁ a b c - R₂ a b c) d = β (R₁ c d a - R₂ c d a) b := fun a b c d ↦ by
    simp only [map_sub, sub_apply, hp₁ a b c d, hp₂ a b c d]
  simp only [hD] at hp
  -- the Ricci equation: `M(v, w)` has no time component
  have h1 : ∀ v w : ℝ × K, v.1 = 0 → (M v w).1 = 0 := fun v w hv ↦ by
    have e1 : ricciEndo R₁ v w - ricciEndo R₂ v w = (LinearMap.fst ℝ ℝ K).smulRight (M v w) := by
      refine LinearMap.ext fun u ↦ ?_
      simpa [hv] using hD u v w
    have e2 := congrArg (LinearMap.trace ℝ (ℝ × K)) e1
    rw [map_sub, ← ricciTrace_apply, ← ricciTrace_apply, hRic, sub_self, LinearMap.trace_smulRight] at e2
    exact e2.symm
  have h2 : ∀ w : ℝ × K, w.1 = 0 → M w (1, 0) = 0 := fun w hw ↦ by
    refine hβi.injective (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [prod_split z, map_zero, zero_apply, map_add, map_smul, hβ _ (1, 0), hβt, h1 w _ hw]
    have h3 := hp w (1, 0) (1, 0) (0, z.2)
    simp only [hw, zero_smul, one_smul, zero_sub, sub_zero, map_neg, neg_apply] at h3
    rw [hβ _ (1, 0), hβt, h1 _ _ rfl] at h3
    simp only [neg_zero, smul_zero, zero_add]
    linarith
  have h3 : ∀ v w : ℝ × K, v.1 = 0 → w.1 = 0 → M v w = 0 := fun v w hv hw ↦ by
    refine hβi.injective (ContinuousLinearMap.ext fun z ↦ ?_)
    rw [prod_split z, map_zero, zero_apply, map_add, map_smul, hβ _ (1, 0), hβt, h1 v _ hv]
    have h3 := hp (1, 0) v w (0, z.2)
    simp only [hv, hw, zero_smul, one_smul, sub_zero, map_zero, zero_apply] at h3
    simp only [neg_zero, smul_zero, zero_add, h3]
  have h4 : ∀ v w, M v w = 0 := fun v w ↦ by
    rw [prod_split v, prod_split w]
    simp only [map_add, map_smul, add_apply, smul_apply, hM0, hM (1, 0) (0, w.2), h2 (0, v.2) rfl, h2 (0, w.2) rfl, h3 (0, v.2) (0, w.2) rfl rfl, smul_zero, add_zero]
  refine ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ ContinuousLinearMap.ext fun c ↦ ?_
  rw [← sub_eq_zero, hD, h4, h4, smul_zero, smul_zero, sub_zero]

section Two

variable [FiniteDimensional ℝ K] {B₁ B₂ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ} {y₀ : K} (h₁ : IsGaussianForm B₁ y₀) (h₂ : IsGaussianForm B₂ y₀)
  (hB₁ : ContDiffAt ℝ 3 B₁ (0, y₀)) (hB₂ : ContDiffAt ℝ 3 B₂ (0, y₀)) (hJ : ∀ᶠ y in 𝓝 y₀, B₁ (0, y) = B₂ (0, y))
  (hJ' : ∀ᶠ y in 𝓝 y₀, fderiv ℝ B₁ (0, y) (1, 0) = fderiv ℝ B₂ (0, y) (1, 0))
include hB₁ hB₂ hJ hJ'

omit [FiniteDimensional ℝ K] in
/-- The connections agree on the slice. -/
theorem christoffel_eq_slice : ∀ᶠ y in 𝓝 y₀, christoffel B₁ (0, y) = christoffel B₂ (0, y) := by
  filter_upwards [hJ.eventually_nhds, hJ', eventually_slice (hB₁.eventually (by simp)), eventually_slice (hB₂.eventually (by simp))] with y a b c d
  have e := fderiv_eq_of_slice (c.differentiableAt three_ne_zero) (d.differentiableAt three_ne_zero) a b
  rw [christoffel, christoffel, a.self_of_nhds, e]

include h₁ h₂

/-- **At `t = 0` the curvature is determined by `h` and `∂_t h`** for a Ricci-flat metric `-dt² + h(t, y)` of class C³. The components of `R` other than
`B(R(∂_t, k)∂_t, k')`, up to the symmetries of `R`, contain at most one time derivative of `h`; `Ric = 0` gives these. The constraint equations are not used. -/
theorem curvature_eq_slice (hRic₁ : ∀ᶠ y in 𝓝 y₀, ricciTrace (curvature (christoffel B₁) (0, y)) = 0)
    (hRic₂ : ∀ᶠ y in 𝓝 y₀, ricciTrace (curvature (christoffel B₂) (0, y)) = 0) :
    ∀ᶠ y in 𝓝 y₀, curvature (christoffel B₁) (0, y) = curvature (christoffel B₂) (0, y) := by
  obtain ⟨g₁, s₁, z₁⟩ := h₁.christoffel_spec hB₁
  obtain ⟨g₂, s₂, z₂⟩ := h₂.christoffel_spec hB₂
  have i₁ := h₁.isInvertible hB₁.continuousAt
  have i₂ := h₂.isInvertible hB₂.continuousAt
  filter_upwards [hJ, (christoffel_eq_slice hB₁ hB₂ hJ hJ').eventually_nhds, hRic₁, hRic₂,
    eventually_slice (g₁.eventually (by simp)), eventually_slice (g₂.eventually (by simp)), eventually_slice s₁.eventually_nhds,
    eventually_slice s₂.eventually_nhds, eventually_slice z₁.eventually_nhds, eventually_slice z₂.eventually_nhds, eventually_slice i₁.eventually_nhds,
    eventually_slice i₂.eventually_nhds, eventually_slice (hB₁.eventually (by simp)), eventually_slice (hB₂.eventually (by simp)),
    eventually_slice h₁.symm.eventually_nhds, eventually_slice h₂.symm.eventually_nhds, eventually_slice h₁.time]
    with y a1 a2 a3 a4 b1 b2 c1 c2 d1 d2 e1 e2 f1 f2 k1 k2 l1
  have db1 := b1.differentiableAt two_ne_zero
  have db2 := b2.differentiableAt two_ne_zero
  let M := fderiv ℝ (christoffel B₁) (0, y) (1, 0) - fderiv ℝ (christoffel B₂) (0, y) (1, 0)
  -- symmetry of the derivative of a symmetric connection, and `Γ(∂_t, ∂_t) = 0`
  have sym : ∀ {Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K}, DifferentiableAt ℝ Γ (0, y) → (∀ᶠ p in 𝓝 ((0 : ℝ), y), ∀ v w, Γ p v w = Γ p w v) →
      ∀ u v w, fderiv ℝ Γ (0, y) u v w = fderiv ℝ Γ (0, y) u w v := fun hΓ hs u v w ↦
    congrArg (fun L : ℝ × K →L[ℝ] ℝ × K ↦ L u) ((hasFDerivAt_christoffel_apply hΓ v w).unique
      ((hasFDerivAt_christoffel_apply hΓ w v).congr_of_eventuallyEq (hs.mono fun z hz ↦ hz v w)))
  have zer : ∀ {Γ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K}, DifferentiableAt ℝ Γ (0, y) → (∀ᶠ p in 𝓝 ((0 : ℝ), y), Γ p (1, 0) (1, 0) = 0) →
      ∀ u, fderiv ℝ Γ (0, y) u (1, 0) (1, 0) = 0 := fun hΓ hs u ↦
    congrArg (fun L : ℝ × K →L[ℝ] ℝ × K ↦ L u) ((hasFDerivAt_christoffel_apply hΓ (1, 0) (1, 0)).unique
      ((hasFDerivAt_const (0 : ℝ × K) _).congr_of_eventuallyEq hs))
  have hΔ := fderiv_sub_of_slice db1 db2 a2
  refine curvatureTensor_eq (β := B₁ (0, y)) (M := M) k1.self_of_nhds l1 e1.self_of_nhds (fun v w ↦ ?_) ?_ (fun u v w ↦ ?_)
    (curvature_pair_symm (f1.of_le (by norm_num)) k1 e1 db1) ?_ (a3.trans a4.symm)
  · simp only [M, sub_apply, sym db1 c1 _ v w, sym db2 c2 _ v w]
  · simp only [M, sub_apply, zer db1 d1, zer db2 d2, sub_zero]
  · have q1 := congrArg (fun L : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K ↦ L v w) (hΔ u)
    have q2 := congrArg (fun L : ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K ↦ L u w) (hΔ v)
    simp only [sub_apply, smul_apply] at q1 q2
    simp only [M, curvature_apply, a2.self_of_nhds, sub_apply]
    rw [← q1, ← q2]
    abel
  · rw [a1]
    exact curvature_pair_symm (f2.of_le (by norm_num)) k2 e2 db2

/-- **At `t = 0` the unknowns `(A, ω, 𝓡)` of the reduced system are determined by `h` and `∂_t h`.** -/
theorem frame_data_eq_slice (hRic₁ : ∀ᶠ y in 𝓝 y₀, ricciTrace (curvature (christoffel B₁) (0, y)) = 0)
    (hRic₂ : ∀ᶠ y in 𝓝 y₀, ricciTrace (curvature (christoffel B₂) (0, y)) = 0) {m : ℕ∞ω} (hm : m ≠ 0) {A₁ A₂ : ℝ × K → ℝ × K →L[ℝ] ℝ × K}
    (hA₁ : IsParallelFrame (christoffel B₁) m A₁ y₀) (hA₂ : IsParallelFrame (christoffel B₂) m A₂ y₀) :
    ∀ᶠ y in 𝓝 y₀, A₁ (0, y) = A₂ (0, y) ∧ frameConn (christoffel B₁) A₁ (0, y) = frameConn (christoffel B₂) A₂ (0, y) ∧
      frameCurvature (christoffel B₁) A₁ (0, y) = frameCurvature (christoffel B₂) A₂ (0, y) := by
  filter_upwards [hA₁.zero, hA₂.zero, hA₁.frameConn_zero hm, hA₂.frameConn_zero hm, hA₁.frameCurvature_zero, hA₂.frameCurvature_zero,
    christoffel_eq_slice hB₁ hB₂ hJ hJ', curvature_eq_slice h₁ h₂ hB₁ hB₂ hJ hJ' hRic₁ hRic₂] with y a b c d e f g h
  refine ⟨a.trans b.symm, ?_, by rw [e, f, h]⟩
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [c, d, g]

end Two

end Lorentz
