import Lorentz.WarpedProduct.Metric
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The round metric of the unit sphere

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`V` is a Euclidean space of dimension `n + 1`, with the instance `Fact (finrank ℝ V = n + 1)` that mathlib's sphere asks; `S^{d-1}` is the sphere of `EuclideanSpace ℝ (Fin d)`, `n = d - 1`.

* `roundMetric V n`: the inner product of `V` on the tangent spaces of `Metric.sphere (0 : V) 1`, in mathlib's type of Riemannian metrics, of class C^ω. `isCkForm_roundMetric`,
  `isLocallyLipschitzForm_roundMetric`: its regularity as the fibre of a warped product.
* `isCkForm_innerPull`: the form that a C^{m+1} map to a Euclidean space induces is C^m.
* `sphereMap A`, `roundMetric_sphereMap`: the linear isometries of `V` act on the sphere by isometries.

## SCOPE (disclosed)

* That of two points of the sphere at distance `< η` one is sent to the other by a rotation that moves every point by less than `η` (Sbierski 1507.00601,
  `InexSchwarzschild2.tex:1800–1803`) is not here, nor is the distance of the round metric.
* `n = 0` is included: the sphere is two points, and the metric is the zero form on tangent spaces `0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

namespace WarpedProduct

/-! ### The form induced on a manifold by a map to a Euclidean space -/

section Pull

variable {K : Type u} [NormedAddCommGroup K] [NormedSpace ℝ K] {S : Type v} [TopologicalSpace S] [ChartedSpace K S]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The field `(v, w) ↦ ⟨df v, df w⟩` on `S`, for `f : S → V`. -/
def innerPull (f : S → V) (x : S) : TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ :=
  (gram (innerForm V) (diffAt V K f x) : K →L[ℝ] K →L[ℝ] ℝ)

/-- Its coefficients in a chart `e`: the Gram form of `d(f ∘ e⁻¹)`. -/
theorem formIn_innerPull {f : S → V} (hf : MDifferentiable 𝓘(ℝ, K) 𝓘(ℝ, V) f) {e : OpenPartialHomeomorph S K} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 S)
    {y : K} (hy : y ∈ e.target) : formIn (innerPull (K := K) f) e y = gram (innerForm V) (fderiv ℝ (fun z ↦ f (e.symm z)) y) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, K) 𝓘(ℝ, K) e.symm y := (contMDiffAt_symm_of_mem_maximalAtlas he hy).mdifferentiableAt one_ne_zero
  have h2 := mfderiv_comp y (hf (e.symm y)) h1
  rw [mfderiv_eq_fderiv] at h2
  have h3 : fderiv ℝ (fun z ↦ f (e.symm z)) y = (diffAt V K f (e.symm y)).comp (Metric.dsymm (E := K) e y) := h2
  rw [h3]
  rfl

theorem contDiff_gram_right (b : V →L[ℝ] V →L[ℝ] ℝ) {m : ℕ∞ω} : ContDiff ℝ m fun A : K →L[ℝ] V ↦ gram b A := by
  have h1 : ContDiff ℝ m fun A : K →L[ℝ] V ↦ (ContinuousLinearMap.compL ℝ K V ℝ).flip A ∘L (b ∘L A) :=
    (ContinuousLinearMap.contDiff _).clm_comp (contDiff_const.clm_comp contDiff_id)
  exact h1

/-- The field of a C^{m+1} map is C^m. -/
theorem isCkForm_innerPull [IsManifold 𝓘(ℝ, K) 1 S] {m k : ℕ∞ω} (hmk : m + 1 ≤ k) [IsManifold 𝓘(ℝ, K) k S] {f : S → V} (hf : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, V) k f) :
    IsCkForm (innerPull (K := K) f) m := fun x₀ ↦ by
  have h1 : 1 ≤ k := le_add_self.trans hmk
  haveI : IsManifold 𝓘(ℝ, K) m S := .of_le (le_self_add.trans hmk)
  refine (contMDiffAt_form_iff x₀).2 ?_
  have h2 : ContDiffAt ℝ k (fun z ↦ f ((chartAt K x₀).symm z)) (chartAt K x₀ x₀) :=
    contMDiffAt_iff_contDiffAt.1 ((hf _).comp _ (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_target K x₀)))
  have h5 : ContDiffAt ℝ m (fun y ↦ fderiv ℝ (fun z ↦ f ((chartAt K x₀).symm z)) y) (chartAt K x₀ x₀) := h2.fderiv_right hmk
  have h3 : ContDiffAt ℝ m (fun y ↦ gram (innerForm V) (fderiv ℝ (fun z ↦ f ((chartAt K x₀).symm z)) y)) (chartAt K x₀ x₀) :=
    (contDiff_gram_right (innerForm V)).contDiffAt.comp _ h5
  have h4 : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, K) m (chartAt K x₀) x₀ :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x₀) (mem_chart_source K x₀)
  have h6 := h3.contMDiffAt.comp x₀ h4
  refine h6.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt K x₀).open_source.mem_nhds (mem_chart_source K x₀)] with x hx
  exact formIn_innerPull (hf.mdifferentiable (one_pos.trans_le h1).ne') (IsManifold.chart_mem_maximalAtlas x₀) ((chartAt K x₀).map_source hx)

end Pull

/-! ### The round metric -/

section Sphere

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

theorem innerPull_sphere_pos (q : Metric.sphere (0 : V) 1) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < gram (innerForm V) (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q) v v :=
  (real_inner_self_pos (F := V)).2 fun h ↦ hv (mfderiv_coe_sphere_injective q (h.trans (map_zero _).symm))

variable (V n) in
/-- **The round metric of the unit sphere** of a Euclidean space `V` of dimension `n + 1`: the inner product of `V` on the tangent spaces, analytic. For `S^{d-1}` take
`V = EuclideanSpace ℝ (Fin d)`, `d = n + 1`. -/
def roundMetric : ContMDiffRiemannianMetric (𝓡 n) ω (EuclideanSpace ℝ (Fin n))
    (fun q : Metric.sphere (0 : V) 1 ↦ TangentSpace (𝓡 n) q) where
  inner := innerPull (K := EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V)
  symm _ _ _ := real_inner_comm _ _
  pos q _ hv := innerPull_sphere_pos q hv
  isVonNBounded q := isVonNBounded_of_pos (F := EuclideanSpace ℝ (Fin n)) (G := gram (innerForm V) (diffAt V (EuclideanSpace ℝ (Fin n)) Subtype.val q))
    fun _ hv ↦ innerPull_sphere_pos q hv
  contMDiff := isCkForm_innerPull (m := ω) (k := ω) le_top contMDiff_coe_sphere

theorem roundMetric_inner (q : Metric.sphere (0 : V) 1) (v w : EuclideanSpace ℝ (Fin n)) : formAt (roundMetric V n).inner q v w =
    inner ℝ (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q v)
      (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q w) := rfl

/-- **The round metric is of class C^m for every `m`**, analytic included. -/
theorem isCkForm_roundMetric (m : ℕ∞ω) : IsCkForm (roundMetric V n).inner m := (roundMetric V n).contMDiff.of_le le_top

/-- It is locally Lipschitz. -/
theorem isLocallyLipschitzForm_roundMetric : IsLocallyLipschitzForm (roundMetric V n).inner := (isCkForm_roundMetric 1).isLocallyLipschitzForm

/-! ### The rotations -/

/-- The map of the sphere given by a linear isometry of `V`. -/
def sphereMap (A : V →ₗᵢ[ℝ] V) (q : Metric.sphere (0 : V) 1) : Metric.sphere (0 : V) 1 := ⟨A q, by simp⟩

@[simp] theorem coe_sphereMap (A : V →ₗᵢ[ℝ] V) (q : Metric.sphere (0 : V) 1) : (sphereMap A q : V) = A q := rfl

theorem contMDiff_sphereMap (A : V →ₗᵢ[ℝ] V) {m : ℕ∞ω} : ContMDiff (𝓡 n) (𝓡 n) m (sphereMap A) :=
  ContMDiff.codRestrict_sphere (A.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_coe_sphere) fun q ↦ (sphereMap A q).2

/-- **The rotations are isometries of the round metric.** -/
theorem roundMetric_sphereMap (A : V →ₗᵢ[ℝ] V) (q : Metric.sphere (0 : V) 1) (v w : TangentSpace (𝓡 n) q) :
    (roundMetric V n).inner (sphereMap A q) (mfderiv (𝓡 n) (𝓡 n) (sphereMap A) q v) (mfderiv (𝓡 n) (𝓡 n) (sphereMap A) q w) =
      (roundMetric V n).inner q v w := by
  have hc : MDifferentiable (𝓡 n) 𝓘(ℝ, V) (Subtype.val : Metric.sphere (0 : V) 1 → V) := (contMDiff_coe_sphere (m := 1)).mdifferentiable one_ne_zero
  have hd : ∀ v : EuclideanSpace ℝ (Fin n), diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) (sphereMap A q)
      (mfderiv (𝓡 n) (𝓡 n) (sphereMap A) q v) = A (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) q v) := fun v ↦ by
    have a1 := (hc (sphereMap A q)).hasMFDerivAt.comp q ((contMDiff_sphereMap A (m := 1)).mdifferentiable one_ne_zero q).hasMFDerivAt
    have a2 := (A.toContinuousLinearMap.hasFDerivAt (x := (q : V))).hasMFDerivAt.comp q (hc q).hasMFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] V ↦ L v) (hasMFDerivAt_unique a1 a2)
  change inner ℝ (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) (sphereMap A q) _)
    (diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) (sphereMap A q) _) = _
  rw [hd, hd, A.inner_map_map]
  rfl

end Sphere

end WarpedProduct
end Lorentz
