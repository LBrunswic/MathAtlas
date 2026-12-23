import Lorentz.WarpedProduct.Static
import Lorentz.WarpedProduct.Sphere
import Lorentz.LipschitzPushUp

/-!
# Instances: the Schwarzschild exterior over `S²`, an FLRW metric, a Lipschitz scale factor

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

* `schwSphereMetric m`: `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² γ` on `{r > 2m, r > 0} × S²`, `γ` the round metric, the exterior of dimension `3 + 1` (Sbierski 1507.00601,
  `InexSchwarzschild2.tex:640–655`, `d = 3`). Smooth, with the rotations as isometries; `|Δr| ≤ Δt` along `≤` for `m ≥ 0`, by the projection to the plane `(t, r)`; `schwSphere_instance`.
* `dustTime V n`: `-dt² + t^{4/3} γ` on `]0, ∞[ × Sⁿ`, every `n`; `dustTime_instance`.
* `kinkScale_instance`: `-dt² + (1 + |t|)² γ`, locally Lipschitz with a scale factor that is not differentiable; push-up and causal plainness.

## SCOPE (disclosed)

* The exterior for every `d ≥ 3`, where `D(r) = 1 - 2m/r^{d-2}`, and the interior are in `Lorentz.Schwarzschild`. `schwSphereMetric` stays as an example of a warped
  product; for `d = 3` it has the same formula on another type of points (`Schwarzschild.extPlane_three`), and nothing should be built on it.
* That the metric of `kinkScale_instance` is not C¹ is not proved. For `n = 0` it is false: the fibre is two points, and the metric is `-dt²`.
* `dustTime`: `t^{2/3}` is the scale factor of dust for flat space sections of dimension 3. Over the sphere it is an FLRW metric, and no matter model is claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

/-! ### The Schwarzschild exterior of dimension `3 + 1` -/

section Schwarzschild

/-- `dim ℝ³ = 2 + 1`. -/
theorem fact_finrank_three : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_three

/-- The unit sphere `S²` of `ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable (m : ℝ)

/-- **The Schwarzschild metric `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr² + r² γ`** on `{r > 2m, r > 0} × S²`, `γ` the round metric. -/
def schwSphereMetric : Metric ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) (schwExterior m × S2) :=
  warpedMetric (schwMetric m) (roundMetric (EuclideanSpace ℝ (Fin 3)) 2) (fun p ↦ p.1.2) (continuous_snd.comp continuous_subtype_val) fun p ↦ p.2.1

/-- Its time orientation by `∂_t`. -/
def schwSphereTime : TimeOrientation (schwSphereMetric m) := warpedTime _ _ _ (schwTime m)

variable {m}

theorem schwSphereMetric_val (x : schwExterior m × S2) (v w : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) : (schwSphereMetric m).form x v w =
    -((1 - 2 * m / x.1.1.2) * (v.1.1 * w.1.1)) + (1 - 2 * m / x.1.1.2)⁻¹ * (v.1.2 * w.1.2) +
      x.1.1.2 ^ 2 * formAt (roundMetric (EuclideanSpace ℝ (Fin 3)) 2).inner x.2 v.2 w.2 := by
  have h1 := diagForm_apply (schwF m x.1.1.2) (schwF m x.1.1.2)⁻¹ v.1 w.1
  rw [neg_mul] at h1
  exact congrArg (· + x.1.1.2 ^ 2 * formAt (roundMetric (EuclideanSpace ℝ (Fin 3)) 2).inner x.2 v.2 w.2) h1

/-- It is of class C^k for every `k`, analytic included. -/
theorem schwSphereMetric_isCkMetric (k : ℕ∞ω) : (schwSphereMetric m).IsCkMetric k :=
  warpedMetric_isCkMetric _ _ (schwMetric_isCkMetric m k) (isCkForm_roundMetric k)
    fun p ↦ contMDiffAt_subtype_iff.2 (contDiff_snd.contMDiff.contMDiffAt (x := p.1))

/-- The rotations of `S²` are isometries. -/
theorem schwSphereMetric_rotation (A : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (schwSphereMetric m).IsIsometricMap (schwSphereMetric m) (Prod.map id (sphereMap A)) :=
  isIsometricMap_prodMap ⟨contMDiff_id, fun x v w ↦ by rw [mfderiv_id]; rfl⟩ (fun _ ↦ rfl) (contMDiff_sphereMap A) (roundMetric_sphereMap A)

/-- **`x ≤ y` in the exterior gives `|r(y) - r(x)| ≤ t(y) - t(x)`**, for `m ≥ 0`: read off the projection to the plane `(t, r)`. -/
theorem schwSphereTime_abs_le (hm : 0 ≤ m) {U : Opens (schwExterior m × S2)} {x y : schwExterior m × S2} (hxy : (schwSphereTime m).causality.le U x y) :
    |y.1.1.2 - x.1.1.2| ≤ y.1.1.1 - x.1.1.1 :=
  schwTime_abs_le hm (le_fst hxy)

/-- **The instance**, `m = 1`: the metric is smooth, its causality has push-up; the observer at rest at `r = 3` over any point `q` of the sphere gives
`(0, 3, q) ≪ (1, 3, q)`; no point over `(1, 5)` is in the causal future of a point over `(0, 3)`, whatever the points of the sphere. -/
theorem schwSphere_instance : (schwSphereMetric 1).IsCkMetric ∞ ∧ (schwSphereTime 1).causality.PushUp ∧
    (∀ q : S2, (schwSphereTime 1).causality.lt ⊤ (⟨(0, 3), by norm_num, by norm_num⟩, q) (⟨(1, 3), by norm_num, by norm_num⟩, q)) ∧
      ∀ q q' : S2, ¬ (schwSphereTime 1).causality.le ⊤ (⟨(0, 3), by norm_num, by norm_num⟩, q) (⟨(1, 5), by norm_num, by norm_num⟩, q') := by
  refine ⟨schwSphereMetric_isCkMetric _, ((schwSphereMetric_isCkMetric 1).causality_pushUp _ le_rfl).2.1, fun q ↦ ?_, fun q q' h ↦ ?_⟩
  · exact lt_slice (V := ⊤) (U := ⊤) q (fun _ _ ↦ trivial) (schwTime_lt _ zero_lt_one)
  · have := schwSphereTime_abs_le zero_le_one h
    norm_num at this

end Schwarzschild

/-! ### An FLRW metric over the spheres of every dimension -/

section FLRW

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- `]0, ∞[`. -/
def posLine : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

theorem contDiffOn_dustScale (k : ℕ∞ω) : ContDiffOn ℝ k (fun t : ℝ ↦ t ^ (2 / 3 : ℝ)) posLine := fun _ ht ↦
  (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt

variable (V n) in
/-- **`-dt² + t^{4/3} γ` on `]0, ∞[ × Sⁿ`**, `γ` the round metric: the FLRW metric of scale factor `a(t) = t^{2/3}`. -/
def dustTime : TimeOrientation (flrwMetric posLine (roundMetric V n) (contDiffOn_dustScale 0).continuousOn fun _ ht ↦ Real.rpow_pos_of_pos ht _) :=
  flrwTime posLine _ _ _

/-- The metric is smooth, analytic included; the spacetime is causal; an observer at rest goes from any time to any later one; no two distinct points of one
time are related. -/
theorem dustTime_instance :
    (∀ k, (flrwMetric posLine (roundMetric V n) (contDiffOn_dustScale 0).continuousOn fun _ ht ↦ Real.rpow_pos_of_pos ht _).IsCkMetric k) ∧
      (dustTime V n).causality.IsCausal ∧
      (∀ (q : Metric.sphere (0 : V) 1) (s t : posLine), s.1 < t.1 → (dustTime V n).causality.lt ⊤ (s, q) (t, q)) ∧
      ∀ (q q' : Metric.sphere (0 : V) 1) (s : posLine), (dustTime V n).causality.le ⊤ (s, q) (s, q') → q = q' := by
  refine ⟨fun k ↦ flrwMetric_isCkMetric _ _ (isCkForm_roundMetric k) (contDiffOn_dustScale k), flrwTime_isCausal, fun q s t hst ↦ ?_, fun q q' s h ↦ ?_⟩
  · exact flrwTime_lt_slice q hst fun u hu ↦ lt_of_lt_of_le s.2 hu.1
  · exact flrwTime_eq_of_le h

/-- The scale factor `1 + |t|` is Lipschitz. -/
theorem lipschitzWith_kinkScale : LipschitzWith 1 fun t : ℝ ↦ 1 + |t| := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub]
  exact abs_abs_sub_abs_le_abs_sub s t

/-- **A scale factor that is locally Lipschitz and not differentiable at `0`**, `a(t) = 1 + |t|`: the metric `-dt² + (1 + |t|)² γ` on `ℝ × Sⁿ` is locally
Lipschitz, so its causality has push-up and is causally plain. -/
theorem kinkScale_instance : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 1 + |t|) 0 ∧
    (flrwMetric ⊤ (roundMetric V n) lipschitzWith_kinkScale.continuous.continuousOn fun t _ ↦ (by positivity : 0 < 1 + |t|)).IsLocallyLipschitz ∧
      (flrwTime ⊤ (roundMetric V n) lipschitzWith_kinkScale.continuous.continuousOn fun t _ ↦ (by positivity : 0 < 1 + |t|)).causality.PushUp ∧
      (flrwTime ⊤ (roundMetric V n) lipschitzWith_kinkScale.continuous.continuousOn fun t _ ↦ (by positivity : 0 < 1 + |t|)).causality.CausallyPlain := by
  have h1 := flrwMetric_isLocallyLipschitz (J := ⊤) (h := roundMetric V n) lipschitzWith_kinkScale.continuous.continuousOn
    (fun t _ ↦ (by positivity : 0 < 1 + |t|)) isLocallyLipschitzForm_roundMetric lipschitzWith_kinkScale.locallyLipschitz.locallyLipschitzOn
  refine ⟨fun h ↦ not_differentiableAt_abs_zero ?_, h1, TimeOrientation.causality_pushUp _ h1, TimeOrientation.causality_causallyPlain _ h1⟩
  simpa using h.const_add (-1)

end FLRW

end WarpedProduct
end Lorentz
