import Lorentz.SphereHomotopy
import Lorentz.SpacelikeDiameter

/-!
# The distance of the round metric of the sphere is the angle

Programme target T-loc-schw-interior-reach (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No Lorentzian metric here. **No label is marked.**

* **`angle_le_integral_norm_derivWithin`**: for a C¹ curve `W` of the unit sphere of an inner product space, the angle `arccos ⟨W(a), W(b)⟩` is at most `∫ |W′|`. `angle_le_of_norm_derivWithin_le`: at most
  `S(b) - S(a)` when `|W′| ≤ S′`.
* `WarpedProduct.roundSpeed`: `√γ̊(v, v)`. **`ofReal_angle_le_arcLength`**: the angle of the ends of a piecewise C^m curve of `Sⁿ`, `m ≥ 1`, is at most its length for the round metric.
* **`pathEDist_roundSpeed`**: for `n ≥ 1`, the infimum of the lengths of the piecewise smooth curves from `p` to `q` is the angle, antipodal points included. (The proof uses an arc of a great circle, which has this
  length; the statement does not say so.)

## SCOPE (disclosed)

* That the arc is the only shortest curve is not here.
* `n = 0` is excluded from the last statement: the sphere is two points, at distance `∞`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module InnerProductGeometry MeasureTheory
open scoped Manifold ContDiff ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

/-! ### Curves of the unit sphere of an inner product space -/

section Segment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : ℝ → V} {a b : ℝ}

/-- **The angle of the ends of a C¹ curve of the unit sphere is at most its length** `∫ |W′|`. -/
theorem angle_le_integral_norm_derivWithin [CompleteSpace V] (hab : a < b) (hW : ContDiffOn ℝ 1 W (Icc a b)) (h1 : ∀ t ∈ Icc a b, ‖W t‖ = 1) :
    angle (W a) (W b) ≤ ∫ t in a..b, ‖derivWithin W (Icc a b) t‖ := by
  have hdc : ContinuousOn (derivWithin W (Icc a b)) (Icc a b) := hW.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hvc : ContinuousOn (fun t ↦ ‖derivWithin W (Icc a b) t‖) (Icc a b) := hdc.norm
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hvc).bddAbove
  have hK' : ∀ t ∈ Icc a b, ‖derivWithin W (Icc a b) t‖ ≤ K := fun t ht ↦ hK (mem_image_of_mem _ ht)
  have hsub : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → uIcc s t ⊆ Icc a b := fun hs ht ↦ (ordConnected_Icc (a := a) (b := b)).uIcc_subset hs ht
  have hi : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → IntervalIntegrable (fun t ↦ ‖derivWithin W (Icc a b) t‖) volume s t := fun hs ht ↦
    (hvc.mono (hsub hs ht)).intervalIntegrable
  have ha := left_mem_Icc.2 hab.le
  have hb := right_mem_Icc.2 hab.le
  -- the chord is at most the length
  have hch : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖W t - W s‖ ≤ ∫ u in s..t, ‖derivWithin W (Icc a b) u‖ := fun s hs t ht hst ↦ by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := derivWithin W (Icc a b)) hst (hW.continuousOn.mono (Icc_subset_Icc hs.1 ht.2)) (fun u hu ↦ ?_)
      (hdc.mono (hsub hs ht)).intervalIntegrable]
    · exact intervalIntegral.norm_integral_le_integral_norm hst
    · have hu' : u ∈ Ioo a b := ⟨hs.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
      exact ((hW.differentiableOn one_ne_zero u (Ioo_subset_Icc_self hu')).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu'.1 hu'.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hba : 0 < b - a := sub_pos.2 hab
  set δ := ε / (b - a) with hδ
  have hδ0 : 0 < δ := div_pos hε hba
  let S : ℝ → ℝ := fun t ↦ (∫ u in a..t, ‖derivWithin W (Icc a b) u‖) + δ * t
  have hS : ∀ {s t}, s ∈ Icc a b → t ∈ Icc a b → S t - S s = (∫ u in s..t, ‖derivWithin W (Icc a b) u‖) + δ * (t - s) := fun {s t} hs ht ↦ by
    have := intervalIntegral.integral_interval_sub_left (hi ha ht) (hi ha hs)
    simp only [S]; linarith
  have hnn : ∀ {s t : ℝ}, s ≤ t → 0 ≤ ∫ u in s..t, ‖derivWithin W (Icc a b) u‖ := fun hst ↦ intervalIntegral.integral_nonneg hst fun _ _ ↦ norm_nonneg _
  have hcl : IsClock 0 a b (K + δ) S := by
    refine ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc (contMDiffOn_zero_iff.2 ?_), fun s hs t ht hst ↦ ?_, fun s hs t ht hst ↦ ?_⟩
    · have h2 := intervalIntegral.continuousOn_primitive_interval' (hi ha hb) (by rw [uIcc_of_le hab.le]; exact ha)
      rw [uIcc_of_le hab.le] at h2
      exact h2.add (by fun_prop)
    · have := hS hs ht
      have := hnn hst.le
      have := mul_pos hδ0 (sub_pos.2 hst)
      linarith
    · rw [hS hs ht, add_mul]
      have : ∫ u in s..t, ‖derivWithin W (Icc a b) u‖ ≤ ∫ _u in s..t, K := intervalIntegral.integral_mono_on hst (hi hs ht) (by simp)
        fun u hu ↦ hK' u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at this
      linarith
  have hWc : IsClocked 0 S a b W := ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc (contMDiffOn_zero_iff.2 hW.continuousOn), fun s hs t ht hst ↦ by
    rw [hS hs ht]
    have := mul_nonneg hδ0.le (sub_nonneg.2 hst)
    linarith [hch s hs t ht hst]⟩
  have h2 := angle_le_of_clocked hab.le hcl h1 hWc
  rw [hS ha hb, hδ, div_mul_cancel₀ _ hba.ne'] at h2
  exact h2

/-- **If `|W′| ≤ S′`, the angle of the ends of the curve `W` of the unit sphere is at most `S(b) - S(a)`.** -/
theorem angle_le_of_norm_derivWithin_le [CompleteSpace V] (hab : a < b) (hW : ContDiffOn ℝ 1 W (Icc a b)) (h1 : ∀ t ∈ Icc a b, ‖W t‖ = 1) {S S' : ℝ → ℝ}
    (hS : ContinuousOn S (Icc a b)) (hS' : ∀ t ∈ Ioo a b, HasDerivAt S (S' t) t) (h : ∀ t ∈ Ioo a b, ‖derivWithin W (Icc a b) t‖ ≤ S' t) :
    angle (W a) (W b) ≤ S b - S a :=
  (angle_le_integral_norm_derivWithin hab hW h1).trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hS (fun t ht ↦ (hS' t ht).hasDerivWithinAt)
    ((hW.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_Icc) h)

/-- The chord is at most the angle. -/
theorem norm_sub_le_angle {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : ‖p - q‖ ≤ angle p q := by
  refine abs_le_of_sq_le_sq' ?_ (angle_nonneg p q) |>.2
  rw [norm_sub_sq_of_unit hp hq, ← cos_angle_of_unit hp hq]
  linarith [Real.one_sub_sq_div_two_le_cos (x := angle p q)]

end Segment

namespace WarpedProduct

variable (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) [Fact (finrank ℝ V = n + 1)]

/-- The speed `√γ̊(v, v)` of the round metric. -/
def roundSpeed (q : Metric.sphere (0 : V) 1) (v : TangentSpace (𝓡 n) q) : ℝ := √(formAt (roundMetric V n).inner q v v)

variable {V n} {m : ℕ∞ω} {σ : ℝ → Metric.sphere (0 : V) 1} {a b : ℝ}

/-- Inside a segment where the curve is C^m, its speed is the norm of the derivative of the curve of `V`. -/
theorem roundSpeed_velocityOn (hm : m ≠ 0) (h : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) m σ (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    roundSpeed V n (σ t) (Metric.velocityOn (E := EuclideanSpace ℝ (Fin n)) σ univ t) = ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖ := by
  have hab : a < b := ht.1.trans ht.2
  have h1 := roundMetric_velocityOn hm hab h (Ioo_subset_Icc_self ht)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) σ t := ((h t (Ioo_subset_Icc_self ht)).mdifferentiableWithinAt hm).mdifferentiableAt (Icc_mem_nhds ht.1 ht.2)
  have h3 := Metric.velocityOn_subset (E := EuclideanSpace ℝ (Fin n)) (c := σ) (subset_univ (Icc a b)) h2.mdifferentiableWithinAt (uniqueDiffOn_Icc hab t (Ioo_subset_Icc_self ht))
  rw [h3] at h1
  unfold roundSpeed
  rw [h1, Real.sqrt_sq (norm_nonneg _)]

/-- The length of a curve of class C^m, `m ≥ 1`. -/
theorem arcLength_roundSpeed (hm : m ≠ 0) (hab : a < b) (h : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) m σ (Icc a b)) :
    arcLength (roundSpeed V n) σ a b = ENNReal.ofReal (∫ t in a..b, ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖) := by
  have h1 : ContDiffOn ℝ m (fun t ↦ (σ t : V)) (Icc a b) := contMDiffOn_sphere_iff.1 h
  have h2 : ContinuousOn (fun t ↦ ‖derivWithin (fun t ↦ (σ t : V)) (Icc a b) t‖) (Icc a b) :=
    (h1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (ENat.one_le_iff_ne_zero_withTop.2 hm)).norm
  rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal ((h2.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by simp only [roundSpeed_velocityOn hm h ht]

/-- **The angle of the ends of a piecewise C^m curve of `S^n`, `m ≥ 1`, is at most its length for the round metric.** -/
theorem ofReal_angle_le_arcLength (hm : m ≠ 0) (hab : a < b) (h : IsPiecewiseContMDiff (EuclideanSpace ℝ (Fin n)) m (Icc a b) σ) :
    ENNReal.ofReal (angle (σ a : V) (σ b)) ≤ arcLength (roundSpeed V n) σ a b := by
  haveI := finiteDimensional_of_fact V n
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have key : ∀ {x y}, x < y → ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) m σ (Icc x y) → ENNReal.ofReal (angle (σ x : V) (σ y)) ≤ arcLength (roundSpeed V n) σ x y := fun hxy hc ↦ by
    rw [arcLength_roundSpeed hm hxy hc]
    have h1 : ContDiffOn ℝ 1 (fun t ↦ (σ t : V)) (Icc _ _) := (contMDiffOn_sphere_iff.1 hc).of_le (ENat.one_le_iff_ne_zero_withTop.2 hm)
    exact ENNReal.ofReal_le_ofReal (angle_le_integral_norm_derivWithin (W := fun t ↦ (σ t : V)) hxy h1 fun t _ ↦ norm_eq_of_mem_sphere (σ t))
  have hglue : ∀ x y z, x < y → y < z → ENNReal.ofReal (angle (σ x : V) (σ y)) ≤ arcLength (roundSpeed V n) σ x y →
      ENNReal.ofReal (angle (σ y : V) (σ z)) ≤ arcLength (roundSpeed V n) σ y z → ENNReal.ofReal (angle (σ x : V) (σ z)) ≤ arcLength (roundSpeed V n) σ x z := by
    intro x y z hxy hyz h1 h2
    have h3 := arcLength_add (ℓ := roundSpeed V n) (c := σ) hxy.le hyz.le
    have h4 : ENNReal.ofReal (angle (σ x : V) (σ z)) ≤ ENNReal.ofReal (angle (σ x : V) (σ y)) + ENNReal.ofReal (angle (σ y : V) (σ z)) :=
      (ENNReal.ofReal_le_ofReal (angle_le_angle_add_angle (σ x : V) (σ y) (σ z))).trans ENNReal.ofReal_add_le
    exact (h4.trans (add_le_add h1 h2)).trans h3.le
  let Q : ℝ → ℝ → Prop := fun x y ↦ ENNReal.ofReal (angle (σ x : V) (σ y)) ≤ arcLength (roundSpeed V n) σ x y
  have hQ : Q a b := by
    refine interval_induction hab (fun x y z _ hxy hyz _ h1 h2 ↦ hglue x y z hxy hyz h1 h2) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · obtain ⟨x, hx, h1⟩ := h.left t (Ioc_subset_Icc_self ht) a (left_mem_Icc.2 hab.le) ht.1
      exact ⟨x, hx, fun y hy ↦ key hy.2 (h1.mono (Icc_subset_Icc_left hy.1))⟩
    · obtain ⟨x, hx, h1⟩ := h.right t (Ico_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
      exact ⟨x, hx, fun y hy ↦ key hy.1 (h1.mono (Icc_subset_Icc_right hy.2))⟩
  exact hQ

/-- **The distance `d_{S^n}` of the round metric is the angle**, `n ≥ 1`: the infimum of the lengths of the piecewise smooth curves from `p` to `q` is `arccos ⟨p, q⟩`. -/
theorem pathEDist_roundSpeed (hn : 1 ≤ n) (p q : Metric.sphere (0 : V) 1) : pathEDist (roundSpeed V n) univ p q = ENNReal.ofReal (angle (p : V) q) := by
  haveI := finiteDimensional_of_fact V n
  refine le_antisymm ?_ (le_pathEDist fun c hc ↦ ?_)
  · obtain ⟨e, he, hpe, hq⟩ := exists_eq_greatCircle (by rw [(inferInstance : Fact (finrank ℝ V = n + 1)).out]; omega) (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q)
    set φ := angle (p : V) q with hφ
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ fun t : ℝ ↦ circlePoint p he hpe (φ * t) :=
      (contMDiff_circlePoint p he hpe).comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ ↦ φ * t).contMDiff
    refine (pathEDist_le ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc hc.contMDiffOn, mapsTo_univ _ _, by simp, Subtype.ext ?_⟩).trans ?_
    · rw [mul_one]; exact hq.symm
    · rw [arcLength_roundSpeed (by simp) zero_lt_one hc.contMDiffOn]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [intervalIntegral.integral_congr (g := fun _ ↦ φ) fun t ht ↦ ?_]
      · simp
      · rw [uIcc_of_le zero_le_one] at ht
        have h1 : HasDerivAt (fun t : ℝ ↦ φ * t) φ t := by simpa using (hasDerivAt_id t).const_mul φ
        have h2 := ((hasDerivAt_greatCircle (p := (p : V)) (e := e) (φ * t)).scomp t h1).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
        change ‖derivWithin (greatCircle (p : V) e ∘ fun t ↦ φ * t) (Icc 0 1) t‖ = φ
        rw [h2, norm_smul, norm_deriv_greatCircle (norm_eq_of_mem_sphere p) he hpe, mul_one, Real.norm_of_nonneg (angle_nonneg _ _)]
  · have h1 := ofReal_angle_le_arcLength (V := V) (n := n) (by simp) zero_lt_one hc.piecewise
    rwa [hc.source, hc.target] at h1

end WarpedProduct
end Lorentz
