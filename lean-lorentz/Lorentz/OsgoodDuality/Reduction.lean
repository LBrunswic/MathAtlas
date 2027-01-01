import Lorentz.OsgoodDuality.Statement
import Lorentz.OsgoodDuality.MollifyTime
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The weak equation for curves with values in a space of finite dimension

Programme target `T-lor-osgood-duality`, step 4. A finite family of `𝒱` is in the image of an injective linear map `L : EuclideanSpace ℝ (Fin d) → 𝒱`
(`exists_chart`); the weak equation, stated for the functions `c(t) e`, holds for the curves `L (ψ t)`, `ψ` of class `C²`, `ψ = 0` for `t ≥ T`, without
condition at `t = 0` (`weak_curve`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace Lorentz.OsgoodDuality

variable {𝒱 H : Type*} [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T τ : ℝ} {J D : 𝒱 →ₗ[ℝ] H} {G B C : ℝ → H →L[ℝ] H} {w W : ℝ → H}

/-- A finite family is in the image of an injective linear map from a Euclidean space. -/
theorem exists_chart {n : ℕ} (e : Fin n → 𝒱) :
    ∃ (d : ℕ) (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] 𝒱) (x : Fin n → EuclideanSpace ℝ (Fin d)), Function.Injective L ∧ ∀ i, L (x i) = e i := by
  let S := Submodule.span ℝ (range e)
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (finite_range e)
  let φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ S)) ≃ₗ[ℝ] S :=
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ S) → ℝ)).trans (Module.finBasis ℝ S).equivFun.symm
  refine ⟨_, S.subtype ∘ₗ φ.toLinearMap, fun i ↦ φ.symm ⟨e i, Submodule.subset_span (mem_range_self i)⟩, ?_, fun i ↦ ?_⟩
  · exact S.injective_subtype.comp φ.injective
  · simp

theorem integrable_inner_of_memLp {f g : ℝ → H} {μ : Measure ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) : Integrable (fun t ↦ ⟪f t, g t⟫) μ := by
  refine (hf.norm.integrable_sq.add hg.norm.integrable_sq).mono' (hf.1.inner hg.1) (Eventually.of_forall fun t ↦ ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f t‖ - ‖g t‖), sq_nonneg ‖f t‖, sq_nonneg ‖g t‖]

/-- The integrand of the weak equation is integrable. -/
theorem integrable_weak {f g k : ℝ → H} {μ : Measure ℝ} {P Q R : ℝ → H} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ) (hP : MemLp P 2 μ)
    (hQ : MemLp Q 2 μ) (hR : MemLp R 2 μ) : Integrable (fun t ↦ ⟪f t, P t⟫ - ⟪g t, Q t⟫ - ⟪k t, R t⟫) μ :=
  ((integrable_inner_of_memLp hf hP).sub (integrable_inner_of_memLp hg hQ)).sub (integrable_inner_of_memLp hk hR)

omit [InnerProductSpace ℝ H] in
/-- A continuous curve is square integrable on a segment. -/
theorem memLp_of_continuous {f : ℝ → H} (hf : Continuous f) : MemLp f 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hf.continuousOn
  haveI : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  exact MemLp.of_bound hf.aestronglyMeasurable M ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ hM t (Ioc_subset_Icc_self ht)))

/-- A bounded operator with continuous dependence on the time keeps the square integrable curves. -/
theorem MemLp.clm_apply_continuous {A : ℝ → H →L[ℝ] H} (hA : Continuous A) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    MemLp (fun t ↦ A t (f t)) 2 (volume.restrict (Ioc 0 T)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hA.continuousOn
  refine hf.of_le_mul (c := M) ?_ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht ↦ ?_))
  · exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := H) (F := H)).continuous.comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)
  · exact (A t).le_of_opNorm_le (hM t (Ioc_subset_Icc_self ht)) _

/-- **The weak equation for a curve** `t ↦ L (ψ t)`, `ψ` of class `C²` with values in a space of finite dimension, `ψ = 0` for `t ≥ T`. Nothing is asked
at `t = 0`. -/
theorem weak_curve (hT : 0 ≤ T) (hτ : 0 < τ) (hsol : IsWeakSolutionLower J D G B C T τ w W)
    (hG : Continuous G) (hB : Continuous B) (hW : MemLp W 2 (volume.restrict (Ioc 0 T)))
    (hCw : MemLp (fun t ↦ C t (w t)) 2 (volume.restrict (Ioc 0 T)))
    {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] 𝒱) {ψ : ℝ → EuclideanSpace ℝ (Fin d)} (hψ : ContDiff ℝ 2 ψ) (hψT : ∀ t, T ≤ t → ψ t = 0) :
    ∫ t in Ioc 0 T, (⟪G t (W t), J (L (deriv ψ t)) + D (L (ψ t))⟫ - ⟪W t, B t (J (L (ψ t)))⟫ - ⟪C t (w t), J (L (ψ t))⟫) = 0 := by
  -- the cut-off in the past
  let χ : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + τ) * (2 / τ))
  have hχ : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχ0 : ∀ t ≤ -τ, χ t = 0 := fun t ht ↦
    Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hχ1 : ∀ t, -τ / 2 ≤ t → χ t = 1 := fun t ht ↦ by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : 1 = τ / 2 * (2 / τ) := by field_simp
    rw [h1]
    gcongr
    linarith
  let e : Fin d → 𝒱 := fun j ↦ L (EuclideanSpace.single j 1)
  have hL : ∀ u, L u = ∑ j, u j • e j := fun u ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr u]
    simp [e, map_sum]
  let c : Fin d → ℝ → ℝ := fun j t ↦ χ t * ψ t j
  have hψj : ∀ j, ContDiff ℝ 2 fun t ↦ ψ t j := fun j ↦ (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff.comp hψ
  have hc : ∀ j, ContDiff ℝ 2 (c j) := fun j ↦ hχ.mul (hψj j)
  have hcv : ∀ j, ∀ t ∈ Ioc 0 T, c j t = ψ t j ∧ deriv (c j) t = deriv ψ t j := by
    intro j t ht
    refine ⟨by simp [c, hχ1 t (by linarith [ht.1])], ?_⟩
    have h1 : c j =ᶠ[𝓝 t] fun t ↦ ψ t j := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      simp [c, hχ1 s (by linarith [mem_Ioi.1 hs])]
    rw [h1.deriv_eq]
    have h2 : HasDerivAt ψ (deriv ψ t) t := (hψ.differentiable two_ne_zero t).hasDerivAt
    exact ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h2).deriv
  have h0 : ∀ j, ∫ t in Ioc 0 T, (⟪G t (W t), deriv (c j) t • J (e j) + c j t • D (e j)⟫ - ⟪W t, B t (c j t • J (e j))⟫
      - ⟪C t (w t), c j t • J (e j)⟫) = 0 := by
    intro j
    rw [← intervalIntegral.integral_of_le hT]
    exact hsol (e j) (c j) (hc j) (fun t ht ↦ by simp [c, hχ0 t ht]) fun t ht ↦ by simp [c, hψT t ht]
  have hi : ∀ j, Integrable (fun t ↦ ⟪G t (W t), deriv (c j) t • J (e j) + c j t • D (e j)⟫ - ⟪W t, B t (c j t • J (e j))⟫
      - ⟪C t (w t), c j t • J (e j)⟫) (volume.restrict (Ioc 0 T)) := by
    intro j
    have h1 : Continuous (c j) := (hc j).continuous
    have h2 : Continuous (deriv (c j)) := (hc j).continuous_deriv (by norm_num)
    have h3 : Continuous fun t ↦ c j t • J (e j) := h1.smul continuous_const
    exact integrable_weak (MemLp.clm_apply_continuous hG hW) hW hCw
      (memLp_of_continuous ((h2.smul continuous_const).add (h1.smul continuous_const))) (memLp_of_continuous (hB.clm_apply h3)) (memLp_of_continuous h3)
  have h1 := integral_finsetSum (μ := volume.restrict (Ioc 0 T)) Finset.univ fun j _ ↦ hi j
  rw [Finset.sum_eq_zero fun j _ ↦ h0 j] at h1
  refine Eq.trans ?_ h1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have e1 : J (L (deriv ψ t)) + D (L (ψ t)) = ∑ j, (deriv (c j) t • J (e j) + c j t • D (e j)) := by
    rw [hL, hL, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hcv j t ht).1, (hcv j t ht).2, map_smul, map_smul]
  have e2 : J (L (ψ t)) = ∑ j, c j t • J (e j) := by
    rw [hL, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hcv j t ht).1, map_smul]
  rw [e1, e2, map_sum, inner_sum, inner_sum, inner_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]

end Lorentz.OsgoodDuality
