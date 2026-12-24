import Lorentz.ChartTwoEnds.ShortCurves
import Lorentz.FlrwInextendible
import Lorentz.FlrwHyperbolicModel

/-!
# The hypotheses hold: FLRW slices, and the half of the static cylinder (Sbierski 2312.07443, § 4.2)

Programme target T-loc-c0-chart-two-ends (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the paper has no ledger.

* `WarpedProduct.flrwTime_isCauchyTime`: on `]0, ∞[ × F` with an FLRW metric, `T = t` is a Cauchy time function as soon as its slices are Cauchy hypersurfaces. `flrwSphere_isCauchyTime`: it is so for the sphere.
  `flrwHyp_isCauchyTime`: and for `K = -1`, the spacetimes of Theorem 1.6.
* **`WarpedProduct.half_instance_twoEnds`**: the half `{t < 0}` of the static cylinder `ℝ × S^d`, time-reversed, `d ≥ 2`, with `T = -t`: the whole set-up exists there, with its slices and its short curves.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace WarpedProduct

universe v w

section Flrw

variable {E' : Type v} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type w} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {J : Opens ℝ} {m : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') m E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)}
  {a : ℝ → ℝ} {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}

omit [IsManifold 𝓘(ℝ, E') 1 F] in
theorem contMDiff_time : ContMDiff 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) ∞ (fun x : J × F ↦ x.1.1) := contMDiff_subtype_val.comp contMDiff_fst

omit [IsManifold 𝓘(ℝ, E') 1 F] in
/-- The differential of `t` is `(s, b) ↦ s`. -/
theorem mfderiv_time (x : J × F) (v : ℝ × E') : (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun x : J × F ↦ x.1.1) x v : ℝ) = v.1 :=
  (mfderiv_opens_val_comp ((contMDiff_fst (n := 1)).mdifferentiable one_ne_zero x) v).trans (mfderiv_fst x v)

omit [TopologicalSpace F] in
theorem timeSlice_eq (t₀ : J) : range (timeSlice (F := F) t₀) = (fun x : J × F ↦ x.1.1) ⁻¹' {t₀.1} := by
  rw [range_timeSlice]; ext x; exact Subtype.ext_iff

/-- **The time of an FLRW spacetime over `]0, ∞[` is a Cauchy time function**, if its slices are Cauchy hypersurfaces. -/
theorem flrwTime_isCauchyTime {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t} [IsManifold 𝓘(ℝ, E') ∞ F] [T2Space F] (hdim : 2 ≤ finrank ℝ (ℝ × E'))
    (H : ∀ t₀ : posLine, (flrwTime posLine h ha ha0).IsCauchyHypersurface E' (timeSlice (F := F) t₀)) : (flrwTime posLine h ha ha0).IsCauchyTime fun x ↦ x.1.1 where
  isTemporal := ⟨contMDiff_time.of_le (by simp), fun x v hv ↦ by rw [mfderiv_time]; exact (flrwTime_isFutureCausal_iff.1 hv).1⟩
  contMDiff := contMDiff_time
  pos x := x.1.2
  preperfect t ht := by rw [← timeSlice_eq (⟨t, ht⟩ : posLine)]; exact (H ⟨t, ht⟩).isEmbeddedHypersurface.preperfect hdim
  isMetOnce t ht := by rw [← timeSlice_eq (⟨t, ht⟩ : posLine)]; exact (H ⟨t, ht⟩).isMetOnce

end Flrw

/-- **The closed FLRW spacetimes of Theorem 1.5 have a Cauchy time function**. -/
theorem flrwSphere_isCauchyTime {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)] {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}
    (haC : ContDiffOn ℝ 2 a posLine) (hn : 1 ≤ n) : (flrwSphere V n ha ha0).IsCauchyTime fun x : posLine × Metric.sphere (0 : V) 1 ↦ x.1.1 :=
  flrwTime_isCauchyTime (F := Metric.sphere (0 : V) 1) (E' := EuclideanSpace ℝ (Fin n)) (h := roundMetric V n) (a := a) (ha := ha) (ha0 := ha0) (by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega) fun t₀ ↦ flrwSphere_isCauchyHypersurface haC hn t₀

/-- **The FLRW spacetimes with `K = -1` have a Cauchy time function**, `T = t`: those of Theorem 1.6, `d ≥ 1`, `a > 0` continuous. -/
theorem flrwHyp_isCauchyTime {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hd : 1 ≤ finrank ℝ V) {a : ℝ → ℝ} (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) :
    (flrwHyp V ha ha0).IsCauchyTime fun x : posLine × V ↦ x.1.1 :=
  flrwTime_isCauchyTime (by rw [finrank_prod, finrank_self]; omega) fun t₀ ↦ flrw_hyp_isCauchyHypersurface ordConnected_posLine hd t₀

private theorem fact_dim (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_dim

/-- `T = -t` is a Cauchy time function of the half `{t < 0}` of the static cylinder, time-reversed. -/
theorem half_isCauchyTime {d : ℕ} (hd : 1 ≤ d) : (halfCylTime d).reverse.IsCauchyTime fun x ↦ -x.1.1 := by
  have hS : ∀ t₀ : negLine, (halfCylTime d).IsCauchyHypersurface (EuclideanSpace ℝ (Fin d)) (timeSlice (F := unitSph d) t₀) := fun t₀ ↦
    flrwTime_isCauchyHypersurface (ha := continuousOn_const) (ha0 := fun _ _ ↦ one_pos) (isBoundedEmbedding_sphere (V := EuclideanSpace ℝ (Fin (d + 1))) (n := d)) (J := negLine)
      ordConnected_Iio (a := fun _ ↦ 1) contDiffOn_const (isCkForm_roundMetric 2) (by rwa [finrank_euclideanSpace_fin]) t₀
  have hdim : 2 ≤ finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  have hset : ∀ (t : ℝ) (ht : 0 < t), range (timeSlice (F := unitSph d) (⟨-t, neg_lt_zero.2 ht⟩ : negLine)) = (fun x : negLine × unitSph d ↦ -x.1.1) ⁻¹' {t} := fun t ht ↦ by
    rw [timeSlice_eq]; ext x
    change x.1.1 = -t ↔ -x.1.1 = t
    constructor <;> intro h1 <;> linarith
  have hsm : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) ∞ (fun x : negLine × unitSph d ↦ -x.1.1) := contMDiff_time.neg
  refine ⟨⟨hsm.of_le (by simp), fun x v hv ↦ ?_⟩, hsm, fun x ↦ neg_pos.2 x.1.2, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h1 := (flrwTime_isFutureCausal_iff.1 (TimeOrientation.reverse_isFutureCausal_iff.1 hv)).1
    have h2 : (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, ℝ) (fun x : negLine × unitSph d ↦ -x.1.1) x v : ℝ) = -v.1 := by
      have h3 := ((contMDiff_time (J := negLine) (F := unitSph d) (E' := EuclideanSpace ℝ (Fin d))).mdifferentiable (by simp) x).hasMFDerivAt.neg
      exact (congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) h3.mfderiv).trans (congrArg Neg.neg (mfderiv_time x v))
    rw [h2]; exact h1
  · rw [← hset t ht]; exact (hS _).isEmbeddedHypersurface.preperfect hdim
  · rw [← hset t ht]; exact (hS _).isMetOnce.reverse

/-- **An instance**, `d ≥ 2`: the half `{t < 0}` of the static cylinder `ℝ × S^d`, time-reversed, in the cylinder, with the time function `T = -t` and `S = {T = 1}`. Near `(0, q₀)` there are the chart, the points and
the curves of `TwoEnds`, and for all small `t` a curve of `{T = t}` between the two, of length at most `lengthBound δ ε₁`. This spacetime is not one of Theorem 1.6. -/
theorem half_instance_twoEnds {d : ℕ} (hd : 2 ≤ d) (q₀ : unitSph d) (i : Fin d) :
    ∃ (X : (halfCylTime d).reverse.IsExtensionOfClass (wholeMetric d) ⊤ 0 (halfIncl d)) (p : ℝ × unitSph d) (f : EuclideanSpace ℝ (Fin d) → ℝ) (ε₀ ε₁ : ℝ) (ψ : OpenPartialHomeomorph (ℝ × unitSph d) (CoordSpace d))
      (h : IsPastBoundaryChart (wholeMetric d) (halfIncl d) (halfCylTime d).reverse ((fun x ↦ -x.1.1) ⁻¹' {1}) (coneDelta d) ε₀ ε₁ f ψ p) (σ : TimeOrientation ((wholeMetric d).restrict (chartDomain ψ)))
      (e : h.TwoEnds σ X i), ∃ t₁ > 0, ∀ t ∈ Ioo 0 t₁, ∃ c : ℝ → negLine × unitSph d,
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin d)) ∞ c (Icc 0 1) ∧ (∀ v ∈ Icc (0 : ℝ) 1, (c v).1.1 = -t) ∧ (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 0 = e.γ₁ a) ∧ (∃ a ∈ Ioo (0 : ℝ) (1 / 2), c 1 = e.γ₂ a) ∧
        ∫ v in (0 : ℝ)..1, √((flrwMetric negLine (roundSph d) (a := fun _ ↦ 1) continuousOn_const fun _ _ ↦ one_pos).val (c v) (Metric.velocityOn (E := ℝ × EuclideanSpace ℝ (Fin d)) c (Icc 0 1) v)
          (Metric.velocityOn (E := ℝ × EuclideanSpace ℝ (Fin d)) c (Icc 0 1) v)) ≤ lengthBound (coneDelta d) ε₁ := by
  have hd1 : 1 ≤ d := by omega
  have X := (half_isExtensionOfClass d hd1 q₀).congr (halfCylTime d).reverse
  have hfr : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin d)) = d + 1 := by rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]
  have hT := half_isCauchyTime hd1
  obtain ⟨p, f, ε₀, ε₁, ψ, h, σ, -, hσ, hr, ⟨e⟩⟩ := exists_chartTwoEnds X hfr hd (hT.preperfect 1 one_pos) (hT.isMetOnce 1 one_pos) (q := (0, q₀))
    (by rw [TimeOrientation.pastBoundary_reverse]; exact zero_mem_futureBoundary_half d hd1 q₀) (coneDelta_pos d) le_rfl univ_mem i
  obtain ⟨t₁, ht₁, H⟩ := e.exists_short_curves le_rfl hσ hr hT
  refine ⟨X, p, f, ε₀, ε₁, ψ, h, σ, e, t₁, ht₁, fun t ht ↦ ?_⟩
  obtain ⟨c, h1, h2, h3, h4, -, -, h5⟩ := H t ht
  exact ⟨c, h1, fun v hv ↦ by have := h2 v hv; linarith, h3, h4, h5⟩

end WarpedProduct

end Lorentz
