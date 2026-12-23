import Lorentz.Constraints.GaussCodazzi
import Lorentz.Constraints.Tensor

/-!
# The data induced on a spacelike hypersurface: the contracted equations of Gauss and Codazzi

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 4. No label is marked.

`ι : Sig → M` is a smooth spacelike hypersurface of a time-oriented manifold with a smooth Lorentzian metric `g`, `N` its future unit
normal, `(ḡ, k̄)` the induced data (`Metric.IsSpacelikeHypersurface.initialData`).

* `initialData_gauss`: **`R̄ - |k̄|² + (tr k̄)² = tr_ḡ (ι^* Ric) + Ric(N, N)`**.
* `initialData_codazzi`: **`∇̄^i k̄_{ij} w^j - d(tr k̄)(w) = Ric(dι w, N)`**.
* `satisfiesVacuumConstraints_initialData`: **the data induced by a Ricci-flat metric satisfy the vacuum constraint equations.**

The signature is `(-, +, …, +)`. The right-hand side of the first equation is `R_g + 2 Ric(N, N)`, twice the Einstein tensor on
`(N, N)` (by hand).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `ι` an embedding | ⚠ weakened: an injective immersion |
| `ι(Sig)` a Cauchy surface, `M` globally hyperbolic, connected, Hausdorff | ⚠ weakened: not used |
| `g`, `ι` smooth | ✓ carried |

## SCOPE (disclosed)

* Only the contracted equations are stated on `Sig`. Those before contraction are in coordinates, `IsNormalAlong.curvature_eq`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {Sig : Type v} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
  {g : Metric E M} {ι : Sig → M}

namespace Metric.IsSpacelikeHypersurface

variable (h : g.IsSpacelikeHypersurface K ι) (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι)

private theorem i1 : (1 : ℕ∞ω) ≤ ∞ := show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem i2 : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem i3 : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

/-- The future unit normal near `x`, read in the preferred charts at `x` and `ι x`. -/
def normalIn (x : Sig) (z : K) : E := h.normalCoord τ x ((chartAt K x).symm z)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ K] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
private theorem eventually_mem (hι : Continuous ι) (x : Sig) : ∀ᶠ z in 𝓝 (chartAt K x x), z ∈ (chartAt K x).target ∧
    (chartAt K x).symm z ∈ (chartAt K x).source ∧ ι ((chartAt K x).symm z) ∈ (chartAt E (ι x)).source := by
  have h1 := (chartAt K x).continuousAt_symm (mem_chart_target K x)
  rw [ContinuousAt, (chartAt K x).left_inv (mem_chart_source K x)] at h1
  exact Filter.Eventually.and ((chartAt K x).open_target.mem_nhds (mem_chart_target K x)) (h1.eventually (eventually_mem_source hι x))

include h in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- `D(e ∘ ι ∘ c⁻¹)(v) = de (dι (dc⁻¹ v))`, near the centre of the preferred charts. -/
private theorem fderiv_read {x : Sig} {z : K} (hz : z ∈ (chartAt K x).target ∧
    (chartAt K x).symm z ∈ (chartAt K x).source ∧ ι ((chartAt K x).symm z) ∈ (chartAt E (ι x)).source) (v : K) :
    fderiv ℝ (readIn (chartAt K x) (chartAt E (ι x)) ι) z v =
      dchart (chartAt E (ι x)) (ι ((chartAt K x).symm z)) (diffAt E K ι ((chartAt K x).symm z) (dsymm (chartAt K x) z v)) := by
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  have h1 := fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero ((chartAt K x).symm z)) hc
    (IsManifold.chart_mem_maximalAtlas (ι x)) hz.2.1 hz.2.2 (dsymm (chartAt K x) z v)
  have h2 : dchart (chartAt K x) ((chartAt K x).symm z) (dsymm (chartAt K x) z v) = v :=
    congrArg (fun L : K →L[ℝ] K ↦ L v) (dchart_comp_dsymm hc hz.1)
  rw [(chartAt K x).right_inv hz.1, h2] at h1
  exact h1

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) ∞ Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] in
private theorem normalIn_eq {x : Sig} {z : K} (hz : ι ((chartAt K x).symm z) ∈ (chartAt E (ι x)).source) : h.normalIn τ x z =
    dchart (chartAt E (ι x)) (ι ((chartAt K x).symm z)) (h.unitNormal τ ((chartAt K x).symm z)) := by
  rw [dchart_chartAt_eq_toCoord hz]; rfl

/-- `ḡ` read in the preferred chart is the pull-back of the coefficients of `g`. -/
theorem metricIn_eventuallyEq (x : Sig) : (h.initialData τ hg hι).metricIn (chartAt K x) =ᶠ[𝓝 (chartAt K x x)]
    pullField (g.coordIn (chartAt E (ι x))) (readIn (chartAt K x) (chartAt E (ι x)) ι) := by
  filter_upwards [eventually_mem (E := E) hι.continuous x] with z hz
  ext v w
  rw [pullField_apply, h.fderiv_read hz, h.fderiv_read hz]
  exact g.val_eq_coordIn (IsManifold.chart_mem_maximalAtlas (ι x)) hz.2.2 _ _

/-- `k̄` read in the preferred chart is the second fundamental form of the map read in charts. -/
theorem secondIn_eventuallyEq (x : Sig) : (h.initialData τ hg hι).secondIn (chartAt K x) =ᶠ[𝓝 (chartAt K x x)]
    Lorentz.secondIn (g.coordIn (chartAt E (ι x))) (readIn (chartAt K x) (chartAt E (ι x)) ι) (h.normalIn τ x) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le i2
  haveI : IsManifold 𝓘(ℝ, K) 2 Sig := .of_le i2
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  filter_upwards [eventually_mem (E := E) hι.continuous x] with z hz
  ext v w
  have h1 := h.secondFundamentalForm_eq_chart τ (hg.of_le i1) (hι.of_le i2) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (ι x)) hz.2.1 hz.2.2 (dsymm (chartAt K x) z v) (dsymm (chartAt K x) z w)
  have h2 : ∀ v, dchart (chartAt K x) ((chartAt K x).symm z) (dsymm (chartAt K x) z v) = v := fun v ↦
    congrArg (fun L : K →L[ℝ] K ↦ L v) (dchart_comp_dsymm hc hz.1)
  rw [h2, h2, hessIn, (chartAt K x).right_inv hz.1, ← h.normalIn_eq τ hz.2.2] at h1
  exact h1

include hg hι in
/-- In the preferred charts, the hypersurface is one in the sense of `IsNormalAlong`. -/
theorem isNormalAlong (x : Sig) : IsNormalAlong (g.coordIn (chartAt E (ι x)))
    (readIn (chartAt K x) (chartAt E (ι x)) ι) (h.normalIn τ x) (chartAt K x x) := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le i3
  haveI : IsManifold 𝓘(ℝ, K) 3 Sig := .of_le i3
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  have he : chartAt E (ι x) ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas (ι x)
  have hy := readIn_apply (e := chartAt E (ι x)) (ι := ι) (mem_chart_source K x)
  have hev := eventually_mem (E := E) (K := K) hι.continuous x
  have hxt := mem_chart_target E (ι x)
  refine ⟨h.finrank_add_one, g.coordIn_symm _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hy]
    exact (hg.of_le i2).contDiffAt_coordIn (k := 3) (by norm_num) (IsManifold.chart_mem_maximalAtlas (ι x)) hxt
  · rw [hy]
    filter_upwards [(chartAt E (ι x)).open_target.mem_nhds hxt] with y hy
    exact g.isInvertible_coordIn he hy
  · exact contDiffAt_readIn ((hι x).of_le i3) (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (ι x))
      (mem_chart_source K x) (mem_chart_source E (ι x))
  · exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp_of_eq (g := h.normalCoord τ x) (f := (chartAt K x).symm)
      (h.contMDiffAt_normalCoord τ (hg.of_le i1) (hι.of_le i2) (by norm_num) x) (contMDiffAt_symm_of_mem_maximalAtlas hc
        (mem_chart_target K x)) ((chartAt K x).left_inv (mem_chart_source K x)))
  · filter_upwards [hev, (h.metricIn_eventuallyEq τ hg hι x)] with z hz hz'
    rw [← hz']
    exact InitialData.isInvertible_metricIn (D := h.initialData τ hg hι) hc hz.1
  · filter_upwards [hev] with z hz w
    rw [h.normalIn_eq τ hz.2.2, h.fderiv_read hz]
    exact h.coordIn_unitNormal τ he hz.2.2 _
  · filter_upwards [hev] with z hz
    rw [h.normalIn_eq τ hz.2.2]
    exact (g.val_eq_coordIn he hz.2.2 _ _).symm.trans (h.unitNormal_spec τ _).2.1

include h in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
/-- The derivative of `ι` read in the preferred charts, at their centre. -/
private theorem fderiv_read_center (x : Sig) (v : K) :
    fderiv ℝ (readIn (chartAt K x) (chartAt E (ι x)) ι) (chartAt K x x) v = diffAt E K ι x v := by
  have h1 := fderiv_readIn (h.contMDiff.mdifferentiable one_ne_zero x) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (ι x)) (mem_chart_source K x) (mem_chart_source E (ι x)) v
  rw [dchart_chartAt, dchart_chartAt] at h1
  exact h1

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
private theorem normalIn_center (x : Sig) : h.normalIn τ x (chartAt K x x) = h.unitNormal τ x := by
  have hs : (chartAt K x).symm (chartAt K x x) = x := (chartAt K x).left_inv (mem_chart_source K x)
  have h1 := dchart_chartAt_eq_toCoord (E := E) (mem_chart_source E (ι x))
  unfold normalIn normalCoord
  rw [hs, ← h1, dchart_chartAt]; rfl

/-- The pull-back `ι^* Ric` of the Ricci tensor of `g`, a form on `T_x Sig`. -/
def pullRicci (g : Metric E M) (ι : Sig → M) (x : Sig) : K →L[ℝ] K →L[ℝ] ℝ :=
  gram (LinearMap.toContinuousBilinearMap (E := E) (F := E) (g.ricci (ι x))) (diffAt E K ι x)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ K] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
theorem pullRicci_apply (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x) :
    pullRicci (K := K) g ι x v w = g.ricci (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) := rfl

/-- **The contracted equation of Gauss**: for the data `(ḡ, k̄)` induced on a smooth spacelike hypersurface,
`R̄ - |k̄|² + (tr k̄)² = tr_ḡ (ι^* Ric) + Ric(N, N)`, `N` the future unit normal, for any smooth `g`. -/
theorem initialData_gauss (x : Sig) :
    (h.initialData τ hg hι).scalarCurvature x - (h.initialData τ hg hι).normSq x + (h.initialData τ hg hι).trace x ^ 2 =
      formTrace (formAt (h.initialData τ hg hι).metric.inner x) (pullRicci g ι x) +
        g.ricci (ι x) (h.unitNormal τ x) (h.unitNormal τ x) := by
  set D := h.initialData τ hg hι with hD
  have hc : chartAt K x ∈ IsManifold.maximalAtlas 𝓘(ℝ, K) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  have hx := mem_chart_source K x
  have h1 := h.metricIn_eventuallyEq τ hg hι x
  have h2 := h.secondIn_eventuallyEq τ hg hι x
  have key := (h.isNormalAlong τ hg hι x).trace_ricci_eq
  have hb : formAt D.metric.inner x = D.metricIn (chartAt K x) (chartAt K x x) := by
    ext v w
    have := apply_eq_formIn (T := D.metric.inner) hc hx v w
    rw [dchart_chartAt] at this
    exact this
  have hf : fderiv ℝ (readIn (chartAt K x) (chartAt E (ι x)) ι) (chartAt K x x) = diffAt E K ι x :=
    ContinuousLinearMap.ext (h.fderiv_read_center x)
  rw [← scalarCurvIn_congr h1, ← h1.eq_of_nhds, ← h2.eq_of_nhds, h.normalIn_center, hf, readIn_apply hx, ← hb] at key
  rw [InitialData.normSq_eq_chart hc hx, InitialData.trace_eq_chart hc hx, ← hb]
  exact key

/-- **The contracted equation of Codazzi**: for the data `(ḡ, k̄)` induced on a smooth spacelike hypersurface,
`∇̄^i k̄_{ij} w^j - d(tr k̄)(w) = Ric(dι w, N)`, `N` the future unit normal, for any smooth `g`. -/
theorem initialData_codazzi (x : Sig) (w : TangentSpace 𝓘(ℝ, K) x) :
    (h.initialData τ hg hι).divergence x w - (h.initialData τ hg hι).dTrace x w =
      g.ricci (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) (h.unitNormal τ x) := by
  have hx := mem_chart_source K x
  have h1 := h.metricIn_eventuallyEq τ hg hι x
  have h2 := h.secondIn_eventuallyEq τ hg hι x
  have key := (h.isNormalAlong τ hg hι x).ricci_normal_eq w
  have h3 : (fun y ↦ formTrace (pullField (g.coordIn (chartAt E (ι x))) (readIn (chartAt K x) (chartAt E (ι x)) ι) y)
      (Lorentz.secondIn (g.coordIn (chartAt E (ι x))) (readIn (chartAt K x) (chartAt E (ι x)) ι) (h.normalIn τ x) y))
      =ᶠ[𝓝 (chartAt K x x)] fun y ↦ formTrace ((h.initialData τ hg hι).metricIn (chartAt K x) y)
        ((h.initialData τ hg hι).secondIn (chartAt K x) y) := by
    filter_upwards [h1, h2] with y a b
    rw [a, b]
  rw [← divIn_congr h1 h2, h3.fderiv_eq, h.normalIn_center, h.fderiv_read_center, readIn_apply hx] at key
  rw [InitialData.dTrace_eq_chart (IsManifold.chart_mem_maximalAtlas x) hx, dchart_chartAt]
  exact key.symm

/-- **The data induced on a smooth spacelike hypersurface by a Ricci-flat metric satisfy the vacuum constraint equations.** -/
theorem satisfiesVacuumConstraints_initialData (hric : IsRicciFlat M g) :
    (h.initialData τ hg hι).SatisfiesVacuumConstraints := by
  refine ⟨fun x ↦ ?_, fun x w ↦ ?_⟩
  · have h1 : pullRicci (K := K) g ι x = 0 := by
      ext v w
      rw [pullRicci_apply, hric.ricci_eq_zero]; rfl
    rw [h.initialData_gauss τ hg hι, h1, formTrace_zero, hric.ricci_eq_zero, zero_add]; rfl
  · rw [h.initialData_codazzi τ hg hι, hric.ricci_eq_zero]; rfl

end Metric.IsSpacelikeHypersurface

end Lorentz
