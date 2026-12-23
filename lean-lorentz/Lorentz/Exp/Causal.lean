import Lorentz.Exp.Manifold

/-!
# The exponential map on causal vectors

For a time-oriented metric and `v ∈ T_x M` in the domain of `exp`:

* `Metric.isFutureTimelike_exp_smul`, `Metric.isFutureCausal_exp_smul`: if `v` is timelike and
  future-directed, so is the velocity of `t ↦ exp (t v)` at every `t ∈ [0, 1]`; the same for causal.
* `Metric.timelikeStep_exp`, `Metric.causalStep_exp`: if moreover the geodesic stays in the open set
  `U`, it is an arc of `≪_U`, or `≤_U`, from `x` to `exp v`; `Metric.lt_exp`, `Metric.le_exp` for the
  causality of the metric.
* `Metric.eventually_exp_smul_mem`: for `p` near a zero vector at `x ∈ U`, the geodesic of initial
  velocity `p` is defined over `[0, 1]` and stays in `U`.
* `Metric.eventually_lt_exp`, `Metric.eventually_le_exp`: so `π p ≪_U exp p` for `p` timelike and
  future-directed near a zero vector at a point of `U`, and `π p ≤_U exp p` for `p` causal.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C^n, `n ≥ 2`, on a C^{n+1} manifold | ✓ carried, at `n = 2` |
| `M` Hausdorff, `g.IsStrong` | ✓ carried |

## SCOPE (disclosed)

* Only the implication from the vector to the relation. That every point near `x` in the chronological
  future of `x` is reached by a timelike geodesic is in
  `Lorentz.ConvexCausality`.
* The past is the future of `τ.reverse`; it is not restated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 3 M]
  [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]

namespace Metric

variable {g : Metric E M} [g.IsStrong] {τ : TimeOrientation g} {U : Opens M} {x : M}
  {v : TangentSpace 𝓘(ℝ, E) x}

/-- A geodesic `t ↦ exp (t v)` over `[0, 1]` with `v` timelike and future-directed has velocities
timelike and future-directed. -/
theorem isFutureTimelike_exp_smul (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureTimelike v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    τ.IsFutureTimelike (velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) t) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg hp
  have h3 : (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureTimelike p.2)
      ⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) 0⟩ := by
    rw [h2]; exact hv
  exact h1.isFutureTimelike (hg.of_le (by norm_num)) ordConnected_Icc (left_mem_Icc.2 zero_le_one) ht
    h3

/-- The same for a causal `v`. -/
theorem isFutureCausal_exp_smul (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureCausal v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    τ.IsFutureCausal (velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) t) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg hp
  have h3 : (fun p : TangentBundle 𝓘(ℝ, E) M ↦ τ.IsFutureCausal p.2)
      ⟨g.exp ⟨x, (0 : ℝ) • v⟩, velocityOn (fun t : ℝ ↦ g.exp ⟨x, t • v⟩) (Icc 0 1) 0⟩ := by
    rw [h2]; exact hv
  exact h1.isFutureCausal (hg.of_le (by norm_num)) ordConnected_Icc (left_mem_Icc.2 zero_le_one) ht h3

/-- **A timelike step**: the geodesic of initial velocity `v`, timelike and future-directed, if it
stays in `U` over `[0, 1]`. -/
theorem timelikeStep_exp (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureTimelike v)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ U) : τ.TimelikeStep U x (g.exp ⟨x, v⟩) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have h := (isGeodesicOn_exp_smul hg hp).2.1.timelikeStep (hg.of_le (by norm_num)) hU
    (isFutureTimelike_exp_smul hg hp hv (left_mem_Icc.2 zero_le_one))
  simp only [zero_smul, one_smul] at h
  rwa [(exp_zero hg x).2] at h

/-- **A causal step**: the same for `v` causal. -/
theorem causalStep_exp (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureCausal v)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ U) : τ.CausalStep U x (g.exp ⟨x, v⟩) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have h := (isGeodesicOn_exp_smul hg hp).2.1.causalStep (hg.of_le (by norm_num)) hU
    (isFutureCausal_exp_smul hg hp hv (left_mem_Icc.2 zero_le_one))
  simp only [zero_smul, one_smul] at h
  rwa [(exp_zero hg x).2] at h

/-- `x ≪_U exp v` for `v` timelike and future-directed, when the geodesic stays in `U`. -/
theorem lt_exp (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureTimelike v)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ U) : τ.causality.lt U x (g.exp ⟨x, v⟩) :=
  .single (timelikeStep_exp hg hp hv hU)

/-- `x ≤_U exp v` for `v` causal and future-directed, when the geodesic stays in `U`. -/
theorem le_exp (hg : g.IsCkMetric 2)
    (hp : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain) (hv : τ.IsFutureCausal v)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨x, t • v⟩ ∈ U) : τ.causality.le U x (g.exp ⟨x, v⟩) :=
  .inr (.single (causalStep_exp hg hp hv hU))

/-- **Short geodesics stay in `U`**, uniformly in the base point near `x ∈ U`. -/
theorem eventually_exp_smul_mem (hg : g.IsCkMetric 2) (hx : x ∈ U) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M), p ∈ g.expDomain ∧
      ∀ t ∈ Icc (0 : ℝ) 1, g.exp ⟨p.1, t • p.2⟩ ∈ U := by
  set e := chartAt E x
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas x
  have hxe : x ∈ e.source := mem_chart_source E x
  have hy : e x ∈ e.target := e.map_source hxe
  have hW : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.continuousAt_symm hy).preimage_mem_nhds
      (by rw [e.left_inv hxe]; exact U.isOpen.mem_nhds hx)
  obtain ⟨δ, hδ, ρ, hρ, w, -, h1, -⟩ := exists_uniform_normal_ball (m := 1) one_ne_zero (n := 2)
    (k := 3) (by norm_num) (by norm_num) hg he hy hW
  have h2 := tendsto_coordVec (E := E) x (prod_mem_nhds (_root_.Metric.ball_mem_nhds (e x) hδ)
    (_root_.Metric.ball_mem_nhds (0 : E) hρ))
  filter_upwards [h2, eventually_coordVec_mem hg x] with p hp hp'
  obtain ⟨h3, h4⟩ := h1 _ hp.1 _ hp.2
  refine ⟨(exp_eq_expIn hg he hp'.1 hp'.2).1, fun t ht ↦ ?_⟩
  have h5 : coordVec e (⟨p.1, t • p.2⟩ : TangentBundle 𝓘(ℝ, E) M) = (e p.1, t • dchart e p.1 p.2) :=
    Prod.ext rfl ((dchart e p.1).map_smul t p.2)
  rw [(exp_eq_expIn hg he (p := ⟨p.1, t • p.2⟩) hp'.1
    (by rw [h5]; exact smul_mem_expDomainIn hg he ht hp'.2)).2, h5]
  exact h4 t ht

/-- **`π p ≪_U exp p`** for every timelike future-directed `p` near a zero vector at a point of
`U`. -/
theorem eventually_lt_exp (hg : g.IsCkMetric 2) (hx : x ∈ U) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M),
      τ.IsFutureTimelike p.2 → τ.causality.lt U p.1 (g.exp p) :=
  (eventually_exp_smul_mem hg hx).mono fun _ hp hv ↦ lt_exp hg hp.1 hv hp.2

/-- **`π p ≤_U exp p`** for every causal future-directed `p` near a zero vector at a point of `U`. -/
theorem eventually_le_exp (hg : g.IsCkMetric 2) (hx : x ∈ U) :
    ∀ᶠ p in 𝓝 (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M),
      τ.IsFutureCausal p.2 → τ.causality.le U p.1 (g.exp p) :=
  (eventually_exp_smul_mem hg hx).mono fun _ hp hv ↦ le_exp hg hp.1 hv hp.2

end Metric

end Lorentz
