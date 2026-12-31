import Causal.DominatingSlab.Length
import Causal.DominatingSlab.Normed
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Domination on a slab `I × N`, `N` a complete Riemannian manifold

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), part C: `thm:slab` as in the text. **No label is marked.** Lecture notes:
`lectures/ett/16-dominating.tex`.

> Let $N$ be a connected manifold of class $C^\infty$ with a complete Riemannian metric $h$ of class $C^\infty$, let $x_0\in N$, and let $\rho(x)$ be the distance
> from $x_0$ to $x$.

* `dist_le_integral_norm`, `lengthMetric_of_riemannian`: the distance of a Riemannian manifold (`IsRiemannianManifold`) is given by lengths;
  **`properSpace_of_riemannian`**, **`geodesicSpace_of_riemannian`**: the theorem of Hopf and Rinow.
* `eventually_dist_le_norm_vel`: where a curve has a velocity `v`, it covers a distance at most `(‖v‖ + ε) (s - t)`; `exists_dist_le_chart`: the distance is locally at
  most a multiple of the distance in a chart. Hence `SpeedNorm.ofRiemannian`: the norm of the metric controls the distance along Lipschitz curves.
* `manifoldSlab`: `I × N`, an open set of the manifold `ℝ × N`, with the product atlas (`prodSelfChartedSpace`).
* **`exists_static_leNested_manifoldSlab`** [(1), as in the text], `leNested_static_manifoldSlab` [(1), with the clock and the distance named],
  **`isCauchySurface_slice_manifoldSlab`** [(2)], **`eq_of_determined_manifoldSlab`** [(3), without the energy criterion].
* `riemannianMetricSpace`, `isRiemannianManifold_ofConnected`: a connected manifold with a Riemannian metric is a metric space to which this applies.

## Hypothesis checklist

| the text | here |
|---|---|
| `N` connected | ✓ `N` is a `MetricSpace` with `IsRiemannianManifold`: its distance is the infimum of the lengths, and is finite. A connected manifold is one (`riemannianMetricSpace`) |
| `h` complete | ✓ `CompleteSpace N` |
| class `C^∞` | ⚠ weakened: `N` of class `C¹`, `h` continuous |
| the others | see `Causal.DominatingSlab.Slab` |

## SCOPE (disclosed)

* On `ℝ × N` the product atlas is a local instance of this file; the theorems name it. For `N = E` use `Causal.DominatingSlab.Normed`, where the atlas of
  `ℝ × E` is that of a vector space.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold NNReal ENNReal

noncomputable section

namespace Causal

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type w} [MetricSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) 1 N] [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]

/-- The norm of the Riemannian metric is continuous on `T N`. -/
theorem continuous_riemannianNorm : Continuous fun z : TangentBundle 𝓘(ℝ, E) N => ‖z.2‖ := by
  have h : Continuous fun z : TangentBundle 𝓘(ℝ, E) N => (⟨z.1, z.2⟩ : TangentBundle 𝓘(ℝ, E) N) := continuous_id
  have h1 := Continuous.inner_bundle (F := E) (E := fun x : N => TangentSpace 𝓘(ℝ, E) x) (b := fun z : TangentBundle 𝓘(ℝ, E) N => z.1)
    (v := fun z => z.2) (w := fun z => z.2) h h
  refine h1.sqrt.congr fun z => ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x] in
/-- The norm of a multiple of a vector given in a chart. -/
theorem norm_chartVec_smul (x₀ : N) (p v : E) {k : ℝ} (hk : 0 < k) :
    ‖(chartVec x₀ (p, k • v)).2‖ = k * ‖(chartVec x₀ (p, v)).2‖ := by
  have h : ∀ v : TangentSpace 𝓘(ℝ, E) p, ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm p (k • v)‖ =
      k * ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x₀).symm p v‖ := fun v => by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  exact h v

/-! ### Lengths -/

variable [IsRiemannianManifold 𝓘(ℝ, E) N]

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x] in
/-- **The distance is at most the length**, for a path of class `C¹`. -/
theorem dist_le_integral_norm {γ : ℝ → N} {s t : ℝ} (hst : s ≤ t) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc s t)) {ℓ : ℝ → ℝ}
    (hℓ : Continuous ℓ) (hle : ∀ r ∈ Ioo s t, ‖(vel E γ r).2‖ ≤ ℓ r) : dist (γ s) (γ t) ≤ ∫ r in s..t, ℓ r := by
  have h1 : edist (γ s) (γ t) ≤ ∫⁻ r in Ioo s t, ENNReal.ofReal (ℓ r) := by
    rw [IsRiemannianManifold.out (I := 𝓘(ℝ, E)) (γ s) (γ t)]
    refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hst).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hle r hr)
  have h0 : ∀ r ∈ Ioo s t, 0 ≤ ℓ r := fun r hr => (norm_nonneg _).trans (hle r hr)
  have h2 : ∫⁻ r in Ioo s t, ENNReal.ofReal (ℓ r) = ENNReal.ofReal (∫ r in s..t, ℓ r) := by
    rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal]
    · exact (hℓ.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0)
  rw [h2] at h1
  exact (edist_le_ofReal (intervalIntegral.integral_nonneg_of_ae_restrict hst (by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall h0)))).1 h1

variable (E N) in
include E in
/-- **The distance of a Riemannian manifold is given by lengths.** -/
theorem lengthMetric_of_riemannian : LengthMetric N where
  exists_path x y r hr := by
    have hr' : Manifold.riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal r := by
      rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, E)) x y, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)).2 hr
    obtain ⟨γ, h0, h1, hγ, hL, -, -⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr' zero_lt_one
    -- the speed is continuous
    set ℓ : ℝ → ℝ := fun t => ‖(vel E γ t).2‖ with hℓ
    have hvel : Continuous fun t => vel E γ t := by
      have h2 : Continuous fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) :=
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp (continuous_id.prodMk continuous_const)
      exact (hγ.continuous_tangentMap le_rfl).comp h2
    have hℓc : Continuous ℓ := continuous_riemannianNorm.comp hvel
    have hℓ0 : ∀ t, 0 ≤ ℓ t := fun t => norm_nonneg _
    set L := ∫ t in (0 : ℝ)..1, ℓ t with hLdef
    have hLr : L < r := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc] at hL
      have h3 : ∫⁻ t in Icc (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)‖ₑ = ENNReal.ofReal L := by
        rw [hLdef, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal]
        · refine lintegral_congr fun t => ?_
          rw [← ofReal_norm]; rfl
        · exact hℓc.integrableOn_Icc
        · exact Eventually.of_forall hℓ0
      have h4 := h3.symm.trans_lt hL
      exact (ENNReal.ofReal_lt_ofReal_iff (dist_nonneg.trans_lt hr)).1 h4
    -- the new parameter
    set c := r - L with hc
    have hc0 : 0 < c := sub_pos.2 hLr
    set φ : ℝ → ℝ := fun t => (∫ q in (0 : ℝ)..t, ℓ q) + c * t with hφ
    have hint : ∀ s t, IntervalIntegrable ℓ volume s t := fun s t => hℓc.intervalIntegrable s t
    have hφd : ∀ s t, φ t - φ s = (∫ q in s..t, ℓ q) + c * (t - s) := fun s t => by
      have := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s t)
      simp only [hφ]; rw [← this]; ring
    have hle : ∀ s t, s ≤ t → dist (γ s) (γ t) ≤ φ t - φ s := fun s t hst => by
      rw [hφd]
      have := dist_le_integral_norm (γ := γ) hst hγ.contMDiffOn hℓc fun _ _ => le_rfl
      nlinarith
    have hφm : StrictMono φ := fun s t hst => by
      have h5 := hφd s t
      have h6 : 0 ≤ ∫ q in s..t, ℓ q := intervalIntegral.integral_nonneg hst.le fun q _ => hℓ0 q
      nlinarith
    have hφc : Continuous φ := (intervalIntegral.continuous_primitive hint 0).add (by fun_prop)
    have hφ0 : φ 0 = 0 := by simp [hφ]
    have hφ1 : φ 1 = r := by simp only [hφ]; rw [← hLdef, hc]; ring
    have hsurj : ∀ u ∈ Icc 0 r, ∃ t ∈ Icc (0 : ℝ) 1, φ t = u := fun u hu =>
      intermediate_value_Icc zero_le_one hφc.continuousOn (by rwa [hφ0, hφ1])
    choose! ψ hψ hφψ using hsurj
    have hr0 : 0 ≤ r := dist_nonneg.trans hr.le
    have hψ0 : ψ 0 = 0 := hφm.injective ((hφψ 0 ⟨le_rfl, hr0⟩).trans hφ0.symm)
    have hψ1 : ψ r = 1 := hφm.injective ((hφψ r ⟨hr0, le_rfl⟩).trans hφ1.symm)
    refine ⟨fun u => γ (ψ u), by simp only [hψ0, h0], by simp only [hψ1, h1], fun u hu u' hu' => ?_⟩
    rw [one_mul, ← hφψ u hu, ← hφψ u' hu']
    simp only [hφψ u hu, hφψ u' hu']
    rcases le_total (ψ u) (ψ u') with h | h
    · refine (hle _ _ h).trans ?_
      rw [hφψ u hu, hφψ u' hu', abs_sub_comm]; exact le_abs_self _
    · rw [dist_comm]
      refine (hle _ _ h).trans ?_
      rw [hφψ u hu, hφψ u' hu']; exact le_abs_self _

/-! ### The norm of the metric gives the distance -/

omit [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x] in
/-- **A segment of a chart**: its length is at most `B` if the norm of its direction, read along it, is at most `B`. -/
theorem dist_chart_symm_le {x₀ : N} {q q' : E} {B : ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, q + t • (q' - q) ∈ (chartAt E x₀).target)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖(chartVec x₀ (q + t • (q' - q), q' - q)).2‖ ≤ B) :
    dist ((chartAt E x₀).symm q) ((chartAt E x₀).symm q') ≤ B := by
  set e := chartAt E x₀ with he
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => q + t • (q' - q)) (q' - q) t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const (q' - q)).const_add q
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => e.symm (q + t • (q' - q))) (Icc 0 1) := fun t ht => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    exact (contMDiffAt_chart_symm (hseg t ht)).comp t (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => q + t • (q' - q)) t)
  have h := dist_le_integral_norm zero_le_one hsm (ℓ := fun _ => B) continuous_const fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    rw [vel_chart_symm (hder t) (hseg t ht')]
    exact hB t ht'
  simpa using h

/-- Near a point, the distance is at most a multiple of the distance in the chart. -/
theorem exists_dist_le_chart (x₀ : N) : ∃ K : ℝ≥0, ∃ O ∈ 𝓝 x₀, ∀ y ∈ O, ∀ y' ∈ O,
    dist y y' ≤ K * dist (chartAt E x₀ y) (chartAt E x₀ y') := by
  set e := chartAt E x₀ with he
  have hx : x₀ ∈ e.source := mem_chart_source E x₀
  have hopen : e.target ×ˢ (univ : Set E) ∈ 𝓝 (e x₀, (0 : E)) :=
    (e.open_target.prod isOpen_univ).mem_nhds ⟨e.map_source hx, trivial⟩
  -- the norm in the chart is at most `1` for small vectors
  have hc : ContinuousAt (fun z : E × E => ‖(chartVec x₀ z).2‖) (e x₀, 0) :=
    continuous_riemannianNorm.continuousAt.comp ((continuousOn_chartVec x₀).continuousAt hopen)
  have h0 : ‖(chartVec x₀ (e x₀, (0 : E))).2‖ = 0 := by
    have : (chartVec x₀ (e x₀, (0 : E)) : TangentBundle 𝓘(ℝ, E) N).2 = 0 := map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x₀))
    rw [this, norm_zero]
  have hev : ∀ᶠ z : E × E in 𝓝 (e x₀, 0), z.1 ∈ e.target ∧ ‖(chartVec x₀ z).2‖ < 1 :=
    (show ∀ᶠ z : E × E in _, z.1 ∈ e.target from Filter.mem_of_superset hopen fun z hz => hz.1).and (hc.eventually (Iio_mem_nhds (show ‖(chartVec x₀ (e x₀, (0 : E))).2‖ < 1 by rw [h0]; exact one_pos)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hbd : ∀ p ∈ Metric.ball (e x₀) δ, ∀ v : E, ‖(chartVec x₀ (p, v)).2‖ ≤ 2 / δ * ‖v‖ := fun p hp v => by
    rcases eq_or_ne v 0 with rfl | hv
    · have : (chartVec x₀ (p, (0 : E)) : TangentBundle 𝓘(ℝ, E) N).2 = 0 := map_zero (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm p)
      rw [this, norm_zero, norm_zero, mul_zero]
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    set k := δ / (2 * ‖v‖) with hk
    have hk0 : 0 < k := by positivity
    have h1 := (hball (p, k • v) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨hp, ?_⟩
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hk0, hk]
      have : δ / (2 * ‖v‖) * ‖v‖ = δ / 2 := by field_simp
      rw [this]; linarith)).2
    rw [norm_chartVec_smul x₀ p v hk0, hk] at h1
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    linarith
  refine ⟨(2 / δ).toNNReal, e.source ∩ e ⁻¹' Metric.ball (e x₀) δ,
    inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx (Metric.ball_mem_nhds _ hδ)), fun y hy y' hy' => ?_⟩
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, e y + t • (e y' - e y) ∈ Metric.ball (e x₀) δ := fun t ht =>
    (convex_ball (e x₀) δ).add_smul_sub_mem hy.2 hy'.2 ht
  have h3 := dist_chart_symm_le (x₀ := x₀) (q := e y) (q' := e y') (fun t ht => (hball (_, 0) (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff]; exact ⟨hseg t ht, hδ⟩)).1) fun t ht => hbd _ (hseg t ht) _
  rw [e.left_inv hy.1, e.left_inv hy'.1] at h3
  rwa [Real.coe_toNNReal _ (by positivity), dist_comm (e y), dist_eq_norm]

/-- **Where a curve has a velocity, the distance covered is at most the norm of the velocity**, to the first order. -/
theorem eventually_dist_le_norm_vel {y : ℝ → N} {t : ℝ} (hy : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t, dist (y t) (y s) ≤ (‖(vel E y t).2‖ + ε) * (s - t) := by
  set e := chartAt E (y t) with he
  have hx : y t ∈ e.source := mem_chart_source E (y t)
  obtain ⟨v, hv, hvel⟩ := vel_eq_chartVec (y := y t) hy hx
  have hopen : e.target ×ˢ (univ : Set E) ∈ 𝓝 (e (y t), v) :=
    (e.open_target.prod isOpen_univ).mem_nhds ⟨e.map_source hx, trivial⟩
  have hc : ContinuousAt (fun z : E × E => ‖(chartVec (y t) z).2‖) (e (y t), v) :=
    continuous_riemannianNorm.continuousAt.comp ((continuousOn_chartVec (y t)).continuousAt hopen)
  have hev : ∀ᶠ z : E × E in 𝓝 (e (y t), v), z.1 ∈ e.target ∧ ‖(chartVec (y t) z).2‖ < ‖(vel E y t).2‖ + ε :=
    (show ∀ᶠ z : E × E in _, z.1 ∈ e.target from Filter.mem_of_superset hopen fun z hz => hz.1).and (hc.eventually (Iio_mem_nhds (by rw [hvel]; linarith)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h1 : Tendsto (slope (fun s => e (y s)) t) (𝓝[>] t) (𝓝 v) :=
    (hasDerivAt_iff_tendsto_slope.1 hv).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)
  have h2 : Tendsto (fun s => e (y s)) (𝓝[>] t) (𝓝 (e (y t))) := hv.continuousAt.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ s in 𝓝[>] t, y s ∈ e.source :=
    (hy.continuousAt.mono_left nhdsWithin_le_nhds) (e.open_source.mem_nhds hx)
  filter_upwards [h1.eventually (Metric.ball_mem_nhds _ hδ), h2.eventually (Metric.ball_mem_nhds _ hδ), h3, self_mem_nhdsWithin]
    with s hs1 hs2 hs3 hs4
  have hst : 0 < s - t := sub_pos.2 hs4
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (e (y t) + r • (e (y s) - e (y t)), slope (fun s => e (y s)) t s) ∈ Metric.ball (e (y t), v) δ :=
    fun r hr => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(convex_ball (e (y t)) δ).add_smul_sub_mem (Metric.mem_ball_self hδ) hs2 hr, hs1⟩
  have h4 := dist_chart_symm_le (x₀ := y t) (q := e (y t)) (q' := e (y s)) (B := (‖(vel E y t).2‖ + ε) * (s - t))
    (fun r hr => (hball _ (hseg r hr)).1) fun r hr => by
      have h5 := (hball _ (hseg r hr)).2
      have h6 : e (y s) - e (y t) = (s - t) • slope (fun s => e (y s)) t s := by
        rw [slope_def_module, smul_inv_smul₀ hst.ne']
      have h8 : ‖(chartVec (y t) (e (y t) + r • (e (y s) - e (y t)), e (y s) - e (y t))).2‖ =
          (s - t) * ‖(chartVec (y t) (e (y t) + r • (e (y s) - e (y t)), slope (fun s => e (y s)) t s)).2‖ := by
        conv_lhs => rw [show ((e (y t) + r • (e (y s) - e (y t)), e (y s) - e (y t)) : E × E) =
          (e (y t) + r • (e (y s) - e (y t)), (s - t) • slope (fun s => e (y s)) t s) from Prod.ext rfl h6]
        exact norm_chartVec_smul _ _ _ hst
      rw [h8, mul_comm]
      exact mul_le_mul_of_nonneg_right h5.le hst.le
  rwa [e.left_inv hx, e.left_inv hs3] at h4

variable (E N) in
/-- **The norm of a Riemannian metric**, as a norm of the velocities. -/
def SpeedNorm.ofRiemannian : SpeedNorm E N where
  toFun z := ‖z.2‖
  continuous := continuous_riemannianNorm
  nonneg _ := norm_nonneg _
  smul _ v k hk := by
    change ‖k • v‖ = k * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
  add_le _ v v' := norm_add_le v v'
  eq_zero _ v h := norm_eq_zero.1 h
  dist_le y h a b hab hy hh hd := by
    obtain ⟨K, hK⟩ := hh
    have hmono : MonotoneOn (fun t => h t - dist (y a) (y t)) (Icc a b) := by
      refine monotoneOn_of_ae_deriv_nonneg (fun t ht => ?_) ?_
      · obtain ⟨h1, K', O, hO, hK'⟩ := hy t ht
        obtain ⟨K'', V, hV, hK''⟩ := exists_dist_le_chart (E := E) (y t)
        refine ⟨K + K'' * K', O ∩ y ⁻¹' V ∩ Icc a b, inter_mem (inter_mem hO (h1 hV)) self_mem_nhdsWithin,
          (hK.mono inter_subset_right).sub (LipschitzOnWith.of_dist_le_mul fun s hs s' hs' => ?_)⟩
        have h2 := hK'' _ hs.1.2 _ hs'.1.2
        have h3 := hK'.dist_le_mul s hs.1.1 s' hs'.1.1
        have h4 : dist (dist (y a) (y s)) (dist (y a) (y s')) ≤ dist (y s) (y s') := by
          rw [dist_comm (y a), dist_comm (y a)]; exact dist_dist_dist_le_left _ _ _
        rw [NNReal.coe_mul, mul_assoc]
        exact h4.trans (h2.trans (mul_le_mul_of_nonneg_left h3 K''.2))
      · filter_upwards [hd] with t ht htI
        obtain ⟨h1, h2, h3⟩ := ht htI
        by_cases hD : DifferentiableAt ℝ (fun t => h t - dist (y a) (y t)) t
        swap
        · rw [deriv_zero_of_not_differentiableAt hD]
        refine le_of_forall_pos_le_add fun ε hε => ?_
        have h4 : Tendsto (slope (fun t => h t - dist (y a) (y t)) t) (𝓝[>] t) (𝓝 (deriv (fun t => h t - dist (y a) (y t)) t)) :=
          (hasDerivAt_iff_tendsto_slope.1 hD.hasDerivAt).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)
        have h5 : Tendsto (slope h t) (𝓝[>] t) (𝓝 (deriv h t)) :=
          (hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)
        have h6 : ∀ᶠ s in 𝓝[>] t, slope h t s - (‖(vel E y t).2‖ + ε) ≤ slope (fun t => h t - dist (y a) (y t)) t s := by
          filter_upwards [eventually_dist_le_norm_vel h1 hε, self_mem_nhdsWithin] with s hs1 hs2
          have hst : 0 < s - t := sub_pos.2 hs2
          rw [slope_def_field, slope_def_field, div_sub' hst.ne', div_le_div_iff_of_pos_right hst]
          have := dist_triangle (y a) (y t) (y s)
          linarith
        have h7 := le_of_tendsto_of_tendsto (h5.sub_const _) h4 h6
        have h8 : ‖(vel E y t).2‖ ≤ deriv h t := h3
        linarith
    have h5 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    simp only [dist_self] at h5
    linarith

/-! ### Hopf–Rinow -/

section HopfRinow

variable [FiniteDimensional ℝ E] [CompleteSpace N]

variable (E N) in
include E in
/-- **Hopf–Rinow**: the closed balls of a complete Riemannian manifold are compact. -/
theorem properSpace_of_riemannian : ProperSpace N := by
  haveI := ChartedSpace.locallyCompactSpace E N
  haveI := lengthMetric_of_riemannian E N
  exact properSpace_of_lengthMetric N

variable (E N) in
include E in
/-- **Hopf–Rinow**: two points of a complete Riemannian manifold are joined by a shortest path. -/
theorem geodesicSpace_of_riemannian : GeodesicSpace N := by
  haveI := properSpace_of_riemannian E N
  haveI := lengthMetric_of_riemannian E N
  exact geodesicSpace_of_lengthMetric N

end HopfRinow

/-! ### The slab `I × N` -/

section Slab

variable (E N) in
omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] [IsManifold 𝓘(ℝ, E) 1 N] in
/-- The product atlas of `ℝ × N`, modelled on the normed space `ℝ × E`. -/
@[reducible] def prodSelfChartedSpace : ChartedSpace (ℝ × E) (ℝ × N) := prodChartedSpace ℝ ℝ E N

attribute [local instance] prodSelfChartedSpace

omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] in
theorem isManifold_prodSelf : IsManifold 𝓘(ℝ, ℝ × E) 1 (ℝ × N) := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) ℝ N

attribute [local instance] isManifold_prodSelf

omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem contMDiff_fst_prodSelf : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) 1 (Prod.fst : ℝ × N → ℝ) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem contMDiff_snd_prodSelf : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) 1 (Prod.snd : ℝ × N → N) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_snd

omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] [IsManifold 𝓘(ℝ, E) 1 N] in
/-- A tangent vector of `ℝ × N` is `(t', x')`. -/
theorem mfderiv_prodSelf_apply (p : ℝ × N) (z : ℝ × E) :
    (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × N → ℝ) p z : ℝ) = z.1 ∧
      (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (Prod.snd : ℝ × N → N) p z : E) = z.2 := by
  rw [modelWithCornersSelf_prod]
  constructor
  · exact congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L z) (mfderiv_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x := p))
  · exact congrArg (fun L : (ℝ × E) →L[ℝ] E => L z) (mfderiv_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (x := p))

variable (E N) in
omit [RiemannianBundle fun x : N => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N => TangentSpace 𝓘(ℝ, E) x]
  [IsRiemannianManifold 𝓘(ℝ, E) N] [IsManifold 𝓘(ℝ, E) 1 N] in
/-- **The slab `I × N`**, an open set of the manifold `ℝ × N`. -/
def manifoldSlab (I : Opens ℝ) : Slab E (ℝ × E) (slabOpens N I) N (I : Set ℝ) where
  time p := p.1.1
  pos p := p.1.2
  contMDiff_time := contMDiff_fst_prodSelf.comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)))
  contMDiff_pos := contMDiff_snd_prodSelf.comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)))
  bijective p := by
    have hφ := isLocalDiffeomorph_subtype_val (E := ℝ × E) (slabOpens N I)
    have hv := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)) (n := 1) (U := slabOpens N I)).mdifferentiable one_ne_zero p
    have e1 := mfderiv_comp p (g := (Prod.fst : ℝ × N → ℝ)) (contMDiff_fst_prodSelf (E := E).mdifferentiable one_ne_zero _) hv
    have e2 := mfderiv_comp p (g := (Prod.snd : ℝ × N → N)) (contMDiff_snd_prodSelf (E := E).mdifferentiable one_ne_zero _) hv
    have h3 := (hφ.mfderivToContinuousLinearEquiv one_ne_zero p).bijective
    rw [← ContinuousLinearEquiv.coe_coe, hφ.mfderivToContinuousLinearEquiv_coe one_ne_zero p] at h3
    have h : (fun z : TangentSpace 𝓘(ℝ, ℝ × E) p => ((mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (fun p : slabOpens N I => p.1.1) p z : ℝ),
        (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (fun p : slabOpens N I => p.1.2) p z : TangentSpace 𝓘(ℝ, E) p.1.2))) =
        fun z => (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) (Subtype.val : slabOpens N I → ℝ × N) p z : ℝ × E) := funext fun z => by
      refine Prod.ext ?_ ?_
      · exact (congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L z) e1).trans (mfderiv_prodSelf_apply _ _).1
      · exact (congrArg (fun L : (ℝ × E) →L[ℝ] E => L z) e2).trans (mfderiv_prodSelf_apply _ _).2
    rw [h]
    exact h3
  isOpenEmbedding := (slabOpens N I).isOpen.isOpenEmbedding_subtypeVal
  range_eq := Subtype.range_val

variable [FiniteDimensional ℝ E] [CompleteSpace N] {I : Opens ℝ} (hI : (I : Set ℝ).OrdConnected) {lam ω : ℝ → ℝ}
  (hlam : ContinuousOn lam I) (hpos : ∀ t ∈ I, 0 < lam t) (hω : SlowGrowth ω) (x₀ : N) {a : ℝ} (ha : a ∈ I)
  (P : ConePair (ℝ × E) (slabOpens N I))
  (hP : P.causal.carrier ⊆ ((manifoldSlab E N I).speedCone (.ofRiemannian E N) hlam hω x₀).carrier)

include hP in
/-- **`thm:slab` (1)**, on a complete Riemannian manifold. -/
theorem leNested_static_manifoldSlab :
    haveI := properSpace_of_riemannian E N
    haveI := geodesicSpace_of_riemannian E N
    P.causality.LeNested ((manifoldSlab E N I).staticCausality hω x₀ I.isOpen hI hlam hpos ha) :=
  haveI := properSpace_of_riemannian E N
  haveI := geodesicSpace_of_riemannian E N
  (manifoldSlab E N I).leNested_staticCausality (.ofRiemannian E N) hω x₀ P I.isOpen hI hlam hpos ha hP

include hI hpos in
/-- **`thm:slab` (1), as in the text, on a complete Riemannian manifold**: there are a clock `τ`, strictly increasing and continuous on `I`, whose image is an open
interval, and a distance on `N` which defines its topology and for which it is complete, geodesic and separable, such that every closed cone field whose speed is at
most `λ(t) ω(ρ(x))` is slower than the static causality over this space, restricted to `τ(I) × N`, and transported by `(t, x) ↦ (τ(t), x)`. -/
theorem exists_static_leNested_manifoldSlab (hIne : (I : Set ℝ).Nonempty) :
    ∃ (τ : ℝ → ℝ) (X : Type w) (_ : MetricSpace X) (_ : GeodesicSpace X) (_ : CompleteSpace X) (_ : SeparableSpace X) (e : N ≃ₜ X)
      (hf : IsOpenEmbedding fun p : slabOpens N I => (τ p.1.1, e p.1.2)), StrictMonoOn τ I ∧ ContinuousOn τ I ∧ IsOpen (τ '' I) ∧
        (τ '' I).OrdConnected ∧ range (fun p : slabOpens N I => (τ p.1.1, e p.1.2)) = (τ '' I) ×ˢ univ ∧
        ∀ P : ConePair (ℝ × E) (slabOpens N I),
          P.causal.carrier ⊆ ((manifoldSlab E N I).speedCone (.ofRiemannian E N) hlam hω x₀).carrier →
          P.causality.LeNested (stripCausality (fun p : slabOpens N I => (τ p.1.1, e p.1.2)) hf) :=
  haveI := properSpace_of_riemannian E N
  haveI := geodesicSpace_of_riemannian E N
  (manifoldSlab E N I).exists_static_leNested (.ofRiemannian E N) hω x₀ I.isOpen hI hIne hlam hpos

include hI hpos hP ha in
/-- **`thm:slab` (2)**, on a complete Riemannian manifold: each slice `{a} × N` is a Cauchy surface. -/
theorem isCauchySurface_slice_manifoldSlab (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) :
    P.causality.IsCauchySurface {p : slabOpens N I | p.1.1 = a} :=
  haveI := properSpace_of_riemannian E N
  haveI := geodesicSpace_of_riemannian E N
  (manifoldSlab E N I).isCauchySurface_slice (.ofRiemannian E N) hω x₀ P I.isOpen hI hlam hpos hP hne ha

include hI hpos hP ha in
/-- **`thm:slab` (3)**, on a complete Riemannian manifold, without the energy criterion. -/
theorem eq_of_determined_manifoldSlab (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) {B : Type*}
    {Eq : Equation (slabOpens N I) B} {u v : slabOpens N I → B} (hp : P.causality.DeterminedByPast Eq u)
    (hf : P.causality.DeterminedByFuture Eq u) (hv : Eq.IsSolution v) {O : Set (slabOpens N I)}
    (hO : O ∈ 𝓝ˢ {p : slabOpens N I | p.1.1 = a}) (huv : EqOn v u O) : v = u :=
  haveI := properSpace_of_riemannian E N
  haveI := geodesicSpace_of_riemannian E N
  (manifoldSlab E N I).eq_of_determined (.ofRiemannian E N) hω x₀ P I.isOpen hI hlam hpos hP hne ha hp hf hv hO huv

end Slab

/-! ### The distance of a connected Riemannian manifold -/

section Connected

variable {N' : Type w} [TopologicalSpace N'] [ChartedSpace E N'] [IsManifold 𝓘(ℝ, E) 1 N']
  [RiemannianBundle fun x : N' => TangentSpace 𝓘(ℝ, E) x] [IsContinuousRiemannianBundle E fun x : N' => TangentSpace 𝓘(ℝ, E) x]
  [ConnectedSpace N']

/-- On a connected Riemannian manifold the distance is finite. -/
theorem riemannianEDist_ne_top (x y : N') : Manifold.riemannianEDist 𝓘(ℝ, E) x y ≠ ⊤ := by
  have hopen : ∀ z : N', ∀ᶠ y in 𝓝 z, Manifold.riemannianEDist 𝓘(ℝ, E) z y < 1 := fun z =>
    eventually_riemannianEDist_lt 𝓘(ℝ, E) z one_pos
  have hc : IsClopen {y | Manifold.riemannianEDist 𝓘(ℝ, E) x y ≠ ⊤} := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      have hz : Manifold.riemannianEDist 𝓘(ℝ, E) x z = ⊤ := not_not.1 hz
      filter_upwards [hopen z] with y hy h
      refine (ENNReal.add_lt_top.2 ⟨h.lt_top, hy.trans ENNReal.one_lt_top⟩).ne (top_le_iff.1 ?_)
      rw [← hz, Manifold.riemannianEDist_comm (x := z) (y := y)]
      exact Manifold.riemannianEDist_triangle
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [hopen z] with y hy
      exact (Manifold.riemannianEDist_triangle.trans_lt
        (ENNReal.add_lt_top.2 ⟨Ne.lt_top hz, hy.trans ENNReal.one_lt_top⟩)).ne
  have := hc.eq_univ ⟨x, by rw [mem_setOf_eq, Manifold.riemannianEDist_self]; exact ENNReal.zero_ne_top⟩
  exact (this ▸ mem_univ y : y ∈ {y | Manifold.riemannianEDist 𝓘(ℝ, E) x y ≠ ⊤})

variable (E N') in
/-- **The distance of a connected Riemannian manifold**, with the topology of the manifold: the theorems of this file apply to it, if it is complete
(`isRiemannianManifold_ofConnected`). -/
@[reducible] def riemannianMetricSpace [T3Space N'] : MetricSpace N' :=
  letI := EMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) N'
  EMetricSpace.toMetricSpace fun x y => riemannianEDist_ne_top (E := E) x y

theorem isRiemannianManifold_ofConnected [T3Space N'] :
    letI := riemannianMetricSpace E N'
    IsRiemannianManifold 𝓘(ℝ, E) N' := by
  letI := riemannianMetricSpace E N'
  exact ⟨fun _ _ => rfl⟩

end Connected

end Causal
