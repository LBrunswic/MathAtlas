import Lorentz.Exp

/-!
# The Gauss lemma in a chart

For a C² metric on a C³ manifold and a chart `e`, `B = Metric.coordIn e` the coefficients, `Φ_t` the
geodesic flow of `e` on positions and velocities.

* `Metric.coordIn_geodesicFlowIn_self`: the energy `B_x(v, v)` is constant along the flow.
* `Metric.first_variation_geodesicFlowIn`: **the first variation formula**, for every `(t, (x, v))` of
  the domain of the flow and every variation `(a, w)` of `(x, v)`: with `(y, u) = Φ_t(x, v)` and `J`
  the variation of the position `y`,
  `B_y(u, J) = B_x(v, a) + t (B_x(v, w) + ½ (D_a B)_x(v, v))`.
* `Metric.gauss_lemma_expIn`: **the Gauss lemma** at every `(x, v)` of `expDomainIn e`:
  `B_{exp_x v}(d(exp_x)_v v, d(exp_x)_v w) = B_x(v, w)`.
* `Metric.first_variation_expIn`: the same with the base point moving,
  `B_{exp_x v}(d(exp_x)_v v, d exp_{(x, v)}(a, w)) = B_x(v, a + w + Γ_x(a, v))`.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| a C² metric on a C³ manifold | ✓ carried |
| `v` near `0` | ⚠ weakened: `v` in the whole domain of `exp` in the chart |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |

## SCOPE (disclosed)

* **Regularity.** For a C² metric `exp` is only C¹, so the textbook proof, which exchanges two
  derivatives of `(t, s) ↦ exp (t (v + s w))`, is read on the flow: the velocity is a component of the
  C¹ flow, and the exchange is the variational equation `ODE.hasDerivAt_fderiv_flow`.
* The geodesic stays in one chart. The statement on the manifold, with no chart, is in
  `GaussLemma/Manifold.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The derivative of `B_{x(s)}(v(s), j(s))`. -/
theorem hasDerivWithinAt_form_apply {B : E → E →L[ℝ] E →L[ℝ] ℝ} {x v j : ℝ → E} {x' v' j' : E}
    {J : Set ℝ} {s : ℝ} (hB : DifferentiableAt ℝ B (x s)) (hx : HasDerivWithinAt x x' J s)
    (hv : HasDerivWithinAt v v' J s) (hj : HasDerivWithinAt j j' J s) :
    HasDerivWithinAt (fun s ↦ B (x s) (v s) (j s))
      (fderiv ℝ B (x s) x' (v s) (j s) + B (x s) v' (j s) + B (x s) (v s) j') J s := by
  have h := ((hB.hasFDerivAt.comp_hasDerivWithinAt s hx).clm_apply hv).clm_apply hj
  refine h.congr_deriv ?_
  simp

namespace Metric

variable {g : Metric E M} {e : OpenPartialHomeomorph M E}

section C2

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M]

omit [g.IsStrong] in
/-- The coefficients of a C² metric are differentiable on the target of a chart. -/
theorem differentiableAt_coordIn_of_two (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {y : E} (hy : y ∈ e.target) :
    DifferentiableAt ℝ (g.coordIn e) y :=
  (h.contDiffAt_coordIn (k := 3) (by norm_num) he hy).differentiableAt two_ne_zero

theorem geodesicFlowIn_mem_target (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {p : E × E}
    (hp : (t, p) ∈ g.geodesicFlowDomainIn e) : (g.geodesicFlowIn e (t, p)).1 ∈ e.target :=
  (ODE.flow_mem (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he) hp).1

/-- **The energy is constant along the geodesic flow.** -/
theorem coordIn_geodesicFlowIn_self (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {p : E × E}
    (hp : (t, p) ∈ g.geodesicFlowDomainIn e) :
    g.coordIn e (g.geodesicFlowIn e (t, p)).1 (g.geodesicFlowIn e (t, p)).2
      (g.geodesicFlowIn e (t, p)).2 = g.coordIn e p.1 p.2 p.2 := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  have h0 : ((0 : ℝ), p) ∈ g.geodesicFlowDomainIn e :=
    ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain hp)
  have h1 := isIntegralCurveOn_sprayIn_iff (x := fun t ↦ (g.geodesicFlowIn e (t, p)).1)
    (v := fun t ↦ (g.geodesicFlowIn e (t, p)).2).1
    (isIntegralCurveOn_geodesicFlowIn h he p)
  have h2 := eq_of_hasDerivWithinAt_zero (c := fun s ↦ g.coordIn e (g.geodesicFlowIn e (s, p)).1
    (g.geodesicFlowIn e (s, p)).2 (g.geodesicFlowIn e (s, p)).2)
    (J := {t | (t, p) ∈ g.geodesicFlowDomainIn e}) (ODE.ordConnected_flowDomain p)
    (fun s hs ↦ by
      have hy := geodesicFlowIn_mem_target h he hs
      exact hasDerivWithinAt_form_spray (.of_forall fun z ↦ g.coordIn_symm e z)
        (differentiableAt_coordIn_of_two h he hy) (g.isInvertible_coordIn he1 hy)
        (x := fun s ↦ (g.geodesicFlowIn e (s, p)).1) rfl (h1 s hs).1 (h1 s hs).2) hp h0
  have h3 : g.geodesicFlowIn e (0, p) = p := ODE.flow_zero p
  simpa only [h3] using h2

/-- The flow at a fixed time is differentiable in the initial data. -/
theorem hasFDerivAt_geodesicFlowIn_right (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {p : E × E}
    (hp : (t, p) ∈ g.geodesicFlowDomainIn e) :
    HasFDerivAt (fun q ↦ g.geodesicFlowIn e (t, q))
      (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (t, q)) p) p :=
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hp).1
  (ODE.differentiableAt_flow_right (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he)
    hp).hasFDerivAt

omit [g.IsStrong] in
/-- The derivative of the energy `(x, v) ↦ B_x(v, v)`. -/
theorem hasFDerivAt_energy (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {p : E × E} (hp : p.1 ∈ e.target) : ∃ L : E × E →L[ℝ] ℝ,
      HasFDerivAt (fun q : E × E ↦ g.coordIn e q.1 q.2 q.2) L p ∧
      ∀ δ, L δ = fderiv ℝ (g.coordIn e) p.1 δ.1 p.2 p.2 + 2 * g.coordIn e p.1 p.2 δ.2 := by
  have h1 := (differentiableAt_coordIn_of_two h he hp).hasFDerivAt.comp p
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E))
  have h2 := (h1.clm_apply (hasFDerivAt_snd (p := p))).clm_apply (hasFDerivAt_snd (p := p))
  refine ⟨_, h2, fun δ ↦ ?_⟩
  simp [g.coordIn_symm e p.1 δ.2 p.2]
  ring

/-- **The energy, differentiated in the initial data.** -/
theorem fderiv_energy_geodesicFlowIn (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {p : E × E}
    (hp : (t, p) ∈ g.geodesicFlowDomainIn e) (δ : E × E) :
    fderiv ℝ (g.coordIn e) (g.geodesicFlowIn e (t, p)).1
        (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (t, q)) p δ).1 (g.geodesicFlowIn e (t, p)).2
        (g.geodesicFlowIn e (t, p)).2 +
      2 * g.coordIn e (g.geodesicFlowIn e (t, p)).1 (g.geodesicFlowIn e (t, p)).2
        (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (t, q)) p δ).2 =
    fderiv ℝ (g.coordIn e) p.1 δ.1 p.2 p.2 + 2 * g.coordIn e p.1 p.2 δ.2 := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_energy h he (geodesicFlowIn_mem_target h he hp)
  obtain ⟨L₀, hL₀, hL₀'⟩ := hasFDerivAt_energy h he (ODE.mem_of_mem_flowDomain hp).1
  have h1 := HasFDerivAt.comp p (f := fun q ↦ g.geodesicFlowIn e (t, q)) hL
    (hasFDerivAt_geodesicFlowIn_right h he hp)
  have h2 : (fun q : E × E ↦ g.coordIn e q.1 q.2 q.2) =ᶠ[𝓝 p]
      (fun q : E × E ↦ g.coordIn e q.1 q.2 q.2) ∘ fun q ↦ g.geodesicFlowIn e (t, q) := by
    filter_upwards [((isOpen_geodesicFlowDomainIn h he).preimage
      (by fun_prop : Continuous fun q : E × E ↦ (t, q))).mem_nhds hp] with q hq
    exact (coordIn_geodesicFlowIn_self h he hq).symm
  have h3 := congrArg (fun L : E × E →L[ℝ] ℝ ↦ L δ) ((h1.congr_of_eventuallyEq h2).unique hL₀)
  simp only [ContinuousLinearMap.comp_apply, hL', hL₀'] at h3
  exact h3

/-- The variation of the position has the variation of the velocity as its derivative. -/
theorem hasDerivAt_fderiv_geodesicFlowIn_fst (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {s : ℝ} {p : E × E}
    (hs : (s, p) ∈ g.geodesicFlowDomainIn e) (δ : E × E) :
    HasDerivAt (fun s ↦ (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ).1)
      (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ).2 s := by
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hs).1
  have hF := contDiffOn_one_sprayIn h he
  have hy := geodesicFlowIn_mem_target h he hs
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt s
    (ODE.hasDerivAt_fderiv_flow (isOpen_sprayDomain e) hF hs δ)
  have h4 : HasFDerivAt (g.sprayIn e) (fderiv ℝ (g.sprayIn e) (g.geodesicFlowIn e (s, p)))
      (g.geodesicFlowIn e (s, p)) :=
    ((hF.contDiffAt ((isOpen_sprayDomain e).mem_nhds ⟨hy, mem_univ _⟩)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h5 := h4.fst.unique (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E))
  have h6 : (fderiv ℝ (g.sprayIn e) (g.geodesicFlowIn e (s, p))
      (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ)).1 =
      (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ).2 :=
    congrArg (fun L : E × E →L[ℝ] E ↦ L (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ)) h5
  rw [← h6]
  exact h3

/-- **The first variation formula for the geodesic flow in a chart.** `(a, w) = δ` is a variation of
the initial data `p = (x, v)`; the left-hand side is the product of the velocity and of the variation
of the position at the time `t`. -/
theorem first_variation_geodesicFlowIn (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {p : E × E}
    (hp : (t, p) ∈ g.geodesicFlowDomainIn e) (δ : E × E) :
    g.coordIn e (g.geodesicFlowIn e (t, p)).1 (g.geodesicFlowIn e (t, p)).2
        (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (t, q)) p δ).1 =
      g.coordIn e p.1 p.2 δ.1 +
        t * (g.coordIn e p.1 p.2 δ.2 + 1 / 2 * fderiv ℝ (g.coordIn e) p.1 δ.1 p.2 p.2) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hp).1
  have h0 : ((0 : ℝ), p) ∈ g.geodesicFlowDomainIn e :=
    ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain hp)
  have hF := contDiffOn_one_sprayIn h he
  set c := g.coordIn e p.1 p.2 δ.2 + 1 / 2 * fderiv ℝ (g.coordIn e) p.1 δ.1 p.2 p.2 with hc
  have h1 := isIntegralCurveOn_sprayIn_iff (x := fun t ↦ (g.geodesicFlowIn e (t, p)).1)
    (v := fun t ↦ (g.geodesicFlowIn e (t, p)).2).1
    (isIntegralCurveOn_geodesicFlowIn h he p)
  have key : ∀ s ∈ {t | (t, p) ∈ g.geodesicFlowDomainIn e}, HasDerivWithinAt
      (fun s ↦ g.coordIn e (g.geodesicFlowIn e (s, p)).1 (g.geodesicFlowIn e (s, p)).2
        (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ).1 - s * c) 0
      {t | (t, p) ∈ g.geodesicFlowDomainIn e} s := by
    intro s hs
    have hy := geodesicFlowIn_mem_target h he hs
    have hB := differentiableAt_coordIn_of_two h he hy
    have h6 := hasDerivWithinAt_form_apply (x := fun s ↦ (g.geodesicFlowIn e (s, p)).1)
      (v := fun s ↦ (g.geodesicFlowIn e (s, p)).2) hB (h1 s hs).1 (h1 s hs).2
      (hasDerivAt_fderiv_geodesicFlowIn_fst h he hs δ).hasDerivWithinAt
    have h7 := h6.sub ((hasDerivAt_id s).mul_const c).hasDerivWithinAt
    refine h7.congr_deriv ?_
    have h8 := christoffelIn_koszul (g := g) he1 hy (g.geodesicFlowIn e (s, p)).2
      (g.geodesicFlowIn e (s, p)).2 (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) p δ).1
    have h9 := fderiv_energy_geodesicFlowIn h he hs δ
    simp only [map_neg, neg_apply, h8, hc]
    linarith
  have h2 := eq_of_hasDerivWithinAt_zero (ODE.ordConnected_flowDomain p) key hp h0
  have h3 : g.geodesicFlowIn e (0, p) = p := ODE.flow_zero p
  have h4 : fderiv ℝ (fun q ↦ g.geodesicFlowIn e (0, q)) p = .id ℝ (E × E) := ODE.fderiv_flow_zero p
  simp only [h3, h4, zero_mul, sub_zero, ContinuousLinearMap.id_apply] at h2
  linarith

/-! ### The exponential map -/

/-- The derivative of `exp_x` along the ray is the velocity at the end of the geodesic:
`d(exp_x)_v v = γ'(1)`. -/
theorem fderiv_expIn_ray (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x v : E} (hp : (x, v) ∈ g.expDomainIn e) :
    fderiv ℝ (fun u ↦ g.expIn e (x, u)) v v = (g.geodesicFlowIn e (1, x, v)).2 := by
  haveI := IsStrong.completeSpace_of_mem g (ODE.mem_of_mem_flowDomain hp).1
  have h1 : HasFDerivAt (fun u ↦ g.expIn e (x, u)) (fderiv ℝ (fun u ↦ g.expIn e (x, u)) v)
      ((1 : ℝ) • v) := by
    rw [one_smul]
    have h2 := (hasFDerivAt_geodesicFlowIn_right h he hp).fst
    exact (h2.comp v (hasFDerivAt_prodMk_right x v)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ t • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have h3 := HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun t : ℝ ↦ t • v) h1 h2
  have h4 := (ODE.hasDerivAt_flow (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he) hp).fst
  refine h3.unique (HasDerivAt.congr_of_eventuallyEq (f := fun t ↦ (g.geodesicFlowIn e (t, x, v)).1)
    h4 ?_)
  filter_upwards [((isOpen_geodesicFlowDomainIn h he).preimage
    (by fun_prop : Continuous fun t : ℝ ↦ (t, x, v))).mem_nhds hp] with t ht using expIn_smul h he ht

/-- **The first variation formula for `exp`, the base point moving**:
`B_{exp_x v}(d(exp_x)_v v, d exp_{(x, v)}(a, w)) = B_x(v, a + w + Γ_x(a, v))`. The vector
`w + Γ_x(a, v)` is the covariant derivative of the field `v` along the variation `a` of `x`. -/
theorem first_variation_expIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x v : E} (hp : (x, v) ∈ g.expDomainIn e) (a w : E) :
    g.coordIn e (g.expIn e (x, v)) (fderiv ℝ (fun u ↦ g.expIn e (x, u)) v v)
      (fderiv ℝ (g.expIn e) (x, v) (a, w)) =
        g.coordIn e x v (a + w + g.christoffelIn e x a v) := by
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  have h1 := first_variation_geodesicFlowIn h he hp (a, w)
  have h2 : fderiv ℝ (g.expIn e) (x, v) (a, w) =
      (fderiv ℝ (fun q ↦ g.geodesicFlowIn e (1, q)) (x, v) (a, w)).1 :=
    congrArg (fun L : E × E →L[ℝ] E ↦ L (a, w)) (hasFDerivAt_geodesicFlowIn_right h he hp).fst.fderiv
  have h3 := christoffelIn_koszul (g := g) he1 (ODE.mem_of_mem_flowDomain hp).1 a v v
  have hB := differentiableAt_coordIn_of_two h he (ODE.mem_of_mem_flowDomain hp).1
  have h4 := fderiv_symm hB (.of_forall fun z ↦ g.coordIn_symm e z) v a v
  rw [fderiv_expIn_ray h he hp, h2]
  refine h1.trans ?_
  simp only [map_add, g.coordIn_symm e x v (g.christoffelIn e x a v), h3, h4]
  ring

/-- **The Gauss lemma in a chart**, at every `(x, v)` of the domain of `exp`:
`B_{exp_x v}(d(exp_x)_v v, d(exp_x)_v w) = B_x(v, w)`. -/
theorem gauss_lemma_expIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x v : E} (hp : (x, v) ∈ g.expDomainIn e) (w : E) :
    g.coordIn e (g.expIn e (x, v)) (fderiv ℝ (fun u ↦ g.expIn e (x, u)) v v)
      (fderiv ℝ (fun u ↦ g.expIn e (x, u)) v w) = g.coordIn e x v w := by
  have h1 := first_variation_expIn h he hp 0 w
  have h2 : HasFDerivAt (g.expIn e) (fderiv ℝ (g.expIn e) (x, v)) (x, v) :=
    (hasFDerivAt_geodesicFlowIn_right h he hp).fst.differentiableAt.hasFDerivAt
  have h3 := (h2.comp v (hasFDerivAt_prodMk_right x v)).fderiv
  have h4 : fderiv ℝ (fun u ↦ g.expIn e (x, u)) v w = fderiv ℝ (g.expIn e) (x, v) (0, w) :=
    congrArg (fun L : E →L[ℝ] E ↦ L w) h3
  rw [h4, h1]
  simp

end C2

end Metric

end Lorentz
