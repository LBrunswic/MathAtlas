import Lorentz.Geodesic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The exponential map of a Lorentzian metric in a chart

`Metric.expIn e (x, v)` is the end point, read in the chart `e`, of the geodesic over `[0, 1]` that
stays in `e` and starts from `x` with the velocity `v`: the first component of
`Metric.geodesicFlowIn e (1, (x, v))`, on the open set `Metric.expDomainIn e`.

* `Metric.isOpen_expDomainIn`, `Metric.zero_mem_expDomainIn`: the domain is open and contains the zero
  section; `Metric.smul_mem_expDomainIn`: it is star-shaped in the velocity.
* `Metric.contDiffOn_expIn`: `expIn e` is C^m on its domain, for a C^n metric, `m + 1 ≤ n`.
* `Metric.expIn_zero`: `exp (x, 0) = x`. `Metric.expIn_smul`: `exp (x, t v)` is the position at the
  time `t` of the geodesic of initial data `(x, v)`; `Metric.isGeodesicIn_expIn`.
* `Metric.hasFDerivAt_expIn_zero`: the derivative at `(x, 0)` is `(u, w) ↦ u + w`.
* `Metric.exists_openPartialHomeomorph_expIn`: `(x, v) ↦ (x, exp (x, v))` is a diffeomorphism of class
  C^m from a neighbourhood of `(x₀, 0)` onto one of `(x₀, x₀)`.
* `Metric.exists_uniform_normal_ball`: hence, **uniformly in the base point**, a `ρ` and a `δ` such
  that for every `x ∈ B(x₀, δ)` the map `exp_x` is a C^m diffeomorphism of `B(0, ρ)` onto an open set
  containing `B(x₀, δ)`, its inverse being C^m in `(x, y)` jointly.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C^n on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` | ✓ carried, for the conclusions of class C^m |
| the same | ⚠ weakened: C² on C³ for the algebraic statements and the derivative at `0` |
| `g.IsStrong` | ✓ carried (an instance in finite dimension) |

## SCOPE (disclosed)

* `m : ℕ∞`, finite or `∞`, as for the flow; the analytic case is not treated.
* `expIn e` is a junk value outside `expDomainIn e`.
* The balls are those of the norm of `E`, read in the chart.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ### The inverse function theorem, C^m on open sets -/

section Inverse

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **The inverse function theorem**, with the inverse C^m on the whole target, for `m = ∞` also: a
map that is C^m on an open set `D`, with an invertible derivative at `a ∈ D`, restricts to a
diffeomorphism of class C^m of an open neighbourhood of `a` in `D` onto an open set. -/
theorem exists_openPartialHomeomorph_of_contDiffOn [CompleteSpace F] {f : F → G} {D : Set F}
    (hD : IsOpen D) {m : ℕ∞ω} (hm : m ≠ 0) (hf : ContDiffOn ℝ m f D) {a : F} (ha : a ∈ D)
    (L : F ≃L[ℝ] G) (hL : HasFDerivAt f (L : F →L[ℝ] G) a) :
    ∃ Φ : OpenPartialHomeomorph F G, ⇑Φ = f ∧ a ∈ Φ.source ∧ Φ.source ⊆ D ∧
      ContDiffOn ℝ m Φ.symm Φ.target := by
  have hfa : ContDiffAt ℝ m f a := hf.contDiffAt (hD.mem_nhds ha)
  have h1m : (1 : ℕ∞ω) ≤ m := ENat.one_le_iff_ne_zero_withTop.2 hm
  -- the derivative is invertible near `a`
  have hc : ContinuousAt (fderiv ℝ f) a :=
    ((hf.of_le h1m).continuousOn_fderiv_of_isOpen hD le_rfl).continuousAt (hD.mem_nhds ha)
  have hinv : ∀ᶠ z in 𝓝 a, z ∈ D ∧ ∃ A : F ≃L[ℝ] G, (A : F →L[ℝ] G) = fderiv ℝ f z :=
    Filter.Eventually.and (hD.mem_nhds ha) (hc.eventually (by rw [hL.fderiv]; exact L.nhds))
  obtain ⟨S, hS, hSo, haS⟩ := eventually_nhds_iff.1 hinv
  set Φ := (hfa.toOpenPartialHomeomorph f hL hm).restrOpen S hSo with hΦ
  have hsrc : ∀ z ∈ Φ.source, z ∈ S := fun z hz ↦ by
    have : z ∈ (hfa.toOpenPartialHomeomorph f hL hm).source ∧ z ∈ S := by simpa [hΦ] using hz
    exact this.2
  refine ⟨Φ, rfl, ?_, fun z hz ↦ (hS z (hsrc z hz)).1, fun y hy ↦ ?_⟩
  · simpa [hΦ] using ⟨hfa.mem_toOpenPartialHomeomorph_source hL hm, haS⟩
  · obtain ⟨hzD, A, hA⟩ := hS _ (hsrc _ (Φ.map_target hy))
    have h1 := hf.contDiffAt (hD.mem_nhds hzD)
    have h2 : HasFDerivAt f (A : F →L[ℝ] G) (Φ.symm y) := by
      rw [hA]
      exact (h1.differentiableAt (by simpa using hm)).hasFDerivAt
    exact (Φ.contDiffAt_symm hy h2 h1).contDiffWithinAt

/-- The slice at `x` of a local homeomorphism `(x, v) ↦ (x, f (x, v))`: the map `v ↦ f (x, v)`. -/
def sliceHomeomorph (Φ : OpenPartialHomeomorph (F × G) (F × H)) (hΦ : ∀ p, (Φ p).1 = p.1) (x : F) :
    OpenPartialHomeomorph G H where
  toFun v := (Φ (x, v)).2
  invFun y := (Φ.symm (x, y)).2
  source := {v | (x, v) ∈ Φ.source}
  target := {y | (x, y) ∈ Φ.target}
  map_source' v hv := by
    have h : Φ (x, v) = (x, (Φ (x, v)).2) := Prod.ext (hΦ _) rfl
    have h1 := Φ.map_source hv
    rw [h] at h1
    exact h1
  map_target' y hy := by
    have h0 : (Φ.symm (x, y)).1 = x := by rw [← hΦ, Φ.right_inv hy]
    have h : Φ.symm (x, y) = (x, (Φ.symm (x, y)).2) := Prod.ext h0 rfl
    have h1 := Φ.map_target hy
    rw [h] at h1
    exact h1
  left_inv' v hv := by
    have h : Φ (x, v) = (x, (Φ (x, v)).2) := Prod.ext (hΦ _) rfl
    change (Φ.symm (x, (Φ (x, v)).2)).2 = v
    rw [← h, Φ.left_inv hv]
  right_inv' y hy := by
    have h0 : (Φ.symm (x, y)).1 = x := by rw [← hΦ, Φ.right_inv hy]
    have h : Φ.symm (x, y) = (x, (Φ.symm (x, y)).2) := Prod.ext h0 rfl
    change (Φ (x, (Φ.symm (x, y)).2)).2 = y
    rw [← h, Φ.right_inv hy]
  open_source := Φ.open_source.preimage (by fun_prop)
  open_target := Φ.open_target.preimage (by fun_prop)
  continuousOn_toFun := continuous_snd.comp_continuousOn
    (Φ.continuousOn.comp (by fun_prop) fun _ hv ↦ hv)
  continuousOn_invFun := continuous_snd.comp_continuousOn
    (Φ.continuousOn_symm.comp (by fun_prop) fun _ hv ↦ hv)

end Inverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable (g : Metric E M) {e : OpenPartialHomeomorph M E}

/-! ### Definition and domain -/

/-- The `(x, v)` such that the geodesic of initial position `x` and velocity `v` stays in the chart
`e` up to the time `1`. -/
def expDomainIn (e : OpenPartialHomeomorph M E) : Set (E × E) :=
  {p | ((1 : ℝ), p) ∈ g.geodesicFlowDomainIn e}

/-- The **exponential map in the chart `e`**: `(x, v)` goes to the position at the time `1` of the
geodesic of initial position `x` and velocity `v`. -/
def expIn (e : OpenPartialHomeomorph M E) (p : E × E) : E := (g.geodesicFlowIn e (1, p)).1

variable {g}

theorem fst_mem_target_of_mem_expDomainIn {p : E × E} (hp : p ∈ g.expDomainIn e) :
    p.1 ∈ e.target := (ODE.mem_of_mem_flowDomain hp).1

section C2

variable [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M]

theorem isOpen_expDomainIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) :
    IsOpen (g.expDomainIn e) :=
  (isOpen_geodesicFlowDomainIn h he).preimage (by fun_prop : Continuous fun p : E × E ↦ ((1 : ℝ), p))

/-- The domain contains the zero section. -/
theorem zero_mem_expDomainIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x : E} (hx : x ∈ e.target) : (x, 0) ∈ g.expDomainIn e :=
  (geodesicFlowIn_zero h he hx 1).1

/-- `exp (x, 0) = x`. -/
theorem expIn_zero (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x : E} (hx : x ∈ e.target) : g.expIn e (x, 0) = x :=
  congrArg Prod.fst (geodesicFlowIn_zero h he hx 1).2

theorem expIn_mem_target (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {p : E × E} (hp : p ∈ g.expDomainIn e) : g.expIn e p ∈ e.target :=
  (ODE.flow_mem (isOpen_sprayDomain e) (contDiffOn_one_sprayIn h he) hp).1

/-- `(x, t v)` is in the domain of `exp` if and only if the geodesic of initial data `(x, v)` reaches
the time `t` in the chart. -/
theorem smul_mem_expDomainIn_iff (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ} {x v : E} :
    (x, t • v) ∈ g.expDomainIn e ↔ (t, x, v) ∈ g.geodesicFlowDomainIn e := by
  constructor
  · intro ht
    rcases eq_or_ne t 0 with rfl | h0
    · exact ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain ht)
    · have h1 : (t⁻¹ * t, x, t • v) ∈ g.geodesicFlowDomainIn e := by rwa [inv_mul_cancel₀ h0]
      simpa [smul_smul, inv_mul_cancel₀ h0] using (geodesicFlowIn_smul h he h1).1
  · intro ht
    exact (geodesicFlowIn_smul (t := 1) h he (by rwa [mul_one])).1

/-- **`exp (x, t v)` is the geodesic of initial data `(x, v)` at the time `t`.** -/
theorem expIn_smul (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {t : ℝ}
    {x v : E} (ht : (t, x, v) ∈ g.geodesicFlowDomainIn e) :
    g.expIn e (x, t • v) = (g.geodesicFlowIn e (t, x, v)).1 := by
  have h1 := (geodesicFlowIn_smul (t := 1) h he (by rwa [mul_one])).2
  rw [mul_one] at h1
  unfold expIn
  rw [h1]

/-- The domain is star-shaped in the velocity. -/
theorem smul_mem_expDomainIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x v : E} (hp : (x, v) ∈ g.expDomainIn e) :
    (x, t • v) ∈ g.expDomainIn e :=
  (smul_mem_expDomainIn_iff h he).2 (by
    have h1 := ODE.mul_mem_flowDomain hp ht
    rwa [mul_one] at h1)

/-- **`t ↦ exp (x, t v)` is a geodesic** in the chart, at all the times where it is defined. -/
theorem isGeodesicIn_expIn (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    (x v : E) : g.IsGeodesicIn e (fun t : ℝ ↦ e.symm (g.expIn e (x, t • v)))
      {t | (x, t • v) ∈ g.expDomainIn e} := by
  have h1 : {t : ℝ | (x, t • v) ∈ g.expDomainIn e} = {t | (t, x, v) ∈ g.geodesicFlowDomainIn e} :=
    Set.ext fun t ↦ smul_mem_expDomainIn_iff h he
  rw [h1]
  exact (isGeodesicIn_geodesicFlowIn h he (x, v)).congr
    fun t ht ↦ congrArg e.symm (expIn_smul h he ht)

/-- The initial velocity of `t ↦ exp (x, t v)` is `v`. -/
theorem velocityIn_expIn_zero (h : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {x : E} (hx : x ∈ e.target) (v : E) {J : Set ℝ} (hJ : J ∈ 𝓝 (0 : ℝ)) :
    velocityIn e (fun t : ℝ ↦ e.symm (g.expIn e (x, t • v))) J 0 = v := by
  have h0 : ((0 : ℝ), x, v) ∈ g.geodesicFlowDomainIn e :=
    ODE.zero_mem_flowDomain.2 ⟨hx, mem_univ _⟩
  have hv := velocityIn_geodesicFlowIn h he h0 hJ
  have hD : {t : ℝ | (t, x, v) ∈ g.geodesicFlowDomainIn e} ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_geodesicFlowDomainIn h he).preimage
      (by fun_prop : Continuous fun t : ℝ ↦ (t, x, v))).mem_nhds h0
  have hE : (fun t : ℝ ↦ e.symm (g.expIn e (x, t • v))) =ᶠ[𝓝 0]
      fun t ↦ e.symm (g.geodesicFlowIn e (t, x, v)).1 :=
    eventually_of_mem hD fun t ht ↦ congrArg e.symm (expIn_smul h he ht)
  have h2 : g.geodesicFlowIn e (0, x, v) = (x, v) := ODE.flow_zero _
  rw [h2] at hv
  refine Eq.trans ?_ hv
  unfold velocityIn velocityOn
  rw [hE.self_of_nhds, (hE.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq hE.self_of_nhds]

end C2

/-! ### Regularity and the derivative at the zero section -/

/-- **`exp` is C^m on its domain**, for a C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`. -/
theorem contDiffOn_expIn [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
    (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) :
    ContDiffOn ℝ m (g.expIn e) (g.expDomainIn e) :=
  contDiff_fst.comp_contDiffOn ((contDiffOn_geodesicFlowIn hm hmn hk h he).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hp ↦ hp)

/-- **The derivative of `exp` at `(x, 0)` is `(u, w) ↦ u + w`.** -/
theorem hasFDerivAt_expIn_zero [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] (h : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {x : E} (hx : x ∈ e.target) :
    HasFDerivAt (g.expIn e) (.fst ℝ E E + .snd ℝ E E) (x, 0) := by
  have hD := isOpen_expDomainIn h he
  have h0 := zero_mem_expDomainIn h he hx
  have hd : HasFDerivAt (g.expIn e) (fderiv ℝ (g.expIn e) (x, 0)) (x, 0) :=
    (((contDiffOn_expIn (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) h
      he).contDiffAt (hD.mem_nhds h0)).differentiableAt one_ne_zero).hasFDerivAt
  -- along the zero section
  have h1 : fderiv ℝ (g.expIn e) (x, 0) ∘L .inl ℝ E E = .id ℝ E := by
    have h2 : HasFDerivAt (fun y ↦ g.expIn e (y, 0)) (fderiv ℝ (g.expIn e) (x, 0) ∘L .inl ℝ E E) x :=
      HasFDerivAt.comp x (f := fun y ↦ (y, (0 : E))) hd (hasFDerivAt_prodMk_left x 0)
    refine h2.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
    filter_upwards [e.open_target.mem_nhds hx] with y hy using expIn_zero h he hy
  -- along the fibre
  have h3 : ∀ w, fderiv ℝ (g.expIn e) (x, 0) (0, w) = w := by
    intro w
    have h4 : HasDerivAt (fun t : ℝ ↦ (x, t • w)) (0, w) 0 := by
      have h5 := (hasDerivAt_const (0 : ℝ) x).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
      rwa [one_smul] at h5
    have hd' : HasFDerivAt (g.expIn e) (fderiv ℝ (g.expIn e) (x, 0)) (x, (0 : ℝ) • w) := by
      rwa [zero_smul]
    have h5 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (f := fun t : ℝ ↦ (x, t • w)) hd' h4
    have h6 : ((0 : ℝ), x, w) ∈ g.geodesicFlowDomainIn e :=
      ODE.zero_mem_flowDomain.2 ⟨hx, mem_univ _⟩
    have hDt := (isOpen_geodesicFlowDomainIn h he).preimage
      (by fun_prop : Continuous fun t : ℝ ↦ (t, x, w))
    have h7 := ((isIntegralCurveOn_geodesicFlowIn h he (x, w)) 0 h6).hasDerivAt (hDt.mem_nhds h6)
    have h8 : g.geodesicFlowIn e (0, x, w) = (x, w) := ODE.flow_zero _
    simp only [h8] at h7
    have h9 : HasDerivAt (fun t : ℝ ↦ (g.geodesicFlowIn e (t, x, w)).1) w 0 := h7.fst
    refine h5.unique (h9.congr_of_eventuallyEq ?_)
    filter_upwards [hDt.mem_nhds h6] with t ht using expIn_smul h he ht
  refine hd.congr_fderiv ?_
  ext u
  · simpa using congrArg (fun L : E →L[ℝ] E ↦ L u) h1
  · simpa using h3 u

/-! ### The local diffeomorphism -/

/-- The derivative of `(x, v) ↦ (x, exp (x, v))` at `(x, 0)`: `(u, w) ↦ (u, u + w)`. -/
def shear (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : (E × E) ≃L[ℝ] E × E :=
  .equivOfInverse ((ContinuousLinearMap.fst ℝ E E).prod (.fst ℝ E E + .snd ℝ E E))
    ((ContinuousLinearMap.fst ℝ E E).prod (.snd ℝ E E - .fst ℝ E E))
    (fun p ↦ by simp) (fun p ↦ by simp)

section LocalDiffeo

variable [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M)
include hm hmn hk h he

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M] h he [g.IsStrong] in
theorem two_le_three_le : 2 ≤ n ∧ 3 ≤ k := by
  have h1 : (1 : ℕ∞ω) ≤ m := by exact_mod_cast Order.one_le_iff_ne_zero.2 hm
  have h2 : (2 : ℕ∞ω) ≤ n := by
    calc (2 : ℕ∞ω) = 1 + 1 := by norm_num
      _ ≤ m + 1 := by gcongr
      _ ≤ n := hmn
  refine ⟨h2, ?_⟩
  calc (3 : ℕ∞ω) = 2 + 1 := by norm_num
    _ ≤ n + 1 := by gcongr
    _ ≤ k := hk

/-- **`(x, v) ↦ (x, exp (x, v))` is a local diffeomorphism at `(x₀, 0)`**, of class C^m both ways: the
map itself, on an open neighbourhood of `(x₀, 0)` contained in the domain of `exp`. -/
theorem exists_openPartialHomeomorph_expIn {x₀ : E} (hx₀ : x₀ ∈ e.target) :
    ∃ Φ : OpenPartialHomeomorph (E × E) (E × E), (⇑Φ = fun p ↦ (p.1, g.expIn e p)) ∧
      (x₀, 0) ∈ Φ.source ∧ Φ.source ⊆ g.expDomainIn e ∧
      ContDiffOn ℝ m Φ Φ.source ∧ ContDiffOn ℝ m Φ.symm Φ.target := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  haveI := IsStrong.completeSpace_of_mem g hx₀
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  have hg2 := h.of_le h2
  have hc : ContDiffOn ℝ m (fun p : E × E ↦ (p.1, g.expIn e p)) (g.expDomainIn e) :=
    contDiff_fst.contDiffOn.prodMk (contDiffOn_expIn hm hmn hk h he)
  obtain ⟨Φ, h4, h5, h6, h7⟩ := exists_openPartialHomeomorph_of_contDiffOn
    (isOpen_expDomainIn hg2 he3) (by exact_mod_cast hm) hc (zero_mem_expDomainIn hg2 he3 hx₀)
    (shear E) (hasFDerivAt_fst.prodMk (hasFDerivAt_expIn_zero hg2 he3 hx₀))
  exact ⟨Φ, h4, h5, h6, h4 ▸ hc.mono h6, h7⟩

/-- **`exp_x` is a local diffeomorphism at `0`**, of class C^m both ways. -/
theorem exists_openPartialHomeomorph_expIn_fibre {x : E} (hx : x ∈ e.target) :
    ∃ Φ : OpenPartialHomeomorph E E, (⇑Φ = fun v ↦ g.expIn e (x, v)) ∧ 0 ∈ Φ.source ∧
      (∀ v ∈ Φ.source, (x, v) ∈ g.expDomainIn e) ∧
      ContDiffOn ℝ m Φ Φ.source ∧ ContDiffOn ℝ m Φ.symm Φ.target := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := exists_openPartialHomeomorph_expIn hm hmn hk h he hx
  refine ⟨sliceHomeomorph Φ (fun p ↦ by rw [h1]) x, ?_, h2, fun v hv ↦ h3 hv, ?_, ?_⟩
  · funext v
    change (Φ (x, v)).2 = _
    rw [h1]
  · exact contDiff_snd.comp_contDiffOn
      (h4.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
  · exact contDiff_snd.comp_contDiffOn
      (h5.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)

/-- **Normal balls, uniformly in the base point.** For every neighbourhood `W` of `x₀` there are
`δ, ρ > 0` such that, for `x ∈ B(x₀, δ)`:

* the geodesics of initial velocity `v ∈ B(0, ρ)` from `x` are defined up to the time `1` and stay in
  `W`;
* `exp_x` is a C^m diffeomorphism of `B(0, ρ)` onto an open set containing `B(x₀, δ)`.

So two points `x, y` of `B(x₀, δ)` are joined by exactly one geodesic of initial velocity
`w (x, y) ∈ B(0, ρ)`; and `w` is C^m on `B(x₀, δ) × B(x₀, δ)`. -/
theorem exists_uniform_normal_ball {x₀ : E} (hx₀ : x₀ ∈ e.target) {W : Set E} (hW : W ∈ 𝓝 x₀) :
    ∃ δ > 0, ∃ ρ > 0, ∃ w : E × E → E,
      _root_.Metric.ball x₀ δ ⊆ W ∩ e.target ∧
      (∀ x ∈ _root_.Metric.ball x₀ δ, ∀ v ∈ _root_.Metric.ball (0 : E) ρ,
        (x, v) ∈ g.expDomainIn e ∧ ∀ t ∈ Icc (0 : ℝ) 1, g.expIn e (x, t • v) ∈ W) ∧
      (∀ x ∈ _root_.Metric.ball x₀ δ, ∃ Φ : OpenPartialHomeomorph E E,
        (⇑Φ = fun v ↦ g.expIn e (x, v)) ∧ Φ.source = _root_.Metric.ball 0 ρ ∧
        _root_.Metric.ball x₀ δ ⊆ Φ.target ∧ (∀ y, Φ.symm y = w (x, y)) ∧
        ContDiffOn ℝ m Φ Φ.source ∧ ContDiffOn ℝ m Φ.symm Φ.target) ∧
      (∀ x ∈ _root_.Metric.ball x₀ δ, ∀ y ∈ _root_.Metric.ball x₀ δ,
        w (x, y) ∈ _root_.Metric.ball (0 : E) ρ ∧ g.expIn e (x, w (x, y)) = y ∧
        ∀ v ∈ _root_.Metric.ball (0 : E) ρ, g.expIn e (x, v) = y → v = w (x, y)) ∧
      ContDiffOn ℝ m w (_root_.Metric.ball x₀ δ ×ˢ _root_.Metric.ball x₀ δ) := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  have hg2 := h.of_le h2
  obtain ⟨Φ, hΦ, hs, hsD, hc, hc'⟩ := exists_openPartialHomeomorph_expIn hm hmn hk h he hx₀
  have hD := isOpen_expDomainIn hg2 he3
  have h0 := zero_mem_expDomainIn hg2 he3 hx₀
  have hcont : ContinuousAt (g.expIn e) (x₀, 0) :=
    ((contDiffOn_expIn hm hmn hk h he).continuousOn).continuousAt (hD.mem_nhds h0)
  have hN : Φ.source ∩ g.expIn e ⁻¹' W ∈ 𝓝 (x₀, (0 : E)) :=
    inter_mem (Φ.open_source.mem_nhds hs)
      (hcont.preimage_mem_nhds (by rwa [expIn_zero hg2 he3 hx₀]))
  obtain ⟨ρ, hρ, hρN⟩ := _root_.Metric.mem_nhds_iff.1 hN
  -- the open set of the pairs joined by an initial velocity in `B(0, ρ)`
  have hΦ0 : Φ (x₀, 0) = (x₀, x₀) := by rw [hΦ]; exact Prod.ext rfl (expIn_zero hg2 he3 hx₀)
  have hT : Φ.target ∩ Φ.symm ⁻¹' _root_.Metric.ball (x₀, (0 : E)) ρ ∈ 𝓝 (x₀, x₀) := by
    rw [← hΦ0]
    refine inter_mem (Φ.open_target.mem_nhds (Φ.map_source hs)) ?_
    refine (Φ.continuousAt_symm (Φ.map_source hs)).preimage_mem_nhds ?_
    rw [Φ.left_inv hs]
    exact _root_.Metric.ball_mem_nhds _ hρ
  obtain ⟨δ', hδ', hδT⟩ := _root_.Metric.mem_nhds_iff.1 hT
  obtain ⟨δ'', hδ'', hδW⟩ := _root_.Metric.mem_nhds_iff.1
    (inter_mem hW (e.open_target.mem_nhds hx₀))
  set δ := min ρ (min δ' δ'')
  have hδ : 0 < δ := lt_min hρ (lt_min hδ' hδ'')
  have hball : ∀ x ∈ _root_.Metric.ball x₀ δ, ∀ v ∈ _root_.Metric.ball (0 : E) ρ,
      (x, v) ∈ Φ.source ∩ g.expIn e ⁻¹' W := fun x hx v hv ↦ hρN (by
    rw [← ball_prod_same]
    exact ⟨_root_.Metric.ball_subset_ball (min_le_left _ _) hx, hv⟩)
  have hball' : ∀ x ∈ _root_.Metric.ball x₀ δ, ∀ y ∈ _root_.Metric.ball x₀ δ,
      (x, y) ∈ Φ.target ∩ Φ.symm ⁻¹' _root_.Metric.ball (x₀, (0 : E)) ρ := fun x hx y hy ↦ hδT (by
    have hle : δ ≤ δ' := (min_le_right _ _).trans (min_le_left _ _)
    rw [← ball_prod_same]
    exact ⟨_root_.Metric.ball_subset_ball hle hx, _root_.Metric.ball_subset_ball hle hy⟩)
  have hfst : ∀ p, (Φ p).1 = p.1 := fun p ↦ by rw [hΦ]
  have hw : ∀ x ∈ _root_.Metric.ball x₀ δ, ∀ y ∈ _root_.Metric.ball x₀ δ,
      (Φ.symm (x, y)).2 ∈ _root_.Metric.ball (0 : E) ρ := fun x hx y hy ↦ by
    have h4 := (hball' x hx y hy).2
    rw [← ball_prod_same] at h4
    exact h4.2
  have hslice : ∀ x, (⇑(sliceHomeomorph Φ hfst x) = fun v ↦ g.expIn e (x, v)) := fun x ↦ by
    funext v
    change (Φ (x, v)).2 = _
    rw [hΦ]
  refine ⟨δ, hδ, ρ, hρ, fun p ↦ (Φ.symm p).2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (_root_.Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hδW
  · intro x hx v hv
    refine ⟨hsD (hball x hx v hv).1, fun t ht ↦ (hball x hx (t • v) ?_).2⟩
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  · intro x hx
    have hsub : _root_.Metric.ball (0 : E) ρ ⊆ (sliceHomeomorph Φ hfst x).source :=
      fun v hv ↦ (hball x hx v hv).1
    refine ⟨(sliceHomeomorph Φ hfst x).restr (_root_.Metric.ball 0 ρ), hslice x, ?_, ?_,
      fun _ ↦ rfl, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source, _root_.Metric.isOpen_ball.interior_eq]
      exact inter_eq_right.2 hsub
    · intro y hy
      rw [OpenPartialHomeomorph.restr_target]
      exact ⟨(hball' x hx y hy).1, by
        rw [_root_.Metric.isOpen_ball.interior_eq]; exact hw x hx y hy⟩
    · refine ContDiffOn.mono (s := {v | (x, v) ∈ Φ.source}) ?_ ?_
      · exact contDiff_snd.comp_contDiffOn
          (hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
      · rw [OpenPartialHomeomorph.restr_source]
        exact inter_subset_left
    · refine ContDiffOn.mono (s := {y | (x, y) ∈ Φ.target}) ?_ ?_
      · exact contDiff_snd.comp_contDiffOn
          (hc'.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv ↦ hv)
      · rw [OpenPartialHomeomorph.restr_target]
        exact inter_subset_left
  · intro x hx y hy
    have hyt : y ∈ (sliceHomeomorph Φ hfst x).target := (hball' x hx y hy).1
    refine ⟨hw x hx y hy, ?_, fun v hv hvy ↦ ?_⟩
    · have h4 := (sliceHomeomorph Φ hfst x).right_inv hyt
      rwa [hslice] at h4
    · have h4 := (sliceHomeomorph Φ hfst x).left_inv (show v ∈ (sliceHomeomorph Φ hfst x).source from
        (hball x hx v hv).1)
      rw [hslice] at h4
      simp only [hvy] at h4
      exact h4.symm
  · exact contDiff_snd.comp_contDiffOn (hc'.mono fun p hp ↦ (hball' p.1 hp.1 p.2 hp.2).1)

end LocalDiffeo

end Metric

end Lorentz
