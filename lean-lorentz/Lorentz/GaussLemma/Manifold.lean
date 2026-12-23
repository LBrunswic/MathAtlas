import Lorentz.GaussLemma.ExpDomain

/-!
# The Gauss lemma on the manifold

No chart is in the statements. `Metric.expDomainAt g x` is the domain of `exp_x`.

* `Metric.contMDiffOn_expAt`, `Metric.isOpen_expDomainAt`: `exp_x` is C^m on its open domain.
* `Metric.gauss_lemma`: **the Gauss lemma** (O'Neill, *Semi-Riemannian Geometry*, Ch. 5, Lemma 1),
  `g(d(exp_x)_v v, d(exp_x)_v w) = g_x(v, w)` for **every** `v` in the domain of `exp_x` and every `w`.
* `Metric.velocityOn_expAt_smul`, `Metric.radial_eq_velocityOn`: the radial vector `d(exp_x)_v v` is the
  velocity at the time `1` of the geodesic `t ↦ exp_x (t v)`.
* `Metric.isTimelike_radial_iff`, `Metric.isCausalVector_radial_iff`,
  `Metric.isFutureTimelike_radial_iff`, `Metric.isFutureCausal_radial_iff`: it is timelike, causal,
  future-directed exactly when `v` is.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| a C² metric on a C³ manifold | ✓ carried |
| `v` near `0` | ⚠ weakened: every `v` in the domain of `exp_x`, conjugate points included |
| `M` Hausdorff | ✓ carried, as for `Metric.exp` |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |

## SCOPE (disclosed)

* `g(d(exp_x)_v u, d(exp_x)_v w)` is not computed for `u` not radial: it is not `g_x(u, w)` in general.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} [g.IsStrong] [T2Space M]

/-- The vectors at `x` in the domain of `exp`. -/
def expDomainAt (g : Metric E M) (x : M) : Set E :=
  {v | (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ g.expDomain}

/-- `exp_x` near a vector of its domain, read in the preferred chart at `x` and in a chart at the
end. -/
theorem exists_expAt_eq {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
    [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E) 3 M] (h : g.IsCkMetric n) {x : M} {v : E}
    (hv : v ∈ g.expDomainAt x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M, ∃ W Ψ,
      IsFlowRead g m (chartAt E x) e 1 W Ψ ∧ (chartAt E x x, v) ∈ W ∧
      ∀ u, (chartAt E x x, u) ∈ W →
        u ∈ g.expDomainAt x ∧ g.expAt x u = e.symm (Ψ (chartAt E x x, u)).1 := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  have he₀ : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas _
  have he₀1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
    (IsManifold.maximalAtlas_subset_of_le h3 he₀)
  have h4 : ∀ u : E, coordVec (chartAt E x) (⟨x, u⟩ : TangentBundle 𝓘(ℝ, E) M) =
      (chartAt E x x, u) := fun u ↦
    Prod.ext rfl (congrArg (fun L : E →L[ℝ] E ↦ L u) (dchart_chartAt x))
  obtain ⟨e, he, W, Ψ, hΨ, hW⟩ := exists_isFlowRead_of_mem hm hmn hk h hv he₀ (mem_chart_source E x)
  rw [h4] at hW
  refine ⟨e, he, W, Ψ, hΨ, hW, fun u hu ↦ ?_⟩
  have h5 := hΨ.exp_eq (h.of_le h2) hu
  rw [← h4 u, vecOf_coordVec he₀1 (mem_chart_source E x)] at h5
  rwa [← h4 u]

section Smooth

variable {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (h : g.IsCkMetric n)
include hm hmn hk h

/-- **`exp_x` is defined on an open subset of `T_x M`, and C^m on it**, for a C^n metric on a C^{n+1}
manifold, `m + 1 ≤ n`. -/
theorem contMDiffOn_expAt (x : M) : IsOpen (g.expDomainAt x) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) m (g.expAt x) (g.expDomainAt x) := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  have key : ∀ v ∈ g.expDomainAt x, g.expDomainAt x ∈ 𝓝 v ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) m (g.expAt x) v := fun v hv ↦ by
    obtain ⟨e, he, W, Ψ, hΨ, hW, hE⟩ := exists_expAt_eq hm hmn hk h hv
    have hc : ContDiff ℝ m fun u : E ↦ (chartAt E x x, u) := contDiff_const.prodMk contDiff_id
    have hN := (hΨ.isOpen.preimage hc.continuous).mem_nhds hW
    refine ⟨mem_of_superset hN fun u hu ↦ (hE u hu).1, ?_⟩
    have h5 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) m (fun u ↦ (Ψ (chartAt E x x, u)).1) v :=
      (contDiffAt_fst.comp v ((hΨ.contDiffOn.contDiffAt (hΨ.isOpen.mem_nhds hW)).comp v
        hc.contDiffAt)).contMDiffAt
    have h6 := (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_of_le (n := k) (m := m) (le_self_add.trans
        (hmn.trans (le_self_add.trans hk))) he) (hΨ.mapsTo hW).1).comp v h5
    exact h6.congr_of_eventuallyEq (eventually_of_mem hN fun u hu ↦ (hE u hu).2)
  exact ⟨isOpen_iff_mem_nhds.2 fun v hv ↦ (key v hv).1, fun v hv ↦ (key v hv).2.contMDiffWithinAt⟩

end Smooth

section C2

variable [IsManifold 𝓘(ℝ, E) 3 M] {x : M} {v : E}

theorem isOpen_expDomainAt (hg : g.IsCkMetric 2) (x : M) : IsOpen (g.expDomainAt x) :=
  (contMDiffOn_expAt (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg x).1

theorem hasMFDerivAt_expAt (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v) := by
  obtain ⟨h1, h2⟩ := contMDiffOn_expAt (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num)
    (by norm_num) hg x
  exact ((h2 v hv).contMDiffAt (h1.mem_nhds hv)).mdifferentiableAt (by simp) |>.hasMFDerivAt

/-- **The Gauss lemma**: for every `v` in the domain of `exp_x` and every `w ∈ T_x M`,
`g(d(exp_x)_v v, d(exp_x)_v w) = g_x(v, w)`. -/
theorem gauss_lemma (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) (w : E) :
    g.val (g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v w) = g.val x v w := by
  obtain ⟨e, he, W, Ψ, hΨ, hW, hE⟩ := exists_expAt_eq (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg hv
  have he₀ : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M := IsManifold.chart_mem_maximalAtlas _
  have he₀1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he₀
  have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he
  set q : E × E := (chartAt E x x, v) with hq
  have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ q) q :=
    ((hΨ.contDiffOn.contDiffAt (hΨ.isOpen.mem_nhds hW)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun u ↦ (Ψ (chartAt E x x, u)).1)
      (.fst ℝ E E ∘L fderiv ℝ Ψ q ∘L .inr ℝ E E) v :=
    hasFDerivAt_fst.comp v (h1.comp v (hasFDerivAt_prodMk_right _ v))
  have h3 := HasMFDerivAt.comp v ((mdifferentiable_of_mem_maximalAtlas he1).mdifferentiableAt_symm
    (hΨ.mapsTo hW).1).hasMFDerivAt h2.hasMFDerivAt
  have hN := (hΨ.isOpen.preimage (by fun_prop : Continuous fun u : E ↦
    (chartAt E x x, u))).mem_nhds hW
  have h4 := (h3.congr_of_eventuallyEq (eventually_of_mem hN fun u hu ↦ (hE u hu).2)).mfderiv
  have h5 : ∀ u : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v u : E) =
      dsymm e (Ψ q).1 (fderiv ℝ Ψ q (0, u)).1 := fun u ↦ by rw [h4]; rfl
  have h6 : g.form (g.expAt x v) = g.form (e.symm (Ψ q).1) := by rw [(hE v hW).2]
  have h7 : g.val (g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v w) =
      g.coordIn e (Ψ q).1 (fderiv ℝ Ψ q (0, v)).1 (fderiv ℝ Ψ q (0, w)).1 := by
    change g.form (g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v : E)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v w : E) = _
    rw [h6, h5, h5]
    rfl
  have h8 := hΨ.variation q hW (0, w)
  have h9 : (fderiv ℝ Ψ q (0, v)).1 = (Ψ q).2 := hΨ.fderiv_ray one_ne_zero hg he hW
  have h10 := (fderiv_energyIn hg he₀ (q := q) (mem_chart_target E x)).2 (0, w)
  have h11 : g.val x v w = g.coordIn (chartAt E x) (chartAt E x x) v w := by
    have k1 := g.val_eq_coordIn he₀1 (mem_chart_source E x) v w
    have k2 : ∀ u : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x u : E) = u := fun u ↦
      congrArg (fun L : E →L[ℝ] E ↦ L u) (dchart_chartAt x)
    exact k1.trans (by erw [k2 v, k2 w])
  rw [h7, h9, h8, h10, h11]
  simp [hq]

/-- The norm of the radial field: `g(d(exp_x)_v v, d(exp_x)_v v) = g_x(v, v)`. -/
theorem val_mfderiv_expAt_self (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    g.val (g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v) = g.val x v v := gauss_lemma hg hv v

/-! ### The radial vector -/

/-- **`d(exp_x)_{tv} v` is the velocity of the radial geodesic** `s ↦ exp_x (s v)` at the time
`t ∈ [0, 1]`. -/
theorem velocityOn_expAt_smul (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (velocityOn (E := E) (fun s : ℝ ↦ g.expAt x (s • v)) (Icc 0 1) t : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (t • v) v := by
  have h1 := hasMFDerivAt_expAt hg (smul_mem_expDomain hg hv ht)
  have h2 : HasDerivWithinAt (fun s : ℝ ↦ s • v) v (Icc 0 1) t := by
    simpa using ((hasDerivAt_id t).smul_const v).hasDerivWithinAt
  have h3 := HasMFDerivAt.comp_hasMFDerivWithinAt t (f := fun s : ℝ ↦ s • v) h1
    h2.hasFDerivWithinAt.hasMFDerivWithinAt
  refine velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one t ht) (h3.congr_mfderiv ?_)
  ext
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (t • v) (ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) (t • v) v : E) (1 : ℝ)
  simp

/-- The radial vector `d(exp_x)_v v`, in the tangent bundle, is the velocity at the time `1`. -/
theorem radial_eq_velocityOn (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    (⟨g.expAt x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨g.expAt x ((1 : ℝ) • v),
        velocityOn (fun s : ℝ ↦ g.expAt x (s • v)) (Icc 0 1) 1⟩ := by
  have h1 : ∀ u : E, u = v →
      (⟨g.expAt x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) u v⟩ : TangentBundle 𝓘(ℝ, E) M) =
        ⟨g.expAt x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v⟩ := by rintro u rfl; rfl
  rw [← h1 _ (one_smul ℝ v)]
  exact congrArg (TotalSpace.mk (g.expAt x ((1 : ℝ) • v)))
    (velocityOn_expAt_smul hg hv (right_mem_Icc.2 zero_le_one)).symm

variable {τ : TimeOrientation g}

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
theorem isFutureTimelike_congr {p q : TangentBundle 𝓘(ℝ, E) M} (h : p = q) :
    τ.IsFutureTimelike p.2 ↔ τ.IsFutureTimelike q.2 := by rw [h]

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
theorem isFutureCausal_congr {p q : TangentBundle 𝓘(ℝ, E) M} (h : p = q) :
    τ.IsFutureCausal p.2 ↔ τ.IsFutureCausal q.2 := by rw [h]

/-- The radial vector is timelike exactly when `v` is. -/
theorem isTimelike_radial_iff (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    g.IsTimelike (x := g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v) ↔
      g.IsTimelike (x := x) v := by
  rw [IsTimelike, IsTimelike, val_mfderiv_expAt_self hg hv]

/-- **The radial vector is timelike and future-directed exactly when `v` is.** -/
theorem isFutureTimelike_radial_iff (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    τ.IsFutureTimelike (x := g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v) ↔
      τ.IsFutureTimelike (x := x) v := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg hv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine (isFutureTimelike_congr (radial_eq_velocityOn hg hv)).trans
    (Iff.trans ?_ (isFutureTimelike_congr h2))
  exact ⟨h1.isFutureTimelike (hg.of_le (by norm_num)) ordConnected_Icc h1' h0,
    h1.isFutureTimelike (hg.of_le (by norm_num)) ordConnected_Icc h0 h1'⟩

/-- **The radial vector is causal and future-directed exactly when `v` is.** -/
theorem isFutureCausal_radial_iff (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    τ.IsFutureCausal (x := g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v) ↔
      τ.IsFutureCausal (x := x) v := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨-, h1, h2⟩ := isGeodesicOn_exp_smul hg hv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine (isFutureCausal_congr (radial_eq_velocityOn hg hv)).trans
    (Iff.trans ?_ (isFutureCausal_congr h2))
  exact ⟨h1.isFutureCausal (hg.of_le (by norm_num)) ordConnected_Icc h1' h0,
    h1.isFutureCausal (hg.of_le (by norm_num)) ordConnected_Icc h0 h1'⟩

/-- The radial vector vanishes only at `v = 0`, with no condition on conjugate points. -/
theorem radial_eq_zero_iff (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v : E) = 0 ↔ v = 0 := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨-, h1, -⟩ := isGeodesicOn_exp_smul hg hv
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h3 := h1.velocityOn_eq_zero_iff (hg.of_le (by norm_num)) ordConnected_Icc h1' h0
  have h4 := velocityOn_expAt_smul hg hv h1'
  have h5 := velocityOn_expAt_smul hg hv h0
  rw [one_smul] at h4
  have h6 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) ((0 : ℝ) • v) v : E) = v := by
    rw [zero_smul, mfderiv_expAt_zero hg]
    rfl
  rw [← h4]
  exact h3.trans ⟨fun h ↦ (h5.trans h6).symm.trans h, fun h ↦ (h5.trans h6).trans h⟩

/-- The radial vector is causal exactly when `v` is. -/
theorem isCausalVector_radial_iff (hg : g.IsCkMetric 2) (hv : v ∈ g.expDomainAt x) :
    g.IsCausalVector (x := g.expAt x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (g.expAt x) v v) ↔
      g.IsCausalVector (x := x) v := by
  rw [IsCausalVector, IsCausalVector, val_mfderiv_expAt_self hg hv]
  exact and_congr_left fun _ ↦ (radial_eq_zero_iff hg hv).not

end C2

end Metric

end Lorentz
