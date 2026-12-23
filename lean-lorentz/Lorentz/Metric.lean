import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Lorentzian metrics on manifolds, of any regularity from C⁰

The representation of the package (`docs/DESIGN.md`; DEC-147, DEC-310). A manifold is a
`ChartedSpace E M` with `E` a real normed space, no boundary, and at least a C¹ structure; a theorem
that needs `E` finite-dimensional asks for it. A `Lorentz.Metric` is a **continuous** field of symmetric bilinear forms of signature
`(-, +, …, +)`. More regularity is a hypothesis on it, never another type:

* `Metric.IsCkMetric n`: the metric is a C^n section (`n = ∞` for a smooth metric);
* `Metric.IsLocallyLipschitz`: its coordinates in the charts are locally Lipschitz (C^{0,1}); this
  asks for a C² manifold.

So a smooth metric, a Lipschitz one and Sbierski's C⁰ extensions have one causality, and a theorem
is stated at the weakest regularity its proof uses.

## SCOPE (disclosed)

* The signature is stated as: some vector `t` has `g(t, t) < 0`, and `g` is positive on the nonzero
  vectors orthogonal to it. This is `(-, +, …, +)` with one minus sign, without Sylvester's law.
  Every timelike vector then has the property of `t` (`Metric.IsTimelike.pos_of_orthogonal`).
* `TimeOrientation` carries the timelike field as data. The notions built on it depend only on
  its cone (`TimeOrientation.precausality_congr`, `Lorentz.MetricRegularity`).
* No connectedness, separation or countability is part of the structures: a theorem asks for what
  it uses.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- A **Lorentzian metric**, continuous, on the manifold `M` modelled on `E`. -/
structure Metric where
  /-- The bilinear form `g_x` on `T_x M`. -/
  val : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ
  symm : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), val x v w = val x w v
  /-- Signature `(-, +, …, +)`. -/
  signature : ∀ x : M, ∃ t : TangentSpace 𝓘(ℝ, E) x, val x t t < 0 ∧
    ∀ v : TangentSpace 𝓘(ℝ, E) x, val x t v = 0 → v ≠ 0 → 0 < val x v v
  /-- The metric is a continuous section of the bundle of bilinear forms. -/
  contMDiff_zero : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 0
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (val x))

variable {E M}

namespace Metric

variable (g : Metric E M)

/-- The metric is of class C^n. For `n ≥ 1` this is meant on a manifold of class C^{n+1}. -/
def IsCkMetric (n : ℕ∞ω) : Prop :=
  ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (g.val x))

theorem isCkMetric_zero : g.IsCkMetric 0 := g.contMDiff_zero

variable {g} in
theorem IsCkMetric.of_le {m n : ℕ∞ω} (h : g.IsCkMetric n) (hmn : m ≤ n) : g.IsCkMetric m :=
  ContMDiff.of_le h hmn

/-- The matrix of the metric in the preferred chart at `x₀`, a function on the model space. -/
def coord (x₀ : M) (y : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x₀
    ⟨(chartAt E x₀).symm y, g.val ((chartAt E x₀).symm y)⟩).2

/-- The metric is **locally Lipschitz** (C^{0,1}): so are its coordinates near the centre of each
preferred chart. The manifold is asked C² (C^{1,1} would do): the coefficients change by the
derivative of the change of charts, so on a C¹ manifold the property would depend on the chart. The
neighbourhood `s` can be shrunk into the chart's target, where `coord` is not a junk value. -/
def IsLocallyLipschitz [IsManifold 𝓘(ℝ, E) 2 M] : Prop :=
  ∀ x₀ : M, ∃ K, ∃ s ∈ 𝓝 (chartAt E x₀ x₀), LipschitzOnWith K (g.coord x₀) s

/-- `v` is timelike: `g(v, v) < 0`. -/
def IsTimelike {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop := g.val x v v < 0

/-- `v` is causal: nonzero with `g(v, v) ≤ 0`. -/
def IsCausalVector {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop := v ≠ 0 ∧ g.val x v v ≤ 0

variable {g} in
theorem IsTimelike.isCausalVector {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (h : g.IsTimelike v) :
    g.IsCausalVector v := by
  refine ⟨?_, le_of_lt h⟩
  rintro rfl
  simp [IsTimelike] at h

/-- The reverse Cauchy–Schwarz step: a symmetric form positive on the nonzero vectors orthogonal
to one vector `t` is positive on those orthogonal to any `u` with `B(u, u) < 0`. -/
theorem pos_of_orthogonal_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) {t : V}
    (ht : ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v) {u : V} (hu : B u u < 0) {v : V}
    (huv : B u v = 0) (hv : v ≠ 0) : 0 < B v v := by
  by_contra hn
  push Not at hn
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have htu : B t u ≠ 0 := fun h ↦ absurd (ht u h hu0) (not_lt.2 hu.le)
  set w := (B t v) • u - (B t u) • v with hw
  have h1 : B t w = 0 := by simp [hw]; ring
  have h2 : B w w ≤ 0 := by
    have : B w w = (B t v) ^ 2 * B u u + (B t u) ^ 2 * B v v := by
      simp [hw, huv, hs v u]; ring
    rw [this]; nlinarith [sq_nonneg (B t v), sq_nonneg (B t u)]
  have h3 : w = 0 := by
    by_contra h; exact absurd (ht w h1 h) (not_lt.2 h2)
  have h4 : B u w = (B t v) * B u u := by simp [hw, huv]
  rw [h3] at h4
  have h5 : B t v = 0 := by
    have : (B t v) * B u u = 0 := by simpa using h4.symm
    exact (mul_eq_zero.1 this).resolve_right hu.ne
  rw [hw, h5] at h3
  simp [htu, hv] at h3

variable {g} in
/-- The metric is positive on the nonzero vectors orthogonal to **any** timelike vector. -/
theorem IsTimelike.pos_of_orthogonal {x : M} {u v : TangentSpace 𝓘(ℝ, E) x}
    (hu : g.IsTimelike u) (h : g.val x u v = 0) (hv : v ≠ 0) : 0 < g.val x v v := by
  obtain ⟨t, -, ht⟩ := g.signature x
  exact pos_of_orthogonal_of_neg (V := TangentSpace 𝓘(ℝ, E) x)
    (LinearMap.mk₂ ℝ (fun a b ↦ g.val x a b) (by simp) (by simp) (by simp) (by simp))
    (g.symm x) ht hu h hv

end Metric

/-- A **time orientation** of `g`: a continuous timelike vector field, future-directed by
convention. -/
structure TimeOrientation (g : Metric E M) where
  /-- The timelike field. -/
  field : ∀ x : M, TangentSpace 𝓘(ℝ, E) x
  continuous_field : Continuous (fun x ↦ (⟨x, field x⟩ : TangentBundle 𝓘(ℝ, E) M))
  timelike : ∀ x, g.IsTimelike (field x)

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- `v` is a future-directed causal vector: causal, with `g(T, v) < 0`. -/
def IsFutureCausal {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  g.IsCausalVector v ∧ g.val x (τ.field x) v < 0

/-- `v` is a future-directed timelike vector. -/
def IsFutureTimelike {x : M} (v : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  g.IsTimelike v ∧ g.val x (τ.field x) v < 0

variable {τ} in
theorem IsFutureTimelike.isFutureCausal {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (h : τ.IsFutureTimelike v) : τ.IsFutureCausal v :=
  ⟨h.1.isCausalVector, h.2⟩

/-- The orienting field is future-directed. -/
theorem isFutureTimelike_field (x : M) : τ.IsFutureTimelike (τ.field x) :=
  ⟨τ.timelike x, τ.timelike x⟩

/-- A causal vector is never orthogonal to the orienting field, so it is future-directed or its
opposite is. -/
theorem val_field_ne_zero {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : g.IsCausalVector v) :
    g.val x (τ.field x) v ≠ 0 :=
  fun h ↦ absurd ((τ.timelike x).pos_of_orthogonal h hv.1) (not_lt.2 hv.2)

/-- The opposite time orientation. -/
def reverse : TimeOrientation g where
  field x := -τ.field x
  continuous_field := by
    have h := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2 τ.continuous_field
    exact (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1
      (ContMDiff.neg_section (V := TangentSpace 𝓘(ℝ, E)) h)
  timelike x := by simpa [Metric.IsTimelike] using τ.timelike x

end TimeOrientation

end Lorentz
