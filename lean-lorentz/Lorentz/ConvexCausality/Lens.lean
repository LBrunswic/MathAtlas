import Lorentz.ConvexCausality.Relations

/-!
# Lenses: small sets cut out by two spacelike paraboloids

In coordinates centred at a point, with a linear time `ℓ` and a positive semi-definite form `S` that
vanishes on the time axis only, a **lens** is

`{z | 0 < a + ℓ z - c S(z, z) and 0 < a - ℓ z - c S(z, z)}`,

the part of `ℝ × F` between the paraboloids `t = -a + c|x|²` and `t = a - c|x|²`. For `c` large compared with
the Christoffel symbols it is convex for the geodesics, and for a small `a` its two walls are spacelike, so
that the causal curves cross them in one direction only. A Euclidean ball has the first property and not the
second: its boundary is timelike at the equator, and its diamonds are not compact.

* `Lorentz.exists_lensForm`: `ℓ = -g(T, ·)` and `S` from a Lorentzian form and a timelike vector `T`.
* `Lorentz.min_lens_le_of_geodesic`: along `y'' = -A` with `‖A‖ ≤ C ‖y'‖²`, the wall function
  `a + ℓ - c S` is at least its value at one of the ends.
* `Lorentz.lens_deriv_nonneg`: it increases in the directions `u` of a cone `S(u, u) ≤ 4 ℓ(u)²`, `ℓ(u) > 0`.
* `Lorentz.Metric.eventually_cone`: the causal future-directed vectors near a point are in this cone.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `E` finite-dimensional | used by `exists_lensForm` and `Metric.eventually_cone` only |
| `g` of class C² | ⚠ weakened: continuous in `Metric.eventually_cone`; no metric in the other statements |
| `M` Hausdorff | not used |
| `S` symmetric, positive semi-definite | ✓ carried; given by `exists_lensForm` |

## SCOPE (disclosed)

* `ℓ` and `S` are not normalised: they carry the factors `|T|` and `|T|²`, `T` the timelike vector.

* The constants (`4`, `16 c² S ≤ 1`) are convenient, not optimal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Linear algebra -/

/-- The wall function of a lens. -/
def lens (ℓ : E →L[ℝ] ℝ) (S : E →L[ℝ] E →L[ℝ] ℝ) (c a : ℝ) (z : E) : ℝ := a + ℓ z - c * S z z

variable {ℓ : E →L[ℝ] ℝ} {S : E →L[ℝ] E →L[ℝ] ℝ} {c a : ℝ}

theorem continuous_lens : Continuous (lens ℓ S c a) := by
  unfold lens
  fun_prop

/-- **Cauchy–Schwarz** for a positive semi-definite symmetric form. -/
theorem form_apply_sq_le (hs : ∀ v w, S v w = S w v) (hS : ∀ v, 0 ≤ S v v) (v w : E) :
    S v w ^ 2 ≤ S v v * S w w := by
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le
    (LinearMap.mk₂ ℝ (fun a b ↦ S a b) (by simp) (by simp) (by simp) (by simp)) hS v w
  simp only [LinearMap.mk₂_apply] at h
  rw [hs w v] at h
  rwa [sq]

/-- A symmetric form `B`, negative on `T` and positive on the nonzero vectors orthogonal to `T`, gives
`S = -B(T, T) B + ℓ ⊗ ℓ`, `ℓ = -B(T, ·)`: it is positive semi-definite, and `S + ℓ²` is positive definite. -/
theorem exists_lensForm [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v w, B v w = B w v)
    {T : E} (hT : B T T < 0) (hpos : ∀ v, B T v = 0 → v ≠ 0 → 0 < B v v) :
    ∃ S : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, S v w = S w v) ∧ (∀ v, 0 ≤ S v v) ∧
      (∀ v, S v v = -B T T * B v v + (B T v) ^ 2) ∧
      ∃ K > 0, ∀ v, ‖v‖ ^ 2 ≤ K * (S v v + (B T v) ^ 2) := by
  set S : E →L[ℝ] E →L[ℝ] ℝ := (-B T T) • B + (B T).smulRight (B T) with hSdef
  have hSa : ∀ v w, S v w = -B T T * B v w + B T v * B T w := fun v w ↦ by simp [hSdef]
  have hs : ∀ v w, S v w = S w v := fun v w ↦ by rw [hSa, hSa, hB v w]; ring
  -- `S v v` is `B u u / (-B T T)`, `u` the part of `v` orthogonal to `T`
  have hu : ∀ v, B ((-B T T) • v + B T v • T) ((-B T T) • v + B T v • T) = -B T T * S v v := fun v ↦ by
    rw [hSa]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hB v T]
    ring
  have ho : ∀ v, B T ((-B T T) • v + B T v • T) = 0 := fun v ↦ by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hS : ∀ v, 0 ≤ S v v := fun v ↦ by
    have h1 : 0 ≤ B ((-B T T) • v + B T v • T) ((-B T T) • v + B T v • T) := by
      rcases eq_or_ne ((-B T T) • v + B T v • T) 0 with h | h
      · rw [h]; simp
      · exact (hpos _ (ho v) h).le
    rw [hu] at h1
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  have hP : ∀ v, v ≠ 0 → 0 < S v v + B T v * B T v := fun v hv ↦ by
    rcases eq_or_ne (B T v) 0 with h | h
    · have h1 := hpos v h hv
      rw [hSa, h]
      nlinarith
    · have h1 := hS v
      have h2 : 0 < B T v * B T v := mul_self_pos.2 h
      linarith
  obtain ⟨L, hL⟩ := exists_linearEquiv_euclidean (V := E)
    (LinearMap.mk₂ ℝ (fun a b ↦ S a b + B T a * B T b) (by intros; simp; ring) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring))
    (fun v w ↦ by simp [hs v w]; ring) (fun v hv ↦ by simpa using hP v hv) rfl
  set L' := L.toContinuousLinearEquiv
  refine ⟨S, hs, hS, fun v ↦ by rw [hSa]; ring,
    ‖(L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ 2 + 1, by positivity,
    fun v ↦ ?_⟩
  have h1 : ‖v‖ ≤ ‖(L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ * ‖L v‖ := by
    have h := (L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E).le_opNorm (L v)
    have h' : (L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) (L v) = v :=
      L.symm_apply_apply v
    rwa [h'] at h
  have h2 : ‖L v‖ ^ 2 = S v v + (B T v) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hL]
    simp [sq]
  calc ‖v‖ ^ 2 ≤ (‖(L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ * ‖L v‖) ^ 2 := by
        gcongr
    _ = ‖(L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ 2 * ‖L v‖ ^ 2 := mul_pow _ _ _
    _ ≤ (‖(L'.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖ ^ 2 + 1) * ‖L v‖ ^ 2 := by
        gcongr; linarith
    _ = _ := by rw [h2]

/-! ### The two estimates -/

/-- **The wall function increases in the directions of the cone** `ℓ(u) > 0`, `S(u, u) ≤ 4 ℓ(u)²`, where
`16 c² S(z, z) ≤ 1`: its derivative at `z` is `u ↦ ℓ(u) - 2 c S(z, u)`. The bound is on both signs of the
second term, so that `a - ℓ - c S` decreases. -/
theorem lens_deriv_nonneg (hs : ∀ v w, S v w = S w v) (hS : ∀ v, 0 ≤ S v v) {z u : E}
    (hz : 16 * c ^ 2 * S z z ≤ 1) (hu : 0 < ℓ u) (hu' : S u u ≤ 4 * ℓ u ^ 2) :
    |2 * c * S z u| ≤ ℓ u := by
  refine abs_le_of_sq_le_sq ?_ hu.le
  have h1 := form_apply_sq_le hs hS z u
  calc (2 * c * S z u) ^ 2 = 4 * c ^ 2 * S z u ^ 2 := by ring
    _ ≤ 4 * c ^ 2 * (S z z * S u u) := by gcongr
    _ ≤ 4 * c ^ 2 * (S z z * (4 * ℓ u ^ 2)) := by gcongr; exact hS z
    _ = 16 * c ^ 2 * S z z * ℓ u ^ 2 := by ring
    _ ≤ 1 * ℓ u ^ 2 := by gcongr
    _ = ℓ u ^ 2 := one_mul _

theorem hasFDerivAt_lens (hs : ∀ v w, S v w = S w v) (z : E) :
    HasFDerivAt (lens ℓ S c a) (ℓ - (2 * c) • S z) z := by
  have h1 : HasFDerivAt (fun w ↦ S w w) (S z + S.flip z) z := by
    refine (S.hasFDerivAt (x := z) |>.clm_apply (hasFDerivAt_id z)).congr_fderiv ?_
    ext w
    simp
  refine ((ℓ.hasFDerivAt.const_add a).sub (h1.const_mul c)).congr_fderiv ?_
  ext w
  simp [hs w z]
  ring

/-- **The maximum principle for a lens.** Let `y' = v`, `v' = -A` with `‖A‖ ≤ C ‖v‖²`. If `c` is large, and
`y` stays where `8 c² S ≤ 1`, the wall function `f` of `y` satisfies `f'' ≤ D f'²`, so `-exp(-D f)` is concave,
and `f` is at least its value at one of the ends. -/
theorem min_lens_le_of_geodesic (hs : ∀ v w, S v w = S w v) (hS : ∀ v, 0 ≤ S v v) {K C : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) (hKS : ∀ v, ‖v‖ ^ 2 ≤ K * (S v v + ℓ v ^ 2))
    (hc : K * C * (‖ℓ‖ + ‖S‖ + 1) ≤ c) {y v A : ℝ → E}
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (v t) (Icc 0 1) t)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (-A t) (Icc 0 1) t)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ C * ‖v t‖ ^ 2)
    (hz : ∀ t ∈ Icc (0 : ℝ) 1, 8 * c ^ 2 * S (y t) (y t) ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    min (lens ℓ S c a (y 0)) (lens ℓ S c a (y 1)) ≤ lens ℓ S c a (y t) := by
  set G : ℝ := ‖ℓ‖ + ‖S‖ + 1 with hG
  have hG0 : 0 < G := by positivity
  set D : ℝ := 2 * (K * C * G) + 1 with hD
  have hD0 : 0 < D := by positivity
  set f : ℝ → ℝ := fun t ↦ lens ℓ S c a (y t) with hf
  set f' : ℝ → ℝ := fun t ↦ ℓ (v t) - 2 * c * S (y t) (v t) with hf'
  set f'' : ℝ → ℝ := fun t ↦ -ℓ (A t) - 2 * c * (S (v t) (v t) - S (y t) (A t)) with hf''
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t := fun t ht ↦ by
    have := (hasFDerivAt_lens (ℓ := ℓ) (c := c) (a := a) hs (y t)).comp_hasDerivWithinAt t (hy t ht)
    refine this.congr_deriv ?_
    simp [hf', mul_assoc]
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' t) (Icc 0 1) t := fun t ht ↦ by
    have h3 := ℓ.hasFDerivAt.comp_hasDerivWithinAt t (hv t ht)
    have h4 := (S.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)).clm_apply (hv t ht)
    refine (h3.sub (h4.const_mul (2 * c))).congr_deriv ?_
    simp only [map_neg, hf'', Function.comp]
    ring
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ D * f' t ^ 2 := fun t ht ↦ by
    have h4 : |ℓ (A t)| ≤ ‖ℓ‖ * ‖A t‖ := ℓ.le_opNorm _
    have h5 : |2 * c * S (y t) (A t)| ≤ (‖S‖ + 1) * ‖A t‖ := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h6 := form_apply_sq_le hs hS (y t) (A t)
      have h7 : S (A t) (A t) ≤ ‖S‖ * ‖A t‖ ^ 2 := by
        have := (le_abs_self _).trans (S.le_opNorm₂ (A t) (A t))
        rwa [mul_assoc, ← sq] at this
      calc (2 * c * S (y t) (A t)) ^ 2 = 4 * c ^ 2 * S (y t) (A t) ^ 2 := by ring
        _ ≤ 4 * c ^ 2 * (S (y t) (y t) * S (A t) (A t)) := by gcongr
        _ = 8 * c ^ 2 * S (y t) (y t) * (S (A t) (A t) / 2) := by ring
        _ ≤ 1 * (S (A t) (A t) / 2) := by
            have := hS (A t)
            gcongr
            exact hz t ht
        _ ≤ ‖S‖ * ‖A t‖ ^ 2 := by have := hS (A t); linarith
        _ ≤ ((‖S‖ + 1) * ‖A t‖) ^ 2 := by
            rw [mul_pow]
            gcongr
            nlinarith [norm_nonneg S]
    have h6 : ℓ (v t) ^ 2 ≤ 2 * f' t ^ 2 + S (v t) (v t) := by
      have h7 := form_apply_sq_le hs hS (y t) (v t)
      have h8 : 8 * c ^ 2 * S (y t) (v t) ^ 2 ≤ S (v t) (v t) := by
        calc 8 * c ^ 2 * S (y t) (v t) ^ 2 ≤ 8 * c ^ 2 * (S (y t) (y t) * S (v t) (v t)) := by gcongr
          _ = 8 * c ^ 2 * S (y t) (y t) * S (v t) (v t) := by ring
          _ ≤ 1 * S (v t) (v t) := by
              have := hS (v t)
              gcongr
              exact hz t ht
          _ = _ := one_mul _
      have h9 : ℓ (v t) = f' t + 2 * c * S (y t) (v t) := by simp [hf']
      rw [h9]
      nlinarith [sq_nonneg (f' t - 2 * c * S (y t) (v t))]
    have h7 : ‖A t‖ ≤ C * (K * (2 * S (v t) (v t) + 2 * f' t ^ 2)) := by
      refine (hA t ht).trans ?_
      gcongr
      exact (hKS (v t)).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
    have h8 : G * ‖A t‖ ≤ 2 * (K * C * G) * S (v t) (v t) + 2 * (K * C * G) * f' t ^ 2 := by
      calc G * ‖A t‖ ≤ G * (C * (K * (2 * S (v t) (v t) + 2 * f' t ^ 2))) := by gcongr
        _ = _ := by ring
    have h9 : 2 * (K * C * G) * S (v t) (v t) ≤ 2 * c * S (v t) (v t) := by
      have := hS (v t)
      gcongr
    have h10 := (abs_le.1 h4).1
    have h11 := (abs_le.1 h5).2
    have h12 : G * ‖A t‖ = ‖ℓ‖ * ‖A t‖ + (‖S‖ + 1) * ‖A t‖ := by rw [hG]; ring
    simp only [hf'']
    rw [hD]
    nlinarith [sq_nonneg (f' t)]
  have h4 : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun t ↦ -Real.exp (-D * f t) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (f' := fun t ↦ -(Real.exp (-D * f t) * (-D * f' t)))
      (f'' := fun t ↦ -(Real.exp (-D * f t) * (-D * f' t) * (-D * f' t) +
        Real.exp (-D * f t) * (-D * f'' t)))
      (fun t ht ↦ ((h1 t ht).const_mul (-D)).exp.neg.continuousWithinAt)
      (fun t ht ↦ ((h1 t (interior_subset ht)).const_mul (-D)).exp.neg.mono interior_subset)
      (fun t ht ↦ ((((h1 t (interior_subset ht)).const_mul (-D)).exp.mul
        ((h2 t (interior_subset ht)).const_mul (-D))).neg).mono interior_subset) fun t ht ↦ ?_
    have h5 := h3 t (interior_subset ht)
    have h6 : -(Real.exp (-D * f t) * (-D * f' t) * (-D * f' t) +
        Real.exp (-D * f t) * (-D * f'' t)) =
          Real.exp (-D * f t) * (D * (f'' t - D * f' t ^ 2)) := by ring
    rw [h6]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hD0.le (by linarith))
  have h5 := h4.min_le_of_mem_Icc (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ht
  have key : ∀ s, -Real.exp (-D * f s) ≤ -Real.exp (-D * f t) → f s ≤ f t := fun s h ↦ by
    have h6 := Real.exp_le_exp.1 (neg_le_neg_iff.1 h)
    nlinarith
  rcases min_le_iff.1 h5 with h6 | h6
  · exact (min_le_left _ _).trans (key 0 h6)
  · exact (min_le_right _ _).trans (key 1 h6)

/-! ### The cone in a chart -/

variable {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M}

/-- **The causal vectors near `x₀` are in a cone wider than that of `x₀`**: read in the chart at `x₀`, a
causal future-directed vector `u` at `x` near `x₀` satisfies `ℓ(u) > 0` and `S(u, u) ≤ 4 ℓ(u)²`, where
`ℓ = -g_{x₀}(T, ·)` and `S = -g_{x₀}(T, T) g_{x₀} + ℓ²`, `T` the orienting field at `x₀`. The metric is
continuous. -/
theorem eventually_cone [FiniteDimensional ℝ E] (τ : TimeOrientation g) (x₀ : M)
    {S : E →L[ℝ] E →L[ℝ] ℝ} (hS : ∀ v, S v v = -g.form x₀ (τ.field x₀) (τ.field x₀) * g.form x₀ v v +
      (g.form x₀ (τ.field x₀) v) ^ 2) :
    ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      0 < -g.form x₀ (τ.field x₀) (dchart (chartAt E x₀) x v) ∧
        S (dchart (chartAt E x₀) x v) (dchart (chartAt E x₀) x v) ≤
          4 * (-g.form x₀ (τ.field x₀) (dchart (chartAt E x₀) x v)) ^ 2 := by
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have hy₀ : e x₀ ∈ e.target := e.map_source hx₀
  set t : E := τ.field x₀
  -- the vectors of the unit sphere
  have h1 : ∀ᶠ y in 𝓝 (e x₀), ∀ u ∈ _root_.Metric.sphere (0 : E) 1,
      (g.val (chartVec x₀ (y, u)).1 (chartVec x₀ (y, u)).2
        (chartVec x₀ (y, u)).2 ≤ 0 ∧
        g.val (chartVec x₀ (y, u)).1 (τ.field _)
          (chartVec x₀ (y, u)).2 ≤ 0) →
      0 < -g.form x₀ t u ∧ S u u ≤ 4 * (-g.form x₀ t u) ^ 2 := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
    have hc : ContinuousAt (chartVec (E := E) x₀) (e x₀, u) :=
      (continuousOn_chartVec x₀).continuousAt
        ((e.open_target.prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩)
    have hv : chartVec (E := E) x₀ (e x₀, u) = ⟨x₀, u⟩ := by
      have h2 := dsymm_comp_dchart hea hx₀
      rw [dchart_chartAt x₀] at h2
      exact tangentBundle_mk_eq (e.left_inv hx₀) (congrArg (fun L : E →L[ℝ] E ↦ L u) h2)
    have hc1 := (g.continuous_val_self.continuousAt (x := chartVec x₀ (e x₀, u))).comp hc
    have hc2 := (τ.continuous_val_field.continuousAt (x := chartVec x₀ (e x₀, u))).comp hc
    have hv1 : g.val (chartVec x₀ (e x₀, u)).1 (chartVec x₀ (e x₀, u)).2
        (chartVec x₀ (e x₀, u)).2 = g.form x₀ u u := by rw [hv]; rfl
    have hv2 : g.val (chartVec x₀ (e x₀, u)).1 (τ.field _)
        (chartVec x₀ (e x₀, u)).2 = g.form x₀ t u := by rw [hv]; rfl
    by_cases hn : g.form x₀ u u ≤ 0 ∧ g.form x₀ t u ≤ 0
    · have h2 : g.form x₀ t u ≠ 0 := τ.val_field_ne_zero (x := x₀) (v := u) ⟨hu0, hn.1⟩
      have h3 : 0 < -g.form x₀ t u := neg_pos.2 (lt_of_le_of_ne hn.2 h2)
      have h4 : S u u < 4 * (-g.form x₀ t u) ^ 2 := by
        have h5 : g.form x₀ t t < 0 := τ.timelike x₀
        rw [hS u]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos h5.le hn.1]
      have h5 : ∀ᶠ z : E × E in 𝓝 (e x₀, u), 0 < -g.form x₀ t z.2 :=
        continuousAt_const.eventually_lt (by fun_prop) h3
      have h6 : ∀ᶠ z : E × E in 𝓝 (e x₀, u), S z.2 z.2 < 4 * (-g.form x₀ t z.2) ^ 2 :=
        ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h4
      filter_upwards [h5, h6] with z hz hz' _ using ⟨hz, hz'.le⟩
    · rw [not_and_or, not_le, not_le] at hn
      rcases hn with hn | hn
      · filter_upwards [continuousAt_const.eventually_lt hc1 (hv1 ▸ hn)] with z hz h
        exact absurd h.1 (not_le.2 hz)
      · filter_upwards [continuousAt_const.eventually_lt hc2 (hv2 ▸ hn)] with z hz h
        exact absurd h.2 (not_le.2 hz)
  filter_upwards [(e.continuousAt hx₀).eventually h1, e.open_source.mem_nhds hx₀] with x hx hxe v hv
  set u : E := dchart e x v with hu
  have hinv : dsymm e (e x) u = v :=
    congrArg (fun L : E →L[ℝ] E ↦ L v) (dsymm_comp_dchart hea hxe)
  have hu0 : u ≠ 0 := fun h ↦ hv.1.1 (by rw [← hinv, h]; exact map_zero _)
  have hn0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  -- the unit vector of the direction of `u`
  have h2 : chartVec (E := E) x₀ (e x, ‖u‖⁻¹ • u) = ⟨x, ‖u‖⁻¹ • v⟩ := by
    refine tangentBundle_mk_eq (e.left_inv hxe) ?_
    change dsymm e (e x) (‖u‖⁻¹ • u) = _
    rw [map_smul, hinv]
    rfl
  have h3 := (hv.smul (inv_pos.2 hn0))
  have h4 := hx (‖u‖⁻¹ • u) (by simp [norm_smul, hn0.ne']) (by
    rw [h2]; exact ⟨h3.1.2, h3.2.le⟩)
  simp only [map_smul, smul_eq_mul, smul_apply] at h4
  have h5 : 0 < ‖u‖⁻¹ := inv_pos.2 hn0
  refine ⟨?_, ?_⟩
  · have h6 := h4.1
    rw [← mul_neg] at h6
    exact (mul_pos_iff_of_pos_left h5).1 h6
  · have h6 := h4.2
    have h7 : 0 < ‖u‖⁻¹ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ h7
    linarith

end Metric

end Lorentz
