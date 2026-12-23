import Lorentz.C0Curves
import Lorentz.C0Extension.Cauchy
import Lorentz.C0Extension.Extension
import Lorentz.VacuumRestart.Foot
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Lorentzian length of a curve, for a continuous metric

Target T-loc-minkowski-timelike-diameter (`programme/roadmap.toml`; layer 3). No label is marked here. The length of
`schwdef:lorentzian_distance_function`, marked in `Lorentz.TimelikeDiameter.Distance` (Sbierski, arXiv 1507.00601, Definition 2.9,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:356`):

> Here, $L(\sigma) := \int_0^1 \sqrt{-g\big(\dot{\sigma}(s), \dot{\sigma}(s)\big)} \, ds$ is also called the
> \emph{Lorentzian length of the timelike curve $\sigma$}.

* `Metric.lorentzLength g c a b`: the length of `c` over `[a, b]`; the paper's is `a = 0`, `b = 1`.
* The integral exists for a curve piecewise of class C^n, `n ≠ 0`: `intervalIntegrable_speed`. The length of a timelike
  curve is positive: `lorentzLength_pos`.
* Additive: `lorentzLength_add`. Independent of the parametrisation: `lorentzLength_comp`, for a strictly increasing
  continuous change of time, differentiable off a countable set; its derivative may vanish. Unchanged on an open subset with
  the restricted metric: `restrict_lorentzLength`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| continuous metric | ✓ carried |
| a timelike curve, piecewise smooth | ⚠ weakened: any curve piecewise of class C^n, `n ≠ 0`; timelike where it is used |

## SCOPE (disclosed)

* At a corner the integrand has the value 0; there are finitely many corners in `[a, b]`.
* For a curve that is not causal the square root is 0 where the velocity is spacelike, as mathlib's `√`; the number then has no
  meaning.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω} {c : ℝ → M} {I J : Set ℝ} {a b m t : ℝ}

/-! ## 1. Piecewise smooth curves over `[a, b]` -/

theorem IsPiecewiseContMDiff.mono (h : IsPiecewiseContMDiff E n I c) (hJ : J ⊆ I) : IsPiecewiseContMDiff E n J c :=
  ⟨fun t ht r hr ↦ h.left t (hJ ht) r (hJ hr), fun t ht r hr ↦ h.right t (hJ ht) r (hJ hr)⟩

/-- Off a finite set a piecewise C^n curve over `[a, b]` is differentiable. -/
theorem IsPiecewiseContMDiff.exists_finite (hn : n ≠ 0) (hab : a < b) (h : IsPiecewiseContMDiff E n (Icc a b) c) :
    ∃ D : Set ℝ, D.Finite ∧ ∀ t ∈ Ioo a b, t ∉ D → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t := by
  obtain ⟨N, u, h0, h1, h2⟩ := (isPiecewiseContMDiff_Icc_iff hab).1 h
  refine ⟨u '' Iic N, (finite_Iic N).image u, fun t ht htD ↦ ?_⟩
  have key : ∀ k ≤ N, t < u k → ∃ i < N, t ∈ Ioo (u i) (u (i + 1)) := by
    intro k
    induction k with
    | zero => intro _ h; rw [h0] at h; exact absurd ht.1 (lt_asymm h)
    | succ k ih =>
      intro hk h
      rcases lt_trichotomy t (u k) with h3 | h3 | h3
      · exact ih (by omega) h3
      · exact absurd ⟨k, by simp only [mem_Iic]; omega, h3.symm⟩ htD
      · exact ⟨k, by omega, h3, h⟩
  obtain ⟨i, hi, hti⟩ := key N le_rfl (by rw [h1]; exact ht.2)
  exact (((h2 i hi).2 t (Ioo_subset_Icc_self hti)).contMDiffAt (Icc_mem_nhds hti.1 hti.2)).mdifferentiableAt hn

variable [IsManifold 𝓘(ℝ, E) 1 M]

theorem TimeOrientation.IsPiecewiseTimelike.isPiecewiseContMDiff {g : Metric E M} {τ : TimeOrientation g}
    (h : τ.IsPiecewiseTimelike n I c) : IsPiecewiseContMDiff E n I c :=
  ⟨fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.1⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩

namespace Metric

variable (g : Metric E M)

/-! ## 2. The length -/

/-- The integrand `√(-g(c', c'))`, the derivative `c'` being taken within `J`. -/
def speedOn (c : ℝ → M) (J : Set ℝ) (t : ℝ) : ℝ :=
  √(-g.val (c t) (velocityOn (E := E) c J t) (velocityOn (E := E) c J t))

/-- **The Lorentzian length** of the curve `c` over `[a, b]`: `∫ √(-g(c', c'))` (Sbierski 1507.00601, Definition 2.9). -/
def lorentzLength (c : ℝ → M) (a b : ℝ) : ℝ := ∫ t in a..b, g.speedOn c (Icc a b) t

/-- For a C¹ arc over `[0, 1]` this is the integral that `Lorentz.TimeSeparation.Length` writes out. -/
theorem lorentzLength_eq_integral_velocity (γ : ℝ → M) : g.lorentzLength γ 0 1 =
    ∫ t in (0 : ℝ)..1, √(-g.val (γ t) (velocity (E := E) γ t) (velocity (E := E) γ t)) := rfl

variable {g}

theorem speedOn_nonneg : 0 ≤ g.speedOn c J t := Real.sqrt_nonneg _

theorem speedOn_of_velocityOn {v : E} (h : (velocityOn (E := E) c J t : E) = v) :
    g.speedOn c J t = √(-g.val (c t) (v : E) (v : E)) := by
  subst h; rfl

theorem speedOn_of_mem_nhds (h : J ∈ 𝓝 t) : g.speedOn c J t = g.speedOn c univ t := by
  have h1 : (velocityOn (E := E) c J t : E) = velocityOn (E := E) c univ t := by
    have := velocityOn_inter (E := E) (γ := c) (J := univ) h
    rwa [univ_inter] at this
  exact speedOn_of_velocityOn h1

/-- The length, with two-sided derivatives. -/
theorem lorentzLength_eq (hab : a ≤ b) : g.lorentzLength c a b = ∫ t in Ioo a b, g.speedOn c univ t := by
  rw [lorentzLength, intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ speedOn_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

theorem lorentzLength_nonneg (hab : a ≤ b) : 0 ≤ g.lorentzLength c a b :=
  intervalIntegral.integral_nonneg hab fun _ _ ↦ speedOn_nonneg

theorem lorentzLength_congr {c' : ℝ → M} (hab : a ≤ b) (h : EqOn c' c (Icc a b)) :
    g.lorentzLength c' a b = g.lorentzLength c a b := by
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  have h1 := velocityOn_congr (E := E) h ht
  have key : ∀ (x y : M) (v w : E), x = y → v = w → √(-g.val x v v) = √(-g.val y w w) := by
    rintro x _ v _ rfl rfl; rfl
  exact key _ _ _ _ (h ht) h1

/-- On a piece the integrand is continuous. -/
theorem continuousOn_speedOn (hn : n ≠ 0) (hab : a < b) (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b)) :
    ContinuousOn (g.speedOn c (Icc a b)) (Icc a b) :=
  Real.continuous_sqrt.comp_continuousOn (g.continuous_val_self.comp_continuousOn
    (continuousOn_velocityOn_of_contMDiffOn (uniqueDiffOn_Icc hab)
      (h.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)))).neg

/-- **The integral of the length exists**, for a curve piecewise of class C^n, `n ≠ 0`. -/
theorem intervalIntegrable_speed (hn : n ≠ 0) (hab : a ≤ b) (h : IsPiecewiseContMDiff E n (Icc a b) c) :
    IntervalIntegrable (g.speedOn c univ) volume a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact IntervalIntegrable.refl
  obtain ⟨N, u, h0, h1, h2⟩ := (isPiecewiseContMDiff_Icc_iff hab).1 h
  rw [← h0, ← h1]
  refine IntervalIntegrable.trans_iterate fun k hk ↦ ?_
  obtain ⟨h3, h4⟩ := h2 k hk
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h3.le]
  exact ((continuousOn_speedOn hn h3 h4).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
    (fun t ht ↦ speedOn_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) measurableSet_Ioo

theorem intervalIntegrable_speedOn (hn : n ≠ 0) (hab : a ≤ b) (h : IsPiecewiseContMDiff E n (Icc a b) c) :
    IntervalIntegrable (g.speedOn c (Icc a b)) volume a b := by
  have h1 := intervalIntegrable_speed (g := g) hn hab h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at h1 ⊢
  exact h1.congr_fun (fun t ht ↦ (speedOn_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm) measurableSet_Ioo

/-- **The length is additive.** -/
theorem lorentzLength_add (hn : n ≠ 0) (h : IsPiecewiseContMDiff E n (Icc a b) c) (hm : m ∈ Icc a b) :
    g.lorentzLength c a m + g.lorentzLength c m b = g.lorentzLength c a b := by
  rw [lorentzLength_eq hm.1, lorentzLength_eq hm.2, lorentzLength_eq (hm.1.trans hm.2),
    ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hm.1, ← intervalIntegral.integral_of_le hm.2,
    ← intervalIntegral.integral_of_le (hm.1.trans hm.2)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_speed hn hm.1 (h.mono (Icc_subset_Icc le_rfl hm.2)))
    (intervalIntegrable_speed hn hm.2 (h.mono (Icc_subset_Icc hm.1 le_rfl)))

/-- **The length of a timelike curve is positive.** -/
theorem lorentzLength_pos {τ : TimeOrientation g} (hn : n ≠ 0) (hab : a < b)
    (h : τ.IsPiecewiseTimelike n (Icc a b) c) : 0 < g.lorentzLength c a b := by
  obtain ⟨r, hr, h1⟩ := h.right a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab
  have h2 := lorentzLength_add (g := g) hn h.isPiecewiseContMDiff (Ioc_subset_Icc_self hr)
  have h3 : 0 < g.lorentzLength c a r :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (intervalIntegrable_speedOn hn hr.1.le (h1.isPiecewiseTimelike hn).isPiecewiseContMDiff)
      (fun t ht ↦ Real.sqrt_pos.2 (neg_pos.2 (h1.2 t (Ioo_subset_Icc_self ht)).1)) hr.1
  linarith [lorentzLength_nonneg (g := g) (c := c) hr.2]

/-! ## 3. Change of parameter -/

/-- The chain rule for the integrand. -/
theorem speedOn_comp {φ : ℝ → ℝ} {k s : ℝ} (hφ : HasDerivAt φ k s)
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (φ s)) :
    g.speedOn (fun s ↦ c (φ s)) univ s = |k| * g.speedOn c univ (φ s) := by
  have h1 := TimeOrientation.velocityOn_comp_of_hasDerivWithinAt (E := E) hc.mdifferentiableWithinAt
    (hφ.hasDerivWithinAt (s := univ)) (mapsTo_univ _ univ) uniqueDiffWithinAt_univ
  rw [speedOn_of_velocityOn h1, speedOn, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg k)]
  congr 1
  let v : TangentSpace 𝓘(ℝ, E) (c (φ s)) := velocityOn (E := E) c univ (φ s)
  change -g.val (c (φ s)) (k • v) (k • v) = k ^ 2 * -g.val (c (φ s)) v v
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

/-- **The length does not depend on the parametrisation**: `φ` is strictly increasing and continuous on `[a, b]`, and
differentiable off a countable set. Its derivative may vanish. -/
theorem lorentzLength_comp {φ : ℝ → ℝ} (hn : n ≠ 0) (hab : a < b) (hφ : ContinuousOn φ (Icc a b))
    (hmono : StrictMonoOn φ (Icc a b)) {C : Set ℝ} (hC : C.Countable)
    (hd : ∀ s ∈ Ioo a b, s ∉ C → DifferentiableAt ℝ φ s) (h : IsPiecewiseContMDiff E n (Icc (φ a) (φ b)) c) :
    g.lorentzLength (fun s ↦ c (φ s)) a b = g.lorentzLength c (φ a) (φ b) := by
  have hlt : φ a < φ b := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  obtain ⟨D, hD, hcD⟩ := h.exists_finite hn hlt
  have hmaps : ∀ s ∈ Ioo a b, φ s ∈ Ioo (φ a) (φ b) := fun s hs ↦
    ⟨hmono (left_mem_Icc.2 hab.le) (Ioo_subset_Icc_self hs) hs.1,
      hmono (Ioo_subset_Icc_self hs) (right_mem_Icc.2 hab.le) hs.2⟩
  have hinj : InjOn φ (Ioo a b) := hmono.injOn.mono Ioo_subset_Icc_self
  set D' : Set ℝ := Ioo a b ∩ φ ⁻¹' D with hD'
  have hD'c : D'.Countable :=
    MapsTo.countable_of_injOn (f := φ) (fun _ h ↦ h.2) (hinj.mono inter_subset_left) hD.countable
  set S : Set ℝ := Ioo a b \ (C ∪ D') with hS
  have hSm : MeasurableSet S := measurableSet_Ioo.diff (hC.union hD'c).measurableSet
  have hSsub : S ⊆ Ioo a b := sdiff_subset
  have h1 : S =ᵐ[volume] Ioo a b := sdiff_null_ae_eq_self ((hC.union hD'c).measure_zero _)
  have h2 : φ '' S =ᵐ[volume] Ioo (φ a) (φ b) := by
    have h3 : Ioo (φ a) (φ b) \ (φ '' (C ∪ D')) ⊆ φ '' S := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hab.le hφ hy
      exact ⟨s, ⟨hs, fun h ↦ hy' ⟨s, h, rfl⟩⟩, rfl⟩
    have h4 : (Ioo (φ a) (φ b) \ (φ '' (C ∪ D')) : Set ℝ) =ᵐ[volume] Ioo (φ a) (φ b) :=
      sdiff_null_ae_eq_self (((hC.union hD'c).image φ).measure_zero _)
    refine (HasSubset.Subset.eventuallyLE ?_).antisymm (h4.symm.le.trans h3.eventuallyLE)
    rintro _ ⟨s, hs, rfl⟩
    exact hmaps s (hSsub hs)
  rw [lorentzLength_eq hab.le, lorentzLength_eq hlt.le, ← setIntegral_congr_set h1, ← setIntegral_congr_set h2,
    integral_image_eq_integral_abs_deriv_smul (f' := deriv φ) hSm (fun s hs ↦
      (hd s hs.1 fun h ↦ hs.2 (.inl h)).hasDerivAt.hasDerivWithinAt) (hinj.mono hSsub)]
  refine setIntegral_congr_fun hSm fun s hs ↦ ?_
  exact speedOn_comp (hd s hs.1 fun h ↦ hs.2 (.inl h)).hasDerivAt
    (hcD _ (hmaps s hs.1) fun h ↦ hs.2 (.inr ⟨hs.1, h⟩))

/-- An affine change of time of positive speed. -/
theorem lorentzLength_comp_affine (hn : n ≠ 0) (hab : a < b) {k : ℝ} (hk : 0 < k) (d : ℝ)
    (h : IsPiecewiseContMDiff E n (Icc (k * a + d) (k * b + d)) c) :
    g.lorentzLength (fun s ↦ c (k * s + d)) a b = g.lorentzLength c (k * a + d) (k * b + d) :=
  lorentzLength_comp (φ := fun s ↦ k * s + d) hn hab (by fun_prop)
    (fun x _ y _ hxy ↦ by simp only; nlinarith) countable_empty (fun s _ _ ↦ by fun_prop) h

/-! ## 4. Open subsets -/

/-- **The length in `(U, g|_U)` is the length in `(M, g)`.** -/
theorem restrict_lorentzLength {U : Opens M} (c : ℝ → U) (a b : ℝ) :
    (g.restrict U).lorentzLength c a b = g.lorentzLength (fun t ↦ (c t).1) a b :=
  intervalIntegral.integral_congr fun _ _ ↦ (speedOn_of_velocityOn velocityOn_opens).symm

end Metric

end Lorentz
