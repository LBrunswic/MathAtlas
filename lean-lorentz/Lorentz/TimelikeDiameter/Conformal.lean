import Lorentz.BornInfeldCausal.Conformal
import Lorentz.TimelikeDiameter.Distance

/-!
# Lorentzian lengths and distances under a conformal change of the metric, and a lower bound of a length

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3). No label is marked: these are general lemmas, for a continuous metric on any manifold,
used in Case 1 of the proof of `schwprop:LengthToInfty` (Sbierski, arXiv 1507.00601, Proposition 4.14, `InexSchwarzschild2.tex:1014–1022`):

> Considering again the conformal metric [$h_{\mathrm{ext}} := \frac{1}{D(r)} \gext$] [...] for $s_1 > s_0$, we have
> $L_{(M_{\mathrm{ext}, R} , \gext)}\big(\gamma|_{[s_0, s_1]}\big) > \frac{1}{\sqrt{2}} L_{(M_{\mathrm{ext}, R} , h_{\mathrm{ext}})} \big(\gamma|_{[s_0, s_1]}\big)$.

Let `g' = Ω g`, `Ω ≥ 0` where it is used.

* `Metric.speedOn_of_conformal`: the integrand of the length is multiplied by `√Ω`. `Metric.lorentzLength_of_conformal`: `L_{g'}(c) = ∫ √(Ω ∘ c) √(-g(c', c'))`.
* `Metric.lorentzLength_conformal_le`, `Metric.le_lorentzLength_conformal`: `√k L_g(c) ≤ L_{g'}(c) ≤ √K L_g(c)` if `k ≤ Ω ≤ K` along `c`.
* `Metric.IsConformalTo.lorentzDist_le`, `Metric.IsConformalTo.le_lorentzDist`: the same for the distances, if the bounds hold on the whole manifold and the two time orientations agree.
* `Metric.sub_le_lorentzLength`: if a continuous function `F` of the time has right derivatives, at most the integrand of the length of `c` off a countable set, then
  `F(b) - F(a) ≤ L(c)`. It is the reverse of the bounds by `intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le`, and corners of `c` are allowed.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `h = D⁻¹ g` on `M_{ext,R}` | ⚠ weakened: any two continuous metrics with `g' = Ω g`, on any manifold |
| `γ` timelike, piecewise smooth | ⚠ weakened: any curve piecewise of class C^n, `n ≠ 0`, for the lengths |

## SCOPE (disclosed)

* The inequalities are `≤`. The strict one of `:1020` is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ∞ω} {a b : ℝ}

namespace Metric

variable {g g' : Metric E M} {Ω : M → ℝ} {c : ℝ → M} {k : ℝ}

/-- The integrand of the length for `g' = Ω g` is `√Ω` times that for `g`. -/
theorem speedOn_of_conformal {J : Set ℝ} {t : ℝ} (h : ∀ v w : TangentSpace 𝓘(ℝ, E) (c t), g'.val (c t) v w = Ω (c t) * g.val (c t) v w) (h0 : 0 ≤ Ω (c t)) :
    g'.speedOn c J t = √(Ω (c t)) * g.speedOn c J t := by
  rw [speedOn, speedOn, h, ← mul_neg, Real.sqrt_mul h0]

/-- **The length under a conformal change of the metric**: for `g' = Ω g`, `L_{g'}(c) = ∫ √Ω(c(t)) √(-g(c', c')) dt`. -/
theorem lorentzLength_of_conformal (h : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.val x v w = Ω x * g.val x v w) (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, 0 ≤ Ω (c t)) :
    g'.lorentzLength c a b = ∫ t in a..b, √(Ω (c t)) * g.speedOn c (Icc a b) t :=
  intervalIntegral.integral_congr fun t ht ↦ speedOn_of_conformal (h _) (h0 t (by rwa [uIcc_of_le hab] at ht))

/-- **`L_{Ωg}(c) ≤ √k L_g(c)`** if `0 ≤ Ω ≤ k` along `c`. -/
theorem lorentzLength_conformal_le (hn : n ≠ 0) (h : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.val x v w = Ω x * g.val x v w) (hab : a ≤ b)
    (hc : IsPiecewiseContMDiff E n (Icc a b) c) (h0 : ∀ t ∈ Icc a b, 0 ≤ Ω (c t)) (hk : ∀ t ∈ Icc a b, Ω (c t) ≤ k) :
    g'.lorentzLength c a b ≤ √k * g.lorentzLength c a b := by
  rw [lorentzLength, lorentzLength, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (intervalIntegrable_speedOn hn hab hc) ((intervalIntegrable_speedOn hn hab hc).const_mul _) fun t ht ↦ ?_
  rw [speedOn_of_conformal (h _) (h0 t ht)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hk t ht)) speedOn_nonneg

/-- **`√k L_g(c) ≤ L_{Ωg}(c)`** if `0 ≤ k ≤ Ω` along `c`. -/
theorem le_lorentzLength_conformal (hn : n ≠ 0) (h : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.val x v w = Ω x * g.val x v w) (hab : a ≤ b)
    (hc : IsPiecewiseContMDiff E n (Icc a b) c) (h0 : 0 ≤ k) (hk : ∀ t ∈ Icc a b, k ≤ Ω (c t)) :
    √k * g.lorentzLength c a b ≤ g'.lorentzLength c a b := by
  rw [lorentzLength, lorentzLength, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab ((intervalIntegrable_speedOn hn hab hc).const_mul _) (intervalIntegrable_speedOn hn hab hc) fun t ht ↦ ?_
  rw [speedOn_of_conformal (h _) (h0.trans (hk t ht))]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hk t ht)) speedOn_nonneg

/-- **A lower bound of a length, corners allowed.** `F` is continuous on `[a, b]` with right derivatives `F'` on `]a, b[`, and `F' ≤ √(-g(c', c'))` off a countable set. Then
`F(b) - F(a) ≤ L(c)`. -/
theorem sub_le_lorentzLength (hn : n ≠ 0) (hab : a ≤ b) (hc : IsPiecewiseContMDiff E n (Icc a b) c) {F F' : ℝ → ℝ} (hF : ContinuousOn F (Icc a b))
    (hF' : ∀ t ∈ Ioo a b, HasDerivWithinAt F (F' t) (Ioi t) t) {C : Set ℝ} (hC : C.Countable) (hle : ∀ t ∈ Ioo a b, t ∉ C → F' t ≤ g.speedOn c univ t) :
    F b - F a ≤ g.lorentzLength c a b := by
  classical
  have hint := intervalIntegrable_speed (g := g) hn hab hc
  have hae : g.speedOn c univ =ᵐ[volume] fun t ↦ if t ∈ C then F' t else g.speedOn c univ t := by
    filter_upwards [hC.ae_notMem volume] with t ht
    rw [if_neg ht]
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hF hF' (φ := fun t ↦ if t ∈ C then F' t else g.speedOn c univ t)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hint).congr (ae_restrict_of_ae hae)) fun t ht ↦ by
      split_ifs with h2
      exacts [le_rfl, hle t ht h2]
  refine h1.trans_eq ?_
  rw [lorentzLength_eq hab, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_congr_ae (hae.symm.mono fun _ h _ ↦ h)

namespace IsConformalTo

variable {τ : TimeOrientation g} {τ' : TimeOrientation g'} {p q : M}

/-- **`d_{Ωg}(p, q) ≤ √k d_g(p, q)`** if `0 < Ω ≤ k` and the time orientations agree. -/
theorem lorentzDist_le (hn : n ≠ 0) (h : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.val x v w = Ω x * g.val x v w) (h0 : ∀ x, 0 < Ω x) (hk : ∀ x, Ω x ≤ k)
    (ho : ∀ x, g'.val x (τ'.field x) (τ.field x) < 0) : τ'.lorentzDist n p q ≤ ENNReal.ofReal √k * τ.lorentzDist n p q := by
  have hcf : g.IsConformalTo g' := fun x ↦ ⟨Ω x, h0 x, h x⟩
  refine TimeOrientation.lorentzDist_le fun σ hσ h1 h2 ↦ ?_
  have h3 := (TimeOrientation.isFutureDirectedCurve_iff hn).1 hσ
  have h4 := (hcf.isPiecewiseTimelike_iff ho).1 h3.2
  have h5 := TimeOrientation.ofReal_lorentzLength_le hn zero_lt_one ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨h3.1, h4⟩)
  rw [h1, h2] at h5
  refine (ENNReal.ofReal_le_ofReal (lorentzLength_conformal_le hn h zero_le_one h4.isPiecewiseContMDiff (fun t _ ↦ (h0 _).le) fun t _ ↦ hk _)).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg k)]
  exact mul_le_mul_right h5 _

/-- **`√k d_g(p, q) ≤ d_{Ωg}(p, q)`** if `0 < Ω`, `0 ≤ k ≤ Ω` and the time orientations agree. -/
theorem le_lorentzDist (hn : n ≠ 0) (h : ∀ (x : M) (v w : TangentSpace 𝓘(ℝ, E) x), g'.val x v w = Ω x * g.val x v w) (h0 : ∀ x, 0 < Ω x) (hk0 : 0 ≤ k) (hk : ∀ x, k ≤ Ω x)
    (ho : ∀ x, g'.val x (τ'.field x) (τ.field x) < 0) : ENNReal.ofReal √k * τ.lorentzDist n p q ≤ τ'.lorentzDist n p q := by
  have hcf : g.IsConformalTo g' := fun x ↦ ⟨Ω x, h0 x, h x⟩
  rw [TimeOrientation.lorentzDist_eq_iSup p q, ENNReal.mul_iSup]
  refine iSup_le fun σ ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun ⟨hσ, h1, h2⟩ ↦ ?_
  have h3 := (TimeOrientation.isFutureDirectedCurve_iff hn).1 hσ
  have h5 := TimeOrientation.ofReal_lorentzLength_le hn zero_lt_one ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨h3.1, (hcf.isPiecewiseTimelike_iff ho).2 h3.2⟩)
  rw [h1, h2] at h5
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg k)]
  exact (ENNReal.ofReal_le_ofReal (le_lorentzLength_conformal hn h zero_le_one h3.2.isPiecewiseContMDiff hk0 fun t _ ↦ hk _)).trans h5

end IsConformalTo

end Metric

end Lorentz
