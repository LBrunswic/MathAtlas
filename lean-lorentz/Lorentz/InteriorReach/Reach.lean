import Lorentz.InteriorReach.SphereDistance
import Lorentz.Schwarzschild
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Lemma 6.2: a timelike curve of the Schwarzschild interior moves little near `r = 0`

Programme target T-loc-schw-interior-reach (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 6
(`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`).

* **`schwlem:BoundsOnReach`** — Lemma 6.2, `:1457–1472`: `Lorentz.Schwarzschild.sbierski_lemma_6_2`.

> Let $0<r_0< (2m)^{\frac{1}{d-2}}$. For every $\varepsilon >0$ we can find $0<\tilde{r}_0 < r_0 $ such that for any future directed timelike curve
> $\sigma : (-r_0,0) \to \Mint$, \begin{equation*} \sigma(s) = \big(\sigma_t(s), -s, \sigma_{\omega}(s)\big) \;, \end{equation*} where $\sigma_{\omega}$ is the canonical
> projection of $\sigma$ on the sphere $\Sd$, the following holds: \begin{equation*} d_{\Sd}\big(\sigma_{\omega}(s), \sigma_{\omega}(s') \big) < \varepsilon \end{equation*}
> and \begin{equation*} |\sigma_t(s) - \sigma_t(s')| < \varepsilon \end{equation*} for all  $-\tilde{r}_0 \leq s,s' <0$.

* `int_velocity_bounds`: (BoundTVel) and (BoundAngVel), `:1486–1494`.
* `angleReach`: `Θ(r) = (2/(d-2)) arcsin ((r/r₊)^{(d-2)/2})`, the primitive of the bound of (BoundAngVel) that is zero at `r = 0`.
* **`int_angle_le`**: `x ≤ y` in `M_int` gives `d(θ(x), θ(y)) ≤ Θ(r(x)) - Θ(r(y))`, in every open set. So the angle is `< Θ(r₊) = π/(d-2)` (`int_angle_lt_pi`), and never `π`: (Asump), `:1513–1515`, holds
  in the whole interior (`int_ne_neg`).
* `int_exists_reach_lt`: Lemma 6.2 for the relation `≤`. **`sbierski_lemma_6_2`**: Lemma 6.2 as printed. `int_exists_tendsto`: the remark after it, `σ_t` and `σ_ω` converge.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `σ` future directed, timelike, piecewise smooth (Definitions 2.1, 2.2), `r(σ(s)) = -s` | ✓ carried; ⚠ weakened in `int_exists_reach_lt`: two points `x ≤ y` |
| `r̃₀` depends on `r₀` and `ε` only | ✓ one `r̃₀` for all curves `σ` and all `s`, `s'` |
| `d_{S^{d-1}}` | ✓ the infimum of the lengths for the round metric (`pathEDist_roundSpeed`: the angle) |

## SCOPE (disclosed)

* That a timelike curve can be parametrised by `-r` (`:1453`) is not here; the forms for `≤` do not need it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter InnerProductGeometry Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-! ### The primitive of the angular bound -/

/-- `Θ(r) = (2/(d-2)) arcsin ((r/r₊)^{(d-2)/2})`, the primitive, zero at `r = 0`, of the bound `r^{d/2-2} (2m - r^{d-2})^{-1/2}` of (BoundAngVel). -/
def angleReach (r : ℝ) : ℝ := 2 / ((d : ℝ) - 2) * Real.arcsin √((r / rPlus d m) ^ (d - 2))

variable {d m} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {r : ℝ}

omit hm in
theorem angleReach_zero : angleReach d m 0 = 0 := by simp [angleReach, sub_two_ne_zero]

theorem angleReach_rPlus : angleReach d m (rPlus d m) = Real.pi / ((d : ℝ) - 2) := by
  have h := (sub_two_pos (d := d)).ne'
  rw [angleReach, div_self (rPlus_pos (d := d) (m := m)).ne', one_pow, Real.sqrt_one, Real.arcsin_one]
  field_simp

omit hd hm in
theorem continuous_angleReach : Continuous (angleReach d m) := by unfold angleReach; fun_prop

theorem strictMonoOn_angleReach : StrictMonoOn (angleReach d m) (Icc 0 (rPlus d m)) := by
  have h0 := rPlus_pos (d := d) (m := m)
  have hq : ∀ {r}, r ∈ Icc 0 (rPlus d m) → √((r / rPlus d m) ^ (d - 2)) ∈ Icc (-1 : ℝ) 1 := fun {r} hr ↦
    ⟨by linarith [Real.sqrt_nonneg ((r / rPlus d m) ^ (d - 2))], Real.sqrt_le_one.2 (pow_le_one₀ (div_nonneg hr.1 h0.le) ((div_le_one h0).2 hr.2))⟩
  intro r hr s hs hrs
  refine mul_lt_mul_of_pos_left (Real.strictMonoOn_arcsin (hq hr) (hq hs) (Real.sqrt_lt_sqrt (pow_nonneg (div_nonneg hr.1 h0.le) _) ?_)) (div_pos two_pos sub_two_pos)
  exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hrs h0) (div_nonneg hr.1 h0.le) sub_two_ne_zero

theorem angleReach_nonneg (hr : 0 ≤ r) (hr' : r ≤ rPlus d m) : 0 ≤ angleReach d m r := by
  simpa [angleReach_zero] using strictMonoOn_angleReach.monotoneOn (left_mem_Icc.2 rPlus_pos.le) (show r ∈ Icc 0 (rPlus d m) from ⟨hr, hr'⟩) hr

/-- `Θ′(r) = 1/(r √|D(r)|)`. -/
theorem hasDerivAt_angleReach (hr : 0 < r) (hr' : r < rPlus d m) : HasDerivAt (angleReach d m) (r * √(-D d m r))⁻¹ r := by
  have h0 := rPlus_pos (d := d) (m := m)
  have h2 := sub_two_pos (d := d)
  set q := (r / rPlus d m) ^ (d - 2) with hq
  have hq0 : 0 < q := pow_pos (div_pos hr h0) _
  have hq1 : q < 1 := pow_lt_one₀ (div_pos hr h0).le ((div_lt_one h0).2 hr') sub_two_ne_zero
  have h3 : HasDerivAt (fun r ↦ (r / rPlus d m) ^ (d - 2)) (((d : ℝ) - 2) * q / r) r := by
    refine (((hasDerivAt_id r).div_const (rPlus d m)).fun_pow (d - 2)).congr_deriv ?_
    simp only [id]
    rw [cast_sub_two, hq]
    obtain ⟨k, hk⟩ : ∃ k, d - 2 = k + 1 := Nat.exists_eq_succ_of_ne_zero sub_two_ne_zero
    rw [hk, Nat.add_sub_cancel, pow_succ]
    field_simp
  have hs0 : 0 < √q := Real.sqrt_pos.2 hq0
  have hs1 : √q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hq1
  have h4 := ((Real.hasDerivAt_arcsin (by linarith) hs1.ne).comp r (h3.sqrt hq0.ne')).const_mul (2 / ((d : ℝ) - 2))
  refine h4.congr_deriv ?_
  rw [Real.sq_sqrt hq0.le]
  have hD : -D d m r = (1 - q) / q := by
    rw [D_eq, hq, div_pow]
    have := (pow_pos hr (d - 2)).ne'
    have := (pow_pos h0 (d - 2)).ne'
    field_simp
    ring
  have h5 : 0 < √(1 - q) := Real.sqrt_pos.2 (sub_pos.2 hq1)
  rw [hD, Real.sqrt_div (sub_pos.2 hq1).le]
  have h6 := Real.sq_sqrt hq0.le
  rw [← hq]
  field_simp
  rw [h6]

/-! ### The velocities: (BoundTVel) and (BoundAngVel) -/

/-- **(BoundTVel) and (BoundAngVel)** (`:1488–1494`), for a future timelike vector of `M_int` with `dr = -1`. -/
theorem int_velocity_bounds {x : Interior d m} {v : Model d} (hv : (intTime d m).IsFutureTimelike (x := x) v) (hr : v.1.2 = -1) :
    |v.1.1| < x.1.1.2 ^ (d - 2) / (2 * m - x.1.1.2 ^ (d - 2)) ∧ √(sphForm d x.2 v.2 v.2) < x.1.1.2 ^ ((d : ℝ) / 2 - 2) / √(2 * m - x.1.1.2 ^ (d - 2)) := by
  obtain ⟨-, h1⟩ := intTime_isFutureTimelike_iff.1 hv
  have h0 : 0 < x.1.1.2 := x.1.2.1
  have hD := D_neg x.1.2.1 x.1.2.2
  set r := x.1.1.2 with hrdef
  have hp : 0 < r ^ (d - 2) := pow_pos h0 _
  have hE : 0 < 2 * m - r ^ (d - 2) := by
    rw [← rPlus_pow (d := d) (m := m), sub_pos]; exact pow_lt_pow_left₀ x.1.2.2 h0.le sub_two_ne_zero
  have hD' : -(D d m r)⁻¹ = r ^ (d - 2) / (2 * m - r ^ (d - 2)) := by
    rw [D, one_sub_div hp.ne', inv_div, ← div_neg, neg_sub]
  have hD'' : -D d m r = (2 * m - r ^ (d - 2)) / r ^ (d - 2) := by rw [D, one_sub_div hp.ne', ← neg_div, neg_sub]
  rw [hr, hD', hD'', neg_one_sq, mul_one] at h1
  have h2 := sphForm_nonneg x.2 v.2
  have h3 : 0 ≤ (2 * m - r ^ (d - 2)) / r ^ (d - 2) * v.1.1 ^ 2 := by positivity
  have h4 : 0 ≤ r ^ 2 * sphForm d x.2 v.2 v.2 := by positivity
  constructor
  · refine abs_lt_of_sq_lt_sq ?_ (div_pos hp hE).le
    have h5 : (2 * m - r ^ (d - 2)) / r ^ (d - 2) * v.1.1 ^ 2 < r ^ (d - 2) / (2 * m - r ^ (d - 2)) := by linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm, ← lt_div_iff₀ hE] at h5
    calc v.1.1 ^ 2 < _ := h5
      _ = _ := by ring
  · have h5 : r ^ 2 * sphForm d x.2 v.2 v.2 < r ^ (d - 2) / (2 * m - r ^ (d - 2)) := by linarith
    have h6 : (r ^ ((d : ℝ) / 2 - 2)) ^ 2 * r ^ 2 = r ^ (d - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast r 2, ← Real.rpow_add h0, ← Real.rpow_natCast r (d - 2), cast_sub_two]
      congr 1; push_cast; ring
    refine (Real.sqrt_lt' (div_pos (Real.rpow_pos_of_pos h0 _) (Real.sqrt_pos.2 hE))).2 ?_
    rw [div_pow, Real.sq_sqrt hE.le, lt_div_iff₀ hE]
    rw [lt_div_iff₀ hE, ← h6] at h5
    have h7 : 0 < r ^ 2 := by positivity
    nlinarith

/-! ### The angle along the causal relation -/

/-- **`x ≤_U y` in `M_int` gives `d_{S^{d-1}}(θ(x), θ(y)) ≤ Θ(r(x)) - Θ(r(y))`**, in every open set `U`. -/
theorem int_angle_le {U : Opens (Interior d m)} {x y : Interior d m} (hxy : (intTime d m).causality.le U x y) :
    angle (x.2 : EuclideanSpace ℝ (Fin d)) y.2 ≤ angleReach d m x.1.1.2 - angleReach d m y.1.1.2 := by
  have hu : ∀ q : Sph d, ‖(q : EuclideanSpace ℝ (Fin d))‖ = 1 := fun q ↦ norm_eq_of_mem_sphere q
  have hne : ∀ q : Sph d, (q : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun q ↦ ne_zero_of_mem_unit_sphere q
  have key : ∀ {x y : Interior d m}, (intTime d m).CausalStep U x y → angle (x.2 : EuclideanSpace ℝ (Fin d)) y.2 ≤ angleReach d m x.1.1.2 - angleReach d m y.1.1.2 := by
    rintro x y ⟨γ, hγ⟩
    obtain ⟨h1, h2, h3⟩ := contMDiffOn_curve_iff.1 hγ.contMDiffOn
    have hW := (WarpedProduct.contMDiffOn_sphere_iff (V := EuclideanSpace ℝ (Fin d)) (n := d - 1)).1 h3
    have hv : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (fun s ↦ (γ s).1.1.2) (Icc 0 1) t < 0 ∧
        ‖derivWithin (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (Icc 0 1) t‖ ≤ ((γ t).1.1.2 * √(-D d m (γ t).1.1.2))⁻¹ * -derivWithin (fun s ↦ (γ s).1.1.2) (Icc 0 1) t := by
      intro t ht
      have e1 := velocityOn_curve ((hγ.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero) (uniqueDiffOn_Icc_zero_one t ht)
      have e2 := hγ.velocity t ht
      have e3 := (iff_of_eq (congrArg (fun v : Model d ↦ (intTime d m).IsFutureCausal (x := γ t) v) e1)).1 e2
      obtain ⟨h4, h5⟩ := intTime_isFutureCausal_iff.1 e3
      have h6 := WarpedProduct.roundMetric_velocityOn (V := EuclideanSpace ℝ (Fin d)) (n := d - 1) one_ne_zero zero_lt_one h3 ht
      have h7 : sphForm d (γ t).2 (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) (Icc 0 1) t)
        (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) (Icc 0 1) t) = _ := h6
      simp only [h7] at h5
      refine ⟨h4, ?_⟩
      have hr := (γ t).1.2.1
      have hD := neg_pos.2 (D_neg (γ t).1.2.1 (γ t).1.2.2)
      simp only at h4
      set ρ := derivWithin (fun s ↦ (γ s).1.1.2) (Icc 0 1) t
      set N := ‖derivWithin (fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) (Icc 0 1) t‖
      set r := (γ t).1.1.2
      have h8 : 0 < r * √(-D d m r) := mul_pos hr (Real.sqrt_pos.2 hD)
      rw [← div_eq_inv_mul, le_div_iff₀ h8]
      refine le_of_sq_le_sq ?_ (by linarith)
      have h9 : 0 ≤ -D d m r * derivWithin (fun s ↦ (γ s).1.1.1) (Icc 0 1) t ^ 2 := by positivity
      have h10 : r ^ 2 * N ^ 2 ≤ (-D d m r)⁻¹ * ρ ^ 2 := by rw [inv_neg]; linarith
      rw [mul_pow, mul_pow, Real.sq_sqrt hD.le, neg_sq]
      rw [← div_eq_inv_mul, le_div_iff₀ hD] at h10
      linarith
    have hS : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ -angleReach d m (γ t).1.1.2) (((γ t).1.1.2 * √(-D d m (γ t).1.1.2))⁻¹ * -derivWithin (fun s ↦ (γ s).1.1.2) (Icc 0 1) t) t :=
      fun t ht ↦ by
        have h5 := (h2.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
        have h6 := (HasDerivAt.comp (h₂ := angleReach d m) t (hasDerivAt_angleReach (γ t).1.2.1 (γ t).1.2.2) h5).neg
        exact h6.congr_deriv (by ring)
    have h4 := angle_le_of_norm_derivWithin_le (W := fun s ↦ ((γ s).2 : EuclideanSpace ℝ (Fin d))) zero_lt_one hW (fun t _ ↦ hu (γ t).2)
      (S := fun t ↦ -angleReach d m (γ t).1.1.2) (S' := fun t ↦ ((γ t).1.1.2 * √(-D d m (γ t).1.1.2))⁻¹ * -derivWithin (fun s ↦ (γ s).1.1.2) (Icc 0 1) t)
      (continuous_angleReach.comp_continuousOn h2.continuousOn).neg hS (fun t ht ↦ (hv t (Ioo_subset_Icc_self ht)).2)
    simp only [hγ.source, hγ.target] at h4
    linarith
  rcases hxy with ⟨rfl, -⟩ | hxy
  · rw [angle_self (hne _)]; simp
  · induction hxy with
    | single h => exact key h
    | tail _ h ih =>
      have := key h
      have := angle_le_angle_add_angle (x.2 : EuclideanSpace ℝ (Fin d)) _ _ |>.trans (add_le_add ih (key h))
      linarith

/-- **Two causally related points of `M_int` are at an angle `< π/(d-2)`**, so never antipodal. -/
theorem int_angle_lt_pi {U : Opens (Interior d m)} {x y : Interior d m} (hxy : (intTime d m).causality.le U x y) :
    angle (x.2 : EuclideanSpace ℝ (Fin d)) y.2 < Real.pi / ((d : ℝ) - 2) := by
  rw [← angleReach_rPlus (d := d) (m := m)]
  have h1 := strictMonoOn_angleReach (d := d) (m := m) ⟨x.1.2.1.le, x.1.2.2.le⟩ (right_mem_Icc.2 rPlus_pos.le) x.1.2.2
  have h2 := angleReach_nonneg y.1.2.1.le y.1.2.2.le
  linarith [int_angle_le hxy]

/-- **(Asump) holds in the whole interior** (`:1513–1515`): along the causal relation no point of the sphere is sent to its antipode. The paper has it for `r₀` close to `0`. -/
theorem int_ne_neg {U : Opens (Interior d m)} {x y : Interior d m} (hxy : (intTime d m).causality.le U x y) :
    (y.2 : EuclideanSpace ℝ (Fin d)) ≠ -x.2 ∧ (x.2 : EuclideanSpace ℝ (Fin d)) ≠ -y.2 := by
  have h1 : (y.2 : EuclideanSpace ℝ (Fin d)) ≠ -x.2 := fun h ↦ by
    have h2 := int_angle_lt_pi hxy
    rw [h, angle_self_neg_of_nonzero (ne_zero_of_mem_unit_sphere x.2), lt_div_iff₀ sub_two_pos] at h2
    have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd.out
    nlinarith [Real.pi_pos]
  exact ⟨h1, fun h ↦ h1 (by rw [h, neg_neg])⟩

/-! ### Lemma 6.2 -/

/-- **Lemma 6.2 for the causal relation**: for `ε > 0` and `0 < r₀ < r₊` there is `0 < r̃ < r₀` such that `x ≤ y` in `M_int` and `r(x) ≤ r̃` give `d_{S^{d-1}}(θ(x), θ(y)) < ε` and
`|t(y) - t(x)| < ε`. -/
theorem int_exists_reach_lt {ε r₀ : ℝ} (hε : 0 < ε) (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) :
    ∃ r' ∈ Ioo 0 r₀, ∀ {U : Opens (Interior d m)} {x y : Interior d m}, (intTime d m).causality.le U x y → x.1.1.2 ≤ r' →
      angle (x.2 : EuclideanSpace ℝ (Fin d)) y.2 < ε ∧ |y.1.1.1 - x.1.1.1| < ε := by
  obtain ⟨r₁, h1, h2⟩ := int_exists_abs_t_lt hε h₀ h₀'
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), angleReach d m r < ε := by
    have h4 : Tendsto (angleReach d m) (𝓝 0) (𝓝 0) := by simpa [angleReach_zero] using continuous_angleReach.tendsto (f := angleReach d m) 0
    exact (h4.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  obtain ⟨r₂, h4, h5⟩ := (h3.and (Ioo_mem_nhdsGT h1.1)).exists
  refine ⟨r₂, ⟨h5.1, h5.2.trans h1.2⟩, fun {U x y} hxy hx ↦ ⟨?_, h2 hxy (hx.trans h5.2.le)⟩⟩
  have h6 := strictMonoOn_angleReach.monotoneOn (show x.1.1.2 ∈ Icc 0 (rPlus d m) from ⟨x.1.2.1.le, x.1.2.2.le⟩) (show r₂ ∈ Icc 0 (rPlus d m) from ⟨h5.1.le, (h5.2.trans (h1.2.trans h₀')).le⟩) hx
  linarith [int_angle_le hxy, angleReach_nonneg y.1.2.1.le y.1.2.2.le]

/-- **Lemma 6.2 as printed** (`:1457–1472`), with one `r̃₀` for all curves: `σ : ]-r₀, 0[ → M_int` is a future-directed timelike curve, `r(σ(s)) = -s`. The distance of the sphere is that
of the round metric, the infimum of the lengths of curves, which is the angle. -/
theorem sbierski_lemma_6_2 {r₀ : ℝ} (h₀ : 0 < r₀) (h₀' : r₀ < (2 * m) ^ (1 / ((d : ℝ) - 2))) {ε : ℝ} (hε : 0 < ε) :
    ∃ r' : ℝ, 0 < r' ∧ r' < r₀ ∧ ∀ σ : ℝ → Interior d m, (intTime d m).IsFutureDirectedCurve ∞ (Ioo (-r₀) 0) σ → (∀ s ∈ Ioo (-r₀) 0, (σ s).1.1.2 = -s) →
      ∀ s s' : ℝ, -r' ≤ s → s < 0 → -r' ≤ s' → s' < 0 →
        pathEDist (WarpedProduct.roundSpeed (EuclideanSpace ℝ (Fin d)) (d - 1)) univ (σ s).2 (σ s').2 < ENNReal.ofReal ε ∧ |(σ s).1.1.1 - (σ s').1.1.1| < ε := by
  obtain ⟨r', h1, h2⟩ := int_exists_reach_lt hε h₀ h₀'
  refine ⟨r', h1.1, h1.2, fun σ hσ hr s s' hs hs0 hs' hs0' ↦ ?_⟩
  have hc := ((TimeOrientation.isFutureDirectedCurve_iff (by simp)).1 hσ).2
  have key : ∀ s s' : ℝ, -r' ≤ s → s ≤ s' → s' < 0 → angle ((σ s).2 : EuclideanSpace ℝ (Fin d)) (σ s').2 < ε ∧ |(σ s').1.1.1 - (σ s).1.1.1| < ε := fun s s' hs hss hs0' ↦ by
    have hsI : s ∈ Ioo (-r₀) 0 := ⟨by linarith [h1.2], by linarith⟩
    have hsI' : s' ∈ Ioo (-r₀) 0 := ⟨by linarith [h1.2], hs0'⟩
    refine h2 (U := ⊤) ?_ (by rw [hr s hsI]; linarith)
    rcases hss.eq_or_lt with rfl | hlt
    · exact (intTime d m).causality.le_refl trivial
    · exact (intTime d m).causality.le_of_lt (hc.lt_of_lt (by simp) (W := ⊤) (fun _ _ ↦ trivial) hsI hsI' hlt)
  rw [WarpedProduct.pathEDist_roundSpeed (by have := hd.out; omega), ENNReal.ofReal_lt_ofReal_iff hε]
  rcases le_total s s' with h | h
  · have := key s s' hs h hs0'
    rwa [abs_sub_comm] at this
  · have := key s' s hs' h hs0
    rwa [angle_comm] at this

/-- **`σ_t(s)` and `σ_ω(s)` converge for `s ↗ 0`** (`:1473`). -/
theorem int_exists_tendsto {r₀ : ℝ} (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) {n : ℕ∞ω} (hn : n ≠ 0) {σ : ℝ → Interior d m} (hσ : (intTime d m).IsFutureDirectedCurve n (Ioo (-r₀) 0) σ)
    (hr : ∀ s ∈ Ioo (-r₀) 0, (σ s).1.1.2 = -s) :
    (∃ t₁, Tendsto (fun s ↦ (σ s).1.1.1) (𝓝[<] 0) (𝓝 t₁)) ∧ ∃ θ₁ : Sph d, Tendsto (fun s ↦ (σ s).2) (𝓝[<] 0) (𝓝 θ₁) := by
  have hc := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hσ).2
  have key : ∀ ε > 0, ∃ r' ∈ Ioo 0 r₀, ∀ s s' : ℝ, -r' ≤ s → s < 0 → -r' ≤ s' → s' < 0 → dist (σ s).2 (σ s').2 < ε ∧ dist (σ s).1.1.1 (σ s').1.1.1 < ε := fun ε hε ↦ by
    obtain ⟨r', h1, h2⟩ := int_exists_reach_lt hε h₀ h₀'
    refine ⟨r', h1, fun s s' hs hs0 hs' hs0' ↦ ?_⟩
    have key : ∀ s s' : ℝ, -r' ≤ s → s ≤ s' → s' < 0 → dist (σ s).2 (σ s').2 < ε ∧ dist (σ s).1.1.1 (σ s').1.1.1 < ε := fun s s' hs hss hs0' ↦ by
      have hsI : s ∈ Ioo (-r₀) 0 := ⟨by linarith [h1.2], by linarith⟩
      have hsI' : s' ∈ Ioo (-r₀) 0 := ⟨by linarith [h1.2], hs0'⟩
      have h3 := h2 (U := ⊤) (x := σ s) (y := σ s') (by
        rcases hss.eq_or_lt with rfl | hlt
        · exact (intTime d m).causality.le_refl trivial
        · exact (intTime d m).causality.le_of_lt (hc.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hsI hsI' hlt)) (by rw [hr s hsI]; linarith)
      refine ⟨lt_of_le_of_lt ?_ h3.1, by rw [Real.dist_eq, abs_sub_comm]; exact h3.2⟩
      rw [Subtype.dist_eq, dist_eq_norm]
      exact norm_sub_le_angle (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _)
    rcases le_total s s' with h | h
    · exact key s s' hs h hs0'
    · have := key s' s hs' h hs0
      rwa [dist_comm, dist_comm (σ s').1.1.1] at this
  have hC : ∀ ε > 0, ∃ T ∈ 𝓝[<] (0 : ℝ), ∀ s ∈ T, ∀ s' ∈ T, dist (σ s).2 (σ s').2 < ε ∧ dist (σ s).1.1.1 (σ s').1.1.1 < ε := fun ε hε ↦ by
    obtain ⟨r', h1, h2⟩ := key ε hε
    exact ⟨Ioo (-r') 0, Ioo_mem_nhdsLT (by linarith [h1.1]), fun s hs s' hs' ↦ h2 s s' hs.1.le hs.2 hs'.1.le hs'.2⟩
  constructor
  · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨T, hT, h⟩ := hC ε hε
    exact ⟨_, image_mem_map hT, by rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩; exact (h s hs s' hs').2⟩
  · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨T, hT, h⟩ := hC ε hε
    exact ⟨_, image_mem_map hT, by rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩; exact (h s hs s' hs').1⟩

end Schwarzschild
end Lorentz
