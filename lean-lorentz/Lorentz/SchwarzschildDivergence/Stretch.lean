import Lorentz.Schwarzschild
import Lorentz.TimelikeDiameter.Conformal

/-!
# Stretching a timelike curve of the Schwarzschild exterior in the time `t`

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No label is marked: steps of Case 1 of the proof of `schwprop:LengthToInfty`
(Sbierski, arXiv 1507.00601, Proposition 4.14, `InexSchwarzschild2.tex:1022–1045`).

The paper computes `d(γ(s₀), γ(s)) = √((s - s₀)² - d̄²)` for `h_ext = -dt² + h̄` (TDist), from the Riemannian distance `d̄` of `h̄`. Here a curve is written instead. Given a timelike
curve `γ = (t, r, θ)` over `[a, b]` and `δ > 0`, keep `r` and `θ` and replace `t` by the affine function `λ t + μ` with the same value at `γ(b)` and the value `t(γ(a)) - δ` at `a`. Then
`λ > 1`, and with `T = t(γ(b)) - t(γ(a))` the length for `h_ext` is at least `√(2 δ T)`: this is the term `2 (s - s₀) ε` of `:1043`.

* `stretch l μ`: the map `(t, r, θ) ↦ (l t + μ, r, θ)`. `ext_isPiecewiseTimelike_stretch`: for `l ≥ 1` it sends future timelike curves to future timelike curves.
* `sqrt_le_lorentzLength_stretch`: for `l ≥ 1` and `k² ≤ l² - 1`, `k (t(γ(b)) - t(γ(a))) ≤ L_h(stretch ∘ γ)`.
* **`exists_stretch`**: the curve of the last paragraph.
* `ext_exists_lt_sub`: if `x ≪ y`, then `x` is `≪` some point under `y`: `(t(y) - δ, r(y), θ(y))`, `δ > 0`. It replaces « there exists an `ε > 0` » of `:1033`, by the openness of `≪`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `γ` a timelike curve, piecewise smooth | ⚠ weakened: piecewise of class C^n, `n ≠ 0` |
| `γ` in `M_{ext,R}`, parametrised by `t` | ⚠ weakened: in `M_ext`, any parameter |

## SCOPE (disclosed)

* (TDist) itself, an equality with a Riemannian distance, is not proved. Only a lower bound of the Lorentzian distance is.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {n : ℕ∞ω} {a b l μ : ℝ} {I : Set ℝ} {γ : ℝ → Exterior d m}

/-- The map `(t, r, θ) ↦ (l t + μ, r, θ)` of `M_ext`. -/
def stretch (l μ : ℝ) (x : Exterior d m) : Exterior d m := (⟨(l * x.1.1.1 + μ, x.1.1.2), x.1.2⟩, x.2)

theorem ext_isTimelikeSegment_stretch (hn : n ≠ 0) (hab : a < b) (hl : 1 ≤ l) (h : (extTime d m).IsTimelikeSegment n γ a b) :
    (extTime d m).IsTimelikeSegment n (fun s ↦ stretch l μ (γ s)) a b := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := (ext_isTimelikeSegment_iff hn hab).1 h
  refine (ext_isTimelikeSegment_iff hn hab).2 ⟨⟨(contDiffOn_const.mul h1).add contDiffOn_const, h2, h3⟩, fun s hs ↦ ?_⟩
  obtain ⟨h5, h6⟩ := h4 s hs
  have h7 : derivWithin (fun s ↦ (stretch l μ (γ s)).1.1.1) (Icc a b) s = l * derivWithin (fun s ↦ (γ s).1.1.1) (Icc a b) s := by
    change derivWithin (fun s ↦ l * (γ s).1.1.1 + μ) (Icc a b) s = _
    rw [derivWithin_add_const, derivWithin_const_mul _ (h1.differentiableOn hn s hs)]
  rw [h7]
  refine ⟨by positivity, h6.trans_le ?_⟩
  change _ ≤ D d m (γ s).1.1.2 * _
  refine mul_le_mul_of_nonneg_left ?_ (D_pos (γ s).1.2).le
  rw [mul_pow]
  exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hl)

theorem ext_isPiecewiseTimelike_stretch (hn : n ≠ 0) (hl : 1 ≤ l) (h : (extTime d m).IsPiecewiseTimelike n I γ) :
    (extTime d m).IsPiecewiseTimelike n I fun s ↦ stretch l μ (γ s) :=
  ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ k ↦ ⟨k.1, ext_isTimelikeSegment_stretch hn k.1.2 hl k.2⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ k ↦ ⟨k.1, ext_isTimelikeSegment_stretch hn k.1.1 hl k.2⟩⟩

/-- **The length, for `h_ext`, of a stretched timelike curve**: at least `k` times the increase of `t` along `γ`, if `k² ≤ l² - 1`. -/
theorem sqrt_le_lorentzLength_stretch (hn : n ≠ 0) (hab : a ≤ b) (hl : 1 ≤ l) {k : ℝ} (hk : k ^ 2 ≤ l ^ 2 - 1) (h : (extTime d m).IsPiecewiseTimelike n (Icc a b) γ) :
    k * ((γ b).1.1.1 - (γ a).1.1.1) ≤ (optMetric d m).lorentzLength (fun s ↦ stretch l μ (γ s)) a b := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [Metric.lorentzLength]
  have hσ := ext_isPiecewiseTimelike_stretch (μ := μ) hn hl h
  obtain ⟨C, hC, hC1⟩ := h.isPiecewiseContMDiff.exists_finite hn hab'
  obtain ⟨C', hC', hC1'⟩ := hσ.isPiecewiseContMDiff.exists_finite hn hab'
  have ht : ContinuousOn (fun s ↦ (γ s).1.1.1) (Icc a b) := (contMDiff_t_ext (d := d) (m := m)).continuous.comp_continuousOn (h.continuousOn hn)
  have hd1 : ∀ s ∈ Ioo a b, DifferentiableWithinAt ℝ (fun s ↦ (γ s).1.1.1) (Ioi s) s := fun s hs ↦ by
    obtain ⟨r, hr, h1⟩ := h.right s (Ioo_subset_Icc_self hs) b (right_mem_Icc.2 hab) hs.2
    have h2 := ((ext_isTimelikeSegment_iff hn hr.1).1 h1).1.1.differentiableOn hn s (left_mem_Icc.2 hr.1.le)
    exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hr.1)
  have key := Metric.sub_le_lorentzLength (g := optMetric d m) hn hab hσ.isPiecewiseContMDiff (F := fun s ↦ k * (γ s).1.1.1)
    (F' := fun s ↦ k * derivWithin (fun s ↦ (γ s).1.1.1) (Ioi s) s) (continuousOn_const.mul ht) (fun s hs ↦ (hd1 s hs).hasDerivWithinAt.const_mul k)
    (hC.union hC').countable fun s hs hsC ↦ ?_
  · linarith
  have h1 := hC1 s hs fun h ↦ hsC (.inl h)
  have h1' := hC1' s hs fun h ↦ hsC (.inr h)
  obtain ⟨r, hr, h2⟩ := h.right s (Ioo_subset_Icc_self hs) b (right_mem_Icc.2 hab) hs.2
  have hsr : s ∈ Icc s r := left_mem_Icc.2 hr.1.le
  have hv := velocityOn_curve h1.mdifferentiableWithinAt (J := univ) uniqueDiffWithinAt_univ
  have hv' := velocityOn_curve h1'.mdifferentiableWithinAt (J := univ) uniqueDiffWithinAt_univ
  -- the velocity of `γ` is timelike
  have h3 := (Metric.velocityOn_subset (E := Model d) (subset_univ (Icc s r)) h1.mdifferentiableWithinAt (uniqueDiffOn_Icc hr.1 s hsr)).trans hv
  have h4 := (iff_of_eq (congrArg (fun v : Model d ↦ (extTime d m).IsFutureTimelike (x := γ s) v) h3)).1 (h2.2 s hsr)
  obtain ⟨h5, h6⟩ := extTime_isFutureTimelike_iff.1 h4
  have hdt : DifferentiableAt ℝ (fun s ↦ (γ s).1.1.1) s := by
    by_contra h0
    rw [derivWithin_univ, deriv_zero_of_not_differentiableAt h0] at h5
    exact lt_irrefl _ h5
  have h7 : derivWithin (fun s ↦ (γ s).1.1.1) (Ioi s) s = derivWithin (fun s ↦ (γ s).1.1.1) univ s := by
    rw [derivWithin_univ]; exact hdt.derivWithin (uniqueDiffWithinAt_Ioi s)
  have h8 : derivWithin (fun s ↦ (stretch l μ (γ s)).1.1.1) univ s = l * derivWithin (fun s ↦ (γ s).1.1.1) univ s := by
    change derivWithin (fun s ↦ l * (γ s).1.1.1 + μ) univ s = _
    rw [derivWithin_add_const, derivWithin_const_mul _ hdt.differentiableWithinAt]
  rw [h8] at hv'
  rw [h7, Metric.speedOn_of_velocityOn hv']
  have hform := optMetric_form (stretch l μ (γ s)) ((l * derivWithin (fun s ↦ (γ s).1.1.1) univ s, derivWithin (fun s ↦ (γ s).1.1.2) univ s),
    (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) univ s : EuclideanSpace ℝ (Fin (d - 1))))
    ((l * derivWithin (fun s ↦ (γ s).1.1.1) univ s, derivWithin (fun s ↦ (γ s).1.1.2) univ s),
    (Metric.velocityOn (E := EuclideanSpace ℝ (Fin (d - 1))) (fun s ↦ (γ s).2) univ s : EuclideanSpace ℝ (Fin (d - 1))))
  refine le_trans ?_ (le_of_eq (congrArg (fun x : ℝ ↦ √(-x)) hform).symm)
  refine Real.le_sqrt_of_sq_le ?_
  have hD := D_pos (γ s).1.2
  change _ ≤ -(-(l * _ * (l * _)) + (D d m (γ s).1.1.2)⁻¹ ^ 2 * (_ * _) + (γ s).1.1.2 ^ 2 / D d m (γ s).1.1.2 * sphForm d (γ s).2 _ _)
  dsimp only at h5 h6
  revert h5 h6
  generalize sphForm d (γ s).2 _ _ = S
  generalize derivWithin (fun s ↦ (γ s).1.1.1) univ s = t'
  generalize derivWithin (fun s ↦ (γ s).1.1.2) univ s = r'
  generalize (γ s).1.1.2 = r₀ at hD ⊢
  generalize D d m r₀ = D' at hD ⊢
  intro h5 h6
  have h9 : D'⁻¹ ^ 2 * (r' * r') + r₀ ^ 2 / D' * S < t' ^ 2 := by
    have h10 := mul_lt_mul_of_pos_left h6 (inv_pos.2 hD)
    have h11 : D'⁻¹ * (D' * t' ^ 2) = t' ^ 2 := inv_mul_cancel_left₀ hD.ne' _
    rw [h11] at h10
    refine lt_of_eq_of_lt ?_ h10
    rw [div_eq_mul_inv]; ring
  have h12 := mul_le_mul_of_nonneg_right hk (sq_nonneg t')
  nlinarith

/-- **The curve that replaces (TDist).** `γ` is a future timelike curve over `[a, b]` and `δ > 0`. There is a future timelike curve `σ` over `[a, b]` from
`(t(γ(a)) - δ, r(γ(a)), θ(γ(a)))` to `γ(b)`, with the same `r` and `θ` as `γ` at each time, of length at least `√(2 δ (t(γ(b)) - t(γ(a))))` for `h_ext`. -/
theorem exists_stretch (hn : n ≠ 0) (hab : a < b) {δ : ℝ} (hδ : 0 < δ) (h : (extTime d m).IsPiecewiseTimelike n (Icc a b) γ) : ∃ σ : ℝ → Exterior d m,
    (extTime d m).IsPiecewiseTimelike n (Icc a b) σ ∧ σ a = stretch 1 (-δ) (γ a) ∧ σ b = γ b ∧ (∀ s, (σ s).1.1.2 = (γ s).1.1.2 ∧ (σ s).2 = (γ s).2) ∧
      √(2 * δ * ((γ b).1.1.1 - (γ a).1.1.1)) ≤ (optMetric d m).lorentzLength σ a b := by
  have hT : 0 < (γ b).1.1.1 - (γ a).1.1.1 := sub_pos.2 (ext_lt_of_lt (c := 0) le_rfl
    (h.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab)).1
  set T := (γ b).1.1.1 - (γ a).1.1.1 with hTdef
  have hl : 1 ≤ 1 + δ / T := by have := div_pos hδ hT; linarith
  refine ⟨fun s ↦ stretch (1 + δ / T) (-δ - δ / T * (γ a).1.1.1) (γ s), ext_isPiecewiseTimelike_stretch hn hl h, ?_, ?_, fun s ↦ ⟨rfl, rfl⟩, ?_⟩
  · refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl
    change (1 + δ / T) * (γ a).1.1.1 + (-δ - δ / T * (γ a).1.1.1) = 1 * (γ a).1.1.1 + -δ
    ring
  · refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl
    change (1 + δ / T) * (γ b).1.1.1 + (-δ - δ / T * (γ a).1.1.1) = (γ b).1.1.1
    have h1 : δ / T * T = δ := div_mul_cancel₀ _ hT.ne'
    rw [hTdef] at h1 ⊢
    linear_combination h1
  · refine le_trans (le_of_eq ?_) (sqrt_le_lorentzLength_stretch hn hab.le hl (k := √(2 * δ / T)) ?_ h)
    · rw [← hTdef, show 2 * δ * T = 2 * δ / T * T ^ 2 by field_simp, Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
    · rw [Real.sq_sqrt (by positivity)]
      have := sq_nonneg (δ / T)
      have h2 : 2 * δ / T = 2 * (δ / T) := by ring
      rw [h2]; nlinarith

/-- **The `ε` of `:1033`, by the openness of `≪`**: if `x ≪ y`, then `x ≪ (t(y) - δ, r(y), θ(y))` for some `δ > 0`. -/
theorem ext_exists_lt_sub {x y : Exterior d m} (h : (extTime d m).causality.lt ⊤ x y) : ∃ δ > 0, (extTime d m).causality.lt ⊤ x (stretch 1 (-δ) y) := by
  have hc : Continuous fun δ : ℝ ↦ stretch 1 (-δ) y := by unfold stretch; fun_prop
  have h0 : stretch 1 (-0) y = y := Prod.ext (Subtype.ext (Prod.ext (by change 1 * y.1.1.1 + -0 = _; ring) rfl)) rfl
  have h1 : ∀ᶠ δ : ℝ in 𝓝 0, (extTime d m).causality.lt ⊤ x (stretch 1 (-δ) y) :=
    (((extTime d m).causality.isOpen_lt_right ⊤ x).preimage hc).mem_nhds (by change (extTime d m).causality.lt ⊤ x (stretch 1 (-0) y); rwa [h0])
  obtain ⟨δ, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨δ, h3, h2⟩

end Schwarzschild
end Lorentz
