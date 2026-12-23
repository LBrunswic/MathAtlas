import Lorentz.SchwarzschildDivergence.Stretch

/-!
# The two cases of the proof that the distance diverges in the Schwarzschild exterior

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No label is marked here: Cases 1 and 2 of the proof of `schwprop:LengthToInfty`
(Sbierski, arXiv 1507.00601, Proposition 4.14, `InexSchwarzschild2.tex:1009–1074`), over any interval `I` and from any point of the curve.

* **`exists_lt_lorentzDist_of_radius_atTop`**, Case 1: if `r → ∞` at the end of the future timelike curve `γ`, then `d(γ(s₀), γ(s)) → ∞` for every `s₀`. The coordinate `v^*` is not in the
  hypotheses: `r → ∞` gives `t → ∞`, since `|r^*(y) - r^*(x)| < t(y) - t(x)` for `x ≪ y`, and so `v^* → ∞`.
* **`exists_lt_lorentzDist_of_radius_lt`**, the estimate of Case 2 for points, with no curve `γ`: given `x`, `R > r₊` and `C`, there is `V` such that `d(x, y) > C` for **every** point `y` of
  radius `< R` with `v^*(y) ≥ V`. The way from `x` to `y` is `σ₁ * σ₂ * σ₃` of `:1073`.
* `exists_lt_lorentzDist_of_radius_frequently_lt`, Case 2: `r(γ(s)) < R` for some `s` arbitrarily near the end, and `v^*` is not bounded along `γ`.

`TimeOrientation.lorentzDist_mono_right` (`d(p, q) ≤ d(p, r)` for `q ≪ r`, `Lorentz.TimelikeDiameter.Distance`) leads from the points `s_n` of `:1055` to all later `s`, a step that the paper leaves to the reader.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `γ : [0, ∞) → M_ext` future-directed timelike, piecewise smooth | ⚠ weakened: over an interval `I`, piecewise of class C^n, `n ≠ 0` |
| `v^* → ∞` | Case 1: not asked, it follows from `r → ∞`. Case 2: ⚠ weakened to « not bounded », the same for an increasing function |

## SCOPE (disclosed)

* « At the end of `γ` » is written with quantifiers over `I`: `∃ s ∈ I, ∀ s' ∈ I, s ≤ s' → …`.
* The distance is that of `M_ext`, not that of the open part `M_{ext,R}` of `:1012`, which is at most as large.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {n : ℕ∞ω} {c : ℝ} {I : Set ℝ} {γ : ℝ → Exterior d m}

/-! ### Curves of fixed angle -/

/-- A future timelike curve `(α(s), ρ(s), θ)` of fixed angle, by its derivatives: `α' > 0` and `D⁻¹ ρ'² < D α'²`. -/
theorem ext_isFutureDirectedCurve_of_hasDerivAt (hn : n ≠ 0) (hI : I.OrdConnected) (hI' : I.Nontrivial) (θ : Sph d) {α ρ α' ρ' : ℝ → ℝ} (hρ0 : ∀ s, rPlus d m < ρ s)
    (h1 : ContDiffOn ℝ n α I) (h2 : ContDiffOn ℝ n ρ I) (hα : ∀ s ∈ I, HasDerivAt α (α' s) s) (hρ : ∀ s ∈ I, HasDerivAt ρ (ρ' s) s) (h0 : ∀ s ∈ I, 0 < α' s)
    (h : ∀ s ∈ I, (D d m (ρ s))⁻¹ * ρ' s ^ 2 < D d m (ρ s) * α' s ^ 2) :
    (extTime d m).IsFutureDirectedCurve n I fun s ↦ ((⟨(α s, ρ s), hρ0 s⟩, θ) : Exterior d m) := by
  refine (ext_isFutureDirectedCurve_slice_iff θ hn).2 ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨hI', TimeOrientation.isPiecewiseTimelike_of_segments hI fun a ha b hb hab ↦ ?_⟩)
  have hs : Icc a b ⊆ I := hI.out ha hb
  refine ⟨contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 ((h1.mono hs).prodMk (h2.mono hs))), fun s hs' ↦ ?_⟩
  have h3 : (Metric.velocityOn (E := ℝ × ℝ) (fun s ↦ (⟨(α s, ρ s), hρ0 s⟩ : extPlane d m)) (Icc a b) s : ℝ × ℝ) = (α' s, ρ' s) :=
    ((Metric.velocityOn_opens (E := ℝ × ℝ) (c := fun s ↦ (⟨(α s, ρ s), hρ0 s⟩ : extPlane d m)) (J := Icc a b) (t := s)).symm.trans
      (velocityOn_eq_derivWithin (fun s ↦ (α s, ρ s)) (Icc a b) s)).trans
        (((hα s (hs hs')).prodMk (hρ s (hs hs'))).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab s hs'))
  exact (iff_of_eq (congrArg (fun v : ℝ × ℝ ↦ (extPlaneTime d m).IsFutureTimelike (x := ⟨(α s, ρ s), hρ0 s⟩) v) h3)).2
    (extPlaneTime_isFutureTimelike_iff.2 ⟨h0 s (hs hs'), h s (hs hs')⟩)

/-- The observer at rest is a future-directed timelike curve. -/
theorem ext_rest_isFutureDirectedCurve (hn : n ≠ 0) (hI : I.OrdConnected) (hI' : I.Nontrivial) (θ : Sph d) {r : ℝ} (hr : rPlus d m < r) :
    (extTime d m).IsFutureDirectedCurve n I fun s ↦ ((⟨(s, r), hr⟩, θ) : Exterior d m) :=
  ext_isFutureDirectedCurve_of_hasDerivAt hn hI hI' θ (fun _ ↦ hr) contDiffOn_id contDiffOn_const (fun s _ ↦ hasDerivAt_id s) (fun s _ ↦ hasDerivAt_const s r)
    (fun _ _ ↦ one_pos) fun s _ ↦ by simpa using D_pos hr

/-- `d((t₀, r, θ), (t₁, r, θ)) ≥ √D(r) (t₁ - t₀)`. -/
theorem ext_rest_le_lorentzDist (hn : n ≠ 0) (θ : Sph d) {r t₀ t₁ : ℝ} (hr : rPlus d m < r) (h : t₀ < t₁) :
    ENNReal.ofReal (√(D d m r) * (t₁ - t₀)) ≤ (extTime d m).lorentzDist n (⟨(t₀, r), hr⟩, θ) (⟨(t₁, r), hr⟩, θ) := by
  have h1 := TimeOrientation.ofReal_lorentzLength_le hn h (ext_rest_isFutureDirectedCurve hn ordConnected_Icc ⟨t₀, left_mem_Icc.2 h.le, t₁, right_mem_Icc.2 h.le, h.ne⟩ θ hr)
  rwa [ext_rest_lorentzLength hr θ h.le] at h1

/-! ### Case 2 -/

/-- **Case 2, for points** (`:1055–1073`). Given `x ∈ M_ext`, `R > r₊` and `C` there is `V` such that `d(x, y) > C` for every `y ∈ M_ext` with `r(y) < R` and `v^*(y) ≥ V`. The way: from `x` to
the angle of `y` at the radius `r(x)` ((Sphere)), at rest there, then to the radius of `y` at fixed angle ((RadialGeod)). -/
theorem exists_lt_lorentzDist_of_radius_lt (hn : n ≠ 0) (hc : 0 ≤ c) (x : Exterior d m) {R : ℝ} (hR : rPlus d m < R) (C : ℝ) :
    ∃ V : ℝ, ∀ y : Exterior d m, y.1.1.2 < R → V ≤ vStar d m c y.1.1 → ENNReal.ofReal C < (extTime d m).lorentzDist n x y := by
  obtain ⟨⟨⟨t₀, r₀⟩, hr₀⟩, θ₀⟩ := x
  obtain ⟨T, hT, h1⟩ := ext_exists_lt_sphere hr₀
  obtain ⟨Δ, hΔ, h2⟩ := ext_exists_lt_radial (r₀ := r₀) hc hR
  have hD : 0 < √(D d m r₀) := Real.sqrt_pos.2 (D_pos hr₀)
  refine ⟨vStar d m c (t₀, r₀) + T + Δ + (|C| + 1) / √(D d m r₀), fun y hy hV ↦ ?_⟩
  -- the time at which the observer at rest leaves
  set t₁ := vStar d m c y.1.1 - Δ - rStar d m c r₀ with ht₁
  have h3 : (|C| + 1) / √(D d m r₀) ≤ t₁ - (t₀ + T) := by
    have : vStar d m c (t₀, r₀) = t₀ + rStar d m c r₀ := rfl
    rw [ht₁]; linarith
  have h4 : 0 < t₁ - (t₀ + T) := (div_pos (by positivity) hD).trans_le h3
  have a1 := h1 t₀ θ₀ y.2
  have a2 : (extTime d m).causality.lt ⊤ (⟨(t₁, r₀), hr₀⟩, y.2) (y.1, y.2) := h2 y.2 ⟨(t₁, r₀), hr₀⟩ y.1 rfl hy (by change _ = t₁ + rStar d m c r₀ + Δ; rw [ht₁]; ring)
  have a3 := ext_rest_le_lorentzDist hn y.2 hr₀ (sub_pos.1 h4)
  refine lt_of_lt_of_le ?_ (a3.trans ((TimeOrientation.lorentzDist_mono_left hn ((TimeOrientation.curveLt_iff hn).2 a1)).trans
    (TimeOrientation.lorentzDist_mono_right hn ((TimeOrientation.curveLt_iff hn).2 a2))))
  rw [div_le_iff₀ hD] at h3
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have := le_abs_self C
  linarith

/-- **Case 2** (`:1048–1074`): `γ` is a future timelike curve over the interval `I` along which `v^*` is not bounded; `r < R` at points of `γ` arbitrarily near its end. Then
`d(γ(s₀), γ(s)) → ∞` for every `s₀`. -/
theorem exists_lt_lorentzDist_of_radius_frequently_lt (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsPiecewiseTimelike n I γ)
    (hv : ∀ V : ℝ, ∃ s ∈ I, V < vStar d m c (γ s).1.1) {R : ℝ} (hR : ∀ s ∈ I, ∃ s' ∈ I, s ≤ s' ∧ (γ s').1.1.2 < R) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (C : ℝ) :
    ∃ s ∈ I, s₀ ≤ s ∧ ∀ s' ∈ I, s ≤ s' → ENNReal.ofReal C < (extTime d m).lorentzDist n (γ s₀) (γ s') := by
  have hlt : ∀ {s s'}, s ∈ I → s' ∈ I → s < s' → (extTime d m).causality.lt ⊤ (γ s) (γ s') := fun hs hs' h ↦ hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' h
  obtain ⟨V, hV⟩ := exists_lt_lorentzDist_of_radius_lt hn hc (γ s₀) (R := R) ((γ _).1.2.trans (hR s₀ hs₀).choose_spec.2.2) C
  obtain ⟨s₁, hs₁, h1⟩ := hv V
  have h2 : max s₀ s₁ ∈ I := by rcases max_choice s₀ s₁ with h | h <;> rw [h] <;> assumption
  obtain ⟨s, hs, h3, h4⟩ := hR _ h2
  have h5 : V ≤ vStar d m c (γ s).1.1 := by
    rcases ((le_max_right _ _).trans h3).eq_or_lt with h | h
    · exact h ▸ h1.le
    · exact h1.le.trans (ext_lt_of_lt hc (hlt hs₁ hs h)).2.1.le
  refine ⟨s, hs, (le_max_left _ _).trans h3, fun s' hs' h6 ↦ (hV _ h4 h5).trans_le ?_⟩
  rcases h6.eq_or_lt with rfl | h6
  · exact le_rfl
  · exact TimeOrientation.lorentzDist_mono_right hn ((TimeOrientation.curveLt_iff hn).2 (hlt hs hs' h6))

/-! ### Case 1 -/

/-- `D(r) > 1/2` for `r` large (`:1012`). -/
theorem exists_half_lt_D : ∃ R > rPlus d m, ∀ r > R, 1 / 2 < D d m r := by
  have hm0 := hm.out
  refine ⟨max (rPlus d m + 1) (max 1 (4 * m)), (lt_add_one _).trans_le (le_max_left _ _), fun r hr ↦ ?_⟩
  have h1 : 1 < r := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hr
  have h2 : 4 * m < r := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hr
  have h3 : r ≤ r ^ (d - 2) := le_self_pow₀ h1.le sub_two_ne_zero
  have h4 : 2 * m / r ^ (d - 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  unfold D; linarith

/-- `L_g(σ) ≥ √(1/2) L_h(σ)` where `D(r) ≥ 1/2` (`:1018–1021`), for `h = h_ext = D⁻¹ g_ext`. -/
theorem sqrt_half_mul_le_lorentzLength (hn : n ≠ 0) {a b : ℝ} (hab : a ≤ b) {σ : ℝ → Exterior d m} (hσ : IsPiecewiseContMDiff (Model d) n (Icc a b) σ)
    (h : ∀ s ∈ Icc a b, 1 / 2 ≤ D d m (σ s).1.1.2) : √(1 / 2) * (optMetric d m).lorentzLength σ a b ≤ (extMetric d m).lorentzLength σ a b :=
  Metric.le_lorentzLength_conformal (Ω := fun x : Exterior d m ↦ D d m x.1.1.2) hn (fun x v w ↦ by
    have h1 : (optMetric d m).val x v w = (D d m x.1.1.2)⁻¹ * (extMetric d m).val x v w := optMetric_eq x v w
    rw [h1, mul_inv_cancel_left₀ (D_pos x.1.2).ne']) hab hσ (by norm_num) h

/-- **Case 1** (`:1009–1046`): `γ` is a future timelike curve over the interval `I`, and `r → ∞` at its end. Then `d(γ(s₀), γ(s)) → ∞` for every `s₀`. That `v^* → ∞` follows, and is not asked. -/
theorem exists_lt_lorentzDist_of_radius_atTop (hn : n ≠ 0) (hγ : (extTime d m).IsPiecewiseTimelike n I γ)
    (hr : ∀ R : ℝ, ∃ s ∈ I, ∀ s' ∈ I, s ≤ s' → R < (γ s').1.1.2) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (C : ℝ) :
    ∃ s ∈ I, s₀ ≤ s ∧ ∀ s' ∈ I, s ≤ s' → ENNReal.ofReal C < (extTime d m).lorentzDist n (γ s₀) (γ s') := by
  have hlt : ∀ {s s'}, s ∈ I → s' ∈ I → s < s' → (extTime d m).causality.lt ⊤ (γ s) (γ s') := fun hs hs' h ↦ hγ.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' h
  have hmax : ∀ {s s'}, s ∈ I → s' ∈ I → max s s' ∈ I := fun {s s'} hs hs' ↦ by rcases max_choice s s' with h | h <;> rw [h] <;> assumption
  -- after `s₁ > s₀` the curve is in `{D > 1/2}`
  obtain ⟨R, hR, hD⟩ := exists_half_lt_D (d := d) (m := m)
  obtain ⟨u, hu, h1⟩ := hr (max R (γ s₀).1.1.2)
  set s₁ := max s₀ u
  have hs₁ : s₁ ∈ I := hmax hs₀ hu
  have h2 : ∀ s ∈ I, s₁ ≤ s → R < (γ s).1.1.2 := fun s hs h ↦ (le_max_left _ _).trans_lt (h1 s hs ((le_max_right _ _).trans h))
  have h01 : s₀ < s₁ := (le_max_left s₀ u).lt_of_ne fun h ↦ by
    have := (le_max_right _ _).trans_lt (h1 s₁ hs₁ (le_max_right _ _))
    rw [show s₁ = s₀ from h.symm] at this
    exact lt_irrefl _ this
  obtain ⟨δ, hδ, h3⟩ := ext_exists_lt_sub (hlt hs₀ hs₁ h01)
  -- `t → ∞`
  obtain ⟨ρ, hρ⟩ := (((tendsto_rStar_atTop (d := d) (m := m) (c := 0) le_rfl).eventually_gt_atTop
    (rStar d m 0 (γ s₁).1.1.2 + C ^ 2 / δ)).and (eventually_gt_atTop (γ s₁).1.1.2)).exists_forall_of_atTop
  obtain ⟨u', hu', h4⟩ := hr ρ
  refine ⟨max s₁ u', hmax hs₁ hu', h01.le.trans (le_max_left _ _), fun s hs hss ↦ ?_⟩
  obtain ⟨h5, h6⟩ := hρ _ (h4 s hs ((le_max_right _ _).trans hss)).le
  have h1s : s₁ < s := ((le_max_left _ _).trans hss).lt_of_ne fun h ↦ by rw [h] at h6; exact lt_irrefl _ h6
  have h7 : C ^ 2 / δ < (γ s).1.1.1 - (γ s₁).1.1.1 := by
    have := (le_abs_self _).trans_lt (ext_abs_lt_of_lt (c := 0) le_rfl (hlt hs₁ hs h1s)); linarith
  -- the curve
  have hIcc : Icc s₁ s ⊆ I := hγ.1.out hs₁ hs
  obtain ⟨σ, hσ, hσ1, hσ2, hσr, hσL⟩ := exists_stretch hn h1s hδ (hγ.mono hIcc ordConnected_Icc)
  have h8 := sqrt_half_mul_le_lorentzLength hn h1s.le hσ.isPiecewiseContMDiff fun u hu ↦ by
    rw [(hσr u).1]; exact (hD _ (h2 u (hIcc hu) hu.1)).le
  have h9 : C < (extMetric d m).lorentzLength σ s₁ s := by
    refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left hσL (Real.sqrt_nonneg _)).trans h8)
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.lt_sqrt_of_sq_lt ?_
    rw [div_lt_iff₀ hδ] at h7
    linarith
  have h10 := TimeOrientation.ofReal_lorentzLength_le hn h1s ((TimeOrientation.isFutureDirectedCurve_iff hn).2 ⟨⟨s₁, left_mem_Icc.2 h1s.le, s, right_mem_Icc.2 h1s.le, h1s.ne⟩, hσ⟩)
  rw [hσ1, hσ2] at h10
  refine lt_of_lt_of_le ?_ (h10.trans (TimeOrientation.lorentzDist_mono_left hn ((TimeOrientation.curveLt_iff hn).2 h3)))
  exact (ENNReal.ofReal_lt_ofReal_iff (Metric.lorentzLength_pos hn h1s hσ)).2 h9

end Schwarzschild
end Lorentz
