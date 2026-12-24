import Lorentz.FlrwHyperbolicDistance.Angle

/-!
# Curves of the slices between two different angles become long, `K = -1` (Sbierski 2312.07443, Proposition 3.13)

Programme target T-loc-flrw-hyperbolic-distance (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, `:932–1035` of
`references/sbierski/text/sbierski2023c.txt`, a text extraction.

* `lt_norm_of_notMem_Jminus`: off `J⁻(q)`, `sinh r > cosh(∫_t^{t_q} dt'/a) / (4 cosh d(p, q))` around any centre `p`.
* `exists_radius`: hence `a(t) sinh r → ∞` off `J⁻(q)`, uniformly on the slices ((3.16)).
* **`flrwHyp_length_gt`**: the proposition as a lower bound for each curve. **`flrwHyp_length_integral_gt`**: the same with `∫₀¹ √g(ċ, ċ)`, for two time-like curves, centre `0`.
* **`sbierski_prop_3_13`**: the proposition as printed, for the distance in `Σ_t ∖ J⁻(q)`.
* `noParticleHorizons_of_growth`: `a → 0` and `a(t) exp ∫_t^1 dt'/a → ∞` give « no particle horizons ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-- Off the past of `q`, and before `q`: `cosh ∫_t^{t_q} dt'/a < cosh d(x, x_q)`. -/
theorem lt_hypCosh_of_notMem_Jminus {q x : posLine × V} (hx : x ∉ (flrwHyp V ha ha0).causality.Jminus ⊤ {q}) (hxq : x.1.1 ≤ q.1.1) :
    Real.cosh (flrwConformalTime a x.1 q.1) < hypCosh x.2 q.2 := by
  by_contra h
  exact hx (Causal.Precausality.mem_Jminus_singleton.2 ((flrw_hyp_le_iff ordConnected_posLine x q).2 ⟨hxq, not_lt.1 h⟩))

/-- **Off the past of `q` the distance `r` to any centre `p` is large**: `sinh r > cosh(∫_t^{t_q} dt'/a) / (4 cosh d(p, x_q))`, once the right side is at least `1`. The print takes a point `(t_p, p) ∈ J⁻(q)` instead (`:960–961`). -/
theorem lt_norm_of_notMem_Jminus (p : V) {q x : posLine × V} (hx : x ∉ (flrwHyp V ha ha0).causality.Jminus ⊤ {q}) (hxq : x.1.1 ≤ q.1.1)
    (h1 : 1 ≤ Real.cosh (flrwConformalTime a x.1 q.1) / (4 * hypCosh p q.2)) : Real.cosh (flrwConformalTime a x.1 q.1) / (4 * hypCosh p q.2) < ‖hypTrans (-p) x.2‖ := by
  set R := Real.cosh (flrwConformalTime a x.1 q.1) / (4 * hypCosh p q.2) with hR
  have hC : 0 < hypCosh p q.2 := zero_lt_one.trans_le (one_le_hypCosh _ _)
  have h2 := (lt_hypCosh_of_notMem_Jminus hx hxq).trans_le (hypCosh_le p x.2 q.2)
  have h3 : Real.cosh (flrwConformalTime a x.1 q.1) = R * (4 * hypCosh p q.2) := by rw [hR]; field_simp
  rw [h3, hypCosh_eq_hypW p x.2] at h2
  have h4 : 2 * R < hypW (hypTrans (-p) x.2) := by nlinarith
  have h5 := hypW_sq (hypTrans (-p) x.2)
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith

/-- Without particle horizons `∫_t^s dt'/a → ∞` for `t → 0`. -/
theorem tendsto_conformalTime (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hH : HasNoHorizon posLine a) {s : ℝ} (hs : 0 < s) : Tendsto (fun t ↦ flrwConformalTime a t s) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun L ↦ ?_
  obtain ⟨t, ht, hts, hL⟩ := hH s hs L
  filter_upwards [Ioo_mem_nhdsGT (show 0 < t from ht)] with u hu
  have h1 := flrwConformalTime_sub ordConnected_posLine ha ha0 (t₀ := u) hu.1 (s := t) ht (t := s) hs
  have h2 := flrwConformalTime_pos ordConnected_posLine ha ha0 (s := u) hu.1 (t := t) ht hu.2
  linarith

/-- **(3.16)** (`:985–1016`): off `J⁻(q)`, `a(t) sinh r` is as large as one wants on the early slices, `r` the distance to `p`. -/
theorem exists_radius (hH : NoParticleHorizons a) (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) (p : V) (q : posLine × V) (L : ℝ) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∃ R > 0, L < a t * R ∧ ∀ x : posLine × V, x.1.1 = t → x ∉ (flrwHyp V ha ha0).causality.Jminus ⊤ {q} → R < ‖hypTrans (-p) x.2‖ := by
  have hC : 0 < hypCosh p q.2 := zero_lt_one.trans_le (one_le_hypCosh _ _)
  have h1 := tendsto_conformalTime ha ha0 ((hasNoHorizon_iff ha ha0).2 hH) q.1.2
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.log (8 * hypCosh p q.2) < flrwConformalTime a t q.1 := h1.eventually_gt_atTop _
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 8 * hypCosh p q.2 * |L| / Real.exp (flrwConformalTime a 1 q.1) < a t * Real.exp (flrwConformalTime a t 1) := hgrow.eventually_gt_atTop _
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 q.1.1 := Ioo_mem_nhdsGT q.1.2
  obtain ⟨t₀, ht₀, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h2.and (h3.and h4))
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  obtain ⟨k2, k3, k4⟩ := H ht
  have hat := ha0 t k4.1
  have hexp : Real.exp (flrwConformalTime a t q.1) / 2 < Real.cosh (flrwConformalTime a t q.1) := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-flrwConformalTime a t q.1)]
  have hbig : 8 * hypCosh p q.2 < Real.exp (flrwConformalTime a t q.1) := (Real.log_lt_iff_lt_exp (by positivity)).1 k2
  refine ⟨Real.cosh (flrwConformalTime a t q.1) / (4 * hypCosh p q.2), by have := Real.cosh_pos (flrwConformalTime a t q.1); positivity, ?_, fun x hx hxq ↦ ?_⟩
  · have hsplit : flrwConformalTime a t 1 + flrwConformalTime a 1 q.1 = flrwConformalTime a t q.1 := by
      have := flrwConformalTime_sub ordConnected_posLine ha ha0 (t₀ := t) k4.1 (s := 1) one_mem_posLine (t := q.1) q.1.2
      linarith
    rw [div_lt_iff₀ (Real.exp_pos _), mul_assoc (a t), ← Real.exp_add, hsplit] at k3
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have h5 := mul_lt_mul_of_pos_left hexp hat
    nlinarith [le_abs_self L]
  · subst hx
    refine lt_norm_of_notMem_Jminus p hxq k4.2.le ?_
    rw [le_div_iff₀ (by positivity)]; linarith

/-- **Proposition 3.13 as a lower bound for each curve**, around any centre `p`. `γ₁`, `γ₂` are two curves over `]0, 1]` whose angles `ω` around `p` have limits `ω₁ ≠ ω₂` at `0`, and whose points with a small `t` have a small
parameter (`hm`: so it is for the time-like curves, and for a parametrisation by `t`). `q` is any point. Then for every `K`, for all small `t`, every piecewise smooth curve of `{t} × ℍ ∖ J⁻(q)` from a point of `γ₁` to a point of
`γ₂` has length more than `K`. -/
theorem flrwHyp_length_gt [FiniteDimensional ℝ V] (hH : NoParticleHorizons a) (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) (p : V) {γ₁ γ₂ : ℝ → posLine × V}
    (hm₁ : ∀ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ₁ s).1.1 < t₀ → s < s₀) (hm₂ : ∀ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ₂ s).1.1 < t₀ → s < s₀)
    {ω₁ ω₂ : V} (h₁ : Tendsto (fun s ↦ hypDir p (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁)) (h₂ : Tendsto (fun s ↦ hypDir p (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂)) (hω : ω₁ ≠ ω₂) (q : posLine × V) (K : ℝ) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ c : ℝ → posLine × V, IsPiecewiseContMDiff (ℝ × V) ∞ (Icc 0 1) c →
      (∀ v ∈ Icc (0 : ℝ) 1, (c v).1.1 = t ∧ c v ∉ (flrwHyp V ha ha0).causality.Jminus ⊤ {q}) → c 0 ∈ γ₁ '' Ioc 0 1 → c 1 ∈ γ₂ '' Ioc 0 1 →
        ENNReal.ofReal K < arcLength (flrwMetric posLine (hypMetric V) ha ha0).spaceSpeed c 0 1 := by
  have he : 0 < ‖ω₁ - ω₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hω)
  set e := ‖ω₁ - ω₂‖
  -- (3.17)
  have near : ∀ {γ : ℝ → posLine × V} {w : V}, (∀ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ s).1.1 < t₀ → s < s₀) → Tendsto (fun s ↦ hypDir p (γ s).2) (𝓝[>] 0) (𝓝 w) →
      ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ s).1.1 < t₀ → ‖hypDir p (γ s).2 - w‖ < e / 4 := fun {γ w} hm h ↦ by
    obtain ⟨s₀, hs₀, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (_root_.Metric.ball_mem_nhds w (show 0 < e / 4 by positivity)))
    have hs₀ : 0 < s₀ := hs₀
    obtain ⟨t₀, ht₀, H'⟩ := hm (min s₀ 1) ⟨lt_min hs₀ one_pos, min_le_right _ _⟩
    exact ⟨t₀, ht₀, fun s hs hst ↦ by simpa [dist_eq_norm] using H ⟨hs.1, (H' s hs hst).trans_le (min_le_left _ _)⟩⟩
  obtain ⟨t₁, ht₁, H₁⟩ := near hm₁ h₁
  obtain ⟨t₂, ht₂, H₂⟩ := near hm₂ h₂
  obtain ⟨t₃, ht₃, H₃⟩ := exists_radius (ha := ha) (ha0 := ha0) hH hgrow p q (2 * (|K| + 1) / e)
  refine ⟨min (min t₁ t₂) t₃, lt_min (lt_min ht₁ ht₂) ht₃, fun t ht c hc hct hc0 hc1 ↦ ?_⟩
  obtain ⟨R, hR, hLR, hRx⟩ := H₃ t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  obtain ⟨s, hs, hsc⟩ := hc0
  obtain ⟨s', hs', hsc'⟩ := hc1
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have k1 := H₁ s hs (by rw [hsc, (hct 0 i0).1]; exact ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have k2 := H₂ s' hs' (by rw [hsc', (hct 1 i1).1]; exact ht.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hsc] at k1; rw [hsc'] at k2
  have k3 : e / 2 < ‖hypDir p (c 1).2 - hypDir p (c 0).2‖ := by
    have h5 : e ≤ ‖hypDir p (c 0).2 - ω₁‖ + ‖hypDir p (c 1).2 - hypDir p (c 0).2‖ + ‖hypDir p (c 1).2 - ω₂‖ := by
      have e1 : ω₁ - ω₂ = (hypDir p (c 1).2 - ω₂) - (hypDir p (c 1).2 - hypDir p (c 0).2) - (hypDir p (c 0).2 - ω₁) := by abel
      calc e = ‖(hypDir p (c 1).2 - ω₂) - (hypDir p (c 1).2 - hypDir p (c 0).2) - (hypDir p (c 0).2 - ω₁)‖ := by rw [← e1]
        _ ≤ ‖hypDir p (c 1).2 - ω₂‖ + ‖hypDir p (c 1).2 - hypDir p (c 0).2‖ + ‖hypDir p (c 0).2 - ω₁‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ = _ := by ring
    linarith
  refine lt_of_lt_of_le ?_ (ofReal_mul_enorm_hypDir_le_arcLength p hR hc (fun v hv ↦ (hct v hv).1) fun v hv ↦ hRx _ (hct v hv).1 (hct v hv).2)
  have h6 : 0 < a t * R := (div_pos (by positivity) he).trans hLR
  have h7 : |K| + 1 < a t * R * ‖hypDir p (c 1).2 - hypDir p (c 0).2‖ := by
    rw [div_lt_iff₀ he] at hLR
    have := mul_lt_mul_of_pos_left k3 h6
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [abs_nonneg K])).2 (by linarith [le_abs_self K])

/-- Along a future time-like curve over `]0, 1]` a small `t` means a small parameter. -/
theorem exists_small_param {γ : ℝ → posLine × V} (hγ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ) : ∀ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ s).1.1 < t₀ → s < s₀ :=
  fun s₀ hs₀ ↦ ⟨(γ s₀).1.1, (γ s₀).1.2, fun s hs hst ↦ by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h1 | h1
    · rw [h1] at hst; exact lt_irrefl _ hst
    · exact lt_asymm hst (flrwTime_lt_of_lt (hγ.lt_of_lt (by simp) (W := ⊤) (fun _ _ ↦ trivial) hs₀ hs h1))⟩

/-- **Proposition 3.13 in the form of the proof of Theorem 1.6**: two future time-like curves over `]0, 1]`, whose directions `x/|x|` in the hyperboloid chart (the angles around `0`) have limits `ω₁ ≠ ω₂` at `0`; any point `q`.
For every `K` and all small `t`, a smooth curve `c` of `{T = t} ∖ J⁻(q)`, `T` the time, from the first curve to the second has `∫₀¹ √g(ċ, ċ) > K`. That the two curves have no past end point is not needed; without it they may have no
point with `T = t`, and the statement is empty. -/
theorem flrwHyp_length_integral_gt [FiniteDimensional ℝ V] (hH : NoParticleHorizons a) (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) {γ₁ γ₂ : ℝ → posLine × V}
    (hγ₁ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₁) (hγ₂ : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) γ₂)
    {ω₁ ω₂ : V} (h₁ : Tendsto (fun s ↦ ‖(γ₁ s).2‖⁻¹ • (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁)) (h₂ : Tendsto (fun s ↦ ‖(γ₂ s).2‖⁻¹ • (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂)) (hω : ω₁ ≠ ω₂) (q : posLine × V) (K : ℝ) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ c : ℝ → posLine × V, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × V) ∞ c (Icc 0 1) →
      (∀ v ∈ Icc (0 : ℝ) 1, (c v).1.1 = t ∧ c v ∉ (flrwHyp V ha ha0).causality.Jminus ⊤ {q}) → c 0 ∈ γ₁ '' Ioc 0 1 → c 1 ∈ γ₂ '' Ioc 0 1 →
        K < ∫ v in (0 : ℝ)..1, √((flrwMetric posLine (hypMetric V) ha ha0).val (c v) (Metric.velocityOn (E := ℝ × V) c (Icc 0 1) v) (Metric.velocityOn (E := ℝ × V) c (Icc 0 1) v)) := by
  obtain ⟨t₀, ht₀, H⟩ := flrwHyp_length_gt (ha := ha) (ha0 := ha0) hH hgrow 0 (exists_small_param hγ₁) (exists_small_param hγ₂) (by simpa using h₁) (by simpa using h₂) hω q K
  refine ⟨t₀, ht₀, fun t ht c hc hct hc0 hc1 ↦ ?_⟩
  have hc' := isPiecewiseContMDiff_of_contMDiffOn (E := ℝ × V) ordConnected_Icc hc
  have h1 := H t ht c hc' hct hc0 hc1
  rw [Metric.arcLength_spaceSpeed_eq _ hc'] at h1
  exact not_le.1 fun h2 ↦ (ENNReal.ofReal_le_ofReal h2).not_gt h1

/-- **Sbierski 2312.07443, Proposition 3.13** (`:932–950`). `(M, g)` is the FLRW spacetime `]0, ∞[ × ℍ`, `-dt² + a(t)² g_ℍ`, without particle horizons and with `a(t) exp ∫_t^1 dt'/a → ∞` for `t → 0`; `γ₁`, `γ₂` are parametrised by `t`
over `]0, 1]`, their angles around a centre `p` have limits `ω₁ ≠ ω₂` for `t → 0`, and `q` is a point. Then `d_{Σ_t ∖ J⁻(q)}(γ₁(t), γ₂(t)) → ∞` for `t → 0`: the infimum of the lengths of the piecewise smooth curves of
`{t} × ℍ ∖ J⁻(q)` between the two, `∞` if there is none. The other printed hypotheses are not needed: `d ≥ 2`, `a → 0`, the curves time-like and past inextendible, `lim u > -∞`, and that they avoid `J⁻(q)`. -/
theorem sbierski_prop_3_13 [FiniteDimensional ℝ V] (hH : NoParticleHorizons a) (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) (p : V) {γ₁ γ₂ : ℝ → posLine × V}
    (ht₁ : ∀ t ∈ Ioc (0 : ℝ) 1, (γ₁ t).1.1 = t) (ht₂ : ∀ t ∈ Ioc (0 : ℝ) 1, (γ₂ t).1.1 = t)
    {ω₁ ω₂ : V} (h₁ : Tendsto (fun s ↦ hypDir p (γ₁ s).2) (𝓝[>] 0) (𝓝 ω₁)) (h₂ : Tendsto (fun s ↦ hypDir p (γ₂ s).2) (𝓝[>] 0) (𝓝 ω₂)) (hω : ω₁ ≠ ω₂) (q : posLine × V) :
    Tendsto (fun t ↦ pathEDist (E := ℝ × V) (flrwMetric posLine (hypMetric V) ha ha0).spaceSpeed ({x | x.1.1 = t} \ (flrwHyp V ha ha0).causality.Jminus ⊤ {q}) (γ₁ t) (γ₂ t)) (𝓝[>] 0) (𝓝 ⊤) := by
  have hm : ∀ {γ : ℝ → posLine × V}, (∀ t ∈ Ioc (0 : ℝ) 1, (γ t).1.1 = t) → ∀ s₀ ∈ Ioc (0 : ℝ) 1, ∃ t₀ > 0, ∀ s ∈ Ioc (0 : ℝ) 1, (γ s).1.1 < t₀ → s < s₀ :=
    fun h s₀ hs₀ ↦ ⟨s₀, hs₀.1, fun s hs hst ↦ by rwa [h s hs] at hst⟩
  refine ENNReal.tendsto_nhds_top fun n ↦ ?_
  obtain ⟨t₀, ht₀, H⟩ := flrwHyp_length_gt (ha := ha) (ha0 := ha0) hH hgrow p (hm ht₁) (hm ht₂) h₁ h₂ hω q (n + 1)
  filter_upwards [Ioo_mem_nhdsGT (lt_min ht₀ one_pos)] with t ht
  have ht' : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).le⟩
  refine lt_of_lt_of_le ?_ (le_pathEDist (K := ENNReal.ofReal (n + 1)) fun c hc ↦
    (H t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ c hc.piecewise (fun v hv ↦ hc.mapsTo hv) ⟨t, ht', hc.source.symm⟩ ⟨t, ht', hc.target.symm⟩).le)
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)

/-- **« Without particle horizons » follows from the two other hypotheses on `a`** of Theorem 1.6, `a → 0` and `a(t) exp ∫_t^1 dt'/a → ∞` (`:153–157`); only that `a` is bounded near `0` is used. So the words « without particle horizons »
could be left out of that theorem; they are not wrong. Without `a → 0` the implication fails: `a(t) = 1/t` has the growth and has particle horizons. -/
theorem noParticleHorizons_of_growth (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) (hz : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hgrow : Tendsto (fun t ↦ a t * Real.exp (flrwConformalTime a t 1)) (𝓝[>] 0) atTop) : NoParticleHorizons a := by
  refine (hasNoHorizon_iff ha ha0).1 fun s hs L ↦ ?_
  have hs : 0 < s := hs
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a t < 1 := hz.eventually (gt_mem_nhds one_pos)
  have h2 := hgrow.eventually_gt_atTop (Real.exp (L - flrwConformalTime a 1 s))
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and (Ioo_mem_nhdsGT hs))).exists
  refine ⟨t, h5.1, h5.2, ?_⟩
  have h6 : Real.exp (L - flrwConformalTime a 1 s) < Real.exp (flrwConformalTime a t 1) := h4.trans_le (mul_le_of_le_one_left (Real.exp_pos _).le h3.le)
  have h7 := flrwConformalTime_sub ordConnected_posLine ha ha0 (t₀ := t) h5.1 (s := 1) one_mem_posLine (t := s) hs
  linarith [Real.exp_lt_exp.1 h6]

end WarpedProduct

end Lorentz
