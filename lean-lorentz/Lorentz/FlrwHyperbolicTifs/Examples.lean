import Lorentz.FlrwHyperbolicTifs.Prop

/-!
# Curves of the two kinds of Proposition 3.8, and why the horizons matter

Programme target T-loc-flrw-hyperbolic-tifs (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.8,
quoted by the lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

* **First kind**, `restCurve_union`: the observer at rest `s ↦ (s, 0)`, for every `a` without particle horizons: its futures cover the spacetime.
* **Second kind**, `nullEndCurve_facts`, `nullEndCurve_union`, `a(t) = t`: `s ↦ (g, θ/g)`, `g = √(s² + 2s)`, `|θ| = 1`, which is `s ↦ (1 + s, θ)` in Minkowski space: timelike, no past end point, direction `θ`; its union is the
  part of the spacetime in `I⁺((1, θ))` and does not contain `(1, 0)`. `nullEndCurve_not_subset`: for `θ₁ ≠ θ₂` neither union is in the other, the situation of the proof of Theorem 1.6.
* **`restCurve_horizon`**, `restCurve_horizon_u`: for `a(t) = √t`, with particle horizons, the observer at rest is of neither kind: `u → -2` and `r = 0`.
* `isPiecewiseTimelike_posTime`, `not_isPastEnd_of_tendsto_zero`: how to give such a curve by its coordinates.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| the two alternatives of a) | ✓ both occur |
| no particle horizons | ✓ cannot be dropped |

## SCOPE (disclosed)

* The curves of the second kind are given for `a(t) = t` only, a scale factor for which the spacetime is extendible (`milne_isIsometricMap`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {a : ℝ → ℝ} {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

/-! ### Curves over `]0, 1]` given by their coordinates -/

/-- The time `G(s)`, where it is positive. -/
def posTime (G : ℝ → ℝ) (s : ℝ) : posLine := if h : 0 < G s then ⟨G s, h⟩ else ⟨1, one_mem_posLine⟩

theorem coe_posTime {G : ℝ → ℝ} {s : ℝ} (h : 0 < G s) : (posTime G s : ℝ) = G s := by rw [posTime, dif_pos h]

/-- `s ↦ (G(s), x(s))` is a future timelike curve over `]0, 1]` when `0 < G′` and `a(G)² h(x′, x′) < G′²`. -/
theorem isPiecewiseTimelike_posTime {G G' : ℝ → ℝ} {x x' : ℝ → V} (hG0 : ∀ s, 0 < s → 0 < G s) (hG : ∀ s, 0 < s → HasDerivAt G (G' s) s) (hGc : ContDiffOn ℝ ∞ G (Ioi 0))
    (hx : ∀ s, 0 < s → HasDerivAt x (x' s) s) (hxc : ContDiffOn ℝ ∞ x (Ioi 0)) (hpos : ∀ s, 0 < s → 0 < G' s) (hlt : ∀ s, 0 < s → a (G s) ^ 2 * hypForm (x s) (x' s) (x' s) < G' s ^ 2) :
    (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) fun s ↦ (posTime G s, x s) := by
  have key : ∀ b c : ℝ, 0 < b → b < c → (flrwHyp V ha ha0).IsTimelikeSegment ∞ (fun s ↦ (posTime G s, x s)) b c := fun b c hb hbc ↦ by
    have hs0 : ∀ s ∈ Icc b c, 0 < s := fun s hs ↦ hb.trans_le hs.1
    have hsub : Icc b c ⊆ Ioi 0 := hs0
    have hv : ∀ s ∈ Icc b c, (Metric.velocityOn (E := ℝ) (posTime G) (Icc b c) s : ℝ) = G' s := fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun u ↦ (posTime G u : ℝ)) (G' s) (Icc b c) s :=
        (hG s (hs0 s hs)).hasDerivWithinAt.congr (fun u hu ↦ coe_posTime (hG0 u (hs0 u hu))) (coe_posTime (hG0 s (hs0 s hs)))
      exact (Metric.velocityOn_opens (E := ℝ) (c := posTime G) (J := Icc b c) (t := s)).symm.trans ((velocityOn_eq_derivWithin _ _ _).trans (h1.derivWithin (uniqueDiffOn_Icc hbc s hs)))
    refine (isTimelikeSegment_hyp_iff (by simp) hbc).2 ⟨⟨?_, fun s hs ↦ ?_⟩, hxc.mono hsub, fun s hs ↦ ?_⟩
    · exact contMDiffOn_curve_opens_iff.1 (contMDiffOn_iff_contDiffOn.2 ((hGc.mono hsub).congr fun u hu ↦ coe_posTime (hG0 u (hs0 u hu))))
    · refine (iff_of_eq (congrArg (fun v : ℝ ↦ (lineTime.restrict posLine).IsFutureTimelike (x := posTime G s) v) (hv s hs))).2 ?_
      exact (lineTime_isFutureTimelike_iff (t := (posTime G s : ℝ))).2 (hpos s (hs0 s hs))
    · rw [(hx s (hs0 s hs)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hbc s hs), hv s hs, norm_hypRoot_sq]
      change a (posTime G s) ^ 2 * _ < -(-(G' s * G' s))
      rw [coe_posTime (hG0 s (hs0 s hs)), neg_neg, ← sq]
      exact hlt s (hs0 s hs)
  exact ⟨ordConnected_Ioc, fun t _ r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, key r t hr.1 hrt⟩, fun t ht r _ htr ↦ ⟨r, ⟨htr, le_rfl⟩, key t r ht.1 htr⟩⟩

omit [InnerProductSpace ℝ V] in
/-- A curve along which `t → 0` has no past end point. -/
theorem not_isPastEnd_of_tendsto_zero {γ : ℝ → posLine × V} (h : Tendsto (fun s ↦ ((γ s).1 : ℝ)) (𝓝[>] 0) (𝓝 0)) (x : posLine × V) : ¬ IsPastEnd (Ioc 0 1) γ x := fun hx ↦ by
  have h0 : (0 : ℝ) < x.1 := x.1.2
  have h1 : IsOpen {z : posLine × V | (x.1 : ℝ) / 2 < z.1} := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht, h2⟩ := hx _ (h1.mem_nhds (half_lt_self h0))
  obtain ⟨s, hs, hs'⟩ := ((h.eventually (gt_mem_nhds (half_pos h0))).and (Ioc_mem_nhdsGT ht.1)).exists
  exact lt_asymm hs (h2 s ⟨hs'.1, hs'.2.trans ht.2⟩ hs'.2)

/-! ### The observer at rest -/

/-- The observer at rest at `0`, `s ↦ (s, 0)`. -/
def restCurve (s : ℝ) : posLine × V := (posTime id s, 0)

/-- It is timelike and has no past end point, for every scale factor. -/
theorem restCurve_facts : (flrwHyp V ha ha0).IsPiecewiseTimelike ∞ (Ioc 0 1) restCurve ∧ ∀ x, ¬ IsPastEnd (Ioc 0 1) (restCurve (V := V)) x := by
  refine ⟨isPiecewiseTimelike_posTime (G := id) (G' := fun _ ↦ 1) (x := fun _ ↦ 0) (x' := fun _ ↦ 0) (fun _ h ↦ h) (fun s _ ↦ hasDerivAt_id s) contDiffOn_id (fun s _ ↦ hasDerivAt_const s _)
    contDiffOn_const (fun _ _ ↦ one_pos) fun _ _ ↦ by simp, not_isPastEnd_of_tendsto_zero ?_⟩
  refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using (coe_posTime (G := id) hs).symm

/-- **A curve of the first kind**, for every `a` without particle horizons: the futures of the observer at rest cover the spacetime. -/
theorem restCurve_union [FiniteDimensional ℝ V] (hH : NoParticleHorizons a) : ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V ha ha0).causality.Iplus ⊤ {restCurve t} = univ := by
  obtain ⟨h1, h2⟩ := restCurve_facts (V := V) (ha := ha) (ha0 := ha0)
  rcases flrwHyp_tif_dichotomy hH h1 h2 with h | ⟨ω₀, hn, h⟩
  · exact h
  · have h3 : (fun s ↦ ‖(restCurve (V := V) s).2‖⁻¹ • (restCurve (V := V) s).2) = fun _ ↦ 0 := funext fun s ↦ smul_zero _
    rw [h3] at h
    rw [← tendsto_nhds_unique tendsto_const_nhds h, norm_zero] at hn
    exact absurd hn zero_ne_one

/-! ### Curves of the second kind, `a(t) = t` -/

/-- The curve `s ↦ (g, θ/g)`, `g = √(s² + 2s)`; in Minkowski space, `s ↦ (1 + s, θ)`. -/
def nullEndCurve (θ : V) (s : ℝ) : posLine × V := (posTime (fun s ↦ √(s ^ 2 + 2 * s)) s, (√(s ^ 2 + 2 * s))⁻¹ • θ)

theorem coneMap_nullEndCurve {θ : V} (hθ : ‖θ‖ = 1) {s : ℝ} (hs : 0 < s) : coneMap id 1 (nullEndCurve θ s) = (1 + s, θ) := by
  have h0 : 0 < s ^ 2 + 2 * s := by positivity
  have hg : 0 < √(s ^ 2 + 2 * s) := Real.sqrt_pos.2 h0
  have hg2 : √(s ^ 2 + 2 * s) ^ 2 = s ^ 2 + 2 * s := Real.sq_sqrt h0.le
  rw [coneMap_id, nullEndCurve, coe_posTime (G := fun s ↦ √(s ^ 2 + 2 * s)) hg]
  have hW : hypW ((√(s ^ 2 + 2 * s))⁻¹ • θ) = (1 + s) / √(s ^ 2 + 2 * s) := by
    rw [hypW, norm_smul, hθ, mul_one, Real.norm_eq_abs, sq_abs, show 1 + (√(s ^ 2 + 2 * s))⁻¹ ^ 2 = ((1 + s) / √(s ^ 2 + 2 * s)) ^ 2 by
      rw [div_pow, inv_pow, hg2]; field_simp; ring, Real.sqrt_sq (by positivity)]
  refine Prod.ext ?_ ?_
  · change √(s ^ 2 + 2 * s) * hypW ((√(s ^ 2 + 2 * s))⁻¹ • θ) = 1 + s
    rw [hW]; field_simp
  · change √(s ^ 2 + 2 * s) • ((√(s ^ 2 + 2 * s))⁻¹ • θ) = θ
    rw [smul_inv_smul₀ hg.ne']

/-- **It is timelike, without a past end point, and its direction is `θ`.** -/
theorem nullEndCurve_facts {θ : V} (hθ : ‖θ‖ = 1) :
    (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).IsPiecewiseTimelike ∞ (Ioc 0 1) (nullEndCurve θ) ∧ (∀ x, ¬ IsPastEnd (Ioc 0 1) (nullEndCurve θ) x) ∧
      Tendsto (fun s ↦ ‖(nullEndCurve θ s).2‖⁻¹ • (nullEndCurve θ s).2) (𝓝[>] 0) (𝓝 θ) := by
  have h0 : ∀ s : ℝ, 0 < s → 0 < s ^ 2 + 2 * s := fun s hs ↦ by positivity
  have hg : ∀ s : ℝ, 0 < s → 0 < √(s ^ 2 + 2 * s) := fun s hs ↦ Real.sqrt_pos.2 (h0 s hs)
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (fun s ↦ √(s ^ 2 + 2 * s)) ((s + 1) / √(s ^ 2 + 2 * s)) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 2 * s) (2 * s + 2) s := ((hasDerivAt_pow 2 s).add ((hasDerivAt_id s).const_mul 2)).congr_deriv (by simp)
    refine (h1.sqrt (h0 s hs).ne').congr_deriv ?_
    have := (hg s hs).ne'
    field_simp
  have hc : ContDiffOn ℝ ∞ (fun s : ℝ ↦ √(s ^ 2 + 2 * s)) (Ioi 0) := ContDiffOn.sqrt (by fun_prop) fun s hs ↦ (h0 s hs).ne'
  refine ⟨?_, not_isPastEnd_of_tendsto_zero ?_, ?_⟩
  · refine isPiecewiseTimelike_posTime (G' := fun s ↦ (s + 1) / √(s ^ 2 + 2 * s)) (x' := fun s ↦ (-((s + 1) / √(s ^ 2 + 2 * s)) / √(s ^ 2 + 2 * s) ^ 2) • θ) hg hd hc
      (fun s hs ↦ ((hd s hs).fun_inv (hg s hs).ne').smul_const θ) ((hc.inv fun s hs ↦ (hg s hs).ne').smul contDiffOn_const) (fun s hs ↦ div_pos (by linarith) (hg s hs)) fun s hs ↦ ?_
    have h1 := hg s hs
    set g := √(s ^ 2 + 2 * s)
    set G' := (s + 1) / g with hG'
    have h2 : 0 < G' := div_pos (by linarith) h1
    rw [hypForm_apply]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, norm_smul, hθ, Real.norm_eq_abs, mul_one, one_pow, sq_abs]
    have h3 : g ^ 2 * (-G' / g ^ 2 * (-G' / g ^ 2) - g⁻¹ * (-G' / g ^ 2) * (g⁻¹ * (-G' / g ^ 2)) / (1 + g⁻¹ ^ 2)) = G' ^ 2 / (g ^ 2 + 1) := by
      field_simp
      ring
    refine lt_of_eq_of_lt ?_ ((div_lt_self (pow_pos h2 2) (by nlinarith [pow_pos h1 2] : 1 < g ^ 2 + 1)))
    rw [← h3]; simp only [id]; ring
  · have h1 : Continuous fun s : ℝ ↦ √(s ^ 2 + 2 * s) := by fun_prop
    have h2 := h1.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Real.sqrt_zero] at h2
    refine (h2.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (coe_posTime (G := fun s ↦ √(s ^ 2 + 2 * s)) (hg s hs)).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h1 := hg s hs
    change θ = ‖(√(s ^ 2 + 2 * s))⁻¹ • θ‖⁻¹ • ((√(s ^ 2 + 2 * s))⁻¹ • θ)
    rw [norm_smul, hθ, mul_one, norm_inv, Real.norm_of_nonneg h1.le, inv_inv, smul_inv_smul₀ h1.ne']

/-- **A curve of the second kind**: the futures of its points are those `(t, x)` with `t (√(1 + |x|²), x) ∈ I⁺((1, θ))`; the point `(1, 0)` is not among them. -/
theorem nullEndCurve_union [FiniteDimensional ℝ V] {θ : V} (hθ : ‖θ‖ = 1) :
    ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.Iplus ⊤ {nullEndCurve θ t} = {y | ‖(y.1 : ℝ) • y.2 - θ‖ < y.1 * hypW y.2 - 1} ∧
      ((⟨1, one_mem_posLine⟩, 0) : posLine × V) ∉ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.Iplus ⊤ {nullEndCurve θ t} := by
  haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hk := (nullEndCurve_facts hθ).1
  obtain ⟨P, h⟩ := (isChronalPast_of_isPiecewiseTimelike (by simp) hk).exists_isConeLimit ordConnected_posLine one_mem_posLine
  have hP : P = (1, θ) := by
    refine tendsto_nhds_unique h.tendsto (Tendsto.congr' (f₁ := fun s : ℝ ↦ ((1 + s, θ) : ℝ × V)) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with s hs using (coneMap_nullEndCurve hθ hs).symm
    · have h1 : Continuous fun s : ℝ ↦ ((1 + s, θ) : ℝ × V) := by fun_prop
      have h2 := h1.tendsto 0
      rw [add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  have e : ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.Iplus ⊤ {nullEndCurve θ t} = {y | ‖(y.1 : ℝ) • y.2 - θ‖ < y.1 * hypW y.2 - 1} := by
    ext y
    refine (h.mem_futureUnion_iff ordConnected_posLine one_mem_posLine).trans ?_
    rw [hP, coneMap_id]; rfl
  refine ⟨e, fun hy ↦ ?_⟩
  rw [e] at hy
  simp [hθ] at hy
  linarith

/-- **Two curves with different directions**: neither union is in the other. -/
theorem nullEndCurve_not_subset [FiniteDimensional ℝ V] {θ₁ θ₂ : V} (h₁ : ‖θ₁‖ = 1) (h₂ : ‖θ₂‖ = 1) (hne : θ₁ ≠ θ₂) :
    ¬ ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.Iplus ⊤ {nullEndCurve θ₁ t} ⊆
      ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht).causality.Iplus ⊤ {nullEndCurve θ₂ t} := fun hsub ↦ by
  have hH := (hasNoHorizon_iff continuousOn_id fun _ ht ↦ ht).2 noParticleHorizons_id
  have key : ∀ θ : V, ‖θ‖ = 1 → ∃ u, Tendsto (fun s ↦ flrwU id 1 0 (nullEndCurve θ s)) (𝓝[>] 0) (𝓝 u) := fun θ hθ ↦ by
    obtain ⟨k1, k2, -⟩ := nullEndCurve_facts hθ
    rcases prop_3_8_ab ordConnected_posLine one_mem_posLine hH 0 (isChronalPast_of_isPiecewiseTimelike (by simp) k1) k2 with h | ⟨u, -, -, h, -⟩
    · exact absurd (h.2.superset (mem_univ _)) (nullEndCurve_union hθ).2
    · exact ⟨u, h⟩
  obtain ⟨k1, k2, k3⟩ := nullEndCurve_facts h₁
  obtain ⟨l1, l2, l3⟩ := nullEndCurve_facts h₂
  obtain ⟨u₁, hu₁⟩ := key θ₁ h₁
  obtain ⟨u₂, hu₂⟩ := key θ₂ h₂
  simp only [← polarAngle_zero] at k3 l3
  exact hne ((prop_3_8_c ordConnected_posLine one_mem_posLine hH 0 (isChronalPast_of_isPiecewiseTimelike (by simp) k1) k2 (isChronalPast_of_isPiecewiseTimelike (by simp) l1) l2 hu₁ hu₂ k3 l3).1 hsub).1

/-! ### With particle horizons -/

theorem conformalTime_sqrt {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : flrwConformalTime (fun t ↦ √t) s t = 2 * √t - 2 * √s := by
  have hpos : ∀ u ∈ uIcc s t, 0 < u := fun u hu ↦ (lt_min hs ht).trans_le hu.1
  rw [flrwConformalTime, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ 2 * √u) (f' := fun u ↦ (√u)⁻¹)]
  · intro u hu
    have h1 := (Real.sqrt_pos.2 (hpos u hu)).ne'
    exact ((Real.hasDerivAt_sqrt (hpos u hu).ne').const_mul 2).congr_deriv (by field_simp)
  · exact ContinuousOn.intervalIntegrable (Real.continuous_sqrt.continuousOn.inv₀ fun u hu ↦ (Real.sqrt_pos.2 (hpos u hu)).ne')

/-- **Without « no particle horizons » the Proposition fails**: for `a(t) = √t`, smooth on `]0, ∞[`, with `a → 0`, and `d ≥ 1`, the observer at rest is a timelike curve without a past end point; its futures do not cover the
spacetime, and its direction has no unit limit. -/
theorem restCurve_horizon [Nontrivial V] :
    let hs : ContinuousOn (fun t : ℝ ↦ √t) posLine := Real.continuous_sqrt.continuousOn
    let hs0 : ∀ t ∈ posLine, 0 < √t := fun _ ht ↦ Real.sqrt_pos.2 ht
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ √t) (Ioi 0) ∧ Tendsto (fun t : ℝ ↦ √t) (𝓝[>] 0) (𝓝 0) ∧
      (flrwHyp V hs hs0).IsPiecewiseTimelike ∞ (Ioc 0 1) restCurve ∧ (∀ x, ¬ IsPastEnd (Ioc 0 1) (restCurve (V := V)) x) ∧
      ⋃ t ∈ Ioc (0 : ℝ) 1, (flrwHyp V hs hs0).causality.Iplus ⊤ {restCurve t} ≠ univ ∧
      ¬ ∃ ω₀ : V, ‖ω₀‖ = 1 ∧ Tendsto (fun s ↦ ‖(restCurve (V := V) s).2‖⁻¹ • (restCurve (V := V) s).2) (𝓝[>] 0) (𝓝 ω₀) := by
  intro hs hs0
  refine ⟨contDiffOn_id.sqrt fun s hs ↦ ne_of_gt hs, ?_, restCurve_facts.1, (restCurve_facts (ha := hs) (ha0 := hs0)).2, fun h ↦ ?_, ?_⟩
  · have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · obtain ⟨x, hx⟩ := exists_norm_eq V (Real.cosh_pos 2).le
    have h1 : ((⟨1, one_mem_posLine⟩, x) : posLine × V) ∈ futureUnion hs hs0 restCurve := h.superset (mem_univ _)
    obtain ⟨s, hs1, h2⟩ := mem_futureUnion.1 h1
    obtain ⟨-, h3⟩ := (flrw_hyp_lt_iff ordConnected_posLine _ _).1 h2
    rw [show (restCurve (V := V) s).2 = 0 from rfl, hypCosh_zero_left, show ((restCurve (V := V) s).1 : ℝ) = s from coe_posTime (G := id) hs1.1, conformalTime_sqrt hs1.1 one_pos, Real.sqrt_one] at h3
    have h4 : √s ≤ 1 := Real.sqrt_le_one.2 hs1.2
    have h5 : Real.cosh (2 * 1 - 2 * √s) ≤ Real.cosh 2 := Real.cosh_le_cosh.2 (by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by norm_num)]; linarith [Real.sqrt_nonneg s])
    linarith [norm_lt_hypW x]
  · rintro ⟨ω₀, hn, h⟩
    have h3 : (fun s ↦ ‖(restCurve (V := V) s).2‖⁻¹ • (restCurve (V := V) s).2) = fun _ ↦ 0 := funext fun s ↦ smul_zero _
    rw [h3] at h
    rw [← tendsto_nhds_unique tendsto_const_nhds h, norm_zero] at hn
    exact zero_ne_one hn

/-- **There `a` has particle horizons, and `u` has a finite limit though `r = 0`**: neither i) nor ii) of a) holds, around the centre `0`. -/
theorem restCurve_horizon_u : (¬ NoParticleHorizons fun t : ℝ ↦ √t) ∧ Tendsto (fun s ↦ flrwU (fun t ↦ √t) 1 0 (restCurve (V := V) s)) (𝓝[>] 0) (𝓝 (-2)) ∧
    ∀ s, polarRadius 0 (restCurve (V := V) s).2 = 0 := by
  have h0 : ∀ s, polarRadius 0 (restCurve (V := V) s).2 = 0 := fun s ↦ by simp [polarRadius, restCurve]
  refine ⟨fun hH ↦ ?_, ?_, h0⟩
  · have h1 := restCurve_horizon (V := ℝ)
    exact h1.2.2.2.2.1 (restCurve_union hH)
  · have h1 : Tendsto (fun s : ℝ ↦ 2 * √s - 2) (𝓝[>] 0) (𝓝 (-2)) := by
      have h2 := (by fun_prop : Continuous fun s : ℝ ↦ 2 * √s - 2).tendsto 0
      simp only [Real.sqrt_zero, mul_zero, zero_sub] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [flrwU, h0, zero_add, show ((restCurve (V := V) s).1 : ℝ) = s from coe_posTime (G := id) hs, conformalTime_sqrt one_pos hs, Real.sqrt_one, mul_one]

end WarpedProduct

end Lorentz
