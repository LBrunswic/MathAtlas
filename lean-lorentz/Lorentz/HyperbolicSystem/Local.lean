import Lorentz.HyperbolicSystem.Energy

/-!
# Uniqueness across a hypersurface for symmetric hyperbolic systems: the energy form

Programme target T-lor-hyperbolic-system-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis, namespace
`SymmetricHyperbolic`. The principal part `A^i ∂_i U` is given by its energy form `A : V → W →L[ℝ] W →L[ℝ] V`, as in
`HyperbolicSystem.Energy`; the usual coefficients are in `HyperbolicSystem.System`.

* `SymmHypAt A σ x₀`: near `x₀` the form is C¹ and symmetric, and `σ (A x₀ w w) ≥ c |w|²`: the covector `σ` is positive for `A` at `x₀`.
* `exists_nhds_forall_eq_zero`: one neighbourhood `N` of `x₀` for all `U` that are C¹ on a given neighbourhood `O`, with
  `|A^i ∂_i U| ≤ C |U|` there (any `C`) and `U = 0` on `{φ = 0}`, `dφ` positive for `A` at `x₀`: `U = 0` on `N`, on both sides of `{φ = 0}`.
* `eventuallyEq_zero`: the same for one `U`, with hypotheses near `x₀`.
* `prodForm`, `SymmHypAt.prod`, `exists_nhds_forall_eq_zero_prod`: a block-diagonal principal part, the lower order terms coupled.

`U` is extended by zero to `{φ ≤ 0}`, cut off near `x₀`, and `eq_zero_of_lt` applies with the weight `s = φ + |x - x₀|²`. The radii depend on
`A`, `φ` and `O` only, and not on `C`: hence one neighbourhood.

## Hypothesis checklist (`exists_nhds_forall_eq_zero`)

| target | here |
|---|---|
| `U` of class C¹ near `x₀` | ✓ carried |
| `A^i` a C¹ field of symmetric endomorphisms of an inner product space | ⚠ weakened: a C¹ field of symmetric forms |
| `W` of finite dimension | ⚠ weakened: any normed space, positivity being uniform |
| `A(dφ)` positive definite at `x₀`, `φ` C¹ | ✓ carried |
| `|A^i ∂_i U| ≤ C |U|`, `U = 0` on `{φ = 0}` | ✓ carried |

## SCOPE (disclosed)

* No explicit size of `N` (a domain of dependence) is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module WaveUniqueness
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

/-! ### Extension by zero across `{φ = 0}` -/

/-- **Extension by zero across `{φ = 0}`**: a C¹ function that vanishes with its derivative on `{φ = 0}` stays C¹ when it is replaced by `0` on
`{φ ≤ 0}`. -/
theorem contDiffOn_one_indicator_pos {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {O : Set V} {φ : V → ℝ} {f : V → F} (hO : IsOpen O) (hφ : ContinuousOn φ O) (hf : ContDiffOn ℝ 1 f O)
    (h0 : ∀ x ∈ O, φ x = 0 → f x = 0 ∧ fderiv ℝ f x = 0) :
    ContDiffOn ℝ 1 ({y | 0 < φ y}.indicator f) O ∧
      ∀ x ∈ O, fderiv ℝ ({y | 0 < φ y}.indicator f) x = {y | 0 < φ y}.indicator (fderiv ℝ f) x := by
  have a1 := fun x (hx : x ∈ O) ↦ hasFDerivAt_indicator_pos hO hφ (hf.differentiableOn one_ne_zero) h0 hx
  refine ⟨?_, fun x hx ↦ (a1 x hx).fderiv⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hO]
  refine ⟨fun x hx ↦ (a1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_indicator_pos hO hφ (hf.continuousOn_fderiv_of_isOpen hO le_rfl) fun x hx h ↦ (h0 x hx h).2).congr
    fun x hx ↦ (a1 x hx).fderiv

variable {V W W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
  {A : V → W →L[ℝ] W →L[ℝ] V} {φ : V → ℝ} {x₀ : V}

/-! ### Symmetric hyperbolic forms -/

/-- **A symmetric hyperbolic energy form** at `x₀`, with `σ` a positive covector. `p (A x w w')` is `⟨A(p) w, w'⟩`, `A(p)` the principal symbol. -/
structure SymmHypAt (A : V → W →L[ℝ] W →L[ℝ] V) (σ : V →L[ℝ] ℝ) (x₀ : V) : Prop where
  /-- The coefficients are C¹ near `x₀`. -/
  contDiffAt : ContDiffAt ℝ 1 A x₀
  /-- The coefficients are symmetric near `x₀`. -/
  symm : ∀ᶠ x in 𝓝 x₀, ∀ w w', A x w w' = A x w' w
  /-- `A(σ)` is positive definite at `x₀`, uniformly on the sphere of `W`. -/
  coercive : ∃ c > 0, ∀ w, c * ‖w‖ ^ 2 ≤ σ (A x₀ w w)

theorem SymmHypAt.neg {σ : V →L[ℝ] ℝ} (h : SymmHypAt A σ x₀) : SymmHypAt (fun x ↦ -A x) (-σ) x₀ where
  contDiffAt := h.contDiffAt.neg
  symm := h.symm.mono fun x hx w w' ↦ by simp [hx w w']
  coercive := by simpa using h.coercive

/-- Positivity at `x₀` gives positivity near `x₀`, for a continuous field of covectors. -/
theorem SymmHypAt.eventually_coercive {σ : V → V →L[ℝ] ℝ} (h : SymmHypAt A (σ x₀) x₀) (hσ : ContinuousAt σ x₀) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, ∀ w, c * ‖w‖ ^ 2 ≤ σ x (A x w w) := by
  obtain ⟨c, hc, h1⟩ := h.coercive
  let B : V → W →L[ℝ] W →L[ℝ] ℝ := fun x ↦ (ContinuousLinearMap.compL ℝ W V ℝ (σ x)) ∘L A x
  have hB : ContinuousAt B x₀ :=
    ((ContinuousLinearMap.compL ℝ W V ℝ).continuous.continuousAt.comp hσ).clm_comp h.contDiffAt.continuousAt
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖B x - B x₀‖ < c / 2 := by
    have : Tendsto (fun x ↦ ‖B x - B x₀‖) (𝓝 x₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 hB
    exact this.eventually_lt_const (by positivity)
  refine ⟨c / 2, by positivity, h2.mono fun x hx w ↦ ?_⟩
  have h3 : |(B x - B x₀) w w| ≤ c / 2 * ‖w‖ ^ 2 := by
    refine (((B x - B x₀).le_opNorm₂ w w).trans ?_)
    rw [mul_assoc, ← sq]
    gcongr
  have h4 : (B x - B x₀) w w = σ x (A x w w) - σ x₀ (A x₀ w w) := rfl
  have h5 := h1 w
  rw [h4] at h3
  have h6 := neg_abs_le (σ x (A x w w) - σ x₀ (A x₀ w w))
  linarith

variable [FiniteDimensional ℝ V]

/-- The divergence of the coefficients is bounded near `x₀`. -/
theorem eventually_div_le (hA : ContDiffAt ℝ 1 A x₀) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ w, traceL V (((fderiv ℝ A x).flip w).flip w) ≤ M * ‖w‖ ^ 2 := by
  have h1 : ContinuousAt (fderiv ℝ A) x₀ := (hA.fderiv_right (m := 0) (by norm_num)).continuousAt
  refine ⟨‖traceL V‖ * (‖fderiv ℝ A x₀‖ + 1), ?_⟩
  filter_upwards [h1.norm.eventually_lt_const (lt_add_one _)] with x hx w
  refine ((le_abs_self _).trans ((traceL V).le_opNorm _)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine ((((fderiv ℝ A x).flip w).flip.le_opNorm w)).trans ?_
  rw [ContinuousLinearMap.opNorm_flip, sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (((fderiv ℝ A x).flip.le_opNorm w).trans ?_) (norm_nonneg _)
  rw [ContinuousLinearMap.opNorm_flip]
  gcongr

/-- **The derivative vanishes on a non-characteristic hypersurface.** `U` is C¹ and `0` on `{φ = 0}` near `x`, so `dU = dφ ⊗ w` at `x`; then
`A^i ∂_i U = A(dφ) w`, and it is `0` only for `w = 0`. -/
theorem fderiv_eq_zero_of_level {U : V → W} {x : V} (hU : ContDiffAt ℝ 1 U x) (hφ : ContDiffAt ℝ 1 φ x)
    (hdata : ∀ᶠ y in 𝓝 x, φ y = φ x → U y = 0) (hpos : ∀ w ≠ 0, 0 < fderiv ℝ φ x (A x w w))
    (heq : ∀ w, traceL V ((A x).flip w ∘L fderiv ℝ U x) = 0) : fderiv ℝ U x = 0 := by
  set p := fderiv ℝ φ x
  set D := fderiv ℝ U x
  -- `D` vanishes on the kernel of `p`
  have h1 : ∀ v, p v = 0 → D v = 0 := fun v hv ↦ by
    by_cases hp : p = 0
    · -- then `W` is trivial
      by_contra h
      simpa [hp] using hpos _ h
    refine (SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ) (D v)).2 fun l ↦ ?_
    have hs : HasStrictFDerivAt (fun y ↦ l (U y)) (l ∘L D) x := l.hasStrictFDerivAt.comp x (hU.hasStrictFDerivAt one_ne_zero)
    have hx0 : U x = 0 := hdata.self_of_nhds rfl
    have hext : IsLocalExtrOn (fun y ↦ l (U y)) {y | φ y = φ x} x := by
      refine Or.inl (eventually_nhdsWithin_iff.2 (hdata.mono fun y hy hy' ↦ ?_))
      simp [hy hy', hx0]
    obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d (hφ.hasStrictFDerivAt one_ne_zero) hs
    have hb : b ≠ 0 := fun hb ↦ by
      rw [hb, zero_smul, add_zero] at h
      rcases smul_eq_zero.1 h with h | h
      · exact hab (by simp [h, hb])
      · exact hp h
    have h2 := congrArg (fun L : V →L[ℝ] ℝ ↦ L v) h
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, ContinuousLinearMap.comp_apply] at h2
    change a * p v + b * l (D v) = 0 at h2
    rw [hv, mul_zero, zero_add] at h2
    exact (mul_eq_zero.1 h2).resolve_left hb
  by_cases hp : p = 0
  · ext v; simpa using h1 v (by simp [hp])
  obtain ⟨v₀, hv₀⟩ : ∃ v, p v ≠ 0 := by
    by_contra! h
    exact hp (ContinuousLinearMap.ext h)
  set w := (p v₀)⁻¹ • D v₀ with hw
  have h3 : D = p.smulRight w := by
    ext v
    have h4 := h1 (v - (p v / p v₀) • v₀) (by simp [hv₀])
    rw [map_sub, map_smul, sub_eq_zero] at h4
    rw [h4, ContinuousLinearMap.smulRight_apply, hw, smul_smul, div_eq_mul_inv]
  have h4 := heq w
  have h5 : (A x).flip w ∘L D = p.smulRight (A x w w) := by
    rw [h3]; ext v; simp
  rw [h5, traceL_smulRight] at h4
  have h6 : w = 0 := by
    by_contra h
    exact (hpos w h).ne' h4
  rw [h3, h6]
  ext; simp

/-! ### Uniqueness -/

/-- One side of `exists_nhds_forall_eq_zero`. -/
theorem exists_nhds_forall_pos_imp_eq_zero (hA : SymmHypAt A (fderiv ℝ φ x₀) x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    {O : Set V} (hO : O ∈ 𝓝 x₀) : ∃ N ∈ 𝓝 x₀, ∀ (U : V → W) (C : ℝ), (∀ x ∈ O, ContDiffAt ℝ 1 U x) →
      (∀ x ∈ O, ∀ w, |traceL V ((A x).flip w ∘L fderiv ℝ U x)| ≤ C * ‖U x‖ * ‖w‖) →
      (∀ x ∈ O, φ x = 0 → U x = 0) → ∀ x ∈ N, 0 < φ x → U x = 0 := by
  -- the weight
  set T := toEuclidean (E := V)
  let ρ : V → ℝ := fun x ↦ ‖T (x - x₀)‖ ^ 2
  have hρ : ContDiff ℝ 1 ρ := (T.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ
  have hρ0 : ρ x₀ = 0 := by simp [ρ]
  have hρd : fderiv ℝ ρ x₀ = 0 := IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ by
    simp only [hρ0]; positivity)
  let s : V → ℝ := fun x ↦ φ x + ρ x
  have hs : ContDiffAt ℝ 1 s x₀ := hφ.add hρ.contDiffAt
  have hsd : fderiv ℝ s x₀ = fderiv ℝ φ x₀ := by
    have : fderiv ℝ s x₀ = fderiv ℝ φ x₀ + fderiv ℝ ρ x₀ :=
      fderiv_add (hφ.differentiableAt one_ne_zero) (hρ.differentiable one_ne_zero x₀)
    rw [this, hρd, add_zero]
  have hdφ : ContinuousAt (fderiv ℝ φ) x₀ := (hφ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hds : ContinuousAt (fderiv ℝ s) x₀ := (hs.fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨c, hc, hcoer⟩ := SymmHypAt.eventually_coercive (σ := fderiv ℝ s) (by rwa [hsd]) hds
  obtain ⟨c', hc', hcoer'⟩ := hA.eventually_coercive hdφ
  obtain ⟨M, hM⟩ := eventually_div_le hA.contDiffAt
  -- a ball where everything holds
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hA.contDiffAt.eventually (by simp)).and (hA.symm.and
    ((hφ.eventually (by simp)).and (hcoer.and (hcoer'.and (hM.and hO))))))
  set Q := Metric.ball x₀ R
  have hQ : IsOpen Q := Metric.isOpen_ball
  have hφQ : ContinuousOn φ Q := fun x hx ↦ (hB x hx).2.2.1.continuousAt.continuousWithinAt
  have hAQ : ContDiffOn ℝ 1 A Q := fun x hx ↦ (hB x hx).1.contDiffWithinAt
  have hsQ : ContDiffOn ℝ 1 s Q := fun x hx ↦ ((hB x hx).2.2.1.add hρ.contDiffAt).contDiffWithinAt
  let χ : ContDiffBump x₀ := ⟨R / 3, R / 2, by positivity, by linarith⟩
  have hχQ : tsupport χ ⊆ Q := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hR)
  -- `ρ` is bounded below outside the small ball
  obtain ⟨δ, hδ, hρδ⟩ : ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ (R / 2) \ Metric.ball x₀ (R / 3), δ ≤ ρ x := by
    refine ((isCompact_closedBall x₀ (R / 2)).diff Metric.isOpen_ball).exists_forall_le' hρ.continuous.continuousOn ?_
    rintro x ⟨-, hx⟩
    have : x - x₀ ≠ 0 := fun h ↦ hx (by rw [sub_eq_zero.1 h]; exact Metric.mem_ball_self (by positivity))
    have : T (x - x₀) ≠ 0 := (map_ne_zero_iff T T.injective).2 this
    simp only [ρ]
    positivity
  have hsx : s x₀ < δ := by simpa [s, h0, hρ0] using hδ
  refine ⟨{x | s x < δ} ∩ Metric.ball x₀ (R / 3), inter_mem (hs.continuousAt.eventually_lt_const hsx)
    (Metric.ball_mem_nhds x₀ (by positivity)), fun U C hU heq hdata ↦ ?_⟩
  have hmO : ∀ x ∈ Q, x ∈ O := fun x hx ↦ (hB x hx).2.2.2.2.2.2
  have hUQ : ContDiffOn ℝ 1 U Q := fun x hx ↦ (hU x (hmO x hx)).contDiffWithinAt
  have hzero : ∀ x ∈ Q, φ x = 0 → U x = 0 ∧ fderiv ℝ U x = 0 := fun x hx h ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB x hx
    refine ⟨hdata x a7 h, fderiv_eq_zero_of_level (A := A) (hU x a7) a3 ?_ (fun w hw ↦ ?_) fun w ↦ ?_⟩
    · filter_upwards [hQ.mem_nhds hx] with y hy hy'
      exact hdata y (hmO y hy) (hy'.trans h)
    · have := norm_pos_iff.2 hw
      exact lt_of_lt_of_le (by positivity) (a5 w)
    · simpa [hdata x a7 h] using heq x a7 w
  -- the extension by zero, cut off
  set v := {y | 0 < φ y}.indicator U
  obtain ⟨hv, hv1⟩ := contDiffOn_one_indicator_pos hQ hφQ hUQ hzero
  set u : V → W := fun x ↦ χ x • v x
  have huχ : tsupport u ⊆ tsupport χ := closure_mono (Function.support_smul_subset_left _ _)
  have hu : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiffAt.smul (hv.contDiffAt (hQ.mem_nhds (hχQ hx)))
    · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [u, hy]
  have hcu : HasCompactSupport u := χ.hasCompactSupport.smul_right
  have key : ∀ x, s x < δ → u x = 0 := fun x hx ↦ by
    refine eq_zero_of_lt (A := A) (C := C) hQ hAQ hsQ (fun x hx ↦ (hB x hx).2.1) hu hcu
      (huχ.trans hχQ) hc (fun x hx ↦ (hB x hx).2.2.2.1) (fun x hx ↦ (hB x hx).2.2.2.2.2.1) (fun x hx ↦ ?_) hx
    have hxQ := hχQ (huχ hx)
    by_cases hxr : x ∈ Metric.ball x₀ (R / 3)
    · right
      have e0 : u =ᶠ[𝓝 x] v := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
        simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      rw [e0.fderiv_eq, e0.eq_of_nhds, hv1 x hxQ]
      by_cases hφx : 0 < φ x
      · rw [indicator_of_mem (by simpa using hφx), show v x = U x from indicator_of_mem (by simpa using hφx) _]
        refine ((le_abs_self _).trans (heq x (hmO x hxQ) (U x))).trans_eq (by ring)
      · rw [indicator_of_notMem (by simpa using hφx), show v x = 0 from indicator_of_notMem (by simpa using hφx) _]
        simp
    · left
      have h1 : 0 ≤ φ x := by
        by_contra! h
        refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
        filter_upwards [(hφQ.continuousAt (hQ.mem_nhds hxQ)).eventually_lt_const h] with y hy
        have : v y = 0 := indicator_of_notMem (by simpa using hy.le) _
        simp [u, this]
      have h2 := hρδ x ⟨by simpa [χ.tsupport_eq] using huχ hx, hxr⟩
      exact h2.trans (le_add_of_nonneg_left h1)
  rintro x ⟨hx, hx'⟩ hφx
  have h1 := key x hx
  rwa [show u x = v x by simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')],
    show v x = U x from indicator_of_mem (by simpa using hφx) _] at h1

/-- **Uniqueness across a hypersurface for a symmetric hyperbolic system, with one neighbourhood.** `φ` is C¹ near `x₀`, `φ(x₀) = 0`, and `dφ(x₀)`
is positive for the form `A`. For every neighbourhood `O` of `x₀` there is a neighbourhood `N` of `x₀` on which `U = 0`, on both sides of
`{φ = 0}`, for every `U` that is C¹ on `O`, vanishes on `O ∩ {φ = 0}` and satisfies `|A^i ∂_i U| ≤ C |U|` on `O`, for some `C`. -/
theorem exists_nhds_forall_eq_zero (hA : SymmHypAt A (fderiv ℝ φ x₀) x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    {O : Set V} (hO : O ∈ 𝓝 x₀) : ∃ N ∈ 𝓝 x₀, ∀ (U : V → W) (C : ℝ), (∀ x ∈ O, ContDiffAt ℝ 1 U x) →
      (∀ x ∈ O, ∀ w, |traceL V ((A x).flip w ∘L fderiv ℝ U x)| ≤ C * ‖U x‖ * ‖w‖) →
      (∀ x ∈ O, φ x = 0 → U x = 0) → ∀ x ∈ N, U x = 0 := by
  obtain ⟨N₁, hN₁, h1⟩ := exists_nhds_forall_pos_imp_eq_zero hA hφ h0 hO
  have e : fderiv ℝ (fun x ↦ -φ x) x₀ = -fderiv ℝ φ x₀ := fderiv_fun_neg
  obtain ⟨N₂, hN₂, h2⟩ := exists_nhds_forall_pos_imp_eq_zero (φ := fun x ↦ -φ x) (e ▸ hA.neg) hφ.neg (by simp [h0]) hO
  refine ⟨N₁ ∩ N₂ ∩ O, inter_mem (inter_mem hN₁ hN₂) hO, fun U C hU heq hdata x hx ↦ ?_⟩
  have e2 : ∀ x w, (-A x).flip w ∘L fderiv ℝ U x = -((A x).flip w ∘L fderiv ℝ U x) := fun x w ↦ by ext; simp
  rcases lt_trichotomy (φ x) 0 with h | h | h
  · exact h2 U C hU (fun x hx w ↦ by rw [e2, map_neg, abs_neg]; exact heq x hx w) (by simpa using hdata) x hx.1.2 (by linarith)
  · exact hdata x hx.2 h
  · exact h1 U C hU heq hdata x hx.1.1 h

/-- **Uniqueness across a hypersurface for a symmetric hyperbolic system**, for one function: `U = 0` near `x₀`, on both sides. -/
theorem eventuallyEq_zero {U : V → W} {C : ℝ} (hA : SymmHypAt A (fderiv ℝ φ x₀) x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (hU : ContDiffAt ℝ 1 U x₀)
    (heq : ∀ᶠ x in 𝓝 x₀, ∀ w, |traceL V ((A x).flip w ∘L fderiv ℝ U x)| ≤ C * ‖U x‖ * ‖w‖)
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → U x = 0) : U =ᶠ[𝓝 x₀] 0 := by
  obtain ⟨N, hN, h⟩ := exists_nhds_forall_eq_zero hA hφ h0 ((hU.eventually (by simp)).and (heq.and hdata))
  filter_upwards [hN] with x hx using h U C (fun x hx ↦ hx.1) (fun x hx ↦ hx.2.1) (fun x hx ↦ hx.2.2) x hx

/-! ### Block-diagonal principal parts -/

omit [FiniteDimensional ℝ V] in
/-- **The block-diagonal form** `(w, w') ↦ A₁(w₁, w₁') + A₂(w₂, w₂')` on `W₁ × W₂`. -/
def prodForm (A₁ : V → W₁ →L[ℝ] W₁ →L[ℝ] V) (A₂ : V → W₂ →L[ℝ] W₂ →L[ℝ] V) (x : V) : W₁ × W₂ →L[ℝ] W₁ × W₂ →L[ℝ] V :=
  ((ContinuousLinearMap.compL ℝ (W₁ × W₂) W₁ V).flip (ContinuousLinearMap.fst ℝ W₁ W₂)) ∘L A₁ x ∘L ContinuousLinearMap.fst ℝ W₁ W₂ +
  ((ContinuousLinearMap.compL ℝ (W₁ × W₂) W₂ V).flip (ContinuousLinearMap.snd ℝ W₁ W₂)) ∘L A₂ x ∘L ContinuousLinearMap.snd ℝ W₁ W₂

variable {A₁ : V → W₁ →L[ℝ] W₁ →L[ℝ] V} {A₂ : V → W₂ →L[ℝ] W₂ →L[ℝ] V}

omit [FiniteDimensional ℝ V] in
@[simp] theorem prodForm_apply (x : V) (w w' : W₁ × W₂) : prodForm A₁ A₂ x w w' = A₁ x w.1 w'.1 + A₂ x w.2 w'.2 := rfl

omit [FiniteDimensional ℝ V] in
theorem SymmHypAt.prod {σ : V →L[ℝ] ℝ} (h₁ : SymmHypAt A₁ σ x₀) (h₂ : SymmHypAt A₂ σ x₀) : SymmHypAt (prodForm A₁ A₂) σ x₀ where
  contDiffAt := (contDiffAt_const.clm_comp (h₁.contDiffAt.clm_comp contDiffAt_const)).add
    (contDiffAt_const.clm_comp (h₂.contDiffAt.clm_comp contDiffAt_const))
  symm := by
    filter_upwards [h₁.symm, h₂.symm] with x a1 a2 w w'
    rw [prodForm_apply, prodForm_apply, a1, a2]
  coercive := by
    obtain ⟨c₁, hc₁, a1⟩ := h₁.coercive
    obtain ⟨c₂, hc₂, a2⟩ := h₂.coercive
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun w ↦ ?_⟩
    have b1 := (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (sq_nonneg ‖w.1‖)).trans (a1 w.1)
    have b2 := (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (sq_nonneg ‖w.2‖)).trans (a2 w.2)
    have b3 : 0 ≤ min c₁ c₂ := (lt_min hc₁ hc₂).le
    have b4 := mul_nonneg b3 (sq_nonneg ‖w.1‖)
    have b5 := mul_nonneg b3 (sq_nonneg ‖w.2‖)
    rw [prodForm_apply, map_add, Prod.norm_def]
    rcases max_choice ‖w.1‖ ‖w.2‖ with h | h <;> rw [h] <;> linarith

/-- **Uniqueness for a coupled system with a block-diagonal principal part**: `|A₁^i ∂_i U₁|` and `|A₂^i ∂_i U₂|` are bounded by
`C (|U₁| + |U₂|)`. One neighbourhood for all `(U₁, U₂)` on `O`. Further blocks: iterate `prodForm`. -/
theorem exists_nhds_forall_eq_zero_prod (h₁ : SymmHypAt A₁ (fderiv ℝ φ x₀) x₀) (h₂ : SymmHypAt A₂ (fderiv ℝ φ x₀) x₀)
    (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0) {O : Set V} (hO : O ∈ 𝓝 x₀) :
    ∃ N ∈ 𝓝 x₀, ∀ (U₁ : V → W₁) (U₂ : V → W₂) (C : ℝ), (∀ x ∈ O, ContDiffAt ℝ 1 U₁ x) → (∀ x ∈ O, ContDiffAt ℝ 1 U₂ x) →
      (∀ x ∈ O, ∀ w, |traceL V ((A₁ x).flip w ∘L fderiv ℝ U₁ x)| ≤ C * (‖U₁ x‖ + ‖U₂ x‖) * ‖w‖) →
      (∀ x ∈ O, ∀ w, |traceL V ((A₂ x).flip w ∘L fderiv ℝ U₂ x)| ≤ C * (‖U₁ x‖ + ‖U₂ x‖) * ‖w‖) →
      (∀ x ∈ O, φ x = 0 → U₁ x = 0 ∧ U₂ x = 0) → ∀ x ∈ N, U₁ x = 0 ∧ U₂ x = 0 := by
  obtain ⟨N, hN, h⟩ := exists_nhds_forall_eq_zero (h₁.prod h₂) hφ h0 hO
  refine ⟨N, hN, fun U₁ U₂ C hU₁ hU₂ e₁ e₂ hd x hx ↦ ?_⟩
  refine Prod.mk_eq_zero.1 (h (fun x ↦ (U₁ x, U₂ x)) (4 * |C|) (fun x hx ↦ (hU₁ x hx).prodMk (hU₂ x hx)) (fun x hx w ↦ ?_)
    (fun x hx h ↦ Prod.mk_eq_zero.2 (hd x hx h)) x hx)
  have e : fderiv ℝ (fun x ↦ (U₁ x, U₂ x)) x = (fderiv ℝ U₁ x).prod (fderiv ℝ U₂ x) :=
    (((hU₁ x hx).differentiableAt one_ne_zero).hasFDerivAt.prodMk ((hU₂ x hx).differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have e' : (prodForm A₁ A₂ x).flip w ∘L (fderiv ℝ U₁ x).prod (fderiv ℝ U₂ x) =
      (A₁ x).flip w.1 ∘L fderiv ℝ U₁ x + (A₂ x).flip w.2 ∘L fderiv ℝ U₂ x := by ext; simp
  rw [e, e', map_add]
  refine (abs_add_le _ _).trans ?_
  set z := ‖(U₁ x, U₂ x)‖
  have z1 : ‖U₁ x‖ ≤ z := norm_fst_le (U₁ x, U₂ x)
  have z2 : ‖U₂ x‖ ≤ z := norm_snd_le (U₁ x, U₂ x)
  have b0 : C * (‖U₁ x‖ + ‖U₂ x‖) ≤ |C| * (2 * z) :=
    mul_le_mul (le_abs_self C) (by linarith) (by positivity) (abs_nonneg C)
  have b1 := (e₁ x hx w.1).trans (mul_le_mul b0 (norm_fst_le w) (norm_nonneg _) (by positivity))
  have b2 := (e₂ x hx w.2).trans (mul_le_mul b0 (norm_snd_le w) (norm_nonneg _) (by positivity))
  linarith

end SymmetricHyperbolic
