import Lorentz.WaveUniqueness.Carleman
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Uniqueness across a spacelike hypersurface, for a differential inequality

Programme target T-lor-linear-wave-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis on a real normed space
`V` of finite dimension, namespace `WaveUniqueness`. `G^{ij}` is a field `G : V → (V →L[ℝ] ℝ) →L[ℝ] V` of maps from the dual to the space.

* `eventuallyEq_zero_of_abs_trace_le`: `|G^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)` near `x₀`, `w = 0` and `dw = 0` on `{φ = 0}`, `dφ` timelike at
  `x₀`: `w = 0` near `x₀`. `G` is C¹, `w` is C² and `φ` is C¹ near `x₀`.
* `fderiv_fderiv_eq_zero`: on a non-characteristic `{φ = 0}` the second derivatives of `w` vanish too (Lagrange multipliers).
* `contDiffOn_two_indicator_pos`: extension by zero across `{φ = 0}`.
* `eventually_coercive`: the current of `WaveUniqueness.Carleman` is coercive near `x₀`, with `X` the gradient of `φ` at `x₀`.

The proof extends `w` by zero to `{φ ≤ 0}`, cuts it off near `x₀`, and applies `eq_zero_of_lt` with the weight `s = φ + |x - x₀|²`, `|·|` a
Euclidean norm: on the support of the extension `φ ≥ 0`, so `s ≥ δ > 0` at its points where the cut-off is not constant. Then the same with
`-φ`. No change of coordinates.

## Hypothesis checklist (`eventuallyEq_zero_of_abs_trace_le`)

| uniqueness for `G^{ij} ∂_i ∂_j w + B^i ∂_i w + c w = 0` | here |
|---|---|
| `G^{ij}` C¹, symmetric, Lorentzian | ⚠ weakened: C¹ and symmetric near `x₀`; the signature at `x₀` only, as `htime` and `hL` |
| `w` of class C² | ✓ carried, near `x₀` |
| the equation, `B` and `c` bounded | ⚠ weakened: `|G^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)` near `x₀` |
| `φ` of class C², `dφ` timelike at `x₀` | ⚠ weakened: `φ` C¹ near `x₀`; `dφ` timelike ✓ carried |

## SCOPE (disclosed)

* The neighbourhood of `x₀` on which `w = 0` may depend on `w`: no uniform one is stated.
* `w` is a real function; finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace WaveUniqueness

/-! ### Extension by zero across `{φ = 0}` -/

section Indicator

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Set V} {φ : V → ℝ} {f : V → F}

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
theorem indicator_eventuallyEq (hU : IsOpen U) (hφ : ContinuousOn φ U) {x : V} (hx : x ∈ U) (h : φ x ≠ 0) :
    (0 < φ x ∧ {y | 0 < φ y}.indicator f =ᶠ[𝓝 x] f) ∨ (φ x < 0 ∧ {y | 0 < φ y}.indicator f =ᶠ[𝓝 x] 0) := by
  have h1 := hφ.continuousAt (hU.mem_nhds hx)
  rcases h.lt_or_gt with h | h
  · refine .inr ⟨h, ?_⟩
    filter_upwards [h1.eventually_lt_const h] with y hy
    exact indicator_of_notMem (by simpa using hy.le) _
  · refine .inl ⟨h, ?_⟩
    filter_upwards [h1.eventually_const_lt h] with y hy
    exact indicator_of_mem (by simpa using hy) _

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
/-- A continuous function that vanishes on `{φ = 0}` stays continuous when it is replaced by `0` on `{φ ≤ 0}`. -/
theorem continuousOn_indicator_pos (hU : IsOpen U) (hφ : ContinuousOn φ U) (hf : ContinuousOn f U)
    (h0 : ∀ x ∈ U, φ x = 0 → f x = 0) : ContinuousOn ({y | 0 < φ y}.indicator f) U := fun x hx ↦ by
  refine ContinuousAt.continuousWithinAt ?_
  have hfx := hf.continuousAt (hU.mem_nhds hx)
  by_cases h : φ x = 0
  · have h1 : {y | 0 < φ y}.indicator f x = 0 := indicator_of_notMem (by simp [h]) _
    rw [ContinuousAt, h1]
    have h2 : Tendsto f (𝓝 x) (𝓝 0) := by simpa [ContinuousAt, h0 x hx h] using hfx
    exact squeeze_zero_norm (fun y ↦ norm_indicator_le_norm_self f y) (by simpa using h2.norm)
  · rcases indicator_eventuallyEq (f := f) hU hφ hx h with ⟨-, h⟩ | ⟨-, h⟩
    · exact hfx.congr h.symm
    · exact continuousAt_const.congr h.symm

/-- A differentiable function that vanishes with its derivative on `{φ = 0}` stays differentiable when it is replaced by `0` on
`{φ ≤ 0}`, and so is its derivative. -/
theorem hasFDerivAt_indicator_pos (hU : IsOpen U) (hφ : ContinuousOn φ U) (hf : DifferentiableOn ℝ f U)
    (h0 : ∀ x ∈ U, φ x = 0 → f x = 0 ∧ fderiv ℝ f x = 0) {x : V} (hx : x ∈ U) :
    HasFDerivAt ({y | 0 < φ y}.indicator f) ({y | 0 < φ y}.indicator (fderiv ℝ f) x) x := by
  have hfx := (hf.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  by_cases h : φ x = 0
  · have h3 : {y | 0 < φ y}.indicator f x = 0 := indicator_of_notMem (by simp [h]) _
    have h4 : {y | 0 < φ y}.indicator (fderiv ℝ f) x = 0 := indicator_of_notMem (by simp [h]) _
    rw [(h0 x hx h).2] at hfx
    rw [h4]
    rw [hasFDerivAt_iff_isLittleO] at hfx ⊢
    simp only [(h0 x hx h).1, h3, sub_zero, zero_apply] at hfx ⊢
    exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun y ↦ by
      rw [one_mul]; exact norm_indicator_le_norm_self f y)).trans_isLittleO hfx
  · rcases indicator_eventuallyEq (f := f) hU hφ hx h with ⟨h1, h⟩ | ⟨h1, h⟩
    · rw [indicator_of_mem (by simpa using h1)]
      exact hfx.congr_of_eventuallyEq h
    · rw [indicator_of_notMem (by simpa using h1.le)]
      exact (hasFDerivAt_const (0 : F) x).congr_of_eventuallyEq h

/-- **Extension by zero across `{φ = 0}`**: a C² function that vanishes with its first two derivatives on `{φ = 0}` stays C² when it is
replaced by `0` on `{φ ≤ 0}`. -/
theorem contDiffOn_two_indicator_pos (hU : IsOpen U) (hφ : ContinuousOn φ U) (hf : ContDiffOn ℝ 2 f U)
    (h0 : ∀ x ∈ U, φ x = 0 → f x = 0 ∧ fderiv ℝ f x = 0 ∧ fderiv ℝ (fderiv ℝ f) x = 0) :
    ContDiffOn ℝ 2 ({y | 0 < φ y}.indicator f) U ∧
      (∀ x ∈ U, fderiv ℝ ({y | 0 < φ y}.indicator f) x = {y | 0 < φ y}.indicator (fderiv ℝ f) x) ∧
      ∀ x ∈ U, fderiv ℝ (fderiv ℝ ({y | 0 < φ y}.indicator f)) x =
        {y | 0 < φ y}.indicator (fderiv ℝ (fderiv ℝ f)) x := by
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U := hf1.continuousOn_fderiv_of_isOpen hU le_rfl
  have a1 := fun x (hx : x ∈ U) ↦ hasFDerivAt_indicator_pos hU hφ (hf.differentiableOn two_ne_zero)
    (fun x hx h ↦ ⟨(h0 x hx h).1, (h0 x hx h).2.1⟩) hx
  have a2 := fun x (hx : x ∈ U) ↦ hasFDerivAt_indicator_pos hU hφ (hf1.differentiableOn one_ne_zero)
    (fun x hx h ↦ ⟨(h0 x hx h).2.1, (h0 x hx h).2.2⟩) hx
  have e1 : ∀ x ∈ U, fderiv ℝ ({y | 0 < φ y}.indicator f) x = {y | 0 < φ y}.indicator (fderiv ℝ f) x :=
    fun x hx ↦ (a1 x hx).fderiv
  have e2 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ ({y | 0 < φ y}.indicator f))
      ({y | 0 < φ y}.indicator (fderiv ℝ (fderiv ℝ f)) x) x := fun x hx ↦
    (a2 x hx).congr_of_eventuallyEq (eventuallyEq_of_mem (hU.mem_nhds hx) e1)
  refine ⟨?_, e1, fun x hx ↦ (e2 x hx).fderiv⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (a1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun x hx ↦ (e2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (continuousOn_indicator_pos hU hφ hf2 fun x hx h ↦ (h0 x hx h).2.2).congr fun x hx ↦ (e2 x hx).fderiv

end Indicator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {φ w : V → ℝ} {x₀ : V}

/-- **The second derivatives vanish on a non-characteristic hypersurface.** `w` is C² with `dw = 0` on `{φ = 0}` near `x`, and
`G(dφ, dφ) ≠ 0` at `x`. Then `D²w = c dφ ⊗ dφ`, and `G^{ij} ∂_i ∂_j w = 0` gives `D²w = 0` at `x`. -/
theorem fderiv_fderiv_eq_zero {x : V} (hw : ContDiffAt ℝ 2 w x) (hφ : ContDiffAt ℝ 1 φ x)
    (hdata : ∀ᶠ y in 𝓝 x, φ y = φ x → fderiv ℝ w y = 0) (hchar : fderiv ℝ φ x (G x (fderiv ℝ φ x)) ≠ 0)
    (heq : traceL V (G x ∘L fderiv ℝ (fderiv ℝ w) x) = 0) : fderiv ℝ (fderiv ℝ w) x = 0 := by
  set p := fderiv ℝ φ x
  set D := fderiv ℝ (fderiv ℝ w) x
  have hsym : ∀ v v', D v v' = D v' v := hw.isSymmSndFDerivAt (by simp)
  have hp0 : p ≠ 0 := fun h ↦ hchar (by simp [h])
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ w) x := hw.fderiv_right (by norm_num)
  have hx0 : fderiv ℝ w x = 0 := hdata.self_of_nhds rfl
  -- `D(·)(v)` is a multiple of `p`
  have h2 : ∀ v, ∃ c : ℝ, ∀ a, D a v = c * p a := fun v ↦ by
    have hs : HasStrictFDerivAt (fun y ↦ fderiv ℝ w y v) (D.flip v) x := by
      refine ((h1.hasStrictFDerivAt one_ne_zero).clm_apply (hasStrictFDerivAt_const v x)).congr_fderiv ?_
      ext; simp [D]
    have hext : IsLocalExtrOn (fun y ↦ fderiv ℝ w y v) {y | φ y = φ x} x := by
      refine Or.inl ?_
      refine eventually_nhdsWithin_iff.2 (hdata.mono fun y hy hy' ↦ ?_)
      simp [hy hy', hx0]
    obtain ⟨a, b, hab, h⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d (hφ.hasStrictFDerivAt one_ne_zero) hs
    have hb : b ≠ 0 := fun hb ↦ by
      rw [hb, zero_smul, add_zero] at h
      rcases smul_eq_zero.1 h with h | h
      · exact hab (by simp [h, hb])
      · exact hp0 h
    refine ⟨-a / b, fun z ↦ ?_⟩
    have := congrArg (fun L : V →L[ℝ] ℝ ↦ L z) h
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, ContinuousLinearMap.flip_apply] at this
    change a * p z + b * D z v = 0 at this
    field_simp
    linarith
  -- so `D = c p ⊗ p`
  obtain ⟨v₀, hv₀⟩ : ∃ v, p v ≠ 0 := by
    by_contra! h
    exact hp0 (ContinuousLinearMap.ext h)
  obtain ⟨c, hc⟩ := h2 v₀
  have h3 : D = p.smulRight ((c / p v₀) • p) := by
    ext a v
    obtain ⟨c', hc'⟩ := h2 v
    have e1 : D v₀ v = c * p v := by rw [hsym, hc]
    have e2 : c' = c * p v / p v₀ := by rw [eq_div_iff hv₀, ← hc' v₀, e1]
    rw [hc', e2]
    simp
    ring
  have h4 : traceL V (G x ∘L D) = c / p v₀ * p (G x p) := by
    have : G x ∘L D = p.smulRight ((c / p v₀) • G x p) := by
      rw [h3]; ext a; simp
    rw [this, traceL_smulRight]
    simp
  rw [h4] at heq
  rw [h3, (mul_eq_zero.1 heq).resolve_right hchar]
  ext; simp

/-! ### The coercivity of the current near `x₀` -/

omit [FiniteDimensional ℝ V] in
/-- At a covector `σ` timelike for a Lorentzian `G₀`: `2 p(X)² - G₀(σ, σ) G₀(p, p) > 0` for `p ≠ 0`, `X = G₀ σ`. -/
theorem current_pos {G₀ : (V →L[ℝ] ℝ) →L[ℝ] V} {σ : V →L[ℝ] ℝ} (hsymm : ∀ p q : V →L[ℝ] ℝ, p (G₀ q) = q (G₀ p))
    (hσ : σ (G₀ σ) < 0) (hL : ∀ q : V →L[ℝ] ℝ, q (G₀ σ) = 0 → q ≠ 0 → 0 < q (G₀ q)) {p : V →L[ℝ] ℝ} (hp : p ≠ 0) :
    0 < 2 * p (G₀ σ) * σ (G₀ p) - p (G₀ p) * σ (G₀ σ) := by
  set N := σ (G₀ σ) with hN
  set α := p (G₀ σ) / N with hα
  set β := p - α • σ with hβ
  have h1 : p (G₀ σ) = α * N := (div_mul_cancel₀ _ hσ.ne).symm
  have h2 : β (G₀ σ) = 0 := by simp [hβ, h1, ← hN]
  have h3 : σ (G₀ β) = 0 := by rw [hsymm, h2]
  have h4 : p = α • σ + β := by simp [hβ]
  have h5 : p (G₀ p) = α ^ 2 * N + β (G₀ β) := by
    rw [h4]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h2, h3, ← hN]
    ring
  rw [hsymm σ p, h5, h1]
  by_cases hβ0 : β = 0
  · have : α ≠ 0 := fun h ↦ hp (by rw [h4, h, hβ0]; simp)
    have : 0 < (α * N) ^ 2 := by have := hσ.ne; positivity
    rw [hβ0]
    simp only [map_zero, add_zero]
    nlinarith
  · have := mul_pos_of_neg_of_neg hσ (neg_neg_of_pos (hL β h2 hβ0))
    nlinarith [sq_nonneg (α * N)]

/-- **Coercivity near `x₀`**, for a field of covectors `σ` and a field of forms `G` that are continuous at `x₀`. -/
theorem eventually_coercive {σ : V → V →L[ℝ] ℝ} (hG : ContinuousAt G x₀) (hσc : ContinuousAt σ x₀)
    (hsymm : ∀ p q : V →L[ℝ] ℝ, p (G x₀ q) = q (G x₀ p)) (hσ : σ x₀ (G x₀ (σ x₀)) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G x₀ (σ x₀)) = 0 → q ≠ 0 → 0 < q (G x₀ q)) :
    ∃ c > 0, ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (a : ℝ), c * (‖p‖ ^ 2 + a ^ 2) ≤
      2 * p (G x₀ (σ x₀)) * σ x (G x p) - (p (G x p) + a ^ 2) * σ x (G x₀ (σ x₀)) := by
  set X := G x₀ (σ x₀)
  let Φ : V × (V →L[ℝ] ℝ) → ℝ := fun z ↦ 2 * z.2 X * σ z.1 (G z.1 z.2) - z.2 (G z.1 z.2) * σ z.1 X
  have hΦ : ∀ p, ContinuousAt Φ (x₀, p) := fun p ↦ by
    have c1 : ContinuousAt (fun z : V × (V →L[ℝ] ℝ) ↦ G z.1) (x₀, p) := hG.comp (f := Prod.fst) continuousAt_fst
    have c2 : ContinuousAt (fun z : V × (V →L[ℝ] ℝ) ↦ σ z.1) (x₀, p) := hσc.comp (f := Prod.fst) continuousAt_fst
    have c3 := c1.clm_apply (continuousAt_snd (p := (x₀, p)))
    have c4 := c2.clm_apply c3
    have c5 := (continuousAt_snd (p := (x₀, p))).clm_apply c3
    have c6 := c2.clm_apply (continuousAt_const (y := X))
    have c7 := (continuousAt_snd (p := (x₀, p))).clm_apply (continuousAt_const (y := X))
    exact ((continuousAt_const.mul c7).mul c4).sub (c5.mul c6)
  have hS : IsCompact (Metric.sphere (0 : V →L[ℝ] ℝ) 1) := isCompact_sphere 0 1
  have hpos : ∀ p ∈ Metric.sphere (0 : V →L[ℝ] ℝ) 1, 0 < Φ (x₀, p) := fun p hp ↦
    current_pos hsymm hσ hL (by rintro rfl; simp at hp)
  obtain ⟨c₁, hc₁, h1⟩ : ∃ c₁ > 0, ∀ p ∈ Metric.sphere (0 : V →L[ℝ] ℝ) 1, c₁ ≤ Φ (x₀, p) :=
    hS.exists_forall_le' (f := fun p ↦ Φ (x₀, p))
      (fun p _ ↦ ((hΦ p).comp (f := fun p ↦ (x₀, p)) (by fun_prop)).continuousWithinAt) hpos
  have h2 : ∀ᶠ x in 𝓝 x₀, ∀ p ∈ Metric.sphere (0 : V →L[ℝ] ℝ) 1, c₁ / 2 < Φ (x, p) :=
    hS.eventually_forall_of_forall_eventually fun p hp ↦
      (hΦ p).eventually_const_lt ((half_lt_self hc₁).trans_le (h1 p hp))
  have h3 : ∀ᶠ x in 𝓝 x₀, σ x X < σ x₀ X / 2 :=
    (hσc.clm_apply continuousAt_const).eventually_lt_const (by change σ x₀ X < 0 at hσ; linarith)
  have hN : 0 < -σ x₀ X / 2 := by change σ x₀ X < 0 at hσ; linarith
  refine ⟨min (c₁ / 2) (-σ x₀ X / 2), lt_min (by positivity) hN, ?_⟩
  filter_upwards [h2, h3] with x hx hx' p a
  have b1 : c₁ / 2 * ‖p‖ ^ 2 ≤ Φ (x, p) := by
    by_cases hp : p = 0
    · simp [hp, Φ]
    · have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
      have h4 := hx (‖p‖⁻¹ • p) (by simp [norm_smul, hn])
      have h5 : Φ (x, ‖p‖⁻¹ • p) = (‖p‖⁻¹) ^ 2 * Φ (x, p) := by
        simp only [Φ, map_smul, smul_apply, smul_eq_mul]; ring
      rw [h5, inv_pow, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at h4
      exact h4.le
  have b2 : min (c₁ / 2) (-σ x₀ X / 2) * ‖p‖ ^ 2 ≤ c₁ / 2 * ‖p‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have b3 : min (c₁ / 2) (-σ x₀ X / 2) * a ^ 2 ≤ -σ x X * a ^ 2 :=
    mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) (sq_nonneg _)
  simp only [Φ] at b1
  linarith

/-- The lower order terms of the divergence are bounded near `x₀`, `G` being C¹. -/
theorem eventually_lower_order_le (hG : ContDiffAt ℝ 1 G x₀) (X : V) :
    ∃ M : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ (p : V →L[ℝ] ℝ) (a : ℝ), 2 * p X * traceL V ((fderiv ℝ G x).flip p)
      - p (fderiv ℝ G x X p) - 2 * a * p X ≤ M * (‖p‖ ^ 2 + a ^ 2) := by
  have h1 : ContinuousAt (fderiv ℝ G) x₀ := (hG.fderiv_right (m := 0) (by norm_num)).continuousAt
  set K := ‖fderiv ℝ G x₀‖ + 1
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ G x‖ < K := h1.norm.eventually_lt_const (lt_add_one _)
  refine ⟨2 * ‖X‖ * ‖traceL V‖ * K + K * ‖X‖ + ‖X‖, ?_⟩
  filter_upwards [h2] with x hx p a
  have hK : 0 ≤ K := by positivity
  have a1 : |p X| ≤ ‖p‖ * ‖X‖ := p.le_opNorm X
  have a2 : |traceL V ((fderiv ℝ G x).flip p)| ≤ ‖traceL V‖ * (K * ‖p‖) := by
    refine ((traceL V).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((fderiv ℝ G x).flip.le_opNorm p).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    gcongr
  have a3 : |p (fderiv ℝ G x X p)| ≤ ‖p‖ * (K * ‖X‖ * ‖p‖) := by
    refine (p.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine ((fderiv ℝ G x X).le_opNorm p).trans ?_
    have := (fderiv ℝ G x).le_opNorm X
    gcongr
    exact this.trans (by gcongr)
  have b1 : 2 * p X * traceL V ((fderiv ℝ G x).flip p) ≤ 2 * ‖X‖ * ‖traceL V‖ * K * ‖p‖ ^ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (‖p‖ * ‖X‖) * (‖traceL V‖ * (K * ‖p‖)) := by gcongr
      _ = _ := by ring
  have b2 : -p (fderiv ℝ G x X p) ≤ K * ‖X‖ * ‖p‖ ^ 2 := (neg_le_abs _).trans (a3.trans_eq (by ring))
  have b3 : -(2 * a * p X) ≤ ‖X‖ * (‖p‖ ^ 2 + a ^ 2) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * |a| * (‖p‖ * ‖X‖) := by gcongr
      _ = ‖X‖ * (2 * |a| * ‖p‖) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        nlinarith [sq_nonneg (|a| - ‖p‖), sq_abs a]
  have b4 : 0 ≤ (2 * ‖X‖ * ‖traceL V‖ * K + K * ‖X‖) * a ^ 2 := by positivity
  nlinarith

/-! ### Uniqueness -/

/-- One side of `eventuallyEq_zero_of_abs_trace_le`. -/
theorem eventually_pos_imp_eq_zero {C : ℝ} (hG : ContDiffAt ℝ 1 G x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ p q : V →L[ℝ] ℝ, p (G x q) = q (G x p))
    (hw : ContDiffAt ℝ 2 w x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (htime : fderiv ℝ φ x₀ (G x₀ (fderiv ℝ φ x₀)) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G x₀ (fderiv ℝ φ x₀)) = 0 → q ≠ 0 → 0 < q (G x₀ q))
    (heq : ∀ᶠ x in 𝓝 x₀, |traceL V (G x ∘L fderiv ℝ (fderiv ℝ w) x)| ≤ C * (‖fderiv ℝ w x‖ + |w x|))
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : ∀ᶠ x in 𝓝 x₀, 0 < φ x → w x = 0 := by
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
  obtain ⟨c, hc, hcoer⟩ := eventually_coercive (σ := fderiv ℝ s) hG.continuousAt hds hsymm.self_of_nhds
    (by rwa [hsd]) (by rwa [hsd])
  set X := G x₀ (fderiv ℝ s x₀)
  obtain ⟨M, hM⟩ := eventually_lower_order_le hG X
  have htime' : ∀ᶠ x in 𝓝 x₀, fderiv ℝ φ x (G x (fderiv ℝ φ x)) < 0 :=
    (hdφ.clm_apply (hG.continuousAt.clm_apply hdφ)).eventually_lt_const htime
  -- a ball where everything holds
  obtain ⟨R, hR, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hG.eventually (by simp)).and (hsymm.and
    ((hw.eventually (by simp)).and ((hφ.eventually (by simp)).and (heq.and (hdata.and (hcoer.and (hM.and htime'))))))))
  set U := Metric.ball x₀ R
  have hU : IsOpen U := Metric.isOpen_ball
  have hφU : ContinuousOn φ U := fun x hx ↦ (hB x hx).2.2.2.1.continuousAt.continuousWithinAt
  have hwU : ContDiffOn ℝ 2 w U := fun x hx ↦ (hB x hx).2.2.1.contDiffWithinAt
  have hGU : ContDiffOn ℝ 1 G U := fun x hx ↦ (hB x hx).1.contDiffWithinAt
  have hsU : ContDiffOn ℝ 1 s U := fun x hx ↦ ((hB x hx).2.2.2.1.add hρ.contDiffAt).contDiffWithinAt
  have hzero : ∀ x ∈ U, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0 ∧ fderiv ℝ (fderiv ℝ w) x = 0 := fun x hx h ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6, -, -, a9⟩ := hB x hx
    refine ⟨(a6 h).1, (a6 h).2, fderiv_fderiv_eq_zero (G := G) a3 a4 ?_ a9.ne ?_⟩
    · filter_upwards [hU.mem_nhds hx] with y hy hy'
      exact ((hB y hy).2.2.2.2.2.1 (hy'.trans h)).2
    · rw [(a6 h).1, (a6 h).2] at a5
      simpa using a5
  -- the extension by zero, cut off
  set v := {y | 0 < φ y}.indicator w
  obtain ⟨hv, hv1, hv2⟩ := contDiffOn_two_indicator_pos hU hφU hwU hzero
  let χ : ContDiffBump x₀ := ⟨R / 3, R / 2, by positivity, by linarith⟩
  set u : V → ℝ := fun x ↦ χ x * v x
  have hχU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball (half_lt_self hR)
  have huχ : tsupport u ⊆ tsupport χ := closure_mono (Function.support_mul_subset_left _ _)
  have hu : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.2 fun x ↦ by
    by_cases hx : x ∈ tsupport χ
    · exact χ.contDiffAt.mul (hv.contDiffAt (hU.mem_nhds (hχU hx)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp [u, hy]
  have hcu : HasCompactSupport u := χ.hasCompactSupport.mul_right
  -- `ρ` is bounded below outside the small ball
  obtain ⟨δ, hδ, hρδ⟩ : ∃ δ > 0, ∀ x ∈ Metric.closedBall x₀ (R / 2) \ Metric.ball x₀ (R / 3), δ ≤ ρ x := by
    refine ((isCompact_closedBall x₀ (R / 2)).diff Metric.isOpen_ball).exists_forall_le' hρ.continuous.continuousOn ?_
    rintro x ⟨-, hx⟩
    have : x - x₀ ≠ 0 := fun h ↦ hx (by rw [sub_eq_zero.1 h]; exact Metric.mem_ball_self (by positivity))
    have : T (x - x₀) ≠ 0 := (map_ne_zero_iff T T.injective).2 this
    simp only [ρ]
    positivity
  have key : ∀ x, s x < δ → u x = 0 := fun x hx ↦ by
    refine eq_zero_of_lt (G := G) (X := X) (C := 2 * C ^ 2) hU hGU hsU (fun x hx ↦ (hB x hx).2.1) hu hcu
      (huχ.trans hχU) hc (fun x hx ↦ (hB x hx).2.2.2.2.2.2.1) (fun x hx ↦ (hB x hx).2.2.2.2.2.2.2.1) (fun x hx ↦ ?_) hx
    have hxU := hχU (huχ hx)
    by_cases hxr : x ∈ Metric.ball x₀ (R / 3)
    · right
      have e0 : u =ᶠ[𝓝 x] v := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hxr] with y hy
        simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)]
      rw [e0.fderiv.fderiv_eq, e0.fderiv_eq, e0.eq_of_nhds, hv2 x hxU, hv1 x hxU]
      by_cases hφx : 0 < φ x
      · rw [indicator_of_mem (by simpa using hφx), indicator_of_mem (by simpa using hφx),
          show v x = w x from indicator_of_mem (by simpa using hφx) _]
        have h1 := (hB x hxU).2.2.2.2.1
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs] at h2
        refine h2.trans ?_
        have h3 : (‖fderiv ℝ w x‖ + |w x|) ^ 2 ≤ 2 * (‖fderiv ℝ w x‖ ^ 2 + w x ^ 2) := by
          nlinarith [sq_nonneg (‖fderiv ℝ w x‖ - |w x|), sq_abs (w x)]
        rw [mul_pow]
        nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg C)]
      · rw [indicator_of_notMem (by simpa using hφx), indicator_of_notMem (by simpa using hφx),
          show v x = 0 from indicator_of_notMem (by simpa using hφx) _]
        simp
    · left
      have h1 : 0 ≤ φ x := by
        by_contra! h
        refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
        filter_upwards [(hφU.continuousAt (hU.mem_nhds hxU)).eventually_lt_const h] with y hy
        have : v y = 0 := indicator_of_notMem (by simpa using hy.le) _
        simp [u, this]
      have h2 := hρδ x ⟨by simpa [χ.tsupport_eq] using huχ hx, hxr⟩
      exact h2.trans (le_add_of_nonneg_left h1)
  have hsx : s x₀ < δ := by simpa [s, h0, hρ0] using hδ
  filter_upwards [hs.continuousAt.eventually_lt_const hsx, Metric.ball_mem_nhds x₀ (by positivity : 0 < R / 3)]
    with x hx hx' hφx
  have h1 := key x hx
  rwa [show u x = v x by simp [u, χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')],
    show v x = w x from indicator_of_mem (by simpa using hφx) _] at h1

/-- **Uniqueness across a spacelike hypersurface, for a differential inequality.** `G` is a C¹ field of symmetric forms on the
dual near `x₀` (`G^{ij}`, read as maps from the dual to `V`), `φ` is C¹ near `x₀` with `φ(x₀) = 0`, and at `x₀` the covector `dφ` is
timelike and `G` is positive on its orthogonal. If `w` is C² near `x₀`, `|G^{ij} ∂_i ∂_j w| ≤ C (|dw| + |w|)`, and `w = 0`, `dw = 0` on
`{φ = 0}`, then `w = 0` near `x₀`. -/
theorem eventuallyEq_zero_of_abs_trace_le {C : ℝ} (hG : ContDiffAt ℝ 1 G x₀)
    (hsymm : ∀ᶠ x in 𝓝 x₀, ∀ p q : V →L[ℝ] ℝ, p (G x q) = q (G x p))
    (hw : ContDiffAt ℝ 2 w x₀) (hφ : ContDiffAt ℝ 1 φ x₀) (h0 : φ x₀ = 0)
    (htime : fderiv ℝ φ x₀ (G x₀ (fderiv ℝ φ x₀)) < 0)
    (hL : ∀ q : V →L[ℝ] ℝ, q (G x₀ (fderiv ℝ φ x₀)) = 0 → q ≠ 0 → 0 < q (G x₀ q))
    (heq : ∀ᶠ x in 𝓝 x₀, |traceL V (G x ∘L fderiv ℝ (fderiv ℝ w) x)| ≤ C * (‖fderiv ℝ w x‖ + |w x|))
    (hdata : ∀ᶠ x in 𝓝 x₀, φ x = 0 → w x = 0 ∧ fderiv ℝ w x = 0) : w =ᶠ[𝓝 x₀] 0 := by
  have h1 := eventually_pos_imp_eq_zero hG hsymm hw hφ h0 htime hL heq hdata
  have e : fderiv ℝ (fun x ↦ -φ x) x₀ = -fderiv ℝ φ x₀ := fderiv_fun_neg
  have h2 := eventually_pos_imp_eq_zero (φ := fun x ↦ -φ x) hG hsymm hw hφ.neg (by simp [h0])
    (by rw [e]; simpa using htime) (by rw [e]; simpa using hL) heq (by simpa using hdata)
  filter_upwards [h1, h2, hdata] with x a1 a2 a3
  rcases lt_trichotomy (φ x) 0 with h | h | h
  · exact a2 (by linarith)
  · exact (a3 h).1
  · exact a1 h

end WaveUniqueness
