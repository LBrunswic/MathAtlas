import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A weighted energy inequality for second order operators

Programme target T-lor-linear-wave-uniqueness (`programme/roadmap.toml`). **No label is marked.** Pure analysis on a real normed space
`V` of finite dimension, namespace `WaveUniqueness`.

* `integral_traceL_fderiv_eq_zero`: the divergence of a C¹ field with compact support has integral zero.
* `current`, `traceL_fderiv_current`: the energy current of `G^{ij} ∂_i ∂_j` with the weight `e^{-λ s}`, and its divergence.
* `eq_zero_of_lt`: a C² function `u` with compact support vanishes where `s < δ`, if the current is coercive and
  `(G^{ij} ∂_i ∂_j u)² ≤ C (|du|² + u²)` where `s < δ`.

The divergence of the current has integral zero. Its main term is `-λ e^{-λ s}` times a form that is at least `c (|du|² + u²)`; for `λ` large it
absorbs the others, up to `E e^{-λ δ}` from the set `{s ≥ δ}`. So `∫ e^{λ (δ - s)} (|du|² + u²)` is bounded for `λ → ∞`. This is a Carleman
estimate for a first order multiplier; it uses no integral over a level set of `s`, no differentiation under the integral, no Grönwall.

## Hypothesis checklist (`eq_zero_of_lt`)

| energy estimate | here |
|---|---|
| `G^{ij}` C¹ and symmetric, `u` C² with compact support | ✓ carried; `G` and `s` on an open `U` that contains the support |
| `ds` and the multiplier `X` timelike, `G` Lorentzian | ⚠ weakened: only the coercivity `hpos` of the current; near a point it is `eventually_coercive` of `WaveUniqueness.Local` |
| a second order equation for `u` | ⚠ weakened: a bound of `G^{ij} ∂_i ∂_j u` by `u` and `du`, where `s < δ` |

## SCOPE (disclosed)

* The estimate itself, with its constants, is inside the proof of `eq_zero_of_lt`; only its consequence is stated.
* `u` is a real function; `X` is a constant field; finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module MeasureTheory
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace WaveUniqueness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The trace, and the divergence theorem for compactly supported fields -/

variable (V) in
/-- The trace of endomorphisms, as a continuous linear form. -/
def traceL : (V →L[ℝ] V) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.trace ℝ V) ∘ₗ (ContinuousLinearMap.coeLM ℝ : (V →L[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V)))

theorem traceL_apply (A : V →L[ℝ] V) : traceL V A = LinearMap.trace ℝ V (A : V →ₗ[ℝ] V) := rfl

@[simp] theorem traceL_smulRight (l : V →L[ℝ] ℝ) (v : V) : traceL V (l.smulRight v) = l v := by
  rw [traceL_apply]
  exact LinearMap.trace_smulRight (l : V →ₗ[ℝ] ℝ) v

theorem traceL_eq_sum (A : V →L[ℝ] V) :
    traceL V A = ∑ i, LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i) (A (finBasis ℝ V i)) := by
  rw [traceL_apply, LinearMap.trace_eq_matrix_trace ℝ (finBasis ℝ V), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- **The divergence theorem on the whole space**: the divergence of a C¹ field with compact support has integral zero. -/
theorem integral_traceL_fderiv_eq_zero [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    {H : V → V} (hH : ContDiff ℝ 1 H) (hc : HasCompactSupport H) : ∫ x, traceL V (fderiv ℝ H x) ∂μ = 0 := by
  have hd : Continuous (fderiv ℝ H) := hH.continuous_fderiv one_ne_zero
  have hcd : HasCompactSupport (fderiv ℝ H) := hc.fderiv ℝ
  simp only [traceL_eq_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    set l : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i)
    set e := finBasis ℝ V i
    have hg : ContDiff ℝ 1 (fun x ↦ l (H x)) := l.contDiff.comp hH
    have e1 : ∀ x, fderiv ℝ (fun x ↦ l (H x)) x e = l (fderiv ℝ H x e) := fun x ↦ by
      have : HasFDerivAt (fun x ↦ l (H x)) (l ∘L fderiv ℝ H x) x :=
        l.hasFDerivAt.comp x (hH.differentiable one_ne_zero x).hasFDerivAt
      rw [this.fderiv]; rfl
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := μ) (f := fun _ : V ↦ (1 : ℝ))
      (g := fun x ↦ l (H x)) (v := e) (by simp) ?_ ?_ (fun _ _ ↦ by fun_prop) (fun x _ ↦ hg.differentiable one_ne_zero x)
    · simpa [e1] using h
    · simp only [e1, one_mul]
      exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (hcd.comp_left (g := fun A : V →L[ℝ] V ↦ l (A e)) (by simp))
    · simp only [one_mul]
      exact Continuous.integrable_of_hasCompactSupport hg.continuous (hc.comp_left (map_zero l))
  · intro i _
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (hcd.comp_left (g := fun A : V →L[ℝ] V ↦
        LinearMap.toContinuousLinearMap ((finBasis ℝ V).coord i) (A (finBasis ℝ V i))) (by simp))

/-! ### The weighted energy current -/

/-- **The energy current** `e^{-λ s} (2 (X u) G(du) - (G(du, du) + u²) X)` of `u`, `G` a field of symmetric forms on the dual
(`G^{ij}`, read as maps from the dual to the space) and `X` a constant field, with the weight `e^{-λ s}`. -/
def current (G : V → (V →L[ℝ] ℝ) →L[ℝ] V) (X : V) (s : V → ℝ) (l : ℝ) (u : V → ℝ) (x : V) : V :=
  Real.exp (-l * s x) • ((2 * fderiv ℝ u x X) • G x (fderiv ℝ u x)
    - (fderiv ℝ u x (G x (fderiv ℝ u x)) + u x ^ 2) • X)

variable {G : V → (V →L[ℝ] ℝ) →L[ℝ] V} {X : V} {s u : V → ℝ} {l : ℝ} {x : V}

/-- **The divergence of the energy current**: the second derivatives of `u` enter only through `G^{ij} ∂_i ∂_j u`. -/
theorem traceL_fderiv_current (hG : DifferentiableAt ℝ G x) (hs : DifferentiableAt ℝ s x) (hu : ContDiffAt ℝ 2 u x)
    (hsymm : ∀ p q : V →L[ℝ] ℝ, p (G x q) = q (G x p)) :
    traceL V (fderiv ℝ (current G X s l u) x) = Real.exp (-l * s x) *
      (-l * (2 * fderiv ℝ u x X * fderiv ℝ s x (G x (fderiv ℝ u x))
          - (fderiv ℝ u x (G x (fderiv ℝ u x)) + u x ^ 2) * fderiv ℝ s x X)
        + 2 * fderiv ℝ u x X * traceL V (G x ∘L fderiv ℝ (fderiv ℝ u) x)
        + (2 * fderiv ℝ u x X * traceL V ((fderiv ℝ G x).flip (fderiv ℝ u x))
          - fderiv ℝ u x (fderiv ℝ G x X (fderiv ℝ u x)) - 2 * u x * fderiv ℝ u x X)) := by
  set p := fderiv ℝ u x with hp
  set D := fderiv ℝ (fderiv ℝ u) x with hD
  set σ := fderiv ℝ s x
  have hDs : ∀ v w, D v w = D w v := hu.isSymmSndFDerivAt (by simp)
  have h0 : HasFDerivAt u p x := (hu.differentiableAt two_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fderiv ℝ u) D x :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ G y (fderiv ℝ u y)) ((G x).comp D + (fderiv ℝ G x).flip p) x :=
    hG.hasFDerivAt.clm_apply h1
  have h3 : HasFDerivAt (fun y ↦ 2 * fderiv ℝ u y X) ((2 : ℝ) • D.flip X) x := by
    have := (h1.clm_apply (hasFDerivAt_const X x)).const_mul 2
    refine this.congr_fderiv ?_
    ext v; simp
  have h4 := h1.clm_apply h2
  have h5 := h4.add (h0.pow 2)
  have h6 : HasFDerivAt (fun y ↦ Real.exp (-l * s y)) (Real.exp (-l * s x) • (-l) • σ) x :=
    (hs.hasFDerivAt.const_mul (-l)).exp
  have h7 := h6.smul ((h3.smul h2).sub (h5.smul_const X))
  have h8 : fderiv ℝ (current G X s l u) x = _ := h7.fderiv
  rw [h8]
  simp only [map_add, map_smul, map_sub, traceL_smulRight, smul_eq_mul, smul_apply, add_apply, Pi.sub_apply, Pi.smul_apply',
    Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ← hp]
  have e1 : p (G x (D X)) = D X (G x p) := hsymm _ _
  have e2 : D (G x p) X = D X (G x p) := hDs _ _
  rw [e1, e2]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul]
  ring

/-! ### The vanishing theorem for a compactly supported function -/

/-- **Vanishing from the energy inequality.** `u` is C² with compact support in the open set `U`. If the current is coercive
(`hpos`), its lower order terms are bounded (`hM`), and `G^{ij} ∂_i ∂_j u` is bounded by `u` and `du` where `s < δ`, then `u = 0` where
`s < δ`. No sign of `s`, no geometry of its level sets. -/
theorem eq_zero_of_lt {U : Set V} (hU : IsOpen U) (hG : ContDiffOn ℝ 1 G U) (hs : ContDiffOn ℝ 1 s U)
    (hsymm : ∀ x ∈ U, ∀ p q : V →L[ℝ] ℝ, p (G x q) = q (G x p)) (hu : ContDiff ℝ 2 u) (hc : HasCompactSupport u)
    (hsU : tsupport u ⊆ U) {c M C δ : ℝ} (hc0 : 0 < c)
    (hpos : ∀ x ∈ U, ∀ (p : V →L[ℝ] ℝ) (a : ℝ), c * (‖p‖ ^ 2 + a ^ 2) ≤
      2 * p X * fderiv ℝ s x (G x p) - (p (G x p) + a ^ 2) * fderiv ℝ s x X)
    (hM : ∀ x ∈ U, ∀ (p : V →L[ℝ] ℝ) (a : ℝ), 2 * p X * traceL V ((fderiv ℝ G x).flip p)
      - p (fderiv ℝ G x X p) - 2 * a * p X ≤ M * (‖p‖ ^ 2 + a ^ 2))
    (hL : ∀ x ∈ tsupport u, δ ≤ s x ∨
      (traceL V (G x ∘L fderiv ℝ (fderiv ℝ u) x)) ^ 2 ≤ C * (‖fderiv ℝ u x‖ ^ 2 + u x ^ 2))
    (hx : s x < δ) : u x = 0 := by
  borelize V
  let μ : Measure V := Measure.addHaar
  have hdu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ u)) := hdu.continuous_fderiv one_ne_zero
  have hoff : ∀ y ∉ tsupport u, u =ᶠ[𝓝 y] 0 := fun y hy ↦ notMem_tsupport_iff_eventuallyEq.1 hy
  have hoff' : ∀ y ∉ tsupport u, fderiv ℝ u =ᶠ[𝓝 y] 0 := fun y hy ↦ by
    simpa using (hoff y hy).fderiv (𝕜 := ℝ)
  -- the square of `(du, u)`
  set q : V → ℝ := fun y ↦ ‖fderiv ℝ u y‖ ^ 2 + u y ^ 2 with hq
  have hqc : Continuous q := by have := hu.continuous; have := hdu.continuous; fun_prop
  have hq0 : ∀ y, 0 ≤ q y := fun y ↦ by positivity
  have hqs : ∀ y ∉ tsupport u, q y = 0 := fun y hy ↦ by
    simp [hq, (hoff y hy).eq_of_nhds, (hoff' y hy).eq_of_nhds]
  -- a bound of the operator on the support
  obtain ⟨E, hE⟩ : ∃ E, ∀ y ∈ tsupport u, (traceL V (G y ∘L fderiv ℝ (fderiv ℝ u) y)) ^ 2 ≤ E := by
    have h1 : ContinuousOn (fun y ↦ (traceL V (G y ∘L fderiv ℝ (fderiv ℝ u) y)) ^ 2) (tsupport u) := by
      have := hG.continuousOn.mono hsU
      exact ((traceL V).continuous.comp_continuousOn (this.clm_comp hd2.continuousOn)).pow 2
    obtain ⟨E, hE⟩ := (IsCompact.image_of_continuousOn hc h1).bddAbove
    exact ⟨E, fun y hy ↦ hE ⟨y, hy, rfl⟩⟩
  -- the currents
  have hJs : ∀ l, ∀ y ∉ tsupport u, current G X s l u =ᶠ[𝓝 y] 0 := fun l y hy ↦ by
    filter_upwards [hoff y hy, hoff' y hy] with z h1 h2
    simp [current, h1, h2]
  have hJ1 : ∀ l, ContDiff ℝ 1 (current G X s l u) := fun l ↦ contDiff_iff_contDiffAt.2 fun y ↦ by
    by_cases hy : y ∈ tsupport u
    · have g1 := hG.contDiffAt (hU.mem_nhds (hsU hy))
      have g2 := hs.contDiffAt (hU.mem_nhds (hsU hy))
      have g3 := hdu.contDiffAt (x := y)
      have g4 : ContDiffAt ℝ 1 u y := (hu.of_le (by norm_num)).contDiffAt
      have g5 := g1.clm_apply g3
      have g6 := g3.clm_apply g5
      have g7 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ u y X) y := g3.clm_apply contDiffAt_const
      exact ((contDiffAt_const.mul g2).exp).smul
        (((contDiffAt_const.mul g7).smul g5).sub ((g6.add (g4.pow 2)).smul contDiffAt_const))
    · exact contDiffAt_const.congr_of_eventuallyEq (hJs l y hy)
  have hJ2 : ∀ l, HasCompactSupport (current G X s l u) := fun l ↦
    hc.mono' fun y hy ↦ by
      by_contra h
      exact hy (hJs l y h).eq_of_nhds
  -- the weighted integrand
  have hw : ∀ l : ℝ, Continuous fun y ↦ Real.exp (l * (δ - s y)) * q y := fun l ↦ by
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    by_cases hy : y ∈ tsupport u
    · have g2 := (hs.continuousOn).continuousAt (hU.mem_nhds (hsU hy))
      have := hqc.continuousAt (x := y)
      fun_prop
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hy] with z hz
      rw [hqs z hz, mul_zero]
  have hwi : ∀ l : ℝ, Integrable (fun y ↦ Real.exp (l * (δ - s y)) * q y) μ := fun l ↦
    (hw l).integrable_of_hasCompactSupport (hc.mono' fun y hy ↦ by
      by_contra h
      exact hy (by simp [hqs y h]))
  -- the energy inequality
  set l₀ : ℝ := (M + ‖X‖ ^ 2 + |C| + 1) / c with hl₀
  have key : ∀ l, l₀ ≤ l → 0 ≤ l → ∫ y, Real.exp (l * (δ - s y)) * q y ∂μ ≤ |E| * μ.real (tsupport u) := fun l hl hl0 ↦ by
    have hl' : M + ‖X‖ ^ 2 + |C| + 1 ≤ l * c := (div_le_iff₀ hc0).1 hl
    have hpt : ∀ y, Real.exp (l * δ) * traceL V (fderiv ℝ (current G X s l u) y) ≤
        (tsupport u).indicator (fun _ ↦ |E|) y - Real.exp (l * (δ - s y)) * q y := fun y ↦ by
      by_cases hy : y ∈ tsupport u
      · have hyU := hU.mem_nhds (hsU hy)
        rw [indicator_of_mem hy, traceL_fderiv_current ((hG.contDiffAt hyU).differentiableAt one_ne_zero)
          ((hs.contDiffAt hyU).differentiableAt one_ne_zero) hu.contDiffAt (hsymm y (hsU hy)), ← mul_assoc, ← Real.exp_add,
          show l * δ + -l * s y = l * (δ - s y) by ring]
        set p := fderiv ℝ u y
        set L := traceL V (G y ∘L fderiv ℝ (fderiv ℝ u) y)
        have b1 := mul_le_mul_of_nonneg_left (hpos y (hsU hy) p (u y)) hl0
        have b2 := hM y (hsU hy) p (u y)
        have b3 : 2 * p X * L ≤ ‖X‖ ^ 2 * q y + L ^ 2 := by
          have h1 : (p X) ^ 2 ≤ ‖X‖ ^ 2 * ‖p‖ ^ 2 := by
            have := p.le_opNorm X
            rw [← mul_pow, ← sq_abs (p X), ← Real.norm_eq_abs, mul_comm ‖X‖]
            gcongr
          have h2 : 0 ≤ ‖X‖ ^ 2 * u y ^ 2 := by positivity
          simp only [hq]
          nlinarith [sq_nonneg (p X - L)]
        have b4 : ∀ T, L ^ 2 ≤ |C| * q y + T → -l * (2 * p X * fderiv ℝ s y (G y p) - (p (G y p) + u y ^ 2) * fderiv ℝ s y X)
            + 2 * p X * L + (2 * p X * traceL V ((fderiv ℝ G y).flip p) - p (fderiv ℝ G y X p) - 2 * u y * p X)
            ≤ T - q y := fun T hT ↦ by
          have h1 := mul_le_mul_of_nonneg_right hl' (hq0 y)
          have h2 : q y = ‖p‖ ^ 2 + u y ^ 2 := rfl
          rw [← h2] at b1 b2
          nlinarith
        rcases hL y hy with h | h
        · have h1 := b4 |E| ((hE y hy).trans ((le_abs_self E).trans
            (le_add_of_nonneg_left (mul_nonneg (abs_nonneg C) (hq0 y)))))
          have h2 : Real.exp (l * (δ - s y)) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hl0 (by linarith))
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * (δ - s y))).le
          have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg E)
          linarith
        · have h1 := b4 0 (by rw [add_zero]; exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (hq0 y)))
          have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (l * (δ - s y))).le
          have := abs_nonneg E
          linarith
      · rw [indicator_of_notMem hy, hqs y hy, (hJs l y hy).fderiv_eq]
        simp
    have hJi : Integrable (fun y ↦ traceL V (fderiv ℝ (current G X s l u) y)) μ :=
      Continuous.integrable_of_hasCompactSupport ((traceL V).continuous.comp ((hJ1 l).continuous_fderiv one_ne_zero))
        (((hJ2 l).fderiv ℝ).comp_left (map_zero _))
    have hEi : Integrable ((tsupport u).indicator fun _ ↦ |E|) μ :=
      (integrable_indicator_iff (isClosed_tsupport u).measurableSet).2
        (integrableOn_const (IsCompact.measure_lt_top hc).ne)
    have h1 := integral_mono (hJi.const_mul (Real.exp (l * δ))) (hEi.sub (hwi l)) hpt
    simp only [Pi.sub_apply] at h1
    rw [integral_const_mul, integral_traceL_fderiv_eq_zero μ (hJ1 l) (hJ2 l), mul_zero, integral_sub hEi (hwi l),
      integral_indicator (isClosed_tsupport u).measurableSet, setIntegral_const, smul_eq_mul] at h1
    linarith
  -- `λ → ∞`
  by_contra hux
  have hxs : x ∈ tsupport u := subset_tsupport u hux
  have hqx : 0 < q x := by have := sq_pos_of_ne_zero hux; simp only [hq]; positivity
  set η := min (q x) (δ - s x) / 2 with hη
  have hη0 : 0 < η := by have := lt_min hqx (sub_pos.2 hx); positivity
  have hev : ∀ᶠ y in 𝓝 x, η ≤ q y ∧ η ≤ δ - s y := by
    have g2 : ContinuousAt s x := (hs.continuousOn).continuousAt (hU.mem_nhds (hsU hxs))
    have h1 : η < q x := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_left _ _)
    have h2 : η < δ - s x := (half_lt_self (lt_min hqx (sub_pos.2 hx))).trans_le (min_le_right _ _)
    exact ((hqc.continuousAt.eventually_const_lt h1).mono fun _ ↦ le_of_lt).and
      (((continuousAt_const.sub g2).eventually_const_lt h2).mono fun _ ↦ le_of_lt)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hm : 0 < μ.real (Metric.ball x r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
  have hlow : ∀ l : ℝ, 0 ≤ l → (l * η + 1) * η * μ.real (Metric.ball x r) ≤ ∫ y, Real.exp (l * (δ - s y)) * q y ∂μ :=
    fun l hl ↦ by
      have h1 : ∫ y in Metric.ball x r, (l * η + 1) * η ∂μ ≤ ∫ y in Metric.ball x r, Real.exp (l * (δ - s y)) * q y ∂μ := by
        refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hwi l).integrableOn measurableSet_ball
          fun y hy ↦ ?_
        have h2 : l * η + 1 ≤ Real.exp (l * (δ - s y)) :=
          (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hB y hy).2 hl))
        exact mul_le_mul h2 (hB y hy).1 hη0.le (Real.exp_pos _).le
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h1
      exact h1.trans (setIntegral_le_integral (hwi l) (Eventually.of_forall fun y ↦
        mul_nonneg (Real.exp_pos _).le (hq0 y)))
  set A := |E| * μ.real (tsupport u)
  set m := μ.real (Metric.ball x r)
  have hA : 0 ≤ A := by positivity
  have hd : 0 < η * η * m := by positivity
  set l₁ := max l₀ 0 + A / (η * η * m)
  have hl1 : 0 ≤ l₁ := by positivity
  have h1 := (hlow l₁ hl1).trans (key l₁ ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) hl1)
  have h2 : A ≤ l₁ * (η * η * m) := by
    have : A / (η * η * m) * (η * η * m) = A := div_mul_cancel₀ _ hd.ne'
    have h3 : 0 ≤ max l₀ 0 * (η * η * m) := by positivity
    simp only [l₁, add_mul]; linarith
  have h3 : 0 < η * m := by positivity
  nlinarith

end WaveUniqueness
