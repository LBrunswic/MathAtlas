import Lorentz.BornInfeldCausal.MinkowskiLevels
import Lorentz.BornInfeldCausal.Solution
import Causal.OpenSetDictionary

/-!
# The causality of a Born–Infeld solution: ERS 1802.03020, Lemmas 3.29, 3.31 and 3.39

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/labeled/ghd_02_19.tex` (same line numbers as `legacy/orig`).

* **`erslem:lemma_orientation`** — Lemma 3.29, `:349–352`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_29`.
* **`erslem:glob_hyp_lemma`** — Lemma 3.31, `:367–370`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_31`.
* **`erslem:solution_theorem_global_theorem`** — Lemma 3.39, `:426–428`: `Lorentz.Quasilinear.BornInfeld.IsProfile.ers_lemma_3_39`.

> Consider a Born-Infeld solution constructed as in Theorem \ref{diffeo_theorem}. In the subluminal case, $\partial/\partial \rho$ is past-directed and
> $\partial/\partial \sigma$ is future-directed w.r.t. $g$. In the superluminal case, if $\Phi_1'(\rho)^2 \Phi_2'(\sigma)^2 < 1$ then $\partial/\partial
> \rho$ and $\partial/\partial \sigma$ are both future directed whereas if $\Phi_1'(\rho)^2 \Phi_2'(\sigma)^2 > 1$ then they are both past-directed. In
> either case the spacetime $(U,g)$ is stably causal.
> (Lemma 3.29)

> Consider a Born-Infeld solution constructed as in Theorem \ref{diffeo_theorem}. Then $(U,g)$ is globally hyperbolic with Cauchy surface $S$ if, and only
> if, $(V,\hat{m})$ is globally hyperbolic with Cauchy surface $\Sigma=\Psi^{-1}(S)$, where $\hat{m} = c d\rho d\sigma$.
> (Lemma 3.31)

> The solution of Theorem \ref{global_theorem} is globally hyperbolic.
> (Lemma 3.39)

* The time functions of the proof of 3.29: `isTemporal_fst` (`x⁰`, `c > 0`), `isTemporal_add` (`±(ρ + σ)`, `c < 0`).
* The Cauchy surfaces of the proof of 3.39: `x⁰ = t` for `c > 0`, `ρ + σ = t` for `c < 0`, for every `t`; they are in the conclusion of `ers_lemma_3_39`.
* `flat_globallyHyperbolic_iff`, `flat_isCauchySurface_iff`: `(V, m̂)` as an open set of the Minkowski plane.

## Hypothesis checklist

| paper | here |
|---|---|
| a solution constructed as in Theorem 3.22 | ✓ `IsProfile Φ₁ Φ₂`, `IsDiffeoOn (hodograph Φ₁ Φ₂) V U`, `IsHodographSolution Φ₁ Φ₂ V Φ` |
| `V` connected | ⚠ weakened: preconnected |
| `c = 1` or `c = -1` | ⚠ weakened: every `c > 0`, every `c < 0` |
| 3.29: `Φ₁'²Φ₂'² < 1`, or `> 1` | ⚠ weakened: at the point where the vectors are taken |
| 3.29: the time orientation of `(U, g)` | ✓ `IsStandard`: `x⁰` increases (`c > 0`), `∂/∂x¹` is future-directed (`c < 0`) |
| 3.31, 3.39: the time orientations | ⚠ weakened: any, of `g` and of `m̂` |
| 3.35: the integrals converge for `ρ → -∞` and `σ → ∞` | ⚠ weakened: not used |

## SCOPE (disclosed)

* **« Past-directed »**: future-directed for the opposite time orientation, `τ.reverse`. The vectors are null, `IsProfile.dRho_dSigma_null`.
* **« Stably causal »** is not defined in the paper. Both readings are in the conclusion of 3.29: the definition by wider cones, `Metric.IsStablyCausal`, with
  a smooth wider metric; and the time function, `Causal.Causality.HasTimeFunction`, strictly increasing along `≤` (OQ-57 (d), DEC-162).
* **« Cauchy surface »** is not defined in the paper. Both notions are in the conclusions of 3.31 and 3.39: ETT's (`IsCauchySurface`, all inextensible causal
  curves), and the one of the inextendible timelike curves, piecewise smooth (`IsTimelikeCauchyOn ∞ ⊤`). So no mark depends on OQ-114 or OQ-184. No hypothesis on `S`: only
  `S ∩ U` counts. If a Cauchy surface is asked to be a hypersurface, that is kept by the diffeomorphism `Ψ`; it is not in the statement. The reading by
  timelike curves without corners is not stated either.
* « Globally hyperbolic » is ETT's, equivalent to O'Neill's for these metrics (`TimeOrientation.globallyHyperbolic_iff_oNeill`).
* The proof of 3.39 (`:430`) deduces « Cauchy » from « global time function », in a remark on which the lemma does not rest. This does not suffice in general; here the level sets are Cauchy because
  `x⁰ ∘ Ψ` differs from the time of `(ℝ², m̂)` by a function that is bounded below, and bounded above on each causal past.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {Φ₁ Φ₂ : ℝ → ℝ} {V U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {c : ℝ}

namespace IsProfile

variable {h : IsProfile Φ₁ Φ₂} {hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U} {hΦ : IsHodographSolution Φ₁ Φ₂ V Φ} {hc : c ≠ 0}
  {τ : TimeOrientation (h.solutionMetric hd hΦ hc)}

/-! ### Lemma 3.29: the time functions -/

/-- **`x⁰` is a global time function of `(U, g)` in the subluminal case** (`ghd_02_19.tex:354`). -/
theorem isTemporal_fst (hτ : h.IsStandard hd hΦ hc τ) (hc' : 0 < c) : τ.IsTemporal fun x : inMink U ↦ x.1.1 := by
  refine ⟨contDiff_fst.contMDiff.comp contMDiff_subtype_val, fun x v hv ↦ ?_⟩
  have h1 := mfderiv_comp_opens_val (x := x) (f := (Prod.fst : ℝ × ℝ → ℝ)) (differentiable_fst x.1).mdifferentiableAt v
  rw [mfderiv_eq_fderiv, fderiv_fst] at h1
  exact ((hτ.isFutureCausal_iff_sub hc' hv.1).1 hv).trans_eq h1.symm

/-- The function `s (ρ + σ)` on `U`. -/
def addTime (h : IsProfile Φ₁ Φ₂) (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (s : ℝ) (x : inMink U) : ℝ :=
  s * (((h.hodographDiffeo hd).symm x).1.1 + ((h.hodographDiffeo hd).symm x).1.2)

theorem contMDiff_addTime (h : IsProfile Φ₁ Φ₂) (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (s : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (addTime h hd s) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ ↦ s * (p.1 + p.2) := contDiff_const.mul (contDiff_fst.add contDiff_snd)
  exact h1.contMDiff.comp (contMDiff_subtype_val.comp (h.hodographDiffeo hd).symm.contMDiff)

/-- **`s (ρ + σ)` is a global time function of `(U, g)` in the superluminal case**, `s = 1` when `Φ₁'²Φ₂'² < 1` on `V` and `s = -1` when
`Φ₁'²Φ₂'² > 1` (`ghd_02_19.tex:360`). -/
theorem isTemporal_add (hτ : h.IsStandard hd hΦ hc τ) (hc' : c < 0) {s : ℝ}
    (hs : ∀ p ∈ V, 0 < s * (1 - deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2)) : τ.IsTemporal (addTime h hd s) := by
  refine ⟨(contMDiff_addTime h hd s).of_le (by simp), fun x v hv ↦ ?_⟩
  obtain ⟨p, rfl⟩ := (h.hodographDiffeo hd).surjective x
  -- `v = dΨ(w)`
  obtain ⟨w, hw⟩ : ∃ w : ℝ × ℝ, fderiv ℝ (hodographPt Φ₁ Φ₂) p w = v := by
    refine ⟨(jacEquiv (h.jacobian_ne_zero hd p.2)).symm (nullCoord v), ?_⟩
    rw [h.fderiv_hodographPt]
    change nullCoord.symm (jacEquiv (h.jacobian_ne_zero hd p.2) ((jacEquiv (h.jacobian_ne_zero hd p.2)).symm (nullCoord v))) = v
    rw [ContinuousLinearEquiv.apply_symm_apply, nullCoord.symm_apply_apply]
  subst hw
  have h1 := (hτ.isFutureCausal_fderiv_iff hc' p hv.1).1 hv
  -- `w` is causal for `m̂`
  have h2 : 0 ≤ w.1 * w.2 := by
    have h3 : (h.solutionMetric hd hΦ hc).form (h.hodographDiffeo hd p) (fderiv ℝ (hodographPt Φ₁ Φ₂) p w)
      (fderiv ℝ (hodographPt Φ₁ Φ₂) p w) ≤ 0 := hv.1.2
    rw [h.solutionMetric_apply hd hΦ hc p, mhat_self] at h3
    have h4 := sq_pos_of_ne_zero (h.one_sub_ne_zero hd p.2).2
    by_contra hn
    have := mul_pos h4 (mul_pos_of_neg_of_neg hc' (not_le.1 hn))
    linarith
  -- the derivative of `s (ρ + σ)`
  have h5 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (addTime h hd s) (h.hodographDiffeo hd p) (fderiv ℝ (hodographPt Φ₁ Φ₂) p w) : ℝ) =
      s * (w.1 + w.2) := by
    have h6 := mfderiv_comp p ((contMDiff_addTime h hd s).mdifferentiable (by simp) (h.hodographDiffeo hd p))
      ((h.hodographDiffeo hd).contMDiff.mdifferentiable (by simp) p)
    have h7 : addTime h hd s ∘ h.hodographDiffeo hd = fun q : V ↦ s * (q.1.1 + q.1.2) := funext fun q ↦ by
      simp [addTime]
    rw [h7] at h6
    have h8 : HasFDerivAt (fun q : ℝ × ℝ ↦ s * (q.1 + q.2)) (s • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) p.1 :=
      (hasFDerivAt_fst.add hasFDerivAt_snd).const_mul s
    have h9 := mfderiv_comp_opens_val (x := p) (f := fun q : ℝ × ℝ ↦ s * (q.1 + q.2)) h8.differentiableAt.mdifferentiableAt w
    rw [mfderiv_eq_fderiv, h8.fderiv] at h9
    have h10 := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ ↦ A w) h6
    have h11 := (h10.symm.trans h9 : (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (addTime h hd s) (h.hodographDiffeo hd p)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (h.hodographDiffeo hd) p w : ℝ × ℝ) : ℝ) = _)
    have h12 := congrArg (fun u : ℝ × ℝ ↦ (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (addTime h hd s) (h.hodographDiffeo hd p) : (ℝ × ℝ) →L[ℝ] ℝ) u)
      (h.mfderiv_hodographDiffeo hd p w)
    exact h12.symm.trans (h11.trans rfl)
  refine lt_of_lt_of_eq ?_ h5.symm
  have h6 := hs p p.2
  have hA : 0 < 1 + deriv Φ₁ p.1.1 ^ 2 := by positivity
  have hB : 0 < 1 + deriv Φ₂ p.1.2 ^ 2 := by positivity
  generalize 1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 = D at h1 h6
  generalize 1 + deriv Φ₁ p.1.1 ^ 2 = A at h1 hA
  generalize 1 + deriv Φ₂ p.1.2 ^ 2 = B at h1 hB
  have h7 : 0 < A * (s * w.1) + B * (s * w.2) := by
    have h8 : 0 < D ^ 2 * (A * (s * w.1) + B * (s * w.2)) := by
      have := mul_pos h6 h1
      calc _ < _ := this
        _ = _ := by ring
    exact pos_of_mul_pos_right h8 (sq_nonneg D)
  have h8 : 0 ≤ (s * w.1) * (s * w.2) := by nlinarith [mul_nonneg (sq_nonneg s) h2]
  rw [mul_add]
  by_contra hn
  have hn := not_lt.1 hn
  have h9 : s * w.1 ≤ 0 ∧ s * w.2 ≤ 0 := by
    constructor <;> by_contra! hc <;> nlinarith
  nlinarith [mul_nonneg hA.le (neg_nonneg.2 h9.1), mul_nonneg hB.le (neg_nonneg.2 h9.2)]

/-- **ERS Lemma 3.29** (`ghd_02_19.tex:349–352`), for the time orientation of the paper. In the subluminal case, `c > 0`, `∂/∂ρ` is past-directed and
`∂/∂σ` future-directed. In the superluminal case, `c < 0`, at a point of `V` where `Φ₁'²Φ₂'² < 1` both are future-directed, and where
`Φ₁'²Φ₂'² > 1` both are past-directed. In both cases `(U, g)` is stably causal, in the sense of a smooth metric with wider cones and in the sense of a
time function. -/
theorem ers_lemma_3_29 (hV : IsPreconnected (V : Set (ℝ × ℝ))) (hτ : h.IsStandard hd hΦ hc τ) :
    (0 < c → ∀ p : V, τ.reverse.IsFutureCausal (x := h.hodographDiffeo hd p) (dRho Φ₁ Φ₂ p) ∧
      τ.IsFutureCausal (x := h.hodographDiffeo hd p) (dSigma Φ₁ Φ₂ p)) ∧
    (c < 0 → ∀ p : V,
      (deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 < 1 → τ.IsFutureCausal (x := h.hodographDiffeo hd p) (dRho Φ₁ Φ₂ p) ∧
        τ.IsFutureCausal (x := h.hodographDiffeo hd p) (dSigma Φ₁ Φ₂ p)) ∧
      (1 < deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 → τ.reverse.IsFutureCausal (x := h.hodographDiffeo hd p) (dRho Φ₁ Φ₂ p) ∧
        τ.reverse.IsFutureCausal (x := h.hodographDiffeo hd p) (dSigma Φ₁ Φ₂ p))) ∧
    (h.solutionMetric hd hΦ hc).IsStablyCausal ∞ ∧ τ.causality.HasTimeFunction := by
  have hcr : ∀ p : V, (h.solutionMetric hd hΦ hc).IsCausalVector (x := h.hodographDiffeo hd p) (dRho Φ₁ Φ₂ p) := fun p ↦
    ⟨(h.dRho_dSigma_null hd hΦ hc p).1.2, (h.dRho_dSigma_null hd hΦ hc p).1.1.le⟩
  have hcs : ∀ p : V, (h.solutionMetric hd hΦ hc).IsCausalVector (x := h.hodographDiffeo hd p) (dSigma Φ₁ Φ₂ p) := fun p ↦
    ⟨(h.dRho_dSigma_null hd hΦ hc p).2.2, (h.dRho_dSigma_null hd hΦ hc p).2.1.le⟩
  -- a causal vector that is not future-directed is past-directed
  have hrev : ∀ {x : inMink U} {v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x}, (h.solutionMetric hd hΦ hc).IsCausalVector v → ¬ τ.IsFutureCausal v →
      τ.reverse.IsFutureCausal v := fun {x v} hv hn ↦ by
    have h1 : 0 < (h.solutionMetric hd hΦ hc).val x (τ.field x) v :=
      lt_of_le_of_ne (not_lt.1 fun h' ↦ hn ⟨hv, h'⟩) (τ.val_field_ne_zero hv).symm
    exact ⟨hv, by simpa [TimeOrientation.reverse] using h1⟩
  refine ⟨fun hc' p ↦ ⟨hrev (hcr p) fun H ↦ ?_, (hτ.isFutureCausal_iff_sub hc' (hcs p)).2 ?_⟩, fun hc' p ↦ ?_, ?_⟩
  · have h1 : 0 < (dRho Φ₁ Φ₂ p).1 := (hτ.isFutureCausal_iff_sub hc' (hcr p)).1 H
    rw [(h.dRho_dSigma_fst p).1] at h1
    linarith [sq_nonneg (deriv Φ₁ p.1.1)]
  · rw [(h.dRho_dSigma_fst p).2]; positivity
  · have h1 : 0 < 1 + deriv Φ₁ p.1.1 ^ 2 := by positivity
    have h2 : 0 < 1 + deriv Φ₂ p.1.2 ^ 2 := by positivity
    have h3 := hτ.isFutureCausal_fderiv_iff hc' p (w := (1, 0)) (hcr p)
    have h4 := hτ.isFutureCausal_fderiv_iff hc' p (w := (0, 1)) (hcs p)
    simp only [mul_one, mul_zero, add_zero, zero_add] at h3 h4
    refine ⟨fun hlt ↦ ⟨h3.2 (mul_pos (by linarith) h1), h4.2 (mul_pos (by linarith) h2)⟩, fun hgt ↦
      ⟨hrev (hcr p) fun H ↦ ?_, hrev (hcs p) fun H ↦ ?_⟩⟩
    · have := h3.1 H
      have := mul_neg_of_neg_of_pos (by linarith : 1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 < 0) h1
      linarith
    · have := h4.1 H
      have := mul_neg_of_neg_of_pos (by linarith : 1 - deriv Φ₁ p.1.1 ^ 2 * deriv Φ₂ p.1.2 ^ 2 < 0) h2
      linarith
  · obtain ⟨T, hT, hT'⟩ : ∃ T : inMink U → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ T ∧ τ.IsTemporal T := by
      rcases lt_or_gt_of_ne hc with hc' | hc'
      · rcases h.ers_lemma_3_23 hV hd with h1 | h1
        · exact ⟨_, contMDiff_addTime h hd 1, isTemporal_add hτ hc' fun p hp ↦ by linarith [h1 p hp]⟩
        · exact ⟨_, contMDiff_addTime h hd (-1), isTemporal_add hτ hc' fun p hp ↦ by linarith [h1 p hp]⟩
      · exact ⟨_, contDiff_fst.contMDiff.comp contMDiff_subtype_val, isTemporal_fst hτ hc'⟩
    exact ⟨Metric.isStablyCausal_of_isTemporal (h.solutionMetric_isCkMetric hd hΦ hc) hT hT', hT'.hasTimeFunction⟩

/-! ### Lemma 3.31 -/

/-- **The three invariances behind Lemma 3.31**, for any time orientations `τ` of `(U, g)` and `σ` of `(V, m̂)`: global hyperbolicity, ETT's Cauchy
surfaces, and the Cauchy surfaces of the timelike curves, piecewise smooth. -/
theorem causal_properties_iff (hV : IsPreconnected (V : Set (ℝ × ℝ))) (τ : TimeOrientation (h.solutionMetric hd hΦ hc))
    (σ : TimeOrientation (flatMetric hc V)) (S : Set (ℝ × ℝ)) :
    (τ.causality.GloballyHyperbolic ↔ σ.causality.GloballyHyperbolic) ∧
    (τ.causality.IsCauchySurface (Subtype.val ⁻¹' S) ↔ σ.causality.IsCauchySurface {p : V | hodographPt Φ₁ Φ₂ p ∈ S}) ∧
    (τ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' S) ↔ σ.IsTimelikeCauchyOn ∞ ⊤ {p : V | hodographPt Φ₁ Φ₂ p ∈ S}) := by
  haveI : PreconnectedSpace V := Subtype.preconnectedSpace hV
  have h1 := h.isConformalMap_hodographDiffeo hd hΦ hc
  exact ⟨h1.globallyHyperbolic_iff_of_diffeomorph σ τ (by simp), h1.isCauchySurface_iff_of_diffeomorph σ τ (by simp),
    h1.isTimelikeCauchyOn_iff_of_diffeomorph σ τ (by simp)⟩

/-- **ERS Lemma 3.31** (`ghd_02_19.tex:367–370`): `(U, g)` is globally hyperbolic with Cauchy surface `S` if and only if `(V, m̂)`, `m̂ = c dρ dσ`, is
globally hyperbolic with Cauchy surface `Ψ⁻¹(S)`; for ETT's Cauchy surfaces, and for those of the inextendible timelike curves. -/
theorem ers_lemma_3_31 (hV : IsPreconnected (V : Set (ℝ × ℝ))) (τ : TimeOrientation (h.solutionMetric hd hΦ hc))
    (σ : TimeOrientation (flatMetric hc V)) (S : Set (ℝ × ℝ)) :
    (τ.causality.GloballyHyperbolic ∧ τ.causality.IsCauchySurface (Subtype.val ⁻¹' S) ↔
      σ.causality.GloballyHyperbolic ∧ σ.causality.IsCauchySurface {p : V | hodographPt Φ₁ Φ₂ p ∈ S}) ∧
    (τ.causality.GloballyHyperbolic ∧ τ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' S) ↔
      σ.causality.GloballyHyperbolic ∧ σ.IsTimelikeCauchyOn ∞ ⊤ {p : V | hodographPt Φ₁ Φ₂ p ∈ S}) := by
  obtain ⟨h1, h2, h3⟩ := causal_properties_iff hV τ σ S
  exact ⟨and_congr h1 h2, and_congr h1 h3⟩

end IsProfile

/-! ### `(V, m̂)` as an open set of the Minkowski plane -/

/-- The open set `L⁻¹(V)`. -/
def linPreimage (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (V : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ) := ⟨L ⁻¹' V, V.isOpen.preimage L.continuous⟩

/-- A linear isomorphism as a diffeomorphism `L⁻¹(V) → V`. -/
def linDiffeo (L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) (V : Opens (ℝ × ℝ)) : linPreimage L V ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ V where
  toFun x := ⟨L x, x.2⟩
  invFun p := ⟨L.symm p, by change L (L.symm p) ∈ V; rw [L.apply_symm_apply]; exact p.2⟩
  left_inv x := Subtype.ext (L.symm_apply_apply x.1)
  right_inv p := Subtype.ext (L.apply_symm_apply p.1)
  contMDiff_toFun _ := contMDiffAt_opens_val_comp_iff.1 (contMDiffAt_subtype_iff.2 L.contDiff.contMDiff.contMDiffAt)
  contMDiff_invFun _ := contMDiffAt_opens_val_comp_iff.1 (contMDiffAt_subtype_iff.2 L.symm.contDiff.contMDiff.contMDiffAt)

theorem linDiffeo_isConformalMap (hc : c ≠ 0) {L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hL : ∀ v w, mhat c (L v) (L w) = r * minkowskiForm ℝ v w) (V : Opens (ℝ × ℝ)) :
    ((minkowski ℝ).restrict (linPreimage L V)).IsConformalMap (flatMetric hc V) (linDiffeo L V) := by
  refine ⟨(linDiffeo L V).contMDiff.of_le (by simp), fun x ↦ ⟨r, hr, fun v w ↦ ?_⟩⟩
  have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (linDiffeo L V) x v : ℝ × ℝ) = L v := fun v ↦ by
    have h1 := mfderiv_opens_val_comp ((linDiffeo L V).contMDiff.mdifferentiable (by simp) x) v
    have h2 := mfderiv_comp_opens_val (x := x) (f := L) L.differentiableAt.mdifferentiableAt v
    rw [mfderiv_eq_fderiv, L.fderiv] at h2
    exact h1.symm.trans h2
  change mhat c (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (linDiffeo L V) x v : ℝ × ℝ)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (linDiffeo L V) x w : ℝ × ℝ) = r * minkowskiForm ℝ v w
  rw [key, key, hL]

section Flat

variable (hc : c ≠ 0) {L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hL : ∀ v w, mhat c (L v) (L w) = r * minkowskiForm ℝ v w)
  (hV : IsPreconnected (V : Set (ℝ × ℝ))) (σ : TimeOrientation (flatMetric hc V))
include hr hL hV

/-- **`(V, m̂)` is globally hyperbolic if and only if `L⁻¹(V)` is, in the Minkowski plane**, `L` a linear map with `L^* m̂ = r m`, `r > 0`. -/
theorem flat_globallyHyperbolic_iff :
    σ.causality.GloballyHyperbolic ↔ (minkowskiTime ℝ).causality.GloballyHyperbolicOn (linPreimage L V) := by
  haveI : PreconnectedSpace (linPreimage L V) := Subtype.preconnectedSpace (L.toHomeomorph.isPreconnected_preimage.2 hV)
  rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype, ← TimeOrientation.restrict_causality]
  exact (linDiffeo_isConformalMap hc hr hL V).globallyHyperbolic_iff_of_diffeomorph _ σ (by simp)

/-- The Cauchy surfaces of `(V, m̂)`, in the Minkowski plane. -/
theorem flat_isCauchySurface_iff (S : Set (ℝ × ℝ)) :
    σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) ↔ (minkowskiTime ℝ).causality.IsCauchySurfaceOn (linPreimage L V) (L ⁻¹' S) := by
  haveI : PreconnectedSpace (linPreimage L V) := Subtype.preconnectedSpace (L.toHomeomorph.isPreconnected_preimage.2 hV)
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype, ← TimeOrientation.restrict_causality]
  exact (linDiffeo_isConformalMap hc hr hL V).isCauchySurface_iff_of_diffeomorph _ σ (by simp)

end Flat

/-- For `c > 0`, `ρ = x - t`, `σ = x + t` make `m̂` a multiple of `-dt² + dx²` (`ghd_02_19.tex:489–497`). -/
theorem mhat_nullCoord (c : ℝ) (v w : ℝ × ℝ) : mhat c (nullCoord v) (nullCoord w) = c * minkowskiForm ℝ v w := by
  rw [← minkC_eq_mhat]; rfl

/-- The coordinates `ρ = t - x`, `σ = t + x`, for `c < 0`. -/
def nullCoordSwap : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans nullCoord

@[simp] theorem nullCoordSwap_apply (y : ℝ × ℝ) : nullCoordSwap y = (y.1 - y.2, y.1 + y.2) := rfl

theorem mhat_nullCoordSwap (c : ℝ) (v w : ℝ × ℝ) : mhat c (nullCoordSwap v) (nullCoordSwap w) = -c * minkowskiForm ℝ v w := by
  simp only [mhat_apply, nullCoordSwap_apply, minkowskiForm_apply, RCLike.inner_apply, conj_trivial]; ring

namespace IsProfile

variable {h : IsProfile Φ₁ Φ₂} {hΦ : IsHodographSolution Φ₁ Φ₂ ⊤ Φ} {hc : c ≠ 0}

/-! ### Lemma 3.39 -/

/-- `x⁰ ∘ Ψ` in the coordinates `ρ = x - t`, `σ = x + t`: it is `t` plus a function that is nonnegative and nondecreasing along `≤`. -/
theorem fst_hodographPt_nullCoord (y : ℝ × ℝ) : (hodographPt Φ₁ Φ₂ (nullCoord y)).1 =
    y.1 + ((∫ x in Ioi (y.2 - y.1), deriv Φ₁ x ^ 2) + ∫ x in Iic (y.2 + y.1), deriv Φ₂ x ^ 2) / 2 := by
  simp only [hodographPt, nullCoord_symm_apply, hodograph, nullCoord_apply]; ring

/-- **ERS Lemma 3.39** (`ghd_02_19.tex:426–428`): the solution of Theorem 3.35 is globally hyperbolic, for every time orientation. Its Cauchy surfaces are
those of the paper's proof (`:430`): for `c > 0` the lines `x⁰ = t`, for `c < 0` the curves `ρ + σ = t`, for every `t`; for ETT's notion and for the
inextendible timelike curves. -/
theorem ers_lemma_3_39 (hlt : ∀ ρ σ, deriv Φ₁ ρ ^ 2 * deriv Φ₂ σ ^ 2 < 1)
    (τ : TimeOrientation (h.solutionMetric (h.isDiffeoOn_top hlt) hΦ hc)) :
    τ.causality.GloballyHyperbolic ∧
    (0 < c → ∀ t : ℝ, τ.causality.IsCauchySurface {x | x.1.1 = t} ∧ τ.IsTimelikeCauchyOn ∞ ⊤ {x | x.1.1 = t}) ∧
    (c < 0 → ∀ t : ℝ, τ.causality.IsCauchySurface {x | ∃ p : ℝ × ℝ, hodographPt Φ₁ Φ₂ p = x ∧ p.1 + p.2 = t} ∧
      τ.IsTimelikeCauchyOn ∞ ⊤ {x | ∃ p : ℝ × ℝ, hodographPt Φ₁ Φ₂ p = x ∧ p.1 + p.2 = t}) := by
  have hV : IsPreconnected ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) := isPreconnected_univ
  have hP := causal_properties_iff hV τ (flatTime hc ⊤)
  -- ETT's Cauchy surfaces are Cauchy for the timelike curves
  have hT : ∀ S : Set (ℝ × ℝ), τ.causality.IsCauchySurface (Subtype.val ⁻¹' S) →
      τ.causality.IsCauchySurface (Subtype.val ⁻¹' S) ∧ τ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' S) := fun S hS ↦
    ⟨hS, TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) hS⟩
  refine ⟨(hP univ).1.2 ?_, fun hc' t ↦ hT {x | x.1 = t} ((hP _).2.1.2 ?_),
    fun hc' t ↦ hT {x | ∃ p : ℝ × ℝ, hodographPt Φ₁ Φ₂ p = x ∧ p.1 + p.2 = t} ((hP _).2.1.2 ?_)⟩
  · rcases lt_or_gt_of_ne hc with hc' | hc'
    · exact (flat_globallyHyperbolic_iff hc (neg_pos.2 hc') (mhat_nullCoordSwap c) hV _).2 minkowskiTime_globallyHyperbolic
    · exact (flat_globallyHyperbolic_iff hc hc' (mhat_nullCoord c) hV _).2 minkowskiTime_globallyHyperbolic
  · refine (flat_isCauchySurface_iff hc hc' (mhat_nullCoord c) hV _ {p | (hodographPt Φ₁ Φ₂ p).1 = t}).2 ?_
    set I₁ : ℝ → ℝ := fun ρ ↦ ∫ x in Ioi ρ, deriv Φ₁ x ^ 2 with hI₁
    set I₂ : ℝ → ℝ := fun σ ↦ ∫ x in Iic σ, deriv Φ₂ x ^ 2 with hI₂
    have h1 : ∀ r, 0 ≤ I₁ r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : ∀ r, 0 ≤ I₂ r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have m1 : ∀ {a b}, a ≤ b → I₁ b ≤ I₁ a := fun {a b} hab ↦
      setIntegral_mono_set (h.conv₁ a) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Ioi_subset_Ioi hab).eventuallyLE
    have m2 : ∀ {a b}, a ≤ b → I₂ a ≤ I₂ b := fun {a b} hab ↦
      setIntegral_mono_set (h.conv₂ b) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Iic_subset_Iic.2 hab).eventuallyLE
    have e : ∀ y : ℝ × ℝ, (hodographPt Φ₁ Φ₂ (nullCoord y)).1 = y.1 + (I₁ (y.2 - y.1) + I₂ (y.2 + y.1)) / 2 := fst_hodographPt_nullCoord
    have hmono : ∀ {x y : ℝ × ℝ}, (minkowskiTime ℝ).causality.le ⊤ x y →
        I₁ (x.2 - x.1) ≤ I₁ (y.2 - y.1) ∧ I₂ (x.2 + x.1) ≤ I₂ (y.2 + y.1) := fun {x y} hxy ↦ by
      have h3 := abs_le.1 (minkowskiTime_le_iff.1 hxy)
      exact ⟨m1 (by linarith [h3.2]), m2 (by linarith [h3.1])⟩
    refine minkowskiTime_isCauchySurface_level (f := fun y ↦ (hodographPt Φ₁ Φ₂ (nullCoord y)).1)
      (continuous_fst.comp (h.contDiff_hodographPt.continuous.comp nullCoord.continuous)) (fun x y hxy hne ↦ ?_)
      (fun _ ↦ ⟨0, fun y _ ↦ ?_⟩) (fun y₀ ↦ ⟨(I₁ (y₀.2 - y₀.1) + I₂ (y₀.2 + y₀.1)) / 2, fun y hy ↦ ?_⟩) t
    · have h3 := hmono hxy
      have h4 := (minkowskiTime_eq_or_fst_lt hxy).resolve_left hne
      simp only [e]; linarith [h3.1, h3.2]
    · simp only [e]; linarith [h1 (y.2 - y.1), h2 (y.2 + y.1)]
    · have h3 := hmono hy
      simp only [e]; linarith [h3.1, h3.2]
  · have e1 : {p : (⊤ : Opens (ℝ × ℝ)) | hodographPt Φ₁ Φ₂ p ∈ {x | ∃ p : ℝ × ℝ, hodographPt Φ₁ Φ₂ p = x ∧ p.1 + p.2 = t}} =
        Subtype.val ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = t} := by
      ext p
      refine ⟨fun ⟨q, hq, hqt⟩ ↦ ?_, fun hp ↦ ⟨p, rfl, hp⟩⟩
      have : q = p := (h.bijective_hodograph hlt).1 (nullCoord.symm.injective hq)
      change p.1.1 + p.1.2 = t
      rw [← this]; exact hqt
    rw [e1]
    refine (flat_isCauchySurface_iff hc (neg_pos.2 hc') (mhat_nullCoordSwap c) hV _ {p | p.1 + p.2 = t}).2 ?_
    have e2 : nullCoordSwap ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = t} = {z : ℝ × ℝ | z.1 = t / 2} := by
      ext z
      simp only [mem_preimage, nullCoordSwap_apply, mem_setOf_eq]
      constructor <;> intro H <;> linarith
    rw [e2]
    exact minkowskiTime_isCauchySurface_slice (t / 2)

end IsProfile

end BornInfeld

end Quasilinear

end Lorentz
