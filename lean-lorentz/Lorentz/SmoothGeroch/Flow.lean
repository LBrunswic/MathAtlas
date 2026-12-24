import Lorentz.SpacelikeDiameter.Field
import Causal.Splitting

/-!
# A complete timelike flow on a time-oriented Lorentzian manifold

Programme target T-loc-smooth-geroch-splitting (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, the splitting.
**No label is marked.**

* **`TimeOrientation.exists_complete_flow`**: a smooth, complete, future timelike field `T`, and its flow `φ : Flow ℝ M`; the orbits are inextensible causal curves and chronal curves.
* `TimeOrientation.causality_hasChronalCausalFlow`: the hypothesis `Causal.Causality.HasChronalCausalFlow` of lean-causal's splitting theorems.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` a smooth manifold, of finite dimension, Hausdorff | ✓ carried |
| second countable | ⚠ weakened: σ-compact |
| `g` smooth | ⚠ weakened: continuous |
| a time orientation | ✓ carried |
| a causality condition | ⚠ weakened: none |

## SCOPE (disclosed)

* The completeness comes from `Causal.exists_complete_rescaling_continuous` (lean-causal, `Causal.Splitting`): the field is multiplied by a positive smooth function. No complete Riemannian metric is used.
* The flow is used as a continuous flow; that it is smooth jointly in time and point is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M}

namespace TimeOrientation

/-- **A complete future timelike field**, for a continuous metric: a smooth field `T` with values in the future timelike vectors, and a continuous flow `φ` of `M` whose orbits are the integral curves of `T`.
The orbits are inextensible causal curves over `ℝ`, and chronal curves; no point is stationary. No causality condition is asked. -/
theorem exists_complete_flow [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] (τ : TimeOrientation g) :
    ∃ (T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x) (φ : Flow ℝ M), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ x, τ.IsFutureTimelike (T x)) ∧ (∀ x, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ φ t x) T) ∧ τ.causality.IsCausalFlow φ ∧ τ.causality.IsChronalFlow φ := by
  haveI : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using ‹IsManifold 𝓘(ℝ, E) ∞ M›
  obtain ⟨V, hV, hF⟩ := τ.exists_contMDiff_isFutureTimelike
  obtain ⟨f, hf, Φ, h0, hΦ, hc⟩ := Causal.exists_complete_rescaling_continuous (⟨V, hV⟩ : Cₛ^∞⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E)⟯)
  let T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x := fun x ↦ f x • V x
  have hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)) := f.contMDiff.smul_section hV
  have hTF : ∀ x, τ.IsFutureTimelike (T x) := fun x ↦ (hF x).smul (hf x)
  have hΦ : ∀ x, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ Φ t x) T := hΦ
  obtain ⟨φ, hφ⟩ := Causal.exists_flow_of_isMIntegralCurve (hT.of_le (by simp)) h0 hΦ hc
  have hφ' : ∀ x, IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ φ t x) T := fun x ↦ by simp only [hφ]; exact hΦ x
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hch : τ.causality.IsChronalFlow φ := fun x a b ↦
    (isPiecewiseTimelike_of_isMIntegralCurveOn hT hTF isOpen_univ ordConnected_univ ((hφ' x).isMIntegralCurveOn univ)).chronalCurveOn hn (W := ⊤) (fun _ _ ↦ trivial) (mem_univ a) (mem_univ b)
  have hns : ∀ x, ∃ t, φ t x ≠ x := fun x ↦ by
    by_contra h
    push Not at h
    have h1 := hφ' x 0
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ φ t x) 0 (0 : ℝ →L[ℝ] E) := by
      rw [show (fun t ↦ φ t x) = fun _ ↦ x from funext h]; exact hasMFDerivAt_const x (0 : ℝ)
    have h3 := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (hasMFDerivAt_unique h1 h2)
    have h4 : (T (φ 0 x) : E) = 0 := by
      have h5 : (1 : ℝ) • (T (φ 0 x) : E) = 0 := h3
      rwa [one_smul] at h5
    exact (hTF (φ 0 x)).1.isCausalVector.1 h4
  exact ⟨T, φ, hT, hTF, hφ', ⟨Causal.Causality.inextensible_of_flow (fun x ↦ ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ ↦ (hch x a b).causalCurveOn⟩) hns, hns⟩, hch⟩

/-- **A time-oriented Lorentzian manifold has a chronal causal flow**, for a continuous metric: the hypothesis of lean-causal's splitting theorems. -/
theorem causality_hasChronalCausalFlow [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M] (τ : TimeOrientation g) : τ.causality.HasChronalCausalFlow := by
  obtain ⟨-, φ, -, -, -, h, h'⟩ := τ.exists_complete_flow
  exact ⟨φ, h, h'⟩

end TimeOrientation

end Lorentz
