import Causal.Cone.Time.Theorem
import Causal.CurveComponents

/-!
# Smooth Cauchy time functions for a causality which has the `≤` of a closed cone field

Target `T-loc-singular-smooth-cauchy-time`, the layer of cone field causality: no model is imported. No label of ETT is certified; cited: `def:cauchy_time_function` — `ETT.tex:1251`, `def:cauchy_surface` — `ETT.tex:999`.

`Causal.Cone.Time` gives smooth Cauchy time functions for the causality of a cone pair, whose `≪` is that of its open cones. A causality may have the `≤` of a closed cone field `C` on every open set and a `≪`
which no open cone field gives: ETT's `≪` on a BTZ line. Causal curves, inextensible curves and Cauchy surfaces read `≤` only, and a time function reads `≪` through `≤` and « `x ≪ x` is false ».

* `Causality.isCauchySurface_iff_of_le_eq`: two causalities with the same `≤_U`, for every open `U`, have the same Cauchy surfaces. For the inextensible curves it is `Causality.inextensible_congr_causality` (`Causal.CurveComponents`).
* `Causality.IsCauchyTimeFunction.of_le_eq`: a Cauchy time function, strictly increasing along `≤`, passes from one to the other, if the second has no `x ≪ x`.
* **`ClosedConeField.IsHyperbolic.exists_smooth_cauchyTimeFunction`**: `C` hyperbolic and nowhere empty, `D` a causally arc-connected causality with the `≤` of `C` on every open set. For every proper `ρ` there is `T` of the
  class of the manifold, steep for `ρ` on the cones, a Cauchy time function of `D`, whose levels are Cauchy surfaces of `D`.

## SCOPE (disclosed)

* The equality of `≤` is asked on every open set. On `M` only (`ClosedConeField.HasOrder`) it would not be enough: a curve is causal when it is so near each parameter, for `≤` of small open sets.
* The transfer of the time function is after the audit of `T-cone-hyperbolic-stable`. The two theorems on `Causality` use no cone field.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

namespace Causality

variable {M : Type v} [TopologicalSpace M] {C D : Causality M}

/-- **The Cauchy surfaces read `≤` only.** -/
theorem isCauchySurface_iff_of_le_eq (h : C.le = D.le) {S : Set M} : C.IsCauchySurface S ↔ D.IsCauchySurface S := by
  exact forall₂_congr fun _ _ ↦ imp_congr_left (inextensible_congr_causality fun _ _ _ _ ↦ by rw [h])

/-- **A Cauchy time function passes to a causality with the same `≤`** on every open set, when it increases strictly along `≤` and the second causality has no `x ≪ x`. -/
theorem IsCauchyTimeFunction.of_le_eq {T : M → ℝ} (hT : C.IsCauchyTimeFunction T) (h : C.le = D.le)
    (hinc : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hirr : ∀ x, ¬ D.lt ⊤ x x) : D.IsCauchyTimeFunction T := by
  have hle : ∀ {U x y}, D.le U x y → C.le U x y := fun hxy ↦ by rwa [h]
  refine ⟨⟨hT.1.continuous, hT.1.isOpenMap, fun U W hW x y hxy ↦ StrongMorphism.map_le hT.1 U W hW (hle hxy), fun U W hW x y hxy ↦ ?_⟩,
    fun c hc ↦ hT.2 c ((inextensible_congr_causality fun _ _ _ _ ↦ by rw [h]).2 hc)⟩
  have h1 : timelikeLine.le U (T x) (T y) := StrongMorphism.map_le hT.1 U W hW (hle (D.le_of_lt hxy))
  have h2 : T x < T y := hinc x y (hle (D.le_of_lt (D.lt_mono le_top hxy))) fun he ↦ hirr x (by
    have := D.lt_mono le_top hxy
    rwa [← he] at this)
  exact timelikeLine_lt.2 ⟨h2, (timelikeLine_le.1 h1).2⟩

end Causality

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] [SigmaCompactSpace M]
  {C : ClosedConeField E M} {D : Causality M}

/-- A causally arc-connected causality with the `≤` of a hyperbolic, nowhere empty cone field has no `x ≪ x`. -/
theorem ClosedConeField.IsHyperbolic.not_lt_self (h : C.IsHyperbolic) (hne : ∀ x, (coneAt C.carrier x).Nonempty) (hD : C.HasOrder D)
    (hac : D.CausallyArcConnected) (x : M) : ¬ D.lt ⊤ x x := by
  refine fun hx ↦ Causality.ne_of_lt_top hac (hD.isCausal_iff.2 h.isCausal) (fun x he ↦ ?_) hx rfl
  obtain ⟨y, h1, h2⟩ := C.exists_ne_coneLe_left h.regular hne x
  exact h2 (he.subset (Precausality.mem_Jminus_singleton.2 ((hD y x).2 h1)))

variable {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

/-- **A smooth Cauchy time function for every causality with the `≤` of a hyperbolic cone field.** `C` is hyperbolic and nowhere empty; `D` is causally arc-connected and has the `≤` of the curves of `C` on every open set;
its `≪` is free. For every proper `ρ` of class `C¹` there is `T`, of the class of the manifold up to `C^∞`, with `dT(v) > 0` and `dT(v) ≥ |dρ(v)|` on the cones, strictly increasing along `≤`, without critical point; it is a
Cauchy time function of `D`, and each of its levels is a Cauchy surface of `D`. -/
theorem ClosedConeField.IsHyperbolic.exists_smooth_cauchyTimeFunction (h : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    (hne : ∀ x, (coneAt C.carrier x).Nonempty) (hD : ∀ (U : Opens M) (x y : M), ConeLe C.withZero (U : Set M) x y ↔ D.le U x y)
    (hac : D.CausallyArcConnected) {ρ : M → ℝ} (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep C ρ T ∧ (∀ x y, D.le ⊤ x y → x ≠ y → T x < T y) ∧
      (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) ∧ D.IsCauchyTimeFunction T ∧ ∀ s, D.IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨Ω, h1, h2⟩ := h.exists_enlargement
  obtain ⟨T, h3, h4, h5, h6, h7, h8⟩ := Causal.exists_smooth_cauchyTimeFunction (n := n) hn1 hn (ConePair.ofClosed C) hne h1 h2 hρ hprop
  have hle : (ConePair.ofClosed C).causality.le = D.le := by
    funext U x y; exact propext (hD U x y)
  refine ⟨T, h3, h4, fun x y hxy ↦ h5 x y ((hD ⊤ x y).2 hxy), h6, h7.of_le_eq hle h5 ?_, fun s ↦ (Causality.isCauchySurface_iff_of_le_eq hle).1 (h8 s)⟩
  exact h.not_lt_self hne (fun x y ↦ (hD ⊤ x y).symm) hac

end Causal
