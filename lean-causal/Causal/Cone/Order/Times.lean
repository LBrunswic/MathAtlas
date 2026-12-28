import Causal.Cone.Order.Stable
import Causal.Cone.Time.Transfer

/-!
# The smooth time functions determine the causal order of a hyperbolic cone field

Target `T-cone-order-from-times`, second half. No label of ETT is certified. Compare Bernard–Suhr, arXiv 1512.08410:

> Theorem 1. Let C be a closed cone field. (a) The set F_C⁺(x) is the set of points x′ ∈ M such that τ(x′) ⩾ τ(x) for each (smooth) Lyapounov function τ (it is thus a closed set).

A Lyapounov function has `dτ ≥ 0` on `C`, and `dτ > 0` on `C` where `dτ ≠ 0`. This family is between « `df > 0` » and « `df ≥ 0` », and `coneLe_tfae` has these two; so it gives (a) when `C` is hyperbolic. Steep functions are enough,
and Cauchy time functions when no cone is empty.

`C` is a hyperbolic closed cone field on a manifold of class `C^n`, `1 ≤ n ≤ ∞`, Hausdorff and σ-compact, of finite dimension.

* `IsHyperbolic.exists_isSteep_lt`: `ρ` any `C¹` function; if `x ≰ y` there is a `T` of class `C^n`, steep for `ρ`, with `T y < T x`.
* **`IsHyperbolic.coneLe_tfae`**: equivalent are: `x ≤ y`; `y ∈ F_C⁺(x)`; `x ≤ y` for the hull of every open field around `C`; `f x ≤ f y` for every `f` of class `C^n` with `df ≥ 0`
  on the cones; the same for those with `df > 0`; the same for those steep for `ρ`. Empty cones are allowed.
* `D` is a causality with the `≤` of `C`, causally arc-connected, and no cone of `C` is empty:
  * **`IsHyperbolic.le_iff_forall_cauchyTimeFunction`**: `x ≤ y` iff `T x ≤ T y` for every Cauchy time function `T` of class `C^n`; those with `dT > 0` are enough;
  * **`IsHyperbolic.lt_iff_forall_cauchyTimeFunction`**: `x ≤ y` and `x ≠ y` iff `T x < T y` for every Cauchy time function `T` of class `C^n` with `dT > 0` on the cones.

The proof. `Ω` separates `x` from `y` (`exists_separating_enlargement`). `F` is a step function at the future set `{x} ∪ I⁺_Ω(x)`, `F x = 1`, `F y = 0`, `dF ≥ 0` on `C`. If `T` is steep, so is
`T + λ F`, `λ ≥ 0`, and for `λ` large it is larger at `x` than at `y`.

## Hypothesis checklist

| the target (`programme/roadmap.toml`) | here |
|---|---|
| `C` nowhere empty | ⚠ weakened for the functions with `df ≥ 0`, `df > 0`, or steep: not asked. ✓ for « Cauchy time function » |
| every smooth Cauchy time function | ✓, with no condition on `dT` for `≤` |
| strictness | ⚠ made precise: `<` is read by the functions with `dT > 0` on the cones |

## SCOPE (disclosed)

* **The strict form is false for all Cauchy time functions**, by hand: those of the library increase strictly along `≪`, weakly along `≤`. On `ℝ × ℝ` with Minkowski's cones, `u = t - x`, `v = t + x`, take
  `T = u + h(v)`, `h` of class `C^∞`, non-decreasing, constant on `[0, 2]`, `h(v) = v` for `|v|` large: `T` is a Cauchy time function, and it is constant from `(0, 0)` to `(1, 1)`, which are different and related.
* Theorem 1 is not here for a field which is not hyperbolic, nor its part (b); Lyapounov functions are not defined.
* `C` hyperbolic is used. By hand: on Minkowski space less a point, `≤` is not closed, and the relation « `f x ≤ f y` for every `f` » is; they differ.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M] [SigmaCompactSpace M]
  {C : ClosedConeField E M} {ρ T : M → ℝ} {x y : M}

/-- **A steep function is a Cauchy time function of every causality with the `≤` of the field.** `D` is causally arc-connected, its `≪` is free; `ρ` is proper and no cone is empty. -/
theorem IsSteep.isCauchyTimeFunction_of_le (h : IsSteep C ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ)
    (hprop : IsProperMap ρ) (hne : ∀ x, (coneAt C.carrier x).Nonempty) {D : Causality M}
    (hD : ∀ (U : Opens M) (x y : M), ConeLe C.withZero (U : Set M) x y ↔ D.le U x y) (hac : D.CausallyArcConnected) : D.IsCauchyTimeFunction T := by
  have h1 : (ConePair.ofClosed C).causality.IsCauchyTimeFunction T :=
    IsSteep.isCauchyTimeFunction (P := .ofClosed C) h hT hρ hprop hne
  have hle : (ConePair.ofClosed C).causality.le = D.le := by
    funext U x y; exact propext (hD U x y)
  exact h1.of_le_eq hle (fun x y hxy hn ↦ h.lt_of_coneLe hT hxy hn)
    ((h.isHyperbolic hT hρ hprop).not_lt_self hne (fun x y ↦ (hD ⊤ x y).symm) hac)

namespace ClosedConeField.IsHyperbolic

variable {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

/-- **A step function that separates**: `x ≰ y` gives `F : M → [0, 1]` with `dF ≥ 0` on `C`, `F x = 1` and `F y = 0`. -/
theorem exists_step_of_not_coneLe (hC : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hxy : ¬ ConeLe C.withZero univ x y) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (0 : ℝ) 1) ∧ (∀ z, NondecAt C F z) ∧ F x = 1 ∧ F y = 0 := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨Ω, hCΩ, hΩ, hsep⟩ := hC.exists_separating_enlargement hxy
  set A : Set M := {z | z = x ∨ ConeLt Ω.carrier univ x z} with hA
  have hAf : IsFutureSet Ω A := by
    rintro a (rfl | ha) z hz
    exacts [Or.inr hz, Or.inr (TransGen.trans ha hz)]
  have hAJ : closure A ⊆ {z | ConeLe (ClosedConeField.hull Ω.carrier).withZero univ x z} := by
    refine closure_minimal ?_ (hΩ.isClosed_le.preimage (Continuous.prodMk_right x))
    rintro z (rfl | hz)
    · exact ConeLe.refl trivial
    · exact hz.coneLe.mono ((ClosedConeField.subset_hull _).trans subset_union_left) Subset.rfl
  have hy : closure A ⊆ {y}ᶜ := fun z hz hzy ↦ hsep (by rw [← show z = y from hzy]; exact hAJ hz)
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := hAf.exists_step (n := n) (C := C) hn1 hn (fun p _ v hv ↦ hCΩ hv) isOpen_compl_singleton
    (frontier_subset_closure.trans hy)
  exact ⟨F, h1, h2, h5, h3 x (subset_closure (Or.inl rfl)), h4 y (fun h ↦ hy (subset_closure h) rfl) fun h ↦ h rfl⟩

/-- **A steep function that separates**: `ρ` any `C¹` function, `x ≰ y`; some `T` steep for `ρ` has `T y < T x`. -/
theorem exists_isSteep_lt (hC : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ)
    (hxy : ¬ ConeLe C.withZero univ x y) : ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep C ρ T ∧ T y < T x := by
  obtain ⟨Ω, hCΩ, hΩ⟩ := hC.exists_enlargement
  obtain ⟨T, hT, h⟩ := exists_isSteep (n := n) hn1 hn hCΩ hΩ hρ
  obtain ⟨F, hF, -, hF1, hFx, hFy⟩ := hC.exists_step_of_not_coneLe (n := n) hn1 hn hxy
  have hd : ∀ {f : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z :=
    fun hf z ↦ (hf z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  set l := |T y - T x| + 1 with hl
  have hl0 : 0 ≤ l := by positivity
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n fun z ↦ l * F z := contMDiff_const.mul hF
  refine ⟨fun z ↦ T z + l * F z, hT.add hs, ⟨fun z ↦ (h.incAt z).add_nondecAt ((hF1 z).const_mul hl0 (hd hF z)) (hd hT z) (hd hs z),
    fun z v hv ↦ ?_⟩, ?_⟩
  · rw [dAt_add (hd hT z) (hd hs z)]
    exact (h.abs_dAt_le z v hv).trans (le_add_of_nonneg_right ((hF1 z).const_mul hl0 (hd hF z) v hv))
  · simp only [hFx, hFy, mul_zero, mul_one, add_zero]
    linarith [le_abs_self (T y - T x)]

/-- **The causal order of a hyperbolic field, in six ways.** `ρ` is any `C¹` function. -/
theorem coneLe_tfae (hC : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (x y : M) :
    [ConeLe C.withZero univ x y,
      C.StableLe x y,
      ∀ Ω : OpenConeField E M, C.carrier ⊆ Ω.carrier → ConeLe (ClosedConeField.hull Ω.carrier).withZero univ x y,
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → (∀ z, NondecAt C f z) → f x ≤ f y,
      ∀ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → (∀ z, IncAt C f z) → f x ≤ f y,
      ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T → IsSteep C ρ T → T x ≤ T y].TFAE := by
  tfae_have 1 ↔ 2 := hC.stableLe_iff.symm
  tfae_have 1 → 3 := fun h Ω hΩ ↦ h.mono (union_subset_union_left _ (hΩ.trans (ClosedConeField.subset_hull _))) Subset.rfl
  tfae_have 3 → 1 := hC.coneLe_of_forall_hull
  tfae_have 1 → 4 := fun h f hf hf' ↦ le_of_coneLe (hf.of_le hn1) (fun z _ ↦ hf' z) h
  tfae_have 4 → 5 := fun h f hf hf' ↦ h f hf fun z ↦ (hf' z).nondecAt
  tfae_have 5 → 6 := fun h T hT hT' ↦ h T hT hT'.incAt
  tfae_have 6 → 1 := fun h ↦ by
    by_contra hxy
    obtain ⟨T, h1, h2, h3⟩ := hC.exists_isSteep_lt (n := n) hn1 hn hρ hxy
    exact absurd (h T h1 h2) (not_le.2 h3)
  tfae_finish

variable {D : Causality M}

/-- **`x ≤ y` iff `T x ≤ T y` for every Cauchy time function `T` of class `C^n`**, `1 ≤ n ≤ ∞`; those with `dT > 0` on the cones are enough. `C` is hyperbolic, no cone empty; `D` is a causally
arc-connected causality with the `≤` of `C`, its `≪` is free. -/
theorem le_iff_forall_cauchyTimeFunction (hC : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hne : ∀ x, (coneAt C.carrier x).Nonempty)
    (hD : ∀ (U : Opens M) (x y : M), ConeLe C.withZero (U : Set M) x y ↔ D.le U x y) (hac : D.CausallyArcConnected) :
    (D.le ⊤ x y ↔ ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T → D.IsCauchyTimeFunction T → T x ≤ T y) ∧
      (D.le ⊤ x y ↔ ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T → (∀ z, IncAt C T z) → D.IsCauchyTimeFunction T → T x ≤ T y) := by
  have key : (∀ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T → (∀ z, IncAt C T z) → D.IsCauchyTimeFunction T → T x ≤ T y) → D.le ⊤ x y := fun h ↦ by
    by_contra hxy
    obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap E M (n := 1) le_rfl (by exact_mod_cast le_top)
    obtain ⟨T, h1, h2, h3⟩ := hC.exists_isSteep_lt (n := n) hn1 hn hρ fun h ↦ hxy ((hD ⊤ x y).1 h)
    exact absurd (h T h1 h2.incAt (h2.isCauchyTimeFunction_of_le (h1.of_le hn1) hρ hprop hne hD hac)) (not_le.2 h3)
  exact ⟨⟨fun h T _ hT ↦ hT.1.le h, fun h ↦ key fun T h1 _ ↦ h T h1⟩, ⟨fun h T _ _ hT ↦ hT.1.le h, key⟩⟩

/-- **`x ≤ y` and `x ≠ y` iff `T x < T y` for every Cauchy time function `T` of class `C^n` with `dT > 0` on the cones.** -/
theorem lt_iff_forall_cauchyTimeFunction (hC : C.IsHyperbolic) (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hne : ∀ x, (coneAt C.carrier x).Nonempty)
    (hD : ∀ (U : Opens M) (x y : M), ConeLe C.withZero (U : Set M) x y ↔ D.le U x y) (hac : D.CausallyArcConnected) :
    D.le ⊤ x y ∧ x ≠ y ↔ ∀ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T → (∀ z, IncAt C T z) → D.IsCauchyTimeFunction T → T x < T y := by
  constructor
  · rintro ⟨hxy, hn'⟩ T hT hinc -
    exact lt_of_coneLe_of_incAt (U := univ) (hT.of_le hn1) (fun z _ ↦ hinc z) ((hD ⊤ x y).2 hxy) hn'
  · intro h
    refine ⟨(hC.le_iff_forall_cauchyTimeFunction (n := n) hn1 hn hne hD hac).2.2 fun T h1 h2 h3 ↦ (h T h1 h2 h3).le, ?_⟩
    rintro rfl
    obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap E M (n := 1) le_rfl (by exact_mod_cast le_top)
    obtain ⟨T, h1, h2, -, -, h3, -⟩ := hC.exists_smooth_cauchyTimeFunction (n := n) hn1 hn hne hD hac hρ hprop
    exact lt_irrefl _ (h T h1 h2.incAt h3)

end ClosedConeField.IsHyperbolic

end Causal
