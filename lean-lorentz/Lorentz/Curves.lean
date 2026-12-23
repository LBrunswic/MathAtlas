import Lorentz.Metric
import Causal.Causality
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The precausality of the piecewise C¹ causal curves

For a time-oriented Lorentzian metric (continuous is enough), `x ≤_U y` when a chain of C¹
future-directed causal arcs of the open set `U` goes from `x` to `y`, or `x = y`, and `x ≪_U y` when
a nonempty chain of timelike ones does. A chain of C¹ arcs is a piecewise C¹ curve, and
`Relation.TransGen` builds concatenation in.

This file gives axioms (a), (b) and (c) of a causality. The openness of `≪_U`, the gluing and the
resulting `Causal.Causality` are in `Lorentz.MetricCausality`.

## SCOPE (disclosed)

* An arc is parametrised by `[0, 1]`, C¹ on it with one-sided derivatives at the ends, its velocity
  future-directed at every point, the ends included.
* O'Neill (Ch. 14) and Sbierski (arXiv 1507.00601, Definitions 2.1 and 2.2) take piecewise **smooth**
  curves, and Sbierski defines only `≪`. For a smooth metric on a Hausdorff manifold of finite
  dimension they give the same `≪` and the same `≤` as here: `TimeOrientation.causality_lt_iff_ofClass`,
  `causality_le_iff_leOfClass` (`Lorentz.SmoothCausal.SmoothCurves`; piecewise C^m curves for a C^n
  metric, `m + 1 ≤ n`). For a continuous metric Sbierski remarks after Definition 2.2 that lower
  regularity gives the same `≪`, by smoothing, and that this argument fails for causal curves. The first
  is proved for the piecewise C¹ curves, which define `≪` here:
  `TimeOrientation.causality_lt_iff_exists_curveOn_Icc` (`Lorentz.C0Curves.Smoothing`). The second is cited.
* For a metric that is not smooth, Chruściel and Grant take causal curves locally Lipschitz. The
  `≤` here is the one of piecewise C¹ curves at every regularity (docs/DESIGN.md, § 4).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The velocity at `t` of a curve over `[0, 1]`, one-sided at the ends. -/
def velocity (γ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, E) (γ t) :=
  mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t (1 : ℝ)

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- A C¹ arc of `U` from `x` to `y` over `[0, 1]` whose velocity satisfies `P`. -/
structure IsArc (P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop) (U : Opens M) (γ : ℝ → M)
    (x y : M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)
  mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U
  velocity : ∀ t ∈ Icc (0 : ℝ) 1, P (velocity (E := E) γ t)
  source : γ 0 = x
  target : γ 1 = y

/-- A future-directed causal C¹ arc of `U` goes from `x` to `y`. -/
def CausalStep (U : Opens M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsArc (fun v ↦ τ.IsFutureCausal v) U γ x y

/-- A future-directed timelike C¹ arc of `U` goes from `x` to `y`. -/
def TimelikeStep (U : Opens M) (x y : M) : Prop :=
  ∃ γ : ℝ → M, IsArc (fun v ↦ τ.IsFutureTimelike v) U γ x y

variable {τ} {U V : Opens M} {x y : M}

theorem TimelikeStep.causalStep (h : τ.TimelikeStep U x y) : τ.CausalStep U x y := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, hγ.contMDiffOn, hγ.mem, fun t ht ↦ (hγ.velocity t ht).isFutureCausal,
    hγ.source, hγ.target⟩

theorem CausalStep.mono (hVU : V ≤ U) (h : τ.CausalStep V x y) : τ.CausalStep U x y := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, hγ.contMDiffOn, fun t ht ↦ hVU (hγ.mem t ht), hγ.velocity, hγ.source, hγ.target⟩

theorem TimelikeStep.mono (hVU : V ≤ U) (h : τ.TimelikeStep V x y) : τ.TimelikeStep U x y := by
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ, hγ.contMDiffOn, fun t ht ↦ hVU (hγ.mem t ht), hγ.velocity, hγ.source, hγ.target⟩

theorem CausalStep.mem_left (h : τ.CausalStep U x y) : x ∈ U := by
  obtain ⟨γ, hγ⟩ := h
  exact hγ.source ▸ hγ.mem 0 (by simp)

theorem CausalStep.mem_right (h : τ.CausalStep U x y) : y ∈ U := by
  obtain ⟨γ, hγ⟩ := h
  exact hγ.target ▸ hγ.mem 1 (by simp)

theorem transGen_mem {r : M → M → Prop} (hl : ∀ {a b}, r a b → a ∈ U)
    (hr : ∀ {a b}, r a b → b ∈ U) (h : TransGen r x y) : x ∈ U ∧ y ∈ U := by
  induction h with
  | single h => exact ⟨hl h, hr h⟩
  | tail _ h ih => exact ⟨ih.1, hr h⟩

variable (τ) in
/-- The **precausality of the piecewise C¹ future-directed curves** of a time-oriented Lorentzian
metric. -/
def precausality : Causal.Precausality M where
  le U x y := (x = y ∧ x ∈ U) ∨ TransGen (τ.CausalStep U) x y
  lt U x y := TransGen (τ.TimelikeStep U) x y
  le_mem_left := by
    rintro U x y (⟨-, h⟩ | h)
    exacts [h, (transGen_mem CausalStep.mem_left CausalStep.mem_right h).1]
  le_mem_right := by
    rintro U x y (⟨rfl, h⟩ | h)
    exacts [h, (transGen_mem CausalStep.mem_left CausalStep.mem_right h).2]
  lt_mem_left h := (transGen_mem (fun h ↦ h.causalStep.mem_left)
    (fun h ↦ h.causalStep.mem_right) h).1
  lt_mem_right h := (transGen_mem (fun h ↦ h.causalStep.mem_left)
    (fun h ↦ h.causalStep.mem_right) h).2
  le_refl h := Or.inl ⟨rfl, h⟩
  le_trans := by
    rintro U x y z (⟨rfl, -⟩ | h) (⟨rfl, h'⟩ | h')
    exacts [Or.inl ⟨rfl, h'⟩, Or.inr h', Or.inr h, Or.inr (h.trans h')]
  lt_trans h h' := h.trans h'
  le_mono := by
    rintro U V hVU x y (⟨rfl, h⟩ | h)
    exacts [Or.inl ⟨rfl, hVU h⟩, Or.inr (TransGen.mono (fun _ _ ↦ CausalStep.mono hVU) h)]
  lt_mono hVU _ _ h := TransGen.mono (fun _ _ ↦ TimelikeStep.mono hVU) h

/-- Axiom (c) of a causality: `x ≪_U y` implies `x ≤_U y`. -/
theorem precausality_le_of_lt (h : τ.precausality.lt U x y) : τ.precausality.le U x y :=
  Or.inr (TransGen.mono (fun _ _ ↦ TimelikeStep.causalStep) h)

end TimeOrientation

end Lorentz
