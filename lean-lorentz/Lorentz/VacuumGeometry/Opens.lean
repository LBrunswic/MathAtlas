import Lorentz.VacuumRestart

/-!
# Classes of metrics that pass to open subsets; the restriction of a structure

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `PassesToOpens k n P`: a metric of the class `P`, restricted to an open subset, is in the class. It is the third property
  of a class of metrics, after the two of `IsLocalClass`.
* `LorentzStructure.restrict`, `isMor_restrict_iff`, `InClass.restrict`: the fields `restrict` and `isMor_corestrict_iff` of
  `Causal.CBG.Geometry`.
* `passesToOpens_isLocallyIsometricTo`: the metrics locally isometric to a given one, the flat ones among them.

## Why the third property is a hypothesis

`IsLocalClass` does not give it: « every point has a compact open neighbourhood » is local and kept by isometries, and a
torus has it while a ball in it does not (`Lorentz/StructureGlue/LocalClass`, by hand). It is immediate for a
class defined by a differential equation, such as `Ric = 0`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | weakened: C^k atlas, C^n metric |
| `W` open | carried; nothing else is asked of `W` |

## SCOPE (disclosed)

* The restriction of the empty open set is a structure on the empty space.
* That the Ricci-flat metrics pass to open subsets is `passesToOpens_isRicciFlat` (`Lorentz/Ricci/Vacuum.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ∞ω}

/-- **The class `P` passes to open subsets**: a C^n metric of the class, on a C^k manifold, restricted to an open
subset, is in the class. -/
def PassesToOpens (k n : ℕ∞ω) (P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) : Prop :=
  ∀ {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M]
    (g : Metric E M), g.IsCkMetric n → P M g → ∀ W : Opens M, P W (g.restrict W)

namespace LorentzStructure

variable {M : Type v} [TopologicalSpace M] {N : Type v'} [TopologicalSpace N]

/-- **The structure induced on an open subset**: the field `restrict` of `Causal.CBG.Geometry`. -/
def restrict (s : LorentzStructure E k n M) (W : Opens M) : LorentzStructure E k n W :=
  letI := s.cs; haveI := s.man; haveI := s.man1
  { g := s.g.restrict W, isCk := s.isCk.restrict W, τ := s.τ.restrict W }

/-- A map into the open subset `W` is a morphism into the induced structure exactly when it is one into `M`: the field
`isMor_corestrict_iff` of `Causal.CBG.Geometry`. -/
theorem isMor_restrict_iff (hk : k ≠ 0) (s : LorentzStructure E k n M) (W : Opens M) (t : LorentzStructure E k n N)
    (V : Opens N) (f : N → W) : t.IsMor (s.restrict W) V f ↔ t.IsMor s V (Subtype.val ∘ f) := by
  letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
  exact TimeOrientation.IsMorOn.corestrict_iff (τN := t.τ) (τM := s.τ) (n := k) hk

/-- **The class of the metric passes to the induced structure.** -/
theorem InClass.restrict {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop} (hP : PassesToOpens k n P) {s : LorentzStructure E k n M} (hs : s.InClass P) (W : Opens M) :
    (s.restrict W).InClass P := by
  letI := s.cs; haveI := s.man; haveI := s.man1
  exact hP s.g s.isCk hs W

end LorentzStructure

/-- **The metrics locally isometric to a given one pass to open subsets.** With `isLocalClass_isLocallyIsometricTo` they
have the first three properties of a class; the flat metrics are the case of Minkowski space. -/
theorem passesToOpens_isLocallyIsometricTo {E₀ : Type u'} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {M₀ : Type v'}
    [TopologicalSpace M₀] [ChartedSpace E₀ M₀] [IsManifold 𝓘(ℝ, E₀) 1 M₀] (g₀ : Metric E₀ M₀) (hk : k ≠ 0) :
    PassesToOpens.{u, v} (E := E) k n (fun M _ _ _ g ↦ g₀.IsLocallyIsometricTo k M g) := by
  intro M _ _ _ _ g _ h W x
  obtain ⟨V, f, hx, hf⟩ := h x.1
  refine ⟨⟨Subtype.val ⁻¹' V, V.isOpen.preimage continuous_subtype_val⟩, f ∘ Subtype.val, hx, ?_, ?_⟩
  · exact fun y hy ↦ (contMDiffAt_subtype_iff.2 (hf.contMDiffAt hy)).contMDiffWithinAt
  · intro y hy v w
    have h1 : ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Subtype.val) y v : E₀) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) f y.1 v :=
      fun v ↦ mfderiv_comp_opens_val (hf.mdifferentiableAt hk hy) v
    change g₀.form _ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Subtype.val) y v : E₀)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₀) (f ∘ Subtype.val) y w : E₀) = _
    rw [h1, h1]
    exact hf.val_mfderiv y.1 hy v w

end Lorentz
