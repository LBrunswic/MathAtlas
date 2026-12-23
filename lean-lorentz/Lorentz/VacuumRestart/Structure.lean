import Lorentz.VacuumRestart.Restart

/-!
# The time reversal of a Lorentzian structure, and the restart for structures in a class

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `LorentzStructure.reverse`: the same atlas and metric with the opposite time orientation. Its causality is the dual
  one (`causality_reverse`); the morphisms (`isMor_reverse_iff`) and the class of the metric (`inClass_reverse_iff`) do
  not change.
* `LorentzStructure.restart_future`, `restart_past`: **the fields `restart_future` and `restart_past` of
  `Causal.CBG.Geometry`** for the smooth structures whose metric is in a class `P` with local uniqueness. The structures
  are the pairs `{s : LorentzStructure E ∞ ∞ M // s.InClass P}`; the probe of the campaign compares the two statements
  with the fields by projection.

## Hypothesis checklist

| hypothesis of the field | here |
|---|---|
| `U` and `ψ(U)` globally hyperbolic, `ψ(S)` a Cauchy surface of `ψ(U)` | ⚠ weakened: not used, so not asked |
| `N` connected, second countable | ⚠ weakened: not used |
| all the others | ✓ carried |
| (added) `LocalUniqueness E K P` | ⚠ added: the named hypothesis (`VacuumRestart/LocalUniqueness`), false for the class of all smooth metrics in dimension two |

## SCOPE (disclosed)

* No `Causal.CBG.Geometry` is built here; `Lorentz.classGeometry` (`Lorentz/VacuumGeometry/Geometry.lean`) is. Its field `restrict`
  asks that `P` pass to open subsets (`PassesToOpens`); the restart does not.
* The space `M`, the space `N` and the model `E` are in one universe in `Causal.CBG.PreGeometry`. Here `E` may be in
  another one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v v' w

namespace LorentzStructure

section Reverse

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k n : ℕ∞ω}
  {M : Type v} [TopologicalSpace M] {N : Type v'} [TopologicalSpace N]

/-- **The time reversal of a structure**: the same atlas and metric, the opposite time orientation. -/
def reverse (s : LorentzStructure E k n M) : LorentzStructure E k n M :=
  letI := s.cs; haveI := s.man; haveI := s.man1
  { g := s.g, isCk := s.isCk, τ := s.τ.reverse }

/-- The causality of the reversed structure is the dual one. -/
theorem causality_reverse (s : LorentzStructure E k n M) : s.reverse.causality = s.causality.dual :=
  letI := s.cs; haveI := s.man1; s.τ.reverse_causality

@[simp] theorem reverse_reverse (s : LorentzStructure E k n M) : s.reverse.reverse = s := by
  obtain ⟨g, h, τ⟩ := s
  simp only [reverse, mk.injEq, heq_eq_eq, true_and]
  exact τ.reverse_reverse

/-- The morphisms are the same for the reversed structures. -/
theorem isMor_reverse_iff {s : LorentzStructure E k n M} {t : LorentzStructure E k n N} {W : Opens M} {f : M → N} :
    s.reverse.IsMor t.reverse W f ↔ s.IsMor t W f := by
  letI := s.cs; haveI := s.man1; letI := t.cs; haveI := t.man1
  have key : ∀ (σ : TimeOrientation s.g) (σ' : TimeOrientation t.g), σ.IsMorOn σ' k W f →
      σ.reverse.IsMorOn σ'.reverse k W f := fun σ σ' h ↦ h.reverse
  refine ⟨fun h ↦ ?_, key s.τ t.τ⟩
  have h1 := key s.τ.reverse t.τ.reverse h
  rwa [TimeOrientation.reverse_reverse, TimeOrientation.reverse_reverse] at h1

/-- The class of the metric does not see the time orientation. -/
theorem inClass_reverse_iff {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop} {s : LorentzStructure E k n M} : s.reverse.InClass P ↔ s.InClass P := Iff.rfl

end Reverse

/-! ### The restart -/

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  (hP : LocalUniqueness.{u, v, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
  {M N : Type v} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [T2Space N]
  {s : LorentzStructure E ∞ ∞ M} {t : LorentzStructure E ∞ ∞ N} (hs : s.InClass P) (ht : t.InClass P)
  {U : Opens M} {ψ : M → N} {S : Set M} (hψ : s.IsMor t U ψ) (hinj : InjOn ψ U)
  (hGM : s.causality.GloballyHyperbolic) (hGN : t.causality.GloballyHyperbolic) (hSU : S ⊆ U)
  (hS : s.causality.IsCauchySurface S) (hSU' : s.causality.IsCauchySurfaceOn U S)
  (hS' : t.causality.IsCauchySurface (ψ '' S)) {p : M} {q : N} (hp : p ∈ frontier (U : Set M))
include hP hK hs ht hψ hinj hGM hGN hSU hS hSU' hS' hp

/-- **The restart at a future corresponding boundary point, for smooth Lorentzian structures in a class with local
uniqueness**: the field `restart_future` of `Causal.CBG.Geometry`. The open set `U` of `M`, with `ψ : U → N`, is a common
Cauchy sub-development of `M` and `N`; `q` corresponds to `p ∈ ∂U`, and `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`. Then `ψ` extends to
a morphism on an open `U' > U`, globally hyperbolic, of which `S` is still a Cauchy surface. -/
theorem restart_future (h310 : s.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ s.causality.Jplus ⊤ S = {p})
    (hpq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ s.IsMor t U' ψ' ∧ EqOn ψ' ψ U ∧
      s.causality.GloballyHyperbolicOn U' ∧ s.causality.IsCauchySurfaceOn U' S := by
  letI := s.cs; haveI := s.man; haveI := s.man1; letI := t.cs; haveI := t.man; haveI := t.man1
  exact TimeOrientation.IsCommonDevelopment.restart_future (τM := s.τ) (τN := t.τ) hP hK s.isCk t.isCk hs ht hψ hinj
    hGM hGN hSU hS hSU' hS' hp h310 hpq

/-- **The restart at a past corresponding boundary point**: the field `restart_past` of `Causal.CBG.Geometry`. -/
theorem restart_past (h310 : s.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ s.causality.Jminus ⊤ S = {p})
    (hpq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ s.IsMor t U' ψ' ∧ EqOn ψ' ψ U ∧
      s.causality.GloballyHyperbolicOn U' ∧ s.causality.IsCauchySurfaceOn U' S := by
  letI := s.cs; haveI := s.man; haveI := s.man1; letI := t.cs; haveI := t.man; haveI := t.man1
  exact TimeOrientation.IsCommonDevelopment.restart_past (τM := s.τ) (τN := t.τ) hP hK s.isCk t.isCk hs ht hψ hinj
    hGM hGN hSU hS hSU' hS' hp h310 hpq

end LorentzStructure

end Lorentz
