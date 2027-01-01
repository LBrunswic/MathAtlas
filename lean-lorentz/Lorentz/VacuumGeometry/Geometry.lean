import Lorentz.VacuumGeometry.Opens
import Causal.CBG.Maximal
import Causal.CBG.Ppcm

/-!
# The geometry of a class of smooth Lorentzian metrics with local uniqueness

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `classPreGeometry P`: the spacetimes are the smooth manifolds with a smooth time-oriented Lorentzian metric in the class
  `P`; the causality is that of the piecewise C¹ causal curves; the morphisms are the smooth isometric maps preserving the
  time orientation.
* `classGeometry`: **the `Causal.CBG.KGeometry` of the class `P`** (a `Causal.CBG.Geometry` with the facts on `≪` and `K^±`), when `P` is local and kept by isometries
  (`IsLocalClass`), passes to open subsets (`PassesToOpens`) and has local uniqueness (`LocalUniqueness`).

## Where each field comes from

| field of `Causal.CBG.KGeometry` | source |
|---|---|
| `isMor_mono`, `isMor_of_locally`, `isMor_id`, `isMor_comp`, `isMor_congr`, `isMor_inv` | `TimeOrientation.IsMorOn` |
| `isEMorphismOn_of_isMor`, `absolutelyMinimalOn` | `IsMorOn.isEMorphismOn`, `causality_absolutelyMinimalOn` |
| `restrict`, `isMor_corestrict_iff` | `LorentzStructure.restrict`, `InClass.restrict` (**uses `PassesToOpens`**) |
| `transport`, `isMor_transport`, `glue` | `LorentzStructure.transport`, `InClass.glue` (**use `IsLocalClass`**) |
| `rigid` | `TimeOrientation.isRigidFor`, Sbierski's Lemma 3.1 |
| `sing`, `isMor_sing` | empty: a smooth spacetime has no singular point |
| the facts A2 on globally hyperbolic spacetimes, the compact slabs | `Metric.IsCkMetric.a2Facts` |
| `secondCountable_of_cauchy` | `TimeOrientation.secondCountable_of_cauchy` (Geroch) |
| `restart_future`, `restart_past` | `LorentzStructure.restart_future`, `restart_past`, Theorem 3.6 (**use `LocalUniqueness`**) |

## Hypothesis checklist

| Sbierski, `Maximal_GHD2.tex` | here |
|---|---|
| « all manifolds and tensor fields … are smooth » (l.340) | carried: C^∞ atlas, metric and morphisms; the orienting field is continuous |
| « connected and time oriented » (l.343) | the time orientation is in the structure; connectedness is asked where `Causal.CBG` asks it |
| dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`, both finite; `d = 0` is not excluded |
| `Ric(g) = 0` (l.345) | replaced by the class `P`. For other equations « exactly the same proof applies », « as long as a local existence and uniqueness statement holds » (l.345) |
| Theorem 2.6, local uniqueness | named hypothesis `LocalUniqueness E K P`, which for `Ric = 0` is a theorem, `vacuumLocalUniqueness` |
| a vacuum metric is vacuum on an open subset (used at l.501) | named hypothesis `PassesToOpens` |

## SCOPE (disclosed)

* `P` is an arbitrary class with these properties. The class of the Ricci-flat metrics is `IsRicciFlat`, and its geometry is
  `vacuumGeometry` (`Lorentz/Ricci/`), under `LocalUniqueness`, which is `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`).
* The model space `E` and the spacetimes are in one universe, as `Causal.CBG.PreGeometry` asks.
* A structure carries an atlas, not a maximal one (`Lorentz/StructureGlue/Structure`); morphisms do not see the difference.
* For the class of all smooth metrics in dimension two `LocalUniqueness` is false (`not_localUniqueness_all`): this file
  builds no geometry there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}

/-- **The smooth time-oriented Lorentzian structures of a class `P` of metrics**, with their causality and their
morphisms: the data of a `Causal.CBG.Geometry`. Nothing is asked of `P`. -/
def classPreGeometry (P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) : Causal.CBG.PreGeometry.{u} where
  Str M _ := {s : LorentzStructure E ∞ ∞ M // s.InClass P}
  causality s := s.1.causality
  IsMor s t W f := s.1.IsMor t.1 W f

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem three_le_infty : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

variable [FiniteDimensional ℝ E]

/-- A morphism of the class is a morphism of the causalities. -/
theorem classPreGeometry_isEMorphismOn {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {s : (classPreGeometry P).Str M} {t : (classPreGeometry P).Str N} {W : Opens M} {f : M → N}
    (hf : (classPreGeometry P).IsMor s t W f) :
    Causal.IsEMorphismOn ((classPreGeometry P).causality s) ((classPreGeometry P).causality t) W f := by
  letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1
  exact TimeOrientation.IsMorOn.isEMorphismOn (τN := s.1.τ) (τM := t.1.τ) (n := ∞) rfl hf (by simp)

/-- The facts A2 for a globally hyperbolic spacetime of the class; there is no singular point. -/
theorem classPreGeometry_a2Facts {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (s : (classPreGeometry P).Str M) (h : ((classPreGeometry P).causality s).GloballyHyperbolic) :
    Causal.CBG.A2Facts ((classPreGeometry P).causality s) ∅ := by
  letI := s.1.cs; haveI := s.1.man; haveI := s.1.man1
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le two_le_infty
  exact s.1.isCk.a2Facts (τ := s.1.τ) (by simp) h

/-- **Geroch**: a connected Hausdorff spacetime of the class is second countable. -/
theorem classPreGeometry_secondCountable {M : Type u} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    (s : (classPreGeometry P).Str M) : SecondCountableTopology M := by
  letI := s.1.cs; haveI := s.1.man; haveI := s.1.man1
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le three_le_infty
  exact Metric.secondCountableTopology (s.1.isCk.of_le two_le_infty)

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **The geometry of a class of smooth Lorentzian metrics with local uniqueness**: every localisation property that the
theorem on maximal Cauchy developments consumes (`Causal.CBG.Geometry`), and the facts on `≪` and `K^±` (`Causal.CBG.KGeometry`), for the smooth time-oriented metrics of a class
`P` that is local, kept by isometries, passes to open subsets, and has local uniqueness for the hypersurfaces modelled on
`K`, `dim K + 1 = dim E`. The module docstring says where each field comes from. -/
def classGeometry (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
    (huniq : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E) : Causal.CBG.KGeometry.{u} where
  toPreGeometry := classPreGeometry P
  isMor_mono {M N _ _ s t W W' f} h hW := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1
    exact TimeOrientation.IsMorOn.mono (τN := s.1.τ) (τM := t.1.τ) h hW
  isMor_of_locally {M N _ _ s t W f} h := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1
    exact TimeOrientation.IsMorOn.of_locally (τN := s.1.τ) (τM := t.1.τ) h
  isMor_id {M _} s W := by
    letI := s.1.cs; haveI := s.1.man1
    exact TimeOrientation.IsMorOn.id s.1.τ _ W
  isMor_comp {M N Q _ _ _ s t r W V f g} hg hf h := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1; letI := r.1.cs; haveI := r.1.man1
    exact TimeOrientation.IsMorOn.comp (τN := s.1.τ) (τM := t.1.τ) (τP := r.1.τ) (n := ∞) (by simp) hg hf h
  isMor_congr {M N _ _ s t W f g} hf h := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1
    exact TimeOrientation.IsMorOn.congr (τN := s.1.τ) (τM := t.1.τ) hf h
  isEMorphismOn_of_isMor h := classPreGeometry_isEMorphismOn h
  absolutelyMinimalOn {M _} s W := by
    letI := s.1.cs; haveI := s.1.man1
    exact TimeOrientation.causality_absolutelyMinimalOn s.1.τ W
  isMor_inv {M N _ _ _ s t W f} h hi := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1; haveI := s.1.man; haveI := t.1.man
    exact TimeOrientation.IsMorOn.inv (τN := s.1.τ) (τM := t.1.τ) (n := ∞) rfl h (by simp) hi
  restrict s W := ⟨s.1.restrict W, s.2.restrict hopen W⟩
  isMor_corestrict_iff s W t V g := LorentzStructure.isMor_restrict_iff (by simp) s.1 W t.1 V g
  transport e s := ⟨s.1.transport (by simp) e, s.2.transport hloc (by simp) e⟩
  isMor_transport e s := s.1.isMor_transport (by simp) e
  glue {Z} _ _ _ {ι} M _ s e he hcov htrans := by
    obtain ⟨t, ht, h⟩ := LorentzStructure.InClass.glue hloc two_le_infty (by simp) M (fun i ↦ (s i).1)
      (fun i ↦ (s i).2) e he hcov htrans
    exact ⟨⟨t, ht⟩, h⟩
  rigid {M N _ _ _} s t := by
    letI := s.1.cs; haveI := s.1.man1; letI := t.1.cs; haveI := t.1.man1; haveI := s.1.man; haveI := t.1.man
    haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le three_le_infty
    haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le three_le_infty
    exact TimeOrientation.isRigidFor rfl (s.1.isCk.of_le two_le_infty) (t.1.isCk.of_le two_le_infty) s.1.τ t.1.τ
      two_le_infty
  sing _ _ := ∅
  isMor_sing _ _ _ _ _ := Iff.rfl
  causallyArcConnected s h := (classPreGeometry_a2Facts s h).causallyArcConnected
  tarentin s h := (classPreGeometry_a2Facts s h).tarentin
  pushUp s h := (classPreGeometry_a2Facts s h).pushUp
  stronglyTarentinFuture s h := (classPreGeometry_a2Facts s h).stronglyTarentinFuture
  stronglyTarentinPast s h := (classPreGeometry_a2Facts s h).stronglyTarentinPast
  chronalPastEmpty s h := (classPreGeometry_a2Facts s h).chronalPastEmpty
  kPast s h := (classPreGeometry_a2Facts s h).kPast
  kPastDense s h := (classPreGeometry_a2Facts s h).kPastDense
  isCompact_Jplus_inter_Jminus s h := (classPreGeometry_a2Facts s h).isCompact_Jplus_inter_Jminus
  isCompact_Jminus_inter_Jplus s h := (classPreGeometry_a2Facts s h).isCompact_Jminus_inter_Jplus
  secondCountable_of_cauchy {M _ _ _} s := by
    letI := s.1.cs; haveI := s.1.man; haveI := s.1.man1
    haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le three_le_infty
    exact TimeOrientation.secondCountable_of_cauchy (s.1.isCk.of_le two_le_infty) s.1.τ
  restart_future s t U ψ S hψ hinj hGM hGN _ _ hSU hS hSU' hS' _ p q hp h310 hpq :=
    LorentzStructure.restart_future huniq hK s.2 t.2 hψ hinj hGM hGN hSU hS hSU' hS' hp h310 hpq
  restart_past s t U ψ S hψ hinj hGM hGN _ _ hSU hS hSU' hS' _ p q hp h310 hpq :=
    LorentzStructure.restart_past huniq hK s.2 t.2 hψ hinj hGM hGN hSU hS hSU' hS' hp h310 hpq

end Lorentz
