import Causal.GalileoCurveForm
import Causal.Model.CompactSlabs
import Causal.Model.MarginTools
import Causal.Model.StaticCauchy
import Causal.PuncturedChronology
import Causal.PushUpOfMinimalLocal

/-!
# Static spacetimes, lines, Galileo's spacetime: the classical case

Examples of `lectures/ett`, chapters 1 and 2, for the theory with one relation (`Causal.Margin`). No paper label is certified.

## What is proved

| example | theorem |
|---|---|
| static spacetime `ℝ × X` (`def:static`) | `staticCausality_classical`, `staticCausality_lt_iff_margin` |
| Minkowski space | `minkowski_classical`, `minkowski_margin_iff` |
| an open set of them | `staticCausality_onOpen_classical`, `minkowski_onOpen_classical` |
| time-like and light-like lines (`ex:lines`) | `timelikeLine_le_eq_lightlikeLine_le`, `timelikeLine_classical`, `lightlikeLine_classical`, `lightlikeLine_margin_iff` |
| a missing chronology (`ex:punctured`), half a chronology (`ex:half-chronology`) | `puncturedChronology_classical`, `halfChronoLine_classical` |
| space-like line | `spacelikeLine_margin_facts` |
| Galileo's spacetime (`ex:galileo`) | `galileoCurve_classical`, `galileoCurve_margin_iff` |

* All of them but the space-like line are tarentin, causally open and in the classical case (`Causality.InteriorNeighbours`).
* `≪ = ≺` in the static spacetimes, on the time-like line, and in Galileo's spacetime.
* **Four examples of the notes are one spacetime for the theory with one relation**: the time-like line, the light-like line, the line
  with a missing chronology and the line with half a chronology have the same relations `≤_U`
  (`timelikeLine_le_eq_lightlikeLine_le`, `timelikeLine_le_eq_puncturedChronology_le`, `timelikeLine_le_eq_halfChronoLine_le`), so
  the same `≺`, which is `≪` of the time-like line.
* The space-like line is causally open, and it is not tarentin.

## Hypothesis checklist

| the notes | here |
|---|---|
| `X` a separable geodesic space | ⚠ weakened: `GeodesicSpace X`, not separable |
| `n ≥ 1` in Galileo's spacetime | ⚠ weakened: every `n` |
| Galileo's spacetime by the curves along which the time increases | ✓ `galileoCurve` |

## SCOPE (disclosed)

* Galileo's first formula (`eq:galileo-wrong` of the notes) does not glue, and it is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace

universe u

/-! ## 1. Static spacetimes -/

section Static

variable {X : Type u} [MetricSpace X] [GeodesicSpace X]

/-- **A static spacetime is tarentin, causally open, in the classical case, and `≪ = ≺` on every open set.** -/
theorem staticCausality_classical : (staticCausality X).Tarentin ∧ (staticCausality X).CausallyOpen ∧
    (staticCausality X).InteriorNeighbours ∧ ∀ U x y, (staticCausality X).lt U x y ↔ (staticCausality X).Margin U x y :=
  staticCausality.pushUp.classical staticCausality.chronalNeighbours

theorem staticCausality_lt_iff_margin {U : Opens (ℝ × X)} {x y : ℝ × X} :
    (staticCausality X).lt U x y ↔ (staticCausality X).Margin U x y := staticCausality_classical.2.2.2 U x y

/-- On the whole space, `p ≺ q` is `d(x, x') < t' - t`. -/
theorem staticCausality_margin_iff {p q : ℝ × X} : (staticCausality X).Margin ⊤ p q ↔ dist p.2 q.2 < q.1 - p.1 := by
  rw [← staticCausality_lt_iff_margin, staticCausality.lt_top_iff]

/-- **The same for each open set, seen as a spacetime.** -/
theorem staticCausality_onOpen_classical (W : Opens (ℝ × X)) : (GluedCausality.onOpen (staticCausality X) W).Tarentin ∧
    (GluedCausality.onOpen (staticCausality X) W).CausallyOpen ∧ (GluedCausality.onOpen (staticCausality X) W).InteriorNeighbours ∧
    ∀ U x y, (GluedCausality.onOpen (staticCausality X) W).lt U x y ↔ (GluedCausality.onOpen (staticCausality X) W).Margin U x y := by
  have hO := (staticCausality_classical (X := X)).2.1.onOpen W
  have hI := (staticCausality_classical (X := X)).2.2.1.onOpen W
  exact ⟨hO.tarentin hI, hO, hI, fun U x y => staticCausality_lt_iff_margin.trans Causality.margin_onOpen_iff.symm⟩

end Static

/-- **Minkowski space.** -/
theorem minkowski_classical (n : ℕ) : (minkowski n).Tarentin ∧ (minkowski n).CausallyOpen ∧ (minkowski n).InteriorNeighbours ∧
    ∀ U x y, (minkowski n).lt U x y ↔ (minkowski n).Margin U x y := staticCausality_classical

theorem minkowski_margin_iff {n : ℕ} {p q : Minkowski n} : (minkowski n).Margin ⊤ p q ↔ dist p.2 q.2 < q.1 - p.1 :=
  staticCausality_margin_iff

/-- **The open sets of Minkowski space.** -/
theorem minkowski_onOpen_classical {n : ℕ} (W : Opens (Minkowski n)) : (GluedCausality.onOpen (minkowski n) W).Tarentin ∧
    (GluedCausality.onOpen (minkowski n) W).CausallyOpen ∧ (GluedCausality.onOpen (minkowski n) W).InteriorNeighbours ∧
    ∀ U x y, (GluedCausality.onOpen (minkowski n) W).lt U x y ↔ (GluedCausality.onOpen (minkowski n) W).Margin U x y :=
  staticCausality_onOpen_classical W

/-! ## 2. The lines -/

/-- **For `≤` alone, the time-like line and the light-like line are the same spacetime.** -/
theorem timelikeLine_le_eq_lightlikeLine_le : timelikeLine.le = lightlikeLine.le := rfl

theorem timelikeLine_le_eq_halfChronoLine_le : timelikeLine.le = halfChronoLine.le := rfl

theorem timelikeLine_le_eq_puncturedChronology_le : timelikeLine.le = puncturedChronology.le := rfl

/-- **The time-like line.** -/
theorem timelikeLine_classical : timelikeLine.Tarentin ∧ timelikeLine.CausallyOpen ∧ timelikeLine.InteriorNeighbours ∧
    ∀ U x y, timelikeLine.lt U x y ↔ timelikeLine.Margin U x y := timelikeLine_pushUp.classical timelikeLine_chronalNeighbours

/-- A causality of `ℝ` with the relations `≤_U` of the time-like line is in the classical case, and its `≺` is `≪` of the time-like
line. -/
theorem classical_of_timelikeLine_le {C : Causality ℝ} (h : timelikeLine.le = C.le) : C.Tarentin ∧ C.CausallyOpen ∧
    C.InteriorNeighbours ∧ ∀ U x y, C.Margin U x y ↔ x < y ∧ Icc x y ⊆ (U : Set ℝ) := by
  have h' : ∀ U x y, C.le U x y ↔ timelikeLine.le U x y := fun U x y => by rw [h]
  obtain ⟨h1, h2, h3, h4⟩ := timelikeLine_classical
  exact ⟨(Causality.tarentin_congr_le h').2 h1, (Causality.causallyOpen_congr_le h').2 h2,
    (Causality.interiorNeighbours_congr_le h').2 h3,
    fun U x y => (Causality.margin_congr_le h').trans ((h4 U x y).symm.trans timelikeLine_lt)⟩

/-- **The light-like line** is in the classical case for `≤`; its `≺` is `≪` of the time-like line, while its `≪` is empty. -/
theorem lightlikeLine_classical : lightlikeLine.Tarentin ∧ lightlikeLine.CausallyOpen ∧ lightlikeLine.InteriorNeighbours ∧
    ∀ U x y, lightlikeLine.Margin U x y ↔ x < y ∧ Icc x y ⊆ (U : Set ℝ) := classical_of_timelikeLine_le rfl

theorem lightlikeLine_margin_iff {U : Opens ℝ} {x y : ℝ} : lightlikeLine.Margin U x y ↔ timelikeLine.lt U x y :=
  lightlikeLine_classical.2.2.2 U x y

/-- On the light-like line, `≪` is not `≺`. -/
theorem lightlikeLine_lt_ne_margin : ¬ ∀ U x y, lightlikeLine.lt U x y ↔ lightlikeLine.Margin U x y := fun h =>
  (h ⊤ 0 1).2 ((lightlikeLine_classical.2.2.2 ⊤ 0 1).2 ⟨one_pos, fun _ _ => trivial⟩)

/-- **The line with half a chronology**: the same. -/
theorem halfChronoLine_classical : halfChronoLine.Tarentin ∧ halfChronoLine.CausallyOpen ∧ halfChronoLine.InteriorNeighbours ∧
    ∀ U x y, halfChronoLine.Margin U x y ↔ x < y ∧ Icc x y ⊆ (U : Set ℝ) := classical_of_timelikeLine_le rfl

/-- On this line, `≪` is not `≺`: `-3 ≺ -2` and not `-3 ≪ -2`. -/
theorem halfChronoLine_lt_ne_margin : ¬ ∀ U x y, halfChronoLine.lt U x y ↔ halfChronoLine.Margin U x y := fun h => by
  have h1 := (h ⊤ (-3) (-2)).2 ((halfChronoLine_classical.2.2.2 ⊤ _ _).2 ⟨by norm_num, fun _ _ => trivial⟩)
  rw [halfChronoLine_lt] at h1
  linarith [h1.1]

/-- **The line with a missing chronology**: the same. -/
theorem puncturedChronology_classical : puncturedChronology.Tarentin ∧ puncturedChronology.CausallyOpen ∧
    puncturedChronology.InteriorNeighbours ∧ ∀ U x y, puncturedChronology.Margin U x y ↔ x < y ∧ Icc x y ⊆ (U : Set ℝ) :=
  classical_of_timelikeLine_le rfl

/-- **The space-like line** is causally open, not tarentin, and no point has an interior before it or after it. -/
theorem spacelikeLine_margin_facts : spacelikeLine.CausallyOpen ∧ ¬ spacelikeLine.Tarentin ∧ ¬ spacelikeLine.InteriorNeighbours ∧
    ∀ U x y, ¬ spacelikeLine.Margin U x y := by
  have hJ : ∀ (U : Opens ℝ) (x : ℝ), spacelikeLine.Jplus U {x} ⊆ {x} := fun U x y hy => by
    have : x = y ∧ x ∈ U := by simpa using hy
    exact this.1.symm
  have hm : ∀ (U : Opens ℝ) (x y : ℝ), ¬ spacelikeLine.Margin U x y := fun U x y h => by
    have := interior_mono (hJ U x) h
    rwa [interior_singleton] at this
  refine ⟨spacelikeLine_causallyOpen, spacelikeLine_not_tarentin, fun h => ?_, hm⟩
  obtain ⟨y, hy⟩ := (h ⊤ 0 trivial).2
  exact hm _ _ _ hy

/-! ## 3. Galileo's spacetime -/

/-- **Galileo's spacetime is tarentin, causally open, in the classical case, and `≪ = ≺`.** -/
theorem galileoCurve_classical (n : ℕ) : (galileoCurve n).Tarentin ∧ (galileoCurve n).CausallyOpen ∧
    (galileoCurve n).InteriorNeighbours ∧ ∀ U x y, (galileoCurve n).lt U x y ↔ (galileoCurve n).Margin U x y :=
  galileoCurve_pushUp.classical galileoCurve_chronalNeighbours

/-- On the whole space, `p ≺ q` if and only if `p` is earlier than `q`. -/
theorem galileoCurve_margin_iff {n : ℕ} {p q : ℝ × (Fin n → ℝ)} : (galileoCurve n).Margin ⊤ p q ↔ p.1 < q.1 := by
  rw [← (galileoCurve_classical n).2.2.2, galileoCurve_lt_top]

end Causal
