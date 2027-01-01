import Causal.InducedChronology

/-!
# Four collapses, and what each one means

Layer 1: no model. No paper label is certified. For the section « causality-induced chronological relations » of the lecture notes
`lectures/ett` (DEC-395). The modules `Causal.Model.Collapse*` read each counter-example of the notes as the failure of one equality between
two notions. This module names the equalities. `C.core` is the open core of `≤` (`Causal.InducedChronology`): the largest causally open causality
inside `≤`.

| name | equality | Lean |
|---|---|---|
| (A) | `≤` is its open core | `CoreCollapse` |
| (B) | for the core, the opening to the future is the opening to the past | `SidesCollapse` |
| (C) | `≪` is the opening to the future of the core | `ChronologyCollapse` |
| (D) | for the core, the relative openings `K⁻`, `K⁺` are the one-sided openings, in the open set `U` | `ReachCollapse U` |

(B) and (D) are asked for the core, and not for `≤`. If (A) holds there is no difference (`margin_core_iff`). If (A) fails, (B) and (D) for `≤` may
fail for the same reason (`Causal.Model.CollapseBubble`), and nothing would be independent.

## What is proved

* `coreCollapse_iff`: (A) is « causally open ».
* `sidesCollapse_of_core`, `reachCollapse_of_core`: if, for the core, each point is a limit of the interiors of its past and of its future, (B) and (D)
  hold.
  `sidesCollapse_of_chronalNeighbours`, `reachCollapse_of_chronalNeighbours`: so they hold if `≪` has a point before and a point after
  each point. So (B) and (D) fail only if `≪` has an empty past or an empty future somewhere.
* `pushUp_iff_collapses`: with such a `≪`, push-up is (A) and (C).
* `ChronologyCollapse.margin_dual`: (C) gives half of (B).
* `mem_Kminus_of_within`: a sufficient condition for `x ∈ K⁻(y)`, for a point with a small past.
* **`chronologyCollapse_of_local`**: with such a `≪`, it suffices to check (C) on arbitrarily small open sets around each point.
* `coreCollapse_dual`, `sidesCollapse_dual`, `reachCollapse_dual`, `chronologyCollapse_dual`: what becomes of them if the time is reversed. (C) is not symmetric: for the
  opposite causality it says that `≪` is the opening to the past.

## Hypothesis checklist

| the notes | here |
|---|---|
| `M` Hausdorff with a countable basis | ⚠ weakened: first countable for (D), nothing elsewhere |
| every open set `U` | ✓ in (A), (B), (C); (D) has `U` as a parameter |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace Relation

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {U : Opens M} {x y : M}

/-! ## The four equalities -/

/-- **(A)** `≤` is its open core. -/
def CoreCollapse (C : Causality M) : Prop := ∀ U x y, C.core.le U x y ↔ C.le U x y

/-- **(B)** For the core, the opening to the future is the opening to the past. -/
def SidesCollapse (C : Causality M) : Prop := ∀ U x y, C.core.Margin U x y ↔ C.core.dual.Margin U y x

/-- **(C)** `≪` is the opening to the future of the core. -/
def ChronologyCollapse (C : Causality M) : Prop := ∀ U x y, C.lt U x y ↔ C.core.Margin U x y

/-- **(D)** For the core, in `U`, the relative openings are the one-sided openings: `K⁻` is the opening to the future, `K⁺` the opening to the past. -/
def ReachCollapse (C : Causality M) (U : Opens M) : Prop :=
  ∀ x y, (x ∈ C.core.Kminus U {y} ↔ C.core.Margin U x y) ∧ (y ∈ C.core.Kplus U {x} ↔ C.core.dual.Margin U y x)

/-! ## When they hold -/

theorem coreCollapse_iff : C.CoreCollapse ↔ C.CausallyOpen := core_eq_iff

/-- If `≤` is causally open, the openings of the core are those of `≤`. -/
theorem margin_core_iff (h : C.CoreCollapse) : (C.core.Margin U x y ↔ C.Margin U x y) ∧ (C.core.dual.Margin U y x ↔ C.dual.Margin U y x) :=
  ⟨margin_congr_le h, margin_congr_le (C := C.core.dual) (D := C.dual) fun U x y => h U y x⟩

theorem Jminus_core (h : C.CoreCollapse) (A : Set M) : C.core.Jminus U A = C.Jminus U A := Jminus_congr_le h U A

theorem Jplus_core (h : C.CoreCollapse) (A : Set M) : C.core.Jplus U A = C.Jplus U A := Jplus_congr_le h U A

/-- If `≤` is causally open, the relative openings of the core are those of `≤`. -/
theorem K_core_iff (h : C.CoreCollapse) : (x ∈ C.core.Kminus U {y} ↔ x ∈ C.Kminus U {y}) ∧ (y ∈ C.core.Kplus U {x} ↔ y ∈ C.Kplus U {x}) := by
  simp only [mem_Kminus_singleton, mem_Kplus_singleton, Jminus_core h, Jplus_core h, and_self]

theorem sidesCollapse_of_core (h : C.core.InteriorNeighbours) : C.SidesCollapse := fun _ _ _ => margin_iff_dual C.core_causallyOpen h

theorem reachCollapse_of_core [FirstCountableTopology M] (h : C.core.InteriorNeighbours) (U : Opens M) : C.ReachCollapse U := fun _ _ => by
  obtain ⟨-, h2, -, h4, h5⟩ := openings_collapse (U := U) C.core_causallyOpen h
  exact ⟨h4, h5.trans h2.symm⟩

/-- With a point just before and a point just after each point, for `≪`, (B) holds. -/
theorem sidesCollapse_of_chronalNeighbours (h : C.ChronalNeighbours) : C.SidesCollapse := sidesCollapse_of_core (core_interiorNeighbours h)

/-- With a point just before and a point just after each point, for `≪`, (D) holds. -/
theorem reachCollapse_of_chronalNeighbours [FirstCountableTopology M] (h : C.ChronalNeighbours) (U : Opens M) : C.ReachCollapse U :=
  reachCollapse_of_core (core_interiorNeighbours h) U

/-- If `≤` is causally open and in the classical case, (A), (B) and (D) hold. -/
theorem collapses_of_classical [FirstCountableTopology M] (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) :
    C.CoreCollapse ∧ C.SidesCollapse ∧ ∀ U, C.ReachCollapse U :=
  have hA := coreCollapse_iff.2 hO
  have h := (interiorNeighbours_congr_le hA).2 hI
  ⟨hA, sidesCollapse_of_core h, reachCollapse_of_core h⟩

/-- (A) and (B) in the classical case, with nothing on the topology. -/
theorem collapses_of_classical' (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : C.CoreCollapse ∧ C.SidesCollapse :=
  have hA := coreCollapse_iff.2 hO
  ⟨hA, sidesCollapse_of_core ((interiorNeighbours_congr_le hA).2 hI)⟩

/-- **Push-up is (A) and (C).** -/
theorem pushUp_iff_collapses (hN : C.ChronalNeighbours) : C.PushUp ↔ C.CoreCollapse ∧ C.ChronologyCollapse := pushUp_iff_collapse hN

/-- (C) gives half of (B), since `{x | x ≪ y}` is open. -/
theorem ChronologyCollapse.margin_dual (h : C.ChronologyCollapse) (hxy : C.core.Margin U x y) : C.core.dual.Margin U y x :=
  interior_maximal (fun w hw => by simpa using core_of_lt hw) (C.isOpen_lt_left U y) ((h U x y).2 hxy)

/-- If a neighbourhood of `x` *in the past of `y`* is before `w`, and `w` opens on `y`, then `x ∈ K⁻(y)`. Nothing is asked on the other points near `x`:
this is the case of a point of a line which only the line reaches. -/
theorem mem_Kminus_of_within {w : M} (h : ∀ᶠ v in 𝓝[C.Jminus U {y}] x, C.le U v w) (hx : C.le U x y) (h' : C.Margin U w y) :
    x ∈ C.Kminus U {y} := by
  rw [mem_Kminus_singleton]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (margin_iff_mem_nhds.1 h'))
  have hm : C.Jminus U {y} ∩ ⋂ n ≥ N, C.Jminus U {u n} ∈ 𝓝[C.Jminus U {y}] x := by
    filter_upwards [h, self_mem_nhdsWithin] with v hv hvy
    refine ⟨hvy, mem_iInter₂.2 fun n hn => ?_⟩
    rw [Precausality.mem_Jminus_singleton]
    exact C.le_trans hv (by simpa using hN n hn)
  exact ⟨N, by simpa using hx, hm⟩

/-- A point which opens on another one, with no `≪` between them, contradicts (C). -/
theorem not_chronologyCollapse (h : C.Margin U x y) (hA : C.CoreCollapse) (hn : ¬ C.lt U x y) : ¬ C.ChronologyCollapse := fun hC =>
  hn ((hC U x y).2 ((margin_core_iff hA).1.2 h))

/-- **(C) from small open sets**: with a point just before and a point just after each point, for `≪`, it suffices that each point has arbitrarily small
open neighbourhoods `O` on which the opening of the core implies `≪_O`. -/
theorem chronologyCollapse_of_local (hN : C.ChronalNeighbours)
    (h : ∀ W : Opens M, ∀ x ∈ W, ∃ O : Opens M, O ≤ W ∧ x ∈ O ∧ ∀ a b, C.core.Margin O a b → C.lt O a b) : C.ChronologyCollapse := by
  refine fun U x y => ⟨lt_core_margin, fun hxy => ?_⟩
  have hg := ((C.core.chronology C.core_causallyOpen (core_interiorNeighbours hN)).glues U
    {O | O ≤ U ∧ ∀ a b, C.core.Margin O a b → C.lt O a b}
    (fun x hx => by obtain ⟨O, h1, h2, h3⟩ := h U x hx; exact ⟨O, ⟨h1, h3⟩, h2⟩) U le_rfl x y).2 hxy
  have step : ∀ a b, (∃ O ∈ {O : Opens M | O ≤ U ∧ ∀ a b, C.core.Margin O a b → C.lt O a b}, C.core.Margin (U ⊓ O) a b) → C.lt U a b := by
    rintro a b ⟨O, ⟨h1, h2⟩, h3⟩
    exact C.lt_mono h1 (h2 _ _ (Margin.mono inf_le_right h3))
  clear hxy
  induction hg with
  | single h => exact step _ _ h
  | tail _ h ih => exact C.lt_trans ih (step _ _ h)

/-! ## Time reversal -/

theorem coreCollapse_dual : C.dual.CoreCollapse ↔ C.CoreCollapse :=
  ⟨fun h U x y => core_dual_le.symm.trans (h U y x), fun h U x y => core_dual_le.trans (h U y x)⟩

/-- The openings of the core of the opposite causality. -/
theorem core_margin_dual : (C.dual.core.Margin U y x ↔ C.core.dual.Margin U y x) ∧ (C.dual.core.dual.Margin U x y ↔ C.core.Margin U x y) :=
  ⟨margin_congr_le fun _ _ _ => core_dual_le, margin_congr_le fun _ _ _ => core_dual_le⟩

theorem sidesCollapse_dual : C.dual.SidesCollapse ↔ C.SidesCollapse := by
  constructor
  · intro h U x y
    exact (core_margin_dual.2.symm.trans (h U y x).symm).trans core_margin_dual.1
  · intro h U x y
    exact (core_margin_dual.1.trans (h U y x).symm).trans core_margin_dual.2.symm

theorem reachCollapse_dual : C.dual.ReachCollapse U ↔ C.ReachCollapse U := by
  have key : ∀ x y : M, (x ∈ C.dual.core.Kminus U {y} ↔ x ∈ C.core.Kplus U {y}) ∧ (y ∈ C.dual.core.Kplus U {x} ↔ y ∈ C.core.Kminus U {x}) := by
    intro x y
    have h1 : ∀ z, C.dual.core.Jminus U {z} = C.core.Jplus U {z} := fun z => by ext w; simpa using core_dual_le
    have h2 : ∀ z, C.dual.core.Jplus U {z} = C.core.Jminus U {z} := fun z => by ext w; simpa using core_dual_le
    simp only [mem_Kminus_singleton, mem_Kplus_singleton, h1, h2, and_self]
  constructor
  · intro h x y
    exact ⟨(key y x).2.symm.trans ((h y x).2.trans core_margin_dual.2), (key y x).1.symm.trans ((h y x).1.trans core_margin_dual.1)⟩
  · intro h x y
    exact ⟨(key x y).1.trans ((h y x).2.trans core_margin_dual.1.symm), (key x y).2.trans ((h y x).1.trans core_margin_dual.2.symm)⟩

/-- (C) for the opposite causality: `≪` is the opening to the past of the core. -/
theorem chronologyCollapse_dual : C.dual.ChronologyCollapse ↔ ∀ U x y, C.lt U x y ↔ C.core.dual.Margin U y x :=
  ⟨fun h U x y => (h U y x).trans core_margin_dual.1, fun h U x y => (h U y x).trans core_margin_dual.1.symm⟩

end Causality

end Causal
