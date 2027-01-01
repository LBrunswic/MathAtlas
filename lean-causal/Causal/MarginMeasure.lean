import Causal.Margin
import Causal.MeasureLocal
import Causal.MeasureRemarks
import Causal.CompactSlabsBase
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Irrational

/-!
# Clocks with one relation: margins and measures

Layer 1: no metric. No paper label is certified. The author decided on 2027-01-01 that the lecture notes `lectures/ett` are rebuilt on the
relations `≤_U` alone. This module does it for the chapter on clocks: the margin `≺` of `Causal.Margin` takes the place of `K⁻`
(`def:reach`) in the definition of an admissible measure (`def:admissible`). Nothing here reads `C.lt`.

> Let `μ` be a finite Borel measure on `M`. It is *admissible for the past* if (a) for every `A ⊂ M`, the points of `J⁻(A)` which are
> before no point of `A` with a margin are negligible; (b) if `x ≤ y` and `x ≠ y`, then `J⁻(y) ∖ J⁻(x)` is not negligible.

## What is proved

* **`Kminus_subset_MarginPast`**: what is reached continuously from `x` is before `x` with a margin, in every open set `U`.
  **`Kminus_eq_MarginPast`**: they are equal on a causally open spacetime whose points are limits of the interiors of their pasts and
  futures. `twoColourLine_Kminus_ne_MarginPast`: they may differ on a tarentin and causally open spacetime.
* `Tarentin.futureOpen_iff`: on a tarentin spacetime, « the future of an open set is open » says exactly that `z ≺ x ≤ y` implies `z ≺ y`.
* `MarginAdmissiblePast`, `MarginAdmissibleFuture` (the same for `C.dual`), and `…On U` for an open set `U`.
  **`AdmissiblePast.marginAdmissiblePast`**: an admissible measure is margin-admissible, so no measure is lost.
  `twoColourLine_marginAdmissiblePast`: there are more: a spacetime with a margin-admissible measure for the past and no admissible one.
* **`MarginAdmissiblePast.continuous_measure_Jminus`**, `MarginAdmissiblePast.measure_Jminus_lt`: if `≤` is closed, `x ↦ μ(J⁻(x))` is
  continuous and strictly increasing (`thm:volume`). `continuous_measure_Jminus_of_margin`: for the continuity, (a) is used for points only.
* **`exists_marginAdmissiblePast_of_local`** (`thm:local-measures`), and `exists_marginAdmissiblePast_of_local_trace`, under the
  hypotheses which the proof uses; `exists_marginAdmissibleFuture_of_local`.
* `MarginAdmissiblePast.isCausal`: a margin-admissible measure excludes time loops.

## Hypothesis checklist

| the notes | here |
|---|---|
| a measure is regular (`def:admissible`) | ⚠ weakened: not asked, and not used |
| (1): `J⁻(A) ∖ K⁻(A)` negligible for every `A` | ⚠ weakened: `J⁻(A)` minus what is before a point of `A` with a margin |
| (2): `J⁻(y) ∖ J⁻(x)` not negligible | ✓ carried |
| negligible: in a Borel set of measure `0` | ✓ `μ s = 0`, where `μ s` is the outer measure if `s` is not measurable |
| `thm:volume`: `≤` closed; Hausdorff, countable basis | ✓ closed; ⚠ weakened: `FirstCountableTopology`, and only for the continuity |
| `thm:local-measures`: causally arc-connected, `U` causally convex | ✓ carried; ⚠ weakened in `…_trace`: `≤_U` is the trace of `≤` on `U`, no curves |
| (2) of this theorem: `x ≤ y ⇒ K⁻(x) ⊆ K⁻(y)` | replaced by « the future of an open set is open »; in `…_trace` by `z ≺ x ≤ y ⇒ z ≺ y` |
| countable basis, Hausdorff | ⚠ weakened: `LindelofSpace`, no separation |

## SCOPE (disclosed)

* **Causal convexity is still used, for condition (b) only**: a point of `U` which is before `x` must be before `x` in `U`. It is not used
  for (a), since `z ≺_U x` implies `z ≺ x` for every open `U`. It cannot be omitted: on a time-like circle the future of an open set is
  open, each arc has an admissible measure, and the circle has none, by `MarginAdmissiblePast.isCausal`. (The circle is said here, not
  formalized.)
* **The line with two colours.** On `ℝ`, `x ≤_U y` if `x ≤ y`, `[x, y] ⊆ U`, and `x` is irrational if `y` is. Here
  `√2 ≺ 2`, but there are rational points near `√2`, which are before `2`, and irrational points near `2`, which are not after them. So
  `√2 ∉ K⁻(2)`. This spacetime is Hausdorff, locally compact, with a countable basis, but `≤` is not closed and it is not causally
  arc-connected (said here, not formalized). They differ also on a spacetime with these two properties, which is not locally compact: the
  non-negative functions of `C([0,1])` (`Causal.Model.CollapseOrdered`).
* Condition (a) is asked for every set `A`, as in the notes. For points only it gives the volume theorem, but the proof from local to
  global uses it for the set `J⁻(A) ∩ U`, even if `A` is a point.
* A measure on the open set `U` is a measure on `M` carried by `U`, as in `Causal.MeasureLocal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory Relation

open scoped ENNReal

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {U V : Opens M} {A B : Set M} {x y z : M}

/-! ## 1. The past with a margin, and the past which is reached continuously -/

/-- The points which are before a point of `A` with a margin, in `U`. -/
def MarginPast (C : Causality M) (U : Opens M) (A : Set M) : Set M := {z | ∃ a ∈ A, C.Margin U z a}

theorem mem_MarginPast : z ∈ C.MarginPast U A ↔ ∃ a ∈ A, C.Margin U z a := Iff.rfl

@[simp] theorem mem_MarginPast_singleton : z ∈ C.MarginPast U {x} ↔ C.Margin U z x := by
  simp [MarginPast]

theorem MarginPast_mono (h : A ⊆ B) : C.MarginPast U A ⊆ C.MarginPast U B :=
  fun _ ⟨a, ha, hz⟩ => ⟨a, h ha, hz⟩

theorem MarginPast_subset_Jminus : C.MarginPast U A ⊆ C.Jminus U A :=
  fun _ ⟨a, ha, hz⟩ => ⟨a, ha, hz.le⟩

/-- **What is reached continuously from `x` is before `x` with a margin.** Only a countable basis of neighbourhoods is used. -/
theorem Kminus_subset_MarginPast [FirstCountableTopology M] (U : Opens M) (A : Set M) :
    C.Kminus U A ⊆ C.MarginPast U A := by
  intro z hz
  obtain ⟨x, hx, h⟩ := mem_Kminus.1 hz
  refine ⟨x, hx, ?_⟩
  rw [margin_iff_mem_nhds]
  by_contra hN
  -- a sequence which tends to `x` out of `J⁺(z)`
  have h1 : x ∈ closure (C.Jplus U {z})ᶜ := by
    rw [closure_compl]
    exact fun h' => hN (mem_interior_iff_mem_nhds.1 h')
  obtain ⟨u, hu, hux⟩ := mem_closure_iff_seq_limit.1 h1
  obtain ⟨N, hzN⟩ := h u hux
  have h2 := (interiorWithin_subset hzN).2
  simp only [mem_iInter] at h2
  exact hu N (by simpa using h2 N le_rfl)

/-- `Kminus_subset_MarginPast`, at a point. -/
theorem margin_of_mem_Kminus [FirstCountableTopology M] (h : z ∈ C.Kminus U {x}) : C.Margin U z x :=
  mem_MarginPast_singleton.1 (Kminus_subset_MarginPast U {x} h)

/-- The future side. -/
theorem Kplus_subset_MarginPast_dual [FirstCountableTopology M] (U : Opens M) (A : Set M) :
    C.Kplus U A ⊆ C.dual.MarginPast U A := Kminus_subset_MarginPast (C := C.dual) U A

/-- If a neighbourhood of `z` is before `w`, and `w` is before `x` with a margin, then `z` is reached continuously from `x`. -/
theorem mem_Kminus_of_margin_of_margin {w : M} (h : C.dual.Margin U w z) (h' : C.Margin U w x) : z ∈ C.Kminus U {x} := by
  rw [mem_Kminus_singleton]
  intro u hu
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually (isOpen_interior.mem_nhds h'))
  have hzw : C.Jminus U {w} ∈ 𝓝 z := margin_iff_mem_nhds.1 h
  have hzx : C.le U z x := C.le_trans h.le h'.le
  refine ⟨N, mem_interiorWithin_of_mem_nhds (by simpa using hzx) (mem_of_superset hzw fun v hv => ?_)⟩
  have hvw : C.le U v w := by simpa using hv
  refine ⟨by simpa using C.le_trans hvw h'.le, ?_⟩
  simp only [mem_iInter]
  intro n hn
  have hwu : C.le U w (u n) := by simpa using interior_subset (hN n hn)
  simpa using C.le_trans hvw hwu

/-- **Equality**, on a causally open spacetime whose points are limits of the interiors of their pasts and futures. -/
theorem Kminus_eq_MarginPast [FirstCountableTopology M] (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) (U : Opens M)
    (A : Set M) : C.Kminus U A = C.MarginPast U A := by
  refine Subset.antisymm (Kminus_subset_MarginPast U A) ?_
  rintro z ⟨x, hx, h⟩
  refine Kminus_mono (singleton_subset_iff.2 hx) ?_
  -- a point `w` in the interior of the past of `x`, with `z ≺ w`
  let N : Opens M := U ⊓ ⟨_, C.isOpen_margin U z⟩
  obtain ⟨w, hw⟩ := (hI N x ⟨C.le_mem_right h.le, h⟩).1
  have hw' : C.dual.Margin N x w := hw
  have hwN : w ∈ N := C.le_mem_left hw'.le
  exact mem_Kminus_of_margin_of_margin ((margin_iff_dual hO hI).1 hwN.2)
    (Margin.mono inf_le_left ((margin_iff_dual hO hI).2 hw'))

/-- **On a tarentin spacetime, the openness of the futures of open sets is the second half of push-up.** -/
theorem Tarentin.futureOpen_iff (hT : C.Tarentin) :
    C.FutureOpen ↔ ∀ x y z, C.le ⊤ x y → C.Margin ⊤ z x → C.Margin ⊤ z y := by
  refine ⟨fun h x y z hxy hz => h.margin_of_le_right hz hxy, fun h => futureOpen_of_margin (fun x => ?_) h⟩
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨p, hp, q, -, hx⟩ := hT x N hN
  exact ⟨p, hp, interior_mono (fun w hw => hw.2) hx⟩

/-! ## 2. Measures which are admissible for the past, with margins -/

variable [MeasurableSpace M] {μ : Measure M} {W : Opens M}

/-- **Margin-admissible for the past.** `μ` is finite; if `x ≤ y` and `x ≠ y`, the past of `y` minus that of `x` is not negligible;
for every `A`, the points of `J⁻(A)` which are before no point of `A` with a margin are negligible. No regularity. The measure of a set
which is not measurable is the outer measure: « negligible » is « contained in a measurable set of measure `0` ». -/
structure MarginAdmissiblePast (C : Causality M) (μ : Measure M) : Prop where
  /-- finite -/
  finite : μ univ < ∞
  /-- condition (b): the past grows -/
  pos : ∀ ⦃x y : M⦄, C.le ⊤ x y → x ≠ y → 0 < μ (C.Jminus ⊤ {y} \ C.Jminus ⊤ {x})
  /-- condition (a): almost all the past is before with a margin -/
  null : ∀ A : Set M, μ (C.Jminus ⊤ A \ C.MarginPast ⊤ A) = 0

/-- **Margin-admissible for the future**: margin-admissible for the past of the opposite causality. -/
def MarginAdmissibleFuture (C : Causality M) (μ : Measure M) : Prop := C.dual.MarginAdmissiblePast μ

/-- The same for the open set `W` with its induced causality: a measure on `W` is a measure on `M` carried by `W`. -/
structure MarginAdmissiblePastOn (C : Causality M) (W : Opens M) (μ : Measure M) : Prop where
  /-- `μ` is a measure on `W` -/
  carried : μ (W : Set M)ᶜ = 0
  /-- finite -/
  finite : μ univ < ∞
  /-- condition (b) in `W` -/
  pos : ∀ ⦃x y : M⦄, C.le W x y → x ≠ y → 0 < μ (C.Jminus W {y} \ C.Jminus W {x})
  /-- condition (a) in `W` -/
  null : ∀ A : Set M, A ⊆ W → μ (C.Jminus W A \ C.MarginPast W A) = 0

/-- The same for the future. -/
def MarginAdmissibleFutureOn (C : Causality M) (W : Opens M) (μ : Measure M) : Prop := C.dual.MarginAdmissiblePastOn W μ

theorem dual_marginAdmissiblePast : C.dual.MarginAdmissiblePast μ ↔ C.MarginAdmissibleFuture μ := Iff.rfl

theorem dual_marginAdmissibleFuture : C.dual.MarginAdmissibleFuture μ ↔ C.MarginAdmissiblePast μ := Iff.rfl

theorem marginAdmissiblePastOn_top : C.MarginAdmissiblePastOn ⊤ μ ↔ C.MarginAdmissiblePast μ :=
  ⟨fun h => ⟨h.finite, h.pos, fun A => h.null A fun _ _ => trivial⟩,
    fun h => ⟨by rw [Opens.coe_top, compl_univ, measure_empty], h.finite, h.pos, fun A _ => h.null A⟩⟩

/-- **No measure is lost**: an admissible measure is margin-admissible. -/
theorem AdmissiblePast.marginAdmissiblePast [FirstCountableTopology M] (h : C.AdmissiblePast μ) : C.MarginAdmissiblePast μ :=
  ⟨h.finite, h.pos, fun A => measure_mono_null (sdiff_subset_sdiff_right (Kminus_subset_MarginPast ⊤ A)) (h.null A)⟩

/-- The future side. -/
theorem AdmissibleFuture.marginAdmissibleFuture [FirstCountableTopology M] (h : C.AdmissibleFuture μ) :
    C.MarginAdmissibleFuture μ := (dual_admissiblePast.2 h).marginAdmissiblePast

/-- The same on an open set. -/
theorem AdmissiblePastOn.marginAdmissiblePastOn [FirstCountableTopology M] (h : C.AdmissiblePastOn W μ) :
    C.MarginAdmissiblePastOn W μ :=
  ⟨h.carried, h.finite, h.pos, fun A hA =>
    measure_mono_null (sdiff_subset_sdiff_right (Kminus_subset_MarginPast W A)) (h.null A hA)⟩

theorem AdmissibleFutureOn.marginAdmissibleFutureOn [FirstCountableTopology M] (h : C.AdmissibleFutureOn W μ) :
    C.MarginAdmissibleFutureOn W μ := (dual_admissiblePastOn.2 h).marginAdmissiblePastOn

/-- Conversely, where `K⁻` is the past with a margin, a regular margin-admissible measure is admissible. -/
theorem MarginAdmissiblePast.admissiblePast [FirstCountableTopology M] (h : C.MarginAdmissiblePast μ) (hr : μ.Regular)
    (hO : C.CausallyOpen) (hI : C.InteriorNeighbours) : C.AdmissiblePast μ :=
  ⟨hr, h.finite, h.pos, fun A => by rw [Kminus_eq_MarginPast hO hI]; exact h.null A⟩

/-- A margin-admissible measure excludes time loops, by condition (b). -/
theorem MarginAdmissiblePast.isCausal (h : C.MarginAdmissiblePast μ) : C.IsCausal := by
  intro x y hxy hyx
  by_contra hne
  refine (h.pos hxy hne).ne' ?_
  rw [sdiff_eq_empty.2 (Precausality.Jminus_singleton_subset hyx), measure_empty]

theorem MarginAdmissibleFuture.isCausal (h : C.MarginAdmissibleFuture μ) : C.IsCausal :=
  fun _ _ hxy hyx => MarginAdmissiblePast.isCausal (C := C.dual) h hyx hxy

/-! ## 3. The volume of the past -/

/-- **The volume of the past is continuous**, if `≤` is closed and, for each `x`, the points of `J⁻(x)` which are not before `x` with a
margin are negligible. By dominated convergence. The measure is finite; it need not be regular. -/
theorem continuous_measure_Jminus_of_margin [FirstCountableTopology M] [OpensMeasurableSpace M] [IsFiniteMeasure μ]
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hn : ∀ x, μ (C.Jminus ⊤ {x} \ {z | C.Margin ⊤ z x}) = 0) :
    Continuous fun x => μ (C.Jminus ⊤ {x}) := by
  have hJ : ∀ x, IsClosed (C.Jminus ⊤ {x}) := isClosed_Jminus_singleton_of_isClosed_le hle
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 x) (hJ x).measurableSet (fun y => (hJ y).measurableSet)
    MeasurableSet.univ (measure_ne_top _ _) (Eventually.of_forall fun _ => subset_univ _) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hn x)] with z hz
  by_cases hzx : C.le ⊤ z x
  · have hb : C.Margin ⊤ z x := by
      by_contra h
      exact hz ⟨by simpa using hzx, h⟩
    filter_upwards [(C.isOpen_margin ⊤ z).mem_nhds hb] with y hy
    have hzy : C.le ⊤ z y := Margin.le hy
    simp [hzx, hzy]
  · have h1 : ∀ᶠ y in 𝓝 x, ¬ C.le ⊤ z y :=
      (hle.preimage (by fun_prop : Continuous fun y : M => (z, y))).isOpen_compl.mem_nhds hzx
    filter_upwards [h1] with y hy
    simp [hzx, hy]

/-- **The volume of the past is continuous**, for a margin-admissible measure and `≤` closed. -/
theorem MarginAdmissiblePast.continuous_measure_Jminus [FirstCountableTopology M] [OpensMeasurableSpace M]
    (hμ : C.MarginAdmissiblePast μ) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    Continuous fun x => μ (C.Jminus ⊤ {x}) := by
  haveI : IsFiniteMeasure μ := ⟨hμ.finite⟩
  refine continuous_measure_Jminus_of_margin hle fun x => ?_
  convert hμ.null {x} using 3
  ext z
  simp

/-- **The volume of the past is strictly increasing.** Only the pasts of the points are closed; no countability. -/
theorem MarginAdmissiblePast.measure_Jminus_lt [OpensMeasurableSpace M] (hμ : C.MarginAdmissiblePast μ)
    (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    μ (C.Jminus ⊤ {x}) < μ (C.Jminus ⊤ {y}) := by
  haveI : IsFiniteMeasure μ := ⟨hμ.finite⟩
  have h1 := hμ.pos hxy hne
  rw [measure_sdiff (Precausality.Jminus_singleton_subset hxy) (hcl x).measurableSet.nullMeasurableSet
    (measure_ne_top _ _)] at h1
  exact tsub_pos_iff_lt.1 h1

/-- The volume of the future is continuous. -/
theorem MarginAdmissibleFuture.continuous_measure_Jplus [FirstCountableTopology M] [OpensMeasurableSpace M]
    (hμ : C.MarginAdmissibleFuture μ) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    Continuous fun x => μ (C.Jplus ⊤ {x}) :=
  MarginAdmissiblePast.continuous_measure_Jminus (C := C.dual) hμ (hle.preimage continuous_swap)

/-- The volume of the future is strictly decreasing. -/
theorem MarginAdmissibleFuture.measure_Jplus_lt [OpensMeasurableSpace M] (hμ : C.MarginAdmissibleFuture μ)
    (hcl : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    μ (C.Jplus ⊤ {y}) < μ (C.Jplus ⊤ {x}) :=
  MarginAdmissiblePast.measure_Jminus_lt (C := C.dual) hμ hcl (x := y) (y := x) hxy (Ne.symm hne)

/-! ## 4. From local measures to a global one -/

/-- **From local to global, under the hypotheses the proof uses.** Each point has an open neighbourhood `U` on which `≤_U` is the trace
of `≤`, with a measure on `U` which is margin-admissible for the past; and `z ≺ x ≤ y` implies `z ≺ y`. Then `M` has a margin-admissible
measure for the past. Lindelöf; no curves, no separation, no Borel structure. The trace is used for condition (b) only. -/
theorem exists_marginAdmissiblePast_of_local_trace [LindelofSpace M]
    (hloc : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ (∀ x ∈ U, ∀ y ∈ U, C.le ⊤ x y → C.le U x y) ∧
      ∃ ν : Measure M, C.MarginAdmissiblePastOn U ν)
    (hm : ∀ x y z, C.le ⊤ x y → C.Margin ⊤ z x → C.Margin ⊤ z y) :
    ∃ μ : Measure M, C.MarginAdmissiblePast μ := by
  choose U hpU htr ν hν using hloc
  obtain ⟨t, htc, hcover⟩ := LindelofSpace.elim_nhds_subcover (fun p => (U p : Set M)) fun p => (U p).isOpen.mem_nhds (hpU p)
  haveI : Countable t := htc.to_subtype
  have hcov : ∀ x : M, ∃ i : t, x ∈ U i := fun x => by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hcover ▸ mem_univ x : x ∈ ⋃ p ∈ t, (U p : Set M))
    exact ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨c, hc0, -, hcsum⟩ := exists_weights_tsum_lt (fun i : t => ν i univ) fun i => (hν i).finite.ne
  refine ⟨Measure.sum (fun i : t => c i • ν i), ⟨by rw [sum_smul_apply]; exact hcsum, ?_, ?_⟩⟩
  -- condition (b): the first step which leaves `x`
  · intro x y hxy hne
    have hchain := (C.absolutelyMinimalOn ⊤).linkLe_of_family (fun i : t => U i) (fun x _ => hcov x) le_rfl hxy
    obtain ⟨y', ⟨i, hxy'⟩, hne', hrt⟩ := transGen_exists_first_ne hchain hne
    have hxyU : C.le (U i) x y' := by simpa using hxy'
    have hy'y : C.le ⊤ y' y := by
      clear hchain hxy hne
      induction hrt with
      | refl => exact C.le_refl trivial
      | tail _ hl ih =>
        obtain ⟨j, hj⟩ := hl
        exact C.le_trans ih (C.le_mono le_top hj)
    have hsub : C.Jminus (U i) {y'} \ C.Jminus (U i) {x} ⊆ C.Jminus ⊤ {y} \ C.Jminus ⊤ {x} := by
      rintro z ⟨hzy', hzx⟩
      have hzy : C.le (U i) z y' := by simpa using hzy'
      refine ⟨by simpa using C.le_trans (C.le_mono le_top hzy) hy'y, fun hz => hzx ?_⟩
      simpa using htr i z (C.le_mem_left hzy) x (C.le_mem_left hxyU) (by simpa using hz)
    refine lt_sum_apply_of_lt _ _ i ?_
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (hc0 i) (((hν i).pos hxyU hne').trans_le (measure_mono hsub)).ne'
  -- condition (a): only `z ≺_U b ⇒ z ≺ b`, and the growth of the past with a margin
  · intro A
    rw [sum_apply_eq_zero_iff]
    intro i
    rw [Measure.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    have hBU : C.Jminus ⊤ A ∩ U i ⊆ U i := inter_subset_right
    rw [measure_eq_inter_of_compl_null (hν i).carried]
    refine measure_mono_null ?_ ((hν i).null _ hBU)
    rintro x ⟨⟨hxJ, hxK⟩, hxU⟩
    refine ⟨Precausality.subset_Jminus hBU ⟨hxJ, hxU⟩, ?_⟩
    rintro ⟨b, ⟨⟨a, ha, hba⟩, -⟩, hxb⟩
    exact hxK ⟨a, ha, hm b a x hba (hxb.mono le_top)⟩

/-- **From local to global, for the past.** `M` has a countable basis (Lindelöf is enough) and is causally arc-connected; each point has
an open causally convex neighbourhood `U` with a measure on `U` which is margin-admissible for the past; the future of an open set is
open. Then `M` has a margin-admissible measure for the past. -/
theorem exists_marginAdmissiblePast_of_local [LindelofSpace M] (hC : C.CausallyArcConnected)
    (hloc : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.CausallyConvexIn (U : Set M) ⊤ ∧
      ∃ ν : Measure M, C.MarginAdmissiblePastOn U ν) (hO : C.FutureOpen) :
    ∃ μ : Measure M, C.MarginAdmissiblePast μ :=
  exists_marginAdmissiblePast_of_local_trace (fun p => by
    obtain ⟨U, hp, hU, hν⟩ := hloc p
    exact ⟨U, hp, fun x hx y hy h => (le_iff_of_causallyConvexIn hC hU hy hx).2 h, hν⟩)
    fun _ _ _ hxy hz => hO.margin_of_le_right hz hxy

/-- **From local to global, for the future**: the pasts of the open sets are open. -/
theorem exists_marginAdmissibleFuture_of_local [LindelofSpace M] (hC : C.CausallyArcConnected)
    (hloc : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.CausallyConvexIn (U : Set M) ⊤ ∧
      ∃ ν : Measure M, C.MarginAdmissibleFutureOn U ν) (hO : C.PastOpen) :
    ∃ μ : Measure M, C.MarginAdmissibleFuture μ :=
  exists_marginAdmissiblePast_of_local (C := C.dual) (dual_causallyArcConnectedOn.2 hC) (fun p => by
    obtain ⟨U, hp, hU, hν⟩ := hloc p
    exact ⟨U, hp, dual_causallyConvexIn.2 hU, hν⟩) hO

end Causality

/-! ## 5. The line with two colours: the two notions differ -/

section TwoColours

open Causality ProbabilityTheory

/-- Each interval has points of the colour of `y`. -/
private theorem exists_colour_btwn (y : ℝ) {a b : ℝ} (hab : a < b) : ∃ c ∈ Ioo a b, (Irrational c ↔ Irrational y) := by
  by_cases hy : Irrational y
  · obtain ⟨c, hc, h⟩ := exists_irrational_btwn hab
    exact ⟨c, h, by simp [hc, hy]⟩
  · obtain ⟨q, h⟩ := exists_rat_btwn hab
    exact ⟨q, h, by simp [hy, Rat.not_irrational]⟩

/-- A relation on a segment is a chain of relations in the members of a cover. -/
private theorem twoColour_chain {S : Set (Opens ℝ)} {V : Opens ℝ} {x y : ℝ} (hS : ∀ z ∈ Icc x y, ∃ O ∈ S, z ∈ O)
    (hxy : x ≤ y) (hV : Icc x y ⊆ (V : Set ℝ)) (hcol : Irrational y → Irrational x) :
    TransGen (fun a b => ∃ O ∈ S, a ≤ b ∧ Icc a b ⊆ ((V ⊓ O : Opens ℝ) : Set ℝ) ∧ (Irrational b → Irrational a)) x y := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric_sUnion (s := Icc x y) (c := (fun O : Opens ℝ => (O : Set ℝ)) '' S)
    isCompact_Icc (by rintro _ ⟨O, -, rfl⟩; exact O.isOpen) fun z hz => by
      obtain ⟨O, hO, hzO⟩ := hS z hz
      exact ⟨O, ⟨O, hO, rfl⟩, hzO⟩
  -- a short step
  have short : ∀ a b, x ≤ a → a ≤ b → b ≤ y → b < a + δ → (Irrational b → Irrational a) →
      ∃ O ∈ S, a ≤ b ∧ Icc a b ⊆ ((V ⊓ O : Opens ℝ) : Set ℝ) ∧ (Irrational b → Irrational a) := by
    intro a b hxa hab hby hlt hc
    obtain ⟨_, ⟨O, hO, rfl⟩, hsub⟩ := hball a ⟨hxa, hab.trans hby⟩
    refine ⟨O, hO, hab, fun z hz => ⟨hV ⟨hxa.trans hz.1, hz.2.trans hby⟩, hsub ?_⟩, hc⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  have key : ∀ n : ℕ, ∀ a, x ≤ a → a ≤ y → y < a + δ / 2 * (n + 1) → (Irrational y → Irrational a) →
      TransGen (fun a b => ∃ O ∈ S, a ≤ b ∧ Icc a b ⊆ ((V ⊓ O : Opens ℝ) : Set ℝ) ∧ (Irrational b → Irrational a)) a y := by
    intro n
    induction n with
    | zero => exact fun a hxa hay hlt hc => .single (short a y hxa hay le_rfl (by push_cast at hlt; linarith) hc)
    | succ n ih =>
      intro a hxa hay hlt hc
      by_cases h : y < a + δ
      · exact .single (short a y hxa hay le_rfl h hc)
      · obtain ⟨b, hb, hbc⟩ := exists_colour_btwn y (show a + δ / 2 < a + δ by linarith)
        have hab : a ≤ b := by linarith [hb.1]
        have hby : b ≤ y := by linarith [hb.2]
        exact .head (short a b hxa hab hby hb.2 fun h' => hc (hbc.1 h'))
          (ih b (hxa.trans hab) hby (by push_cast at hlt; linarith [hb.1]) hbc.2)
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (δ / 2))
  refine key n x le_rfl hxy ?_ hcol
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

/-- **The line with two colours**: on `ℝ`, `x ≤_U y` if `x ≤ y`, `[x, y] ⊆ U`, and `x` is irrational if `y` is. A rational point acts on the
rational points after it only, and an irrational point acts on all the points after it. The second relation, which is not used, is empty. -/
def twoColourLine : Causality ℝ where
  le U x y := x ≤ y ∧ Icc x y ⊆ (U : Set ℝ) ∧ (Irrational y → Irrational x)
  lt _ _ _ := False
  le_mem_left h := h.2.1 (left_mem_Icc.2 h.1)
  le_mem_right h := h.2.1 (right_mem_Icc.2 h.1)
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨le_rfl, by simpa using hx, id⟩
  le_trans h h' := ⟨h.1.trans h'.1, Icc_subset_Icc_union_Icc.trans (union_subset h.2.1 h'.2.1), fun hz => h.2.2 (h'.2.2 hz)⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, fun _ hz => h (h'.2.1 hz), h'.2.2⟩
  lt_mono _ _ _ h' := h'
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y :=
    ⟨fun h => twoColour_chain (fun z hz => hS z (hV (h.2.1 hz))) h.1 h.2.1 h.2.2, fun h => h.elim⟩

theorem twoColourLine_le {U : Opens ℝ} {x y : ℝ} :
    twoColourLine.le U x y ↔ x ≤ y ∧ Icc x y ⊆ (U : Set ℝ) ∧ (Irrational y → Irrational x) := Iff.rfl

theorem twoColourLine_le_top {x y : ℝ} : twoColourLine.le ⊤ x y ↔ x ≤ y ∧ (Irrational y → Irrational x) :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ _ => trivial, h.2⟩⟩

theorem twoColourLine_tarentin : twoColourLine.Tarentin := by
  intro x N hN
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hN
  rw [Real.ball_eq_Ioo] at hsub
  obtain ⟨p, hp, hp1, hp2⟩ := exists_irrational_btwn (show x - ε < x by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨p, hsub ⟨hp1, by linarith⟩, q, hsub ⟨by linarith, hq2⟩,
    interior_maximal (fun z hz => ?_) isOpen_Ioo (show x ∈ Ioo p (q : ℝ) from ⟨hp2, hq1⟩)⟩
  rw [mem_diamond, twoColourLine_le_top, twoColourLine_le_top]
  exact ⟨⟨hz.1.le, fun _ => hp⟩, hz.2.le, fun h => absurd h q.not_irrational⟩

theorem twoColourLine_causallyOpen : twoColourLine.CausallyOpen := by
  refine ⟨fun U V hVU => ?_, fun U V hVU => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro y ⟨x, hxV, hxy, hsub, -⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (V.isOpen.mem_nhds hxV)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (U.isOpen.mem_nhds (hsub (right_mem_Icc.2 hxy)))
    rw [Real.ball_eq_Ioo] at hεV hδU
    obtain ⟨p, hp, hp1, hp2⟩ := exists_irrational_btwn (show x - ε < x by linarith)
    refine mem_of_superset (Ioo_mem_nhds (show max p (y - δ) < y from max_lt (by linarith) (by linarith))
      (show y < y + δ by linarith)) fun w hw => ⟨p, hεV ⟨hp1, by linarith⟩, ((le_max_left _ _).trans_lt hw.1).le,
        fun z hz => ?_, fun _ => hp⟩
    rcases lt_or_ge z x with h | h
    · exact hVU (hεV ⟨by linarith [hz.1], by linarith⟩)
    rcases le_or_gt z y with h' | h'
    · exact hsub ⟨h, h'⟩
    · exact hδU ⟨by linarith, hz.2.trans_lt hw.2⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨y, hyV, hxy, hsub, -⟩
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 (V.isOpen.mem_nhds hyV)
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (U.isOpen.mem_nhds (hsub (left_mem_Icc.2 hxy)))
    rw [Real.ball_eq_Ioo] at hεV hδU
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show y < y + ε by linarith)
    refine mem_of_superset (Ioo_mem_nhds (show x - δ < x by linarith) (show x < min (q : ℝ) (x + δ) from
      lt_min (by linarith) (by linarith))) fun w hw => ⟨q, hεV ⟨by linarith, hq2⟩, (hw.2.trans_le (min_le_left _ _)).le,
        fun z hz => ?_, fun h => absurd h q.not_irrational⟩
    rcases lt_or_ge y z with h | h
    · exact hVU (hεV ⟨by linarith, by linarith [hz.2]⟩)
    rcases lt_or_ge z x with h' | h'
    · exact hδU ⟨hw.1.trans_le hz.1, by linarith⟩
    · exact hsub ⟨h', h⟩

/-- An irrational point is before with a margin all the points after it. -/
theorem twoColourLine_margin {z x : ℝ} (hz : Irrational z) (hzx : z < x) : twoColourLine.Margin ⊤ z x :=
  interior_maximal (fun w hw => by
    rw [Precausality.mem_Jplus_singleton]
    exact twoColourLine_le_top.2 ⟨(show z < w from hw).le, fun _ => hz⟩) isOpen_Ioi hzx

/-- Nothing is reached continuously from a rational point. -/
theorem twoColourLine_Kminus (q : ℚ) : twoColourLine.Kminus ⊤ {(q : ℝ)} = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 (dense_irrational (q : ℝ))
  obtain ⟨N, hzJ, hN⟩ := mem_Kminus_singleton.1 hz u hul
  have hzq : z ≤ q := (twoColourLine_le_top.1 (by simpa using hzJ)).1
  obtain ⟨O, hO, hzO, hsub⟩ := mem_nhdsWithin.1 hN
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hzO)
  rw [Real.ball_eq_Ioo] at hεO
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show z - ε < z by linarith)
  have h1 := (hsub ⟨hεO ⟨hr1, by linarith⟩, by
    rw [Precausality.mem_Jminus_singleton]
    exact twoColourLine_le_top.2 ⟨by linarith, fun h => absurd h q.not_irrational⟩⟩).2
  simp only [mem_iInter] at h1
  have h2 := twoColourLine_le_top.1 ((Precausality.mem_Jminus_singleton).1 (h1 N le_rfl))
  exact r.not_irrational (h2.2 (hu N))

/-- **`K⁻(x)` may be smaller than the past with a margin, on a tarentin and causally open spacetime** (Hausdorff, locally compact, with a
countable basis): `√2 ≺ 2`, and `K⁻(2)` is empty. -/
theorem twoColourLine_Kminus_ne_MarginPast : twoColourLine.Tarentin ∧ twoColourLine.CausallyOpen ∧
    twoColourLine.Kminus ⊤ {(2 : ℝ)} = ∅ ∧ √2 ∈ twoColourLine.MarginPast ⊤ {(2 : ℝ)} := by
  refine ⟨twoColourLine_tarentin, twoColourLine_causallyOpen, by simpa using twoColourLine_Kminus 2,
    mem_MarginPast_singleton.2 (twoColourLine_margin irrational_sqrt_two ?_)⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- **The new condition is strictly weaker**: on the line with two colours, the Gaussian measure is margin-admissible for the past, and no
measure is admissible for the past. -/
theorem twoColourLine_marginAdmissiblePast : twoColourLine.MarginAdmissiblePast (gaussianReal 0 1) ∧
    ∀ μ : Measure ℝ, ¬ twoColourLine.AdmissiblePast μ := by
  haveI := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
  refine ⟨⟨measure_lt_top _ _, fun x y hxy hne => ?_, fun A => ?_⟩, fun μ h => ?_⟩
  · have hlt : x < y := lt_of_le_of_ne (twoColourLine_le_top.1 hxy).1 hne
    have h0 : gaussianReal 0 1 (range ((↑) : ℚ → ℝ)) = 0 := (countable_range _).measure_zero _
    have h1 := gaussianReal_Ioo_pos hlt
    rw [← measure_sdiff_null h0] at h1
    refine h1.trans_le (measure_mono fun z hz => ⟨?_, fun h => ?_⟩)
    · rw [Precausality.mem_Jminus_singleton]
      exact twoColourLine_le_top.2 ⟨hz.1.2.le, fun _ => hz.2⟩
    · rw [Precausality.mem_Jminus_singleton] at h
      exact absurd (twoColourLine_le_top.1 h).1 (not_le.2 hz.1.1)
  · -- an irrational point of this set is the last point of `A`
    have hs : ((twoColourLine.Jminus ⊤ A \ twoColourLine.MarginPast ⊤ A) ∩ {z | Irrational z}).Subsingleton := by
      have key : ∀ z w, z ∉ twoColourLine.MarginPast ⊤ A → Irrational z → w ∈ twoColourLine.Jminus ⊤ A → w ≤ z := by
        rintro z w hz hzi ⟨a, ha, hwa⟩
        by_contra h
        exact hz ⟨a, ha, twoColourLine_margin hzi ((not_le.1 h).trans_le (twoColourLine_le_top.1 hwa).1)⟩
      exact fun z hz w hw => le_antisymm (key w z hw.1.2 hw.2 hz.1.1) (key z w hz.1.2 hz.2 hw.1.1)
    refine measure_mono_null (t := _ ∪ range ((↑) : ℚ → ℝ)) (fun z hz => ?_)
      ((hs.countable.union (countable_range _)).measure_zero _)
    by_cases h : Irrational z
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr (not_not.1 h)
  · have h1 := h.null {((1 : ℚ) : ℝ)}
    rw [twoColourLine_Kminus, sdiff_empty] at h1
    refine (h.pos (p := 0) (q := ((1 : ℚ) : ℝ)) (twoColourLine_le_top.2 ⟨by simp, fun h' => ?_⟩) (by simp)).ne'
      (measure_mono_null sdiff_subset h1)
    exact absurd h' (Rat.not_irrational 1)

end TwoColours

end Causal
