import Causal.Ers464WithoutArc
import Causal.NoGluing.Dens

/-!
# The density precausality's full form, and its ERS data

Programme target `T-abs-gluing-retype-dens` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2, item 4). No label of `ETT.tex` is certified by this file. ETT-layer imports only. It
restates `Causal.DensSeparates` and `Causal.Ers464WithoutArc`'s theorem on
`Causal.DensWitness.densCausality`, for the precausality `NoGluing.DensWitness.densCausality`.

* **`densCausality_separates`** — each of the 20 ladder nodes of the original is decided on the
  density precausality, with `OpenChronology` as first conjunct. It is globally hyperbolic and
  tarentin, and not causally arc-connected. It does not glue: the last conjunct is `¬ Glues`.
* **`densCausality_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc`** — on the data
  `S = {0}`, `U₁ = ℝ`, `U₂ = ]-1, 1[`, `clampAgree`: the solutions agree on `U₁ ∩ U₂`, which is the
  maximal and the greatest common development, and on `U₂`; the precausality is not causally
  arc-connected.

> The separation [globally_hyperbolic, tarentin] ⇏ causally_arc_connected, which no counterexample
> on the ladder gives as a conjunction […] so it would refute the pair in the no-gluing reading only.
> (the ladder at `82a2f330`, the comment of T-lad-record-ers-cauchy-forms)

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the density causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the hypotheses of ERS Theorem 4.64's `…_noArc` form | not stated: the conclusions are proved directly |

## SCOPE (disclosed)

* **It separates nothing among causalities**, which glue. A gluing causality takes its place:
  `Causal.puncturedChronology_separates` (`Causal.PuncturedChronology`), globally hyperbolic and
  tarentin, not causally arc-connected. There the chronal half of arc-connectedness fails. The causal
  half cannot: under gluing, on a Hausdorff second countable space, global hyperbolicity realises each
  `x ≤_M y` by a causal curve (`Causal.Causality.GloballyHyperbolic.exists_causalCurveOn`, in
  `Causal.GluedArcs`), and with strong causality each `x ≤_U y`, `U` open. The density
  precausality realises its `≤_M` too; it does not realise that of `]-¼, ¼[ ∪ ]½, 5/4[`.
* **The ERS theorem here is no instance of the `…_noArc` forms** of `Causal.Ers464WithoutArc`, which are
  about causalities: its conclusions are proved from the data alone. The instance that glues is
  `Causal.puncturedChronology_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace

namespace DensWitness

open _root_.Causal.DensWitness (dens dens_add dens_of_subset)

/-- The density precausality contains the timelike line's chronology. -/
theorem densCausality_lt_of_timelike {U : Opens ℝ} {x y : ℝ} (h : timelikeLine.lt U x y) :
    densCausality.lt U x y := by
  obtain ⟨hxy, hsub⟩ := h
  refine ⟨hxy, hsub (left_mem_Icc.2 hxy.le), hsub (right_mem_Icc.2 hxy.le), ?_⟩
  rw [dens_of_subset hxy.le (Ioc_subset_Icc_self.trans hsub)]
  linarith

/-- **The density precausality has push-up**: `≤_U` followed or preceded by `≪_U` is `≪_U`, because
the measure of `U ∩ ]x, z]` adds over `y`. -/
theorem densCausality_pushUp : densCausality.PushUp := by
  rw [Precausality.pushUp_iff]
  intro U x y z
  constructor
  · rintro ⟨hxy, hx, -, h1⟩ ⟨hyz, -, hz, h2⟩
    refine ⟨hxy.trans_le hyz, hx, hz, ?_⟩
    rw [dens_add _ hxy.le hyz]
    linarith
  · rintro ⟨hxy, hx, -, h1⟩ ⟨hyz, -, hz, h2⟩
    refine ⟨hxy.trans_lt hyz, hx, hz, ?_⟩
    rw [dens_add _ hxy hyz.le]
    linarith

/-- The density precausality is not causally arc-connected, for it is not absolutely minimal. -/
theorem densCausality_not_causallyArcConnected : ¬ densCausality.CausallyArcConnected :=
  fun h => GluingModels.densCausality_not_minimal h.absolutelyMinimal

end DensWitness

open DensWitness in
/-- **The density precausality's full form.** First its open chronology. Positive conjuncts, in this
order:
* globally hyperbolic, tarentin;
* causal, causally compact, strongly causal, with a time function, curves extend;
* strongly causal with open neighbourhoods, push-up (also locally), causally open (also in the
  future, and both locally), causally plain, chronal neighbours (and one at every point), future
  one-connected (also on every open set).

Negative conjuncts: not causally arc-connected, not absolutely minimal, and it does not glue (not
absolutely minimal on every open set). -/
theorem densCausality_separates :
    densCausality.OpenChronology ∧
      densCausality.GloballyHyperbolic ∧ densCausality.Tarentin ∧
      densCausality.IsCausal ∧ densCausality.CausallyCompact ∧ densCausality.StronglyCausal ∧
      densCausality.HasTimeFunction ∧ densCausality.CurvesExtend ∧
      densCausality.StronglyCausalOpen ∧ densCausality.PushUp ∧ densCausality.LocallyPushUp ∧
      densCausality.CausallyOpen ∧ densCausality.CausallyOpenFuture ∧
      densCausality.LocallyCausallyOpenFuture ∧ densCausality.LocallyCausallyOpen ∧
      densCausality.CausallyPlain ∧ densCausality.ChronalNeighbours ∧
      densCausality.HasChronalNeighbourEverywhere ∧ densCausality.FutureOneConnected ∧
      (∀ W : Opens ℝ, densCausality.FutureOneConnectedOn W) ∧
      ¬ densCausality.CausallyArcConnected ∧ ¬ densCausality.AbsolutelyMinimal ∧
      ¬ ∀ W : Opens ℝ, densCausality.AbsolutelyMinimalOn W := by
  have hup : ∀ {U : Opens ℝ} {x y : ℝ}, densCausality.le U x y → x ≤ y :=
    fun h => (densCausality_le.1 h).1
  have hO := densCausality_openChronology
  have hGH := densCausality_globallyHyperbolic
  have hPU := densCausality_pushUp
  have hCN : densCausality.ChronalNeighbours :=
    Precausality.chronalNeighbours_of_timelike densCausality_lt_of_timelike
  have hFOC : ∀ W : Opens ℝ, densCausality.FutureOneConnectedOn W :=
    Precausality.futureOneConnectedOn_of_timelike (fun h => (densCausality_lt.1 h).1)
      densCausality_lt_of_timelike
  have hCO : densCausality.CausallyOpen := hPU.causallyOpen_of_chronalNeighbours hO hCN
  have hSC : densCausality.StronglyCausalOpen :=
    Precausality.stronglyCausalOpen_of_timelike hup densCausality_le_of_timelike
  have hTF : densCausality.HasTimeFunction := Precausality.hasTimeFunction_of_timelike hup
  have hLF : densCausality.LocallyCausallyOpenFuture :=
    fun _ => ⟨⊤, trivial, fun U V _ h => hCO.1 U V h⟩
  have hLP : densCausality.dual.LocallyCausallyOpenFuture :=
    fun _ => ⟨⊤, trivial, fun U V _ h => hCO.2 U V h⟩
  exact ⟨hO, hGH, Precausality.tarentin_of_timelike hup densCausality_le_of_timelike, hGH.1, hGH.2,
    hSC.stronglyCausal, hTF, hTF.curvesExtend, hSC, hPU, hPU.locallyPushUp, hCO, hCO.1, hLF,
    ⟨hLF, hLP⟩, hPU.causallyPlain_of_chronalNeighbours hCN, hCN, hCN.hasChronalNeighbourEverywhere,
    hFOC ⊤, hFOC, densCausality_not_causallyArcConnected, GluingModels.densCausality_not_minimal,
    densCausality_not_glues⟩

open DensWitness ErsNoArcWitness in
/-- **The ERS data on the density precausality** (`Causal.Ers464WithoutArc`): `S = {0}`, `U₁ = ℝ`,
`U₂ = ]-1, 1[`, `u₁ = id`, `u₂` the clamp to `[-1, 1]`. The precausality is not causally arc-connected
on `ℝ`; the solutions agree on `U₁ ∩ U₂`, which is the maximal and the greatest common development, and
on `U₂`. The conclusions are proved from the data; the ERS forms, which are about causalities, are
not used (module SCOPE). -/
theorem densCausality_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc :
    ¬ densCausality.CausallyArcConnectedOn ⊤ ∧
      clampAgree (⊤ ⊓ ersWitnessIoo) ∧
      densCausality.maxCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo clampAgree =
        ⊤ ⊓ ersWitnessIoo ∧
      IsGreatest {V | densCausality.IsCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo clampAgree V}
        (⊤ ⊓ ersWitnessIoo) ∧
      clampAgree ersWitnessIoo := by
  have hagree : clampAgree (⊤ ⊓ ersWitnessIoo) :=
    clampAgree_of_subset coe_top_inf_ersWitnessIoo.subset
  have hdev : densCausality.IsCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo clampAgree
      (⊤ ⊓ ersWitnessIoo) := by
    refine ⟨le_rfl, ?_, hagree, (Precausality.isCauchySurfaceOn_iff_timelike
      (fun h => (densCausality_le.1 h).1) densCausality_le_of_timelike).2
        (timelikeLine_isCauchySurfaceOn_Ioo one_pos coe_top_inf_ersWitnessIoo)⟩
    rw [coe_top_inf_ersWitnessIoo, singleton_subset_iff]
    constructor <;> norm_num
  have hgr : IsGreatest {V | densCausality.IsCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo
      clampAgree V} (⊤ ⊓ ersWitnessIoo) := ⟨hdev, fun V hV => hV.le⟩
  exact ⟨densCausality_not_causallyArcConnected, hagree, hgr.isLUB.sSup_eq, hgr,
    clampAgree_of_subset subset_rfl⟩

end NoGluing

end Causal
