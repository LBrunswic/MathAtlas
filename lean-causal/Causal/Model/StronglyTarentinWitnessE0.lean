import Causal.Model.E0ChronalNeighbour
import Causal.StronglyTarentin

/-!
# The conjoined witness for `strongly_tarentin_future` without `chronal_neighbours`: `E₀`

No label of `ETT.tex` is certified here. The file is the model half of the programme target
`T-abs-strongly-tarentin-conjoined` (`programme/roadmap.toml`); the model-free half is
`Causal.StronglyTarentinWitnesses`. Cited, unmarked: `rem:btz_pas_tarentin` — `ETT.tex:1358`.

> Every point of a $\mass{\geq 0}$-manifold is strongly tarentin in the future, and the points
> which fail to be strongly tarentin in the past are exactly the BTZ points: this is immediate
> from Definitions \ref{defi:causal_Ealpha} and \ref{defi:causal_E0} read in a chart.
> (`rem:btz_pas_tarentin`, `ETT.tex:1358–1361`)

* `E0.stronglyTarentinFuture`: `Z⁺(E₀) = E₀` as the ladder's node
  (`Causal.Causality.StronglyTarentinFuture`), from `E0.mem_Zplus`.
* `E0.not_dual_stronglyTarentinFuture`: the past form fails, at the points of the axis
  (`E0.mem_Zminus_iff`).
* `E0.separates_stronglyTarentinFuture`: every conjunct of `E0.separates_chronalNeighbours`, with the
  two statements above.

## Hypothesis checklist

| target's assertion | here |
|---|---|
| `E₀`, the node beside the properties its `[[fails]]` entry lists, and `¬ ChronalNeighbours` | ✓ each listed id is a conjunct |
| instance arguments | none |

## SCOPE (disclosed)

* **A model module** (layer 3): it imports `Causal.Port.*` through `Causal.Model.E0ChronalNeighbour`.
* **Nothing new about `E₀`**: every conjunct is a theorem of the strict library or one application of
  one. The reading of `E₀` is that of the modules imported (OQ-34, OQ-35).
* The remark is about every `E_{≥0}`-manifold; only the model `E₀` is treated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace E0

/-- **`E₀` is strongly tarentin in the future at every point** (ladder `strongly_tarentin_future`),
BTZ points included. -/
theorem stronglyTarentinFuture : causality.StronglyTarentinFuture :=
  mem_Zplus

/-- **`E₀` is not strongly tarentin in the past at every point**: the points of the axis are not
(`mem_Zminus_iff`). -/
theorem not_dual_stronglyTarentinFuture : ¬ causality.dual.StronglyTarentinFuture := fun h =>
  let ⟨p, hp⟩ := singE0_zero_nonempty
  (mem_Zminus_iff p).1 (h p) (singE0_zero ▸ hp)

/-- **`E₀` separates `strongly_tarentin_future` from `chronal_neighbours`**: every conjunct of
`separates_chronalNeighbours` (Hausdorff, second countable, connected, causally arc-connected,
absolutely minimal, causal, push-up, tarentin, causally plain, globally hyperbolic, strongly causal
in both forms, with curves extending, a chronal neighbour at every point and chronal future
neighbours; without non-empty chronological cones, chronal past neighbours or chronal neighbours).
Added: the node, and its failure for the time reversal. -/
theorem separates_stronglyTarentinFuture :
    T2Space E0 ∧ SecondCountableTopology E0 ∧ ConnectedSpace E0 ∧
      causality.StronglyTarentinFuture ∧
      causality.CausallyArcConnected ∧ causality.AbsolutelyMinimal ∧ causality.IsCausal ∧
      causality.PushUp ∧ causality.Tarentin ∧ causality.CausallyPlain ∧
      causality.GloballyHyperbolic ∧ causality.StronglyCausal ∧ causality.StronglyCausalOpen ∧
      causality.CurvesExtend ∧ causality.HasChronalNeighbourEverywhere ∧
      causality.ChronalFutureNeighbours ∧ ¬ causality.NonemptyChronalCones ∧
      ¬ causality.ChronalPastNeighbours ∧ ¬ causality.dual.StronglyTarentinFuture ∧
      ¬ causality.ChronalNeighbours :=
  let ⟨hT2, hSC, hCS, hAC, hAM, hIC, hPU, hT, hCP, hGH, hSC', hSCO, hCE, hHN, hFN, hNNC, hNPN,
    hNCN⟩ := separates_chronalNeighbours
  ⟨hT2, hSC, hCS, stronglyTarentinFuture, hAC, hAM, hIC, hPU, hT, hCP, hGH, hSC', hSCO, hCE, hHN,
    hFN, hNNC, hNPN, not_dual_stronglyTarentinFuture, hNCN⟩

end E0

end Causal
