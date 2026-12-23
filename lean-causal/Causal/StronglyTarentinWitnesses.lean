import Causal.ChronalNeighbourConjoined
import Causal.FutureOneConnectedVacuous
import Causal.Ladder.Rules

/-!
# Conjoined witnesses for the separations of `strongly_tarentin_future`: the lightlike line, the notched plane and its time reversal

No label of `ETT.tex` is certified here. The file is the programme target
`T-abs-strongly-tarentin-conjoined` (layer 1, `programme/roadmap.toml`). When this module was
written (2026-12-23), the four `[[fails]]` entries of `programme/ladder.toml` at the node
`strongly_tarentin_future` (`Causal.Causality.StronglyTarentinFuture`, `Z⁺(M) = M`) cited witnesses
older than the node: each stated `Z⁺` or `ChronalFutureNeighbours`, and the last step to the node was
in a comment only. Here that step is a conjunct, for the three model-free entries; the fourth, `E₀`,
is a model and has its own module, `Causal.Model.StronglyTarentinWitnessE0`.

> None of the witnesses names StronglyTarentinFuture (it is younger): each states Z⁺ or the chronal
> future neighbours, and its comment gives the step; the conjoined statements are the keeper's
> proposal (T-abs-strongly-tarentin-conjoined).
> (`programme/ladder.toml`, the comment on the node's separations, as it stood on 2026-12-23)

* `Causality.ChronalFutureNeighbours.stronglyTarentinFuture`: chronal future neighbours in every
  open set give the node (`ChronalFutureNeighbours.mem_Zplus`), and
  `Causality.stronglyTarentinFuture_iff_chronalFutureNeighbours`, the equivalence on a `T1` space.
* `lightlikeLine_separates_stronglyTarentinFuture`: every conjunct of `lightlikeLine_separates_Z`
  and of `lightlikeLine_separates_futureOneConnected`, with the negation of the node for the line
  and for its time reversal.
* `notchedCausality_separates_stronglyTarentinFuture`: every conjunct of
  `notchedCausality_separates_hasChronalNeighbour`, with the negation of the node, and the node for
  the time reversal (its past form `Z⁻(M) = M`).
* `notchedCausality_dual_separates_stronglyTarentinFuture`: every conjunct of
  `notchedCausality_dual_separates_hasChronalNeighbour`, with the node, and its negation for the
  time reversal `notchedCausality.dual.dual`.

## Hypothesis checklist

| target's assertion | here |
|---|---|
| the lightlike line, the node's negation beside the properties its entry lists | ✓ each listed id is a conjunct |
| the notched plane, the same | ✓ each listed id is a conjunct |
| the time-reversed notched plane, the node beside the properties its entry lists, and `¬ Tarentin` | ✓ each listed id is a conjunct |
| instance arguments | none in the three model statements; `[T1Space M]` in the equivalence only |

## SCOPE (disclosed)

* **Layer 1.** No model is imported, directly or transitively, and no statement mentions a metric,
  a curve length or a geodesic.
* **Nothing new about the models.** Every conjunct but the node's is a conjunct of an existing
  theorem of the strict library.
* **What `causal_ladder` does.** It gives the two negations of the node from
  `has_chronal_neighbour`, for the lightlike line, and from the introduction of `tarentin`, for the
  notched plane. It does not give the node from `ChronalFutureNeighbours`, which is no node.
* **`T1`** is used in `stronglyTarentinFuture_iff_chronalFutureNeighbours` for the direction from
  the node to chronal future neighbours; whether it is necessary there is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- **Chronal future neighbours in every open set give `strongly_tarentin_future`**
(`ChronalFutureNeighbours.mem_Zplus` at every point). -/
theorem ChronalFutureNeighbours.stronglyTarentinFuture (h : C.ChronalFutureNeighbours) :
    C.StronglyTarentinFuture :=
  fun x => h.mem_Zplus x

/-- **On a `T1` spacetime, `Z⁺(M) = M` iff every point has chronal future neighbours in every open
set**: the node gives a non-empty chronological future at every point
(`Iplus_nonempty_of_mem_Zplus`), and a causality is absolutely minimal
(`AbsolutelyMinimal.chronalFutureNeighbours_iff`). -/
theorem stronglyTarentinFuture_iff_chronalFutureNeighbours [T1Space M] :
    C.StronglyTarentinFuture ↔ C.ChronalFutureNeighbours :=
  ⟨fun h => (AbsolutelyMinimal.chronalFutureNeighbours_iff C.absolutelyMinimal).2
      fun x => Iplus_nonempty_of_mem_Zplus (h x),
    ChronalFutureNeighbours.stronglyTarentinFuture⟩

end Causality

/-! ## The lightlike line -/

/-- **The lightlike line, conjoined with the negation of `strongly_tarentin_future`**: globally
hyperbolic, push-up, causally open, causally arc-connected and tarentin (the ids of the ladder's
entry when this was written), and not strongly tarentin in the future, nor in the past (`¬ dual.StronglyTarentinFuture`):
`Z⁺ = Z⁻ = ∅`. It also has the other properties of `lightlikeLine_separates_futureOneConnected`: it is
absolutely minimal, locally push-up, causally open in the future and locally in both forms, causally
compact, causal, strongly causal in both forms, future one-connected, with a time function, and
curves extend. Some point has no chronal neighbour, it has no chronal neighbours and is not causally
plain. -/
theorem lightlikeLine_separates_stronglyTarentinFuture :
    lightlikeLine.GloballyHyperbolic ∧ lightlikeLine.PushUp ∧ lightlikeLine.CausallyOpen ∧
      lightlikeLine.CausallyArcConnected ∧ lightlikeLine.Tarentin ∧
      lightlikeLine.AbsolutelyMinimal ∧ (∀ W : Opens ℝ, lightlikeLine.AbsolutelyMinimalOn W) ∧
      lightlikeLine.LocallyPushUp ∧ lightlikeLine.CausallyOpenFuture ∧
      lightlikeLine.LocallyCausallyOpen ∧ lightlikeLine.LocallyCausallyOpenFuture ∧
      lightlikeLine.CausallyCompact ∧ lightlikeLine.IsCausal ∧ lightlikeLine.StronglyCausal ∧
      lightlikeLine.StronglyCausalOpen ∧ lightlikeLine.HasTimeFunction ∧
      lightlikeLine.CurvesExtend ∧ lightlikeLine.FutureOneConnected ∧
      (∀ W : Opens ℝ, lightlikeLine.FutureOneConnectedOn W) ∧
      lightlikeLine.Zplus = ∅ ∧ lightlikeLine.Zminus = ∅ ∧
      ¬ lightlikeLine.HasChronalNeighbourEverywhere ∧ ¬ lightlikeLine.ChronalNeighbours ∧
      ¬ lightlikeLine.CausallyPlain ∧
      ¬ lightlikeLine.dual.StronglyTarentinFuture ∧ ¬ lightlikeLine.StronglyTarentinFuture := by
  obtain ⟨hFO, hFOW, hAM, hAMW, hPU, hLPU, hCO, hCOF, hLCOF, hLCO, hGH, hCC, hIC, hAC, hT, hSC,
    hSCO, hTF, hCE, hNH, hNCN, hNCP⟩ := lightlikeLine_separates_futureOneConnected
  exact ⟨hGH, hPU, hCO, hAC, hT, hAM, hAMW, hLPU, hCOF, hLCO, hLCOF, hCC, hIC, hSC, hSCO, hTF, hCE,
    hFO, hFOW, lightlikeLine_Zplus, lightlikeLine_Zminus, hNH, hNCN, hNCP,
    fun h => hNH (by causal_ladder), fun h => hNH (by causal_ladder)⟩

/-! ## The notched plane and its time reversal -/

/-- **The time-reversed notched plane is strongly tarentin in the future**, i.e. `Z⁻(M) = M` for the
notched plane: its chronal future neighbours are the plane's chronal past neighbours. -/
theorem notchedCausality_dual_stronglyTarentinFuture :
    notchedCausality.dual.StronglyTarentinFuture :=
  Causality.ChronalFutureNeighbours.stronglyTarentinFuture (C := notchedCausality.dual)
    (Causality.dual_chronalFutureNeighbours.2 notchedCausality_chronalPastNeighbours)

/-- **The notched plane is not strongly tarentin in the future**: its time reversal is, and the two
sides would give tarentin (`Causality.StronglyTarentinFuture.tarentin`, through `causal_ladder`). -/
theorem notchedCausality_not_stronglyTarentinFuture :
    ¬ notchedCausality.StronglyTarentinFuture := fun h =>
  have hd := notchedCausality_dual_stronglyTarentinFuture
  notchedCausality_not_tarentin (by causal_ladder)

/-- **The notched plane, conjoined with the negation of `strongly_tarentin_future`**: every conjunct
of `notchedCausality_separates_hasChronalNeighbour` (Hausdorff and second countable; a chronal
neighbour at every point, absolutely minimal and on every open set, causally arc-connected, causally
plain, push-up and locally, causally open in the future and locally, causal, causally compact,
globally hyperbolic, strongly causal in both forms, a time function, curves extend, chronal past
neighbours; no chronal future neighbours, neither causally open nor locally, no chronal neighbours,
not tarentin). Added: its time reversal has the node (`Z⁻(M) = M`), and it does not. -/
theorem notchedCausality_separates_stronglyTarentinFuture :
    T2Space notchedPlane ∧ SecondCountableTopology notchedPlane ∧
      notchedCausality.HasChronalNeighbourEverywhere ∧
      notchedCausality.AbsolutelyMinimal ∧
      (∀ W : Opens notchedPlane, notchedCausality.AbsolutelyMinimalOn W) ∧
      notchedCausality.CausallyArcConnected ∧
      notchedCausality.CausallyPlain ∧ notchedCausality.PushUp ∧
      notchedCausality.LocallyPushUp ∧ notchedCausality.CausallyOpenFuture ∧
      notchedCausality.LocallyCausallyOpenFuture ∧ notchedCausality.IsCausal ∧
      notchedCausality.CausallyCompact ∧ notchedCausality.GloballyHyperbolic ∧
      notchedCausality.StronglyCausalOpen ∧ notchedCausality.StronglyCausal ∧
      notchedCausality.HasTimeFunction ∧ notchedCausality.CurvesExtend ∧
      notchedCausality.ChronalPastNeighbours ∧ ¬ notchedCausality.ChronalFutureNeighbours ∧
      ¬ notchedCausality.CausallyOpen ∧ ¬ notchedCausality.LocallyCausallyOpen ∧
      ¬ notchedCausality.ChronalNeighbours ∧ ¬ notchedCausality.Tarentin ∧
      notchedCausality.dual.StronglyTarentinFuture ∧
      ¬ notchedCausality.StronglyTarentinFuture :=
  let ⟨hT2, hSC, hHN, hAM, hAMW, hAC, hCP, hPU, hLPU, hCOF, hLCOF, hIC, hCC, hGH, hSCO, hSC', hTF,
    hCE, hPN, hNFN, hNCO, hNLCO, hNCN, hNT⟩ := notchedCausality_separates_hasChronalNeighbour
  ⟨hT2, hSC, hHN, hAM, hAMW, hAC, hCP, hPU, hLPU, hCOF, hLCOF, hIC, hCC, hGH, hSCO, hSC', hTF,
    hCE, hPN, hNFN, hNCO, hNLCO, hNCN, hNT, notchedCausality_dual_stronglyTarentinFuture,
    notchedCausality_not_stronglyTarentinFuture⟩

/-- **The time-reversed notched plane, conjoined with `strongly_tarentin_future`**: the node, and
every conjunct of `notchedCausality_dual_separates_hasChronalNeighbour` (Hausdorff and second
countable; a chronal neighbour at every point, absolutely minimal and on every open set, causally
arc-connected, causally plain, push-up and locally, causal, causally compact, globally hyperbolic,
strongly causal in both forms, a time function, curves extend, chronal future neighbours; no chronal
past neighbours, not causally open in the future, nor locally, nor two-sided, nor locally two-sided,
no chronal neighbours, not tarentin). Its own time reversal, the notched plane, lacks the node. So
`Z⁺(M) = M` alone does not give tarentin. -/
theorem notchedCausality_dual_separates_stronglyTarentinFuture :
    T2Space notchedPlane ∧ SecondCountableTopology notchedPlane ∧
      notchedCausality.dual.StronglyTarentinFuture ∧
      notchedCausality.dual.HasChronalNeighbourEverywhere ∧
      notchedCausality.dual.AbsolutelyMinimal ∧
      (∀ W : Opens notchedPlane, notchedCausality.dual.AbsolutelyMinimalOn W) ∧
      notchedCausality.dual.CausallyArcConnected ∧
      notchedCausality.dual.CausallyPlain ∧ notchedCausality.dual.PushUp ∧
      notchedCausality.dual.LocallyPushUp ∧ notchedCausality.dual.IsCausal ∧
      notchedCausality.dual.CausallyCompact ∧ notchedCausality.dual.GloballyHyperbolic ∧
      notchedCausality.dual.StronglyCausalOpen ∧ notchedCausality.dual.StronglyCausal ∧
      notchedCausality.dual.HasTimeFunction ∧ notchedCausality.dual.CurvesExtend ∧
      notchedCausality.dual.ChronalFutureNeighbours ∧
      ¬ notchedCausality.dual.ChronalPastNeighbours ∧
      ¬ notchedCausality.dual.CausallyOpenFuture ∧
      ¬ notchedCausality.dual.LocallyCausallyOpenFuture ∧
      ¬ notchedCausality.dual.CausallyOpen ∧ ¬ notchedCausality.dual.LocallyCausallyOpen ∧
      ¬ notchedCausality.dual.ChronalNeighbours ∧
      ¬ notchedCausality.dual.dual.StronglyTarentinFuture ∧
      ¬ notchedCausality.dual.Tarentin :=
  let ⟨hT2, hSC, hHN, hAM, hAMW, hAC, hCP, hPU, hLPU, hIC, hCC, hGH, hSCO, hSC', hTF, hCE, hFN,
    hNPN, hNCOF, hNLCOF, hNCO, hNLCO, hNCN, hNT⟩ :=
    notchedCausality_dual_separates_hasChronalNeighbour
  ⟨hT2, hSC, notchedCausality_dual_stronglyTarentinFuture, hHN, hAM, hAMW, hAC, hCP, hPU, hLPU,
    hIC, hCC, hGH, hSCO, hSC', hTF, hCE, hFN, hNPN, hNCOF, hNLCOF, hNCO, hNLCO, hNCN,
    notchedCausality_not_stronglyTarentinFuture, hNT⟩

end Causal
