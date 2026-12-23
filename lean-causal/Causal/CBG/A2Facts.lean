import Causal.CBG.Geometry
import Causal.CompactSlabs
import Causal.CorrespondingPoints

/-!
# The facts A2 of `Causal.CBG.Geometry` for one causality, and the `K`-calculus without singular point

ETT programme, layer 1 (T-abs-lorentz-modelfree-hoist; ETT-layer imports only, no model, no metric). **No label
is marked.** Moved from lean-lorentz (`Lorentz/SmoothCausal/Facts.lean`, part 1, target T-loc-smooth-causal-ladder),
names and statements unchanged; `Geometry.a2Facts` was a check there (`Probe.lean` of that target).

* `A2Facts C sing₀`: the bodies of the fields A2 of `Causal.CBG.Geometry` for one causality (DEC-311: the eight
  consumed facts, the time function, the two slabs).
* `Geometry.a2Facts`: a `Geometry` gives them for each of its globally hyperbolic structures.
* `kSide_empty`: the `K`-calculus `KSide C S ∅` from global hyperbolicity, push-up and chronal neighbours.
* `a2Facts_empty` (new): `A2Facts C ∅` from global hyperbolicity, causal arc-connectedness, push-up and chronal
  neighbours, on a Hausdorff, second countable space.

## Hypothesis checklist

| `Causal.CBG.Geometry` | here |
|---|---|
| `M` Hausdorff, connected, second countable, `s` globally hyperbolic | not in `A2Facts`; ✓ carried by `Geometry.a2Facts` |
| `sing s 0` | `sing₀`, any set |
| `KSide`: `separates`, `isCompact` | ✓ carried by `kSide_empty`, as hypotheses on `S`; the other fields are proved |

## SCOPE (disclosed)

* The twelfth field A2, `secondCountable_of_cauchy`, is not in `A2Facts`: it speaks of an `M` not yet known to be second
  countable. Its body is empty on a second countable `M`.
* `A2Facts` is a list, not a hypothesis of any theorem of the library. The fields `restart_future`, `restart_past` are
  about pairs of structures and are not in it.
* `Causal.CBG.Geometry` has the `K`-calculus with its singular set as `kSide_future` (`Causal.CBG.Corresponding`); `kSide_empty`
  is for one causality, without a `Geometry`.
* Models: `Lorentz.TimeOrientation.causality_a2Facts` (lean-lorentz), at `sing₀ = ∅`; here
  `timelikeLine_a2Facts`, and `timelikeLine_kSide` (`Causal.CorrespondingPoints`) for `KSide`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace

universe u

namespace Causal.CBG

/-- **The facts A2 of `Causal.CBG.Geometry`, for one causality** `C` with singular set `sing₀`: the bodies of
the eleven fields A2 of `Geometry` on a second countable `M`, in their order (`secondCountable_of_cauchy`,
the twelfth, is empty there). In a `Geometry` each is asked of the globally hyperbolic structures only. -/
structure A2Facts {M : Type u} [TopologicalSpace M] (C : Causality M) (sing₀ : Set M) : Prop where
  causallyArcConnected : C.CausallyArcConnected
  tarentin : C.Tarentin
  pushUp : C.PushUp
  stronglyTarentinFuture : C.StronglyTarentinFuture
  stronglyTarentinPast : C.StronglyTarentinPastOff sing₀
  chronalPastEmpty : C.ChronalPastEmptyOn sing₀
  kPast : C.KPastOn sing₀
  kPastDense : C.KPastDenseOn sing₀
  timeFunction : ∃ T : M → ℝ, Continuous T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y
  isCompact_Jplus_inter_Jminus : ∀ S : Set M, C.IsCauchySurface S → ∀ p : M,
    IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {p})
  isCompact_Jminus_inter_Jplus : ∀ S : Set M, C.IsCauchySurface S → ∀ p : M,
    IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {p})

/-- **A `Geometry` gives the facts A2 for each of its globally hyperbolic structures**: `A2Facts` is the A2 block of
`Geometry`, field by field, with `sing₀ = sing s 0`. -/
theorem Geometry.a2Facts (𝔊 : Geometry.{u}) {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic) :
    A2Facts (𝔊.causality s) (𝔊.sing s 0) where
  causallyArcConnected := 𝔊.causallyArcConnected s hG
  tarentin := 𝔊.tarentin s hG
  pushUp := 𝔊.pushUp s hG
  stronglyTarentinFuture := 𝔊.stronglyTarentinFuture s hG
  stronglyTarentinPast := 𝔊.stronglyTarentinPast s hG
  chronalPastEmpty := 𝔊.chronalPastEmpty s hG
  kPast := 𝔊.kPast s hG
  kPastDense := 𝔊.kPastDense s hG
  timeFunction := 𝔊.timeFunction s hG
  isCompact_Jplus_inter_Jminus := 𝔊.isCompact_Jplus_inter_Jminus s hG
  isCompact_Jminus_inter_Jplus := 𝔊.isCompact_Jminus_inter_Jplus s hG

/-- **The `K`-calculus of a spacetime without singular point**: globally hyperbolic, push-up, chronal
neighbours. `S` is any set such that `J⁺(S)` is a neighbourhood of the points of `J⁺(S) ∖ S` and the slabs
`J⁺(S) ∩ J⁻(x)` are compact. -/
theorem kSide_empty {M : Type u} [TopologicalSpace M] [T2Space M] [FirstCountableTopology M]
    {C : Causality M} (hG : C.GloballyHyperbolic) (hP : C.PushUp) (hN : C.ChronalNeighbours)
    {S : Set M} (hsep : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y)
    (hK : ∀ x, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {x})) : KSide C S ∅ where
  pushUp := hP
  causal := hG.1
  isClosed_Jplus := hG.isClosed_Jplus_singleton hN.tarentin
  isClosed_Jminus := hG.isClosed_Jminus_singleton hN.tarentin
  Kminus_reg x _ := hP.Kminus_eq_Iminus (hN.1.mem_Zminus x)
  mem_Zminus x _ := hN.1.mem_Zminus x
  Kminus_sing _ hx := hx.elim
  Iminus_sing _ hx := hx.elim
  dense x := Causality.KPastDenseOn.Jminus_subset_closure_Kminus (S := (∅ : Set M))
    (fun _ h ↦ h.elim) hP (fun y _ ↦ hN.1.mem_Zminus y) (fun _ h ↦ h.elim) x
  separates := hsep
  isCompact := hK

/-- **The facts A2 without singular point**: on a Hausdorff, second countable space, a globally hyperbolic, causally
arc-connected causality with push-up and chronal neighbours has all of them at `sing₀ = ∅`. -/
theorem a2Facts_empty {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {C : Causality M} (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) : A2Facts C ∅ where
  causallyArcConnected := hC
  tarentin := hN.tarentin
  pushUp := hP
  stronglyTarentinFuture := hN.stronglyTarentinFuture
  stronglyTarentinPast p _ := hN.1.mem_Zminus p
  chronalPastEmpty _ h := h.elim
  kPast _ h := h.elim
  kPastDense _ h := h.elim
  timeFunction := hG.hasTimeFunction hN.tarentin
  isCompact_Jplus_inter_Jminus S hS p := by
    rw [inter_comm]; exact (Causality.compactSlabs_of_isCauchySurface hG hC hP hN hS p).1
  isCompact_Jminus_inter_Jplus S hS p := by
    rw [inter_comm]; exact (Causality.compactSlabs_of_isCauchySurface hG hC hP hN hS p).2

/-- **Witness** (kb/0011): the timelike line. -/
theorem timelikeLine_a2Facts : A2Facts timelikeLine ∅ :=
  a2Facts_empty timelikeLine_globallyHyperbolic timelikeLine_causallyArcConnected timelikeLine_pushUp
    timelikeLine_chronalNeighbours

end Causal.CBG
