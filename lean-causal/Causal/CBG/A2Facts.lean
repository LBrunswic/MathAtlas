import Causal.CBG.KGeometry
import Causal.CompactSlabs
import Causal.CauchySliceOrder
import Causal.CBG.SingularPast
import Causal.CorrespondingPoints

/-!
# The facts A2 of `Causal.CBG.KGeometry` for one causality, and the `K`-calculus without singular point

ETT programme, layer 1 (T-abs-lorentz-modelfree-hoist; ETT-layer imports only, no model, no metric). **No label
is marked.** Moved from lean-lorentz (`Lorentz/SmoothCausal/Facts.lean`, part 1, target T-loc-smooth-causal-ladder),
names and statements unchanged; `Geometry.a2Facts` was a check there (`Probe.lean` of that target).

* `A2Facts C sing₀`: for one causality, the facts A2 of `Causal.CBG.KGeometry`: the eight facts of DEC-311 (on `≪`, `K^±` and
  the singular set too), the time function, the two slabs. `Causal.CBG.Geometry` asks less, on `≤` only; what the theorem of the
  maximal extension uses of it, for one causality, is `MarginSide` (`Causal.CorrespondingMargin`).
* `KGeometry.a2Facts`: a `KGeometry` gives them for each of its globally hyperbolic structures.
* `kSide_empty`: the `K`-calculus `KSide C S ∅` from global hyperbolicity, push-up and chronal neighbours.
* `A2Facts.kSide`, `A2Facts.kSide_dual`: the `K`-calculus of the future of a Cauchy surface at the singular set, and that of its
  past, in the dual causality, with no singular point; `A2Facts.isClosed_isOpen`: `J^±(S)` are closed, `J^±(S) ∖ S` open
  (T-loc-singular-restart).
* `a2Facts_empty` (new): `A2Facts C ∅` from global hyperbolicity, causal arc-connectedness, push-up and chronal
  neighbours, on a Hausdorff, second countable space.

## Hypothesis checklist

| `Causal.CBG.KGeometry` | here |
|---|---|
| `M` Hausdorff, connected, second countable, `s` globally hyperbolic | not in `A2Facts`; ✓ carried by `KGeometry.a2Facts` |
| `sing s 0` | `sing₀`, any set |
| `KSide`: `separates`, `isCompact` | ✓ carried by `kSide_empty`, as hypotheses on `S`; the other fields are proved |

## SCOPE (disclosed)

* The field `secondCountable_of_cauchy` is not in `A2Facts`: it speaks of an `M` not yet known to be second
  countable. Its body is empty on a second countable `M`.
* `A2Facts` is a list of hypotheses, not minimal: the time function and the two slabs follow from the others; `A2Facts.kSide`, `A2Facts.kSide_dual` and `A2Facts.isClosed_isOpen` take it. The
  fields `restart_future`, `restart_past` are about pairs of structures and are not in it.
* Over a `Causal.CBG.KGeometry`, `A2Facts.kSide` and `A2Facts.kSide_dual` are `kSide_future` and `kSide_past`
  (`Causal.CBG.Corresponding`); `kSide_empty` asks chronal neighbours, so no singular point, and of `S` only the two clauses
  `separates` and `isCompact`.
* Models: `Lorentz.TimeOrientation.causality_a2Facts` (lean-lorentz), at `sing₀ = ∅`; here
  `timelikeLine_a2Facts`, and `timelikeLine_kSide` (`Causal.CorrespondingPoints`) for `KSide`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace

universe u

namespace Causal.CBG

/-- **The facts A2 of `Causal.CBG.KGeometry`, for one causality** `C` with singular set `sing₀`, on a second countable `M`
(`secondCountable_of_cauchy` is empty there). `timeFunction` is a theorem over a geometry, the others are fields. In a `KGeometry` each
is asked of the globally hyperbolic structures only. -/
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

/-- **A `KGeometry` gives the facts A2 for each of its globally hyperbolic structures**, with `sing₀ = sing s 0`. -/
theorem KGeometry.a2Facts (𝔊 : KGeometry.{u}) {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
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

/-- The former name of `KGeometry.a2Facts`. -/
alias Geometry.a2Facts := KGeometry.a2Facts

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

/-! ### The `K`-calculus of both sides, and `J^±(S)`, from the facts A2 -/

section KSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {C : Causality M} {S SM : Set M}

/-- **The future `K`-calculus from the facts A2** (`prop:K_calcul`, `prop:K_densite_sing`, `prop:GH_Jferme`), at the singular set
of the facts. `lem:Sigma_separe`'s neighbourhood clause is derived (`Jplus_mem_nhds_of_isCauchySurface`). -/
theorem A2Facts.kSide (hA : A2Facts C SM) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) : KSide C S SM where
  pushUp := hA.pushUp
  causal := hG.1
  isClosed_Jplus := hG.isClosed_Jplus_singleton hA.tarentin
  isClosed_Jminus := hG.isClosed_Jminus_singleton hA.tarentin
  Kminus_reg x hx := hA.pushUp.Kminus_eq_Iminus (hA.stronglyTarentinPast x hx)
  mem_Zminus := hA.stronglyTarentinPast
  Kminus_sing := hA.kPast
  Iminus_sing := hA.chronalPastEmpty
  dense := hA.kPastDense.Jminus_subset_closure_Kminus hA.pushUp hA.stronglyTarentinPast hA.kPast
  separates _ hy := Causality.Jplus_mem_nhds_of_isCauchySurface hG.1 hA.causallyArcConnected
    (Causality.curvesExtend_of_t1_secondCountable _) hS
    (hA.kPastDense.Jminus_subset_closure_Kminus hA.pushUp hA.stronglyTarentinPast hA.kPast)
    (hA.isCompact_Jminus_inter_Jplus S hS) hy
  isCompact := hA.isCompact_Jplus_inter_Jminus S hS

/-- **The past `K`-calculus**: at every point, BTZ included, `K⁺ = I⁺`; read in the dual causality, with no singular point. -/
theorem A2Facts.kSide_dual (hA : A2Facts C SM) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) :
    KSide C.dual S ∅ where
  pushUp := Causality.dual_pushUp.2 hA.pushUp
  causal := Causality.dual_isCausal.2 hG.1
  isClosed_Jplus := hG.isClosed_Jminus_singleton hA.tarentin
  isClosed_Jminus := hG.isClosed_Jplus_singleton hA.tarentin
  Kminus_reg x _ := hA.pushUp.Kplus_eq_Iplus (hA.stronglyTarentinFuture x)
  mem_Zminus x _ := hA.stronglyTarentinFuture x
  Kminus_sing _ hx := hx.elim
  Iminus_sing _ hx := hx.elim
  dense := hA.stronglyTarentinFuture.Jplus_subset_closure_Kplus hA.pushUp
  separates _ hy := Causality.Jminus_mem_nhds_of_isCauchySurface hG.1 hA.causallyArcConnected
    (Causality.curvesExtend_of_t1_secondCountable _) hS
    (hA.stronglyTarentinFuture.Jplus_subset_closure_Kplus hA.pushUp)
    (hA.isCompact_Jplus_inter_Jminus S hS) hy
  isCompact := hA.isCompact_Jminus_inter_Jplus S hS

/-- `J^±(S)` closed, and the points strictly above, or below, `S` form an open set. -/
theorem A2Facts.isClosed_isOpen (hA : A2Facts C SM) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) :
    (IsClosed (C.Jplus ⊤ S) ∧ IsOpen (C.Jplus ⊤ S \ S)) ∧ IsClosed (C.Jminus ⊤ S) ∧ IsOpen (C.Jminus ⊤ S \ S) := by
  have hac := hS.isAcausal_of_t1_secondCountable hA.causallyArcConnected
  have h1 : IsClosed (C.Jminus ⊤ S) :=
    Causality.isClosed_Jminus_of_isCompact_slabs hA.tarentin (hA.isCompact_Jminus_inter_Jplus S hS)
  have h2 : IsClosed (C.Jplus ⊤ S) := Causality.isClosed_Jminus_of_isCompact_slabs (C := C.dual)
    (Causality.dual_tarentin.2 hA.tarentin) (hA.isCompact_Jplus_inter_Jminus S hS)
  have h3 := Causality.Jplus_diff_eq_compl_Jminus hG.1 hac hS.cover_of_t1_secondCountable
  have h4 : C.Jminus ⊤ S \ S = (C.Jplus ⊤ S)ᶜ :=
    Causality.Jplus_diff_eq_compl_Jminus (C := C.dual) (Causality.dual_isCausal.2 hG.1) (Causality.dual_isAcausal.2 hac)
      fun x => (hS.cover_of_t1_secondCountable x).symm
  exact ⟨⟨h2, h3 ▸ h1.isOpen_compl⟩, h1, h4 ▸ h2.isOpen_compl⟩

end KSide

end Causal.CBG
