import Causal.Determination
import Causal.NestedConverse
import Causal.NestedTransfer

/-!
# Dominating causalities

Target `T-abs-dominating` (`programme/roadmap.toml`, DEC-386); layer 1: no model is imported. **No label is marked**: no label of
`ETT.tex`. The statements are those of the lecture notes, `lectures/ett/16-dominating.tex`, section « Domination »; their labels are
given between brackets.

> Let an equation on $M$ be given, and let $u\in\mathrm{Sol}(M)$. A causality $\mathscr C$ on $M$ *dominates* the equation at $u$ if $u$ is
> determined by the past and determined by the future for $\mathscr C$. It dominates the equation if it does so at every
> $u\in\mathrm{Sol}(M)$. (`def:dominating`)

> *A causality which is faster than a dominating one is dominating.* If $\mathscr C$ is causally arc-connected and dominates the equation at
> $u$, […] near a closed set $S$, the values of $u$ determine it on the domains $D^+(S)$ and $D^-(S)$ of $\mathscr C$. This holds for each
> dominating causality, hence on the union of all their domains.

## What is proved

* `Causality.Dominates C E u`, `Causality.DominatesEquation C E` [`def:dominating`].
* `Dominates.of_faster`, `DominatesEquation.of_faster`: monotone in the causality; `dual_dominates_iff`: symmetric by time reversal.
* `Dominates.of_sol_subset`: with fewer solutions, more causalities dominate.
* `Equation.dominatedDomain E u S`: the union of `D⁺(S) ∪ D⁻(S)` over the causally arc-connected causalities which dominate `E` at `u`.
  **`Equation.eventuallyEq_of_mem_dominatedDomain`**: a solution equal to `u` near `S` closed is equal to `u` near each of its points.
* `IsCauchySurface.eq_of_dominates`: with a closed Cauchy surface of one of them, `v = u`; and then `dominatedDomain E u S = M`.
* `dominates_iff_leNested_of_slowest`, `dominates_iff_curveNestedOn_of_slowest`: if there is a slowest dominating causality in a given
  class, a causality of this class dominates iff it is faster; if the slowest is causally arc-connected, iff all its causal curves are
  causal for the other (notes for the author, after the exercises).
* **`not_exists_slowest_of_isCausal`** (not in the text): among *all* the causalities there is no slowest dominating one, for any
  equation, as soon as one without time loop dominates and two solutions differ near a point. Time reversal gives it. So the
  question makes sense only in a class which fixes the direction of time.
* `not_exists_slowest_dominatesEquation_of_isCausal`: the same for « dominates the equation », at every solution.
* `DeterminedByPast.exists_le`: a point near which a solution can change has others before it, as near as one wants.
* Two criteria: `Dominates.of_continuation` (two solutions on a small open set, equal near one point, are equal; and each point has
  others before it and after it, as near as one wants) and `not_determinedByPast_of_eventuallyEq` (another solution, equal to `u` near each
  point before `p`, and not near `p`).

* `localEquation P hP`: the equation « `P u p` at each point `p` », for a condition `P` on the germ of `u` at `p`. A map on an open `U` is read
  through its extension by `0` (`zeroExt`), which changes nothing near the points of `U` (`mem_localEquation_iff`).

## Hypothesis checklist

| the text | here |
|---|---|
| `M` a manifold, Hausdorff, with a countable basis | ⚠ weakened: a topological space; Hausdorff and second countable for the theorems on domains |
| `u ∈ Sol(M)` in the definition | ⚠ weakened: any map `u : M → B`; `DominatesEquation` is about the solutions |
| `C` causally arc-connected, `S` closed, `v = u` on a neighbourhood of `S` | ✓ carried (near each point of `S`, which is the same) |
| faster: `x ≤_U y` implies `x ≤'_U y` for every open `U` | ✓ `LeNested` |

## SCOPE (disclosed)

* The union in `dominatedDomain` is over the causalities `Causality M` on the type `M`; it is empty if none is causally arc-connected and
  dominating (`subset_dominatedDomain` needs one).
* `localEquation` needs a zero in the set of values, to extend the maps.
* The examples, and an instance where all the hypotheses hold, are in `Causal.Model.Dominating`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v

namespace Causality

variable {M : Type u} {B : Type v} [TopologicalSpace M]

/-! ### The definition -/

/-- **`C` dominates the equation `E` at `u`** (`def:dominating`): `u` is determined by the past and by the future for `C`. -/
def Dominates (C : Causality M) (E : Equation M B) (u : M → B) : Prop :=
  C.DeterminedByPast E u ∧ C.DeterminedByFuture E u

/-- **`C` dominates the equation `E`** (`def:dominating`): it does so at every solution on `M`. -/
def DominatesEquation (C : Causality M) (E : Equation M B) : Prop :=
  ∀ u : M → B, E.IsSolution u → C.Dominates E u

variable {C C' : Causality M} {E E' : Equation M B} {u v : M → B} {S : Set M}

/-- **A causality which is faster than a dominating one is dominating**, at one solution. -/
theorem Dominates.of_faster (h : C.LeNested C') (hu : C.Dominates E u) : C'.Dominates E u :=
  ⟨hu.1.of_faster h, hu.2.of_faster h⟩

/-- **A causality which is faster than a dominating one is dominating.** -/
theorem DominatesEquation.of_faster (h : C.LeNested C') (hE : C.DominatesEquation E) : C'.DominatesEquation E :=
  fun u hu => (hE u hu).of_faster h

/-- **Domination is symmetric by time reversal.** -/
theorem dual_dominates_iff : C.dual.Dominates E u ↔ C.Dominates E u := and_comm

theorem dual_dominatesEquation_iff : C.dual.DominatesEquation E ↔ C.DominatesEquation E :=
  forall₂_congr fun _ _ => dual_dominates_iff

/-- An equation with fewer solutions is determined by the past more easily. -/
theorem DeterminedByPast.of_sol_subset (h : ∀ U, E'.Sol U ⊆ E.Sol U) (hu : C.DeterminedByPast E u) :
    C.DeterminedByPast E' u := fun p N hN =>
  let ⟨U, hpU, hUN, hU⟩ := hu p N hN
  ⟨U, hpU, hUN, fun v hv => hU v (h U hv)⟩

theorem Dominates.of_sol_subset (h : ∀ U, E'.Sol U ⊆ E.Sol U) (hu : C.Dominates E u) : C.Dominates E' u :=
  ⟨hu.1.of_sol_subset h, DeterminedByPast.of_sol_subset (C := C.dual) h hu.2⟩

/-! ### The domain which is determined -/

/-- Near a closed `S`, the values of `u` determine it on `D⁺(S) ∪ D⁻(S)`, for a dominating causality. -/
theorem Dominates.eventuallyEq_of_mem_union [T2Space M] [SecondCountableTopology M] (hu : C.Dominates E u)
    (hC : C.CausallyArcConnected) (hS : IsClosed S) (hv : E.IsSolution v) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : M}
    (hp : p ∈ C.futureDomain ⊤ S ∪ C.pastDomain ⊤ S) : v =ᶠ[𝓝 p] u :=
  hp.elim (hu.1.eventuallyEq_of_mem_futureDomain hC hS hv huv) (hu.2.eventuallyEq_of_mem_pastDomain hC hS hv huv)

/-- **With a closed Cauchy surface of a dominating causality, `v = u`.** -/
theorem IsCauchySurface.eq_of_dominates [T2Space M] [SecondCountableTopology M] (hSc : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hu : C.Dominates E u) (hS : IsClosed S) (hv : E.IsSolution v)
    (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) : v = u :=
  IsCauchySurface.eq_of_determined hC hu.1 hu.2 hSc hS hv huv

end Causality

open Causality

namespace Equation

variable {M : Type u} {B : Type v} [TopologicalSpace M] {C : Causality M} {E : Equation M B} {u v : M → B} {S : Set M}

variable (E u S) in
/-- **The union of the domains `D⁺(S) ∪ D⁻(S)`** of all the causally arc-connected causalities which dominate `E` at `u`. -/
def dominatedDomain : Set M :=
  {p | ∃ C : Causality M, C.CausallyArcConnected ∧ C.Dominates E u ∧ p ∈ C.futureDomain ⊤ S ∪ C.pastDomain ⊤ S}

theorem domains_subset_dominatedDomain (hC : C.CausallyArcConnected) (hu : C.Dominates E u) :
    C.futureDomain ⊤ S ∪ C.pastDomain ⊤ S ⊆ E.dominatedDomain u S := fun _ hp => ⟨C, hC, hu, hp⟩

theorem subset_dominatedDomain (hC : C.CausallyArcConnected) (hu : C.Dominates E u) : S ⊆ E.dominatedDomain u S :=
  fun _ hp => ⟨C, hC, hu, Or.inl (subset_futureDomain (subset_univ _) hp)⟩

/-- **The values of `u` near a closed `S` determine it on the union of the domains of all the dominating causalities.** -/
theorem eventuallyEq_of_mem_dominatedDomain [T2Space M] [SecondCountableTopology M] (hS : IsClosed S)
    (hv : E.IsSolution v) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : M} (hp : p ∈ E.dominatedDomain u S) : v =ᶠ[𝓝 p] u :=
  let ⟨_, hC, hu, h⟩ := hp
  hu.eventuallyEq_of_mem_union hC hS hv huv h

/-- With a Cauchy surface of one dominating causality, this union is `M`. -/
theorem dominatedDomain_eq_univ (hC : C.CausallyArcConnected) (hu : C.Dominates E u) (hS : C.IsCauchySurface S) :
    E.dominatedDomain u S = univ :=
  univ_subset_iff.1 ((IsCauchySurfaceOn.futureDomain_union_pastDomain hS).symm.subset.trans
    (domains_subset_dominatedDomain hC hu))

end Equation

namespace Causality

variable {M : Type u} {B : Type v} [TopologicalSpace M] {C C' : Causality M} {E : Equation M B} {u : M → B}

/-! ### If there is a slowest one -/

/-- **If `C` is the slowest dominating causality among those with a property `P`, the dominating ones among them are those which are faster
than `C`.** With `P` always true, `C` is the slowest of all; but see `not_exists_slowest_of_isCausal`. -/
theorem dominates_iff_leNested_of_slowest {P : Causality M → Prop} (hC : C.Dominates E u)
    (hmin : ∀ D : Causality M, P D → D.Dominates E u → C.LeNested D) (hP : P C') : C'.Dominates E u ↔ C.LeNested C' :=
  ⟨hmin C' hP, fun h => hC.of_faster h⟩

/-- **If moreover it is causally arc-connected**, they are those for which all its causal curves are causal. -/
theorem dominates_iff_curveNestedOn_of_slowest {P : Causality M → Prop} (hC : C.Dominates E u)
    (hmin : ∀ D : Causality M, P D → D.Dominates E u → C.LeNested D) (hP : P C') (harc : C.CausallyArcConnected) :
    C'.Dominates E u ↔ CurveNestedOn C C' ⊤ :=
  (dominates_iff_leNested_of_slowest hC hmin hP).trans (leNested_iff_curveNestedOn_top harc)

/-- **Something is before `p`**: if `u` is determined by the past, and another solution `v` is not equal to `u` near `p`, then every
open set which contains `p` has a point which is before `p` in it, and is not `p`. -/
theorem DeterminedByPast.exists_le (hu : C.DeterminedByPast E u) {v : M → B} (hv : E.IsSolution v) {p : M}
    (hp : ¬ v =ᶠ[𝓝 p] u) {U : Opens M} (hpU : p ∈ U) : ∃ y, C.le U y p ∧ y ≠ p := by
  by_contra h
  push Not at h
  obtain ⟨W, hpW, hWU, hW⟩ := hu p U (U.isOpen.mem_nhds hpU)
  refine hp ?_
  have h1 := hW (fun x : W => v x) (hv.restrict W) fun y hy hne => absurd (h y (C.le_mono hWU hy)) hne
  filter_upwards [h1, W.isOpen.mem_nhds hpW] with z hz hzW using hz hzW

/-- **Among all the causalities, there is no slowest dominating one**, for any equation, as soon as one without time loop dominates at `u`
and there is a solution which is not equal to `u` near some point: domination does not see the direction of time
(`dual_dominates_iff`), so the slowest one would be slower than its opposite, and `x ≤ y` only if `x = y`. -/
theorem not_exists_slowest_of_isCausal {v : M → B} (hv : E.IsSolution v) {p : M} (hp : ¬ v =ᶠ[𝓝 p] u)
    (hC' : C'.Dominates E u) (hcaus : C'.IsCausal) :
    ¬ ∃ C : Causality M, C.Dominates E u ∧ ∀ D : Causality M, D.Dominates E u → C.LeNested D := by
  rintro ⟨C, hC, hmin⟩
  obtain ⟨y, hy, hne⟩ := hC.1.exists_le hv hp (U := ⊤) trivial
  exact hne (LeNested.isCausal (hmin C' hC') hcaus hy (hmin C.dual (dual_dominates_iff.2 hC) hy))

/-- **The same for the equation**, at every solution: there is no slowest causality among those which dominate the equation, as soon as one
without time loop dominates it and two solutions are not equal near some point. -/
theorem not_exists_slowest_dominatesEquation_of_isCausal {v : M → B} (hu : E.IsSolution u) (hv : E.IsSolution v) {p : M}
    (hp : ¬ v =ᶠ[𝓝 p] u) (hC' : C'.DominatesEquation E) (hcaus : C'.IsCausal) :
    ¬ ∃ C : Causality M, C.DominatesEquation E ∧ ∀ D : Causality M, D.DominatesEquation E → C.LeNested D := by
  rintro ⟨C, hC, hmin⟩
  obtain ⟨y, hy, hne⟩ := (hC u hu).1.exists_le hv hp (U := ⊤) trivial
  exact hne (LeNested.isCausal (hmin C' hC') hcaus hy (hmin C.dual (dual_dominatesEquation_iff.2 hC) hy))

/-! ### Two criteria -/

/-- **A criterion for « determined by the past »**: each point has small open neighbourhoods on which a solution equal to `u`
near one point is `u`, and each point has another one before it in every open set. -/
theorem DeterminedByPast.of_continuation
    (hE : ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ v ∈ E.Sol U, ∀ y ∈ U,
      (∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z) → ∀ z (hz : z ∈ U), v ⟨z, hz⟩ = u z)
    (hC : ∀ (U : Opens M) (p : M), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p) : C.DeterminedByPast E u := fun p N hN => by
  obtain ⟨U, hpU, hUN, hU⟩ := hE p N hN
  refine ⟨U, hpU, hUN, fun v hv h => ?_⟩
  obtain ⟨y, hy, hne⟩ := hC U p hpU
  exact Eventually.of_forall (hU v hv y (C.le_mem_left hy) (h y hy hne))

/-- **A criterion for domination**, the same with a point before and a point after. -/
theorem Dominates.of_continuation
    (hE : ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ v ∈ E.Sol U, ∀ y ∈ U,
      (∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z) → ∀ z (hz : z ∈ U), v ⟨z, hz⟩ = u z)
    (hP : ∀ (U : Opens M) (p : M), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p)
    (hF : ∀ (U : Opens M) (p : M), p ∈ U → ∃ y, C.le U p y ∧ y ≠ p) : C.Dominates E u :=
  ⟨.of_continuation hE hP, DeterminedByPast.of_continuation (C := C.dual) hE hF⟩

/-- **A criterion for « not determined by the past »**: a solution `v` on `M`, equal to `u` near each point which is before `p`
and is not `p`, and not equal to `u` near `p`. -/
theorem not_determinedByPast_of_eventuallyEq {v : M → B} (hv : E.IsSolution v) {p : M}
    (h : ∀ y, C.le ⊤ y p → y ≠ p → v =ᶠ[𝓝 y] u) (hp : ¬ v =ᶠ[𝓝 p] u) : ¬ C.DeterminedByPast E u := fun hu => by
  obtain ⟨U, hpU, -, hU⟩ := hu p univ univ_mem
  refine hp ?_
  have h1 := hU (fun x : U => v x) (hv.restrict U) fun y hy hne =>
    (h y (C.le_mono le_top hy) hne).mono fun z hz _ => hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU using hz hzU

end Causality

/-! ### Equations given by a condition near each point -/

section LocalEquation

variable {M : Type u} {B : Type v} [TopologicalSpace M] [Zero B]

open Classical in
/-- A map on the open set `U`, extended by `0` to `M`. -/
noncomputable def zeroExt (U : Opens M) (u : U → B) (z : M) : B := if h : z ∈ U then u ⟨z, h⟩ else 0

theorem zeroExt_of_mem {U : Opens M} {u : U → B} {z : M} (h : z ∈ U) : zeroExt U u z = u ⟨z, h⟩ := dif_pos h

theorem zeroExt_eventuallyEq {U V : Opens M} (h : V ≤ U) (u : U → B) {p : M} (hp : p ∈ V) :
    zeroExt V (fun x : V => u ⟨x, h x.2⟩) =ᶠ[𝓝 p] zeroExt U u := by
  filter_upwards [V.isOpen.mem_nhds hp] with z hz
  rw [zeroExt_of_mem hz, zeroExt_of_mem (h hz)]

theorem zeroExt_restrict_eventuallyEq {U : Opens M} (f : M → B) {p : M} (hp : p ∈ U) :
    zeroExt U (fun x : U => f x) =ᶠ[𝓝 p] f := by
  filter_upwards [U.isOpen.mem_nhds hp] with z hz
  rw [zeroExt_of_mem hz]

/-- The equation « `P u p` at each point `p` », for a condition `P` on the germ of `u` at `p`. A map on `U` is read near `p ∈ U` through
its extension by `0`, which is the same near `p` (`mem_localEquation_iff`). -/
noncomputable def localEquation (P : (M → B) → M → Prop) (hP : ∀ f g p, f =ᶠ[𝓝 p] g → P f p → P g p) : Equation M B where
  Sol U := {u | ∀ p ∈ U, P (zeroExt U u) p}
  restrict h u hu p hp := hP _ _ _ (zeroExt_eventuallyEq h u hp).symm (hu p (h hp))
  glue 𝒪 h𝒪 hcov u hu p hp := by
    obtain ⟨O, hO, hpO⟩ := hcov p hp
    exact hP _ _ _ (zeroExt_eventuallyEq (h𝒪 O hO) u hpO) (hu O hO p hpO)

variable {P : (M → B) → M → Prop} {hP : ∀ f g p, f =ᶠ[𝓝 p] g → P f p → P g p}

/-- The restriction to `U` of a map `f` of `M` is a solution iff `P f p` at each `p ∈ U`. -/
theorem mem_localEquation_iff {U : Opens M} {f : M → B} :
    (fun x : U => f x) ∈ (localEquation P hP).Sol U ↔ ∀ p ∈ U, P f p :=
  forall₂_congr fun _ hp => ⟨hP _ _ _ (zeroExt_restrict_eventuallyEq f hp),
    hP _ _ _ (zeroExt_restrict_eventuallyEq f hp).symm⟩

theorem localEquation_isSolution_iff {f : M → B} : (localEquation P hP).IsSolution f ↔ ∀ p, P f p :=
  mem_localEquation_iff.trans ⟨fun h p => h p trivial, fun h p _ => h p⟩

end LocalEquation

end Causal
