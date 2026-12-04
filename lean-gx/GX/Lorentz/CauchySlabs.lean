import GX.Lorentz.NoCorresponding
import Causal.CurvesExtendSecondCountable
import Causal.CauchySeparation
import Causal.Flat.CBGCompact
import Causal.Flat.CBG
import Causal.LemmaKBare
import Causal.PushUp
import Causal.Model.StaticCauchy

/-!
# BBS § 6.5, toward (K): the slabs `J⁺(T) ∩ J⁻(x)` and `J⁻(T) ∩ J⁺(x)` are compact for every Cauchy surface `T`, model-free

Target `T-bbs-cauchy-slabs` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N38 § 2). No ledger label of its own: **nothing is marked**. It
serves the compactness clause of (K), `GX.SingularChartStructure.NoCorrCausal`
(`GX/Lorentz/NoCorresponding.lean`), in the « every Cauchy surface » reading that
NoCorresponding's REPORT took (its question 1) and N38 § 2 aligns the plan with. Lives under
`GX/Lorentz/` (DEC-33): imports lean-causal directly. **0 `sorry`**, standard axioms only.

> (N38 § 2) The compactness of `J⁺(T) ∩ J⁻(x)` for *every* Cauchy surface `T` assembles from
> four strict lean-causal lemmas, under named hypotheses: global hyperbolicity, Tarentin, causal
> arc-connectedness, a continuous time function, `J^∓` of open sets open, no past endpoint, and
> non-empty chronal cones. No Cauchy surface of record is needed.

## Main declarations

* **`GX.CauchySlabs.isCompact_Jplus_inter_Jminus`**: in a Causality on a T2, second countable,
  locally compact space, globally hyperbolic, Tarentin, causally arc-connected, with a
  continuous `τ` strictly increasing along `≤` (distinct ends), `J⁻` of open sets open,
  `NoPastEndpoint` and `NonemptyChronalCones`: `J⁺(T) ∩ J⁻(x)` is compact for every Cauchy
  surface `T` and every `x`.
* **`GX.CauchySlabs.isCompact_Jminus_inter_Jplus`**: the past slab `J⁻(T) ∩ J⁺(x)`, under the
  same hypotheses with `J⁺` of open sets open (the R1 step read on `C.dual`).
* **`GX.CauchySlabs.isCompact_slabs`**: both, for every Cauchy surface: the compactness clause
  of `NoCorrCausal`, verbatim.
* **`GX.CauchySlabs.isCompact_slabs_of_pushUp`**: the same with the openness of `J^∓` of open
  sets replaced by push-up and `Z⁺ = Z⁻ = M` (`isOpen_Jminus_of_pushUp`,
  `isOpen_Jplus_of_pushUp`), and **`GX.CauchySlabs.causalInputs_of_pushUp`**: under those
  hypotheses, a Causality has the whole conclusion of (K) (GH, Tarentin, push-up, both slabs
  for every Cauchy surface).
* **`GX.SingularChartStructure.noCorrCausal_of_pushUp`**: a class `P` all of whose members
  (with `D` extending `B.precausality`) carry the hypotheses of `causalInputs_of_pushUp`
  satisfies (K), `NoCorrCausal P`.
* Instance: **`GX.CauchySlabs.staticCausality_isCompact_slabs`** (every proper geodesic `X`,
  `τ = t`, every Cauchy surface), **`GX.CauchySlabs.minkowski_isCompact_slabs`** (Minkowski
  space `staticCausality (EuclideanSpace ℝ (Fin 2))`), and
  **`GX.CauchySlabs.minkowski_isCompact_slabs_slice`** (the slice `{t = 0}`, so the clause is
  not vacuous).

## Hypothesis checklist

| N38 § 2 hypothesis | here |
|---|---|
| T2, second countable, locally compact | ✓ carried (instances) |
| globally hyperbolic, Tarentin, causally arc-connected | ✓ carried |
| continuous `τ`, strictly increasing along `≤` between distinct points | ✓ carried |
| `J^∓` of open sets open | ✓ carried, one per orientation (`J⁻` for the future slab, `J⁺` for the past); ⚠ weakened in `_of_pushUp` to push-up and `Z^± = M` |
| `NoPastEndpoint`, `NonemptyChronalCones` | ✓ carried (used only for the closedness of `J^±(T)`, both orientations at once) |
| a Cauchy surface of record | ⚠ weakened: every Cauchy surface |

## SCOPE (disclosed)

(a) No hypothesis of the four strict lemmas is discharged for DEC-279's class or for the static
domain of `ũAdS₃` here: that is T-bbs-s6-cbg-causal-inputs and T-bbs-ads-static-domain-member.
(b) `NoPastEndpoint` is the only endpoint hypothesis: the past slab reuses the closedness of
`J⁻(T)` that `sigma_separe_of_nonemptyChronalCones` gives in the future orientation, so no
`NoFutureEndpoint` is asked.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Causal Causal.Causality

namespace GX

namespace CauchySlabs

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [LocallyCompactSpace M] {C : Causality M}

/-- **The future slab is compact for every Cauchy surface** (N38 § 2): `J⁺(T) ∩ J⁻(x)`. -/
theorem isCompact_Jplus_inter_Jminus (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W)) (hJ : C.NoPastEndpoint)
    (hI : C.NonemptyChronalCones) {T : Set M} (hS : C.IsCauchySurface T) (x : M) :
    IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x}) := by
  obtain ⟨hTp, hTm, -⟩ := hS.sigma_separe_of_nonemptyChronalCones hG.1 hC hJ hI
  exact CBG.isCompact_Jplus_inter_Jminus_of_isCompact hT hG hTp
    (hG.isCompact_Jminus_inter_of_isCauchySurface hT hC hτc hτ hJo hS
      (hS.isAcausal_of_t1_secondCountable hC) hTp hTm x)

/-- **The past slab is compact for every Cauchy surface**: `J⁻(T) ∩ J⁺(x)`. -/
theorem isCompact_Jminus_inter_Jplus (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) (hJ : C.NoPastEndpoint)
    (hI : C.NonemptyChronalCones) {T : Set M} (hS : C.IsCauchySurface T) (x : M) :
    IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) := by
  obtain ⟨hTp, hTm, -⟩ := hS.sigma_separe_of_nonemptyChronalCones hG.1 hC hJ hI
  exact CBG.isCompact_Jplus_inter_Jminus_of_isCompact (C := C.dual) (dual_tarentin.2 hT)
    (dual_globallyHyperbolic.2 hG) hTm
    (hG.isCompact_Jplus_inter_of_isCauchySurface hT hC hτc hτ hJo hS
      (hS.isAcausal_of_t1_secondCountable hC) hTp hTm x)

/-- **Both slabs, for every Cauchy surface**: the compactness clause of
`GX.SingularChartStructure.NoCorrCausal`, verbatim. -/
theorem isCompact_slabs (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
    (hJm : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W))
    (hJp : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) (hJ : C.NoPastEndpoint)
    (hI : C.NonemptyChronalCones) :
    ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) :=
  fun _ hS => ⟨isCompact_Jplus_inter_Jminus hG hT hC hτc hτ hJm hJ hI hS,
    isCompact_Jminus_inter_Jplus hG hT hC hτc hτ hJp hJ hI hS⟩

omit [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M] in
/-- `J⁻` of an open set is open under push-up and `Z⁺ = M`: lean-causal's
`isOpen_Jplus_of_pushUp` read on `C.dual`. -/
theorem isOpen_Jminus_of_pushUp_of_mem_Zplus (hP : C.PushUp) (hZ : ∀ p, p ∈ C.Zplus)
    {W : Set M} (hW : IsOpen W) : IsOpen (C.Jminus ⊤ W) :=
  isOpen_Jplus_of_pushUp (C := C.dual) (dual_pushUp.2 hP) hZ ⟨W, hW⟩

/-- **Both slabs from push-up**: `isCompact_slabs` with the openness of `J^∓` of open sets
replaced by push-up and `Z⁺ = Z⁻ = M`. -/
theorem isCompact_slabs_of_pushUp (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y) (hP : C.PushUp)
    (hZp : ∀ p, p ∈ C.Zplus) (hZm : ∀ p, p ∈ C.Zminus) (hJ : C.NoPastEndpoint)
    (hI : C.NonemptyChronalCones) :
    ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) :=
  isCompact_slabs hG hT hC hτc hτ (fun _ hW => isOpen_Jminus_of_pushUp_of_mem_Zplus hP hZp hW)
    (fun W hW => isOpen_Jplus_of_pushUp hP hZm ⟨W, hW⟩) hJ hI

/-- **The conclusion of (K) for one Causality**: globally hyperbolic, Tarentin, push-up, and
both slabs compact for every Cauchy surface. -/
theorem causalInputs_of_pushUp (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
    (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y) (hP : C.PushUp)
    (hZp : ∀ p, p ∈ C.Zplus) (hZm : ∀ p, p ∈ C.Zminus) (hJ : C.NoPastEndpoint)
    (hI : C.NonemptyChronalCones) :
    C.GloballyHyperbolic ∧ C.Tarentin ∧ C.PushUp ∧ ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) :=
  ⟨hG, hT, hP, isCompact_slabs_of_pushUp hG hT hC hτc hτ hP hZp hZm hJ hI⟩

/-! ### The instance: static spacetimes over a proper geodesic space, Minkowski space -/

section Static

variable {X : Type*} [MetricSpace X] [GeodesicSpace X]

/-- In a static spacetime, `t` is continuous and strictly increasing along `≤` between
distinct points. -/
theorem staticCausality_fst_lt {p q : ℝ × X} (h : (staticCausality X).le ⊤ p q)
    (hne : p ≠ q) : p.1 < q.1 := by
  have h1 : p.1 ≤ q.1 := by
    have := staticCausality.le_top_iff.1 h
    linarith [dist_nonneg (x := p.2) (y := q.2)]
  rcases h1.lt_or_eq with h1 | h1
  · exact h1
  · exact absurd (staticLe.eq_of_fst_eq h h1) hne

/-- Static spacetimes have non-empty chronological cones: `(t ± 1, x)`. -/
theorem staticCausality_nonemptyChronalCones :
    (staticCausality X).NonemptyChronalCones := fun x =>
  ⟨⟨(x.1 + 1, x.2), staticCausality.mem_Iplus_top.2 (by simp)⟩,
    ⟨(x.1 - 1, x.2), staticCausality.mem_Iminus_top.2 (by simp)⟩⟩

/-- Static spacetimes have no past endpoint. -/
theorem staticCausality_noPastEndpoint : (staticCausality X).NoPastEndpoint :=
  noPastEndpoint_def.2 staticCausality.Jminus_ne_singleton

/-- **Instance**: over a proper geodesic space, the static spacetime meets every hypothesis of
`causalInputs_of_pushUp` (`τ = t`), so it has the conclusion of (K) for every Cauchy
surface. -/
theorem staticCausality_isCompact_slabs [ProperSpace X] :
    (staticCausality X).GloballyHyperbolic ∧ (staticCausality X).Tarentin ∧
      (staticCausality X).PushUp ∧ ∀ T : Set (ℝ × X), (staticCausality X).IsCauchySurface T →
        (∀ x, IsCompact ((staticCausality X).Jplus ⊤ T ∩ (staticCausality X).Jminus ⊤ {x})) ∧
          ∀ x, IsCompact ((staticCausality X).Jminus ⊤ T ∩ (staticCausality X).Jplus ⊤ {x}) :=
  causalInputs_of_pushUp staticCausality.globallyHyperbolic staticCausality.tarentin
    staticCausality.causallyArcConnected continuous_fst
    (fun _ _ h hne => staticCausality_fst_lt h hne) staticCausality.pushUp
    staticCausality.mem_Zplus staticCausality.mem_Zminus staticCausality_noPastEndpoint
    staticCausality_nonemptyChronalCones

end Static

/-- **Instance, Minkowski space** `ℝ^{1,2}` as `staticCausality (EuclideanSpace ℝ (Fin 2))`:
both slabs are compact for every Cauchy surface. -/
theorem minkowski_isCompact_slabs :
    ∀ T : Set (ℝ × EuclideanSpace ℝ (Fin 2)),
      (staticCausality (EuclideanSpace ℝ (Fin 2))).IsCauchySurface T →
        (∀ x, IsCompact ((staticCausality (EuclideanSpace ℝ (Fin 2))).Jplus ⊤ T ∩
          (staticCausality (EuclideanSpace ℝ (Fin 2))).Jminus ⊤ {x})) ∧
        ∀ x, IsCompact ((staticCausality (EuclideanSpace ℝ (Fin 2))).Jminus ⊤ T ∩
          (staticCausality (EuclideanSpace ℝ (Fin 2))).Jplus ⊤ {x}) :=
  staticCausality_isCompact_slabs.2.2.2

/-- **Non-vacuity**: the slice `{t = 0}` of Minkowski space is a Cauchy surface, and its slabs
are compact. -/
theorem minkowski_isCompact_slabs_slice :
    (staticCausality (EuclideanSpace ℝ (Fin 2))).IsCauchySurface
        {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 = 0} ∧
      ∀ x, IsCompact ((staticCausality (EuclideanSpace ℝ (Fin 2))).Jplus ⊤
          {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.1 = 0} ∩
        (staticCausality (EuclideanSpace ℝ (Fin 2))).Jminus ⊤ {x}) :=
  ⟨staticCausality.isCauchySurface_slice 0,
    (minkowski_isCompact_slabs _ (staticCausality.isCauchySurface_slice 0)).1⟩

end CauchySlabs

namespace SingularChartStructure

universe u

/-- **(K) for a class from the slab hypotheses**: if every member `(N, B, D)` of `P` whose `D`
extends `B.precausality` is T2, second countable, locally compact, globally hyperbolic, Tarentin,
causally arc-connected, with push-up, `Z⁺ = Z⁻ = N`, a continuous time function strictly
increasing along `≤`, no past endpoint and non-empty chronal cones, then `NoCorrCausal P`. -/
theorem noCorrCausal_of_pushUp
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
      Causal.Causality N → Prop}
    (h : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.toPrecausality = B.precausality →
        T2Space N ∧ SecondCountableTopology N ∧ LocallyCompactSpace N ∧
        D.GloballyHyperbolic ∧ D.Tarentin ∧ D.CausallyArcConnected ∧ D.PushUp ∧
        (∀ p, p ∈ D.Zplus) ∧ (∀ p, p ∈ D.Zminus) ∧
        (∃ τ : N → ℝ, Continuous τ ∧ ∀ x y, D.le ⊤ x y → x ≠ y → τ x < τ y) ∧
        D.NoPastEndpoint ∧ D.NonemptyChronalCones) :
    NoCorrCausal P := by
  intro N _ B D hP hD
  obtain ⟨h2, hsc, hlc, hG, hT, hC, hPu, hZp, hZm, ⟨τ, hτc, hτ⟩, hJ, hI⟩ := h N B D hP hD
  exact CauchySlabs.causalInputs_of_pushUp hG hT hC hτc hτ hPu hZp hZm hJ hI

end SingularChartStructure

end GX
