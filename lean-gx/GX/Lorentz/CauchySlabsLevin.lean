import GX.Lorentz.CauchySlabs
import GX.BBS.Coincide
import GX.BBS.ClosureAchronal
import GX.BBS.ChronalNeighbours
import GX.BBS.CauchyConvex
import Causal.LevinTimeFunction

/-!
# BBS § 6.5, toward (K): the slab clause from GH, Tarentin, push-up, `Z^±` and causal arc-connectedness, model-free (Levin's time function); for a particle structure at κ = −1, (K) is GH, Tarentin and push-up

Target `T-bbs-ads-static-domain-member` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N39 § 3, § 4). No ledger label of its own: **nothing is marked**.
It serves (K), `GX.SingularChartStructure.NoCorrCausal` (`GX/Lorentz/NoCorresponding.lean`),
in the « every Cauchy surface » reading of `GX/Lorentz/CauchySlabs.lean`. Lives under
`GX/Lorentz/` once graduated (DEC-33): imports lean-causal's `Causal.LevinTimeFunction`
directly. **0 `sorry`**, standard axioms only.

> (N39 § 3) The reduction is model-free. On a T2, second countable spacetime, GH, Tarentin,
> push-up, causal arc-connectedness, `Z^±` and no past endpoint give the conclusion of (K):
> Levin's `τ` and local compactness feed `causalInputs_of_pushUp`.

## Main declarations

* **`GX.CauchySlabsLevin.causalInputs_of_levin`**: on a T2, second countable space, a Causality
  globally hyperbolic, Tarentin, with push-up, causally arc-connected, with `Z⁺ = Z⁻ = M` and no
  past endpoint has the conclusion of (K) (GH, Tarentin, push-up, both slabs compact for every
  Cauchy surface). Local compactness is `Causal.Causality.locallyCompactSpace_of_globallyHyperbolic`,
  the time function `Causal.Causality.exists_timeFunction_of_secondCountable` (Levin).
* `GX.CauchySlabsLevin.nonemptyChronalCones_of_mem_Zplus_Zminus` (`Z^±` with `U = M`),
  `GX.CauchySlabsLevin.noPastEndpoint_of_mem_Zminus` (`Z⁻` and no isolated point),
  `GX.CauchySlabsLevin.noPastEndpoint_of_mem_Zminus_of_chronological` (`Z⁻` and `x ≪ x`
  excluded), and **`GX.CauchySlabsLevin.causalInputs_of_levin_of_noIsolatedPoint`**: the
  reduction with « no past endpoint » replaced by « no isolated point ».
* **`GX.SingularChartStructure.IsParticleStructure.noIsolatedPoint`**: a T2 particle
  structure at κ = −1 has no isolated point (a regular point by density of `M ∖ 𝓛`, `Z⁺` there,
  and a time-like curve of record from an isolated point is constant, which `KLt` excludes).
* **`GX.SingularChartStructure.IsParticleStructure.causalInputs_of_levin`** (the corollary of
  N39 § 4): for a T2, second countable particle structure `B` at κ = −1 and a Causality `D` of
  record (`D.toPrecausality = B.precausality`), GH, Tarentin and push-up of `D` give the
  conclusion of (K); and **`GX.SingularChartStructure.noCorrCausal_of_levin`**: a class all of
  whose members are T2, second countable particle structures whose Causalities of record are
  GH, Tarentin and push-up satisfies (K), `NoCorrCausal P`.
* Instance: **`GX.CauchySlabsLevin.minkowski_causalInputs_of_levin`** (Minkowski space
  `staticCausality (EuclideanSpace ℝ (Fin 2))`, through the reduction, no time function given);
  the particle-structure instance is `GX/Lorentz/StaticDomainMember.lean`.

## Hypothesis checklist (the roadmap block, (1))

| roadmap | here |
|---|---|
| T2, second countable | ✓ carried (instances) |
| globally hyperbolic, Tarentin, push-up, causally arc-connected | ✓ carried |
| `Z⁺ = Z⁻ = M` | ✓ carried |
| no past endpoint | ✓ carried in `causalInputs_of_levin`; ⚠ replaced by « no point is isolated » in `…_of_noIsolatedPoint` (N39 § 3's first option) |
| local compactness, time function | ✓ derived (Levin), not carried |
| `NonemptyChronalCones` | ✓ derived from `Z^±` |
| corollary: T2, second countable particle structure at κ = −1, `D` of record | ✓ carried; `CausallyArcConnected` (`causallyArcConnected`), `Z^±` (`mem_Zminus_inter_Zplus`), no isolated point (new here) derived |

## SCOPE (disclosed)

(a) N39 § 3's second option, « `x ≪ x` is excluded directly in a causal `D` », does not hold
model-free: a one-point space with `≪` the diagonal is causal. Chronology is therefore its own
hypothesis in `noPastEndpoint_of_mem_Zminus_of_chronological`; the corollary uses the first
option (no isolated point), which a particle structure has.
(b) GH, Tarentin and push-up are carried by the corollary: for DEC-279's class they are
T-bbs-s6-cbg-causal-inputs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin (`Causal.LevinTimeFunction`).
-/

open Set Topology Causal Causal.Causality

namespace GX

namespace CauchySlabsLevin

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

/-- **Non-empty chronal cones from `Z^±`**: read `Z⁺` and `Z⁻` with the neighbourhood `M`. -/
theorem nonemptyChronalCones_of_mem_Zplus_Zminus (hZp : ∀ p, p ∈ C.Zplus)
    (hZm : ∀ p, p ∈ C.Zminus) : C.NonemptyChronalCones :=
  fun x => ⟨((hZp x) univ Filter.univ_mem).mono inter_subset_left,
    ((hZm x) univ Filter.univ_mem).mono inter_subset_left⟩

/-- **No past endpoint from `Z⁻` and no isolated point**: if `J⁻(x) = {x}`, then `I⁻(x) ⊆ {x}`
is non-empty by `Z⁻`, so `{x} = I⁻(x)` is open. -/
theorem noPastEndpoint_of_mem_Zminus (hZm : ∀ p, p ∈ C.Zminus)
    (hiso : ∀ x : M, ¬ IsOpen ({x} : Set M)) : C.NoPastEndpoint := by
  rw [noPastEndpoint_def]
  intro x hx
  obtain ⟨y, hy, -⟩ := hZm x univ Filter.univ_mem
  have hsub : C.Iminus ⊤ {x} ⊆ {x} := fun z hz => hx ▸ C.Iminus_subset_Jminus hz
  have hyx : y = x := hsub hy
  subst hyx
  have heq : C.Iminus ⊤ {y} = {y} :=
    Subset.antisymm hsub (singleton_subset_iff.2 hy)
  exact hiso y (heq ▸ C.isOpen_Iminus)

/-- **No past endpoint from `Z⁻` and chronology**: if `J⁻(x) = {x}`, the point of `I⁻(x)` that
`Z⁻` gives is `x`, so `x ≪ x`. -/
theorem noPastEndpoint_of_mem_Zminus_of_chronological (hZm : ∀ p, p ∈ C.Zminus)
    (hc : ∀ x : M, ¬ C.lt ⊤ x x) : C.NoPastEndpoint := by
  rw [noPastEndpoint_def]
  intro x hx
  obtain ⟨y, hy, -⟩ := hZm x univ Filter.univ_mem
  have hsub : C.Iminus ⊤ {x} ⊆ {x} := fun z hz => hx ▸ C.Iminus_subset_Jminus hz
  have hyx : y = x := hsub hy
  subst hyx
  obtain ⟨a, ha, hlt⟩ := hy
  rw [mem_singleton_iff] at ha
  subst ha
  exact hc a hlt

variable [T2Space M] [SecondCountableTopology M]

/-- **The model-free reduction** (N39 § 3): on a T2, second countable space, a Causality which
is globally hyperbolic, Tarentin, with push-up, causally arc-connected, with `Z⁺ = Z⁻ = M` and
no past endpoint has the conclusion of (K). Local compactness and the time function are Levin's,
non-empty chronal cones come from `Z^±`. -/
theorem causalInputs_of_levin (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hP : C.PushUp)
    (hC : C.CausallyArcConnected) (hZp : ∀ p, p ∈ C.Zplus) (hZm : ∀ p, p ∈ C.Zminus)
    (hJ : C.NoPastEndpoint) :
    C.GloballyHyperbolic ∧ C.Tarentin ∧ C.PushUp ∧ ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) := by
  haveI := Causality.locallyCompactSpace_of_globallyHyperbolic hT hG
  obtain ⟨τ, hτc, -, hτ⟩ := Causality.exists_timeFunction_of_secondCountable hT hG
  exact CauchySlabs.causalInputs_of_pushUp hG hT hC hτc hτ hP hZp hZm hJ
    (nonemptyChronalCones_of_mem_Zplus_Zminus hZp hZm)

/-- **The reduction with no isolated point** in place of « no past endpoint ». -/
theorem causalInputs_of_levin_of_noIsolatedPoint (hG : C.GloballyHyperbolic)
    (hT : C.Tarentin) (hP : C.PushUp) (hC : C.CausallyArcConnected) (hZp : ∀ p, p ∈ C.Zplus)
    (hZm : ∀ p, p ∈ C.Zminus) (hiso : ∀ x : M, ¬ IsOpen ({x} : Set M)) :
    C.GloballyHyperbolic ∧ C.Tarentin ∧ C.PushUp ∧ ∀ T : Set M, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) :=
  causalInputs_of_levin hG hT hP hC hZp hZm (noPastEndpoint_of_mem_Zminus hZm hiso)

end CauchySlabsLevin

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {B : SingularKStructure (-1) M}

/-- **A T2 particle structure at κ = −1 has no isolated point.** An isolated `x` is regular
(`dense_compl_sing`), so in `Z⁺` of the Causality of record: some `y ∈ I⁺(x) ∩ {x}`, i.e. a
time-like curve of record from `x`, which is constant because `{x}` is clopen; a time-like curve
from a regular point is not (`isNontrivialOn_of_isCurve_klt`). -/
theorem IsParticleStructure.noIsolatedPoint [T2Space M] (hB : B.IsParticleStructure)
    (x : M) : ¬ IsOpen ({x} : Set M) := by
  intro ho
  obtain ⟨y, hyx, hys⟩ := hB.dense_compl_sing.inter_open_nonempty {x} ho (singleton_nonempty x)
  rw [mem_singleton_iff] at hyx
  subst hyx
  have hD := B.adsParticleCausality_toPrecausality hB
  obtain ⟨z, hz, hzy⟩ := mem_Zplus_of_notMem_sing hD hys {y} (ho.mem_nhds rfl)
  rw [mem_singleton_iff] at hzy
  subst hzy
  obtain ⟨a, ha, hlt⟩ := hz
  rw [mem_singleton_iff] at ha
  subst ha
  rw [lt_iff_of_toPrecausality hD] at hlt
  obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 hlt
  obtain ⟨γ, hγ, -, h0, -⟩ := hb
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have himg : γ '' Icc 0 1 ⊆ {a} :=
    (isPreconnected_Icc.image γ hγ.1).subset_isClopen ⟨isClosed_singleton, ho⟩
      ⟨a, ⟨0, h0I, h0⟩, rfl⟩
  obtain ⟨s, hs, hne⟩ := isNontrivialOn_of_isCurve_klt hγ (h0 ▸ hys)
  exact hne ((himg ⟨s, hs, rfl⟩).trans (himg ⟨0, h0I, rfl⟩).symm)

/-- **(K) for one particle structure is GH, Tarentin and push-up** (N39 § 4): for a T2, second
countable particle structure `B` at κ = −1 and a Causality `D` of record, GH, Tarentin and
push-up of `D` give the conclusion of (K). Causal arc-connectedness is `causallyArcConnected`,
`Z^±` is `mem_Zminus_inter_Zplus`, the absence of isolated points is
`IsParticleStructure.noIsolatedPoint`. -/
theorem IsParticleStructure.causalInputs_of_levin [T2Space M] [SecondCountableTopology M]
    (hB : B.IsParticleStructure) {D : Causality M} (hD : D.toPrecausality = B.precausality)
    (hG : D.GloballyHyperbolic) (hT : D.Tarentin) (hP : D.PushUp) :
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧ ∀ T : Set M, D.IsCauchySurface T →
      (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x}) := by
  have hZ := hB.mem_Zminus_inter_Zplus hD
  exact CauchySlabsLevin.causalInputs_of_levin_of_noIsolatedPoint hG hT hP
    (causallyArcConnected hD) (fun p => (hZ p).2) (fun p => (hZ p).1)
    hB.noIsolatedPoint

universe u

/-- **(K) for a class of T2, second countable particle structures** is GH, Tarentin and push-up
of its members' Causalities of record. -/
theorem noCorrCausal_of_levin
    {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
      Causal.Causality N → Prop}
    (h : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → D.toPrecausality = B.precausality →
        T2Space N ∧ SecondCountableTopology N ∧ B.IsParticleStructure ∧
        D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp) :
    NoCorrCausal P := by
  intro N _ B D hPm hD
  obtain ⟨h2, hsc, hB, hG, hT, hPu⟩ := h N B D hPm hD
  exact hB.causalInputs_of_levin hD hG hT hPu

end SingularChartStructure

namespace CauchySlabsLevin

/-- **Instance, Minkowski space** `ℝ^{1,2}`: the reduction applies (its hypotheses are lean-causal's
static facts), with no time function supplied. -/
theorem minkowski_causalInputs_of_levin :
    let C := staticCausality (EuclideanSpace ℝ (Fin 2))
    C.GloballyHyperbolic ∧ C.Tarentin ∧ C.PushUp ∧ ∀ T, C.IsCauchySurface T →
      (∀ x, IsCompact (C.Jplus ⊤ T ∩ C.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (C.Jminus ⊤ T ∩ C.Jplus ⊤ {x}) := by
  exact CauchySlabsLevin.causalInputs_of_levin staticCausality.globallyHyperbolic
    staticCausality.tarentin staticCausality.pushUp staticCausality.causallyArcConnected
    staticCausality.mem_Zplus staticCausality.mem_Zminus CauchySlabs.staticCausality_noPastEndpoint

end CauchySlabsLevin

end GX
