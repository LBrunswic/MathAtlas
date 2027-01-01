import Causal.CBG.Geometry
import Causal.CBG.SingularPast

/-!
# `KGeometry`: a geometry with the second relation, the sets `K^±` and the singular loci

Layer 1: no model. No paper label is certified. `Causal.CBG.Geometry` asks of the causalities conditions on `≤` only, and the theorem of
the maximal Cauchy extension (`Causal.CBG.cbg`) is proved over it. Some statements of the paper speak of `≪`, of the sets `K^±(p)` and of
the singular loci `sing_α`: `lem:corresponding_K` (`ETT.tex:2100`), `cor:model_corresponding` (`ETT.tex:2158`), the measures of
`theo:geroch_sing`, and Sbierski's Lemma 3.11 (arXiv 1309.7591). They are stated over `KGeometry`, which extends `Geometry`. The local
models (`Causal.CBG.FromModel`) give a `KGeometry`.

## What is proved

* `KGeometry`: the fields `sing`, `isMor_sing`, `pushUp`, `stronglyTarentinFuture`, `stronglyTarentinPast`, `chronalPastEmpty`, `kPast`,
  `kPastDense`, which `Geometry` had until 2027-01-01.
* **`Causality.futureOpen_of_kPast`, `Causality.pastOpen_of_pushUp`**: these fields give the fields `futureOpen` and `pastOpen` of `Geometry`.
  They are the default values in `KGeometry`, so a model does not prove them. The conditions of `Geometry` are weaker than the former
  ones: `Causal.CBG.EventsGeometry` has geometries without `≪`.
* `KGeometry.K_dense`, `KGeometry.K_monotone` (`prop:K_densite_sing`, `prop:K_monotone`), also under their former names
  `Geometry.K_dense`, `Geometry.K_monotone`.
* A `KGeometry` is used as a `Geometry` by a coercion, `KGeometry.toGeometry`.

## SCOPE (disclosed)

* The added fields are not independent (`Causal.CBG.SingularPast`): `tarentin` and `kPastDense` follow from each other and from the
  remaining ones (`Causality.tarentin_of_KPastDenseOn`, `KPastDenseOn.of_tarentin`).
* From conditions on `I^±(x)` alone: `KGeometry.ofGeometry` (`Causal.CBG.ShortGeometry`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] [FirstCountableTopology M] {C : Causality M} {S : Set M}

/-- **The futures of the open sets are open**, from the properties of `K⁻` with the singular set `S`. -/
theorem futureOpen_of_kPast (hc : C.IsCausal) (hP : C.PushUp) (hZ : C.StronglyTarentinPastOff S) (hI : C.ChronalPastEmptyOn S)
    (hK : C.KPastOn S) (hD : C.KPastDenseOn S) : C.FutureOpen :=
  futureOpen_of_Kminus (hD.Jminus_subset_closure_Kminus hP hZ hK) fun _ _ h => hD.Kminus_subset_of_le hc hP hZ hI hK h

/-- **The pasts of the open sets are open**, from push-up and `Z⁺ = M`. -/
theorem pastOpen_of_pushUp (hP : C.PushUp) (hZ : C.StronglyTarentinFuture) : C.PastOpen :=
  pastOpen_of_Kplus (hZ.Jplus_subset_closure_Kplus hP) fun _ _ h => hZ.Kplus_subset_of_le hP h

end Causality

namespace CBG

/-- **A geometry with the facts on `≪`, on `K^±` and on the singular loci.** The fields `futureOpen` and `pastOpen` of `Geometry` have
default values here. -/
structure KGeometry extends Geometry.{u} where
  /-- The singular loci `sing_α`. §3.4 (`lem:corresponding_K`, BTZ points). -/
  sing : ∀ {M : Type u} [TopologicalSpace M], Str M → ℝ → Set M
  /-- Morphisms preserve the type of a point (`cor:model_corresponding`). §3.4. -/
  isMor_sing : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f : M → N}, IsMor s t W f → ∀ {x : M}, x ∈ W → ∀ {α : ℝ},
    0 ≤ α → (x ∈ sing s α ↔ f x ∈ sing t α)
  /-- **A2, push-up** (`cor:pushup_sing`). §3.4 (the `K^±`-calculus). -/
  pushUp : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).PushUp
  /-- **A2**, `Z⁺ = M` (`rem:btz_pas_tarentin`). §3.4 (`K⁺ = I⁺`; Lemma 3.11). -/
  stronglyTarentinFuture : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).StronglyTarentinFuture
  /-- **A2**, `Z⁻ ⊇ M ∖ sing₀` (`rem:btz_pas_tarentin`). §3.4 (`K⁻ = I⁻` off `sing₀`). -/
  stronglyTarentinPast : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).StronglyTarentinPastOff (sing s 0)
  /-- **A2**, `I⁻(p) = ∅` on `sing₀` (`defi:causal_E0`). §3.4 (`lem:corresponding_K`). -/
  chronalPastEmpty : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).ChronalPastEmptyOn (sing s 0)
  /-- **A2**, `K⁻(p) = J⁻(p) ∖ {p}` on `sing₀` (`prop:K_calcul` (c)). §3.4. -/
  kPast : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).KPastOn (sing s 0)
  /-- **A2**, `sing₀ ∩ J⁻(x) ⊆ closure K⁻(x)` (`prop:K_densite_sing`). §3.4, §3.5. -/
  kPastDense : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).KPastDenseOn (sing s 0)
  futureOpen := fun s hG => Causality.futureOpen_of_kPast hG.1 (pushUp s hG) (stronglyTarentinPast s hG) (chronalPastEmpty s hG)
    (kPast s hG) (kPastDense s hG)
  pastOpen := fun s hG => Causality.pastOpen_of_pushUp (pushUp s hG) (stronglyTarentinFuture s hG)

/-- A `KGeometry` is used as a `Geometry`. -/
instance : Coe KGeometry.{u} Geometry.{u} := ⟨KGeometry.toGeometry⟩

namespace KGeometry

variable (𝔊 : KGeometry.{u}) {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]

/-- **`K^±(x)` is dense in `J^±(x)`** (`prop:K_densite_sing`) on an admissible globally hyperbolic spacetime, from the fields on `≪` and
`K⁻` (`Causal.CBG.SingularPast`). -/
theorem K_dense (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic) (x : M) :
    (𝔊.causality s).Jplus ⊤ {x} ⊆ closure ((𝔊.causality s).Kplus ⊤ {x}) ∧
      (𝔊.causality s).Jminus ⊤ {x} ⊆ closure ((𝔊.causality s).Kminus ⊤ {x}) :=
  ⟨(𝔊.stronglyTarentinFuture s hG).Jplus_subset_closure_Kplus (𝔊.pushUp s hG) x,
    (𝔊.kPastDense s hG).Jminus_subset_closure_Kminus (𝔊.pushUp s hG)
      (𝔊.stronglyTarentinPast s hG) (𝔊.kPast s hG) x⟩

/-- **`K^±` is monotone** (`prop:K_monotone`) on an admissible globally hyperbolic spacetime, from the fields on `≪` and `K⁻`
(`Causal.CBG.SingularPast`). -/
theorem K_monotone (s : 𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic) {p q : M}
    (hqp : (𝔊.causality s).le ⊤ q p) :
    (𝔊.causality s).Kminus ⊤ {q} ⊆ (𝔊.causality s).Kminus ⊤ {p} ∧
      (𝔊.causality s).Kplus ⊤ {p} ⊆ (𝔊.causality s).Kplus ⊤ {q} :=
  ⟨(𝔊.kPastDense s hG).Kminus_subset_of_le hG.1 (𝔊.pushUp s hG) (𝔊.stronglyTarentinPast s hG)
      (𝔊.chronalPastEmpty s hG) (𝔊.kPast s hG) hqp,
    (𝔊.stronglyTarentinFuture s hG).Kplus_subset_of_le (𝔊.pushUp s hG) hqp⟩

end KGeometry

/-- The former name of `KGeometry.K_dense`. -/
alias Geometry.K_dense := KGeometry.K_dense

/-- The former name of `KGeometry.K_monotone`. -/
alias Geometry.K_monotone := KGeometry.K_monotone

end CBG

end Causal
