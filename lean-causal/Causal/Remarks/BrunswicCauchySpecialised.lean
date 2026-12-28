import Causal.Port.SFAManifolds
import Causal.Remarks.SingularRowsLocal
import Causal.StrongCausality
import Causal.Port.E0Strong

/-!
# `prop:FZenon_injectif` on `E_{≥0}`-manifolds is Proposition 1.10 of *Cauchy-compact flat spacetimes with extreme BTZ*

**`rem:manifolds_specialises_brunswic_cauchy`** — `ETT.tex:898`, quoted whole:

> For $\mass{\geq0}$-manifolds this specialises to \cite[Prop.~1.10]{brunswic2021cauchy}, which states the
> injectivity of $x\mapsto I^+(x)$ on all of $M$ and of $x\mapsto I^-(x)$ on $M\setminus \sing_0(M)$ --- the two
> domains being exactly $Z^+(M)$ and $Z^-(M)$ in the present language.

« This » is `prop:FZenon_injectif` (`ETT.tex:894`): on a strongly causal spacetime `x ↦ I^±(x)` is injective on
`Z^±(M)`. The proposition cited, `btzprop:FZenon_injectif` (`papers/btz/legacy/labeled/BTZ_1.tex:576`):

> Let $M$ be a $\mass{\geq0}$-manifold. If $M$ is strongly causal, then the maps $M\rightarrow\mathcal{P}(M)$,
> $x\mapsto I^+(x)$ and $M\setminus\sing_0(M)\rightarrow\mathcal{P}(M)$, $x\mapsto I^-(x)$ are injective.

DEC-171 (OQ-30) anchors the remark at `Causal.Causality.SingularFlatAxioms.FZenon_injectif`, which takes the
model facts as a hypothesis. Here they are discharged.

* **`manifolds_specialises_brunswic_cauchy`**: at every strongly causal Hausdorff `E_{≥0}`-manifold with its natural
  causality, `Z⁺(M) = M`, `Z⁻(M) = M ∖ sing₀(M)`, and the two maps of Prop. 1.10 are injective, by
  `prop:FZenon_injectif` (`Causality.Iplus_injOn_Zplus`, `Causality.Iminus_injOn_Zminus`).
* `singularFlatAxioms_FZenon_injectif`: the anchor of DEC-171 applied to the same manifold, second countable.
* `nonvacuous_e0`: `E₀` satisfies the hypotheses, its `sing₀` is not empty, and `x ↦ I⁻(x)` is not injective on all of
  `E₀`: the second domain cannot be `M`.

## Hypothesis checklist

| paper | here |
|---|---|
| "`E_{≥0}`-manifolds" | ✓ as ruled: `SingularGXStructure (Flat.isom 2) (Minkowski 2) M` covered by the models (DEC-25, DEC-150, DEC-152), its natural causality (DEC-167) |
| Hausdorff, second countable (`ETT.tex:254`) | ✓ Hausdorff carried, the proof of Prop. 1.10 uses it; ⚠ weakened: second countability not used |
| "If `M` is strongly causal" (Prop. 1.10, `prop:FZenon_injectif`) | ✓ carried, by causally convex neighbourhoods (DEC-7), the formulation Prop. 1.10 says it uses |
| `sing₀(M)` | ✓ `SFALocal.sing M 0`, the BTZ points (DEC-151) |
| "injective on all of `M`", "on `M ∖ sing₀(M)`" | ✓ `Function.Injective`, for the maps on `M` and on the subtype |
| "the two domains being exactly `Z⁺(M)` and `Z⁻(M)`" | ✓ the first two clauses; strong causality is not used for them (`SingularRowsLocal.Zplus_eq`, `Zminus_eq`) |

## SCOPE (disclosed)

* That the statement cited is Prop. 1.10 is read in the source, in `papers/btz` of this hub: it is the tenth numbered
  statement of its first section, in the environments that share one counter. No declaration certifies a citation.
* `C` is any causality isomorphic to the models in the charts and absolutely minimal (`IsAtlasCausalityDEC25`): the one
  that the paper calls the causality of the manifold.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Function

universe u

namespace BrunswicCauchySpecialised

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- `rem:manifolds_specialises_brunswic_cauchy`: at a strongly causal Hausdorff `E_{≥0}`-manifold with its natural
causality, `Z⁺(M) = M`, `Z⁻(M) = M ∖ sing₀(M)`, `x ↦ I⁺(x)` is injective on `M` and `x ↦ I⁻(x)` on `M ∖ sing₀(M)`. -/
theorem manifolds_specialises_brunswic_cauchy [T2Space M] (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hSC : C.StronglyCausal) :
    C.Zplus = univ ∧ C.Zminus = (SFALocal.sing M 0)ᶜ ∧
      Injective (fun x : M => C.Iplus ⊤ {x}) ∧
      Injective (fun x : ((SFALocal.sing M 0)ᶜ : Set M) => C.Iminus ⊤ {(x : M)}) := by
  obtain ⟨hmin, hC'⟩ := SFALocal.of_isAtlasCausalityDEC25 hcov hC
  have hp := SingularRowsLocal.Zplus_eq hC'
  have hm := SingularRowsLocal.Zminus_eq hmin hC'
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [← injOn_univ, ← hp]
    exact Causality.Iplus_injOn_Zplus hSC
  · have h : InjOn (fun x => C.Iminus ⊤ {x}) (SFALocal.sing M 0)ᶜ := hm ▸ Causality.Iminus_injOn_Zminus hSC
    exact h.injective

/-- DEC-171's anchor, `Causality.SingularFlatAxioms.FZenon_injectif`, at every strongly causal, Hausdorff, second
countable `E_{≥0}`-manifold with its natural causality: its hypothesis is a theorem there. -/
theorem singularFlatAxioms_FZenon_injectif [T2Space M] [SecondCountableTopology M]
    (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hSC : C.StronglyCausal) :
    C.Zplus = univ ∧ C.Zminus = (SFALocal.sing M 0)ᶜ ∧ InjOn (fun x => C.Iplus ⊤ {x}) univ ∧
      InjOn (fun x => C.Iminus ⊤ {x}) (SFALocal.sing M 0)ᶜ :=
  (SFAManifolds.singularFlatAxioms_of_isAtlasCausalityDEC25 hcov hC).FZenon_injectif hSC

section Witness

attribute [local instance] E0GX.singularGX

/-- **`E₀`**: the hypotheses hold, `sing₀` is not empty, and `x ↦ I⁻(x)` is not injective on all of `E₀`, so
`M ∖ sing₀(M)` is not to be replaced by `M` in the second half. -/
theorem nonvacuous_e0 :
    SFALocal.MassACovered E0 ∧
      IsAtlasCausalityDEC25 (Flat.isom 2) E0.causality (minkowski 2) massAModelCausality ∧
      E0.causality.StronglyCausal ∧ (SFALocal.sing E0 0).Nonempty ∧
      Injective (fun x : E0 => E0.causality.Iplus ⊤ {x}) ∧
      Injective (fun x : ((SFALocal.sing E0 0)ᶜ : Set E0) => E0.causality.Iminus ⊤ {(x : E0)}) ∧
      ¬ Injective (fun x : E0 => E0.causality.Iminus ⊤ {x}) := by
  obtain ⟨hcov, hC, hne, -⟩ := SingularRowsLocal.nonvacuous_e0_natural
  obtain ⟨-, -, h1, h2⟩ := manifolds_specialises_brunswic_cauchy hcov hC E0.stronglyCausal
  exact ⟨hcov, hC, E0.stronglyCausal, hne, h1, h2, fun h => E0.not_pastDistinguishing fun _ _ hxy => h hxy⟩

end Witness

end BrunswicCauchySpecialised

end Causal
