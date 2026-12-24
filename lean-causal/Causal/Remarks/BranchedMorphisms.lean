import Causal.Remarks.BranchedMorphisms.Counterexample
import Causal.Remarks.BranchedMorphisms.Manifolds

/-!
# Branched `(G,X)`-morphisms and topological spacetimes: `rem:hypotheses_proposition_prop_gx`

`rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`, **not marked**: true for the paper's spacetimes, the
`E_{≥0}`-manifolds, and false for the general hypotheses it is stated under. Target `T-loc-branched-morphisms`.

> Under the hypotheses of Proposition \ref{prop:GX_sing_espace_temps_topo}, every branched
> $(G,X)$-morphism is a morphism of topological spacetimes.

## What is proved

* **`remark_dichotomy`**. The remark, for the singular structure `(Isom(E^{1,2}), E^{1,2}, E_{≥0})` and a choice
  `DY` of causalities of the models (`RemarkFor DY`, `RemarkOpenFor DY`):
  1. holds for the causalities of the paper: every a.e. `(G,X)`-morphism between `E_{≥0}`-manifolds, branch
     points included, is a weak morphism, and a strong one when it is open (`remark_massA`,
     `remarkOpen_massA`); it is always open, so always a strong one (`Causal.Remarks.BranchedOpen`);
  2. fails for some `DY` satisfying (a), (b) and (b′) (`not_remark_general`): the curves that avoid the
     singular locus. The witness is `E^{1,2} → E_{2π/n}`, `(t, r, θ) ↦ (t, r, θ mod 2π/n)`, `n ≥ 2`. These
     causalities are not the paper's: the proposition admits them, since (b) prescribes the causality of
     `X_α` on its regular part only.
* `strongMorphism_coverN`: the same covering, with the causalities of the paper, is a strong morphism:
  an instance of 1 with branch points (`coverN_facts`: not a local homeomorphism).

## Hypothesis checklist

| paper | here |
|---|---|
| "the hypotheses of Proposition …": (a), (b) | ✓ carried: `offSing_hypotheses`, `X = E^{1,2}` Baire included |
| (b′), part of "analytic singular structure" (DEC-173) | ✓ carried, as `hiso` of `existsUnique_causality_singularGX_dec25` |
| a causality is a sheaf, with gluing (DEC-167, DEC-308) | ✓ carried: a field of `Causality`; the modified causalities glue (`Causality.relativeTo`) |
| `(G,X,X_A)`-manifolds (DEC-25) | ✓ `SingularGXStructure`, `SFALocal.MassACovered`, `IsAtlasCausalityDEC25` |
| "branched `(G,X)`-morphism" | ⚠ read: a.e. `(G,X)`-morphism (`IsAEMorphism`, DEC-25), not defined in the paper; the counterexample is moreover open and surjective, `n`-to-one off the line by its formula |
| "morphism of topological spacetimes" | ⚠ read: weak for every map, strong for open maps (a strong morphism is open by definition); the counterexample fails both |
| second countable, Hausdorff (`def:category_topological_spacetimes`) | ⚠ weakened: not used in 1; both manifolds of the witness in 2 have it (`offSing_hypotheses`) |

## SCOPE (disclosed)

* 1 is proved for the family `E_κ`, `κ ≥ 0`, of the paper only: the argument uses a function read by the
  regular charts and invariant by the holonomy (`Gauge`), and that the singular line is a limit of causal
  lines of the regular part. No general condition on the models replacing (b′) is claimed necessary.
* The hypothesis « open » of 1 adds nothing: every a.e. morphism between `E_{≥0}`-manifolds is open. It is proved
  downstream (`Causal.BranchedOpen.isOpenMap_of_isAEMorphism`, `remarkStrong_massA`), from `remark_massA`.
* In 2 each modified causality is a `Causality`, causally arc-connected, equal to the natural one on the
  regular part. It is not tarentin: a singular point `x` has `J⁺(x) = J⁻(x) = {x}` (not formalized). The
  proposition does not ask its models to be tarentin; the paper's are.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set

namespace BranchedMorphisms

open MassAModelsInstance

attribute [local instance] EAlphaGX.singularGXFamily EAlphaGX.singularGX

/-- **An instance with branch points**: the covering `E^{1,2} → E_{2π/n}`, `n ≥ 2`, is a strong morphism for
the usual causalities. -/
theorem strongMorphism_coverN (n : ℕ) (hn : 2 ≤ n) :
    StrongMorphism (massAModelCausality (some twoPi)) (massAModelCausality (some (nth n hn)))
      (coverN n hn) :=
  remarkOpen_massA.{0, 0} (Massive twoPi.1) (Massive (nth n hn).1) (massACovered_model (some twoPi))
    (massACovered_model (some (nth n hn))) _ _
    (EModelsBPrime.isAtlasCausalityDEC25_model (some twoPi))
    (EModelsBPrime.isAtlasCausalityDEC25_model (some (nth n hn))) _ (coverN_facts n hn).1 (coverN_facts n hn).2.1

/-- **`rem:hypotheses_proposition_prop_gx`, both halves**: it holds for the causalities of the paper, and it
fails for others satisfying every hypothesis of `prop:GX_sing_espace_temps_topo`. -/
theorem remark_dichotomy :
    (RemarkFor.{0, 0} massAModelCausality ∧ RemarkOpenFor.{0, 0} massAModelCausality) ∧
    ∃ DY : ∀ o, Causality (MassAModel o),
      ((minkowski 2).CausallyArcConnected ∧ BaireSpace (Minkowski 2) ∧
        ∀ g : Flat.isom 2, StrongMorphism (minkowski 2) (minkowski 2) fun p => g • p) ∧
      (∀ o, (DY o).CausallyArcConnected) ∧
      (∀ o, ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o),
        ChartIso (DY o) (minkowski 2) r) ∧
      (∀ o o' (ψ : OpenPartialHomeomorph (MassAModel o) (MassAModel o')),
        IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ChartIso (DY o) (DY o') ψ) ∧
      ¬ RemarkFor.{0, 0} DY ∧ ¬ RemarkOpenFor.{0, 0} DY :=
  ⟨⟨remark_massA, remarkOpen_massA⟩, not_remark_general⟩

end BranchedMorphisms

end Causal
