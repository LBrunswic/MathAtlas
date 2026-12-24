import Causal.Port.SFALocal

/-!
# `rem:hypotheses_proposition_prop_gx` as a statement about the causalities of the models

`rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`, not marked: a definition only.

> Under the hypotheses of Proposition \ref{prop:GX_sing_espace_temps_topo}, every branched
> $(G,X)$-morphism is a morphism of topological spacetimes.

`RemarkFor DY` is the remark for the paper's singular structure `(Isom(E^{1,2}), E^{1,2}, E_{≥0})` and
a choice `DY` of causalities of the models `E_κ`, `κ ≥ 0`: for all `(G,X,X_A)`-manifolds `M`, `N` with
the causalities of the proposition, every a.e. `(G,X)`-morphism `M → N` (DEC-25) is a weak morphism.
`RemarkOpenFor DY` asks a strong morphism, of the open a.e. morphisms (strong morphisms are open by
definition). The remark's hypotheses on `DY` are (a), (b) of the proposition and (b′) (DEC-173).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace BranchedMorphisms

universe u v

/-- The remark for the models `E_κ`, `κ ≥ 0`, with the causalities `DY`, weak morphisms. -/
def RemarkFor (DY : ∀ o, Causality (MassAModel o)) : Prop :=
  ∀ (M : Type u) (N : Type v) [TopologicalSpace M] [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N],
    SFALocal.MassACovered M → SFALocal.MassACovered N → ∀ (C : Causality M) (C' : Causality N),
    IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) DY →
    IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) DY →
    ∀ f : M → N, IsAEMorphism (Flat.isom 2) (Minkowski 2) f → WeakMorphism C C' f

/-- The remark for open a.e. morphisms, strong morphisms. -/
def RemarkOpenFor (DY : ∀ o, Causality (MassAModel o)) : Prop :=
  ∀ (M : Type u) (N : Type v) [TopologicalSpace M] [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N],
    SFALocal.MassACovered M → SFALocal.MassACovered N → ∀ (C : Causality M) (C' : Causality N),
    IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) DY →
    IsAtlasCausalityDEC25 (Flat.isom 2) C' (minkowski 2) DY →
    ∀ f : M → N, IsAEMorphism (Flat.isom 2) (Minkowski 2) f → IsOpenMap f → StrongMorphism C C' f

end BranchedMorphisms

end Causal
