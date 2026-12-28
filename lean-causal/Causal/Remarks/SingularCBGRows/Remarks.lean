import Causal.Remarks.SingularCBGRows.Over
import Causal.Remarks.SingularCBGRows.Corresponding
import Causal.Remarks.SingularCBG.Examples
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# `rem:CBG_analytique` and `rem:CBG_manquant`, assertion by assertion; a non-maximal common sub-extension

Programme target `T-loc-singular-cbg-rows` (layer 3), massive and BTZ lines included. No label of ETT is certified: the first remark gives an incomplete reason and quotes a definition of the thesis which is not stated here, the second is about what the text
does not establish.

`rem:CBG_analytique` (`ETT.tex:1903–1911`):

> In \cite{MR0250640} the Hausdorffness of the glued object follows from the local uniqueness of the solutions of the Einstein equations. Here it follows from the fact that there is no unreasonable morphism between open subsets of the model
> spaces: the structure $\left(\isom(\mass{}),\mass{},\mass{\geq0}\right)$ is analytic [thesis, Prop. 2.3.14], so two $\mass{\geq0}$-morphisms defined on a connected manifold and agreeing on a non-empty open set agree everywhere [thesis,
> Prop. 1.2.11]. We use both facts as quoted.

| assertion | here |
|---|---|
| the Hausdorffness in MR0250640 follows from local uniqueness | about another paper; not stated |
| the glued object is Hausdorff | `CommonSubExtension.t2Space_gluing`, along a **maximal** common sub-extension |
| … « follows from » rigidity | an incomplete reason, not a false conclusion: along a common sub-extension which is not maximal the glued space need not be Hausdorff, though rigidity holds (`exists_not_t2Space_gluing`), so the maximality of `pgcd` is used; and the proof uses the restart too, as the text does in `prop:Cauchy_non_max` |
| the structure is analytic | `exists_isom_of_isMorOn`: a morphism of a connected open set which meets the singular line of a model, into the same model, is the restriction of an isomorphism of the model. The definition of the thesis is about morphisms given on the regular part only, and is not stated |
| two morphisms on a connected manifold which agree on a non-empty open set agree | `eq_of_eqOn`, branched ones included |

`rem:CBG_manquant` (`ETT.tex:2343–2358`): what it says is not established is.

> (i) The inductive limit $\overline{M_0}$ is Hausdorff and carries a $\mass{\geq0}$-structure, but we have not checked that it is \emph{second countable} […] (ii) The existence of the inductive limit also requires a small skeleton of the category
> of globally hyperbolic $\mass{\geq0}$-manifolds […] Since all such manifolds have the cardinality of the continuum, this is routine, and we do not detail it.

| assertion | here |
|---|---|
| (i) `M̄₀` is Hausdorff, with an `E_{≥0}`-structure | `CauchyExtension.exists_maximal_cauchyExtension` |
| (i) « we have not checked that it is second countable » | about the text; the fact is proved, `CauchyExtension.secondCountable`, in the same theorem |
| (ii) such manifolds have the cardinality of the continuum | `mk_eq_continuum` |
| (ii) a small skeleton | `exists_small_copy`: each is isomorphic to one with its points in a fixed set, `Set ℕ` |

`exists_not_t2Space_gluing` gives also instances of the rows with `C ≠ ∅` in the sense of DEC-153: around every point of every globally hyperbolic singular flat spacetime.

## SCOPE (disclosed)

* The definition of an analytic structure of the thesis, and its Prop. 2.3.14, are not stated.
* The skeleton is given as a copy of each spacetime in the lowest universe; no category is defined, and no inductive limit is built.
* `exists_not_t2Space_gluing` is in the universe `0`, that of `Causal.Remarks.SingularCBG.Examples`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral
open scoped Cardinal

namespace SingularCBG

universe u v

/-! ### `rem:CBG_analytique` -/

/-- **Rigidity** (`ETT.tex:1908`): « two `𝕄≥0`-morphisms defined on a connected manifold and agreeing on a non-empty open set agree everywhere ». `N` is a manifold, so Hausdorff. -/
theorem eq_of_eqOn {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] [ConnectedSpace M] [T2Space N] {f g : M → N} (hf : IsAEMorphism (Flat.isom 2) (Minkowski 2) f)
    (hg : IsAEMorphism (Flat.isom 2) (Minkowski 2) g) {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) (h : EqOn f g O) : f = g := hf.eq_of_eqOn hg hO hne h

section Models

open MassAModelsInstance

/-- **The models have no other morphisms than their isomorphisms** (`ETT.tex:1906`): a morphism of a connected open set `W` of a model which meets the singular line, into the same model, is the restriction to `W` of an isomorphism of the model. -/
theorem exists_isom_of_isMorOn (o : Option {κ : ℝ // 0 < κ}) {W : Opens (MassAModel o)} (hW : IsConnected (W : Set (MassAModel o)))
    (hs : ((W : Set (MassAModel o)) ∩ Sing (Flat.isom 2) (Minkowski 2) (MassAModel o)).Nonempty) {f : MassAModel o → MassAModel o}
    (hf : IsMorOn (Flat.isom 2) (Minkowski 2) W f) :
    ∃ g : MassAModel o ≃ₜ MassAModel o, IsAEMorphism (Flat.isom 2) (Minkowski 2) g ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) g.symm ∧ EqOn f g W := by
  haveI := t2Space_massAModel o
  obtain ⟨p, hpW, hps⟩ := hs
  obtain ⟨χ, hχ, hpχ, he⟩ := hf p hpW
  obtain ⟨g, hg⟩ := SingularRestart.exists_screw_eq o hχ hpχ hps
  have hgm : IsMorOn (Flat.isom 2) (Minkowski 2) (⊤ : Opens (MassAModel o)) g.1 := fun x _ ↦ ⟨_, g.2.1, trivial, EventuallyEq.rfl⟩
  have hgae := (isMorOn_top_iff.1 hgm).1
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem (he.trans hg) (W.isOpen.mem_nhds hpW))
  exact ⟨g.1, hgae, IsAEMorphism.symm_of_homeomorph hgae, hf.eqOn (hgm.mono le_top) hW.isPreconnected hOo (fun x hx ↦ (hO hx).2) ⟨p, hpO⟩ fun x hx ↦ (hO hx).1⟩

end Models

/-! ### `rem:CBG_manquant` -/

/-- **Every singular flat spacetime has the cardinality of the continuum** (`ETT.tex:2354`). -/
theorem mk_eq_continuum {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} (h : IsMassSpacetime (Ici 0) C) :
    #M = 𝔠 := by
  haveI := h.t2; haveI := h.secondCountable; haveI := h.connected
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg⟩ := CBG.exists_injective_setNat M
    have := Cardinal.lift_mk_le_lift_mk_of_injective hg
    rwa [Cardinal.mk_set_nat, Cardinal.lift_continuum, Cardinal.lift_uzero] at this
  · obtain ⟨x⟩ : Nonempty M := inferInstance
    obtain ⟨χ, hχ, -⟩ := BranchedOpen.exists_target_chart (massCovered_Ici.1 h.covered) ((eq_atlasCausality_iff h.covered).1 h.causality_eq) x
    have h1 : 𝔠 ≤ #χ.target := continuum_le_cardinal_of_isOpen ℝ χ.open_target ⟨χ x, χ.map_source hχ⟩
    have h2 : Injective fun y : χ.target ↦ χ.symm y := fun a b hab ↦ Subtype.ext (χ.symm.injOn a.2 b.2 hab)
    have h3 := Cardinal.lift_mk_le_lift_mk_of_injective h2
    have h4 := (Cardinal.lift_le.{u}.2 h1).trans h3
    rwa [Cardinal.lift_continuum, Cardinal.lift_uzero] at h4

/-- **A small skeleton** (`ETT.tex:2350`): every globally hyperbolic singular flat spacetime, in any universe, is isomorphic to one in the lowest universe. -/
theorem exists_small_copy {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} (h : IsMassSpacetime (Ici 0) C)
    (hG : C.GloballyHyperbolic) : ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (e : M ≃ₜ N),
      IsMassSpacetime (Ici 0) D ∧ D.GloballyHyperbolic ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) e ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) e.symm := by
  obtain ⟨E, e, h1, h2⟩ := CauchyExtension.exists_copy.{u, u, 0} (CauchyExtension.self h hG) h
  exact ⟨E.carrier, inferInstance, inferInstance, E.causality, e, E.isMassSpacetime h, E.isCauchy.2, h1.1, h2.1⟩

/-! ### A common sub-extension which is not maximal -/

/-- **Hausdorffness is not a consequence of rigidity alone**: the common sub-extension has to be maximal. `N` a globally hyperbolic singular flat spacetime, `W` a proper open set around a given point, which has `N` as a Cauchy extension. `W` is a common sub-extension of `N` and `N`; the space glued along it is not
Hausdorff, there are corresponding points with distinct images (`C ≠ ∅` in the sense of DEC-153), and it is not maximal. -/
theorem exists_not_t2Space_gluing {N : Type} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {C : Causality N} (h : IsMassSpacetime (Ici 0) C)
    (hG : C.GloballyHyperbolic) (x : N) : ∃ (W : Opens N) (_ : x ∈ W) (_ : IsMassSpacetime (Ici 0) (GluedCausality.onOpen C W))
      (E : CauchyExtension.{0, 0} (GluedCausality.onOpen C W)) (X : CommonSubExtension E E), E.carrier = N ∧ X.ext.carrier = W ∧
        (Gluing.Cdist X.j₁ X.j₂).Nonempty ∧ ¬ T2Space (Gluing X.j₁ X.j₂) ∧ ¬ X.IsMaximal ∧ (GluedCausality.onOpen C W).GloballyHyperbolic := by
  haveI := h.t2; haveI := h.connected
  obtain ⟨W, hx, hWne, hW, he⟩ := exists_not_surjective h hG x
  let E : CauchyExtension.{0, 0} (GluedCausality.onOpen C W) :=
    { carrier := N, covered := h.covered, causality := C, causality_eq := h.causality_eq, emb := Subtype.val, isCauchy := he }
  let X : CommonSubExtension E E :=
    { ext := CauchyExtension.self hW he.1, j₁ := Subtype.val, j₂ := Subtype.val, isCauchy₁ := he, isCauchy₂ := he, comm₁ := rfl, comm₂ := rfl }
  -- a frontier point
  have hfr : (frontier (range X.j₁)).Nonempty := by
    have hr : range X.j₁ = (W : Set N) := Subtype.range_coe
    rw [hr]
    refine nonempty_frontier_iff.2 ⟨⟨x, hx⟩, fun hu ↦ hWne (SetLike.coe_injective ?_)⟩
    rw [hu]; rfl
  obtain ⟨p, hp⟩ := hfr
  have hC : (p, p) ∈ Gluing.C X.j₁ X.j₂ := by
    rw [Gluing.C_eq_closure X.isOpenEmbedding₁ X.isOpenEmbedding₂]
    have h1 : MapsTo (fun y : N ↦ (y, y)) (range X.j₁) (Gluing.graph X.j₁ X.j₂) := by rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩
    exact h1.closure (by fun_prop) (frontier_subset_closure hp)
  have hCd : (p, p) ∈ Gluing.Cdist X.j₁ X.j₂ := (X.mem_Cdist_iff hW).2 ⟨hp, hC⟩
  refine ⟨W, hx, hW, E, X, rfl, rfl, ⟨_, hCd⟩, fun ht ↦ ?_, X.cauchy_non_max hW hCd, he.1⟩
  exact ((Gluing.t2Space_iff_Cdist_eq_empty X.isOpenEmbedding₁ X.isOpenEmbedding₂).1 ht ▸ hCd : (p, p) ∈ (∅ : Set (E.carrier × E.carrier)))

end SingularCBG

end Causal
