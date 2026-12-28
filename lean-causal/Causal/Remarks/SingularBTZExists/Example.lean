import Causal.Remarks.SingularBTZExists
import Causal.Remarks.SingularTwoLines
import Causal.Remarks.SingularBTZMaximal.Example

/-!
# Maximal BTZ-extensions that are not onto

Programme target `T-loc-singular-btz-extension-exists` (layer 3). No label is marked.

* `exists_not_surjective_btz`: a connected, globally hyperbolic singular flat spacetime `N` with a BTZ point is a BTZ-extension, not onto, of
  the open set of its points that are not BTZ, which is one too.
* **`two_lines_not_surjective`**: with a massive line and BTZ lines: the spacetime `Dbl` of `Causal.Remarks.SingularTwoLines` without its BTZ lines has
  a massive line, and its maximal BTZ-extension is larger.
* `exM₁_maximal`: in the example of `BTZ_HAL_1.tex:1434`, each BTZ-maximal BTZ-extension of `M₁ = Reg(E₀) ∖ J⁺(p)` is isomorphic over `M₁` to
  `M₂ = E₀ ∖ J⁺(p)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral
open scoped Real

namespace SingularCBG

universe u v

section Remove

variable {N : Type u} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N}

/-- The points that are not BTZ points. -/
noncomputable def offBTZ (hN : IsMassSpacetime (Ici 0) D) : Opens N :=
  ⟨(SFALocal.sing N 0)ᶜ, (SFALocal.isClosed_sing (massCovered_Ici.1 hN.covered) 0 le_rfl).isOpen_compl⟩

theorem connectedSpace_offBTZ (hN : IsMassSpacetime (Ici 0) D) : ConnectedSpace (offBTZ hN) := by
  haveI := hN.connected
  have hR := isPortly_reg (Flat.isom 2) (Minkowski 2) N
  have h1 : IsPreconnected (Reg (Flat.isom 2) (Minkowski 2) N) := by
    have := hR.isPreconnected_inter isOpen_univ isPreconnected_univ
    rwa [univ_inter] at this
  have h2 : Reg (Flat.isom 2) (Minkowski 2) N ⊆ (offBTZ hN : Set N) := fun x hx h ↦ SFALocal.sing_subset 0 h hx
  obtain ⟨x, hx⟩ := hR.dense.nonempty
  exact isConnected_iff_connectedSpace.1 ⟨⟨x, h2 hx⟩, h1.subset_closure h2 fun x _ ↦ hR.dense x⟩

theorem convex_offBTZ (hN : IsMassSpacetime (Ici 0) D) : D.CausallyConvexIn (offBTZ hN : Set N) ⊤ :=
  ⟨fun _ _ ↦ trivial, fun a ha _ _ z hz hzs ↦ ha (by
    rw [← noPast_eq hN] at hzs ⊢
    exact Causality.mem_noPast_of_le hN.singularFlatSpacetime.pushUp (Causality.mem_diamond.1 hz).1 hzs)⟩

theorem globallyHyperbolic_offBTZ (hN : IsMassSpacetime (Ici 0) D) (hG : D.GloballyHyperbolic) :
    (GluedCausality.onOpen D (offBTZ hN)).GloballyHyperbolic :=
  Causality.globallyHyperbolic_toSubtype
    (Causality.GloballyHyperbolicOn.of_causallyConvexIn hN.singularFlatSpacetime.causallyArcConnected hG (convex_offBTZ hN))

/-- **A spacetime with a BTZ point is a BTZ-extension, not onto, of the rest**, whose universal BTZ-extension is then not onto. -/
theorem exists_not_surjective_btz (hN : IsMassSpacetime (Ici 0) D) (hG : D.GloballyHyperbolic) (hs : (SFALocal.sing N 0).Nonempty) :
    IsMassSpacetime (Ici 0) (GluedCausality.onOpen D (offBTZ hN)) ∧ (GluedCausality.onOpen D (offBTZ hN)).GloballyHyperbolic ∧
      ∃ X : BTZExtension.{u, u} (GluedCausality.onOpen D (offBTZ hN)), IsBTZMaximalIn.{u, v} (Ici 0) X.causality ∧ ¬ Surjective X.emb := by
  haveI := connectedSpace_offBTZ hN
  haveI := hN.t2; haveI := hN.secondCountable
  have h₀ := hN.onOpen (offBTZ hN)
  have hG₀ := globallyHyperbolic_offBTZ hN hG
  refine ⟨h₀, hG₀, ?_⟩
  obtain ⟨X, -, hmax, huniv, -⟩ := exists_maximal_btzExtension.{u, u, u, v, u} h₀ hG₀
  refine ⟨X, hmax, fun hsurj ↦ ?_⟩
  let E : BTZExtension.{u, u} (GluedCausality.onOpen D (offBTZ hN)) :=
    { carrier := N, covered := hN.covered, causality := D, causality_eq := hN.causality_eq, emb := Subtype.val
      isBTZ := ⟨hG₀, hG, isAEMorphism_opensSingular_val _, Subtype.val_injective, fun y hy ↦ by
        by_contra h; exact hy ⟨⟨y, h⟩, rfl⟩⟩ }
  obtain ⟨f, hf, hf', -⟩ := huniv E
  obtain ⟨z, hz⟩ := hs
  obtain ⟨m, hm⟩ := hsurj (f z)
  have h1 : E.emb m = z := hf'.injective ((congrFun hf.2 m).trans hm)
  have h2 : (m : N) = z := h1
  exact m.2 (by rw [h2]; exact hz)

end Remove

/-- **With a massive line**: `Dbl` without its BTZ lines has a massive line, and its maximal BTZ-extension is not onto. -/
theorem two_lines_not_surjective : (SFALocal.sing (offBTZ TwoLines.Dbl.isMassSpacetime) (4 * π)).Nonempty ∧
    ∃ X : BTZExtension.{0, 0} (GluedCausality.onOpen TwoLines.Dbl.causality (offBTZ TwoLines.Dbl.isMassSpacetime)),
      IsBTZMaximalIn.{0, v} (Ici 0) X.causality ∧ ¬ Surjective X.emb := by
  have hN := TwoLines.Dbl.isMassSpacetime
  obtain ⟨h1, -, h2⟩ := exists_not_surjective_btz.{0, v} hN TwoLines.Dbl.globallyHyperbolic ⟨_, TwoLines.btz_mem⟩
  refine ⟨?_, h2⟩
  have hb : TwoLines.Dbl.bp ∈ offBTZ hN := fun h ↦
    disjoint_left.1 (SFALocal.disjoint_sing (α := 0) (β := 4 * π) (by linarith [Real.pi_pos] : (0 : ℝ) < 4 * π).ne) h TwoLines.bp_mem
  exact ⟨⟨_, hb⟩, (val_mem_sing_iff hN h1 ⟨_, hb⟩ (4 * π)).2 TwoLines.bp_mem⟩

attribute [local instance] E0GX.singularGX

/-- In the example of `BTZ_HAL_1.tex:1434`, the maximal BTZ-extension of `M₁` is `M₂`. -/
theorem exM₁_maximal (E : BTZExtension.{0, 0} SingularBTZExample.exE₁.causality) (hE : IsBTZMaximalIn.{0, v} (Ici 0) E.causality) :
    ∃ e : E.carrier ≃ₜ SingularBTZExample.exE₂.carrier, E.IsHom SingularBTZExample.exE₂ e := by
  obtain ⟨h0, -, -, -⟩ := SingularBTZExample.e0_example.{0}
  have h₁ := SingularBTZExample.exE₁.isMassSpacetime h0
  obtain ⟨X, -, -, -, h⟩ := exists_maximal_btzExtension.{0, 0, 0, 0, v} h₁ SingularBTZExample.exE₁.isCauchy.2
  obtain ⟨a, ⟨ha, -⟩, -⟩ := h E hE
  obtain ⟨b, ⟨-, hb⟩, -⟩ := h SingularBTZExample.exE₂ SingularBTZExample.isBTZMaximal_exM₂
  exact ⟨a.trans b.symm, hb.comp ha⟩

end SingularCBG

end Causal
