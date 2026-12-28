import Causal.Remarks.SingularComponents
import Causal.Remarks.SingularBTZMaximal.Example

/-!
# A spacetime that is not connected, nor BTZ-maximal

Programme target `T-loc-singular-btz-components` (layer 3). No label is marked.

`exists_not_connected`: two copies of `M₁ = Reg(E₀) ∖ J⁺(p)`, the example of `BTZ_HAL_1.tex:1434`. The sum is globally hyperbolic, not connected, and
has a BTZ-extension that is not onto, two copies of `M₂ = E₀ ∖ J⁺(p)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG SingularBTZExample

namespace SingularComponents

attribute [local instance] E0GX.singularGX

theorem exists_not_connected : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M) (C : Causality M),
    IsMassManifold C ∧ C.GloballyHyperbolic ∧ ¬ ConnectedSpace M ∧ ¬ IsBTZMax.{0, 0} C := by
  obtain ⟨g, C, hP⟩ := exists_sum (J := Bool) (X := fun _ ↦ exM₁) fun _ ↦ space exM₁
  letI := g
  have hE : IsMassBTZEmbedding (GluedCausality.onOpen E0.causality exM₁) (GluedCausality.onOpen E0.causality exM₂)
      (fun x : exM₁ ↦ (⟨x, exM₁_le x.2⟩ : exM₂)) := exE₂.isBTZ
  obtain ⟨N, _, _, D, e', φ, hQ, hφ⟩ := exists_sum_map hP (Y := fun _ ↦ exM₂) (fun _ ↦ space exM₂) (f := fun _ x ↦ ⟨x, exM₁_le x.2⟩)
    fun _ ↦ ⟨hE.3, hE.4⟩
  refine ⟨_, inferInstance, g, C, hP.manifold, hP.globallyHyperbolic_iff.2 fun _ ↦ gh' convex_exM₁, fun hc ↦ ?_, fun hm ↦ ?_⟩
  · have x : exM₁ := ⟨_, exM₀_le mem_exM₀⟩
    have h1 := (isClopen_iff.1 (⟨hP.isClosed_im true, (hP.im true).isOpen⟩ : IsClopen (hP.im true : Set (Σ _ : Bool, exM₁)))).resolve_left
      (Nonempty.ne_empty ⟨⟨true, x⟩, x, rfl⟩)
    obtain ⟨y, hy⟩ : (⟨false, x⟩ : Σ _ : Bool, exM₁) ∈ (hP.im true : Set _) := h1 ▸ trivial
    exact Bool.noConfusion (congrArg Sigma.fst hy : true = false)
  · have hs := hm N D φ hQ.manifold ((hP.isBTZ_iff hQ hφ).2 fun _ ↦ hE)
    have h1 : (((-1 : ℝ), (0 : ℂ)) : E0) ∈ exM₂ := by
      show (-1 : ℝ) - ‖(0 : ℂ)‖ / 2 < 0
      rw [norm_zero]; norm_num
    obtain ⟨m, hmx⟩ := hs (e' true ⟨_, h1⟩)
    obtain ⟨j, x, rfl⟩ := hP.cover m
    rw [hφ] at hmx
    obtain rfl := hQ.disj _ _ _ _ hmx
    have h2 : (x : E0) = ((-1 : ℝ), (0 : ℂ)) := congrArg Subtype.val (hQ.inj _ hmx)
    exact x.2.2 (by rw [h2]; exact rfl)

end SingularComponents

end Causal
