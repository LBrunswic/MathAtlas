import Causal.Remarks.SingularComponents

/-!
# The maximal extensions among the `E_A`-manifolds, not asked connected

Programme target `T-loc-singular-btz-components` (layer 3). No label is marked. The statements of `Causal.Remarks.SingularComponents` for a set `A` of angles, as the
author's arXiv 1605.05530 makes them (`BTZ_HAL_1.tex:742`, `:959`, `:1250`, `:1297`, `:1455`).

* `IsCauchyMaxIn A C`, `IsBTZMaxIn A C`: every Cauchy extension, or BTZ-extension, that is an `E_A`-manifold is onto.
* `massCovered_of_cauchy`, `massCovered_of_btz`: a Cauchy extension has no new angle, a BTZ-extension none but `0`. So for an `E_A`-manifold these maximalities are those
  among all angles (`isCauchyMaxIn_iff`, `isBTZMaxIn_iff`), the second if `0 ∈ A`; if `0 ∉ A`, it always holds (`isBTZMaxIn_of_notMem`).
* **`exists_cauchyMax_in`**, **`exists_btzMax_in`**, **`cauchy_btz_cauchy_manifold_in`**, **`exists_cauchy_btz_cauchy_manifold_in`**.

## SCOPE (disclosed)

* That of `Causal.Remarks.SingularComponents`.
* The paper takes `0 ∈ A` (`BTZ_HAL_1.tex:1250`). If `0 ∉ A` the statements on BTZ-extensions are true and say nothing: the maximal one is `M` itself, and every `E_A`-manifold is BTZ-maximal among the `E_A`-manifolds.
* `MassCovered M A` is about the singular points only: for `A` empty these are the flat manifolds.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG

namespace SingularComponents

universe u v v₁ v₂ v₃ w z

section Defs

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- Every Cauchy extension that is an `E_A`-manifold is onto. -/
def IsCauchyMaxIn (A : Set ℝ) (C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    IsMassManifold D → MassCovered N A → IsMassCauchyEmbedding C D φ → Surjective φ

/-- Every BTZ-extension that is an `E_A`-manifold is onto. -/
def IsBTZMaxIn (A : Set ℝ) (C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    IsMassManifold D → MassCovered N A → IsMassBTZEmbedding C D φ → Surjective φ

variable {A : Set ℝ} {C : Causality M} {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {φ : M → N}

/-- **A Cauchy extension has no new angle.** -/
theorem massCovered_of_cauchy (hA : MassCovered M A) (hN : IsMassManifold D) (hφ : IsMassCauchyEmbedding C D φ) : MassCovered N A := by
  haveI := hN.t2; haveI := hN.secondCountable
  refine massCovered_iff.2 ⟨massCovered_Ici.1 hN.covered, fun α hα ↦ ?_⟩
  obtain ⟨S, -, hS⟩ := hφ.exists_cauchy
  obtain ⟨_, ⟨x, -, rfl⟩, hx⟩ := exists_mem_sing_of_isCauchySurface hN.isoChartsCover hS hα
  exact (massCovered_iff.1 hA).2 α ⟨x, (mem_sing_iff_of_injective (massCovered_Ici.2 hA.massACovered) hN.covered hφ.3 hφ.4 x α).2 hx⟩

/-- **A BTZ-extension has no new angle, but `0`.** -/
theorem massCovered_of_btz (hA : MassCovered M A) (h0 : (0 : ℝ) ∈ A) (hN : IsMassManifold D) (hφ : IsMassBTZEmbedding C D φ) : MassCovered N A := by
  haveI := hN.t2; haveI := hN.secondCountable
  exact BTZExtension.massCovered { carrier := N, covered := hN.covered, causality := D, causality_eq := hN.causality_eq, emb := φ, isBTZ := hφ } hA h0

theorem isCauchyMaxIn_iff (hA : MassCovered M A) : IsCauchyMaxIn.{u, w} A C ↔ IsCauchyMax.{u, w} C :=
  ⟨fun h N _ _ D φ hN hφ ↦ h N D φ hN (massCovered_of_cauchy hA hN hφ) hφ, fun h N _ _ D φ hN _ hφ ↦ h N D φ hN hφ⟩

theorem isBTZMaxIn_iff (hA : MassCovered M A) (h0 : (0 : ℝ) ∈ A) : IsBTZMaxIn.{u, w} A C ↔ IsBTZMax.{u, w} C :=
  ⟨fun h N _ _ D φ hN hφ ↦ h N D φ hN (massCovered_of_btz hA h0 hN hφ) hφ, fun h N _ _ D φ hN _ hφ ↦ h N D φ hN hφ⟩

/-- If `0 ∉ A`, a BTZ-extension that is an `E_A`-manifold misses no point. -/
theorem isBTZMaxIn_of_notMem (h0 : (0 : ℝ) ∉ A) : IsBTZMaxIn.{u, w} A C := fun N _ _ D φ _ hN hφ y ↦ by
  by_contra hy
  exact h0 ((massCovered_iff.1 hN).2 0 ⟨y, hφ.5 hy⟩)

end Defs

section Existence

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {A : Set ℝ}

/-- **The maximal Cauchy extension among the `E_A`-manifolds** (`BTZ_HAL_1.tex:959`), unique up to one isomorphism over `M`. -/
theorem exists_cauchyMax_in (h : IsMassManifold C) (hA : MassCovered M A) (hG : C.GloballyHyperbolic) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (φ : M → N),
      IsMassManifold D ∧ MassCovered N A ∧ IsMassCauchyEmbedding C D φ ∧ IsCauchyMaxIn.{u, z} A D ∧
        ∀ (N' : Type v) [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] (D' : Causality N') (φ' : M → N'),
          IsMassManifold D' → MassCovered N' A → IsMassCauchyEmbedding C D' φ' → IsCauchyMaxIn.{v, u} A D' →
            ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  obtain ⟨N, _, _, D, φ, hN, hφ, hm, hu⟩ := exists_cauchyMax.{u, v, z} h hG
  have hNA := massCovered_of_cauchy hA hN hφ
  exact ⟨N, _, _, D, φ, hN, hNA, hφ, (isCauchyMaxIn_iff hNA).2 hm, fun N' _ _ D' φ' hN' hA' hφ' hm' ↦ hu N' D' φ' hN' hφ' ((isCauchyMaxIn_iff hA').1 hm')⟩

/-- **The maximal BTZ-extension among the `E_A`-manifolds** (`BTZ_HAL_1.tex:1297`), unique up to one isomorphism over `M`. If `0 ∉ A` it is `M`. -/
theorem exists_btzMax_in (h : IsMassManifold C) (hA : MassCovered M A) (hG : C.GloballyHyperbolic) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) N) (D : Causality N) (φ : M → N),
      IsMassManifold D ∧ MassCovered N A ∧ IsMassBTZEmbedding C D φ ∧ IsBTZMaxIn.{u, z} A D ∧
        ∀ (N' : Type v) [TopologicalSpace N'] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N'] (D' : Causality N') (φ' : M → N'),
          IsMassManifold D' → MassCovered N' A → IsMassBTZEmbedding C D' φ' → IsBTZMaxIn.{v, u} A D' →
            ∃! a : N' ≃ₜ N, IsAEMorphism (Flat.isom 2) (Minkowski 2) a ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) a.symm ∧ a ∘ φ' = φ := by
  by_cases h0 : (0 : ℝ) ∈ A
  · obtain ⟨N, _, _, D, φ, hN, hφ, hm, hu⟩ := exists_btzMax.{u, v, z} h hG
    have hNA := massCovered_of_btz hA h0 hN hφ
    exact ⟨N, _, _, D, φ, hN, hNA, hφ, (isBTZMaxIn_iff hNA h0).2 hm,
      fun N' _ _ D' φ' hN' hA' hφ' hm' ↦ hu N' D' φ' hN' hφ' ((isBTZMaxIn_iff hA' h0).1 hm')⟩
  · refine ⟨M, _, _, C, id, h, hA, ⟨hG, hG, isAEMorphism_id, injective_id, by rw [range_id, compl_univ]; exact empty_subset _⟩, isBTZMaxIn_of_notMem h0,
      fun N' _ _ D' φ' hN' hA' hφ' _ ↦ ?_⟩
    have hs := isBTZMaxIn_of_notMem (C := C) h0 N' D' φ' hN' hA' hφ'
    obtain ⟨a, ha, ha'⟩ := exists_homeomorph h hN' hφ'.3 ⟨hφ'.4, hs⟩
    refine ⟨a.symm, ⟨ha', by rw [a.symm_symm, ha]; exact hφ'.3, funext fun m ↦ ?_⟩, fun b hb ↦ Homeomorph.ext fun y ↦ ?_⟩
    · rw [← ha]; exact a.symm_apply_apply m
    · obtain ⟨m, rfl⟩ := hs y
      refine (congrFun hb.2.2 m).trans ?_
      rw [← ha]; exact (a.symm_apply_apply m).symm

end Existence

section Tower

/-- **`BTZ_HAL_1.tex:1455` among the `E_A`-manifolds, no spacetime asked connected**: `M₁` Cauchy-maximal, `M₂` a BTZ-extension of it, BTZ-maximal, `M₃` a Cauchy
extension of `M₂`. Then `M₃` is BTZ-maximal; it is Cauchy-maximal by its definition. -/
theorem cauchy_btz_cauchy_manifold_in {A : Set ℝ} {M₁ : Type v₁} [TopologicalSpace M₁] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁] {C₁ : Causality M₁}
    {M₂ : Type v₂} [TopologicalSpace M₂] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂] {C₂ : Causality M₂}
    {M₃ : Type v₃} [TopologicalSpace M₃] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃] {C₃ : Causality M₃}
    (h₁ : IsMassManifold C₁) (hA : MassCovered M₁ A) (h₂ : IsMassManifold C₂) (h₃ : IsMassManifold C₃) (m₁ : IsCauchyMaxIn.{v₁, w} A C₁)
    {φ₂ : M₁ → M₂} (e₂ : IsMassBTZEmbedding C₁ C₂ φ₂) (m₂ : IsBTZMaxIn.{v₂, w} A C₂) {φ₃ : M₂ → M₃} (e₃ : IsMassCauchyEmbedding C₂ C₃ φ₃) :
    IsBTZMaxIn.{v₃, w} A C₃ := by
  by_cases h0 : (0 : ℝ) ∈ A
  · have hA₂ := massCovered_of_btz hA h0 h₂ e₂
    exact (isBTZMaxIn_iff (massCovered_of_cauchy hA₂ h₃ e₃) h0).2
      (cauchy_btz_cauchy_manifold h₁ h₂ h₃ ((isCauchyMaxIn_iff hA).1 m₁) e₂ ((isBTZMaxIn_iff hA₂ h0).1 m₂) e₃)
  · exact isBTZMaxIn_of_notMem h0

/-- **`BTZ_HAL_1.tex:1455` among the `E_A`-manifolds, with existence, no spacetime asked connected.** -/
theorem exists_cauchy_btz_cauchy_manifold_in {A : Set ℝ} {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀]
    {C₀ : Causality M₀} (h₀ : IsMassManifold C₀) (hA : MassCovered M₀ A) (hG : C₀.GloballyHyperbolic) :
    ∃ (M₁ : Type u) (_ : TopologicalSpace M₁) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁) (C₁ : Causality M₁) (φ₁ : M₀ → M₁)
      (M₂ : Type u) (_ : TopologicalSpace M₂) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂) (C₂ : Causality M₂) (φ₂ : M₁ → M₂)
      (M₃ : Type u) (_ : TopologicalSpace M₃) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃) (C₃ : Causality M₃) (φ₃ : M₂ → M₃),
      (IsMassManifold C₁ ∧ MassCovered M₁ A ∧ IsMassCauchyEmbedding C₀ C₁ φ₁ ∧ IsCauchyMaxIn.{u, w} A C₁) ∧
        (IsMassManifold C₂ ∧ MassCovered M₂ A ∧ IsMassBTZEmbedding C₁ C₂ φ₂ ∧ IsBTZMaxIn.{u, w} A C₂) ∧
          (IsMassManifold C₃ ∧ MassCovered M₃ A ∧ IsMassCauchyEmbedding C₂ C₃ φ₃) ∧ IsCauchyMaxIn.{u, w} A C₃ ∧ IsBTZMaxIn.{u, w} A C₃ := by
  obtain ⟨M₁, t₁, g₁, C₁, φ₁, h₁, a₁, e₁, m₁, -⟩ := exists_cauchyMax_in.{u, u, w} h₀ hA hG
  obtain ⟨M₂, t₂, g₂, C₂, φ₂, h₂, a₂, e₂, m₂, -⟩ := exists_btzMax_in.{u, u, w} h₁ a₁ e₁.2
  obtain ⟨M₃, t₃, g₃, C₃, φ₃, h₃, a₃, e₃, m₃, -⟩ := exists_cauchyMax_in.{u, u, w} h₂ a₂ e₂.2
  exact ⟨M₁, t₁, g₁, C₁, φ₁, M₂, t₂, g₂, C₂, φ₂, M₃, t₃, g₃, C₃, φ₃, ⟨h₁, a₁, e₁, m₁⟩, ⟨h₂, a₂, e₂, m₂⟩, ⟨h₃, a₃, e₃⟩, m₃,
    cauchy_btz_cauchy_manifold_in h₁ a₁ h₂ h₃ m₁ e₂ m₂ e₃⟩

end Tower

end SingularComponents

end Causal
