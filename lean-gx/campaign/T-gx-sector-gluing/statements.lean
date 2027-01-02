import GXScaffold.BBS.SheetType
import GX.BBS.AdjoinLines
import GX.Singular.Compare

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Pointwise
universe u w
namespace GX

/-! ## Theorem A. Adjoining sheets: any group and model, any pieces -/
namespace Adjoin
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] {I : Type w} {N : Type u} [TopologicalSpace N]
  [LocallyConnectedSpace N] [Nonempty N] {E : I → Type u} [∀ i, TopologicalSpace (E i)] [∀ i, LocallyConnectedSpace (E i)]
  [∀ i, Nonempty (E i)]

/-- `N` without singular point, `E i` singular, `j i` an isomorphism of `Reg (E i)` onto an open set of `N`. On the glued space there is one and only one
structure for which `N` and the `E i` embed as structures; its singular points are those of the `E i`. -/
theorem existsUnique_gx (S : SingularGXStructure G X N) (hS : S.toChartStructure.sing = ∅) (T : ∀ i, SingularGXStructure G X (E i))
    (j : ∀ i, (T i).toChartStructure.regOpens → N)
    (hj : ∀ i, ((T i).toChartStructure.restrictOpens (T i).toChartStructure.regOpens).IsIsoEmbedding S.toChartStructure (j i)) :
    (∃! U : SingularGXStructure G X (Space hj), S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) ∧
    (∀ U : SingularGXStructure G X (Space hj), (S.toChartStructure.IsIsoEmbedding U.toChartStructure (inM hj) ∧
      ∀ i, (T i).toChartStructure.IsIsoEmbedding U.toChartStructure (inN hj i)) →
        U.toChartStructure.sing = ⋃ i, inN hj i '' (T i).toChartStructure.sing ∧ U.toChartStructure.singᶜ = range (inM hj)) ∧
    (Countable I → SecondCountableTopology N → (∀ i, SecondCountableTopology (E i)) → SecondCountableTopology (Space hj)) := by
  sorry
end Adjoin

/-! ## Theorem B. Sectors: a closed set whose faces are glued -/
section Sector
variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {A : Type*}

/-- `F` closed; finitely many faces `P a`, each glued to `σ a • P a`; `Λ` the edges. -/
structure SectorData (F Λ : Set X) (P : A → Set X) (σ : A → G) : Prop where
  isClosed : IsClosed F
  isClosed_edge : IsClosed Λ
  edge_subset : Λ ⊆ F
  subset : ∀ a, P a ⊆ F
  image : ∀ a, σ a • P a ⊆ F
  disj : ∀ a b, Disjoint (P a) (σ b • P b)
  disj_face : ∀ a b, a ≠ b → Disjoint (P a) (P b) ∧ Disjoint (σ a • P a) (σ b • P b)
  disj_edge : ∀ a, Disjoint (P a) Λ ∧ Disjoint (σ a • P a) Λ
  closure : ∀ a, _root_.closure (P a) ⊆ P a ∪ Λ
  fix : ∀ a, ∀ x ∈ _root_.closure (P a), x ∉ P a → σ a • x = x
  /-- near a point of a face, `F` is on one side and `(σ a)⁻¹ F` is on the other one -/
  face : ∀ a, ∀ x ∈ P a, ∀ᶠ y in 𝓝 x, (y ∈ F ∨ σ a • y ∈ F) ∧ (y ∈ F → σ a • y ∈ F → y ∈ P a)
  inner : ∀ x ∈ F, x ∉ Λ → (∀ a, x ∉ P a ∧ x ∉ σ a • P a) → F ∈ 𝓝 x

/-- The glued space. -/
def SectorQuot (F : Set X) (P : A → Set X) (σ : A → G) : Type _ := Quot fun x y : F => ∃ a, (x : X) ∈ P a ∧ (y : X) = σ a • (x : X)
instance (F : Set X) (P : A → Set X) (σ : A → G) : TopologicalSpace (SectorQuot F P σ) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The structure on the glued space reads `F` in its interior, and `F` and `(σ a)⁻¹ F` on the two sides of the face `P a`. -/
def IsSectorStr [ContinuousConstSMul G X] {F Λ : Set X} {P : A → Set X} {σ : A → G} (S : SingularGXStructure G X (SectorQuot F P σ)) : Prop :=
  (∀ x : F, (x : X) ∉ Λ → F ∈ 𝓝 (x : X) → ∃ ψ ∈ S.aeAtlas, (Quot.mk _ x : SectorQuot F P σ) ∈ ψ.source ∧
    ∀ᶠ y in 𝓝 x, ψ (Quot.mk _ y) = (y : X)) ∧
  ∀ a, ∀ x : F, (x : X) ∈ P a → ∃ ψ ∈ S.aeAtlas, (Quot.mk _ x : SectorQuot F P σ) ∈ ψ.source ∧
    ∀ᶠ y in 𝓝 (x : X), (∀ h : y ∈ F, ψ (Quot.mk _ ⟨y, h⟩) = y) ∧ ∀ h : σ a • y ∈ F, ψ (Quot.mk _ ⟨σ a • y, h⟩) = y

/-- B (1), topology, any group and model: no condition at the edges but `closure` and `fix`. -/
theorem SectorData.t2Space [ContinuousConstSMul G X] [T2Space X] [LocallyCompactSpace X] [Finite A] {F Λ : Set X} {P : A → Set X} {σ : A → G}
    (h : SectorData F Λ P σ) : T2Space (SectorQuot F P σ) ∧ LocallyCompactSpace (SectorQuot F P σ) ∧
      IsProperMap (Quot.mk _ : F → SectorQuot F P σ) ∧ (SecondCountableTopology X → SecondCountableTopology (SectorQuot F P σ)) := by
  sorry
end Sector

namespace Leaf
local notation "𝕄" => Causal.Minkowski
local notation "𝐈" => Causal.Flat.isom
open Module

/-- Near the edge point `x`, `F` is the sector of the pages `[δ 0, δ 1]` of a circle `L` around `P₀`, each of them once; its first page is the face
`P a`, `σ a` is the holonomy of `L`, and no other face comes near. -/
def IsConeAt {m : ℕ} {A : Type*} (F Λ : Set (𝕄 (2 + m))) (P : A → Set (𝕄 (2 + m))) (σ : A → 𝐈 (2 + m)) (x : 𝕄 (2 + m))
    {P₀ : Submodule ℝ (𝕄 (2 + m))} {L : Type} [TopologicalSpace L] [ChartedSpace (Dir P₀) L] (Δ : SheetDev P₀ L) : Prop :=
  InjOn Δ.δ (Icc 0 1) ∧ ∃ a, (∀ v, σ a • (x + v) = x + Δ.A.1.1 v) ∧
    ∀ᶠ y in 𝓝 x, (y ∈ Λ ↔ y - x ∈ P₀) ∧ (y - x ∉ P₀ → (y ∈ F ↔ ∃ θ ∈ Icc (0 : ℝ) 1, Points (Δ.δ θ) (y - x)) ∧
      (y ∈ P a ↔ Points (Δ.δ 0) (y - x))) ∧ ∀ b, b ≠ a → y ∉ P b ∧ y ∉ σ b • P b

/-- **B (2), flat, every `n = 2 + m`.** -/
theorem sector_gluing {m : ℕ} {A : Type*} [Finite A] {F Λ : Set (𝕄 (2 + m))} {P : A → Set (𝕄 (2 + m))} {σ : A → 𝐈 (2 + m)}
    (h : SectorData F Λ P σ)
    (hc : ∀ x ∈ Λ, ∃ (P₀ : Submodule ℝ (𝕄 (2 + m))) (_ : finrank ℝ P₀ = m + 1) (L : Type) (_ : TopologicalSpace L)
      (_ : ChartedSpace (Dir P₀) L) (_ : HasGroupoid L (gxGroupoid (fixer P₀) (Dir P₀))) (_ : IsCircle L) (Δ : SheetDev P₀ L),
      IsConeAt F Λ P σ x Δ) :
    (∃! S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F P σ), IsSectorStr (Λ := Λ) S) ∧
    ∀ S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) (SectorQuot F P σ), IsSectorStr (Λ := Λ) S →
      S.toChartStructure.sing = Quot.mk _ '' {x : F | (x : 𝕄 (2 + m)) ∈ Λ} ∧
      ∀ x : F, (x : 𝕄 (2 + m)) ∈ Λ → ∀ (P₀ : Submodule ℝ (𝕄 (2 + m))) (hP : finrank ℝ P₀ = m + 1) (L : Type) (_ : TopologicalSpace L)
        (_ : ChartedSpace (Dir P₀) L) (_ : HasGroupoid L (gxGroupoid (fixer P₀) (Dir P₀))) (hL : IsCircle L) (Δ : SheetDev P₀ L),
        IsConeAt F Λ P σ x Δ → HasSheetType m (M := SectorQuot F P σ) (S := S) (Quot.mk _ x) (sheetClass hP hL) ∧
          ∃ φ : OpenPartialHomeomorph (SectorQuot F P σ) (ℂ × P₀), (Quot.mk _ x : SectorQuot F P σ) ∈ φ.source ∧ (φ (Quot.mk _ x)).1 = 0 ∧
            S.toChartStructure.IsIso Δ.model.toChartStructure φ := by
  sorry
end Leaf
end GX
