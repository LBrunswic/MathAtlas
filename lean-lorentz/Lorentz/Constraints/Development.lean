import Lorentz.Constraints.Hypersurface

/-!
# Sbierski's Theorem 2.6 as printed, and Theorems 2.7 and 2.8 from it

Target T-lor-constraints (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 5. No label is marked. Source: Sbierski,
arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`: Theorems 2.6 (`:403`), 2.7 (`:411`), 2.8 (`:417`).

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD. (Thm 2.6)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same initial data. The GHD
> $\tilde{M}$ is unique up to isometry and is called the maximal globally hyperbolic development (MGHD) of the given initial
> data. (Thm 2.8)

* `IsGHD.satisfiesVacuumConstraints`: **data with a vacuum development satisfy the constraint equations.**
* `VacuumDevelopmentExists E K`: **Theorem 2.6, first half, as printed**: data that satisfy the constraints have a vacuum development.
  A proposition, cited, never asserted.
* `VacuumLocalTheory E K`: **Theorem 2.6 as printed**, both halves, for data that satisfy the constraints. A proposition. Its second half is a theorem, so it is
  equivalent to `VacuumDevelopmentExists E K`: `vacuumLocalTheory_iff_exists` (`Lorentz/VacuumUniqueness/Local.lean`).
* `vacuumLocalTheory_iff`: it is `VacuumDevelopmentExists E K ∧ VacuumCommonDevelopment E K`: that `VacuumCommonDevelopment` does
  not ask the constraint equations adds nothing.
* `vacuum_constraints_exists_isMaximalGHD`: **Theorem 2.8 as printed**, for all data that satisfy the constraints, from the two halves;
  `VacuumLocalTheory.exists_isMaximalGHD`: from Theorem 2.6. `VacuumLocalTheory.exists_common_extension`: Theorem 2.7.

## Hypothesis checklist

| paper | here |
|---|---|
| Theorem 2.6 (Choquet-Bruhat 1952) | ⚠ a named hypothesis; the first half cited, the second proved downstream |
| the constraint equations | ✓ carried: `InitialData.SatisfiesVacuumConstraints` |
| `M̄` a connected manifold | ✓ carried: Hausdorff, second countable, connected |
| dimension `d + 1`, `d ≥ 1` | ✓ carried |
| `Ric(g) = 0`; Definitions 2.1–2.3 | ✓ carried, as in `Lorentz/InitialData.lean` |

## SCOPE (disclosed)

* `M̄` second countable is asked, as part of « manifold ». By hand it follows from the others, a connected Riemannian manifold being
  metrizable.
* The spacetimes and `M̄` are in the universe of `E`.
* Whether Theorem 2.6, first half, cited, is accepted as the hypothesis of a mark of Theorem 2.8 is OQ-186, open.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
  {D : InitialData K Sig}

/-- **Initial data with a globally hyperbolic vacuum development satisfy the vacuum constraint equations** (Gauss, Codazzi). -/
theorem IsGHD.satisfiesVacuumConstraints {M : Type u} [TopologicalSpace M] {s : (vacuumPreGeometry E).Str M} {ι : Sig → M}
    (h : IsGHD D s ι) : D.SatisfiesVacuumConstraints := by
  letI := s.1.cs; haveI := s.1.man1; haveI := s.1.man
  have a : s.1.τ.IsDevelopmentOf K ⊤ ι := h.isPaperDev
  exact (a.isSpacelikeHypersurface.satisfiesVacuumConstraints_initialData s.1.τ s.1.isCk a.contMDiff s.2).congr
    h.induced_eq h.second_eq

section Statements

variable (E K)

/-- **Theorem 2.6 of Sbierski, first half, as printed** (`Maximal_GHD2.tex:403`; Choquet-Bruhat 1952), **cited, not proved**: « given initial
data for the vacuum Einstein equations, there exists a GHD ». The data are a smooth Riemannian metric `ḡ` and a smooth symmetric tensor field
`k̄` on a connected manifold of dimension `d ≥ 1` that satisfy the constraint equations; the development is a connected Hausdorff
manifold of dimension `d + 1` with a smooth time-oriented Ricci-flat metric. -/
def VacuumDevelopmentExists : Prop :=
  1 ≤ finrank ℝ K → finrank ℝ K + 1 = finrank ℝ E →
  ∀ {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
    [T2Space Sig] [SecondCountableTopology Sig] [ConnectedSpace Sig] (D : InitialData K Sig), D.SatisfiesVacuumConstraints →
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M) (s : (vacuumPreGeometry E).Str M)
      (ι : Sig → M), IsGHD D s ι

/-- **Theorem 2.6 of Sbierski, as printed** (`Maximal_GHD2.tex:403`; Choquet-Bruhat 1952), **its first half cited, not proved**: « given initial data for
the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data, there exists a CGHD ». The initial data
satisfy the constraint equations. -/
def VacuumLocalTheory : Prop :=
  1 ≤ finrank ℝ K → finrank ℝ K + 1 = finrank ℝ E →
  ∀ {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
    [T2Space Sig] [SecondCountableTopology Sig] [ConnectedSpace Sig] (D : InitialData K Sig), D.SatisfiesVacuumConstraints →
    (∃ (M : Type u) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ConnectedSpace M) (s : (vacuumPreGeometry E).Str M)
      (ι : Sig → M), IsGHD D s ι) ∧
    ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂]
      [ConnectedSpace M₂] (s₁ : (vacuumPreGeometry E).Str M₁) (s₂ : (vacuumPreGeometry E).Str M₂) (ι₁ : Sig → M₁)
      (ι₂ : Sig → M₂), IsGHD D s₁ ι₁ → IsGHD D s₂ ι₂ →
      ∃ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U) (_ : ConnectedSpace U) (t : (vacuumPreGeometry E).Str U)
        (κ : Sig → U), IsGHD D t κ ∧ IsExtensionOf s₁ ι₁ t κ ∧ IsExtensionOf s₂ ι₂ t κ

end Statements

/-- **Theorem 2.6 as printed is the conjunction of its two halves**: the second half, `VacuumCommonDevelopment`, does not ask the constraint
equations, and need not: data with a vacuum development satisfy them. -/
theorem vacuumLocalTheory_iff (hd : 1 ≤ finrank ℝ K) (hK : finrank ℝ K + 1 = finrank ℝ E) :
    VacuumLocalTheory E K ↔ VacuumDevelopmentExists E K ∧ VacuumCommonDevelopment E K := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ ?_, ?_⟩, fun h _ _ ↦ ?_⟩
  · intro Sig _ _ _ _ _ _ _ D hD
    exact (h hd hK D hD).1
  · intro Sig _ _ _ _ _ D M₁ M₂ _ _ _ _ _ _ s₁ s₂ ι₁ ι₂ h₁ h₂
    letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man
    haveI : IsManifold 𝓘(ℝ, E) 3 M₁ := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    have a : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁.isPaperDev
    haveI : SecondCountableTopology M₁ :=
      Metric.secondCountableTopology (s₁.1.isCk.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top))
    haveI : T2Space Sig := a.isEmbedding.t2Space
    haveI : SecondCountableTopology Sig := a.isEmbedding.secondCountableTopology
    exact (h hd hK D h₁.satisfiesVacuumConstraints).2 s₁ s₂ ι₁ ι₂ h₁ h₂
  · intro Sig _ _ _ _ _ _ _ D hD
    exact ⟨h.1 hd hK D hD, fun s₁ s₂ ι₁ ι₂ h₁ h₂ ↦ h.2 D s₁ s₂ ι₁ ι₂ h₁ h₂⟩

variable [ConnectedSpace Sig]

/-- **Existence of the maximal globally hyperbolic development** (Sbierski 1309.7591, Theorem 2.8, `Maximal_GHD2.tex:417`), **as printed**:
initial data `(Sig, ḡ, k̄)` that satisfy the vacuum constraint equations, on a connected manifold of dimension `d ≥ 1`, have a globally
hyperbolic vacuum development that is an extension of any other, unique up to an isometry commuting with the embeddings of `Sig`, itself
unique. The two hypotheses `hex` and `huniq` are the two halves of Theorem 2.6 (Choquet-Bruhat): the first cited, the second `vacuumCommonDevelopment`. -/
theorem vacuum_constraints_exists_isMaximalGHD [T2Space Sig] [SecondCountableTopology Sig] (hd : 1 ≤ finrank ℝ K)
    (hK : finrank ℝ K + 1 = finrank ℝ E) (hex : VacuumDevelopmentExists E K) (huniq : VacuumCommonDevelopment E K)
    (hD : D.SatisfiesVacuumConstraints) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsMaximalGHD D t κ ∧
      ∀ (Q' : Type u) [TopologicalSpace Q'] [T2Space Q'] [ConnectedSpace Q'] (t' : (vacuumPreGeometry E).Str Q')
        (κ' : Sig → Q'), IsMaximalGHD D t' κ' → ∃! Φ : Q → Q', ((vacuumPreGeometry E).IsMor t t' ⊤ Φ ∧ Φ ∘ κ = κ') ∧
          ∃ Ψ : Q' → Q, ((vacuumPreGeometry E).IsMor t' t ⊤ Ψ ∧ Ψ ∘ κ' = κ) ∧ Ψ ∘ Φ = id ∧ Φ ∘ Ψ = id := by
  obtain ⟨M, _, _, _, s, ι, h⟩ := hex hd hK D hD
  exact vacuum_ghd_exists_isMaximalGHD huniq h

/-- **Theorem 2.8 as printed, from Theorem 2.6 as printed.** -/
theorem VacuumLocalTheory.exists_isMaximalGHD [T2Space Sig] [SecondCountableTopology Sig] (h : VacuumLocalTheory E K)
    (hd : 1 ≤ finrank ℝ K) (hK : finrank ℝ K + 1 = finrank ℝ E) (hD : D.SatisfiesVacuumConstraints) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsMaximalGHD D t κ ∧
      ∀ (Q' : Type u) [TopologicalSpace Q'] [T2Space Q'] [ConnectedSpace Q'] (t' : (vacuumPreGeometry E).Str Q')
        (κ' : Sig → Q'), IsMaximalGHD D t' κ' → ∃! Φ : Q → Q', ((vacuumPreGeometry E).IsMor t t' ⊤ Φ ∧ Φ ∘ κ = κ') ∧
          ∃ Ψ : Q' → Q, ((vacuumPreGeometry E).IsMor t' t ⊤ Ψ ∧ Ψ ∘ κ' = κ) ∧ Ψ ∘ Φ = id ∧ Φ ∘ Ψ = id :=
  vacuum_constraints_exists_isMaximalGHD hd hK ((vacuumLocalTheory_iff hd hK).1 h).1 ((vacuumLocalTheory_iff hd hK).1 h).2 hD

/-- **Theorem 2.7 as printed, from Theorem 2.6 as printed**: two vacuum developments of the same initial data have a common extension, a
development of these data. -/
theorem VacuumLocalTheory.exists_common_extension (h : VacuumLocalTheory E K) (hd : 1 ≤ finrank ℝ K)
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂]
    {s₁ : (vacuumPreGeometry E).Str M₁} {s₂ : (vacuumPreGeometry E).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}
    (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsGHD D t κ ∧ IsExtensionOf t κ s₁ ι₁ ∧ IsExtensionOf t κ s₂ ι₂ := by
  letI := s₁.1.cs; haveI := s₁.1.man1
  have hK := (TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := s₁.1.τ) h₁.isPaperDev).finrank_add_one
  exact vacuum_ghd_exists_common_extension ((vacuumLocalTheory_iff hd hK).1 h).2 h₁ h₂

end Lorentz
