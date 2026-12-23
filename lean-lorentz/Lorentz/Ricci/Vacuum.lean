import Lorentz.Ricci.Class
import Lorentz.Ricci.Examples
import Lorentz.VacuumGeometry

/-!
# The maximal development of a vacuum spacetime, under local uniqueness

Target T-lor-ricci (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591),
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Theorems 2.6 (`:403`), 2.7 (`:411`) and 2.8 (`:417`).

The theorems of `Lorentz/VacuumGeometry` for the class `Ric = 0`. Two of the three hypotheses on the class are proved
(`isLocalClass_isRicciFlat`, `passesToOpens_isRicciFlat`). **The third, `VacuumLocalUniqueness E K`, is a hypothesis of every
theorem below that needs it.** It is a theorem, for `E` of finite dimension: `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`), in a module that
imports this one; there `huniq := vacuumLocalUniqueness` removes it. It is the content of Theorem 2.6, second half (Choquet-Bruhat 1952). The theorems for data
`(ḡ, k̄)` are in `Lorentz/InitialData.lean`.

* `VacuumLocalUniqueness E K`: local uniqueness for the Ricci-flat metrics, a proposition.
* `vacuumPreGeometry E`: the smooth time-oriented Ricci-flat spacetimes modelled on `E`; `vacuumGeometry`: their
  `Causal.CBG.Geometry`.
* `vacuum_exists_common_extension`, `vacuum_exists_isUniversal`: **Theorems 2.7 and 2.8 over a vacuum spacetime `M₀`.**
* `vacuum_jetClass_exists_common_extension`, `vacuum_jetClass_exists_isUniversalIn`: **the same for the data given by a first jet
  on a hypersurface.**
* `vacuum_paperDev_exists_common_extension`, `vacuum_paperDev_exists_maximal`: the same with the Cauchy surfaces of the paper's proofs,
  by timelike curves (`VacuumGeometry/TimelikeData`).
* `minkowski_vacuum_isUniversal`: an instance, under `VacuumLocalUniqueness`; without it, `minkowski_vacuum_isUniversal_of_uniqueness`. Minkowski space is the maximal vacuum development of the half-space `{t < a}`, `a > 0`.

## Hypothesis checklist

| paper | here |
|---|---|
| `Ric(g) = 0` | ✓ carried: `IsRicciFlat` |
| smooth, connected, time oriented | ✓ carried |
| Theorem 2.6, local uniqueness | `VacuumLocalUniqueness E K`, a hypothesis here, proved in `Lorentz/VacuumUniqueness/Local.lean` |
| Theorem 2.6, existence of a GHD | ⚠ not used: `M₀`, or `N₀`, is given |
| initial data `(M̄, ḡ, k̄)` | ⚠ replaced by a vacuum spacetime `M₀`, or by the first jet of a development `N₀`; with them, `Lorentz/InitialData.lean` |
| dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`; `d = 0` is not excluded |
| `ι(M̄)` a Cauchy surface | ✓ by timelike curves in `vacuum_paperDev_*`; ETT's in the others, the same for a spacelike hypersurface (`CauchyNotions`) |

## SCOPE (disclosed)

* These are not Theorems 2.7 and 2.8 as printed; what separates them is in the SCOPE of `VacuumGeometry/Maximal` and
  `VacuumGeometry/JetData`, the class of the Ricci-flat metrics excepted. The Cauchy surface of `M₀` is ETT's (OQ-184).
* Nothing is cited: the hypothesis `huniq` is a theorem downstream.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

open Causal.CBG

universe u v w

/-- **The Ricci-flat metrics pass to open subsets**: the third property of a class, `PassesToOpens`. -/
theorem passesToOpens_isRicciFlat {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k n : ℕ∞ω} (hk : 3 ≤ k) : PassesToOpens.{u, v} (E := E) k n (fun M _ _ _ g ↦ IsRicciFlat M g) := by
  intro M _ _ _ _ g _ h W
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le hk
  exact h.restrict W

/-- **Local uniqueness for the vacuum equation `Ric = 0`**, for spacetimes modelled on `E` and hypersurfaces modelled on `K`: a proposition, proved for `E` of
finite dimension in `Lorentz/VacuumUniqueness/Local.lean` (`vacuumLocalUniqueness`). It is equivalent to Sbierski's Theorem 2.6, second half, due to
Choquet-Bruhat (1952): `vacuumCommonDevelopment_iff` (`Lorentz/InitialData.lean`). -/
def VacuumLocalUniqueness (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K] : Prop :=
  LocalUniqueness.{u, u, w} E K (fun M _ _ _ g ↦ IsRicciFlat M g)

/-- **The smooth time-oriented vacuum spacetimes** modelled on `E`: `Ric = 0`, no cosmological constant. -/
abbrev vacuumPreGeometry (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] : PreGeometry.{u} :=
  classPreGeometry (E := E) fun M _ _ _ g ↦ IsRicciFlat M g

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

private theorem isLocalClass_vacuum : IsLocalClass.{u, u} (E := E) ∞ ∞ (fun M _ _ _ g ↦ IsRicciFlat M g) :=
  isLocalClass_isRicciFlat (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)

private theorem passesToOpens_vacuum : PassesToOpens.{u, u} (E := E) ∞ ∞ (fun M _ _ _ g ↦ IsRicciFlat M g) :=
  passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)

/-- **The `Causal.CBG.Geometry` of the vacuum spacetimes**, under local uniqueness, which is `vacuumLocalUniqueness`. -/
def vacuumGeometry (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E) : Geometry.{u} :=
  classGeometry isLocalClass_vacuum passesToOpens_vacuum huniq hK

section Spacetime

variable {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (vacuumPreGeometry E).Str M₀}

/-- **Theorem 2.7 over a vacuum spacetime**: two globally hyperbolic vacuum developments of `M₀` have a common extension. The local
uniqueness `huniq` (Choquet-Bruhat) is `vacuumLocalUniqueness`. -/
theorem vacuum_exists_common_extension (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (N₁ N₂ : Dev (vacuumPreGeometry E) s₀) :
    ∃ (Q : Dev (vacuumPreGeometry E) s₀) (f₁ : N₁.carrier → Q.carrier) (f₂ : N₂.carrier → Q.carrier),
      N₁.IsMorphism Q f₁ ∧ N₂.IsMorphism Q f₂ ∧ IsOpenEmbedding f₁ ∧ IsOpenEmbedding f₂ :=
  classDev_exists_common_extension isLocalClass_vacuum passesToOpens_vacuum huniq hK N₁ N₂

/-- **Theorem 2.8 over a vacuum spacetime**: a connected Hausdorff globally hyperbolic vacuum spacetime `M₀` with a Cauchy surface has
a maximal globally hyperbolic vacuum development, an extension of every other, unique up to a unique isometry commuting with
the maps from `M₀`. The local uniqueness `huniq` (Choquet-Bruhat) is `vacuumLocalUniqueness`. -/
theorem vacuum_exists_isUniversal (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (hG : ((vacuumPreGeometry E).causality s₀).GloballyHyperbolic) {S : Set M₀}
    (hS : ((vacuumPreGeometry E).causality s₀).IsCauchySurface S) :
    ∃ Q : Dev (vacuumPreGeometry E) s₀, Q.IsUniversal ∧
      ∀ Q' : Dev (vacuumPreGeometry E) s₀, Q'.IsUniversal →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id :=
  classDev_exists_isUniversal isLocalClass_vacuum passesToOpens_vacuum huniq hK hG hS

end Spacetime

section Data

variable {Sig : Type u} [TopologicalSpace Sig] [ConnectedSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
  {N₀ : DataDev (vacuumPreGeometry E) Sig}

/-- **Theorem 2.7 for a first jet, in vacuum**: two vacuum developments of `Sig` with the first jet of `N₀` have a common extension
with this first jet. The local uniqueness `huniq` (Choquet-Bruhat) is `vacuumLocalUniqueness`. -/
theorem vacuum_jetClass_exists_common_extension (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (h₀ : IsSmoothSpacelikeDev K N₀) {N₁ N₂ : DataDev (vacuumPreGeometry E) Sig} (h₁ : N₁ ∈ jetClass N₀)
    (h₂ : N₂ ∈ jetClass N₀) :
    ∃ Q ∈ jetClass N₀, ∃ (f₁ : N₁.carrier → Q.carrier) (f₂ : N₂.carrier → Q.carrier),
      N₁.IsMorphism Q f₁ ∧ N₂.IsMorphism Q f₂ ∧ Injective f₁ ∧ Injective f₂ :=
  jetClass_exists_common_extension isLocalClass_vacuum passesToOpens_vacuum huniq hK h₀ h₁ h₂

/-- **Theorem 2.8 for a first jet, in vacuum**: among the vacuum developments of `Sig` with the first jet of `N₀` one is an extension of
every other, unique up to a unique isometry commuting with the maps from `Sig`. `N₀` is given; the existence of a first
development for data `(ḡ, k̄)` is the other half of Theorem 2.6. The local uniqueness `huniq` (Choquet-Bruhat) is `vacuumLocalUniqueness`. -/
theorem vacuum_jetClass_exists_isUniversalIn (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    (h₀ : IsSmoothSpacelikeDev K N₀) :
    ∃ Q : DataDev (vacuumPreGeometry E) Sig, Q.IsUniversalIn (jetClass N₀) ∧
      ∀ Q' : DataDev (vacuumPreGeometry E) Sig, Q'.IsUniversalIn (jetClass N₀) →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id :=
  jetClass_exists_isUniversalIn isLocalClass_vacuum passesToOpens_vacuum huniq hK h₀

/-- **Theorem 2.7 in vacuum, with the Cauchy surfaces of the paper's proofs**, by timelike curves: two globally hyperbolic vacuum
developments of `Sig` with the same first jet have a common extension. The local uniqueness `huniq` is `vacuumLocalUniqueness`. -/
theorem vacuum_paperDev_exists_common_extension (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂]
    [ConnectedSpace M₂] {s₁ : (vacuumPreGeometry E).Str M₁} {s₂ : (vacuumPreGeometry E).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}
    (h₁ : IsPaperDev K s₁ ι₁) (h₂ : IsPaperDev K s₂ ι₂) (hj : SameJet s₁ ι₁ s₂ ι₂) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsPaperDev K t κ ∧ SameJet s₁ ι₁ t κ ∧
      (∃ f, (vacuumPreGeometry E).IsMor s₁ t ⊤ f ∧ f ∘ ι₁ = κ ∧ Injective f) ∧
      ∃ f, (vacuumPreGeometry E).IsMor s₂ t ⊤ f ∧ f ∘ ι₂ = κ ∧ Injective f :=
  paperDev_exists_common_extension isLocalClass_vacuum passesToOpens_vacuum huniq hK h₁ h₂ hj

/-- **Theorem 2.8 in vacuum, with the Cauchy surfaces of the paper's proofs**, by timelike curves: among the globally hyperbolic
vacuum developments of `Sig` with the first jet of `(M₀, s₀, ι₀)` one is an extension of every other, by a unique map. The local
uniqueness `huniq` is `vacuumLocalUniqueness`. -/
theorem vacuum_paperDev_exists_maximal (huniq : VacuumLocalUniqueness E K) (hK : finrank ℝ K + 1 = finrank ℝ E)
    {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀] {s₀ : (vacuumPreGeometry E).Str M₀} {ι₀ : Sig → M₀}
    (h₀ : IsPaperDev K s₀ ι₀) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsPaperDev K t κ ∧ SameJet s₀ ι₀ t κ ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : (vacuumPreGeometry E).Str M) (ι : Sig → M),
        IsPaperDev K s ι → SameJet s₀ ι₀ s ι → ∃! f : M → Q, (vacuumPreGeometry E).IsMor s t ⊤ f ∧ f ∘ ι = κ :=
  paperDev_exists_maximal isLocalClass_vacuum passesToOpens_vacuum huniq hK h₀

end Data

section Instance

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A flat structure, as a vacuum one. -/
def flatToVacuum {M : Type u} [TopologicalSpace M] (s : (flatPreGeometry F).Str M) : (vacuumPreGeometry (ℝ × F)).Str M :=
  ⟨s.1, by
    letI := s.1.cs; haveI := s.1.man; haveI := s.1.man1
    haveI : IsManifold 𝓘(ℝ, ℝ × F) 3 M := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    exact IsFlatMetric.isRicciFlat (s.1.isCk.of_le (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)) s.2⟩

variable {F}

/-- Minkowski space, as a vacuum development of its causally convex open subset `W ⊇ {t = 0}`. -/
def minkowskiVacuumDev {W : Opens (ℝ × F)} (hW : (minkowskiTime F).causality.CausallyConvexIn (W : Set (ℝ × F)) ⊤)
    (hSW : {z : ℝ × F | z.1 = 0} ⊆ W) : Dev (vacuumPreGeometry (ℝ × F)) (flatToVacuum F (minkowskiOpenStr F W)) where
  carrier := ℝ × F
  str := flatToVacuum F (minkowskiStr F)
  emb := Subtype.val
  isCauchyEmbedding := (minkowskiOpenDev hW hSW).isCauchyEmbedding
  isMor := (minkowskiOpenDev hW hSW).isMor

/-- **An instance**: Minkowski space is the maximal vacuum development of the half-space `{t < a}`, `a > 0`: not only among the flat
ones (`minkowskiHalfSpace_isUniversal`). Local uniqueness in vacuum is a hypothesis here, proved downstream (`minkowski_vacuum_isUniversal_of_uniqueness`). -/
theorem minkowski_vacuum_isUniversal (huniq : VacuumLocalUniqueness (ℝ × F) F) {a : ℝ} (ha : 0 < a) :
    ∃ hS : {z : ℝ × F | z.1 = 0} ⊆ halfSpace F a,
      (minkowskiVacuumDev (halfSpace_causallyConvexIn a) hS).IsUniversal := by
  obtain ⟨hS, -⟩ := minkowskiHalfSpace_isUniversal (F := F) ha
  haveI := minkowskiOpen_connectedSpace (halfSpace_causallyConvexIn (F := F) a) hS
  exact ⟨hS, classDev_isUniversal_of_isGeodesicallyComplete isLocalClass_vacuum passesToOpens_vacuum huniq
    (by simp [finrank_prod, add_comm]) _ (minkowskiStr_isGeodesicallyComplete F)⟩

end Instance

end Lorentz
