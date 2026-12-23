import Lorentz.CauchyNotions
import Lorentz.VacuumGeometry.JetData

/-!
# The common extension and the maximal development, with the Cauchy surfaces of the paper

Target T-lor-cauchy-notions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Def 2.1 (`:360–367`), Thm 2.7 (`:411`),
Thm 2.8 (`:417`).

`VacuumGeometry/JetData` is for ETT's Cauchy surfaces. Here the Cauchy surfaces, in the hypotheses and in the conclusions, are
met once by every inextendible piecewise smooth **timelike** curve, the notion of the paper's proofs. The two agree for a
spacelike hypersurface (`Lorentz.CauchyNotions`).

* `IsPaperDev K s ι`: `(M, s, ι)` is a development in the sense of Def 2.1, the data `(ḡ, k̄)` and the equation apart.
  `IsPaperDev.toDataDev`, `isPaperDev_of_isSmoothSpacelikeDev`: these are the `DataDev` that are smooth and spacelike.
* `paperDev_exists_common_extension`, `paperDev_exists_maximal`: **Theorems 2.7 and 2.8 for the developments with the same first
  jet**, for a class `P` with local uniqueness.
* `paperDev_maximal_unique`: the maximal development is unique up to a unique isometry commuting with the maps from `Sig`.
* `minkowskiSlice_isPaperDev`: an instance, the slices of Minkowski space, flat.

## Hypothesis checklist

| paper | here |
|---|---|
| `ι` an embedding, `ι^* g = ḡ` Riemannian | ✓ carried: `ι` smooth, a topological embedding, `ι^* g` positive definite |
| `ι(M̄)` a Cauchy surface | ✓ for the inextendible piecewise smooth timelike curves |
| connected, Hausdorff | ✓ carried; second countable is derived |
| the same `(ḡ, k̄)` | ⚠ replaced by the same first jet (`SameJet`), as in `JetData` |
| `Ric(g) = 0` | ⚠ replaced by the class `P`, with `IsLocalClass`, `PassesToOpens`, `LocalUniqueness` |
| Theorem 2.6, first half: a GHD exists | ⚠ one development is given |
| dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`, carried; `d = 0` is not excluded |
| « unique up to isometry » | ✓ `paperDev_maximal_unique`, among the developments that extend every other, as printed |

## SCOPE (disclosed)

* The rest of the SCOPE of `VacuumGeometry/JetData` applies: `(ḡ, k̄)` and Theorem 2.6 are not here, but in `Lorentz/InitialData.lean`. For the Ricci-flat
  class see `Lorentz/Ricci/Vacuum.lean`.
* The maps are smooth, isometric, preserve the time orientation and commute with the maps from `Sig`. They are injective, which is
  stated for the common extension; for the maximal development it is `Causal.CBG.DataDev.IsMorphism.injective`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig]

variable (K) in
/-- **`(M, s, ι)` is a globally hyperbolic development in the sense of the paper**, for the timelike curves: Sbierski's Def 2.1,
the data apart (`TimeOrientation.IsDevelopmentOf` on the whole of `M`). -/
def IsPaperDev {M : Type u} [TopologicalSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M) : Prop :=
  letI := s.1.cs; haveI := s.1.man1; s.1.τ.IsDevelopmentOf K ⊤ ι

/-- The developments `(M, s, ι)` and `(M', s', ι')` have **the same first jet** along `ι(Sig)` and `ι'(Sig)`. -/
def SameJet {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'] (s : (classPreGeometry P).Str M) (ι : Sig → M)
    (s' : (classPreGeometry P).Str M') (ι' : Sig → M') : Prop :=
  letI := s.1.cs; haveI := s.1.man1; letI := s'.1.cs; haveI := s'.1.man1
  s.1.τ.SameFirstJet s'.1.τ ι ι'

variable [IsManifold 𝓘(ℝ, K) ∞ Sig]

theorem IsPaperDev.isCauchySurface {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {s : (classPreGeometry P).Str M} {ι : Sig → M} (h : IsPaperDev K s ι) :
    ((classPreGeometry P).causality s).IsCauchySurface (range ι) := by
  haveI := classPreGeometry_secondCountable s
  letI := s.1.cs; haveI := s.1.man1; haveI := s.1.man
  haveI : IsManifold 𝓘(ℝ, K) 1 Sig := .of_le (n := ∞) (by simp)
  exact TimeOrientation.IsDevelopmentOf.isCauchySurfaceOn (τ := s.1.τ) s.1.isCk h

/-- A development of the paper as a `Causal.CBG.DataDev`. -/
def IsPaperDev.toDataDev {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {s : (classPreGeometry P).Str M} {ι : Sig → M} (h : IsPaperDev K s ι) : DataDev (classPreGeometry P) Sig :=
  haveI := classPreGeometry_secondCountable s
  { carrier := M
    str := s
    emb := ι
    isEmbedding := by
      letI := s.1.cs; haveI := s.1.man1
      exact TimeOrientation.IsDevelopmentOf.isEmbedding (τ := s.1.τ) h
    globallyHyperbolic := by
      letI := s.1.cs; haveI := s.1.man1
      exact Causal.Causality.globallyHyperbolicOn_top.1 (TimeOrientation.IsDevelopmentOf.globallyHyperbolicOn (τ := s.1.τ) h)
    isCauchySurface := h.isCauchySurface }

theorem IsPaperDev.isSmoothSpacelikeDev {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    {s : (classPreGeometry P).Str M} {ι : Sig → M} (h : IsPaperDev K s ι) : IsSmoothSpacelikeDev K h.toDataDev := by
  letI := s.1.cs; haveI := s.1.man1
  exact ⟨TimeOrientation.IsDevelopmentOf.contMDiff (τ := s.1.τ) h,
    TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := s.1.τ) h⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, K) ∞ Sig] in
theorem isPaperDev_of_isSmoothSpacelikeDev {N : DataDev (classPreGeometry P) Sig} (h : IsSmoothSpacelikeDev K N) :
    IsPaperDev K N.str N.emb := by
  letI := N.str.1.cs; haveI := N.str.1.man1
  exact ⟨h.1, N.isEmbedding, h.2, subset_univ _, Causal.Causality.globallyHyperbolicOn_top.2 N.globallyHyperbolic,
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) N.isCauchySurface⟩

variable [FiniteDimensional ℝ K] [ConnectedSpace Sig]
  (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
  (huniq : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
include hloc hopen huniq hK

/-- **Theorem 2.7 for the developments of the paper with the same first jet**, their Cauchy surfaces being read by the inextendible
timelike curves, in the hypotheses and in the conclusion. -/
theorem paperDev_exists_common_extension {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂] {s₁ : (classPreGeometry P).Str M₁}
    {s₂ : (classPreGeometry P).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂} (h₁ : IsPaperDev K s₁ ι₁) (h₂ : IsPaperDev K s₂ ι₂)
    (hj : SameJet s₁ ι₁ s₂ ι₂) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (classPreGeometry P).Str Q) (κ : Sig → Q), IsPaperDev K t κ ∧ SameJet s₁ ι₁ t κ ∧
      (∃ f, (classPreGeometry P).IsMor s₁ t ⊤ f ∧ f ∘ ι₁ = κ ∧ Injective f) ∧
      ∃ f, (classPreGeometry P).IsMor s₂ t ⊤ f ∧ f ∘ ι₂ = κ ∧ Injective f := by
  obtain ⟨Q, hQ, f₁, f₂, a, b, c, d⟩ := jetClass_exists_common_extension hloc hopen huniq hK h₁.isSmoothSpacelikeDev
    (N₁ := h₁.toDataDev) (N₂ := h₂.toDataDev) (self_mem_jetClass _) hj
  exact ⟨Q.carrier, Q.top, Q.t2, Q.conn, Q.sc, Q.str, Q.emb,
    isPaperDev_of_isSmoothSpacelikeDev (isSmoothSpacelikeDev_of_mem_jetClass h₁.isSmoothSpacelikeDev hQ), hQ,
    ⟨f₁, a.1, a.2, c⟩, f₂, b.1, b.2, d⟩

/-- **Theorem 2.8 for the developments of the paper with the first jet of a given one**, `(M₀, s₀, ι₀)`, their Cauchy surfaces being
read by the inextendible timelike curves: one of them, `Q`, is an extension of every other, by a unique map. -/
theorem paperDev_exists_maximal {M₀ : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀]
    {s₀ : (classPreGeometry P).Str M₀} {ι₀ : Sig → M₀} (h₀ : IsPaperDev K s₀ ι₀) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (classPreGeometry P).Str Q) (κ : Sig → Q), IsPaperDev K t κ ∧ SameJet s₀ ι₀ t κ ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M),
        IsPaperDev K s ι → SameJet s₀ ι₀ s ι → ∃! f : M → Q, (classPreGeometry P).IsMor s t ⊤ f ∧ f ∘ ι = κ := by
  obtain ⟨Q, hQ, -⟩ := jetClass_exists_isUniversalIn hloc hopen huniq hK h₀.isSmoothSpacelikeDev
  exact ⟨Q.carrier, Q.top, Q.t2, Q.conn, Q.sc, Q.str, Q.emb,
    isPaperDev_of_isSmoothSpacelikeDev (isSmoothSpacelikeDev_of_mem_jetClass h₀.isSmoothSpacelikeDev hQ.1), hQ.1,
    fun M _ _ _ s ι h hj ↦ hQ.2 h.toDataDev hj⟩

/-- **« Unique up to isometry »** (Theorem 2.8): let `(Q, t, κ)` and `(Q', t', κ')` be developments of the paper with the first jet of
`(M₀, s₀, ι₀)`, each an extension of every other. Then there is exactly one isometry `f : Q → Q'` with `f ∘ κ = κ'`, preserving the
time orientation. The uniqueness of the extension maps is not asked. -/
theorem paperDev_maximal_unique {M₀ Q Q' : Type u} [TopologicalSpace M₀] [T2Space M₀] [ConnectedSpace M₀]
    [TopologicalSpace Q] [T2Space Q] [ConnectedSpace Q] [TopologicalSpace Q'] [T2Space Q'] [ConnectedSpace Q']
    {s₀ : (classPreGeometry P).Str M₀} {ι₀ : Sig → M₀} (h₀ : IsPaperDev K s₀ ι₀)
    {t : (classPreGeometry P).Str Q} {κ : Sig → Q} (h : IsPaperDev K t κ) (hj : SameJet s₀ ι₀ t κ)
    {t' : (classPreGeometry P).Str Q'} {κ' : Sig → Q'} (h' : IsPaperDev K t' κ') (hj' : SameJet s₀ ι₀ t' κ')
    (hQ : ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M),
      IsPaperDev K s ι → SameJet s₀ ι₀ s ι → ∃ f : M → Q, (classPreGeometry P).IsMor s t ⊤ f ∧ f ∘ ι = κ)
    (hQ' : ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M),
      IsPaperDev K s ι → SameJet s₀ ι₀ s ι → ∃ f : M → Q', (classPreGeometry P).IsMor s t' ⊤ f ∧ f ∘ ι = κ') :
    ∃! f : Q → Q', ((classPreGeometry P).IsMor t t' ⊤ f ∧ f ∘ κ = κ') ∧
      ∃ g : Q' → Q, ((classPreGeometry P).IsMor t' t ⊤ g ∧ g ∘ κ' = κ) ∧ g ∘ f = id ∧ f ∘ g = id := by
  have key := fun {D : DataDev (classPreGeometry P) Sig} ↦
    jetClass_isUniversalIn_iff hloc hopen huniq hK h₀.isSmoothSpacelikeDev (Q := D)
  have hsp : ∀ N ∈ jetClass h₀.toDataDev, IsPaperDev K N.str N.emb := fun N hN ↦
    isPaperDev_of_isSmoothSpacelikeDev (isSmoothSpacelikeDev_of_mem_jetClass h₀.isSmoothSpacelikeDev hN)
  exact DataDev.IsUniversalIn.existsUnique_iso (𝔊 := classGeometry hloc hopen huniq hK)
    (M₁ := h.toDataDev) (M₂ := h'.toDataDev)
    (key.2 ⟨hj, fun N hN ↦ hQ N.carrier N.str N.emb (hsp N hN) hN⟩)
    (key.2 ⟨hj', fun N hN ↦ hQ' N.carrier N.str N.emb (hsp N hN) hN⟩)

omit hloc hopen huniq hK in
/-- **An instance**: Minkowski space with the slice `x ↦ (0, c x)`, `c ≠ 0`, in the class of the flat metrics. -/
theorem minkowskiSlice_isPaperDev {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {c : ℝ} (hc : c ≠ 0) : IsPaperDev F (minkowskiSliceDev F hc).str (minkowskiSliceDev F hc).emb :=
  isPaperDev_of_isSmoothSpacelikeDev (minkowskiSliceDev_isSmoothSpacelikeDev hc)

end Lorentz
