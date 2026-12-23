import Lorentz.SecondFundamentalForm
import Lorentz.VacuumGeometry
import Lorentz.Ricci.Vacuum

/-!
# Sbierski's Theorems 2.7 and 2.8 for initial data `(ḡ, k̄)`

Target T-loc-vacuum-initial-data (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591),
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`: initial data (`:353–358`), Defs 2.1–2.3 (`:360`, `:369`, `:374`), Theorems 2.6
(`:403`), 2.7 (`:411`), 2.8 (`:417`).

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD. (Thm 2.6)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an extension of $M$ and
> $M'$. (Thm 2.7)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same initial data. The GHD
> $\tilde{M}$ is unique up to isometry and is called the maximal globally hyperbolic development (MGHD) of the given initial
> data. (Thm 2.8)

* `InitialData K Sig`: a smooth Riemannian metric `ḡ` and a smooth symmetric tensor field `k̄` on `Sig`, given on `Sig` with no
  spacetime. `Metric.IsSpacelikeHypersurface.initialData`: those induced on a hypersurface.
* `IsGHD D s ι`: `(M, s, ι)` is a globally hyperbolic development of `D`, Def 2.1. `IsExtensionOf`: Def 2.2. `IsMaximalGHD`.
* `CommonDevelopment E K P`: **Theorem 2.6, second half, as printed**, for a class `P` of metrics; `VacuumCommonDevelopment E K` for
  `Ric = 0`, a theorem, `vacuumCommonDevelopment` (`Lorentz/VacuumUniqueness/Local.lean`). `commonDevelopment_iff_localUniqueness`: it is equivalent to
  `LocalUniqueness E K P`, the hypothesis of the restart.
* `vacuum_ghd_exists_common_extension`: **Theorem 2.7.** `vacuum_ghd_exists_isMaximalGHD`: **Theorem 2.8, for data that have a
  development.** `ghd_exists_common_extension`, `ghd_exists_isMaximalGHD`: the same for a class `P`.
* `dataClass_eq_jetClass`: the class of the developments of `D` is the class of the first jet of any one of them.
  `dataClass_closedUnderExtension`, `dataClass_dataLocalUniqueness`: the hypotheses of `Causal.CBG.InitialData`; `SurfaceRigid` is
  `classDataDev_surfaceRigid`.
* `minkowski_isGHD`, `minkowski_isMaximalGHD`: an instance, the flat data `(F, ⟨·, ·⟩, 0)`. `minkowski_not_isGHD`: not of data with
  `k̄ ≠ 0`. `commonDevelopment_flat`: for the flat metrics
  the hypothesis is a theorem.

## Hypothesis checklist

| paper | here |
|---|---|
| `Ric(g) = 0` | ✓ carried: `IsRicciFlat` |
| Theorem 2.6, second half (Choquet-Bruhat) | `VacuumCommonDevelopment E K`, a hypothesis here, proved in `Lorentz/VacuumUniqueness/Local.lean` |
| Theorem 2.6, first half: the data have a GHD | ⚠ a hypothesis of Theorem 2.8, on the given data only; from the printed statement in `Lorentz/Constraints/Development.lean` |
| `ḡ` Riemannian, `k̄` symmetric, smooth | ✓ carried, in `InitialData` |
| the constraint equations | ⚠ weakened: not asked. Data with a vacuum development satisfy them, `IsGHD.satisfiesVacuumConstraints` (`Lorentz/Constraints/`) |
| `ι^* g = ḡ`, `ι^* k = k̄`, for the future normal | ✓ carried; `k(v, w) = g(∇_v N, w)`, the paper gives no sign |
| `ι` an embedding, `ι(M̄)` a Cauchy surface | ✓ carried; for the inextendible piecewise smooth timelike curves |
| `M`, `M̄` connected; `M` Hausdorff, time oriented | ✓ carried; second countability is derived |
| dimension `d + 1`, `d ≥ 1` | ⚠ `d = 0` is not excluded |
| « unique up to isometry » | ✓ the isometry preserves the time orientation, commutes with the embeddings, and is unique |

## SCOPE (disclosed)

* **Theorem 2.6 is a hypothesis here.** Its second half is proved in `Lorentz/VacuumUniqueness/`; its first half is cited: for data satisfying the constraints
  it gives the development that Theorem 2.8 takes as a hypothesis. The constraint equations, Theorem 2.6 as printed (`VacuumLocalTheory`) and Theorem 2.8 from it are in
  `Lorentz/Constraints/`.
* `IsGHD` does not contain « Hausdorff » and « connected », which are instance arguments of the theorems.
* The spacetimes and `Sig` are in the universe of `E`.
* OQ-183 (an embedding, or a unique one) does not matter here: the maps are unique
  (`IsMaximalGHD.isUniversalIn`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u v w

/-! ### Initial data -/

/-- **Initial data** `(Sig, ḡ, k̄)` (Sbierski 1309.7591, `Maximal_GHD2.tex:353–358`), the constraint equations apart, which are
`InitialData.SatisfiesVacuumConstraints` (`Lorentz/Constraints/Tensor.lean`): a smooth
Riemannian metric and a smooth symmetric 2-covariant tensor field on the manifold `Sig`, modelled on `K`. No spacetime enters. -/
structure InitialData (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K] (Sig : Type v) [TopologicalSpace Sig]
    [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] where
  /-- The Riemannian metric `ḡ`. -/
  metric : ContMDiffRiemannianMetric 𝓘(ℝ, K) ∞ K (fun x : Sig ↦ TangentSpace 𝓘(ℝ, K) x)
  /-- The tensor field `k̄`. -/
  second : ∀ x : Sig, TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ
  second_symm : ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x), second x v w = second x w v
  contMDiff_second : ContMDiff 𝓘(ℝ, K) (𝓘(ℝ, K).prod 𝓘(ℝ, K →L[ℝ] K →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (K →L[ℝ] K →L[ℝ] ℝ)
      (E := fun x : Sig ↦ TangentSpace 𝓘(ℝ, K) x →L[ℝ] TangentSpace 𝓘(ℝ, K) x →L[ℝ] ℝ) x (second x))

section Hypersurface

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {Sig : Type v} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
  {g : Metric E M} {ι : Sig → M}

/-- **The data induced on a smooth spacelike hypersurface**: `(ι^* g, ι^* k)`, for the future unit normal. -/
def Metric.IsSpacelikeHypersurface.initialData [FiniteDimensional ℝ K] (h : g.IsSpacelikeHypersurface K ι)
    (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι) : InitialData K Sig where
  metric := h.inducedMetric hg hι
  second := h.secondFundamentalForm τ
  second_symm x v w := by
    have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
    haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
    haveI : IsManifold 𝓘(ℝ, K) 2 Sig := .of_le h2i
    exact h.secondFundamentalForm_symm τ (hg.of_le (by simp)) (hι.of_le h2i) x v w
  contMDiff_second := h.contMDiff_secondFundamentalForm τ (m := ∞) (k := ∞) (by rfl) hg hι

/-- **A spacetime with a connected Cauchy surface is connected**: every point is on a timelike curve that meets it. -/
theorem TimeOrientation.IsTimelikeCauchyOn.connectedSpace [T2Space M] {τ : TimeOrientation g} (hg : g.IsCkMetric ∞)
    {S : Set M} (hS : τ.IsTimelikeCauchyOn ∞ ⊤ S) (hc : IsConnected S) : ConnectedSpace M := by
  obtain ⟨p₀, hp₀⟩ := hc.1
  have key : ∀ p q : M, τ.causality.le ⊤ p q → ∃ T : Set M, p ∈ T ∧ q ∈ T ∧ IsPreconnected T := fun p q h ↦ by
    obtain ⟨c, hc, h0, h1⟩ := (τ.causality_causallyArcConnected ⊤ le_rfl p q).1.1 h
    exact ⟨c '' Icc 0 1, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩,
      isPreconnected_Icc.image c (Causal.CurveOn.continuousOn τ.causality.isRelFamily_le hc)⟩
  have h1 : IsPreconnected (univ : Set M) := by
    refine isPreconnected_of_forall p₀ fun x _ ↦ ?_
    have h2 : ∃ σ ∈ S, ∃ T : Set M, σ ∈ T ∧ x ∈ T ∧ IsPreconnected T := by
      rcases hS.mem_or (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl) hg x with h | ⟨σ, hσ, h⟩ | ⟨σ, hσ, h⟩
      · exact ⟨x, h, {x}, rfl, rfl, isPreconnected_singleton⟩
      · exact ⟨σ, hσ, key _ _ (τ.causality.le_of_lt h)⟩
      · obtain ⟨T, a, b, c⟩ := key _ _ (τ.causality.le_of_lt h)
        exact ⟨σ, hσ, T, b, a, c⟩
    obtain ⟨σ, hσ, T, hσT, hxT, hT⟩ := h2
    exact ⟨S ∪ T, subset_univ _, .inl hp₀, .inr hxT, hc.2.union σ hσ hσT hT⟩
  exact { isPreconnected_univ := h1, toNonempty := ⟨p₀⟩ }

end Hypersurface

/-! ### The developments of initial data -/

section Developments

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig]

/-- **`(M, s, ι)` is a globally hyperbolic development of the initial data `D = (Sig, ḡ, k̄)`** (Sbierski's Def 2.1,
`Maximal_GHD2.tex:360–367`), for the metrics of a class `P`: `ι` is a smooth embedding onto a Cauchy surface of the globally
hyperbolic `M`, `ι^* g = ḡ`, and `ι^* k = k̄`, `k` the second fundamental form for the future unit normal,
`k(v, w) = g(∇_v N, w)`. That `M` is connected and Hausdorff is asked where this is used. -/
structure IsGHD (D : InitialData K Sig) {M : Type u} [TopologicalSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M) :
    Prop where
  isPaperDev : IsPaperDev K s ι
  induced_eq : letI := s.1.cs; haveI := s.1.man1; ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
    s.1.g.val (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) = D.metric.inner x v w
  second_eq : letI := s.1.cs; haveI := s.1.man1; ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
    (TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := s.1.τ) isPaperDev).secondFundamentalForm s.1.τ x v w =
      D.second x v w

/-- **`(M', s', ι')` is an extension of `(M, s, ι)`** (Sbierski's Def 2.2, `Maximal_GHD2.tex:369`): there is a smooth isometric
embedding `f : M → M'` that preserves the time orientation, with `f ∘ ι = ι'`. -/
def IsExtensionOf {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'] (s' : (classPreGeometry P).Str M')
    (ι' : Sig → M') (s : (classPreGeometry P).Str M) (ι : Sig → M) : Prop :=
  ∃ f : M → M', (classPreGeometry P).IsMor s s' ⊤ f ∧ Injective f ∧ f ∘ ι = ι'

/-- **`(M, s, ι)` is a maximal globally hyperbolic development of `D`** (Sbierski, Thm 2.8, `Maximal_GHD2.tex:417`): a
development that is an extension of any other one of the same initial data. -/
def IsMaximalGHD (D : InitialData K Sig) {M : Type u} [TopologicalSpace M] (s : (classPreGeometry P).Str M) (ι : Sig → M) :
    Prop :=
  IsGHD D s ι ∧ ∀ (M' : Type u) [TopologicalSpace M'] [T2Space M'] [ConnectedSpace M'] (s' : (classPreGeometry P).Str M')
    (ι' : Sig → M'), IsGHD D s' ι' → IsExtensionOf s ι s' ι'

/-- The class of the developments of `D`, for `Causal.CBG.InitialData`. -/
def dataClass (P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop)
    (D : InitialData K Sig) : Set (DataDev (classPreGeometry P) Sig) := {N | IsGHD D N.str N.emb}

variable (E K) in
/-- **Theorem 2.6 of Sbierski, second half, as printed** (`Maximal_GHD2.tex:403–408`; Choquet-Bruhat 1952), for a class `P` of
metrics: « for any two GHDs of the same initial data, there exists a CGHD », a development of which both are extensions. The
constraint equations and `d ≥ 1` are not asked; for `Ric = 0` and `d ≥ 1` this adds nothing, since the data of a vacuum
development satisfy the constraints (`vacuumLocalTheory_iff`, `Lorentz/Constraints/Development.lean`). A proposition; for `Ric = 0` it is a theorem,
`vacuumCommonDevelopment`, and for the flat metrics `commonDevelopment_flat`. -/
def CommonDevelopment (P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) : Prop :=
  ∀ {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
    [ConnectedSpace Sig] (D : InitialData K Sig) {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁]
    [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂] (s₁ : (classPreGeometry P).Str M₁)
    (s₂ : (classPreGeometry P).Str M₂) (ι₁ : Sig → M₁) (ι₂ : Sig → M₂), IsGHD D s₁ ι₁ → IsGHD D s₂ ι₂ →
    ∃ (U : Type u) (_ : TopologicalSpace U) (_ : T2Space U) (_ : ConnectedSpace U) (t : (classPreGeometry P).Str U)
      (κ : Sig → U), IsGHD D t κ ∧ IsExtensionOf s₁ ι₁ t κ ∧ IsExtensionOf s₂ ι₂ t κ

variable [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : InitialData K Sig}
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂]
  {s₁ : (classPreGeometry P).Str M₁} {s₂ : (classPreGeometry P).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}

section Jet

variable [ConnectedSpace Sig]

omit [ConnectedSpace M₁] [ConnectedSpace M₂] in
/-- **Two developments of the same `(ḡ, k̄)` have the same first jet.** -/
theorem IsGHD.sameJet (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) : SameJet s₁ ι₁ s₂ ι₂ := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁.isPaperDev
  have a₂ : s₂.1.τ.IsDevelopmentOf K ⊤ ι₂ := h₂.isPaperDev
  exact exists_firstJetAgree_of_sameData_of_connected a₁.isSpacelikeHypersurface s₁.1.τ a₂.isSpacelikeHypersurface s₂.1.τ
    s₁.1.isCk s₂.1.isCk a₁.contMDiff a₂.contMDiff a₁.isEmbedding a₂.isEmbedding
    fun x ↦ ⟨fun v w ↦ (h₂.induced_eq x v w).trans (h₁.induced_eq x v w).symm,
      fun v w ↦ (h₂.second_eq x v w).trans (h₁.second_eq x v w).symm⟩

omit [ConnectedSpace M₁] [ConnectedSpace M₂] in
/-- **A development with the first jet of a development of `(ḡ, k̄)` is a development of `(ḡ, k̄)`.** -/
theorem IsGHD.of_sameJet (h₁ : IsGHD D s₁ ι₁) (h₂ : IsPaperDev K s₂ ι₂) (hj : SameJet s₁ ι₁ s₂ ι₂) : IsGHD D s₂ ι₂ := by
  letI := s₁.1.cs; haveI := s₁.1.man1; haveI := s₁.1.man; letI := s₂.1.cs; haveI := s₂.1.man1; haveI := s₂.1.man
  have a₁ : s₁.1.τ.IsDevelopmentOf K ⊤ ι₁ := h₁.isPaperDev
  have a₂ : s₂.1.τ.IsDevelopmentOf K ⊤ ι₂ := h₂
  have h := (sameData_iff_exists_firstJetAgree a₁.isSpacelikeHypersurface s₁.1.τ a₂.isSpacelikeHypersurface s₂.1.τ
    s₁.1.isCk s₂.1.isCk a₁.contMDiff a₂.contMDiff a₁.isEmbedding a₂.isEmbedding).2 hj
  exact ⟨h₂, fun x v w ↦ ((h x).induced_eq v w).trans (h₁.induced_eq x v w),
    fun x v w ↦ ((h x).second_eq v w).trans (h₁.second_eq x v w)⟩

omit [ConnectedSpace M₂] [T2Space M₂] [TopologicalSpace M₂] in
/-- **The class of the developments of `(ḡ, k̄)` is the class of the first jet of any one of them.** -/
theorem dataClass_eq_jetClass (h₁ : IsGHD D s₁ ι₁) : dataClass P D = jetClass h₁.isPaperDev.toDataDev := by
  ext N
  exact ⟨fun hN ↦ h₁.sameJet hN, fun hN ↦ h₁.of_sameJet
    (isPaperDev_of_isSmoothSpacelikeDev (isSmoothSpacelikeDev_of_mem_jetClass h₁.isPaperDev.isSmoothSpacelikeDev hN)) hN⟩

end Jet

/-! ### Theorem 2.6 as printed gives, and follows from, `LocalUniqueness` -/

/-- An open development `A ⊆ M` of a hypersurface with the data `D`, as a development of `D` by the manifold `A`. -/
theorem isGHD_restrict {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hopen : PassesToOpens.{u, u} ∞ ∞ P) {g : Metric E M} (hg : g.IsCkMetric ∞) (hP : P M g) {τ : TimeOrientation g}
    {A : Opens M} {ι : Sig → M} (h : τ.IsDevelopmentOf K A ι)
    (h₁ : ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      g.val (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) = D.metric.inner x v w)
    (h₂ : ∀ (x : Sig) (v w : TangentSpace 𝓘(ℝ, K) x),
      h.isSpacelikeHypersurface.secondFundamentalForm τ x v w = D.second x v w) :
    IsGHD (P := P) D (M := A)
      ⟨{ g := g.restrict A, isCk := hg.restrict A, τ := τ.restrict A }, hopen g hg hP A⟩
      (fun x ↦ ⟨ι x, h.range_subset (mem_range_self x)⟩) := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  let κ : Sig → A := fun x ↦ ⟨ι x, h.range_subset (mem_range_self x)⟩
  have hκ : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ κ := fun x ↦ contMDiffAt_opens_val_comp_iff.1 (h.contMDiff x)
  have hd : ∀ x (v : K), diffAt E K ι x v = diffAt E K κ x v := fun x v ↦
    mfderiv_opens_val_comp (hκ.mdifferentiable (by simp) x) v
  have hs : (g.restrict A).IsSpacelikeHypersurface K κ := by
    refine ⟨hκ.of_le (by simp), fun x y hxy ↦ h.isEmbedding.injective (congrArg Subtype.val hxy),
      h.isSpacelikeHypersurface.finrank_add_one, fun x v hv ↦ ?_⟩
    change 0 < g.form (ι x) (diffAt E K κ x v) (diffAt E K κ x v)
    rw [← hd]
    exact h.isSpacelikeHypersurface.val_pos x v hv
  have hr : (Subtype.val ⁻¹' range ι : Set A) = range κ := by
    ext y
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩⟩
  have hdev : (τ.restrict A).IsDevelopmentOf K ⊤ κ := by
    refine ⟨hκ, h.isEmbedding.codRestrict _ _, hs, subset_univ _, ?_, ?_⟩
    · rw [Causal.Causality.globallyHyperbolicOn_top, TimeOrientation.restrict_causality]
      exact Causal.Causality.globallyHyperbolic_toSubtype h.globallyHyperbolicOn
    · rw [← hr]; exact h.isTimelikeCauchyOn.restrict (by simp)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, K) 2 Sig := .of_le h2i
  have hdata : ∀ x, hs.SameDataAt (τ.restrict A) h.isSpacelikeHypersurface τ x := fun x ↦
    hs.sameDataAt_of_isMorOn (τ.restrict A) h.isSpacelikeHypersurface τ ((hg.restrict A).of_le (by simp))
      (hg.of_le (by simp)) (hκ.of_le h2i) (h.contMDiff.of_le h2i) h2i (O := ⊤) (.val τ ∞ (by simp) A ⊤) trivial .rfl
  exact ⟨hdev, fun x v w ↦ ((hdata x).induced_eq v w).symm.trans (h₁ x v w),
    fun x v w ↦ ((hdata x).second_eq v w).symm.trans (h₂ x v w)⟩

/-- **Theorem 2.6 as printed implies `LocalUniqueness`**, the hypothesis of the restart: `A` and `B` are, as manifolds, connected
and developments of the same data. -/
theorem CommonDevelopment.localUniqueness [FiniteDimensional ℝ K] (hopen : PassesToOpens.{u, u} ∞ ∞ P)
    (hP : CommonDevelopment.{u, w} E K P) : LocalUniqueness.{u, u, w} E K P := by
  refine localUniqueness_iff_ofData.2 ?_
  intro M N Sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN hgM hgN hPM hPN τM τN A B ι ι' h h' hdata x
  haveI : IsManifold 𝓘(ℝ, K) 1 Sig := .of_le (n := ∞) (by simp)
  let D : InitialData K Sig := h.isSpacelikeHypersurface.initialData τM hgM h.contMDiff
  have a := isGHD_restrict (D := D) hopen hgM hPM h (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl
  have a' := isGHD_restrict (D := D) hopen hgN hPN h' (fun x ↦ (hdata x).induced_eq)
    fun x ↦ (hdata x).second_eq
  have hconn : ConnectedSpace A := TimeOrientation.IsTimelikeCauchyOn.connectedSpace (τ := τM.restrict A) (hgM.restrict A)
    (TimeOrientation.IsDevelopmentOf.isTimelikeCauchyOn (τ := τM.restrict A) a.isPaperDev)
    (isConnected_range (TimeOrientation.IsDevelopmentOf.isEmbedding (τ := τM.restrict A) a.isPaperDev).continuous)
  have hconn' : ConnectedSpace B := TimeOrientation.IsTimelikeCauchyOn.connectedSpace (τ := τN.restrict B) (hgN.restrict B)
    (TimeOrientation.IsDevelopmentOf.isTimelikeCauchyOn (τ := τN.restrict B) a'.isPaperDev)
    (isConnected_range (TimeOrientation.IsDevelopmentOf.isEmbedding (τ := τN.restrict B) a'.isPaperDev).continuous)
  obtain ⟨U, _, _, _, t, κ, -, ⟨f, hf, hfi, hfκ⟩, ⟨f', hf', -, hfκ'⟩⟩ := hP D _ _ _ _ a a'
  letI := t.1.cs; haveI := t.1.man1; haveI := t.1.man
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have b : t.1.τ.IsMorOn τM ∞ ⊤ (Subtype.val ∘ f) := (TimeOrientation.IsMorOn.corestrict_iff hi).1 hf
  have b' : t.1.τ.IsMorOn τN ∞ ⊤ (Subtype.val ∘ f') := (TimeOrientation.IsMorOn.corestrict_iff hi).1 hf'
  have hbi : Injective (Subtype.val ∘ f) := Subtype.val_injective.comp hfi
  have hbκ : ∀ y, (Subtype.val ∘ f) (κ y) = ι y := fun y ↦ congrArg Subtype.val (congrFun hfκ y)
  have hbκ' : ∀ y, (Subtype.val ∘ f') (κ y) = ι' y := fun y ↦ congrArg Subtype.val (congrFun hfκ' y)
  refine ⟨(b.isEMorphismOn rfl hi).imageOpens ⊤ le_rfl, (Subtype.val ∘ f') ∘ invFunOn (Subtype.val ∘ f) (⊤ : Opens U),
    ⟨κ x, trivial, hbκ x⟩, b'.comp hi (b.inv rfl hi hbi.injOn) fun _ _ ↦ trivial, fun y _ ↦ ?_⟩
  have h1 : invFunOn (Subtype.val ∘ f) (⊤ : Opens U) (ι y) = κ y := by
    rw [← hbκ y]
    exact hbi.injOn.leftInvOn_invFunOn (show κ y ∈ ((⊤ : Opens U) : Set U) from trivial)
  change (Subtype.val ∘ f') (invFunOn (Subtype.val ∘ f) (⊤ : Opens U) (ι y)) = ι' y
  rw [h1, hbκ']

section Main

variable [FiniteDimensional ℝ K] [ConnectedSpace Sig]

/-- **`LocalUniqueness` implies Theorem 2.6 as printed**, for a class that is local, kept by isometries and passes to open
subsets. -/
theorem LocalUniqueness.commonDevelopment (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
    (huniq : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E) : CommonDevelopment.{u, w} E K P := by
  intro Sig _ _ _ _ _ D M₁ M₂ _ _ _ _ _ _ s₁ s₂ ι₁ ι₂ h₁ h₂
  have hs := h₁.isPaperDev.isSmoothSpacelikeDev
  have hj : h₂.isPaperDev.toDataDev ∈ jetClass h₁.isPaperDev.toDataDev := h₁.sameJet h₂
  obtain ⟨U, f₁, f₂, a₁, a₂⟩ := hasCommonSubDev_of_mem_jetClass hloc hopen huniq hK hs hj
  have hU : U ∈ dataClass P D := by
    rw [dataClass_eq_jetClass h₁]
    exact closedUnderSubDev_jetClass hloc hopen huniq hK _ _ (self_mem_jetClass _) U f₁ a₁
  exact ⟨U.carrier, U.top, U.t2, U.conn, U.str, U.emb, hU,
    ⟨f₁, a₁.1, DataDev.IsMorphism.injective (𝔊 := classGeometry hloc hopen huniq hK) a₁, a₁.2⟩,
    ⟨f₂, a₂.1, DataDev.IsMorphism.injective (𝔊 := classGeometry hloc hopen huniq hK) a₂, a₂.2⟩⟩

/-- **The hypothesis, in its two forms**: Theorem 2.6, second half, as printed, on `(ḡ, k̄)`, and `LocalUniqueness`, near one
point and on the first jets. -/
theorem commonDevelopment_iff_localUniqueness (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
    (hK : finrank ℝ K + 1 = finrank ℝ E) : CommonDevelopment.{u, w} E K P ↔ LocalUniqueness.{u, u, w} E K P :=
  ⟨fun h ↦ h.localUniqueness hopen, fun h ↦ h.commonDevelopment hloc hopen hK⟩

end Main

/-! ### The theorems -/

section Theorems

variable [ConnectedSpace Sig] (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
  (huniq : CommonDevelopment.{u, w} E K P)
include hloc hopen huniq

/-- **Theorem 2.7 for a class of metrics**: two developments of the same initial data have a common extension, a development of
these data. -/
theorem ghd_exists_common_extension (h₁ : IsGHD D s₁ ι₁) (h₂ : IsGHD D s₂ ι₂) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (classPreGeometry P).Str Q) (κ : Sig → Q), IsGHD D t κ ∧ IsExtensionOf t κ s₁ ι₁ ∧ IsExtensionOf t κ s₂ ι₂ := by
  letI := s₁.1.cs; haveI := s₁.1.man1
  have hs := TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := s₁.1.τ) h₁.isPaperDev
  haveI := hs.finiteDimensional_model
  obtain ⟨Q, a, b, c, d, t, κ, hQ, hj, ⟨f₁, e₁, e₂, e₃⟩, ⟨f₂, k₁, k₂, k₃⟩⟩ := paperDev_exists_common_extension hloc hopen
    (huniq.localUniqueness hopen) hs.finrank_add_one h₁.isPaperDev h₂.isPaperDev (h₁.sameJet h₂)
  exact ⟨Q, a, b, c, d, t, κ, h₁.of_sameJet hQ hj, ⟨f₁, e₁, e₃, e₂⟩, ⟨f₂, k₁, k₃, k₂⟩⟩

omit [T2Space M₂] [ConnectedSpace M₂] [TopologicalSpace M₂] in
/-- The maps into a maximal development are unique. -/
theorem IsMaximalGHD.isUniversalIn {Q : Type u} [TopologicalSpace Q] [T2Space Q] [ConnectedSpace Q]
    {t : (classPreGeometry P).Str Q} {κ : Sig → Q} (h : IsMaximalGHD D t κ) :
    h.1.isPaperDev.toDataDev.IsUniversalIn (dataClass P D) := by
  letI := t.1.cs; haveI := t.1.man1
  have hs := TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := t.1.τ) h.1.isPaperDev
  haveI := hs.finiteDimensional_model
  rw [dataClass_eq_jetClass h.1]
  refine (jetClass_isUniversalIn_iff hloc hopen (huniq.localUniqueness hopen) hs.finrank_add_one
    h.1.isPaperDev.isSmoothSpacelikeDev).2 ⟨self_mem_jetClass _, fun N hN ↦ ?_⟩
  rw [← dataClass_eq_jetClass h.1] at hN
  obtain ⟨f, a, -, b⟩ := h.2 N.carrier N.str N.emb hN
  exact ⟨f, a, b⟩

/-- **Theorem 2.8 for a class of metrics**: if the initial data `D` have a development, they have a maximal one, an extension of
any other. It is unique up to isometry: a second one is the image of the first by an isometry `Φ` that preserves the time
orientation and commutes with the embeddings of `Sig`, and `Φ` is unique. -/
theorem ghd_exists_isMaximalGHD (h₁ : IsGHD D s₁ ι₁) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (classPreGeometry P).Str Q) (κ : Sig → Q), IsMaximalGHD D t κ ∧
      ∀ (Q' : Type u) [TopologicalSpace Q'] [T2Space Q'] [ConnectedSpace Q'] (t' : (classPreGeometry P).Str Q')
        (κ' : Sig → Q'), IsMaximalGHD D t' κ' → ∃! Φ : Q → Q', ((classPreGeometry P).IsMor t t' ⊤ Φ ∧ Φ ∘ κ = κ') ∧
          ∃ Ψ : Q' → Q, ((classPreGeometry P).IsMor t' t ⊤ Ψ ∧ Ψ ∘ κ' = κ) ∧ Ψ ∘ Φ = id ∧ Φ ∘ Ψ = id := by
  letI := s₁.1.cs; haveI := s₁.1.man1
  have hs := TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := s₁.1.τ) h₁.isPaperDev
  haveI := hs.finiteDimensional_model
  have hlu : LocalUniqueness.{u, u, w} E K P := huniq.localUniqueness hopen
  obtain ⟨Q, hQ, hQ'⟩ := jetClass_exists_isUniversalIn hloc hopen hlu hs.finrank_add_one h₁.isPaperDev.isSmoothSpacelikeDev
  rw [← dataClass_eq_jetClass h₁] at hQ hQ'
  refine ⟨Q.carrier, Q.top, Q.t2, Q.conn, Q.sc, Q.str, Q.emb, ⟨hQ.1, fun M' _ _ _ s' ι' h' ↦ ?_⟩, fun Q' _ _ _ t' κ' h' ↦ ?_⟩
  · obtain ⟨f, hf, -⟩ := hQ.2 h'.isPaperDev.toDataDev h'
    exact ⟨f, hf.1, DataDev.IsMorphism.injective (𝔊 := classGeometry hloc hopen hlu hs.finrank_add_one) hf, hf.2⟩
  · exact hQ' h'.1.isPaperDev.toDataDev (h'.isUniversalIn hloc hopen huniq)

/-- **The class of the developments of `D` is closed under extension**, a hypothesis of `Causal.CBG.InitialData`. -/
theorem dataClass_closedUnderExtension : ClosedUnderExtension (dataClass P D) := by
  intro N hN N' f hf
  letI := N.str.1.cs; haveI := N.str.1.man1
  have hN' : IsGHD D N.str N.emb := hN
  have hs := TimeOrientation.IsDevelopmentOf.isSpacelikeHypersurface (τ := N.str.1.τ) hN'.isPaperDev
  haveI := hs.finiteDimensional_model
  rw [dataClass_eq_jetClass hN'] at hN ⊢
  exact closedUnderExtension_jetClass hloc hopen (huniq.localUniqueness hopen) hs.finrank_add_one _ N hN N' f hf

omit hloc hopen in
/-- **The class of the developments of `D` has local uniqueness** in the sense of `Causal.CBG.InitialData`. -/
theorem dataClass_dataLocalUniqueness : DataLocalUniqueness (dataClass P D) := by
  intro N₁ hN₁ N₂ hN₂
  obtain ⟨U, _, _, _, t, κ, hU, ⟨f₁, a₁, -, b₁⟩, ⟨f₂, a₂, -, b₂⟩⟩ := huniq D N₁.str N₂.str N₁.emb N₂.emb hN₁ hN₂
  exact ⟨hU.isPaperDev.toDataDev, hU, f₁, f₂, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩

end Theorems

end Developments

/-! ### Vacuum -/

section Vacuum

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **Theorem 2.6 of Sbierski, second half, for the vacuum equation `Ric = 0`** (Choquet-Bruhat 1952): any two globally hyperbolic vacuum developments of the
same initial data `(ḡ, k̄)` have a common one. A proposition, proved downstream: `vacuumCommonDevelopment` (`Lorentz/VacuumUniqueness/Local.lean`). -/
def VacuumCommonDevelopment : Prop := CommonDevelopment.{u, w} E K (fun M _ _ _ g ↦ IsRicciFlat M g)

variable {E K}

private theorem hlocV : IsLocalClass.{u, u} (E := E) ∞ ∞ (fun M _ _ _ g ↦ IsRicciFlat M g) :=
  isLocalClass_isRicciFlat (show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
    (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)

private theorem hopenV : PassesToOpens.{u, u} (E := E) ∞ ∞ (fun M _ _ _ g ↦ IsRicciFlat M g) :=
  passesToOpens_isRicciFlat (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)

/-- `VacuumCommonDevelopment` is equivalent to `VacuumLocalUniqueness`, the hypothesis of `Ricci/Vacuum`. -/
theorem vacuumCommonDevelopment_iff [FiniteDimensional ℝ K] (hK : finrank ℝ K + 1 = finrank ℝ E) :
    VacuumCommonDevelopment E K ↔ VacuumLocalUniqueness E K :=
  commonDevelopment_iff_localUniqueness hlocV hopenV hK

variable {Sig : Type u} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) 1 Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig]
  [ConnectedSpace Sig] {D : InitialData K Sig}
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [ConnectedSpace M₁] [TopologicalSpace M₂] [T2Space M₂] [ConnectedSpace M₂]
  {s₁ : (vacuumPreGeometry E).Str M₁} {s₂ : (vacuumPreGeometry E).Str M₂} {ι₁ : Sig → M₁} {ι₂ : Sig → M₂}

/-- **Global uniqueness** (Sbierski 1309.7591, Theorem 2.7, `Maximal_GHD2.tex:411`): given two globally hyperbolic vacuum
developments of the same initial data `D = (Sig, ḡ, k̄)`, there is one that is an extension of both. The hypothesis `huniq`,
Theorem 2.6, second half (Choquet-Bruhat), is `vacuumCommonDevelopment`. -/
theorem vacuum_ghd_exists_common_extension (huniq : VacuumCommonDevelopment E K) (h₁ : IsGHD D s₁ ι₁)
    (h₂ : IsGHD D s₂ ι₂) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsGHD D t κ ∧ IsExtensionOf t κ s₁ ι₁ ∧ IsExtensionOf t κ s₂ ι₂ :=
  ghd_exists_common_extension hlocV hopenV huniq h₁ h₂

/-- **Existence of the maximal globally hyperbolic development** (Sbierski 1309.7591, Theorem 2.8, `Maximal_GHD2.tex:417`): initial
data `D = (Sig, ḡ, k̄)` that have a globally hyperbolic vacuum development have one that is an extension of any other, unique up to
an isometry commuting with the embeddings of `Sig`, itself unique. The two halves of Theorem 2.6 are hypotheses: `huniq`, for
all data, which is `vacuumCommonDevelopment`, and `h₁`, the existence of one development, for `D` only. -/
theorem vacuum_ghd_exists_isMaximalGHD (huniq : VacuumCommonDevelopment E K) (h₁ : IsGHD D s₁ ι₁) :
    ∃ (Q : Type u) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : ConnectedSpace Q) (_ : SecondCountableTopology Q)
      (t : (vacuumPreGeometry E).Str Q) (κ : Sig → Q), IsMaximalGHD D t κ ∧
      ∀ (Q' : Type u) [TopologicalSpace Q'] [T2Space Q'] [ConnectedSpace Q'] (t' : (vacuumPreGeometry E).Str Q')
        (κ' : Sig → Q'), IsMaximalGHD D t' κ' → ∃! Φ : Q → Q', ((vacuumPreGeometry E).IsMor t t' ⊤ Φ ∧ Φ ∘ κ = κ') ∧
          ∃ Ψ : Q' → Q, ((vacuumPreGeometry E).IsMor t' t ⊤ Ψ ∧ Ψ ∘ κ' = κ) ∧ Ψ ∘ Φ = id ∧ Φ ∘ Ψ = id :=
  ghd_exists_isMaximalGHD hlocV hopenV huniq h₁

end Vacuum

/-! ### An instance -/

section Instance

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The flat data** on `F`: `ḡ` the inner product (`flatData_metric`), `k̄ = 0`. -/
def flatData : InitialData F F where
  metric := (minkowski_slice_isSpacelikeHypersurface F).inducedMetric (minkowski_isCkMetric F ∞)
    (graphMap (0 : F)).contDiff.contMDiff
  second _ := 0
  second_symm _ _ _ := rfl
  contMDiff_second := contMDiff_form (B := fun _ ↦ 0) contDiff_const

theorem flatData_metric (x v w : F) : (flatData F).metric.inner x v w = inner ℝ v w := minkowski_slice_inner x v w

/-- **Minkowski space with the slice `{t = 0}` is a vacuum development of the flat data**: the hypotheses of the theorems are met. -/
theorem minkowski_isGHD : IsGHD (flatData F) (flatToVacuum F (minkowskiStr F)) (graphMap (0 : F)) := by
  have hdev : (minkowskiTime F).IsDevelopmentOf F ⊤ (graphMap (0 : F)) :=
    ⟨(graphMap (0 : F)).contDiff.contMDiff,
      .of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (graphMap (0 : F)).continuous,
      minkowski_slice_isSpacelikeHypersurface F, subset_univ _,
      Causal.Causality.globallyHyperbolicOn_top.2 minkowskiTime_globallyHyperbolic, by
        rw [range_graphMap_zero]
        exact TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) minkowskiTime_isCauchySurface⟩
  exact ⟨hdev, fun _ _ _ ↦ rfl, fun x v w ↦ minkowski_graph_secondFundamentalForm (by simp) x v w⟩

variable {F}

/-- **The condition on `k̄` counts**: Minkowski space with the slice `{t = 0}` is not a development of data with `k̄ ≠ 0`. -/
theorem minkowski_not_isGHD {D : InitialData F F} {x v w : F} (hD : D.second x v w ≠ 0) :
    ¬ IsGHD D (flatToVacuum F (minkowskiStr F)) (graphMap (0 : F)) := fun h ↦
  hD ((h.second_eq x v w).symm.trans ((minkowski_isGHD F).second_eq x v w))

/-- **Minkowski space is the maximal globally hyperbolic vacuum development of the flat data, under Theorem 2.6, second half.** Without
hypothesis, on the printed definitions: `minkowskiGHD_isMGHD_of_uniqueness`. -/
theorem minkowski_isMaximalGHD (huniq : VacuumCommonDevelopment (ℝ × F) F) :
    IsMaximalGHD (flatData F) (flatToVacuum F (minkowskiStr F)) (graphMap (0 : F)) := by
  have h := minkowski_isGHD F
  have hK : finrank ℝ F + 1 = finrank ℝ (ℝ × F) := by simp [finrank_prod, add_comm]
  have hlu : VacuumLocalUniqueness (ℝ × F) F := CommonDevelopment.localUniqueness hopenV huniq
  have h1 := isUniversalIn_jetClass_of_isGeodesicallyComplete hlocV hopenV hlu hK h.isPaperDev.isSmoothSpacelikeDev
    (minkowskiStr_isGeodesicallyComplete F)
  refine ⟨h, fun M' _ _ _ s' ι' h' ↦ ?_⟩
  obtain ⟨f, hf, -⟩ := h1.2 h'.isPaperDev.toDataDev (h.sameJet h')
  exact ⟨f, hf.1, DataDev.IsMorphism.injective (𝔊 := classGeometry hlocV hopenV hlu hK) hf, hf.2⟩

/-- The form of Theorem 2.6 on `(ḡ, k̄)` holds for the flat metrics, with no cited hypothesis. -/
theorem commonDevelopment_flat : CommonDevelopment.{u, u} (ℝ × F) F (fun M _ _ _ g ↦ IsFlatMetric F M g) :=
  LocalUniqueness.commonDevelopment (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F))
    (by simp [finrank_prod, add_comm])

end Instance

end Lorentz
