import Lorentz.VacuumGeometry.Flat
import Lorentz.VacuumGeometry.FirstJet
import Causal.CBG.InitialData

/-!
# The maximal development of data on a hypersurface, given by a first jet

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Def 2.1, Thm 2.6 (`:403`),
Thm 2.7 (`:411`), Thm 2.8 (`:417`).

The datum is a connected manifold `Sig` with a development `N₀` of it: a globally hyperbolic spacetime of the class with a smooth
embedding `ι₀ : Sig → N₀` onto a spacelike Cauchy surface. In place of `(ḡ, k̄)` one keeps the first jet of the metric
of `N₀` along `ι₀(Sig)`.

* `jetClass N₀`: the developments `(N, ι)` of `Sig` that carry the same first jet as `N₀` along the Cauchy surface.
* `closedUnderExtension_jetClass`, `closedUnderSubDev_jetClass`, `classDataDev_surfaceRigid`: the hypotheses of
  `Causal.CBG.InitialData`. **`SurfaceRigid` holds at every development**, with no hypothesis on `ι`, by Cor 3.2.
* `jetClass_eq_germClass`: two developments with the same first jet have a common sub-development: Theorem 2.6, second
  half, from `LocalUniqueness`. `dataLocalUniqueness_jetClass` is the form of `Causal.CBG.InitialData`.
* `jetClass_exists_common_extension`, `jetClass_exists_isUniversalIn`: **Theorems 2.7 and 2.8 for the developments with the first
  jet of `N₀`.**
* `jetClass_isUniversalIn_iff`: a member of the class is universal as soon as every member has a map to it, as printed.
* `flat_jetClass_exists_isUniversalIn`: the flat case, with no hypothesis on the class. `minkowskiSlice_exists_isUniversalIn`: an
  instance with every hypothesis proved, the slices `x ↦ (0, c x)` of Minkowski space. `minkowskiSliceDev_two_notMem`: the
  class separates the slices `c = 1` and `c = 2`, whose first fundamental forms differ.
* `isUniversalIn_jetClass_of_isGeodesicallyComplete`: a geodesically complete development is the maximal one of its first jet.
  `minkowskiSlice_halfSpace_not_surjective`: the half-space `{t < a}`, `a > 0`, with the slice `{t = 0}`: its maximal
  development is Minkowski space, strictly larger.

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an extension of $M$ and
> $M'$. (Thm 2.7)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same initial data. The GHD
> $\tilde{M}$ is unique up to isometry and is called the maximal globally hyperbolic development (MGHD) of the given initial
> data. (Thm 2.8)

## Hypothesis checklist

| paper | here |
|---|---|
| initial data `(M̄, ḡ, k̄)` | ⚠ the manifold `Sig` and the first jet of one development `N₀` along `ι₀(Sig)`; `(ḡ, k̄)` is not named |
| Theorem 2.6, first half: a GHD exists | ⚠ `N₀` is given |
| Theorem 2.6, second half: a CGHD exists | proved, from the named hypothesis `LocalUniqueness E K P`, which asks one isometry near each point |
| `ι^* g = ḡ`, `ι^* k = k̄` | ⚠ replaced by `SameFirstJet`: the same first jet up to a diffeomorphism `φ` with `φ ∘ ι₀ = ι` |
| `ι` an embedding | `ι₀` smooth and an embedding with `ι₀^* g` positive definite; for the others this follows from `φ` |
| `ι(M̄)` a Cauchy surface | ✓ ETT's, for the causal curves; for a spacelike hypersurface it is the notion of the paper's proofs (`CauchyNotions`), and `VacuumGeometry/TimelikeData` has the theorems with it |
| `M̄` connected | carried |
| `Ric(g) = 0` | ⚠ replaced by the class `P`, with `IsLocalClass`, `PassesToOpens`, `LocalUniqueness` |
| dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`, carried (`IsSmoothSpacelikeDev` contains it); `d = 0` is not excluded |
| « unique up to isometry » | strengthened: up to a unique isometry commuting with the maps from `Sig` |

## SCOPE (disclosed)

* **What is missing to Theorems 2.7 and 2.8 as printed** (for the Ricci-flat metrics see `Lorentz/Ricci/Vacuum.lean`): the
  statement for given `(ḡ, k̄)`, which is in `Lorentz/InitialData.lean`. « The same `(ḡ, k̄)` » is `SameFirstJet` (`sameData_iff_exists_firstJetAgree`,
  `Lorentz/SecondFundamentalForm/Converse.lean`). And, for Theorem 2.8, a first development of `(ḡ, k̄)`, Theorem 2.6, first half, cited. The Cauchy surfaces are not missing: for a spacelike hypersurface ETT's are
  those of the timelike curves (`Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff`), the curves being piecewise smooth.
* In Lean the class is shown to separate two first fundamental forms. That it separates two second fundamental forms is not
  tested by an example; it is in the definition, `FirstJetAgree.fderiv_eq`.
* The spacetimes and `Sig` are in the universe of `E`.
* `N₀`, `ι₀` is a reference development; every member of the class generates the same class (`jetClass_eq_jetClass_of_mem`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {Sig : Type u} [TopologicalSpace Sig]

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem three_le_infty : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

/-- **The developments of `Sig` with the same data as `N₀`**, to first order: a diffeomorphism `φ` between neighbourhoods of the
two Cauchy surfaces, `φ ∘ ι₀ = ι`, identifies the metrics and their first derivatives along `ι₀(Sig)`. -/
def jetClass (N₀ : DataDev (classPreGeometry P) Sig) : Set (DataDev (classPreGeometry P) Sig) :=
  {N | letI := N₀.str.1.cs; haveI := N₀.str.1.man1; letI := N.str.1.cs; haveI := N.str.1.man1
    N₀.str.1.τ.SameFirstJet N.str.1.τ N₀.emb N.emb}

/-- **The Cauchy surface is a smooth spacelike hypersurface**, parametrised by `Sig`: `ι` is smooth and `ι^* g` is positive
definite. -/
def IsSmoothSpacelikeDev (K : Type w) [NormedAddCommGroup K] [NormedSpace ℝ K] [ChartedSpace K Sig]
    (N : DataDev (classPreGeometry P) Sig) : Prop :=
  letI := N.str.1.cs; haveI := N.str.1.man1
  ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ N.emb ∧ N.str.1.g.IsSpacelikeHypersurface K N.emb

theorem self_mem_jetClass (N₀ : DataDev (classPreGeometry P) Sig) : N₀ ∈ jetClass N₀ := by
  letI := N₀.str.1.cs; haveI := N₀.str.1.man1
  exact TimeOrientation.SameFirstJet.refl N₀.str.1.τ N₀.emb

/-- **Every development with the first jet of `N₀` is smooth and spacelike**, `N₀` being so. -/
theorem isSmoothSpacelikeDev_of_mem_jetClass {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [ChartedSpace K Sig]
    {N₀ N : DataDev (classPreGeometry P) Sig} (h₀ : IsSmoothSpacelikeDev K N₀) (hN : N ∈ jetClass N₀) :
    IsSmoothSpacelikeDev K N := by
  letI := N₀.str.1.cs; haveI := N₀.str.1.man1; haveI := N₀.str.1.man
  letI := N.str.1.cs; haveI := N.str.1.man1; haveI := N.str.1.man
  have h₀' : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ N₀.emb ∧ N₀.str.1.g.IsSpacelikeHypersurface K N₀.emb := h₀
  have hv := fun x ↦ TimeOrientation.SameFirstJet.val_mfderiv_eq (K := K) (x := x) hN
    (h₀'.1.mdifferentiable (by simp) x)
  have h1 : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ N.emb := by
    obtain ⟨φ, h1, -, h3, h4, -⟩ := hN
    rw [← h4]
    exact h1.comp_contMDiff h₀'.1 fun x ↦ h3 (mem_range_self x)
  refine ⟨h1, h1.of_le (by simp), N.isEmbedding.injective, h₀'.2.finrank_add_one, fun x v hv0 ↦ ?_⟩
  rw [hv x v v]
  exact h₀'.2.val_pos x v hv0

variable [FiniteDimensional ℝ E]

/-- The class `jetClass N₀` passes along a morphism defined and injective near the Cauchy surface. -/
theorem mem_jetClass_of_isMor {N₀ N N' : DataDev (classPreGeometry P) Sig} (hN : N ∈ jetClass N₀) {W : Opens N.carrier}
    {f : N.carrier → N'.carrier} (hf : (classPreGeometry P).IsMor N.str N'.str W f) (hinj : InjOn f W)
    (hW : range N.emb ⊆ W) (he : f ∘ N.emb = N'.emb) : N' ∈ jetClass N₀ := by
  letI := N₀.str.1.cs; haveI := N₀.str.1.man1; haveI := N₀.str.1.man
  letI := N.str.1.cs; haveI := N.str.1.man1; haveI := N.str.1.man
  letI := N'.str.1.cs; haveI := N'.str.1.man1; haveI := N'.str.1.man
  change N₀.str.1.τ.SameFirstJet N'.str.1.τ N₀.emb N'.emb
  rw [← he]
  exact TimeOrientation.SameFirstJet.comp_isMorOn (τN := N.str.1.τ) hN hf hinj hW

/-- **`SurfaceRigid` holds at every development**: two morphisms near `ι(Sig)` with the same values on `ι(Sig)` agree on a
non-empty open set, from Sbierski's Cor 3.2. Nothing is asked of `ι` but that its image is a Cauchy surface. -/
theorem classDataDev_surfaceRigid [Nonempty Sig] (N₀ : DataDev (classPreGeometry P) Sig) : N₀.SurfaceRigid := by
  intro N' W hW h₁ h₂ hh₁ hh₂ he₁ he₂
  letI := N₀.str.1.cs; haveI := N₀.str.1.man1; haveI := N₀.str.1.man
  letI := N'.str.1.cs; haveI := N'.str.1.man1; haveI := N'.str.1.man
  haveI : IsManifold 𝓘(ℝ, E) 3 N₀.carrier := .of_le (n := ∞) three_le_infty
  haveI : IsManifold 𝓘(ℝ, E) 3 N'.carrier := .of_le (n := ∞) three_le_infty
  exact TimeOrientation.exists_eqOn_of_eqOn_isCauchySurface (τN := N₀.str.1.τ) (τM := N'.str.1.τ) rfl
    (N₀.str.1.isCk.of_le two_le_infty) (N'.str.1.isCk.of_le two_le_infty) (l := ∞) two_le_infty N₀.globallyHyperbolic.1
    N₀.isCauchySurface (range_nonempty _) hW hh₁ hh₂ (by rintro _ ⟨x, rfl⟩; exact congrFun (he₁.trans he₂.symm) x)

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
  (huniq : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
include hloc hopen huniq hK

/-- **An extension of a development with the data of `N₀` has the data of `N₀`.** -/
theorem closedUnderExtension_jetClass (N₀ : DataDev (classPreGeometry P) Sig) : ClosedUnderExtension (jetClass N₀) :=
  fun _ hN _ _ hf ↦ mem_jetClass_of_isMor hN hf.1
    (DataDev.IsMorphism.injective (𝔊 := classGeometry hloc hopen huniq hK) hf).injOn (fun _ _ ↦ trivial) hf.2

/-- **A sub-development of a development with the data of `N₀` has the data of `N₀`.** -/
theorem closedUnderSubDev_jetClass (N₀ : DataDev (classPreGeometry P) Sig) : ClosedUnderSubDev (jetClass N₀) := by
  intro N hN N' f hf
  obtain ⟨g, hg, hgf, hge⟩ := DataDev.IsMorphism.exists_inv (𝔊 := classGeometry hloc hopen huniq hK) hf
  refine mem_jetClass_of_isMor hN hg ?_ ?_ hge
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hxy
    rw [hgf x, hgf y] at hxy
    rw [hxy]
  · rintro _ ⟨x, rfl⟩
    exact ⟨N'.emb x, trivial, congrFun hf.2 x⟩

variable [ConnectedSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {N₀ : DataDev (classPreGeometry P) Sig}
  (h₀ : IsSmoothSpacelikeDev K N₀)
include h₀

/-- **Theorem 2.6, second half, from the local hypothesis**: a development with the first jet of `N₀` along the Cauchy surface
has a common sub-development with `N₀`. -/
theorem hasCommonSubDev_of_mem_jetClass {N : DataDev (classPreGeometry P) Sig} (hN : N ∈ jetClass N₀) :
    N₀.HasCommonSubDev N := by
  let 𝔊 := classGeometry hloc hopen huniq hK
  letI := N₀.str.1.cs; haveI := N₀.str.1.man1; haveI := N₀.str.1.man
  letI := N.str.1.cs; haveI := N.str.1.man1; haveI := N.str.1.man
  obtain ⟨W, f, hW, hWc, hf, hfe⟩ := TimeOrientation.SameFirstJet.exists_isMorOn_nhds (K := K) huniq N₀.str.1.isCk N.str.1.isCk
    N₀.str.2 N.str.2 h₀.1 N₀.isEmbedding h₀.2 N.isEmbedding N₀.globallyHyperbolic N.globallyHyperbolic N₀.isCauchySurface
    N.isCauchySurface hN
  have hS := N₀.isCauchySurface
  have hSW : ((classPreGeometry P).causality N₀.str).IsCauchySurfaceOn W (range N₀.emb) :=
    Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) hS hWc hW
  have hconn : IsConnected (W : Set N₀.carrier) := by
    refine ⟨(range_nonempty N₀.emb).mono hW, ?_⟩
    have h1 := Causal.Causality.isPreconnected_inf N₀.globallyHyperbolic.1
      (Causal.Causality.curvesExtend_of_t1_secondCountable _) hS hSW hSW (by rwa [inf_idem])
      (isPreconnected_range N₀.isEmbedding.continuous)
    rwa [inf_idem] at h1
  exact ⟨DataDev.restrict (𝔊 := 𝔊) N₀ W hW hconn hSW, Subtype.val, f ∘ Subtype.val,
    DataDev.restrict_isMorphism (𝔊 := 𝔊) N₀ W hW hconn hSW, Geometry.IsMor.restrict 𝔊 hf, hfe⟩

/-- **The developments with the first jet of `N₀` are those that share a Cauchy sub-development with `N₀`.** For the developments
of the same `(ḡ, k̄)` the inclusion `⊆` is Theorem 2.6, second half. -/
theorem jetClass_eq_germClass : jetClass N₀ = germClass N₀ := by
  ext N
  refine ⟨hasCommonSubDev_of_mem_jetClass hloc hopen huniq hK h₀, fun ⟨U, a, b, ha, hb⟩ ↦ ?_⟩
  exact closedUnderExtension_jetClass hloc hopen huniq hK N₀ U
    (closedUnderSubDev_jetClass hloc hopen huniq hK N₀ N₀ (self_mem_jetClass N₀) U a ha) N b hb

/-- **The hypothesis `DataLocalUniqueness` of `Causal.CBG.InitialData`**: two developments with the first jet of `N₀` have a
common sub-development with the first jet of `N₀`. -/
theorem dataLocalUniqueness_jetClass : DataLocalUniqueness (jetClass N₀) := by
  rw [jetClass_eq_germClass hloc hopen huniq hK h₀]
  exact dataLocalUniqueness_germClass (𝔊 := classGeometry hloc hopen huniq hK) N₀

/-- The class is generated by any of its members `N`: it is that of the developments sharing a sub-development with `N`. -/
theorem jetClass_eq_of_mem {N : DataDev (classPreGeometry P) Sig} (hN : N ∈ jetClass N₀) :
    jetClass N₀ = germClass N :=
  DataLocalUniqueness.eq_germClass (𝔊 := classGeometry hloc hopen huniq hK)
    (dataLocalUniqueness_jetClass hloc hopen huniq hK h₀) (closedUnderExtension_jetClass hloc hopen huniq hK N₀)
    (closedUnderSubDev_jetClass hloc hopen huniq hK N₀) hN

/-- **The class does not depend on the member chosen**: a member `N` of `jetClass N₀` has the same class. -/
theorem jetClass_eq_jetClass_of_mem {N : DataDev (classPreGeometry P) Sig} (hN : N ∈ jetClass N₀) :
    jetClass N₀ = jetClass N :=
  (jetClass_eq_of_mem hloc hopen huniq hK h₀ hN).trans
    (jetClass_eq_germClass hloc hopen huniq hK (isSmoothSpacelikeDev_of_mem_jetClass h₀ hN)).symm

/-- **Global uniqueness for a first jet** (Sbierski, Theorem 2.7, with the first jet of `N₀` in place of `(ḡ, k̄)`): two
developments with the same data have a common extension, a development with the same data. -/
theorem jetClass_exists_common_extension {N₁ N₂ : DataDev (classPreGeometry P) Sig} (h₁ : N₁ ∈ jetClass N₀)
    (h₂ : N₂ ∈ jetClass N₀) :
    ∃ Q ∈ jetClass N₀, ∃ (f₁ : N₁.carrier → Q.carrier) (f₂ : N₂.carrier → Q.carrier),
      N₁.IsMorphism Q f₁ ∧ N₂.IsMorphism Q f₂ ∧ Injective f₁ ∧ Injective f₂ :=
  exists_common_extension_data (𝔊 := classGeometry hloc hopen huniq hK)
    (dataLocalUniqueness_jetClass hloc hopen huniq hK h₀) (closedUnderExtension_jetClass hloc hopen huniq hK N₀) h₁ h₂

/-- **The maximal globally hyperbolic development of a first jet** (Sbierski, Theorem 2.8, with the first jet of `N₀` in place of
`(ḡ, k̄)`, and with `N₀` for the existence of a development). Among the developments of `Sig` with the data of `N₀`, one, `Q`, is an
extension of every other, by a unique map; two such are isomorphic, by a unique isomorphism commuting with the maps from
`Sig`. -/
theorem jetClass_exists_isUniversalIn :
    ∃ Q : DataDev (classPreGeometry P) Sig, Q.IsUniversalIn (jetClass N₀) ∧
      ∀ Q' : DataDev (classPreGeometry P) Sig, Q'.IsUniversalIn (jetClass N₀) →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id := by
  obtain ⟨Q, hQ⟩ := exists_isUniversalIn (𝔊 := classGeometry hloc hopen huniq hK)
    (dataLocalUniqueness_jetClass hloc hopen huniq hK h₀) (closedUnderExtension_jetClass hloc hopen huniq hK N₀)
    (self_mem_jetClass N₀) (classDataDev_surfaceRigid N₀)
  exact ⟨Q, hQ, fun Q' hQ' ↦ DataDev.IsUniversalIn.existsUnique_iso (𝔊 := classGeometry hloc hopen huniq hK) hQ hQ'⟩

/-- **Universal is « an extension of any other »**, the printed definition, for the developments with the first jet of `N₀`: the
uniqueness of the maps is automatic. -/
theorem jetClass_isUniversalIn_iff {Q : DataDev (classPreGeometry P) Sig} :
    Q.IsUniversalIn (jetClass N₀) ↔ Q.IsMaximalIn (jetClass N₀) := by
  let 𝔊 := classGeometry hloc hopen huniq hK
  refine ⟨fun h ↦ DataDev.IsUniversalIn.isMaximalIn (𝔊 := 𝔊) h, fun h ↦ ?_⟩
  obtain ⟨U, hU, -⟩ := jetClass_exists_isUniversalIn hloc hopen huniq hK h₀
  exact (DataDev.IsMaximalIn.isUniversalIn_iff (𝔊 := 𝔊) h).2
    ((DataDev.IsMaximalIn.isUniversalIn_iff (𝔊 := 𝔊) (DataDev.IsUniversalIn.isMaximalIn (𝔊 := 𝔊) hU)).1 hU)

/-- **A geodesically complete development is the maximal one of its first jet.** -/
theorem isUniversalIn_jetClass_of_isGeodesicallyComplete (hc : N₀.str.1.IsGeodesicallyComplete) :
    N₀.IsUniversalIn (jetClass N₀) :=
  let 𝔊 := classGeometry hloc hopen huniq hK
  isUniversalIn_ofDev (𝔊 := 𝔊)
    (dataLocalUniqueness_jetClass hloc hopen huniq hK h₀) (closedUnderExtension_jetClass hloc hopen huniq hK N₀)
    (self_mem_jetClass N₀) (classDataDev_surfaceRigid N₀)
    (classDev_isUniversal_of_isGeodesicallyComplete hloc hopen huniq hK
      (DataDev.toDev (𝔊 := 𝔊) (DataDev.IsMorphism.id (𝔊 := 𝔊) N₀)) hc)

end Lorentz

/-! ### Flat spacetimes -/

namespace Lorentz

open Causal.CBG

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Sig : Type u} [TopologicalSpace Sig] [ConnectedSpace Sig] [ChartedSpace F Sig] [IsManifold 𝓘(ℝ, F) ∞ Sig]

/-- **The maximal flat development of a first jet**: no hypothesis on local uniqueness. -/
theorem flat_jetClass_exists_isUniversalIn {N₀ : DataDev (flatPreGeometry F) Sig} (h₀ : IsSmoothSpacelikeDev F N₀) :
    ∃ Q : DataDev (flatPreGeometry F) Sig, Q.IsUniversalIn (jetClass N₀) ∧
      ∀ Q' : DataDev (flatPreGeometry F) Sig, Q'.IsUniversalIn (jetClass N₀) →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id :=
  jetClass_exists_isUniversalIn (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F))
    (by simp [finrank_prod, add_comm]) h₀

/-- **An instance**: Minkowski space with the slice `x ↦ (0, c x)`, `c ≠ 0`, is a development of `F`. -/
def minkowskiSliceDev (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {c : ℝ} (hc : c ≠ 0) : DataDev (flatPreGeometry F) F where
  carrier := ℝ × F
  str := minkowskiStr F
  emb x := (0, c • x)
  isEmbedding := (isEmbedding_prodMkRight 0).comp (Homeomorph.smulOfNeZero c hc).isEmbedding
  globallyHyperbolic := minkowskiTime_globallyHyperbolic
  isCauchySurface := by
    have h : range (fun x : F ↦ ((0 : ℝ), c • x)) = {z : ℝ × F | z.1 = 0} := by
      ext ⟨t, x⟩
      refine ⟨fun ⟨y, hy⟩ ↦ (congrArg Prod.fst hy).symm, fun ht ↦ ⟨c⁻¹ • x, ?_⟩⟩
      exact Prod.ext (Eq.symm ht) (smul_inv_smul₀ hc x)
    rw [h]
    exact minkowskiTime_isCauchySurface

omit [FiniteDimensional ℝ F] in
theorem mfderiv_slice (c : ℝ) (x v : F) :
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), c • x)) x v : ℝ × F) = (0, c • v) := by
  rw [mfderiv_eq_fderiv]
  have h : HasFDerivAt (fun x : F ↦ ((0 : ℝ), c • x)) ((0 : F →L[ℝ] ℝ).prod (c • ContinuousLinearMap.id ℝ F)) x :=
    (hasFDerivAt_const (0 : ℝ) x).prodMk ((hasFDerivAt_id x).const_smul c)
  rw [h.fderiv]
  rfl

/-- The slice is a smooth spacelike hypersurface: the hypotheses of `flat_jetClass_exists_isUniversalIn` hold. -/
theorem minkowskiSliceDev_isSmoothSpacelikeDev {c : ℝ} (hc : c ≠ 0) : IsSmoothSpacelikeDev F (minkowskiSliceDev F hc) := by
  have h1 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ∞ fun x : F ↦ ((0 : ℝ), c • x) :=
    (contDiff_const.prodMk (contDiff_id.const_smul c)).contMDiff
  suffices h : (minkowski F).IsSpacelikeHypersurface F fun x : F ↦ ((0 : ℝ), c • x) from ⟨h1, h⟩
  refine ⟨h1.of_le (by simp), (minkowskiSliceDev F hc).isEmbedding.injective, by simp [finrank_prod, add_comm],
    fun x (v : F) hv ↦ ?_⟩
  change 0 < minkowskiForm F (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), c • x)) x v : ℝ × F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), c • x)) x v : ℝ × F)
  rw [mfderiv_slice, minkowskiForm_apply]
  have h2 : 0 < ‖c • (v : F)‖ := norm_pos_iff.2 (smul_ne_zero hc hv)
  simp only [mul_zero, neg_zero, zero_add, real_inner_self_eq_norm_sq]
  positivity

/-- **The class sees the data**: for `F ≠ 0` the slices `x ↦ (0, x)` and `x ↦ (0, 2 x)` of Minkowski space are developments of `F`
with different first fundamental forms, and the second is not in the class of the first. -/
theorem minkowskiSliceDev_two_notMem [Nontrivial F] :
    minkowskiSliceDev F two_ne_zero ∉ jetClass (minkowskiSliceDev F one_ne_zero) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h : (minkowskiTime F).SameFirstJet (minkowskiTime F) (fun x : F ↦ ((0 : ℝ), (1 : ℝ) • x))
    fun x : F ↦ ((0 : ℝ), (2 : ℝ) • x) := h
  have h0 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) ∞ fun x : F ↦ ((0 : ℝ), (1 : ℝ) • x) :=
    (minkowskiSliceDev_isSmoothSpacelikeDev (F := F) one_ne_zero).1
  have h1 := h.val_mfderiv_eq (K := F) (h0.mdifferentiable (by simp) 0) v v
  change minkowskiForm F (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), (2 : ℝ) • x)) 0 v : ℝ × F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), (2 : ℝ) • x)) 0 v : ℝ × F) =
    minkowskiForm F (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), (1 : ℝ) • x)) 0 v : ℝ × F)
    (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun x : F ↦ ((0 : ℝ), (1 : ℝ) • x)) 0 v : ℝ × F) at h1
  rw [mfderiv_slice, mfderiv_slice, minkowskiForm_apply, minkowskiForm_apply] at h1
  simp only [real_inner_self_eq_norm_sq, norm_smul, one_smul, Real.norm_ofNat] at h1
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
  nlinarith

/-- **The maximal flat development of the data of the slice `{t = 0}`**, `Sig = F`: it exists, unique up to a unique
isomorphism; every hypothesis is proved. -/
theorem minkowskiSlice_exists_isUniversalIn {c : ℝ} (hc : c ≠ 0) : ∃ Q : DataDev (flatPreGeometry F) F,
    Q.IsUniversalIn (jetClass (minkowskiSliceDev F hc)) :=
  (flat_jetClass_exists_isUniversalIn (minkowskiSliceDev_isSmoothSpacelikeDev hc)).imp fun _ h ↦ h.1

/-- **A development that is not its own maximal one**: the half-space `{t < a}`, `a > 0`, with the slice `{t = 0}`. Minkowski
space is the maximal flat development of its first jet, and the half-space embeds in it, with image `{t < a}`. -/
theorem minkowskiSlice_halfSpace_not_surjective {a : ℝ} (ha : 0 < a) :
    ∃ N₁ : DataDev (flatPreGeometry F) F, N₁.carrier = halfSpace F a ∧ IsSmoothSpacelikeDev F N₁ ∧
      (minkowskiSliceDev F one_ne_zero).IsUniversalIn (jetClass N₁) ∧
      ∃ f, N₁.IsMorphism (minkowskiSliceDev F one_ne_zero) f ∧ range f = (halfSpace F a : Set (ℝ × F)) ∧ ¬ Surjective f := by
  have hK : finrank ℝ F + 1 = finrank ℝ (ℝ × F) := by simp [finrank_prod, add_comm]
  let 𝔊 := classGeometry (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F)) hK
  let M := minkowskiSliceDev F one_ne_zero
  have hM : IsSmoothSpacelikeDev F M := minkowskiSliceDev_isSmoothSpacelikeDev one_ne_zero
  have hr : range M.emb = {z : ℝ × F | z.1 = 0} := by
    ext ⟨t, x⟩
    exact ⟨fun ⟨y, hy⟩ ↦ (congrArg Prod.fst hy).symm, fun ht ↦ ⟨x, Prod.ext (Eq.symm ht) (one_smul ℝ x)⟩⟩
  have hS : {z : ℝ × F | z.1 = 0} ⊆ halfSpace F a := fun z hz ↦ by
    change z.1 < a; rw [show z.1 = 0 from hz]; exact ha
  have hc := halfSpace_causallyConvexIn (F := F) a
  haveI := minkowskiOpen_connectedSpace hc hS
  let N₁ := DataDev.restrict (𝔊 := 𝔊) M (halfSpace F a) (hr ▸ hS) (isConnected_iff_connectedSpace.2 this) (by
    rw [hr]; exact minkowski_isCauchySurfaceOn_of_causallyConvexIn hc hS)
  have h1 : N₁.IsMorphism M Subtype.val := DataDev.restrict_isMorphism (𝔊 := 𝔊) M _ _ _ _
  have h2 : N₁ ∈ jetClass M := closedUnderSubDev_jetClass (isLocalClass_flat F) (passesToOpens_flat F)
    (localUniqueness_flat (K := F)) hK M M (self_mem_jetClass M) N₁ _ h1
  refine ⟨N₁, rfl, isSmoothSpacelikeDev_of_mem_jetClass hM h2, ?_, Subtype.val, h1, Subtype.range_coe, fun h ↦ ?_⟩
  · rw [← jetClass_eq_jetClass_of_mem (isLocalClass_flat F) (passesToOpens_flat F) (localUniqueness_flat (K := F)) hK hM h2]
    exact isUniversalIn_jetClass_of_isGeodesicallyComplete (isLocalClass_flat F) (passesToOpens_flat F)
      (localUniqueness_flat (K := F)) hK hM (minkowskiStr_isGeodesicallyComplete F)
  · obtain ⟨x, hx⟩ := h ((a, 0) : ℝ × F)
    have h3 : x.1.1 < a := x.2
    have h4 : x.1.1 = a := congrArg Prod.fst hx
    linarith

end Lorentz
