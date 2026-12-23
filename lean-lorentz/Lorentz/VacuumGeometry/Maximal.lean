import Lorentz.VacuumGeometry.Geometry

/-!
# The maximal globally hyperbolic development of a spacetime of a class with local uniqueness

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Source: Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591),
`papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`, Defs 2.1, 2.2 and Theorems 2.7, 2.8 (`:411–420`), here **for the
developments of a spacetime `M₀`, not of initial data `(ḡ, k̄)`**.

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an extension of $M$ and
> $M'$. (Thm 2.7)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same initial data. The GHD
> $\tilde{M}$ is unique up to isometry and is called the maximal globally hyperbolic development (MGHD) of the given initial
> data. (Thm 2.8)

* `classDev_exists_common_extension`: two developments of `M₀` have a common extension (Theorem 2.7 over `M₀`).
* `classDev_exists_isUniversal`: **`M₀` has a maximal globally hyperbolic development, unique up to a unique isometry**
  (Theorem 2.8 over `M₀`).
* `classDev_isUniversal_iff`: `Q` is universal as soon as every development of `M₀` has a map to it: the printed definition of
  the MGHD, with the developments of `M₀` in place of the GHDs of the data. So the uniqueness above is among all the developments
  of `M₀` that extend every other.
* `classDev_isMorphism_isOpenEmbedding`: a morphism of developments is an isometric embedding onto an open set, as Def 2.2
  asks of an extension.

## The words of the paper

A **development** of `M₀`, `Causal.CBG.Dev (classPreGeometry P) s₀`, is a connected Hausdorff second countable
globally hyperbolic spacetime `N` of the class `P` with an injective isometric map `M₀ → N` preserving the time orientation,
which carries a Cauchy surface of `M₀` onto a Cauchy surface of `N`. When `M₀` has a smooth spacelike Cauchy surface, `N` is a GHD
of the data that `M₀` induces on it; `M₀` takes the place of `(M̄, ḡ, k̄)`, and the map `M₀ → N` that of `ι : M̄ → N`.

`N'` is an **extension** of `N` when there is `f : N → N'` with `N.IsMorphism N' f`: `f` is smooth, isometric, preserves the
time orientation, and commutes with the maps from `M₀` (« `ψ ∘ ι = ι'` », Def 2.2). That `f` is an embedding is a theorem.

`Q` is **universal**, `Q.IsUniversal`, when every development `N` of `M₀` has exactly one such map `N → Q`. The existence of
the map says that `Q` is « an extension of any other GHD », here of any other development of `M₀`. The uniqueness of
the map is not printed in Thm 2.8; it follows from the existence (`classDev_isMorphism_eq`, `classDev_isUniversal_iff`), by
rigidity, since two such maps agree on the image of `M₀`.

## Hypothesis checklist

| paper | here |
|---|---|
| initial data `(M̄, ḡ, k̄)` with the constraint equations | ⚠ replaced by a globally hyperbolic spacetime `M₀` of the class, with a Cauchy surface |
| `Ric(g) = 0` | the class `P` |
| Theorem 2.6, existence of a GHD | not used: `M₀` is given |
| Theorem 2.6, local uniqueness | `LocalUniqueness E K P`, a named hypothesis |
| the equation is kept by isometries (`:392`) and by restriction to an open set (`:501`), and is local (`:765`) | `IsLocalClass`, `PassesToOpens`, named hypotheses |
| connected, time oriented | carried |
| second countable | carried by the developments; ⚠ weakened for `M₀`: proved from the metric (Geroch) |
| a GHD has dimension `d + 1`, `d ≥ 1` | `dim K + 1 = dim E`; `d = 0` is not excluded |
| « unique up to isometry » | strengthened: up to a unique isometry commuting with the maps from `M₀` |

## SCOPE (disclosed)

* **These are not Theorems 2.7 and 2.8 as printed.** Two developments of the same `(ḡ, k̄)` are developments of one `M₀` only
  after Theorem 2.6. `VacuumGeometry/JetData` has a form with a first jet on a hypersurface, `Lorentz/InitialData.lean` one with
  `(ḡ, k̄)`.
* « Cauchy surface » is ETT's: met exactly once by every inextensible causal curve. The paper gives no definition; its proofs
  use the inextendible timelike curves, which asks less of the surface (`nullStep_not_isCauchySurface`). For a
  spacelike hypersurface, as `ι(M̄)` is in Def 2.1, the two agree (`Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff`). Here
  the Cauchy surface of `M₀` is any set. OQ-184 is open.
* `LocalUniqueness` is a hypothesis. It is proved for `Ric = 0` (`vacuumLocalUniqueness`, `Lorentz/VacuumUniqueness/Local.lean`) and for the flat
  metrics (`localUniqueness_flat`); the theorems without it are in `VacuumGeometry/Flat`.
* The developments are the smooth ones, in the universe of `M₀`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  {M₀ : Type u} [TopologicalSpace M₀] {s₀ : (classPreGeometry P).Str M₀}

/-- **An extension is an embedding onto an open set**: Sbierski's Lemma 3.3 and the remark after it. Def 2.2 asks an isometric
embedding; an isometric map commuting with the maps from `M₀` is one. Nothing is asked of
the class `P`. -/
theorem classDev_isMorphism_isOpenEmbedding {N N' : Causal.CBG.Dev (classPreGeometry P) s₀}
    {f : N.carrier → N'.carrier} (hf : N.IsMorphism N' f) : IsOpenEmbedding f := by
  have hE := classPreGeometry_isEMorphismOn hf.1
  have hc : Continuous f := by
    have := hE.continuousOn; rwa [Opens.coe_top, continuousOn_univ] at this
  refine .of_continuous_injective_isOpenMap hc ?_ fun V hV ↦ hE.isOpen_image ⟨V, hV⟩ le_top
  -- Lemma 3.3: `f` is injective on the Cauchy surface of `N`, and sends it to an acausal set
  have hGN := N.isCauchyEmbedding.globallyHyperbolic_target
  have hGN' := N'.isCauchyEmbedding.globallyHyperbolic_target
  obtain ⟨T, hTc, hT⟩ := (classPreGeometry_a2Facts N.str hGN).timeFunction
  obtain ⟨S, hS, -⟩ := N.isCauchyEmbedding.exists_cauchy
  have himg : f '' (N.emb '' S) = N'.emb '' S := by rw [← image_comp, hf.2]
  refine Causal.CBG.injective_of_injOn_cauchy hE hTc hT (N.isCauchyEmbedding.isCauchySurface_image hS) ?_ ?_ hGN'.1
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hab
    rw [N'.isCauchyEmbedding.injective ((congrFun hf.2 a).symm.trans (hab.trans (congrFun hf.2 b)))]
  · rw [himg]
    exact (N'.isCauchyEmbedding.isCauchySurface_image hS).isAcausal_of_t1_secondCountable
      (classPreGeometry_a2Facts N'.str hGN').causallyArcConnected

/-- **Two morphisms between the same developments are equal**: they agree on the open image of `M₀`, and morphisms are rigid
(Sbierski's Lemma 3.1). Nothing is asked of the class `P`. -/
theorem classDev_isMorphism_eq [Nonempty M₀] {N N' : Causal.CBG.Dev (classPreGeometry P) s₀}
    {f f' : N.carrier → N'.carrier} (hf : N.IsMorphism N' f) (hf' : N.IsMorphism N' f') : f = f' := by
  letI := N.str.1.cs; haveI := N.str.1.man1; haveI := N.str.1.man
  letI := N'.str.1.cs; haveI := N'.str.1.man1; haveI := N'.str.1.man
  have h2 : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h3 : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 3 N.carrier := .of_le h3
  haveI : IsManifold 𝓘(ℝ, E) 3 N'.carrier := .of_le h3
  have hr := TimeOrientation.isRigidFor rfl (N.str.1.isCk.of_le h2) (N'.str.1.isCk.of_le h2) N.str.1.τ N'.str.1.τ h2
  refine funext fun z ↦ hr ⊤ (by rw [Opens.coe_top]; exact isConnected_univ) f f' hf.1 hf'.1
    ((classPreGeometry_isEMorphismOn N.isMor).imageOpens ⊤ le_rfl) le_top
    ⟨N.emb (Classical.arbitrary M₀), Classical.arbitrary M₀, trivial, rfl⟩ ?_ (show z ∈ (⊤ : Opens N.carrier) from trivial)
  rintro _ ⟨x, -, rfl⟩
  exact (congrFun hf.2 x).trans (congrFun hf'.2 x).symm

/-- **Universal is « an extension of any other »**, the printed definition of the maximal development, here among the
developments of `M₀`: the uniqueness of the maps is automatic. -/
theorem classDev_isUniversal_iff [Nonempty M₀] {Q : Causal.CBG.Dev (classPreGeometry P) s₀} :
    Q.IsUniversal ↔ ∀ N : Causal.CBG.Dev (classPreGeometry P) s₀, ∃ f : N.carrier → Q.carrier, N.IsMorphism Q f :=
  ⟨fun h N ↦ (h N).exists, fun h N ↦ (h N).imp fun _ hf ↦ ⟨hf, fun _ hg ↦ classDev_isMorphism_eq hg hf⟩⟩

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  (hloc : IsLocalClass.{u, u} ∞ ∞ P) (hopen : PassesToOpens.{u, u} ∞ ∞ P)
  (huniq : LocalUniqueness.{u, u, w} E K P) (hK : finrank ℝ K + 1 = finrank ℝ E)
include hloc hopen huniq hK

/-- **Global uniqueness, over a spacetime** (Sbierski, Theorem 2.7, for the developments of `M₀`): two globally hyperbolic
developments `N₁`, `N₂` of a connected spacetime `M₀` of the class have a common extension `Q`, and `N₁`, `N₂` embed in it. -/
theorem classDev_exists_common_extension [T2Space M₀] [ConnectedSpace M₀]
    (N₁ N₂ : Causal.CBG.Dev (classPreGeometry P) s₀) :
    ∃ (Q : Causal.CBG.Dev (classPreGeometry P) s₀) (f₁ : N₁.carrier → Q.carrier) (f₂ : N₂.carrier → Q.carrier),
      N₁.IsMorphism Q f₁ ∧ N₂.IsMorphism Q f₂ ∧ IsOpenEmbedding f₁ ∧ IsOpenEmbedding f₂ := by
  haveI : SecondCountableTopology M₀ := classPreGeometry_secondCountable s₀
  obtain ⟨Q, f₁, f₂, h₁, h₂, -, -⟩ :=
    Causal.CBG.exists_common_extension (𝔊 := classGeometry hloc hopen huniq hK) N₁ N₂
  exact ⟨Q, f₁, f₂, h₁, h₂, classDev_isMorphism_isOpenEmbedding h₁,
    classDev_isMorphism_isOpenEmbedding h₂⟩

/-- **The maximal globally hyperbolic development of a spacetime** (Sbierski, Theorem 2.8, for the developments of `M₀`).
`M₀` is a connected Hausdorff globally hyperbolic spacetime, smooth, of a class `P` with local uniqueness, and it has a
Cauchy surface. Then it has a development `Q` that is an extension of every development of `M₀`, by a unique map. Between two
such developments there is exactly one isomorphism commuting with the maps from `M₀`. -/
theorem classDev_exists_isUniversal [T2Space M₀] [ConnectedSpace M₀]
    (hG : ((classPreGeometry P).causality s₀).GloballyHyperbolic) {S : Set M₀}
    (hS : ((classPreGeometry P).causality s₀).IsCauchySurface S) :
    ∃ Q : Causal.CBG.Dev (classPreGeometry P) s₀, Q.IsUniversal ∧
      ∀ Q' : Causal.CBG.Dev (classPreGeometry P) s₀, Q'.IsUniversal →
        ∃! f : Q.carrier → Q'.carrier, Q.IsMorphism Q' f ∧
          ∃ g : Q'.carrier → Q.carrier, Q'.IsMorphism Q g ∧ g ∘ f = id ∧ f ∘ g = id := by
  haveI : SecondCountableTopology M₀ := classPreGeometry_secondCountable s₀
  obtain ⟨Q, hQ⟩ := Causal.CBG.cbg (𝔊 := classGeometry hloc hopen huniq hK) s₀ hG hS
  exact ⟨Q, hQ, fun Q' hQ' ↦ hQ.existsUnique_iso (𝔊 := classGeometry hloc hopen huniq hK) hQ'⟩

end Lorentz
