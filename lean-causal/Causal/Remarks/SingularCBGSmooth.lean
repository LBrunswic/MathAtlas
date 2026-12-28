import Causal.Remarks.SingularSmooth.Morphism
import Causal.SmoothSplit.Transverse
import Causal.Remarks.SingularCBG
import Causal.Remarks.SingularSplit

/-!
# The maximal Cauchy extension in the smooth category

Programme target T-loc-singular-cbg-smooth (layer 3, `E_{≥0}`). No label of ETT is certified; cited: `theo:CBG` — `ETT.tex:1884`. The smooth splitting is that of `Causal.Remarks.SingularSplit`.

**The smooth structure at the singular lines is a choice.** The flat structure of the regular part does not determine it (`SingularSmooth.exists_two_smooth_structures`). The cylindrical one, `(t, r e^{2πiθ/κ})` on `E_κ` and
`(τ, r e^{iθ})` on `E₀`, is `AxisChange.refl`; the others considered are given by an `AxisChange` `h`. The same choice is made on `M₀` and on its extensions.

| | what | choices `h` |
|---|---|---|
| `CauchyExtension.isLocalDiffeomorph_emb` | the embedding `M₀ → M` is an analytic diffeomorphism onto an open set | all |
| `CauchyExtension.IsHom.isLocalDiffeomorph` | so is every morphism of Cauchy extensions | all |
| `CauchyExtension.existsUnique_diffeomorph` | two maximal extensions are related by one analytic diffeomorphism over `M₀`, and one only | all |
| `CauchyExtension.exists_diffeomorph_base` | an extension `M` is diffeomorphic to `Σ₀ × ℝ`, `Σ₀` a level of a smooth Cauchy time function of `M₀`, and `ψ (x, 0)` is the image of `x` | cylindrical |
| `CauchyExtension.exists_diffeomorph_base_carrier` | `M₀` is diffeomorphic to `M`, by a map which is the embedding on `Σ₀` | cylindrical |
| `exists_maximal_smooth` | all this for the maximal extension, and a smooth Cauchy time function of it | |

**Why `Σ₀` can be taken in `M₀`.** The complete flow of `M` is future causal and parallel to the singular lines. These vectors are carried by the morphisms (`isFutureParallel_mfderiv`), so the time function of `M₀` increases along the flow at the points of `Σ₀`:
the flow is transverse to the image of `Σ₀`. The time at which an orbit meets it is then smooth, by the implicit function theorem (`Causal.SmoothSplit.Transverse`). That each orbit meets it once is the Cauchy property.

**`M₀` and `M` are diffeomorphic, and `M` is larger.** There is no contradiction: both are `Σ₀ × ℝ`, as `]0, 1[` and `ℝ` are diffeomorphic. The diffeomorphism is not an `E_{≥0}`-morphism when `M₀ → M` is not onto, by rigidity (by hand), and nothing is
said of the causal orders. An instance, with massive and BTZ lines: `Causal.Remarks.SingularCBGSmooth.Example`.

## SCOPE (disclosed)

* The diffeomorphism `M₀ → M` is not the embedding, unless this is onto. Nothing is said of the singular lines under it: the splittings used keep them (`SingularSplit`), but the statement does not say it.
* `Σ₀` is a level of a smooth function which increases on the causal cones. A smooth spacelike Cauchy surface given alone is not treated.
* It is not claimed that `M` has a smooth Cauchy time function of which the image of `Σ₀` is a level. The time `t` of `ψ` increases along the flow only, not on all the causal cones.
* The splittings are of class `C^∞`, for the cylindrical structure only: the smooth time functions of the library are for it. The morphisms are analytic, for every choice.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w z

namespace SingularCBG

open SingularRigid SingularGeneral SingularSmooth SingularCone SmoothSplit

/-! ### Vectors carried by an a.e. isomorphism chart -/

section Vectors

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]

/-- **An `E_{≥0}`-morphism carries future causal vectors, parallel to the singular lines, to such vectors.** -/
theorem isFutureParallel_mfderiv (hM : SFALocal.MassACovered M) (hN : SFALocal.MassACovered N) (h : AxisChange) {σ : OpenPartialHomeomorph M N}
    (hσ : IsAEChart (Flat.isom 2) (Minkowski 2) σ) {x : M} (hx : x ∈ σ.source) :
    letI := smoothStructure hM h; letI := smoothStructure hN h
    ∀ v : TangentSpace 𝓘(ℝ, ℝ × ℂ) x, IsFutureParallel h x v → IsFutureParallel h (σ x) (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) σ x v) := by
  letI := smoothStructure hM h; letI := smoothStructure hN h
  haveI := isManifold_smoothStructure hM h; haveI := isManifold_smoothStructure hN h
  intro v hv
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) σ x :=
    ((contMDiffOn_of_isAEChart hM hN h hσ x hx).contMDiffAt (σ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have hat : ∀ {a : OpenPartialHomeomorph N (ℝ × ℂ)}, a ∈ smoothAtlas N h → σ x ∈ a.source → MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) a (σ x) := fun ha hxa ↦
    (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℝ × ℂ)) (n := ω) (smoothAtlas_subset_maxAtlas hN h ω ha) hxa).mdifferentiableAt (by simp)
  refine ⟨fun e he hxe ↦ ?_, fun hxs o f hf hxf ↦ ?_⟩
  · have h1 := hv.1 _ (hσ.trans_chart_mem_aeAtlas he) (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxe⟩)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Minkowski 2) (σ.trans e) x = _ := mfderiv_comp (g := e) (f := σ) x (mdifferentiableAt_flat (h := h) rfl he hxe) hd
    rw [h4] at h1
    exact h1
  · have hxs' : x ∈ Sing (Flat.isom 2) (Minkowski 2) M := fun h' ↦ hxs ((hσ.mem_reg_iff hx).1 h')
    have h1 := hv.2 hxs' o _ (hσ.trans hf) (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxf⟩)
    have ho := ((mem_sing_model_iff o (f (σ x))).1 fun h' ↦ hxs ((hf.mem_reg_iff hxf).2 h')).1
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (modelChart h (σ.trans f)) x = _ :=
      mfderiv_comp (g := modelChart h f) (f := σ) x (hat (Or.inr ⟨o, f, ho, hf, rfl⟩) (by rwa [modelChart_source])) hd
    rw [h4] at h1
    exact h1

end Vectors

variable {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}

namespace CauchyExtension

variable (E : CauchyExtension.{u, v} C₀)

/-- The smooth structure of a Cauchy extension, for a choice `h` of the coordinates at the singular lines. -/
abbrev smooth (h : AxisChange) : ChartedSpace (ℝ × ℂ) E.carrier := smoothStructure (massCovered_Ici.1 E.covered) h

/-- The smooth structure of `M₀`, for the same choice. -/
abbrev _root_.Causal.SingularCBG.smoothBase (h₀ : IsMassSpacetime (Ici 0) C₀) (h : AxisChange) : ChartedSpace (ℝ × ℂ) M₀ := smoothStructure (massCovered_Ici.1 h₀.covered) h

/-- **The embedding of `M₀` is an analytic diffeomorphism onto its open image.** -/
theorem isLocalDiffeomorph_emb (h₀ : IsMassSpacetime (Ici 0) C₀) (h : AxisChange) :
    letI := smoothBase h₀ h; letI := E.smooth h
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω E.emb ∧ IsOpenEmbedding E.emb :=
  have he := E.isCauchy.isOpenEmbedding h₀.covered E.covered
  ⟨isLocalDiffeomorph_of_isAEMorphism _ _ h E.isCauchy.isAEMorphism he.isLocalHomeomorph, he⟩

variable {E}

/-- **A morphism of Cauchy extensions is an analytic diffeomorphism onto its open image.** -/
theorem IsHom.isLocalDiffeomorph {E' : CauchyExtension.{u, w} C₀} {f : E.carrier → E'.carrier} (hf : E.IsHom E' f) (h₀ : IsMassSpacetime (Ici 0) C₀) (h : AxisChange) :
    letI := E.smooth h; letI := E'.smooth h
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω f ∧ IsOpenEmbedding f :=
  have he := isOpenEmbedding_of_injective E.covered E'.covered hf.1 (hf.injective h₀)
  ⟨isLocalDiffeomorph_of_isAEMorphism _ _ h hf.1 he.isLocalHomeomorph, he⟩

/-- **The maximal Cauchy extension is unique up to a unique diffeomorphism over `M₀`**, analytic. It is unique among all the maps over `M₀` which are `E_{≥0}`-morphisms. -/
theorem existsUnique_diffeomorph {E' : CauchyExtension.{u, w} C₀} (h₀ : IsMassSpacetime (Ici 0) C₀) (hE : E.IsMaximal.{u, v, z}) (hE' : E'.IsMaximal.{u, w, z}) (h : AxisChange) :
    letI := E.smooth h; letI := E'.smooth h
    ∃! e : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) E.carrier E'.carrier ω, E.IsHom E' e ∧ E'.IsHom E e.symm := by
  letI := E.smooth h; letI := E'.smooth h
  obtain ⟨e, he, -⟩ := ((hE.univ h₀).isUniversal h₀).existsUnique_homeomorph h₀ ((hE'.univ h₀).isUniversal h₀)
  refine ⟨diffeomorphOfIsAEMorphism _ _ h e he.1.1, he, fun k hk ↦ ?_⟩
  exact Diffeomorph.ext fun x ↦ congrFun (hk.1.unique h₀ he.1) x

/-! ### The splitting of an extension over a Cauchy surface of `M₀` -/

/-- **A Cauchy extension is `Σ₀ × ℝ`, `Σ₀` a smooth Cauchy surface of `M₀`.** `T₀` is a smooth Cauchy time function of `M₀`, `Σ₀` a level of it. There is a diffeomorphism `ψ : Σ₀ × ℝ → M`, with `ψ (x, 0)` the image of `x`; its lines are inextensible causal
curves; and the image of `Σ₀` is a Cauchy surface of `M`. -/
theorem exists_diffeomorph_base (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    letI := smoothBase h₀ AxisChange.refl; letI := E.smooth AxisChange.refl
    haveI := isManifold_infty (massCovered_Ici.1 h₀.covered) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M₀ := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T₀ : M₀ → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T₀ → (∀ x, IncAt (singularField M₀) T₀ x) → ∀ s, C₀.IsCauchySurface (T₀ ⁻¹' {s}) →
      E.causality.IsCauchySurface (E.emb '' (T₀ ⁻¹' {s})) ∧
      ∃ hS : HasSlices ℂ T₀ s, letI := levelStructure hS
        ∃ ψ : Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ((T₀ ⁻¹' {s} : Set M₀) × ℝ) E.carrier ∞,
          (∀ x : (T₀ ⁻¹' {s} : Set M₀), ψ (x, 0) = E.emb x) ∧ ∀ x : (T₀ ⁻¹' {s} : Set M₀), E.causality.Inextensible ⊤ univ fun t ↦ ψ (x, t) := by
  have hcov₀ := massCovered_Ici.1 h₀.covered
  have hcov := massCovered_Ici.1 E.covered
  letI := smoothBase h₀ AxisChange.refl; letI := E.smooth AxisChange.refl
  haveI := isManifold_infty hcov₀ AxisChange.refl
  haveI := isManifold_infty hcov AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M₀ := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 E.carrier := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI := E.secondCountable h₀; haveI := h₀.connected
  intro T₀ hT hinc s hs
  have hSE : E.causality.IsCauchySurface (E.emb '' (T₀ ⁻¹' {s})) := ((isMassCauchyEmbedding_iff_forall h₀ (E.isMassSpacetime h₀)).1 E.isCauchy).2.2.2.2 _ hs
  have hS : HasSlices ℂ T₀ s := fun x _ ↦ by
    obtain ⟨b, hb, hxb, h1, -⟩ := SingularSmoothTime.exists_chart_fst_eq_time hcov₀ T₀ hT hinc s x
    exact ⟨b, ⟨hb, h1⟩, hxb⟩
  refine ⟨hSE, hS, ?_⟩
  letI := levelStructure hS
  have hiso := (E.isMassSpacetime h₀).isoChartsCover
  obtain ⟨T, -, -, -, -, Y, φ, hYp, -, hφi, hφs, hφc, -, -⟩ := SingularSplit.exists_smooth_splitting hiso E.isCauchy.2
  -- the chart of `E` on `M₀`
  have he := E.isCauchy.isOpenEmbedding h₀.covered E.covered
  let σ : OpenPartialHomeomorph E.carrier M₀ := (he.toOpenPartialHomeomorph E.emb).symm
  have hσ : IsAEChart (Flat.isom 2) (Minkowski 2) σ := (isAEChart_of_isAEMorphism_of_isLocalHomeomorph E.isCauchy.isAEMorphism he.isLocalHomeomorph rfl).symm
  have hσt : σ.target = univ := by simp [σ]
  have hσs : ∀ x, σ.symm x = E.emb x := fun x ↦ by simp [σ]
  have hmem : ∀ x, σ.symm x ∈ σ.source := fun x ↦ σ.map_target (by rw [hσt]; trivial)
  have hσi : ∀ x, σ (σ.symm x) = x := fun x ↦ σ.right_inv (by rw [hσt]; trivial)
  -- the flow is transverse to `Σ₀`
  have htr : ∀ x, 0 < dAt (T₀ ∘ σ) (⟨σ.symm x, Y (σ.symm x)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) E.carrier) := fun x ↦ by
    have h1 := isFutureParallel_mfderiv hcov hcov₀ AxisChange.refl hσ (hmem x) _ (hYp (σ.symm x))
    have h2 := hinc _ _ (SingularSplit.mem_singularField_of_isFutureParallel hcov₀ _ _ h1)
    have h3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) σ (σ.symm x) :=
      ((contMDiffOn_of_isAEChart hcov hcov₀ AxisChange.refl hσ _ (hmem x)).contMDiffAt (σ.open_source.mem_nhds (hmem x))).mdifferentiableAt (by simp)
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) (T₀ ∘ σ) (σ.symm x) = _ := mfderiv_comp (σ.symm x) ((hT _).mdifferentiableAt (by simp)) h3
    exact h2.trans_eq (congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ ↦ L (Y (σ.symm x))) h4).symm
  -- the homeomorphism
  obtain ⟨ψ₁, hψ₁, -⟩ := SingularRowsSplitting.geroch_sing_split_of_isCausalFlow E.causality.absolutelyMinimal hiso E.isCauchy.2.1 hφc hSE
  let ψ₂ : (T₀ ⁻¹' {s} : Set M₀) × ℝ ≃ₜ E.carrier := ((he.isEmbedding.homeomorphImage (T₀ ⁻¹' {s})).prodCongr (Homeomorph.refl ℝ)).trans ψ₁
  have hψ₂ : ∀ (x : (T₀ ⁻¹' {s} : Set M₀)) (t : ℝ), ψ₂ (x, t) = φ t (σ.symm x) := fun x t ↦ (hψ₁ _ t).trans (by rw [hσs]; rfl)
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_transverse hS hT hσt ((contMDiffOn_of_isAEChart hcov hcov₀ AxisChange.refl hσ).of_le le_top)
    (contMDiffOn_univ.1 (hσt ▸ (contMDiffOn_of_isAEChart hcov₀ hcov AxisChange.refl hσ.symm).of_le le_top)) (Φ := fun t x ↦ φ t x) (fun x ↦ φ.map_zero_apply x)
    (fun a b x ↦ φ.map_add a b x) hφi hφs (fun x _ ↦ (htr x).ne') ψ₂ hψ₂
  refine ⟨ψ, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hψ, hψ₂, φ.map_zero_apply, hσs]
  · have h1 : (fun t ↦ ψ (x, t)) = fun t ↦ φ t (σ.symm x) := funext fun t ↦ (hψ _).trans (hψ₂ x t)
    rw [h1]; exact hφc.inextensible _

/-- **`M₀` is diffeomorphic to each of its Cauchy extensions**, by a diffeomorphism which is the embedding on a given smooth Cauchy surface. It is not the embedding, unless this is onto. -/
theorem exists_diffeomorph_base_carrier (E : CauchyExtension.{u, v} C₀) (h₀ : IsMassSpacetime (Ici 0) C₀) :
    letI := smoothBase h₀ AxisChange.refl; letI := E.smooth AxisChange.refl
    haveI := isManifold_infty (massCovered_Ici.1 h₀.covered) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M₀ := IsManifold.of_le (n := ∞) (by norm_cast)
    ∀ T₀ : M₀ → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T₀ → (∀ x, IncAt (singularField M₀) T₀ x) → C₀.IsCauchyTimeFunction T₀ → (∀ s, C₀.IsCauchySurface (T₀ ⁻¹' {s})) → ∀ s,
      ∃ Ψ : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) M₀ E.carrier ∞, ∀ x ∈ T₀ ⁻¹' {s}, Ψ x = E.emb x := by
  have hcov₀ := massCovered_Ici.1 h₀.covered
  letI := smoothBase h₀ AxisChange.refl; letI := E.smooth AxisChange.refl
  haveI := isManifold_infty hcov₀ AxisChange.refl
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M₀ := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI := h₀.t2; haveI := h₀.secondCountable
  intro T₀ hT hinc hTC hs s
  obtain ⟨-, φ, -, -, -, -, -, -, h6⟩ := SingularSplit.exists_smooth_splitting_along h₀.isoChartsCover E.isCauchy.1.1 T₀ hT hinc hTC hs
  obtain ⟨hS, ψ₀, h7, -⟩ := h6 s
  obtain ⟨-, hS', ψ, h8, -⟩ := E.exists_diffeomorph_base h₀ T₀ hT hinc s (hs s)
  letI := levelStructure hS
  refine ⟨ψ₀.symm.trans ψ, fun x hx ↦ ?_⟩
  have h9 : ψ₀.symm x = (⟨x, hx⟩, 0) := by
    rw [← ψ₀.symm_apply_apply (⟨x, hx⟩, 0), h7, φ.map_zero_apply]
  change ψ (ψ₀.symm x) = _
  rw [h9]; exact h8 ⟨x, hx⟩

end CauchyExtension

/-- **The maximal Cauchy extension in the smooth category.** `M₀` a globally hyperbolic singular flat spacetime, with massive and BTZ lines. It has a maximal Cauchy extension `M`, a singular flat spacetime, such that, for the cylindrical smooth structures:

1. for every choice `h` of the coordinates at the singular lines, the embedding is an analytic diffeomorphism onto an open set, and any other maximal extension is related to `M` by one diffeomorphism over `M₀`, and one only;
2. `M` has a smooth Cauchy time function;
3. `M₀` has a smooth Cauchy time function such that, for every level `Σ₀` of it, `M` is diffeomorphic to `Σ₀ × ℝ` and to `M₀`, by diffeomorphisms which are the embedding on `Σ₀`. Any smooth Cauchy time function of `M₀` that increases on the
   causal cones will do (`exists_diffeomorph_base`, `exists_diffeomorph_base_carrier`). -/
theorem exists_maximal_smooth (h₀ : IsMassSpacetime (Ici 0) C₀) (hG : C₀.GloballyHyperbolic) : ∃ E : CauchyExtension.{u, u} C₀, E.IsMaximal.{u, u, z} ∧ IsMassSpacetime (Ici 0) E.causality ∧
    (∀ h : AxisChange, (letI := smoothBase h₀ h; letI := E.smooth h; IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω E.emb ∧ IsOpenEmbedding E.emb) ∧
      ∀ E' : CauchyExtension.{u, w} C₀, E'.IsMaximal.{u, w, z} → letI := E.smooth h; letI := E'.smooth h
        ∃! e : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) E.carrier E'.carrier ω, E.IsHom E' e ∧ E'.IsHom E e.symm) ∧
    letI := smoothBase h₀ AxisChange.refl; letI := E.smooth AxisChange.refl
    haveI := isManifold_infty (massCovered_Ici.1 h₀.covered) AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M₀ := IsManifold.of_le (n := ∞) (by norm_cast)
    (∃ T : E.carrier → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T ∧ E.causality.IsCauchyTimeFunction T ∧ ∀ s, E.causality.IsCauchySurface (T ⁻¹' {s})) ∧
    ∃ T₀ : M₀ → ℝ, ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T₀ ∧ C₀.IsCauchyTimeFunction T₀ ∧ ∀ s, C₀.IsCauchySurface (T₀ ⁻¹' {s}) ∧
      E.causality.IsCauchySurface (E.emb '' (T₀ ⁻¹' {s})) ∧
      (∃ hS : HasSlices ℂ T₀ s, letI := levelStructure hS
        ∃ ψ : Diffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ((T₀ ⁻¹' {s} : Set M₀) × ℝ) E.carrier ∞,
          (∀ x : (T₀ ⁻¹' {s} : Set M₀), ψ (x, 0) = E.emb x) ∧ ∀ x : (T₀ ⁻¹' {s} : Set M₀), E.causality.Inextensible ⊤ univ fun t ↦ ψ (x, t)) ∧
      ∃ Ψ : Diffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) M₀ E.carrier ∞, ∀ x ∈ T₀ ⁻¹' {s}, Ψ x = E.emb x := by
  obtain ⟨E, hE, hEm, -⟩ := CauchyExtension.exists_maximal_cauchyExtension.{u, u, z} h₀ hG
  haveI := h₀.t2; haveI := h₀.secondCountable; haveI := E.secondCountable h₀
  refine ⟨E, hE, hEm, fun h ↦ ⟨E.isLocalDiffeomorph_emb h₀ h, fun E' hE' ↦ CauchyExtension.existsUnique_diffeomorph h₀ hE hE' h⟩, ?_, ?_⟩
  · obtain ⟨T, h1, -, -, -, h3, h4⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction hEm.isoChartsCover E.isCauchy.2
    exact ⟨T, h1, h3, h4⟩
  · obtain ⟨T₀, h1, h2, -, -, h3, h4⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction h₀.isoChartsCover hG
    refine ⟨T₀, h1, h3, fun s ↦ ?_⟩
    obtain ⟨h5, h6⟩ := E.exists_diffeomorph_base h₀ T₀ h1 h2 s (h4 s)
    exact ⟨h4 s, h5, h6, E.exists_diffeomorph_base_carrier h₀ T₀ h1 h2 h3 h4 s⟩

end SingularCBG

end Causal
