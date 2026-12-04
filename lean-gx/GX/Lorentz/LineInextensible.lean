import GX.Lorentz.LineAtlasBridge
import GX.BBS.LineChronal
import GX.BBS.ParticleComponents
import Causal.Geroch

/-!
# BBS § 6, research: the singular lines of a Hausdorff particle structure at `κ = −1` are inextensible chronal curves over `ℝ`, open in the singular set, meeting a Cauchy surface exactly once

Target `T-bbs-s6-line-inextensible` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger
label, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N33 § 1; DEC-213, DEC-214). The
assembly of the line development: the translation atlas (`GX.Lorentz.LineAtlasBridge`,
T-bbs-s6-line-atlas) and the chronal clause (`GX.BBS.LineChronal`, T-bbs-s6-line-chronal) fed to
lean-causal's `Causal.LineDevelopment.exists_development`. It lives under `Lorentz/` because it
applies `Causal.LineDevelopment` (DEC-33, `scripts/causal_import_gate.py`). **0 `sorry`**.

> (i) for every `TimelikeLineChart R` of `A` and `Icc a b ⊆ R.J`, `C.ChronalCurveOn ⊤ R.σ a b`;
> (ii) through every `p ∈ A.sing` a `γ : ℝ → M` with `γ 0 = p`, chronal over every segment,
> `C.Inextensible ⊤ univ γ`, `range γ = connectedComponentIn A.sing p`, a closed embedding when
> `C.IsCausal`; every component Lindelöf; (iii) an open `W ∋ p` with
> `A.sing ∩ W ⊆ connectedComponentIn A.sing p`; (iv) model-free, each component of a closed `S′`
> with a chronal translation atlas meets a Cauchy surface `Σ` in exactly one point, and
> `Subtype.val ⁻¹' S′` is a discrete subspace of `Σ`; then at `C = adsParticleCausality`,
> `S′ = A.sing`.

(the roadmap target's statement; no paper label)

## Main declarations

* **(i)** `GX.TimelikeLineChart.chronalCurveOn_σ` (for `adsTimelikeCausality` of any
  `A.HasTimelikeLines`, every `a, b`) and `GX.TimelikeLineChart.particle_chronalCurveOn_σ` (the
  target's form, `adsParticleCausality`).
* **Model-free** (any `Causality C` of a Hausdorff space, `S` closed, a translation atlas whose
  inverse charts are **causal** over every segment of their `J`; a chronal atlas is one):
  `GX.exists_inextensible_lineDevelopment` (one `γ` carrying the development, inextensibility, the
  causal clause and the closed embedding), `GX.exists_isOpen_inter_subset_connectedComponentIn`
  (iii), `GX.isLindelof_connectedComponentIn_of_isTranslationAtlas`,
  `GX.existsUnique_mem_connectedComponentIn_inter` and
  `GX.discreteTopology_preimage_of_isCauchySurface` (iv), and
  `GX.countable_inter_of_isCauchySurface` (a second countable `Σ` meets `S` in countably many
  points; lean-causal's `countable_sing_inter`, model-free).
* **At `κ = −1`** (`A : SingularKStructure (−1) M`, `hA : A.IsParticleStructure`, `[T2Space M]`,
  `C = A.adsParticleCausality hA`), namespace `GX.SingularChartStructure.IsParticleStructure`:
  `exists_chronal_lineDevelopment` and `exists_chronal_line` (ii), `isLindelof_connectedComponentIn`
  (ii), `exists_isOpen_inter_sing_subset` (iii), `existsUnique_mem_component_inter`,
  `discreteTopology_sing_inter` and `countable_sing_inter` (iv).
* **Instances.** `GX.exists_particle_chronal_line_instance`: at `e(𝔢(L))`, `L` time-like, through
  the vertex `singLine L 0` an inextensible chronal line whose range is the whole singular set (one
  component), with its neighbourhood `W` of (iii). `GX.timelikeLine_inextensible_instance`: the
  hypotheses of the model-free (iv) on lean-causal's `timelikeLine` (`S = ℝ`, the one-chart atlas,
  `Σ = {0}`), and its conclusions.

## Hypothesis checklist

| target | here |
|---|---|
| (i) `R : TimelikeLineChart A`, `Icc a b ⊆ R.J` | ⚠ weakened: `A.HasTimelikeLines` suffices (`chronalCurveOn_σ`); the particle form is its corollary |
| (ii) `[T2Space M]`, `hA : A.IsParticleStructure` | ✓ carried |
| (iii) the open `W ∋ p` | ✓ from `IsLineDevelopment.local_onto` at `t = 0` |
| (iv) `C′` of a Hausdorff space, `S′` closed, chronal atlas, `C′.IsCauchySurface Σ` | ⚠ weakened: the inverse charts need only be **causal** curves |

## SCOPE (disclosed)

* **(iv) at `κ = −1` has no non-vacuous instance in the library.** Its hypothesis
  `(A.adsParticleCausality hA).IsCauchySurface Σ` with `A.sing` nonempty asks a globally hyperbolic
  particle structure with a singular point, and the library has none (`GX/BBS/CauchySurface.lean`
  SCOPE). The model-free form it specialises has the instance `timelikeLine_inextensible_instance`;
  the conclusions (ii)–(iii) at `κ = −1` have the instance `exists_particle_chronal_line_instance`.
* **The Lindelöf count of the lines** (countably many components) is T-bbs-s6-component-count.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
`Causal` pin `51cbb004`.
-/

noncomputable section

open Set Filter Topology Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The chronal clause of the atlas (i) -/

section Chronal

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **(i), for any singular AdS spacetime with time-like lines**: the inverse chart `σ` of a
time-like line chart is a chronal curve of `adsTimelikeCausality` over every segment of `J`. -/
theorem TimelikeLineChart.chronalCurveOn_σ (hA : A.HasTimelikeLines) (R : TimelikeLineChart A)
    {a b : ℝ} (hJ : Icc a b ⊆ R.J) :
    (A.adsTimelikeCausality hA).ChronalCurveOn ⊤ R.σ a b := by
  rcases lt_or_ge a b with hab | hba
  · have hθ : ∀ u ∈ Icc a b, lineTheta R.pt (lineThetaInv R.pt u) = u := fun u hu =>
      R.lineTheta_lineThetaInv_of_mem_J (hJ hu)
    have hs : ContinuousOn (lineThetaInv R.pt) (Icc a b) :=
      (continuousOn_lineThetaInv R.pt).mono (hJ.trans R.J_subset_Ioo)
    have hT : ∀ u ∈ Icc a b, singLine R.L (lineThetaInv R.pt u) ∈ R.φ.target := by
      intro u hu
      obtain ⟨s₀, hs₀, hu₀⟩ := hJ hu
      rw [← hu₀, lineThetaInv_lineTheta R.timelike]
      exact hs₀
    exact SingularChartStructure.chronalCurveOn_top_singLine hA R.iso R.timelike hab hs hθ hT
  · refine ⟨fun _ _ => trivial, fun t ht _ _ _ => ⟨t - 1, t + 1, by linarith, by linarith, ?_⟩⟩
    intro s hs s' hs' _ hss' _
    exact absurd hss' (not_lt.2 (hs'.2.trans (hba.trans hs.1)))

/-- **(i), the target's form** (`adsParticleCausality`). -/
theorem TimelikeLineChart.particle_chronalCurveOn_σ (hA : A.IsParticleStructure)
    (R : TimelikeLineChart A) {a b : ℝ} (hJ : Icc a b ⊆ R.J) :
    (A.adsParticleCausality hA).ChronalCurveOn ⊤ R.σ a b :=
  R.chronalCurveOn_σ hA.hasTimelikeLines hJ

end Chronal

/-! ## 2. Model-free: the development of a closed set with a causal translation atlas -/

section ModelFree

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {S : Set X} {V : ι → Set X}
  {τ : ι → X → ℝ} {σ : ι → ℝ → X} {J : ι → Set ℝ} {C : Causal.Causality X}

/-- **The development, inextensible**: through every point of a closed `S` with a translation
atlas whose inverse charts are causal, one `γ : ℝ → X` which is a development of `S` through `p`,
an inextensible causal curve over every segment, and a closed embedding when `C` is causal. -/
theorem exists_inextensible_lineDevelopment [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J)
    (hσ : ∀ i a b, Icc a b ⊆ J i → C.CausalCurveOn ⊤ (σ i) a b) {p : X} (hp : p ∈ S) :
    ∃ γ : ℝ → X, Causal.LineDevelopment.IsLineDevelopment S V σ J p γ ∧
      C.Inextensible ⊤ univ γ ∧ (∀ a b, C.CausalCurveOn ⊤ γ a b) ∧
      (C.IsCausal → IsClosedEmbedding γ) := by
  obtain ⟨γ, hγ⟩ := Causal.LineDevelopment.exists_development hS hA hp
  have hcurve := hγ.causalCurveOn hA hσ
  have hcin : C.CausalCurveIn ⊤ univ γ :=
    ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => hcurve a b⟩
  exact ⟨γ, hγ, Causal.LineDevelopment.inextensible_of_not_tendsto hcin
      (fun x _ => hγ.not_tendsto_atTop x) (fun x _ => hγ.not_tendsto_atBot x), hcurve,
    fun hcaus => hγ.isClosedEmbedding hS
      (Causal.LineDevelopment.injective_of_isCausal hcaus hcurve (hγ.locallyInjective hA))⟩

/-- **(iii), model-free**: each component of `S` is a neighbourhood of its points in `S`. -/
theorem exists_isOpen_inter_subset_connectedComponentIn [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J) {p : X} (hp : p ∈ S) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ S ∩ W ⊆ connectedComponentIn S p := by
  obtain ⟨γ, hγ⟩ := Causal.LineDevelopment.exists_development hS hA hp
  obtain ⟨W, hW, h0W, hsub⟩ := hγ.local_onto 0 1 one_pos
  refine ⟨W, hW, hγ.zero ▸ h0W, fun y hy => ?_⟩
  obtain ⟨t, -, rfl⟩ := hsub hy
  exact hγ.range_eq ▸ mem_range_self t

/-- **Each component is Lindelöf**, the continuous image of `ℝ`. -/
theorem isLindelof_connectedComponentIn_of_isTranslationAtlas [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J) (p : X) :
    IsLindelof (connectedComponentIn S p) := by
  by_cases hp : p ∈ S
  · obtain ⟨γ, hγ⟩ := Causal.LineDevelopment.exists_development hS hA hp
    rw [← hγ.range_eq]
    exact isLindelof_range hγ.continuous
  · rw [connectedComponentIn_eq_empty hp]
    exact isLindelof_empty

/-- **(iv) Each component meets a Cauchy surface in exactly one point.** -/
theorem existsUnique_mem_connectedComponentIn_inter [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J)
    (hσ : ∀ i a b, Icc a b ⊆ J i → C.CausalCurveOn ⊤ (σ i) a b) {Sc : Set X}
    (hSc : C.IsCauchySurface Sc) {p : X} (hp : p ∈ S) :
    ∃! x, x ∈ connectedComponentIn S p ∩ Sc := by
  obtain ⟨γ, hγ, hinext, -, -⟩ := exists_inextensible_lineDevelopment hS hA hσ hp
  have h := hSc univ γ hinext
  rwa [image_univ, hγ.range_eq] at h

/-- **(iv) `S` is a discrete subspace of a Cauchy surface.** -/
theorem discreteTopology_preimage_of_isCauchySurface [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J)
    (hσ : ∀ i a b, Icc a b ⊆ J i → C.CausalCurveOn ⊤ (σ i) a b) {Sc : Set X}
    (hSc : C.IsCauchySurface Sc) :
    DiscreteTopology ((Subtype.val : Sc → X) ⁻¹' S) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun d => ?_
  have hdS : ((d : Sc) : X) ∈ S := d.2
  obtain ⟨W, hW, hdW, hsub⟩ := exists_isOpen_inter_subset_connectedComponentIn hS hA hdS
  have hcont : Continuous fun y : (Subtype.val : Sc → X) ⁻¹' S => ((y : Sc) : X) :=
    continuous_subtype_val.comp continuous_subtype_val
  convert hW.preimage hcont using 1
  ext y
  simp only [mem_singleton_iff, mem_preimage]
  constructor
  · rintro rfl
    exact hdW
  · intro hy
    have h1 : ((y : Sc) : X) ∈ connectedComponentIn S ((d : Sc) : X) ∩ Sc :=
      ⟨hsub ⟨y.2, hy⟩, (y : Sc).2⟩
    have h2 : ((d : Sc) : X) ∈ connectedComponentIn S ((d : Sc) : X) ∩ Sc :=
      ⟨mem_connectedComponentIn hdS, (d : Sc).2⟩
    exact Subtype.ext (Subtype.ext
      ((existsUnique_mem_connectedComponentIn_inter hS hA hσ hSc hdS).unique h1 h2))

/-- **A second countable Cauchy surface meets `S` in countably many points.** -/
theorem countable_inter_of_isCauchySurface [T2Space X] (hS : IsClosed S)
    (hA : Causal.LineDevelopment.IsTranslationAtlas S V τ σ J)
    (hσ : ∀ i a b, Icc a b ⊆ J i → C.CausalCurveOn ⊤ (σ i) a b) {Sc : Set X}
    (hSc : C.IsCauchySurface Sc) [SecondCountableTopology Sc] : (S ∩ Sc).Countable := by
  set D : Set Sc := (Subtype.val : Sc → X) ⁻¹' S with hD
  haveI := discreteTopology_preimage_of_isCauchySurface hS hA hσ hSc
  haveI : Countable D := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have hDc : D.Countable := countable_coe_iff.1 inferInstance
  have himg : S ∩ Sc = Subtype.val '' D := by
    rw [hD, Subtype.image_preimage_coe, inter_comm]
  rw [himg]
  exact hDc.image _

end ModelFree

/-! ## 3. At `κ = −1`: the singular lines of a particle structure -/

section Particle

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

namespace SingularChartStructure.IsParticleStructure

/-- The chronal clause of the atlas of chosen vertex readings, in the shape
`exists_chronal_line` asks. -/
theorem hσ_lineChart (hA : A.IsParticleStructure) :
    ∀ (x : A.sing) (a b : ℝ), Icc a b ⊆ (hA.lineChart x).J →
      (A.adsParticleCausality hA).ChronalCurveOn ⊤ (hA.lineChart x).σ a b :=
  fun x _ _ hJ => (hA.lineChart x).particle_chronalCurveOn_σ hA hJ

/-- **(ii), with the development**: through every singular point of a Hausdorff particle
structure, a development of its component of `A.sing` which is an inextensible chronal curve over
`ℝ`, a closed embedding when the causality is causal. -/
theorem exists_chronal_lineDevelopment [T2Space M] (hA : A.IsParticleStructure) {p : M}
    (hp : p ∈ A.sing) :
    ∃ γ : ℝ → M, Causal.LineDevelopment.IsLineDevelopment A.sing
        (fun x : A.sing => (hA.lineChart x).V) (fun x => (hA.lineChart x).σ)
        (fun x => (hA.lineChart x).J) p γ ∧
      (A.adsParticleCausality hA).Inextensible ⊤ univ γ ∧
      (∀ a b, (A.adsParticleCausality hA).ChronalCurveOn ⊤ γ a b) ∧
      ((A.adsParticleCausality hA).IsCausal → IsClosedEmbedding γ) := by
  obtain ⟨γ, hγ⟩ := Causal.LineDevelopment.exists_development A.isClosed_sing hA.isTranslationAtlas hp
  have hchron := hγ.chronalCurveOn hA.isTranslationAtlas hA.hσ_lineChart
  have hcurve : ∀ a b, (A.adsParticleCausality hA).CausalCurveOn ⊤ γ a b :=
    fun a b => (hchron a b).causalCurveOn
  have hcin : (A.adsParticleCausality hA).CausalCurveIn ⊤ univ γ :=
    ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => hcurve a b⟩
  exact ⟨γ, hγ, Causal.LineDevelopment.inextensible_of_not_tendsto hcin
      (fun x _ => hγ.not_tendsto_atTop x) (fun x _ => hγ.not_tendsto_atBot x), hchron,
    fun hcaus => hγ.isClosedEmbedding A.isClosed_sing
      (Causal.LineDevelopment.injective_of_isCausal hcaus hcurve
        (hγ.locallyInjective hA.isTranslationAtlas))⟩

/-- **(ii), the target's form** (`Causal.LineDevelopment.exists_chronal_line` on `A.sing`). -/
theorem exists_chronal_line [T2Space M] (hA : A.IsParticleStructure) {p : M} (hp : p ∈ A.sing) :
    ∃ γ : ℝ → M, γ 0 = p ∧ ((A.adsParticleCausality hA).IsCausal → IsClosedEmbedding γ) ∧
      (A.adsParticleCausality hA).Inextensible ⊤ univ γ ∧
      (∀ a b, (A.adsParticleCausality hA).ChronalCurveOn ⊤ γ a b) ∧
      range γ = connectedComponentIn A.sing p := by
  obtain ⟨γ, hγ, hinext, hchron, hemb⟩ := hA.exists_chronal_lineDevelopment hp
  exact ⟨γ, hγ.zero, hemb, hinext, hchron, hγ.range_eq⟩

/-- **(ii) Every component of `A.sing` is Lindelöf.** -/
theorem isLindelof_connectedComponentIn [T2Space M] (hA : A.IsParticleStructure) (p : M) :
    IsLindelof (connectedComponentIn A.sing p) := by
  exact isLindelof_connectedComponentIn_of_isTranslationAtlas A.isClosed_sing hA.isTranslationAtlas p

/-- **(iii) Each component is a neighbourhood of its points in `A.sing`.** -/
theorem exists_isOpen_inter_sing_subset [T2Space M] (hA : A.IsParticleStructure) {p : M}
    (hp : p ∈ A.sing) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ A.sing ∩ W ⊆ connectedComponentIn A.sing p := by
  exact exists_isOpen_inter_subset_connectedComponentIn A.isClosed_sing hA.isTranslationAtlas hp

/-- **(iv) Each singular line meets a Cauchy surface in exactly one point.** -/
theorem existsUnique_mem_component_inter [T2Space M] (hA : A.IsParticleStructure) {Sc : Set M}
    (hSc : (A.adsParticleCausality hA).IsCauchySurface Sc) {p : M} (hp : p ∈ A.sing) :
    ∃! x, x ∈ connectedComponentIn A.sing p ∩ Sc := by
  exact existsUnique_mem_connectedComponentIn_inter A.isClosed_sing hA.isTranslationAtlas
    (fun x a b hJ => (hA.hσ_lineChart x a b hJ).causalCurveOn) hSc hp

/-- **(iv) `A.sing` is a discrete subspace of a Cauchy surface.** -/
theorem discreteTopology_sing_inter [T2Space M] (hA : A.IsParticleStructure) {Sc : Set M}
    (hSc : (A.adsParticleCausality hA).IsCauchySurface Sc) :
    DiscreteTopology ((Subtype.val : Sc → M) ⁻¹' A.sing) := by
  exact discreteTopology_preimage_of_isCauchySurface A.isClosed_sing hA.isTranslationAtlas
    (fun x a b hJ => (hA.hσ_lineChart x a b hJ).causalCurveOn) hSc

/-- **A second countable Cauchy surface meets `A.sing` in countably many points.** -/
theorem countable_sing_inter [T2Space M] (hA : A.IsParticleStructure) {Sc : Set M}
    (hSc : (A.adsParticleCausality hA).IsCauchySurface Sc) [SecondCountableTopology Sc] :
    (A.sing ∩ Sc).Countable := by
  exact countable_inter_of_isCauchySurface A.isClosed_sing hA.isTranslationAtlas
    (fun x a b hJ => (hA.hσ_lineChart x a b hJ).causalCurveOn) hSc

end SingularChartStructure.IsParticleStructure

end Particle

/-! ## 4. Instances -/

section Instances

/-- **Instance of (ii)–(iii)**: at `e(𝔢(L))`, `L` time-like, a Hausdorff particle structure whose
singular set is the line, through the vertex `singLine L 0` an inextensible chronal line whose
range is the whole singular set (one component), with an open `W` of (iii). -/
theorem exists_particle_chronal_line_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      haveI : Nonempty L := C.nonempty
      T2Space (Susp (BiSusp L)) ∧
      (Δ.liftedSusp.kSuspStructure (-1)).sing = range (singLine L) ∧
      ∃ γ : ℝ → Susp (BiSusp L), γ 0 = singLine L 0 ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Inextensible ⊤ univ γ ∧
        (∀ a b, ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).ChronalCurveOn ⊤
          γ a b) ∧
        range γ = (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ∃ W : Set (Susp (BiSusp L)), IsOpen W ∧ singLine L 0 ∈ W ∧
          (Δ.liftedSusp.kSuspStructure (-1)).sing ∩ W ⊆ range γ := by
  obtain ⟨L, _, C, Δ, hA, hS, -⟩ := exists_isTranslationAtlas_particle
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_suspSusp
  have hp : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := hS ▸ mem_range_self 0
  have hcomp : connectedComponentIn (Δ.liftedSusp.kSuspStructure (-1)).sing (singLine L 0) =
      (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    refine (connectedComponentIn_subset _ _).antisymm ?_
    rw [hS]
    exact (isPreconnected_range (continuous_singLine L)).subset_connectedComponentIn
      (mem_range_self 0) subset_rfl
  obtain ⟨γ, hγ, hinext, hchron, -⟩ := hA.exists_chronal_lineDevelopment hp
  obtain ⟨W, hW, h0W, hsub⟩ := hγ.local_onto 0 1 one_pos
  have hr : range γ = (Δ.liftedSusp.kSuspStructure (-1)).sing := hγ.range_eq.trans hcomp
  refine ⟨L, inferInstance, C, Δ, hA, inferInstance, hS, γ, hγ.zero, hinext, hchron, hr, W, hW,
    hγ.zero ▸ h0W, fun y hy => ?_⟩
  obtain ⟨t, -, rfl⟩ := hsub hy
  exact mem_range_self t

/-- **Instance of the model-free (iv)**: lean-causal's `timelikeLine`, `S = ℝ` with its one-chart
atlas (chronal inverse chart), `Σ = {0}` a Cauchy surface; the line meets it exactly once and
`ℝ` is discrete in `{0}`. -/
theorem timelikeLine_inextensible_instance :
    Causal.LineDevelopment.IsTranslationAtlas (univ : Set ℝ) (fun _ : Unit => univ) (fun _ => id)
        (fun _ => id) (fun _ => univ) ∧
      (∀ (_ : Unit) (a b : ℝ), Icc a b ⊆ univ →
        Causal.timelikeLine.ChronalCurveOn ⊤ (id : ℝ → ℝ) a b) ∧
      Causal.timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧
      (∃! x, x ∈ connectedComponentIn (univ : Set ℝ) 0 ∩ {0}) ∧
      DiscreteTopology ((Subtype.val : ({0} : Set ℝ) → ℝ) ⁻¹' univ) := by
  have hσ : ∀ (_ : Unit) (a b : ℝ), Icc a b ⊆ univ →
      Causal.timelikeLine.ChronalCurveOn ⊤ (id : ℝ → ℝ) a b :=
    fun _ a b _ => Causal.LineDevelopment.timelikeLine_chronalCurveOn_id a b
  have hσc : ∀ (i : Unit) (a b : ℝ), Icc a b ⊆ (fun _ : Unit => (univ : Set ℝ)) i →
      Causal.timelikeLine.CausalCurveOn ⊤ ((fun _ : Unit => (id : ℝ → ℝ)) i) a b :=
    fun i a b h => (hσ i a b h).causalCurveOn
  exact ⟨Causal.LineDevelopment.timeline_isTranslationAtlas, hσ,
    Causal.timelikeLine_isCauchySurface_zero,
    existsUnique_mem_connectedComponentIn_inter isClosed_univ
      Causal.LineDevelopment.timeline_isTranslationAtlas hσc
      Causal.timelikeLine_isCauchySurface_zero (mem_univ 0),
    discreteTopology_preimage_of_isCauchySurface isClosed_univ
      Causal.LineDevelopment.timeline_isTranslationAtlas hσc
      Causal.timelikeLine_isCauchySurface_zero⟩

end Instances

end GX
