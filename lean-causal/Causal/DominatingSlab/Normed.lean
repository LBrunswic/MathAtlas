import Causal.Cone.Pullback
import Causal.DominatingSlab.Slab

/-!
# Domination on a slab `I × E`, `E` a normed space of finite dimension

Target `T-loc-dominating-slab` (`programme/roadmap.toml`, DEC-386), part B: `thm:slab` for `N = E`, with any norm, and any `ω` whose inverse has an infinite
integral. **No label is marked.** Lecture notes: `lectures/ett/16-dominating.tex`.

* `SpeedNorm.ofNormed`; `slabOpens N I`: the open set `I × N` of `ℝ × N`; `normedSlab`: the slab `I × E`; `normedSlabUniv`: `ℝ × E`.
* `mem_speedCone_normedSlab`: a vector `(t', x')` at `(t, x)` is in `C_{λ,ω}` iff `t' > 0` and `‖x'‖ ≤ λ(t) ω(‖x - x₀‖) t'`.
* **`leNested_static_normedSlab`** [(1)], **`isCauchySurface_slice_normedSlab`** [(2)], **`eq_of_determined_normedSlab`** [(3)]: the theorems of
  `Causal.DominatingSlab.Slab`, with the hypothesis on the cones written with vectors of `ℝ × E`.

## Hypothesis checklist

| the text | here |
|---|---|
| `N = ℝⁿ` | ⚠ weakened: `E` of finite dimension, with any norm |
| the others | see `Causal.DominatingSlab.Slab` |

## SCOPE (disclosed)

* (3) is for a solution `u` which is determined by the past and by the future; for a symmetric system this is `thm:energy`, which is not used here.
* A normed space is not a Riemannian manifold in general; for a Euclidean norm both this file and `Causal.DominatingSlab.Riemannian` apply.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold NNReal

noncomputable section

namespace Causal

universe u

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The norm of a normed space**, as a norm of the velocities. -/
def SpeedNorm.ofNormed : SpeedNorm E E where
  toFun z := @norm E _ z.2
  continuous := (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).norm
  nonneg _ := norm_nonneg _
  smul _ v k hk := by
    refine (norm_smul (β := E) k v).trans ?_
    rw [ Real.norm_eq_abs, abs_of_pos hk]
  add_le _ v v' := norm_add_le (E := E) v v'
  eq_zero _ v h := norm_eq_zero (E := E).1 h
  dist_le y h a b hab hy hh hd := by
    obtain ⟨l, hl1, hl2⟩ := exists_dual_vector'' ℝ (y b - y a)
    obtain ⟨K, hK⟩ := hh
    have hmono : MonotoneOn (fun t => h t - l (y t)) (Icc a b) := by
      refine monotoneOn_of_ae_deriv_nonneg (fun t ht => ?_) ?_
      · obtain ⟨K', O, hO, hK'⟩ := (hy t ht).comp_vec (f := l) (contMDiffAt_iff_contDiffAt.2 l.contDiff.contDiffAt)
        exact ⟨K + K', O ∩ Icc a b, inter_mem hO self_mem_nhdsWithin,
          (hK.mono inter_subset_right).sub (hK'.mono inter_subset_left)⟩
      · filter_upwards [hd] with t ht htI
        obtain ⟨h1, h2, h3⟩ := ht htI
        have h4 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
        rw [vel_eq_of_hasDerivAt h4] at h3
        have h3 : ‖deriv y t‖ ≤ deriv h t := h3
        have h5 : HasDerivAt (fun t => h t - l (y t)) (deriv h t - l (deriv y t)) t :=
          h2.hasDerivAt.sub (l.hasFDerivAt.comp_hasDerivAt t h4)
        rw [h5.deriv, sub_nonneg]
        refine le_trans ?_ h3
        exact (le_abs_self _).trans ((l.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hl1))
    have h5 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    rw [dist_comm, dist_eq_norm]
    have h6 : l (y b) - l (y a) = ‖y b - y a‖ := by rw [← map_sub]; simpa using hl2
    simp only at h5
    linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The open set `I × N` of `ℝ × N`. -/
def slabOpens (N : Type*) [TopologicalSpace N] (I : Opens ℝ) : Opens (ℝ × N) := ⟨(I : Set ℝ) ×ˢ univ, I.isOpen.prod isOpen_univ⟩

variable {E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mem_slabOpens {N : Type*} [TopologicalSpace N] {I : Opens ℝ} {p : ℝ × N} : p ∈ slabOpens N I ↔ p.1 ∈ I := ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩

/-- On an open set of a normed space, the inclusion does not change the tangent vectors. -/
theorem mfderiv_subtype_val_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Opens V) (p : W) (z : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : W → V) p z : V) = z := by
  have hd := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := W)).mdifferentiable one_ne_zero p
  rw [mfderiv, if_pos hd]
  have h1 : writtenInExtChartAt 𝓘(ℝ, V) 𝓘(ℝ, V) p (Subtype.val : W → V) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, V) p p)] id := by
    have h2 : (extChartAt 𝓘(ℝ, V) p).target ∈ 𝓝 (extChartAt 𝓘(ℝ, V) p p) := extChartAt_target_mem_nhds p
    filter_upwards [h2] with q hq
    have h3 := (extChartAt 𝓘(ℝ, V) p).right_inv hq
    exact h3
  have h4 : range 𝓘(ℝ, V) = univ := by simp
  rw [h4, fderivWithin_univ, h1.fderiv_eq, fderiv_id]
  rfl

theorem mfderiv_fst_slabOpens {I : Opens ℝ} (p : slabOpens E I) (z : ℝ × E) :
    (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (fun p : slabOpens E I => p.1.1) p z : ℝ) = z.1 := by
  have hv := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)) (n := 1) (U := slabOpens E I)).mdifferentiable one_ne_zero p
  have h := mfderiv_comp p (g := (Prod.fst : ℝ × E → ℝ)) (differentiableAt_fst.mdifferentiableAt) hv
  rw [mfderiv_eq_fderiv, fderiv_fst] at h
  refine (congrArg (fun L : (ℝ × E) →L[ℝ] ℝ => L z) h).trans ?_
  exact congrArg Prod.fst (mfderiv_subtype_val_apply (slabOpens E I) p z)

theorem mfderiv_snd_slabOpens {I : Opens ℝ} (p : slabOpens E I) (z : ℝ × E) :
    (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (fun p : slabOpens E I => p.1.2) p z : E) = z.2 := by
  have hv := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)) (n := 1) (U := slabOpens E I)).mdifferentiable one_ne_zero p
  have h := mfderiv_comp p (g := (Prod.snd : ℝ × E → E)) (differentiableAt_snd.mdifferentiableAt) hv
  rw [mfderiv_eq_fderiv, fderiv_snd] at h
  refine (congrArg (fun L : (ℝ × E) →L[ℝ] E => L z) h).trans ?_
  exact congrArg Prod.snd (mfderiv_subtype_val_apply (slabOpens E I) p z)

variable (E) in
/-- **The slab `I × E`**, an open set of `ℝ × E`. -/
def normedSlab (I : Opens ℝ) : Slab E (ℝ × E) (slabOpens E I) E (I : Set ℝ) where
  time p := p.1.1
  pos p := p.1.2
  contMDiff_time := (contMDiff_iff_contDiff.2 contDiff_fst).comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)))
  contMDiff_pos := (contMDiff_iff_contDiff.2 contDiff_snd).comp (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)))
  bijective p := by
    have h : (fun z : TangentSpace 𝓘(ℝ, ℝ × E) p => ((mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (fun p : slabOpens E I => p.1.1) p z : ℝ),
        (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (fun p : slabOpens E I => p.1.2) p z : TangentSpace 𝓘(ℝ, E) p.1.2))) =
        fun z : ℝ × E => z := funext fun z => Prod.ext (mfderiv_fst_slabOpens p z) (mfderiv_snd_slabOpens p z)
    rw [h]
    exact Function.bijective_id
  isOpenEmbedding := (slabOpens E I).isOpen.isOpenEmbedding_subtypeVal
  range_eq := Subtype.range_val

/-- **The cones `C_{λ,ω}` of the slab `I × E`** (`def:speed-cones`), the distance being taken from `x₀`: a vector `(t', x')` at `(t, x)` is in the cone iff
`t' > 0` and `‖x'‖ ≤ λ(t) ω(‖x - x₀‖) t'`. -/
theorem mem_speedCone_normedSlab {I : Opens ℝ} {lam ω : ℝ → ℝ} (hlam : ContinuousOn lam I) (hω : SlowGrowth ω) (x₀ : E)
    (p : slabOpens E I) (z : ℝ × E) :
    ⟨p, z⟩ ∈ ((normedSlab E I).speedCone (.ofNormed E) hlam hω x₀).carrier ↔ 0 < z.1 ∧ ‖z.2‖ ≤ lam p.1.1 * ω ‖p.1.2 - x₀‖ * z.1 := by
  have e1 : (normedSlab E I).dt ⟨p, z⟩ = z.1 := mfderiv_fst_slabOpens p z
  have e2 : SpeedNorm.ofNormed E ((normedSlab E I).dx ⟨p, z⟩) = ‖z.2‖ := congrArg (norm (E := E)) (mfderiv_snd_slabOpens p z)
  change 0 < (normedSlab E I).dt ⟨p, z⟩ ∧ SpeedNorm.ofNormed E ((normedSlab E I).dx ⟨p, z⟩) ≤
    lam p.1.1 * ω (dist p.1.2 x₀) * (normedSlab E I).dt ⟨p, z⟩ ↔ _
  rw [e1, e2, dist_eq_norm]

variable (E) in
/-- **The whole space `ℝ × E`**, as a slab. -/
def normedSlabUniv : Slab E (ℝ × E) (ℝ × E) E (univ : Set ℝ) where
  time := Prod.fst
  pos := Prod.snd
  contMDiff_time := contMDiff_iff_contDiff.2 contDiff_fst
  contMDiff_pos := contMDiff_iff_contDiff.2 contDiff_snd
  bijective p := by
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_fst, fderiv_snd]
    exact Function.bijective_id
  isOpenEmbedding := .id
  range_eq := by simp

/-- The same cones, on the whole space `ℝ × E`. -/
theorem mem_speedCone_normedSlabUniv {lam ω : ℝ → ℝ} (hlam : ContinuousOn lam univ) (hω : SlowGrowth ω) (x₀ : E) (p z : ℝ × E) :
    ⟨p, z⟩ ∈ ((normedSlabUniv E).speedCone (.ofNormed E) hlam hω x₀).carrier ↔ 0 < z.1 ∧ ‖z.2‖ ≤ lam p.1 * ω ‖p.2 - x₀‖ * z.1 := by
  have e1 : (normedSlabUniv E).dt ⟨p, z⟩ = z.1 := by
    change (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × E → ℝ) p z : ℝ) = z.1
    rw [mfderiv_eq_fderiv, fderiv_fst]; rfl
  have e2 : SpeedNorm.ofNormed E ((normedSlabUniv E).dx ⟨p, z⟩) = ‖z.2‖ := by
    change norm (E := E) (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) (Prod.snd : ℝ × E → E) p z) = ‖z.2‖
    rw [mfderiv_eq_fderiv, fderiv_snd]; rfl
  change 0 < (normedSlabUniv E).dt ⟨p, z⟩ ∧ SpeedNorm.ofNormed E ((normedSlabUniv E).dx ⟨p, z⟩) ≤
    lam p.1 * ω (dist p.2 x₀) * (normedSlabUniv E).dt ⟨p, z⟩ ↔ _
  rw [e1, e2, dist_eq_norm]

/-! ### The theorem on `I × E` -/

section Theorem

variable [FiniteDimensional ℝ E] {I : Opens ℝ} (hI : (I : Set ℝ).OrdConnected) {lam ω : ℝ → ℝ} (hlam : ContinuousOn lam I)
  (hpos : ∀ t ∈ I, 0 < lam t) (hω : SlowGrowth ω) (x₀ : E) {a : ℝ} (ha : a ∈ I) (P : ConePair (ℝ × E) (slabOpens E I))
  (hP : ∀ (p : slabOpens E I) (z : ℝ × E), ⟨p, z⟩ ∈ P.causal.carrier → 0 < z.1 ∧ ‖z.2‖ ≤ lam p.1.1 * ω ‖p.1.2 - x₀‖ * z.1)

omit [FiniteDimensional ℝ E] in
include hP in
theorem subset_speedCone_normedSlab : P.causal.carrier ⊆ ((normedSlab E I).speedCone (.ofNormed E) hlam hω x₀).carrier :=
  fun ⟨p, z⟩ hz => (mem_speedCone_normedSlab hlam hω x₀ p z).2 (hP p z hz)

include hP in
/-- **`thm:slab` (1) for `N = E`**: a closed cone field on `I × E` whose speed is at most `λ(t) ω(‖x - x₀‖)` is slower than the static causality over
`E` with the distance of the speed `ω(‖x - x₀‖)`, restricted to `τ(I) × E`, and transported by `(t, x) ↦ (∫ₐᵗ λ, x)`. -/
theorem leNested_static_normedSlab :
    P.causality.LeNested ((normedSlab E I).staticCausality hω x₀ I.isOpen hI hlam hpos ha) :=
  (normedSlab E I).leNested_staticCausality (.ofNormed E) hω x₀ P I.isOpen hI hlam hpos ha (subset_speedCone_normedSlab hlam hω x₀ P hP)

include hI hlam hpos hω hP ha in
/-- **`thm:slab` (2) for `N = E`**: if moreover no fibre is empty, each slice `{a} × E` is a Cauchy surface. -/
theorem isCauchySurface_slice_normedSlab (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) :
    P.causality.IsCauchySurface {p : slabOpens E I | p.1.1 = a} :=
  (normedSlab E I).isCauchySurface_slice (.ofNormed E) hω x₀ P I.isOpen hI hlam hpos (subset_speedCone_normedSlab hlam hω x₀ P hP) hne ha

include hI hlam hpos hω hP ha in
/-- **`thm:slab` (3) for `N = E`**, without the energy criterion. -/
theorem eq_of_determined_normedSlab (hne : ∀ p, (coneAt P.causal.carrier p).Nonempty) {B : Type*}
    {Eq : Equation (slabOpens E I) B} {u v : slabOpens E I → B} (hp : P.causality.DeterminedByPast Eq u)
    (hf : P.causality.DeterminedByFuture Eq u) (hv : Eq.IsSolution v) {O : Set (slabOpens E I)}
    (hO : O ∈ 𝓝ˢ {p : slabOpens E I | p.1.1 = a}) (huv : EqOn v u O) : v = u :=
  (normedSlab E I).eq_of_determined (.ofNormed E) hω x₀ P I.isOpen hI hlam hpos (subset_speedCone_normedSlab hlam hω x₀ P hP) hne ha hp hf
    hv hO huv

end Theorem

end Causal
