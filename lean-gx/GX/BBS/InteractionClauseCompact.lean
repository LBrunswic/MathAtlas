import GX.BBS.SphereOfCollision
import GX.BBS.InteractionClause

/-!
# BBS l.1040–1042 at an interaction: all the local models read the same curves, and the future of the vertex of `e(Σ)` for the curves of record is `e(ℍ⁺)`, `Σ` compact

Target `T-bbs-vertex-germ-rigidity-general` (`roadmap/roadmap.toml`; research target, no ledger row is claimed).
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1026–1042 (`sub.futpast`). 0 `sorry`, standard axioms only.

> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to $M$, is the open
> domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in $e(\Sigma_{x})$ is $e(\HH^-_{x})$.

A curve of record (`GX.SingularChartStructure.IsCurveV`, DEC-269 (c)) reads its clause at an interaction in some local
model `e(Σ')`. This file says what the future of the vertex of `e(Σ)` is for these curves, `Σ` compact and Hausdorff,
`𝒮 = ∅`. A scaffold module stated it for every `Σ`, with one `sorry`, from 2026-11-29 to 2027-01-02: without
compactness it is false, SCOPE (a).

## Main declarations

* `GX.LiftedSingularHSStructure.ClauseIn.transfer`, germ independence at an interaction, which is the hidden step of
  l.1040–1042: of two local models of a singular κ-spacetime at one point, `e(Σ)` with `Σ` compact and `e(Σ')`, both of
  surfaces, if a curve satisfies the vertex clause in the second, it satisfies it in the first. Singular points are
  allowed, and `κ` is any real number.
* `GX.LiftedSingularHSStructure.isCurveV_iff_isVCurve`: for `Σ` compact, Hausdorff, `𝒮 = ∅`, the curves of record of
  `e(Σ)` are the model's own curves (`GX.LiftedSingularHSStructure.IsVCurve`), for every `κ` and every relation
  invariant under `G_κ`. Nothing is asked of the models in which the curves are read.
* `GX.LiftedSingularHSStructure.chronFutureV_vertex_of_compact`, `chronPastV_vertex_of_compact`: so the future of the
  vertex is `e(ℍ⁺)`, its past `e(ℍ⁻)` (`κ = −1`).
* `GX.LiftedSingularHSStructure.notMem_O_of_isClosedCurveV`: and no closed causal curve of record passes through the
  vertex (every `κ`).
* `GX.compactSpace_of_vertex_germ`, `t2Space_of_vertex_germ`, `sing_eq_empty_of_vertex_germ`: a local model `e(Σ')` of
  the vertex of `e(Σ)` has `Σ'` compact, Hausdorff, without singular points, if `Σ` is so.
* `GX.chronFutureV_vertex_hs2`: the instance `Σ = HS²`.

## The proof

The change of model `Ψ` is an isomorphism of neighbourhoods of the two vertices. A small sphere `r' = constant` of
`e(Σ')` is a closed part of the image of a compact ball of `e(Σ)`, so `Σ'` is compact. Then the reading of `Ψ` near every
point close to the vertex is an `h ∈ G_κ` with `h p₀ = p₀` (`GX.SphereOfCollision.Germ.base_eq`). So the developed values
of a point in the two models are `q` and `h q` (`GX.eventually_exists_devVal`), and a relation invariant under `G_κ` holds
between `p₀` and `q` if and only if it holds between `p₀` and `h q`.

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ_x` is « actually homeomorphic to the 2-sphere » (l.964–965), « the HS-sphere » (l.987) | ⚠ weakened: compact and Hausdorff |
| `x` an interaction of `M`, `e(Σ_x)` its local model | ✓ for the clause (`ClauseIn.transfer`, any `M`); ⚠ the two equalities are at the vertex of `e(Σ)`, `𝒮 = ∅` |
| « the local future of `x` » | ✓ `chronFutureV`, the curves of record |

## SCOPE (disclosed)

* **(a) Compactness is needed** (by hand, not in Lean). `X₋₁ = {−X² − t² + x² + y² = −1}`, the coordinates of a point
  are written `(X, t, x, y)`, `p₀ = (1, 0, 0, 0)`. Let `Σ`
  be the open disc of the directions `(t, x, y)` with `y > 0`, `|t| < 2y`, lifted on the plane `y = 1`: then `r = y(u)`,
  which goes to 0 along the whole line `t = y = 0`. Let `h` be a boost of the plane `(X, x)`. It fixes `t` and `y`, and
  `h p₀ = (c, 0, s, 0) ≠ p₀`. On `X₋₁`, `X² − x² = 1 + y² − t²`, positive when `y` is small, so `h` preserves the set
  `X > 0`, `|t| < 2y`, `0 < y < 1/2`. There `y ≤ r ≤ 2y`. So `h`, with vertex to vertex, is an
  isomorphism of a neighbourhood of the vertex of `e(Σ)` onto itself, and `h p₀ ≠ p₀`. Take a point `q = Ξ(τ(3/2, 0, 1))`,
  `τ > 0` small. The curve `h⁻¹ Ξ(s τ(3/2, 0, 1))`, `s ∈ [0, 1]`, starts at the vertex, is time-like, and satisfies the
  vertex clause in the model `h`. Its end `h⁻¹ q` has `X = c X(q) > 1`, so its direction from `p₀` is space-like: it is in
  the future of the vertex and not in `e(ℍ⁺)`.
* **(b) `𝒮 = ∅`** in the equalities. For the paper a vertex with `Σ = HS²` is a regular
  point; the library declares it singular. With singular points, `ClauseIn.transfer` gives the vertex, the own curves are
  in `GX.BBS.VertexOwnFutures`, and the two equalities, at every interaction, in `GX.BBS.InteractionFutures`, for the
  curves read in the suspensions of singular HS-surfaces.
* **(c)** With singular points, both models are supposed surfaces (the paper's are). `GX.SingularChartStructure.VertexClause`
  admits any lifted structure; for `𝒮 = ∅` this is proved to change nothing.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.SphereOfCollision

namespace GX

/-! ## 1. The clause read in one model -/

section Clause

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

namespace LiftedSingularHSStructure

/-- **The vertex clause read in one model**: the body of `GX.SingularChartStructure.VertexClause`, for a given model
`e(Σ)` and a given `φ : M → e(Σ)`. -/
def ClauseIn (B : LiftedSingularHSStructure S) (κ : ℝ) (φ : OpenPartialHomeomorph M (Susp S))
    (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ ε > 0, (∀ s₁ ∈ parWin s ε, γ s₁ ∈ φ.source) ∧
    ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
      (φ (γ s₁) ∈ (Susp.O : Set (Susp S)) ∨ φ (γ s₂) ∈ (Susp.O : Set (Susp S))) →
      ∀ q₁ q₂, B.IsVDevVal κ (φ (γ s₁)) q₁ → B.IsVDevVal κ (φ (γ s₂)) q₂ → R q₁ q₂

theorem vertexClause_iff {A : SingularKStructure κ M} {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} {s : ℝ} :
    A.VertexClause R γ s ↔ ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S)
      (φ : OpenPartialHomeomorph M (Susp S)), A.IsIso (B.kSuspStructure κ) φ ∧ φ (γ s) ∈ (Susp.O : Set (Susp S)) ∧
        B.ClauseIn κ φ R γ s := Iff.rfl

end LiftedSingularHSStructure

end Clause

/-! ## 2. The other model of a compact surface -/

section Other

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- The sphere of radius `r` of `e(Σ')` is in the image of the compact ball of `e(Σ)`. -/
theorem exists_sphere_subset [CompactSpace S] {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S}
    (hx₀ : x₀ ∈ Ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S'))) :
    ∃ K : Set (Susp S'), IsCompact K ∧ K ⊆ Ψ.target ∧ ∃ r : ℝ≥0, 0 < r ∧ ∀ σ : S', Susp.mk (σ, r) ∈ K := by
  obtain ⟨ε, hε, hεs⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_source hO hx₀
  have hsub : (Susp.mk '' (univ ×ˢ Icc 0 (ε / 2)) : Set (Susp S)) ⊆ Ψ.source := by
    rintro _ ⟨⟨σ, r⟩, ⟨-, -, hr⟩, rfl⟩
    exact hεs (show r < ε from hr.trans_lt (half_lt_self hε))
  have hK : IsCompact (Susp.mk '' (univ ×ˢ Icc 0 (ε / 2)) : Set (Susp S)) :=
    (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  have hball : (Susp.ball (ε / 2) : Set (Susp S)) ⊆ Susp.mk '' (univ ×ˢ Icc 0 (ε / 2)) := by
    rw [← Susp.image_univ_prod_Iio]
    exact image_mono (Set.prod_mono_right fun r hr => ⟨zero_le, le_of_lt hr⟩)
  have hopen : IsOpen (Ψ '' (Susp.ball (ε / 2))) :=
    Ψ.isOpen_image_of_subset_source (Susp.isOpen_ball _) (hball.trans hsub)
  obtain ⟨δ, hδ, hδs⟩ := Susp.exists_ball_subset_of_isOpen hopen hO'
    (mem_image_of_mem _ (Susp.O_subset_ball (half_pos hε) hO))
  refine ⟨_, hK.image_of_continuousOn (Ψ.continuousOn.mono hsub), ?_, δ / 2, half_pos hδ, fun σ => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact Ψ.map_source (hsub hz)
  · exact image_mono hball (hδs (show δ / 2 < δ from half_lt_self hδ))

/-- **A local model of the vertex of `e(Σ)`, `Σ` compact, is compact.** -/
theorem compactSpace_of_vertex_germ [CompactSpace S] {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S}
    (hx₀ : x₀ ∈ Ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S'))) :
    CompactSpace S' := by
  obtain ⟨K, hK, -, r, hr, hrK⟩ := exists_sphere_subset hx₀ hO hO'
  have hT : IsCompact (K ∩ {y : Susp S' | y.r = r}) :=
    hK.inter_right (isClosed_singleton.preimage Susp.continuous_r)
  have h1 : Susp.dir '' (K ∩ {y : Susp S' | y.r = r}) = univ := by
    refine eq_univ_of_forall fun σ => ⟨Susp.mk (σ, r), ⟨hrK σ, rfl⟩, Susp.dir_mk_of_pos hr⟩
  refine ⟨h1 ▸ hT.image_of_continuousOn fun y hy => ?_⟩
  exact (Susp.continuousAt_dir (show 0 < y.r by rw [show y.r = r from hy.2]; exact hr)).continuousWithinAt

/-- **And it is Hausdorff**, if `Σ` is. -/
theorem t2Space_of_vertex_germ [CompactSpace S] [T2Space S] {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')}
    {x₀ : Susp S} (hx₀ : x₀ ∈ Ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp S)))
    (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S'))) : T2Space S' := by
  obtain ⟨K, -, hKt, r, hr, hrK⟩ := exists_sphere_subset hx₀ hO hO'
  refine T2Space.of_injective_continuous (f := fun σ : S' => Ψ.symm (Susp.mk (σ, r))) (fun σ τ h => ?_) ?_
  · have := Ψ.symm.injOn (hKt (hrK σ)) (hKt (hrK τ)) h
    exact congrArg Prod.fst (Susp.eq_of_mk_eq_of_pos this hr)
  · exact continuous_iff_continuousAt.2 fun σ => ContinuousAt.comp (f := fun σ : S' => Susp.mk (σ, r))
      (Ψ.continuousAt_symm (hKt (hrK σ))) (Susp.continuous_mk_left r).continuousAt

/-- **Without singular points, Hausdorff is enough**: a lifted singular HS-structure with `𝒮 = ∅` on a Hausdorff
space is a lifted singular HS-surface. -/
theorem isLiftedSingularHSSurface_of_sing_eq_empty [T2Space S] {B : LiftedSingularHSStructure S} (hB : B.sing = ∅) :
    IsLiftedSingularHSSurface S B := by
  refine ⟨⟨inferInstance, fun x => ?_⟩, ?_, fun x hx => by rw [hB] at hx; exact hx.elim⟩
  · obtain ⟨_, ⟨a, -, rfl⟩, hx⟩ := mem_support.1 (show x ∈ support (LiftedChart.chart '' B.atlas) by
      rw [B.support_eq, hB]; exact notMem_empty x)
    obtain ⟨e, he⟩ := isTopologicalSurface_hs2.exists_chart (a.chart x)
    exact ⟨a.chart.trans e, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, he⟩⟩
  · rw [hB]; infer_instance

/-- **A local model of the vertex of `e(Σ)` has no singular point, if `Σ` has none**: the singular set of `e(Σ')`
contains whole rays. -/
theorem sing_eq_empty_of_vertex_germ {κ : ℝ} {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
    (hB : B.sing = ∅) {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S} (hx₀ : x₀ ∈ Ψ.source)
    (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S')))
    (hΨ : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) : B'.sing = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun σ hσ => ?_
  obtain ⟨δ, hδ, hδs⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_target hO' (Ψ.map_source hx₀)
  have hr : 0 < δ / 2 := half_pos hδ
  have ht : Susp.mk (σ, δ / 2) ∈ Ψ.target := hδs (show δ / 2 < δ from half_lt_self hδ)
  have h1 : Susp.mk (σ, δ / 2) ∈ B'.kSuspSing := (B'.mk_mem_kSuspSing_iff (q := (σ, δ / 2)) hr).2 hσ
  have h2 : Ψ.symm (Susp.mk (σ, δ / 2)) ∈ (B.kSuspStructure κ).sing :=
    (hΨ.1 _ (Ψ.map_target ht)).1 (by rw [Ψ.right_inv ht]; exact h1)
  have h3 : Ψ.symm (Susp.mk (σ, δ / 2)) ∈ (Susp.O : Set (Susp S)) := by
    rcases h2 with h | ⟨q, ⟨hq, -⟩, -⟩
    · exact h
    · rw [hB] at hq; exact hq.elim
  have h4 : Susp.mk (σ, δ / 2) = Ψ x₀ := by rw [← Ψ.right_inv ht, Susp.eq_of_mem_O h3 hO]
  have h5 : Susp.mk (σ, δ / 2) ∈ (Susp.O : Set (Susp S')) := h4 ▸ hO'
  exact hr.ne' h5

end Other

/-! ## 3. All the models at an interaction read the same clause -/

section Independence

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}

theorem eventually_parWin {X : Type*} [TopologicalSpace X] {γ : ℝ → X} (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {t : Set X} (ht : t ∈ 𝓝 (γ s)) : ∃ ε > 0, ∀ u ∈ parWin s ε, γ u ∈ t := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ s hs).preimage_mem_nhdsWithin ht)
  refine ⟨ε, hε, fun u hu => h ⟨?_, hu.2⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hu.1.1, hu.1.2]

/-- **The values in two models differ by an element of `G_κ` which fixes `p₀`.** Near the vertex of `e(Σ)`, a point
has, in the two models, developed values `q` and `h q`, with `h p₀ = p₀`. -/
theorem eventually_exists_devVal [CompactSpace S] (hB : IsLiftedSingularHSSurface S B)
    (hB' : IsLiftedSingularHSSurface S' B') {Ψ : OpenPartialHomeomorph (Susp S) (Susp S')} {x₀ : Susp S}
    (hx₀ : x₀ ∈ Ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp S))) (hO' : Ψ x₀ ∈ (Susp.O : Set (Susp S')))
    (hΨ : (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) Ψ) :
    ∀ᶠ z in 𝓝 x₀, ∀ q, B.IsVDevVal κ z q → ∃ h : kGroup κ 2, h.1 (kBase 2) = kBase 2 ∧ B'.IsVDevVal κ (Ψ z) (h.1 q) ∧
      q ∈ kModel κ 2 := by
  haveI := compactSpace_of_vertex_germ hx₀ hO hO'
  haveI := hB.1.t2Space
  haveI := hB'.1.t2Space
  obtain ⟨ε, hε, hεs⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_source hO hx₀
  obtain ⟨ε', hε', hεt⟩ := Susp.exists_ball_subset_of_isOpen Ψ.open_target hO' (Ψ.map_source hx₀)
  have h : Germ κ B B' Ψ ε ε' := ⟨hΨ, hε, hε', hεs, hεt, fun x hx => by rw [Susp.eq_of_mem_O hx hO]; exact hO',
    fun x hx => by rw [Susp.eq_of_mem_O hx hO', Ψ.left_inv hx₀]; exact hO⟩
  filter_upwards [(Susp.isOpen_ball ε).mem_nhds (Susp.O_subset_ball hε hO),
    (Ψ.continuousAt hx₀) ((Susp.isOpen_ball ε').mem_nhds (Susp.O_subset_ball hε' hO'))] with z hz hz' q hq
  rcases hq with ⟨hzs, a, ha, hza, rfl⟩ | ⟨hzO, rfl⟩
  · have hzs' : Ψ z ∉ (B'.kSuspStructure κ).sing := fun hc => hzs ((hΨ.1 z (hεs hz)).1 hc)
    obtain ⟨_, ⟨b, hb, rfl⟩, hzb⟩ := (B'.kSuspStructure κ).exists_chart hzs'
    obtain ⟨σ, r, hr, hσ, rfl⟩ := exists_mk_of_mem hza
    have er : Susp.mk (σ, r) = ray σ (r : ℝ) := by rw [ray, Real.toNNReal_coe]
    obtain ⟨g, hg⟩ := exists_reads hΨ (fits_of_mem ha) (fits_of_mem hb) (hεs hz) hza hzb
    have hr' : (r : ℝ) ∈ Ioo (0 : ℝ) ε := ⟨NNReal.coe_pos.2 hr, NNReal.coe_lt_coe.2 hz⟩
    have hbase := h.base_eq hB hB' (fits_of_mem ha) hσ hr' (by rw [← er]; exact hz') (fits_of_mem hb)
      (by rw [← er]; exact hzb) (by rw [← er]; exact hg)
    refine ⟨g, hbase, Or.inl ⟨hzs', b, hb, hzb, ?_⟩, (a.kConeChart κ _).2⟩
    exact (congrArg Subtype.val hg.self_of_nhds).symm
  · exact ⟨1, rfl, Or.inr ⟨h.vertex z hzO, rfl⟩, kBase_mem κ⟩

/-- **Germ independence at an interaction**: let `φ`, `φ'` be two local models of `M` at `x = γ s`, `Σ` compact, both
surfaces; the vertex clause read in the second gives the vertex clause read in the first, for every relation
invariant under `G_κ`. Singular points are allowed, and `κ` is any real number. -/
theorem LiftedSingularHSStructure.ClauseIn.transfer [CompactSpace S] (hB : IsLiftedSingularHSSurface S B)
    (hB' : IsLiftedSingularHSSurface S' B') {A : SingularKStructure κ M} {φ : OpenPartialHomeomorph M (Susp S)}
    {φ' : OpenPartialHomeomorph M (Susp S')} (hφ : A.IsIso (B.kSuspStructure κ) φ)
    (hφ' : A.IsIso (B'.kSuspStructure κ) φ') {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hx : γ s ∈ φ.source)
    (hO : φ (γ s) ∈ (Susp.O : Set (Susp S))) (hO' : φ' (γ s) ∈ (Susp.O : Set (Susp S')))
    (h : B'.ClauseIn κ φ' R γ s) : B.ClauseIn κ φ R γ s := by
  obtain ⟨ε₁, hε₁, hsrc, hcl⟩ := h
  have hx' : γ s ∈ φ'.source := hsrc s ⟨⟨by linarith, by linarith⟩, hs⟩
  have e : φ.symm (φ (γ s)) = γ s := φ.left_inv hx
  have hΨs : φ (γ s) ∈ (φ.symm.trans φ').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hx, by rw [mem_preimage, e]; exact hx'⟩
  have hev := eventually_exists_devVal hB hB' (Ψ := φ.symm.trans φ') (x₀ := φ (γ s)) hΨs hO
    (by show φ' (φ.symm (φ (γ s))) ∈ _; rw [e]; exact hO') (hφ.symm.trans hφ')
  obtain ⟨ε₂, hε₂, h₂⟩ := eventually_parWin hγ hs (inter_mem (φ.open_source.mem_nhds hx)
    ((φ.continuousAt hx) hev))
  have win : ∀ t ∈ parWin s (min ε₁ ε₂), t ∈ parWin s ε₁ ∧ t ∈ parWin s ε₂ := fun t ht =>
    ⟨⟨⟨by linarith [ht.1.1, min_le_left ε₁ ε₂], by linarith [ht.1.2, min_le_left ε₁ ε₂]⟩, ht.2⟩,
      ⟨⟨by linarith [ht.1.1, min_le_right ε₁ ε₂], by linarith [ht.1.2, min_le_right ε₁ ε₂]⟩, ht.2⟩⟩
  have val : ∀ t ∈ parWin s (min ε₁ ε₂), ∀ q, B.IsVDevVal κ (φ (γ t)) q → ∃ g : kGroup κ 2,
      g.1 (kBase 2) = kBase 2 ∧ B'.IsVDevVal κ (φ' (γ t)) (g.1 q) ∧ q ∈ kModel κ 2 := fun t ht q hq => by
    obtain ⟨g, h1, h2, h3⟩ := (h₂ t (win t ht).2).2 q hq
    refine ⟨g, h1, ?_, h3⟩
    have : (φ.symm.trans φ') (φ (γ t)) = φ' (γ t) := by
      show φ' (φ.symm (φ (γ t))) = _
      rw [φ.left_inv (h₂ t (win t ht).2).1]
    rw [← this]; exact h2
  have vert : ∀ t ∈ parWin s (min ε₁ ε₂), φ (γ t) ∈ (Susp.O : Set (Susp S)) → γ t = γ s := fun t ht hOt =>
    φ.injOn (h₂ t (win t ht).2).1 hx (Susp.eq_of_mem_O hOt hO)
  have hbase : ∀ t ∈ parWin s (min ε₁ ε₂), φ (γ t) ∈ (Susp.O : Set (Susp S)) → ∀ q, B.IsVDevVal κ (φ (γ t)) q →
      q = kBase 2 := fun t _ hOt q hq => by
    rcases hq with ⟨hns, -⟩ | ⟨-, rfl⟩
    · exact absurd (Or.inl hOt) hns
    · rfl
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => (h₂ t (win t ht).2).1, fun s₁ h₁ s₂ hs₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
  rcases hone with h1 | h1
  · obtain rfl := hbase s₁ h₁ h1 q₁ hq₁
    obtain ⟨g, g1, g2, -⟩ := val s₂ hs₂ q₂ hq₂
    have hv : φ' (γ s₁) ∈ (Susp.O : Set (Susp S')) := by rw [vert s₁ h₁ h1]; exact hO'
    have := hcl s₁ (win s₁ h₁).1 s₂ (win s₂ hs₂).1 h12 (Or.inl hv) _ _ (Or.inr ⟨hv, rfl⟩) g2
    rw [← g1] at this
    exact (hR g _ _ (kBase_mem κ)).1 this
  · obtain rfl := hbase s₂ hs₂ h1 q₂ hq₂
    obtain ⟨g, g1, g2, g3⟩ := val s₁ h₁ q₁ hq₁
    have hv : φ' (γ s₂) ∈ (Susp.O : Set (Susp S')) := by rw [vert s₂ hs₂ h1]; exact hO'
    have := hcl s₁ (win s₁ h₁).1 s₂ (win s₂ hs₂).1 h12 (Or.inr hv) _ _ g2 (Or.inr ⟨hv, rfl⟩)
    rw [← g1] at this
    exact (hR g _ _ g3).1 this

end Independence

/-! ## 4. The curves of record of `e(Σ)`, `Σ` compact without singular points -/

section Record

namespace LiftedSingularHSStructure

variable {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **The curves of record are the model's curves**, for `Σ` compact and Hausdorff with `𝒮 = ∅`, for every `κ` and
every relation invariant under `G_κ`. Nothing is asked of the models in which the clause of a curve is read. -/
theorem isCurveV_iff_isVCurve [CompactSpace S] [T2Space S] (hB : B.sing = ∅) {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) {γ : ℝ → Susp S} : (B.kSuspStructure κ).IsCurveV R γ ↔ B.IsVCurve κ R γ := by
  refine ⟨fun ⟨⟨hc, hreg, _⟩, hint⟩ => ⟨hc, hreg, fun s hs hsing => ?_⟩,
    B.isCurveV_of_isVCurve (B.not_isSingLinePoint_vertex hB κ)⟩
  have hO : γ s ∈ (Susp.O : Set (Susp S)) := by
    rcases hsing with h | ⟨q, ⟨hq, -⟩, -⟩
    · exact h
    · rw [hB] at hq; exact hq.elim
  refine ⟨hO, ?_⟩
  obtain ⟨S', _, B', φ, hφ, hO', hcl⟩ := hint s hs (B.isInteraction_vertex hB κ hO)
  have hx : γ s ∈ φ.source := by
    obtain ⟨ε, hε, h, -⟩ := hcl
    exact h s ⟨⟨by linarith, by linarith⟩, hs⟩
  haveI := t2Space_of_vertex_germ hx hO hO'
  have hS := isLiftedSingularHSSurface_of_sing_eq_empty hB
  have hS' := isLiftedSingularHSSurface_of_sing_eq_empty (sing_eq_empty_of_vertex_germ hB hx hO hO' hφ)
  obtain ⟨ε, hε, -, h⟩ := ClauseIn.transfer hS hS' (φ := OpenPartialHomeomorph.refl _)
    (B.kSuspStructure κ).isIso_refl hφ hR hc hs (mem_univ _) hO hO' hcl
  exact ⟨ε, hε, h⟩

/-- **l.1040–1042 at the vertex of `e(Σ)` for the curves of record, the future**: `Σ` compact and Hausdorff, `𝒮 = ∅`,
`κ = −1`. -/
theorem chronFutureV_vertex_of_compact [CompactSpace S] [T2Space S] (hB : B.sing = ∅) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.kSuspStructure (-1)).chronFutureV x = suspCone (B.hypRegion true) := by
  rw [← B.vChronFuture_vertex hx]
  ext y
  simp only [SingularChartStructure.chronFutureV, vChronFuture, mem_setOf_eq,
    B.isCurveV_iff_isVCurve hB (isKInvariant_klt (-1))]

/-- **l.1040–1042 at the vertex of `e(Σ)` for the curves of record, the past.** -/
theorem chronPastV_vertex_of_compact [CompactSpace S] [T2Space S] (hB : B.sing = ∅) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    (B.kSuspStructure (-1)).chronPastV x = suspCone (B.hypRegion false) := by
  rw [← B.vChronPast_vertex hx]
  ext y
  simp only [SingularChartStructure.chronPastV, vChronPast, mem_setOf_eq,
    B.isCurveV_iff_isVCurve hB (isKInvariant_klt (-1))]

/-- **No closed causal curve of record passes through the vertex** of `e(Σ)`, `Σ` compact and Hausdorff, `𝒮 = ∅`,
every `κ`. -/
theorem notMem_O_of_isClosedCurveV [CompactSpace S] [T2Space S] (hB : B.sing = ∅) (κ : ℝ) {γ : ℝ → Susp S}
    (hγ : (B.kSuspStructure κ).IsClosedCurveV (KLe κ) γ) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Susp.O : Set (Susp S)) :=
  B.not_isClosedVCurve_vertex κ ⟨(B.isCurveV_iff_isVCurve hB (isKInvariant_kle κ)).1 hγ.1, hγ.2⟩

end LiftedSingularHSStructure

/-- **The instance `Σ = HS²`**, the whole sphere of directions: the future of the vertex of `e(HS²)` for the curves of
record is `e(ℍ⁺)`, and it is not empty. -/
theorem chronFutureV_vertex_hs2 {x : Susp (HS 2)} (hx : x ∈ (Susp.O : Set (Susp (HS 2)))) :
    (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).chronFutureV x =
        suspCone (LiftedSingularHSStructure.hs2.hypRegion true) ∧
      (suspCone (LiftedSingularHSStructure.hs2.hypRegion true)).Nonempty := by
  have h := LiftedSingularHSStructure.hs2.chronFutureV_vertex_of_compact rfl hx
  obtain ⟨y, hy, -, hyc, -⟩ := exists_hs2_vertex_clause
  rw [Susp.eq_of_mem_O hy hx, h] at hyc
  exact ⟨h, _, hyc⟩

end Record

end GX
