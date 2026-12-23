import Lorentz.Hypersurface.Linear
import Lorentz.OpenFields
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Spacelike hypersurfaces: the definition, the induced Riemannian metric, the future unit normal

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 2. No label
is marked. Served: `mghddef:globally_hyperbolic_development_ghd` (`Maximal_GHD2.tex:360`),
`ι^*(g) = ḡ` and « the future normal » of `ι(M̄)`; Def 5.1 of 1507.00601.

> together with an embedding $\iota : \overline{M} \to M$ such that $\iota^*(g) = \bar{g}$ [and]
> $\iota^*(k) = \bar{k}$, where $k$ denotes the second fundamental form of $\iota(\overline{M})$ in $M$
> with respect to the future normal

* `Metric.IsSpacelikeHypersurface g F ι`: `ι : S → M` is C¹ and injective, `dim S + 1 = dim M`, and
  `ι^* g` is positive definite. `F` is the model space of `S`. That `ι` is an immersion is a consequence
  (`mfderiv_injective`). A higher regularity of `ι` is a hypothesis of its own, `ContMDiff … n ι`.
* `inducedMetric`: `ι^* g` as mathlib's `Bundle.ContMDiffRiemannianMetric`, C^m for `g` of class C^m and
  `ι` of class C^{m+1}; `inducedMetric₀` for a continuous `g` and `ι` of class C¹.
  `inducedEDist`: the distance of the induced metric, mathlib's `Manifold.riemannianEDist`.
* `unitNormal τ`: **the future unit normal field**, `isFutureUnitNormal_unitNormal`, unique
  (`eq_unitNormal`), a map `S → TM` that is continuous (`continuous_unitNormal`) and of class C^m for `g`
  of class C^m and `ι` of class C^{m+1} (`contMDiff_unitNormal`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `ι` an embedding | ⚠ weakened: injective and C¹; a topological embedding is asked where it is used |
| `M`, `S` Hausdorff, connected, second countable | ⚠ weakened: not used |
| `S` of dimension `d ≥ 1` | ⚠ weakened: `d = 0` is allowed |
| `M` time-oriented | ✓ carried by the unit normal; not used by the induced metric |

## SCOPE (disclosed)

* The second fundamental form is not here (T-lor-second-fundamental-form).
* `inducedEDist` is the infimum of the lengths of the C¹ curves of `S`, with values in `[0, ∞]`. That it is
  finite on a connected `S`, and that it generates the topology of `S`, is not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {g : Metric E M} {ι : S → M}

variable (E F) in
/-- The derivative of `ι : S → M` at `x`, as a linear map between the model spaces. -/
def diffAt (ι : S → M) (x : S) : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x

variable (F) in
/-- **A spacelike hypersurface** of `(M, g)`: an injective C¹ map `ι : S → M` from a manifold `S`
modelled on `F`, with `dim S + 1 = dim M` and `ι^* g` positive definite. The two last conditions make it
an immersion (`IsSpacelikeHypersurface.mfderiv_injective`). It need not be a topological embedding. -/
structure Metric.IsSpacelikeHypersurface (g : Metric E M) (ι : S → M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 1 ι
  injective : Function.Injective ι
  finrank_add_one : finrank ℝ F + 1 = finrank ℝ E
  val_pos : ∀ (x : S) (v : TangentSpace 𝓘(ℝ, F) x), v ≠ 0 →
    0 < g.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v)

namespace Metric.IsSpacelikeHypersurface

variable (h : g.IsSpacelikeHypersurface F ι)
include h

theorem diffAt_pos (x : S) {v : F} (hv : v ≠ 0) :
    0 < g.form (ι x) (diffAt E F ι x v) (diffAt E F ι x v) := h.val_pos x v hv

/-- **A spacelike hypersurface is an immersion.** -/
theorem mfderiv_injective (x : S) : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra h0
  have h1 := h.val_pos x v h0
  rw [hv] at h1
  simp at h1

theorem finiteDimensional_model [FiniteDimensional ℝ E] [Nonempty S] : FiniteDimensional ℝ F :=
  .of_injective (diffAt E F ι (Classical.arbitrary S) : F →ₗ[ℝ] E) (h.mfderiv_injective _)

end Metric.IsSpacelikeHypersurface

variable (E F) in
/-- The tangent hyperplane `dι(T_x S)`. -/
def tangentHyperplane (ι : S → M) (x : S) : Submodule ℝ E :=
  LinearMap.range (diffAt E F ι x : F →ₗ[ℝ] E)

theorem finrank_range_add_one {A : F →L[ℝ] E} (hF : finrank ℝ F + 1 = finrank ℝ E)
    (hA : Function.Injective A) :
    finrank ℝ (LinearMap.range (A : F →ₗ[ℝ] E)) + 1 = finrank ℝ E := by
  rw [LinearMap.finrank_range_of_inj (f := (A : F →ₗ[ℝ] E)) hA, hF]

theorem Metric.IsSpacelikeHypersurface.finrank_tangentHyperplane (h : g.IsSpacelikeHypersurface F ι)
    (x : S) : finrank ℝ (tangentHyperplane E F ι x) + 1 = finrank ℝ E :=
  finrank_range_add_one h.finrank_add_one (h.mfderiv_injective x)

theorem Metric.IsSpacelikeHypersurface.pos_of_mem (h : g.IsSpacelikeHypersurface F ι)
    (x : S) (v : E) (hv : v ∈ tangentHyperplane E F ι x) (h0 : v ≠ 0) : 0 < g.form (ι x) v v := by
  obtain ⟨u, rfl⟩ := hv
  refine h.diffAt_pos x fun hu ↦ h0 ?_
  rw [hu]
  exact map_zero _

/-! ### Coordinates at a point -/

section Coordinates

variable [IsManifold 𝓘(ℝ, F) 1 S]

/-- The change of coordinates from the preferred chart at `p₀` to the one at `p`, at `p`. -/
def fromCoord (p₀ p : M) : E →L[ℝ] E :=
  (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E p₀) (achart E p) p

/-- The change of coordinates from the preferred chart at `p` to the one at `p₀`, at `p`. -/
def toCoord (p₀ p : M) : E →L[ℝ] E :=
  (tangentBundleCore 𝓘(ℝ, E) M).coordChange (achart E p) (achart E p₀) p

theorem fromCoord_toCoord {p₀ p : M} (hp : p ∈ (chartAt E p₀).source) (v : E) :
    fromCoord p₀ p (toCoord p₀ p v) = v := by
  have h1 := (tangentBundleCore 𝓘(ℝ, E) M).coordChange_comp (achart E p) (achart E p₀) (achart E p) p
    ⟨⟨mem_chart_source E p, hp⟩, mem_chart_source E p⟩ v
  exact h1.trans ((tangentBundleCore 𝓘(ℝ, E) M).coordChange_self (achart E p) p (mem_chart_source E p) v)

theorem toCoord_fromCoord {p₀ p : M} (hp : p ∈ (chartAt E p₀).source) (v : E) :
    toCoord p₀ p (fromCoord p₀ p v) = v := by
  have h1 := (tangentBundleCore 𝓘(ℝ, E) M).coordChange_comp (achart E p₀) (achart E p) (achart E p₀) p
    ⟨⟨hp, mem_chart_source E p⟩, hp⟩ v
  exact h1.trans ((tangentBundleCore 𝓘(ℝ, E) M).coordChange_self (achart E p₀) p hp v)

variable (E) in
/-- `g ∘ ι` in coordinates at `x₀`. -/
def formCoord (g : Metric E M) (ι : S → M) (x₀ x : S) : E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) (ι x₀)
    ⟨ι x, g.val (ι x)⟩).2

variable (E F) in
/-- `dι` in coordinates at `x₀`. -/
def diffCoord (ι : S → M) (x₀ x : S) : F →L[ℝ] E :=
  inTangentCoordinates 𝓘(ℝ, F) 𝓘(ℝ, E) id ι (fun x ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) x₀ x

omit [TopologicalSpace S] in
theorem formCoord_apply {x₀ x : S} (hx : ι x ∈ (chartAt E (ι x₀)).source) (v w : E) :
    formCoord E g ι x₀ x v w = g.form (ι x) (fromCoord (ι x₀) (ι x) v) (fromCoord (ι x₀) (ι x) w) :=
  trivializationAt_form_apply (ι x₀) (ι x) hx (g.val (ι x)) v w

theorem diffCoord_apply {x₀ x : S} (hx : x ∈ (chartAt F x₀).source)
    (hx' : ι x ∈ (chartAt E (ι x₀)).source) (v : F) :
    diffCoord E F ι x₀ x v = toCoord (ι x₀) (ι x) (diffAt E F ι x (fromCoord x₀ x v)) :=
  congrArg (fun L : F →L[ℝ] E ↦ L v) (inTangentCoordinates_eq (I := 𝓘(ℝ, F)) (I' := 𝓘(ℝ, E))
    id ι (fun x ↦ mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) hx hx')

theorem fromCoord_diffCoord {x₀ x : S} (hx : x ∈ (chartAt F x₀).source)
    (hx' : ι x ∈ (chartAt E (ι x₀)).source) (v : F) :
    fromCoord (ι x₀) (ι x) (diffCoord E F ι x₀ x v) = diffAt E F ι x (fromCoord x₀ x v) := by
  rw [diffCoord_apply hx hx', fromCoord_toCoord hx']

variable {m n : ℕ∞ω}

omit [IsManifold 𝓘(ℝ, F) 1 S] in
theorem contMDiffAt_formCoord (hg : g.IsCkMetric m) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) m ι) (x₀ : S) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) m (formCoord E g ι x₀) x₀ :=
  (contMDiffAt_totalSpace.1 (ContMDiffAt.comp (g := fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ) x (g.val x))
    x₀ (hg (ι x₀)) (hι x₀))).2

theorem contMDiffAt_diffCoord (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n ι) (hmn : m + 1 ≤ n) (x₀ : S) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] E) m (diffCoord E F ι x₀) x₀ :=
  (hι x₀).mfderiv_const hmn

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ F] [IsManifold 𝓘(ℝ, F) 1 S] in
theorem eventually_mem_source (hι : Continuous ι) (x₀ : S) :
    ∀ᶠ x in 𝓝 x₀, x ∈ (chartAt F x₀).source ∧ ι x ∈ (chartAt E (ι x₀)).source :=
  Filter.Eventually.and ((chartAt F x₀).open_source.mem_nhds (mem_chart_source F x₀))
    (hι.continuousAt.preimage_mem_nhds
      ((chartAt E (ι x₀)).open_source.mem_nhds (mem_chart_source E (ι x₀))))

/-- The Gram matrix of `diffCoord` is that of `dι`. -/
theorem gram_coord {x₀ x : S} (hx : x ∈ (chartAt F x₀).source)
    (hx' : ι x ∈ (chartAt E (ι x₀)).source) (v w : F) :
    gram (formCoord E g ι x₀ x) (diffCoord E F ι x₀ x) v w =
      gram (g.form (ι x)) (diffAt E F ι x) (fromCoord x₀ x v) (fromCoord x₀ x w) := by
  rw [gram_apply, gram_apply, formCoord_apply hx', fromCoord_diffCoord hx hx',
    fromCoord_diffCoord hx hx']

theorem Metric.IsSpacelikeHypersurface.gram_coord_pos (h : g.IsSpacelikeHypersurface F ι) {x₀ x : S}
    (hx : x ∈ (chartAt F x₀).source) (hx' : ι x ∈ (chartAt E (ι x₀)).source) {v : F} (hv : v ≠ 0) :
    0 < gram (formCoord E g ι x₀ x) (diffCoord E F ι x₀ x) v v := by
  rw [gram_coord hx hx']
  refine h.diffAt_pos x fun h0 ↦ hv ?_
  rw [← toCoord_fromCoord hx v, h0, map_zero]

end Coordinates

/-! ### The induced Riemannian metric -/

section Induced

variable [IsManifold 𝓘(ℝ, F) 1 S] [FiniteDimensional ℝ F] {m : ℕ∞ω}

/-- A positive definite form of a finite-dimensional space bounds the norm. -/
theorem isVonNBounded_of_pos {G : F →L[ℝ] F →L[ℝ] ℝ} (h : ∀ v, v ≠ 0 → 0 < G v v) :
    Bornology.IsVonNBounded ℝ {v : F | G v v < 1} := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact (NormedSpace.isVonNBounded_iff ℝ).2 (Set.toFinite _).isBounded
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one)
    ((G.continuous.clm_apply continuous_id).continuousOn : ContinuousOn (fun v ↦ G v v) _)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  set c := G u u with hc
  have hc0 : 0 < c := h u hu0
  have h1 : ∀ v : F, c * ‖v‖ ^ 2 ≤ G v v := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h2 : c ≤ G (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hv0])
    simp only [map_smul, _root_.smul_apply, smul_eq_mul] at h2
    have h3 : 0 < ‖v‖ ^ 2 := by positivity
    calc c * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * G v v)) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right h2 h3.le
      _ = G v v := by field_simp
  refine (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_iff_forall_norm_le.2 ⟨1 + 1 / c, fun v hv ↦ ?_⟩)
  have h2 : c * ‖v‖ ^ 2 < 1 := (h1 v).trans_lt hv
  have h3 : ‖v‖ ^ 2 < 1 / c := by rw [lt_div_iff₀ hc0]; linarith
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

/-- **The induced metric `ι^* g`** of a spacelike hypersurface, as mathlib's Riemannian metric on the
tangent bundle of `S`: of class C^m when `g` is and `ι` is C^{m+1}. Use it by
`letI : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) := ⟨(h.inducedMetric hg hι).toRiemannianMetric⟩`. -/
def Metric.IsSpacelikeHypersurface.inducedMetric (h : g.IsSpacelikeHypersurface F ι)
    (hg : g.IsCkMetric m) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) (m + 1) ι) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) m F (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) where
  inner x := (gram (g.form (ι x)) (diffAt E F ι x) : F →L[ℝ] F →L[ℝ] ℝ)
  symm x v w := g.symm (ι x) _ _
  pos x v hv := h.val_pos x v hv
  isVonNBounded x := isVonNBounded_of_pos (F := F) (G := gram (g.form (ι x)) (diffAt E F ι x))
    fun v hv ↦ h.diffAt_pos x hv
  contMDiff x₀ := by
    have h1 := contMDiffAt_formCoord hg (hι.of_le le_self_add) x₀
    have h2 := contMDiffAt_diffCoord hι le_rfl x₀
    have h3 := (contDiff_gram (E := E) (F := F) (n := m)).contMDiff.contMDiffAt.comp x₀
      (h1.prodMk_space h2)
    refine (contMDiffAt_section (F := F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun x : S ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x₀).2
      (h3.congr_of_eventuallyEq ?_)
    filter_upwards [eventually_mem_source (E := E) (F := F) h.contMDiff.continuous x₀] with x hx
    ext v w
    exact (trivializationAt_form_apply x₀ x hx.1 _ v w).trans (gram_coord hx.1 hx.2 v w).symm

@[simp] theorem Metric.IsSpacelikeHypersurface.inducedMetric_inner (h : g.IsSpacelikeHypersurface F ι)
    (hg : g.IsCkMetric m) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) (m + 1) ι) (x : S)
    (v w : TangentSpace 𝓘(ℝ, F) x) : (h.inducedMetric hg hι).inner x v w =
      g.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x w) := rfl

/-- The induced metric, continuous, of a C¹ hypersurface in a manifold with a continuous metric. -/
def Metric.IsSpacelikeHypersurface.inducedMetric₀ (h : g.IsSpacelikeHypersurface F ι) :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) 0 F (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) :=
  h.inducedMetric g.isCkMetric_zero (by simpa using h.contMDiff)

/-- **The distance of the induced metric**, the infimum of the lengths of the C¹ curves of `S`. -/
def Metric.IsSpacelikeHypersurface.inducedEDist (h : g.IsSpacelikeHypersurface F ι) (x y : S) :
    ENNReal :=
  letI : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) :=
    ⟨h.inducedMetric₀.toRiemannianMetric⟩
  Manifold.riemannianEDist 𝓘(ℝ, F) x y

/-- The norm of the induced metric is `√ g(dι v, dι v)`. -/
theorem Metric.IsSpacelikeHypersurface.norm_eq (h : g.IsSpacelikeHypersurface F ι) (x : S)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    letI : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) :=
      ⟨h.inducedMetric₀.toRiemannianMetric⟩
    ‖v‖ = √(g.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v)) := by
  letI : RiemannianBundle (fun x : S ↦ TangentSpace 𝓘(ℝ, F) x) :=
    ⟨h.inducedMetric₀.toRiemannianMetric⟩
  rw [norm_eq_sqrt_real_inner]
  rfl

end Induced

/-! ### The future unit normal -/

section UnitNormal

variable [FiniteDimensional ℝ E] (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g)

theorem Metric.IsSpacelikeHypersurface.existsUnique_unitNormal
    (h : g.IsSpacelikeHypersurface F ι) (τ : TimeOrientation g) (x : S) :
    ∃! n : E, IsFutureUnitNormal (g.form (ι x)) (τ.field (ι x)) (tangentHyperplane E F ι x) n :=
  (g.isLorentzForm_form (ι x)).existsUnique_isFutureUnitNormal (τ.timelike (ι x))
    (h.finrank_tangentHyperplane x) (h.pos_of_mem x)

/-- **The future unit normal** of a spacelike hypersurface. -/
def Metric.IsSpacelikeHypersurface.unitNormal (x : S) : TangentSpace 𝓘(ℝ, E) (ι x) :=
  (h.existsUnique_unitNormal τ x).choose

theorem Metric.IsSpacelikeHypersurface.isFutureUnitNormal_unitNormal (x : S) :
    IsFutureUnitNormal (g.form (ι x)) (τ.field (ι x)) (tangentHyperplane E F ι x)
      (h.unitNormal τ x) := (h.existsUnique_unitNormal τ x).choose_spec.1

/-- The three properties of the unit normal: orthogonal to `dι`, unit timelike, future-directed. -/
theorem Metric.IsSpacelikeHypersurface.unitNormal_spec (x : S) :
    (∀ v : TangentSpace 𝓘(ℝ, F) x,
      g.val (ι x) (h.unitNormal τ x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) = 0) ∧
      g.val (ι x) (h.unitNormal τ x) (h.unitNormal τ x) = -1 ∧ τ.IsFutureTimelike (h.unitNormal τ x) := by
  have h1 := h.isFutureUnitNormal_unitNormal τ x
  refine ⟨fun v ↦ h1.orthogonal _ ⟨v, rfl⟩, h1.val_self, ?_, h1.future⟩
  exact h1.val_self.trans_lt (by norm_num)

/-- **Uniqueness of the future unit normal.** -/
theorem Metric.IsSpacelikeHypersurface.eq_unitNormal {x : S} {n : TangentSpace 𝓘(ℝ, E) (ι x)}
    (ho : ∀ v : TangentSpace 𝓘(ℝ, F) x, g.val (ι x) n (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) = 0)
    (hn : g.val (ι x) n n = -1) (hf : g.val (ι x) (τ.field (ι x)) n < 0) : n = h.unitNormal τ x := by
  refine IsFutureUnitNormal.unique (B := g.form (ι x)) (T := τ.field (ι x))
    (h.finrank_tangentHyperplane x) (h.pos_of_mem x) ⟨?_, hn, hf⟩ (h.isFutureUnitNormal_unitNormal τ x)
  rintro _ ⟨v, rfl⟩
  exact ho v

variable [IsManifold 𝓘(ℝ, F) 1 S] {m n : ℕ∞ω}

/-- **The future unit normal field is of class C^m** for a C^m metric and `ι` of class C^{m+1}, as a map
from `S` to the tangent bundle of `M`. -/
theorem Metric.IsSpacelikeHypersurface.contMDiff_unitNormal (hg : g.IsCkMetric m)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) n ι) (hmn : m + 1 ≤ n) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E).tangent m
      (fun x ↦ (⟨ι x, h.unitNormal τ x⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
  intro x₀
  haveI : Nonempty S := ⟨x₀⟩
  haveI := h.finiteDimensional_model
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hιm : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) m ι := hι.of_le (le_self_add.trans hmn)
  refine contMDiffAt_totalSpace.2 ⟨hιm x₀, ?_⟩
  -- the coordinates
  let ν : S → E := fun x ↦ toCoord (ι x₀) (ι x) (h.unitNormal τ x)
  let T : S → E := fun x ↦ toCoord (ι x₀) (ι x) (τ.field (ι x))
  let B := formCoord E g ι x₀
  let A := diffCoord E F ι x₀
  change ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) m ν x₀
  have hs := eventually_mem_source (E := E) (F := F) h.contMDiff.continuous x₀
  have hs₀ := hs.self_of_nhds
  -- `ν x` is the future unit normal of `A x`
  have hν : ∀ x, x ∈ (chartAt F x₀).source ∧ ι x ∈ (chartAt E (ι x₀)).source →
      IsFutureUnitNormal (B x) (T x) (LinearMap.range (A x : F →ₗ[ℝ] E)) (ν x) := fun x hx ↦ by
    have h1 := h.isFutureUnitNormal_unitNormal τ x
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      refine (formCoord_apply hx.2 _ _).trans ?_
      rw [fromCoord_toCoord hx.2]
      refine (congrArg _ (fromCoord_diffCoord hx.1 hx.2 v)).trans ?_
      exact h1.orthogonal _ ⟨_, rfl⟩
    · refine (formCoord_apply hx.2 _ _).trans ?_
      rw [fromCoord_toCoord hx.2]
      exact h1.val_self
    · refine (formCoord_apply hx.2 _ _).trans_lt ?_
      rw [fromCoord_toCoord hx.2, fromCoord_toCoord hx.2]
      exact h1.future
  have hAinj : ∀ x, x ∈ (chartAt F x₀).source ∧ ι x ∈ (chartAt E (ι x₀)).source →
      Function.Injective (A x) := fun x hx ↦ by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    by_contra h0
    have h1 := h.gram_coord_pos hx.1 hx.2 h0
    rw [gram_apply] at h1
    change 0 < B x (A x v) (A x v) at h1
    rw [hv] at h1
    simp at h1
  have huniq : ∀ x, x ∈ (chartAt F x₀).source ∧ ι x ∈ (chartAt E (ι x₀)).source → ∀ c,
      IsFutureUnitNormal (B x) (T x) (LinearMap.range (A x : F →ₗ[ℝ] E)) c → ν x = c := fun x hx c hc ↦ by
    refine (hν x hx).unique (finrank_range_add_one h.finrank_add_one (hAinj x hx)) ?_ hc
    rintro _ ⟨v, rfl⟩ h0
    refine h.gram_coord_pos hx.1 hx.2 fun hv ↦ h0 ?_
    rw [hv]
    exact map_zero _
  have hinv : ∀ x, x ∈ (chartAt F x₀).source ∧ ι x ∈ (chartAt E (ι x₀)).source →
      (gram (B x) (A x)).IsInvertible := fun x hx ↦
    isInvertible_of_pos fun v hv ↦ h.gram_coord_pos hx.1 hx.2 hv
  -- the candidate
  let c : S → E := fun x ↦ normalAt (B x) (A x) (ν x₀)
  have hB : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) m B x₀ := contMDiffAt_formCoord hg hιm x₀
  have hA : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] E) m A x₀ := contMDiffAt_diffCoord hι hmn x₀
  have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) m c x₀ :=
    ContMDiffAt.comp (g := fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (F →L[ℝ] E) ↦ normalAt p.1 p.2 (ν x₀))
      (f := fun x ↦ (B x, A x)) x₀
      (contDiffAt_normalAt (ν x₀) (hinv x₀ hs₀)).contMDiffAt (hB.prodMk_space hA)
  have hc₀ : c x₀ = ν x₀ := normalAt_of_orthogonal (ν x₀)
    (fun v ↦ (hν x₀ hs₀).orthogonal _ ⟨v, rfl⟩) (hinv x₀ hs₀)
  have hBc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) m (fun x ↦ B x (c x) (c x)) x₀ :=
    (hB.clm_apply hc).clm_apply hc
  have h1 : ∀ᶠ x in 𝓝 x₀, B x (c x) (c x) < 0 := by
    refine hBc.continuousAt.eventually_lt continuousAt_const ?_
    rw [hc₀]
    exact (hν x₀ hs₀).val_self.trans_lt (by norm_num)
  have hT : ContinuousAt T x₀ := by
    have h2 : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E).tangent 0
        (fun x ↦ (⟨ι x, τ.field (ι x)⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
      contMDiff_zero_iff.2 (τ.continuous_field.comp h.contMDiff.continuous)
    exact (contMDiffAt_totalSpace.1 (h2 x₀)).2.continuousAt
  have h2 : ∀ᶠ x in 𝓝 x₀, B x (T x) (c x) < 0 := by
    refine ((hB.continuousAt.clm_apply hT).clm_apply hc.continuousAt).eventually_lt
      continuousAt_const ?_
    rw [hc₀]
    exact (hν x₀ hs₀).future
  have h3 : ν =ᶠ[𝓝 x₀] fun x ↦ (√(-B x (c x) (c x)))⁻¹ • c x := by
    filter_upwards [hs, h1, h2] with x hx hx1 hx2
    refine huniq x hx _ (isFutureUnitNormal_smul ?_ hx1 hx2)
    rintro _ ⟨v, rfl⟩
    exact normalAt_orthogonal (hinv x hx) _ v
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h3
  have h4 : 0 < -B x₀ (c x₀) (c x₀) := neg_pos.2 h1.self_of_nhds
  have h5 : ContDiffAt ℝ m (fun r : ℝ ↦ (√(-r))⁻¹) (B x₀ (c x₀) (c x₀)) :=
    ((Real.contDiffAt_sqrt h4.ne').comp _ contDiffAt_id.neg).inv (Real.sqrt_pos.2 h4).ne'
  exact (ContMDiffAt.comp (g := fun r : ℝ ↦ (√(-r))⁻¹) x₀ h5.contMDiffAt hBc).smul hc

/-- **The future unit normal field is continuous**, for a continuous metric and a C¹ hypersurface. -/
theorem Metric.IsSpacelikeHypersurface.continuous_unitNormal :
    Continuous (fun x ↦ (⟨ι x, h.unitNormal τ x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
  (h.contMDiff_unitNormal τ g.isCkMetric_zero h.contMDiff (by simp)).continuous

end UnitNormal

end Lorentz
