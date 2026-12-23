import Lorentz.SecondFundamentalForm.Basic
import Lorentz.VacuumRestart

/-!
# The data `(ḡ, k̄)` of a spacelike hypersurface: determined by the first jet of the metric, kept by the isometries

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 3. No label is
marked. Served: `mghddef:globally_hyperbolic_development_ghd` (`Maximal_GHD2.tex:360`), and the argument « the first jets give
the same `(ḡ, k̄)` » of `Lorentz/VacuumRestart/LocalUniqueness.lean`, by hand there.

* `Metric.IsSpacelikeHypersurface.SameDataAt h τM h' τN x`: the hypersurfaces `ι : S → M` and `ι' : S → N` have the same
  induced metric and the same second fundamental form at `x`.
* `sameDataAt_of_firstJet`: **if `ι' = φ ∘ ι` near `x`, and `φ^* gN` and `gM` have in one chart the same first jet at `ι x`, and
  `dφ` maps the future to the future, then the data are the same at `x`.**
* `sameDataAt_of_isMorOn`: **naturality**: an isometry that preserves the time orientation, defined near `ι x`, carries `(ḡ, k̄)` to
  `(ḡ, k̄)`.
* `FirstJetAgree.sameDataAt`: the same from `FirstJetAgree`, the hypothesis of `LocalUniqueness`.
* `sameDataAt_of_coordIn_eq`: `(ḡ, k̄)` is determined by the first jet of the metric along the hypersurface (`φ = id`).
* `secondFundamentalForm_reverse`: the past normal gives `-k`: the time orientation cannot be dropped.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth metrics and hypersurfaces | ⚠ weakened: metrics of class C¹, `ι`, `ι'` and `φ` of class C² |
| `φ` an isometry | ⚠ weakened: `φ^* gN` and `gM` have the same first jet at the point |

## SCOPE (disclosed)

* The converse, from the data to the first jet, is in `SecondFundamentalForm/Converse.lean`, for smooth metrics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v v' w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type v'} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {gM : Metric E M} {gN : Metric E N} {ι : S → M} {ι' : S → N}

/-- The pull-back `φ^* g'` in a chart `e`, near a point, is the pull-back by `φ` read in charts. -/
theorem Metric.pullCoordIn_eventuallyEq {φ : M → N} {e : OpenPartialHomeomorph M E} {e' : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N) {p : M}
    (hp : p ∈ e.source) (hp' : φ p ∈ e'.source) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ p) :
    gN.pullCoordIn φ e =ᶠ[𝓝 (e p)] pullField (gN.coordIn e') (readIn e e' φ) := by
  have hev : ∀ᶠ z in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ z := by
    have h2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hφ
    exact h2.mono fun z hz ↦ hz.mdifferentiableAt one_ne_zero
  have hc := e.continuousAt_symm (e.map_source hp)
  rw [ContinuousAt, e.left_inv hp] at hc
  filter_upwards [e.open_target.mem_nhds (e.map_source hp), hc.eventually hev,
    hc.eventually (hφ.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hp'))] with z hz1 hz2 hz3
  exact Metric.pullCoordIn_eq_bilinearComp he he' hz1 hz3 hz2

namespace Metric.IsSpacelikeHypersurface

variable [FiniteDimensional ℝ E]

/-- **The two hypersurfaces have the same data `(ḡ, k̄)` at `x`**: the same induced metric, and the same second fundamental
form for the future unit normals. -/
structure SameDataAt (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (x : S) : Prop where
  induced_eq : ∀ v w : TangentSpace 𝓘(ℝ, F) x,
    gN.val (ι' x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x w) =
      gM.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x w)
  second_eq : ∀ v w : TangentSpace 𝓘(ℝ, F) x,
    h'.secondFundamentalForm τN x v w = h.secondFundamentalForm τM x v w

variable (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
  (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) {x : S} {φ : M → N}

omit [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) 1 N] [FiniteDimensional ℝ E] in
/-- `dι' = dφ ∘ dι` at a point near which `ι' = φ ∘ ι`. -/
theorem diffAt_of_eventuallyEq (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x))
    (hι : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) (heq : ι' =ᶠ[𝓝 x] φ ∘ ι) (v : F) :
    diffAt E F ι' x v = diffAt E E φ (ι x) (diffAt E F ι x v) := by
  have h1 := mfderiv_comp x hφ hι
  have h2 : (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι' x : F →L[ℝ] E) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (φ ∘ ι) x := heq.mfderiv_eq
  exact congrArg (fun L : F →L[ℝ] E ↦ L v) (h2.trans h1)

/-- **`dφ` maps the future unit normal to the future unit normal**, if `φ` is isometric at the point and `dφ` maps the future
to the future. -/
theorem unitNormal_of_isometric (hφ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x)) (heq : ι' =ᶠ[𝓝 x] φ ∘ ι)
    (hiso : ∀ v w : E, gN.form (φ (ι x)) (diffAt E E φ (ι x) v) (diffAt E E φ (ι x) w) = gM.form (ι x) v w)
    (hf : τN.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x) (τM.field (ι x)))) :
    (h'.unitNormal τN x : E) = diffAt E E φ (ι x) (h.unitNormal τM x) := by
  have h0 : ι' x = φ (ι x) := heq.self_of_nhds
  obtain ⟨ho, hu, hfut⟩ := h.unitNormal_spec τM x
  have hform : gN.form (ι' x) = gN.form (φ (ι x)) := by rw [h0]
  have hfield : ∀ (y z : N) (a : E), y = z → gN.form y (τN.field y) a = gN.form z (τN.field z) a := by
    rintro y _ a rfl; rfl
  refine (h'.eq_unitNormal τN (n := diffAt E E φ (ι x) (h.unitNormal τM x)) (fun v ↦ ?_) ?_ ?_).symm
  · change gN.form (ι' x) _ (diffAt E F ι' x v) = 0
    rw [diffAt_of_eventuallyEq hφ (h.contMDiff.mdifferentiable one_ne_zero x) heq, hform, hiso]
    exact ho v
  · change gN.form (ι' x) _ _ = -1
    rw [hform, hiso]
    exact hu
  · change gN.form (ι' x) (τN.field (ι' x)) _ < 0
    rw [hfield _ _ _ h0]
    have h1 : gN.form (φ (ι x)) (diffAt E E φ (ι x) (h.unitNormal τM x)) (diffAt E E φ (ι x) (h.unitNormal τM x)) = -1 := by
      rw [hiso]; exact hu
    refine gN.val_neg_of_val_neg (x := φ (ι x)) (t := diffAt E E φ (ι x) (τM.field (ι x))) (t' := τN.field (φ (ι x)))
      (v := diffAt E E φ (ι x) (h.unitNormal τM x)) hf.1 (τN.timelike _) ?_ ⟨?_, ?_⟩ ?_
    · rw [gN.symm]; exact hf.2
    · intro h2
      have h3 : diffAt E E φ (ι x) (h.unitNormal τM x) = 0 := h2
      rw [h3] at h1
      simp at h1
    · exact h1.le.trans (by norm_num)
    · exact (hiso _ _).trans_lt hfut.2

variable [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, E) 2 N] [IsManifold 𝓘(ℝ, F) 2 S]

/-- **`(ḡ, k̄)` is determined by the first jet of the metric.** `ι' = φ ∘ ι` near `x`; in one chart `e` at `ι x`, `φ^* gN`
and `gM` have the same values and the same first derivatives at the point `ι x`; `dφ` maps the future to the future there. Then
`ι'` and `ι` have the same induced metric and the same second fundamental form at `x`. -/
theorem sameDataAt_of_firstJet (hgM : gM.IsCkMetric 1) (hgN : gN.IsCkMetric 1)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι')
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ (ι x)) (heq : ι' =ᶠ[𝓝 x] φ ∘ ι) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hxe : ι x ∈ e.source)
    (hjet₀ : gN.pullCoordIn φ e (e (ι x)) = gM.coordIn e (e (ι x)))
    (hjet₁ : fderiv ℝ (gN.pullCoordIn φ e) (e (ι x)) = fderiv ℝ (gM.coordIn e) (e (ι x)))
    (hf : τN.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ (ι x) (τM.field (ι x)))) :
    h.SameDataAt τM h' τN x := by
  have h0 : ι' x = φ (ι x) := heq.self_of_nhds
  have hφd := hφ.mdifferentiableAt two_ne_zero
  have he1 := mem_atlas_one_of_two he
  have hiso : ∀ v w : E, gN.form (φ (ι x)) (diffAt E E φ (ι x) v) (diffAt E E φ (ι x) w) = gM.form (ι x) v w :=
    fun v w ↦ Metric.val_mfderiv_eq_of_pullCoordIn_eq he1 hxe hjet₀ v w
  have hdι := diffAt_of_eventuallyEq hφd (h.contMDiff.mdifferentiable one_ne_zero x) heq
  refine ⟨fun v w ↦ ?_, fun v w ↦ ?_⟩
  · change gN.form (ι' x) (diffAt E F ι' x v) (diffAt E F ι' x w) = _
    rw [hdι, hdι, h0, hiso]
    rfl
  -- charts
  set c := chartAt F x with hc
  set e' := chartAt E (φ (ι x)) with he'
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 2 S := IsManifold.chart_mem_maximalAtlas x
  have he'a : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 N := IsManifold.chart_mem_maximalAtlas _
  have he'1 := mem_atlas_one_of_two he'a
  have hx : x ∈ c.source := mem_chart_source F x
  have hxe' : φ (ι x) ∈ e'.source := mem_chart_source E _
  have hxe'' : ι' x ∈ e'.source := by rwa [h0]
  set ψ := readIn e e' φ with hψdef
  have hψ : ContDiffAt ℝ 2 ψ (e (ι x)) := contDiffAt_readIn hφ he he'a hxe hxe'
  have hψy : ψ (e (ι x)) = e' (φ (ι x)) := readIn_apply hxe
  have hy : readIn c e ι (c x) = e (ι x) := readIn_apply hx
  have hDψ : ∀ a, fderiv ℝ ψ (e (ι x)) (dchart e (ι x) a) = dchart e' (φ (ι x)) (diffAt E E φ (ι x) a) :=
    fderiv_readIn hφd he1 he'1 hxe hxe'
  have hpull := pullCoordIn_eventuallyEq (gN := gN) he1 he'1 hxe hxe' (hφ.of_le (by norm_num))
  have hinv : (gM.coordIn e (e (ι x))).IsInvertible := gM.isInvertible_coordIn he1 (e.map_source hxe)
  have hsurj : Function.Surjective (fderiv ℝ ψ (e (ι x))) := by
    refine (LinearMap.injective_iff_surjective (f := (fderiv ℝ ψ (e (ι x)) : E →ₗ[ℝ] E))).1 ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ hinv.injective ?_
    ext w
    rw [← hjet₀, hpull.self_of_nhds, pullField_apply]
    have hv : fderiv ℝ ψ (e (ι x)) v = 0 := hv
    rw [hv]; simp
  have hchart : (ψ ∘ readIn c e ι) =ᶠ[𝓝 (c x)] readIn c e' ι' := by
    have h1 : ∀ᶠ y in 𝓝 x, ι' y = φ (ι y) ∧ ι y ∈ e.source :=
      Filter.Eventually.and heq (hι.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe))
    have h2 := c.continuousAt_symm (c.map_source hx)
    rw [ContinuousAt, c.left_inv hx] at h2
    filter_upwards [h2.eventually h1] with z hz
    change e' (φ (e.symm (e (ι (c.symm z))))) = e' (ι' (c.symm z))
    rw [e.left_inv hz.2, hz.1]
  have key : fderiv ℝ ψ (e (ι x)) (hessIn gM ι c e x (dchart c x v) (dchart c x w)) =
      hessIn gN ι' c e' x (dchart c x v) (dchart c x w) := by
    have h1 := covHess_comp_left (B := gM.coordIn e) (B' := gN.coordIn e') (f := readIn c e ι) (z := c x) (ψ := ψ)
      (by rwa [hy]) (contDiffAt_readIn (hι x) hca he hx hxe)
      (by rw [hy, hψy]; exact hgN.differentiableAt_coordIn he'a (e'.map_source hxe')) (gN.coordIn_symm e' _)
      (by rw [hy, ← hjet₀]; exact hpull.self_of_nhds) (by rw [hy, ← hjet₁]; exact hpull.fderiv_eq)
      (by rwa [hy]) (by rw [hy, hψy]; exact gN.isInvertible_coordIn he'1 (e'.map_source hxe'))
      (by rwa [hy]) (dchart c x v) (dchart c x w)
    rw [hy] at h1
    refine h1.trans ?_
    rw [covHess_congr hchart]
    rfl
  rw [h'.secondFundamentalForm_eq_chart τN hgN hι' hca he'a hx hxe'',
    h.secondFundamentalForm_eq_chart τM hgM hι hca he hx hxe, neg_inj, ← key,
    h.unitNormal_of_isometric τM h' τN hφd heq hiso hf, h0, ← hDψ, ← hjet₀, hpull.self_of_nhds, pullField_apply, ← hψdef, hψy]

/-- **Naturality**: a map isometric near `ι x`, of class C², that preserves the time orientation, carries the data of `ι` at `x` to
those of `f ∘ ι`. -/
theorem sameDataAt_of_isMorOn (hgM : gM.IsCkMetric 1) (hgN : gN.IsCkMetric 1)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι') {n : ℕ∞ω} (hn : 2 ≤ n) {O : Opens M}
    (hf : τM.IsMorOn τN n O φ) (hxO : ι x ∈ O) (heq : ι' =ᶠ[𝓝 x] φ ∘ ι) : h.SameDataAt τM h' τN x := by
  set e := chartAt E (ι x) with he
  have hxe : ι x ∈ e.source := mem_chart_source E _
  have h1 : gN.pullCoordIn φ e =ᶠ[𝓝 (e (ι x))] gM.coordIn e := by
    have h2 := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at h2
    filter_upwards [h2.eventually (O.isOpen.mem_nhds hxO)] with y hy
    exact hf.toIsIsometricOn.pullCoordIn_eq hy
  have h0 : n ≠ 0 := (zero_lt_two.trans_le hn).ne'
  exact h.sameDataAt_of_firstJet τM h' τN hgM hgN hι hι' ((hf.contMDiffAt hxO).of_le hn) heq
    (IsManifold.chart_mem_maximalAtlas _) hxe h1.self_of_nhds h1.fderiv_eq
    ((hf.isFutureTimelike_iff h0 hxO).2 (τM.isFutureTimelike_field _))

/-- **The first jet of the metric along the hypersurface determines the data**, for two metrics `g`, `g'` on one manifold: in
one chart at `ι x` the coefficients have the same values and the same first derivatives at `ι x`, and the time orientations agree
there. -/
theorem sameDataAt_of_coordIn_eq {gM' : Metric E M} (h : gM.IsSpacelikeHypersurface F ι) (τ : TimeOrientation gM)
    (h' : gM'.IsSpacelikeHypersurface F ι) (τ' : TimeOrientation gM') (hg : gM.IsCkMetric 1) (hg' : gM'.IsCkMetric 1)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M) (hxe : ι x ∈ e.source)
    (hjet₀ : gM'.coordIn e (e (ι x)) = gM.coordIn e (e (ι x)))
    (hjet₁ : fderiv ℝ (gM'.coordIn e) (e (ι x)) = fderiv ℝ (gM.coordIn e) (e (ι x)))
    (hf : τ'.IsFutureTimelike (τ.field (ι x))) : h.SameDataAt τ h' τ' x := by
  have h1 : gM'.pullCoordIn id e = gM'.coordIn e :=
    funext fun y ↦ (TimeOrientation.IsMorOn.id τ' ∞ ⊤).toIsIsometricOn.pullCoordIn_eq trivial
  refine h.sameDataAt_of_firstJet τ h' τ' (φ := id) hg hg' hι hι contMDiffAt_id .rfl he hxe (by rwa [h1])
    (by rwa [h1]) ?_
  rw [mfderiv_id]; exact hf

end Metric.IsSpacelikeHypersurface

/-- **`FirstJetAgree`, the first-jet hypothesis of `LocalUniqueness`, gives the same `(ḡ, k̄)`** to `ι` and to `φ ∘ ι`. -/
theorem FirstJetAgree.sameDataAt {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {gN : Metric E N} {ι' : S → N} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
    [IsManifold 𝓘(ℝ, F) ∞ S] {τM : TimeOrientation gM} {τN : TimeOrientation gN} {φ : M → N} {T : Set M}
    (hjet : FirstJetAgree τM τN φ T) (h : gM.IsSpacelikeHypersurface F ι) (h' : gN.IsSpacelikeHypersurface F ι')
    (hgM : gM.IsCkMetric 1) (hgN : gN.IsCkMetric 1) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι)
    (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) 2 ι') {x : S} (hx : ι x ∈ T) (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 φ (ι x))
    (heq : ι' =ᶠ[𝓝 x] φ ∘ ι) : h.SameDataAt τM h' τN x := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le h2
  haveI : IsManifold 𝓘(ℝ, F) 2 S := .of_le h2
  have hxe : ι x ∈ (chartAt E (ι x)).source := mem_chart_source E _
  exact h.sameDataAt_of_firstJet τM h' τN hgM hgN hι hι' hφ heq (IsManifold.chart_mem_maximalAtlas _) hxe
    (hjet.coordIn_eq _ hx _ (IsManifold.chart_mem_maximalAtlas _) hxe)
    (hjet.fderiv_eq _ hx _ (IsManifold.chart_mem_maximalAtlas _) hxe) (hjet.isFutureTimelike _ hx)

namespace Metric.IsSpacelikeHypersurface

variable [FiniteDimensional ℝ E] (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)

/-- The future unit normal of the reversed time orientation is `-N`. -/
theorem unitNormal_reverse (x : S) : (h.unitNormal τM.reverse x : E) = -(h.unitNormal τM x : E) := by
  obtain ⟨ho, hu, hfut⟩ := h.unitNormal_spec τM x
  have key : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (a b : E), B (-a) b = -B a b ∧ B (-a) (-b) = B a b := fun B a b ↦ by simp
  refine (h.eq_unitNormal τM.reverse (n := (-(h.unitNormal τM x : E) : E)) (fun v ↦ ?_) ?_ ?_).symm
  · change gM.form (ι x) (-(h.unitNormal τM x : E)) (diffAt E F ι x v) = 0
    exact ((key _ _ _).1).trans (neg_eq_zero.2 (ho v))
  · change gM.form (ι x) (-(h.unitNormal τM x : E)) (-(h.unitNormal τM x : E)) = -1
    exact ((key _ _ _).2).trans hu
  · change gM.form (ι x) (-(τM.field (ι x) : E)) (-(h.unitNormal τM x : E)) < 0
    exact ((key _ _ _).2).trans_lt hfut.2

/-- **With the past unit normal the second fundamental form is `-k`.** -/
theorem secondFundamentalForm_reverse (x : S) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm τM.reverse x v w = -h.secondFundamentalForm τM x v w := by
  rw [secondFundamentalForm_apply, secondFundamentalForm_apply]
  have key : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (a a' b : E), a' = -a → -B a' b = - -B a b := by
    rintro B a _ b rfl; simp
  exact key _ _ _ _ (h.unitNormal_reverse τM x)

end Metric.IsSpacelikeHypersurface

end Lorentz
