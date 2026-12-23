import Lorentz.SecondFundamentalForm.NormalExp

/-!
# Two metrics with the same data `(ḡ, k̄)` have the same first jet, after a diffeomorphism fixing the hypersurface

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 5. No label is
marked.

* `exists_firstJetAgree_of_sameData`: **`ι : S → M` and `ι' : S → N` are embedded spacelike hypersurfaces of smooth
  time-oriented Lorentzian manifolds, with the same induced metric and the same second fundamental form. Then there is a
  diffeomorphism `φ` from an open neighbourhood of `ι(S)` onto an open neighbourhood of `ι'(S)`, with `φ ∘ ι = ι'`, such that `φ^* gN`
  and `gM` have the same first jet along `ι(S)`**, in every chart, and `dφ` maps the future to the future: `FirstJetAgree`, the hypothesis of
  `LocalUniqueness`. In the proof `φ` is the map `exp(s N) ↦ exp(s N')` (`normalExp`), and
  `firstJetAgree_of_normalExp` is the statement at one point, without embeddings.
* `exists_firstJetAgree_of_sameData_of_connected`: the case of a connected `S`, where nothing is asked of the topology of `M` and `N`
  but that they are Hausdorff.
* `sameData_iff_exists_firstJetAgree`: **`(ḡ, k̄)` is the first jet of the metric, up to these diffeomorphisms.**

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M`, `N` Hausdorff, smooth metrics | ✓ carried |
| `ι`, `ι'` embeddings | ✓ carried, topological embeddings, spacelike and smooth |
| `M`, `N` second countable | ⚠ weakened: `S` connected, or `ι(S)` and `ι'(S)` in open metrizable subsets |
| `S` closed | ⚠ weakened: not used |
| vacuum equation, constraints | ⚠ weakened: not used |

## SCOPE (disclosed)

* `M` and `N` are modelled on one space `E` and lie in one universe, as in `FirstJetAgree`.
* `φ` is not an isometry: only the first jets along `ι(S)` are equal. Second derivatives differ in general.
* `S` is not empty. By hand, the metrizable neighbourhoods always exist, also for `S` not connected: the components of `M` are open, and
  second countable by Geroch's theorem. In Lean this is used for a connected `S` only.
* « Embedding » cannot be weakened to « injective immersion »: `φ ∘ ι = ι'` makes `ι` an embedding as soon as `ι'` is one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### Injective local diffeomorphisms -/

section Glue

variable {EX HX X EY HY Y : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {I : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY}
  [TopologicalSpace Y] [ChartedSpace HY Y]

/-- A map injective on an open set `U`, and a local diffeomorphism at its points, is a diffeomorphism of `U` onto an open
set. -/
theorem exists_partialDiffeomorph_of_injOn [Nonempty X] {m : ℕ∞ω} {f : X → Y} {U : Set X} (hU : IsOpen U) (hinj : InjOn f U)
    (h : ∀ p ∈ U, IsLocalDiffeomorphAt I J m f p) :
    ∃ Θ : PartialDiffeomorph I J X Y m, Θ.source = U ∧ (Θ : X → Y) = f := by
  have key : ∀ p ∈ U, ∃ W ∈ 𝓝 (f p), W ⊆ f '' U ∧ ∃ Ψ : PartialDiffeomorph I J X Y m, W ⊆ Ψ.target ∧
      EqOn (Function.invFunOn f U) Ψ.symm W := by
    intro p hp
    obtain ⟨Ψ, hx, heq⟩ := h p hp
    let Ψ' := Ψ.toOpenPartialHomeomorph
    have h1 : IsOpen (Ψ' '' (Ψ'.source ∩ U)) := Ψ'.isOpen_image_source_inter hU
    refine ⟨Ψ' '' (Ψ'.source ∩ U), h1.mem_nhds ⟨p, ⟨hx, hp⟩, (heq hx).symm⟩, ?_, Ψ, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact ⟨q, hq.2, heq hq.1⟩
    · rintro _ ⟨q, hq, rfl⟩; exact Ψ'.map_source hq.1
    · rintro _ ⟨q, hq, rfl⟩
      have h2 : Ψ.symm (Ψ' q) = q := Ψ'.left_inv hq.1
      rw [h2]
      have h3 : Ψ' q = f q := (heq hq.1).symm
      rw [h3]
      exact hinj.leftInvOn_invFunOn hq.2
  refine ⟨{ toPartialEquiv := (hinj.bijOn_image).toPartialEquiv f U (f '' U)
            open_source := hU
            open_target := ?_
            contMDiffOn_toFun := fun p hp ↦ (h p hp).contMDiffAt.contMDiffWithinAt
            contMDiffOn_invFun := ?_ }, rfl, rfl⟩
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hW, hWU, -⟩ := key p hp
    exact mem_of_superset hW hWU
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨W, hW, -, Ψ, hWΨ, heq⟩ := key p hp
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.congr_of_eventuallyEq (f := Ψ.symm) ?_ (eventually_of_mem hW heq))
    exact (Ψ.symm.contMDiffOn _ (hWΨ (mem_of_mem_nhds hW))).contMDiffAt (Ψ.open_target.mem_nhds (hWΨ (mem_of_mem_nhds hW)))

end Glue

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Type w'} [TopologicalSpace S] [ChartedSpace F S]
  {gM : Metric E M} {gN : Metric E N} {ι : S → M} {ι' : S → N}

/-- The induced metric read in charts. -/
theorem Metric.IsSpacelikeHypersurface.pullField_readIn_apply (h : gM.IsSpacelikeHypersurface F ι)
    {c : OpenPartialHomeomorph S F} {e : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 S) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {x : S}
    (hx : x ∈ c.source) (hx' : ι x ∈ e.source) (v w : F) :
    pullField (gM.coordIn e) (readIn c e ι) (c x) v w =
      gM.form (ι x) (diffAt E F ι x (Metric.dsymm c (c x) v)) (diffAt E F ι x (Metric.dsymm c (c x) w)) := by
  have h2 : ∀ w, Metric.dchart c x (Metric.dsymm c (c x) w) = w := fun w ↦ by
    have h3 := Metric.dchart_comp_dsymm hc (c.map_source hx)
    rw [c.left_inv hx] at h3
    exact congrArg (fun L : F →L[ℝ] F ↦ L w) h3
  have hd := h.contMDiff.mdifferentiable one_ne_zero x
  rw [pullField_apply, readIn_apply hx]
  conv_lhs => rw [← h2 v, ← h2 w, fderiv_readIn hd hc he hx hx', fderiv_readIn hd hc he hx hx']
  exact (gM.val_eq_coordIn he hx' _ _).symm

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [IsManifold 𝓘(ℝ, F) ∞ S]
  [T2Space M] [T2Space N]

/-- **The first jet from the data, at a point.** A smooth map `φ` that sends `exp(s N)` to `exp(s N')` near `(0, x)`, for two hypersurfaces with
the same `(ḡ, k̄)`, identifies the first jets of the metrics at `ι x`, in every chart, and maps the future to the future. -/
theorem firstJetAgree_of_normalExp (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') {x : S}
    (hdata : ∀ᶠ y in 𝓝 x, h.SameDataAt τM h' τN y) {φ : M → N} (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ι x))
    (hφe : ∀ᶠ p in 𝓝 ((0 : ℝ), x), φ (h.normalExp τM p) = h'.normalExp τN p) : FirstJetAgree τM τN φ {ι x} := by
  haveI : Nonempty S := ⟨x⟩
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le h2i
  haveI : IsManifold 𝓘(ℝ, F) 2 S := .of_le h2i
  have hz := h.normalExp_zero τM hgM x
  have hz' := h'.normalExp_zero τN hgN x
  have hφ0 : φ (ι x) = ι' x := by
    have := hφe.self_of_nhds
    rwa [hz.2, hz'.2] at this
  -- charts
  set c := chartAt F x with hcdef
  set e' := chartAt E (ι' x) with he'def
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ S := IsManifold.chart_mem_maximalAtlas x
  have he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ N := IsManifold.chart_mem_maximalAtlas _
  have hc2 := IsManifold.maximalAtlas_subset_of_le h2i hc
  have hc1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 2) hc2
  have he'2 := IsManifold.maximalAtlas_subset_of_le h2i he'
  have he'1 := Metric.mem_atlas_one_of_two he'2
  have hx : x ∈ c.source := mem_chart_source F x
  have hx' : ι' x ∈ e'.source := mem_chart_source E _
  have hφx : φ (ι x) ∈ e'.source := by rwa [hφ0]
  have hφd := hφ.mdifferentiableAt (by simp)
  set Φ' : ℝ × F → E := fun p ↦ e' (h'.normalExp τN (p.1, c.symm p.2)) with hΦ'
  have hN' := h'.isNormalMap_normalExp τN hgN hι' hc he' hx hx'
  -- the statement in one chart
  have key : ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, ι x ∈ e.source →
      (gN.pullCoordIn φ e (e (ι x)) = gM.coordIn e (e (ι x)) ∧
        fderiv ℝ (gN.pullCoordIn φ e) (e (ι x)) = fderiv ℝ (gM.coordIn e) (e (ι x))) ∧
        diffAt E E φ (ι x) (h.unitNormal τM x) = (h'.unitNormal τN x : E) := by
    intro e he hxe
    have he2 := IsManifold.maximalAtlas_subset_of_le h2i he
    have he1 := Metric.mem_atlas_one_of_two he2
    set Φ : ℝ × F → E := fun p ↦ e (h.normalExp τM (p.1, c.symm p.2)) with hΦ
    have hN := h.isNormalMap_normalExp τM hgM hι hc he hx hxe
    have hy : readIn c e ι (c x) = e (ι x) := readIn_apply hx
    have hy' : readIn c e' ι' (c x) = e' (ι' x) := readIn_apply hx
    have hΦ0 : Φ (0, c x) = e (ι x) := by simp only [hΦ]; rw [c.left_inv hx, hz.2]
    set ψ := readIn e e' φ with hψdef
    have hψ : ContDiffAt ℝ 2 ψ (e (ι x)) := (contDiffAt_readIn hφ he he' hxe hφx).of_le h2i
    have hψy : ψ (e (ι x)) = e' (ι' x) := by rw [hψdef, readIn_apply hxe, hφ0]
    -- `ψ ∘ Φ = Φ'` near `(0, c x)`
    have hcomp : (ψ ∘ Φ) =ᶠ[𝓝 (0, c x)] Φ' := by
      have hc0' : Tendsto (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (𝓝 (0, c x)) (𝓝 (0, x)) := by
        have hc0 : ContinuousAt (fun p : ℝ × F ↦ (p.1, c.symm p.2)) (0, c x) :=
          continuousAt_fst.prodMk (ContinuousAt.comp (g := c.symm) (c.continuousAt_symm (c.map_source hx)) continuousAt_snd)
        have := hc0.tendsto
        rwa [c.left_inv hx] at this
      have hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), x), h.normalExp τM p ∈ e.source := by
        refine (h.eventually_normalExp τM hgM hι x).self_of_nhds.2.continuousAt.preimage_mem_nhds ?_
        rw [hz.2]; exact e.open_source.mem_nhds hxe
      filter_upwards [hc0'.eventually hφe, hc0'.eventually hsrc] with p hp hp'
      change e' (φ (e.symm (e (h.normalExp τM (p.1, c.symm p.2))))) = _
      rw [e.left_inv hp', hp]
    -- the data in charts
    have hg : pullField (gM.coordIn e) (readIn c e ι) =ᶠ[𝓝 (c x)] pullField (gN.coordIn e') (readIn c e' ι') := by
      have h1 : ∀ᶠ y in 𝓝 x, y ∈ c.source ∧ ι y ∈ e.source ∧ ι' y ∈ e'.source ∧ h.SameDataAt τM h' τN y :=
        Filter.Eventually.and (c.open_source.mem_nhds hx) (Filter.Eventually.and
          (hι.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)) (Filter.Eventually.and
          (hι'.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hx')) hdata))
      have h2 := c.continuousAt_symm (c.map_source hx)
      rw [ContinuousAt, c.left_inv hx] at h2
      filter_upwards [c.open_target.mem_nhds (c.map_source hx), h2.eventually h1] with z hz hzy
      obtain ⟨y, hyz⟩ : ∃ y, c.symm z = y := ⟨_, rfl⟩
      rw [hyz] at hzy
      have hcy : z = c y := by rw [← hyz, c.right_inv hz]
      subst hcy
      ext v w
      rw [h.pullField_readIn_apply hc1 he1 hzy.1 hzy.2.1, h'.pullField_readIn_apply hc1 he'1 hzy.1 hzy.2.2.1]
      exact (hzy.2.2.2.induced_eq _ _).symm
    have hdc : ∀ w : F, Metric.dchart c x w = w := fun w ↦ by rw [hcdef, Metric.dchart_chartAt]; rfl
    have hk : ∀ v w : F, gM.coordIn e (readIn c e ι (c x)) (Metric.dchart e (ι (c.symm (c x))) (h.unitNormal τM (c.symm (c x))))
          (covHess (gM.coordIn e) (readIn c e ι) (c x) v w) =
        gN.coordIn e' (readIn c e' ι' (c x)) (Metric.dchart e' (ι' (c.symm (c x))) (h'.unitNormal τN (c.symm (c x))))
          (covHess (gN.coordIn e') (readIn c e' ι') (c x) v w) := fun v w ↦ by
      have h1 := hdata.self_of_nhds.second_eq v w
      rw [h'.secondFundamentalForm_eq_chart τN (hgN.of_le (by simp)) (hι'.of_le h2i) hc2 he'2 hx hx',
        h.secondFundamentalForm_eq_chart τM (hgM.of_le (by simp)) (hι.of_le h2i) hc2 he2 hx hxe, neg_inj, hdc, hdc] at h1
      rw [c.left_inv hx, hy, hy']
      exact h1.symm
    have hBd : DifferentiableAt ℝ (gM.coordIn e) (e (ι x)) :=
      (hgM.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableAt_coordIn he2 (e.map_source hxe)
    have hBd' : DifferentiableAt ℝ (gN.coordIn e') (e' (ι' x)) :=
      (hgN.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiableAt_coordIn he'2 (e'.map_source hx')
    have hjet := hN.jet_eq hN' (by rwa [hy]) (gM.coordIn_symm e)
      (by rw [hy]; exact gM.isInvertible_coordIn he1 (e.map_source hxe)) (by rwa [hy']) (gN.coordIn_symm e')
      (by rw [hy']; exact gN.isInvertible_coordIn he'1 (e'.map_source hx')) hg hk
    -- `Φ'^* gN = Φ^* (ψ^* gN)`
    have hpull : pullField (gN.coordIn e') Φ' =ᶠ[𝓝 (0, c x)] pullField (pullField (gN.coordIn e') ψ) Φ := by
      have h0 : ∀ᶠ y in 𝓝 (Φ (0, c x)), DifferentiableAt ℝ ψ y := by
        rw [hΦ0]; exact eventually_differentiableAt hψ
      have h1 : ∀ᶠ p in 𝓝 (0, c x), DifferentiableAt ℝ ψ (Φ p) := hN.contDiffAt.continuousAt.eventually h0
      filter_upwards [hcomp.eventuallyEq_nhds, h1, eventually_differentiableAt hN.contDiffAt] with p hp hp1 hp2
      rw [← pullField_comp hp1 hp2]
      exact (pullField_congr hp).symm
    have hsurj : Function.Surjective (fderiv ℝ Φ (0, c x)) := by
      haveI := h.finiteDimensional_model
      have hdim : finrank ℝ (ℝ × F) = finrank ℝ E := by rw [finrank_prod, finrank_self, add_comm, h.finrank_add_one]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ Φ (0, c x) : ℝ × F →ₗ[ℝ] E)) hdim).1 (h.injective_fderiv_normalExp τM hgM hι hc he hx hxe)
    have hfin := jet_eq_of_pullField_jet_eq (P := gM.coordIn e) (P' := pullField (gN.coordIn e') ψ) (f := Φ) (z := (0, c x))
      (by rwa [hΦ0]) (by rw [hΦ0]; exact differentiableAt_pullField (by rwa [hψy]) hψ) hN.contDiffAt hsurj
      (hjet.1.trans hpull.self_of_nhds) (hjet.2.trans hpull.fderiv_eq)
    rw [hΦ0] at hfin
    have hpc := Metric.pullCoordIn_eventuallyEq (gN := gN) he1 he'1 hxe hφx (hφ.of_le (by simp))
    refine ⟨⟨hpc.self_of_nhds.trans hfin.1.symm, hpc.fderiv_eq.trans hfin.2.symm⟩, ?_⟩
    -- the normal
    have h1 := (h.normalExp_ray τM hgM hι hc he hx hxe).1
    have h2 := (h'.normalExp_ray τN hgN hι' hc he' hx hx').1
    have h3 : fderiv ℝ Φ' (0, c x) = (fderiv ℝ ψ (e (ι x))).comp (fderiv ℝ Φ (0, c x)) := by
      have h0 : DifferentiableAt ℝ ψ (Φ (0, c x)) := by rw [hΦ0]; exact hψ.differentiableAt two_ne_zero
      rw [← hcomp.fderiv_eq, fderiv_comp _ h0 (hN.contDiffAt.differentiableAt two_ne_zero), hΦ0]
    have h4 : fderiv ℝ ψ (e (ι x)) (Metric.dchart e (ι x) (h.unitNormal τM x)) =
        Metric.dchart e' (ι' x) (h'.unitNormal τN x) := by
      rw [← h1, ← h2]
      exact (congrArg (fun L : ℝ × F →L[ℝ] E ↦ L (1, 0)) h3).symm
    rw [hψdef, fderiv_readIn hφd he1 he'1 hxe hφx, hφ0] at h4
    exact (Metric.isInvertible_dchart he'1 hx').injective h4
  have hxe₀ : ι x ∈ (chartAt E (ι x)).source := mem_chart_source E _
  have key₀ := key _ (IsManifold.chart_mem_maximalAtlas (ι x)) hxe₀
  have hiso : ∀ v w : E, gN.form (φ (ι x)) (diffAt E E φ (ι x) v) (diffAt E E φ (ι x) w) = gM.form (ι x) v w :=
    fun v w ↦ Metric.val_mfderiv_eq_of_pullCoordIn_eq (IsManifold.chart_mem_maximalAtlas (ι x)) hxe₀ key₀.1.1 v w
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl e he hxe; exact (key e he hxe).1.1
  · rintro _ rfl e he hxe; exact (key e he hxe).1.2
  · rintro _ rfl
    obtain ⟨-, hu, hfut⟩ := h.unitNormal_spec τM x
    obtain ⟨-, hu', hfut'⟩ := h'.unitNormal_spec τN x
    have hT : gM.form (ι x) (τM.field (ι x)) (τM.field (ι x)) < 0 := τM.timelike (ι x)
    have h5 : gN.form (φ (ι x)) (diffAt E E φ (ι x) (τM.field (ι x))) (diffAt E E φ (ι x) (τM.field (ι x))) < 0 := by
      rw [hiso]; exact hT
    refine ⟨h5, ?_⟩
    have hform : ∀ (y z : N) (a b : E), y = z → gN.form y a b = gN.form z a b := by rintro y _ a b rfl; rfl
    have hfield : ∀ (y z : N) (a : E), y = z → gN.form y (τN.field y) a = gN.form z (τN.field z) a := by
      rintro y _ a rfl; rfl
    change gN.form (φ (ι x)) (τN.field (φ (ι x))) (diffAt E E φ (ι x) (τM.field (ι x))) < 0
    rw [hfield _ _ _ hφ0]
    rw [hform _ _ _ _ hφ0] at h5
    refine gN.val_neg_of_val_neg (x := ι' x) (t := h'.unitNormal τN x) (t' := τN.field (ι' x))
      (v := diffAt E E φ (ι x) (τM.field (ι x))) hfut'.1 (τN.timelike _) ?_ ⟨?_, h5.le⟩ ?_
    · rw [gN.symm]; exact hfut'.2
    · intro h6
      have h7 : diffAt E E φ (ι x) (τM.field (ι x)) = 0 := h6
      rw [h7] at h5
      simp at h5
    · have h6 := hiso (h.unitNormal τM x) (τM.field (ι x))
      rw [key₀.2, hform _ _ _ _ hφ0] at h6
      refine lt_of_eq_of_lt h6 ?_
      exact (gM.symm (ι x) _ _).trans_lt hfut.2

/-- **Two metrics with the same `(ḡ, k̄)` have, after a diffeomorphism fixing the hypersurface, the same first jet along it.**

`ι : S → M` and `ι' : S → N` are smooth embedded spacelike hypersurfaces of smooth time-oriented Lorentzian manifolds, with the same
induced metric and the same second fundamental form for the future normals. Then there is a diffeomorphism `φ` of an open
neighbourhood of `ι(S)` onto an open neighbourhood of `ι'(S)` with `φ ∘ ι = ι'` that satisfies `FirstJetAgree` along `ι(S)`: this
is the hypothesis on `φ` of `LocalUniqueness`. The open sets `A`, `B` ask that `ι(S)` and `ι'(S)` have metrizable neighbourhoods. -/
theorem exists_firstJetAgree_of_sameData [Nonempty S] (h : gM.IsSpacelikeHypersurface F ι) (τM : TimeOrientation gM)
    (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞)
    (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') (hιe : IsEmbedding ι)
    (hιe' : IsEmbedding ι') {A : Set M} (hA : IsOpen A) [MetrizableSpace A] (hιA : range ι ⊆ A) {B : Set N} (hB : IsOpen B)
    [MetrizableSpace B] (hιB : range ι' ⊆ B) (hdata : ∀ x, h.SameDataAt τM h' τN x) :
    ∃ φ : OpenPartialHomeomorph M N, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target ∧ range ι ⊆ φ.source ∧ φ ∘ ι = ι' ∧
        FirstJetAgree τM τN φ (range ι) := by
  obtain ⟨U₁, hU₁, hz₁, hinj₁, hd₁⟩ := h.exists_isOpen_injOn_normalExp τM hgM hι hιe hA hιA
  obtain ⟨U₂, hU₂, hz₂, hinj₂, hd₂⟩ := h'.exists_isOpen_injOn_normalExp τN hgN hι' hιe' hB hιB
  have hU := hU₁.inter hU₂
  obtain ⟨Θ, hΘs, hΘ⟩ := exists_partialDiffeomorph_of_injOn hU (hinj₁.mono inter_subset_left) fun p hp ↦ (hd₁ p hp.1).2
  obtain ⟨Θ', hΘ's, hΘ'⟩ := exists_partialDiffeomorph_of_injOn hU (hinj₂.mono inter_subset_right) fun p hp ↦ (hd₂ p hp.2).2
  let Λ := Θ.symm.trans Θ'
  have hU0 : ∀ x : S, ((0 : ℝ), x) ∈ U₁ ∩ U₂ := fun x ↦ ⟨hz₁ x, hz₂ x⟩
  have hsrc : ∀ p ∈ U₁ ∩ U₂, h.normalExp τM p ∈ Λ.source ∧ Λ (h.normalExp τM p) = h'.normalExp τN p := fun p hp ↦ by
    have h1 : p ∈ Θ.source := hΘs ▸ hp
    have h2 : Θ.symm (h.normalExp τM p) = p := by rw [← hΘ]; exact Θ.toOpenPartialHomeomorph.left_inv h1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change h.normalExp τM p ∈ Θ.target
      rw [← hΘ]; exact Θ.toOpenPartialHomeomorph.map_source h1
    · change Θ.symm (h.normalExp τM p) ∈ Θ'.source
      rw [h2, hΘ's]; exact hp
    · change Θ' (Θ.symm (h.normalExp τM p)) = _
      rw [h2, hΘ']
  have hz : ∀ x, h.normalExp τM (0, x) = ι x := fun x ↦ (h.normalExp_zero τM hgM x).2
  have hz' : ∀ x, h'.normalExp τN (0, x) = ι' x := fun x ↦ (h'.normalExp_zero τN hgN x).2
  have hιs : ∀ x, ι x ∈ Λ.source := fun x ↦ hz x ▸ (hsrc _ (hU0 x)).1
  have hjet : ∀ x, FirstJetAgree τM τN Λ {ι x} := fun x ↦
    firstJetAgree_of_normalExp h τM h' τN hgM hgN hι hι' (.of_forall hdata)
      ((Λ.contMDiffOn _ (hιs x)).contMDiffAt (Λ.open_source.mem_nhds (hιs x)))
      (eventually_of_mem (hU.mem_nhds (hU0 x)) fun p hp ↦ (hsrc p hp).2)
  refine ⟨Λ.toOpenPartialHomeomorph, Λ.contMDiffOn, Λ.symm.contMDiffOn, ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact hιs x
  · funext x
    have h1 := (hsrc _ (hU0 x)).2
    rw [hz, hz'] at h1
    exact h1
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact (hjet x).coordIn_eq _ rfl
    · rintro _ ⟨x, rfl⟩; exact (hjet x).fderiv_eq _ rfl
    · rintro _ ⟨x, rfl⟩; exact (hjet x).isFutureTimelike _ rfl

omit [IsManifold 𝓘(ℝ, F) ∞ S] [ChartedSpace F S] [NormedSpace ℝ F] [NormedAddCommGroup F] in
/-- A connected subset of a Hausdorff manifold with a C² Lorentzian metric is in an open metrizable set, the connected component
(Geroch's theorem). -/
theorem exists_isOpen_metrizable [ConnectedSpace S] (hgM : gM.IsCkMetric 2) (hι : Continuous ι) :
    ∃ A : Set M, IsOpen A ∧ range ι ⊆ A ∧ MetrizableSpace A := by
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) (show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  let p := ι (Classical.arbitrary S)
  let A : Opens M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  haveI : ConnectedSpace A := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  haveI : SecondCountableTopology A := Metric.secondCountableTopology (hgM.restrict (W := A))
  haveI : LocallyCompactSpace A := A.isOpen.locallyCompactSpace
  exact ⟨A, A.isOpen, (isPreconnected_range hι).subset_connectedComponent (mem_range_self _), inferInstanceAs (MetrizableSpace A)⟩

/-- `exists_firstJetAgree_of_sameData` for a connected `S`, as in Sbierski's Def. 2.1: `M` and `N` are Hausdorff, and no other
hypothesis is made on their topology. -/
theorem exists_firstJetAgree_of_sameData_of_connected [ConnectedSpace S] (h : gM.IsSpacelikeHypersurface F ι)
    (τM : TimeOrientation gM) (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞)
    (hgN : gN.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') (hιe : IsEmbedding ι)
    (hιe' : IsEmbedding ι') (hdata : ∀ x, h.SameDataAt τM h' τN x) :
    ∃ φ : OpenPartialHomeomorph M N, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target ∧ range ι ⊆ φ.source ∧ φ ∘ ι = ι' ∧
        FirstJetAgree τM τN φ (range ι) := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  obtain ⟨A, hA, hιA, hAm⟩ := exists_isOpen_metrizable (hgM.of_le h2i) hι.continuous
  obtain ⟨B, hB, hιB, hBm⟩ := exists_isOpen_metrizable (hgN.of_le h2i) hι'.continuous
  exact exists_firstJetAgree_of_sameData h τM h' τN hgM hgN hι hι' hιe hιe' hA hιA hB hιB hdata

/-- **`(ḡ, k̄)` is the first jet of the metric along the hypersurface, up to diffeomorphism.** For embedded spacelike hypersurfaces
of a connected `S`, the induced metrics and the second fundamental forms are equal if and only if a diffeomorphism of
neighbourhoods, `φ ∘ ι = ι'`, identifies the first jets of the metrics along `ι(S)`. -/
theorem sameData_iff_exists_firstJetAgree [ConnectedSpace S] (h : gM.IsSpacelikeHypersurface F ι)
    (τM : TimeOrientation gM) (h' : gN.IsSpacelikeHypersurface F ι') (τN : TimeOrientation gN) (hgM : gM.IsCkMetric ∞)
    (hgN : gN.IsCkMetric ∞) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι') (hιe : IsEmbedding ι)
    (hιe' : IsEmbedding ι') : (∀ x, h.SameDataAt τM h' τN x) ↔
    ∃ φ : OpenPartialHomeomorph M N, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target ∧ range ι ⊆ φ.source ∧ φ ∘ ι = ι' ∧
        FirstJetAgree τM τN φ (range ι) := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  refine ⟨exists_firstJetAgree_of_sameData_of_connected h τM h' τN hgM hgN hι hι' hιe hιe', ?_⟩
  rintro ⟨φ, hφ, -, hs, hφι, hjet⟩ x
  have hx := hs (mem_range_self x)
  exact hjet.sameDataAt h h' (hgM.of_le (by simp)) (hgN.of_le (by simp)) (hι.of_le h2i) (hι'.of_le h2i) (mem_range_self x)
    (((hφ _ hx).contMDiffAt (φ.open_source.mem_nhds hx)).of_le h2i) (.of_forall fun y ↦ (congrFun hφι y).symm)

end Lorentz
