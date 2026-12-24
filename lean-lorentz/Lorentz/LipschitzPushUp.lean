import Lorentz.ChronalNeighbours
import Lorentz.LipschitzPushUp.Model
import Causal.NestedPushUp
import Causal.PlainnessModels.LipschitzPushUp
import Causal.Remarks.Tarentin

/-!
# Locally Lipschitz Lorentzian metrics have push-up and are causally plain

Programme target `T-loc-lipschitz-plain` (layer 3, model `lipschitz`; DEC-168, DEC-310). Source:
Chruściel–Grant (`MR2949547`), Theorem 1.20 (ii): « C^{0,1} metrics are causally plain ». No label is
marked: the source is not a ledgered paper, and its causal curves are Lipschitz (SCOPE).

For a time-oriented Lorentzian metric `(g, τ)` on a C² manifold modelled on a finite-dimensional
space, `g` locally Lipschitz (`Metric.IsLocallyLipschitz`), the causality `τ.causality` of the
piecewise C¹ causal curves has the ladder's properties, in lean-causal's own definitions:

* `TimeOrientation.causality_locallyPushUp`: `Causal.Causality.LocallyPushUp`;
* `TimeOrientation.causality_pushUp`: `Causal.Causality.PushUp`;
* `TimeOrientation.causality_causallyPlain`: `Causal.Causality.CausallyPlain`;
* `TimeOrientation.causality_causallyOpen`: `Causal.Causality.CausallyOpen`.

`Metric.IsCkMetric.causality_pushUp` gives the four for a C^n metric, `n ≥ 1`, with no geodesic and
no exponential map. `TimeOrientation.causality_K_eq_I` is lean-causal's `cor:K_lorentzien`,
`K^±(p) = I^±(p)`, with every causal hypothesis discharged.

**Proof.** Near a point the metric has a model `L : Causal.LipschitzMetric n` on `ℝ^{1+n}`
(`TimeOrientation.exists_isLipschitzModel`). A C¹ causal arc is a Lipschitz causal path of `L`
(`IsLipschitzModel.causalStep`), and C¹ timelike arcs and timelike paths of `L` correspond
(`timeStep`, `timelikeStep`). So push-up of `L` (`Causal.LipschitzMetric.pushUp`) descends to
`τ.causality` near the point (`Causal.Causality.PushUpOn.of_map`), then to `M` because `≤` is realised
by curves (`CausallyArcConnected.pushUp_of_locallyPushUp`). Plainness and openness follow by chronal
neighbours.

**Instances.** `kinkTime_pushUp`, `kinkTime_lt_of_lightRay`: the plane with
`-(1 + |x|) dt² + dx²`, Lipschitz and not C¹. `schwTime_pushUp`: the exterior of the Schwarzschild
plane.

## Hypothesis checklist

| hypothesis of the source | here |
|---|---|
| `g` is C^{0,1} | ✓ carried: `g.IsLocallyLipschitz` |
| `M` smooth | ⚠ weakened: C², which `IsLocallyLipschitz` needs |
| finite dimension | ✓ carried |
| Hausdorff, second countable, connected | ⚠ weakened: not used (`causality_K_eq_I` asks T1) |
| time-oriented | ✓ carried: a continuous timelike field |

## SCOPE (disclosed)

* **Which `≤`** (OQ-180, open). `≤` is that of piecewise C¹ causal curves, as everywhere in this
  package. Chruściel–Grant take locally Lipschitz ones, whose `≤` contains this one. That the two are
  equal is not used. It is proved for a C² metric (`TimeOrientation.causality_eq_coneCausality`), and for a
  locally Lipschitz one it is equivalent to the local closedness of the C¹ `≤` on arbitrarily small open sets
  (`causality_eq_coneCausality_iff`), both in `Lorentz.MetricCone`. Push-up, plainness and
  `K^± = I^±` for the larger `≤` are there too (`coneCausality_pushUp`, `coneCausality_causallyPlain`,
  `coneCausality_K_eq_I`).
* Chruściel and Grant's Definition 1.16 is another one, local and about points: `(M, g)` is causally
  plain if every `p` has **some** cylindrical neighbourhood `U` with `∂Ǐ^±(p, U) = ∂J^±(p, U)`. There
  `Ǐ⁺(p, U)` is the set of the ends of the future-directed locally uniformly timelike curves of `U`
  starting at `p` (Definition 1.3: locally Lipschitz, with `ǧ(γ̇, γ̇) < 0` almost everywhere for one
  smooth metric `ǧ ≺ g`), `Ǐ⁻(p, U)` its time dual, and `J^±` is by their Lipschitz causal curves. The
  conclusion here is ETT's `defi:causalement_plat`, `int J^±_U(A) ⊆ closure I^±_U(A)` for every `U` and
  every set `A`. That the two notions are equivalent is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

/-! ## Extending a C¹ curve of `[0, 1]` to the line -/

/-- A curve which is C¹ on `[0, 1]`, one-sided at the ends, is the restriction of a Lipschitz curve
of the line with two-sided derivatives on `[0, 1]`. -/
theorem exists_extension_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {c c' : ℝ → F} (hc' : ContinuousOn c' (Icc 0 1))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' t) (Icc 0 1) t) :
    ∃ d : ℝ → F, EqOn d c (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt d (c' t) t) ∧
      ∃ K, LipschitzWith K d := by
  let h : ℝ → F := fun t ↦ c' (projIcc 0 1 zero_le_one t)
  have hh : Continuous h := hc'.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hhc : ∀ t ∈ Icc (0 : ℝ) 1, h t = c' t := fun t ht ↦ by simp [h, projIcc_of_mem _ ht]
  let d : ℝ → F := fun t ↦ c 0 + ∫ s in (0 : ℝ)..t, h s
  have hd : ∀ t, HasDerivAt d (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc'
  refine ⟨d, ?_, fun t ht ↦ hhc t ht ▸ hd t, Real.toNNReal B, ?_⟩
  · refine eq_of_has_deriv_right_eq (f' := c')
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hc t ht).continuousWithinAt) (by simp [d])
    · rw [← hhc t (Ico_subset_Icc_self ht)]; exact (hd t).hasDerivWithinAt
    · exact (hc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · refine lipschitzWith_of_nnnorm_deriv_le (fun t ↦ (hd t).differentiableAt) fun t ↦ ?_
    rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal']
    exact (hB _ (projIcc (0 : ℝ) 1 zero_le_one t).2).trans (le_max_left _ _)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## Curves read in a chart -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A C¹ curve of the source of `e`, read in `A ∘ e`, is C¹, and its derivative is the image of the
velocity. -/
theorem exists_chart_curve {n : ℕ} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (A : E ≃L[ℝ] Causal.Minkowski n) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) (hs : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ e.source) :
    ContinuousOn (fun t ↦ chartD A e (γ t) (velocity (E := E) γ t)) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ A (e (γ t)))
        (chartD A e (γ t) (velocity (E := E) γ t)) (Icc 0 1) t := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t ↦ e (γ t)) (Icc 0 1) :=
    (contMDiffOn_of_mem_maximalAtlas he).comp hγ hs
  have h2 : ContDiffOn ℝ 1 (fun t ↦ A (e (γ t))) (Icc 0 1) :=
    A.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.1 h1)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ A (e (γ t)))
      (chartD A e (γ t) (velocity (E := E) γ t)) (Icc 0 1) t := by
    intro t ht
    have h4 := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t
      (g := e) (f := γ) (s := Icc 0 1)
      ((contMDiffAt_of_mem_maximalAtlas he (hs t ht)).mdifferentiableAt one_ne_zero)
      ((hγ t ht).mdifferentiableWithinAt one_ne_zero) (hu.uniqueMDiffOn t ht)
    have h5 : derivWithin (fun t ↦ e (γ t)) (Icc 0 1) t =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (velocity (E := E) γ t) : E) := by
      rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
      exact congrArg (fun L ↦ L (1 : ℝ)) h4
    have h6 := (((contMDiffOn_iff_contDiffOn.1 h1) t ht).differentiableWithinAt
      one_ne_zero).hasDerivWithinAt
    rw [h5] at h6
    exact (A : E →L[ℝ] Causal.Minkowski n).hasFDerivAt.comp_hasDerivWithinAt t h6
  refine ⟨(h2.continuousOn_derivWithin hu le_rfl).congr fun t ht ↦ ?_, h3⟩
  exact ((h3 t ht).derivWithin (hu t ht)).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A C¹ curve of `A (e.target)` over `[0, 1]`, carried to `M`, is C¹, and its velocity is the
preimage of the derivative. -/
theorem exists_curve_of_chart {n : ℕ} {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (A : E ≃L[ℝ] Causal.Minkowski n)
    {c c' : ℝ → Causal.Minkowski n} (hc' : ContinuousOn c' (Icc 0 1))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt c (c' t) (Icc 0 1) t)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, A.symm (c t) ∈ e.target) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t ↦ e.symm (A.symm (c t))) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, chartD A e (e.symm (A.symm (c t)))
        (velocity (E := E) (fun t ↦ e.symm (A.symm (c t))) t) = c' t := by
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  have h0 : ContDiffOn ℝ 1 c (Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hu).2 ⟨fun t ht ↦ (hc t ht).differentiableWithinAt,
      hc'.congr fun t ht ↦ (hc t ht).derivWithin (hu t ht)⟩
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t ↦ e.symm (A.symm (c t))) (Icc 0 1) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).comp
      (contMDiffOn_iff_contDiffOn.2 (A.symm.contDiff.comp_contDiffOn h0)) hs
  refine ⟨h1, fun t ht ↦ ?_⟩
  have h2 := (exists_chart_curve he A h1 fun t ht ↦ e.map_target (hs t ht)).2 t ht
  have h3 : HasDerivWithinAt (fun t ↦ A (e (e.symm (A.symm (c t))))) (c' t) (Icc 0 1) t :=
    (hc t ht).congr_of_mem (fun s hs' ↦ by rw [e.right_inv (hs s hs'), A.apply_symm_apply]) ht
  exact (hu t ht).eq_deriv _ h2 h3

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g}

/-! ## The arcs of the metric and the paths of the model -/

namespace IsLipschitzModel

variable {n : ℕ} {e : OpenPartialHomeomorph M E} {A : E ≃L[ℝ] Causal.Minkowski n}
  {L : Causal.LipschitzMetric n} {U V : Opens M} {x y : M}

/-- The image of the open `V` in `ℝ^{1+n}`. -/
def image (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) : Opens (Causal.Minkowski n) :=
  ⟨(fun x ↦ A (e x)) '' V, by
    rw [← image_image (fun y ↦ A y) e]
    exact A.toHomeomorph.isOpenMap _
      (e.isOpen_image_of_subset_source V.isOpen fun x hx ↦ h.subset x (hV hx))⟩

theorem mem_image (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) (hx : x ∈ V) :
    A (e x) ∈ h.image hV := ⟨x, hx, rfl⟩

/-- A C¹ causal arc is a Lipschitz causal path of the model. -/
theorem causalStep (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) (hxy : τ.CausalStep V x y) :
    L.CausalStep (h.image hV : Set (Causal.Minkowski n)) (A (e x)) (A (e y)) := by
  obtain ⟨γ, hγ⟩ := hxy
  obtain ⟨h1, h2⟩ := exists_chart_curve h.mem_maximalAtlas A hγ.contMDiffOn
    fun t ht ↦ h.subset _ (hV (hγ.mem t ht))
  obtain ⟨d, hd, hd', hK⟩ := exists_extension_of_hasDerivWithinAt h1 h2
  refine ⟨d, 0, 1, ⟨zero_le_one, hK, fun t ht ↦ ?_, Filter.Eventually.of_forall fun t ht ↦ ?_⟩,
    ?_, ?_⟩
  · rw [hd ht]; exact h.mem_image hV (hγ.mem t ht)
  · have ht' := Ioo_subset_Icc_self ht
    refine ⟨_, hd' t ht', ?_⟩
    rw [hd ht']
    exact ((h.causal _ (hV (hγ.mem t ht')) _).1 (hγ.velocity t ht')).2
  · rw [hd (by simp)]; simp [hγ.source]
  · rw [hd (by simp)]; simp [hγ.target]

/-- A C¹ timelike arc is a timelike path of the model. -/
theorem timeStep (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) (hxy : τ.TimelikeStep V x y) :
    L.TimeStep (h.image hV : Set (Causal.Minkowski n)) (A (e x)) (A (e y)) := by
  obtain ⟨γ, hγ⟩ := hxy
  obtain ⟨h1, h2⟩ := exists_chart_curve h.mem_maximalAtlas A hγ.contMDiffOn
    fun t ht ↦ h.subset _ (hV (hγ.mem t ht))
  obtain ⟨d, hd, hd', -⟩ := exists_extension_of_hasDerivWithinAt h1 h2
  refine ⟨d, 0, 1, ⟨zero_lt_one, _, h1, hd', fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_, ?_⟩
  · rw [hd ht]; exact h.mem_image hV (hγ.mem t ht)
  · rw [hd ht]
    exact (h.timelike _ (hV (hγ.mem t ht)) _).1 (hγ.velocity t ht)
  · rw [hd (by simp)]; simp [hγ.source]
  · rw [hd (by simp)]; simp [hγ.target]

/-- A timelike path of the model is a C¹ timelike arc. -/
theorem timelikeStep (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) {p q : Causal.Minkowski n}
    (hpq : L.TimeStep (h.image hV : Set (Causal.Minkowski n)) p q) :
    τ.TimelikeStep V (e.symm (A.symm p)) (e.symm (A.symm q)) := by
  obtain ⟨γ, a, b, ⟨hab, γ', h1, h2, h3, h4⟩, rfl, rfl⟩ := hpq
  have hba : 0 < b - a := sub_pos.2 hab
  have hm : MapsTo (fun t : ℝ ↦ a + (b - a) * t) (Icc 0 1) (Icc a b) := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  -- the points of the path come from `V`
  have hin : ∀ s ∈ Icc a b, A.symm (γ s) ∈ e.target ∧ e.symm (A.symm (γ s)) ∈ V ∧
      A (e (e.symm (A.symm (γ s)))) = γ s := by
    intro s hs
    obtain ⟨x, hx, hxs⟩ := h3 hs
    have hxe := h.subset x (hV hx)
    have hxs : A (e x) = γ s := hxs
    rw [← hxs, A.symm_apply_apply, e.left_inv hxe]
    exact ⟨e.map_source hxe, hx, rfl⟩
  have h5 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ γ (a + (b - a) * t))
      ((b - a) • γ' (a + (b - a) * t)) (Icc 0 1) t := by
    intro t ht
    have h6 : HasDerivAt (fun t : ℝ ↦ a + (b - a) * t) (b - a) t := by
      simpa using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    exact ((h2 _ (hm ht)).scomp t h6).hasDerivWithinAt
  obtain ⟨h7, h8⟩ := exists_curve_of_chart h.mem_maximalAtlas A
    (continuousOn_const.smul (h1.comp (by fun_prop) hm)) h5 fun t ht ↦ (hin _ (hm ht)).1
  refine ⟨_, h7, fun t ht ↦ (hin _ (hm ht)).2.1, fun t ht ↦ ?_, by simp, by simp⟩
  refine (h.timelike _ (hV (hin _ (hm ht)).2.1) _).2 ?_
  rw [h8 t ht, (hin _ (hm ht)).2.2]
  exact (h4 _ (hm ht)).smul hba

/-- `≤_V` of the C¹ arcs is contained in the `≤` of the model. -/
theorem le_model (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) (hxy : τ.causality.le V x y) :
    L.causality.le (h.image hV) (A (e x)) (A (e y)) := by
  refine ⟨h.mem_image hV (τ.causality.le_mem_left hxy), ?_⟩
  rcases hxy with ⟨rfl, -⟩ | hxy
  · exact .refl
  · exact (TransGen.lift (fun x ↦ A (e x)) (fun _ _ ↦ h.causalStep hV) hxy).to_reflTransGen

/-- `≪_V` of the C¹ arcs is the `≪` of the model. -/
theorem lt_model_iff (h : τ.IsLipschitzModel e A L U) (hV : V ≤ U) (hx : x ∈ V) (hy : y ∈ V) :
    τ.causality.lt V x y ↔ L.causality.lt (h.image hV) (A (e x)) (A (e y)) := by
  refine ⟨TransGen.lift (fun x ↦ A (e x)) fun _ _ ↦ h.timeStep hV, fun hxy ↦ ?_⟩
  have := TransGen.lift (fun p ↦ e.symm (A.symm p)) (fun _ _ ↦ h.timelikeStep hV) hxy
  simp only [A.symm_apply_apply, e.left_inv (h.subset _ (hV hx)),
    e.left_inv (h.subset _ (hV hy))] at this
  exact this

/-- **Push-up on the domain of a Lipschitz model.** -/
theorem pushUpOn (h : τ.IsLipschitzModel e A L U) : τ.causality.PushUpOn U :=
  (Causal.Causality.pushUpOn_top.2 (Causal.LipschitzMetric.pushUp (L := L))).of_map
    (f := fun x ↦ A (e x))
    fun _ hV ↦ ⟨h.image hV, le_top, fun _ _ ↦ h.le_model hV,
      fun _ _ hxy ↦ (h.lt_model_iff hV (τ.causality.lt_mem_left hxy)
        (τ.causality.lt_mem_right hxy)).1 hxy, fun _ _ hx hy ↦ (h.lt_model_iff hV hx hy).2⟩

end IsLipschitzModel

/-! ## Push-up and causal plainness -/

variable (τ) [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M]

/-- **Local push-up of a locally Lipschitz Lorentzian metric** (ladder `locally_push_up`). -/
theorem causality_locallyPushUp (hg : g.IsLocallyLipschitz) : τ.causality.LocallyPushUp := by
  intro x
  obtain ⟨n, e, A, L, U, hx, h⟩ := τ.exists_isLipschitzModel hg x
  exact ⟨U, hx, h.pushUpOn⟩

/-- **Push-up of a locally Lipschitz Lorentzian metric** (ladder `push_up`): `x ≤_U y ≪_U z` and
`x ≪_U y ≤_U z` give `x ≪_U z`, for every open `U`. No separation axiom is used. -/
theorem causality_pushUp (hg : g.IsLocallyLipschitz) : τ.causality.PushUp :=
  τ.causality_causallyArcConnected.pushUp_of_locallyPushUp (τ.causality_locallyPushUp hg)

/-- **A locally Lipschitz Lorentzian metric is causally plain** (ladder `causally_plain`; DEC-168). -/
theorem causality_causallyPlain (hg : g.IsLocallyLipschitz) : τ.causality.CausallyPlain :=
  (τ.causality_pushUp hg).causallyPlain_of_chronalNeighbours τ.causality_chronalNeighbours

/-- **A locally Lipschitz Lorentzian metric is causally open** (ladder `causally_open`): `J^±_U(V)`
is open for every open `V ⊆ U`. -/
theorem causality_causallyOpen (hg : g.IsLocallyLipschitz) : τ.causality.CausallyOpen :=
  (τ.causality_pushUp hg).causallyOpen_of_chronalNeighbours τ.causality_chronalNeighbours

/-- **The four properties for a C^n metric, `n ≥ 1`**, smooth metrics included: no geodesic and no
exponential map is used. -/
theorem _root_.Lorentz.Metric.IsCkMetric.causality_pushUp {n : ℕ∞ω} (hn : 1 ≤ n)
    (hg : g.IsCkMetric n) : τ.causality.LocallyPushUp ∧ τ.causality.PushUp ∧
      τ.causality.CausallyPlain ∧ τ.causality.CausallyOpen :=
  have h := hg.isLocallyLipschitz_of_one_le hn
  ⟨τ.causality_locallyPushUp h, τ.causality_pushUp h, τ.causality_causallyPlain h,
    τ.causality_causallyOpen h⟩

/-- **An abstract theorem applied**: `cor:K_lorentzien` of ETT (`Causal.Causality.K_lorentzien`) at a
locally Lipschitz Lorentzian manifold: `K^±(p) = I^±(p)` for every `p`. All its causal hypotheses
(absolute minimality, causal plainness, nonempty chronal cones) are discharged. -/
theorem causality_K_eq_I [T1Space M] (hg : g.IsLocallyLipschitz) (p : M) :
    τ.causality.Kplus ⊤ {p} = τ.causality.Iplus ⊤ {p} ∧
      τ.causality.Kminus ⊤ {p} = τ.causality.Iminus ⊤ {p} := by
  haveI : FirstCountableTopology M := ⟨fun x ↦ by
    rw [← (chartAt E x).symm_map_nhds_eq (mem_chart_source E x)]; infer_instance⟩
  exact Causal.Causality.K_lorentzien τ.causality_absolutelyMinimal (τ.causality_causallyPlain hg)
    (fun q ↦ ⟨(τ.causality_nonemptyChronalCones q).1, (τ.causality_nonemptyChronalCones q).2⟩) p

end TimeOrientation

/-! ## Instances -/

section Instances

/-- `∂_t` orients the plane with the metric `-(1 + |x|) dt² + dx²`. -/
def kinkTime : TimeOrientation kinkMetric :=
  TimeOrientation.ofFieldSpace (fun _ ↦ ((1, 0) : ℝ × ℝ)) continuous_const fun x ↦ by
    change kinkField x (1, 0) (1, 0) < 0
    have := abs_nonneg x.2
    simp only [kinkField, diagForm_apply]
    linarith

/-- **Instance, not C¹**: the plane with the metric `-(1 + |x|) dt² + dx²`. -/
theorem kinkTime_pushUp : ¬ kinkMetric.IsCkMetric 1 ∧ kinkTime.causality.LocallyPushUp ∧
    kinkTime.causality.PushUp ∧ kinkTime.causality.CausallyPlain ∧
      kinkTime.causality.CausallyOpen :=
  have h := kinkMetric_isLocallyLipschitz_not_isCkMetric.1
  ⟨kinkMetric_isLocallyLipschitz_not_isCkMetric.2, kinkTime.causality_locallyPushUp h,
    kinkTime.causality_pushUp h, kinkTime.causality_causallyPlain h,
    kinkTime.causality_causallyOpen h⟩

/-- The velocity of a curve of a normed space is its derivative. -/
theorem velocity_eq_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → F} {w : F} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hc : HasDerivWithinAt c w (Icc 0 1) t) :
    (velocity (E := F) c t : F) = w := by
  have h : (velocity (E := F) c t : F) = derivWithin c (Icc 0 1) t := by
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  rw [h, hc.derivWithin (uniqueDiffOn_Icc one_pos t ht)]

/-- **Push-up used at the kink.** From the point `(0, 0)` of the line where the metric is not C¹, the
light ray `s ↦ (2 (√(1 + 3 s) - 1), 3 s)` goes to `(2, 3)`, and the observer at `x = 3` goes from there
to `(3, 3)`. By push-up `(0, 0) ≪ (3, 3)`. -/
theorem kinkTime_lt_of_lightRay : kinkTime.causality.le ⊤ (0, 0) (2, 3) ∧
    kinkTime.causality.lt ⊤ (2, 3) (3, 3) ∧ kinkTime.causality.lt ⊤ (0, 0) (3, 3) := by
  have h1 : kinkTime.causality.le ⊤ (0, 0) (2, 3) := by
    have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 + 3 * t := fun t ht ↦ by linarith [ht.1]
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ (2 * (√(1 + 3 * s) - 1), 3 * s))
        (3 / √(1 + 3 * t), 3) t := by
      intro t ht
      have h0 : HasDerivAt (fun s : ℝ ↦ 1 + 3 * s) 3 t := by
        simpa using ((hasDerivAt_id t).const_mul 3).const_add 1
      have h2 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul 3
      have h3 := ((h0.sqrt (hpos t ht).ne').sub_const 1).const_mul 2
      have h4 : (2 : ℝ) * (3 / (2 * √(1 + 3 * t))) = 3 / √(1 + 3 * t) := by
        field_simp
      rw [h4] at h3
      exact h3.prodMk h2
    refine Or.inr (TransGen.single ⟨fun s ↦ (2 * (√(1 + 3 * s) - 1), 3 * s), ?_,
      fun _ _ ↦ trivial, fun t ht ↦ ?_, by simp, ?_⟩)
    · refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.prodMk ?_ (by fun_prop))
      exact contDiffOn_const.mul (((by fun_prop : ContDiffOn ℝ 1 (fun s : ℝ ↦ 1 + 3 * s) _).sqrt
        fun t ht ↦ (hpos t ht).ne').sub contDiffOn_const)
    · have hv := velocity_eq_of_hasDerivWithinAt ht (hd t ht).hasDerivWithinAt
      have hq : 0 < √(1 + 3 * t) := Real.sqrt_pos.2 (hpos t ht)
      have hq2 : √(1 + 3 * t) * √(1 + 3 * t) = 1 + 3 * t := Real.mul_self_sqrt (hpos t ht).le
      refine ⟨⟨fun h0 ↦ ?_, ?_⟩, ?_⟩
      · have := hv.symm.trans h0
        exact three_ne_zero (congrArg Prod.snd this)
      · change kinkField _ (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) ≤ 0
        rw [hv]
        have : |3 * t| = 3 * t := abs_of_nonneg (by linarith [ht.1])
        have h5 : -(1 + 3 * t) * (3 / √(1 + 3 * t) * (3 / √(1 + 3 * t))) = -9 := by
          have h6 : 3 / √(1 + 3 * t) * √(1 + 3 * t) = 3 := div_mul_cancel₀ _ hq.ne'
          linear_combination (-(3 / √(1 + 3 * t) * √(1 + 3 * t)) - 3) * h6 +
            (3 / √(1 + 3 * t) * (3 / √(1 + 3 * t))) * hq2
        simp only [kinkField, diagForm_apply, this, h5]
        norm_num
      · change kinkField _ (1, 0) (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) < 0
        rw [hv]
        have h5 : 0 < 3 / √(1 + 3 * t) := by positivity
        have h6 : 0 < 1 + |3 * t| := by positivity
        simp only [kinkField, diagForm_apply]
        nlinarith [mul_pos h6 h5]
    · have : √(1 + 3 * 1 : ℝ) = 2 := by
        rw [show (1 + 3 * 1 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      simp only [this]
      norm_num
  have h2 : kinkTime.causality.lt ⊤ (2, 3) (3, 3) := by
    refine TransGen.single ⟨fun s ↦ (2 + s, 3), contMDiffOn_iff_contDiffOn.2 (by fun_prop),
      fun _ _ ↦ trivial, fun t ht ↦ ?_, by simp, by norm_num⟩
    have hv : (velocity (E := ℝ × ℝ) (fun s : ℝ ↦ ((2 + s, 3) : ℝ × ℝ)) t : ℝ × ℝ) = (1, 0) :=
      velocity_eq_of_hasDerivWithinAt ht
        (((hasDerivAt_id t).const_add 2).prodMk (hasDerivAt_const t (3 : ℝ))).hasDerivWithinAt
    constructor
    · change kinkField _ (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) < 0
      rw [hv]
      norm_num [kinkField]
    · change kinkField _ (1, 0) (velocity (E := ℝ × ℝ) _ t : ℝ × ℝ) < 0
      rw [hv]
      norm_num [kinkField]
  exact ⟨h1, h2, (Causal.Causality.pushUp_iff.1 kinkTime_pushUp.2.2.1 ⊤).2 h1 h2⟩

/-- **Instance, on a manifold which is not a vector space**: the exterior `r > 2m`, `r > 0` of the
Schwarzschild plane, `-(1 - 2m/r) dt² + (1 - 2m/r)⁻¹ dr²`. -/
theorem schwTime_pushUp (m : ℝ) : (schwTime m).causality.LocallyPushUp ∧
    (schwTime m).causality.PushUp ∧ (schwTime m).causality.CausallyPlain ∧
      (schwTime m).causality.CausallyOpen :=
  (schwMetric_isCkMetric m 1).causality_pushUp (schwTime m) le_rfl

end Instances

end Lorentz
