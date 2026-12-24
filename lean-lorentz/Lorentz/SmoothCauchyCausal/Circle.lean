import Lorentz.StructureGlue
import Lorentz.WarpedProduct.Static
import Lorentz.Kruskal.Maps
import Causal.CauchyCausal.Instances
import Causal.Flat.IsomCausal
import Mathlib.Topology.Covering.AddCircle

/-!
# The circle `(ℝ/ℤ, -dt²)`: in dimension 1 a Cauchy surface does not give causality, when the points of the image are counted

Programme target T-loc-smooth-cauchy-causal (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, and the dimension
allowed at `:166–167`. **No label is marked.**

* `circleChartedSpace`: the smooth atlas of `ℝ/ℤ` whose charts are the local inverses of `ℝ → ℝ/ℤ`.
* `circleMetric`, `circleTime`: `-dt²` and its time orientation; the projection `ℝ → ℝ/ℤ` is a local isometry that preserves the time orientation, from the line `lineTime`.
* **`circleTime_causality`**: its causality is lean-causal's `Causal.timelikeCircle`.
* **`exists_circle_isCauchySurface_not_isCausal`**: a smooth time-oriented Lorentzian manifold of dimension 1, compact and connected, with a one-point Cauchy surface, which is not causal.

## Hypothesis checklist

| hypothesis of `isCausal_of_isCauchySurface` | here |
|---|---|
| all but the dimension | ✓ satisfied |
| dimension at least 2 | ✗ dimension 1 |

## SCOPE (disclosed)

* **The count.** « Meets `S` exactly once » is read in the library on the image: exactly one point of the curve is in `S` (`Causal.Causality.IsCauchySurface`), as `ETT.tex:1878` counts `#(c ∩ Σ)`. The curve
  `t ↦ t mod 1` passes through `0` at every integer. If the parameters were counted, `{0}` would not be a Cauchy surface of the circle, and this would be no example. So nothing here is an error of the paper: it
  says that with the count on the image the dimension must be asked.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

open WarpedProduct

/-! ### The smooth structure of `ℝ/ℤ` -/

/-- The projection `ℝ → ℝ/ℤ`. -/
def toCircle (t : ℝ) : UnitAddCircle := (t : UnitAddCircle)

theorem toCircle_eq_iff {a b : ℝ} : toCircle a = toCircle b ↔ ∃ n : ℤ, b = a + n := Causal.coe_unitAddCircle_eq_iff

theorem isLocalHomeomorph_toCircle : IsLocalHomeomorph toCircle := AddCircle.isLocalHomeomorph_coe 1

theorem toCircle_surjective : Surjective toCircle := QuotientAddGroup.mk_surjective

/-- The charts of `ℝ/ℤ` are the local inverses of the projection. -/
@[reducible] def circleChartedSpace : ChartedSpace ℝ UnitAddCircle where
  atlas := range fun t ↦ isLocalHomeomorph_toCircle.localInverseAt t
  chartAt z := isLocalHomeomorph_toCircle.localInverseAt (surjInv toCircle_surjective z)
  mem_chart_source z := by
    have h := isLocalHomeomorph_toCircle.apply_self_mem_localInverseAt_source (x := surjInv toCircle_surjective z)
    rwa [surjInv_eq toCircle_surjective z] at h
  chart_mem_atlas _ := ⟨_, rfl⟩

attribute [local instance] circleChartedSpace

/-- A continuous function `f` on an open set of `ℝ` with `f(t) ≡ t mod 1` is locally a translation. -/
theorem contDiffOn_of_toCircle_eq {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) (hf : ContinuousOn f s) (h : ∀ t ∈ s, toCircle (f t) = toCircle t) : ContDiffOn ℝ ∞ f s := by
  intro t ht
  obtain ⟨n, hn⟩ := toCircle_eq_iff.1 (h t ht).symm
  have h1 : ∀ᶠ u in 𝓝 t, |f u - u - (f t - t)| < 1 := by
    have h2 : ContinuousAt (fun u ↦ |f u - u - (f t - t)|) t := (((hf.continuousAt (hs.mem_nhds ht)).sub continuousAt_id).sub continuousAt_const).abs
    exact h2.eventually (gt_mem_nhds (by simp))
  have h3 : f =ᶠ[𝓝 t] fun u ↦ u + n := by
    filter_upwards [h1, hs.mem_nhds ht] with u hu hus
    obtain ⟨m, hm⟩ := toCircle_eq_iff.1 (h u hus).symm
    rw [hm, hn, show u + (m : ℝ) - u - (t + n - t) = ((m - n : ℤ) : ℝ) by push_cast; ring, ← Int.cast_abs] at hu
    have h4 : |m - n| < 1 := by exact_mod_cast hu
    rw [hm, sub_eq_zero.1 (Int.abs_lt_one_iff.1 h4)]
  exact ((by fun_prop : ContDiffAt ℝ ∞ (fun u : ℝ ↦ u + n) t).congr_of_eventuallyEq h3).contDiffWithinAt

theorem circle_isManifold : IsManifold 𝓘(ℝ, ℝ) ∞ UnitAddCircle := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, ℝ) ∞ UnitAddCircle ?_
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
  set e := isLocalHomeomorph_toCircle.localInverseAt a
  set e' := isLocalHomeomorph_toCircle.localInverseAt b
  have h1 : ContDiffOn ℝ ∞ (e.symm ≫ₕ e') (e.symm ≫ₕ e').source := by
    refine contDiffOn_of_toCircle_eq (e.symm ≫ₕ e').open_source (e.symm ≫ₕ e').continuousOn fun t ht ↦ ?_
    have h2 := isLocalHomeomorph_toCircle.apply_localInverseAt_of_mem (x := b) (y := e.symm t) ht.2
    exact h2.trans (congrFun (isLocalHomeomorph_toCircle.localInverseAt_symm a) t)
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id, inter_univ, Function.id_comp, Function.comp_id] using h1

attribute [local instance] circle_isManifold

theorem circle_isManifold_one : IsManifold 𝓘(ℝ, ℝ) 1 UnitAddCircle := .of_le (n := ∞) (by simp)

attribute [local instance] circle_isManifold_one

/-- **The projection `ℝ → ℝ/ℤ` is a smooth local diffeomorphism.** -/
theorem isLocalDiffeomorph_toCircle : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ toCircle := fun t ↦ by
  set e := isLocalHomeomorph_toCircle.localInverseAt t with he
  have hm : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) ∞ UnitAddCircle := IsManifold.subset_maximalAtlas ⟨t, rfl⟩
  exact ⟨{ toPartialEquiv := e.symm.toPartialEquiv
           open_source := e.symm.open_source
           open_target := e.symm.open_target
           contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hm
           contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hm }, isLocalHomeomorph_toCircle.self_mem_localInverseAt_target,
    fun u _ ↦ (congrFun (isLocalHomeomorph_toCircle.localInverseAt_symm t) u).symm⟩

/-- The differentials of the projection at `x` and at `y`, over one point, are the same map of `ℝ`, and it is injective. -/
theorem eq_of_mfderiv_toCircle_eq {x y : ℝ} (hxy : toCircle x = toCircle y) {v w : ℝ}
    (h : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) toCircle x v : ℝ) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) toCircle y w : ℝ)) : v = w := by
  obtain ⟨n, rfl⟩ := toCircle_eq_iff.1 hxy
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : toCircle ∘ (fun t : ℝ ↦ t + n) = toCircle := funext fun t ↦ toCircle_eq_iff.2 ⟨-n, by push_cast; ring⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ t + n) x (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id x).add_const _).hasMFDerivAt
  have h3 := (((isLocalDiffeomorph_toCircle.mdifferentiable hn) (x + n)).hasMFDerivAt.comp x h2).mfderiv
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) toCircle x w : ℝ) = (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) toCircle (x + n) w : ℝ) := by
    rw [h1] at h3
    exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L w) h3
  exact ((isLocalDiffeomorph_toCircle x).mfderivToContinuousLinearEquiv hn).injective (h.trans h4.symm)

/-! ### The metric `-dt²` -/

theorem exists_circleMetric : ∃ g : Metric ℝ UnitAddCircle, g.IsCkMetric ∞ ∧ lineMetric.IsIsometricMap g toCircle := by
  obtain ⟨g, h1, h2⟩ := exists_metric_of_metricsAgree (ι := Unit) (M := fun _ ↦ ℝ) (e := fun _ ↦ toCircle) (k := ∞) (n := ∞) (by simp) (fun _ ↦ isLocalDiffeomorph_toCircle)
    (fun z ↦ ⟨(), toCircle_surjective z⟩) (g := fun _ ↦ lineMetric) (fun _ ↦ lineMetric_isCkMetric ∞) (by
      intro _ _ x y hxy v w v' w' hv hw
      rw [eq_of_mfderiv_toCircle_eq hxy hv, eq_of_mfderiv_toCircle_eq hxy hw]
      rfl)
  exact ⟨g, h1, h2 ()⟩

/-- **The metric `-dt²` of `ℝ/ℤ`**: the one that the projection from `(ℝ, -dt²)` makes a local isometry. -/
def circleMetric : Metric ℝ UnitAddCircle := exists_circleMetric.choose

theorem circleMetric_isCkMetric : circleMetric.IsCkMetric ∞ := exists_circleMetric.choose_spec.1

theorem isIsometricMap_toCircle : lineMetric.IsIsometricMap circleMetric toCircle := exists_circleMetric.choose_spec.2

theorem exists_circleTime : ∃ τ : TimeOrientation circleMetric, lineTime.PreservesTimeOrientation τ toCircle := by
  obtain ⟨τ, h⟩ := exists_timeOrientation_of_orientationsAgree (ι := Unit) (M := fun _ ↦ ℝ) (e := fun _ ↦ toCircle) (k := ∞) (by simp) (fun _ ↦ isLocalDiffeomorph_toCircle)
    (fun z ↦ ⟨(), toCircle_surjective z⟩) (g := fun _ ↦ lineMetric) (gZ := circleMetric) (fun _ ↦ isIsometricMap_toCircle) (τ := fun _ ↦ lineTime) (by
      intro _ _ x y hxy v v' hv h
      rw [eq_of_mfderiv_toCircle_eq hxy hv] at h
      exact lineTime_isFutureTimelike_iff.2 (lineTime_isFutureTimelike_iff.1 h))
  exact ⟨τ, h ()⟩

/-- **The time orientation of `(ℝ/ℤ, -dt²)`**: the projection from the line preserves it. -/
def circleTime : TimeOrientation circleMetric := exists_circleTime.choose

theorem preservesTimeOrientation_toCircle : lineTime.PreservesTimeOrientation circleTime toCircle := exists_circleTime.choose_spec

/-! ### Its causality -/

/-- The image of a short interval. -/
def shortArc (t r : ℝ) : Opens UnitAddCircle := ⟨toCircle '' Ioo (t - r) (t + r), isLocalHomeomorph_toCircle.isOpenMap _ isOpen_Ioo⟩

theorem injOn_toCircle {t r : ℝ} (hr : r ≤ 1 / 4) : InjOn toCircle (Ioo (t - r) (t + r)) := by
  intro a ha b hb hab
  obtain ⟨n, rfl⟩ := toCircle_eq_iff.1 hab
  have h1 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [ha.2, hb.1], by linarith [ha.1, hb.2]⟩
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff.1 h2]; simp

/-- In a short arc, the relations of the metric are the order of the interval. -/
theorem circleTime_shortArc {t r : ℝ} (hr : r ≤ 1 / 4) {a b : ℝ} (ha : a ∈ Ioo (t - r) (t + r)) (hb : b ∈ Ioo (t - r) (t + r)) :
    (circleTime.causality.le (shortArc t r) (toCircle a) (toCircle b) ↔ a ≤ b) ∧ (circleTime.causality.lt (shortArc t r) (toCircle a) (toCircle b) ↔ a < b) := by
  let J : Opens ℝ := ⟨Ioo (t - r) (t + r), isOpen_Ioo⟩
  let ι : J → UnitAddCircle := toCircle ∘ Subtype.val
  have h1 : (lineMetric.restrict J).IsIsometricMap circleMetric ι := isIsometricMap_toCircle.comp_opens_val J
  have h2 : (lineTime.restrict J).PreservesTimeOrientation circleTime ι :=
    TimeOrientation.PreservesTimeOrientation.comp preservesTimeOrientation_toCircle (lineTime.restrict_preservesTimeOrientation J) isIsometricMap_toCircle (lineMetric.restrict_isIsometricMap J)
  have h3 : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 ι := h1.isLocalDiffeomorph rfl
  have h4 : Injective ι := fun x y hxy ↦ Subtype.ext (injOn_toCircle hr x.2 y.2 hxy)
  have h5 : (shortArc t r : Set UnitAddCircle) = ι '' (⊤ : Opens J) := by
    change toCircle '' _ = _
    rw [Opens.coe_top, image_univ, range_comp, Subtype.range_coe]; rfl
  have hmaps : MapsTo toCircle J (shortArc t r) := fun x hx ↦ mem_image_of_mem _ hx
  have hlt : a < b → circleTime.causality.lt (shortArc t r) (toCircle a) (toCircle b) := fun h ↦
    isIsometricMap_toCircle.lt_map preservesTimeOrientation_toCircle hmaps (lineTime_lt h (ordConnected_Ioo.out ha hb))
  refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_, hlt⟩
  · have h6 : (lineTime.restrict J).causality.le ⊤ ⟨a, ha⟩ ⟨b, hb⟩ := (h1.le_iff_of_isLocalDiffeomorph h2 h3 h4 h5).2 (show circleTime.causality.le (shortArc t r) (ι ⟨a, ha⟩) (ι ⟨b, hb⟩) from h)
    rcases lineTime_eq_or_lt_of_le ((lineTime.restrict_precausality_le_iff _ _ _).1 h6) with h7 | h7
    · exact h7.le
    · exact h7.le
  · rcases h.eq_or_lt with rfl | h
    · exact circleTime.causality.le_refl (hmaps ha)
    · exact circleTime.causality.le_of_lt (hlt h)
  · have h6 : (lineTime.restrict J).causality.lt ⊤ ⟨a, ha⟩ ⟨b, hb⟩ := (h1.lt_iff_of_isLocalDiffeomorph h2 h3 h4 h5).2 (show circleTime.causality.lt (shortArc t r) (ι ⟨a, ha⟩) (ι ⟨b, hb⟩) from h)
    exact lineTime_lt_of_lt ((lineTime.restrict_precausality_lt_iff _ _ _).1 h6)

/-- An arc of the circle that stays in a short arc is a segment of the interval. -/
theorem isCircleArc_shortArc {t r : ℝ} (hr : r ≤ 1 / 4) {a b a' b' : ℝ} (ha : a ∈ Ioo (t - r) (t + r)) (hb : b ∈ Ioo (t - r) (t + r)) (hab' : a' ≤ b')
    (h : Causal.IsCircleArc (shortArc t r) (toCircle a) (toCircle b) a' b') : ∃ n : ℤ, a = a' + n ∧ b = b' + n := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨n, hn⟩ := toCircle_eq_iff.1 (show toCircle a' = toCircle a from h1)
  have h4 : b' + n < t + r := by
    by_contra hlt
    push Not at hlt
    obtain ⟨w, hw, hwe⟩ := h3 (t + r - n) ⟨by linarith [ha.2], by linarith⟩
    obtain ⟨k, hk⟩ := toCircle_eq_iff.1 (show toCircle w = toCircle (t + r - n) from hwe)
    have h5 : (0 : ℝ) < ((k + n : ℤ) : ℝ) := by push_cast; linarith [hw.2]
    have h6 : ((k + n : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hw.1]
    have h7 : 0 < k + n := by exact_mod_cast h5
    have h8 : k + n < 1 := by exact_mod_cast h6
    omega
  refine ⟨n, hn, injOn_toCircle hr hb ⟨by linarith [ha.1], h4⟩ ?_⟩
  exact (show toCircle b' = toCircle b from h2).symm.trans (toCircle_eq_iff.2 ⟨n, rfl⟩)

/-- **The causality of `(ℝ/ℤ, -dt²)` is lean-causal's `timelikeCircle`**: `x ≤_U y` when an arc of `U`, run in the direction of the time, goes from `x` to `y`. -/
theorem circleTime_causality : circleTime.causality = Causal.timelikeCircle := by
  refine Causal.Causality.eq_of_agree_on_basis {O | ∃ t r : ℝ, r ≤ 1 / 4 ∧ O = shortArc t r} (fun V x hx ↦ ?_) (fun V ↦ circleTime.causality_absolutelyMinimalOn V)
    (fun V ↦ Causal.timelikeCircle.glues V) ?_
  · obtain ⟨t, rfl⟩ := toCircle_surjective x
    obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhds_iff.1 ((V.isOpen.preimage isLocalHomeomorph_toCircle.continuous).mem_nhds hx)
    have hr : 0 < min ε (1 / 4) := lt_min hε (by norm_num)
    refine ⟨shortArc t (min ε (1 / 4)), ⟨t, _, min_le_right _ _, rfl⟩, ?_, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    refine h1 ?_
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu.1, min_le_left ε (1 / 4)], by linarith [hu.2, min_le_left ε (1 / 4)]⟩
  · rintro _ ⟨t, r, hr, rfl⟩ x y
    have key : x ∈ shortArc t r → y ∈ shortArc t r → (circleTime.causality.le (shortArc t r) x y ↔ Causal.timelikeCircle.le (shortArc t r) x y) ∧
        (circleTime.causality.lt (shortArc t r) x y ↔ Causal.timelikeCircle.lt (shortArc t r) x y) := by
      rintro ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
      obtain ⟨h1, h2⟩ := circleTime_shortArc hr ha hb
      have h3 : ∀ u ∈ Icc a b, (u : UnitAddCircle) ∈ (shortArc t r : Set UnitAddCircle) := fun u hu ↦ ⟨u, ordConnected_Ioo.out ha hb hu, rfl⟩
      refine ⟨h1.trans ⟨fun h ↦ ⟨a, b, h, rfl, rfl, h3⟩, ?_⟩, h2.trans ⟨fun h ↦ ⟨a, b, h, rfl, rfl, h3⟩, ?_⟩⟩
      · rintro ⟨a', b', hab, h⟩
        obtain ⟨n, rfl, rfl⟩ := isCircleArc_shortArc hr ha hb hab h
        linarith
      · rintro ⟨a', b', hab, h⟩
        obtain ⟨n, rfl, rfl⟩ := isCircleArc_shortArc hr ha hb hab.le h
        linarith
    exact ⟨⟨fun h ↦ (key (circleTime.causality.le_mem_left h) (circleTime.causality.le_mem_right h)).1.1 h,
        fun h ↦ (key (Causal.timelikeCircle.le_mem_left h) (Causal.timelikeCircle.le_mem_right h)).1.2 h⟩,
      ⟨fun h ↦ (key (circleTime.causality.lt_mem_left h) (circleTime.causality.lt_mem_right h)).2.1 h,
        fun h ↦ (key (Causal.timelikeCircle.lt_mem_left h) (Causal.timelikeCircle.lt_mem_right h)).2.2 h⟩⟩

/-- **`(ℝ/ℤ, -dt²)` has the Cauchy surface `{0}`, the points of the image being counted, and is not causal.** -/
theorem circleTime_isCauchySurface_not_isCausal : circleTime.causality.IsCauchySurface {0} ∧ ¬ circleTime.causality.IsCausal := by
  rw [circleTime_causality]
  exact ⟨Causal.timelikeCircle_isCauchySurface, Causal.timelikeCircle_not_isCausal⟩

/-- **The dimension cannot be dropped** from `TimeOrientation.isCausal_of_isCauchySurface`: a smooth time-oriented Lorentzian manifold of dimension 1, compact, connected, Hausdorff and second countable, with a one-point Cauchy
surface in the sense of the library (one **point** of the image, which a curve may pass at many parameters), which is not causal. -/
theorem exists_circle_isCauchySurface_not_isCausal : ∃ s : LorentzStructure ℝ ∞ ∞ UnitAddCircle, (∃ p, s.causality.IsCauchySurface {p}) ∧ ¬ s.causality.IsCausal :=
  ⟨{ g := circleMetric, isCk := circleMetric_isCkMetric, τ := circleTime }, ⟨0, circleTime_isCauchySurface_not_isCausal.1⟩, circleTime_isCauchySurface_not_isCausal.2⟩

end Lorentz
