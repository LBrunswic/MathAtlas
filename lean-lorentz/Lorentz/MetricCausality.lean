import Lorentz.Curves
import Lorentz.Minkowski
import Causal.ArcConnected
import Causal.GluingCausality
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The causality of a time-oriented Lorentzian metric, continuous or better

Cited: `ex:causalities_lines` — `ETT.tex:265`, item 5 (`ETT.tex:276`). No label is marked: this file
is the general half of that item, for one time orientation; see SCOPE.

> Minkowski spacetime $\E^{1,n}$ for $n\geq1$, and more generally every Lorentzian manifold.

For a time-oriented **continuous** metric on a C¹ manifold:

1. `TimeOrientation.isOpen_lt_right`, `isOpen_lt_left`: `I^±_U(x)` is open. The future timelike
   vectors are open in the tangent bundle (`isOpen_isFutureTimelike`), so the last arc can be cut at
   a parameter near `1` and continued by a segment of the chart to any near point
   (`TimelikeStep.eventually_lt`). No exponential map. The past is the future of the opposite time
   orientation (`reverse_precausality`).
2. `IsArc.causalCurveOn`, `IsArc.chronalCurveOn`: a C¹ causal (timelike) arc is a causal (chronal)
   curve of lean-causal, `Causal.CurveOn`. So `≤_U` and `≪_U` are realised by curves over `[0, 1]`
   on every open `U` (`le_iff_exists_curveOn`, `lt_iff_exists_curveOn`), and the precausality glues
   (`precausality_glues`).
3. `TimeOrientation.causality`, with `causality_causallyArcConnected` and
   `causality_absolutelyMinimal`, in lean-causal's definitions.

The instance is `Lorentz.minkowskiTime` (`minkowskiTime_instance`). Its relations stay in the
light cone: `x ≤ y` gives `‖y.2 - x.2‖ ≤ y.1 - x.1`, strictly for `≪`
(`minkowskiTime_norm_le_of_le`, `minkowskiTime_norm_lt_of_lt`).

## Hypothesis checklist

| hypothesis of the setting | here |
|---|---|
| the metric is smooth (or C², Lipschitz) | ⚠ weakened: continuous |
| the manifold is smooth | ⚠ weakened: C¹ |
| finite dimension, Hausdorff, second countable | ⚠ weakened: not used |
| time orientation | ⚠ strengthened: a continuous timelike field, not asked at `ETT.tex:276` |

## SCOPE (disclosed)

* Item 5 says "every Lorentzian manifold"; here a time orientation is given. Items 1–4 of
  `ex:causalities_lines` are not in this file.
* `≤` and `≪` are those of piecewise C¹ curves, at every regularity (`Lorentz.Curves`, SCOPE;
  `docs/DESIGN.md`, § 4). For a metric that is not smooth, `≤` is not compared with the relation of
  locally Lipschitz causal curves.
* The curves of `Causal.CurveOn` realising `≤_U` are continuous and locally increasing; the converse
  proved is that such a curve gives the relation, not that it is piecewise C¹.
* The comparison of `minkowskiTime.causality` with `Causal.minkowski` is not made here
  (T-lor-minkowski-comparison): the relations are shown to stay in the light cone, not to fill it.
* `glues_of_curves` is a local copy of a lemma planned for lean-causal
  (`lean-causal/docs/GLUING-DESIGN.md`, § 4).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Relation Topology Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### The cone is open -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A real function on a space over `M`, continuous as a map to the trivial bundle, is
continuous. -/
theorem continuous_of_trivial_bundle {X : Type*} [TopologicalSpace X] {b : X → M} {f : X → ℝ}
    (h : Continuous fun m ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (b m) (f m)) :
    Continuous f := by
  rw [continuous_iff_continuousAt] at h ⊢
  intro m
  have := h m
  simp only [FiberBundle.continuousAt_totalSpace] at this
  exact this.2

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- `v ↦ g(v, v)` is continuous on the tangent bundle. -/
theorem _root_.Lorentz.Metric.continuous_val_self (g : Metric E M) :
    Continuous fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.val p.1 p.2 p.2 := by
  have hb : Continuous fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1 := FiberBundle.continuous_proj _ _
  exact continuous_of_trivial_bundle (M := M) (b := fun p ↦ p.1)
    (Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (E₂ := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
      (E₃ := Bundle.Trivial M ℝ) (b := fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1)
      (g.contMDiff_zero.continuous.comp hb) continuous_id continuous_id)

/-- `v ↦ g(T, v)` is continuous on the tangent bundle. -/
theorem continuous_val_field :
    Continuous fun p : TangentBundle 𝓘(ℝ, E) M ↦ g.val p.1 (τ.field p.1) p.2 := by
  have hb : Continuous fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1 := FiberBundle.continuous_proj _ _
  exact continuous_of_trivial_bundle (M := M) (b := fun p ↦ p.1)
    (Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
      (E₁ := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) (E₂ := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
      (E₃ := Bundle.Trivial M ℝ) (b := fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1)
      (g.contMDiff_zero.continuous.comp hb) (τ.continuous_field.comp hb) continuous_id)

/-- **The cone is open**: the future-directed timelike vectors of a continuous metric form an open
subset of the tangent bundle. -/
theorem isOpen_isFutureTimelike :
    IsOpen {p : TangentBundle 𝓘(ℝ, E) M | τ.IsFutureTimelike p.2} :=
  (isOpen_lt g.continuous_val_self continuous_const).inter
    (isOpen_lt τ.continuous_val_field continuous_const)

variable {τ} in
theorem IsFutureTimelike.smul {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (h : τ.IsFutureTimelike v)
    {k : ℝ} (hk : 0 < k) : τ.IsFutureTimelike (k • v) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [Metric.IsTimelike, map_smul, smul_apply, smul_eq_mul] at h1 ⊢
    exact mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg hk h1)
  · simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hk h2

variable {τ} in
theorem IsFutureCausal.smul {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (h : τ.IsFutureCausal v)
    {k : ℝ} (hk : 0 < k) : τ.IsFutureCausal (k • v) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨⟨smul_ne_zero hk.ne' h0, ?_⟩, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (mul_nonpos_of_nonneg_of_nonpos hk.le h1)
  · simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hk h2

/-- `-v` is future-directed timelike for the opposite orientation when `v` is for `τ`. -/
theorem reverse_isFutureTimelike_neg {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (h : τ.IsFutureTimelike v) : τ.reverse.IsFutureTimelike (-v) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simpa [Metric.IsTimelike] using h1, ?_⟩
  simpa [reverse] using h2

/-- `-v` is future-directed causal for the opposite orientation when `v` is for `τ`. -/
theorem reverse_isFutureCausal_neg {x : M} {v : TangentSpace 𝓘(ℝ, E) x}
    (h : τ.IsFutureCausal v) : τ.reverse.IsFutureCausal (-v) := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  refine ⟨⟨neg_ne_zero.2 h0, by simpa using h1⟩, ?_⟩
  simpa [reverse] using h2

@[simp] theorem reverse_reverse : τ.reverse.reverse = τ := by
  obtain ⟨f, h1, h2⟩ := τ
  simp [reverse]

end TimeOrientation

/-! ### Velocities of reparametrised curves and of curves read in a chart -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity of `γ ∘ (t ↦ s + k t)`. -/
theorem velocity_comp_affine {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    {s k : ℝ} (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, s + k * t ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    velocity (E := E) (fun t ↦ γ (s + k * t)) t = k • velocity (E := E) γ (s + k * t) := by
  have h1 := ((hγ _ (hmaps t ht)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ s + k * t) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ k) := by
    refine HasFDerivWithinAt.hasMFDerivWithinAt ?_
    have : HasDerivAt (fun t : ℝ ↦ s + k * t) k t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_add s
    exact this.hasDerivWithinAt.hasFDerivWithinAt
  have h3 := HasMFDerivWithinAt.comp (u := Icc 0 1) (f := fun t : ℝ ↦ s + k * t) t h1 h2 hmaps
  have h4 := h3.mfderivWithin (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have h5 : velocity (E := E) (fun t ↦ γ (s + k * t)) t =
      mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (s + k * t) k := by
    unfold velocity
    erw [h4]
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) (s + k * t)
      (ContinuousLinearMap.toSpanSingleton ℝ k (1 : ℝ)) = _
    simp
  rw [h5]
  unfold velocity
  rw [← map_smul]
  congr 1
  exact (mul_one k).symm

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contMDiffOn_comp_affine {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1))
    {s k : ℝ} (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, s + k * t ∈ Icc (0 : ℝ) 1) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t ↦ γ (s + k * t)) (Icc 0 1) :=
  hγ.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) hmaps

/-- The vector of `T M` with coordinates `(q, w)` in the chart at `y`. -/
def chartVec (y : M) (p : E × E) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨(chartAt E y).symm p.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm p.1 p.2⟩

theorem mdifferentiableAt_chart_symm {y : M} {q : E} (hq : q ∈ (chartAt E y).target) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm q :=
  ((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) q hq).contMDiffAt
    ((chartAt E y).open_target.mem_nhds hq)).mdifferentiableAt one_ne_zero

theorem continuousOn_chartVec (y : M) :
    ContinuousOn (chartVec (E := E) y) ((chartAt E y).target ×ˢ univ) := by
  have hopen := (chartAt E y).open_target
  have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) (x := y)).continuousOn_tangentMapWithin
    le_rfl hopen.uniqueMDiffOn
  have h2 : Continuous fun p : E × E ↦ (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous
  refine (h1.comp h2.continuousOn fun p hp ↦ hp.1).congr fun p hp ↦ ?_
  have := tangentMapWithin_eq_tangentMap (p := (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
    (hopen.uniqueMDiffOn p.1 hp.1) (mdifferentiableAt_chart_symm (M := M) hp.1)
  exact this.symm

/-- The velocity of a curve given in the chart at `y`. -/
theorem velocity_chart_symm {y : M} {γ : ℝ → M} {c : ℝ → E} {w : E} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hc : HasDerivWithinAt c w (Icc 0 1) t)
    (hct : c t ∈ (chartAt E y).target) (hγ : γ =ᶠ[𝓝[Icc 0 1] t] fun t ↦ (chartAt E y).symm (c t)) :
    (⟨γ t, velocity (E := E) γ t⟩ : TangentBundle 𝓘(ℝ, E) M) = chartVec y (c t, w) := by
  have h1 := (mdifferentiableAt_chart_symm (M := M) hct).hasMFDerivAt
  have h2 := h1.comp_hasMFDerivWithinAt t hc.hasFDerivWithinAt.hasMFDerivWithinAt
  have e : γ t = (chartAt E y).symm (c t) := hγ.self_of_nhdsWithin ht
  have h3 := (h2.congr_of_eventuallyEq hγ e).mfderivWithin
    (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
  have h4 : velocity (E := E) γ t =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm (c t) w : E) := by
    unfold velocity
    erw [h3]
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm (c t)
      (ContinuousLinearMap.toSpanSingleton ℝ w (1 : ℝ)) = _
    simp
  rw [h4]
  unfold chartVec
  rw [e]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-! ### Sub-arcs and reversal -/

section Arcs

variable {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {U N : Opens M} {γ : ℝ → M} {x y : M}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A sub-arc, reparametrised by `[0, 1]`, is an arc of every open set containing its image. -/
theorem IsArc.subarc (hP : ∀ {x : M} {v : TangentSpace 𝓘(ℝ, E) x} {k : ℝ}, 0 < k → P v → P (k • v))
    (h : IsArc P U γ x y) {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s') (hs' : s' ≤ 1)
    (hN : ∀ t ∈ Icc s s', γ t ∈ N) :
    IsArc P N (fun t ↦ γ (s + (s' - s) * t)) (γ s) (γ s') := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, s + (s' - s) * t ∈ Icc s s' := fun t ht ↦
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hm' : ∀ t ∈ Icc (0 : ℝ) 1, s + (s' - s) * t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    Icc_subset_Icc hs hs' (hm t ht)
  refine ⟨contMDiffOn_comp_affine h.contMDiffOn hm', fun t ht ↦ hN _ (hm t ht), fun t ht ↦ ?_,
    by simp, by simp⟩
  rw [velocity_comp_affine h.contMDiffOn hm' ht]
  exact hP (sub_pos.2 hss') (h.velocity _ (hm' t ht))

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The reversed arc of an arc with velocities in `P` has its velocities in `Q`, if `Q (-v)` holds
whenever `P v` does. -/
theorem IsArc.reverse {Q : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop}
    (hPQ : ∀ {x : M} {v : TangentSpace 𝓘(ℝ, E) x}, P v → Q (-v)) (h : IsArc P U γ x y) :
    IsArc Q U (fun t ↦ γ (1 + (-1) * t)) y x := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 1 + (-1) * t ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨contMDiffOn_comp_affine h.contMDiffOn hm,
    fun t ht ↦ h.mem _ (hm t ht), fun t ht ↦ ?_, by simpa using h.target, by simpa using h.source⟩
  rw [velocity_comp_affine h.contMDiffOn hm ht, neg_one_smul]
  exact hPQ (h.velocity _ (hm t ht))

theorem CausalStep.reverse (h : τ.CausalStep U x y) : τ.reverse.CausalStep U y x := by
  obtain ⟨γ, h⟩ := h
  exact ⟨_, h.reverse fun h ↦ τ.reverse_isFutureCausal_neg h⟩

theorem TimelikeStep.reverse (h : τ.TimelikeStep U x y) : τ.reverse.TimelikeStep U y x := by
  obtain ⟨γ, h⟩ := h
  exact ⟨_, h.reverse fun h ↦ τ.reverse_isFutureTimelike_neg h⟩

/-- **Time reversal**: the precausality of the opposite orientation is the dual one. -/
theorem reverse_precausality : τ.reverse.precausality = τ.precausality.dual := by
  have hle : ∀ (σ : TimeOrientation g) (U : Opens M) (x y : M), σ.precausality.le U x y →
      σ.reverse.precausality.le U y x := by
    rintro σ U x y (⟨rfl, h⟩ | h)
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr (transGen_swap.1 (TransGen.mono (fun a b hab ↦ CausalStep.reverse σ hab) h))
  have hlt : ∀ (σ : TimeOrientation g) (U : Opens M) (x y : M), σ.precausality.lt U x y →
      σ.reverse.precausality.lt U y x := fun σ U x y h ↦
    transGen_swap.1 (TransGen.mono (fun a b hab ↦ TimelikeStep.reverse σ hab) h)
  ext U x y
  · exact ⟨fun h ↦ by
      have := hle _ _ _ _ h
      rw [reverse_reverse] at this
      exact this, hle _ _ _ _⟩
  · exact ⟨fun h ↦ by
      have := hlt _ _ _ _ h
      rw [reverse_reverse] at this
      exact this, hlt _ _ _ _⟩

end Arcs

/-! ### Openness of the chronological relation -/

variable {U : Opens M}

/-- **The last arc can be moved.** If a timelike arc of `U` goes from `z` to `y`, then `y'` is in
the chronological future of `z` in `U` for every `y'` near `y`: follow the arc up to a parameter `s`
near `1`, then a segment of the chart at `y`. -/
theorem TimelikeStep.eventually_lt {z y : M} (h : τ.TimelikeStep U z y) :
    ∀ᶠ y' in 𝓝 y, τ.precausality.lt U z y' := by
  obtain ⟨γ, hγ⟩ := h
  set e := chartAt E y with he
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hcont : ContinuousWithinAt γ (Icc 0 1) 1 := hγ.contMDiffOn.continuousOn 1 h1
  have hy : y ∈ e.source := mem_chart_source E y
  -- the arc in the chart, near its end point
  have hsrc : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, γ t ∈ e.source :=
    hcont (by rw [hγ.target]; exact e.open_source.mem_nhds hy)
  have hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ e (γ t)) (Icc 0 1) 1 := by
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ 1) := by
      rw [hγ.target]
      exact ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) y hy).contMDiffAt
        (e.open_source.mem_nhds hy)).mdifferentiableAt one_ne_zero
    exact h2.comp_mdifferentiableWithinAt 1
      ((hγ.contMDiffOn 1 h1).mdifferentiableWithinAt one_ne_zero)
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, HasDerivWithinAt (fun t ↦ e (γ t)) v₀ (Icc 0 1) 1 :=
    ⟨_, (mdifferentiableWithinAt_iff_differentiableWithinAt.1 hu).hasDerivWithinAt⟩
  have hvel := velocity_chart_symm (y := y) (γ := γ) h1 hv₀
    (by rw [hγ.target]; exact e.map_source hy)
    (hsrc.mono fun t ht ↦ (e.left_inv ht).symm)
  -- the open cone in the chart
  set 𝒞 : Set (E × E) := (e.target ×ˢ univ) ∩
    chartVec y ⁻¹' ({p | τ.IsFutureTimelike p.2} ∩ (TotalSpace.proj ⁻¹' (U : Set M))) with h𝒞
  have hCopen : IsOpen 𝒞 := (continuousOn_chartVec y).isOpen_inter_preimage
    (e.open_target.prod isOpen_univ)
    (τ.isOpen_isFutureTimelike.inter (U.isOpen.preimage (FiberBundle.continuous_proj _ _)))
  have hmem : (e y, v₀) ∈ 𝒞 := by
    refine ⟨⟨e.map_source hy, trivial⟩, ?_⟩
    have : chartVec (E := E) y (e y, v₀) = ⟨γ 1, velocity (E := E) γ 1⟩ := by
      rw [hvel, hγ.target]
    rw [mem_preimage, this]
    exact ⟨hγ.velocity 1 h1, hγ.mem 1 h1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCopen _ hmem
  have hin : ∀ q w : E, dist q (e y) < ε → dist w v₀ < ε → (q, w) ∈ 𝒞 := fun q w hq hw ↦
    hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq hw)
  -- the parameter `s`
  have hlin : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1,
      ‖e (γ t) - e (γ 1) - (t - 1) • v₀‖ ≤ ε / 2 * ‖t - 1‖ :=
    (hasDerivWithinAt_iff_isLittleO.1 hv₀).def (half_pos hε)
  have hnear : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 1, dist (e (γ t)) (e y) < ε := by
    have := hv₀.continuousWithinAt (Metric.ball_mem_nhds _ hε)
    rw [hγ.target] at this
    exact this
  have hle : 𝓝[Ioo (0 : ℝ) 1] 1 ≤ 𝓝[Icc (0 : ℝ) 1] 1 := nhdsWithin_mono _ Ioo_subset_Icc_self
  haveI : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]; exact h1
  obtain ⟨s, ⟨⟨hs1, hs2⟩, hs3⟩, hs4⟩ := ((((hlin.and hnear).and hsrc).filter_mono hle).and
    self_mem_nhdsWithin).exists
  have hs : 0 < 1 - s := sub_pos.2 hs4.2
  -- the near points
  have hnhds : ∀ᶠ y' in 𝓝 y, y' ∈ e.source ∧ dist (e y') (e y) < min ε (ε / 2 * (1 - s)) :=
    (e.open_source.mem_nhds hy |> Filter.Eventually.and <|
      (e.continuousAt hy) (Metric.ball_mem_nhds _ (lt_min hε (mul_pos (half_pos hε) hs))))
  filter_upwards [hnhds] with y' ⟨hy's, hy'd⟩
  have hfirst : τ.TimelikeStep U z (γ s) := by
    have := IsArc.subarc (P := fun v ↦ τ.IsFutureTimelike v) (N := U)
      (fun hk h ↦ h.smul hk) hγ le_rfl hs4.1 hs4.2.le
      (fun t ht ↦ hγ.mem t ⟨ht.1, ht.2.trans hs4.2.le⟩)
    rw [hγ.source] at this
    exact ⟨_, this⟩
  refine (TransGen.single hfirst).tail ?_
  -- the segment
  set a := e (γ s) with ha
  set d := e y' - a with hd
  have hdir : dist ((1 - s)⁻¹ • d) v₀ < ε := by
    rw [dist_eq_norm]
    have e1 : (1 - s)⁻¹ • d - v₀ = (1 - s)⁻¹ • (d - (1 - s) • v₀) := by
      rw [smul_sub _ d, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have e2 : d - (1 - s) • v₀ = (e y' - e y) - (e (γ s) - e (γ 1) - (s - 1) • v₀) := by
      rw [hd, ha, hγ.target]; module
    have e3 : ‖d - (1 - s) • v₀‖ < ε * (1 - s) := by
      rw [e2]
      refine (norm_sub_le _ _).trans_lt ?_
      have h5 : ‖e y' - e y‖ < ε / 2 * (1 - s) := by
        rw [← dist_eq_norm]; exact hy'd.trans_le (min_le_right _ _)
      have h6 : ‖s - 1‖ = 1 - s := by
        rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos hs]
      rw [h6] at hs1
      linarith
    rw [e1, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_lt_iff₀ hs]
    linarith
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (a + t • d, (1 - s)⁻¹ • d) ∈ 𝒞 := by
    intro t ht
    refine hin _ _ ?_ hdir
    have hconv := (convex_ball (e y) ε).add_smul_sub_mem (x := a) (y := e y')
      (Metric.mem_ball.2 hs2) (Metric.mem_ball.2 (hy'd.trans_le (min_le_left _ _))) ht
    exact Metric.mem_ball.1 hconv
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ a + t • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add a
  refine ⟨fun t ↦ e.symm (a + t • d), ?_, fun t ht ↦ (hseg t ht).2.2, fun t ht ↦ ?_, ?_, ?_⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) (x := y)).comp
      (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (fun t ht ↦ (hseg t ht).1.1)
  · have h7 := velocity_chart_symm (y := y) (γ := fun t ↦ e.symm (a + t • d)) ht
      (hderiv t).hasDerivWithinAt (hseg t ht).1.1 Filter.EventuallyEq.rfl
    have h8 : τ.IsFutureTimelike (chartVec (E := E) y (a + t • d, d)).2 := by
      have h9 := IsFutureTimelike.smul (hseg t ht).2.1 hs
      have h10 : (1 - s) • (chartVec (E := E) y (a + t • d, (1 - s)⁻¹ • d)).2 =
          (chartVec (E := E) y (a + t • d, d)).2 := by
        unfold chartVec
        change (1 - s) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm (a + t • d)
          ((1 - s)⁻¹ • d) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm (a + t • d) d
        rw [← map_smul]
        congr 1
        exact smul_inv_smul₀ hs.ne' d
      rw [h10] at h9
      exact h9
    rw [← h7] at h8
    exact h8
  · simp [ha, e.left_inv hs3]
  · simp [hd, e.left_inv hy's]

/-- **`I^+_U(x)` is open**, for a continuous metric. -/
theorem isOpen_lt_right (U : Opens M) (x : M) : IsOpen {y | τ.precausality.lt U x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hy' : TransGen (τ.TimelikeStep U) x y := hy
  cases hy' with
  | single h => exact TimelikeStep.eventually_lt τ h
  | tail h₁ h₂ =>
    exact (TimelikeStep.eventually_lt τ h₂).mono fun y' h ↦ TransGen.trans h₁ h

/-- **`I^-_U(x)` is open**, for a continuous metric. -/
theorem isOpen_lt_left (U : Opens M) (x : M) : IsOpen {y | τ.precausality.lt U y x} := by
  have h := τ.reverse.isOpen_lt_right U x
  rw [reverse_precausality] at h
  exact h

/-! ### The arcs are curves of lean-causal -/

section Curves

variable {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {γ : ℝ → M} {x y : M}

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- An arc of velocities in `P` is a curve for a family of relations containing the one-arc steps
of velocities in `P`. -/
theorem IsArc.curveOn (hP : ∀ {x : M} {v : TangentSpace 𝓘(ℝ, E) x} {k : ℝ}, 0 < k → P v → P (k • v))
    {r : Opens M → M → M → Prop} (hr : ∀ {N : Opens M} {γ x y}, IsArc P N γ x y → r N x y)
    (h : IsArc P U γ x y) : Causal.CurveOn r U γ 0 1 where
  mem := h.mem
  rel t ht N _ htN := by
    have hc := h.contMDiffOn.continuousOn t ht (N.isOpen.mem_nhds htN)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (Filter.mem_map.1 hc)
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    refine hr (IsArc.subarc hP h hs.1 h2 hs'.2 fun q hq ↦ hsub ⟨?_, ?_⟩)
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
    · exact ⟨hs.1.trans hq.1, hq.2.trans hs'.2⟩

variable {τ}

/-- A C¹ future-directed causal arc of `U` is a future causal curve of `U`, in lean-causal's
sense. -/
theorem IsArc.causalCurveOn (h : IsArc (fun v ↦ τ.IsFutureCausal v) U γ x y) :
    Causal.CurveOn τ.precausality.le U γ 0 1 :=
  h.curveOn (fun hk h ↦ h.smul hk) fun h ↦ Or.inr (TransGen.single ⟨_, h⟩)

/-- A C¹ future-directed timelike arc of `U` is a future chronal curve of `U`, in lean-causal's
sense. -/
theorem IsArc.chronalCurveOn (h : IsArc (fun v ↦ τ.IsFutureTimelike v) U γ x y) :
    Causal.CurveOn τ.precausality.lt U γ 0 1 :=
  h.curveOn (fun hk h ↦ h.smul hk) fun h ↦ TransGen.single ⟨_, h⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A chain of steps, each realised by a curve of `U`, is realised by a curve of `U`. -/
theorem exists_curveOn_of_transGen {r : Opens M → M → M → Prop} (hr : Causal.IsRelFamily r)
    {s : M → M → Prop}
    (hs : ∀ a b, s a b → ∃ c : ℝ → M, Causal.CurveOn r U c 0 1 ∧ c 0 = a ∧ c 1 = b)
    (h : TransGen s x y) : ∃ c : ℝ → M, Causal.CurveOn r U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  induction h with
  | single h => exact hs _ _ h
  | tail _ h ih =>
    obtain ⟨c₁, hc₁, h0, h1⟩ := ih
    obtain ⟨c₂, hc₂, h0', h1'⟩ := hs _ _ h
    obtain ⟨c, hc, h2, h3⟩ := Causal.CurveOn.exists_concat hr hc₁ hc₂ (h1.trans h0'.symm)
    exact ⟨c, hc, h2.trans h0, h3.trans h1'⟩

variable (τ)

/-- `≤_U` is realised by causal curves of `U` over `[0, 1]`, on every open `U`. -/
theorem le_iff_exists_curveOn (U : Opens M) (x y : M) : τ.precausality.le U x y ↔
    ∃ c : ℝ → M, Causal.CurveOn τ.precausality.le U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  constructor
  · rintro (⟨rfl, hx⟩ | h)
    · exact ⟨fun _ ↦ x, ⟨fun _ _ ↦ hx, fun t _ N _ htN ↦ ⟨t - 1, t + 1, by linarith, by linarith,
        fun _ _ _ _ _ _ _ ↦ τ.precausality.le_refl htN⟩⟩, rfl, rfl⟩
    · refine exists_curveOn_of_transGen τ.precausality.isRelFamily_le ?_ h
      rintro a b ⟨γ, hγ⟩
      exact ⟨γ, hγ.causalCurveOn, hγ.source, hγ.target⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.rel_of_lt τ.precausality.isRelFamily_le le_rfl zero_lt_one le_rfl

/-- `≪_U` is realised by chronal curves of `U` over `[0, 1]`, on every open `U`. -/
theorem lt_iff_exists_curveOn (U : Opens M) (x y : M) : τ.precausality.lt U x y ↔
    ∃ c : ℝ → M, Causal.CurveOn τ.precausality.lt U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  constructor
  · intro h
    refine exists_curveOn_of_transGen τ.precausality.isRelFamily_lt ?_ h
    rintro a b ⟨γ, hγ⟩
    exact ⟨γ, hγ.chronalCurveOn, hγ.source, hγ.target⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.rel_of_lt τ.precausality.isRelFamily_lt le_rfl zero_lt_one le_rfl

end Curves

end TimeOrientation

/-- A precausality whose two relations are realised by curves over `[0, 1]` on every open set glues.
A local copy, on the precausality, of `Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn`
(`lean-causal/docs/GLUING-DESIGN.md`, § 4, step 1), to be dropped when the pin has it. -/
theorem glues_of_curves {X : Type*} [TopologicalSpace X] {Q : Causal.Precausality X}
    (hle : ∀ (U : Opens X) (x y : X), Q.le U x y →
      ∃ c : ℝ → X, Causal.CurveOn Q.le U c 0 1 ∧ c 0 = x ∧ c 1 = y)
    (hlt : ∀ (U : Opens X) (x y : X), Q.lt U x y →
      ∃ c : ℝ → X, Causal.CurveOn Q.lt U c 0 1 ∧ c 0 = x ∧ c 1 = y) : Q.Glues := by
  intro W S hS V hV x y
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨c, hc, rfl, rfl⟩ := hle V x y hxy
    exact hc.transGen_link S (fun t ht ↦ hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl
  · obtain ⟨c, hc, rfl, rfl⟩ := hlt V x y hxy
    exact hc.transGen_link S (fun t ht ↦ hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- **The precausality of a continuous Lorentzian metric glues on every open set.** -/
theorem precausality_glues : τ.precausality.Glues :=
  glues_of_curves (fun U x y ↦ (τ.le_iff_exists_curveOn U x y).1)
    fun U x y ↦ (τ.lt_iff_exists_curveOn U x y).1

/-- **The causality of a time-oriented Lorentzian metric**, continuous or better. -/
def causality : Causal.Causality M where
  toPrecausality := τ.precausality
  le_of_lt := precausality_le_of_lt
  isOpen_lt_right := τ.isOpen_lt_right
  isOpen_lt_left := τ.isOpen_lt_left

@[simp] theorem causality_toPrecausality : τ.causality.toPrecausality = τ.precausality := rfl

/-- **The causality of a continuous Lorentzian metric is causally arc-connected.** -/
theorem causality_causallyArcConnected : τ.causality.CausallyArcConnected :=
  fun U _ x y ↦ ⟨τ.le_iff_exists_curveOn U x y, τ.lt_iff_exists_curveOn U x y⟩

/-- The causality of a continuous Lorentzian metric is absolutely minimal on every open set. -/
theorem causality_absolutelyMinimalOn (W : Opens M) : τ.causality.AbsolutelyMinimalOn W :=
  τ.precausality_glues W

/-- The causality of a continuous Lorentzian metric is absolutely minimal. -/
theorem causality_absolutelyMinimal : τ.causality.AbsolutelyMinimal :=
  τ.precausality_glues.absolutelyMinimal

/-- The causality of the opposite time orientation is the dual causality. -/
theorem reverse_causality : τ.reverse.causality = τ.causality.dual :=
  Causal.causality_eq_of_toPrecausality τ.reverse_precausality

end TimeOrientation

/-! ### Minkowski space -/

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable {F} in
/-- Along a future-directed causal arc of Minkowski space the time coordinate increases. -/
theorem minkowskiTime_causalStep_fst_lt {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (minkowskiTime F).CausalStep U x y) : x.1 < y.1 := by
  obtain ⟨γ, h1, -, h3, rfl, rfl⟩ := h
  have hc : ContDiffOn ℝ 1 γ (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 h1
  have hm : StrictMonoOn (fun t ↦ (γ t).1) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuous_fst.comp_continuousOn hc.continuousOn) fun t ht ↦ ?_
    have ht' := interior_subset ht
    have hnhds := mem_interior_iff_mem_nhds.1 ht
    have hv := (h3 t ht').2
    have hd : DifferentiableAt ℝ γ t :=
      (hc.differentiableOn one_ne_zero t ht').differentiableAt hnhds
    have e : (velocity (E := ℝ × F) γ t : ℝ × F) = deriv γ t := by
      unfold velocity
      rw [mfderivWithin_eq_fderivWithin]
      change (fderivWithin ℝ γ (Icc 0 1) t) 1 = _
      rw [fderivWithin_of_mem_nhds hnhds]; rfl
    change minkowskiForm F (1, 0) (velocity (E := ℝ × F) γ t : ℝ × F) < 0 at hv
    rw [e] at hv
    have h9 : HasDerivAt (fun t ↦ (γ t).1) (deriv γ t).1 t := by
      simpa [Function.comp_def] using
        (hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivAt t hd.hasDerivAt
    rw [h9.deriv]
    simpa using hv
  exact hm (by simp) (by simp) zero_lt_one

variable {F} in
/-- In Minkowski space `x ≤ y` implies `x = y` or that `y` is strictly later than `x`. -/
theorem minkowskiTime_eq_or_fst_lt {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (minkowskiTime F).causality.le U x y) : x = y ∨ x.1 < y.1 := by
  rcases h with ⟨h, -⟩ | h
  · exact Or.inl h
  · right
    induction h with
    | single h => exact minkowskiTime_causalStep_fst_lt h
    | tail _ h ih => exact ih.trans (minkowskiTime_causalStep_fst_lt h)

variable {F} in
/-- The velocity of a causal arc of Minkowski space lies in the solid light cone. -/
theorem minkowskiTime_exists_hasDerivWithinAt {U : Opens (ℝ × F)} {x y : ℝ × F} {γ : ℝ → ℝ × F}
    (h : TimeOrientation.IsArc (fun v ↦ (minkowskiTime F).IsFutureCausal v) U γ x y) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ w : ℝ × F, HasDerivWithinAt γ w (Icc 0 1) t ∧ ‖w.2‖ ≤ w.1 := by
  have hc : ContDiffOn ℝ 1 γ (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 h.contMDiffOn
  have hd := (hc.differentiableOn one_ne_zero t ht).hasDerivWithinAt
  obtain ⟨⟨-, h1⟩, h2⟩ := h.velocity t ht
  have e : (velocity (E := ℝ × F) γ t : ℝ × F) = derivWithin γ (Icc 0 1) t := by
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  change minkowskiForm F (velocity (E := ℝ × F) γ t : ℝ × F)
    (velocity (E := ℝ × F) γ t : ℝ × F) ≤ 0 at h1
  change minkowskiForm F (1, 0) (velocity (E := ℝ × F) γ t : ℝ × F) < 0 at h2
  rw [e] at h1 h2
  refine ⟨_, hd, ?_⟩
  simp only [minkowskiForm_apply, real_inner_self_eq_norm_sq] at h1
  have h3 : 0 < (derivWithin γ (Icc 0 1) t).1 := by simpa using h2
  exact abs_le_of_sq_le_sq' (by nlinarith) h3.le |>.2

variable {F} in
/-- A causal arc of Minkowski space stays in the light cone: the mean value inequality. -/
theorem minkowskiTime_causalStep_norm_le {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (minkowskiTime F).CausalStep U x y) : ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
  obtain ⟨γ, h⟩ := h
  have hc : ContinuousOn γ (Icc 0 1) := h.contMDiffOn.continuousOn
  have hex : ∀ t : ℝ, ∃ w : ℝ × F, t ∈ Icc (0 : ℝ) 1 →
      HasDerivWithinAt γ w (Icc 0 1) t ∧ ‖w.2‖ ≤ w.1 := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨w, hw⟩ := minkowskiTime_exists_hasDerivWithinAt h ht
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose w hw using hex
  have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt γ (w t) (Ici t) t := fun t ht ↦
    (hw t (Ico_subset_Icc_self ht)).1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
    (f := fun t ↦ (γ t).2 - (γ 0).2) (f' := fun t ↦ (w t).2)
    (B := fun t ↦ (γ t).1 - (γ 0).1) (B' := fun t ↦ (w t).1)
    ((continuous_snd.comp_continuousOn hc).sub continuousOn_const)
    (fun t ht ↦ ((hasFDerivAt_snd (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t
      (hder t ht)).sub_const _)
    (by simp) ((continuous_fst.comp_continuousOn hc).sub continuousOn_const)
    (fun t ht ↦ ((hasFDerivAt_fst (𝕜 := ℝ) (p := γ t)).comp_hasDerivWithinAt t
      (hder t ht)).sub_const _)
    (fun t ht ↦ (hw t (Ico_subset_Icc_self ht)).2) (right_mem_Icc.2 zero_le_one)
  simpa only [h.source, h.target] using key

variable {F} in
/-- **The causal future of Minkowski space lies in the solid light cone**: `x ≤_U y` implies
`‖y.2 - x.2‖ ≤ y.1 - x.1`, on every open `U`. -/
theorem minkowskiTime_norm_le_of_le {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (minkowskiTime F).causality.le U x y) : ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
  rcases h with ⟨rfl, -⟩ | h
  · simp
  · induction h with
    | single h => exact minkowskiTime_causalStep_norm_le h
    | @tail b c _ h ih =>
      have h1 := minkowskiTime_causalStep_norm_le h
      have h2 := norm_sub_le_norm_sub_add_norm_sub c.2 b.2 x.2
      linarith

variable {F} in
/-- **The chronological future of Minkowski space lies in the open light cone**: `x ≪_U y` implies
`‖y.2 - x.2‖ < y.1 - x.1`. The future being open, `y` can be moved a little to the past. -/
theorem minkowskiTime_norm_lt_of_lt {U : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (minkowskiTime F).causality.lt U x y) : ‖y.2 - x.2‖ < y.1 - x.1 := by
  have h1 : ∀ᶠ z in 𝓝 y, (minkowskiTime F).causality.lt U x z :=
    ((minkowskiTime F).isOpen_lt_right U x).mem_nhds h
  have h2 : Filter.Tendsto (fun s : ℝ ↦ ((s, y.2) : ℝ × F)) (𝓝[<] y.1) (𝓝 y) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ ((s, y.2) : ℝ × F)).tendsto y.1).mono_left
      nhdsWithin_le_nhds
  obtain ⟨s, hs, hlt⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
  have h3 := minkowskiTime_norm_le_of_le ((minkowskiTime F).causality.le_of_lt hs)
  have h4 : s < y.1 := hlt
  simp only at h3
  linarith

variable {F} in
/-- A later point outside the light cone is not in the causal future: `¬ (0, 0) ≤ (1, v)` when
`‖v‖ > 1`. -/
theorem minkowskiTime_not_zero_le_of_one_lt_norm {v : F} (hv : 1 < ‖v‖) :
    ¬ (minkowskiTime F).causality.le ⊤ ((0 : ℝ), (0 : F)) (1, v) := by
  intro h
  have := minkowskiTime_norm_le_of_le h
  simp only [sub_zero] at this
  exact absurd this (not_le.2 hv)

/-- In `ℝ × ℝ`, `(1, 2)` is later than `(0, 0)` and not in its causal future. -/
theorem minkowskiTime_real_not_zero_le :
    ¬ (minkowskiTime ℝ).causality.le ⊤ ((0 : ℝ), (0 : ℝ)) (1, 2) :=
  minkowskiTime_not_zero_le_of_one_lt_norm (by norm_num)

/-- The time axis is timelike: `(0, 0) ≪ (1, 0)` in Minkowski space. -/
theorem minkowskiTime_zero_lt_one :
    (minkowskiTime F).causality.lt ⊤ ((0 : ℝ), (0 : F)) (1, 0) := by
  refine TransGen.single ⟨fun t ↦ (t, 0), contMDiffOn_iff_contDiffOn.2 (by fun_prop),
    fun _ _ ↦ trivial, fun t ht ↦ ?_, rfl, rfl⟩
  have hd : (velocity (E := ℝ × F) (fun t : ℝ ↦ ((t, 0) : ℝ × F)) t : ℝ × F) = (1, 0) := by
    unfold velocity
    rw [mfderivWithin_eq_fderivWithin]
    have : HasDerivWithinAt (fun t : ℝ ↦ ((t, 0) : ℝ × F)) (1, 0) (Icc 0 1) t :=
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : F))).hasDerivWithinAt
    exact this.derivWithin (uniqueDiffOn_Icc_zero_one t ht)
  constructor
  · change minkowskiForm F (velocity (E := ℝ × F) (fun t : ℝ ↦ ((t, 0) : ℝ × F)) t : ℝ × F)
      (velocity (E := ℝ × F) (fun t : ℝ ↦ ((t, 0) : ℝ × F)) t : ℝ × F) < 0
    rw [hd]; simp
  · change minkowskiForm F (1, 0)
      (velocity (E := ℝ × F) (fun t : ℝ ↦ ((t, 0) : ℝ × F)) t : ℝ × F) < 0
    rw [hd]; simp

/-- Time does not run backwards: `¬ (1, 0) ≤ (0, 0)` in Minkowski space. -/
theorem minkowskiTime_not_one_le_zero :
    ¬ (minkowskiTime F).causality.le ⊤ ((1 : ℝ), (0 : F)) (0, 0) := by
  intro h
  rcases minkowskiTime_eq_or_fst_lt h with h | h
  · simp at h
  · norm_num at h

variable {F} in
/-- Two distinct simultaneous points are not causally related. -/
theorem minkowskiTime_not_le_of_simultaneous (t : ℝ) {a b : F} (hab : a ≠ b) :
    ¬ (minkowskiTime F).causality.le ⊤ (t, a) (t, b) := by
  intro h
  rcases minkowskiTime_eq_or_fst_lt h with h | h
  · exact hab (congrArg Prod.snd h)
  · exact lt_irrefl _ h

/-- The causality of Minkowski space is causally arc-connected, its precausality glues, and neither
relation is trivial: `(0, 0) ≪ (1, 0)`, every point near `(1, 0)` is in the future of `(0, 0)`, and
`¬ (1, 0) ≤ (0, 0)`, and `¬ (0, 0) ≤ (1, v)` for `‖v‖ > 1`. -/
theorem minkowskiTime_instance :
    (minkowskiTime F).causality.CausallyArcConnected ∧ (minkowskiTime F).precausality.Glues ∧
      (minkowskiTime F).causality.lt ⊤ ((0 : ℝ), (0 : F)) (1, 0) ∧
      (∀ᶠ y in 𝓝 ((1 : ℝ), (0 : F)), (minkowskiTime F).causality.lt ⊤ ((0 : ℝ), (0 : F)) y) ∧
      ¬ (minkowskiTime F).causality.le ⊤ ((1 : ℝ), (0 : F)) (0, 0) ∧
      ∀ v : F, 1 < ‖v‖ → ¬ (minkowskiTime F).causality.le ⊤ ((0 : ℝ), (0 : F)) (1, v) :=
  ⟨(minkowskiTime F).causality_causallyArcConnected, (minkowskiTime F).precausality_glues,
    minkowskiTime_zero_lt_one F,
    ((minkowskiTime F).isOpen_lt_right ⊤ _).mem_nhds (minkowskiTime_zero_lt_one F),
    minkowskiTime_not_one_le_zero F, fun _ ↦ minkowskiTime_not_zero_le_of_one_lt_norm⟩

end Minkowski

end Lorentz
