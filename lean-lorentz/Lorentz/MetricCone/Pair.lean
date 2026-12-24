import Lorentz.C0ConeSandwich.Cones
import Lorentz.LipschitzPushUp
import Lorentz.IsometricEmbedding
import Causal.Cone
import Causal.Flat.IsomCausal

/-!
# The cone pair of a time-oriented Lorentzian metric

Programme target `T-cone-metric-instance` (DEC-343). No label. For a time orientation `τ` of a continuous Lorentzian metric on a C¹
manifold:

* `TimeOrientation.conePair`: the future timelike vectors inside the future causal ones, a `Causal.ConePair`; every closed cone is
  regular and every open cone is non-empty.
* `coneCausality_lt_iff`: **its `≪` is the `≪` of the package**, on every open set.
* `leNested_coneCausality`: **the `≤` of the package (piecewise C¹ curves) is contained in its `≤`** (one locally Lipschitz curve).
* `coneCausality_exists_closed`: its `≤` is locally closed, in finite dimension, for **every continuous metric**.
* `restrict_coneCausality`: the restriction to an open subset.
* `coneCausality_le_of_cones`, `coneCausality_nested`: inclusion of the causal cones of two metrics nests their relations.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Bundle Relation MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ### C¹ curves over an interval -/

/-- A C¹ curve over `[a, b]`, one-sided at the ends, is the restriction of a C¹ curve of the line. -/
theorem exists_contDiff_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {c : ℝ → F} {a b : ℝ} (hab : a < b) (hc : ContDiffOn ℝ 1 c (Icc a b)) :
    ∃ d : ℝ → F, ContDiff ℝ 1 d ∧ EqOn d c (Icc a b) := by
  have hu : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hc' := hc.continuousOn_derivWithin hu le_rfl
  let h : ℝ → F := fun t ↦ derivWithin c (Icc a b) (projIcc a b hab.le t)
  have hh : Continuous h := hc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc a b hab.le t).2
  let d : ℝ → F := fun t ↦ c a + ∫ s in a..t, h s
  have hd : ∀ t, HasDerivAt d (h t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_add _
  refine ⟨d, contDiff_one_iff_deriv.2 ⟨fun t ↦ (hd t).differentiableAt, ?_⟩, ?_⟩
  · rwa [show deriv d = h from funext fun t ↦ (hd t).deriv]
  · refine eq_of_has_deriv_right_eq (f' := h) (fun t _ ↦ (hd t).hasDerivWithinAt) (fun t ht ↦ ?_)
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) hc.continuousOn (by simp [d])
    have h1 := ((hc t (Ico_subset_Icc_self ht)).differentiableWithinAt one_ne_zero).hasDerivWithinAt
    have h2 : h t = derivWithin c (Icc a b) t := by simp only [h, projIcc_of_mem _ (Ico_subset_Icc_self ht)]
    rw [h2]
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The one-sided velocity over `[0, 1]` is the two-sided velocity of any curve equal to it on a smaller interval. -/
theorem vel_eq_velocity {γ δ : ℝ → M} {a b t : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc 0 1) (ht : t ∈ Icc a b)
    (he : EqOn δ γ (Icc a b)) (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
    (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ t) :
    Causal.vel E δ t = ⟨γ t, velocity (E := E) γ t⟩ := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a b) t := ((uniqueDiffOn_Icc hab) t ht).uniqueMDiffWithinAt
  have h1 : (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ (Icc a b) t : ℝ →L[ℝ] E) = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t :=
    mfderivWithin_congr he (he ht)
  have h2 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ (Icc a b) t = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ t := mfderivWithin_eq_mfderiv hu hδ
  have h3 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc a b) t = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t :=
    mfderivWithin_subset hs hu hγ
  refine tangentBundle_mk_eq (he ht) ?_
  have h4 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) δ t : ℝ →L[ℝ] E) = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t :=
    h2.symm.trans (h1.trans h3)
  exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h4

/-- A C¹ curve over `[0, 1]`, one-sided at the ends, is locally Lipschitz. -/
theorem lipAt_of_contMDiffOn {γ : ℝ → M} (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Causal.LipAt E γ (Icc 0 1) t := by
  refine ⟨(h t ht).continuousWithinAt, ?_⟩
  have h1 : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun σ ↦ chartAt E (γ t) (γ σ)) (Icc 0 1) t :=
    (Causal.contMDiffAt_chart (mem_chart_source E (γ t))).comp_contMDiffWithinAt t (h t ht)
  obtain ⟨K, N, hN, hK⟩ := (contMDiffWithinAt_iff_contDiffWithinAt.1 h1).exists_lipschitzOnWith (convex_Icc 0 1)
  exact ⟨K, N, hN, hK⟩

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-! ### The cones -/

variable {τ} in
theorem IsFutureCausal.add {x : M} {v w : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureCausal v) (hw : τ.IsFutureCausal w) :
    τ.IsFutureCausal (v + w) := by
  -- `v + w + ε T` is timelike for every `ε > 0`
  have key : ∀ ε : ℝ, 0 < ε → g.val x (v + w + ε • τ.field x) (v + w + ε • τ.field x) < 0 := fun ε hε ↦ by
    have h := hv.add_isFutureTimelike (hw.add_isFutureTimelike ((τ.isFutureTimelike_field x).smul hε))
    rw [← add_assoc] at h
    exact h.1
  have h0 : g.val x (τ.field x) (v + w) < 0 := by rw [map_add]; exact add_neg hv.2 hw.2
  refine ⟨⟨fun h ↦ by rw [h, map_zero] at h0; exact lt_irrefl _ h0, ?_⟩, h0⟩
  have hc : Continuous fun ε : ℝ ↦ g.val x (v + w + ε • τ.field x) (v + w + ε • τ.field x) := by
    have : ∀ ε : ℝ, g.val x (v + w + ε • τ.field x) (v + w + ε • τ.field x) =
        g.val x (v + w) (v + w) + 2 * ε * g.val x (τ.field x) (v + w) + ε * ε * g.val x (τ.field x) (τ.field x) := fun ε ↦ by
      have h1 := g.symm x (v + w) (τ.field x)
      generalize v + w = z at h1 ⊢
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h1]
      ring
    simp only [this]
    fun_prop
  have h1 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [zero_smul, add_zero] at h1
  exact le_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with ε hε using (key ε hε).le)

/-- **The cone pair of a time-oriented Lorentzian metric**: the future timelike vectors inside the future causal ones. -/
def conePair : Causal.ConePair E M where
  timelike :=
    { carrier := {p | τ.IsFutureTimelike p.2}
      isCone := fun x ↦ ⟨fun _ _ hk hv ↦ IsFutureTimelike.smul hv hk,
        fun _ _ hv hw ↦ hv.isFutureCausal.add_isFutureTimelike hw⟩
      isOpen := τ.isOpen_isFutureTimelike }
  causal :=
    { carrier := {p | τ.IsFutureCausal p.2}
      isCone := fun x ↦ ⟨fun _ _ hk hv ↦ IsFutureCausal.smul hv hk, fun _ _ hv hw ↦ hv.add hw⟩
      full_or_regular := fun x ↦ Or.inr ⟨-(g.val x (τ.field x)), fun v hv ↦ by
        change 0 < -(g.val x (τ.field x) v); exact neg_pos.2 hv.2⟩
      isClosed := by
        have : {p : TangentBundle 𝓘(ℝ, E) M | τ.IsFutureCausal p.2} ∪ Causal.zeroVec E M =
            {p | g.val p.1 p.2 p.2 ≤ 0} ∩ {p | g.val p.1 (τ.field p.1) p.2 ≤ 0} := by
          ext p; exact or_comm.trans (Lorentz.Metric.zero_or_isFutureCausal_iff (τ := τ) p.2)
        rw [this]
        exact (isClosed_le g.continuous_val_self continuous_const).inter (isClosed_le τ.continuous_val_field continuous_const) }
  subset := fun _ hp ↦ IsFutureTimelike.isFutureCausal hp

theorem mem_conePair_timelike {p : TangentBundle 𝓘(ℝ, E) M} : p ∈ τ.conePair.timelike.carrier ↔ τ.IsFutureTimelike p.2 := Iff.rfl

theorem mem_conePair_causal {p : TangentBundle 𝓘(ℝ, E) M} : p ∈ τ.conePair.causal.carrier ↔ τ.IsFutureCausal p.2 := Iff.rfl

theorem mem_conePair_withZero {p : TangentBundle 𝓘(ℝ, E) M} :
    p ∈ τ.conePair.causal.withZero ↔ τ.IsFutureCausal p.2 ∨ p.2 = 0 := Iff.rfl

/-- **No full cone.** -/
theorem conePair_isRegularCone (x : M) : Causal.IsRegularCone (Causal.coneAt τ.conePair.causal.carrier x) :=
  ⟨-(g.val x (τ.field x)), fun v hv ↦ by change 0 < -(g.val x (τ.field x) v); exact neg_pos.2 hv.2⟩

/-- **No empty open cone.** -/
theorem conePair_nonempty (x : M) : (Causal.coneAt τ.conePair.timelike.carrier x).Nonempty :=
  ⟨τ.field x, τ.isFutureTimelike_field x⟩

theorem conePair_ne_univ (x : M) : Causal.coneAt τ.conePair.causal.carrier x ≠ univ := fun h ↦
  (τ.conePair_isRegularCone x).zero_notMem (h ▸ mem_univ _)

/-- **The cone field causality of the metric**: `≤` by one locally Lipschitz curve with future causal or zero velocity almost
everywhere, `≪` by chains of C¹ timelike arcs. -/
abbrev coneCausality : Causal.Causality M := τ.conePair.causality

/-! ### Comparison with the causality of the package -/

variable {τ} {U : Opens M} {x y : M}

/-- A C¹ causal arc is a causal curve of the cones. -/
theorem CausalStep.coneLe (h : τ.CausalStep U x y) : τ.coneCausality.le U x y := by
  obtain ⟨γ, h⟩ := h
  refine ⟨γ, 0, 1, ⟨zero_le_one, h.mem, fun t ht ↦ lipAt_of_contMDiffOn h.contMDiffOn ht,
    Eventually.of_forall fun t ht ↦ ?_⟩, h.source, h.target⟩
  have ht' := Ioo_subset_Icc_self ht
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t :=
    ((h.contMDiffOn t ht').contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  refine ⟨h1, Or.inl ?_⟩
  rw [vel_eq_velocity one_pos Subset.rfl ht' (fun _ _ ↦ rfl) h1.mdifferentiableWithinAt h1]
  exact h.velocity t ht'

variable (τ) in
/-- **The `≤` of piecewise C¹ curves is contained in the `≤` of locally Lipschitz curves.** -/
theorem leNested_coneCausality : Causal.Causality.LeNested τ.causality τ.coneCausality := by
  rintro U x y (⟨rfl, h⟩ | h)
  · exact τ.coneCausality.le_refl h
  · induction h with
    | single h => exact h.coneLe
    | tail _ h ih => exact τ.coneCausality.le_trans ih h.coneLe

/-- A timelike arc of the cones is a C¹ timelike arc of the package. -/
theorem timelikeStep_of_timeStep (h : Causal.TimeStep τ.conePair.timelike.carrier (U : Set M) x y) : τ.TimelikeStep U x y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  have hk : 0 < b - a := sub_pos.2 hγ.lt
  have h1 : Causal.IsTimeArc τ.conePair.timelike.carrier (U : Set M) (γ ∘ fun t ↦ (b - a) * t + a) 0 1 :=
    hγ.comp_affine one_pos (fun t ht ↦ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩) fun p hp ↦ IsFutureTimelike.smul hp hk
  refine ⟨_, fun t ht ↦ (h1.contMDiffAt t ht).contMDiffWithinAt, h1.mem, fun t ht ↦ ?_, by simp, by simp⟩
  have h2 := (h1.contMDiffAt t ht).mdifferentiableAt one_ne_zero
  have h3 := h1.vel_mem t ht
  rw [vel_eq_velocity one_pos Subset.rfl ht (fun _ _ ↦ rfl) h2.mdifferentiableWithinAt h2] at h3
  exact h3

/-- A C¹ timelike arc, with one-sided derivatives at the ends, is a chronal curve of the cones. -/
theorem IsArc.curveOn_cone [CompleteSpace E] {γ : ℝ → M} (h : IsArc (fun v ↦ τ.IsFutureTimelike v) U γ x y) :
    τ.coneCausality.ChronalCurveOn U γ 0 1 where
  mem := h.mem
  rel t ht N hNU htN := by
    set e := chartAt E (γ t) with he
    have h1 : γ ⁻¹' ((N : Set M) ∩ e.source) ∈ 𝓝[Icc 0 1] t := (h.contMDiffOn t ht).continuousWithinAt
      (inter_mem (N.isOpen.mem_nhds htN) (e.open_source.mem_nhds (mem_chart_source E _)))
    obtain ⟨δ, hδ, hsub⟩ := _root_.Metric.mem_nhdsWithin_iff.1 h1
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    have hI : Icc s s' ⊆ Icc 0 1 := Icc_subset_Icc hs.1 hs'.2
    have hm : ∀ q ∈ Icc s s', γ q ∈ (N : Set M) ∧ γ q ∈ e.source := fun q hq ↦ hsub ⟨by
      rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩, hI hq⟩
    have hc : ContDiffOn ℝ 1 (fun q ↦ e (γ q)) (Icc s s') := fun q hq ↦ contMDiffWithinAt_iff_contDiffWithinAt.1
      ((Causal.contMDiffAt_chart (hm q hq).2).comp_contMDiffWithinAt q ((h.contMDiffOn q (hI hq)).mono hI))
    obtain ⟨d, hd, hdc⟩ := exists_contDiff_extension h2 hc
    have hdt : ∀ q ∈ Icc s s', d q ∈ e.target := fun q hq ↦ by rw [hdc hq]; exact e.map_source (hm q hq).2
    have heq : EqOn (fun q ↦ e.symm (d q)) γ (Icc s s') := fun q hq ↦ by
      change e.symm (d q) = γ q
      rw [hdc hq]; exact e.left_inv (hm q hq).2
    have hC : ∀ q ∈ Icc s s', ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun q ↦ e.symm (d q)) q := fun q hq ↦
      (Causal.contMDiffAt_chart_symm (hdt q hq)).comp q (contMDiffAt_iff_contDiffAt.2 hd.contDiffAt)
    refine .single ⟨fun q ↦ e.symm (d q), s, s', ⟨h2, fun q hq ↦ ?_, hC, fun q hq ↦ ?_⟩, heq ⟨le_rfl, h2.le⟩, heq ⟨h2.le, le_rfl⟩⟩
    · rw [show e.symm (d q) = γ q from heq hq]; exact (hm q hq).1
    · rw [vel_eq_velocity h2 hI hq heq ((h.contMDiffOn q (hI hq)).mdifferentiableWithinAt one_ne_zero)
        ((hC q hq).mdifferentiableAt one_ne_zero)]
      exact h.velocity q (hI hq)

/-- **The `≪` of the cones is the `≪` of the package**, on every open set. -/
theorem coneCausality_lt_iff [CompleteSpace E] : τ.coneCausality.lt U x y ↔ τ.causality.lt U x y := by
  constructor
  · exact fun h ↦ TransGen.mono (fun _ _ ↦ timelikeStep_of_timeStep) h
  · intro h
    have hs : ∀ {x y}, τ.TimelikeStep U x y → τ.coneCausality.lt U x y := by
      rintro x y ⟨γ, h⟩
      have := h.curveOn_cone.lt_of_lt le_rfl one_pos le_rfl
      rwa [h.source, h.target] at this
    change TransGen (τ.TimelikeStep U) x y at h
    induction h with
    | single h => exact hs h
    | tail _ h ih => exact τ.coneCausality.lt_trans ih (hs h)

theorem le_coneCausality (h : τ.causality.le U x y) : τ.coneCausality.le U x y := τ.leNested_coneCausality h

/-- The two causalities are equal as soon as `≤` of the cones is contained in that of the package on a basis of open sets. -/
theorem causality_eq_of_basis [CompleteSpace E]
    (H : ∀ x : M, ∀ N ∈ 𝓝 x, ∃ O : Opens M, x ∈ O ∧ (O : Set M) ⊆ N ∧ ∀ a b, τ.coneCausality.le O a b → τ.causality.le O a b) :
    τ.causality = τ.coneCausality := by
  refine Causal.Causality.eq_of_agree_on_basis {O | ∀ a b, τ.coneCausality.le O a b → τ.causality.le O a b} (fun V x hx ↦ ?_)
    τ.causality.absolutelyMinimalOn τ.coneCausality.absolutelyMinimalOn
    fun O hO a b ↦ ⟨⟨le_coneCausality, hO a b⟩, coneCausality_lt_iff.symm⟩
  obtain ⟨O, h1, h2, h3⟩ := H x V (V.isOpen.mem_nhds hx)
  exact ⟨O, h3, h2, h1⟩

/-! ### Local closedness -/

variable (τ)

/-- **`≤` by locally Lipschitz curves is locally closed, for every continuous metric**, on arbitrarily small open sets. -/
theorem coneCausality_exists_closed [FiniteDimensional ℝ E] (x : M) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ V : Opens M, x ∈ V ∧ (V : Set M) ⊆ N ∧ ∀ a ∈ V, ∀ b ∈ V,
      (a, b) ∈ closure {p : M × M | τ.coneCausality.le V p.1 p.2} → τ.coneCausality.le V a b := by
  obtain ⟨U, V, h1, h2, h3, h4, -⟩ := τ.conePair.exists_opens_closure_le (τ.conePair_isRegularCone x) hN
  exact ⟨U, h1, (show (U : Set M) ⊆ V from h2).trans h3, fun a ha b hb hab ↦ h4 ⟨hab, ha, hb⟩⟩

/-! ### Restriction to an open subset -/

/-- The cones of the restriction are the restricted cones. -/
theorem restrict_conePair (W : Opens M) : (τ.restrict W).conePair = τ.conePair.onOpen W := by
  have h : ∀ p : TangentBundle 𝓘(ℝ, E) W, ((tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → M) p).2 : E) = p.2 := fun p ↦
    mfderiv_opens_val (E' := E) W p.1 (p.2 : E)
  refine Causal.ConePair.ext (Causal.OpenConeField.ext ?_) (Causal.ClosedConeField.ext ?_)
  · ext p
    change τ.IsFutureTimelike (x := p.1.1) p.2 ↔ τ.IsFutureTimelike (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → M) p).2
    exact iff_of_eq (congrArg (fun v : E ↦ τ.IsFutureTimelike (x := p.1.1) v) (h p).symm)
  · ext p
    change τ.IsFutureCausal (x := p.1.1) p.2 ↔ τ.IsFutureCausal (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → M) p).2
    exact iff_of_eq (congrArg (fun v : E ↦ τ.IsFutureCausal (x := p.1.1) v) (h p).symm)

/-- **The cone causality of the open submanifold `W`** is the restriction. -/
theorem restrict_coneCausality (W : Opens M) : (τ.restrict W).coneCausality = (τ.coneCausality.restrict W).toSubtype := by
  unfold coneCausality
  rw [restrict_conePair]
  exact τ.conePair.onOpen_causality W

variable {τ}

/-! ### Two metrics -/

/-- **Nested cones give a nested `≤` of the locally Lipschitz curves**: if at the points of `W` every future causal vector of `τ` is one of
`σ`, then `≤_U` of `τ` is contained in that of `σ` for `U ⊆ W`. For the piecewise C¹ curves this is
`TimeOrientation.precausality_le_of_cones`. -/
theorem coneCausality_le_of_cones {k : Metric E M} {σ : TimeOrientation k} {W : Opens M}
    (hW : ∀ x ∈ W, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v → σ.IsFutureCausal v) (hU : U ≤ W)
    (h : τ.coneCausality.le U x y) : σ.coneCausality.le U x y := by
  obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
  exact ⟨γ, a, b, ⟨hγ.le, hγ.mem, hγ.lip, hγ.vel_mem.mono fun t h ht ↦ ⟨(h ht).1,
    (h ht).2.imp_left fun hv ↦ hW _ (hU (hγ.mem t (Ioo_subset_Icc_self ht))) _ hv⟩⟩, h1, h2⟩

/-- **Inclusion of the causal cones of two metrics nests `≤` and `≪`**, on every open set. -/
theorem coneCausality_nested [CompleteSpace E] {k : Metric E M} {σ : TimeOrientation k}
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → σ.IsFutureCausal v) :
    Causal.Causality.LeNested τ.coneCausality σ.coneCausality ∧ Causal.Causality.LtNested τ.coneCausality σ.coneCausality :=
  ⟨fun _ _ _ hxy ↦ coneCausality_le_of_cones (W := ⊤) (fun x _ ↦ h x) le_top hxy,
    fun _ _ _ hxy ↦ coneCausality_lt_iff.2 (precausality_lt_of_cones (W := ⊤) (fun x _ ↦ h x) le_top (coneCausality_lt_iff.1 hxy))⟩

end TimeOrientation

end Lorentz
