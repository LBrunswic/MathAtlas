import Causal.Remarks.SingularCone.Flat
import Causal.CausalIsoInvariance

/-!
# The causal curves of the hull are those of ETT, at the singular line too

Target `T-loc-singular-cone-hull`, part (2). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

* **`modelField_le_iff`**: for every model `o` of `E_{≥0}` and every open `U`, `x ≤_U y` in the model if and only if a locally Lipschitz curve of `U`, with
  velocity in the closed hull or zero almost everywhere, goes from `x` to `y`.

On the singular line the hull contains vectors which are causal in some directions only: on `E₀`, `(1, w)` with `|w| = 2`, though no point off the line is before a point of the
line. This does not change the order.

## The argument

A curve of the hull that avoids the line is a causal curve of the model (`curveOn_of_ne`, from `modelLocal`). Otherwise take its first and last points on the line. Before
the first and after the last it is a limit of arcs that avoid the line, and `J^±` of a point is closed in the model. Between the two only the ends count: both are on the line,
and the time does not decrease along the curve. So no property of the velocity on the line is needed but `dt ≥ 0`, and the curve may meet the line infinitely often.

This gives `γ s ≤ γ t` in the whole model for all `s ≤ t` (`le_top_of_isLipCurve`); the piece of the line used for the comparison may leave `U`. That the relation
holds in `U` comes from the curve itself, which stays in `U`: the model is strongly causal, so near each parameter the points of `γ`, related in the whole model, are
related in any given small open set, and `γ` is a causal curve of `U` (`Causality.causalCurveOn_of_le_top`). `U` need not be convex. Conversely a causal curve of the model which meets the line is
replaced, near it, by a segment to its first point there, a piece of the line, and a segment from its last point there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Causal

namespace SingularCone

open SingularSmooth MassAModelsInstance

variable {o : Option {κ : ℝ // 0 < κ}}

/-! ### Facts on the models -/

theorem isCausalIso_modelCausality (o : Option {κ : ℝ // 0 < κ}) :
    IsCausalIso (massAModelCausality o) (modelCausality o) (modelCoord o) := isCausalIso_transport _ _

theorem modelCausality_causallyArcConnected (o : Option {κ : ℝ // 0 < κ}) : (modelCausality o).CausallyArcConnected :=
  (isCausalIso_modelCausality o).causallyArcConnected_iff.1 (massAModel_facts o).1

theorem modelCausality_stronglyCausal (o : Option {κ : ℝ // 0 < κ}) : (modelCausality o).StronglyCausal := by
  refine (isCausalIso_modelCausality o).leTopIso.stronglyCausal ?_
  rcases o with _ | κ
  · exact E0.stronglyCausal
  · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    exact staticCausality.stronglyCausal

theorem modelCausality_le_top {x y : V} : (modelCausality o).le ⊤ x y ↔
    (massAModelCausality o).le ⊤ ((modelCoord o).symm x) ((modelCoord o).symm y) := by
  change (massAModelCausality o).le ((modelCoord o).symm.opensCongr ⊤) _ _ ↔ _
  rw [opensCongr_top]

theorem modelCausality_lt_top {x y : V} : (modelCausality o).lt ⊤ x y ↔
    (massAModelCausality o).lt ⊤ ((modelCoord o).symm x) ((modelCoord o).symm y) := by
  change (massAModelCausality o).lt ((modelCoord o).symm.opensCongr ⊤) _ _ ↔ _
  rw [opensCongr_top]

/-- On the singular line `≤` follows the time. -/
theorem le_axis {x y : V} (hx : x.2 = 0) (hy : y.2 = 0) (h : x.1 ≤ y.1) : (modelCausality o).le ⊤ x y := by
  rw [modelCausality_le_top]
  have := model_axis_le o ⊤ h fun _ _ ↦ trivial
  rwa [show ((x.1, 0) : V) = x from Prod.ext rfl hx.symm, show ((y.1, 0) : V) = y from Prod.ext rfl hy.symm] at this

/-- `J⁺` and `J⁻` of a point of a model are closed. -/
theorem isClosed_J (x : V) : IsClosed {y | (modelCausality o).le ⊤ x y} ∧ IsClosed {y | (modelCausality o).le ⊤ y x} := by
  have h : ∀ a : MassAModel o, IsClosed {b | (massAModelCausality o).le ⊤ a b} ∧
      IsClosed {b | (massAModelCausality o).le ⊤ b a} := by
    intro a
    rcases o with _ | κ
    · constructor
      · have h1 := E0.isClosed_Jplus a
        rwa [show E0.causality.Jplus ⊤ {a} = {b | E0.causality.le ⊤ a b} from
          ext fun _ ↦ Precausality.mem_Jplus_singleton] at h1
      · have h1 := E0.isClosed_Jminus a
        rwa [show E0.causality.Jminus ⊤ {a} = {b | E0.causality.le ⊤ b a} from
          ext fun _ ↦ Precausality.mem_Jminus_singleton] at h1
    · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
      constructor
      · have h1 := staticCausality.isClosed_Jplus_top (X := Cone κ.1) a
        rwa [show (staticCausality (Cone κ.1)).Jplus ⊤ {a} = {b | (staticCausality (Cone κ.1)).le ⊤ a b} from
          ext fun _ ↦ Precausality.mem_Jplus_singleton] at h1
      · have h1 := staticCausality.isClosed_Jminus_top (X := Cone κ.1) a
        rwa [show (staticCausality (Cone κ.1)).Jminus ⊤ {a} = {b | (staticCausality (Cone κ.1)).le ⊤ b a} from
          ext fun _ ↦ Precausality.mem_Jminus_singleton] at h1
  simp only [modelCausality_le_top]
  exact ⟨(h _).1.preimage (modelCoord o).symm.continuous, (h _).2.preimage (modelCoord o).symm.continuous⟩

/-- On `E_κ`: `≤` and `≪` to and from a point of the line. -/
theorem massive_line {κ : {κ : ℝ // 0 < κ}} {x y : V} (h : x.2 = 0 ∨ y.2 = 0) :
    ((modelCausality (some κ)).le ⊤ x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1) ∧
      ((modelCausality (some κ)).lt ⊤ x y ↔ ‖y.2 - x.2‖ < y.1 - x.1) := by
  haveI : Fact (0 < κ.1) := ⟨κ.2⟩
  have hd : dist ((coneHomeo κ.1).symm x.2) ((coneHomeo κ.1).symm y.2) = ‖y.2 - x.2‖ := by
    have h0 : (coneHomeo κ.1).symm 0 = Cone.apex := by
      rw [Homeomorph.symm_apply_eq, coneHomeo_apply, coneCoord_eq_zero.2 rfl]
    have hr : ∀ z : ℂ, Cone.rad ((coneHomeo κ.1).symm z) = ‖z‖ := fun z ↦ by
      rw [← norm_coneCoord, ← coneHomeo_apply, Homeomorph.apply_symm_apply]
    rcases h with h | h
    · rw [h, h0, sub_zero, ← hr]; rfl
    · rw [h, h0, zero_sub, norm_neg, ← hr]; exact dist_comm _ _
  rw [modelCausality_le_top, modelCausality_lt_top, ← hd]
  exact ⟨massive_le_top_iff, massive_lt_top_iff⟩

/-! ### Vectors along the radius -/

theorem stretch_ofReal (l r : ℝ) : stretch l (r : ℂ) = r := by
  apply Complex.ext <;> simp only [stretch, ofReal_re, ofReal_im, mul_zero]

/-- On `E_κ` a radial vector of slope at most `1` is in the hull. -/
theorem radial_mem_massive {κ : {κ : ℝ // 0 < κ}} {v : V} (hv0 : v ≠ 0) (hv : ‖v.2‖ ≤ v.1) (s : ℝ) :
    v ∈ modelCone (some κ) (s • v.2) := by
  have h1 : 0 ≤ v.1 := (norm_nonneg _).trans hv
  refine ⟨hv0, hv.trans (le_mul_of_one_le_left h1 (le_max_left _ _)), ?_⟩
  have h2 : ‖coneForm (some κ) (s • v.2) v‖ = ‖v.2‖ * ‖s • v.2‖ := by
    have h3 : v.2 * conj (s • v.2) = ((s * ‖v.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [real_smul, map_mul, conj_ofReal]
      calc v.2 * ((s : ℂ) * conj v.2) = s * (v.2 * conj v.2) := by ring
        _ = _ := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
    have h4 : coneForm (some κ) (s • v.2) v = ((s * ‖v.2‖ ^ 2 : ℝ) : ℂ) := by
      change stretch _ (v.2 * conj (s • v.2)) = _
      rw [h3, stretch_ofReal]
    rw [h4, norm_real, norm_mul, norm_pow, norm_norm, norm_smul]; ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)

/-- On `E₀` a vector which points away from the line, of slope at most `2`, is in the hull. -/
theorem radial_mem_e0 {v : V} (hv0 : v ≠ 0) (hv : ‖v.2‖ ≤ 2 * v.1) {s : ℝ} (hs : 0 ≤ s) : v ∈ modelCone none (s • v.2) := by
  refine ⟨hv0, hv, ?_⟩
  have h1 : coneForm none (s • v.2) v = (s * (‖v.2‖ - v.1)) • v.2 := by
    simp only [coneForm, norm_smul, Real.norm_of_nonneg hs]
    rw [smul_smul, ← sub_smul]; ring_nf
  rw [h1, norm_smul, norm_smul, norm_mul, Real.norm_of_nonneg hs, Real.norm_eq_abs]
  have h2 : |‖v.2‖ - v.1| ≤ v.1 := abs_le.2 ⟨by linarith [norm_nonneg v.2], by linarith⟩
  nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hs (norm_nonneg v.2))]

/-- **The segment to or from a point of the line is causal**, when its ends are causally related. -/
theorem segment_mem {x y : V} (h : x.2 = 0 ∨ y.2 = 0) (hxy : (modelCausality o).le ⊤ x y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (y - x) ∈ modelCone o (x + s • (y - x)).2 ∪ {0} := by
  by_cases h0 : y - x = 0
  · exact Or.inr h0
  refine Or.inl ?_
  rcases o with _ | κ
  · rw [modelCausality_le_top] at hxy
    have hle : E0.Le (x : E0) (y : E0) := E0.le_top_iff.1 hxy
    have hx : x.2 = 0 := by
      rcases h with h | h
      · exact h
      · exact ((E0.le_axis_iff' (p := y) h).1 hle).1
    have h1 : ‖(y - x).2‖ ≤ 2 * (y - x).1 := by
      have h2 : x.1 ≤ E0.fcoord y := (E0.le_axis_iff (p := x) hx).1 hle
      have h3 : E0.fcoord y = y.1 - ‖y.2‖ / 2 := rfl
      rw [h3] at h2
      rw [Prod.snd_sub, Prod.fst_sub, hx, sub_zero]
      linarith
    have h2 : (x + s • (y - x)).2 = s • (y - x).2 := by simp [hx]
    rw [h2]
    exact radial_mem_e0 h0 h1 hs.1
  · have h1 : ‖(y - x).2‖ ≤ (y - x).1 := (massive_line h).1.1 hxy
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (x + s • (y - x)).2 = r • (y - x).2 := by
      rcases h with h | h
      · exact ⟨s, by simp [h]⟩
      · refine ⟨s - 1, ?_⟩
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, h, zero_sub, smul_neg, sub_smul, one_smul]
        abel
    rw [hr]
    exact radial_mem_massive h0 h1 r

/-! ### The relations of the curves -/

/-- The pair without timelike vector: only its `≤` is used here. -/
def closedPair (o : Option {κ : ℝ // 0 < κ}) : ConePair V V := .ofClosed (modelField o)

theorem isRelFamily_coneLe (o : Option {κ : ℝ // 0 < κ}) :
    IsRelFamily fun (U : Opens V) x y ↦ ConeLe (modelField o).withZero (U : Set V) x y :=
  (closedPair o).precausality.isRelFamily_le

/-- A constant vector field along a segment. -/
theorem isLipCurve_segment {S : Set (TangentBundle 𝓘(ℝ, V) V)} {B : Set V} (hB : Convex ℝ B) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, (⟨x + s • (y - x), y - x⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S) : ConeLe S B x y := by
  refine ⟨fun s ↦ x + s • (y - x), 0, 1, ?_, by simp, by simp⟩
  refine IsTimeArc.isLipCurve ⟨zero_lt_one, fun s hs ↦ hB.add_smul_sub_mem hx hy hs,
    fun _ _ ↦ contMDiffAt_iff_contDiffAt.2 (by fun_prop), fun s hs ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  rw [vel_eq_of_hasDerivAt h1]
  exact hS s hs

/-- **A curve for the cones which avoids the line is a causal curve of the model.** -/
theorem curveOn_of_ne {r : Opens V → V → V → Prop} {U : Opens V} {γ : ℝ → V} {a b : ℝ} (hγ : CurveOn r U γ a b)
    {r' : Opens V → V → V → Prop} (hr' : IsRelFamily r') (hne : ∀ t ∈ Icc a b, (γ t).2 ≠ 0)
    (hloc : ∀ p : V, p.2 ≠ 0 → ∃ W : Opens V, p ∈ W ∧ ∀ O ≤ W, ∀ x y, r O x y → r' O x y) : CurveOn r' U γ a b := by
  refine ⟨hγ.mem, fun t ht N hN htN ↦ ?_⟩
  obtain ⟨W, hW, hWr⟩ := hloc (γ t) (hne t ht)
  obtain ⟨l, u, hl, hu, hrel⟩ := hγ.rel t ht (N ⊓ W) (inf_le_left.trans hN) ⟨htN, hW⟩
  exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦
    hr'.mono inf_le_left (hWr _ inf_le_right _ _ (hrel s hs s' hs' h1 h2 h3))⟩

/-- The first and the last parameter at which a curve is on the line. -/
theorem exists_first_last {γ : ℝ → V} {a b : ℝ} (hγ : ContinuousOn γ (Icc a b)) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (h0 : (γ t₀).2 = 0) :
    ∃ c₁ ∈ Icc a b, ∃ c₂ ∈ Icc a b, c₁ ≤ c₂ ∧ (γ c₁).2 = 0 ∧ (γ c₂).2 = 0 ∧ (∀ t ∈ Ico a c₁, (γ t).2 ≠ 0) ∧
      ∀ t ∈ Ioc c₂ b, (γ t).2 ≠ 0 := by
  have hcl : IsClosed (Icc a b ∩ (fun t ↦ (γ t).2) ⁻¹' {0}) :=
    (continuous_snd.comp_continuousOn hγ).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcomp : IsCompact (Icc a b ∩ (fun t ↦ (γ t).2) ⁻¹' {0}) := isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  obtain ⟨c₁, h1, h1'⟩ := hcomp.exists_isLeast ⟨t₀, ht₀, h0⟩
  obtain ⟨c₂, h2, h2'⟩ := hcomp.exists_isGreatest ⟨t₀, ht₀, h0⟩
  exact ⟨c₁, h1.1, c₂, h2.1, h1' h2, h1.2, h2.2, fun t ht h ↦ absurd (h1' ⟨⟨ht.1, ht.2.le.trans h1.1.2⟩, h⟩) (not_le.2 ht.2),
    fun t ht h ↦ absurd (h2' ⟨⟨h2.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)⟩

/-- The time does not decrease along a curve of the hull. -/
theorem time_le {γ : ℝ → V} {a b : ℝ} {U : Set V} (h : IsLipCurve (modelField o).withZero U γ a b) : (γ a).1 ≤ (γ b).1 := by
  have h1 := sub_mem_of_isLipCurve (K := slopeClosed ℂ (slopeOf o)) (slopeClosed_isCone (slopeOf_pos o))
    (Or.inr (slopeClosed_isRegular (slopeOf_pos o))) (isClosed_slopeClosed _) (fun p hp ↦ ?_) h
  · rw [slopeClosed_union_zero] at h1
    have := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h1) (slopeOf_pos o)
    simpa using this
  · rcases hp with hp | hp
    · exact Or.inl ⟨hp.1, hp.2.1⟩
    · exact Or.inr hp

/-- **A causal curve of the hull joins causally related points of the model.** -/
theorem le_top_of_isLipCurve {γ : ℝ → V} {a b : ℝ} {U : Set V} (h : IsLipCurve (modelField o).withZero U γ a b) :
    (modelCausality o).le ⊤ (γ a) (γ b) := by
  have h' : IsLipCurve (modelField o).withZero ((⊤ : Opens V) : Set V) γ a b := h.mono Subset.rfl fun _ _ ↦ trivial
  have hcv : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → IsLipCurve (modelField o).withZero ((⊤ : Opens V) : Set V) γ s t :=
    fun h1 h2 h3 ↦ h'.subarc h1 h2 h3 fun _ _ ↦ trivial
  -- arcs off the line
  have hoff : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b → (∀ q ∈ Icc s t, (γ q).2 ≠ 0) → (modelCausality o).le ⊤ (γ s) (γ t) := by
    intro s t h1 h2 h3 hne
    rcases h2.eq_or_lt with rfl | h2'
    · exact (modelCausality o).le_refl trivial
    have h4 : CurveOn (closedPair o).precausality.le ⊤ γ s t := (hcv h1 h2 h3).curveOn
    refine (curveOn_of_ne h4 (modelCausality o).isRelFamily_le hne fun p hp ↦ ?_).rel_of_lt
      (modelCausality o).isRelFamily_le le_rfl h2' le_rfl
    obtain ⟨W, hW, -, hWr⟩ := modelLocal (o := o) hp
    exact ⟨W, hW, fun O hO x y hxy ↦ (hWr O hO x y).1.1 hxy⟩
  by_cases hex : ∃ t ∈ Icc a b, (γ t).2 = 0
  · obtain ⟨t₀, ht₀, h0⟩ := hex
    obtain ⟨c₁, hc₁, c₂, hc₂, h12, e1, e2, n1, n2⟩ := exists_first_last h.continuousOn ht₀ h0
    have p1 : (modelCausality o).le ⊤ (γ a) (γ c₁) := by
      rcases hc₁.1.eq_or_lt with h1 | h1
      · rw [h1]; exact (modelCausality o).le_refl trivial
      · have hlim : Tendsto γ (𝓝[Ico a c₁] c₁) (𝓝 (γ c₁)) :=
          (h.continuousOn c₁ hc₁).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hc₁.2⟩
        haveI : (𝓝[Ico a c₁] c₁).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT h1]; infer_instance
        refine (isClosed_J (γ a)).1.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        exact hoff le_rfl ht.1 (ht.2.le.trans hc₁.2) fun q hq ↦ n1 q ⟨hq.1, hq.2.trans_lt ht.2⟩
    have p2 : (modelCausality o).le ⊤ (γ c₁) (γ c₂) := le_axis e1 e2 (time_le (hcv hc₁.1 h12 hc₂.2))
    have p3 : (modelCausality o).le ⊤ (γ c₂) (γ b) := by
      rcases hc₂.2.eq_or_lt with h1 | h1
      · rw [h1]; exact (modelCausality o).le_refl trivial
      · have hlim : Tendsto γ (𝓝[Ioc c₂ b] c₂) (𝓝 (γ c₂)) :=
          (h.continuousOn c₂ hc₂).mono fun t ht ↦ ⟨hc₂.1.trans ht.1.le, ht.2⟩
        haveI : (𝓝[Ioc c₂ b] c₂).NeBot := by
          rw [nhdsWithin_Ioc_eq_nhdsGT h1]; infer_instance
        refine (isClosed_J (γ b)).2.mem_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
        exact hoff (hc₂.1.trans ht.1.le) ht.2 le_rfl fun q hq ↦ n2 q ⟨ht.1.trans_le hq.1, hq.2⟩
    exact (modelCausality o).le_trans p1 ((modelCausality o).le_trans p2 p3)
  · push Not at hex
    exact hoff le_rfl h.le le_rfl hex

/-- In a strongly causal, causally arc-connected spacetime, a continuous curve whose points are causally related in order is causal in every open set which
contains it. -/
theorem _root_.Causal.Causality.causalCurveOn_of_le_top {M : Type*} [TopologicalSpace M] {C : Causality M} (hSC : C.StronglyCausal)
    (hC : C.CausallyArcConnected) {U : Opens M} {γ : ℝ → M} {a b : ℝ} (hc : ContinuousOn γ (Icc a b)) (hU : ∀ t ∈ Icc a b, γ t ∈ U)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → C.le ⊤ (γ s) (γ t)) : C.CausalCurveOn U γ a b := by
  refine ⟨hU, fun t ht N _ htN ↦ ?_⟩
  obtain ⟨W, hW, hWN, hWc⟩ := hSC (γ t) N (N.isOpen.mem_nhds htN)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hc t ht hW)
  have hin : ∀ s ∈ Icc a b, t - δ < s → s < t + δ → γ s ∈ W := fun s hs h1 h2 ↦
    hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hs⟩
  exact ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦
    Causality.le_of_causallyConvexIn hC hWc hWN (hin s hs h1 (h2.trans h3)) (hin s' hs' (h1.trans h2) h3) (h s hs s' hs' h2)⟩

/-- **`≤` of the curves of the hull is `≤` of the model, on every open set**: the closed hull of the cones of the regular part gives the causal order of ETT,
singular line included. -/
theorem modelField_le_iff {U : Opens V} {x y : V} :
    ConeLe (modelField o).withZero (U : Set V) x y ↔ (modelCausality o).le U x y := by
  constructor
  · rintro ⟨γ, a, b, hγ, rfl, rfl⟩
    exact (Causality.causalCurveOn_of_le_top (modelCausality_stronglyCausal o) (modelCausality_causallyArcConnected o) hγ.continuousOn
      hγ.mem fun s hs t ht hst ↦ le_top_of_isLipCurve (hγ.subarc hs.1 hst.le ht.2 fun q hq ↦
        hγ.mem q ⟨hs.1.trans hq.1, hq.2.trans ht.2⟩)).le_of_le le_rfl hγ.le le_rfl
  · intro h
    obtain ⟨c, hc, rfl, rfl⟩ := ((modelCausality_causallyArcConnected o U le_top x y).1).1 h
    have hR := isRelFamily_coneLe o
    have hcont : ContinuousOn c (Icc 0 1) := hc.continuousOn (modelCausality o).isRelFamily_le
    refine CurveOn.rel_of_lt hR (r := fun (U : Opens V) x y ↦ ConeLe (modelField o).withZero (U : Set V) x y)
      (c := c) (a := 0) (b := 1) ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩ le_rfl zero_lt_one le_rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 N.isOpen _ htN
    let B : Opens V := ⟨Metric.ball (c t) δ, Metric.isOpen_ball⟩
    have hBN : B ≤ N := hball
    have hBc : Convex ℝ (B : Set V) := convex_ball _ _
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht B (hBN.trans hN) (Metric.mem_ball_self hδ)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ hR.mono hBN ?_⟩
    have hsub : Icc s s' ⊆ Icc 0 1 := Icc_subset_Icc hs.1 hs'.2
    have hB : ∀ q ∈ Icc s s', c q ∈ B := by
      intro q hq
      rcases hq.1.eq_or_lt with rfl | h4
      · exact (modelCausality o).le_mem_left (hrel s hs s' hs' h1 h2 h3)
      · exact (modelCausality o).le_mem_right (hrel s hs q (hsub hq) h1 h4 (hq.2.trans_lt h3))
    have hle : ∀ q ∈ Icc s s', ∀ q' ∈ Icc s s', q ≤ q' → (modelCausality o).le ⊤ (c q) (c q') := fun q hq q' hq' h4 ↦
      (modelCausality o).le_mono le_top (hc.le_of_le (hsub hq).1 h4 (hsub hq').2)
    have hseg : ∀ q ∈ Icc s s', ∀ q' ∈ Icc s s', q ≤ q' → ((c q).2 = 0 ∨ (c q').2 = 0) →
        ConeLe (modelField o).withZero (B : Set V) (c q) (c q') := fun q hq q' hq' h4 h5 ↦
      isLipCurve_segment hBc (hB q hq) (hB q' hq') fun r hr ↦ segment_mem h5 (hle q hq q' hq' h4) hr
    by_cases hex : ∃ q ∈ Icc s s', (c q).2 = 0
    · obtain ⟨q₀, hq₀, h0⟩ := hex
      obtain ⟨c₁, hc₁, c₂, hc₂, h12, e1, e2, -, -⟩ := exists_first_last (hcont.mono hsub) hq₀ h0
      have ms : s ∈ Icc s s' := ⟨le_rfl, h2.le⟩
      have ms' : s' ∈ Icc s s' := ⟨h2.le, le_rfl⟩
      exact (hseg s ms c₁ hc₁ hc₁.1 (Or.inr e1)).trans ((hseg c₁ hc₁ c₂ hc₂ h12 (Or.inl e1)).trans
        (hseg c₂ hc₂ s' ms' hc₂.2 (Or.inl e2)))
    · push Not at hex
      have h4 : CurveOn (modelCausality o).le B c s s' := CurveOn.restrict hc hs.1 hs'.2 (hBN.trans hN) hB
      refine (curveOn_of_ne h4 hR hex fun p hp ↦ ?_).rel_of_lt hR le_rfl h2 le_rfl
      obtain ⟨W, hW, -, hWr⟩ := modelLocal (o := o) hp
      exact ⟨W, hW, fun O hO x y hxy ↦ (hWr O hO x y).1.2 hxy⟩

end SingularCone

end Causal
