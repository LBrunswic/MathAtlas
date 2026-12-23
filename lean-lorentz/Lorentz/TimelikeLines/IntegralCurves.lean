import Lorentz.TimelikeLines.Append
import Lorentz.QuasilinearNesting
import Lorentz.OdeDependence
import Causal.GluingCurves

/-!
# The causality of the integral curves of a vector field

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3). No label.

`T` is a vector field on a Banach space `E`.

* `FlowsTo T U x y`: an integral curve of `T` inside `U` goes from `x` to `y`, in a time `≥ 0`.
* `fieldLines T : Causal.Causality E`: `x ≤_U y` when `FlowsTo T U x y`, and `≪` is empty. Its gluing is proved
  before, on the precausality (`fieldLinesPre_glues`, by `Causal.Precausality.glues_of_curves`), for any `T`.
* `fieldLines_neg`: the reversed causality is that of `-T`.
* `flowsTo_iff_flow`: for a C¹ field, `FlowsTo` is the maximal flow of `Lorentz.OdeDependence`.
* `exists_short_nhds`: near a point where `T ≠ 0`, the integral curves inside a small neighbourhood are short.
* `isCausalFutureEnd_of_isFutureEnd`: the limit `y` of a causal curve of `fieldLines T` is reached by `T`.
* `inextensibleNestedOn_fieldLines`: **inextensibility is nested** in every causality `C'` whose causal curves
  contain those of `T`, if `T` is C¹ without zero on `U` and has no closed orbit in `U`.
* `TimeOrientation.fieldLines_le`, `fieldLines_antisymm`, `inextensibleNestedOn_fieldLines`: the case of
  a metric on `U` for which `T` is future causal: `fieldLines T` is nested in its causality, causal on `U`
  when it is, and its inextensible curves are inextensible for it.

## Hypothesis checklist

| target | here |
|---|---|
| `T` of class C¹ on `ℝ^{d+1}` | ⚠ weakened: any `T` for `fieldLines` and its gluing; continuous on `W` for the nesting of the curves; C¹ on the open `W` of a Banach space for `InextensibleNestedOn` |
| `T` timelike for the metric | ⚠ weakened: future causal, so without zero |
| `Cτ` causal where `C_g` is | ✓ `TimeOrientation.fieldLines_antisymm`: `≤_W` antisymmetric, from the causality of `(W, k)` |
| `InextensibleNestedOn Cτ C_g U` | ✓ with `Cτ` causal on `U` as a hypothesis; it follows from `C_g` causal on `U` (`inextensibleNestedOn_fieldLines_of_isCausal`) |

## SCOPE (disclosed)

* A causal curve of `fieldLines T` is a monotone reparametrisation of an integral curve; it may stop.
* On `U` with a closed orbit, a curve that runs once around it is inextensible for `fieldLines T`, as an extension
  must reach a new point, but not for `C'` if a curve of `C'` leaves the orbit. So « no closed orbit in `U` »
  is needed; this remark is not in Lean.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → E} {U V : Set E} {x y z : E}
  {γ γ' : ℝ → E} {a b d : ℝ}

/-! ## 1. Integral curves inside a set -/

variable (T) in
/-- An integral curve of `T` inside `U` goes from `x` to `y`, in a time `t ≥ 0`. -/
def FlowsTo (U : Set E) (x y : E) : Prop :=
  ∃ t ≥ (0 : ℝ), ∃ γ : ℝ → E, IsIntegralCurveOn γ (fun _ ↦ T) (Icc 0 t) ∧ MapsTo γ (Icc 0 t) U ∧
    γ 0 = x ∧ γ t = y

/-- Two points of an integral curve. -/
theorem flowsTo_of_isIntegralCurveOn (h : IsIntegralCurveOn γ (fun _ ↦ T) (Icc a b)) (hab : a ≤ b)
    (hU : MapsTo γ (Icc a b) U) : FlowsTo T U (γ a) (γ b) := by
  have hm : ∀ s ∈ Icc 0 (b - a), s + a ∈ Icc a b := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨b - a, by linarith, fun s ↦ γ (s + a), fun s hs ↦ ?_, fun s hs ↦ hU (hm s hs), by simp, by simp⟩
  have h1 := (h _ (hm s hs)).scomp s ((hasDerivAt_id s).add_const a).hasDerivWithinAt hm
  simpa [Function.comp_def] using h1

theorem isIntegralCurveOn_Icc_union (h : IsIntegralCurveOn γ (fun _ ↦ T) (Icc a b))
    (h' : IsIntegralCurveOn γ (fun _ ↦ T) (Icc b d)) (hab : a ≤ b) (hbd : b ≤ d) :
    IsIntegralCurveOn γ (fun _ ↦ T) (Icc a d) := by
  intro s hs
  rcases lt_trichotomy s b with h1 | h1 | h1
  · refine (h s ⟨hs.1, h1.le⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with r hr hr'
    exact ⟨hr.1, (mem_Iio.1 hr').le⟩
  · subst h1
    rw [← Icc_union_Icc_eq_Icc hab hbd]
    exact (h s ⟨hab, le_rfl⟩).union (h' s ⟨le_rfl, hbd⟩)
  · refine (h' s ⟨h1.le, hs.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with r hr hr'
    exact ⟨(mem_Ioi.1 hr').le, hr.2⟩

theorem FlowsTo.refl (hx : x ∈ U) : FlowsTo T U x x :=
  ⟨0, le_rfl, fun _ ↦ x, fun s _ ↦ by
    rw [Icc_self]; exact HasFDerivWithinAt.of_subsingleton subsingleton_singleton, fun _ _ ↦ hx, rfl, rfl⟩

theorem FlowsTo.mem_left (h : FlowsTo T U x y) : x ∈ U := by
  obtain ⟨t, ht, γ, -, hU, rfl, -⟩ := h
  exact hU ⟨le_rfl, ht⟩

theorem FlowsTo.mem_right (h : FlowsTo T U x y) : y ∈ U := by
  obtain ⟨t, ht, γ, -, hU, -, rfl⟩ := h
  exact hU ⟨ht, le_rfl⟩

theorem FlowsTo.mono (hVU : V ⊆ U) (h : FlowsTo T V x y) : FlowsTo T U x y := by
  obtain ⟨t, ht, γ, hγ, hV, h0, h1⟩ := h
  exact ⟨t, ht, γ, hγ, hV.mono_right hVU, h0, h1⟩

theorem FlowsTo.trans (h : FlowsTo T U x y) (h' : FlowsTo T U y z) : FlowsTo T U x z := by
  obtain ⟨t, ht, γ, hγ, hU, rfl, rfl⟩ := h
  obtain ⟨t', ht', γ', hγ', hU', h0, rfl⟩ := h'
  set c : ℝ → E := fun s ↦ if s ≤ t then γ s else γ' (s + -t) with hc
  have h1 : EqOn c γ (Icc 0 t) := fun s hs ↦ if_pos hs.2
  have h2 : EqOn c (fun s ↦ γ' (s + -t)) (Icc t (t + t')) := fun s hs ↦ by
    rcases hs.1.eq_or_lt with h | h
    · subst h; simp [hc, h0]
    · exact if_neg (not_le.2 h)
  have hm : ∀ s ∈ Icc t (t + t'), s + -t ∈ Icc 0 t' := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h3 : IsIntegralCurveOn c (fun _ ↦ T) (Icc 0 (t + t')) := by
    refine isIntegralCurveOn_Icc_union (b := t) (fun s hs ↦ ?_) (fun s hs ↦ ?_) ht (by linarith)
    · rw [h1 hs]; exact (hγ s hs).congr h1 (h1 hs)
    · rw [h2 hs]
      have h4 := (hγ' _ (hm s hs)).scomp s ((hasDerivAt_id s).add_const (-t)).hasDerivWithinAt hm
      exact HasDerivWithinAt.congr (by simpa [Function.comp_def] using h4) h2 (h2 hs)
  have h4 : MapsTo c (Icc 0 (t + t')) U := fun s hs ↦ by
    rcases le_total s t with h | h
    · rw [h1 ⟨hs.1, h⟩]; exact hU ⟨hs.1, h⟩
    · rw [h2 ⟨h, hs.2⟩]; exact hU' (hm s ⟨h, hs.2⟩)
  refine ⟨t + t', by positivity, c, h3, h4, h1 ⟨le_rfl, ht⟩, ?_⟩
  rw [h2 ⟨by linarith, le_rfl⟩]; simp

theorem FlowsTo.neg (h : FlowsTo T U x y) : FlowsTo (-T) U y x := by
  obtain ⟨t, ht, γ, hγ, hU, rfl, rfl⟩ := h
  have hm : ∀ s ∈ Icc 0 t, t - s ∈ Icc 0 t := fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨t, ht, fun s ↦ γ (t - s), fun s hs ↦ ?_, fun s hs ↦ hU (hm s hs), by simp, by simp⟩
  have h1 := (hγ _ (hm s hs)).scomp s ((hasDerivAt_id s).const_sub t).hasDerivWithinAt hm
  simpa [Function.comp_def] using h1

theorem flowsTo_neg_iff : FlowsTo (-T) U x y ↔ FlowsTo T U y x :=
  ⟨fun h ↦ by simpa using h.neg, FlowsTo.neg⟩

/-- An integral curve is increasing for the relations `FlowsTo T N`. -/
theorem curveOn_of_isIntegralCurveOn (h : IsIntegralCurveOn γ (fun _ ↦ T) (Icc a b)) {W : Opens E}
    (hW : MapsTo γ (Icc a b) W) : Causal.CurveOn (fun N : Opens E ↦ FlowsTo T N) W γ a b := by
  refine ⟨hW, fun t ht N _ htN ↦ ?_⟩
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (h.continuousOn t ht (N.isOpen.mem_nhds htN))
  refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h2 h3 h4 ↦ ?_⟩
  have hsub : Icc s s' ⊆ Icc a b := Icc_subset_Icc hs.1 hs'.2
  refine flowsTo_of_isIntegralCurveOn (h.mono hsub) h3.le fun r hr ↦ h1 ⟨?_, hsub hr⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-! ## 2. The causality -/

variable (T) in
/-- The precausality of the integral curves of `T`: `x ≤_U y` when `T` goes from `x` to `y` inside `U`; `≪`
is empty. -/
def fieldLinesPre : Causal.Precausality E where
  le U x y := FlowsTo T U x y
  lt _ _ _ := False
  le_mem_left h := h.mem_left
  le_mem_right h := h.mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := .refl h
  le_trans h h' := h.trans h'
  lt_trans h _ := h
  le_mono h _ _ h' := h'.mono h
  lt_mono _ _ _ h := h

/-- **The precausality of the integral curves glues**, on every open set. -/
theorem fieldLinesPre_glues : (fieldLinesPre T).Glues := by
  refine Causal.Precausality.glues_of_curves _ (fun U p q h ↦ ?_) (fun U p q h ↦ h.elim)
  obtain ⟨t, ht, γ, hγ, hU, rfl, rfl⟩ := id h
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨fun _ ↦ γ 0, ⟨fun _ _ ↦ h.mem_left, fun s _ N _ hs ↦
      ⟨s - 1, s + 1, by linarith, by linarith, fun _ _ _ _ _ _ _ ↦ .refl hs⟩⟩, rfl, rfl⟩
  · refine ⟨fun s ↦ γ (t * s + 0), Causal.CurveOn.comp_affine ht ?_, by simp, by simp⟩
    rw [mul_zero, mul_one, add_zero, add_zero]
    exact curveOn_of_isIntegralCurveOn hγ hU

variable (T) in
/-- **The causality of the integral curves of `T`** (`Cτ` in `Causal.Causality.ers_lemma_4_70`). Its gluing
is `fieldLinesPre_glues`. -/
def fieldLines : Causal.Causality E where
  toPrecausality := fieldLinesPre T
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := fieldLinesPre_glues

theorem fieldLines_le_iff {U : Opens E} : (fieldLines T).le U x y ↔ FlowsTo T U x y := Iff.rfl

theorem fieldLines_glues : (fieldLines T).toPrecausality.Glues := fieldLinesPre_glues

theorem fieldLines_neg : fieldLines (-T) = (fieldLines T).dual := by
  refine Causal.causality_eq_of_toPrecausality ?_
  ext U x y
  · exact flowsTo_neg_iff
  · exact Iff.rfl

/-! ## 3. C¹ fields: the flow -/

section Flow

variable [CompleteSpace E]

theorem flowsTo_iff_flow (hU : IsOpen U) (hT : ContDiffOn ℝ 1 T U) :
    FlowsTo T U x y ↔ ∃ t ≥ (0 : ℝ), (t, x) ∈ ODE.flowDomain T U ∧ ODE.flow T U (t, x) = y := by
  constructor
  · rintro ⟨t, ht, γ, hγ, hγU, rfl, rfl⟩
    exact ⟨t, ht, ODE.flow_eq_of_isIntegralCurveOn hU hT ordConnected_Icc ⟨le_rfl, ht⟩ hγ hγU ⟨ht, le_rfl⟩⟩
  · rintro ⟨t, ht, h, rfl⟩
    have hord := ODE.ordConnected_flowDomain (f := T) (U := U) x
    have hsub : Icc 0 t ⊆ {s | (s, x) ∈ ODE.flowDomain T U} :=
      hord.out (ODE.zero_mem_flowDomain.2 (ODE.mem_of_mem_flowDomain h)) h
    exact ⟨t, ht, fun s ↦ ODE.flow T U (s, x), (ODE.isIntegralCurveOn_flow hU hT x).mono hsub,
      fun s hs ↦ ODE.flow_mem hU hT (hsub hs), ODE.flow_zero x, rfl⟩

omit [CompleteSpace E] in
/-- **Near a point where `T ≠ 0` the integral curves are short**: in a small neighbourhood they last at
most `δ`. -/
theorem exists_short_nhds (hU : IsOpen U) (hT : ContinuousOn T U) (hy : y ∈ U) (h0 : T y ≠ 0) (hd : 0 < d) :
    ∃ N : Set E, IsOpen N ∧ y ∈ N ∧ N ⊆ U ∧ ∀ (a b : ℝ) (γ : ℝ → E),
      IsIntegralCurveOn γ (fun _ ↦ T) (Icc a b) → MapsTo γ (Icc a b) N → b - a ≤ d := by
  obtain ⟨L, -, hL⟩ := exists_dual_vector ℝ (T y) (norm_ne_zero_iff.2 h0)
  have hL : L (T y) = ‖T y‖ := by simpa using hL
  set m := ‖T y‖ / 2 with hm
  have hm0 : 0 < m := half_pos (norm_pos_iff.2 h0)
  have ho : IsOpen (U ∩ T ⁻¹' {z | m < L z}) :=
    hT.isOpen_inter_preimage hU (isOpen_lt continuous_const L.continuous)
  have ho' : IsOpen {z | |L z - L y| < m * d / 2} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨_, ho.inter ho', ⟨⟨hy, ?_⟩, ?_⟩, fun z hz ↦ hz.1.1, fun a b γ hγ hN ↦ ?_⟩
  · change m < L (T y); rw [hL]; linarith
  · change |L y - L y| < _; rw [sub_self, abs_zero]; positivity
  by_contra hcon
  have hab : a ≤ b := by linarith
  have hder : ∀ s ∈ interior (Icc a b), HasDerivAt (fun s ↦ L (γ s)) (L (T (γ s))) s := fun s hs ↦
    L.hasFDerivAt.comp_hasDerivAt s ((hγ s (interior_subset hs)).hasDerivAt (mem_interior_iff_mem_nhds.1 hs))
  have h1 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv (f := fun s ↦ L (γ s)) (C := m)
    (L.continuous.comp_continuousOn hγ.continuousOn)
    (fun s hs ↦ (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hder s hs).deriv]; exact (hN (interior_subset hs)).1.2.le)
    a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  have h2 : |L (γ a) - L y| < m * d / 2 := (hN (show a ∈ Icc a b from ⟨le_rfl, hab⟩)).2
  have h3 : |L (γ b) - L y| < m * d / 2 := (hN (show b ∈ Icc a b from ⟨hab, le_rfl⟩)).2
  rw [abs_lt] at h2 h3
  nlinarith [mul_lt_mul_of_pos_left (not_le.1 hcon) hm0]

/-- **The limit of a causal curve of `T` is reached by `T`.** -/
theorem isCausalFutureEnd_of_isFutureEnd {W : Opens E} (hT : ContDiffOn ℝ 1 T W) {I : Set ℝ} {c : ℝ → E}
    (hc : (fieldLines T).CausalCurveIn W I c) (h0 : T y ≠ 0) (hend : IsFutureEnd I c y) :
    (fieldLines T).IsCausalFutureEnd W I c y := by
  intro N hN hyN
  have hTN : ContDiffOn ℝ 1 T N := hT.mono hN
  obtain ⟨S, hS, V, hV, hSV⟩ := mem_nhds_prod_iff.1
    ((ODE.isOpen_flowDomain N.isOpen hTN).mem_nhds (ODE.zero_mem_flowDomain.2 hyN))
  obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1 hS
  have hdom : ∀ θ ∈ Icc 0 (ε / 2), ∀ z ∈ V, (θ, z) ∈ ODE.flowDomain T N := fun θ hθ z hz ↦
    hSV ⟨hεS (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hθ.1]; linarith [hθ.2]), hz⟩
  obtain ⟨N', hN'o, hyN', hN'N, hshort⟩ := exists_short_nhds N.isOpen hTN.continuousOn hyN h0 (half_pos hε)
  obtain ⟨t₁, ht₁, h1⟩ := hend _ (Filter.inter_mem (hN'o.mem_nhds hyN') hV)
  refine ⟨t₁, ht₁, fun s hs hts ↦ ?_⟩
  have hcV := (h1 s hs hts).2
  set K := (fun θ ↦ ODE.flow T N (θ, c s)) '' Icc 0 (ε / 2) with hK
  have hKc : IsClosed K := by
    refine (isCompact_Icc.image_of_continuousOn fun θ hθ ↦ ?_).isClosed
    exact (ODE.hasDerivAt_flow N.isOpen hTN (hdom θ hθ _ hcV)).continuousAt.continuousWithinAt
  have hmem : ∀ s' ∈ I, s ≤ s' → c s' ∈ K := fun s' hs' hss' ↦ by
    have h2 : (fieldLines T).CausalCurveOn ⟨N', hN'o⟩ c s s' :=
      Causal.CurveOn.restrict (hc.curve s hs s' hs') le_rfl le_rfl (hN'N.trans hN) fun r hr ↦
        (h1 r (hc.ordConnected.out hs hs' hr) (hts.trans hr.1)).1
    obtain ⟨t, ht, γ, hγ, hγN, h3, h4⟩ := h2.le_of_le le_rfl hss' le_rfl
    have h5 := ODE.flow_eq_of_isIntegralCurveOn N.isOpen hTN ordConnected_Icc ⟨le_rfl, ht⟩ hγ
      (hγN.mono_right hN'N) ⟨ht, le_rfl⟩
    rw [h3, h4] at h5
    exact ⟨t, ⟨ht, by simpa using hshort 0 t γ hγ hγN⟩, h5.2⟩
  have hyK : y ∈ K := by
    rw [← hKc.closure_eq, mem_closure_iff_nhds]
    intro O hO
    obtain ⟨t, ht, h2⟩ := hend O hO
    have h3 : max s t ∈ I := by rcases max_choice s t with h | h <;> rw [h] <;> assumption
    exact ⟨_, h2 _ h3 (le_max_right _ _), hmem _ h3 (le_max_left _ _)⟩
  obtain ⟨θ, hθ, h2⟩ := hyK
  exact (flowsTo_iff_flow N.isOpen hTN).2 ⟨θ, hθ.1, hdom θ hθ _ hcV, h2⟩

/-- From a point where `T ≠ 0` a causal curve of `T` leaves. -/
theorem exists_curve_fieldLines {W : Opens E} (hT : ContDiffOn ℝ 1 T W) (hy : y ∈ W) (h0 : T y ≠ 0) :
    ∃ e : ℝ → E, (fieldLines T).CausalCurveOn W e 0 1 ∧ e 0 = y ∧ e 1 ≠ y := by
  have hy0 : ((0 : ℝ), y) ∈ ODE.flowDomain T W := ODE.zero_mem_flowDomain.2 hy
  have h1 : HasDerivAt (fun s ↦ ODE.flow T W (s, y)) (T y) 0 := by
    simpa using ODE.hasDerivAt_flow W.isOpen hT hy0
  have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ODE.flow T W (s, y) ≠ y :=
    (h1.eventually_ne h0).filter_mono (nhdsWithin_mono _ fun s hs ↦ ne_of_gt hs)
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), (s, y) ∈ ODE.flowDomain T W :=
    mem_nhdsWithin_of_mem_nhds (((ODE.isOpen_flowDomain W.isOpen hT).preimage
      (by fun_prop : Continuous fun s : ℝ ↦ (s, y))).mem_nhds hy0)
  obtain ⟨t, ⟨ht, ht'⟩, ht0⟩ := ((h2.and h3).and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have hsub : Icc 0 t ⊆ {s | (s, y) ∈ ODE.flowDomain T W} := (ODE.ordConnected_flowDomain y).out hy0 ht'
  have h4 := curveOn_of_isIntegralCurveOn ((ODE.isIntegralCurveOn_flow W.isOpen hT y).mono hsub)
    (W := W) fun s hs ↦ ODE.flow_mem W.isOpen hT (hsub hs)
  exact ⟨fun s ↦ ODE.flow T W (t * s + 0, y), Causal.CurveOn.comp_affine (c := fun s ↦ ODE.flow T W (s, y))
    ht0 (by rw [mul_zero, mul_one, add_zero, add_zero]; exact h4), by simp, by simpa using ht⟩

/-- **A causal curve of `T` with a limit in `W` is extensible**: `T` continues it. -/
theorem futureExtensible_fieldLines {W : Opens E} (hT : ContDiffOn ℝ 1 T W) {I : Set ℝ} {c : ℝ → E}
    (hcaus : ∀ ⦃x y : E⦄, FlowsTo T W x y → FlowsTo T W y x → x = y)
    (hc : (fieldLines T).CausalCurveIn W I c) (hy : y ∈ W) (h0 : T y ≠ 0) (hend : IsFutureEnd I c y) :
    (fieldLines T).FutureExtensible W I c := by
  obtain ⟨e, he, he0, he1⟩ := exists_curve_fieldLines hT hy h0
  exact Causal.Causality.futureExtensible_of_isCausalFutureEnd hcaus hc hy
    (isCausalFutureEnd_of_isFutureEnd hT hc h0 hend) he he0 he1

theorem not_futureExtensible_of_fieldLines {W : Opens E} (hT : ContDiffOn ℝ 1 T W)
    (h0 : ∀ x ∈ W, T x ≠ 0) (hcaus : ∀ ⦃x y : E⦄, FlowsTo T W x y → FlowsTo T W y x → x = y)
    (C' : Causal.Causality E) {I : Set ℝ} {c : ℝ → E} (hc : (fieldLines T).Inextensible W I c) :
    ¬ C'.FutureExtensible W I c := fun h ↦ by
  obtain ⟨y, hy, hend⟩ := Causal.Causality.exists_isFutureEnd_of_futureExtensible hc.1.nonempty h
  exact hc.2 (futureExtensible_fieldLines hT hcaus hc.1 hy (h0 y hy) hend).extensible

/-- **Inextensibility is nested for the integral curves of a field** `T`, C¹ and without zero on `W`, with no
closed orbit in `W`, in any causality `C'` whose causal curves contain them. -/
theorem inextensibleNestedOn_fieldLines {W : Opens E} (hT : ContDiffOn ℝ 1 T W)
    (h0 : ∀ x ∈ W, T x ≠ 0) (hcaus : ∀ ⦃x y : E⦄, FlowsTo T W x y → FlowsTo T W y x → x = y)
    {C' : Causal.Causality E} (hn : Causal.Causality.CurveNestedOn (fieldLines T) C' W) :
    Causal.Causality.InextensibleNestedOn (fieldLines T) C' W := by
  intro I c hc
  refine ⟨hn.causalCurveIn hc.1, fun he ↦ ?_⟩
  rcases (Causal.Causality.extensible_iff hc.1.nonempty).1 he with h | h
  · refine not_futureExtensible_of_fieldLines (T := -T) hT.neg (fun x hx ↦ neg_ne_zero.2 (h0 x hx))
      (fun x y h1 h2 ↦ hcaus (flowsTo_neg_iff.1 h2) (flowsTo_neg_iff.1 h1)) C'.dual
      (by rw [fieldLines_neg]; exact hc.dual_reverse) ?_
    refine Causal.Causality.FutureExtensible.of_dual_reverse ?_
    simpa using h
  · exact not_futureExtensible_of_fieldLines hT h0 hcaus C' hc h

end Flow

/-! ## 4. A field causal for a metric given on `U` -/

namespace TimeOrientation

variable {W N : Opens E} {k : Metric E W} {σ : TimeOrientation k}

/-- **The integral curves of a future causal field are causal curves of the metric.** -/
theorem fieldLines_le (hT : ContinuousOn T W) (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E)) (hN : N ≤ W)
    (h : FlowsTo T N x y) : σ.ambientCausality.le N x y := by
  obtain ⟨t, ht, γ, hγ, hγN, rfl, rfl⟩ := id h
  rcases ht.eq_or_lt with rfl | ht
  · exact σ.ambientCausality.le_refl h.mem_left
  let P : ∀ {z : E}, TangentSpace 𝓘(ℝ, E) z → Prop :=
    fun {z} v ↦ ∃ hz : z ∈ W, σ.IsFutureCausal (x := ⟨z, hz⟩) v
  have hxN := h.mem_left
  have hyN := h.mem_right
  set V : Opens W := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) N with hV
  have hVN : Causal.imageOpens V = N := by
    rw [hV, imageOpens_preimageOpens, inf_eq_left.2 hN]
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, t * s ∈ Icc 0 t := fun s hs ↦
    ⟨mul_nonneg ht.le hs.1, mul_le_of_le_one_right ht.le hs.2⟩
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ γ (t * s)) (t • T (γ (t * s))) (Icc 0 1) s :=
    fun s hs ↦ by
      have h1 := (hγ _ (hm s hs)).scomp s ((hasDerivAt_id s).const_mul t).hasDerivWithinAt hm
      simpa [Function.comp_def] using h1
  have hcont : ContinuousOn (fun s ↦ γ (t * s)) (Icc 0 1) := fun s hs ↦ (hder s hs).continuousWithinAt
  have hC1 : ContDiffOn ℝ 1 (fun s ↦ γ (t * s)) (Icc 0 1) := by
    refine (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).2
      ⟨fun s hs ↦ (hder s hs).differentiableWithinAt, ?_⟩
    refine ContinuousOn.congr (f := fun s ↦ t • T (γ (t * s))) ?_ fun s hs ↦
      (hder s hs).derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
    exact (hT.comp hcont fun s hs ↦ hN (hγN (hm s hs))).const_smul t
  have harc : IsArc P (Causal.imageOpens V) (fun s ↦ γ (t * s)) (γ 0) (γ t) := by
    refine ⟨contMDiffOn_iff_contDiffOn.2 hC1, fun s hs ↦ hVN ▸ hγN (hm s hs), fun s hs ↦ ?_, by simp, by simp⟩
    have hsW := hN (hγN (hm s hs))
    refine ⟨hsW, ?_⟩
    exact (congrArg (fun w : E ↦ σ.IsFutureCausal (x := ⟨_, hsW⟩) w)
      (velocity_eq_of_hasDerivWithinAt hs (hder s hs))).mpr ((hF ⟨_, hsW⟩).smul ht)
  obtain ⟨δ, hδ⟩ := exists_isArc_opens (P := P) (V := V)
    (x := ⟨γ 0, hN hxN⟩) (y := ⟨γ t, hN hyN⟩) harc
  refine (σ.ambientCausality_le_iff hN ⟨γ 0, hN hxN⟩ ⟨γ t, hN hyN⟩).2
    (Or.inr (TransGen.single ⟨δ, hδ.contMDiffOn, hδ.mem, fun s hs ↦ ?_, hδ.source, hδ.target⟩))
  exact (hδ.velocity s hs).2

theorem fieldLines_curveNestedOn (hT : ContinuousOn T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E)) :
    Causal.Causality.CurveNestedOn (fieldLines T) σ.ambientCausality W := fun _ _ _ hc ↦
  Causal.Causality.curveOn_of_rel_imp (fun _ hN _ _ h ↦ fieldLines_le hT hF hN h) hc

/-- **`fieldLines T` is causal on `W` where the causality of the metric is.** -/
theorem fieldLines_antisymm (hT : ContinuousOn T W) (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E))
    (hσ : σ.causality.IsCausal) ⦃x y : E⦄ (h : (fieldLines T).le W x y) (h' : (fieldLines T).le W y x) :
    x = y := by
  have h1 := (σ.ambientCausality_le_iff le_rfl ⟨x, h.mem_left⟩ ⟨y, h.mem_right⟩).1 (fieldLines_le hT hF le_rfl h)
  have h2 := (σ.ambientCausality_le_iff le_rfl ⟨y, h.mem_right⟩ ⟨x, h.mem_left⟩).1
    (fieldLines_le hT hF le_rfl h')
  exact congrArg Subtype.val
    (hσ (σ.causality.le_mono le_top h1) (σ.causality.le_mono le_top h2))

variable [CompleteSpace E]

/-- **(4.62) as a nesting**: an inextensible curve of `T` in `W` is an inextensible causal curve of the metric,
for `T` of class C¹ and future causal on `W`, without closed orbit in `W`. -/
theorem inextensibleNestedOn_fieldLines (hT : ContDiffOn ℝ 1 T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E))
    (hcaus : ∀ ⦃x y : E⦄, (fieldLines T).le W x y → (fieldLines T).le W y x → x = y) :
    Causal.Causality.InextensibleNestedOn (fieldLines T) σ.ambientCausality W :=
  Lorentz.inextensibleNestedOn_fieldLines hT (fun x hx ↦ (hF ⟨x, hx⟩).1.1) hcaus
    (fieldLines_curveNestedOn hT.continuousOn hF)

/-- The same when the spacetime `(W, k)` is causal. -/
theorem inextensibleNestedOn_fieldLines_of_isCausal (hT : ContDiffOn ℝ 1 T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E)) (hσ : σ.causality.IsCausal) :
    Causal.Causality.InextensibleNestedOn (fieldLines T) σ.ambientCausality W :=
  inextensibleNestedOn_fieldLines hT hF (fieldLines_antisymm hT.continuousOn hF hσ)

end TimeOrientation

end Lorentz
