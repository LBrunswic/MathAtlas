import Lorentz.GaussLemma.Radial
import Lorentz.LipschitzPushUp

/-!
# The causal relations from the centre of a normal neighbourhood

`Φ` is `exp_x` on a normal neighbourhood `Φ.target` of `x`, and `V ⊆ Φ.target` is open.

* `Metric.IsExpDiffeo.isFutureTimelike_symm_of_isArc`: a future-directed **causal** arc of `V` that is in the
  timelike cone `{exp_x⁻¹ q timelike, future-directed}` at one time stays in it, and `radialSq` decreases
  strictly along it. `Metric.IsNormalNbhd.isFutureTimelike_symm_of_timelikeArc`: a **timelike** arc from `x`
  is in the cone at every time `t > 0`.
* `Metric.IsExpDiffeo.isFutureTimelike_symm_of_le`: the same along `≤_V`.
* `Metric.IsNormalNbhd.lt_iff`: **`x ≪_V y` if and only if `exp_x⁻¹ y` is timelike and future-directed**, for
  `V` radial, that is containing the geodesics from `x` to its points; `V = Φ.target` is
  (`IsNormalNbhd.isRadial_target`).
* `Metric.IsNormalNbhd.le_iff`: **`x ≤_V y` if and only if `y = x` or `exp_x⁻¹ y` is causal and
  future-directed**, in finite dimension. `Metric.IsNormalNbhd.le_of_mem_closure`: so `J⁺_V(x)` is closed
  in `V`.
* `Metric.IsNormalNbhd.lt_iff_past`, `Metric.IsNormalNbhd.le_iff_past`: the past.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a C² metric on a C³ manifold, `M` Hausdorff, `g.IsStrong` | ✓ carried |
| `E` finite-dimensional | for `≤` only: push-up (`TimeOrientation.causality_pushUp`) asks for it |

## SCOPE (disclosed)

* **One point, the centre `x`, is fixed.** The relations between two arbitrary points of a convex
  neighbourhood, closedness in `V × V` and strong causality are in `Lorentz.ConvexCausality`.
* A causal arc from `x` can leave along the cone, where `radialSq = 0`: the argument by the sign of its
  derivative does not start. The statement on `≤_V` is the limit of the one on `≪_V`, by push-up.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The derivative of a function of a manifold along an arc. -/
theorem hasDerivWithinAt_comp_of_isArc
    {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {V : Opens M} {γ : ℝ → M} {y z : M}
    (hγ : TimeOrientation.IsArc (E := E) P V γ y z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : M → G} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {F' : E →L[ℝ] G}
    (hF : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, G) F (γ t) F') :
    HasDerivWithinAt (fun s ↦ F (γ s)) (F' (velocity (E := E) γ t)) (Icc 0 1) t := by
  have h1 := hF.comp_hasMFDerivWithinAt t
    ((hγ.contMDiffOn t ht).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  let L : ℝ →L[ℝ] G := F'.comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) t)
  have h2 : HasFDerivWithinAt (F ∘ γ) L (Icc 0 1) t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  exact h2.hasDerivWithinAt

namespace Metric

variable {g : Metric E M} {x : M} {Φ : OpenPartialHomeomorph E M} {τ : TimeOrientation g}

/-- `g(u, w) < 0` for `u` timelike and `w` causal, both future-directed. -/
theorem val_neg_of_isFutureTimelike {q : M} {u w : TangentSpace 𝓘(ℝ, E) q}
    (hu : τ.IsFutureTimelike u) (hw : τ.IsFutureCausal w) : g.val q u w < 0 :=
  g.val_neg_of_val_neg (τ.timelike q) hu.1 hu.2 hw.1 hw.2

variable (τ x) in
/-- The future timelike vectors at `x` form an open subset of `T_x M`. -/
theorem isOpen_isFutureTimelike_at : IsOpen {v : E | τ.IsFutureTimelike (x := x) v} :=
  (isOpen_lt ((g.form x).continuous.clm_apply continuous_id) continuous_const).inter
    (isOpen_lt (g.form x (τ.field x)).continuous continuous_const)

variable (τ x) in
/-- The closed future cone at `x`: `0` and the causal future-directed vectors. -/
theorem isClosed_zero_or_isFutureCausal_at :
    IsClosed {v : E | v = 0 ∨ τ.IsFutureCausal (x := x) v} := by
  have h1 : {v : E | v = 0 ∨ τ.IsFutureCausal (x := x) v} =
      {v | g.form x v v ≤ 0} ∩ {v | g.form x (τ.field x) v ≤ 0} := by
    ext v
    constructor
    · rintro (rfl | hv)
      · constructor <;> simp
      · exact ⟨hv.1.2, le_of_lt hv.2⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_ne v 0 with h0 | h0
      · exact .inl h0
      · have hc : g.IsCausalVector (x := x) v := ⟨h0, h1⟩
        exact .inr ⟨hc, lt_of_le_of_ne h2 (τ.val_field_ne_zero hc)⟩
  rw [h1]
  exact (isClosed_le ((g.form x).continuous.clm_apply continuous_id) continuous_const).inter
    (isClosed_le (g.form x (τ.field x)).continuous continuous_const)

/-- A vector that is a limit of future timelike vectors is `0` or causal and future-directed. -/
theorem eq_zero_or_isFutureCausal_of_mem_closure {v : E}
    (hv : v ∈ closure {v : E | τ.IsFutureTimelike (x := x) v}) :
    v = 0 ∨ τ.IsFutureCausal (x := x) v :=
  closure_minimal (fun _ hw ↦ .inr (TimeOrientation.IsFutureTimelike.isFutureCausal (x := x) hw))
    (isClosed_zero_or_isFutureCausal_at x τ) hv

variable [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {V : Opens M} {y z : M}

/-! ### Along an arc -/

/-- **A causal arc that enters the timelike cone stays in it**, and the radial function decreases
strictly along it. The arc is future-directed, in an open set where `exp_x` is a diffeomorphism. -/
theorem IsExpDiffeo.isFutureTimelike_symm_of_isArc (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) {γ : ℝ → M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ y z) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b)
    (h0 : τ.IsFutureTimelike (x := x) (Φ.symm (γ a))) :
    τ.IsFutureTimelike (x := x) (Φ.symm (γ b)) ∧
      g.radialSq x Φ (γ b) < g.radialSq x Φ (γ a) := by
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Φ.target := fun t ht ↦ hV (hγ.mem t ht)
  have hab' : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hc : ContinuousOn (fun t ↦ Φ.symm (γ t)) (Icc a b) := fun t ht ↦
    ((Φ.continuousAt_symm (hT t (hab' ht))).comp_continuousWithinAt
      (hγ.contMDiffOn.continuousOn t (hab' ht))).mono hab'
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ g.radialSq x Φ (γ s))
      (2 * g.val (γ t) (g.radial x Φ (γ t)) (velocity (E := E) γ t)) (Icc 0 1) t := fun t ht ↦
    hasDerivWithinAt_comp_of_isArc hγ ht (h.hasMFDerivAt_radialSq hg (hT t ht))
  -- while the arc is in the cone, the radial function decreases
  have hanti : ∀ s ∈ Icc a b, a < s → (∀ t ∈ Ico a s, τ.IsFutureTimelike (x := x) (Φ.symm (γ t))) →
      g.radialSq x Φ (γ s) < g.radialSq x Φ (γ a) := by
    intro s hs has hFT
    have hsub : Icc a s ⊆ Icc 0 1 := (Icc_subset_Icc_right hs.2).trans hab'
    have h1 : StrictAntiOn (fun s ↦ g.radialSq x Φ (γ s)) (Icc a s) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc a s)
        (fun t ht ↦ ((hd t (hsub ht)).mono hsub).continuousWithinAt)
        (fun t ht ↦ (hd t (hsub (interior_subset ht))).mono (interior_subset.trans hsub))
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have h2 := (h.isFutureTimelike_radial_iff hg (hT t (hsub (Ioo_subset_Icc_self ht)))).2
        (hFT t (Ioo_subset_Ico_self ht))
      have h3 := val_neg_of_isFutureTimelike h2 (hγ.velocity t (hsub (Ioo_subset_Icc_self ht)))
      linarith
    exact h1 (left_mem_Icc.2 has.le) (right_mem_Icc.2 has.le) has
  -- the first exit from the cone
  have key : ∀ t ∈ Icc a b, τ.IsFutureTimelike (x := x) (Φ.symm (γ t)) := by
    by_contra hn
    push Not at hn
    set C := Icc a b ∩ (fun t ↦ Φ.symm (γ t)) ⁻¹' {v : E | τ.IsFutureTimelike (x := x) v}ᶜ with hC
    have hCc : IsClosed C := hc.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_isFutureTimelike_at x τ).isClosed_compl
    obtain ⟨s, hs⟩ := (isCompact_Icc.of_isClosed_subset hCc inter_subset_left).exists_isLeast hn
    have has : a < s := lt_of_le_of_ne hs.1.1.1 fun hEq ↦ hs.1.2 (hEq ▸ h0)
    have hFT : ∀ t ∈ Ico a s, τ.IsFutureTimelike (x := x) (Φ.symm (γ t)) := fun t ht ↦ by
      by_contra hn'
      exact absurd (hs.2 ⟨⟨ht.1, ht.2.le.trans hs.1.1.2⟩, hn'⟩) (not_le.2 ht.2)
    have h1 : g.IsTimelike (x := x) (Φ.symm (γ s)) := (hanti s hs.1.1 has hFT).trans h0.1
    have h2 : Φ.symm (γ s) ∈ closure {v : E | τ.IsFutureTimelike (x := x) v} := by
      have h3 : ContinuousWithinAt (fun t ↦ Φ.symm (γ t)) (Ico a s) s :=
        (hc s hs.1.1).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans hs.1.1.2⟩
      refine h3.mem_closure ?_ hFT
      rw [closure_Ico has.ne]
      exact right_mem_Icc.2 has.le
    rcases eq_zero_or_isFutureCausal_of_mem_closure h2 with h3 | h3
    · exact h1.isCausalVector.1 h3
    · exact hs.1.2 ⟨h1, h3.2⟩
  exact ⟨key b (right_mem_Icc.2 hab.le), hanti b (right_mem_Icc.2 hab.le) hab
    fun t ht ↦ key t (Ico_subset_Icc_self ht)⟩

/-- **A timelike arc from `x` is at once in the timelike cone**: `exp_x⁻¹` of its points are timelike and
future-directed. -/
theorem IsNormalNbhd.isFutureTimelike_symm_of_timelikeArc (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) {γ : ℝ → M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureTimelike v) V γ x z) {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) :
    τ.IsFutureTimelike (x := x) (Φ.symm (γ b)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hx0 : Φ 0 = x := (h.eqOn h.zero_mem).trans (exp_zero hg x).2
  have hxT : γ 0 ∈ Φ.target := hV (hγ.mem 0 h01)
  have hx : Φ.symm (γ 0) = 0 := by rw [hγ.source, ← hx0, Φ.left_inv h.zero_mem]
  -- the derivative at `0` of the coordinates of the arc is its velocity
  have h1 := hasDerivWithinAt_comp_of_isArc hγ (F := Φ.symm) h01 (h.mdifferentiableAt_symm _ hxT).hasMFDerivAt
  have h2 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (γ 0) (velocity (E := E) γ 0) : E) =
      velocity (E := E) γ 0 := by
    have h3 := h.mfderiv_comp_symm hg hxT (velocity (E := E) γ 0)
    rw [hx, mfderiv_expAt_zero hg] at h3
    exact h3
  have h3 : τ.IsFutureTimelike (x := x) (velocity (E := E) γ 0 : E) := by
    have h4 : ∀ (q : M) (w : E), q = x → τ.IsFutureTimelike (x := q) w →
        τ.IsFutureTimelike (x := x) w := by rintro q w rfl hw; exact hw
    exact h4 _ _ hγ.source (hγ.velocity 0 h01)
  have h4 : HasDerivWithinAt (fun s ↦ Φ.symm (γ s)) (velocity (E := E) γ 0 : E) (Icc 0 1) 0 :=
    h1.congr_deriv h2
  rw [hasDerivWithinAt_iff_tendsto_slope] at h4
  have h5 := h4.eventually ((isOpen_isFutureTimelike_at x τ).mem_nhds h3)
  have h6 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 b := Ioo_mem_nhdsGT hb.1
  have h7 : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1 \ {0}] 0 := by
    refine (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, hs.1.ne'⟩
  obtain ⟨s, hs, hsb⟩ := ((h5.filter_mono h7).and h6).exists
  -- `exp_x⁻¹ (γ s)` is a positive multiple of the slope
  have h8 : Φ.symm (γ s) = s • slope (fun s ↦ Φ.symm (γ s)) 0 s := by
    rw [slope_def_module, hx, sub_zero, sub_zero, smul_smul, mul_inv_cancel₀ hsb.1.ne', one_smul]
  have h9 : τ.IsFutureTimelike (x := x) (Φ.symm (γ s)) := by
    rw [h8]; exact TimeOrientation.IsFutureTimelike.smul (x := x) hs hsb.1
  have hγ' : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ x z :=
    ⟨hγ.contMDiffOn, hγ.mem, fun t ht ↦ (hγ.velocity t ht).isFutureCausal, hγ.source, hγ.target⟩
  exact (h.toIsExpDiffeo.isFutureTimelike_symm_of_isArc hg hV hγ' ⟨hsb.1.le, hsb.2.le.trans hb.2⟩
    ⟨hb.1.le, hb.2⟩ hsb.2 h9).1

/-! ### The relations -/

theorem IsNormalNbhd.symm_eq_zero_iff (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hy : y ∈ Φ.target) : Φ.symm y = 0 ↔ y = x := by
  have h0 : Φ 0 = x := (h.eqOn h.zero_mem).trans (exp_zero hg x).2
  constructor
  · intro h1
    rw [← Φ.right_inv hy, h1, h0]
  · rintro rfl
    rw [← h0, Φ.left_inv h.zero_mem]

/-- **The radial function is a time function in the cone**: if `exp_x⁻¹ y` is timelike and
future-directed and `y ≤_V z`, then so is `exp_x⁻¹ z`, and `radialSq` is strictly smaller at `z` than at
`y ≠ z`. -/
theorem IsExpDiffeo.isFutureTimelike_symm_of_le (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) (hy : τ.IsFutureTimelike (x := x) (Φ.symm y))
    (hyz : τ.causality.le V y z) :
    τ.IsFutureTimelike (x := x) (Φ.symm z) ∧
      (y = z ∨ g.radialSq x Φ z < g.radialSq x Φ y) := by
  have hstep : ∀ {p q : M}, τ.CausalStep V p q → τ.IsFutureTimelike (x := x) (Φ.symm p) →
      τ.IsFutureTimelike (x := x) (Φ.symm q) ∧ g.radialSq x Φ q < g.radialSq x Φ p := by
    rintro p q ⟨γ, hγ⟩ hp
    have h1 := h.isFutureTimelike_symm_of_isArc hg hV hγ (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos (by rwa [hγ.source])
    rwa [hγ.source, hγ.target] at h1
  rcases hyz with ⟨rfl, -⟩ | hyz
  · exact ⟨hy, .inl rfl⟩
  · have key : τ.IsFutureTimelike (x := x) (Φ.symm z) ∧ g.radialSq x Φ z < g.radialSq x Φ y := by
      induction hyz with
      | single h1 => exact hstep h1 hy
      | tail _ h1 ih =>
        obtain ⟨h2, h3⟩ := hstep h1 ih.1
        exact ⟨h2, h3.trans ih.2⟩
    exact ⟨key.1, .inr key.2⟩

/-- The past form of `isFutureTimelike_symm_of_le`: if `exp_x⁻¹ y` is timelike and past-directed and
`z ≤_V y`, then so is `exp_x⁻¹ z`, and `radialSq` is strictly smaller at `z` than at `y ≠ z`. -/
theorem IsExpDiffeo.isFutureTimelike_neg_symm_of_le (h : g.IsExpDiffeo x Φ) (hg : g.IsCkMetric 2)
    {V : Opens M} (hV : (V : Set M) ⊆ Φ.target) {y z : M}
    (hy : τ.IsFutureTimelike (x := x) (-Φ.symm y)) (hzy : τ.causality.le V z y) :
    τ.IsFutureTimelike (x := x) (-Φ.symm z) ∧ (y = z ∨ g.radialSq x Φ z < g.radialSq x Φ y) := by
  have h1 := h.isFutureTimelike_symm_of_le (τ := τ.reverse) hg hV (y := y) (z := z)
    ((TimeOrientation.reverse_isFutureTimelike_iff (x := x)).2 hy)
    (by rw [TimeOrientation.reverse_causality]; exact hzy)
  exact ⟨(TimeOrientation.reverse_isFutureTimelike_iff (x := x)).1 h1.1, h1.2⟩

/-- **`x ≪_V y` implies that `exp_x⁻¹ y` is timelike and future-directed.** -/
theorem IsNormalNbhd.isFutureTimelike_symm_of_lt (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) (hxy : τ.causality.lt V x y) :
    τ.IsFutureTimelike (x := x) (Φ.symm y) := by
  obtain ⟨p, ⟨γ, hγ⟩, hpy⟩ := (TransGen.head'_iff (r := τ.TimelikeStep V)).1 hxy
  have h1 := h.isFutureTimelike_symm_of_timelikeArc hg hV hγ (right_mem_Ioc.2 zero_lt_one)
  rw [hγ.target] at h1
  have hp : p ∈ V := hγ.target ▸ hγ.mem 1 (by simp)
  have hle : τ.causality.le V p y := by
    rcases (reflTransGen_iff_eq_or_transGen.1 hpy) with rfl | h2
    · exact .inl ⟨rfl, hp⟩
    · exact τ.causality.le_of_lt (U := V) h2
  exact (h.isFutureTimelike_symm_of_le hg hV h1 hle).1

/-- `V` contains the radial geodesics from `x` to its points. -/
def IsRadial (Φ : OpenPartialHomeomorph E M) (V : Set M) : Prop :=
  ∀ y ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, Φ (t • Φ.symm y) ∈ V

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
theorem IsNormalNbhd.isRadial_target (h : g.IsNormalNbhd x Φ) : IsRadial Φ Φ.target := fun _ hy t ht ↦
  Φ.map_source (h.smul_mem _ (Φ.map_target hy) t ht)

omit [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] in
/-- `V` is radial when the geodesics `t ↦ exp_x (t v)`, `v = exp_x⁻¹ y`, stay in it for `y ∈ V`. -/
theorem IsNormalNbhd.isRadial_of_expAt (h : g.IsNormalNbhd x Φ) {V : Set M} (hV : V ⊆ Φ.target)
    (hs : ∀ y ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, g.expAt x (t • Φ.symm y) ∈ V) : IsRadial Φ V :=
  fun y hy t ht ↦ by
    rw [h.eqOn (h.smul_mem _ (Φ.map_target (hV hy)) t ht)]
    exact hs y hy t ht

/-- **`x ≪_V y` if and only if `exp_x⁻¹ y` is timelike and future-directed**, in a radial open part `V` of
a normal neighbourhood of `x`, the normal neighbourhood itself for instance. -/
theorem IsNormalNbhd.lt_iff (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) (hV' : IsRadial Φ V) (hy : y ∈ V) :
    τ.causality.lt V x y ↔ τ.IsFutureTimelike (x := x) (Φ.symm y) := by
  refine ⟨h.isFutureTimelike_symm_of_lt hg hV, fun hv ↦ ?_⟩
  have h1 := lt_exp (U := V) hg (h.mem (hV hy)) hv fun t ht ↦ by
    have h2 := hV' y hy t ht
    rwa [h.eqOn (h.smul_mem _ (Φ.map_target (hV hy)) t ht)] at h2
  have h3 : g.exp ⟨x, Φ.symm y⟩ = y := h.expAt_symm (hV hy)
  rwa [h3] at h1

/-- **`x ≤_V y` if and only if `y = x` or `exp_x⁻¹ y` is causal and future-directed**, in finite
dimension. The implication from the relation uses push-up; the function `radialSq` does not see an arc
that leaves `x` along the cone. -/
theorem IsNormalNbhd.le_iff [FiniteDimensional ℝ E] (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) (hV' : IsRadial Φ V) (hy : y ∈ V) :
    τ.causality.le V x y ↔ y = x ∨ τ.IsFutureCausal (x := x) (Φ.symm y) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have h3 : g.expAt x (Φ.symm y) = y := h.expAt_symm (hV hy)
  constructor
  · intro hxy
    have h1 : Φ.symm y ∈ closure {v : E | τ.IsFutureTimelike (x := x) v} := by
      have hc := Φ.continuousAt_symm (hV hy)
      rw [mem_closure_iff_nhds]
      intro N hN
      obtain ⟨O, hO, hOo, hyO⟩ := _root_.mem_nhds_iff.1
        (inter_mem (hc.preimage_mem_nhds hN) (V.isOpen.mem_nhds hy))
      obtain ⟨p, hp, hyp⟩ := τ.causality_chronalFutureNeighbours ⟨O, hOo⟩ y hyO
      have hyp' : τ.causality.lt V y p := τ.causality.lt_mono (fun q hq ↦ (hO hq).2) hyp
      have hxp : τ.causality.lt V x p :=
        ((TimeOrientation.causality_pushUp τ (hg.of_le (by norm_num)).isLocallyLipschitz) V x).2.1
          ⟨y, ⟨x, rfl, hxy⟩, hyp'⟩ |>.elim fun w hw ↦ hw.1 ▸ hw.2
      exact ⟨Φ.symm p, (hO hp).1, h.isFutureTimelike_symm_of_lt hg hV hxp⟩
    rcases eq_zero_or_isFutureCausal_of_mem_closure h1 with h2 | h2
    · exact .inl ((h.symm_eq_zero_iff hg (hV hy)).1 h2)
    · exact .inr h2
  · rintro (rfl | hv)
    · exact .inl ⟨rfl, hy⟩
    · have h1 := le_exp (U := V) hg (h.mem (hV hy)) hv fun t ht ↦ by
        have h2 := hV' y hy t ht
        rwa [h.eqOn (h.smul_mem _ (Φ.map_target (hV hy)) t ht)] at h2
      have h4 : g.exp ⟨x, Φ.symm y⟩ = y := h3
      rwa [h4] at h1

/-- **`J⁺_V(x)` is closed in `V`.** -/
theorem IsNormalNbhd.le_of_mem_closure [FiniteDimensional ℝ E] (h : g.IsNormalNbhd x Φ)
    (hg : g.IsCkMetric 2) (hV : (V : Set M) ⊆ Φ.target) (hV' : IsRadial Φ V) (hy : y ∈ V)
    (hcl : y ∈ closure {z | τ.causality.le V x z}) : τ.causality.le V x y := by
  have hc := (Φ.continuousAt_symm (hV hy)).tendsto
  have h1 : ∃ᶠ z in 𝓝 y, Φ.symm z = 0 ∨ τ.IsFutureCausal (x := x) (Φ.symm z) := by
    refine ((mem_closure_iff_frequently.1 hcl).and_eventually (V.isOpen.mem_nhds hy)).mono
      fun z hz ↦ ?_
    rw [h.symm_eq_zero_iff hg (hV hz.2)]
    exact (h.le_iff hg hV hV' hz.2).1 hz.1
  have h2 := (isClosed_zero_or_isFutureCausal_at x τ).mem_of_frequently_of_tendsto h1 hc
  rw [h.le_iff hg hV hV' hy, ← h.symm_eq_zero_iff hg (hV hy)]
  exact h2

/-! ### The past -/

/-- **`y ≪_V x` if and only if `-exp_x⁻¹ y` is timelike and future-directed.** -/
theorem IsNormalNbhd.lt_iff_past (h : g.IsNormalNbhd x Φ) (hg : g.IsCkMetric 2)
    (hV : (V : Set M) ⊆ Φ.target) (hV' : IsRadial Φ V) (hy : y ∈ V) :
    τ.causality.lt V y x ↔ τ.IsFutureTimelike (x := x) (-Φ.symm y) := by
  have h1 := h.lt_iff (τ := τ.reverse) hg hV hV' hy
  rw [TimeOrientation.reverse_causality] at h1
  exact h1.trans (TimeOrientation.reverse_isFutureTimelike_iff (x := x))

/-- **`y ≤_V x` if and only if `y = x` or `-exp_x⁻¹ y` is causal and future-directed**, in finite
dimension. -/
theorem IsNormalNbhd.le_iff_past [FiniteDimensional ℝ E] (h : g.IsNormalNbhd x Φ)
    (hg : g.IsCkMetric 2) (hV : (V : Set M) ⊆ Φ.target) (hV' : IsRadial Φ V) (hy : y ∈ V) :
    τ.causality.le V y x ↔ y = x ∨ τ.IsFutureCausal (x := x) (-Φ.symm y) := by
  have h1 := h.le_iff (τ := τ.reverse) hg hV hV' hy
  rw [TimeOrientation.reverse_causality] at h1
  exact h1.trans (or_congr_right (TimeOrientation.reverse_isFutureCausal_iff (x := x)))

end Metric

end Lorentz
