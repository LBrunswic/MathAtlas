import Lorentz.SmoothCausal

/-!
# Small globally hyperbolic neighbourhoods with a given Cauchy surface

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
Used for one sentence of Sbierski's proof of Thm 3.6 (arXiv:1309.7591, `Maximal_GHD2.tex:695`):

> suitable neighbourhoods of $S$ in $M$ and of $\psi(S)$ in $M'$ are GHDs of $(S,\bar{g}_S, k_S)$

`Θ : M → ℝ × K` is a C¹ chart at `x₀`, `Θ x₀ = 0`, whose first coordinate `t` increases on the future causal vectors
at `x₀`, so that `{t = 0}` is spacelike near `x₀`. `doubleCone Θ Λ ρ` is the open set `{Λ |t| + ‖k‖ < ρ}` of the chart.

* `exists_slope`: near `x₀`, `‖dk(v)‖ ≤ L dt(v)` and `dt(v) > 0` for `v` causal and future-directed.
* `norm_sub_le_of_le`: hence `‖k(y) - k(x)‖ ≤ L (t(y) - t(x))` when `x ≤ y`.
* `exists_doubleCone`: **for `Λ ≥ Λ₀` and `ρ ≤ ρ₀(Λ)` the double cone is globally hyperbolic and `{t = 0}` is a Cauchy
  surface of it**, for the inextendible timelike curves of every class C^n, `n ≥ 1`. The cones shrink to `x₀`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth metric | ⚠ weakened: C² on a C³ manifold; used through a small convex globally hyperbolic neighbourhood only |
| smooth slice | ⚠ weakened: a C¹ chart that straightens it |
| Hausdorff, finite dimension | ✓ carried |

## SCOPE (disclosed)

* The neighbourhood is of one point of the slice, not of the whole slice.
* Cauchy surfaces are those of the timelike curves (`IsTimelikeCauchyOn`), as in Sbierski's proofs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

variable (E) in
/-- The derivative of a map into `ℝ × K`, as a linear map between the model spaces. -/
def chartDeriv (Θ : M → ℝ × K) (x : M) : E →L[ℝ] ℝ × K := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) Θ x

/-- The **double cone** `{Λ |t| + ‖k‖ < ρ}` of a chart `Θ = (t, k)`. -/
def doubleCone (Θ : OpenPartialHomeomorph M (ℝ × K)) (Λ ρ : ℝ) : Opens M :=
  ⟨Θ.source ∩ Θ ⁻¹' {p | Λ * |p.1| + ‖p.2‖ < ρ},
    Θ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)⟩

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [NormedSpace ℝ E] [NormedSpace ℝ K] [NormedAddCommGroup E] in
theorem mem_doubleCone {Θ : OpenPartialHomeomorph M (ℝ × K)} {Λ ρ : ℝ} {x : M} :
    x ∈ doubleCone Θ Λ ρ ↔ x ∈ Θ.source ∧ Λ * |(Θ x).1| + ‖(Θ x).2‖ < ρ := Iff.rfl

/-! ### The slope of the causal vectors -/

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-- If the spacetime `V` is globally hyperbolic, so is the open set `V`. -/
theorem globallyHyperbolicOn_of_restrict {V : Opens M} (h : (τ.restrict V).causality.GloballyHyperbolic) :
    τ.causality.GloballyHyperbolicOn V := by
  refine ⟨fun x y hxy hyx ↦ ?_, fun p q ↦ ?_⟩
  · have h1 := h.1 (x := ⟨x, τ.causality.le_mem_left hxy⟩) (y := ⟨y, τ.causality.le_mem_right hxy⟩)
      ((τ.restrict_le_top_iff _ _).2 hxy) ((τ.restrict_le_top_iff _ _).2 hyx)
    exact congrArg Subtype.val h1
  · by_cases hpq : p ∈ V ∧ q ∈ V
    · convert (h.2 ⟨p, hpq.1⟩ ⟨q, hpq.2⟩).image continuous_subtype_val using 1
      ext z
      rw [Causal.Causality.mem_diamond]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨z, τ.causality.le_mem_right h1⟩, Causal.Causality.mem_diamond.2
          ⟨(τ.restrict_le_top_iff _ _).2 h1, (τ.restrict_le_top_iff _ _).2 h2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
        exact ⟨(τ.restrict_le_top_iff _ _).1 h1, (τ.restrict_le_top_iff _ _).1 h2⟩
    · convert isCompact_empty (X := M) using 1
      refine eq_empty_of_forall_notMem fun z hz ↦ hpq ?_
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      exact ⟨τ.causality.le_mem_left h1, τ.causality.le_mem_right h2⟩

/-- **The slope of the causal vectors near `x₀`**, for a continuous metric: if `dt > 0` on the future causal vectors
at `x₀`, then near `x₀` one has `dt(v) > 0` and `‖dk(v)‖ ≤ L dt(v)` for them. -/
theorem exists_slope [FiniteDimensional ℝ E] {Θ : OpenPartialHomeomorph M (ℝ × K)} {x₀ : M}
    (hx₀ : x₀ ∈ Θ.source) (hΘ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) 1 Θ Θ.source)
    (hpos : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, τ.IsFutureCausal v → 0 < (chartDeriv E Θ x₀ v).1) :
    ∃ L > 0, ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      0 < (chartDeriv E Θ x v).1 ∧ ‖(chartDeriv E Θ x v).2‖ ≤ L * (chartDeriv E Θ x v).1 := by
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hxe : x₀ ∈ e.source := mem_chart_source E x₀
  have hy₀ : e x₀ ∈ e.target := e.map_source hxe
  -- `dΘ` is continuous on the tangent bundle
  let D : TangentBundle 𝓘(ℝ, E) M → ℝ × K := fun p ↦ chartDeriv E Θ p.1 p.2
  have hD : ContinuousOn D {p | p.1 ∈ Θ.source} := by
    have h1 := hΘ.continuousOn_tangentMapWithin le_rfl Θ.open_source.uniqueMDiffOn
    have h2 : ContinuousOn (fun p : TangentBundle 𝓘(ℝ, E) M ↦
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × K))
          (tangentMapWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) Θ Θ.source p)).2) {p | p.1 ∈ Θ.source} :=
      continuous_snd.comp_continuousOn
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × K)).continuous.comp_continuousOn h1)
    refine h2.congr fun p hp ↦ ?_
    change chartDeriv E Θ p.1 p.2 = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) Θ Θ.source p.1 p.2
    rw [mfderivWithin_of_isOpen Θ.open_source hp]
    rfl
  let c : E × E → TangentBundle 𝓘(ℝ, E) M := chartVec x₀
  have hc : ∀ u : E, ContinuousAt c (e x₀, u) := fun u ↦
    (continuousOn_chartVec x₀).continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hy₀, mem_univ _⟩)
  have hc₀ : ∀ u : E, c (e x₀, u) = ⟨x₀, u⟩ := fun u ↦ by
    have h2 := Metric.dsymm_comp_dchart hea hxe
    rw [Metric.dchart_chartAt x₀] at h2
    exact tangentBundle_mk_eq (e.left_inv hxe) (congrArg (fun L : E →L[ℝ] E ↦ L u) h2)
  have hDc : ∀ u : E, ContinuousAt (fun z ↦ D (c z)) (e x₀, u) := fun u ↦ by
    refine ContinuousAt.comp (g := D) ?_ (hc u)
    rw [hc₀]
    refine hD.continuousAt (IsOpen.mem_nhds ?_ hx₀)
    exact Θ.open_source.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E) (M := M)))
  -- the unit sphere, by compactness
  let Q : TangentBundle 𝓘(ℝ, E) M → Prop := fun p ↦ g.val p.1 p.2 p.2 ≤ 0 ∧ g.val p.1 (τ.field p.1) p.2 ≤ 0
  have h1 : ∃ L > 0, ∀ᶠ y in 𝓝 (e x₀), ∀ u ∈ _root_.Metric.sphere (0 : E) 1, Q (c (y, u)) →
      0 < (D (c (y, u))).1 ∧ ‖(D (c (y, u))).2‖ ≤ L * (D (c (y, u))).1 := by
    refine (isCompact_sphere (0 : E) 1).induction_on
      (p := fun s ↦ ∃ L > 0, ∀ᶠ y in 𝓝 (e x₀), ∀ u ∈ s, Q (c (y, u)) →
        0 < (D (c (y, u))).1 ∧ ‖(D (c (y, u))).2‖ ≤ L * (D (c (y, u))).1) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, Eventually.of_forall fun y u hu ↦ hu.elim⟩
    · rintro s t hst ⟨L, hL, h⟩
      exact ⟨L, hL, h.mono fun y hy u hu ↦ hy u (hst hu)⟩
    · rintro s t ⟨L, hL, h⟩ ⟨L', hL', h'⟩
      refine ⟨max L L', lt_max_of_lt_left hL, ?_⟩
      filter_upwards [h, h'] with y hy hy' u hu hQ
      rcases hu with hu | hu
      · obtain ⟨h2, h3⟩ := hy u hu hQ
        exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)⟩
      · obtain ⟨h2, h3⟩ := hy' u hu hQ
        exact ⟨h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h2.le)⟩
    · intro u hu
      have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
      suffices h : ∃ L > 0, ∀ᶠ z : E × E in 𝓝 (e x₀, u), Q (c z) →
          0 < (D (c z)).1 ∧ ‖(D (c z)).2‖ ≤ L * (D (c z)).1 by
        obtain ⟨L, hL, h⟩ := h
        rw [nhds_prod_eq] at h
        obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 h
        exact ⟨{u | pb u}, mem_nhdsWithin_of_mem_nhds hb, L, hL, ha.mono fun y hy u hu ↦ hab hy hu⟩
      have hc1 := (g.continuous_val_self.continuousAt (x := c (e x₀, u))).comp (hc u)
      have hc2 := (τ.continuous_val_field.continuousAt (x := c (e x₀, u))).comp (hc u)
      have hv1 : g.val (c (e x₀, u)).1 (c (e x₀, u)).2 (c (e x₀, u)).2 = g.form x₀ u u := by rw [hc₀]; rfl
      have hv2 : g.val (c (e x₀, u)).1 (τ.field _) (c (e x₀, u)).2 = g.form x₀ (τ.field x₀) u := by
        rw [hc₀]; rfl
      by_cases hn : g.form x₀ u u ≤ 0 ∧ g.form x₀ (τ.field x₀) u ≤ 0
      · have h2 : g.form x₀ (τ.field x₀) u ≠ 0 := τ.val_field_ne_zero (x := x₀) (v := u) ⟨hu0, hn.1⟩
        have h3 : 0 < (D (c (e x₀, u))).1 := by
          rw [hc₀]; exact hpos u ⟨⟨hu0, hn.1⟩, lt_of_le_of_ne hn.2 h2⟩
        set A := (D (c (e x₀, u))).1 with hA
        set B := ‖(D (c (e x₀, u))).2‖ with hB
        have hB0 : 0 ≤ B := norm_nonneg _
        refine ⟨(B + 1) / A, by positivity, ?_⟩
        have h4 : B < (B + 1) / A * A := by rw [div_mul_cancel₀ _ h3.ne']; linarith
        have c1 : ContinuousAt (fun z ↦ (D (c z)).1) (e x₀, u) := (hDc u).fst
        have c2 : ContinuousAt (fun z ↦ ‖(D (c z)).2‖) (e x₀, u) := (hDc u).snd.norm
        filter_upwards [continuousAt_const.eventually_lt c1 h3,
          c2.eventually_lt (continuousAt_const.mul c1) h4] with z hz1 hz2 _ using ⟨hz1, hz2.le⟩
      · refine ⟨1, one_pos, ?_⟩
        rw [not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · filter_upwards [continuousAt_const.eventually_lt hc1 (hv1 ▸ hn)] with z hz h
          exact absurd h.1 (not_le.2 hz)
        · filter_upwards [continuousAt_const.eventually_lt hc2 (hv2 ▸ hn)] with z hz h
          exact absurd h.2 (not_le.2 hz)
  obtain ⟨L, hL, h1⟩ := h1
  refine ⟨L, hL, ?_⟩
  filter_upwards [(e.continuousAt hxe).eventually h1, e.open_source.mem_nhds hxe] with x hx hxs v hv
  set u : E := Metric.dchart e x v with hu
  have hinv : Metric.dsymm e (e x) u = v :=
    congrArg (fun L : E →L[ℝ] E ↦ L v) (Metric.dsymm_comp_dchart hea hxs)
  have hu0 : u ≠ 0 := fun h ↦ hv.1.1 (by rw [← hinv, h]; exact map_zero _)
  have hn0 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h2 : c (e x, ‖u‖⁻¹ • u) = ⟨x, ‖u‖⁻¹ • v⟩ := by
    refine tangentBundle_mk_eq (e.left_inv hxs) ?_
    change Metric.dsymm e (e x) (‖u‖⁻¹ • u) = _
    rw [map_smul, hinv]
    rfl
  have h3 := hv.smul (inv_pos.2 hn0)
  have h4 := hx (‖u‖⁻¹ • u) (by simp [norm_smul, hn0.ne']) (by rw [h2]; exact ⟨h3.1.2, h3.2.le⟩)
  have h5 : D (⟨x, ‖u‖⁻¹ • v⟩ : TangentBundle 𝓘(ℝ, E) M) = ‖u‖⁻¹ • chartDeriv E Θ x v := map_smul _ _ _
  rw [h2, h5, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg (inv_pos.2 hn0).le,
    smul_eq_mul] at h4
  have h6 : 0 < ‖u‖⁻¹ := inv_pos.2 hn0
  refine ⟨(mul_pos_iff_of_pos_left h6).1 h4.1, le_of_mul_le_mul_left ?_ h6⟩
  linarith [h4.2]

variable {τ} {Θ : OpenPartialHomeomorph M (ℝ × K)} {L : ℝ} {V : Opens M}

/-- **`‖k(y) - k(x)‖ ≤ L (t(y) - t(x))` when `x ≤_V y`**, `L` bounding the slope of the causal vectors of `V`. -/
theorem norm_sub_le_of_le (hΘ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) 1 Θ Θ.source) (hV : (V : Set M) ⊆ Θ.source)
    (hL : ∀ x ∈ V, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      0 < (chartDeriv E Θ x v).1 ∧ ‖(chartDeriv E Θ x v).2‖ ≤ L * (chartDeriv E Θ x v).1) {x y : M}
    (h : τ.causality.le V x y) : ‖(Θ y).2 - (Θ x).2‖ ≤ L * ((Θ y).1 - (Θ x).1) := by
  have hstep : ∀ {x y : M}, τ.CausalStep V x y → ‖(Θ y).2 - (Θ x).2‖ ≤ L * ((Θ y).1 - (Θ x).1) := by
    rintro x y ⟨γ, hγ⟩
    let w : ℝ → ℝ × K := fun t ↦ chartDeriv E Θ (γ t) (velocity (E := E) γ t)
    have hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ Θ (γ s)) (w t) (Icc 0 1) t := fun t ht ↦
      hasDerivWithinAt_comp_of_isArc (G := ℝ × K) hγ ht (((hΘ _ (hV (hγ.mem t ht))).contMDiffAt
        (Θ.open_source.mem_nhds (hV (hγ.mem t ht)))).mdifferentiableAt one_ne_zero).hasMFDerivAt
    have hc : ContinuousOn (fun s ↦ Θ (γ s)) (Icc 0 1) := fun t ht ↦ (hw t ht).continuousWithinAt
    have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ Θ (γ s)) (w t) (Ici t) t := fun t ht ↦
      (hw t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
      (f := fun t ↦ (Θ (γ t)).2 - (Θ (γ 0)).2) (f' := fun t ↦ (w t).2)
      (B := fun t ↦ L * ((Θ (γ t)).1 - (Θ (γ 0)).1)) (B' := fun t ↦ L * (w t).1)
      ((continuous_snd.comp_continuousOn hc).sub continuousOn_const)
      (fun t ht ↦ ((hasFDerivAt_snd (𝕜 := ℝ) (p := Θ (γ t))).comp_hasDerivWithinAt t
        (hder t ht)).sub_const _)
      (by simp) (continuousOn_const.mul ((continuous_fst.comp_continuousOn hc).sub continuousOn_const))
      (fun t ht ↦ (((hasFDerivAt_fst (𝕜 := ℝ) (p := Θ (γ t))).comp_hasDerivWithinAt t
        (hder t ht)).sub_const _).const_mul L)
      (fun t ht ↦ (hL _ (hγ.mem t (Ico_subset_Icc_self ht)) _
        (hγ.velocity t (Ico_subset_Icc_self ht))).2) (right_mem_Icc.2 zero_le_one)
    simpa only [hγ.source, hγ.target] using key
  rcases h with ⟨rfl, -⟩ | h
  · simp
  · induction h with
    | single h => exact hstep h
    | @tail b c _ h ih =>
      have h1 := hstep h
      have h2 := norm_sub_le_norm_sub_add_norm_sub (Θ c).2 (Θ b).2 (Θ x).2
      linarith

/-- `t` increases along `≪_V`. -/
theorem fst_lt_of_lt (hΘ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) 1 Θ Θ.source) (hV : (V : Set M) ⊆ Θ.source)
    (hL : ∀ x ∈ V, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v → 0 < (chartDeriv E Θ x v).1) {x y : M}
    (h : τ.causality.lt V x y) : (Θ x).1 < (Θ y).1 := by
  have hd : ∀ x ∈ V, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ (Θ x).1) x
      ((ContinuousLinearMap.fst ℝ ℝ K).comp (chartDeriv E Θ x)) := fun x hx ↦
    (hasFDerivAt_fst (𝕜 := ℝ) (p := Θ x)).hasMFDerivAt.comp x (((hΘ _ (hV hx)).contMDiffAt
      (Θ.open_source.mem_nhds (hV hx))).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hstep : ∀ {x y : M}, τ.TimelikeStep V x y → (Θ x).1 < (Θ y).1 := by
    rintro x y ⟨γ, hγ⟩
    refine IsArc.lt_of_mfderiv_pos (f := fun x ↦ (Θ x).1) (fun x hx ↦ (hd x hx).mdifferentiableAt)
      (fun x hx v hv ↦ ?_) hγ
    rw [(hd x hx).mfderiv]
    exact hL x hx v hv.isFutureCausal
  have h' : Relation.TransGen (τ.TimelikeStep V) x y := h
  clear h
  induction h' with
  | single h => exact hstep h
  | tail _ h ih => exact ih.trans (hstep h)

end TimeOrientation

/-! ### Curves with a bounded slope have end points -/

omit [NormedSpace ℝ K] in
/-- A curve `F = (t, k)` of `ℝ × K` with `‖k(s') - k(s)‖ ≤ L (t(s') - t(s))` for `s ≤ s'` and `t` bounded below has a past
end point. -/
theorem exists_isPastEnd_of_slope [CompleteSpace K] {I : Set ℝ} (hI : I.Nonempty) {F : ℝ → ℝ × K} {L : ℝ}
    (hL : 0 < L) (hF : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → ‖(F s').2 - (F s).2‖ ≤ L * ((F s').1 - (F s).1)) {a : ℝ}
    (ha : ∀ s ∈ I, a ≤ (F s).1) : ∃ p, IsPastEnd I F p := by
  haveI : Nonempty I := hI.to_subtype
  have hmono : Monotone fun s : I ↦ (F s).1 := fun s s' h ↦ by
    have h1 := (norm_nonneg _).trans (hF s s.2 s' s'.2 h)
    have := (mul_nonneg_iff_of_pos_left hL).1 h1
    change (F s).1 ≤ (F s').1
    linarith
  have hlim := tendsto_atBot_ciInf hmono ⟨a, by rintro _ ⟨s, rfl⟩; exact ha s s.2⟩
  set t₀ := ⨅ s : I, (F s).1
  have hcau : Cauchy (map (fun s : I ↦ (F s).2) atBot) := by
    refine _root_.Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    have h1 := hlim (_root_.Metric.ball_mem_nhds t₀ (show 0 < ε / (2 * L) by positivity))
    refine ⟨_, image_mem_map h1, ?_⟩
    have key : ∀ s s' : I, s ≤ s' → (F s).1 ∈ _root_.Metric.ball t₀ (ε / (2 * L)) →
        (F s').1 ∈ _root_.Metric.ball t₀ (ε / (2 * L)) → ‖(F s').2 - (F s).2‖ < ε := by
      intro s s' hss h2 h3
      rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt] at h2 h3
      refine (hF s s.2 s' s'.2 hss).trans_lt ?_
      have h4 : (F s').1 - (F s).1 < 2 * (ε / (2 * L)) := by linarith
      calc L * ((F s').1 - (F s).1) < L * (2 * (ε / (2 * L))) := by gcongr
        _ = ε := by field_simp
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    rcases le_total s s' with h | h
    · rw [dist_comm, dist_eq_norm]; exact key s s' h hs hs'
    · rw [dist_eq_norm]; exact key s' s h hs' hs
  obtain ⟨k₀, hk₀⟩ := CompleteSpace.complete hcau
  refine ⟨(t₀, k₀), fun O hO ↦ ?_⟩
  have h2 : Tendsto (fun s : I ↦ F s) atBot (𝓝 (t₀, k₀)) := hlim.prodMk_nhds hk₀
  obtain ⟨s, hs⟩ := mem_atBot_sets.1 (h2 hO)
  exact ⟨s, s.2, fun s' hs' h ↦ hs ⟨s', hs'⟩ h⟩

omit [NormedSpace ℝ K] in
/-- The future form: `t` bounded above. -/
theorem exists_isFutureEnd_of_slope [CompleteSpace K] {I : Set ℝ} (hI : I.Nonempty) {F : ℝ → ℝ × K} {L : ℝ}
    (hL : 0 < L) (hF : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → ‖(F s').2 - (F s).2‖ ≤ L * ((F s').1 - (F s).1)) {a : ℝ}
    (ha : ∀ s ∈ I, (F s).1 ≤ a) : ∃ p, IsFutureEnd I F p := by
  let σ : ℝ × K → ℝ × K := fun p ↦ (-p.1, p.2)
  have hσ : Continuous σ := by fun_prop
  obtain ⟨p, hp⟩ := exists_isPastEnd_of_slope (I := -I) hI.neg (F := fun s ↦ σ (F (-s))) hL
    (fun s hs s' hs' h ↦ by
      have h1 := hF (-s') hs' (-s) hs (by linarith)
      rw [norm_sub_rev] at h1
      change ‖(F (-s')).2 - (F (-s)).2‖ ≤ L * (-(F (-s')).1 - -(F (-s)).1)
      linarith) (a := -a) fun s hs ↦ neg_le_neg (ha _ hs)
  refine ⟨σ p, fun O hO ↦ ?_⟩
  obtain ⟨t, ht, h⟩ := hp (σ ⁻¹' O) (hσ.continuousAt.preimage_mem_nhds hO)
  refine ⟨-t, ht, fun s hs hst ↦ ?_⟩
  have h1 : σ (σ (F (- -s))) ∈ O := h (-s) (by simpa using hs) (by linarith)
  simpa [σ] using h1

/-! ### The double cone -/

section DoubleCone

variable {g : Metric E M} {τ : TimeOrientation g} {Θ : OpenPartialHomeomorph M (ℝ × K)} {L Λ ρ : ℝ} {V : Opens M}

omit [NormedSpace ℝ K] in
/-- `Λ |t| + ‖k‖` at a point between two others: at most its value at one of them. -/
theorem cone_le_max {a b z : ℝ × K} (hL : 0 < L) (hΛ : L ≤ Λ) (h1 : ‖z.2 - a.2‖ ≤ L * (z.1 - a.1))
    (h2 : ‖b.2 - z.2‖ ≤ L * (b.1 - z.1)) :
    Λ * |z.1| + ‖z.2‖ ≤ max (Λ * |a.1| + ‖a.2‖) (Λ * |b.1| + ‖b.2‖) := by
  have h3 : ‖z.2‖ ≤ ‖b.2‖ + ‖b.2 - z.2‖ := by
    have := norm_sub_le b.2 (b.2 - z.2); simpa using this
  have h4 : ‖z.2‖ ≤ ‖a.2‖ + ‖z.2 - a.2‖ := by
    have := norm_add_le a.2 (z.2 - a.2); simpa using this
  have h5 : 0 ≤ b.1 - z.1 := (mul_nonneg_iff_of_pos_left hL).1 ((norm_nonneg _).trans h2)
  have h6 : 0 ≤ z.1 - a.1 := (mul_nonneg_iff_of_pos_left hL).1 ((norm_nonneg _).trans h1)
  have h7 : L * (b.1 - z.1) ≤ Λ * (b.1 - z.1) := by gcongr
  have h8 : L * (z.1 - a.1) ≤ Λ * (z.1 - a.1) := by gcongr
  rcases le_total 0 z.1 with h | h
  · refine le_max_of_le_right ?_
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    linarith
  · refine le_max_of_le_left ?_
    rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]
    linarith

omit [NormedSpace ℝ K] in
/-- **`{t = 0}` is a Cauchy surface of the double cone**, for the timelike curves of class C^n: if the slope of the
causal vectors is at most `L ≤ Λ`, an inextendible curve with `t > 0` would have a past end point in the cone. -/
theorem isTimelikeCauchyOn_doubleCone [CompleteSpace K] {n : ℕ∞ω} (hn : n ≠ 0) (hL : 0 < L) (hΛ : L ≤ Λ)
    (hle : ∀ {x y : M}, τ.causality.le (doubleCone Θ Λ ρ) x y →
      ‖(Θ y).2 - (Θ x).2‖ ≤ L * ((Θ y).1 - (Θ x).1))
    (hlt : ∀ {x y : M}, τ.causality.lt (doubleCone Θ Λ ρ) x y → (Θ x).1 < (Θ y).1)
    (hc : {p : ℝ × K | Λ * |p.1| + ‖p.2‖ < ρ} ⊆ Θ.target) :
    τ.IsTimelikeCauchyOn n (doubleCone Θ Λ ρ) {x | x ∈ doubleCone Θ Λ ρ ∧ (Θ x).1 = 0} := by
  set D := doubleCone Θ Λ ρ with hD
  intro I c hI
  have hDs : ∀ s ∈ I, c s ∈ Θ.source ∧ Λ * |(Θ (c s)).1| + ‖(Θ (c s)).2‖ < ρ := fun s hs ↦ hI.mapsTo hs
  have h1 : ∀ s ∈ I, ∀ s' ∈ I, s < s' → (Θ (c s)).1 < (Θ (c s')).1 := fun s hs s' hs' h ↦
    hlt (hI.lt_of_lt hn hI.mapsTo hs hs' h)
  have h2 : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' →
      ‖(Θ (c s')).2 - (Θ (c s)).2‖ ≤ L * ((Θ (c s')).1 - (Θ (c s)).1) := fun s hs s' hs' h ↦ by
    rcases h.eq_or_lt with rfl | h
    · simp
    · exact hle (τ.causality.le_of_lt (hI.lt_of_lt hn hI.mapsTo hs hs' h))
  have hcont : ContinuousOn (fun s ↦ (Θ (c s)).1) I :=
    continuous_fst.comp_continuousOn (Θ.continuousOn.comp (hI.continuousOn hn) fun s hs ↦ (hDs s hs).1)
  -- an end point of `Θ ∘ c` in the cone is one of `c`
  have hpast : ∀ p : ℝ × K, Λ * |p.1| + ‖p.2‖ < ρ → ¬ IsPastEnd I (fun s ↦ Θ (c s)) p := fun p hp hE ↦ by
    have hpt := hc hp
    refine hI.not_isPastEnd (Θ.symm p) ⟨Θ.map_target hpt, ?_⟩ fun O hO ↦ ?_
    · rw [mem_preimage, Θ.right_inv hpt]; exact hp
    · obtain ⟨s, hs, h⟩ := hE _ ((Θ.continuousAt_symm hpt).preimage_mem_nhds hO)
      refine ⟨s, hs, fun s' hs' hss ↦ ?_⟩
      have := h s' hs' hss
      rwa [mem_preimage, Θ.left_inv (hDs s' hs').1] at this
  have hfut : ∀ p : ℝ × K, Λ * |p.1| + ‖p.2‖ < ρ → ¬ IsFutureEnd I (fun s ↦ Θ (c s)) p := fun p hp hE ↦ by
    have hpt := hc hp
    refine hI.not_isFutureEnd (Θ.symm p) ⟨Θ.map_target hpt, ?_⟩ fun O hO ↦ ?_
    · rw [mem_preimage, Θ.right_inv hpt]; exact hp
    · obtain ⟨s, hs, h⟩ := hE _ ((Θ.continuousAt_symm hpt).preimage_mem_nhds hO)
      refine ⟨s, hs, fun s' hs' hss ↦ ?_⟩
      have := h s' hs' hss
      rwa [mem_preimage, Θ.left_inv (hDs s' hs').1] at this
  obtain ⟨s₀, hs₀, h0⟩ : ∃ s ∈ I, (Θ (c s)).1 = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨s₀, hs₀⟩ := hI.nonempty
    have hsign : ∀ s ∈ I, 0 < (Θ (c s₀)).1 * (Θ (c s)).1 := fun s hs ↦ by
      by_contra hn'
      have h3 : (Θ (c s₀)).1 * (Θ (c s)).1 < 0 :=
        lt_of_le_of_ne (not_lt.1 hn') (mul_ne_zero (hno s₀ hs₀) (hno s hs))
      have hpre := hI.ordConnected.isPreconnected
      rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hs hs₀ hcont ⟨h5.le, h4.le⟩
        exact hno z hz hz0
      · obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hs₀ hs hcont ⟨h4.le, h5.le⟩
        exact hno z hz hz0
    have hf : Continuous fun p : ℝ × K ↦ Λ * |p.1| + ‖p.2‖ := by fun_prop
    rcases lt_or_gt_of_ne (hno s₀ hs₀) with hneg | hpos
    · -- `t < 0`: a future end point
      have hall : ∀ s ∈ I, (Θ (c s)).1 < 0 := fun s hs ↦ (neg_iff_neg_of_mul_pos (hsign s hs)).1 hneg
      obtain ⟨p, hp⟩ := exists_isFutureEnd_of_slope hI.nonempty (F := fun s ↦ Θ (c s)) hL h2
        (a := 0) fun s hs ↦ (hall s hs).le
      refine hfut p ?_ hp
      refine lt_of_le_of_lt ?_ (hDs s₀ hs₀).2
      by_contra hcon
      obtain ⟨s, hs, h3⟩ := hp _ ((isOpen_lt continuous_const hf).mem_nhds (not_le.1 hcon))
      have hm : max s s₀ ∈ I := by rcases max_choice s s₀ with h | h <;> rw [h] <;> assumption
      have h4 := h3 _ hm (le_max_left _ _)
      have h5 := h2 s₀ hs₀ _ hm (le_max_right _ _)
      have h6 := hall _ hm
      have h7 := (mul_nonneg_iff_of_pos_left hL).1 ((norm_nonneg _).trans h5)
      have h8 : ‖(Θ (c (max s s₀))).2‖ ≤ ‖(Θ (c s₀)).2‖ + ‖(Θ (c (max s s₀))).2 - (Θ (c s₀)).2‖ := by
        have := norm_add_le (Θ (c s₀)).2 ((Θ (c (max s s₀))).2 - (Θ (c s₀)).2); simpa using this
      have h9 : L * ((Θ (c (max s s₀))).1 - (Θ (c s₀)).1) ≤ Λ * ((Θ (c (max s s₀))).1 - (Θ (c s₀)).1) := by
        gcongr
      rw [mem_setOf_eq, abs_of_neg hneg, abs_of_neg h6] at h4
      linarith
    · -- `t > 0`: a past end point
      have hall : ∀ s ∈ I, 0 < (Θ (c s)).1 := fun s hs ↦ (pos_iff_pos_of_mul_pos (hsign s hs)).1 hpos
      obtain ⟨p, hp⟩ := exists_isPastEnd_of_slope hI.nonempty (F := fun s ↦ Θ (c s)) hL h2
        (a := 0) fun s hs ↦ (hall s hs).le
      refine hpast p ?_ hp
      refine lt_of_le_of_lt ?_ (hDs s₀ hs₀).2
      by_contra hcon
      obtain ⟨s, hs, h3⟩ := hp _ ((isOpen_lt continuous_const hf).mem_nhds (not_le.1 hcon))
      have hm : min s s₀ ∈ I := by rcases min_choice s s₀ with h | h <;> rw [h] <;> assumption
      have h4 := h3 _ hm (min_le_left _ _)
      have h5 := h2 _ hm s₀ hs₀ (min_le_right _ _)
      have h6 := hall _ hm
      have h7 := (mul_nonneg_iff_of_pos_left hL).1 ((norm_nonneg _).trans h5)
      have h8 : ‖(Θ (c (min s s₀))).2‖ ≤ ‖(Θ (c s₀)).2‖ + ‖(Θ (c s₀)).2 - (Θ (c (min s s₀))).2‖ := by
        have := norm_sub_le (Θ (c s₀)).2 ((Θ (c s₀)).2 - (Θ (c (min s s₀))).2); simpa using this
      have h9 : L * ((Θ (c s₀)).1 - (Θ (c (min s s₀))).1) ≤ Λ * ((Θ (c s₀)).1 - (Θ (c (min s s₀))).1) := by
        gcongr
      rw [mem_setOf_eq, abs_of_pos hpos, abs_of_pos h6] at h4
      linarith
  refine ⟨c s₀, ⟨mem_image_of_mem c hs₀, hI.mapsTo hs₀, h0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, -, h3⟩
  rcases lt_trichotomy s s₀ with h | h | h
  · exact absurd (h1 s hs s₀ hs₀ h) (by rw [h3, h0]; exact lt_irrefl _)
  · rw [h]
  · exact absurd (h1 s₀ hs₀ s hs h) (by rw [h3, h0]; exact lt_irrefl _)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ K] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- **Small developments of a piece of a spacelike slice.** `Θ = (t, k)` is a C¹ chart at `x₀` with `Θ x₀ = 0` and
`dt > 0` on the future causal vectors at `x₀`. For `Λ ≥ Λ₀` and `0 < ρ ≤ ρ₀(Λ)` the double cone `{Λ |t| + ‖k‖ < ρ}` is in
a given neighbourhood of `x₀`, is globally hyperbolic, and `{t = 0}` is a Cauchy surface of it. -/
theorem exists_doubleCone (τ : TimeOrientation g) (hg : g.IsCkMetric 2) {x₀ : M} (hx₀ : x₀ ∈ Θ.source)
    (hΘ₀ : Θ x₀ = 0) (hΘ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) 1 Θ Θ.source)
    (hpos : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, τ.IsFutureCausal v → 0 < (chartDeriv E Θ x₀ v).1)
    {N : Set M} (hN : N ∈ 𝓝 x₀) :
    ∃ Λ₀ > 0, ∀ Λ ≥ Λ₀, ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      (doubleCone Θ Λ ρ : Set M) ⊆ N ∧ {p : ℝ × K | Λ * |p.1| + ‖p.2‖ < ρ} ⊆ Θ.target ∧
      τ.causality.GloballyHyperbolicOn (doubleCone Θ Λ ρ) ∧
      ∀ n : ℕ∞ω, n ≠ 0 → τ.IsTimelikeCauchyOn n (doubleCone Θ Λ ρ)
        {x | x ∈ doubleCone Θ Λ ρ ∧ (Θ x).1 = 0} := by
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨L, hL, h1⟩ := τ.exists_slope hx₀ hΘ hpos
  obtain ⟨V, hxV, -, hVN, -, -, hVG⟩ := Metric.exists_isConvexNormal_globallyHyperbolic (m := 1) one_ne_zero
    (n := 2) (k := 3) (by norm_num) (by norm_num) hg τ x₀
    (inter_mem hN (inter_mem h1 (Θ.open_source.mem_nhds hx₀)))
  have hVN : (V : Set M) ⊆ _ := subset_closure.trans hVN
  have hVs : (V : Set M) ⊆ Θ.source := fun x hx ↦ (hVN hx).2.2
  have hVG' := τ.globallyHyperbolicOn_of_restrict hVG
  have hle : ∀ {x y : M}, τ.causality.le V x y → ‖(Θ y).2 - (Θ x).2‖ ≤ L * ((Θ y).1 - (Θ x).1) := fun h ↦
    TimeOrientation.norm_sub_le_of_le hΘ hVs (fun x hx ↦ (hVN hx).2.1) h
  have hlt : ∀ {x y : M}, τ.causality.lt V x y → (Θ x).1 < (Θ y).1 := fun h ↦
    TimeOrientation.fst_lt_of_lt hΘ hVs (fun x hx v hv ↦ ((hVN hx).2.1 v hv).1) h
  -- a ball of the target
  have h2 : Θ.target ∩ Θ.symm ⁻¹' V ∈ 𝓝 (0 : ℝ × K) := by
    have h3 : (0 : ℝ × K) ∈ Θ.target := hΘ₀ ▸ Θ.map_source hx₀
    refine inter_mem (Θ.open_target.mem_nhds h3) ((Θ.continuousAt_symm h3).preimage_mem_nhds ?_)
    rw [← hΘ₀, Θ.left_inv hx₀]; exact V.isOpen.mem_nhds hxV
  obtain ⟨r, hr, hrV⟩ := _root_.Metric.mem_nhds_iff.1 h2
  refine ⟨L, hL, fun Λ hΛ ↦ ?_⟩
  have hΛ0 : 0 < Λ := hL.trans_le hΛ
  refine ⟨min r (Λ * r), lt_min hr (by positivity), fun ρ hρ hρr ↦ ?_⟩
  have hball : {p : ℝ × K | Λ * |p.1| + ‖p.2‖ < ρ} ⊆ _root_.Metric.ball 0 r := fun p hp ↦ by
    have h3 : Λ * |p.1| + ‖p.2‖ < ρ := hp
    have h4 := norm_nonneg p.2
    have h5 : 0 ≤ Λ * |p.1| := by positivity
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    refine ⟨?_, by linarith [hρr.trans (min_le_left _ _)]⟩
    have h6 : Λ * |p.1| < Λ * r := by linarith [hρr.trans (min_le_right _ _)]
    exact lt_of_mul_lt_mul_left h6 hΛ0.le
  have hDV : doubleCone Θ Λ ρ ≤ V := fun x hx ↦ by
    have h3 := (hrV (hball hx.2)).2
    rwa [mem_preimage, Θ.left_inv hx.1] at h3
  refine ⟨fun x hx ↦ (hVN (hDV hx)).1, fun p hp ↦ (hrV (hball hp)).1, ?_, fun n hn ↦
    isTimelikeCauchyOn_doubleCone hn hL hΛ (fun h ↦ hle (τ.causality.le_mono hDV h))
      (fun h ↦ hlt (τ.causality.lt_mono hDV h)) fun p hp ↦ (hrV (hball hp)).1⟩
  refine Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn ?_ hVG'
    ⟨hDV, fun a ha b hb z hz ↦ ?_⟩
  · exact Causal.Causality.CausallyArcConnectedOn.mono τ.causality_causallyArcConnected le_top
  · obtain ⟨h3, h4⟩ := Causal.Causality.mem_diamond.1 hz
    exact ⟨hVs (τ.causality.le_mem_right h3), (cone_le_max hL hΛ (hle h3) (hle h4)).trans_lt
      (max_lt ha.2 hb.2)⟩

end DoubleCone

end Lorentz
