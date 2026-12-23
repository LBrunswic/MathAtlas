import Lorentz.PrecompactDiameter.Slice

/-!
# The global chart `χ₁⁻¹` of `N`

Programme target T-loc-c0-spacelike-diameter (`programme/roadmap.toml`; layer 3, model C0). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, Theorem 5.7, `:1241–1245`, and its proof, `:1249–1421`. Line numbers refer to this file.
**No label is marked.** Step 1, `:1264–1285`.

* `innerTimes`: the interval `I_{ψ(y), N}`. `innerDomain`: `D_{ψ,1}`, open (`isOpen_innerDomain`).
* `exists_flowParam_eq`, `injOn_flowParam`: `χ₁` is onto `N` and injective. **`IsPrecompactSlice.exists_chart`**: it is a diffeomorphism.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| those of Theorem 5.7 | ✓ `IsPrecompactSlice` |
| a flow of a future-directed timelike field `T` | ✓ carried |

## SCOPE (disclosed)

* The injectivity uses that `Σ` is achronal in `N`, and no closed timelike curve.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {d : ℕ}
  {T : ∀ x : M, TangentSpace 𝓘(ℝ, E) x} {I : M → Set ℝ} {Φ : ℝ → M → M} {N : Opens M} {ψ : EuclideanSpace ℝ (Fin d) → M}

/-- **The interval `I_{ψ(y), N}`** (`:1258`): the times `s` such that the flow line of `ψ(y)` is in `N` from `0` to `s`. -/
def innerTimes (I : M → Set ℝ) (Φ : ℝ → M → M) (N : Opens M) (ψ : EuclideanSpace ℝ (Fin d) → M) (y : EuclideanSpace ℝ (Fin d)) : Set ℝ :=
  {s | ∀ r ∈ uIcc 0 s, r ∈ I (ψ y) ∧ Φ r (ψ y) ∈ N}

/-- **The domain `D_{ψ,1}`** (`:1264`). -/
def innerDomain (I : M → Set ℝ) (Φ : ℝ → M → M) (N : Opens M) (ψ : EuclideanSpace ℝ (Fin d) → M) : Set (CoordSpace d) :=
  {x | spacePart d x ∈ _root_.Metric.ball 0 1 ∧ x 0 ∈ innerTimes I Φ N ψ (spacePart d x)}

theorem mem_innerDomain {s : ℝ} {y : EuclideanSpace ℝ (Fin d)} : (flowPoint s y : CoordSpace d) ∈ innerDomain I Φ N ψ ↔ y ∈ _root_.Metric.ball 0 1 ∧ s ∈ innerTimes I Φ N ψ y := by
  change spacePart d (flowPoint s y) ∈ _ ∧ s ∈ innerTimes I Φ N ψ (spacePart d (flowPoint s y)) ↔ _
  rw [spacePart_flowPoint]

theorem innerTimes_eq (y : EuclideanSpace ℝ (Fin d)) : innerTimes I Φ N ψ y = ordConnectedComponent (I (ψ y) ∩ (fun s ↦ Φ s (ψ y)) ⁻¹' N) 0 := rfl

theorem ordConnected_innerTimes (y : EuclideanSpace ℝ (Fin d)) : (innerTimes I Φ N ψ y).OrdConnected := by
  rw [innerTimes_eq]; infer_instance

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  (h : IsPrecompactSlice τ N ψ) (hΦ : IsMaximalFlow T I Φ) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun x ↦ (⟨x, T x⟩ : TangentBundle 𝓘(ℝ, E) M)))
  (hF : ∀ x, τ.IsFutureTimelike (T x))

namespace IsPrecompactSlice

include h in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem mem_of_ball {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) : ψ y ∈ N := h.subset (mem_image_of_mem ψ hy)

include h hΦ in
omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] in
theorem zero_mem_innerTimes {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) : (0 : ℝ) ∈ innerTimes I Φ N ψ y := fun r hr ↦ by
  rw [uIcc_self, mem_singleton_iff] at hr
  rw [hr, hΦ.zero]
  exact ⟨hΦ.zero_mem _, h.mem_of_ball hy⟩

include h hΦ hT hF

/-- The flow lines of the points of `Σ` in `N`, over `I_{ψ(y), N}`, are inextendible timelike curves of `N`. -/
theorem isInextendibleTimelike {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    τ.IsInextendibleTimelike ∞ N (innerTimes I Φ N ψ y) (fun s ↦ Φ s (ψ y)) := by
  rw [innerTimes_eq]
  exact ((hΦ.line (ψ y)).isInextendibleTimelike hT hF).component (by simp) le_top (hΦ.zero_mem _) (by rw [hΦ.zero]; exact h.mem_of_ball hy)

/-- **`χ₁` is onto `N`** (`:1271`). -/
theorem exists_flowParam_eq {p : M} (hp : p ∈ N) : ∃ x ∈ innerDomain I Φ N ψ, flowParam Φ ψ x = p := by
  have h1 := ((hΦ.line p).isInextendibleTimelike hT hF).component (U := N) (by simp) le_top (hΦ.zero_mem p) (by rw [hΦ.zero]; exact hp)
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, y, hy, hyt⟩, -⟩ := h.cauchy _ _ h1
  have ht : ∀ r ∈ uIcc 0 t, r ∈ I p ∧ Φ r p ∈ N := ht
  have htI := (ht t right_mem_uIcc).1
  refine ⟨flowPoint (-t) y, mem_innerDomain.2 ⟨hy, fun r hr ↦ ?_⟩, ?_⟩
  · have h2 : t + r ∈ uIcc 0 t := by
      rw [mem_uIcc] at hr ⊢
      rcases hr with hr | hr
      · exact .inr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      · exact .inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨h3, h4⟩ := hΦ.add htI (ht _ h2).1
    rw [hyt]
    exact ⟨h3, by rw [h4]; exact (ht _ h2).2⟩
  · rw [flowParam_flowPoint, hyt]
    exact (hΦ.neg_apply htI).2

omit [T2Space M] in
/-- **`χ₁` is injective** (`:1273`): two points of `Σ` on the same flow line in `N` are the same, at the same time, since `Σ` is achronal in `N`. -/
theorem injOn_flowParam : InjOn (flowParam Φ ψ) (innerDomain I Φ N ψ) := by
  intro x hx x' hx' he
  obtain ⟨hy, hs⟩ := hx
  obtain ⟨hy', hs'⟩ := hx'
  set y := spacePart d x with hyd
  set y' := spacePart d x' with hyd'
  set s := x 0 with hsd
  set s' := x' 0 with hsd'
  have he : Φ s (ψ y) = Φ s' (ψ y') := he
  obtain ⟨b1, b2⟩ := hΦ.neg_apply (hs' s' right_mem_uIcc).1
  have hsI := (hs s right_mem_uIcc).1
  -- the flow line from `ψ(y)` to `ψ(y')`
  have hgo : ∀ u ∈ uIcc 0 (-s'), s + u ∈ I (ψ y) ∧ Φ (s + u) (ψ y) = Φ (s' + u) (ψ y') ∧ Φ (s + u) (ψ y) ∈ N := fun u hu ↦ by
    have h2 : s' + u ∈ uIcc 0 s' := by
      rw [mem_uIcc] at hu ⊢
      rcases hu with hr | hr
      · exact .inr ⟨by linarith [hr.2], by linarith [hr.1]⟩
      · exact .inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨h3, h4⟩ := hs' _ h2
    obtain ⟨h5, h6⟩ := hΦ.add (hs' s' right_mem_uIcc).1 h3
    rw [← he] at h5 h6
    have h7 := hΦ.mem_of_mem hsI h5
    have h8 := (hΦ.add hsI h7).2.symm.trans h6
    exact ⟨h7, h8, by rw [h8]; exact h4⟩
  have hend : Φ (s - s') (ψ y) = ψ y' := by
    have h1 := (hgo (-s') right_mem_uIcc).2.1
    rwa [add_neg_cancel, hΦ.zero, ← sub_eq_add_neg] at h1
  have hall : ∀ r ∈ uIcc 0 (s - s'), r ∈ I (ψ y) ∧ Φ r (ψ y) ∈ N := fun r hr ↦ by
    rcases uIcc_subset_uIcc_union_uIcc (b := s) hr with hr | hr
    · exact hs r hr
    · have h1 : r - s ∈ uIcc 0 (-s') := by
        rw [mem_uIcc] at hr ⊢
        rcases hr with hr | hr
        · exact .inl ⟨by linarith [hr.1], by linarith [hr.2]⟩
        · exact .inr ⟨by linarith [hr.1], by linarith [hr.2]⟩
      obtain ⟨h2, -, h3⟩ := hgo _ h1
      rw [add_sub_cancel] at h2 h3
      exact ⟨h2, h3⟩
  have hss : s = s' := by
    rcases lt_trichotomy s s' with h1 | h1 | h1
    · exfalso
      have h2 := hΦ.lt hT hF (hall _ right_mem_uIcc).1 (hΦ.zero_mem _) (by linarith : s - s' < 0) fun r hr ↦ (hall r (by rw [uIcc_of_ge (by linarith)]; exact hr)).2
      rw [hend, hΦ.zero] at h2
      exact h.achronal _ (mem_image_of_mem ψ hy') _ (mem_image_of_mem ψ hy) h2
    · exact h1
    · exfalso
      have h2 := hΦ.lt hT hF (hΦ.zero_mem _) (hall _ right_mem_uIcc).1 (by linarith : 0 < s - s') fun r hr ↦ (hall r (by rw [uIcc_of_le (by linarith)]; exact hr)).2
      rw [hend, hΦ.zero] at h2
      exact h.achronal _ (mem_image_of_mem ψ hy) _ (mem_image_of_mem ψ hy') h2
  have hyy : y = y' := by
    rw [hss, sub_self, hΦ.zero] at hend
    exact h.embedding.injOn (_root_.Metric.ball_subset_ball (by norm_num) hy) (_root_.Metric.ball_subset_ball (by norm_num) hy') hend
  rw [← flowPoint_spacePart x, ← flowPoint_spacePart x']
  change flowPoint s y = flowPoint s' y'
  rw [hss, hyy]

omit [T2Space M] in
/-- `χ₂` is smooth with an injective differential at the points `(s, y)`, `|y| ≤ 1`. -/
theorem flowParam_props {x : CoordSpace d} (hx : spacePart d x ∈ _root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (hxI : x 0 ∈ I (ψ (spacePart d x))) :
    (∀ᶠ z in 𝓝 x, z 0 ∈ I (ψ (spacePart d z))) ∧ ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (flowParam Φ ψ) x ∧
      Injective (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x) := by
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  have hy2 := _root_.Metric.closedBall_subset_ball (show (1 : ℝ) < 2 by norm_num) hx
  have hψ := h.embedding.contMDiffAt hy2
  obtain ⟨h1, h2⟩ := hΦ.contMDiffAt_flowParam hT h0 hψ hxI
  refine ⟨h1, h2, ?_⟩
  have h3 := hΦ.injective_mfderiv_flowParam hT h0 hψ hxI (h.embedding.mfderiv_injective _ hy2) fun v ↦ h.ne_of_isTimelike hx (hF _).1 v
  rwa [flowPoint_spacePart] at h3

omit [T2Space M] in
theorem isOpen_innerDomain : IsOpen (innerDomain I Φ N ψ) := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
  have hb : ∀ᶠ z in 𝓝 x, spacePart d z ∈ _root_.Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    (spacePart d).continuous.continuousAt.eventually (_root_.Metric.isOpen_ball.mem_nhds hx.1)
  have hm : Continuous fun p : CoordSpace d × ℝ ↦ (flowPoint (p.2 * p.1 0) (spacePart d p.1) : CoordSpace d) := by
    have h1 := (continuous_flowPoint₂ (d := d)).comp ((by fun_prop : Continuous fun p : CoordSpace d × ℝ ↦ p.2 * p.1 0).prodMk ((spacePart d).continuous.comp continuous_fst))
    exact h1
  have key : ∀ᶠ z in 𝓝 x, ∀ θ ∈ Icc (0 : ℝ) 1, θ * z 0 ∈ I (ψ (spacePart d z)) ∧ Φ (θ * z 0) (ψ (spacePart d z)) ∈ N := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ ↦ ?_
    have hr : θ * x 0 ∈ uIcc 0 (x 0) := by
      rw [mem_uIcc]
      rcases le_total 0 (x 0) with h' | h'
      · exact .inl ⟨mul_nonneg hθ.1 h', by nlinarith [hθ.2]⟩
      · exact .inr ⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩
    obtain ⟨h1, h2⟩ := hx.2 _ hr
    set x₁ : CoordSpace d := flowPoint (θ * x 0) (spacePart d x) with hx₁
    have e1 : spacePart d x₁ = spacePart d x := spacePart_flowPoint _ _
    obtain ⟨h3, h4, -⟩ := h.flowParam_props hΦ hT hF (x := x₁) (by rw [e1]; exact _root_.Metric.ball_subset_closedBall hx.1) (by rw [e1]; exact h1)
    have h5 : ∀ᶠ z in 𝓝 x₁, flowParam Φ ψ z ∈ N := h4.continuousAt.eventually (N.isOpen.mem_nhds (by rw [hx₁, flowParam_flowPoint]; exact h2))
    have h6 := hm.continuousAt (x := (x, θ)) |>.eventually (h3.and h5)
    filter_upwards [h6] with p hp
    obtain ⟨h7, h8⟩ := hp
    rw [spacePart_flowPoint] at h7
    rw [flowParam_flowPoint] at h8
    exact ⟨h7, h8⟩
  filter_upwards [hb, key] with z hz1 hz2
  refine ⟨hz1, fun r hr ↦ ?_⟩
  by_cases h0 : z 0 = 0
  · rw [h0, uIcc_self, mem_singleton_iff] at hr
    have := hz2 0 (by simp)
    rwa [zero_mul, ← hr] at this
  · have h1 : r / z 0 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_uIcc] at hr
      rcases lt_or_gt_of_ne h0 with h' | h'
      · rcases hr with hr | hr
        · linarith [hr.1, hr.2]
        · exact ⟨div_nonneg_of_nonpos hr.2 h'.le, (div_le_one_of_neg h').2 hr.1⟩
      · rcases hr with hr | hr
        · exact ⟨div_nonneg hr.1 h'.le, (div_le_one h').2 hr.2⟩
        · linarith [hr.1, hr.2]
    have := hz2 _ h1
    rwa [div_mul_cancel₀ _ h0] at this

/-- **`χ₁ : D_{ψ,1} → N` is a diffeomorphism** (`:1264–1285`): there is a chart of `M` with domain `N` and image `D_{ψ,1}`, whose inverse is `(s, y) ↦ Φ_s(ψ(y))`. -/
theorem exists_chart (hd : finrank ℝ E = d + 1) : ∃ χ : OpenPartialHomeomorph M (CoordSpace d), χ.source = N ∧ χ.target = innerDomain I Φ N ψ ∧ (∀ x, χ.symm x = flowParam Φ ψ x) ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ χ χ.source ∧ ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ χ.symm χ.target := by
  set D := innerDomain I Φ N ψ with hD
  have hDo : IsOpen D := h.isOpen_innerDomain hΦ hT hF
  have hinj : InjOn (flowParam Φ ψ) D := h.injOn_flowParam hΦ hT hF
  have hprop : ∀ x ∈ D, ContMDiffAt 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ (flowParam Φ ψ) x ∧ Injective (mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) (flowParam Φ ψ) x) := fun x hx ↦
    (h.flowParam_props hΦ hT hF (_root_.Metric.ball_subset_closedBall hx.1) (hx.2 _ right_mem_uIcc).1).2
  have hbij : BijOn (flowParam Φ ψ) D N := ⟨fun x hx ↦ (hx.2 _ right_mem_uIcc).2, hinj, fun p hp ↦ h.exists_flowParam_eq hΦ hT hF hp⟩
  -- a local inverse with values in `D`
  have hloc : ∀ x ∈ D, ∃ s : M → CoordSpace d, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ s (flowParam Φ ψ x) ∧ s (flowParam Φ ψ x) = x ∧
      ∀ᶠ q in 𝓝 (flowParam Φ ψ x), flowParam Φ ψ (s q) = q ∧ s q ∈ D := fun x hx ↦ by
    obtain ⟨s, h1, h2, h3, -⟩ := exists_local_inverse hd (hprop x hx).1 (hprop x hx).2
    exact ⟨s, h1, h2, h3.and (h1.continuousAt.eventually (hDo.mem_nhds (by rwa [h2])))⟩
  let e : PartialEquiv (CoordSpace d) M := hbij.toPartialEquiv
  have hopen : IsOpenMap (e.source.restrict e) := by
    refine isOpenMap_iff_nhds_le.2 fun x ↦ ?_
    obtain ⟨s, h1, h2, h3⟩ := hloc x.1 x.2
    intro U hU
    rw [mem_map] at hU
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
    have h4 : ∀ᶠ q in 𝓝 (flowParam Φ ψ x.1), s q ∈ V := h1.continuousAt.eventually (by rwa [h2])
    change U ∈ 𝓝 (flowParam Φ ψ x.1)
    filter_upwards [h3, h4] with q hq hq'
    have h5 : (⟨s q, hq.2⟩ : e.source) ∈ (e.source.restrict e) ⁻¹' U := hVU hq'
    have h6 : flowParam Φ ψ (s q) ∈ U := h5
    rwa [hq.1] at h6
  let Ψ : OpenPartialHomeomorph (CoordSpace d) M := OpenPartialHomeomorph.ofContinuousOpenRestrict e (fun x hx ↦ (hprop x hx).1.continuousAt.continuousWithinAt) hopen hDo
  refine ⟨Ψ.symm, rfl, rfl, fun x ↦ rfl, fun p hp ↦ ?_, fun x hx ↦ (hprop x hx).1.contMDiffWithinAt⟩
  obtain ⟨x, hx, rfl⟩ := h.exists_flowParam_eq hΦ hT hF (show p ∈ N from hp)
  obtain ⟨s, h1, h2, h3⟩ := hloc x hx
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h3] with q hq
  have h4 : Ψ.symm (Ψ (s q)) = s q := Ψ.left_inv hq.2
  rwa [show Ψ (s q) = q from hq.1] at h4

end IsPrecompactSlice

end Lorentz
