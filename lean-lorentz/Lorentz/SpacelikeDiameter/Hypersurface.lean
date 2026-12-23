import Lorentz.SpacelikeDiameter.Field
import Lorentz.VacuumRestart.Foot

/-!
# Cauchy hypersurfaces of a continuous metric: achronal, no timelike tangent vector, locally graphs over a chart, connected

Target T-loc-spacelike-diameter-finite (`programme/roadmap.toml`; layer 3, model C0). No label is marked. Facts on the Cauchy hypersurfaces of
Definition 2.12 of Sbierski, arXiv 1507.00601, `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, that his § 5 uses:

* `IsMetOnce.not_lt`: no two points of a set met once by every inextendible timelike curve are joined by a timelike curve.
* `IsCauchyHypersurface.val_mfderiv_nonneg`: « the tangent plane of a smooth Cauchy hypersurface cannot contain timelike vectors » (`:1179`, footnote;
  `:1119`).
* `IsCauchyHypersurface.exists_section`: near each of its points a Cauchy hypersurface is a smooth graph over the space coordinates of a chart whose
  `∂/∂x₀` is timelike (`:1172–1180`).
* `IsCauchyHypersurface.preconnectedSpace`: a Cauchy hypersurface of a connected spacetime is connected. The paper uses it without proof (`:1158`).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| continuous metric, time-oriented | ✓ carried |
| smooth, Hausdorff, second countable, of dimension at least 2 (`:228`) | ✓ carried; ⚠ weakened: σ-compact in place of second countable |
| `Σ` a smooth embedded hypersurface met exactly once by every inextendible timelike curve | ✓ carried, `IsCauchyHypersurface`, null tangent vectors allowed |
| `N` connected | ✓ carried in `preconnectedSpace` only |

## SCOPE (disclosed)

* That a Cauchy hypersurface is closed, or that `N` is `ℝ × Σ`, is not proved here.
* `preconnectedSpace` is for the notion of Definition 2.12, by timelike curves, which asks less of `Σ` than ETT's; so it holds for ETT's.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ## 1. Achronal -/

namespace TimeOrientation

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}

/-- **A timelike curve over a segment lies on an inextendible timelike curve**, for a continuous metric. (For a C² metric:
`IsPiecewiseTimelike.exists_prolongation`.) -/
theorem IsPiecewiseTimelike.exists_prolongation_of_continuous [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    [SigmaCompactSpace M] {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : τ.IsPiecewiseTimelike ∞ (Icc a b) c) :
    ∃ I f, τ.IsInextendibleTimelike ∞ ⊤ I f ∧ Icc a b ⊆ I ∧ EqOn f c (Icc a b) := by
  have hm0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨I₁, c₁, h₁, h01, hx⟩ := exists_isInextendibleTimelike_through_of_continuous τ (c a)
  obtain ⟨I₄, c₄, h₄, h04, hz⟩ := exists_isInextendibleTimelike_through_of_continuous τ (c b)
  -- the past half of the first, its last time moved to `a`
  set P : Set ℝ := (fun s ↦ s + -a) ⁻¹' (I₁ ∩ Iic 0) with hP
  have hP' : ∀ s, s ∈ P ↔ s + -a ∈ I₁ ∧ s ≤ a := fun s ↦ by
    simp only [hP, mem_preimage, mem_inter_iff, mem_Iic]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hPc : τ.IsPiecewiseTimelike ∞ P (fun s ↦ c₁ (s + -a)) :=
    (h₁.toIsPiecewiseTimelike.mono inter_subset_left (h₁.ordConnected.inter ordConnected_Iic)).comp_add hm0 (-a)
  have hPa : a ∈ P := (hP' a).2 ⟨by simpa using h01, le_rfl⟩
  have hG : IsGreatest P a := ⟨hPa, fun s hs ↦ ((hP' s).1 hs).2⟩
  obtain ⟨d, hd, hd1, hd2, -⟩ := hPc.exists_glue hm0 hc hG (isLeast_Icc hab) (by simpa using hx)
  simp only [sub_self, add_zero, preimage_id'] at hd hd2
  have hG' : IsGreatest (P ∪ Icc a b) b := ⟨.inr (right_mem_Icc.2 hab), by
    rintro s (hs | hs)
    exacts [(hG.2 hs).trans hab, hs.2]⟩
  -- the future half of the second
  have hL₄ : IsLeast (I₄ ∩ Ici 0) (0 : ℝ) := ⟨⟨h04, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := hd.exists_glue hm0 (h₄.toIsPiecewiseTimelike.mono inter_subset_left
    (h₄.ordConnected.inter ordConnected_Ici)) hG' hL₄ ((hd2 (right_mem_Icc.2 hab)).trans hz.symm)
  set Q : Set ℝ := (fun s ↦ s + (0 - b)) ⁻¹' (I₄ ∩ Ici 0) with hQ
  refine ⟨_, f, ⟨hf, ⟨a, .inl (.inl hPa)⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩,
    fun s hs ↦ .inl (.inr hs), fun s hs ↦ (hf1 (.inr hs)).trans (hd2 hs)⟩
  · have h1 := hq.of_tail (J := Q) subset_union_right hfL.1 (fun s hs hs' ↦ by
      rcases hs with hs | hs
      · rw [le_antisymm (hG'.2 hs) hs']; exact hfL.1
      · exact hs) hf2.symm
    refine h₄.not_isFutureEnd q trivial (IsFutureEnd.of_subset (J := I₄ ∩ Ici 0) (c' := c₄) ?_
      inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩) fun _ _ ↦ rfl)
    intro O hO
    obtain ⟨t, ht, h2⟩ := h1 O hO
    refine ⟨_, ht, fun s hs hts ↦ ?_⟩
    have h3 := h2 (s - (0 - b)) (by
      change s - (0 - b) + (0 - b) ∈ I₄ ∩ Ici 0
      rwa [sub_add_cancel]) (by simp only at hts; linarith)
    simpa only [sub_add_cancel] using h3
  · have h1 := hq.of_tail (J := P) (c' := fun s ↦ c₁ (s + -a)) (fun s hs ↦ .inl (.inl hs)) hPa
      (fun s hs hs' ↦ by
        rcases hs with (hs | hs) | hs
        · exact hs
        · rw [le_antisymm hs' hs.1]; exact hPa
        · rw [le_antisymm hs' (hab.trans (hfL.2 hs))]; exact hPa)
      fun s hs ↦ ((hf1 (.inl hs)).trans (hd1 hs)).symm
    refine h₁.not_isPastEnd q trivial (IsPastEnd.of_subset (J := I₁ ∩ Iic 0) (c' := c₁) ?_
      inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans hjs (show j ≤ (0 : ℝ) from hj.2)⟩) fun _ _ ↦ rfl)
    intro O hO
    obtain ⟨t, ht, h2⟩ := h1 O hO
    refine ⟨_, ht, fun s hs hts ↦ ?_⟩
    have h3 := h2 (s - -a) (by
      change s - -a + -a ∈ I₁ ∩ Iic 0
      rwa [sub_add_cancel]) (by simp only at hts; linarith)
    simpa only [sub_add_cancel] using h3

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M}

section

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A set met exactly once by every inextendible timelike curve is achronal**: no two of its points, equal or not, are joined
by a timelike curve. The metric is only continuous. -/
theorem IsMetOnce.not_lt {S : Set M} (hS : Preperfect S) (h : τ.IsMetOnce ∞ S) {x y : M} (hx : x ∈ S) (hy : y ∈ S) :
    ¬ τ.causality.lt ⊤ x y := by
  intro hxy
  have hm0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨c, hc, -, h0, h1⟩ := (causality_lt_iff_exists_curveOn_Icc hm0 zero_lt_one).1 hxy
  obtain ⟨I, f, hf, hI, hfc⟩ := hc.exists_prolongation_of_continuous zero_le_one
  have hC := (isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) hS).1 h
  obtain ⟨s, -, hu⟩ := hC.existsUnique_time hm0 hS hf
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h2 := hu 0 ⟨hI e0, by rw [hfc e0, h0]; exact hx⟩
  have h3 := hu 1 ⟨hI e1, by rw [hfc e1, h1]; exact hy⟩
  exact zero_ne_one (h2.trans h3.symm)

/-- **« The tangent plane of a smooth Cauchy hypersurface cannot contain timelike vectors »** (Sbierski 1507.00601, `:1179`, footnote;
used in Definition 5.1, `:1119`, to say that lengths are well defined). -/
theorem IsCauchyHypersurface.val_mfderiv_nonneg (hE : 2 ≤ finrank ℝ E) (h : τ.IsCauchyHypersurface F ι) (x : Sig)
    (v : TangentSpace 𝓘(ℝ, F) x) :
    0 ≤ g.val (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) := by
  by_contra hneg
  have hm0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI := h.isEmbeddedHypersurface.smooth
  have hS := h.isEmbeddedHypersurface.preperfect hE
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  -- a smooth curve of `Sig` with a given velocity
  have key : ∀ v : F, τ.IsFutureTimelike (x := ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) → False := by
    intro v hv
    set ψ := chartAt F x with hψ
    have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 Sig := IsManifold.chart_mem_maximalAtlas x
    have hxψ : x ∈ ψ.source := mem_chart_source F x
    set w : F := Metric.dchart ψ x v with hw
    let e : ℝ → Sig := fun s ↦ ψ.symm (ψ x + s • w)
    have he0 : e 0 = x := by simp [e, ψ.left_inv hxψ]
    have hO : IsOpen ((fun s : ℝ ↦ ψ x + s • w) ⁻¹' ψ.target) := ψ.open_target.preimage (by fun_prop)
    obtain ⟨ε, hε, hεO⟩ := _root_.Metric.isOpen_iff.1 hO 0 (by simpa using ψ.map_source hxψ)
    rw [Real.ball_eq_Ioo] at hεO
    have hsub : Icc 0 (ε / 2) ⊆ (fun s : ℝ ↦ ψ x + s • w) ⁻¹' ψ.target :=
      fun s hs ↦ hεO ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hesm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ e (Icc 0 (ε / 2)) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, F)) (x := x)).comp
        (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ ∞ fun s : ℝ ↦ ψ x + s • w)).contMDiffOn hsub
    have hcsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s ↦ ι (e s)) (Icc 0 (ε / 2)) :=
      h.isEmbeddedHypersurface.contMDiff.comp_contMDiffOn hesm
    have hε2 : 0 < ε / 2 := by linarith
    have hu := uniqueDiffOn_Icc hε2
    have h0m : (0 : ℝ) ∈ Icc 0 (ε / 2) := left_mem_Icc.2 hε2.le
    -- the velocity at `0`
    have hvel : (Metric.velocityOn (E := E) (fun s ↦ ι (e s)) (Icc 0 (ε / 2)) 0 : E) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v := by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) e (Icc 0 (ε / 2)) 0
          (ContinuousLinearMap.toSpanSingleton ℝ (Metric.dsymm ψ (ψ (e 0)) w)) := by
        refine Metric.hasMFDerivWithinAt_of_chart hψm h0m (fun s hs ↦ ψ.map_target (hsub hs)) ?_
        have h2 : HasDerivWithinAt (fun s : ℝ ↦ ψ x + s • w) w (Icc 0 (ε / 2)) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (ψ x)).hasDerivWithinAt
        exact h2.congr (fun s hs ↦ ψ.right_inv (hsub hs)) (ψ.right_inv (hsub h0m))
      have h2 : (Metric.dsymm ψ (ψ (e 0)) w : F) = v := by
        rw [he0]
        exact congrArg (fun L : F →L[ℝ] F ↦ L v) (Metric.dsymm_comp_dchart hψm hxψ)
      rw [h2] at h1
      have h3 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e 0) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e 0)) :=
        ((h.isEmbeddedHypersurface.contMDiff (e 0)).mdifferentiableAt hm0).hasMFDerivAt
      have h4 := h3.comp_hasMFDerivWithinAt 0 h1
      let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι (e 0)
      have h5 : (Metric.velocityOn (E := E) (fun s ↦ ι (e s)) (Icc 0 (ε / 2)) 0 : E) = A v := by
        refine Metric.velocityOn_of_hasMFDerivWithinAt (hu 0 h0m) (h4.congr_mfderiv ?_)
        ext
        change A (ContinuousLinearMap.toSpanSingleton ℝ v (1 : ℝ)) = ContinuousLinearMap.toSpanSingleton ℝ (A v) (1 : ℝ)
        simp
      have h6 : ∀ y : Sig, y = x → (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y v : E) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v := by rintro _ rfl; rfl
      exact h5.trans (h6 _ he0)
    -- it stays timelike for a short time
    have hcont := Metric.continuousOn_velocityOn_of_contMDiffOn (E := E) hu (hcsm.of_le (by simp))
    have hfut0 : τ.IsFutureTimelike (Metric.velocityOn (E := E) (fun s ↦ ι (e s)) (Icc 0 (ε / 2)) 0) := by
      have h7 : ∀ (y : M) (a b : E), y = ι x → a = b → τ.IsFutureTimelike (x := ι x) b → τ.IsFutureTimelike (x := y) a := by
        rintro _ a _ rfl rfl h; exact h
      exact h7 _ _ _ (congrArg ι he0) hvel hv
    have h8 := (hcont 0 h0m) (τ.isOpen_isFutureTimelike.mem_nhds hfut0)
    obtain ⟨δ, hδ, h9⟩ := _root_.Metric.mem_nhdsWithin_iff.1 h8
    rw [Real.ball_eq_Ioo] at h9
    set b := min (δ / 2) (ε / 2) with hb
    have hb0 : 0 < b := lt_min (by linarith) hε2
    have hbsub : Icc 0 b ⊆ Icc 0 (ε / 2) := Icc_subset_Icc le_rfl (min_le_right _ _)
    have hseg : τ.IsTimelikeSegment ∞ (fun s ↦ ι (e s)) 0 b := by
      refine ⟨hcsm.mono hbsub, fun t ht ↦ ?_⟩
      have h10 : τ.IsFutureTimelike (Metric.velocityOn (E := E) (fun s ↦ ι (e s)) (Icc 0 (ε / 2)) t) :=
        h9 ⟨⟨by linarith [ht.1], by have := min_le_left (δ / 2) (ε / 2); linarith [ht.2]⟩, hbsub ht⟩
      have h11 := Metric.velocityOn_subset (E := E) hbsub ((hcsm t (hbsub ht)).mdifferentiableWithinAt hm0)
        (uniqueDiffOn_Icc hb0 t ht)
      exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := ι (e t)) q) h11)).2 h10
    exact h.isMetOnce.not_lt hS (mem_range_self (e 0)) (mem_range_self (e b))
      ((hseg.isPiecewiseTimelike hm0).lt_of_lt hm0 (W := ⊤) (fun _ _ ↦ trivial) (left_mem_Icc.2 hb0.le)
        (right_mem_Icc.2 hb0.le) hb0)
  rcases (show g.IsTimelike (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x v) from not_le.1 hneg).future_or_past (τ := τ) with h1 | h1
  · exact key v h1
  · refine key (-v) ?_
    let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x
    have h2 : A (-v) = -A v := map_neg A v
    refine (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := ι x) q) h2)).2 ?_
    have h3 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (t a : E), B a a < 0 ∧ 0 < B t a → B (-a) (-a) < 0 ∧ B t (-a) < 0 := by
      rintro B t a ⟨h3, h4⟩
      exact ⟨by simpa using h3, by simpa using h4⟩
    exact h3 (g.val (ι x)) (τ.field (ι x)) (A v) h1

end

end TimeOrientation

/-! ## 2. Local sections, the slope of a hypersurface over a flow chart -/

section Section

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The inverse function theorem for a smooth map to a vector space, with a smooth inverse**: `q` is smooth at `x` with an
injective differential between spaces of the same dimension; then `q` has a smooth local inverse `s`. -/
theorem exists_local_section [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ, F) ∞ Sig] {q : Sig → G} {x : Sig}
    (hq : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ q x) (hinj : Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) q x)) (hdim : finrank ℝ F = finrank ℝ G) :
    ∃ s : G → Sig, ContMDiffAt 𝓘(ℝ, G) 𝓘(ℝ, F) ∞ s (q x) ∧ s (q x) = x ∧ (∀ᶠ y in 𝓝 (q x), q (s y) = y) ∧
      ∀ᶠ z in 𝓝 x, s (q z) = z := by
  haveI : IsManifold 𝓘(ℝ, F) 1 Sig := .of_le (n := ∞) (by simp)
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hm0 : (∞ : ℕ∞ω) ≠ 0 := by simp
  set ψ := chartAt F x with hψ
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 Sig := IsManifold.chart_mem_maximalAtlas x
  have hxψ : x ∈ ψ.source := mem_chart_source F x
  have hyψ := ψ.map_source hxψ
  have hl : ψ.symm (ψ x) = x := ψ.left_inv hxψ
  have hψs : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ ψ.symm ψ.target := contMDiffOn_chart_symm
  have hq' : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ q (ψ.symm (ψ x)) := by rwa [hl]
  have hsm : ContDiffAt ℝ ∞ (fun y ↦ q (ψ.symm y)) (ψ x) :=
    contMDiffAt_iff_contDiffAt.1 (hq'.comp (ψ x) (hψs.contMDiffAt (ψ.open_target.mem_nhds hyψ)))
  let A : F →L[ℝ] G := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) q (ψ.symm (ψ x))
  have hA : Injective A := by
    have : ∀ y, y = x → Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, G) q y) := by rintro _ rfl; exact hinj
    exact this _ hl
  have hD : HasFDerivAt (fun y ↦ q (ψ.symm y)) (A ∘L Metric.dsymm ψ (ψ x)) (ψ x) :=
    ((hq'.mdifferentiableAt hm0).hasMFDerivAt.comp (ψ x)
      ((hψs.contMDiffAt (ψ.open_target.mem_nhds hyψ)).mdifferentiableAt hm0).hasMFDerivAt).hasFDerivAt
  have hB : Injective (A ∘L Metric.dsymm ψ (ψ x)) := by
    refine hA.comp fun v w hvw ↦ ?_
    have h1 := Metric.dchart_comp_dsymm hψm hyψ
    have h2 : ∀ v, Metric.dchart ψ (ψ.symm (ψ x)) (Metric.dsymm ψ (ψ x) v) = v := fun v ↦
      congrArg (fun L : F →L[ℝ] F ↦ L v) h1
    exact (h2 v).symm.trans ((congrArg (Metric.dchart ψ (ψ.symm (ψ x))) hvw).trans (h2 w))
  let L : F ≃L[ℝ] G := (LinearEquiv.ofInjectiveOfFinrankEq (A ∘L Metric.dsymm ψ (ψ x) : F →ₗ[ℝ] G) hB hdim).toContinuousLinearEquiv
  have hL : HasFDerivAt (fun y ↦ q (ψ.symm y)) (L : F →L[ℝ] G) (ψ x) := hD.congr_fderiv (by ext v; rfl)
  set Ψ := hsm.toOpenPartialHomeomorph _ hL hm0 with hΨ
  have hΨs : ψ x ∈ Ψ.source := hsm.mem_toOpenPartialHomeomorph_source hL hm0
  have hΨc : ∀ z, Ψ z = q (ψ.symm z) := fun z ↦ rfl
  have hΨx : Ψ (ψ x) = q x := by rw [hΨc, hl]
  have h1 : ContDiffAt ℝ ∞ Ψ.symm (q x) := by
    have := hsm.to_localInverse hL hm0
    have e1 : q (ψ.symm (ψ x)) = q x := hΨx
    rw [e1] at this
    exact this
  have e2 : Ψ.symm (q x) = ψ x := by rw [← hΨx, Ψ.left_inv hΨs]
  have hqt : q x ∈ Ψ.target := hΨx ▸ Ψ.map_source hΨs
  refine ⟨fun y ↦ ψ.symm (Ψ.symm y), ?_, ?_, ?_, ?_⟩
  · refine ContMDiffAt.comp (I' := 𝓘(ℝ, F)) (q x) ?_ h1.contMDiffAt
    rw [e2]; exact hψs.contMDiffAt (ψ.open_target.mem_nhds hyψ)
  · change ψ.symm (Ψ.symm (q x)) = x
    rw [e2, hl]
  · filter_upwards [Ψ.open_target.mem_nhds hqt] with y hy
    exact Ψ.right_inv hy
  · filter_upwards [ψ.open_source.mem_nhds hxψ, (ψ.continuousAt hxψ).preimage_mem_nhds (Ψ.open_source.mem_nhds hΨs)] with z hz hz'
    have h2 : Ψ (ψ z) = q z := by rw [hΨc, ψ.left_inv hz]
    rw [← h2, Ψ.left_inv hz', ψ.left_inv hz]

end Section

/-- The space coordinates `(x₁, …, x_d)` of a point of `ℝ^{d+1}`. -/
def spacePart (d : ℕ) : CoordSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun i ↦ EuclideanSpace.proj i.succ

@[simp] theorem spacePart_apply {d : ℕ} (x : CoordSpace d) (i : Fin d) : spacePart d x i = x i.succ := rfl

@[simp] theorem spacePart_flowPoint {d : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : spacePart d (flowPoint s y) = y := by
  ext i; simp

theorem flowPoint_spacePart {d : ℕ} (x : CoordSpace d) : flowPoint (x 0) (spacePart d x) = x := flowPoint_self x

theorem spacePart_stdVec_zero {d : ℕ} : spacePart d (stdVec 0) = 0 := by ext i; simp

/-- `ℝ × ℝ^d` and `ℝ^{d+1}`. -/
def timeSpaceEquiv (d : ℕ) : (ℝ × EuclideanSpace ℝ (Fin d)) ≃L[ℝ] CoordSpace d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ flowPoint z.1 z.2
      invFun := fun x ↦ (x 0, spacePart d x)
      map_add' := fun z z' ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      map_smul' := fun k z ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      left_inv := fun z ↦ by ext <;> simp
      right_inv := fun x ↦ flowPoint_spacePart x }

@[simp] theorem timeSpaceEquiv_apply {d : ℕ} (z : ℝ × EuclideanSpace ℝ (Fin d)) : timeSpaceEquiv d z = flowPoint z.1 z.2 := rfl

@[simp] theorem timeSpaceEquiv_symm_apply {d : ℕ} (x : CoordSpace d) : (timeSpaceEquiv d).symm x = (x 0, spacePart d x) := rfl

/-- A vector with no space part is a multiple of `∂/∂x₀`. -/
theorem eq_smul_stdVec_of_spacePart_eq_zero {d : ℕ} {x : CoordSpace d} (h : spacePart d x = 0) : x = x 0 • stdVec 0 := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · have : x j.succ = 0 := by rw [← spacePart_apply, h]; rfl
    simp [this]

/-- The differential of a chart, then that of its inverse, is the identity. -/
theorem chartVector_mfderiv {d : ℕ} {φ : OpenPartialHomeomorph M (CoordSpace d)}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ φ φ.source) (hφs : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ φ.symm φ.target)
    {p : M} (hp : p ∈ φ.source) (v : E) :
    (chartVector (E := E) φ (φ p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ p v : CoordSpace d) : E) = v := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h2 := ((hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).mdifferentiableAt hn).hasMFDerivAt
  have h3 := ((hφ.contMDiffAt (φ.open_source.mem_nhds hp)).mdifferentiableAt hn).hasMFDerivAt
  have h4 := HasMFDerivAt.comp p h2 h3
  have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ.symm ∘ φ) p (ContinuousLinearMap.id ℝ E) :=
    (hasMFDerivAt_id (I := 𝓘(ℝ, E)) p).congr_of_eventuallyEq
      (by filter_upwards [φ.open_source.mem_nhds hp] with z hz using φ.left_inv hz)
  exact congrArg (fun L : E →L[ℝ] E ↦ L v) (hasMFDerivAt_unique h4 h5)

namespace TimeOrientation

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M} {τ : TimeOrientation g}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] {ι : Sig → M}
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **A Cauchy hypersurface is locally a graph over the space coordinates of a chart whose `∂/∂x₀` is timelike** (the local part of Step 2.1 of the
proof of Theorem 5.3 of Sbierski 1507.00601, `:1172–1180`): the space part `q` of the chart, restricted to `Σ`, is smooth and has a smooth
local inverse. -/
theorem IsCauchyHypersurface.exists_section (hE : 2 ≤ finrank ℝ E) (h : τ.IsCauchyHypersurface F ι) {d : ℕ} (hd : finrank ℝ E = d + 1)
    {φ : OpenPartialHomeomorph M (CoordSpace d)}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) ∞ φ φ.source) (hφs : ContMDiffOn 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) ∞ φ.symm φ.target)
    {x : Sig} (hx : ι x ∈ φ.source) (ht : g.IsTimelike (chartVector (E := E) φ (φ (ι x)) (stdVec 0))) :
    ∃ s : EuclideanSpace ℝ (Fin d) → Sig, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, F) ∞ s (spacePart d (φ (ι x))) ∧
      s (spacePart d (φ (ι x))) = x ∧ (∀ᶠ y in 𝓝 (spacePart d (φ (ι x))), spacePart d (φ (ι (s y))) = y) ∧
      ∀ᶠ z in 𝓝 x, s (spacePart d (φ (ι z))) = z := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI := h.isEmbeddedHypersurface.smooth
  have hF := h.isEmbeddedHypersurface.finrank_add_one
  haveI : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  have h1 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, CoordSpace d) ∞ (fun z ↦ φ (ι z)) x :=
    ContMDiffAt.comp x (hφ.contMDiffAt (φ.open_source.mem_nhds hx)) (h.isEmbeddedHypersurface.contMDiff x)
  have h2 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (fun z ↦ spacePart d (φ (ι z))) x :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, CoordSpace d)) x (contMDiffAt_iff_contDiffAt.2 (spacePart d).contDiff.contDiffAt) h1
  refine exists_local_section (q := fun z ↦ spacePart d (φ (ι z))) h2 ?_ (by rw [finrank_euclideanSpace_fin]; omega)
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x
  let D : E →L[ℝ] CoordSpace d := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, CoordSpace d) φ (ι x)
  let P : F →L[ℝ] EuclideanSpace ℝ (Fin d) := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun z ↦ spacePart d (φ (ι z))) x
  have hP : ∀ v, P v = spacePart d (D (A v)) := by
    have h3 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun z ↦ spacePart d (φ (ι z))) x (spacePart d ∘L (D ∘L A)) :=
      HasMFDerivAt.comp x (I' := 𝓘(ℝ, CoordSpace d)) (spacePart d).hasFDerivAt.hasMFDerivAt
        (((hφ.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt hn).hasMFDerivAt.comp x
          ((h.isEmbeddedHypersurface.contMDiff x).mdifferentiableAt hn).hasMFDerivAt)
    intro v
    exact congrArg (fun L : F →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ L v) h3.mfderiv
  refine (injective_iff_map_eq_zero P).2 fun v hv ↦ ?_
  rw [hP] at hv
  have h4 := eq_smul_stdVec_of_spacePart_eq_zero hv
  have h5 : (chartVector (E := E) φ (φ (ι x)) (D (A v)) : E) = A v := chartVector_mfderiv hφ hφs hx (A v)
  set k := D (A v) 0 with hk
  let C : CoordSpace d →L[ℝ] E := mfderiv 𝓘(ℝ, CoordSpace d) 𝓘(ℝ, E) φ.symm (φ (ι x))
  have h6 : A v = k • C (stdVec 0) := by
    rw [← h5, ← map_smul, ← h4]; rfl
  have h7 : (g.val (ι x) : E →L[ℝ] E →L[ℝ] ℝ) (C (stdVec 0)) (C (stdVec 0)) < 0 := by
    have : ∀ (p : M) (a : E), p = ι x → (g.val p : E →L[ℝ] E →L[ℝ] ℝ) a a < 0 → (g.val (ι x) : E →L[ℝ] E →L[ℝ] ℝ) a a < 0 := by
      rintro _ a rfl h; exact h
    exact this _ _ (φ.left_inv hx) ht
  have h8 : 0 ≤ (g.val (ι x) : E →L[ℝ] E →L[ℝ] ℝ) (A v) (A v) := h.val_mfderiv_nonneg hE x v
  have h9 : k = 0 := by
    by_contra hne
    have : 0 < k ^ 2 := by positivity
    have h10 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (a : E), B (k • a) (k • a) = k ^ 2 * B a a := fun B a ↦ by simp; ring
    rw [h6] at h8
    exact absurd (mul_neg_of_pos_of_neg this h7) (not_lt.2 (h8.trans_eq (h10 (g.val (ι x)) (C (stdVec 0)))))
  rw [h9, zero_smul] at h6
  exact (injective_iff_map_eq_zero A).1 (h.isEmbeddedHypersurface.mfderiv_injective x) v h6

/-! ## 3. A Cauchy hypersurface of a connected spacetime is connected -/

/-- **A Cauchy hypersurface of a connected spacetime is connected**, for a continuous metric. The proof of Theorem 5.3 of Sbierski 1507.00601
uses it without proof (`:1158`, « the connectedness of `Σ` »). Every point is joined to `Σ` by the integral curve of a smooth timelike field,
and the points joined to an open part of `Σ` are an open set. -/
theorem IsCauchyHypersurface.preconnectedSpace [PreconnectedSpace M] (hE : 2 ≤ finrank ℝ E) (h : τ.IsCauchyHypersurface F ι) :
    PreconnectedSpace Sig := by
  classical
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨d, hd⟩ : ∃ d, finrank ℝ E = d + 1 := ⟨finrank ℝ E - 1, by omega⟩
  obtain ⟨T, hT, hF⟩ := τ.exists_contMDiff_isFutureTimelike
  have h0 : ∀ x, T x ≠ 0 := fun x ↦ (hF x).1.isCausalVector.1
  choose I c hc hc0 using fun p ↦ exists_isMaximalFlowLine hT p
  have hC := (isMetOnce_iff_isTimelikeCauchyOn (n := ⊤) (by simp) (h.isEmbeddedHypersurface.preperfect hE)).1 h.isMetOnce
  have hmeet : ∀ p, ∃! s, s ∈ I p ∧ c p s ∈ range ι := fun p ↦
    hC.existsUnique_time hn (h.isEmbeddedHypersurface.preperfect hE) ((hc p).isInextendibleTimelike hT hF)
  -- the points whose integral curve meets `ι(A)`
  let Q : Set Sig → Set M := fun A ↦ {p | ∃ s ∈ I p, c p s ∈ ι '' A}
  -- `Q A` is a union of integral curves
  have hsat : ∀ (A : Set Sig) (J : Set ℝ) (γ : ℝ → M), IsOpen J → J.OrdConnected → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T J →
      ∀ s ∈ J, ∀ t ∈ J, γ s ∈ Q A → γ t ∈ Q A := by
    -- the curves through `γ s` and `γ t` are the same, up to the time
    have h1 : ∀ (J : Set ℝ) (γ : ℝ → M), IsOpen J → J.OrdConnected → IsMIntegralCurveOn (I := 𝓘(ℝ, E)) γ T J → ∀ s ∈ J, ∀ t ∈ J,
        t - s ∈ I (γ s) ∧ c (γ s) (t - s) = γ t := by
      intro J γ hJ hJo hγ s hs t ht
      have h2 := hγ.comp_add s
      have h3 := (hc (γ s)).maximal' (J := {r | r + s ∈ J}) (hJ.preimage (by fun_prop))
        ⟨fun x hx y hy z hz ↦ hJo.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩ (by simpa using hs) h2
        (by simp [hc0])
      have h4 : t - s ∈ {r | r + s ∈ J} := by simpa using ht
      exact ⟨h3.1 h4, by have := h3.2 h4; simpa using this.symm⟩
    intro A J γ hJ hJo hγ s hs t ht hsQ
    obtain ⟨r, hr, hrA⟩ := hsQ
    obtain ⟨h2, h3⟩ := h1 J γ hJ hJo hγ s hs t ht
    obtain ⟨h4, h5⟩ := h1 (I (γ s)) (c (γ s)) (hc _).isOpen (hc _).ordConnected (hc _).integral (t - s) h2 r hr
    rw [h3] at h4 h5
    exact ⟨r - (t - s), h4, by rw [h5]; exact hrA⟩
  -- `Q A` is a neighbourhood of all or of none of the points of an integral curve
  have htransport : ∀ (A : Set Sig) (p : M), ∀ s ∈ I p, ∀ t ∈ I p, Q A ∈ 𝓝 (c p s) → Q A ∈ 𝓝 (c p t) := by
    intro A p s hs t ht
    have h1 : (Q A ∈ 𝓝 (c p s) ↔ Q A ∈ 𝓝 (c p t)) := by
      refine (hc p).ordConnected.isPreconnected.induction₂ (fun s t ↦ (Q A ∈ 𝓝 (c p s) ↔ Q A ∈ 𝓝 (c p t))) ?_
        (fun _ _ _ _ _ _ h h' ↦ h.trans h') (fun _ _ _ _ h ↦ h.symm) hs ht
      intro s hs
      obtain ⟨Δ, ε, φ, hφ, -⟩ := exists_isFlowChart_of_smooth hd hT h0 (c p s) univ_mem
      have hIn := (hc p).isOpen.mem_nhds hs
      have h2 : I p ∩ c p ⁻¹' φ.source ∈ 𝓝 s := inter_mem hIn
        (((hc p).integral.continuousOn.continuousAt hIn).preimage_mem_nhds (φ.open_source.mem_nhds hφ.mem_source))
      obtain ⟨δ, hδ, h3⟩ := _root_.Metric.mem_nhds_iff.1 h2
      rw [Real.ball_eq_Ioo] at h3
      have hsm : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
      obtain ⟨k, y, hy, h4⟩ := hφ.exists_eq_flowPoint hn ordConnected_Ioo ((hc p).integral.mono fun s hs ↦ (h3 hs).1)
        (fun s hs ↦ (h3 hs).2) ⟨s, hsm⟩
      -- a translation along the lines of the chart
      have key : ∀ t₁ ∈ Ioo (s - δ) (s + δ), ∀ t₂ ∈ Ioo (s - δ) (s + δ), Q A ∈ 𝓝 (c p t₁) → Q A ∈ 𝓝 (c p t₂) := by
        intro t₁ ht₁ t₂ ht₂ hQ
        obtain ⟨h5, h6⟩ := h4 t₁ ht₁
        obtain ⟨h7, h8⟩ := h4 t₂ ht₂
        have hz1 := hφ.mem_target.2 (flowPoint_mem h5 hy)
        have hz2 := hφ.mem_target.2 (flowPoint_mem h7 hy)
        let θ : M → CoordSpace d := fun q ↦ φ q + (t₁ - t₂) • stdVec 0
        have hφ2 : φ (c p t₂) = flowPoint (t₂ + k) y := by rw [h8, φ.right_inv hz2]
        have h9 : θ (c p t₂) = flowPoint (t₁ + k) y := by
          change φ (c p t₂) + (t₁ - t₂) • stdVec 0 = _
          rw [hφ2, ← flowPoint_add]; congr 1; ring
        have h10 : ContinuousAt θ (c p t₂) := ((φ.continuousAt (h3 ht₂).2).add continuousAt_const)
        have h11 : θ ⁻¹' (φ.target ∩ φ.symm ⁻¹' Q A) ∈ 𝓝 (c p t₂) := by
          refine h10.preimage_mem_nhds ?_
          rw [h9]
          refine inter_mem (φ.open_target.mem_nhds hz1) ((φ.continuousAt_symm hz1).preimage_mem_nhds ?_)
          rwa [← h6]
        filter_upwards [h11, φ.open_source.mem_nhds (h3 ht₂).2] with q hq hqs
        have hb1 := hφ.mem_target.1 (φ.map_source hqs)
        have hb2 := hφ.mem_target.1 hq.1
        have e1 : φ.symm (flowPoint (φ q 0) fun i ↦ φ q i.succ) = q := by rw [flowPoint_self, φ.left_inv hqs]
        have e2 : θ q = flowPoint (φ q 0 + (t₁ - t₂)) fun i ↦ φ q i.succ := by
          rw [flowPoint_add, flowPoint_self]
        have h12 := hsat A _ _ isOpen_Ioo ordConnected_Ioo (hφ.isMIntegralCurveOn hn hb1.2)
          (φ q 0 + (t₁ - t₂)) (by have := hb2.1; rwa [e2] at this) (φ q 0) hb1.1 (by rw [← e2]; exact hq.2)
        rwa [e1] at h12
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [Ioo_mem_nhds hsm.1 hsm.2] with t ht
      exact ⟨key s hsm t ht, key t ht s hsm⟩
    exact h1.1
  have hself : ∀ (A : Set Sig), ∀ x ∈ A, ι x ∈ Q A := fun A x hx ↦ ⟨0, (hc _).zero_mem, by rw [hc0]; exact mem_image_of_mem ι hx⟩
  -- near `Σ`
  have hnear : ∀ A : Set Sig, IsOpen A → ∀ x ∈ A, Q A ∈ 𝓝 (ι x) := by
    intro A hA x hx
    obtain ⟨Δ, ε, φ, hφ, -⟩ := exists_isFlowChart_of_smooth hd hT h0 (ι x) univ_mem
    have ht : g.IsTimelike (chartVector (E := E) φ (φ (ι x)) (stdVec 0)) := by
      rw [hφ.field _ (φ.map_source hφ.mem_source)]; exact (hF _).1
    obtain ⟨s, hs, hsx, hs1, -⟩ := h.exists_section hE hd hφ.contMDiffOn hφ.contMDiffOn_symm hφ.mem_source ht
    set y₀ := spacePart d (φ (ι x)) with hy₀
    have hsA : ∀ᶠ y in 𝓝 y₀, s y ∈ A ∧ ι (s y) ∈ φ.source := by
      refine hs.continuousAt.eventually (p := fun z ↦ z ∈ A ∧ ι z ∈ φ.source) ?_
      rw [hsx]
      exact inter_mem (hA.mem_nhds hx) (h.isEmbeddedHypersurface.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hφ.mem_source))
    have hcont : ContinuousAt (fun p ↦ spacePart d (φ p)) (ι x) :=
      (spacePart d).continuous.continuousAt.comp (φ.continuousAt hφ.mem_source)
    filter_upwards [φ.open_source.mem_nhds hφ.mem_source, hcont.eventually (hs1.and hsA)] with p hp hp2
    obtain ⟨h1, h2, h3⟩ := hp2
    set z := s (spacePart d (φ p)) with hz
    have hb1 := hφ.mem_target.1 (φ.map_source hp)
    have hb2 := hφ.mem_target.1 (φ.map_source h3)
    have h4 : (fun i : Fin d ↦ φ (ι z) i.succ) = fun i ↦ φ p i.succ := by
      ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h1
    have e1 : φ.symm (flowPoint (φ p 0) fun i ↦ φ p i.succ) = p := by rw [flowPoint_self, φ.left_inv hp]
    have e2 : φ.symm (flowPoint (φ (ι z) 0) fun i ↦ φ p i.succ) = ι z := by rw [← h4, flowPoint_self, φ.left_inv h3]
    have h5 := hsat A _ _ isOpen_Ioo ordConnected_Ioo (hφ.isMIntegralCurveOn hn hb1.2) (φ (ι z) 0) hb2.1 (φ p 0) hb1.1
      (by simp only [e2]; exact hself A z h2)
    simpa only [e1] using h5
  have hopen : ∀ A : Set Sig, IsOpen A → IsOpen (Q A) := by
    intro A hA
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    obtain ⟨s, hs, x, hx, hxs⟩ := hp
    have h1 := htransport A p s hs 0 (hc p).zero_mem (hxs ▸ hnear A hA x hx)
    rwa [hc0] at h1
  -- `A` and its complement
  refine preconnectedSpace_iff_clopen.2 fun A hA ↦ ?_
  have hcover : ∀ p, p ∈ Q A ∨ p ∈ Q Aᶜ := fun p ↦ by
    obtain ⟨s, ⟨hs, x, hx⟩, -⟩ := hmeet p
    by_cases hxA : x ∈ A
    exacts [.inl ⟨s, hs, x, hxA, hx⟩, .inr ⟨s, hs, x, hxA, hx⟩]
  have hdisj : ∀ p, p ∈ Q A → p ∉ Q Aᶜ := by
    rintro p ⟨s, hs, x, hx, hxs⟩ ⟨t, ht, y, hy, hyt⟩
    have h1 : s = t := (hmeet p).unique ⟨hs, x, hxs⟩ ⟨ht, y, hyt⟩
    subst h1
    exact hy (h.isEmbeddedHypersurface.isEmbedding.injective (hxs.trans hyt.symm) ▸ hx)
  have hclopen : IsClopen (Q A) := ⟨by
    have : Q A = (Q Aᶜ)ᶜ := by
      ext p; exact ⟨hdisj p, fun h ↦ (hcover p).resolve_right h⟩
    rw [this]; exact (hopen _ hA.1.isOpen_compl).isClosed_compl, hopen A hA.2⟩
  rcases isClopen_iff.1 hclopen with h1 | h1
  · left
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have := hself A x hx
    rw [h1] at this; exact this
  · right
    refine eq_univ_of_forall fun x ↦ by_contra fun hx ↦ ?_
    exact hdisj (ι x) (h1 ▸ mem_univ _) (hself Aᶜ x hx)

end TimeOrientation

end Lorentz
