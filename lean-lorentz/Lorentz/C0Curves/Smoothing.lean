import Lorentz.SmoothCausal.TimelikeSlabs

/-!
# Smoothing a timelike curve of a continuous metric

Target T-loc-c0-timelike-curves (`programme/roadmap.toml`; layer 3, model C0). No label is marked. Source: Sbierski,
arXiv 1507.00601, the remark after Definition 2.2 (`InexSchwarzschild2.tex:252`):

> Although not needed in this paper, let us also remark that we do not make the relation $\ll$ smaller by imposing
> that a timelike curve should be piecewise \emph{smooth}, since we can always smooth out a piecewise less regular
> timelike curve and, at the same time, preserve its causal character.

* `TimeOrientation.IsArc.exists_chord`: near each of its times a C¹ timelike arc has timelike chords: the segments,
  in the chart at that point, between two of its points.
* `TimeOrientation.causality_lt_iff_exists_curveOn_Icc`: **for a continuous metric, `x ≪_W y` if and only if a
  future-directed timelike curve of `W`, piecewise of class C^n, goes from `x` to `y`**, over any segment `[a, b]`,
  `a < b`, given in advance.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric continuous | ✓ carried |
| the manifold smooth | ⚠ weakened: C^n for curves piecewise C^n, `n ≠ 0`; `n = ∞` is the paper's case |
| Hausdorff, second countable, finite dimension | ⚠ weakened: not used |

## SCOPE (disclosed)

* The « piecewise less regular » curves are the piecewise C¹ ones, which define the package's `≪`. Locally Lipschitz
  timelike curves are not treated.
* The curve is replaced by a polygon with the same ends. That the polygon can be taken near the curve is not stated.
* For a smooth metric the same is `exists_isPiecewiseTimelike_of_lt`, with geodesics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- The velocity over a smaller set of times. -/
theorem Metric.velocityOn_subset {c : ℝ → M} {J J' : Set ℝ} (hJ : J' ⊆ J) {t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t) (hu : UniqueDiffWithinAt ℝ J' t) :
    (Metric.velocityOn (E := E) c J' t : E) = Metric.velocityOn (E := E) c J t := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J' t = mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t :=
    (hc.hasMFDerivWithinAt.mono hJ).mfderivWithin hu.uniqueMDiffWithinAt
  exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1

variable [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {c : ℝ → M} {a b : ℝ}

theorem IsTimelikeSegment.mono (hn : n ≠ 0) (h : τ.IsTimelikeSegment n c a b) {a' b' : ℝ} (ha : a ≤ a')
    (hab' : a' < b') (hb : b' ≤ b) : τ.IsTimelikeSegment n c a' b' := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  refine ⟨h.1.mono hsub, fun t ht ↦ ?_⟩
  have h1 := Metric.velocityOn_subset (E := E) hsub ((h.1 t (hsub ht)).mdifferentiableWithinAt hn)
    (uniqueDiffOn_Icc hab' t ht)
  exact (iff_of_eq (congrArg (fun q : E ↦ τ.IsFutureTimelike (x := c t) q) h1)).2 (h.2 t (hsub ht))

theorem IsTimelikeSegment.isPiecewiseTimelike (hn : n ≠ 0) (h : τ.IsTimelikeSegment n c a b) :
    τ.IsPiecewiseTimelike n (Icc a b) c :=
  ⟨ordConnected_Icc, fun _ ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, h.mono hn hr.1 hrt ht.2⟩,
    fun _ ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, h.mono hn ht.1 hrt hr.2⟩⟩

/-- **The chords of a C¹ timelike arc are timelike.** Near each time `t` of the arc `γ`, two of its points
`γ s`, `γ s'`, `s < s'`, are joined by a timelike segment of class C^n in a given neighbourhood of `γ t`: the
straight segment of the chart at `γ t`. The metric is only continuous. -/
theorem IsArc.exists_chord [IsManifold 𝓘(ℝ, E) n M] {U N : Opens M} {γ : ℝ → M} {x y : M}
    (h : IsArc (fun v ↦ τ.IsFutureTimelike v) U γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hN : γ t ∈ N) :
    ∃ l u, l < t ∧ t < u ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, l < s → s < s' → s' < u →
      ∃ σ : ℝ → M, τ.IsTimelikeSegment n σ 0 1 ∧ MapsTo σ (Icc 0 1) N ∧ σ 0 = γ s ∧ σ 1 = γ s' := by
  set e := chartAt E (γ t) with he
  have hy : γ t ∈ e.source := mem_chart_source E _
  have hcont : ContinuousOn γ (Icc 0 1) := h.contMDiffOn.continuousOn
  -- a neighbourhood of `t` in the chart
  obtain ⟨δ, hδ, hsrc⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hcont t ht (e.open_source.mem_nhds hy))
  rw [Real.ball_eq_Ioo] at hsrc
  set S : Set ℝ := Icc 0 1 ∩ Ioo (t - δ) (t + δ) with hS
  have hSsrc : ∀ r ∈ S, γ r ∈ e.source := fun r hr ↦ hsrc ⟨hr.2, hr.1⟩
  have hSI : S ⊆ Icc 0 1 := inter_subset_left
  have htS : t ∈ S := ⟨ht, by linarith, by linarith⟩
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_Icc_zero_one.inter isOpen_Ioo
  have hf : ContDiffOn ℝ 1 (fun r ↦ e (γ r)) S := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) (x := γ t)).comp (h.contMDiffOn.mono hSI) hSsrc)
  set w : ℝ → E := derivWithin (fun r ↦ e (γ r)) S with hw
  have hwd : ∀ r ∈ S, HasDerivWithinAt (fun r ↦ e (γ r)) (w r) S r := fun r hr ↦
    (hf.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  have hwc : ContinuousOn w S := hf.continuousOn_derivWithin hSu le_rfl
  -- the open cone in the chart
  set 𝒞 : Set (E × E) := (e.target ×ˢ univ) ∩
    chartVec (γ t) ⁻¹' ({p | τ.IsFutureTimelike p.2} ∩ (TotalSpace.proj ⁻¹' (N : Set M))) with h𝒞
  have hCopen : IsOpen 𝒞 := (continuousOn_chartVec (γ t)).isOpen_inter_preimage
    (e.open_target.prod isOpen_univ)
    (τ.isOpen_isFutureTimelike.inter (N.isOpen.preimage (FiberBundle.continuous_proj _ _)))
  have hmem : (e (γ t), w t) ∈ 𝒞 := by
    refine ⟨⟨e.map_source hy, trivial⟩, ?_⟩
    have h1 : HasDerivWithinAt (fun r ↦ e (γ r)) (w t) (Icc 0 1) t :=
      (hwd t htS).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds htS.2.1 htS.2.2)))
    have h2 := velocity_chart_symm (y := γ t) (γ := γ) ht h1 (e.map_source hy)
      (by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds htS.2.1 htS.2.2)] with r h3 h4
        exact (e.left_inv (hSsrc r ⟨h3, h4⟩)).symm)
    rw [mem_preimage, ← h2]
    exact ⟨h.velocity t ht, hN⟩
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 hCopen _ hmem
  have hin : ∀ q w' : E, dist q (e (γ t)) < ε → dist w' (w t) < ε → (q, w') ∈ 𝒞 := fun q w' hq hw ↦
    hball (by rw [_root_.Metric.mem_ball, Prod.dist_eq]; exact max_lt hq hw)
  -- a smaller neighbourhood, where the derivative is near `w t`
  obtain ⟨δ', hδ', hnear⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (inter_mem
    ((hwd t htS).continuousWithinAt (_root_.Metric.ball_mem_nhds _ hε))
    (hwc t htS (_root_.Metric.ball_mem_nhds _ (half_pos hε))))
  rw [Real.ball_eq_Ioo] at hnear
  refine ⟨max (t - δ) (t - δ'), min (t + δ) (t + δ'), max_lt (by linarith) (by linarith),
    lt_min (by linarith) (by linarith), fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  set S' : Set ℝ := S ∩ Ioo (t - δ') (t + δ') with hS'
  have hS'c : Convex ℝ S' := ((convex_Icc 0 1).inter (convex_Ioo _ _)).inter (convex_Ioo _ _)
  have hsS : s ∈ S' := ⟨⟨hs, (le_max_left _ _).trans_lt h1, (h2.trans h3).trans_le (min_le_left _ _)⟩,
    (le_max_right _ _).trans_lt h1, (h2.trans h3).trans_le (min_le_right _ _)⟩
  have hsS' : s' ∈ S' := ⟨⟨hs', (le_max_left _ _).trans_lt (h1.trans h2), h3.trans_le (min_le_left _ _)⟩,
    (le_max_right _ _).trans_lt (h1.trans h2), h3.trans_le (min_le_right _ _)⟩
  have hk : 0 < s' - s := sub_pos.2 h2
  set p := e (γ s) with hp
  set d := e (γ s') - p with hd
  -- the chord is near `w t`
  have hdir : dist ((s' - s)⁻¹ • d) (w t) < ε := by
    have h4 := hS'c.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun r ↦ e (γ r) - r • w t) (f' := fun r ↦ w r - w t) (C := ε / 2)
      (fun r hr ↦ ((hwd r hr.1).mono inter_subset_left).sub
        (by simpa using ((hasDerivAt_id r).smul_const (w t)).hasDerivWithinAt))
      (fun r hr ↦ by
        have := (hnear ⟨hr.2, hr.1⟩).2
        rw [mem_preimage, _root_.Metric.mem_ball, dist_eq_norm] at this
        exact this.le) hsS hsS'
    rw [Real.norm_eq_abs, abs_of_pos hk] at h4
    have e2 : (s' - s)⁻¹ • d - w t = (s' - s)⁻¹ • (e (γ s') - s' • w t - (e (γ s) - s • w t)) := by
      have e3 : e (γ s') - s' • w t - (e (γ s) - s • w t) = d - (s' - s) • w t := by
        rw [hd, hp]; module
      rw [e3, smul_sub _ d, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
    rw [dist_eq_norm, e2, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hk, inv_mul_lt_iff₀ hk]
    nlinarith
  have hpos : ∀ r ∈ S', dist (e (γ r)) (e (γ t)) < ε := fun r hr ↦ (hnear ⟨hr.2, hr.1⟩).1
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, (p + r • d, (s' - s)⁻¹ • d) ∈ 𝒞 := by
    intro r hr
    refine hin _ _ ?_ hdir
    exact _root_.Metric.mem_ball.1 ((convex_ball (e (γ t)) ε).add_smul_sub_mem (x := p) (y := e (γ s'))
      (_root_.Metric.mem_ball.2 (hpos s hsS)) (_root_.Metric.mem_ball.2 (hpos s' hsS')) hr)
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ p + r • d) d r := fun r ↦ by
    simpa using ((hasDerivAt_id r).smul_const d).const_add p
  refine ⟨fun r ↦ e.symm (p + r • d), ⟨?_, fun r hr ↦ ?_⟩, fun r hr ↦ (hseg r hr).2.2, ?_, ?_⟩
  · exact (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := n) (x := γ t)).comp
      (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (fun r hr ↦ (hseg r hr).1.1)
  · have h7 := velocity_chart_symm (y := γ t) (γ := fun r ↦ e.symm (p + r • d)) hr
      (hderiv r).hasDerivWithinAt (hseg r hr).1.1 Filter.EventuallyEq.rfl
    have h8 : τ.IsFutureTimelike (chartVec (E := E) (γ t) (p + r • d, d)).2 := by
      have h9 := IsFutureTimelike.smul (hseg r hr).2.1 hk
      have h10 : (s' - s) • (chartVec (E := E) (γ t) (p + r • d, (s' - s)⁻¹ • d)).2 =
          (chartVec (E := E) (γ t) (p + r • d, d)).2 := by
        unfold chartVec
        change (s' - s) • mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (γ t)).symm (p + r • d)
          ((s' - s)⁻¹ • d) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (γ t)).symm (p + r • d) d
        rw [← map_smul]
        congr 1
        exact smul_inv_smul₀ hk.ne' d
      rw [h10] at h9
      exact h9
    rw [← h7] at h8
    exact h8
  · simp [hp, e.left_inv (hSsrc s hsS.1)]
  · simp [hd, e.left_inv (hSsrc s' hsS'.1)]

/-- The relation « a future-directed timelike curve of `N`, piecewise C^n, goes from `x` to `y` » is transitive
and increases with `N`. -/
private theorem isRelFamily_curve (hn : n ≠ 0) :
    Causal.IsRelFamily fun (N : Opens M) (x y : M) ↦ ∃ (a b : ℝ) (c : ℝ → M), a < b ∧
      τ.IsPiecewiseTimelike n (Icc a b) c ∧ MapsTo c (Icc a b) N ∧ c a = x ∧ c b = y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro N x y ⟨a, b, c, hab, -, hN, rfl, -⟩; exact hN (left_mem_Icc.2 hab.le)
  · rintro N x y ⟨a, b, c, hab, -, hN, -, rfl⟩; exact hN (right_mem_Icc.2 hab.le)
  · rintro N x y z ⟨a, b, c, hab, h1, hN, rfl, rfl⟩ ⟨a', b', c', hab', h1', hN', h2, rfl⟩
    obtain ⟨f, h3, hf1, hf2, -⟩ := h1.exists_glue hn h1' (isGreatest_Icc hab.le)
      (isLeast_Icc hab'.le) h2.symm
    have hpre : (fun s ↦ s + (a' - b)) ⁻¹' Icc a' b' = Icc b (b + b' - a') := by
      ext s; simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith
    rw [hpre] at h3 hf2
    rw [Icc_union_Icc_eq_Icc hab.le (by linarith)] at h3
    refine ⟨a, b + b' - a', f, by linarith, h3, fun t ht ↦ ?_, hf1 (left_mem_Icc.2 hab.le), ?_⟩
    · rcases le_total t b with h5 | h5
      · rw [hf1 ⟨ht.1, h5⟩]; exact hN ⟨ht.1, h5⟩
      · rw [hf2 ⟨h5, ht.2⟩]; exact hN' ⟨by linarith, by linarith [ht.2]⟩
    · rw [hf2 (right_mem_Icc.2 (by linarith))]
      exact congrArg c' (by ring)
  · rintro N N' hNN x y ⟨a, b, c, hab, h1, hN, h2⟩
    exact ⟨a, b, c, hab, h1, fun t ht ↦ hNN (hN ht), h2⟩

/-- **For a continuous metric `≪` does not depend on the regularity of the timelike curves**: `x ≪_W y` if and only
if a future-directed timelike curve of `W`, piecewise of class C^n, goes from `x` to `y`. The segment `[a, b]` of its
times can be given in advance. -/
theorem causality_lt_iff_exists_curveOn_Icc (hn : n ≠ 0) [IsManifold 𝓘(ℝ, E) n M] {W : Opens M} {x y : M}
    (hab : a < b) : τ.causality.lt W x y ↔
      ∃ c : ℝ → M, τ.IsPiecewiseTimelike n (Icc a b) c ∧ MapsTo c (Icc a b) W ∧ c a = x ∧ c b = y := by
  constructor
  · intro hxy
    have key : ∃ (a b : ℝ) (c : ℝ → M), a < b ∧ τ.IsPiecewiseTimelike n (Icc a b) c ∧
        MapsTo c (Icc a b) W ∧ c a = x ∧ c b = y := by
      have hr := isRelFamily_curve (τ := τ) hn
      have hstep : ∀ x y, τ.TimelikeStep W x y → ∃ (a b : ℝ) (c : ℝ → M), a < b ∧
          τ.IsPiecewiseTimelike n (Icc a b) c ∧ MapsTo c (Icc a b) W ∧ c a = x ∧ c b = y := by
        rintro x y ⟨γ, hγ⟩
        have h1 := Causal.CurveOn.rel_of_lt (a := 0) (b := 1) (W := W) (c := γ) hr
          ⟨hγ.mem, fun t ht N _ htN ↦ by
            obtain ⟨l, u, hl, hu, h2⟩ := hγ.exists_chord (n := n) ht htN
            refine ⟨l, u, hl, hu, fun s hs s' hs' h3 h4 h5 ↦ ?_⟩
            obtain ⟨σ, h6, h7, h8, h9⟩ := h2 s hs s' hs' h3 h4 h5
            exact ⟨0, 1, σ, zero_lt_one, h6.isPiecewiseTimelike hn, h7, h8, h9⟩⟩
          le_rfl zero_lt_one le_rfl
        rwa [hγ.source, hγ.target] at h1
      have hxy' : Relation.TransGen (τ.TimelikeStep W) x y := hxy
      induction hxy' with
      | single h => exact hstep _ _ h
      | tail h1 h ih => exact hr.trans (ih h1) (hstep _ _ h)
    obtain ⟨a', b', c, hab', hc, hW, rfl, rfl⟩ := key
    have hba : b - a ≠ 0 := by linarith
    set q := (b' - a') / (b - a) with hq
    have hq0 : 0 < q := div_pos (by linarith) (by linarith)
    have hqb : q * (b - a) = b' - a' := by rw [hq]; field_simp
    have h3 := hc.comp_affine hn hq0 (a' - q * a)
    have h4 : (fun s ↦ q * s + (a' - q * a)) ⁻¹' Icc a' b' = Icc a b := by
      ext s
      simp only [mem_preimage, mem_Icc]
      constructor <;> rintro ⟨h5, h6⟩ <;> constructor <;> nlinarith
    refine ⟨_, h4 ▸ h3, fun t ht ↦ hW (by rw [← h4] at ht; exact ht), by simp, ?_⟩
    exact congrArg c (by linarith)
  · rintro ⟨c, hc, hW, rfl, rfl⟩
    exact hc.lt_of_lt hn hW (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

end TimeOrientation

end Lorentz
