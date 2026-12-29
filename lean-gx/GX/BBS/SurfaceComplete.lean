import GX.BBS.SurfaceCyclic

/-!
# `bbsprop:pp` for a complete surface with geodesic boundary, compact or not: funnels allowed, no cusp, compact boundary components (BBS § 7.3)

Target `T-bbs-s7-pp-complete` (`roadmap/roadmap.toml`, kind `research`). `GX.BBS.SurfaceCyclic` has the proposition for `S` compact, a
word that the text does not print. Here `S` is complete. Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3133, l.3182–3300.
0 `sorry`, standard axioms only.

* **`bbsprop:pp`** — `colI_v1.tex:3243` — `GX.CompleteSurfacePair.exists_spacetime`, in the readings of DEC-254 and DEC-349.

> Let us fix a surface $S$ with some boundary component and negative Euler characteristic. Consider on $S$ two
> hyperbolic metrics $\mu_l$ and $\mu_r$ with geodesic boundary such that each boundary component has the same length with
> respect to those metrics. (l.3182–3187)
>
> There exists a manifold with singularities $\hat M$ such that The regular part of $\hat M$ is $M$. There is a future
> BTZ-type singularity and a past BTZ-type singularity for each boundary component of $M$. (l.3243–3250)

## Main declarations

* **The hypotheses on a metric** `A : GX.GeodesicBoundaryStructure S`: **`IsComplete`**, every geodesic of finite length has an end;
  **`HasCusp`**, a local isometry from `{Im z > r} / (z ↦ z + 1)`. Theorems that say what they are, for a complete `A`:
  **`isComplete_iff_isClosedEmbedding`** (the developing map is a closed embedding in `ℍ`), **`IsComplete.no_cusp_iff`** (no cusp iff `h(γ)` is
  hyperbolic for `γ ≠ 1`). `isComplete_of_compact`, `no_cusp_of_compact`.
* **The data**: **`GX.CompleteSurfacePair S`**: a `GX.SurfacePair S`, both metrics complete and without cusp, the boundary components compact,
  `π₁(S)` not cyclic. For `S` compact all this is proved: `GX.SurfacePair.toCompleteSurfacePair`.
* **The proposition**: **`GX.CompleteSurfacePair.exists_spacetime`**, `exists_spacetime_of_loops`, `exists_holonomy_spacetime`, word for
  word the conclusions of `GX.SurfacePair.exists_spacetime` and the two others; `S` compact: **`GX.SurfacePair.exists_spacetime_of_compact`**.
* **The image of a developing map**, `A` complete: `IsComplete.lifts`, `isClosedEmbedding`, `geodConvex`, `range_eq` (Theorem 3.5.2 of B. Martelli,
  *An introduction to geometric topology*, arXiv 1610.02592v3, under its own hypothesis, in dimension 2).
* **The holonomy**, `A` complete: `finite_bounded`, `isHyperbolic`, `eq_of_conj`, `side`, `exists_three`, `SameOrientation.cyclicOrder_of_complete`.
* **Verifying the hypotheses**: `isComplete_and_no_cusp` (charts with a ball of one radius), `IsComplete.noncyclic_of_two` (two boundary circles).
* **An instance that is not compact**: `GX.FunnelPants.fpantsPair`, a pair of pants with a funnel in the place of a boundary circle;
  **`GX.FunnelPants.exists_spacetime_fpants`**, with no hypothesis.

## The proof

*Lifts of segments without a uniform radius* (`GX.HypSeg.lifts_of_complete`). Each point has a piece, of its own radius. That `[D x, D y]` lifts from
`x` to `y` is open in `y`: go along the lifted segment from piece to piece. It is closed: if segments near `[D x, b]` lift, so do its parts
`[D x, z]`, from piece to piece; when `z` tends to a point the lifts are a geodesic of finite length, which has an end (`reach`). With `b` a limit
of the image this gives also that the image is closed. *Discrete*: a bound `d(z, h(γ) z) ≥ ε` at one point `z` is enough.
*Hyperbolic*: an elliptic element would fix the point of the image nearest to its centre; if `h(γ)` is `z ↦ z + 1` the image, convex, contains
a horoball, and its quotient is a cusp. *Not elementary*: otherwise all the `h(γ)` translate one geodesic, by lengths that are a discrete
group of `ℝ`, so `π₁(S)` is cyclic; for `S` compact it is not, by the maximum principle of `GX.BBS.SurfaceHolonomy`. *Cyclic order*:
as in `GX.BBS.SurfaceCyclic`; the ray of `h(γ)` comes back in a compact set of `ℍ` by the powers of `h(γ)`, whatever `S` is. *Instance*: in the
coordinates `(Re z, |z|²)` one side of the hexagon is left out; the sides that remain are far from each other, also at infinity, so
the charts have balls of one radius.

## Hypothesis checklist

| text | here |
|---|---|
| `S` a surface « with some boundary component » | ✓ Hausdorff, connected; `bdry_nonempty` |
| « negative Euler characteristic » | ✓ `noncyclic`: for `S` of finite type with a boundary, `π₁(S)` is free of rank `1 − χ(S)` (by hand). Finite type is not asked |
| « hyperbolic metrics » | (!) complete: added, not printed (DEC-349); without it `Ω/π₁(S)` is not a manifold in general, SCOPE (a) |
| `x⁺(h_l(γ))`, `x⁺(h_r(γ))`, `γ ∈ π₁(S)` (l.3133, l.3206) | (!) « no cusp »: added (DEC-349), equivalent to « defined for `γ ≠ 1` », `no_cusp_iff` |
| « a loop representing a boundary component » (l.3254), « the same length » (l.3186) | (!) `isCompact_component`: added (DEC-349); `length_eq`, `hasLength_iff_of_isCompact` |
| `h_l, h_r : π₁(S) → PSL(2, ℝ)` (l.3189) | ✓ any holonomies; one orientation for both, `SameOrientation` |
| `Ω`, `M`, `M̂` | as in `GX.BBS.SurfaceCyclic`, SCOPE (e) there |

## SCOPE (disclosed)

* **(a)** Not complete: remove from a compact surface with geodesic boundary a cone point of angle `θ`, `θ / 2π` irrational. The holonomy
  around it is elliptic of infinite order: `x⁺` is not defined, and it acts properly on no non-empty open set of `AdS₃`. By hand.
* **(b)** Not covered: cusps, which l.3182–3187 do not exclude in words: `x⁺` is defined for hyperbolic elements only (l.3133), and l.3213 joins
  `x⁺(γ⁻¹)` to `x⁺(γ)` by a geodesic for every peripheral `γ`. What holds with cusps is not said here. Nor boundary components that are not
  compact (a surface with a crown), for which l.3254 has no loop.
* **(c)** The annulus with one boundary circle and one funnel has `χ = 0` and is excluded by the text; `noncyclic` excludes it here.
* **(d)** Peripheral loops of the funnels give no singular line, and nothing is asked of their lengths.
* **(e)** The instance has `μ_l = μ_r`; that its end is a funnel is said by hand, that it is not compact is proved.
* **(f)** Sections 5 to 7 have the lemmas of `GX.BBS.SurfaceConvex`, `SurfaceHolonomy`, `SurfaceCyclic`, with « complete » for « compact ».
* **(g)** On l.3196–3199, which the proposition does not state: `M` is strongly causal and `Ω` is not convex, `GX.BBS.DualDomainCausal`;
  `M ≅ S × ℝ` is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace GX

/-! ## 1. Segments on a geodesic given by its arc length -/

namespace HypSeg

/-- An isometry that turns the geodesic `{Re z = 0}` round. -/
theorem exists_flip : ∃ J : PSL(2, ℝ), ∀ s, J • imAxisPt s = imAxisPt (-s) := by
  refine ⟨pslMk ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩, fun s => ?_⟩
  ext1
  rw [pslMk_smul_uhp, coe_sl_smul]
  have h := Real.exp_pos s
  apply Complex.ext
  · simp [imAxisPt, Complex.div_re]
  · simp [imAxisPt, Complex.div_im, Complex.normSq_apply, Real.exp_neg]
    field_simp

/-- The translations of the geodesic `{Re z = 0}`. -/
theorem exists_trans (m : ℝ) : ∃ g : PSL(2, ℝ), ∀ s, g • imAxisPt s = imAxisPt (s + m) := by
  refine ⟨pslMk (slDiag (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne')), fun s => ?_⟩
  obtain ⟨h1, h2⟩ := slDiag_smul (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne') (imAxisPt s)
  refine UpperHalfPlane.ext_re_im (by rw [h1]; simp) ?_
  rw [h2, imAxisPt_im, imAxisPt_im, Units.val_mk0, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; push_cast; ring

/-- Two points of `ℍ` on one geodesic, from the first to the second by the arc length. -/
theorem exists_axis_zero (a b : ℍ) : ∃ (g : PSL(2, ℝ)) (d : ℝ), 0 ≤ d ∧ a = g • imAxisPt 0 ∧ b = g • imAxisPt d := by
  obtain ⟨g, s, t, ha, hb⟩ := exists_axis a b
  obtain ⟨T, hT⟩ := exists_trans s
  rcases le_total s t with h | h
  · refine ⟨g * T, t - s, by linarith, ?_, ?_⟩
    · rw [mul_smul, hT, zero_add, ha]
    · rw [mul_smul, hT, sub_add_cancel, hb]
  · obtain ⟨J, hJ⟩ := exists_flip
    refine ⟨g * T * J, s - t, by linarith, ?_, ?_⟩
    · rw [mul_smul, mul_smul, hJ, hT, neg_zero, zero_add, ha]
    · rw [mul_smul, mul_smul, hJ, hT, hb]; congr 2; ring

theorem axis_mem_seg {g : PSL(2, ℝ)} {s u t : ℝ} (h1 : s ≤ u) (h2 : u ≤ t) :
    g • imAxisPt u ∈ seg (g • imAxisPt s) (g • imAxisPt t) :=
  smul_mem_seg.2 ((mem_seg_axis (h1.trans h2)).2 ⟨rfl, by simpa using h1, by simpa using h2⟩)

theorem dist_axis (g : PSL(2, ℝ)) (s t : ℝ) : dist (g • imAxisPt s) (g • imAxisPt t) = |s - t| := by
  rw [dist_psl_smul, dist_imAxisPt]

theorem continuous_axis (g : PSL(2, ℝ)) : Continuous fun s => g • imAxisPt s :=
  (continuous_const_smul g).comp continuous_imAxisPt

/-! ## 2. The lift of the segments without a uniform radius -/

variable {E : Type*} [TopologicalSpace E] {D : E → ℍ}

/-- **There is a piece around each point**, of a radius that depends on the point. -/
def LocalPieces (D : E → ℍ) : Prop := ∀ x, ∃ ε g τ, Piece D x ε g τ

/-- **The geodesics of finite length have an end**: a curve `w : [0, a[ → E` that `D` sends on a geodesic, by its arc length, has a
limit in `E` at `a`. -/
def GeodComplete (D : E → ℍ) : Prop := ∀ (g : PSL(2, ℝ)) (a : ℝ) (w : ℝ → E), 0 < a → ContinuousOn w (Ico 0 a) →
  (∀ s ∈ Ico 0 a, D (w s) = g • imAxisPt s) → ∃ m, Tendsto w (𝓝[<] a) (𝓝 m)

/-- A smaller piece around a point of a piece. -/
theorem Piece.sub {c y : E} {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D c ε g τ) (hD : Continuous D) (hy : y ∈ nbh D c ε g τ) :
    ∃ r, Piece D y r g τ := by
  have hb := (P.apply_mem hy).1
  rw [Metric.mem_ball] at hb
  have hs : halfBall g (D y) (ε - dist (D y) (D c)) ⊆ halfBall g (D c) ε := fun z hz =>
    ⟨Metric.ball_subset_ball' (by linarith) hz.1, hz.2⟩
  refine ⟨ε - dist (D y) (D c), by linarith, P.continuousOn.mono hs, fun z hz => P.apply_section z (hs hz), P.section_apply hy,
    (P.apply_mem hy).2, ?_⟩
  have : τ '' halfBall g (D y) (ε - dist (D y) (D c)) = nbh D c ε g τ ∩ D ⁻¹' Metric.ball (D y) (ε - dist (D y) (D c)) := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hs hz, rfl⟩, by rw [mem_preimage, P.apply_section z (hs hz)]; exact hz.1⟩
    · rintro ⟨hw, hw'⟩
      exact ⟨D w, ⟨hw', (P.apply_mem hw).2⟩, P.section_apply hw⟩
  rw [this]
  exact P.isOpen.inter (Metric.isOpen_ball.preimage hD)

theorem LocalPieces.isLocallyInjective (H : LocalPieces D) : IsLocallyInjective D := by
  rw [isLocallyInjective_iff_isOpen_diagonal, isOpen_iff_mem_nhds]
  rintro ⟨⟨x, y⟩, hxy⟩ h
  obtain rfl : x = y := h
  obtain ⟨ε, g, τ, P⟩ := H x
  have h1 := P.nbh_mem_nhds P.self_mem
  refine mem_nhds_subtype _ _ _ |>.2 ⟨_, prod_mem_nhds h1 h1, ?_⟩
  rintro ⟨⟨a, b⟩, hab⟩ ⟨ha, hb⟩
  exact P.injOn ha hb hab

variable [T2Space E]

/-- **One step, for limits**: if segments from near `m₁` to near `b` lift, and `m₁` is in the piece of `c`, the point `z` of `[D m₁, b]`
in the ball of this piece is in its half-ball, and segments from near `τ z` to near `b` lift. -/
theorem step_closed (hD : Continuous D) {c m₁ : E} {ε : ℝ} {g : PSL(2, ℝ)} {τ : ℍ → E} (P : Piece D c ε g τ)
    (hm : m₁ ∈ nbh D c ε g τ) {G : Filter E} {b : ℍ} (hG : Tendsto D G (𝓝 b)) (h : ∃ᶠ p : E × E in 𝓝 m₁ ×ˢ G, Lifts D p.1 p.2)
    {z : ℍ} (hz : z ∈ seg (D m₁) b) (hzb : z ∈ Metric.ball (D c) ε) :
    z ∈ halfBall g (D c) ε ∧ ∃ᶠ p : E × E in 𝓝 (τ z) ×ˢ G, Lifts D p.1 p.2 := by
  obtain ⟨t, rfl⟩ := exists_segPt hz
  set ζ : E × E → ℍ := fun p => segPt (D p.1) (D p.2) t with hζ
  have hζc : Tendsto ζ (𝓝 m₁ ×ˢ G) (𝓝 (segPt (D m₁) b t)) := by
    have h1 : Tendsto (fun p : E × E => (D p.1, D p.2)) (𝓝 m₁ ×ˢ G) (𝓝 (D m₁, b)) := by
      rw [nhds_prod_eq]
      exact ((hD.tendsto m₁).comp tendsto_fst).prodMk (hG.comp tendsto_snd)
    exact ((continuous_segPt_left t).tendsto (D m₁, b)).comp h1
  have h2 : ∀ᶠ p : E × E in 𝓝 m₁ ×ˢ G, p.1 ∈ nbh D c ε g τ ∧ ζ p ∈ Metric.ball (D c) ε :=
    (tendsto_fst.eventually (P.nbh_mem_nhds hm)).and (hζc.eventually (Metric.isOpen_ball.mem_nhds hzb))
  have h3 : ∃ᶠ p in 𝓝 m₁ ×ˢ G, ζ p ∈ halfBall g (D c) ε ∧ Lifts D (τ (ζ p)) p.2 := by
    refine (h.and_eventually h2).mono fun p ⟨h4, h5, h6⟩ => ?_
    obtain ⟨m', hm', h7, h8⟩ := h4.split (segPt_mem (D p.1) (D p.2) t)
    have h9 : m' ∈ nbh D c ε g τ := h7.mem_nbh hD P h5 (by rw [hm']; exact h6)
    have h10 := P.apply_mem h9
    have h11 := P.section_apply h9
    rw [hm'] at h10 h11
    exact ⟨h10, by change Lifts D (τ (segPt (D p.1) (D p.2) t)) p.2; rwa [h11]⟩
  have hzh : segPt (D m₁) b t ∈ halfBall g (D c) ε :=
    ⟨hzb, (isClosed_half g).mem_of_frequently_of_tendsto (h3.mono fun p hp => hp.1.2) hζc⟩
  refine ⟨hzh, ?_⟩
  have h4 : Tendsto (fun p : E × E => (τ (ζ p), p.2)) ((𝓝 m₁ ×ˢ G) ⊓ 𝓟 {p | ζ p ∈ halfBall g (D c) ε})
      (𝓝 (τ (segPt (D m₁) b t)) ×ˢ G) := by
    refine Tendsto.prodMk ?_ (tendsto_snd.mono_left inf_le_left)
    exact (P.continuousOn _ hzh).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hζc.mono_left inf_le_left, eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)⟩)
  refine h4.frequently ?_
  rw [frequently_inf_principal]
  exact h3

/-- **The segment from `D x` to `b` lifts if nearby segments do**, `E` being complete: `b` is the limit of the images of the ends. -/
theorem reach (hD : Continuous D) (H : LocalPieces D) (HC : GeodComplete D) {G : Filter E} {b : ℍ} (hG : Tendsto D G (𝓝 b)) {x : E}
    (h : ∃ᶠ p : E × E in 𝓝 x ×ˢ G, Lifts D p.1 p.2) :
    ∃ m, D m = b ∧ Lifts D x m ∧ ∃ᶠ p : E × E in 𝓝 m ×ˢ G, Lifts D p.1 p.2 := by
  obtain ⟨g, d, hd, h0, hb⟩ := exists_axis_zero (D x) b
  set Q : Set ℝ := {t | ∃ m, D m = g • imAxisPt t ∧ Lifts D x m ∧ ∃ᶠ p : E × E in 𝓝 m ×ˢ G, Lifts D p.1 p.2} with hQ
  have hx : Lifts D x x := by obtain ⟨ε, g, τ, P⟩ := H x; exact P.lifts P.self_mem P.self_mem
  -- one step to the right, from the piece of `c`
  have step : ∀ {c m₁ : E} {ε : ℝ} {k : PSL(2, ℝ)} {τ : ℍ → E} {t u : ℝ}, Piece D c ε k τ → m₁ ∈ nbh D c ε k τ → 0 ≤ t → t ≤ u → u ≤ d →
      D m₁ = g • imAxisPt t → Lifts D x m₁ → (∃ᶠ p : E × E in 𝓝 m₁ ×ˢ G, Lifts D p.1 p.2) →
      g • imAxisPt u ∈ Metric.ball (D c) ε → u ∈ Q := by
    intro c m₁ ε k τ t u P hm ht htu hud h1 h2 h3 h4
    obtain ⟨h5, h6⟩ := step_closed hD P hm hG h3 (z := g • imAxisPt u) (by rw [h1, hb]; exact axis_mem_seg htu hud) h4
    have h7 := P.apply_section _ h5
    refine ⟨_, h7, Lifts.trans ?_ h2 (P.lifts hm (P.section_mem h5)), h6⟩
    rw [h7, h0, h1]; exact axis_mem_seg ht htu
  have hQ0 : (0 : ℝ) ∈ Q := ⟨x, h0, hx, h⟩
  set Q' : Set ℝ := {t | ∀ u ∈ Icc 0 t, u ∈ Q} with hQ'
  suffices hs : Icc 0 d ⊆ Q' by
    obtain ⟨m, h1, h2⟩ := hs (right_mem_Icc.2 hd) d (right_mem_Icc.2 hd)
    exact ⟨m, h1.trans hb.symm, h2⟩
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (fun u hu => by rw [le_antisymm hu.2 hu.1]; exact hQ0) ?_
  · refine isClosed_of_closure_subset fun t ht => ?_
    have htd : t ∈ Icc 0 d := closure_minimal inter_subset_right isClosed_Icc ht
    refine ⟨fun u hu => ?_, htd⟩
    have hlt : ∀ u, 0 ≤ u → u < t → u ∈ Q := fun u hu0 hut => by
      obtain ⟨t', h1, h2⟩ := mem_closure_iff_nhds.1 ht _ (Ioi_mem_nhds hut)
      exact h2.1 u ⟨hu0, (mem_Ioi.1 h1).le⟩
    rcases hu.2.lt_or_eq with h1 | rfl
    · exact hlt u hu.1 h1
    rcases hu.1.eq_or_lt with h1 | hu0
    · rw [← h1]; exact hQ0
    -- the limit of the lifted half-open segment
    haveI : Nonempty E := ⟨x⟩
    choose! w hw1 hw2 hw3 using hlt
    have hwc : ContinuousOn w (Ico 0 u) := by
      intro s hs
      obtain ⟨s₁, h1, h2⟩ := exists_between hs.2
      obtain ⟨f, k1, k2, k3, k4⟩ := hw2 s₁ (hs.1.trans h1.le) h2
      rw [h0, hw1 s₁ (hs.1.trans h1.le) h2] at k1 k4
      have key : ∀ v ∈ Icc 0 s₁, w v = f (g • imAxisPt v) := fun v hv => by
        obtain ⟨f', l1, l2, l3, l4⟩ := hw2 v hv.1 (hv.2.trans_lt h2)
        rw [h0, hw1 v hv.1 (hv.2.trans_lt h2)] at l1 l4
        have hsub : seg (g • imAxisPt 0) (g • imAxisPt v) ⊆ seg (g • imAxisPt 0) (g • imAxisPt s₁) :=
          seg_subset (left_mem _ _) (axis_mem_seg hv.1 hv.2)
        have := (T2Space.isSeparatedMap D).eqOn_of_comp_eqOn H.isLocallyInjective (isPreconnected_seg _ _) l1 (k1.mono hsub)
          (fun z hz => by rw [Function.comp, Function.comp, l4 z hz, k4 z (hsub hz)]) (left_mem _ _)
          (by rw [← h0, l2, k2]) (right_mem _ _)
        rw [← this, ← l3, hw1 v hv.1 (hv.2.trans_lt h2)]
      have hc : ContinuousOn (fun v => f (g • imAxisPt v)) (Icc 0 s₁) :=
        k1.comp (continuous_axis g).continuousOn fun v hv => axis_mem_seg hv.1 hv.2
      have h3 : ContinuousWithinAt w (Icc 0 s₁) s := (hc s ⟨hs.1, h1.le⟩).congr key (key s ⟨hs.1, h1.le⟩)
      refine h3.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with v hv hv'
      exact ⟨hv.1, (mem_Iio.1 hv').le⟩
    obtain ⟨m, hm⟩ := HC g u w hu0 hwc fun s hs => hw1 s hs.1 hs.2
    have hIco : Ico 0 u ∈ 𝓝[<] u := Ico_mem_nhdsLT hu0
    have hDm : D m = g • imAxisPt u := by
      refine tendsto_nhds_unique ((hD.tendsto m).comp hm) ?_
      refine (((continuous_axis g).tendsto u).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hIco] with s hs using (hw1 s hs.1 hs.2).symm
    obtain ⟨ε, k, τ, P⟩ := H m
    obtain ⟨s, hs1, hs2⟩ := ((hm.eventually (P.nbh_mem_nhds P.self_mem)).and hIco).exists
    exact step P hs1 hs2.1 hs2.2.le htd.2 (hw1 s hs2.1 hs2.2) (hw2 s hs2.1 hs2.2) (hw3 s hs2.1 hs2.2)
      (by rw [← hDm]; exact Metric.mem_ball_self P.pos)
  · rintro t ⟨ht, ht0, htd⟩ y hy
    obtain ⟨m, h1, h2, h3⟩ := ht t (right_mem_Icc.2 ht0)
    obtain ⟨ε, k, τ, P⟩ := H m
    have hε := P.pos
    refine ⟨min y (min d (t + ε / 2)), fun u hu => ?_, lt_min hy (lt_min htd (by linarith)), min_le_left _ _⟩
    rcases le_or_gt u t with h4 | h4
    · exact ht u ⟨hu.1, h4⟩
    · have h5 := hu.2.trans (min_le_right _ _)
      refine step P P.self_mem ht0 h4.le (h5.trans (min_le_left _ _)) h1 h2 h3 ?_
      rw [Metric.mem_ball, h1, dist_axis, abs_of_pos (by linarith)]
      linarith [h5.trans (min_le_right _ _)]

omit [T2Space E] in
/-- **The ends of the lifts from `x` are an open set.** -/
theorem eventually_lifts_right (hD : Continuous D) (H : LocalPieces D) {x y : E} (h : Lifts D x y) : ∀ᶠ y' in 𝓝 y, Lifts D x y' := by
  obtain ⟨g, d, hd, h0, hy⟩ := exists_axis_zero (D x) (D y)
  have hh := h
  obtain ⟨f, k1, k2, k3, k4⟩ := h
  rw [h0, hy] at k1 k4
  set w : ℝ → E := fun t => f (g • imAxisPt t) with hw
  have hwc : ContinuousOn w (Icc 0 d) := k1.comp (continuous_axis g).continuousOn fun v hv => axis_mem_seg hv.1 hv.2
  have hDw : ∀ t ∈ Icc 0 d, D (w t) = g • imAxisPt t := fun t ht => k4 _ (axis_mem_seg ht.1 ht.2)
  have hw0 : w 0 = x := by rw [hw]; simp only; rw [← h0, k2]
  have hwd : w d = y := by rw [hw]; simp only; rw [← hy, k3]
  have hxw : ∀ t ∈ Icc 0 d, Lifts D x (w t) := fun t ht => by
    have hsub : seg (g • imAxisPt 0) (g • imAxisPt t) ⊆ seg (g • imAxisPt 0) (g • imAxisPt d) :=
      seg_subset (left_mem _ _) (axis_mem_seg ht.1 ht.2)
    refine ⟨f, ?_, k2, ?_, ?_⟩ <;> rw [hDw t ht]
    · rw [h0]; exact k1.mono hsub
    · rw [h0]; exact fun z hz => k4 z (hsub hz)
  set Q : Set ℝ := {t | ∀ᶠ y' in 𝓝 (w t), Lifts D x y'} with hQ
  have step : ∀ {c : E} {ε : ℝ} {k : PSL(2, ℝ)} {τ : ℍ → E} {t u : ℝ}, Piece D c ε k τ → 0 ≤ t → t ≤ u → u ≤ d →
      w t ∈ nbh D c ε k τ → w u ∈ nbh D c ε k τ → t ∈ Q → u ∈ Q := by
    intro c ε k τ t u P ht htu hud h1 h2 h3
    have hz : D (w t) ∈ seg (D x) (D (w u)) := by
      rw [h0, hDw t ⟨ht, htu.trans hud⟩, hDw u ⟨ht.trans htu, hud⟩]; exact axis_mem_seg ht htu
    obtain ⟨θ, hθ⟩ := exists_segPt hz
    set ζ : E → ℍ := fun y' => segPt (D x) (D y') θ
    have hζc : Tendsto ζ (𝓝 (w u)) (𝓝 (D (w t))) := by
      rw [hθ]
      exact ((continuous_segPt_left θ).comp (continuous_const.prodMk hD)).tendsto (w u)
    have h4 : ∀ᶠ y' in 𝓝 (w u), y' ∈ nbh D c ε k τ := P.nbh_mem_nhds h2
    have h5 : ∀ᶠ y' in 𝓝 (w u), ζ y' ∈ halfBall k (D c) ε := by
      refine (hζc.eventually (Metric.isOpen_ball.mem_nhds (P.apply_mem h1).1)).and ?_
      have h6 : 0 ≤ (k • D (w t)).re := (P.apply_mem h1).2
      rcases h6.eq_or_lt with h6 | h6
      · obtain ⟨r, P'⟩ := P.sub hD h1
        have h7 := (hxw t ⟨ht, htu.trans hud⟩).symm.re_nonneg P' h6.symm
        filter_upwards [h4] with y' hy'
        exact re_nonneg_of_mem_seg (segPt_mem _ _ θ) h7 (P.apply_mem hy').2
      · filter_upwards [hζc.eventually ((continuous_smul_re k).continuousAt.eventually (lt_mem_nhds h6))] with y' hy'
        exact le_of_lt hy'
    have h6 : Tendsto (fun y' => τ (ζ y')) (𝓝 (w u)) (𝓝 (w t)) := by
      have h7 := (P.continuousOn _ (P.apply_mem h1)).tendsto
      rw [P.section_apply h1] at h7
      exact h7.comp (tendsto_nhdsWithin_iff.2 ⟨hζc, h5⟩)
    change ∀ᶠ y' in 𝓝 (w u), Lifts D x y'
    filter_upwards [h4, h5, h6.eventually h3] with y' h7 h8 h9
    exact Lifts.trans (by rw [P.apply_section _ h8]; exact segPt_mem _ _ θ) h9 (P.lifts (P.section_mem h8) h7)
  set Q' : Set ℝ := {t | ∀ u ∈ Icc 0 t, u ∈ Q} with hQ'
  have hQ0 : (0 : ℝ) ∈ Q := by
    rw [hQ, mem_setOf_eq, hw0]
    obtain ⟨ε, k, τ, P⟩ := H x
    filter_upwards [P.nbh_mem_nhds P.self_mem] with y' hy' using P.lifts P.self_mem hy'
  suffices hs : Icc 0 d ⊆ Q' by
    have := hs (right_mem_Icc.2 hd) d (right_mem_Icc.2 hd)
    rwa [hQ, mem_setOf_eq, hwd] at this
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (fun u hu => by rw [le_antisymm hu.2 hu.1]; exact hQ0) ?_
  · refine isClosed_of_closure_subset fun t ht => ?_
    have htd : t ∈ Icc 0 d := closure_minimal inter_subset_right isClosed_Icc ht
    refine ⟨fun u hu => ?_, htd⟩
    obtain ⟨ε, k, τ, P⟩ := H (w u)
    have hud : u ∈ Icc 0 d := ⟨hu.1, hu.2.trans htd.2⟩
    have h1 := hwc u hud (P.nbh_mem_nhds P.self_mem)
    obtain ⟨V, hV, hV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    rcases hu.2.lt_or_eq with h2 | rfl
    · obtain ⟨t', h1, h2⟩ := mem_closure_iff_nhds.1 ht _ (Ioi_mem_nhds h2)
      exact h2.1 u ⟨hu.1, (mem_Ioi.1 h1).le⟩
    · obtain ⟨t', h3, h4, h5⟩ := mem_closure_iff_nhds.1 ht _ hV
      rcases le_total u t' with h6 | h6
      · exact h4 u ⟨hu.1, h6⟩
      · exact step P h5.1 h6 hud.2 (hV' ⟨h3, h5⟩) P.self_mem (h4 t' (right_mem_Icc.2 h5.1))
  · rintro t ⟨ht, ht0, htd⟩ y' hy'
    obtain ⟨ε, k, τ, P⟩ := H (w t)
    have h1 := hwc t ⟨ht0, htd.le⟩ (P.nbh_mem_nhds P.self_mem)
    obtain ⟨V, hV, hV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨min y' (min d (t + δ / 2)), fun u hu => ?_, lt_min hy' (lt_min htd (by linarith)), min_le_left _ _⟩
    rcases le_or_gt u t with h4 | h4
    · exact ht u ⟨hu.1, h4⟩
    · have h5 := hu.2.trans (min_le_right _ _)
      have h6 := h5.trans (min_le_left _ _)
      refine step P ht0 h4.le h6 P.self_mem (hV' ⟨hball ?_, hu.1, h6⟩) (ht t (right_mem_Icc.2 ht0))
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith [h5.trans (min_le_right _ _)]

variable [PreconnectedSpace E]

/-- **Every segment lifts** (`GX.HypSeg.lifts` without a uniform radius): `D : E → ℍ` continuous on a connected Hausdorff space, with a
piece around each point, the geodesics of finite length having an end. -/
theorem lifts_of_complete (hD : Continuous D) (H : LocalPieces D) (HC : GeodComplete D) (x y : E) : Lifts D x y := by
  have hopen : IsOpen {y | Lifts D x y} := isOpen_iff_mem_nhds.2 fun y hy => eventually_lifts_right hD H hy
  have hx : Lifts D x x := by obtain ⟨ε, g, τ, P⟩ := H x; exact P.lifts P.self_mem P.self_mem
  have hclosed : IsClosed {y | Lifts D x y} := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have h1 : ∃ᶠ p : E × E in 𝓝 x ×ˢ 𝓝 y, Lifts D p.1 p.2 := by
      have : Tendsto (fun y' => (x, y')) (𝓝 y) (𝓝 x ×ˢ 𝓝 y) := by rw [← nhds_prod_eq]; exact (Continuous.prodMk_right x).tendsto y
      exact this.frequently (mem_closure_iff_frequently.1 hy)
    obtain ⟨m, h2, h3, h4⟩ := reach hD H HC (hD.tendsto y) h1
    obtain ⟨ε, g, τ, P⟩ := H y
    have hm : m ∈ nbh D y ε g τ := by
      refine P.mem_of_closure hD (mem_closure_iff_frequently.2 ?_) (by rw [h2]; exact Metric.mem_ball_self P.pos)
      have h5 : ∀ᶠ p : E × E in 𝓝 m ×ˢ 𝓝 y, D p.1 ∈ Metric.ball (D y) ε ∧ p.2 ∈ nbh D y ε g τ :=
        ((hD.tendsto m).comp tendsto_fst |>.eventually (by rw [h2]; exact Metric.ball_mem_nhds _ P.pos)).and
          (tendsto_snd.eventually (P.nbh_mem_nhds P.self_mem))
      exact tendsto_fst.frequently ((h4.and_eventually h5).mono fun p hp => hp.1.symm.mem_nbh hD P hp.2.2 hp.2.1)
    exact P.injOn hm P.self_mem h2 ▸ h3
  exact eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, hx⟩) y

theorem isClosedEmbedding_of_lifts (hD : Continuous D) (H : LocalPieces D) (HC : GeodComplete D) : IsClosedEmbedding D := by
  have L := lifts_of_complete hD H HC
  have hi : Function.Injective D := fun x y h => by
    obtain ⟨s, -, h2, h3, -⟩ := L x y
    rw [← h2, ← h3, h]
  refine ⟨⟨isInducing_iff_nhds.2 fun x => le_antisymm (hD.tendsto x).le_comap fun U hU => ?_, hi⟩, ?_⟩
  · obtain ⟨ε, g, τ, P⟩ := H x
    have h1 : τ ⁻¹' U ∈ 𝓝[halfBall g (D x) ε] (D x) := P.continuousOn (D x) P.center_mem (by rwa [P.center])
    obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
    refine ⟨V ∩ Metric.ball (D x) ε, inter_mem hV (Metric.ball_mem_nhds _ P.pos), fun y hy => ?_⟩
    have h2 := (L x y).mem_nbh hD P P.self_mem hy.2
    have h3 : τ (D y) ∈ U := hVU ⟨hy.1, P.apply_mem h2⟩
    rwa [P.section_apply h2] at h3
  · refine isClosed_of_closure_subset fun b hb => ?_
    obtain ⟨_, ⟨x, rfl⟩⟩ := closure_nonempty_iff.1 ⟨b, hb⟩
    haveI : (comap D (𝓝 b)).NeBot := by
      rw [comap_neBot_iff_frequently]
      exact mem_closure_iff_frequently.1 hb
    have h1 : ∃ᶠ p : E × E in 𝓝 x ×ˢ comap D (𝓝 b), Lifts D p.1 p.2 := by
      haveI : (𝓝 x ×ˢ comap D (𝓝 b)).NeBot := Filter.NeBot.prod inferInstance inferInstance
      exact Filter.Eventually.frequently (Eventually.of_forall fun p => L p.1 p.2)
    obtain ⟨m, hm, -⟩ := reach hD H HC tendsto_comap h1
    exact ⟨m, hm⟩

theorem geodConvex_of_lifts (hD : Continuous D) (H : LocalPieces D) (HC : GeodComplete D) : GeodConvex (range D) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
  obtain ⟨s, -, -, -, h⟩ := lifts_of_complete hD H HC x y
  exact ⟨s z, h z hz⟩

end HypSeg

/-! ## 3. Complete metrics -/

namespace HypSeg

/-- A curve of `ℍ` that is near each point of `[0, a[` on a geodesic, by its arc length, is on one geodesic. -/
theorem exists_smul_axis {v : ℝ → ℍ} {a : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Ico 0 a, ∃ g : PSL(2, ℝ), ∀ᶠ s in 𝓝[Ico 0 a] t, v s = g • imAxisPt s) :
    ∃ g : PSL(2, ℝ), ∀ s ∈ Ico 0 a, v s = g • imAxisPt s := by
  haveI : PreconnectedSpace (Ico 0 a) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ico
  haveI : Nonempty (Ico 0 a) := ⟨⟨0, le_rfl, ha⟩⟩
  let L : LocalMaps PSL(2, ℝ) ℍ (Ico 0 a) :=
    { φ := fun _ s => imAxisPt s.1
      src := fun _ => univ
      isOpen_src := fun _ => isOpen_univ
      mem_src := fun _ => mem_univ _
      rigid := fun x y _ g g' H => by
        obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 H
        have hy := y.2
        have h0 : 0 < min (ε / 2) ((a - y) / 2) := lt_min (by linarith) (by linarith [hy.2])
        have h1 := min_le_left (ε / 2) ((a - y) / 2)
        have h2 := min_le_right (ε / 2) ((a - y) / 2)
        set r := min (ε / 2) ((a - y) / 2)
        have h3 := @H ⟨y + r, by linarith [hy.1], by linarith [hy.2]⟩ (by
          rw [Subtype.dist_eq, Real.dist_eq]
          change |(y : ℝ) + r - y| < ε
          rw [add_sub_cancel_left, abs_of_pos h0]; linarith)
        have h4 := @H y (by simpa using hε)
        exact psl_eq_of_two h4 h3 fun h => by have := imAxisPt_injective h; simp only at this; linarith
      compat := fun _ _ _ _ _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩ }
  have h1 : L.IsDev fun s : Ico 0 a => imAxisPt s.1 := fun _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  have h2 : L.IsDev fun s : Ico 0 a => v s.1 := fun s => by
    obtain ⟨g, hg⟩ := h s.1 s.2
    refine ⟨g, ?_⟩
    rw [eventually_nhds_subtype_iff _ s (fun s => v s = g • imAxisPt s)]
    exact hg
  obtain ⟨g, hg⟩ := h1.exists_smul h2
  exact ⟨g, fun s hs => hg ⟨s, hs⟩⟩

end HypSeg

namespace GeodesicBoundaryStructure

open HypSeg

universe u
variable {S : Type u} [TopologicalSpace S]

section Defs
variable (A : GeodesicBoundaryStructure S)

/-- **`c : [0, a[ → S` is a geodesic of `S` of length `a`, by its arc length**: in each chart, near each of its points, it is
`s ↦ g (i eˢ)`, `g ∈ PSL(2, ℝ)`. It may touch the boundary, and then it is in it. -/
def IsGeodesicOn (c : ℝ → S) (a : ℝ) : Prop := ∀ t ∈ Ico 0 a, ∀ e ∈ A.atlas, c t ∈ e.source →
  ∃ g : PSL(2, ℝ), ∀ᶠ s in 𝓝[Ico 0 a] t, c s ∈ e.source ∧ (e (c s)).1 = g • imAxisPt s

/-- **The metric is complete**: every geodesic `[0, a[ → S` of finite length has an end in `S`. It is the condition of the theorem of
Hopf, Rinow and Cohn-Vossen. A geodesic that arrives at the boundary has its end there. -/
def IsComplete : Prop := ∀ (a : ℝ) (c : ℝ → S), 0 < a → A.IsGeodesicOn c a → ∃ p, Tendsto c (𝓝[<] a) (𝓝 p)

/-- **The metric has a cusp**: there is a local isometry from an annulus `{Im z > r} / (z ↦ z + 1)` of `ℍ / (z ↦ z + 1)` to `S`. The
circles `Im z = y` of this annulus have the length `1 / y`, which tends to `0`. -/
def HasCusp : Prop := ∃ (r : ℝ) (u : ℍ → S), (∀ z : ℍ, r < z.im → ∀ e ∈ A.atlas, u z ∈ e.source →
  ∃ g : PSL(2, ℝ), ∀ᶠ w in 𝓝 z, u w ∈ e.source ∧ (e (u w)).1 = g • w) ∧ ∀ z : ℍ, r < z.im → u (pslMk (slUpper 1) • z) = u z

end Defs

variable {A : GeodesicBoundaryStructure S}

/-- A map to `S` that is continuous in a chart. -/
theorem tendsto_of_chart {X : Type*} {f : X → S} {F : Filter X} {x : X} {e : OpenPartialHomeomorph S HypHalf} (hx : f x ∈ e.source)
    {φ : X → ℍ} (hφ : Tendsto φ F (𝓝 (e (f x)).1)) (h : ∀ᶠ w in F, f w ∈ e.source ∧ (e (f w)).1 = φ w) : Tendsto f F (𝓝 (f x)) := by
  have h1 : Tendsto (fun w => e (f w)) F (𝓝 (e (f x))) :=
    tendsto_subtype_rng.2 (hφ.congr' (h.mono fun w hw => hw.2.symm))
  have h2 := (e.symm.continuousAt (e.map_source hx)).tendsto.comp h1
  rw [e.left_inv hx] at h2
  exact h2.congr' (h.mono fun w hw => e.left_inv hw.1)

theorem IsGeodesicOn.continuousOn {c : ℝ → S} {a : ℝ} (h : A.IsGeodesicOn c a) : ContinuousOn c (Ico 0 a) := fun t ht => by
  obtain ⟨g, hg⟩ := h t ht _ (A.chart_mem (c t)) (A.mem_chart (c t))
  refine tendsto_of_chart (A.mem_chart (c t)) (φ := fun s => g • imAxisPt s) ?_ hg
  rw [(hg.self_of_nhdsWithin ht).2]
  exact ((continuous_axis g).tendsto t).mono_left nhdsWithin_le_nhds

variable {s₀ : S} {dev : UniversalCover S s₀ → ℍ}

theorem IsDevelopingMap.localPieces (hdev : A.IsDevelopingMap s₀ dev) : LocalPieces dev := fun x => by
  obtain ⟨r, hr, V, hV, H⟩ := hdev.exists_local_pieces x.pt
  obtain ⟨g, τ, P, -⟩ := H x (mem_of_mem_nhds hV) r hr le_rfl
  exact ⟨r, g, τ, P⟩

/-- In a complete surface the geodesics of the universal cover have an end. -/
theorem IsComplete.geodComplete (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) : GeodComplete dev := by
  haveI := A.locPathConnectedSpace
  intro g a w ha hw hg
  obtain ⟨p, hp⟩ := hc a (fun s => (w s).pt) ha fun t ht e he hte => by
    obtain ⟨k, hk⟩ := hdev e he (w t) hte
    refine ⟨k⁻¹ * g, ?_⟩
    filter_upwards [(hw t ht).eventually hk, (hw t ht).eventually
      ((e.open_source.preimage UniversalCover.continuous_proj).mem_nhds hte), self_mem_nhdsWithin] with s h1 h2 h3
    refine ⟨h2, ?_⟩
    rw [mul_smul, ← hg s h3, h1, inv_smul_smul]
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  obtain ⟨U, hU, hpU, Sh, hSo, hSi, -, hSs, hSd, hSc⟩ := GX.IsEvenlyCovered.exists_sheets (hcov p)
  obtain ⟨b, hb, hbU⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha).1 (inter_mem (hp (hU.mem_nhds hpU)) (Ico_mem_nhdsLT ha))
  have hK : IsPreconnected (w '' Ioo b a) := isPreconnected_Ioo.image _ (hw.mono fun s hs => (hbU hs).2)
  obtain ⟨s₁, hs₁⟩ := exists_between hb.2
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hSc (show w s₁ ∈ _ from (hbU hs₁).1))
  have hKi : w '' Ioo b a ⊆ Sh i := by
    refine hK.subset_left_of_subset_union (hSo i) (isOpen_iUnion fun j : {j // j ≠ i} => hSo j.1) ?_ ?_ ⟨_, ⟨s₁, hs₁, rfl⟩, hi⟩
    · rw [disjoint_iUnion_right]
      exact fun j => hSd j.2.symm
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hSc (show w s ∈ _ from (hbU hs).1))
      by_cases h : j = i
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  obtain ⟨m, hm, hmp⟩ := hSs i hpU
  refine ⟨m, fun N hN => ?_⟩
  have h1 := UniversalCover.isOpenMap_proj.image_mem_nhds (inter_mem hN ((hSo i).mem_nhds hm))
  rw [hmp] at h1
  rw [mem_map]
  filter_upwards [hp h1, Ioo_mem_nhdsLT hb.2] with s hs hs'
  obtain ⟨y, ⟨hy, hy'⟩, hys⟩ := hs
  have := hSi i hy' (hKi ⟨s, hs', rfl⟩) hys
  rw [mem_preimage, ← this]; exact hy

section Complete
variable [T2Space S]

/-- **Every segment lifts**, for a complete metric. -/
theorem IsComplete.lifts (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) (x y : UniversalCover S s₀) : Lifts dev x y :=
  haveI := A.t2Space_cover s₀
  lifts_of_complete hdev.continuous hdev.localPieces (hc.geodComplete hdev) x y

/-- **The developing map of a complete metric is a closed embedding.** -/
theorem IsComplete.isClosedEmbedding (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) : IsClosedEmbedding dev :=
  haveI := A.t2Space_cover s₀
  isClosedEmbedding_of_lifts hdev.continuous hdev.localPieces (hc.geodComplete hdev)

/-- **The image of the developing map of a complete metric is geodesically convex.** -/
theorem IsComplete.geodConvex (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) : GeodConvex (range dev) :=
  haveI := A.t2Space_cover s₀
  geodConvex_of_lifts hdev.continuous hdev.localPieces (hc.geodComplete hdev)

end Complete

/-- A geodesic of `S`, on the universal cover. -/
theorem IsGeodesicOn.exists_lift [PathConnectedSpace S] {c : ℝ → S} {a : ℝ} (ha : 0 < a) (h : A.IsGeodesicOn c a)
    (hdev : A.IsDevelopingMap s₀ dev) : ∃ (w : ℝ → UniversalCover S s₀) (g : PSL(2, ℝ)), ContinuousOn w (Ico 0 a) ∧
      (∀ s ∈ Ico 0 a, (w s).pt = c s) ∧ ∀ s ∈ Ico 0 a, dev (w s) = g • imAxisPt s := by
  haveI := A.locPathConnectedSpace
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  haveI : LocPathConnectedSpace (Iio a) := isOpen_Iio.locPathConnectedSpace
  haveI : ContractibleSpace (Iio a) := (convex_Iio a).contractibleSpace ⟨0, ha⟩
  have hm : ∀ s : Iio a, max 0 s.1 ∈ Ico 0 a := fun s => ⟨le_max_left _ _, max_lt ha s.2⟩
  let f : C(Iio a, S) := ⟨fun s => c (max 0 s.1), h.continuousOn.comp_continuous (by fun_prop) hm⟩
  obtain ⟨x, hx⟩ := UniversalCover.proj_surjective (Y := S) (y₀ := s₀) (f ⟨0, ha⟩)
  obtain ⟨W, ⟨-, hW⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f ⟨0, ha⟩ x hx
  have hW' : ∀ s, (W s).pt = c (max 0 s.1) := fun s => congrFun hW s
  classical
  let w : ℝ → UniversalCover S s₀ := fun s => if h : s < a then W ⟨s, h⟩ else x
  have hw : ∀ s (h : s < a), w s = W ⟨s, h⟩ := fun s h => dif_pos h
  have hwc : ContinuousOn w (Ico 0 a) := by
    have : ContinuousOn w (Iio a) := by
      rw [continuousOn_iff_continuous_restrict]
      exact W.continuous.congr fun s => (hw s.1 s.2).symm
    exact this.mono fun s hs => hs.2
  have hwp : ∀ s ∈ Ico 0 a, (w s).pt = c s := fun s hs => by rw [hw s hs.2, hW', max_eq_right hs.1]
  obtain ⟨g, hg⟩ := exists_smul_axis (v := fun s => dev (w s)) ha fun t ht => by
    have hte := A.mem_chart (w t).pt
    obtain ⟨k, hk⟩ := hdev _ (A.chart_mem (w t).pt) (w t) hte
    obtain ⟨g, hg⟩ := h t ht _ (A.chart_mem (w t).pt) (by rw [← hwp t ht]; exact hte)
    refine ⟨k * g, ?_⟩
    filter_upwards [(hwc t ht).eventually hk, hg, self_mem_nhdsWithin] with s h1 h2 h3
    rw [h1, hwp s h3, h2.2, mul_smul]
  exact ⟨w, g, hwc, hwp, hg⟩

/-- **Pieces of one radius imply completeness.** -/
theorem isComplete_of_pieces [T2Space S] [PathConnectedSpace S] (hdev : A.IsDevelopingMap s₀ dev) {ε : ℝ}
    (H : UniformPieces dev ε) : A.IsComplete := by
  haveI := A.t2Space_cover s₀
  intro a c ha h
  obtain ⟨w, g, hwc, hwp, hg⟩ := h.exists_lift ha hdev
  have hε : 0 < ε := by obtain ⟨k, τ, P⟩ := H (UniversalCover.base s₀); exact P.pos
  set s₁ := max 0 (a - ε / 2) with hs₁
  have h1 : s₁ < a := max_lt ha (by linarith)
  have h0 : 0 ≤ s₁ := le_max_left _ _
  have h2 : a - ε / 2 ≤ s₁ := le_max_right _ _
  obtain ⟨k, τ, P⟩ := H (w s₁)
  have hsub : Ico s₁ a ⊆ Ico 0 a := Ico_subset_Ico_left h0
  have hD : ∀ s ∈ Icc s₁ a, g • imAxisPt s ∈ Metric.ball (dev (w s₁)) ε := fun s hs => by
    rw [hg s₁ ⟨h0, h1⟩, Metric.mem_ball, dist_axis, abs_of_nonneg (by linarith [hs.1])]
    linarith [hs.2]
  have h3 : w '' Ico s₁ a ⊆ nbh dev (w s₁) ε k τ := by
    refine P.subset_of_isPreconnected hdev.continuous (isPreconnected_Ico.image _ (hwc.mono hsub)) ?_
      ⟨s₁, left_mem_Ico.2 h1, rfl⟩ P.self_mem
    rintro _ ⟨s, hs, rfl⟩
    rw [hg s (hsub hs)]; exact hD s (Ico_subset_Icc_self hs)
  have h4 : ∀ᶠ s in 𝓝[<] a, s ∈ Ico s₁ a := Ico_mem_nhdsLT h1
  have hlim : Tendsto (fun s => g • imAxisPt s) (𝓝[<] a) (𝓝 (g • imAxisPt a)) :=
    ((continuous_axis g).tendsto a).mono_left nhdsWithin_le_nhds
  have h5 : ∀ᶠ s in 𝓝[<] a, g • imAxisPt s ∈ halfBall k (dev (w s₁)) ε := by
    filter_upwards [h4] with s hs
    rw [← hg s (hsub hs)]; exact P.apply_mem (h3 ⟨s, hs, rfl⟩)
  have h6 : g • imAxisPt a ∈ halfBall k (dev (w s₁)) ε :=
    ⟨hD a (right_mem_Icc.2 h1.le), (isClosed_half k).mem_of_tendsto hlim (h5.mono fun s hs => hs.2)⟩
  have h7 : Tendsto (fun s => τ (g • imAxisPt s)) (𝓝[<] a) (𝓝 (τ (g • imAxisPt a))) :=
    (P.continuousOn _ h6).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, h5⟩)
  refine ⟨_, ((UniversalCover.continuous_proj.tendsto _).comp h7).congr' ?_⟩
  filter_upwards [h4] with s hs
  rw [Function.comp, ← hg s (hsub hs), P.section_apply (h3 ⟨s, hs, rfl⟩)]
  exact hwp s (hsub hs)

/-- **A metric on a compact surface is complete.** -/
theorem isComplete_of_compact [CompactSpace S] [T2Space S] [ConnectedSpace S] (A : GeodesicBoundaryStructure S) : A.IsComplete := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨-, dev, hdev, -⟩ := A.exists_isHolonomy s₀
  obtain ⟨ε, -, H⟩ := hdev.exists_pieces
  exact isComplete_of_pieces hdev fun x => (H x).imp fun g h => h.imp fun τ h => h.1

/-- **Complete iff developed onto a closed set**: the metric is complete iff a developing map is a closed embedding in `ℍ`, that is, iff
the universal cover with the distance of `ℍ` is a complete space. -/
theorem isComplete_iff_isClosedEmbedding [T2Space S] [PathConnectedSpace S] (hdev : A.IsDevelopingMap s₀ dev) :
    A.IsComplete ↔ IsClosedEmbedding dev := by
  refine ⟨fun hc => hc.isClosedEmbedding hdev, fun hE a c ha h => ?_⟩
  obtain ⟨w, g, hwc, hwp, hg⟩ := h.exists_lift ha hdev
  have hlim : Tendsto (fun s => g • imAxisPt s) (𝓝[<] a) (𝓝 (g • imAxisPt a)) :=
    ((continuous_axis g).tendsto a).mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ s in 𝓝[<] a, dev (w s) = g • imAxisPt s := by
    filter_upwards [Ico_mem_nhdsLT ha] with s hs using hg s hs
  obtain ⟨m, hm⟩ := hE.isClosed_range.mem_of_tendsto hlim (h1.mono fun s hs => ⟨w s, hs⟩)
  rw [← hm] at hlim
  have h2 : Tendsto w (𝓝[<] a) (𝓝 m) := hE.isEmbedding.tendsto_nhds_iff.2 (hlim.congr' (h1.mono fun s hs => hs.symm))
  refine ⟨m.pt, ((UniversalCover.continuous_proj.tendsto m).comp h2).congr' ?_⟩
  filter_upwards [Ico_mem_nhdsLT ha] with s hs using hwp s hs

end GeodesicBoundaryStructure

/-! ## 4. Cusps -/

namespace HypSeg

/-- An element that preserves a closed convex set and has no fixed point in it has none in `ℍ`. -/
theorem smul_ne_of_forall_ne {Y : Set ℍ} (hY : IsClosed Y) (hc : GeodConvex Y) (hne : Y.Nonempty) {g : PSL(2, ℝ)}
    (hg : ∀ z ∈ Y, g • z ∈ Y) (h : ∀ z ∈ Y, g • z ≠ z) (c : ℍ) : g • c ≠ c := by
  intro hgc
  obtain ⟨p, hp, hmin⟩ := hY.exists_infDist_eq_dist hne c
  have h1 : dist c (g • p) = dist c p := by conv_lhs => rw [← hgc, dist_psl_smul]
  have h3 := dist_segPt_lt (h p hp).symm rfl h1 (t := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  have h4 := Metric.infDist_le_dist_of_mem (x := c) (hc p hp _ (hg p hp) (segPt_mem p (g • p) ⟨1 / 2, by norm_num, by norm_num⟩))
  linarith

/-- **A convex set that contains the points `z₀ + n`, `n ∈ ℤ`, contains a horoball.** -/
theorem horoball_subset {Y : Set ℍ} (hc : GeodConvex Y) (z₀ : ℍ) (h : ∀ n : ℤ, ∃ w ∈ Y, w.re = z₀.re + n ∧ w.im = z₀.im) {w : ℍ}
    (hw : z₀.im + 1 < w.im) : w ∈ Y := by
  have hy := z₀.im_pos
  set n := ⌊w.re - z₀.re⌋
  set t := Int.fract (w.re - z₀.re) with ht
  have ht0 : 0 ≤ t := Int.fract_nonneg _
  have ht1 : t < 1 := Int.fract_lt_one _
  have hre : w.re = z₀.re + n + t := by have := Int.floor_add_fract (w.re - z₀.re); linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (w.im ^ 2 + 1)
  have hN1 : (1 : ℝ) < N := by nlinarith
  obtain ⟨p₀, h0, a0, b0⟩ := h n
  obtain ⟨p₁, h1, a1, b1⟩ := h (n + 1)
  obtain ⟨q₀, h2, a2, b2⟩ := h (n - N)
  obtain ⟨q₁, h3, a3, b3⟩ := h (n + N)
  push_cast at a0 a1 a2 a3
  set p := segPt p₀ p₁ ⟨t, ht0, ht1.le⟩ with hp
  set θ : I := ⟨(N + t) / (2 * N), by positivity, by rw [div_le_one (by positivity)]; linarith⟩ with hθ
  have hθ' : (θ : ℝ) * (2 * N) = N + t := div_mul_cancel₀ _ (by positivity)
  set q := segPt q₀ q₁ θ with hq
  have hpY : p ∈ Y := hc _ h0 _ h1 (segPt_mem _ _ _)
  have hqY : q ∈ Y := hc _ h2 _ h3 (segPt_mem _ _ _)
  have ep : p.re = w.re := by rw [hp, segPt_re, a0, a1, hre]; ring
  have eq : q.re = w.re := by
    rw [hq, segPt_re, a2, a3, hre]; linear_combination hθ'
  have ip : p.im ^ 2 = z₀.im ^ 2 + t * (1 - t) := by rw [hp, segPt_im_sq, a0, a1, b0, b1]; ring
  have iq : q.im ^ 2 = z₀.im ^ 2 + (N + t) * (N - t) := by
    rw [hq, segPt_im_sq, a2, a3, b2, b3]
    linear_combination (2 * (N : ℝ) * (1 - θ) - (N + t)) * hθ'
  have h4 : p.im ^ 2 < w.im ^ 2 := by rw [ip]; nlinarith
  have h5 : w.im ^ 2 < q.im ^ 2 := by rw [iq]; nlinarith
  have h6 : 0 < q.im ^ 2 - p.im ^ 2 := by linarith
  refine hc _ hpY _ hqY ⟨1 - (w.im ^ 2 - p.im ^ 2) / (q.im ^ 2 - p.im ^ 2), (w.im ^ 2 - p.im ^ 2) / (q.im ^ 2 - p.im ^ 2),
    ?_, div_nonneg (by linarith) h6.le, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one h6]; linarith
  · ext
    · simp only [klein, Prod.fst_add, Prod.smul_fst, smul_eq_mul, ep, eq]; ring
    · simp only [klein, Prod.snd_add, Prod.smul_snd, smul_eq_mul, ep, eq]; field_simp; ring

theorem slUpper_zpow_smul (n : ℤ) (z : ℍ) : (pslMk (slUpper 1) ^ n • z).re = z.re + n ∧ (pslMk (slUpper 1) ^ n • z).im = z.im := by
  have hinv : (pslMk (slUpper 1))⁻¹ = pslMk (slUpper (-1)) := by rw [← slUpper_inv]; rfl
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm, zpow_add, zpow_one, mul_smul]
    obtain ⟨a, b⟩ := slUpper_smul 1 (pslMk (slUpper 1) ^ (n : ℤ) • z)
    rw [a, b, ih.1, ih.2]; push_cast; exact ⟨by ring, rfl⟩
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, mul_smul, hinv]
    obtain ⟨a, b⟩ := slUpper_smul (-1) (pslMk (slUpper 1) ^ (-(n : ℤ)) • z)
    rw [a, b, ih.1, ih.2]; push_cast; exact ⟨by ring, rfl⟩

end HypSeg

namespace GeodesicBoundaryStructure

open HypSeg

universe u
variable {S : Type u} [TopologicalSpace S] {A B : GeodesicBoundaryStructure S} {s₀ : S} {dev : UniversalCover S s₀ → ℍ}
  {h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)}

/-- **In a complete surface without cusp the holonomy of every `γ ≠ 1` is hyperbolic**, so that `x⁺(h(γ))` of l.3206 is defined. An
elliptic element would fix the point of the image nearest to its centre; if `h(γ)` is parabolic the image contains a horoball, the
quotient of which by `h(γ)` is a cusp. -/
theorem IsComplete.isHyperbolic [T2Space S] (hc : A.IsComplete) (hcusp : ¬ A.HasCusp) (H : A.IsHolonomy s₀ h)
    {γ : FundamentalGroup S s₀} (hγ : γ ≠ 1) : PSL2.IsHyperbolic (h γ) := by
  obtain ⟨dev, hdev, hh⟩ := H
  have hE := hc.isClosedEmbedding hdev
  have hconv := hc.geodConvex hdev
  have hmove : ∀ {γ : FundamentalGroup S s₀}, γ ≠ 1 → ∀ z ∈ range dev, h γ • z ≠ z := by
    rintro γ hγ _ ⟨x, rfl⟩ he
    rw [← hh] at he
    exact hγ (A.eq_one_of_deck_fix x (hE.injective he))
  have hpres : ∀ (γ : FundamentalGroup S s₀), ∀ z ∈ range dev, h γ • z ∈ range dev := by
    rintro γ _ ⟨x, rfl⟩; exact ⟨_, hh γ x⟩
  have hx₀ := mem_range_self (f := dev) (UniversalCover.base s₀)
  rcases PSL2.trichotomy (h γ) with h1 | h1 | h1 | h1
  · exact absurd (by rw [h1, one_smul]) (hmove hγ _ hx₀)
  · exfalso
    obtain ⟨α, -, -, c, hα⟩ := h1.exists_conj_slRot
    refine smul_ne_of_forall_ne hE.isClosed_range hconv ⟨_, hx₀⟩ (hpres γ) (hmove hγ) (c • UpperHalfPlane.I) ?_
    rw [hα, mul_smul, inv_smul_smul, mul_smul]
    congr 1
    ext1
    rw [pslMk_smul_uhp, coe_sl_smul, div_eq_iff (by simpa using sl_denom_ne (slRot α) UpperHalfPlane.I)]
    simp [slRot]
    linear_combination (-(Complex.sin α : ℂ)) * Complex.I_mul_I
  · exfalso
    -- an element with the holonomy `z ↦ z + 1`
    obtain ⟨δ, c, hδ⟩ : ∃ (δ : FundamentalGroup S s₀) (c : PSL(2, ℝ)), h δ = c * pslMk (slUpper 1) * c⁻¹ := by
      obtain ⟨τ, hτ, c, hc'⟩ := h1.exists_conj_slUpper
      rcases hτ with rfl | rfl
      · exact ⟨γ, c, hc'⟩
      · refine ⟨γ⁻¹, c, ?_⟩
        have : pslMk (slUpper 1) = (pslMk (slUpper (-1)))⁻¹ := by
          rw [show (pslMk (slUpper (-1)))⁻¹ = pslMk (slUpper (-1))⁻¹ from rfl, slUpper_inv, neg_neg]
        rw [map_inv, hc', this]; group
    refine hcusp ?_
    set z₀ := c⁻¹ • dev (UniversalCover.base s₀) with hz₀
    have hY : ∀ z : ℍ, z₀.im + 1 < z.im → c • z ∈ range dev := fun z hz => by
      refine horoball_subset (Y := {z | c • z ∈ range dev}) (hconv.smul c) z₀ (fun n => ?_) hz
      refine ⟨pslMk (slUpper 1) ^ n • z₀, ?_, slUpper_zpow_smul n z₀⟩
      have : c • pslMk (slUpper 1) ^ n • z₀ = h (δ ^ n) • dev (UniversalCover.base s₀) := by
        rw [map_zpow, hδ, conj_zpow, hz₀, mul_smul, mul_smul]
      rw [mem_setOf_eq, this]; exact hpres _ _ hx₀
    haveI : Nonempty (UniversalCover S s₀) := ⟨UniversalCover.base s₀⟩
    set i : ℍ → UniversalCover S s₀ := fun z => Function.invFun dev (c • z) with hi
    have hdi : ∀ z : ℍ, z₀.im + 1 < z.im → dev (i z) = c • z := fun z hz => Function.invFun_eq (hY z hz)
    have hev : ∀ z : ℍ, z₀.im + 1 < z.im → ∀ᶠ w : ℍ in 𝓝 z, z₀.im + 1 < w.im := fun z hz =>
      UpperHalfPlane.continuous_im.continuousAt.eventually (lt_mem_nhds hz)
    refine ⟨z₀.im + 1, fun z => (i z).pt, fun z hz e he hze => ?_, fun z hz => ?_⟩
    · have hic : Tendsto i (𝓝 z) (𝓝 (i z)) := by
        rw [hE.isEmbedding.tendsto_nhds_iff, hdi z hz]
        exact ((continuous_const_smul c).tendsto z).congr' ((hev z hz).mono fun w hw => (hdi w hw).symm)
      obtain ⟨k, hk⟩ := hdev e he (i z) hze
      refine ⟨k⁻¹ * c, ?_⟩
      filter_upwards [hic.eventually hk, hic.eventually ((e.open_source.preimage UniversalCover.continuous_proj).mem_nhds hze),
        hev z hz] with w h1 h2 h3
      refine ⟨h2, ?_⟩
      rw [mul_smul, ← hdi w h3, h1, inv_smul_smul]
    · have h2 : i (pslMk (slUpper 1) • z) = (UniversalCover.deckHom δ).1 (i z) := hE.injective (by
        rw [hdi _ (by rw [(slUpper_smul 1 z).2]; exact hz), hh, hdi z hz, hδ, mul_smul, inv_smul_smul, mul_smul])
      change (i (pslMk (slUpper 1) • z)).pt = (i z).pt
      rw [h2]
      exact congrFun (UniversalCover.deckHom δ).2 (i z)
  · exact h1

/-- **If all the holonomies are hyperbolic there is no cusp**: the holonomy of the circles of a cusp is conjugate to `z ↦ z + 1`. -/
theorem IsHolonomy.no_cusp [PathConnectedSpace S] (H : A.IsHolonomy s₀ h) (hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ)) :
    ¬ A.HasCusp := by
  rintro ⟨r, u, hu, hT⟩
  obtain ⟨dev, hdev, hh⟩ := H
  haveI := A.locPathConnectedSpace
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  set N : Set ℂ := {z | max 0 r < z.im} with hN
  have hNo : IsOpen N := isOpen_lt continuous_const Complex.continuous_im
  have hNc : Convex ℝ N := convex_halfSpace_im_gt _
  have hadd : ∀ z ∈ N, ∀ t : ℝ, z + t ∈ N := fun z hz t => by
    have h1 : max 0 r < z.im := hz
    change max 0 r < (z + t).im
    simpa using h1
  let p₀ : N := ⟨⟨0, max 0 r + 1⟩, by change max 0 r < max 0 r + 1; linarith⟩
  haveI : LocPathConnectedSpace N := hNo.locPathConnectedSpace
  haveI : ContractibleSpace N := hNc.contractibleSpace ⟨_, p₀.2⟩
  let i : N → ℍ := fun z => ⟨z.1, (le_max_left _ _).trans_lt z.2⟩
  have hic : Continuous i := UpperHalfPlane.isEmbedding_coe.continuous_iff.2 continuous_subtype_val
  have hir : ∀ z, r < (i z).im := fun z => (le_max_right _ _).trans_lt z.2
  let sh : N → N := fun z => ⟨z.1 + (1 : ℝ), hadd _ z.2 1⟩
  have hsh : ∀ z, i (sh z) = pslMk (slUpper 1) • i z := fun z => by
    obtain ⟨a, b⟩ := slUpper_smul 1 (i z)
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · rw [a]; change (z.1 + (1 : ℝ)).re = z.1.re + 1; simp
    · rw [b]; change (z.1 + (1 : ℝ)).im = z.1.im; simp
  have huc : Continuous fun z => u (i z) := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨g, hg⟩ := hu (i z) (hir z) _ (A.chart_mem (u (i z))) (A.mem_chart (u (i z)))
    refine tendsto_of_chart (f := fun z => u (i z)) (A.mem_chart (u (i z))) (φ := fun w => g • i w) ?_ (hic.continuousAt.eventually hg)
    rw [hg.self_of_nhds.2]
    exact ((continuous_const_smul g).comp hic).tendsto z
  obtain ⟨x, hx⟩ := UniversalCover.proj_surjective (Y := S) (y₀ := s₀) (u (i p₀))
  obtain ⟨W, ⟨-, hW⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨fun z => u (i z), huc⟩ p₀ x hx
  have hW' : ∀ z, (W z).pt = u (i z) := fun z => congrFun hW z
  -- `dev ∘ W` is one isometry
  have hrig : ∀ (y : N) (g g' : PSL(2, ℝ)), (∀ᶠ z in 𝓝 y, g • i z = g' • i z) → g = g' := fun y g g' H => by
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 H
    have h4 := @H y (by simpa using hε)
    have h3 := @H ⟨y.1 + (ε / 2 : ℝ), hadd _ y.2 _⟩ (by
      rw [Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos] <;> linarith)
    refine psl_eq_of_two h4 h3 fun e => ?_
    have : (y.1 : ℂ).re = (y.1 + (ε / 2 : ℝ)).re := congrArg UpperHalfPlane.re e
    rw [Complex.add_re, Complex.ofReal_re] at this; linarith
  let L : LocalMaps PSL(2, ℝ) ℍ N :=
    { φ := fun _ z => i z
      src := fun _ => univ
      isOpen_src := fun _ => isOpen_univ
      mem_src := fun _ => mem_univ _
      rigid := fun _ y _ g g' H => hrig y g g' H
      compat := fun _ _ _ _ _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩ }
  have h1 : L.IsDev i := fun _ => ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  have h2 : L.IsDev fun z => dev (W z) := fun z => by
    have hz := A.mem_chart (W z).pt
    obtain ⟨k, hk⟩ := hdev _ (A.chart_mem (W z).pt) (W z) hz
    obtain ⟨g, hg⟩ := hu (i z) (hir z) _ (A.chart_mem (W z).pt) (by rw [← hW']; exact hz)
    refine ⟨k * g, ?_⟩
    filter_upwards [W.continuous.continuousAt.eventually hk, hic.continuousAt.eventually hg] with w h1 h2
    have h3 := h2.2
    rw [← hW'] at h3
    rw [h1, h3, mul_smul]
  obtain ⟨g, hg⟩ := h1.exists_smul h2
  -- the deck transformation of the circles
  have hpt : ∀ z, (W (sh z)).pt = (W z).pt := fun z => by rw [hW', hW', hsh, hT _ (hir z)]
  obtain ⟨γ, hγ⟩ := exists_deck (x := W p₀) (y := W (sh p₀)) (hpt p₀).symm
  have hshc : Continuous sh := (continuous_subtype_val.add continuous_const).subtype_mk _
  have h3 : (fun z => (UniversalCover.deckHom γ).1 (W z)) = fun z => W (sh z) := by
    refine hcov.eq_of_comp_eq ((UniversalCover.deckHom γ).1.continuous.comp W.continuous) (W.continuous.comp hshc) ?_ p₀ hγ
    funext z
    exact (congrFun (UniversalCover.deckHom γ).2 (W z)).trans (hpt z).symm
  have h4 : h γ * g = g * pslMk (slUpper 1) := hrig p₀ _ _ (Eventually.of_forall fun z => by
    rw [mul_smul, ← hg, ← hh, congrFun h3 z, hg, hsh, mul_smul])
  have h5 : h γ = g * pslMk (slUpper 1) * g⁻¹ := by rw [← h4, mul_inv_cancel_right]
  have h6 : PSL2.IsParabolic (pslMk (slUpper 1)) := PSL2.isParabolic_slUpper one_ne_zero
  have h7 : PSL2.IsHyperbolic (h γ) := hhyp γ fun h0 => h6.2 (by
    rw [h0, map_one] at h5
    have : pslMk (slUpper 1) = g⁻¹ * 1 * g := by rw [h5]; group
    rw [this]; group)
  have h8 : 4 < PSL2.trSq (h γ) := h7
  rw [h5, PSL2.trSq_conj, h6.1] at h8
  exact lt_irrefl _ h8

/-- **For a complete surface: no cusp iff the holonomy of every `γ ≠ 1` is hyperbolic.** -/
theorem IsComplete.no_cusp_iff [T2Space S] [PathConnectedSpace S] (hc : A.IsComplete) (H : A.IsHolonomy s₀ h) :
    ¬ A.HasCusp ↔ ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ) :=
  ⟨fun hcusp _ hγ => hc.isHyperbolic hcusp H hγ, H.no_cusp⟩

/-- **A compact surface has no cusp.** -/
theorem no_cusp_of_compact [CompactSpace S] [T2Space S] [ConnectedSpace S] (A : GeodesicBoundaryStructure S) : ¬ A.HasCusp := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨h, H⟩ := A.exists_isHolonomy s₀
  exact H.no_cusp fun _ hγ => H.isHyperbolic hγ

end GeodesicBoundaryStructure

namespace GeodesicBoundaryStructure

open HypSeg
open ThreeArcs (circlePt)

universe u
variable {S : Type u} [TopologicalSpace S] {A B : GeodesicBoundaryStructure S} {s₀ : S} {dev a b : UniversalCover S s₀ → ℍ}
  {h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)}

section Complete
variable [T2Space S]

/-! ## 5. The image of a developing map of a complete metric -/

/-- **Around each point of the image, in a ball the radius of which depends on the point, the image is a half-ball**, bounded by a line
through the centre iff the centre is over the boundary; the preimage of the ball is embedded in `S`. -/
theorem IsComplete.exists_halfBall (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) (x : UniversalCover S s₀) :
    ∃ ε > 0, ∃ g : PSL(2, ℝ), range dev ∩ Metric.ball (dev x) ε = halfBall g (dev x) ε ∧ 0 ≤ (g • dev x).re ∧
      ((g • dev x).re = 0 → ∀ y, 0 ≤ (g • dev y).re) ∧ (∀ y, dist (dev x) (dev y) < ε → (y.pt ∈ A.bdry ↔ (g • dev y).re = 0)) ∧
      ∀ y y', dist (dev x) (dev y) < ε → dist (dev x) (dev y') < ε → y.pt = y'.pt → y = y' := by
  haveI := A.t2Space_cover s₀
  obtain ⟨ε, hε, V, hV, H⟩ := hdev.exists_local_pieces x.pt
  obtain ⟨g, τ, P, h1, h2⟩ := H x (mem_of_mem_nhds hV) ε hε le_rfl
  have hn : ∀ y, dist (dev x) (dev y) < ε → y ∈ nbh dev x ε g τ := fun y hy =>
    (hc.lifts hdev x y).mem_nbh hdev.continuous P P.self_mem (Metric.mem_ball'.2 hy)
  refine ⟨ε, hε, g, ?_, P.mem_half, fun h0 y => (hc.lifts hdev x y).re_nonneg P h0, fun y hy => h2 y (hn y hy),
    fun y y' hy hy' h => h1 (hn y hy) (hn y' hy') h⟩
  ext z
  constructor
  · rintro ⟨⟨y, rfl⟩, hy⟩
    exact P.apply_mem (hn y (Metric.mem_ball'.1 hy))
  · exact fun hz => ⟨⟨τ z, P.apply_section z hz⟩, hz.1⟩

theorem IsComplete.injective (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) : Function.Injective dev :=
  (hc.isClosedEmbedding hdev).injective

/-- **One side**: through the image of a point over the boundary goes a line `Re (g z) = 0` with all the image on one side. -/
theorem IsComplete.exists_side (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} (hx : x.pt ∈ A.bdry) :
    ∃ g : PSL(2, ℝ), (g • dev x).re = 0 ∧ ∀ y, 0 ≤ (g • dev y).re := by
  obtain ⟨ε, hε, g, -, -, h1, h2, -⟩ := hc.exists_halfBall hdev x
  have h0 := (h2 x (by simpa using hε)).1 hx
  exact ⟨g, h0, h1 h0⟩

/-- **The points over the boundary** are those through which goes a line with all the image on one side. -/
theorem IsComplete.mem_bdry_iff_side (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} :
    x.pt ∈ A.bdry ↔ ∃ g : PSL(2, ℝ), (g • dev x).re = 0 ∧ ∀ y, 0 ≤ (g • dev y).re := by
  refine ⟨(hc.exists_side hdev), fun ⟨g, h0, h1⟩ => ?_⟩
  obtain ⟨ε, hε, g', h2, h3, -, h4, -⟩ := hc.exists_halfBall hdev x
  rw [h4 x (by simpa using hε)]
  by_contra h5
  have h6 : 0 < (g' • dev x).re := lt_of_le_of_ne h3 (Ne.symm h5)
  refine re_ne_zero_of_eventually (g := g) (p := dev x) ?_ h0
  filter_upwards [Metric.ball_mem_nhds _ hε, (continuous_smul_re g').continuousAt.eventually (lt_mem_nhds h6)] with z hz hz'
  obtain ⟨⟨y, rfl⟩, -⟩ : z ∈ range dev ∩ Metric.ball (dev x) ε := h2 ▸ ⟨hz, le_of_lt hz'⟩
  exact h1 y

/-- **The boundary lines are in the image**: if the image is on one side of a line through the image of `x`, all the points of
this line are images of points over the boundary. -/
theorem IsComplete.exists_of_line (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} {g : PSL(2, ℝ)}
    (h0 : (g • dev x).re = 0) (h1 : ∀ y, 0 ≤ (g • dev y).re) {z : ℍ} (hz : (g • z).re = 0) : ∃ y, y.pt ∈ A.bdry ∧ dev y = z := by
  suffices h : {s | g⁻¹ • imAxisPt s ∈ range dev} = univ by
    have : Real.log (g • z).im ∈ {s | g⁻¹ • imAxisPt s ∈ range dev} := h ▸ mem_univ _
    rw [mem_setOf_eq, imAxisPt_log hz, inv_smul_smul] at this
    obtain ⟨y, rfl⟩ := this
    exact ⟨y, (hc.mem_bdry_iff_side hdev).2 ⟨g, hz, h1⟩, rfl⟩
  have hcont : Continuous fun s => g⁻¹ • imAxisPt s := (continuous_const_smul g⁻¹).comp continuous_imAxisPt
  refine IsClopen.eq_univ ⟨(hc.isClosedEmbedding hdev).isClosed_range.preimage hcont, ?_⟩
    ⟨Real.log (g • dev x).im, by rw [mem_setOf_eq, imAxisPt_log h0, inv_smul_smul]; exact mem_range_self x⟩
  rw [Metric.isOpen_iff]
  rintro s ⟨y, hy⟩
  have hgy : (g • dev y).re = 0 := by rw [hy, smul_inv_smul]; rfl
  obtain ⟨ε, hε, k, h2, h3, -, h4, -⟩ := hc.exists_halfBall hdev y
  have hky : (k • dev y).re = 0 := (h4 y (by simpa using hε)).1 ((hc.mem_bdry_iff_side hdev).2 ⟨g, hgy, h1⟩)
  have h5 : ∀ z : ℍ, (g • z).re = 0 ↔ (k • z).re = 0 := fun z => by
    have h6 : ∀ s', |s' - Real.log (k • dev y).im| < ε → 0 ≤ (g • k⁻¹ • imAxisPt s').re := fun s' hs' => by
      have : k⁻¹ • imAxisPt s' ∈ range dev ∩ Metric.ball (dev y) ε := by
        rw [h2]
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, ← dist_psl_smul k, smul_inv_smul, ← imAxisPt_log hky, dist_imAxisPt]; exact hs'
        · rw [mem_setOf_eq, smul_inv_smul]; exact le_rfl
      obtain ⟨⟨w, hw⟩, -⟩ := this
      rw [← hw]; exact h1 w
    exact line_eq (u := Real.log (k • dev y).im) (a := Real.log (k • dev y).im - ε / 2) (b := Real.log (k • dev y).im + ε / 2)
      (by linarith) (by linarith) (by rw [imAxisPt_log hky, inv_smul_smul]; exact hgy)
      (h6 _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith)) (h6 _ (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith))
  refine ⟨ε, hε, fun s' hs' => ?_⟩
  have : g⁻¹ • imAxisPt s' ∈ range dev ∩ Metric.ball (dev y) ε := by
    rw [h2]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hy, dist_psl_smul, dist_imAxisPt]; exact hs'
    · exact ((h5 _).1 (by rw [smul_inv_smul]; rfl)).ge
  exact this.1

/-- **Two boundary lines with a common point are equal**: through the image of a point goes at most one line with all the image on
one side. -/
theorem IsComplete.line_unique (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {x : UniversalCover S s₀} {g g' : PSL(2, ℝ)}
    (h0 : (g • dev x).re = 0) (h1 : ∀ y, 0 ≤ (g • dev y).re) (h0' : (g' • dev x).re = 0) (h1' : ∀ y, 0 ≤ (g' • dev y).re) {z : ℍ} :
    (g • z).re = 0 ↔ (g' • z).re = 0 := by
  have hr : ∀ s, 0 ≤ (g • g'⁻¹ • imAxisPt s).re := fun s => by
    obtain ⟨y, -, hy⟩ := (hc.exists_of_line hdev) h0' h1' (z := g'⁻¹ • imAxisPt s) (by rw [smul_inv_smul]; rfl)
    rw [← hy]; exact h1 y
  exact line_eq (a := Real.log (g' • dev x).im - 1) (u := Real.log (g' • dev x).im) (b := Real.log (g' • dev x).im + 1)
    (by linarith) (by linarith) (by rw [imAxisPt_log h0', inv_smul_smul]; exact h0) (hr _) (hr _)

/-- **Theorem 3.5.2 of Martelli, in dimension 2, with an orientation, for a complete metric as it is stated**: the image of the developing map is
the intersection of the half-planes bounded by its boundary lines. If `S` has no boundary, it is `ℍ`. -/
theorem IsComplete.range_eq (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) : range dev = {z | ∀ (x : UniversalCover S s₀) (g : PSL(2, ℝ)),
    x.pt ∈ A.bdry → (g • dev x).re = 0 → (∀ y, 0 ≤ (g • dev y).re) → 0 ≤ (g • z).re} := by
  refine subset_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨y, rfl⟩ x g - - h
    exact h y
  by_contra hzr
  -- the last point of the segment from `dev x₀` to `z` in the image
  set x₀ := UniversalCover.base s₀
  set T : Set I := {t | segPt (dev x₀) z t ∈ range dev} with hT
  have hTc : IsClosed T := (hc.isClosedEmbedding hdev).isClosed_range.preimage (continuous_segPt_right _ _)
  obtain ⟨t, ht, hmax⟩ := hTc.isCompact.exists_isMaxOn ⟨0, by rw [hT, mem_setOf_eq, segPt_zero]; exact mem_range_self x₀⟩
    continuous_id.continuousOn
  obtain ⟨y, hy⟩ := ht
  obtain ⟨ε, hε, g, h2, h3, h7, h4, -⟩ := hc.exists_halfBall hdev y
  have hsub : ∀ w ∈ seg (dev y) z, w ∈ range dev → w = dev y := fun w hw hwr => by
    rw [hy] at hw ⊢
    have hw' := seg_subset (segPt_mem _ _ t) (right_mem _ _) hw
    obtain ⟨u, rfl⟩ := exists_segPt hw'
    have hut : u ≤ t := hmax hwr
    have h5 : segPt (dev x₀) z u ∈ seg (dev x₀) (segPt (dev x₀) z t) := by
      rcases (t.2.1).eq_or_lt with h | h
      · have : u = t := le_antisymm hut (by rw [show t = 0 from Subtype.ext h.symm]; exact u.2.1)
        rw [this]; exact right_mem _ _
      · refine ⟨1 - u / t, u / t, sub_nonneg.2 ((div_le_one h).2 hut), div_nonneg u.2.1 h.le, by ring, ?_⟩
        rw [klein_segPt, klein_segPt]
        ext <;> simp <;> field_simp <;> ring
    exact seg_inter (segPt_mem _ _ t) h5 hw
  -- near `dev y` the segment is in the image
  have h8 : ∀ᶠ u in 𝓝 (0 : I), segPt (dev y) z u ∈ halfBall g (dev y) ε := by
    have hc := (continuous_segPt_right (dev y) z).tendsto 0
    rw [segPt_zero] at hc
    refine (hc.eventually (Metric.ball_mem_nhds _ hε)).and ?_
    rcases h3.eq_or_lt with h0 | h0
    · have hyb : y.pt ∈ A.bdry := (h4 y (by simpa using hε)).2 h0.symm
      exact Eventually.of_forall fun u => re_nonneg_of_mem_seg (segPt_mem _ _ u) h3 (hz y g hyb h0.symm (h7 h0.symm))
    · exact (hc.eventually ((continuous_smul_re g).continuousAt.eventually (lt_mem_nhds h0))).mono fun _ h => le_of_lt h
  obtain ⟨u, hu, h9⟩ := exists_pos_of_eventually h8
  rw [← h2] at h9
  exact hzr (eq_of_segPt_eq_left hu (hsub _ (segPt_mem _ _ u) h9.1) ▸ mem_range_self y)

/-- **The line over a boundary component**: along a curve `w` over the boundary, injective near each point, the developing map
is `t ↦ g • i e^{f t}`, `f` continuous and injective, with the whole image on the side `Re (g⁻¹ z) ≥ 0` of the line. For the lift
`w` of a boundary loop (`GX.GeodesicBoundaryStructure.exists_lift`), `w (t + 1) = γ⁻¹ w t`. -/
theorem IsComplete.exists_boundary_side (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {w : ℝ → UniversalCover S s₀} (hw : Continuous w)
    (hb : ∀ t, (w t).pt ∈ A.bdry) (hi : LocInj fun t => (w t).pt) : ∃ (g : PSL(2, ℝ)) (f : ℝ → ℝ), Continuous f ∧
      Function.Injective f ∧ (∀ t, dev (w t) = g • imAxisPt (f t)) ∧ ∀ y, 0 ≤ (g⁻¹ • dev y).re := by
  obtain ⟨g₀, f₀, hf, hfi, H⟩ := hdev.exists_boundary hw hb hi
  obtain ⟨k, h0, h1⟩ := (hc.exists_side hdev) (hb 0)
  have hk : ∀ t, 0 ≤ (k • g₀⁻¹⁻¹ • imAxisPt (f₀ t)).re := fun t => by rw [inv_inv, ← H]; exact h1 _
  have hk0 : (k • g₀⁻¹⁻¹ • imAxisPt (f₀ 0)).re = 0 := by rw [inv_inv, ← H]; exact h0
  have hline : ∀ z : ℍ, (k • z).re = 0 ↔ (g₀⁻¹ • z).re = 0 := fun z => by
    rcases hf.strictMono_of_inj hfi with hm | hm
    · exact line_eq (hm (show (-1 : ℝ) < 0 by norm_num)) (hm (show (0 : ℝ) < 1 by norm_num)) hk0 (hk _) (hk _)
    · exact line_eq (hm (show (0 : ℝ) < 1 by norm_num)) (hm (show (-1 : ℝ) < 0 by norm_num)) hk0 (hk _) (hk _)
  have h2 : ∀ t, (k • dev (w t)).re = 0 := fun t => (hline _).2 (by rw [H, inv_smul_smul]; rfl)
  have h3 : ∀ t, dev (w t) = k⁻¹ • imAxisPt (Real.log (k • dev (w t)).im) := fun t => by rw [imAxisPt_log (h2 t), inv_smul_smul]
  refine ⟨k⁻¹, fun t => Real.log (k • dev (w t)).im, ?_, fun t t' h => hfi (imAxisPt_injective (smul_left_cancel g₀ ?_)), h3,
    fun y => by rw [inv_inv]; exact h1 y⟩
  · exact (UpperHalfPlane.continuous_im.comp ((continuous_const_smul k).comp (hdev.continuous.comp hw))).log
      fun t => (k • dev (w t)).im_pos.ne'
  · rw [← H, ← H, h3 t, h3 t']
    exact congrArg (fun s => k⁻¹ • imAxisPt s) h

/-! ## 6. The holonomy of a complete metric -/

/-- **A lower bound for the displacements of one point**: `d(z, h(γ) z) ≥ ε`, `ε > 0` depending on `z`, for `γ ≠ 1`. For all the points
together there is none in general, even without cusp: the lengths of the closed geodesics may tend to `0` on a surface of infinite type. -/
theorem IsComplete.exists_le_dist (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    (x : UniversalCover S s₀) : ∃ ε > 0, ∀ γ, γ ≠ 1 → ε ≤ dist (dev x) (h γ • dev x) := by
  obtain ⟨ε, hε, g, -, -, -, -, h5⟩ := hc.exists_halfBall hdev x
  refine ⟨ε, hε, fun γ hγ => ?_⟩
  by_contra hlt
  push Not at hlt
  refine hγ (A.eq_one_of_deck_fix x (h5 _ _ (by rw [hh]; exact hlt) (by simpa using hε) ?_))
  exact congrFun (UniversalCover.deckHom γ).2 x

/-- **The holonomy is injective.** -/
theorem IsComplete.holonomy_injective (hc : A.IsComplete) (H : A.IsHolonomy s₀ h) : Function.Injective h := by
  obtain ⟨dev, hdev, hh⟩ := H
  rw [injective_iff_map_eq_one]
  intro γ hγ
  refine A.eq_one_of_deck_fix (UniversalCover.base s₀) ((hc.injective hdev) ?_)
  rw [hh, hγ, one_smul]

/-- **The orbits are discrete**: finitely many `γ` move a point of the image by at most `R`. -/
theorem IsComplete.finite_dist_le (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    (x : UniversalCover S s₀) (R : ℝ) : {γ | dist (dev x) (h γ • dev x) ≤ R}.Finite := by
  obtain ⟨ε, hε, H⟩ := hc.exists_le_dist hdev hh x
  obtain ⟨t, ht⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (dev x) R).totallyBounded (ε / 2) (half_pos hε)
  have h1 : ∀ γ ∈ {γ | dist (dev x) (h γ • dev x) ≤ R}, ∃ y ∈ t, dist (h γ • dev x) y < ε / 2 := fun γ hγ => by
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (ht.2 (Metric.mem_closedBall'.2 hγ))
    exact ⟨y, hy, hd⟩
  choose! f hf hfd using h1
  refine Finite.of_injOn (f := f) (t := t) hf (fun γ hγ γ' hγ' he => ?_) ht.1
  by_contra hne
  have h2 := H (γ⁻¹ * γ') (fun h => hne (inv_mul_eq_one.1 h))
  rw [← dist_psl_smul (h γ), ← mul_smul, ← map_mul, mul_inv_cancel_left] at h2
  have h3 := hfd γ hγ
  have h4 := hfd γ' hγ'
  rw [he] at h3
  linarith [dist_triangle_right (h γ • dev x) (h γ' • dev x) (f γ')]

/-- **The clause `discrete`**, for a complete metric: finitely many `γ` have a matrix with entries `≤ C`. -/
theorem IsComplete.finite_bounded (hc : A.IsComplete) (H : A.IsHolonomy s₀ h) (C : ℝ) :
    {γ | ∃ M : SL(2, ℝ), pslMk M = h γ ∧ ∀ m n, |(M : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite := by
  obtain ⟨dev, hdev, hh⟩ := H
  set p := dev (UniversalCover.base s₀) with hp
  -- the matrices with entries `≤ C` are a compact set
  have hK : IsCompact {M : SL(2, ℝ) | ∀ m n, |(M : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C} := by
    have h1 : IsCompact {M : Matrix (Fin 2) (Fin 2) ℝ | ∀ m n, M m n ∈ Icc (-C) C} := by
      have := isCompact_univ_pi fun _ : Fin 2 => isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -C) (b := C)
      refine this.of_isClosed_subset ?_ fun M hM i _ j _ => hM i j
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply_apply i j)
    have h2 : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) := Matrix.SpecialLinearGroup.isClosedEmbedding_val
    refine (h2.isCompact_preimage h1).of_isClosed_subset ?_ fun M hM m n => abs_le.1 (hM m n)
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
      (((continuous_apply_apply i j).comp h2.continuous).abs) continuous_const
  have h3 : Continuous fun M : SL(2, ℝ) => dist p (M • p) := continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨R, hR⟩ := (hK.image h3).bddAbove
  refine ((hc.finite_dist_le hdev) hh (UniversalCover.base s₀) R).subset ?_
  rintro γ ⟨M, hM, hMC⟩
  rw [mem_setOf_eq, ← hM, pslMk_smul_uhp]
  exact hR ⟨M, hMC, rfl⟩

theorem IsComplete.exists_lineFrame (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    {C : Set S} (hC : C ⊆ A.bdry) {c : FundamentalGroup S s₀} (hc : IsBoundaryLoop s₀ C c) : ∃ g ℓ v, LineFrame dev C c g ℓ v := by
  haveI := A.locPathConnectedSpace
  obtain ⟨u, hu, hper, p, hinj, hr, hγ⟩ := hc
  obtain ⟨w, hw, hwu, hw1⟩ := exists_lift A.semilocallySimplyConnected hu hper p hγ
  have hwu' : (fun t => (w t).pt) = u := funext hwu
  obtain ⟨g, f, hf, hfi, hgf, hside⟩ := (hc.exists_boundary_side hdev) hw (fun t => by rw [hwu]; exact hC (hr ▸ mem_range_self t))
    (by rw [hwu']; exact locInj_of_loop one_pos hper hinj)
  set k : PSL(2, ℝ) := g⁻¹ * (h c)⁻¹ * g with hk
  have hkf : ∀ t, k • imAxisPt (f t) = imAxisPt (f (t + 1)) := fun t => by
    rw [hk, mul_smul, mul_smul, ← hgf, inv_smul_eq_iff, ← hgf, hw1, hh, map_inv]
  obtain ⟨K, hK⟩ : ∃ K, ∀ t, f (t + 1) = f t + K := by
    obtain ⟨K, hK⟩ := psl_axis k (a := f 0) (b := f (1 / 2)) (fun h => by have := hfi h; norm_num at this)
      (by rw [hkf]; rfl) (by rw [hkf]; rfl)
    rcases hK with hK | hK
    · exact ⟨K, fun t => imAxisPt_injective (by rw [← hkf, hK.1])⟩
    · exfalso
      have a : ∀ t, f (t + 1) = -f t + K := fun t => imAxisPt_injective (by rw [← hkf, hK])
      have a0 := a 0
      have a1 := a 1
      rw [zero_add] at a0
      have : f 0 = f (1 + 1) := by rw [a1, a0]; ring
      have := hfi this; norm_num at this
  have hK0 : K ≠ 0 := fun h0 => by
    have := hK 0
    rw [h0, add_zero] at this
    have := hfi this; norm_num at this
  have hn : ∀ (n : ℤ) t, f (t + n) = f t + n * K := fun n t => by
    have hP : Function.Periodic (fun t => f t - K * t) 1 := fun t => by simp only [hK]; ring
    have := hP.int_mul n t
    simp only [mul_one] at this
    linear_combination this
  have hs : Function.Surjective f := by
    intro y
    have h1 : ∃ a b, f a ≤ y ∧ y ≤ f b := by
      obtain ⟨n, hn1⟩ := exists_int_gt ((y - f 0) / K)
      obtain ⟨m, hm1⟩ := exists_int_lt ((y - f 0) / K)
      have a := hn n 0
      have b := hn m 0
      rcases lt_or_gt_of_ne hK0 with h0 | h0
      · rw [div_lt_iff_of_neg h0] at hn1
        rw [lt_div_iff_of_neg h0] at hm1
        exact ⟨_, _, by rw [a]; linarith, by rw [b]; linarith⟩
      · rw [div_lt_iff₀ h0] at hn1
        rw [lt_div_iff₀ h0] at hm1
        exact ⟨_, _, by rw [b]; linarith, by rw [a]; linarith⟩
    obtain ⟨a, b, ha, hb⟩ := h1
    exact mem_range_of_exists_le_of_exists_ge hf ⟨a, ha⟩ ⟨b, hb⟩
  choose G hG using hs
  have hstep : ∀ s, G (s + -K) + 1 = G s := fun s => hfi (by rw [hK, hG, hG]; ring)
  refine ⟨g, -K, fun s => w (G s), neg_ne_zero.2 hK0, fun s => by rw [hgf, hG], fun s => ?_,
    fun s => by rw [hwu, ← hr]; exact mem_range_self _,
    fun s s' hss => ?_, hside⟩
  · rw [← hstep s, hw1, map_inv]
    exact Homeomorph.apply_symm_apply (UniversalCover.deckHom c).1 _
  · rw [hwu, hwu] at hss
    obtain ⟨n, hn'⟩ := exists_int_of_eq one_pos hper hinj hss
    rw [mul_one] at hn'
    refine ⟨-n, ?_⟩
    rw [← hG s', hn', hn, hG]; push_cast; ring

/-- A point of the image on the line of a boundary loop is the image of a point of this line. -/
theorem IsComplete.exists_eq_line (hc : A.IsComplete) (hdev : A.IsDevelopingMap s₀ dev) {C : Set S}
    {c : FundamentalGroup S s₀} {g : PSL(2, ℝ)} {ℓ : ℝ} {v : ℝ → UniversalCover S s₀} (L : LineFrame dev C c g ℓ v)
    {x : UniversalCover S s₀} (hx : (g⁻¹ • dev x).re = 0) : ∃ s, x = v s :=
  ⟨Real.log (g⁻¹ • dev x).im, (hc.injective hdev) (by rw [L.dev_eq, imAxisPt_log hx, smul_inv_smul])⟩

/-- **The clause `eq_of_homotopic`**, for a complete metric: two boundary components whose loops are conjugate, with any
orientations, are equal. The line of `c'` is that of `c` moved by `h(g)`, so a point of the universal cover is over both. -/
theorem IsComplete.eq_of_conj (hc : A.IsComplete) {C C' : Set S} (hC : A.IsBoundaryComponent C) (hC' : A.IsBoundaryComponent C')
    {c c' : FundamentalGroup S s₀} (hcc₁ : IsBoundaryLoop s₀ C c) (hc' : IsBoundaryLoop s₀ C' c') {δ : FundamentalGroup S s₀}
    (hcc : δ * c * δ⁻¹ = c' ∨ δ * c * δ⁻¹ = c'⁻¹) : C = C' := by
  obtain ⟨h, dev, hdev, hh⟩ := A.exists_isHolonomy s₀
  obtain ⟨g, ℓ, v, L⟩ := (hc.exists_lineFrame hdev) hh hC.subset hcc₁
  obtain ⟨g', ℓ', v', L'⟩ := (hc.exists_lineFrame hdev) hh hC'.subset hc'
  have h1 := L.smul_eq hh
  have h2 := L'.smul_eq hh
  obtain ⟨m, hm⟩ : ∃ m, ∀ s, (g'⁻¹ * h (δ * c * δ⁻¹) * g') • imAxisPt s = imAxisPt (s + m) := by
    rcases hcc with e | e
    · exact ⟨ℓ', by rw [e]; exact h2⟩
    · refine ⟨-ℓ', fun s => ?_⟩
      have := h2 (s + -ℓ')
      rw [neg_add_cancel_right] at this
      rw [← this, ← mul_smul, e, map_inv]
      have : g'⁻¹ * (h c')⁻¹ * g' * (g'⁻¹ * h c' * g') = 1 := by group
      rw [this, one_smul]
  have h3 : (g'⁻¹ • dev ((UniversalCover.deckHom δ).1 (v 0))).re = 0 := by
    rw [hh]
    have := re_smul_eq_zero (k := g'⁻¹ * h δ * g) L.ne_zero h1 (m := m) (fun s => by
      rw [← hm s, map_mul, map_mul, map_inv]; congr 1; group) 0
    rwa [mul_smul, mul_smul, ← L.dev_eq] at this
  obtain ⟨s', hs'⟩ := (hc.exists_eq_line hdev) L' h3
  have h4 : (v 0).pt = (v' s').pt := by
    rw [← hs']; exact (congrFun (UniversalCover.deckHom δ).2 (v 0)).symm
  have h5 : (v 0).pt ∈ C' := h4 ▸ L'.mem s'
  exact subset_antisymm (hC'.subset_of_mem hC.isConnected.isPreconnected hC.subset h5 (L.mem 0))
    (hC.subset_of_mem hC'.isConnected.isPreconnected hC'.subset (L.mem 0) h5)

/-- **An attracting point off the line of a boundary loop**: in the frame of the line, `η₀ η₁ > 0` for the vector `η = G⁻¹ ξ` of
the attracting point of `γ ∉ ⟨c⟩`. -/
theorem IsComplete.mul_pos_of_attracting (hc : A.IsComplete) (hcusp : ¬ A.HasCusp) (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    {C : Set S} {c : FundamentalGroup S s₀} {G : SL(2, ℝ)} {ℓ : ℝ} {v : ℝ → UniversalCover S s₀} (L : LineFrame dev C c (pslMk G) ℓ v)
    {γ : FundamentalGroup S s₀} (hγ : γ ∉ Subgroup.zpowers c) {ξ : Fin 2 → ℝ} (hξ : IsAttractingVec (h γ) ξ) :
    0 < slVec G⁻¹ ξ 0 * slVec G⁻¹ ξ 1 := by
  have hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ) := fun γ hγ => hc.isHyperbolic hcusp ⟨dev, hdev, hh⟩ hγ
  have hγ1 : γ ≠ 1 := fun h => hγ (h ▸ Subgroup.one_mem _)
  obtain ⟨θ, hθ⟩ := exists_isAttracting (isHyperbolic_inv (hhyp γ hγ1))
  set k := (pslMk G)⁻¹ * h γ * pslMk G with hk
  have hη : IsAttractingVec k (slVec G⁻¹ ξ) := by
    have := hξ.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv] at this
  have hθ' : IsAttractingVec k⁻¹ (slVec G⁻¹ θ) := by
    have := hθ.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv, show (pslMk G)⁻¹ * (h γ)⁻¹ * pslMk G = k⁻¹ by rw [hk]; group] at this
  set x := UniversalCover.base s₀
  have hw : 0 ≤ slVec G⁻¹ ξ 0 * slVec G⁻¹ ξ 1 := by
    refine mul_nonneg_of_attracting hη hθ' (z := (pslMk G)⁻¹ • dev x) fun n => ?_
    have : k ^ n • (pslMk G)⁻¹ • dev x = (pslMk G)⁻¹ • dev ((UniversalCover.deckHom (γ ^ n)).1 x) := by
      rw [hh, map_pow, ← mul_smul, ← mul_smul]
      congr 1
      rw [hk, show (pslMk G)⁻¹ * h γ * pslMk G = (pslMk G)⁻¹ * h γ * (pslMk G)⁻¹⁻¹ by rw [inv_inv], conj_pow]
      group
    rw [this]
    exact L.side _
  refine lt_of_le_of_ne hw fun h0 => hγ ?_
  -- a common fixed point: `γ` and `c` commute
  have h1 := L.smul_eq hh
  set E := slDiag (Units.mk0 (Real.exp (ℓ / 2)) (Real.exp_pos _).ne') with hE
  have hEc : pslMk (G * E * G⁻¹) = h c := by
    change pslMk G * pslMk E * (pslMk G)⁻¹ = _
    rw [← eq_slDiag h1]; group
  obtain ⟨M, hM⟩ := pslMk_surjective (h γ)
  obtain ⟨l, hl, hl'⟩ := hξ.exists_eigen hM
  have hl0 : l ≠ 0 := fun h => by rw [h, abs_zero] at hl; linarith
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, m ≠ 0 ∧ slVec (G * E * G⁻¹) ξ = m • ξ := by
    have key : ∀ m : ℝ, slVec E (slVec G⁻¹ ξ) = m • slVec G⁻¹ ξ → slVec (G * E * G⁻¹) ξ = m • ξ := fun m hm => by
      rw [slVec_mul, slVec_mul, hm, slVec_smul, slVec_slVec_inv]
    have hEv := slVec_slDiag (Units.mk0 (Real.exp (ℓ / 2)) (Real.exp_pos _).ne') (slVec G⁻¹ ξ)
    rw [← hE, Units.val_mk0] at hEv
    rcases mul_eq_zero.1 h0.symm with h2 | h2
    · refine ⟨(Real.exp (ℓ / 2))⁻¹, by positivity, key _ ?_⟩
      ext i; fin_cases i
      · simp [hEv.1, h2]
      · simp [hEv.2]
    · refine ⟨Real.exp (ℓ / 2), by positivity, key _ ?_⟩
      ext i; fin_cases i
      · simp [hEv.1]
      · simp [hEv.2, h2]
  have hcom := commute_of_common hhyp hM hEc hξ.1 hl0 hm0 hl' hm
  -- so `h γ` preserves the line of `c`
  have h3 : ((pslMk G)⁻¹ • dev ((UniversalCover.deckHom γ).1 (v 0))).re = 0 := by
    rw [hh]
    have := re_smul_eq_zero (k := (pslMk G)⁻¹ * h γ * pslMk G) L.ne_zero h1 (m := ℓ) (fun s => by
      rw [← h1 s]; congr 1
      have : h γ * h c * (h γ)⁻¹ = h c := by rw [← map_mul, hcom, map_mul, mul_inv_cancel_right]
      calc (pslMk G)⁻¹ * h γ * pslMk G * ((pslMk G)⁻¹ * h c * pslMk G) * ((pslMk G)⁻¹ * h γ * pslMk G)⁻¹
          = (pslMk G)⁻¹ * (h γ * h c * (h γ)⁻¹) * pslMk G := by group
        _ = _ := by rw [this]) 0
    rwa [mul_smul, mul_smul, ← L.dev_eq] at this
  obtain ⟨s', hs'⟩ := (hc.exists_eq_line hdev) L h3
  obtain ⟨n, hn⟩ := L.eq_of_pt 0 s' (by rw [← hs']; exact (congrFun (UniversalCover.deckHom γ).2 (v 0)).symm)
  rw [hn, ← L.deck_zpow] at hs'
  refine ⟨n, ?_⟩
  have h4 : γ⁻¹ * c ^ n = 1 := by
    refine A.eq_one_of_deck_fix (v 0) ?_
    rw [map_mul, map_inv]
    change (UniversalCover.deckHom γ).1.symm ((UniversalCover.deckHom (c ^ n)).1 (v 0)) = v 0
    rw [← hs', Homeomorph.symm_apply_apply]
  exact (inv_mul_eq_one.1 h4).symm

/-- **The clause `side`**, for a complete metric: the attracting points of the elements off `⟨c⟩` are strictly on one side of
the axis of the boundary loop `c`. -/
theorem IsComplete.side (hc : A.IsComplete) (hcusp : ¬ A.HasCusp) (H : A.IsHolonomy s₀ h) {C : Set S} (hC : A.IsBoundaryComponent C)
    {c : FundamentalGroup S s₀} (hcc₁ : IsBoundaryLoop s₀ C c) {p q : Fin 2 → ℝ} (hp : IsAttractingVec (h c) p) (hq : IsAttractingVec (h c)⁻¹ q)
    {γ γ' : FundamentalGroup S s₀} {ξ ξ' : Fin 2 → ℝ} (hγ : γ ∉ Subgroup.zpowers c) (hγ' : γ' ∉ Subgroup.zpowers c)
    (hξ : IsAttractingVec (h γ) ξ) (hξ' : IsAttractingVec (h γ') ξ') : 0 < cyclicDet p ξ q * cyclicDet p ξ' q := by
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨g, ℓ, v, L⟩ := (hc.exists_lineFrame hdev) hh hC.subset hcc₁
  obtain ⟨G, rfl⟩ := pslMk_surjective g
  have h1 := hc.mul_pos_of_attracting hcusp hdev hh L hγ hξ
  have h2 := hc.mul_pos_of_attracting hcusp hdev hh L hγ' hξ'
  have hpq := hp.planeDet_ne_zero hq
  rw [← cyclicDet_slVec G⁻¹ p ξ q, ← cyclicDet_slVec G⁻¹ p ξ' q]
  rw [← planeDet_slVec G⁻¹] at hpq
  set η := slVec G⁻¹ ξ
  set η' := slVec G⁻¹ ξ'
  set P := slVec G⁻¹ p with hP
  set Q := slVec G⁻¹ q with hQ
  -- `P` and `Q` are the two vectors of the basis, up to a factor, in one of the two orders
  have h3 := L.smul_eq hh
  set r := Real.exp (ℓ / 2) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≠ 1 := fun h => L.ne_zero (by have := Real.exp_eq_one_iff (ℓ / 2) |>.1 h; linarith)
  set E := slDiag (Units.mk0 r hr0.ne') with hE
  have hEk : pslMk E = (pslMk G)⁻¹ * h c * pslMk G := (eq_slDiag h3).symm
  have key : ∀ {k : PSL(2, ℝ)} {w : Fin 2 → ℝ}, IsAttractingVec k w → (k = pslMk E ∨ k⁻¹ = pslMk E) → w 0 * w 1 = 0 := by
    intro k w hw hk
    have : ∃ m : ℝ, slVec E w = m • w := by
      rcases hk with hk | hk
      · obtain ⟨m, -, hm⟩ := hw.exists_eigen hk.symm
        exact ⟨m, hm⟩
      · obtain ⟨m, hm0, hm⟩ := hw.exists_eigen (A := E⁻¹) (by rw [show pslMk E⁻¹ = (pslMk E)⁻¹ from rfl, ← hk, inv_inv])
        have hm0' : m ≠ 0 := fun h => by rw [h, abs_zero] at hm0; linarith
        exact ⟨m⁻¹, by rw [eq_inv_smul_iff₀ hm0', ← slVec_smul, ← hm, slVec_slVec_inv]⟩
    obtain ⟨m, hm⟩ := this
    have e0 : r * w 0 = m * w 0 := (slVec_slDiag (Units.mk0 r hr0.ne') w).1.symm.trans (congrFun hm 0)
    have e1 : r⁻¹ * w 1 = m * w 1 := (slVec_slDiag (Units.mk0 r hr0.ne') w).2.symm.trans (congrFun hm 1)
    by_contra hne
    obtain ⟨hw0, hw1⟩ := mul_ne_zero_iff.1 hne
    have e2 : r = r⁻¹ := (mul_right_cancel₀ hw0 e0).trans (mul_right_cancel₀ hw1 e1).symm
    have : r * r = 1 := by nth_rw 2 [e2]; exact mul_inv_cancel₀ hr0.ne'
    exact hr1 (by nlinarith)
  have hp' : IsAttractingVec ((pslMk G)⁻¹ * h c * pslMk G) P := by
    have := hp.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv] at this
  have hq' : IsAttractingVec ((pslMk G)⁻¹ * h c * pslMk G)⁻¹ Q := by
    have := hq.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv,
      show (pslMk G)⁻¹ * (h c)⁻¹ * pslMk G = ((pslMk G)⁻¹ * h c * pslMk G)⁻¹ by group] at this
  have k1 := key hp' (Or.inl hEk.symm)
  have k2 := key hq' (Or.inr (by rw [inv_inv, hEk]))
  obtain ⟨x, hx, h5⟩ : ∃ x : ℝ, x ≠ 0 ∧ ∀ η : Fin 2 → ℝ, planeDet P η * planeDet η Q = x * (η 0 * η 1) := by
    rcases mul_eq_zero.1 k1 with e | e <;> rcases mul_eq_zero.1 k2 with e' | e' <;> simp only [planeDet, e, e'] at hpq ⊢
    · simp at hpq
    · exact ⟨P 1 * Q 0, fun h => hpq (by linarith), fun η => by ring⟩
    · exact ⟨P 0 * Q 1, fun h => hpq (by linarith), fun η => by ring⟩
    · simp at hpq
  have hqp : planeDet Q P ≠ 0 := by rw [planeDet_swap]; exact neg_ne_zero.2 hpq
  simp only [cyclicDet]
  rw [h5, h5, show x * (η 0 * η 1) * planeDet Q P * (x * (η' 0 * η' 1) * planeDet Q P) =
    (x * planeDet Q P) ^ 2 * ((η 0 * η 1) * (η' 0 * η' 1)) by ring]
  have := mul_ne_zero hx hqp
  positivity

/-- **`π₁(S)` is not elementary if it is not cyclic**: three attracting points are distinct. Otherwise all the `h(γ)` are translations of
one geodesic, by lengths that are a discrete group of `ℝ`, so `π₁(S)` is cyclic. No compact part of `S` is used. -/
theorem IsComplete.exists_three (hc : A.IsComplete) (hcusp : ¬ A.HasCusp) (H : A.IsHolonomy s₀ h)
    (hcyc : ¬ IsCyclic (FundamentalGroup S s₀)) : ∃ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃, IsAttractingVec (h γ₁) ξ₁ ∧
      IsAttractingVec (h γ₂) ξ₂ ∧ IsAttractingVec (h γ₃) ξ₃ ∧ cyclicDet ξ₁ ξ₂ ξ₃ ≠ 0 := by
  by_contra hno
  push Not at hno
  have hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ) := fun γ hγ => hc.isHyperbolic hcusp H hγ
  -- all the `h δ` keep one geodesic
  obtain ⟨G, hG⟩ : ∃ G : SL(2, ℝ), ∀ δ, ∃ l : ℝˣ, h δ * pslMk G = pslMk G * pslMk (slDiag l) := by
    by_cases htriv : ∀ γ : FundamentalGroup S s₀, γ = 1
    · refine ⟨1, fun δ => ⟨1, ?_⟩⟩
      have : slDiag 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [slDiag]
      rw [htriv δ, map_one, this, one_mul]; exact (mul_one _).symm
    · push Not at htriv
      obtain ⟨γ, hγ⟩ := htriv
      obtain ⟨ξ, hξ⟩ := exists_isAttracting (hhyp γ hγ)
      obtain ⟨ζ, hζ⟩ := exists_isAttracting (isHyperbolic_inv (hhyp γ hγ))
      have hd := hξ.planeDet_ne_zero hζ
      have hζ' : IsAttractingVec (h γ⁻¹) ζ := by rw [map_inv]; exact hζ
      refine ⟨eigenMat ξ ζ hd, fun δ => ?_⟩
      obtain ⟨M, hM⟩ := pslMk_surjective (h δ)
      suffices hs : ∃ a b : ℝ, slVec M ξ = a • ξ ∧ slVec M ζ = b • ζ by
        obtain ⟨a, b, ha, hb⟩ := hs
        have hab := eigen_mul_eq_one ha hb hd
        have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
        refine ⟨Units.mk0 a ha0, ?_⟩
        rw [← hM]
        change pslMk (M * _) = pslMk (_ * _)
        rw [mul_eigenMat hd ha0 ha (by rw [hb, eq_inv_of_mul_eq_one_right hab])]
      by_cases hδ : δ = 1
      · rw [hδ, map_one] at hM
        rcases eq_or_eq_neg_of_pslMk_eq (show pslMk 1 = pslMk M from hM.symm) with rfl | rfl
        · exact ⟨1, 1, by simp, by simp⟩
        · exact ⟨-1, -1, by simp [slVec_neg], by simp [slVec_neg]⟩
      obtain ⟨ω, hω⟩ := exists_isAttracting (hhyp δ hδ)
      obtain ⟨ω', hω'⟩ := exists_isAttracting (isHyperbolic_inv (hhyp δ hδ))
      have hd' := hω.planeDet_ne_zero hω'
      obtain ⟨M', l, hM', hl, e1, e2⟩ := hω.exists_lift hω'
      have hl0 : l ≠ 0 := by positivity
      -- an eigenvector parallel to `ω` or `ω'`
      have par : ∀ {ω η : Fin 2 → ℝ} {l : ℝ}, ω ≠ 0 → slVec M' ω = l • ω → planeDet ω η = 0 → ∃ a : ℝ, slVec M η = a • η := by
        intro ω η l h0 he hz
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 hz
        rcases eq_or_eq_neg_of_pslMk_eq (hM'.trans hM.symm) with rfl | rfl
        · exact ⟨l, by rw [slVec_smul, he, smul_comm]⟩
        · exact ⟨-l, by rw [slVec_neg, slVec_smul, he, smul_comm, neg_smul]⟩
      have z1 := hno γ γ⁻¹ δ ξ ζ ω hξ hζ' hω
      have z2 := hno γ γ⁻¹ δ⁻¹ ξ ζ ω' hξ hζ' (by rw [map_inv]; exact hω')
      simp only [cyclicDet, mul_eq_zero, hd, false_or] at z1 z2
      have tr : ∀ {η : Fin 2 → ℝ}, η ≠ 0 → planeDet η ω = 0 → planeDet η ω' = 0 → False := fun h0 h1 h2 => by
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h1
        obtain ⟨r', rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h2
        exact hd' (by rw [planeDet_smul_left, planeDet_smul_right, planeDet_self]; ring)
      have sw : ∀ {η η' : Fin 2 → ℝ}, planeDet η η' = 0 → planeDet η' η = 0 := fun h => by rw [planeDet_swap, h, neg_zero]
      rcases z1 with z1 | z1 <;> rcases z2 with z2 | z2
      · exact (tr hζ.1 z1 z2).elim
      · obtain ⟨a, ha⟩ := par hω'.1 e2 z2
        obtain ⟨b, hb⟩ := par hω.1 e1 (sw z1)
        exact ⟨a, b, ha, hb⟩
      · obtain ⟨a, ha⟩ := par hω.1 e1 z1
        obtain ⟨b, hb⟩ := par hω'.1 e2 (sw z2)
        exact ⟨a, b, ha, hb⟩
      · exact (tr hξ.1 (sw z1) (sw z2)).elim
  -- the translation lengths
  have hm : ∀ δ, ∃ m : ℝ, ∀ s, h δ • pslMk G • imAxisPt s = pslMk G • imAxisPt (s + m) := fun δ => by
    obtain ⟨l, hl⟩ := hG δ
    have hl2 : 0 < (l : ℝ) ^ 2 := by have := l.ne_zero; positivity
    refine ⟨Real.log ((l : ℝ) ^ 2), fun s => ?_⟩
    rw [← mul_smul, hl, mul_smul]
    congr 1
    obtain ⟨e1, e2⟩ := slDiag_smul l (imAxisPt s)
    refine UpperHalfPlane.ext_re_im (by rw [e1]; simp) ?_
    rw [e2, imAxisPt_im, imAxisPt_im, Real.exp_add, Real.exp_log hl2, mul_comm]
  choose m hm using hm
  have hm0 : ∀ {t t' : ℝ}, pslMk G • imAxisPt t = pslMk G • imAxisPt t' → t = t' := fun e => imAxisPt_injective (smul_left_cancel _ e)
  let ψ : Additive (FundamentalGroup S s₀) →+ ℝ := AddMonoidHom.mk' (fun δ => m δ.toMul) fun δ δ' => by
    have e := hm (δ.toMul * δ'.toMul) 0
    rw [map_mul, mul_smul, hm, hm] at e
    have := hm0 e
    change m (δ.toMul * δ'.toMul) = _
    linarith
  have hψ : ∀ δ : FundamentalGroup S s₀, ψ (Additive.ofMul δ) = m δ := fun δ => rfl
  have hψi : ∀ δ, m δ = 0 → δ = 1 := fun δ h0 => hc.holonomy_injective H (by
    rw [map_one]
    refine psl_eq_one_of_fix (z := pslMk G • imAxisPt 0) (w := pslMk G • imAxisPt 1) (by rw [hm, h0, add_zero]) (by rw [hm, h0, add_zero])
      fun e => by have := hm0 e; norm_num at this)
  obtain ⟨dev, hdev, hh⟩ := H
  set p := dev (UniversalCover.base s₀)
  set q := pslMk G • imAxisPt 0 with hq
  have hfin : {δ | |m δ| ≤ 1}.Finite := by
    refine (hc.finite_dist_le hdev hh (UniversalCover.base s₀) (2 * dist p q + 1)).subset fun δ hδ => ?_
    have h1 : dist q (h δ • q) = |m δ| := by rw [hq, hm, dist_axis, zero_add, zero_sub, abs_neg]
    have h2 : dist (h δ • q) (h δ • p) = dist p q := by rw [dist_psl_smul, dist_comm]
    have h3 : |m δ| ≤ 1 := hδ
    rw [mem_setOf_eq]
    linarith [dist_triangle p q (h δ • p), dist_triangle q (h δ • q) (h δ • p)]
  obtain ⟨r, hr, hr1, hiso⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ δ, 0 < m δ → r ≤ m δ := by
    have hT := ((hfin.image m).inter_of_left (Ioi 0)).isClosed.isOpen_compl.mem_nhds (x := (0 : ℝ)) fun h0 => lt_irrefl (0 : ℝ) (mem_Ioi.1 h0.2)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hT
    refine ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun δ hδ => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hball (show m δ ∈ Metric.ball 0 r from ?_) ⟨⟨δ, ?_, rfl⟩, hδ⟩
    · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]; exact hlt.trans_le (min_le_left _ _)
    · rw [mem_setOf_eq, abs_of_pos hδ]; exact (hlt.trans_le (min_le_right _ _)).le
  obtain ⟨β, hβ⟩ := AddSubgroup.cyclic_of_isolated_zero (H := ψ.range) hr (by
    rw [disjoint_left]
    rintro _ ⟨δ, rfl⟩ ⟨h1, h2⟩
    exact absurd (hiso δ.toMul h1) (not_le.2 h2))
  obtain ⟨δ₀, hδ₀⟩ : β ∈ ψ.range := hβ ▸ AddSubgroup.subset_closure rfl
  refine hcyc ⟨δ₀.toMul, fun δ => ?_⟩
  have h1 : ψ (Additive.ofMul δ) ∈ ψ.range := ⟨_, rfl⟩
  rw [hβ, AddSubgroup.mem_closure_singleton] at h1
  obtain ⟨n, hn⟩ := h1
  refine ⟨n, ?_⟩
  have h2 : ψ (Additive.ofMul (δ₀.toMul ^ n * δ⁻¹)) = 0 := by
    rw [ofMul_mul, map_add, ofMul_zpow, map_zsmul, ofMul_inv, map_neg, ← hn]
    change n • ψ δ₀ + -(n • β) = 0
    rw [hδ₀, add_neg_cancel]
  exact mul_inv_eq_one.1 (hψi _ h2)

/-- **Two different boundary components that are circles are enough for `π₁(S)` not to be cyclic**: in a cyclic group their loops have a
common power, so they have one axis. -/
theorem IsComplete.noncyclic_of_two (hc : A.IsComplete) {C C' : Set S} (hC : A.IsBoundaryComponent C)
    (hC' : A.IsBoundaryComponent C') (hne : C ≠ C') {c c' : FundamentalGroup S s₀} (hcc : IsBoundaryLoop s₀ C c)
    (hcc' : IsBoundaryLoop s₀ C' c') : ¬ IsCyclic (FundamentalGroup S s₀) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨m, rfl⟩ := hγ c
  obtain ⟨n, rfl⟩ := hγ c'
  obtain ⟨h, dev, hdev, hh⟩ := A.exists_isHolonomy s₀
  obtain ⟨g, ℓ, v, L⟩ := hc.exists_lineFrame hdev hh hC.subset hcc
  obtain ⟨g', ℓ', v', L'⟩ := hc.exists_lineFrame hdev hh hC'.subset hcc'
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := L'.smul_eq hh 0
    simp only [zpow_zero, map_one, mul_one, inv_mul_cancel, one_smul, zero_add] at h1
    exact L'.ne_zero (imAxisPt_injective h1).symm
  have key : ∀ {C c g ℓ v} (_ : LineFrame dev C c g ℓ v) (k : ℤ) (s : ℝ), (g⁻¹ * h (c ^ k) * g) • imAxisPt s = imAxisPt (s + k * ℓ) := by
    intro C c g ℓ v L k s
    rw [mul_smul, mul_smul, ← L.dev_eq, ← hh, L.deck_zpow, L.dev_eq, inv_smul_smul]
  have h1 := key L n
  have h2 := key L' m
  have e : (γ ^ m) ^ n = (γ ^ n) ^ m := by rw [← zpow_mul, ← zpow_mul, mul_comm]
  rw [show (fun x => γ ^ x) m = γ ^ m from rfl] at h1
  rw [show (fun x => γ ^ x) n = γ ^ n from rfl, ← e] at h2
  have h3 : (g'⁻¹ • dev (v 0)).re = 0 := by
    have := re_smul_eq_zero (k := g'⁻¹ * g) (mul_ne_zero (Int.cast_ne_zero.2 hn) L.ne_zero) h1 (m := m * ℓ') (fun s => by
      rw [← h2 s]; congr 1; group) 0
    rwa [mul_smul, ← L.dev_eq] at this
  obtain ⟨s', hs'⟩ := hc.exists_eq_line hdev L' h3
  have h5 : (v 0).pt ∈ C' := hs' ▸ L'.mem s'
  exact hne (subset_antisymm (hC'.subset_of_mem hC.isConnected.isPreconnected hC.subset h5 (L.mem 0))
    (hC.subset_of_mem hC'.isConnected.isPreconnected hC'.subset (L.mem 0) h5))

/-! ## 7. The cyclic order -/

/-- **The boundary values of `b ∘ a⁻¹`**, for the developing maps `a`, `b` of two metrics, `a x₀ = i`; no orientation is used. -/
theorem IsComplete.radius (hc : A.IsComplete) (ha : A.IsDevelopingMap s₀ a) (hb : B.IsDevelopingMap s₀ b)
    (hha : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x)
    (hhb : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), b ((UniversalCover.deckHom γ).1 x) = h' γ • b x)
    {x₀ : UniversalCover S s₀} (h0 : a x₀ = UpperHalfPlane.I) {γ : FundamentalGroup S s₀} {ξ η : Fin 2 → ℝ}
    (hξ : IsAttractingVec (h γ) ξ) (hη : IsAttractingVec (h' γ) η) :
    (∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ ∈ range fun x => cay (a x)) ∧
      Tendsto (fun t : ℝ => cay (b (Function.invFun (fun x => cay (a x)) (t • circlePt ξ)))) (𝓝[<] 1) (𝓝 (circlePt η)) := by
  haveI : Nonempty (UniversalCover S s₀) := ⟨x₀⟩
  refine HypSeg.radius (hc.isClosedEmbedding ha) hb.continuous (hc.geodConvex ha) h0 (fun n => ⟨_, by rw [← map_pow]; exact hha (γ ^ n) x₀⟩)
    (fun n x => ⟨(UniversalCover.deckHom (γ ^ n)⁻¹).1 x, ?_, ?_⟩) hξ hη
  · rw [hha, map_inv, map_pow, smul_inv_smul]
  · rw [hhb, map_inv, map_pow, smul_inv_smul]

/-- The clause at a point `x₀` off the boundary that both developing maps send to `i`. -/
theorem SameOrientation.cyclicDet_iff_of_complete (hAB : A.SameOrientation B) (hcA : A.IsComplete) (hcB : B.IsComplete) (ha : A.IsDevelopingMap s₀ a)
    (hb : B.IsDevelopingMap s₀ b)
    (hha : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x)
    (hhb : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), b ((UniversalCover.deckHom γ).1 x) = h' γ • b x)
    {x₀ : UniversalCover S s₀} (hx : x₀.pt ∉ A.bdry) (h0 : a x₀ = UpperHalfPlane.I) (h0' : b x₀ = UpperHalfPlane.I)
    {γ : Fin 3 → FundamentalGroup S s₀} {ξ η : Fin 3 → Fin 2 → ℝ} (hξ : ∀ i, IsAttractingVec (h (γ i)) (ξ i))
    (hη : ∀ i, IsAttractingVec (h' (γ i)) (η i)) :
    0 < cyclicDet (ξ 0) (ξ 1) (ξ 2) ↔ 0 < cyclicDet (η 0) (η 1) (η 2) := by
  haveI : Nonempty (UniversalCover S s₀) := ⟨x₀⟩
  set f : UniversalCover S s₀ → ℂ := fun x => cay (a x) with hf
  have hemb : IsEmbedding f := isEmbedding_cay.comp (hcA.isClosedEmbedding ha).isEmbedding
  have hinv := Function.leftInverse_invFun hemb.injective
  set φ : ℂ → ℂ := fun z => cay (b (Function.invFun f z)) with hφ
  have hφf : ∀ x, φ (f x) = cay (b x) := fun x => by rw [hφ]; simp only [hinv x]
  have hf0 : f x₀ = 0 := by simp [hf, h0, cay]
  -- the derivative at the centre
  obtain ⟨L, hL, hL0⟩ : PosDeriv φ 0 := by
    obtain ⟨G, hG, hGe⟩ := hAB.exists_posDeriv ha hb x₀
    have e0 : cayInv 0 = a x₀ := by rw [h0]; simp [cayInv]
    have e1 : (G ∘ cayInv) 0 = b x₀ := by rw [Function.comp, e0, hGe.self_of_nhds]
    have h1 : PosDeriv (cay ∘ G ∘ cayInv) 0 :=
      PosDeriv.comp (by rw [e1]; exact posDeriv_cay (b x₀).im_pos) (PosDeriv.comp (by rw [e0]; exact hG) posDeriv_cayInv)
    obtain ⟨L, hL, hL0⟩ := h1
    refine ⟨L, hL.congr_of_eventuallyEq ?_, hL0⟩
    have hm : map f (𝓝 x₀) = 𝓝 0 := by
      have e : f = (fun z : ℍ => cay z) ∘ a := rfl
      rw [e, ← map_map, ha.map_nhds hx, h0, map_cay_nhds]
      simp [cay]
    rw [EventuallyEq, ← hm, eventually_map]
    filter_upwards [hGe] with y hy
    rw [hφf, Function.comp, Function.comp, cayInv_cay (a y).im_pos, hy]
  have hr := fun i => hcA.radius ha hb hha hhb h0 (hξ i) (hη i)
  have hr' := fun i => hcB.radius hb ha hhb hha h0' (hη i) (hξ i)
  have inj : ∀ i j, circlePt (η i) = circlePt (η j) → circlePt (ξ i) = circlePt (ξ j) := fun i j e =>
    tendsto_nhds_unique (hr' i).2 (by rw [e]; exact (hr' j).2)
  refine ThreeArcs.cyclicDet_pos_iff_of_radii (S := range f) hL hL0 ?_ ?_ ?_ (hξ 0).1 (hξ 1).1 (hξ 2).1 (hη 0).1 (hη 1).1 (hη 2).1
    (hr 0).1 (hr 1).1 (hr 2).1 (hr 0).2 (hr 1).2 (hr 2).2 (inj 0 1) (inj 1 2) (inj 0 2)
  · rw [continuousOn_iff_continuous_restrict]
    have : (range f).restrict φ = (fun x => cay (b x)) ∘ hemb.toHomeomorph.symm := by
      ext ⟨_, x, rfl⟩
      rw [restrict_apply, hφf, Function.comp]
      congr 2
      exact congrArg b (hemb.toHomeomorph.symm_apply_apply x).symm
    rw [this]
    exact (isEmbedding_cay.continuous.comp hb.continuous).comp hemb.toHomeomorph.symm.continuous
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    rw [hφf, hφf] at e
    rw [(hcB.isClosedEmbedding hb).injective (cay_injective e)]
  · rintro _ ⟨x, rfl⟩
    rw [hφf]
    have := normSq_cay_lt (b x).im_pos
    rwa [normSq_lt_one_iff, mem_ball_zero_iff] at this

/-- **Two metrics on one oriented surface, both complete, give the attracting points one cyclic order.** `h`, `h'` are
holonomies of `A`, `B`, and `ξᵢ`, `ηᵢ` span the attracting points of `h(γᵢ)`, `h'(γᵢ)`. -/
theorem SameOrientation.cyclicOrder_of_complete [ConnectedSpace S] (hAB : A.SameOrientation B) (hcA : A.IsComplete)
    (hcB : B.IsComplete) (H : A.IsHolonomy s₀ h) (H' : B.IsHolonomy s₀ h')
    {γ₁ γ₂ γ₃ : FundamentalGroup S s₀} {ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ} (h1 : IsAttractingVec (h γ₁) ξ₁)
    (h2 : IsAttractingVec (h γ₂) ξ₂) (h3 : IsAttractingVec (h γ₃) ξ₃) (k1 : IsAttractingVec (h' γ₁) η₁)
    (k2 : IsAttractingVec (h' γ₂) η₂) (k3 : IsAttractingVec (h' γ₃) η₃) :
    0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃ := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨a, ha, hha⟩ := H
  obtain ⟨b, hb, hhb⟩ := H'
  obtain ⟨s, hs⟩ := A.exists_notMem_bdry s₀
  obtain ⟨x₀, rfl⟩ := UniversalCover.proj_surjective (Y := S) (y₀ := s₀) s
  obtain ⟨P, hP⟩ := MulAction.exists_smul_eq SL(2, ℝ) (a x₀) UpperHalfPlane.I
  obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq SL(2, ℝ) (b x₀) UpperHalfPlane.I
  have eq : ∀ {a : UniversalCover S s₀ → ℍ} {h : FundamentalGroup S s₀ →* PSL(2, ℝ)} (g : PSL(2, ℝ)),
      (∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x) →
      ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀),
        g • a ((UniversalCover.deckHom γ).1 x) = ((MulAut.conj g).toMonoidHom.comp h) γ • g • a x := fun g hh γ x => by
    change _ = (g * _ * g⁻¹) • g • _
    rw [hh, mul_smul, inv_smul_smul, mul_smul]
  have key := hAB.cyclicDet_iff_of_complete hcA hcB (ha.smul (pslMk P)) (hb.smul (pslMk Q)) (eq _ hha) (eq _ hhb) hs hP hQ
    (γ := ![γ₁, γ₂, γ₃]) (ξ := ![slVec P ξ₁, slVec P ξ₂, slVec P ξ₃]) (η := ![slVec Q η₁, slVec Q η₂, slVec Q η₃])
    (by intro i; fin_cases i <;> [exact h1.conj P; exact h2.conj P; exact h3.conj P])
    (by intro i; fin_cases i <;> [exact k1.conj Q; exact k2.conj Q; exact k3.conj Q])
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val, cyclicDet_slVec] using key

end Complete

/-! ## 8. Compact boundary components -/

/-- **A compact boundary component is a circle**: `C` once around, as a `1`-periodic curve. -/
theorem IsBoundaryComponent.exists_loop_of_isCompact [T2Space S] {C : Set S} (hC : A.IsBoundaryComponent C) (hCc : IsCompact C) :
    ∃ u : ℝ → S, Continuous u ∧ Function.Periodic u 1 ∧ InjOn u (Ico 0 1) ∧ range u = C := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  haveI : ConnectedSpace C := isConnected_iff_connectedSpace.1 hC.isConnected
  obtain ⟨Θ⟩ := CompactOneManifold.nonempty_homeomorph_circle hC.hasLines
  let Ψ := Θ.trans (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm
  refine ⟨fun t => (Ψ.symm (t : AddCircle (1 : ℝ)) : S), ?_, fun t => ?_, fun s hs s' hs' h => ?_, ?_⟩
  · exact continuous_subtype_val.comp (Ψ.symm.continuous.comp (AddCircle.continuous_mk' 1))
  · simp only [AddCircle.coe_add_period]
  · have h1 := Ψ.symm.injective (Subtype.ext h)
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by simpa using hs) (by simpa using hs')).1 h1
  · have h1 : range (fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ))) = univ := by
      have : Function.Surjective fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ)) :=
        Ψ.symm.surjective.comp QuotientAddGroup.mk_surjective
      exact this.range_eq
    calc range (fun t : ℝ => (Ψ.symm (t : AddCircle (1 : ℝ)) : S))
        = Subtype.val '' range (fun t : ℝ => Ψ.symm (t : AddCircle (1 : ℝ))) := by rw [← range_comp]; rfl
      _ = C := by rw [h1, image_univ, Subtype.range_coe]

/-- Every compact boundary component is represented by a loop. -/
theorem IsBoundaryComponent.exists_isBoundaryLoop_of_isCompact [T2Space S] [PathConnectedSpace S] {C : Set S}
    (hC : A.IsBoundaryComponent C) (hCc : IsCompact C) (s₀ : S) : ∃ γ, IsBoundaryLoop s₀ C γ := by
  obtain ⟨u, hu, hper, hinj, hr⟩ := hC.exists_loop_of_isCompact hCc
  let p : Path s₀ (u 0) := PathConnectedSpace.somePath s₀ (u 0)
  exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((p.trans (periodLoop hu hper)).trans p.symm)), u, hu, hper, p,
    hinj, hr, rfl⟩

/-- **A compact boundary component has one length**: `GX.GeodesicBoundaryStructure.length` is the length of l.3186 for it. -/
theorem IsBoundaryComponent.hasLength_iff_of_isCompact [T2Space S] [PathConnectedSpace S] {C : Set S}
    (hC : A.IsBoundaryComponent C) (hCc : IsCompact C) (ℓ : ℝ) : A.HasLength C ℓ ↔ ℓ = A.length C := by
  obtain ⟨x, hx, -⟩ := id hC
  obtain ⟨γ, hγ⟩ := hC.exists_isBoundaryLoop_of_isCompact hCc x
  obtain ⟨h, hh⟩ := A.exists_isHolonomy x
  obtain ⟨ℓ', hℓ', -⟩ := hh.exists_length hC.subset hγ
  rw [hℓ'.length_eq hC.subset]
  exact ⟨fun h => HasLength.unique hC.subset h hℓ', fun h => h ▸ hℓ'⟩

end GeodesicBoundaryStructure

section Pair

/-! ## 9. `bbsprop:pp` for a complete surface -/

universe u

open GeodesicBoundaryStructure

/-- **The data of l.3182–3187 for a surface that need not be compact**: « a surface `S` with some boundary component and negative Euler
characteristic », « two hyperbolic metrics `μ_l` and `μ_r` with geodesic boundary such that each boundary component has the same length ».
The metrics are complete, for one orientation of `S`; none has a cusp, so that `x⁺(h_l(γ))`, `x⁺(h_r(γ))` of l.3206 are defined for
`γ ≠ 1`; a boundary component is compact, so that a loop represents it (l.3254) and it has a length; `π₁(S)` is not cyclic, which is what
is used of `χ(S) < 0`. `S` may have ends of infinite area, and infinitely many boundary components. `S` is supposed
Hausdorff and connected in the theorems. -/
structure CompleteSurfacePair (S : Type u) [TopologicalSpace S] extends SurfacePair S where
  /-- `μ_l` is complete -/
  complete_left : left.IsComplete
  /-- `μ_r` is complete -/
  complete_right : right.IsComplete
  /-- `μ_l` has no cusp -/
  no_cusp_left : ¬ left.HasCusp
  /-- `μ_r` has no cusp -/
  no_cusp_right : ¬ right.HasCusp
  /-- the boundary components are compact -/
  isCompact_component : ∀ C, left.IsBoundaryComponent C → IsCompact C
  /-- what is used of « negative Euler characteristic » -/
  noncyclic : ∀ s₀ : S, ¬ IsCyclic (FundamentalGroup S s₀)

/-- **A compact surface has all these properties**: the data `GX.SurfacePair` on a compact `S` are data `GX.CompleteSurfacePair`. -/
def SurfacePair.toCompleteSurfacePair {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (P : SurfacePair S) : CompleteSurfacePair S where
  toSurfacePair := P
  complete_left := isComplete_of_compact P.left
  complete_right := isComplete_of_compact P.right
  no_cusp_left := no_cusp_of_compact P.left
  no_cusp_right := no_cusp_of_compact P.right
  isCompact_component _ hC := hC.isClosed.isCompact
  noncyclic s₀ := by
    rintro ⟨c, hc⟩
    obtain ⟨h, H⟩ := P.left.exists_isHolonomy s₀
    obtain ⟨γ, hγ⟩ := H.exists_notMem_zpowers c
    exact hγ (hc γ)

namespace CompleteSurfacePair

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] (P : CompleteSurfacePair S)

/-- **The holonomies `(h_l, h_r)` have the properties (H1)–(H4)** of `GX.HolonomyPair`, for any choice `c` of loops that represent the
boundary components. -/
def holonomyPair {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)}
    (Hl : P.left.IsHolonomy s₀ hl) (Hr : P.right.IsHolonomy s₀ hr) (c : P.left.BoundaryComponent → FundamentalGroup S s₀)
    (hc : ∀ C, IsBoundaryLoop s₀ C.1 (c C)) : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent where
  hl := hl
  hr := hr
  finite_bounded C := (P.complete_left.finite_bounded Hl C).subset fun _ ⟨M, _, hM, _, h, _⟩ => ⟨M, hM, h⟩
  hyperbolic_left _ := P.complete_left.isHyperbolic P.no_cusp_left Hl
  hyperbolic_right _ := P.complete_right.isHyperbolic P.no_cusp_right Hr
  exists_three := P.complete_left.exists_three P.no_cusp_left Hl (P.noncyclic s₀)
  cyclic _ _ _ _ _ _ _ _ _ := P.sameOrientation.cyclicOrder_of_complete P.complete_left P.complete_right Hl Hr
  c := c
  c_ne_one C h := by
    obtain ⟨h1, h2⟩ := Hl.trSq_eq C.2 (hc C)
    rw [h, map_one, PSL2.trSq_one] at h2
    have h3 := Real.one_lt_cosh.2 (half_pos h1).ne'
    nlinarith
  side C _ _ hp hq _ _ _ _ := P.complete_left.side P.no_cusp_left Hl C.2 (hc C) hp hq
  eq_of_conj C C' _ h := Subtype.ext (P.complete_left.eq_of_conj C.2 C'.2 (hc C) (hc C') h)
  length_eq C := by
    rw [(Hl.trSq_eq C.2 (hc C)).2, (Hr.trSq_eq (C.2.of_sameOrientation P.sameOrientation) (hc C)).2, P.length_eq C.1 C.2]

/-- **The proposition of l.3243–3250 for a surface that need not be compact**, `h_l`, `h_r` being any holonomies of `μ_l`, `μ_r`. There
are loops that represent the boundary components, and `M = Ω/π₁(S)`, `M̂` as in `GX.HolonomyPair.SingularSpacetime`: a Hausdorff
singular AdS spacetime, with regular part `M`, the singular lines of which are one future and one past BTZ-type line for each boundary
component of `S`, no other; there is at least one. The ends of infinite area give no singular line. -/
theorem exists_spacetime {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧
      (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime := by
  haveI := P.left.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose c hc using fun C : P.left.BoundaryComponent => C.2.exists_isBoundaryLoop_of_isCompact (P.isCompact_component C.1 C.2) s₀
  obtain ⟨x, hx⟩ := P.bdry_nonempty
  exact ⟨P.holonomyPair Hl Hr c hc, rfl, rfl, hc, ⟨⟨_, x, hx, rfl⟩⟩, HolonomyPair.nonempty_singularSpacetime _⟩

/-- The same for loops given in advance: `c C` is any loop that represents the boundary component `C` (l.3254–3255). -/
theorem exists_spacetime_of_loops {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) (c : P.left.BoundaryComponent → FundamentalGroup S s₀) (hc : ∀ C, IsBoundaryLoop s₀ C.1 (c C)) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧ D.c = c ∧
      Nonempty D.SingularSpacetime :=
  ⟨P.holonomyPair Hl Hr c hc, rfl, rfl, rfl, HolonomyPair.nonempty_singularSpacetime _⟩

/-- The same, with the existence of the holonomies, at any base point. -/
theorem exists_holonomy_spacetime (s₀ : S) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, P.left.IsHolonomy s₀ D.hl ∧
      P.right.IsHolonomy s₀ D.hr ∧ (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧
      Nonempty D.SingularSpacetime := by
  obtain ⟨hl, Hl⟩ := P.left.exists_isHolonomy s₀
  obtain ⟨hr, Hr⟩ := P.right.exists_isHolonomy s₀
  obtain ⟨D, rfl, rfl, h⟩ := P.exists_spacetime Hl Hr
  exact ⟨D, Hl, Hr, h⟩

end CompleteSurfacePair

/-- **The statement of `GX.SurfacePair.exists_spacetime`, for `S` compact, is a case of the theorem.** -/
theorem SurfacePair.exists_spacetime_of_compact {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (P : SurfacePair S) {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧
      (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime :=
  P.toCompleteSurfacePair.exists_spacetime Hl Hr

end Pair

/-! ## 10. Charts onto balls of one radius -/

namespace GeodesicBoundaryStructure

open HypSeg

universe u
variable {S : Type u} [TopologicalSpace S] {A : GeodesicBoundaryStructure S} {s₀ : S} {dev : UniversalCover S s₀ → ℍ}

theorem contractibleSpace_ball_half (c : HypHalf) {r : ℝ} (hr : 0 < r) : ContractibleSpace (Metric.ball c r) := by
  have h0 : ∀ (z : HypHalf) t, 0 ≤ (segPt z.1 c.1 t).re := fun z t => by
    rw [segPt_re]
    have h0 := z.2; have h1 := c.2; have h2 := t.2.1; have h3 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    positivity
  have h1 : ∀ (z : Metric.ball c r) t, (⟨segPt z.1.1 c.1 t, h0 z.1 t⟩ : HypHalf) ∈ Metric.ball c r := fun z t =>
    seg_subset_ball (c := c.1) z.2 (Metric.mem_ball_self hr) (segPt_mem _ _ t)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨c, Metric.mem_ball_self hr⟩, ⟨{
    toFun := fun p => ⟨⟨segPt p.2.1.1 c.1 p.1, h0 p.2.1 p.1⟩, h1 p.2 p.1⟩
    continuous_toFun := ?_
    map_zero_left := fun z => Subtype.ext (Subtype.ext (segPt_zero _ _))
    map_one_left := fun z => Subtype.ext (Subtype.ext (segPt_one _ _)) }⟩⟩
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact continuous_segPt.comp (f := fun p : I × Metric.ball c r => ((p.2.1.1, c.1), p.1)) (by fun_prop)

/-- A piece from a section `W` on a ball of the half-plane model. -/
theorem _root_.GX.HypSeg.Piece.of_ball {E : Type*} [TopologicalSpace E] {D : E → ℍ} {c : HypHalf} {ε : ℝ} (hε : 0 < ε) {g : PSL(2, ℝ)}
    {W : Metric.ball c ε → E} (hW : Continuous W) (hWo : IsOpen (range W)) (hD : ∀ z, D (W z) = g • z.1.1) :
    ∃ τ, Piece D (W ⟨c, Metric.mem_ball_self hε⟩) ε g⁻¹ τ ∧ nbh D (W ⟨c, Metric.mem_ball_self hε⟩) ε g⁻¹ τ = range W := by
  classical
  set x := W ⟨c, Metric.mem_ball_self hε⟩
  have hdx : D x = g • c.1 := hD _
  have hd : ∀ w : ℍ, dist (g⁻¹ • w) c.1 = dist w (D x) := fun w => by rw [← dist_psl_smul g, smul_inv_smul, hdx]
  have hZ : ∀ z : halfBall g⁻¹ (D x) ε, (⟨g⁻¹ • z.1, z.2.2⟩ : HypHalf) ∈ Metric.ball c ε := fun z => by
    change dist (g⁻¹ • z.1) c.1 < ε
    rw [hd]; exact z.2.1
  let ζ : halfBall g⁻¹ (D x) ε → Metric.ball c ε := fun z => ⟨⟨g⁻¹ • z.1, z.2.2⟩, hZ z⟩
  have hζc : Continuous ζ := Continuous.subtype_mk (Continuous.subtype_mk ((continuous_const_smul g⁻¹).comp continuous_subtype_val) _) _
  have hζ : ∀ z, g • (ζ z).1.1 = z.1 := fun z => smul_inv_smul g z.1
  let τ : ℍ → E := fun z => if h : z ∈ halfBall g⁻¹ (D x) ε then W (ζ ⟨z, h⟩) else x
  have hτ : ∀ z h, τ z = W (ζ ⟨z, h⟩) := fun z h => dif_pos h
  have himg : τ '' halfBall g⁻¹ (D x) ε = range W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hτ z hz]; exact mem_range_self _
    · rintro ⟨w, rfl⟩
      have h2 : g • w.1.1 ∈ halfBall g⁻¹ (D x) ε := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, hdx, dist_psl_smul]; exact w.2
        · rw [mem_setOf_eq, inv_smul_smul]; exact w.1.2
      refine ⟨_, h2, ?_⟩
      rw [hτ _ h2]
      exact congrArg W (Subtype.ext (Subtype.ext (inv_smul_smul g w.1.1)))
  have hxh : D x ∈ halfBall g⁻¹ (D x) ε := ⟨Metric.mem_ball_self hε, by rw [mem_setOf_eq, hdx, inv_smul_smul]; exact c.2⟩
  refine ⟨τ, ⟨hε, ?_, fun z hz => ?_, ?_, hxh.2, by rw [himg]; exact hWo⟩, himg⟩
  · rw [continuousOn_iff_continuous_restrict]
    have : (halfBall g⁻¹ (D x) ε).restrict τ = W ∘ ζ := funext fun z => hτ z.1 z.2
    rw [this]; exact hW.comp hζc
  · rw [hτ z hz, hD]; exact hζ ⟨z, hz⟩
  · rw [hτ _ hxh]
    refine congrArg W (Subtype.ext (Subtype.ext ?_))
    change g⁻¹ • D x = c.1
    rw [hdx, inv_smul_smul]

/-- **If a chart around `x` has a ball of centre `x` and radius `ε` in its image, there is a piece of radius `ε`**, embedded in `S`. -/
theorem IsDevelopingMap.exists_piece_of_chart [PathConnectedSpace S] (hdev : A.IsDevelopingMap s₀ dev) (x : UniversalCover S s₀)
    {e : OpenPartialHomeomorph S HypHalf} (he : e ∈ A.atlas) (hx : x.pt ∈ e.source) {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball (e x.pt) ε ⊆ e.target) : ∃ g τ, Piece dev x ε g τ ∧ InjOn UniversalCover.pt (nbh dev x ε g τ) := by
  haveI := A.locPathConnectedSpace
  have hcov := UniversalCover.isCoveringMap_proj (y₀ := s₀) A.semilocallySimplyConnected
  set c := e x.pt with hc
  haveI := contractibleSpace_ball_half c hε
  haveI : LocPathConnectedSpace (Metric.ball c ε) := Metric.isOpen_ball.locPathConnectedSpace
  have hcB : c ∈ Metric.ball c ε := Metric.mem_ball_self hε
  have hoe : IsOpenEmbedding fun z : Metric.ball c ε => e.symm z.1 := by
    have h1 : IsOpenEmbedding (e.symm.source.restrict e.symm) := e.symm.isOpenEmbedding_restrict
    have h2 : IsOpenEmbedding (inclusion hball : Metric.ball c ε → e.target) :=
      ⟨IsEmbedding.inclusion hball, by rw [range_inclusion]; exact Metric.isOpen_ball.preimage continuous_subtype_val⟩
    exact h1.comp h2
  obtain ⟨W, ⟨hWc, hW⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ⟨fun z : Metric.ball c ε => e.symm z.1, hoe.continuous⟩ ⟨c, hcB⟩ x
    (by change x.pt = e.symm c; rw [hc, e.left_inv hx])
  have hWp : ∀ z, (W z).pt = e.symm z.1 := fun z => congrFun hW z
  have hWo : IsOpenMap W := by
    have hl : IsLocalHomeomorph (UniversalCover.proj S s₀ ∘ W) := by rw [hW]; exact hoe.isLocalHomeomorph
    exact (hl.of_comp hcov.isLocalHomeomorph W.continuous).isOpenMap
  have hWe : ∀ z, (W z).pt ∈ e.source ∧ e (W z).pt = z.1 := fun z => by
    rw [hWp]; exact ⟨e.map_target (hball z.2), e.right_inv (hball z.2)⟩
  classical
  obtain ⟨g, hg⟩ := exists_psl_of_local (f := fun z => if h : z ∈ Metric.ball c ε then dev (W ⟨z, h⟩) else dev x) Metric.isOpen_ball
    (isPreconnected_ball_half c ε) ⟨c, hcB⟩ fun z hz => by
      obtain ⟨g, hg⟩ := hdev e he (W ⟨z, hz⟩) (hWe _).1
      refine ⟨g, ?_⟩
      have h1 := W.continuous.continuousAt.eventually hg
      rw [nhds_subtype_eq_comap, eventually_comap] at h1
      filter_upwards [h1, Metric.isOpen_ball.mem_nhds hz] with w h1 h2
      rw [dif_pos h2, h1 ⟨w, h2⟩ rfl, (hWe _).2]
  have hg' : ∀ z : Metric.ball c ε, dev (W z) = g • z.1.1 := fun z => by
    have := hg z.1 z.2
    rwa [dif_pos z.2] at this
  obtain ⟨τ, P, hn⟩ := Piece.of_ball hε W.continuous hWo.isOpen_range hg'
  rw [hWc] at P hn
  refine ⟨g⁻¹, τ, P, ?_⟩
  rw [hn]
  rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩ h
  have h2 : (W z).pt = (W w).pt := h
  congr 1
  exact Subtype.ext (by rw [← (hWe z).2, ← (hWe w).2, h2])

/-- **Charts with a ball of one radius imply complete and without cusp.** For a surface that is not compact it is a way to verify the
hypotheses of `GX.CompleteSurfacePair`. -/
theorem isComplete_and_no_cusp [T2Space S] [ConnectedSpace S] {ε : ℝ} (hε : 0 < ε)
    (H : ∀ s, ∃ e ∈ A.atlas, s ∈ e.source ∧ Metric.ball (e s) ε ⊆ e.target) : A.IsComplete ∧ ¬ A.HasCusp := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨h, dev, hdev, hh⟩ := A.exists_isHolonomy s₀
  have H1 : ∀ x : UniversalCover S s₀, ∃ g τ, Piece dev x ε g τ ∧ InjOn UniversalCover.pt (nbh dev x ε g τ) := fun x => by
    obtain ⟨e, he, hx, hb⟩ := H x.pt
    exact hdev.exists_piece_of_chart x he hx hε hb
  have hc : A.IsComplete := isComplete_of_pieces hdev fun x => (H1 x).imp fun g h => h.imp fun τ h => h.1
  refine ⟨hc, IsHolonomy.no_cusp ⟨dev, hdev, hh⟩ fun γ hγ => ?_⟩
  haveI := A.t2Space_cover s₀
  refine isHyperbolic_of_le_dist (hc.isClosedEmbedding hdev).isClosed_range (hc.geodConvex hdev)
    ⟨_, mem_range_self (UniversalCover.base s₀)⟩ ?_ hε ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hh γ x⟩
  · rintro _ ⟨x, rfl⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨g, τ, P, hi⟩ := H1 x
    refine hγ (A.eq_one_of_deck_fix x (hi ?_ P.self_mem (congrFun (UniversalCover.deckHom γ).2 x)))
    exact (hc.lifts hdev x _).mem_nbh hdev.continuous P P.self_mem (by rw [hh]; exact Metric.mem_ball'.2 hlt)

end GeodesicBoundaryStructure

/-! ## 11. An instance that is not compact: a pair of pants with a funnel -/

namespace FunnelPants

open PantsSurface HypSeg GeodesicBoundaryStructure

/-! ### Estimates in `ℍ` -/

theorem dist_mir (z w : ℍ) : dist (mir z) (mir w) = dist z w := by
  have h : Real.cosh (dist (mir z) (mir w)) = Real.cosh (dist z w) := by
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist']
    change ((-z.re - -w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (2 * z.im * w.im) = _
    congr 1; ring
  have := (Real.cosh_abs (dist (mir z) (mir w))).trans h
  exact (Real.cosh_strictMonoOn.injOn.eq_iff (mem_Ici.2 dist_nonneg) (mem_Ici.2 dist_nonneg)).1 h

/-- If two points are at a distance `< ε`, with `sinh ε = 1 / 24`, a quadratic form of `GX.HypSeg.klein` (a multiple of `sinh` of the
distance to a geodesic, times `Im`) that is `≤ 0` at the first is small at the second. -/
theorem form_le {ε : ℝ} (hε : Real.sinh ε = 1 / 24) {q z : ℍ} (hd : dist q z < ε) {a b c : ℝ} (ha : a = 0 → b = 1 ∧ c = 0 ∨ b = -1 ∧ c = 0)
    (h0 : 0 < b ^ 2 - 4 * a * c) (h36 : b ^ 2 - 4 * a * c ≤ 36) (hq : a * nsq q + b * q.re + c ≤ 0) :
    a * nsq z + b * z.re + c ≤ z.im / 4 := by
  -- the case of `Re`
  have base : ∀ q z : ℍ, dist q z < ε → q.re ≤ 0 → z.re ≤ z.im / 24 := fun q z hd hq => by
    by_contra hc
    push Not at hc
    have hz := z.im_pos
    have hq' := q.im_pos
    have h1 : Real.cosh (dist q z) < Real.cosh ε := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_pos (lt_of_le_of_lt dist_nonneg hd)]; exact hd
    have h2 := Real.cosh_sq ε
    rw [hε] at h2
    rw [UpperHalfPlane.cosh_dist', div_lt_iff₀ (by positivity)] at h1
    have h3 : z.im ^ 2 / 576 < (q.re - z.re) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.cosh ε * z.im - q.im), Real.cosh_pos ε]
  have hz := z.im_pos
  -- an element of `PSL(2, ℝ)` that brings the form on `Re`
  by_cases ha0 : a = 0
  · subst ha0
    rcases ha rfl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := base q z hd (by linarith)
      linarith
    · have := base (mir q) (mir z) (by rw [dist_mir]; exact hd) (by simp only [mir_re]; linarith)
      simp only [mir_re] at this
      change -z.re ≤ z.im / 24 at this
      linarith
  · set r := √(b ^ 2 - 4 * a * c) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 h0
    have hr2 : r ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt h0.le
    have hr6 : r ≤ 6 := by nlinarith
    let M : SL(2, ℝ) := ⟨!![1, (b / r - 1) / (2 * (a / r)); a / r, (b / r + 1) / 2], by
      rw [Matrix.det_fin_two_of]; field_simp; ring⟩
    have key : ∀ w : ℍ, ∃ N > 0, (pslMk M • w).re * N = (a * nsq w + b * w.re + c) / r ∧ (pslMk M • w).im * N = w.im := fun w => by
      obtain ⟨N, hN, e1, e2⟩ := re_sl_smul M w
      refine ⟨N, hN, ?_, e2⟩
      rw [e1]
      simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, nsq]
      field_simp
      linear_combination (-(1 : ℝ)) * hr2
    obtain ⟨N, hN, e1, -⟩ := key q
    obtain ⟨N', hN', e3, e4⟩ := key z
    have h1 : (pslMk M • q).re ≤ 0 := by
      have : (pslMk M • q).re * N ≤ 0 := by rw [e1]; exact div_nonpos_of_nonpos_of_nonneg hq hr0.le
      exact nonpos_of_mul_nonpos_left this hN
    have h2 := mul_le_mul_of_nonneg_right (base _ _ (by rw [dist_psl_smul]; exact hd) h1) hN'.le
    rw [e3, div_mul_eq_mul_div, e4, div_le_iff₀ hr0] at h2
    nlinarith

theorem glz_le {ε : ℝ} (hε : Real.sinh ε = 1 / 24) {q z : ℍ} (hd : dist q z < ε) (i : Fin 3) :
    (glz i q ≤ 0 → glz i z ≤ z.im / 4) ∧ (0 ≤ glz i q → -(z.im / 4) ≤ glz i z) := by
  fin_cases i <;> simp only [glz, gl] <;> refine ⟨fun h => ?_, fun h => ?_⟩
  · have := form_le hε hd (a := 0) (b := 1) (c := 0) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · have := form_le hε hd (a := 0) (b := -1) (c := 0) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · have := form_le hε hd (a := 9) (b := -8) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · have := form_le hε hd (a := -9) (b := 8) (c := -1) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · have := form_le hε hd (a := 1) (b := -8) (c := 9) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · have := form_le hε hd (a := -1) (b := 8) (c := -9) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith

theorem frz_le {ε : ℝ} (hε : Real.sinh ε = 1 / 24) {q z : ℍ} (hd : dist q z < ε) {k : Fin 3} (hk : k ≠ 1) (h : frz k q ≤ 0) :
    frz k z ≤ z.im / 4 := by
  fin_cases k <;> simp only [frz, fr] at h ⊢
  · have := form_le hε hd (a := 2) (b := -5) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith
  · exact absurd rfl hk
  · have := form_le hε hd (a := 9) (b := 0) (c := -1) (by norm_num) (by norm_num) (by norm_num) (by linarith); linarith

/-- far from a side, the ball is on its good side -/
theorem glz_pos {ε : ℝ} (hε : Real.sinh ε = 1 / 24) {q z : ℍ} (hd : dist q z < ε) {i : Fin 3} (h : q.im / 2 ≤ glz i q) : 0 < glz i z := by
  by_contra hc
  push Not at hc
  have := (glz_le hε (by rwa [dist_comm]) i).1 hc
  linarith [q.im_pos]

theorem frz_pos {ε : ℝ} (hε : Real.sinh ε = 1 / 24) {q z : ℍ} (hd : dist q z < ε) {k : Fin 3} (hk : k ≠ 1) (h : q.im / 2 ≤ frz k q) :
    0 < frz k z := by
  by_contra hc
  push Not at hc
  have := frz_le hε (by rwa [dist_comm]) hk hc
  linarith [q.im_pos]

/-- two glued sides are far from each other -/
theorem glz_far {z : ℍ} {i j : Fin 3} (hij : i ≠ j) (h : glz i z < z.im / 2) : z.im / 2 ≤ glz j z := by
  by_contra hc
  push Not at hc
  have hz := z.im_pos
  fin_cases i <;> fin_cases j <;> simp [glz, gl, nsq] at * <;>
    nlinarith [sq_nonneg (z.im - 1), sq_nonneg (z.re - 1), sq_nonneg (3 * z.im - 1), sq_nonneg (z.im - 3), sq_nonneg (5 * z.re - 4)]

/-- the two free sides `0` and `2` are far from each other -/
theorem frz_far {z : ℍ} (h0 : frz 0 z < z.im / 2) (h2 : frz 2 z < z.im / 2) : False := by
  have hz := z.im_pos
  simp only [frz, fr, nsq] at *
  nlinarith [sq_nonneg (z.im - 1), sq_nonneg (z.re - 1), sq_nonneg (3 * z.re - 1), sq_nonneg (18 * z.im - 1), sq_nonneg (4 * z.im - 1)]

/-- opposite sides are far from each other -/
theorem opp_far {z : ℍ} {i : Fin 3} (hi : i ≠ 1) (h0 : glz i z < z.im / 2) : z.im / 2 ≤ frz i z := by
  by_contra h2
  push Not at h2
  have hz := z.im_pos
  fin_cases i <;> simp [glz, frz, gl, fr, nsq] at * <;>
    nlinarith [sq_nonneg (z.im - 1), sq_nonneg (z.re - 1), sq_nonneg (4 * z.im - 3), sq_nonneg (3 * z.re - 1), sq_nonneg (18 * z.im - 1)]

/-- the free side `k` of the chart: the other one is far -/
theorem exists_free (z : ℍ) : ∃ k : Fin 3, k ≠ 1 ∧ ∀ l, l ≠ 1 → l ≠ k → z.im / 2 ≤ frz l z := by
  by_cases h : frz 0 z < z.im / 2
  · refine ⟨0, by decide, fun l h1 h0 => ?_⟩
    obtain rfl : l = 2 := by fin_cases l <;> simp_all
    by_contra h2
    exact frz_far h (not_le.1 h2)
  · refine ⟨2, by decide, fun l h1 h0 => ?_⟩
    obtain rfl : l = 0 := by fin_cases l <;> simp_all
    exact not_lt.1 h

theorem exists_free' {z : ℍ} {i : Fin 3} (hi : glz i z < z.im / 2) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ 1 ∧ ∀ l, l ≠ 1 → l ≠ k → z.im / 2 ≤ frz l z := by
  fin_cases i
  · refine ⟨2, by decide, by decide, fun l h1 h0 => ?_⟩
    obtain rfl : l = 0 := by fin_cases l <;> simp_all
    exact opp_far (by decide) hi
  · obtain ⟨k, hk, h⟩ := exists_free z
    exact ⟨k, hk, hk, h⟩
  · refine ⟨0, by decide, by decide, fun l h1 h0 => ?_⟩
    obtain rfl : l = 2 := by fin_cases l <;> simp_all
    exact opp_far (by decide) hi

theorem dist_refl (i : Fin 3) (z w : ℍ) : dist (refl i z) (refl i w) = dist z w := by
  change dist (turn i • mir z) (turn i • mir w) = _
  rw [dist_psl_smul, dist_mir]

theorem dist_mirB (b : Bool) (z w : ℍ) : dist (mirB b z) (mirB b w) = dist z w := by
  cases b
  · rfl
  · exact dist_mir z w

/-! ### The surface -/

/-- **The surface**: two copies of the part of `ℍ` bounded by five of the six sides of the hexagon of `GX.PantsSurface.pants`, glued along the
three sides `gl i = 0`. Instead of the boundary circle over the side `fr 1 = 0` there is an end of infinite area, a funnel. -/
def fpants : Set (ℝ × ℝ × ℝ) := {p | (∀ i, 0 ≤ gl i p.1 p.2.1) ∧ (p.1 ^ 2 < p.2.1 ∧ ∀ k, k ≠ 1 → 0 ≤ fr k p.1 p.2.1) ∧ p.2.2 ^ 2 = prd p.1 p.2.1}

instance : ConnectedSpace fpants := by
  rw [← isConnected_iff_connectedSpace]
  set H : Set (ℝ × ℝ) := {p | (∀ i, 0 ≤ gl i p.1 p.2) ∧ p.1 ^ 2 < p.2 ∧ ∀ k, k ≠ 1 → 0 ≤ fr k p.1 p.2} with hH
  have hc : Convex ℝ H := by
    rintro ⟨x, w⟩ ⟨h1, h0, h2⟩ ⟨x', w'⟩ ⟨h1', h0', h2'⟩ a b ha hb hab
    refine ⟨fun i => ?_, ?_, fun k hk => ?_⟩
    · have := h1 i; have := h1' i
      fin_cases i <;> dsimp [gl] at * <;> nlinarith
    · dsimp at *
      obtain rfl : b = 1 - a := by linarith
      have e : a * w + (1 - a) * w' - (a * x + (1 - a) * x') ^ 2 = a * (w - x ^ 2) + (1 - a) * (w' - x' ^ 2) + a * (1 - a) * (x - x') ^ 2 := by
        ring
      have : 0 < a * (w - x ^ 2) + (1 - a) * (w' - x' ^ 2) := by
        rcases ha.eq_or_lt with h | h
        · rw [← h]; linarith
        · have h3 := mul_pos h (sub_pos.2 h0)
          have h4 := mul_nonneg hb (sub_pos.2 h0').le
          linarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - x'))]
    · have := h2 k hk; have := h2' k hk
      fin_cases k
      · dsimp [fr] at *; nlinarith
      · exact absurd rfl hk
      · dsimp [fr] at *; nlinarith
  have h0 : ((0, 1) : ℝ × ℝ) ∈ H := ⟨fun i => by fin_cases i <;> norm_num [gl], by norm_num, fun i _ => by fin_cases i <;> norm_num [fr]⟩
  have hprd : ∀ p ∈ H, 0 ≤ prd p.1 p.2 := fun p hp => mul_nonneg (mul_nonneg (hp.1 0) (hp.1 1)) (hp.1 2)
  have hs : Continuous fun p : ℝ × ℝ => √(prd p.1 p.2) := continuous_prd.sqrt
  have e : fpants = (fun p : ℝ × ℝ => (p.1, p.2, √(prd p.1 p.2))) '' H ∪ (fun p : ℝ × ℝ => (p.1, p.2, -√(prd p.1 p.2))) '' H := by
    ext ⟨x, w, s⟩
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases le_total 0 s with h | h
      · refine Or.inl ⟨(x, w), ⟨h1, h2⟩, ?_⟩
        have : √(prd x w) = s := by rw [← h3]; exact Real.sqrt_sq h
        simp only [this]
      · refine Or.inr ⟨(x, w), ⟨h1, h2⟩, ?_⟩
        have : √(prd x w) = -s := by
          rw [← h3, ← neg_sq]; exact Real.sqrt_sq (by change 0 ≤ -s; linarith)
        simp only [this, neg_neg]
    · rintro (⟨p, hp, he⟩ | ⟨p, hp, he⟩) <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he
      · exact ⟨hp.1, hp.2, Real.sq_sqrt (hprd p hp)⟩
      · refine ⟨hp.1, hp.2, ?_⟩
        rw [neg_sq]; exact Real.sq_sqrt (hprd p hp)
  rw [e]
  refine IsConnected.union ⟨(0, 1, 0), ⟨(0, 1), h0, by simp [prd, gl]⟩, ⟨(0, 1), h0, by simp [prd, gl]⟩⟩ ?_ ?_
  · exact (hc.isConnected ⟨_, h0⟩).image _ (by fun_prop)
  · exact (hc.isConnected ⟨_, h0⟩).image _ (by fun_prop)

/-- the point of the half-plane under a point of the surface -/
def pt (p : fpants) : ℍ := ⟨⟨p.1.1, √(p.1.2.1 - p.1.1 ^ 2)⟩, Real.sqrt_pos.2 (sub_pos.2 p.2.2.1.1)⟩

@[simp] theorem pt_re (p : fpants) : (pt p).re = p.1.1 := rfl
@[simp] theorem nsq_pt (p : fpants) : nsq (pt p) = p.1.2.1 := by
  change p.1.1 ^ 2 + √(p.1.2.1 - p.1.1 ^ 2) ^ 2 = _
  rw [Real.sq_sqrt (sub_nonneg.2 p.2.2.1.1.le)]; ring

theorem continuous_pt : Continuous pt := by
  refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
  change Continuous fun p : fpants => (⟨p.1.1, √(p.1.2.1 - p.1.1 ^ 2)⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

theorem glz_pt (i : Fin 3) (p : fpants) : glz i (pt p) = gl i p.1.1 p.1.2.1 := by simp [glz]
theorem frz_pt (i : Fin 3) (p : fpants) : frz i (pt p) = fr i p.1.1 p.1.2.1 := by simp [frz]

theorem sq_eq (p : fpants) : p.1.2.2 ^ 2 = prz (pt p) := by rw [p.2.2.2]; simp [prz]

theorem gl_pos_of_ne {p : fpants} (h : p.1.2.2 ≠ 0) (i : Fin 3) : 0 < glz i (pt p) := by
  refine lt_of_le_of_ne (by rw [glz_pt]; exact p.2.1 i) fun h0 => h ?_
  have := sq_eq p
  rw [prz_eq_zero h0.symm] at this
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

theorem exists_gl_eq_zero {p : fpants} (h : p.1.2.2 = 0) : ∃ i, glz i (pt p) = 0 := by
  have := sq_eq p
  rw [h, prz_eq] at this
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  rcases mul_eq_zero.1 this.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · exact ⟨2, h⟩

theorem lft_mem {c : ℝ} (hc : c = 1 ∨ c = -1) {z : ℍ} (h1 : ∀ i, 0 ≤ glz i z) (h2 : ∀ i, i ≠ 1 → 0 ≤ frz i z) : lft c z ∈ fpants := by
  refine ⟨h1, ⟨re_sq_lt z, h2⟩, ?_⟩
  have : 0 ≤ prz z := mul_nonneg (mul_nonneg (h1 0) (h1 1)) (h1 2)
  change (c * √(prz z)) ^ 2 = prz z
  rw [mul_pow, Real.sq_sqrt this]; rcases hc with rfl | rfl <;> ring

theorem pt_lft {c : ℝ} {z : ℍ} (h : lft c z ∈ fpants) : pt ⟨lft c z, h⟩ = z := uhp_ext rfl (nsq_pt _)

theorem lft_pt_pos {p : fpants} (h : 0 ≤ p.1.2.2) : lft 1 (pt p) = p.1 := by
  refine Prod.ext rfl (Prod.ext (nsq_pt p) ?_)
  change 1 * √(prz (pt p)) = _
  rw [← sq_eq, Real.sqrt_sq h, one_mul]

theorem lft_pt_neg {p : fpants} (h : p.1.2.2 ≤ 0) : lft (-1) (pt p) = p.1 := by
  refine Prod.ext rfl (Prod.ext (nsq_pt p) ?_)
  change -1 * √(prz (pt p)) = _
  rw [← sq_eq, ← neg_sq, Real.sqrt_sq (by linarith)]; ring

/-- Charts from a map to `ℍ`, its inverse, and an element of `PSL(2, ℝ)` that sends the image in the half-plane. -/
theorem exists_chart {f : fpants → ℍ} {J : ℍ → ℝ × ℝ × ℝ} (hJ : Continuous J) (g : PSL(2, ℝ)) {V : Set fpants} (hV : IsOpen V)
    {N : Set ℍ} (hN : IsOpen N) (hf : ∀ p ∈ V, ContinuousAt f p)
    (h1 : ∀ p ∈ V, f p ∈ N ∧ 0 ≤ (g • f p).re ∧ J (f p) = p.1)
    (h2 : ∀ y ∈ N, 0 ≤ (g • y).re → ∃ h : J y ∈ fpants, (⟨J y, h⟩ : fpants) ∈ V ∧ f ⟨J y, h⟩ = y) :
    ∃ e : OpenPartialHomeomorph fpants HypHalf, e.target = {z | g⁻¹ • z.1 ∈ N} ∧ e.source = V ∧ ∀ p ∈ V, (e p).1 = g • f p := by
  classical
  let F : fpants → HypHalf := fun p => if h : 0 ≤ (g • f p).re then ⟨g • f p, h⟩ else ⟨imAxisPt 0, le_rfl⟩
  have hF : ∀ p ∈ V, (F p).1 = g • f p := fun p hp => by simp only [F, dif_pos (h1 p hp).2.1]
  let p₀ : fpants := ⟨(0, 1, 0), fun i => by fin_cases i <;> norm_num [gl], ⟨by norm_num, fun i _ => by fin_cases i <;> norm_num [fr]⟩,
    by simp [prd, gl]⟩
  let B : HypHalf → fpants := fun z => if h : J (g⁻¹ • z.1) ∈ fpants then ⟨J (g⁻¹ • z.1), h⟩ else p₀
  have hz : ∀ z : HypHalf, 0 ≤ (g • g⁻¹ • z.1).re := fun z => by rw [smul_inv_smul]; exact z.2
  have hB : ∀ z : HypHalf, g⁻¹ • z.1 ∈ N → (B z).1 = J (g⁻¹ • z.1) ∧ B z ∈ V ∧ f (B z) = g⁻¹ • z.1 := fun z hzN => by
    obtain ⟨h, h3, h4⟩ := h2 _ hzN (hz z)
    have : B z = ⟨J (g⁻¹ • z.1), h⟩ := dif_pos h
    rw [this]; exact ⟨rfl, h3, h4⟩
  have hc : Continuous fun z : HypHalf => g⁻¹ • z.1 := (continuous_const_smul g⁻¹).comp continuous_subtype_val
  refine ⟨{
    toFun := F
    invFun := B
    source := V
    target := {z | g⁻¹ • z.1 ∈ N}
    map_source' := fun p hp => ?_
    map_target' := fun z hz => (hB z hz).2.1
    left_inv' := fun p hp => ?_
    right_inv' := fun z hz => ?_
    open_source := hV
    open_target := hN.preimage hc
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }, rfl, rfl, hF⟩
  · change g⁻¹ • (F p).1 ∈ N
    rw [hF p hp, inv_smul_smul]; exact (h1 p hp).1
  · have h3 : g⁻¹ • (F p).1 = f p := by rw [hF p hp, inv_smul_smul]
    refine Subtype.ext ?_
    rw [(hB (F p) (by rw [h3]; exact (h1 p hp).1)).1, h3, (h1 p hp).2.2]
  · refine Subtype.ext ?_
    rw [hF _ (hB z hz).2.1, (hB z hz).2.2, smul_inv_smul]
  · refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    refine ContinuousOn.congr (f := fun p => g • f p) (fun p hp => ?_) hF
    exact ((continuous_const_smul g).continuousAt.comp (hf p hp)).continuousWithinAt
  · refine IsEmbedding.subtypeVal.continuousOn_iff.2 ?_
    exact ContinuousOn.congr (hJ.comp hc).continuousOn fun z hz => (hB z hz).1

/-- The map to `ℍ` on the open sheets: the point of the hexagon on the sheet `s > 0`, its image by `z ↦ −z̄` on the other. -/
def sheet (b : Bool) (p : fpants) : ℍ := mirB b (pt p)

/-- The map to `ℍ` that unfolds the surface along the glued side `i`. -/
def fold (i : Fin 3) (p : fpants) : ℍ := if 0 ≤ p.1.2.2 then pt p else refl i (pt p)

/-- the free sides other than `k` -/
def Oth (k l : Fin 3) : Prop := l ≠ 1 ∧ l ≠ k

theorem exists_sheetChart (b : Bool) {k : Fin 3} (hk1 : k ≠ 1) : ∃ e : OpenPartialHomeomorph fpants HypHalf,
    e.target = {z | (∀ i, True → 0 < glz i (mirB b ((toHalf b k)⁻¹ • z.1))) ∧ ∀ l, Oth k l → 0 < frz l (mirB b ((toHalf b k)⁻¹ • z.1))} ∧
    e.source = {p | 0 < sgn b * p.1.2.2 ∧ ∀ l, Oth k l → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf b k • sheet b p := by
  have hs : Continuous fun p : fpants => p.1.2.2 := by fun_prop
  have hsg : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
  have a1 : IsOpen {p : fpants | 0 < sgn b * p.1.2.2 ∧ ∀ l, Oth k l → 0 < frz l (pt p)} :=
    (isOpen_lt continuous_const (continuous_const.mul hs)).inter
      (isOpen_all (Oth k) fun l => (continuous_frz l).comp continuous_pt)
  have a2 : IsOpen {z | (∀ i, True → 0 < glz i (mirB b z)) ∧ ∀ l, Oth k l → 0 < frz l (mirB b z)} :=
    (isOpen_all (fun _ => True) fun l => (continuous_glz l).comp (continuous_mirB b)).inter
      (isOpen_all (Oth k) fun l => (continuous_frz l).comp (continuous_mirB b))
  obtain ⟨e, het, he, he'⟩ := exists_chart (f := sheet b) (J := fun z => lft (sgn b) (mirB b z))
    ((continuous_lft _).comp (continuous_mirB b)) (toHalf b k) a1 a2
    (fun p _ => ((continuous_mirB b).comp continuous_pt).continuousAt) (by
      rintro p ⟨hp, hp'⟩
      have hne : p.1.2.2 ≠ 0 := by rintro h; rw [h] at hp; simp at hp
      simp only [sheet, mem_setOf_eq, mirB_mirB]
      refine ⟨⟨fun i _ => gl_pos_of_ne hne i, hp'⟩, ?_, ?_⟩
      · obtain ⟨c, hc, h⟩ := toHalf_spec b k (mirB b (pt p))
        rw [h, mirB_mirB, frz_pt]; exact mul_nonneg hc.le (p.2.2.1.2 k hk1)
      · cases b <;> simp only [sgn, Bool.false_eq_true, if_false, if_true] at hp ⊢
        · exact lft_pt_pos (by linarith)
        · exact lft_pt_neg (by linarith)) (by
      rintro y ⟨h1', h2⟩ h3
      have h1 : ∀ i, 0 < glz i (mirB b y) := fun i => h1' i trivial
      obtain ⟨c, hc, h⟩ := toHalf_spec b k y
      rw [h] at h3
      have h4 : 0 ≤ frz k (mirB b y) := nonneg_of_mul_nonneg_right h3 hc
      have hm := lft_mem hsg (fun i => (h1 i).le) (fun i hi1 => by
        by_cases hi : i = k
        · rw [hi]; exact h4
        · exact (h2 i ⟨hi1, hi⟩).le)
      refine ⟨hm, ⟨?_, ?_⟩, ?_⟩
      · change 0 < sgn b * (sgn b * √(prz (mirB b y)))
        have := Real.sqrt_pos.2 (prz_pos h1)
        rw [← mul_assoc]; rcases hsg with h | h <;> rw [h] <;> linarith
      · rw [pt_lft]; exact h2
      · rw [sheet, pt_lft, mirB_mirB])
  exact ⟨e, het, he, by rw [he]; exact he'⟩

theorem continuousAt_fold {i : Fin 3} {p : fpants} (hp : ∀ j, j ≠ i → 0 < glz j (pt p)) : ContinuousAt (fold i) p := by
  have hs : Continuous fun p : fpants => p.1.2.2 := by fun_prop
  have c2 : Continuous fun p => refl i (pt p) := (continuous_refl i).comp continuous_pt
  rcases lt_trichotomy p.1.2.2 0 with h | h | h
  · refine c2.continuousAt.congr ?_
    filter_upwards [hs.continuousAt.eventually (gt_mem_nhds h)] with q hq
    rw [fold, if_neg (not_le.2 hq)]
  · obtain ⟨j, hj⟩ := exists_gl_eq_zero h
    have hji : j = i := by by_contra hne; have := hp j hne; linarith
    have he : fold i p = pt p := by rw [fold, if_pos h.ge]
    rw [ContinuousAt, he]
    refine Tendsto.if' (continuous_pt.tendsto p) ?_
    have := c2.tendsto p
    rwa [refl_eq (hji ▸ hj)] at this
  · refine continuous_pt.continuousAt.congr ?_
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds h)] with q hq
    rw [fold, if_pos (le_of_lt hq)]

/-- the part of `ℍ` of the chart around the glued side `i` -/
def foldQ (i k : Fin 3) : Set ℍ := {z | (∀ j, j ≠ i → 0 < glz j z) ∧ ∀ l, Oth k l → 0 < frz l z}

theorem exists_foldChart (i k : Fin 3) (hki : k ≠ i) (hk1 : k ≠ 1) : ∃ e : OpenPartialHomeomorph fpants HypHalf,
    e.target = {z | (0 ≤ glz i ((toHalf false k)⁻¹ • z.1) → (toHalf false k)⁻¹ • z.1 ∈ foldQ i k) ∧
      (glz i ((toHalf false k)⁻¹ • z.1) ≤ 0 → refl i ((toHalf false k)⁻¹ • z.1) ∈ foldQ i k)} ∧
    e.source = {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, Oth k l → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf false k • fold i p := by
  classical
  let Q : Set ℍ := foldQ i k
  have hQ : IsOpen Q := (isOpen_all (· ≠ i) continuous_glz).inter (isOpen_all (Oth k) continuous_frz)
  let J : ℍ → ℝ × ℝ × ℝ := fun z => if 0 ≤ glz i z then lft 1 z else lft (-1) (refl i z)
  have hJ : Continuous J := by
    refine Continuous.if_le (continuous_lft 1) ((continuous_lft (-1)).comp (continuous_refl i)) continuous_const
      (continuous_glz i) fun z hz => ?_
    rw [refl_eq hz.symm, lft, lft, prz_eq_zero hz.symm]; simp
  have hfr : ∀ z, 0 ≤ (toHalf false k • z).re ↔ 0 ≤ frz k z := fun z => by
    obtain ⟨c, hc, h⟩ := toHalf_spec false k z
    rw [h]; exact mul_nonneg_iff_of_pos_left hc
  have a2 : IsOpen {z | (0 ≤ glz i z → z ∈ Q) ∧ (glz i z ≤ 0 → refl i z ∈ Q)} := by
    rw [← isClosed_compl_iff]
    have : {z | (0 ≤ glz i z → z ∈ Q) ∧ (glz i z ≤ 0 → refl i z ∈ Q)}ᶜ =
        ({z | 0 ≤ glz i z} ∩ Qᶜ) ∪ ({z | glz i z ≤ 0} ∩ refl i ⁻¹' Qᶜ) := by
      ext z; simp only [mem_compl_iff, mem_setOf_eq, mem_union, mem_inter_iff, mem_preimage]; tauto
    rw [this]
    exact ((isClosed_le continuous_const (continuous_glz i)).inter hQ.isClosed_compl).union
      ((isClosed_le (continuous_glz i) continuous_const).inter (hQ.isClosed_compl.preimage (continuous_refl i)))
  obtain ⟨e, het, he, he'⟩ := exists_chart (f := fold i) hJ (toHalf false k)
    (V := {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, Oth k l → 0 < frz l (pt p)}) (hQ.preimage continuous_pt) a2
    (fun p hp => continuousAt_fold hp.1) (by
      intro p hp
      have hgi : 0 ≤ glz i (pt p) := by rw [glz_pt]; exact p.2.1 i
      have hfk : 0 ≤ frz k (pt p) := by rw [frz_pt]; exact p.2.2.1.2 k hk1
      rw [hfr]
      by_cases h : 0 ≤ p.1.2.2
      · rw [fold, if_pos h]
        refine ⟨⟨fun _ => hp, fun h0 => ?_⟩, hfk, ?_⟩
        · rw [refl_eq (le_antisymm h0 hgi)]; exact hp
        · simp only [J, if_pos hgi]; exact lft_pt_pos h
      · rw [fold, if_neg h]
        push Not at h
        have h1 : glz i (refl i (pt p)) < 0 := glz_refl_pos.1 (by rw [refl_refl]; exact gl_pos_of_ne h.ne i)
        refine ⟨⟨fun h0 => absurd h0 (not_le.2 h1), fun _ => by rw [refl_refl]; exact hp⟩, ?_, ?_⟩
        · obtain ⟨c, hc, h2⟩ := frz_refl hki (pt p)
          rw [h2]; exact mul_nonneg hc.le hfk
        · simp only [J, if_neg (not_le.2 h1), refl_refl]; exact lft_pt_neg h.le) (by
      rintro y ⟨h1, h2⟩ h3
      rw [hfr] at h3
      by_cases h : 0 ≤ glz i y
      · have hy := h1 h
        have hm : lft 1 y ∈ fpants := lft_mem (Or.inl rfl) (fun j => by
          by_cases hj : j = i
          · rw [hj]; exact h
          · exact (hy.1 j hj).le) (fun l hl1 => by
          by_cases hl : l = k
          · rw [hl]; exact h3
          · exact (hy.2 l ⟨hl1, hl⟩).le)
        have hJy : J y = lft 1 y := if_pos h
        rw [hJy]
        refine ⟨hm, by rw [mem_setOf_eq, pt_lft]; exact hy, ?_⟩
        rw [fold, if_pos, pt_lft]
        change 0 ≤ 1 * √(prz y); positivity
      · push Not at h
        have hy := h2 h.le
        have hg : 0 < glz i (refl i y) := glz_refl_pos.2 h
        have hm : lft (-1) (refl i y) ∈ fpants := lft_mem (Or.inr rfl) (fun j => by
          by_cases hj : j = i
          · rw [hj]; exact hg.le
          · exact (hy.1 j hj).le) (fun l hl1 => by
          by_cases hl : l = k
          · obtain ⟨c, hc, h4⟩ := frz_refl hki y
            rw [hl, h4]; exact mul_nonneg hc.le h3
          · exact (hy.2 l ⟨hl1, hl⟩).le)
        have hJy : J y = lft (-1) (refl i y) := if_neg (not_le.2 h)
        rw [hJy]
        refine ⟨hm, by rw [mem_setOf_eq, pt_lft]; exact hy, ?_⟩
        rw [fold, if_neg, pt_lft, refl_refl]
        change ¬ 0 ≤ -1 * √(prz (refl i y))
        have := Real.sqrt_pos.2 (prz_pos (z := refl i y) fun j => by
          by_cases hj : j = i
          · rw [hj]; exact hg
          · exact hy.1 j hj)
        linarith)
  exact ⟨e, het, he, by rw [he]; exact he'⟩

/-! ### The metric -/

/-- a chart on an open sheet -/
def IsSheetChart (b : Bool) (k : Fin 3) (e : OpenPartialHomeomorph fpants HypHalf) : Prop :=
  e.source = {p | 0 < sgn b * p.1.2.2 ∧ ∀ l, Oth k l → 0 < frz l (pt p)} ∧ ∀ p ∈ e.source, (e p).1 = toHalf b k • sheet b p

/-- a chart around the glued side `i` -/
def IsFoldChart (i k : Fin 3) (e : OpenPartialHomeomorph fpants HypHalf) : Prop :=
  e.source = {p | (∀ j, j ≠ i → 0 < glz j (pt p)) ∧ ∀ l, Oth k l → 0 < frz l (pt p)} ∧
    ∀ p ∈ e.source, (e p).1 = toHalf false k • fold i p

/-- the atlas -/
def atl : Set (OpenPartialHomeomorph fpants HypHalf) :=
  {e | (∃ b k, k ≠ 1 ∧ IsSheetChart b k e) ∨ ∃ i k, k ≠ i ∧ k ≠ 1 ∧ IsFoldChart i k e}

theorem continuous_s : Continuous fun p : fpants => p.1.2.2 := by fun_prop

theorem germ_pos {e : OpenPartialHomeomorph fpants HypHalf} (he : e ∈ atl) {p : fpants} (hp : p ∈ e.source) (h : 0 < p.1.2.2) :
    ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • pt q := by
  have hs := continuous_s.continuousAt.eventually (lt_mem_nhds h)
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, -, h1, h2⟩ | ⟨i, k, -, -, h1, h2⟩
  · cases b
    · exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩
    · rw [h1] at hp
      have := hp.1
      simp only [sgn, if_true] at this; linarith
  · refine ⟨toHalf false k, ?_⟩
    filter_upwards [hso, hs] with q hq hq'
    rw [h2 q hq, fold, if_pos (le_of_lt hq')]

theorem germ_neg {e : OpenPartialHomeomorph fpants HypHalf} (he : e ∈ atl) {p : fpants} (hp : p ∈ e.source) (h : p.1.2.2 < 0) :
    ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • mir (pt q) := by
  have hs := continuous_s.continuousAt.eventually (gt_mem_nhds h)
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, -, h1, h2⟩ | ⟨i, k, -, -, h1, h2⟩
  · cases b
    · rw [h1] at hp
      have := hp.1
      simp only [sgn, Bool.false_eq_true, if_false] at this; linarith
    · exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩
  · refine ⟨toHalf false k * turn i, ?_⟩
    filter_upwards [hso, hs] with q hq hq'
    rw [h2 q hq, fold, if_neg (not_le.2 hq'), PantsSurface.refl, mul_smul]

theorem germ_zero {e : OpenPartialHomeomorph fpants HypHalf} (he : e ∈ atl) {p : fpants} (hp : p ∈ e.source) (h : p.1.2.2 = 0)
    {i : Fin 3} (hi : glz i (pt p) = 0) : ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • fold i q := by
  have hso := e.open_source.mem_nhds hp
  rcases he with ⟨b, k, -, h1, h2⟩ | ⟨j, k, -, -, h1, h2⟩
  · rw [h1] at hp
    have := hp.1
    rw [h] at this; simp at this
  · have hij : i = j := by
      by_contra hne
      rw [h1] at hp
      have := hp.1 i hne; linarith
    subst hij
    exact ⟨_, by filter_upwards [hso] with q hq; exact h2 q hq⟩

/-- The radius of the balls in the charts. -/
theorem exists_radius : ∃ ε : ℝ, 0 < ε ∧ Real.sinh ε = 1 / 24 :=
  ⟨Real.arsinh (1 / 24), Real.arsinh_pos_iff.2 (by norm_num), Real.sinh_arsinh _⟩

/-- **Around each point there is a chart with a ball of one radius `ε` in its image**, also far in the funnel. If a glued side is near, it is
the chart that unfolds the surface along this side; else the chart of the sheet. -/
theorem exists_uniformChart {ε : ℝ} (h0 : 0 < ε) (hε : Real.sinh ε = 1 / 24) (p : fpants) :
    ∃ k : Fin 3, k ≠ 1 ∧ (∀ l, Oth k l → (pt p).im / 2 ≤ frz l (pt p)) ∧ ∃ e ∈ atl, p ∈ e.source ∧ Metric.ball (e p) ε ⊆ e.target ∧
      ((e p).1.re = 0 ↔ frz k (pt p) = 0) := by
  have him := (pt p).im_pos
  have hg0 : ∀ i, 0 ≤ glz i (pt p) := fun i => by rw [glz_pt]; exact p.2.1 i
  have hself : dist (pt p) (pt p) < ε := by rwa [dist_self]
  by_cases h : ∃ i, glz i (pt p) < (pt p).im / 2
  · obtain ⟨i, hi⟩ := h
    obtain ⟨k, hki, hk1, hk⟩ := exists_free' hi
    obtain ⟨e, het, he, he'⟩ := exists_foldChart i k hki hk1
    have hpe : p ∈ e.source := by
      rw [he]
      exact ⟨fun j hj => glz_pos hε hself (glz_far hj.symm hi), fun l hl => frz_pos hε hself hl.1 (hk l hl.1 hl.2)⟩
    have hre : (e p).1.re = 0 ↔ frz k (pt p) = 0 := by
      obtain ⟨c, hc, h1⟩ := toHalf_spec false k (fold i p)
      rw [he' p hpe, h1, mul_eq_zero, or_iff_right hc.ne']
      change frz k (fold i p) = 0 ↔ _
      unfold fold
      split_ifs with hs
      · exact Iff.rfl
      · obtain ⟨c', hc', h2⟩ := frz_refl hki (pt p)
        rw [h2, mul_eq_zero, or_iff_right hc'.ne']
    refine ⟨k, hk1, fun l hl => hk l hl.1 hl.2, e, Or.inr ⟨i, k, hki, hk1, he, he'⟩, hpe, fun w hw => ?_, hre⟩
    -- the points near `pt p` are in the domain of the inverse
    have near : ∀ z : ℍ, dist (pt p) z < ε → z ∈ foldQ i k ∧ (glz i z ≤ 0 → refl i z ∈ foldQ i k) := fun z hz => by
      have hz1 : z ∈ foldQ i k := ⟨fun j hj => glz_pos hε hz (glz_far hj.symm hi), fun l hl => frz_pos hε hz hl.1 (hk l hl.1 hl.2)⟩
      refine ⟨hz1, fun hz0 => ?_⟩
      have h2 : glz i (refl i (pt p)) ≤ 0 := by
        by_contra hc
        push Not at hc
        linarith [glz_refl_pos.1 hc, hg0 i]
      have h3 := (glz_le hε (by rw [dist_refl]; exact hz : dist (refl i (pt p)) (refl i z) < ε) i).1 h2
      have h4 := (refl i z).im_pos
      have h5 : glz i (refl i z) < (refl i z).im / 2 := by linarith
      refine ⟨fun j hj => by linarith [glz_far hj.symm h5], fun l hl => ?_⟩
      by_cases hli : l = i
      · subst hli
        linarith [opp_far hl.1 h5]
      · obtain ⟨c, hc, h6⟩ := frz_refl hli z
        rw [h6]; exact mul_pos hc (hz1.2 l hl)
    rw [het]
    set z := (toHalf false k)⁻¹ • w.1 with hzdef
    have hd : dist (fold i p) z < ε := by
      have h1 : dist w.1 (e p).1 < ε := hw
      rw [he' p hpe] at h1
      rwa [← dist_psl_smul (toHalf false k), hzdef, smul_inv_smul, dist_comm]
    change (0 ≤ glz i z → z ∈ foldQ i k) ∧ (glz i z ≤ 0 → refl i z ∈ foldQ i k)
    by_cases hs : 0 ≤ p.1.2.2
    · rw [fold, if_pos hs] at hd
      exact ⟨fun _ => (near z hd).1, (near z hd).2⟩
    · rw [fold, if_neg hs] at hd
      have h1 : dist (pt p) (refl i z) < ε := by rwa [← dist_refl i, refl_refl]
      refine ⟨fun h2 => ?_, fun _ => (near _ h1).1⟩
      have h3 := (near _ h1).2 (by
        by_contra hc
        push Not at hc
        linarith [glz_refl_pos.1 hc])
      rwa [refl_refl] at h3
  · push Not at h
    obtain ⟨k, hk1, hk⟩ := exists_free (pt p)
    have hne : p.1.2.2 ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := exists_gl_eq_zero h0
      linarith [h i]
    obtain ⟨b, hb⟩ : ∃ b, 0 < sgn b * p.1.2.2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact ⟨true, by simp only [sgn, if_true]; linarith⟩
      · exact ⟨false, by simp only [sgn, Bool.false_eq_true, if_false]; linarith⟩
    obtain ⟨e, het, he, he'⟩ := exists_sheetChart b hk1
    have hpe : p ∈ e.source := by
      rw [he]
      exact ⟨hb, fun l hl => frz_pos hε hself hl.1 (hk l hl.1 hl.2)⟩
    refine ⟨k, hk1, fun l hl => hk l hl.1 hl.2, e, Or.inl ⟨b, k, hk1, he, he'⟩, hpe, fun w hw => ?_, ?_⟩
    · rw [het]
      have hd : dist (pt p) (mirB b ((toHalf b k)⁻¹ • w.1)) < ε := by
        have h1 : dist w.1 (e p).1 < ε := hw
        rw [he' p hpe] at h1
        rwa [← dist_mirB b, mirB_mirB, ← dist_psl_smul (toHalf b k), smul_inv_smul, dist_comm]
      exact ⟨fun i _ => glz_pos hε hd (h i), fun l hl => frz_pos hε hd hl.1 (hk l hl.1 hl.2)⟩
    · obtain ⟨c, hc, h1⟩ := toHalf_spec b k (sheet b p)
      rw [he' p hpe, h1, mul_eq_zero, or_iff_right hc.ne', sheet, mirB_mirB]

/-- **A pair of pants with a funnel in the place of a boundary component**, with a hyperbolic metric with geodesic boundary. -/
def fpantsStructure : GeodesicBoundaryStructure fpants where
  atlas := atl
  cover p := by
    obtain ⟨ε, h0, hε⟩ := exists_radius
    obtain ⟨-, -, -, e, he, hp, -⟩ := exists_uniformChart h0 hε p
    exact ⟨e, he, hp⟩
  compat e he e' he' p hp hp' := by
    have key : ∀ f : fpants → ℍ, (∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e q).1 = g • f q) →
        (∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e' q).1 = g • f q) → ∃ g : PSL(2, ℝ), ∀ᶠ q in 𝓝 p, (e' q).1 = g • (e q).1 := by
      rintro f ⟨g, hg⟩ ⟨g', hg'⟩
      exact ⟨g' * g⁻¹, by filter_upwards [hg, hg'] with q h1 h2; rw [h1, h2, mul_smul, inv_smul_smul]⟩
    rcases lt_trichotomy p.1.2.2 0 with h | h | h
    · exact key _ (germ_neg he hp h) (germ_neg he' hp' h)
    · obtain ⟨i, hi⟩ := exists_gl_eq_zero h
      exact key _ (germ_zero he hp h hi) (germ_zero he' hp' h hi)
    · exact key _ (germ_pos he hp h) (germ_pos he' hp' h)

/-- **The metric is complete and has no cusp.** -/
theorem complete_no_cusp : fpantsStructure.IsComplete ∧ ¬ fpantsStructure.HasCusp := by
  obtain ⟨ε, h0, hε⟩ := exists_radius
  refine isComplete_and_no_cusp h0 fun p => ?_
  obtain ⟨-, -, -, e, he, hp, hb, -⟩ := exists_uniformChart h0 hε p
  exact ⟨e, he, hp, hb⟩

/-- The boundary is over the free sides `0` and `2`. -/
theorem mem_bdry_iff_free {p : fpants} : p ∈ fpantsStructure.bdry ↔ frz 0 (pt p) = 0 ∨ frz 2 (pt p) = 0 := by
  obtain ⟨ε, h0, hε⟩ := exists_radius
  obtain ⟨k, hk1, hk, e, he, hp, -, hre⟩ := exists_uniformChart h0 hε p
  have him := (pt p).im_pos
  rw [GeodesicBoundaryStructure.mem_bdry_iff (A := fpantsStructure) he hp, hre]
  fin_cases k
  · have := hk 2 ⟨by decide, by decide⟩
    exact ⟨Or.inl, fun h => h.resolve_right (by linarith)⟩
  · exact absurd rfl hk1
  · have := hk 0 ⟨by decide, by decide⟩
    exact ⟨Or.inr, fun h => h.resolve_left (by linarith)⟩

theorem bdry_bound {p : fpants} (hp : p ∈ fpantsStructure.bdry) :
    p.1.2.1 = 1 / 9 ∧ frz 2 (pt p) = 0 ∨ 11 / 29 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 9 ∧ frz 0 (pt p) = 0 := by
  have a0 := p.2.1 0; have a1 := p.2.1 1; have a2 := p.2.1 2
  simp only [gl] at a0 a1 a2
  rcases mem_bdry_iff_free.1 hp with h | h
  · refine Or.inr ⟨?_, ?_, h⟩ <;> rw [frz_pt] at h <;> simp only [fr] at h <;> linarith
  · refine Or.inl ⟨?_, h⟩
    rw [frz_pt] at h; simp only [fr] at h; linarith

/-- **The boundary components are compact**: the boundary is in the part `|z|² ≤ 9`, which is the pair of pants `GX.PantsSurface.pants`. -/
theorem isCompact_component {C : Set fpants} (hC : fpantsStructure.IsBoundaryComponent C) : IsCompact C := by
  let j : pants → fpants := fun p => ⟨p.1, p.2.1, ⟨sq_lt p.2.1 p.2.2.1, fun k _ => p.2.2.1 k⟩, p.2.2.2⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  refine (isCompact_range hj).of_isClosed_subset hC.isClosed fun p hp => ?_
  have hw : p.1.2.1 ≤ 9 := by
    rcases bdry_bound (hC.subset hp) with h | h
    · rw [h.1]; norm_num
    · exact h.2.1
  refine ⟨⟨p.1, p.2.1, fun k => ?_, p.2.2.2⟩, rfl⟩
  by_cases hk : k = 1
  · subst hk; simp only [fr]; linarith
  · exact p.2.2.1.2 k hk

/-- a point over the free side `2` -/
def pt₂ : fpants := ⟨(0, 1 / 9, 0), fun i => by fin_cases i <;> norm_num [gl], ⟨by norm_num, fun i hi => by
  fin_cases i
  · norm_num [fr]
  · exact absurd rfl hi
  · norm_num [fr]⟩, by norm_num [prd, gl]⟩

/-- a point over the free side `0` -/
def pt₀ : fpants := ⟨(16 / 29, 11 / 29, 0), fun i => by fin_cases i <;> norm_num [gl], ⟨by norm_num, fun i hi => by
  fin_cases i
  · norm_num [fr]
  · exact absurd rfl hi
  · norm_num [fr]⟩, by norm_num [prd, gl]⟩

theorem pt₂_mem : pt₂ ∈ fpantsStructure.bdry := mem_bdry_iff_free.2 (Or.inr (by rw [frz_pt]; norm_num [fr, pt₂]))
theorem pt₀_mem : pt₀ ∈ fpantsStructure.bdry := mem_bdry_iff_free.2 (Or.inl (by rw [frz_pt]; norm_num [fr, pt₀]))

/-- There are two boundary components. -/
theorem component_ne : connectedComponentIn fpantsStructure.bdry pt₂ ≠ connectedComponentIn fpantsStructure.bdry pt₀ := fun h => by
  have hw : Continuous fun p : fpants => p.1.2.1 := by fun_prop
  have h1 : connectedComponentIn fpantsStructure.bdry pt₂ ⊆ {p : fpants | p.1.2.1 < 1 / 5} := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (isOpen_lt hw continuous_const) (isOpen_lt continuous_const hw)
      (v := {p : fpants | 1 / 5 < p.1.2.1}) (disjoint_left.2 fun p a b => lt_asymm (mem_setOf_eq ▸ a) b) (fun p hp => ?_)
      ⟨pt₂, mem_connectedComponentIn pt₂_mem, by norm_num [pt₂]⟩
    rcases bdry_bound (connectedComponentIn_subset _ _ hp) with h | h
    · left; rw [mem_setOf_eq, h.1]; norm_num
    · right; rw [mem_setOf_eq]; linarith [h.1]
  have h2 := h1 (h ▸ mem_connectedComponentIn pt₀_mem)
  norm_num [pt₀] at h2

/-- **The surface is not compact.** -/
theorem noncompactSpace : ¬ CompactSpace fpants := fun _ => by
  have hw : Continuous fun p : fpants => p.1.2.1 := by fun_prop
  obtain ⟨M, hM⟩ := (isCompact_range hw).bddAbove
  have h0 : (1 : ℝ) ≤ max M 0 + 1 := by linarith [le_max_right M 0]
  have := hM ⟨⟨(0, max M 0 + 1, 0), fun i => by fin_cases i <;> simp only [gl] <;> linarith, ⟨by norm_num; linarith, fun i hi => by
    fin_cases i
    · simp only [fr]; linarith
    · exact absurd rfl hi
    · simp only [fr]; linarith⟩, by norm_num [prd, gl]⟩, rfl⟩
  simp only at this
  linarith [le_max_left M 0]

/-- **An instance of the data on a surface that is not compact**, with `μ_l = μ_r`: a pair of pants with two boundary circles and a funnel. -/
def fpantsPair : CompleteSurfacePair fpants where
  left := fpantsStructure
  right := fpantsStructure
  sameOrientation := fpantsStructure.sameOrientation_refl
  bdry_nonempty := ⟨pt₂, pt₂_mem⟩
  length_eq _ _ := rfl
  complete_left := complete_no_cusp.1
  complete_right := complete_no_cusp.1
  no_cusp_left := complete_no_cusp.2
  no_cusp_right := complete_no_cusp.2
  isCompact_component _ := isCompact_component
  noncyclic s₀ := by
    haveI := fpantsStructure.locPathConnectedSpace
    haveI : PathConnectedSpace fpants := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have h2 : fpantsStructure.IsBoundaryComponent (connectedComponentIn fpantsStructure.bdry pt₂) := ⟨_, pt₂_mem, rfl⟩
    have h0 : fpantsStructure.IsBoundaryComponent (connectedComponentIn fpantsStructure.bdry pt₀) := ⟨_, pt₀_mem, rfl⟩
    obtain ⟨c, hc⟩ := h2.exists_isBoundaryLoop_of_isCompact (isCompact_component h2) s₀
    obtain ⟨c', hc'⟩ := h0.exists_isBoundaryLoop_of_isCompact (isCompact_component h0) s₀
    exact complete_no_cusp.1.noncyclic_of_two h2 h0 component_ne hc hc'

/-- **The theorem on a surface that is not compact**, with no hypothesis left: `M̂` exists for the pair of pants with a funnel, and there are two
different boundary components at least, each with its two BTZ-type lines. -/
theorem exists_spacetime_fpants (s₀ : fpants) : ¬ CompactSpace fpants ∧
    ∃ D : HolonomyPair (FundamentalGroup fpants s₀) fpantsPair.left.BoundaryComponent,
      fpantsStructure.IsHolonomy s₀ D.hl ∧ fpantsStructure.IsHolonomy s₀ D.hr ∧ (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧
      Nontrivial fpantsPair.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime := by
  obtain ⟨D, h1, h2, h3, -, h5⟩ := fpantsPair.exists_holonomy_spacetime s₀
  exact ⟨noncompactSpace, D, h1, h2, h3, ⟨⟨_, pt₂, pt₂_mem, rfl⟩, ⟨_, pt₀, pt₀_mem, rfl⟩, fun h => component_ne (congrArg Subtype.val h)⟩, h5⟩

end FunnelPants

end GX
