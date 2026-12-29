import GX.BTZ.RichardsSplit
import GX.BTZ.IsomE0
import GX.BTZ.CommonReg
import GX.BTZ.Uniformization

/-!
# btz § 5.3: the BTZ lines are countably many, and the maximal BTZ-extension without cited input

Target `T-btz-countable-lines` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`.
This file marks none of the three rows: `𝔼₀` only (T-btz-scope), `M` connected is added, and the reading
of « maximal » is that of `GX.BTZ.MaxExtension` (OQ-150 (a), (b)). The input cited at l.1542,
`GX.BTZLine.CountableLinesInput`, equivalent to `GX.BTZMax.RichardsInput`, is proved here: no
hypothesis of these statements stands for a cited theorem any more.

* `btzthm:BTZ_ext` — `BTZ_1.tex:1528` (proof l.1533–1556) —
  `GX.BTZMax.btz_ext_of_globallyHyperbolic`, the conclusion of `GX.BTZMax.btz_ext` for every
  connected, Hausdorff, globally hyperbolic `𝔼₀`-manifold; with `GX.BTZLine.countable_lines`,
  `GX.BTZLine.countable_lines_of_isBTZEmbedding` (countably many lines),
  `GX.BTZLine.secondCountable_of_isBTZEmbedding` (« and then `M̄` is second countable »),
  `GX.BTZLine.countableLinesInput`, `GX.BTZLine.richardsInput` (the inputs, as theorems),
  `GX.BTZMax.chainsInherit_of_connected` (the union of a coherent chain).
* `btzthm:maximal_btz_extension` — `BTZ_1.tex:1269` — the same
  `GX.BTZMax.btz_ext_of_globallyHyperbolic` (an equivalence is an isomorphism over `M`).
* `btzthm:globally_hyperbolic_manifolds_exists` — `BTZ_1.tex:331` — the same
  `GX.BTZMax.btz_ext_of_globallyHyperbolic` (the same statement, in the introduction).

> Let $\Sigma$ be a Cauchy surface of $M$. Each BTZ line of $\overline M\setminus M$ is associated
> to a puncture of $\Sigma$ ie an end which admits a disc neighborhood. By Richards Theorem
> \cite{MR143186}, a surface can only have countably many such ends. Therefore,
> $\sing_0(\overline M)$ has at most countably many connected components. (l.1542)
>
> There thus exists a countable family $(M_i)_{i\in I}$ of BTZ-extensions of $M$ whose inductive
> limit is equal to $\overline M$ and then $\overline M$ is second countable. (l.1547)

## The argument

No Cauchy surface, no end and no surface. Let `C` be Hausdorff with `Reg C` second countable. For
`q ∈ ℚ` and `ρ = 1/(n+1)`, take the points `x` whose paper chart has `B = {|τ − q| < ρ, |z| < ρ}`
in its target; every line has such a point with `(q, 0)` sent into it. The inverse chart `φ_x`
sends the compact annulus `K = {|τ − q| ≤ ρ/2, ρ/4 ≤ |z| ≤ ρ/2}` into `Reg C`: a point of the space
`C(K, Reg C)`, which is second countable. If `φ_y(K) ⊆ φ_x(B)`, then `φ_x⁻¹ φ_y` is an injective
element of `G` on the open annulus, a region invariant by the turns, and
`GX.e0_localUnique_core_of_region` with `GX.BTZLine.exists_paperIsom_of_mem` makes it
`e : (τ, z) ↦ (τ + a, e^{iθ} z)` on an open set. The set `B ∩ e⁻¹(B)` is convex, invariant by
the turns, and contains a point of `K`, so it contains an axis point; on it `φ_y = φ_x ∘ e` by rigidity, `C` being Hausdorff.
So `x` and `y` give one line (`GX.BTZLine.exists_axis_eq`). The points of `C(K, Reg C)` so obtained,
one for each line, are separated by the open sets `{f | f(K) ⊆ φ_x(B)}`: they are countably many.

## Hypothesis checklist (`btz_ext_of_globallyHyperbolic`)

| paper hypothesis | here |
|---|---|
| `𝔼_{≥0}`-manifolds | ⚠ `𝔼₀` only (T-btz-scope) |
| `M` globally hyperbolic | ✓ carried |
| `M` Hausdorff (l.261) | ✓ carried |
| `M` second countable (l.261) | ✓ weakened: not asked, a theorem for connected `M` (`GX.BTZLine.secondCountable_of_connectedSpace_e0`) |
| (none) | ⚠ strengthened: `M` connected, as in `GX.BTZMax.btz_ext` |
| Richards' theorem MR143186, the association of a line with a puncture (l.1542) | ✓ not used; the conclusion drawn from them is `GX.BTZLine.countableLinesInput`, a theorem |
| « maximal among such extensions » | ✓ `AbstractDev.IsMaximal`, strengthened: inextensible and universal |
| « unique up to equivalence » | ✓ every maximal one is equivalent to it |

`countable_lines_of_isBTZEmbedding`: `C` Hausdorff, `M` second countable, `ι : M → C` a
BTZ-embedding. Not asked: `C` or `M` connected, globally hyperbolic opens in `C`, `C` second
countable, `M` Hausdorff.

## SCOPE (disclosed)

* (a) `𝔼₀` only. By hand, the argument is the same for the BTZ lines of an `𝔼_{≥0}`-manifold, the
  annulus being chosen in the regular part; this count is not formalized. The theorem itself is, in
  lean-causal, for every `𝔼_{≥0}`-manifold, connected or not, with no cited input:
  `Causal.SingularComponents.exists_btzMax`, where second countability comes from the causal order
  (`Causal.Causality.secondCountable_of_dense`). This package pins an older lean-causal, without them.
* (b) `M` connected is used by `GX.BTZMax.btz_ext` (causality of the union, and uniqueness through
  `GX.Ppcm.btz_ppcm`), not by the count of the lines, except in `countableLinesInput`, where `C` is
  connected and `M` is any: there `Reg C` is second countable by the theorem on connected flat
  spacetimes `E0LM.e0RegM_secondCountable`. When `M` is second countable that theorem is not needed.
* (c) `C` Hausdorff cannot be dropped, by hand: glue uncountably many copies of `𝔼₀` along the
  complement of the axis. The regular part is one copy of `Reg 𝔼₀`, and there are uncountably many
  lines, all with the same annuli. Not formalized.
* (d) What the paper says of the punctures of a Cauchy surface is neither proved nor refuted.
* (e) `GX.BTZMax.exists_maximal_with_line` is an instance of all the hypotheses, in which the
  maximal extension adds a BTZ line.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned
in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open E0CBG E0Spear

namespace BTZLine

/-! ### §1 Counting -/

/-- **A family separated by open sets of a second countable space is countable.** -/
theorem countable_of_separated {I Z : Type*} [TopologicalSpace Z] [SecondCountableTopology Z]
    (f : I → Z) (V : I → Set Z) (hV : ∀ i, IsOpen (V i)) (hf : ∀ i, f i ∈ V i)
    (h : ∀ i j, f j ∈ V i → j = i) : Countable I := by
  have hinj : Injective f := fun i j hij => h j i (hij ▸ hf j)
  have : DiscreteTopology (range f) := by
    rw [discreteTopology_subtype_iff']
    rintro _ ⟨i, rfl⟩
    refine ⟨V i, hV i, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, j, rfl⟩
      rw [h i j hz]; rfl
    · rintro rfl
      exact ⟨hf i, i, rfl⟩
  have hc : Countable (range f) :=
    (separableSpace_iff_countable (α := range f)).1 inferInstance
  exact (Equiv.ofInjective f hinj).countable_iff.2 hc

/-- **Tubes separate**: maps `φ i` of a compact space `K` into a second countable `M`, and open
sets `O i ⊇ φ i (K)` such that `φ j (K) ⊆ O i` forces `j = i`, are countably many. -/
theorem countable_of_tubes {I K M : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K] [TopologicalSpace M] [SecondCountableTopology M]
    (φ : I → C(K, M)) (O : I → Set M) (hO : ∀ i, IsOpen (O i)) (hφ : ∀ i k, φ i k ∈ O i)
    (h : ∀ i j, (∀ k, φ j k ∈ O i) → j = i) : Countable I :=
  countable_of_separated φ (fun i => {f | MapsTo f univ (O i)})
    (fun i => ContinuousMap.isOpen_setOf_mapsTo isCompact_univ (hO i)) (fun i k _ => hφ i k)
    fun i j hj => h i j fun k => hj (mem_univ k)

/-! ### §2 The compact annulus determines the line -/

/-- **An element of `G` defined on all of `𝔼₀` is a translation-rotation of `𝔼₀`** in the paper's
coordinates: `(τ, z) ↦ (τ + a, e^{iθ} z)`. -/
theorem exists_paperIsom_of_mem {e : OpenPartialHomeomorph E0Y E0Y} (he : e ∈ e0Groupoid)
    (hs : range (Sum.inr : BTZE0 → E0Y) ⊆ e.source) :
    ∃ a θ : ℝ, ∀ w : E0, e (E0.paperInY w) = E0.paperInY (BTZIsom.paperIsom a θ w) := by
  obtain ⟨δ, hδ, a, R, h⟩ := E0AbsMax.e0Loop_localForm he (τ₀ := 0) (hs ⟨_, rfl⟩)
  obtain ⟨ω, hω⟩ := linear_isometry_complex R
  have hR : R = rotation ω := by
    refine hω.resolve_right fun h' =>
      BTZIsom.not_conj_localForm (τ₀ := 0) (a := a) he hδ ω fun u hu => ?_
    obtain ⟨h1, h2⟩ := h u hu
    refine ⟨h1, ?_⟩
    rw [h2, h']
    rfl
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective ω
  have hloc : ∀ w : E0, e0Lift (BTZIsom.isomE0 a θ) (E0.paperInY w) =
      E0.paperInY (BTZIsom.paperIsom a θ w) := fun w => by
    rw [E0.paperInY_apply, e0Lift_apply, E0.paperInY_apply]
    congr 1
    simp [BTZIsom.isomE0]
  refine ⟨a, θ, fun w => ?_⟩
  rw [← hloc]
  have hB : IsOpen (Metric.ball ((0, 0) : E0) δ) := Metric.isOpen_ball
  refine e0_rigid e he _ (BTZIsom.e0Lift_isomE0_mem a θ) (range Sum.inr) isOpen_range_inr
    (isPreconnected_range continuous_inr) hs (by rw [e0Lift_source])
    (E0.paperInY '' Metric.ball ((0, 0) : E0) δ) ?_ (isOpen_paperInY_image hB)
    ⟨_, _, Metric.mem_ball_self hδ, rfl⟩ ?_ ⟨_, rfl⟩
  · rintro _ ⟨u, -, rfl⟩; exact ⟨_, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [(h u hu).2, hloc, hR, BTZIsom.paperIsom_apply, rotation_apply, Circle.coe_exp]

variable {C : Type} [TopologicalSpace C] [ChartedSpace E0Y C]

theorem paperChart_symm_apply (x : C) (w : E0) :
    (paperChart x).symm w = (chartAt E0Y x).symm (E0.paperInY w) := rfl

theorem mem_paperChart_target {x : C} {w : E0} :
    w ∈ (paperChart x).target ↔ E0.paperInY w ∈ (chartAt E0Y x).target := by
  rw [paperChart, OpenPartialHomeomorph.trans_target]
  constructor
  · exact fun h => h.2
  · refine fun h => ⟨?_, h⟩
    simp [E0.paperOfY]

variable [HasGroupoid C e0Groupoid]

theorem paperChart_symm_mem_S0_iff {x : C} {w : E0} (hw : w ∈ (paperChart x).target) :
    (paperChart x).symm w ∈ S0 C ↔ w.2 = 0 := by
  rw [← paperChart_mem_axis_iff x ((paperChart x).map_target hw), (paperChart x).right_inv hw]
  rfl

/-- The annulus `{|τ − q| ≤ ρ/2, ρ/4 ≤ |z| ≤ ρ/2}` of `𝔼₀`. -/
def annulus (q ρ : ℝ) : Set E0 :=
  {w | dist w.1 q ≤ ρ / 2 ∧ ρ / 4 ≤ ‖w.2‖ ∧ ‖w.2‖ ≤ ρ / 2}

theorem isCompact_annulus (q ρ : ℝ) : IsCompact (annulus q ρ) := by
  have h : IsClosed (annulus q ρ) :=
    (isClosed_le (continuous_fst.dist continuous_const) continuous_const).inter
      ((isClosed_le continuous_const continuous_snd.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))
  refine (isCompact_closedBall ((q, 0) : E0) (ρ / 2)).of_isClosed_subset h fun w hw => ?_
  rw [Metric.mem_closedBall, Prod.dist_eq]
  exact max_le hw.1 (by rw [dist_zero_right]; exact hw.2.2)

theorem annulus_subset_ball {q ρ : ℝ} (hρ : 0 < ρ) :
    annulus q ρ ⊆ Metric.ball ((q, 0) : E0) ρ := fun w hw => by
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (hw.1.trans_lt (by linarith)) ?_
  rw [dist_zero_right]
  exact hw.2.2.trans_lt (by linarith)

theorem mem_ball_iff {q ρ : ℝ} {w : E0} :
    w ∈ Metric.ball ((q, 0) : E0) ρ ↔ |w.1 - q| < ρ ∧ ‖w.2‖ < ρ := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq]

/-- **The key**: if the tube of `x'` sends the annulus into the tube of `x`, some axis point of the
first tube is an axis point of the second. -/
theorem exists_axis_eq [T2Space C] {x x' : C} {q ρ : ℝ} (hρ : 0 < ρ)
    (hx : Metric.ball ((q, 0) : E0) ρ ⊆ (paperChart x).target)
    (hx' : Metric.ball ((q, 0) : E0) ρ ⊆ (paperChart x').target)
    (h : ∀ w ∈ annulus q ρ,
      (paperChart x').symm w ∈ (paperChart x).symm '' Metric.ball ((q, 0) : E0) ρ) :
    ∃ τ τ' : ℝ, |τ - q| < ρ ∧ |τ' - q| < ρ ∧
      (paperChart x').symm (τ', 0) = (paperChart x).symm (τ, 0) := by
  have hb : ∀ w ∈ Metric.ball ((q, 0) : E0) ρ, E0.paperInY w ∈ (chartAt E0Y x).target :=
    fun w hw => mem_paperChart_target.1 (hx hw)
  have hb' : ∀ w ∈ Metric.ball ((q, 0) : E0) ρ, E0.paperInY w ∈ (chartAt E0Y x').target :=
    fun w hw => mem_paperChart_target.1 (hx' hw)
  -- the transition `t`, an element of `G`
  set t := (chartAt E0Y x').symm.trans (chartAt E0Y x) with ht
  have htG : t ∈ e0Groupoid :=
    HasGroupoid.compatible (chart_mem_atlas E0Y x') (chart_mem_atlas E0Y x)
  have htan : ∀ w ∈ annulus q ρ, E0.paperInY w ∈ t.source ∧
      ∃ u ∈ Metric.ball ((q, 0) : E0) ρ, t (E0.paperInY w) = E0.paperInY u ∧
        (chartAt E0Y x').symm (E0.paperInY w) = (chartAt E0Y x).symm (E0.paperInY u) := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := h w hw
    rw [paperChart_symm_apply, paperChart_symm_apply] at hwu
    have hsrc : (chartAt E0Y x').symm (E0.paperInY w) ∈ (chartAt E0Y x).source := by
      rw [← hwu]; exact (chartAt E0Y x).map_target (hb u hu)
    refine ⟨?_, u, hu, ?_, hwu.symm⟩
    · rw [ht, OpenPartialHomeomorph.trans_source]
      exact ⟨hb' w (annulus_subset_ball hρ hw), hsrc⟩
    · rw [ht, OpenPartialHomeomorph.trans_apply, ← hwu, (chartAt E0Y x).right_inv (hb u hu)]
  -- the open annulus, and its log-polar box
  set A : Set E0 := {w | dist w.1 q < ρ / 2 ∧ ρ / 4 < ‖w.2‖ ∧ ‖w.2‖ < ρ / 2} with hA
  have hAo : IsOpen A :=
    (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const))
  have hAan : A ⊆ annulus q ρ := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
  set S : Set E0Y := E0.paperInY '' A with hS
  have hSo : IsOpen S := isOpen_paperInY_image hAo
  have hSt : S ⊆ t.source := by
    rintro _ ⟨w, hw, rfl⟩; exact (htan w (hAan hw)).1
  have hSr : S ⊆ e0Reg := by
    rintro _ ⟨w, hw, rfl⟩
    refine E0.paperInY_mem_e0Reg_iff.2 fun h0 => ?_
    have h0' : w.2 = 0 := h0
    have := hw.2.1
    rw [h0', norm_zero] at this
    linarith
  set l₀ := Real.log (ρ / 4)
  set l₁ := Real.log (ρ / 2)
  have hl : l₀ < l₁ := Real.log_lt_log (by positivity) (by linarith)
  set B : Set (ℂ × ℝ) := {w | (l₀ < w.1.re ∧ w.1.re < l₁) ∧ dist w.2 (2 * q) < ρ} with hB
  have hBo : IsOpen B :=
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const)).inter
      (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)
  have hBc : Convex ℝ B := by
    have h1 : Convex ℝ {w : ℂ × ℝ | w.1.re ∈ Ioo l₀ l₁} :=
      (convex_Ioo l₀ l₁).linear_preimage (Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ))
    have h2 : Convex ℝ {w : ℂ × ℝ | dist w.2 (2 * q) < ρ} :=
      (convex_ball (2 * q) ρ).linear_preimage (LinearMap.snd ℝ ℂ ℝ)
    exact h1.inter h2
  have hBne : B.Nonempty :=
    ⟨(((l₀ + l₁) / 2 : ℝ), 2 * q), ⟨by simp; constructor <;> linarith, by simpa using hρ⟩⟩
  have hBs : ∀ w ∈ B, ∀ s : ℝ, w + ((s : ℂ) * Complex.I, 0) ∈ B := by
    rintro w ⟨h1, h2⟩ s
    refine ⟨?_, ?_⟩
    · simpa using h1
    · simpa using h2
  have hBS : ∀ w ∈ B, (Sum.inr (orbitMk (GammaA (2 * Real.pi)) (e0BoxSec w)) : E0Y) ∈ S := by
    rintro w ⟨⟨h1, h2⟩, h3⟩
    refine ⟨E0.toPaper (orbitMk (GammaA (2 * Real.pi)) (e0BoxSec w)), ?_, ?_⟩
    · rw [E0AbsMax.e0Loop_toPaper_mk]
      have hn : ‖(starRingEnd ℂ) (DInfty.cplx (2 * Real.pi) (e0BoxSec w).1)‖ =
          Real.exp w.1.re := by
        rw [RCLike.norm_conj, DInfty.norm_cplx, e0BoxSec_r]
      refine ⟨?_, ?_, ?_⟩
      · rw [e0BoxSec_t]
        show dist (w.2 / 2) q < ρ / 2
        rw [Real.dist_eq] at h3 ⊢
        rw [abs_lt] at h3 ⊢
        constructor <;> linarith
      · show ρ / 4 < _
        rw [hn]; exact (Real.log_lt_iff_lt_exp (by positivity)).1 h1
      · show _ < ρ / 2
        rw [hn]; exact (Real.lt_log_iff_exp_lt (by positivity)).1 h2
    · rw [E0.paperInY_apply, Homeomorph.symm_apply_apply]
  have hmaps : MapsTo t S (range Sum.inr) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨-, u, -, hu, -⟩ := htan w (hAan hw)
    exact ⟨_, by rw [hu]; rfl⟩
  obtain ⟨e, he, hes, W, hWo, hWne, hWS, hWe⟩ := e0_localUnique_core_of_region hBo hBc hBne hBs
    hSo hSr hBS (f := t) (fun y hy _ => ⟨t, htG, fun _ _ => rfl, hSt hy⟩)
    (t.injOn.mono hSt) hmaps
  obtain ⟨a, θ, hea⟩ := exists_paperIsom_of_mem he hes
  -- the common tube `N`, convex, on which the two parametrizations agree
  set N : Set E0 := Metric.ball ((q, 0) : E0) ρ ∩ Metric.ball ((q - a, 0) : E0) ρ with hN
  have hNo : IsOpen N := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hNc : Convex ℝ N := (convex_ball _ _).inter (convex_ball _ _)
  have hNiso : ∀ w : E0, BTZIsom.paperIsom a θ w ∈ Metric.ball ((q, 0) : E0) ρ ↔
      w ∈ Metric.ball ((q - a, 0) : E0) ρ := fun w => by
    rw [mem_ball_iff, mem_ball_iff, BTZIsom.paperIsom_apply, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, show w.1 + a - q = w.1 - (q - a) by ring]
  obtain ⟨y₀, hy₀⟩ := hWne
  obtain ⟨w₀, hw₀, rfl⟩ := hWS hy₀
  have hWN : ∀ w, E0.paperInY w ∈ W → w ∈ N ∧
      (chartAt E0Y x').symm (E0.paperInY w) =
        (chartAt E0Y x).symm (e (E0.paperInY w)) := by
    intro w hw
    obtain ⟨w', hw', hww⟩ := hWS hw
    obtain rfl : w' = w := by
      have := congrArg E0.paperOfY hww
      rwa [paperOfY_paperInY, paperOfY_paperInY] at this
    obtain ⟨-, u, hu, htu, hsu⟩ := htan w' (hAan hw')
    have h1 : e (E0.paperInY w') = E0.paperInY u := by rw [← hWe hw, htu]
    have h2 : BTZIsom.paperIsom a θ w' = u := by
      have := congrArg E0.paperOfY ((hea w').symm.trans h1)
      rwa [paperOfY_paperInY, paperOfY_paperInY] at this
    refine ⟨⟨annulus_subset_ball hρ (hAan hw'), (hNiso w').1 (h2 ▸ hu)⟩, ?_⟩
    rw [hsu, h1]
  have hNN : IsOpen (E0.paperInY '' N) := isOpen_paperInY_image hNo
  have heT : MapsTo e (E0.paperInY '' N) (chartAt E0Y x).target := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hea]
    exact hb _ ((hNiso w).2 hw.2)
  have hf : IsE0Mor (chartAt E0Y x').symm (E0.paperInY '' N) :=
    Causal.CBG.liftPropOn_mono_of_le (chartAt E0Y x').open_target hNN (isE0Mor_chartAt_symm x')
      (by rintro _ ⟨w, hw, rfl⟩; exact hb' w hw.1)
  have hg : IsE0Mor ((chartAt E0Y x).symm ∘ e) (E0.paperInY '' N) :=
    Causal.CBG.liftPropOn_comp hNN (chartAt E0Y x).open_target (isE0Mor_chartAt_symm x)
      (Causal.CBG.liftPropOn_mono_of_le e.open_source hNN (isE0Mor_of_mem_e0Groupoid he)
        (by rintro _ ⟨w, -, rfl⟩; exact hes ⟨_, rfl⟩)) heT
  have hWsub : W ⊆ E0.paperInY '' N := fun y hy => by
    obtain ⟨w, -, rfl⟩ := hWS hy
    exact ⟨w, (hWN w hy).1, rfl⟩
  have hEq : EqOn (chartAt E0Y x').symm ((chartAt E0Y x).symm ∘ e) (E0.paperInY '' N) := by
    refine Causal.CBG.eqOn_of_liftPropOn e0_rigid hNN
      (hNc.isPreconnected.image _ continuous_paperInY.continuousOn) hf hg hWo hWsub
      ⟨_, hy₀⟩ fun y hy => ?_
    obtain ⟨w, -, rfl⟩ := hWS hy
    exact (hWN w hy).2
  -- the axis point at the height of `w₀`
  obtain ⟨h1, h2⟩ := (hWN w₀ hy₀).1
  rw [mem_ball_iff] at h1 h2
  refine ⟨w₀.1 + a, w₀.1, ?_, h1.1, ?_⟩
  · rw [show w₀.1 + a - q = w₀.1 - (q - a) by ring]; exact h2.1
  · have hmem : ((w₀.1, 0) : E0) ∈ N :=
      ⟨mem_ball_iff.2 ⟨h1.1, by simpa using hρ⟩, mem_ball_iff.2 ⟨h2.1, by simpa using hρ⟩⟩
    have := hEq ⟨_, hmem, rfl⟩
    rw [comp_apply, hea, BTZIsom.paperIsom_apply] at this
    rw [paperChart_symm_apply, paperChart_symm_apply, this]
    simp

/-! ### §3 The BTZ lines are countably many -/

/-- The axis of a tube lies in one BTZ line. -/
theorem tube_axis_mem_line {x : C} {q ρ : ℝ}
    (hx : Metric.ball ((q, 0) : E0) ρ ⊆ (paperChart x).target) {τ τ' : ℝ}
    (hτ : |τ - q| < ρ) (hτ' : |τ' - q| < ρ) :
    connectedComponentIn (S0 C) ((paperChart x).symm (τ, 0)) =
      connectedComponentIn (S0 C) ((paperChart x).symm (τ', 0)) := by
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt hτ
  set L : Set E0 := (fun s : ℝ => ((s, 0) : E0)) '' Metric.ball q ρ
  have hLb : L ⊆ Metric.ball ((q, 0) : E0) ρ := by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_ball_iff.2 ⟨by rwa [Metric.mem_ball, Real.dist_eq] at hs, by simpa using hρ⟩
  have hL : IsPreconnected ((paperChart x).symm '' L) :=
    (((convex_ball q ρ).isPreconnected.image _
      (continuous_id.prodMk continuous_const).continuousOn).image _
      ((paperChart x).continuousOn_symm.mono (hLb.trans hx)))
  have hLS : (paperChart x).symm '' L ⊆ S0 C := by
    rintro _ ⟨w, hw, rfl⟩
    refine (paperChart_symm_mem_S0_iff (hx (hLb hw))).2 ?_
    obtain ⟨s, -, rfl⟩ := hw
    rfl
  have hmem : ∀ s, |s - q| < ρ → (paperChart x).symm (s, 0) ∈ (paperChart x).symm '' L :=
    fun s hs => ⟨_, ⟨s, by rwa [Metric.mem_ball, Real.dist_eq], rfl⟩, rfl⟩
  exact connectedComponentIn_eq (hL.subset_connectedComponentIn (hmem τ hτ) hLS (hmem τ' hτ'))

/-- **The lines of a given size are countably many.** -/
theorem countable_lines_box [T2Space C] [SecondCountableTopology (E0LM.e0RegM C)] {q ρ : ℝ}
    (hρ : 0 < ρ) :
    ((fun x : C => connectedComponentIn (S0 C) ((paperChart x).symm (q, 0))) ''
      {x | Metric.ball ((q, 0) : E0) ρ ⊆ (paperChart x).target}).Countable := by
  set P : Set C := {x | Metric.ball ((q, 0) : E0) ρ ⊆ (paperChart x).target}
  set ℓ : C → Set C := fun x => connectedComponentIn (S0 C) ((paperChart x).symm (q, 0))
  have hrep : ∀ L : ℓ '' P, ∃ x ∈ P, ℓ x = L := fun L => L.2
  choose r hrP hrL using hrep
  haveI : CompactSpace (annulus q ρ) := isCompact_iff_compactSpace.1 (isCompact_annulus q ρ)
  have hreg : ∀ (L : ℓ '' P) (w : annulus q ρ),
      (paperChart (r L)).symm w ∈ E0LM.e0RegM C := fun L w hw => by
    have h0 := (paperChart_symm_mem_S0_iff (hrP L (annulus_subset_ball hρ w.2))).1 hw
    have := w.2.2.1
    rw [h0, norm_zero] at this
    linarith
  let φ : ℓ '' P → C(annulus q ρ, E0LM.e0RegM C) := fun L =>
    ⟨fun w => ⟨_, hreg L w⟩, by
      refine Continuous.subtype_mk ?_ _
      exact ((paperChart (r L)).continuousOn_symm.mono
        ((annulus_subset_ball hρ).trans (hrP L))).restrict⟩
  refine countable_coe_iff.1 (countable_of_tubes φ (fun L => Subtype.val ⁻¹'
    ((paperChart (r L)).symm '' Metric.ball ((q, 0) : E0) ρ)) (fun L => ?_) (fun L w => ?_) ?_)
  · exact ((paperChart (r L)).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (hrP L)).preimage continuous_subtype_val
  · exact ⟨w, annulus_subset_ball hρ w.2, rfl⟩
  · intro L L' h
    obtain ⟨τ, τ', hτ, hτ', heq⟩ := exists_axis_eq hρ (hrP L) (hrP L') fun w hw => h ⟨w, hw⟩
    have hq : |q - q| < ρ := by simpa using hρ
    apply Subtype.ext
    rw [← hrL L, ← hrL L']
    show connectedComponentIn _ _ = connectedComponentIn _ _
    rw [tube_axis_mem_line (hrP L') hq hτ', heq, tube_axis_mem_line (hrP L) hτ hq]

/-- **Countably many BTZ lines** (`BTZ_1.tex:1542`, « `sing₀(M̄)` has at most countably many
connected components »): in a Hausdorff `𝔼₀`-manifold whose regular part is second countable, the
connected components of `sing₀` are countably many. -/
theorem countable_lines [T2Space C] [SecondCountableTopology (E0LM.e0RegM C)] :
    (range fun x : S0 C => connectedComponentIn (S0 C) (x : C)).Countable := by
  have hc : (⋃ p : ℚ × ℕ, (fun x : C => connectedComponentIn (S0 C)
      ((paperChart x).symm ((p.1 : ℝ), 0))) '' {x | Metric.ball (((p.1 : ℝ), 0) : E0)
        (1 / ((p.2 : ℝ) + 1)) ⊆ (paperChart x).target}).Countable :=
    countable_iUnion fun p => countable_lines_box (by positivity)
  refine hc.mono ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨hxs, -⟩ := paperChart_of_mem_S0 hx
  have hpair := paperChart_eq_pair x hxs hx
  set τ := (paperChart x x).1
  have hτt : ((τ, 0) : E0) ∈ (paperChart x).target := by
    rw [hpair]; exact (paperChart x).map_source hxs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (paperChart x).open_target _ hτt
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hδ)
  have hn0 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show τ < τ + 1 / ((n : ℝ) + 1) by linarith)
  have hτq : |τ - q| < 1 / ((n : ℝ) + 1) := by rw [abs_lt]; constructor <;> linarith
  have hsub : Metric.ball (((q : ℝ), 0) : E0) (1 / ((n : ℝ) + 1)) ⊆ (paperChart x).target := by
    refine fun w hw => hball ?_
    rw [mem_ball_iff] at hw ⊢
    refine ⟨?_, by linarith [hw.2]⟩
    have h1 := hw.1
    rw [abs_lt] at h1 hτq ⊢
    constructor <;> linarith
  refine mem_iUnion.2 ⟨(q, n), x, hsub, ?_⟩
  show connectedComponentIn (S0 C) _ = connectedComponentIn (S0 C) x
  rw [tube_axis_mem_line hsub (by simpa using hn0) hτq, hpair, (paperChart x).left_inv hxs]

/-! ### §4 The extension is second countable, and the cited input is a theorem -/

/-- `Reg C` lies in the image of any BTZ-embedding `M → C`; it is second countable when `M` is. -/
theorem secondCountable_regM_of_isBTZEmbedding {M : Type} [TopologicalSpace M]
    [ChartedSpace E0Y M] [SecondCountableTopology M] {ι : M → C} (hι : IsBTZEmbedding ι) :
    SecondCountableTopology (E0LM.e0RegM C) := by
  haveI : SecondCountableTopology (range ι) :=
    hι.isEmbedding.toHomeomorph.symm.secondCountableTopology
  have hsub : (E0LM.e0RegM C : Set C) ⊆ range ι := fun y hy => by
    by_contra hn
    exact hy (hι.compl_range_subset hn)
  exact (IsEmbedding.inclusion hsub).secondCountableTopology

/-- **Countably many BTZ lines in an extension** (`BTZ_1.tex:1542`): `C` a Hausdorff
`𝔼₀`-manifold, `M` second countable, `M → C` a BTZ-embedding. Neither is asked to be connected or
globally hyperbolic, and `C` is not asked to be second countable. -/
theorem countable_lines_of_isBTZEmbedding [T2Space C] {M : Type} [TopologicalSpace M]
    [ChartedSpace E0Y M] [SecondCountableTopology M] {ι : M → C} (hι : IsBTZEmbedding ι) :
    (range fun x : S0 C => connectedComponentIn (S0 C) (x : C)).Countable := by
  haveI := secondCountable_regM_of_isBTZEmbedding hι
  exact countable_lines

/-- **A Hausdorff `𝔼₀`-manifold is second countable as soon as its regular part is.** -/
theorem secondCountable_of_regM [T2Space C] [SecondCountableTopology (E0LM.e0RegM C)] :
    SecondCountableTopology C := by
  have h1 : IsLindelof (S0 C) := isLindelof_S0_of_countable countable_lines
  have h2 : IsLindelof (E0LM.e0RegM C : Set C) := isLindelof_iff_lindelofSpace.2 inferInstance
  have h3 : IsLindelof (univ : Set C) :=
    (h1.union h2).of_isClosed_subset isClosed_univ fun x _ => by
      by_cases hx : x ∈ S0 C
      · exact Or.inl hx
      · exact Or.inr hx
  haveI := secondCountable_of_isLindelof h3 (fun x => (chartAt E0Y x).source)
    (fun x _ => (chartAt E0Y x).open_source) (fun x _ => mem_chart_source E0Y x)
    (fun x _ => E0LM.e0_chart_source_secondCountable x)
  exact (Homeomorph.Set.univ C).symm.secondCountableTopology

/-- **« and then `M̄` is second countable »** (`BTZ_1.tex:1547`): a Hausdorff `𝔼₀`-manifold with a
BTZ-embedding of a second countable one is second countable. -/
theorem secondCountable_of_isBTZEmbedding [T2Space C] {M : Type} [TopologicalSpace M]
    [ChartedSpace E0Y M] [SecondCountableTopology M] {ι : M → C} (hι : IsBTZEmbedding ι) :
    SecondCountableTopology C := by
  haveI := secondCountable_regM_of_isBTZEmbedding hι
  exact secondCountable_of_regM

/-- **A connected Hausdorff `𝔼₀`-manifold is second countable**, its regular part being a connected
flat spacetime (`E0LM.e0RegM_secondCountable`). -/
theorem secondCountable_of_connectedSpace_e0 [T2Space C] [ConnectedSpace C] :
    SecondCountableTopology C := by
  haveI := E0LM.e0RegM_secondCountable (M := C)
  exact secondCountable_of_regM

/-- **The input cited at l.1542 is a theorem**: `CountableLinesInput M` holds for every `M`. Its
hypothesis on globally hyperbolic open sets is not used. -/
theorem countableLinesInput (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] :
    CountableLinesInput M := by
  intro C _ _ _ _ _ _ _ _
  haveI := E0LM.e0RegM_secondCountable (M := C)
  exact countable_lines

/-- The input of `GX.BTZMax.btz_ext` is a theorem. -/
theorem richardsInput (M : Type) [TopologicalSpace M] [ChartedSpace E0Y M] :
    BTZMax.RichardsInput M :=
  richardsInput_of_countableLines (countableLinesInput M)

end BTZLine

/-! ### §5 The maximal BTZ-extension, without cited input -/

namespace BTZMax

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M]

/-- **Chain inheritance** (`BTZ_1.tex:1534–1547`, for a chain), without cited input: the union of a
non-empty coherent chain of globally hyperbolic BTZ-extensions of a connected `M` is one, and an
upper bound. -/
theorem chainsInherit_of_connected [ConnectedSpace M] :
    Causal.AbstractDev.ChainsInherit.{1} (carrier := fun X : GHExt M => (X.N : Type))
      (extMor M) :=
  chainsInherit (BTZLine.richardsInput M)

/-- **`btzthm:BTZ_ext` without cited input** (unmarked: `𝔼₀` only, `M` connected added)
(`BTZ_1.tex:1528–1531`; also `btzthm:maximal_btz_extension`, l.1269, and
`btzthm:globally_hyperbolic_manifolds_exists`, l.331): a connected globally hyperbolic
`𝔼₀`-manifold `M` has a globally hyperbolic BTZ-extension `E` maximal among such extensions,
inextensible, into which every globally hyperbolic BTZ-extension of `M` maps, and unique up to
equivalence. That `M` is second countable is not asked: it follows. -/
theorem btz_ext_of_globallyHyperbolic [T2Space M] [HasGroupoid M e0Groupoid] [ConnectedSpace M]
    (hG : (CE M).GloballyHyperbolic) :
    ∃ E : GHExt M,
      Causal.AbstractDev.IsMaximal (carrier := fun X : GHExt M => (X.N : Type)) (extMor M) E ∧
      Causal.AbstractDev.IsInextensible (carrier := fun X : GHExt M => (X.N : Type)) (extMor M)
        E ∧
      (∀ Y : GHExt M, ∃ f : Y.N → E.N, extMor M Y E f) ∧
      ∀ E' : GHExt M,
        Causal.AbstractDev.IsMaximal (carrier := fun X : GHExt M => (X.N : Type)) (extMor M) E' →
          Equivalent M E E' := by
  haveI := BTZLine.secondCountable_of_connectedSpace_e0 (C := M)
  exact btz_ext hG (BTZLine.richardsInput M)

/-- **An instance**: `M` the regular part of `{τ < 0} ⊂ 𝔼₀`, which has no BTZ point; it meets the
hypotheses of `btz_ext_of_globallyHyperbolic`, and its maximal extension has a BTZ line. -/
theorem exists_maximal_with_line :
    ConnectedSpace (E0LM.e0RegM e0PastHalf) ∧
    (CE (E0LM.e0RegM e0PastHalf)).GloballyHyperbolic ∧
    ∃ E : GHExt (E0LM.e0RegM e0PastHalf),
      Causal.AbstractDev.IsMaximal
        (carrier := fun X : GHExt (E0LM.e0RegM e0PastHalf) => (X.N : Type)) (extMor _) E ∧
      ((range E.ι)ᶜ ∩ S0 E.N).Nonempty := by
  haveI : ConnectedSpace (E0LM.e0RegM e0PastHalf) := BTZCommonReg.connectedSpace_regM
  have hG : (CE (E0LM.e0RegM e0PastHalf)).GloballyHyperbolic :=
    E0Surgery.regM_globallyHyperbolic e0PastHalf_globallyHyperbolic
  obtain ⟨E, hE, -, hU, -⟩ := btz_ext_of_globallyHyperbolic hG
  refine ⟨inferInstance, hG, E, hE, ?_⟩
  obtain ⟨f, hf, -⟩ := hU (BTZCommonReg.regExt e0PastHalf_globallyHyperbolic)
  obtain ⟨p, hp⟩ := e0PastHalf_sing_nonempty
  have h1 : f p ∈ S0 E.N := (hf.mem_S0_iff p).2 hp
  refine ⟨f p, ?_, h1⟩
  rintro ⟨m, hm⟩
  exact m.2 ((isBTZEmbedding_regM.mem_S0_iff m).2 ((E.isBTZ.mem_S0_iff m).1 (hm ▸ h1)))

end BTZMax

end GX
