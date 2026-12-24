import Causal.Cone.Curves
import Causal.GluingCurves
import Causal.GluingCausality
import Causal.NestedCausalities

/-!
# The causality of a cone pair

Target `T-cone-causality`. No label of ETT is certified; cited: `defi:causalite` — `ETT.tex:237`,
`def:causal_arc_connectedness` — `ETT.tex:403`.

> The chronological future I⁺_E(x) of x is the set of points y ∈ M such that there exists a non constant
> timelike curve γ : [0, T] → M satisfying γ(0) = x and γ(T) = y. […] They are open subsets of M by Lemma 2.4.

(Bernard–Suhr, arXiv 1512.08410, § 1.) For a cone pair `P` on a `C¹` manifold and an open `U`:

* `x ≤_U y`: **one** locally Lipschitz curve of `U` goes from `x` to `y`, its velocity in the closed cones or
  zero almost everywhere (`ConePair.le_iff`). A constant curve is allowed. No chain is needed: curves are
  concatenated (`exists_concat_lip`).
* `x ≪_U y`: a non-empty chain of `C¹` arcs of `U` with velocity in the open cones, that is a piecewise `C¹`
  timelike curve (`ConePair.lt_iff`).

What is proved:

1. `ConePair.causality`: these relations are a `Causal.Causality`, for every cone pair: preorder, `≪ ⊆ ≤`,
   monotone in `U`, `I^±_U(x)` open (`isOpen_coneLt_right`, `isOpen_coneLt_left`), gluing.
2. `ConePair.causality_causallyArcConnected`.
3. `ConePair.reverse_causality`: time reversal is the dual causality.
4. `ConePair.Le.leNested`, `ConePair.Le.ltNested`: inclusion of the cones gives nesting of the causalities.
5. `ConePair.not_lt_of_coneAt_eq_empty_left`, `_right`: a point where the open cone is empty has empty chronological
   future and past, whatever `≤` is there. On a BTZ line this is not the `≪` of ETT: another chronology is needed
   there (DEC-343 (3), open; `Causal.InteriorChronology`, `CausalScaffold.ConeStart`).

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| complete Riemannian metric, `M` smooth of finite dimension | ⚠ weakened: `M` a `C¹` manifold modelled on a normed space, Hausdorff not asked |
| `≤`: the domain of the curve is `[0, T]` | ✓ any `[a, b]`, `a ≤ b` |
| `≪`: piecewise smooth | ⚠ chains of `C¹` arcs (`Cone.Curves`, SCOPE) |

## SCOPE (disclosed)

* No Lorentzian metric, no regularity of the cones besides closed and open. Push-up is not claimed: it fails
  for wide pairs (`Causal.wideMinkowski`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Vectors in a chart -/

/-- The vector of `T M` with coordinates `(q, w)` in the chart at `y`. -/
def chartVec (y : M) (p : E × E) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨(chartAt E y).symm p.1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm p.1 p.2⟩

section Chart

variable [IsManifold 𝓘(ℝ, E) 1 M]

theorem contMDiffAt_chart_symm {y : M} {q : E} (hq : q ∈ (chartAt E y).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E y).symm q :=
  (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) q hq).contMDiffAt ((chartAt E y).open_target.mem_nhds hq)

theorem contMDiffAt_chart {y z : M} (hz : z ∈ (chartAt E y).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (chartAt E y) z :=
  (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) z hz).contMDiffAt ((chartAt E y).open_source.mem_nhds hz)

theorem continuousOn_chartVec (y : M) : ContinuousOn (chartVec (E := E) y) ((chartAt E y).target ×ˢ univ) := by
  have hopen := (chartAt E y).open_target
  have h1 := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) (x := y)).continuousOn_tangentMapWithin
    le_rfl hopen.uniqueMDiffOn
  have h2 : Continuous fun p : E × E ↦ (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous
  refine (h1.comp h2.continuousOn fun p hp ↦ hp.1).congr fun p hp ↦ ?_
  have := tangentMapWithin_eq_tangentMap (p := (⟨p.1, p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
    (hopen.uniqueMDiffOn p.1 hp.1) ((contMDiffAt_chart_symm (M := M) hp.1).mdifferentiableAt one_ne_zero)
  exact this.symm

/-- The velocity of a curve given in the chart at `y`. -/
theorem vel_chart_symm {y : M} {c : ℝ → E} {w : E} {t : ℝ} (hc : HasDerivAt c w t)
    (hct : c t ∈ (chartAt E y).target) :
    vel E (fun t ↦ (chartAt E y).symm (c t)) t = chartVec y (c t, w) := by
  have h := vel_comp (γ := c) (t := t) (f := (chartAt E y).symm)
    ((contMDiffAt_chart_symm (M := M) hct).mdifferentiableAt one_ne_zero) hc.differentiableAt.mdifferentiableAt
  rw [vel_eq_of_hasDerivAt hc] at h
  exact h

/-- The velocity of a curve differentiable at `t`, through its reading in the chart at `y`. -/
theorem vel_eq_chartVec {y : M} {γ : ℝ → M} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t)
    (hy : γ t ∈ (chartAt E y).source) :
    ∃ w : E, HasDerivAt (fun t ↦ chartAt E y (γ t)) w t ∧ vel E γ t = chartVec y (chartAt E y (γ t), w) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ chartAt E y (γ t)) t :=
    ((contMDiffAt_chart hy).mdifferentiableAt one_ne_zero).comp t hγ
  have h2 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
  refine ⟨_, h2, ?_⟩
  rw [← vel_chart_symm (y := y) h2 ((chartAt E y).map_source hy)]
  refine vel_congr ?_
  filter_upwards [hγ.continuousAt ((chartAt E y).open_source.mem_nhds hy)] with s hs
  exact ((chartAt E y).left_inv hs).symm

end Chart

/-! ### The relations -/

variable {S S' : Set (TangentBundle 𝓘(ℝ, E) M)}

/-- `x ≤_U y`: a locally Lipschitz curve of `U` with velocity in `S` almost everywhere goes from `x` to `y`. -/
def ConeLe (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), IsLipCurve S U γ a b ∧ γ a = x ∧ γ b = y

/-- One `C¹` arc of `U` with velocity in `S` goes from `x` to `y`. -/
def TimeStep (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), IsTimeArc S U γ a b ∧ γ a = x ∧ γ b = y

/-- `x ≪_U y`: a non-empty chain of `C¹` arcs of `U` with velocity in `S`. -/
def ConeLt (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (x y : M) : Prop := TransGen (TimeStep S U) x y

section Relations

variable {U V : Set M} {x y z : M} {γ γ' : ℝ → M} {a b a' b' : ℝ}

/-- Concatenation, the second curve translated to start where the first ends. -/
theorem exists_concat_lip (h : IsLipCurve S U γ a b) (h' : IsLipCurve S U γ' a' b') (he : γ b = γ' a') :
    ∃ δ, IsLipCurve S U δ a (b + (b' - a')) ∧ δ a = γ a ∧ δ (b + (b' - a')) = γ' b' := by
  have h2 : IsLipCurve S U (γ' ∘ fun t ↦ 1 * t + (a' - b)) b (b + (b' - a')) := by
    refine h'.comp_affine one_ne_zero (by linarith [h'.le]) (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun p hp ↦ ?_
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rwa [one_smul]
  have hb : γ b = (γ' ∘ fun t ↦ 1 * t + (a' - b)) b := by
    rw [he]; simp
  refine ⟨_, h.concat h2 hb, by simp [h.le], ?_⟩
  by_cases hc : b + (b' - a') ≤ b
  · have : a' = b' := le_antisymm h'.le (by linarith)
    subst this
    simp [he]
  · simp only [hc, if_false, Function.comp_apply]
    congr 1; ring

theorem ConeLe.trans (h : ConeLe S U x y) (h' : ConeLe S U y z) : ConeLe S U x z := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  obtain ⟨γ', a', b', hγ', h1, rfl⟩ := h'
  obtain ⟨δ, h2, h3, h4⟩ := exists_concat_lip hγ hγ' h1.symm
  exact ⟨δ, _, _, h2, h3, h4⟩

theorem ConeLe.refl (hx : x ∈ U) : ConeLe S U x x := ⟨_, 0, 0, .const hx 0, rfl, rfl⟩

theorem ConeLe.mono (h : ConeLe S U x y) (hS : S ⊆ S') (hU : U ⊆ V) : ConeLe S' V x y := by
  obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
  exact ⟨γ, a, b, hγ.mono hS hU, h1, h2⟩

theorem ConeLe.mem_left (h : ConeLe S U x y) : x ∈ U := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  exact hγ.mem a ⟨le_rfl, hγ.le⟩

theorem ConeLe.mem_right (h : ConeLe S U x y) : y ∈ U := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  exact hγ.mem b ⟨hγ.le, le_rfl⟩

theorem TimeStep.mono (h : TimeStep S U x y) (hS : S ⊆ S') (hU : U ⊆ V) : TimeStep S' V x y := by
  obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
  exact ⟨γ, a, b, hγ.mono hS hU, h1, h2⟩

theorem ConeLt.mono (h : ConeLt S U x y) (hS : S ⊆ S') (hU : U ⊆ V) : ConeLt S' V x y :=
  TransGen.mono (fun _ _ h ↦ h.mono hS hU) h

/-- A chronological relation is a causal one. -/
theorem ConeLt.coneLe [IsManifold 𝓘(ℝ, E) 1 M] (h : ConeLt S U x y) : ConeLe S U x y := by
  have step : ∀ {a b}, TimeStep S U a b → ConeLe S U a b := by
    rintro _ _ ⟨γ, a, b, hγ, h1, h2⟩
    exact ⟨γ, a, b, hγ.isLipCurve, h1, h2⟩
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

theorem ConeLt.mem_left (h : ConeLt S U x y) : x ∈ U := by
  obtain ⟨_, ⟨γ, a, b, hγ, rfl, rfl⟩, -⟩ := TransGen.head'_iff.1 h
  exact hγ.mem a ⟨le_rfl, hγ.lt.le⟩

theorem ConeLt.mem_right (h : ConeLt S U x y) : y ∈ U := by
  obtain ⟨_, -, γ, a, b, hγ, rfl, rfl⟩ := TransGen.tail'_iff.1 h
  exact hγ.mem b ⟨hγ.lt.le, le_rfl⟩

/-! ### Openness of `≪` -/

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **The end of a timelike arc can be moved**: every point near the end of a `C¹` arc of an open `U` with
velocity in an open `S` is the end of a chain of two such arcs. -/
theorem IsTimeArc.eventually_coneLt (hS : IsOpen S) (hU : IsOpen U) (h : IsTimeArc S U γ a b) :
    ∀ᶠ y in 𝓝 (γ b), ConeLt S U (γ a) y := by
  set y₀ := γ b with hy₀
  set e := chartAt E y₀ with he
  have hbb : b ∈ Icc a b := ⟨h.lt.le, le_rfl⟩
  have hy : y₀ ∈ e.source := mem_chart_source E y₀
  obtain ⟨v₀, hv₀, hvel⟩ := vel_eq_chartVec (y := y₀) ((h.contMDiffAt b hbb).mdifferentiableAt one_ne_zero) hy
  -- the open cone in the chart
  set 𝒞 : Set (E × E) := (e.target ×ˢ univ) ∩ chartVec y₀ ⁻¹' (S ∩ (TotalSpace.proj ⁻¹' U)) with h𝒞
  have hCopen : IsOpen 𝒞 := (continuousOn_chartVec y₀).isOpen_inter_preimage
    (e.open_target.prod isOpen_univ) (hS.inter (hU.preimage (FiberBundle.continuous_proj _ _)))
  have hmem : (e y₀, v₀) ∈ 𝒞 := by
    refine ⟨⟨e.map_source hy, trivial⟩, ?_⟩
    rw [mem_preimage, ← hvel]
    exact ⟨h.vel_mem b hbb, h.mem b hbb⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCopen _ hmem
  have hin : ∀ q w : E, dist q (e y₀) < ε → dist w v₀ < ε → (q, w) ∈ 𝒞 := fun q w hq hw ↦
    hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hq hw)
  -- the parameter `s` at which the arc is left
  have hslope : Tendsto (slope (fun t ↦ e (γ t)) b) (𝓝[<] b) (𝓝 v₀) :=
    (hasDerivAt_iff_tendsto_slope.1 hv₀).mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)
  have hcont : Tendsto (fun t ↦ e (γ t)) (𝓝[<] b) (𝓝 (e y₀)) := hv₀.continuousAt.mono_left nhdsWithin_le_nhds
  have hsrc : ∀ᶠ t in 𝓝[<] b, γ t ∈ e.source :=
    ((h.contMDiffAt b hbb).continuousAt.mono_left nhdsWithin_le_nhds) (e.open_source.mem_nhds hy)
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := ((hslope.eventually (Metric.ball_mem_nhds _ hε)).and
    ((hcont.eventually (Metric.ball_mem_nhds _ hε)).and (hsrc.and (Ioo_mem_nhdsLT h.lt)))).exists
  have hbs : 0 < b - s := sub_pos.2 hs4.2
  -- the segment of the chart from `γ s` to a near point
  have hdir : ContinuousAt (fun y ↦ (b - s)⁻¹ • (e y - e (γ s))) y₀ :=
    ((e.continuousAt hy).sub continuousAt_const).const_smul _
  have hdir0 : (b - s)⁻¹ • (e y₀ - e (γ s)) ∈ Metric.ball v₀ ε := by
    have : slope (fun t ↦ e (γ t)) b s = (b - s)⁻¹ • (e y₀ - e (γ s)) := by
      rw [slope_def_module, ← neg_sub b s, ← neg_sub (e y₀) (e (γ s)), inv_neg, neg_smul_neg]
    rwa [← this]
  filter_upwards [e.open_source.mem_nhds hy, e.continuousAt hy (Metric.ball_mem_nhds _ hε),
    hdir (Metric.isOpen_ball.mem_nhds hdir0)] with y hy1 hy2 hy3
  refine TransGen.tail (TransGen.single ⟨γ, a, s, h.subarc le_rfl hs4.1 hs4.2.le fun t ht ↦
    h.mem t ⟨ht.1, ht.2.trans hs4.2.le⟩, rfl, rfl⟩) ?_
  set w := (b - s)⁻¹ • (e y - e (γ s)) with hw
  have hend : e (γ s) + (b - s) • w = e y := by rw [hw, smul_inv_smul₀ hbs.ne']; abel
  have hseg : ∀ t ∈ Icc 0 (b - s), (e (γ s) + t • w, w) ∈ 𝒞 := by
    intro t ht
    refine hin _ _ ?_ hy3
    have h1 : e (γ s) + (t / (b - s)) • (e y - e (γ s)) ∈ Metric.ball (e y₀) ε :=
      (convex_ball (e y₀) ε).add_smul_sub_mem hs2 hy2
        ⟨div_nonneg ht.1 hbs.le, (div_le_one hbs).2 ht.2⟩
    rwa [show (t / (b - s)) • (e y - e (γ s)) = t • w by rw [hw, smul_smul, div_eq_mul_inv]] at h1
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ e (γ s) + t • w) w t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const w).const_add (e (γ s))
  refine ⟨fun t ↦ e.symm (e (γ s) + t • w), 0, b - s, ⟨hbs, fun t ht ↦ (hseg t ht).2.2, fun t ht ↦ ?_,
    fun t ht ↦ ?_⟩, by simp [e.left_inv hs3], by simp only [hend]; exact e.left_inv hy1⟩
  · exact (contMDiffAt_chart_symm (hseg t ht).1.1).comp t
      (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
        ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ e (γ s) + t • w) t)
  · rw [vel_chart_symm (hder t) (hseg t ht).1.1]
    exact (hseg t ht).2.1

/-- **`I⁺_U(x)` is open.** -/
theorem isOpen_coneLt_right (hS : IsOpen S) (hU : IsOpen U) (x : M) : IsOpen {y | ConeLt S U x y} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨z, hz, γ, a, b, hγ, rfl, rfl⟩ := TransGen.tail'_iff.1 hy
  filter_upwards [hγ.eventually_coneLt hS hU] with y' hy'
  rcases reflTransGen_iff_eq_or_transGen.1 hz with h | h
  · rwa [h] at hy'
  · exact TransGen.trans h hy'

end Relations

/-! ### Reversal of the parameter -/

section Reverse

variable {U : Set M} {x y : M}

theorem ConeLe.reverse (h : ConeLe S U x y) : ConeLe (negVec ⁻¹' S) U y x := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine ⟨_, -b, -a, hγ.comp_affine (k := -1) (m := 0) (by norm_num) (by linarith [hγ.le])
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    fun p hp ↦ ?_, by simp, by simp⟩
  rw [mem_preimage, neg_one_smul]
  exact (negVec_negVec p).symm ▸ hp

theorem ConeLt.reverse (h : ConeLt S U x y) : ConeLt (negVec ⁻¹' S) U y x := by
  refine transGen_swap.1 (TransGen.mono (fun x y h ↦ ?_) h)
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  refine ⟨_, -b, -a, hγ.comp_affine (k := -1) (m := 0) (by linarith [hγ.lt])
    (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩) fun p hp ↦ ?_, by simp, by simp⟩
  rw [mem_preimage, neg_one_smul]
  exact (negVec_negVec p).symm ▸ hp

theorem preimage_negVec_negVec (S : Set (TangentBundle 𝓘(ℝ, E) M)) : negVec ⁻¹' (negVec ⁻¹' S) = S := by
  ext p; simp

theorem coneLe_reverse_iff : ConeLe (negVec ⁻¹' S) U y x ↔ ConeLe S U x y :=
  ⟨fun h ↦ preimage_negVec_negVec S ▸ h.reverse, ConeLe.reverse⟩

theorem coneLt_reverse_iff : ConeLt (negVec ⁻¹' S) U y x ↔ ConeLt S U x y :=
  ⟨fun h ↦ preimage_negVec_negVec S ▸ h.reverse, ConeLt.reverse⟩

/-- **`I⁻_U(x)` is open.** -/
theorem isOpen_coneLt_left [IsManifold 𝓘(ℝ, E) 1 M] (hS : IsOpen S) (hU : IsOpen U) (x : M) :
    IsOpen {y | ConeLt S U y x} := by
  simpa only [coneLt_reverse_iff] using isOpen_coneLt_right (hS.preimage continuous_negVec) hU x

end Reverse

/-! ### The causality -/

variable [IsManifold 𝓘(ℝ, E) 1 M]

namespace ConePair

variable (P : ConePair E M)

theorem timelike_subset_withZero : P.timelike.carrier ⊆ P.causal.withZero := P.subset.trans subset_union_left

/-- The precausality of a cone pair. -/
def precausality : Precausality M where
  le U x y := ConeLe P.causal.withZero U x y
  lt U x y := ConeLt P.timelike.carrier U x y
  le_mem_left h := h.mem_left
  le_mem_right h := h.mem_right
  lt_mem_left h := h.mem_left
  lt_mem_right h := h.mem_right
  le_refl h := .refl h
  le_trans h h' := h.trans h'
  lt_trans h h' := TransGen.trans h h'
  le_mono hVU _ _ h := h.mono Subset.rfl hVU
  lt_mono hVU _ _ h := h.mono Subset.rfl hVU

variable {P}

/-- A causal curve of a cone pair is a causal curve of its precausality. -/
theorem _root_.Causal.IsLipCurve.curveOn {U : Opens M} {γ : ℝ → M} {a b : ℝ}
    (h : IsLipCurve P.causal.withZero (U : Set M) γ a b) : CurveOn P.precausality.le U γ a b where
  mem := h.mem
  rel t ht N _ htN := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h.continuousOn t ht (N.isOpen.mem_nhds htN))
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    refine ⟨γ, s, s', h.subarc hs.1 h2.le hs'.2 fun q hq ↦ hsub ⟨?_, hs.1.trans hq.1, hq.2.trans hs'.2⟩, rfl, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- A timelike arc of a cone pair is a chronal curve of its precausality. -/
theorem _root_.Causal.IsTimeArc.curveOn {U : Opens M} {γ : ℝ → M} {a b : ℝ}
    (h : IsTimeArc P.timelike.carrier (U : Set M) γ a b) : CurveOn P.precausality.lt U γ a b where
  mem := h.mem
  rel t ht N _ htN := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h.continuousOn t ht (N.isOpen.mem_nhds htN))
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    refine .single ⟨γ, s, s', h.subarc hs.1 h2 hs'.2 fun q hq ↦
      hsub ⟨?_, hs.1.trans hq.1, hq.2.trans hs'.2⟩, rfl, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

variable (P)

/-- `≤_U` is realised by a causal curve over `[0, 1]`. -/
theorem exists_curveOn_le (U : Opens M) (x y : M) (h : P.precausality.le U x y) :
    ∃ c : ℝ → M, CurveOn P.precausality.le U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  rcases hγ.le.eq_or_lt with rfl | hab
  · exact CurveOn.exists_const (fun _ ↦ P.precausality.le_refl) (hγ.mem a ⟨le_rfl, le_rfl⟩)
  · exact hγ.curveOn.exists_unit hab

/-- `≪_U` is realised by a chronal curve over `[0, 1]`. -/
theorem exists_curveOn_lt (U : Opens M) (x y : M) (h : P.precausality.lt U x y) :
    ∃ c : ℝ → M, CurveOn P.precausality.lt U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  refine CurveOn.exists_of_transGen P.precausality.isRelFamily_lt ?_ h
  rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
  exact hγ.curveOn.exists_unit hγ.lt

/-- **The precausality of a cone pair glues.** -/
theorem precausality_glues : P.precausality.Glues :=
  P.precausality.glues_of_curves P.exists_curveOn_le P.exists_curveOn_lt

/-- **The causality of a cone pair.** -/
def causality : Causality M where
  toPrecausality := P.precausality
  le_of_lt h := h.coneLe.mono P.timelike_subset_withZero Subset.rfl
  isOpen_lt_right U x := isOpen_coneLt_right P.timelike.isOpen U.isOpen x
  isOpen_lt_left U x := isOpen_coneLt_left P.timelike.isOpen U.isOpen x
  glues := P.precausality_glues

variable {P} {Q : ConePair E M} {U : Opens M} {x y : M}

/-- `x ≤_U y` iff a causal curve of `U` goes from `x` to `y`. -/
theorem le_iff : P.causality.le U x y ↔
    ∃ (γ : ℝ → M) (a b : ℝ), IsLipCurve P.causal.withZero (U : Set M) γ a b ∧ γ a = x ∧ γ b = y := Iff.rfl

/-- `x ≪_U y` iff a non-empty chain of timelike arcs of `U` goes from `x` to `y`. -/
theorem lt_iff : P.causality.lt U x y ↔ TransGen (TimeStep P.timelike.carrier (U : Set M)) x y := Iff.rfl

variable (P) in
/-- **The causality of a cone pair is causally arc-connected.** -/
theorem causality_causallyArcConnected : P.causality.CausallyArcConnected :=
  Causality.causallyArcConnectedOn_iff.2 fun U _ x y ↦ ⟨P.exists_curveOn_le U x y, P.exists_curveOn_lt U x y⟩

variable (P) in
/-- **Time reversal**: the causality of the reversed cones is the dual causality. -/
theorem reverse_causality : P.reverse.causality = P.causality.dual := by
  have hZ : P.reverse.causal.withZero = negVec ⁻¹' P.causal.withZero := by
    ext p
    refine or_congr Iff.rfl ?_
    change p.2 = 0 ↔ -p.2 = 0
    exact neg_eq_zero.symm
  refine causality_eq_of_toPrecausality (Precausality.ext ?_ ?_)
  · funext U x y
    refine propext ?_
    change ConeLe P.reverse.causal.withZero U x y ↔ ConeLe P.causal.withZero U y x
    rw [hZ, coneLe_reverse_iff]
  · funext U x y
    exact propext coneLt_reverse_iff

/-! ### Monotonicity -/

/-- **Wider closed cones give a wider `≤`.** -/
theorem leNested_of_subset (h : P.causal.carrier ⊆ Q.causal.carrier) :
    Causality.LeNested P.causality Q.causality :=
  fun _ _ _ hxy ↦ ConeLe.mono hxy (union_subset_union_left _ h) Subset.rfl

/-- **Wider open cones give a wider `≪`.** -/
theorem ltNested_of_subset (h : P.timelike.carrier ⊆ Q.timelike.carrier) :
    Causality.LtNested P.causality Q.causality :=
  fun _ _ _ hxy ↦ ConeLt.mono hxy h Subset.rfl

theorem Le.leNested (h : P.Le Q) : Causality.LeNested P.causality Q.causality := leNested_of_subset h.2

theorem Le.ltNested (h : P.Le Q) : Causality.LtNested P.causality Q.causality := ltNested_of_subset h.1

/-- When the closed cones of `P` lie in the open cones of `Q`, a `C¹` arc of `P` is timelike for `Q`. -/
theorem lt_of_timeStep (h : P.causal.carrier ⊆ Q.timelike.carrier) (hxy : TimeStep P.causal.carrier (U : Set M) x y) :
    Q.causality.lt U x y := .single (hxy.mono h Subset.rfl)

/-! ### Points without timelike vector -/

/-- A point whose open cone is empty has empty chronological future. -/
theorem not_lt_of_coneAt_eq_empty_left (h : coneAt P.timelike.carrier x = ∅) : ¬ P.causality.lt U x y := by
  intro hxy
  obtain ⟨_, ⟨γ, a, b, hγ, rfl, rfl⟩, -⟩ := TransGen.head'_iff.1 hxy
  exact eq_empty_iff_forall_notMem.1 h _ (hγ.vel_mem a ⟨le_rfl, hγ.lt.le⟩)

/-- A point whose open cone is empty has empty chronological past. -/
theorem not_lt_of_coneAt_eq_empty_right (h : coneAt P.timelike.carrier y = ∅) : ¬ P.causality.lt U x y := by
  intro hxy
  obtain ⟨_, -, γ, a, b, hγ, rfl, rfl⟩ := TransGen.tail'_iff.1 hxy
  exact eq_empty_iff_forall_notMem.1 h _ (hγ.vel_mem b ⟨hγ.lt.le, le_rfl⟩)

end ConePair

end Causal
