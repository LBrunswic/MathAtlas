import GX.BTZ.C1SpacelikeDevLip
import GX.BTZ.TraceComplete

/-!
# btz § 2.1: the complete graphs over the punctured disc, `τ_Σ` smooth by pieces

**`btzlem:surface_complete`** (`BTZ_1.tex:781–792`, proof l.793–850) and **`btzlem:curve_extension`**
(`BTZ_1.tex:704–712`, proof l.856–881), printed for graphs in `𝔼₀`. Target T-btz-e0-graph-complete;
« piecewise smooth », « spacelike » and « complete » are read as in DEC-359.

> Let $\Sigma^*$ be the graph of some piecewise smooth map $\tau_\Sigma: \mathbb D_R^*\rightarrow
> \RR$ with $R>0$; then: 1. $\Sigma^*$ is spacelike and complete if there exists $C>0$ such that
> $1-2\frac{\partial \tau_\Sigma}{\partial \r}-\left(\frac{1}{\r}\frac{\partial \tau_\Sigma}{\partial
> \theta}\right)^2\geq\frac{C^2}{\r^2}$ wherever this expression is well defined. 2. If $\Sigma$ is
> spacelike and complete then, $\lim_{(\r,\theta) \rightarrow 0}\tau_\Sigma(\r,\theta) = +\infty$
>
> Let $\mathcal S$ be a spear of vertex $(-2R,0,0)$ and radius $R$ in $\mass{0}$ and let
> $\tau_{\Sigma}^R: \partial \mathbb D_R \rightarrow \R_+$ be a smooth positive function. Then (i)
> there exists a piecewise smooth function $\tau_\Sigma: \mathbb D_R\rightarrow \R_+$ extending
> $\tau_\Sigma^R$ which graph is spacelike and compact. (ii) there exists a piecewise smooth function
> $\tau_\Sigma:\mathbb D_R^*\rightarrow \R_+$ extending $\tau_\Sigma^R$ which graph is spacelike and
> complete.

* `surface_complete_one`, `surface_complete_two`: the two items, said of the graph itself
  (`graphE0 g R`, in `𝔼₀` = `e0Open`, with the induced length of its flat regular part).
* `curve_extension`: both items of the other lemma, for every class `C^n`, `n ≥ 1`.
* `D_complete_iff`: for a graph spacelike by pieces, read in any connected `𝔼₀`-manifold through a
  chart, `Σ*` is complete if and only if the strip `(0, R] × ℝ`, its universal cover, is;
  `completeSpace_graphE0_iff` in `𝔼₀`. `E_one`, `E_two`: the two items for the strip.
* `unifSpacelike_of_piecewise`, `continuous_toSpace_of_unif`: such a graph is uniformly spacelike near
  each point, creases and rim included, and its length then refines the topology.
* `creaseFun_instance`: `τ = 2/r + |sin θ|` meets all the hypotheses.

Route. The strip covers `Σ*`, paths lift with the same length (`exists_lift_toSigma`,
`pathLength_toSigma`), so completeness goes down; it goes up because the fibres are uniformly
separated. Item 1 is the printed estimate of `log r` along a Lipschitz path, whose density is
almost everywhere that of a piece (`IsPiecewiseC1.ae_density`); the part `ρ ≤ r ≤ R` of `Σ*` is
compact, which replaces the printed estimate of `θ`. Item 2 is `lem_surface_complete_two_unif`.

## Hypothesis checklist

| paper | here |
|---|---|
| `τ_Σ` a map on `𝔻_R^*`, the closed disc of radius `R` (l.680) without its centre | ✓ `g (r, θ)`, `2π`-periodic in `θ`, used on `0 < r ≤ R` only |
| « piecewise smooth » | ✓ read `IsPiecewiseC1` (DEC-359): closed pieces, locally finite away from the axis, `g` equal on each to a function that is `C¹` near it. `C¹`, so weaker than smooth; the pieces need not be periodic, nor of non-empty interior |
| « wherever this expression is well defined » | ✓ weakened: asked where `g` is differentiable and `0 < r < R` |
| « spacelike » | ✓ read `IsPiecewiseSpacelikeGraph`: `δ > 0` on each piece, its edge included; the same as all tangent vectors of the pieces space-like (`delta_pos_iff_spacelike`). In item 1, true on the closure of the interior of each given piece (`delta_pos_of_le`) |
| « complete » | ✓ `CompleteSpace` of `Causal.Flat.InducedLengthSpace` of the graph in `Reg 𝔼₀`: infimum of the lengths of Lipschitz paths of the graph, rim included. The length refines the topology of the graph (`continuous_toSubtype_graphE0`) |
| the limit of item 2 | ✓ `Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop`, uniform in `θ` |
| `R > 0` | ✓ carried in item 2; not used in item 1 |
| `τ_Σ^R` smooth positive on the circle | ✓ `C^n`, `1 ≤ n`, periodic, positive |
| the spear of vertex `−2R` | ✓ in addition, the graphs lie in it |

## SCOPE (disclosed)

* The sense of « piecewise smooth » and of « spacelike » for such a graph is a definition the text does
  not give. A function smooth in the interior of a piece without a `C¹` extension across its edge is
  not covered. By hand, the edges cannot be left free: `τ = 1/r − (r − 1)^{1/3}` over `r ≤ R`, `R > 1`,
  has `δ ≥ 1/r²` for `r ≠ 1`, and its graph, a smooth surface near `r = 1`, has there the light-like
  tangent vector `∂_τ`; `τ = r/2 − r² (1 − cos θ)/R` has `δ > 0` off the ray `θ = 0` and `δ = 0` on it:
  this ray has length `0`, every Cauchy sequence converges, and `τ → 0` at the axis.
* `IsPiecewiseSpacelikeGraph` chooses its pieces. In item 1 a given piece of empty interior may have
  `δ ≤ 0`, since `f i` is not determined by `g` there: it is left out.
* In `curve_extension` (i), « spacelike » at the centre is `IsSpacelikeDiscGraph` (the height increases
  strictly along `≼`, axis included).
* `𝔼₀` only, as printed. 0 `sorry`; standard axioms only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`). The proof of `eventually_regChart_of_isE0Mor` is that
of `SpearSurgeryDatum.eventually_regChart`, for a general morphism.
-/

namespace GX

open Set Filter Topology Function E0
open scoped Real

namespace E0Surgery

/-! ### §1 Completeness through a covering of length spaces -/

section Abstract

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- **Completeness goes down** along a `1`-Lipschitz map whose short distances lift. -/
theorem completeSpace_of_lift {Q : X → Y} (h1 : ∀ a b, edist (Q a) (Q b) ≤ edist a b)
    (hs : Surjective Q) (hl : ∀ a y r, edist (Q a) y < r → ∃ b, Q b = y ∧ edist a b < r)
    (hX : CompleteSpace X) : CompleteSpace Y := by
  refine EMetric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n)
    (fun n => ENNReal.pow_pos (by simp) n) fun u hu => ?_
  obtain ⟨a0, ha0⟩ := hs (u 0)
  have step : ∀ n (x : {x : X // Q x = u n}), ∃ y : {y : X // Q y = u (n + 1)},
      edist (x : X) y < (1 / 2) ^ n := by
    rintro n ⟨x, hx⟩
    obtain ⟨b, hb, hb'⟩ := hl x (u (n + 1)) _ (by rw [hx]; exact hu n n (n + 1) le_rfl n.le_succ)
    exact ⟨⟨b, hb⟩, hb'⟩
  choose f hf using step
  let a : (n : ℕ) → {x : X // Q x = u n} := fun n =>
    Nat.rec (motive := fun n => {x : X // Q x = u n}) ⟨a0, ha0⟩ f n
  have hcs : CauchySeq fun n => (a n : X) := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun n => (1 / 2 : ENNReal) ^ n)
      (fun n => (hf n (a n)).le) ?_
    rw [ENNReal.tsum_geometric]
    simp
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Q x, ?_⟩
  rw [tendsto_iff_edist_tendsto_0] at hx ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le)
    fun n => ?_
  have h := h1 (a n) x
  rwa [(a n).2] at h

/-- **Completeness goes up** along such a map when its fibres are uniformly separated. -/
theorem completeSpace_of_lift_of_separated {Q : X → Y}
    (h1 : ∀ a b, edist (Q a) (Q b) ≤ edist a b)
    (hl : ∀ a y r, edist (Q a) y < r → ∃ b, Q b = y ∧ edist a b < r)
    (hsep : ∀ y, ∃ ε > 0, ∀ a b, Q a = y → Q b = y → edist a b < ε → a = b)
    (hY : CompleteSpace Y) : CompleteSpace X := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hv : CauchySeq fun n => Q (u n) := by
    rw [EMetric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (h1 _ _).trans_lt (hN m hm n hn)⟩
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete hv
  obtain ⟨ε, hε, hsepε⟩ := hsep s
  have hε3 : 0 < ε / 3 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨N1, hN1⟩ := EMetric.cauchySeq_iff.1 hu (ε / 3) hε3
  obtain ⟨N2, hN2⟩ := EMetric.tendsto_atTop.1 hs (ε / 3) hε3
  set N := max N1 N2 with hN
  obtain ⟨b, hb, hub⟩ := hl (u N) s _ (hN2 N (le_max_right _ _))
  refine ⟨b, EMetric.tendsto_atTop.2 fun η hη => ?_⟩
  obtain ⟨N3, hN3⟩ := EMetric.tendsto_atTop.1 hs (min η (ε / 3)) (lt_min hη hε3)
  refine ⟨max N N3, fun n hn => ?_⟩
  obtain ⟨b', hb', hub'⟩ := hl (u n) s _ (hN3 n (le_of_max_le_right hn))
  have hnN : N1 ≤ n := (le_max_left N1 N2).trans (le_of_max_le_left hn)
  have hlt : edist b' b < ε := by
    calc edist b' b ≤ edist b' (u n) + edist (u n) (u N) + edist (u N) b :=
          edist_triangle4 _ _ _ _
      _ < ε / 3 + ε / 3 + ε / 3 := by
          refine ENNReal.add_lt_add (ENNReal.add_lt_add ?_ (hN1 n hnN N (le_max_left _ _))) hub
          rw [edist_comm]; exact hub'.trans_le (min_le_right _ _)
      _ = ε := ENNReal.add_thirds ε
  rw [← hsepε b' b hb' hb hlt]
  exact hub'.trans_le (min_le_left _ _)

end Abstract

/-! ### §2 The strip covers the graph: `Σ*` in a connected `𝔼₀`-manifold -/

section Cover

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid]
  {W : Set E0Y} {ψ : E0Y → M} {g : ℝ × ℝ → ℝ} {R : ℝ}

attribute [local instance] btzE0Structure in
/-- **The flat chart of `Reg M` read in an `𝔼₀`-morphism** `ψ`, near an off-axis point `x`: it is
`g •` the sector chart `chartMap x` of `𝔼₀`. This is `SpearSurgeryDatum.eventually_regChart`
for any `𝔼₀`-morphism on an open set, with the same proof. -/
theorem eventually_regChart_of_isE0Mor (hW : IsOpen W) (hψ : E0Spear.IsE0Mor ψ W) {x : E0}
    (hx : x.2 ≠ 0) (hxW : paperInY x ∈ W) (y : E0LM.e0RegM M)
    (hy : (y : M) = ψ (paperInY x)) :
    ∃ g : Causal.Flat.isom 2, ∀ᶠ w in 𝓝 x,
      ψ (paperInY w) ∈ (E0LM.regChartM y).source ∧
        E0LM.regChartM y (ψ (paperInY w)) = g • E0.chartMap x w := by
  set q := paperInY x with hqdef
  set u : BTZE0 := E0.toPaper.symm x with hudef
  have hqu : q = Sum.inr u := paperInY_apply x
  have hus : E0.toPaper u ∈ E0.sector x := by
    rw [hudef, Homeomorph.apply_symm_apply]; exact E0.mem_sector_self hx
  have hureg : u ∈ Reg (Causal.Flat.isom 2) (Causal.Minkowski 2) BTZE0 :=
    (E0.mem_reg_iff_toPaper u).2 (E0.not_mem_axis_of_mem_sector hus)
  obtain ⟨c'', hc'', hu''⟩ := mem_support.1 hureg
  obtain ⟨g3, hg3⟩ := surgery_aeChart_eventually_chartMap hc'' hu'' hx hus
  set c₂ := e0Inr.symm.trans c'' with hc₂def
  have hc₂ : c₂ ∈ e0Atlas := e0InrChart_mem_e0Atlas hc''
  have hqc₂ : q ∈ c₂.source := mem_e0InrChart_source.2 ⟨u, hu'', hqu⟩
  -- `ψ` is locally a groupoid element at `q`
  obtain ⟨hψc, t, ht, hteq, hqt⟩ : ContinuousWithinAt ψ W q ∧ ∃ t ∈ e0Groupoid,
      EqOn (chartAt E0Y (ψ q) ∘ ψ ∘ (chartAt E0Y q).symm) t
        ((chartAt E0Y q).symm ⁻¹' W ∩ t.source) ∧ chartAt E0Y q q ∈ t.source := by
    obtain ⟨h1, h2⟩ := hψ q hxW
    exact ⟨h1, h2 (by simpa using hxW)⟩
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply,
    preimage_id_eq, id_eq, comp_id] at hteq hqt
  rw [← hy] at hteq
  set em := chartAt E0Y (y : M) with hem
  set R := E0LM.regAtlasChart y with hR
  have htq : t q = em y := by rw [← hteq ⟨hxW, hqt⟩]; simp [hy]
  have hRsrc : t q ∈ R.source := by rw [htq]; exact E0LM.mem_regAtlasChart_source y
  have hvsrc : c₂ q ∈ (c₂.symm.trans (t.trans R)).source := by
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source, c₂.left_inv hqc₂]
    exact ⟨c₂.map_source hqc₂, hqt, hRsrc⟩
  obtain ⟨g4, hg4⟩ := E0LM.e0_flat_transition_aux ht hc₂ (E0LM.regAtlasChart_mem y) _ hvsrc
  have hpc : ContinuousAt (fun w : E0 => paperInY w) x :=
    paperInY.continuousAt (by rw [paperInY_source]; trivial)
  have hψq : ContinuousAt ψ q := hψc.continuousAt (hW.mem_nhds hxW)
  -- the eventual facts near `x`
  have hE1 : ∀ᶠ w in 𝓝 x, paperInY w ∈ t.source ∩ W :=
    hpc.preimage_mem_nhds ((t.open_source.inter hW).mem_nhds ⟨hqt, hxW⟩)
  have hE2 : ∀ᶠ w in 𝓝 x, paperInY w ∈ c₂.source :=
    hpc.preimage_mem_nhds (c₂.open_source.mem_nhds hqc₂)
  have hE3 : ∀ᶠ w in 𝓝 x, (c₂.symm.trans (t.trans R)) (c₂ (paperInY w)) =
      g4 • c₂ (paperInY w) :=
    (ContinuousAt.comp (g := c₂) (f := fun w : E0 => paperInY w) (c₂.continuousAt hqc₂)
      hpc).eventually hg4
  have hE4 : ∀ᶠ w in 𝓝 x, c'' (E0.toPaper.symm w) = g3 • E0.chartMap x (E0.toPaper (E0.toPaper.symm w)) :=
    E0.toPaper.symm.continuous.continuousAt.eventually hg3
  have hE5 : ∀ᶠ w in 𝓝 x, t (paperInY w) ∈ R.source :=
    (ContinuousAt.comp (g := t) (f := fun w : E0 => paperInY w) (t.continuousAt hqt)
      hpc).preimage_mem_nhds (R.open_source.mem_nhds hRsrc)
  have hE6 : ∀ᶠ w in 𝓝 x, ψ (paperInY w) ∈ em.source :=
    (ContinuousAt.comp (g := ψ) (f := fun w : E0 => paperInY w) hψq
      hpc).preimage_mem_nhds (em.open_source.mem_nhds (by
      show ψ q ∈ em.source; rw [← hy]; exact mem_chart_source E0Y (y : M)))
  refine ⟨g4 * g3, ?_⟩
  filter_upwards [hE1, hE2, hE3, hE4, hE5, hE6] with w h1 h2 h3 h4 h5 h6
  have hψt : em (ψ (paperInY w)) = t (paperInY w) := hteq ⟨h1.2, h1.1⟩
  refine ⟨?_, ?_⟩
  · rw [E0LM.regChartM, OpenPartialHomeomorph.trans_source]
    exact ⟨h6, show em _ ∈ R.source by rw [hψt]; exact h5⟩
  show R (em (ψ (paperInY w))) = _
  rw [hψt]
  simp only [OpenPartialHomeomorph.coe_trans, comp_apply, c₂.left_inv h2] at h3
  rw [h3, mul_smul]
  congr 1
  rw [Homeomorph.apply_symm_apply] at h4
  rw [← h4]
  simp [c₂, paperInY_apply]

/-- An `𝔼₀`-morphism on an open set sends an off-axis point to `Reg M`. -/
theorem mem_e0RegM_of_isE0Mor (hW : IsOpen W) (hψ : E0Spear.IsE0Mor ψ W) {x : E0}
    (hx : 0 < rad x) (hxW : paperInY x ∈ W) : ψ (paperInY x) ∈ E0LM.e0RegM M := by
  have h : ψ (paperInY x) ∈ E0CBG.S0 M ↔ rad x = 0 := by
    rw [← SpearSurgeryDatum.paperInY_mem_e0SingY_iff,
      ← Causal.CBG.mem_chartedSing_iff_of_liftPropOn e0_sing_mem hW hψ hxW le_rfl]
    show chartAt E0Y (paperInY x) (paperInY x) ∈ e0SingY 0 ↔ _
    rw [chartAt_self_eq]
    rfl
  exact fun h' => hx.ne' (h.1 h')

/-- The point of the graph of `g` over the strip point `(r, θ)`: `(g(r, θ), r e^{iθ})`. -/
noncomputable def stripPt (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : E0 :=
  (g p, (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))

theorem rad_stripPt {p : ℝ × ℝ} (hp : 0 ≤ p.1) : rad (stripPt g p) = p.1 :=
  E0TraceDev.norm_polar hp p.2

theorem stripPt_mem_graphSet (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) {p : ℝ × ℝ}
    (hp : p ∈ stripSet R) : stripPt g p ∈ graphSet g R := by
  have hr : rad (stripPt g p) = p.1 := rad_stripPt hp.1.le
  refine ⟨by rw [hr]; exact hp.1, by rw [hr]; exact hp.2, ?_⟩
  have hP : Polar (stripPt g p) p.2 := by unfold Polar; rw [hr]; rfl
  rw [← heightAt_eq_height hper hP (by rw [hr]; exact hp.1), heightAt, hr]
  exact sub_self _

/-- A point of the graph is the point over each strip point with its `r e^{iθ}`. -/
theorem stripPt_eq_of_mem_graphSet (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) {x : E0}
    (hx : x ∈ graphSet g R) {p : ℝ × ℝ} (hp : 0 < p.1)
    (h : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) = x.2) :
    p ∈ stripSet R ∧ stripPt g p = x := by
  have hr : rad x = p.1 := by rw [rad, ← h]; exact E0TraceDev.norm_polar hp.le p.2
  refine ⟨⟨hp, hr ▸ hx.2.1⟩, Prod.ext ?_ h⟩
  have hP : Polar x p.2 := by unfold Polar; rw [hr, h]
  have := heightAt_eq_height hper hP hx.1
  rw [hx.2.2, heightAt, hr] at this
  show g p = x.1
  have e : g (p.1, p.2) = g p := rfl
  linarith

theorem continuousOn_stripPt (hg : ContinuousOn g (stripSet R)) :
    ContinuousOn (stripPt g) (stripSet R) :=
  hg.prodMk (by fun_prop)

/-- Two strip points with the same `r e^{iθ}` differ by a multiple of `2π` in the angle. -/
theorem exists_int_of_polar_eq {p q : ℝ × ℝ} (hp : 0 < p.1) (hq : 0 < q.1)
    (h : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) =
      (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I)) :
    ∃ k : ℤ, q = (p.1, p.2 + k * (2 * π)) := by
  have hr : p.1 = q.1 := by
    have := congrArg norm h
    rwa [E0TraceDev.norm_polar hp.le, E0TraceDev.norm_polar hq.le] at this
  set x : E0 := ((0 : ℝ), (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) with hx
  have hrx : rad x = p.1 := E0TraceDev.norm_polar hp.le p.2
  have hP : Polar x p.2 := by unfold Polar; rw [hrx]
  have hQ : Polar x q.2 := by unfold Polar; rw [hrx]; exact h.trans (by rw [hr])
  obtain ⟨k, hk⟩ := hP.eq_add_int hQ (by rw [hrx]; exact hp)
  exact ⟨k, Prod.ext hr.symm (by rw [hk]; show _ = _ + _; ring)⟩

/-- The hypotheses of the covering: `ψ` an injective `𝔼₀`-morphism on an open `W` that contains
the graph of `g` over `{0 < r ≤ R}`, `g` `2π`-periodic and continuous on the strip. -/
structure IsGraphChart (W : Set E0Y) (ψ : E0Y → M) (g : ℝ × ℝ → ℝ) (R : ℝ) : Prop where
  isOpen : IsOpen W
  mor : E0Spear.IsE0Mor ψ W
  inj : InjOn ψ W
  sub : paperInY '' graphSet g R ⊆ W
  periodic : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)
  cont : ContinuousOn g (stripSet R)

omit [HasGroupoid M e0Groupoid] in
theorem IsGraphChart.mem_W (h : IsGraphChart W ψ g R) (q : Strip R) :
    paperInY (stripPt g q.1) ∈ W :=
  h.sub ⟨_, stripPt_mem_graphSet h.periodic q.2, rfl⟩

variable [T2Space M] [ConnectedSpace M]

variable (M) in
/-- The graph `Σ*` read in `M` through `ψ`, as a subset of the flat manifold `Reg M`. -/
abbrev sigmaIn (ψ : E0Y → M) (g : ℝ × ℝ → ℝ) (R : ℝ) : Set (e0RegMFlat M) :=
  regSet M (ψ '' (paperInY '' graphSet g R))

/-- **The covering** `(0, R] × ℝ → Σ*`, `(r, θ) ↦ ψ(g(r, θ), r e^{iθ})`. -/
noncomputable def toSigma (h : IsGraphChart W ψ g R) (q : Strip R) : sigmaIn M ψ g R :=
  ⟨(show e0RegMFlat M from (⟨ψ (paperInY (stripPt g q.1)),
      mem_e0RegM_of_isE0Mor h.isOpen h.mor (stripPt_mem_graphSet h.periodic q.2).1 (h.mem_W q)⟩ :
      E0LM.e0RegM M)),
    ⟨_, ⟨_, stripPt_mem_graphSet h.periodic q.2, rfl⟩, rfl⟩⟩

theorem regVal_toSigma (h : IsGraphChart W ψ g R) (q : Strip R) :
    regVal M (toSigma h q : e0RegMFlat M) = ψ (paperInY (stripPt g q.1)) := rfl

theorem sigma_ext {ψ : E0Y → M} {a b : sigmaIn M ψ g R}
    (h : regVal M (a : e0RegMFlat M) = regVal M (b : e0RegMFlat M)) : a = b :=
  Subtype.ext (Subtype.ext h)

theorem continuous_toSigma (h : IsGraphChart W ψ g R) : Continuous (toSigma h) := by
  have hψc : ContinuousOn ψ W := fun x hx => (h.mor x hx).continuousWithinAt
  have h1 : Continuous fun q : Strip R => ψ (paperInY (stripPt g q.1)) :=
    hψc.comp_continuous (E0Spear.continuous_paperInY.comp
      ((continuousOn_stripPt h.cont).comp_continuous continuous_subtype_val fun q => q.2))
      h.mem_W
  exact Continuous.subtype_mk (Continuous.subtype_mk h1 _) _

/-- Near each strip point the development of the graph is an isometry of `𝐌³` composed with the
chart system of `Σ*`. -/
theorem toSigma_local (h : IsGraphChart W ψ g R) (q : Strip R) :
    ∃ k : Causal.Flat.isom 2, ∀ᶠ q' in 𝓝 q, graphDev g R q' =
      k • Causal.Flat.chartSys 2 (sigmaIn M ψ g R) (toSigma h q) (toSigma h q') := by
  set x0 : E0 := stripPt g q.1 with hx0
  have hr0 : 0 < rad x0 := (stripPt_mem_graphSet h.periodic q.2).1
  have hy : x0.2 ≠ 0 := norm_pos_iff.1 hr0
  obtain ⟨k, hk⟩ := eventually_regChart_of_isE0Mor h.isOpen h.mor hy (h.mem_W q)
    (show E0LM.e0RegM M from (toSigma h q : e0RegMFlat M)) rfl
  have hc : Continuous fun q' : Strip R => stripPt g q'.1 :=
    (continuousOn_stripPt h.cont).comp_continuous continuous_subtype_val fun q => q.2
  refine ⟨BTZIsom.gShift 0 (q.1.2 - Complex.arg x0.2) * k⁻¹, ?_⟩
  have hθ : ∀ᶠ q' : Strip R in 𝓝 q, |q'.1.2 - q.1.2| < π := by
    refine (isOpen_lt ((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs
      continuous_const).mem_nhds ?_
    show |q.1.2 - q.1.2| < π
    rw [sub_self, abs_zero]; exact Real.pi_pos
  filter_upwards [hθ, hc.continuousAt.eventually hk] with q' h1 h2
  rw [E0TraceDev.graphDev_eq_shift_sectorChartY q.2.1 rfl hy q' h1]
  have e : Causal.Flat.chartSys 2 (sigmaIn M ψ g R) (toSigma h q) (toSigma h q') =
      E0LM.regChartM (show E0LM.e0RegM M from (toSigma h q : e0RegMFlat M))
        (ψ (paperInY (stripPt g q'.1))) := rfl
  rw [e, h2.2, mul_smul, inv_smul_smul, sectorChartY_paperInY, ← chartMap_eq]
  rfl

/-- **The covering keeps the length of every path.** -/
theorem pathLength_toSigma (h : IsGraphChart W ψ g R) {a b : Strip R} (γ : Path a b) :
    Causal.Flat.pathLength (fun (_ : Strip R) z => graphDev g R z) γ =
      Causal.Flat.pathLength (Causal.Flat.chartSys 2 (sigmaIn M ψ g R))
        (γ.map (continuous_toSigma h)) :=
  Causal.Flat.pathLength_pulled_eq_of_local _ _ (continuous_toSigma h) (toSigma_local h) γ

theorem regVal_mem {ψ : E0Y → M} (y : sigmaIn M ψ g R) :
    ∃ x ∈ graphSet g R, ψ (paperInY x) = regVal M (y : e0RegMFlat M) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := y.2
  exact ⟨x, hx, hx'⟩

/-- The coordinate `z = r e^{iθ}` on `Σ*`. -/
noncomputable def zCoord (W : Set E0Y) (ψ : E0Y → M) (y : sigmaIn M ψ g R) : ℂ :=
  (paperOfY (invFunOn ψ W (regVal M (y : e0RegMFlat M)))).2

theorem zCoord_of_eq (h : IsGraphChart W ψ g R) {y : sigmaIn M ψ g R} {x : E0}
    (hx : x ∈ graphSet g R) (hxy : ψ (paperInY x) = regVal M (y : e0RegMFlat M)) :
    zCoord W ψ y = x.2 := by
  rw [zCoord, ← hxy, h.inj.leftInvOn_invFunOn (h.sub ⟨x, hx, rfl⟩), E0Spear.paperOfY_paperInY]

theorem continuous_zCoord (h : IsGraphChart W ψ g R) :
    Continuous (zCoord W ψ : sigmaIn M ψ g R → ℂ) := by
  have hmor : E0Spear.IsE0Mor (invFunOn ψ W) (ψ '' W) :=
    Causal.CBG.liftPropOn_invFunOn h.isOpen h.mor h.inj
  have hVo : IsOpen (ψ '' W) :=
    (E0Spear.isEMorphismOn_of_isE0Mor (W := ⟨W, h.isOpen⟩) h.mor).isOpen_image
      ⟨W, h.isOpen⟩ le_rfl
  have hv : Continuous fun y : sigmaIn M ψ g R => regVal M (y : e0RegMFlat M) :=
    (continuous_subtype_val (p := fun x => x ∈ E0LM.e0RegM M)).comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun y => ?_
  obtain ⟨x, hx, hxy⟩ := regVal_mem y
  have hyV : regVal M (y : e0RegMFlat M) ∈ ψ '' W := ⟨_, h.sub ⟨x, hx, rfl⟩, hxy⟩
  have h1 : ContinuousAt (fun y : sigmaIn M ψ g R => invFunOn ψ W (regVal M (y : e0RegMFlat M))) y :=
    ((hmor _ hyV).continuousWithinAt.continuousAt (hVo.mem_nhds hyV)).comp
      (f := fun y : sigmaIn M ψ g R => regVal M (y : e0RegMFlat M)) hv.continuousAt
  have e : invFunOn ψ W (regVal M (y : e0RegMFlat M)) = paperInY x := by
    rw [← hxy]; exact h.inj.leftInvOn_invFunOn (h.sub ⟨x, hx, rfl⟩)
  have h2 : ContinuousAt paperOfY (invFunOn ψ W (regVal M (y : e0RegMFlat M))) :=
    paperOfY.continuousAt (by rw [e, paperOfY_source]; exact ⟨_, rfl⟩)
  exact continuous_snd.continuousAt.comp (ContinuousAt.comp (g := paperOfY)
    (f := fun y : sigmaIn M ψ g R => invFunOn ψ W (regVal M (y : e0RegMFlat M))) h2 h1)

theorem zCoord_toSigma (h : IsGraphChart W ψ g R) (q : Strip R) :
    zCoord W ψ (toSigma h q) = (q.1.1 : ℂ) * Complex.exp ((q.1.2 : ℂ) * Complex.I) :=
  zCoord_of_eq h (stripPt_mem_graphSet h.periodic q.2) rfl

/-- A point of `Σ*` with `z = r e^{iθ}`, `r > 0`, is the image of `(r, θ)`. -/
theorem toSigma_eq (h : IsGraphChart W ψ g R) (y : sigmaIn M ψ g R) {p : ℝ × ℝ} (hp : 0 < p.1)
    (hy : zCoord W ψ y = (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) :
    ∃ hs : p ∈ stripSet R, toSigma h ⟨p, hs⟩ = y := by
  obtain ⟨x, hx, hxy⟩ := regVal_mem y
  obtain ⟨hs, he⟩ := stripPt_eq_of_mem_graphSet h.periodic hx hp
    (by rw [← hy, zCoord_of_eq h hx hxy])
  refine ⟨hs, sigma_ext ?_⟩
  rw [regVal_toSigma, he, hxy]

theorem zCoord_ne_zero (h : IsGraphChart W ψ g R) (y : sigmaIn M ψ g R) : zCoord W ψ y ≠ 0 := by
  obtain ⟨x, hx, hxy⟩ := regVal_mem y
  rw [zCoord_of_eq h hx hxy]
  exact norm_pos_iff.1 hx.1

theorem polar_exp (w : ℂ) : ((Real.exp w.re : ℝ) : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I) =
    Complex.exp w := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem surjective_toSigma (h : IsGraphChart W ψ g R) :
    Surjective (toSigma h : Strip R → sigmaIn M ψ g R) := by
  intro y
  obtain ⟨hs, he⟩ := toSigma_eq h y (p := (Real.exp (Complex.log (zCoord W ψ y)).re,
    (Complex.log (zCoord W ψ y)).im)) (Real.exp_pos _)
    (by rw [polar_exp, Complex.exp_log (zCoord_ne_zero h y)])
  exact ⟨_, he⟩

/-- **The paths of `Σ*` lift to the strip** (through `ℂ → ℂ ∖ {0}`, `w ↦ e^w`). -/
theorem exists_lift_toSigma (h : IsGraphChart W ψ g R) {a : Strip R} {s : sigmaIn M ψ g R}
    (γ : Path (toSigma h a) s) :
    ∃ (b : Strip R) (c : Path a b), toSigma h b = s ∧ ∀ t, toSigma h (c t) = γ t := by
  set ζ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨zCoord W ψ (γ t), zCoord_ne_zero h _⟩,
      ((continuous_zCoord h).comp γ.continuous).subtype_mk _⟩ with hζ
  set w0 : ℂ := ⟨Real.log a.1.1, a.1.2⟩ with hw0
  have ha : (Real.exp w0.re, w0.im) = a.1 := Prod.ext (Real.exp_log a.2.1) rfl
  obtain ⟨Γ, hΓ, hΓ0⟩ := Complex.isCoveringMap_exp.exists_path_lifts ζ w0 (by
    refine Subtype.ext ?_
    show zCoord W ψ (γ 0) = Complex.exp w0
    rw [γ.source, zCoord_toSigma, ← polar_exp w0]
    have h1 := congrArg Prod.fst ha
    have h2 := congrArg Prod.snd ha
    simp only at h1 h2
    rw [h1, h2])
  have hΓt : ∀ t, zCoord W ψ (γ t) =
      ((Real.exp (Γ t).re : ℝ) : ℂ) * Complex.exp (((Γ t).im : ℂ) * Complex.I) := fun t => by
    rw [polar_exp]
    exact (congrArg Subtype.val (congrFun hΓ t)).symm
  have hc := fun t => toSigma_eq h (γ t) (p := (Real.exp (Γ t).re, (Γ t).im)) (Real.exp_pos _)
    (hΓt t)
  choose hs hc using hc
  refine ⟨⟨_, hs 1⟩, ⟨⟨fun t => ⟨_, hs t⟩, ?_⟩, Subtype.ext ?_, rfl⟩, ?_, hc⟩
  · exact Continuous.subtype_mk ((Real.continuous_exp.comp (Complex.continuous_re.comp Γ.2)).prodMk
      (Complex.continuous_im.comp Γ.2)) _
  · show (Real.exp (Γ 0).re, (Γ 0).im) = a.1
    rw [hΓ0]; exact ha
  · rw [hc 1, γ.target]

/-! #### The covering for the two length spaces -/

/-- The covering, between the length spaces. -/
noncomputable def toSigmaLen (h : IsGraphChart W ψ g R)
    (x : Causal.Flat.PulledLength (graphDev g R)) :
    Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R) :=
  Causal.Flat.InducedLengthSpace.toSubtype.symm
    (toSigma h (Causal.Flat.PulledLength.toSpace (graphDev g R) x))

theorem surjective_toSigmaLen (h : IsGraphChart W ψ g R) :
    Surjective (toSigmaLen h : _ → Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) := fun y =>
  let ⟨b, hb⟩ := surjective_toSigma h (Causal.Flat.InducedLengthSpace.toSubtype y)
  ⟨(Causal.Flat.PulledLength.toSpace (graphDev g R)).symm b, hb⟩

theorem edist_toSigmaLen_le (h : IsGraphChart W ψ g R)
    (a b : Causal.Flat.PulledLength (graphDev g R)) :
    edist (toSigmaLen h a : Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) (toSigmaLen h b) ≤
      edist a b := by
  refine le_iInf fun γ => ?_
  rw [pathLength_toSigma h γ]
  exact iInf_le _ (γ.map (continuous_toSigma h))

/-- **Short distances of `Σ*` lift.** -/
theorem exists_lift_edist_lt (h : IsGraphChart W ψ g R)
    (a : Causal.Flat.PulledLength (graphDev g R))
    (y : Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) (r : ENNReal)
    (hr : edist (toSigmaLen h a) y < r) :
    ∃ b, toSigmaLen h b = y ∧ edist a b < r := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hr
  obtain ⟨b, c, hb, hc⟩ := exists_lift_toSigma h γ
  refine ⟨(Causal.Flat.PulledLength.toSpace (graphDev g R)).symm b, hb, ?_⟩
  refine lt_of_le_of_lt (iInf_le _ c) ?_
  refine (pathLength_toSigma h c).trans_lt (lt_of_eq_of_lt (Causal.Flat.pathLength_congr_extend _ _ _ (funext fun t => ?_)) hγ)
  simp only [Path.extend, IccExtend, Path.map_coe]
  exact hc _

/-- The translation `θ ↦ θ + 2πk` of the strip. -/
noncomputable def stripShift (k : ℤ) (q : Strip R) : Strip R := ⟨(q.1.1, q.1.2 + k * (2 * π)), q.2⟩

theorem stripPt_shift (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (k : ℤ) (q : Strip R) :
    stripPt g (stripShift k q).1 = stripPt g q.1 := by
  refine Prod.ext (periodic_int hper k _ _) ?_
  show (_ : ℂ) * _ = _ * _
  congr 1
  show Complex.exp (((q.1.2 + k * (2 * π) : ℝ) : ℂ) * Complex.I) = _
  rw [show ((q.1.2 + k * (2 * π) : ℝ) : ℂ) * Complex.I =
    (q.1.2 : ℂ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem toSigma_shift (h : IsGraphChart W ψ g R) (k : ℤ) (q : Strip R) :
    toSigma h (stripShift k q) = toSigma h q :=
  sigma_ext (by rw [regVal_toSigma, regVal_toSigma, stripPt_shift h.periodic])

/-- Two points of the strip over the same point of `Σ*` differ by a translation. -/
theorem exists_shift_of_toSigma_eq (h : IsGraphChart W ψ g R) {a b : Strip R}
    (hab : toSigma h a = toSigma h b) : ∃ k : ℤ, b = stripShift k a := by
  have h1 := congrArg (zCoord W ψ) hab
  rw [zCoord_toSigma, zCoord_toSigma] at h1
  obtain ⟨k, hk⟩ := exists_int_of_polar_eq a.2.1 b.2.1 h1
  exact ⟨k, Subtype.ext hk⟩

/-- **The translations are isometries of the pulled length** (seen from above: `≤`). -/
theorem edist_shift_le (h : IsGraphChart W ψ g R) (k : ℤ) (a b : Strip R) :
    edist ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm (stripShift k a))
        ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm (stripShift k b)) ≤
      edist ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm a)
        ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm b) := by
  refine le_iInf fun γ => ?_
  have hc : Continuous (stripShift k : Strip R → Strip R) :=
    Continuous.subtype_mk (by fun_prop) _
  refine (iInf_le _ ((show Path a b from γ).map hc)).trans_eq ?_
  refine (pathLength_toSigma h _).trans (Eq.trans ?_
    (pathLength_toSigma h (show Path a b from γ)).symm)
  refine Causal.Flat.pathLength_congr_extend _ _ _ (funext fun t => ?_)
  simp only [Path.extend, IccExtend, Path.map_coe]
  exact toSigma_shift h k _

/-- **The fibres are uniformly separated**, when the pulled length refines the topology of the
strip. -/
theorem exists_separated (h : IsGraphChart W ψ g R)
    (hTop : Continuous ⇑(Causal.Flat.PulledLength.toSpace (graphDev g R)))
    (y : Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) :
    ∃ ε > 0, ∀ a b, toSigmaLen h a = y → toSigmaLen h b = y → edist a b < ε → a = b := by
  obtain ⟨b0, hb0⟩ := surjective_toSigmaLen h y
  set p0 : Strip R := Causal.Flat.PulledLength.toSpace (graphDev g R) b0
  have hO : {q : Strip R | |q.1.2 - p0.1.2| < 2 * π} ∈ 𝓝 p0 := by
    refine (isOpen_lt ((continuous_snd.comp continuous_subtype_val).sub continuous_const).abs
      continuous_const).mem_nhds ?_
    show |p0.1.2 - p0.1.2| < 2 * π
    rw [sub_self, abs_zero]; positivity
  obtain ⟨ε, hε, hb⟩ := EMetric.mem_nhds_iff.1 (hTop.continuousAt.preimage_mem_nhds hO)
  refine ⟨ε, hε, fun a b ha hb' hab => ?_⟩
  obtain ⟨k, hk⟩ := exists_shift_of_toSigma_eq h (a := Causal.Flat.PulledLength.toSpace _ a)
    (b := p0) (ha.trans hb0.symm)
  obtain ⟨l, hl⟩ := exists_shift_of_toSigma_eq h (a := Causal.Flat.PulledLength.toSpace _ a)
    (b := Causal.Flat.PulledLength.toSpace _ b) (ha.trans hb'.symm)
  have h1 := (edist_shift_le h k (Causal.Flat.PulledLength.toSpace _ a)
    (Causal.Flat.PulledLength.toSpace _ b)).trans_lt hab
  rw [← hk] at h1
  have h2 : |(stripShift k (Causal.Flat.PulledLength.toSpace _ b)).1.2 - p0.1.2| < 2 * π :=
    hb (show edist _ _ < ε by rw [edist_comm]; exact h1)
  rw [hk, hl] at h2
  have h3 : ((Causal.Flat.PulledLength.toSpace (graphDev g R) a).1.2 + l * (2 * π) + k * (2 * π)) -
      ((Causal.Flat.PulledLength.toSpace (graphDev g R) a).1.2 + k * (2 * π)) = l * (2 * π) := by
    ring
  have h4 : |(l : ℝ) * (2 * π)| < 2 * π := by rw [← h3]; exact h2
  have hpi : 0 < 2 * π := by positivity
  rw [abs_mul, abs_of_pos hpi, mul_lt_iff_lt_one_left hpi] at h4
  have hl0 : l = 0 := by
    have : |l| < 1 := by exact_mod_cast h4
    exact Int.abs_lt_one_iff.1 this
  refine Eq.symm (hl.trans (Subtype.ext (Prod.ext rfl ?_)))
  show _ + _ = _
  rw [hl0]; simp only [Int.cast_zero, zero_mul, add_zero]; rfl

/-- **Completeness of the strip gives completeness of `Σ*`**, for every continuous `g`. -/
theorem completeSpace_sigma_of_strip (h : IsGraphChart W ψ g R)
    (hc : CompleteSpace (Causal.Flat.PulledLength (graphDev g R))) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) :=
  completeSpace_of_lift (edist_toSigmaLen_le h) (surjective_toSigmaLen h)
    (exists_lift_edist_lt h) hc

/-- **Completeness of `Σ*` gives completeness of the strip**, when the pulled length refines the
topology of the strip. -/
theorem completeSpace_strip_of_sigma (h : IsGraphChart W ψ g R)
    (hTop : Continuous ⇑(Causal.Flat.PulledLength.toSpace (graphDev g R)))
    (hc : CompleteSpace (Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R))) :
    CompleteSpace (Causal.Flat.PulledLength (graphDev g R)) :=
  completeSpace_of_lift_of_separated (edist_toSigmaLen_le h) (exists_lift_edist_lt h)
    (exists_separated h hTop) hc

/-- The induced length of `Σ*` refines its topology when the pulled length refines that of the
strip. -/
theorem continuous_toSubtype_sigma (h : IsGraphChart W ψ g R)
    (hTop : Continuous ⇑(Causal.Flat.PulledLength.toSpace (graphDev g R))) :
    Continuous fun x : Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R) =>
      Causal.Flat.InducedLengthSpace.toSubtype x := by
  refine continuous_iff_continuousAt.2 fun y U hU => ?_
  obtain ⟨b0, rfl⟩ := surjective_toSigmaLen h y
  have h1 : (fun a => toSigma h (Causal.Flat.PulledLength.toSpace (graphDev g R) a)) ⁻¹' U ∈
      𝓝 b0 := ((continuous_toSigma h).comp hTop).continuousAt.preimage_mem_nhds hU
  obtain ⟨ε, hε, hb⟩ := EMetric.mem_nhds_iff.1 h1
  refine mem_map.2 (EMetric.mem_nhds_iff.2 ⟨ε, hε, fun z hz => ?_⟩)
  obtain ⟨b, rfl, hb'⟩ := exists_lift_edist_lt h b0 z ε (by rw [edist_comm]; exact hz)
  exact hb (show edist _ _ < ε by rw [edist_comm]; exact hb')

/-! #### `𝔼₀` itself -/

omit [HasGroupoid M e0Groupoid] [T2Space M] [ConnectedSpace M] in
theorem isGraphChart_mk (hW : IsOpen W) (hψ : E0Spear.IsE0Mor ψ W) (hinj : InjOn ψ W)
    (hgW : paperInY '' graphSet g R ⊆ W) (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    (hc : ContinuousOn g (stripSet R)) : IsGraphChart W ψ g R := ⟨hW, hψ, hinj, hgW, hper, hc⟩

end Cover

/-- `𝔼₀` as an `𝔼₀`-manifold: the open summand of the model space `E0Y`. -/
def e0Open : TopologicalSpace.Opens E0Y := ⟨range (Sum.inr : BTZE0 → E0Y), isOpen_range_inr⟩

instance : ConnectedSpace e0Open := by
  haveI : ConnectedSpace BTZE0 := toPaper.symm.surjective.connectedSpace toPaper.symm.continuous
  exact isConnected_iff_connectedSpace.1
    (isConnected_range (f := (Sum.inr : BTZE0 → E0Y)) continuous_inr)

/-- The graph `Σ*` itself, in `𝔼₀`. -/
def graphE0 (g : ℝ × ℝ → ℝ) (R : ℝ) : Set e0Open := {y | (y : E0Y) ∈ paperInY '' graphSet g R}

/-- `𝔼₀` is covered by one chart, the inverse of the inclusion in `E0Y`. -/
theorem exists_isGraphChart_e0Open {g : ℝ × ℝ → ℝ} {R : ℝ}
    (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ)) (hc : ContinuousOn g (stripSet R)) :
    ∃ (W : Set E0Y) (ψ : E0Y → e0Open), IsGraphChart W ψ g R ∧
      ψ '' (paperInY '' graphSet g R) = graphE0 g R := by
  have hinj : InjOn (Subtype.val : e0Open → E0Y) univ := Subtype.val_injective.injOn
  have hval : E0Spear.IsE0Mor (Subtype.val : e0Open → E0Y) univ := E0Spear.isE0Mor_val e0Open
  have him : (Subtype.val : e0Open → E0Y) '' univ = e0Open := by simp
  have hmor := Causal.CBG.liftPropOn_invFunOn isOpen_univ hval hinj
  have hli : ∀ y : e0Open, invFunOn (Subtype.val : e0Open → E0Y) univ (y : E0Y) = y := fun y =>
    hinj.leftInvOn_invFunOn (mem_univ y)
  have hmem : ∀ x : E0, paperInY x ∈ e0Open := fun x => ⟨toPaper.symm x, rfl⟩
  refine ⟨e0Open, invFunOn Subtype.val univ, ⟨e0Open.isOpen, him ▸ hmor, ?_, ?_, hper, hc⟩, ?_⟩
  · intro a ha b hb hab
    have := (hli ⟨a, ha⟩).symm.trans (hab.trans (hli ⟨b, hb⟩))
    exact congrArg Subtype.val this
  · rintro _ ⟨x, -, rfl⟩; exact hmem x
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hli ⟨_, hmem x⟩]
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [hxy]; exact hli y⟩

/-! ### §3 Functions that are `C¹` by pieces -/

/-- `g` is `C¹` by pieces over `D`: closed pieces `K i`, locally finite on `D`, on each of which `g`
is a function `f i` that is `C¹` near `K i ∩ D`. -/
structure IsPiecewiseC1 {ι : Type} (K : ι → Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → ℝ) (g : ℝ × ℝ → ℝ)
    (D : Set (ℝ × ℝ)) : Prop where
  closed : ∀ i, IsClosed (K i)
  cover : D ⊆ ⋃ i, K i
  locFinite : ∀ p ∈ D, ∃ U ∈ 𝓝 p, {i | (K i ∩ U).Nonempty}.Finite
  eqOn : ∀ i, EqOn g (f i) (K i ∩ D)
  contDiff : ∀ i, ∃ U, IsOpen U ∧ K i ∩ D ⊆ U ∧ ContDiffOn ℝ 1 (f i) U

/-- The graph is spacelike on each piece (`btzlem:surface_causal`). -/
def IsPiecewiseSpacelikeGraph (g : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  (∀ r θ, g (r, θ + 2 * π) = g (r, θ)) ∧
    ∃ (ι : Type) (K : ι → Set (ℝ × ℝ)) (f : ι → ℝ × ℝ → ℝ), IsPiecewiseC1 K f g D ∧
      ∀ i, ∀ p ∈ K i ∩ D, 0 < spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1

section Piecewise

variable {ι : Type} {K : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ}
  {D : Set (ℝ × ℝ)} {R : ℝ}

/-- Near a point of `D` only finitely many pieces occur, and all contain the point. -/
theorem IsPiecewiseC1.exists_near (hg : IsPiecewiseC1 K f g D) {p : ℝ × ℝ} (hp : p ∈ D) :
    ∃ S : Set ι, S.Finite ∧ (∀ i ∈ S, p ∈ K i) ∧ ∀ᶠ q in 𝓝 p, ∀ i, q ∈ K i → i ∈ S := by
  obtain ⟨U, hU, hfin⟩ := hg.locFinite p hp
  refine ⟨{i | (K i ∩ U).Nonempty} ∩ {i | p ∈ K i}, hfin.inter_of_left _, fun i hi => hi.2, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, ∀ i ∈ {i | (K i ∩ U).Nonempty}, p ∉ K i → q ∉ K i := by
    refine (eventually_all_finite hfin).2 fun i _ => ?_
    by_cases hpi : p ∈ K i
    · exact Eventually.of_forall fun q h => absurd hpi h
    · filter_upwards [(hg.closed i).isOpen_compl.mem_nhds hpi] with q hq _ using hq
  filter_upwards [h1, hU] with q h1 hqU i hi
  have hi' : i ∈ {i | (K i ∩ U).Nonempty} := ⟨q, hi, hqU⟩
  exact ⟨hi', by_contra fun hn => h1 i hi' hn hi⟩

/-- A curve that tends to `p ∈ D` inside `D` is frequently in one piece, which contains `p`. -/
theorem IsPiecewiseC1.exists_frequently (hg : IsPiecewiseC1 K f g D) {c : ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {l : Filter ℝ} [l.NeBot] (hl : Tendsto c l (𝓝 p)) (hD : ∀ᶠ s in l, c s ∈ D) (hp : p ∈ D) :
    ∃ i, p ∈ K i ∧ ∃ᶠ s in l, c s ∈ K i ∩ D := by
  obtain ⟨S, hS, hSp, hev⟩ := hg.exists_near hp
  have h : ∀ᶠ s in l, ∃ i ∈ S, c s ∈ K i ∩ D := by
    filter_upwards [hl.eventually hev, hD] with s h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hg.cover h2)
    exact ⟨i, h1 i hi, hi, h2⟩
  obtain ⟨i, hi, hf⟩ := (frequently_exists_finite hS).1 h.frequently
  exact ⟨i, hSp i hi, hf⟩

theorem IsPiecewiseC1.continuousOn (hg : IsPiecewiseC1 K f g D) : ContinuousOn g D := by
  intro p hp
  obtain ⟨S, hS, hSp, hev⟩ := hg.exists_near hp
  have h1 : 𝓝[D] p ≤ 𝓝[⋃ i ∈ S, K i ∩ D] p := by
    refine nhdsWithin_le_iff.2 ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev, self_mem_nhdsWithin] with q h1 h2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hg.cover h2)
    exact mem_biUnion (h1 i hi) ⟨hi, h2⟩
  refine Tendsto.mono_left ?_ h1
  rw [nhdsWithin_biUnion hS]
  refine tendsto_iSup.2 fun i => tendsto_iSup.2 fun hi => ?_
  obtain ⟨U, hU, hKU, hf⟩ := hg.contDiff i
  have hpK : p ∈ K i ∩ D := ⟨hSp i hi, hp⟩
  have h2 : ContinuousWithinAt (f i) (K i ∩ D) p :=
    (hf.continuousOn.mono hKU) p hpK
  exact h2.congr (fun q hq => hg.eqOn i hq) (hg.eqOn i hpK)

theorem IsPiecewiseC1.hasFDerivAt (hg : IsPiecewiseC1 K f g D) {i : ι} {p : ℝ × ℝ}
    (hp : p ∈ K i ∩ D) : HasFDerivAt (f i) (fderiv ℝ (f i) p) p := by
  obtain ⟨U, hU, hKU, hf⟩ := hg.contDiff i
  exact ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hKU hp))).hasFDerivAt

theorem IsPiecewiseC1.continuousAt_fderiv (hg : IsPiecewiseC1 K f g D) {i : ι} {p : ℝ × ℝ}
    (hp : p ∈ K i ∩ D) : ContinuousAt (fderiv ℝ (f i)) p := by
  obtain ⟨U, hU, hKU, hf⟩ := hg.contDiff i
  exact (hf.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt (hU.mem_nhds (hKU hp))

/-- **The slope of `g` along a curve is frequently that of a piece**: at a point `t` where the
curve `c` has the derivative `v`, for a filter `l ≤ 𝓝[≠] t`, there is a piece `i` through `c t`
along which the slopes of `g ∘ c` at `t` agree, frequently, with those of `f i ∘ c`, which tend to
`D(f i)(c t) v`. -/
theorem IsPiecewiseC1.exists_slope (hg : IsPiecewiseC1 K f g D) {c : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ}
    (hc : HasDerivAt c v t) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] t)
    (hD : ∀ᶠ s in l, c s ∈ D) (ht : c t ∈ D) :
    ∃ i, c t ∈ K i ∧ (∃ᶠ s in l, slope (g ∘ c) t s = slope (f i ∘ c) t s) ∧
      Tendsto (slope (f i ∘ c) t) l (𝓝 (fderiv ℝ (f i) (c t) v)) := by
  obtain ⟨i, hi, hfr⟩ := hg.exists_frequently
    (hc.continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)) hD ht
  refine ⟨i, hi, hfr.mono fun s hs => ?_, ?_⟩
  · simp only [slope_def_field, comp_apply]
    rw [hg.eqOn i hs, hg.eqOn i ⟨hi, ht⟩]
  · exact (hasDerivAt_iff_tendsto_slope.1
      ((hg.hasFDerivAt ⟨hi, ht⟩).comp_hasDerivAt t hc)).mono_left hl

/-- **The mean value inequality by pieces**, along a segment of `D`. -/
theorem IsPiecewiseC1.sub_le_of_segment (hg : IsPiecewiseC1 K f g D) {a b : ℝ × ℝ}
    (hseg : segment ℝ a b ⊆ D) {B : ℝ}
    (hB : ∀ i, ∀ q ∈ segment ℝ a b, q ∈ K i → fderiv ℝ (f i) q (b - a) ≤ B) :
    g b - g a ≤ B := by
  set c : ℝ → ℝ × ℝ := fun s => a + s • (b - a) with hc
  have hcs : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ segment ℝ a b := fun s hs => by
    rw [segment_eq_image']; exact ⟨s, hs, rfl⟩
  have hcd : ∀ s, HasDerivAt c (b - a) s := fun s => by
    have := ((hasDerivAt_id s).smul_const (b - a)).const_add a
    simpa only [id, one_smul] using this
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun s => (hcd s).continuousAt
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := g ∘ c) (a := 0) (b := 1)
    (B := fun s => g a + s * B) (B' := fun _ => B)
    (hg.continuousOn.comp hcc.continuousOn fun s hs => hseg (hcs s hs)) (by simp [hc])
    (by fun_prop) (fun s _ => by
      have := (((hasDerivAt_id s).mul_const B).const_add (g a)).hasDerivWithinAt (s := Ici s)
      simpa using this)
    (fun s hs r hr => by
      have hev : ∀ᶠ z in 𝓝[>] s, c z ∈ D := by
        filter_upwards [Ioo_mem_nhdsGT hs.2] with z hz
        exact hseg (hcs z ⟨hs.1.trans hz.1.le, hz.2.le⟩)
      obtain ⟨i, hi, hfr, hlim⟩ := hg.exists_slope (hcd s)
        (l := 𝓝[>] s) (nhdsWithin_mono _ fun z hz => ne_of_gt hz) hev
        (hseg (hcs s ⟨hs.1, hs.2.le⟩))
      have h1 := hlim.eventually (gt_mem_nhds
        ((hB i _ (hcs s ⟨hs.1, hs.2.le⟩) hi).trans_lt hr))
      exact (hfr.and_eventually h1).mono fun z hz => by rw [hz.1]; exact hz.2)
    (right_mem_Icc.2 zero_le_one)
  have h1 : c 1 = b := by simp [hc]
  simp only [comp_apply, h1, one_mul] at key
  linarith

/-- **The increments of `g` near a point**: up to `ε ‖b − a‖` they are at most the value on `b − a` of the
derivative at `p` of one of the finitely many pieces through `p`. -/
theorem IsPiecewiseC1.exists_incr (hg : IsPiecewiseC1 K f g D) (hD : Convex ℝ D) {p : ℝ × ℝ}
    (hp : p ∈ D) : ∃ S : Set ι, S.Finite ∧ (∀ i ∈ S, p ∈ K i) ∧ ∀ ε > 0, ∃ ρ > 0,
      ∀ a ∈ Metric.ball p ρ ∩ D, ∀ b ∈ Metric.ball p ρ ∩ D, ∃ i ∈ S,
        g b - g a ≤ fderiv ℝ (f i) p (b - a) + ε * ‖b - a‖ := by
  obtain ⟨S, hS, hSp, hev⟩ := hg.exists_near hp
  refine ⟨S, hS, hSp, fun ε hε => ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, ∀ i ∈ S, dist (fderiv ℝ (f i) q) (fderiv ℝ (f i) p) < ε :=
    (eventually_all_finite hS).2 fun i hi =>
      Metric.tendsto_nhds.1 (hg.continuousAt_fderiv ⟨hSp i hi, hp⟩).tendsto ε hε
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and h1)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hg.cover hp)
    exact ⟨i, (hb p (Metric.mem_ball_self hρ)).1 i hi⟩
  refine ⟨ρ, hρ, fun a ha b hb' => ?_⟩
  obtain ⟨j, hj, hmax⟩ := Set.exists_max_image S (fun i => fderiv ℝ (f i) p (b - a)) hS hSne
  refine ⟨j, hj, hg.sub_le_of_segment (hD.segment_subset ha.2 hb'.2) fun i q hq hqi => ?_⟩
  obtain ⟨hq1, hq2⟩ := hb q ((convex_ball p ρ).segment_subset ha.1 hb'.1 hq)
  have hi := hq1 i hqi
  have h2 := (fderiv ℝ (f i) q - fderiv ℝ (f i) p).le_opNorm (b - a)
  rw [sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h2
  have h3 := (le_abs_self _).trans (h2.trans
    (mul_le_mul_of_nonneg_right (hq2 i hi).le (norm_nonneg _)))
  have h4 := hmax i hi
  linarith

/-- **A function that is `C¹` by pieces on a convex set is locally Lipschitz.** -/
theorem IsPiecewiseC1.locallyLipschitzOn (hg : IsPiecewiseC1 K f g D) (hD : Convex ℝ D) :
    LocallyLipschitzOn D g := by
  intro p hp
  obtain ⟨S, hS, hSp, h⟩ := hg.exists_incr hD hp
  obtain ⟨ρ, hρ, hb⟩ := h 1 one_pos
  obtain ⟨C, hC⟩ := (hS.image fun i => ‖fderiv ℝ (f i) p‖).bddAbove
  have hinc : ∀ a ∈ Metric.ball p ρ ∩ D, ∀ b ∈ Metric.ball p ρ ∩ D,
      g b - g a ≤ (max C 0 + 1) * dist b a := fun a ha b hb' => by
    obtain ⟨i, hi, h1⟩ := hb a ha b hb'
    have h2 := (le_abs_self _).trans ((fderiv ℝ (f i) p).le_opNorm (b - a))
    have h3 : ‖fderiv ℝ (f i) p‖ ≤ max C 0 := (hC ⟨i, hi, rfl⟩).trans (le_max_left _ _)
    have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (b - a))
    rw [dist_eq_norm]; linarith
  refine ⟨(max C 0 + 1).toNNReal, Metric.ball p ρ ∩ D,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hρ)) self_mem_nhdsWithin,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb' => ?_⟩
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, abs_le]
  have h1 := hinc a ha b hb'
  have h2 := hinc b hb' a ha
  rw [dist_comm] at h1
  constructor <;> linarith

end Piecewise

/-! ### §4 A graph spacelike by pieces is uniformly spacelike near each point -/

section Unif

variable {g : ℝ × ℝ → ℝ} {R : ℝ}

/-- **A chord of the graph, exactly**: with `V = a − b = (u, w)` and `r_m` the mean radius, the
square of the chord of the development is `−2 Δτ u + u² + r_m² w² − u² w²/4`. -/
theorem minkQ_graphDev_sub (a b : ℝ × ℝ) :
    Causal.Flat.minkQ (btzPaperDev (graphMap g a) - btzPaperDev (graphMap g b)) =
      -2 * (g a - g b) * (a.1 - b.1) + (a.1 - b.1) ^ 2 +
        ((a.1 + b.1) / 2) ^ 2 * (a.2 - b.2) ^ 2 - (a.1 - b.1) ^ 2 * (a.2 - b.2) ^ 2 / 4 := by
  rw [minkQ_btzPaperDev_sub, fst_btzPaperDev_sub]
  simp only [graphMap]
  ring

/-- A positive definite graph metric is at least `κ (u² + w²)`. -/
theorem exists_pos_le_graphQuad {gr gθ r : ℝ} (hr : 0 < r) (hδ : 0 < spacelikeDelta gr gθ r) :
    ∃ κ > 0, ∀ u w : ℝ, κ * (u ^ 2 + w ^ 2) ≤ graphQuad gr gθ r u w := by
  set δ := spacelikeDelta gr gθ r
  set b := gθ / r
  have hA : 0 < 1 + 2 * b ^ 2 / r ^ 2 := by positivity
  refine ⟨min (δ / (1 + 2 * b ^ 2 / r ^ 2)) (r ^ 2 / 2), lt_min (by positivity) (by positivity),
    fun u w => ?_⟩
  set κ := min (δ / (1 + 2 * b ^ 2 / r ^ 2)) (r ^ 2 / 2)
  have hκ0 : 0 ≤ κ := (lt_min (by positivity) (by positivity)).le
  have h1 : κ * (1 + 2 * b ^ 2 / r ^ 2) ≤ δ := (le_div_iff₀ hA).1 (min_le_left _ _)
  have h2 : κ * (2 / r ^ 2) ≤ 1 := by
    have : κ ≤ r ^ 2 / 2 := min_le_right _ _
    rw [mul_div_assoc', div_le_one (by positivity)]; linarith
  rw [graphQuad_eq hr.ne']
  set X := b * u - r * w
  have hw : w ^ 2 ≤ 2 * b ^ 2 / r ^ 2 * u ^ 2 + 2 / r ^ 2 * X ^ 2 := by
    have : r ^ 2 * w ^ 2 ≤ 2 * b ^ 2 * u ^ 2 + 2 * X ^ 2 := by
      have e : r * w = b * u - X := by simp only [X]; ring
      rw [← mul_pow, e]; nlinarith [sq_nonneg (b * u + X)]
    have e : 2 * b ^ 2 / r ^ 2 * u ^ 2 + 2 / r ^ 2 * X ^ 2 =
        (2 * b ^ 2 * u ^ 2 + 2 * X ^ 2) / r ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have h3 := mul_le_mul_of_nonneg_left hw hκ0
  have h4 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  have h5 := mul_le_mul_of_nonneg_right h2 (sq_nonneg X)
  show κ * (u ^ 2 + w ^ 2) ≤ δ * u ^ 2 + X ^ 2
  nlinarith

/-- The development of a locally Lipschitz graph is locally Lipschitz on the strip. -/
theorem exists_lipschitzOnWith_dev_nhds (hg : LocallyLipschitzOn (stripSet R) g) {p : ℝ × ℝ}
    (hp : p ∈ stripSet R) : ∃ (L : NNReal) (ρ : ℝ), 0 < ρ ∧
      LipschitzOnWith L (fun p => btzPaperDev (graphMap g p)) (Metric.ball p ρ ∩ stripSet R) := by
  obtain ⟨C, T, hT, hC⟩ := hg hp
  obtain ⟨C', T', hT', hC'⟩ := contDiff_btzPaperDev.locallyLipschitz (graphMap g p)
  have hG : LipschitzOnWith _ (graphMap g) T :=
    hC.prodMk (LipschitzWith.prod_fst.prodMk LipschitzWith.prod_snd).lipschitzOnWith
  have hGc : ContinuousWithinAt (graphMap g) (stripSet R) p :=
    (hg.continuousOn p hp).prodMk continuousWithinAt_id
  have h1 : T ∩ graphMap g ⁻¹' T' ∈ 𝓝[stripSet R] p := inter_mem hT (hGc hT')
  obtain ⟨ρ, hρ, hs⟩ := Metric.mem_nhdsWithin_iff.1 h1
  exact ⟨_, ρ, hρ, hC'.comp (hG.mono fun q hq => (hs hq).1) fun q hq => (hs hq).2⟩

/-- The arithmetic of `unifSpacelike_of_piecewise`. -/
theorem quad_low {κ N u w l G s t : ℝ} (hκ : 0 ≤ κ) (hu : u ^ 2 ≤ N ^ 2) (hw : w ^ 2 ≤ N ^ 2)
    (hN : N ^ 2 ≤ u ^ 2 + w ^ 2) (hN1 : N ^ 2 ≤ κ)
    (hk : -2 * l * u - κ / 4 * N ^ 2 ≤ -2 * G * u)
    (hq : κ * (u ^ 2 + w ^ 2) ≤ -2 * l * u + u ^ 2 + s * w ^ 2) (hs : -(κ / 4) ≤ t - s) :
    κ / 4 * N ^ 2 ≤ -2 * G * u + u ^ 2 + t * w ^ 2 - u ^ 2 * w ^ 2 / 4 := by
  have h1 : -(κ / 4) * N ^ 2 ≤ (t - s) * w ^ 2 := by
    have h3 := mul_le_mul_of_nonneg_right hs (sq_nonneg w)
    have h4 := mul_le_mul_of_nonneg_left hw hκ
    linarith
  have h2 : u ^ 2 * w ^ 2 / 4 ≤ κ / 4 * N ^ 2 := by
    have h3 := mul_le_mul hu hw (sq_nonneg w) (sq_nonneg N)
    have h4 := mul_le_mul_of_nonneg_right hN1 (sq_nonneg N)
    linarith
  have h3 := mul_le_mul_of_nonneg_left hN hκ
  linarith

/-- **A graph spacelike by pieces is uniformly spacelike near each point of the strip**, across the
creases and at the rim. The velocity of a chord is a mean of those of the pieces, and the square
`−2 ℓ u + u² + r² w²` of `(ℓ, u, w)` is affine in `ℓ`. -/
theorem unifSpacelike_of_piecewise (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    UnifSpacelike g R := by
  obtain ⟨-, ι, K, f, hgp, hδ⟩ := hg
  intro x
  have hr0 : 0 < x.1.1 := x.2.1
  obtain ⟨S, hS, hSp, hinc⟩ := hgp.exists_incr (convex_stripSet R) x.2
  have hκ : ∀ i : S, ∃ κ > 0, ∀ u w : ℝ, κ * (u ^ 2 + w ^ 2) ≤
      graphQuad (fderiv ℝ (f i) x.1 (1, 0)) (fderiv ℝ (f i) x.1 (0, 1)) x.1.1 u w := fun i =>
    exists_pos_le_graphQuad hr0 (hδ i _ ⟨hSp i i.2, x.2⟩)
  choose κ' hκ'0 hκ' using hκ
  haveI := hS.to_subtype
  obtain ⟨κ, hκ0, hκi⟩ := exists_pos_le_of_finite κ' hκ'0
  obtain ⟨ρ1, hρ1, hb1⟩ := hinc (κ / 8) (by positivity)
  obtain ⟨L, ρ2, hρ2, hL⟩ := exists_lipschitzOnWith_dev_nhds
    (hgp.locallyLipschitzOn (convex_stripSet R)) x.2
  have hr2 : ∀ᶠ q : ℝ × ℝ in 𝓝 (x.1.1, x.1.1), |((q.1 + q.2) / 2) ^ 2 - x.1.1 ^ 2| < κ / 4 := by
    have : ContinuousAt (fun q : ℝ × ℝ => |((q.1 + q.2) / 2) ^ 2 - x.1.1 ^ 2|) (x.1.1, x.1.1) :=
      by fun_prop
    refine this.eventually (gt_mem_nhds ?_)
    simp; positivity
  obtain ⟨ρ3, hρ3, hb3⟩ := Metric.eventually_nhds_iff_ball.1 hr2
  set ρ := min (min ρ1 ρ2) (min ρ3 (min (κ / 2) (1 / 2))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hρ1 hρ2) (lt_min hρ3 (lt_min (by positivity) (by positivity)))
  have hρ1' : ρ ≤ ρ1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2' : ρ ≤ ρ2 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ3' : ρ ≤ ρ3 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ κ / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ5 : ρ ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Subtype.val ⁻¹' Metric.ball x.1 ρ,
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ0),
    κ / (4 * (L ^ 2 + 1)), by positivity, fun a ha b hb => ?_⟩
  have hball : ∀ {ρ'}, ρ ≤ ρ' → ∀ q : Strip R, q.1 ∈ Metric.ball x.1 ρ →
      q.1 ∈ Metric.ball x.1 ρ' ∩ stripSet R := fun h q hq => ⟨Metric.ball_subset_ball h hq, q.2⟩
  set u := a.1.1 - b.1.1 with hu
  set w := a.1.2 - b.1.2 with hw
  set N := ‖a.1 - b.1‖ with hN
  have huN : |u| ≤ N := norm_fst_le (a.1 - b.1)
  have hwN : |w| ≤ N := norm_snd_le (a.1 - b.1)
  have hN0 : 0 ≤ N := norm_nonneg _
  have hNsq : N ^ 2 ≤ u ^ 2 + w ^ 2 := by
    rcases max_choice ‖(a.1 - b.1).1‖ ‖(a.1 - b.1).2‖ with h | h
    · have : N = |u| := by rw [hN, Prod.norm_def, h]; rfl
      rw [this, sq_abs]; nlinarith [sq_nonneg w]
    · have : N = |w| := by rw [hN, Prod.norm_def, h]; rfl
      rw [this, sq_abs]; nlinarith [sq_nonneg u]
  have hu2 : u ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huN 2
  have hw2 : w ^ 2 ≤ N ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hwN 2
  -- `−2 Δτ u ≥ −2 (L_i V) u − (κ/4) N²` for one piece `i`
  have hkey : ∃ i ∈ S, -2 * (fderiv ℝ (f i) x.1 (u, w)) * u - κ / 4 * N ^ 2 ≤
      -2 * (g a.1 - g b.1) * u := by
    rcases le_total 0 u with h0 | h0
    · obtain ⟨i, hi, h⟩ := hb1 b.1 (hball hρ1' b hb) a.1 (hball hρ1' a ha)
      refine ⟨i, hi, ?_⟩
      have h' : g a.1 - g b.1 ≤ fderiv ℝ (f i) x.1 (u, w) + κ / 8 * N := h
      rw [abs_of_nonneg h0] at huN
      have h1 := mul_le_mul_of_nonneg_right h' h0
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huN hN0) hκ0.le
      linarith
    · obtain ⟨i, hi, h⟩ := hb1 a.1 (hball hρ1' a ha) b.1 (hball hρ1' b hb)
      refine ⟨i, hi, ?_⟩
      have e : fderiv ℝ (f i) x.1 (b.1 - a.1) = -fderiv ℝ (f i) x.1 (u, w) := by
        rw [← map_neg]; congr 1; ext <;> simp [hu, hw]
      rw [e, norm_sub_rev, ← hN] at h
      rw [abs_of_nonpos h0] at huN
      have h0' : 0 ≤ -u := by linarith
      have h1 := mul_le_mul_of_nonneg_right h h0'
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left huN hN0) hκ0.le
      linarith
  obtain ⟨i, hi, hkey⟩ := hkey
  have hq := (mul_le_mul_of_nonneg_right (hκi ⟨i, hi⟩) (by positivity)).trans
    (hκ' ⟨i, hi⟩ u w)
  have hLi : fderiv ℝ (f i) x.1 (u, w) =
      u * fderiv ℝ (f i) x.1 (1, 0) + w * fderiv ℝ (f i) x.1 (0, 1) := clm_apply_pair _ u w
  have hrm : |((a.1.1 + b.1.1) / 2) ^ 2 - x.1.1 ^ 2| < κ / 4 := by
    refine hb3 (a.1.1, b.1.1) (Metric.mem_ball.2 (max_lt ?_ ?_))
    · exact ((le_max_left _ _).trans_lt (Metric.mem_ball.1 ha)).trans_le hρ3'
    · exact ((le_max_left _ _).trans_lt (Metric.mem_ball.1 hb)).trans_le hρ3'
  have hNρ : N ≤ 2 * ρ := by
    have := dist_triangle_right a.1 b.1 x.1
    rw [dist_eq_norm] at this
    have h1 : dist a.1 x.1 < ρ := ha
    have h2 : dist b.1 x.1 < ρ := hb
    linarith
  have hN1 : N ^ 2 ≤ κ := by
    rw [pow_two, ← mul_one κ]
    exact mul_le_mul (by linarith) (by linarith) hN0 hκ0.le
  have hq' : κ * (u ^ 2 + w ^ 2) ≤ -2 * fderiv ℝ (f i) x.1 (u, w) * u + u ^ 2 +
      x.1.1 ^ 2 * w ^ 2 := hq.trans_eq (by rw [hLi, graphQuad]; ring)
  have hQ : κ / 4 * N ^ 2 ≤ Causal.Flat.minkQ (graphDev g R a - graphDev g R b) := by
    have e := minkQ_graphDev_sub (g := g) a.1 b.1
    rw [← hu, ← hw] at e
    show _ ≤ Causal.Flat.minkQ (btzPaperDev (graphMap g a.1) - btzPaperDev (graphMap g b.1))
    rw [e]
    exact quad_low hκ0.le hu2 hw2 hNsq hN1 hkey hq' (abs_lt.1 hrm).1.le
  refine le_trans ?_ hQ
  have hΔ : ‖graphDev g R a - graphDev g R b‖ ≤ L * N := by
    have := hL.dist_le_mul _ (hball hρ2' a ha) _ (hball hρ2' b hb)
    rw [dist_eq_norm, dist_eq_norm] at this
    exact this
  have hΔ2 := pow_le_pow_left₀ (norm_nonneg _) hΔ 2
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h1 := mul_le_mul_of_nonneg_left hΔ2 hκ0.le
  have h2 : 0 ≤ κ * N ^ 2 := by positivity
  rw [mul_pow] at h1
  linarith

/-- `‖F′‖ √κ ≤ √(minkQ F′)` for a curve whose chords near `t` are uniformly spacelike. -/
theorem norm_le_of_uniform {Γ : ℝ → Causal.Minkowski 2} {v : Causal.Minkowski 2} {t κ : ℝ}
    (hΓ : HasDerivAt Γ v t)
    (h : ∀ᶠ s in 𝓝 t, κ * ‖Γ s - Γ t‖ ^ 2 ≤ Causal.Flat.minkQ (Γ s - Γ t)) :
    κ * ‖v‖ ^ 2 ≤ Causal.Flat.minkQ v := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hΓ
  refine le_of_tendsto_of_tendsto ((hs.norm.pow 2).const_mul κ)
    ((Causal.Flat.continuous_minkQ.tendsto v).comp hs) ?_
  filter_upwards [nhdsWithin_le_nhds h] with s hs'
  simp only [comp_apply]
  rw [slope_def_module, Causal.Flat.minkQ_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [mul_le_mul_of_nonneg_left hs' (sq_nonneg (s - t)⁻¹)]

/-- **The pulled length of a uniformly spacelike graph refines the topology of the strip**, rim
included: a path that leaves a small neighbourhood of `x` develops to a curve that goes a definite way
from `F x`, and its length is at least `√κ` times that. -/
theorem continuous_toSpace_of_unif (hU : UnifSpacelike g R) :
    Continuous ⇑(Causal.Flat.PulledLength.toSpace (graphDev g R)) := by
  refine continuous_iff_continuousAt.2 fun x0 O hO => ?_
  set x : Strip R := Causal.Flat.PulledLength.toSpace (graphDev g R) x0
  obtain ⟨W, hW, κ, hκ, hWκ⟩ := hU x
  have hr0 : 0 < x.1.1 := x.2.1
  obtain ⟨δ0, hδ0, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (interior_mem_nhds.2 hW) hO)
  set δ := min (δ0 / 2) (x.1.1 / 2) with hδ
  have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ < δ0 := (min_le_left _ _).trans_lt (by linarith)
  have hδ2 : δ ≤ x.1.1 / 2 := min_le_right _ _
  -- the coordinates are controlled by the development
  set A : ℝ := ‖rCoordL‖ + 2 / x.1.1 * (‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) with hA
  have hA0 : 0 ≤ A := by positivity
  have hdist : ∀ q : Strip R, x.1.1 / 2 ≤ q.1.1 → dist q x ≤ A * ‖graphDev g R q - graphDev g R x‖ := by
    intro q hq
    have h1 : |q.1.1 - x.1.1| ≤ ‖rCoordL‖ * ‖graphDev g R q - graphDev g R x‖ := by
      have := rCoordL.le_opNorm (graphDev g R q - graphDev g R x)
      rwa [map_sub, Real.norm_eq_abs, show rCoordL (graphDev g R q) = q.1.1 from rCoordL_btzPaperDev _,
        show rCoordL (graphDev g R x) = x.1.1 from rCoordL_btzPaperDev _] at this
    have h2 : |q.1.1 * q.1.2 - x.1.1 * x.1.2| ≤ ‖yCoordL‖ * ‖graphDev g R q - graphDev g R x‖ := by
      have := yCoordL.le_opNorm (graphDev g R q - graphDev g R x)
      rw [map_sub, Real.norm_eq_abs,
        show yCoordL (graphDev g R q) = -(q.1.1 * q.1.2) from yCoordL_btzPaperDev _,
        show yCoordL (graphDev g R x) = -(x.1.1 * x.1.2) from yCoordL_btzPaperDev _] at this
      rwa [neg_sub_neg, abs_sub_comm] at this
    have hq0 : 0 < q.1.1 := q.2.1
    have h3 : |q.1.2 - x.1.2| ≤ 2 / x.1.1 * ((‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) * ‖graphDev g R q - graphDev g R x‖) := by
      have e : q.1.1 * (q.1.2 - x.1.2) =
          (q.1.1 * q.1.2 - x.1.1 * x.1.2) - x.1.2 * (q.1.1 - x.1.1) := by ring
      have h4 : q.1.1 * |q.1.2 - x.1.2| ≤ (‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) * ‖graphDev g R q - graphDev g R x‖ := by
        rw [show q.1.1 * |q.1.2 - x.1.2| = |q.1.1 * (q.1.2 - x.1.2)| by
          rw [abs_mul, abs_of_pos hq0], e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg x.1.2)]
      have h5 : x.1.1 / 2 * |q.1.2 - x.1.2| ≤
          (‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) * ‖graphDev g R q - graphDev g R x‖ :=
        (mul_le_mul_of_nonneg_right hq (abs_nonneg _)).trans h4
      rw [div_mul_eq_mul_div, le_div_iff₀ hr0]
      linarith
    have hn : 0 ≤ 2 / x.1.1 * ((‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) * ‖graphDev g R q - graphDev g R x‖) := by positivity
    have hn' : 0 ≤ ‖rCoordL‖ * ‖graphDev g R q - graphDev g R x‖ := by positivity
    have e : A * ‖graphDev g R q - graphDev g R x‖ = ‖rCoordL‖ * ‖graphDev g R q - graphDev g R x‖ +
        2 / x.1.1 * ((‖yCoordL‖ + |x.1.2| * ‖rCoordL‖) * ‖graphDev g R q - graphDev g R x‖) := by rw [hA]; ring
    rw [e]
    refine max_le ?_ ?_
    · rw [Real.dist_eq]; linarith
    · rw [Real.dist_eq]; linarith
  set η : ℝ := Real.sqrt κ * (δ / (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine mem_map.2 (EMetric.mem_nhds_iff.2 ⟨ENNReal.ofReal η, ENNReal.ofReal_pos.2 hη0,
    fun q0 hq0 => ?_⟩)
  set q : Strip R := Causal.Flat.PulledLength.toSpace (graphDev g R) q0
  have hlt : edist x0 q0 < ENNReal.ofReal η := by rw [edist_comm]; exact hq0
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hlt
  change Path x q at γ
  have hγL : Causal.Flat.IsLocLip (fun (_ : Strip R) z => graphDev g R z) γ.extend := by
    by_contra hn
    exact absurd ((Causal.Flat.pathLength_of_not_isLocLip _ hn).symm.trans_lt hγ)
      (not_lt.2 le_top)
  replace hγ : Causal.Flat.localLength (fun (_ : Strip R) z => graphDev g R z) γ.extend 0 1 <
      ENNReal.ofReal η :=
    (Causal.Flat.pathLength_of_isLocLip _ hγL).symm.trans_lt hγ
  refine (hball (Metric.mem_ball.2 (lt_of_lt_of_le (?_ : dist q x < δ) hδ1.le))).2
  by_contra hq
  push Not at hq
  -- the first time at distance `δ`
  set d : ℝ → ℝ := fun s => dist (γ.extend s) x with hd
  have hdc : Continuous d := γ.continuous_extend.dist continuous_const
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ∩ d ⁻¹' Ici δ) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hdc)
  obtain ⟨t0, ⟨ht0, htδ⟩, hmin⟩ := hcpt.exists_isLeast
    ⟨1, right_mem_Icc.2 zero_le_one, by simpa [hd] using hq⟩
  have hlt0 : ∀ s ∈ Ico 0 t0, d s < δ := fun s hs => by
    by_contra hn
    exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans ht0.2⟩, not_lt.1 hn⟩) (not_le.2 hs.2)
  have ht00 : 0 < t0 := by
    refine ht0.1.lt_of_ne fun h => ?_
    have : δ ≤ d t0 := htδ
    rw [← h] at this; simp [hd] at this; linarith
  have hle0 : ∀ s ∈ Icc 0 t0, d s ≤ δ := by
    intro s hs
    rcases hs.2.lt_or_eq with h | h
    · exact (hlt0 s ⟨hs.1, h⟩).le
    · rw [h]
      refine le_of_tendsto (hdc.continuousWithinAt (s := Iio t0) (x := t0)).tendsto ?_
      filter_upwards [Ioo_mem_nhdsLT ht00] with s hs using (hlt0 s ⟨hs.1.le, hs.2⟩).le
  have hin : ∀ s ∈ Icc 0 t0, γ.extend s ∈ interior W := fun s hs =>
    (hball (Metric.mem_ball.2 ((hle0 s hs).trans_lt hδ1))).1
  obtain ⟨C, hC⟩ := (Causal.Flat.isLocLip_pulled_iff _ γ).1 hγL
  set φ : ℝ → ℝ := fun s => ‖graphDev g R (γ.extend s) - graphDev g R x‖ with hφ
  have hφL : LipschitzWith C φ := by
    refine LipschitzWith.of_dist_le_mul fun s s' => ?_
    refine le_trans ?_ (hC.dist_le_mul s s')
    rw [Real.dist_eq, dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    congr 1; abel
  have hlow := le_localLength_of_lipschitzOnWith (fun (_ : Strip R) z => graphDev g R z) γ.extend
    (k := Real.sqrt κ) ht00.le (Real.sqrt_nonneg _) (hφL.lipschitzOnWith (s := Icc 0 t0)) (by
      filter_upwards [hC.ae_differentiableAt_real, hφL.ae_differentiableAt_real] with s hs1 hs2 hsI
      unfold Causal.Flat.localDensity
      refine ENNReal.ofReal_le_ofReal ?_
      have hv := hs1.hasDerivAt
      set v := deriv (fun t => graphDev g R (γ.extend t)) s
      have h1 : κ * ‖v‖ ^ 2 ≤ Causal.Flat.minkQ v := by
        refine norm_le_of_uniform hv ?_
        filter_upwards [γ.continuous_extend.continuousAt.eventually_mem
          (isOpen_interior.mem_nhds (hin s (Ioc_subset_Icc_self hsI)))] with s' hs'
        exact hWκ _ (interior_subset hs') _ (interior_subset (hin s (Ioc_subset_Icc_self hsI)))
      have h2 : |deriv φ s| ≤ ‖v‖ := by
        refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hs2.hasDerivAt).abs
          (hasDerivAt_iff_tendsto_slope.1 hv).norm (Eventually.of_forall fun s' => ?_)
        simp only [slope_def_module]
        rw [smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        congr 1; abel
      refine le_trans ?_ (Real.sqrt_le_sqrt h1)
      rw [Real.sqrt_mul hκ.le, Real.sqrt_sq (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hmono : Causal.Flat.localLength (fun (_ : Strip R) z => graphDev g R z) γ.extend 0 t0 ≤
      Causal.Flat.localLength (fun (_ : Strip R) z => graphDev g R z) γ.extend 0 1 :=
    MeasureTheory.lintegral_mono_set (Ioc_subset_Ioc_right ht0.2)
  have hfin := (hlow.trans hmono).trans_lt hγ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  rw [hφ0, sub_zero, abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff hη0, hη] at hfin
  have h1 : φ t0 < δ / (A + 1) := lt_of_mul_lt_mul_left hfin (Real.sqrt_nonneg _)
  have hrt : x.1.1 / 2 ≤ (γ.extend t0).1.1 := by
    have h2 : |(γ.extend t0).1.1 - x.1.1| ≤ δ :=
      (le_max_left _ _).trans (hle0 t0 (right_mem_Icc.2 ht00.le))
    linarith [(abs_le.1 h2).1]
  have h2 : δ ≤ A * φ t0 := (show δ ≤ d t0 from htδ).trans (hdist _ hrt)
  rw [lt_div_iff₀ (by positivity)] at h1
  have : 0 ≤ φ t0 := norm_nonneg _
  linarith

end Unif

/-! ### §5 The pieces with interior, and the estimate of `log r` -/

section Regular

variable {ι : Type} {K : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {R : ℝ}

/-- The open strip `{0 < r < R}`. -/
def openStripSet (R : ℝ) : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < R}

theorem isOpen_openStripSet (R : ℝ) : IsOpen (openStripSet R) :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

theorem stripSet_subset_closure (R : ℝ) : stripSet R ⊆ closure (openStripSet R) := by
  intro p hp
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s := min (ε / 2) (p.1 / 2) with hs
  have hs0 : 0 < s := lt_min (by positivity) (half_pos hp.1)
  have hs1 : s ≤ ε / 2 := min_le_left _ _
  have hs2 : s ≤ p.1 / 2 := min_le_right _ _
  have hp1 := hp.1
  have hp2 := hp.2
  refine ⟨(p.1 - s, p.2), ⟨show 0 < p.1 - s by linarith, show p.1 - s < R by linarith⟩, ?_⟩
  refine max_lt ?_ ?_
  · rw [Real.dist_eq, show p.1 - (p.1 - s) = s by ring, abs_of_pos hs0]; linarith
  · rw [dist_self]; exact hε

/-- **The regular part of a piece**: the closure of its interior, in the strip. -/
def regPiece (K : ι → Set (ℝ × ℝ)) (R : ℝ) (i : ι) : Set (ℝ × ℝ) :=
  closure (interior (K i) ∩ openStripSet R)

theorem IsPiecewiseC1.regPiece_subset (hg : IsPiecewiseC1 K f g (stripSet R)) (i : ι) :
    regPiece K R i ⊆ K i :=
  closure_minimal (inter_subset_left.trans interior_subset) (hg.closed i)

/-- **The regular parts of the pieces are enough**: the pieces of empty interior may be left out
(finitely many closed sets of empty interior do not cover an open set). -/
theorem IsPiecewiseC1.regPiece (hg : IsPiecewiseC1 K f g (stripSet R)) :
    IsPiecewiseC1 (regPiece K R) f g (stripSet R) := by
  refine ⟨fun i => isClosed_closure, fun p hp => ?_, fun p hp => ?_,
    fun i => (hg.eqOn i).mono (inter_subset_inter_left _ (hg.regPiece_subset i)), fun i => ?_⟩
  · obtain ⟨S, hS, -, hev⟩ := hg.exists_near hp
    have hcl : IsClosed (⋃ i ∈ S, E0Surgery.regPiece K R i) :=
      hS.isClosed_biUnion fun i _ => isClosed_closure
    have hmem : p ∈ closure (⋃ i ∈ S, E0Surgery.regPiece K R i) := by
      rw [mem_closure_iff_nhds]
      intro N hN
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.1 (inter_mem hN hev)
      set G := V ∩ openStripSet R with hG
      have hGo : IsOpen G := hVo.inter (isOpen_openStripSet R)
      obtain ⟨q, hq⟩ : G.Nonempty :=
        mem_closure_iff_nhds.1 (stripSet_subset_closure R hp) V (hVo.mem_nhds hpV)
      have hd := dense_sUnion_interior_of_closed (S := insert Gᶜ (K '' S))
        (by
          rintro s (rfl | ⟨i, -, rfl⟩)
          · exact hGo.isClosed_compl
          · exact hg.closed i)
        ((hS.image K).insert _).countable
        (by
          refine eq_univ_of_forall fun z => ?_
          by_cases hz : z ∈ G
          · obtain ⟨i, hi⟩ := mem_iUnion.1 (hg.cover ⟨hz.2.1, hz.2.2.le⟩)
            exact ⟨K i, Or.inr ⟨i, (hV hz.1).2 i hi, rfl⟩, hi⟩
          · exact ⟨Gᶜ, Or.inl rfl, hz⟩)
      obtain ⟨z, hzG, hz⟩ := hd.inter_open_nonempty G hGo ⟨q, hq⟩
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz
      rcases hs with rfl | ⟨i, hi, rfl⟩
      · exact absurd hzG (interior_subset hzs)
      · exact ⟨z, (hV hzG.1).1, mem_biUnion hi (subset_closure ⟨hzs, hzG.2⟩)⟩
    rw [hcl.closure_eq] at hmem
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hmem
    exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨U, hU, hfin⟩ := hg.locFinite p hp
    exact ⟨U, hU, hfin.subset fun i hi =>
      hi.mono (inter_subset_inter_left _ (hg.regPiece_subset i))⟩
  · obtain ⟨U, hU, hKU, hf⟩ := hg.contDiff i
    exact ⟨U, hU, (inter_subset_inter_left _ (hg.regPiece_subset i)).trans hKU, hf⟩

/-- **A bound of `δ` where `τ_Σ` is differentiable holds on the regular part of each piece**, its
edge and the rim included. -/
theorem IsPiecewiseC1.le_delta (hg : IsPiecewiseC1 K f g (stripSet R)) {C : ℝ}
    (hδ : ∀ p ∈ openStripSet R, ∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt g L p →
      C ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) {i : ι} {p : ℝ × ℝ}
    (hp : p ∈ E0Surgery.regPiece K R i ∩ stripSet R) :
    C ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1 := by
  have hpK : p ∈ K i ∩ stripSet R := ⟨hg.regPiece_subset i hp.1, hp.2⟩
  have hin : ∀ q ∈ interior (K i) ∩ openStripSet R, C ^ 2 / q.1 ^ 2 ≤
      spacelikeDelta (fderiv ℝ (f i) q (1, 0)) (fderiv ℝ (f i) q (0, 1)) q.1 := by
    intro q hq
    refine hδ q hq.2 _ ?_
    have hqK : q ∈ K i ∩ stripSet R := ⟨interior_subset hq.1, hq.2.1, hq.2.2.le⟩
    refine (hg.hasFDerivAt hqK).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_interior.inter (isOpen_openStripSet R)).mem_nhds hq] with z hz
    exact hg.eqOn i ⟨interior_subset hz.1, hz.2.1, hz.2.2.le⟩
  have hne : (𝓝[interior (K i) ∩ openStripSet R] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp.1
  have hc := hg.continuousAt_fderiv hpK
  have hp1 : p.1 ≠ 0 := hp.2.1.ne'
  have hL : ContinuousAt (fun q : ℝ × ℝ => C ^ 2 / q.1 ^ 2) p :=
    continuousAt_const.div (continuousAt_fst.pow 2) (pow_ne_zero 2 hp1)
  have hRt : ContinuousAt (fun q : ℝ × ℝ => spacelikeDelta (fderiv ℝ (f i) q (1, 0))
      (fderiv ℝ (f i) q (0, 1)) q.1) p := by
    have h1 : ContinuousAt (fun q => fderiv ℝ (f i) q (1, 0)) p := hc.clm_apply continuousAt_const
    have h2 : ContinuousAt (fun q => fderiv ℝ (f i) q (0, 1)) p := hc.clm_apply continuousAt_const
    unfold spacelikeDelta
    exact (continuousAt_const.sub (continuousAt_const.mul h1)).sub
      ((h2.div continuousAt_fst hp1).pow 2)
  exact le_of_tendsto_of_tendsto (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hRt.tendsto.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with q hq using hin q hq)

/-- **The density of a Lipschitz path of the strip is, almost everywhere, that of a piece.** -/
theorem IsPiecewiseC1.ae_density (hg : IsPiecewiseC1 K f g (stripSet R)) {x y : Strip R}
    (γ : Path x y) (hγ : Causal.Flat.IsLocLip (fun (_ : Strip R) z => graphDev g R z) γ.extend) :
    ∀ᵐ t, ∃ v : ℝ × ℝ, HasDerivAt (fun s => (γ.extend s : ℝ × ℝ)) v t ∧
      ∃ i, (γ.extend t : ℝ × ℝ) ∈ K i ∧
        Causal.Flat.localDensity (fun (_ : Strip R) z => graphDev g R z) γ.extend t =
          ENNReal.ofReal (Real.sqrt (graphQuad (fderiv ℝ (f i) (γ.extend t : ℝ × ℝ) (1, 0))
            (fderiv ℝ (f i) (γ.extend t : ℝ × ℝ) (0, 1)) (γ.extend t : ℝ × ℝ).1 v.1 v.2)) := by
  obtain ⟨m, hm, hmt, C, hC⟩ := path_coords γ hγ
  set c : ℝ → ℝ × ℝ := fun t => (γ.extend t : ℝ × ℝ) with hc
  have hcm : ∀ t, c t ∈ stripSet R := fun t => (γ.extend t).2
  have hcpt : IsCompact (range c) := by
    have : range c = Subtype.val '' range γ := by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, ⟨projIcc 0 1 zero_le_one t, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨(t : ℝ), congrArg Subtype.val (γ.extend_apply t.2)⟩
    rw [this]; exact (isCompact_range γ.continuous).image continuous_subtype_val
  obtain ⟨C', hC'⟩ := ((hg.locallyLipschitzOn (convex_stripSet R)).mono
    (range_subset_iff.2 hcm)).exists_lipschitzOnWith_of_compact hcpt
  have hgc : LipschitzWith (C' * C) (g ∘ c) :=
    lipschitzOnWith_univ.1 (hC'.comp hC.lipschitzOnWith fun t _ => mem_range_self t)
  filter_upwards [hC.ae_differentiableAt_real, hgc.ae_differentiableAt_real] with t h1 h2
  set v := deriv c t
  have hv : HasDerivAt c v t := h1.hasDerivAt
  obtain ⟨i, hi, hfr, hlim⟩ := hg.exists_slope hv (l := 𝓝[≠] t) le_rfl
    (Eventually.of_forall hcm) (hcm t)
  refine ⟨v, hv, i, hi, ?_⟩
  have hτ : deriv (g ∘ c) t = fderiv ℝ (f i) (c t) v := by
    by_contra hne
    have h3 := hasDerivAt_iff_tendsto_slope.1 h2.hasDerivAt
    obtain ⟨U, V, hU, hV, hU1, hV1, hUV⟩ := t2_separation hne
    have h4 := (h3.eventually (hU.mem_nhds hU1)).and (hlim.eventually (hV.mem_nhds hV1))
    obtain ⟨s, hs, hs1, hs2⟩ := (hfr.and_eventually h4).exists
    rw [hs] at hs1
    exact disjoint_left.1 hUV hs1 hs2
  have hd : HasDerivAt (fun s => ((g ∘ c) s, (c s).1, (c s).2))
      ((deriv (g ∘ c) t, v.1, v.2) : ℝ × ℝ × ℝ) t :=
    h2.hasDerivAt.prodMk
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv).prodMk
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv))
  have hD : HasDerivAt (fun s => graphDev g R (γ.extend s))
      (fderiv ℝ btzPaperDev (g (c t), (c t).1, (c t).2) (deriv (g ∘ c) t, v.1, v.2)) t :=
    (differentiableAt_btzPaperDev _).hasFDerivAt.comp_hasDerivAt t hd
  unfold Causal.Flat.localDensity
  rw [hD.deriv, btzPaperDev_pullback, hτ,
    show fderiv ℝ (f i) (c t) v = v.1 * fderiv ℝ (f i) (c t) (1, 0) +
      v.2 * fderiv ℝ (f i) (c t) (0, 1) from clm_apply_pair _ v.1 v.2]
  congr 2
  simp only [graphQuad, hc]
  ring

/-- **The estimate of `log r` along a Lipschitz path, by pieces** (the text's estimate of `r_γ`
from below): `C |log r(1) − log r(0)|` is at most the length, when `δ ≥ C²/r²` on each piece. -/
theorem IsPiecewiseC1.log_le_edist (hg : IsPiecewiseC1 K f g (stripSet R)) {C : ℝ} (hC : 0 ≤ C)
    (hδ : ∀ i, ∀ p ∈ K i ∩ stripSet R, C ^ 2 / p.1 ^ 2 ≤
      spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1)
    (x y : Causal.Flat.PulledLength (graphDev g R)) :
    ENNReal.ofReal (C * |Real.log (Causal.Flat.PulledLength.toSpace (graphDev g R) y : ℝ × ℝ).1 -
      Real.log (Causal.Flat.PulledLength.toSpace (graphDev g R) x : ℝ × ℝ).1|) ≤ edist x y := by
  refine le_edist_of_forall_path fun γ hγ => ?_
  rw [Causal.Flat.pathLength_of_isLocLip _ hγ]
  obtain ⟨m, hm, hmt, C₀, hC₀⟩ := path_coords γ hγ
  set c : ℝ → ℝ × ℝ := fun t => (γ.extend t : ℝ × ℝ) with hc
  have hr : LipschitzWith C₀ fun t => (c t).1 := (LipschitzWith.prod_fst.comp hC₀).weaken
    (by simp)
  obtain ⟨K₁, hK₁⟩ := (Real.contDiffOn_log.mono (fun z (hz : z ∈ Icc m R) =>
    (hm.trans_le hz.1).ne')).exists_lipschitzOnWith one_ne_zero (convex_Icc m R) isCompact_Icc
  have hf : LipschitzOnWith (K₁ * C₀) (fun t => Real.log (c t).1) (Icc 0 1) :=
    hK₁.comp hr.lipschitzOnWith (fun t _ => ⟨hmt t, (γ.extend t).2.2⟩)
  have key := le_localLength_of_lipschitzOnWith (fun (_ : Strip R) z => graphDev g R z) γ.extend
    zero_le_one hC hf ?_
  · simpa only [hc, Path.extend_zero, Path.extend_one] using key
  filter_upwards [hg.ae_density γ hγ] with t ⟨v, hv, i, hi, hd⟩ _
  have hr0 : 0 < (c t).1 := (γ.extend t).2.1
  rw [hd]
  have h1 : HasDerivAt (fun s => (c s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hv
  rw [(h1.log hr0.ne').deriv]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_abs_le_sqrt_graphQuad (u := v.1) (w := v.2) hr0 (k := C / (c t).1)
    (by rw [div_pow]; exact hδ i _ ⟨hi, (γ.extend t).2⟩)
  rw [abs_div, abs_of_pos hr0]
  calc C * (|v.1| / (c t).1) = C / (c t).1 * |v.1| := by ring
    _ ≤ _ := this

/-- The pulled length of a locally Lipschitz graph is continuous for the topology of the strip. -/
theorem continuous_toSpace_symm (hg : LocallyLipschitzOn (stripSet R) g) :
    Continuous ⇑(Causal.Flat.PulledLength.toSpace (graphDev g R)).symm := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨L, ρ, hρ, hL⟩ := exists_lipschitzOnWith_dev_nhds hg x.2
  refine tendsto_iff_edist_tendsto_0.2 ?_
  have h1 : Tendsto (fun q : Strip R => ENNReal.ofReal (L * dist q.1 x.1)) (𝓝 x) (𝓝 0) := by
    have : Continuous fun q : Strip R => (L : ℝ) * dist q.1 x.1 := by fun_prop
    have h := (ENNReal.continuous_ofReal.comp this).tendsto x
    simpa only [comp_def, dist_self, mul_zero, ENNReal.ofReal_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds x.1 hρ)] with q hq
  exact edist_le_of_segment hL _ _ (((convex_ball x.1 ρ).inter (convex_stripSet R)).segment_subset
    ⟨hq, q.2⟩ ⟨Metric.mem_ball_self hρ, x.2⟩)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid]
  [T2Space M] [ConnectedSpace M] {W : Set E0Y} {ψ : E0Y → M}

/-- **Completeness of `Σ*` from `δ ≥ C²/r²` by pieces.** A Cauchy sequence of `Σ*` stays at `r ≥ ρ > 0`
by the estimate of `log r`; the graph over `ρ ≤ r ≤ R` is compact. -/
theorem IsPiecewiseC1.completeSpace_sigma (hg : IsPiecewiseC1 K f g (stripSet R))
    (h : IsGraphChart W ψ g R) {C : ℝ} (hC : 0 < C)
    (hδ : ∀ i, ∀ p ∈ K i ∩ stripSet R, C ^ 2 / p.1 ^ 2 ≤
      spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (sigmaIn M ψ g R)) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  -- lifts with `θ ∈ [0, 2π]`
  have hlift : ∀ n, ∃ q : Strip R, q.1.2 ∈ Icc 0 (2 * π) ∧
      toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm q) = u n := fun n => by
    obtain ⟨a, ha⟩ := surjective_toSigmaLen h (u n)
    obtain ⟨k, hk⟩ := exists_int_sub_mem_Icc (Causal.Flat.PulledLength.toSpace _ a).1.2
    refine ⟨stripShift (-k) (Causal.Flat.PulledLength.toSpace _ a), ?_, ?_⟩
    · show _ + ((-k : ℤ) : ℝ) * (2 * π) ∈ _
      rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]; exact hk
    · rw [← ha]; exact toSigma_shift h _ _
  choose q hqθ hq using hlift
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu 1 one_pos
  set ρ := (q N).1.1 * Real.exp (-(1 / C)) with hρ
  have hρ0 : 0 < ρ := mul_pos (q N).2.1 (Real.exp_pos _)
  have hlow : ∀ n, N ≤ n → ρ ≤ (q n).1.1 := fun n hn => by
    have h1 : edist (toSigmaLen h ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm (q N)))
        (u n) < 1 := by rw [hq N]; exact hN N le_rfl n hn
    obtain ⟨b, hb, hb'⟩ := exists_lift_edist_lt h _ _ _ h1
    have h2 := (hg.log_le_edist hC.le hδ _ b).trans hb'.le
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at h2
    have h3 := le_of_abs_log_sub_le (q N).2.1 (Causal.Flat.PulledLength.toSpace _ b).2.1 hC h2
    obtain ⟨k, hk⟩ := exists_shift_of_toSigma_eq h (a := Causal.Flat.PulledLength.toSpace _ b)
      (b := q n) (hb.trans (hq n).symm)
    rw [hk]; exact h3
  have hcpt : IsCompact (Icc ρ R ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨p, hp, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := fun n => (q (n + N)).1) fun n =>
    ⟨⟨hlow _ (Nat.le_add_left _ _), (q _).2.2⟩, hqθ _⟩
  set a : Strip R := ⟨p, hρ0.trans_le hp.1.1, hp.1.2⟩ with ha
  have hlim' : Tendsto (fun n => q (φ n + N)) atTop (𝓝 a) := tendsto_subtype_rng.2 hlim
  have h1 : Tendsto (fun n => (Causal.Flat.PulledLength.toSpace (graphDev g R)).symm (q (φ n + N)))
      atTop (𝓝 ((Causal.Flat.PulledLength.toSpace (graphDev g R)).symm a)) :=
    ((continuous_toSpace_symm (hg.locallyLipschitzOn (convex_stripSet R))).tendsto a).comp hlim'
  have hQc : Continuous (toSigmaLen h) :=
    LipschitzWith.continuous (K := 1) fun x y => by
      rw [ENNReal.coe_one, one_mul]; exact edist_toSigmaLen_le h x y
  have h2 := (hQc.tendsto _).comp h1
  have h3 : Tendsto (fun n => φ n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop
  exact ⟨_, tendsto_nhds_of_cauchySeq_of_subseq hu h3 (h2.congr fun n => hq _)⟩

end Regular

/-! ### §6 The statements -/

section Statements

variable {g : ℝ × ℝ → ℝ} {R : ℝ}

theorem IsPiecewiseSpacelikeGraph.continuousOn {D : Set (ℝ × ℝ)}
    (hg : IsPiecewiseSpacelikeGraph g D) : ContinuousOn g D := by
  obtain ⟨-, ι, K, f, hgp, -⟩ := hg
  exact hgp.continuousOn

/-- **The surface itself and the strip**: for a graph spacelike by pieces, read in a connected
`𝔼₀`-manifold `M` through a chart `ψ`, `Σ*` with its induced length is complete if and only if
the strip `(0, R] × ℝ` with the pulled-back length is. -/
theorem D_complete_iff {M : Type} [TopologicalSpace M] [ChartedSpace E0Y M]
    [HasGroupoid M e0Groupoid] [T2Space M] [ConnectedSpace M] {W : Set E0Y} {ψ : E0Y → M}
    (hW : IsOpen W) (hψ : E0Spear.IsE0Mor ψ W) (hinj : InjOn ψ W)
    (hgW : paperInY '' graphSet g R ⊆ W) (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet M (ψ '' (paperInY '' graphSet g R)))) ↔
      CompleteSpace (Causal.Flat.PulledLength (graphDev g R)) :=
  have h : IsGraphChart W ψ g R := ⟨hW, hψ, hinj, hgW, hg.1, hg.continuousOn⟩
  ⟨completeSpace_strip_of_sigma h (continuous_toSpace_of_unif (unifSpacelike_of_piecewise hg)),
    completeSpace_sigma_of_strip h⟩

/-- `D_complete_iff` for the graph in `𝔼₀` itself. -/
theorem completeSpace_graphE0_iff (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 g R))) ↔
      CompleteSpace (Causal.Flat.PulledLength (graphDev g R)) := by
  obtain ⟨W, ψ, h, he⟩ := exists_isGraphChart_e0Open hg.1 hg.continuousOn
  rw [← he]
  exact D_complete_iff h.isOpen h.mor h.inj h.sub hg

/-- **The induced length of `Σ*` refines its topology**, for a graph spacelike by pieces: with
completeness, these are the two clauses of `Causal.Flat.IsCauchyComplete`. -/
theorem continuous_toSubtype_graphE0 (hg : IsPiecewiseSpacelikeGraph g (stripSet R)) :
    Continuous fun x : Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 g R)) =>
      Causal.Flat.InducedLengthSpace.toSubtype x := by
  obtain ⟨W, ψ, h, he⟩ := exists_isGraphChart_e0Open hg.1 hg.continuousOn
  rw [← he]
  exact continuous_toSubtype_sigma h (continuous_toSpace_of_unif (unifSpacelike_of_piecewise hg))

/-- `δ > 0` at a point of a piece, its edge included, says that the vectors tangent there to the graph
of the piece are space-like (`lem_surface_causal`). -/
theorem delta_pos_iff_spacelike {ι : Type} {K : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ}
    (hg : IsPiecewiseC1 K f g (stripSet R)) {i : ι} {p : ℝ × ℝ} (hp : p ∈ K i ∩ stripSet R) :
    (∀ v : ℝ × ℝ, v ≠ 0 → 0 < Causal.Flat.minkQ
        (fderiv ℝ btzPaperDev (graphMap (f i) p) (fderiv ℝ (graphMap (f i)) p v))) ↔
      0 < spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1 :=
  lem_surface_causal (hg.hasFDerivAt hp) hp.2.1

/-- **The bound of item 1 gives spacelike, piece by piece**: on the closure of the interior of each given
piece. A piece of empty interior is left out, `f i` is not determined by `g` there. -/
theorem delta_pos_of_le {C : ℝ} (hC : 0 < C) {ι : Type} {K : ι → Set (ℝ × ℝ)}
    {f : ι → ℝ × ℝ → ℝ} (hg : IsPiecewiseC1 K f g (stripSet R))
    (hδ : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < R → ∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt g L p →
      C ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) :
    ∀ i, ∀ p ∈ regPiece K R i ∩ stripSet R,
      0 < spacelikeDelta (fderiv ℝ (f i) p (1, 0)) (fderiv ℝ (f i) p (0, 1)) p.1 :=
  fun i p hp => (show (0 : ℝ) < C ^ 2 / p.1 ^ 2 from
    div_pos (pow_pos hC 2) (pow_pos hp.2.1 2)).trans_le
      (hg.le_delta (fun q hq => hδ q hq.1 hq.2) (i := i) hp)

/-- `btzlem:surface_complete`, item 1 (`BTZ_1.tex`, l.781–787): `τ_Σ` `C¹` by pieces over the
punctured disc `𝔻_R^*`, with `δ ≥ C²/r²` at each point `0 < r < R` where `τ_Σ` is differentiable.
Then the graph `Σ*`, in `𝔼₀`, is spacelike and complete. -/
theorem surface_complete_one {C : ℝ} (hC : 0 < C)
    (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    {ι : Type} {K : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} (hg : IsPiecewiseC1 K f g (stripSet R))
    (hδ : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < R → ∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt g L p →
      C ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) :
    IsPiecewiseSpacelikeGraph g (stripSet R) ∧
      CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 g R))) := by
  refine ⟨⟨hper, ι, _, f, hg.regPiece, delta_pos_of_le hC hg hδ⟩, ?_⟩
  obtain ⟨W, ψ, h, he⟩ := exists_isGraphChart_e0Open hper hg.continuousOn
  rw [← he]
  exact hg.regPiece.completeSpace_sigma h hC
    fun i p hp => hg.le_delta (fun q hq => hδ q hq.1 hq.2) hp

/-- `btzlem:surface_complete`, item 2 (`BTZ_1.tex`, l.788–789): if the graph `Σ*` of a `τ_Σ`
that is `C¹` by pieces over `𝔻_R^*` is spacelike and complete, then `τ_Σ → +∞` at the axis. -/
theorem surface_complete_two (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hc : CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 g R)))) :
    Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop :=
  have hU := unifSpacelike_of_piecewise hg
  lem_surface_complete_two_unif hR hg.1 hU (continuous_toSpace_of_unif hU)
    ((completeSpace_graphE0_iff hg).1 hc)

/-- Item 1 for the strip, the universal cover of `Σ*`. -/
theorem E_one {C : ℝ} (hC : 0 < C) (hper : ∀ r θ, g (r, θ + 2 * π) = g (r, θ))
    {ι : Type} {K : ι → Set (ℝ × ℝ)} {f : ι → ℝ × ℝ → ℝ} (hg : IsPiecewiseC1 K f g (stripSet R))
    (hδ : ∀ p : ℝ × ℝ, 0 < p.1 → p.1 < R → ∀ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt g L p →
      C ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1) :
    IsPiecewiseSpacelikeGraph g (stripSet R) ∧
      CompleteSpace (Causal.Flat.PulledLength (graphDev g R)) :=
  have h := surface_complete_one hC hper hg hδ
  ⟨h.1, (completeSpace_graphE0_iff h.1).1 h.2⟩

/-- Item 2 for the strip, the universal cover of `Σ*`. -/
theorem E_two (hR : 0 < R) (hg : IsPiecewiseSpacelikeGraph g (stripSet R))
    (hc : CompleteSpace (Causal.Flat.PulledLength (graphDev g R))) :
    Tendsto g (comap Prod.fst (𝓝[>] 0)) atTop :=
  surface_complete_two hR hg ((completeSpace_graphE0_iff hg).2 hc)

/-- A graph that is `C¹` near the strip, in one piece. -/
theorem isPiecewiseC1_single {D U : Set (ℝ × ℝ)} (hU : IsOpen U) (hD : D ⊆ U)
    (hg : ContDiffOn ℝ 1 g U) :
    IsPiecewiseC1 (fun _ : Unit => univ) (fun _ => g) g D :=
  ⟨fun _ => isClosed_univ, fun _ _ => mem_iUnion.2 ⟨(), trivial⟩,
    fun _ _ => ⟨univ, univ_mem, toFinite _⟩, fun _ _ _ => rfl,
    fun _ => ⟨U, hU, inter_subset_right.trans hD, hg⟩⟩

theorem IsSpacelikeGraph.isPiecewise (hg : IsSpacelikeGraph g R)
    (hC : ContDiffOn ℝ 1 g {p | 0 < p.1}) : IsPiecewiseSpacelikeGraph g (stripSet R) := by
  refine ⟨hg.periodic, Unit, _, _, isPiecewiseC1_single
    (isOpen_lt continuous_const continuous_fst) (fun _ hp => hp.1) hC, fun _ p hp => ?_⟩
  obtain ⟨L, hL, h⟩ := hg.deriv p hp.2.1 hp.2.2
  rw [hL.fderiv]; exact h

/-- A point of a graph over the closed disc, with `τ_Σ > 0`, is in the spear of vertex `−2R`. -/
theorem discGraphSet_subset_spear (hR : 0 < R)
    (hpos : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ R → 0 < g p) :
    discGraphSet g R ⊆ E0Spear.spear (-2 * R) R := by
  intro x hx
  refine ⟨?_, hx.1⟩
  have h1 := hpos (rad x, Complex.arg x.2) (rad_nonneg x) hx.1
  have h2 : x.1 - g (rad x, Complex.arg x.2) = 0 := hx.2
  have h3 := hx.1
  show -2 * R ≤ x.1 - rad x / 2
  linarith

/-- `btzlem:curve_extension` (`BTZ_1.tex`, l.704–712), both items, the graphs being in `𝔼₀`,
in the spear of vertex `(−2R, 0)` and radius `R`. For a positive `τ^R` of class `C^n` on the circle
`r = R`:
(i) there is a positive continuous `τ_Σ` over the closed disc, `C^n` in the two pieces `r ≤ R/2` and
`r ≥ R/2`, that extends `τ^R` and whose graph is spacelike and compact;
(ii) there is a positive `τ_Σ` over the punctured disc, `C^n` (so in one piece), that extends `τ^R` and
whose graph is spacelike and complete. -/
theorem curve_extension {τR : ℝ → ℝ} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hτ : ContDiff ℝ n τR)
    (hper : Periodic τR (2 * π)) (hpos : ∀ θ, 0 < τR θ) (hR : 0 < R) :
    (∃ τ : ℝ × ℝ → ℝ, (∀ θ, τ (R, θ) = τR θ) ∧
      (∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ R → 0 < τ p) ∧ Continuous τ ∧
      (∃ (c : ℝ) (f : ℝ × ℝ → ℝ), ContDiffOn ℝ n f {p | 0 < p.1} ∧
        (∀ p : ℝ × ℝ, p.1 ≤ R / 2 → τ p = c) ∧ (∀ p : ℝ × ℝ, R / 2 ≤ p.1 → τ p = f p)) ∧
      IsPiecewiseSpacelikeGraph τ {p | 0 ≤ p.1 ∧ p.1 ≤ R} ∧ IsSpacelikeDiscGraph τ R ∧
      IsCompact (discGraphSet τ R) ∧ discGraphSet τ R ⊆ E0Spear.spear (-2 * R) R) ∧
    ∃ τ : ℝ × ℝ → ℝ, (∀ θ, τ (R, θ) = τR θ) ∧ IsSpacelikeGraph τ R ∧
      (∀ p : ℝ × ℝ, 0 < p.1 → p.1 ≤ R → 0 < τ p) ∧ ContDiffOn ℝ n τ {p | 0 < p.1} ∧
      CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 τ R))) ∧
      graphSet τ R ⊆ E0Spear.spear (-2 * R) R := by
  constructor
  · obtain ⟨τ, hrim, hp, hc, ⟨c, f, hcs, hf, hfs, h1, h2⟩, hd, hK⟩ :=
      lem_curve_extension_i hn hτ hper hpos hR
    refine ⟨τ, hrim, hp, hc, ⟨c, f, hf, h1, h2⟩, ⟨hd.periodic, Bool,
      fun b => cond b {p | p.1 ≤ R / 2} {p | R / 2 ≤ p.1}, fun b => cond b (fun _ => c) f, ?_, ?_⟩,
      hd, hK, discGraphSet_subset_spear hR hp⟩
    · refine ⟨?_, fun p _ => ?_, fun p _ => ⟨univ, univ_mem, toFinite _⟩, ?_, ?_⟩
      · rintro (_ | _)
        · exact isClosed_le continuous_const continuous_fst
        · exact isClosed_le continuous_fst continuous_const
      · rcases le_total p.1 (R / 2) with h | h
        · exact mem_iUnion.2 ⟨true, h⟩
        · exact mem_iUnion.2 ⟨false, h⟩
      · rintro (_ | _) p hp
        · exact h2 p hp.1
        · exact h1 p hp.1
      · rintro (_ | _)
        · exact ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst,
            fun p hp => (half_pos hR).trans_le hp.1, hf.of_le hn⟩
        · exact ⟨univ, isOpen_univ, subset_univ _, contDiffOn_const⟩
    · rintro (_ | _) p hp
      · obtain ⟨L, hL, h⟩ := hfs.deriv p ((half_pos hR).trans_le hp.1) hp.2.2
        simp only [cond_false]
        rw [hL.fderiv]; exact h
      · simp [spacelikeDelta]
  · obtain ⟨τ, hrim, hs, hp, hC, hcomp, -⟩ := lem_curve_extension_ii_complete hn hτ hper hpos hR
    refine ⟨τ, hrim, hs, hp, hC,
      (completeSpace_graphE0_iff (hs.isPiecewise (hC.of_le hn))).2 hcomp, fun x hx => ?_⟩
    refine ⟨?_, hx.2.1⟩
    have h1 := hp (rad x, Complex.arg x.2) hx.1 hx.2.1
    have h2 : x.1 - τ (rad x, Complex.arg x.2) = 0 := hx.2.2
    have h3 := hx.2.1
    show -2 * R ≤ x.1 - rad x / 2
    linarith

/-! ### §7 An instance with creases -/

/-- `τ = 2/r + s sin θ`, `s = ±1`, a piece of the instance. -/
noncomputable def sinPiece (s : ℝ) (p : ℝ × ℝ) : ℝ := 2 / p.1 + s * Real.sin p.2

/-- **The instance**: `τ = 2/r + |sin θ|`, with a crease along the two rays `θ = 0`, `θ = π`, from the
axis to the rim. -/
noncomputable def creaseFun (p : ℝ × ℝ) : ℝ := 2 / p.1 + |Real.sin p.2|

theorem sinPiece_deriv (s : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ, HasFDerivAt (sinPiece s) L p ∧ L (1, 0) = -(2 / p.1 ^ 2) ∧
      L (0, 1) = s * Real.cos p.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => 2 * q.1⁻¹) _ p :=
    ((hasDerivAt_inv hp.ne').hasFDerivAt.comp p hasFDerivAt_fst).const_mul 2
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => s * Real.sin q.2) _ p :=
    ((Real.hasDerivAt_sin p.2).hasFDerivAt.comp p hasFDerivAt_snd).const_mul s
  have e : sinPiece s = (fun q : ℝ × ℝ => 2 * q.1⁻¹) + fun q : ℝ × ℝ => s * Real.sin q.2 := by
    funext q; simp [sinPiece, div_eq_mul_inv]
  refine ⟨_, e ▸ h1.add h2, ?_, ?_⟩
  · simp [div_eq_mul_inv]
  · simp

theorem sinPiece_delta {s : ℝ} (hs : s ^ 2 = 1) {p : ℝ × ℝ} (hp : 0 < p.1) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt (sinPiece s) L p) :
    (1 : ℝ) ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1 := by
  obtain ⟨L', hL', h1, h2⟩ := sinPiece_deriv s hp
  rw [hL.unique hL', h1, h2, spacelikeDelta]
  have e : 1 - 2 * -(2 / p.1 ^ 2) - (s * Real.cos p.2 / p.1) ^ 2 =
      1 + (4 - Real.cos p.2 ^ 2) / p.1 ^ 2 := by
    rw [div_pow, mul_pow, hs]; ring
  rw [e]
  have : (1 : ℝ) ^ 2 / p.1 ^ 2 ≤ (4 - Real.cos p.2 ^ 2) / p.1 ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [Real.cos_sq_le_one p.2]) (by positivity)
  linarith

/-- The instance is not differentiable on its creases. -/
theorem creaseFun_crease {p : ℝ × ℝ} (h0 : Real.sin p.2 = 0) :
    ¬ DifferentiableAt ℝ creaseFun p := by
  intro h
  have hc : Real.cos p.2 ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq p.2; rw [h0] at this; linarith
  have h1 : DifferentiableAt ℝ (fun t : ℝ => creaseFun (p.1, p.2 + Real.arcsin t) - 2 / p.1) 0 := by
    have h2 : DifferentiableAt ℝ (fun t : ℝ => ((p.1, p.2 + Real.arcsin t) : ℝ × ℝ)) 0 :=
      (differentiableAt_const _).prodMk ((differentiableAt_const _).add
        (Real.differentiableAt_arcsin.2 ⟨by norm_num, by norm_num⟩))
    refine DifferentiableAt.sub_const (DifferentiableAt.comp (g := creaseFun) (0 : ℝ) ?_ h2) _
    simpa using h
  refine not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with t ht
  have hcabs : |Real.cos p.2| = 1 := by
    rw [← Real.sqrt_sq_eq_abs, hc, Real.sqrt_one]
  simp only [creaseFun, Real.sin_add, h0, zero_mul, zero_add, add_sub_cancel_left]
  rw [Real.sin_arcsin ht.1.le ht.2.le, abs_mul, hcabs, one_mul]

theorem isPiecewiseC1_creaseFun (R : ℝ) :
    IsPiecewiseC1 (fun b : Bool => cond b {p | 0 ≤ Real.sin p.2} {p | Real.sin p.2 ≤ 0})
      (fun b => cond b (sinPiece 1) (sinPiece (-1))) creaseFun (stripSet R) := by
  have hC : ∀ s, ContDiffOn ℝ 1 (sinPiece s) {p | 0 < p.1} := fun s =>
    (contDiffOn_const.div contDiffOn_fst fun p hp => ne_of_gt hp).add
      (contDiffOn_const.mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn)
  refine ⟨?_, fun p _ => ?_, fun _ _ => ⟨univ, univ_mem, toFinite _⟩, ?_, ?_⟩
  · rintro (_ | _)
    · exact isClosed_le (Real.continuous_sin.comp continuous_snd) continuous_const
    · exact isClosed_le continuous_const (Real.continuous_sin.comp continuous_snd)
  · rcases le_total 0 (Real.sin p.2) with h | h
    · exact mem_iUnion.2 ⟨true, h⟩
    · exact mem_iUnion.2 ⟨false, h⟩
  · rintro (_ | _) p hp
    · have h : Real.sin p.2 ≤ 0 := hp.1
      simp [creaseFun, sinPiece, abs_of_nonpos h]
    · have h : 0 ≤ Real.sin p.2 := hp.1
      simp [creaseFun, sinPiece, abs_of_nonneg h]
  · rintro (_ | _)
    · exact ⟨_, isOpen_lt continuous_const continuous_fst, fun p hp => hp.2.1, hC _⟩
    · exact ⟨_, isOpen_lt continuous_const continuous_fst, fun p hp => hp.2.1, hC _⟩

/-- `δ ≥ 1/r²` at each point where the instance is differentiable. -/
theorem creaseFun_delta {p : ℝ × ℝ} (hp : 0 < p.1) {L : ℝ × ℝ →L[ℝ] ℝ}
    (hL : HasFDerivAt creaseFun L p) :
    (1 : ℝ) ^ 2 / p.1 ^ 2 ≤ spacelikeDelta (L (1, 0)) (L (0, 1)) p.1 := by
  have hsc : Continuous fun q : ℝ × ℝ => Real.sin q.2 := Real.continuous_sin.comp continuous_snd
  rcases lt_trichotomy (Real.sin p.2) 0 with h | h | h
  · refine sinPiece_delta (s := -1) (by norm_num) hp (hL.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt hsc continuous_const).mem_nhds h] with q hq
    simp [creaseFun, sinPiece, abs_of_neg (show Real.sin q.2 < 0 from hq)]
  · exact absurd hL.differentiableAt (creaseFun_crease h)
  · refine sinPiece_delta (s := 1) (by norm_num) hp (hL.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_lt continuous_const hsc).mem_nhds h] with q hq
    simp [creaseFun, sinPiece, abs_of_pos (show 0 < Real.sin q.2 from hq)]

/-- **The hypotheses of the two items hold for a graph with creases**, for every `R > 0`:
`creaseFun` meets those of `surface_complete_one` with `C = 1`, its graph meets those of
`surface_complete_two` and of `completeSpace_graphE0_iff`, and it is not differentiable at
`(r, 0)`. -/
theorem creaseFun_instance (R : ℝ) :
    IsPiecewiseSpacelikeGraph creaseFun (stripSet R) ∧
      CompleteSpace (Causal.Flat.InducedLengthSpace 2 (regSet e0Open (graphE0 creaseFun R))) ∧
      CompleteSpace (Causal.Flat.PulledLength (graphDev creaseFun R)) ∧
      ∀ r : ℝ, ¬ DifferentiableAt ℝ creaseFun (r, 0) := by
  have h := surface_complete_one (R := R) one_pos
    (fun r θ => by simp [creaseFun, Real.sin_add_two_pi])
    (isPiecewiseC1_creaseFun R) fun p hp _ L hL => creaseFun_delta hp hL
  exact ⟨h.1, h.2, (completeSpace_graphE0_iff h.1).1 h.2,
    fun r => creaseFun_crease (by simp)⟩

/-- The hypotheses of `curve_extension` hold for `τ^R = 2 + sin θ`. -/
example : ContDiff ℝ ⊤ (fun θ : ℝ => 2 + Real.sin θ) ∧
    Periodic (fun θ : ℝ => 2 + Real.sin θ) (2 * π) ∧ ∀ θ : ℝ, 0 < 2 + Real.sin θ :=
  ⟨contDiff_const.add Real.contDiff_sin, fun θ => by simp [Real.sin_add_two_pi],
    fun θ => by linarith [Real.neg_one_le_sin θ]⟩

end Statements

end E0Surgery

end GX
