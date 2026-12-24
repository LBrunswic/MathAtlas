import GX.Lorentz.TimeStep
import GX.Lorentz.HawkingTime
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# BBS § 6.3, research: at every point, a smooth space-like cap above the level of a time function

Target `T-bbs-s6-metric-caps` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route `papers/bbs/NOTES-3+1.md`
N71 § 2). A tool for the second sentence of `bbsthm:stabletime` (`colI_v1.tex` l.2397–2398: « when a time function exists,
then there is a smooth time function »). No label is marked: that sentence is proved in
`GX/Lorentz/MetricTimeSmooth.lean`, not here. **0 `sorry`**, standard
axioms only.

> `(g, V)` a time-oriented Lorentzian metric on `X`, `T` a time function, `z ∈ X`; in every neighbourhood of `z` there is a
> chart `ℝ × ball` and a `C^∞` function `w` on the ball, of space-like graph, the graph passing below `z` and above the level
> `T = T(z)` at the edge of the ball. (the target)

## Main declarations

All in `GX.MetricDomination`; `T` is a time function in the sense of DEC-340, `LorentzMetric.IsTimeFunction`: continuous,
strictly increasing along the causal curves.
* **`LorentzMetric.IsMetricCap g V T z N ε ψ w r β κ η`**: `ψ` is a `C^∞` chart `X → ℝ × ℝⁿ`, of domain in `N`, `ψ(z) = 0`;
  `w` is `C^∞` on `ℝⁿ`; `−κ < w(0) < 0`; the graph of `w` over `|y| ≤ r` is space-like, and so are its translates by at most
  `κ`: `dt(v) > dw(dy(v))` and `dt(v) > 0` for `v` future causal; `T > T(z) + η` on the graph over `|y| = r`, on what is
  above it up to the ceiling `t = β`, and on the ceiling; `T > T(z) − ε` on the graph and above it.
* **`LorentzMetric.IsTimeFunction.exists_isMetricCap`**, the target: such a cap exists for every `z`, `N`, `ε > 0`.
  `exists_isMetricCap_of_dominates`: the same from one `g′ ≻ g`, with no separation nor countability.
* **`LorentzMetric.IsMetricCap.exists_capFun`**, what is made of a cap: `f : X → [0, 1]`, zero out of a compact set of `N` and
  where `T ≤ T(z) − ε`; on the open set `{T < T(z) + η}` it is `C^∞`, with `df(v) ≥ 0` for `v` future causal, and
  `df(v) > 0` where `0 < f < 1`; `0 < f(z) < 1`.
* **Limits.** `IsCapChart.exists_causalCurve_of_tendsto`: chains of time-like arcs from `z` for the metrics
  `(1 − aₙ) g + aₙ g′`, `aₙ → 0`, in a box, whose ends converge to `q`: a causal curve of `g` goes from `z` to `q`.
  `IsCapChart.exists_margin`: so for some `a > 0`, `T > T(z) + η` on the points that `(1 − a) g + a g′` reaches from `z` in
  the box, away from `z`.
* **Tools.** `exists_mix_inCone`, `IsCapChart.exists_cone_margin`: the room between the cones, uniform on compact sets;
  `exists_isCapChart`; `IsCapChart.exists_levelCurve`: a chain as a curve parametrised by `t`;
  `exists_lipschitz_boundary`; `exists_contDiff_approx`.
* **Instance** with all the hypotheses, the level of `T` with a corner: `plane_isTimeFunction_corner`,
  `plane_exists_isMetricCap`, the plane `x² − t²`, `T = t + |x|/2`. The cones of this metric do not vary: no instance with
  varying cones is given here.

The proof. Let `g_a = (1 − a) g + a g′`. By the limit argument, for `a` small `T` is above `T(z)`, with a margin, on the
future `W` of `z` for `g_a` in a box, away from `z`. `W` is the set above the graph of a Lipschitz `F`, `F(0) = 0`. A vector
`v` causal for `g` at a point, less `κ |v| ∂_t`, is time-like for `g_a` at all the near points; moving in this direction does not
leave `W`; so the increments of `F`, near `y`, in the direction `dy(v)`, are at most `dt(v) − κ |v|`, and those of `F ∗ ρ_ε`
too. So `w = F ∗ ρ_ε − 2ε` is space-like for `g`. The room comes from `g ≺ g_a`; the route of the target (`F` for `g`, `dF`
almost everywhere, the closed convex set of the covectors of the graphs that are not time-like) is not used.

## Hypothesis checklist

| the target | here |
|---|---|
| `(g, V)` a time-oriented `LorentzMetric` | ✓ `C^∞` metric, `V` continuous |
| `X` Hausdorff, second countable, no boundary, finite dimension | ✓ `T2Space`, `SigmaCompactSpace`, `BoundarylessManifold`; a second countable `X` of finite dimension is σ-compact |
| `T` a time function | ✓ of `g` alone; stable causality is not assumed |
| « in every neighbourhood of `z` a chart `ℝ × ball` » | ✓ `ψ.source ⊆ N`; `[−β, β]` × the closed ball of radius `r` is in the chart |
| `w` `C^∞` on the ball | ✓ on `ℝⁿ` |
| « space-like graph » | ✓ over the closed ball |
| « below `z` », « above the level at the edge » | ✓ `w(0) < 0`; `T > T(z) + η` |

## SCOPE (disclosed)

* **(a) Near the graph only.** The translates `t = w(y) + s` are space-like for `|s| ≤ κ`, not in the whole box: the cones vary
  with `t`, and of `κ` only `κ < β` is known. So the function made of a cap must be constant for `t − w ≥ κ`, as in
  `exists_capFun`; the function `g(t − w)` of `GX/Lorentz/TimeStep.lean`, with `g′ > 0` on the whole region, cannot be used as it is.
* **(b) Dimension.** `dim X = n + 1`, `n ≥ 0`. In dimension `1`, `ℝ⁰` is a point, `w` is a number and there is no edge: the
  statement holds, and says that `T(z) − ε < T` from just below `z` up to the ceiling, where `T > T(z) + η`. In dimension `0` there is no metric on `X ≠ ∅`.
* **(c) Boundary.** Nothing is claimed at a boundary.
* **(d) Not here**: the sum of the functions of caps, the smooth time function, the row.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

open Bundle Set TopologicalSpace Relation Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination

/-- The space `ℝⁿ` of the space coordinates. -/
local notation "𝔼 " n => EuclideanSpace ℝ (Fin n)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

namespace LorentzMetric

open scoped LorentzMetric

variable {g g' m : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x}

/-! ### § 1. The cones in one chart, at all the points of the chart -/

section Cones

/-- The change from the chart at `p` to the chart at `x₀`, on vectors, is continuous. -/
theorem continuousAt_toE_ofE {p x₀ : X} (hx : x₀ ∈ (extChartAt I p).source) (u₀ : E) :
    ContinuousAt (fun q : X × E => toE (I := I) x₀ q.1 (ofE p q.1 q.2)) (x₀, u₀) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  set e := trivializationAt E (TangentSpace I) p with he
  have h0 : ContinuousAt (fun q : X × E => (⟨q.1, ofE p q.1 q.2⟩ : TangentBundle I X)) (x₀, u₀) :=
    e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨mem_baseSet_iff.2 hx, trivial⟩)
  have h1 := ((FiberBundle.continuousAt_totalSpace E _).1 h0).2
  have hU : ∀ᶠ q : X × E in 𝓝 (x₀, u₀), q.1 ∈ (trivializationAt E (TangentSpace I) x₀).baseSet :=
    continuousAt_fst.eventually
      ((trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ x₀))
  refine h1.congr (hU.mono fun q hq => ?_)
  show _ = (trivializationAt E (TangentSpace I) x₀).linearMapAt ℝ q.1 _
  rw [Trivialization.coe_linearMapAt_of_mem _ hq]

/-- `g_x(u, u)`, `u` read in the chart at `p`, is continuous in `(x, u)`. -/
theorem continuousOn_val_ofE (g : LorentzMetric I X) (p : X) :
    ContinuousOn (fun q : X × E => g.val q.1 (ofE p q.1 q.2) (ofE p q.1 q.2)) ((extChartAt I p).source ×ˢ univ) := by
  rintro ⟨x₀, u₀⟩ ⟨hx, -⟩
  have h1 := continuousAt_toE_ofE hx u₀
  have hB : ContinuousAt (fun q : X × E => g.coordForm x₀ q.1) (x₀, u₀) :=
    (contMDiffAt_coordForm g x₀).continuousAt.comp_of_eq continuousAt_fst rfl
  have hs : ∀ᶠ q : X × E in 𝓝 (x₀, u₀), q.1 ∈ (extChartAt I x₀).source :=
    continuousAt_fst.eventually ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  refine (((hB.clm_apply h1).clm_apply h1).congr (hs.mono fun q hq => ?_)).continuousWithinAt
  show g.val q.1 (ofE x₀ q.1 (toE x₀ q.1 _)) (ofE x₀ q.1 (toE x₀ q.1 _)) = _
  rw [ofE_toE hq]

/-- `g_x(V, u)`, `u` read in the chart at `p`, is continuous in `(x, u)`. -/
theorem continuousOn_val_field (g : LorentzMetric I X) (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle I X)) (p : X) :
    ContinuousOn (fun q : X × E => g.val q.1 (V q.1) (ofE p q.1 q.2)) ((extChartAt I p).source ×ˢ univ) := by
  rintro ⟨x₀, u₀⟩ ⟨hx, -⟩
  have h1 := continuousAt_toE_ofE hx u₀
  have hB : ContinuousAt (fun q : X × E => g.coordForm x₀ q.1) (x₀, u₀) :=
    (contMDiffAt_coordForm g x₀).continuousAt.comp_of_eq continuousAt_fst rfl
  have hv : ContinuousAt (fun q : X × E => toE x₀ q.1 (V q.1)) (x₀, u₀) :=
    (continuousAt_toE hV x₀).comp_of_eq continuousAt_fst rfl
  have hs : ∀ᶠ q : X × E in 𝓝 (x₀, u₀), q.1 ∈ (extChartAt I x₀).source :=
    continuousAt_fst.eventually ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  refine (((hB.clm_apply hv).clm_apply h1).congr (hs.mono fun q hq => ?_)).continuousWithinAt
  show g.val q.1 (ofE x₀ q.1 (toE x₀ q.1 _)) (ofE x₀ q.1 (toE x₀ q.1 _)) = _
  rw [ofE_toE hq, ofE_toE hq]

/-- The closed cone of `g`, without `0`, is in the open cone of `m`, for `g ≺ m`. -/
theorem Dominates.inCone (h : g ≺ m) (hV : g.IsTimeOrientation V) {p x : X} (hx : x ∈ (extChartAt I p).source) {u : E}
    (hu : u ≠ 0) (hc : g.InClosedCone V p x u) : m.InCone V p x u := by
  have hne := ofE_ne_zero hx hu
  exact h.future (hV.timelike x) ⟨hne, hc.1⟩ (lt_of_le_of_ne hc.2 ((hV.timelike x).val_ne_zero ⟨hne, hc.1⟩))

/-- **Over a compact set of a chart the metrics `(1 − b) g + b g′`, `b` small, are as near `g` as one wants**: their closed
cones are in the open cones of a given `m ≻ g`. -/
theorem exists_mix_inCone [FiniteDimensional ℝ E] (hV : g.IsTimeOrientation V) (h : g ≺ g') (hm : g ≺ m) {p : X} {K : Set X}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt I p).source) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1), b < b₀ → ∀ x ∈ K, ∀ u : E, u ≠ 0 →
      (mix h b hb).InClosedCone V p x u → m.InCone V p x u := by
  have key : ∀ᶠ b : ℝ in 𝓝 0, ∀ q ∈ K ×ˢ Metric.sphere (0 : E) 1,
      (1 - b) * g.val q.1 (ofE p q.1 q.2) (ofE p q.1 q.2) + b * g'.val q.1 (ofE p q.1 q.2) (ofE p q.1 q.2) ≤ 0 →
      (1 - b) * g.val q.1 (V q.1) (ofE p q.1 q.2) + b * g'.val q.1 (V q.1) (ofE p q.1 q.2) ≤ 0 →
      m.InCone V p q.1 q.2 := by
    refine (hK.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually fun ⟨x, u⟩ ⟨hx, hu⟩ => ?_
    have hx' : x ∈ (extChartAt I p).source := hKs hx
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have hO : (extChartAt I p).source ×ˢ (univ : Set E) ∈ 𝓝 (x, u) :=
      ((isOpen_extChartAt_source p).prod isOpen_univ).mem_nhds ⟨hx', trivial⟩
    have h2 : ContinuousAt (fun s : ℝ × X × E => s.2) (0, x, u) := continuousAt_snd
    have hf : ContinuousAt (fun s : ℝ × X × E => s.1) (0, x, u) := continuousAt_fst
    have c1 := ((continuousOn_val_ofE g p).continuousAt hO).comp_of_eq h2 rfl
    have c2 := ((continuousOn_val_ofE g' p).continuousAt hO).comp_of_eq h2 rfl
    have c3 := ((continuousOn_val_ofE m p).continuousAt hO).comp_of_eq h2 rfl
    have d1 := ((continuousOn_val_field g hV.continuous p).continuousAt hO).comp_of_eq h2 rfl
    have d2 := ((continuousOn_val_field g' hV.continuous p).continuousAt hO).comp_of_eq h2 rfl
    have d3 := ((continuousOn_val_field m hV.continuous p).continuousAt hO).comp_of_eq h2 rfl
    have k1 := (((continuousAt_const (y := (1 : ℝ))).sub hf).mul c1).add (hf.mul c2)
    have k2 := (((continuousAt_const (y := (1 : ℝ))).sub hf).mul d1).add (hf.mul d2)
    by_cases hc : g.InClosedCone V p x u
    · have h3 := hm.inCone hV hx' hu0 hc
      filter_upwards [c3.eventually_lt_const h3.1, d3.eventually_lt_const h3.2] with s h4 h5 _ _
      exact ⟨h4, h5⟩
    · have h3 : 0 < g.val x (ofE p x u) (ofE p x u) ∨ 0 < g.val x (V x) (ofE p x u) := by
        by_contra hn
        push Not at hn
        exact hc hn
      rcases h3 with h3 | h3
      · filter_upwards [k1.eventually_const_lt (u := 0) (by simpa using h3)] with s h4 h5
        exact absurd h5 (not_le.2 h4)
      · filter_upwards [k2.eventually_const_lt (u := 0) (by simpa using h3)] with s h4 _ h5
        exact absurd h5 (not_le.2 h4)
  obtain ⟨b₀, hb₀, hb⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨b₀, hb₀, fun b hb1 hbb x hx u hu hc => ?_⟩
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := hc.smul (inv_pos.2 hu').le
  have h5 := (hb (y := b) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hb1.1]; exact hbb) (x, ‖u‖⁻¹ • u)
    ⟨hx, by simp [norm_smul, hu'.ne']⟩ h1.1 h1.2).smul hu'
  rwa [smul_smul, mul_inv_cancel₀ hu'.ne', one_smul] at h5

end Cones

/-! ### § 2. A chart in time and space coordinates -/

section Chart

variable {n : ℕ}

/-- **A chart `ψ` to `ℝ × ℝⁿ` adapted to `g ≺ g′` at `z`**: up to a linear map it is the chart of `X` at `z`; it sends `z`
to `0`, and its target contains the box of size `R` about `0`. In this box `|ẏ| ≤ ṫ`, `ṫ > 0`, is in the open future cone of
`g`, and the closed future cone of `g′` is in `|ẏ| ≤ C ṫ`. -/
structure IsCapChart (g g' : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (z : X) (L : E ≃L[ℝ] ℝ × 𝔼 n)
    (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (C R : ℝ) : Prop where
  source_subset : ψ.source ⊆ (extChartAt I z).source
  apply : ∀ x ∈ ψ.source, ψ x = L (extChartAt I z x - extChartAt I z z)
  mem : z ∈ ψ.source
  R_pos : 0 < R
  C_pos : 0 < C
  box : Metric.closedBall 0 R ⊆ ψ.target
  inner_cone : ∀ q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R, ∀ v : ℝ × 𝔼 n, 0 < v.1 → ‖v.2‖ ≤ v.1 →
    g.InCone V z (ψ.symm q) (L.symm v)
  outer_cone : ∀ q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R, ∀ v : ℝ × 𝔼 n, v ≠ 0 →
    g'.InClosedCone V z (ψ.symm q) (L.symm v) → 0 < v.1 ∧ ‖v.2‖ ≤ C * v.1

theorem exists_isCapChart [FiniteDimensional ℝ E] [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) (h : g ≺ g')
    (hn : Module.finrank ℝ E = n + 1) (z : X) {N : Set X} (hN : N ∈ 𝓝 z) :
    ∃ (L : E ≃L[ℝ] ℝ × 𝔼 n) (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (C R : ℝ), ψ.source ⊆ N ∧
      g.IsCapChart g' V z L ψ C R := by
  have hV' := h.isTimeOrientation hV
  have hz : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  set φ := extChartAt I z with hφ
  set e₀ := toE z z (V z) with he₀
  have hVe : ofE z z e₀ = V z := ofE_toE hz _
  have hb0 : g'.val z (V z) (V z) < 0 := hV'.timelike z
  -- the time form
  set ℓ : E →L[ℝ] ℝ := (g'.val z (V z) (V z))⁻¹ • (g'.val z (V z)).comp (ofE z z) with hℓ
  have hℓa : ∀ u, ℓ u = (g'.val z (V z) (V z))⁻¹ * g'.val z (V z) (ofE z z u) := fun u => rfl
  have hℓe : ℓ e₀ = 1 := by rw [hℓa, hVe, inv_mul_cancel₀ hb0.ne]
  have hℓpos : ∀ u : E, u ≠ 0 → g'.InClosedCone V z z u → 0 < ℓ u := fun u hu hc => by
    have h1 : g'.val z (V z) (ofE z z u) < 0 :=
      lt_of_le_of_ne hc.2 ((hV'.timelike z).val_ne_zero ⟨ofE_ne_zero hz hu, hc.1⟩)
    rw [hℓa]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hb0) h1
  -- the inner cone
  have hin : g.InCone V z z e₀ := by refine ⟨?_, ?_⟩ <;> rw [hVe] <;> exact hV.timelike z
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (by simpa only [nhds_prod_eq] using eventually_inCone hV hin)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1 hQ
  -- the outer cone
  obtain ⟨μ, hμ, hμP⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ x in 𝓝 z, ∀ u ∈ Metric.sphere (0 : E) 1, g'.InClosedCone V z x u → μ < ℓ u := by
    obtain ⟨μ, hμ, hμ'⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ u ∈ Metric.sphere (0 : E) 1, g'.InClosedCone V z z u → μ < ℓ u := by
      have hc : IsCompact (Metric.sphere (0 : E) 1 ∩ {u | g'.InClosedCone V z z u}) :=
        (isCompact_sphere _ _).inter_right (isClosed_inClosedCone g' V z z)
      rcases (Metric.sphere (0 : E) 1 ∩ {u | g'.InClosedCone V z z u}).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, fun u hu hu' => absurd (h0.subset (show u ∈ Metric.sphere (0 : E) 1 ∩ {u | g'.InClosedCone V z z u} from ⟨hu, hu'⟩)) (by simp)⟩
      · obtain ⟨u₁, ⟨hu1, hu2⟩, hmin⟩ := hc.exists_isMinOn h0 ℓ.continuous.continuousOn
        have h1 := hℓpos u₁ (by rintro rfl; simp at hu1) hu2
        exact ⟨ℓ u₁ / 2, half_pos h1, fun u hu hu' => (half_lt_self h1).trans_le (hmin ⟨hu, hu'⟩)⟩
    refine ⟨μ, hμ, (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu => ?_⟩
    by_cases hc : g'.InClosedCone V z z u
    · have h1 : ContinuousAt (fun s : X × E => ℓ s.2) (z, u) := by fun_prop
      exact (h1.eventually_const_lt (hμ' u hu hc)).mono fun _ hs _ => hs
    · have h2 : 0 < g'.val z (ofE z z u) (ofE z z u) ∨ 0 < g'.val z (V z) (ofE z z u) := by
        by_contra hn
        push Not at hn
        exact hc hn
      refine (eventually_pos hV' h2).mono fun s hs hs' => ?_
      rcases hs with hs | hs
      · exact absurd hs'.1 (not_le.2 hs)
      · exact absurd hs'.2 (not_le.2 hs)
  -- the linear map
  have hker : Module.finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (ℓ : E →ₗ[ℝ] ℝ)
    have h2 : LinearMap.range (ℓ : E →ₗ[ℝ] ℝ) = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨t • e₀, by simp [hℓe]⟩
    rw [h2, finrank_top, Module.finrank_self, hn] at h1
    omega
  let A : (𝔼 n) ≃L[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [hker]; simp)
  set A' : (𝔼 n) →L[ℝ] E := (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)).subtypeL.comp (A : (𝔼 n) →L[ℝ] _) with hA'
  have hA0 : ∀ y, ℓ (A' y) = 0 := fun y => (A y).2
  have hAi : ∀ y, A' y = 0 → y = 0 := fun y hy => A.injective (Subtype.ext (by rw [map_zero]; exact hy))
  set c : ℝ := δ / (2 * (‖A'‖ + 1)) with hc
  have hA1 : 0 < ‖A'‖ + 1 := by positivity
  have hc0 : 0 < c := by positivity
  let T : (ℝ × 𝔼 n) →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)).smulRight e₀ + (c • A').comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))
  have hT : ∀ v, T v = v.1 • e₀ + c • A' v.2 := fun v => rfl
  have hℓT : ∀ v, ℓ (T v) = v.1 := fun v => by rw [hT]; simp [hℓe, hA0]
  have hTi : Function.Injective (T : (ℝ × 𝔼 n) →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : T v = 0 := hv
    have h1 : v.1 = 0 := by rw [← hℓT, hv', map_zero]
    rw [hT, h1, zero_smul, zero_add] at hv'
    exact Prod.ext h1 (hAi _ ((smul_eq_zero.1 hv').resolve_left hc0.ne'))
  have hTb : Function.Bijective (T : (ℝ × 𝔼 n) →ₗ[ℝ] E) :=
    ⟨hTi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn, add_comm])).1 hTi⟩
  let L : E ≃L[ℝ] ℝ × 𝔼 n := (LinearEquiv.ofBijective _ hTb).toContinuousLinearEquiv.symm
  have hLs : ∀ v, L.symm v = T v := fun v => rfl
  have hL1 : ∀ u, (L u).1 = ℓ u := fun u => by rw [← hℓT, ← hLs, L.symm_apply_apply]
  -- the chart
  obtain ⟨r, hr, hrt, hrP⟩ := exists_chart_ball (I := I) (hP.and (hμP.and (eventually_mem_set.2 hN)))
  let ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n) :=
    { toFun := fun x => L (φ x - φ z)
      invFun := fun q => φ.symm (φ z + L.symm q)
      source := φ.source ∩ φ ⁻¹' Metric.ball (φ z) r
      target := (fun q => φ z + L.symm q) ⁻¹' Metric.ball (φ z) r
      map_source' := fun x hx => by
        show φ z + L.symm (L (φ x - φ z)) ∈ Metric.ball (φ z) r
        rw [L.symm_apply_apply, add_sub_cancel]; exact hx.2
      map_target' := fun q hq => ⟨φ.map_target (hrt hq), by
        show φ (φ.symm _) ∈ Metric.ball (φ z) r
        rw [φ.right_inv (hrt hq)]; exact hq⟩
      left_inv' := fun x hx => by
        show φ.symm (φ z + L.symm (L (φ x - φ z))) = x
        rw [L.symm_apply_apply, add_sub_cancel, φ.left_inv hx.1]
      right_inv' := fun q hq => by
        show L (φ (φ.symm (φ z + L.symm q)) - φ z) = q
        rw [φ.right_inv (hrt hq), add_sub_cancel_left, L.apply_symm_apply]
      open_source := (continuousOn_extChartAt z).isOpen_inter_preimage (isOpen_extChartAt_source z) Metric.isOpen_ball
      open_target := Metric.isOpen_ball.preimage (by fun_prop)
      continuousOn_toFun := L.continuous.comp_continuousOn
        (((continuousOn_extChartAt z).mono inter_subset_left).sub continuousOn_const)
      continuousOn_invFun := (continuousOn_extChartAt_symm z).comp (by fun_prop) fun q hq => hrt hq }
  have hψt : ∀ q ∈ ψ.target, φ z + L.symm q ∈ Metric.ball (φ z) r := fun q hq => hq
  obtain ⟨R, hR, hRt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds (show (0 : ℝ × 𝔼 n) ∈ ψ.target from by
    show φ z + L.symm 0 ∈ Metric.ball (φ z) r
    rw [map_zero, add_zero]; exact Metric.mem_ball_self hr))
  set C := (‖(L : E →L[ℝ] ℝ × 𝔼 n)‖ + 1) / μ with hC
  have hC0 : 0 < C := by positivity
  refine ⟨L, ψ, C, R, fun x hx => ?_, fun x hx => hx.1, fun x _ => rfl, ⟨hz, Metric.mem_ball_self hr⟩, hR, hC0, hRt,
    fun q hq v hv0 hv => ?_, fun q hq v hv hcv => ?_⟩
  · have := (hrP _ hx.2).2.2
    rwa [φ.left_inv hx.1] at this
  · have h1 := (hrP _ (hψt q (hRt hq))).1
    have h2 : Q (v.1⁻¹ • L.symm v) := by
      refine hδQ ?_
      rw [hLs, hT, smul_add, smul_smul, inv_mul_cancel₀ hv0.ne', one_smul, dist_self_add_left, smul_smul, norm_smul]
      have h3 : ‖A' v.2‖ ≤ ‖A'‖ * v.1 := (A'.le_opNorm _).trans (by gcongr)
      have h4 : ‖v.1⁻¹ * c‖ = v.1⁻¹ * c := Real.norm_of_nonneg (by positivity)
      rw [h4]
      calc v.1⁻¹ * c * ‖A' v.2‖ ≤ v.1⁻¹ * c * (‖A'‖ * v.1) := by gcongr
        _ = c * ‖A'‖ := by field_simp
        _ < c * (2 * (‖A'‖ + 1)) := by gcongr; linarith [norm_nonneg A']
        _ = δ := by rw [hc]; field_simp
    have h3 := (hPQ h1 h2).smul hv0
    rwa [smul_smul, mul_inv_cancel₀ hv0.ne', one_smul] at h3
  · have h1 := (hrP _ (hψt q (hRt hq))).2.1
    set u := L.symm v with hu
    have hu0 : u ≠ 0 := fun h0 => hv (by rw [← L.apply_symm_apply v, ← hu, h0, map_zero])
    have hn' : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have h2 := h1 (‖u‖⁻¹ • u) (by simp [norm_smul, hn'.ne']) (hcv.smul (inv_pos.2 hn').le)
    have hv1 : v.1 = ℓ u := by rw [← hL1, hu, L.apply_symm_apply]
    rw [map_smul, smul_eq_mul, ← hv1, inv_mul_eq_div, lt_div_iff₀ hn'] at h2
    refine ⟨(mul_pos hμ hn').trans h2, ?_⟩
    have h3 : ‖v‖ ≤ ‖(L : E →L[ℝ] ℝ × 𝔼 n)‖ * ‖u‖ := by
      have := (L : E →L[ℝ] ℝ × 𝔼 n).le_opNorm u
      rwa [show (L : E →L[ℝ] ℝ × 𝔼 n) u = v from L.apply_symm_apply v] at this
    have h4 : ‖v.2‖ ≤ (‖(L : E →L[ℝ] ℝ × 𝔼 n)‖ + 1) * ‖u‖ :=
      (norm_snd_le v).trans (h3.trans (by gcongr; linarith))
    refine h4.trans ?_
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hμ, mul_assoc]
    gcongr
    linarith

/-! ### § 3. The curves of the chart -/

namespace IsCapChart

variable {z : X} {L : E ≃L[ℝ] ℝ × 𝔼 n} {ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)} {C R : ℝ}
  (hc : g.IsCapChart g' V z L ψ C R)
include hc

theorem extChartAt_symm {q : ℝ × 𝔼 n} (hq : q ∈ ψ.target) :
    extChartAt I z (ψ.symm q) = extChartAt I z z + L.symm q := by
  have h1 := hc.apply _ (ψ.map_target hq)
  rw [ψ.right_inv hq] at h1
  have h2 := congrArg L.symm h1
  rw [L.symm_apply_apply] at h2
  rw [h2, add_sub_cancel]

theorem apply_self : ψ z = 0 := by rw [hc.apply _ hc.mem, sub_self, map_zero]

theorem symm_zero : ψ.symm 0 = z := by rw [← hc.apply_self, ψ.left_inv hc.mem]

/-- A segment of the chart whose direction is in the open cones is a time-like arc. -/
theorem chron_segment [BoundarylessManifold I X] {O : Set (ℝ × 𝔼 n)} (hO : O ⊆ ψ.target) {q q' : ℝ × 𝔼 n}
    (hs : ∀ p ∈ segment ℝ q q', p ∈ O ∧ m.InCone V z (ψ.symm p) (L.symm (q' - q))) :
    m.Chron V (ψ.source ∩ ψ ⁻¹' O) (ψ.symm q) (ψ.symm q') := by
  have hq := hO (hs q (left_mem_segment ℝ q q')).1
  have hq' := hO (hs q' (right_mem_segment ℝ q q')).1
  refine .single (isTimelikeArc_segment (p := z) (hc.source_subset (ψ.map_target hq))
    (hc.source_subset (ψ.map_target hq')) fun y hy => ?_)
  rw [hc.extChartAt_symm hq, hc.extChartAt_symm hq'] at hy ⊢
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ segment ℝ q q', extChartAt I z z + L.symm p = y := by
    rw [segment_eq_image'] at hy ⊢
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨_, ⟨t, ht, rfl⟩, by simp [add_assoc]⟩
  obtain ⟨h1, h2⟩ := hs p hp
  have h3 := hc.extChartAt_symm (hO h1)
  have h4 := hc.source_subset (ψ.map_target (hO h1))
  have h5 : (extChartAt I z).symm (extChartAt I z z + L.symm p) = ψ.symm p := by
    rw [← h3, (extChartAt I z).left_inv h4]
  refine ⟨by rw [← h3]; exact (extChartAt I z).map_source h4, ?_, ?_⟩
  · rw [h5]; exact ⟨ψ.map_target (hO h1), by rw [mem_preimage, ψ.right_inv (hO h1)]; exact h1⟩
  · rw [h5, add_sub_add_left_eq_sub, ← map_sub]; exact h2

/-- The differential of a linear function of the coordinates. -/
theorem hasMFDerivAt_linear {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (Λ : (ℝ × 𝔼 n) →L[ℝ] F) {x : X}
    (hx : x ∈ ψ.source) : HasMFDerivAt I 𝓘(ℝ, F) (fun x => Λ (ψ x)) x ((Λ.comp (L : E →L[ℝ] ℝ × 𝔼 n)).comp (toE z x)) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hx' : x ∈ (chartAt H z).source := by rw [← extChartAt_source I z]; exact hc.source_subset hx
  have h1 := (mdifferentiableAt_extChartAt (I := I) hx').hasMFDerivAt
  have h2 : HasFDerivAt (fun e : E => Λ (L (e - extChartAt I z z))) (Λ.comp (L : E →L[ℝ] ℝ × 𝔼 n)) (extChartAt I z x) :=
    (Λ.comp (L : E →L[ℝ] ℝ × 𝔼 n)).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)
  rw [toE, TangentBundle.continuousLinearMapAt_trivializationAt hx']
  refine (h2.hasMFDerivAt.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [ψ.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, hc.apply y hy]

/-- The coordinates `(ṫ, ẏ)` of a causal future vector of a metric `m ≺ g′`: `ṫ > 0` and `|ẏ| ≤ C ṫ`. -/
theorem outer_vector (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {x : X} (hx : x ∈ ψ.source)
    (hxR : ψ x ∈ Metric.closedBall 0 R) {v : TangentSpace I x} (hv : m.IsCausal v) (hVv : m.val x (V x) v < 0) :
    0 < (L (toE z x v)).1 ∧ ‖(L (toE z x v)).2‖ ≤ C * (L (toE z x v)).1 := by
  have h1 := hm.future (hVm.timelike x) hv hVv
  refine hc.outer_cone (ψ x) hxR _ (fun h0 => ?_) ?_
  · have h2 : toE z x v = 0 := by rw [← L.symm_apply_apply (toE z x v), h0, map_zero]
    have h3 := ofE_toE (hc.source_subset hx) v
    rw [h2, map_zero] at h3
    exact hv.1 h3.symm
  · rw [ψ.left_inv hx, L.symm_apply_apply]
    refine ⟨?_, ?_⟩ <;> rw [ofE_toE (hc.source_subset hx)]
    · exact le_of_lt h1.1
    · exact h1.2.le

theorem linear_lt (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {U : Set X} (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R)
    {x y : X} (h : m.Chron V U x y) (Λ : (ℝ × 𝔼 n) →L[ℝ] ℝ) (hΛ : ∀ v : ℝ × 𝔼 n, 0 < v.1 → ‖v.2‖ ≤ C * v.1 → 0 < Λ v) :
    Λ (ψ x) < Λ (ψ y) := by
  refine h.lt (f := fun x => Λ (ψ x)) (fun x hx => (hc.hasMFDerivAt_linear Λ (hU hx).1).mdifferentiableAt)
    fun x hx v hv hVv => ?_
  rw [dreal, (hc.hasMFDerivAt_linear Λ (hU hx).1).mfderiv]
  have h1 := hc.outer_vector hm hVm (hU hx).1 (hU hx).2 (IsTimelike.isCausal hv) hVv
  exact hΛ _ h1.1 h1.2

/-- Along the chains of the box the time increases, and the slope is at most `C`. -/
theorem chord (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {U : Set X} (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R)
    {x y : X} (h : m.Chron V U x y) : (ψ x).1 < (ψ y).1 ∧ ‖(ψ y).2 - (ψ x).2‖ ≤ C * ((ψ y).1 - (ψ x).1) := by
  have h1 := hc.linear_lt hm hVm hU h (ContinuousLinearMap.fst ℝ ℝ (𝔼 n)) fun v hv _ => hv
  refine ⟨h1, le_of_forall_pos_lt_add fun ε hε => ?_⟩
  have h1' : 0 < (ψ y).1 - (ψ x).1 := sub_pos.2 h1
  set d := (ψ y).2 - (ψ x).2 with hd
  set k := ε / ((ψ y).1 - (ψ x).1) with hk
  have hk0 : 0 < k := div_pos hε h1'
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]; have := mul_pos hc.C_pos h1'; positivity
  have hd1 : 0 < ‖d‖ := norm_pos_iff.2 hd0
  have h2 := hc.linear_lt hm hVm hU h (((C + k) * ‖d‖) • ContinuousLinearMap.fst ℝ ℝ (𝔼 n) -
    (innerSL ℝ d).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))) fun v hv hv' => by
      show 0 < (C + k) * ‖d‖ * v.1 - inner ℝ d v.2
      have h3 := real_inner_le_norm d v.2
      nlinarith [mul_pos (mul_pos hk0 hd1) hv, mul_le_mul_of_nonneg_left hv' hd1.le]
  have h2' : (C + k) * ‖d‖ * (ψ x).1 - inner ℝ d (ψ x).2 < (C + k) * ‖d‖ * (ψ y).1 - inner ℝ d (ψ y).2 := h2
  have h4 : inner ℝ d (ψ y).2 - inner ℝ d (ψ x).2 = ‖d‖ * ‖d‖ := by
    rw [← inner_sub_right, ← hd, real_inner_self_eq_norm_mul_norm]
  have h5 : k * ((ψ y).1 - (ψ x).1) = ε := div_mul_cancel₀ _ h1'.ne'
  have h6 : ‖d‖ * ‖d‖ < ‖d‖ * (C * ((ψ y).1 - (ψ x).1) + ε) := by rw [← h5]; nlinarith
  exact lt_of_mul_lt_mul_left h6 hd1.le

/-- **A chain read at each time**: a chain of arcs of the box is a curve `γ` with `t(γ(t)) = t`, and any two of its points
are joined by a chain in every set that contains the part of `γ` between them. -/
theorem exists_levelCurve (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {U : Set X}
    (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R) {x y : X} (h : m.Chron V U x y) :
    ∃ γ : ℝ → X, γ (ψ x).1 = x ∧ γ (ψ y).1 = y ∧ (∀ t ∈ Icc (ψ x).1 (ψ y).1, γ t ∈ U ∧ (ψ (γ t)).1 = t) ∧
      ∀ t ∈ Icc (ψ x).1 (ψ y).1, ∀ t' ∈ Icc (ψ x).1 (ψ y).1, t < t' → ∀ O : Set X, (∀ r ∈ Icc t t', γ r ∈ O) →
        m.Chron V O (γ t) (γ t') := by
  have harc : ∀ a b, (∃ c, m.IsTimelikeArc V U c a b) → ∃ γ : ℝ → X, γ (ψ a).1 = a ∧ γ (ψ b).1 = b ∧
      (∀ t ∈ Icc (ψ a).1 (ψ b).1, γ t ∈ U ∧ (ψ (γ t)).1 = t) ∧
      ∀ t ∈ Icc (ψ a).1 (ψ b).1, ∀ t' ∈ Icc (ψ a).1 (ψ b).1, t < t' → ∀ O : Set X, (∀ r ∈ Icc t t', γ r ∈ O) →
        m.Chron V O (γ t) (γ t') := by
    rintro a b ⟨c, hca⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hmono : StrictMonoOn (fun s => (ψ (c s)).1) (Icc 0 1) := fun s hs t ht hst =>
      (hc.chord hm hVm hU (.single ⟨_, hca.piece hs ht hst (hca.1.mapsTo.mono_left (Icc_subset_Icc hs.1 ht.2))⟩)).1
    have hcont : ContinuousOn (fun s => (ψ (c s)).1) (Icc 0 1) :=
      continuous_fst.comp_continuousOn (ψ.continuousOn.comp hca.1.contMDiffOn.continuousOn
        fun s hs => (hU (hca.1.mapsTo hs)).1)
    have hivt : ∀ t ∈ Icc (ψ a).1 (ψ b).1, ∃ s ∈ Icc (0 : ℝ) 1, (ψ (c s)).1 = t := fun t ht => by
      have := intermediate_value_Icc zero_le_one hcont
      rw [hca.1.left, hca.1.right] at this
      exact this ht
    choose! σ hσ hσ' using hivt
    have hab : (ψ a).1 ≤ (ψ b).1 := (hc.chord hm hVm hU (.single ⟨c, hca⟩)).1.le
    have ha := left_mem_Icc.2 hab
    have hb := right_mem_Icc.2 hab
    refine ⟨fun t => c (σ t), ?_, ?_, fun t ht => ⟨hca.1.mapsTo (hσ t ht), hσ' t ht⟩, fun t ht t' ht' htt O hO => ?_⟩
    · show c (σ _) = a
      rw [hmono.injOn (hσ _ ha) h0 (by simp only [hσ' _ ha, hca.1.left]), hca.1.left]
    · show c (σ _) = b
      rw [hmono.injOn (hσ _ hb) h1 (by simp only [hσ' _ hb, hca.1.right]), hca.1.right]
    · have hlt : σ t < σ t' := (hmono.lt_iff_lt (hσ t ht) (hσ t' ht')).1 (by simpa only [hσ' t ht, hσ' t' ht'] using htt)
      refine .single ⟨_, hca.piece (hσ t ht) (hσ t' ht') hlt fun r hr => ?_⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨(hσ t ht).1.trans hr.1, hr.2.trans (hσ t' ht').2⟩
      have k1 : t ≤ (ψ (c r)).1 := by
        have := hmono.monotoneOn (hσ t ht) hr' hr.1
        simpa only [hσ' t ht] using this
      have k2 : (ψ (c r)).1 ≤ t' := by
        have := hmono.monotoneOn hr' (hσ t' ht') hr.2
        simpa only [hσ' t' ht'] using this
      have k3 : (ψ (c r)).1 ∈ Icc (ψ a).1 (ψ b).1 := ⟨ht.1.trans k1, k2.trans ht'.2⟩
      have k4 : c (σ (ψ (c r)).1) ∈ O := hO _ ⟨k1, k2⟩
      rwa [hmono.injOn (hσ _ k3) hr' (hσ' _ k3)] at k4
  change TransGen _ x y at h
  induction h with
  | single h => exact harc _ _ h
  | @tail b y h1 h2 ih =>
    obtain ⟨γ₁, a1, a2, a3, a4⟩ := ih
    obtain ⟨γ₂, b1, b2, b3, b4⟩ := harc _ _ h2
    have hxb := (hc.chord hm hVm hU h1).1
    have hby := (hc.chord hm hVm hU (.single h2)).1
    set γ : ℝ → X := fun t => if t ≤ (ψ b).1 then γ₁ t else γ₂ t with hγ
    have e1 : ∀ t, t ≤ (ψ b).1 → γ t = γ₁ t := fun t ht => if_pos ht
    have e2 : ∀ t, (ψ b).1 ≤ t → γ t = γ₂ t := fun t ht => by
      rcases ht.eq_or_lt with rfl | h
      · rw [e1 _ le_rfl, a2, b1]
      · exact if_neg (not_le.2 h)
    refine ⟨γ, by rw [e1 _ hxb.le, a1], by rw [e2 _ hby.le, b2], fun t ht => ?_, fun t ht t' ht' htt O hO => ?_⟩
    · rcases le_total t (ψ b).1 with h | h
      · rw [e1 t h]; exact a3 t ⟨ht.1, h⟩
      · rw [e2 t h]; exact b3 t ⟨h, ht.2⟩
    · rcases le_or_gt t' (ψ b).1 with k | k
      · rw [e1 _ k, e1 _ (htt.le.trans k)]
        exact a4 t ⟨ht.1, htt.le.trans k⟩ t' ⟨ht'.1, k⟩ htt O fun r hr => e1 r (hr.2.trans k) ▸ hO r hr
      rcases le_or_gt (ψ b).1 t with k' | k'
      · rw [e2 _ k.le, e2 _ k']
        exact b4 t ⟨k', ht.2⟩ t' ⟨k.le, ht'.2⟩ htt O fun r hr => e2 r (k'.trans hr.1) ▸ hO r hr
      · have p1 := a4 t ⟨ht.1, k'.le⟩ _ (right_mem_Icc.2 hxb.le) k' O fun r hr =>
          e1 r hr.2 ▸ hO r ⟨hr.1, hr.2.trans k.le⟩
        have p2 := b4 _ (left_mem_Icc.2 hby.le) t' ⟨k.le, ht'.2⟩ k O fun r hr =>
          e2 r hr.1 ▸ hO r ⟨k'.le.trans hr.1, hr.2⟩
        rw [a2] at p1
        rw [b1] at p2
        rw [e1 _ k'.le, e2 _ k.le]
        exact p1.trans p2

/-- **A chain is a Lipschitz causal curve over `[0, 1]`**, with a constant that depends on the box only. -/
theorem exists_causalCurve (hm : m ≺ g') (hVm : m.IsTimeOrientation V) {U : Set X}
    (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R) {x y : X} (h : m.Chron V U x y) :
    ∃ Γ : ℝ → ℝ × 𝔼 n, Γ 0 = ψ x ∧ Γ 1 = ψ y ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ Metric.closedBall 0 R) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (Γ s) (Γ t) ≤ (1 + C) * (2 * R) * |s - t|) ∧
      m.IsCausalCurveOn V (Icc 0 1) fun s => ψ.symm (Γ s) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hc.exists_levelCurve hm hVm hU h
  obtain ⟨hlt, -⟩ := hc.chord hm hVm hU h
  set a := (ψ x).1 with ha
  set b := (ψ y).1 with hb
  have hab : 0 < b - a := sub_pos.2 hlt
  have hθ : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs =>
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hC := hc.C_pos
  have hR := hc.R_pos
  have hba : b - a ≤ 2 * R := by
    have k1 := (hU (h3 a (left_mem_Icc.2 hlt.le)).1).2
    have k2 := (hU (h3 b (right_mem_Icc.2 hlt.le)).1).2
    rw [h1, mem_preimage, mem_closedBall_zero_iff] at k1
    rw [h2, mem_preimage, mem_closedBall_zero_iff] at k2
    have k3 := (norm_fst_le _).trans k1
    have k4 := (norm_fst_le _).trans k2
    rw [Real.norm_eq_abs] at k3 k4
    linarith [(abs_le.1 k3).1, (abs_le.1 k4).2]
  have hsrc : ∀ s ∈ Icc (0 : ℝ) 1, γ (a + s * (b - a)) ∈ ψ.source := fun s hs => (hU (h3 _ (hθ s hs)).1).1
  -- the Lipschitz constant
  have hlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t →
      dist (ψ (γ (a + s * (b - a)))) (ψ (γ (a + t * (b - a)))) ≤ (1 + C) * (2 * R) * |s - t| := fun s hs t ht hst => by
    have hlt' : a + s * (b - a) < a + t * (b - a) := by nlinarith
    have k1 := hc.chord hm hVm (U := U) hU (h4 _ (hθ s hs) _ (hθ t ht) hlt' U fun r hr =>
      (h3 r ⟨(hθ s hs).1.trans hr.1, hr.2.trans (hθ t ht).2⟩).1)
    rw [(h3 _ (hθ s hs)).2, (h3 _ (hθ t ht)).2] at k1
    have k2 : a + t * (b - a) - (a + s * (b - a)) = (t - s) * (b - a) := by ring
    have k3 : (t - s) * (b - a) ≤ (2 * R) * (t - s) := by nlinarith
    have k4 : 0 ≤ (t - s) * (b - a) := by nlinarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hst), dist_comm, dist_eq_norm, Prod.norm_def, max_le_iff]
    constructor
    · rw [Prod.fst_sub, (h3 _ (hθ s hs)).2, (h3 _ (hθ t ht)).2, k2, Real.norm_of_nonneg k4]
      nlinarith [mul_nonneg hC.le k4, mul_nonneg hC.le (sub_nonneg.2 k3)]
    · rw [Prod.snd_sub]
      refine k1.2.trans ?_
      rw [k2]
      nlinarith [mul_nonneg hC.le k4, mul_nonneg hC.le (sub_nonneg.2 k3)]
  have hlip' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (ψ (γ (a + s * (b - a)))) (ψ (γ (a + t * (b - a)))) ≤ (1 + C) * (2 * R) * |s - t| := fun s hs t ht => by
    rcases lt_trichotomy s t with h | h | h
    · exact hlip s hs t ht h
    · rw [h, dist_self]; positivity
    · rw [dist_comm, abs_sub_comm]; exact hlip t ht s hs h
  have hcont : ContinuousOn (fun s => ψ (γ (a + s * (b - a)))) (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨(1 + C) * (2 * R), by positivity⟩) fun s hs t ht => hlip' s hs t ht).continuousOn
  have hcurve : ContinuousOn (fun s => ψ.symm (ψ (γ (a + s * (b - a))))) (Icc 0 1) :=
    ψ.continuousOn_symm.comp hcont fun s hs => ψ.map_source (hsrc s hs)
  refine ⟨fun s => ψ (γ (a + s * (b - a))), by simp [h1], by simp [h2], fun s hs => (hU (h3 _ (hθ s hs)).1).2, hlip',
    ⟨ordConnected_Icc, hcurve, fun m' hm' s₀ hs₀ W hW => ?_⟩⟩
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1 (hcurve s₀ hs₀ hW)
  refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun s hs t ht hst => .inr ?_⟩
  show m'.Chron V W (ψ.symm (ψ _)) (ψ.symm (ψ _))
  rw [ψ.left_inv (hsrc s hs.1), ψ.left_inv (hsrc t ht.1)]
  have k1 := h4 _ (hθ s hs.1) _ (hθ t ht.1) (by nlinarith) W fun r hr => ?_
  · exact hm'.chron hVm k1
  · have k2 : a + (r - a) / (b - a) * (b - a) = r := by rw [div_mul_cancel₀ _ hab.ne']; ring
    have k3 : (r - a) / (b - a) ∈ Icc s t :=
      ⟨(le_div_iff₀ hab).2 (by linarith [hr.1]), (div_le_iff₀ hab).2 (by linarith [hr.2])⟩
    have k4 : (r - a) / (b - a) ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.trans k3.1, k3.2.trans ht.1.2⟩
    have k5 := hN ⟨(convex_ball s₀ ε).ordConnected.out hs.2 ht.2 k3, k4⟩
    rw [mem_preimage, ψ.left_inv (hsrc _ k4), k2] at k5
    exact k5

/-! ### § 4. Limits of chains, and the time function above `z` -/

theorem mono {R' : ℝ} (h0 : 0 < R') (h : R' ≤ R) : g.IsCapChart g' V z L ψ C R' where
  source_subset := hc.source_subset
  apply := hc.apply
  mem := hc.mem
  R_pos := h0
  C_pos := hc.C_pos
  box := (Metric.closedBall_subset_closedBall h).trans hc.box
  inner_cone := fun q hq => hc.inner_cone q (Metric.closedBall_subset_closedBall h hq)
  outer_cone := fun q hq => hc.outer_cone q (Metric.closedBall_subset_closedBall h hq)

/-- The compact set of `X` that is the box of size `R`. -/
theorem isCompact_symm_box : IsCompact (ψ.symm '' Metric.closedBall 0 R) :=
  (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hc.box)

/-- **The limit of chains for the metrics `(1 − aₙ) g + aₙ g′`, `aₙ → 0`, is a causal curve of `g`**: if they start at `z`,
stay in a smaller box, and their ends converge to `q`, a causal curve goes from `z` to `q`. -/
theorem exists_causalCurve_of_tendsto [FiniteDimensional ℝ E] [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    (h : g ≺ g') {R' : ℝ} (hR' : 0 < R') (hRR : R' < R) {U : Set X} (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R')
    {l : Ultrafilter ℕ} {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (0 : ℝ) 1) (ha1 : ∀ n, a n < 1) (ha0 : ∀ n, 0 < a n)
    (hal : Tendsto a l (𝓝 0)) {x : ℕ → X}
    (hx : ∀ n, (mix h (a n) (ha n)).Chron V U z (x n)) {q : ℝ × 𝔼 n} (hq : Tendsto (fun n => ψ (x n)) l (𝓝 q)) :
    ∃ c : ℝ → X, g.IsCausalCurveOn V (Icc 0 1) c ∧ c 0 = z ∧ c 1 = ψ.symm q := by
  have hc' := hc.mono hR' hRR.le
  have hVm : ∀ b (hb : b ∈ Icc (0 : ℝ) 1), 0 < b → (mix h b hb).IsTimeOrientation V := fun b hb h0 =>
    (dominates_mix h hb h0).isTimeOrientation hV
  choose Γ h0 h1 hbox hlip hcaus using fun n => hc'.exists_causalCurve (mix_dominates_right h (ha n) (ha1 n))
    (hVm _ (ha n) (ha0 n)) hU (hx n)
  set M := (1 + C) * (2 * R') with hM
  have hM0 : 0 ≤ M := by have := hc.C_pos; positivity
  have hex : ∀ s ∈ Icc (0 : ℝ) 1, ∃ p ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R', Tendsto (fun n => Γ n s) l (𝓝 p) := fun s hs =>
    (isCompact_closedBall (0 : ℝ × 𝔼 n) R').ultrafilter_le_nhds' (l.map fun n => Γ n s)
      (Eventually.of_forall (f := (l : Filter ℕ)) fun k => hbox k s hs)
  choose! G hGb hG using hex
  have hGlip : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (G s) (G t) ≤ M * |s - t| := fun s hs t ht =>
    le_of_tendsto ((hG s hs).dist (hG t ht)) (Eventually.of_forall fun n => hlip n s hs t ht)
  have hGc : ContinuousOn G (Icc 0 1) :=
    (LipschitzOnWith.of_dist_le_mul (K := ⟨M, hM0⟩) fun s hs t ht => hGlip s hs t ht).continuousOn
  have hR'2 := Metric.closedBall_subset_closedBall (x := (0 : ℝ × 𝔼 n)) hRR.le
  have hjoint : ∀ s₀ ∈ Icc (0 : ℝ) 1, Tendsto (fun r : ℕ × ℝ => Γ r.1 r.2) ((l : Filter ℕ) ×ˢ 𝓝[Icc 0 1] s₀) (𝓝 (G s₀)) :=
    fun s₀ hs₀ => by
      rw [tendsto_iff_dist_tendsto_zero]
      have k1 : Tendsto (fun r : ℕ × ℝ => M * |r.2 - s₀| + dist (Γ r.1 s₀) (G s₀)) ((l : Filter ℕ) ×ˢ 𝓝[Icc 0 1] s₀) (𝓝 0) := by
        have e1 : Tendsto (fun r : ℝ => M * |r - s₀|) (𝓝[Icc 0 1] s₀) (𝓝 0) :=
          (Continuous.tendsto' (by fun_prop) s₀ 0 (by simp)).mono_left nhdsWithin_le_nhds
        have e2 := tendsto_iff_dist_tendsto_zero.1 (hG s₀ hs₀)
        simpa using (e1.comp tendsto_snd).add (e2.comp tendsto_fst)
      refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ k1
      have k2 : ∀ᶠ r : ℕ × ℝ in (l : Filter ℕ) ×ˢ 𝓝[Icc 0 1] s₀, r.2 ∈ Icc (0 : ℝ) 1 :=
        tendsto_snd.eventually (self_mem_nhdsWithin (a := s₀) (s := Icc (0 : ℝ) 1))
      filter_upwards [k2] with r hr
      exact (dist_triangle _ (Γ r.1 s₀) _).trans (add_le_add_left (hlip _ _ hr _ hs₀) _)
  -- the limit is causal for each `(1 − b) g + b g′`, `b > 0`
  have hmix : ∀ b (hb : b ∈ Icc (0 : ℝ) 1), 0 < b → (mix h b hb).IsCausalCurveOn V (Icc 0 1) fun s => ψ.symm (G s) := by
    intro b hb hb0
    have hev : ∀ᶠ k in (l : Filter ℕ), a k < b := hal.eventually_lt_const hb0
    obtain ⟨k₀, hk₀⟩ := hev.exists
    classical
    set κ : ℕ → ℕ := fun k => if a k < b then k else k₀ with hκ
    have hκ1 : ∀ k, a (κ k) < b := fun k => by
      simp only [hκ]; split_ifs with hk
      · exact hk
      · exact hk₀
    have hκ2 : Tendsto κ l l := tendsto_id.congr' (hev.mono fun k hk => (if_pos hk).symm)
    refine isCausalCurveOn_of_tendsto (hVm b hb hb0) (l := (l : Filter ℕ)) (c := fun k s => ψ.symm (Γ (κ k) s)) ordConnected_Icc
      (ψ.continuousOn_symm.comp hGc fun s hs => hc'.box (hGb s hs)) (fun k => ?_) fun s₀ hs₀ => ?_
    · exact (mix_dominates h (ha _) hb (hκ1 k)).isCausalCurveOn (hcaus (κ k))
    · have := (hjoint s₀ hs₀).comp (hκ2.prodMap tendsto_id)
      exact (ψ.continuousAt_symm (hc'.box (hGb s₀ hs₀))).tendsto.comp this
  refine ⟨fun s => ψ.symm (G s), ⟨ordConnected_Icc, ψ.continuousOn_symm.comp hGc fun s hs => hc'.box (hGb s hs),
    fun m hm s₀ hs₀ W hW => ?_⟩, ?_, ?_⟩
  · obtain ⟨b₀, hb₀, hb⟩ := exists_mix_inCone hV h hm hc.isCompact_symm_box (p := z) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hc.source_subset (ψ.map_target (hc.box hp)))
    set b₁ := min (b₀ / 2) (1 / 2) with hb₁
    have k1 : 0 < b₁ := lt_min (by linarith) (by norm_num)
    have k2 : b₁ < b₀ := (min_le_left _ _).trans_lt (by linarith)
    have k3 : b₁ ≤ 1 / 2 := min_le_right _ _
    have k4 : b₁ ∈ Icc (0 : ℝ) 1 := ⟨k1.le, by linarith⟩
    have k5 : b₁ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hG0 := hGb s₀ hs₀
    set O : Set X := ψ.source ∩ ψ ⁻¹' Metric.ball 0 R with hO
    have hOo : IsOpen O := ψ.isOpen_inter_preimage Metric.isOpen_ball
    have hOm : ψ.symm (G s₀) ∈ O := ⟨ψ.map_target (hc'.box hG0), by
      rw [mem_preimage, ψ.right_inv (hc'.box hG0)]; exact Metric.closedBall_subset_ball hRR hG0⟩
    obtain ⟨N, hN, hN'⟩ := (hmix _ k5 (by linarith)).local_chron (mix h b₁ k4) (mix_dominates h k5 k4 (by linarith)) s₀ hs₀
      (W ∩ O) (inter_mem hW (hOo.mem_nhds hOm))
    refine ⟨N, hN, fun s hs t ht hst => (hN' s hs t ht hst).imp_right fun hch => ?_⟩
    refine TransGen.mono (fun x y ⟨c, hcx⟩ => ⟨c, ?_⟩) hch
    have hv : ∀ r ∈ Icc (0 : ℝ) 1, m.IsTimelike (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) r (1 : ℝ)) ∧
        m.val (c r) (V (c r)) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) r (1 : ℝ)) < 0 := fun r hr => by
      have hr' := (hcx.1.mapsTo hr).2
      have hs' := hc.source_subset hr'.1
      set v := mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) r (1 : ℝ) with hv
      have e1 := ofE_toE hs' v
      have e2 := hb b₁ k4 k2 (c r) ⟨ψ (c r), Metric.ball_subset_closedBall hr'.2, ψ.left_inv hr'.1⟩ (toE z (c r) v)
        (fun h0 => (hcx.1.causal r hr).1 (by rw [← hv, ← e1, h0, map_zero])) (by
          refine ⟨?_, ?_⟩ <;> rw [e1]
          · exact (hcx.1.causal r hr).2
          · exact (hcx.1.future r hr).le)
      have e3 := e2.1
      have e4 := e2.2
      rw [e1] at e3 e4
      exact ⟨e3, e4⟩
    exact ⟨⟨hcx.1.contMDiffOn, hcx.1.left, hcx.1.right, fun r hr => (hcx.1.mapsTo hr).1,
      fun r hr => (hv r hr).1.isCausal, fun r hr => (hv r hr).2⟩, fun r hr => (hv r hr).1⟩
  · have k1 : G 0 = 0 := tendsto_nhds_unique (hG 0 (by simp)) (by
      simp only [h0, hc.apply_self]; exact tendsto_const_nhds)
    simp only [k1, hc.symm_zero]
  · have k1 : G 1 = q := tendsto_nhds_unique (hG 1 (by simp)) (by simp only [h1]; exact hq)
    simp only [k1]

/-- **Above `z`, a time function is above its value at `z`, with a margin, for a metric slightly wider than `g`.** For `ε > 0`
and a compact set `S` of the box, without `0`, there is `a > 0` such that, on the points reached from `z` in the box by the
chains of `(1 − a) g + a g′`, `T > T(z) − ε`, and `T > T(z) + η` on `S`. -/
theorem exists_margin [FiniteDimensional ℝ E] [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    (h : g ≺ g') {T : X → ℝ} (hT : g.IsTimeFunction V T) {R' : ℝ} (hR' : 0 < R') (hRR : R' < R) {U : Set X}
    (hU : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 R') {S : Set (ℝ × 𝔼 n)} (hS : IsClosed S) (hS0 : (0 : ℝ × 𝔼 n) ∉ S)
    {ε : ℝ} (hε : 0 < ε) : ∃ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (η : ℝ), 0 < a ∧ a < 1 ∧ 0 < η ∧
      ∀ x, (mix h a ha).Chron V U z x → T z - ε < T x ∧ (ψ x ∈ S → T z + η < T x) := by
  by_contra hn
  push Not at hn
  set a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2) with ha
  have ha0 : ∀ k, 0 < a k := fun k => by positivity
  have ha1 : ∀ k, a k < 1 := fun k => by
    rw [ha]; simp only
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha' : ∀ k, a k ∈ Icc (0 : ℝ) 1 := fun k => ⟨(ha0 k).le, (ha1 k).le⟩
  have hlim : Tendsto a atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun k => ?_
    simp only [ha, Function.comp_apply]
    push_cast
    ring_nf
  choose x hx hx' using fun k => hn (a k) (ha' k) (a k) (ha0 k) (ha1 k) (ha0 k)
  set l : Ultrafilter ℕ := Ultrafilter.of atTop with hl
  have hl' : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hmem : ∀ k, ψ (x k) ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R' ∧ x k ∈ ψ.source := fun k => by
    obtain ⟨-, h2⟩ := (hx k).mem
    exact ⟨(hU h2).2, (hU h2).1⟩
  obtain ⟨q, hq, hql⟩ := (isCompact_closedBall (0 : ℝ × 𝔼 n) R').ultrafilter_le_nhds' (l.map fun k => ψ (x k))
    (Eventually.of_forall (f := (l : Filter ℕ)) fun k => (hmem k).1)
  have hql' : Tendsto (fun k => ψ (x k)) l (𝓝 q) := hql
  have hal := hlim.mono_left hl'
  obtain ⟨c, hc1, hc2, hc3⟩ := hc.exists_causalCurve_of_tendsto hV h hR' hRR hU ha' ha1 ha0 hal hx hql'
  have hqt : q ∈ ψ.target := hc.box (Metric.closedBall_subset_closedBall hRR.le hq)
  have hTl : Tendsto (fun k => T (x k)) l (𝓝 (T (ψ.symm q))) := by
    have k1 := (hT.1.continuousAt.tendsto.comp (ψ.continuousAt_symm hqt).tendsto).comp hql'
    refine k1.congr fun k => ?_
    simp only [Function.comp_apply, ψ.left_inv (hmem k).2]
  have hTq : q ≠ 0 → T z < T (ψ.symm q) := fun h0 => by
    have := hT.2 _ c hc1 0 (by simp) 1 (by simp) ⟨1, by simp, by
      rw [hc2, hc3, ← hc.symm_zero]
      exact fun k => h0 (ψ.symm.injOn hqt (hc.box (Metric.mem_closedBall_self hc.R_pos.le)) k)⟩
    rwa [hc2, hc3] at this
  have hTq' : T z ≤ T (ψ.symm q) := by
    rcases eq_or_ne q 0 with h0 | h0
    · rw [h0, hc.symm_zero]
    · exact (hTq h0).le
  have k1 : ∀ᶠ k in (l : Filter ℕ), T z - ε < T (x k) := hTl.eventually_const_lt (by linarith)
  have k2 : ∀ᶠ k in (l : Filter ℕ), ψ (x k) ∈ S ∧ T (x k) ≤ T z + a k := k1.mono fun k hk => hx' k hk
  have hqS : q ∈ S := hS.mem_of_tendsto hql' (k2.mono fun k hk => hk.1)
  have k3 : T (ψ.symm q) ≤ T z + 0 := le_of_tendsto_of_tendsto hTl (tendsto_const_nhds.add hal) (k2.mono fun k hk => hk.2)
  have k4 := hTq fun h0 => hS0 (h0 ▸ hqS)
  linarith

/-! ### § 5. The room between the cones of `g` and those of `m ≻ g` -/

/-- **A margin, uniform on the box**: for `v` in the closed cone of `g` at `q`, `v − κ |v| ∂_t` is in the open cone of `m ≻ g`
at every point at distance `≤ κ` of `q`. -/
theorem exists_cone_margin [FiniteDimensional ℝ E] (hV : g.IsTimeOrientation V) (hm : g ≺ m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ q ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R, ∀ q' ∈ Metric.closedBall (0 : ℝ × 𝔼 n) R, dist q q' ≤ κ →
      ∀ v : ℝ × 𝔼 n, v ≠ 0 → g.InClosedCone V z (ψ.symm q) (L.symm v) →
        m.InCone V z (ψ.symm q') (L.symm (v - (κ * ‖v‖) • ((1 : ℝ), (0 : 𝔼 n)))) := by
  set B := Metric.closedBall (0 : ℝ × 𝔼 n) R with hB
  have hmap : MapsTo (fun p : (ℝ × 𝔼 n) × (ℝ × 𝔼 n) => (ψ.symm p.1, L.symm p.2)) (B ×ˢ univ)
      ((extChartAt I z).source ×ˢ univ) := fun p hp => ⟨hc.source_subset (ψ.map_target (hc.box hp.1)), trivial⟩
  have hco : ContinuousOn (fun p : (ℝ × 𝔼 n) × (ℝ × 𝔼 n) => (ψ.symm p.1, L.symm p.2)) (B ×ˢ univ) :=
    (ψ.continuousOn_symm.comp continuousOn_fst fun p hp => hc.box hp.1).prodMk
      (L.symm.continuous.comp continuous_snd).continuousOn
  have g1 := (continuousOn_val_ofE g z).comp hco hmap
  have g2 := (continuousOn_val_field g hV.continuous z).comp hco hmap
  have m1 := (continuousOn_val_ofE m z).comp hco hmap
  have m2 := (continuousOn_val_field m hV.continuous z).comp hco hmap
  set f : (ℝ × 𝔼 n) × (ℝ × 𝔼 n) → ℝ := fun p =>
    max (m.val (ψ.symm p.1) (ofE z (ψ.symm p.1) (L.symm p.2)) (ofE z (ψ.symm p.1) (L.symm p.2)))
      (m.val (ψ.symm p.1) (V (ψ.symm p.1)) (ofE z (ψ.symm p.1) (L.symm p.2))) with hf
  have hfc : ContinuousOn f (B ×ˢ univ) := m1.sup m2
  set S : Set ((ℝ × 𝔼 n) × (ℝ × 𝔼 n)) := B ×ˢ Metric.sphere 0 1 with hS
  have hSc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hSB : S ⊆ B ×ˢ univ := prod_mono_right (subset_univ _)
  set A := {p ∈ S | g.InClosedCone V z (ψ.symm p.1) (L.symm p.2)} with hA
  have hAc : IsCompact A := by
    refine hSc.of_isClosed_subset ?_ (sep_subset _ _)
    have := ((g1.mono hSB).sup (g2.mono hSB)).preimage_isClosed_of_isClosed hSc.isClosed (isClosed_Iic (a := (0 : ℝ)))
    convert this using 1
    ext p
    simp only [hA, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Iic, InClosedCone, sup_le_iff,
      Function.comp_apply]
  have hneg : ∀ p ∈ A, f p < 0 := fun p hp => by
    have h1 : p.2 ≠ 0 := by
      intro h0; have := hp.1.2; rw [h0] at this; simp at this
    have h2 := hm.inCone hV (hc.source_subset (ψ.map_target (hc.box hp.1.1)))
      (fun h0 => h1 (by rw [← L.apply_symm_apply p.2, h0, map_zero])) hp.2
    exact max_lt h2.1 h2.2
  obtain ⟨μ, hμ, hμf⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ p ∈ A, f p ≤ -μ := by
    rcases A.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun p hp => by rw [h0] at hp; exact hp.elim⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hAc.exists_isMaxOn h0 (hfc.mono ((sep_subset _ _).trans hSB))
      exact ⟨-f p₀, neg_pos.2 (hneg _ hp₀), fun p hp => by rw [neg_neg]; exact hmax hp⟩
  have huc := ((isCompact_closedBall (0 : ℝ × 𝔼 n) R).prod (isCompact_closedBall (0 : ℝ × 𝔼 n) 2)).uniformContinuousOn_of_continuous
    (hfc.mono (prod_mono_right (subset_univ _)))
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.1 huc μ hμ
  set κ := min (δ / 2) 1 with hκ
  have hκ0 : 0 < κ := lt_min (half_pos hδ) one_pos
  have hκδ : κ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hκ1 : κ ≤ 1 := min_le_right _ _
  have he : ‖((1 : ℝ), (0 : 𝔼 n))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨κ, hκ0, fun q hq q' hq' hqq v hv hcv => ?_⟩
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  set w := ‖v‖⁻¹ • v with hw
  have hw1 : ‖w‖ = 1 := by simp [hw, norm_smul, hv'.ne']
  have h1 : (q, w) ∈ A := ⟨⟨hq, by simp [hw1]⟩, by
    show g.InClosedCone V z (ψ.symm q) (L.symm w)
    rw [hw, map_smul]; exact hcv.smul (inv_pos.2 hv').le⟩
  have hd : dist w (w - κ • ((1 : ℝ), (0 : 𝔼 n))) = κ := by
    rw [dist_self_sub_right, norm_smul, he, mul_one, Real.norm_of_nonneg hκ0.le]
  have h2 := hδf (q, w) ⟨hq, by simp [hw1]⟩ (q', w - κ • ((1 : ℝ), (0 : 𝔼 n))) ⟨hq', by
    rw [mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ?_
    rw [hw1, norm_smul, he, mul_one, Real.norm_of_nonneg hκ0.le]; linarith⟩
    (by rw [Prod.dist_eq]; exact max_lt (hqq.trans_lt hκδ) (hd.trans_lt hκδ))
  have h3 := hμf _ h1
  rw [Real.dist_eq] at h2
  have h4 : f (q', w - κ • ((1 : ℝ), (0 : 𝔼 n))) < 0 := by linarith [(abs_lt.1 h2).1]
  have h5 : m.InCone V z (ψ.symm q') (L.symm (w - κ • ((1 : ℝ), (0 : 𝔼 n)))) := max_lt_iff.1 h4
  have h6 := h5.smul hv'
  rwa [← map_smul, smul_sub, hw, smul_smul, mul_inv_cancel₀ hv'.ne', one_smul, smul_smul, mul_comm ‖v‖ κ] at h6

end IsCapChart

end Chart

/-! ### § 6. The lower boundary of a future set, and its smoothing -/

section Flat

variable {n : ℕ}

/-- The lower boundary of a set `W` of `ℝ × ℝⁿ` that is a future set for `|ẏ| ≤ ṫ` is the graph of a function `F` with
`|F y − F y′| ≤ |y − y′|`. -/
theorem exists_lipschitz_boundary {ρ : ℝ} (hρ : 0 < ρ) {W : Set (ℝ × 𝔼 n)}
    (h1 : ∀ (y : 𝔼 n) (t : ℝ), ‖y‖ < ρ → ‖y‖ < t → t < 4 * ρ → (t, y) ∈ W) (h2 : ∀ q ∈ W, 0 ≤ q.1)
    (h3 : ∀ q ∈ W, ∀ q' : ℝ × 𝔼 n, ‖q.2‖ < ρ → ‖q'.2‖ < ρ → q'.1 < 4 * ρ → ‖q'.2 - q.2‖ ≤ q'.1 - q.1 → q.1 < q'.1 → q' ∈ W) :
    ∃ F : (𝔼 n) → ℝ, LipschitzWith 1 F ∧ F 0 = 0 ∧ (∀ y, ‖y‖ < ρ → ∀ t, F y < t → t < 4 * ρ → (t, y) ∈ W) ∧
      ∀ y, ‖y‖ < ρ → ∀ t, (t, y) ∈ W → F y ≤ t := by
  set F₀ : (𝔼 n) → ℝ := fun y => sInf {t | (t, y) ∈ W} with hF₀
  have hbdd : ∀ y, BddBelow {t | (t, y) ∈ W} := fun y => ⟨0, fun t ht => h2 _ ht⟩
  have hle : ∀ y, ‖y‖ < ρ → ∀ t, (t, y) ∈ W → F₀ y ≤ t := fun y _ t ht => csInf_le (hbdd y) ht
  have hne : ∀ y, ‖y‖ < ρ → {t | (t, y) ∈ W}.Nonempty := fun y hy => ⟨2 * ρ, h1 y _ hy (by linarith) (by linarith)⟩
  have hF1 : ∀ y, ‖y‖ < ρ → F₀ y ≤ ‖y‖ := fun y hy => le_of_forall_pos_le_add fun δ hδ =>
    (hle y hy _ (h1 y (‖y‖ + min δ ρ) hy (by linarith [lt_min hδ hρ]) (by linarith [min_le_right δ ρ]))).trans
      (by linarith [min_le_left δ ρ])
  have hF0 : ∀ y, ‖y‖ < ρ → 0 ≤ F₀ y := fun y hy => le_csInf (hne y hy) fun t ht => h2 _ ht
  have hup : ∀ y, ‖y‖ < ρ → ∀ t, F₀ y < t → t < 4 * ρ → (t, y) ∈ W := fun y hy t ht ht' => by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (hne y hy) ht
    exact h3 _ hs (t, y) hy hy ht' (by simpa using hst.le) hst
  have hlip : ∀ y ∈ Metric.ball (0 : 𝔼 n) ρ, ∀ y' ∈ Metric.ball (0 : 𝔼 n) ρ, F₀ y' ≤ F₀ y + dist y y' := fun y hy y' hy' => by
    rw [mem_ball_zero_iff] at hy hy'
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    set k := min (δ / 2) (ρ / 4) with hk
    have k0 : 0 < k := lt_min (by linarith) (by linarith)
    have k1 : k ≤ δ / 2 := min_le_left _ _
    have k2 : k ≤ ρ / 4 := min_le_right _ _
    have k3 := hF1 y hy
    have k4 : dist y y' ≤ ‖y‖ + ‖y'‖ := dist_le_norm_add_norm y y'
    have k5 : (F₀ y + k, y) ∈ W := hup y hy _ (by linarith) (by linarith)
    have k6 := h3 _ k5 (F₀ y + k + dist y y' + k, y') hy hy' (by simp only; linarith) (by
      simp only; rw [← dist_eq_norm, dist_comm]; linarith) (by simp only; linarith [dist_nonneg (x := y) (y := y')])
    linarith [hle y' hy' _ k6]
  obtain ⟨F, hF, hFe⟩ := (LipschitzOnWith.of_dist_le_mul (K := 1) (f := F₀) (s := Metric.ball (0 : 𝔼 n) ρ) fun y hy y' hy' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    have := hlip y' hy' y hy
    rw [dist_comm y' y] at this
    constructor <;> linarith [hlip y hy y' hy']).extend_real
  have hFe' : ∀ y, ‖y‖ < ρ → F y = F₀ y := fun y hy => (hFe (mem_ball_zero_iff.2 hy)).symm
  have h0 : ‖(0 : 𝔼 n)‖ < ρ := by rwa [norm_zero]
  refine ⟨F, hF, ?_, fun y hy t ht => hup y hy t (hFe' y hy ▸ ht), fun y hy t ht => hFe' y hy ▸ hle y hy t ht⟩
  rw [hFe' 0 h0]
  exact le_antisymm (by simpa using hF1 0 h0) (hF0 0 h0)

/-- **Smoothing**: `F ∗ ρ_ε` is `C^∞`, at distance `≤ ε` of the `1`-Lipschitz function `F`, and its derivative at `y` in the
direction `h` is at most `c`, if `c` bounds the increments of `F` in the direction `h` near `y`. -/
theorem exists_contDiff_approx {F : (𝔼 n) → ℝ} (hF : LipschitzWith 1 F) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : (𝔼 n) → ℝ, ContDiff ℝ ∞ w ∧ (∀ y, |w y - F y| ≤ ε) ∧ ∀ (y h : 𝔼 n) (c : ℝ),
      (∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ → ∀ y' ∈ Metric.ball y ε, F (y' + s • h) ≤ F y' + s * c) → fderiv ℝ w y h ≤ c := by
  let φ : ContDiffBump (0 : 𝔼 n) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set μ := (MeasureTheory.volume : MeasureTheory.Measure (𝔼 n)) with hμ
  set w : (𝔼 n) → ℝ := MeasureTheory.convolution (φ.normed μ) F (ContinuousLinearMap.lsmul ℝ ℝ) μ with hw
  have hwa : ∀ y, w y = ∫ t, φ.normed μ t * F (y - t) ∂μ := fun y => rfl
  have hws : ContDiff ℝ ∞ w :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hF.continuous.locallyIntegrable
  have hint : ∀ G : (𝔼 n) → ℝ, Continuous G → MeasureTheory.Integrable (fun t => φ.normed μ t * G t) μ := fun G hG =>
    (φ.continuous_normed.mul hG).integrable_of_hasCompactSupport φ.hasCompactSupport_normed.mul_right
  refine ⟨w, hws, fun y => ?_, fun y h c ⟨s₀, hs₀, hs⟩ => ?_⟩
  · rw [← Real.dist_eq]
    refine φ.dist_normed_convolution_le hF.continuous.aestronglyMeasurable fun x hx => ?_
    have := hF.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    exact this.trans (Metric.mem_ball.1 hx).le
  · have hinc : ∀ s : ℝ, 0 < s → s < s₀ → w (y + s • h) ≤ w y + s * c := fun s h0 h1 => by
      have e1 : ∫ t, φ.normed μ t * (F (y - t) + s * c) ∂μ = w y + s * c := by
        simp only [mul_add]
        rw [MeasureTheory.integral_add (hint (fun t => F (y - t)) (hF.continuous.comp (by fun_prop)))
            (hint (fun _ => s * c) continuous_const),
          MeasureTheory.integral_mul_const, φ.integral_normed, one_mul, hwa]
      rw [← e1, hwa]
      refine MeasureTheory.integral_mono (hint _ (hF.continuous.comp (by fun_prop)))
        (hint _ ((hF.continuous.comp (by fun_prop)).add continuous_const)) fun t => ?_
      by_cases ht : t ∈ Metric.ball (0 : 𝔼 n) ε
      · refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed t)
        have := hs s h0 h1 (y - t) (by simpa using ht)
        rwa [sub_add_eq_add_sub] at this
      · have : φ.normed μ t = 0 := by
          have h2 : t ∉ Function.support (φ.normed μ) := by rw [φ.support_normed_eq]; exact ht
          simpa using h2
        simp [this]
    have hd : HasDerivAt (fun s : ℝ => w (y + s • h)) (fderiv ℝ w y h) 0 := by
      have k1 : HasDerivAt (fun s : ℝ => y + s • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
      have k2 : HasFDerivAt w (fderiv ℝ w y) (y + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact (hws.differentiable (by simp) y).hasFDerivAt
      exact k2.comp_hasDerivAt (0 : ℝ) k1
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
    refine le_of_tendsto hsl ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs₀)] with s h0 h1
    have h0' : 0 < s := h0
    rw [slope_def_field, zero_smul, add_zero, sub_zero, div_le_iff₀ h0']
    linarith [hinc s h0' h1]

/-- The increments of the lower boundary `F` of `W` near `y`, in a direction `v`, if the points near `(t, y)` can move in the
direction `v` without leaving `W`. -/
theorem increment_le {ρ e : ℝ} (he0 : 0 < e) (he3 : 16 * e ≤ ρ) {F : (𝔼 n) → ℝ} (hF : LipschitzWith 1 F)
    (hFn : ∀ y, |F y| ≤ ‖y‖) {W : Set (ℝ × 𝔼 n)} (hFup : ∀ y, ‖y‖ < ρ → ∀ t, F y < t → t < 4 * ρ → (t, y) ∈ W)
    (hFle : ∀ y, ‖y‖ < ρ → ∀ t, (t, y) ∈ W → F y ≤ t) {y : 𝔼 n} {t : ℝ} (hy : ‖y‖ ≤ ρ / 2) (ht : |t - F y| ≤ 7 * e)
    {v : ℝ × 𝔼 n} (hstep : ∀ q ∈ W, ∀ q' : ℝ × 𝔼 n, -(4 * ρ) < q'.1 ∧ q'.1 < 4 * ρ ∧ ‖q'.2‖ < ρ →
      (∃ s : ℝ, 0 < s ∧ q' - q = s • v ∧ ∀ p ∈ segment ℝ q q', dist (t, y) p ≤ 10 * e) → q' ∈ W) :
    ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ → ∀ y' ∈ Metric.ball y e, F (y' + s • v.2) ≤ F y' + s * v.1 := by
  refine ⟨e / (|v.1| + ‖v.2‖ + 1), by positivity, fun s hs0 hs1 y' hy' => ?_⟩
  rw [lt_div_iff₀ (by positivity)] at hs1
  have k1 : s * |v.1| ≤ e := by nlinarith [mul_nonneg hs0.le (norm_nonneg v.2), abs_nonneg v.1]
  have k2 : s * ‖v.2‖ ≤ e := by nlinarith [mul_nonneg hs0.le (abs_nonneg v.1)]
  have k1' := abs_le.1 (show |s * v.1| ≤ e by rwa [abs_mul, abs_of_pos hs0])
  have k3 : ‖y' - y‖ < e := by rw [← dist_eq_norm]; exact hy'
  have k4 : ‖y'‖ < ρ / 2 + e := by linarith [norm_le_norm_add_norm_sub' y' y]
  have k5 : |F y' - F y| ≤ e := by
    have := hF.dist_le_mul y' y
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
    exact this.trans (Metric.mem_ball.1 hy').le
  have k5' := abs_le.1 k5
  have k6 := abs_le.1 ht
  have k6' := abs_le.1 (hFn y')
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set d := min δ e with hdd
  have d0 : 0 < d := lt_min hδ he0
  have d1 : d ≤ δ := min_le_left _ _
  have d2 : d ≤ e := min_le_right _ _
  have k7 : ((F y' + d, y') : ℝ × 𝔼 n) ∈ W := hFup y' (by linarith) _ (by linarith) (by linarith)
  have k8 : ‖y' + s • v.2‖ < ρ := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hs0.le]; linarith
  have e1 : ((F y' + d + s * v.1, y' + s • v.2) : ℝ × 𝔼 n) - (F y' + d, y') = s • v := by
    refine Prod.ext ?_ ?_ <;> simp
  have k10 := hstep _ k7 (F y' + d + s * v.1, y' + s • v.2) ⟨by simp only; linarith, by simp only; linarith, k8⟩
    ⟨s, hs0, e1, fun p hp => by
      rw [segment_eq_image'] at hp
      obtain ⟨σ, hσ, rfl⟩ := hp
      rw [e1]
      have n1 : |σ * (s * v.1)| ≤ e := by
        rw [abs_mul, abs_of_nonneg hσ.1, abs_mul, abs_of_pos hs0]
        nlinarith [hσ.2, mul_nonneg hs0.le (abs_nonneg v.1)]
      have n1' := abs_le.1 n1
      have n2 : ‖σ • s • v.2‖ ≤ e := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hσ.1, Real.norm_of_nonneg hs0.le]
        nlinarith [hσ.2, mul_nonneg hs0.le (norm_nonneg v.2)]
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · show dist t (F y' + d + σ * (s * v.1)) ≤ 10 * e
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith
      · show dist y (y' + σ • s • v.2) ≤ 10 * e
        rw [dist_comm, dist_eq_norm, add_sub_right_comm]
        exact (norm_add_le _ _).trans (by linarith)⟩
  have k11 := hFle _ k8 _ k10
  linarith

end Flat

/-! ### § 7. The cap -/

section Cap

variable {n : ℕ}

/-- **A smooth space-like cap at `z`, above the level `T = T(z)`.** `ψ` is a `C^∞` chart of `X` at `z`, to `ℝ × ℝⁿ`, with
domain in `N` and `ψ(z) = 0`; `t` is the first coordinate, `y` the second. `w` is a `C^∞` function on `ℝⁿ`, considered on the
closed ball `|y| ≤ r`; `t ≤ β` is the ceiling. -/
structure IsMetricCap (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (T : X → ℝ) (z : X) (N : Set X) (ε : ℝ)
    (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (w : (𝔼 n) → ℝ) (r β κ η : ℝ) : Prop where
  source_subset : ψ.source ⊆ N
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℝ × 𝔼 n) ∞ ψ ψ.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼 n) I ∞ ψ.symm ψ.target
  mem : z ∈ ψ.source
  apply_self : ψ z = 0
  r_pos : 0 < r
  κ_pos : 0 < κ
  η_pos : 0 < η
  /-- The box `|t| ≤ β`, `|y| ≤ r` is in the chart. -/
  box : Icc (-β) β ×ˢ Metric.closedBall 0 r ⊆ ψ.target
  /-- `w` is `C^∞`. -/
  smooth : ContDiff ℝ ∞ w
  /-- The graph, thickened by `κ`, is in the box. -/
  bound : ∀ y ∈ Metric.closedBall (0 : 𝔼 n) r, |w y| + κ < β
  /-- The graph passes below `z`, near it. -/
  below : -κ < w 0 ∧ w 0 < 0
  /-- `t` and `t − w(y)` increase in the direction of the future causal vectors at the points with `|t − w(y)| ≤ κ`: the
  graph of `w`, and its translates by at most `κ`, are space-like. -/
  spacelike : ∀ x ∈ ψ.source, (ψ x).2 ∈ Metric.closedBall 0 r → |(ψ x).1 - w (ψ x).2| ≤ κ →
    ∀ v : TangentSpace I x, g.IsCausal v → g.val x (V x) v < 0 →
      0 < (mfderiv I 𝓘(ℝ, ℝ × 𝔼 n) ψ x v).1 ∧
        fderiv ℝ w (ψ x).2 (mfderiv I 𝓘(ℝ, ℝ × 𝔼 n) ψ x v).2 < (mfderiv I 𝓘(ℝ, ℝ × 𝔼 n) ψ x v).1
  /-- On and above the graph, `T > T(z) − ε`. -/
  level : ∀ y ∈ Metric.closedBall (0 : 𝔼 n) r, ∀ t ∈ Icc (w y) β, T z - ε < T (ψ.symm (t, y))
  /-- **Over the edge of the ball the graph is above the level of `z`**, with a margin, and so is what is above it. -/
  edge : ∀ y : 𝔼 n, ‖y‖ = r → ∀ t ∈ Icc (w y) β, T z + η < T (ψ.symm (t, y))
  /-- The ceiling is above the level of `z`. -/
  top : ∀ y ∈ Metric.closedBall (0 : 𝔼 n) r, T z + η < T (ψ.symm (β, y))

/-- **Smooth space-like caps exist at every point**, for `T` a time function of `(g, V)` and any `g′ ≻ g`. -/
theorem IsTimeFunction.exists_isMetricCap_of_dominates [FiniteDimensional ℝ E] [BoundarylessManifold I X]
    (hV : g.IsTimeOrientation V) (h : g ≺ g') {T : X → ℝ} (hT : g.IsTimeFunction V T) (hn : Module.finrank ℝ E = n + 1)
    (z : X) {N : Set X} (hN : N ∈ 𝓝 z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (w : (𝔼 n) → ℝ) (r β κ η : ℝ), g.IsMetricCap V T z N ε ψ w r β κ η := by
  obtain ⟨L, ψ, C, R, hψN, hc⟩ := exists_isCapChart hV h hn z hN
  have hR := hc.R_pos
  set ρ := R / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- the open box where the chains are
  set O : Set (ℝ × 𝔼 n) := {q | -(4 * ρ) < q.1 ∧ q.1 < 4 * ρ ∧ ‖q.2‖ < ρ} with hO
  have hOR' : O ⊆ Metric.closedBall 0 (R / 2) := fun q hq => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le]
    exact ⟨⟨by linarith [hq.1], by linarith [hq.2.1]⟩, by linarith [hq.2.2]⟩
  have hOR : O ⊆ Metric.closedBall 0 R := hOR'.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hOconv : Convex ℝ O := by
    have : O = (Ioo (-(4 * ρ)) (4 * ρ)) ×ˢ Metric.ball (0 : 𝔼 n) ρ := by
      ext q; simp [hO, and_assoc]
    rw [this]; exact (convex_Ioo _ _).prod (convex_ball _ _)
  set U : Set X := ψ.source ∩ ψ ⁻¹' O with hU
  have hUR' : U ⊆ ψ.source ∩ ψ ⁻¹' Metric.closedBall 0 (R / 2) := fun x hx => ⟨hx.1, hOR' hx.2⟩
  set r := ρ / 2 with hr
  set β := 2 * ρ with hβ
  set S : Set (ℝ × 𝔼 n) := {q | r ≤ ‖q.2‖ ∨ β ≤ q.1} with hS
  have hSc : IsClosed S := (isClosed_le continuous_const continuous_snd.norm).union (isClosed_le continuous_const continuous_fst)
  have hS0 : (0 : ℝ × 𝔼 n) ∉ S := by
    rintro (h0 | h0)
    · rw [Prod.snd_zero, norm_zero] at h0; linarith
    · rw [Prod.fst_zero] at h0; linarith
  obtain ⟨a, ha, η₀, ha0, ha1, hη₀, hmar⟩ := hc.exists_margin hV h hT (R' := R / 2) (by linarith) (by linarith) hUR' hSc hS0
    (half_pos hε)
  set m := mix h a ha with hm
  have hgm : g ≺ m := dominates_mix h ha ha0
  have hmg : m ≺ g' := mix_dominates_right h ha ha1
  have hVm : m.IsTimeOrientation V := hgm.isTimeOrientation hV
  -- the future of `z` in the box, for `m`
  set W : Set (ℝ × 𝔼 n) := {q | q ∈ O ∧ m.Chron V U z (ψ.symm q)} with hW
  have hin : ∀ q ∈ O, ∀ v : ℝ × 𝔼 n, 0 < v.1 → ‖v.2‖ ≤ v.1 → m.InCone V z (ψ.symm q) (L.symm v) := fun q hq v h0 h1 => by
    have h2 := hc.inner_cone q (hOR hq) v h0 h1
    refine hgm.inCone hV (hc.source_subset (ψ.map_target (hc.box (hOR hq)))) (fun h3 => ?_) ⟨le_of_lt h2.1, h2.2.le⟩
    rw [← L.apply_symm_apply v, h3, map_zero] at h0
    exact h0.false
  have hseg : ∀ q ∈ O, ∀ q' ∈ O, ‖q'.2 - q.2‖ ≤ q'.1 - q.1 → q.1 < q'.1 → m.Chron V U (ψ.symm q) (ψ.symm q') :=
    fun q hq q' hq' h1 h2 => hc.chron_segment (hOR.trans hc.box) fun p hp =>
      ⟨hOconv.segment_subset hq hq' hp, hin p (hOconv.segment_subset hq hq' hp) _ (sub_pos.2 h2) h1⟩
  have h0O : (0 : ℝ × 𝔼 n) ∈ O := ⟨by simpa using hρ0, by simpa using hρ0, by simpa using hρ0⟩
  obtain ⟨F, hF, hF0, hFup, hFle⟩ := exists_lipschitz_boundary hρ0 (W := W)
    (fun y t hy hyt ht => by
      have h1 : ((t, y) : ℝ × 𝔼 n) ∈ O := ⟨by simp only; linarith [norm_nonneg y], ht, hy⟩
      refine ⟨h1, ?_⟩
      have := hseg 0 h0O (t, y) h1 (by simpa using hyt.le) (by simpa using (norm_nonneg y).trans_lt hyt)
      rwa [hc.symm_zero] at this)
    (fun q hq => by
      have := (hc.chord hmg hVm (U := U) (fun x hx => ⟨hx.1, hOR hx.2⟩) hq.2).1
      rw [hc.apply_self, ψ.right_inv (hc.box (hOR hq.1))] at this
      exact this.le)
    (fun q hq q' hq2 hq2' h1 h2 h3 => by
      have h4 : q' ∈ O := ⟨by linarith [hq.1.1], h1, hq2'⟩
      exact ⟨h4, hq.2.trans (hseg q hq.1 q' h4 h2 h3)⟩)
  obtain ⟨κ₀, hκ₀, hcone⟩ := hc.exists_cone_margin hV hgm
  -- the continuity of `T` in the chart
  have hTc : ContinuousOn (fun q => T (ψ.symm q)) (Metric.closedBall (0 : ℝ × 𝔼 n) R) :=
    hT.1.comp_continuousOn (ψ.continuousOn_symm.mono hc.box)
  obtain ⟨θ, hθ, hTθ⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous hTc)
    (min (ε / 2) (η₀ / 2)) (lt_min (half_pos hε) (half_pos hη₀))
  set e := min κ₀ (min θ ρ) / 16 with he
  have he0 : 0 < e := by positivity
  have he1 : 16 * e ≤ κ₀ := by rw [he]; linarith [min_le_left κ₀ (min θ ρ)]
  have he2 : 16 * e ≤ θ := by rw [he]; linarith [(min_le_right κ₀ (min θ ρ)).trans (min_le_left _ _)]
  have he3 : 16 * e ≤ ρ := by rw [he]; linarith [(min_le_right κ₀ (min θ ρ)).trans (min_le_right _ _)]
  obtain ⟨w₀, hw₀, hw₀F, hw₀d⟩ := exists_contDiff_approx hF he0
  set w : (𝔼 n) → ℝ := fun y => w₀ y - 2 * e with hw
  have hwF : ∀ y, |w y - F y| ≤ 3 * e := fun y => by
    have := abs_le.1 (hw₀F y)
    rw [abs_le]; simp only [hw]; constructor <;> linarith
  have hFn : ∀ y, |F y| ≤ ‖y‖ := fun y => by
    have := hF.dist_le_mul y 0
    rwa [hF0, NNReal.coe_one, one_mul, dist_zero_right, dist_zero_right, Real.norm_eq_abs] at this
  have hwb : ∀ y ∈ Metric.closedBall (0 : 𝔼 n) r, |w y| ≤ r + 3 * e := fun y hy => by
    have h1 := abs_le.1 (hwF y)
    have h2 := abs_le.1 ((hFn y).trans (mem_closedBall_zero_iff.1 hy))
    rw [abs_le]; constructor <;> linarith
  -- a point above the graph is near a point of the future of `z`
  have hnear : ∀ y ∈ Metric.closedBall (0 : 𝔼 n) r, ∀ t ∈ Icc (w y) β, T (ψ.symm (t + 4 * e, y)) - min (ε / 2) (η₀ / 2) <
      T (ψ.symm (t, y)) ∧ T z - ε / 2 < T (ψ.symm (t + 4 * e, y)) ∧
        ((r ≤ ‖y‖ ∨ β ≤ t) → T z + η₀ < T (ψ.symm (t + 4 * e, y))) := fun y hy t ht => by
    have hy' : ‖y‖ < ρ := by linarith [mem_closedBall_zero_iff.1 hy]
    have h1 := abs_le.1 (hwF y)
    have h2 := abs_le.1 (hwb y hy)
    have h3 : ((t + 4 * e, y) : ℝ × 𝔼 n) ∈ W := hFup y hy' _ (by linarith [ht.1]) (by linarith [ht.2])
    have h4 := hmar _ h3.2
    have h5 : ((t, y) : ℝ × 𝔼 n) ∈ O := ⟨by simp only; linarith [ht.1], by simp only; linarith [ht.2], hy'⟩
    have h6 := hTθ _ (hOR h5) _ (hOR h3.1) (by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_lt ?_ hθ
      rw [show t - (t + 4 * e) = -(4 * e) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
    rw [Real.dist_eq] at h6
    rw [ψ.right_inv (hc.box (hOR h3.1))] at h4
    refine ⟨by linarith [(abs_lt.1 h6).1], h4.1, fun h7 => h4.2 (h7.imp id fun h8 => ?_)⟩
    show β ≤ t + 4 * e
    linarith
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hψsm : ContMDiffOn I 𝓘(ℝ, ℝ × 𝔼 n) ∞ ψ ψ.source := by
    have h1 : ContMDiffOn I 𝓘(ℝ, ℝ × 𝔼 n) ∞ (fun x => L (extChartAt I z x - extChartAt I z z)) ψ.source := by
      have h2 : ContDiff ℝ ∞ fun e : E => L (e - extChartAt I z z) := by fun_prop
      refine h2.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (n := ∞)).mono fun x hx => ?_)
      rw [← extChartAt_source I z]; exact hc.source_subset hx
    exact h1.congr fun x hx => hc.apply x hx
  have hψsm' : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼 n) I ∞ ψ.symm ψ.target := by
    have h1 : ContMDiffOn 𝓘(ℝ, ℝ × 𝔼 n) I ∞ (fun q => (extChartAt I z).symm (extChartAt I z z + L.symm q)) ψ.target := by
      have h2 : ContDiff ℝ ∞ fun q : ℝ × 𝔼 n => extChartAt I z z + L.symm q := by fun_prop
      refine (contMDiffOn_extChartAt_symm (n := ∞) z).comp h2.contMDiff.contMDiffOn fun q hq => ?_
      show extChartAt I z z + L.symm q ∈ (extChartAt I z).target
      rw [← hc.extChartAt_symm hq]
      exact (extChartAt I z).map_source (hc.source_subset (ψ.map_target hq))
    refine h1.congr fun q hq => ?_
    rw [← hc.extChartAt_symm hq, (extChartAt I z).left_inv (hc.source_subset (ψ.map_target hq))]
  refine ⟨ψ, w, r, β, 4 * e, η₀ / 2,
    { source_subset := hψN
      contMDiffOn := hψsm
      contMDiffOn_symm := hψsm'
      mem := hc.mem
      apply_self := hc.apply_self
      r_pos := by positivity
      κ_pos := by positivity
      η_pos := by positivity
      box := fun q hq => hc.box (hOR ⟨by linarith [hq.1.1], by linarith [hq.1.2], by
        linarith [mem_closedBall_zero_iff.1 hq.2]⟩)
      smooth := hw₀.sub contDiff_const
      bound := fun y hy => by linarith [hwb y hy]
      below := ?_
      spacelike := ?_
      level := fun y hy t ht => by linarith [(hnear y hy t ht).1, (hnear y hy t ht).2.1, min_le_left (ε / 2) (η₀ / 2)]
      edge := fun y hy t ht => by
        have h1 := hnear y (mem_closedBall_zero_iff.2 hy.le) t ht
        linarith [h1.1, h1.2.2 (.inl hy.ge), min_le_right (ε / 2) (η₀ / 2)]
      top := fun y hy => by
        have h1 := hnear y hy β ⟨by linarith [(abs_le.1 (hwb y hy)).2], le_rfl⟩
        linarith [h1.1, h1.2.2 (.inr le_rfl), min_le_right (ε / 2) (η₀ / 2)] }⟩
  · have := abs_le.1 (hw₀F 0)
    rw [hF0] at this
    simp only [hw]; constructor <;> linarith
  · intro x hx hy ht v hv hVv
    set t := (ψ x).1 with htd
    set y := (ψ x).2 with hyd
    have hd : mfderiv I 𝓘(ℝ, ℝ × 𝔼 n) ψ x v = L (toE z x v) :=
      congrArg (fun Λ => Λ v) (hc.hasMFDerivAt_linear (ContinuousLinearMap.id ℝ (ℝ × 𝔼 n)) hx).mfderiv
    rw [hd]
    have hyr := mem_closedBall_zero_iff.1 hy
    have hwt := abs_le.1 ht
    have hwy := abs_le.1 (hwb y hy)
    have hxO : ψ x ∈ O := ⟨by linarith, by linarith, by linarith⟩
    have h1 := hc.outer_vector h hV hx (hOR hxO) hv hVv
    set u := L (toE z x v) with hu
    refine ⟨h1.1, ?_⟩
    have hu0 : u ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have hucone : g.InClosedCone V z (ψ.symm (ψ x)) (L.symm u) := by
      rw [ψ.left_inv hx, hu, L.symm_apply_apply]
      refine ⟨?_, ?_⟩ <;> rw [ofE_toE (hc.source_subset hx)]
      · exact hv.2
      · exact hVv.le
    set c := u.1 - κ₀ * ‖u‖ with hcd
    have huc : u - (κ₀ * ‖u‖) • ((1 : ℝ), (0 : 𝔼 n)) = (c, u.2) := by
      refine Prod.ext ?_ ?_ <;> simp [hcd]
    have hcone' : ∀ q' ∈ O, dist (ψ x) q' ≤ κ₀ → m.InCone V z (ψ.symm q') (L.symm (c, u.2)) := fun q' hq' hd => by
      rw [← huc]; exact hcone (ψ x) (hOR hxO) q' (hOR hq') hd u hu0 hucone
    have key : fderiv ℝ w₀ y u.2 ≤ c := by
      refine hw₀d y u.2 c (increment_le (v := (c, u.2)) he0 he3 hF hFn (W := W) hFup hFle (t := t) (by linarith) ?_ fun q hq q' hq' h2 => ?_)
      · have h2 := abs_le.1 (hwF y)
        rw [abs_le]; constructor <;> linarith
      · refine ⟨hq', hq.2.trans (hc.chron_segment (hOR.trans hc.box) fun p hp => ?_)⟩
        have hpO := hOconv.segment_subset hq.1 hq' hp
        obtain ⟨s, hs0, hs, hd⟩ := h2
        refine ⟨hpO, ?_⟩
        rw [hs, map_smul]
        exact (hcone' p hpO ((hd p hp).trans (by linarith))).smul hs0
    have hfd : fderiv ℝ w y = fderiv ℝ w₀ y := by simp only [hw]; rw [fderiv_sub_const]
    rw [hfd]
    have := mul_pos hκ₀ hun
    linarith

/-- **The cap of the target**: on a Hausdorff, σ-compact manifold without boundary, of dimension `n + 1`, with a time-oriented
Lorentzian metric and a time function `T`, there is at every point `z`, in every neighbourhood, a smooth space-like cap. -/
theorem IsTimeFunction.exists_isMetricCap [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) (hn : Module.finrank ℝ E = n + 1)
    (z : X) {N : Set X} (hN : N ∈ 𝓝 z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)) (w : (𝔼 n) → ℝ) (r β κ η : ℝ), g.IsMetricCap V T z N ε ψ w r β κ η := by
  obtain ⟨g', h⟩ := exists_dominates hV
  exact hT.exists_isMetricCap_of_dominates hV h hn z hN hε

/-- **The function of a cap.** Below a level just above that of `z`, a cap gives a `C^∞` function with values in `[0, 1]`, zero
out of a compact set of `N` and where `T ≤ T(z) − ε`, whose derivative on the future causal vectors is `≥ 0`, and `> 0` where
the value is in `(0, 1)`, as at `z`. -/
theorem IsMetricCap.exists_capFun [T2Space X] {T : X → ℝ} {z : X} {N : Set X} {ε : ℝ} {ψ : OpenPartialHomeomorph X (ℝ × 𝔼 n)}
    {w : (𝔼 n) → ℝ} {r β κ η : ℝ} (hc : g.IsMetricCap V T z N ε ψ w r β κ η) :
    ∃ (f : X → ℝ) (K : Set X), IsCompact K ∧ K ⊆ N ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, f x ≠ 0 → x ∈ K ∧ T z - ε < T x) ∧
      f z ∈ Ioo (0 : ℝ) 1 ∧ ∀ x, T x < T z + η → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x ∧
        ∀ v : TangentSpace I x, g.IsCausal v → g.val x (V x) v < 0 →
          0 ≤ dreal f x v ∧ (f x ∈ Ioo (0 : ℝ) 1 → 0 < dreal f x v) := by
  classical
  have hκ := hc.κ_pos
  set G : (ℝ × 𝔼 n) → ℝ := fun q => Real.smoothTransition ((q.1 - w q.2) / κ) with hG
  set A : Set X := {x | x ∈ ψ.source ∧ ‖(ψ x).2‖ < r ∧ w (ψ x).2 < (ψ x).1 ∧ (ψ x).1 < β} with hA
  set f : X → ℝ := fun x => if x ∈ A then G (ψ x) else 0 with hf
  set B : Set (ℝ × 𝔼 n) := {q | ‖q.2‖ ≤ r ∧ w q.2 ≤ q.1 ∧ q.1 ≤ β} with hB
  have hBb : B ⊆ Icc (-β) β ×ˢ Metric.closedBall 0 r := fun q hq => by
    have h1 := mem_closedBall_zero_iff.2 hq.1
    exact ⟨⟨by linarith [hc.bound _ h1, neg_abs_le (w q.2), hq.2.1], hq.2.2⟩, h1⟩
  have hBc : IsCompact B := (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset
    ((isClosed_le continuous_snd.norm continuous_const).inter ((isClosed_le (hc.smooth.continuous.comp continuous_snd)
      continuous_fst).inter (isClosed_le continuous_fst continuous_const))) hBb
  have hBt := hBb.trans hc.box
  set K := ψ.symm '' B with hK
  have hKc : IsCompact K := hBc.image_of_continuousOn (ψ.continuousOn_symm.mono hBt)
  have hAK : A ⊆ K := fun x hx => ⟨ψ x, ⟨hx.2.1.le, hx.2.2.1.le, hx.2.2.2.le⟩, ψ.left_inv hx.1⟩
  have hfA : ∀ x, f x ≠ 0 → x ∈ A := fun x hx => by
    by_contra h0; exact hx (if_neg h0)
  have hzA : z ∈ A := by
    have h1 := hc.bound 0 (Metric.mem_closedBall_self hc.r_pos.le)
    refine ⟨hc.mem, ?_, ?_, ?_⟩ <;> rw [hc.apply_self]
    · simpa using hc.r_pos
    · exact hc.below.2
    · show (0 : ℝ) < β
      linarith [abs_nonneg (w 0)]
  refine ⟨f, K, hKc, ?_, fun x => ?_, fun x hx => ⟨hAK (hfA x hx), ?_⟩, ?_, fun x hx => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact hc.source_subset (ψ.map_target (hBt hq))
  · by_cases h0 : x ∈ A
    · simp only [hf, if_pos h0]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [hf, if_neg h0]; simp
  · have h0 := hfA x hx
    have := hc.level (ψ x).2 (mem_closedBall_zero_iff.2 h0.2.1.le) (ψ x).1 ⟨h0.2.2.1.le, h0.2.2.2.le⟩
    rwa [show ((ψ x).1, (ψ x).2) = ψ x from rfl, ψ.left_inv h0.1] at this
  · simp only [hf, if_pos hzA, hG, hc.apply_self, Prod.fst_zero, Prod.snd_zero, zero_sub]
    exact ⟨Real.smoothTransition.pos_of_pos (div_pos (by linarith [hc.below.2]) hκ),
      Real.smoothTransition.lt_one_of_lt_one ((div_lt_one hκ).2 (by linarith [hc.below.1]))⟩
  · by_cases hxK : x ∈ K
    swap
    · have h0 : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy
        exact if_neg fun h1 => hy (hAK h1)
      refine ⟨contMDiffAt_const.congr_of_eventuallyEq h0, fun v _ _ => ?_⟩
      have h1 : f x = 0 := h0.eq_of_nhds
      rw [dreal, h0.mfderiv_eq, mfderiv_const, h1]
      exact ⟨le_rfl, fun h => absurd h.1 (lt_irrefl _)⟩
    · obtain ⟨q, hq, rfl⟩ := hxK
      set x := ψ.symm q with hxq
      have hxs : x ∈ ψ.source := ψ.map_target (hBt hq)
      have hψx : ψ x = q := ψ.right_inv (hBt hq)
      have hq1 : ‖q.2‖ < r := hq.1.lt_of_ne fun h0 => absurd (hc.edge q.2 h0 q.1 hq.2) (not_lt.2 hx.le)
      have hq2 : q.1 < β := hq.2.2.lt_of_ne fun h0 => by
        have := hc.top q.2 (mem_closedBall_zero_iff.2 hq.1)
        rw [← h0] at this
        exact absurd this (not_lt.2 hx.le)
      have hev : f =ᶠ[𝓝 x] G ∘ ψ := by
        have h1 : {q : ℝ × 𝔼 n | ‖q.2‖ < r ∧ q.1 < β} ∈ 𝓝 (ψ x) := by
          rw [hψx]
          exact ((isOpen_lt continuous_snd.norm continuous_const).inter (isOpen_lt continuous_fst continuous_const)).mem_nhds
            ⟨hq1, hq2⟩
        filter_upwards [ψ.open_source.mem_nhds hxs, ψ.continuousAt hxs h1] with y hy hy'
        by_cases h0 : w (ψ y).2 < (ψ y).1
        · exact if_pos ⟨hy, hy'.1, h0, hy'.2⟩
        · refine (if_neg fun h2 => h0 h2.2.2.1).trans ?_
          exact (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h0]) hκ.le)).symm
      have hGs : ContDiff ℝ ∞ G := Real.smoothTransition.contDiff.comp
        ((contDiff_fst.sub (hc.smooth.comp contDiff_snd)).div_const κ)
      have hψa := hc.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hxs)
      refine ⟨(hGs.contMDiff.contMDiffAt.comp x hψa).congr_of_eventuallyEq hev, fun v hv hVv => ?_⟩
      set a : ℝ × 𝔼 n := mfderiv I 𝓘(ℝ, ℝ × 𝔼 n) ψ x v with ha
      set σ := (q.1 - w q.2) / κ with hσ
      have hσ0 : 0 ≤ σ := div_nonneg (sub_nonneg.2 hq.2.1) hκ.le
      have hder : dreal f x v = deriv Real.smoothTransition σ * ((a.1 - fderiv ℝ w q.2 a.2) / κ) := by
        have e1 : HasFDerivAt (fun q : ℝ × 𝔼 n => (q.1 - w q.2) / κ)
            (κ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (𝔼 n) - (fderiv ℝ w q.2).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n)))) q := by
          have h1 : HasFDerivAt w (fderiv ℝ w q.2) q.2 := (hc.smooth.differentiable (by simp) q.2).hasFDerivAt
          have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub (h1.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
          have h3 := h2.const_smul κ⁻¹
          refine h3.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
          show (p.1 - w p.2) / κ = κ⁻¹ * (p.1 - w p.2)
          rw [div_eq_inv_mul]
        have e2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition σ) σ :=
          (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) σ |>.hasDerivAt
        set Λ := κ⁻¹ • (ContinuousLinearMap.fst ℝ ℝ (𝔼 n) - (fderiv ℝ w q.2).comp (ContinuousLinearMap.snd ℝ ℝ (𝔼 n))) with hΛ
        have e3 : HasFDerivAt G (deriv Real.smoothTransition σ • Λ) (ψ x) := by rw [hψx]; exact e2.comp_hasFDerivAt q e1
        have e4 := (e3.hasMFDerivAt.comp x (hψa.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
        rw [dreal, hev.mfderiv_eq]
        refine (congrArg (fun Λ => Λ v) e4).trans ?_
        show deriv Real.smoothTransition σ * (κ⁻¹ * (a.1 - fderiv ℝ w q.2 a.2)) = _
        rw [div_eq_inv_mul]
      have hfx : f x = Real.smoothTransition σ := by rw [hev.eq_of_nhds, Function.comp_apply, hψx]
      have hpos : σ < 1 → 0 < σ → 0 < dreal f x v := fun h1 h0 => by
        rw [hder]
        rw [hσ, div_lt_one hκ] at h1
        have h2 := (hc.spacelike x hxs (by rw [hψx]; exact mem_closedBall_zero_iff.2 hq.1)
          (by rw [hψx, abs_of_nonneg (sub_nonneg.2 hq.2.1)]; exact h1.le) v hv hVv).2
        rw [hψx] at h2
        exact mul_pos (GX.TimeStep.deriv_smoothTransition_pos h0 ((div_lt_one hκ).2 h1)) (div_pos (sub_pos.2 h2) hκ)
      refine ⟨?_, fun h => hpos ?_ ?_⟩
      · by_cases h0 : 0 < σ ∧ σ < 1
        · exact (hpos h0.2 h0.1).le
        · have h1 : deriv Real.smoothTransition σ = 0 := by
            rcases hσ0.eq_or_lt with h2 | h2
            · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
              rw [← h2, Real.smoothTransition.zero]; exact Real.smoothTransition.nonneg s
            · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
              rw [Real.smoothTransition.one_of_one_le (not_lt.1 fun h3 => h0 ⟨h2, h3⟩)]
              exact Real.smoothTransition.le_one s
          rw [hder, h1, zero_mul]
      · by_contra h1
        rw [hfx, Real.smoothTransition.one_of_one_le (not_lt.1 h1)] at h
        exact h.2.false
      · by_contra h1
        rw [hfx, Real.smoothTransition.zero_of_nonpos (not_lt.1 h1)] at h
        exact h.1.false

end Cap

end LorentzMetric

/-! ### § 8. An instance: a time function that is not differentiable -/

section Instance

open LorentzMetric
open scoped LorentzMetric

/-- On the plane `x² − t²`, `T = t + |x|/2` is a time function; its levels have a corner on the line `x = 0`. -/
theorem plane_isTimeFunction_corner : (plane 1 one_pos).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
    fun p : ℝ × ℝ => p.1 + |p.2| / 2 := by
  refine ⟨by fun_prop, fun J c hc r hr r' hr' hne => ?_⟩
  have h1 := hc.chron (g' := plane 2 two_pos) ((plane_dominates_iff _ _).2 one_lt_two) hr hr' hne
  have key : ∀ k : ℝ, |k| = 1 / 2 → (c r).1 + k * (c r).2 < (c r').1 + k * (c r').2 := fun k hk => by
    set Λ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ with hΛ
    refine h1.lt (f := Λ) (fun x _ => Λ.differentiableAt.mdifferentiableAt) fun x _ v hv hVv => ?_
    have h2 : dreal (I := 𝓘(ℝ, ℝ × ℝ)) Λ x v = v.1 + k * v.2 := by
      rw [dreal, mfderiv_eq_fderiv, Λ.fderiv]; rfl
    rw [h2]
    have h3 : (plane 2 two_pos).val x v v < 0 := hv
    rw [plane_val] at h3 hVv
    simp only [zero_mul, one_mul, zero_sub] at hVv
    have h4 : 0 < v.1 := by linarith
    have h5 : k ^ 2 = 1 / 4 := by rw [← sq_abs, hk]; norm_num
    by_contra hn
    push Not at hn
    have h6 : v.1 ^ 2 ≤ (k * v.2) ^ 2 := by nlinarith
    rw [mul_pow, h5] at h6
    nlinarith
  have k1 := key (1 / 2) (by norm_num)
  have k2 := key (-(1 / 2)) (by norm_num)
  show (c r).1 + |(c r).2| / 2 < (c r').1 + |(c r').2| / 2
  rcases abs_cases (c r).2 with h | h <;> rw [h.1] <;> linarith [le_abs_self (c r').2, neg_abs_le (c r').2]

/-- All the hypotheses at once: a cap at each point `z`, those of the corner line included, above the level of `T = t + |x|/2`. -/
theorem plane_exists_isMetricCap (z : ℝ × ℝ) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ) (r β κ η : ℝ),
      (plane 1 one_pos).IsMetricCap (fun _ ↦ ((1 : ℝ), (0 : ℝ))) (fun p : ℝ × ℝ => p.1 + |p.2| / 2) z N ε ψ w r β κ η :=
  plane_isTimeFunction_corner.exists_isMetricCap (plane_isTimeOrientation 1 one_pos) (by simp) z hN hε

end Instance

end GX.MetricDomination
