import GX.Lorentz.FuchsianSpacetime
import GX.Lorentz.HypTriangleDouble
import GX.BBS.RestrictOpen

/-!
# BBS § 7.1, `bbslem:spacetime_particle_corresponding_singular` clause by clause, without completeness: for every hyperbolic cone structure on a Hausdorff `S`, `M(S)` is a singular AdS spacetime whose charts carry the printed metric `h = −dt² + cos² t μ`, with a particle along each cone line, of the cone angle of its point, and every level `S × {t₀}` is a space-like surface of record orthogonal to the singular lines

Target `T-bbs-s7-particle-printed` (`roadmap/roadmap.toml`, kind `close`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N66 §§ 7 and 8 (d); DEC-213, DEC-284, DEC-288, DEC-290).

**`bbslem:spacetime_particle_corresponding_singular`** — marked under DEC-326, with DEC-284 and DEC-288 (b). The statement of
record is `GX.UnorientedHypConeStructure.spacetime_particle_printed`; for one cone point of angle `θ`, as printed,
`GX.UnorientedHypConeStructure.spacetime_particle_printed_one`. **0 `sorry`**, standard axioms only, no named
hypothesis, no cited input. The clauses on Cauchy surfaces, on the
Causality of record and on global hyperbolicity, proved for a complete geodesic `S` with a compatible metric, are
not in the printed lemma; they are in `GX.Lorentz.FuchsianSpacetime`.

> Let $S$ be a hyperbolic surface with one cone point $p$ of angle $\theta$. Denote by $\mu$ the
> corresponding singular hyperbolic metric on $S$. Let us consider the Lorentzian metric on
> $S\times (-\pi/2,\pi/2)$ given by $h= -{\rm d}t^2\ + \cos^2t \ \mu$ where $t$ is the real parameter of
> the interval $(-\pi/2,\pi/2)$. We denote by $M(S)$ the singular spacetime
> $(S\times(-\pi/2,\pi/2),h)$. (`papers/bbs/legacy/labeled/colI_v1.tex` l.2791–2802)
>
> **Lemma.** $M(S)$ is an $AdS$ spacetime with a particle corresponding to the singular line
> $\{p\}\times(-\pi/2,\pi/2)$. The corresponding cone angle is $\theta$. Level surfaces $S\times\{t\}$
> are orthogonal to the singular locus. (l.2803–2808)

## The clauses of the lemma, and the declaration that carries each

The numbers (1)–(8) are the conjuncts of `GX.UnorientedHypConeStructure.spacetime_particle_printed`.

| printed | carried by |
|---|---|
| « a hyperbolic surface » `S` | `A : UnorientedHypConeStructure S` with `[T2Space S]`. Neither closed, nor complete, nor connected: the lemma prints none of these, and none is assumed. The changes of charts lie in `hypGn ≤ kGroup (−1) 2`, of determinant `1`, so an orientation of `S` is built in: this is the convention of the paper, l.497 (« we require spacetimes to be oriented and time oriented ») |
| « with one cone point `p` » | any set `A.sing` of cone points; one cone point in `…spacetime_particle_printed_one` (`A.sing = {p}`) |
| « of angle `θ` » | a cone chart at `p` onto `HypPlaneCone θ`. The lemma prints no bound on `θ` (l.1157–1159 allows `θ > 2π`); here every `θ > 0` |
| `S × (−π/2, π/2)`, `h = −dt² + cos² t μ` | the space `ℝ × S` with the printed time `t = GX.fuchsPrintedTime s = arctan (sinh s)` (DEC-288 (b)); (2) each chart `e` of `S` gives the chart `(s, x) ↦ cos t · e(x) + sin t · n`; (3) the metric of `AdS₃` pulled back by `(t, y) ↦ cos t · y + sin t · n` is `−dt² + cos² t μ` at every `y ∈ S_n`, `μ` the metric of `S_n`, which is Riemannian (`GX.adsInner_self_pos`) |
| « is an AdS spacetime » | (1) `IsSingularAdSSpacetime (ℝ × S) A.fuchsK` |
| « with a particle » | (4) `IsParticleStructure`: every singular point is read at the vertex of a time-like model |
| « corresponding to the singular line `{p} × (−π/2, π/2)` » | (5) the singular set is exactly `ℝ × A.sing` |
| « the corresponding cone angle is `θ` » | (6) `IsParticleOfAngle (s, p) α`: a vertex reading of `(s, p)` time-like of cone angle `α` exists, and every vertex reading of `(s, p)` is time-like of cone angle `α` |
| (not printed: the mass) | (7) massive if and only if every cone angle is `< 2π` |
| « level surfaces `S × {t}` » | (8) `{t = t₀} = {s = arsinh (tan t₀)}`, a space-like surface of record |
| « are orthogonal to the singular locus » | off the singular lines, (3) with `w = 0`, `τ' = 0`: `∂_t` is orthogonal to the level; at a point of a singular line, (8) `IsLevelOrthogonalAt`, the reading below |

## Main declarations

* § 1, **the printed metric**: `GX.printedEvolPt`, its differential `GX.printedEvolDeriv`
  (`GX.hasFDerivAt_printedEvolPt`), the tangent plane `GX.hypSnTangent` of `S_n`, the bilinear form
  `GX.adsInner` of `AdS₃` (`GX.adsInner_self`: its quadratic form is `kMetric (−1)`), and
  **`GX.adsInner_printedEvolDeriv`**, `F^* g_{AdS} = −dt² + cos² t μ` at the points of `S_n`, for every `t`.
* § 2, **the levels are space-like surfaces of record, with no metric on `S`**:
  `GX.UnorientedHypConeStructure.exists_time_monotone` (near each point of `S` the time is monotone along the
  causal curves of record, through an isomorphism onto one of the models `HypPlaneCone α`),
  **`GX.UnorientedHypConeStructure.isSpacelikeSurface_level_printed`**. The strict
  `GX.HypConeStructure.fuchsK_isSpacelikeSurface_level` asks a compatible metric (`IsConeMetric`) which is
  geodesic (`[Causal.GeodesicSpace S]`), and a structure of record.
* § 3, **orthogonality at a line point**: `GX.hasDerivAt_fuchsLevelTime_zero`,
  `GX.UnorientedHypConeStructure.IsLevelOrthogonalAt`, `…isLevelOrthogonalAt` (at every cone point, every
  level).
* § 4, **the lemma**: `GX.SingularChartStructure.IsParticleOfAngle`,
  **`GX.UnorientedHypConeStructure.spacetime_particle_printed`** (any cone points),
  **`GX.UnorientedHypConeStructure.spacetime_particle_printed_one`** (one cone point, as printed). Both apply to
  a structure of record `A : HypConeStructure S` by inheritance.
* § 5, **restriction to an open set**: `GX.UnorientedHypConeStructure.restrictOpens`,
  `GX.HypConeStructure.restrictOpens`, `GX.HypConeStructure.isConeMetric_restrictOpens`.
* § 6, **instances**: `GX.HypPlaneCone.spacetime_particle_printed_punctured` (`HypPlaneCone θ` minus one regular
  point, every `θ > 0`: one cone point of angle `θ`, a compatible metric, not complete),
  `GX.HypTriangle.spacetime_particle_printed_double` (the double of a hyperbolic triangle: compact, three cone
  points of angles `2α_i`).

## Hypothesis checklist

| hypothesis | status |
|---|---|
| `[T2Space S]` | « surface »; used by (1) only, where it is necessary (`GX.UnorientedHypConeStructure.isSingularAdSSpacetime_fuchsK_iff`) |
| a compatible metric `IsConeMetric`, completeness, geodesic, second countability, connectedness | not assumed |
| the orientation of `S` | built in the definition of `UnorientedHypConeStructure` (« unoriented » there concerns the time only: its charts land in either sheet of `S_n`); the convention of l.497 |
| the time orientation of record (DEC-290: charts in the upper sheet) | not assumed; every structure of record is covered by inheritance. Without it `t` may decrease along the causal curves of record (`exists_time_monotone` gives a sign `ε = ±1` at each point) |
| `A.sing = {p}` and a cone chart of angle `θ` at `p` | printed; in `…_printed_one` only |
| `0 < θ` | « cone point of angle `θ` » |
| `t₀ ∈ (−π/2, π/2)` | printed |

## SCOPE (disclosed)

* **(a) Orthogonality at the singular line is a reading**, DEC-326 (d): DEC-288 (c) without its Cauchy clause, which
  needs completeness, and with the derivative `0` at the line. `M(S)` has no metric at a point of a singular line. `IsLevelOrthogonalAt p s₀` says that, in
  the static chart `(τ, q)` of the line about `(s₀, p)`, whose apex axis is the singular line, the level is, in the
  source of the chart, exactly a graph over the distance to the line, invariant under the rotations about the
  line and of derivative `0` there. That the slice `{τ = 0}` is orthogonal to the line in the static metric of
  `ℝ × SphHemiCone α` is not a statement of this file. Beside it, (3) holds at `y = (1, 0, 0)`, the image of the apex:
  there `t ↦ F(y, t)` is orthogonal, for the metric of `AdS₃`, to the planes `cos t · T_y S_n`. That these are the line and the
  tangent planes of the levels, read through the sectors of a cone chart, is argued and not stated in Lean.
* **(b) The metric `h` is stated in charts.** The structure `A.fuchsK` carries charts and no tensor. (2) says
  that the maps `(s, x) ↦ F(e(x), t)` are charts of it; that it has no others, and that the source of each is `ℝ × e.source`, is
  its definition (`GX.fuchsKStructure`, `GX.fuchsKChart_source`). (2) and (3)
  give its charts and the pull-back of the metric of `AdS₃` by the normal evolution, at the points of `S_n` and
  on the tangent planes of `S_n`; a metric tensor on `S` or on `M(S)` is not defined, and (3) is not composed
  with the differential of a chart `e` of `S`, `S` having no differentiable structure here.
* **(c) The space is `ℝ × S`**, with `t = arctan (sinh s)`, an increasing bijection of `ℝ` onto `(−π/2, π/2)`
  (`GX.fuchsPrintedTime_strictMono`, `GX.fuchsPrintedTime_mem_Ioo`, `GX.fuchsPrintedTime_arsinh_tan`),
  DEC-288 (b).
* **(d) Nothing causal beyond the levels**: Cauchy surfaces, the Causality of record and global hyperbolicity are
  not clauses of the printed lemma; for a structure of record on a complete geodesic `S` with a compatible metric they are in
  `GX.HypConeStructure.spacetime_particle_corresponding_singular`. Acausality of a whole level is not stated here
  (« space-like surface » asks it locally).
* **(e) A cone point of angle `2π`** is kept as a marked point (DEC-226 (a)): the « particle » then has cone angle
  `2π`, and by (7) `M(S)` is not massive.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports `GX.Lorentz.FuchsianSpacetime`, `GX.Lorentz.HypTriangleDouble` and
`GX.BBS.RestrictOpen` (DEC-33).
-/

noncomputable section

open Set Filter Topology Real NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The printed metric `h = −dt² + cos² t μ` -/

/-- **The printed normal evolution** `F(x, t) = cos t x + sin t n` (l.2815–2817). -/
def printedEvolPt (t : ℝ) (x : KAmb 2) : KAmb 2 := cos t • x + sin t • adsNormalVec

/-- The differential of `(t, x) ↦ F(x, t)`:
`(τ, w) ↦ τ (−sin t x + cos t n) + cos t w`. -/
def printedEvolDeriv (t : ℝ) (x : KAmb 2) : ℝ × KAmb 2 →L[ℝ] KAmb 2 :=
  (ContinuousLinearMap.fst ℝ ℝ (KAmb 2)).smulRight (-sin t • x + cos t • adsNormalVec) +
    cos t • ContinuousLinearMap.snd ℝ ℝ (KAmb 2)

theorem printedEvolDeriv_apply (t : ℝ) (x : KAmb 2) (τ : ℝ) (w : KAmb 2) :
    printedEvolDeriv t x (τ, w) = τ • (-sin t • x + cos t • adsNormalVec) + cos t • w := by
  simp [printedEvolDeriv]

theorem hasFDerivAt_printedEvolPt (t : ℝ) (x : KAmb 2) :
    HasFDerivAt (fun q : ℝ × KAmb 2 => printedEvolPt q.1 q.2) (printedEvolDeriv t x) (t, x) := by
  have hc : HasFDerivAt (fun q : ℝ × KAmb 2 => cos q.1)
      (-sin t • ContinuousLinearMap.fst ℝ ℝ (KAmb 2)) (t, x) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (t, x) (hasDerivAt_cos t) hasFDerivAt_fst
  have hs : HasFDerivAt (fun q : ℝ × KAmb 2 => sin q.1)
      (cos t • ContinuousLinearMap.fst ℝ ℝ (KAmb 2)) (t, x) :=
    HasDerivAt.comp_hasFDerivAt (f := Prod.fst) (t, x) (hasDerivAt_sin t) hasFDerivAt_fst
  have h := (hc.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (t, x)))).add (hs.smul_const adsNormalVec)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun q => ?_
  obtain ⟨τ, w⟩ := q
  rw [printedEvolDeriv_apply]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  module

/-- **The tangent plane** `T_x S_n = {w | w_t = 0, ⟨x, w⟩ = 0}` of `S_n = n^⊥ ∩ AdS₃` at `x`. -/
def hypSnTangent (x : KAmb 2) : Set (KAmb 2) := {w | w.2.1 = 0 ∧ kPolar (-1) x w = 0}

/-- **The bilinear form of the metric of `AdS₃`** (`kMetric (−1)` polarised). -/
def adsInner (v w : KAmb 2) : ℝ := -kPolar (-1) v w

theorem adsInner_self (v : KAmb 2) : adsInner v v = kMetric (-1) v := by
  simp only [adsInner, kPolar, kMetric, Causal.Flat.minkQ_eq_minkB]
  ring

/-- **The pull-back of the metric of `AdS₃` by the normal evolution is the printed metric** (l.2819–2820):
`⟨dF(τ, w), dF(τ', w')⟩ = −τ τ' + cos² t μ(w, w')` at every `x ∈ S_n` and every `t`, for `w`, `w'` tangent
to `S_n` at `x`, `μ` the metric of `S_n` (the restriction of the metric of `AdS₃`). -/
theorem adsInner_printedEvolDeriv (t : ℝ) {x : KAmb 2} (hx : x ∈ hypSnSet) {w w' : KAmb 2}
    (hw : w ∈ hypSnTangent x) (hw' : w' ∈ hypSnTangent x) (τ τ' : ℝ) :
    adsInner (printedEvolDeriv t x (τ, w)) (printedEvolDeriv t x (τ', w')) =
      -(τ * τ') + cos t ^ 2 * adsInner w w' := by
  obtain ⟨hw0, hw1⟩ := hw
  obtain ⟨hw0', hw1'⟩ := hw'
  obtain ⟨hx0, hx1⟩ := mem_hypSnSet_iff.1 hx
  have hin : inner ℝ x.2.2 x.2.2 = ‖x.2.2‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hcs := sin_sq_add_cos_sq t
  simp only [kPolar, Causal.Flat.minkB, hx0, hw0, hw0'] at hw1 hw1'
  rw [printedEvolDeriv_apply, printedEvolDeriv_apply]
  simp only [adsInner, kPolar, Causal.Flat.minkB, adsNormalVec, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hx0, hw0, hw0', mul_zero, smul_zero, add_zero,
    zero_add, mul_one, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hin]
  rw [real_inner_comm x.2.2 w.2.2]
  linear_combination (-(τ * τ') * sin t ^ 2) * hx1 - (τ * τ') * hcs +
    (τ' * sin t * cos t) * hw1 + (τ * sin t * cos t) * hw1'

/-- **`μ` is Riemannian**: the metric of `AdS₃` is positive definite on the tangent planes of `S_n`. -/
theorem adsInner_self_pos {x : KAmb 2} (hx : x ∈ hypSnSet) {w : KAmb 2} (hw : w ∈ hypSnTangent x)
    (hw0 : w ≠ 0) : 0 < adsInner w w := by
  obtain ⟨h1, h2⟩ := hw
  obtain ⟨hx0, hx1⟩ := mem_hypSnSet_iff.1 hx
  simp only [kPolar, Causal.Flat.minkB, hx0, h1] at h2
  have h3 : x.1 * w.1 = inner ℝ x.2.2 w.2.2 := by linarith
  have h4 : (x.1 * w.1) ^ 2 ≤ (‖x.2.2‖ * ‖w.2.2‖) ^ 2 := by
    rw [h3]
    exact sq_le_sq' (neg_le_of_abs_le (abs_real_inner_le_norm _ _)) (real_inner_le_norm _ _)
  have h5 : adsInner w w = ‖w.2.2‖ ^ 2 - w.1 ^ 2 := by
    simp only [adsInner, kPolar, Causal.Flat.minkB, h1, real_inner_self_eq_norm_sq]; ring
  have hx2 : 0 < x.1 ^ 2 := by nlinarith [sq_nonneg ‖x.2.2‖]
  have hx3 : x.1 ^ 2 = 1 + ‖x.2.2‖ ^ 2 := by linarith
  have h6 : ‖w.2.2‖ ^ 2 ≤ x.1 ^ 2 * (‖w.2.2‖ ^ 2 - w.1 ^ 2) := by
    have : x.1 ^ 2 * ‖w.2.2‖ ^ 2 = ‖w.2.2‖ ^ 2 + ‖x.2.2‖ ^ 2 * ‖w.2.2‖ ^ 2 := by rw [hx3]; ring
    nlinarith
  rw [h5]
  by_contra hcon
  have h7 : x.1 ^ 2 * (‖w.2.2‖ ^ 2 - w.1 ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx2.le (not_lt.1 hcon)
  have h8 : ‖w.2.2‖ = 0 := by nlinarith [norm_nonneg w.2.2]
  have h9 : w.2.2 = 0 := norm_eq_zero.1 h8
  rw [h9, inner_zero_right] at h3
  have h10 : w.1 = 0 := by
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h] at hx2; norm_num at hx2
    · exact h
  exact hw0 (Prod.ext h10 (Prod.ext h1 h9))

/-! ## 2. Two charts of one point, and the time along a causal curve -/

/-- A chart of a singular `(G, X)`-structure avoids its singular set. -/
theorem SingularChartStructure.notMem_sing_of_mem_atlas_source {G X M : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace M]
    (A : SingularChartStructure G X M) {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {x : M}
    (hx : x ∈ e.source) : x ∉ A.sing := fun hs => by
  have h : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
  rw [A.support_eq] at h
  exact h hs

/-- **A chart of `A` followed by the inverse of a chart of `B` is an isomorphism** of singular
`(G, X)`-structures. -/
theorem SingularChartStructure.isIso_trans_symm {G X M N : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}
    {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {f : OpenPartialHomeomorph N X}
    (hf : f ∈ B.atlas) : A.IsIso B (e.trans f.symm) := by
  refine ⟨fun x hx => ?_, fun x hx _ e₁ he₁ hx₁ f₁ hf₁ hy₁ => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hx
    exact iff_of_false (B.notMem_sing_of_mem_atlas_source hf (f.symm.map_source hx.2))
      (A.notMem_sing_of_mem_atlas_source he hx.1)
  · rw [OpenPartialHomeomorph.trans_source] at hx
    obtain ⟨g₁, hg₁⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) hx₁ hx.1
    have hy : f.symm (e x) ∈ f.source := f.symm.map_source hx.2
    obtain ⟨g₂, hg₂⟩ := eventually_smul_eq_of_mem_gxGroupoid (B.compatible f hf f₁ hf₁) hy hy₁
    have hsrc : x ∈ (e.trans f.symm).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact hx
    refine ⟨g₂ * g₁, ?_⟩
    filter_upwards [hg₁, ((e.trans f.symm).continuousAt hsrc).eventually hg₂,
      (e.trans f.symm).open_source.mem_nhds hsrc] with y h1 h2 h3
    rw [OpenPartialHomeomorph.trans_source] at h3
    have h4 : f (f.symm (e y)) = e y := f.right_inv h3.2
    have h5 : f₁ (f.symm (e y)) = g₂ • f (f.symm (e y)) := h2
    show f₁ (f.symm (e y)) = _
    rw [h5, h4, h1, mul_smul]

/-- **The time is monotone along the causal curves of record** of `M(X)`, `X` geodesic with a compatible
metric, and determines the point of the curve; used below on the models `HypPlaneCone α` only. -/
theorem HypConeStructure.fst_le_of_isCurve {X : Type*} [MetricSpace X]
    [Causal.GeodesicSpace X] (B : HypConeStructure X) (hM : B.IsConeMetric) {γ : ℝ → ℝ × X}
    (hγ : B.fuchsK.IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    (γ u).1 ≤ (γ v).1 ∧ ((γ u).1 = (γ v).1 → γ u = γ v) := by
  have h := B.staticLe_of_isCurve hM hγ hu huv hv
  exact ⟨h.1, h.eq_of_fst_eq⟩

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **Near every point `p` of `S` the time is monotone along the causal curves of record**: for one sign `ε = ±1`,
`ε s` is non-decreasing along every such curve lying over a neighbourhood `W` of `p`, and two points of the curve
at the same time are equal. No metric on `S`. (The proof takes `ε = 1` at a cone point and where `S` is charted in
the upper sheet of `S_n`, `ε = −1` where it is charted in the lower one.) -/
theorem exists_time_monotone (p : S) :
    ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ γ : ℝ → ℝ × S,
      A.fuchsK.IsCurve (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, (γ s).2 ∈ W) →
        ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 →
          ε * (γ u).1 ≤ ε * (γ v).1 ∧ ((γ u).1 = (γ v).1 → γ u = γ v) := by
  by_cases hp : p ∈ A.sing
  · obtain ⟨α, hα, φ, hpφ, -, hiso⟩ := A.cone p hp
    refine ⟨φ.source, φ.open_source, hpφ, 1, Or.inl rfl, fun γ hγ hW u v hu huv hv => ?_⟩
    have hΦ := isIso_fuchsKStructure_prod hiso
    have hγ' := hΦ.isCurve (isKInvariant_kle (-1)) hγ fun s hs => by
      rw [OpenPartialHomeomorph.prod_source]; exact ⟨trivial, hW s hs⟩
    obtain ⟨h1, h2⟩ := (HypPlaneCone.selfConeStructure α).fst_le_of_isCurve
      (HypPlaneCone.isConeMetric_self α) hγ' hu huv hv
    refine ⟨by rw [one_mul, one_mul]; exact h1, fun h => ?_⟩
    have h3 := congrArg Prod.snd (h2 h)
    exact Prod.ext h (φ.injOn (hW u ⟨hu, (huv.trans_le hv).le⟩)
      (hW v ⟨hu.trans huv.le, hv⟩) h3)
  · obtain ⟨e, he, hpe⟩ := A.toSingularChartStructure.exists_chart hp
    rcases mem_hypUpper_or_mem_hypLower (e p) with hs | hs
    · have hiso : A.toSingularChartStructure.IsIso hypPlaneUpperStructure.toSingularChartStructure
          (e.trans hypPlaneOPH.symm) :=
        SingularChartStructure.isIso_trans_symm he (mem_singleton _)
      have hsrc : p ∈ (e.trans hypPlaneOPH.symm).source := by
        rw [OpenPartialHomeomorph.trans_source]; exact ⟨hpe, hs⟩
      refine ⟨_, (e.trans hypPlaneOPH.symm).open_source, hsrc, 1, Or.inl rfl,
        fun γ hγ hW u v hu huv hv => ?_⟩
      have hγ' := (isIso_fuchsKStructure_prod hiso).isCurve (isKInvariant_kle (-1)) hγ
        fun s hs => by rw [OpenPartialHomeomorph.prod_source]; exact ⟨trivial, hW s hs⟩
      obtain ⟨h1, h2⟩ := hypPlaneUpperStructure.fst_le_of_isCurve
        hypPlaneUpperStructure_isConeMetric hγ' hu huv hv
      refine ⟨by rw [one_mul, one_mul]; exact h1, fun h => ?_⟩
      have h3 := congrArg Prod.snd (h2 h)
      exact Prod.ext h ((e.trans hypPlaneOPH.symm).injOn (hW u ⟨hu, (huv.trans_le hv).le⟩)
        (hW v ⟨hu.trans huv.le, hv⟩) h3)
    · set f := hypPlaneOPH.trans hypSnNeg.toOpenPartialHomeomorph with hf
      have hiso : A.toSingularChartStructure.IsIso hypPlaneLowerStructure.toSingularChartStructure
          (e.trans f.symm) :=
        SingularChartStructure.isIso_trans_symm he (mem_singleton _)
      have hsrc : p ∈ (e.trans f.symm).source := by
        rw [OpenPartialHomeomorph.trans_source]
        refine ⟨hpe, ?_⟩
        rw [mem_preimage, OpenPartialHomeomorph.symm_source, hf, OpenPartialHomeomorph.trans_target]
        refine ⟨trivial, ?_⟩
        show 0 < -((e p : HypSn) : KAmb 2).1
        exact neg_pos.2 hs
      refine ⟨_, (e.trans f.symm).open_source, hsrc, -1, Or.inr rfl,
        fun γ hγ hW u v hu huv hv => ?_⟩
      have hγ₁ := (isIso_fuchsKStructure_prod hiso).isCurve (isKInvariant_kle (-1)) hγ
        fun s hs => by rw [OpenPartialHomeomorph.prod_source]; exact ⟨trivial, hW s hs⟩
      have hγ' := isIso_timeFlip_lowerUpper.isCurve (isKInvariant_kle (-1)) hγ₁
        fun s _ => trivial
      obtain ⟨h1, h2⟩ := hypPlaneUpperStructure.fst_le_of_isCurve
        hypPlaneUpperStructure_isConeMetric hγ' hu huv hv
      have h1' : -(γ u).1 ≤ -(γ v).1 := h1
      refine ⟨by rw [neg_one_mul, neg_one_mul]; exact h1', fun h => ?_⟩
      have h3 := congrArg Prod.snd (h2 (show -(γ u).1 = -(γ v).1 by rw [h]))
      exact Prod.ext h ((e.trans f.symm).injOn (hW u ⟨hu, (huv.trans_le hv).le⟩)
        (hW v ⟨hu.trans huv.le, hv⟩) h3)

/-- **Every level `{s = c}` of `M(S)` is a space-like surface of record**
(`bbsdef:space_like_surface_closed_edgeless`: closed, edgeless, locally acausal, `C¹` space-like off the
singular lines), for every hyperbolic cone structure, its charts in either sheet of `S_n`, on any topological space `S`: no
metric, no completeness, no geodesic. (`GX.HypConeStructure.fuchsK_isSpacelikeSurface_level` asks a
structure of record with a compatible metric which is geodesic.) -/
theorem isSpacelikeSurface_level_printed (c : ℝ) :
    A.fuchsK.IsSpacelikeSurface {x : ℝ × S | x.1 = c} := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hac : A.fuchsK.IsLocallyAcausal {x : ℝ × S | x.1 = c} := by
    rintro ⟨s₀, p⟩ -
    obtain ⟨W, hWo, hpW, ε, hε, hmono⟩ := A.exists_time_monotone p
    refine ⟨univ ×ˢ W, (isOpen_univ.prod hWo).mem_nhds ⟨trivial, hpW⟩, ?_⟩
    rintro γ hγ hU ⟨-, hγ0⟩ ⟨-, hγ1⟩ ⟨s, hs, hne⟩
    have hγ0' : (γ 0).1 = c := hγ0
    have hγ1' : (γ 1).1 = c := hγ1
    have key := hmono γ hγ fun s hs => (hU s hs).2
    apply hne
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
    · have ha := key 0 s le_rfl h hs.2
      have hb : ε * (γ s).1 ≤ ε * (γ 1).1 := by
        rcases hs.2.eq_or_lt with h' | h'
        · rw [h']
        · exact (key s 1 h.le h' le_rfl).1
      refine (ha.2 ?_).symm
      have ha1 := ha.1
      rw [hγ0'] at ha1 ⊢
      rw [hγ1'] at hb
      rcases hε with rfl | rfl <;> linarith
  refine ⟨isClosed_eq continuous_fst continuous_const, ⟨hac.isLocallyAchronal, ?_⟩, hac,
    A.fuchsK_isSpacelikeC1_level c⟩
  rintro ⟨s₀, p⟩ hx
  have hx' : s₀ = c := hx
  obtain ⟨W, hWo, hpW, ε, hε, hmono⟩ := A.exists_time_monotone p
  refine ⟨univ ×ˢ W, (isOpen_univ.prod hWo).mem_nhds ⟨trivial, hpW⟩, ?_⟩
  rintro γ hγ hU ⟨δ, hδ, hδU, hδ0, hδ1⟩ ⟨η, hη, hηU, hη0, hη1⟩
  have ha := (hmono δ (hδ.mono fun _ _ h => KLt.kle h) (fun s hs => (hδU s hs).2) 0 1 le_rfl
    zero_lt_one le_rfl).1
  have hb := (hmono η (hη.mono fun _ _ h => KLt.kle h) (fun s hs => (hηU s hs).2) 0 1 le_rfl
    zero_lt_one le_rfl).1
  rw [hδ0, hδ1] at ha
  rw [hη0, hη1] at hb
  have ha' : ε * (γ 0).1 ≤ ε * c := by rw [← hx']; exact ha
  have hb' : ε * c ≤ ε * (γ 1).1 := by rw [← hx']; exact hb
  have hc : ContinuousOn (fun s => ε * (γ s).1) (Icc 0 1) :=
    continuousOn_const.mul (continuous_fst.comp_continuousOn hγ.1)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hc ⟨ha', hb'⟩
  refine ⟨s, hs, ?_⟩
  have hfs' : ε * (γ s).1 = ε * c := hfs
  show (γ s).1 = c
  rcases hε with rfl | rfl <;> linarith

end UnorientedHypConeStructure

/-! ## 3. « Orthogonal to the singular locus » at a point of the line -/

/-- **The time of the level is stationary at the line**: `σ ↦ arctan (sinh s / cosh r)`, `tan σ = sinh r /
cosh s`, has derivative `0` at `σ = 0`. -/
theorem hasDerivAt_fuchsLevelTime_zero (s : ℝ) : HasDerivAt (fuchsLevelTime s) 0 0 := by
  have hf : fuchsLevelTime s = fun σ => arctan (sinh s / √(1 + (tan σ * cosh s) ^ 2)) :=
    funext (fuchsLevelTime_eq s)
  rw [hf]
  have ht : HasDerivAt tan (1 / cos 0 ^ 2) 0 := hasDerivAt_tan (by simp)
  have h1 : HasDerivAt (fun σ : ℝ => 1 + (tan σ * cosh s) ^ 2) 0 0 := by
    have := ((ht.mul_const (cosh s)).pow 2).const_add 1
    refine this.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun σ : ℝ => √(1 + (tan σ * cosh s) ^ 2)) 0 0 := by
    refine (h1.sqrt (by simp)).congr_deriv ?_
    simp
  have h3 := ((hasDerivAt_const (0 : ℝ) (sinh s)).div h2 (by simp)).arctan
  refine h3.congr_deriv ?_
  simp

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **The level `{s = s₀}` is orthogonal to the singular line at `(s₀, p)`** (the reading of record DEC-326 (d):
DEC-288 (c) with the tangency at the line): there are a time-like circle `L` of cone angle `α`, a cone chart `φ` of
`S` at `p` of angle `α`, and an isomorphism `Φ` of `M(S)`, near `(s₀, p)`, onto an open set of `e(𝔢(L))`,
such that in the static chart `(τ, q) ∈ ℝ × SphHemiCone α` of the line (`q` the apex exactly on the
singular set) the level is exactly the graph `τ = f(rad q) − arctan (sinh s₀)`, `f = fuchsLevelTime s₀`;
this graph is invariant under every rotation about the line, and `f' (0) = 0`: the graph is tangent, at
its point on the line, to the slice `{τ = 0}`. -/
def IsLevelOrthogonalAt (p : S) (s₀ : ℝ) : Prop :=
  HasDerivAt (fuchsLevelTime s₀) 0 0 ∧
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
    (P : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)) (ε : ℝ≥0)
    (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1)
    (φ : OpenPartialHomeomorph S (HypPlaneCone C.coneAngle))
    (Φ : OpenPartialHomeomorph (ℝ × S) (Susp (BiSusp L))),
    Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ p ∈ φ.source ∧ φ p = HypPlaneCone.apex ∧
      A.toSingularChartStructure.IsIso (hypConeStructure C.coneAngle) φ ∧
      (s₀, p) ∈ Φ.source ∧ A.fuchsK.IsIso (Δ.liftedSusp.kSuspStructure (-1)) Φ ∧
      P.lineStaticChart h hT (Φ (s₀, p)) = (0, SphHemiCone.apex) ∧
      (∀ x ∈ Φ.source,
        ((P.lineStaticChart h hT (Φ x)).2 = SphHemiCone.apex ↔ x ∈ A.fuchsK.sing) ∧
        (x.1 = s₀ ↔ P.lineStaticChart h hT (Φ x) ∈
          fuchsLevelGraph C.coneAngle s₀ (arctan (sinh s₀)))) ∧
      ∀ (a : AddCircle C.coneAngle) (Y : ℝ × SphHemiCone C.coneAngle),
        (Y.1, SphHemiCone.rotate a Y.2) ∈ fuchsLevelGraph C.coneAngle s₀ (arctan (sinh s₀)) ↔
          Y ∈ fuchsLevelGraph C.coneAngle s₀ (arctan (sinh s₀))

/-- **At a cone point every level is orthogonal to the singular line.** -/
theorem isLevelOrthogonalAt {p : S} (hp : p ∈ A.sing) (s₀ : ℝ) : A.IsLevelOrthogonalAt p s₀ := by
  obtain ⟨L, _, C, Δ, P, hα, ε, h, hT, φ, hpt, hpφ, hφp, hiso, hsrc, hΦ, hx⟩ :=
    A.exists_cone_level_graph hp s₀
  refine ⟨hasDerivAt_fuchsLevelTime_zero s₀, L, inferInstance, C, Δ, P, hα, ε, h, hT, φ,
    ((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀), hpt, hpφ, hφp, hiso,
    hsrc, hΦ, ?_, fun x hxs => ⟨?_, ?_⟩, fun a Y => mem_fuchsLevelGraph_rotate a Y⟩
  · obtain ⟨hg, hq⟩ := hx _ hsrc
    have hq' : (P.lineStaticChart h hT ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans
        (P.fuchsLineChart h hT s₀)) (s₀, p))).2 = SphHemiCone.apex := by
      rw [hq]; exact (fuchsSpace_eq_apex_iff _ _).2 hφp
    refine Prod.ext ?_ hq'
    have hg' : _ = fuchsLevelTime s₀ (SphHemiCone.rad _) - arctan (sinh s₀) := hg
    rw [hg', hq', SphHemiCone.rad_eq_zero.2 rfl, fuchsLevelTime_zero, sub_self]
  · rw [(hx x hxs).2, fuchsSpace_eq_apex_iff]
    have hxφ : x.2 ∈ φ.source := by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source] at hxs
      exact hxs.1.2
    exact (hiso.1 x.2 hxφ).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · obtain ⟨hg, hq⟩ := hx x hxs
    constructor
    · rintro rfl; exact hg
    · intro hg₀
      set Y := P.lineStaticChart h hT ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans
        (P.fuchsLineChart h hT s₀)) x) with hY
      have e1 : Y.1 = fuchsLevelTime x.1 (SphHemiCone.rad Y.2) - arctan (sinh s₀) := hg
      have e2 : Y.1 = fuchsLevelTime s₀ (SphHemiCone.rad Y.2) - arctan (sinh s₀) := hg₀
      have hm1 : (fuchsLevelTime x.1 (SphHemiCone.rad Y.2), Y.2) ∈
          fuchsLevelGraph C.coneAngle x.1 0 := by
        show _ = _; rw [sub_zero]
      have hm2 : (fuchsLevelTime x.1 (SphHemiCone.rad Y.2), Y.2) ∈
          fuchsLevelGraph C.coneAngle s₀ 0 := by
        show fuchsLevelTime x.1 (SphHemiCone.rad Y.2) = fuchsLevelTime s₀ (SphHemiCone.rad Y.2) - 0
        linarith
      rw [← fuchsMap_image_level] at hm1 hm2
      obtain ⟨z1, hz1, hz1'⟩ := hm1
      obtain ⟨z2, hz2, hz2'⟩ := hm2
      have hinj : z1 = z2 := (fuchsChart C.coneAngle).injOn (mem_univ z1) (mem_univ z2)
        (hz1'.trans hz2'.symm)
      have hz1'' : z1.1 = x.1 := hz1
      have hz2'' : z2.1 = s₀ := hz2
      rw [← hz1'', hinj, hz2'']

end UnorientedHypConeStructure

/-! ## 4. The lemma with its printed clauses -/

/-- **`x` is a point of a particle of cone angle `α`**: some reading of `x` at the vertex of a model
`e(𝔢(L))` has `L` time-like of cone angle `α`, and every such vertex reading of `x` is time-like of cone
angle `α`. -/
def SingularChartStructure.IsParticleOfAngle {M : Type*} [TopologicalSpace M]
    (B : SingularKStructure (-1) M) (x : M) (α : ℝ) : Prop :=
  (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    C.coneAngle = α ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ B.IsSingLinePointVia x Δ) ∧
  ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData),
    B.IsSingLinePointVia x Δ → Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ C.coneAngle = α

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **The line of a cone point of angle `α` is a particle of cone angle `α`.** -/
theorem isParticleOfAngle {p : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} (hpφ : p ∈ φ.source)
    (hφp : φ p = HypPlaneCone.apex)
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) (s : ℝ) :
    A.fuchsK.IsParticleOfAngle (s, p) α :=
  ⟨A.exists_isSingLinePointVia hpφ hφp hiso s,
    fun _ _ _ _ h => A.fuchsK_coneAngle hpφ hφp hiso s h⟩

/-- **The printed lemma, for any set of cone points and without completeness** (l.2803–2808). For every
hyperbolic cone structure `A` (charts in either sheet of `S_n`; in particular every structure of record) on a Hausdorff `S`,
`M(S) = (ℝ × S, A.fuchsK)`, with the printed time `t = arctan (sinh s)`:
1. is a singular AdS spacetime;
2. has for charts the maps `(s, x) ↦ cos t · e(x) + sin t · n`, `e` a chart of `S`;
3. the metric of `AdS₃` pulled back by `(t, y) ↦ cos t · y + sin t · n` is `−dt² + cos² t μ`, at every `y ∈ S_n` and on
   the tangent plane of `S_n`, `μ` the metric of `S_n`;
4. is a particle structure;
5. is singular exactly along the lines `ℝ × {p}`, `p` a cone point;
6. for every cone point `p` and every cone chart at `p`, of angle `α` say, every `(s, p)` is a point of a particle of
   cone angle `α` (a vertex reading exists; every one is time-like of cone angle `α`);
7. is massive if and only if every cone angle is `< 2π`;
8. for `t₀ ∈ (−π/2, π/2)` the printed level `S × {t₀}` is `{s = arsinh (tan t₀)}`, it is a space-like surface of
   record, and it is orthogonal to the singular line at every cone point (`IsLevelOrthogonalAt`). -/
theorem spacetime_particle_printed [T2Space S] :
    IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧
    (∀ e ∈ A.atlas, fuchsKChart e ∈ A.fuchsK.atlas ∧ ∀ x : ℝ × S,
      ((fuchsKChart e x : kModel (-1) 2) : KAmb 2) =
        printedEvolPt (fuchsPrintedTime x.1) (e x.2 : HypSn)) ∧
    (∀ (t : ℝ), ∀ y ∈ hypSnSet,
      HasFDerivAt (fun q : ℝ × KAmb 2 => printedEvolPt q.1 q.2) (printedEvolDeriv t y) (t, y) ∧
      ∀ w ∈ hypSnTangent y, ∀ w' ∈ hypSnTangent y, ∀ τ τ' : ℝ,
        adsInner (printedEvolDeriv t y (τ, w)) (printedEvolDeriv t y (τ', w')) =
          -(τ * τ') + cos t ^ 2 * adsInner w w') ∧
    A.fuchsK.IsParticleStructure ∧ A.fuchsK.sing = univ ×ˢ A.sing ∧
    (∀ p ∈ A.sing, ∀ (α : ℝ) [Fact (0 < α)] (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
      p ∈ φ.source → φ p = HypPlaneCone.apex →
        A.toSingularChartStructure.IsIso (hypConeStructure α) φ →
          ∀ s : ℝ, A.fuchsK.IsParticleOfAngle (s, p) α) ∧
    (A.fuchsK.IsMassiveParticleStructure ↔
      ∀ p ∈ A.sing, ∀ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
        p ∈ φ.source → φ p = HypPlaneCone.apex →
          A.toSingularChartStructure.IsIso (hypConeStructure α) φ → α < 2 * π) ∧
    ∀ t₀ ∈ Ioo (-(π / 2)) (π / 2),
      {x : ℝ × S | fuchsPrintedTime x.1 = t₀} = {x : ℝ × S | x.1 = arsinh (tan t₀)} ∧
      A.fuchsK.IsSpacelikeSurface {x : ℝ × S | fuchsPrintedTime x.1 = t₀} ∧
      ∀ p ∈ A.sing, A.IsLevelOrthogonalAt p (arsinh (tan t₀)) := by
  refine ⟨A.isSingularAdSSpacetime_fuchsK, fun e he => ⟨⟨e, he, rfl⟩, fun x => ?_⟩,
    fun t y hy => ⟨hasFDerivAt_printedEvolPt t y, fun w hw w' hw' τ τ' =>
      adsInner_printedEvolDeriv t hy hw hw' τ τ'⟩,
    A.fuchsK_isParticleStructure, A.fuchsK_sing,
    fun p _ α _ φ hpφ hφp hiso s => A.isParticleOfAngle hpφ hφp hiso s,
    A.fuchsK_isMassiveParticleStructure_iff, fun t₀ ht => ⟨printedLevel_eq ht, ?_,
      fun p hp => A.isLevelOrthogonalAt hp _⟩⟩
  · rw [fuchsKChart_apply]
    exact normalEvolPt_eq_printed _ _
  · rw [printedLevel_eq ht]
    exact A.isSpacelikeSurface_level_printed _

/-- **The printed lemma, with one cone point `p` of angle `θ`** (l.2791–2808), `S` Hausdorff and not assumed
complete: `M(S)` is a singular AdS spacetime and a particle structure, singular exactly along `ℝ × {p}`; every
point of this line is a point of a particle of cone angle `θ`; `M(S)` is massive if and only if `θ < 2π`; and
every printed level `S × {t₀}`, `t₀ ∈ (−π/2, π/2)`, is a space-like surface of record, meets the singular line at
one point, and is orthogonal to it there (`IsLevelOrthogonalAt`). The charts and the metric `h` are clauses 2
and 3 of `spacetime_particle_printed`. -/
theorem spacetime_particle_printed_one [T2Space S] {p : S} (hsing : A.sing = {p}) {θ : ℝ}
    [Fact (0 < θ)] {φ : OpenPartialHomeomorph S (HypPlaneCone θ)} (hpφ : p ∈ φ.source)
    (hφp : φ p = HypPlaneCone.apex)
    (hiso : A.toSingularChartStructure.IsIso (hypConeStructure θ) φ) :
    IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧
    A.fuchsK.IsParticleStructure ∧ A.fuchsK.sing = univ ×ˢ {p} ∧
    (∀ s : ℝ, A.fuchsK.IsParticleOfAngle (s, p) θ) ∧
    (A.fuchsK.IsMassiveParticleStructure ↔ θ < 2 * π) ∧
    ∀ t₀ ∈ Ioo (-(π / 2)) (π / 2),
      A.fuchsK.IsSpacelikeSurface {x : ℝ × S | fuchsPrintedTime x.1 = t₀} ∧
      {x : ℝ × S | fuchsPrintedTime x.1 = t₀} ∩ A.fuchsK.sing = {(arsinh (tan t₀), p)} ∧
      A.IsLevelOrthogonalAt p (arsinh (tan t₀)) := by
  have hp : p ∈ A.sing := by rw [hsing]; rfl
  obtain ⟨h1, -, -, h4, h5, h6, h7, h8⟩ := A.spacetime_particle_printed
  refine ⟨h1, h4, by rw [h5, hsing], h6 p hp θ φ hpφ hφp hiso, ?_, fun t₀ ht => ?_⟩
  · rw [h7]
    refine ⟨fun h => h p hp θ inferInstance φ hpφ hφp hiso, fun h q hq α _ ψ hqψ hψq hψ => ?_⟩
    rw [hsing] at hq
    obtain rfl : q = p := hq
    rw [A.coneAngle_unique hqψ hψq hψ hpφ hφp hiso]
    exact h
  · obtain ⟨e, hs, ho⟩ := h8 t₀ ht
    refine ⟨hs, ?_, ho p hp⟩
    rw [e, h5, hsing]
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, mem_prod, mem_univ, true_and, mem_singleton_iff,
      Prod.ext_iff]

end UnorientedHypConeStructure

/-! ## 5. The restriction of a hyperbolic cone structure to an open set -/

/-- **The restriction of an `UnorientedHypConeStructure` to an open set `U`**: the restricted
structure `GX.SingularChartStructure.restrictOpens`, with the cone charts of `A` restricted to `U`. -/
def UnorientedHypConeStructure.restrictOpens {S : Type*} [TopologicalSpace S]
    (A : UnorientedHypConeStructure S) (U : TopologicalSpace.Opens S) :
    UnorientedHypConeStructure U where
  toSingularChartStructure := A.toSingularChartStructure.restrictOpens U
  cone p hp := by
    obtain ⟨α, hα, φ, hpφ, hφp, hiso⟩ := A.cone p hp
    refine ⟨α, hα, (U.openPartialHomeomorphSubtypeCoe ⟨p⟩).trans φ, ?_, ?_,
      (A.toSingularChartStructure.isIso_restrictOpens_incl U ⟨p⟩).trans hiso⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simp, by simpa using hpφ⟩
    · simpa using hφp

/-- **The restriction of a hyperbolic cone structure of record to an open set.** -/
def HypConeStructure.restrictOpens {S : Type*} [TopologicalSpace S] (A : HypConeStructure S)
    (U : TopologicalSpace.Opens S) : HypConeStructure U where
  toUnorientedHypConeStructure := A.toUnorientedHypConeStructure.restrictOpens U
  upper := by
    rintro _ ⟨e, he, h, rfl⟩ x hx
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hx
    exact A.upper e he x hx

theorem HypConeStructure.restrictOpens_sing {S : Type*} [TopologicalSpace S] (A : HypConeStructure S)
    (U : TopologicalSpace.Opens S) : (A.restrictOpens U).sing = Subtype.val ⁻¹' A.sing := rfl

/-- **A compatible metric restricts to a compatible metric.** -/
theorem HypConeStructure.isConeMetric_restrictOpens {S : Type*} [MetricSpace S]
    {A : HypConeStructure S} (hM : A.IsConeMetric) (U : TopologicalSpace.Opens S) :
    (A.restrictOpens U).IsConeMetric := by
  intro x
  obtain ⟨V, hV, h⟩ := hM x
  refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
  rcases h with ⟨e, he, hVe, hd⟩ | ⟨α, hα, φ, hVφ, hiso, hd⟩
  · refine Or.inl ⟨e.subtypeRestr ⟨x⟩, ⟨e, he, ⟨x⟩, rfl⟩, fun y hy => ?_, fun a ha b hb => ?_⟩
    · rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hVe hy
    · exact hd a ha b hb
  · refine Or.inr ⟨α, hα, (U.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans φ, fun y hy => ?_,
      (A.toSingularChartStructure.isIso_restrictOpens_incl U ⟨x⟩).trans hiso, fun a ha b hb => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨by simp, by simpa using hVφ hy⟩
    · have h := hd a ha b hb
      simpa [Subtype.dist_eq] using h

/-! ## 6. Instances -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- A regular point of `HypPlaneCone θ`, at distance `1` from the apex. -/
def offApex : HypPlaneCone θ := mk ⟨1, 0, zero_le_one⟩

omit [Fact (0 < θ)] in
theorem offApex_ne_apex : offApex θ ≠ apex := fun h => by
  have h1 : rad (offApex θ) = 1 := rad_mk _
  rw [h, rad_eq_zero.2 rfl] at h1
  exact zero_ne_one h1

/-- **The cone of angle `θ` minus one regular point.** -/
def punctured : TopologicalSpace.Opens (HypPlaneCone θ) := ⟨{offApex θ}ᶜ, isOpen_compl_singleton⟩

/-- The apex, in the punctured cone. -/
def puncturedApex : punctured θ := ⟨apex, (offApex_ne_apex θ).symm⟩

/-- **The punctured cone is not complete.** -/
theorem punctured_not_complete : ¬ CompleteSpace (punctured θ) := by
  intro h
  have h1 : IsClosed ((punctured θ : Set (HypPlaneCone θ))) :=
    (completeSpace_coe_iff_isComplete.1 h).isClosed
  have h2 : IsOpen ({offApex θ} : Set (HypPlaneCone θ)) := by
    have := h1.isOpen_compl
    rwa [show ((punctured θ : Set (HypPlaneCone θ)))ᶜ = {offApex θ} from compl_compl _] at this
  have h3 := polarHomeo.isOpenMap _ h2
  rw [image_singleton] at h3
  exact not_isOpen_singleton _ h3

/-- **Instance, not complete**: `S = HypPlaneCone θ` minus one regular point, every `θ > 0`, with the restricted
structure of record. Its metric (the distance of `HypPlaneCone θ`, restricted) is compatible and not complete, so
`GX.HypConeStructure.spacetime_particle_corresponding_singular` does not apply to it with this metric; its one cone
point is the apex, of angle `θ`, and the printed clauses of `spacetime_particle_printed_one` hold. -/
theorem spacetime_particle_printed_punctured :
    ((selfConeStructure θ).restrictOpens (punctured θ)).IsConeMetric ∧
    ¬ CompleteSpace (punctured θ) ∧
    IsSingularAdSSpacetime (ℝ × punctured θ)
      ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK ∧
    ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.IsParticleStructure ∧
    ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.sing = univ ×ˢ {puncturedApex θ} ∧
    (∀ s : ℝ, ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.IsParticleOfAngle
      (s, puncturedApex θ) θ) ∧
    (((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.IsMassiveParticleStructure ↔
      θ < 2 * π) ∧
    ∀ t₀ ∈ Ioo (-(π / 2)) (π / 2),
      ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.IsSpacelikeSurface
        {x : ℝ × punctured θ | fuchsPrintedTime x.1 = t₀} ∧
      {x : ℝ × punctured θ | fuchsPrintedTime x.1 = t₀} ∩
          ((selfConeStructure θ).restrictOpens (punctured θ)).fuchsK.sing =
        {(arsinh (tan t₀), puncturedApex θ)} ∧
      ((selfConeStructure θ).restrictOpens (punctured θ)).IsLevelOrthogonalAt (puncturedApex θ)
        (arsinh (tan t₀)) := by
  refine ⟨HypConeStructure.isConeMetric_restrictOpens (isConeMetric_self θ) _,
    punctured_not_complete θ, ?_⟩
  have hsing : ((selfConeStructure θ).restrictOpens (punctured θ)).sing = {puncturedApex θ} := by
    ext x
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  haveI hne : Nonempty (punctured θ) := ⟨puncturedApex θ⟩
  refine ((selfConeStructure θ).restrictOpens (punctured θ)).spacetime_particle_printed_one hsing
    (θ := θ) (φ := (punctured θ).openPartialHomeomorphSubtypeCoe hne) ?_ ?_
    ((hypConeStructure θ).isIso_restrictOpens_incl _ hne)
  · rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]; trivial
  · rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]; rfl

end HypPlaneCone

/-- **Instance, compact, with three cone points**: the double of a hyperbolic triangle of angles `α_i`. Its
spacetime is a singular AdS spacetime and a particle structure, singular exactly along the three lines over the
vertices, these lines being particles of cone angles `2α_i`; it is massive; every printed level is a space-like
surface of record, orthogonal to the three lines. (`HypTriangle` is inhabited for all `α_i > 0` with
`α_0 + α_1 + α_2 < π`: `GX.exists_hypTriangle`.) -/
theorem HypTriangle.spacetime_particle_printed_double (t : HypTriangle) :
    IsSingularAdSSpacetime (ℝ × t.HypDouble) t.coneStructure.fuchsK ∧
    t.coneStructure.fuchsK.IsParticleStructure ∧
    t.coneStructure.fuchsK.sing = univ ×ˢ range t.vertex ∧
    (∀ (i : Fin 3) (s : ℝ), t.coneStructure.fuchsK.IsParticleOfAngle (s, t.vertex i) (2 * t.α i)) ∧
    t.coneStructure.fuchsK.IsMassiveParticleStructure ∧
    ∀ t₀ ∈ Ioo (-(π / 2)) (π / 2),
      t.coneStructure.fuchsK.IsSpacelikeSurface
        {x : ℝ × t.HypDouble | fuchsPrintedTime x.1 = t₀} ∧
      ∀ i : Fin 3, t.coneStructure.IsLevelOrthogonalAt (t.vertex i) (arsinh (tan t₀)) := by
  obtain ⟨h1, -, -, h4, -, h6, -, h8⟩ := t.coneStructure.spacetime_particle_printed
  exact ⟨h1, h4, t.fuchsK_sing, fun i s => h6 _ ⟨i, rfl⟩ (2 * t.α i) (t.Φ i).symm
      (t.isConePoint_vertex i).1 (t.isConePoint_vertex i).2.1 (t.isConePoint_vertex i).2.2 s,
    t.fuchsK_isMassiveParticleStructure,
    fun t₀ ht => ⟨(h8 t₀ ht).2.1, fun i => (h8 t₀ ht).2.2 _ ⟨i, rfl⟩⟩⟩

end GX
