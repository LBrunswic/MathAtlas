import GX.Lorentz.SmoothTimeFunction
import GX.BBS.AcausalSlice

/-!
# BBS § 6.3: a singular AdS spacetime with particles has a time function, smooth off the lines, if and only if its regular part has a time function

Target `T-bbs-s6-time-across-lines` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2). It is
the second sentence of `bbslem:singstable` (`colI_v1.tex` l.2422–2427). No label is marked: the first sentence, on stable
causality, and the mark are in `GX/Lorentz/RegularMetric.lean`; the smoothness on the lines is in `GX.TimeSmoothLines`.
`l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**,
standard axioms only; no cited theorem.

> The singular metric `g₀` is stably causal if and only if its restriction to the regular part `M*` is stably causal.
> Therefore, `(M, g₀)` admits a smooth time function if and only if `(M*, g₀)` admits a time function. (l.2424–2426)

The words. Time functions are « maps `T : M → ℝ` which are strictly increasing along any future oriented causal curve »
(l.2375–2376). `M` is « a singular AdS manifold admitting as singularities only massive particules and no interaction »,
and « the regular part of `M` is denoted by `M*` » (l.2276–2279).

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1, `A.regOpens` its regular part.
* `IsTimeFunctionFor A T`: `T` is continuous and strictly increasing along the causal curves of record of `A`. In
  relations, `isTimeFunctionFor_iff`; on the maximal causal curves only, `isTimeFunctionFor_iff_maximal`: the same.
  `IsSmoothTimeFunctionFor A T`: also `C^∞` off the lines, with `dT(v) > 0` for every
  future causal `v ≠ 0`.
* **`GX.TimeAcrossLines.exists_smoothTimeFunctionFor_iff_reg`**: the sentence. On the right the time function is one of
  `A.restrictOpens A.regOpens`, that is of `M*` with its own structure and its own causal curves.
* `timeFunction_tfae`: a smooth time function on `M`, a time function on `M`, one on `M*`, a smooth one on `M*` are
  equivalent. `exists_isTimeFunction_iff_regTime`: the same for the Causality of record `C`.
* The step. `exists_timeStep_of_isSided`: under every closed set `S` with two sides (`GX.SlicePushOff.IsSided`) that fill
  `M`. `exists_sum_of_timeSteps`: steps whose strict sets cover `M` have a sum with small constants.
* Across the lines. `RegTime A C T`: `T` is a time function on the regular part, in relations on `M`. `aboveValue`,
  `belowValue`, `mem_aboveValue_of_le`, `isSided_value`, `exists_timeFunction_of_reg`.
* Instance, `exists_smoothTimeFunctionFor_instance`: `ℝ × HypPlaneCone θ`, any `θ > 0`, without one point of its
  particle; not globally hyperbolic; `M*` has a time function that no continuous function on `M` extends. Massive for
  `θ < 2π`: `punctured_isMassiveParticleStructure`. The two sides can be false: `adsQuadric_no_timeFunction`, `AdS₃`.

The proof is not the printed one. `T` is a time function of `M*`; at a point of a line it may jump. For `a ∈ ℝ` let `F_a` be
the points `x` with `y ≪ x` for a regular `y`, `T y > a`; `P_a` the points `x` with `x ≪ y`, `T y < a`; `S_a` the rest. On
`M*` these are `T > a`, `T < a`, `T = a`, by push-off. `S_a` has two sides in `M`: if `x ∉ P_a`, `x ≤ y`, `x ≠ y`, then
`y ∈ F_a`, because the curve from `x` to `y` runs first on the line, and then `x ≪ y`, or on a small regular arc, on
which `T` increases. At each point `z` there is a step under `S_b`, `b` a little above `inf {T u | u regular, z ≪ u}`,
strict near `z`; the sum of countably many steps is the time function.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold, massive particles only, no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible hypotheses, the class of DEC-338 (a) |
| the regular part `(M*, g₀)` | ✓ `A.restrictOpens A.regOpens`, on the subtype (DEC-274 (b)); its causal curves are those of `A` that avoid the lines |
| « time function » (l.2375–2376) | ✓ strictly increasing along every causal curve, in the reading DEC-338 (b); ⚠ « continuous » is added, see (a) |
| « smooth » (l.2426), on `M` | ⚠ weaker: `C^∞` off the lines only, see (b); there also `dT(v) > 0` for `v ≠ 0` future causal |
| « admits … if and only if … admits » | ✓ the two directions; nothing is asked of the time function of `M*` near the lines |
| « Therefore », by stable causality and the cited theorem (l.2394–2399, l.2413) | ✓ neither is used |

## SCOPE (disclosed)

* **(a) Continuous** is not printed at l.2375–2376. It is asked on `M*`, which is a hypothesis more in one direction, and
  proved on `M`. Without it the sentence is false: `GX.ContinuousNeeded.slitAdS_singstable_continuous_needed`, on an
  open set of `AdS₃`. Another example, by hand but for `slitCylinder_continuous_needed` there: let `M` be the points of `(−dt² + dx² + dy²)/y²`, `y > 0`, `t` of
  period 4, less `{t = 0, x ≤ 1}` and `{t = 2, x ≥ −1}`: AdS, no line, so `M* = M`. A causal curve cannot cross
  `t = 0` and `t = 2` one after the other; so `M` is strongly causal, and the volume of the past, for a finite measure,
  increases strictly. A continuous `T` would be constant along the null segment from `(1, 0, y)` to `(3/2, −1/2, y)`.
* **(b) On the lines** `T` is continuous and strictly increasing, and no smoothness of `T` is claimed there. The text asks
  more: l.2426 prints « a smooth time function » on `M`, and l.2404–2405 give `M` a differentiable structure, the lines
  included. It is proved in `GX.TimeSmoothLines`.
* **(c) « Time function »** is not `Causal.Causality.IsTimeFunction` alone, which asks a strict increase along the
  time-like curves only (DEC-259 (c)). The functions on `M` found here are both.
* **(d) Repeated text.** The proof of `exists_timeStep_of_isSided` is that of `GX.TimeStep.exists_timeStep_of_isCap`, which
  is stated for a Cauchy surface `S` and uses only its two sides; those of `exists_sum_of_timeSteps` and
  `isTimeFunction_of_strict` are taken from `GX.SmoothTimeFunction`. The strict files are not changed.
* **(e) Not here**: the first sentence of the lemma, stable causality, `bbsthm:stabletime`, `bbsrem:stablecausal`
  (`GX/Lorentz/RegularMetric.lean`, `GX/Lorentz/MetricTimeSmooth.lean`, `GX/Lorentz/SingularDomination.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the
strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.AdSCover GX.GraphReplace
open GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.TimeStep GX.InextensibleCurves GX.SmoothTimeFunction

namespace GX.TimeAcrossLines

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Time functions, in the causal curves of record -/

section Defs

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **A time function of `(M, A)`** (l.2375–2376, in the reading DEC-338 (b)): a map `T : M → ℝ`, continuous, « strictly
increasing along any future oriented causal curve »: for every causal curve of record `γ` of `A` over an interval `I`,
`T(γ r) < T(γ r')` for `r < r'` in `I` as soon as `γ` is not constant on `[r, r']`. No Causality enters. « Continuous »
is not printed. -/
def IsTimeFunctionFor (A : SingularKStructure κ M) (T : M → ℝ) : Prop :=
  Continuous T ∧ ∀ (I : Set ℝ) (γ : ℝ → M), IsCausalCurveOver A I γ → ∀ r ∈ I, ∀ r' ∈ I,
    (∃ s ∈ Icc r r', γ s ≠ γ r) → T (γ r) < T (γ r')

/-- **In relations**: `T` is continuous and `T x < T y` for `x ≤ y`, `x ≠ y`, in any Causality of record. -/
theorem isTimeFunctionFor_iff (hκ : κ ≤ 0) {A : SingularKStructure κ M} {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} :
    IsTimeFunctionFor A T ↔ Continuous T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y := by
  refine and_congr_right fun _ => ⟨fun h x y hxy hne => ?_, fun h I γ hγ r hr r' hr' hs =>
    lt_along_curve h ((causalCurveIn_iff hκ hC).2 hγ) hr hr' hs⟩
  obtain ⟨c, hc, h0, h1⟩ := (causallyArcConnected hC ⊤ le_rfl x y).1.1 hxy
  have h2 := h (Icc 0 1) c ((causalCurveIn_iff hκ hC).1 (hc.causalCurveIn_Icc zero_le_one)) 0
    ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [h0, h1]; exact hne.symm⟩
  rwa [h0, h1] at h2

/-- **Inextensible curves are enough**: to ask the strict increase along the maximal causal curves of record only is the
same, every causal curve of record being part of one. -/
theorem isTimeFunctionFor_iff_maximal [T1Space M] [SecondCountableTopology M] (hκ : κ ≤ 0)
    {A : SingularKStructure κ M} {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) {T : M → ℝ} :
    IsTimeFunctionFor A T ↔ Continuous T ∧ ∀ (I : Set ℝ) (γ : ℝ → M), IsMaximalCausalCurve A I γ →
      ∀ r ∈ I, ∀ r' ∈ I, (∃ s ∈ Icc r r', γ s ≠ γ r) → T (γ r) < T (γ r') := by
  refine and_congr_right fun _ => ⟨fun h I γ hγ => h I γ hγ.1, fun h I γ hγ r hr r' hr' ⟨s, hs, hne⟩ => ?_⟩
  obtain ⟨J, δ, φ, hδ, hm, hJ, he⟩ := hγ.exists_maximal hκ hC
  have hsI : s ∈ I := hγ.2.1.out hr hr' hs
  rw [← he r hr, ← he r' hr']
  exact h J δ hδ _ (hJ hr) _ (hJ hr') ⟨φ s, ⟨hm hr hsI hs.1, hm hsI hr' hs.2⟩, by rwa [he s hsI, he r hr]⟩

/-- The relation `≤` of the restriction to an open set `U` is `≤_U`. -/
theorem le_restrict_iff {C : Causal.Causality M} {U : Opens M} (x y : U) :
    ((C.restrict U).toSubtype).le ⊤ x y ↔ C.le U x y := by
  change C.le (Causal.imageOpens (⊤ : Opens U)) x y ↔ _
  rw [Causal.imageOpens_top]

/-- **A smooth time function** at κ = −1: a time function which is `C^∞` off the lines, with `dT(v) > 0` for every future
causal vector `v ≠ 0` at every regular point. On the lines it is continuous, and strictly increasing along the causal
curves; no derivative is asked there. -/
structure IsSmoothTimeFunctionFor (A : SingularKStructure (-1) M) (T : M → ℝ) : Prop where
  isTimeFunctionFor : IsTimeFunctionFor A T
  smooth : IsSmoothOffLines A T
  inc : ∀ x ∉ A.sing, IsIncAt A T x

end Defs

/-! ## 2. A step under any set with two sides, and the sum -/

section Step

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F : Set M} {z : M}

/-- **The step under any set with two sides that fill `M`**, above a cap whose region is anywhere. The proof is that of
`GX.TimeStep.exists_timeStep_of_isCap`, where `S` is a Cauchy surface; only its two sides are used there. -/
theorem exists_timeStep_of_isSided [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F)
    (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S)
    {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ a : X}
    {ν : X → ℝ} {w₀ : 𝔼} {w : X → ℝ} {ρ β : ℝ} (hcap : IsCap A F e a₀ ν w₀ w a ρ β)
    (hz : z ∈ capRegion e w a ρ β) (hzS : z ∈ P) :
    ∃ U τ, z ∈ U ∧ IsTimeStep A C ∅ S U τ := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  -- the other caps avoid a neighbourhood of `z`
  obtain ⟨V, hV, hVc, hVP⟩ := exists_mem_nhds_isClosed_subset (hs.isOpen_past.mem_nhds hzS)
  obtain ⟨U₁, f₁, hf₁, hU₁, hf₁S⟩ := exists_rising hA hC hs hcl hVc.isOpen_compl
    fun x hx h => disjoint_left.1 hs.disjoint_past (hVP h) hx
  set f := capFun expNegInvGlue e w a ρ β with hf
  have hfr : IsRising A C (S ∪ P) (capRegion e w a ρ β) f := hcap.isRising hs hC
  have hfz := hfr.pos z hz
  set k := 1 / (2 * f z) with hk
  have hk0 : 0 < k := by positivity
  set Φ : M → ℝ := fun x => k * f x + f₁ x with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => add_nonneg (mul_nonneg hk0.le (hfr.nonneg x)) (hf₁.nonneg x)
  have hΦc : ∀ x ∈ S ∪ P, ContinuousAt Φ x := fun x hx =>
    (continuousAt_const.mul (hfr.cont x hx)).add (hf₁.cont x hx)
  have hΦs : ∀ x ∈ S ∪ P, x ∉ A.sing → IsSmoothAt A Φ x ∧ IsNondecAt A Φ x := fun x hx hxs => by
    have := isSmoothAt_sum (A := A) (x := x) (Finset.univ : Finset (Fin 2))
      (f := ![fun x => k * f x, f₁]) fun i _ => by
        fin_cases i
        · exact (hfr.const_mul hk0).smooth x hx hxs
        · exact hf₁.smooth x hx hxs
    simpa [Fin.sum_univ_two] using this
  have hΦm : ∀ p q, C.le ⊤ p q → q ∈ S ∪ P → Φ p ≤ Φ q := fun p q h hq =>
    add_le_add ((hfr.const_mul hk0).mono p q h hq) (hf₁.mono p q h hq)
  have hΦV : ∀ x ∈ V, Φ x = k * f x := fun x hx => by
    rw [hΦ]; simp only [hf₁.zero x fun h => hU₁ h hx, add_zero]
  have hzV := mem_of_mem_nhds hV
  have hΦz : Φ z = 1 / 2 := by rw [hΦV z hzV, hk]; field_simp
  classical
  set τ : M → ℝ := fun x => if x ∈ P then Real.smoothTransition (Φ x) else 1 with hτ
  have hτP : ∀ x ∈ P, τ x = Real.smoothTransition (Φ x) := fun x hx => if_pos hx
  have hτ1 : ∀ x ∉ P, τ x = 1 := fun x hx => if_neg hx
  have hnP : ∀ x ∈ P, τ =ᶠ[𝓝 x] fun y => Real.smoothTransition (Φ y) := fun x hx => by
    filter_upwards [hs.isOpen_past.mem_nhds hx] with y hy using hτP y hy
  have hn1 : ∀ x ∉ P, τ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    rcases (hu ▸ mem_univ x : x ∈ P ∪ S ∪ F) with (h | h) | h
    · exact absurd h hx
    · have h1 : 1 < Φ x := by
        have := hf₁S x h
        have h2 := mul_nonneg hk0.le (hfr.nonneg x)
        simp only [hΦ]; linarith
      filter_upwards [(hΦc x (Or.inl h)).eventually (lt_mem_nhds h1)] with y hy
      by_cases hyP : y ∈ P
      · rw [hτP y hyP, Real.smoothTransition.one_of_one_le hy.le]
      · exact hτ1 y hyP
    · filter_upwards [hs.isOpen_future.mem_nhds h] with y hy
      exact hτ1 y fun h' => disjoint_left.1 hs.disjoint h' hy
  -- the strict region
  set U : Set M := interior V ∩ (P ∩ capRegion e w a ρ β ∩ Φ ⁻¹' Iio 1) with hUdef
  have hUo : IsOpen U := by
    refine isOpen_interior.inter (ContinuousOn.isOpen_inter_preimage ?_
      (hs.isOpen_past.inter hcap.isOpen_region) isOpen_Iio)
    exact fun x hx => (hΦc x (Or.inr hx.1)).continuousWithinAt
  have hU01 : ∀ x ∈ U, 0 < Φ x ∧ Φ x < 1 := fun x hx => by
    refine ⟨?_, hx.2.2⟩
    rw [hΦV x (interior_subset hx.1)]
    exact mul_pos hk0 (hfr.pos x hx.2.1.2)
  have hglue : StrictMonoOn expNegInvGlue (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_expNegInvGlue.continuous.continuousOn fun s hs' => by
      rw [interior_Ici] at hs'; exact deriv_expNegInvGlue_pos hs'
  refine ⟨U, τ, ⟨mem_interior_iff_mem_nhds.2 hV, ⟨hzS, hz⟩, by rw [mem_preimage, hΦz, mem_Iio]; norm_num⟩,
    ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hxs => ?_, fun x hxs => ?_, hUo, fun x hx y hy hxy hne => ?_, fun x hx hxs => ?_⟩⟩
  · by_cases hx : x ∈ P
    · exact (Real.smoothTransition.continuous.continuousAt.comp (hΦc x (Or.inr hx))).congr
        ((hnP x hx).mono fun y hy => hy.symm)
    · exact continuousAt_const.congr ((hn1 x hx).mono fun y hy => hy.symm)
  · by_cases hx : x ∈ P
    · rw [hτP x hx]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hτ1 x hx]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases hy : y ∈ P
    · have hx : x ∈ P := (hs.past x y hxy (Or.inr hy)).elim (fun h => h ▸ hy) id
      rw [hτP x hx, hτP y hy]
      exact smoothTransition_monotone (hΦm x y hxy (Or.inr hy))
    · rw [hτ1 y hy]
      by_cases hx : x ∈ P
      · rw [hτP x hx]; exact Real.smoothTransition.le_one _
      · rw [hτ1 x hx]
  · obtain ⟨s, hsS, -⟩ := hx
    exact (notMem_empty s hsS).elim
  · obtain ⟨s, hsS, hsx⟩ := hx
    exact hτ1 x fun h => (hs.le_mem hsx (Or.inl hsS)).elim (disjoint_left.1 hs.disjoint_past h)
      (disjoint_left.1 hs.disjoint h)
  · by_cases hx : x ∈ P
    · exact ((hΦs x (Or.inr hx) hxs).1.comp Real.smoothTransition.contDiff).1.congr (hnP x hx)
    · exact (isSmoothAt_const 1).congr (hn1 x hx)
  · by_cases hx : x ∈ P
    · obtain ⟨h1, h2⟩ := hΦs x (Or.inr hx) hxs
      exact ((h1.comp Real.smoothTransition.contDiff).2.1 smoothTransition_monotone.deriv_nonneg h2).congr
        (hnP x hx)
    · exact (isNondecAt_const 1).congr (hn1 x hx)
  · rw [hτP x hx.2.1.1, hτP y hy.2.1.1]
    refine smoothTransition_strictMonoOn ⟨(hU01 x hx).1.le, (hU01 x hx).2.le⟩
      ⟨(hU01 y hy).1.le, (hU01 y hy).2.le⟩ ?_
    rw [hΦV x (interior_subset hx.1), hΦV y (interior_subset hy.1), hf, capFun_of_mem hx.2.1.2,
      capFun_of_mem hy.2.1.2]
    have h1 := (hcap.height_lt hs hC hx.2.1.2 hxy (Or.inr hy.2.1.1)).2.2 hne
    exact mul_lt_mul_of_pos_left (hglue (sub_pos.2 hx.2.1.2.2.2.1).le (sub_pos.2 hy.2.1.2.2.2.1).le h1) hk0
  · -- near `x` the function is `ψ(k f)`
    have h1 := hcap.capFun_smooth hs hC contDiff_expNegInvGlue (fun _ => expNegInvGlue.zero_of_nonpos)
      expNegInvGlue.monotone (Or.inr hx.2.1.1) hxs
    have h2 := h1.2.2 (fun s hs' => deriv_expNegInvGlue_pos hs') hx.2.1.2
    obtain ⟨k1, -, k3⟩ := h1.1.comp (ψ := fun s => k * s) (contDiff_const.mul contDiff_id)
    have h3 := k3 (by rw [deriv_const_mul_field, deriv_id'', mul_one]; exact hk0) h2
    have h4 := (k1.comp Real.smoothTransition.contDiff).2.2 (by
      have h5 := hU01 x hx
      rw [hΦV x (interior_subset hx.1)] at h5
      exact deriv_smoothTransition_pos h5.1 h5.2) h3
    refine h4.congr ?_
    filter_upwards [hnP x hx.2.1.1, isOpen_interior.mem_nhds hx.1] with y hy hyV
    rw [hy, hΦV y (interior_subset hyV)]

/-- A step at every point `z` of a set `L` with two sides, under every such set `S` which is after a compact set `N` of
the future of `L`. -/
theorem exists_timeStep_near_of_isSided [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {L PL FL : Set M} (hL : IsSided C L PL FL) (hzL : z ∈ L) :
    ∃ N, IsCompact N ∧ N ⊆ FL ∧ ∀ S P F : Set M, IsSided C S P F →
      P ∪ S ∪ F = univ → IsClosed S → z ∈ P → N ⊆ F → ∃ U τ, z ∈ U ∧ IsTimeStep A C ∅ S U τ := by
  obtain ⟨X, _, _, e, a₀, ν, w₀, G, ρ, β, N, h1, h2, -, h3⟩ := exists_isRadialCap hA hC hL hzL univ_mem
  refine ⟨N, h1, h2, fun S P F hs hu hcl hz hN => ?_⟩
  have k := h3 _ hN
  exact exists_timeStep_of_isSided hA hC hs hu hcl k.isCap k.mem_region hz

/-- **The sum of countably many steps** whose strict sets cover `M`, with small constants. No surface enters. -/
theorem exists_sum_of_timeSteps [T2Space M] [SecondCountableTopology M] (hC : C.toPrecausality = A.precausality)
    (h : ∀ z : M, ∃ S₀ S U τ, z ∈ U ∧ IsTimeStep A C S₀ S U τ) :
    ∃ T : M → ℝ, Continuous T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧ IsSmoothOffLines A T ∧
      ∀ x ∉ A.sing, IsIncAt A T x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, continuous_const, fun x => hM.elim x, fun x => hM.elim x, fun x => hM.elim x⟩
  choose S₀ S U τ hU hτ using h
  obtain ⟨D, hD, hDU⟩ := TopologicalSpace.countable_cover_nhds fun z => (hτ z).isOpen.mem_nhds (hU z)
  have hDn : D.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hDU ▸ mem_univ x : x ∈ ⋃ z ∈ D, U z)
    exact ⟨z, hz⟩
  obtain ⟨e, rfl⟩ := hD.exists_eq_range hDn
  have hcov : ∀ x, ∃ k, x ∈ U (e k) := fun x => by
    obtain ⟨_, ⟨k, rfl⟩, hz⟩ := mem_iUnion₂.1 (hDU ▸ mem_univ x : x ∈ ⋃ z ∈ range e, U z)
    exact ⟨k, hz⟩
  have hσ := fun k => hτ (e k)
  obtain ⟨c, hc, hsm, hinc⟩ := exists_smooth_sum fun k => (hσ k).smooth
  have hcs : Summable c := summable_geometric_two.of_nonneg_of_le (fun k => (hc k).1.le) fun k => (hc k).2
  have hle : ∀ k x, 0 ≤ c k * τ (e k) x ∧ c k * τ (e k) x ≤ c k := fun k x => by
    have h1 := (hσ k).mem_Icc x
    exact ⟨mul_nonneg (hc k).1.le h1.1, mul_le_of_le_one_right (hc k).1.le h1.2⟩
  have hsx : ∀ x, Summable fun k => c k * τ (e k) x := fun x =>
    hcs.of_nonneg_of_le (fun k => (hle k x).1) fun k => (hle k x).2
  refine ⟨fun x => ∑' k, c k * τ (e k) x, ?_, fun x y hxy hne => ?_, hsm, fun x hx =>
    hinc x hx (fun k => (hσ k).nondec x hx) ?_⟩
  · exact continuous_tsum (fun k => continuous_const.mul (hσ k).continuous) hcs fun k x => by
      rw [Real.norm_of_nonneg (hle k x).1]; exact (hle k x).2
  · obtain ⟨k, hk⟩ := hcov x
    exact Summable.tsum_lt_tsum (fun j => mul_le_mul_of_nonneg_left ((hσ j).mono x y hxy) (hc j).1.le)
      (mul_lt_mul_of_pos_left (timeStep_lt (hσ k) hC hk hxy hne) (hc k).1) (hsx x) (hsx y)
  · obtain ⟨k, hk⟩ := hcov x
    exact ⟨k, (hσ k).inc x hk hx⟩

end Step

/-! ## 3. A time function of the regular part, seen from `M` -/

section Extend

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **The first step of a causal curve** from `x` to `y ≠ x`: in every neighbourhood `V` of `x` there is `w ≠ x` with
`x ≤_V w ≤ y`. -/
theorem exists_first_step [T2Space M] (hC : C.CausallyArcConnected) {x y : M} (h : C.le ⊤ x y) (hne : x ≠ y) {V : Opens M}
    (hxV : x ∈ V) : ∃ w, w ≠ x ∧ C.le V x w ∧ C.le ⊤ w y := by
  obtain ⟨c, hc, h0, h1⟩ := (hC ⊤ le_rfl x y).1.1 h
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  set K : Set ℝ := {s | s ∈ Icc (0 : ℝ) 1 ∧ c s ≠ x} with hK
  have hK1 : (1 : ℝ) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, by rw [h1]; exact hne.symm⟩
  have hKb : BddBelow K := ⟨0, fun s hs => hs.1.1⟩
  set s₁ := sInf K with hs₁
  have hs01 : s₁ ∈ Icc (0 : ℝ) 1 := ⟨le_csInf ⟨1, hK1⟩ fun s hs => hs.1.1, csInf_le hKb hK1⟩
  have hcs : c s₁ = x := by
    by_contra hn
    have hpos : 0 < s₁ := hs01.1.lt_of_ne fun h => hn (by rw [← h, h0])
    have h2 : ∀ᶠ s in 𝓝[Icc 0 1] s₁, c s ≠ x := (hcc s₁ hs01).eventually_ne hn
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
    set t := max 0 (s₁ - δ / 2) with ht
    have ht1 : t < s₁ := max_lt hpos (by linarith)
    have ht0 : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht1.le.trans hs01.2⟩
    have h3 : c t ≠ x := hsub ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right 0 (s₁ - δ / 2)], ht0⟩
    exact absurd (csInf_le hKb ⟨ht0, h3⟩) (not_le.2 ht1)
  obtain ⟨l, u, hl, hu, hr⟩ := hc.rel s₁ hs01 V le_top (by rw [hcs]; exact hxV)
  obtain ⟨s, hsK, hsu⟩ := exists_lt_of_csInf_lt ⟨1, hK1⟩ hu
  have h4 : s₁ < s := (csInf_le hKb hsK).lt_of_ne fun h => hsK.2 (by rw [← h, hcs])
  refine ⟨c s, hsK.2, hcs ▸ hr s₁ hs01 s hsK.1 hl h4 hsu, ?_⟩
  exact h1 ▸ hc.le_of_le hsK.1.1 hsK.1.2 le_rfl

variable {T : M → ℝ}

/-- **After the value `a`**: the points in the chronological future of a regular point where `T > a`. -/
def aboveValue (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : M → ℝ) (a : ℝ) : Set M :=
  {x | ∃ y ∉ A.sing, a < T y ∧ C.lt ⊤ y x}

/-- **Before the value `a`**: the points in the chronological past of a regular point where `T < a`. -/
def belowValue (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : M → ℝ) (a : ℝ) : Set M :=
  {x | ∃ y ∉ A.sing, T y < a ∧ C.lt ⊤ x y}

/-- **`T : M → ℝ` is a time function on the regular part**, in relations: continuous there, and `T x < T y` if a causal
curve of the regular part goes from `x` to `y ≠ x`. Its values on the lines do not matter. By `isTimeFunctionFor_reg_iff`
this is « `T` is a time function of `M*` », `M*` with its own structure and its own causal curves. -/
structure RegTime (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : M → ℝ) : Prop where
  cont : ContinuousOn T A.singᶜ
  strict : ∀ x y, C.le A.regOpens x y → x ≠ y → T x < T y

/-- Push-off: for regular ends `≪` is that of the regular part. -/
theorem lt_reg (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) {x y : M} (hx : x ∉ A.sing)
    (hy : y ∉ A.sing) (h : C.lt ⊤ x y) : C.lt A.regOpens x y := by
  have e : C = A.adsParticleCausality hA := causality_eq_of_toPrecausality_eq hC
  rw [e] at h ⊢
  have := (adsParticleCausality_lt_iff_regOpens hA hx hy).1 h
  rwa [top_inf_eq] at this

/-- A regular point between two points `x ≪ y`. -/
theorem exists_reg_between [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) {x y : M}
    (h : C.lt ⊤ x y) : ∃ z ∉ A.sing, C.lt ⊤ x z ∧ C.lt ⊤ z y := by
  obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC x
  obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
  obtain ⟨s, h3, h4⟩ := (h2.and (h1.eventually ((C.isOpen_lt_left ⊤ y).mem_nhds h))).exists
  obtain ⟨z, hz, hz'⟩ := hA.dense_compl_sing.inter_open_nonempty _ ((C.isOpen_lt_right ⊤ x).inter
    (C.isOpen_lt_left ⊤ y)) ⟨_, h3.1, h4⟩
  exact ⟨z, hz', hz.1, hz.2⟩

theorem reg_isOpen : IsOpen A.singᶜ := A.regOpens.isOpen

/-- A time function of the regular part increases along `≪` of `M`. -/
theorem reg_lt [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : RegTime A C T) {x y : M} (hx : x ∉ A.sing) (hy : y ∉ A.sing) (h : C.lt ⊤ x y) : T x < T y := by
  by_cases hne : x = y
  · subst hne
    obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC x
    obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
    obtain ⟨s, h3, h4, h5⟩ := (h2.and ((h1.eventually ((C.isOpen_lt_left ⊤ x).mem_nhds h)).and
      (h1.eventually (reg_isOpen.mem_nhds hx)))).exists
    exact absurd (hT.strict _ _ (C.le_of_lt (lt_reg hA hC hx h5 h3.1)) h3.2.symm)
      (hT.strict _ _ (C.le_of_lt (lt_reg hA hC h5 hx h4)) h3.2).not_gt
  · exact hT.strict _ _ (C.le_of_lt (lt_reg hA hC hx hy h)) hne

theorem mem_fut_reg [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : RegTime A C T) {x : M} (hx : x ∉ A.sing) {a : ℝ} : x ∈ aboveValue A C T a ↔ a < T x := by
  refine ⟨fun ⟨y, hy, h1, h2⟩ => h1.trans (reg_lt hA hC hT hy hx h2), fun h => ?_⟩
  obtain ⟨X, _, _, _, g, hxg, hg⟩ := (isLocStatic_particle hA hC).dual x
  obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
  obtain ⟨s, h3, h4, h5⟩ := (h2.and ((h1.eventually (reg_isOpen.mem_nhds hx)).and (h1.eventually
    ((hT.cont.continuousAt (reg_isOpen.mem_nhds hx)).eventually (lt_mem_nhds h))))).exists
  exact ⟨_, h4, h5, h3.1⟩

theorem mem_pas_reg [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : RegTime A C T) {x : M} (hx : x ∉ A.sing) {a : ℝ} : x ∈ belowValue A C T a ↔ T x < a := by
  refine ⟨fun ⟨y, hy, h1, h2⟩ => (reg_lt hA hC hT hx hy h2).trans h1, fun h => ?_⟩
  obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC x
  obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
  obtain ⟨s, h3, h4, h5⟩ := (h2.and ((h1.eventually (reg_isOpen.mem_nhds hx)).and (h1.eventually
    ((hT.cont.continuousAt (reg_isOpen.mem_nhds hx)).eventually (gt_mem_nhds h))))).exists
  exact ⟨_, h4, h5, h3.1⟩

/-- **The point of the proof**, across a line too: if `x` is not before the value `a`, and `x ≤ y`, `x ≠ y`, then `y` is
after `a`. The curve runs first either on the line, and then `x ≪ y`, or on a small arc in the regular part, along
which `T` increases. -/
theorem mem_aboveValue_of_le [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : RegTime A C T) {x y : M} {a : ℝ} (hx : x ∉ belowValue A C T a) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    y ∈ aboveValue A C T a := by
  have harc := causallyArcConnected hC
  have hpu := Causal.Causality.pushUpOn_top.2 (pushUp_particle hA hC)
  have h0 : ∀ {u : M}, C.lt ⊤ x u → C.lt ⊤ u y → y ∈ aboveValue A C T a := fun {u} h1 h2 => by
    obtain ⟨u', hu', k1, k2⟩ := exists_reg_between hA hC (h1)
    have k3 : C.lt ⊤ u' y := C.lt_trans k2 h2
    obtain ⟨v, hv, k4, k5⟩ := exists_reg_between hA hC k3
    have k6 : a ≤ T u' := not_lt.1 fun h => hx ⟨u', hu', h, k1⟩
    exact ⟨v, hv, k6.trans_lt (reg_lt hA hC hT hu' hv k4), k5⟩
  have hlt : C.lt ⊤ x y → y ∈ aboveValue A C T a := fun h => by
    obtain ⟨u, -, k1, k2⟩ := exists_reg_between hA hC h
    exact h0 k1 k2
  have hH : ∀ {u v : M}, C.le ⊤ x u → C.le A.regOpens u v → u ≠ v → C.le ⊤ v y → y ∈ aboveValue A C T a :=
    fun {u v} h1 h2 h3 h4 => by
      have hu : u ∉ A.sing := C.le_mem_left h2
      have hv : v ∉ A.sing := C.le_mem_right h2
      have k1 : a ≤ T u := not_lt.1 fun h => by
        obtain ⟨w, hw, k2, k3⟩ := (mem_pas_reg hA hC hT hu).2 h
        exact hx ⟨w, hw, k2, (hpu ⊤ le_rfl).2 h1 k3⟩
      obtain ⟨w, hw, k2, k3⟩ := (mem_fut_reg hA hC hT hv).2 (k1.trans_lt (hT.strict _ _ h2 h3))
      exact ⟨w, hw, k2, (hpu ⊤ le_rfl).1 k3 h4⟩
  by_cases hxs : x ∈ A.sing
  · obtain ⟨α, _, e, hxe, -, hchart, hap, -⟩ := exists_isStaticChart_singular hA hxs
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hxe)
    let V : Opens M := ⟨e.source ∩ e ⁻¹' ball (e x) r, e.isOpen_inter_preimage isOpen_ball⟩
    have hxV : x ∈ V := ⟨hxe, mem_ball_self hr⟩
    obtain ⟨w, hwx, h1, h2⟩ := exists_first_step harc hxy hne hxV
    have hwV : w ∈ V := C.le_mem_right h1
    by_cases hws : w ∈ A.sing
    · have h3 : (e x).2 = (e w).2 := by rw [(hap x hxe).2 hxs, (hap w hwV.1).2 hws]
      have hVe : V ≤ Causal.chartSource e := fun z hz => hz.1
      have hd := ((hchart.iso C hC V hVe _ hxV _ hwV).1.1 h1).dist_le
      rw [h3, dist_self] at hd
      have h4 : (e x).1 < (e w).1 := (sub_nonneg.1 hd).lt_of_ne fun h =>
        hwx (e.injOn hwV.1 hxe (Prod.ext h.symm h3.symm))
      have h5 := lt_of_vertical hchart hC (e x).2 h4 fun τ hτ => hrb (mem_ball_of_between (mem_ball_self hr)
        (show ((e w).1, (e x).2) ∈ ball (e x) r by rw [h3]; exact hwV.2) hτ)
      rw [show e.symm ((e x).1, (e x).2) = x from e.left_inv hxe, h3,
        show e.symm ((e w).1, (e w).2) = w from e.left_inv hwV.1] at h5
      exact hlt ((hpu ⊤ le_rfl).1 h5 h2)
    · obtain ⟨u, hu, k1, k2⟩ := exists_first_step (C := C.dual)
        (Causal.Causality.dual_causallyArcConnectedOn.2 harc) (C.le_mono le_top h1) hwx
        (show w ∈ A.regOpens from hws)
      exact hH k2 k1 hu h2
  · obtain ⟨w, hwx, h1, h2⟩ := exists_first_step harc hxy hne (show x ∈ A.regOpens from hxs)
    exact hH (C.le_refl trivial) h1 hwx.symm h2

/-- **What is neither before nor after `a` has two sides** in `M`, for a time function of the regular part only. -/
theorem isSided_value [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hT : RegTime A C T) (a : ℝ) :
    IsSided C (belowValue A C T a ∪ aboveValue A C T a)ᶜ (belowValue A C T a) (aboveValue A C T a) := by
  have hPo : IsOpen (belowValue A C T a) := by
    have : belowValue A C T a = ⋃ y ∈ {y | y ∉ A.sing ∧ T y < a}, {x | C.lt ⊤ x y} := by
      ext x; simp [belowValue, and_assoc]
    rw [this]; exact isOpen_biUnion fun y _ => C.isOpen_lt_left ⊤ y
  have hFo : IsOpen (aboveValue A C T a) := by
    have : aboveValue A C T a = ⋃ y ∈ {y | y ∉ A.sing ∧ a < T y}, {x | C.lt ⊤ y x} := by
      ext x; simp [aboveValue, and_assoc]
    rw [this]; exact isOpen_biUnion fun y _ => C.isOpen_lt_right ⊤ y
  have hd : Disjoint (belowValue A C T a) (aboveValue A C T a) := disjoint_left.2 fun x ⟨u, hu, h1, h2⟩ ⟨v, hv, h3, h4⟩ =>
    absurd (reg_lt hA hC hT hv hu (C.lt_trans h4 h2)) (not_lt.2 (h1.trans h3).le)
  refine ⟨hPo, hFo, ?_, ?_, ?_, hd, fun x hx => ?_, fun x hx => ?_, fun x y h hx => ?_, fun x y h hy => ?_⟩
  · convert isOpen_univ using 1
    ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]; tauto
  · exact disjoint_left.2 fun x h1 h2 => h2 (Or.inl h1)
  · exact disjoint_left.2 fun x h1 h2 => h1 (Or.inr h2)
  · obtain ⟨X, _, _, _, g, hxg, hg⟩ := (isLocStatic_particle hA hC).dual x
    obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
    refine mem_closure_of_tendsto h1 (h2.mono fun s hs => ?_)
    obtain ⟨u, hu, k1, k2⟩ := exists_reg_between hA hC (show C.lt ⊤ _ x from hs.1)
    obtain ⟨v, hv, k3, k4⟩ := exists_reg_between hA hC k1
    exact ⟨v, hv, (reg_lt hA hC hT hv hu k4).trans_le (not_lt.1 fun h => hx (Or.inr ⟨u, hu, h, k2⟩)), k3⟩
  · obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC x
    obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
    refine mem_closure_of_tendsto h1 (h2.mono fun s hs => ?_)
    obtain ⟨u, hu, k1, k2⟩ := exists_reg_between hA hC (show C.lt ⊤ x _ from hs.1)
    obtain ⟨v, hv, k3, k4⟩ := exists_reg_between hA hC k2
    exact ⟨v, hv, (not_lt.1 fun h => hx (Or.inl ⟨u, hu, h, k1⟩)).trans_lt (reg_lt hA hC hT hu hv k3), k4⟩
  · by_cases hne : x = y
    · exact Or.inl hne.symm
    · exact Or.inr (mem_aboveValue_of_le hA hC hT
        (hx.elim (fun h' k => h' (Or.inl k)) fun h' k => disjoint_left.1 hd k h') h hne)
  · by_cases hne : x = y
    · exact Or.inl hne
    · refine Or.inr (by_contra fun hn => ?_)
      have := mem_aboveValue_of_le hA hC hT hn h hne
      exact hy.elim (fun h' => h' (Or.inr this)) fun h' => disjoint_left.1 hd h' this

/-- **Across the lines**: if the regular part has a time function `T`, then `M` has one, `T'`, `C^∞` off the lines with
`dT'(v) > 0` for `v ≠ 0` future causal. `T` may have no continuous extension to `M`, and `T'` is not one. -/
theorem exists_timeFunction_of_reg [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hT : RegTime A C T) :
    ∃ T' : M → ℝ, Continuous T' ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T' x < T' y) ∧ IsSmoothOffLines A T' ∧
      ∀ x ∉ A.sing, IsIncAt A T' x := by
  refine exists_sum_of_timeSteps hC fun z => ?_
  have hs := isSided_value hA hC hT
  set Q : Set ℝ := T '' {u | u ∉ A.sing ∧ C.lt ⊤ z u} with hQ
  obtain ⟨u₀, hu₀, hzu₀⟩ : ∃ u ∉ A.sing, C.lt ⊤ z u := by
    obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC z
    obtain ⟨s, h⟩ := (tendsto_vertical hg hxg).2.exists
    obtain ⟨u, hu, k, -⟩ := exists_reg_between hA hC h.1
    exact ⟨u, hu, k⟩
  obtain ⟨v₀, hv₀, hvz₀⟩ : ∃ v ∉ A.sing, C.lt ⊤ v z := by
    obtain ⟨X, _, _, _, g, hxg, hg⟩ := (isLocStatic_particle hA hC).dual z
    obtain ⟨s, h⟩ := (tendsto_vertical hg hxg).2.exists
    obtain ⟨u, hu, -, k⟩ := exists_reg_between hA hC (show C.lt ⊤ _ z from h.1)
    exact ⟨u, hu, k⟩
  have hQn : Q.Nonempty := ⟨_, u₀, ⟨hu₀, hzu₀⟩, rfl⟩
  have hQl : ∀ v ∉ A.sing, C.lt ⊤ v z → ∀ q ∈ Q, T v < q := by
    rintro v hv hvz _ ⟨u, ⟨hu, hzu⟩, rfl⟩
    exact reg_lt hA hC hT hv hu (C.lt_trans hvz hzu)
  have hQb : BddBelow Q := ⟨T v₀, fun q hq => (hQl v₀ hv₀ hvz₀ q hq).le⟩
  set i := sInf Q with hi
  have hzL : z ∈ (belowValue A C T i ∪ aboveValue A C T i)ᶜ := by
    rintro (⟨u, hu, h1, h2⟩ | ⟨v, hv, h1, h2⟩)
    · exact absurd (csInf_le hQb ⟨u, ⟨hu, h2⟩, rfl⟩) (not_le.2 h1)
    · exact absurd (le_csInf hQn fun q hq => (hQl v hv h2 q hq).le) (not_le.2 h1)
  obtain ⟨N, hN, hNL, hstep⟩ := exists_timeStep_near_of_isSided hA hC (hs i) hzL
  obtain ⟨b, hb, hNb⟩ : ∃ b, i < b ∧ N ⊆ aboveValue A C T b := by
    obtain ⟨⟨b, hb⟩, h⟩ := hN.elim_directed_cover (fun b : {b // i < b} => aboveValue A C T b.1)
      (fun b => (hs b.1).isOpen_future) (fun x hx => by
        obtain ⟨y, hy, h1, h2⟩ := hNL hx
        obtain ⟨b, hb1, hb2⟩ := exists_between h1
        exact mem_iUnion.2 ⟨⟨b, hb1⟩, y, hy, hb2, h2⟩)
      (fun b b' => ⟨⟨min b.1 b'.1, lt_min b.2 b'.2⟩,
        fun x ⟨y, hy, h1, h2⟩ => ⟨y, hy, (min_le_left _ _).trans_lt h1, h2⟩,
        fun x ⟨y, hy, h1, h2⟩ => ⟨y, hy, (min_le_right _ _).trans_lt h1, h2⟩⟩)
    exact ⟨b, hb, h⟩
  obtain ⟨_, ⟨u, ⟨hu, hzu⟩, rfl⟩, hub⟩ := exists_lt_of_csInf_lt hQn hb
  obtain ⟨U, τ, h1, h2⟩ := hstep _ _ _ (hs b) (by
      ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]; tauto)
    (((hs b).isOpen_past.union (hs b).isOpen_future).isClosed_compl) ⟨u, hu, hub, hzu⟩ hNb
  exact ⟨_, _, U, τ, h1, h2⟩

/-- Continuous and strictly increasing for `≤` is a time function of the Causality (DEC-259 (c)), which asks a
strict increase along `≪` only. The proof is in that of `GX.SmoothTimeFunction.isCauchyTimeFunction_of_strict`. -/
theorem isTimeFunction_of_strict [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) : C.IsTimeFunction T := by
  have hl := isLocStatic_particle hA hC
  have hle : ∀ x y, C.le ⊤ x y → T x ≤ T y := fun x y h => by
    by_cases hne : x = y
    · rw [hne]
    · exact (hT x y h hne).le
  rw [Causal.Causality.isTimeFunction_iff_order (causallyArcConnected hC), Causal.Causality.isTimeFunctionOrder_iff]
  refine ⟨hTc, isOpenMap_iff_nhds_le.2 fun x V' hV' => ?_, hle, fun x y hxy => ?_⟩
  · obtain ⟨V, hV, hVV⟩ : ∃ V ∈ 𝓝 x, T '' V ⊆ V' := ⟨T ⁻¹' V', hV', image_preimage_subset _ _⟩
    have h1 := image_mem_nhdsGE hl hTc hT hV
    have h2 := image_mem_nhdsGE hl.dual (T := fun x => -T x) hTc.neg
      (fun x y h hne => neg_lt_neg (hT y x h (Ne.symm hne))) hV
    have h3 : T '' V ∈ 𝓝[≤] T x := by
      filter_upwards [tendsto_neg_nhdsLE.eventually h2] with t ⟨y, hy, hyt⟩
      exact ⟨y, hy, neg_injective hyt⟩
    rw [← nhdsLE_sup_nhdsGE]
    exact mem_of_superset (show T '' V ∈ 𝓝[≤] T x ⊔ 𝓝[≥] T x from ⟨h3, h1⟩) hVV
  · obtain ⟨X, _, _, _, g, hxg, hg⟩ := hl x
    obtain ⟨h1, h2⟩ := tendsto_vertical hg hxg
    obtain ⟨s, h3, h4⟩ := (h2.and (h1.eventually ((C.isOpen_lt_left ⊤ y).mem_nhds hxy))).exists
    exact (hT _ _ (C.le_of_lt h3.1) h3.2.symm).trans_le (hle _ _ (C.le_of_lt h4))

end Extend

/-! ## 4. The sentence -/

section Sentence

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **« `(M*, g₀)` admits a time function »**, in relations on `M`: `M*` is the regular part with its own structure
`A.restrictOpens A.regOpens`, whose causal curves are those of `A` that avoid the lines. -/
theorem isTimeFunctionFor_reg_iff (hC : C.toPrecausality = A.precausality) {T : M → ℝ} :
    IsTimeFunctionFor (A.restrictOpens A.regOpens) (fun x : A.regOpens => T x) ↔ RegTime A C T := by
  rw [isTimeFunctionFor_iff (by norm_num) (toPrecausality_restrict_toSubtype (U := A.regOpens) hC)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨continuousOn_iff_continuous_restrict.2 h1, fun x y h hne => h2 ⟨x, C.le_mem_left h⟩ ⟨y, C.le_mem_right h⟩
      ((le_restrict_iff _ _).2 h) fun e => hne (congrArg Subtype.val e)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨continuousOn_iff_continuous_restrict.1 h1, fun x y h hne => h2 x y ((le_restrict_iff _ _).1 h)
      fun e => hne (Subtype.ext e)⟩

/-- Every function on the regular part is the restriction of one on `M`. -/
theorem exists_extend (T : A.regOpens → ℝ) : ∃ T' : M → ℝ, (fun x : A.regOpens => T' x) = T := by
  classical
  exact ⟨fun x => if h : x ∈ A.regOpens then T ⟨x, h⟩ else 0, funext fun x => dif_pos x.2⟩

/-- The restriction to the regular part of a time function is one. -/
theorem IsTimeFunctionFor.reg (hA : A.IsParticleStructure) {T : M → ℝ} (hT : IsTimeFunctionFor A T) :
    IsTimeFunctionFor (A.restrictOpens A.regOpens) fun x : A.regOpens => T x := by
  have hC := A.adsParticleCausality_toPrecausality hA
  obtain ⟨h1, h2⟩ := (isTimeFunctionFor_iff (by norm_num) hC).1 hT
  exact (isTimeFunctionFor_reg_iff hC).2 ⟨h1.continuousOn,
    fun x y h => h2 x y ((A.adsParticleCausality hA).le_mono le_top h)⟩

/-- **From the regular part to `M`.** -/
theorem exists_smoothTimeFunctionFor_of_reg [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (h : ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T) :
    ∃ T : M → ℝ, IsSmoothTimeFunctionFor A T := by
  have hC := A.adsParticleCausality_toPrecausality hA
  obtain ⟨T₀, hT₀⟩ := h
  obtain ⟨T, rfl⟩ := exists_extend T₀
  obtain ⟨T', h1, h2, h3, h4⟩ := exists_timeFunction_of_reg hA hC ((isTimeFunctionFor_reg_iff hC).1 hT₀)
  exact ⟨T', (isTimeFunctionFor_iff (by norm_num) hC).2 ⟨h1, h2⟩, h3, h4⟩

/-- **A time function gives a smooth one**: no Cauchy surface is asked. -/
theorem exists_smoothTimeFunctionFor [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (h : ∃ T : M → ℝ, IsTimeFunctionFor A T) : ∃ T : M → ℝ, IsSmoothTimeFunctionFor A T :=
  exists_smoothTimeFunctionFor_of_reg hA (h.imp' (fun T x => T x) fun _ hT => hT.reg hA)

/-- **The second sentence of `bbslem:singstable`, « smooth » being asked off the lines only** (l.2425–2426): « `(M, g₀)` admits a smooth time function if and only
if `(M*, g₀)` admits a time function ». `A` is a particle structure at κ = −1, of any cone angles, on a Hausdorff and
second countable `M`; `M*` is its regular part with its own structure and its own causal curves, which avoid the lines;
« smooth » is `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0` future causal. Nothing is asked of the time function
of `M*` near the lines. -/
theorem exists_smoothTimeFunctionFor_iff_reg [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    (∃ T : M → ℝ, IsSmoothTimeFunctionFor A T) ↔
      ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T :=
  ⟨fun ⟨_, hT⟩ => ⟨_, hT.isTimeFunctionFor.reg hA⟩, exists_smoothTimeFunctionFor_of_reg hA⟩

/-- **The four readings of the sentence are equivalent**: a smooth time function on `M`, a time function on `M`, one on
`M*`, a smooth one on `M*`. -/
theorem timeFunction_tfae [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    List.TFAE [∃ T : M → ℝ, IsSmoothTimeFunctionFor A T, ∃ T : M → ℝ, IsTimeFunctionFor A T,
      ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T,
      ∃ T : A.regOpens → ℝ, IsSmoothTimeFunctionFor (A.restrictOpens A.regOpens) T] := by
  tfae_have 1 → 2 := fun ⟨T, h⟩ => ⟨T, h.isTimeFunctionFor⟩
  tfae_have 2 → 1 := exists_smoothTimeFunctionFor hA
  tfae_have 1 ↔ 3 := exists_smoothTimeFunctionFor_iff_reg hA
  tfae_have 4 → 3 := fun ⟨T, h⟩ => ⟨T, h.isTimeFunctionFor⟩
  tfae_have 3 → 4 := exists_smoothTimeFunctionFor hA.restrictOpens
  tfae_finish

/-- **The same with a Causality**, `C` that of record: the time function of `M` is also one of `C` (DEC-259 (c)). -/
theorem exists_isTimeFunction_iff_regTime [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    (∃ T : M → ℝ, C.IsTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧ IsSmoothOffLines A T ∧
      ∀ x ∉ A.sing, IsIncAt A T x) ↔ ∃ T : M → ℝ, RegTime A C T := by
  constructor
  · rintro ⟨T, h, h2, -⟩
    exact ⟨T, h.continuous.continuousOn, fun x y hxy hne => h2 x y (C.le_mono le_top hxy) hne⟩
  · rintro ⟨T, h⟩
    obtain ⟨T', h1, h2, h3, h4⟩ := exists_timeFunction_of_reg hA hC h
    exact ⟨T', isTimeFunction_of_strict hA hC h1 h2, h2, h3, h4⟩

end Sentence

/-! ## 5. An instance: not globally hyperbolic, with a particle, `T` with no continuous extension -/

section Instance

open HypPlaneCone

variable {θ : ℝ}

/-- `t + c(t/σ)`, `σ` the distance to the apex, `c` the projection of `ℝ` to `[−1, 1]`. -/
def jumpTime (p : ℝ × HypPlaneCone θ) : ℝ := p.1 + max (-1) (min 1 (p.1 / rad p.2))

theorem rad_pos {x : HypPlaneCone θ} (hx : x ≠ apex) : 0 < rad x :=
  (rad_nonneg x).lt_of_ne fun h => hx (rad_eq_zero.1 h.symm)

/-- `c(t/σ)` does not decrease along the cones `|σ' − σ| ≤ t' − t`, off `σ = 0`. -/
theorem clamp_div_mono {t t' σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') (h : |σ' - σ| ≤ t' - t) :
    max (-1) (min 1 (t / σ)) ≤ max (-1) (min 1 (t' / σ')) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt t (-σ) with h3 | h3
  · have : t / σ ≤ -1 := by rw [div_le_iff₀ hσ]; linarith
    rw [max_eq_left ((min_le_right _ _).trans this)]; exact le_max_left _ _
  rcases le_or_gt σ' t' with h4 | h4
  · have : 1 ≤ t' / σ' := by rw [le_div_iff₀ hσ']; linarith
    rw [min_eq_left this]
    exact max_le_max le_rfl (min_le_left _ _)
  · refine max_le_max le_rfl (min_le_min le_rfl ?_)
    rw [div_le_div_iff₀ hσ hσ']
    have h5 : |t| ≤ σ := abs_le.2 ⟨h3.le, by linarith⟩
    have h6 : t * (σ' - σ) ≤ σ * (t' - t) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul h5 h (abs_nonneg _) hσ.le)
    nlinarith

variable [Fact (0 < θ)] in
theorem jumpTime_lt {p q : ℝ × HypPlaneCone θ} (hp : p.2 ≠ apex) (hq : q.2 ≠ apex)
    (h : (Causal.staticCausality (HypPlaneCone θ)).le ⊤ p q) (hne : p ≠ q) : jumpTime p < jumpTime q := by
  have h1 := Causal.staticCausality.le_top_iff.1 h
  have h2 : |rad q.2 - rad p.2| ≤ q.1 - p.1 := by
    refine le_trans ?_ h1
    have := abs_dist_sub_le q.2 p.2 apex
    rwa [dist_comm q.2 apex, dist_comm p.2 apex, dist_comm q.2 p.2] at this
  exact add_lt_add_of_lt_of_le (Causal.staticCausality.fst_lt_of_le h hne) (clamp_div_mono (rad_pos hp) (rad_pos hq) h2)

theorem continuous_rad : Continuous (rad : HypPlaneCone θ → ℝ) := continuous_const.dist continuous_id

theorem continuousOn_jumpTime : ContinuousOn (jumpTime (θ := θ)) {p | p.2 ≠ apex} := by
  have hc : Continuous fun s : ℝ => max (-1) (min 1 s) := by fun_prop
  exact continuousOn_fst.add (hc.comp_continuousOn (continuousOn_fst.div
    (continuous_rad.comp continuous_snd).continuousOn fun p hp => (rad_pos hp).ne'))

variable [Fact (0 < θ)]

theorem neBot_nhdsNE_apex : (𝓝[≠] (apex : HypPlaneCone θ)).NeBot := by
  have h : Tendsto (polarHomeo (α := θ)).symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] apex) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun w hw e => hw ?_⟩
    · have := (polarHomeo (α := θ)).symm.continuous.tendsto 0
      rw [← polarHomeo_apex (α := θ), Homeomorph.symm_apply_apply] at this
      rw [← polarHomeo_apex (α := θ)]
      exact this.mono_left nhdsWithin_le_nhds
    · have := congrArg (polarHomeo (α := θ)) e
      rwa [Homeomorph.apply_symm_apply, polarHomeo_apex] at this
  exact h.neBot

/-- **`jumpTime` has no continuous extension at `(0, apex)`**: its limits along `t = σ` and `t = −σ` are `1` and `−1`. -/
theorem jumpTime_no_extension {T : ℝ × HypPlaneCone θ → ℝ} (h : ∀ᶠ p in 𝓝 (0, apex), p.2 ≠ apex → T p = jumpTime p) :
    ¬ ContinuousAt T (0, apex) := fun hc => by
  haveI := neBot_nhdsNE_apex (θ := θ)
  have key : ∀ ε : ℝ, |ε| = 1 → T (0, apex) = ε := fun ε hε => by
    have h1 : Tendsto (fun q : HypPlaneCone θ => (ε * rad q, q)) (𝓝[≠] apex) (𝓝 (0, apex)) := by
      have : Continuous fun q : HypPlaneCone θ => (ε * rad q, q) :=
        (continuous_const.mul continuous_rad).prodMk continuous_id
      have h2 := this.tendsto apex
      rw [show rad (apex : HypPlaneCone θ) = 0 from rad_eq_zero.2 rfl, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun q : HypPlaneCone θ => ε * rad q + ε) (𝓝[≠] apex) (𝓝 ε) := by
      have : Continuous fun q : HypPlaneCone θ => ε * rad q + ε :=
        (continuous_const.mul continuous_rad).add continuous_const
      have h2 := this.tendsto apex
      rw [show rad (apex : HypPlaneCone θ) = 0 from rad_eq_zero.2 rfl, mul_zero, zero_add] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hc.tendsto.comp h1) (h3.congr' ?_)
    filter_upwards [h1.eventually h, self_mem_nhdsWithin] with q hq hq'
    have h4 := hq hq'
    show _ = T (ε * rad q, q)
    rw [h4, jumpTime]
    show _ = ε * rad q + max (-1) (min 1 (ε * rad q / rad q))
    rw [mul_div_cancel_right₀ _ (rad_pos hq').ne']
    obtain ⟨h5, h6⟩ := abs_le.1 hε.le
    rw [min_eq_right h6, max_eq_right h5]
  have h1 := key 1 (by simp)
  have h2 := key (-1) (by simp)
  linarith

/-- In any open set `U` of `ℝ × HypPlaneCone θ`, `jumpTime` is a time function of the regular part. -/
theorem regTime_jumpTime (U : Opens (ℝ × HypPlaneCone θ)) :
    RegTime ((selfConeStructure θ).fuchsK.restrictOpens U)
      (((Causal.staticCausality (HypPlaneCone θ)).restrict U).toSubtype) fun x : U => jumpTime x.1 := by
  have hreg : ∀ x : U, x ∉ ((selfConeStructure θ).fuchsK.restrictOpens U).sing → x.1.2 ≠ apex := fun x hx e =>
    hx ⟨trivial, e⟩
  refine ⟨continuousOn_jumpTime.comp continuous_subtype_val.continuousOn hreg, fun x y h hne => ?_⟩
  have hx := hreg x (((Causal.staticCausality (HypPlaneCone θ)).restrict U).toSubtype.le_mem_left h)
  have hy := hreg y (((Causal.staticCausality (HypPlaneCone θ)).restrict U).toSubtype.le_mem_right h)
  refine jumpTime_lt hx hy ?_ fun e => hne (Subtype.ext e)
  exact (Causal.staticCausality (HypPlaneCone θ)).le_mono le_top
    ((le_restrict_iff x y).1 (((Causal.staticCausality (HypPlaneCone θ)).restrict U).toSubtype.le_mono le_top h))

/-- `ℝ × HypPlaneCone θ` without the point `(1, apex)` of the particle. -/
def punctured (θ : ℝ) : Opens (ℝ × HypPlaneCone θ) := ⟨{(1, apex)}ᶜ, isOpen_compl_singleton⟩

/-- A point `(1, q)`, `q ≠ apex` near the apex, is between `(0, apex)` and `(2, apex)` without the point `(1, apex)`. -/
theorem le_punctured {q : HypPlaneCone θ} (hq : q ≠ apex) (hd : dist apex q ≤ 1) :
    (Causal.staticCausality (HypPlaneCone θ)).le (punctured θ) (0, apex) (1, q) ∧
      (Causal.staticCausality (HypPlaneCone θ)).le (punctured θ) (1, q) (2, apex) := by
  set C := Causal.staticCausality (HypPlaneCone θ) with hCd
  have harc : C.CausallyArcConnected :=
    causallyArcConnected ((selfConeStructure θ).toPrecausality_staticCausality (isConeMetric_self θ))
  have hrel := C.isRelFamily_le
  have key : ∀ x y, C.le ⊤ x y → (C.le ⊤ x (1, apex) → ¬ C.le ⊤ (1, apex) y) → C.le (punctured θ) x y :=
    fun x y h hn => by
      obtain ⟨c, hc, h0, h1⟩ := (harc ⊤ le_rfl x y).1.1 h
      refine (harc (punctured θ) le_top x y).1.2 ⟨c, ⟨fun r hr e => ?_, fun t ht N _ => hc.rel t ht N le_top⟩, h0, h1⟩
      have e' : c r = (1, apex) := e
      exact hn (by have := hc.le_of_le le_rfl hr.1 hr.2; rwa [h0, e'] at this)
        (by have := hc.le_of_le hr.1 hr.2 le_rfl; rwa [h1, e'] at this)
  have h0 : ∀ {a b : HypPlaneCone θ}, C.le ⊤ (1, a) (1, b) → a = b := fun {a b} h => by
    have := Causal.staticCausality.le_top_iff.1 h
    exact dist_le_zero.1 (by simpa using this)
  constructor
  · refine key _ _ (Causal.staticCausality.le_top_iff.2 (by simpa using hd)) fun _ h => hq (h0 h).symm
  · refine key _ _ (Causal.staticCausality.le_top_iff.2 ?_) fun h => (hq (h0 h)).elim
    show dist q apex ≤ 2 - 1
    rw [dist_comm]; linarith

/-- It is not globally hyperbolic: a diamond is not compact. -/
theorem punctured_not_globallyHyperbolic :
    ¬ (((Causal.staticCausality (HypPlaneCone θ)).restrict (punctured θ)).toSubtype).GloballyHyperbolic := by
  intro hG
  haveI := neBot_nhdsNE_apex (θ := θ)
  have hx : ((0, apex) : ℝ × HypPlaneCone θ) ∈ punctured θ := fun e => by simpa using congrArg Prod.fst e
  have hy : ((2, apex) : ℝ × HypPlaneCone θ) ∈ punctured θ := fun e => by simpa using congrArg Prod.fst e
  have hK := (hG.2 ⟨_, hx⟩ ⟨_, hy⟩).image continuous_subtype_val
  have h1 : Tendsto (fun q : HypPlaneCone θ => ((1 : ℝ), q)) (𝓝[≠] apex) (𝓝 (1, apex)) :=
    ((continuous_const.prodMk continuous_id).tendsto apex).mono_left nhdsWithin_le_nhds
  obtain ⟨z, -, hz⟩ := hK.isClosed.mem_of_tendsto h1 (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (closedBall_mem_nhds apex one_pos)] with q hq hd
    obtain ⟨h2, h3⟩ := le_punctured hq (by rw [dist_comm]; exact hd)
    exact ⟨⟨_, Causal.Precausality.le_mem_right _ h2⟩, Causal.Causality.mem_diamond.2
      ⟨(le_restrict_iff _ _).2 h2, (le_restrict_iff _ _).2 h3⟩, rfl⟩)
  exact z.2 hz

/-- **Instance**: `M` is `ℝ × HypPlaneCone θ`, any cone angle `θ > 0`, without one point of its particle. It is a
Hausdorff, second countable particle structure at κ = −1, massive if `θ < 2π`, with a singular line, and **not globally
hyperbolic**, so that `GX.SmoothTimeFunction.bbsprop_ghtime` says nothing on it. Its regular part `M*` has a time function `T`
which is **not the restriction of a continuous function on `M`**: it jumps at a point of the line. So all the hypotheses
are met, and `M` has a smooth time function, which cannot be an extension of `T`. -/
theorem exists_smoothTimeFunctionFor_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (punctured θ)
    T2Space (punctured θ) ∧ SecondCountableTopology (punctured θ) ∧ A.IsParticleStructure ∧ A.sing.Nonempty ∧
      (∀ C : Causal.Causality (punctured θ), ¬ A.IsGloballyHyperbolicFor C) ∧
      (∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T ∧
        ¬ ∃ T' : punctured θ → ℝ, Continuous T' ∧ ∀ x : A.regOpens, T' x = T x) ∧
      ∃ T : punctured θ → ℝ, IsSmoothTimeFunctionFor A T := by
  intro A
  have hA₀ : (selfConeStructure θ).fuchsK.IsParticleStructure := (selfConeStructure θ).fuchsK_isParticleStructure
  have hA : A.IsParticleStructure := hA₀.restrictOpens
  have hC : (((Causal.staticCausality (HypPlaneCone θ)).restrict (punctured θ)).toSubtype).toPrecausality =
      A.precausality :=
    toPrecausality_restrict_toSubtype ((selfConeStructure θ).toPrecausality_staticCausality (isConeMetric_self θ))
  have hO : ((0, apex) : ℝ × HypPlaneCone θ) ∈ punctured θ := fun e => by simpa using congrArg Prod.fst e
  have hT := (isTimeFunctionFor_reg_iff hC).2 (regTime_jumpTime (punctured θ))
  refine ⟨inferInstance, inferInstance, hA, ⟨⟨_, hO⟩, trivial, rfl⟩, fun C hG => ?_, ⟨_, hT, ?_⟩,
    exists_smoothTimeFunctionFor_of_reg hA ⟨_, hT⟩⟩
  · obtain rfl : C = ((Causal.staticCausality (HypPlaneCone θ)).restrict (punctured θ)).toSubtype :=
      causality_eq_of_toPrecausality_eq (hG.choose_spec.1.trans hC.symm)
    exact punctured_not_globallyHyperbolic ((hA.isGloballyHyperbolicFor_iff hC).1 hG)
  · rintro ⟨T', h1, h2⟩
    classical
    set T : ℝ × HypPlaneCone θ → ℝ := fun p => if h : p ∈ punctured θ then T' ⟨p, h⟩ else 0 with hTd
    have hTv : ∀ x : punctured θ, T x = T' x := fun x => dif_pos x.2
    refine jumpTime_no_extension (T := T) ?_ ?_
    · filter_upwards [(punctured θ).isOpen.mem_nhds hO] with p hp hpa
      exact (hTv ⟨p, hp⟩).trans (h2 ⟨⟨p, hp⟩, fun h => hpa h.2⟩)
    · have h3 : ContinuousOn T (punctured θ) := continuousOn_iff_continuous_restrict.2
        (h1.congr fun x => (hTv x).symm)
      exact h3.continuousAt ((punctured θ).isOpen.mem_nhds hO)

/-- For `θ < 2π` the particle of the instance is massive. -/
theorem punctured_isMassiveParticleStructure (θ : ℝ) [Fact (0 < θ)] (hθ : θ < 2 * Real.pi) :
    ((selfConeStructure θ).fuchsK.restrictOpens (punctured θ)).IsMassiveParticleStructure :=
  IsMassiveParticleStructure.restrictOpens ((fuchsK_selfConeStructure_particle θ).2.2.2.2.2 hθ)

/-- **The two sides can be false**: `AdS₃` itself, the quadric, has no singular line, and it has closed causal curves
through all its points. It meets the hypotheses, and neither `M` nor `M*` has a time function. -/
theorem adsQuadric_no_timeFunction :
    let A := GX.AcausalSlice.adsQuadricStructure
    T2Space (kModel (-1) 2) ∧ SecondCountableTopology (kModel (-1) 2) ∧ A.IsParticleStructure ∧
      (¬ ∃ T : kModel (-1) 2 → ℝ, IsTimeFunctionFor A T) ∧
      ¬ ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T := by
  intro A
  obtain ⟨hA, h1, h2, -⟩ := GX.AcausalSlice.adsQuadric_instance
  have hM : ¬ ∃ T : kModel (-1) 2 → ℝ, IsTimeFunctionFor A T := by
    rintro ⟨T, hT⟩
    have hC := A.adsParticleCausality_toPrecausality hA
    have h3 := ((isTimeFunctionFor_iff (by norm_num) hC).1 hT).2
    have h4 := fun p q => (A.adsParticleCausality hA).le_of_lt (GX.AcausalSlice.lt_adsQuadric hC p q)
    have hne : (adsCover (mk 0 0) : kModel (-1) 2) ≠ adsCover (mk Real.pi 0) := fun e => by
      have h5 : adsRad (0 : 𝔼) * Real.cos 0 = adsRad (0 : 𝔼) * Real.cos Real.pi := 
        congrArg Prod.fst (congrArg Subtype.val e)
      rw [Real.cos_zero, Real.cos_pi] at h5
      linarith [adsRad_pos (0 : 𝔼)]
    exact lt_asymm (h3 _ _ (h4 _ _) hne) (h3 _ _ (h4 _ _) hne.symm)
  exact ⟨h1, h2, hA, hM, fun h => hM (((timeFunction_tfae hA).out 1 2).2 h)⟩

end Instance

end GX.TimeAcrossLines
