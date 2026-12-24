import GX.Lorentz.TimeSmoothLines
import GX.Lorentz.MetricTimeSmooth
import GX.Lorentz.MetricArcs
import GX.Lorentz.FuchsianPrinted
import GX.Lorentz.SingularDomination

/-!
# BBS § 6.3: on the regular part `M*` the singular AdS metric `g₀` is a `C^∞` Lorentzian metric; `g₀` is stably causal if and only if its restriction to `M*` is

* **`bbslem:singstable`** — `colI_v1.tex:2422` — `bbslem_singstable_ofRecord`, both sentences, every cone angle, in the readings of
  record DEC-336, DEC-340, DEC-342, DEC-345, DEC-346.

Target `T-bbs-s6-stable`, paper `bbs`. `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only.

> The singular metric `g₀` is stably causal if and only if its restriction to the regular part `M*` is stably causal. Therefore,
> `(M, g₀)` admits a smooth time function if and only if `(M*, g₀)` admits a time function. (l.2424–2426)
> […] a differentiable atlas on the topological manifold `M` for which the AdS metric on the regular part is smooth. (l.2312–2313)

## Main declarations

`A` is a singular κ-structure, κ = −1, on `M`; a chart `Γ` is an isometry of record of an open part of `M` onto one of `ũAdS₃`, of
coordinates `(θ, y)` (`GX.ParticleSplitting.toC`); `dY Γ x` is its differential.
* **`bbslem_singstable_ofRecord`**: the lemma, `g₀` on `M*` being `restrictedMetric`; `bbslem_singstable`: for every exponent `β > 1` at
  the cone angles, with the time functions of the metric. `bbslem_singstable_therefore`: (2)
  from (1). `isCausal_iff_isCausalVec`: the causal vectors of `restrictedMetric` are those of
  the singular `g₀` of `GX.SingularDomination`.
* **`IsAdsSmooth A`**: in the smooth structure of `M` the charts `Γ` are `C^∞` diffeomorphisms. It holds for
  `GX.ParticleAtlas.smoothStructure` (`isAdsSmooth_smoothStructure`), for every structure whose maximal atlas contains the `Γ`
  (`isAdsSmooth_of_atlas`), so for every exponent of the coordinate `ζ` at the lines, and for the open sets (`IsAdsSmooth.restrictOpens`).
* **`adsMetric A hs h0 : LorentzMetric`**, `A` without line: the metric `|dy|² − ⟨y, dy⟩²/(1 + |y|²) − (1 + |y|²) dθ²` (`adsForm`) of `ũAdS₃`
  pulled back by a chart. **`adsMetric_val`**: any chart; `eq_adsMetric`: it is the only one.
  `adsMetric_map`, `adsMetric_indep`: the isometries of record are smooth isometries, and the smooth structure does not matter.
* **`regMetric A hs : LorentzMetric 𝓘(ℝ, ℝ × ℂ) A.regOpens`**: `g₀` on `M*`; `regMetric_val`: read in the charts of `M`.
* The vectors: `isTimelike_iff`, `isCausal_iff`: those of the charts, up to sign. `exists_isFutureField`: a `C^∞` field `V`, future
  time-like in every chart, a time orientation; `future_iff`: the future vectors of `(g₀, V)` are those of the charts.
* **`isCausalityOf`**: the Causality of record of a spacetime without line is that of `(g₀, V)`: `≤_U`, `≪_U` are the chains of `C¹` future
  causal, time-like, arcs in `U`, for every open `U`.
* **`isCausalCurveOver_iff`**, **`isTimeFunctionFor_iff`**: the causal curves of record and those of the metric
  (`LorentzMetric.IsCausalCurveOn`) are the same; the time functions too.
* **`isStablyCausal_iff`**, **`regMetric_isStablyCausal_iff`**: `(M*, g₀)` is stably causal, in the printed sense, if and only if `(M, g₀)` has
  a time function. **`exists_smoothTimeFunction_iff_regMetric`**: the second sentence of the lemma. All cone angles.
* Instances: `regMetric_instance`, for every cone angle, a spacetime with a line, not globally hyperbolic, `(M*, g₀)` stably
  causal; `adsQuadric_isStablyCausal_false`, `AdS₃`, where it is not; `bbslem_singstable_instance`; `printed_exponent_instance`.

## The proof

In `ℝ × ℝ^{1,2}` two charts differ near a point by an element of the structure group (`exists_amb_eq`), which preserves the form; so
the pull-back does not depend on the chart and is smooth. For the relations: `ũAdS₃` is conformal to `−dθ²` plus the metric of the
hemisphere, and in a small box `W` the relation `a ≤_W b` is `d(Y_a, Y_b) ≤ θ_b − θ_a` (`exists_box`). An arc of future causal velocity
satisfies it, the derivative of the distance being at most the speed (`adsSphDist_le_of_velocity`); conversely the curve over the great
circle arc is `C¹` with future causal velocity (`exists_velocity`). A causal curve of the metric is locally chronological for
`g₀ − k g₀(V, ·)²`, whose cones have slope `λ → 1` as `k → 0` (`cone_estimate`). Stable causality is then
`GX.MetricDomination.LorentzMetric.bbsthm_stabletime` on `M*`, and `GX.TimeAcrossLines.timeFunction_tfae` between `M*` and `M`;
on `M` it is `GX.SingularDomination.isStablyCausalFor_iff`.

## Hypothesis checklist

| the paper | here |
|---|---|
| « `g₀` […] its restriction to the regular part `M*` » (l.2424–2425) | ✓ `regMetric`, on `A.regOpens`, DEC-346 (b); ⚠ weakened: no hypothesis on the lines for the metric |
| « smooth », « Lorentzian » | ✓ `LorentzMetric`, DEC-336 (b), for each smooth structure of `IsAdsSmooth` |
| « stably causal » | ✓ for `M*`, `LorentzMetric.IsStablyCausal`, DEC-336; for `M`, `GX.SingularDomination.IsStablyCausalFor`, DEC-345 |
| `M` with massive particles only (l.2276–2277) | ✓ `IsParticleStructure`, any cone angle, DEC-345 (a) |
| the differentiable structure of `M` (l.2404–2407) | ⚠ a choice, DEC-345: an exponent `β` of `ζ` at the lines, `IsDegenerate β A`; `ofRecord` always is; see (a) |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible, as in DEC-338 (a); not used for the metric and its Causality |
| « admits a time function » (l.2426) | ✓ `IsTimeFunctionFor`, DEC-338 (b), or `LorentzMetric.IsTimeFunction`: equivalent; ⚠ « continuous » is added, DEC-340 (a) |
| « smooth time function » on `M` | ✓ `C^∞` on `M`, the lines included, for the same `β` |

## SCOPE (disclosed)

* **(a) The structure at the lines.** (1) is proved for `β > 1` at the cone angles of `M`, which always holds for `ofRecord`. L.2295–2300 construct
  `ζ` for `θ < 2π` only, with the exponent `2π/θ > 1`; with this exponent and `θ > 2π`, so `β < 1`, (1) fails for some `M`
  (`printed_exponent_instance`); for `β = 1` nothing is claimed. The proof of (2) in `bbslem_singstable` does not use the condition; the metric on
  `M*` does not depend on `β`.
* **(a′) The proof.** « Therefore » (l.2425), the second sentence from the first by the theorem of l.2394–2398, is `bbslem_singstable_therefore`.
  The argument of l.2429–2445 for the first is not followed: both sides of (1) are compared with the time functions, not by gluing metrics. Its
  step « `g′` dominates `g″` on `U` » (l.2438) cannot be had for every `g′`: near a line the cones of `g′` may close up as those of `g₀` do,
  and those of a smooth `g″` do not (by hand). It is a gap in the printed proof, not in the lemma.
* **(b)** The field `V` is not unique; the statements are for every continuous (for the curves, `C^∞`) field future in the charts.
* **(c)** κ = −1 and dimension 3, as in § 6.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Set Filter Topology Metric TopologicalSpace Relation
open scoped ContDiff Manifold
open GX.SurgeryKey GX.SlicePush GX.SingularChartStructure GX.AdSCover GX.TimeStep GX.CauchySmoothing GX.SmoothGraph
open GX.ParticleSplitting GX.ParticleAtlas GX.TimeAcrossLines GX.MetricDomination GX.InextensibleCurves
open GX.ExponentAtlas
open scoped GX.MetricDomination.LorentzMetric

namespace GX.RegularMetric

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)
local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

/-! ## 1. The metric of `ũAdS₃` as a bilinear form -/

section Form

/-- **The ambient form** of `ℝ × ℝ^{1,2}`, `−v₀w₀ − v_t w_t + ⟨v_x, w_x⟩`, of which the metric of `AdS₃` is the restriction. -/
def ambForm : KAmb 2 →L[ℝ] KAmb 2 →L[ℝ] ℝ :=
  let πx : KAmb 2 →L[ℝ] 𝔼 := (ContinuousLinearMap.snd ℝ ℝ 𝔼).comp (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))
  let πt : KAmb 2 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ 𝔼).comp (ContinuousLinearMap.snd ℝ ℝ (Causal.Minkowski 2))
  let π₀ : KAmb 2 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Causal.Minkowski 2)
  let b : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := innerSL ℝ
  let c : KAmb 2 →L[ℝ] KAmb 2 →L[ℝ] ℝ := (ContinuousLinearMap.precomp ℝ πx).comp (b.comp πx)
  c - π₀.smulRight π₀ - πt.smulRight πt

theorem ambForm_apply (v w : KAmb 2) : ambForm v w = inner ℝ v.2.2 w.2.2 - v.1 * w.1 - v.2.1 * w.2.1 := by
  simp [ambForm]; rfl

theorem ambForm_eq (v w : KAmb 2) : ambForm v w = -kPolar (-1) v w := by
  rw [ambForm_apply]; simp only [kPolar, Causal.Flat.minkB]; ring

/-- On the diagonal it is the metric of record, `kMetric (−1)`. -/
theorem ambForm_self (v : KAmb 2) : ambForm v v = kMetric (-1) v := by
  rw [ambForm_eq, kPolar_self, kMetric_neg_one_eq]

/-- The structure group preserves the form. -/
theorem ambForm_map {g : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hg : g ∈ kGroup (-1) 2) (v w : KAmb 2) :
    ambForm (g v) (g w) = ambForm v w := by
  rw [ambForm_eq, ambForm_eq]
  exact congrArg _ (kPolar_map (g := (g : KAmb 2 →ₗ[ℝ] KAmb 2)) hg.1 v w)

/-- **The metric of `ũAdS₃`** at a point of gnomonic coordinate `y`, on the vectors `(θ̇, ẏ)`:
`⟨dy, dy⟩ − ⟨y, dy⟩²/(1 + |y|²) − (1 + |y|²) dθ²`. -/
def adsForm (y : 𝔼) (v w : ℝ × 𝔼) : ℝ :=
  inner ℝ v.2 w.2 - inner ℝ y v.2 * inner ℝ y w.2 / adsRad y ^ 2 - adsRad y ^ 2 * (v.1 * w.1)

theorem adsForm_self (y : 𝔼) (v : ℝ × 𝔼) : adsForm y v v = spQ y v.2 - adsRad y ^ 2 * v.1 ^ 2 := by
  rw [adsForm, spQ, real_inner_self_eq_norm_sq]; ring

/-- It is the pull-back of the ambient form by the covering map `ũAdS₃ → AdS₃ ⊂ ℝ × ℝ^{1,2}`. -/
theorem ambForm_coverDeriv (p v w : ℝ × 𝔼) : ambForm (coverDeriv p v) (coverDeriv p w) = adsForm p.2 v w := by
  have hr := (adsRad_pos p.2).ne'
  rw [ambForm_apply, coverDeriv_apply, coverDeriv_apply, adsForm]
  simp only
  field_simp
  linear_combination (-(adsRad p.2 ^ 4 * v.1 * w.1) - inner ℝ p.2 v.2 * inner ℝ p.2 w.2) * Real.sin_sq_add_cos_sq p.1

/-- The causal vectors, and the future ones. -/
theorem adsForm_nonpos_iff {y : 𝔼} {v : ℝ × 𝔼} : adsForm y v v ≤ 0 ↔
    TimeStep.IsFutureCausal y v ∨ TimeStep.IsFutureCausal y (-v) := by
  rw [adsForm_self, isFutureCausal_iff_spQ, isFutureCausal_iff_spQ, Prod.fst_neg, Prod.snd_neg, spQ_neg, neg_sq, sub_nonpos,
    ← or_and_right]
  exact ⟨fun h => ⟨(le_total 0 v.1).imp id neg_nonneg.2, h⟩, fun h => h.2⟩

theorem adsForm_neg_iff {y : 𝔼} {v : ℝ × 𝔼} : adsForm y v v < 0 ↔ IsFutureTimelike y v ∨ IsFutureTimelike y (-v) := by
  have h3 := pow_pos (adsRad_pos y) 2
  rw [adsForm_self, IsFutureTimelike, IsFutureTimelike, Prod.fst_neg, Prod.snd_neg, spQ_neg, neg_sq, sub_neg, ← or_and_right]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h0 : v.1 ≠ 0 := fun h0 => by
    rw [h0] at h; have := (spQ_nonneg y v.2).1; norm_num at h; linarith
  exact (lt_or_gt_of_ne h0).symm.imp id neg_pos.2

/-- The Cauchy-Schwarz inequality for the form `spQ`. -/
theorem sq_le_spQ (y a b : 𝔼) : (inner ℝ a b - inner ℝ y a * inner ℝ y b / adsRad y ^ 2) ^ 2 ≤ spQ y a * spQ y b := by
  have hr := adsRad_pos y
  set P : ℝ := inner ℝ a b - inner ℝ y a * inner ℝ y b / adsRad y ^ 2 with hP
  have key : ∀ s r : ℝ, spQ y (s • a - r • b) = s ^ 2 * spQ y a - 2 * (s * r) * P + r ^ 2 * spQ y b := fun s r => by
    simp only [spQ, hP, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_comm a b]
    simp
    field_simp
    ring
  obtain ⟨h1, h2⟩ := spQ_nonneg y b
  rcases h1.eq_or_lt with h | h
  · have hb := h2 h.symm
    rw [← h, mul_zero, hP, hb]; simp
  · have h3 := (spQ_nonneg y (spQ y b • a - P • b)).1
    rw [key] at h3
    have h4 : 0 ≤ spQ y b * (spQ y a * spQ y b - P ^ 2) := by linarith
    linarith [nonneg_of_mul_nonneg_right h4 h]

/-- Two future vectors, one time-like, the other not `0`, have a negative product. -/
theorem adsForm_neg {y : 𝔼} {u v : ℝ × 𝔼} (hu : IsFutureTimelike y u) (hv : TimeStep.IsFutureCausal y v) (h0 : v ≠ 0) :
    adsForm y u v < 0 := by
  have hr := adsRad_pos y
  have h2 := isFutureCausal_iff_spQ.1 hv
  have hv1 : 0 < v.1 := h2.1.lt_of_ne fun h => h0 (Prod.ext h.symm ((spQ_nonneg y v.2).2 (le_antisymm (by
    have := h2.2; rw [← h] at this; simpa using this) (spQ_nonneg y v.2).1)))
  set P : ℝ := inner ℝ u.2 v.2 - inner ℝ y u.2 * inner ℝ y v.2 / adsRad y ^ 2 with hP
  have h3 : P ^ 2 < ((adsRad y * u.1) * (adsRad y * v.1)) ^ 2 := by
    refine (sq_le_spQ y u.2 v.2).trans_lt ?_
    have h4 := pow_pos hr 2
    calc spQ y u.2 * spQ y v.2 ≤ spQ y u.2 * (adsRad y ^ 2 * v.1 ^ 2) := mul_le_mul_of_nonneg_left h2.2 (spQ_nonneg y u.2).1
      _ < (adsRad y ^ 2 * u.1 ^ 2) * (adsRad y ^ 2 * v.1 ^ 2) := mul_lt_mul_of_pos_right hu.2 (mul_pos h4 (pow_pos hv1 2))
      _ = _ := by ring
  have h5 := lt_of_pow_lt_pow_left₀ 2 (mul_pos (mul_pos hr hu.1) (mul_pos hr hv1)).le h3
  show P - adsRad y ^ 2 * (u.1 * v.1) < 0
  linarith

end Form

/-! ## 2. The metric `g₀` where there is no line -/

section Metric

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {x : M}
  {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)}

/-- The chart `Γ` followed by the covering `ũAdS₃ → AdS₃ ⊂ ℝ × ℝ^{1,2}`. -/
def amb (Γ : OpenPartialHomeomorph M (AdSCover 2)) (x : M) : KAmb 2 := coverMap (toC Γ x)

/-- **Two charts differ, near a point and in `AdS₃`, by an element of the structure group.** -/
theorem exists_amb_eq (hΓ : A.IsIso adsCoverStructure Γ) (hΓ' : A.IsIso adsCoverStructure Γ') (hx : x ∈ Γ.source)
    (hx' : x ∈ Γ'.source) : ∃ g ∈ kGroup (-1) 2, ∀ᶠ y in 𝓝 x, amb Γ' y = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (amb Γ y) := by
  set σ := Γ.symm.trans Γ' with hσ
  have hσi : adsCoverStructure.IsIso adsCoverStructure σ := hΓ.symm.trans hΓ'
  have hσx : σ (Γ x) = Γ' x := by simp [hσ, Γ.left_inv hx]
  have hσs : Γ x ∈ σ.source := by
    rw [hσ, OpenPartialHomeomorph.trans_source]
    exact ⟨Γ.map_source hx, by simpa [Γ.left_inv hx] using hx'⟩
  obtain ⟨h', hh', hxh', hc'⟩ := exists_coverChart (Γ x)
  obtain ⟨h, hh, hxh, hc⟩ := exists_coverChart (Γ' x)
  obtain ⟨g, hg⟩ := hσi.2 _ hσs (by simp) h' hh' hxh' h hh (by rw [hσx]; exact hxh)
  refine ⟨g, g.2, ?_⟩
  filter_upwards [(Γ.continuousAt hx).eventually hg, Γ.open_source.mem_nhds hx] with y h1 h2
  have h3 : σ (Γ y) = Γ' y := by simp [hσ, Γ.left_inv h2]
  show adsCoverMap (Γ' y) = _
  rw [← h3, ← hc, h1]
  show (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (h' (Γ y) : KAmb 2) = _
  rw [hc']; rfl

variable [ChartedSpace (ℝ × ℂ) M]

/-- The differential at `x` of the coordinates `(θ, y)` of a chart `Γ` to `ũAdS₃`. -/
def dY (Γ : OpenPartialHomeomorph M (AdSCover 2)) (x : M) : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼 :=
  mfderiv 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) x

/-- **The smooth structure of `M` is that of the charts to `ũAdS₃`**: every isometry of record of an open set of `M` onto an open
set of `ũAdS₃` is, in the coordinates `(θ, y)`, a `C^∞` diffeomorphism. If `A` has no line this fixes the smooth structure
(`contMDiffAt_of_isIso`); nothing is asked at the lines. -/
def IsAdsSmooth (A : SingularKStructure (-1) M) : Prop :=
  ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
    (∀ x ∈ Γ.source, ContMDiffAt 𝓜 𝓘(ℝ, ℝ × 𝔼) ∞ (toC Γ) x) ∧
      ∀ p : ℝ × 𝔼, (mk p.1 p.2 : AdSCover 2) ∈ Γ.target → ContMDiffAt 𝓘(ℝ, ℝ × 𝔼) 𝓜 ∞ (fromC Γ) p

theorem mdiff_toC (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) :
    HasMFDerivAt 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) x (dY Γ x) :=
  (((hs Γ hΓ).1 x hx).mdifferentiableAt (by simp)).hasMFDerivAt

theorem mdiff_fromC (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) :
    HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼) 𝓜 (fromC Γ) (toC Γ x) (mfderiv 𝓘(ℝ, ℝ × 𝔼) 𝓜 (fromC Γ) (toC Γ x)) :=
  (((hs Γ hΓ).2 _ (mem_target_toC hx)).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The differential of a chart is bijective. -/
theorem exists_dY_equiv (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) :
    ∃ e : TangentSpace 𝓜 x ≃L[ℝ] ℝ × 𝔼, ∀ v, e v = dY Γ x v := by
  have h1 : HasMFDerivAt 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) (fromC Γ (toC Γ x)) (dY Γ x) := by
    rw [fromC_toC hx]; exact mdiff_toC hs hΓ hx
  have h2 := mdiff_fromC hs hΓ hx
  have h3 := h1.comp (toC Γ x) h2
  have h4 := h2.comp x (mdiff_toC hs hΓ hx)
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, ℝ × 𝔼) (toC Γ ∘ fromC Γ) (toC Γ x) (ContinuousLinearMap.id ℝ (ℝ × 𝔼)) := by
    refine (hasMFDerivAt_id (toC Γ x)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_target_coords Γ).mem_nhds (mem_target_toC hx)] with p hp using toC_fromC hp
  have h6 : HasMFDerivAt 𝓜 𝓜 (fromC Γ ∘ toC Γ) x (ContinuousLinearMap.id ℝ (TangentSpace 𝓜 x)) := by
    refine (hasMFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [Γ.open_source.mem_nhds hx] with y hy using fromC_toC hy
  have e5 := hasMFDerivAt_unique h3 h5
  have e6 := hasMFDerivAt_unique h4 h6
  exact ⟨ContinuousLinearEquiv.equivOfInverse (dY Γ x)
    (show ℝ × 𝔼 →L[ℝ] TangentSpace 𝓜 x from mfderiv 𝓘(ℝ, ℝ × 𝔼) 𝓜 (fromC Γ) (toC Γ x))
    (fun v => congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x => Λ v) e6)
    (fun v => congrArg (fun Λ : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼 => Λ v) e5), fun v => rfl⟩

theorem dY_ne_zero (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} :
    dY Γ x v ≠ 0 ↔ v ≠ 0 := by
  obtain ⟨e, he⟩ := exists_dY_equiv hs hΓ hx
  rw [← he]; exact e.map_eq_zero_iff.not

theorem contMDiffAt_amb (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) :
    ContMDiffAt 𝓜 𝓘(ℝ, KAmb 2) ∞ (amb Γ) x :=
  contDiff_coverMap.contMDiff.contMDiffAt.comp x ((hs Γ hΓ).1 x hx)

theorem mfderiv_amb (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) (v : TangentSpace 𝓜 x) :
    (mfderiv 𝓜 𝓘(ℝ, KAmb 2) (amb Γ) x v : KAmb 2) = coverDeriv (toC Γ x) (dY Γ x v) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × 𝔼) 𝓘(ℝ, KAmb 2) coverMap (toC Γ x) (coverDeriv (toC Γ x)) :=
    (contDiff_coverMap.differentiable infty_ne _).hasFDerivAt.hasMFDerivAt
  exact congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] KAmb 2 => Λ v)
    (h1.comp x (((hs Γ hΓ).1 x hx).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv

theorem pullback_amb (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) (v w : TangentSpace 𝓜 x) :
    pullbackForm (I := 𝓜) ambForm (amb Γ) x v w = adsForm (Γ x).space (dY Γ x v) (dY Γ x w) := by
  rw [pullbackForm_apply, mfderiv_amb hs hΓ hx, mfderiv_amb hs hΓ hx, ambForm_coverDeriv]; rfl

/-- **The form does not depend on the chart.** -/
theorem pullback_amb_eq (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hΓ' : A.IsIso adsCoverStructure Γ')
    (hx : x ∈ Γ.source) (hx' : x ∈ Γ'.source) :
    pullbackForm (I := 𝓜) ambForm (amb Γ') x = pullbackForm (I := 𝓜) ambForm (amb Γ) x := by
  obtain ⟨g, hg, h⟩ := exists_amb_eq hΓ hΓ' hx hx'
  set L : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hL
  have h1 : HasMFDerivAt 𝓘(ℝ, KAmb 2) 𝓘(ℝ, KAmb 2) L (amb Γ x) L := L.hasFDerivAt.hasMFDerivAt
  have h2 := h1.comp x ((contMDiffAt_amb hs hΓ hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : (mfderiv 𝓜 𝓘(ℝ, KAmb 2) (amb Γ') x : TangentSpace 𝓜 x →L[ℝ] KAmb 2) =
      L.comp (mfderiv 𝓜 𝓘(ℝ, KAmb 2) (amb Γ) x : TangentSpace 𝓜 x →L[ℝ] KAmb 2) := by
    have h' : amb Γ' =ᶠ[𝓝 x] L ∘ amb Γ := h
    exact h'.mfderiv_eq.trans h2.mfderiv
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h4 : ∀ u, (mfderiv 𝓜 𝓘(ℝ, KAmb 2) (amb Γ') x u : KAmb 2) = g (mfderiv 𝓜 𝓘(ℝ, KAmb 2) (amb Γ) x u : KAmb 2) :=
    fun u => congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] KAmb 2 => Λ u) h3
  rw [pullbackForm_apply, pullbackForm_apply, h4, h4]
  exact ambForm_map hg _ _

variable [IsManifold 𝓜 ∞ M]

/-- `GX.MetricDomination.contMDiff_pullback` at one point; the proof is the same. -/
theorem contMDiffAt_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ) {φ : M → F} {x₀ : M}
    (hφ : ContMDiffAt 𝓜 𝓘(ℝ, F) ∞ φ x₀) :
    ContMDiffAt 𝓜 ((𝓜).prod 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' ((ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ)
        (E := fun x : M ↦ TangentSpace 𝓜 x →L[ℝ] TangentSpace 𝓜 x →L[ℝ] ℝ) x (pullbackForm (I := 𝓜) B φ x)) x₀ := by
  rw [contMDiffAt_section]
  have h1 := hφ.mfderiv_const (m := ∞) (by simp)
  set D := inTangentCoordinates 𝓜 𝓘(ℝ, F) id φ (mfderiv 𝓜 𝓘(ℝ, F) φ) x₀ with hD
  have h2 : ContMDiffAt 𝓜 𝓘(ℝ, (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) →L[ℝ] ℝ) ∞
      (fun x ↦ ((ContinuousLinearMap.compL ℝ (ℝ × ℂ) F ℝ).flip (D x)).comp (B.comp (D x))) x₀ :=
    (ContMDiffAt.clm_comp (contMDiffAt_const (c := (ContinuousLinearMap.compL ℝ (ℝ × ℂ) F ℝ).flip)
      |>.clm_apply h1) (contMDiffAt_const.clm_comp h1))
  have hU : ∀ᶠ x in nhds x₀, x ∈ (chartAt (ℝ × ℂ) x₀).source :=
    (chartAt (ℝ × ℂ) x₀).open_source.mem_nhds (mem_chart_source (ℝ × ℂ) x₀)
  refine h2.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  refine (inCoordinates_apply_eq₂ (F₁ := ℝ × ℂ) (E₁ := fun x : M ↦ TangentSpace 𝓜 x) (F₂ := ℝ × ℂ)
    (E₂ := fun x : M ↦ TangentSpace 𝓜 x) (F₃ := ℝ) (E₃ := fun _ : M ↦ ℝ)
    (by simpa using hx) (by simpa using hx) (by simp)).trans ?_
  simp [hD, ContinuousLinearMap.inCoordinates, inTangentCoordinates, pullbackForm_apply]
  rfl

omit [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
theorem exists_chart_ads (h0 : A.sing = ∅) (x : M) :
    ∃ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ ∧ x ∈ Γ.source := by
  obtain ⟨Γ, h1, -, h2⟩ := exists_isIso_adsCover (A := A) (x := x) (by rw [h0]; exact notMem_empty x)
  exact ⟨Γ, h2, h1⟩

/-- **The metric `g₀` of a spacetime without line**, a `C^∞` Lorentzian metric: at `x`, the metric of `ũAdS₃` pulled back by a
chart at `x`; any one gives the same form (`adsMetric_val`). -/
def adsMetric (A : SingularKStructure (-1) M) (hs : IsAdsSmooth A) (h0 : A.sing = ∅) : LorentzMetric 𝓜 M where
  val x := pullbackForm (I := 𝓜) ambForm (amb (exists_chart_ads h0 x).choose) x
  symm x v w := by
    rw [pullbackForm_apply, pullbackForm_apply, ambForm_apply, ambForm_apply, real_inner_comm]; ring
  signature x := by
    obtain ⟨hΓ, hx⟩ := (exists_chart_ads h0 x).choose_spec
    set Γ := (exists_chart_ads h0 x).choose
    obtain ⟨e, he⟩ := exists_dY_equiv hs hΓ hx
    have hr := pow_pos (adsRad_pos (Γ x).space) 2
    have h1 : dY Γ x (e.symm (1, 0)) = (1, 0) := by rw [← he, e.apply_symm_apply]
    refine ⟨e.symm (1, 0), ?_, fun v hv hv0 => ?_⟩
    · rw [pullback_amb hs hΓ hx, h1]; simpa [adsForm] using hr
    · rw [pullback_amb hs hΓ hx, h1] at hv
      rw [pullback_amb hs hΓ hx, adsForm_self]
      have h2 : (dY Γ x v).1 = 0 := by simpa [adsForm, hr.ne'] using hv
      have h3 : (dY Γ x v).2 ≠ 0 := fun h => (dY_ne_zero hs hΓ hx).2 hv0 (Prod.ext h2 h)
      have h4 := (spQ_nonneg (Γ x).space (dY Γ x v).2).1.lt_of_ne fun h => h3 ((spQ_nonneg _ _).2 h.symm)
      rw [h2]; simpa using h4
  smooth x₀ := by
    obtain ⟨hΓ, hx⟩ := (exists_chart_ads h0 x₀).choose_spec
    set Γ := (exists_chart_ads h0 x₀).choose
    refine (contMDiffAt_pullback ambForm (contMDiffAt_amb hs hΓ hx)).congr_of_eventuallyEq ?_
    filter_upwards [Γ.open_source.mem_nhds hx] with x hx'
    obtain ⟨hΓ', hx''⟩ := (exists_chart_ads h0 x).choose_spec
    exact congrArg (TotalSpace.mk' _ x) (pullback_amb_eq hs hΓ hΓ' hx' hx'')

variable {hs : IsAdsSmooth A} {h0 : A.sing = ∅}

/-- **In every chart `g₀` is the metric of `ũAdS₃`.** -/
theorem adsMetric_val (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) (v w : TangentSpace 𝓜 x) :
    (adsMetric A hs h0).val x v w = adsForm (Γ x).space (dY Γ x v) (dY Γ x w) := by
  obtain ⟨hΓ', hx'⟩ := (exists_chart_ads h0 x).choose_spec
  rw [← pullback_amb hs hΓ hx, ← pullback_amb_eq hs hΓ hΓ' hx hx']; rfl

/-- The time-like and the causal vectors of `g₀` are those of the charts. -/
theorem isTimelike_iff (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} :
    (adsMetric A hs h0).IsTimelike v ↔ IsFutureTimelike (Γ x).space (dY Γ x v) ∨ IsFutureTimelike (Γ x).space (dY Γ x (-v)) := by
  rw [LorentzMetric.IsTimelike, adsMetric_val hΓ hx, adsForm_neg_iff, map_neg]

theorem isCausal_iff (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} :
    (adsMetric A hs h0).IsCausal v ↔ v ≠ 0 ∧
      (TimeStep.IsFutureCausal (Γ x).space (dY Γ x v) ∨ TimeStep.IsFutureCausal (Γ x).space (dY Γ x (-v))) := by
  rw [LorentzMetric.IsCausal, adsMetric_val hΓ hx, adsForm_nonpos_iff, map_neg]

/-- **`g₀` is determined by its values on the diagonal in the charts.** -/
theorem eq_adsMetric {G : LorentzMetric 𝓜 M}
    (h : ∀ x : M, ∃ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ ∧ x ∈ Γ.source ∧
      ∀ v : TangentSpace 𝓜 x, G.val x v v = spQ (Γ x).space (dY Γ x v).2 - adsRad (Γ x).space ^ 2 * (dY Γ x v).1 ^ 2) :
    G.val = (adsMetric A hs h0).val := by
  funext x
  obtain ⟨Γ, hΓ, hx, h⟩ := h x
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have e : ∀ u, G.val x u u = (adsMetric A hs h0).val x u u := fun u => by rw [h, adsMetric_val hΓ hx, adsForm_self]
  have h1 := e (v + w)
  simp only [map_add, _root_.add_apply] at h1
  linarith [e v, e w, G.symm x v w, (adsMetric A hs h0).symm x v w]

end Metric

/-! ## 3. Isometries; the smooth structures of `M*` -/

section Isometry

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace (ℝ × ℂ) M] [ChartedSpace (ℝ × ℂ) N]
  {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}

/-- **The isometries of record are `C^∞`** where there is no line, for all the smooth structures of `IsAdsSmooth`. With `N = M`,
`B = A` and `φ` the identity: two such smooth structures on `M` are the same. -/
theorem contMDiffAt_of_isIso (hs : IsAdsSmooth A) (ht : IsAdsSmooth B) {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) {x : M}
    (hx : x ∈ φ.source) (hxs : x ∉ A.sing) : ContMDiffAt 𝓜 𝓜 ∞ φ x := by
  obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover (A := B) (x := φ x) fun h => hxs ((hφ.1 x hx).1 h)
  have h0 : x ∈ (φ.trans Γ).source := by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxΓ⟩
  have h1 : ContMDiffAt 𝓜 𝓜 ∞ (fromC Γ ∘ toC (φ.trans Γ)) x :=
    ((ht Γ hΓ).2 _ (mem_target_toC hxΓ)).comp x ((hs _ (hφ.trans hΓ)).1 x h0)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(φ.trans Γ).open_source.mem_nhds h0] with y hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  exact (fromC_toC (Γ := Γ) hy.2).symm

variable [IsManifold 𝓜 ∞ M] [IsManifold 𝓜 ∞ N]

/-- **The isometries of record are isometries of the metrics.** -/
theorem adsMetric_map {hs : IsAdsSmooth A} {ht : IsAdsSmooth B} {h0 : A.sing = ∅} {h0' : B.sing = ∅}
    {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) {x : M} (hx : x ∈ φ.source) (v w : TangentSpace 𝓜 x) :
    (adsMetric B ht h0').val (φ x) (mfderiv 𝓜 𝓜 φ x v) (mfderiv 𝓜 𝓜 φ x w) = (adsMetric A hs h0).val x v w := by
  obtain ⟨Γ, hΓ, hxΓ⟩ := exists_chart_ads h0' (φ x)
  have hx' : x ∈ (φ.trans Γ).source := by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxΓ⟩
  have h1 := (mdiff_toC ht hΓ hxΓ).comp x
    ((contMDiffAt_of_isIso hs ht hφ hx (by rw [h0]; exact notMem_empty x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : ∀ u, dY (φ.trans Γ) x u = dY Γ (φ x) (mfderiv 𝓜 𝓜 φ x u) := fun u =>
    congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼 => Λ u) h1.mfderiv
  rw [adsMetric_val hΓ hxΓ, adsMetric_val (hφ.trans hΓ) hx', h2, h2]; rfl

/-- **The metric does not depend on the smooth structure**, among those of `IsAdsSmooth`: a global isometry `e` of record is a
`C^∞` diffeomorphism, and an isometry of the metrics. For two smooth structures on the same `M`, apply it to the identity, from `M`
to a copy `N` of `M` with the second one. -/
theorem adsMetric_indep (hs : IsAdsSmooth A) (ht : IsAdsSmooth B) (h0 : A.sing = ∅) (h0' : B.sing = ∅) (e : M ≃ₜ N)
    (he : A.IsIso B e.toOpenPartialHomeomorph) : ContMDiff 𝓜 𝓜 ∞ e ∧ ContMDiff 𝓜 𝓜 ∞ e.symm ∧
      ∀ (x : M) (v w : TangentSpace 𝓜 x), (adsMetric B ht h0').val (e x) (mfderiv 𝓜 𝓜 e x v) (mfderiv 𝓜 𝓜 e x w) =
        (adsMetric A hs h0).val x v w :=
  ⟨fun x => contMDiffAt_of_isIso hs ht he (x := x) trivial (by rw [h0]; exact notMem_empty x),
    fun x => contMDiffAt_of_isIso ht hs he.symm (x := x) trivial (by rw [h0']; exact notMem_empty x),
    fun x v w => adsMetric_map he (x := x) trivial v w⟩

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
/-- **Restriction to an open set** `U`, with the restricted smooth structure. -/
theorem IsAdsSmooth.restrictOpens (hs : IsAdsSmooth A) (U : Opens M) : IsAdsSmooth (A.restrictOpens U) := by
  intro Γ hΓ
  rcases isEmpty_or_nonempty U with hU | hU
  · exact ⟨fun x => isEmptyElim x, fun p _ => isEmptyElim (fromC Γ p)⟩
  set ψ := U.openPartialHomeomorphSubtypeCoe hU with hψ
  have hψA : (A.restrictOpens U).IsIso A ψ := A.isIso_restrictOpens_incl U hU
  have hcoe : ∀ x : U, ψ x = (x : M) := fun x => congrFun (U.openPartialHomeomorphSubtypeCoe_coe hU) x
  have hsrc : ∀ x : U, x ∈ ψ.source := fun x => by rw [hψ, U.openPartialHomeomorphSubtypeCoe_source]; trivial
  have hsy : ∀ x : U, ψ.symm (x : M) = x := fun x => by
    have := ψ.left_inv (hsrc x)
    rwa [hcoe] at this
  have htg : ∀ x : U, (x : M) ∈ ψ.target := fun x => by
    have := ψ.map_source (hsrc x)
    rwa [hcoe] at this
  obtain ⟨h1, h2⟩ := hs _ (hψA.symm.trans hΓ)
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have hx' : (x : M) ∈ (ψ.symm.trans Γ).source := by
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨htg x, by show ψ.symm (x : M) ∈ Γ.source; rwa [hsy]⟩
    have h3 := contMDiffAt_subtype_iff.2 (h1 x hx')
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    show coords (Γ y) = coords (Γ (ψ.symm (y : M)))
    rw [hsy]
  · have hp' : (mk p.1 p.2 : AdSCover 2) ∈ (ψ.symm.trans Γ).target := by
      rw [OpenPartialHomeomorph.trans_target]
      exact ⟨hp, hsrc (Γ.symm (mk p.1 p.2))⟩
    refine (ContMDiffAt.subtypeVal_comp_iff U (fromC Γ) p).1 ((h2 p hp').congr_of_eventuallyEq (Eventually.of_forall fun q => ?_))
    exact (hcoe (Γ.symm (mk q.1 q.2))).symm

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
/-- **The smooth structure of `GX.ParticleAtlas`** has the charts to `ũAdS₃` as charts; so has every one whose atlas contains them. -/
theorem isAdsSmooth_of_atlas (h : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
    Γ.trans adsHomeo.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓜 ∞ M) : IsAdsSmooth A := by
  intro Γ hΓ
  refine ⟨fun x hx => ?_, fun p hp => ?_⟩
  · have hx' : x ∈ (Γ.trans adsHomeo.toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, trivial⟩
    exact ((planeC.symm.contDiff.contMDiff.contMDiffAt).comp x (contMDiffAt_of_mem_maximalAtlas (h Γ hΓ) hx')).congr_of_eventuallyEq
      (Eventually.of_forall fun y => (planeC.symm_apply_apply (toC Γ y)).symm)
  · have h1 : planeC p ∈ (Γ.trans adsHomeo.toOpenPartialHomeomorph).target := by
      rw [OpenPartialHomeomorph.trans_target]
      refine ⟨trivial, ?_⟩
      show (mk (planeC.symm (planeC p)).1 (planeC.symm (planeC p)).2 : AdSCover 2) ∈ Γ.target
      rwa [planeC.symm_apply_apply]
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (h Γ hΓ) h1).comp p planeC.contDiff.contMDiff.contMDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun q => ?_)
    show Γ.symm (mk q.1 q.2) = Γ.symm (mk (planeC.symm (planeC q)).1 (planeC.symm (planeC q)).2)
    rw [planeC.symm_apply_apply]

end Isometry

/-- The smooth structure of `GX.ParticleAtlas` is one of `IsAdsSmooth`, any cone angles. -/
theorem isAdsSmooth_smoothStructure {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) :
    letI := smoothStructure hA
    IsAdsSmooth A := by
  letI := smoothStructure hA
  haveI := isManifold hA
  exact isAdsSmooth_of_atlas fun Γ hΓ => IsManifold.subset_maximalAtlas (trans_adsHomeo_mem hΓ)

/-! ## 4. The time orientation -/

section Orient

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] {A : SingularKStructure (-1) M} {x : M}
  {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)}

theorem dY_change (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hΓ' : A.IsIso adsCoverStructure Γ') (hx : x ∈ Γ.source)
    (hx' : x ∈ Γ'.source) (v : TangentSpace 𝓜 x) :
    dY Γ' x v = fderiv ℝ (ParticleSplitting.trans Γ Γ') (toC Γ x) (dY Γ x v) := by
  have h1 := ((trans_spec hΓ hΓ' hx hx').1.differentiableAt infty_ne).hasFDerivAt.hasMFDerivAt.comp x (mdiff_toC hs hΓ hx)
  have h2 : toC Γ' =ᶠ[𝓝 x] ParticleSplitting.trans Γ Γ' ∘ toC Γ := by
    filter_upwards [Γ.open_source.mem_nhds hx] with y hy using (trans_toC hy).symm
  exact congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼 => Λ v) (h2.mfderiv_eq.trans h1.mfderiv)

/-- **The future causal vectors do not depend on the chart**, nor the future time-like ones. -/
theorem isFutureCausal_dY (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hΓ' : A.IsIso adsCoverStructure Γ')
    (hx : x ∈ Γ.source) (hx' : x ∈ Γ'.source) {v : TangentSpace 𝓜 x} :
    (TimeStep.IsFutureCausal (Γ x).space (dY Γ x v) ↔ TimeStep.IsFutureCausal (Γ' x).space (dY Γ' x v)) ∧
      (IsFutureTimelike (Γ x).space (dY Γ x v) ↔ IsFutureTimelike (Γ' x).space (dY Γ' x v)) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [dY_change hs hΓ hΓ' hx hx']; exact (trans_spec hΓ hΓ' hx hx').2 _ h
  · rw [dY_change hs hΓ' hΓ hx' hx]; exact (trans_spec hΓ' hΓ hx' hx).2 _ h
  · rw [dY_change hs hΓ hΓ' hx hx']; exact trans_timelike hΓ hΓ' hx hx' h
  · rw [dY_change hs hΓ' hΓ hx' hx]; exact trans_timelike hΓ' hΓ hx' hx h

/-- **A future field**: a vector field, future time-like in every chart. -/
def IsFutureField (A : SingularKStructure (-1) M) (V : ∀ x : M, TangentSpace 𝓜 x) : Prop :=
  ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → ∀ x ∈ Γ.source,
    IsFutureTimelike (Γ x).space (dY Γ x (V x))

variable [IsManifold 𝓜 ∞ M]

/-- **The time orientation of a spacetime without line**: a `C^∞` field, future time-like in every chart. -/
theorem exists_isFutureField [T2Space M] [SigmaCompactSpace M] (hs : IsAdsSmooth A) (h0 : A.sing = ∅) :
    ∃ V : ∀ x : M, TangentSpace 𝓜 x, ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) ∧
      IsFutureField A V := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := 𝓜) (n := ⊤) (F_fiber := ℝ × ℂ)
    (fun x : M => TangentSpace 𝓜 x) (fun x => {v | ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
      x ∈ Γ.source → IsFutureTimelike (Γ x).space (dY Γ x v)}) (fun x v hv w hw a b ha hb hab Γ hΓ hx => by
      rcases ha.eq_or_lt with rfl | ha
      · rw [zero_add] at hab; subst hab; simpa using hw Γ hΓ hx
      rcases hb.eq_or_lt with rfl | hb
      · rw [add_zero] at hab; subst hab; simpa using hv Γ hΓ hx
      rw [map_add, map_smul, map_smul]
      exact ((hv Γ hΓ hx).smul ha).add ((hw Γ hΓ hx).smul hb)) fun x₀ => by
    obtain ⟨Γ, hΓ, hx₀⟩ := exists_chart_ads h0 x₀
    refine ⟨Γ.source, Γ.open_source.mem_nhds hx₀,
      VectorField.mpullback 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) (fun _ => ((1 : ℝ), (0 : 𝔼))), fun x hx => ?_, fun x hx Γ' hΓ' hx' => ?_⟩
    · obtain ⟨e, he⟩ := exists_dY_equiv hs hΓ hx
      refine (ContMDiffAt.mpullback_vectorField_preimage (n := ∞) ?_ ((hs Γ hΓ).1 x hx)
        ⟨e, ContinuousLinearMap.ext fun v => he v⟩ (by simp)).contMDiffWithinAt
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨contMDiffAt_id, contMDiffAt_const (c := ((1 : ℝ), (0 : 𝔼))) |>.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)⟩
      show (trivializationAt (ℝ × 𝔼) (TangentSpace 𝓘(ℝ, ℝ × 𝔼)) (toC Γ x) ⟨z, ((1 : ℝ), (0 : 𝔼))⟩).2 = _
      rw [trivializationAt_model_space_apply]
    · refine (isFutureCausal_dY hs hΓ hΓ' hx hx').2.1 ?_
      obtain ⟨e, he⟩ := exists_dY_equiv hs hΓ hx
      have h1 : dY Γ x (VectorField.mpullback 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) (fun _ => ((1 : ℝ), (0 : 𝔼))) x) = (1, 0) := by
        have h2 : (e : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼) = dY Γ x := ContinuousLinearMap.ext he
        have h3 : (dY Γ x).inverse = (e.symm : ℝ × 𝔼 →L[ℝ] TangentSpace 𝓜 x) := by
          rw [← h2, ContinuousLinearMap.inverse_equiv]
        show dY Γ x ((dY Γ x).inverse ((1 : ℝ), (0 : 𝔼))) = _
        rw [h3, ← he]; exact e.apply_symm_apply _
      rw [h1]; exact isFutureTimelike_vertical _
  exact ⟨σ, σ.contMDiff, fun Γ hΓ x hx => hσ x Γ hΓ hx⟩

variable {hs : IsAdsSmooth A} {h0 : A.sing = ∅} {V : ∀ x : M, TangentSpace 𝓜 x}

theorem IsFutureField.isTimeOrientation (hV : IsFutureField A V) (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) :
    (adsMetric A hs h0).IsTimeOrientation V :=
  ⟨hVc, fun x => by
    obtain ⟨Γ, hΓ, hx⟩ := exists_chart_ads h0 x
    exact (isTimelike_iff hΓ hx).2 (.inl (hV Γ hΓ x hx))⟩

/-- **The future causal and future time-like vectors of `(g₀, V)` are those of the charts.** -/
theorem future_iff (hV : IsFutureField A V) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source) {v : TangentSpace 𝓜 x} :
    ((adsMetric A hs h0).IsCausal v ∧ (adsMetric A hs h0).val x (V x) v < 0 ↔
        v ≠ 0 ∧ TimeStep.IsFutureCausal (Γ x).space (dY Γ x v)) ∧
      ((adsMetric A hs h0).IsTimelike v ∧ (adsMetric A hs h0).val x (V x) v < 0 ↔ IsFutureTimelike (Γ x).space (dY Γ x v)) := by
  have hVx := hV Γ hΓ x hx
  have hneg : ∀ w : TangentSpace 𝓜 x, w ≠ 0 → TimeStep.IsFutureCausal (Γ x).space (dY Γ x w) →
      (adsMetric A hs h0).val x (V x) w < 0 := fun w hw h => by
    rw [adsMetric_val hΓ hx]; exact adsForm_neg hVx h ((dY_ne_zero hs hΓ hx).2 hw)
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨h1.1, ?_⟩, fun ⟨h1, h2⟩ => ⟨(isCausal_iff hΓ hx).2 ⟨h1, .inl h2⟩, hneg v h1 h2⟩⟩,
    fun ⟨h1, h2⟩ => ?_, fun h1 => ⟨(isTimelike_iff hΓ hx).2 (.inl h1), hneg v ((dY_ne_zero hs hΓ hx).1 h1.ne_zero) h1.causal⟩⟩
  · refine ((isCausal_iff hΓ hx).1 h1).2.resolve_right fun h3 => ?_
    have := hneg (-v) (neg_ne_zero.2 h1.1) h3
    rw [map_neg] at this; linarith
  · refine ((isTimelike_iff hΓ hx).1 h1).resolve_right fun h3 => ?_
    have := hneg (-v) (neg_ne_zero.2 h1.ne_zero) h3.causal
    rw [map_neg] at this; linarith

end Orient

/-! ## 5. The `C¹` causal arcs of `ũAdS₃` and its causal relation -/

section Arcs

/-- The point of `ũAdS₃` of coordinates `p = (θ, y)`. -/
def pt (p : ℝ × 𝔼) : AdSCover 2 := mk p.1 p.2

theorem coords_pt (p : ℝ × 𝔼) : coords (pt p) = p := rfl

theorem pt_coords (w : AdSCover 2) : pt (coords w) = w := rfl

/-- The tangent of the spherical distance of the hemisphere. -/
theorem adsSphDist_eq_arctan {z w : AdSCover 2} (h : 0 < 1 + inner ℝ z.space w.space) : adsSphDist z w =
    Real.arctan (adsRad z.space * √(spQ z.space (w.space - z.space)) / (1 + inner ℝ z.space w.space)) := by
  have hr := adsRad_pos z.space
  have hr' := adsRad_pos w.space
  have hq := (spQ_nonneg z.space (w.space - z.space)).1
  set t := adsRad z.space * √(spQ z.space (w.space - z.space)) / (1 + inner ℝ z.space w.space) with ht
  have ht0 : 0 ≤ t := by positivity
  refine Real.injOn_cos ⟨adsSphDist_nonneg z w, adsSphDist_le_pi z w⟩
    ⟨Real.arctan_nonneg.2 ht0, by linarith [Real.arctan_lt_pi_div_two t, Real.pi_pos]⟩ ?_
  have h1 : 1 + t ^ 2 = (adsRad z.space * adsRad w.space / (1 + inner ℝ z.space w.space)) ^ 2 := by
    have e1 := adsRad_sq z.space
    have e2 := adsRad_sq w.space
    rw [ht, div_pow, mul_pow, Real.sq_sqrt hq, div_pow, mul_pow, spQ, mul_sub, mul_div_cancel₀ _ (pow_pos hr 2).ne',
      ← real_inner_self_eq_norm_sq]
    have e3 := h.ne'
    simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm z.space w.space]
    rw [e1, e2]
    rw [real_inner_comm] at e3
    field_simp
    ring
  rw [cos_adsSphDist, Real.cos_arctan, h1, Real.sqrt_sq (by positivity)]
  field_simp

theorem adsSphDist_le_sqrt {z w : AdSCover 2} (h : 0 < 1 + inner ℝ z.space w.space) :
    adsSphDist z w ≤ adsRad z.space * √(spQ z.space (w.space - z.space)) / (1 + inner ℝ z.space w.space) := by
  rw [adsSphDist_eq_arctan h]
  set t := adsRad z.space * √(spQ z.space (w.space - z.space)) / (1 + inner ℝ z.space w.space) with ht
  have ht0 : 0 ≤ t := by have := adsRad_pos z.space; positivity
  calc Real.arctan t ≤ Real.tan (Real.arctan t) := Real.le_tan (Real.arctan_nonneg.2 ht0) (Real.arctan_lt_pi_div_two t)
    _ = t := Real.tan_arctan t

theorem continuous_spQ_right (y : 𝔼) : Continuous (spQ y) := by
  unfold spQ; fun_prop

/-- **The distance grows at most at the speed**: to the right of `s`, `d(y(s), y(σ))/(σ − s)` is less than every number greater
than `|ẏ(s)|/r`. -/
theorem eventually_dist_lt {p : ℝ → ℝ × 𝔼} {v : ℝ × 𝔼} {s : ℝ} (hd : HasDerivWithinAt p v (Ici s) s) {k : ℝ}
    (hk : √(spQ (p s).2 v.2) / adsRad (p s).2 < k) : ∀ᶠ σ in 𝓝[>] s, adsSphDist (pt (p s)) (pt (p σ)) < k * (σ - s) := by
  set y := (p s).2 with hy
  have hr := adsRad_pos y
  have h1 : HasDerivWithinAt (fun σ => (p σ).2) v.2 (Ioi s) s :=
    (ContinuousLinearMap.snd ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivWithinAt s (hd.mono Ioi_subset_Ici_self)
  have h2 : Tendsto (slope (fun σ => (p σ).2) s) (𝓝[>] s) (𝓝 v.2) :=
    (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 h1
  have h3 : Tendsto (fun σ => (p σ).2) (𝓝[>] s) (𝓝 y) := h1.continuousWithinAt
  have h4 : Tendsto (fun σ => adsRad y * √(spQ y (slope (fun σ => (p σ).2) s σ)) / (1 + inner ℝ y (p σ).2)) (𝓝[>] s)
      (𝓝 (adsRad y * √(spQ y v.2) / (1 + inner ℝ y y))) := by
    have k1 : Tendsto (fun σ => spQ y (slope (fun σ => (p σ).2) s σ)) (𝓝[>] s) (𝓝 (spQ y v.2)) :=
      ((continuous_spQ_right y).tendsto v.2).comp h2
    refine (tendsto_const_nhds.mul ((Real.continuous_sqrt.tendsto _).comp k1)).div
      (tendsto_const_nhds.add (tendsto_const_nhds.inner h3)) ?_
    rw [real_inner_self_eq_norm_sq, ← adsRad_sq]; positivity
  have h5 : adsRad y * √(spQ y v.2) / (1 + inner ℝ y y) = √(spQ y v.2) / adsRad y := by
    rw [real_inner_self_eq_norm_sq, ← adsRad_sq]; field_simp
  rw [h5] at h4
  have h6 : ∀ᶠ σ in 𝓝[>] s, 0 < 1 + inner ℝ y (p σ).2 := by
    refine (tendsto_const_nhds.add (tendsto_const_nhds.inner h3)).eventually_const_lt ?_
    rw [real_inner_self_eq_norm_sq, ← adsRad_sq]; positivity
  filter_upwards [h4.eventually_lt_const hk, h6, self_mem_nhdsWithin] with σ k1 k2 k3
  have k4 : 0 < σ - s := sub_pos.2 k3
  have k5 : spQ y ((p σ).2 - y) = (σ - s) ^ 2 * spQ y (slope (fun σ => (p σ).2) s σ) := by
    rw [← spQ_smul, slope_def_module, smul_smul, mul_inv_cancel₀ k4.ne', one_smul]
  have k6 := adsSphDist_le_sqrt (z := pt (p s)) (w := pt (p σ)) k2
  refine k6.trans_lt ?_
  show adsRad y * √(spQ y ((p σ).2 - y)) / (1 + inner ℝ y (p σ).2) < _
  rw [k5, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k4.le]
  calc adsRad y * ((σ - s) * √(spQ y (slope (fun σ => (p σ).2) s σ))) / (1 + inner ℝ y (p σ).2)
      = adsRad y * √(spQ y (slope (fun σ => (p σ).2) s σ)) / (1 + inner ℝ y (p σ).2) * (σ - s) := by ring
    _ < k * (σ - s) := mul_lt_mul_of_pos_right k1 k4

variable {p p' : ℝ → ℝ × 𝔼} {a b : ℝ}

theorem speed_le {y : 𝔼} {v : ℝ × 𝔼} (h : TimeStep.IsFutureCausal y v) : √(spQ y v.2) / adsRad y ≤ v.1 := by
  have hr := adsRad_pos y
  obtain ⟨h1, h2⟩ := isFutureCausal_iff_spQ.1 h
  rw [div_le_iff₀ hr, Real.sqrt_le_left (mul_nonneg h1 hr.le)]
  linarith [mul_pow v.1 (adsRad y) 2]

theorem speed_lt {y : 𝔼} {v : ℝ × 𝔼} (h : IsFutureTimelike y v) : √(spQ y v.2) / adsRad y < v.1 := by
  have hr := adsRad_pos y
  rw [div_lt_iff₀ hr, Real.sqrt_lt' (mul_pos h.1 hr)]
  linarith [mul_pow v.1 (adsRad y) 2, h.2]

/-- **A curve with future causal velocity advances in time at least by the distance of its feet.** -/
theorem adsSphDist_le_of_velocity (hab : a ≤ b) (hc : ContinuousOn p (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt p (p' s) (Ici s) s) (hv : ∀ s ∈ Ico a b, TimeStep.IsFutureCausal (p s).2 (p' s)) :
    adsSphDist (pt (p a)) (pt (p b)) ≤ (p b).1 - (p a).1 := by
  have hcp : Continuous pt := continuous_mk
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun s => adsSphDist (pt (p a)) (pt (p s)))
    (B := fun s => (p s).1 - (p a).1) (B' := fun s => (p' s).1)
    ((continuous_adsSphDist_right _).comp_continuousOn (hcp.comp_continuousOn hc)) (by rw [adsSphDist_self, sub_self])
    ((continuous_fst.comp_continuousOn hc).sub continuousOn_const) (fun s hs => ?_) (fun s hs k hk => ?_) ⟨hab, le_rfl⟩
  · exact ((ContinuousLinearMap.fst ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivWithinAt s (hd s hs)).sub_const _
  · have h1 := eventually_dist_lt (hd s hs) ((speed_le (hv s hs)).trans_lt hk)
    refine (h1.and self_mem_nhdsWithin).frequently.mono fun σ ⟨h2, h3⟩ => ?_
    have h4 : 0 < σ - s := sub_pos.2 h3
    rw [slope_def_field, div_lt_iff₀ h4]
    linarith [adsSphDist_triangle (pt (p a)) (pt (p s)) (pt (p σ))]

/-- **Strictly, if the velocity is time-like at the start.** -/
theorem adsSphDist_lt_of_velocity (hab : a < b) (hc : ContinuousOn p (Icc a b))
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt p (p' s) (Ici s) s) (hv : ∀ s ∈ Ico a b, TimeStep.IsFutureCausal (p s).2 (p' s))
    (ha : IsFutureTimelike (p a).2 (p' a)) : adsSphDist (pt (p a)) (pt (p b)) < (p b).1 - (p a).1 := by
  have ha' : a ∈ Ico a b := ⟨le_rfl, hab⟩
  obtain ⟨k, k1, k2⟩ := exists_between (speed_lt ha)
  have h1 := eventually_dist_lt (hd a ha') k1
  have h2 : HasDerivWithinAt (fun σ => (p σ).1) (p' a).1 (Ioi a) a :=
    (ContinuousLinearMap.fst ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivWithinAt a ((hd a ha').mono Ioi_subset_Ici_self)
  have h3 := ((hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 h2).eventually_const_lt k2
  obtain ⟨σ, ⟨h4, h5⟩, h6⟩ := ((h1.and h3).and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field, lt_div_iff₀ (sub_pos.2 h6.1)] at h5
  have h7 := adsSphDist_le_of_velocity (p := p) (p' := p') h6.2.le (hc.mono (Icc_subset_Icc_left h6.1.le))
    (fun s hs => hd s ⟨h6.1.le.trans hs.1, hs.2⟩) fun s hs => hv s ⟨h6.1.le.trans hs.1, hs.2⟩
  linarith [adsSphDist_triangle (pt (p a)) (pt (p σ)) (pt (p b))]

/-- **The curve `adsFutCurve` of `GX.BBS.AdSCoverFutures` is `C¹`, of future causal velocity**: over the segment from the foot of
`z` to that of `w`, if `⟨y_z, y_w⟩ > −1`, `z ≠ w` and `d(Y_z, Y_w) ≤ θ_w − θ_z`; of time-like velocity if `<`. -/
theorem exists_velocity {z w : AdSCover 2} (h : 0 < 1 + inner ℝ z.space w.space) (hne : z ≠ w)
    (hd : adsSphDist z w ≤ w.angle - z.angle) :
    ContDiffOn ℝ 1 (fun u => coords (adsFutCurve z w u)) (Icc 0 1) ∧ ∃ q : ℝ → ℝ × 𝔼, ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u => coords (adsFutCurve z w u)) (q u) (Icc 0 1) u ∧ q u ≠ 0 ∧
        TimeStep.IsFutureCausal (adsFutCurve z w u).space (q u) ∧
          (adsSphDist z w < w.angle - z.angle → IsFutureTimelike (adsFutCurve z w u).space (q u)) := by
  set y := z.space with hy
  set c := w.space - z.space with hc
  set S := adsRad y * √(spQ y c) with hS
  set E := inner ℝ y c with hE
  set δ := w.angle - z.angle - adsSphDist z w with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 hd
  have hr := adsRad_pos y
  have hS0 : 0 ≤ S := by positivity
  have hSS : S ^ 2 = adsRad y ^ 2 * ‖c‖ ^ 2 - E ^ 2 := by
    rw [hS, mul_pow, Real.sq_sqrt (spQ_nonneg y c).1, spQ, ← hE]; field_simp
  have hEw : 1 + inner ℝ y w.space = adsRad y ^ 2 + E := by
    rw [hE, hc, inner_sub_right, real_inner_self_eq_norm_sq, adsRad_sq]; ring
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < adsRad y ^ 2 + u * E := fun u hu => by
    have h1 : 0 < adsRad y ^ 2 + E := by rw [← hEw]; exact h
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, add_zero]; exact pow_pos hr 2
    · nlinarith [mul_pos h0 h1, mul_nonneg (sub_nonneg.2 hu.2) (pow_pos hr 2).le]
  have hru : ∀ u : ℝ, adsRad (y + u • c) ^ 2 = adsRad y ^ 2 + 2 * u * E + u ^ 2 * ‖c‖ ^ 2 := fun u => by
    rw [adsRad_sq, adsRad_sq, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  set f : ℝ → ℝ × 𝔼 := fun u => (z.angle + Real.arctan (u * S / (adsRad y ^ 2 + u * E)) + u * δ, y + u • c) with hf
  have heq : ∀ u ∈ Icc (0 : ℝ) 1, coords (adsFutCurve z w u) = f u := fun u hu => by
    have e0 : adsSegSpace z w u = y + u • c := rfl
    have e1 : 1 + inner ℝ z.space (mk 0 (adsSegSpace z w u) : AdSCover 2).space = adsRad y ^ 2 + u * E := by
      rw [space_mk, e0, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, adsRad_sq]; ring
    have e2 : adsSphDist z (mk 0 (adsSegSpace z w u)) = Real.arctan (u * S / (adsRad y ^ 2 + u * E)) := by
      rw [adsSphDist_eq_arctan (by rw [e1]; exact hpos u hu), e1, space_mk, e0, add_sub_cancel_left, spQ_smul,
        Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.1]
      congr 2
      rw [hS]; ring
    refine Prod.ext ?_ e0
    show z.angle + adsSphDist z (mk 0 (adsSegSpace z w u)) + u * (w.angle - z.angle - adsSphDist z w) = _
    rw [e2]
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (S / adsRad (y + u • c) ^ 2 + δ, c) u := fun u hu => by
    have hp := hpos u hu
    have hp' := (pow_pos (adsRad_pos (y + u • c)) 2)
    have k1 : HasDerivAt (fun u : ℝ => u * S / (adsRad y ^ 2 + u * E))
        ((1 * S * (adsRad y ^ 2 + u * E) - u * S * (1 * E)) / (adsRad y ^ 2 + u * E) ^ 2) u :=
      ((hasDerivAt_id u).mul_const S).div (((hasDerivAt_id u).mul_const E).const_add _) hp.ne'
    have k2 := ((k1.arctan.const_add z.angle).add ((hasDerivAt_id u).mul_const δ)).prodMk
      (((hasDerivAt_id u).smul_const c).const_add y)
    refine k2.congr_deriv (Prod.ext ?_ (one_smul ℝ c))
    show 1 / (1 + (u * S / (adsRad y ^ 2 + u * E)) ^ 2) * ((1 * S * (adsRad y ^ 2 + u * E) - u * S * (1 * E)) /
      (adsRad y ^ 2 + u * E) ^ 2) + 1 * δ = S / adsRad (y + u • c) ^ 2 + δ
    have k3 : 1 + (u * S / (adsRad y ^ 2 + u * E)) ^ 2 = adsRad y ^ 2 * adsRad (y + u • c) ^ 2 / (adsRad y ^ 2 + u * E) ^ 2 := by
      rw [div_pow, mul_pow, hSS, hru, eq_div_iff (pow_pos hp 2).ne', add_mul, div_mul_cancel₀ _ (pow_pos hp 2).ne']; ring
    have k4 := (pow_pos hr 2).ne'
    have k5 := hp.ne'
    rw [k3, one_mul δ]
    field_simp
    ring
  have hcd : ContDiffOn ℝ 1 f (Icc 0 1) := fun u hu => by
    have hp := (hpos u hu).ne'
    have k1 : ContDiffAt ℝ 1 (fun u : ℝ => u * S / (adsRad y ^ 2 + u * E)) u :=
      (contDiffAt_id.mul contDiffAt_const).div (contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)) hp
    exact (((contDiffAt_const.add k1.arctan).add (contDiffAt_id.mul contDiffAt_const)).prodMk
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).contDiffWithinAt
  have hspQ : ∀ u : ℝ, spQ (y + u • c) c = S ^ 2 / adsRad (y + u • c) ^ 2 := fun u => by
    have hp' := (pow_pos (adsRad_pos (y + u • c)) 2).ne'
    rw [spQ, eq_div_iff hp', sub_mul, div_mul_cancel₀ _ hp', hSS, hru, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  refine ⟨hcd.congr heq, fun u => (S / adsRad (y + u • c) ^ 2 + δ, c), fun u hu => ⟨(hder u hu).hasDerivWithinAt.congr heq (heq u hu),
    fun h0 => ?_, ?_, fun hlt => ?_⟩⟩
  · have hc0 : c = 0 := congrArg Prod.snd h0
    have h1 : S / adsRad (y + u • c) ^ 2 + δ = 0 := congrArg Prod.fst h0
    have h2 : 0 ≤ S / adsRad (y + u • c) ^ 2 := by positivity
    have h3 : w.space = z.space := sub_eq_zero.1 hc0
    have h4 : adsSphDist z w = 0 := by
      have : w = mk w.angle z.space := by rw [← h3]; rfl
      rw [this, adsSphDist_mk_right z z, adsSphDist_self]
    exact hne (AdSCover.ext_iff'.2 ⟨by linarith, h3.symm⟩)
  all_goals
    have hp' := pow_pos (adsRad_pos (y + u • c)) 2
    have h2 : 0 ≤ S / adsRad (y + u • c) ^ 2 := by positivity
    have h3 : S ^ 2 / adsRad (y + u • c) ^ 2 = adsRad (y + u • c) ^ 2 * (S / adsRad (y + u • c) ^ 2) ^ 2 := by field_simp
  · rw [isFutureCausal_iff_spQ]
    refine ⟨add_nonneg h2 hδ0, ?_⟩
    show spQ (y + u • c) c ≤ adsRad (y + u • c) ^ 2 * (S / adsRad (y + u • c) ^ 2 + δ) ^ 2
    rw [hspQ, h3]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 (by linarith) 2) hp'.le
  · have hδ1 : 0 < δ := sub_pos.2 hlt
    refine ⟨add_pos_of_nonneg_of_pos h2 hδ1, ?_⟩
    show spQ (y + u • c) c < adsRad (y + u • c) ^ 2 * (S / adsRad (y + u • c) ^ 2 + δ) ^ 2
    rw [hspQ, h3]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) h2 two_ne_zero) hp'

end Arcs

/-! ## 6. The Causality of record is that of the metric -/

section Causality

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {Γ : OpenPartialHomeomorph M (AdSCover 2)}

/-- **The velocity of a curve, read in a chart.** -/
theorem hasDerivWithinAt_toC (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) {c : ℝ → M} {J : Set ℝ} {u : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓜 c J u) (hu : c u ∈ Γ.source) :
    HasDerivWithinAt (fun u => toC Γ (c u)) (dY Γ (c u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 c J u (1 : ℝ))) J u := by
  have h1 := (mdiff_toC hs hΓ hu).comp_hasMFDerivWithinAt u hc.hasMFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun u => toC Γ (c u)) (show ℝ →L[ℝ] ℝ × 𝔼 from
      (dY Γ (c u)).comp (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 c J u)) J u := h1.hasFDerivWithinAt
  exact h2.hasDerivWithinAt

theorem mem_ball_prod {p c : ℝ × 𝔼} {ρ : ℝ} : p ∈ ball c ρ ↔ p.1 ∈ ball c.1 ρ ∧ p.2 ∈ ball c.2 ρ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff]; rfl

theorem inner_pos_of_ball {c y w : 𝔼} (hy : y ∈ ball c 1) (hw : w ∈ ball c 1) : 0 < 1 + inner ℝ y w := by
  have h1 : ‖y - w‖ < 2 := by
    rw [← dist_eq_norm]; linarith [dist_triangle_right y w c, mem_ball.1 hy, mem_ball.1 hw]
  have h2 := norm_add_sq_real y w
  have h3 := norm_sub_sq_real y w
  nlinarith [sq_nonneg ‖y + w‖, norm_nonneg (y - w)]

variable [IsManifold 𝓜 ∞ M] {hs : IsAdsSmooth A} {h0 : A.sing = ∅} {V : ∀ x : M, TangentSpace 𝓜 x}

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] [ChartedSpace (ℝ × ℂ) M] in
/-- **Boxes**: at every point, in every open set `U`, there is an open set `W`, a ball in the coordinates of a chart `Γ`, where
`a ≤_W b` is `d(Y_a, Y_b) ≤ θ_b − θ_a`, `a ≪_W b` is `<`, and which contains the curves `adsFutCurve`. -/
theorem exists_box (h0 : A.sing = ∅) (hC : C.toPrecausality = A.precausality) {U : Opens M} {x : M} (hx : x ∈ U) :
    ∃ (Γ : OpenPartialHomeomorph M (AdSCover 2)) (W : Opens M), A.IsIso adsCoverStructure Γ ∧ x ∈ W ∧ W ≤ U ∧ (∀ a ∈ W, a ∈ Γ.source) ∧
      (∀ a ∈ W, ∀ b ∈ W, (C.le W a b ↔ adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle) ∧
        (C.lt W a b ↔ adsSphDist (Γ a) (Γ b) < (Γ b).angle - (Γ a).angle)) ∧
      (∀ a ∈ W, ∀ b ∈ W, 0 < 1 + inner ℝ (Γ a).space (Γ b).space) ∧
      ∀ a ∈ W, ∀ b ∈ W, adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle → ∀ u ∈ Icc (0 : ℝ) 1,
        adsFutCurve (Γ a) (Γ b) u ∈ Γ.target ∧ fromC Γ (coords (adsFutCurve (Γ a) (Γ b) u)) ∈ W := by
  obtain ⟨Γ, hΓ, hxΓ⟩ := exists_chart_ads h0 x
  have hO : ∀ᶠ p in 𝓝 (toC Γ x), pt p ∈ Γ.target ∧ fromC Γ p ∈ U := by
    refine Filter.Eventually.and ((isOpen_target_coords Γ).mem_nhds (mem_target_toC hxΓ)) ?_
    refine (continuousAt_fromC (mem_target_toC hxΓ)).eventually (U.isOpen.mem_nhds ?_)
    rw [fromC_toC hxΓ]; exact hx
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.eventually_nhds_iff_ball.1 hO
  set ρ := min ρ₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hball : ∀ p ∈ ball (toC Γ x) ρ, pt p ∈ Γ.target ∧ fromC Γ p ∈ U := fun p hp =>
    hball₀ p (ball_subset_ball (min_le_left _ _) hp)
  set W : Opens M := ⟨Γ.source ∩ Γ ⁻¹' (coords ⁻¹' ball (toC Γ x) ρ),
    Γ.isOpen_inter_preimage (isOpen_ball.preimage continuous_coords)⟩ with hW
  have hWs : ∀ a ∈ W, a ∈ Γ.source := fun a ha => ha.1
  have hWb : ∀ a ∈ W, toC Γ a ∈ ball (toC Γ x) ρ := fun a ha => ha.2
  have hfW : ∀ p ∈ ball (toC Γ x) ρ, fromC Γ p ∈ W := fun p hp =>
    ⟨Γ.map_target (hball p hp).1, by
      show toC Γ (fromC Γ p) ∈ ball (toC Γ x) ρ
      rw [toC_fromC (hball p hp).1]; exact hp⟩
  have hWU : W ≤ U := fun a ha => by
    have := (hball _ (hWb a ha)).2
    rwa [fromC_toC (hWs a ha)] at this
  have hWle : W ≤ Causal.chartSource Γ := fun a ha => ha.1
  have hiso := hΓ.chartIso hC (D := adsCoverCausality) rfl
  have hstay : ∀ a ∈ W, ∀ b ∈ W, adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle → ∀ u ∈ Icc (0 : ℝ) 1,
      coords (adsFutCurve (Γ a) (Γ b) u) ∈ ball (toC Γ x) ρ := fun a ha b hb hd u hu => by
    have ha' := hWb a ha
    have hb' := hWb b hb
    rw [mem_ball_prod] at ha' hb' ⊢
    obtain ⟨k1, k2⟩ := angle_adsFutCurve_mem hd hu
    refine ⟨(convex_ball _ _).ordConnected.out ha'.1 hb'.1 ⟨k1, k2⟩, ?_⟩
    exact (convex_ball (toC Γ x).2 ρ).add_smul_sub_mem ha'.2 hb'.2 hu
  refine ⟨Γ, W, hΓ, ⟨hxΓ, mem_ball_self hρ0⟩, hWU, hWs, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha b hb hd u hu =>
    ⟨(hball _ (hstay a ha b hb hd u hu)).1, hfW _ (hstay a ha b hb hd u hu)⟩⟩
  · have hin : adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle → ∀ u ∈ Icc (0 : ℝ) 1,
        adsFutCurve (Γ a) (Γ b) u ∈ ((Causal.chartImage Γ W : Opens (AdSCover 2)) : Set (AdSCover 2)) := fun hd u hu => by
      have h1 := hstay a ha b hb hd u hu
      rw [Causal.coe_chartImage]
      exact ⟨_, ⟨hWs _ (hfW _ h1), hfW _ h1⟩, Γ.right_inv (hball _ h1).1⟩
    rw [(hiso W hWle a ha b hb).1, (hiso W hWle a ha b hb).2]
    refine ⟨⟨adsSphDist_le_of_adsCoverCausality_le, fun h => ?_⟩, adsSphDist_lt_of_adsCoverCausality_lt, fun h => ?_⟩
    · exact adsCoverCausality_le_iff.2 (.single ⟨_, isCausalCurve_adsFutCurve h, hin h, adsFutCurve_zero _ _, adsFutCurve_one _ _⟩)
    · exact adsCoverCausality_lt_iff.2 (.single ⟨_, isCausalCurve_adsFutCurve_klt h, hin h.le, adsFutCurve_zero _ _,
        adsFutCurve_one _ _⟩)
  · have ha' := hWb a ha
    have hb' := hWb b hb
    rw [mem_ball_prod] at ha' hb'
    exact inner_pos_of_ball (ball_subset_ball (min_le_right _ _) ha'.2) (ball_subset_ball (min_le_right _ _) hb'.2)

/-- **Small open sets**: at every point, in every open set `U`, there is one, `W`, in which the relations of record `≤_W`, `≪_W`
and the `C¹` future arcs of `(g₀, V)` in `W`, causal and time-like, join the same points. -/
theorem exists_good (hC : C.toPrecausality = A.precausality) (hV : IsFutureField A V) {U : Opens M} {x : M} (hx : x ∈ U) :
    ∃ W : Opens M, x ∈ W ∧ W ≤ U ∧ (∀ a b, C.le W a b → a = b ∨ ∃ c, (adsMetric A hs h0).IsCausalArc V W c a b) ∧
      (∀ a b, C.lt W a b → ∃ c, (adsMetric A hs h0).IsTimelikeArc V W c a b) ∧
      (∀ a b c, (adsMetric A hs h0).IsCausalArc V W c a b → C.le W a b) ∧
      ∀ a b c, (adsMetric A hs h0).IsTimelikeArc V W c a b → C.lt W a b := by
  obtain ⟨Γ, W, hΓ, hxW, hWU, hWs, hle, hpos, hstay⟩ := exists_box h0 hC hx
  -- from the distance to an arc
  have harc : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle →
      ∃ c, (adsMetric A hs h0).IsCausalArc V W c a b ∧ (adsSphDist (Γ a) (Γ b) < (Γ b).angle - (Γ a).angle →
        (adsMetric A hs h0).IsTimelikeArc V W c a b) := fun a ha b hb hne hd => by
    obtain ⟨k1, q, hq⟩ := exists_velocity (hpos a ha b hb) (fun h => hne (Γ.injOn (hWs a ha) (hWs b hb) h)) hd
    set c : ℝ → M := fun u => fromC Γ (coords (adsFutCurve (Γ a) (Γ b) u)) with hc
    have hcW : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ W := fun u hu => (hstay a ha b hb hd u hu).2
    have hct : ∀ u ∈ Icc (0 : ℝ) 1, toC Γ (c u) = coords (adsFutCurve (Γ a) (Γ b) u) := fun u hu =>
      toC_fromC (hstay a ha b hb hd u hu).1
    have hcm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓜 1 c (Icc 0 1) := fun u hu =>
      (((hs Γ hΓ).2 (coords (adsFutCurve (Γ a) (Γ b) u)) (hstay a ha b hb hd u hu).1).of_le (by simp)).comp_contMDiffWithinAt (f := fun u => coords (adsFutCurve (Γ a) (Γ b) u)) u
        (k1.contMDiffOn u hu)
    have hvel : ∀ u ∈ Icc (0 : ℝ) 1, dY Γ (c u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 c (Icc 0 1) u (1 : ℝ)) = q u := fun u hu => by
      have h1 := hasDerivWithinAt_toC hs hΓ ((hcm u hu).mdifferentiableWithinAt one_ne_zero) (hWs _ (hcW u hu))
      exact (uniqueDiffOn_Icc zero_lt_one u hu).eq_deriv _ (h1.congr (fun v hv => (hct v hv).symm) (hct u hu).symm) (hq u hu).1
    have hsp : ∀ u ∈ Icc (0 : ℝ) 1, (Γ (c u)).space = (adsFutCurve (Γ a) (Γ b) u).space := fun u hu =>
      congrArg Prod.snd (hct u hu)
    have hcau : ∀ u ∈ Icc (0 : ℝ) 1, _ := fun u hu => (future_iff (hs := hs) (h0 := h0) hV hΓ (hWs _ (hcW u hu))).1.2
      ⟨(dY_ne_zero hs hΓ (hWs _ (hcW u hu))).1 (by rw [hvel u hu]; exact (hq u hu).2.1), by
        rw [hvel u hu, hsp u hu]; exact (hq u hu).2.2.1⟩
    have hA : (adsMetric A hs h0).IsCausalArc V W c a b := by
      refine ⟨hcm, ?_, ?_, fun u hu => hcW u hu, fun u hu => (hcau u hu).1, fun u hu => (hcau u hu).2⟩
      · show fromC Γ (coords (adsFutCurve (Γ a) (Γ b) 0)) = a
        rw [adsFutCurve_zero]; exact fromC_toC (hWs a ha)
      · show fromC Γ (coords (adsFutCurve (Γ a) (Γ b) 1)) = b
        rw [adsFutCurve_one]; exact fromC_toC (hWs b hb)
    refine ⟨c, hA, fun hlt => ⟨hA, fun u hu => ((future_iff (hs := hs) (h0 := h0) hV hΓ (hWs _ (hcW u hu))).2.2 ?_).1⟩⟩
    rw [hvel u hu, hsp u hu]; exact (hq u hu).2.2.2 hlt
  -- from an arc to the distance
  have hback : ∀ a b c, (adsMetric A hs h0).IsCausalArc V W c a b → a ∈ W ∧ b ∈ W ∧
      adsSphDist (Γ a) (Γ b) ≤ (Γ b).angle - (Γ a).angle ∧ ((adsMetric A hs h0).IsTimelikeArc V W c a b →
        adsSphDist (Γ a) (Γ b) < (Γ b).angle - (Γ a).angle) := by
    rintro a b c hc
    have hcW : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ W := fun u hu => hc.mapsTo hu
    have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hcp : ContinuousOn (fun u => toC Γ (c u)) (Icc 0 1) := fun u hu =>
      (continuousAt_toC (hWs _ (hcW u hu))).comp_continuousWithinAt (hc.contMDiffOn.continuousOn u hu)
    have hd : ∀ u ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun u => toC Γ (c u))
        (dY Γ (c u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 c (Icc 0 1) u (1 : ℝ))) (Ici u) u := fun u hu => by
      have hu' := Ico_subset_Icc_self hu
      exact (hasDerivWithinAt_toC hs hΓ ((hc.contMDiffOn u hu').mdifferentiableWithinAt one_ne_zero)
        (hWs _ (hcW u hu'))).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
    have hv : ∀ u ∈ Ico (0 : ℝ) 1, TimeStep.IsFutureCausal (toC Γ (c u)).2
        (dY Γ (c u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 c (Icc 0 1) u (1 : ℝ))) := fun u hu =>
      have hu' := Ico_subset_Icc_self hu
      ((future_iff (hs := hs) (h0 := h0) hV hΓ (hWs _ (hcW u hu'))).1.1 ⟨hc.causal u hu', hc.future u hu'⟩).2
    have h1 := adsSphDist_le_of_velocity zero_le_one hcp hd hv
    rw [hc.left, hc.right] at h1
    refine ⟨hc.left ▸ hcW 0 e0, hc.right ▸ hcW 1 e1, h1, fun ht => ?_⟩
    have h2 := adsSphDist_lt_of_velocity zero_lt_one hcp hd hv
      ((future_iff (hs := hs) (h0 := h0) hV hΓ (hWs _ (hcW 0 e0))).2.1 ⟨ht.2 0 e0, hc.future 0 e0⟩)
    rwa [hc.left, hc.right] at h2
  refine ⟨W, hxW, hWU, fun a b h => ?_, fun a b h => ?_, fun a b c h => ?_, fun a b c h => ?_⟩
  · have ha := C.le_mem_left h
    have hb := C.le_mem_right h
    refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨c, hc, -⟩ := harc a ha b hb hne ((hle a ha b hb).1.1 h)
    exact ⟨c, hc⟩
  · have ha := C.lt_mem_left h
    have hb := C.lt_mem_right h
    have hd := (hle a ha b hb).2.1 h
    obtain ⟨c, -, hc⟩ := harc a ha b hb (fun e => by
      subst e; rw [adsSphDist_self, sub_self] at hd; exact lt_irrefl _ hd) hd.le
    exact ⟨c, hc hd⟩
  · obtain ⟨ha, hb, hd, -⟩ := hback a b c h
    exact (hle a ha b hb).1.2 hd
  · obtain ⟨ha, hb, -, hd⟩ := hback a b c h.1
    exact (hle a ha b hb).2.2 (hd h)

/-- **The Causality of record of a spacetime without line is that of `(g₀, V)`**: in every open set `U`, `y ≤_U z` if and only if a
finite chain of `C¹` future causal arcs of `g₀` in `U` goes from `y` to `z`, and `y ≪_U z` if and only if a finite nonempty chain of
`C¹` future time-like arcs does. -/
theorem isCausalityOf (hC : C.toPrecausality = A.precausality) (hV : IsFutureField A V) :
    (adsMetric A hs h0).IsCausalityOf V C := by
  set S : Opens M → Set (Opens M) := fun U => {W | W ≤ U ∧
    (∀ a b, C.le W a b → a = b ∨ ∃ c, (adsMetric A hs h0).IsCausalArc V W c a b) ∧
      (∀ a b, C.lt W a b → ∃ c, (adsMetric A hs h0).IsTimelikeArc V W c a b) ∧
      (∀ a b c, (adsMetric A hs h0).IsCausalArc V W c a b → C.le W a b) ∧
      ∀ a b c, (adsMetric A hs h0).IsTimelikeArc V W c a b → C.lt W a b} with hS
  have hcov : ∀ U : Opens M, ∀ x ∈ U, ∃ W ∈ S U, x ∈ W := fun U x hx => by
    obtain ⟨W, h1, h2⟩ := exists_good (hs := hs) (h0 := h0) hC hV hx
    exact ⟨W, h2, h1⟩
  have hgl : ∀ (U : Opens M) (x y : M), (C.le U x y → TransGen (fun a b => ∃ O ∈ S U, C.le (U ⊓ O) a b) x y) ∧
      (C.lt U x y → TransGen (fun a b => ∃ O ∈ S U, C.lt (U ⊓ O) a b) x y) := fun U x y =>
    Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn (W := U)
      (fun U' hU' => causallyArcConnected hC U' le_top) (S U) (hcov U) U le_rfl x y
  constructor
  · intro U y z
    constructor
    · intro h
      refine ⟨C.le_mem_left h, ?_⟩
      have h1 := (hgl U y z).1 h
      refine TransGen.trans_induction_on h1 (fun ⟨O, hO, hab⟩ => ?_) fun _ _ h1 h2 => h1.trans h2
      rcases hO.2.1 _ _ (C.le_mono inf_le_right hab) with h2 | ⟨c, hc⟩
      · rw [h2]
      · exact .single ⟨c, hc.mono hO.1⟩
    · rintro ⟨hy, h⟩
      induction h with
      | refl => exact C.le_refl hy
      | tail _ h ih =>
        obtain ⟨c, hc⟩ := h
        refine C.le_trans ih ?_
        have h1 := LorentzMetric.transGen_of_cover (R := fun O a b => ∃ c, (adsMetric A hs h0).IsCausalArc V O c a b)
          hc.contMDiffOn.continuousOn (fun r hr r' hr' hrr U' hU' => ⟨_, hc.piece hr hr' hrr hU'⟩) hc.mapsTo (hcov U)
        rw [hc.left, hc.right] at h1
        refine TransGen.trans_induction_on h1 (fun ⟨O, hO, c', hc'⟩ => ?_) fun _ _ h1 h2 => C.le_trans h1 h2
        exact C.le_mono hO.1 (hO.2.2.2.1 _ _ _ (hc'.mono inter_subset_right))
  · intro U y z
    constructor
    · intro h
      have h1 := (hgl U y z).2 h
      refine TransGen.trans_induction_on h1 (fun ⟨O, hO, hab⟩ => ?_) fun _ _ h1 h2 => h1.trans h2
      obtain ⟨c, hc⟩ := hO.2.2.1 _ _ (C.lt_mono inf_le_right hab)
      exact .single ⟨c, hc.mono hO.1⟩
    · intro h
      refine TransGen.trans_induction_on h (fun ⟨c, hc⟩ => ?_) fun _ _ h1 h2 => C.lt_trans h1 h2
      have h1 := LorentzMetric.transGen_of_cover (R := fun O a b => ∃ c, (adsMetric A hs h0).IsTimelikeArc V O c a b)
        hc.1.contMDiffOn.continuousOn (fun r hr r' hr' hrr U' hU' => ⟨_, hc.piece hr hr' hrr hU'⟩) hc.1.mapsTo (hcov U)
      rw [hc.1.left, hc.1.right] at h1
      refine TransGen.trans_induction_on h1 (fun ⟨O, hO, c', hc'⟩ => ?_) fun _ _ h1 h2 => C.lt_trans h1 h2
      exact C.lt_mono hO.1 (hO.2.2.2.2 _ _ _ (hc'.mono inter_subset_right))

end Causality

/-! ## 7. Causal curves -/

section Curves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓜 ∞ M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {hs : IsAdsSmooth A} {h0 : A.sing = ∅} {V : ∀ x : M, TangentSpace 𝓜 x} {x : M}
  {Γ : OpenPartialHomeomorph M (AdSCover 2)}

/-- **A causal curve of record is a causal curve of the metric `(g₀, V)`.** -/
theorem isCausalCurveOn_of_record (hV : IsFutureField A V) (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M))
    {J : Set ℝ} {c : ℝ → M} (hc : IsCausalCurveOver A J c) : (adsMetric A hs h0).IsCausalCurveOn V J c := by
  have hA : A.IsParticleStructure := fun x hx => absurd hx (by rw [h0]; exact notMem_empty x)
  have hC := A.adsParticleCausality_toPrecausality hA
  set C := A.adsParticleCausality hA
  have hcau := isCausalityOf (hs := hs) (h0 := h0) hC hV
  have hc' : C.CausalCurveIn ⊤ J c := (causalCurveIn_iff (by norm_num) hC).2 hc
  -- near a parameter, one segment of `J`
  have hseg : ∀ s₀ ∈ J, ∃ a ∈ J, ∃ b ∈ J, s₀ ∈ Icc a b ∧ ∃ N ∈ 𝓝 s₀, J ∩ N ⊆ Icc a b := fun s₀ hs₀ => by
    have h1 : ∃ a ∈ J, a ≤ s₀ ∧ ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, a ≤ s := by
      by_cases h : ∃ a ∈ J, a < s₀
      · obtain ⟨a, ha, h⟩ := h
        exact ⟨a, ha, h.le, _, Ioi_mem_nhds h, fun s hs => le_of_lt hs.2⟩
      · push Not at h
        exact ⟨s₀, hs₀, le_rfl, _, univ_mem, fun s hs => h s hs.1⟩
    have h2 : ∃ b ∈ J, s₀ ≤ b ∧ ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, s ≤ b := by
      by_cases h : ∃ b ∈ J, s₀ < b
      · obtain ⟨b, hb, h⟩ := h
        exact ⟨b, hb, h.le, _, Iio_mem_nhds h, fun s hs => le_of_lt hs.2⟩
      · push Not at h
        exact ⟨s₀, hs₀, le_rfl, _, univ_mem, fun s hs => h s hs.1⟩
    obtain ⟨a, ha, h1, N, hN, h3⟩ := h1
    obtain ⟨b, hb, h2, N', hN', h4⟩ := h2
    exact ⟨a, ha, b, hb, ⟨h1, h2⟩, _, inter_mem hN hN', fun s hs => ⟨h3 s ⟨hs.1, hs.2.1⟩, h4 s ⟨hs.1, hs.2.2⟩⟩⟩
  refine LorentzMetric.isCausalCurveOn_of_locally (hV.isTimeOrientation hVc) hc'.ordConnected (fun s₀ hs₀ => ?_)
    fun s₀ hs₀ U hU => ?_
  · obtain ⟨a, ha, b, hb, hs, N, hN, hsub⟩ := hseg s₀ hs₀
    exact ((hc'.continuousOn_Icc ha hb s₀ hs).mono hsub).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hN))
  · obtain ⟨a, ha, b, hb, hs, N, hN, hsub⟩ := hseg s₀ hs₀
    obtain ⟨U', hU', hUo, hxU⟩ := _root_.mem_nhds_iff.1 hU
    obtain ⟨l, u, hl, hu, hr⟩ := (hc'.curve a ha b hb).rel s₀ hs ⟨U', hUo⟩ le_top hxU
    refine ⟨N ∩ Ioo l u, inter_mem hN (Ioo_mem_nhds hl hu), fun s hs t ht hst => ?_⟩
    have h1 := hr s (hsub ⟨hs.1, hs.2.1⟩) t (hsub ⟨ht.1, ht.2.1⟩) hs.2.2.1 hst ht.2.2.2
    exact LorentzMetric.ArcLe.mono ((hcau.le_iff ⟨U', hUo⟩ _ _).1 h1).2 hU'

/-- The coordinates of a continuous field are continuous. -/
theorem continuousAt_dY (hs : IsAdsSmooth A) (hΓ : A.IsIso adsCoverStructure Γ) (hx : x ∈ Γ.source)
    (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) : ContinuousAt (fun y => dY Γ y (V y)) x := by
  haveI : IsManifold 𝓜 1 M := .of_le (n := ∞) (by simp)
  have h1 : ContMDiffOn 𝓜 𝓘(ℝ, ℝ × 𝔼) 1 (toC Γ) Γ.source := fun y hy => (((hs Γ hΓ).1 y hy).of_le (by simp)).contMDiffWithinAt
  have h2 := h1.continuousOn_tangentMapWithin le_rfl Γ.open_source.uniqueMDiffOn
  have h3 : ContinuousAt (fun y => tangentMapWithin 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) Γ.source ⟨y, V y⟩) x :=
    ContinuousAt.comp (f := fun y => (⟨y, V y⟩ : TangentBundle 𝓜 M)) (h2.continuousAt
      ((FiberBundle.continuous_proj (ℝ × ℂ) (TangentSpace 𝓜)).continuousAt.preimage_mem_nhds (Γ.open_source.mem_nhds hx)))
      hVc.continuousAt
  have h4 : Continuous fun p : TangentBundle 𝓘(ℝ, ℝ × 𝔼) (ℝ × 𝔼) => (p.2 : ℝ × 𝔼) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × 𝔼)).continuous
  refine (h4.continuousAt.comp h3).congr ?_
  filter_upwards [Γ.open_source.mem_nhds hx] with y hy
  show (mfderivWithin 𝓜 𝓘(ℝ, ℝ × 𝔼) (toC Γ) Γ.source y (V y) : ℝ × 𝔼) = dY Γ y (V y)
  rw [mfderivWithin_of_isOpen Γ.open_source hy]; rfl

/-- **Cone estimate** for the metric `g₀ − k g₀(V, ·)²` in a chart: for `k` small its future time-like vectors have speed at most
`λ θ̇`, `λ > 1` as near `1` as one wants. Here `u` is the vector `V`, of slope at most `κ < 1/λ`, and `N` bounds `2 r² u₁²`. -/
theorem cone_estimate {y : 𝔼} {u v : ℝ × 𝔼} {κ N lam : ℝ} (hu : 0 < u.1) (hκ : √(spQ y u.2) ≤ κ * (adsRad y * u.1)) (hκ1 : κ < 1)
    (hκl : κ * lam < 1) (hl : 1 < lam) (hN : 2 * (adsRad y ^ 2 * u.1 ^ 2) ≤ N) (hN0 : 0 < N)
    (h1 : adsForm y v v - (lam ^ 2 - 1) / ((lam ^ 2 + 1) * N) * adsForm y u v ^ 2 < 0) (h2 : adsForm y u v < 0) :
    0 ≤ v.1 ∧ spQ y v.2 ≤ adsRad y ^ 2 * (lam * v.1) ^ 2 := by
  have hr := adsRad_pos y
  set P : ℝ := inner ℝ u.2 v.2 - inner ℝ y u.2 * inner ℝ y v.2 / adsRad y ^ 2 with hP
  set σ := √(spQ y v.2) with hσ
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = spQ y v.2 := Real.sq_sqrt (spQ_nonneg _ _).1
  set a := adsRad y * u.1 with ha
  set w := adsRad y * v.1 with hw
  have ha0 : 0 < a := mul_pos hr hu
  have hG : adsForm y u v = P - a * w := by rw [adsForm, ha, hw]; ring
  have hPσ : |P| ≤ κ * a * σ := by
    have h3 : |P| ≤ √(spQ y u.2) * σ := by
      rw [← Real.sqrt_mul (spQ_nonneg _ _).1]
      exact Real.abs_le_sqrt (sq_le_spQ y u.2 v.2)
    exact h3.trans (mul_le_mul_of_nonneg_right hκ hσ0)
  have hPσ' : |P| ≤ a * σ := hPσ.trans (by
    have := mul_nonneg ha0.le hσ0
    nlinarith)
  rw [adsForm_self, hG, ← hσ2] at h1
  rw [hG] at h2
  -- the square of the product
  have h4 : (P - a * w) ^ 2 ≤ N * (σ ^ 2 + w ^ 2) := by
    have k1 : |P - a * w| ≤ a * (σ + |w|) := by
      calc |P - a * w| ≤ |P| + |a * w| := abs_sub _ _
        _ ≤ a * σ + a * |w| := by rw [abs_mul, abs_of_pos ha0]; linarith
        _ = _ := by ring
    have k2 : (P - a * w) ^ 2 ≤ (a * (σ + |w|)) ^ 2 := by
      rw [← sq_abs (P - a * w)]; exact pow_le_pow_left₀ (abs_nonneg _) k1 2
    have k3 : (σ + |w|) ^ 2 ≤ 2 * (σ ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (σ - |w|), sq_abs w]
    have k4 : 2 * a ^ 2 ≤ N := by rw [ha, mul_pow]; exact hN
    calc (P - a * w) ^ 2 ≤ a ^ 2 * (σ + |w|) ^ 2 := by rw [← mul_pow]; exact k2
      _ ≤ a ^ 2 * (2 * (σ ^ 2 + w ^ 2)) := mul_le_mul_of_nonneg_left k3 (sq_nonneg _)
      _ = 2 * a ^ 2 * (σ ^ 2 + w ^ 2) := by ring
      _ ≤ N * (σ ^ 2 + w ^ 2) := mul_le_mul_of_nonneg_right k4 (by positivity)
  have hl0 : 0 < lam ^ 2 - 1 := by nlinarith
  have hl1 : 0 < lam ^ 2 + 1 := by positivity
  have h5 : (lam ^ 2 - 1) / ((lam ^ 2 + 1) * N) * (P - a * w) ^ 2 ≤ (lam ^ 2 - 1) / (lam ^ 2 + 1) * (σ ^ 2 + w ^ 2) := by
    calc (lam ^ 2 - 1) / ((lam ^ 2 + 1) * N) * (P - a * w) ^ 2
        ≤ (lam ^ 2 - 1) / ((lam ^ 2 + 1) * N) * (N * (σ ^ 2 + w ^ 2)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  have h6 : σ ^ 2 - w ^ 2 < (lam ^ 2 - 1) / (lam ^ 2 + 1) * (σ ^ 2 + w ^ 2) := by
    have : adsRad y ^ 2 * v.1 ^ 2 = w ^ 2 := by rw [hw]; ring
    linarith
  have h7 : σ ^ 2 < lam ^ 2 * w ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hl1] at h6
    linarith
  refine ⟨?_, by rw [← hσ2]; have : adsRad y ^ 2 * (lam * v.1) ^ 2 = lam ^ 2 * w ^ 2 := by { rw [hw]; ring }
                 linarith⟩
  by_contra hn
  have hw0 : w < 0 := mul_neg_of_pos_of_neg hr (not_le.1 hn)
  have h8 : a * -w < κ * a * σ := by linarith [neg_abs_le P]
  have h9 : -w < κ * σ := by nlinarith
  have h10 : σ < lam * -w := by
    refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by linarith) (by linarith)) ?_
    rw [mul_pow, neg_sq]; exact h7
  have h11 : lam * -w < lam * (κ * σ) := mul_lt_mul_of_pos_left h9 (by linarith)
  have h12 : (κ * lam) * σ ≤ 1 * σ := mul_le_mul_of_nonneg_right hκl.le hσ0
  linarith

/-- **The causal curves of `(g₀, V)` are the causal curves of record.** -/
theorem isCausalCurveOver_of_metric (hV : IsFutureField A V)
    (hVs : ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) {J : Set ℝ} {c : ℝ → M}
    (hJ : J.Nonempty) (hc : (adsMetric A hs h0).IsCausalCurveOn V J c) : IsCausalCurveOver A J c := by
  have hA : A.IsParticleStructure := fun x hx => absurd hx (by rw [h0]; exact notMem_empty x)
  have hC := A.adsParticleCausality_toPrecausality hA
  have hVo := hV.isTimeOrientation (hs := hs) (h0 := h0) hVs.continuous
  refine (causalCurveIn_iff (by norm_num) hC).1 ⟨hJ, hc.ordConnected, fun a ha b hb => ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩⟩
  have htJ : t ∈ J := hc.ordConnected.out ha hb ht
  obtain ⟨Γ, W, hΓ, hxW, hWN, hWs, hle, -, -⟩ := exists_box h0 hC htN
  have hxΓ := hWs _ hxW
  -- near `c t` the vector `V` is uniformly time-like
  set r : M → ℝ := fun y => adsRad (Γ y).space with hr
  have hrc : ContinuousAt r (c t) := continuous_adsRad.continuousAt.comp (continuous_space.continuousAt.comp (Γ.continuousAt hxΓ))
  have huc := continuousAt_dY hs hΓ hxΓ hVs.continuous
  have hsc : ContinuousAt (fun y => √(spQ (Γ y).space (dY Γ y (V y)).2)) (c t) := by
    refine Real.continuous_sqrt.continuousAt.comp ?_
    exact ContinuousAt.comp (g := fun p : 𝔼 × 𝔼 => spQ p.1 p.2) (f := fun y => ((Γ y).space, (dY Γ y (V y)).2))
      continuous_spQ.continuousAt ((continuous_space.continuousAt.comp (Γ.continuousAt hxΓ)).prodMk (continuousAt_snd.comp huc))
  have hac : ContinuousAt (fun y => r y * (dY Γ y (V y)).1) (c t) := hrc.mul (continuousAt_fst.comp huc)
  have hVx := hV Γ hΓ _ hxΓ
  have hr0 : ∀ y, 0 < r y := fun y => adsRad_pos _
  have hax : 0 < r (c t) * (dY Γ (c t) (V (c t))).1 := mul_pos (hr0 _) hVx.1
  have hκ0 : √(spQ (Γ (c t)).space (dY Γ (c t) (V (c t))).2) / (r (c t) * (dY Γ (c t) (V (c t))).1) < 1 := by
    rw [div_lt_one hax]
    have := speed_lt hVx
    rwa [div_lt_iff₀ (hr0 _), mul_comm] at this
  obtain ⟨κ, hκ1, hκ2⟩ := exists_between hκ0
  have hκp : 0 < κ := lt_of_le_of_lt (div_nonneg (Real.sqrt_nonneg _) hax.le) hκ1
  rw [div_lt_iff₀ hax] at hκ1
  set B := 2 * (r (c t) * (dY Γ (c t) (V (c t))).1) ^ 2 + 1 with hB
  have hev : ∀ᶠ y in 𝓝 (c t), y ∈ W ∧ √(spQ (Γ y).space (dY Γ y (V y)).2) < κ * (r y * (dY Γ y (V y)).1) ∧
      2 * (r y * (dY Γ y (V y)).1) ^ 2 < B := by
    refine Filter.Eventually.and (W.isOpen.mem_nhds hxW) (Filter.Eventually.and
      (hsc.eventually_lt (continuousAt_const.mul hac) hκ1) ?_)
    exact (continuousAt_const.mul (hac.pow 2)).eventually_lt_const 
      (show 2 * (r (c t) * (dY Γ (c t) (V (c t))).1) ^ 2 < B by rw [hB]; linarith)
  obtain ⟨W₂, hW₂, hW₂o, hxW₂⟩ := _root_.mem_nhds_iff.1 hev
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 (hc.continuousOn t htJ (hW₂o.mem_nhds hxW₂))
  refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs' s' hs'' h1 h2 h3 => ?_⟩
  have hsJ := hc.ordConnected.out ha hb hs'
  have hsJ' := hc.ordConnected.out ha hb hs''
  have hmem : ∀ q ∈ Icc s s', c q ∈ W₂ := fun q hq => hεs ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hq.1, hq.2], hc.ordConnected.out hsJ hsJ' hq⟩
  have hsW := (hW₂ (hmem s ⟨le_rfl, h2.le⟩)).1
  have hsW' := (hW₂ (hmem s' ⟨h2.le, le_rfl⟩)).1
  refine (A.adsParticleCausality hA).le_mono hWN ((hle _ hsW _ hsW').1.2 ?_)
  -- the estimate for the metrics `g₀ − k g₀(V, ·)²`
  have key : ∀ lam : ℝ, 1 < lam → κ * lam < 1 →
      adsSphDist (Γ (c s)) (Γ (c s')) ≤ lam * ((Γ (c s')).angle - (Γ (c s)).angle) := fun lam hl hκl => by
    have hB0 : 0 < B := by positivity
    have hl0 : 0 < lam ^ 2 - 1 := by nlinarith
    have hk : 0 < (lam ^ 2 - 1) / ((lam ^ 2 + 1) * B) := by positivity
    obtain ⟨m, hm, hmv⟩ := LorentzMetric.exists_dominates_val hVo hVs hk
    have harc : ∀ x y, (∃ γ, m.IsTimelikeArc V W₂ γ x y) →
        adsSphDist (Γ x) (Γ y) ≤ lam * ((Γ y).angle - (Γ x).angle) := by
      rintro x y ⟨γ, hγ⟩
      have hγs : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ Γ.source := fun u hu => hWs _ (hW₂ (hγ.1.mapsTo hu)).1
      have hγd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun u => toC Γ (γ u))
          (dY Γ (γ u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 γ (Icc 0 1) u (1 : ℝ))) (Icc 0 1) u := fun u hu =>
        hasDerivWithinAt_toC hs hΓ ((hγ.1.contMDiffOn u hu).mdifferentiableWithinAt one_ne_zero) (hγs u hu)
      set L : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼 := (lam • ContinuousLinearMap.fst ℝ ℝ 𝔼).prod (ContinuousLinearMap.snd ℝ ℝ 𝔼) with hL
      have hLa : ∀ p, L p = (lam * p.1, p.2) := fun p => rfl
      have h4 := adsSphDist_le_of_velocity (p := fun u => L (toC Γ (γ u)))
        (p' := fun u => L (dY Γ (γ u) (mfderivWithin 𝓘(ℝ, ℝ) 𝓜 γ (Icc 0 1) u (1 : ℝ)))) (zero_le_one' ℝ)
        (L.continuous.comp_continuousOn fun u hu => (hγd u hu).continuousWithinAt)
        (fun u hu => L.hasFDerivAt.comp_hasDerivWithinAt u
          ((hγd u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))) fun u hu => ?_
      · simp only [hLa, hγ.1.left, hγ.1.right] at h4
        have h5 : adsSphDist (Γ x) (Γ y) ≤ lam * (Γ y).angle - lam * (Γ x).angle := h4
        linarith
      · have hu' := Ico_subset_Icc_self hu
        obtain ⟨-, k1, k2⟩ := hW₂ (hγ.1.mapsTo hu')
        set v := mfderivWithin 𝓘(ℝ, ℝ) 𝓜 γ (Icc 0 1) u (1 : ℝ) with hv
        have k3 : m.val (γ u) v v < 0 := hγ.2 u hu'
        have k4 := hγ.1.future u hu'
        rw [hmv] at k3 k4
        have k5 : (adsMetric A hs h0).val (γ u) (V (γ u)) (V (γ u)) < 0 := hVo.timelike _
        have k6 : (adsMetric A hs h0).val (γ u) (V (γ u)) v < 0 := by
          by_contra hn
          have k7 := mul_nonneg hk.le (mul_nonneg (neg_nonneg.2 k5.le) (not_lt.1 hn))
          linarith [not_lt.1 hn]
        rw [adsMetric_val hΓ (hγs u hu')] at k3 k6
        rw [adsMetric_val hΓ (hγs u hu')] at k3
        have k8 := cone_estimate (y := (Γ (γ u)).space) (u := dY Γ (γ u) (V (γ u))) (v := dY Γ (γ u) v)
          (hV Γ hΓ _ (hγs u hu')).1 k1.le hκ2 hκl hl (by rw [← mul_pow]; exact k2.le) hB0 (by rw [sq (adsForm _ _ _)]; exact k3) k6
        rw [isFutureCausal_iff_spQ]
        exact ⟨mul_nonneg (by linarith) k8.1, k8.2⟩
    rcases hc.eq_or_chron hm hW₂o hsJ hsJ' h2.le hmem with h4 | h4
    · rw [h4, adsSphDist_self, sub_self, mul_zero]
    · have hch : ∀ y, m.Chron V W₂ (c s) y → adsSphDist (Γ (c s)) (Γ y) ≤ lam * ((Γ y).angle - (Γ (c s)).angle) := fun y hy => by
        induction hy with
        | single h => exact harc _ _ h
        | @tail y z _ h ih => linarith [harc _ _ h, adsSphDist_triangle (Γ (c s)) (Γ y) (Γ z)]
      exact hch _ h4
  have h4 : Tendsto (fun lam : ℝ => lam * ((Γ (c s')).angle - (Γ (c s)).angle)) (𝓝[>] 1)
      (𝓝 (1 * ((Γ (c s')).angle - (Γ (c s)).angle))) :=
    ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_mul] at h4
  refine ge_of_tendsto h4 ?_
  filter_upwards [Ioo_mem_nhdsGT ((one_lt_inv₀ hκp).2 hκ2)] with lam hl
  exact key lam hl.1 (by have := mul_lt_mul_of_pos_left hl.2 hκp; rwa [mul_inv_cancel₀ hκp.ne'] at this)

/-- **The causal curves of record are those of the metric**, over every interval. -/
theorem isCausalCurveOver_iff (hV : IsFutureField A V)
    (hVs : ContMDiff 𝓜 ((𝓜).prod 𝓘(ℝ, ℝ × ℂ)) ∞ fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) {J : Set ℝ} {c : ℝ → M} :
    IsCausalCurveOver A J c ↔ J.Nonempty ∧ (adsMetric A hs h0).IsCausalCurveOn V J c :=
  ⟨fun h => ⟨h.1, isCausalCurveOn_of_record hV hVs.continuous h⟩, fun h => isCausalCurveOver_of_metric hV hVs h.1 h.2⟩

/-- **The time functions of record are those of the metric `(g₀, V)`.** -/
theorem isTimeFunctionFor_iff [T2Space M] [SigmaCompactSpace M] (hV : IsFutureField A V)
    (hVc : Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 M)) {T : M → ℝ} :
    IsTimeFunctionFor A T ↔ (adsMetric A hs h0).IsTimeFunction V T := by
  have hA : A.IsParticleStructure := fun x hx => absurd hx (by rw [h0]; exact notMem_empty x)
  have hC := A.adsParticleCausality_toPrecausality hA
  have hcau := isCausalityOf (hs := hs) (h0 := h0) hC hV
  have hVo := hV.isTimeOrientation (hs := hs) (h0 := h0) hVc
  refine ⟨fun h => ⟨h.1, fun J c hc r hr r' hr' hne => ?_⟩, fun h =>
    ⟨h.1, fun J c hc => h.2 J c (isCausalCurveOn_of_record hV hVc hc)⟩⟩
  have h1 := ((TimeAcrossLines.isTimeFunctionFor_iff (by norm_num) hC).1 h).2
  refine (LorentzMetric.isTimeFunction_of_arcs hVo h.1 fun c x y hc => ?_).2 J c hc r hr r' hr' hne
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → (A.adsParticleCausality hA).le ⊤ (c s) (c t) := fun s hs t ht hst => by
    refine (hcau.le_iff ⊤ _ _).2 ⟨trivial, ?_⟩
    rcases hst.eq_or_lt with rfl | hst
    · exact .refl
    · exact .single ⟨_, hc.piece hs ht hst (mapsTo_univ _ _)⟩
  obtain ⟨s, hs, hne⟩ := hc.exists_ne
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h2 := h1 _ _ (key 0 e0 s hs hs.1) hne.symm
  rw [← hc.left, ← hc.right]
  by_cases h3 : c s = c 1
  · rwa [h3] at h2
  · exact h2.trans (h1 _ _ (key s hs 1 e1 hs.2) h3)

/-- **`g₀` is stably causal**, in the printed sense (`LorentzMetric.IsStablyCausal`), **if and only if there is a time function of
record**, for a Hausdorff and second countable spacetime without line. -/
theorem isStablyCausal_iff [T2Space M] [SecondCountableTopology M] (hs : IsAdsSmooth A) (h0 : A.sing = ∅) :
    (adsMetric A hs h0).IsStablyCausal ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℂ) M
  obtain ⟨V, hVs, hV⟩ := exists_isFutureField hs h0
  rw [(LorentzMetric.bbsthm_stabletime (hV.isTimeOrientation (hs := hs) (h0 := h0) hVs.continuous)).1]
  exact exists_congr fun T => (isTimeFunctionFor_iff hV hVs.continuous).symm

end Curves

/-! ## 8. The regular part `M*` of a singular spacetime -/

section Regular

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

theorem sing_regOpens (A : SingularKStructure (-1) M) : (A.restrictOpens A.regOpens).sing = ∅ :=
  eq_empty_iff_forall_notMem.2 fun x hx => x.2 hx

section Metric

variable [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓜 ∞ M]

/-- **The metric `g₀` on the regular part `M*`**, a `C^∞` Lorentzian metric, for the smooth structure of `M*` that a smooth structure
of `M` induces. It is asked of the structure of `M` only that the charts to `ũAdS₃` are smooth (`IsAdsSmooth`). -/
def regMetric (A : SingularKStructure (-1) M) (hs : IsAdsSmooth A) : LorentzMetric 𝓜 A.regOpens :=
  adsMetric (A.restrictOpens A.regOpens) (hs.restrictOpens A.regOpens) (sing_regOpens A)

/-- **In the charts of `M`**, at a point `x` of `M*`, `g₀` is the metric of `ũAdS₃`; a vector of `M*` is read in `M` by the
differential of the inclusion. -/
theorem regMetric_val {hs : IsAdsSmooth A} {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    {x : A.regOpens} (hx : (x : M) ∈ Γ.source) (v w : TangentSpace 𝓜 x) :
    (regMetric A hs).val x v w = adsForm (Γ x).space (dY Γ x (mfderiv 𝓜 𝓜 (Subtype.val : A.regOpens → M) x v))
      (dY Γ x (mfderiv 𝓜 𝓜 (Subtype.val : A.regOpens → M) x w)) := by
  have hU : Nonempty A.regOpens := ⟨x⟩
  set ψ := A.regOpens.openPartialHomeomorphSubtypeCoe hU with hψ
  have hψA : (A.restrictOpens A.regOpens).IsIso A ψ := A.isIso_restrictOpens_incl A.regOpens hU
  have hcoe : (ψ : A.regOpens → M) = Subtype.val := A.regOpens.openPartialHomeomorphSubtypeCoe_coe hU
  have hx' : x ∈ (ψ.trans Γ).source := by
    rw [OpenPartialHomeomorph.trans_source, hψ, A.regOpens.openPartialHomeomorphSubtypeCoe_source]
    exact ⟨trivial, hx⟩
  have h1 := (mdiff_toC hs hΓ hx).comp x
    ((contMDiff_subtype_val (I := 𝓜) (n := ∞) (U := A.regOpens)).mdifferentiable (by simp) x).hasMFDerivAt
  have h2 : ∀ u, dY (ψ.trans Γ) x u = dY Γ x (mfderiv 𝓜 𝓜 (Subtype.val : A.regOpens → M) x u) := fun u =>
    congrArg (fun Λ : TangentSpace 𝓜 x →L[ℝ] ℝ × 𝔼 => Λ u) h1.mfderiv
  rw [regMetric, adsMetric_val (hψA.trans hΓ) hx', h2, h2]; rfl

/-- **`(M*, g₀)` is stably causal if and only if `(M, g₀)` has a time function**, for all cone angles. -/
theorem regMetric_isStablyCausal_iff [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) (hs : IsAdsSmooth A) :
    (regMetric A hs).IsStablyCausal ↔ ∃ T : M → ℝ, IsTimeFunctionFor A T :=
  (isStablyCausal_iff _ _).trans ((timeFunction_tfae hA).out 2 1)

end Metric

/-- **The second sentence of the lemma** (l.2425–2426), with the metric: `(M, g₀)` has a smooth time function if and only if
`(M*, g₀)` has a time function, `V` being a time orientation of `g₀` on `M*`, future in the charts. All cone angles. -/
theorem exists_smoothTimeFunction_iff_regMetric [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    letI := smoothStructure hA
    haveI := isManifold hA
    ∀ V : ∀ x : A.regOpens, TangentSpace 𝓜 x, IsFutureField (A.restrictOpens A.regOpens) V →
      (Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 A.regOpens)) →
      ((∃ T : M → ℝ, TimeSmoothLines.IsSmoothTimeFunctionOn hA T) ↔
        ∃ T : A.regOpens → ℝ, (regMetric A (isAdsSmooth_smoothStructure hA)).IsTimeFunction V T) := by
  letI := smoothStructure hA
  haveI := isManifold hA
  intro V hV hVc
  haveI : LocallyCompactSpace A.regOpens := ChartedSpace.locallyCompactSpace (ℝ × ℂ) A.regOpens
  rw [TimeSmoothLines.exists_isSmoothTimeFunctionOn_iff_reg hA]
  exact exists_congr fun T => isTimeFunctionFor_iff hV hVc

/-- **The two smooth structures of `M*`**, the one induced by `GX.ParticleAtlas.smoothStructure hA` on `M` and
`GX.ParticleAtlas.smoothStructure` of `M*` itself, are those of the charts to `ũAdS₃`; so `adsMetric_indep` applies: they are the
same, with the same metric `g₀`. -/
theorem isAdsSmooth_regOpens (hA : A.IsParticleStructure) :
    (letI := smoothStructure hA; IsAdsSmooth (A.restrictOpens A.regOpens)) ∧
      letI := smoothStructure (hA.restrictOpens (U := A.regOpens)); IsAdsSmooth (A.restrictOpens A.regOpens) :=
  ⟨letI := smoothStructure hA; (isAdsSmooth_smoothStructure hA).restrictOpens _, isAdsSmooth_smoothStructure _⟩

end Regular

/-! ## 9. The lemma: `(M, g₀)` and `(M*, g₀)`, every cone angle -/

section Row

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- The charts to `ũAdS₃` are smooth for the structures of `GX.ExponentAtlas`, whatever the exponent of `ζ` at the lines. -/
theorem isAdsSmooth_smoothStructureB (β : Exponent) (hA : A.IsParticleStructure) :
    letI := smoothStructureB β hA
    IsAdsSmooth A := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  exact isAdsSmooth_of_atlas fun Γ hΓ => IsManifold.subset_maximalAtlas (trans_adsHomeo_memB hΓ)

/-- **`g₀` restricted to `M*`**, for the smooth structure of exponent `β` on `M`: a `C^∞` Lorentzian metric on `M*`. -/
def restrictedMetric (β : Exponent) (hA : A.IsParticleStructure) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    LorentzMetric 𝓜 A.regOpens :=
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  regMetric A (isAdsSmooth_smoothStructureB β hA)

/-- **It is the restriction of the singular `g₀`**: a vector of `M*` is causal for this metric if and only if it is, in `M`, one of
the causal vectors of `g₀` by which `g₀ ≺ g` is defined on `M` (`GX.SingularDomination.IsCausalVec`). -/
theorem isCausal_iff_isCausalVec (β : Exponent) (hA : A.IsParticleStructure) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    ∀ (x : A.regOpens) (v : TangentSpace 𝓜 x), (restrictedMetric β hA).IsCausal v ↔
      SingularDomination.IsCausalVec β A (x : M) (mfderiv 𝓜 𝓜 (Subtype.val : A.regOpens → M) x v) := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  intro x v
  have hs := isAdsSmooth_smoothStructureB β hA
  obtain ⟨Γ, hx, -, hΓ⟩ := exists_isIso_adsCover (A := A) (x := (x : M)) x.2
  rw [restrictedMetric, LorentzMetric.IsCausal, regMetric_val hΓ hx, adsForm_nonpos_iff, ← map_neg, SingularDomination.IsCausalVec,
    SingularDomination.isFutureVec_iff_ads rfl hΓ hx, SingularDomination.isFutureVec_iff_ads rfl hΓ hx]
  refine and_congr (not_congr ?_) Iff.rfl
  have hinj : Function.Injective (mfderiv 𝓜 𝓜 (Subtype.val : A.regOpens → M) x) := by
    intro a b h
    by_contra hab
    obtain ⟨t, ht, hp⟩ := (regMetric A hs).signature x
    have h0 : ∀ w, (regMetric A hs).val x w (a - b) = 0 := fun w => by
      rw [regMetric_val hΓ hx, map_sub, h, sub_self, map_zero]; simp [adsForm]
    exact absurd (hp (a - b) (h0 t) (sub_ne_zero.2 hab)) (by rw [h0]; exact lt_irrefl _)
  exact (map_eq_zero_iff _ hinj).symm

/-- `bbslem:singstable` (l.2424–2426), every cone angle. `M` is a Hausdorff, second countable singular AdS spacetime whose
singularities are massive particles, with the smooth structure of exponent `β`, `β > 1` at the cone angles of `M`; `ofRecord` always
is (`bbslem_singstable_ofRecord`).
(1) `g₀` is stably causal on `M`, the lines included, if and only if its restriction to `M*` is.
(2) `(M, g₀)` has a `C^∞` time function if and only if `(M*, g₀)` has a time function.
(3) The time functions of `M*` in (2), for the causal curves of record, are those of the metric, for each of its time orientations
that are future in the charts. -/
theorem bbslem_singstable [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    (SingularDomination.IsStablyCausalFor β hA ↔ (restrictedMetric β hA).IsStablyCausal) ∧
      ((∃ T : M → ℝ, IsTimeFunctionFor A T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
        ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T) ∧
      ∀ V : ∀ x : A.regOpens, TangentSpace 𝓜 x, IsFutureField (A.restrictOpens A.regOpens) V →
        (Continuous fun x => (⟨x, V x⟩ : TangentBundle 𝓜 A.regOpens)) → ∀ T : A.regOpens → ℝ,
          IsTimeFunctionFor (A.restrictOpens A.regOpens) T ↔ (restrictedMetric β hA).IsTimeFunction V T := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI : LocallyCompactSpace A.regOpens := ChartedSpace.locallyCompactSpace (ℝ × ℂ) A.regOpens
  have hs := isAdsSmooth_smoothStructureB β hA
  refine ⟨(SingularDomination.isStablyCausalFor_iff β hA hb).1.trans (regMetric_isStablyCausal_iff hA hs).symm, ?_,
    fun V hV hVc T => isTimeFunctionFor_iff (hs := hs.restrictOpens A.regOpens) (h0 := sing_regOpens A) hV hVc⟩
  have h1 : (∃ T : M → ℝ, IsTimeFunctionFor A T) ↔ ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T :=
    (timeFunction_tfae hA).out 1 2
  refine Iff.trans ⟨fun ⟨T, h, _⟩ => ⟨T, h⟩, fun h => ?_⟩ h1
  obtain ⟨S, hS⟩ := (TimeSmoothLines.exists_isSmoothTimeFunctionOn_iff hA).2 h
  exact ⟨S, hS.isTimeFunctionFor, hS.contMDiffB β⟩

/-- **« Therefore »** (l.2425): the second sentence from the first one, for the same `β`. The first sentence is the hypothesis; the proof uses
besides the theorem of l.2394–2398, on `M*` (`bbsthm_stabletime`) and on `M` (l.2413, `isStablyCausalFor_iff`), and, for the causal curves
of record of `M*`, that the metric has a time orientation future in the charts (`exists_isFutureField`) and that their time functions are
those of the metric (`isTimeFunctionFor_iff`), and nothing else of substance. These are cited as they stand; the proof of
`isStablyCausalFor_iff` in this library itself passes through `M*`. The conclusion is clause (2) of
`bbslem_singstable`, and the same with the metric, for every time orientation `V` of it. -/
theorem bbslem_singstable_therefore [T2Space M] [SecondCountableTopology M] (β : Exponent) (hA : A.IsParticleStructure)
    (hb : IsDegenerate β A) :
    letI := smoothStructureB β hA
    haveI := isManifoldB β hA
    (SingularDomination.IsStablyCausalFor β hA ↔ (restrictedMetric β hA).IsStablyCausal) →
      ((∃ T : M → ℝ, IsTimeFunctionFor A T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
        ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T) ∧
      ∀ V : ∀ x : A.regOpens, TangentSpace 𝓜 x, (restrictedMetric β hA).IsTimeOrientation V →
        ((∃ T : M → ℝ, IsTimeFunctionFor A T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
          ∃ T : A.regOpens → ℝ, (restrictedMetric β hA).IsTimeFunction V T) := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  haveI : LocallyCompactSpace A.regOpens := ChartedSpace.locallyCompactSpace (ℝ × ℂ) A.regOpens
  intro h
  have key : ∀ V : ∀ x : A.regOpens, TangentSpace 𝓜 x, (restrictedMetric β hA).IsTimeOrientation V →
      ((∃ T : M → ℝ, IsTimeFunctionFor A T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
        ∃ T : A.regOpens → ℝ, (restrictedMetric β hA).IsTimeFunction V T) := by
    intro V hV
    have h1 := SingularDomination.isStablyCausalFor_iff β hA hb
    rw [← (LorentzMetric.bbsthm_stabletime hV).1, ← h, h1.1]
    exact ⟨fun ⟨T, hT, _⟩ => ⟨T, hT⟩, fun hT => (h1.2 hT).imp fun S hS => ⟨hS.1.isTimeFunctionFor, hS.2.1⟩⟩
  refine ⟨?_, key⟩
  have hs := (isAdsSmooth_smoothStructureB β hA).restrictOpens A.regOpens
  obtain ⟨V, hVs, hV⟩ := exists_isFutureField hs (sing_regOpens A)
  exact (key V (hV.isTimeOrientation (hs := hs) (h0 := sing_regOpens A) hVs.continuous)).trans
    (exists_congr fun T => (isTimeFunctionFor_iff (hs := hs) (h0 := sing_regOpens A) hV hVs.continuous).symm)

/-- **The lemma for the exponent of record**, without a condition on the cone angles. -/
theorem bbslem_singstable_ofRecord [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) :
    letI := smoothStructureB ofRecord hA
    haveI := isManifoldB ofRecord hA
    (SingularDomination.IsStablyCausalFor ofRecord hA ↔ (restrictedMetric ofRecord hA).IsStablyCausal) ∧
      ((∃ T : M → ℝ, IsTimeFunctionFor A T ∧ ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T) ↔
        ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T) := by
  have h := bbslem_singstable ofRecord hA (isDegenerate_ofRecord A)
  exact ⟨h.1, h.2.1⟩

end Row

/-! ## 10. Instances -/

section Instances

open HypPlaneCone in
/-- **Instance**, all the hypotheses at once, any cone angle `θ > 0`: `M` is `ℝ × HypPlaneCone θ` without one point of its particle, not
globally hyperbolic. It has a line, `M*` is not empty, and the metric `g₀` of `M*` is stably causal. -/
theorem regMetric_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (TimeAcrossLines.punctured θ)
    T2Space (TimeAcrossLines.punctured θ) ∧ SecondCountableTopology (TimeAcrossLines.punctured θ) ∧ A.sing.Nonempty ∧ Nonempty A.regOpens ∧
      (∀ C : Causal.Causality (TimeAcrossLines.punctured θ), ¬ A.IsGloballyHyperbolicFor C) ∧
      ∃ hA : A.IsParticleStructure,
        letI := smoothStructure hA
        haveI := isManifold hA
        (regMetric A (isAdsSmooth_smoothStructure hA)).IsStablyCausal := by
  intro A
  obtain ⟨h1, h2, hA, h3, h4, -, T, hT⟩ := exists_smoothTimeFunctionFor_instance θ
  have hO : ((0, offApex θ) : ℝ × HypPlaneCone θ) ∈ TimeAcrossLines.punctured θ := fun e => by simpa using congrArg Prod.fst e
  refine ⟨h1, h2, h3, ⟨⟨⟨_, hO⟩, fun h => offApex_ne_apex θ h.2⟩⟩, h4, hA, ?_⟩
  letI := smoothStructure hA
  haveI := isManifold hA
  exact (regMetric_isStablyCausal_iff hA _).2 ⟨T, hT.isTimeFunctionFor⟩

/-- **The two sides can be false**: on `AdS₃` itself, the quadric, which has no line, `g₀` is not stably causal. -/
theorem adsQuadric_isStablyCausal_false : ∃ hA : GX.AcausalSlice.adsQuadricStructure.IsParticleStructure,
    letI := smoothStructure hA
    haveI := isManifold hA
    ¬ (regMetric GX.AcausalSlice.adsQuadricStructure (isAdsSmooth_smoothStructure hA)).IsStablyCausal := by
  obtain ⟨h1, h2, hA, h3, -⟩ := adsQuadric_no_timeFunction
  refine ⟨hA, ?_⟩
  letI := smoothStructure hA
  haveI := isManifold hA
  exact fun h => h3 ((regMetric_isStablyCausal_iff hA _).1 h)

open HypPlaneCone in
/-- **Instance of the lemma**, any cone angle `θ > 0`, `2π` and more included: the same `M`, with its line; both sides of (1) hold, and
both sides of (2). -/
theorem bbslem_singstable_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (TimeAcrossLines.punctured θ)
    A.sing.Nonempty ∧ Nonempty A.regOpens ∧ ∃ hA : A.IsParticleStructure, SingularDomination.IsStablyCausalFor ofRecord hA ∧
      (letI := smoothStructureB ofRecord hA
       haveI := isManifoldB ofRecord hA
       (restrictedMetric ofRecord hA).IsStablyCausal) ∧
      ∃ T : A.regOpens → ℝ, IsTimeFunctionFor (A.restrictOpens A.regOpens) T := by
  intro A
  obtain ⟨h1, h2, hA, h3, -, -, T, hT⟩ := exists_smoothTimeFunctionFor_instance θ
  obtain ⟨-, -, -, h4, -⟩ := regMetric_instance θ
  letI := smoothStructureB ofRecord hA
  haveI := isManifoldB ofRecord hA
  have h5 := (regMetric_isStablyCausal_iff hA (isAdsSmooth_smoothStructureB ofRecord hA)).2 ⟨T, hT.isTimeFunctionFor⟩
  exact ⟨h3, h4, hA, (bbslem_singstable_ofRecord hA).1.2 h5, h5, _, hT.isTimeFunctionFor.reg hA⟩

open HypPlaneCone in
/-- **The condition on `β` cannot be dropped**: for a cone angle `θ > 2π` and the exponent of l.2299, on the same `M`, the restriction of `g₀`
to `M*` is stably causal and `g₀` is not. -/
theorem printed_exponent_instance (θ : ℝ) [Fact (0 < θ)] (hθ : 2 * Real.pi < θ) :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (TimeAcrossLines.punctured θ)
    ∃ hA : A.IsParticleStructure, ¬ SingularDomination.IsStablyCausalFor printed hA ∧
      letI := smoothStructureB printed hA
      haveI := isManifoldB printed hA
      (restrictedMetric printed hA).IsStablyCausal := by
  intro A
  obtain ⟨h1, h2, -⟩ := exists_smoothTimeFunctionFor_instance θ
  obtain ⟨hA, hT, -, hn⟩ := SingularDomination.largeAngle_instance θ hθ
  letI := smoothStructureB printed hA
  haveI := isManifoldB printed hA
  exact ⟨hA, hn, (regMetric_isStablyCausal_iff hA (isAdsSmooth_smoothStructureB printed hA)).2 hT⟩

end Instances

end GX.RegularMetric
