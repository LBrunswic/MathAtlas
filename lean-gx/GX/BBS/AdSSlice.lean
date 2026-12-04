import GX.BBS.AdSCoverStatic
import GX.BBS.AdSCoverCausality
import GX.BBS.Achronal

/-!
# The slices `θ = c` of `ũAdS₃` are space-like surfaces of `adsCoverStructure`, acausal for FutPast's curves

Target `T-bbs-ads-slice-spacelike` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214,
DEC-257; route `papers/bbs/NOTES-3+1.md` N21 § 2, N22 § 1). No ledger label: research, nothing is
marked. Source of the notions: `papers/bbs/legacy/labeled/colI_v1.tex`, l.2315–2370 (§ 6.2, through
the strict `GX.BBS.Achronal`). Imports the strict `GX.BBS.AdSCoverStatic` (with
`GX.BBS.AdSCoverFutures`: the spherical distance `adsSphDist` and its monotonicity along causal
curves), `GX.BBS.AdSCoverCausality` (`adsCoverStructure`, its curves of record) and
`GX.BBS.Achronal`. No `Causal.*` import (DEC-33). 0 `sorry`, standard axioms only.

## Main declarations

* **Every slice, not only `θ = 0`** (generalisation, DEC-214): `GX.adsSlice c = {z | z.angle = c}`.
* **Acausal** — `GX.adsCoverStructure_isAcausal_adsSlice`: no non-trivial causal curve of record
  joins two points of the slice. Along such a curve `θ` is monotone, so constant `= c` on `[0, 1]`;
  `θ − d(Y_{γ 0}, Y)` is non-decreasing (`monotoneOn_angle_sub_adsSphDist`), so
  `d(Y_{γ 0}, Y_{γ s}) = 0` and `γ s = γ 0` (`AdSHemi.adsSphDist_eq_zero_iff`).
* **Edgeless** — `GX.adsCoverStructure_isEdgeless_adsSlice`, with `U = univ`: `θ` increases strictly
  along time-like curves (`angle_lt_of_isCausalCurve_klt`), so a causal curve from `I⁻(x)` to
  `I⁺(x)` starts below `c` and ends above it; the intermediate value theorem.
* **`C¹` space-like in every chart of the maximal atlas** —
  `GX.adsCoverStructure_isSpacelikeC1_adsSlice`: near `x` a chart `e` of the maximal atlas is
  `g⁻¹ • π` (`maximalAtlas_adsCover`), so `f = g⁻¹ ∘ π(c, ·)` on `D = {u | (c, u) ∈ V}` parametrises
  `e(S ∩ V)`, with inverse `q ↦ (g q)_y`. The differential of `u ↦ π(c, u)` is
  `GX.adsSliceDeriv c u : v ↦ (a cos c, a sin c, v)`, `a = ⟨u, v⟩/√(1 + |u|²)`
  (`GX.hasFDerivAt_adsCoverMap_mk`); it is `kPolar`-orthogonal to `π(c, u)`
  (`GX.kPolar_adsSliceDeriv`), and its `kMetric (−1)` is `|v|² − ⟨u, v⟩²/(1 + |u|²) > 0` for `v ≠ 0`
  (`GX.kMetric_adsSliceDeriv_pos`, Cauchy–Schwarz). `g⁻¹ ∈ G₋₁` preserves `kMetric (−1)` on such
  vectors (the second clause of `kGroup`).
* **Assembly** — `GX.adsCoverStructure_isSpacelikeSurface_adsSlice` (closed, edgeless, locally
  acausal, `C¹` space-like), and the target's statement
  **`GX.adsCoverStructure_isSpacelikeSurface_isAcausal_slice_zero`** (`c = 0`, in the form
  `{z | z.angle = 0}` of `GX.Lorentz.StaticDomainCauchy` and `GX.BBS.ClosureAchronal`).
* **Instance** — `GX.mk_mem_adsSlice`: `mk c y` lies on the slice, which is non-empty
  (`GX.adsSlice_nonempty`).

## Hypothesis checklist

| roadmap / N22 § 1 | here |
|---|---|
| the slice `θ = 0` | ⚠ generalised: every slice `θ = c` |
| « space-like surface » | ✓ `SingularChartStructure.IsSpacelikeSurface` of record (DEC-257: closed, edgeless for `I^±_U`, locally acausal, `C¹` space-like in every chart) |
| « acausal for FutPast's curves » | ✓ `SingularChartStructure.IsAcausal` (`IsAchronalFor` the causal curves of record, `univ`) |
| the structure | ✓ `adsCoverStructure`, the maximal atlas of the pulled-back `(G₋₁, X₋₁)`-structure |

## SCOPE (disclosed)

* **(a)** Not here: that the slice is a Cauchy surface of any domain
  (`GX.Lorentz.StaticDomainCauchy` gives it for `adsStaticDomain`; `ũAdS₃` itself is not globally hyperbolic), nor the
  `IsCauchySurfaceFor` record of a restriction (T-bbs-ads-cauchy-record).
* **(b)** The edge condition holds with `U = univ` at every point, the strongest form.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
noncomputable section

open Set Filter Topology

namespace GX

open AdSCover

/-- **The slice `θ = c` of `ũAdS₃`.** -/
def adsSlice (c : ℝ) : Set (AdSCover 2) := {z | z.angle = c}

/-- **Instance**: `mk c y` lies on the slice `θ = c`. -/
theorem mk_mem_adsSlice (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    (mk c y : AdSCover 2) ∈ adsSlice c :=
  rfl

theorem adsSlice_nonempty (c : ℝ) : (adsSlice c).Nonempty := ⟨mk c 0, mk_mem_adsSlice c 0⟩

theorem isClosed_adsSlice (c : ℝ) : IsClosed (adsSlice c) :=
  isClosed_eq continuous_angle continuous_const

/-- **The slice `θ = c` is acausal** for FutPast's causal curves: along a causal curve with both
ends at `θ = c`, `θ` is constant (monotone) and `θ − d(Y_{γ 0}, Y)` is non-decreasing, so
`d(Y_{γ 0}, Y_{γ s}) = 0` and the curve is constant. -/
theorem adsCoverStructure_isAcausal_adsSlice (c : ℝ) :
    adsCoverStructure.IsAcausal (adsSlice c) := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  have hc := (adsCoverStructure_isCurve_iff (isKInvariant_kle (-1))).1 hγ
  have hm := monotoneOn_angle_of_isCausalCurve hc
  have h0' : (γ 0).angle = c := h0
  have h1' : (γ 1).angle = c := h1
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha : (γ 0).angle ≤ (γ s).angle := hm hI0 hs hs.1
  have hb : (γ s).angle ≤ (γ 1).angle := hm hs hI1 hs.2
  have hd := monotoneOn_angle_sub_adsSphDist (γ 0) hc hI0 hs hs.1
  simp only [adsSphDist_self] at hd
  have hD : adsSphDist (γ 0) (γ s) = 0 :=
    le_antisymm (by linarith) (adsSphDist_nonneg _ _)
  have hsp : (γ 0).space = (γ s).space :=
    (AdSHemi.adsSphDist_eq_zero_iff _ _).1 hD
  exact hne (ext_iff'.2 ⟨by linarith, hsp.symm⟩)

/-- **The slice `θ = c` is edgeless**: a causal curve from `I⁻(x)` to `I⁺(x)` starts below `θ = c`
and ends above it (`θ` increases strictly along time-like curves), so it crosses the slice. -/
theorem adsCoverStructure_isEdgeless_adsSlice (c : ℝ) :
    adsCoverStructure.IsEdgeless (adsSlice c) := by
  refine ⟨(adsCoverStructure_isAcausal_adsSlice c).isAchronal.isLocallyAchronal,
    fun x hx => ⟨univ, univ_mem, ?_⟩⟩
  rintro γ hγ - ⟨γ₀, hγ₀, -, e0, e1⟩ ⟨γ₁, hγ₁, -, f0, f1⟩
  have hx' : x.angle = c := hx
  have hc := (adsCoverStructure_isCurve_iff (isKInvariant_kle (-1))).1 hγ
  have hneg := angle_lt_of_isCausalCurve_klt
    ((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1 hγ₀)
  have hpos := angle_lt_of_isCausalCurve_klt
    ((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1 hγ₁)
  rw [e0, e1] at hneg
  rw [f0, f1] at hpos
  rw [hx'] at hneg hpos
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (f := fun t => (γ t).angle) zero_le_one
    (continuous_angle.comp_continuousOn hc.1) ⟨hneg.le, hpos.le⟩
  exact ⟨s, hs, hs0⟩

/-! ## The parametrisation `y ↦ π(c, y)` and its differential -/

/-- The differential of `adsRad` at `u`: `v ↦ ⟨u, v⟩ / adsRad u`. -/
theorem hasFDerivAt_adsRad {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (adsRad (d := d)) ((1 / (2 * adsRad u)) • (2 • innerSL ℝ u)) u := by
  have h := ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add 1).sqrt
    (by positivity : (1 : ℝ) + ‖u‖ ^ 2 ≠ 0)
  exact h

/-- **The differential of `y ↦ π(c, y)`** at `u`: `v ↦ (a cos c, a sin c, v)`, `a = ⟨u, v⟩ / r`. -/
def adsSliceDeriv (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] KAmb 2 :=
  (Real.cos c • ((1 / (2 * adsRad u)) • (2 • innerSL ℝ u))).prod
    ((Real.sin c • ((1 / (2 * adsRad u)) • (2 • innerSL ℝ u))).prod
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))

theorem adsSliceDeriv_apply (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    adsSliceDeriv c u v = (Real.cos c * (inner ℝ u v / adsRad u),
      (Real.sin c * (inner ℝ u v / adsRad u), v)) := by
  have hr := (adsRad_pos u).ne'
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp [adsSliceDeriv] <;> field_simp <;> simp

/-- **`y ↦ π(c, y)` has differential `adsSliceDeriv c u`.** -/
theorem hasFDerivAt_adsCoverMap_mk (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y => adsCoverMap (mk c y)) (adsSliceDeriv c u) u := by
  have hr := hasFDerivAt_adsRad u
  exact (hr.mul_const (Real.cos c)).prodMk ((hr.mul_const (Real.sin c)).prodMk (hasFDerivAt_id u))

theorem contDiff_adsCoverMap_mk (c : ℝ) :
    ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin 2) => adsCoverMap (mk c y) := by
  have hr : ContDiff ℝ 1 (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  show ContDiff ℝ 1 fun y => (adsRad y * Real.cos c, (adsRad y * Real.sin c, y))
  exact (hr.mul contDiff_const).prodMk ((hr.mul contDiff_const).prodMk contDiff_id)

/-- **The differential is tangent to the quadric**: `kPolar`-orthogonal to the base point. -/
theorem kPolar_adsSliceDeriv (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    kPolar (-1) (adsCoverMap (mk c u)) (adsSliceDeriv c u v) = 0 := by
  have hr := (adsRad_pos u).ne'
  rw [adsSliceDeriv_apply]
  simp only [kPolar, adsCoverMap, Causal.Flat.minkB, angle_mk, space_mk]
  field_simp
  linear_combination (inner ℝ u v) * Real.sin_sq_add_cos_sq c

/-- **The differential is space-like**: `kMetric (−1)` of `dπ(v)` is `|v|² − ⟨u, v⟩²/(1 + |u|²)`,
positive for `v ≠ 0` (Cauchy–Schwarz). -/
theorem kMetric_adsSliceDeriv_pos (c : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    0 < kMetric (-1) (adsSliceDeriv c u v) := by
  have hr := adsRad_pos u
  have hr2 := adsRad_sq u
  have hcs : inner ℝ u v ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have := abs_real_inner_le_norm u v
    rw [← mul_pow, ← sq_abs (inner ℝ u v)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hvpos : 0 < ‖v‖ ^ 2 := by positivity
  rw [adsSliceDeriv_apply]
  simp only [kMetric, Causal.Flat.minkQ]
  rw [show (Real.cos c * (inner ℝ u v / adsRad u)) ^ 2 / (-1 : ℝ) +
      (-(Real.sin c * (inner ℝ u v / adsRad u)) ^ 2 + ‖v‖ ^ 2) =
      ‖v‖ ^ 2 - inner ℝ u v ^ 2 / adsRad u ^ 2 by
    field_simp
    linear_combination (-(inner ℝ u v) ^ 2) * Real.sin_sq_add_cos_sq c]
  rw [sub_pos, div_lt_iff₀ (by positivity), hr2]
  nlinarith

/-- **The slice `θ = c` is a `C¹` embedded space-like surface in every chart of the maximal
atlas**: near `x`, a chart `e` is `g⁻¹ • π` (`maximalAtlas_adsCover`), so `f = g⁻¹ ∘ π(c, ·)` on
`D = {u | (c, u) ∈ V}` parametrises `e(S ∩ V)`; its differential is `g⁻¹ ∘ adsSliceDeriv`, and `g⁻¹`
preserves `kMetric (−1)` on vectors `kPolar`-orthogonal to the base point. -/
theorem adsCoverStructure_isSpacelikeC1_adsSlice (c : ℝ) :
    adsCoverStructure.IsSpacelikeC1 (adsSlice c ∩ adsCoverStructure.singᶜ) := by
  intro x _ e he hxe
  have he' : e ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact he
  obtain ⟨g, hg⟩ := he' x hxe
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.1 (hg.and (e.open_source.mem_nhds hxe))
  have hVe : ∀ y ∈ V, (e y : KAmb 2) =
      ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap y) := by
    intro y hy
    have h1 : adsCover y = g • e y := by simpa [chartAt_self_eq] using (hVsub hy).1
    have h2 := congrArg (fun q => g⁻¹ • q) h1
    simp only [inv_smul_smul] at h2
    exact (congrArg Subtype.val h2).symm
  set L : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap
    (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hL
  set f : EuclideanSpace ℝ (Fin 2) → KAmb 2 := fun u => L (adsCoverMap (mk c u)) with hf
  have hfd : ∀ u, HasFDerivAt f (L.comp (adsSliceDeriv c u)) u := fun u =>
    L.hasFDerivAt.comp u (hasFDerivAt_adsCoverMap_mk c u)
  have hmk : Continuous fun u : EuclideanSpace ℝ (Fin 2) => (mk c u : AdSCover 2) :=
    continuous_const.prodMk continuous_id
  refine ⟨V, hVo.mem_nhds hxV, fun y hy => (hVsub hy).2, {u | mk c u ∈ V}, hVo.preimage hmk, f,
    (L.contDiff.comp (contDiff_adsCoverMap_mk c)).contDiffOn, ?_, ?_, ?_⟩
  · -- the inverse `q ↦ (g q).2.2`
    have hcf : Continuous f := L.continuous.comp ((contDiff_adsCoverMap_mk c).continuous)
    have hinv : Function.LeftInverse
        (fun q : KAmb 2 => (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) q).2.2) f := by
      intro u
      have : ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2)) (L (adsCoverMap (mk c u))) = adsCoverMap (mk c u) := by
        rw [hL]
        show ((g * g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap (mk c u)) = _
        rw [mul_inv_cancel]; rfl
      simp only [hf, this]
      rfl
    exact (Function.LeftInverse.isEmbedding hinv
      (continuous_snd.comp (continuous_snd.comp
        (LinearMap.continuous_of_finiteDimensional ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) :
          KAmb 2 →ₗ[ℝ] KAmb 2)))) hcf).comp Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mk c u, ⟨⟨rfl, notMem_empty _⟩, hu⟩, by
        show (e (mk c u) : KAmb 2) = L (adsCoverMap (mk c u))
        rw [hVe _ hu]; rfl⟩
    · rintro ⟨y, ⟨⟨h0, -⟩, hy⟩, rfl⟩
      have h0' : y.angle = c := h0
      have hy' : mk c y.space = y := by rw [← h0']; rfl
      refine ⟨y.space, show mk c y.space ∈ V by rw [hy']; exact hy, ?_⟩
      show L (adsCoverMap (mk c y.space)) = _
      rw [hy']
      show _ = (e y : KAmb 2)
      rw [hVe y hy]; rfl
  · intro u _ v hv
    rw [(hfd u).fderiv, ContinuousLinearMap.comp_apply]
    have hmem : adsCoverMap (mk c u) ∈ kModel (-1) 2 := adsCoverMap_mem _
    have := (g⁻¹).2.2.1 _ hmem _ (kPolar_adsSliceDeriv c u v)
    rw [show L (adsSliceDeriv c u v) =
      ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsSliceDeriv c u v) from rfl, this]
    exact kMetric_adsSliceDeriv_pos c u hv

/-- **Every slice `θ = c` of `ũAdS₃` is a space-like surface** of `adsCoverStructure`: closed,
edgeless, locally acausal, and `C¹` space-like in every chart of the maximal atlas. -/
theorem adsCoverStructure_isSpacelikeSurface_adsSlice (c : ℝ) :
    adsCoverStructure.IsSpacelikeSurface (adsSlice c) :=
  ⟨isClosed_adsSlice c, adsCoverStructure_isEdgeless_adsSlice c,
    (adsCoverStructure_isAcausal_adsSlice c).isLocallyAcausal,
    adsCoverStructure_isSpacelikeC1_adsSlice c⟩

/-- **The target's statement**: the slice `θ = 0` of `ũAdS₃` is a space-like surface of
`adsCoverStructure` and acausal for FutPast's curves. -/
theorem adsCoverStructure_isSpacelikeSurface_isAcausal_slice_zero :
    adsCoverStructure.IsSpacelikeSurface {z : AdSCover 2 | z.angle = 0} ∧
      adsCoverStructure.IsAcausal {z : AdSCover 2 | z.angle = 0} :=
  ⟨adsCoverStructure_isSpacelikeSurface_adsSlice 0, adsCoverStructure_isAcausal_adsSlice 0⟩

end GX
