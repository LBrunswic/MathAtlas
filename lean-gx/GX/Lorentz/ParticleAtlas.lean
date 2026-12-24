import GX.Lorentz.ParticleChart
import GX.Lorentz.ParticleSplitting

/-!
# BBS § 6.1 and § 6.3, research: a singular AdS spacetime with particles is a `C^∞` manifold, in which the singular lines are `C^∞` curves; the printed coordinates centred at the points of a line of cone angle `< 2π` are not a `C²` atlas

Target `T-bbs-s6-particle-atlas` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2).
`l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. No label is marked: this is the smooth structure that
`bbsrem:stablecausal` and `bbslem:singstable` need. **0 `sorry`**, standard axioms only.

> Observe that all these local coordinates define a differentiable atlas on the topological manifold `M` for which the
> AdS metric on the regular part is smooth. (l.2312–2313)
> In section 6.1 we defined some differentiable atlas on the manifold `M`. For this differentiable structure, the null
> cones of `g₀` degenerate along singular lines to half-lines tangent to the "singular" line (which is perfectly smooth
> for the selected differentiable atlas). (l.2403–2406)

## Main declarations

`A` is a particle structure at κ = −1 on `M`, with any cone angles; `𝒫_θ = ℝ × H_θ` is `GX.SurgeryKey.particleStructure θ`,
of coordinates `(t, σ, φ)`: the static time, the distance to the line, the direction in `ℝ/θℤ`.
* **`smoothAtlas A`**: the charts `(t, y)` given by all the isometries of record onto an open part of `ũAdS₃`, and the charts
  `(t, ζ)`, `ζ = tan(σ/2)^{2π/θ} e^{2πiφ/θ}` (`zetaMap`, `zetaChart`), given by all the isometries of record onto an open
  part of a `𝒫_θ`, `θ > 0`. **`contDiffAt_change`**: two of them are `C^∞` compatible at every common point.
* **`smoothStructure hA : ChartedSpace (ℝ × ℂ) M`**, **`isManifold`**: `IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M`.
* **`isSmoothAt_iff`**, **`isSmoothOffLines_iff`**: `C^∞` off the lines in the library (`GX.TimeStep.IsSmoothAt`,
  `IsSmoothOffLines`) is `ContMDiffAt` at the regular points, `ContMDiffOn` on `M ∖ sing`.
* **At the lines.** `snd_eq_zero_iff`: a line is `{ζ = 0}` in the charts; `contMDiffAt_lineCurve`: it is a `C^∞` curve.
  `contMDiffAt_iff`, `contMDiffAt_line_iff`: `C^∞` in `M` is `C^∞` in one chart, any one. **`contMDiffAt_of_time`**: a `C^∞`
  function `u` of the time alone near `x` is `C^∞` across the line, with differential `u′ dt`;
  `contMDiffAt_of_lineTime`: the same for the time of any static chart about the line.
* `contMDiffAt_of_isIso`: the isometries of record are `C^∞`, at the lines too.
* **The change of charts at a line** (§ 1–2). **`exists_translation_rotation`**: two isometries of record `g`, `g′` of a
  neighbourhood of a point of a line into `𝒫_θ` satisfy, near it, `t′ = t + k`, `σ′ = σ`, `φ′ = φ + b`; `exists_affine`:
  `(t, ζ) ↦ (t + k, uζ)`, `|u| = 1`. `exists_rot_of_time`: an element of `G₋₁` that translates the time by `k` near one point
  is the rotation by `k` in the plane of the line and a rotation in the orthogonal plane.
* **The printed coordinates** (§ 5). `printedChart θ a`: those of l.2288–2305 centred at the point `(a, apex)` of the line,
  `(t, ζ = z^{2π/θ})`, a chart onto `{|t| + |z| < 1}`. `flatMap_conformal`, `printedMap_eq_flatMap`: the AdS metric is
  conformal to `−dt² + |dz|²`. `printedMap_slice`: on the slice of static time `a` they are `(0, ζ)`, the `ζ` of the atlas.
  **`printed_incompatible`**: for `θ < 2π` and `a ≠ b`, `|a − b| < π/2`, the change from the one at
  `a` to the one at `b` is not `C²` at the centre, and not differentiable if `θ ≤ π`. `printed_incompatible_of_isIso`: in `M`.
* **Instances**: `contMDiff_time`, `𝒫_θ`; `exists_smoothStructure_instance`, a Fuchsian spacetime, all hypotheses at once.

## The proof

By causality `t′ = t + k` and `σ′ = σ` near the point (`GX.ParticleSplitting.line_time`). Near one regular point the change is
one element of `G₋₁`; its two first rows are those of the rotation by `k`, since the `x₀`, `x₁` coordinates are
`cos t/cos σ`, `sin t/cos σ` and a linear form that vanishes on an open part of `X₋₁` is `0`; the form and the determinant
give the rest. So `φ′ − φ` is locally constant, and the regular part of a small neighbourhood is connected. No single
element of the group is followed around the line. Off the line `ζ` is a branch of a power of `tan(σ/2) e^{iφ}`, which is
`y/(1 + √(1 + |y|²))`. For the printed ones: on `t = 0`, `t′ − t′(0)` is at least `c |ζ|^{θ/π}`, and even in a real `ζ`.

## Hypothesis checklist

| the target | here |
|---|---|
| a particle structure at κ = −1 | ✓ any cone angles; `M` any topological space: Hausdorff and second countable are not used |
| the charts to `ũAdS₃` in the coordinates `(θ, y)` | ✓ all the isometries of record, `y ∈ ℝ²` read in `ℂ` |
| the charts into `𝒫_θ` in the coordinates `(t, ζ)` | ✓ all the isometries of record, not only those of `exists_particleChart` |
| pairwise `C^∞` compatible | ✓ `contDiffAt_change` |
| a `C^∞` manifold modelled on `ℝ × ℂ` | ✓ `isManifold` |
| the lines are embedded smooth curves | ✓ read as: `{ζ = 0}` in the charts, `contMDiffAt_lineCurve` |
| smooth off the lines iff `IsSmoothOffLines` | ✓ |

## SCOPE (disclosed)

* **(a) The modulus of `ζ`.** The atlas depends on `A` alone, and an isomorphism of record is a diffeomorphism. The
  modulus `tan(σ/2)^{2π/θ}` is the printed one on the slice through the centre of the printed coordinates
  (`printedMap_slice`); off this slice the printed one depends on the time and on the centre, and those of
  two centres are not compatible if `θ < 2π`. It is the only one, up to a constant factor, for which `ζ^{θ/2π}` is conformal on the hemisphere, by
  hand. Another modulus may give another maximal atlas: by hand,
  `ζ′ = σ^{2π/θ} e^{2πiφ/θ}` has the same changes of charts, and `ζ′ = ζ F(|ζ|^{θ/π})`, `F` `C^∞`, `F′(0) ≠ 0`, is not a `C^∞`
  function of `ζ` at `0` unless `θ ∈ 2πℤ`. The functions of `t` alone near the lines are `C^∞` for both. The structures with the modulus `tan(σ/2)^b`, `b > 0`, are in
  `GX/Lorentz/ExponentAtlas.lean`. That the two
  manifolds are diffeomorphic is not stated.
* **(b) Not a mathlib submanifold**: the lines are straight in the charts; no `IsSmoothEmbedding` is stated.
* **(c) The metric.** Nothing is said here on `g₀` at the lines, in the coordinates `ζ`, nor on « degenerate » (l.2404):
  `GX.SingularDomination.zeta_estimate`, `isFutureVec_iff_mem_closure` (`GX/Lorentz/SingularDomination.lean`).
  `tan(σ/2) e^{iφ}` is the conformal (stereographic) coordinate; only its formula is used.
* **(d) Angle `2π`.** A singular point of cone angle `2π` is kept singular: it has the chart `(t, ζ)`, and no chart to `ũAdS₃`.
* **(e) `printedChart`** has the domain `|t − a| + σ < π/2`, onto a part of the printed `D × ]−1, 1[`. For `θ ≥ 2π` nothing is
  claimed. « All these local coordinates » (l.2312) is read with every point of the line as a centre; those of one centre,
  restricted, are compatible with themselves.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict
imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff Manifold
open GX.SurgeryKey GX.SlicePush GX.SingularChartStructure GX.AdSCover GX.SphHemiCone
open GX.TimeStep GX.ParticleChart GX.ParticleSplitting GX.CauchySmoothing GX.SmoothGraph

namespace GX.ParticleAtlas

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The elements of `G₋₁` that translate the time of `ũAdS₃` -/

section Group

/-- A linear form of `ℝ × ℝ^{1,2}` is `0` if it is `0` on an open part of `X₋₁`, read in the coordinates. -/
theorem linear_eq_zero {ℓ : KAmb 2 →ₗ[ℝ] ℝ} {p₀ : ℝ × 𝔼} (h : ∀ᶠ p in 𝓝 p₀, ℓ (coverMap p) = 0) : ℓ = 0 := by
  set L : KAmb 2 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
  have hL : ∀ v, L v = ℓ v := fun _ => rfl
  have h1 : HasFDerivAt (fun p => L (coverMap p)) (L.comp (coverDeriv p₀)) p₀ :=
    L.hasFDerivAt.comp p₀ (contDiff_coverMap.differentiable infty_ne p₀).hasFDerivAt
  have h2 : L.comp (coverDeriv p₀) = 0 :=
    h1.unique ((hasFDerivAt_const (0 : ℝ) p₀).congr_of_eventuallyEq h)
  have h3 : ∀ v, ℓ (coverDeriv p₀ v) = 0 := fun v => by
    have := congrArg (fun K : ℝ × 𝔼 →L[ℝ] ℝ => K v) h2
    exact this
  have h4 := h.self_of_nhds
  obtain ⟨t, y⟩ := p₀
  have hR := adsRad_pos y
  have hR2 := adsRad_sq y
  have hcs := Real.sin_sq_add_cos_sq t
  refine LinearMap.ext fun v => ?_
  obtain ⟨a, b, w⟩ := v
  set c := adsRad y * (a * Real.cos t + b * Real.sin t) - inner ℝ y w with hc
  have e : ((a, (b, w)) : KAmb 2) = c • coverMap (t, y) +
      coverDeriv (t, y) ((-a * Real.sin t + b * Real.cos t) / adsRad y, w - c • y) := by
    rw [coverDeriv_apply]
    simp only [coverMap, adsCoverMap, angle_mk, space_mk, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]
    have hn : ‖y‖ ^ 2 = adsRad y ^ 2 - 1 := by linarith
    have hR' := hR.ne'
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [hn]
      field_simp
      rw [hc]
      linear_combination (-(a * adsRad y)) * hcs
    · simp only [hn]
      field_simp
      rw [hc]
      linear_combination (-(b * adsRad y)) * hcs
    · simp
  rw [e, map_add, map_smul, h3, h4]; simp

/-- The rotation of the `(x₀, t)`-plane. -/
def planeRot (k : ℝ) : KAmb 2 →ₗ[ℝ] KAmb 2 where
  toFun v := (Real.cos k * v.1 - Real.sin k * v.2.1, (Real.sin k * v.1 + Real.cos k * v.2.1, v.2.2))
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> ring

theorem planeRot_apply (k : ℝ) (v : KAmb 2) : planeRot k v =
    (Real.cos k * v.1 - Real.sin k * v.2.1, (Real.sin k * v.1 + Real.cos k * v.2.1, v.2.2)) := rfl

theorem det_planeRot_nonneg (k : ℝ) : 0 ≤ LinearMap.det (planeRot k) := by
  have h : planeRot k = planeRot (k / 2) ∘ₗ planeRot (k / 2) := by
    refine LinearMap.ext fun v => ?_
    have h1 : Real.cos k = Real.cos (k / 2) * Real.cos (k / 2) - Real.sin (k / 2) * Real.sin (k / 2) := by
      rw [← Real.cos_add]; ring_nf
    have h2 : Real.sin k = Real.sin (k / 2) * Real.cos (k / 2) + Real.cos (k / 2) * Real.sin (k / 2) := by
      rw [← Real.sin_add]; ring_nf
    simp only [LinearMap.comp_apply, planeRot_apply, h1, h2]
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp only <;> ring
  rw [h, LinearMap.det_comp]
  exact mul_self_nonneg _

/-- **An element of `G₋₁` which translates the time by `k` near one point is, on `ℝ × ℝ^{1,2}`, the
rotation by `k` of the plane of the line and a rotation of the plane orthogonal to it.** -/
theorem exists_rot_of_time {h : KAmb 2 ≃ₗ[ℝ] KAmb 2} (hh : h ∈ kGroup (-1) 2) {p₀ : ℝ × 𝔼} {k : ℝ}
    (h0 : ∀ᶠ p in 𝓝 p₀, (h (coverMap p)).1 = adsRad p.2 * Real.cos (p.1 + k))
    (h1 : ∀ᶠ p in 𝓝 p₀, (h (coverMap p)).2.1 = adsRad p.2 * Real.sin (p.1 + k)) :
    ∃ a : Circle, ∀ v : KAmb 2, h v = (Real.cos k * v.1 - Real.sin k * v.2.1,
      (Real.sin k * v.1 + Real.cos k * v.2.1, spaceRot a v.2.2)) := by
  -- the two first rows
  have r0 : ∀ v : KAmb 2, (h v).1 = Real.cos k * v.1 - Real.sin k * v.2.1 := by
    have := linear_eq_zero (p₀ := p₀) (ℓ := LinearMap.fst ℝ ℝ _ ∘ₗ (h : KAmb 2 →ₗ[ℝ] KAmb 2) -
      LinearMap.fst ℝ ℝ _ ∘ₗ planeRot k) (h0.mono fun p hp => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_coe,
          planeRot_apply, hp]
        simp only [coverMap, adsCoverMap, angle_mk, space_mk, Real.cos_add]
        ring)
    intro v
    have := congrArg (fun K : KAmb 2 →ₗ[ℝ] ℝ => K v) this
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearEquiv.coe_coe,
          planeRot_apply, LinearMap.zero_apply] at this
    linarith
  have r1 : ∀ v : KAmb 2, (h v).2.1 = Real.sin k * v.1 + Real.cos k * v.2.1 := by
    have := linear_eq_zero (p₀ := p₀) (ℓ := (LinearMap.fst ℝ ℝ _ ∘ₗ LinearMap.snd ℝ ℝ _) ∘ₗ
      (h : KAmb 2 →ₗ[ℝ] KAmb 2) - (LinearMap.fst ℝ ℝ _ ∘ₗ LinearMap.snd ℝ ℝ _) ∘ₗ planeRot k)
        (h1.mono fun p hp => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearEquiv.coe_coe, planeRot_apply, hp]
        simp only [coverMap, adsCoverMap, angle_mk, space_mk, Real.sin_add]
        ring)
    intro v
    have := congrArg (fun K : KAmb 2 →ₗ[ℝ] ℝ => K v) this
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      LinearEquiv.coe_coe, planeRot_apply, LinearMap.zero_apply] at this
    linarith
  -- the last row
  have r2 : ∀ v : KAmb 2, ‖(h v).2.2‖ = ‖v.2.2‖ := fun v => by
    have h2 := hh.1 v
    simp only [kForm, Causal.Flat.minkQ, r0, r1] at h2
    have h3 : ‖(h v).2.2‖ ^ 2 = ‖v.2.2‖ ^ 2 := by
      linear_combination -h2 + (v.1 ^ 2 + v.2.1 ^ 2) * Real.sin_sq_add_cos_sq k
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h3
  set B : 𝔼 →ₗ[ℝ] 𝔼 := (LinearMap.snd ℝ ℝ 𝔼 ∘ₗ LinearMap.snd ℝ ℝ _) ∘ₗ (h : KAmb 2 →ₗ[ℝ] KAmb 2) ∘ₗ
    (LinearMap.inr ℝ ℝ _ ∘ₗ LinearMap.inr ℝ ℝ 𝔼) with hB
  have hBa : ∀ y, B y = (h (0, (0, y))).2.2 := fun y => rfl
  have r3 : ∀ v : KAmb 2, (h v).2.2 = B v.2.2 := fun v => by
    have h4 := r2 (v - (0, (0, v.2.2)))
    rw [map_sub] at h4
    simp only [Prod.snd_sub, sub_self, norm_zero] at h4
    rw [hBa]; exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  set R : 𝔼 ≃ₗᵢ[ℝ] 𝔼 := LinearIsometry.toLinearIsometryEquiv ⟨B, fun y => r2 (0, (0, y))⟩ rfl with hR
  have hRa : ∀ y, R y = B y := fun _ => rfl
  -- the determinant
  have hd : (1 : ℝ) = LinearMap.det (planeRot k) * LinearMap.det (R.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) := by
    rw [← hh.2.2.1]
    have : (h : KAmb 2 →ₗ[ℝ] KAmb 2) = planeRot k ∘ₗ
        (LinearMap.id.prodMap (LinearMap.id.prodMap (R.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼))) := by
      refine LinearMap.ext fun v => Prod.ext (r0 v) (Prod.ext (r1 v) (r3 v))
    rw [this, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap, LinearMap.det_id,
      one_mul, one_mul]
  set e := Complex.orthonormalBasisOneI.repr with he
  set R' : ℂ ≃ₗᵢ[ℝ] ℂ := (e.trans R).trans e.symm with hR'
  have hRR : ∀ y, R y = e (R' (e.symm y)) := fun y => by simp [hR']
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex R'
  · refine ⟨a, fun v => Prod.ext (r0 v) (Prod.ext (r1 v) ?_)⟩
    show (h v).2.2 = spaceRot a v.2.2
    rw [r3, ← hRa, hRR, ha]; rfl
  · exfalso
    have h5 : LinearMap.det (R.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) = LinearMap.det (R'.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
      have h : (R'.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = (e.symm.toLinearEquiv : 𝔼 →ₗ[ℝ] ℂ) ∘ₗ
          (R.toLinearEquiv : 𝔼 →ₗ[ℝ] 𝔼) ∘ₗ (e.symm.toLinearEquiv.symm : ℂ →ₗ[ℝ] 𝔼) :=
        LinearMap.ext fun z => rfl
      rw [h, LinearMap.det_conj]
    have h6 : (R'.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
        (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by rw [ha]; exact LinearMap.ext fun z => rfl
    have h7 : LinearMap.det ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = 1 := det_rotation a
    have h8 : LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
    rw [h5, h6, LinearMap.det_comp, h7, h8] at hd
    linarith [det_planeRot_nonneg k]

end Group

/-! ## 2. Two charts into `𝒫_θ` at a point of a line differ by a translation and a rotation -/

section Change

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {θ : ℝ} [hθ : Fact (0 < θ)]
  {g g' : OpenPartialHomeomorph M (ParticleSpace θ)}

/-- Every chart into `𝒫_θ`, at a point of a line, is up to a constant a chart about the line whose time is
the coordinate of the line (`GX.ParticleSplitting.IsLineChart`). -/
theorem exists_isLineChart_of_isIso (hg : A.IsIso (particleStructure θ) g) {x : M} (hx : x ∈ g.source)
    (hxs : x ∈ A.sing) : ∃ (c : ℝ) (e : OpenPartialHomeomorph M (ParticleSpace θ)), x ∈ e.source ∧
      e.source ⊆ g.source ∧ (∀ y, e y = ((g y).1 + c, (g y).2)) ∧ IsLineChart A e apex (tanRad θ) 0 := by
  obtain ⟨L, _, C, hC, hθ', -⟩ := exists_elliptic_coneAngle (p := HS.pole 2)
    (minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus) hθ.out
  subst hθ'
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 :=
    hC ▸ minkQ_lt_zero_of_mem_hypPiece (b := true) HS.pole_mem_hypPlus
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp
  haveI := C.nonempty
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  set ls := P.lineStaticChart h hT with hls
  set x₀ : Susp (BiSusp L) := Δ.suspPt ((0, ⟨0, le_rfl, Real.pi_pos.le⟩), 0)
  have hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  have hx₀b : x₀ ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hx₀
  have hx₀e : ls x₀ = (0, apex) := by
    rw [hls, P.lineStaticChart_apply h hT hx₀b]
    exact P.lineStaticHomeo_of_mem_O h hT ⟨x₀, hx₀b⟩ hx₀
  have hgx : (g x).2 = apex := (mem_sing_iff_of_isIso hg hx).2 hxs
  set c := -(g x).1 with hc
  set e₀ := g.trans (SurgeryKey.timeShift C.coneAngle c).toOpenPartialHomeomorph with he₀
  have he₀a : ∀ y, e₀ y = ((g y).1 + c, (g y).2) := fun _ => rfl
  have he₀s : e₀.source = g.source := by
    rw [he₀, OpenPartialHomeomorph.trans_source]; simp
  have hO : IsOpen (e₀.source ∩ e₀ ⁻¹' ls.target) := e₀.isOpen_inter_preimage ls.open_target
  set e := e₀.restrOpen _ hO with he
  have hes : e.source = e₀.source ∩ e₀ ⁻¹' ls.target := by
    rw [he, OpenPartialHomeomorph.restrOpen_source, ← inter_assoc, inter_self]
  have hei : A.IsIso (particleStructure C.coneAngle) e :=
    (hg.trans (isIso_timeShift c)).restrOpen hO
  have hli := isIso_lineStaticChart P h hT
  refine ⟨c, e, ?_, fun y hy => ?_, he₀a, isStaticChart_of_isIso hei, fun y hy => mem_sing_iff_of_isIso hei hy,
    ⟨L, C, Δ, e.trans ls.symm, hei.trans hli.symm, hp⟩, fun y hy => ⟨?_, fun hys => ?_⟩⟩
  · rw [hes, he₀s]
    refine ⟨hx, ?_⟩
    show e₀ x ∈ ls.target
    rw [he₀a, hc, add_neg_cancel, hgx, ← hx₀e]; exact ls.map_source hx₀b
  · rw [hes, he₀s] at hy; exact hy.1
  · show y ∈ (e.trans ls.symm).source
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hy, (hes ▸ hy).2⟩
  · have ht : e y ∈ ls.target := (hes ▸ hy).2
    have h1 : ls.symm (e y) ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
      (hli.symm.1 _ ht).2 ((hei.1 y hy).2 hys)
    have hb : ls.symm (e y) ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := ls.map_target ht
    rw [Δ.kSuspStructure_sing_eq (-1)] at h1
    obtain ⟨u, hu⟩ := h1
    show _ = C.lineCoord (ls.symm (e y))
    have hz : (e y).1 = (ls (singLine L u)).1 := by rw [hu, ls.right_inv ht]
    rw [hz, ← hu]
    rw [← hu] at hb
    rw [C.lineCoord_singLine, hls, P.lineStaticChart_apply h hT hb,
      P.lineStaticHomeo_singLine h hT (hcos u hb) hb]

/-- **The time up to a constant, and the distance to the line, do not depend on the chart.** -/
theorem exists_time_rad (hA : A.IsParticleStructure) (hg : A.IsIso (particleStructure θ) g)
    (hg' : A.IsIso (particleStructure θ) g') {x : M} (hx : x ∈ g.source) (hx' : x ∈ g'.source)
    (hxs : x ∈ A.sing) :
    ∃ k : ℝ, ∀ᶠ y in 𝓝 x, (g' y).1 = (g y).1 + k ∧ rad (g' y).2 = rad (g y).2 := by
  obtain ⟨c, e, hxe, -, hea, he⟩ := exists_isLineChart_of_isIso hg hx hxs
  obtain ⟨c', e', hxe', -, hea', he'⟩ := exists_isLineChart_of_isIso hg' hx' hxs
  have hC := adsParticleCausality_toPrecausality A hA
  obtain ⟨k, hk⟩ := line_time he he' hC hxs hxe hxe'
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1
    (hk.and (Filter.Eventually.and (e.open_source.mem_nhds hxe) (e'.open_source.mem_nhds hxe')))
  have h1 := line_time_aux he he' hC hxs hxe (O := ⟨O, hOo⟩) (k := k) hxO (fun y hy => (hO y hy).2.2)
    fun y hy _ => (hO y hy).1
  have h2 := line_time_aux he' he hC hxs hxe' (O := ⟨O, hOo⟩) (k := -k) hxO (fun y hy => (hO y hy).2.1)
    fun y hy _ => by rw [(hO y hy).1]; ring
  refine ⟨k + c - c', ?_⟩
  filter_upwards [hk, h1, h2] with y k0 k1 k2
  simp only [hea, hea'] at k0 k1 k2
  refine ⟨by linarith, ?_⟩
  have k3 := abs_nonneg ((g' y).1 + c' - ((g y).1 + c) - k)
  have k4 := abs_nonneg ((g y).1 + c - ((g' y).1 + c') - -k)
  rw [rad, rad, dist_comm, dist_comm apex]
  linarith

theorem polarVec_ne_zero {σ φ : ℝ} (h0 : 0 < σ) (h1 : σ < Real.pi / 2) : polarVec σ φ ≠ 0 := by
  rw [← norm_pos_iff, norm_polarVec h0.le h1]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1

theorem exp_eq_of_polarVec {σ φ ψ : ℝ} (h0 : 0 < σ) (h1 : σ < Real.pi / 2)
    (h : polarVec σ φ = polarVec σ ψ) : Circle.exp φ = Circle.exp ψ := by
  have h2 := Complex.orthonormalBasisOneI.repr.injective h
  have h3 : ((Real.tan σ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1).ne'
  exact Subtype.ext (mul_left_cancel₀ h3 h2)

/-- **Near a regular point the direction changes by a constant**, if the time does and the distance to the
line does not change. -/
theorem exists_dir (hg : A.IsIso (particleStructure θ) g) (hg' : A.IsIso (particleStructure θ) g') {z : M}
    (hz : z ∈ g.source) (hz' : z ∈ g'.source) (hzs : z ∉ A.sing) {k : ℝ}
    (hk : ∀ᶠ y in 𝓝 z, (g' y).1 = (g y).1 + k ∧ rad (g' y).2 = rad (g y).2) :
    ∃ b : ℝ, ∀ᶠ y in 𝓝 z, SphHemiCone.dirOf (g' y).2 = SphHemiCone.dirOf (g y).2 + (b : AddCircle θ) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_mem_particleChart_source fun h => hzs ((hg.1 z hz).1 h)
  obtain ⟨φ₁, hφ₁⟩ := exists_mem_particleChart_source fun h => hzs ((hg'.1 z hz').1 h)
  set Γ := g.trans (particleChart θ φ₀) with hΓd
  set Γ' := g'.trans (particleChart θ φ₁) with hΓd'
  have hΓ : A.IsIso adsCoverStructure Γ := hg.trans (isIso_particleChart φ₀)
  have hΓ' : A.IsIso adsCoverStructure Γ' := hg'.trans (isIso_particleChart φ₁)
  have hzΓ : z ∈ Γ.source := by rw [hΓd, OpenPartialHomeomorph.trans_source]; exact ⟨hz, hφ₀⟩
  have hzΓ' : z ∈ Γ'.source := by rw [hΓd', OpenPartialHomeomorph.trans_source]; exact ⟨hz', hφ₁⟩
  have hΓa : ∀ y, Γ y = adsPolar (g y).1 (rad (g y).2) (secAngle φ₀ (g y).2) := fun y =>
    particleChart_apply φ₀ (g y)
  have hΓa' : ∀ y, Γ' y = adsPolar (g' y).1 (rad (g' y).2) (secAngle φ₁ (g' y).2) := fun y =>
    particleChart_apply φ₁ (g' y)
  -- one element of the group
  have hi := hΓ.symm.trans hΓ'
  have hw : Γ z ∈ (Γ.symm.trans Γ').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Γ.map_source hzΓ, by show Γ.symm (Γ z) ∈ Γ'.source; rwa [Γ.left_inv hzΓ]⟩
  have hwz : (Γ.symm.trans Γ') (Γ z) = Γ' z := by
    show Γ' (Γ.symm (Γ z)) = _; rw [Γ.left_inv hzΓ]
  obtain ⟨e₁, he₁, hxe₁, hc₁⟩ := exists_coverChart (Γ z)
  obtain ⟨e₂, he₂, hxe₂, hc₂⟩ := exists_coverChart (Γ' z)
  obtain ⟨h, hh⟩ := hi.2 _ hw (by simp) e₁ he₁ hxe₁ e₂ he₂ (by rw [hwz]; exact hxe₂)
  have hh' : ∀ᶠ p in 𝓝 (toC Γ z), adsCoverMap (Γ' (fromC Γ p)) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (coverMap p) := by
    filter_upwards [(tendsto_mk_coords (Γ z)).eventually hh] with p hp
    have hp' := congrArg Subtype.val hp
    exact (hc₂ _).symm.trans (hp'.trans (congrArg (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (hc₁ _)))
  have hct : Tendsto (fromC Γ) (𝓝 (toC Γ z)) (𝓝 z) := by
    have := continuousAt_fromC (mem_target_toC hzΓ)
    rwa [ContinuousAt, fromC_toC hzΓ] at this
  -- it translates the time
  have key : ∀ᶠ p in 𝓝 (toC Γ z), p.1 = (g (fromC Γ p)).1 ∧ (g' (fromC Γ p)).1 = p.1 + k ∧
      adsRad (Γ' (fromC Γ p)).space = adsRad p.2 := by
    filter_upwards [hct.eventually hk, (isOpen_target_coords Γ).mem_nhds (mem_target_toC hzΓ)] with p h1 h2
    have h3 : Γ (fromC Γ p) = mk p.1 p.2 := Γ.right_inv h2
    rw [hΓa] at h3
    have h4 : (g (fromC Γ p)).1 = p.1 := congrArg AdSCover.angle h3
    have h5 : polarVec (rad (g (fromC Γ p)).2) (secAngle φ₀ (g (fromC Γ p)).2) = p.2 := congrArg AdSCover.space h3
    refine ⟨h4.symm, by rw [h1.1, h4], ?_⟩
    rw [hΓa']
    show adsRad (polarVec _ _) = _
    rw [← h5, adsRad_polarVec (rad_nonneg _) (rad_lt _), adsRad_polarVec (rad_nonneg _) (rad_lt _), h1.2]
  obtain ⟨a, ha⟩ := exists_rot_of_time h.2 (p₀ := toC Γ z) (k := k)
    (by
      filter_upwards [hh', key] with p h1 h2
      rw [← h1]
      show adsRad (Γ' (fromC Γ p)).space * Real.cos (Γ' (fromC Γ p)).angle = _
      rw [h2.2.2, show (Γ' (fromC Γ p)).angle = (g' (fromC Γ p)).1 by rw [hΓa']; rfl, h2.2.1])
    (by
      filter_upwards [hh', key] with p h1 h2
      rw [← h1]
      show adsRad (Γ' (fromC Γ p)).space * Real.sin (Γ' (fromC Γ p)).angle = _
      rw [h2.2.2, show (Γ' (fromC Γ p)).angle = (g' (fromC Γ p)).1 by rw [hΓa']; rfl, h2.2.1])
  -- so it turns the directions by a constant
  obtain ⟨α, rfl⟩ := Circle.exp_surjective a
  have hsp : ∀ᶠ y in 𝓝 z, (Γ' y).space = spaceRot (Circle.exp α) (Γ y).space := by
    filter_upwards [(continuousAt_toC hzΓ).eventually hh', Γ.open_source.mem_nhds hzΓ] with y h1 h2
    rw [fromC_toC h2, ha] at h1
    exact congrArg (fun v : KAmb 2 => v.2.2) h1
  have hr : 0 < rad (g z).2 := (rad_nonneg _).lt_of_ne fun h =>
    hzs ((hg.1 z hz).1 (mem_particle_sing_iff.2 h.symm))
  have hrc : ∀ᶠ y in 𝓝 z, 0 < rad (g y).2 :=
    ((continuous_rad.comp continuous_snd).continuousAt.comp (g.continuousAt hz)).eventually (lt_mem_nhds hr)
  have hs₀ : ContinuousAt (fun y => secAngle φ₀ (g y).2 + α) z := by
    refine ContinuousAt.add ?_ continuousAt_const
    exact ContinuousAt.comp_of_eq (g := secAngle φ₀) (f := fun y => (g y).2)
      (continuousAt_secAngle (mem_particleChart_source.1 hφ₀)) (continuous_snd.continuousAt.comp (g.continuousAt hz)) rfl
  have hs₁ : ContinuousAt (fun y => secAngle φ₁ (g' y).2) z :=
    ContinuousAt.comp_of_eq (g := secAngle φ₁) (f := fun y => (g' y).2)
      (continuousAt_secAngle (mem_particleChart_source.1 hφ₁)) (continuous_snd.continuousAt.comp (g'.continuousAt hz')) rfl
  obtain ⟨b, hb⟩ := eventually_eq_add_of_coe_eq (p := 2 * Real.pi) (by positivity) hs₁ hs₀ (by
    filter_upwards [hsp, hrc, hk] with y h1 h2 h3
    have h4 : polarVec (rad (g y).2) (secAngle φ₁ (g' y).2) =
        polarVec (rad (g y).2) (secAngle φ₀ (g y).2 + α) := by
      rw [← spaceRot_polarVec, ← h3.2]
      have h5 : (Γ' y).space = polarVec (rad (g' y).2) (secAngle φ₁ (g' y).2) := by rw [hΓa']; rfl
      have h6 : (Γ y).space = polarVec (rad (g y).2) (secAngle φ₀ (g y).2) := by rw [hΓa]; rfl
      rw [← h5, h1, h6, h3.2]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_eq_of_polarVec h2 (rad_lt _) h4)
    rw [hm, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero])
  refine ⟨α + b, hb.mono fun y hy => ?_⟩
  rw [← coe_secAngle φ₁ (g' y).2, hy, ← coe_secAngle φ₀ (g y).2, ← AddCircle.coe_add, add_assoc]

/-- **Two charts into `𝒫_θ` at a point of a line differ, near this point, by a translation of the time and a
rotation about the line**: `t′ = t + k`, `σ′ = σ`, `φ′ = φ + b`. -/
theorem exists_translation_rotation (hA : A.IsParticleStructure) (hg : A.IsIso (particleStructure θ) g)
    (hg' : A.IsIso (particleStructure θ) g') {x : M} (hx : x ∈ g.source) (hx' : x ∈ g'.source)
    (hxs : x ∈ A.sing) : ∃ (k : ℝ) (b : AddCircle θ), ∀ᶠ y in 𝓝 x, (g' y).1 = (g y).1 + k ∧
      rad (g' y).2 = rad (g y).2 ∧ (y ∉ A.sing → SphHemiCone.dirOf (g' y).2 = SphHemiCone.dirOf (g y).2 + b) := by
  obtain ⟨k, hk⟩ := exists_time_rad hA hg hg' hx hx' hxs
  obtain ⟨V, hVU, hVo, hxV, hVc⟩ := hA.exists_isConnected_reg_nhds hxs (hk.eventually_nhds.and
    (Filter.Eventually.and (g.open_source.mem_nhds hx) (g'.open_source.mem_nhds hx')))
  obtain ⟨y₀, hy₀⟩ := hVc.nonempty
  refine ⟨k, SphHemiCone.dirOf (g' y₀).2 - SphHemiCone.dirOf (g y₀).2, ?_⟩
  filter_upwards [hVo.mem_nhds hxV, hk] with y hyV hyk
  refine ⟨hyk.1, hyk.2, fun hys => ?_⟩
  have := hVc.isPreconnected.induction₂ (fun a b => SphHemiCone.dirOf (g' b).2 - SphHemiCone.dirOf (g b).2 = SphHemiCone.dirOf (g' a).2 - SphHemiCone.dirOf (g a).2)
    (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hVU hz.1
      obtain ⟨b, hb⟩ := exists_dir hg hg' h2 h3 hz.2 h1
      refine mem_nhdsWithin_of_mem_nhds ?_
      filter_upwards [hb] with w hw
      rw [hw, hb.self_of_nhds]; abel)
    (fun _ _ _ _ _ _ h1 h2 => h2.trans h1) (fun _ _ _ _ h => h.symm) hy₀ ⟨hyV, hys⟩
  rw [← this]; abel

end Change

/-! ## 3. The coordinate `ζ` of the cone `H_θ` -/

section Zeta

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-- **The coordinate `ζ = tan(σ/2)^{2π/θ} e^{2πiφ/θ}` of `H_θ`**; `tan(σ/2) e^{iφ}` is the stereographic
coordinate of the hemisphere, which is conformal. -/
def zetaMap (θ : ℝ) (x : SphHemiCone θ) : ℂ :=
  ((Real.tan (rad x / 2) ^ (2 * Real.pi / θ) : ℝ) : ℂ) * (AddCircle.toCircle (SphHemiCone.dirOf x) : ℂ)

theorem exponent_pos : 0 < 2 * Real.pi / θ := div_pos (by positivity) hθ.out

theorem tan_half_mem {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) :
    0 ≤ Real.tan (σ / 2) ∧ Real.tan (σ / 2) < 1 ∧ (0 < σ → 0 < Real.tan (σ / 2)) := by
  refine ⟨Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith) (by linarith), ?_, fun h =>
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)⟩
  rw [← Real.tan_pi_div_four]
  exact Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos]) (by linarith)

omit hθ in
theorem norm_zetaMap (x : SphHemiCone θ) : ‖zetaMap θ x‖ = Real.tan (rad x / 2) ^ (2 * Real.pi / θ) := by
  rw [zetaMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact Real.rpow_nonneg (tan_half_mem (rad_nonneg x) (rad_lt x)).1 _

theorem norm_zetaMap_lt (x : SphHemiCone θ) : ‖zetaMap θ x‖ < 1 := by
  rw [norm_zetaMap]
  obtain ⟨h0, h1, -⟩ := tan_half_mem (rad_nonneg x) (rad_lt x)
  exact Real.rpow_lt_one h0 h1 exponent_pos

theorem zetaMap_eq_zero {x : SphHemiCone θ} : zetaMap θ x = 0 ↔ x = apex := by
  rw [← norm_eq_zero, norm_zetaMap, ← rad_eq_zero]
  obtain ⟨h0, h1, h2⟩ := tan_half_mem (rad_nonneg x) (rad_lt x)
  rw [Real.rpow_eq_zero h0 exponent_pos.ne']
  refine ⟨fun h => ?_, fun h => by rw [h, zero_div, Real.tan_zero]⟩
  by_contra h3
  exact (h2 ((rad_nonneg x).lt_of_ne (Ne.symm h3))).ne' h

theorem continuous_zetaMap : Continuous (zetaMap θ) := by
  have h1 : Continuous fun x : SphHemiCone θ => Real.tan (rad x / 2) ^ (2 * Real.pi / θ) := by
    refine Continuous.rpow_const (Real.continuousOn_tan_Ioo.comp_continuous (continuous_rad.div_const 2) fun x =>
      ⟨by linarith [rad_nonneg x, Real.pi_pos], by linarith [rad_lt x, Real.pi_pos]⟩) fun _ => Or.inr exponent_pos.le
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · exact (Complex.continuous_ofReal.comp h1).continuousAt.mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt.comp (continuousAt_dirOf hx))
  · have hz := zetaMap_eq_zero.2 (rad_eq_zero.1 hx.symm)
    rw [ContinuousAt, hz, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_zetaMap]
    have h2 := h1.tendsto x
    rwa [← norm_zetaMap, hz, norm_zero] at h2

/-- A change of the modulus alone. -/
def radial (f : ℝ → ℝ) (w : ℂ) : ℂ := ((f ‖w‖ / ‖w‖ : ℝ) : ℂ) * w

theorem norm_radial {f : ℝ → ℝ} {w : ℂ} (hw : w ≠ 0) (hf : 0 ≤ f ‖w‖) : ‖radial f w‖ = f ‖w‖ := by
  rw [radial, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hf (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]

/-- `(m/|w|) w` is continuous where `m` and `w` are, also where `w = 0` if `m = 0` there. -/
theorem continuousWithinAt_mod {X : Type*} [TopologicalSpace X] {s : Set X} {x : X} {m : X → ℝ} {w : X → ℂ}
    (hm : ContinuousWithinAt m s x) (hw : ContinuousWithinAt w s x) (h0 : w x = 0 → m x = 0) :
    ContinuousWithinAt (fun y => ((m y / ‖w y‖ : ℝ) : ℂ) * w y) s x := by
  rcases eq_or_ne (w x) 0 with hx | hx
  · rw [ContinuousWithinAt, hx, mul_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h2 := hm.tendsto.norm
    rw [h0 hx, norm_zero] at h2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun u => ?_) h2
    rcases eq_or_ne (w u) 0 with hu | hu
    · simp [hu]
    · rw [norm_mul, Complex.norm_real, norm_div, norm_norm, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  · exact (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt (hm.div hw.norm
      (norm_ne_zero_iff.2 hx))).mul hw

theorem continuousOn_radial {f : ℝ → ℝ} (h0 : f 0 = 0) {R : ℝ} (hf : ContinuousOn f (Ico 0 R)) :
    ContinuousOn (radial f) (ball 0 R) := fun w hw =>
  continuousWithinAt_mod (m := fun w : ℂ => f ‖w‖) (w := fun w => w)
    ((hf.comp continuous_norm.continuousOn fun w hw => ⟨norm_nonneg w, by simpa using hw⟩) w hw)
    continuousWithinAt_id fun h => by simp only [h, norm_zero, h0]

/-- `s ↦ tan(2 arctan s^{θ/2π})`: `tan σ` as a function of `|ζ|`. -/
def tanOfNorm (θ s : ℝ) : ℝ := Real.tan (2 * Real.arctan (s ^ (2 * Real.pi / θ)⁻¹))

theorem arctan_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) : 0 ≤ 2 * Real.arctan (s ^ (2 * Real.pi / θ)⁻¹) ∧
    2 * Real.arctan (s ^ (2 * Real.pi / θ)⁻¹) < Real.pi / 2 := by
  have h2 := Real.rpow_nonneg h0 (2 * Real.pi / θ)⁻¹
  have h3 := Real.rpow_lt_one h0 h1 (inv_pos.2 (exponent_pos (θ := θ)))
  have h4 := Real.arctan_strictMono h3
  rw [Real.arctan_one] at h4
  exact ⟨by linarith [Real.arctan_nonneg.2 h2], by linarith⟩

theorem continuousOn_tanOfNorm : ContinuousOn (tanOfNorm θ) (Ico 0 1) := by
  refine Real.continuousOn_tan_Ioo.comp ?_ fun s hs => ?_
  · exact (continuous_const.mul Real.continuous_arctan).comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ => Or.inr (inv_pos.2 (exponent_pos (θ := θ))).le)
  · obtain ⟨h1, h2⟩ := arctan_mem (θ := θ) hs.1 hs.2
    exact ⟨by linarith [Real.pi_pos], h2⟩

theorem tanOfNorm_zero : tanOfNorm θ 0 = 0 := by
  rw [tanOfNorm, Real.zero_rpow (inv_pos.2 (exponent_pos (θ := θ))).ne', Real.arctan_zero, mul_zero, Real.tan_zero]

/-- `tan σ e^{2πiφ/θ}` as a function of `ζ`. -/
theorem radial_zetaMap (x : SphHemiCone θ) : radial (tanOfNorm θ) (zetaMap θ x) = polarMap x := by
  rcases (rad_nonneg x).eq_or_lt with hx | hx
  · obtain rfl := rad_eq_zero.1 hx.symm
    rw [zetaMap_eq_zero.2 rfl, polarMap_apex]; simp [radial]
  · obtain ⟨h0, h1, h2⟩ := tan_half_mem (rad_nonneg x) (rad_lt x)
    have h3 := Real.rpow_pos_of_pos (h2 hx) (2 * Real.pi / θ)
    have h4 : tanOfNorm θ ‖zetaMap θ x‖ = Real.tan (rad x) := by
      rw [tanOfNorm, norm_zetaMap, Real.rpow_rpow_inv h0 exponent_pos.ne',
        Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [rad_lt x, Real.pi_pos])]
      congr 1; ring
    rw [radial, h4, norm_zetaMap, zetaMap, polarMap, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ h3.ne']

/-- **`ζ` is a homeomorphism of `H_θ` onto the open unit disk**, `ζ = 0` at the apex. -/
def zetaPH (θ : ℝ) [Fact (0 < θ)] : OpenPartialHomeomorph (SphHemiCone θ) ℂ where
  toFun := zetaMap θ
  invFun ζ := polarHomeo.symm (radial (tanOfNorm θ) ζ)
  source := univ
  target := ball 0 1
  map_source' x _ := by simpa using norm_zetaMap_lt x
  map_target' _ _ := trivial
  left_inv' x _ := by rw [radial_zetaMap, ← polarHomeo_apply, Homeomorph.symm_apply_apply]
  right_inv' ζ hζ := by
    have hζ1 : ‖ζ‖ < 1 := by simpa using hζ
    set x := (polarHomeo (α := θ)).symm (radial (tanOfNorm θ) ζ) with hx
    have hp : polarMap x = radial (tanOfNorm θ) ζ := by rw [← polarHomeo_apply, hx, Homeomorph.apply_symm_apply]
    rcases eq_or_ne ζ 0 with rfl | hne
    · refine zetaMap_eq_zero.2 ?_
      rw [← rad_eq_zero, rad_eq_arctan_norm_polarMap, hp]; simp [radial]
    have hn := norm_pos_iff.2 hne
    obtain ⟨h1, h2⟩ := arctan_mem (θ := θ) hn.le hζ1
    have h3 : 0 < Real.arctan (‖ζ‖ ^ (2 * Real.pi / θ)⁻¹) := Real.arctan_pos.2 (Real.rpow_pos_of_pos hn _)
    have ht : 0 < tanOfNorm θ ‖ζ‖ := Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) h2
    have hr : rad x = 2 * Real.arctan (‖ζ‖ ^ (2 * Real.pi / θ)⁻¹) := by
      rw [rad_eq_arctan_norm_polarMap, hp, norm_radial hne ht.le, tanOfNorm,
        Real.arctan_tan (by linarith [Real.pi_pos]) h2]
    have hd : ((AddCircle.toCircle (SphHemiCone.dirOf x) : Circle) : ℂ) = ((‖ζ‖ : ℝ) : ℂ)⁻¹ * ζ := by
      have h4 : ((Real.tan (rad x) : ℝ) : ℂ) ≠ 0 := by
        rw [hr]; exact Complex.ofReal_ne_zero.2 ht.ne'
      refine mul_left_cancel₀ h4 ?_
      have h5 : ((Real.tan (rad x) : ℝ) : ℂ) * (AddCircle.toCircle (SphHemiCone.dirOf x) : ℂ) = polarMap x := rfl
      rw [h5, hp, radial, hr, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; rfl
    show zetaMap θ x = ζ
    rw [zetaMap, hd, hr, mul_div_cancel_left₀ _ two_ne_zero, Real.tan_arctan,
      Real.rpow_inv_rpow hn.le exponent_pos.ne', ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hn.ne'), one_mul]
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := continuous_zetaMap.continuousOn
  continuousOn_invFun := polarHomeo.symm.continuous.comp_continuousOn
    (continuousOn_radial (tanOfNorm_zero (θ := θ)) continuousOn_tanOfNorm)

/-- **The coordinates `(t, ζ)` of `𝒫_θ`**, onto `ℝ ×` the open unit disk. -/
def zetaChart (θ : ℝ) [Fact (0 < θ)] : OpenPartialHomeomorph (ParticleSpace θ) (ℝ × ℂ) :=
  (OpenPartialHomeomorph.refl ℝ).prod (zetaPH θ)

theorem zetaChart_apply (z : ParticleSpace θ) : zetaChart θ z = (z.1, zetaMap θ z.2) := rfl

theorem zetaChart_source : (zetaChart θ).source = univ := by
  rw [zetaChart, OpenPartialHomeomorph.prod_source]; exact univ_prod_univ

theorem zetaChart_target : (zetaChart θ).target = univ ×ˢ ball (0 : ℂ) 1 := by
  rw [zetaChart, OpenPartialHomeomorph.prod_target]; rfl

/-! ### `ζ` off the apex -/

/-- `w ↦ w^c`, the branch about the direction `φ₀`. -/
def branch (c φ₀ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (c * Complex.log (w * Complex.exp (-(φ₀ * Complex.I))) + (c * φ₀ : ℝ) * Complex.I)

theorem branch_spec (c : ℝ) {φ₀ r s : ℝ} (hr : 0 < r) (hs : |s - φ₀| < Real.pi) :
    branch c φ₀ ((r : ℂ) * (Circle.exp s : ℂ)) = ((r ^ c : ℝ) : ℂ) * (Circle.exp (c * s) : ℂ) ∧
      ContDiffAt ℝ ∞ (branch c φ₀) ((r : ℂ) * (Circle.exp s : ℂ)) := by
  have e : (r : ℂ) * (Circle.exp s : ℂ) * Complex.exp (-(φ₀ * Complex.I)) =
      Complex.exp ((Real.log r : ℝ) + ((s - φ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [Circle.coe_exp, mul_assoc, ← Complex.exp_add, Complex.exp_add ((Real.log r : ℝ) : ℂ), ← Complex.ofReal_exp,
      Real.exp_log hr]
    congr 2; push_cast; ring
  have hl : Complex.log ((r : ℂ) * (Circle.exp s : ℂ) * Complex.exp (-(φ₀ * Complex.I))) =
      (Real.log r : ℝ) + ((s - φ₀ : ℝ) : ℂ) * Complex.I := by
    rw [e]
    refine Complex.log_exp ?_ ?_ <;> simp <;> linarith [(abs_lt.1 hs).1, (abs_lt.1 hs).2]
  constructor
  · rw [branch, hl, Real.rpow_def_of_pos hr, Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  · have hsl : (r : ℂ) * (Circle.exp s : ℂ) * Complex.exp (-(φ₀ * Complex.I)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff_arg, ← Complex.log_im, hl]
      refine ⟨?_, by rw [e]; exact Complex.exp_ne_zero _⟩
      simp; linarith [(abs_lt.1 hs).2]
    have h1 : ContDiffAt ℂ ∞ (branch c φ₀) ((r : ℂ) * (Circle.exp s : ℂ)) := by
      unfold branch
      refine Complex.contDiff_exp.contDiffAt.comp _ ((contDiffAt_const.mul ?_).add contDiffAt_const)
      exact ContDiffAt.comp (g := Complex.log) (f := fun w : ℂ => w * Complex.exp (-(φ₀ * Complex.I))) _
        (Complex.contDiffAt_log hsl) (contDiffAt_id.mul contDiffAt_const)
    exact h1.restrict_scalars ℝ

/-- The stereographic coordinate in terms of the gnomonic one. -/
def stereo (y : 𝔼) : ℂ := (((1 + adsRad y)⁻¹ : ℝ)) • Complex.orthonormalBasisOneI.repr.symm y

theorem contDiff_adsRad : ContDiff ℝ ∞ (adsRad (d := 2)) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity

theorem contDiff_stereo : ContDiff ℝ ∞ stereo :=
  ((contDiff_const.add contDiff_adsRad).inv fun y => (add_pos one_pos (adsRad_pos y)).ne').smul
    Complex.orthonormalBasisOneI.repr.symm.contDiff

theorem stereo_polarVec {σ s : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) :
    stereo (polarVec σ s) = ((Real.tan (σ / 2) : ℝ) : ℂ) * (Circle.exp s : ℂ) := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hh : 0 < Real.cos (σ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2 : (1 + 1 / Real.cos σ)⁻¹ * Real.tan σ = Real.tan (σ / 2) := by
    have e1 : Real.sin σ = 2 * Real.sin (σ / 2) * Real.cos (σ / 2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have e2 : Real.cos σ = 2 * Real.cos (σ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; ring
    have e3 : 1 + Real.cos σ ≠ 0 := by positivity
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, show (1 + 1 / Real.cos σ)⁻¹ * (Real.sin σ / Real.cos σ) =
      Real.sin σ / (1 + Real.cos σ) by field_simp; ring, e1, e2]
    field_simp; ring
  rw [stereo, adsRad_polarVec h0 h1, polarVec, LinearIsometryEquiv.symm_apply_apply, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, h2]

/-- The gnomonic coordinate in terms of the stereographic one. -/
def gnomo (w : ℂ) : 𝔼 := Complex.orthonormalBasisOneI.repr ((2 / (1 - ‖w‖ ^ 2) : ℝ) • w)

theorem contDiffAt_gnomo {w : ℂ} (hw : ‖w‖ < 1) : ContDiffAt ℝ ∞ gnomo w := by
  have h1 : 1 - ‖w‖ ^ 2 ≠ 0 := by have := norm_nonneg w; nlinarith
  exact Complex.orthonormalBasisOneI.repr.contDiff.contDiffAt.comp w
    ((contDiffAt_const.div (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) h1).smul contDiffAt_id)

theorem gnomo_apply {σ s : ℝ} (h0 : 0 ≤ σ) (h1 : σ < Real.pi / 2) :
    gnomo (((Real.tan (σ / 2) : ℝ) : ℂ) * (Circle.exp s : ℂ)) = polarVec σ s := by
  obtain ⟨h2, h3, -⟩ := tan_half_mem h0 h1
  rw [gnomo, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, polarVec,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  congr 4
  have : Real.tan σ = Real.tan (2 * (σ / 2)) := by congr 1; ring
  rw [this, Real.tan_two_mul]; ring

theorem zetaMap_eq (φ₀ : ℝ) (x : SphHemiCone θ) : zetaMap θ x =
    ((Real.tan (rad x / 2) ^ (2 * Real.pi / θ) : ℝ) : ℂ) * (Circle.exp (2 * Real.pi / θ * secAngle φ₀ x) : ℂ) := by
  rw [zetaMap, ← coe_secAngle φ₀ x, AddCircle.toCircle_apply_mk]

theorem abs_secAngle_sub {φ₀ : ℝ} {x : SphHemiCone θ} (hx : x ∈ sector θ φ₀ (width θ)) :
    |secAngle φ₀ x - φ₀| < width θ := by
  rw [secAngle, add_sub_cancel_left, ← norm_eq_abs_angRep]; exact hx.2

/-- **`(t, ζ)` is a `C^∞` system of coordinates off the line**: in each sector chart to `ũAdS₃` it is `C^∞`
in the coordinates `(t, y)`, and conversely. -/
theorem contDiffAt_zeta_sector (φ₀ : ℝ) {z : ParticleSpace θ} (hz : z ∈ (particleChart θ φ₀).source) :
    ContDiffAt ℝ ∞ (fun p : ℝ × 𝔼 => zetaChart θ ((particleChart θ φ₀).symm (mk p.1 p.2)))
        (coords (particleChart θ φ₀ z)) ∧
      ContDiffAt ℝ ∞ (fun q => coords (particleChart θ φ₀ ((zetaChart θ).symm q))) (zetaChart θ z) := by
  set Γ := particleChart θ φ₀ with hΓ
  set c := 2 * Real.pi / θ with hc
  have hc0 : 0 < c := exponent_pos
  have hsec := mem_particleChart_source.1 hz
  have hπ := Real.pi_pos
  have hcoord : ∀ w, coords (Γ w) = (w.1, polarVec (rad w.2) (secAngle φ₀ w.2)) := fun w => by
    rw [hΓ, particleChart_apply]; rfl
  have hstereo : ∀ w : ParticleSpace θ, stereo (coords (Γ w)).2 =
      ((Real.tan (rad w.2 / 2) : ℝ) : ℂ) * (Circle.exp (secAngle φ₀ w.2) : ℂ) := fun w => by
    rw [hcoord]; exact stereo_polarVec (rad_nonneg _) (rad_lt _)
  have hs1 : ∀ w ∈ Γ.source, |secAngle φ₀ w.2 - φ₀| < Real.pi := fun w hw => by
    have h1 := abs_secAngle_sub (mem_particleChart_source.1 hw)
    linarith [width_le_right (θ := θ)]
  have hs2 : ∀ w ∈ Γ.source, |c * secAngle φ₀ w.2 - c * φ₀| < Real.pi := fun w hw => by
    have h1 := abs_secAngle_sub (mem_particleChart_source.1 hw)
    rw [← mul_sub, abs_mul, abs_of_pos hc0]
    have h2 : |secAngle φ₀ w.2 - φ₀| < θ / 4 := h1.trans_le width_le_left
    calc c * |secAngle φ₀ w.2 - φ₀| < c * (θ / 4) := mul_lt_mul_of_pos_left h2 hc0
      _ = Real.pi / 2 := by rw [hc]; have := hθ.out.ne'; field_simp; ring
      _ < Real.pi := by linarith
  have hpos : ∀ w ∈ Γ.source, 0 < Real.tan (rad w.2 / 2) := fun w hw =>
    (tan_half_mem (rad_nonneg _) (rad_lt _)).2.2 (mem_particleChart_source.1 hw).1
  constructor
  · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × 𝔼 => (p.1, branch c φ₀ (stereo p.2))) (coords (Γ z)) := by
      refine contDiffAt_fst.prodMk (ContDiffAt.comp (g := branch c φ₀) _ ?_
        (contDiff_stereo.contDiffAt.comp _ contDiffAt_snd))
      rw [hstereo]; exact (branch_spec c (hpos z hz) (hs1 z hz)).2
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ p in 𝓝 (coords (Γ z)), (mk p.1 p.2 : AdSCover 2) ∈ Γ.target :=
      (tendsto_mk_coords _).eventually (Γ.open_target.mem_nhds (Γ.map_source hz))
    filter_upwards [h2] with p hp
    set w := Γ.symm (mk p.1 p.2) with hw
    have hws : w ∈ Γ.source := Γ.map_target hp
    have hwp : coords (Γ w) = p := by rw [hw, Γ.right_inv hp]; rfl
    show zetaChart θ w = _
    rw [← hwp, hstereo, (branch_spec c (hpos w hws) (hs1 w hws)).1, zetaChart_apply, zetaMap_eq φ₀, hcoord]
  · have hbr : ∀ w ∈ Γ.source, branch c⁻¹ (c * φ₀) (zetaChart θ w).2 =
        ((Real.tan (rad w.2 / 2) : ℝ) : ℂ) * (Circle.exp (secAngle φ₀ w.2) : ℂ) ∧
        ContDiffAt ℝ ∞ (branch c⁻¹ (c * φ₀)) (zetaChart θ w).2 := fun w hw => by
      rw [zetaChart_apply]
      simp only
      rw [zetaMap_eq φ₀]
      have h := branch_spec c⁻¹ (Real.rpow_pos_of_pos (hpos w hw) c) (hs2 w hw)
      rw [Real.rpow_rpow_inv (hpos w hw).le hc0.ne', inv_mul_cancel_left₀ hc0.ne'] at h
      exact h
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1, gnomo (branch c⁻¹ (c * φ₀) q.2))) (zetaChart θ z) := by
      refine contDiffAt_fst.prodMk (ContDiffAt.comp (g := gnomo) _ ?_
        (ContDiffAt.comp (g := branch c⁻¹ (c * φ₀)) _ (hbr z hz).2 contDiffAt_snd))
      rw [(hbr z hz).1]
      refine contDiffAt_gnomo ?_
      obtain ⟨h2, h3, -⟩ := tan_half_mem (rad_nonneg z.2) (rad_lt z.2)
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]; exact h3
    refine h1.congr_of_eventuallyEq ?_
    have hzs : z ∈ (zetaChart θ).source := by rw [zetaChart_source]; trivial
    have h2 : ContinuousAt (zetaChart θ).symm (zetaChart θ z) :=
      (zetaChart θ).continuousAt_symm ((zetaChart θ).map_source hzs)
    rw [ContinuousAt, (zetaChart θ).left_inv hzs] at h2
    filter_upwards [h2.eventually (Γ.open_source.mem_nhds hz),
      (zetaChart θ).open_target.mem_nhds ((zetaChart θ).map_source hzs)] with q h3 h4
    set w := (zetaChart θ).symm q with hw
    have hwq : zetaChart θ w = q := (zetaChart θ).right_inv h4
    rw [← hwq, (hbr w h3).1, gnomo_apply (rad_nonneg _) (rad_lt _), hcoord, zetaChart_apply]

end Zeta

/-! ## 4. The atlas of `M`, and the manifold -/

section Manifold

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure (-1) M}
  {B : SingularKStructure (-1) N}

/-- The coordinates `(t, y)` of `ũAdS₃`, the plane read in `ℂ`. -/
def planeC : (ℝ × 𝔼) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- `ũAdS₃ ≃ₜ ℝ × ℂ`, `(t, y) ↦ (t, y)`. -/
def adsHomeo : AdSCover 2 ≃ₜ ℝ × ℂ := AdSCover.toProd.trans planeC.toHomeomorph

theorem adsHomeo_apply (w : AdSCover 2) : adsHomeo w = planeC (coords w) := rfl

theorem coords_adsHomeo_symm (q : ℝ × ℂ) : coords (adsHomeo.symm q) = planeC.symm q := rfl

/-- **The `C^∞` atlas of a singular AdS spacetime with particles**: the isometries of record onto an open part of
`ũAdS₃`, in the coordinates `(t, y)`, and the isometries of record onto an open part of a `𝒫_θ`, `θ > 0`, in
the coordinates `(t, ζ)`. It is defined by the structure `A` alone, without a choice. -/
def smoothAtlas (A : SingularKStructure (-1) M) : Set (OpenPartialHomeomorph M (ℝ × ℂ)) :=
  {f | (∃ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ ∧
      f = Γ.trans adsHomeo.toOpenPartialHomeomorph) ∨
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ)),
      A.IsIso (particleStructure θ) g ∧ f = g.trans (zetaChart θ)}

theorem trans_adsHomeo_mem {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) :
    Γ.trans adsHomeo.toOpenPartialHomeomorph ∈ smoothAtlas A := Or.inl ⟨Γ, hΓ, rfl⟩

theorem trans_zetaChart_mem {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}
    (hg : A.IsIso (particleStructure θ) g) : g.trans (zetaChart θ) ∈ smoothAtlas A := Or.inr ⟨θ, hθ, g, hg, rfl⟩

theorem trans_zetaChart_source {θ : ℝ} [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)) :
    (g.trans (zetaChart θ)).source = g.source := by
  rw [OpenPartialHomeomorph.trans_source, zetaChart_source, preimage_univ, inter_univ]

/-- An isometry pulls charts of the atlas back to charts of the atlas. -/
theorem trans_mem_smoothAtlas {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ)
    {f : OpenPartialHomeomorph N (ℝ × ℂ)} (hf : f ∈ smoothAtlas B) : φ.trans f ∈ smoothAtlas A := by
  rcases hf with ⟨Γ, hΓ, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩
  · rw [← OpenPartialHomeomorph.trans_assoc]; exact trans_adsHomeo_mem (hφ.trans hΓ)
  · rw [← OpenPartialHomeomorph.trans_assoc]; exact trans_zetaChart_mem (hφ.trans hg)

/-- At a regular point the charts of the atlas and those to `ũAdS₃` are `C^∞` compatible, also when the chart
is one into a `𝒫_θ`. -/
theorem contDiffAt_regular {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlas A) {x : M} (hx : x ∈ f.source)
    (hxs : x ∉ A.sing) {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hxΓ : x ∈ Γ.source) : ContDiffAt ℝ ∞ (fun p => f (fromC Γ p)) (toC Γ x) ∧
      ContDiffAt ℝ ∞ (fun q => toC Γ (f.symm q)) (f x) := by
  have hcΓ : Tendsto (fromC Γ) (𝓝 (toC Γ x)) (𝓝 x) := by
    have := continuousAt_fromC (mem_target_toC hxΓ)
    rwa [ContinuousAt, fromC_toC hxΓ] at this
  rcases hf with ⟨Γ₁, hΓ₁, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩
  · have hx₁ : x ∈ Γ₁.source := by
      rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.1
    refine ⟨planeC.contDiff.contDiffAt.comp _ (trans_spec hΓ hΓ₁ hxΓ hx₁).1, ?_⟩
    have h1 : ContDiffAt ℝ ∞ (fun q => ParticleSplitting.trans Γ₁ Γ (planeC.symm q)) (planeC (toC Γ₁ x)) := by
      refine ContDiffAt.comp (g := ParticleSplitting.trans Γ₁ Γ) _ ?_ planeC.symm.contDiff.contDiffAt
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (trans_spec hΓ₁ hΓ hx₁ hxΓ).1
    exact h1
  · have hxg : x ∈ g.source := by rwa [trans_zetaChart_source] at hx
    obtain ⟨φ₀, hφ₀⟩ := exists_mem_particleChart_source fun h => hxs ((hg.1 x hxg).1 h)
    obtain ⟨k1, k2⟩ := contDiffAt_zeta_sector φ₀ hφ₀
    set Γ₀ := g.trans (particleChart θ φ₀) with hΓ₀d
    have hΓ₀ : A.IsIso adsCoverStructure Γ₀ := hg.trans (isIso_particleChart φ₀)
    have hx₀ : x ∈ Γ₀.source := by rw [hΓ₀d, OpenPartialHomeomorph.trans_source]; exact ⟨hxg, hφ₀⟩
    constructor
    · have h1 := (trans_spec hΓ hΓ₀ hxΓ hx₀).1
      have h2 : ContDiffAt ℝ ∞ (fun p => zetaChart θ ((particleChart θ φ₀).symm
          (mk (ParticleSplitting.trans Γ Γ₀ p).1 (ParticleSplitting.trans Γ Γ₀ p).2))) (toC Γ x) := by
        refine ContDiffAt.comp (g := fun p : ℝ × 𝔼 => zetaChart θ ((particleChart θ φ₀).symm (mk p.1 p.2))) _ ?_ h1
        rw [trans_toC hxΓ]; exact k1
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hcΓ.eventually (Γ₀.open_source.mem_nhds hx₀)] with p hp
      have hp' : g (fromC Γ p) ∈ (particleChart θ φ₀).source := by
        rw [hΓ₀d, OpenPartialHomeomorph.trans_source] at hp; exact hp.2
      show zetaChart θ (g (fromC Γ p)) = zetaChart θ ((particleChart θ φ₀).symm (particleChart θ φ₀ (g (fromC Γ p))))
      rw [(particleChart θ φ₀).left_inv hp']
    · have h1 := (trans_spec hΓ₀ hΓ hx₀ hxΓ).1
      have h2 : ContDiffAt ℝ ∞ (fun q => ParticleSplitting.trans Γ₀ Γ
          (coords (particleChart θ φ₀ ((zetaChart θ).symm q)))) (zetaChart θ (g x)) := by
        refine ContDiffAt.comp (g := ParticleSplitting.trans Γ₀ Γ) _ ?_ k2
        rw [(zetaChart θ).left_inv (by rw [zetaChart_source]; trivial)]; exact h1
      refine h2.congr_of_eventuallyEq ?_
      have hzs : g x ∈ (zetaChart θ).source := by rw [zetaChart_source]; trivial
      have h3 : ContinuousAt (zetaChart θ).symm (zetaChart θ (g x)) :=
        (zetaChart θ).continuousAt_symm ((zetaChart θ).map_source hzs)
      rw [ContinuousAt, (zetaChart θ).left_inv hzs] at h3
      filter_upwards [h3.eventually ((particleChart θ φ₀).open_source.mem_nhds hφ₀)] with q hq
      show toC Γ (g.symm ((zetaChart θ).symm q)) =
        toC Γ (g.symm ((particleChart θ φ₀).symm (particleChart θ φ₀ ((zetaChart θ).symm q))))
      rw [(particleChart θ φ₀).left_inv hq]

/-- No chart to `ũAdS₃` has a singular point in its source. -/
theorem notMem_sing_of_ads {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) {x : M}
    (hx : x ∈ Γ.source) : x ∉ A.sing := fun h => by
  have := (hΓ.1 x hx).2 h
  simp at this

/-- **At a point of a line the change of charts is a translation of `t` and a rotation of `ζ`.** -/
theorem exists_affine {θ : ℝ} [Fact (0 < θ)] (hA : A.IsParticleStructure)
    {g g' : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g)
    (hg' : A.IsIso (particleStructure θ) g') {x : M} (hx : x ∈ g.source) (hx' : x ∈ g'.source) (hxs : x ∈ A.sing) :
    ∃ (k : ℝ) (u : Circle), ∀ᶠ y in 𝓝 x,
      zetaChart θ (g' y) = ((zetaChart θ (g y)).1 + k, (u : ℂ) * (zetaChart θ (g y)).2) := by
  obtain ⟨k, b, h⟩ := exists_translation_rotation hA hg hg' hx hx' hxs
  refine ⟨k, AddCircle.toCircle b, ?_⟩
  filter_upwards [h, g.open_source.mem_nhds hx, g'.open_source.mem_nhds hx'] with y ⟨h1, h2, h3⟩ h4 h5
  rw [zetaChart_apply, zetaChart_apply]
  refine Prod.ext h1 ?_
  show zetaMap θ (g' y).2 = _ * zetaMap θ (g y).2
  by_cases hy : y ∈ A.sing
  · rw [(mem_sing_iff_of_isIso hg h4).2 hy, (mem_sing_iff_of_isIso hg' h5).2 hy, zetaMap_eq_zero.2 rfl, mul_zero]
  · rw [zetaMap, zetaMap, h2, h3 hy, AddCircle.toCircle_add, Circle.coe_mul]; ring

/-- **The changes of charts are `C^∞`**, at the points of the lines too. -/
theorem contDiffAt_change (hA : A.IsParticleStructure) {f f' : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlas A)
    (hf' : f' ∈ smoothAtlas A) {x : M} (hx : x ∈ f.source) (hx' : x ∈ f'.source) :
    ContDiffAt ℝ ∞ (fun q => f' (f.symm q)) (f x) := by
  have hc : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    have := f.continuousAt_symm (f.map_source hx)
    rwa [ContinuousAt, f.left_inv hx] at this
  by_cases hxs : x ∈ A.sing
  · rcases hf with ⟨Γ, hΓ, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩
    · rw [OpenPartialHomeomorph.trans_source] at hx
      exact absurd hxs (notMem_sing_of_ads hΓ hx.1)
    rcases hf' with ⟨Γ, hΓ, rfl⟩ | ⟨θ', hθ', g', hg', rfl⟩
    · rw [OpenPartialHomeomorph.trans_source] at hx'
      exact absurd hxs (notMem_sing_of_ads hΓ hx'.1)
    have hxg : x ∈ g.source := by rwa [trans_zetaChart_source] at hx
    have hxg' : x ∈ g'.source := by rwa [trans_zetaChart_source] at hx'
    obtain ⟨L, _, C, Δ, hv, -⟩ := hA x hxs
    obtain rfl : θ = θ' := (coneAngle_eq_of_isIso hg hxg hxs hv).1.symm.trans (coneAngle_eq_of_isIso hg' hxg' hxs hv).1
    obtain ⟨k, u, h⟩ := exists_affine hA hg hg' hxg hxg' hxs
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 + k, (u : ℂ) * q.2) :=
      (contDiff_fst.add contDiff_const).prodMk (contDiff_const.mul contDiff_snd)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually h, (g.trans (zetaChart θ)).open_target.mem_nhds
      ((g.trans (zetaChart θ)).map_source hx)] with q h2 h3
    have h4 : zetaChart θ (g ((g.trans (zetaChart θ)).symm q)) = q := (g.trans (zetaChart θ)).right_inv h3
    rw [h4] at h2; exact h2
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hxs
    have h1 := (contDiffAt_regular hf hx hxs hΓ hxΓ).2
    have h2 := (contDiffAt_regular hf' hx' hxs hΓ hxΓ).1
    have h3 : ContDiffAt ℝ ∞ (fun q => f' (fromC Γ (toC Γ (f.symm q)))) (f x) := by
      refine ContDiffAt.comp (g := fun p => f' (fromC Γ p)) _ ?_ h1
      rw [f.left_inv hx]; exact h2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (Γ.open_source.mem_nhds hxΓ)] with q hq
    show f' (f.symm q) = f' (fromC Γ (toC Γ (f.symm q)))
    rw [fromC_toC hq]

theorem exists_mem_smoothAtlas (hA : A.IsParticleStructure) (x : M) : ∃ f ∈ smoothAtlas A, x ∈ f.source := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨θ, hθ, g, -, h1, -, -, h2, -⟩ := exists_particleChart hA hx univ_mem 0
    exact ⟨_, trans_zetaChart_mem h2, by rwa [trans_zetaChart_source]⟩
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
    exact ⟨_, trans_adsHomeo_mem hΓ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩⟩

/-- **`M` as a manifold modelled on `ℝ × ℂ`**, for a particle structure `A`, with any cone angles. The atlas is
`smoothAtlas A`; only `chartAt` is a choice. -/
@[reducible] def smoothStructure (hA : A.IsParticleStructure) : ChartedSpace (ℝ × ℂ) M where
  atlas := smoothAtlas A
  chartAt x := (exists_mem_smoothAtlas hA x).choose
  mem_chart_source x := (exists_mem_smoothAtlas hA x).choose_spec.2
  chart_mem_atlas x := (exists_mem_smoothAtlas hA x).choose_spec.1

/-- **`M` is a `C^∞` manifold**, the points of the lines included. -/
theorem isManifold (hA : A.IsParticleStructure) : letI := smoothStructure hA; IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M := by
  letI := smoothStructure hA
  refine isManifold_of_contDiffOn _ _ _ fun f f' hf hf' => ?_
  rintro q ⟨hq, -⟩
  have hq : q ∈ (f.symm.trans f').source := hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  have h := contDiffAt_change hA hf hf' (f.map_target hq.1) hq.2
  rw [f.right_inv hq.1] at h
  exact h.contDiffWithinAt

/-- **A map of `M` is `C^∞` at `x` if and only if it is so in one chart of the atlas**, any one. -/
theorem contMDiffAt_iff (hA : A.IsParticleStructure) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : M → F} {x : M} {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlas A) (hx : x ∈ f.source) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) ∞ T x ↔ ContDiffAt ℝ ∞ (fun q => T (f.symm q)) (f x) := by
  letI := smoothStructure hA
  haveI := isManifold hA
  have h1 : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := IsManifold.subset_maximalAtlas hf
  have h2 := contMDiffWithinAt_iff_of_mem_maximalAtlas (I' := 𝓘(ℝ, F)) (n := ∞) (f := T) (s := univ) h1
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, F)) (T x)) hx (mem_chart_source F (T x))
  rw [contMDiffWithinAt_univ] at h2
  rw [h2]
  have e : ContDiffWithinAt ℝ ∞ (((chartAt F (T x)).extend 𝓘(ℝ, F)) ∘ T ∘ (f.extend 𝓘(ℝ, ℝ × ℂ)).symm)
      ((f.extend 𝓘(ℝ, ℝ × ℂ)).symm ⁻¹' univ ∩ range 𝓘(ℝ, ℝ × ℂ)) (f.extend 𝓘(ℝ, ℝ × ℂ) x) ↔
      ContDiffAt ℝ ∞ (fun q => T (f.symm q)) (f x) := by
    simp only [preimage_univ, univ_inter, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    exact Iff.rfl
  rw [e, continuousWithinAt_univ]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h3 := ContinuousAt.comp (f := f) h.continuousAt (f.continuousAt hx)
  refine h3.congr ?_
  filter_upwards [f.open_source.mem_nhds hx] with y hy
  show T (f.symm (f y)) = T y
  rw [f.left_inv hy]

/-- **« `C^∞` off the lines » of the library is `C^∞` in this structure**, at each regular point. -/
theorem isSmoothAt_iff (hA : A.IsParticleStructure) {T : M → ℝ} {x : M} (hx : x ∉ A.sing) :
    letI := smoothStructure hA
    IsSmoothAt A T x ↔ ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x := by
  letI := smoothStructure hA
  obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
  have hxf : x ∈ (Γ.trans adsHomeo.toOpenPartialHomeomorph).source := by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩
  rw [contMDiffAt_iff hA (trans_adsHomeo_mem hΓ) hxf]
  have e : ∀ q, (Γ.trans adsHomeo.toOpenPartialHomeomorph).symm q = Γ.symm (mk (planeC.symm q).1 (planeC.symm q).2) :=
    fun _ => rfl
  constructor
  · intro h
    have h1 : ContDiffAt ℝ ∞ (fun q => readIn T Γ (planeC.symm q)) (planeC (coords (Γ x))) := by
      refine ContDiffAt.comp (g := readIn T Γ) _ ?_ planeC.symm.contDiff.contDiffAt
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact h Γ hΓ hxΓ
    exact h1
  · intro h
    refine isSmoothAt_of_chart hΓ hxΓ ?_
    have h1 : ContDiffAt ℝ ∞ (fun p => readIn T Γ (planeC.symm (planeC p))) (coords (Γ x)) :=
      ContDiffAt.comp (g := fun q => readIn T Γ (planeC.symm q)) _ h planeC.contDiff.contDiffAt
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h1

/-- **`C^∞` off the lines**: `GX.TimeStep.IsSmoothOffLines` is `C^∞` on the open set `M ∖ sing`. -/
theorem isSmoothOffLines_iff (hA : A.IsParticleStructure) {T : M → ℝ} :
    letI := smoothStructure hA
    IsSmoothOffLines A T ↔ ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T A.singᶜ := by
  letI := smoothStructure hA
  refine ⟨fun h x hx => ((isSmoothAt_iff hA hx).1 (h x hx)).contMDiffWithinAt, fun h x hx =>
    (isSmoothAt_iff hA hx).2 (h.contMDiffAt (A.isOpen_compl_sing.mem_nhds hx))⟩

/-- **The isometries of record are `C^∞`**, at the points of the lines too, so diffeomorphisms of open sets
(apply it to `φ.symm`). -/
theorem contMDiffAt_of_isIso (hA : A.IsParticleStructure) (hB : B.IsParticleStructure) {φ : OpenPartialHomeomorph M N}
    (hφ : A.IsIso B φ) {x : M} (hx : x ∈ φ.source) :
    letI := smoothStructure hA
    letI := smoothStructure hB
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ φ x := by
  letI := smoothStructure hA
  letI := smoothStructure hB
  haveI := isManifold hA
  haveI := isManifold hB
  obtain ⟨f, hf, hxf⟩ := exists_mem_smoothAtlas hB (φ x)
  have h1 : φ.trans f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M :=
    IsManifold.subset_maximalAtlas (trans_mem_smoothAtlas hφ hf)
  have h2 : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ N := IsManifold.subset_maximalAtlas hf
  have hxs : x ∈ (φ.trans f).source := by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxf⟩
  have h3 := contMDiffWithinAt_iff_of_mem_maximalAtlas (n := ∞) (f := φ) (s := univ) h1 h2 hxs hxf
  rw [contMDiffWithinAt_univ] at h3
  refine h3.2 ⟨(φ.continuousAt hx).continuousWithinAt, ?_⟩
  simp only [preimage_univ, univ_inter, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
  refine contDiffAt_id.congr_of_eventuallyEq ?_
  filter_upwards [(φ.trans f).open_target.mem_nhds ((φ.trans f).map_source hxs)] with q hq
  exact (φ.trans f).right_inv hq

/-! ### At the points of a line -/

variable {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}

/-- **The lines are straight in the charts**: `ζ = 0`. -/
theorem snd_eq_zero_iff (hg : A.IsIso (particleStructure θ) g) {y : M} (hy : y ∈ g.source) :
    ((g.trans (zetaChart θ)) y).2 = 0 ↔ y ∈ A.sing := by
  show zetaMap θ (g y).2 = 0 ↔ _
  rw [zetaMap_eq_zero, mem_sing_iff_of_isIso hg hy]

/-- **`C^∞` at a point of a line**, read in the coordinates `(t, ζ)` of one chart into `𝒫_θ`. -/
theorem contMDiffAt_line_iff (hA : A.IsParticleStructure) (hg : A.IsIso (particleStructure θ) g) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : M → F} {x : M} (hx : x ∈ g.source) (hxs : x ∈ A.sing) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) ∞ T x ↔
      ContDiffAt ℝ ∞ (fun q => T (g.symm ((zetaChart θ).symm q))) ((g x).1, 0) := by
  have h := contMDiffAt_iff hA (T := T) (trans_zetaChart_mem hg) (by rwa [trans_zetaChart_source])
  have e : (g.trans (zetaChart θ)) x = ((g x).1, 0) := Prod.ext rfl ((snd_eq_zero_iff hg hx).2 hxs)
  rw [e] at h
  exact h

/-- **A function of the time alone near a point of a line is `C^∞` across the line**, if it is a `C^∞`
function of the time, and its differential is `u′(t) dt`. -/
theorem contMDiffAt_of_time (hA : A.IsParticleStructure) (hg : A.IsIso (particleStructure θ) g) {T : M → ℝ} {x : M}
    (hx : x ∈ g.source) {u : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u (g x).1) (h : ∀ᶠ y in 𝓝 x, T y = u (g y).1) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x ∧
      ∀ v, fderiv ℝ (fun q => T ((g.trans (zetaChart θ)).symm q)) (g.trans (zetaChart θ) x) v = deriv u (g x).1 * v.1 := by
  letI := smoothStructure hA
  set f := g.trans (zetaChart θ) with hf
  have hxf : x ∈ f.source := by rwa [hf, trans_zetaChart_source]
  have h1 : (fun q => T (f.symm q)) =ᶠ[𝓝 (f x)] fun q => u q.1 := by
    have hc : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
      have := f.continuousAt_symm (f.map_source hxf)
      rwa [ContinuousAt, f.left_inv hxf] at this
    filter_upwards [hc.eventually h, f.open_target.mem_nhds (f.map_source hxf)] with q h2 h3
    have h4 : (g (f.symm q)).1 = q.1 := congrArg Prod.fst (f.right_inv h3)
    rw [h2, h4]
  refine ⟨(contMDiffAt_iff hA (trans_zetaChart_mem hg) hxf).2 ?_, fun v => ?_⟩
  · exact (ContDiffAt.comp (g := u) (f x) hu contDiffAt_fst).congr_of_eventuallyEq h1
  · have h2 : HasFDerivAt (fun q : ℝ × ℂ => u q.1) _ (f x) :=
      ((hu.differentiableAt infty_ne).hasDerivAt.hasFDerivAt).comp (f x) hasFDerivAt_fst
    rw [h1.fderiv_eq, h2.fderiv]
    simp [mul_comm]

/-- **The same for the time of any static chart about the line** (`GX.ParticleSplitting.IsLineChart`), whose base is not
asked to be `H_θ`: near `x` it is the time of `g` up to a constant. -/
theorem contMDiffAt_of_lineTime (hA : A.IsParticleStructure) {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {a : X} {ν : X → ℝ} {w₀ : 𝔼} (he : IsLineChart A e a ν w₀) {T : M → ℝ} {x : M}
    (hx : x ∈ e.source) (hxs : x ∈ A.sing) {u : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u (e x).1) (h : ∀ᶠ y in 𝓝 x, T y = u (e y).1) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T x := by
  letI := smoothStructure hA
  obtain ⟨θ, hθ, g, -, hxg, -, -, hg, -⟩ := exists_particleChart hA hxs univ_mem 0
  obtain ⟨c, e', hxe', -, hea, he'⟩ := exists_isLineChart_of_isIso hg hxg hxs
  obtain ⟨k, hk⟩ := line_time he' he (adsParticleCausality_toPrecausality A hA) hxs hxe' hx
  have hk' : ∀ᶠ y in 𝓝 x, (e y).1 = (g y).1 + (c + k) := hk.mono fun y hy => by rw [hy, hea]; ring
  have hu' : ContDiffAt ℝ ∞ (fun s => u (s + (c + k))) (g x).1 := by
    refine ContDiffAt.comp (g := u) _ ?_ (contDiffAt_id.add contDiffAt_const)
    show ContDiffAt ℝ ∞ u ((g x).1 + (c + k))
    rw [← hk'.self_of_nhds]; exact hu
  refine (contMDiffAt_of_time hA hg hxg hu' ?_).1
  filter_upwards [h, hk'] with y h1 h2
  rw [h1, h2]

/-- **The lines are `C^∞` curves**: `s ↦ g⁻¹(s, apex)`. By `snd_eq_zero_iff` they are `{ζ = 0}` in the chart. -/
theorem contMDiffAt_lineCurve (hA : A.IsParticleStructure) (hg : A.IsIso (particleStructure θ) g) {s : ℝ}
    (hs : (s, apex) ∈ g.target) :
    letI := smoothStructure hA
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) ∞ (fun r => g.symm (r, apex)) s := by
  letI := smoothStructure hA
  haveI := isManifold hA
  set f := g.trans (zetaChart θ) with hf
  have h1 : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := IsManifold.subset_maximalAtlas (trans_zetaChart_mem hg)
  have hsf : g.symm (s, apex) ∈ f.source := by rw [hf, trans_zetaChart_source]; exact g.map_target hs
  have hcp : Continuous fun r : ℝ => ((r, apex) : ParticleSpace θ) := by fun_prop
  have h3 := contMDiffWithinAt_iff_of_mem_maximalAtlas (n := ∞) (f := fun r : ℝ => g.symm (r, apex)) (s := univ)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℝ)) s) h1 (mem_chart_source ℝ s) hsf
  rw [contMDiffWithinAt_univ] at h3
  refine h3.2 ⟨?_, ?_⟩
  · exact (ContinuousAt.comp (f := fun r : ℝ => ((r, apex) : ParticleSpace θ)) (g.continuousAt_symm hs)
      hcp.continuousAt).continuousWithinAt
  · simp only [preimage_univ, univ_inter, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ]
    have h4 : ContDiffAt ℝ ∞ (fun r : ℝ => ((r, 0) : ℝ × ℂ)) s := contDiffAt_id.prodMk contDiffAt_const
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hcp.continuousAt.eventually (g.open_target.mem_nhds hs)] with r hr
    show zetaChart θ (g (g.symm (r, apex))) = (r, 0)
    rw [g.right_inv hr, zetaChart_apply, zetaMap_eq_zero.2 rfl]

end Manifold

/-! ## 5. The coordinates printed in § 6.1 are not a `C²` atlas at the points of a line -/

section Printed

variable {θ : ℝ} [hθ : Fact (0 < θ)]

/-! ### The printed coordinates, centred at the point of time `a` of the line -/

/-- **The coordinates of l.2288–2305 centred at the point `(a, apex)` of the line of `𝒫_θ`**, `(t, ζ)` with
`t = sin(τ − a)/(cos(τ − a) + cos σ)`, `ζ = z^{2π/θ}`, `z = r e^{iφ}`, `r = sin σ/(cos(τ − a) + cos σ)`; `τ` is the static
time of `𝒫_θ`. That is `t ± r = tan((τ − a ± σ)/2)`. The exponent `2π/θ` is `1/α`, `α = 1 − m`. -/
def printedMap (θ a : ℝ) (z : ParticleSpace θ) : ℝ × ℂ :=
  (Real.sin (z.1 - a) / (Real.cos (z.1 - a) + Real.cos (rad z.2)),
    (((Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2))) ^ (2 * Real.pi / θ) : ℝ) : ℂ) *
      (AddCircle.toCircle (SphHemiCone.dirOf z.2) : ℂ))

theorem tan_half_add_sub {τ σ : ℝ} (h : |τ| + σ < Real.pi / 2) (hσ : 0 ≤ σ) :
    0 < Real.cos τ + Real.cos σ ∧
      Real.sin τ / (Real.cos τ + Real.cos σ) + Real.sin σ / (Real.cos τ + Real.cos σ) = Real.tan ((τ + σ) / 2) ∧
      Real.sin τ / (Real.cos τ + Real.cos σ) - Real.sin σ / (Real.cos τ + Real.cos σ) = Real.tan ((τ - σ) / 2) := by
  have h1 := neg_abs_le τ
  have h2 := le_abs_self τ
  have hπ := Real.pi_pos
  have cu : 0 < Real.cos ((τ + σ) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cv : 0 < Real.cos ((τ - σ) / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : τ = (τ + σ) / 2 + (τ - σ) / 2 := by ring
  have e2 : σ = (τ + σ) / 2 - (τ - σ) / 2 := by ring
  set u := (τ + σ) / 2
  set v := (τ - σ) / 2
  rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have e3 : Real.cos u * Real.cos v - Real.sin u * Real.sin v + (Real.cos u * Real.cos v + Real.sin u * Real.sin v) =
      2 * (Real.cos u * Real.cos v) := by ring
  rw [e3]
  refine ⟨by positivity, ?_, ?_⟩ <;> field_simp <;> ring

/-- `σ` in terms of `(t, |ζ|)`. -/
def printedRad (θ : ℝ) (q : ℝ × ℂ) : ℝ :=
  Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) - Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹)

/-- The inverse of `printedMap`. -/
def printedInv (θ a : ℝ) [Fact (0 < θ)] (q : ℝ × ℂ) : ParticleSpace θ :=
  (a + (Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) + Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹)),
    (polarHomeo (α := θ)).symm (((Real.tan (printedRad θ q) / ‖q.2‖ : ℝ) : ℂ) * q.2))

theorem abs_arctan_lt {s : ℝ} (h : |s| < 1) : |Real.arctan s| < Real.pi / 4 := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have h3 := Real.arctan_strictMono h1
  have h4 := Real.arctan_strictMono h2
  rw [Real.arctan_neg, Real.arctan_one] at h3
  rw [Real.arctan_one] at h4
  exact abs_lt.2 ⟨h3, h4⟩

theorem printedRad_spec {q : ℝ × ℂ} (hq : |q.1| + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹ < 1) :
    0 ≤ printedRad θ q ∧ |(printedInv θ 0 q).1| + printedRad θ q < Real.pi / 2 ∧
      (0 < printedRad θ q ↔ q.2 ≠ 0) := by
  have hr := Real.rpow_nonneg (norm_nonneg q.2) (2 * Real.pi / θ)⁻¹
  have h1 := neg_abs_le q.1
  have h2 := le_abs_self q.1
  have h3 := abs_lt.1 (abs_arctan_lt (s := q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have h4 := abs_lt.1 (abs_arctan_lt (s := q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) (abs_lt.2 ⟨by linarith, by linarith⟩))
  have h5 : Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) ≤ Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) :=
    Real.arctan_strictMono.monotone (by linarith)
  refine ⟨sub_nonneg.2 h5, ?_, ?_⟩
  · rw [printedInv, printedRad]; simp only [zero_add]
    rcases abs_cases (Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) + Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹))
      with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · rw [printedRad, sub_pos, Real.arctan_strictMono.lt_iff_lt]
    constructor
    · intro h h0
      rw [h0, norm_zero, Real.zero_rpow (inv_pos.2 (exponent_pos (θ := θ))).ne'] at h
      linarith
    · intro h
      have := Real.rpow_pos_of_pos (norm_pos_iff.2 h) (2 * Real.pi / θ)⁻¹
      linarith

theorem polarMap_printedInv (a : ℝ) (q : ℝ × ℂ) :
    polarMap (printedInv θ a q).2 = ((Real.tan (printedRad θ q) / ‖q.2‖ : ℝ) : ℂ) * q.2 := by
  rw [← polarHomeo_apply, printedInv, Homeomorph.apply_symm_apply]

theorem rad_printedInv (a : ℝ) {q : ℝ × ℂ} (hq : |q.1| + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹ < 1) :
    rad (printedInv θ a q).2 = printedRad θ q := by
  obtain ⟨h1, h2, h3⟩ := printedRad_spec hq
  have h4 : printedRad θ q < Real.pi / 2 := by linarith [abs_nonneg (printedInv θ 0 q).1]
  rw [rad_eq_arctan_norm_polarMap, polarMap_printedInv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm]
  by_cases h0 : q.2 = 0
  · rw [h0, norm_zero, mul_zero, Real.arctan_zero]
    exact le_antisymm h1 (not_lt.1 fun h => h3.1 h h0)
  · rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 h0), abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h1 h4.le),
      Real.arctan_tan (by linarith [Real.pi_pos]) h4]

/-- **The printed coordinates are a chart about the point `(a, apex)`**, of the domain `|τ − a| + σ < π/2` onto
`{|t| + |z| < 1}`, `|z| = |ζ|^{θ/2π}`. -/
def printedChart (θ a : ℝ) [Fact (0 < θ)] : OpenPartialHomeomorph (ParticleSpace θ) (ℝ × ℂ) where
  toFun := printedMap θ a
  invFun := printedInv θ a
  source := {z | |z.1 - a| + rad z.2 < Real.pi / 2}
  target := {q | |q.1| + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹ < 1}
  map_source' z hz := by
    obtain ⟨h1, h2, h3⟩ := tan_half_add_sub hz (rad_nonneg z.2)
    have hs : 0 ≤ Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2)) :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (rad_nonneg _) (by linarith [rad_lt z.2, Real.pi_pos])) h1.le
    show |(printedMap θ a z).1| + ‖(printedMap θ a z).2‖ ^ (2 * Real.pi / θ)⁻¹ < 1
    rw [printedMap]
    simp only
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs _),
      Real.rpow_rpow_inv hs exponent_pos.ne']
    have hz : |z.1 - a| + rad z.2 < Real.pi / 2 := hz
    have k1 := neg_abs_le (z.1 - a)
    have k2 := le_abs_self (z.1 - a)
    have k0 := rad_nonneg z.2
    have hu : Real.tan ((z.1 - a + rad z.2) / 2) < 1 := by
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    have hv : -1 < Real.tan ((z.1 - a - rad z.2) / 2) := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rcases abs_cases (Real.sin (z.1 - a) / (Real.cos (z.1 - a) + Real.cos (rad z.2))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
      linarith
  map_target' q hq := by
    show |(printedInv θ a q).1 - a| + rad (printedInv θ a q).2 < Real.pi / 2
    rw [rad_printedInv a hq]
    have := (printedRad_spec hq).2.1
    simpa [printedInv] using this
  left_inv' z hz := by
    obtain ⟨h1, h2, h3⟩ := tan_half_add_sub hz (rad_nonneg z.2)
    have hz : |z.1 - a| + rad z.2 < Real.pi / 2 := hz
    have k1 := neg_abs_le (z.1 - a)
    have k2 := le_abs_self (z.1 - a)
    have k0 := rad_nonneg z.2
    have hsp : 0 ≤ Real.sin (rad z.2) := Real.sin_nonneg_of_nonneg_of_le_pi (rad_nonneg _) (by linarith [rad_lt z.2, Real.pi_pos])
    have hs : 0 ≤ Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2)) := div_nonneg hsp h1.le
    have hn : ‖(printedMap θ a z).2‖ = (Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2))) ^ (2 * Real.pi / θ) := by
      rw [printedMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs _)]
    have hn' : ‖(printedMap θ a z).2‖ ^ (2 * Real.pi / θ)⁻¹ = Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2)) := by
      rw [hn, Real.rpow_rpow_inv hs exponent_pos.ne']
    have hu : Real.arctan ((printedMap θ a z).1 + ‖(printedMap θ a z).2‖ ^ (2 * Real.pi / θ)⁻¹) = (z.1 - a + rad z.2) / 2 := by
      rw [hn']; show Real.arctan (_ / _ + _) = _
      rw [h2, Real.arctan_tan (by linarith) (by linarith)]
    have hv : Real.arctan ((printedMap θ a z).1 - ‖(printedMap θ a z).2‖ ^ (2 * Real.pi / θ)⁻¹) = (z.1 - a - rad z.2) / 2 := by
      rw [hn']; show Real.arctan (_ / _ - _) = _
      rw [h3, Real.arctan_tan (by linarith) (by linarith)]
    have hrad : printedRad θ (printedMap θ a z) = rad z.2 := by rw [printedRad, hu, hv]; ring
    refine Prod.ext ?_ ?_
    · show a + (_ + _) = _
      rw [hu, hv]; ring
    · show (polarHomeo (α := θ)).symm _ = _
      rw [Homeomorph.symm_apply_eq, polarHomeo_apply, hrad, hn]
      rcases k0.eq_or_lt with h0 | h0
      · rw [← h0, Real.tan_zero, zero_div, Complex.ofReal_zero, zero_mul, rad_eq_zero.1 h0.symm, polarMap_apex]
      · have hs' := Real.rpow_pos_of_pos (div_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [rad_lt z.2, Real.pi_pos])) h1)
          (2 * Real.pi / θ)
        rw [printedMap, polarMap, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hs'.ne']
  right_inv' q hq := by
    obtain ⟨h1, h2, h3⟩ := printedRad_spec hq
    have hr := rad_printedInv a hq
    have hrn := Real.rpow_nonneg (norm_nonneg q.2) (2 * Real.pi / θ)⁻¹
    have ht : (printedInv θ a q).1 - a = (printedInv θ 0 q).1 := by simp [printedInv]
    have h4 : printedRad θ q < Real.pi / 2 := by linarith [abs_nonneg (printedInv θ 0 q).1]
    obtain ⟨k1, k2, k3⟩ := tan_half_add_sub h2 h1
    have e1 : ((printedInv θ 0 q).1 + printedRad θ q) / 2 = Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) := by
      simp only [printedInv, printedRad]; ring
    have e2 : ((printedInv θ 0 q).1 - printedRad θ q) / 2 = Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) := by
      simp only [printedInv, printedRad]; ring
    rw [e1, Real.tan_arctan] at k2
    rw [e2, Real.tan_arctan] at k3
    refine Prod.ext ?_ ?_
    · show Real.sin _ / (Real.cos _ + Real.cos _) = _
      rw [ht, hr]; linarith
    · show (((Real.sin _ / (Real.cos _ + Real.cos _)) ^ (2 * Real.pi / θ) : ℝ) : ℂ) * _ = _
      rw [ht, hr, show Real.sin (printedRad θ q) / (Real.cos (printedInv θ 0 q).1 + Real.cos (printedRad θ q)) =
        ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹ by linarith, Real.rpow_inv_rpow (norm_nonneg _) exponent_pos.ne']
      by_cases h0 : q.2 = 0
      · rw [h0, norm_zero, Complex.ofReal_zero, zero_mul]
      · have ht0 : 0 < Real.tan (printedRad θ q) := Real.tan_pos_of_pos_of_lt_pi_div_two (h3.2 h0) h4
        have h5 := polarMap_printedInv (θ := θ) a q
        rw [polarMap, hr] at h5
        have h6 : ((‖q.2‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
        have h7 : ((Real.tan (printedRad θ q) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
        refine mul_left_cancel₀ h7 ?_
        rw [mul_left_comm, h5, Complex.ofReal_div]
        field_simp
  open_source := isOpen_lt (((continuous_fst.sub continuous_const).abs).add (continuous_rad.comp continuous_snd)) continuous_const
  open_target := isOpen_lt (continuous_fst.abs.add (continuous_snd.norm.rpow_const fun _ => Or.inr (inv_pos.2 (exponent_pos (θ := θ))).le))
    continuous_const
  continuousOn_toFun z hz := by
    obtain ⟨h1, -, -⟩ := tan_half_add_sub hz (rad_nonneg z.2)
    have c1 : Continuous fun z : ParticleSpace θ => Real.cos (z.1 - a) + Real.cos (rad z.2) :=
      (Real.continuous_cos.comp (continuous_fst.sub continuous_const)).add (Real.continuous_cos.comp (continuous_rad.comp continuous_snd))
    have c2 : Continuous fun z : ParticleSpace θ => Real.sin (z.1 - a) :=
      Real.continuous_sin.comp (continuous_fst.sub continuous_const)
    have c3 : Continuous fun z : ParticleSpace θ => Real.sin (rad z.2) :=
      Real.continuous_sin.comp (continuous_rad.comp continuous_snd)
    have c4 : ContinuousAt (fun z : ParticleSpace θ => (Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2))) ^
        (2 * Real.pi / θ)) z := (c3.continuousAt.div c1.continuousAt h1.ne').rpow_const (Or.inr (exponent_pos (θ := θ)).le)
    refine (ContinuousAt.prodMk (c2.continuousAt.div c1.continuousAt h1.ne') ?_).continuousWithinAt
    rcases (rad_nonneg z.2).eq_or_lt with h0 | h0
    · have e0 : (Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2))) ^ (2 * Real.pi / θ) = 0 := by
        rw [← h0, Real.sin_zero, zero_div, Real.zero_rpow exponent_pos.ne']
      rw [ContinuousAt, e0, Complex.ofReal_zero, zero_mul, tendsto_zero_iff_norm_tendsto_zero]
      have c5 := c4.tendsto.norm
      rw [e0, norm_zero] at c5
      refine c5.congr fun w => ?_
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    · exact (Complex.continuous_ofReal.continuousAt.comp c4).mul
        ((continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt.comp
          (ContinuousAt.comp (g := SphHemiCone.dirOf) (f := Prod.snd) (continuousAt_dirOf h0) continuous_snd.continuousAt))
  continuousOn_invFun q hq := by
    obtain ⟨h1, h2, h3⟩ := printedRad_spec hq
    have h4 : printedRad θ q < Real.pi / 2 := by linarith [abs_nonneg (printedInv θ 0 q).1]
    have c1 : Continuous fun q : ℝ × ℂ => ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹ :=
      continuous_snd.norm.rpow_const fun _ => Or.inr (inv_pos.2 (exponent_pos (θ := θ))).le
    have c2 : Continuous fun q : ℝ × ℂ => Real.arctan (q.1 + ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) :=
      Real.continuous_arctan.comp (continuous_fst.add c1)
    have c3 : Continuous fun q : ℝ × ℂ => Real.arctan (q.1 - ‖q.2‖ ^ (2 * Real.pi / θ)⁻¹) :=
      Real.continuous_arctan.comp (continuous_fst.sub c1)
    have c4 : ContinuousAt (fun q : ℝ × ℂ => Real.tan (printedRad θ q)) q :=
      ContinuousAt.comp (g := Real.tan) (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h4⟩).ne')
        (c2.sub c3).continuousAt
    refine ContinuousWithinAt.prodMk (continuous_const.add (c2.add c3)).continuousWithinAt ?_
    refine (polarHomeo (α := θ)).symm.continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_mod c4.continuousWithinAt continuous_snd.continuousWithinAt fun h0 => ?_)
    rw [show printedRad θ q = 0 from le_antisymm (not_lt.1 fun h => h3.1 h h0) h1, Real.tan_zero]

theorem mem_printedChart_source {a : ℝ} {z : ParticleSpace θ} :
    z ∈ (printedChart θ a).source ↔ |z.1 - a| + rad z.2 < Real.pi / 2 := Iff.rfl

theorem printedChart_centre (a : ℝ) : printedChart θ a (a, apex) = (0, 0) := by
  have h : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  show printedMap θ a (a, apex) = _
  rw [printedMap]
  simp only [h, sub_self, Real.sin_zero, zero_div, Real.zero_rpow (exponent_pos (θ := θ)).ne', Complex.ofReal_zero, zero_mul]

/-! ### They are the printed ones: the metric is conformal to `−dt² + |dz|²` -/

/-- `(t, z)` in the coordinates `(τ, y)` of `ũAdS₃`: the projection `(x₀, x₁, y) ↦ (x₁, y)/(1 + x₀)` of `X₋₁`. -/
def flatMap (p : ℝ × 𝔼) : ℝ × 𝔼 :=
  ((coverMap p).2.1 / (1 + (coverMap p).1), (1 + (coverMap p).1)⁻¹ • (coverMap p).2.2)

theorem flat_algebra {X V : KAmb 2} (hp : 1 + X.1 ≠ 0) (hF : X.1 ^ 2 + X.2.1 ^ 2 - ‖X.2.2‖ ^ 2 = 1)
    (hT : kPolar (-1) X V = 0) : -(X.2.1 * (-((1 + X.1) ^ 2)⁻¹ * V.1) + (1 + X.1)⁻¹ * V.2.1) ^ 2 +
      ‖(1 + X.1)⁻¹ • V.2.2 + (-((1 + X.1) ^ 2)⁻¹ * V.1) • X.2.2‖ ^ 2 = ((1 + X.1) ^ 2)⁻¹ * kMetric (-1) V := by
  simp only [kPolar, Causal.Flat.minkB] at hT
  have hn : ∀ a b : ℝ, ‖a • V.2.2 + b • X.2.2‖ ^ 2 =
      a ^ 2 * ‖V.2.2‖ ^ 2 + 2 * a * b * inner ℝ X.2.2 V.2.2 + b ^ 2 * ‖X.2.2‖ ^ 2 := fun a b => by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_comm]
    simp only [RCLike.conj_to_real]; ring
  have hF' : ‖X.2.2‖ ^ 2 = X.1 ^ 2 + X.2.1 ^ 2 - 1 := by linarith
  have hT' : inner ℝ X.2.2 V.2.2 = X.1 * V.1 + X.2.1 * V.2.1 := by linarith
  rw [hn, hF', hT', kMetric, Causal.Flat.minkQ]
  field_simp
  ring

/-- **The AdS metric is conformal to `−dt² + |dz|²` in the coordinates `(t, z)`** (l.2293), of factor
`(1 + x₀)^{-2}`. -/
theorem flatMap_conformal {p : ℝ × 𝔼} (hp : 1 + (coverMap p).1 ≠ 0) : ∃ D : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼,
    HasFDerivAt flatMap D p ∧ ∀ v, -(D v).1 ^ 2 + ‖(D v).2‖ ^ 2 =
      ((1 + (coverMap p).1) ^ 2)⁻¹ * kMetric (-1) (coverDeriv p v) := by
  have hd : HasFDerivAt coverMap (coverDeriv p) p := (contDiff_coverMap.differentiable infty_ne p).hasFDerivAt
  have h0 : HasFDerivAt (fun p => 1 + (coverMap p).1) ((ContinuousLinearMap.fst ℝ ℝ _).comp (coverDeriv p)) p :=
    (hasFDerivAt_fst.comp p hd).const_add 1
  have h1 : HasFDerivAt (fun p => (coverMap p).2.1)
      ((ContinuousLinearMap.fst ℝ ℝ 𝔼).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (coverDeriv p))) p :=
    hasFDerivAt_fst.comp p (hasFDerivAt_snd.comp p hd)
  have h2 : HasFDerivAt (fun p => (coverMap p).2.2)
      ((ContinuousLinearMap.snd ℝ ℝ 𝔼).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp (coverDeriv p))) p :=
    hasFDerivAt_snd.comp p (hasFDerivAt_snd.comp p hd)
  have hi := (hasDerivAt_inv hp).comp_hasFDerivAt p h0
  have hm : HasFDerivAt (fun p => (coverMap p).2.1 * (1 + (coverMap p).1)⁻¹) _ p := h1.mul hi
  have ht : HasFDerivAt flatMap _ p := HasFDerivAt.prodMk (by simpa only [div_eq_mul_inv] using hm) (hi.smul h2)
  refine ⟨_, ht, fun v => ?_⟩
  have hF : (coverMap p).1 ^ 2 + (coverMap p).2.1 ^ 2 - ‖(coverMap p).2.2‖ ^ 2 = 1 := by
    have := adsCoverMap_mem (mk p.1 p.2)
    simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ] at this
    show (adsCoverMap _).1 ^ 2 + (adsCoverMap _).2.1 ^ 2 - ‖(adsCoverMap _).2.2‖ ^ 2 = 1
    linarith
  have hT : kPolar (-1) (coverMap p) (coverDeriv p v) = 0 :=
    kPolar_fderiv_eq_zero_of_eventually (contDiff_coverMap.differentiable infty_ne p)
      (Eventually.of_forall fun p => adsCoverMap_mem _) v
  exact flat_algebra hp hF hT

/-- **In a sector, `printedMap` is `(t, z^{2π/θ})`**, `(t, z) = flatMap` of the coordinates `(τ − a, y)`: `z = r e^{is}`, `s` the
real direction. -/
theorem printedMap_eq_flatMap (a φ₀ : ℝ) {z : ParticleSpace θ} (hz : z ∈ (printedChart θ a).source) :
    ∃ r : ℝ, 0 ≤ r ∧ flatMap (z.1 - a, (coords (particleChart θ φ₀ z)).2) =
        ((printedMap θ a z).1, Complex.orthonormalBasisOneI.repr ((r : ℂ) * (Circle.exp (secAngle φ₀ z.2) : ℂ))) ∧
      (printedMap θ a z).2 = ((r ^ (2 * Real.pi / θ) : ℝ) : ℂ) * (Circle.exp (2 * Real.pi / θ * secAngle φ₀ z.2) : ℂ) := by
  obtain ⟨h1, -, -⟩ := tan_half_add_sub hz (rad_nonneg z.2)
  have hc : 0 < Real.cos (rad z.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, rad_nonneg z.2], rad_lt z.2⟩
  have hs : 0 ≤ Real.sin (rad z.2) := Real.sin_nonneg_of_nonneg_of_le_pi (rad_nonneg _) (by linarith [rad_lt z.2, Real.pi_pos])
  have hy : (coords (particleChart θ φ₀ z)).2 = polarVec (rad z.2) (secAngle φ₀ z.2) := by rw [particleChart_apply]; rfl
  have h1' : Real.cos (rad z.2) + Real.cos (z.1 - a) ≠ 0 := by linarith
  refine ⟨_, div_nonneg hs h1.le, ?_, ?_⟩
  · rw [hy]
    simp only [flatMap, coverMap, adsCoverMap, angle_mk, space_mk, adsRad_polarVec (rad_nonneg _) (rad_lt _), printedMap]
    refine Prod.ext ?_ ?_
    · simp only; field_simp; ring
    · simp only
      rw [polarVec, ← map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      have e : (1 + 1 / Real.cos (rad z.2) * Real.cos (z.1 - a))⁻¹ * Real.tan (rad z.2) =
          Real.sin (rad z.2) / (Real.cos (z.1 - a) + Real.cos (rad z.2)) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp; ring
      rw [e]
  · rw [printedMap, ← coe_secAngle φ₀ z.2, AddCircle.toCircle_apply_mk]

omit hθ in
/-- **On the slice `τ = a` the printed coordinates centred at `(a, apex)` are `(0, ζ)`**, `ζ` the coordinate `zetaMap` of the
atlas: there `|z| = sin σ/(1 + cos σ) = tan(σ/2)`. -/
theorem printedMap_slice (a : ℝ) (x : SphHemiCone θ) : printedMap θ a (a, x) = (0, zetaMap θ x) := by
  obtain ⟨-, h, -⟩ := tan_half_add_sub (τ := 0) (σ := rad x) (by rw [abs_zero, zero_add]; exact rad_lt x) (rad_nonneg x)
  rw [Real.sin_zero, zero_div, zero_add, zero_add] at h
  simp only [printedMap, zetaMap, sub_self, Real.sin_zero, zero_div, h]

/-! ### Two of them, at two points of the line -/

theorem deriv_eq_zero_of_even {f : ℝ → ℝ} (he : ∀ s, f (-s) = f s) (hd : DifferentiableAt ℝ f 0) : HasDerivAt f 0 0 := by
  have h1 := hd.hasDerivAt
  have h2 : HasDerivAt (fun s => f (-s)) (deriv f 0 * -1) 0 := by
    refine HasDerivAt.comp (h₂ := f) (0 : ℝ) ?_ (hasDerivAt_neg (0 : ℝ))
    simpa using h1
  simp only [he] at h2
  have h3 := h1.unique h2
  rwa [show deriv f 0 = 0 by linarith] at h1

/-- A `C²` even function is `f(0) + O(s²)`. -/
theorem contDiffAt_two_false {f : ℝ → ℝ} (he : ∀ s, f (-s) = f s) {m β : ℝ} (hm : 0 < m) (hβ : β < 2)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), m * |s| ^ β ≤ |f s - f 0|) : ¬ ContDiffAt ℝ 2 f 0 := fun hc => by
  have h0 := deriv_eq_zero_of_even he (hc.differentiableAt (by norm_num))
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := hc.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K, t, ht, hK⟩ := h1.exists_lipschitzOnWith
  have hd : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ f s :=
    ((hc.of_le (m := 1) (by norm_num)).eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and (Filter.Eventually.and ht h))
  have hf0 : fderiv ℝ f 0 = 0 := by rw [h0.hasFDerivAt.fderiv]; ext; simp
  have key : ∀ s, 0 < s → s < ε → m ≤ K * s ^ (2 - β) := fun s hs hsε => by
    have h2 : ∀ u ∈ Icc (-s) s, u ∈ ball (0 : ℝ) ε := fun u hu => by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; exact (abs_le.2 hu).trans_lt hsε
    have h3 := (convex_Icc (-s) s).norm_image_sub_le_of_norm_fderiv_le (f := f) (𝕜 := ℝ) (C := K * s)
      (fun u hu => (hb u (h2 u hu)).1) (fun u hu => by
        have := hK.dist_le_mul u (hb u (h2 u hu)).2.1 0 (hb 0 (mem_ball_self hε)).2.1
        rw [hf0, dist_zero_right, dist_zero_right, Real.norm_eq_abs u] at this
        exact this.trans (mul_le_mul_of_nonneg_left (abs_le.2 hu) K.2)) (x := 0) (y := s) ⟨by linarith, hs.le⟩ ⟨by linarith, le_rfl⟩
    have h4 := (hb s (h2 s ⟨by linarith, le_rfl⟩)).2.2
    rw [Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_of_pos hs] at h3
    rw [abs_of_pos hs] at h4
    have h5 := Real.rpow_pos_of_pos hs β
    refine le_of_mul_le_mul_right ?_ h5
    rw [mul_assoc, ← Real.rpow_add hs, sub_add_cancel, Real.rpow_two]
    calc m * s ^ β ≤ K * s * s := h4.trans h3
      _ = K * s ^ 2 := by ring
  have hc' : ContinuousAt (fun s : ℝ => (K : ℝ) * s ^ (2 - β)) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
  have h6 : ∀ᶠ s in 𝓝 (0 : ℝ), (K : ℝ) * s ^ (2 - β) < m := hc'.eventually (gt_mem_nhds (by
    show (K : ℝ) * (0 : ℝ) ^ (2 - β) < m
    rw [Real.zero_rpow (by linarith), mul_zero]; exact hm))
  obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff_ball.1 h6
  have h8 : 0 < min ε δ := lt_min hε hδ
  have h9 := h7 (min ε δ / 2) (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos h8)]; linarith [min_le_right ε δ])
  exact absurd (key _ (half_pos h8) (by linarith [min_le_left ε δ])) (not_le.2 h9)

/-- A differentiable even function is `f(0) + o(s)`. -/
theorem differentiableAt_false {f : ℝ → ℝ} (he : ∀ s, f (-s) = f s) {m β : ℝ} (hm : 0 < m) (hβ : β ≤ 1)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), m * |s| ^ β ≤ |f s - f 0|) : ¬ DifferentiableAt ℝ f 0 := fun hd => by
  have h0 := (hasDerivAt_iff_isLittleO.1 (deriv_eq_zero_of_even he hd)).def (half_pos hm)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and h0)
  set s := min ε 1 / 2 with hs
  have hs0 : 0 < s := half_pos (lt_min hε one_pos)
  obtain ⟨h1, h2⟩ := hb s (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hs0]; linarith [min_le_left ε 1])
  simp only [sub_zero, smul_zero, Real.norm_eq_abs] at h2
  rw [abs_of_pos hs0] at h1 h2
  have h3 : s ≤ s ^ β := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ β := Real.rpow_le_rpow_of_exponent_ge hs0 (by linarith [min_le_right ε 1]) hβ
  nlinarith

/-- The change of the printed coordinates centred at `(a, apex)` to those centred at `(b, apex)`, on the slice
`t = 0`: `t′` as a function of a real `ζ = s`. -/
theorem printed_change {a b : ℝ} {s : ℝ} (hs : |s| < 1) :
    (printedMap θ b ((printedChart θ a).symm (0, (s : ℂ)))).1 =
      Real.sin (a - b) / (Real.cos (a - b) - 1 + 2 / (1 + (|s| ^ (2 * Real.pi / θ)⁻¹) ^ 2)) := by
  have hq : |((0 : ℝ), (s : ℂ)).1| + ‖((0 : ℝ), (s : ℂ)).2‖ ^ (2 * Real.pi / θ)⁻¹ < 1 := by
    simp only [abs_zero, zero_add, Complex.norm_real, Real.norm_eq_abs]
    exact Real.rpow_lt_one (abs_nonneg _) hs (inv_pos.2 (exponent_pos (θ := θ)))
  show Real.sin ((printedInv θ a (0, (s : ℂ))).1 - b) / (Real.cos ((printedInv θ a (0, (s : ℂ))).1 - b) +
    Real.cos (rad (printedInv θ a (0, (s : ℂ))).2)) = _
  rw [rad_printedInv a hq]
  have h1 : (printedInv θ a (0, (s : ℂ))).1 = a := by
    simp only [printedInv, zero_add, zero_sub, Real.arctan_neg, add_neg_cancel, add_zero]
  have h2 : printedRad θ (0, (s : ℂ)) = 2 * Real.arctan (|s| ^ (2 * Real.pi / θ)⁻¹) := by
    simp only [printedRad, zero_add, zero_sub, Real.arctan_neg, Complex.norm_real, Real.norm_eq_abs]; ring
  rw [h1, h2, Real.cos_two_mul, Real.cos_sq_arctan]
  congr 1; ring

/-- **The coordinates of § 6.1 centred at two different points of the line are not `C²` compatible**, `θ < 2π`; they
are not `C¹` compatible if `θ ≤ π`. At the centre of the first one the change of charts is not `C²`, and it is not
differentiable if `θ ≤ π`. -/
theorem printed_incompatible (hθ2 : θ < 2 * Real.pi) {a b : ℝ} (hab : a ≠ b) (hab' : |a - b| < Real.pi / 2) :
    ((a, apex) ∈ (printedChart θ a).source ∧ (a, apex) ∈ (printedChart θ b).source) ∧
    ¬ ContDiffAt ℝ 2 (fun q => printedChart θ b ((printedChart θ a).symm q)) (printedChart θ a (a, apex)) ∧
    (θ ≤ Real.pi → ¬ DifferentiableAt ℝ (fun q => printedChart θ b ((printedChart θ a).symm q))
      (printedChart θ a (a, apex))) := by
  have hr0 : rad (apex : SphHemiCone θ) = 0 := rad_eq_zero.2 rfl
  have hπ := Real.pi_pos
  obtain ⟨k1, k2⟩ := abs_lt.1 hab'
  set f : ℝ → ℝ := fun s => (printedMap θ b ((printedChart θ a).symm (0, (s : ℂ)))).1 with hf
  set S := Real.sin (a - b) with hS
  set C := Real.cos (a - b) with hC
  have hC0 : 0 < C := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hC1 : C ≤ 1 := Real.cos_le_one _
  have hS0 : 0 < |S| := by
    refine abs_pos.2 fun h => hab ?_
    have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h
    linarith
  -- an even function
  set F : ℝ → ℝ := fun s => S / (C - 1 + 2 / (1 + (|s| ^ (2 * Real.pi / θ)⁻¹) ^ 2)) with hF
  have hFe : ∀ s, F (-s) = F s := fun s => by simp only [hF, abs_neg]
  have hfF : f =ᶠ[𝓝 0] F := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with s hs
    exact printed_change (by simpa using hs)
  have hFl : ∀ᶠ s in 𝓝 (0 : ℝ), |S| / 4 * |s| ^ (2 * (2 * Real.pi / θ)⁻¹) ≤ |F s - F 0| := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with s hs
    have hs1 : |s| < 1 := by simpa using hs
    set r := |s| ^ (2 * Real.pi / θ)⁻¹ with hr
    have hrn : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
    have hr1 : r < 1 := Real.rpow_lt_one (abs_nonneg _) hs1 (inv_pos.2 (exponent_pos (θ := θ)))
    have hr2 : |s| ^ (2 * (2 * Real.pi / θ)⁻¹) = r ^ 2 := by
      rw [mul_comm, Real.rpow_mul (abs_nonneg _), Real.rpow_two]
    have hF0 : F 0 = S / (C + 1) := by
      simp only [hF, abs_zero, Real.zero_rpow (inv_pos.2 (exponent_pos (θ := θ))).ne']
      norm_num; congr 1; ring
    have hr3 : r ^ 2 ≤ 1 := by nlinarith
    have hp : 0 < 1 + r ^ 2 := by positivity
    have hD : 0 < C * (1 + r ^ 2) + (1 - r ^ 2) := by nlinarith [mul_pos hC0 hp]
    have e1 : F s - F 0 = S * (2 * r ^ 2 / ((C + 1) * (C * (1 + r ^ 2) + (1 - r ^ 2)))) := by
      rw [hF0]
      show S / (C - 1 + 2 / (1 + r ^ 2)) - _ = _
      have e2 : C - 1 + 2 / (1 + r ^ 2) = (C * (1 + r ^ 2) + (1 - r ^ 2)) / (1 + r ^ 2) := by field_simp; ring
      have hC2 : C + 1 ≠ 0 := by linarith
      rw [e2]
      field_simp; ring
    rw [e1, hr2, abs_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hS0.le
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by norm_num) (by positivity)]
    have h4 : (C + 1) * (C * (1 + r ^ 2) + (1 - r ^ 2)) ≤ 8 := by
      have h5 : C * (1 + r ^ 2) + (1 - r ^ 2) ≤ 2 := by nlinarith [sq_nonneg r]
      nlinarith
    nlinarith [sq_nonneg r]
  have hβ : 2 * (2 * Real.pi / θ)⁻¹ = θ / Real.pi := by rw [inv_div]; field_simp
  rw [hβ] at hFl
  have hin : ContDiff ℝ ∞ fun s : ℝ => ((0, (s : ℂ)) : ℝ × ℂ) := contDiff_const.prodMk Complex.ofRealCLM.contDiff
  have hin2 : ContDiff ℝ 2 fun s : ℝ => ((0, (s : ℂ)) : ℝ × ℂ) := contDiff_const.prodMk Complex.ofRealCLM.contDiff
  have hin0 : ((0, ((0 : ℝ) : ℂ)) : ℝ × ℂ) = (0, 0) := by simp
  refine ⟨⟨?_, ?_⟩, ?_, fun hle => ?_⟩
  · rw [mem_printedChart_source, hr0, sub_self, abs_zero]; linarith
  · rw [mem_printedChart_source, hr0, add_zero]; exact hab'
  · rw [printedChart_centre]
    intro hc
    refine contDiffAt_two_false hFe (div_pos hS0 four_pos) ((div_lt_iff₀ hπ).2 hθ2) hFl ?_
    refine ContDiffAt.congr_of_eventuallyEq ?_ hfF.symm
    rw [← hin0] at hc
    have h9 := ContDiffAt.comp (g := fun q => printedChart θ b ((printedChart θ a).symm q)) (0 : ℝ) hc hin2.contDiffAt
    exact h9.fst
  · rw [printedChart_centre]
    intro hc
    refine differentiableAt_false hFe (div_pos hS0 four_pos) ((div_le_one hπ).2 hle) hFl ?_
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hfF.symm
    rw [← hin0] at hc
    have h9 := DifferentiableAt.comp (g := fun q => printedChart θ b ((printedChart θ a).symm q)) (0 : ℝ) hc
      (hin.differentiable infty_ne 0)
    exact h9.fst

/-- **The same in `M`**: `x` a point of a particle of cone angle `θ < 2π`, `g` an isometry of record of a neighbourhood
of `x` onto an open part of `𝒫_θ`, `g x = (a, apex)`. The printed coordinates about the line of `x`, centred at `x` and at
any other point `(b, apex)` of the line, `|a − b| < π/2`, are two charts at `x` whose change is not `C²`. -/
theorem printed_incompatible_of_isIso {M : Type*} [TopologicalSpace M] {g : OpenPartialHomeomorph M (ParticleSpace θ)}
    (hθ2 : θ < 2 * Real.pi) {x : M} (hx : x ∈ g.source) {a b : ℝ} (hgx : g x = (a, apex)) (hab : a ≠ b)
    (hab' : |a - b| < Real.pi / 2) :
    x ∈ (g.trans (printedChart θ a)).source ∧ x ∈ (g.trans (printedChart θ b)).source ∧
      ¬ ContDiffAt ℝ 2 (fun q => g.trans (printedChart θ b) ((g.trans (printedChart θ a)).symm q))
        (g.trans (printedChart θ a) x) := by
  obtain ⟨⟨h1, h2⟩, h3, -⟩ := printed_incompatible hθ2 hab hab'
  refine ⟨?_, ?_, fun hc => h3 ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, by show g x ∈ (printedChart θ a).source; rw [hgx]; exact h1⟩
  · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, by show g x ∈ (printedChart θ b).source; rw [hgx]; exact h2⟩
  · have e : g.trans (printedChart θ a) x = printedChart θ a (a, apex) := congrArg (printedChart θ a) hgx
    rw [e] at hc
    refine hc.congr_of_eventuallyEq ?_
    have h4 := (printedChart θ a).continuousAt_symm ((printedChart θ a).map_source h1)
    rw [ContinuousAt, (printedChart θ a).left_inv h1] at h4
    filter_upwards [h4.eventually (g.open_target.mem_nhds (hgx ▸ g.map_source hx))] with q hq
    show printedChart θ b ((printedChart θ a).symm q) = printedChart θ b (g (g.symm ((printedChart θ a).symm q)))
    rw [g.right_inv hq]

end Printed

/-! ## 6. Instances -/

section Instances

/-- **Instance**: on `𝒫_θ`, any `θ > 0`, the static time is `C^∞` everywhere, the points of the line included. -/
theorem contMDiff_time (θ : ℝ) [Fact (0 < θ)] :
    letI := smoothStructure (isParticleStructure_particle (θ := θ))
    ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun z : ParticleSpace θ => z.1 := by
  letI := smoothStructure (isParticleStructure_particle (θ := θ))
  exact fun x => (contMDiffAt_of_time isParticleStructure_particle
    (g := OpenPartialHomeomorph.refl _) (SingularChartStructure.isIso_refl (particleStructure θ)) (x := x) trivial (u := fun s => s)
    contDiffAt_id (Eventually.of_forall fun _ => rfl)).1

/-- **Instance**, all the hypotheses at once: a Fuchsian spacetime `M`, Hausdorff, with a Cauchy surface, a point `x` of a
particle of cone angle `π/2` and a chart `g` at `x` into `𝒫_{π/2}`. `M` is a `C^∞` manifold; near `x` the time of `g` is
`C^∞` across the line; two of the printed systems of coordinates at `x` are not `C²` compatible. -/
theorem exists_smoothStructure_instance : haveI : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (A : SingularKStructure (-1) (ℝ × S₀)) (C : Causal.Causality (ℝ × S₀))
      (S : Set (ℝ × S₀)) (hA : A.IsParticleStructure) (x : ℝ × S₀)
      (g : OpenPartialHomeomorph (ℝ × S₀) (ParticleSpace (Real.pi / 2))),
      T2Space (ℝ × S₀) ∧ A.IsCauchySurfaceFor C S ∧ x ∈ A.sing ∧ x ∈ g.source ∧ g x = (0, apex) ∧
      A.IsIso (particleStructure (Real.pi / 2)) g ∧
      (letI := smoothStructure hA
       IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ (ℝ × S₀) ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun y => (g y).1) x) ∧
      x ∈ (g.trans (printedChart (Real.pi / 2) 0)).source ∧ x ∈ (g.trans (printedChart (Real.pi / 2) 1)).source ∧
      ¬ ContDiffAt ℝ 2 (fun q => g.trans (printedChart (Real.pi / 2) 1) ((g.trans (printedChart (Real.pi / 2) 0)).symm q))
        (g.trans (printedChart (Real.pi / 2) 0) x) := by
  haveI : Fact (0 < Real.pi / 2) := ⟨by positivity⟩
  obtain ⟨S₀, _, A, C, S, x, g, h1, hA, h2, -, h3, h4, h5, h6, -⟩ := exists_particleChart_instance
  have hπ := Real.pi_gt_three
  refine ⟨S₀, inferInstance, A, C, S, hA, x, g, h1, h2, h3, h4, h5, h6, ⟨isManifold hA, ?_⟩,
    printed_incompatible_of_isIso (by linarith) h4 h5 zero_ne_one (by rw [zero_sub, abs_neg, abs_one]; linarith)⟩
  exact (contMDiffAt_of_time hA h6 h4 (u := fun s => s) contDiffAt_id (Eventually.of_forall fun _ => rfl)).1

end Instances

end GX.ParticleAtlas
