import GX.Lorentz.TimeSmoothLines

/-!
# BBS § 6.1 and § 6.3: the `C^∞` structures of a singular AdS spacetime with particles, one for each exponent of the coordinate `ζ` at the lines

Target `T-bbs-s6-stablecausal-full`, paper `bbs`; `GX/Lorentz/SingularDomination.lean` uses it for `bbsrem:stablecausal`. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. No label is marked. **0 `sorry`**, standard axioms only.

> Consider the map `z → ζ = z^{1/α}` […]. Observe that all these local coordinates define a differentiable atlas on the topological
> manifold `M` for which the AdS metric on the regular part is smooth. (l.2299–2313)

## Main declarations

`A` is a particle structure at κ = −1 on `M`, any cone angles; `𝒫_θ = ℝ × H_θ` has the coordinates `(t, σ, φ)`, the static time, the
distance to the line, the direction in `ℝ/θℤ`.
* `Exponent`: a function `β` with `β(θ) > 0` for `θ > 0`. `printed`: `β(θ) = 2π/θ`, the `1/α` of l.2299. **`ofRecord`**: `2π/θ` for `θ < 2π`, `2`
  for `θ ≥ 2π`; `one_lt_ofRecord`.
* **`zetaChartB β θ`**: the coordinates `(t, ζ)`, `ζ = tan(σ/2)^{β(θ)} e^{2πiφ/θ}`, of `𝒫_θ` (`norm_zetaChartB`). It is `GX.ParticleAtlas.zetaChart`
  followed by `powMod s : ζ ↦ |ζ|^{s−1} ζ`, `s = β(θ)θ/2π`; `norm_fderiv_powMod`, its differential.
* **`smoothAtlasB β A`**, **`smoothStructureB β hA`**, **`isManifoldB`**: the charts to `ũAdS₃` and the charts `(t, ζ)` make `M` a `C^∞` manifold.
  `exists_affineB`: at a line the changes are `(t, ζ) ↦ (t + k, uζ)`, `|u| = 1`. `smoothStructureB_printed`: for `printed` it is
  `GX.ParticleAtlas.smoothStructure`.
* **What does not depend on `β`.** `contDiffAt_change_regular`: off the lines, the `C^∞` structure; `isSmoothAt_iffB`: the functions `C^∞` there.
  `contMDiffAt_of_timeB`: the `C^∞` functions of `t` alone near a line are `C^∞` at the line. `IsSmoothTimeFunctionOn.contMDiffB`: so are the time
  functions of `GX.TimeSmoothLines`, on all of `M`. `contMDiffAt_lineCurveB`: the lines are `C^∞` curves.
* `smoothAtlasB_subset_maximalAtlas`: only the values of `β` at the cone angles of `M` count. **`smoothAtlasB_ofRecord_subset`**: for angles `< 2π`
  the structure of record is `GX.ParticleAtlas.smoothStructure`.
* **`IsDegenerate β A`**: `β(θ) > 1` at the cone angles `θ` of `M`. `isDegenerate_ofRecord`: always for `ofRecord`. `isDegenerate_printed_iff`: for
  `printed`, if and only if all the angles are `< 2π`.

## The proof

`powMod s` is a homeomorphism of the unit disk, `C^∞` off `0`, with inverse `powMod s⁻¹`, and it commutes with the rotations. So at a line the
changes of charts keep their form, and off the lines a chart for `β` is one of `GX.ParticleAtlas.smoothAtlas` followed by a diffeomorphism.

## Hypothesis checklist

| the paper | here |
|---|---|
| a line of mass `m`, `α = 1 − m > 0` (l.2297–2298) | ✓ any cone angle `θ = 2πα > 0` |
| `ζ = z^{1/α}` (l.2299) | ⚠ the argument of `ζ` is the printed one, the modulus is `tan(σ/2)^β`; `β = 1/α` for `α < 1`, where the text constructs `ζ`; for `α ≥ 1` a choice, DEC-345 (b) |
| « a differentiable atlas » (l.2312) | ✓ `isManifoldB`, for every `β` |
| « for which the AdS metric on the regular part is smooth » (l.2313) | ⚠ the charts to `ũAdS₃` are in every atlas; no metric is written |

## SCOPE (disclosed)

* **(a) The choice.** For `θ ≥ 2π` the exponent `2` is not in the text. The condition used is `β > 1`, as the cones of `g₀` then degenerate
  at the lines as in l.2405–2406, and only then (`GX.SingularDomination.isDegenerate_iff_closure`). By hand, two exponents that differ at a
  cone angle of `M` give two different maximal atlases, since the change `ζ ↦ |ζ|^{s−1} ζ`,
  `s ≠ 1`, or its inverse has an exponent `< 1` and is not differentiable at `0`; whether the manifolds are diffeomorphic
  is not stated.
* **(b) The angle `2π`.** A line declared singular with the angle `2π` has `β = 2` here. By hand: with `β = 1` this is the smooth structure of
  `AdS₃`, `g₀` is `C^∞` across the line and its cones do not degenerate; so the structure of record is not that of `AdS₃` there.
* **(c) The static time**, not the printed one: SCOPE (a) of `GX.ParticleAtlas`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open Bundle Set Filter Topology Metric TopologicalSpace
open scoped ContDiff Manifold
open GX.SurgeryKey GX.SlicePush GX.SingularChartStructure GX.AdSCover GX.SphHemiCone GX.TimeStep
open GX.ParticleSplitting GX.ParticleAtlas GX.TimeAcrossLines GX.TimeSmoothLines

namespace GX.ExponentAtlas

/-! ## 1. A change of the modulus -/

/-- `ζ ↦ |ζ|^{s-1} ζ`, a homeomorphism of the open unit disk, `C^∞` off `0`, which commutes with the rotations. -/
def powMod (s : ℝ) (ζ : ℂ) : ℂ := ((‖ζ‖ ^ (s - 1) : ℝ) : ℂ) * ζ

theorem powMod_zero (s : ℝ) : powMod s 0 = 0 := mul_zero _

theorem norm_powMod {s : ℝ} (hs : 0 < s) (ζ : ℂ) : ‖powMod s ζ‖ = ‖ζ‖ ^ s := by
  rcases eq_or_ne ζ 0 with rfl | h
  · rw [powMod_zero, norm_zero, Real.zero_rpow hs.ne']
  · have h1 := norm_pos_iff.2 h
    rw [powMod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h1.le _), Real.rpow_sub_one h1.ne',
      div_mul_cancel₀ _ h1.ne']

theorem powMod_eq_zero {s : ℝ} (hs : 0 < s) {ζ : ℂ} : powMod s ζ = 0 ↔ ζ = 0 := by
  rw [← norm_eq_zero, norm_powMod hs, Real.rpow_eq_zero (norm_nonneg _) hs.ne', norm_eq_zero]

theorem powMod_rot (s : ℝ) (u : Circle) (ζ : ℂ) : powMod s (u * ζ) = u * powMod s ζ := by
  rw [powMod, powMod, norm_mul, Circle.norm_coe, one_mul]; ring

theorem powMod_powMod {s t : ℝ} (hs : 0 < s) (hst : s * t = 1) (ζ : ℂ) : powMod t (powMod s ζ) = ζ := by
  rcases eq_or_ne ζ 0 with rfl | h
  · rw [powMod_zero, powMod_zero]
  · have h1 := norm_pos_iff.2 h
    rw [powMod, norm_powMod hs, powMod, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_mul h1.le, ← Real.rpow_add h1,
      show s * (t - 1) + (s - 1) = 0 by linarith, Real.rpow_zero, Complex.ofReal_one, one_mul]

theorem contDiffAt_powMod (s : ℝ) {ζ : ℂ} (h : ζ ≠ 0) : ContDiffAt ℝ ∞ (powMod s) ζ := by
  have h1 : ContDiffAt ℝ ∞ (fun ζ : ℂ => ‖ζ‖ ^ (s - 1)) ζ :=
    (contDiffAt_norm ℝ h).rpow_const_of_ne (norm_ne_zero_iff.2 h)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ζ h1).mul contDiffAt_id

theorem continuous_powMod {s : ℝ} (hs : 0 < s) : Continuous (powMod s) := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  rcases eq_or_ne ζ 0 with rfl | h
  · rw [ContinuousAt, powMod_zero, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_powMod hs]
    have := (continuous_norm (E := ℂ)).tendsto 0 |>.rpow_const (Or.inr hs.le) (p := s)
    simpa [Real.zero_rpow hs.ne'] using this
  · exact (contDiffAt_powMod s h).continuousAt

/-- **The differential of `ζ ↦ |ζ|^{s-1} ζ`** at `ζ ≠ 0` multiplies the lengths by `s |ζ|^{s-1}` along `ζ` and by `|ζ|^{s-1}` across. -/
theorem norm_fderiv_powMod {s : ℝ} (hs : 0 < s) {ζ : ℂ} (h : ζ ≠ 0) (u : ℂ) :
    (min s 1 * ‖ζ‖ ^ (s - 1)) ^ 2 * ‖u‖ ^ 2 ≤ ‖fderiv ℝ (powMod s) ζ u‖ ^ 2 ∧
      ‖fderiv ℝ (powMod s) ζ u‖ ^ 2 ≤ (max s 1 * ‖ζ‖ ^ (s - 1)) ^ 2 * ‖u‖ ^ 2 := by
  have hn := norm_pos_iff.2 h
  set k := ‖ζ‖ ^ (s - 1) with hk
  -- `|ζ|^{s-1}` as a power of `|ζ|²`
  have e : powMod s = fun ζ : ℂ => ((‖ζ‖ ^ 2) ^ ((s - 1) / 2)) • ζ := funext fun ζ => by
    rw [powMod, Complex.real_smul, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 3; push_cast; ring
  have h1 : HasFDerivAt (fun ζ : ℂ => (‖ζ‖ ^ 2) ^ ((s - 1) / 2)) _ ζ :=
    ((hasStrictFDerivAt_norm_sq ζ).hasFDerivAt).rpow_const (Or.inl (pow_pos hn 2).ne')
  have h2 := h1.smul (hasFDerivAt_id ζ)
  have hp : (‖ζ‖ ^ 2) ^ ((s - 1) / 2) = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, hk]; congr 1; push_cast; ring
  have hp' : (‖ζ‖ ^ 2) ^ ((s - 1) / 2 - 1) = k / ‖ζ‖ ^ 2 := by
    rw [Real.rpow_sub_one (pow_pos hn 2).ne', hp]
  have h3 : fderiv ℝ (powMod s) ζ u = k • (u + ((s - 1) * inner ℝ ζ u / ‖ζ‖ ^ 2) • ζ) := by
    rw [e]
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h2.fderiv).trans ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, id, hp, hp', smul_eq_mul, nsmul_eq_mul,
      smul_add, smul_smul]
    congr 2
    push_cast; field_simp
  have h4 : ‖fderiv ℝ (powMod s) ζ u‖ ^ 2 = k ^ 2 * (‖u‖ ^ 2 + (s ^ 2 - 1) * (inner ℝ ζ u / ‖ζ‖) ^ 2) := by
    rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_comm ζ u]
    field_simp; ring
  have h5 : (inner ℝ ζ u / ‖ζ‖) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [div_pow, div_le_iff₀ (pow_pos hn 2), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by rw [mul_comm]; exact abs_real_inner_le_norm ζ u) 2
  have h6 := sq_nonneg (inner ℝ ζ u / ‖ζ‖)
  rw [h4, mul_pow, mul_pow, mul_comm (min s 1 ^ 2), mul_comm (max s 1 ^ 2), mul_assoc, mul_assoc]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg k)
  · rcases le_total s 1 with h7 | h7
    · rw [min_eq_left h7]; nlinarith [mul_nonneg (show 0 ≤ 1 - s ^ 2 by nlinarith) (sub_nonneg.2 h5)]
    · rw [min_eq_right h7]; nlinarith [mul_nonneg (show 0 ≤ s ^ 2 - 1 by nlinarith) h6]
  · rcases le_total s 1 with h7 | h7
    · rw [max_eq_right h7]; nlinarith [mul_nonneg (show 0 ≤ 1 - s ^ 2 by nlinarith) h6]
    · rw [max_eq_left h7]; nlinarith [mul_nonneg (show 0 ≤ s ^ 2 - 1 by nlinarith) (sub_nonneg.2 h5)]

/-- `powMod s` on the open unit disk. -/
def powPH (s : ℝ) (hs : 0 < s) : OpenPartialHomeomorph ℂ ℂ where
  toFun := powMod s
  invFun := powMod s⁻¹
  source := ball 0 1
  target := ball 0 1
  map_source' ζ h := by
    rw [mem_ball_zero_iff] at h ⊢; rw [norm_powMod hs]; exact Real.rpow_lt_one (norm_nonneg _) h hs
  map_target' ζ h := by
    rw [mem_ball_zero_iff] at h ⊢; rw [norm_powMod (inv_pos.2 hs)]; exact Real.rpow_lt_one (norm_nonneg _) h (inv_pos.2 hs)
  left_inv' ζ _ := powMod_powMod hs (mul_inv_cancel₀ hs.ne') ζ
  right_inv' ζ _ := powMod_powMod (inv_pos.2 hs) (inv_mul_cancel₀ hs.ne') ζ
  open_source := isOpen_ball
  open_target := isOpen_ball
  continuousOn_toFun := (continuous_powMod hs).continuousOn
  continuousOn_invFun := (continuous_powMod (inv_pos.2 hs)).continuousOn

/-- An exponent for each cone angle: near a line of angle `θ`, `|ζ| = tan(σ/2)^{β(θ)}`. -/
structure Exponent where
  toFun : ℝ → ℝ
  pos : ∀ θ, 0 < θ → 0 < toFun θ

instance : CoeFun Exponent fun _ => ℝ → ℝ := ⟨Exponent.toFun⟩

/-- The printed exponent `1/α = 2π/θ` (l.2299). -/
def printed : Exponent := ⟨fun θ => 2 * Real.pi / θ, fun _ h => div_pos (by positivity) h⟩

/-- **The exponent of record**: the printed one for `θ < 2π`, and `2` for `θ ≥ 2π`. -/
def ofRecord : Exponent := ⟨fun θ => if θ < 2 * Real.pi then 2 * Real.pi / θ else 2, fun θ h => by
  split_ifs
  · exact div_pos (by positivity) h
  · exact two_pos⟩

theorem one_lt_ofRecord {θ : ℝ} (hθ : 0 < θ) : 1 < ofRecord θ := by
  show 1 < if θ < 2 * Real.pi then 2 * Real.pi / θ else 2
  split_ifs with h
  · exact (one_lt_div hθ).2 h
  · exact one_lt_two

/-- **The coordinates `(t, ζ)`, `ζ = tan(σ/2)^{β(θ)} e^{2πiφ/θ}`, of `𝒫_θ`.** -/
def zetaChartB (β : Exponent) (θ : ℝ) [hθ : Fact (0 < θ)] : OpenPartialHomeomorph (ParticleSpace θ) (ℝ × ℂ) :=
  (zetaChart θ).trans ((OpenPartialHomeomorph.refl ℝ).prod
    (powPH (β θ * θ / (2 * Real.pi)) (div_pos (mul_pos (β.pos θ hθ.out) hθ.out) (by positivity))))

theorem zetaChartB_apply (β : Exponent) (θ : ℝ) [hθ : Fact (0 < θ)] (z : ParticleSpace θ) :
    zetaChartB β θ z = (z.1, powMod (β θ * θ / (2 * Real.pi)) (zetaMap θ z.2)) := rfl

/-- `|ζ| = tan(σ/2)^{β(θ)}`. -/
theorem norm_zetaChartB (β : Exponent) (θ : ℝ) [hθ : Fact (0 < θ)] (z : ParticleSpace θ) :
    ‖(zetaChartB β θ z).2‖ = Real.tan (rad z.2 / 2) ^ (β θ) := by
  rw [zetaChartB_apply]
  show ‖powMod _ _‖ = _
  rw [norm_powMod (div_pos (mul_pos (β.pos θ hθ.out) hθ.out) (by positivity)), norm_zetaMap,
    ← Real.rpow_mul (tan_half_mem (rad_nonneg _) (rad_lt _)).1]
  congr 1
  have := hθ.out.ne'
  have := Real.pi_ne_zero
  field_simp

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {β : Exponent}

/-- The atlas: `GX.ParticleAtlas.smoothAtlas` with the exponent `β`. -/
def smoothAtlasB (β : Exponent) (A : SingularKStructure (-1) M) : Set (OpenPartialHomeomorph M (ℝ × ℂ)) :=
  {f | (∃ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ ∧
      f = Γ.trans adsHomeo.toOpenPartialHomeomorph) ∨
    ∃ (θ : ℝ) (_ : Fact (0 < θ)) (g : OpenPartialHomeomorph M (ParticleSpace θ)),
      A.IsIso (particleStructure θ) g ∧ f = g.trans (zetaChartB β θ)}

theorem zetaChartB_source (β : Exponent) (θ : ℝ) [hθ : Fact (0 < θ)] : (zetaChartB β θ).source = univ := by
  refine eq_univ_of_forall fun z => ?_
  rw [zetaChartB, OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [zetaChart_source]; trivial, ?_⟩
  rw [mem_preimage, OpenPartialHomeomorph.prod_source]
  exact ⟨trivial, by simpa [zetaChart_apply, powPH] using norm_zetaMap_lt z.2⟩

/-- With the printed exponent it is `GX.ParticleAtlas.smoothAtlas`. -/
theorem zetaChartB_printed (θ : ℝ) [hθ : Fact (0 < θ)] : zetaChartB printed θ = zetaChart θ := by
  have e : printed θ * θ / (2 * Real.pi) = 1 := by
    show 2 * Real.pi / θ * θ / (2 * Real.pi) = 1
    have := hθ.out.ne'
    have := Real.pi_ne_zero
    field_simp
  have h1 : ∀ ζ : ℂ, powMod 1 ζ = ζ := fun ζ => by simp [powMod]
  refine OpenPartialHomeomorph.ext _ _ (fun z => ?_) (fun q => ?_) (by rw [zetaChartB_source, zetaChart_source])
  · rw [zetaChartB_apply, e, h1]; rfl
  · show (zetaChart θ).symm (q.1, powMod (printed θ * θ / (2 * Real.pi))⁻¹ q.2) = _
    rw [e, inv_one, h1]

theorem smoothAtlasB_printed (A : SingularKStructure (-1) M) : smoothAtlasB printed A = smoothAtlas A := by
  ext f
  simp only [smoothAtlasB, smoothAtlas, zetaChartB_printed]

theorem trans_adsHomeo_memB {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) :
    Γ.trans adsHomeo.toOpenPartialHomeomorph ∈ smoothAtlasB β A := Or.inl ⟨Γ, hΓ, rfl⟩

theorem trans_zetaChartB_mem {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}
    (hg : A.IsIso (particleStructure θ) g) : g.trans (zetaChartB β θ) ∈ smoothAtlasB β A := Or.inr ⟨θ, hθ, g, hg, rfl⟩

theorem trans_zetaChartB_source {θ : ℝ} [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)) :
    (g.trans (zetaChartB β θ)).source = g.source := by
  rw [OpenPartialHomeomorph.trans_source, zetaChartB_source, preimage_univ, inter_univ]

/-- **The lines are straight in the charts**: `ζ = 0`. -/
theorem snd_eq_zero_iffB {θ : ℝ} [hθ : Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)}
    (hg : A.IsIso (particleStructure θ) g) {y : M} (hy : y ∈ g.source) :
    ((g.trans (zetaChartB β θ)) y).2 = 0 ↔ y ∈ A.sing := by
  rw [← snd_eq_zero_iff hg hy]
  exact powMod_eq_zero (div_pos (mul_pos (β.pos θ hθ.out) hθ.out) (by positivity))

/-- At a point of a line the change of charts is a translation of `t` and a rotation of `ζ`, for every exponent. -/
theorem exists_affineB (β : Exponent) {θ : ℝ} [Fact (0 < θ)] (hA : A.IsParticleStructure)
    {g g' : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g)
    (hg' : A.IsIso (particleStructure θ) g') {x : M} (hx : x ∈ g.source) (hx' : x ∈ g'.source) (hxs : x ∈ A.sing) :
    ∃ (k : ℝ) (u : Circle), ∀ᶠ y in 𝓝 x,
      zetaChartB β θ (g' y) = ((zetaChartB β θ (g y)).1 + k, (u : ℂ) * (zetaChartB β θ (g y)).2) := by
  obtain ⟨k, u, h⟩ := exists_affine hA hg hg' hx hx' hxs
  refine ⟨k, u, h.mono fun y hy => ?_⟩
  rw [zetaChart_apply, zetaChart_apply] at hy
  rw [zetaChartB_apply, zetaChartB_apply]
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
  refine Prod.ext h1 ?_
  show powMod _ (zetaMap θ (g' y).2) = u * powMod _ (zetaMap θ (g y).2)
  rw [← powMod_rot]; exact congrArg _ h2

theorem exists_mem_smoothAtlasB (β : Exponent) (hA : A.IsParticleStructure) (x : M) : ∃ f ∈ smoothAtlasB β A, x ∈ f.source := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨θ, hθ, g, -, h1, -, -, h2, -⟩ := ParticleChart.exists_particleChart hA hx univ_mem 0
    exact ⟨_, Or.inr ⟨θ, hθ, g, h2, rfl⟩, by
      rw [OpenPartialHomeomorph.trans_source, zetaChartB_source, preimage_univ, inter_univ]; exact h1⟩
  · obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
    exact ⟨_, Or.inl ⟨Γ, hΓ, rfl⟩, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩⟩

/-- **`M` as a manifold, for the exponent `β`.** -/
@[reducible] def smoothStructureB (β : Exponent) (hA : A.IsParticleStructure) : ChartedSpace (ℝ × ℂ) M where
  atlas := smoothAtlasB β A
  chartAt x := (exists_mem_smoothAtlasB β hA x).choose
  mem_chart_source x := (exists_mem_smoothAtlasB β hA x).choose_spec.2
  chart_mem_atlas x := (exists_mem_smoothAtlasB β hA x).choose_spec.1

/-- A chart of `smoothAtlasB β A` is one of `smoothAtlas A`, followed off the lines by a diffeomorphism. -/
theorem exists_factor {β : Exponent} {f : OpenPartialHomeomorph M (ℝ × ℂ)} (hf : f ∈ smoothAtlasB β A) {x : M}
    (hx : x ∈ f.source) (hxs : x ∉ A.sing) : ∃ f₀ ∈ smoothAtlas A, ∃ R : OpenPartialHomeomorph (ℝ × ℂ) (ℝ × ℂ),
      f = f₀.trans R ∧ x ∈ f₀.source ∧ ContDiffAt ℝ ∞ R (f₀ x) ∧ ContDiffAt ℝ ∞ R.symm (f x) := by
  rcases hf with ⟨Γ, hΓ, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩
  · exact ⟨_, trans_adsHomeo_mem hΓ, OpenPartialHomeomorph.refl _, (OpenPartialHomeomorph.trans_refl _).symm, hx, contDiffAt_id, contDiffAt_id⟩
  · have hxg : x ∈ g.source := by rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.1
    have h0 : ((g.trans (zetaChart θ)) x).2 ≠ 0 := fun h => hxs ((snd_eq_zero_iff hg hxg).1 h)
    have hs : 0 < β θ * θ / (2 * Real.pi) := div_pos (mul_pos (β.pos θ hθ.out) hθ.out) (by positivity)
    refine ⟨_, trans_zetaChart_mem hg, (OpenPartialHomeomorph.refl ℝ).prod (powPH _ hs),
      (OpenPartialHomeomorph.trans_assoc _ _ _).symm, by rwa [trans_zetaChart_source], ?_, ?_⟩
    · exact contDiffAt_fst.prodMk ((contDiffAt_powMod _ h0).comp _ contDiffAt_snd)
    · have h1 : ((g.trans (zetaChartB β θ)) x).2 ≠ 0 := fun h => by
        have h2 : ‖powMod (β θ * θ / (2 * Real.pi)) ((g.trans (zetaChart θ)) x).2‖ = 0 := norm_eq_zero.2 h
        rw [norm_powMod hs] at h2
        exact (Real.rpow_pos_of_pos (norm_pos_iff.2 h0) _).ne' h2
      exact contDiffAt_fst.prodMk ((contDiffAt_powMod _ h1).comp _ contDiffAt_snd)

/-- **At the regular points the charts of any two exponents `β`, `β'` are `C^∞` compatible**: off the lines the `C^∞` structure does not
depend on the exponent. -/
theorem contDiffAt_change_regular {β' : Exponent} (hA : A.IsParticleStructure) {f f' : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hf' : f' ∈ smoothAtlasB β' A) {x : M} (hx : x ∈ f.source) (hx' : x ∈ f'.source)
    (hxs : x ∉ A.sing) : ContDiffAt ℝ ∞ (fun q => f' (f.symm q)) (f x) := by
  obtain ⟨f₀, h0, R, rfl, hx0, -, hR⟩ := exists_factor hf hx hxs
  obtain ⟨f₀', h0', R', rfl, hx0', hR', -⟩ := exists_factor hf' hx' hxs
  have h1 := contDiffAt_change hA h0 h0' hx0 hx0'
  have e : R.symm ((f₀.trans R) x) = f₀ x := R.left_inv (by rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.2)
  have h2 : ContDiffAt ℝ ∞ (fun q => f₀' (f₀.symm (R.symm q))) ((f₀.trans R) x) :=
    ContDiffAt.comp (g := fun q => f₀' (f₀.symm q)) _ (by rw [e]; exact h1) hR
  refine ContDiffAt.comp (g := R') _ ?_ h2
  show ContDiffAt ℝ ∞ R' (f₀' (f₀.symm (R.symm ((f₀.trans R) x))))
  rw [e, f₀.left_inv hx0]; exact hR'

/-- **The changes of charts are `C^∞`**, at the points of the lines too, for every exponent. -/
theorem contDiffAt_changeB (β : Exponent) (hA : A.IsParticleStructure) {f f' : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hf' : f' ∈ smoothAtlasB β A) {x : M} (hx : x ∈ f.source) (hx' : x ∈ f'.source) :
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
    have hxg : x ∈ g.source := by rw [OpenPartialHomeomorph.trans_source] at hx; exact hx.1
    have hxg' : x ∈ g'.source := by rw [OpenPartialHomeomorph.trans_source] at hx'; exact hx'.1
    obtain ⟨L, _, C, Δ, hv, -⟩ := hA x hxs
    obtain rfl : θ = θ' := (ParticleChart.coneAngle_eq_of_isIso hg hxg hxs hv).1.symm.trans
      (ParticleChart.coneAngle_eq_of_isIso hg' hxg' hxs hv).1
    obtain ⟨k, u, h⟩ := exists_affineB β hA hg hg' hxg hxg' hxs
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 + k, (u : ℂ) * q.2) :=
      (contDiff_fst.add contDiff_const).prodMk (contDiff_const.mul contDiff_snd)
    refine h1.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually h, (g.trans (zetaChartB β θ)).open_target.mem_nhds
      ((g.trans (zetaChartB β θ)).map_source hx)] with q h2 h3
    have h4 : zetaChartB β θ (g ((g.trans (zetaChartB β θ)).symm q)) = q := (g.trans (zetaChartB β θ)).right_inv h3
    rw [h4] at h2; exact h2
  · exact contDiffAt_change_regular hA hf hf' hx hx' hxs

local notation "𝓜" => 𝓘(ℝ, ℝ × ℂ)

theorem isManifoldB (β : Exponent) (hA : A.IsParticleStructure) : letI := smoothStructureB β hA; IsManifold 𝓜 ∞ M := by
  letI := smoothStructureB β hA
  refine isManifold_of_contDiffOn _ _ _ fun f f' hf hf' => ?_
  rintro q ⟨hq, -⟩
  have hq : q ∈ (f.symm.trans f').source := hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  have h := contDiffAt_changeB β hA hf hf' (f.map_target hq.1) hq.2
  rw [f.right_inv hq.1] at h
  exact h.contDiffWithinAt

theorem smoothStructureB_printed (hA : A.IsParticleStructure) : smoothStructureB printed hA = smoothStructure hA := by
  have key : ∀ (S S' : Set (OpenPartialHomeomorph M (ℝ × ℂ))) (_ : S = S') (h : ∀ x, ∃ f ∈ S, x ∈ f.source)
      (h' : ∀ x, ∃ f ∈ S', x ∈ f.source),
      (⟨S, fun x => (h x).choose, fun x => (h x).choose_spec.2, fun x => (h x).choose_spec.1⟩ : ChartedSpace (ℝ × ℂ) M) =
        ⟨S', fun x => (h' x).choose, fun x => (h' x).choose_spec.2, fun x => (h' x).choose_spec.1⟩ := by
    rintro S _ rfl h h'; rfl
  exact key _ _ (smoothAtlasB_printed A) (exists_mem_smoothAtlasB printed hA) (exists_mem_smoothAtlas hA)

/-! ## 4. `C^∞` functions, for every exponent -/

section Functions

variable {T : M → ℝ} {x : M}

theorem contMDiffAt_chartB (β : Exponent) (hA : A.IsParticleStructure) {f : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ smoothAtlasB β A) (hx : x ∈ f.source) :
    letI := smoothStructureB β hA
    ContMDiffAt 𝓜 𝓘(ℝ, ℝ × ℂ) ∞ f x := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hf) hx

/-- **« `C^∞` off the lines » is the same for every exponent**: at a regular point it is `GX.TimeStep.IsSmoothAt`. -/
theorem isSmoothAt_iffB (β : Exponent) (hA : A.IsParticleStructure) (hx : x ∉ A.sing) :
    letI := smoothStructureB β hA
    IsSmoothAt A T x ↔ ContMDiffAt 𝓜 𝓘(ℝ, ℝ) ∞ T x := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
  set f := Γ.trans adsHomeo.toOpenPartialHomeomorph with hf
  have hfA : f ∈ smoothAtlasB β A := trans_adsHomeo_memB hΓ
  have hxf : x ∈ f.source := by rw [hf, OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩
  have e : f x = planeC (coords (Γ x)) := rfl
  constructor
  · intro h
    have h1 : ContDiffAt ℝ ∞ (fun q => readIn T Γ (planeC.symm q)) (f x) := by
      refine ContDiffAt.comp (g := readIn T Γ) _ ?_ planeC.symm.contDiff.contDiffAt
      rw [e, ContinuousLinearEquiv.symm_apply_apply]; exact h Γ hΓ hxΓ
    refine (h1.contMDiffAt.comp x (contMDiffAt_chartB β hA hfA hxf)).congr_of_eventuallyEq ?_
    filter_upwards [f.open_source.mem_nhds hxf] with y hy
    show T y = T (f.symm (f y))
    rw [f.left_inv hy]
  · intro h
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓜 ∞ f.symm (f x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hfA) (f.map_source hxf)
    have h2 : ContDiffAt ℝ ∞ (T ∘ f.symm) (planeC (coords (Γ x))) :=
      (ContMDiffAt.comp (f x) (by rw [f.left_inv hxf]; exact h) h1).contDiffAt
    refine isSmoothAt_of_chart hΓ hxΓ ?_
    have h3 : ContDiffAt ℝ ∞ (fun p => readIn T Γ (planeC.symm (planeC p))) (coords (Γ x)) :=
      ContDiffAt.comp (g := fun q => readIn T Γ (planeC.symm q)) _ h2 planeC.contDiff.contDiffAt
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h3

/-- **A `C^∞` function of the time alone near a point of a line is `C^∞` there, for every exponent.** -/
theorem contMDiffAt_of_timeB (β : Exponent) (hA : A.IsParticleStructure) {θ : ℝ} [Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) (hx : x ∈ g.source) {u : ℝ → ℝ}
    (hu : ContDiffAt ℝ ∞ u (g x).1) (h : ∀ᶠ y in 𝓝 x, T y = u (g y).1) :
    letI := smoothStructureB β hA
    ContMDiffAt 𝓜 𝓘(ℝ, ℝ) ∞ T x := by
  letI := smoothStructureB β hA
  have h1 := contMDiffAt_chartB β hA (trans_zetaChartB_mem hg) (by rwa [trans_zetaChartB_source])
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => u q.1) ((g.trans (zetaChartB β θ)) x) :=
    ContDiffAt.comp (g := u) _ hu contDiffAt_fst
  exact (h2.contMDiffAt.comp x h1).congr_of_eventuallyEq h

/-- **The time functions of `GX.TimeSmoothLines` are `C^∞` on `M`, the lines included, for every exponent.** -/
theorem _root_.GX.TimeSmoothLines.IsSmoothTimeFunctionOn.contMDiffB {hA : A.IsParticleStructure}
    (hT : IsSmoothTimeFunctionOn hA T) (β : Exponent) :
    letI := smoothStructureB β hA
    ContMDiff 𝓜 𝓘(ℝ, ℝ) ∞ T := by
  letI := smoothStructureB β hA
  intro x
  by_cases hx : x ∈ A.sing
  · obtain ⟨θ, hθ, g, hg, hxg, u, h1, -, h3⟩ := hT.time x hx
    exact contMDiffAt_of_timeB β hA hg hxg h1 h3
  · exact (isSmoothAt_iffB β hA hx).1 ((isSmoothAt_iff hA hx).2 (hT.contMDiff x))

/-- **The lines are `C^∞` curves, for every exponent** (« perfectly smooth », l.2407). -/
theorem contMDiffAt_lineCurveB (β : Exponent) (hA : A.IsParticleStructure) {θ : ℝ} [Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g) {s : ℝ} (hs : (s, apex) ∈ g.target) :
    letI := smoothStructureB β hA
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓜 ∞ (fun r => g.symm (r, apex)) s := by
  letI := smoothStructureB β hA
  haveI := isManifoldB β hA
  set f := g.trans (zetaChartB β θ) with hf
  have hfx : ∀ r, (r, apex) ∈ g.target → g.symm (r, apex) ∈ f.source ∧ f (g.symm (r, apex)) = (r, 0) := fun r hr => by
    refine ⟨by rw [hf, trans_zetaChartB_source]; exact g.map_target hr, ?_⟩
    show zetaChartB β θ (g (g.symm (r, apex))) = (r, 0)
    rw [g.right_inv hr, zetaChartB_apply, zetaMap_eq_zero.2 rfl, powMod_zero]
  have hcp : Continuous fun r : ℝ => ((r, apex) : ParticleSpace θ) := by fun_prop
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓜 ∞ f.symm (s, 0) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (trans_zetaChartB_mem hg))
      (by rw [← (hfx s hs).2]; exact f.map_source (hfx s hs).1)
  have h2 : ContDiffAt ℝ ∞ (fun r : ℝ => ((r, 0) : ℝ × ℂ)) s := contDiffAt_id.prodMk contDiffAt_const
  refine (h1.comp s h2.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hcp.continuousAt.eventually (g.open_target.mem_nhds hs)] with r hr
  show g.symm (r, apex) = f.symm (r, 0)
  rw [← (hfx r hr).2, f.left_inv (hfx r hr).1]

end Functions

/-! ## 5. The exponents for which the cones of `g₀` degenerate at the lines -/

/-- **`1 < β(θ)` at the cone angles `θ` of the lines of `A`.** -/
def IsDegenerate (β : Exponent) (A : SingularKStructure (-1) M) : Prop :=
  ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g →
    (∃ x ∈ g.source, x ∈ A.sing) → 1 < β θ

/-- Only the exponents of the cone angles count: if `β` and `β'` agree at them, the two atlases define the same `C^∞` structure. -/
theorem smoothAtlasB_subset_maximalAtlas {β' : Exponent} (hA : A.IsParticleStructure)
    (h : ∀ (θ : ℝ) [Fact (0 < θ)] (g : OpenPartialHomeomorph M (ParticleSpace θ)), A.IsIso (particleStructure θ) g →
      (∃ x ∈ g.source, x ∈ A.sing) → β θ = β' θ) :
    letI := smoothStructureB β' hA
    smoothAtlasB β A ⊆ IsManifold.maximalAtlas 𝓜 ∞ M := by
  letI := smoothStructureB β' hA
  haveI := isManifoldB β' hA
  -- near a singular point a chart for `β` is one for `β'`
  have key : ∀ f ∈ smoothAtlasB β A, ∀ x ∈ f.source, x ∈ A.sing → f ∈ smoothAtlasB β' A := by
    rintro f (⟨Γ, hΓ, rfl⟩ | ⟨θ, hθ, g, hg, rfl⟩) x hx hxs
    · exact trans_adsHomeo_memB hΓ
    · have hxg : x ∈ g.source := by rwa [trans_zetaChartB_source] at hx
      have e : zetaChartB β θ = zetaChartB β' θ := by
        have := h θ g hg ⟨x, hxg, hxs⟩
        simp only [zetaChartB, this]
      rw [e]; exact trans_zetaChartB_mem hg
  intro f hf
  rw [IsManifold.mem_maximalAtlas_iff]
  intro f' hf'
  have hf' : f' ∈ smoothAtlasB β' A := hf'
  have h1 : ∀ q ∈ (f.symm.trans f').source, ContDiffAt ℝ ∞ (f.symm.trans f') q := fun q hq => by
    rw [OpenPartialHomeomorph.trans_source] at hq
    have hx := f.map_target hq.1
    have h1 : ContDiffAt ℝ ∞ (fun q => f' (f.symm q)) (f (f.symm q)) := by
      by_cases hxs : f.symm q ∈ A.sing
      · exact contDiffAt_changeB β' hA (key f hf _ hx hxs) hf' hx hq.2
      · exact contDiffAt_change_regular hA hf hf' hx hq.2 hxs
    rw [f.right_inv hq.1] at h1
    exact h1
  have h2 : ∀ q ∈ (f'.symm.trans f).source, ContDiffAt ℝ ∞ (f'.symm.trans f) q := fun q hq => by
    rw [OpenPartialHomeomorph.trans_source] at hq
    have hx := f'.map_target hq.1
    have h1 : ContDiffAt ℝ ∞ (fun q => f (f'.symm q)) (f' (f'.symm q)) := by
      by_cases hxs : f'.symm q ∈ A.sing
      · exact contDiffAt_changeB β' hA hf' (key f hf _ hq.2 hxs) hx hq.2
      · exact contDiffAt_change_regular hA hf' hf hx hq.2 hxs
    rw [f'.right_inv hq.1] at h1
    exact h1
  constructor <;> rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  · exact ⟨fun q hq => (h1 q hq.1).contDiffWithinAt, fun q hq => (h2 q hq.1).contDiffWithinAt⟩
  · exact ⟨fun q hq => (h2 q hq.1).contDiffWithinAt, fun q hq => (h1 q hq.1).contDiffWithinAt⟩

/-- The exponent of record is one, for every `A`: any cone angles, `2π` included. -/
theorem isDegenerate_ofRecord (A : SingularKStructure (-1) M) : IsDegenerate ofRecord A :=
  fun _ hθ _ _ _ => one_lt_ofRecord hθ.out

/-- **The printed exponent is one if and only if every cone angle is `< 2π`.** -/
theorem isDegenerate_printed_iff (hA : A.IsParticleStructure) : IsDegenerate printed A ↔ A.IsMassiveParticleStructure := by
  have key : ∀ θ : ℝ, 0 < θ → (1 < printed θ ↔ θ < 2 * Real.pi) := fun θ h => one_lt_div h
  constructor
  · intro h x hx
    obtain ⟨θ, hθ, g, hang, hxg, -, -, hg, -⟩ := ParticleChart.exists_particleChart hA hx univ_mem 0
    obtain ⟨L, _, C, Δ, hv, h2⟩ := hA x hx
    exact ⟨L, _, C, Δ, hv, h2, by rw [hang L _ C Δ hv]; exact (key θ hθ.out).1 (h θ g hg ⟨x, hxg, hx⟩)⟩
  · rintro h θ hθ g hg ⟨x, hxg, hx⟩
    obtain ⟨L, _, C, Δ, hv, -, h2⟩ := h x hx
    rw [(ParticleChart.coneAngle_eq_of_isIso hg hxg hx hv).1] at h2
    exact (key θ hθ.out).2 h2

/-- **For cone angles `< 2π` the exponent of record gives the `C^∞` structure `GX.ParticleAtlas.smoothStructure`**, that of the printed
exponent. -/
theorem smoothAtlasB_ofRecord_subset (hA : A.IsMassiveParticleStructure) :
    letI := smoothStructure hA.isParticleStructure
    smoothAtlasB ofRecord A ⊆ IsManifold.maximalAtlas 𝓜 ∞ M := by
  rw [← smoothStructureB_printed]
  refine smoothAtlasB_subset_maximalAtlas hA.isParticleStructure fun θ hθ g hg hx => ?_
  have h := (isDegenerate_printed_iff hA.isParticleStructure).2 hA θ g hg hx
  exact if_pos ((one_lt_div hθ.out).1 h)

end GX.ExponentAtlas
