import GX.BBS.ConeSlice
import GX.Lorentz.SmoothGraph

/-!
# The slices of the cylindrical neighbourhoods of the interaction `p₀` in `e(Σ)` are `C^∞` (BBS § 7.2)

Research target `T-bbs-s7-cone-slice-smooth` (`roadmap/roadmap.toml`), point (3) of `T-bbs-s7-smooth-slices`; `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042–3050); no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only.

> … whose intersection with the regular part […] is a smooth embedded space-like surface. (l.2368–2369)

`GX/BBS/ConeSlice.lean` builds, for an HS-sphere `Σ` as in `GX.SurgeryKey.surgery_key`, the cylindrical neighbourhoods `C₀` of the vertex `p₀` of `e(Σ)`, with the slices `S₋⁰`, `S₊⁰`, matched to `{|t − t₀| < δ, σ < R}` of the model `𝒫_θ` of a massive particle by a collar `Ψ`. There `S±⁰` are space-like surfaces of record, `C¹` off the lines. Here they are smooth space-like surfaces, `GX.SmoothGraph.IsSmoothSpacelikeSurface`: `C^∞` off the lines. Nothing else is changed.

## Main declarations

* **`IsSmoothConeSlice`**: every field of `GX.ConeSlice.IsConeSlice`, and `S₋⁰`, `S₊⁰` smooth space-like surfaces of `e(Σ)`.
* **`exists_isSmoothConeSlice`**, for every collar `Ψ` which is a cone map: they exist for all `0 < δ < R < π/2`; in any neighbourhood `O` of `p₀` there is one `r₀` such that for all `0 < δ < R ≤ r₀` they exist with `closure C₀ ⊆ O`. **`cone_slice_smooth`**: the same under the hypotheses of `GX.SurgeryKey.surgery_key`, one `N` and one `Ψ` for all `δ`, `R`. The quantifiers are those of `GX.ConeSlice.exists_isConeSlice` and `GX.ConeSlice.cone_slice`.
* `notMem_slices`: `p₀` is on neither slice, for any `IsConeSlice` with `δ > 0`.
* `smoothCapFun`, `eventually_exists_isCapProfile_smooth`, `exists_isCut_smooth`: the `C^∞` profile.
* `exists_isSpacelikeSmooth_radial`: a radial graph `t = G(σ)`, `G` of class `C^∞`, `|G′| < 1`, in any chart into `𝒫_α` of any singular structure at `κ = −1`, is a `C^∞` space-like surface near each of its regular points. `isSmoothSpacelikeSurface_slice`: the sets `GX.ConeSlice.slice`.
* **Instance** `instance_cone_slice_smooth`: every `θ > 0`, three singular lines, `δ = 1/2`, `R = 1`.

## The proof

*The profile.* `F` is the minimum of the level `a_c(σ) = arccos(cos c cos σ)` and of `δ`, smoothed by `GX.SmoothGraph.smin`, which is `C^∞` and has the bounds of the `C¹` minimum: so all the inequalities of `GX.RadialGraph.IsCapProfile` hold with the same proofs, and `GX.ConeSlice.isConeSlice_of_cut` takes this `F` unchanged.
*The slices.* Near a regular point `S±⁰` is `t = t₀ ± F(σ)` in the collar, or `t = t₀ ± a_c(σ)` in the chart of `GX.ConeValue.exists_cone_chart` about its ray. The point is not over the axis of `𝒫_θ`, `𝒫_α`, since it is regular; there `σ` is `C^∞` in the gnomonic coordinate of the hemisphere and `GX.SmoothGraph.hasSmoothSlope_radial_singular` applies.
*The vertex.* `e(Σ)` has no Causality of record, because of `p₀`. None is used: the clause `C^∞` is a clause on charts, local, and is proved in `e(Σ)` itself, at the points of `S±⁰`, which are not `p₀` (`notMem_slices`); the clauses closed, edgeless, locally acausal are those of `GX.ConeSlice.isSpacelikeSurface_slice`, proved off `p₀` and carried to `e(Σ)`, where `S±⁰` are closed.

## Hypothesis checklist

| the target | here |
|---|---|
| the statement of `GX.ConeSlice.cone_slice`, `exists_isConeSlice` | ✓ the same hypotheses and quantifiers |
| every clause kept | ✓ `IsSmoothConeSlice` extends `IsConeSlice` |
| one `N`, one `Ψ`, one `r₀` | ✓ for all `δ`, `R` |
| `S₋⁰`, `S₊⁰` smooth space-like surfaces of `e(Σ)` | ✓ `IsSmoothSpacelikeSurface (B.kSuspStructure (-1))` |
| the instance for every `θ > 0` | ✓ |

## SCOPE (disclosed)

* **(a) The corollary l.3042–3050 is not proved**: nothing on `M`.
* **(b) At the singular lines** `S±⁰` have no tangent plane condition: « smooth » is a clause on the regular part, as in l.2368. Near a singular line `S±⁰` is the graph of `a_c(σ)`, `σ` the distance to the axis, in the chart of `GX.ConeValue.exists_cone_chart`, and `a_c` is even and `C^∞`; this is not stated of the surfaces.
* **(c)** SCOPE (b), (c), (d) of `GX/BBS/ConeSlice.lean` hold here: `S±⁰`, `C₀` depend on `δ`, `R` and on `F`; no causal property in the large.
* **(d) Copies.** The proofs on `smoothCapFun` are those of `GX.RadialGraph` on `capFun`, and the charts of `isSmoothSpacelikeSurface_slice` those of `GX.ConeSlice.isSpacelikeSurface_slice`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The section on the profile is the probe `smooth_cap` of `campaign/T-bbs-s7-cone-slice/AUDIT-1.json`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal
open GX.AnnulusIso GX.DeSitterSide GX.EndsProjective GX.SurgeryKey GX.SurgeryExample GX.SphHemiCone GX.AnnulusCollar GX.ConeValue
open GX.RadialGraph GX.SlicePush GX.SingularChartStructure GX.SmoothGraph GX.ConeSlice
open GX.AnnulusNormalForm (leafSign)

namespace GX.ConeSliceSmooth

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The order `C^∞`; the scope `ContDiff` is not opened, since it takes the letter `ω`. -/
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-! ## 1. The `C^∞` profile -/

section Profile

/-- The level `a_c(σ) = arccos(cos c cos σ)` is `C^∞`: `cos c cos σ` stays in `]−1, 1[`. -/
theorem contDiff_levelAngle_infty {c : ℝ} (h0 : 0 < c) (h1 : c < Real.pi / 2) : ContDiff ℝ ∞ (levelAngle c) := by
  refine contDiff_iff_contDiffAt.2 fun σ => ?_
  have h3 : 0 < 1 - (Real.cos c * Real.cos σ) ^ 2 := (sq_nonneg _).trans_lt (level_sq_lt h0 h1 σ)
  exact ContDiffAt.comp (g := Real.arccos) σ (Real.contDiffAt_arccos
    (fun e => by rw [e] at h3; norm_num at h3) (fun e => by rw [e] at h3; norm_num at h3))
    (contDiff_const.mul Real.contDiff_cos).contDiffAt

variable {c δ σ₁ η : ℝ}

/-- `m_η(a_c, δ)` between `σ₁` and `π/2`, continued by `a_c` and by `δ`: `GX.RadialGraph.capFun` with the
`C^∞` minimum of `GX.SmoothGraph.smin` in the place of the `C¹` one. -/
def smoothCapFun (c δ σ₁ η σ : ℝ) : ℝ :=
  if σ ≤ σ₁ then levelAngle c σ else if σ < Real.pi / 2 then smin η (levelAngle c σ) δ else δ

/-- The three inequalities which make `smoothCapFun` a cap profile, with `σ₂ = δ − 2η`. -/
theorem isCapProfile_smoothCapFun (h0 : 0 < c) (hδ : δ < Real.pi / 2) (hcδ : c < δ) (hη : 0 < η)
    (hσ₁ : 0 < σ₁) (k1 : levelAngle c σ₁ + η ≤ δ) (k2 : σ₁ < δ - 2 * η)
    (k3 : δ + η ≤ levelAngle c (δ - 2 * η)) :
    ContDiff ℝ ∞ (smoothCapFun c δ σ₁ η) ∧ IsCapProfile c δ σ₁ (δ - 2 * η) (smoothCapFun c δ σ₁ η) := by
  have h1 : c < Real.pi / 2 := hcδ.trans hδ
  have hp := Real.pi_pos
  set F := smoothCapFun c δ σ₁ η with hF
  have hmono := monotoneOn_levelAngle h0 h1
  have hF1 : ∀ σ ≤ σ₁, F σ = levelAngle c σ := fun σ hσ => if_pos hσ
  -- on `]0, π/2[`, `F = m_η(a_c, δ)`
  have hF2 : ∀ σ, 0 < σ → σ < Real.pi / 2 → F σ = smin η (levelAngle c σ) δ := fun σ h h' => by
    rcases le_or_gt σ σ₁ with h2 | h2
    · have h3 := hmono ⟨h.le, by linarith⟩ ⟨hσ₁.le, by linarith⟩ h2
      rw [hF1 σ h2, smin_eq_min hη (by rw [abs_of_nonpos (by linarith)]; linarith),
        min_eq_left (by linarith)]
    · rw [hF, smoothCapFun, if_neg h2.not_ge, if_pos h']
  have hF3 : ∀ σ, δ - 2 * η ≤ σ → F σ = δ := fun σ hσ => by
    by_cases h : σ < Real.pi / 2
    · have h2 : δ + η ≤ levelAngle c σ :=
        k3.trans (hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hσ)
      rw [hF2 σ (by linarith) h, smin_eq_min hη (by rw [abs_of_nonneg (by linarith)]; linarith),
        min_eq_right (by linarith)]
    · rw [hF, smoothCapFun, if_neg (by linarith), if_neg h]
  have hev1 : ∀ σ < σ₁, F =ᶠ[𝓝 σ] levelAngle c := fun σ hσ => by
    filter_upwards [Iio_mem_nhds hσ] with x hx using hF1 x (le_of_lt hx)
  have hev2 : ∀ σ, 0 < σ → σ < Real.pi / 2 → F =ᶠ[𝓝 σ] fun σ => smin η (levelAngle c σ) δ :=
    fun σ h h' => by filter_upwards [Ioo_mem_nhds h h'] with x hx using hF2 x hx.1 hx.2
  have hev3 : ∀ σ, δ - 2 * η < σ → F =ᶠ[𝓝 σ] fun _ => δ := fun σ hσ => by
    filter_upwards [Ioi_mem_nhds hσ] with x hx using hF3 x (le_of_lt hx)
  have hC : ContDiff ℝ ∞ fun σ => smin η (levelAngle c σ) δ :=
    contDiff_smin.comp ((contDiff_levelAngle_infty h0 h1).prodMk contDiff_const)
  have hder : ∀ σ, 0 < σ → σ < Real.pi / 2 → deriv F σ =
      smoothWeight η (δ - levelAngle c σ) * deriv (levelAngle c) σ := fun σ h h' => by
    rw [(hev2 σ h h').deriv_eq]
    have h2 := (((contDiff_levelAngle h0 h1).differentiable one_ne_zero) σ).hasDerivAt
    have h3 := (hasFDerivAt_smin (η := η) (levelAngle c σ, δ)).comp_hasDerivAt σ
      (h2.prodMk (hasDerivAt_const σ δ))
    rw [show deriv (fun σ => smin η (levelAngle c σ) δ) σ = _ from h3.deriv]
    simp
  have hslope : ∀ σ, |deriv F σ| < 1 ∧ (0 ≤ σ → 0 ≤ deriv F σ) := fun σ => by
    rcases lt_or_ge σ σ₁ with h | h
    · rw [(hev1 σ h).deriv_eq]
      exact ⟨abs_deriv_levelAngle_lt h0 h1 σ,
        fun h2 => deriv_levelAngle_nonneg h0 h1 ⟨h2, by linarith⟩⟩
    by_cases h' : σ < Real.pi / 2
    · have hw := smoothWeight_mem η (δ - levelAngle c σ)
      rw [hder σ (by linarith) h']
      refine ⟨?_, fun h2 => mul_nonneg hw.1 (deriv_levelAngle_nonneg h0 h1 ⟨h2, by linarith⟩)⟩
      rw [abs_mul, abs_of_nonneg hw.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans_lt (abs_deriv_levelAngle_lt h0 h1 σ)
    · rw [(hev3 σ (by linarith)).deriv_eq]; simp
  have hsm : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun σ => by
    rcases lt_or_ge σ σ₁ with h | h
    · exact (contDiff_levelAngle_infty h0 h1).contDiffAt.congr_of_eventuallyEq (hev1 σ h)
    by_cases h' : σ < Real.pi / 2
    · exact hC.contDiffAt.congr_of_eventuallyEq (hev2 σ (by linarith) h')
    · exact contDiffAt_const.congr_of_eventuallyEq (hev3 σ (by linarith))
  refine ⟨hsm, hsm.of_le (by simp), fun σ => (hslope σ).1, fun σ => (hslope σ).2, hF1,
    hF3, fun σ hσ => ?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · -- above the cone
    have h3 : σ < Real.pi / 2 := hσ.trans hδ
    have h2 := lt_levelAngle h0 h1 h3
    rcases le_or_gt σ σ₁ with h4 | h4
    · rw [hF1 σ h4]; exact h2
    rcases le_or_gt (δ - 2 * η) σ with h | h
    · rw [hF3 σ h]; exact hσ
    rw [hF2 σ (by linarith) h3]
    rcases le_total (levelAngle c σ) (δ - η) with h' | h'
    · rw [smin_eq_min hη (by rw [abs_of_nonpos (by linarith)]; linarith), min_eq_left (by linarith)]
      exact h2
    · have h4 := (smin_mem hη (levelAngle c σ) δ).1
      have h5 : δ - η ≤ min (levelAngle c σ) δ := le_min h' (by linarith)
      linarith
  · rcases le_or_gt σ σ₁ with h | h
    · rw [hF1 σ h]
      linarith [hmono ⟨hσ, by linarith⟩ ⟨hσ₁.le, by linarith⟩ h]
    by_cases h' : σ < Real.pi / 2
    · rw [hF2 σ (by linarith) h']; exact (smin_mem hη _ _).2.trans (min_le_right _ _)
    · exact (hF3 σ (by linarith)).le
  · rcases le_or_gt σ σ₁ with h | h
    · exact (hF1 σ h).le
    rcases hσ.lt_or_eq with h' | rfl
    · rw [hF2 σ (by linarith) h']; exact (smin_mem hη _ _).2.trans (min_le_left _ _)
    · rw [levelAngle_pi_div_two, hF3 _ (by linarith)]; exact hδ.le

/-- **The `C^∞` form of `GX.RadialGraph.eventually_exists_isCapProfile`.** Given `0 < σ₁ < δ < π/2` and `T < 1`, for every small `c > 0` there are
`σ₂ ∈ ]σ₁, δ[` and a cap profile `F`, with `sin σ / sin F(σ) > T` for all `σ ∈ [σ₁, π/2]`: where `F`
is not `a_c`, the direction from the centre is far from the axis. -/
theorem eventually_exists_isCapProfile_smooth {T : ℝ} (hσ₁ : 0 < σ₁) (hσδ : σ₁ < δ) (hδ : δ < Real.pi / 2)
    (hT : T < 1) : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 < c ∧ c < δ ∧ ∃ σ₂ F, σ₁ < σ₂ ∧ σ₂ < δ ∧
      ContDiff ℝ ∞ F ∧ IsCapProfile c δ σ₁ σ₂ F ∧ ∀ σ ∈ Icc σ₁ (Real.pi / 2), T < Real.sin σ / Real.sin (F σ) := by
  have hp := Real.pi_pos
  have s1 : 0 < Real.sin σ₁ := Real.sin_pos_of_pos_of_lt_pi hσ₁ (by linarith)
  have hl : levelAngle 0 σ₁ = σ₁ := by
    rw [levelAngle, Real.cos_zero, one_mul, Real.arccos_cos hσ₁.le (by linarith)]
  have hc : Continuous fun c => levelAngle c σ₁ := by unfold levelAngle; fun_prop
  have e1 : ∀ᶠ c in 𝓝 (0 : ℝ), levelAngle c σ₁ < δ :=
    hc.continuousAt.eventually_lt continuousAt_const (by rwa [hl])
  have e2 : ∀ᶠ c in 𝓝 (0 : ℝ), T * Real.sin (levelAngle c σ₁) < Real.sin σ₁ :=
    (continuous_const.mul (Real.continuous_sin.comp hc)).continuousAt.eventually_lt
      continuousAt_const (by
        show T * Real.sin (levelAngle 0 σ₁) < Real.sin σ₁
        rw [hl]; exact mul_lt_of_lt_one_left s1 hT)
  have e3 : ∀ᶠ c in 𝓝 (0 : ℝ), c < δ := Iio_mem_nhds (hσ₁.trans hσδ)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds e3,
    self_mem_nhdsWithin] with c k1 k2 k3 h0
  have h0 : 0 < c := h0
  have h1 : c < Real.pi / 2 := k3.trans hδ
  -- the width `η`
  have hd : Continuous fun η => levelAngle c (δ - 2 * η) := by unfold levelAngle; fun_prop
  have f1 : ∀ᶠ η in 𝓝 (0 : ℝ), levelAngle c σ₁ + η < δ :=
    (by fun_prop : Continuous fun η : ℝ => levelAngle c σ₁ + η).continuousAt.eventually_lt
      continuousAt_const (by simpa using k1)
  have f2 : ∀ᶠ η in 𝓝 (0 : ℝ), σ₁ < δ - 2 * η :=
    continuousAt_const.eventually_lt
      (by fun_prop : Continuous fun η : ℝ => δ - 2 * η).continuousAt (by simpa using hσδ)
  have f3 : ∀ᶠ η in 𝓝 (0 : ℝ), δ + η < levelAngle c (δ - 2 * η) :=
    (by fun_prop : Continuous fun η : ℝ => δ + η).continuousAt.eventually_lt hd.continuousAt
      (by simpa using lt_levelAngle h0 h1 hδ)
  have f4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), levelAngle c σ₁ + η < δ ∧ σ₁ < δ - 2 * η ∧
      δ + η < levelAngle c (δ - 2 * η) := nhdsWithin_le_nhds (f1.and (f2.and f3))
  obtain ⟨η, ⟨g1, g2, g3⟩, hη⟩ := (f4.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  have ⟨hsm, hF⟩ := isCapProfile_smoothCapFun h0 hδ k3 hη hσ₁ g1.le g2 g3.le
  refine ⟨h0, k3, δ - 2 * η, _, g2, by linarith, hsm, hF, fun σ hσ => ?_⟩
  have hσ0 : 0 < σ := hσ₁.trans_le hσ.1
  have hle := hF.le_const σ hσ0.le
  have hle' := hF.le_level σ hσ.2
  have hpos : 0 < smoothCapFun c δ σ₁ η σ := by
    rcases lt_or_ge σ δ with h | h
    · exact hσ0.trans (hF.lt σ h)
    · rw [hF.eq_const σ (by linarith)]; linarith
  have hs : 0 < Real.sin (smoothCapFun c δ σ₁ η σ) := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith)
  have hs' : Real.sin (smoothCapFun c δ σ₁ η σ) ≤ Real.sin (levelAngle c σ) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith)
      (levelAngle_le_pi_div_two h0 h1 (abs_le.2 ⟨by linarith, hσ.2⟩)) hle'
  have h2 := lt_sin_div_of_le h0 h1 hσ₁ hσ.1 hσ.2 k2
  have h3 : 0 < Real.sin σ := Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [hσ.2])
  rw [lt_div_iff₀ hs]
  rcases le_or_gt T 0 with h | h
  · nlinarith
  · exact (mul_le_mul_of_nonneg_left hs' h.le).trans_lt h2

/-- **`C^∞` profiles with every clause of `GX.ConeSlice.IsCut` exist**, for every `0 < δ < R < π/2` and arbitrarily
small `c`. -/
theorem exists_isCut_smooth {T δ R : ℝ} (hT : T < 1) (hδ : 0 < δ) (hδR : δ < R) (hR : R < Real.pi / 2) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ∃ (c σ₁ σ₂ : ℝ) (F : ℝ → ℝ), c < c₀ ∧ ContDiff ℝ ∞ F ∧ IsCut T c δ σ₁ σ₂ R F := by
  have h1 := eventually_exists_isCapProfile_smooth (half_pos hδ) (half_lt_self hδ) (hδR.trans hR) hT
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc₀)
  obtain ⟨c, ⟨h3, h4, σ₂, F, h5, h6, hs, h7, h8⟩, h9⟩ := (h1.and h2).exists
  exact ⟨c, _, σ₂, F, h9, hs, h7, h3, h4, half_pos hδ, h5, h6, hδR, hR, h8⟩

end Profile

/-! ## 2. The slices are smooth space-like surfaces -/

section Slices

/-- **A radial graph is a `C^∞` space-like surface near its regular points**, in any singular structure at `κ = −1`, without a Causality: `Θ` an isomorphism of record into `𝒫_α`, `X` the graph `t = G(σ)` in the whole chart, `G` of class `C^∞`, `|G′| < 1`. The conclusion is the hypothesis of `GX.SmoothGraph.IsSpacelikeSmooth.of_local`. -/
theorem exists_isSpacelikeSmooth_radial {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {α : ℝ} [Fact (0 < α)] {Θ : OpenPartialHomeomorph M (ParticleSpace α)} (hΘ : A.IsIso (particleStructure α) Θ) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG' : ∀ s, |deriv G s| < 1)
    {X : Set M} (hX : ∀ z ∈ Θ.source, z ∈ X ↔ (Θ z).1 = G (rad (Θ z).2)) {z : M} (hz : z ∈ Θ.source) (hzs : z ∉ A.sing) :
    ∃ O : Set M, IsOpen O ∧ z ∈ O ∧ ∃ T : Set M, IsSpacelikeSmooth A T ∧ (X ∩ A.singᶜ) ∩ O ⊆ T ∧ T ∩ O ⊆ X ∩ A.singᶜ := by
  have hchart := ParticleChart.isStaticChart_of_isIso hΘ
  have hne : (Θ z).2 ≠ apex := fun h => hzs ((ParticleChart.mem_sing_iff_of_isIso hΘ hz).1 h)
  obtain ⟨Γ, U, i, hsec, hyU, u, N, hN, hu, hg⟩ := hasSmoothSlope_radial_singular hchart hz hne hG hG'
  set P := Θ.target ∩ Prod.snd ⁻¹' U with hPdef
  have hP : IsOpen P := Θ.open_target.inter (hsec.isOpen.preimage continuous_snd)
  have h1 := isSpacelikeSmooth_of_sector_graph hsec hN hu hP (S := X) fun p hp =>
    ⟨hp.2, (hg _ hp.2).1, by
      rw [hX _ (Θ.map_target hp.1), Θ.right_inv hp.1, ← (hg _ hp.2).2]
      show _ ↔ p.1 = G (dist p.2 apex)
      rw [dist_comm]; exact Iff.rfl⟩
  exact ⟨Θ.source ∩ Θ ⁻¹' P, Θ.isOpen_inter_preimage hP, ⟨hz, Θ.map_source hz, hyU⟩, _, h1,
    fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hsec.notMem_sing hw.2.1 hw.2.2.2⟩⟩

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}
variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {ω : S → 𝕄} {N K : Set S} {P : S × ℝ≥0 → ParticleSpace θ} {T c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {b : Bool}

/-- **`S±⁰` is a smooth space-like surface of `e(Σ)`** if the profile is `C^∞`. The clauses of record are the hypothesis `hrec`, given by `GX.ConeSlice.isSpacelikeSurface_slice`; what is proved is the clause `C^∞`. -/
theorem isSmoothSpacelikeSurface_slice [CompactSpace S] (hf : IsFrame B t₀ ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F) (hF : ContDiff ℝ ∞ F) (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S)))
    {Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} (e1 : Θ.source = suspCone N) (e2 : ∀ q ∈ N, ∀ r, 0 < r → Θ (Susp.mk (q, r)) = P (q, r)) (e3 : (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ) (hrec : (B.kSuspStructure (-1)).IsSpacelikeSurface (slice B t₀ ω N K P c F b)) :
    IsSmoothSpacelikeSurface (B.kSuspStructure (-1)) (slice B t₀ ω N K P c F b) := by
  refine isSmoothSpacelikeSurface_iff.2 ⟨hrec, IsSpacelikeSmooth.of_local fun z hz => ?_⟩
  set X := slice B t₀ ω N K P c F b with hX
  -- one lemma for the two kinds of charts
  have key : ∀ {α : ℝ} [Fact (0 < α)] {Ξ : OpenPartialHomeomorph (Susp S) (ParticleSpace α)} {G : ℝ → ℝ}, (B.kSuspStructure (-1)).IsIso (particleStructure α) Ξ → ContDiff ℝ ∞ G → (∀ s, |deriv G s| < 1) → (∀ y ∈ Ξ.source, y ∈ X ↔ leafSign b * ((Ξ y).1 - t₀) = G (rad (Ξ y).2)) → z ∈ Ξ.source →
      ∃ O : Set (Susp S), IsOpen O ∧ z ∈ O ∧ ∃ T : Set (Susp S), IsSpacelikeSmooth (B.kSuspStructure (-1)) T ∧ (X ∩ (B.kSuspStructure (-1)).singᶜ) ∩ O ⊆ T ∧ T ∩ O ⊆ X ∩ (B.kSuspStructure (-1)).singᶜ := by
    intro α _ Ξ G h1 h2 h3 h4 h5
    exact exists_isSpacelikeSmooth_radial h1 (contDiff_const.add (contDiff_const.mul h2)) (abs_deriv_signed b t₀ (h2.of_le (by simp)) h3).2 (fun y hy => by rw [h4 y hy, signed_iff]) h5 hz.2
  obtain ⟨q, r, hqr, hr, h⟩ := id hz.1
  have hcase : q ∈ N ∨ q ∉ K := h.imp (fun h => h.1) fun h => h.1
  rcases hcase with hq | hq
  · refine key e3 hF hc.profile.abs_deriv_lt (fun y hy => ?_) (by rw [e1, hqr]; exact ⟨(q, r), ⟨hq, hr⟩, rfl⟩)
    obtain ⟨⟨q', r'⟩, ⟨hq', hr'⟩, rfl⟩ := e1 ▸ hy
    rw [e2 q' hq' r' hr']; exact mem_slice_of_mem hf hω hc hq'
  · have hqb : q ∈ B.toSingular.hypPart b := ((mem_slice_of_notMem hf hω hc hq).1 (show Susp.mk (q, r) ∈ X by rw [← hqr]; exact hz.1)).1
    obtain ⟨α, h0, -, -, hch⟩ := exists_cone_chart hB hx hqb
    haveI : Fact (0 < α) := ⟨h0⟩
    obtain ⟨V, Ψ, hV, hqV, hVK, hVb, -, -, hm, Ξ, x1, x2, x3, x4⟩ := hch t₀ Kᶜ hf.isClosed.isOpen_compl hq
    have hcπ : c < Real.pi / 2 := by linarith [hc.c_lt, hc.lt_R, hc.R_lt]
    refine key x4 (contDiff_levelAngle_infty hc.c_pos hcπ) (abs_deriv_levelAngle_lt hc.c_pos hcπ) (fun y hy => ?_) (by rw [x1, hqr]; exact ⟨(q, r), ⟨hqV, hr⟩, rfl⟩)
    have hy' := x1 ▸ hy
    obtain ⟨⟨q', r'⟩, ⟨hq', hr'⟩, rfl⟩ := id hy'
    have hyx : Susp.mk (q', r') ≠ x := fun h => notMem_suspCone_of_mem_O hx V (h ▸ hy')
    have hy2 : Susp.mk (q', r') ∈ insert x (suspCone V) := Or.inr hy'
    have k1 := x3 ⟨_, hy2⟩ hyx
    have k2 : rad (Ξ (Susp.mk (q', r'))).2 < leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := x2 (Ξ.map_source hy)
    have k3 := hm.strip ⟨_, hy2⟩
    have k4 := hm.value ω hω ⟨_, hy2⟩
    rw [← k1] at k3 k4
    have k5 : 0 ≤ leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := (rad_nonneg _).trans k2.le
    have k6 : |(Ξ (Susp.mk (q', r'))).1 - t₀| = leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := by rw [← abs_leafSign_mul b, abs_of_nonneg k5]
    have k7 := (level_compare hc.c_pos hcπ (valQ_nonpos hω (hVb hq') r') k5 (k6 ▸ k3) (by rw [abs_of_nonneg (rad_nonneg _)]; exact rad_lt (Ξ (Susp.mk (q', r'))).2) (by rw [← k6, Real.cos_abs]; exact k4)).2
    rw [k7]
    exact (mem_slice_of_notMem hf hω hc (hVK hq')).trans (and_iff_right (hVb hq'))

end Slices

/-! ## 3. The theorem -/

section Main

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {N : Set S} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ} {ω : S → 𝕄}

/-- **A cylindrical neighbourhood of the vertex `x` of `e(Σ)` with smooth slices**: the clauses of `GX.ConeSlice.IsConeSlice`, all of them, and `S₋ = Sm`, `S₊ = Sp` are smooth space-like surfaces of `e(Σ)`, that is `C^∞` off the singular lines. -/
structure IsSmoothConeSlice (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) (δ R : ℝ) (Sm Sp C₀ : Set (Susp S)) : Prop extends IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀ where
  smooth_past : IsSmoothSpacelikeSurface (B.kSuspStructure (-1)) Sm
  smooth_future : IsSmoothSpacelikeSurface (B.kSuspStructure (-1)) Sp

/-- **The vertex is on neither slice**: it is off `I^±(x)`, where the slices are `Ψ⁻¹{t = t₀ ± δ}`, and `Ψ x = (t₀, c)`. -/
theorem notMem_slices {δ R : ℝ} {Sm Sp C₀ : Set (Susp S)} (h : IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀) (hδ : 0 < δ) : x ∉ Sm ∧ x ∉ Sp := by
  obtain ⟨hsub, hx, -, -, h0⟩ := h.emb
  have h0' : (Ψ ⟨x, hsub hx⟩).1 = t₀ := congrArg Prod.fst h0
  constructor
  · intro hs
    have h1 := h.past_diff.subset ⟨hs, hx.2⟩
    obtain ⟨⟨⟨y, hy⟩, hy1, hy2⟩, -⟩ := h1
    obtain rfl : y = x := hy2
    have hy1 : (Ψ ⟨y, hy⟩).1 = t₀ - δ := hy1
    linarith
  · intro hs
    have h1 := h.future_diff.subset ⟨hs, hx.2⟩
    obtain ⟨⟨⟨y, hy⟩, hy1, hy2⟩, -⟩ := h1
    obtain rfl : y = x := hy2
    have hy1 : (Ψ ⟨y, hy⟩).1 = t₀ + δ := hy1
    linarith

variable {T : ℝ} {K : Set S} {c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {T' Hm Hp Cm Cp : Set S}

/-- The sets of `GX.ConeSlice.isConeSlice_of_cut`, for a `C^∞` profile. -/
theorem isSmoothConeSlice_of_cut (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) (hx : x ∈ (Susp.O : Set (Susp S))) (hne : N.Nonempty) (hcol : IsKeyCollar B x t₀ N Ψ) (hω : B.IsRayDir ω)
    (hf : IsFrame B t₀ ω N K (fun p => col Ψ (Susp.mk p)) T) (hc : IsCut T c δ σ₁ σ₂ R F) (hF : ContDiff ℝ ∞ F) :
    IsSmoothConeSlice B x t₀ N Ψ δ R (slice B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c F false) (slice B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c F true) (core B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c R F (· < ·)) := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  have h := isConeSlice_of_cut hB hA hP hx hne hcol hω hf hc
  obtain ⟨Θ, e1, -, -, -, e5, e3, -⟩ := hcol.exists_isIso hx hne
  have hΘ : ∀ q ∈ N, ∀ r : ℝ≥0, 0 < r → Θ (Susp.mk (q, r)) = col Ψ (Susp.mk (q, r)) := fun q hq r hr => by
    have h1 : Susp.mk (q, r) ∈ suspCone N := ⟨(q, r), ⟨hq, hr⟩, rfl⟩
    rw [col_eq (Or.inr h1)]
    exact e5 ⟨_, Or.inr h1⟩ fun h2 => notMem_suspCone_of_mem_O hx N (h2 ▸ h1)
  exact ⟨h, isSmoothSpacelikeSurface_slice hf hω hc hF hB hx e1 hΘ e3 h.spacelike_past, isSmoothSpacelikeSurface_slice hf hω hc hF hB hx e1 hΘ e3 h.spacelike_future⟩

/-- **The cylindrical neighbourhoods of the interaction with smooth slices, for every collar which is a cone map.** `Σ` as in `GX.SurgeryKey.surgery_key`, `x` the vertex of `e(Σ)`, `Ψ` a collar of `{x} ∪ e(N)`, `closure T ⊆ N`, as in `GX.ConeValue.surgery_key_collar_value`. For all `0 < δ < R < π/2` there are `S₋⁰`, `S₊⁰`, `C₀` as in `IsSmoothConeSlice`;
in any neighbourhood `O` of `x`, there is `r₀` such that for all `0 < δ < R ≤ r₀` they can be taken with `closure C₀ ⊆ O`. -/
theorem exists_isSmoothConeSlice (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) (hx : x ∈ (Susp.O : Set (Susp S))) (hN : closure T' ⊆ N) (hcol : IsKeyCollar B x t₀ N Ψ) (hm : IsConeMap B x t₀ N Ψ) :
    (∀ δ R, 0 < δ → δ < R → R < Real.pi / 2 → ∃ Sm Sp C₀, IsSmoothConeSlice B x t₀ N Ψ δ R Sm Sp C₀) ∧
      ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ Sm Sp C₀, IsSmoothConeSlice B x t₀ N Ψ δ R Sm Sp C₀ ∧ closure C₀ ⊆ O := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  have H := (hA.annulus hP).1
  have hne : N.Nonempty := by obtain ⟨p, hp, h3⟩ := H.region; exact ⟨p, hN (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  obtain ⟨K, T, hf⟩ := exists_frame hB hx hne hcol hm hω
  refine ⟨fun δ R h1 h2 h3 => ?_, fun O hO => ?_⟩
  · obtain ⟨c, σ₁, σ₂, F, -, hF, hc⟩ := exists_isCut_smooth hf.T_lt h1 h2 h3 one_pos
    exact ⟨_, _, _, isSmoothConeSlice_of_cut hB hA hP hx hne hcol hω hf hc hF⟩
  · obtain ⟨c₀, hc₀, r₀, hr₀, h⟩ := exists_core_subset hB hx hω hf hO
    refine ⟨min r₀ 1, lt_min hr₀ one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun δ R h1 h2 h3 => ?_⟩
    obtain ⟨c, σ₁, σ₂, F, hcc, hF, hc⟩ := exists_isCut_smooth hf.T_lt h1 h2 ((h3.trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three])) hc₀
    refine ⟨_, _, _, isSmoothConeSlice_of_cut hB hA hP hx hne hcol hω hf hc hF, (closure_minimal ?_ (isClosed_core hf hω hc hB)).trans (h hc hcc (h3.trans (min_le_left _ _)))⟩
    rintro _ ⟨q, r, rfl, h | h⟩
    · exact ⟨q, r, rfl, Or.inl ⟨h.1, h.2.1.le, h.2.2.le⟩⟩
    · exact ⟨q, r, rfl, Or.inr ⟨h.1, h.2.le⟩⟩

omit hθ0 in
/-- **The theorem, under the hypotheses of `GX.SurgeryKey.surgery_key`.** For every lifted structure `B` of `Σ` (they exist), every vertex `x` and every `t₀` there is one collar `Ψ`, that of `GX.ConeValue.surgery_key_collar_value`, for which the cylindrical neighbourhoods of `x` exist (`IsSmoothConeSlice`): for all `0 < δ < R < π/2`, and for all `0 < δ < R ≤ r₀` in a given neighbourhood of `x`. -/
theorem cone_slice_smooth {A : SingularHSStructure S} {f : GTilde} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T' Hm Hp Cm Cp) (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ t₀ : ℝ,
        ∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T' ⊆ N ∧ IsKeyCollar B x t₀ N Ψ ∧ IsConeMap B x t₀ N Ψ ∧
          (∀ δ R, 0 < δ → δ < R → R < Real.pi / 2 → ∃ Sm Sp C₀, IsSmoothConeSlice B x t₀ N Ψ δ R Sm Sp C₀) ∧
          ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ Sm Sp C₀, IsSmoothConeSlice B x t₀ N Ψ δ R Sm Sp C₀ ∧ closure C₀ ⊆ O := by
  obtain ⟨h1, h0, h2⟩ := surgery_key_collar_value hA hP hf he hθ
  refine ⟨h1, h0, ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  rintro B rfl hB x hx t₀
  obtain ⟨⟨N, Ψ, k1, k2, k3, -⟩, -⟩ := h2 B rfl hB x hx t₀
  exact ⟨N, Ψ, k1, k2, k3, exists_isSmoothConeSlice hB hA hP hx k1 k2 k3⟩

omit [TopologicalSpace S] hθ0 in
/-- **Instance**, every `θ > 0`: the sphere with three singular points of `GX.AnnulusCollar.instance_collar`, all the hypotheses of `exists_isSmoothConeSlice` at once, the vertex an interaction, and the neighbourhoods for `δ = 1/2`, `R = 1`. -/
theorem instance_cone_slice_smooth {θ : ℝ} (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (x : Susp S) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) (Sm Sp C₀ : Set (Susp S)),
      IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ x ∈ (Susp.O : Set (Susp S)) ∧ (B.kSuspStructure (-1)).IsInteraction x ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧
      closure T ⊆ N ∧ IsKeyCollar B x 0 N Ψ ∧ IsConeMap B x 0 N Ψ ∧ IsSmoothConeSlice B x 0 N Ψ (1 / 2) 1 Sm Sp C₀ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3, hI, -⟩ := instance_collar hθ
  obtain ⟨N, Ψ, k1, k2, k3⟩ := exists_keyCollar_value hB hA hP hf he ha hx 0
  obtain ⟨Sm, Sp, C₀, h⟩ := (exists_isSmoothConeSlice hB hA hP hx k1 k2 k3).1 (1 / 2) 1 (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  exact ⟨S, inferInstance, B, T, Hm, Hp, Cm, Cp, x, N, Ψ, Sm, Sp, C₀, hB, hA, hP, hx, hI, h3, k1, k2, k3, h⟩

end Main

end GX.ConeSliceSmooth
