import GX.Lorentz.HypConeBall

/-!
# BBS § 7, balls about the apex of the spherical cone are discs: the polar homeomorphism `SphHemiCone α ≃ₜ ℂ`, and balls about the pole of the hemisphere `AdSHemi 2`

Target `T-bbs-s7-sph-cone-ball` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N48 § 2, local half). No ledger label of `colI_v1.tex` is certified here
and nothing is marked: this is the topological input, at the image of a point under the static
charts of a particle structure (`ℝ × SphHemiCone α` at a line point, `ℝ × AdSHemi 2` at a regular
point), of « $U$ is topologically a ball » and « $\partial_\pm C$ is a spacelike disk » in
`bbsdef:singular_spacetime_homeomorphic_neighborhood` (l.3019–3029), used by
`bbsrem:itemize_spacelike_slice_through` (l.3031–3040). The hyperbolic analogue is
`GX.Lorentz.HypConeBall`. **0 `sorry`**, standard axioms only.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A
> neighborhood $U$ of $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball;
> […] $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; (`colI_v1.tex` l.3019–3025)

## Main declarations

* **(1) The polar map** `GX.SphHemiCone.polarMap x = tan (rad x) · toCircle (dirOf x)`
  (`toCircle` the mathlib `AddCircle α → Circle`, `θ ↦ e^{2πiθ/α}`): the gnomonic coordinate of
  the cone, `‖polarMap x‖ = tan (rad x)` (`GX.SphHemiCone.norm_polarMap`), equivalently
  `rad x = arctan ‖polarMap x‖`; continuous (`α > 0`), injective and surjective (`α ≠ 0`), proper
  (`α > 0`: the preimage of `closedBall 0 ρ` lies in `closedBall apex (arctan ρ)`, compact by
  `GX.SphHemiCone.isCompact_closedBall_apex`).
* **(2)** **`GX.SphHemiCone.polarHomeo : SphHemiCone α ≃ₜ ℂ`** for `α > 0`, `polarHomeo apex = 0`.
* **(3)** `GX.SphHemiCone.polarHomeo_image_ball`: `polarHomeo '' ball apex R = ball 0 (tan R)` for
  `-π/2 < R < π/2`; `GX.SphHemiCone.ball_apex_eq_univ`: `ball apex R = univ` for `R ≥ π/2`.
* **(4)** **`GX.SphHemiCone.ballApexHomeoComplex : ball apex R ≃ₜ ℂ`** for every `R > 0`
  (both regimes).
* **(5)** **`GX.AdSHemi.ballPoleHomeoComplex : ball (AdSHemi.of 0 : AdSHemi 2) R ≃ₜ ℂ`** for every
  `R > 0`, through `GX.sphHemiConeTwoPiIso`; `GX.AdSHemi.nonempty_ball_pole_homeomorph_complex`.
* **Instances** (`α = π`, the elliptic circle of `LineStaticChart`, and `α = 2π`):
  `GX.SphHemiCone.polarHomeo_pi_apex`, `GX.SphHemiCone.polarHomeo_pi_mk`,
  `GX.SphHemiCone.polarHomeo_two_pi_apex`, `GX.SphHemiCone.polarHomeo_two_pi_mk` (the point of
  radius `π/4` and direction `0` goes to `1`, as `tan (π/4) = 1`); `ballApexHomeoComplex` at `R = 1`
  (`GX.SphHemiCone.ballApexHomeoComplex_one`, the disc regime) and `R = 2`
  (`GX.SphHemiCone.ballApexHomeoComplex_two`, the whole cone, `2 ≥ π/2`:
  `GX.SphHemiCone.ball_apex_two_eq_univ`); (5) at `R = 1` (`GX.AdSHemi.ballPoleHomeoComplex_one`).

## Hypothesis checklist

| the note (N48 § 2) | here |
|---|---|
| the cone angle `α > 0` | ✓ `[Fact (0 < α)]` (continuity and properness); injectivity and surjectivity need only `α ≠ 0` |
| `0 < R < π/2` in (3) | ✓ widened to `-π/2 < R < π/2` (both sides empty for `R ≤ 0`) |
| « balls about the apex are discs » | ✓ read `≃ₜ ℂ`, every `R > 0` |

## SCOPE (disclosed)

* Only balls about the apex of `SphHemiCone α` and about the pole of `AdSHemi 2`. Balls about an
  arbitrary point of `SphHemiCone α` or `AdSHemi 2`, and the transport through the static charts
  of a particle structure, are the rest of `T-bbs-s7-local-cylinder`.
* `polarHomeo` is not claimed to agree with the gnomonic coordinate of `sphHemiConeTwoPiIso` at
  `α = 2π` beyond the apex; nothing here needs it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

open Set Real Metric Topology Filter

namespace SphHemiCone

variable {α : ℝ}

/-! ## 1. The polar map -/

theorem rad_mem_Ioo (x : SphHemiCone α) : rad x ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨by linarith [rad_nonneg x, pi_pos], rad_lt x⟩

theorem tan_rad_nonneg (x : SphHemiCone α) : 0 ≤ tan (rad x) :=
  tan_nonneg_of_nonneg_of_le_pi_div_two (rad_nonneg x) (rad_lt x).le

/-- **The polar map** of the spherical cone (its gnomonic coordinate):
`x ↦ tan (rad x) · e^{2πi·dirOf x/α}`. -/
noncomputable def polarMap (x : SphHemiCone α) : ℂ :=
  (tan (rad x) : ℂ) * (AddCircle.toCircle (dirOf x) : ℂ)

theorem norm_polarMap (x : SphHemiCone α) : ‖polarMap x‖ = tan (rad x) := by
  rw [polarMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tan_rad_nonneg x)]

theorem rad_eq_arctan_norm_polarMap (x : SphHemiCone α) : rad x = arctan ‖polarMap x‖ := by
  rw [norm_polarMap, arctan_tan (rad_mem_Ioo x).1 (rad_mem_Ioo x).2]

theorem rad_apex : rad (apex : SphHemiCone α) = 0 := rad_eq_zero.2 rfl

theorem polarMap_apex : polarMap (apex : SphHemiCone α) = 0 := by
  rw [polarMap, rad_apex]; simp

theorem polarMap_mk {p : SphHemiConePoint α} (hp : 0 < p.σ) :
    polarMap (mk p) = (tan p.σ : ℂ) * (AddCircle.toCircle p.θ : ℂ) := by
  rw [polarMap, rad_mk, dirOf_mk hp]

theorem continuous_tan_rad : Continuous fun x : SphHemiCone α => tan (rad x) :=
  continuousOn_tan_Ioo.comp_continuous continuous_rad rad_mem_Ioo

theorem continuous_polarMap : Continuous (polarMap (α := α)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · exact (Complex.continuous_ofReal.comp continuous_tan_rad).continuousAt.mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt.comp
        (continuousAt_dirOf hx))
  · obtain rfl : x = apex := rad_eq_zero.1 hx.symm
    rw [ContinuousAt, polarMap_apex, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_polarMap]
    have := (continuous_tan_rad (α := α)).tendsto apex
    rwa [rad_apex, tan_zero] at this

theorem polarMap_injective (hα : α ≠ 0) : Function.Injective (polarMap (α := α)) := by
  intro x y h
  have hr : rad x = rad y := by
    rw [rad_eq_arctan_norm_polarMap, h, ← rad_eq_arctan_norm_polarMap]
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · have hy : 0 < rad y := hr ▸ hx
    have hne : (tan (rad x) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (tan_pos_of_pos_of_lt_pi_div_two hx (rad_lt x)).ne'
    have hc : (AddCircle.toCircle (dirOf x) : ℂ) = AddCircle.toCircle (dirOf y) := by
      rw [polarMap, polarMap, ← hr] at h
      exact mul_left_cancel₀ hne h
    have hd : dirOf x = dirOf y := AddCircle.injective_toCircle hα (Subtype.ext hc)
    rw [← mk_rad_dirOf hx, ← mk_rad_dirOf hy]
    congr 1
    exact SphHemiConePoint.ext hr hd
  · have hy : rad y = 0 := hr ▸ hx.symm
    rw [rad_eq_zero.1 hx.symm, rad_eq_zero.1 hy]

theorem polarMap_surjective (hα : α ≠ 0) : Function.Surjective (polarMap (α := α)) := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨apex, polarMap_apex⟩
  · have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨mk ⟨arctan ‖z‖, ((Complex.arg z * α / (2 * π) : ℝ) : AddCircle α),
      arctan_nonneg.2 (norm_nonneg z), arctan_lt_pi_div_two _⟩, ?_⟩
    rw [polarMap_mk (arctan_pos.2 hz'), tan_arctan, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : 2 * π / α * (Complex.arg z * α / (2 * π)) = Complex.arg z := by
      field_simp
    rw [this]
    exact Complex.norm_mul_exp_arg_mul_I z

theorem isProperMap_polarMap [Fact (0 < α)] : IsProperMap (polarMap (α := α)) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_polarMap, fun K hK => ?_⟩
  obtain ⟨ρ, hρ⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall_apex (arctan_lt_pi_div_two ρ)).of_isClosed_subset
    (hK.isClosed.preimage continuous_polarMap) fun x hx => ?_
  have := hρ hx
  rw [mem_closedBall, dist_zero_right] at this
  rw [mem_closedBall, dist_comm, ← rad, rad_eq_arctan_norm_polarMap]
  exact arctan_strictMono.monotone this

/-! ## 2. The polar homeomorphism -/

/-- **The polar homeomorphism** `SphHemiCone α ≃ₜ ℂ` (`α > 0`): a continuous proper bijection. -/
noncomputable def polarHomeo [Fact (0 < α)] : SphHemiCone α ≃ₜ ℂ :=
  (Equiv.ofBijective polarMap
      ⟨polarMap_injective (Fact.out : 0 < α).ne', polarMap_surjective (Fact.out : 0 < α).ne'⟩
    ).toHomeomorphOfContinuousClosed continuous_polarMap isProperMap_polarMap.isClosedMap

variable [Fact (0 < α)]

theorem polarHomeo_apply (x : SphHemiCone α) : polarHomeo x = polarMap x := rfl

theorem polarHomeo_apex : polarHomeo (apex : SphHemiCone α) = 0 := polarMap_apex

theorem norm_polarHomeo (x : SphHemiCone α) : ‖polarHomeo x‖ = tan (rad x) := norm_polarMap x

/-! ## 3. Balls about the apex -/

/-- **The polar homeomorphism sends the ball of radius `R < π/2` about the apex onto the Euclidean
disc of radius `tan R`.** -/
theorem polarHomeo_image_ball {R : ℝ} (hR₀ : -(π / 2) < R) (hR : R < π / 2) :
    polarHomeo '' ball (apex : SphHemiCone α) R = ball (0 : ℂ) (tan R) := by
  have key : ∀ x : SphHemiCone α, rad x < R ↔ ‖polarHomeo x‖ < tan R := fun x => by
    rw [rad_eq_arctan_norm_polarMap, ← polarHomeo_apply, ← arctan_tan hR₀ hR,
      arctan_strictMono.lt_iff_lt, arctan_tan hR₀ hR]
  ext z
  simp only [mem_image, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [dist_comm, ← rad] at hx
    exact (key x).1 hx
  · intro hz
    refine ⟨polarHomeo.symm z, ?_, polarHomeo.apply_symm_apply z⟩
    rw [dist_comm, ← rad, key, polarHomeo.apply_symm_apply]; exact hz

omit [Fact (0 < α)] in
/-- **A ball of radius `R ≥ π/2` about the apex is the whole cone** (`rad x < π/2`). -/
theorem ball_apex_eq_univ {R : ℝ} (hR : π / 2 ≤ R) : ball (apex : SphHemiCone α) R = univ :=
  eq_univ_of_forall fun x => by
    rw [mem_ball, dist_comm, ← rad]; exact (rad_lt x).trans_le hR

/-! ## 4. Every ball about the apex is a disc -/

/-- **A ball about the apex is homeomorphic to `ℂ`** (`R > 0`): the disc of radius `tan R` through
`polarHomeo` when `R < π/2`, the whole cone `≃ₜ ℂ` when `R ≥ π/2`. -/
noncomputable def ballApexHomeoComplex {R : ℝ} (hR : 0 < R) :
    ball (apex : SphHemiCone α) R ≃ₜ ℂ :=
  if h : R < π / 2 then
    ((polarHomeo.image _).trans
      (Homeomorph.setCongr (polarHomeo_image_ball (by linarith [pi_pos]) h))).trans
      (HypPlaneCone.ballZeroHomeoComplex (tan_pos_of_pos_of_lt_pi_div_two hR h))
  else
    ((Homeomorph.setCongr (ball_apex_eq_univ (not_lt.1 h))).trans (Homeomorph.Set.univ _)).trans
      polarHomeo

/-- **Every ball about the apex is a disc.** -/
theorem nonempty_ball_apex_homeomorph_complex {R : ℝ} (hR : 0 < R) :
    Nonempty (ball (apex : SphHemiCone α) R ≃ₜ ℂ) :=
  ⟨ballApexHomeoComplex hR⟩

end SphHemiCone

/-! ## 5. Balls about the pole of the hemisphere -/

namespace AdSHemi

/-- `sphHemiConeTwoPiIso⁻¹` sends the ball about the pole onto the ball about the apex. -/
theorem sphHemiConeTwoPiIso_symm_image_ball (R : ℝ) :
    sphHemiConeTwoPiIso.symm '' ball (AdSHemi.of 0 : AdSHemi 2) R = ball SphHemiCone.apex R := by
  rw [IsometryEquiv.image_ball, ← sphHemiConeTwoPiIso_apex, IsometryEquiv.symm_apply_apply]

/-- **A ball about the pole of the hemisphere `AdSHemi 2` is homeomorphic to `ℂ`** (`R > 0`). -/
noncomputable def ballPoleHomeoComplex {R : ℝ} (hR : 0 < R) :
    ball (AdSHemi.of 0 : AdSHemi 2) R ≃ₜ ℂ :=
  ((sphHemiConeTwoPiIso.symm.toHomeomorph.image _).trans
    (Homeomorph.setCongr (sphHemiConeTwoPiIso_symm_image_ball R))).trans
    (SphHemiCone.ballApexHomeoComplex hR)

/-- **Every ball about the pole of `AdSHemi 2` is a disc.** -/
theorem nonempty_ball_pole_homeomorph_complex {R : ℝ} (hR : 0 < R) :
    Nonempty (ball (AdSHemi.of 0 : AdSHemi 2) R ≃ₜ ℂ) :=
  ⟨ballPoleHomeoComplex hR⟩

end AdSHemi

/-! ## 6. Instances -/

namespace SphHemiCone

/-- At `α = π` (the elliptic circle of `LineStaticChart`), the apex goes to `0`. -/
theorem polarHomeo_pi_apex :
    letI : Fact (0 < π) := ⟨pi_pos⟩
    polarHomeo (apex : SphHemiCone π) = 0 := by
  letI : Fact (0 < π) := ⟨pi_pos⟩
  exact polarHomeo_apex

/-- At `α = π`, the point of radius `π/4` and direction `0` goes to `tan (π/4) = 1`. -/
theorem polarHomeo_pi_mk :
    letI : Fact (0 < π) := ⟨pi_pos⟩
    polarHomeo (mk ⟨π / 4, 0, by positivity, by linarith [pi_pos]⟩ : SphHemiCone π) = 1 := by
  letI : Fact (0 < π) := ⟨pi_pos⟩
  rw [polarHomeo_apply, polarMap_mk (by positivity), tan_pi_div_four, AddCircle.toCircle_zero]
  simp

/-- At `α = 2π`, the apex goes to `0`. -/
theorem polarHomeo_two_pi_apex : polarHomeo (apex : SphHemiCone (2 * π)) = 0 :=
  polarHomeo_apex

/-- At `α = 2π`, the point of radius `π/4` and direction `0` goes to `1`. -/
theorem polarHomeo_two_pi_mk :
    polarHomeo (mk ⟨π / 4, 0, by positivity, by linarith [pi_pos]⟩ : SphHemiCone (2 * π)) = 1 := by
  rw [polarHomeo_apply, polarMap_mk (by positivity), tan_pi_div_four, AddCircle.toCircle_zero]
  simp

/-- (4) at `R = 1` (the disc regime, `1 < π/2`), at `α = π`. -/
noncomputable def ballApexHomeoComplex_one :
    letI : Fact (0 < π) := ⟨pi_pos⟩
    ball (apex : SphHemiCone π) 1 ≃ₜ ℂ :=
  letI : Fact (0 < π) := ⟨pi_pos⟩
  ballApexHomeoComplex one_pos

/-- (4) at `R = 2` (the whole cone, `2 ≥ π/2`), at `α = 2π`. -/
noncomputable def ballApexHomeoComplex_two : ball (apex : SphHemiCone (2 * π)) 2 ≃ₜ ℂ :=
  ballApexHomeoComplex two_pos

/-- The two regimes are both met: `1 < π/2 ≤ 2`, and the ball of radius `2` is the whole cone. -/
theorem ball_apex_two_eq_univ :
    (1 : ℝ) < π / 2 ∧ π / 2 ≤ 2 ∧ ball (apex : SphHemiCone (2 * π)) 2 = univ :=
  have h : π / 2 ≤ 2 := by linarith [pi_le_four]
  ⟨by linarith [pi_gt_three], h, ball_apex_eq_univ h⟩

end SphHemiCone

/-- (5) at `R = 1`. -/
noncomputable def AdSHemi.ballPoleHomeoComplex_one : ball (AdSHemi.of 0 : AdSHemi 2) 1 ≃ₜ ℂ :=
  AdSHemi.ballPoleHomeoComplex one_pos

end GX
