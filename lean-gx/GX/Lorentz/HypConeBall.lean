import GX.Lorentz.HypConeSurface
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# BBS § 7, small balls about a cone point are discs: the polar homeomorphism `HypPlaneCone α ≃ₜ ℂ` and the cone charts of a compatible metric mapping small balls onto balls about the apex

Target `T-bbs-s7-cone-ball` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N47 § 4). No ledger label of `colI_v1.tex` is certified here and nothing
is marked: this is the topological input, at a point of a particle, of « $U$ is topologically a
ball » and « $\partial_\pm C$ is a spacelike disk » in `bbsdef:singular_spacetime_homeomorphic_neighborhood`
(l.3019–3029), used by `bbsrem:itemize_spacelike_slice_through` (l.3031–3040).
**0 `sorry`**, standard axioms only.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A
> neighborhood $U$ of $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball;
> […] $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; (`colI_v1.tex` l.3019–3025)

> In `HypPlaneCone α`, the polar map `x ↦ rad x · e^{2πi·dirOf x/α}` is a continuous bijection
> onto `ℂ` […] It is proper […] So it is a homeomorphism, and it sends `B(apex, δ)` onto the
> Euclidean disc of radius `δ`, which is homeomorphic to `ℂ`. (N47 § 4, **[r]**)

## Main declarations

* **(i) The polar map** `GX.HypPlaneCone.polarMap x = rad x · toCircle (dirOf x)` (`toCircle` the
  mathlib `AddCircle α → Circle`, `θ ↦ e^{2πiθ/α}`), with `‖polarMap x‖ = rad x`
  (`GX.HypPlaneCone.norm_polarMap`), `polarMap apex = 0`; continuous (`α > 0`), injective
  (`α ≠ 0`), surjective (`α ≠ 0`), proper (the preimage of a compact set lies in a closed ball
  about the apex, compact by `GX.HypPlaneCone.isCompact_closedBall_apex`); hence
  **`GX.HypPlaneCone.polarHomeo : HypPlaneCone α ≃ₜ ℂ`** for `α > 0`, `polarHomeo apex = 0`,
  `‖polarHomeo x‖ = rad x`.
* **(ii)** `GX.HypPlaneCone.polarHomeo_image_ball`: `polarHomeo '' ball apex R = ball 0 R`;
  `GX.HypPlaneCone.ballApexHomeoComplex : ball apex R ≃ₜ ℂ` for `R > 0` (through mathlib's
  `OpenPartialHomeomorph.univBall`).
* **(iii)** `GX.UnorientedHypConeStructure.IsConeBallChart A x φ R₀` (a cone chart at `x`, isometric
  on `ball x R₀ ⊆ φ.source`, mapping every `ball x R`, `R ≤ R₀`, onto `ball apex R`);
  **`GX.UnorientedHypConeStructure.exists_isConeBallChart`**: under `A.IsConeMetric`, every cone point
  has one, for some `R₀ > 0`; hence `GX.UnorientedHypConeStructure.exists_ball_homeomorph_complex`:
  `ball x R ≃ₜ ℂ` for every `R ∈ (0, R₀]`. It applies to `GX.HypConeStructure` by inheritance.
* **Instances**: `GX.HypPlaneCone.isConeBallChart_self` (the apex of `selfConeStructure θ`, the
  identity chart, every `R₀ > 0`, e.g. `R₀ = 1`); `GX.HypPlaneCone.polarHomeo_pi_mk` and
  `GX.HypPlaneCone.polarHomeo_two_pi_mk` (the point of radius `1` and direction `π/2` goes to `-1`
  at `α = π` and to `i` at `α = 2π`).

## Hypothesis checklist

| the note (N47 § 4) / the paper | here |
|---|---|
| the cone angle `α > 0` | ✓ `[Fact (0 < α)]` (continuity and properness); injectivity and surjectivity need only `α ≠ 0` |
| « for `δ` small » | ✓ an `R₀ > 0`, and every `R ∈ (0, R₀]` (the same chart for all of them) |
| the metric of `S` compatible with the cone structure | ✓ `A.IsConeMetric` (`[MetricSpace S]`) |
| `x` a cone point | ✓ `x ∈ A.sing`; the first disjunct of `IsConeMetric` is excluded at `x` (`support_eq`) |
| « topologically a ball / a disk » in dimension 2 | ✓ read `≃ₜ ℂ` |

## SCOPE (disclosed)

* Only the surface layer at a cone point. Regular points (balls of `S_n` about an arbitrary point)
  are target `T-bbs-s7-regular-ball`; the three-dimensional cylinder `U ≃ₜ ℝ³` and the slices
  `S±` are `T-bbs-s7-static-cylinder` and `T-bbs-s7-cylindrical`.
* The cone angle of the chart produced by `exists_isConeBallChart` is not identified with the
  one of `A.cone`; nothing here needs it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

open Set Real Metric Topology Filter

namespace HypPlaneCone

variable {α : ℝ}

/-! ## 1. The polar map -/

/-- **The polar map** of the hyperbolic cone: `x ↦ rad x · e^{2πi·dirOf x/α}`. -/
noncomputable def polarMap (x : HypPlaneCone α) : ℂ :=
  (rad x : ℂ) * (AddCircle.toCircle (dirOf x) : ℂ)

theorem norm_polarMap (x : HypPlaneCone α) : ‖polarMap x‖ = rad x := by
  rw [polarMap, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (rad_nonneg x)]

theorem rad_apex : rad (apex : HypPlaneCone α) = 0 := rad_eq_zero.2 rfl

theorem polarMap_apex : polarMap (apex : HypPlaneCone α) = 0 := by
  rw [polarMap, rad_apex]; simp

theorem polarMap_mk {p : HypPlaneConePoint α} (hp : 0 < p.r) :
    polarMap (mk p) = (p.r : ℂ) * (AddCircle.toCircle p.θ : ℂ) := by
  rw [polarMap, rad_mk, dirOf_mk hp]

theorem continuous_polarMap : Continuous (polarMap (α := α)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · exact (Complex.continuous_ofReal.comp continuous_rad).continuousAt.mul
      ((continuous_subtype_val.comp AddCircle.continuous_toCircle).continuousAt.comp
        (continuousAt_dirOf hx))
  · obtain rfl : x = apex := rad_eq_zero.1 hx.symm
    rw [ContinuousAt, polarMap_apex, tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_polarMap]
    have := (continuous_rad (α := α)).tendsto apex
    rwa [rad_apex] at this

theorem polarMap_injective (hα : α ≠ 0) : Function.Injective (polarMap (α := α)) := by
  intro x y h
  have hr : rad x = rad y := by rw [← norm_polarMap, h, norm_polarMap]
  rcases (rad_nonneg x).lt_or_eq with hx | hx
  · have hy : 0 < rad y := hr ▸ hx
    have hne : (rad x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
    have hc : (AddCircle.toCircle (dirOf x) : ℂ) = AddCircle.toCircle (dirOf y) := by
      rw [polarMap, polarMap, ← hr] at h
      exact mul_left_cancel₀ hne h
    have hd : dirOf x = dirOf y := AddCircle.injective_toCircle hα (Subtype.ext hc)
    rw [← mk_rad_dirOf hx, ← mk_rad_dirOf hy]
    congr 1
    exact HypPlaneConePoint.ext hr hd
  · have hy : rad y = 0 := hr ▸ hx.symm
    rw [rad_eq_zero.1 hx.symm, rad_eq_zero.1 hy]

theorem polarMap_surjective (hα : α ≠ 0) : Function.Surjective (polarMap (α := α)) := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨apex, polarMap_apex⟩
  · have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨mk ⟨‖z‖, ((Complex.arg z * α / (2 * π) : ℝ) : AddCircle α), norm_nonneg z⟩, ?_⟩
    rw [polarMap_mk hz', AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have : 2 * π / α * (Complex.arg z * α / (2 * π)) = Complex.arg z := by
      field_simp
    rw [this]
    exact Complex.norm_mul_exp_arg_mul_I z

theorem isProperMap_polarMap [Fact (0 < α)] : IsProperMap (polarMap (α := α)) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_polarMap, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall_apex R).of_isClosed_subset
    (hK.isClosed.preimage continuous_polarMap) fun x hx => ?_
  have := hR hx
  rw [mem_closedBall, dist_zero_right, norm_polarMap] at this
  rw [mem_closedBall, dist_comm]
  exact this

/-! ## 2. The polar homeomorphism -/

/-- **The polar homeomorphism** `HypPlaneCone α ≃ₜ ℂ` (`α > 0`): a continuous proper bijection. -/
noncomputable def polarHomeo [Fact (0 < α)] : HypPlaneCone α ≃ₜ ℂ :=
  (Equiv.ofBijective polarMap
      ⟨polarMap_injective (Fact.out : 0 < α).ne', polarMap_surjective (Fact.out : 0 < α).ne'⟩
    ).toHomeomorphOfContinuousClosed continuous_polarMap isProperMap_polarMap.isClosedMap

variable [Fact (0 < α)]

theorem polarHomeo_apply (x : HypPlaneCone α) : polarHomeo x = polarMap x := rfl

theorem polarHomeo_apex : polarHomeo (apex : HypPlaneCone α) = 0 := polarMap_apex

theorem norm_polarHomeo (x : HypPlaneCone α) : ‖polarHomeo x‖ = rad x := norm_polarMap x

/-- **The polar homeomorphism sends the ball about the apex onto the Euclidean disc.** -/
theorem polarHomeo_image_ball (R : ℝ) :
    polarHomeo '' ball (apex : HypPlaneCone α) R = ball (0 : ℂ) R := by
  ext z
  simp only [mem_image, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [norm_polarHomeo, rad, dist_comm]; exact hx
  · intro hz
    refine ⟨polarHomeo.symm z, ?_, polarHomeo.apply_symm_apply z⟩
    rw [dist_comm, ← rad, ← norm_polarHomeo, polarHomeo.apply_symm_apply]; exact hz

/-- **An open ball of `ℂ` is homeomorphic to `ℂ`** (mathlib's `univBall`). -/
noncomputable def ballZeroHomeoComplex {R : ℝ} (hR : 0 < R) : ball (0 : ℂ) R ≃ₜ ℂ :=
  ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (E := ℂ) (0 : ℂ) hR).symm).trans
    (OpenPartialHomeomorph.univBall (E := ℂ) (0 : ℂ) R).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (E := ℂ) (0 : ℂ) R)).trans
      (Homeomorph.Set.univ ℂ))

/-- **A ball about the apex is homeomorphic to `ℂ`** (`R > 0`). -/
noncomputable def ballApexHomeoComplex {R : ℝ} (hR : 0 < R) :
    ball (apex : HypPlaneCone α) R ≃ₜ ℂ :=
  ((polarHomeo.image _).trans (Homeomorph.setCongr (polarHomeo_image_ball R))).trans
    (ballZeroHomeoComplex hR)

end HypPlaneCone

/-! ## 3. Small balls about a cone point -/

namespace UnorientedHypConeStructure

variable {S : Type*} [MetricSpace S]

/-- **A cone-ball chart** of `A` at `x` of radius `R₀`: a cone chart `φ` onto the model cone of
angle `α`, sending `x` to the apex, an isomorphism of singular structures, isometric on
`ball x R₀ ⊆ φ.source`, and mapping every `ball x R`, `R ≤ R₀`, onto `ball apex R`. -/
def IsConeBallChart (A : UnorientedHypConeStructure S) (x : S) {α : ℝ} [Fact (0 < α)]
    (φ : OpenPartialHomeomorph S (HypPlaneCone α)) (R₀ : ℝ) : Prop :=
  0 < R₀ ∧ φ x = HypPlaneCone.apex ∧ A.toSingularChartStructure.IsIso (hypConeStructure α) φ ∧
    ball x R₀ ⊆ φ.source ∧ (∀ a ∈ ball x R₀, ∀ b ∈ ball x R₀, dist a b = dist (φ a) (φ b)) ∧
      ∀ R ≤ R₀, φ '' ball x R = ball HypPlaneCone.apex R

/-- **Every cone point has a cone-ball chart** for a compatible metric (N47 § 4). -/
theorem exists_isConeBallChart (A : UnorientedHypConeStructure S) (hA : A.IsConeMetric) {x : S}
    (hx : x ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)) (R₀ : ℝ),
      A.IsConeBallChart x φ R₀ := by
  obtain ⟨V, hV, h⟩ := hA x
  rcases h with ⟨e, he, hVe, -⟩ | ⟨α, hα, φ, hVφ, hiso, hdist⟩
  · exfalso
    have hxs : x ∈ support A.atlas := mem_support.2 ⟨e, he, hVe (mem_of_mem_nhds hV)⟩
    rw [A.support_eq] at hxs
    exact hxs hx
  · have hxV : x ∈ V := mem_of_mem_nhds hV
    have hφx : φ x = HypPlaneCone.apex := (hiso.1 x (hVφ hxV)).2 hx
    obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.1 hV
    have himg : φ '' ball x r₁ ∈ 𝓝 (φ x) := φ.image_mem_nhds (hVφ hxV) (ball_mem_nhds x hr₁)
    rw [hφx] at himg
    obtain ⟨r₂, hr₂, hr₂img⟩ := Metric.mem_nhds_iff.1 himg
    refine ⟨α, hα, φ, min r₁ r₂, lt_min hr₁ hr₂, hφx, hiso,
      fun y hy => hVφ (hr₁V (ball_subset_ball (min_le_left _ _) hy)),
      fun a ha b hb => hdist a (hr₁V (ball_subset_ball (min_le_left _ _) ha))
        b (hr₁V (ball_subset_ball (min_le_left _ _) hb)), fun R hR => ?_⟩
    ext w
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyV : y ∈ V := hr₁V (ball_subset_ball (hR.trans (min_le_left _ _)) hy)
      rw [mem_ball, ← hφx, ← hdist y hyV x hxV]
      exact hy
    · intro hw
      obtain ⟨y, hy, rfl⟩ := hr₂img (ball_subset_ball (hR.trans (min_le_right _ _)) hw)
      have hyV : y ∈ V := hr₁V hy
      refine ⟨y, ?_, rfl⟩
      rw [mem_ball, hdist y hyV x hxV, hφx]
      exact hw

/-- **Small balls about a cone point are discs**: `ball x R ≃ₜ ℂ` for every `R ∈ (0, R₀]`. -/
theorem exists_ball_homeomorph_complex (A : UnorientedHypConeStructure S) (hA : A.IsConeMetric)
    {x : S} (hx : x ∈ A.sing) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ) := by
  obtain ⟨α, _, φ, R₀, hR₀, -, -, hsrc, -, himg⟩ := A.exists_isConeBallChart hA hx
  refine ⟨R₀, hR₀, fun R hR hRR₀ => ⟨?_⟩⟩
  exact (φ.homeomorphOfImageSubsetSource ((ball_subset_ball hRR₀).trans hsrc) (himg R hRR₀)).trans
    (HypPlaneCone.ballApexHomeoComplex hR)

end UnorientedHypConeStructure

/-! ## 4. Instances -/

namespace HypPlaneCone

/-- **The apex of `selfConeStructure θ` has a cone-ball chart of every radius `R₀ > 0`**: the
identity. -/
theorem isConeBallChart_self (θ : ℝ) [Fact (0 < θ)] {R₀ : ℝ} (hR₀ : 0 < R₀) :
    (selfConeStructure θ).IsConeBallChart apex (OpenPartialHomeomorph.refl _) R₀ :=
  ⟨hR₀, rfl, (hypConeStructure θ).isIso_refl, subset_univ _, fun _ _ _ _ => rfl,
    fun _ _ => image_id _⟩

/-- The instance at `R₀ = 1`, with the hypotheses of `exists_isConeBallChart` held. -/
theorem isConeBallChart_self_one (θ : ℝ) [Fact (0 < θ)] :
    (selfConeStructure θ).IsConeMetric ∧ apex ∈ (selfConeStructure θ).sing ∧
      (selfConeStructure θ).IsConeBallChart apex (OpenPartialHomeomorph.refl _) 1 :=
  ⟨isConeMetric_self θ, rfl, isConeBallChart_self θ one_pos⟩

/-- At `α = π`, the point of radius `1` and direction `π/2` goes to `e^{iπ} = -1`. -/
theorem polarHomeo_pi_mk :
    letI : Fact (0 < π) := ⟨pi_pos⟩
    polarHomeo (mk ⟨1, ((π / 2 : ℝ) : AddCircle π), zero_le_one⟩ : HypPlaneCone π) = -1 := by
  letI : Fact (0 < π) := ⟨pi_pos⟩
  rw [polarHomeo_apply, polarMap_mk one_pos, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have : 2 * π / π * (π / 2) = π := by field_simp
  simp only [this, Complex.ofReal_one, one_mul]
  exact Complex.exp_pi_mul_I

/-- At `α = 2π`, the point of radius `1` and direction `π/2` goes to `e^{iπ/2} = i`. -/
theorem polarHomeo_two_pi_mk :
    polarHomeo (mk ⟨1, ((π / 2 : ℝ) : AddCircle (2 * π)), zero_le_one⟩ : HypPlaneCone (2 * π)) =
      Complex.I := by
  rw [polarHomeo_apply, polarMap_mk one_pos, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have : 2 * π / (2 * π) * (π / 2) = π / 2 := by field_simp
  simp only [this, Complex.ofReal_one, one_mul]
  rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I

end HypPlaneCone

end GX
