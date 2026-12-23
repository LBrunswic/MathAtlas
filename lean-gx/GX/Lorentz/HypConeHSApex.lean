import GX.Lorentz.HypConeHS
import GX.BBS.EllipticAngle
import GX.BBS.HSApexDegree
import GX.BBS.BiSuspQuotient
import GX.BBS.HSCausal
import GX.BBS.LinkDeterminesTimelike

/-!
# BBS § 7.1, the cone points as apices: a cone point of angle `θ` of a hyperbolic cone structure is the apex `p̄` of the suspension `𝔢(L)` of the elliptic circle `L = ℝ/θℤ` of cone angle `θ`, so every hyperbolic cone structure is a causal singular HS-surface, and the double of a hyperbolic triangle is a Big Bang sphere

Target `T-bbs-hyp-cone-hs-apex` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N50 § 2; DEC-213, DEC-214, DEC-217, DEC-290). **No label is marked
here.** Research toward `bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2231–2233,
first sentence only) and `bbsdef:singular_hs_surface_oriented_surface` (l.948–953, read as the
strict `GX.IsSingularHSSurface`); the classification `bbsthm:thierry` is not proved here, only
its case (3) is read on the double. **0 `sorry`**, standard axioms only.

> A singular HS-surface $\Sigma$ is an oriented surface containing a discrete subset
> $\mathcal{S}$ such that $\Sigma \setminus \mathcal{S}$ is a regular HS-surface, and such that
> every $p$ in $\mathcal{S}$ admits a neighborhood HS-isomorphic to an open subset of the
> suspension $\mathfrak{e}(L)$ of a $(\Gamma_p, \ell(p))$-circle $L$. (`colI_v1.tex` l.949–952)
>
> There is no de Sitter region, and only one hyperbolic region, which is a singular hyperbolic
> sphere - if the time-like region is a future one, the singularity is called a Big Bang; if the
> time-like region is a past one, the singularity is a Big Crunch. (l.2187–2189)
>
> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (l.2232–2233)

## Main declarations

* **(1) The link.** `GX.coneApexCircle θ : GammaLinkCircle (AddCircle θ)`: `ℝ/θℤ` at the pole
  `p = [(1, 0, 0)]`, charted by `φ ↦` the direction of angle `φ` (`GX.coneApexChart`, through
  `GX.addCircleSectorPH` and `GX.coneApexLinkHomeo : ℝ/2πℤ ≃ₜ ℓ(p)`), chart changes the rotations
  `GX.coneApexRot (kθ) ∈ Γ_p` (`GX.coneApexChart_compat`); explicit developing data
  `GX.coneApexDevData θ` (`E s = θs`, holonomy the rotation by `θ`, lift `(0, cos θs, sin θs)`);
  **cone angle `θ`** (`GX.coneAngle_coneApexCircle`, through the oriented
  `GX.coneApexTpEquiv : T_p HS² ≃ ℂ` and the lifted pair of holonomy `R̃(2θ)`), its point future
  time-like (`GX.coneApexCircle_pt_mem`): an elliptic circle.
* **(2) The model map.** `GX.coneApexSuspPH θ`, `(r, φ) ↦ [φ, arctan (tanh r)]`, an open partial
  homeomorphism of the ball `{rad < 1}` of `HypPlaneCone θ` onto the neighbourhood
  `{t < arctan (tanh 1)}` of `p̄` in `𝔢(ℝ/θℤ)` (`BiSusp (AddCircle θ)`), apex to `p̄`
  (`GX.coneApexSuspPH_apex`); the ray `cosh r p + sinh r u` is the ray `cos t p + sin t u` when
  `tan t = tanh r` (`GX.snToHS_hypPlaneEmb_eq_arcPt`), so in a sector chart and the cone chart
  over the same angle the map reads as the identity: **an HS-isomorphism**
  (`GX.isIso_coneApexSuspPH`), proved from one pair of charts per point
  (`GX.SingularHSStructure.isIso_of_exists_chart`).
* **(3) Every cone structure.** `GX.UnorientedHypConeStructure.isIso_toHS_coneApexSusp` (a cone
  chart followed by the model map), `…exists_isIso_toHS_coneApexSusp`, and
  **`GX.UnorientedHypConeStructure.isSingularHSSurface_toHS`**: on a Hausdorff space, every
  hyperbolic cone structure (unoriented included) is a `GX.IsSingularHSSurface` (the surface
  charts through `GX.isTopologicalSurface_of_forall_chart`). It is **causal**
  (`…isCausal_toHS`: no CCC, there being no de Sitter point; no singularity of degree `≥ 4`, every
  apex link having the degree `0` of the time-like `ℝ/αℤ`), and **positive** when its cone angles
  are `< 2π` (`…isPositive_toHS`, `GX.isPositive_coneApexCircle`).
* **(4) The double.** **`GX.HypTriangle.isSingularHSSurface_double`**: `t.HypDouble` is a compact
  singular HS-surface `≃ₜ 𝕊²`, singular at the three vertices, `v_i` the apex of
  `𝔢(ℝ/2α_iℤ)` (cone angle `2α_i`, elliptic), no de Sitter point, every chart value in `ℍ²₊`:
  the Big Bang of `bbsthm:thierry` (3); `GX.HypTriangle.isCausal_isPositive_double`. Instances:
  `GX.exists_bigBang_sphere_pi_div_four` (`α = (π/4, π/4, π/4)`), the single cone
  `GX.isSingularHSSurface_selfConeStructure_pi`, and the Big Crunch side
  `GX.isSingularHSSurface_hypPlaneLowerStructure` (every chart value in `ℍ²₋`).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « an oriented surface » (l.949) | ⚠ the strict reading `GX.IsTopologicalSurface` (OQ-104; « oriented » not a field, `GX.BBS.HSSuspension` SCOPE (d)); derived from `[T2Space S]` and the charts |
| « a discrete subset `𝒮` » (l.949) | ✓ the cone points (`discreteTopology_sing`) |
| « `Σ ∖ 𝒮` regular HS-surface » (l.950) | ✓ through `toHS` (T-bbs-hyp-cone-hs) |
| « HS-isomorphic to an open subset of `𝔢(L)` » (l.951–952) | ✓ `SingularHSStructure.IsIso` onto `{t < arctan (tanh 1)} ⊂ 𝔢(ℝ/αℤ)`, the cone point to `p̄` |
| « a `(Γ_p, ℓ(p))`-circle `L` » (l.952) | ✓ `coneApexCircle α`, at the pole, cone angle `α` (the cone angle of the point) |
| « no de Sitter region … a singular hyperbolic sphere … Big Bang » (l.2187–2189) | ✓ the double, with `toHS` (T-bbs-hyp-cone-hs); « only one hyperbolic region » ⚠ pointwise (SCOPE (c)) |
| « the double of a hyperbolic triangle » (l.2232–2233) | ✓ `HypTriangle.isSingularHSSurface_double`, every triangle (`α_i > 0`, `Σ α_i < π`) |
| the hypotheses of `bbsthm:thierry` (causal, positive) | ✓ `isCausal_isPositive_double`, positivity as `SingularHSStructure.IsPositive`; the record of DEC-250 (b) is `IsPositiveGlue`, which agrees with it at time-like links (`GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike`, `GX/BBS/HolonomyBridge.lean`), every apex link here being time-like |

## SCOPE (disclosed)

* **(a) Definitional choice (DEC-213).** The link is the explicit circle `ℝ/θℤ` at the pole with
  explicit developing data, not the circle of `GX.exists_elliptic_coneAngle` with the tent-averaged
  data of `GX.GammaLinkCircle.nonempty_devData`; `GX.IsSingularHSSurface` is existential in
  `(L, C, Δ)`, and the cone angle of `ℝ/θℤ` is proved to be `θ`. That the two circles are
  isomorphic (uniqueness of the elliptic circle of a cone angle) is not formalized
  (`GX.BBS.EllipticAngle` SCOPE (b)).
* **(b) Hausdorff.** `isSingularHSSurface_toHS` assumes `[T2Space S]`; it is necessary, as
  `GX.IsSingularHSSurface` includes it, and a cone structure alone does not give it.
* **(c) One region.** « Only one hyperbolic region » is read pointwise (every chart value in
  `ℍ²₊`), as in `GX.Lorentz.HypConeHS` SCOPE (b); the connectedness of `𝕊²` minus three points is
  not proved here.
* **(d) Big Crunch.** The past side is the lower plane `hypPlaneLowerStructure` (no cone point);
  a double charted on the lower sheet (the antipode of the double) is not built here; the antipodal
  HS-structure of the double is in `GX.Lorentz.ThierryCrunch`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypConeHS`, `GX.BBS.EllipticAngle`,
`GX.BBS.HSApexDegree`, `GX.BBS.BiSuspQuotient`, `GX.BBS.HSCausal`, `GX.BBS.LinkDeterminesTimelike`
(DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 0. HS-isomorphisms from one pair of charts per point -/

namespace SingularHSStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **One pair of charts per regular point suffices** for an HS-isomorphism: the chart changes
of the two atlases are in `SO₀(1,2)`, so a reading `e' ∘ φ = g • e` near `x` in one pair of charts
gives one in every pair. -/
theorem isIso_of_exists_chart {A : SingularHSStructure M} {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} (h₁ : ∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing)
    (h₂ : ∀ x ∈ φ.source, x ∉ A.sing → ∃ e ∈ A.atlas, x ∈ e.source ∧ ∃ e' ∈ B.atlas,
      φ x ∈ e'.source ∧ ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, e' (φ y) = g • e y) :
    A.IsIso B φ := by
  refine ⟨h₁, fun x hx hxA e₁ he₁ hxe₁ e₁' he₁' hxe₁' => ?_⟩
  obtain ⟨e, he, hxe, e', he', hxe', g, hg⟩ := h₂ x hx hxA
  obtain ⟨g₁, hg₁⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) hxe₁ hxe
  obtain ⟨g₂, hg₂⟩ := eventually_smul_eq_of_mem_gxGroupoid (B.compatible e' he' e₁' he₁') hxe'
    hxe₁'
  refine ⟨g₂ * g * g₁, ?_⟩
  filter_upwards [hg, hg₁, (φ.continuousAt hx).eventually hg₂] with y h h1 h2
  rw [h2, h, h1, mul_smul, mul_smul]

end SingularHSStructure

/-! ## 1. The explicit elliptic circle `ℝ/θℤ` at the pole -/

section Circle

/-- The unit space-like vector of angle `a` at the pole: `(0, cos a, sin a)`. -/
def coneApexDir (a : ℝ) : 𝕄 := (0, Complex.orthonormalBasisOneI.repr (Circle.exp a : ℂ))

theorem tpMk_coneApexDir_ne (a : ℝ) : tpMk (HS.pole 2) (coneApexDir a) ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff (HS.pole 2)).1 h
  have h2 := congrArg Prod.snd hc
  have h1 := congrArg Prod.fst hc
  simp only [coneApexDir, HS.pole, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one,
    smul_zero] at h1 h2
  have h3 := congrArg Complex.orthonormalBasisOneI.repr.symm h2
  simp only [LinearIsometryEquiv.symm_apply_apply, map_zero] at h3
  exact Circle.coe_ne_zero _ h3

/-- The direction of angle `a` in the link `ℓ(p)` of the pole. -/
def coneApexLinkDev (a : ℝ) : Link (HS.pole 2) := dirOf (HS.pole 2) (coneApexDir a)

/-- **The rotation by `c` about the pole**, an element of `Γ_p`. -/
def coneApexRot (c : ℝ) : GammaP (HS.pole 2) :=
  ⟨⟨minkSpaceRot (Circle.exp c), minkSpaceRot_mem_lorentz _⟩, by
    show minkSpaceRot (Circle.exp c) ((1, 0) : 𝕄) = (1, 0)
    rw [minkSpaceRot_apply]
    simp⟩

theorem coneApexRot_apply (c a : ℝ) :
    (((coneApexRot c : GammaP (HS.pole 2)) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (coneApexDir a) = coneApexDir (a + c) := by
  show minkSpaceRot (Circle.exp c) (coneApexDir a) = coneApexDir (a + c)
  rw [minkSpaceRot_apply]
  simp only [coneApexDir]
  congr 1
  simp [spaceRot, rotation_apply, Circle.exp_add, mul_comm]

theorem coneApexRot_smul (c a : ℝ) :
    coneApexRot c • coneApexLinkDev a = coneApexLinkDev (a + c) := by
  rw [coneApexLinkDev, coneApexLinkDev, ← coneApexRot_apply, dirOf_gammaP _ _
    (tpMk_coneApexDir_ne a)]

/-- `T_p HS² ≃ ℂ` at the pole, `[(t, y)] ↦ y`. -/
def coneApexTpLin : 𝕄 →ₗ[ℝ] ℂ :=
  (Complex.orthonormalBasisOneI.repr.symm.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) ∘ₗ
    LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))

theorem coneApexTpLin_apply (v : 𝕄) :
    coneApexTpLin v = Complex.orthonormalBasisOneI.repr.symm v.2 := rfl

theorem ker_coneApexTpLin : LinearMap.ker coneApexTpLin = ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄) := by
  ext v
  rw [LinearMap.mem_ker, coneApexTpLin_apply, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h2 : v.2 = 0 := by
      have h3 := congrArg Complex.orthonormalBasisOneI.repr h
      rwa [LinearIsometryEquiv.apply_symm_apply, map_zero] at h3
    refine ⟨v.1, Prod.ext ?_ ?_⟩
    · show v.1 * 1 = v.1
      ring
    · show v.1 • (0 : EuclideanSpace ℝ (Fin 2)) = v.2
      rw [smul_zero, h2]
  · rintro ⟨c, rfl⟩
    show Complex.orthonormalBasisOneI.repr.symm (c • (0 : EuclideanSpace ℝ (Fin 2))) = 0
    simp

theorem coneApexTpLin_surjective : Function.Surjective coneApexTpLin := fun z =>
  ⟨(0, Complex.orthonormalBasisOneI.repr z), by simp [coneApexTpLin_apply]⟩

/-- **The standard oriented identification** `T_p HS² ≃ ℂ` at the pole, `[(t, y)] ↦ y`. -/
def coneApexTpEquiv : TpHS (HS.pole 2) ≃ₗ[ℝ] ℂ :=
  (Submodule.quotEquivOfEq _ _ ker_coneApexTpLin.symm).trans
    (LinearMap.quotKerEquivOfSurjective coneApexTpLin coneApexTpLin_surjective)

theorem coneApexTpEquiv_mk (v : 𝕄) :
    coneApexTpEquiv (tpMk (HS.pole 2) v) = Complex.orthonormalBasisOneI.repr.symm v.2 := rfl

theorem linkHomeomorph_coneApexLinkDev (a : ℝ) :
    linkHomeomorph (HS.pole 2) coneApexTpEquiv (coneApexLinkDev a) = Circle.exp a := by
  have key : ∀ (c : ℝ) (z : ℂ), 0 < c → ‖z‖ = 1 → ‖c • z‖⁻¹ • (c • z) = z := fun c z hc hz => by
    rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hc, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  have hn : 0 < ‖tpMk (HS.pole 2) (coneApexDir a)‖ := norm_pos_iff.2 (tpMk_coneApexDir_ne a)
  apply Circle.ext
  rw [coe_linkHomeomorph, coneApexLinkDev, coe_dirOf _ (tpMk_coneApexDir_ne a), map_smul,
    coneApexTpEquiv_mk]
  have e : Complex.orthonormalBasisOneI.repr.symm (coneApexDir a).2 = (Circle.exp a : ℂ) :=
    LinearIsometryEquiv.symm_apply_apply _ _
  rw [e]
  exact key _ _ (inv_pos.2 hn) (Circle.norm_coe _)

/-- **`ℝ/2πℤ ≃ₜ ℓ(p)`** at the pole, `a ↦` the direction of angle `a`. -/
def coneApexLinkHomeo : AddCircle (2 * π) ≃ₜ Link (HS.pole 2) :=
  AddCircle.homeomorphCircle'.trans (linkHomeomorph (HS.pole 2) coneApexTpEquiv).symm

theorem coneApexLinkHomeo_coe (a : ℝ) : coneApexLinkHomeo (a : AddCircle (2 * π)) =
    coneApexLinkDev a := by
  rw [coneApexLinkHomeo, Homeomorph.trans_apply, AddCircle.homeomorphCircle'_apply_mk,
    Homeomorph.symm_apply_eq, linkHomeomorph_coneApexLinkDev]

end Circle

/-! ## 2. Sector charts of `ℝ/αℤ` -/

section AngSector

variable {α β : ℝ} [Fact (0 < α)] [Fact (0 < β)]

/-- The map `ℝ/αℤ → ℝ/βℤ` about `φ₀`: `φ₀ + u ↦ φ₀ + u`, `u ∈ [−α/2, α/2[`. -/
def addCircleSectorMap (α β φ₀ : ℝ) [Fact (0 < α)] (x : AddCircle α) : AddCircle β :=
  ((φ₀ + angRep α (x - φ₀) : ℝ) : AddCircle β)

theorem addCircleSectorMap_mem {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : AddCircle α}
    (hx : ‖x - (φ₀ : AddCircle α)‖ < δ) :
    ‖addCircleSectorMap α β φ₀ x - (φ₀ : AddCircle β)‖ < δ := by
  have hβ : 0 < β := Fact.out
  rw [addCircleSectorMap, AddCircle.coe_add, add_sub_cancel_left]
  have hr : |angRep α (x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx
  rw [(AddCircle.norm_coe_eq_abs_iff β hβ.ne').2 (by rw [abs_of_pos hβ]; linarith)]
  exact hr

theorem addCircleSectorMap_addCircleSectorMap {φ₀ δ : ℝ} (hδβ : δ ≤ β / 4) {x : AddCircle α}
    (hx : ‖x - (φ₀ : AddCircle α)‖ < δ) :
    addCircleSectorMap β α φ₀ (addCircleSectorMap α β φ₀ x) = x := by
  have hβ : 0 < β := Fact.out
  have hr : |angRep α (x - φ₀)| < δ := by rw [← norm_eq_abs_angRep]; exact hx
  have e : addCircleSectorMap α β φ₀ x - (φ₀ : AddCircle β) =
      ((angRep α (x - φ₀) : ℝ) : AddCircle β) := by
    rw [addCircleSectorMap, AddCircle.coe_add]; abel
  rw [addCircleSectorMap, e, angRep_coe (by linarith), AddCircle.coe_add, coe_angRep]
  abel

omit [Fact (0 < β)] in
theorem continuousAt_addCircleSectorMap {φ₀ : ℝ} {x : AddCircle α}
    (hx : ‖x - (φ₀ : AddCircle α)‖ < α / 2) : ContinuousAt (addCircleSectorMap α β φ₀) x :=
  continuous_quotient_mk'.continuousAt.comp (continuousAt_const.add
    (ContinuousAt.comp (g := angRep α) (f := fun z => z - (φ₀ : AddCircle α))
      (continuousAt_angRep hx) (continuousAt_id.sub continuousAt_const)))

/-- **The sector chart** `ℝ/αℤ ⊇ B(φ₀, δ) → B(φ₀, δ) ⊆ ℝ/βℤ`, `δ ≤ α/4, β/4`. -/
def addCircleSectorPH (α β φ₀ δ : ℝ) [Fact (0 < α)] [Fact (0 < β)] (hδα : δ ≤ α / 4)
    (hδβ : δ ≤ β / 4) : OpenPartialHomeomorph (AddCircle α) (AddCircle β) where
  toFun := addCircleSectorMap α β φ₀
  invFun := addCircleSectorMap β α φ₀
  source := {x | ‖x - (φ₀ : AddCircle α)‖ < δ}
  target := {x | ‖x - (φ₀ : AddCircle β)‖ < δ}
  map_source' _ hx := addCircleSectorMap_mem hδβ hx
  map_target' _ hx := addCircleSectorMap_mem hδα hx
  left_inv' _ hx := addCircleSectorMap_addCircleSectorMap hδβ hx
  right_inv' _ hx := addCircleSectorMap_addCircleSectorMap hδα hx
  open_source := isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const
  open_target := isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
    continuous_const
  continuousOn_toFun x hx := (continuousAt_addCircleSectorMap (by
    have := (Fact.out : 0 < α); have h : ‖x - (φ₀ : AddCircle α)‖ < δ := hx
    linarith)).continuousWithinAt
  continuousOn_invFun x hx := (continuousAt_addCircleSectorMap (by
    have := (Fact.out : 0 < β); have h : ‖x - (φ₀ : AddCircle β)‖ < δ := hx
    linarith)).continuousWithinAt

end AngSector

/-! ## 3. The `(Γ_p, ℓ(p))`-circle `ℝ/θℤ` and its developing data -/

section PoleCircle

variable (θ : ℝ) [Fact (0 < θ)]

/-- The half-angle of the charts of `ℝ/θℤ`. -/
def coneApexδ : ℝ := min (θ / 4) (π / 2)

theorem coneApexδ_pos : 0 < coneApexδ θ :=
  lt_min (by linarith [(Fact.out : 0 < θ)]) (by linarith [pi_pos])

omit [Fact (0 < θ)] in
theorem coneApexδ_le : coneApexδ θ ≤ θ / 4 := min_le_left _ _

omit [Fact (0 < θ)] in
theorem coneApexδ_le_pi : coneApexδ θ ≤ π / 2 := min_le_right _ _

omit [Fact (0 < θ)] in
theorem coneApexδ_le_two_pi : coneApexδ θ ≤ 2 * π / 4 := by
  have := coneApexδ_le_pi θ; linarith

/-- **The chart of `ℝ/θℤ` about `φ₀`**: `φ₀ + u ↦` the direction of angle `φ₀ + u` at the pole,
`|u| < δ`. -/
def coneApexChart (φ₀ : ℝ) : OpenPartialHomeomorph (AddCircle θ) (Link (HS.pole 2)) :=
  (addCircleSectorPH θ (2 * π) φ₀ (coneApexδ θ) (coneApexδ_le θ) (coneApexδ_le_two_pi θ)).trans
    coneApexLinkHomeo.toOpenPartialHomeomorph

variable {θ}

theorem coneApexChart_apply (φ₀ : ℝ) (x : AddCircle θ) :
    coneApexChart θ φ₀ x = coneApexLinkDev (φ₀ + angRep θ (x - φ₀)) :=
  coneApexLinkHomeo_coe _

theorem coneApexChart_source (φ₀ : ℝ) :
    (coneApexChart θ φ₀).source = {x | ‖x - (φ₀ : AddCircle θ)‖ < coneApexδ θ} := by
  simp [coneApexChart, addCircleSectorPH]

theorem mem_coneApexChart_source_self (x : AddCircle θ) :
    x ∈ (coneApexChart θ (angRep θ x)).source := by
  rw [coneApexChart_source]
  show ‖x - ((angRep θ x : ℝ) : AddCircle θ)‖ < coneApexδ θ
  rw [coe_angRep, sub_self, norm_zero]
  exact coneApexδ_pos θ

/-- The real angle `φ₀ + angRep (x − φ₀)` of a point of a chart is a real lift: two of them differ
by a constant multiple of `θ` near every point where both are continuous. -/
theorem eventually_angle_eq {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ z, ((f z : ℝ) : AddCircle θ) = (g z : AddCircle θ)) :
    ∀ᶠ z in 𝓝 x, g z = f z + (g x - f x) := by
  have hθ : 0 < θ := Fact.out
  have hz : ∀ z, (((g z - f z : ℝ)) : AddCircle θ) = 0 := fun z => by
    rw [AddCircle.coe_sub, h, sub_self]
  filter_upwards [eventually_eq_of_coe_eq_zero hθ (hg.sub hf) hz] with z hz'
  linarith

/-- Continuity of the real angle of a chart, at a point of its source. -/
theorem continuousAt_chartAngle {X : Type*} [TopologicalSpace X] {u : X → AddCircle θ} {x : X}
    (hu : ContinuousAt u x) {φ₀ : ℝ} (hx : ‖u x - (φ₀ : AddCircle θ)‖ < θ / 2) :
    ContinuousAt (fun z => φ₀ + angRep θ (u z - φ₀)) x :=
  continuousAt_const.add (ContinuousAt.comp (g := angRep θ)
    (f := fun z => u z - (φ₀ : AddCircle θ)) (continuousAt_angRep hx) (hu.sub continuousAt_const))

theorem coe_chartAngle (φ₀ : ℝ) (x : AddCircle θ) :
    (((φ₀ + angRep θ (x - φ₀) : ℝ)) : AddCircle θ) = x := by
  rw [AddCircle.coe_add, coe_angRep]; abel

theorem chartAngle_lt {φ₀ : ℝ} {x : AddCircle θ} (hx : x ∈ (coneApexChart θ φ₀).source) :
    ‖x - (φ₀ : AddCircle θ)‖ < θ / 2 := by
  rw [coneApexChart_source] at hx
  have h1 : ‖x - (φ₀ : AddCircle θ)‖ < coneApexδ θ := hx
  have := coneApexδ_le θ
  linarith [(Fact.out : 0 < θ)]

/-- **The chart changes of `ℝ/θℤ` are rotations about the pole by multiples of `θ`**, in `Γ_p`. -/
theorem coneApexChart_compat (φ₀ φ₁ : ℝ) :
    (coneApexChart θ φ₀).symm.trans (coneApexChart θ φ₁) ∈
      gxGroupoid (GammaP (HS.pole 2)) (Link (HS.pole 2)) := by
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  have h0 := continuousAt_chartAngle continuousAt_id (chartAngle_lt hx.1)
  have h1 := continuousAt_chartAngle continuousAt_id (chartAngle_lt hx.2)
  refine ⟨coneApexRot ((φ₁ + angRep θ (x - φ₁)) - (φ₀ + angRep θ (x - φ₀))), ?_⟩
  filter_upwards [eventually_angle_eq h0 h1 fun z => by
    simp only [id]; rw [coe_chartAngle, coe_chartAngle]] with z hz
  simp only [id] at hz
  rw [coneApexChart_apply, coneApexChart_apply, coneApexRot_smul, ← hz]

/-- The charted space `ℝ/θℤ` over `ℓ(p)`. -/
@[reducible] def coneApexChartedSpace : ChartedSpace (Link (HS.pole 2)) (AddCircle θ) where
  atlas := range (coneApexChart θ)
  chartAt x := coneApexChart θ (angRep θ x)
  mem_chart_source x := mem_coneApexChart_source_self x
  chart_mem_atlas _ := mem_range_self _

variable (θ) in
/-- **The elliptic `(Γ_p, ℓ(p))`-circle of cone angle `θ` at the pole**: `ℝ/θℤ`, charted by the
directions of angle `φ` at the pole, the chart changes rotations by multiples of `θ`. -/
def coneApexCircle : GammaLinkCircle (AddCircle θ) where
  pt := HS.pole 2
  atlas := coneApexChartedSpace
  hasGroupoid := by
    letI := coneApexChartedSpace (θ := θ)
    exact ⟨fun {e e'} he he' => by
      obtain ⟨φ₀, rfl⟩ := he
      obtain ⟨φ₁, rfl⟩ := he'
      exact coneApexChart_compat φ₀ φ₁⟩
  isCircle := ⟨(AddCircle.homeomorphAddCircle θ (2 * π) (Fact.out : 0 < θ).ne'
    (by positivity)).trans AddCircle.homeomorphCircle'⟩

theorem coneApexCircle_pt : (coneApexCircle θ).pt = HS.pole 2 := rfl

/-- The periodic covering `s ↦ θ s` of `ℝ/θℤ`. -/
def coneApexE (s : ℝ) : AddCircle θ := ((θ * s : ℝ) : AddCircle θ)

theorem isPeriodicCover_coneApexE : IsPeriodicCover (coneApexE (θ := θ)) := by
  have hθ : 0 < θ := Fact.out
  refine ⟨?_, fun x => ?_, fun s => ?_, fun s t h => ?_⟩
  · have := (AddCircle.isCoveringMap_coe θ).comp_homeomorph (Homeomorph.mulLeft₀ θ hθ.ne')
    exact this
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨y / θ, by rw [coneApexE, mul_div_cancel₀ _ hθ.ne']⟩
  · rw [coneApexE, coneApexE, mul_add, mul_one, AddCircle.coe_add, AddCircle.coe_period,
      add_zero]
  · have h' : (((θ * t - θ * s : ℝ)) : AddCircle θ) = 0 := by
      rw [AddCircle.coe_sub]; exact sub_eq_zero.2 h.symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff θ).1 h'
    refine ⟨n, ?_⟩
    rw [zsmul_eq_mul] at hn
    have : θ * (t - s - n) = 0 := by linear_combination -hn
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hθ.ne'
    · linarith

omit [Fact (0 < θ)] in
theorem continuous_coneApexE : Continuous (coneApexE (θ := θ)) :=
  continuous_quotient_mk'.comp (continuous_const.mul continuous_id)

omit [Fact (0 < θ)] in
theorem continuous_coneApexDir : Continuous coneApexDir :=
  continuous_const.prodMk (Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_subtype_val.comp Circle.exp.continuous))

/-- **A real lift of a chart angle along `E` is `θ s` plus a constant**: near `s`, the angle of
`E s'` in the chart about `φ₀` is `θ s'` up to a fixed multiple of `θ`. -/
theorem eventually_chartAngle_coneApexE {φ₀ s : ℝ}
    (hs : ‖coneApexE s - (φ₀ : AddCircle θ)‖ < θ / 2) :
    ∀ᶠ s' in 𝓝 s, θ * s' = (φ₀ + angRep θ (coneApexE s' - (φ₀ : AddCircle θ))) +
      (θ * s - (φ₀ + angRep θ (coneApexE s - (φ₀ : AddCircle θ)))) :=
  eventually_angle_eq (continuousAt_chartAngle continuous_coneApexE.continuousAt hs)
    (continuous_const.mul continuous_id).continuousAt fun z => by rw [coe_chartAngle]; rfl

variable (θ) in
/-- **The developing data of `coneApexCircle θ`**: `E s = θ s mod θ`, the developing map
`s ↦` the direction of angle `θ s`, holonomy the rotation by `θ`, the lift
`s ↦ (0, cos θs, sin θs)`. -/
def coneApexDevData : (coneApexCircle θ).DevData where
  E := coneApexE
  periodic := isPeriodicCover_coneApexE
  d s := coneApexLinkDev (θ * s)
  dev s := by
    set φ₀ := angRep θ (coneApexE (θ := θ) s)
    have hs : ‖coneApexE s - (φ₀ : AddCircle θ)‖ < θ / 2 := by
      rw [coe_angRep, sub_self, norm_zero]; exact half_pos Fact.out
    refine ⟨coneApexRot (θ * s - (φ₀ + angRep θ (coneApexE s - (φ₀ : AddCircle θ)))), ?_⟩
    filter_upwards [eventually_chartAngle_coneApexE hs] with s' hs'
    show coneApexLinkDev (θ * s') = (coneApexRot (θ * s - (φ₀ + angRep θ (coneApexE s -
      (φ₀ : AddCircle θ)))) : GammaP (HS.pole 2)) • coneApexChart θ φ₀ (coneApexE s')
    rw [coneApexChart_apply, coneApexRot_smul, ← hs']
  hol := coneApexRot θ
  d_add_one s := by
    show coneApexLinkDev (θ * (s + 1)) = coneApexRot θ • coneApexLinkDev (θ * s)
    rw [coneApexRot_smul, mul_add, mul_one]
  vlift s := coneApexDir (θ * s)
  continuous_vlift := continuous_coneApexDir.comp (continuous_const.mul continuous_id)
  tpMk_vlift_ne s := tpMk_coneApexDir_ne _
  dirOf_vlift _ := rfl
  vlift_add_one s := by
    show coneApexDir (θ * (s + 1)) = _
    rw [coneApexRot_apply, mul_add, mul_one]

theorem coneApexDevData_E : (coneApexDevData θ).E = coneApexE := rfl

end PoleCircle

/-! ## 4. The height `t = arctan (tanh r)` -/

section Height

theorem continuous_tanh' : Continuous Real.tanh := by
  have e : Real.tanh = fun r => sinh r / cosh r := funext fun r => Real.tanh_eq_sinh_div_cosh r
  rw [e]
  exact continuous_sinh.div continuous_cosh fun r => (cosh_pos r).ne'

theorem tanh_mem_Ioo (r : ℝ) : Real.tanh r ∈ Ioo (-1 : ℝ) 1 :=
  ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩

theorem tanh_strictMono' : StrictMono Real.tanh := fun r s h => by
  by_contra hc
  rw [not_lt] at hc
  have := Real.artanh_le_artanh (tanh_mem_Ioo s).1 (tanh_mem_Ioo r).2 hc
  rw [Real.artanh_tanh, Real.artanh_tanh] at this
  linarith

theorem tanh_pos_of_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  have := tanh_strictMono' hr
  rwa [Real.tanh_zero] at this

/-- **The height of the radius `r`** on the suspension: `t = arctan (tanh r)`, so that the ray
`cosh r · p + sinh r · u` is the ray `cos t · p + sin t · u`. -/
def coneApexHt (r : ℝ) : ℝ := arctan (Real.tanh r)

/-- The radius of the height `t`: `r = artanh (tan t)`. -/
def coneApexRad (t : ℝ) : ℝ := Real.artanh (tan t)

theorem continuous_coneApexHt : Continuous coneApexHt := continuous_arctan.comp continuous_tanh'

theorem coneApexHt_strictMono : StrictMono coneApexHt :=
  arctan_strictMono.comp tanh_strictMono'

theorem coneApexHt_zero : coneApexHt 0 = 0 := by
  rw [coneApexHt, Real.tanh_zero, arctan_zero]

theorem coneApexHt_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ coneApexHt r := by
  rw [← coneApexHt_zero]; exact coneApexHt_strictMono.monotone hr

theorem coneApexHt_pos {r : ℝ} (hr : 0 < r) : 0 < coneApexHt r := by
  rw [← coneApexHt_zero]; exact coneApexHt_strictMono hr

theorem coneApexHt_lt (r : ℝ) : coneApexHt r < π / 4 := by
  rw [coneApexHt, ← arctan_one]; exact arctan_strictMono (Real.tanh_lt_one r)

theorem coneApexHt_mem {r : ℝ} (hr : 0 ≤ r) : coneApexHt r ∈ Icc (0 : ℝ) π :=
  ⟨coneApexHt_nonneg hr, by linarith [coneApexHt_lt r, pi_pos]⟩

theorem coneApexRad_coneApexHt (r : ℝ) : coneApexRad (coneApexHt r) = r := by
  rw [coneApexRad, coneApexHt, tan_arctan, Real.artanh_tanh]

theorem tan_mem_Ioo {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 4) : tan t ∈ Ioo (-1 : ℝ) 1 := by
  refine ⟨by linarith [tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith)], ?_⟩
  have := tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) h1
  rwa [tan_pi_div_four] at this

theorem coneApexHt_coneApexRad {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 4) :
    coneApexHt (coneApexRad t) = t := by
  rw [coneApexHt, coneApexRad, Real.tanh_artanh (tan_mem_Ioo h0 h1),
    arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]

theorem coneApexRad_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 4) : 0 ≤ coneApexRad t :=
  Real.artanh_nonneg (tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith))

theorem coneApexRad_pos {t : ℝ} (h0 : 0 < t) (h1 : t < π / 4) : 0 < coneApexRad t := by
  have h := coneApexHt_coneApexRad h0.le h1
  rcases (coneApexRad_nonneg h0.le h1).lt_or_eq with h' | h'
  · exact h'
  · rw [← h', coneApexHt_zero] at h; exact absurd h h0.ne

theorem continuousAt_artanh' {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : ContinuousAt Real.artanh x := by
  have h1 : 0 < 1 - x := by linarith [hx.2]
  have h2 : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) h1
  show ContinuousAt (fun y => log √((1 + y) / (1 - y))) x
  exact ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
    h1.ne').sqrt.log (Real.sqrt_pos.2 h2).ne'

/-- The height of the radius `1`. -/
def coneApexT₁ : ℝ := coneApexHt 1

theorem coneApexT₁_pos : 0 < coneApexT₁ := coneApexHt_pos one_pos

theorem coneApexT₁_lt : coneApexT₁ < π / 4 := coneApexHt_lt 1

theorem coneApexRad_T₁ : coneApexRad coneApexT₁ = 1 := coneApexRad_coneApexHt 1

/-- The radius profile of the inverse map, continuous on `ℝ`: `artanh (tan t)` on `[0, t₁]`,
clamped, then pushed below `0` before `π` (so that the south apex goes to the apex). -/
def coneApexG (t : ℝ) : ℝ :=
  coneApexRad (projIcc 0 coneApexT₁ coneApexT₁_pos.le t) - 4 * max 0 (t - coneApexT₁)

theorem continuous_coneApexG : Continuous coneApexG := by
  have hc : ContinuousOn coneApexRad (Icc 0 coneApexT₁) := fun t ht => by
    have hlt : t < π / 4 := lt_of_le_of_lt ht.2 coneApexT₁_lt
    refine ContinuousAt.continuousWithinAt ?_
    have hcos : cos t ≠ 0 := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1],
      by linarith [pi_pos]⟩).ne'
    exact (continuousAt_artanh' (tan_mem_Ioo ht.1 hlt)).comp
      (continuousOn_tan.continuousAt (IsOpen.mem_nhds
        (isOpen_ne_fun continuous_cos continuous_const) hcos))
  have h1 : Continuous fun t => coneApexRad (projIcc 0 coneApexT₁ coneApexT₁_pos.le t) :=
    (continuousOn_iff_continuous_restrict.1 hc).comp continuous_projIcc
  exact h1.sub (continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))

theorem coneApexG_of_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ coneApexT₁) : coneApexG t = coneApexRad t := by
  rw [coneApexG, projIcc_of_mem _ ⟨h0, h1⟩, max_eq_left (by linarith)]
  ring

theorem coneApexG_zero : coneApexG 0 = 0 := by
  rw [coneApexG_of_le le_rfl coneApexT₁_pos.le, coneApexRad, tan_zero, Real.artanh_zero]

theorem coneApexG_pi_nonpos : coneApexG π ≤ 0 := by
  have h := coneApexT₁_lt
  rw [coneApexG, projIcc_of_right_le _ (by linarith [pi_pos]), max_eq_right (by linarith [pi_pos])]
  show coneApexRad coneApexT₁ - 4 * (π - coneApexT₁) ≤ 0
  rw [coneApexRad_T₁]
  nlinarith [pi_gt_three]

end Height

/-! ## 5. The model map `HypPlaneCone θ ⊇ B(apex, 1) → 𝔢(L)` -/

section ModelMap

variable {θ : ℝ} [Fact (0 < θ)]

/-- **The model map** `(r, φ) ↦ [φ, arctan (tanh r)]`, `HypPlaneCone θ → 𝔢(ℝ/θℤ)`. -/
def coneApexMap (x : HypPlaneCone θ) : BiSusp (AddCircle θ) :=
  BiSusp.mk (HypPlaneCone.dirOf x)
    ⟨coneApexHt (HypPlaneCone.rad x), coneApexHt_mem (HypPlaneCone.rad_nonneg x)⟩

omit [Fact (0 < θ)] in
theorem ht_coneApexMap (x : HypPlaneCone θ) :
    BiSusp.ht (coneApexMap x) = coneApexHt (HypPlaneCone.rad x) := rfl

/-- The inverse profile, before descending to the quotient. -/
def coneApexInvAux (σ : AddCircle θ) (t : ℝ) : HypPlaneCone θ :=
  HypPlaneCone.polarClamp zero_le_one (coneApexG t, σ)

omit [Fact (0 < θ)] in
theorem polarClamp_of_nonpos {u : ℝ} (hu : u ≤ 0) (σ : AddCircle θ) :
    HypPlaneCone.polarClamp zero_le_one (u, σ) = HypPlaneCone.apex :=
  HypPlaneCone.mk_eq_apex (by
    show ((projIcc 0 1 zero_le_one u : Icc (0 : ℝ) 1) : ℝ) = 0
    rw [projIcc_of_le_left _ hu])

/-- **The inverse model map** `[σ, t] ↦ (artanh (tan t), σ)` (clamped off the target). -/
def coneApexInv : BiSusp (AddCircle θ) → HypPlaneCone θ :=
  BiSusp.lift coneApexInvAux
    (fun σ σ' => by
      rw [coneApexInvAux, coneApexInvAux, coneApexG_zero, polarClamp_of_nonpos le_rfl,
        polarClamp_of_nonpos le_rfl])
    (fun σ σ' => by
      rw [coneApexInvAux, coneApexInvAux, polarClamp_of_nonpos coneApexG_pi_nonpos,
        polarClamp_of_nonpos coneApexG_pi_nonpos])

omit [Fact (0 < θ)] in
theorem continuous_coneApexInv : Continuous (coneApexInv (θ := θ)) :=
  BiSusp.continuous_lift _ _ ((HypPlaneCone.continuous_polarClamp zero_le_one).comp
    ((continuous_coneApexG.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst))

omit [Fact (0 < θ)] in
theorem coneApexInv_mk {σ : AddCircle θ} {t : Icc (0 : ℝ) π} (ht : (t : ℝ) < coneApexT₁) :
    coneApexInv (BiSusp.mk σ t) =
      HypPlaneCone.mk ⟨coneApexRad t, σ, coneApexRad_nonneg t.2.1
        (ht.trans coneApexT₁_lt)⟩ := by
  have h1 : coneApexRad t < 1 := by
    rw [← coneApexHt_strictMono.lt_iff_lt, coneApexHt_coneApexRad t.2.1 (ht.trans coneApexT₁_lt)]
    exact ht
  show HypPlaneCone.polarClamp zero_le_one (coneApexG t, σ) = _
  rw [coneApexG_of_le t.2.1 ht.le]
  unfold HypPlaneCone.polarClamp
  congr 2
  rw [projIcc_of_mem _ ⟨coneApexRad_nonneg t.2.1 (ht.trans coneApexT₁_lt), h1.le⟩]

omit [Fact (0 < θ)] in
theorem rad_coneApexInv_lt {y : BiSusp (AddCircle θ)} (hy : BiSusp.ht y < coneApexT₁) :
    HypPlaneCone.rad (coneApexInv y) < 1 := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  rw [BiSusp.ht_mk] at hy
  rw [coneApexInv_mk hy, HypPlaneCone.rad_mk]
  show coneApexRad t < 1
  rw [← coneApexHt_strictMono.lt_iff_lt, coneApexHt_coneApexRad t.2.1 (hy.trans coneApexT₁_lt)]
  exact hy

omit [Fact (0 < θ)] in
theorem coneApexInv_coneApexMap {x : HypPlaneCone θ} (hx : HypPlaneCone.rad x < 1) :
    coneApexInv (coneApexMap x) = x := by
  have hlt : ((⟨coneApexHt (HypPlaneCone.rad x), coneApexHt_mem (HypPlaneCone.rad_nonneg x)⟩ :
      Icc (0 : ℝ) π) : ℝ) < coneApexT₁ := coneApexHt_strictMono hx
  rw [coneApexMap, coneApexInv_mk hlt]
  rcases (HypPlaneCone.rad_nonneg x).lt_or_eq with hr | hr
  · conv_rhs => rw [← HypPlaneCone.mk_rad_dirOf hr]
    congr 1
    exact HypPlaneConePoint.ext (coneApexRad_coneApexHt _) rfl
  · rw [HypPlaneCone.mk_eq_apex (by
      show coneApexRad (coneApexHt (HypPlaneCone.rad x)) = 0
      rw [coneApexRad_coneApexHt, ← hr])]
    exact (HypPlaneCone.rad_eq_zero.1 hr.symm).symm

omit [Fact (0 < θ)] in
theorem coneApexMap_coneApexInv {y : BiSusp (AddCircle θ)} (hy : BiSusp.ht y < coneApexT₁) :
    coneApexMap (coneApexInv y) = y := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  rw [BiSusp.ht_mk] at hy
  rw [coneApexInv_mk hy, coneApexMap, BiSusp.mk_eq_mk]
  have hr : HypPlaneCone.rad (HypPlaneCone.mk (⟨coneApexRad t, σ, coneApexRad_nonneg t.2.1
      (hy.trans coneApexT₁_lt)⟩ : HypPlaneConePoint θ)) = coneApexRad t := HypPlaneCone.rad_mk _
  have hht : coneApexHt (coneApexRad t) = t := coneApexHt_coneApexRad t.2.1 (hy.trans coneApexT₁_lt)
  rcases t.2.1.lt_or_eq with h0 | h0
  · refine Or.inl ⟨HypPlaneCone.dirOf_mk (coneApexRad_pos h0 (hy.trans coneApexT₁_lt)), ?_⟩
    apply Subtype.ext
    show coneApexHt (HypPlaneCone.rad _) = t
    rw [hr, hht]
  · refine Or.inr (Or.inl ⟨?_, h0.symm⟩)
    show coneApexHt (HypPlaneCone.rad _) = 0
    rw [hr, hht, ← h0]

theorem continuousAt_coneApexMap (x : HypPlaneCone θ) : ContinuousAt coneApexMap x := by
  rcases (HypPlaneCone.rad_nonneg x).lt_or_eq with hr | hr
  · have h1 : ContinuousAt (fun z : HypPlaneCone θ => ((⟨coneApexHt (HypPlaneCone.rad z),
        coneApexHt_mem (HypPlaneCone.rad_nonneg z)⟩ : Icc (0 : ℝ) π))) x :=
      (continuous_coneApexHt.comp HypPlaneCone.continuous_rad).subtype_mk _ |>.continuousAt
    exact BiSusp.continuous_mk'.continuousAt.comp
      (f := fun z : HypPlaneCone θ => (HypPlaneCone.dirOf z, ((⟨coneApexHt (HypPlaneCone.rad z),
        coneApexHt_mem (HypPlaneCone.rad_nonneg z)⟩ : Icc (0 : ℝ) π))))
      ((HypPlaneCone.continuousAt_dirOf hr).prodMk h1)
  · intro N hN
    have ht0 : ((⟨coneApexHt (HypPlaneCone.rad x), coneApexHt_mem (HypPlaneCone.rad_nonneg x)⟩ :
        Icc (0 : ℝ) π) : ℝ) = 0 := by
      show coneApexHt _ = 0
      rw [← hr, coneApexHt_zero]
    obtain ⟨ε, hε, hN'⟩ := BiSusp.exists_tube (Or.inl ht0) hN
    have hc : ContinuousAt (fun z : HypPlaneCone θ => coneApexHt (HypPlaneCone.rad z)) x :=
      (continuous_coneApexHt.comp HypPlaneCone.continuous_rad).continuousAt
    have hev : ∀ᶠ z in 𝓝 x, |coneApexHt (HypPlaneCone.rad z) - 0| < ε := by
      have := hc.eventually (Metric.ball_mem_nhds _ hε)
      filter_upwards [this] with z hz
      rw [Real.dist_eq] at hz
      rwa [← hr, coneApexHt_zero] at hz
    exact Filter.mem_map.2 (hev.mono fun z hz => hN' _ _ (by rw [ht0]; exact hz))

variable (θ) in
/-- **The model map as an open partial homeomorphism** of the ball `{rad < 1}` about the apex of
`HypPlaneCone θ` onto the neighbourhood `{t < arctan (tanh 1)}` of the apex `p̄` of `𝔢(ℝ/θℤ)`. -/
def coneApexSuspPH : OpenPartialHomeomorph (HypPlaneCone θ) (BiSusp (AddCircle θ)) where
  toFun := coneApexMap
  invFun := coneApexInv
  source := {x | HypPlaneCone.rad x < 1}
  target := {y | BiSusp.ht y < coneApexT₁}
  map_source' _ hx := coneApexHt_strictMono hx
  map_target' _ hy := rad_coneApexInv_lt hy
  left_inv' _ hx := coneApexInv_coneApexMap hx
  right_inv' _ hy := coneApexMap_coneApexInv hy
  open_source := isOpen_lt HypPlaneCone.continuous_rad continuous_const
  open_target := isOpen_lt BiSusp.continuous_ht continuous_const
  continuousOn_toFun x _ := (continuousAt_coneApexMap x).continuousWithinAt
  continuousOn_invFun := continuous_coneApexInv.continuousOn

theorem coneApexSuspPH_apply (x : HypPlaneCone θ) : coneApexSuspPH θ x = coneApexMap x := rfl

theorem apex_mem_coneApexSuspPH_source :
    (HypPlaneCone.apex : HypPlaneCone θ) ∈ (coneApexSuspPH θ).source := by
  show HypPlaneCone.rad _ < 1
  rw [(HypPlaneCone.rad_eq_zero).2 rfl]; exact one_pos

/-- The apex goes to the apex `p̄` (`t = 0`). -/
theorem coneApexSuspPH_apex :
    coneApexSuspPH θ HypPlaneCone.apex = BiSusp.north (AddCircle θ) := by
  rw [coneApexSuspPH_apply, coneApexMap, BiSusp.north, BiSusp.mk_eq_mk]
  refine Or.inr (Or.inl ⟨?_, rfl⟩)
  show coneApexHt _ = 0
  rw [(HypPlaneCone.rad_eq_zero).2 rfl, coneApexHt_zero]

end ModelMap

/-! ## 6. The model map is an HS-isomorphism -/

section Iso

/-- **The ray `cosh r · p + sinh r · u` is the ray `cos t · p + sin t · u` when `tan t = tanh r`**:
the bridge `snToHS` of the point `(r, a)` of `ℍ²` is the point of height `arctan (tanh r)` on the
segment of direction `a` from the pole. -/
theorem snToHS_hypPlaneEmb_eq_arcPt (r a : ℝ) (hr : 0 ≤ r) :
    snToHS (hypPlaneEmb (HypPlaneCone.mk ⟨r, ((a : ℝ) : AddCircle (2 * π)), hr⟩)) =
      arcPt (HS.pole 2) (coneApexDir a) (coneApexHt r) := by
  set e : EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr (Circle.exp a : ℂ)
  have hv : ((cosh r, sinh r • e) : 𝕄) ≠ 0 := fun h => (cosh_pos r).ne' (congrArg Prod.fst h)
  have hs : 0 < √(1 + Real.tanh r ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hch : 0 < cosh r := cosh_pos r
  have hc : 0 < 1 / (√(1 + Real.tanh r ^ 2) * cosh r) := by positivity
  have harc : arcVec (HS.pole 2) (coneApexDir a) (coneApexHt r) =
      (1 / (√(1 + Real.tanh r ^ 2) * cosh r)) • ((cosh r, sinh r • e) : 𝕄) := by
    rw [arcVec, coneApexHt, cos_arctan, sin_arctan]
    refine Prod.ext ?_ ?_
    · show 1 / √(1 + Real.tanh r ^ 2) * 1 + Real.tanh r / √(1 + Real.tanh r ^ 2) * 0 =
        1 / (√(1 + Real.tanh r ^ 2) * cosh r) * cosh r
      rw [mul_zero, add_zero, mul_one]
      field_simp
    · show (1 / √(1 + Real.tanh r ^ 2)) • (0 : EuclideanSpace ℝ (Fin 2)) +
        (Real.tanh r / √(1 + Real.tanh r ^ 2)) • e =
        (1 / (√(1 + Real.tanh r ^ 2) * cosh r)) • (sinh r • e)
      rw [smul_zero, zero_add, smul_smul, Real.tanh_eq_sinh_div_cosh]
      congr 1
      field_simp
  have hL : hypSnVec (hypPlaneEmb (HypPlaneCone.mk ⟨r, ((a : ℝ) : AddCircle (2 * π)), hr⟩)) =
      ((cosh r, sinh r • e) : 𝕄) := by
    show ((cosh r, sinh r • Complex.orthonormalBasisOneI.repr
      (AddCircle.toCircle ((a : ℝ) : AddCircle (2 * π)) : ℂ)) : 𝕄) = _
    rw [AddCircle.toCircle_apply_mk, div_self (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
  rw [snToHS, hL, arcPt, harc, rayNormalize_smul_of_pos _ hv hc]

variable (θ : ℝ) [Fact (0 < θ)]

/-- The lift over the chart about `φ₀`: `σ ↦ (0, cos a, sin a)`, `a = φ₀ + angRep (σ − φ₀)`. -/
def coneApexW (φ₀ : ℝ) (σ : AddCircle θ) : 𝕄 := coneApexDir (φ₀ + angRep θ (σ - φ₀))

variable {θ}

theorem isConeLift_coneApexW (φ₀ : ℝ) :
    IsConeLift (coneApexChart θ φ₀) (coneApexW θ φ₀) := by
  refine ⟨fun σ hσ => ?_, fun σ _ => tpMk_coneApexDir_ne _, fun σ _ => ?_⟩
  · exact (continuous_coneApexDir.continuousAt.comp
      (continuousAt_chartAngle continuousAt_id (chartAngle_lt hσ))).continuousWithinAt
  · rw [coneApexChart_apply]; rfl

theorem isLiftOf_coneApexW (φ₀ : ℝ) :
    (coneApexDevData θ).IsLiftOf (coneApexChart θ φ₀) (coneApexW θ φ₀) := by
  have hθ : 0 < θ := Fact.out
  intro σ hσ
  have hEs : coneApexE (angRep θ σ / θ) = σ := by
    rw [coneApexE, mul_div_cancel₀ _ hθ.ne', coe_angRep]
  refine ⟨angRep θ σ / θ, hEs, ?_⟩
  set s := angRep θ σ / θ
  have hs : ‖coneApexE s - (φ₀ : AddCircle θ)‖ < θ / 2 := by rw [hEs]; exact chartAngle_lt hσ
  refine ⟨coneApexRot ((φ₀ + angRep θ (coneApexE s - (φ₀ : AddCircle θ))) - θ * s), ?_⟩
  filter_upwards [eventually_chartAngle_coneApexE hs] with s' hs'
  show coneApexDir (φ₀ + angRep θ (coneApexE s' - (φ₀ : AddCircle θ))) =
    (((coneApexRot ((φ₀ + angRep θ (coneApexE s - (φ₀ : AddCircle θ))) - θ * s) :
      GammaP (HS.pole 2)) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (coneApexDir (θ * s'))
  rw [coneApexRot_apply]
  congr 1
  show φ₀ + angRep θ (coneApexE s' - (φ₀ : AddCircle θ)) =
    θ * s' + (φ₀ + angRep θ (coneApexE s - (φ₀ : AddCircle θ)) - θ * s)
  linarith

/-- **The model map is an HS-isomorphism** of the ball `{rad < 1}` of `HypPlaneCone θ` (with the
HS-structure of the model cone through the bridge) onto a neighbourhood of `p̄` in
`𝔢(ℝ/θℤ)`: read in a sector chart and in the cone chart over the chart of `ℝ/θℤ` about the same
angle, it is the identity (`tan t = tanh r`). -/
theorem isIso_coneApexSuspPH :
    (hypConeStructure θ).toHS.IsIso (coneApexDevData θ).suspStructure (coneApexSuspPH θ) := by
  refine SingularHSStructure.isIso_of_exists_chart (fun x hx => ?_) (fun x hx hxs => ?_)
  · show BiSusp.ht (coneApexMap x) = 0 ∨ BiSusp.ht (coneApexMap x) = π ↔ x = HypPlaneCone.apex
    rw [ht_coneApexMap]
    constructor
    · rintro (h | h)
      · rw [← coneApexHt_zero] at h
        exact HypPlaneCone.rad_eq_zero.1 (coneApexHt_strictMono.injective h)
      · linarith [coneApexHt_lt (HypPlaneCone.rad x), pi_pos]
    · rintro rfl
      left
      rw [(HypPlaneCone.rad_eq_zero).2 rfl, coneApexHt_zero]
  · have hr : 0 < HypPlaneCone.rad x := lt_of_le_of_ne (HypPlaneCone.rad_nonneg x)
      (fun h => hxs (HypPlaneCone.rad_eq_zero.1 h.symm))
    set φ₀ := angRep θ (HypPlaneCone.dirOf x)
    set e : OpenPartialHomeomorph (HypPlaneCone θ) (HS 2) :=
      (HypPlaneCone.hypSectorChart θ φ₀ (coneApexδ θ) (coneApexδ_le θ)
        (coneApexδ_le_pi θ)).trans snToHSOPH with he_def
    have he : e ∈ (hypConeStructure θ).toHS.atlas :=
      (SingularChartStructure.mem_toHS_atlas _).2
        ⟨_, ⟨φ₀, coneApexδ θ, coneApexδ_le θ, coneApexδ_le_pi θ, rfl⟩, rfl⟩
    set e' : OpenPartialHomeomorph (BiSusp (AddCircle θ)) (HS 2) :=
      suspChart (coneApexChart θ φ₀) (coneApexW θ φ₀) (isConeLift_coneApexW φ₀) with he'_def
    have he' : e' ∈ (coneApexDevData θ).suspStructure.atlas :=
      ⟨coneApexChart θ φ₀, coneApexW θ φ₀, isConeLift_coneApexW φ₀, isLiftOf_coneApexW φ₀, rfl⟩
    refine ⟨e, he, ?_, e', he', ?_, 1, Filter.Eventually.of_forall fun y => ?_⟩
    · rw [trans_snToHSOPH_source, HypPlaneCone.hypSectorChart_source]
      exact HypPlaneCone.mem_sector_self hr (coneApexδ_pos θ)
    · rw [suspChart_source]
      exact ⟨(HypPlaneCone.dirOf x, ⟨coneApexHt (HypPlaneCone.rad x),
        coneApexHt_mem (HypPlaneCone.rad_nonneg x)⟩),
        ⟨mem_coneApexChart_source_self (HypPlaneCone.dirOf x), coneApexHt_pos hr,
        by linarith [coneApexHt_lt (HypPlaneCone.rad x), pi_pos]⟩, rfl⟩
    · rw [one_smul, suspChart_apply, coneApexSuspPH_apply, coneApexMap, suspMap_mk,
        trans_snToHSOPH_apply, HypPlaneCone.hypSectorChart_apply, snToHS_hypPlaneEmb_eq_arcPt]
      rfl

end Iso

/-! ## 7. The cone angle of the link -/

section ConeAngle

theorem isOrientedTangent_coneApexTpEquiv : IsOrientedTangent (HS.pole 2) coneApexTpEquiv := by
  intro w₁ w₂ h₁ h₂
  have e₁ : w₁.2 = Complex.orthonormalBasisOneI.repr 1 := by
    have := congrArg coneApexTpEquiv h₁
    rw [LinearEquiv.apply_symm_apply] at this
    have h := congrArg Complex.orthonormalBasisOneI.repr this
    rwa [show coneApexTpEquiv (Submodule.Quotient.mk w₁) =
      Complex.orthonormalBasisOneI.repr.symm w₁.2 from rfl,
      LinearIsometryEquiv.apply_symm_apply] at h
  have e₂ : w₂.2 = Complex.orthonormalBasisOneI.repr Complex.I := by
    have := congrArg coneApexTpEquiv h₂
    rw [LinearEquiv.apply_symm_apply] at this
    have h := congrArg Complex.orthonormalBasisOneI.repr this
    rwa [show coneApexTpEquiv (Submodule.Quotient.mk w₂) =
      Complex.orthonormalBasisOneI.repr.symm w₂.2 from rfl,
      LinearIsometryEquiv.apply_symm_apply] at h
  simp only [vol3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, e₁, e₂,
    Complex.orthonormalBasisOneI_repr_apply]
  simp [HS.pole]

variable {θ : ℝ} [Fact (0 < θ)]

theorem isLiftedDev_coneApexCircle :
    (coneApexCircle θ).IsLiftedDev coneApexTpEquiv coneApexE (fun s => θ * s / π)
      (GTilde.rot (2 * θ)) := by
  have hθ : 0 < θ := Fact.out
  have hd : (linkCover (HS.pole 2) coneApexTpEquiv ∘ fun s => θ * s / π) =
      (coneApexDevData θ).d := by
    funext s
    show (linkHomeomorph (HS.pole 2) coneApexTpEquiv).symm (Circle.exp (π * (θ * s / π))) =
      coneApexLinkDev (θ * s)
    rw [Homeomorph.symm_apply_eq, linkHomeomorph_coneApexLinkDev,
      mul_div_cancel₀ _ pi_pos.ne']
  refine ⟨isPeriodicCover_coneApexE, (continuous_const.mul continuous_id).div_const _,
    fun a b hab => ?_, ?_, fun s => ?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hθ) pi_pos
  · intro s
    obtain ⟨A, hA⟩ := (coneApexDevData θ).dev s
    exact ⟨A, hA.mono fun s' h => (congrFun hd s').trans h⟩
  · rw [GTilde.rot_apply]
    field_simp

/-- **The link `ℝ/θℤ` has cone angle `θ`** (half the angle `2θ` of its lifted holonomy, the
rotation lift `R̃(2θ)`, DEC-217). -/
theorem coneAngle_coneApexCircle : (coneApexCircle θ).coneAngle = θ := by
  rw [GammaLinkCircle.coneAngle_eq (C := coneApexCircle θ) isOrientedTangent_coneApexTpEquiv
    isLiftedDev_coneApexCircle, GTilde.angle_rot]
  ring

/-- The link is elliptic: its point, the pole, is future time-like. -/
theorem coneApexCircle_pt_mem : (coneApexCircle θ).pt ∈ HS.piece 2 .hypPlus :=
  HS.pole_mem_hypPlus

end ConeAngle

/-! ## 8. Every hyperbolic cone structure is a singular HS-surface -/

section Singular

/-- A Hausdorff space every point of which lies in the source of an open partial homeomorphism
into a topological surface is a topological surface. -/
theorem isTopologicalSurface_of_forall_chart {M : Type*} [TopologicalSpace M] [T2Space M]
    (h : ∀ x : M, ∃ (N : Type) (_ : TopologicalSpace N) (e : OpenPartialHomeomorph M N),
      IsTopologicalSurface N ∧ x ∈ e.source) : IsTopologicalSurface M := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨N, _, e, hN, hx⟩ := h x
  obtain ⟨e₂, h₂⟩ := hN.exists_chart (e x)
  exact ⟨e.trans e₂, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, h₂⟩⟩

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- **A cone point of angle `α` is the apex of `𝔢(ℝ/αℤ)`**: a cone chart `φ` at `p` followed by
the model map is an HS-isomorphism of a neighbourhood of `p` onto a neighbourhood of `p̄` in the
suspension of the elliptic circle of cone angle `α`, `p ↦ p̄`. -/
theorem isIso_toHS_coneApexSusp {p : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} (hp : p ∈ φ.source)
    (hφ : φ p = HypPlaneCone.apex) (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) :
    p ∈ (φ.trans (coneApexSuspPH α)).source ∧
      (φ.trans (coneApexSuspPH α)) p = BiSusp.north (AddCircle α) ∧
      A.toHS.IsIso (coneApexDevData α).suspStructure (φ.trans (coneApexSuspPH α)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hp, ?_⟩
    rw [mem_preimage, hφ]
    exact apex_mem_coneApexSuspPH_source
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hφ, coneApexSuspPH_apex]
  · exact SingularHSStructure.IsIso.trans
      ((SingularChartStructure.isIso_toHS_iff _ _ φ).2 hiso) isIso_coneApexSuspPH

/-- **Every cone point is the apex of an elliptic suspension of its own cone angle**: for a cone
point `p` of `A`, of cone angle `α` (a cone chart onto `HypPlaneCone α`), a neighbourhood of `p`
is HS-isomorphic to a neighbourhood of the apex `p̄` of `𝔢(L)`, `L = ℝ/αℤ` the elliptic
`(Γ_p, ℓ(p))`-circle at the pole of cone angle `α`, `p ↦ p̄`. -/
theorem exists_isIso_toHS_coneApexSusp {p : S} (hp : p ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (ψ : OpenPartialHomeomorph S (HypPlaneCone α))
      (φ : OpenPartialHomeomorph S (BiSusp (AddCircle α))),
      (p ∈ ψ.source ∧ ψ p = HypPlaneCone.apex ∧
        A.toSingularChartStructure.IsIso (hypConeStructure α) ψ) ∧
      p ∈ φ.source ∧ φ p = BiSusp.north (AddCircle α) ∧
      A.toHS.IsIso (coneApexDevData α).suspStructure φ ∧
      (coneApexCircle α).coneAngle = α ∧ (coneApexCircle α).pt ∈ HS.piece 2 .hypPlus := by
  obtain ⟨α, hα, ψ, h1, h2, h3⟩ := A.cone p hp
  obtain ⟨k1, k2, k3⟩ := A.isIso_toHS_coneApexSusp h1 h2 h3
  exact ⟨α, hα, ψ, _, ⟨h1, h2, h3⟩, k1, k2, k3, coneAngle_coneApexCircle, coneApexCircle_pt_mem⟩

/-- **Every hyperbolic cone structure on a Hausdorff space is a singular HS-surface**
(`bbsdef:singular_hs_surface_oriented_surface`, as `GX.IsSingularHSSurface`): the space is a
topological surface (charts into `HS²` off the cone points, into `𝔢(L)` at them), the cone points
are discrete, and each is the apex of `𝔢(ℝ/αℤ)`, `α` its cone angle. -/
theorem isSingularHSSurface_toHS [T2Space S] : IsSingularHSSurface S A.toHS := by
  refine ⟨isTopologicalSurface_of_forall_chart fun x => ?_, A.discreteTopology_sing,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ A.sing
    · obtain ⟨α, _, -, φ, -, h1, -, -, -, -⟩ := A.exists_isIso_toHS_coneApexSusp hx
      exact ⟨BiSusp (AddCircle α), inferInstance, φ,
        (coneApexCircle α).isTopologicalSurface_susp, h1⟩
    · obtain ⟨e, -, hxe⟩ := A.toHS.exists_chart hx
      exact ⟨HS 2, inferInstance, e, isTopologicalSurface_hs2, hxe⟩
  · obtain ⟨α, _, -, φ, -, h1, -, h3, -, -⟩ := A.exists_isIso_toHS_coneApexSusp hx
    exact ⟨AddCircle α, inferInstance, coneApexCircle α, coneApexDevData α, φ, h1, h3⟩

end UnorientedHypConeStructure

end Singular

/-! ## 9. The double of a hyperbolic triangle is a Big Bang sphere; the instances -/

section Double

namespace HypTriangle

variable (t : HypTriangle)

/-- **The double of a hyperbolic triangle is a singular hyperbolic sphere, a Big Bang**
(`colI_v1.tex` l.2187–2189 and l.2232–2233): `t.HypDouble` is a compact singular HS-surface
homeomorphic to `𝕊²`, singular exactly at the three vertices, each vertex `v_i` the apex of the
suspension of the elliptic circle of cone angle `2α_i` at the future time-like pole; there is no
de Sitter point and every regular point is future time-like in every chart. -/
theorem isSingularHSSurface_double :
    IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      CompactSpace t.HypDouble ∧ t.coneStructure.toHS.sing = range t.vertex ∧
      (∀ i, ∃ φ : OpenPartialHomeomorph t.HypDouble (BiSusp (AddCircle (2 * t.α i))),
        t.vertex i ∈ φ.source ∧ φ (t.vertex i) = BiSusp.north (AddCircle (2 * t.α i)) ∧
        t.coneStructure.toHS.IsIso (coneApexDevData (2 * t.α i)).suspStructure φ ∧
        (coneApexCircle (2 * t.α i)).coneAngle = 2 * t.α i ∧
        (coneApexCircle (2 * t.α i)).pt ∈ HS.piece 2 .hypPlus) ∧
      t.coneStructure.toHS.regDeSitter = ∅ ∧
      (∀ e ∈ t.coneStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := t.coneStructure_toHS
  refine ⟨t.coneStructure.toUnorientedHypConeStructure.isSingularHSSurface_toHS, h1,
    inferInstance, h2, fun i => ?_, h4, h5⟩
  obtain ⟨k1, k2, k3⟩ := t.isConePoint_vertex i
  obtain ⟨l1, l2, l3⟩ :=
    t.coneStructure.toUnorientedHypConeStructure.isIso_toHS_coneApexSusp k1 k2 k3
  exact ⟨_, l1, l2, l3, coneAngle_coneApexCircle, coneApexCircle_pt_mem⟩

end HypTriangle

/-- **The instance `α = (π/4, π/4, π/4)`**: a compact singular HS-surface homeomorphic to `𝕊²`,
singular at three distinct points, each the apex of the suspension of the elliptic circle of cone
angle `π/2`, no de Sitter point, every regular point future time-like: a Big Bang sphere. -/
theorem exists_bigBang_sphere_pi_div_four :
    ∃ t : HypTriangle, t.α = (fun _ => π / 4) ∧
      IsSingularHSSurface t.HypDouble t.coneStructure.toHS ∧ Nonempty (t.HypDouble ≃ₜ Sph2) ∧
      CompactSpace t.HypDouble ∧ Function.Injective t.vertex ∧
      t.coneStructure.toHS.sing = range t.vertex ∧
      (∀ i, ∃ φ : OpenPartialHomeomorph t.HypDouble (BiSusp (AddCircle (2 * t.α i))),
        t.vertex i ∈ φ.source ∧ φ (t.vertex i) = BiSusp.north (AddCircle (2 * t.α i)) ∧
        t.coneStructure.toHS.IsIso (coneApexDevData (2 * t.α i)).suspStructure φ ∧
        (coneApexCircle (2 * t.α i)).coneAngle = π / 2) ∧
      t.coneStructure.toHS.regDeSitter = ∅ ∧
      (∀ e ∈ t.coneStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypPlus) := by
  obtain ⟨t, ht⟩ := exists_hypTriangle_pi_div_four
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := t.isSingularHSSurface_double
  refine ⟨t, ht, h1, h2, h3, t.vertex_injective, h4, fun i => ?_, h6, h7⟩
  obtain ⟨φ, k1, k2, k3, k4, -⟩ := h5 i
  refine ⟨φ, k1, k2, k3, ?_⟩
  rw [k4, ht]
  ring

/-- **The model cone of angle `π`** is a singular HS-surface, its apex the apex of the suspension
of the elliptic circle of cone angle `π` (the model map itself), no de Sitter point. -/
theorem isSingularHSSurface_selfConeStructure_pi :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    IsSingularHSSurface (HypPlaneCone π) (HypPlaneCone.selfConeStructure π).toHS ∧
      (HypPlaneCone.selfConeStructure π).toHS.IsIso (coneApexDevData π).suspStructure
        (coneApexSuspPH π) ∧
      coneApexSuspPH π HypPlaneCone.apex = BiSusp.north (AddCircle π) ∧
      (coneApexCircle π).coneAngle = π ∧
      (HypPlaneCone.selfConeStructure π).toHS.regDeSitter = ∅ := by
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  exact ⟨(HypPlaneCone.selfConeStructure π).toUnorientedHypConeStructure.isSingularHSSurface_toHS,
    isIso_coneApexSuspPH, coneApexSuspPH_apex, coneAngle_coneApexCircle,
    (HypPlaneCone.selfConeStructure π).toUnorientedHypConeStructure.regDeSitter_toHS⟩

/-- **The Big Crunch side**: the lower plane (`hypPlaneLowerStructure`, charted onto the lower
sheet) is a singular HS-surface whose every chart value is past time-like, with no de Sitter
point. -/
theorem isSingularHSSurface_hypPlaneLowerStructure :
    IsSingularHSSurface (HypPlaneCone (2 * π)) hypPlaneLowerStructure.toHS ∧
      hypPlaneLowerStructure.toHS.regDeSitter = ∅ ∧
      ∀ e ∈ hypPlaneLowerStructure.toHS.atlas, ∀ x ∈ e.source, e x ∈ HS.piece 2 .hypMinus :=
  ⟨hypPlaneLowerStructure.isSingularHSSurface_toHS, hypPlaneLowerStructure_toHS⟩

end Double

/-! ## 10. Causal and positive: the hypotheses of `bbsthm:thierry` -/

section CausalPositive

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M]

/-- **No de Sitter point, no causal curve**: a future causal curve reads, in a chart, as a curve of
`dS²`; so a singular HS-structure with no regular de Sitter point has no CCC. -/
theorem noCCC_of_regDeSitter_eq_empty {A : SingularHSStructure M}
    (h : A.regDeSitter = ∅) : ¬ A.HasCCC := by
  rintro ⟨γ, ⟨-, hγ⟩, -, -⟩
  obtain ⟨e, he, ε, hε, h'⟩ := hγ 0
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨hs, hle⟩ := h' 0 h0
  have hd : e (γ 0) ∈ HS.piece 2 .deSitter := (hle 0 h0 le_rfl).1
  have : γ 0 ∈ A.regDeSitter := ⟨e, he, hs, hd⟩
  rw [h] at this
  exact this

end SingularHSStructure

theorem minkQ_pole : Causal.Flat.minkQ ((HS.pole 2 : HS 2) : 𝕄) = -1 := by
  simp [HS.pole, Causal.Flat.minkQ]

/-- **The link `ℝ/θℤ` is positive when `θ < 2π`**: at the time-like pole the only clause of
`GammaLinkCircle.IsPositive` that applies is « cone angle `< 2π` ». -/
theorem isPositive_coneApexCircle {θ : ℝ} [Fact (0 < θ)] (hθ : θ < 2 * π) :
    (coneApexCircle θ).IsPositive := by
  refine ⟨fun _ _ => by rw [coneAngle_coneApexCircle]; exact hθ, fun h => ?_, fun h => ?_⟩
  · exact absurd h (Set.disjoint_left.1 (HS.pairwise_disjoint_piece (by decide))
      (coneApexCircle_pt_mem (θ := θ)))
  · exact absurd h (by rw [show (coneApexCircle θ).pt = HS.pole 2 from rfl, minkQ_pole]; norm_num)

namespace UnorientedHypConeStructure

variable {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S)

/-- A cone point has the link `ℝ/αℤ` at `p̄`, `α` its cone angle. -/
theorem isApexLink_coneApexCircle {p : S} {α : ℝ} [Fact (0 < α)]
    {φ : OpenPartialHomeomorph S (HypPlaneCone α)} (hp : p ∈ φ.source)
    (hφ : φ p = HypPlaneCone.apex) (hiso : A.toSingularChartStructure.IsIso (hypConeStructure α) φ) :
    A.toHS.IsApexLink p (coneApexCircle α) := by
  obtain ⟨h1, h2, h3⟩ := A.isIso_toHS_coneApexSusp hp hφ hiso
  refine ⟨coneApexDevData α, _, h1, h3, ?_⟩
  rw [h2, BiSusp.north, BiSusp.ht_mk]

/-- **A hyperbolic cone structure is causal** (`bbsdef:Hcausal`, as `SingularHSStructure.IsCausal`):
no CCC (there is no de Sitter point), and no singularity of degree `≥ 4` (each cone point has a
time-like link at `p̄`, of degree `0`, and every link at `p̄` of degree `≥ 1` has the degree of
that one, `SingularHSStructure.IsApexLink.degree_eq`). -/
theorem isCausal_toHS : A.toHS.IsCausal := by
  refine ⟨fun x hx => ?_, SingularHSStructure.noCCC_of_regDeSitter_eq_empty
    A.regDeSitter_toHS⟩
  rintro ⟨L, _, C, hC, hdeg⟩
  obtain ⟨α, _, φ, h1, h2, h3⟩ := A.cone x hx
  have hmine := A.isApexLink_coneApexCircle h1 h2 h3
  rw [LinkType.isHighDegree_iff] at hdeg
  have e := SingularHSStructure.IsApexLink.degree_eq hmine hC (by linarith)
  have hlt := GammaLinkCircle.linkType_degree_lt_one_of_timelike (C := coneApexCircle α)
    (by rw [show (coneApexCircle α).pt = HS.pole 2 from rfl, minkQ_pole]; norm_num)
  linarith

/-- **A hyperbolic cone structure whose cone angles are `< 2π` is positive**
(`bbsdef:hs_surface_interaction_singular_line`, as `SingularHSStructure.IsPositive`): each cone
point has the positive link `ℝ/αℤ` at `p̄`. -/
theorem isPositive_toHS (h : ∀ p ∈ A.sing, ∀ (α : ℝ) (_ : Fact (0 < α))
    (φ : OpenPartialHomeomorph S (HypPlaneCone α)), p ∈ φ.source → φ p = HypPlaneCone.apex →
      A.toSingularChartStructure.IsIso (hypConeStructure α) φ → α < 2 * π) :
    A.toHS.IsPositive := by
  intro x hx
  obtain ⟨α, hα, φ, h1, h2, h3⟩ := A.cone x hx
  exact ⟨AddCircle α, inferInstance, coneApexCircle α, A.isApexLink_coneApexCircle h1 h2 h3,
    isPositive_coneApexCircle (h x hx α hα φ h1 h2 h3)⟩

end UnorientedHypConeStructure

/-- **The double of a hyperbolic triangle is causal and positive**: the hypotheses of
`bbsthm:thierry`, read as `SingularHSStructure.IsCausal` and `SingularHSStructure.IsPositive`
(each cone angle `2α_i < 2π`). -/
theorem HypTriangle.isCausal_isPositive_double (t : HypTriangle) :
    t.coneStructure.toHS.IsCausal ∧ t.coneStructure.toHS.IsPositive := by
  refine ⟨t.coneStructure.toUnorientedHypConeStructure.isCausal_toHS,
    t.coneStructure.toUnorientedHypConeStructure.isPositive_toHS ?_⟩
  rintro p ⟨i, rfl⟩ β _ φ h1 h2 h3
  rw [t.coneAngle_vertex i h1 h2 h3]
  linarith [t.α_lt_pi i]

end CausalPositive

end GX
