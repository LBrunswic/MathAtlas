import GX.BTZ.IsomE0
import GX.BTZ.PointTypes
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# `GX.BTZ.IsomFamily` — btz § 1.3.1: `btzprop:isom` and two corollaries for every `𝔼_α`, `α ≥ 0`

Target T-btz-isom-family (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms. The two readings of OQ-150 (d), (e): both sides are proved here.

* **`btzprop:isom`** — l.378–384: `btzprop_isom`, for all `α, β ∈ ℝ₊`, `α ≠ 2π`.
* **`btzcor:indeed_group_isometries`** — l.385–387, in a corrected form, `α ≠ 2π`:
  `btzcor_indeed_group_isometries`. As printed, for every `α ∈ ℝ₊`, it is false at `α = 2π`:
  `indeed_group_isometries_counterexamples`.
* **`btzcor:morphism_two_manifolds_local`** — l.391–394: `btzcor_morphism_two_manifolds_local` and
  `btzcor_morphism_two_manifolds_charts`, for all `𝔼_{≥0}`-manifolds.

> We define for $\alpha\geq 0$: $\isom(\E^{1,2}_\alpha) = \{(t,r,\theta)\mapsto
> (t+t_0,r,\theta+\theta_0): (t_0,\theta_0) \in \RR^2\}.$ (l.372–373)
>
> Let $\alpha,\beta\in \R_+$ with $\alpha\neq 2\pi$, and let $\U$ be an open connected subset of
> $\E^{1,2}_\alpha$ containing a singular point and let $\phi:\U\rightarrow \E^{1,2}_\beta$ be an
> almost everywhere $\mass{}$-morphism. If $\phi$ is a local homeomorphism then $\alpha=\beta$ and
> $\phi$ is the restriction of an element of $\isom(\E^{1,2}_\alpha)$. (l.378–384)
>
> For $\alpha\in \RR_+$, $\isom(\mass{\alpha})$ is indeed the group of isometries of
> $\mass{\alpha}$. (l.385–387)
>
> Let $\phi:M\rightarrow N$ an a.e. $\mass{}$-morphism with $M,N$ two $\mass{\geq0}$-manifolds. If
> $\phi$ is a local homeomorphism, then $\phi$ is a local diffeomorphisms. (l.391–394)

## « Isometry » (OQ-150 (d)), `α ≠ 2π`

* The automorphisms of the singular `𝕄`-manifold `𝔼_α`: `isom(𝔼_α)` (`singularAut_eq`).
* The isometries of the printed metric `ds_α²` (`IsMetricIsometry`: `C²` is enough):
  `isom(𝔼_α)` times `(t, r, θ) ↦ (t, r, ±θ)`, and `(−t, r, ±θ)` if `α > 0`
  (`isMetricIsometry_iff`). `𝔼₀` has no isometry that reverses the time (`no_time_reversal`). So the
  corollary is false for the metric alone, for every `α` (`reflection_counterexample`).
* Those of them that keep the orientation and the time orientation (l.270: `𝔼_α` is « oriented and
  time oriented »): `isom(𝔼_α)` (`isMetricIsometry_oriented_iff`).

**At `α = 2π` the corollary is false** (`twoPi_counterexample`): `𝔼_{2π}` is `𝕄` (l.405), and a
space-like translation, which is in `Isom₀(𝕄)`, so keeps the metric and the orientations, is not a
rotation-translation. It moves the axis `{r = 0}`, so it is not an `IsMetricIsometry`: for the maps
that keep the axis, singular or not, the corollary holds at `2π` too (by hand: an element of
`Isom₀(𝕄)` that keeps a time-like line is a screw along it). The corollary is printed for
`α ∈ ℝ₊`; the proposition it follows from excludes `2π`.

## « Local diffeomorphism » (OQ-150 (e)): both senses hold

* For the smooth structures: `M`, `N` are analytic manifolds by their charts into the models, read in
  the printed coordinates (`isManifold_eChartedSpace`, half of l.395), and `φ` is `C^ω` with its
  local inverses, the singular points included (`IsLocalDiffeomorph`).
* For the charts: near a singular point `φ` is `(t, r, θ) ↦ (t + t₀, r, θ + θ₀)` in any two charts.

## The proof

`GX.mass_to_mass`, `GX.isAnalyticModelFamily_eFam` and `GX.BTZIsom.btzprop_isom_e0` give the
proposition near a singular point, `IsAEMorphism.eq_of_eqOn` on `𝒰`; for `β = 2π`, `sing(𝔼_β) = ∅`.
The metric: `flat a p` is a flat chart near `p` in the printed coordinates (`flat_chart`), the
pullback of the Minkowski metric by it is `ds_α²` (`minkQ_fderiv_flat`); a `C²` map of `𝕄` whose
differentials are isometries is affine (`exists_affine_of_isometry`); its two signs are constant on
the connected `{r > 0}`. In `𝔼₀` a point goes to the axis by a past time-like line, and `r` does not
decrease to the future.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_α`, `α ∈ ℝ₊` (l.267–268) | ✓ `EMod α`: `GX.BTZE0` for `α = 0`, `GX.MassModel α` for `α > 0`, `2π` included; coordinates `eCoord`, metric `ds2` (`ds2_ofCyl`) |
| `𝒰 ⊆ 𝔼_α` open, connected, with a singular point | ✓ |
| `φ` an a.e. `𝕄`-morphism (l.359), a local homeomorphism | ✓ `IsAEMorphism`, `IsLocalHomeomorph` |
| `isom(𝔼_α)` (l.372) | ✓ `isomE`, `isomGroup` (`isomE_ofCyl`) |
| `α ∈ ℝ₊` in the first corollary | ⚠ added: `α ≠ 2π`, by the author (DEC-390), needed |
| « isometries » | ⚠ read: automorphisms of the singular `𝕄`-manifold, or isometries of `ds_α²` that keep the two orientations: the same maps |
| `𝔼_{≥0}`-manifold (l.271–273) | ✓ `IsEGeZeroManifold`, which is `GX.BTZType.IsEManifold M {α \| 0 ≤ α}`: every singular point has a type `α ≥ 0`; no atlas is asked, as printed |
| Hausdorff, second countable (l.261) | ⚠ weakened: not used |
| « local diffeomorphism » | ✓ both senses |

## SCOPE (disclosed)

* (a) « Embeds » (l.271) is « embeds as an open subset » (`GX.BTZType.HasType`, DEC-350).
* (b) The smooth structure is that of the coordinates printed at l.267–268, « cylindrical coordinates
  of `ℝ³` ». The flat structure of `Reg M` alone does not determine one at the singular lines:
  lean-causal, `Causal.SingularSmooth.exists_two_smooth_structures`. The chart form does not
  depend on it.
* (c) An isometry of `ds_α²` is a homeomorphism, asked to keep the axis `{r = 0}`, which is
  `sing(𝔼_α)` for `α ≠ 2π`. L.368–370 also call « isometries » the maps `h_ℓ` of `𝔼₀`, not injective
  for `ℓ ≠ 1`: they are not in the group of l.386.
* (d) In the charts the singular locus is `{r = 0}` (`IsEChart.mem_sing_iff`); that it is a
  submanifold (l.395) is in `GX/BTZ/SingSubmanifold.lean`, and `btzprop:isom_strong` in
  `GX/BTZ/IsomStrong.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

namespace IsomFamily

open Set Filter Topology Function TopologicalSpace Complex
open scoped Real ContDiff NNReal Manifold
open E0 BTZIsom

attribute [local instance] btzE0Structure

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

/-! ## 1. The models `𝔼_α`, `α ≥ 0`, all of them -/

section Models

/-- The indices of the models: `none` for `α = 0`, `some α` for `α > 0`, `2π` included. -/
abbrev AIdx : Type := Option {θ : ℝ // 0 < θ}

/-- The index of `α = 2π`. -/
noncomputable def twoPi : AIdx := some ⟨2 * π, Real.two_pi_pos⟩

/-- **The models `𝔼_α`**: `GX.BTZE0` for `α = 0`, the massive cone `GX.MassModel α` for `α > 0`. -/
def EAll : AIdx → Type
  | none => BTZE0
  | some θ => MassModel θ.1

instance eAllTop : ∀ a : AIdx, TopologicalSpace (EAll a)
  | none => inferInstanceAs (TopologicalSpace BTZE0)
  | some θ => inferInstanceAs (TopologicalSpace (MassModel θ.1))

instance eAllT2 : ∀ a : AIdx, T2Space (EAll a)
  | none => inferInstanceAs (T2Space BTZE0)
  | some θ => (mass_instances θ.2.ne').1

instance eAllLPC : ∀ a : AIdx, LocPathConnectedSpace (EAll a)
  | none => inferInstanceAs (LocPathConnectedSpace BTZE0)
  | some θ => (mass_instances θ.2.ne').2.1

instance eAllLC (a : AIdx) : LocallyConnectedSpace (EAll a) := inferInstance

instance eAllFC : ∀ a : AIdx, FirstCountableTopology (EAll a)
  | none => inferInstanceAs (FirstCountableTopology BTZE0)
  | some θ => (mass_instances θ.2.ne').2.2.1

instance eAllConn : ∀ a : AIdx, ConnectedSpace (EAll a)
  | none => inferInstanceAs (ConnectedSpace BTZE0)
  | some θ => (mass_instances θ.2.ne').2.2.2

/-- The singular `𝕄`-structure of `𝔼_α`. -/
noncomputable instance eAllStr : ∀ a : AIdx, SingularGXStructure 𝐆 𝐗 (EAll a)
  | none => btzE0Structure
  | some θ => Classical.choose (exists_isMassStructure θ.2.ne')

theorem isMassStructure_eAll (θ : {θ : ℝ // 0 < θ}) :
    @IsMassStructure θ.1 (eAllStr (some θ)) :=
  Classical.choose_spec (exists_isMassStructure θ.2.ne')

/-- For `α ≠ 2π` the structure is the one of the family `GX.eFam`. -/
theorem eAllStr_some (θ : MassIdx) : eAllStr (some ⟨θ.1, θ.2.1⟩) = massStructure θ := rfl

/-- **The printed coordinates of `𝔼_α`** (`BTZ_1.tex:267–268`): `(t, r e^{iθ})`, resp.
`(τ, r e^{iθ})`, for `(t, r, θ)` « cylindrical coordinates of `ℝ³` », `θ` of period `2π`. -/
noncomputable def eCoord : ∀ a : AIdx, EAll a ≃ₜ ℝ × ℂ
  | none => toPaper
  | some θ => (cylHomeomorph θ.2.ne' ℝ).trans (Homeomorph.prodComm ℂ ℝ)

/-- The projection of the cylinder onto `𝔼_α`, `α > 0`. -/
noncomputable def eMk (θ : {θ : ℝ // 0 < θ}) : DInfty × ℝ → EAll (some θ) := massMk θ.1

theorem eCoord_eMk (θ : {θ : ℝ // 0 < θ}) (y : DInfty × ℝ) :
    eCoord (some θ) (eMk θ y) = (y.2, DInfty.cplx θ.1 y.1) := rfl

/-- For `α > 0`, `{r > 0}` in the printed coordinates is the image of `{r > 0}` of the cylinder. -/
theorem eCoord_ne_zero_iff_mem_cylPos (θ : {θ : ℝ // 0 < θ}) (x : EAll (some θ)) :
    (eCoord (some θ) x).2 ≠ 0 ↔ x ∈ eMk θ '' cylPos ℝ := by
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective (s₁ := MulAction.orbitRel (GammaA θ.1)
    (DInfty × ℝ)) x
  show DInfty.cplx θ.1 y.1 ≠ 0 ↔ orbitMk (GammaA θ.1) y ∈ orbitMk (GammaA θ.1) '' cylPos ℝ
  rw [← mem_preimage, preimage_image_cylPos, ne_eq, ← norm_eq_zero, DInfty.norm_cplx]
  show ¬ y.1.r = 0 ↔ 0 < y.1.r
  exact ⟨fun h => lt_of_le_of_ne y.1.r_nonneg (Ne.symm h), fun h => h.ne'⟩

theorem mem_reg_iff {a : AIdx} (ha : a ≠ twoPi) (x : EAll a) :
    x ∈ Reg 𝐆 𝐗 (EAll a) ↔ (eCoord a x).2 ≠ 0 := by
  rcases a with _ | θ
  · exact mem_reg_iff_toPaper x
  · have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    rw [eCoord_ne_zero_iff_mem_cylPos]
    exact (Set.ext_iff.1 (mass_reg ⟨θ.1, θ.2, hθ⟩) x)

theorem reg_twoPi : Reg 𝐆 𝐗 (EAll twoPi) = univ := by
  have h := mass_two_pi_sing_eq_empty (s := eAllStr twoPi) (isMassStructure_eAll ⟨2 * π, _⟩)
  have h' : (Reg 𝐆 𝐗 (EAll twoPi))ᶜ = ∅ := h
  exact compl_empty_iff.1 h'

theorem mem_reg_of_ne_zero {a : AIdx} {x : EAll a} (hx : (eCoord a x).2 ≠ 0) :
    x ∈ Reg 𝐆 𝐗 (EAll a) := by
  by_cases ha : a = twoPi
  · subst ha; rw [reg_twoPi]; trivial
  · exact (mem_reg_iff ha x).2 hx

end Models

/-! ## 2. The printed metrics, and the flat charts in the printed coordinates -/

section Metric

/-- **The printed metric in `(t, r, θ)`** (`BTZ_1.tex:267–268`) at a point of radius `r`, on the
vector `(dt, dr, dθ)`: `−dt² + dr² + (α/2π · r)² dθ²` for `α > 0`, `−2dτdr + dr² + r²dθ²` for
`α = 0`. -/
noncomputable def ds2Cyl : AIdx → ℝ → ℝ × ℝ × ℝ → ℝ
  | none, r, h => -2 * h.1 * h.2.1 + h.2.1 ^ 2 + r ^ 2 * h.2.2 ^ 2
  | some α, r, h => -h.1 ^ 2 + h.2.1 ^ 2 + (α.1 / (2 * π) * r) ^ 2 * h.2.2 ^ 2

/-- `(dt, dr, dθ)` of a vector `v` at the point `p = (t, r e^{iθ})`, `r > 0`: with
`v = (dt, dz)`, `dr + i r dθ = r dz/z`. -/
noncomputable def cylDiff (p v : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  (v.1, ‖p.2‖ * (v.2 / p.2).re, (v.2 / p.2).im)

/-- **The printed metric `ds_α²` on `{r > 0} ⊆ ℝ × ℂ`.** -/
noncomputable def ds2 (a : AIdx) (p v : ℝ × ℂ) : ℝ := ds2Cyl a ‖p.2‖ (cylDiff p v)

/-- Cylindrical coordinates `(t, r, θ) ↦ (t, r e^{iθ})`. -/
noncomputable def ofCyl (q : ℝ × ℝ × ℝ) : ℝ × ℂ := (q.1, (q.2.1 : ℂ) * cexp (q.2.2 * I))

/-- `cylDiff` is `(dt, dr, dθ)`: it inverts the differential of the cylindrical coordinates. So
`ds2` in the coordinates `(t, r, θ)` is `ds2Cyl`, the formula printed. -/
theorem cylDiff_fderiv_ofCyl {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.1) (h : ℝ × ℝ × ℝ) :
    cylDiff (ofCyl q) (fderiv ℝ ofCyl q h) = h := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ)) (ofRealCLM.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    ContinuousLinearMap.hasFDerivAt (ofRealCLM.comp
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.2.2 : ℂ)) (ofRealCLM.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
    ContinuousLinearMap.hasFDerivAt (ofRealCLM.comp
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have h3 := hasFDerivAt_fst.prodMk (h1.mul (h2.mul_const I).cexp) (𝕜 := ℝ) (x := q)
  have h4 : fderiv ℝ ofCyl q h =
      (h.1, ((h.2.1 : ℂ) + q.2.1 * h.2.2 * I) * cexp (q.2.2 * I)) := by
    rw [show fderiv ℝ ofCyl q = _ from h3.fderiv]
    refine Prod.ext rfl ?_
    simp
    ring
  have hq' : (q.2.1 : ℂ) ≠ 0 := ofReal_ne_zero.2 hq.ne'
  have hn : ‖(ofCyl q).2‖ = q.2.1 := by
    simp only [ofCyl, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hq.le]
  have h5 : (fderiv ℝ ofCyl q h).2 / (ofCyl q).2 = ((h.2.1 / q.2.1 : ℝ) : ℂ) + (h.2.2 : ℝ) * I := by
    rw [h4]
    show _ / ((q.2.1 : ℂ) * cexp (q.2.2 * I)) = _
    rw [mul_div_mul_right _ _ (Complex.exp_ne_zero _)]
    push_cast
    field_simp
  rw [cylDiff, hn, h5, h4]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp
    field_simp
  · simp

theorem ds2_ofCyl (a : AIdx) {q : ℝ × ℝ × ℝ} (hq : 0 < q.2.1) (h : ℝ × ℝ × ℝ) :
    ds2 a (ofCyl q) (fderiv ℝ ofCyl q h) = ds2Cyl a q.2.1 h := by
  rw [ds2, cylDiff_fderiv_ofCyl hq]
  congr 1
  simp only [ofCyl, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg hq.le]

/-- The developing maps in `(t, r, θ)`: the paper's `𝒟₀` (`GX.btzPaperDev`), and
`(t, r, θ) ↦ (t, r e^{iαθ/2π})`. -/
noncomputable def dev : AIdx → ℝ × ℝ × ℝ → 𝐗
  | none => btzPaperDev
  | some α => fun q => (q.1, massRepr ((q.2.1 : ℂ) * cexp ((α.1 / (2 * π) * q.2.2 : ℝ) * I)))

/-- The cylindrical coordinates `(t, r, θ)` near `p`, the angle being `0` at `p`. -/
noncomputable def cylAt (p w : ℝ × ℂ) : ℝ × ℝ × ℝ := (w.1, ‖w.2‖, arg (w.2 / p.2))

/-- **The flat chart of `𝔼_α` near `p`, `r(p) > 0`**, in the printed coordinates. -/
noncomputable def flat (a : AIdx) (p w : ℝ × ℂ) : 𝐗 := dev a (cylAt p w)

theorem flat_chart {a : AIdx} {x : EAll a} (hx : (eCoord a x).2 ≠ 0)
    {c : OpenPartialHomeomorph (EAll a) 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 (EAll a)) (hxc : x ∈ c.source) :
    ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, flat a (eCoord a x) (eCoord a y) = g • c y := by
  rcases a with _ | θ
  · set y₀ := toPaper x with hy₀
    have hy : y₀.2 ≠ 0 := hx
    have hs : x ∈ (sectorChartBTZ y₀ hy).source :=
      (mem_sectorChartBTZ_source hy).2 (mem_sector_self hy)
    obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 BTZE0).1.1.eventually_smul_eq hc
      (sectorChartBTZ_mem_aeAtlas hy) hxc hs
    refine ⟨(gShift 0 (arg y₀.2))⁻¹ * g, ?_⟩
    filter_upwards [hg] with z hz
    rw [mul_smul, eq_inv_smul_iff]
    show gShift 0 (arg y₀.2) • btzPaperDev (cylAt y₀ (toPaper z)) = _
    rw [← btzPaperDev_shift_angle]
    refine Eq.trans ?_ hz
    rw [sectorChartBTZ_apply, chartMap_eq, add_zero]
    simp only [cylAt, rad, angle, add_comm]
  · obtain ⟨y, hy, rfl⟩ := (eCoord_ne_zero_iff_mem_cylPos θ x).1 hx
    letI : SingularGXStructure 𝐆 𝐗 (Orbits (GammaA θ.1) (DInfty × ℝ)) := eAllStr (some θ)
    obtain ⟨g, hg⟩ := cyl_eventually_chart (α := θ.1) isLocalHomeomorphOn_massDevM
      (isMassStructure_eAll θ) hy hc hxc
    refine ⟨massRot (-y.1.θ) * g, ?_⟩
    have hθ := θ.2
    have hπ := Real.pi_pos
    have hθc : ContinuousAt (fun y' : DInfty × ℝ => y'.1.θ) y :=
      ContinuousAt.comp (g := fun p : DInfty => p.θ) (f := Prod.fst)
        (DInfty.continuousOn_θ'.continuousAt
          ((isOpen_lt continuous_const DInfty.continuous_r').mem_nhds hy)) continuousAt_fst
    have hclose : ∀ᶠ y' in 𝓝 y, |y'.1.θ - y.1.θ| < θ.1 / 2 :=
      hθc.eventually (Metric.ball_mem_nhds _ (half_pos hθ))
    have hcyl : ∀ᶠ y' in 𝓝 y, flat (some θ) (eCoord (some θ) (eMk θ y))
        (eCoord (some θ) (eMk θ y')) = (massRot (-y.1.θ) * g) • c (eMk θ y') := by
      filter_upwards [hg, hclose, (isOpen_lt continuous_const
        (DInfty.continuous_r'.comp continuous_fst)).mem_nhds hy] with y' h1 h2 h3
      have h3' : 0 < y'.1.r := h3
      have hy' : 0 < y.1.r := hy
      rw [mul_smul]
      refine Eq.trans ?_ (congrArg (fun v => massRot (-y.1.θ) • v) h1)
      show _ = massRot (-y.1.θ) • massDevM y'
      rw [massRot_smul, eCoord_eMk, eCoord_eMk]
      refine Prod.ext rfl ?_
      show massRepr _ = massRepr _
      congr 1
      simp only [massDevM, cylAt, LinearIsometryEquiv.symm_apply_apply, DInfty.norm_cplx]
      have h4 : DInfty.cplx θ.1 y'.1 / DInfty.cplx θ.1 y.1 = ((y'.1.r / y.1.r : ℝ) : ℂ) *
          cexp ((2 * π / θ.1 * (y'.1.θ - y.1.θ) : ℝ) * I) := by
        show ((y'.1.r : ℂ) * cexp (((2 * π / θ.1 * y'.1.θ : ℝ) : ℂ) * I)) /
          ((y.1.r : ℂ) * cexp (((2 * π / θ.1 * y.1.θ : ℝ) : ℂ) * I)) = _
        rw [mul_div_mul_comm, ← Complex.exp_sub]
        push_cast
        ring_nf
      have h5 : |2 * π / θ.1 * (y'.1.θ - y.1.θ)| < π := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π / θ.1)]
        calc 2 * π / θ.1 * |y'.1.θ - y.1.θ| < 2 * π / θ.1 * (θ.1 / 2) := by gcongr
          _ = π := by field_simp
      rw [h4, arg_real_mul _ (div_pos h3' hy'),
        arg_exp_mul_I_of_mem (abs_lt.1 h5).1 (abs_lt.1 h5).2.le]
      show _ = _ * ((y'.1.r : ℂ) * cexp (((2 * π / (2 * π) * y'.1.θ : ℝ) : ℂ) * I))
      rw [Circle.coe_exp, mul_left_comm (cexp _), ← Complex.exp_add, ← add_mul, ← ofReal_add]
      congr 4
      field_simp
      ring
    exact (isOpenMap_quotient_mk'_mul.nhds_le y) (eventually_map.2 hcyl)

end Metric

section Smooth

theorem contDiffAt_cylAt {p w : ℝ × ℂ} (hw : w.2 ≠ 0) (hpw : w.2 / p.2 ∈ slitPlane) :
    ContDiffAt ℝ ω (cylAt p) w := by
  have h1 : ContDiffAt ℝ ω (fun w : ℝ × ℂ => ‖w.2‖) w :=
    (contDiffAt_norm ℝ hw).comp w contDiffAt_snd
  have h3 : ContDiffAt ℝ ω (fun w : ℝ × ℂ => log (w.2 / p.2)) w :=
    ContDiffAt.comp (g := log) w ((contDiffAt_log hpw).restrict_scalars ℝ)
      (contDiffAt_snd.div_const p.2)
  have h2 : ContDiffAt ℝ ω (fun w : ℝ × ℂ => arg (w.2 / p.2)) w := by
    have h4 : (fun w : ℝ × ℂ => arg (w.2 / p.2)) = fun w => imCLM (log (w.2 / p.2)) := by
      funext u; simp [log_im]
    rw [h4]
    exact imCLM.contDiff.contDiffAt.comp w h3
  exact contDiffAt_fst.prodMk (h1.prodMk h2)

theorem hasFDerivAt_cylAt {p w : ℝ × ℂ} (hw : w.2 ≠ 0) (hpw : w.2 / p.2 ∈ slitPlane) :
    ∃ L : ℝ × ℂ →L[ℝ] ℝ × ℝ × ℝ, HasFDerivAt (cylAt p) L w ∧ ∀ v, L v = cylDiff w v := by
  have hp : p.2 ≠ 0 := by
    intro h; rw [h, div_zero] at hpw; exact absurd hpw (by simp)
  -- `log (z / p₂)`
  have h3 : HasFDerivAt (fun w : ℝ × ℂ => log (w.2 / p.2))
      ((w.2⁻¹ : ℂ) • (ContinuousLinearMap.snd ℝ ℝ ℂ)) w := by
    have e1 : HasDerivAt (fun z : ℂ => log (z / p.2)) (w.2⁻¹) w.2 := by
      have := ((hasDerivAt_id w.2).div_const p.2).clog hpw
      convert this using 1
      simp only [id]
      field_simp
      exact (div_self hw).symm
    have := (e1.hasFDerivAt.restrictScalars ℝ).comp w (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
    refine this.congr_fderiv ?_
    ext v <;> simp [mul_comm]
  have h4 := imCLM.hasFDerivAt.comp w h3
  have h4' : HasFDerivAt (fun w : ℝ × ℂ => arg (w.2 / p.2))
      (imCLM.comp ((w.2⁻¹ : ℂ) • (ContinuousLinearMap.snd ℝ ℝ ℂ))) w := by
    refine h4.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [log_im]
  have h5 := (reCLM.hasFDerivAt.comp w h3).exp.const_mul ‖p.2‖
  have h5' : HasFDerivAt (fun w : ℝ × ℂ => ‖w.2‖)
      (‖p.2‖ • (Real.exp (log (w.2 / p.2)).re •
        (reCLM.comp ((w.2⁻¹ : ℂ) • (ContinuousLinearMap.snd ℝ ℝ ℂ))))) w := by
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.isOpen_preimage _ isOpen_ne).mem_nhds hw] with u hu
    have hu' : u.2 ≠ 0 := hu
    show ‖u.2‖ = ‖p.2‖ * Real.exp (log (u.2 / p.2)).re
    rw [log_re, Real.exp_log (norm_pos_iff.2 (div_ne_zero hu' hp)), norm_div,
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 hp)]
  refine ⟨_, hasFDerivAt_fst.prodMk (h5'.prodMk h4'), fun v => ?_⟩
  have h6 : ‖p.2‖ * Real.exp (log (w.2 / p.2)).re = ‖w.2‖ := by
    rw [log_re, Real.exp_log (norm_pos_iff.2 (div_ne_zero hw hp)), norm_div,
      mul_div_cancel₀ _ (norm_ne_zero_iff.2 hp)]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show ‖p.2‖ * (Real.exp (log (w.2 / p.2)).re * (w.2⁻¹ * v.2).re) = ‖w.2‖ * (v.2 / w.2).re
    rw [← mul_assoc, h6, div_eq_inv_mul]
  · show (w.2⁻¹ * v.2).im = (v.2 / w.2).im
    rw [div_eq_inv_mul]

theorem contDiff_dev (a : AIdx) : ContDiff ℝ ω (dev a) := by
  rcases a with _ | θ
  · have h : dev none = fun p : ℝ × ℝ × ℝ => (nullToMink.toLinearMap.toContinuousLinearMap :
        (ℝ × ℝ × ℝ) →L[ℝ] 𝐗) (btzPaperNull p) := by
      funext p; exact btzPaperDev_eq_nullToMink p
    rw [h]
    refine (ContinuousLinearMap.contDiff _).comp ?_
    unfold btzPaperNull
    fun_prop
  · show ContDiff ℝ ω fun q : ℝ × ℝ × ℝ => ((q.1, massRepr ((q.2.1 : ℂ) *
      cexp ((θ.1 / (2 * π) * q.2.2 : ℝ) * I))) : ℝ × EuclideanSpace ℝ (Fin 2))
    have h1 : ContDiff ℝ ω fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ω fun q : ℝ × ℝ × ℝ => ((θ.1 / (2 * π) * q.2.2 : ℝ) : ℂ) :=
      ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_snd.comp contDiff_snd))
    exact contDiff_fst.prodMk (massRepr.contDiff.comp
      (h1.mul ((contDiff_exp (𝕜 := ℝ)).comp (h2.mul contDiff_const))))

/-- **The developing maps pull the Minkowski metric back to the printed metric**, in `(t, r, θ)`. -/
theorem minkQ_fderiv_dev (a : AIdx) (q h : ℝ × ℝ × ℝ) :
    Causal.Flat.minkQ (fderiv ℝ (dev a) q h) = ds2Cyl a q.2.1 h := by
  rcases a with _ | θ
  · exact btzPaperDev_pullback q h
  · set κ := θ.1 / (2 * π) with hκ
    have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (q.2.1 : ℂ)) (ofRealCLM.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q :=
      ContinuousLinearMap.hasFDerivAt (ofRealCLM.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
    have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((κ * q.2.2 : ℝ) : ℂ)) (ofRealCLM.comp
        (κ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) q :=
      ContinuousLinearMap.hasFDerivAt (ofRealCLM.comp
        (κ • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
    have h3 := massRepr.toContinuousLinearEquiv.hasFDerivAt.comp q (h1.mul (h2.mul_const I).cexp)
    have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk h3
    have h5 : fderiv ℝ (dev (some θ)) q h = (h.1, massRepr
        (((h.2.1 : ℂ) + (κ * q.2.1 * h.2.2 : ℝ) * I) * cexp ((κ * q.2.2 : ℝ) * I))) := by
      rw [show fderiv ℝ (dev (some θ)) q = _ from h4.fderiv]
      refine Prod.ext rfl ?_
      show massRepr _ = _
      congr 1
      simp
      ring
    rw [h5, Causal.Flat.minkQ]
    simp only [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, ds2Cyl]
    ring

theorem contDiffAt_flat (a : AIdx) {p w : ℝ × ℂ} (hw : w.2 ≠ 0) (hpw : w.2 / p.2 ∈ slitPlane) :
    ContDiffAt ℝ ω (flat a p) w :=
  (contDiff_dev a).contDiffAt.comp w (contDiffAt_cylAt hw hpw)

/-- **The flat charts of `𝔼_α` pull the Minkowski metric back to `ds_α²`.** -/
theorem minkQ_fderiv_flat (a : AIdx) {p w : ℝ × ℂ} (hw : w.2 ≠ 0) (hpw : w.2 / p.2 ∈ slitPlane)
    (v : ℝ × ℂ) : Causal.Flat.minkQ (fderiv ℝ (flat a p) w v) = ds2 a w v := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_cylAt hw hpw
  have h1 := ((contDiff_dev a).differentiable (by simp) (cylAt p w)).hasFDerivAt.comp w hL
  rw [show fderiv ℝ (flat a p) w = _ from h1.fderiv, ContinuousLinearMap.comp_apply, hLv,
    minkQ_fderiv_dev]
  rfl

theorem ds2Cyl_nondeg (a : AIdx) {r : ℝ} (hr : 0 < r) {h : ℝ × ℝ × ℝ}
    (H : ∀ k, ds2Cyl a r (h + k) = ds2Cyl a r k) : h = 0 := by
  obtain ⟨x, y, z⟩ := h
  rcases a with _ | θ
  · have h1 := H 0
    have h2 := H (1, 0, 0)
    have h3 := H (0, 1, 0)
    simp only [ds2Cyl, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
      at h1 h2 h3
    have hy : y = 0 := by nlinarith
    subst hy
    have hx : x = 0 := by nlinarith
    subst hx
    have hz : (r * z) ^ 2 = 0 := by nlinarith
    have hz' : z = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)).resolve_left hr.ne'
    subst hz'; rfl
  · have h1 := H 0
    have h2 := H (1, 0, 0)
    simp only [ds2Cyl, Prod.mk_add_mk, Prod.fst_zero, Prod.snd_zero, Prod.fst_add, Prod.snd_add]
      at h1 h2
    have hc : 0 < θ.1 / (2 * π) * r := by have := θ.2; positivity
    set c := θ.1 / (2 * π) * r
    have hx : x = 0 := by nlinarith
    subst hx
    have h3 : y ^ 2 + (c * z) ^ 2 = 0 := by nlinarith
    have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg (c * z)]
    have hz : (c * z) ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg (c * z)]
    have hz' : z = 0 := (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hz)).resolve_left hc.ne'
    subst hy; subst hz'; rfl

theorem cylDiff_eq_zero {p v : ℝ × ℂ} (hp : p.2 ≠ 0) (h : cylDiff p v = 0) : v = 0 := by
  have h1 : v.1 = 0 := congrArg Prod.fst h
  have h2 : ‖p.2‖ * (v.2 / p.2).re = 0 := congrArg (fun q => q.2.1) h
  have h3 : (v.2 / p.2).im = 0 := congrArg (fun q => q.2.2) h
  have h4 : v.2 / p.2 = 0 :=
    Complex.ext ((mul_eq_zero.1 h2).resolve_left (norm_ne_zero_iff.2 hp)) h3
  exact Prod.ext h1 ((div_eq_zero_iff.1 h4).resolve_right hp)

/-- The differential of the flat charts is invertible. -/
theorem exists_equiv_fderiv_flat (a : AIdx) {p w : ℝ × ℂ} (hw : w.2 ≠ 0)
    (hpw : w.2 / p.2 ∈ slitPlane) :
    ∃ L : (ℝ × ℂ) ≃L[ℝ] 𝐗, HasFDerivAt (flat a p) (L : (ℝ × ℂ) →L[ℝ] 𝐗) w := by
  have hd := ((contDiffAt_flat a hw hpw).differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ (flat a p) w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine cylDiff_eq_zero hw (ds2Cyl_nondeg a (norm_pos_iff.2 hw) fun k => ?_)
    -- `k = cylDiff w u`
    obtain ⟨u, hu⟩ : ∃ u, cylDiff w u = k := by
      refine ⟨(k.1, ((k.2.1 / ‖w.2‖ : ℝ) + (k.2.2 : ℝ) * I) * w.2), ?_⟩
      have hn := norm_ne_zero_iff.2 hw
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show ‖w.2‖ * (_ * w.2 / w.2).re = _
        rw [mul_div_cancel_right₀ _ hw, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          Complex.I_re, mul_zero, add_zero]
        field_simp
      · show (_ * w.2 / w.2).im = _
        rw [mul_div_cancel_right₀ _ hw, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          Complex.I_im, mul_one, zero_add]
    have hadd : cylDiff w (v + u) = cylDiff w v + cylDiff w u := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · show ‖w.2‖ * ((v.2 + u.2) / w.2).re = ‖w.2‖ * (v.2 / w.2).re + ‖w.2‖ * (u.2 / w.2).re
        rw [add_div, Complex.add_re, mul_add]
      · show ((v.2 + u.2) / w.2).im = (v.2 / w.2).im + (u.2 / w.2).im
        rw [add_div, Complex.add_im]
    have h1 := minkQ_fderiv_flat a hw hpw (v + u)
    have h2 := minkQ_fderiv_flat a hw hpw u
    rw [map_add, hv, zero_add, h2] at h1
    rw [← hu, ← hadd]
    exact h1.symm
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ 𝐗 := by
    show _ = Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2))
    simp
  refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ (flat a p) w).toLinearMap hinj
    hfin).toContinuousLinearEquiv, hd.congr_fderiv ?_⟩
  ext v <;> rfl

end Smooth

/-! ## 3. A `C²` local isometry of `𝕄` is affine -/

section Rigidity

/-- The inverse function theorem, in the form used. -/
theorem exists_local_inverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞ω} (hn : n ≠ 0) {f : E → F}
    {a : E} (hf : ContDiffAt ℝ n f a) {L : E ≃L[ℝ] F} (hL : HasFDerivAt f (L : E →L[ℝ] F) a) :
    ∃ k : F → E, ContDiffAt ℝ n k (f a) ∧ k (f a) = a ∧ (∀ᶠ y in 𝓝 a, k (f y) = y) ∧
      (∀ᶠ z in 𝓝 (f a), f (k z) = z) := by
  have hs : HasStrictFDerivAt f (L : E →L[ℝ] F) a := hf.hasStrictFDerivAt' hL hn
  exact ⟨hf.localInverse hL hn, hf.to_localInverse hL hn, hs.localInverse_apply_image,
    hs.eventually_left_inverse, hs.eventually_right_inverse⟩

theorem minkQ_polar {A : 𝐗 → 𝐗} (hadd : ∀ u v, A (u + v) = A u + A v)
    (hA : ∀ v, Causal.Flat.minkQ (A v) = Causal.Flat.minkQ v) (u v : 𝐗) :
    Causal.Flat.minkB (A u) (A v) = Causal.Flat.minkB u v := by
  have h1 := Causal.Flat.minkQ_add (A u) (A v)
  have h2 := Causal.Flat.minkQ_add u v
  rw [← hadd, hA, hA, hA] at h1
  linarith

/-- **A `C²` map of `𝕄` whose differentials near a point keep the Minkowski form is, near this
point, an affine isometry.** -/
theorem exists_affine_of_isometry {f : 𝐗 → 𝐗} {y₀ : 𝐗} (hf : ContDiffAt ℝ 2 f y₀)
    (hQ : ∀ᶠ y in 𝓝 y₀, ∀ v, Causal.Flat.minkQ (fderiv ℝ f y v) = Causal.Flat.minkQ v) :
    ∃ h : 𝐗 ≃ᵃ[ℝ] 𝐗, (∀ v, Causal.Flat.minkQ (h.linear v) = Causal.Flat.minkQ v) ∧
      ∀ᶠ y in 𝓝 y₀, f y = h y := by
  have hinjA : ∀ A : 𝐗 →L[ℝ] 𝐗, (∀ v, Causal.Flat.minkQ (A v) = Causal.Flat.minkQ v) →
      Injective A := by
    intro A hA
    rw [injective_iff_map_eq_zero]
    intro v hv
    refine Causal.Flat.eq_zero_of_forall_minkB fun z => ?_
    rw [← minkQ_polar (A := A) (map_add A) hA, hv]
    simp only [Causal.Flat.minkB, Prod.fst_zero, Prod.snd_zero, inner_zero_right, mul_zero,
      neg_zero, add_zero]
  -- the second derivative vanishes near `y₀`
  have hev : ∀ᶠ y in 𝓝 y₀, HasFDerivAt (fderiv ℝ f) (0 : 𝐗 →L[ℝ] 𝐗 →L[ℝ] 𝐗) y ∧
      DifferentiableAt ℝ f y := by
    filter_upwards [hQ.eventually_nhds, hf.eventually (by simp)] with y hy hfy
    have hd1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hfy.fderiv_right (m := 1) (by norm_num)
    have hd := (hd1.differentiableAt (by simp)).hasFDerivAt
    set F := fderiv ℝ (fderiv ℝ f) y with hF
    refine ⟨?_, hfy.differentiableAt (by simp)⟩
    have hsymm : ∀ u v, F u v = F v u := fun u v =>
      (hfy.isSymmSndFDerivAt (by simp)).eq u v
    set A := fderiv ℝ f y with hAdef
    have hA := hy.self_of_nhds
    -- differentiate `⟨f'u, f'v⟩ = ⟨u, v⟩`
    have hskew : ∀ w u v, Causal.Flat.minkB (F w u) (A v) + Causal.Flat.minkB (A u) (F w v) = 0 := by
      intro w u v
      have hu : HasFDerivAt (fun z => fderiv ℝ f z u) (F.flip u) y := by
        simpa using hd.clm_apply (hasFDerivAt_const u y)
      have hv : HasFDerivAt (fun z => fderiv ℝ f z v) (F.flip v) y := by
        simpa using hd.clm_apply (hasFDerivAt_const v y)
      have hc : HasFDerivAt (fun z => Causal.Flat.minkB (fderiv ℝ f z u) (fderiv ℝ f z v))
          (0 : 𝐗 →L[ℝ] ℝ) y := by
        refine (hasFDerivAt_const (Causal.Flat.minkB u v) y).congr_of_eventuallyEq ?_
        filter_upwards [hy] with z hz
        exact minkQ_polar (map_add _) hz u v
      have hB := ((hu.fst.mul hv.fst).neg).add (hu.snd.inner ℝ hv.snd)
      have h0 := congrArg (fun T : 𝐗 →L[ℝ] ℝ => T w) (hB.unique hc)
      simp at h0
      simp only [Causal.Flat.minkB, hAdef]
      linear_combination h0
    have hF0 : F = 0 := by
      have hT : ∀ w u v, Causal.Flat.minkB (F w u) (A v) = 0 := by
        intro w u v
        have a1 := hskew w u v
        have a2 := hskew u v w
        have a3 := hskew v w u
        rw [Causal.Flat.minkB_comm (A _)] at a1 a2 a3
        rw [hsymm u v] at a2
        rw [hsymm v w] at a3
        rw [hsymm u w] at a2
        linarith
      refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun u => ?_
      have hsurj : Surjective A := LinearMap.injective_iff_surjective (f := A.toLinearMap) |>.1
        (hinjA A hA)
      refine Causal.Flat.eq_zero_of_forall_minkB fun z => ?_
      obtain ⟨v, rfl⟩ := hsurj z
      rw [Causal.Flat.minkB_comm]; exact hT w u v
    rwa [hF0] at hd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set A := fderiv ℝ f y₀ with hAdef
  have hA := hQ.self_of_nhds
  have hconst : ∀ y ∈ Metric.ball y₀ ε, fderiv ℝ f y = A := fun y hy =>
    (convex_ball y₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (hball z hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; exact (hball z hz).1.fderiv)
      hy (Metric.mem_ball_self hε)
  have hsub : ∀ y ∈ Metric.ball y₀ ε, f y - A y = f y₀ - A y₀ := fun y hy =>
    (convex_ball y₀ ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun z => f z - A z)
      (fun z hz => ((hball z hz).2.sub A.differentiableAt).differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hz, fderiv_fun_sub (hball z hz).2
          A.differentiableAt, hconst z hz, ContinuousLinearMap.fderiv, sub_self])
      hy (Metric.mem_ball_self hε)
  set AE : 𝐗 ≃ₗ[ℝ] 𝐗 := LinearEquiv.ofInjectiveEndo A.toLinearMap (hinjA A hA)
  refine ⟨AE.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ 𝐗 (f y₀ - A y₀)), hA, ?_⟩
  filter_upwards [Metric.ball_mem_nhds y₀ hε] with y hy
  show f y = (f y₀ - A y₀) + A y
  rw [← hsub y hy, sub_add_cancel]

end Rigidity

/-! ## 4. The reflection and the time reversal, in `𝕄` and in the models -/

section Mirrors

/-- `z ↦ z̄` if `o`, the identity if not. -/
noncomputable def conjIf (o : Bool) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if o then conjLIE else LinearIsometryEquiv.refl ℝ ℂ

/-- `t ↦ −t` if `s`, the identity if not. -/
noncomputable def negIf (s : Bool) : ℝ ≃ₗ[ℝ] ℝ :=
  if s then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ

@[simp] theorem conjIf_conjIf (o : Bool) (z : ℂ) : conjIf o (conjIf o z) = z := by
  cases o <;> simp [conjIf]

@[simp] theorem negIf_negIf (s : Bool) (t : ℝ) : negIf s (negIf s t) = t := by
  cases s <;> simp [negIf]

/-- The linear isometries `(t, z) ↦ (±t, z)`, `(±t, z̄)` of `𝕄`: `o` for `z̄`, `s` for `−t`. -/
noncomputable def mirX (o s : Bool) : 𝐗 ≃ₗ[ℝ] 𝐗 :=
  (negIf s).prodCongr (massRepr.symm.toLinearEquiv ≪≫ₗ (conjIf o).toLinearEquiv ≪≫ₗ
    massRepr.toLinearEquiv)

theorem mirX_apply (o s : Bool) (v : 𝐗) :
    mirX o s v = (negIf s v.1, massRepr (conjIf o (massRepr.symm v.2))) := rfl

@[simp] theorem mirX_mirX (o s : Bool) (v : 𝐗) : mirX o s (mirX o s v) = v := by
  simp [mirX_apply]

theorem minkQ_mirX (o s : Bool) (v : 𝐗) :
    Causal.Flat.minkQ (mirX o s v) = Causal.Flat.minkQ v := by
  rw [mirX_apply, Causal.Flat.minkQ, Causal.Flat.minkQ]
  simp only [LinearIsometryEquiv.norm_map]
  cases s <;> simp [negIf]

theorem det_mirX (o s : Bool) : LinearMap.det (mirX o s : 𝐗 →ₗ[ℝ] 𝐗) =
    (if s then -1 else 1) * (if o then -1 else 1) := by
  have h : (mirX o s : 𝐗 →ₗ[ℝ] 𝐗) = ((negIf s : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).prodMap
      ((massRepr.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
        ((conjIf o).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (massRepr.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)) := rfl
  have h1 : LinearMap.det ((negIf s : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = if s then -1 else 1 := by
    cases s <;> simp [negIf]
  have h2 : LinearMap.det ((conjIf o).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = if o then -1 else 1 := by
    cases o
    · exact LinearMap.det_id
    · exact det_conjLIE
  rw [h]
  erw [LinearMap.det_prodMap]
  rw [LinearMap.det_conj, h1, h2]

theorem negIf_pos_iff (s : Bool) (t : ℝ) : 0 < negIf s t ↔ if s then t < 0 else 0 < t := by
  cases s <;> simp [negIf]

theorem fst_timeUnit_ne_zero {A : 𝐗 ≃ₗ[ℝ] 𝐗}
    (hA : ∀ v, Causal.Flat.minkQ (A v) = Causal.Flat.minkQ v) :
    (A (Causal.Flat.timeUnit 2)).1 ≠ 0 := fun h => by
  have h1 := Causal.Flat.minkQ_nonneg_of_fst_eq_zero h
  rw [hA] at h1
  norm_num [Causal.Flat.minkQ, Causal.Flat.timeUnit] at h1

/-- **An affine isometry of `𝕄` is an element of `Isom₀(𝕄)` followed by one of the four `mirX`.** -/
theorem exists_mirX (h : 𝐗 ≃ᵃ[ℝ] 𝐗)
    (hQ : ∀ v, Causal.Flat.minkQ (h.linear v) = Causal.Flat.minkQ v) :
    ∃ (o s : Bool) (g : 𝐆), ∀ v, h v = mirX o s (g • v) := by
  classical
  have ht := fst_timeUnit_ne_zero hQ
  have hdet := Causal.Flat.det_sq_of_minkQ (A := (h.linear : 𝐗 →ₗ[ℝ] 𝐗)) hQ
  set s : Bool := decide ((h.linear (Causal.Flat.timeUnit 2)).1 < 0) with hs
  set d := LinearMap.det (h.linear : 𝐗 →ₗ[ℝ] 𝐗) with hd
  set o : Bool := decide ((if s then -1 else 1) * d < 0) with ho
  have hg : (h.trans (mirX o s).toAffineEquiv) ∈ 𝐆 := by
    rw [Causal.Flat.mem_isom_iff]
    have hlin : (h.trans (mirX o s).toAffineEquiv).linear = h.linear.trans (mirX o s) := rfl
    rw [hlin]
    refine Causal.Flat.mem_lorentz_of (fun v => ?_) ?_ ?_
    · rw [LinearEquiv.trans_apply, minkQ_mirX, hQ]
    · rw [LinearEquiv.trans_apply, mirX_apply]
      show 0 < negIf s _
      rw [negIf_pos_iff]
      by_cases h0 : (h.linear (Causal.Flat.timeUnit 2)).1 < 0
      · simp [hs, h0]
      · simp only [hs, h0, decide_false, Bool.false_eq_true, if_false]
        exact lt_of_le_of_ne (not_lt.1 h0) (Ne.symm ht)
    · rw [LinearEquiv.coe_trans, LinearMap.det_comp, det_mirX, ← hd]
      have hd1 : d = 1 ∨ d = -1 := by
        have : (d - 1) * (d + 1) = 0 := by linear_combination hdet
        rcases mul_eq_zero.1 this with h1 | h1
        · left; linarith
        · right; linarith
      cases hs' : s <;> rcases hd1 with h1 | h1 <;> norm_num [ho, hs', h1]
  refine ⟨o, s, ⟨_, hg⟩, fun v => ?_⟩
  show h v = mirX o s (mirX o s (h v))
  rw [mirX_mirX]

/-- `Isom₀(𝕄)` is normalised by the `mirX`. -/
theorem exists_mirX_conj (o s : Bool) (g : 𝐆) : ∃ g' : 𝐆, ∀ v, mirX o s (g • mirX o s v) = g' • v := by
  have hg : ((mirX o s).toAffineEquiv.trans ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).trans (mirX o s).toAffineEquiv)) ∈
      𝐆 := by
    rw [Causal.Flat.mem_isom_iff]
    set A := (g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear
    have hA : A ∈ Causal.Flat.lorentz 2 := g.2
    have hlin : ((mirX o s).toAffineEquiv.trans
        ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).trans (mirX o s).toAffineEquiv)).linear =
        (mirX o s).trans (A.trans (mirX o s)) := rfl
    rw [hlin]
    have he : Causal.Flat.IsFutureTimelike (Causal.Flat.timeUnit 2) :=
      ⟨one_pos, by norm_num [Causal.Flat.minkQ, Causal.Flat.timeUnit]⟩
    have hAe := (Causal.Flat.lorentz.isFutureTimelike_apply hA he).1
    refine Causal.Flat.mem_lorentz_of (fun v => ?_) ?_ ?_
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, minkQ_mirX,
        Causal.Flat.lorentz.minkQ_apply hA, minkQ_mirX]
    · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
      cases s
      · have h1 : mirX o false (Causal.Flat.timeUnit 2) = Causal.Flat.timeUnit 2 := by
          simp [mirX_apply, Causal.Flat.timeUnit, negIf]
        rw [h1]; exact hAe
      · have h1 : mirX o true (Causal.Flat.timeUnit 2) = -Causal.Flat.timeUnit 2 := by
          simp [mirX_apply, Causal.Flat.timeUnit, negIf]
        rw [h1, map_neg]
        show 0 < negIf true (-(A (Causal.Flat.timeUnit 2)).1)
        simpa [negIf] using hAe
    · rw [LinearEquiv.coe_trans, LinearEquiv.coe_trans, LinearMap.det_comp, LinearMap.det_comp,
        Causal.Flat.lorentz.det_eq_one hA, mul_one, det_mirX]
      cases o <;> cases s <;> norm_num
  exact ⟨⟨_, hg⟩, fun v => rfl⟩

/-- The two signs are well defined. -/
theorem mirX_unique {o s o' s' : Bool} {g g' : 𝐆} {W : Set 𝐗} (hW : IsOpen W) (hne : W.Nonempty)
    (h : ∀ v ∈ W, mirX o s (g • v) = mirX o' s' (g' • v)) : o = o' ∧ s = s' := by
  have heq : (g : 𝐗 ≃ᵃ[ℝ] 𝐗).trans (mirX o s).toAffineEquiv =
      (g' : 𝐗 ≃ᵃ[ℝ] 𝐗).trans (mirX o' s').toAffineEquiv :=
    AffineEquiv.ext_on (hW.affineSpan_eq_top hne) _ _ fun v hv => h v hv
  have hlin : (g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.trans (mirX o s) =
      (g' : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.trans (mirX o' s') := congrArg AffineEquiv.linear heq
  have he : Causal.Flat.IsFutureTimelike (Causal.Flat.timeUnit 2) :=
    ⟨one_pos, by norm_num [Causal.Flat.minkQ, Causal.Flat.timeUnit]⟩
  have h1 : 0 < ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (Causal.Flat.timeUnit 2)).1 :=
    (Causal.Flat.lorentz.isFutureTimelike_apply g.2 he).1
  have h2 : 0 < ((g' : 𝐗 ≃ᵃ[ℝ] 𝐗).linear (Causal.Flat.timeUnit 2)).1 :=
    (Causal.Flat.lorentz.isFutureTimelike_apply g'.2 he).1
  have hs : s = s' := by
    have h3 := congrArg (fun T : 𝐗 ≃ₗ[ℝ] 𝐗 => (T (Causal.Flat.timeUnit 2)).1) hlin
    simp only [LinearEquiv.trans_apply, mirX_apply] at h3
    cases s <;> cases s' <;> simp only [negIf, Bool.false_eq_true, if_false, if_true,
      LinearEquiv.refl_apply, LinearEquiv.neg_apply] at h3 ⊢ <;> exfalso <;> linarith
  subst hs
  refine ⟨?_, rfl⟩
  have d1 : LinearMap.det ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear : 𝐗 →ₗ[ℝ] 𝐗) = 1 :=
    Causal.Flat.lorentz.det_eq_one g.2
  have d2 : LinearMap.det ((g' : 𝐗 ≃ᵃ[ℝ] 𝐗).linear : 𝐗 →ₗ[ℝ] 𝐗) = 1 :=
    Causal.Flat.lorentz.det_eq_one g'.2
  have h4 := congrArg (fun T : 𝐗 ≃ₗ[ℝ] 𝐗 => LinearMap.det (T : 𝐗 →ₗ[ℝ] 𝐗)) hlin
  simp only [LinearEquiv.coe_trans, LinearMap.det_comp, det_mirX, d1, d2, mul_one] at h4
  cases o <;> cases o' <;> cases s <;> first | rfl | (exfalso; norm_num at h4)

/-- `(t, z) ↦ (±t, z)`, `(±t, z̄)` of `ℝ × ℂ`: `(t, r, θ) ↦ (±t, r, ±θ)`. -/
noncomputable def mirC (o s : Bool) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (negIf s).toContinuousLinearEquiv.prodCongr (conjIf o).toContinuousLinearEquiv

theorem mirC_apply (o s : Bool) (w : ℝ × ℂ) : mirC o s w = (negIf s w.1, conjIf o w.2) := rfl

@[simp] theorem mirC_mirC (o s : Bool) (w : ℝ × ℂ) : mirC o s (mirC o s w) = w := by
  simp [mirC_apply]

theorem mirC_snd_eq_zero {o s : Bool} {w : ℝ × ℂ} : (mirC o s w).2 = 0 ↔ w.2 = 0 := by
  rw [mirC_apply]; exact (conjIf o).map_eq_zero_iff

theorem conjIf_div (o : Bool) (z w : ℂ) : conjIf o z / conjIf o w = conjIf o (z / w) := by
  cases o <;> simp [conjIf]

/-- The flat charts carry the `mirC` to the `mirX`; the time reversal only for `α > 0`. -/
theorem flat_mirC {a : AIdx} {o s : Bool} (hs : s = false ∨ a ≠ none) {p w : ℝ × ℂ}
    (hpw : w.2 / p.2 ∈ slitPlane) :
    flat a (mirC o s p) (mirC o s w) = mirX o s (flat a p w) := by
  have harg : arg (conjIf o (w.2 / p.2)) = if o then -arg (w.2 / p.2) else arg (w.2 / p.2) := by
    cases o
    · simp [conjIf]
    · simp only [conjIf, if_true, conjLIE_apply]
      rw [arg_conj, if_neg (mem_slitPlane_iff_arg.1 hpw).1]
  have hc : cylAt (mirC o s p) (mirC o s w) = (negIf s w.1, ‖w.2‖,
      if o then -arg (w.2 / p.2) else arg (w.2 / p.2)) := by
    simp only [cylAt, mirC_apply, conjIf_div, harg, LinearIsometryEquiv.norm_map]
  rw [flat, hc, flat]
  rcases a with _ | θ
  · obtain rfl : s = false := hs.resolve_right (fun h => h rfl)
    show btzPaperDev _ = mirX o false (btzPaperDev (cylAt p w))
    cases o
    · simp [mirX_apply, conjIf, negIf, cylAt]
    · simp only [if_true, mirX_apply, cylAt, negIf, conjIf, Bool.false_eq_true, if_false,
        LinearEquiv.refl_apply]
      refine Prod.ext ?_ ?_
      · simp only [btzPaperDev]; ring
      · rw [← massRepr.symm.injective.eq_iff, LinearIsometryEquiv.symm_apply_apply, conjLIE_apply]
        have h1 : ∀ x y : ℝ, massRepr.symm (WithLp.toLp 2 ![x, y]) = ⟨x, y⟩ := fun x y => by
          rw [← massRepr.injective.eq_iff, LinearIsometryEquiv.apply_symm_apply]
          ext i
          fin_cases i <;> simp [massRepr, orthonormalBasisOneI_repr_apply]
        simp only [btzPaperDev, h1]
        refine Complex.ext ?_ ?_ <;> simp
  · refine Prod.ext rfl ?_
    show massRepr _ = massRepr _
    congr 1
    show _ = conjIf o (massRepr.symm (massRepr _))
    rw [LinearIsometryEquiv.symm_apply_apply]
    cases o
    · simp [conjIf, cylAt]
    · simp only [if_true, conjIf, conjLIE_apply, cylAt, map_mul, conj_ofReal, ← exp_conj, conj_I]
      push_cast; ring_nf

end Mirrors

/-! ## 5. The elements of `isom(𝔼_α)` -/

section Screws

/-- The flat charts carry a rotation-translation to a translation. -/
theorem exists_flat_paperIsom (a : AIdx) (t₀ θ₀ : ℝ) : ∃ g : 𝐆, ∀ p w : ℝ × ℂ,
    flat a (paperIsom t₀ θ₀ p) (paperIsom t₀ θ₀ w) = g • flat a p w := by
  have hc : ∀ p w : ℝ × ℂ, cylAt (paperIsom t₀ θ₀ p) (paperIsom t₀ θ₀ w) =
      ((cylAt p w).1 + t₀, (cylAt p w).2.1, (cylAt p w).2.2) := fun p w => by
    simp only [cylAt, paperIsom_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  rcases a with _ | θ
  · refine ⟨gShift t₀ 0, fun p w => ?_⟩
    rw [flat, hc]
    show btzPaperDev _ = gShift t₀ 0 • btzPaperDev (cylAt p w)
    rw [← btzPaperDev_shift_angle, add_zero]
  · refine ⟨⟨AffineEquiv.constVAdd ℝ 𝐗 (t₀, 0), Causal.Flat.constVAdd_mem_isom _⟩, fun p w => ?_⟩
    rw [flat, hc]
    show ((_, _) : 𝐗) = ((t₀, 0) : 𝐗) + (_, _)
    refine Prod.ext (add_comm _ _) (zero_add _).symm

/-- **`isom(𝔼_α)`** (`BTZ_1.tex:372–373`), an element: `(t, r, θ) ↦ (t + t₀, r, θ + θ₀)`. -/
noncomputable def isomE (a : AIdx) (t₀ θ₀ : ℝ) : EAll a ≃ₜ EAll a :=
  (eCoord a).trans ((paperIsom t₀ θ₀).trans (eCoord a).symm)

theorem eCoord_isomE (a : AIdx) (t₀ θ₀ : ℝ) (x : EAll a) :
    eCoord a (isomE a t₀ θ₀ x) = ((eCoord a x).1 + t₀, cexp (θ₀ * I) * (eCoord a x).2) := by
  simp [isomE, paperIsom_apply]

/-- In the coordinates `(t, r, θ)`. -/
theorem isomE_ofCyl (a : AIdx) (t₀ θ₀ : ℝ) (q : ℝ × ℝ × ℝ) :
    isomE a t₀ θ₀ ((eCoord a).symm (ofCyl q)) =
      (eCoord a).symm (ofCyl (q.1 + t₀, q.2.1, q.2.2 + θ₀)) := by
  rw [← (eCoord a).injective.eq_iff, Homeomorph.apply_symm_apply, eCoord_isomE, Homeomorph.apply_symm_apply]
  refine Prod.ext rfl ?_
  simp only [ofCyl]
  rw [mul_left_comm, ← Complex.exp_add]
  push_cast; ring_nf

theorem isomE_trans (a : AIdx) (t₀ θ₀ t₁ θ₁ : ℝ) :
    (isomE a t₀ θ₀).trans (isomE a t₁ θ₁) = isomE a (t₀ + t₁) (θ₀ + θ₁) := by
  ext x
  apply (eCoord a).injective
  rw [Homeomorph.trans_apply, eCoord_isomE, eCoord_isomE, eCoord_isomE]
  refine Prod.ext (add_assoc _ _ _) ?_
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  push_cast; ring_nf

theorem isomE_zero (a : AIdx) : isomE a 0 0 = Homeomorph.refl _ := by
  ext x
  apply (eCoord a).injective
  rw [eCoord_isomE]
  simp

theorem isomE_symm (a : AIdx) (t₀ θ₀ : ℝ) : (isomE a t₀ θ₀).symm = isomE a (-t₀) (-θ₀) := by
  ext x
  rw [Homeomorph.symm_apply_eq, ← Homeomorph.trans_apply, isomE_trans]
  simp [isomE_zero]

/-- **The group `isom(𝔼_α)`** of `BTZ_1.tex:372–373`. -/
def isomGroup (a : AIdx) : Subgroup (EAll a ≃ₜ EAll a) where
  carrier := {Ψ | ∃ t₀ θ₀ : ℝ, Ψ = isomE a t₀ θ₀}
  one_mem' := ⟨0, 0, (isomE_zero a).symm⟩
  mul_mem' := by
    rintro _ _ ⟨t₀, θ₀, rfl⟩ ⟨t₁, θ₁, rfl⟩
    exact ⟨t₁ + t₀, θ₁ + θ₀, isomE_trans a t₁ θ₁ t₀ θ₀⟩
  inv_mem' := by
    rintro _ ⟨t₀, θ₀, rfl⟩
    exact ⟨-t₀, -θ₀, isomE_symm a t₀ θ₀⟩

theorem mem_isomGroup {a : AIdx} {Ψ : EAll a ≃ₜ EAll a} :
    Ψ ∈ isomGroup a ↔ ∃ t₀ θ₀ : ℝ, Ψ = isomE a t₀ θ₀ := Iff.rfl

theorem isomE_none (t₀ θ₀ : ℝ) : isomE none t₀ θ₀ = isomE0 t₀ θ₀ := rfl

/-- The type of a homeomorphism at a point off the axis: read in the flat charts, it is an element
of `Isom₀(𝕄)` followed by `mirX o s`. -/
def HasType {a : AIdx} (Ψ : EAll a → EAll a) (o s : Bool) (x : EAll a) : Prop :=
  ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, flat a (eCoord a (Ψ x)) (eCoord a (Ψ y)) =
    mirX o s (g • flat a (eCoord a x) (eCoord a y))

theorem eventually_slit {a : AIdx} {x : EAll a} (hx : (eCoord a x).2 ≠ 0) :
    ∀ᶠ y in 𝓝 x, (eCoord a y).2 / (eCoord a x).2 ∈ slitPlane := by
  have h : ContinuousAt (fun y => (eCoord a y).2 / (eCoord a x).2) x :=
    ((continuous_snd.comp (eCoord a).continuous).div_const _).continuousAt
  refine h.eventually (isOpen_slitPlane.mem_nhds ?_)
  show (eCoord a x).2 / (eCoord a x).2 ∈ slitPlane
  rw [div_self hx]; exact one_mem_slitPlane

/-- A homeomorphism of `𝔼_α`, `α ≠ 2π`, that keeps `{r > 0}` and is there, in the flat charts, an
element of `Isom₀(𝕄)`, is an a.e. `𝕄`-morphism. -/
theorem isAEMorphism_of_hasType {a : AIdx} (ha : a ≠ twoPi) {Ψ : EAll a → EAll a}
    (hc : Continuous Ψ) (hax : ∀ x, (eCoord a x).2 ≠ 0 → (eCoord a (Ψ x)).2 ≠ 0)
    (h : ∀ x, (eCoord a x).2 ≠ 0 → HasType Ψ false false x) : IsAEMorphism 𝐆 𝐗 Ψ := by
  have hA := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll a)
  refine (isAEMorphismOf_iff hA.1).2 ⟨hc, _, isPortly_reg 𝐆 𝐗 (EAll a), ?_⟩
  refine IsRegularOn.of_exists hA.1.1 hA.1.1 (isOpen_reg 𝐆 𝐗 (EAll a)) subset_rfl ?_
    hc.continuousOn fun x hx => ?_
  · intro x hx
    exact (mem_reg_iff ha _).2 (hax x ((mem_reg_iff ha x).1 hx))
  · have hx0 := (mem_reg_iff ha x).1 hx
    have hx1 := hax x hx0
    obtain ⟨c, hcA, hxc⟩ := mem_support.1 hx
    obtain ⟨c', hcA', hxc'⟩ := mem_support.1 (mem_reg_of_ne_zero hx1)
    obtain ⟨g, hg⟩ := flat_chart hx0 hcA hxc
    obtain ⟨g', hg'⟩ := flat_chart hx1 hcA' hxc'
    obtain ⟨k, hk⟩ := h x hx0
    refine ⟨c, hcA, c', hcA', hxc, hxc', g'⁻¹ * k * g, ?_⟩
    filter_upwards [hg, hc.continuousAt.eventually hg', hk] with y h1 h2 h3
    rw [mul_smul, mul_smul, ← h1, eq_inv_smul_iff, ← h2, h3]
    simp [mirX_apply, negIf, conjIf]

/-- **The rotation-translations are automorphisms of `𝔼_α`.** -/
theorem isAEMorphism_isomE {a : AIdx} (ha : a ≠ twoPi) (t₀ θ₀ : ℝ) :
    IsAEMorphism 𝐆 𝐗 (isomE a t₀ θ₀) := by
  have he : ∀ x, eCoord a (isomE a t₀ θ₀ x) = paperIsom t₀ θ₀ (eCoord a x) := fun x => by
    rw [eCoord_isomE, paperIsom_apply]
  refine isAEMorphism_of_hasType ha (isomE a t₀ θ₀).continuous (fun x hx => ?_) fun x hx => ?_
  · rw [he]; exact paperIsom_snd_ne_zero t₀ θ₀ hx
  · obtain ⟨g, hg⟩ := exists_flat_paperIsom a t₀ θ₀
    refine ⟨g, Eventually.of_forall fun y => ?_⟩
    rw [he, he, hg]
    simp [mirX_apply, negIf, conjIf]

end Screws

/-! ## 6. The isometries of the printed metric -/

section MetricIsometries

/-- A map of `𝔼_α` read in the printed coordinates. -/
noncomputable def inCoord (a : AIdx) (Ψ : EAll a → EAll a) : ℝ × ℂ → ℝ × ℂ := fun w =>
  eCoord a (Ψ ((eCoord a).symm w))

theorem inCoord_eCoord (a : AIdx) (Ψ : EAll a → EAll a) (x : EAll a) :
    inCoord a Ψ (eCoord a x) = eCoord a (Ψ x) := by simp [inCoord]

/-- **An isometry of the metric `ds_α²` of `𝔼_α`** (the metric reading of « isometry »,
`BTZ_1.tex:386`): a homeomorphism that keeps the axis `{r = 0}` and is, on `{r > 0}`, of class `C^n`
and an isometry of the printed metric `GX.IsomFamily.ds2`. Nothing on the orientations. -/
structure IsMetricIsometry (n : ℕ∞ω) (a : AIdx) (Ψ : EAll a ≃ₜ EAll a) : Prop where
  axis : ∀ x, (eCoord a (Ψ x)).2 = 0 ↔ (eCoord a x).2 = 0
  contDiffAt : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ContDiffAt ℝ n (inCoord a Ψ) p
  isometry : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ∀ v,
    ds2 a (inCoord a Ψ p) (fderiv ℝ (inCoord a Ψ) p v) = ds2 a p v

variable {a : AIdx}

theorem div_self_mem_slit {p : ℝ × ℂ} (hp : p.2 ≠ 0) : p.2 / p.2 ∈ slitPlane := by
  rw [div_self hp]; exact one_mem_slitPlane

/-- An isometry of the metric is, near each point of `{r > 0}` and in the flat charts, an affine
isometry of `𝕄`. -/
theorem IsMetricIsometry.exists_hasType {n : ℕ∞ω} (hn : 2 ≤ n) {Ψ : EAll a ≃ₜ EAll a}
    (hΨ : IsMetricIsometry n a Ψ) {x : EAll a} (hx : (eCoord a x).2 ≠ 0) :
    ∃ o s, HasType Ψ o s x := by
  set p := eCoord a x with hp
  set R := inCoord a Ψ with hR
  have hRp : R p = eCoord a (Ψ x) := inCoord_eCoord a Ψ x
  have hq : (R p).2 ≠ 0 := by rw [hRp]; exact fun h => hx ((hΨ.axis x).1 h)
  have hRc : ContDiffAt ℝ 2 R p := (hΨ.contDiffAt p hx).of_le hn
  have hA : ContDiffAt ℝ 2 (flat a (R p) ∘ R) p :=
    ((contDiffAt_flat a hq (div_self_mem_slit hq)).of_le le_top).comp p hRc
  have hB : ContDiffAt ℝ 2 (flat a p) p :=
    (contDiffAt_flat a hx (div_self_mem_slit hx)).of_le le_top
  obtain ⟨L, hL⟩ := exists_equiv_fderiv_flat a hx (div_self_mem_slit hx)
  obtain ⟨k, hk, hkp, hkl, hkr⟩ := exists_local_inverse (by simp) hB hL
  -- the good points near `p`
  have hgood : ∀ᶠ w in 𝓝 p, w.2 ≠ 0 ∧ w.2 / p.2 ∈ slitPlane ∧ (R w).2 ≠ 0 ∧
      (R w).2 / (R p).2 ∈ slitPlane := by
    have h1 : ContinuousAt (fun w : ℝ × ℂ => w.2 / p.2) p :=
      (continuous_snd.div_const _).continuousAt
    have h2 : ContinuousAt (fun w : ℝ × ℂ => (R w).2 / (R p).2) p :=
      (continuousAt_snd.comp hRc.continuousAt).div_const _
    have h3 : ContinuousAt (fun w : ℝ × ℂ => (R w).2) p := continuousAt_snd.comp hRc.continuousAt
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hx,
      h1.eventually (isOpen_slitPlane.mem_nhds (div_self_mem_slit hx)),
      h3.eventually_ne hq, h2.eventually (isOpen_slitPlane.mem_nhds (div_self_mem_slit hq))]
      with w e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  have hf : ContDiffAt ℝ 2 ((flat a (R p) ∘ R) ∘ k) (flat a p p) :=
    ContDiffAt.comp _ (by rw [hkp]; exact hA) hk
  have hkt : Tendsto k (𝓝 (flat a p p)) (𝓝 p) := by
    have := hk.continuousAt.tendsto; rwa [hkp] at this
  have hQ : ∀ᶠ z in 𝓝 (flat a p p), ∀ v,
      Causal.Flat.minkQ (fderiv ℝ ((flat a (R p) ∘ R) ∘ k) z v) = Causal.Flat.minkQ v := by
    filter_upwards [hkt.eventually hgood, hkr.eventually_nhds,
      hk.eventually (by simp)] with z hz hzr hzk v
    obtain ⟨e1, e2, e3, e4⟩ := hz
    have dk := (hzk.differentiableAt (by simp)).hasFDerivAt
    have dR := ((hΨ.contDiffAt (k z) e1).differentiableAt (by
      rintro rfl; exact absurd hn (by simp))).hasFDerivAt
    have dF := ((contDiffAt_flat a e3 e4).differentiableAt (by simp)).hasFDerivAt
    have dB := ((contDiffAt_flat a e1 e2).differentiableAt (by simp)).hasFDerivAt
    rw [((dF.comp _ dR).comp _ dk).fderiv]
    show Causal.Flat.minkQ (fderiv ℝ (flat a (R p)) (R (k z)) (fderiv ℝ R (k z)
      (fderiv ℝ k z v))) = _
    rw [minkQ_fderiv_flat a e3 e4, hΨ.isometry (k z) e1, ← minkQ_fderiv_flat a e1 e2]
    congr 1
    have hid : HasFDerivAt (flat a p ∘ k) (ContinuousLinearMap.id ℝ 𝐗) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (by filter_upwards [hzr] with u hu using hu)
    exact congrArg (fun T : 𝐗 →L[ℝ] 𝐗 => T v) ((dB.comp _ dk).unique hid)
  obtain ⟨h, hhQ, hh⟩ := exists_affine_of_isometry hf hQ
  obtain ⟨o, s, g, hg⟩ := exists_mirX h hhQ
  refine ⟨o, s, g, ?_⟩
  have hev : ∀ᶠ w in 𝓝 p, flat a (R p) (R w) = mirX o s (g • flat a p w) := by
    filter_upwards [hB.continuousAt.eventually hh, hkl] with w h1 h2
    rw [← hg, ← h1]
    show _ = flat a (R p) (R (k (flat a p w)))
    rw [h2]
  filter_upwards [(eCoord a).continuous.continuousAt.eventually hev] with y hy
  rw [← inCoord_eCoord a Ψ x, ← inCoord_eCoord a Ψ y]
  exact hy

theorem HasType.unique {Ψ : EAll a → EAll a} {o s o' s' : Bool} {x : EAll a}
    (hx : (eCoord a x).2 ≠ 0) (h : HasType Ψ o s x) (h' : HasType Ψ o' s' x) :
    o = o' ∧ s = s' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  set p := eCoord a x with hp
  obtain ⟨L, hL⟩ := exists_equiv_fderiv_flat a hx (div_self_mem_slit hx)
  have hs := (contDiffAt_flat a hx (div_self_mem_slit hx)).hasStrictFDerivAt' hL (by simp)
  have hmap := hs.map_nhds_eq_of_equiv
  have h1 : ∀ᶠ y in 𝓝 x, mirX o s (g • flat a p (eCoord a y)) =
      mirX o' s' (g' • flat a p (eCoord a y)) := by
    filter_upwards [hg, hg'] with y e1 e2 using e1.symm.trans e2
  have h2 : ∀ᶠ w in 𝓝 p, mirX o s (g • flat a p w) = mirX o' s' (g' • flat a p w) := by
    rw [hp, ← (eCoord a).map_nhds_eq, eventually_map]; exact h1
  have h3 : ∀ᶠ v in 𝓝 (flat a p p), mirX o s (g • v) = mirX o' s' (g' • v) := by
    rw [← hmap, eventually_map]; exact h2
  obtain ⟨W, hWs, hWo, hW⟩ := eventually_nhds_iff.1 h3
  exact mirX_unique hWo ⟨_, hW⟩ hWs

theorem flat_change {x : EAll a} (hx : (eCoord a x).2 ≠ 0) :
    ∀ᶠ x' in 𝓝 x, ∃ g : 𝐆, ∀ᶠ y in 𝓝 x', flat a (eCoord a x) (eCoord a y) =
      g • flat a (eCoord a x') (eCoord a y) := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 (mem_reg_of_ne_zero hx)
  obtain ⟨g, hg⟩ := flat_chart hx hc hxc
  filter_upwards [hg.eventually_nhds, c.open_source.mem_nhds hxc,
    ((isOpen_ne.preimage continuous_snd).preimage (eCoord a).continuous).mem_nhds hx]
    with x' h1 h2 h3
  obtain ⟨g', hg'⟩ := flat_chart h3 hc h2
  refine ⟨g * g'⁻¹, ?_⟩
  filter_upwards [h1, hg'] with y e1 e2
  rw [e1, e2, mul_smul, inv_smul_smul]

theorem HasType.eventually {Ψ : EAll a → EAll a} (hc : Continuous Ψ) {o s : Bool} {x : EAll a}
    (hx : (eCoord a x).2 ≠ 0) (hx' : (eCoord a (Ψ x)).2 ≠ 0) (h : HasType Ψ o s x) :
    ∀ᶠ x' in 𝓝 x, HasType Ψ o s x' := by
  obtain ⟨g, hg⟩ := h
  filter_upwards [flat_change hx, hc.continuousAt.eventually (flat_change hx'),
    hg.eventually_nhds] with y ⟨g₁, h1⟩ ⟨g₂, h2⟩ h3
  obtain ⟨g₃, hg₃⟩ := exists_mirX_conj o s g₂⁻¹
  refine ⟨g₃ * g * g₁, ?_⟩
  filter_upwards [h1, hc.continuousAt.eventually h2, h3] with z e1 e2 e3
  rw [mul_smul, mul_smul, ← e1, ← hg₃, mirX_mirX, eq_inv_smul_iff, ← e2, e3]

theorem isPreconnected_offAxis (a : AIdx) : IsPreconnected {x : EAll a | (eCoord a x).2 ≠ 0} := by
  have h1 : IsPreconnected ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) :=
    isPreconnected_univ.prod (isConnected_compl_singleton_of_one_lt_rank
      (by rw [rank_real_complex]; exact Cardinal.one_lt_two) 0).isPreconnected
  have h2 : {x : EAll a | (eCoord a x).2 ≠ 0} =
      (eCoord a).symm '' ((univ : Set ℝ) ×ˢ ({0}ᶜ : Set ℂ)) := by
    rw [Homeomorph.image_symm]
    ext x; simp
  rw [h2]
  exact h1.image _ (eCoord a).symm.continuous.continuousOn

/-- The two signs are the same at all the points of `{r > 0}`. -/
theorem exists_const_type {Ψ : EAll a → EAll a} (hc : Continuous Ψ)
    (hax : ∀ x, (eCoord a x).2 ≠ 0 → (eCoord a (Ψ x)).2 ≠ 0)
    (h : ∀ x, (eCoord a x).2 ≠ 0 → ∃ o s, HasType Ψ o s x) :
    ∃ o s, ∀ x, (eCoord a x).2 ≠ 0 → HasType Ψ o s x := by
  set Ω := {x : EAll a | (eCoord a x).2 ≠ 0} with hΩ
  have hΩo : IsOpen Ω := (isOpen_ne.preimage continuous_snd).preimage (eCoord a).continuous
  set x₀ := (eCoord a).symm (0, 1) with hx₀
  have hx₀Ω : x₀ ∈ Ω := by show (eCoord a x₀).2 ≠ 0; simp [hx₀]
  obtain ⟨o, s, h₀⟩ := h x₀ hx₀Ω
  refine ⟨o, s, ?_⟩
  have hopen : ∀ o s, IsOpen (Ω ∩ {x | HasType Ψ o s x}) := fun o s =>
    isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hΩo.mem_nhds hx.1, HasType.eventually hc hx.1 (hax x hx.1) hx.2]
        with y h1 h2 using ⟨h1, h2⟩
  have hsub := (isPreconnected_offAxis a).subset_left_of_subset_union (hopen o s)
    (isOpen_iUnion fun q : {q : Bool × Bool // q ≠ (o, s)} => hopen q.1.1 q.1.2)
    (disjoint_left.2 fun x hx hx' => by
      obtain ⟨⟨q, hq⟩, h1, h2⟩ := mem_iUnion.1 hx'
      obtain ⟨e1, e2⟩ := HasType.unique hx.1 h2 hx.2
      exact hq (Prod.ext e1 e2))
    (fun x hx => by
      obtain ⟨o', s', h1⟩ := h x hx
      by_cases hq : (o', s') = (o, s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
        exact Or.inl ⟨hx, h1⟩
      · exact Or.inr (mem_iUnion.2 ⟨⟨(o', s'), hq⟩, hx, h1⟩)) ⟨x₀, hx₀Ω, hx₀Ω, h₀⟩
  exact fun x hx => (hsub hx).2

/-- The radius of `𝔼₀` in the flat charts: `r = X₀ − X₁`. -/
theorem radius_flat_none (p w : ℝ × ℂ) :
    (flat none p w).1 - (flat none p w).2 0 = ‖w.2‖ := by
  show (btzPaperDev (cylAt p w)).1 - (btzPaperDev (cylAt p w)).2 0 = _
  simp [btzPaperDev, cylAt]

/-- **No homeomorphism of `𝔼₀` that keeps the axis reverses the time.** Every point of `{r > 0}`
goes to the axis by a time-like past line; its image would be a future line along which `r`, which
increases to the future in `𝔼₀`, goes to `0`. -/
theorem no_time_reversal {Ψ : EAll none → EAll none} (hc : Continuous Ψ)
    (hax : ∀ x, (eCoord none (Ψ x)).2 = 0 ↔ (eCoord none x).2 = 0) {o : Bool}
    (h : ∀ x, (eCoord none x).2 ≠ 0 → HasType Ψ o true x) : False := by
  -- the line `s ↦ (−s, 1 − s)`
  set γ : ℝ → EAll none := fun s => (eCoord none).symm (-s, ((1 - s : ℝ) : ℂ)) with hγ
  have hγc : Continuous γ := (eCoord none).symm.continuous.comp (by fun_prop)
  have hγe : ∀ s, eCoord none (γ s) = (-s, ((1 - s : ℝ) : ℂ)) := fun s => by simp [hγ]
  set F : ℝ → ℝ := fun s => ‖(eCoord none (Ψ (γ s))).2‖ with hF
  have hFc : Continuous F :=
    (continuous_snd.comp ((eCoord none).continuous.comp (hc.comp hγc))).norm
  have h1 : F 1 = 0 := by
    show ‖_‖ = 0
    rw [norm_eq_zero, hax, hγe]; simp
  have h0 : 0 < F 0 := by
    refine norm_pos_iff.2 fun h' => ?_
    rw [hax, hγe] at h'; simp at h'
  have hcl : IsClosed ({s | F 0 ≤ F s} ∩ Icc 0 1) :=
    (isClosed_le continuous_const hFc).inter isClosed_Icc
  have key : Icc (0 : ℝ) 1 ⊆ {s | F 0 ≤ F s} := by
    refine hcl.Icc_subset_of_forall_exists_gt (le_refl (F 0)) fun s hs y hy => ?_
    have hs1 : s < 1 := hs.2.2
    have hs0 : F 0 ≤ F s := hs.1
    have hsx : (eCoord none (γ s)).2 ≠ 0 := by
      rw [hγe]; exact ofReal_ne_zero.2 (by linarith)
    obtain ⟨g, hg⟩ := h (γ s) hsx
    have hev := hγc.continuousAt.eventually hg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    set u := min ((s + y) / 2) (min (s + δ / 2) ((s + 1) / 2)) with hu
    have hy' : s < y := hy
    have hu1 : s < u := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hu2 : u ≤ (s + y) / 2 := min_le_left _ _
    have hu3 : u ≤ s + δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hu4 : u ≤ (s + 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨u, hs0.trans ?_, hu1, by linarith⟩
    have hbu := hball u (by rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    have hbs := hball s (Metric.mem_ball_self hδ)
    -- the flat chart at `γ s` along `γ`
    have hflat : ∀ u, u < 1 → flat none (eCoord none (γ s)) (eCoord none (γ u)) =
        ((-u : ℝ), WithLp.toLp 2 ![(-1 : ℝ), 0]) := by
      intro u hu
      have harg : arg ((((1 - u : ℝ) : ℂ)) / ((1 - s : ℝ) : ℂ)) = 0 := by
        rw [← ofReal_div]; exact arg_ofReal_of_nonneg (div_nonneg (by linarith) (by linarith))
      show btzPaperDev (cylAt _ _) = _
      rw [hγe, hγe, cylAt, harg]
      simp only [btzPaperDev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 - u)]
      refine Prod.ext (by simp) ?_
      ext i; fin_cases i
      · simp; ring
      · simp
    have hdiff : flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ u))) -
        flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ s))) =
        mirX o true ((g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear ((s - u) • Causal.Flat.timeUnit 2)) := by
      rw [hbu, hbs, hflat u (by linarith), hflat s hs1, ← map_sub, Causal.Flat.isom_smul_def,
        Causal.Flat.isom_smul_def, Causal.Flat.isom_sub]
      congr 2
      refine Prod.ext ?_ ?_
      · simp [Causal.Flat.timeUnit]; ring
      · simp [Causal.Flat.timeUnit]
    have he : Causal.Flat.IsFutureTimelike (Causal.Flat.timeUnit 2) :=
      ⟨one_pos, by norm_num [Causal.Flat.minkQ, Causal.Flat.timeUnit]⟩
    set A := (g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear with hA
    have hAe := Causal.Flat.lorentz.isFutureTimelike_apply (A := A) g.2 he
    set e' := A (Causal.Flat.timeUnit 2) with he'
    -- `F u − F s = (u − s) (X₀ − X₁)(future time-like) ≥ 0`
    have hr := congrArg (fun v : 𝐗 => v.1 - v.2 0) hdiff
    simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply] at hr
    have hFu : F u - F s = (u - s) * (e'.1 + (massRepr (conjIf o (massRepr.symm e'.2))) 0) := by
      have e1 := radius_flat_none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ u)))
      have e2 := radius_flat_none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ s)))
      have e3 : F u - F s = ((flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ u)))).1 -
        (flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ s)))).1) -
        ((flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ u)))).2 0 -
        (flat none (eCoord none (Ψ (γ s))) (eCoord none (Ψ (γ s)))).2 0) := by
        show ‖_‖ - ‖_‖ = _
        rw [← e1, ← e2]; ring
      rw [e3, hr, map_smul, map_smul, mirX_apply]
      simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, negIf, if_true,
        LinearEquiv.neg_apply, ← he']
      ring
    have hle : |(massRepr (conjIf o (massRepr.symm e'.2))) 0| ≤ e'.1 := by
      have h2 := hAe.2
      have h3 : ‖massRepr (conjIf o (massRepr.symm e'.2))‖ = ‖e'.2‖ := by
        simp only [LinearIsometryEquiv.norm_map]
      have h4 := PiLp.norm_apply_le (massRepr (conjIf o (massRepr.symm e'.2))) 0
      rw [h3, Real.norm_eq_abs] at h4
      refine h4.trans ?_
      have h5 : ‖e'.2‖ ^ 2 < e'.1 ^ 2 := by
        have := h2; unfold Causal.Flat.minkQ at this; linarith
      exact (abs_lt_of_sq_lt_sq h5 hAe.1.le).le.trans' (le_abs_self _)
    have h6 := (abs_le.1 hle).1
    have h7 : 0 ≤ (u - s) * (e'.1 + (massRepr (conjIf o (massRepr.symm e'.2))) 0) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have h2 : F 0 ≤ F 1 := key ⟨zero_le_one, le_refl _⟩
  linarith

end MetricIsometries

/-! ## 7. `btzprop:isom` -/

section Main

/-- **An a.e. `𝕄`-morphism `φ : 𝒰 → 𝔼_β` which is a local homeomorphism sends `sing(𝒰)` into
`sing(𝔼_β)`**; so `β ≠ 2π` if `𝒰` has a singular point. -/
theorem map_sing {a b : AIdx} {U : Opens (EAll a)} {φ : U → EAll b} (hφ : IsAEMorphism 𝐆 𝐗 φ)
    (hloc : IsLocalHomeomorph φ) {x : U} (hx : (x : EAll a) ∉ Reg 𝐆 𝐗 (EAll a)) :
    φ x ∉ Reg 𝐆 𝐗 (EAll b) := fun h => by
  have h1 : x ∈ φ ⁻¹' Reg 𝐆 𝐗 (EAll b) := h
  rw [(hφ.preimage_reg_sing hloc).1, reg_opensSingular] at h1
  exact hx h1

/-- A local homeomorphism `φ : 𝒰 → 𝔼_β` that is an a.e. `𝕄`-morphism is, on a connected
neighbourhood `V` of a given point, an isomorphism onto an open set. -/
theorem exists_chart_at {a b : AIdx} {U : Opens (EAll a)} {φ : U → EAll b}
    (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ) (x : U) :
    ∃ (V : Opens (EAll a)) (hVU : V ≤ U) (W : Opens (EAll b)) (κ : V ≃ₜ W),
      IsConnected (V : Set (EAll a)) ∧ (x : EAll a) ∈ V ∧ IsAEMorphism 𝐆 𝐗 (κ : V → W) ∧
      ∀ v : V, (κ v : EAll b) = φ ⟨v, hVU v.2⟩ := by
  obtain ⟨h₀, hx₀, hφh₀⟩ := hloc x
  set O : Set (EAll a) := Subtype.val '' h₀.source with hO
  have hOo : IsOpen O := U.isOpen.isOpenMap_subtype_val _ h₀.open_source
  have hxO : (x : EAll a) ∈ O := ⟨_, hx₀, rfl⟩
  have hOU : O ⊆ U := by rintro _ ⟨q, -, rfl⟩; exact q.2
  set V : Opens (EAll a) := ⟨connectedComponentIn O x, hOo.connectedComponentIn⟩ with hV
  have hVO : (V : Set (EAll a)) ⊆ O := connectedComponentIn_subset _ _
  have hVU : V ≤ U := fun v hv => hOU (hVO hv)
  set f : V → EAll b := fun v => φ ⟨v, hVU v.2⟩ with hf
  have hfl : IsLocalHomeomorph f := by
    refine hloc.comp ?_
    refine IsLocalHomeomorph.of_comp (g := (Subtype.val : U → EAll a))
      (show IsLocalHomeomorph ((Subtype.val : U → EAll a) ∘ fun v : V => (⟨v, hVU v.2⟩ : U)) from
        V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (continuous_subtype_val.subtype_mk _)
  have hfi : Injective f := by
    intro v w hvw
    obtain ⟨q, hq, hqv⟩ := hVO v.2
    obtain ⟨q', hq', hqw⟩ := hVO w.2
    have e1 : f v = h₀ q := by rw [← hφh₀]; exact congrArg φ (Subtype.ext hqv.symm)
    have e2 : f w = h₀ q' := by rw [← hφh₀]; exact congrArg φ (Subtype.ext hqw.symm)
    have := h₀.injOn hq hq' (e1.symm.trans (hvw.trans e2))
    exact Subtype.ext (by rw [← hqv, ← hqw, this])
  have hfo : IsOpenEmbedding f :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hfl.continuous hfi hfl.isOpenMap
  set W : Opens (EAll b) := ⟨range f, hfo.isOpen_range⟩ with hW
  have hfm : IsAEMorphism 𝐆 𝐗 f := hφ.comp (isAEMorphism_opensInclusion hVU)
  exact ⟨V, hVU, W, hfo.isEmbedding.toHomeomorph, isConnected_connectedComponentIn_iff.2 hxO,
    mem_connectedComponentIn hxO, isAEMorphism_of_val_comp W hfm, fun v => rfl⟩

/-- The family of the models `𝔼_α`, `α ≠ 2π`, is `GX.eFam`. -/
theorem index_eq {a b : AIdx} (ha : a ≠ twoPi) (hb : b ≠ twoPi) {V : Opens (EAll a)}
    {W : Opens (EAll b)} (κ : V ≃ₜ W) (hκ : IsAEMorphism 𝐆 𝐗 (κ : V → W))
    (hV : IsConnected (V : Set (EAll a))) {x : EAll a} (hxV : x ∈ V)
    (hx : x ∉ Reg 𝐆 𝐗 (EAll a)) : a = b := by
  have hW : IsConnected (W : Set (EAll b)) := by
    haveI : ConnectedSpace V := isConnected_iff_connectedSpace.1 hV
    haveI : ConnectedSpace W := κ.surjective.connectedSpace κ.continuous
    exact isConnected_iff_connectedSpace.2 inferInstance
  rcases a with _ | θ <;> rcases b with _ | θ'
  · rfl
  · have hθ' : θ'.1 ≠ 2 * π := fun h => hb (congrArg some (Subtype.ext h))
    exact absurd (isAnalyticModelFamily_eFam.eq_of_iso none (some ⟨θ'.1, θ'.2, hθ'⟩) V W hV hW κ hκ
      ⟨x, hxV, hx⟩) (by simp)
  · have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    exact absurd (isAnalyticModelFamily_eFam.eq_of_iso (some ⟨θ.1, θ.2, hθ⟩) none V W hV hW κ hκ
      ⟨x, hxV, hx⟩) (by simp)
  · have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    have hθ' : θ'.1 ≠ 2 * π := fun h => hb (congrArg some (Subtype.ext h))
    have h := isAnalyticModelFamily_eFam.eq_of_iso (some ⟨θ.1, θ.2, hθ⟩) (some ⟨θ'.1, θ'.2, hθ'⟩)
      V W hV hW κ hκ ⟨x, hxV, hx⟩
    have h' := Option.some.inj h
    exact congrArg some (Subtype.ext (congrArg (fun x : MassIdx => x.1) h'))

/-- The case `α = β`, `φ` an isomorphism onto an open set. -/
theorem exists_isomE_of_homeo {a : AIdx} (ha : a ≠ twoPi) {V W : Opens (EAll a)} (κ : V ≃ₜ W)
    (hκ : IsAEMorphism 𝐆 𝐗 (κ : V → W)) (hV : IsConnected (V : Set (EAll a))) {x : EAll a}
    (hxV : x ∈ V) (hx : x ∉ Reg 𝐆 𝐗 (EAll a)) :
    ∃ t₀ θ₀ : ℝ, ∀ v : V, (κ v : EAll a) = isomE a t₀ θ₀ v := by
  rcases a with _ | θ
  · exact btzprop_isom_e0 V hV ⟨x, hxV, hx⟩ (Subtype.val ∘ κ)
      ((isAEMorphism_opensSingular_val W).comp hκ)
      (W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp κ.isLocalHomeomorph)
  · have hθ : θ.1 ≠ 2 * π := fun h => ha (congrArg some (Subtype.ext h))
    set θ' : MassIdx := ⟨θ.1, θ.2, hθ⟩ with hθ'
    obtain ⟨hFc, hFs, hFreg, hFloc, hinj⟩ := chartExt_facts (M := EAll (some θ))
      (N := EAll (some θ)) (φ := κ) hκ
    obtain ⟨-, γ, c, B, hBo, ⟨w₀, hw₀⟩, hBU, hBF, -⟩ :=
      mass_to_mass θ' θ' V.isOpen hxV hx hFc hFs hFreg hFloc hinj
    have hrot : ∀ y : DInfty × ℝ, isomE (some θ) c (2 * π / θ.1 * γ) (eMk θ y) =
        eMk θ (DInfty.rot γ y.1, y.2 + c) := fun y => by
      apply (eCoord (some θ)).injective
      rw [eCoord_isomE, eCoord_eMk, eCoord_eMk, DInfty.cplx_rot]
    refine ⟨c, 2 * π / θ.1 * γ, ?_⟩
    haveI : ConnectedSpace V := isConnected_iff_connectedSpace.1 hV
    have h1 : IsAEMorphism 𝐆 𝐗 ((Subtype.val : W → EAll (some θ)) ∘ (κ : V → W)) :=
      (isAEMorphism_opensSingular_val W).comp hκ
    have h2 : IsAEMorphism 𝐆 𝐗 ((isomE (some θ) c (2 * π / θ.1 * γ) : EAll (some θ) → _) ∘
        (Subtype.val : V → EAll (some θ))) :=
      (isAEMorphism_isomE ha _ _).comp (isAEMorphism_opensSingular_val V)
    set S : Set (EAll (some θ)) := eMk θ '' (e0BoxSec '' B) with hS
    have hSo : IsOpen S := isOpenMap_quotient_mk'_mul _ (isOpenEmbedding_e0BoxSec.isOpenMap _ hBo)
    have hwS : eMk θ (e0BoxSec w₀) ∈ S := ⟨_, ⟨w₀, hw₀, rfl⟩, rfl⟩
    have heq := IsAEMorphism.eq_of_eqOn h1 h2 (W := Subtype.val ⁻¹' S)
      (hSo.preimage continuous_subtype_val) ⟨⟨_, hBU w₀ hw₀⟩, hwS⟩ (fun v hv => by
        obtain ⟨_, ⟨w, hw, rfl⟩, hvw⟩ := hv
        show (κ v : EAll (some θ)) = isomE (some θ) c (2 * π / θ.1 * γ) v
        have e1 : (κ v : EAll (some θ)) = chartExt κ (v : EAll (some θ)) :=
          (chartExt_apply κ v.2).symm
        rw [e1, ← hvw, hrot]
        exact hBF w hw)
    exact fun v => congrFun heq v

/-- `btzprop:isom`, on the indices of the models. -/
theorem isom_index {a b : AIdx} (ha : a ≠ twoPi) (U : Opens (EAll a))
    (hUc : IsConnected (U : Set (EAll a))) (hU : ∃ x ∈ U, x ∉ Reg 𝐆 𝐗 (EAll a)) (φ : U → EAll b)
    (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ) :
    ∃ h : a = b, ∃ t₀ θ₀ : ℝ, ∀ x : U, φ x = h ▸ isomE a t₀ θ₀ x := by
  obtain ⟨x, hxU, hx⟩ := hU
  have hb : b ≠ twoPi := by
    rintro rfl
    exact map_sing hφ hloc (x := ⟨x, hxU⟩) hx (by rw [reg_twoPi]; trivial)
  obtain ⟨V, hVU, W, κ, hV, hxV, hκ, hκφ⟩ := exists_chart_at hφ hloc ⟨x, hxU⟩
  obtain rfl := index_eq ha hb κ hκ hV hxV hx
  obtain ⟨t₀, θ₀, h⟩ := exists_isomE_of_homeo ha κ hκ hV hxV hx
  refine ⟨rfl, t₀, θ₀, ?_⟩
  haveI : ConnectedSpace U := isConnected_iff_connectedSpace.1 hUc
  have h2 : IsAEMorphism 𝐆 𝐗 ((isomE a t₀ θ₀ : EAll a → EAll a) ∘ (Subtype.val : U → EAll a)) :=
    (isAEMorphism_isomE ha _ _).comp (isAEMorphism_opensSingular_val U)
  have heq := IsAEMorphism.eq_of_eqOn hφ h2 (W := Subtype.val ⁻¹' (V : Set (EAll a)))
    (V.isOpen.preimage continuous_subtype_val) ⟨⟨x, hxU⟩, hxV⟩
    (fun v hv => (hκφ ⟨v, hv⟩).symm.trans (h ⟨v, hv⟩))
  exact fun v => congrFun heq v

/-- The index of the model `𝔼_α`, `α ∈ ℝ₊`. -/
noncomputable def idx (α : ℝ≥0) : AIdx :=
  if h : α = 0 then none else some ⟨α, NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)⟩

theorem idx_zero : idx 0 = none := dif_pos rfl

theorem idx_of_pos {α : ℝ≥0} (h : 0 < α) : idx α = some ⟨α, NNReal.coe_pos.2 h⟩ := dif_neg h.ne'

theorem idx_injective : Injective idx := by
  intro α β h
  unfold idx at h
  by_cases h1 : α = 0 <;> by_cases h2 : β = 0
  · rw [h1, h2]
  · rw [dif_pos h1, dif_neg h2] at h; exact absurd h (by simp)
  · rw [dif_neg h1, dif_pos h2] at h; exact absurd h (by simp)
  · rw [dif_neg h1, dif_neg h2] at h
    have h' := Option.some.inj h
    exact NNReal.coe_injective (congrArg (fun x : {θ : ℝ // 0 < θ} => x.1) h')

theorem idx_surjective : Surjective idx := by
  rintro (_ | θ)
  · exact ⟨0, idx_zero⟩
  · exact ⟨⟨θ.1, θ.2.le⟩, idx_of_pos (α := ⟨θ.1, θ.2.le⟩) θ.2⟩

theorem idx_ne_twoPi {α : ℝ≥0} (h : (α : ℝ) ≠ 2 * π) : idx α ≠ twoPi := by
  rcases eq_or_ne α 0 with rfl | h0
  · rw [idx_zero]; simp [twoPi]
  · rw [idx_of_pos (pos_iff_ne_zero.2 h0)]
    intro h'
    exact h (congrArg Subtype.val (Option.some_injective _ h'))

/-- **The model `𝔼_α`, `α ∈ ℝ₊`.** -/
abbrev EMod (α : ℝ≥0) : Type := EAll (idx α)

/-- `btzprop:isom` (`BTZ_1.tex:378–384`), for every `α, β ∈ ℝ₊`, `α ≠ 2π`: an a.e.
`𝕄`-morphism `φ : 𝒰 → 𝔼_β`, `𝒰` an open connected subset of `𝔼_α` containing a singular point,
which is a local homeomorphism, has `α = β` and is the restriction of an element of `isom(𝔼_α)`. -/
theorem btzprop_isom (α β : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) (U : Opens (EMod α))
    (hUc : IsConnected (U : Set (EMod α))) (hU : ∃ x ∈ U, x ∈ Sing 𝐆 𝐗 (EMod α))
    (φ : U → EMod β) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ) :
    ∃ h : α = β, ∃ t₀ θ₀ : ℝ, ∀ x : U, φ x = h ▸ isomE (idx α) t₀ θ₀ x := by
  obtain ⟨h, t₀, θ₀, hx⟩ := isom_index (idx_ne_twoPi hα) U hUc hU φ hφ hloc
  obtain rfl := idx_injective h
  exact ⟨rfl, t₀, θ₀, hx⟩

end Main

/-! ## 8. `btzcor:indeed_group_isometries`, in the two readings of « isometry », and at `α = 2π` -/

section Isometries

variable {a : AIdx}

theorem exists_mem_sing (ha : a ≠ twoPi) : ∃ x : EAll a, x ∉ Reg 𝐆 𝐗 (EAll a) := by
  refine ⟨(eCoord a).symm (0, 0), fun h => ?_⟩
  have := (mem_reg_iff ha _).1 h
  simp at this

/-- **The automorphisms of `𝔼_α` are `isom(𝔼_α)`**: the group of the homeomorphisms which are a.e.
`𝕄`-morphisms (the inverse is then one too) is the printed group. -/
theorem singularAut_eq (ha : a ≠ twoPi) : singularAut 𝐆 𝐗 (EAll a) = isomGroup a := by
  ext Ψ
  constructor
  · intro hΨ
    obtain ⟨x, hx⟩ := exists_mem_sing ha
    obtain ⟨h, t₀, θ₀, hxe⟩ := isom_index (b := a) ha ⊤ (by simpa using isConnected_univ)
      ⟨x, trivial, hx⟩ (Ψ ∘ Subtype.val)
      (IsAEMorphism.comp (f' := (Ψ : EAll a → EAll a)) hΨ
        (isAEMorphism_opensSingular_val (⊤ : Opens (EAll a))))
      (Ψ.isLocalHomeomorph.comp
        (⊤ : Opens (EAll a)).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
    exact ⟨t₀, θ₀, Homeomorph.ext fun y => hxe ⟨y, trivial⟩⟩
  · rintro ⟨t₀, θ₀, rfl⟩
    exact isAEMorphism_isomE ha t₀ θ₀

/-- `(t, r, θ) ↦ (±t, r, ±θ)` on `𝔼_α`: `o` for `−θ`, `s` for `−t`. -/
noncomputable def mirE (a : AIdx) (o s : Bool) : EAll a ≃ₜ EAll a :=
  (eCoord a).trans ((mirC o s).toHomeomorph.trans (eCoord a).symm)

theorem eCoord_mirE (o s : Bool) (x : EAll a) :
    eCoord a (mirE a o s x) = mirC o s (eCoord a x) := by simp [mirE]

theorem mirE_ofCyl (o s : Bool) (q : ℝ × ℝ × ℝ) : mirE a o s ((eCoord a).symm (ofCyl q)) =
    (eCoord a).symm (ofCyl (if s then -q.1 else q.1, q.2.1, if o then -q.2.2 else q.2.2)) := by
  rw [← (eCoord a).injective.eq_iff, eCoord_mirE, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, mirC_apply]
  refine Prod.ext (by cases s <;> simp [negIf, ofCyl]) ?_
  cases o
  · simp [conjIf, ofCyl]
  · simp only [conjIf, ofCyl, if_true, conjLIE_apply, map_mul, conj_ofReal, ← exp_conj, conj_I]
    push_cast; ring_nf

@[simp] theorem mirE_mirE (o s : Bool) (x : EAll a) : mirE a o s (mirE a o s x) = x := by
  apply (eCoord a).injective
  rw [eCoord_mirE, eCoord_mirE, mirC_mirC]

/-- The linear part of `(t, z) ↦ (±(t + t₀), e^{iθ₀} z)`, resp. its conjugate. -/
noncomputable def linPart (o s : Bool) (θ₀ : ℝ) : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
  (mirC o s : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)).comp ((ContinuousLinearMap.id ℝ ℝ).prodMap
    ((rotation (Circle.exp θ₀)).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ))

theorem linPart_apply (o s : Bool) (θ₀ : ℝ) (v : ℝ × ℂ) :
    linPart o s θ₀ v = mirC o s (v.1, cexp (θ₀ * I) * v.2) := by
  show mirC o s (v.1, rotation (Circle.exp θ₀) v.2) = _
  rw [rotation_apply, Circle.coe_exp]

theorem hasFDerivAt_mirE_isomE (o s : Bool) (t₀ θ₀ : ℝ) (p : ℝ × ℂ) :
    HasFDerivAt (inCoord a ((isomE a t₀ θ₀).trans (mirE a o s))) (linPart o s θ₀) p := by
  have h : inCoord a ((isomE a t₀ θ₀).trans (mirE a o s)) =
      fun w => linPart o s θ₀ w + mirC o s (t₀, 0) := by
    funext w
    show eCoord a (mirE a o s (isomE a t₀ θ₀ ((eCoord a).symm w))) = _
    rw [eCoord_mirE, eCoord_isomE, Homeomorph.apply_symm_apply, linPart_apply, ← map_add]
    simp
  rw [h]
  exact (linPart o s θ₀).hasFDerivAt.add_const _

/-- The `isom(𝔼_α)` and their products with `(t, r, θ) ↦ (±t, r, ±θ)` are isometries of the metric;
`−t` only for `α > 0`. -/
theorem isMetricIsometry_mirE_isomE {o s : Bool} (hs : s = true → a ≠ none) (t₀ θ₀ : ℝ) (n : ℕ∞ω) :
    IsMetricIsometry n a ((isomE a t₀ θ₀).trans (mirE a o s)) where
  axis x := by
    rw [Homeomorph.trans_apply, eCoord_mirE, mirC_snd_eq_zero, eCoord_isomE]
    simp [Complex.exp_ne_zero]
  contDiffAt p _ := by
    have h : inCoord a ((isomE a t₀ θ₀).trans (mirE a o s)) =
        fun w => linPart o s θ₀ w + mirC o s (t₀, 0) := by
      funext w
      show eCoord a (mirE a o s (isomE a t₀ θ₀ ((eCoord a).symm w))) = _
      rw [eCoord_mirE, eCoord_isomE, Homeomorph.apply_symm_apply, linPart_apply, ← map_add]
      simp
    rw [h]
    exact ((linPart o s θ₀).contDiff.add contDiff_const).contDiffAt
  isometry p _ v := by
    rw [(hasFDerivAt_mirE_isomE o s t₀ θ₀ p).fderiv, linPart_apply]
    have hp : inCoord a ((isomE a t₀ θ₀).trans (mirE a o s)) p =
        mirC o s (p.1 + t₀, cexp (θ₀ * I) * p.2) := by
      show eCoord a (mirE a o s (isomE a t₀ θ₀ ((eCoord a).symm p))) = _
      rw [eCoord_mirE, eCoord_isomE, Homeomorph.apply_symm_apply]
    have hn : ‖conjIf o (cexp (θ₀ * I) * p.2)‖ = ‖p.2‖ := by
      rw [LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hp, ds2, ds2]
    simp only [cylDiff, mirC_apply, conjIf_div, hn, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
    generalize v.2 / p.2 = η
    rcases a with _ | θ
    · obtain rfl : s = false := by
        cases s
        · rfl
        · exact absurd rfl (hs rfl)
      cases o <;> simp [ds2Cyl, conjIf, negIf]
    · cases o <;> cases s <;> simp [ds2Cyl, conjIf, negIf]

/-- `btzcor:indeed_group_isometries`, « isometry » for the metric `ds_α²`. The isometries of
the printed metric are the products of the rotation-translations with `(t, r, θ) ↦ (t, r, ±θ)` and,
for `α > 0`, with `(t, r, θ) ↦ (−t, r, ±θ)`: four cosets of `isom(𝔼_α)` for `α > 0`, two for
`α = 0`. -/
theorem isMetricIsometry_iff (ha : a ≠ twoPi) {n : ℕ∞ω} (hn : 2 ≤ n) (Ψ : EAll a ≃ₜ EAll a) :
    IsMetricIsometry n a Ψ ↔ ∃ (o s : Bool) (t₀ θ₀ : ℝ), (s = true → a ≠ none) ∧
      Ψ = (isomE a t₀ θ₀).trans (mirE a o s) := by
  constructor
  swap
  · rintro ⟨o, s, t₀, θ₀, hs, rfl⟩
    exact isMetricIsometry_mirE_isomE hs t₀ θ₀ n
  intro hΨ
  have hax : ∀ x, (eCoord a x).2 ≠ 0 → (eCoord a (Ψ x)).2 ≠ 0 := fun x hx h => hx ((hΨ.axis x).1 h)
  obtain ⟨o, s, h⟩ := exists_const_type Ψ.continuous hax fun x hx => hΨ.exists_hasType hn hx
  have hs : s = true → a ≠ none := by
    rintro rfl rfl
    exact no_time_reversal Ψ.continuous hΨ.axis h
  have hm : IsAEMorphism 𝐆 𝐗 (Ψ.trans (mirE a o s)) := by
    refine isAEMorphism_of_hasType ha (Ψ.trans (mirE a o s)).continuous (fun x hx => ?_)
      fun x hx => ?_
    · rw [Homeomorph.trans_apply, eCoord_mirE, ne_eq, mirC_snd_eq_zero]; exact hax x hx
    · obtain ⟨g, hg⟩ := h x hx
      refine ⟨g, ?_⟩
      filter_upwards [hg, Ψ.continuous.continuousAt.eventually (eventually_slit (hax x hx))]
        with y e1 e2
      rw [Homeomorph.trans_apply, Homeomorph.trans_apply, eCoord_mirE, eCoord_mirE,
        flat_mirC (by cases s <;> simp_all) e2, e1, mirX_mirX]
      simp [mirX_apply, negIf, conjIf]
  have hm' : Ψ.trans (mirE a o s) ∈ singularAut 𝐆 𝐗 (EAll a) := hm
  rw [singularAut_eq ha] at hm'
  obtain ⟨t₀, θ₀, he⟩ := hm'
  refine ⟨o, s, t₀, θ₀, hs, ?_⟩
  rw [← he]
  ext x
  simp

/-- `Ψ` keeps the orientation of `𝔼_α` (that of `ℝ³`). -/
def KeepsOrientation (a : AIdx) (Ψ : EAll a → EAll a) : Prop :=
  ∀ p : ℝ × ℂ, p.2 ≠ 0 → 0 < (fderiv ℝ (inCoord a Ψ) p).det

/-- `Ψ` keeps the time orientation of `𝔼_α` (« the future direction still being increasing `t` or
`τ` », `BTZ_1.tex:270`): `∂_t` goes to a vector along which `t` increases. -/
def KeepsTime (a : AIdx) (Ψ : EAll a → EAll a) : Prop :=
  ∀ p : ℝ × ℂ, p.2 ≠ 0 → 0 < (fderiv ℝ (inCoord a Ψ) p (1, 0)).1

theorem det_linPart (o s : Bool) (θ₀ : ℝ) :
    (linPart o s θ₀).det = (if s then -1 else 1) * (if o then -1 else 1) := by
  have h : ((linPart o s θ₀ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) =
      (((negIf s : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ).prodMap
        ((conjIf o).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) ∘ₗ (LinearMap.id.prodMap
          ((rotation (Circle.exp θ₀)).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) := rfl
  have h1 : LinearMap.det ((negIf s : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = if s then -1 else 1 := by
    cases s <;> simp [negIf]
  have h2 : LinearMap.det ((conjIf o).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) = if o then -1 else 1 := by
    cases o
    · exact LinearMap.det_id
    · exact det_conjLIE
  rw [ContinuousLinearMap.det, h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_prodMap,
    h1, h2, det_rotation, LinearMap.det_id]
  ring

/-- `btzcor:indeed_group_isometries`, « isometry » for the metric with its two orientations:
the isometries of the printed metric that keep the orientation and the time orientation are exactly
`isom(𝔼_α)`. -/
theorem isMetricIsometry_oriented_iff (ha : a ≠ twoPi) {n : ℕ∞ω} (hn : 2 ≤ n)
    (Ψ : EAll a ≃ₜ EAll a) :
    (IsMetricIsometry n a Ψ ∧ KeepsOrientation a Ψ ∧ KeepsTime a Ψ) ↔ Ψ ∈ isomGroup a := by
  have hp : ((0, 1) : ℝ × ℂ).2 ≠ 0 := one_ne_zero
  have hid : ∀ t₀ θ₀, (isomE a t₀ θ₀).trans (mirE a false false) = isomE a t₀ θ₀ := fun t₀ θ₀ => by
    ext x
    apply (eCoord a).injective
    rw [Homeomorph.trans_apply, eCoord_mirE]
    simp [mirC_apply, negIf, conjIf]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨o, s, t₀, θ₀, -, rfl⟩ := (isMetricIsometry_iff ha hn Ψ).1 h1
    have e2 := h2 _ hp
    have e3 := h3 _ hp
    rw [(hasFDerivAt_mirE_isomE o s t₀ θ₀ _).fderiv] at e2 e3
    rw [det_linPart] at e2
    rw [linPart_apply, mirC_apply] at e3
    cases s
    · cases o
      · exact ⟨t₀, θ₀, hid t₀ θ₀⟩
      · norm_num at e2
    · norm_num [negIf] at e3
  · rintro ⟨t₀, θ₀, rfl⟩
    rw [← hid t₀ θ₀]
    refine ⟨isMetricIsometry_mirE_isomE (by simp) t₀ θ₀ n, fun p _ => ?_, fun p _ => ?_⟩
    · rw [(hasFDerivAt_mirE_isomE _ _ t₀ θ₀ _).fderiv, det_linPart]; norm_num
    · rw [(hasFDerivAt_mirE_isomE _ _ t₀ θ₀ _).fderiv, linPart_apply, mirC_apply]
      norm_num [negIf]

/-- **For the metric alone the corollary is false, for every `α`**: `(t, r, θ) ↦ (t, r, −θ)` is an
isometry of `ds_α²` and not a rotation-translation. -/
theorem reflection_counterexample (a : AIdx) (n : ℕ∞ω) :
    IsMetricIsometry n a (mirE a true false) ∧ mirE a true false ∉ isomGroup a := by
  constructor
  · have h := isMetricIsometry_mirE_isomE (a := a) (o := true) (s := false) (by simp) 0 0 n
    rw [isomE_zero] at h
    exact h
  · rintro ⟨t₀, θ₀, h⟩
    have key : ∀ z : ℂ, (starRingEnd ℂ) z = cexp (θ₀ * I) * z := fun z => by
      have h1 := congrArg (fun T : EAll a ≃ₜ EAll a => (eCoord a (T ((eCoord a).symm (0, z)))).2) h
      simp only [eCoord_mirE, eCoord_isomE, Homeomorph.apply_symm_apply, mirC_apply] at h1
      simpa [conjIf] using h1
    have h1 := key 1
    have h2 := key I
    rw [map_one, mul_one] at h1
    rw [← h1, one_mul, conj_I] at h2
    have := congrArg Complex.im h2
    simp at this
    linarith

/-! ### `α = 2π` -/

/-- `𝔼_{2π} ≅ 𝕄`, the developing map. -/
noncomputable def devTwoPi : EAll twoPi ≃ₜ 𝐗 := (eCoord twoPi).trans massLinHomeo

theorem devTwoPi_mem : devTwoPi.toOpenPartialHomeomorph ∈ aeAtlas 𝐆 𝐗 (EAll twoPi) := by
  have hD := isLocalHomeomorphOn_massDevM
  have hP := DInfty.isPortly_pos ℝ
  set A₁ : Set (OpenPartialHomeomorph (EAll twoPi) 𝐗) := {devTwoPi.toOpenPartialHomeomorph} with hA
  have hA₁s : support A₁ = univ :=
    eq_univ_of_forall fun x => mem_support.2 ⟨_, rfl, mem_univ x⟩
  have hA₁ : IsAEAtlas 𝐆 A₁ := by
    refine ⟨isGXAtlas_of_eventually fun e he e' he' x _ => ?_, by rw [hA₁s]; exact isPortly_univ⟩
    rw [hA, mem_singleton_iff] at he he'
    subst he he'
    exact ⟨1, Eventually.of_forall fun _ => (one_smul _ _).symm⟩
  have hdev := isAEAtlas_devAtlas (G := 𝐆) hP hD
  have hm := hdev.maximalAEAtlas
  have hmor : IsAEMorphismOf 𝐆 (maximalAEAtlas 𝐆 (devAtlas 𝐆 massDevM (cylPos ℝ)))
      (maximalAEAtlas 𝐆 A₁) (eMk ⟨2 * π, Real.two_pi_pos⟩) := by
    refine (isAEMorphismOf_iff hA₁.maximalAEAtlas).2 ⟨continuous_quot_mk, cylPos ℝ, hP,
      IsRegularOn.of_exists hm.1 hA₁.maximalAEAtlas.1 hP.isOpen
        (subset_support_devStructure hP hD) (fun x _ => support_mono hA₁.subset_maximalAEAtlas
          (by rw [hA₁s]; exact mem_univ _)) continuous_quot_mk.continuousOn fun x hx => ?_⟩
    have hxs : x ∈ support (devAtlas 𝐆 massDevM (cylPos ℝ)) := by
      rw [support_devAtlas hP.isOpen hD]; exact hx
    obtain ⟨e, he, hxe⟩ := mem_support.1 hxs
    obtain ⟨g, hg⟩ := he.2 x hxe
    refine ⟨e, hdev.subset_maximalAEAtlas he, _, hA₁.subset_maximalAEAtlas rfl, hxe, mem_univ _,
      g, ?_⟩
    filter_upwards [hg] with y hy
    rw [← hy]; rfl
  have heq := (mass_existsUnique Real.two_pi_pos.ne').unique
    ⟨isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll twoPi), isMassStructure_eAll ⟨2 * π, Real.two_pi_pos⟩⟩
    ⟨hA₁.isMaximalAEAtlas_maximalAEAtlas, hmor⟩
  have h : devTwoPi.toOpenPartialHomeomorph ∈ maximalAEAtlas 𝐆 A₁ := hA₁.subset_maximalAEAtlas rfl
  exact heq.symm ▸ h

/-- **At `α = 2π` the corollary is false**: `𝔼_{2π}` is `𝕄`, and its translation
`(t, z) ↦ (t, z + 1)` is an automorphism (with its inverse) and not a rotation-translation. It does
not keep the axis, so it is not an `IsMetricIsometry`. -/
theorem twoPi_counterexample : ∃ Ψ : EAll twoPi ≃ₜ EAll twoPi,
    Ψ ∈ singularAut 𝐆 𝐗 (EAll twoPi) ∧ Ψ ∉ isomGroup twoPi := by
  set g : 𝐆 := ⟨AffineEquiv.constVAdd ℝ 𝐗 (massLinHomeo (0, 1)), Causal.Flat.constVAdd_mem_isom _⟩
    with hg
  set Ψ : EAll twoPi ≃ₜ EAll twoPi := devTwoPi.trans ((Homeomorph.smul g).trans devTwoPi.symm)
    with hΨ
  have hd : ∀ x, devTwoPi (Ψ x) = g • devTwoPi x := fun x => by simp [hΨ]
  refine ⟨Ψ, ?_, ?_⟩
  · show IsAEMorphism 𝐆 𝐗 Ψ
    have hA := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll twoPi)
    refine (isAEMorphismOf_iff hA.1).2 ⟨Ψ.continuous, _, isPortly_reg 𝐆 𝐗 (EAll twoPi), ?_⟩
    refine IsRegularOn.of_exists hA.1.1 hA.1.1 (isOpen_reg 𝐆 𝐗 (EAll twoPi)) subset_rfl
      (fun x _ => ?_) Ψ.continuous.continuousOn fun x _ =>
        ⟨_, devTwoPi_mem, _, devTwoPi_mem, mem_univ _, mem_univ _, g, Eventually.of_forall hd⟩
    show Ψ x ∈ Reg 𝐆 𝐗 (EAll twoPi)
    rw [reg_twoPi]; trivial
  · rintro ⟨t₀, θ₀, h⟩
    -- the axis is not kept
    have h1 := hd ((eCoord twoPi).symm (0, 0))
    rw [h] at h1
    have h2 : devTwoPi (isomE twoPi t₀ θ₀ ((eCoord twoPi).symm (0, 0))) =
        massLinHomeo (0 + t₀, cexp (θ₀ * I) * 0) := by
      show massLinHomeo (eCoord twoPi _) = _
      rw [eCoord_isomE, Homeomorph.apply_symm_apply]
    have h3 : devTwoPi ((eCoord twoPi).symm (0, 0)) = massLinHomeo (0, 0) := by
      show massLinHomeo (eCoord twoPi _) = _
      rw [Homeomorph.apply_symm_apply]
    rw [h2, h3] at h1
    have h4 : massRepr (cexp (θ₀ * I) * 0) = massRepr 1 + massRepr 0 := congrArg Prod.snd h1
    rw [← map_add] at h4
    have := massRepr.injective h4
    simp at this

end Isometries

/-! ## 9. Analytic maps with an analytic local inverse -/

section Diffeo

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- `f` is analytic at `p`, with invertible differential. -/
def DiffeoAt (f : E → F) (p : E) : Prop :=
  ContDiffAt ℝ ω f p ∧ ∃ L : E ≃L[ℝ] F, HasFDerivAt f (L : E →L[ℝ] F) p

theorem DiffeoAt.comp {g : F → H} {f : E → F} {p : E} (hg : DiffeoAt g (f p))
    (hf : DiffeoAt f p) : DiffeoAt (g ∘ f) p := by
  obtain ⟨h1, L, hL⟩ := hf
  obtain ⟨h2, K, hK⟩ := hg
  exact ⟨h2.comp p h1, L.trans K, hK.comp p hL⟩

theorem DiffeoAt.congr {f g : E → F} {p : E} (hf : DiffeoAt f p) (h : ∀ᶠ w in 𝓝 p, g w = f w) :
    DiffeoAt g p := by
  obtain ⟨h1, L, hL⟩ := hf
  exact ⟨h1.congr_of_eventuallyEq h, L, hL.congr_of_eventuallyEq h⟩

theorem DiffeoAt.of_equiv (L : E ≃L[ℝ] F) (c : F) (p : E) : DiffeoAt (fun w => L w + c) p :=
  ⟨(L.contDiff.add contDiff_const).contDiffAt, L, L.hasFDerivAt.add_const c⟩

/-- A map which is continuous at `p` is analytic with invertible differential if its composition
with one is. -/
theorem DiffeoAt.of_comp [CompleteSpace F] {g : F → H} {f : E → F} {p : E} (hg : DiffeoAt g (f p))
    (hf : ContinuousAt f p) (h : DiffeoAt (g ∘ f) p) : DiffeoAt f p := by
  obtain ⟨h2, K, hK⟩ := hg
  obtain ⟨k, hk, hkp, hkl, hkr⟩ := exists_local_inverse (by simp) h2 hK
  have hkd : DiffeoAt k (g (f p)) := by
    refine ⟨hk, K.symm, ?_⟩
    have h3 : HasFDerivAt (g ∘ k) (ContinuousLinearMap.id ℝ H) (g (f p)) :=
      (hasFDerivAt_id _).congr_of_eventuallyEq (by filter_upwards [hkr] with u hu using hu)
    have hk' := (hk.differentiableAt (by simp)).hasFDerivAt
    have hK' : HasFDerivAt g (K : F →L[ℝ] H) (k (g (f p))) := by rw [hkp]; exact hK
    have h4 := (hK'.comp _ hk').unique h3
    refine hk'.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    have h5 := congrArg (fun T : H →L[ℝ] H => T v) h4
    have h6 : K (fderiv ℝ k (g (f p)) v) = v := h5
    show _ = K.symm v
    rw [← h6, ContinuousLinearEquiv.symm_apply_apply, h6]
  refine (DiffeoAt.comp (g := k) (f := g ∘ f) hkd h).congr ?_
  filter_upwards [hf.eventually hkl] with w hw using hw.symm

/-- The inverse of such a map. -/
theorem DiffeoAt.inverse [CompleteSpace E] {f : E → F} {k : F → E} {p : E} (hf : DiffeoAt f p)
    (hk : ContinuousAt k (f p)) (hkp : k (f p) = p) (h : ∀ᶠ z in 𝓝 (f p), f (k z) = z) :
    DiffeoAt k (f p) := by
  refine DiffeoAt.of_comp (g := f) (by rw [hkp]; exact hf) hk ?_
  have h1 := DiffeoAt.of_equiv (ContinuousLinearEquiv.refl ℝ F) 0 (f p)
  refine h1.congr ?_
  filter_upwards [h] with z hz
  simpa using hz

end Diffeo

/-! ## 10. The isomorphisms between open subsets of the models are analytic -/

section ModelSmooth

variable {a b : AIdx}

theorem flat_twoPi {p : ℝ × ℂ} (hp : p.2 ≠ 0) :
    ∃ g : 𝐆, ∀ w, flat twoPi p w = g • massLinHomeo w := by
  refine ⟨massRot (-arg p.2), fun w => ?_⟩
  rw [massRot_smul]
  refine Prod.ext rfl ?_
  show massRepr ((‖w.2‖ : ℂ) * cexp ((2 * π / (2 * π) * arg (w.2 / p.2) : ℝ) * I)) =
    massRepr (Circle.exp (-arg p.2) * massRepr.symm (massRepr w.2))
  rw [LinearIsometryEquiv.symm_apply_apply, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]
  congr 1
  have h1 : (p.2 : ℂ) = ‖p.2‖ * cexp (arg p.2 * I) := (norm_mul_exp_arg_mul_I _).symm
  have h2 := norm_mul_exp_arg_mul_I (w.2 / p.2)
  rw [norm_div] at h2
  have hn : (‖p.2‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp)
  have h3 : (‖w.2‖ : ℂ) * cexp (arg (w.2 / p.2) * I) = ‖p.2‖ * (w.2 / p.2) := by
    generalize arg (w.2 / p.2) = ϑ at h2 ⊢
    rw [← h2]; push_cast; field_simp
  have h4 : cexp ((-arg p.2 : ℝ) * I) * p.2 = ‖p.2‖ := by
    generalize arg p.2 = ϑ at h1 ⊢
    conv_lhs => rw [h1]
    rw [mul_left_comm, ← Complex.exp_add, ← add_mul, ← ofReal_add, neg_add_cancel]
    simp
  rw [h3, ← h4, mul_assoc, mul_div_cancel₀ _ hp]

theorem diffeoAt_smul (g : 𝐆) (v : 𝐗) : DiffeoAt (fun v : 𝐗 => g • v) v := by
  have h : (fun v : 𝐗 => g • v) = fun v =>
      (g : 𝐗 ≃ᵃ[ℝ] 𝐗).linear.toContinuousLinearEquiv v + g • (0 : 𝐗) := by
    funext v
    have := Causal.Flat.isom_sub (g : 𝐗 ≃ᵃ[ℝ] 𝐗) 0 v
    rw [sub_zero] at this
    rw [Causal.Flat.isom_smul_def, Causal.Flat.isom_smul_def, eq_comm]
    exact (sub_eq_iff_eq_add.1 this).symm
  rw [h]
  exact DiffeoAt.of_equiv _ _ v

/-- **Every flat chart of `𝔼_α` is analytic in the printed coordinates**, with an analytic
inverse. -/
theorem diffeoAt_chart {x : EAll a} {c : OpenPartialHomeomorph (EAll a) 𝐗}
    (hc : c ∈ aeAtlas 𝐆 𝐗 (EAll a)) (hxc : x ∈ c.source) :
    DiffeoAt (fun w => c ((eCoord a).symm w)) (eCoord a x) := by
  have hT : Tendsto (eCoord a).symm (𝓝 (eCoord a x)) (𝓝 x) := by
    have := (eCoord a).symm.continuous.tendsto (eCoord a x)
    rwa [Homeomorph.symm_apply_apply] at this
  by_cases hx : (eCoord a x).2 = 0
  · obtain rfl : a = twoPi := by
      by_contra ha
      exact (mem_reg_iff ha x).1 (mem_support.2 ⟨c, hc, hxc⟩) hx
    obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll twoPi)).1.1.eventually_smul_eq
      devTwoPi_mem hc (mem_univ x) hxc
    set L : (ℝ × ℂ) ≃L[ℝ] 𝐗 :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr massRepr.toContinuousLinearEquiv with hL
    have h1 := DiffeoAt.comp (g := fun v : 𝐗 => g • v) (f := fun w => L w + 0)
      (diffeoAt_smul g (L (eCoord twoPi x) + 0))
      (DiffeoAt.of_equiv L 0 (eCoord twoPi x))
    refine h1.congr ?_
    filter_upwards [hT.eventually hg] with w hw
    rw [hw]
    show g • massLinHomeo (eCoord twoPi ((eCoord twoPi).symm w)) = g • (L w + 0)
    rw [Homeomorph.apply_symm_apply, add_zero]; rfl
  · obtain ⟨g, hg⟩ := flat_chart hx hc hxc
    have h1 : DiffeoAt (flat a (eCoord a x)) (eCoord a x) :=
      ⟨contDiffAt_flat a hx (div_self_mem_slit hx),
        exists_equiv_fderiv_flat a hx (div_self_mem_slit hx)⟩
    refine (DiffeoAt.comp (diffeoAt_smul g⁻¹ _) h1).congr ?_
    filter_upwards [hT.eventually hg] with w hw
    rw [Homeomorph.apply_symm_apply] at hw
    show _ = g⁻¹ • flat a (eCoord a x) w
    rw [hw, inv_smul_smul]

/-- **An a.e. `𝕄`-morphism `ψ : 𝒰 → 𝔼_β`, `𝒰 ⊆ 𝔼_α` open, which is a local homeomorphism is
analytic with invertible differential in the printed coordinates, at every point, the singular line
included.** `F` is `ψ` in the coordinates. -/
theorem diffeoAt_model (U : Opens (EAll a)) {ψ : U → EAll b} (hψ : IsAEMorphism 𝐆 𝐗 ψ)
    (hloc : IsLocalHomeomorph ψ) {F : ℝ × ℂ → ℝ × ℂ}
    (hF : ∀ u : U, F (eCoord a u) = eCoord b (ψ u)) (x : U) : DiffeoAt F (eCoord a x) := by
  have hT : Tendsto (eCoord a).symm (𝓝 (eCoord a x)) (𝓝 (x : EAll a)) := by
    have := (eCoord a).symm.continuous.tendsto (eCoord a x)
    rwa [Homeomorph.symm_apply_apply] at this
  by_cases hx : (x : EAll a) ∈ Reg 𝐆 𝐗 (EAll a)
  · -- a regular point: through the flat charts
    have hreg := isRegularOn_reg_of_isLocalHomeomorph hψ hloc
    have hval := isRegularOn_reg_of_isLocalHomeomorph (isAEMorphism_opensSingular_val (G := 𝐆)
      (X := 𝐗) U) U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hxU : x ∈ Reg 𝐆 𝐗 U := by rw [reg_opensSingular]; exact hx
    obtain ⟨d, hd, hxd⟩ := mem_support.1 hxU
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    obtain ⟨c', hc', hxc'⟩ := mem_support.1 (hreg.mapsTo hxU)
    obtain ⟨g₁, hg₁⟩ := hval.exists_smul_eq x hxU d hd c hc hxd hxc
    obtain ⟨g₂, hg₂⟩ := hreg.exists_smul_eq x hxU d hd c' hc' hxd hxc'
    have hUn : ∀ {P : U → Prop}, (∀ᶠ y in 𝓝 x, P y) →
        ∀ᶠ w in 𝓝 (eCoord a x), ∃ y : U, eCoord a y = w ∧ P y := by
      intro P hP
      rw [← (eCoord a).map_nhds_eq, eventually_map,
        ← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq, eventually_map]
      filter_upwards [hP] with y hy using ⟨y, rfl, hy⟩
    have hFc : ContinuousAt F (eCoord a x) := by
      rw [ContinuousAt, hF, ← (eCoord a).map_nhds_eq, tendsto_map'_iff,
        ← U.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq, tendsto_map'_iff]
      refine Tendsto.congr (fun u => (hF u).symm) ?_
      exact ((eCoord b).continuous.comp (IsAEMorphismOf.continuous hψ)).tendsto x
    have hB' : DiffeoAt (fun w => c' ((eCoord b).symm w)) (F (eCoord a x)) := by
      rw [hF]; exact diffeoAt_chart hc' hxc'
    refine DiffeoAt.of_comp hB' hFc ?_
    refine (DiffeoAt.comp (diffeoAt_smul (g₂ * g₁⁻¹) _) (diffeoAt_chart hc hxc)).congr ?_
    filter_upwards [hUn (hg₁.and hg₂)] with w hw
    obtain ⟨y, rfl, h1, h2⟩ := hw
    show c' ((eCoord b).symm (F (eCoord a y))) =
      (g₂ * g₁⁻¹) • c ((eCoord a).symm (eCoord a y))
    rw [hF, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, h1, h2, mul_smul,
      inv_smul_smul]
  · -- a singular point: a rotation-translation
    have ha : a ≠ twoPi := by
      rintro rfl; exact hx (by rw [reg_twoPi]; trivial)
    set V : Opens (EAll a) :=
      ⟨connectedComponentIn (U : Set (EAll a)) x, U.isOpen.connectedComponentIn⟩ with hV
    have hVU : V ≤ U := connectedComponentIn_subset _ _
    have hxV : (x : EAll a) ∈ V := mem_connectedComponentIn x.2
    have hil : IsLocalHomeomorph (fun v : V => (⟨v, hVU v.2⟩ : U)) :=
      IsLocalHomeomorph.of_comp (g := (Subtype.val : U → EAll a))
        (show IsLocalHomeomorph ((Subtype.val : U → EAll a) ∘ fun v : V => (⟨v, hVU v.2⟩ : U)) from
          V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
        U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (continuous_subtype_val.subtype_mk _)
    obtain ⟨h, t₀, θ₀, he⟩ := isom_index ha V (isConnected_connectedComponentIn_iff.2 x.2)
      ⟨x, hxV, hx⟩ (ψ ∘ fun v : V => (⟨v, hVU v.2⟩ : U)) (hψ.comp (isAEMorphism_opensInclusion hVU))
      (hloc.comp hil)
    subst h
    set L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (rotation (Circle.exp θ₀)).toContinuousLinearEquiv with hL
    refine (DiffeoAt.of_equiv L (t₀, 0) _).congr ?_
    filter_upwards [hT.eventually (V.isOpen.mem_nhds hxV)] with w hw
    have h1 := hF ⟨(eCoord a).symm w, hVU hw⟩
    have h2 := he ⟨(eCoord a).symm w, hw⟩
    rw [Homeomorph.apply_symm_apply] at h1
    rw [h1, show ψ ⟨(eCoord a).symm w, hVU hw⟩ = isomE a t₀ θ₀ ((eCoord a).symm w) from h2,
      eCoord_isomE, Homeomorph.apply_symm_apply]
    refine Prod.ext rfl ?_
    show cexp (θ₀ * I) * w.2 = rotation (Circle.exp θ₀) w.2 + 0
    rw [rotation_apply, Circle.coe_exp, add_zero]

end ModelSmooth

/-! ## 11. `𝔼_{≥0}`-manifolds, their charts, their smooth structure -/

section Manifolds

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N]

variable (M) in
/-- **An `𝔼_{≥0}`-manifold** (`BTZ_1.tex:271–273`): every singular point has a type `α ≥ 0`. This is
the definition of `GX/BTZ/PointTypes.lean`. -/
abbrev IsEGeZeroManifold : Prop := BTZType.IsEManifold M {α | 0 ≤ α}

/-- **The charts of an `𝔼_{≥0}`-manifold**: a chart `e` of `M` into `ℝ × ℂ` which is an isomorphism
of singular `𝕄`-manifolds from an open subset of `M` onto an open subset of a model `𝔼_α`, read in
the printed coordinates of `𝔼_α`. -/
def IsEChart (a : AIdx) (e : OpenPartialHomeomorph M (ℝ × ℂ)) : Prop :=
  IsAEMorphism 𝐆 𝐗 (fun y : (⟨e.source, e.open_source⟩ : Opens M) => (eCoord a).symm (e y))

/-- An a.e. morphism `f : U → 𝔼_α` which is an open embedding gives a chart. -/
theorem exists_isEChart {a : AIdx} {U : Opens M} {f : U → EAll a} (hf : IsOpenEmbedding f)
    (hfm : IsAEMorphism 𝐆 𝐗 f) {x : M} (hx : x ∈ U) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart a e ∧ e.source = U ∧
      ∀ y : U, e y = eCoord a (f y) := by
  haveI : Nonempty U := ⟨⟨x, hx⟩⟩
  set ι := U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M) with hι
  set e : OpenPartialHomeomorph M (ℝ × ℂ) := ι.symm.trans
    ((hf.toOpenPartialHomeomorph f).trans (eCoord a).toOpenPartialHomeomorph) with he
  have hs : e.source = U := by
    rw [he, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hι]
    simp
  have hap : ∀ y : U, e y = eCoord a (f y) := fun y => by
    show eCoord a (f (ι.symm y)) = _
    rw [show ι.symm (y : M) = y from
      U.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _]
  refine ⟨e, ?_, hs, hap⟩
  have key : ∀ S : Opens M, S = U →
      IsAEMorphism 𝐆 𝐗 (fun y : S => (eCoord a).symm (e y)) := by
    rintro S rfl
    have h1 : (fun y : S => (eCoord a).symm (e y)) = f := by
      funext y; rw [hap, Homeomorph.symm_apply_apply]
    rw [h1]; exact hfm
  exact key _ (Opens.ext hs)

/-- **Two charts and an a.e. morphism**: an a.e. `𝕄`-morphism `φ : M → N` which is a local
homeomorphism is, read in charts at `x` and at `φ x`, an a.e. morphism from an open subset of a model
to a model, and a local homeomorphism. -/
theorem exists_model_map {φ : M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ)
    {a b : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} {e' : OpenPartialHomeomorph N (ℝ × ℂ)}
    (he : IsEChart a e) (he' : IsEChart b e') {x : M} (hx : x ∈ e.source) (hx' : φ x ∈ e'.source) :
    ∃ (U : Opens (EAll a)) (ψ : U → EAll b), IsAEMorphism 𝐆 𝐗 ψ ∧ IsLocalHomeomorph ψ ∧
      (eCoord a).symm (e x) ∈ U ∧ ∀ u : U, eCoord a u ∈ e.target ∧
        φ (e.symm (eCoord a u)) ∈ e'.source ∧
        ψ u = (eCoord b).symm (e' (φ (e.symm (eCoord a u)))) := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set S' : Opens N := ⟨e'.source, e'.open_source⟩ with hS'
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  set f' : S' → EAll b := fun y => (eCoord b).symm (e' y) with hf'
  set W : Opens (EAll a) := ⟨eCoord a ⁻¹' e.target, e.open_target.preimage (eCoord a).continuous⟩
    with hW
  have hfW : ∀ y : S, f y ∈ W := fun y => by
    show eCoord a ((eCoord a).symm (e y)) ∈ e.target
    rw [Homeomorph.apply_symm_apply]; exact e.map_source y.2
  set κ : S ≃ₜ W :=
    { toFun := fun y => ⟨f y, hfW y⟩
      invFun := fun w => ⟨e.symm (eCoord a w), e.map_target w.2⟩
      left_inv := fun y => Subtype.ext (by
        show e.symm (eCoord a ((eCoord a).symm (e y))) = y
        rw [Homeomorph.apply_symm_apply, e.left_inv y.2])
      right_inv := fun w => Subtype.ext (by
        show (eCoord a).symm (e (e.symm (eCoord a w))) = w
        rw [e.right_inv w.2, Homeomorph.symm_apply_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk ((eCoord a).symm.continuous.comp ?_) _
        exact continuousOn_iff_continuous_restrict.1 e.continuousOn
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact e.continuousOn_symm.comp_continuous
          ((eCoord a).continuous.comp continuous_subtype_val) fun w => w.2 } with hκ
  have hκm : IsAEMorphism 𝐆 𝐗 (κ : S → W) := isAEMorphism_of_val_comp W he
  have hκm' := IsAEMorphism.symm_of_homeomorph (φ := κ) hκm
  -- the open set where the reading is defined
  have hin : Continuous fun w : W => φ (κ.symm w) :=
    (IsAEMorphismOf.continuous hφ).comp (continuous_subtype_val.comp κ.symm.continuous)
  set U : Opens (EAll a) := ⟨Subtype.val '' ((fun w : W => φ (κ.symm w)) ⁻¹' (S' : Set N)),
    W.isOpen.isOpenMap_subtype_val _ (S'.isOpen.preimage hin)⟩ with hU
  have hUW : U ≤ W := by rintro _ ⟨w, -, rfl⟩; exact w.2
  have hUS : ∀ u : U, φ (κ.symm ⟨u, hUW u.2⟩) ∈ S' := by
    rintro ⟨_, w, hw, rfl⟩; exact hw
  set inc : U → W := fun u => ⟨u, hUW u.2⟩ with hinc
  set h : U → S' := fun u => ⟨φ (κ.symm (inc u)), hUS u⟩ with hh
  have h1 : IsAEMorphism 𝐆 𝐗 (Subtype.val ∘ h) :=
    hφ.comp ((isAEMorphism_opensSingular_val S).comp
      (hκm'.comp (isAEMorphism_opensInclusion hUW)))
  have hhm : IsAEMorphism 𝐆 𝐗 h := isAEMorphism_of_val_comp S' h1
  have hincl : IsLocalHomeomorph inc :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : W → EAll a))
      (show IsLocalHomeomorph ((Subtype.val : W → EAll a) ∘ inc) from
        U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      W.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (continuous_subtype_val.subtype_mk _)
  have hhl : IsLocalHomeomorph h :=
    IsLocalHomeomorph.of_comp (hloc.comp (S.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (κ.symm.isLocalHomeomorph.comp hincl)))
      S'.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (IsAEMorphismOf.continuous hhm)
  have hf'l : IsLocalHomeomorph f' := by
    refine (eCoord b).symm.isLocalHomeomorph.comp ?_
    have : (fun y : S' => e' y) = Subtype.val ∘ e'.toHomeomorphSourceTarget := by
      funext y; rfl
    rw [this]
    exact e'.open_target.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      e'.toHomeomorphSourceTarget.isLocalHomeomorph
  refine ⟨U, f' ∘ h, he'.comp hhm, hf'l.comp hhl, ?_, fun u => ⟨hUW u.2, hUS u, rfl⟩⟩
  refine ⟨κ ⟨x, hx⟩, ?_, rfl⟩
  show φ (κ.symm (κ ⟨x, hx⟩)) ∈ S'
  rw [Homeomorph.symm_apply_apply]; exact hx'

/-- **An a.e. `𝕄`-morphism `φ : M → N` which is a local homeomorphism is analytic with invertible
differential**, read in any two charts of the `𝔼_{≥0}`-manifolds, at every point. -/
theorem diffeoAt_charts {φ : M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ)
    {a b : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} {e' : OpenPartialHomeomorph N (ℝ × ℂ)}
    (he : IsEChart a e) (he' : IsEChart b e') {x : M} (hx : x ∈ e.source) (hx' : φ x ∈ e'.source) :
    DiffeoAt (e' ∘ φ ∘ e.symm) (e x) := by
  obtain ⟨U, ψ, hψ, hψl, hxU, hU⟩ := exists_model_map hφ hloc he he' hx hx'
  have h := diffeoAt_model U hψ hψl (F := e' ∘ φ ∘ e.symm) (fun u => by
    rw [(hU u).2.2, Homeomorph.apply_symm_apply]; rfl) ⟨_, hxU⟩
  rwa [Homeomorph.apply_symm_apply] at h

variable (M) in
/-- The analytic atlas of an `𝔼_{≥0}`-manifold: all its charts into the models. -/
def eAtlas : Set (OpenPartialHomeomorph M (ℝ × ℂ)) := {e | ∃ a, IsEChart a e}

/-- A chart of `Reg M` is a chart into `𝔼_{2π} = 𝕄`. -/
theorem exists_isEChart_of_mem_reg {x : M} (hx : x ∈ Reg 𝐆 𝐗 M) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart twoPi e ∧ x ∈ e.source := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  set U : Opens M := ⟨c.source, c.open_source⟩ with hU
  set f : U → EAll twoPi := fun y => devTwoPi.symm (c y) with hf
  have hfo : IsOpenEmbedding f := by
    refine devTwoPi.symm.isOpenEmbedding.comp ?_
    have : (fun y : U => c y) = Subtype.val ∘ c.toHomeomorphSourceTarget := by funext y; rfl
    rw [this]
    exact c.open_target.isOpenEmbedding_subtypeVal.comp c.toHomeomorphSourceTarget.isOpenEmbedding
  have hfm : IsAEMorphism 𝐆 𝐗 f := by
    have hA := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (EAll twoPi)
    have hAU := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 U
    have hval := isRegularOn_reg_of_isLocalHomeomorph (isAEMorphism_opensSingular_val (G := 𝐆)
      (X := 𝐗) U) U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    refine (isAEMorphismOf_iff hA.1).2 ⟨hfo.continuous, _, isPortly_reg 𝐆 𝐗 U, ?_⟩
    refine IsRegularOn.of_exists hAU.1.1 hA.1.1 (isOpen_reg 𝐆 𝐗 U) subset_rfl (fun y _ => ?_)
      hfo.continuous.continuousOn fun y hy => ?_
    · show f y ∈ Reg 𝐆 𝐗 (EAll twoPi)
      rw [reg_twoPi]; trivial
    · obtain ⟨d, hd, hyd⟩ := mem_support.1 hy
      obtain ⟨g, hg⟩ := hval.exists_smul_eq y hy d hd c hc hyd y.2
      refine ⟨d, hd, _, devTwoPi_mem, hyd, mem_univ _, g, ?_⟩
      filter_upwards [hg] with z hz
      rw [← hz]
      show devTwoPi (devTwoPi.symm (c z)) = _
      rw [Homeomorph.apply_symm_apply]
  obtain ⟨e, h1, h2, -⟩ := exists_isEChart hfo hfm (x := x) hxc
  exact ⟨e, h1, h2 ▸ hxc⟩

/-- Every point of an `𝔼_{≥0}`-manifold is in a chart. -/
theorem IsEGeZeroManifold.exists_chart (hM : IsEGeZeroManifold M) (x : M) :
    ∃ e ∈ eAtlas M, x ∈ e.source := by
  by_cases hx : x ∈ Reg 𝐆 𝐗 M
  · obtain ⟨e, he, hxe⟩ := exists_isEChart_of_mem_reg hx
    exact ⟨e, ⟨_, he⟩, hxe⟩
  · obtain ⟨α, -, ⟨-, U, hxU, f, hf, hfm⟩ | ⟨h, U, hxU, f, hf, hfm⟩⟩ := hM x hx
    · obtain ⟨e, h1, h2, -⟩ := exists_isEChart (a := none) hf hfm hxU
      exact ⟨e, ⟨_, h1⟩, h2 ▸ hxU⟩
    · obtain ⟨e, h1, h2, -⟩ := exists_isEChart (a := some ⟨α, h⟩) hf hfm hxU
      exact ⟨e, ⟨_, h1⟩, h2 ▸ hxU⟩

/-- **The smooth structure of an `𝔼_{≥0}`-manifold**, that of its charts into the models: the models
are `ℝ³` with a metric printed in cylindrical coordinates of `ℝ³` (`BTZ_1.tex:267–268`). A
definition, not an instance. -/
@[reducible] noncomputable def eChartedSpace (hM : IsEGeZeroManifold M) :
    ChartedSpace (ℝ × ℂ) M where
  atlas := eAtlas M
  chartAt x := (hM.exists_chart x).choose
  mem_chart_source x := (hM.exists_chart x).choose_spec.2
  chart_mem_atlas x := (hM.exists_chart x).choose_spec.1

/-- **An `𝔼_{≥0}`-manifold is an analytic 3-manifold** (the first sentence of `BTZ_1.tex:395`, « is
smooth `3`-manifold »): two charts into models, at any point, singular or regular, differ by an
analytic diffeomorphism. -/
theorem isManifold_eChartedSpace (hM : IsEGeZeroManifold M) :
    letI := eChartedSpace hM
    IsManifold 𝓘(ℝ, ℝ × ℂ) ω M := by
  letI := eChartedSpace hM
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, ha⟩ := he
  obtain ⟨b, hb⟩ := he'
  rintro w ⟨hw, -⟩
  have hw' : w ∈ (e.symm ≫ₕ e').source := hw
  rw [OpenPartialHomeomorph.trans_source] at hw'
  have hw1 : w ∈ e.target := hw'.1
  have h := diffeoAt_charts (φ := (id : M → M)) isAEMorphism_id (Homeomorph.refl M).isLocalHomeomorph
    ha hb
    (e.map_target hw1) hw'.2
  rw [e.right_inv hw1] at h
  exact h.1.contDiffWithinAt

theorem contMDiffAt_of_diffeoAt (hM : IsEGeZeroManifold M) (hN : IsEGeZeroManifold N)
    {φ : M → N} {x : M} (hc : ContinuousAt φ x)
    (h : ∀ e ∈ eAtlas M, ∀ e' ∈ eAtlas N, x ∈ e.source → φ x ∈ e'.source →
      DiffeoAt (e' ∘ φ ∘ e.symm) (e x)) :
    letI := eChartedSpace hM
    letI := eChartedSpace hN
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω φ x := by
  letI := eChartedSpace hM
  letI := eChartedSpace hN
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  have h1 := h _ (chart_mem_atlas (ℝ × ℂ) x) _ (chart_mem_atlas (ℝ × ℂ) (φ x))
    (mem_chart_source (ℝ × ℂ) x) (mem_chart_source (ℝ × ℂ) (φ x))
  simpa only [mfld_simps] using h1.1.contDiffWithinAt

/-- `btzcor:morphism_two_manifolds_local` (`BTZ_1.tex:391–393`), « local diffeomorphism » for
the smooth structures of `M` and `N`: an a.e. `𝕄`-morphism `φ : M → N` between two
`𝔼_{≥0}`-manifolds which is a local homeomorphism is a local diffeomorphism, analytic with its local
inverses, at the singular points too. -/
theorem btzcor_morphism_two_manifolds_local (hM : IsEGeZeroManifold M) (hN : IsEGeZeroManifold N)
    {φ : M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hloc : IsLocalHomeomorph φ) :
    letI := eChartedSpace hM
    letI := eChartedSpace hN
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω φ := by
  letI := eChartedSpace hM
  letI := eChartedSpace hN
  intro x
  obtain ⟨h, hxh, hφh⟩ := hloc x
  refine ⟨{ h.toPartialEquiv with
      open_source := h.open_source
      open_target := h.open_target
      contMDiffOn_toFun := fun y hy => ?_
      contMDiffOn_invFun := fun z hz => ?_ }, hxh, fun y _ => congrFun hφh y⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ω φ y :=
      contMDiffAt_of_diffeoAt hM hN hloc.continuous.continuousAt
        fun e ⟨a, he⟩ e' ⟨b, he'⟩ hy1 hy2 => diffeoAt_charts hφ hloc he he' hy1 hy2
    rw [hφh] at h1
    exact h1.contMDiffWithinAt
  · have hz' : z ∈ h.target := hz
    refine (contMDiffAt_of_diffeoAt hN hM (φ := h.symm) (h.continuousAt_symm hz')
      fun e' ⟨b, he'⟩ e ⟨a, he⟩ hz1 hz2 => ?_).contMDiffWithinAt
    -- the inverse of the reading of `φ`
    have hφz : φ (h.symm z) = z := by rw [hφh]; exact h.right_inv hz'
    have h1 := diffeoAt_charts hφ hloc he he' hz2 (by rw [hφz]; exact hz1)
    have hp : (e' ∘ φ ∘ e.symm) (e (h.symm z)) = e' z := by
      show e' (φ (e.symm (e (h.symm z)))) = _
      rw [e.left_inv hz2, hφz]
    have hsz : e'.symm (e' z) = z := e'.left_inv hz1
    have hc1 : ContinuousAt e'.symm (e' z) := e'.continuousAt_symm (e'.map_source hz1)
    have hc2 : ContinuousAt (h.symm ∘ e'.symm) (e' z) :=
      ContinuousAt.comp (by rw [hsz]; exact h.continuousAt_symm hz') hc1
    have hc3 : ContinuousAt (e ∘ h.symm ∘ e'.symm) (e' z) :=
      ContinuousAt.comp (g := e) (by
        show ContinuousAt e (h.symm (e'.symm (e' z)))
        rw [hsz]; exact e.continuousAt hz2) hc2
    have h2 := DiffeoAt.inverse (k := e ∘ h.symm ∘ e'.symm) h1 (by rw [hp]; exact hc3) (by
      rw [hp]
      show e (h.symm (e'.symm (e' z))) = _
      rw [hsz]) (by
      rw [hp]
      filter_upwards [(e'.open_target).mem_nhds (e'.map_source hz1),
        hc1.eventually (by rw [hsz]; exact h.open_target.mem_nhds hz'),
        hc2.eventually (by
          show ∀ᶠ y in 𝓝 (h.symm (e'.symm (e' z))), y ∈ e.source
          rw [hsz]; exact e.open_source.mem_nhds hz2)] with w e1 e2 e3
      show e' (φ (e.symm (e (h.symm (e'.symm w))))) = w
      have e3' : e.symm (e (h.symm (e'.symm w))) = h.symm (e'.symm w) := e.left_inv e3
      rw [e3', hφh, h.right_inv e2, e'.right_inv e1])
    rwa [hp] at h2

end Manifolds

/-! ## 12. The other reading of « local diffeomorphism »: isomorphisms of the charts -/

section Charts

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N]

theorem IsEChart.mem_reg_iff {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e)
    {y : M} (hy : y ∈ e.source) :
    y ∈ Reg 𝐆 𝐗 M ↔ (eCoord a).symm (e y) ∈ Reg 𝐆 𝐗 (EAll a) := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  have hl : IsLocalHomeomorph fun y : S => (eCoord a).symm (e y) := by
    refine (eCoord a).symm.isLocalHomeomorph.comp ?_
    have : (fun y : S => e y) = Subtype.val ∘ e.toHomeomorphSourceTarget := by funext y; rfl
    rw [this]
    exact e.open_target.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      e.toHomeomorphSourceTarget.isLocalHomeomorph
  have h := (IsAEMorphism.preimage_reg_sing he hl).1
  rw [reg_opensSingular] at h
  exact (Set.ext_iff.1 h ⟨y, hy⟩).symm

/-- In a chart into `𝔼_α`, `α ≠ 2π`, the singular locus is the axis `{r = 0}`. -/
theorem IsEChart.mem_sing_iff {a : AIdx} (ha : a ≠ twoPi) {e : OpenPartialHomeomorph M (ℝ × ℂ)}
    (he : IsEChart a e) {y : M} (hy : y ∈ e.source) : y ∈ Sing 𝐆 𝐗 M ↔ (e y).2 = 0 := by
  show ¬ y ∈ Reg 𝐆 𝐗 M ↔ _
  rw [he.mem_reg_iff hy, IsomFamily.mem_reg_iff ha, Homeomorph.apply_symm_apply, not_not]

/-- `btzcor:morphism_two_manifolds_local`, « local diffeomorphism » as a local isomorphism of
the charts: `φ` is a `𝕄`-morphism `Reg M → Reg N`; `φ⁻¹(sing N) = sing M`; and in any two charts
into models `𝔼_α`, `𝔼_β` at a singular point `x` and at `φ x`, `α = β` and `φ` is near `x` the
rotation-translation `(t, r, θ) ↦ (t + t₀, r, θ + θ₀)`. No hypothesis on the types. -/
theorem btzcor_morphism_two_manifolds_charts {φ : M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ)
    (hloc : IsLocalHomeomorph φ) :
    IsRegularOn 𝐆 (aeAtlas 𝐆 𝐗 M) (aeAtlas 𝐆 𝐗 N) φ (Reg 𝐆 𝐗 M) ∧
    φ ⁻¹' Sing 𝐆 𝐗 N = Sing 𝐆 𝐗 M ∧
    ∀ (a b : AIdx) (e : OpenPartialHomeomorph M (ℝ × ℂ)) (e' : OpenPartialHomeomorph N (ℝ × ℂ)),
      IsEChart a e → IsEChart b e' → ∀ x ∈ Sing 𝐆 𝐗 M, x ∈ e.source → φ x ∈ e'.source →
      a = b ∧ ∃ t₀ θ₀ : ℝ, ∀ᶠ y in 𝓝 x,
        e' (φ y) = ((e y).1 + t₀, cexp (θ₀ * I) * (e y).2) := by
  refine ⟨isRegularOn_reg_of_isLocalHomeomorph hφ hloc, (hφ.preimage_reg_sing hloc).2, ?_⟩
  intro a b e e' he he' x hxs hx hx'
  obtain ⟨U, ψ, hψ, hψl, hxU, hU⟩ := exists_model_map hφ hloc he he' hx hx'
  set p := (eCoord a).symm (e x) with hp
  have hps : p ∉ Reg 𝐆 𝐗 (EAll a) := fun h => hxs ((he.mem_reg_iff hx).2 h)
  have ha : a ≠ twoPi := by
    rintro rfl; exact hps (by rw [reg_twoPi]; trivial)
  set V : Opens (EAll a) :=
    ⟨connectedComponentIn (U : Set (EAll a)) p, U.isOpen.connectedComponentIn⟩ with hV
  have hVU : V ≤ U := connectedComponentIn_subset _ _
  have hpV : p ∈ V := mem_connectedComponentIn hxU
  have hil : IsLocalHomeomorph (fun v : V => (⟨v, hVU v.2⟩ : U)) :=
    IsLocalHomeomorph.of_comp (g := (Subtype.val : U → EAll a))
      (show IsLocalHomeomorph ((Subtype.val : U → EAll a) ∘ fun v : V => (⟨v, hVU v.2⟩ : U)) from
        V.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph)
      U.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph (continuous_subtype_val.subtype_mk _)
  obtain ⟨h, t₀, θ₀, hE⟩ := isom_index ha V (isConnected_connectedComponentIn_iff.2 hxU)
    ⟨p, hpV, hps⟩ (ψ ∘ fun v : V => (⟨v, hVU v.2⟩ : U)) (hψ.comp (isAEMorphism_opensInclusion hVU))
    (hψl.comp hil)
  subst h
  refine ⟨rfl, t₀, θ₀, ?_⟩
  have hc : ContinuousAt (fun y => (eCoord a).symm (e y)) x :=
    (eCoord a).symm.continuous.continuousAt.comp (e.continuousAt hx)
  filter_upwards [e.open_source.mem_nhds hx, hc.eventually (V.isOpen.mem_nhds hpV)] with y h1 h2
  have h3 : ψ ⟨(eCoord a).symm (e y), hVU h2⟩ = isomE a t₀ θ₀ ((eCoord a).symm (e y)) :=
    hE ⟨(eCoord a).symm (e y), h2⟩
  have h4 := (hU ⟨(eCoord a).symm (e y), hVU h2⟩).2.2
  rw [h3] at h4
  have h5 := congrArg (eCoord a) h4
  rw [eCoord_isomE, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, e.left_inv h1] at h5
  exact h5.symm

end Charts

/-! ## 13. The statements for `α ∈ ℝ₊`, and instances -/

section Statements

/-- `btzcor:indeed_group_isometries` (`BTZ_1.tex:385–387`), for every `α ∈ ℝ₊`, `α ≠ 2π`, in the
two forms that hold: `isom(𝔼_α)` is the group of the automorphisms of the singular `𝕄`-manifold
`𝔼_α`, and the set of the isometries of the printed metric `ds_α²` that keep the orientation and the
time orientation. -/
theorem btzcor_indeed_group_isometries (α : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) :
    isomGroup (idx α) = singularAut 𝐆 𝐗 (EMod α) ∧
    ∀ Ψ : EMod α ≃ₜ EMod α, Ψ ∈ isomGroup (idx α) ↔
      IsMetricIsometry ω (idx α) Ψ ∧ KeepsOrientation (idx α) Ψ ∧ KeepsTime (idx α) Ψ :=
  ⟨(singularAut_eq (idx_ne_twoPi hα)).symm,
    fun Ψ => (isMetricIsometry_oriented_iff (idx_ne_twoPi hα) le_top Ψ).symm⟩

/-- `btzcor:indeed_group_isometries` fails for the metric alone, for every `α ∈ ℝ₊`, and at
`α = 2π` also for the automorphisms. -/
theorem indeed_group_isometries_counterexamples :
    (∀ α : ℝ≥0, ∃ Ψ : EMod α ≃ₜ EMod α, IsMetricIsometry ω (idx α) Ψ ∧ Ψ ∉ isomGroup (idx α)) ∧
    ∀ α : ℝ≥0, (α : ℝ) = 2 * π → ∃ Ψ : EMod α ≃ₜ EMod α,
      Ψ ∈ singularAut 𝐆 𝐗 (EMod α) ∧ Ψ ∉ isomGroup (idx α) := by
  refine ⟨fun α => ⟨_, reflection_counterexample (idx α) ω⟩, fun α hα => ?_⟩
  have h : idx α = twoPi := by
    have h0 : 0 < α := by
      rw [← NNReal.coe_pos, hα]; exact Real.two_pi_pos
    rw [idx_of_pos h0]
    exact congrArg some (Subtype.ext hα)
  show ∃ Ψ : EAll (idx α) ≃ₜ EAll (idx α),
    Ψ ∈ singularAut 𝐆 𝐗 (EAll (idx α)) ∧ Ψ ∉ isomGroup (idx α)
  rw [h]
  exact twoPi_counterexample

/-- `𝔼_α` is an `𝔼_{≥0}`-manifold, for every `α ∈ ℝ₊`. -/
theorem isEGeZeroManifold_EMod (α : ℝ≥0) : IsEGeZeroManifold (EMod α) := by
  have key : ∀ a : AIdx, IsEGeZeroManifold (EAll a)
    | none => fun x _ => ⟨0, le_refl (0 : ℝ), BTZType.hasType_btzE0 x⟩
    | some θ => fun x _ => ⟨θ.1, θ.2.le, BTZType.hasType_cone θ.2 x⟩
  exact key (idx α)

/-- A singular `𝕄`-manifold without singular points is an `𝔼_{≥0}`-manifold. -/
theorem isEGeZeroManifold_of_sing_eq_empty {M : Type*} [TopologicalSpace M]
    [SingularGXStructure 𝐆 𝐗 M] (h : Sing 𝐆 𝐗 M = ∅) : IsEGeZeroManifold M :=
  BTZType.isEManifold_of_sing_eq_empty h _

/-- **Instances**: for every `α ≠ 2π`, every `t₀`, `θ₀`, the hypotheses of `btzprop_isom` and those
of `btzcor_morphism_two_manifolds_local` hold at once, with a singular point. -/
theorem exists_instance (α : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) (t₀ θ₀ : ℝ) :
    (∃ x : EMod α, x ∈ Sing 𝐆 𝐗 (EMod α)) ∧ IsConnected ((⊤ : Opens (EMod α)) : Set (EMod α)) ∧
      IsEGeZeroManifold (EMod α) ∧ IsAEMorphism 𝐆 𝐗 (isomE (idx α) t₀ θ₀) ∧
      IsLocalHomeomorph (isomE (idx α) t₀ θ₀) ∧
      IsAEMorphism 𝐆 𝐗 (isomE (idx α) t₀ θ₀ ∘ (Subtype.val : (⊤ : Opens (EMod α)) → EMod α)) ∧
      IsLocalHomeomorph (isomE (idx α) t₀ θ₀ ∘ (Subtype.val : (⊤ : Opens (EMod α)) → EMod α)) :=
  ⟨exists_mem_sing (idx_ne_twoPi hα), by simpa using isConnected_univ, isEGeZeroManifold_EMod α,
    isAEMorphism_isomE (idx_ne_twoPi hα) t₀ θ₀, (isomE (idx α) t₀ θ₀).isLocalHomeomorph,
    (isAEMorphism_isomE (idx_ne_twoPi hα) t₀ θ₀).comp (isAEMorphism_opensSingular_val _),
    (isomE (idx α) t₀ θ₀).isLocalHomeomorph.comp
      (⊤ : Opens (EMod α)).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph⟩

end Statements

end IsomFamily

end GX
