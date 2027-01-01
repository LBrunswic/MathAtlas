import GX.Lorentz.Cylindrical
import GX.Lorentz.HypConeBallRegular

/-!
# BBS § 7, cylindrical neighbourhoods at every point of `M(S)`: the remark's first bullet without a disc hypothesis, the fundamental family of static cylinders at every point, and its Cauchy-slice reading for a complete `S`

Target `T-bbs-s7-itemize-every` (`roadmap/roadmap.toml`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N48 § 1, N47; DEC-213, DEC-284, DEC-288, DEC-289, DEC-290, DEC-291,
DEC-292).

`bbsrem:itemize_spacelike_slice_through` — `colI_v1.tex:3031` (marked in `GX.Lorentz.SmoothSlices`, DEC-389: by DEC-292 the
statement of record is the paper's general one, for a singular spacetime homeomorphic to
`S × ℝ` in which a space-like slice through `p` exists; the `M(S)` form proved here is an
instance of it and does not mark the row; for every particle structure see
`GX.CylindricalRetract.itemize_spacelike_slice_through`).

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$.
> (`colI_v1.tex` l.3020–3021)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family
> of neighborhoods. […] There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$.
> (`colI_v1.tex` l.3035–3038)

## Main declarations

In namespace `GX.HypConeStructure`, for `[MetricSpace S] [Causal.GeodesicSpace S]`,
`A : HypConeStructure S`, `A.IsConeMetric`, and any Causality of record `C`
(`C.toPrecausality = A.fuchsK.precausality`):

* **(a)** `itemize_spacelike_slice_through`: the conclusion of
  `itemize_spacelike_slice_through_of_forall_ball` (strict, `GX.Lorentz.Cylindrical`) with no disc
  hypothesis, discharged by `forall_exists_ball_homeomorph_complex` (strict,
  `GX.Lorentz.HypConeBallRegular`): every point lies on a space-like slice of record, cylindrical
  neighbourhoods form a fundamental family at every point, and every `staticCyl p δ` comes with its
  slab of record (DEC-291).
* **(b)** `nhds_hasBasis_isCylindrical_forall`: at every `p`, some `R₀ > 0` such that
  `staticCyl p δ` is cylindrical for every `δ ∈ (0, R₀]`, and
  `(𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id`.
* **(c)** `itemize_spacelike_slice_through_cauchy` (`[CompleteSpace S]`): the Cauchy-slice reading
  that Cylindrical's SCOPE leaves « not built here ». The slice through `p` is a Cauchy surface of
  record; for every `δ ∈ (0, R₀]`, `staticCyl p δ` is cylindrical with both slices
  `S± = {q.1 = p.1 ± δ}` Cauchy surfaces of record, disjoint, `≃ₜ S`, `S₋ ⊆ I⁻(S₊)`,
  `I^±(p) ∩ S± = ∂±C`; the cylinders form a fundamental family; and the open slab between `S₋`
  and `S₊` is in its form of record (open, `≃ₜ S × ℝ`, frontier `S₋ ∪ S₊ ⊇ ∂±C`, closure a strong
  deformation retract, the slab a weak deformation retract, and not a retract).
* **Instance** `GX.HypPlaneCone.itemize_spacelike_slice_through_offApex`: in
  `M(HypPlaneCone θ)` (`selfConeStructure θ`, its Causality `adsParticleCausality`) at the point
  `(0, mk ⟨1, 0, _⟩)` off the cone line, (b) and (c) hold (`CompleteSpace` from
  `GX.HypPlaneCone.instProperSpace`); `isCylindrical_self` covers only `(0, apex)`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular spacetime homeomorphic to `S × ℝ` | ⚠ specialised: `M = M(S) = ℝ × S` over a hyperbolic cone surface of record with a compatible metric (an instance of the statement of record, DEC-292) |
| « a spacelike slice through `p` exists » | ✓ the level `{q.1 = p.1}`, space-like of record in (a), (b); a Cauchy surface of record in (c) |
| « cylindrical » | ✓ the definition of record `GX.SingularChartStructure.IsCylindrical` (strict) |
| « fundamental family » | ✓ `(𝓝 p).HasBasis (IsCylindrical …) id`, at every point |
| « open retract `M'` with boundary `S₋ ∪ S₊` » | the form of record DEC-291 (the printed one refuted, `GX.not_isRetract_open_frontier_levels`, strict) |
| `S` complete | ⚠ weakened in (a), (b): not used; carried in (c), where it makes the slices Cauchy |

## SCOPE (disclosed)

* `M(S)` only. For the paper's general singular spacetime (DEC-292, statement of record) see
  `GX/Lorentz/CylindricalRetract.lean`; this file does not mark the row.
* The cylinders produced are the static cylinders `staticCyl p δ`; nothing is claimed of other
  cylindrical neighbourhoods.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports `GX.Lorentz.Cylindrical`, `GX.Lorentz.HypConeBallRegular`
(DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

namespace HypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : HypConeStructure S)

/-- **(a) `bbsrem:itemize_spacelike_slice_through` at every point of `M(S)`** (the `M(S)` instance
of the statement of record, DEC-292; it does not mark the row): every point lies on a space-like
slice of record, cylindrical neighbourhoods form a fundamental family at every point, and every
static cylinder `staticCyl p δ` comes with its slab of record (DEC-291). No disc hypothesis: small
balls of `S` are discs at every point (`forall_exists_ball_homeomorph_complex`). -/
theorem itemize_spacelike_slice_through (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) :
    (∀ p : ℝ × S, (A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1} ∧
      p ∈ {q : ℝ × S | q.1 = p.1}) ∧ (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id) ∧
    ∀ p : ℝ × S, ∀ δ, 0 < δ →
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
      IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
      frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
        {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
      frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      closure (openSlab S (p.1 - δ) (p.1 + δ)) = Icc (p.1 - δ) (p.1 + δ) ×ˢ (univ : Set S) ∧
      IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
      IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) :=
  A.itemize_spacelike_slice_through_of_forall_ball hM hC
    (A.forall_exists_ball_homeomorph_complex hM)

/-- **(b) The fundamental family of static cylinders at every point of `M(S)`**: some `R₀ > 0`
makes `staticCyl p δ` cylindrical for every `δ ∈ (0, R₀]`, and cylindrical neighbourhoods form a
basis of `𝓝 p`. -/
theorem nhds_hasBasis_isCylindrical_forall (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S) :
    ∃ R₀ > 0, (∀ δ, 0 < δ → δ ≤ R₀ → A.fuchsK.IsCylindrical C S p (staticCyl p δ)) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id :=
  A.nhds_hasBasis_isCylindrical hM hC p (A.forall_exists_ball_homeomorph_complex hM p.2)

/-- **(c) The Cauchy-slice reading**, `S` complete: the slice through `p` is a Cauchy surface of
record; for every `δ ∈ (0, R₀]` the static cylinder `staticCyl p δ` is cylindrical, with slices
`S± = {q.1 = p.1 ± δ}` Cauchy surfaces of record, disjoint, homeomorphic to `S`, `S₋ ⊆ I⁻(S₊)`,
`I^±(p) ∩ S± = ∂±C`, and the open slab between them in its form of record (DEC-291); and the
cylindrical neighbourhoods form a fundamental family at `p`. -/
theorem itemize_spacelike_slice_through_cauchy [CompleteSpace S] (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S) :
    (A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = p.1} ∧ p ∈ {q : ℝ × S | q.1 = p.1}) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id ∧
      ∃ R₀ > 0, ∀ δ, 0 < δ → δ ≤ R₀ →
        A.fuchsK.IsCylindrical C S p (staticCyl p δ) ∧
        A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = p.1 - δ} ∧
        A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = p.1 + δ} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
        Disjoint {q : ℝ × S | q.1 = p.1 - δ} {q | q.1 = p.1 + δ} ∧
        Nonempty ({q : ℝ × S | q.1 = p.1 - δ} ≃ₜ S) ∧
        Nonempty ({q : ℝ × S | q.1 = p.1 + δ} ≃ₜ S) ∧
        {q : ℝ × S | q.1 = p.1 - δ} ⊆ C.Iminus ⊤ {q | q.1 = p.1 + δ} ∧
        C.Iplus ⊤ {p} ∩ {q | q.1 = p.1 + δ} = frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ∧
        C.Iminus ⊤ {p} ∩ {q | q.1 = p.1 - δ} = frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ∧
        IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
        frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
          {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
        frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
        IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        ¬ IsRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  obtain ⟨hlev, hbasis, R₀, hR₀, h⟩ :=
    A.itemize_spacelike_slice_through_of_ball hM hC p
      (A.forall_exists_ball_homeomorph_complex hM p.2)
  refine ⟨⟨A.isCauchySurfaceFor_level hM hC _, hlev.2⟩, hbasis, R₀, hR₀, fun δ hδ hδR => ?_⟩
  obtain ⟨hcyl, hIp, hIm, hSm, hSp, hO, hH, hF, hFp, hFm, hSDR, hWDR⟩ := h δ hδ hδR
  obtain ⟨hc1, hc2, -, -, hD, hHm, hHp, hsub⟩ := A.cylinder_slices_of_record hM hC p.1 hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, hn⟩ := A.corrected_slab_of_record hM hC p hδ
  exact ⟨hcyl, hc1, hc2, hSm, hSp, hD, hHm, hHp, hsub, hIp, hIm, hO, hH, hF, hFp, hFm, hSDR,
    hWDR, hn⟩

end HypConeStructure

/-! ## Instance: a point off the cone line -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance** of (b) and (c): in `M(HypPlaneCone θ)` (`selfConeStructure θ`, Causality
`adsParticleCausality`), at the point `(0, mk ⟨1, 0, _⟩)` of radius `1` off the cone line, the
static cylinders `staticCyl p δ`, `δ ∈ (0, R₀]`, are cylindrical with Cauchy slices of record, and
they form a fundamental family. -/
theorem itemize_spacelike_slice_through_offApex :
    let A := selfConeStructure θ
    let C := A.fuchsK.adsParticleCausality A.fuchsK_isParticleStructure
    let p : ℝ × HypPlaneCone θ := ((0 : ℝ), mk ⟨1, 0, zero_le_one⟩)
    p ∉ A.fuchsK.sing ∧
      (∃ R₀ > 0, (∀ δ, 0 < δ → δ ≤ R₀ →
          A.fuchsK.IsCylindrical C (HypPlaneCone θ) p (staticCyl p δ)) ∧
        (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C (HypPlaneCone θ) p) id) ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × HypPlaneCone θ | q.1 = p.1} ∧
      ∃ R₀ > 0, ∀ δ, 0 < δ → δ ≤ R₀ →
        A.fuchsK.IsCylindrical C (HypPlaneCone θ) p (staticCyl p δ) ∧
        A.fuchsK.IsCauchySurfaceFor C {q : ℝ × HypPlaneCone θ | q.1 = p.1 - δ} ∧
        A.fuchsK.IsCauchySurfaceFor C {q : ℝ × HypPlaneCone θ | q.1 = p.1 + δ} := by
  intro A C p
  have hC : C.toPrecausality = A.fuchsK.precausality :=
    A.fuchsK.adsParticleCausality_toPrecausality _
  have hM := isConeMetric_self θ
  obtain ⟨⟨hc, -⟩, -, R₀, hR₀, h⟩ := A.itemize_spacelike_slice_through_cauchy hM hC p
  refine ⟨?_, A.nhds_hasBasis_isCylindrical_forall hM hC p, hc, R₀, hR₀,
    fun δ hδ hδR => ?_⟩
  · intro hp
    have hp' : p ∈ (univ : Set ℝ) ×ˢ A.sing := hp
    have hx : (mk ⟨1, 0, zero_le_one⟩ : HypPlaneCone θ) = apex := hp'.2
    have h1 : rad (mk ⟨1, 0, zero_le_one⟩ : HypPlaneCone θ) = 0 := rad_eq_zero.2 hx
    rw [rad_mk] at h1
    exact one_ne_zero h1
  · obtain ⟨h1, h2, h3, -⟩ := h δ hδ hδR
    exact ⟨h1, h2, h3⟩

end HypPlaneCone

end GX
