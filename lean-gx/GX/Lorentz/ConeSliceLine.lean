import GX.Lorentz.LineStaticCausal
import GX.Lorentz.NoCorresponding

/-!
# BBS § 6.5, toward `bbsprop:extension2`: the cone slice at a singular point of a particle structure (B4 at line points), transported from the static spacetime over `H_α` through the static chart at the vertex, over one named hypothesis

Target `T-bbs-s6-cone-slice-line` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N39 § 2, N38 § 5, N36 § 5; DEC-213 (the static chart at the vertex is a
named hypothesis, a factorisation, discharged by `T-bbs-s6-line-time`), DEC-283 (the Thm 3.13
route of record for the Hausdorff step of `bbsprop:extension2`, `papers/bbs/legacy/labeled/colI_v1.tex`
l.2708–2750)). No ledger label of its own, nothing is marked. Imports the strict
`GX.Lorentz.LineStaticCausal` and `GX.Lorentz.NoCorresponding` only (lean-causal through them,
DEC-33). **0 `sorry`**, standard axioms only.

> What does not wait is the rest of the target's route.
> - `WeaklyLocallyCompactSpace (SphHemiCone α)`: a point at distance `r < π/2` from the apex lies in
>   the open ball of radius `R ∈ (r, π/2)`, whose closure is compact by `isCompact_closedBall_apex`.
> - The transport to a member. At `y ∈ B.sing`, `IsParticleStructure` gives `IsSingLinePointVia y
>   Δ` with `Q(p) < 0`. `IsIso.chartIso` […] makes `φ` a `ChartIso` between Causalities of record.
>   `chartIso_trans` composes it with a static chart at the vertex, and `coneSlice_of_chartIso` with
>   `staticCausality_coneSlice` […] gives both slices.
>
> The one missing fact is a `Prop` hypothesis: for every time-like `(Γ_p, ℓ(p))`-circle, some open
> partial homeomorphism with the vertex in its source is a `ChartIso` from every Causality of
> record onto `staticCausality H_α`. (N39 § 2, **[r]**)

## Main declarations

* § 1 `GX.SphHemiCone.instWeaklyLocallyCompactSpace` — `H_α` (`α > 0`) is weakly locally compact
  (in fact `GX.SphHemiCone.locallyCompactSpace`).
* § 2 **The named hypothesis** `GX.VertexStaticChartIso`: for every time-like `(Γ_p, ℓ(p))`-circle
  `C` and every `Δ : C.DevData`, an open partial homeomorphism `e(𝔢(L)) → ℝ × H_α`,
  `α = C.coneAngle`, whose source contains the vertex `Susp.O`, and which is a `Causal.ChartIso`
  from every Causality of record onto `Causal.staticCausality H_α`. And its reduction to the
  line-point agreement alone: `GX.LineStaticAgreement` (a special case (singular points only) of
  `…PushAngle.exists_isoNear_line`, for every circle) implies it
  (`GX.vertexStaticChartIso_of_lineStaticAgreement`, the regular points being the strict
  `…PushAngle.exists_isoNear_reg`).
* § 3 **The slices at a singular point** (κ = −1, `A` a particle structure, every Causality `C`
  with `C.toPrecausality = A.precausality`, every `y ∈ A.sing`, under `VertexStaticChartIso`):
  `GX.SingularChartStructure.coneSlice_of_mem_sing` (the `s = ±1` form, in the static
  chart's terms), `…coneSliceFutureAt_of_mem_sing`, `…coneSlicePastAt_of_mem_sing`; and at
  every point of a particle structure, `…coneSliceFutureAt_of_isParticleStructure`,
  `…coneSlicePastAt_of_isParticleStructure` (with the regular slices of `ConeSliceRegular`).
* § 4 **The interface fields**: `GX.SingularChartStructure.noCorrSlice_line` (`NoCorrSlice P past
  true` for both `past`, every class `P` of particle structures), `…noCorrSlice_all`
  (`NoCorrSlice P past false`), and for DEC-279's class
  `…noCorrSlice_causalExtensionTargets_line`, `…noCorrSlice_causalExtensionTargets`.
* § 5 **Instance**: `GX.exists_coneSliceLine_instance` — at the vertex of the elliptic model of
  cone angle `π` (`exists_elliptic_pi`), a singular point, both slices hold for
  `adsTimelikeCausality` under `VertexStaticChartIso`.

## Hypothesis checklist

| the target (roadmap, N39 § 2) | here |
|---|---|
| (1) `WeaklyLocallyCompactSpace (SphHemiCone α)` | ✓ every `α > 0` (an instance; locally compact too) |
| (2) the static chart at the vertex, « for every time-like circle and every `Δ` », vertex in the source, `ChartIso` from every Causality of record | ✓ `VertexStaticChartIso`, verbatim; the vertex is `Susp.O ⊆ e.source`; reduced to the line-point agreement (`LineStaticAgreement`); proved: `GX.vertexStaticChartIso` |
| (3) both slices at every singular point of a particle structure at κ = −1, every Causality of record | ✓ under (2), outright in `GX.Lorentz.VertexStaticChart`; every `A : SingularKStructure (−1) M` with `A.IsParticleStructure`, no Hausdorff or countability hypothesis |
| « Hence `NoCorrSlice causalExtensionTargets past true` for both `past` » | ✓ under (2), outright in `GX.Lorentz.VertexStaticChart`; and the `line = false` form (every point), for every class of particle structures |
| instance: the vertex of the elliptic model of cone angle `π`, `adsTimelikeCausality` | ✓ under (2), outright in `GX.Lorentz.VertexStaticChart` |

## SCOPE (disclosed)

* **(a) The hypothesis is discharged in `GX.Lorentz.VertexStaticChart`** (`GX.vertexStaticChartIso`,
  T-bbs-s6-line-time; DEC-213, a factorisation): `GX.lineStaticAgreement` from
  `…PushAngle.exists_isoNear_line`; the unconditional forms of § 3–5 are there
  (`coneSliceFutureAt_particle`, `coneSlicePastAt_particle`, `noCorrSliceLine_causalExtensionTargets`,
  `noCorrSliceAll_causalExtensionTargets`, `exists_vertexStaticChart_instance`). This file keeps the
  hypothesis as an argument.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through `GX.Lorentz.LineStaticCausal` and `GX.Lorentz.NoCorresponding`.
-/

noncomputable section

open Set Filter Topology Metric NNReal

universe u

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. `H_α` is locally compact -/

namespace SphHemiCone

variable {α : ℝ} [Fact (0 < α)]

/-- **`H_α` is weakly locally compact**: a point at distance `r < π/2` from the apex lies in the
open ball of radius `R = (r + π/2)/2`, inside the compact closed ball of radius `R`
(`isCompact_closedBall_apex`). -/
instance instWeaklyLocallyCompactSpace : WeaklyLocallyCompactSpace (SphHemiCone α) where
  exists_compact_mem_nhds x := by
    have hx := rad_lt x
    refine ⟨closedBall apex ((rad x + Real.pi / 2) / 2), isCompact_closedBall_apex (by linarith),
      mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall⟩
    rw [mem_ball, dist_comm]
    show rad x < _
    linarith

/-- **`H_α` is locally compact** (a weakly locally compact metric space). -/
theorem locallyCompactSpace : LocallyCompactSpace (SphHemiCone α) := inferInstance

end SphHemiCone

/-! ## 2. The static chart at the vertex, as a named hypothesis -/

/-- **The static chart at the vertex** (N39 § 2, the last clause of the scaffold's
`…PushAngle.exists_lineStaticChartIso`): for every time-like `(Γ_p, ℓ(p))`-circle `C` and every
`Δ : C.DevData`, an open partial homeomorphism `e` of `e(𝔢(L))` into `ℝ × H_α`,
`α = C.coneAngle`, whose source contains the vertex `Susp.O`, and which is a `Causal.ChartIso`
from every Causality extending the precausality of record of `Δ.liftedSusp.kSuspStructure (−1)`
onto `Causal.staticCausality H_α`. (`α > 0` by `coneAngle_pos_of_timelike`.) -/
def VertexStaticChartIso : Prop :=
  ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0),
    haveI : Fact (0 < C.coneAngle) := ⟨C.coneAngle_pos_of_timelike hp⟩
    ∃ e : OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone C.coneAngle),
      (Susp.O : Set (Susp (BiSusp L))) ⊆ e.source ∧
      ∀ C' : Causal.Causality (Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle)) e

/-- **The line-point agreement of the static chart** (a special case (singular points only) of
`…PushAngle.exists_isoNear_line`, N39 § 1, for every circle): for every angle data `A` of a
`(Γ_p, ℓ(p))`-circle and every radius at which the static chart `A.lineStaticChart h hT` is
defined, every singular point `y` of the ball has an open neighbourhood `O` in the chart source on
which the chart is an `E0.IsoNear` from every Causality of record onto `staticCausality H_α`. -/
def LineStaticAgreement : Prop :=
  ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData) (A : Δ.PushAngle)
    [Fact (0 < C.coneAngle)] (ε : ℝ≥0) (h : Topology.IsQuotientMap (A.lineCylMap ε))
    (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1) (C' : Causal.Causality (Susp (BiSusp L))),
    C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
    ∀ y ∈ (Susp.ball ε : Set (Susp (BiSusp L))), y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing →
    ∃ O : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ O ∧
      O ≤ Causal.chartSource (A.lineStaticChart h hT) ∧
      E0.IsoNear C' (Causal.staticCausality (SphHemiCone C.coneAngle)) (A.lineStaticChart h hT) O

/-- **The named hypothesis reduces to the line-point agreement**: the static chart
`lineStaticChart` at the radius of `exists_lineStatic_radius'` has the vertex in its source (the
ball), agrees at the regular points (`exists_isoNear_reg`) and, by `LineStaticAgreement`, at the
line points; `E0.chartIso_of_isoNear` assembles a `ChartIso`. -/
theorem vertexStaticChartIso_of_lineStaticAgreement (hL : LineStaticAgreement) :
    VertexStaticChartIso := by
  intro L _ C Δ hp
  haveI : Fact (0 < C.coneAngle) := ⟨C.coneAngle_pos_of_timelike hp⟩
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, -⟩ := hgood ε₀ le_rfl
  refine ⟨A.lineStaticChart h hT, Susp.O_subset_ball hε₀, fun C' hC' => ?_⟩
  have hmin : ∀ W : TopologicalSpace.Opens (Susp (BiSusp L)), C'.AbsolutelyMinimalOn W :=
    fun W => ((SingularChartStructure.causallyArcConnected hC').mono le_top).absolutelyMinimalOn
  have hminD : ∀ W : TopologicalSpace.Opens (ℝ × SphHemiCone C.coneAngle),
      (Causal.staticCausality (SphHemiCone C.coneAngle)).AbsolutelyMinimalOn W :=
    fun W => (Causal.staticCausality.causallyArcConnected.mono le_top).absolutelyMinimalOn
  refine E0.chartIso_of_isoNear hmin hminD fun y hy => ?_
  by_cases hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · exact hL L C Δ A ε₀ h hT C' hC' y hy hys
  · exact A.exists_isoNear_reg h hT hC' hy hys

/-! ## 3. The cone slices at a singular point of a particle structure -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M}

/-- **The cone slice at a singular point** (`s = ±1`; κ = −1, `A` a particle structure, every
Causality `C` extending `A.precausality`, under `VertexStaticChartIso`): `IsParticleStructure`
reads `y` at the vertex of a time-like `e(𝔢(L))` through an isomorphism `φ`; `φ` is a chart
isomorphism onto any Causality of record of the model (`IsIso.chartIso`, with
`adsTimelikeCausality`), composed with the static chart at the vertex (`E0.chartIso_trans`), and
the static cone slice of `ℝ × H_α` (`staticCausality_coneSlice`) transfers
(`coneSlice_of_chartIso`). -/
theorem coneSlice_of_mem_sing (hV : VertexStaticChartIso) (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {y : M} (hy : y ∈ A.sing) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (O : TopologicalSpace.Opens M) (hyO : y ∈ O) :
    ∃ K : Set M, K ⊆ O ∧
      (∀ z ∈ K, z ≠ y ∧ (s = 1 → C.le O z y) ∧ (s = -1 → C.le O y z)) ∧
      ∀ V : Set M, IsOpen V → K ⊆ V →
        ∃ (N : TopologicalSpace.Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧
          C.IsCauchySurfaceOn N Γ := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hyφ, hφO, hφ⟩, hp⟩ := hA y hy
  have hp' : Causal.Flat.minkQ (C₀.pt : 𝕄) < 0 := hp
  haveI : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  obtain ⟨e, hOe, he⟩ := hV L C₀ Δ hp'
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  set D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL
  have hφD : Causal.ChartIso C D φ := hφ.chartIso hC rfl
  have hΦ := E0.chartIso_trans hφD (he D rfl)
  have hyΦ : y ∈ (φ.trans e).source := ⟨hyφ, hOe hφO⟩
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_chartIso hΦ hyΦ (s := s)
    (fun O' hO' => staticCausality_coneSlice hs _ O' hO') O hyO
  exact ⟨K, hKO, fun z hz => (hKrel z hz).2, hKV⟩

/-- **The future cone slice at a singular point** of a particle structure (under
`VertexStaticChartIso`). -/
theorem coneSliceFutureAt_of_mem_sing (hV : VertexStaticChartIso) (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {y : M} (hy : y ∈ A.sing) :
    ConeSliceFutureAt C y := by
  intro O hyO
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_mem_sing hV hA hC hy (Or.inl rfl) O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).1, (hKrel z hz).2.1 rfl⟩, hKV⟩

/-- **The past cone slice at a singular point** of a particle structure (under
`VertexStaticChartIso`). -/
theorem coneSlicePastAt_of_mem_sing (hV : VertexStaticChartIso) (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {y : M} (hy : y ∈ A.sing) :
    ConeSlicePastAt C y := by
  intro O hyO
  obtain ⟨K, hKO, hKrel, hKV⟩ := coneSlice_of_mem_sing hV hA hC hy (Or.inr rfl) O hyO
  exact ⟨K, hKO, fun z hz => ⟨(hKrel z hz).1, (hKrel z hz).2.2 rfl⟩, hKV⟩

/-- **The future cone slice at every point of a particle structure** (regular points:
`coneSliceFutureAt_of_notMem_sing`; singular points: under `VertexStaticChartIso`). -/
theorem coneSliceFutureAt_of_isParticleStructure (hV : VertexStaticChartIso)
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (y : M) :
    ConeSliceFutureAt C y := by
  by_cases hy : y ∈ A.sing
  · exact coneSliceFutureAt_of_mem_sing hV hA hC hy
  · exact coneSliceFutureAt_of_notMem_sing hC hy

/-- **The past cone slice at every point of a particle structure**. -/
theorem coneSlicePastAt_of_isParticleStructure (hV : VertexStaticChartIso)
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (y : M) :
    ConeSlicePastAt C y := by
  by_cases hy : y ∈ A.sing
  · exact coneSlicePastAt_of_mem_sing hV hA hC hy
  · exact coneSlicePastAt_of_notMem_sing hC hy

/-! ## 4. The slice field of the interface -/

variable {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
  Causal.Causality N → Prop}

/-- **(B4) at every point, for every class of particle structures** (`NoCorrSlice P past false`,
both `past`), under `VertexStaticChartIso`. -/
theorem noCorrSlice_all (hV : VertexStaticChartIso)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → B.IsParticleStructure) (past : Bool) :
    NoCorrSlice P past false := by
  intro N _ B D hD hDB y _
  cases past
  · exact coneSliceFutureAt_of_isParticleStructure hV (hP N B D hD) hDB y
  · exact coneSlicePastAt_of_isParticleStructure hV (hP N B D hD) hDB y

/-- **(B4) at line points, for every class of particle structures** (`NoCorrSlice P past true`,
both `past`), under `VertexStaticChartIso`. -/
theorem noCorrSlice_line (hV : VertexStaticChartIso)
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → B.IsParticleStructure) (past : Bool) :
    NoCorrSlice P past true := by
  intro N _ B D hD hDB y _
  exact noCorrSlice_all hV hP past N B D hD hDB y (by simp)

/-- **(B4) at line points for DEC-279's class** (N39 § 2: « `NoCorrSlice causalExtensionTargets
past true` for both `past` »), under `VertexStaticChartIso`. -/
theorem noCorrSlice_causalExtensionTargets_line (hV : VertexStaticChartIso) (past : Bool) :
    NoCorrSlice causalExtensionTargets.{u} past true :=
  noCorrSlice_line hV (fun _ _ _ _ h => h.1.2.2) past

/-- **(B4) at every point for DEC-279's class**, the slice field of `NoCorrInterface`, under
`VertexStaticChartIso`. -/
theorem noCorrSlice_causalExtensionTargets (hV : VertexStaticChartIso) (past : Bool) :
    NoCorrSlice causalExtensionTargets.{u} past false :=
  noCorrSlice_all hV (fun _ _ _ _ h => h.1.2.2) past

end SingularChartStructure

/-! ## 5. Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle). Its model
`e(𝔢(L))` at κ = −1 is a particle structure; at its vertex `singLine L 0`, a singular point,
both cone slices hold for the Causality of record `adsTimelikeCausality`, under
`VertexStaticChartIso`. -/
theorem exists_coneSliceLine_instance (hV : VertexStaticChartIso) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure ∧
      ∃ (C' : Causal.Causality (Susp (BiSusp L))) (y : Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
        y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ConeSliceFutureAt C' y ∧ ConeSlicePastAt C' y := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  haveI := C.nonempty
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp⟩
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure := Δ.isParticleStructure (-1) hp
  have hys : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq (-1)]; exact ⟨0, rfl⟩
  have hC' : ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL).toPrecausality =
      (Δ.liftedSusp.kSuspStructure (-1)).precausality := rfl
  exact ⟨L, inferInstance, C, Δ, hθ, hA,
    (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL, singLine L 0, hC', hys,
    SingularChartStructure.coneSliceFutureAt_of_mem_sing hV hA hC' hys,
    SingularChartStructure.coneSlicePastAt_of_mem_sing hV hA hC' hys⟩

end GX
