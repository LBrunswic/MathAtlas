import GX.Lorentz.LineStaticCausalLine
import GX.Lorentz.ConeSliceLine

/-!
# BBS § 6, the static chart at the vertex of a time-like line, proved: the named hypothesis of `GX.Lorentz.ConeSliceLine` holds, so the cone slices hold at every point of a particle structure and `NoCorrSlice causalExtensionTargets past true` holds for both `past`, with no hypothesis

Target `T-bbs-s6-line-time` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no `\label`, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N39 § 1–2; DEC-213: the static chart at the
vertex was a named hypothesis of `T-bbs-s6-cone-slice-line`, a factorisation discharged here).
Imports `GX.Lorentz.LineStaticCausalLine` (0 `sorry`) and the strict
`GX.Lorentz.ConeSliceLine`. **0 `sorry`**, standard axioms only.

> line-time discharges the hypothesis. (N39 § 2)
>
> Hence `NoCorrSlice causalExtensionTargets past true` for both `past`. (N39 § 2)

## Main declarations

* `GX.lineStaticAgreement` — `GX.LineStaticAgreement` (the line-point agreement of the static
  chart, for every circle, angle data and admissible radius), from
  `…PushAngle.exists_isoNear_line`.
* `GX.vertexStaticChartIso` — **`GX.VertexStaticChartIso`**, by
  `vertexStaticChartIso_of_lineStaticAgreement`.
* `GX.SingularChartStructure.coneSliceFutureAt_particle`, `…coneSlicePastAt_particle` — both cone
  slices at every point of a particle structure at κ = −1, for every Causality of record.
* `GX.SingularChartStructure.noCorrSliceLine_causalExtensionTargets` (`NoCorrSlice
  causalExtensionTargets past true`, both `past`) and
  `…noCorrSliceAll_causalExtensionTargets` (`… past false`, the slice field of `NoCorrInterface`).
* **Instance** — `GX.exists_vertexStaticChart_instance`: at the vertex of the elliptic model of
  cone angle `π`, a singular point, both slices hold for `adsTimelikeCausality`, outright.

## Hypothesis checklist

| the target | here |
|---|---|
| `VertexStaticChartIso` proved outright | ✓ `vertexStaticChartIso` |
| `LineStaticAgreement` proved outright | ✓ `lineStaticAgreement` (no arc condition: it follows from `|T| < 1`) |
| `NoCorrSlice causalExtensionTargets past true`, both `past`, no hypothesis | ✓ and `past false` |

## SCOPE (disclosed)

* None for the statements above. (K) and (A3) of `NoCorrInterface` are other targets'.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

universe u

namespace GX

/-- **The line-point agreement of the static chart holds** (`GX.LineStaticAgreement`, N39 § 1):
the scaffold's `…PushAngle.exists_isoNear_line`, at every point of the ball. -/
theorem lineStaticAgreement : LineStaticAgreement :=
  fun _ _ _ _ A _ _ h hT _ hC' _ hy _ => A.exists_isoNear_line h hT hC' hy

/-- **The static chart at the vertex** (`GX.VertexStaticChartIso`, N39 § 2): for every time-like
`(Γ_p, ℓ(p))`-circle and every `Δ`, an open partial homeomorphism with the vertex in its source,
a `Causal.ChartIso` from every Causality of record onto `staticCausality H_α`. -/
theorem vertexStaticChartIso : VertexStaticChartIso :=
  vertexStaticChartIso_of_lineStaticAgreement lineStaticAgreement

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M}

/-- **The future cone slice at every point of a particle structure**, κ = −1, every Causality of
record, outright. -/
theorem coneSliceFutureAt_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (y : M) : ConeSliceFutureAt C y :=
  coneSliceFutureAt_of_isParticleStructure vertexStaticChartIso hA hC y

/-- **The past cone slice at every point of a particle structure**, outright. -/
theorem coneSlicePastAt_particle (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (y : M) : ConeSlicePastAt C y :=
  coneSlicePastAt_of_isParticleStructure vertexStaticChartIso hA hC y

/-- **(B4) at line points for DEC-279's class**, outright (N39 § 2: « `NoCorrSlice
causalExtensionTargets past true` for both `past` »). -/
theorem noCorrSliceLine_causalExtensionTargets (past : Bool) :
    NoCorrSlice causalExtensionTargets.{u} past true :=
  noCorrSlice_causalExtensionTargets_line vertexStaticChartIso past

/-- **(B4) at every point for DEC-279's class**, the slice field of `NoCorrInterface`, outright. -/
theorem noCorrSliceAll_causalExtensionTargets (past : Bool) :
    NoCorrSlice causalExtensionTargets.{u} past false :=
  noCorrSlice_causalExtensionTargets vertexStaticChartIso past

end SingularChartStructure

/-- **Instance**: the elliptic circle of cone angle `π`; at the vertex of its model at κ = −1, a
singular point of a particle structure, both cone slices hold for the Causality of record
`adsTimelikeCausality`, with no hypothesis. -/
theorem exists_vertexStaticChart_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure ∧
      ∃ (C' : Causal.Causality (Susp (BiSusp L))) (y : Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
        y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ConeSliceFutureAt C' y ∧ ConeSlicePastAt C' y :=
  exists_coneSliceLine_instance vertexStaticChartIso

end GX
