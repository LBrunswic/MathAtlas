import GX.BBS.LineAtlas
import Causal.LineDevelopment

/-!
# BBS § 6, research: the singular set of a particle structure at `κ = −1` carries a translation atlas (bridge to `Causal.LineDevelopment`)

Target `T-bbs-s6-line-atlas` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N32 § 1; DEC-213, DEC-214). The bridge half of
the target: it lives under `Lorentz/` because DEC-33's gate (`scripts/causal_import_gate.py`)
allows `import Causal.*` only under `GX/{BTZ,Lorentz}` and their scaffold counterparts. Imports
`GX.BBS.LineAtlas` (the BBS-side charts, to graduate as `GX.BBS.LineAtlas`) and the strict
`Causal.LineDevelopment` (lean-gx's `Causal` pin). **0 `sorry`**.

> Prove `Causal.LineDevelopment.IsTranslationAtlas A.sing V τ σ J` (the target's title)

## Main declarations

* `GX.TimelikeLineChart.isTranslationAtlas`: **any** family of time-like line charts of a singular
  `(−1)`-structure whose domains cover `A.sing` is a translation atlas of `A.sing` (the inclusive
  form: the charts need not be centred, nor indexed by the singular set).
* `GX.SingularChartStructure.IsParticleStructure.isTranslationAtlas`: the target's statement, with
  `ι = A.sing`, `V x = φ_x.source`, `τ x = lineCoord ∘ φ_x`,
  `J x = θ_{p_x} '' {s | singLine L_x s ∈ φ_x.target}`, `σ x = φ_x⁻¹ ∘ singLine L_x ∘ θ⁻¹`, the
  `(L_x, C_x, Δ_x, φ_x)` the chosen vertex reading (`IsParticleStructure.lineChart`).
* `GX.SingularChartStructure.IsParticleStructure.exists_lineDevelopment`: in a Hausdorff `M`,
  through every singular point a development of its component of `A.sing`
  (`Causal.LineDevelopment.exists_development`, `A.sing` closed).
* **Instance**: `GX.GammaLinkCircle.DevData.isTranslationAtlas_lineChartRefl`, the one-chart atlas
  of `e(𝔢(L))` at a time-like `L` (`S = range (singLine L)`, `V = univ`, `J = ]−π, π[`), and
  `GX.exists_isTranslationAtlas_particle`: the particle structure `e(𝔢(L))` of
  `exists_timelike_line_futpast` with its atlas of chosen vertex readings.

## Hypothesis checklist

| target | here |
|---|---|
| `A : SingularKStructure (−1) M`, `hA : A.IsParticleStructure` | ✓ carried; `isTranslationAtlas` needs only charts covering `A.sing` |
| the ten fields of `IsTranslationAtlas` | ✓ all, from `GX.BBS.LineAtlas` |
| exports `J x ⊆ ]−π, π[`, `θ ∘ θ⁻¹ = id` on `J x`, `σ x = φ_x⁻¹ ∘ singLine L_x ∘ θ⁻¹` | ✓ `TimelikeLineChart.J_subset_Ioo`, `.lineTheta_lineThetaInv_of_mem_J`, `.σ_eq` |

## SCOPE (disclosed)

* **The chronal clause and the assembly** (`exists_chronal_line` on `S = A.sing`) are
  T-bbs-s6-line-chronal and T-bbs-s6-line-inextensible.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
`Causal` pin `51cbb004`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

section Atlas

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **A family of time-like line charts covering the singular set is a translation atlas of it.** -/
theorem TimelikeLineChart.isTranslationAtlas {ι : Type*} (R : ι → TimelikeLineChart A)
    (hcov : ∀ x ∈ A.sing, ∃ i, x ∈ (R i).V) :
    Causal.LineDevelopment.IsTranslationAtlas A.sing (fun i => (R i).V) (fun i => (R i).τ)
      (fun i => (R i).σ) (fun i => (R i).J) where
  isOpen_V i := (R i).isOpen_V
  isOpen_J i := (R i).isOpen_J
  continuousOn_τ i := (R i).continuousOn_τ
  continuousOn_σ i := (R i).continuousOn_σ
  mapsTo_τ i := (R i).mapsTo_τ
  mapsTo_σ i := (R i).mapsTo_σ
  σ_τ i := (R i).σ_τ
  τ_σ i := (R i).τ_σ
  cover := hcov
  trans i j := (R i).exists_τ_add (R j)

namespace SingularChartStructure.IsParticleStructure

/-- **The target**: the singular set of a particle structure at `κ = −1` carries the translation
atlas of its chosen vertex readings, indexed by `A.sing`. -/
theorem isTranslationAtlas (hA : A.IsParticleStructure) :
    Causal.LineDevelopment.IsTranslationAtlas A.sing (fun x : A.sing => (hA.lineChart x).V)
      (fun x => (hA.lineChart x).τ) (fun x => (hA.lineChart x).σ)
      (fun x => (hA.lineChart x).J) :=
  TimelikeLineChart.isTranslationAtlas hA.lineChart fun x hx => ⟨⟨x, hx⟩, hA.mem_lineChart_V ⟨x, hx⟩⟩

/-- **A development through every singular point** of a Hausdorff particle structure at `κ = −1`
(`Causal.LineDevelopment.exists_development`). -/
theorem exists_lineDevelopment [T2Space M] (hA : A.IsParticleStructure) {p : M} (hp : p ∈ A.sing) :
    ∃ γ : ℝ → M, Causal.LineDevelopment.IsLineDevelopment A.sing
      (fun x : A.sing => (hA.lineChart x).V) (fun x => (hA.lineChart x).σ)
      (fun x => (hA.lineChart x).J) p γ :=
  Causal.LineDevelopment.exists_development A.isClosed_sing hA.isTranslationAtlas hp

end SingularChartStructure.IsParticleStructure

end Atlas

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **Instance**: the identity chart of `e(𝔢(L))`, `L` time-like, is a one-chart translation atlas of
its singular line. -/
theorem GammaLinkCircle.DevData.isTranslationAtlas_lineChartRefl
    (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    Causal.LineDevelopment.IsTranslationAtlas (Δ.liftedSusp.kSuspStructure (-1)).sing
      (fun _ : Unit => (Δ.lineChartRefl hp).V) (fun _ => (Δ.lineChartRefl hp).τ)
      (fun _ => (Δ.lineChartRefl hp).σ) (fun _ => (Δ.lineChartRefl hp).J) :=
  TimelikeLineChart.isTranslationAtlas (fun _ => Δ.lineChartRefl hp) fun _ _ => ⟨(), mem_univ _⟩

/-- **Instance of the target**: a time-like `L` whose model `e(𝔢(L))` is a particle structure, with
singular set the line, and the translation atlas of its chosen vertex readings. -/
theorem exists_isTranslationAtlas_particle :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      haveI : Nonempty L := C.nonempty
      (Δ.liftedSusp.kSuspStructure (-1)).sing = range (singLine L) ∧
      Causal.LineDevelopment.IsTranslationAtlas (Δ.liftedSusp.kSuspStructure (-1)).sing
        (fun x : (Δ.liftedSusp.kSuspStructure (-1)).sing => (hA.lineChart x).V)
        (fun x => (hA.lineChart x).τ) (fun x => (hA.lineChart x).σ)
        (fun x => (hA.lineChart x).J) := by
  obtain ⟨L, _, C, Δ, hp, hA, hS, -⟩ := exists_timelike_lineChart
  exact ⟨L, inferInstance, C, Δ, hA, hS, hA.isTranslationAtlas⟩

end Instances

end GX
