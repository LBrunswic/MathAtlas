import GX.BBS.LineProperTime
import GX.BBS.ParticleStructure

/-!
# BBS § 6, research: the translation charts of the singular set of a particle structure at `κ = −1`

Target `T-bbs-s6-line-atlas` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label, so
nothing is marked; route `papers/bbs/NOTES-3+1.md` N32 § 1, N31 § 1; DEC-213 (widened: `θ⁻¹` is a
definitional choice), DEC-214). On `T-bbs-s6-line-proper-time` (`exists_lineCoord_add`) and
`T-bbs-s6-particle-structure` (`IsParticleStructure`). Imports the strict `GX.BBS.LineProperTime`
and `GX.BBS.ParticleStructure` only (DEC-33: no `Causal.*` import; the assembly into
`Causal.LineDevelopment.IsTranslationAtlas` is the bridge
`GX.Lorentz.LineAtlasBridge`). **0 `sorry`**.

> for `A : SingularKStructure (−1) M` with `hA : A.IsParticleStructure`, choose for each
> `x ∈ A.sing` a vertex reading `(L_x, C_x, Δ_x, φ_x)` (`IsSingLinePointVia x Δ_x`, `Q(p_x) < 0`)
> and put `V x = φ_x.source`, `τ x y = C_x.lineCoord (φ_x y)`,
> `J x = lineTheta p_x '' {s | singLine L_x s ∈ φ_x.target}`,
> `σ x u = φ_x.symm (singLine L_x (θ⁻¹ u))`, `θ⁻¹` an explicit inverse of `lineTheta p_x` on
> `]−π, π[` (`u ↦ 2 tan(ε_p u / 2) / √(−Q(p))`, continuous there) (the target's title)

## Main declarations

* `GX.lineThetaInv P u = 2 tan(ε_P u / 2) / √(−Q(P))`, the inverse of `θ_P` on `]−π, π[`
  (`GX.lineThetaInv_lineTheta`, `GX.lineTheta_lineThetaInv`, `GX.continuousOn_lineThetaInv`).
* `GX.TimelikeLineChart A`: an isomorphism `φ` of singular `(−1)`-structures from an open set of
  `M` onto an open set of `e(𝔢(L))`, `L` time-like (`Q(p) < 0`), **not necessarily centred** (the
  generalisation, DEC-214 spirit: the vertex condition serves only the covering). Its line chart:
  `V`, `τ`, `J`, `σ` exactly as in the target, and the ten fields of a translation atlas as
  separate lemmas: `isOpen_V`, `isOpen_J`, `continuousOn_τ`, `continuousOn_σ`, `mapsTo_τ`,
  `mapsTo_σ`, `σ_τ`, `τ_σ`, and the transition `exists_τ_add` (from `exists_lineCoord_add`
  applied to `φ.symm ≫ φ'` at `φ x`, pulled back along `φ`).
* The exports for the assembly: `J_subset_Ioo` (`J ⊆ ]−π, π[`), `lineTheta_lineThetaInv_of_mem_J`,
  `σ_eq` (`σ = φ.symm ∘ singLine L ∘ θ⁻¹`, `rfl`), `σ_lineTheta`, `τ_eq`, `singLine_pageA`.
* `GX.SingularChartStructure.IsParticleStructure.lineChart`: the chosen vertex reading at each
  `x ∈ A.sing` as a `TimelikeLineChart`, with `x ∈ V x` (`mem_lineChart_V`) and `φ_x x` the vertex
  (`lineChart_vertex`).
* **Instance**: `GX.GammaLinkCircle.DevData.lineChartRefl`, the identity chart of `e(𝔢(L))` at a
  time-like `L`, with `V = univ`, `J = ]−π, π[` (`lineChartRefl_J`), `τ = lineCoord`; and the
  particle structure `e(𝔢(L))` of `exists_timelike_line_futpast` (`exists_timelike_lineChart`).

## Hypothesis checklist

| target | here |
|---|---|
| `A : SingularKStructure (−1) M`, `hA : A.IsParticleStructure` | ✓ for `lineChart`; the charts' lemmas need only one isomorphism with `Q(p) < 0` |
| « choose for each `x ∈ A.sing` a vertex reading » | ✓ `IsParticleStructure.lineChart` (`Classical.choice`) |
| `θ⁻¹ u = 2 tan(ε_p u / 2) / √(−Q(p))`, continuous on `]−π, π[` | ✓ `lineThetaInv`, `continuousOn_lineThetaInv` |
| `J x` open | ✓ `isOpen_J` (`continuous_singLine`, `isOpenEmbedding_lineTheta`) |
| `A.sing ∩ V x` onto `range (singLine L_x) ∩ φ_x.target` | ✓ `mapsTo_τ`, `mapsTo_σ`, `σ_τ`, `τ_σ` |
| `trans` from `exists_lineCoord_add` | ✓ `exists_τ_add`, for any two charts (centred or not) |
| exports `J ⊆ ]−π, π[`, `θ ∘ θ⁻¹ = id` on `J`, `σ = φ⁻¹ ∘ singLine ∘ θ⁻¹` | ✓ |

## SCOPE (disclosed)

* **No `Causal.*` here.** `Causal.LineDevelopment.IsTranslationAtlas` is assembled from these
  lemmas in `GX.Lorentz.LineAtlasBridge` (DEC-33's gate allows `import Causal.*` only
  under `GX/{BTZ,Lorentz}` and their scaffold counterparts).
* **The chronal clause** (each `σ x` a chronal curve over every segment of `J x`) is
  T-bbs-s6-line-chronal; nothing is shared with it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The inverse of the proper time -/

section ThetaInv

/-- **The inverse of the proper time** `θ_P` on `]−π, π[` (DEC-213, a definitional choice):
`θ⁻¹_P(u) = 2 tan(ε_P u / 2) / √(−Q(P))`. -/
def lineThetaInv (P : 𝕄) (u : ℝ) : ℝ :=
  2 * Real.tan (timeSign P * u / 2) / √(-Causal.Flat.minkQ P)

theorem lineThetaInv_lineTheta {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) (s : ℝ) :
    lineThetaInv P (lineTheta P s) = s := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  have hr : 0 < √(-Causal.Flat.minkQ P) := Real.sqrt_pos.2 hq
  have he := timeSign_mul_self P
  unfold lineThetaInv lineTheta
  rw [show timeSign P * (timeSign P * (2 * Real.arctan (s * √(-Causal.Flat.minkQ P) / 2))) / 2 =
      Real.arctan (s * √(-Causal.Flat.minkQ P) / 2) by
    linear_combination (Real.arctan (s * √(-Causal.Flat.minkQ P) / 2)) * he, Real.tan_arctan]
  field_simp

theorem lineTheta_lineThetaInv {P : 𝕄} (hP : Causal.Flat.minkQ P < 0) {u : ℝ}
    (hu : u ∈ Ioo (-Real.pi) Real.pi) : lineTheta P (lineThetaInv P u) = u := by
  have hq : 0 < -Causal.Flat.minkQ P := by linarith
  set r := √(-Causal.Flat.minkQ P) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have he := timeSign_mul_self P
  have hx : -(Real.pi / 2) < timeSign P * u / 2 ∧ timeSign P * u / 2 < Real.pi / 2 := by
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> constructor <;> linarith [hu.1, hu.2]
  unfold lineThetaInv lineTheta
  rw [← hrdef, show 2 * Real.tan (timeSign P * u / 2) / r * r / 2 = Real.tan (timeSign P * u / 2)
    by field_simp, Real.arctan_tan hx.1 hx.2]
  linear_combination u * he

theorem continuousOn_lineThetaInv (P : 𝕄) :
    ContinuousOn (lineThetaInv P) (Ioo (-Real.pi) Real.pi) := by
  have hm : MapsTo (fun u => timeSign P * u / 2) (Ioo (-Real.pi) Real.pi)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro u hu
    rw [mem_Ioo] at hu ⊢
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> constructor <;> linarith [hu.1, hu.2]
  have h : ContinuousOn (fun u => Real.tan (timeSign P * u / 2)) (Ioo (-Real.pi) Real.pi) :=
    Real.continuousOn_tan_Ioo.comp (by fun_prop : Continuous fun u => timeSign P * u / 2).continuousOn hm
  exact (continuousOn_const.mul h).div_const _

end ThetaInv

/-! ## 2. Time-like line charts -/

section Chart

variable {M : Type*} [TopologicalSpace M]

/-- **A time-like line chart of `A`**: an isomorphism of singular `(−1)`-structures `φ` from an
open set of `M` onto an open set of `e(𝔢(L))`, `L` time-like (`Q(p) < 0`). A vertex reading
(`IsSingLinePointVia`) with `Q(p) < 0` is one; the chart need not be centred. -/
structure TimelikeLineChart (A : SingularKStructure (-1) M) where
  /-- the link circle -/
  L : Type
  /-- its topology -/
  [top : TopologicalSpace L]
  /-- the `(Γ_p, ℓ(p))`-circle -/
  C : GammaLinkCircle L
  /-- its developing data -/
  Δ : C.DevData
  /-- the chart -/
  φ : OpenPartialHomeomorph M (Susp (BiSusp L))
  /-- `φ` is an isomorphism of singular `(−1)`-structures -/
  iso : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ
  /-- `p` is time-like -/
  timelike : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0

attribute [instance] TimelikeLineChart.top

namespace TimelikeLineChart

variable {A : SingularKStructure (-1) M} (R : TimelikeLineChart A)

instance : Nonempty R.L := R.C.nonempty

/-- `p`, the point of `HS²` of the chart, in `ℝ^{1,2}`. -/
abbrev pt : 𝕄 := ((R.C.pt : HS 2) : 𝕄)

/-- The domain `V = φ.source`. -/
def V : Set M := R.φ.source

/-- The line coordinate `τ = lineCoord ∘ φ`. -/
def τ (y : M) : ℝ := R.C.lineCoord (R.φ y)

/-- The parameter interval `J = θ_p '' {s | singLine L s ∈ φ.target}`. -/
def J : Set ℝ := lineTheta R.pt '' {s | singLine R.L s ∈ R.φ.target}

/-- The inverse chart `σ = φ⁻¹ ∘ singLine L ∘ θ⁻¹`. -/
def σ (u : ℝ) : M := R.φ.symm (singLine R.L (lineThetaInv R.pt u))

theorem σ_eq : R.σ = R.φ.symm ∘ singLine R.L ∘ lineThetaInv R.pt := rfl

theorem isOpen_V : IsOpen R.V := R.φ.open_source

/-- A singular point of the domain is sent onto the line, at parameter `pageA (φ y)`. -/
theorem singLine_pageA {y : M} (hy : y ∈ R.V) (hys : y ∈ A.sing) :
    singLine R.L (pageA (R.φ y)) = R.φ y :=
  R.Δ.singLine_pageA_of_mem_sing (-1) ((R.iso.1 y hy).2 hys)

/-- `τ` in the parameter of the line: `τ y = θ_p (pageA (φ y))`. -/
theorem τ_eq (y : M) : R.τ y = lineTheta R.pt (pageA (R.φ y)) := rfl

theorem σ_lineTheta (s : ℝ) : R.σ (lineTheta R.pt s) = R.φ.symm (singLine R.L s) := by
  rw [σ, lineThetaInv_lineTheta R.timelike]

theorem isOpen_J : IsOpen R.J := by
  exact (isOpenEmbedding_lineTheta R.timelike).isOpenMap _
    (R.φ.open_target.preimage (continuous_singLine R.L))

theorem J_subset_Ioo : R.J ⊆ Ioo (-Real.pi) Real.pi := by
  rintro _ ⟨s, -, rfl⟩
  exact lineTheta_mem_Ioo _ s

theorem lineTheta_lineThetaInv_of_mem_J {u : ℝ} (hu : u ∈ R.J) :
    lineTheta R.pt (lineThetaInv R.pt u) = u :=
  lineTheta_lineThetaInv R.timelike (R.J_subset_Ioo hu)

theorem continuousOn_τ : ContinuousOn R.τ (A.sing ∩ R.V) := by
  exact R.C.continuous_lineCoord.comp_continuousOn (R.φ.continuousOn.mono inter_subset_right)

theorem continuousOn_σ : ContinuousOn R.σ R.J := by
  refine R.φ.continuousOn_symm.comp ((continuous_singLine R.L).comp_continuousOn
    ((continuousOn_lineThetaInv R.pt).mono R.J_subset_Ioo)) ?_
  rintro _ ⟨s, hs, rfl⟩
  show singLine R.L (lineThetaInv R.pt (lineTheta R.pt s)) ∈ R.φ.target
  rw [lineThetaInv_lineTheta R.timelike]
  exact hs

theorem mapsTo_τ : MapsTo R.τ (A.sing ∩ R.V) R.J := by
  rintro y ⟨hys, hy⟩
  refine ⟨pageA (R.φ y), ?_, rfl⟩
  show singLine R.L (pageA (R.φ y)) ∈ R.φ.target
  rw [R.singLine_pageA hy hys]
  exact R.φ.map_source hy

theorem mapsTo_σ : MapsTo R.σ R.J (A.sing ∩ R.V) := by
  rintro _ ⟨s, hs, rfl⟩
  rw [R.σ_lineTheta]
  have hsrc : R.φ.symm (singLine R.L s) ∈ R.φ.source := R.φ.map_target hs
  refine ⟨(R.iso.1 _ hsrc).1 ?_, hsrc⟩
  rw [R.φ.right_inv hs, R.Δ.kSuspStructure_sing_eq]
  exact mem_range_self s

theorem σ_τ : ∀ x ∈ A.sing ∩ R.V, R.σ (R.τ x) = x := by
  rintro y ⟨hys, hy⟩
  show R.σ (lineTheta R.pt (pageA (R.φ y))) = y
  rw [R.σ_lineTheta, R.singLine_pageA hy hys, R.φ.left_inv hy]

theorem τ_σ : ∀ u ∈ R.J, R.τ (R.σ u) = u := by
  rintro _ ⟨s, hs, rfl⟩
  rw [R.σ_lineTheta]
  show R.C.lineCoord (R.φ (R.φ.symm (singLine R.L s))) = _
  rw [R.φ.right_inv hs, R.C.lineCoord_singLine]

/-- **The transition of two time-like line charts is a translation** near every common singular
point: `exists_lineCoord_add` for `φ⁻¹ ≫ φ'` at `φ x`, pulled back along `φ`. -/
theorem exists_τ_add (R' : TimelikeLineChart A) :
    ∀ x ∈ A.sing ∩ R.V ∩ R'.V, ∃ k : ℝ, ∀ᶠ y in 𝓝 x, y ∈ A.sing → R'.τ y = R.τ y + k := by
  rintro x ⟨⟨-, hx⟩, hx'⟩
  have hψ := R.iso.symm.trans R'.iso
  have hxψ : R.φ x ∈ (R.φ.symm.trans R'.φ).source := by
    refine ⟨R.φ.map_source hx, ?_⟩
    show R.φ.symm (R.φ x) ∈ R'.φ.source
    rw [R.φ.left_inv hx]
    exact hx'
  obtain ⟨k, hk⟩ := GammaLinkCircle.DevData.exists_lineCoord_add R.Δ R'.Δ R.timelike R'.timelike
    hψ hxψ
  refine ⟨k, ?_⟩
  have hk' := (R.φ.continuousAt hx).eventually hk
  filter_upwards [hk', R.φ.open_source.mem_nhds hx] with y hy hyV hys
  obtain ⟨-, h2⟩ := hy ((R.iso.1 y hyV).2 hys)
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, R.φ.left_inv hyV] at h2
  exact h2

end TimelikeLineChart

/-! ## 3. The vertex readings of a particle structure -/

namespace SingularChartStructure.IsParticleStructure

variable {A : SingularKStructure (-1) M}

theorem exists_lineChart (hA : A.IsParticleStructure) (x : A.sing) :
    ∃ R : TimelikeLineChart A, x.1 ∈ R.φ.source ∧ R.φ x ∈ (Susp.O : Set (Susp (BiSusp R.L))) := by
  obtain ⟨L, _, C, Δ, ⟨φ, h1, h2, h3⟩, hp⟩ := hA x x.2
  exact ⟨⟨L, C, Δ, φ, h3, hp⟩, h1, h2⟩

/-- **The chosen vertex reading at `x ∈ A.sing`**, as a time-like line chart. -/
def lineChart (hA : A.IsParticleStructure) (x : A.sing) : TimelikeLineChart A :=
  (hA.exists_lineChart x).choose

theorem mem_lineChart_V (hA : A.IsParticleStructure) (x : A.sing) : x.1 ∈ (hA.lineChart x).V :=
  (hA.exists_lineChart x).choose_spec.1

theorem lineChart_vertex (hA : A.IsParticleStructure) (x : A.sing) :
    (hA.lineChart x).φ x ∈ (Susp.O : Set (Susp (BiSusp (hA.lineChart x).L))) :=
  (hA.exists_lineChart x).choose_spec.2

/-- The chosen chart is a vertex reading of `x`. -/
theorem lineChart_isSingLinePointVia (hA : A.IsParticleStructure) (x : A.sing) :
    A.IsSingLinePointVia x.1 (hA.lineChart x).Δ :=
  ⟨(hA.lineChart x).φ, hA.mem_lineChart_V x, hA.lineChart_vertex x, (hA.lineChart x).iso⟩

end SingularChartStructure.IsParticleStructure

end Chart

/-! ## 4. Instances -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **Instance**: the identity chart of `e(𝔢(L))` at a time-like `L`. -/
def GammaLinkCircle.DevData.lineChartRefl (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    TimelikeLineChart (Δ.liftedSusp.kSuspStructure (-1)) :=
  ⟨L, C, Δ, OpenPartialHomeomorph.refl _, (Δ.liftedSusp.kSuspStructure (-1)).isIso_refl, hp⟩

theorem GammaLinkCircle.DevData.lineChartRefl_J (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0) :
    (Δ.lineChartRefl hp).J = Ioo (-Real.pi) Real.pi := by
  haveI : Nonempty L := C.nonempty
  show lineTheta _ '' {s | singLine L s ∈ (OpenPartialHomeomorph.refl _).target} = _
  simp only [OpenPartialHomeomorph.refl_target, mem_univ, setOf_true, image_univ]
  exact range_lineTheta hp

/-- **Instance of every hypothesis**: a time-like `L` (`exists_timelike_line_futpast`) whose model
`e(𝔢(L))` is a particle structure at `κ = −1`, with singular set the line, carrying the identity
time-like line chart (`J = ]−π, π[`) and a chosen vertex reading at every singular point. -/
theorem exists_timelike_lineChart :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0),
      haveI : Nonempty L := C.nonempty
      (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure ∧
      (Δ.liftedSusp.kSuspStructure (-1)).sing = range (singLine L) ∧
      (Δ.lineChartRefl hp).J = Ioo (-Real.pi) Real.pi := by
  obtain ⟨L, _, C, Δ, -, -, hp, -⟩ := exists_timelike_line_futpast
  exact ⟨L, inferInstance, C, Δ, hp, Δ.isParticleStructure (-1) hp, Δ.kSuspStructure_sing_eq (-1),
    Δ.lineChartRefl_J hp⟩

end Instances

end GX
