import GX.BBS.PositiveEvery
import GX.BBS.HSCausal
import GX.BBS.PhotonCircles
import GXScaffold.Interaction.FunnelGTilde
import GXScaffold.Interaction.TheoremMTheta

/-!
# Theorem G's end-of-`D₋` column on the positivity of record: the time-like bridge, the hypotheses of G, and the three rows, with their instances

Research target `T-3p1-theorem-g-ends` (`roadmap/roadmap.toml`): `papers/bbs/NOTES-3+1.md` N5
(Theorem G, `:470–478`) and N9 §7 (`:968–985`), on the strict library's positivity of record
`GX.SingularHSStructure.IsPositiveGlue` (DEC-250 (b)) and Lemma F's `G̃` half
(`GXScaffold.Interaction.FunnelGTilde`). No ledger label: pseudo-labels below, **none marked**
(a research target, and every row rests on the relation (N), carried as a named hypothesis as the
dispatch rules). `N5 l.` / `N9 l.` is `NOTES-3+1.md`; `l.` is `papers/bbs/legacy/labeled/colI_v1.tex`.
0 `sorry`; standard axioms only.

* `N5:G-bridge` — `NOTES-3+1.md:470`, l.1510–1511 — **a time-like, non-regular singular point of a
  positive singular HS-structure is a positive cone point**: `GX.SingularHSStructure.IsConePoint`
  (an apex link, time-like, not regular, of cone angle `θ`, DEC-217),
  `GX.SingularHSStructure.IsPositiveGlue.coneAngle_lt` (every such link, DEC-226 (c) through
  `IsPositiveGlue.isPositiveGlueEvery`), `GX.SingularHSStructure.IsPositiveGlue.isPositive_cone`
  (`(SingKind.cone θ).IsPositive`); sharp pointwise:
  `GX.SingularHSStructure.isPositiveGlueAt_iff_of_isConePoint`. Cusps:
  `GX.SingularHSStructure.IsCuspPoint` (a link of type `GX.LinkType.cuspidal`).
* `N5:G-hyp` — `NOTES-3+1.md:470–472`, N9 l.740–748 — **the hypotheses of Theorem G**:
  `GX.TheoremGData` (a positive, causal singular HS-sphere; `D₋` the past hyperbolic region,
  `D̄₋ = D₋ ∪ cusps` an open disc (`GX.IsOpenDisc`); `C₋ ⊆ Σ ∖ 𝒮` a circle of past photons adjacent to it,
  `GX.SingularHSStructure.IsRegPhotonCircle`, with its structure from the hyperbolic side and a
  lifted holonomy; the singularities of `D̄₋` a `Fin a`-family of cone points and cusps with lifted
  local holonomies `GX.SingKind.IsLift`; (N)). Tools: `GX.SingularHSStructure.regHasGroupoid`,
  `…regRegion`. Every singularity is positive: `GX.TheoremGData.kind_isPositive`; (F1):
  `GX.TheoremGData.lt_delta`.
* `N9:G-hyperbolic` — `NOTES-3+1.md:972–974`, N5 l.477 — `GX.TheoremGData.end_hyperbolic`: `P_in`
  hyperbolic ⇒ `C₋` of degree `0`, and only `0`. The funnel sentence is not stated (SCOPE (c)).
* `N9:G-parabolic` — `NOTES-3+1.md:976–981` (N9's correction of N5 l.478) —
  `GX.TheoremGData.end_parabolic`: `P_in` parabolic ⇒ `C₋` a positive parabolic circle of degree `0`.
* `N9:G-elliptic` — `NOTES-3+1.md:975`, N5 l.476 — `GX.TheoremGData.end_elliptic`: `P_in` elliptic
  (`tr² < 4`) ⇒ `0 < Θ₋ < 2π` (DEC-217, DEC-191); in the wide reading of « elliptic » (DEC-217 (d))
  `GX.TheoremGData.end_elliptic_wide`, for `a ≥ 1`; at `a = 0` it fails: `GX.theoremG_vacuum`
  (an imprecision, the degenerate vacuum, SCOPE (d)).
* **Instances** (dispatch): `GX.vacuum` (`HS²`, `a = 0`, `hol̃ = δ`); `GX.ConeInst.coneG` and
  `GX.ConeInst.theoremG_cone`: `𝔢(L)` for the elliptic `L = ℝ/⟨δ⟩` of cone angle `π` at
  `HS.pole 2` is a positive causal singular HS-sphere whose past hyperbolic region `{t > 3π/4}` is a
  disc (`GX.ConeInst.isOpenDisc_dM`) with one cone point `−p̄` (`GX.ConeInst.sing_eq`), `C₋ = {t =
  3π/4}` has lifted holonomy `R̃(π)` (`GX.ConeInst.hasLiftedHolonomy`), (N) at `a = 1` is
  `GX.relationN_one`, and the elliptic row gives `0 < Θ₋ = π < 2π`. **Positivity is used**:
  `GX.theoremG_needs_positivity` (cone angle `3π`, `GX.HSCheminsing.exists_mass_neg`:
  `IsPositiveGlue` fails, the cone point is not positive, `R̃(3π)` has angle `3π`).

> **Theorem G (classification by total momentum) [r], from G0 + F + Theorem M.** Let Σ be a
> positive, causal HS-sphere, let D₋ be its past hyperbolic region, assume D₋ is a disc, and let
> P_in = hol(C₋) be the total incoming momentum. (N5 l.470–472)
>
> | **elliptic** (timelike total momentum, angle Θ) | conical at infinity, C₋ elliptic | […]
> | **hyperbolic** (spacelike total momentum: **a Gott pair**) | a funnel, C₋ hyperbolic of degree 0 (Lemma F) | […]
> | **parabolic** | a cusp: no photon circle, and D₋ closes up at a cuspidal singularity | […] (N5 l.476–478)
>
> - **Hyperbolic row.** G0's hypothesis « C is hyperbolic of degree 0 from the hyperbolic side »
>   now follows from P_in hyperbolic and D₋ a disc, by (F2). […]
> - **Elliptic row.** Θ₋ ∈ (0, 2π), by (F4).
> - **Parabolic row: a correction.** […] Then C₋ is a positive parabolic circle of degree 0 (F3)
>   […] (N9 l.972–981)
>
> all time-like singularities have a cone angle less that $2\pi$. (l.1510–1511)

## Hypothesis checklist

| N5 / N9 | here |
|---|---|
| `Σ` a positive HS-sphere | ✓ `positive : A.IsPositiveGlue` (DEC-250 (b)); `isSingular`, `sphere : Nonempty (Σ ≃ₜ 𝕊²)`; used only through the bridge |
| `Σ` causal | ✓ carried (`A.IsCausal`, DEC-231); not used by the end column (it is G0's) |
| `D₋` its past hyperbolic region, `D̄₋` a disc (N9 l.743–744) | ✓ read (SCOPE (a)): `D₋` open, `D̄₋ = D₋ ∪ {cusps}` an `IsOpenDisc`, regular points past time-like, closed under past time-like regular points of its closure; not used by the end column |
| `C₋`, `P_in = hol(C₋)` | ✓ a circle of past photons of `Σ ∖ 𝒮`, in the closure of `D₋`, with its `ℝP¹`-structure from the hyperbolic side and a lifted holonomy `hol` (DEC-176, DEC-191); « elliptic / hyperbolic / parabolic » of `P_in` read on `hol` (conjugation-invariant) |
| the singularities of `D̄₋`: cone points `θ_j`, cusps (N9 l.743–745) | ✓ `pts : Fin a → Σ`, injective, `𝒮 ∩ closure D₋ = range pts`; cone points in `D₋`, `IsConePoint` of the stated angle; cusps `IsCuspPoint` |
| positivity `0 < θ_j < 2π` (l.1510–1511) | ✓ derived from `IsPositiveGlue` (`kind_isPositive`); `0 < θ_j` not used |
| the lifted local holonomies, (N) (N9 l.859) | ⚠ carried, named hypotheses (dispatch): `isLift`, `relationN` |
| « elliptic » | ✓ `IsElliptic` (`tr² < 4`) for every `a`; ⚠ wide reading (DEC-217 (d)) needs `a ≥ 1` (`end_elliptic_wide`, `theoremG_vacuum`) |

## SCOPE (disclosed)

* **(a) `D₋`.** « The past hyperbolic region » is read as data: an open set whose regular points
  are past time-like (`regRegion = hypMinus`), with `D̄₋ = D₋ ∪ {the cusps of the family}` an open
  disc (N9 l.743–744; with no cusp, `D₋` itself), and which contains every past time-like regular point
  of its closure (relatively clopen in the past time-like part, hence a component when connected).
  That `C₋` is *the* end of `D₋` is read as `C₋ ⊆ closure D₋`; `D̄₋ = D₋ ∪ {cusps}` through `sing_eq`.
* **(b)** The end column rests on (N) (`GX.RelationN`) and on `isLift`, carried as the dispatch
  rules; (N) itself (tangent lifts, Hopf's Umlaufsatz) is not proved. The
  types of `P_in` in the three rows do not need it: `GX.types_of_pair` (`Interaction.TheoremGOutcome`). `C₋` is read regular
  (in `Σ ∖ 𝒮`, PhotonCircles SCOPE (b)).
* **(c) Not stated**: « conical at infinity » (elliptic row), « a funnel » (hyperbolic row, Lemma F's
  funnel sentence), G's outcome column (G0), and the printed parabolic row « no photon circle »,
  which is neither proved nor refuted here (a refutation needs an instance with parabolic `P_in`,
  N9's example (E) at `d = d₀`, not built).
* **(d) The vacuum.** `HS²` with `D₋ = ℍ²₋`, `a = 0` satisfies every hypothesis; `hol̃(C₋) = δ` is
  central, of angle `2π`: in the wide reading of « elliptic » the elliptic row fails there
  (degenerate: no incoming particle). With `IsElliptic` it holds vacuously.
* **(e) The instance** is at cone angle `π` (lifted link holonomy `δ`, `Γ_p`-holonomy the
  half-turn): a general `θ ∈ (0, 2π)` needs the rotations of `Γ_p` by arbitrary angles, which the
  library does not provide at a time-like point. The developing data is chosen horizontal
  (`GX.ConeInst.dev`, lift `(0, e^{iπψ(s)})`), so the photon circles sit at `t = π/4, 3π/4`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. Imports the strict
`GX.BBS.PositiveEvery`, `GX.BBS.HSCausal`, `GX.BBS.PhotonCircles` and the scaffold research modules
`GXScaffold.Interaction.FunnelGTilde` (`SingKind`, `RelationN`, (F1)–(F4)) and
`GXScaffold.Interaction.TheoremMTheta` (`IsPhotonCircle.coe_rp1ToBdMinus_chartAt`), unedited.
-/

noncomputable section

open Set Filter Topology Real
open scoped MatrixGroups

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ### 1. Time-like and cuspidal singular points; the bridge to `SingKind.IsPositive` -/

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)

/-- `x` is **a time-like singularity of cone angle `θ`** (a cone point, l.806–807): it has a link
at `p̄` (`GX.SingularHSStructure.IsApexLink`) at a time-like point, not regular, of cone angle `θ`
(`GX.GammaLinkCircle.coneAngle`, DEC-217). The cone angle and regularity do not depend on the link
(`GX.SingularHSStructure.IsApexLink.coneAngle_eq`, `…isRegular_iff`). -/
def IsConePoint (x : M) (θ : ℝ) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ¬ C.IsRegular ∧ C.coneAngle = θ

/-- `x` is **a cuspidal singularity** (l.882–889, future or past): it has a link at `p̄` of type
`GX.LinkType.cuspidal`. -/
def IsCuspPoint (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (b : Bool), A.IsApexLink x C ∧
    C.HasType (.cuspidal b)

variable {A}

/-- **The bridge, link form**: in a positive singular HS-surface (positivity of record,
`GX.SingularHSStructure.IsPositiveGlue`, DEC-250 (b)), every link at `p̄` of a time-like,
non-regular singular point has cone angle `< 2π`. -/
theorem IsPositiveGlue.coneAngle_lt (hA : A.IsPositiveGlue) {x : M} (hx : x ∈ A.sing)
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hC : A.IsApexLink x C)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hreg : ¬ C.IsRegular) : C.coneAngle < 2 * π :=
  (GammaLinkCircle.isPositiveGlue_iff_of_timelike hp hreg).1
    (hA.isPositiveGlueEvery x hx L inferInstance C hC)

/-- **The bridge**: a time-like, non-regular singular point of a positive singular HS-surface is
a positive cone point, `SingKind.cone θ` with `θ < 2π`. -/
theorem IsPositiveGlue.isPositive_cone (hA : A.IsPositiveGlue) {x : M} (hx : x ∈ A.sing)
    {θ : ℝ} (h : A.IsConePoint x θ) : (SingKind.cone θ).IsPositive := by
  obtain ⟨L, _, C, hC, hp, hreg, rfl⟩ := h
  exact hA.coneAngle_lt hx hC hp hreg

/-- **The bridge is sharp, pointwise**: a time-like non-regular point of cone angle `θ` is positive
(paper's convention) iff `θ < 2π`. -/
theorem isPositiveGlueAt_iff_of_isConePoint {x : M} {θ : ℝ} (h : A.IsConePoint x θ) :
    A.IsPositiveGlueAt x ↔ (SingKind.cone θ).IsPositive := by
  obtain ⟨L, _, C, hC, hp, hreg, rfl⟩ := h
  show _ ↔ C.coneAngle < 2 * π
  constructor
  · rintro ⟨L', _, C', hC', hpos⟩
    exact (GammaLinkCircle.isPositiveGlue_iff_of_timelike hp hreg).1
      (hC'.isPositiveGlue hC hpos)
  · intro hlt
    exact ⟨L, inferInstance, C, hC, (GammaLinkCircle.isPositiveGlue_iff_of_timelike hp hreg).2 hlt⟩

variable (A)

/-- The regular part `Σ ∖ 𝒮` is an `(SO₀(1,2), HS²)`-manifold (no Hausdorffness needed; the
groupoid half of `GX.SingularHSStructure.isHSSurface_reg`). -/
theorem regHasGroupoid :
    @HasGroupoid (HS 2) _ A.regOpens _ A.regChartedSpace
      (gxGroupoid (Causal.Flat.lorentz 2) (HS 2)) := by
  letI := A.regChartedSpace
  refine ⟨fun {f f'} hf hf' => ?_⟩
  obtain ⟨e, he, h, rfl⟩ := hf
  obtain ⟨e', he', h', rfl⟩ := hf'
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  have hx1 : (x : M) ∈ e.source := by
    have := hx.1
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  have hx2 : (x : M) ∈ e'.source := by
    have := hx.2
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx1 hx2
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-- The piece of `HS²` a regular point lies in (`GX.hsRegion` in `Σ ∖ 𝒮`). -/
def regRegion (x : A.regOpens) : HSPiece :=
  letI := A.regChartedSpace
  hsRegion x

/-- `C ⊆ Σ ∖ 𝒮` is **a circle of photons** (`GX.IsPhotonCircle` in `Σ ∖ 𝒮`). -/
def IsRegPhotonCircle (C : Set A.regOpens) : Prop :=
  letI := A.regChartedSpace
  IsPhotonCircle C

variable {A}

/-- **The `ℝP¹`-structure on a circle of photons from the hyperbolic side**
(`GX.IsPhotonCircle.rp1ChartedSpace`, l.1903–1905). -/
@[reducible] def IsRegPhotonCircle.rp1 {C : Set A.regOpens} (hC : A.IsRegPhotonCircle C) :
    ChartedSpace RP1 C :=
  letI := A.regChartedSpace
  haveI := A.regHasGroupoid
  IsPhotonCircle.rp1ChartedSpace hC

theorem IsRegPhotonCircle.rp1_hasGroupoid {C : Set A.regOpens} (hC : A.IsRegPhotonCircle C) :
    @HasGroupoid RP1 _ C _ hC.rp1 (gxGroupoid PSL(2, ℝ) RP1) :=
  letI := A.regChartedSpace
  haveI := A.regHasGroupoid
  IsPhotonCircle.rp1_hasGroupoid hC

end SingularHSStructure

/-- `D` is **an open disc**: homeomorphic to an open disc of `ℂ`. -/
def IsOpenDisc {X : Type*} [TopologicalSpace X] (D : Set X) : Prop :=
  ∃ r : ℝ, 0 < r ∧ Nonempty (D ≃ₜ Metric.ball (0 : ℂ) r)

/-! ### 2. The hypotheses of Theorem G -/

/-- **The hypotheses of Theorem G** (N5, `NOTES-3+1.md:470–472`; N9 §1, `:740–748`), end column:
a positive (`IsPositiveGlue`, DEC-250 (b)), causal (`IsCausal`, DEC-231) singular HS-sphere
`(Σ, A)`; its past hyperbolic region `D₋`, an open disc; the photon circle `C₋` of past photons
adjacent to it, with its `ℝP¹`-structure from the hyperbolic side and a lifted holonomy
`hol̃(C₋)` (`P_in` lifted, DEC-176, DEC-191); the singularities of `D̄₋` (`D₋` and the cusps of its
closure) as a family `pts : Fin a → Σ` of time-like points (cone points of `D₋`) and cusps, with
lifted local holonomies `P j` (`GX.SingKind.IsLift`); and the relation (N), carried as a named
hypothesis (dispatch: it needs tangent lifts and Hopf's Umlaufsatz, not at this pin). -/
structure TheoremGData (M : Type*) [TopologicalSpace M] where
  /-- the singular HS-structure of `Σ` -/
  A : SingularHSStructure M
  isSingular : IsSingularHSSurface M A
  /-- `Σ` is a sphere -/
  sphere : Nonempty (M ≃ₜ Sph2)
  positive : A.IsPositiveGlue
  causal : A.IsCausal
  /-- the past hyperbolic region `D₋` -/
  dMinus : Set M
  isOpen_dMinus : IsOpen dMinus
  /-- the regular points of `D₋` are past time-like -/
  past : ∀ x : A.regOpens, (x : M) ∈ dMinus → A.regRegion x = .hypMinus
  /-- `D₋` is a whole region: a past time-like regular point of its closure lies in it -/
  maximal : ∀ x : A.regOpens, (x : M) ∈ closure dMinus → A.regRegion x = .hypMinus →
    (x : M) ∈ dMinus
  /-- the photon circle `C₋`, in `Σ ∖ 𝒮` -/
  cMinus : Set A.regOpens
  photon : A.IsRegPhotonCircle cMinus
  pastPhotons : ∀ x ∈ cMinus, A.regRegion x = .bdMinus
  /-- `C₋` bounds `D₋` -/
  adjacent : ∀ x ∈ cMinus, (x : M) ∈ closure dMinus
  /-- the number `a = m + n` of singularities of `D̄₋` -/
  a : ℕ
  pts : Fin a → M
  pts_injective : Function.Injective pts
  kind : Fin a → SingKind
  /-- the singularities of `D̄₋` are exactly the `pts j` -/
  sing_eq : A.sing ∩ closure dMinus = range pts
  /-- a cone point is a time-like singularity of `D₋` of the stated cone angle -/
  cone : ∀ j θ, kind j = .cone θ → pts j ∈ dMinus ∧ A.IsConePoint (pts j) θ
  /-- a cusp is a cuspidal singularity -/
  cusp : ∀ j, kind j = .cusp → A.IsCuspPoint (pts j)
  /-- `D̄₋ = D₋ ∪ {cusps}` is an open disc (N9 l.743–744) -/
  disc : IsOpenDisc (dMinus ∪ {x | ∃ j, kind j = .cusp ∧ pts j = x})
  /-- the lifted local holonomies -/
  P : Fin a → GTilde
  isLift : ∀ j, (kind j).IsLift (P j)
  /-- `hol̃(C₋)`, the lifted holonomy of `C₋` from the hyperbolic side -/
  hol : GTilde
  hasLiftedHolonomy : @HasLiftedHolonomy cMinus _ photon.rp1 hol
  /-- **(N)**, carried -/
  relationN : RelationN hol P

namespace TheoremGData

variable {M : Type*} [TopologicalSpace M] (G : TheoremGData M)

/-- **Every singularity of `D̄₋` is positive** in the sense of `GX.SingKind.IsPositive`
(the bridge, `GX.SingularHSStructure.IsPositiveGlue.isPositive_cone`). -/
theorem kind_isPositive (j : Fin G.a) : (G.kind j).IsPositive := by
  cases h : G.kind j with
  | cone θ =>
    obtain ⟨-, hc⟩ := G.cone j θ h
    have hs : G.pts j ∈ G.A.sing := by
      have : G.pts j ∈ G.A.sing ∩ closure G.dMinus := by rw [G.sing_eq]; exact ⟨j, rfl⟩
      exact this.1
    exact G.positive.isPositive_cone hs hc
  | cusp => trivial

/-- **(F1) for `C₋`**: if `D̄₋` has a singularity, every lifted holonomy of `C₋` satisfies
`f x < δ x`. -/
theorem lt_delta (ha : 1 ≤ G.a) {f : GTilde} (hf : @HasLiftedHolonomy G.cMinus _ G.photon.rp1 f)
    (x : ℝ) : f x < GTilde.delta x := by
  letI := G.photon.rp1
  haveI := G.photon.rp1_hasGroupoid
  exact funnel_F1_circle ha G.kind_isPositive G.isLift G.hasLiftedHolonomy G.relationN hf x

/-- **Theorem G, hyperbolic row, end column** (N9 §7, (F2)): if `P_in` is hyperbolic, `C₋` is a
hyperbolic `ℝP¹`-circle of degree `0` from the hyperbolic side, and only of degree `0`. -/
theorem end_hyperbolic (hhyp : GTilde.IsHyperbolic G.hol) {f : GTilde}
    (hf : @HasLiftedHolonomy G.cMinus _ G.photon.rp1 f) :
    GTilde.HasDegree f 0 ∧ ∀ k, GTilde.HasDegree f k → k = 0 := by
  letI := G.photon.rp1
  haveI := G.photon.rp1_hasGroupoid
  exact funnel_F2_circle G.kind_isPositive G.isLift G.hasLiftedHolonomy G.relationN hhyp hf

/-- **Theorem G, parabolic row, end column, corrected** (N9 §7, (F3)): if `P_in` is parabolic,
`C₋` is a positive parabolic circle of degree `0`. -/
theorem end_parabolic (hpar : GTilde.IsParabolic G.hol) {f : GTilde}
    (hf : @HasLiftedHolonomy G.cMinus _ G.photon.rp1 f) :
    GTilde.HasDegree f 0 ∧ (∀ k, GTilde.HasDegree f k → k = 0) ∧ ∀ x, x ≤ f x := by
  letI := G.photon.rp1
  haveI := G.photon.rp1_hasGroupoid
  exact funnel_F3_circle G.kind_isPositive G.isLift G.hasLiftedHolonomy G.relationN hpar hf

/-- **Theorem G, elliptic row, end column** (N9 §7, (F4)): if `P_in` is elliptic, the real angle
`Θ₋` of `C₋` (`GX.HasRealAngle`, `angle δ = 2π`, DEC-217) satisfies `0 < Θ₋ < 2π`, and every
lifted holonomy has translation number in `]0, 1[`. -/
theorem end_elliptic (hell : GTilde.IsElliptic G.hol) :
    (∀ Θ, @HasRealAngle G.cMinus _ G.photon.rp1 Θ → 0 < Θ ∧ Θ < 2 * π) ∧
      ∀ f, @HasLiftedHolonomy G.cMinus _ G.photon.rp1 f → 0 < GTilde.tau f ∧ GTilde.tau f < 1 := by
  letI := G.photon.rp1
  haveI := G.photon.rp1_hasGroupoid
  exact funnel_F4_circle G.kind_isPositive G.isLift G.hasLiftedHolonomy G.relationN hell

/-- **The elliptic row in the wide reading of « elliptic »** (DEC-217 (d): central holonomy
included): true as soon as `D̄₋` has a singularity. At `a = 0` it fails (the vacuum,
`GX.theoremG_vacuum`). -/
theorem end_elliptic_wide (ha : 1 ≤ G.a)
    (hell : GTilde.IsElliptic G.hol ∨ GTilde.toPSL G.hol = 1) :
    ∀ Θ, @HasRealAngle G.cMinus _ G.photon.rp1 Θ → 0 < Θ ∧ Θ < 2 * π := by
  letI := G.photon.rp1
  haveI := G.photon.rp1_hasGroupoid
  intro Θ hΘ
  rw [hΘ.unique ⟨G.hol, G.hasLiftedHolonomy, rfl⟩]
  obtain ⟨-, -, h1, h2⟩ := funnel_F4_wide ha G.kind_isPositive G.isLift G.relationN
    G.hasLiftedHolonomy.lt_apply hell
  exact ⟨h1, h2⟩

end TheoremGData

/-! ### 3. The vacuum: `HS²`, `a = 0` -/

namespace Vacuum

/-- `HS²` as a singular HS-structure without singular points. -/
abbrev A : SingularHSStructure (HS 2) := SingularHSStructure.ofHSSurface (HS 2)

theorem chartFor_eq (x : A.regOpens) : A.chartFor x = OpenPartialHomeomorph.refl (HS 2) :=
  chartedSpaceSelf_atlas.1 (A.chartFor_mem x)

/-- The charts of `Reg HS² = HS²` are the identity. -/
theorem chartAt_apply (x y : A.regOpens) :
    @chartAt (HS 2) _ A.regOpens _ A.regChartedSpace x y = (y : HS 2) := by
  show (A.chartFor x).subtypeRestr ⟨x⟩ y = _
  rw [OpenPartialHomeomorph.subtypeRestr_coe, chartFor_eq]
  rfl

theorem chartAt_source (x : A.regOpens) :
    (@chartAt (HS 2) _ A.regOpens _ A.regChartedSpace x).source = univ := by
  show ((A.chartFor x).subtypeRestr ⟨x⟩).source = univ
  rw [OpenPartialHomeomorph.subtypeRestr_source, chartFor_eq]
  rfl

theorem regRegion_eq (x : A.regOpens) : A.regRegion x = HS.region (x : HS 2) := by
  show HS.region (@chartAt (HS 2) _ A.regOpens _ A.regChartedSpace x x) = _
  rw [chartAt_apply]

/-- `HS² ∖ ∅ ≃ₜ HS²`. -/
def regHomeo : A.regOpens ≃ₜ HS 2 where
  toFun x := x
  invFun y := ⟨y, notMem_empty y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- `C₋ = ∂ℍ²₋`. -/
def cMinus : Set A.regOpens := {x | (x : HS 2) ∈ HS.piece 2 .bdMinus}

/-- `C₋ ≃ₜ ∂ℍ²₋`. -/
def cMinusHomeo : cMinus ≃ₜ HS.piece 2 .bdMinus where
  toFun x := ⟨x.1, x.2⟩
  invFun y := ⟨⟨y.1, notMem_empty _⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem photon : A.IsRegPhotonCircle cMinus := by
  letI := A.regChartedSpace
  haveI := A.regHasGroupoid
  have hr : ∀ x : A.regOpens, hsRegion x = HS.region (x : HS 2) := regRegion_eq
  refine ⟨fun x hx => isPhoton_iff.2 (Or.inr ?_), fun x hx => ?_, ⟨cMinusHomeo.trans
    rp1ToBdMinus.symm⟩⟩
  · rw [hr]; exact HS.region_eq_of_mem hx
  · have h0 : hsRegion x = .bdMinus := by rw [hr]; exact HS.region_eq_of_mem hx
    filter_upwards [eventually_hsRegion_bdMinus h0] with y hy hph
    have := hy hph
    rw [hr] at this
    exact HS.mem_piece_iff_region.2 this

theorem cMinus_region (x : A.regOpens) (hx : x ∈ cMinus) : A.regRegion x = .bdMinus := by
  rw [regRegion_eq]; exact HS.region_eq_of_mem hx

/-- `ℂ ≅ ℝ²`, isometrically. -/
abbrev cRepr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr

/-- `ℍ²₋ ≃ₜ` the unit disc of `ℂ` (`ℍ²₋ = {(−1, x) : ‖x‖ < 1}` in the sup norm). -/
def hypMinusHomeo : HS.piece 2 .hypMinus ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun σ := ⟨cRepr.symm ((σ : HS 2) : 𝕄).2, by
    rw [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact (HS.mem_hypMinus_iff.1 σ.2).2⟩
  invFun z := ⟨⟨((-1 : ℝ), cRepr z), mem_sphere_zero_iff_norm.2 (by
      have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
      rw [Prod.norm_mk, norm_neg, norm_one, LinearIsometryEquiv.norm_map]
      exact max_eq_left hz.le)⟩,
    HS.mem_hypMinus_iff.2 ⟨rfl, by
      rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.1 z.2⟩⟩
  left_inv σ := by
    apply Subtype.ext; apply Subtype.ext
    show ((-1 : ℝ), cRepr (cRepr.symm _)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact Prod.ext (HS.mem_hypMinus_iff.1 σ.2).1.symm rfl
  right_inv z := by
    apply Subtype.ext
    show cRepr.symm (cRepr z) = z
    exact cRepr.symm_apply_apply _
  continuous_toFun := Continuous.subtype_mk (cRepr.symm.continuous.comp (continuous_snd.comp
    (continuous_subtype_val.comp continuous_subtype_val))) fun σ => by
      rw [Function.comp_apply, Function.comp_apply, Metric.mem_ball, dist_zero_right,
        LinearIsometryEquiv.norm_map]
      exact (HS.mem_hypMinus_iff.1 σ.2).2
  continuous_invFun := ((continuous_const.prodMk (cRepr.continuous.comp
    continuous_subtype_val)).subtype_mk _).subtype_mk _

/-- `δ` is a lifted holonomy of `C₋ = ∂ℍ²₋`. -/
theorem hasLiftedHolonomy : @HasLiftedHolonomy cMinus _ photon.rp1 GTilde.delta := by
  letI := A.regChartedSpace
  haveI := A.regHasGroupoid
  letI := photon.rp1
  set φ : cMinus ≃ₜ RP1 := cMinusHomeo.trans rp1ToBdMinus.symm
  refine ⟨φ.symm ∘ RP1.proj, id, isPeriodicCover_of_homeomorph φ, continuous_id, strictMono_id,
    fun s => ⟨1, Eventually.of_forall fun s' => ?_⟩, fun s => (GTilde.delta_apply s).symm⟩
  rw [one_smul]
  apply rp1ToBdMinus.injective
  apply Subtype.ext
  rw [IsPhotonCircle.coe_rp1ToBdMinus_chartAt photon (fun x hx => cMinus_region x hx) _ _
    (by rw [chartAt_source]; exact mem_univ _), chartAt_apply]
  rfl

theorem not_hasCCC : ¬ A.HasCCC := by
  have hq : Causal.Flat.IsFutureTimelike ((HS.pole 2 : HS 2) : 𝕄) := HS.pole_mem_hypPlus
  refine A.not_hasCCC_of_timeFunction (dsTime ((HS.pole 2 : HS 2) : 𝕄))
    (fun e he e' he' x _ _ => ?_) (fun σ τ h => dsTime_mono hq h)
  rw [chartedSpaceSelf_atlas.1 he, chartedSpaceSelf_atlas.1 he']

end Vacuum

open Vacuum in
/-- **The vacuum**: `HS²` itself, with `D₋ = ℍ²₋`, `C₋ = ∂ℍ²₋`, no singularity (`a = 0`) and
`hol̃(C₋) = δ`, satisfies every hypothesis of Theorem G (`GX.TheoremGData`). -/
def vacuum : TheoremGData (HS 2) where
  A := Vacuum.A
  isSingular := isSingularHSSurface_ofHSSurface (HS 2)
  sphere := ⟨hs2HomeomorphSph2⟩
  positive := SingularHSStructure.isPositiveGlue_ofHSSurface (HS 2)
  causal := ⟨fun x hx => absurd hx (notMem_empty x), not_hasCCC⟩
  dMinus := HS.piece 2 .hypMinus
  isOpen_dMinus := HS.isOpen_hypMinus
  past x hx := by rw [regRegion_eq]; exact HS.region_eq_of_mem hx
  maximal x _ h := by rw [regRegion_eq] at h; exact HS.mem_piece_iff_region.2 h
  cMinus := Vacuum.cMinus
  photon := photon
  pastPhotons := cMinus_region
  adjacent x hx := by rw [HS.closure_hypMinus]; exact Or.inr hx
  a := 0
  pts := Fin.elim0
  pts_injective := fun i => Fin.elim0 i
  kind := Fin.elim0
  sing_eq := by
    rw [range_eq_empty]
    exact empty_inter _
  cone j := Fin.elim0 j
  cusp j := Fin.elim0 j
  disc := by
    rw [show {x | ∃ j : Fin 0, (Fin.elim0 j : SingKind) = .cusp ∧ (Fin.elim0 j : HS 2) = x} = ∅ from
      eq_empty_of_forall_notMem fun _ ⟨j, _⟩ => Fin.elim0 j, union_empty]
    exact ⟨1, one_pos, ⟨hypMinusHomeo⟩⟩
  P := Fin.elim0
  isLift j := Fin.elim0 j
  hol := GTilde.delta
  hasLiftedHolonomy := hasLiftedHolonomy
  relationN := by simp [RelationN]

/-- **The elliptic row needs `a ≥ 1` in the wide reading of « elliptic »** (DEC-217 (d), central
holonomy included; an imprecision of N5's table, degenerate): in the vacuum `hol̃(C₋) = δ` is
central, `C₋` has real angle `2π`, and `0 < Θ₋ < 2π` fails. With `IsElliptic` (`tr² < 4`) the row
holds for every `a` (`GX.TheoremGData.end_elliptic`), vacuously here. -/
theorem theoremG_vacuum :
    vacuum.a = 0 ∧ GTilde.toPSL vacuum.hol = 1 ∧ ¬ GTilde.IsElliptic vacuum.hol ∧
      @HasRealAngle vacuum.cMinus _ vacuum.photon.rp1 (2 * π) ∧
      ¬ ∀ Θ, @HasRealAngle vacuum.cMinus _ vacuum.photon.rp1 Θ → 0 < Θ ∧ Θ < 2 * π :=
  by
  have hR : @HasRealAngle vacuum.cMinus _ vacuum.photon.rp1 (2 * π) :=
    ⟨GTilde.delta, Vacuum.hasLiftedHolonomy, GTilde.angle_delta.symm⟩
  exact ⟨rfl, GTilde.toPSL_delta, GTilde.not_isElliptic_of_toPSL_eq_one GTilde.toPSL_delta, hR,
    fun h => lt_irrefl _ (h _ hR).2⟩


/-! ### 4. Positivity is used: a cone point of angle `3π` -/

theorem minkQ_pole_lt_zero : Causal.Flat.minkQ ((HS.pole 2 : HS 2) : 𝕄) < 0 := by
  simp [Causal.Flat.minkQ, HS.pole]

/-- **The positivity hypothesis is used** (and the bridge is sharp): at the time-like pole, the
elliptic circle `ℝ/⟨δ³⟩` (`GX.HSCheminsing.exists_mass_neg`) has cone angle `3π`; its apex `p̄` is
a time-like non-regular point of `𝔢(L)` of cone angle `3π`, not positive (`SingKind`), and `𝔢(L)`
is not positive (`IsPositiveGlue` fails). With that cone point and `(N)` at `a = 1`,
`hol̃ = R̃(3π)` has angle `3π > 2π` (`GX.GTilde.angle_rot`; (F1) fails,
`GX.funnel_F1_needs_positivity` at `2π`). -/
theorem theoremG_needs_positivity :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = HS.pole 2 ∧ C.coneAngle = 3 * π ∧
      (haveI := C.nonempty; Δ.suspStructure.IsConePoint (BiSusp.north L) (3 * π)) ∧
      ¬ (SingKind.cone (3 * π)).IsPositive ∧ ¬ Δ.suspStructure.IsPositiveGlue ∧
      (SingKind.cone (3 * π)).IsLift (GTilde.rot (3 * π)) ∧
      RelationN (GTilde.rot (3 * π)) ![GTilde.rot (3 * π)] ∧
      ¬ GTilde.angle (GTilde.rot (3 * π)) < 2 * π := by
  obtain ⟨L, _, C, hp, hca, -, hreg, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_lt_zero
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hp ▸ minkQ_pole_lt_zero
  have hn : ¬ (SingKind.cone (3 * π)).IsPositive := by
    show ¬ 3 * π < 2 * π
    nlinarith [Real.pi_pos]
  refine ⟨L, inferInstance, C, Δ, hp, hca, ⟨L, inferInstance, C, Δ.isApexLink_north, hq, hreg, hca⟩,
    hn, fun h => hn ?_, GTilde.isRotLift_rot _, relationN_one _, ?_⟩
  · rw [← hca]
    exact (GammaLinkCircle.isPositiveGlue_iff_of_timelike hq hreg).1 (Δ.isPositiveGlue_iff.1 h)
  · rw [GTilde.angle_rot]
    nlinarith [Real.pi_pos]


/-! ### 5. A positive cone point: `𝔢(L)` at the pole, cone angle `π` -/

namespace ConeInst

theorem pole_snd : ((HS.pole 2 : HS 2) : 𝕄).2 = 0 := rfl

theorem pole_fst : ((HS.pole 2 : HS 2) : 𝕄).1 = 1 := rfl

/-- `(t, x) ↦ x`, read in `ℂ`. -/
def ell : 𝕄 →ₗ[ℝ] ℂ :=
  (Vacuum.cRepr.symm.toLinearEquiv.toLinearMap).comp (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))

theorem ell_apply (v : 𝕄) : ell v = Vacuum.cRepr.symm v.2 := rfl

theorem span_le_ker : (ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄)) ≤ LinearMap.ker ell := by
  rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, ell_apply, pole_snd, map_zero]

/-- `x ↦ (0, x)`. -/
def sec : ℂ →ₗ[ℝ] TpHS (HS.pole 2) :=
  (ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄)).mkQ.comp
    ((LinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))).comp Vacuum.cRepr.toLinearEquiv.toLinearMap)

/-- **The tangent plane of `HS²` at the pole is `ℂ`**: `[(t, x)] ↦ x`. -/
def θ₀ : TpHS (HS.pole 2) ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofLinear ((ℝ ∙ ((HS.pole 2 : HS 2) : 𝕄)).liftQ ell span_le_ker) sec
    (LinearMap.ext fun z => by
      show Vacuum.cRepr.symm (Vacuum.cRepr z) = z
      rw [LinearIsometryEquiv.symm_apply_apply])
    (by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
      show tpMk (HS.pole 2) ((0 : ℝ), Vacuum.cRepr (Vacuum.cRepr.symm v.2)) = tpMk (HS.pole 2) v
      rw [LinearIsometryEquiv.apply_symm_apply, tpMk_eq_tpMk_iff]
      refine ⟨-v.1, Prod.ext ?_ ?_⟩
      · simp [pole_fst]
      · simp [pole_snd])

theorem θ₀_symm_apply (z : ℂ) : θ₀.symm z = tpMk (HS.pole 2) ((0 : ℝ), Vacuum.cRepr z) := rfl

theorem θ₀_tpMk (v : 𝕄) : θ₀ (tpMk (HS.pole 2) v) = Vacuum.cRepr.symm v.2 := rfl

theorem isOrientedTangent_θ₀ : IsOrientedTangent (HS.pole 2) θ₀ := by
  intro w₁ w₂ h1 h2
  have e1 : Vacuum.cRepr.symm w₁.2 = 1 := by
    rw [← θ₀_tpMk]; exact (θ₀.apply_eq_iff_eq_symm_apply).2 h1
  have e2 : Vacuum.cRepr.symm w₂.2 = Complex.I := by
    rw [← θ₀_tpMk]; exact (θ₀.apply_eq_iff_eq_symm_apply).2 h2
  have f1 : w₁.2 = Vacuum.cRepr 1 := by rw [← e1, LinearIsometryEquiv.apply_symm_apply]
  have f2 : w₂.2 = Vacuum.cRepr Complex.I := by rw [← e2, LinearIsometryEquiv.apply_symm_apply]
  simp only [vol3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one,
    Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, pole_fst, pole_snd, f1, f2]
  simp [Vacuum.cRepr]


/-- `δ` covers the half-turn of `Γ_p` on the link of the pole. -/
theorem linkCover_delta (x : ℝ) :
    linkCover (HS.pole 2) θ₀ (GTilde.delta x) =
      gammaHalfTurn minkQ_pole_lt_zero • linkCover (HS.pole 2) θ₀ x := by
  rw [GTilde.delta_apply, linkCover_add_one]
  apply Subtype.ext
  rw [gammaP_smul_def, coe_linRaySmul, GammaP.tangent_gammaHalfTurn minkQ_pole_lt_zero, norm_neg,
    norm_raySphere, inv_one, one_smul, coe_neg_sphere]

/-- **The elliptic circle `ℝ/⟨δ⟩` at the pole** (holonomy the half-turn): its data. -/
theorem exists_link :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (HS.pole 2)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (HS.pole 2)) (Link (HS.pole 2)))) (hL : IsCircle L)
      (E : ℝ → L) (ψ : ℝ → ℝ), IsPeriodicCover E ∧ Continuous ψ ∧ StrictMono ψ ∧
        (∀ s, ψ (s + 1) = GTilde.delta (ψ s)) ∧
        (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsDevAlong E (linkCover (HS.pole 2) θ₀ ∘ ψ) :=
  exists_gammaLinkCircle_quotient_of_forall_lt (HS.pole 2)
    (isCoveringMap_linkCover _ θ₀).isLocalHomeomorph
    (fun x => by rw [GTilde.delta_apply]; linarith) linkCover_delta

theorem coe_exp_add_one (x : ℝ) :
    ((Circle.exp (π * (x + 1)) : Circle) : ℂ) = -(Circle.exp (π * x) : ℂ) := by
  rw [mul_add, mul_one, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]
  ring

theorem halfTurn_apply_horizontal (u : EuclideanSpace ℝ (Fin 2)) :
    (((gammaHalfTurn minkQ_pole_lt_zero : GammaP (HS.pole 2)) : Causal.Flat.lorentz 2) :
      𝕄 ≃ₗ[ℝ] 𝕄) ((0 : ℝ), u) = -((0 : ℝ), u) := by
  show halfTurnLin (HS.pole 2) ((0 : ℝ), u) = _
  rw [halfTurnLin_apply]
  have : Causal.Flat.minkB ((HS.pole 2 : HS 2) : 𝕄) ((0 : ℝ), u) = 0 := by
    simp [Causal.Flat.minkB, pole_snd]
  rw [this, mul_zero, zero_div, zero_smul, add_zero]

section Link

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link (HS.pole 2)) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP (HS.pole 2)) (Link (HS.pole 2)))} {hL : IsCircle L}
  {E : ℝ → L} {ψ : ℝ → ℝ}

/-- The horizontal lift `s ↦ (0, e^{iπψ(s)})` of the developing map. -/
def vl (ψ : ℝ → ℝ) (s : ℝ) : 𝕄 := ((0 : ℝ), Vacuum.cRepr (Circle.exp (π * ψ s)))

theorem tpMk_vl (s : ℝ) :
    tpMk (HS.pole 2) (vl ψ s) = θ₀.symm (Circle.exp (π * ψ s)) := rfl

theorem tpMk_vl_ne (s : ℝ) : tpMk (HS.pole 2) (vl ψ s) ≠ 0 := by
  rw [tpMk_vl]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _)

/-- **Developing data of `ℝ/⟨δ⟩` with the horizontal lift.** -/
def dev (hE : IsPeriodicCover E) (hψc : Continuous ψ) (hψf : ∀ s, ψ (s + 1) = GTilde.delta (ψ s))
    (hdev : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsDevAlong E
      (linkCover (HS.pole 2) θ₀ ∘ ψ)) :
    (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).DevData where
  E := E
  periodic := hE
  d := linkCover (HS.pole 2) θ₀ ∘ ψ
  dev := hdev
  hol := gammaHalfTurn minkQ_pole_lt_zero
  d_add_one s := by
    simp only [Function.comp_apply]
    rw [hψf, linkCover_delta]
  vlift := vl ψ
  continuous_vlift := continuous_const.prodMk (Vacuum.cRepr.continuous.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul hψc))))
  tpMk_vlift_ne := tpMk_vl_ne
  dirOf_vlift s := by
    apply Subtype.ext
    rw [coe_dirOf _ (tpMk_vl_ne s), tpMk_vl, Function.comp_apply, coe_linkCover]
  vlift_add_one s := by
    show vl ψ (s + 1) = _
    rw [vl, vl, halfTurn_apply_horizontal, hψf, GTilde.delta_apply, coe_exp_add_one, map_neg,
      Prod.neg_mk, neg_zero]

theorem isLiftedDev (hE : IsPeriodicCover E) (hψc : Continuous ψ) (hψm : StrictMono ψ)
    (hψf : ∀ s, ψ (s + 1) = GTilde.delta (ψ s))
    (hdev : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsDevAlong E
      (linkCover (HS.pole 2) θ₀ ∘ ψ)) :
    (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsLiftedDev θ₀ E ψ GTilde.delta :=
  ⟨hE, hψc, hψm, hdev, hψf⟩


/-! #### The height of the photon circles: `t = π/4`, `t = 3π/4` -/

theorem sin_add_cos_eq (t : ℝ) : Real.sin t + Real.cos t = Real.sqrt 2 * Real.sin (t + π / 4) := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  linear_combination (-(Real.sin t + Real.cos t) / 2) * h

theorem sin_add_cos_pos {t : ℝ} (h0 : 0 < t) (h : t < 3 * π / 4) : 0 < Real.sin t + Real.cos t := by
  rw [sin_add_cos_eq]
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
    (by linarith))

theorem sin_add_cos_neg {t : ℝ} (h : 3 * π / 4 < t) (hπ : t < π) : Real.sin t + Real.cos t < 0 := by
  rw [sin_add_cos_eq]
  have : Real.sin (t + π / 4) < 0 := by
    have e : Real.sin (t + π / 4) = -Real.sin (t + π / 4 - π) := by
      rw [Real.sin_sub_pi, neg_neg]
    rw [e, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  exact mul_neg_of_pos_of_neg (by positivity) this

theorem sin_add_cos_three_pi_div_four : Real.sin (3 * π / 4) + Real.cos (3 * π / 4) = 0 := by
  rw [sin_add_cos_eq, show 3 * π / 4 + π / 4 = π by ring, Real.sin_pi, mul_zero]

/-- The developed segment over `s`: `cos t · p + sin t · (0, u)`, `‖u‖ = 1`. -/
theorem arcVec_vl (s t : ℝ) :
    arcVec (HS.pole 2) (vl ψ s) t =
      (Real.cos t, Real.sin t • Vacuum.cRepr (Circle.exp (π * ψ s))) := by
  rw [arcVec, vl]
  refine Prod.ext ?_ ?_
  · simp [pole_fst]
  · simp [pole_snd]

theorem norm_cRepr_circle (z : Circle) : ‖Vacuum.cRepr (z : ℂ)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]

theorem minkQ_arcVec_vl (s t : ℝ) :
    Causal.Flat.minkQ (arcVec (HS.pole 2) (vl ψ s) t) = -Real.cos t ^ 2 + Real.sin t ^ 2 := by
  rw [arcVec_vl, Causal.Flat.minkQ, norm_smul, norm_cRepr_circle, mul_one, Real.norm_eq_abs, sq_abs]

theorem arcVec_vl_ne (s t : ℝ) : arcVec (HS.pole 2) (vl ψ s) t ≠ 0 :=
  arcVec_ne_zero _ (tpMk_vl_ne s) t

/-- The coordinates of a point `rayNormalize σ₀ v`: a positive multiple of `v`. -/
theorem coe_rayNormalize_eq {v : 𝕄} (hv : v ≠ 0) (σ₀ : HS 2) :
    ∃ c : ℝ, 0 < c ∧ ((rayNormalize σ₀ v : HS 2) : 𝕄) = c • v :=
  ⟨‖v‖⁻¹, inv_pos.2 (norm_pos_iff.2 hv), coe_rayNormalize _ hv⟩

theorem arcPt_vl_mem_hypMinus_iff (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    arcPt (HS.pole 2) (vl ψ s) t ∈ HS.piece 2 .hypMinus ↔ 3 * π / 4 < t := by
  obtain ⟨c, hc, he⟩ := coe_rayNormalize_eq (arcVec_vl_ne (ψ := ψ) s t) (HS.pole 2)
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  show Causal.Flat.IsFutureTimelike (-((rayNormalize _ _ : HS 2) : 𝕄)) ↔ _
  rw [he, Causal.Flat.IsFutureTimelike, Causal.Flat.minkQ_neg, Causal.Flat.minkQ_smul,
    minkQ_arcVec_vl, Prod.fst_neg, Prod.smul_fst, arcVec_vl]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hcos : Real.cos t < 0 := by nlinarith
    have hsq : Real.sin t ^ 2 < Real.cos t ^ 2 := by
      have hc2 : 0 < c ^ 2 := pow_pos hc 2
      by_contra hn
      exact absurd h2 (not_lt.2 (mul_nonneg hc2.le (by linarith)))
    by_contra hle
    rw [not_lt] at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := sin_add_cos_three_pi_div_four
      rw [← heq] at this
      nlinarith
    · have := sin_add_cos_pos h0 hlt
      nlinarith
  · intro ht
    have hneg := sin_add_cos_neg ht hπ
    have hcos : Real.cos t < 0 := by linarith
    refine ⟨by nlinarith, ?_⟩
    have : -Real.cos t ^ 2 + Real.sin t ^ 2 < 0 := by nlinarith
    nlinarith [pow_pos hc 2]

theorem arcPt_vl_mem_bdMinus_iff (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < π) :
    arcPt (HS.pole 2) (vl ψ s) t ∈ HS.piece 2 .bdMinus ↔ t = 3 * π / 4 := by
  obtain ⟨c, hc, he⟩ := coe_rayNormalize_eq (arcVec_vl_ne (ψ := ψ) s t) (HS.pole 2)
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  show Causal.Flat.minkQ ((rayNormalize _ _ : HS 2) : 𝕄) = 0 ∧ ((rayNormalize _ _ : HS 2) : 𝕄).1 < 0 ↔ _
  rw [he, Causal.Flat.minkQ_smul, minkQ_arcVec_vl, Prod.smul_fst, arcVec_vl]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    have hq : -Real.cos t ^ 2 + Real.sin t ^ 2 = 0 :=
      (mul_eq_zero.1 h1).resolve_left (by positivity)
    have hcos : Real.cos t < 0 := by nlinarith
    have hsum : Real.sin t + Real.cos t = 0 := by
      have : (Real.sin t + Real.cos t) * (Real.sin t - Real.cos t) = 0 := by linear_combination hq
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    rcases lt_trichotomy t (3 * π / 4) with hlt | heq | hgt
    · linarith [sin_add_cos_pos h0 hlt]
    · exact heq
    · linarith [sin_add_cos_neg hgt hπ]
  · rintro rfl
    have hsum := sin_add_cos_three_pi_div_four
    have hcos : Real.cos (3 * π / 4) < 0 := by linarith
    refine ⟨?_, by nlinarith⟩
    have : -Real.cos (3 * π / 4) ^ 2 + Real.sin (3 * π / 4) ^ 2 = 0 := by
      have : Real.sin (3 * π / 4) = -Real.cos (3 * π / 4) := by linarith
      rw [this]; ring
    rw [this, mul_zero]

theorem arcPt_vl_notMem_bdPlus (s : ℝ) {t : ℝ} (h0 : π / 2 < t) (hπ : t < π) :
    arcPt (HS.pole 2) (vl ψ s) t ∉ HS.piece 2 .bdPlus := by
  obtain ⟨c, hc, he⟩ := coe_rayNormalize_eq (arcVec_vl_ne (ψ := ψ) s t) (HS.pole 2)
  rintro ⟨-, h2⟩
  change 0 < ((rayNormalize _ _ : HS 2) : 𝕄).1 at h2
  rw [he, Prod.smul_fst, arcVec_vl, smul_eq_mul] at h2
  have hcos : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h0 (by linarith)
  nlinarith


/-- The data of `exists_link`, bundled. -/
structure LinkHyp (cs : ChartedSpace (Link (HS.pole 2)) L)
    (hcs : HasGroupoid L (gxGroupoid (GammaP (HS.pole 2)) (Link (HS.pole 2)))) (hL : IsCircle L)
    (E : ℝ → L) (ψ : ℝ → ℝ) : Prop where
  periodic : IsPeriodicCover E
  cont : Continuous ψ
  mono : StrictMono ψ
  add_one : ∀ s, ψ (s + 1) = GTilde.delta (ψ s)
  isDevAlong : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsDevAlong E
    (linkCover (HS.pole 2) θ₀ ∘ ψ)

variable (h : LinkHyp cs hcs hL E ψ)
include h

/-- The developing data. -/
def Δ : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).DevData :=
  dev h.periodic h.cont h.add_one h.isDevAlong

theorem coneAngle_eq_pi : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).coneAngle = π := by
  have e := GammaLinkCircle.coneAngle_eq (C := GammaLinkCircle.mk (HS.pole 2) cs hcs hL)
    (θ := θ₀) isOrientedTangent_θ₀ (isLiftedDev h.periodic h.cont h.mono h.add_one h.isDevAlong)
  rw [e, GTilde.angle_delta]
  ring

theorem not_isRegular : ¬ (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsRegular := fun hr => by
  have := hr.coneAngle_eq
  rw [coneAngle_eq_pi h] at this
  linarith [Real.pi_pos]

theorem isPositiveGlue_link : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).IsPositiveGlue :=
  (GammaLinkCircle.isPositiveGlue_iff_of_timelike minkQ_pole_lt_zero (not_isRegular h)).2
    (by rw [coneAngle_eq_pi h]; linarith [Real.pi_pos])

theorem hasType : (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).HasType (.timelike true π) :=
  ⟨θ₀, isOrientedTangent_θ₀, E, ψ, GTilde.delta,
    isLiftedDev h.periodic h.cont h.mono h.add_one h.isDevAlong,
    HS.region_eq_of_mem HS.pole_mem_hypPlus, by rw [GTilde.angle_delta]; ring⟩

theorem isCausal : (Δ h).suspStructure.IsCausal := by
  have ht := GammaLinkCircle.hasType_iff.1 (hasType h)
  refine GammaLinkCircle.isCausalLine_iff.2 ⟨?_, ?_⟩ (Δ h)
  · rw [ht]; exact fun h' => by cases h'
  · rw [ht]; exact fun h' => h'

theorem isPositiveGlue : (Δ h).suspStructure.IsPositiveGlue :=
  (Δ h).isPositiveGlue_iff.2 (isPositiveGlue_link h)

/-- Every regular point of `𝔢(L)` is `[E σ, t]` with `0 < t < π`. -/
theorem exists_mk (x : (Δ h).suspStructure.regOpens) :
    ∃ (σ : ℝ) (t : Icc (0 : ℝ) π), (x : BiSusp L) = BiSusp.mk (E σ) t ∧ 0 < (t : ℝ) ∧
      (t : ℝ) < π := by
  obtain ⟨τ, t, hx⟩ := BiSusp.mk_surjective (x : BiSusp L)
  obtain ⟨σ, rfl⟩ := h.periodic.surjective τ
  have h0 := BiSusp.notMem_poles_iff.1 x.2
  rw [← hx, BiSusp.ht_mk] at h0
  exact ⟨σ, t, hx.symm, h0⟩

/-- **The piece of a regular point of `𝔢(L)`**: that of its developed point. -/
theorem regRegion_eq (x : (Δ h).suspStructure.regOpens) {σ : ℝ} {t : Icc (0 : ℝ) π}
    (hx : (x : BiSusp L) = BiSusp.mk (E σ) t) (h0 : 0 < (t : ℝ)) (hπ : (t : ℝ) < π) :
    (Δ h).suspStructure.regRegion x = HS.region (arcPt (HS.pole 2) (vl ψ σ) t) := by
  have hc : @chartAt (HS 2) _ (Δ h).suspStructure.regOpens _
      (Δ h).suspStructure.regChartedSpace x x = (Δ h).suspStructure.chartFor x x := by
    show ((Δ h).suspStructure.chartFor x).subtypeRestr ⟨x⟩ x = _
    rw [OpenPartialHomeomorph.subtypeRestr_coe]
    rfl
  show HS.region (@chartAt (HS 2) _ (Δ h).suspStructure.regOpens _
    (Δ h).suspStructure.regChartedSpace x x) = _
  rw [hc]
  have hs : BiSusp.mk (E σ) t ∈ ((Δ h).suspStructure.chartFor x).source :=
    hx ▸ (Δ h).suspStructure.mem_chartFor_source x
  obtain ⟨g, hg⟩ := (Δ h).chart_eq ((Δ h).suspStructure.chartFor_mem x) h0 hπ hs
  rw [hx]
  have e : ((Δ h).suspStructure.chartFor x) (BiSusp.mk (E σ) t) =
      (g : Causal.Flat.lorentz 2) • arcPt (HS.pole 2) (vl ψ σ) t := hg.self_of_nhds t
  rw [e, HS.region_smul]


theorem regRegion_hypMinus_iff (x : (Δ h).suspStructure.regOpens) :
    (Δ h).suspStructure.regRegion x = .hypMinus ↔ 3 * π / 4 < BiSusp.ht (x : BiSusp L) := by
  obtain ⟨σ, t, hx, h0, hπ⟩ := exists_mk h x
  rw [regRegion_eq h x hx h0 hπ, ← HS.mem_piece_iff_region, arcPt_vl_mem_hypMinus_iff σ h0 hπ, hx,
    BiSusp.ht_mk]

theorem regRegion_bdMinus_iff (x : (Δ h).suspStructure.regOpens) :
    (Δ h).suspStructure.regRegion x = .bdMinus ↔ BiSusp.ht (x : BiSusp L) = 3 * π / 4 := by
  obtain ⟨σ, t, hx, h0, hπ⟩ := exists_mk h x
  rw [regRegion_eq h x hx h0 hπ, ← HS.mem_piece_iff_region, arcPt_vl_mem_bdMinus_iff σ h0 hπ, hx,
    BiSusp.ht_mk]

theorem regRegion_ne_bdPlus (x : (Δ h).suspStructure.regOpens)
    (hx' : π / 2 < BiSusp.ht (x : BiSusp L)) : (Δ h).suspStructure.regRegion x ≠ .bdPlus := by
  obtain ⟨σ, t, hx, h0, hπ⟩ := exists_mk h x
  rw [regRegion_eq h x hx h0 hπ]
  rw [hx, BiSusp.ht_mk] at hx'
  exact fun he => arcPt_vl_notMem_bdPlus σ hx' hπ (HS.mem_piece_iff_region.2 he)

/-- `D₋ = {t > 3π/4}`, the past hyperbolic region of `𝔢(L)` (the apex `−p̄` included). -/
def dM : Set (BiSusp L) := {x | 3 * π / 4 < BiSusp.ht x}

/-- `C₋ = {t = 3π/4}`, its circle of past photons. -/
def cM : Set (Δ h).suspStructure.regOpens := {x | BiSusp.ht (x : BiSusp L) = 3 * π / 4}

/-- The height `3π/4`. -/
def t₀ : Icc (0 : ℝ) π := ⟨3 * π / 4, by positivity, by linarith [Real.pi_pos]⟩

omit h in
theorem mk_t₀_notMem (σ : L) : BiSusp.mk σ t₀ ∉ BiSusp.poles L :=
  BiSusp.notMem_poles_iff.2 ⟨by show (0 : ℝ) < 3 * π / 4; positivity,
    by show 3 * π / 4 < π; linarith [Real.pi_pos]⟩

/-- `L → C₋`, `σ ↦ [σ, 3π/4]`. -/
def toCM (σ : L) : cM h := ⟨⟨BiSusp.mk σ t₀, mk_t₀_notMem σ⟩, rfl⟩

theorem continuous_toCM : Continuous (toCM h) :=
  ((BiSusp.continuous_mk'.comp (continuous_id.prodMk continuous_const)).subtype_mk _).subtype_mk _

theorem bijective_toCM : Function.Bijective (toCM h) := by
  refine ⟨fun σ σ' e => ?_, fun y => ?_⟩
  · have e' : BiSusp.mk σ t₀ = BiSusp.mk σ' t₀ := congrArg (fun z : cM h => ((z : _) : BiSusp L)) e
    rcases BiSusp.mk_eq_mk.1 e' with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 (by show (3 * π / 4 : ℝ) ≠ 0; positivity)
    · exact absurd h1 (by show (3 * π / 4 : ℝ) ≠ π; linarith [Real.pi_pos])
  · obtain ⟨τ, t, hy⟩ := BiSusp.mk_surjective ((y : _) : BiSusp L)
    have ht : t = t₀ := Subtype.ext (by
      have := y.2
      simp only [cM, mem_setOf_eq, ← hy, BiSusp.ht_mk] at this
      exact this)
    refine ⟨τ, Subtype.ext (Subtype.ext ?_)⟩
    rw [← hy, ht]
    rfl

/-- **`C₋` is a circle**: `L ≃ₜ C₋`. -/
def cMHomeo : L ≃ₜ cM h :=
  haveI : CompactSpace L := (Classical.choice hL).symm.compactSpace
  haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).t2Space_susp
  (continuous_toCM h).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (bijective_toCM h))

theorem cMHomeo_apply (σ : L) : cMHomeo h σ = toCM h σ := rfl

theorem photon : (Δ h).suspStructure.IsRegPhotonCircle (cM h) := by
  letI := (Δ h).suspStructure.regChartedSpace
  haveI := (Δ h).suspStructure.regHasGroupoid
  refine ⟨fun x hx => isPhoton_iff.2 (Or.inr ((regRegion_bdMinus_iff h x).2 hx)),
    fun x hx => ?_, ⟨(cMHomeo h).symm.trans (Classical.choice hL)⟩⟩
  have hU : {y : (Δ h).suspStructure.regOpens | π / 2 < BiSusp.ht (y : BiSusp L)} ∈ 𝓝 x :=
    (isOpen_lt continuous_const (BiSusp.continuous_ht.comp continuous_subtype_val)).mem_nhds
      (by show π / 2 < BiSusp.ht (x : BiSusp L); rw [hx]; linarith [Real.pi_pos])
  filter_upwards [hU] with y hy hph
  rcases isPhoton_iff.1 hph with h1 | h1
  · exact absurd h1 (regRegion_ne_bdPlus h y hy)
  · exact (regRegion_bdMinus_iff h y).1 h1

theorem adjacent (x : (Δ h).suspStructure.regOpens) (hx : x ∈ cM h) :
    (x : BiSusp L) ∈ closure (dM (L := L)) := by
  obtain ⟨σ, t, hxt, -, -⟩ := exists_mk h x
  have htt : (t : ℝ) = 3 * π / 4 := by
    have := hx; simp only [cM, mem_setOf_eq, hxt, BiSusp.ht_mk] at this; exact this
  set γ : ℝ → BiSusp L := fun τ => BiSusp.mk (E σ) (projIcc 0 π Real.pi_pos.le τ)
  have hγ : Continuous γ :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hmaps : MapsTo γ (Ioo (3 * π / 4) π) (dM (L := L)) := fun τ hτ => by
    show 3 * π / 4 < BiSusp.ht (γ τ)
    simp only [γ, BiSusp.ht_mk]
    rw [projIcc_of_mem _ ⟨by linarith [hτ.1, Real.pi_pos], hτ.2.le⟩]
    exact hτ.1
  have hcl : 3 * π / 4 ∈ closure (Ioo (3 * π / 4) π) := by
    rw [closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have := map_mem_closure hγ hcl hmaps
  convert this using 1
  rw [hxt]
  simp only [γ]
  congr 1
  apply Subtype.ext
  rw [projIcc_of_mem _ ⟨by positivity, by linarith [Real.pi_pos]⟩]
  exact htt

omit h in
theorem closure_dM_subset : closure (dM (L := L)) ⊆ {x : BiSusp L | 3 * π / 4 ≤ BiSusp.ht x} :=
  closure_minimal (fun _ hx => show 3 * π / 4 ≤ _ from le_of_lt hx) (isClosed_le continuous_const BiSusp.continuous_ht)

theorem sing_eq :
    haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
    (Δ h).suspStructure.sing ∩ closure (dM (L := L)) = range ![BiSusp.south L] := by
  haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
  have hs : BiSusp.ht (BiSusp.south L) = π := rfl
  ext x
  constructor
  · rintro ⟨hp, hc⟩
    have h1 := closure_dM_subset hc
    rcases hp with h0 | hπ
    · simp only [mem_setOf_eq, h0] at h1; linarith [Real.pi_pos]
    · exact ⟨0, (BiSusp.eq_south_of_ht hπ).symm⟩
  · rintro ⟨j, rfl⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    refine ⟨Or.inr hs, subset_closure ?_⟩
    show 3 * π / 4 < BiSusp.ht (BiSusp.south L)
    rw [hs]; linarith [Real.pi_pos]


omit h in
/-- **The past photon over `s`**: `[(−1, e^{iπψ(s)})] = ι₋(proj ((ψ(s) + 1)/2))` (`ℝP¹ ≅ ∂ℍ²₋`,
`ℝz ↦ −[(|z|², z²)]`). -/
theorem arcPt_vl_t₀ (s : ℝ) :
    arcPt (HS.pole 2) (vl ψ s) (3 * π / 4) =
      (rp1ToBdMinus (RP1.proj ((ψ s + 1) / 2)) : HS 2) := by
  have hc : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hs : Real.sin (3 * π / 4) = Real.sqrt 2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hw : ((rp1ToBdMinus (RP1.proj ((ψ s + 1) / 2)) : HS 2) : 𝕄) = Real.sqrt 2 • arcVec (HS.pole 2) (vl ψ s) (3 * π / 4) := by
    have e : ((RP1.proj ((ψ s + 1) / 2) : RP1) : ℂ) = -(Circle.exp (π * ψ s) : ℂ) := by
      rw [← coe_exp_add_one]
      show Circle.exp (2 * π * ((ψ s + 1) / 2)) = (Circle.exp (π * (ψ s + 1)) : ℂ)
      congr 2; ring
    rw [coe_rp1ToBdMinus, coe_neg_hs, coe_rp1ToBdPlus, e, arcVec_vl, hc, hs]
    have h2' : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    apply mink3_ext
    · simp only [Prod.fst_neg, mink3_fst, Prod.smul_fst, smul_eq_mul]
      linear_combination (1 / 2 : ℝ) * h2'
    · simp [Vacuum.cRepr, Circle.coe_exp]
      linear_combination (-(Complex.exp (π * ψ s * Complex.I)).re / 2) * h2'
    · simp [Vacuum.cRepr, Circle.coe_exp]
      linear_combination (-(Complex.exp (π * ψ s * Complex.I)).im / 2) * h2'
  have hn : ‖((rp1ToBdMinus (RP1.proj ((ψ s + 1) / 2)) : HS 2) : 𝕄)‖ = 1 := norm_raySphere _
  rw [arcPt, ← rayNormalize_smul_of_pos _ (arcVec_vl_ne s _) (Real.sqrt_pos.2 two_pos), ← hw]
  apply Subtype.ext
  rw [coe_rayNormalize _ (fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn), hn,
    inv_one, one_smul]


/-- The covering `ℝ → C₋`, `s ↦ [E s, 3π/4]`. -/
def eM : ℝ → cM h := cMHomeo h ∘ E

theorem isPeriodicCover_eM : IsPeriodicCover (eM h) :=
  ⟨h.periodic.isCoveringMap.homeomorph_comp (cMHomeo h),
    (cMHomeo h).surjective.comp h.periodic.surjective,
    fun s => by simp only [eM, Function.comp_apply, h.periodic.add_one],
    fun s t e => h.periodic.fiber s t ((cMHomeo h).injective e)⟩

theorem coe_eM (s : ℝ) : (((eM h s : cM h) : (Δ h).suspStructure.regOpens) : BiSusp L) =
    BiSusp.mk (E s) t₀ := rfl

/-- **The lifted holonomy of `C₋` is `R̃(π)`**: the lift `D(s) = (ψ(s) + 1)/2` of the developing
map of the structure from the hyperbolic side; `ψ(s + 1) = ψ(s) + 1` (lifted holonomy `δ` of `L`,
link angle `2π`), so `D(s + 1) = D(s) + 1/2`: angle `π`, the cone angle (DEC-217: the visual
structure halves the link's angle). -/
theorem hasLiftedHolonomy : @HasLiftedHolonomy (cM h) _ (photon h).rp1 (GTilde.rot π) := by
  letI := (Δ h).suspStructure.regChartedSpace
  haveI := (Δ h).suspStructure.regHasGroupoid
  letI := (photon h).rp1
  have ht0 : (0 : ℝ) < (t₀ : ℝ) := by show (0 : ℝ) < 3 * π / 4; positivity
  have htπ : (t₀ : ℝ) < π := by show 3 * π / 4 < π; linarith [Real.pi_pos]
  refine ⟨eM h, fun s => (ψ s + 1) / 2, isPeriodicCover_eM h,
    (h.cont.add continuous_const).div_const _,
    fun a b hab => by have := h.mono hab; simp only; linarith, fun s => ?_, fun s => ?_⟩
  · have hxs : BiSusp.mk (E s) t₀ ∈
        ((Δ h).suspStructure.chartFor ((eM h s : cM h) : (Δ h).suspStructure.regOpens)).source :=
      (Δ h).suspStructure.mem_chartFor_source _
    obtain ⟨g, hg⟩ := (Δ h).chart_eq ((Δ h).suspStructure.chartFor_mem _) ht0 htπ hxs
    have hcont : Continuous fun s' => BiSusp.mk (E s') t₀ :=
      BiSusp.continuous_mk'.comp (h.periodic.isCoveringMap.continuous.prodMk continuous_const)
    have hsrc : ∀ᶠ s' in 𝓝 s, BiSusp.mk (E s') t₀ ∈
        ((Δ h).suspStructure.chartFor ((eM h s : cM h) : (Δ h).suspStructure.regOpens)).source :=
      hcont.continuousAt.eventually ((OpenPartialHomeomorph.open_source _).mem_nhds hxs)
    refine ⟨(pslEquivLorentz.symm (g : Causal.Flat.lorentz 2))⁻¹, ?_⟩
    filter_upwards [hg, hsrc] with s' h1 h2
    have hy : ((eM h s' : cM h) : (Δ h).suspStructure.regOpens) ∈
        (chartAt (HS 2) ((eM h s : cM h) : (Δ h).suspStructure.regOpens)).source := by
      show _ ∈ (((Δ h).suspStructure.chartFor _).subtypeRestr _).source
      rw [OpenPartialHomeomorph.subtypeRestr_source]
      exact h2
    have e1 := IsPhotonCircle.coe_rp1ToBdMinus_chartAt (photon h)
      (fun y hy => (regRegion_bdMinus_iff h y).2 hy) (eM h s) (eM h s') hy
    have e2 : chartAt (HS 2) ((eM h s : cM h) : (Δ h).suspStructure.regOpens)
        ((eM h s' : cM h) : (Δ h).suspStructure.regOpens) =
        ((Δ h).suspStructure.chartFor ((eM h s : cM h) : (Δ h).suspStructure.regOpens))
          (BiSusp.mk (E s') t₀) := by
      show (((Δ h).suspStructure.chartFor _).subtypeRestr _) _ = _
      rw [OpenPartialHomeomorph.subtypeRestr_coe]
      rfl
    have h1' : ((Δ h).suspStructure.chartFor ((eM h s : cM h) : (Δ h).suspStructure.regOpens))
        (BiSusp.mk (E s') t₀) = (g : Causal.Flat.lorentz 2) • arcPt (HS.pole 2) (vl ψ s') t₀ :=
      h1 t₀
    rw [e2, h1', show ((t₀ : ℝ)) = 3 * π / 4 from rfl, arcPt_vl_t₀, smul_rp1ToBdMinus] at e1
    have e3 := rp1ToBdMinus.injective (Subtype.ext e1)
    simp only [Function.comp_apply]
    rw [e3, inv_smul_smul]
  · show (ψ (s + 1) + 1) / 2 = GTilde.rot π ((ψ s + 1) / 2)
    rw [h.add_one, GTilde.delta_apply, GTilde.rot_apply]
    field_simp


/-! #### `D₋` is a disc -/

/-- The polar cap `{y ∈ 𝕊² : y₀ < −√2/2}` is the disc of radius `√2/2` of `ℂ`. -/
def capHomeo :
    {y : Sph2 // (y : Euc3).fst < -(Real.sqrt 2 / 2)} ≃ₜ Metric.ball (0 : ℂ) (Real.sqrt 2 / 2) where
  toFun y := ⟨(y.1 : Euc3).snd, by
    have hn := norm_polarSum_sq (y.1 : Euc3)
    rw [norm_raySphere] at hn
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hf := y.2
    rw [Metric.mem_ball, dist_zero_right]
    have h3 : (Real.sqrt 2 / 2) ^ 2 < (y.1 : Euc3).fst ^ 2 := by
      have := pow_lt_pow_left₀ (show Real.sqrt 2 / 2 < -(y.1 : Euc3).fst by linarith)
        (by positivity) two_ne_zero
      rwa [neg_sq] at this
    have : ‖(y.1 : Euc3).snd‖ ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this⟩
  invFun z := ⟨⟨WithLp.toLp 2 (-Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2), (z : ℂ)), by
      have hz : ‖(z : ℂ)‖ < Real.sqrt 2 / 2 := mem_ball_zero_iff.1 z.2
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h1 : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 := by nlinarith [norm_nonneg (z : ℂ)]
      rw [mem_sphere_zero_iff_norm]
      have := norm_toLp_sq (W := ℂ) (-Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2)) (z : ℂ)
      rw [neg_sq, Real.sq_sqrt h1, sub_add_cancel] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this⟩, by
    have hz : ‖(z : ℂ)‖ < Real.sqrt 2 / 2 := mem_ball_zero_iff.1 z.2
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    show -Real.sqrt (1 - ‖(z : ℂ)‖ ^ 2) < -(Real.sqrt 2 / 2)
    rw [neg_lt_neg_iff, Real.lt_sqrt (by positivity)]
    nlinarith [norm_nonneg (z : ℂ)]⟩
  left_inv y := by
    have hn := norm_polarSum_sq (y.1 : Euc3)
    rw [norm_raySphere, one_pow] at hn
    have hf := y.2
    have hneg : (y.1 : Euc3).fst < 0 := lt_trans hf (by
      rw [neg_lt_zero]; positivity)
    have e : Real.sqrt (1 - ‖(y.1 : Euc3).snd‖ ^ 2) = -(y.1 : Euc3).fst := by
      rw [show 1 - ‖(y.1 : Euc3).snd‖ ^ 2 = (y.1 : Euc3).fst ^ 2 by linarith, Real.sqrt_sq_eq_abs,
        abs_of_neg hneg]
    apply Subtype.ext; apply Subtype.ext
    show WithLp.toLp 2 (-Real.sqrt (1 - ‖(y.1 : Euc3).snd‖ ^ 2), (y.1 : Euc3).snd) = (y.1 : Euc3)
    rw [e, neg_neg]
    rfl
  right_inv z := rfl
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2
    ((WithLp.prod_continuous_ofLp 2 ℝ ℂ |>.snd).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := Topology.IsInducing.subtypeVal.continuous_iff.2
    (Topology.IsInducing.subtypeVal.continuous_iff.2
      ((WithLp.prod_continuous_toLp 2 ℝ ℂ).comp (Continuous.prodMk
        ((continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)).sqrt.neg)
        continuous_subtype_val)))


omit h in
theorem mem_dM_iff (φ : L ≃ₜ Circle) (x : BiSusp L) :
    x ∈ dM (L := L) ↔ ((BiSusp.homeomorphSph2 φ x : Sph2) : Euc3).fst < -(Real.sqrt 2 / 2) := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  have hc : Real.cos (3 * π / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  show 3 * π / 4 < (t : ℝ) ↔ Real.cos t < -(Real.sqrt 2 / 2)
  rw [← hc]
  constructor
  · intro ht
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) t.2.2 ht
  · intro ht
    by_contra hn
    rw [not_lt] at hn
    exact absurd ht (not_lt.2 (Real.cos_le_cos_of_nonneg_of_le_pi t.2.1
      (by linarith [Real.pi_pos]) hn))

/-- **`D₋` is an open disc.** -/
theorem isOpenDisc_dM : IsOpenDisc (dM (L := L)) := by
  obtain ⟨φ⟩ := hL
  exact ⟨Real.sqrt 2 / 2, by positivity,
    ⟨((BiSusp.homeomorphSph2 φ).subtype (mem_dM_iff φ)).trans capHomeo⟩⟩


theorem not_isRegular_antipode :
    ¬ (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).antipode.IsRegular := fun hr => by
  have := hr.coneAngle_eq
  rw [GammaLinkCircle.coneAngle_antipode, coneAngle_eq_pi h] at this
  linarith [Real.pi_pos]

/-- **`−p̄` is a time-like singularity of cone angle `π`** (its link `L⁻`). -/
theorem isConePoint_south :
    haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
    (Δ h).suspStructure.IsConePoint (BiSusp.south L) π := by
  haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
  refine ⟨L, inferInstance, (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).antipode,
    (Δ h).isApexLink_south, ?_, not_isRegular_antipode h, ?_⟩
  · rw [GammaLinkCircle.minkQ_antipode_pt]; exact minkQ_pole_lt_zero
  · rw [GammaLinkCircle.coneAngle_antipode, coneAngle_eq_pi h]

/-- **The instance**: `𝔢(L)` for the elliptic circle `L = ℝ/⟨δ⟩` at the pole (cone angle `π`),
`D₋ = {t > 3π/4}` (a disc with the one cone point `−p̄`), `C₋ = {t = 3π/4}`, `a = 1`,
`P₁ = R̃(π)`, `hol̃(C₋) = R̃(π)`, (N) by `GX.relationN_one`. -/
def coneG : TheoremGData (BiSusp L) :=
  haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
  { A := (Δ h).suspStructure
    isSingular := (Δ h).isSingularHSSurface
    sphere := ⟨BiSusp.homeomorphSph2 (Classical.choice hL)⟩
    positive := isPositiveGlue h
    causal := isCausal h
    dMinus := dM (L := L)
    isOpen_dMinus := isOpen_lt continuous_const BiSusp.continuous_ht
    past := fun x hx => (regRegion_hypMinus_iff h x).2 hx
    maximal := fun x _ hr => (regRegion_hypMinus_iff h x).1 hr
    cMinus := cM h
    photon := photon h
    pastPhotons := fun x hx => (regRegion_bdMinus_iff h x).2 hx
    adjacent := adjacent h
    a := 1
    pts := ![BiSusp.south L]
    pts_injective := Function.injective_of_subsingleton _
    kind := ![SingKind.cone π]
    sing_eq := sing_eq h
    cone := fun j θ hj => by
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      have hθ : θ = π := by
        have : SingKind.cone π = SingKind.cone θ := hj
        injection this with e
        exact e.symm
      subst hθ
      refine ⟨?_, isConePoint_south h⟩
      show 3 * π / 4 < BiSusp.ht (BiSusp.south L)
      show 3 * π / 4 < π
      linarith [Real.pi_pos]
    cusp := fun j hj => by
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      exact absurd hj (by simp)
    disc := by
      rw [show {x | ∃ j, (![SingKind.cone π] : Fin 1 → SingKind) j = .cusp ∧
          (![BiSusp.south L] : Fin 1 → BiSusp L) j = x} = ∅ from
        eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => by
          have hj0 : j = 0 := Subsingleton.elim _ _
          subst hj0
          exact absurd hj (by simp), union_empty]
      exact isOpenDisc_dM h
    P := ![GTilde.rot π]
    isLift := fun j => by
      have hj0 : j = 0 := Subsingleton.elim _ _
      subst hj0
      exact GTilde.isRotLift_rot π
    hol := GTilde.rot π
    hasLiftedHolonomy := hasLiftedHolonomy h
    relationN := relationN_one _ }

end Link


theorem isElliptic_rot_pi : GTilde.IsElliptic (GTilde.rot π) := by
  show PSL2.trSq (GTilde.toPSL (GTilde.rot π)) < 4
  rw [GTilde.toPSL_rot, PSL2.trSq_mk]
  simp [slRot, Matrix.trace_fin_two]

/-- **Non-vacuity of the elliptic row** (the dispatch's instance): `𝔢(L)`, `L` the elliptic
circle of cone angle `π` at the pole, is a positive causal singular HS-sphere whose past
hyperbolic region is a disc with one cone point (`a = 1`); `P_in = hol̃(C₋) = R̃(π)` is elliptic,
the real angle of `C₋` is `π`, and the end column's conclusion `0 < Θ₋ < 2π` holds, obtained from
`GX.TheoremGData.end_elliptic`. -/
theorem theoremG_cone :
    ∃ (L : Type) (_ : TopologicalSpace L) (G : TheoremGData (BiSusp L)),
      G.a = 1 ∧ (∀ j, G.kind j = .cone π) ∧ G.hol = GTilde.rot π ∧ GTilde.IsElliptic G.hol ∧
      @HasRealAngle G.cMinus _ G.photon.rp1 π ∧
      ∀ Θ, @HasRealAngle G.cMinus _ G.photon.rp1 Θ → 0 < Θ ∧ Θ < 2 * π := by
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ := exists_link
  have h : LinkHyp cs hcs hL E ψ := ⟨hE, hψc, hψm, hψf, hdev⟩
  refine ⟨L, inferInstance, coneG h, rfl, fun j => ?_, rfl, isElliptic_rot_pi,
    ⟨_, hasLiftedHolonomy h, (GTilde.angle_rot π).symm⟩,
    ((coneG h).end_elliptic isElliptic_rot_pi).1⟩
  change Fin 1 at j
  have hj0 : j = 0 := Subsingleton.elim _ _
  subst hj0
  rfl

end ConeInst

end GX
