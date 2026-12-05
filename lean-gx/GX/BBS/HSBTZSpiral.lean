import GX.BBS.HSBTZGauge
import GX.BBS.HSIsotropicApexLeaf
import GX.BBS.LinkDeterminesDescent

/-!
# BBS, research: at a BTZ-like apex `p̄` of `𝔢(L)`, every isotropic leaf through a point of the gauge band reaches `p̄` while its point of `L` turns infinitely often (the spiral of l.2029–2030)

Target `T-bbs-btz-spiral` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N53 § 3),
after `T-bbs-btz-gauge` (`GX.BBS.HSBTZGauge`). `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`.
Imports strict `GX.BBS` modules only (`HSBTZGauge`, `HSIsotropicApexLeaf`, `LinkDeterminesDescent`;
no `Causal.*`, DEC-33).

No label is marked: the sentence of l.2029–2031 has no label. Its index `+1` (l.2031) is not
asked (no winding number in the library).

> Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of each of these
> foliations spiral around $x$. They thus define two singular oriented foliations $\cF_{1}$,
> $\cF_{2}$, where the singularities are precisely the BTZ-like singularitie, \textit{i.e.}
> hyperbolic time-like ones, and have degree $+1$. (l.2029–2031)

## Main declarations (all proved, 0 `sorry`)

Throughout `p = C.pt ∈ dS²`, `p̂ = dsHat p`, `κ² = 1` the side (`κ = −1`: `.btzFuture`, the
regular points near `p̄` in the past of `p`; `κ = 1`: `.btzPast`), `ε² = 1` the foliation.

* **(1) The HS² half.** `GX.dirOf_of_dsHat_sub`: if `κ (ŷ − p̂)` is future time-like, so is the
  direction of `y` at `p` (`GX.isFutureTimelike_perpLin_of_dsHat_sub`). Along the leaf of `σ` read
  toward `p̄`, `v ↦ isoCurve ε σ (−κ v)`, the gauge is `β(σ) − κ v k` (`GX.dsGauge_isoCurve_neg`,
  slope `GX.spiralSlope`, `κ k > 0`: `GX.spiralSlope_pos`); up to `v* = GX.spiralEnd`, the leaf
  stays in the `κ`-cone of `p` with gauge `> 1` (`GX.isoCurve_cone`), and it never meets `p`
  (`GX.isoCurve_ne_of_cone`).
* **(2) The developed directions inverted.** `GX.GammaLinkCircle.DevData.d_injective` (developed
  directions all `κ`-time-like ⇒ `Δ.d` injective: otherwise a lift sweeps a full turn);
  `…exists_lift_of_cone`: a continuous family of `κ`-time-like directions lifts continuously to
  `ℝ` when every such direction is developed; `…dirs_btzFuture`, `…dirs_btzPast`: the BTZ-like
  types give both (`…mem_range_d_of_hasType`, through `HasType.pairType`).
* **(3) The leaf in cone coordinates.** `…exists_cone_lift`: continuous `S, T` with
  `[cos T p + sin T w(S r)] = isoCurve ε σ₀ (−κ v(r))`, `v = GX.spiralParam v*`, `0 < T < π`.
  Its arcs: `…local_arcs` (one chart near every `r`, `…exists_chart_ray`;
  `GX.SingularHSStructure.isoFutArc_of_param`), `…chain_arcs` (chains, `rel_of_local_Icc`).
  Its limit: `…tendsto_zero_of_gauge` (gauge `→ 1` ⇒ `T → 0`, the uniform comparison without a
  band), `GX.GammaLinkCircle.tendsto_apexNorth_of_ht` (height `→ 0` ⇒ `→ p̄`),
  `…tendsto_abs_of_ne` (`|S| → ∞`: the developed points tend to a point `≠ p` of the light cone of
  `p`), `GX.tendsto_atTop_or_atBot_of_abs` (one end).
* **(4) The spiral.** `…IsGaugeBand.exists_leafRay` (the `κ`-parametrised core, DEC-214);
  `…IsGaugeBand.spiral_btzFuture`, `…IsGaugeBand.spiral_btzPast`: from every point `x` of a gauge
  band, for each `ε`, a continuous leaf `c : ℝ → 𝔢(L)`, `c 0 = x`, locally a future (resp. past)
  arc and between any `r₁ ≤ r₂` a chain of them, the gauge strictly decreasing to `1`, the height
  to `0`, `c r → p̄`, and the lift `S` of its point of `L` (`c r = [E(S r), t]`) running to an end
  of `ℝ`; `…spiral_btzFuture_Ico`, `…spiral_btzPast_Ico`: the same as a ray on `[0, 1)`
  (`GX.unitToRay`, `GX.ray_Ico`).
* **Instances.** `GX.btzSpiral_instance_btzFuture`, `GX.btzSpiral_instance_btzPast`: at
  `p₀ = isoBasePt`, a circle of each type, and for every `Δ` and both `ε` a band, a point of it
  and its spiralling leaf.

## Hypothesis checklist

| roadmap block / N53 § 3 | here |
|---|---|
| BTZ-like apex `p̄`, `.btzFuture` / `.btzPast`, every `Δ` | ✓ `C.HasType`, every `Δ : C.DevData` |
| every leaf of each foliation through a regular point of the band `0 < ht < t₀` | ✓ every `ε`, every `x` of every band `IsGaugeBand κ t₀` |
| a continuous leaf ray `c : [0, 1) → BiSusp L` from `x` | ✓ (`…_Ico`); also the whole line `c : ℝ → BiSusp L`, `r ≥ 0` the ray |
| every compact piece a chain of future (resp. past) arcs | ✓ `IsoFutLeafRel` between any two parameters, and locally single arcs |
| `c τ → p̄` as `τ → 1` | ✓ (`C.apexNorth`), with height `→ 0` and gauge `↘ 1` |
| its lifted point of `L` runs to an end of `ℝ` | ✓ `Tendsto S atTop atTop ∨ Tendsto S atTop atBot`, `c r = [E(S r), t]` |
| the index `+1` (l.2031) | not asked (SCOPE (b)) |
| instance: both types at `isoBasePt` | ✓ every `Δ`, both `ε` |

## SCOPE (disclosed)

* **(a) Definitional choices** (DEC-213): « spiral around `x` » is read as the block reads it: the
  leaf converges to `p̄` while its lifted point of `L` runs to an end of `ℝ` (so its point of
  `L = ℝ/ℤ`-image turns infinitely often). Which end (the sense of turning) is not determined
  here. The leaf ray is parametrised by `r ∈ [0, ∞)` (and `[0, 1)` through `τ ↦ τ/(1 − τ)`); its
  continuation for `r < 0` is a leaf too, not claimed to stay in the band.
* **(b) Not here.** The index `+1` of the singular foliations (a winding number); the global
  foliations `𝓕₁, 𝓕₂` of a singular HS-surface (l.2030); the apex `−p̄`; that the leaf through `x`
  is unique (forward uniqueness of leaves is `GX.BBS.HSIsotropicTotal`'s, under `T2Space`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` chain only.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The HS² half -/

section HS2

variable {p : HS 2}

/-- `p = √Q(p) · p̂` for `p ∈ dS²`. -/
theorem coe_eq_sqrt_smul_dsHat {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    (σ : 𝕄) = Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)) • dsHat σ := by
  have hq : 0 < Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)) := Real.sqrt_pos.2 hσ
  rw [dsHat, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]

/-- **The direction of `y` at `p` is read by `ŷ − p̂`**: if `κ (ŷ − p̂)` is future time-like
(`κ² = 1`), so is `κ` times the `p`-orthogonal part `perpLin p y`. -/
theorem isFutureTimelike_perpLin_of_dsHat_sub (hp : p ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat y - dsHat p))) :
    Causal.Flat.IsFutureTimelike (κ • perpLin p (y : 𝕄)) := by
  set a := dsHat y with ha
  set b := dsHat p with hb
  set β := Causal.Flat.minkB a b with hβ
  have hQa : Causal.Flat.minkQ a = 1 := minkQ_dsHat hy
  have hQb : Causal.Flat.minkQ b = 1 := minkQ_dsHat hp
  have hBa : Causal.Flat.minkB a a = 1 := by rw [← Causal.Flat.minkQ_eq_minkB, hQa]
  have hBb : Causal.Flat.minkB b b = 1 := by rw [← Causal.Flat.minkQ_eq_minkB, hQb]
  have hBba : Causal.Flat.minkB b a = β := Causal.Flat.minkB_comm _ _
  set rp := Real.sqrt (Causal.Flat.minkQ (p : 𝕄)) with hrp
  set ry := Real.sqrt (Causal.Flat.minkQ (y : 𝕄)) with hry
  have hrp0 : 0 < rp := Real.sqrt_pos.2 hp
  have hry0 : 0 < ry := Real.sqrt_pos.2 hy
  have hp' : (p : 𝕄) = rp • b := coe_eq_sqrt_smul_dsHat hp
  have hy' : (y : 𝕄) = ry • a := coe_eq_sqrt_smul_dsHat hy
  have hP : Causal.Flat.minkQ (p : 𝕄) = rp ^ 2 := by
    rw [hp', Causal.Flat.minkQ_smul, hQb, mul_one]
  -- `κ perpLin p y = (ry rp²) · κ (ŷ − β p̂)`
  have hperp : κ • perpLin p (y : 𝕄) = (ry * rp ^ 2) • (κ • (a - β • b)) := by
    rw [perpLin_apply, hP, hy', hp', Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      hBba]
    module
  have hv := h
  set v := κ • (a - b) with hv_def
  set w := κ • (a - β • b) with hw_def
  have hQv : Causal.Flat.minkQ v = 2 - 2 * β := by
    rw [hv_def, Causal.Flat.minkQ_smul, hκ, one_mul, Causal.Flat.minkQ_eq_minkB]
    simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right]
    rw [hBa, hBb, hBba]; ring
  have hβ1 : 1 < β := by have := h.2; rw [hQv] at this; linarith
  have hQw : Causal.Flat.minkQ w = 1 - β ^ 2 := by
    rw [hw_def, Causal.Flat.minkQ_smul, hκ, one_mul, Causal.Flat.minkQ_eq_minkB]
    simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
    rw [hBa, hBb, hBba]; ring
  have hBwv : Causal.Flat.minkB w v = 1 - β ^ 2 := by
    rw [hw_def, hv_def]
    simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right]
    rw [hBa, hBb, hBba]
    linear_combination (1 - β ^ 2) * hκ
  have hw : Causal.Flat.IsFutureTimelike w :=
    Causal.Flat.isFutureTimelike_of_minkB_neg (by rw [hQw]; nlinarith)
      ⟨hv.1.le, hv.2.le⟩ (by rw [hBwv]; nlinarith)
  rw [hperp]
  exact isFutureTimelike_smul_pos hw (by positivity)

/-- `y ≠ ±p` and its direction at `p` is `κ`-time-like, when `κ (ŷ − p̂)` is future time-like. -/
theorem dirOf_of_dsHat_sub (hp : p ∈ HS.piece 2 .deSitter) {κ : ℝ} (hκ : κ ^ 2 = 1) {y : HS 2}
    (hy : y ∈ HS.piece 2 .deSitter) (h : Causal.Flat.IsFutureTimelike (κ • (dsHat y - dsHat p))) :
    tpMk p (y : 𝕄) ≠ 0 ∧ Causal.Flat.IsFutureTimelike (κ • dsProj p (dirOf p (y : 𝕄))) := by
  have hperp := isFutureTimelike_perpLin_of_dsHat_sub hp hκ hy h
  have hne : tpMk p (y : 𝕄) ≠ 0 := by
    intro h0
    have h1 : perpLin p (y : 𝕄) = 0 := by rw [← dsProj_mk, h0, map_zero]
    rw [h1, smul_zero] at hperp
    exact lt_irrefl _ hperp.1
  refine ⟨hne, ?_⟩
  rw [dsProj_dirOf p hne, smul_comm]
  exact isFutureTimelike_smul_pos hperp (inv_pos.2 (norm_pos_iff.2 hne))

/-- For two points of the hyperboloid, `Q(a − b) = 2 − 2 B(a, b)`. -/
theorem minkQ_dsHat_sub {y : HS 2} (hy : y ∈ HS.piece 2 .deSitter)
    (hp : p ∈ HS.piece 2 .deSitter) :
    Causal.Flat.minkQ (dsHat y - dsHat p) = 2 - 2 * dsGauge p y := by
  have hQa := minkQ_dsHat hy
  have hQb := minkQ_dsHat hp
  rw [Causal.Flat.minkQ_eq_minkB] at hQa hQb ⊢
  simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right]
  rw [hQa, hQb, Causal.Flat.minkB_comm (dsHat p) (dsHat y), dsGauge]
  ring

/-- **The slope of the gauge along the `ε`-leaf of `σ`**: `B(n, p̂)/√Q(σ)`, `n = isoDir ε σ`
(`dsGauge_isoCurve`). -/
def spiralSlope (p : HS 2) (ε : ℝ) (σ : HS 2) : ℝ :=
  (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)

/-- **The parameter at which the leaf reaches the gauge `1`**: `v* = (β(σ) − 1)/(κ k)`, the
leaf being read as `v ↦ isoCurve ε σ (−κ v)`. -/
def spiralEnd (p : HS 2) (κ ε : ℝ) (σ : HS 2) : ℝ :=
  (dsGauge p σ - 1) / (κ * spiralSlope p ε σ)

section Leaf

variable {κ ε : ℝ} {σ : HS 2}

theorem dsGauge_isoCurve' (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (u : ℝ) :
    dsGauge p (isoCurve ε σ u) = dsGauge p σ + u * spiralSlope p ε σ :=
  dsGauge_isoCurve hε hσ u

/-- `B(n, κ (σ̂ − p̂)) = −κ B(n, p̂)`. -/
theorem minkB_isoDir_sub (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) :
    Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (κ • (dsHat σ - dsHat p)) =
      -(κ * Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)) := by
  rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, minkB_isoDir_dsHat hε hσ]
  ring

theorem spiralSlope_pos (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) :
    0 < κ * spiralSlope p ε σ := by
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)
  have hneg := Causal.Flat.minkB_neg_of_future hn.1 hn.2.2.1 h
  rw [minkB_isoDir_sub hε hσ] at hneg
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hσ))
  rw [spiralSlope, mul_left_comm]
  exact mul_pos hk (by linarith)

theorem one_lt_dsGauge_of_dsHat_sub (hκ : κ ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {y : HS 2} (hy : y ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat y - dsHat p))) : 1 < dsGauge p y := by
  have h2 := h.2
  rw [Causal.Flat.minkQ_smul, hκ, one_mul, minkQ_dsHat_sub hy hp] at h2
  linarith

theorem spiralEnd_pos (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) : 0 < spiralEnd p κ ε σ :=
  div_pos (by linarith [one_lt_dsGauge_of_dsHat_sub hκ hp hσ h]) (spiralSlope_pos hε hσ h)

/-- **The gauge along the leaf read toward `p̄`**: `β(isoCurve ε σ (−κ v)) = β(σ) − κ v k`. -/
theorem dsGauge_isoCurve_neg (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (v : ℝ) :
    dsGauge p (isoCurve ε σ (-κ * v)) = dsGauge p σ - v * (κ * spiralSlope p ε σ) := by
  rw [dsGauge_isoCurve' hε hσ]; ring

/-- **Before `v*` the leaf stays in the `κ`-cone of `p`**: for `v < v*`, `y = isoCurve ε σ (−κ v)`
lies in `dS²`, `κ (ŷ − p̂)` is future time-like, and its gauge is `β(σ) − κ v k > 1`. -/
theorem isoCurve_cone (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) {v : ℝ}
    (hv : v < spiralEnd p κ ε σ) :
    isoCurve ε σ (-κ * v) ∈ HS.piece 2 .deSitter ∧
      Causal.Flat.IsFutureTimelike (κ • (dsHat (isoCurve ε σ (-κ * v)) - dsHat p)) ∧
      1 < dsGauge p (isoCurve ε σ (-κ * v)) := by
  set y := isoCurve ε σ (-κ * v) with hy_def
  have hy : y ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσ _
  have hk := spiralSlope_pos hε hσ h
  have hβ : 1 < dsGauge p y := by
    rw [hy_def, dsGauge_isoCurve_neg hε hσ]
    have : v * (κ * spiralSlope p ε σ) < dsGauge p σ - 1 := by
      have := (lt_div_iff₀ hk).1 hv
      linarith
    linarith
  refine ⟨hy, ?_, hβ⟩
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)
  have hQ : Causal.Flat.minkQ (κ • (dsHat y - dsHat p)) < 0 := by
    rw [Causal.Flat.minkQ_smul, hκ, one_mul, minkQ_dsHat_sub hy hp]; linarith
  refine Causal.Flat.isFutureTimelike_of_minkB_neg hQ hn.1 ?_
  have hyn : Causal.Flat.minkB (dsHat y) (isoDir ε (σ : 𝕄)) = 0 := by
    rw [hy_def, dsHat_isoCurve hε hσ, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left,
      Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hn.2.1, hn.2.2.2]
    ring
  have h0 := Causal.Flat.minkB_neg_of_future hn.1 hn.2.2.1 h
  rw [minkB_isoDir_sub hε hσ] at h0
  rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_sub_left, hyn,
    Causal.Flat.minkB_comm (dsHat p)]
  linarith

/-- **The leaf of `σ` misses `p`** (at `v*` it reaches a point of the light cone of `p`, not `p`). -/
theorem isoCurve_ne_of_cone (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) (u : ℝ) :
    isoCurve ε σ u ≠ p := by
  intro he
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)
  have h1 : dsHat p = dsHat σ + ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * u) •
      isoDir ε (σ : 𝕄) := by
    rw [← he, dsHat_isoCurve hε hσ, smul_add, smul_smul, dsHat]
  have h2 : dsHat σ - dsHat p = -(((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * u) •
      isoDir ε (σ : 𝕄)) := by rw [h1]; abel
  have h3 := h.2
  rw [h2, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_neg, Causal.Flat.minkQ_smul, hn.2.1] at h3
  simp at h3

end Leaf

end HS2

/-! ## 2. The developed directions of a BTZ-like circle, inverted -/

section Lift

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The developing map is injective when every developed direction is `κ`-time-like**: two
parameters with one direction would make the lift `D` sweep a full turn, so `−d(s)` would be
developed too, which is not `κ`-time-like. -/
theorem d_injective (Δ : C.DevData) {κ : ℝ}
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s))) :
    Function.Injective Δ.d := by
  obtain ⟨θ, -⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, -⟩ := Δ.exists_lift θ
  have hdl : IsLocalHomeomorph (linkCover C.pt θ ∘ D) := by
    have : linkCover C.pt θ ∘ D = Δ.d := funext hD
    rw [this]; exact Δ.isLocalHomeomorph_d
  have hDl : IsLocalHomeomorph D :=
    IsLocalHomeomorph.of_comp hdl (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph hDc
  have hinj := injective_of_isOpenMap_real hDc hDl.isOpenMap
  have hall : ∀ a, a ∈ range D → a + 2 ∈ range D → ∀ σ : Link C.pt, σ ∈ range Δ.d := by
    intro a ha ha2 σ
    obtain ⟨t₀, rfl⟩ := linkCover_surjective C.pt θ σ
    set n := ⌊(t₀ - a) / 2⌋ with hn
    have h1 := Int.floor_le ((t₀ - a) / 2)
    have h2 := Int.lt_floor_add_one ((t₀ - a) / 2)
    have ht : t₀ - 2 * n ∈ Icc a (a + 2) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs⟩ := (isPreconnected_range hDc).Icc_subset ha ha2 ht
    refine ⟨s, ?_⟩
    rw [← hD, hs]
    exact (linkCover_eq_linkCover_iff C.pt θ).2 ⟨n, by ring⟩
  intro s s' hss
  rw [← hD, ← hD] at hss
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 hss
  by_cases hn0 : n = 0
  · apply hinj
    rw [hn, hn0]; simp
  exfalso
  have key : ∃ a, a ∈ range D ∧ a + 2 ∈ range D := by
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      refine ⟨D s', mem_range_self _, (isPreconnected_range hDc).Icc_subset (mem_range_self s')
        (mem_range_self s) ⟨by linarith, by linarith⟩⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      refine ⟨D s, mem_range_self _, (isPreconnected_range hDc).Icc_subset (mem_range_self s)
        (mem_range_self s') ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha, ha2⟩ := key
  obtain ⟨s'', hs''⟩ := hall a ha ha2 (-Δ.d s)
  have h1 := hdir s''
  have h2 := hdir s
  rw [hs'', coe_neg_sphere, map_neg, smul_neg] at h1
  have e1 := h1.1
  have e2 := h2.1
  simp only [Prod.fst_neg] at e1
  linarith

/-- **Inverting the developed directions along a family**: when every developed direction is
`κ`-time-like and every `κ`-time-like direction is developed, a continuous family of `κ`-time-like
directions lifts to a continuous family of parameters of `ℝ`. -/
theorem exists_lift_of_cone (Δ : C.DevData) {κ : ℝ}
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {X : Type*} [TopologicalSpace X] {δ : X → Link C.pt} (hδ : Continuous δ)
    (hδκ : ∀ x, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (δ x))) :
    ∃ S : X → ℝ, Continuous S ∧ ∀ x, Δ.d (S x) = δ x := by
  have hemb := Δ.isLocalHomeomorph_d.isOpenEmbedding_of_injective (Δ.d_injective hdir)
  choose S hS using fun x => hsurj _ (hδκ x)
  refine ⟨S, ?_, hS⟩
  rw [hemb.isEmbedding.isInducing.continuous_iff]
  have : Δ.d ∘ S = δ := funext hS
  rw [this]; exact hδ

end GammaLinkCircle.DevData

end Lift

/-! ## 3. The leaf ray -/

/-- **The reparametrisation of the leaf** `r ↦ V (1 − e^{−r})`: `ℝ → ]−∞, V[`, `0 ↦ 0`, `→ V`. -/
def spiralParam (V r : ℝ) : ℝ := V * (1 - Real.exp (-r))

theorem continuous_spiralParam (V : ℝ) : Continuous (spiralParam V) := by
  unfold spiralParam; fun_prop

theorem spiralParam_zero (V : ℝ) : spiralParam V 0 = 0 := by simp [spiralParam]

theorem spiralParam_lt {V : ℝ} (hV : 0 < V) (r : ℝ) : spiralParam V r < V := by
  unfold spiralParam
  have := Real.exp_pos (-r)
  nlinarith

theorem spiralParam_strictMono {V : ℝ} (hV : 0 < V) : StrictMono (spiralParam V) := by
  intro r r' h
  unfold spiralParam
  have := Real.exp_lt_exp.2 (neg_lt_neg h)
  nlinarith

theorem tendsto_spiralParam (V : ℝ) : Tendsto (spiralParam V) atTop (𝓝 V) := by
  have h : Tendsto (fun r => Real.exp (-r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have := (tendsto_const_nhds (x := V)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
  simp only [sub_zero, mul_one] at this
  exact this

/-- **A future arc from a chart reading on one leaf**: if, on `[a, b]`, a chart reads `c` as
`g · isoCurve ε σ (φ t)` with `φ` monotone, then `c` is a future arc of the `ε`-foliation from
`c a` to `c b`. -/
theorem SingularHSStructure.isoFutArc_of_param {M : Type*} [TopologicalSpace M]
    {A : SingularHSStructure M} {ε : ℝ} (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (g : Causal.Flat.lorentz 2) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    {c : ℝ → M} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn c (Icc a b))
    (hsrc : ∀ t ∈ Icc a b, c t ∈ e.source)
    (heq : ∀ t ∈ Icc a b, e (c t) = g • isoCurve ε σ (φ t)) (hφ : MonotoneOn φ (Icc a b)) :
    A.IsoFutArc ε (c a) (c b) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hτ : isoCurve ε σ (φ a) ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσ _
  have hleaf : isoLeaf ε (e (c a)) = (g • ·) '' isoLeaf ε σ := by
    rw [heq a haI, ← smul_isoLeaf hε g hτ, isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ _)]
  refine ⟨e, he, ?_, c, a, b, hab, hc, rfl, rfl, fun t ht => ⟨hsrc t ht, ?_⟩,
    fun t ht t' ht' htt => ?_⟩
  · rw [heq a haI]; exact (HS.smul_mem_piece_iff g).2 hτ
  · rw [hleaf, heq t ht]
    exact ⟨_, isoCurve_mem_isoLeaf ε σ _, rfl⟩
  · rw [heq t ht, heq t' ht', dsLe_smul_iff, dsLe_isoCurve_iff hε hσ]
    exact hφ ht ht' htt

section RayChart

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **One chart along a cone path**: for continuous `S, T` with `0 < T < π`, near every `r` one
chart of `𝔢(L)` reads `[E(S r'), T r']` as `g · [cos T p + sin T w(S r')]`, `g ∈ Γ_p`. -/
theorem exists_chart_ray (Δ : C.DevData) {S T : ℝ → ℝ} (hSc : Continuous S) (hTc : Continuous T)
    (hT : ∀ r, 0 < T r ∧ T r < Real.pi) (r : ℝ) :
    ∃ e ∈ Δ.suspStructure.atlas, ∃ g : GammaP C.pt, ∃ η > 0, ∀ r', |r' - r| < η →
      BiSusp.mk (Δ.E (S r')) ⟨T r', (hT r').1.le, (hT r').2.le⟩ ∈ e.source ∧
      e (BiSusp.mk (Δ.E (S r')) ⟨T r', (hT r').1.le, (hT r').2.le⟩) =
        (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift (S r')) (T r') := by
  set Ti : ℝ → Icc (0 : ℝ) Real.pi := fun r => ⟨T r, (hT r).1.le, (hT r).2.le⟩ with hTi
  have hTic : Continuous Ti := hTc.subtype_mk _
  set c : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) (Ti r) with hcdef
  have hc : Continuous c := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp hSc).prodMk hTic)
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing (S r) (t := Ti r)
    (hT r).1 (hT r).2)
  obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) he hSc (τ := Ti) (x₀ := r) (hT r).1 (hT r).2 hx
  have hsrc : ∀ᶠ r' in 𝓝 r, c r' ∈ e.source := hc.continuousAt.eventually (e.open_source.mem_nhds hx)
  obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (hsrc.and hg)
  refine ⟨e, he, g, η, hη, fun r' hr' => ?_⟩
  have := h (show dist r' r < η by rw [Real.dist_eq]; exact hr')
  exact this

/-- **The local arcs of a cone path on one leaf**: if `[cos T p + sin T w(S)]` runs along the leaf
of `σ` as `isoCurve ε σ (−κ v(r))`, `v = spiralParam V`, `V > 0`, then near every `r` the path
`[E(S r), T r]` is a future arc (`κ = −1`) or a past arc (`κ = 1`) between any two of its
points. -/
theorem local_arcs (Δ : C.DevData) {κ ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) {V : ℝ} (hV : 0 < V) {S T : ℝ → ℝ} (hSc : Continuous S)
    (hTc : Continuous T) (hT : ∀ r, 0 < T r ∧ T r < Real.pi)
    (hS : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) = isoCurve ε σ (-κ * spiralParam V r))
    (r : ℝ) : ∃ η > 0, ∀ r₁ r₂, |r₁ - r| < η → |r₂ - r| < η → r₁ ≤ r₂ →
      (κ = -1 → Δ.suspStructure.IsoFutArc ε
        (BiSusp.mk (Δ.E (S r₁)) ⟨T r₁, (hT r₁).1.le, (hT r₁).2.le⟩)
        (BiSusp.mk (Δ.E (S r₂)) ⟨T r₂, (hT r₂).1.le, (hT r₂).2.le⟩)) ∧
      (κ = 1 → Δ.suspStructure.IsoFutArc ε
        (BiSusp.mk (Δ.E (S r₂)) ⟨T r₂, (hT r₂).1.le, (hT r₂).2.le⟩)
        (BiSusp.mk (Δ.E (S r₁)) ⟨T r₁, (hT r₁).1.le, (hT r₁).2.le⟩)) := by
  set c : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) ⟨T r, (hT r).1.le, (hT r).2.le⟩
    with hcdef
  have hc : Continuous c := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp hSc).prodMk (hTc.subtype_mk _))
  obtain ⟨e, he, g, η, hη, h⟩ := Δ.exists_chart_ray hSc hTc hT r
  have heq : ∀ r', |r' - r| < η → e (c r') =
      (g : Causal.Flat.lorentz 2) • isoCurve ε σ (-κ * spiralParam V r') := fun r' hr' => by
    rw [← hS r']; exact (h r' hr').2
  refine ⟨η, hη, fun r₁ r₂ h₁ h₂ h₁₂ => ⟨fun hκ1 => ?_, fun hκ1 => ?_⟩⟩
  · have hin : ∀ t ∈ Icc r₁ r₂, |t - r| < η := fun t ht => by
      rw [abs_lt] at h₁ h₂ ⊢; constructor <;> linarith [ht.1, ht.2]
    refine SingularHSStructure.isoFutArc_of_param hε he g hσ (c := c)
      (φ := fun t => -κ * spiralParam V t) h₁₂ hc.continuousOn (fun t ht => (h t (hin t ht)).1)
      (fun t ht => heq t (hin t ht)) ?_
    intro a _ b _ hab
    simp only [hκ1, neg_neg, one_mul]
    exact (spiralParam_strictMono hV).monotone hab
  · have hin : ∀ t ∈ Icc (-r₂) (-r₁), |-t - r| < η := fun t ht => by
      rw [abs_lt] at h₁ h₂ ⊢; constructor <;> linarith [ht.1, ht.2]
    have := SingularHSStructure.isoFutArc_of_param hε he g hσ (c := fun t => c (-t))
      (φ := fun t => -κ * spiralParam V (-t)) (neg_le_neg h₁₂)
      (hc.comp continuous_neg).continuousOn (fun t ht => (h (-t) (hin t ht)).1)
      (fun t ht => heq (-t) (hin t ht)) ?_
    · simpa only [neg_neg] using this
    intro a _ b _ hab
    simp only [hκ1, neg_mul, one_mul, neg_le_neg_iff]
    exact (spiralParam_strictMono hV).monotone (neg_le_neg hab)

/-- **The chains**: under `local_arcs`' hypotheses, between any two parameters `r₁ ≤ r₂` the path
is a chain of future arcs (`κ = −1`) or of past arcs (`κ = 1`). -/
theorem chain_arcs (Δ : C.DevData) {κ ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) {V : ℝ} (hV : 0 < V) {S T : ℝ → ℝ} (hSc : Continuous S)
    (hTc : Continuous T) (hT : ∀ r, 0 < T r ∧ T r < Real.pi)
    (hS : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) = isoCurve ε σ (-κ * spiralParam V r))
    {r₁ r₂ : ℝ} (h₁₂ : r₁ ≤ r₂) :
      (κ = -1 → Δ.suspStructure.IsoFutLeafRel ε
        (BiSusp.mk (Δ.E (S r₁)) ⟨T r₁, (hT r₁).1.le, (hT r₁).2.le⟩)
        (BiSusp.mk (Δ.E (S r₂)) ⟨T r₂, (hT r₂).1.le, (hT r₂).2.le⟩)) ∧
      (κ = 1 → Δ.suspStructure.IsoFutLeafRel ε
        (BiSusp.mk (Δ.E (S r₂)) ⟨T r₂, (hT r₂).1.le, (hT r₂).2.le⟩)
        (BiSusp.mk (Δ.E (S r₁)) ⟨T r₁, (hT r₁).1.le, (hT r₁).2.le⟩)) := by
  set c : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) ⟨T r, (hT r).1.le, (hT r).2.le⟩
    with hcdef
  have hloc := Δ.local_arcs hε hσ hV hSc hTc hT hS
  refine ⟨fun hκ1 => ?_, fun hκ1 => ?_⟩
  · refine rel_of_local_Icc (R := Δ.suspStructure.IsoFutLeafRel ε) (f := c)
      (fun h1 h2 => Relation.TransGen.trans h1 h2) h₁₂ fun t _ => ?_
    obtain ⟨η, hη, h⟩ := hloc t
    exact ⟨η, hη, fun u _ v _ hu hv huv => Relation.TransGen.single ((h u v hu hv huv).1 hκ1)⟩
  · refine rel_of_local_Icc (R := fun x y => Δ.suspStructure.IsoFutLeafRel ε y x) (f := c)
      (fun h1 h2 => Relation.TransGen.trans h2 h1) h₁₂ fun t _ => ?_
    obtain ⟨η, hη, h⟩ := hloc t
    exact ⟨η, hη, fun u _ v _ hu hv huv => Relation.TransGen.single ((h u v hu hv huv).2 hκ1)⟩

end GammaLinkCircle.DevData

end RayChart

/-- **Small sine on the side `a > 0` is small angle**: for `0 < t < π`, `|λ| ≤ Λ`,
`cos t + λ sin t > 0` and `sin t < min (1/(2(Λ+1))) (2ε/π)`, `t < ε`. -/
theorem lt_of_sin_lt_real {t l Λ ε : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) (hΛ : |l| ≤ Λ)
    (ha : 0 < Real.cos t + l * Real.sin t) (hs1 : Real.sin t < 1 / (2 * (Λ + 1)))
    (hs2 : Real.sin t < 2 / Real.pi * ε) : t < ε := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans hΛ
  have hc : 0 ≤ Real.cos t := by
    by_contra hneg
    push Not at hneg
    have hsc := Real.sin_sq_add_cos_sq t
    have hK : 0 < 2 * (Λ + 1) := by linarith
    have hs1' : Real.sin t * (2 * (Λ + 1)) < 1 := by
      rw [lt_div_iff₀ hK] at hs1; linarith
    have hs12 : Real.sin t < 1 / 2 := by nlinarith
    have hcos : Real.cos t < -1 / 2 := by nlinarith
    have hl : l * Real.sin t ≤ Λ * Real.sin t :=
      mul_le_mul_of_nonneg_right ((le_abs_self l).trans hΛ) hsin.le
    have : Λ * Real.sin t < 1 / 2 := by nlinarith
    linarith
  have htle : t ≤ Real.pi / 2 := by
    by_contra h
    push Not at h
    exact absurd hc (not_le.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith)))
  have := Real.mul_le_sin ht0.le htle
  have hπ : 0 < 2 / Real.pi := by positivity
  have : 2 / Real.pi * t < 2 / Real.pi * ε := by linarith
  exact lt_of_mul_lt_mul_left this hπ.le

section RayHeight

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The gauge read on a cone point** `[cos t p + sin t w(s)]` of `dS²` with gauge `β > 1`:
`a = cos t + λ sin t > 0` and `β² Q(V) = a² Q(p)`, `V = cos t p + sin t w(s)`. -/
theorem gauge_cone_point (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    {s t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi)
    (hd : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter)
    (hβ : 1 < dsGauge C.pt (arcPt C.pt (Δ.vlift s) t)) :
    0 < Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t ∧
      0 < Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) ∧
      dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) ^ 2 *
          Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) =
        (Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t) ^ 2 *
          Causal.Flat.minkQ (C.pt : 𝕄) := by
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  set V := arcVec C.pt (Δ.vlift s) t with hVdef
  have hV0 : V ≠ 0 := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
  have hn : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV0)
  have hy : ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄) = ‖V‖⁻¹ • V := coe_rayNormalize _ hV0
  have hQV : 0 < Causal.Flat.minkQ V := by
    have h1 : 0 < Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄) := hd
    rw [hy, Causal.Flat.minkQ_smul] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  have hyhat : dsHat (arcPt C.pt (Δ.vlift s) t) = (Real.sqrt (Causal.Flat.minkQ V))⁻¹ • V :=
    dsHat_of_coe_eq hn hy
  have hB : dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) =
      (Real.sqrt (Causal.Flat.minkQ V))⁻¹ * (Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)))⁻¹ *
        ((Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t) * Causal.Flat.minkQ (C.pt : 𝕄)) := by
    rw [dsGauge, hyhat, dsHat, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
      minkB_arcVec hP.ne']
    ring
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ V))⁻¹ * (Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)))⁻¹ :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 hQV)) (inv_pos.2 (Real.sqrt_pos.2 hP))
  have ha : 0 < Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t := by
    have h0 : 0 < dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) := by linarith
    rw [hB] at h0
    have := pos_of_mul_pos_right h0 hk.le
    exact pos_of_mul_pos_left this hP.le
  obtain ⟨-, -, -, h4⟩ := arcPt_gauge hp hκ (Δ.isFutureTimelike_perpLin_vlift (hdir s)) ht0 htπ ha
    hQV
  exact ⟨ha, hQV, h4⟩

/-- **Gauge `→ 1` forces height `→ 0`** along a cone path `[cos T p + sin T w(S)]` of `dS²`
(the uniform comparison of `band_ht_lt`, here without a band). -/
theorem tendsto_zero_of_gauge (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    {S T : ℝ → ℝ} (hT : ∀ r, 0 < T r ∧ T r < Real.pi)
    (hd : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) ∈ HS.piece 2 .deSitter)
    (hβ1 : ∀ r, 1 < dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)))
    (hβ : Tendsto (fun r => dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r))) atTop (𝓝 1)) :
    Tendsto T atTop (𝓝 0) := by
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hqneg : ∀ s, arcPerpQ C.pt (Δ.vlift s) < 0 := fun s => by
    have h := (Δ.isFutureTimelike_perpLin_vlift (hdir s)).2
    rw [Causal.Flat.minkQ_smul, hκ, one_mul] at h
    exact div_neg_of_neg_of_pos h (pow_pos hP 2)
  obtain ⟨Λ₁, hΛ₁⟩ := exists_bound_of_periodic Δ.continuous_arcLam_vlift Δ.arcLam_vlift_add_one
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_of_periodic Δ.continuous_arcPerpQ_vlift.neg
    (fun s => by simp only [Δ.arcPerpQ_vlift_add_one]) (fun s => neg_pos.2 (hqneg s))
  set Λ := max Λ₁ 0 with hΛdef
  have hΛ0 : 0 ≤ Λ := le_max_right _ _
  have hΛ : ∀ s, |arcLam C.pt (Δ.vlift s)| ≤ Λ := fun s => (hΛ₁ s).trans (le_max_left _ _)
  set K := Λ + 1 with hKdef
  -- `sin² T ≤ (β² − 1) K² P / m`
  have hsq : ∀ r, m * Real.sin (T r) ^ 2 ≤
      (dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) ^ 2 - 1) * (K ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄)) := by
    intro r
    obtain ⟨ha, hQV, hβQ⟩ := Δ.gauge_cone_point hp hκ hdir (hT r).1 (hT r).2 (hd r) (hβ1 r)
    have hQeq := minkQ_arcVec hP.ne' (Δ.vlift (S r)) (T r)
    have haK : Real.cos (T r) + arcLam C.pt (Δ.vlift (S r)) * Real.sin (T r) ≤ K := by
      have h1 := Real.cos_le_one (T r)
      have h2 := Real.sin_le_one (T r)
      have h3 := Real.sin_pos_of_pos_of_lt_pi (hT r).1 (hT r).2
      have h4 : arcLam C.pt (Δ.vlift (S r)) * Real.sin (T r) ≤ Λ * Real.sin (T r) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hΛ _)) h3.le
      nlinarith
    have hQK : Causal.Flat.minkQ (arcVec C.pt (Δ.vlift (S r)) (T r)) ≤
        K ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) := by
      rw [hQeq]
      have h5 : (Real.cos (T r) + arcLam C.pt (Δ.vlift (S r)) * Real.sin (T r)) ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ ha.le haK 2
      have h6 := hqneg (S r)
      have h7 := sq_nonneg (Real.sin (T r))
      nlinarith [mul_le_mul_of_nonneg_right h5 hP.le, mul_nonpos_of_nonneg_of_nonpos h7 h6.le]
    exact gauge_lower_real (hβ1 r) hβQ hQeq (hm _) hQK
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun r => ha.trans (hT r).1, fun b hb => ?_⟩
  set s₀ := min (1 / (2 * (Λ + 1))) (2 / Real.pi * b) with hs₀
  have hs₀pos : 0 < s₀ := lt_min (by positivity) (by positivity)
  have hlim : Tendsto (fun r => (dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) ^ 2 - 1) *
      (K ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄))) atTop (𝓝 ((1 ^ 2 - 1) * (K ^ 2 *
        Causal.Flat.minkQ (C.pt : 𝕄)))) :=
    ((hβ.pow 2).sub tendsto_const_nhds).mul tendsto_const_nhds
  have hev := hlim.eventually (gt_mem_nhds (show (1 ^ 2 - 1) * (K ^ 2 *
    Causal.Flat.minkQ (C.pt : 𝕄)) < m * s₀ ^ 2 by norm_num; positivity))
  filter_upwards [hev] with r hr
  have h1 := hsq r
  have hsin := Real.sin_pos_of_pos_of_lt_pi (hT r).1 (hT r).2
  have hlt : Real.sin (T r) < s₀ := by
    by_contra hge
    push Not at hge
    have : s₀ ^ 2 ≤ Real.sin (T r) ^ 2 := pow_le_pow_left₀ hs₀pos.le hge 2
    nlinarith
  obtain ⟨ha, -, -⟩ := Δ.gauge_cone_point hp hκ hdir (hT r).1 (hT r).2 (hd r) (hβ1 r)
  exact lt_of_sin_lt_real (hT r).1 (hT r).2 (hΛ _) ha (hlt.trans_le (min_le_left _ _))
    (hlt.trans_le (min_le_right _ _))

end GammaLinkCircle.DevData

end RayHeight

/-- **A continuous real path with `|S| → ∞` runs to one end of `ℝ`.** -/
theorem tendsto_atTop_or_atBot_of_abs {S : ℝ → ℝ} (hS : Continuous S)
    (h : Tendsto (fun r => |S r|) atTop atTop) :
    Tendsto S atTop atTop ∨ Tendsto S atTop atBot := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_atTop.1 h 1)
  have hne : ∀ r ≥ R, S r ≠ 0 := fun r hr h0 => by
    have := hR r hr; rw [h0, abs_zero] at this; linarith
  by_cases hpos : 0 < S R
  · left
    have hall : ∀ r ≥ R, 0 < S r := by
      intro r hr
      by_contra hneg
      push Not at hneg
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hr hS.continuousOn ⟨hneg, hpos.le⟩
      exact hne c hc.1 hc0
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    exact abs_of_pos (hall r hr)
  · right
    have hneg0 : S R < 0 := lt_of_le_of_ne (not_lt.1 hpos) (hne R le_rfl)
    have hall : ∀ r ≥ R, S r < 0 := by
      intro r hr
      by_contra hpos'
      push Not at hpos'
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hr hS.continuousOn ⟨hneg0.le, hpos'⟩
      exact hne c hc.1 hc0
    refine (tendsto_neg_atTop_atBot.comp h).congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    simp only [Function.comp_apply]
    rw [abs_of_neg (hall r hr), neg_neg]

section Apex

variable {L : Type} [TopologicalSpace L]

/-- The distance on `𝕊²` from `[σ, t]` to the pole `(1, 0)`: its square is `2 − 2 cos t`. -/
theorem dist_sphPt_zero_sq (φ : L ≃ₜ Circle) (σ σ' : L) (t : ℝ) :
    dist (sphPt φ σ t) (sphPt φ σ' 0) ^ 2 = 2 - 2 * Real.cos t := by
  rw [Subtype.dist_eq, dist_eq_norm, coe_sphPt, coe_sphPt, ← WithLp.toLp_sub, Prod.mk_sub_mk,
    norm_toLp_sq, Real.sin_zero, Real.cos_zero, Complex.ofReal_zero, zero_mul, sub_zero,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one, sq_abs]
  have := Real.sin_sq_add_cos_sq t
  nlinarith

/-- **Height `→ 0` is convergence to the apex `p̄`** in `𝔢(L)`. -/
theorem GammaLinkCircle.tendsto_apexNorth_of_ht (C : GammaLinkCircle L) {α : Type*}
    {l : Filter α} {c : α → BiSusp L} (h : Tendsto (fun a => BiSusp.ht (c a)) l (𝓝 0)) :
    Tendsto c l (𝓝 C.apexNorth) := by
  set φ : L ≃ₜ Circle := Classical.choice C.isCircle
  set H := BiSusp.homeomorphSph2 φ
  have hH : ∀ x, H x = BiSusp.toSph2 φ x := fun _ => rfl
  have hd : ∀ x, dist (H x) (H C.apexNorth) = Real.sqrt (2 - 2 * Real.cos (BiSusp.ht x)) := by
    intro x
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    rw [hH, hH, GammaLinkCircle.apexNorth, BiSusp.toSph2_mk, BiSusp.toSph2_mk, BiSusp.ht_mk,
      ← dist_sphPt_zero_sq φ σ _ t, Real.sqrt_sq dist_nonneg]
  have h1 : Tendsto (fun a => H (c a)) l (𝓝 (H C.apexNorth)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [hd]
    have : Tendsto (fun a => Real.sqrt (2 - 2 * Real.cos (BiSusp.ht (c a)))) l
        (𝓝 (Real.sqrt (2 - 2 * Real.cos 0))) :=
      ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
        Real.continuous_cos))).tendsto 0).comp h
    rwa [Real.cos_zero, mul_one, sub_self, Real.sqrt_zero] at this
  have h2 := (H.symm.continuous.tendsto _).comp h1
  simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using h2

end Apex

section RayEnd

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The lifted point runs off every compact set**: if `[cos T p + sin T w(S)]` converges in
`HS²` to a point other than `p` while `T → 0`, then `|S| → ∞`. -/
theorem GammaLinkCircle.DevData.tendsto_abs_of_ne (Δ : C.DevData) {S T : ℝ → ℝ}
    (hT0 : Tendsto T atTop (𝓝 0)) {γ : ℝ → HS 2} {y : HS 2} (hγ : Tendsto γ atTop (𝓝 y))
    (hy : y ≠ C.pt) (heq : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) = γ r) :
    Tendsto (fun r => |S r|) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  by_contra hM
  rw [not_eventually] at hM
  choose r hr using fun n : ℕ => frequently_atTop.1 hM n
  have hb : ∀ n, S (r n) ∈ Metric.closedBall (0 : ℝ) M := fun n => by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact (not_le.1 (hr n).2).le
  obtain ⟨a, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
  have hr' : Tendsto (fun n => r (ψ n)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h1 := (hr (ψ n)).1
    have h2 : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
    linarith
  have hv : Tendsto (fun n => Δ.vlift (S (r (ψ n)))) atTop (𝓝 (Δ.vlift a)) :=
    (Δ.continuous_vlift.tendsto a).comp hlim
  have hT' : Tendsto (fun n => T (r (ψ n))) atTop (𝓝 0) := hT0.comp hr'
  have hpair : Tendsto (fun n => (Δ.vlift (S (r (ψ n))), T (r (ψ n)))) atTop
      (𝓝 (Δ.vlift a, (0 : ℝ))) := hv.prodMk_nhds hT'
  have hA0 := (continuousAt_arcPt C.pt (Δ.tpMk_vlift_ne a) 0).tendsto.comp hpair
  have e1 : arcPt C.pt (Δ.vlift a, (0 : ℝ)).1 (Δ.vlift a, (0 : ℝ)).2 = C.pt := arcPt_zero _ _
  rw [e1] at hA0
  have hA : Tendsto (fun n => arcPt C.pt (Δ.vlift (S (r (ψ n)))) (T (r (ψ n)))) atTop
      (𝓝 C.pt) := hA0
  have hB : Tendsto (fun n => arcPt C.pt (Δ.vlift (S (r (ψ n)))) (T (r (ψ n)))) atTop (𝓝 y) := by
    have : (fun n => arcPt C.pt (Δ.vlift (S (r (ψ n)))) (T (r (ψ n)))) = γ ∘ (fun n => r (ψ n)) :=
      funext fun n => heq _
    rw [this]; exact hγ.comp hr'
  exact hy (tendsto_nhds_unique hB hA)

end RayEnd

section Ray

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The leaf of `σ₀ = [cos t₁ p + sin t₁ w(s₀)]` toward `p̄`, in cone coordinates**: under the
hypotheses of the BTZ-like types (every developed direction `κ`-time-like, every `κ`-time-like
direction developed), with `κ (σ̂₀ − p̂)` future time-like, there are continuous `S, T` with
`S 0 = s₀`, `T 0 = t₁`, `0 < T < π`, and `[cos T p + sin T w(S)] = isoCurve ε σ₀ (−κ v(r))`,
`v = spiralParam v*`. -/
theorem exists_cone_lift (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ ε : ℝ}
    (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {s₀ t₁ : ℝ} (ht0 : 0 < t₁) (htπ : t₁ < Real.pi)
    (hσd : arcPt C.pt (Δ.vlift s₀) t₁ ∈ HS.piece 2 .deSitter)
    (hσ : Causal.Flat.IsFutureTimelike
      (κ • (dsHat (arcPt C.pt (Δ.vlift s₀) t₁) - dsHat C.pt))) :
    ∃ S T : ℝ → ℝ, Continuous S ∧ Continuous T ∧ (∀ r, 0 < T r ∧ T r < Real.pi) ∧ S 0 = s₀ ∧
      T 0 = t₁ ∧ ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) =
        isoCurve ε (arcPt C.pt (Δ.vlift s₀) t₁)
          (-κ * spiralParam (spiralEnd C.pt κ ε (arcPt C.pt (Δ.vlift s₀) t₁)) r) := by
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t₁ with hσ₀
  set V := spiralEnd C.pt κ ε σ₀ with hV
  have hV0 : 0 < V := spiralEnd_pos hκ hε hp hσd hσ
  set γ : ℝ → HS 2 := fun r => isoCurve ε σ₀ (-κ * spiralParam V r) with hγ
  have hγc : Continuous γ :=
    (continuous_isoCurve hε hσd).comp (continuous_const.mul (continuous_spiralParam V))
  have hcone := fun r => isoCurve_cone hκ hε hp hσd hσ (spiralParam_lt hV0 r)
  have hdirγ := fun r => dirOf_of_dsHat_sub hp hκ (hcone r).1 (hcone r).2.1
  set δ : ℝ → Link C.pt := fun r => dirOf C.pt (γ r : 𝕄) with hδ
  have hδc : Continuous δ :=
    (continuousOn_dirOf C.pt).comp_continuous (continuous_subtype_val.comp hγc)
      (fun r => (hdirγ r).1)
  obtain ⟨S, hSc, hS⟩ := Δ.exists_lift_of_cone hdir hsurj hδc (fun r => (hdirγ r).2)
  set T : ℝ → ℝ := fun r => arcAngle C.pt (γ r : 𝕄) (Δ.vlift (S r)) with hT
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    exact (continuousAt_arcAngle C.pt (hdirγ r).1 (Δ.tpMk_vlift_ne (S r))).comp
      (f := fun r => ((γ r : 𝕄), Δ.vlift (S r)))
      ((continuous_subtype_val.comp hγc).prodMk (Δ.continuous_vlift.comp hSc)).continuousAt
  have hdeq : ∀ r, dirOf C.pt (γ r : 𝕄) = dirOf C.pt (Δ.vlift (S r)) := fun r => by
    rw [Δ.dirOf_vlift, hS]
  have hγ0 : γ 0 = σ₀ := by
    simp only [hγ, spiralParam_zero, mul_zero, isoCurve_zero]
  have hS0 : S 0 = s₀ := by
    apply Δ.d_injective hdir
    rw [hS 0]
    show dirOf C.pt (γ 0 : 𝕄) = _
    rw [hγ0, hσ₀, dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht0 htπ, Δ.dirOf_vlift]
  refine ⟨S, T, hSc, hTc, fun r => arcAngle_mem C.pt (hdirγ r).1 (Δ.tpMk_vlift_ne (S r)), hS0,
    ?_, fun r => arcPt_arcAngle C.pt (hdirγ r).1 (Δ.tpMk_vlift_ne (S r)) (hdeq r)⟩
  show arcAngle C.pt (γ 0 : 𝕄) (Δ.vlift (S 0)) = t₁
  rw [hγ0, hS0, hσ₀]
  exact arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht0 htπ

/-- **The leaf ray from a point of the band** (the core, `κ`-parametrised, DEC-214): at a point
`x` of a gauge band (`0 < ht x < t₀`) of developing data whose developed directions are exactly
the `κ`-time-like ones, for each `ε`, there is a continuous `c : ℝ → 𝔢(L)` with `c 0 = x` and a
continuous lift `S` of its point of `L` (`c r = [E(S r), t]`, `0 < t < π`), such that

* near every `r`, `c` is a future arc (`κ = −1`) or a past arc (`κ = 1`) of the `ε`-foliation
  between any two of its points, and between any `r₁ ≤ r₂` it is a chain of them;
* the gauge decreases strictly along `c`, stays `> 1` and tends to `1`;
* the height tends to `0`, and `c r → p̄`;
* `S` runs to one end of `ℝ`. -/
theorem IsGaugeBand.exists_leafRay {Δ : C.DevData} {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hκ : κ ^ 2 = 1)
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L} (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), Continuous c ∧ c 0 = x ∧ Continuous S ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧
        c r = BiSusp.mk (Δ.E (S r)) t) ∧
      (∀ r, ∃ η > 0, ∀ r₁ r₂, |r₁ - r| < η → |r₂ - r| < η → r₁ ≤ r₂ →
        (κ = -1 → Δ.suspStructure.IsoFutArc ε (c r₁) (c r₂)) ∧
        (κ = 1 → Δ.suspStructure.IsoFutArc ε (c r₂) (c r₁))) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ →
        (κ = -1 → Δ.suspStructure.IsoFutLeafRel ε (c r₁) (c r₂)) ∧
        (κ = 1 → Δ.suspStructure.IsoFutLeafRel ε (c r₂) (c r₁))) ∧
      StrictAnti (fun r => Δ.btzGauge (c r)) ∧ (∀ r, 1 < Δ.btzGauge (c r)) ∧
      Tendsto (fun r => Δ.btzGauge (c r)) atTop (𝓝 1) ∧
      Tendsto (fun r => BiSusp.ht (c r)) atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 C.apexNorth) ∧
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) := by
  obtain ⟨s₀, t, hts, rfl⟩ := Δ.exists_eq_mk x
  have ht0 : 0 < (t : ℝ) := hts ▸ hx0
  have htπ : (t : ℝ) < Real.pi := by
    rw [hts]; linarith [hb.lt_pi_div_two, Real.pi_pos]
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s₀ ht0 htπ)
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
  have hed : e (BiSusp.mk (Δ.E s₀) t) ∈ HS.piece 2 .deSitter :=
    ((Δ.suspStructure.mem_regDeSitter_iff).1 (hb.regDeSitter _ hx0 hx1)).2 e he hx
  have hread := hb.read _ hx0 hx1 e he hx
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t with hσ₀
  have hσeq : ((g⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) • e (BiSusp.mk (Δ.E s₀) t) = σ₀ := by
    rw [hg, Subgroup.coe_inv, inv_smul_smul]
  have hσd : σ₀ ∈ HS.piece 2 .deSitter := by
    rw [← hσeq]; exact (HS.smul_mem_piece_iff _).2 hed
  have hσ : Causal.Flat.IsFutureTimelike (κ • (dsHat σ₀ - dsHat C.pt)) := by
    rw [← hσeq]; exact isFutureTimelike_smul_dsHat_sub hed g⁻¹ hread
  obtain ⟨S, T, hSc, hTc, hT, hS0, hT0, hS⟩ :=
    Δ.exists_cone_lift hp hκ hε hdir hsurj ht0 htπ hσd hσ (s₀ := s₀)
  set V := spiralEnd C.pt κ ε σ₀ with hV
  have hV0 : 0 < V := spiralEnd_pos hκ hε hp hσd hσ
  have hk := spiralSlope_pos (p := C.pt) hε hσd hσ
  set c : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) ⟨T r, (hT r).1.le, (hT r).2.le⟩
    with hcdef
  have hc : Continuous c := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp hSc).prodMk (hTc.subtype_mk _))
  have hgauge : ∀ r, Δ.btzGauge (c r) =
      dsGauge C.pt σ₀ - spiralParam V r * (κ * spiralSlope C.pt ε σ₀) := fun r => by
    rw [hcdef, Δ.btzGauge_mk (S r) (t := ⟨T r, (hT r).1.le, (hT r).2.le⟩) (hT r).1 (hT r).2]
    show dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) = _
    rw [hS r, dsGauge_isoCurve_neg hε hσd]
  have hcone := fun r => isoCurve_cone hκ hε hp hσd hσ (spiralParam_lt hV0 r)
  have hβ1 : ∀ r, 1 < dsGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) := fun r => by
    rw [hS r]; exact (hcone r).2.2
  have hβlim : Tendsto (fun r => Δ.btzGauge (c r)) atTop (𝓝 1) := by
    simp only [hgauge]
    have h1 := (tendsto_const_nhds (x := dsGauge C.pt σ₀)).sub
      ((tendsto_spiralParam V).mul (tendsto_const_nhds (x := κ * spiralSlope C.pt ε σ₀)))
    have h2 : dsGauge C.pt σ₀ - V * (κ * spiralSlope C.pt ε σ₀) = 1 := by
      rw [hV, spiralEnd, div_mul_cancel₀ _ hk.ne']; ring
    rwa [h2] at h1
  have hTlim : Tendsto T atTop (𝓝 0) := by
    refine Δ.tendsto_zero_of_gauge hp hκ hdir hT (fun r => by rw [hS r]; exact (hcone r).1) hβ1 ?_
    refine hβlim.congr fun r => ?_
    rw [hcdef, Δ.btzGauge_mk (S r) (t := ⟨T r, (hT r).1.le, (hT r).2.le⟩) (hT r).1 (hT r).2]
  have hht : Tendsto (fun r => BiSusp.ht (c r)) atTop (𝓝 0) := hTlim
  have hγ : Tendsto (fun r => isoCurve ε σ₀ (-κ * spiralParam V r)) atTop
      (𝓝 (isoCurve ε σ₀ (-κ * V))) :=
    ((continuous_isoCurve hε hσd).tendsto _).comp ((tendsto_spiralParam V).const_mul (-κ))
  have hend := tendsto_atTop_or_atBot_of_abs hSc
    (Δ.tendsto_abs_of_ne hTlim hγ (isoCurve_ne_of_cone hε hσd hσ _) hS)
  refine ⟨c, S, hc, ?_, hSc, fun r => ⟨_, (hT r).1, (hT r).2, rfl⟩,
    Δ.local_arcs hε hσd hV0 hSc hTc hT hS, fun r₁ r₂ h => Δ.chain_arcs hε hσd hV0 hSc hTc hT hS h,
    ?_, ?_, hβlim, hht, C.tendsto_apexNorth_of_ht hht, hend⟩
  · show BiSusp.mk (Δ.E (S 0)) _ = _
    rw [hS0]
    congr 1
    exact Subtype.ext hT0
  · intro r r' hrr
    simp only [hgauge]
    have := spiralParam_strictMono hV0 hrr
    nlinarith
  · intro r
    rw [hgauge, ← dsGauge_isoCurve_neg hε hσd]
    exact (hcone r).2.2

end GammaLinkCircle.DevData

end Ray

/-! ## 4. The BTZ-like types -/

section Types

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The developed image of a BTZ-like circle, read on `Δ`**: for `C` of type `.btzFuture`
(resp. `.btzPast`), `[D(ℝ)] = i⁻(ℓ(p))` (resp. `i⁺(ℓ(p))`) for the lift `D` of `Δ.d`, so every
direction of `i∓(ℓ(p))` is developed by `Δ`. -/
theorem mem_range_d_of_hasType (Δ : C.DevData) {t : LinkType}
    (ht : t = .btzPast ∨ t = .btzFuture) (hC : C.HasType t) {σ : Link C.pt}
    (hσ : σ ∈ (if t = .btzPast then iPlus C.pt else iMinus C.pt)) : σ ∈ range Δ.d := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have himg : linkCover C.pt θ '' range D =
      (if t = .btzPast then iPlus C.pt else iMinus C.pt) := by
    have key : ∀ (D' : ℝ → ℝ) (f' : GTilde) (E' : ℝ → L), C.IsLiftedDev θ E' D' f' →
        linkCover C.pt θ '' range D' =
          (if t = .btzPast then iPlus C.pt else iMinus C.pt) := by
      intro D' f' E' h
      rcases ht with rfl | rfl
      · exact (hC.pairType hθ h).2.2.2
      · exact (hC.pairType hθ h).2.2.2
    rcases Δ.isLiftedDev_or hDc hD hf with h | h
    · exact key D f _ h
    · have := key (D ∘ Neg.neg) f⁻¹ _ h
      rwa [neg_surjective.range_comp] at this
  rw [← himg] at hσ
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := hσ
  exact ⟨s, by rw [← hD]; exact hs⟩

/-- `.btzFuture`: the developed directions of `Δ` are exactly the past time-like ones (`κ = −1`). -/
theorem dirs_btzFuture (Δ : C.DevData) (hC : C.HasType .btzFuture) :
    (∀ s, Causal.Flat.IsFutureTimelike ((-1 : ℝ) • dsProj C.pt (Δ.d s))) ∧
      ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike ((-1 : ℝ) • dsProj C.pt σ) →
        σ ∈ range Δ.d := by
  have hp := (GammaLinkCircle.btz_data (Or.inr hC)).1
  have h := ((GammaLinkCircle.HasType.iPlusL_iMinusL).2.1 hC).1
  refine ⟨fun s => ?_, fun σ hσ => Δ.mem_range_d_of_hasType (Or.inr rfl) hC ?_⟩
  · have hs : s ∈ Δ.d ⁻¹' GX.iMinus C.pt := by
      rw [Δ.dev.preimage_iMinus, h, preimage_univ]; trivial
    have hs' : Δ.d s ∈ dsPastDirs C.pt := by
      have := hs; rwa [mem_preimage, iMinus_of_deSitter hp] at this
    rw [neg_one_smul]
    exact hs'
  · rw [if_neg (by decide), iMinus_of_deSitter hp]
    show Causal.Flat.IsFutureTimelike (-dsProj C.pt σ)
    rwa [neg_one_smul] at hσ

/-- `.btzPast`: the developed directions of `Δ` are exactly the future time-like ones (`κ = 1`). -/
theorem dirs_btzPast (Δ : C.DevData) (hC : C.HasType .btzPast) :
    (∀ s, Causal.Flat.IsFutureTimelike ((1 : ℝ) • dsProj C.pt (Δ.d s))) ∧
      ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike ((1 : ℝ) • dsProj C.pt σ) →
        σ ∈ range Δ.d := by
  have hp := (GammaLinkCircle.btz_data (Or.inl hC)).1
  have h := ((GammaLinkCircle.HasType.iPlusL_iMinusL).1 hC).1
  refine ⟨fun s => ?_, fun σ hσ => Δ.mem_range_d_of_hasType (Or.inl rfl) hC ?_⟩
  · have hs : s ∈ Δ.d ⁻¹' GX.iPlus C.pt := by
      rw [Δ.dev.preimage_iPlus, h, preimage_univ]; trivial
    have hs' : Δ.d s ∈ dsFutureDirs C.pt := by
      have := hs; rwa [mem_preimage, iPlus_of_deSitter hp] at this
    rw [one_smul]
    exact hs'
  · rw [if_pos rfl, iPlus_of_deSitter hp]
    show Causal.Flat.IsFutureTimelike (dsProj C.pt σ)
    rwa [one_smul] at hσ

end GammaLinkCircle.DevData

end Types

/-! ## 5. The spiral at a BTZ-like apex -/

section Spiral

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The spiral at a BTZ-like future apex** (l.2029–2030, `.btzFuture`, `I = i⁻(ℓ(p))`): from every
point `x` of a gauge band, for each isotropic foliation (`ε² = 1`), a continuous leaf `c` with
`c 0 = x` which is, near every parameter, a future arc of the `ε`-foliation and, between any
`r₁ ≤ r₂`, a chain of future arcs; along it the gauge decreases strictly to `1`, the height tends
to `0` and `c r → p̄`, while the lift `S` of its point of `L` runs to an end of `ℝ` (the leaf
turns infinitely often around `p̄`). -/
theorem IsGaugeBand.spiral_btzFuture {Δ : C.DevData} (hC : C.HasType .btzFuture) {t₀ : ℝ}
    (hb : Δ.IsGaugeBand (-1) t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), Continuous c ∧ c 0 = x ∧ Continuous S ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧
        c r = BiSusp.mk (Δ.E (S r)) t) ∧
      (∀ r, ∃ η > 0, ∀ r₁ r₂, |r₁ - r| < η → |r₂ - r| < η → r₁ ≤ r₂ →
        Δ.suspStructure.IsoFutArc ε (c r₁) (c r₂)) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₁) (c r₂)) ∧
      StrictAnti (fun r => Δ.btzGauge (c r)) ∧ (∀ r, 1 < Δ.btzGauge (c r)) ∧
      Tendsto (fun r => Δ.btzGauge (c r)) atTop (𝓝 1) ∧
      Tendsto (fun r => BiSusp.ht (c r)) atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 C.apexNorth) ∧
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) := by
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzFuture hC
  obtain ⟨c, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hb.exists_leafRay (GammaLinkCircle.btz_data (Or.inr hC)).1 (by norm_num) hdir hsurj hε hx0 hx1
  refine ⟨c, S, h1, h2, h3, h4, fun r => ?_, fun r₁ r₂ h => (h6 r₁ r₂ h).1 rfl, h7, h8, h9, h10,
    h11, h12⟩
  obtain ⟨η, hη, h⟩ := h5 r
  exact ⟨η, hη, fun r₁ r₂ a b hab => (h r₁ r₂ a b hab).1 rfl⟩

/-- **The spiral at a BTZ-like past apex** (`.btzPast`, `I = i⁺(ℓ(p))`): as
`spiral_btzFuture`, the leaf reaching `p̄` in the past: near every parameter a past arc, and
between any `r₁ ≤ r₂` a chain of future arcs from `c r₂` to `c r₁`. -/
theorem IsGaugeBand.spiral_btzPast {Δ : C.DevData} (hC : C.HasType .btzPast) {t₀ : ℝ}
    (hb : Δ.IsGaugeBand 1 t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), Continuous c ∧ c 0 = x ∧ Continuous S ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧
        c r = BiSusp.mk (Δ.E (S r)) t) ∧
      (∀ r, ∃ η > 0, ∀ r₁ r₂, |r₁ - r| < η → |r₂ - r| < η → r₁ ≤ r₂ →
        Δ.suspStructure.IsoFutArc ε (c r₂) (c r₁)) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₂) (c r₁)) ∧
      StrictAnti (fun r => Δ.btzGauge (c r)) ∧ (∀ r, 1 < Δ.btzGauge (c r)) ∧
      Tendsto (fun r => Δ.btzGauge (c r)) atTop (𝓝 1) ∧
      Tendsto (fun r => BiSusp.ht (c r)) atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 C.apexNorth) ∧
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) := by
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzPast hC
  obtain ⟨c, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hb.exists_leafRay (GammaLinkCircle.btz_data (Or.inl hC)).1 (by norm_num) hdir hsurj hε hx0 hx1
  refine ⟨c, S, h1, h2, h3, h4, fun r => ?_, fun r₁ r₂ h => (h6 r₁ r₂ h).2 rfl, h7, h8, h9, h10,
    h11, h12⟩
  obtain ⟨η, hη, h⟩ := h5 r
  exact ⟨η, hη, fun r₁ r₂ a b hab => (h r₁ r₂ a b hab).2 rfl⟩

end GammaLinkCircle.DevData

end Spiral

/-! ## 6. The instances -/

/-- **The instance at `p₀ = isoBasePt`, `.btzFuture`**: a circle of type `.btzFuture` at `p₀`
such that, for every developing data `Δ` (its suspension a causal singular HS-sphere) and both
`ε`, there is a gauge band, a point `x` of it, and a leaf from `x` which is a chain of future
arcs converging to `p̄` with its lifted point running to an end of `ℝ`. -/
theorem btzSpiral_instance_btzFuture :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzFuture ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ ∃ t₀, Δ.IsGaugeBand (-1) t₀ ∧
          ∃ x : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧
            ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), Continuous c ∧ c 0 = x ∧
              (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
              (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₁) (c r₂)) ∧
              Tendsto c atTop (𝓝 C.apexNorth) ∧
              (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := Δ.btz_hsSphere (Or.inr rfl) hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzFuture hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨c, S, hc, hc0, -, hrep, -, hchain, -, -, -, -, hlim, hend⟩ :=
    hb.spiral_btzFuture hC hε hx0 hx1
  exact ⟨h1, h2, h3, t₀, hb, x, hx0, hx1, c, S, hc, hc0,
    fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩, hchain, hlim, hend⟩

/-- **The instance at `p₀ = isoBasePt`, `.btzPast`**: as `btzSpiral_instance_btzFuture`, the leaf
a chain of past arcs. -/
theorem btzSpiral_instance_btzPast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzPast ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ ∃ t₀, Δ.IsGaugeBand 1 t₀ ∧
          ∃ x : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧
            ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), Continuous c ∧ c 0 = x ∧
              (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
              (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₂) (c r₁)) ∧
              Tendsto c atTop (𝓝 C.apexNorth) ∧
              (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := Δ.btz_hsSphere (Or.inl rfl) hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzPast hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨c, S, hc, hc0, -, hrep, -, hchain, -, -, -, -, hlim, hend⟩ :=
    hb.spiral_btzPast hC hε hx0 hx1
  exact ⟨h1, h2, h3, t₀, hb, x, hx0, hx1, c, S, hc, hc0,
    fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩, hchain, hlim, hend⟩

/-! ## 7. The ray on `[0, 1)` -/

/-- The reparametrisation `[0, 1) → [0, ∞)`, `τ ↦ τ/(1 − τ)`. -/
def unitToRay (τ : ℝ) : ℝ := τ / (1 - τ)

theorem unitToRay_zero : unitToRay 0 = 0 := by simp [unitToRay]

theorem continuousOn_unitToRay : ContinuousOn unitToRay (Ico 0 1) :=
  continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun _ hτ =>
    sub_ne_zero.2 (ne_of_gt hτ.2)

theorem unitToRay_mono {τ₁ τ₂ : ℝ} (h₂ : τ₂ < 1) (h : τ₁ ≤ τ₂) :
    unitToRay τ₁ ≤ unitToRay τ₂ := by
  unfold unitToRay
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tendsto_unitToRay : Tendsto unitToRay (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun τ : ℝ => 1 - τ) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => ?_⟩
    · have : Tendsto (fun τ : ℝ => 1 - τ) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · show (0 : ℝ) < 1 - τ
      linarith [show τ < 1 from hτ]
  have h2 := tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp h1)
  refine h2.congr' (eventually_nhdsWithin_of_forall fun τ hτ => ?_)
  have hτ' : (1 : ℝ) - τ ≠ 0 := by linarith [show τ < 1 from hτ]
  simp only [Function.comp_apply, unitToRay]
  field_simp
  ring

/-- **From a ray on `[0, ∞)` to a ray on `[0, 1)`**: `c ∘ unitToRay` is continuous on `[0, 1)`,
starts at `c 0`, keeps every monotone relation of `c`, and has the limit of `c` at `1`. -/
theorem ray_Ico {M : Type*} [TopologicalSpace M] {R : M → M → Prop} {c : ℝ → M}
    (hc : Continuous c) (hR : ∀ r₁ r₂, r₁ ≤ r₂ → R (c r₁) (c r₂)) {z : M}
    (hz : Tendsto c atTop (𝓝 z)) :
    ContinuousOn (c ∘ unitToRay) (Ico 0 1) ∧ (c ∘ unitToRay) 0 = c 0 ∧
      (∀ τ₁ τ₂, τ₁ ≤ τ₂ → τ₂ < 1 → R ((c ∘ unitToRay) τ₁) ((c ∘ unitToRay) τ₂)) ∧
      Tendsto (c ∘ unitToRay) (𝓝[<] 1) (𝓝 z) :=
  ⟨hc.comp_continuousOn continuousOn_unitToRay, by simp [unitToRay_zero],
    fun τ₁ τ₂ h h₂ => hR _ _ (unitToRay_mono h₂ h), hz.comp tendsto_unitToRay⟩

section SpiralIco

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The spiral at a BTZ-like future apex, as a ray on `[0, 1)`** (the roadmap's form): from every
point `x` of a gauge band, for each `ε`, a leaf ray `c`, continuous on `[0, 1)`, `c 0 = x`, every
compact piece `[τ₁, τ₂]` a chain of future arcs, `c τ → p̄` as `τ → 1`, its lifted point `S`
running to an end of `ℝ`. -/
theorem IsGaugeBand.spiral_btzFuture_Ico {Δ : C.DevData} (hC : C.HasType .btzFuture) {t₀ : ℝ}
    (hb : Δ.IsGaugeBand (-1) t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), ContinuousOn c (Ico 0 1) ∧ c 0 = x ∧
      ContinuousOn S (Ico 0 1) ∧
      (∀ τ, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c τ = BiSusp.mk (Δ.E (S τ)) t) ∧
      (∀ τ₁ τ₂, τ₁ ≤ τ₂ → τ₂ < 1 → Δ.suspStructure.IsoFutLeafRel ε (c τ₁) (c τ₂)) ∧
      Tendsto c (𝓝[<] 1) (𝓝 C.apexNorth) ∧
      (Tendsto S (𝓝[<] 1) atTop ∨ Tendsto S (𝓝[<] 1) atBot) := by
  obtain ⟨c, S, hc, hc0, hS, hrep, -, hchain, -, -, -, -, hlim, hend⟩ :=
    hb.spiral_btzFuture hC hε hx0 hx1
  obtain ⟨h1, h2, h3, h4⟩ := ray_Ico hc hchain hlim
  refine ⟨c ∘ unitToRay, S ∘ unitToRay, h1, h2.trans hc0, hS.comp_continuousOn
    continuousOn_unitToRay, fun τ => (hrep (unitToRay τ)).imp fun _ h => ⟨h.1, h.2.2⟩, h3, h4,
    hend.imp (fun h => h.comp tendsto_unitToRay) (fun h => h.comp tendsto_unitToRay)⟩

/-- **The spiral at a BTZ-like past apex, as a ray on `[0, 1)`**: as `spiral_btzFuture_Ico`, every
compact piece a chain of past arcs. -/
theorem IsGaugeBand.spiral_btzPast_Ico {Δ : C.DevData} (hC : C.HasType .btzPast) {t₀ : ℝ}
    (hb : Δ.IsGaugeBand 1 t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ (c : ℝ → BiSusp L) (S : ℝ → ℝ), ContinuousOn c (Ico 0 1) ∧ c 0 = x ∧
      ContinuousOn S (Ico 0 1) ∧
      (∀ τ, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c τ = BiSusp.mk (Δ.E (S τ)) t) ∧
      (∀ τ₁ τ₂, τ₁ ≤ τ₂ → τ₂ < 1 → Δ.suspStructure.IsoFutLeafRel ε (c τ₂) (c τ₁)) ∧
      Tendsto c (𝓝[<] 1) (𝓝 C.apexNorth) ∧
      (Tendsto S (𝓝[<] 1) atTop ∨ Tendsto S (𝓝[<] 1) atBot) := by
  obtain ⟨c, S, hc, hc0, hS, hrep, -, hchain, -, -, -, -, hlim, hend⟩ :=
    hb.spiral_btzPast hC hε hx0 hx1
  obtain ⟨h1, h2, h3, h4⟩ := ray_Ico (R := fun a b => Δ.suspStructure.IsoFutLeafRel ε b a) hc
    hchain hlim
  refine ⟨c ∘ unitToRay, S ∘ unitToRay, h1, h2.trans hc0, hS.comp_continuousOn
    continuousOn_unitToRay, fun τ => (hrep (unitToRay τ)).imp fun _ h => ⟨h.1, h.2.2⟩, h3, h4,
    hend.imp (fun h => h.comp tendsto_unitToRay) (fun h => h.comp tendsto_unitToRay)⟩

end GammaLinkCircle.DevData

end SpiralIco

end GX
