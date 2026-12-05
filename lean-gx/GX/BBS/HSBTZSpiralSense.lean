import GX.BBS.HSBTZSpiral

/-!
# BBS, research: at a BTZ-like apex `p̄`, the isotropic leaves end on an isotropic direction of the other family, and the two foliations spiral around `p̄` in opposite senses (l.2028–2031)

Target `T-bbs-btz-spiral-sense` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N54 § 2), after `T-bbs-btz-spiral` (`GX.BBS.HSBTZSpiral`). `papers/bbs/legacy/labeled/colI_v1.tex`.
0 `sorry`. Imports the strict `GX.BBS.HSBTZSpiral` only (no `Causal.*`, DEC-33).

No label is marked: the sentence of l.2028–2031 has no label. Its index `+1` (l.2031, a winding
number) is not asked.

> Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of each of these
> foliations spiral around $x$. They thus define two singular oriented foliations $\cF_{1}$,
> $\cF_{2}$, where the singularities are precisely the BTZ-like singularitie, \textit{i.e.}
> hyperbolic time-like ones, and have degree $+1$. (l.2028–2031)

## Main declarations (all proved, 0 `sorry`)

Throughout `p = C.pt ∈ dS²`, `p̂ = dsHat p`, `κ² = 1` the side (`κ = −1`: `.btzFuture`; `κ = 1`:
`.btzPast`), `ε² = 1` the foliation.

* **(1) The end of the leaf in `HS²`.** `GX.spiralLimit p κ ε σ = isoCurve ε σ (−κ v*)`,
  `v* = spiralEnd`: for `κ (σ̂ − p̂)` future time-like, `GX.spiralLimit_spec` gives `y ∈ dS²`,
  `y ≠ p`, `dsGauge p y = 1`, `ŷ − p̂ = (κ c) · isoDir (−ε) p` with `c > 0`, `y ∈ isoLeaf (−ε) p`,
  `tpMk p y ≠ 0` and `dirOf p y = dirOf p (κ · isoDir (−ε) p)`. The `ε`-line is excluded by
  `GX.false_of_dsHat_sub_eq_isoDir` (then `σ` would lie on the `ε`-leaf of `p`, against the
  `κ`-time-like `σ̂ − p̂`); `GX.eq_isoCurve_of_dsHat` reads a point of `dS²` with `ŷ = p̂ + a n`
  on the leaf of `p`.
* **(2) The limit direction.** `GX.GammaLinkCircle.DevData.exists_cone_lift_sense`: the conclusion
  of `exists_cone_lift` and `Δ.d (S r) → dirOf p (κ · isoDir (−ε) p)`.
* **(3) Elementary.** `GX.tendsto_atTop_of_tendsto_comp_of_continuous`,
  `GX.tendsto_atBot_of_tendsto_comp_of_continuous` (a continuous `S` running to an end of `ℝ`
  reaches every far point, so `f ∘ S → ℓ` gives `f → ℓ` at that end);
  `GX.tendsto_atTop_iff_atBot_of_ne` (two continuous paths each running to one end, with `f`
  tending along them to two different points, run to opposite ends).
* **(4) The sense.** `…IsGaugeBand.exists_leafRay_sense` (the `κ`-parametrised core, DEC-214),
  `…IsGaugeBand.spiral_btzFuture_sense`, `…IsGaugeBand.spiral_btzPast_sense`: the conclusions of
  `spiral_btzFuture` / `spiral_btzPast` and `Δ.d (S r) → dirOf p (κ · isoDir (−ε) p)`, `κ = −1`
  resp. `1`. `GX.GammaLinkCircle.DevData.tendsto_atTop_iff_atBot_of_iso`: for **any** continuous
  lifts `S, S'` each running to an end, with `Δ.d ∘ S → dirOf p (κ · isoDir (−ε) p)` and
  `Δ.d ∘ S' → dirOf p (κ · isoDir ε p)`, `S → +∞ ↔ S' → −∞` (the limits lie in
  `isoLinkDirs (−ε) p` and `isoLinkDirs ε p`, disjoint: `GX.dirOf_smul_isoDir_mem_isoLinkDirs`,
  `disjoint_isoLinkDirs`). `…IsGaugeBand.spiral_btzFuture_opposite`,
  `…IsGaugeBand.spiral_btzPast_opposite`: for band points `x, x'` (possibly equal), the `ε`-leaf
  from `x` and the `(−ε)`-leaf from `x'` with their lifts, and `S → +∞ ↔ S' → −∞`.
* **Instances.** `GX.btzSpiralSense_instance_btzFuture`, `GX.btzSpiralSense_instance_btzPast`: at
  `p₀ = isoBasePt`, a circle of each type, and for every `Δ` and both `ε` a band, one point `x` of
  it, the `ε`- and `(−ε)`-leaves from `x` converging to `p̄`, their limit directions in
  `isoLinkDirs (−ε) p₀` and `isoLinkDirs ε p₀`, and their lifts running to opposite ends.

## Hypothesis checklist

| roadmap block / N54 § 2 | here |
|---|---|
| (1) `y ∈ dS²`, `y ≠ p`, `dsGauge p y = 1`, `y ∈ isoLeaf (−ε) p`, `dirOf p y = dirOf p (κ isoDir (−ε) p)` | ✓ `spiralLimit_spec` (and `ŷ − p̂ = κc · isoDir (−ε) p`, `c > 0`) |
| (2) `Δ.d (S r) → dirOf p (κ isoDir (−ε) p)` for the `S` of `exists_cone_lift` | ✓ `exists_cone_lift_sense` (same hypotheses, same `S`, `T` conclusion) |
| (3) `S` continuous, `S → ±∞`, `f ∘ S → ℓ` ⇒ `f → ℓ` at `±∞` | ✓ for every filter `l` in place of `𝓝 ℓ`, `f` arbitrary |
| (4) `spiral_btzFuture_sense`, `spiral_btzPast_sense` | ✓ |
| (4) opposite senses, band points `x, x'`, lifts `S` (`ε`, from `x`), `S'` (`−ε`, from `x'`) | ✓ for every pair of lifts with those limit directions (`tendsto_atTop_iff_atBot_of_iso`), and the existence form (`…_opposite`) |
| the index `+1` (l.2031) | not asked |
| instance at `isoBasePt`, both types, one `x`, both `ε` | ✓ every `Δ`, both `ε` |

## SCOPE (disclosed)

* **(a) Definitional choices** (DEC-213). « The sense of turning » is read as the end of `ℝ` to
  which the lift `S` of the leaf's point of `L` runs. Which end each lift takes depends on the
  orientation of `Δ` (replacing `Δ` by its reverse exchanges them: argued, not formalized), so it is not a property of the
  surface; the orientation-free statements are the limit direction `dirOf p (κ · isoDir (−ε) p)`
  and the relation between the two foliations: their lifts run to opposite ends.
* **(b) Not here.** The index `+1` of the singular foliations (l.2031), a winding number; the global
  foliations `𝓕₁, 𝓕₂`; the apex `−p̄`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` chain only.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The end of the leaf in `HS²` -/

section HS2

variable {p : HS 2}

/-- **A point of `dS²` with `ŷ = p̂ + a n`, `n = isoDir e p`, is on the `e`-leaf of `p`**: it is
`isoCurve e p (√Q(p) a)`. -/
theorem eq_isoCurve_of_dsHat {e : ℝ} (hp : p ∈ HS.piece 2 .deSitter) {y : HS 2}
    (hy : y ∈ HS.piece 2 .deSitter) {a : ℝ}
    (h : dsHat y = dsHat p + a • isoDir e (p : 𝕄)) :
    y = isoCurve e p (Real.sqrt (Causal.Flat.minkQ (p : 𝕄)) * a) := by
  have hcy := coe_eq_sqrt_smul_dsHat hy
  set qp := Real.sqrt (Causal.Flat.minkQ (p : 𝕄)) with hqp_def
  set qy := Real.sqrt (Causal.Flat.minkQ (y : 𝕄)) with hqy_def
  have hqp : 0 < qp := Real.sqrt_pos.2 hp
  have hqy : 0 < qy := Real.sqrt_pos.2 hy
  set w : 𝕄 := (p : 𝕄) + (qp * a) • isoDir e (p : 𝕄) with hw
  have hyw : (y : 𝕄) = (qy * qp⁻¹) • w := by
    rw [hcy, h, dsHat, ← hqp_def, hw, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    congr 2
    field_simp
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hyw
    exact raySphere_ne_zero y hyw
  rw [isoCurve, ← hw, ← rayNormalize_smul_of_pos p hw0 (mul_pos hqy (inv_pos.2 hqp)), ← hyw,
    rayNormalize_raySphere]

/-- **The leaf of `σ` does not end on the `ε`-line of `p`**: if `κ (σ̂ − p̂)` is future time-like,
no point `y` of the `ε`-leaf of `σ` has `ŷ − p̂` a multiple of `isoDir ε p` (else `σ` would lie on
the `ε`-leaf of `p`, and `σ̂ − p̂` would be null). -/
theorem false_of_dsHat_sub_eq_isoDir {κ ε : ℝ} (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter)
    {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) {s a : ℝ}
    (hy : dsHat (isoCurve ε σ s) - dsHat p = a • isoDir ε (p : 𝕄)) : False := by
  have hyd := isoCurve_mem_deSitter hε hσ s
  have hyp : isoCurve ε σ s ∈ isoLeaf ε p := by
    rw [eq_isoCurve_of_dsHat hp hyd (a := a) (by rw [← hy]; abel)]
    exact isoCurve_mem_isoLeaf ε p _
  have h1 := isoLeaf_eq_of_mem hε hp hyp
  have h2 := isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ s)
  have hσp : σ ∈ isoLeaf ε p := by
    rw [← h1, h2]; exact mem_isoLeaf_self ε σ
  rw [isoLeaf_eq_range_isoCurve] at hσp
  obtain ⟨s', hs'⟩ := hσp
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hp)
  have hd : dsHat σ - dsHat p =
      ((Real.sqrt (Causal.Flat.minkQ (p : 𝕄)))⁻¹ * s') • isoDir ε (p : 𝕄) := by
    rw [← hs', dsHat_isoCurve hε hp, dsHat, smul_add, smul_smul]
    abel
  have h3 := h.2
  rw [hd, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, hn.2.1] at h3
  simp at h3

/-- **The end of the leaf of `σ` read toward `p̄`**: `y = isoCurve ε σ (−κ v*)`,
`v* = spiralEnd p κ ε σ`. -/
def spiralLimit (p : HS 2) (κ ε : ℝ) (σ : HS 2) : HS 2 :=
  isoCurve ε σ (-κ * spiralEnd p κ ε σ)

/-- `dirOf p (κ · isoDir e p)` is an `e`-isotropic direction at `p` (`κ² = 1`). -/
theorem dirOf_smul_isoDir_mem_isoLinkDirs {κ : ℝ} (hκ : κ ^ 2 = 1) (e : ℝ) (p : HS 2) :
    dirOf p (κ • isoDir e (p : 𝕄)) ∈ isoLinkDirs e p := by
  rcases eq_one_or_neg_one hκ with rfl | rfl
  · rw [one_smul]; exact Or.inl rfl
  · rw [neg_one_smul]; exact Or.inr rfl

/-- **The end of the leaf (N54 § 2)**: for `κ (σ̂ − p̂)` future time-like, the end
`y = spiralLimit p κ ε σ` of the `ε`-leaf of `σ` read toward `p̄` lies in `dS²`, is not `p`, has
gauge `1`, `ŷ − p̂ = (κ c) · isoDir (−ε) p` with `c > 0` (a null vector of the `κ`-half of the
`(−ε)`-isotropic line of `p`), lies on the `(−ε)`-leaf of `p`, and its direction at `p` is
`dirOf p (κ · isoDir (−ε) p)`. -/
theorem spiralLimit_spec {κ ε : ℝ} (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hp : p ∈ HS.piece 2 .deSitter) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) :
    spiralLimit p κ ε σ ∈ HS.piece 2 .deSitter ∧ spiralLimit p κ ε σ ≠ p ∧
      dsGauge p (spiralLimit p κ ε σ) = 1 ∧
      (∃ c : ℝ, 0 < c ∧
        dsHat (spiralLimit p κ ε σ) - dsHat p = (κ * c) • isoDir (-ε) (p : 𝕄)) ∧
      spiralLimit p κ ε σ ∈ isoLeaf (-ε) p ∧ tpMk p (spiralLimit p κ ε σ : 𝕄) ≠ 0 ∧
      dirOf p (spiralLimit p κ ε σ : 𝕄) = dirOf p (κ • isoDir (-ε) (p : 𝕄)) := by
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  have hκ0 : κ ≠ 0 := by rintro rfl; norm_num at hκ
  set V := spiralEnd p κ ε σ with hV
  set y := spiralLimit p κ ε σ with hy_def
  have hqσ : 0 < Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)) := Real.sqrt_pos.2 hσ
  have hqp : 0 < Real.sqrt (Causal.Flat.minkQ (p : 𝕄)) := Real.sqrt_pos.2 hp
  have hyd : y ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσ _
  have hk := spiralSlope_pos (p := p) hε hσ h
  have hgauge : dsGauge p y = 1 := by
    rw [hy_def, spiralLimit, dsGauge_isoCurve_neg hε hσ, ← hV, hV, spiralEnd,
      div_mul_cancel₀ _ hk.ne']
    ring
  set u := dsHat y - dsHat p with hu
  have hQ : Causal.Flat.minkQ u = 0 := by
    rw [hu, minkQ_dsHat_sub hyd hp, hgauge]; ring
  have hBpp : Causal.Flat.minkB (dsHat p) (dsHat p) = 1 := by
    rw [← Causal.Flat.minkQ_eq_minkB, minkQ_dsHat hp]
  have hB : Causal.Flat.minkB (p : 𝕄) u = 0 := by
    rw [coe_eq_sqrt_smul_dsHat hp, Causal.Flat.minkB_smul_left, hu,
      Causal.Flat.minkB_sub_right, Causal.Flat.minkB_comm (dsHat p) (dsHat y), ← dsGauge,
      hgauge, hBpp]
    ring
  -- the time component of `κ (ŷ(v) − p̂)` along the leaf
  have htime : ∀ u₀ : ℝ, (κ • (dsHat (isoCurve ε σ u₀) - dsHat p)).1 =
      κ * ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * ((σ : 𝕄).1 + u₀) - (dsHat p).1) := by
    intro u₀
    rw [dsHat_isoCurve hε hσ]
    simp only [Prod.smul_fst, Prod.fst_sub, Prod.fst_add, isoDir_fst, smul_eq_mul, mul_one]
  have hu0 : u ≠ 0 := by
    intro h0
    have h1 : dsHat p = dsHat σ + ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * (-κ * V)) •
        isoDir ε (σ : 𝕄) := by
      have : dsHat y = dsHat p := sub_eq_zero.1 h0
      rw [← this, hy_def, spiralLimit, dsHat_isoCurve hε hσ, smul_add, smul_smul, dsHat]
    have h2 : dsHat σ - dsHat p = -(((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * (-κ * V)) •
        isoDir ε (σ : 𝕄)) := by rw [h1]; abel
    have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)
    have h3 := h.2
    rw [h2, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_neg, Causal.Flat.minkQ_smul, hn.2.1] at h3
    simp at h3
  have hfst : 0 ≤ (κ • u).1 := by
    have hV0 : 0 < V := spiralEnd_pos hκ hε hp hσ h
    set A := κ * ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * (σ : 𝕄).1 - (dsHat p).1) with hA
    have hlin : ∀ v : ℝ, (κ • (dsHat (isoCurve ε σ (-κ * v)) - dsHat p)).1 =
        A - (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * v := by
      intro v
      rw [htime, hA]
      linear_combination (-(Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * v) * hκ
    have hall : ∀ v < V, (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * v < A := by
      intro v hv
      have := (isoCurve_cone hκ hε hp hσ h hv).2.1.1
      rw [hlin] at this
      linarith
    have hle : (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * V ≤ A := by
      have hc : 0 < (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ := inv_pos.2 hqσ
      have : V ≤ A * Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)) := by
        refine le_of_forall_lt fun v hv => ?_
        have := hall v hv
        rw [inv_mul_lt_iff₀ hqσ] at this
        linarith
      calc (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * V
          ≤ (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
            (A * Real.sqrt (Causal.Flat.minkQ (σ : 𝕄))) :=
            mul_le_mul_of_nonneg_left this hc.le
        _ = A := by field_simp
    have := hlin V
    rw [← spiralLimit, ← hy_def, ← hu] at this
    rw [this]; linarith
  have hiso : IsIsoNull (p : 𝕄) (κ • u) := by
    refine ⟨⟨hfst, ?_⟩, ?_, smul_ne_zero hκ0 hu0, ?_⟩
    · rw [Causal.Flat.minkQ_smul, hQ, mul_zero]
    · rw [Causal.Flat.minkQ_smul, hQ, mul_zero]
    · rw [Causal.Flat.minkB_smul_right, hB, mul_zero]
  -- `κ u` is on the `(−ε)`-ray
  have hbad : ∀ c : ℝ, κ • u ≠ c • isoDir ε (p : 𝕄) := by
    intro c hc
    refine false_of_dsHat_sub_eq_isoDir hε hp hσ h (s := -κ * V) (a := κ * c) ?_
    have : u = κ • (κ • u) := by rw [smul_smul, ← sq, hκ, one_smul]
    rw [← spiralLimit, ← hy_def, ← hu, this, hc, smul_smul]
  obtain ⟨c, hc, hcu⟩ : ∃ c : ℝ, 0 < c ∧ κ • u = c • isoDir (-ε) (p : 𝕄) := by
    rcases isIsoNull_cases (minkQ_pos_of_mem_deSitter hp) hiso with ⟨c, hc, h1⟩ | ⟨c, hc, h1⟩
    · rcases eq_one_or_neg_one hε with rfl | rfl
      · exact absurd h1 (hbad c)
      · exact ⟨c, hc, by rw [neg_neg]; exact h1⟩
    · rcases eq_one_or_neg_one hε with rfl | rfl
      · exact ⟨c, hc, h1⟩
      · exact absurd h1 (hbad c)
  have hu' : u = (κ * c) • isoDir (-ε) (p : 𝕄) := by
    have : u = κ • (κ • u) := by rw [smul_smul, ← sq, hκ, one_smul]
    rw [this, hcu, smul_smul]
  have hyhat : dsHat y = dsHat p + (κ * c) • isoDir (-ε) (p : 𝕄) := by
    rw [← hu', hu]; abel
  -- the class of `y` mod `ℝ p`
  have hcy := coe_eq_sqrt_smul_dsHat hyd
  set qy := Real.sqrt (Causal.Flat.minkQ (y : 𝕄)) with hqy_def
  have hyv : (y : 𝕄) = (qy * c) • (κ • isoDir (-ε) (p : 𝕄)) +
      (qy * (Real.sqrt (Causal.Flat.minkQ (p : 𝕄)))⁻¹) • (p : 𝕄) := by
    rw [hcy, hyhat, dsHat, smul_add, smul_smul, smul_smul, smul_smul, add_comm]
    congr 2
    ring
  have htp : tpMk p (y : 𝕄) =
      tpMk p ((Real.sqrt (Causal.Flat.minkQ (y : 𝕄)) * c) • (κ • isoDir (-ε) (p : 𝕄))) :=
    (tpMk_eq_tpMk_iff p).2 ⟨_, hyv⟩
  have hn0 : tpMk p (κ • isoDir (-ε) (p : 𝕄)) ≠ 0 := by
    rw [tpMk_smul']; exact smul_ne_zero hκ0 (tpMk_isoDir_ne_zero hε' hp)
  have hpos : 0 < qy * c := mul_pos (Real.sqrt_pos.2 hyd) hc
  refine ⟨hyd, isoCurve_ne_of_cone hε hσ h _, hgauge, ⟨c, hc, hu'⟩, ?_, ?_, ?_⟩
  · rw [eq_isoCurve_of_dsHat hp hyd hyhat]
    exact isoCurve_mem_isoLeaf _ p _
  · rw [htp, tpMk_smul']; exact smul_ne_zero hpos.ne' hn0
  · rw [dirOf_congr p htp, dirOf_smul_of_pos p hn0 hpos]

end HS2

/-! ## 2. Elementary: a continuous path to an end of `ℝ` reaches every far point -/

/-- **(3), `+∞`**: if `S` is continuous with `S → +∞` and `f ∘ S → l`, then `f → l` at `+∞`. -/
theorem tendsto_atTop_of_tendsto_comp_of_continuous {X : Type*} {f : ℝ → X} {S : ℝ → ℝ}
    (hSc : Continuous S) (hS : Tendsto S atTop atTop) {l : Filter X}
    (h : Tendsto (f ∘ S) atTop l) : Tendsto f atTop l := by
  rw [tendsto_def] at h ⊢
  intro U hU
  obtain ⟨R, hR⟩ := eventually_atTop.1 (h U hU)
  refine eventually_atTop.2 ⟨S R, fun x hx => ?_⟩
  obtain ⟨r', hr'⟩ := ((tendsto_atTop.1 hS x).and (eventually_ge_atTop R)).exists
  obtain ⟨r, hr, hrx⟩ := intermediate_value_Icc hr'.2 hSc.continuousOn ⟨hx, hr'.1⟩
  have := hR r hr.1
  rw [Function.comp_apply, hrx] at this
  exact this

/-- **(3), `−∞`**: if `S` is continuous with `S → −∞` and `f ∘ S → l`, then `f → l` at `−∞`. -/
theorem tendsto_atBot_of_tendsto_comp_of_continuous {X : Type*} {f : ℝ → X} {S : ℝ → ℝ}
    (hSc : Continuous S) (hS : Tendsto S atTop atBot) {l : Filter X}
    (h : Tendsto (f ∘ S) atTop l) : Tendsto f atBot l := by
  have hg : Tendsto (fun x => f (-x)) atTop l :=
    tendsto_atTop_of_tendsto_comp_of_continuous (S := fun r => -S r) hSc.neg
      (tendsto_neg_atBot_atTop.comp hS) (by simpa only [Function.comp_def, neg_neg] using h)
  have := hg.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def, neg_neg] using this

/-- **Opposite ends**: two continuous paths `S, S'` each running to an end of `ℝ`, along which `f`
tends to two different points, run to opposite ends: `S → +∞ ↔ S' → −∞`. -/
theorem tendsto_atTop_iff_atBot_of_ne {X : Type*} [TopologicalSpace X] [T2Space X] {f : ℝ → X}
    {S S' : ℝ → ℝ} (hSc : Continuous S) (hS'c : Continuous S')
    (hend : Tendsto S atTop atTop ∨ Tendsto S atTop atBot)
    (hend' : Tendsto S' atTop atTop ∨ Tendsto S' atTop atBot) {a b : X} (hab : a ≠ b)
    (ha : Tendsto (fun r => f (S r)) atTop (𝓝 a)) (hb : Tendsto (fun r => f (S' r)) atTop (𝓝 b)) :
    Tendsto S atTop atTop ↔ Tendsto S' atTop atBot := by
  constructor
  · intro h
    rcases hend' with h' | h'
    · exact absurd (tendsto_nhds_unique (tendsto_atTop_of_tendsto_comp_of_continuous hSc h ha)
        (tendsto_atTop_of_tendsto_comp_of_continuous hS'c h' hb)) hab
    · exact h'
  · intro h'
    rcases hend with h | h
    · exact h
    · exact absurd (tendsto_nhds_unique (tendsto_atBot_of_tendsto_comp_of_continuous hSc h ha)
        (tendsto_atBot_of_tendsto_comp_of_continuous hS'c h' hb)) hab

/-! ## 3. The limit direction of the lift -/

section Lift

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The leaf toward `p̄` ends on the `(−ε)`-isotropic direction** (N54 § 2): under the hypotheses
of `exists_cone_lift`, its conclusion holds together with
`Δ.d (S r) → dirOf p (κ · isoDir (−ε) p)`. -/
theorem exists_cone_lift_sense (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ ε : ℝ}
    (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    (hsurj : ∀ σ : Link C.pt, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt σ) → σ ∈ range Δ.d)
    {s₀ t₁ : ℝ} (ht0 : 0 < t₁) (htπ : t₁ < Real.pi)
    (hσd : arcPt C.pt (Δ.vlift s₀) t₁ ∈ HS.piece 2 .deSitter)
    (hσ : Causal.Flat.IsFutureTimelike
      (κ • (dsHat (arcPt C.pt (Δ.vlift s₀) t₁) - dsHat C.pt))) :
    ∃ S T : ℝ → ℝ, Continuous S ∧ Continuous T ∧ (∀ r, 0 < T r ∧ T r < Real.pi) ∧ S 0 = s₀ ∧
      T 0 = t₁ ∧ (∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) =
        isoCurve ε (arcPt C.pt (Δ.vlift s₀) t₁)
          (-κ * spiralParam (spiralEnd C.pt κ ε (arcPt C.pt (Δ.vlift s₀) t₁)) r)) ∧
      Tendsto (fun r => Δ.d (S r)) atTop
        (𝓝 (dirOf C.pt (κ • isoDir (-ε) (C.pt : 𝕄)))) := by
  obtain ⟨S, T, hSc, hTc, hT, hS0, hT0, hS⟩ :=
    Δ.exists_cone_lift hp hκ hε hdir hsurj ht0 htπ hσd hσ (s₀ := s₀)
  refine ⟨S, T, hSc, hTc, hT, hS0, hT0, hS, ?_⟩
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t₁ with hσ₀
  set V := spiralEnd C.pt κ ε σ₀ with hV
  obtain ⟨-, -, -, -, -, hy0, hydir⟩ := spiralLimit_spec hκ hε hp hσd hσ
  have hd : ∀ r, Δ.d (S r) = dirOf C.pt ((isoCurve ε σ₀ (-κ * spiralParam V r) : HS 2) : 𝕄) :=
    fun r => by
      rw [← hS r, dirOf_arcPt C.pt (Δ.tpMk_vlift_ne _) (hT r).1 (hT r).2, Δ.dirOf_vlift]
  have hγ : Tendsto (fun r => ((isoCurve ε σ₀ (-κ * spiralParam V r) : HS 2) : 𝕄)) atTop
      (𝓝 ((spiralLimit C.pt κ ε σ₀ : HS 2) : 𝕄)) :=
    (continuous_subtype_val.tendsto _).comp
      (((continuous_isoCurve hε hσd).tendsto _).comp ((tendsto_spiralParam V).const_mul (-κ)))
  have hopen : IsOpen {w : 𝕄 | tpMk C.pt w ≠ 0} :=
    (continuous_tpMk C.pt).isOpen_preimage _ isOpen_compl_singleton
  have hcont : ContinuousAt (dirOf C.pt) ((spiralLimit C.pt κ ε σ₀ : HS 2) : 𝕄) :=
    (continuousOn_dirOf C.pt).continuousAt (hopen.mem_nhds hy0)
  have := hcont.tendsto.comp hγ
  rw [hydir] at this
  simp only [hd]
  exact this

end GammaLinkCircle.DevData

end Lift

/-! ## 4. The leaf ray with its limit direction, and the opposite senses -/

section Ray

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The leaf ray from a point of the band, with its sense** (the core, `κ`-parametrised,
DEC-214): the conclusion of `IsGaugeBand.exists_leafRay` together with
`Δ.d (S r) → dirOf p (κ · isoDir (−ε) p)`. -/
theorem IsGaugeBand.exists_leafRay_sense {Δ : C.DevData} {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀)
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
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) ∧
      Tendsto (fun r => Δ.d (S r)) atTop (𝓝 (dirOf C.pt (κ • isoDir (-ε) (C.pt : 𝕄)))) := by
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
  obtain ⟨S, T, hSc, hTc, hT, hS0, hT0, hS, hdlim⟩ :=
    Δ.exists_cone_lift_sense hp hκ hε hdir hsurj ht0 htπ hσd hσ (s₀ := s₀)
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
    ?_, ?_, hβlim, hht, C.tendsto_apexNorth_of_ht hht, hend, hdlim⟩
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

/-- **The two foliations turn in opposite senses** (N54 § 2): for any two continuous lifts `S, S'`
each running to an end of `ℝ`, along which the developed directions tend to
`dirOf p (κ · isoDir (−ε) p)` and `dirOf p (κ · isoDir ε p)` (the limits of an `ε`-leaf and of a
`(−ε)`-leaf), `S → +∞ ↔ S' → −∞`. -/
theorem tendsto_atTop_iff_atBot_of_iso (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter)
    {κ ε : ℝ} (hκ : κ ^ 2 = 1) (hε : ε ^ 2 = 1) {S S' : ℝ → ℝ} (hSc : Continuous S)
    (hS'c : Continuous S') (hend : Tendsto S atTop atTop ∨ Tendsto S atTop atBot)
    (hend' : Tendsto S' atTop atTop ∨ Tendsto S' atTop atBot)
    (hlim : Tendsto (fun r => Δ.d (S r)) atTop (𝓝 (dirOf C.pt (κ • isoDir (-ε) (C.pt : 𝕄)))))
    (hlim' : Tendsto (fun r => Δ.d (S' r)) atTop (𝓝 (dirOf C.pt (κ • isoDir ε (C.pt : 𝕄))))) :
    Tendsto S atTop atTop ↔ Tendsto S' atTop atBot := by
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  have hne : dirOf C.pt (κ • isoDir (-ε) (C.pt : 𝕄)) ≠ dirOf C.pt (κ • isoDir ε (C.pt : 𝕄)) := by
    intro h
    have h1 := dirOf_smul_isoDir_mem_isoLinkDirs hκ (-ε) C.pt
    have h2 := dirOf_smul_isoDir_mem_isoLinkDirs hκ ε C.pt
    rw [h] at h1
    have hd := disjoint_isoLinkDirs hε hp
    exact Set.disjoint_left.1 hd h2 h1
  exact tendsto_atTop_iff_atBot_of_ne hSc hS'c hend hend' hne hlim hlim'

end GammaLinkCircle.DevData

end Ray

/-! ## 5. The sense at the BTZ-like types -/

section Spiral

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

/-- **The spiral at a BTZ-like future apex, with its sense** (l.2029–2030, `.btzFuture`): the
conclusion of `spiral_btzFuture`, and the developed direction of the leaf's point of `L` tends to
`dirOf p (−isoDir (−ε) p)`, the past `(−ε)`-isotropic direction at `p`. -/
theorem IsGaugeBand.spiral_btzFuture_sense {Δ : C.DevData} (hC : C.HasType .btzFuture) {t₀ : ℝ}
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
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) ∧
      Tendsto (fun r => Δ.d (S r)) atTop
        (𝓝 (dirOf C.pt ((-1 : ℝ) • isoDir (-ε) (C.pt : 𝕄)))) := by
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzFuture hC
  obtain ⟨c, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    hb.exists_leafRay_sense (GammaLinkCircle.btz_data (Or.inr hC)).1 (by norm_num) hdir hsurj hε
      hx0 hx1
  refine ⟨c, S, h1, h2, h3, h4, fun r => ?_, fun r₁ r₂ h => (h6 r₁ r₂ h).1 rfl, h7, h8, h9, h10,
    h11, h12, h13⟩
  obtain ⟨η, hη, h⟩ := h5 r
  exact ⟨η, hη, fun r₁ r₂ a b hab => (h r₁ r₂ a b hab).1 rfl⟩

/-- **The spiral at a BTZ-like past apex, with its sense** (`.btzPast`): the conclusion of
`spiral_btzPast`, and the developed direction tends to `dirOf p (isoDir (−ε) p)`, the future
`(−ε)`-isotropic direction at `p`. -/
theorem IsGaugeBand.spiral_btzPast_sense {Δ : C.DevData} (hC : C.HasType .btzPast) {t₀ : ℝ}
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
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) ∧
      Tendsto (fun r => Δ.d (S r)) atTop
        (𝓝 (dirOf C.pt ((1 : ℝ) • isoDir (-ε) (C.pt : 𝕄)))) := by
  obtain ⟨hdir, hsurj⟩ := Δ.dirs_btzPast hC
  obtain ⟨c, S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
    hb.exists_leafRay_sense (GammaLinkCircle.btz_data (Or.inl hC)).1 (by norm_num) hdir hsurj hε
      hx0 hx1
  refine ⟨c, S, h1, h2, h3, h4, fun r => ?_, fun r₁ r₂ h => (h6 r₁ r₂ h).2 rfl, h7, h8, h9, h10,
    h11, h12, h13⟩
  obtain ⟨η, hη, h⟩ := h5 r
  exact ⟨η, hη, fun r₁ r₂ a b hab => (h r₁ r₂ a b hab).2 rfl⟩

/-- **Opposite senses at a BTZ-like future apex**: for two points `x, x'` of a gauge band (possibly
equal), the `ε`-leaf `c` from `x` and the `(−ε)`-leaf `c'` from `x'`, both chains of future arcs
converging to `p̄`, have lifts `S, S'` each running to an end of `ℝ`, and `S → +∞ ↔ S' → −∞`. -/
theorem IsGaugeBand.spiral_btzFuture_opposite {Δ : C.DevData} (hC : C.HasType .btzFuture)
    {t₀ : ℝ} (hb : Δ.IsGaugeBand (-1) t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x x' : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) (hx0' : 0 < BiSusp.ht x')
    (hx1' : BiSusp.ht x' < t₀) :
    ∃ (c c' : ℝ → BiSusp L) (S S' : ℝ → ℝ), c 0 = x ∧ c' 0 = x' ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c' r = BiSusp.mk (Δ.E (S' r)) t) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₁) (c r₂)) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel (-ε) (c' r₁) (c' r₂)) ∧
      Tendsto c atTop (𝓝 C.apexNorth) ∧ Tendsto c' atTop (𝓝 C.apexNorth) ∧
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) ∧
      (Tendsto S atTop atTop ↔ Tendsto S' atTop atBot) := by
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  obtain ⟨c, S, -, hc0, hSc, hrep, -, hchain, -, -, -, -, hlim, hend, hd⟩ :=
    hb.spiral_btzFuture_sense hC hε hx0 hx1
  obtain ⟨c', S', -, hc0', hSc', hrep', -, hchain', -, -, -, -, hlim', hend', hd'⟩ :=
    hb.spiral_btzFuture_sense hC hε' hx0' hx1'
  rw [neg_neg] at hd'
  exact ⟨c, c', S, S', hc0, hc0', fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩,
    fun r => (hrep' r).imp fun _ h => ⟨h.1, h.2.2⟩, hchain, hchain', hlim, hlim', hend,
    Δ.tendsto_atTop_iff_atBot_of_iso (GammaLinkCircle.btz_data (Or.inr hC)).1 (by norm_num) hε
      hSc hSc' hend hend' hd hd'⟩

/-- **Opposite senses at a BTZ-like past apex**: as `spiral_btzFuture_opposite`, the leaves chains
of past arcs. -/
theorem IsGaugeBand.spiral_btzPast_opposite {Δ : C.DevData} (hC : C.HasType .btzPast)
    {t₀ : ℝ} (hb : Δ.IsGaugeBand 1 t₀) {ε : ℝ} (hε : ε ^ 2 = 1) {x x' : BiSusp L}
    (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) (hx0' : 0 < BiSusp.ht x')
    (hx1' : BiSusp.ht x' < t₀) :
    ∃ (c c' : ℝ → BiSusp L) (S S' : ℝ → ℝ), c 0 = x ∧ c' 0 = x' ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
      (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c' r = BiSusp.mk (Δ.E (S' r)) t) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₂) (c r₁)) ∧
      (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel (-ε) (c' r₂) (c' r₁)) ∧
      Tendsto c atTop (𝓝 C.apexNorth) ∧ Tendsto c' atTop (𝓝 C.apexNorth) ∧
      (Tendsto S atTop atTop ∨ Tendsto S atTop atBot) ∧
      (Tendsto S atTop atTop ↔ Tendsto S' atTop atBot) := by
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  obtain ⟨c, S, -, hc0, hSc, hrep, -, hchain, -, -, -, -, hlim, hend, hd⟩ :=
    hb.spiral_btzPast_sense hC hε hx0 hx1
  obtain ⟨c', S', -, hc0', hSc', hrep', -, hchain', -, -, -, -, hlim', hend', hd'⟩ :=
    hb.spiral_btzPast_sense hC hε' hx0' hx1'
  rw [neg_neg] at hd'
  exact ⟨c, c', S, S', hc0, hc0', fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩,
    fun r => (hrep' r).imp fun _ h => ⟨h.1, h.2.2⟩, hchain, hchain', hlim, hlim', hend,
    Δ.tendsto_atTop_iff_atBot_of_iso (GammaLinkCircle.btz_data (Or.inl hC)).1 (by norm_num) hε
      hSc hSc' hend hend' hd hd'⟩

end GammaLinkCircle.DevData

end Spiral

/-! ## 6. The instances -/

/-- **The instance at `p₀ = isoBasePt`, `.btzFuture`**: a circle of type `.btzFuture` at `p₀` such
that, for every developing data `Δ` and both `ε`, there is a gauge band and one point `x` of it from
which the `ε`-leaf `c` and the `(−ε)`-leaf `c'` (chains of future arcs) converge to `p̄`, the
developed directions of their lifts `S, S'` tend to a point of `isoLinkDirs (−ε) p₀` and to a point
of `isoLinkDirs ε p₀`, and `S, S'` run to opposite ends of `ℝ`. -/
theorem btzSpiralSense_instance_btzFuture :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzFuture ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → ∃ t₀, Δ.IsGaugeBand (-1) t₀ ∧
        ∃ x : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧
          ∃ (c c' : ℝ → BiSusp L) (S S' : ℝ → ℝ), c 0 = x ∧ c' 0 = x ∧
            (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
            (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c' r = BiSusp.mk (Δ.E (S' r)) t) ∧
            (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₁) (c r₂)) ∧
            (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel (-ε) (c' r₁) (c' r₂)) ∧
            Tendsto c atTop (𝓝 C.apexNorth) ∧ Tendsto c' atTop (𝓝 C.apexNorth) ∧
            (∃ σ ∈ isoLinkDirs (-ε) C.pt, Tendsto (fun r => Δ.d (S r)) atTop (𝓝 σ)) ∧
            (∃ σ ∈ isoLinkDirs ε C.pt, Tendsto (fun r => Δ.d (S' r)) atTop (𝓝 σ)) ∧
            ((Tendsto S atTop atTop ∧ Tendsto S' atTop atBot) ∨
              (Tendsto S atTop atBot ∧ Tendsto S' atTop atTop)) := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  have hp := (GammaLinkCircle.btz_data (Or.inr hC)).1
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzFuture hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨c, S, -, hc0, hSc, hrep, -, hchain, -, -, -, -, hlim, hend, hd⟩ :=
    hb.spiral_btzFuture_sense hC hε hx0 hx1
  obtain ⟨c', S', -, hc0', hSc', hrep', -, hchain', -, -, -, -, hlim', hend', hd'⟩ :=
    hb.spiral_btzFuture_sense hC hε' hx0 hx1
  rw [neg_neg] at hd'
  have hiff := Δ.tendsto_atTop_iff_atBot_of_iso hp (by norm_num) hε hSc hSc' hend hend' hd hd'
  refine ⟨t₀, hb, x, hx0, hx1, c, c', S, S', hc0, hc0',
    fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩, fun r => (hrep' r).imp fun _ h => ⟨h.1, h.2.2⟩,
    hchain, hchain', hlim, hlim', ⟨_, dirOf_smul_isoDir_mem_isoLinkDirs (by norm_num) _ _, hd⟩,
    ⟨_, dirOf_smul_isoDir_mem_isoLinkDirs (by norm_num) _ _, hd'⟩, ?_⟩
  rcases hend with h | h
  · exact Or.inl ⟨h, hiff.1 h⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases hend' with h' | h'
    · exact h'
    · exact (h.not_tendsto disjoint_atBot_atTop (hiff.2 h')).elim

/-- **The instance at `p₀ = isoBasePt`, `.btzPast`**: as `btzSpiralSense_instance_btzFuture`, the
leaves chains of past arcs. -/
theorem btzSpiralSense_instance_btzPast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzPast ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → ∃ t₀, Δ.IsGaugeBand 1 t₀ ∧
        ∃ x : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧
          ∃ (c c' : ℝ → BiSusp L) (S S' : ℝ → ℝ), c 0 = x ∧ c' 0 = x ∧
            (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c r = BiSusp.mk (Δ.E (S r)) t) ∧
            (∀ r, ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧ c' r = BiSusp.mk (Δ.E (S' r)) t) ∧
            (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel ε (c r₂) (c r₁)) ∧
            (∀ r₁ r₂, r₁ ≤ r₂ → Δ.suspStructure.IsoFutLeafRel (-ε) (c' r₂) (c' r₁)) ∧
            Tendsto c atTop (𝓝 C.apexNorth) ∧ Tendsto c' atTop (𝓝 C.apexNorth) ∧
            (∃ σ ∈ isoLinkDirs (-ε) C.pt, Tendsto (fun r => Δ.d (S r)) atTop (𝓝 σ)) ∧
            (∃ σ ∈ isoLinkDirs ε C.pt, Tendsto (fun r => Δ.d (S' r)) atTop (𝓝 σ)) ∧
            ((Tendsto S atTop atTop ∧ Tendsto S' atTop atBot) ∨
              (Tendsto S atTop atBot ∧ Tendsto S' atTop atTop)) := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  have hε' : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε
  have hp := (GammaLinkCircle.btz_data (Or.inl hC)).1
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzPast hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨c, S, -, hc0, hSc, hrep, -, hchain, -, -, -, -, hlim, hend, hd⟩ :=
    hb.spiral_btzPast_sense hC hε hx0 hx1
  obtain ⟨c', S', -, hc0', hSc', hrep', -, hchain', -, -, -, -, hlim', hend', hd'⟩ :=
    hb.spiral_btzPast_sense hC hε' hx0 hx1
  rw [neg_neg] at hd'
  have hiff := Δ.tendsto_atTop_iff_atBot_of_iso hp (by norm_num) hε hSc hSc' hend hend' hd hd'
  refine ⟨t₀, hb, x, hx0, hx1, c, c', S, S', hc0, hc0',
    fun r => (hrep r).imp fun _ h => ⟨h.1, h.2.2⟩, fun r => (hrep' r).imp fun _ h => ⟨h.1, h.2.2⟩,
    hchain, hchain', hlim, hlim', ⟨_, dirOf_smul_isoDir_mem_isoLinkDirs (by norm_num) _ _, hd⟩,
    ⟨_, dirOf_smul_isoDir_mem_isoLinkDirs (by norm_num) _ _, hd'⟩, ?_⟩
  rcases hend with h | h
  · exact Or.inl ⟨h, hiff.1 h⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases hend' with h' | h'
    · exact h'
    · exact (h.not_tendsto disjoint_atBot_atTop (hiff.2 h')).elim

end GX
