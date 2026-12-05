import GX.BBS.HSBTZSphere
import GX.BBS.HSApexDegree
import GX.BBS.HSIsotropicOrient

/-!
# BBS, research: the `Γ_p`-invariant gauge `β = B(ŷ, p̂)` of a BTZ-like apex `p̄` measures the height, and is strictly monotone along every future isotropic arc near `p̄`

Target `T-bbs-btz-gauge` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N53 § 3), the
first step of the spiral of l.2029–2030, `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`.
Imports strict `GX.BBS` modules only (`HSBTZSphere`, `HSApexDegree`, `HSIsotropicOrient`; no
`Causal.*`, DEC-33).

No label is marked: the sentence of l.2029–2031 has no label, and the spiral itself (the leaf
followed to `p̄`) is T-bbs-btz-spiral, not here.

> Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of each of these
> foliations spiral around $x$. They thus define two singular oriented foliations $\cF_{1}$,
> $\cF_{2}$, where the singularities are precisely the BTZ-like singularitie, \textit{i.e.}
> hyperbolic time-like ones, and have degree $+1$. (l.2029–2031)

> If $I=i^+(\ell(p))$, then $L=i^+(L)$ and $i^-(L)=\emptyset$. The singularity is then called a
> \textit{BTZ-like past singularity}. [...] The singularity is then called a \textit{BTZ-like
> future singularity}. (l.872–876)

## Main declarations (all proved, 0 `sorry`)

Throughout `p ∈ dS²`, `p̂ = dsHat p`, `ŷ = dsHat y` (`Q = 1`), `κ² = 1` the side read (`κ = −1`:
the past of `p`, `κ = 1`: its future; « past time-like » is `IsFutureTimelike (−v)`, as
`GX.dsPastDirs`).

* **(1) The HS² half.** The gauge `GX.dsGauge p y = B(ŷ, p̂)`; `Γ_p`-invariant for every `y`
  (`GX.dsGauge_smul`). Along the arc `y = [cos t p + sin t w]`: the exact formulas
  `GX.minkQ_arcVec`, `GX.minkB_arcVec` (with `λ = GX.arcLam`, `Q(w′) = GX.arcPerpQ`), the pointwise
  reading `GX.arcPt_gauge` (`y ∈ dS²`, `κ (ŷ − p̂)` future time-like, `β > 1`, `β² Q(V) = a² Q(p)`),
  and `GX.exists_arcPt_gauge`: for a direction `κ`-time-like at `p`, all three for `0 < t < t₁`.
  Along the `ε`-leaf, `β` is affine (`GX.dsGauge_isoCurve`, slope `B(n, p̂)/√Q(σ)`) and, when
  `κ (σ̂ − p̂)` is future time-like, `κ β` increases strictly (`GX.dsGauge_isoCurve_strict`).
* **(2) The gauge of `𝔢(L)`.** `GX.GammaLinkCircle.DevData.btzGauge Δ`: `β_p (e x)` for a chart `e`
  of `Δ.suspStructure` at `x` (`1` at the apices), chart-independent (`…btzGauge_eq_of_mem`), and
  `β_p [cos t p + sin t w(s)]` at `[E s, t]` (`…btzGauge_mk`). `…IsGaugeBand Δ κ t₀` collects: `t₀ ∈
  ]0, π/2[`; every `x` with `0 < ht x < t₀` in `regDeSitter`, read in every chart in the `κ`
  time-like cone of `p`, with gauge `> 1`; the uniform comparison both ways (`ht_lt`,
  `lt_one_add`). `…exists_isGaugeBand` builds it when every developed direction is `κ`-time-like
  (compactness of a period through `GX.exists_bound_of_periodic`, `GX.exists_pos_le_of_periodic`,
  and the explicit estimates `GX.gauge_bounds_real`, `GX.gauge_lower_real`,
  `GX.gauge_upper_real`); `…exists_isGaugeBand_of_iMinusL` (`κ = −1`),
  `…exists_isGaugeBand_of_iPlusL` (`κ = 1`), `…exists_isGaugeBand_btzFuture`,
  `…exists_isGaugeBand_btzPast`.
* **(3) Monotonicity.** `…IsGaugeBand.lt_on_arc`: along a future arc of the `ε`-foliation starting
  in the band, `κ β` increases strictly between any two distinct points;
  `…IsGaugeBand.lt_of_isoFutArc` (its ends), `…btzGauge_lt_of_isoFutArc` (`.btzFuture`, decreasing),
  `…lt_btzGauge_of_isoFutArc` (`.btzPast`, increasing); `…IsGaugeBand.exists_isoFutArc`: from every
  point of the band, for each `ε`, a future arc to some `y ≠ x` of the band.
* **Instances.** `GX.btzGauge_instance_btzFuture`, `GX.btzGauge_instance_btzPast`: at `p₀ =
  isoBasePt`, a circle of each type, and for every `Δ` (its suspension a causal singular
  HS-sphere) and both `ε`: `t₀`, a point of the band and a non-trivial future arc in the band with
  the gauge strictly decreasing (resp. increasing); `GX.btzGauge_instance_eps` (`ε = ±1`).

## Hypothesis checklist

| roadmap block / N53 § 3 | here |
|---|---|
| `p ∈ dS²`, `β_p(y) = B(ŷ, p̂)`, `Γ_p`-invariant | ✓ for every `y` (`0` off `dS²` on both sides) |
| `y = arcPt p w t`, `dsProj p w` past (future) time-like, `0 < t` small: `y ∈ dS²`, `ŷ − p̂` past (future) time-like, `β > 1` | ✓ (`κ = −1` / `κ = 1`) |
| along the `ε`-leaf `β` affine, strictly decreasing when `σ̂ − p̂` past time-like (increasing when future) | ✓ |
| `C.pt ∈ dS²`, `C.iMinusL = univ` or `C.iPlusL = univ` (`.btzFuture`, `.btzPast`), every `Δ` | ✓ both hypotheses as stated, and the types through `HasType.iPlusL_iMinusL` |
| gauge `β_p (e x)` for every chart, chart-independent | ✓ |
| `t₀ ∈ (0, π/2)`, band in `regDeSitter`, read past (future) time-like | ✓ in every chart |
| `∀ δ > 0, ∃ η > 0, … gauge x < 1 + η → ht x < δ`; `gauge → 1` as `ht → 0` | ✓ (`ht_lt`, `lt_one_add`) |
| monotone along every `IsoFutArc` inside the band | ⚠ weakened (assumes less): the arc need only start in the band (`lt_on_arc`) |
| at every `x` of the band, each `ε`, a future arc to `y ≠ x` of the band | ✓ |
| instance: both types at `isoBasePt`, every `Δ`, both `ε` | ✓ |

## SCOPE (disclosed)

* **(a) Definitional choices** (the delegation of DEC-213; at the second apex `−p̄` the value 1 is a bare
  convention, its limit there being `−1`, and no statement uses it): the gauge of `𝔢(L)` is read in the
  chart `chartFor` of `Δ.suspStructure` and set to `1` at the two apices (where no chart reads it;
  `1` is its limit at `p̄`, `lt_one_add`). The `κ`-parametrised band (DEC-214) covers both types
  at once; the side `κ = −1` is the paper's « BTZ-like future », whose regular points near `p̄`
  lie in the past of `p` (developed image `i⁻(ℓ(p))`).
* **(b) Not here.** The spiral itself (T-bbs-btz-spiral): the leaf followed to `p̄`, the point
  where `β` reaches `1` at finite parameter (`ŷ − p̂` null there, not `ŷ = p̂`), its convergence and
  winding; the « degree `+1` » of the singular foliations (an index, not in the library). The
  apex `−p̄` (`t = π`) is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS` chain only.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The HS² half -/

/-- **The de Sitter gauge at `p`**: `β_p(y) = B(ŷ, p̂)`, `ŷ = dsHat y` (`0` off `dS²`). -/
def dsGauge (p y : HS 2) : ℝ := Causal.Flat.minkB (dsHat y) (dsHat p)

section HS2

variable {p : HS 2}

theorem dsGauge_smul (g : GammaP p) (y : HS 2) :
    dsGauge p ((g : Causal.Flat.lorentz 2) • y) = dsGauge p y := by
  by_cases hy : y ∈ HS.piece 2 .deSitter
  · have hpfix : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (dsHat p) = dsHat p := by
      rw [dsHat, map_smul]
      congr 1
      exact g.2
    unfold dsGauge
    rw [dsHat_smul _ hy]
    conv_lhs => rw [← hpfix]
    exact Causal.Flat.lorentz.minkB_apply (g : Causal.Flat.lorentz 2).2 _ _
  · have hy' : (g : Causal.Flat.lorentz 2) • y ∉ HS.piece 2 .deSitter := fun h =>
      hy ((HS.smul_mem_piece_iff _).1 h)
    unfold dsGauge
    rw [dsHat_eq_zero hy, dsHat_eq_zero hy', Causal.Flat.minkB_zero_left]

theorem dsGauge_isoCurve {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (s : ℝ) :
    dsGauge p (isoCurve ε σ s) = dsGauge p σ +
      s * ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
        Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)) := by
  have hσ' : dsHat σ = (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ • (σ : 𝕄) := rfl
  unfold dsGauge
  rw [dsHat_isoCurve hε hσ, hσ', Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left]
  ring

theorem minkB_isoDir_dsHat {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat σ) = 0 := by
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)
  rw [dsHat, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, hn.2.2.2, mul_zero]

theorem dsGauge_isoCurve_strict {ε κ : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter)
    (hT : Causal.Flat.IsFutureTimelike (κ • (dsHat σ - dsHat p))) {s s' : ℝ} (hs : s < s') :
    0 < κ * (dsGauge p (isoCurve ε σ s') - dsGauge p (isoCurve ε σ s)) := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hn := isIsoNull_isoDir hε hq
  have hneg := Causal.Flat.minkB_neg_of_future hn.1 hn.2.2.1 hT
  rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, minkB_isoDir_dsHat hε hσ]
    at hneg
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hq)
  rw [dsGauge_isoCurve hε hσ, dsGauge_isoCurve hε hσ]
  have e : κ * (dsGauge p σ + s' * ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
        Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)) - (dsGauge p σ + s *
        ((Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
        Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)))) =
      (s' - s) * (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
        (-(κ * (0 - Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (dsHat p)))) := by ring
  rw [e]
  exact mul_pos (mul_pos (sub_pos.2 hs) hk) (by linarith)

theorem minkQ_perpLin (w : 𝕄) :
    Causal.Flat.minkQ (perpLin p w) = Causal.Flat.minkQ (p : 𝕄) ^ 2 * Causal.Flat.minkQ w -
      Causal.Flat.minkQ (p : 𝕄) * Causal.Flat.minkB (p : 𝕄) w ^ 2 := by
  have h1 := Causal.Flat.minkQ_eq_minkB (p : 𝕄)
  have h2 := Causal.Flat.minkQ_eq_minkB w
  rw [Causal.Flat.minkQ_eq_minkB, perpLin_apply]
  simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right]
  rw [Causal.Flat.minkB_comm w (p : 𝕄), ← h1, ← h2]
  ring

theorem minkB_perpLin_self (w : 𝕄) :
    Causal.Flat.minkB (perpLin p w) w * Causal.Flat.minkQ (p : 𝕄) =
      Causal.Flat.minkQ (perpLin p w) := by
  have h1 := Causal.Flat.minkQ_eq_minkB (p : 𝕄)
  have h2 := Causal.Flat.minkQ_eq_minkB w
  rw [minkQ_perpLin, perpLin_apply]
  simp only [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_left]
  rw [← h2]
  ring

/-- The coefficient `λ = B(p, w)/Q(p)` of `p` in `w`. -/
def arcLam (p : HS 2) (w : 𝕄) : ℝ := Causal.Flat.minkB (p : 𝕄) w / Causal.Flat.minkQ (p : 𝕄)

/-- `Q(w′)`, `w′ = w − λ p` the `p`-orthogonal part of `w`. -/
def arcPerpQ (p : HS 2) (w : 𝕄) : ℝ :=
  Causal.Flat.minkQ (perpLin p w) / Causal.Flat.minkQ (p : 𝕄) ^ 2

theorem minkQ_arcVec (hP : Causal.Flat.minkQ (p : 𝕄) ≠ 0) (w : 𝕄) (t : ℝ) :
    Causal.Flat.minkQ (arcVec p w t) =
      (Real.cos t + arcLam p w * Real.sin t) ^ 2 * Causal.Flat.minkQ (p : 𝕄) +
        Real.sin t ^ 2 * arcPerpQ p w := by
  have h1 := Causal.Flat.minkQ_eq_minkB (p : 𝕄)
  have h2 := Causal.Flat.minkQ_eq_minkB w
  rw [arcPerpQ, minkQ_perpLin, arcLam, Causal.Flat.minkQ_eq_minkB, arcVec]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right]
  rw [Causal.Flat.minkB_comm w (p : 𝕄), ← h1, ← h2]
  field_simp
  ring

theorem minkB_arcVec (hP : Causal.Flat.minkQ (p : 𝕄) ≠ 0) (w : 𝕄) (t : ℝ) :
    Causal.Flat.minkB (arcVec p w t) (p : 𝕄) =
      (Real.cos t + arcLam p w * Real.sin t) * Causal.Flat.minkQ (p : 𝕄) := by
  rw [arcLam, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_comm w (p : 𝕄), ← Causal.Flat.minkQ_eq_minkB]
  field_simp


theorem isFutureTimelike_smul_pos {v : 𝕄} (hv : Causal.Flat.IsFutureTimelike v) {c : ℝ}
    (hc : 0 < c) : Causal.Flat.IsFutureTimelike (c • v) :=
  ⟨by simp only [Prod.smul_fst, smul_eq_mul]; exact mul_pos hc hv.1,
    by rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos hc 2) hv.2⟩

/-- **The arc point read from `p`**: for `y = [cos t p + sin t w]` with `κ w′` future time-like
(`w′` the `p`-orthogonal part of `w`, `κ² = 1`), `0 < t < π`, `a = cos t + λ sin t > 0` and
`Q(cos t p + sin t w) > 0`: `y ∈ dS²`, `κ (ŷ − p̂)` is future time-like, `β_p(y) > 1`, and
`β_p(y)² Q(cos t p + sin t w) = a² Q(p)`. -/
theorem arcPt_gauge {κ : ℝ} (hp : p ∈ HS.piece 2 .deSitter) (hκ : κ ^ 2 = 1) {w : 𝕄}
    (hperp : Causal.Flat.IsFutureTimelike (κ • perpLin p w)) {t : ℝ} (ht0 : 0 < t)
    (htπ : t < Real.pi) (ha : 0 < Real.cos t + arcLam p w * Real.sin t)
    (hV : 0 < Causal.Flat.minkQ (arcVec p w t)) :
    arcPt p w t ∈ HS.piece 2 .deSitter ∧
      Causal.Flat.IsFutureTimelike (κ • (dsHat (arcPt p w t) - dsHat p)) ∧
      1 < dsGauge p (arcPt p w t) ∧
      dsGauge p (arcPt p w t) ^ 2 * Causal.Flat.minkQ (arcVec p w t) =
        (Real.cos t + arcLam p w * Real.sin t) ^ 2 * Causal.Flat.minkQ (p : 𝕄) := by
  have hP : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  set V := arcVec p w t with hVdef
  set a := Real.cos t + arcLam p w * Real.sin t with ha_def
  set P := Causal.Flat.minkQ (p : 𝕄) with hPdef
  have hV0 : V ≠ 0 := fun h => by rw [h, Causal.Flat.minkQ_zero] at hV; exact lt_irrefl _ hV
  have hn : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV0)
  have hc : ((arcPt p w t : HS 2) : 𝕄) = ‖V‖⁻¹ • V := coe_rayNormalize p hV0
  have hmem : arcPt p w t ∈ HS.piece 2 .deSitter := by
    show 0 < Causal.Flat.minkQ ((arcPt p w t : HS 2) : 𝕄)
    rw [hc, Causal.Flat.minkQ_smul]
    exact mul_pos (pow_pos hn 2) hV
  have hhat : dsHat (arcPt p w t) = (Real.sqrt (Causal.Flat.minkQ V))⁻¹ • V :=
    dsHat_of_coe_eq hn hc
  have hphat : dsHat p = (Real.sqrt P)⁻¹ • (p : 𝕄) := rfl
  have hsV := Real.sqrt_pos.2 hV
  have hsP := Real.sqrt_pos.2 hP
  have hβ : dsGauge p (arcPt p w t) = a * P / (Real.sqrt (Causal.Flat.minkQ V) * Real.sqrt P) := by
    unfold dsGauge
    rw [hhat, hphat, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hVdef,
      minkB_arcVec hP.ne']
    field_simp
    rfl
  have hqneg : Causal.Flat.minkQ (perpLin p w) < 0 := by
    have := hperp.2
    rwa [Causal.Flat.minkQ_smul, hκ, one_mul] at this
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hpq : arcPerpQ p w < 0 := div_neg_of_neg_of_pos hqneg (pow_pos hP 2)
  have hlt : Causal.Flat.minkQ V < a ^ 2 * P := by
    rw [hVdef, minkQ_arcVec hP.ne']
    nlinarith [pow_pos hs 2]
  have hsq : Real.sqrt (Causal.Flat.minkQ V) * Real.sqrt P < a * P := by
    rw [← Real.sqrt_mul hV.le, Real.sqrt_lt' (mul_pos ha hP)]
    nlinarith
  have hpos : 0 < Real.sqrt (Causal.Flat.minkQ V) * Real.sqrt P := mul_pos hsV hsP
  have h1 : 1 < dsGauge p (arcPt p w t) := by
    rw [hβ, one_lt_div hpos]
    exact hsq
  have h2 : dsGauge p (arcPt p w t) ^ 2 * Causal.Flat.minkQ V = a ^ 2 * P := by
    rw [hβ, div_pow, mul_pow, mul_pow, Real.sq_sqrt hV.le, Real.sq_sqrt hP.le]
    field_simp
  refine ⟨hmem, ?_, h1, h2⟩
  have hQy := minkQ_dsHat hmem
  have hQp := minkQ_dsHat hp
  have hQd : Causal.Flat.minkQ (κ • (dsHat (arcPt p w t) - dsHat p)) < 0 := by
    rw [Causal.Flat.minkQ_smul, hκ, one_mul, sub_eq_add_neg, Causal.Flat.minkQ_add,
      Causal.Flat.minkQ_neg, Causal.Flat.minkB_neg_right, hQy, hQp]
    have : Causal.Flat.minkB (dsHat (arcPt p w t)) (dsHat p) = dsGauge p (arcPt p w t) := rfl
    rw [this]
    linarith
  have hperp0 : κ • perpLin p w ≠ 0 := fun h => by
    rw [h] at hperp; exact lt_irrefl _ hperp.1
  refine isFutureTimelike_of_minkB_neg hQd ⟨hperp.1.le, hperp.2.le⟩ hperp0 ?_
  have hBp : Causal.Flat.minkB (perpLin p w) (dsHat p) = 0 := by
    rw [hphat, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, minkB_perpLin, mul_zero]
  have hBV : Causal.Flat.minkB (perpLin p w) V * P = Real.sin t * Causal.Flat.minkQ (perpLin p w) := by
    rw [hVdef, arcVec, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm _ (p : 𝕄), minkB_perpLin, hPdef,
      ← minkB_perpLin_self]
    ring
  have hBV' : Causal.Flat.minkB (perpLin p w) V < 0 := by
    have : Causal.Flat.minkB (perpLin p w) V * P < 0 := by
      rw [hBV]; exact mul_neg_of_pos_of_neg hs hqneg
    exact (neg_of_mul_neg_left this hP.le)
  rw [Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right,
    hBp, hhat, Causal.Flat.minkB_smul_right, sub_zero, ← mul_assoc, ← sq, hκ, one_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.2 hsV) hBV'

end HS2

/-! ## The real estimates -/

/-- The height bound of the band: `min (1/2) (min (1/(4(Λ+1))) (P/(8(M+1))))`. -/
def gaugeT0 (P Λ M : ℝ) : ℝ := min (1 / 2) (min (1 / (4 * (Λ + 1))) (P / (8 * (M + 1))))

theorem gaugeT0_pos {P Λ M : ℝ} (hP : 0 < P) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) : 0 < gaugeT0 P Λ M :=
  lt_min (by norm_num) (lt_min (by positivity) (by positivity))

theorem gaugeT0_le_half (P Λ M : ℝ) : gaugeT0 P Λ M ≤ 1 / 2 := min_le_left _ _

theorem gauge_bounds_real {P Λ M l q t : ℝ} (hP : 0 < P) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M)
    (hl : |l| ≤ Λ) (hq : -M ≤ q) (ht : 0 < t) (ht' : t ≤ gaugeT0 P Λ M) :
    1 / 2 ≤ Real.cos t + l * Real.sin t ∧
      P / 8 ≤ (Real.cos t + l * Real.sin t) ^ 2 * P + Real.sin t ^ 2 * q := by
  have t1 : t ≤ 1 / 2 := ht'.trans (min_le_left _ _)
  have t2 : t ≤ 1 / (4 * (Λ + 1)) := ht'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have t3 : t ≤ P / (8 * (M + 1)) := ht'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_gt_three])
  have hs1 : Real.sin t ≤ t := (Real.sin_lt ht).le
  have hc : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hΛt : Λ * t ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at t2; nlinarith
  have hMt : M * t ≤ P / 8 := by
    rw [le_div_iff₀ (by positivity)] at t3; nlinarith
  have hl1 : -Λ ≤ l := by have := neg_abs_le l; linarith
  have hl' : -Λ * Real.sin t ≤ l * Real.sin t := mul_le_mul_of_nonneg_right hl1 hs0.le
  have ha : 1 / 2 ≤ Real.cos t + l * Real.sin t := by nlinarith
  refine ⟨ha, ?_⟩
  have hsq : Real.sin t ^ 2 ≤ t * t := by nlinarith
  have h1 : -(M * (t * t)) ≤ Real.sin t ^ 2 * q := by nlinarith
  have h2 : M * (t * t) ≤ P / 16 := by nlinarith
  have ha2 : 1 / 4 ≤ (Real.cos t + l * Real.sin t) ^ 2 := by nlinarith
  have ha3 := mul_le_mul_of_nonneg_right ha2 hP.le
  nlinarith

/-- A continuous `1`-periodic positive function has a positive lower bound. -/
theorem exists_pos_le_of_periodic {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ s, f (s + 1) = f s)
    (hpos : ∀ s, 0 < f s) : ∃ m, 0 < m ∧ ∀ s, m ≤ f s := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hc.continuousOn
  refine ⟨f x, hpos x, fun s => ?_⟩
  obtain ⟨y, hy, hys⟩ := (show Function.Periodic f 1 from hf).exists_mem_Ico₀ one_pos s
  rw [hys]
  exact hx (Ico_subset_Icc_self hy)

/-- The `κ`-reading of a direction gives the `κ`-reading of its lifts. -/
theorem isFutureTimelike_perpLin_of_dirOf {p : HS 2} {w : 𝕄} (hw : tpMk p w ≠ 0) {κ : ℝ}
    (hdir : Causal.Flat.IsFutureTimelike (κ • dsProj p (dirOf p w))) :
    Causal.Flat.IsFutureTimelike (κ • perpLin p w) := by
  have hn := norm_pos_iff.2 hw
  rw [dsProj_dirOf p hw, smul_comm] at hdir
  have := isFutureTimelike_smul_pos hdir hn
  rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at this

/-- **(1) Near `p`, along a time-like direction, the gauge is `> 1`** (N53 § 3): for `p ∈ dS²` and
a lift `w` of a direction `κ`-time-like at `p` (`κ = −1`: past, `κ = 1`: future), there is
`t₁ > 0` with `y = [cos t p + sin t w] ∈ dS²`, `κ (ŷ − p̂)` future time-like and `β_p(y) > 1` for
`0 < t < t₁`. -/
theorem exists_arcPt_gauge {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {κ : ℝ} (hκ : κ ^ 2 = 1)
    {w : 𝕄} (hw : tpMk p w ≠ 0)
    (hdir : Causal.Flat.IsFutureTimelike (κ • dsProj p (dirOf p w))) :
    ∃ t₁ > 0, ∀ t, 0 < t → t < t₁ → arcPt p w t ∈ HS.piece 2 .deSitter ∧
      Causal.Flat.IsFutureTimelike (κ • (dsHat (arcPt p w t) - dsHat p)) ∧
      1 < dsGauge p (arcPt p w t) := by
  have hP : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  refine ⟨gaugeT0 (Causal.Flat.minkQ (p : 𝕄)) |arcLam p w| |arcPerpQ p w|,
    gaugeT0_pos hP (abs_nonneg _) (abs_nonneg _), fun t ht0 ht1 => ?_⟩
  obtain ⟨ha, hQ⟩ := gauge_bounds_real hP (abs_nonneg _) (abs_nonneg _) le_rfl
    (neg_abs_le _) ht0 ht1.le
  have htπ : t < Real.pi := by
    linarith [gaugeT0_le_half (Causal.Flat.minkQ (p : 𝕄)) |arcLam p w| |arcPerpQ p w|,
      Real.pi_gt_three]
  obtain ⟨h1, h2, h3, -⟩ := arcPt_gauge hp hκ (isFutureTimelike_perpLin_of_dirOf hw hdir) ht0 htπ
    (by linarith) (by rw [minkQ_arcVec hP.ne']; linarith)
  exact ⟨h1, h2, h3⟩

/-- `Γ_p` fixes `p̂`. -/
theorem gammaP_apply_dsHat {p : HS 2} (g : GammaP p) :
    ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (dsHat p) = dsHat p := by
  rw [dsHat, map_smul]
  congr 1
  exact g.2

/-- The `κ`-reading of `g • y` from `p` is `g` of that of `y`, for `g ∈ Γ_p`. -/
theorem isFutureTimelike_smul_dsHat_sub {p y : HS 2} (hy : y ∈ HS.piece 2 .deSitter)
    (g : GammaP p) {κ : ℝ} (h : Causal.Flat.IsFutureTimelike (κ • (dsHat y - dsHat p))) :
    Causal.Flat.IsFutureTimelike
      (κ • (dsHat ((g : Causal.Flat.lorentz 2) • y) - dsHat p)) := by
  rw [dsHat_smul _ hy]
  conv => enter [1, 2, 2]; rw [← gammaP_apply_dsHat g]
  rw [← map_sub, ← map_smul]
  exact Causal.Flat.lorentz.isFutureTimelike_apply (g : Causal.Flat.lorentz 2).2 h

theorem gauge_lower_real {β Q a P s q m K : ℝ} (hβ1 : 1 < β) (hβQ : β ^ 2 * Q = a ^ 2 * P)
    (hQeq : Q = a ^ 2 * P + s ^ 2 * q) (hm : m ≤ -q) (hQK : Q ≤ K ^ 2 * P) :
    m * s ^ 2 ≤ (β ^ 2 - 1) * (K ^ 2 * P) := by
  have h1 : (β ^ 2 - 1) * Q = -(s ^ 2 * q) := by linear_combination hβQ - hQeq
  have hb : 0 ≤ β ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hQK hb, mul_le_mul_of_nonneg_left hm (sq_nonneg s)]

theorem gauge_upper_real {β Q a P s q M : ℝ} (hβ1 : 1 < β) (hβQ : β ^ 2 * Q = a ^ 2 * P)
    (hQeq : Q = a ^ 2 * P + s ^ 2 * q) (hM : -q ≤ M) (hQ8 : P / 8 ≤ Q) :
    (β ^ 2 - 1) * P ≤ 8 * (M * s ^ 2) := by
  have h1 : (β ^ 2 - 1) * Q = -(s ^ 2 * q) := by linear_combination hβQ - hQeq
  have hb : 0 ≤ β ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hQ8 hb, mul_le_mul_of_nonneg_left hM (sq_nonneg s)]

/-! ## 2. The gauge on `𝔢(L)` -/

section Suspension

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

open Classical in
/-- **The gauge of `𝔢(L)` at `p̄`**: `β_p` read in a chart of `Δ.suspStructure` at a regular point
(chart-independent: `btzGauge_eq_of_mem`), `1` at the two apices. -/
def btzGauge (Δ : C.DevData) (x : BiSusp L) : ℝ :=
  if h : x ∈ Δ.suspStructure.regOpens then
    dsGauge C.pt (Δ.suspStructure.chartFor ⟨x, h⟩ x) else 1

/-- **Chart independence**: in every chart `e` of `𝔢(L)` at `x`, the gauge is `β_p (e x)`. -/
theorem btzGauge_eq_of_mem (Δ : C.DevData) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {x : BiSusp L} (hx : x ∈ e.source) :
    Δ.btzGauge x = dsGauge C.pt (e x) := by
  have hreg : x ∈ Δ.suspStructure.regOpens := by
    show x ∈ Δ.suspStructure.singᶜ
    rw [← Δ.suspStructure.support_eq]
    exact mem_support.2 ⟨e, he, hx⟩
  rw [btzGauge, dif_pos hreg]
  obtain ⟨g, hg⟩ := Δ.suspAtlas_eventually_eq_smul (Δ.suspStructure.chartFor_mem ⟨x, hreg⟩) he
    ⟨Δ.suspStructure.mem_chartFor_source ⟨x, hreg⟩, hx⟩
  rw [hg.self_of_nhds, dsGauge_smul]

/-- A chart of `𝔢(L)` reads `[E s, t]` as `g · [cos t p + sin t w(s)]`, `g ∈ Γ_p`. -/
theorem exists_eq_smul_arcPt (Δ : C.DevData) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {s : ℝ} {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ))
    (htπ : (t : ℝ) < Real.pi) (hx : BiSusp.mk (Δ.E s) t ∈ e.source) :
    ∃ g : GammaP C.pt, e (BiSusp.mk (Δ.E s) t) =
      (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift s) t := by
  obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ) (X := Unit) he (ŝ := fun _ => s)
    continuous_const (τ := fun _ => t) (x₀ := ()) ht0 htπ hx
  exact ⟨g, hg.self_of_nhds⟩

theorem mk_notMem_sing (Δ : C.DevData) (s : ℝ) {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ))
    (htπ : (t : ℝ) < Real.pi) : BiSusp.mk (Δ.E s) t ∉ Δ.suspStructure.sing := by
  show _ ∉ BiSusp.poles L
  rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk]
  exact ⟨ht0, htπ⟩

/-- **The gauge on the regular points**: `β([E s, t]) = β_p [cos t p + sin t w(s)]`. -/
theorem btzGauge_mk (Δ : C.DevData) (s : ℝ) {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ))
    (htπ : (t : ℝ) < Real.pi) :
    Δ.btzGauge (BiSusp.mk (Δ.E s) t) = dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) := by
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s ht0 htπ)
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
  rw [Δ.btzGauge_eq_of_mem he hx, hg, dsGauge_smul]

/-- Every point of height in `]0, π[` is `[E s, t]`. -/
theorem exists_eq_mk (Δ : C.DevData) (x : BiSusp L) :
    ∃ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), (t : ℝ) = BiSusp.ht x ∧ x = BiSusp.mk (Δ.E s) t := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  exact ⟨s, t, rfl, rfl⟩

theorem arcLam_vlift_add_one (Δ : C.DevData) (s : ℝ) :
    arcLam C.pt (Δ.vlift (s + 1)) = arcLam C.pt (Δ.vlift s) := by
  rw [arcLam, arcLam, Δ.vlift_add_one, minkB_gammaP]

theorem arcPerpQ_vlift_add_one (Δ : C.DevData) (s : ℝ) :
    arcPerpQ C.pt (Δ.vlift (s + 1)) = arcPerpQ C.pt (Δ.vlift s) := by
  rw [arcPerpQ, arcPerpQ, Δ.vlift_add_one, perpLin_gammaP,
    Causal.Flat.lorentz.minkQ_apply (Δ.hol : Causal.Flat.lorentz 2).2]

theorem continuous_arcLam_vlift (Δ : C.DevData) :
    Continuous fun s => arcLam C.pt (Δ.vlift s) := by
  have h : Continuous fun w : 𝕄 => Causal.Flat.minkB (C.pt : 𝕄) w := by
    unfold Causal.Flat.minkB; fun_prop
  exact (h.comp Δ.continuous_vlift).div_const _

theorem continuous_arcPerpQ_vlift (Δ : C.DevData) :
    Continuous fun s => arcPerpQ C.pt (Δ.vlift s) :=
  ((Causal.Flat.continuous_minkQ.comp
    (LinearMap.continuous_of_finiteDimensional (perpLin C.pt))).comp Δ.continuous_vlift).div_const _

/-- The `κ`-reading of the developed directions gives the `κ`-reading of the lifts. -/
theorem isFutureTimelike_perpLin_vlift (Δ : C.DevData) {κ s : ℝ}
    (hdir : Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s))) :
    Causal.Flat.IsFutureTimelike (κ • perpLin C.pt (Δ.vlift s)) := by
  rw [← Δ.dirOf_vlift s] at hdir
  exact isFutureTimelike_perpLin_of_dirOf (Δ.tpMk_vlift_ne s) hdir

/-- **A gauge band of height `t₀`** for the `κ`-reading (`κ = −1`: past, the `.btzFuture` case;
`κ = 1`: future, the `.btzPast` case): every point `x` with `0 < ht x < t₀` is a regular de Sitter
point read in every chart in the `κ` time-like cone of `p`, where the gauge is `> 1`; the gauge and
the height define the same punctured neighbourhoods of `p̄` (`ht_lt`, `lt_one_add`). -/
structure IsGaugeBand (Δ : C.DevData) (κ t₀ : ℝ) : Prop where
  pos : 0 < t₀
  lt_pi_div_two : t₀ < Real.pi / 2
  regDeSitter : ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → x ∈ Δ.suspStructure.regDeSitter
  read : ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → ∀ e ∈ Δ.suspStructure.atlas, x ∈ e.source →
    Causal.Flat.IsFutureTimelike (κ • (dsHat (e x) - dsHat C.pt))
  one_lt : ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → 1 < Δ.btzGauge x
  ht_lt : ∀ δ > 0, ∃ η > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ →
    Δ.btzGauge x < 1 + η → BiSusp.ht x < δ
  lt_one_add : ∀ η > 0, ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ → Δ.btzGauge x < 1 + η


theorem band_point (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    {Λ M : ℝ} (hΛ0 : 0 ≤ Λ) (hM0 : 0 ≤ M) (hΛ : ∀ s, |arcLam C.pt (Δ.vlift s)| ≤ Λ)
    (hM : ∀ s, -M ≤ arcPerpQ C.pt (Δ.vlift s)) (s : ℝ) {t : ℝ} (ht0 : 0 < t)
    (ht : t ≤ gaugeT0 (Causal.Flat.minkQ (C.pt : 𝕄)) Λ M) :
    arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter ∧
      Causal.Flat.IsFutureTimelike (κ • (dsHat (arcPt C.pt (Δ.vlift s) t) - dsHat C.pt)) ∧
      1 < dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) ∧
      dsGauge C.pt (arcPt C.pt (Δ.vlift s) t) ^ 2 * Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) =
        (Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t) ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) ∧
      Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) =
        (Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t) ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) +
          Real.sin t ^ 2 * arcPerpQ C.pt (Δ.vlift s) ∧
      1 / 2 ≤ Real.cos t + arcLam C.pt (Δ.vlift s) * Real.sin t ∧
      Causal.Flat.minkQ (C.pt : 𝕄) / 8 ≤ Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) := by
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  obtain ⟨ha, hQ⟩ := gauge_bounds_real hP hΛ0 hM0 (hΛ s) (hM s) ht0 ht
  have hQeq := minkQ_arcVec hP.ne' (Δ.vlift s) t
  have hQ' : Causal.Flat.minkQ (C.pt : 𝕄) / 8 ≤ Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) t) := by
    rw [hQeq]; exact hQ
  have htπ : t < Real.pi := by
    linarith [gaugeT0_le_half (Causal.Flat.minkQ (C.pt : 𝕄)) Λ M, Real.pi_gt_three]
  obtain ⟨h1, h2, h3, h4⟩ := arcPt_gauge hp hκ (Δ.isFutureTimelike_perpLin_vlift (hdir s)) ht0 htπ
    (by linarith) (by linarith)
  exact ⟨h1, h2, h3, h4, hQeq, ha, hQ'⟩

/-- Every point of the band is `[E s, t]`, `0 < t < t₀`. -/
theorem band_rep (Δ : C.DevData) {t₀ : ℝ} (ht₀ : t₀ ≤ 1 / 2) (x : BiSusp L)
    (h0 : 0 < BiSusp.ht x) (h1 : BiSusp.ht x < t₀) : ∃ (s : ℝ) (t : Icc (0 : ℝ) Real.pi),
      0 < (t : ℝ) ∧ (t : ℝ) < t₀ ∧ (t : ℝ) < Real.pi ∧ (t : ℝ) = BiSusp.ht x ∧
        x = BiSusp.mk (Δ.E s) t := by
  obtain ⟨s, t, hts, rfl⟩ := Δ.exists_eq_mk x
  exact ⟨s, t, hts ▸ h0, hts ▸ h1, by rw [hts]; linarith [Real.pi_gt_three], hts, rfl⟩

/-- **The uniform comparison, gauge to height.** -/
theorem band_ht_lt (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    {Λ M m : ℝ} (hΛ0 : 0 ≤ Λ) (hM0 : 0 ≤ M) (hΛ : ∀ s, |arcLam C.pt (Δ.vlift s)| ≤ Λ)
    (hM : ∀ s, -M ≤ arcPerpQ C.pt (Δ.vlift s)) (hm0 : 0 < m)
    (hm : ∀ s, m ≤ -arcPerpQ C.pt (Δ.vlift s)) :
    ∀ δ > 0, ∃ η > 0, ∀ x, 0 < BiSusp.ht x →
      BiSusp.ht x < gaugeT0 (Causal.Flat.minkQ (C.pt : 𝕄)) Λ M →
      Δ.btzGauge x < 1 + η → BiSusp.ht x < δ := by
  intro δ hδ
  set P := Causal.Flat.minkQ (C.pt : 𝕄) with hPdef
  have hP : 0 < P := hp
  set K := Λ + 1 with hKdef
  have hK : 0 < K := by linarith
  set D := (2 / Real.pi) ^ 2 with hDdef
  have hD : 0 < D := by positivity
  set c := m * D / (K ^ 2 * P) with hcdef
  have hc : 0 < c := by positivity
  have hcK : c * (K ^ 2 * P) = m * D := by rw [hcdef]; field_simp
  refine ⟨min 1 (c * δ ^ 2 / 3), lt_min one_pos (by positivity), fun x h0 h1 hlt => ?_⟩
  by_contra hge
  replace hge := not_lt.1 hge
  obtain ⟨s, t, ht0, htt, htπ, hts, rfl⟩ := Δ.band_rep (gaugeT0_le_half P Λ M) x h0 h1
  rw [← hts] at hge
  rw [Δ.btzGauge_mk s ht0 htπ] at hlt
  obtain ⟨-, -, hβ1, hβQ, hQeq, ha, -⟩ := Δ.band_point hp hκ hdir hΛ0 hM0 hΛ hM s ht0 htt.le
  set β := dsGauge C.pt (arcPt C.pt (Δ.vlift s) (t : ℝ))
  set a := Real.cos (t : ℝ) + arcLam C.pt (Δ.vlift s) * Real.sin (t : ℝ)
  set q := arcPerpQ C.pt (Δ.vlift s) with hqdef
  set Q := Causal.Flat.minkQ (arcVec C.pt (Δ.vlift s) (t : ℝ))
  have hqneg : q < 0 := by linarith [hm s]
  have hsin0 : 0 ≤ Real.sin (t : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htπ.le
  have hsin1 : Real.sin (t : ℝ) ≤ 1 := Real.sin_le_one _
  have htπ2 : (t : ℝ) ≤ Real.pi / 2 := by
    linarith [gaugeT0_le_half P Λ M, Real.pi_gt_three]
  have hJ : 2 / Real.pi * (t : ℝ) ≤ Real.sin (t : ℝ) := Real.mul_le_sin ht0.le htπ2
  have haK : a ≤ K := by
    have h1 : Real.cos (t : ℝ) ≤ 1 := Real.cos_le_one _
    have h2 : arcLam C.pt (Δ.vlift s) * Real.sin (t : ℝ) ≤ Λ := by
      have h3 := le_abs_self (arcLam C.pt (Δ.vlift s))
      have h4 := hΛ s
      have h5 : arcLam C.pt (Δ.vlift s) * Real.sin (t : ℝ) ≤ Λ * Real.sin (t : ℝ) :=
        mul_le_mul_of_nonneg_right (h3.trans h4) hsin0
      have h6 : Λ * Real.sin (t : ℝ) ≤ Λ * 1 := mul_le_mul_of_nonneg_left hsin1 hΛ0
      linarith
    linarith
  have hQK : Q ≤ K ^ 2 * P := by
    have h1 : Real.sin (t : ℝ) ^ 2 * q ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hqneg.le
    have h2 : a ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (by linarith) haK 2
    have h3 : a ^ 2 * P ≤ K ^ 2 * P := mul_le_mul_of_nonneg_right h2 hP.le
    rw [hQeq]
    linarith
  have hlow := gauge_lower_real hβ1 hβQ hQeq (hm s) hQK
  have hs2 : D * δ ^ 2 ≤ Real.sin (t : ℝ) ^ 2 := by
    have h2 : 2 / Real.pi * δ ≤ Real.sin (t : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hge (by positivity)) hJ
    have h3 : 0 ≤ 2 / Real.pi * δ := by positivity
    rw [hDdef, ← mul_pow]
    exact pow_le_pow_left₀ h3 h2 2
  set η' := min 1 (c * δ ^ 2 / 3) with hη'def
  have hη1 : η' ≤ 1 := min_le_left _ _
  have hη2 : η' ≤ c * δ ^ 2 / 3 := min_le_right _ _
  have hηp : 0 < η' := lt_min one_pos (by positivity)
  have hβsq : β ^ 2 < (1 + η') ^ 2 := by
    have hβ0 : 0 < β := by linarith
    exact pow_lt_pow_left₀ hlt hβ0.le two_ne_zero
  have hKP : 0 < K ^ 2 * P := by positivity
  have hη3 : η' * η' ≤ η' * 1 := mul_le_mul_of_nonneg_left hη1 hηp.le
  have e1 : (1 + η') ^ 2 = 1 + 2 * η' + η' * η' := by ring
  have hβsq' : β ^ 2 - 1 < c * δ ^ 2 := by linarith
  have h4 : m * (D * δ ^ 2) ≤ m * Real.sin (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hs2 hm0.le
  have h5 : (β ^ 2 - 1) * (K ^ 2 * P) < c * δ ^ 2 * (K ^ 2 * P) :=
    mul_lt_mul_of_pos_right hβsq' hKP
  have e2 : c * δ ^ 2 * (K ^ 2 * P) = m * (D * δ ^ 2) := by
    rw [mul_right_comm, hcK]; ring
  linarith

/-- **The uniform comparison, height to gauge**: the gauge tends to `1` at `p̄`. -/
theorem band_lt_one_add (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s)))
    {Λ M : ℝ} (hΛ0 : 0 ≤ Λ) (hM0 : 0 ≤ M) (hΛ : ∀ s, |arcLam C.pt (Δ.vlift s)| ≤ Λ)
    (hM : ∀ s, -M ≤ arcPerpQ C.pt (Δ.vlift s)) :
    ∀ η > 0, ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ → Δ.btzGauge x < 1 + η := by
  intro η hη
  set P := Causal.Flat.minkQ (C.pt : 𝕄) with hPdef
  have hP : 0 < P := hp
  set t₀ := gaugeT0 P Λ M with ht₀def
  have ht₀ : 0 < t₀ := gaugeT0_pos hP hΛ0 hM0
  have hMP : 0 < η * P / (8 * (M + 1)) := by positivity
  refine ⟨min t₀ (min 1 (η * P / (8 * (M + 1)))), lt_min ht₀ (lt_min one_pos hMP),
    fun x h0 h1 => ?_⟩
  have h1' : BiSusp.ht x < t₀ := h1.trans_le (min_le_left _ _)
  obtain ⟨s, t, ht0, htt, htπ, hts, rfl⟩ := Δ.band_rep (gaugeT0_le_half P Λ M) x h0 h1'
  rw [← hts] at h1
  rw [Δ.btzGauge_mk s ht0 htπ]
  obtain ⟨-, -, hβ1, hβQ, hQeq, -, hQ8⟩ := Δ.band_point hp hκ hdir hΛ0 hM0 hΛ hM s ht0 htt.le
  set β := dsGauge C.pt (arcPt C.pt (Δ.vlift s) (t : ℝ))
  have hup := gauge_upper_real hβ1 hβQ hQeq (show -arcPerpQ C.pt (Δ.vlift s) ≤ M by
    linarith [hM s]) hQ8
  have ht1 : (t : ℝ) < 1 := h1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht2 : (t : ℝ) < η * P / (8 * (M + 1)) :=
    h1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsin : Real.sin (t : ℝ) ≤ (t : ℝ) := (Real.sin_lt ht0).le
  have hsin0 : 0 ≤ Real.sin (t : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le htπ.le
  have hs2 : Real.sin (t : ℝ) ^ 2 ≤ (t : ℝ) := by
    have : Real.sin (t : ℝ) * Real.sin (t : ℝ) ≤ (t : ℝ) * 1 :=
      mul_le_mul hsin (hsin.trans ht1.le) hsin0 ht0.le
    nlinarith
  have ht2' : (t : ℝ) * (8 * (M + 1)) < η * P := by
    rwa [lt_div_iff₀ (by positivity)] at ht2
  have h6 : 8 * (M * Real.sin (t : ℝ) ^ 2) ≤ 8 * (M * (t : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hs2 hM0
    linarith
  have h7 : 8 * (M * (t : ℝ)) ≤ (t : ℝ) * (8 * (M + 1)) := by nlinarith
  have hb : (β ^ 2 - 1) * P < η * P := by linarith
  have hb' : β ^ 2 - 1 < η := lt_of_mul_lt_mul_right hb hP.le
  by_contra hc
  replace hc := not_lt.1 hc
  have h8 : (1 + η) ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ (by linarith) hc 2
  have e : (1 + η) ^ 2 = 1 + 2 * η + η * η := by ring
  have := mul_self_nonneg η
  linarith

/-- **The gauge band exists** (N53 § 3): for `p = C.pt ∈ dS²` and developing directions all in
the `κ` time-like cone (`κ² = 1`), there is a height `t₀ ∈ ]0, π/2[` with the properties of
`IsGaugeBand`. -/
theorem exists_isGaugeBand (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter) {κ : ℝ}
    (hκ : κ ^ 2 = 1) (hdir : ∀ s, Causal.Flat.IsFutureTimelike (κ • dsProj C.pt (Δ.d s))) :
    ∃ t₀, Δ.IsGaugeBand κ t₀ := by
  have hP : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hqneg : ∀ s, arcPerpQ C.pt (Δ.vlift s) < 0 := fun s => by
    have h := (Δ.isFutureTimelike_perpLin_vlift (hdir s)).2
    rw [Causal.Flat.minkQ_smul, hκ, one_mul] at h
    exact div_neg_of_neg_of_pos h (pow_pos hP 2)
  obtain ⟨Λ₁, hΛ₁⟩ := exists_bound_of_periodic Δ.continuous_arcLam_vlift Δ.arcLam_vlift_add_one
  obtain ⟨M₁, hM₁⟩ := exists_bound_of_periodic Δ.continuous_arcPerpQ_vlift
    Δ.arcPerpQ_vlift_add_one
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_of_periodic Δ.continuous_arcPerpQ_vlift.neg
    (fun s => by simp only [Δ.arcPerpQ_vlift_add_one]) (fun s => neg_pos.2 (hqneg s))
  have hΛ0 : 0 ≤ max Λ₁ 0 := le_max_right _ _
  have hM0 : 0 ≤ max M₁ 0 := le_max_right _ _
  have hΛ : ∀ s, |arcLam C.pt (Δ.vlift s)| ≤ max Λ₁ 0 := fun s => (hΛ₁ s).trans (le_max_left _ _)
  have hM : ∀ s, -max M₁ 0 ≤ arcPerpQ C.pt (Δ.vlift s) := fun s => by
    have := neg_abs_le (arcPerpQ C.pt (Δ.vlift s))
    have := (hM₁ s).trans (le_max_left M₁ 0)
    linarith
  have ht₀ := gaugeT0_pos hP hΛ0 hM0
  have ht₀h := gaugeT0_le_half (Causal.Flat.minkQ (C.pt : 𝕄)) (max Λ₁ 0) (max M₁ 0)
  have key := Δ.band_point hp hκ hdir hΛ0 hM0 hΛ hM
  refine ⟨_, ⟨ht₀, by linarith [Real.pi_gt_three], ?_, ?_, ?_,
    Δ.band_ht_lt hp hκ hdir hΛ0 hM0 hΛ hM hm0 hm, Δ.band_lt_one_add hp hκ hdir hΛ0 hM0 hΛ hM⟩⟩
  · intro x h0 h1
    obtain ⟨s, t, ht0, htt, htπ, -, rfl⟩ := Δ.band_rep ht₀h x h0 h1
    obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s ht0 htπ)
    obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
    refine ⟨e, he, hx, ?_⟩
    rw [hg, HS.smul_mem_piece_iff]
    exact (key s ht0 htt.le).1
  · intro x h0 h1 e he hx
    obtain ⟨s, t, ht0, htt, htπ, -, rfl⟩ := Δ.band_rep ht₀h x h0 h1
    obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
    have k := key s ht0 htt.le
    rw [hg]
    exact isFutureTimelike_smul_dsHat_sub k.1 g k.2.1
  · intro x h0 h1
    obtain ⟨s, t, ht0, htt, htπ, -, rfl⟩ := Δ.band_rep ht₀h x h0 h1
    rw [Δ.btzGauge_mk s ht0 htπ]
    exact (key s ht0 htt.le).2.2.1

/-! ## 3. Monotonicity along the future arcs of the band -/

/-- **(3) The gauge is strictly monotone along a future arc starting in the band**, at every pair
of its points: for the data `(e, c, a, b)` of a future arc of the `ε`-foliation (`GX.SingularHSStructure.IsoFutArc`)
whose initial point `c a` lies in the band, `κ β` increases strictly from `c t` to `c t'`
(`t ≤ t'`, `c t ≠ c t'`). The arc may leave the band: the slope's sign is read at `c a`. -/
theorem IsGaugeBand.lt_on_arc {Δ : C.DevData} {κ t₀ ε : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {c : ℝ → BiSusp L} {a b : ℝ} (ha0 : 0 < BiSusp.ht (c a))
    (ha1 : BiSusp.ht (c a) < t₀)
    (hl : ∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e (c a)))
    (hle : ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, t ≤ t' → DSLe (e (c t)) (e (c t')))
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (htt : t ≤ t') (hne : c t' ≠ c t) :
    0 < κ * (Δ.btzGauge (c t') - Δ.btzGauge (c t)) := by
  have haI : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsrc_a := (hl a haI).1
  have hd : e (c a) ∈ HS.piece 2 .deSitter :=
    ((Δ.suspStructure.mem_regDeSitter_iff).1 (hb.regDeSitter _ ha0 ha1)).2 e he hsrc_a
  obtain ⟨hsrc, hleaf⟩ := hl t ht
  obtain ⟨hsrc', hleaf'⟩ := hl t' ht'
  rw [isoLeaf_eq_range_isoCurve] at hleaf hleaf'
  obtain ⟨u, hu⟩ := hleaf
  obtain ⟨u', hu'⟩ := hleaf'
  have hdle := hle t ht t' ht' htt
  rw [← hu, ← hu'] at hdle
  have h0 : u ≤ u' := (dsLe_isoCurve_iff hε hd).1 hdle
  have hne0 : u ≠ u' := by
    rintro rfl
    apply hne
    apply e.injOn hsrc' hsrc
    rw [← hu, ← hu']
  rw [Δ.btzGauge_eq_of_mem he hsrc', Δ.btzGauge_eq_of_mem he hsrc, ← hu, ← hu']
  exact dsGauge_isoCurve_strict (p := C.pt) hε hd (hb.read _ ha0 ha1 e he hsrc_a)
    (lt_of_le_of_ne h0 hne0)

/-- **(3) The gauge between the ends of a future arc from the band**: from a point `x` of the
band along a future arc to `y ≠ x`, `κ β` increases strictly (`κ = −1`: the gauge decreases,
`.btzFuture`; `κ = 1`: it increases, `.btzPast`). -/
theorem IsGaugeBand.lt_of_isoFutArc {Δ : C.DevData} {κ t₀ ε : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hε : ε ^ 2 = 1) {x y : BiSusp L} (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀)
    (h : Δ.suspStructure.IsoFutArc ε x y) (hne : y ≠ x) :
    0 < κ * (Δ.btzGauge y - Δ.btzGauge x) := by
  obtain ⟨e, he, -, c, a, b, hab, -, rfl, rfl, hl, hle⟩ := h
  exact hb.lt_on_arc hε he hx0 hx1 hl hle ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab hne

/-- **(3) A non-trivial future arc from every point of the band, inside the band**, for each `ε`
(`ε² = 1`), along which `κ β` increases strictly. -/
theorem IsGaugeBand.exists_isoFutArc {Δ : C.DevData} {κ t₀ ε : ℝ} (hb : Δ.IsGaugeBand κ t₀)
    (hε : ε ^ 2 = 1) {x : BiSusp L} (hx0 : 0 < BiSusp.ht x) (hx1 : BiSusp.ht x < t₀) :
    ∃ y, 0 < BiSusp.ht y ∧ BiSusp.ht y < t₀ ∧ y ≠ x ∧ Δ.suspStructure.IsoFutArc ε x y ∧
      0 < κ * (Δ.btzGauge y - Δ.btzGauge x) := by
  obtain ⟨e, he, hxe, hd⟩ := hb.regDeSitter x hx0 hx1
  set σ := e x with hσdef
  set U := e.target ∩ e.symm ⁻¹' {z | BiSusp.ht z < t₀} with hUdef
  have hU : IsOpen U := e.continuousOn_symm.isOpen_inter_preimage e.open_target
    (isOpen_lt BiSusp.continuous_ht continuous_const)
  have hσU : σ ∈ U := ⟨e.map_source hxe, by
    show BiSusp.ht (e.symm (e x)) < t₀
    rw [e.left_inv hxe]; exact hx1⟩
  have hf := continuous_isoCurve hε hd
  have hO : IsOpen (isoCurve ε σ ⁻¹' U) := hU.preimage hf
  have h0O : (0 : ℝ) ∈ isoCurve ε σ ⁻¹' U := by
    show isoCurve ε σ 0 ∈ U
    rw [isoCurve_zero]; exact hσU
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO 0 h0O
  have hr2 : 0 < r / 2 := half_pos hr
  have hIcc : ∀ u ∈ Icc (0 : ℝ) (r / 2), isoCurve ε σ u ∈ U := fun u hu => hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; linarith [hu.2])
  set c : ℝ → BiSusp L := fun u => e.symm (isoCurve ε σ u) with hcdef
  have hca : c 0 = x := by
    show e.symm (isoCurve ε σ 0) = x
    rw [isoCurve_zero, e.left_inv hxe]
  have hyU := hIcc (r / 2) ⟨hr2.le, le_rfl⟩
  have hysrc : c (r / 2) ∈ e.source := e.map_target hyU.1
  have hyreg : c (r / 2) ∉ BiSusp.poles L := by
    have h1 : c (r / 2) ∈ support Δ.suspStructure.atlas := mem_support.2 ⟨e, he, hysrc⟩
    rw [Δ.suspStructure.support_eq] at h1
    exact h1
  have hy0 : 0 < BiSusp.ht (c (r / 2)) := (BiSusp.notMem_poles_iff.1 hyreg).1
  have hy1 : BiSusp.ht (c (r / 2)) < t₀ := hyU.2
  have hne : c (r / 2) ≠ x := by
    intro h
    have h2 : isoCurve ε σ (r / 2) = isoCurve ε σ 0 := by
      rw [isoCurve_zero, ← e.right_inv hyU.1]
      show e (c (r / 2)) = σ
      rw [h]
    exact hr2.ne' (isoCurve_injective hε hd h2)
  have harc : Δ.suspStructure.IsoFutArc ε x (c (r / 2)) := by
    refine ⟨e, he, hd, c, 0, r / 2, hr2.le, ?_, hca, rfl, ?_, ?_⟩
    · exact e.continuousOn_symm.comp hf.continuousOn (fun u hu => (hIcc u hu).1)
    · intro u hu
      refine ⟨e.map_target (hIcc u hu).1, ?_⟩
      show e (e.symm (isoCurve ε σ u)) ∈ isoLeaf ε σ
      rw [e.right_inv (hIcc u hu).1]
      exact isoCurve_mem_isoLeaf ε σ u
    · intro u hu u' hu' huu'
      show DSLe (e (e.symm (isoCurve ε σ u))) (e (e.symm (isoCurve ε σ u')))
      rw [e.right_inv (hIcc u hu).1, e.right_inv (hIcc u' hu').1]
      exact (dsLe_isoCurve_iff hε hd).2 huu'
  exact ⟨c (r / 2), hy0, hy1, hne, harc, hb.lt_of_isoFutArc hε hx0 hx1 harc hne⟩

/-! ## 4. The BTZ-like types -/

/-- **The gauge band of a circle with `i⁻(L) = L`** (`κ = −1`: every regular point near `p̄` lies in
the past of `p`). -/
theorem exists_isGaugeBand_of_iMinusL (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (h : C.iMinusL = univ) : ∃ t₀, Δ.IsGaugeBand (-1) t₀ := by
  refine Δ.exists_isGaugeBand hp (by norm_num) fun s => ?_
  have hs : s ∈ Δ.d ⁻¹' GX.iMinus C.pt := by
    rw [Δ.dev.preimage_iMinus, h, preimage_univ]; trivial
  have hs' : Δ.d s ∈ dsPastDirs C.pt := by
    have := hs; rwa [mem_preimage, iMinus_of_deSitter hp] at this
  rw [neg_one_smul]
  exact hs'

/-- **The gauge band of a circle with `i⁺(L) = L`** (`κ = 1`: every regular point near `p̄` lies in
the future of `p`). -/
theorem exists_isGaugeBand_of_iPlusL (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (h : C.iPlusL = univ) : ∃ t₀, Δ.IsGaugeBand 1 t₀ := by
  refine Δ.exists_isGaugeBand hp (by norm_num) fun s => ?_
  have hs : s ∈ Δ.d ⁻¹' GX.iPlus C.pt := by
    rw [Δ.dev.preimage_iPlus, h, preimage_univ]; trivial
  have hs' : Δ.d s ∈ dsFutureDirs C.pt := by
    have := hs; rwa [mem_preimage, iPlus_of_deSitter hp] at this
  rw [one_smul]
  exact hs'

/-- **A BTZ-like future singularity** (`.btzFuture`, `I = i⁻(ℓ(p))`): the gauge band with `κ = −1`,
the gauge decreasing along future arcs. -/
theorem exists_isGaugeBand_btzFuture (Δ : C.DevData) (hC : C.HasType .btzFuture) :
    ∃ t₀, Δ.IsGaugeBand (-1) t₀ :=
  Δ.exists_isGaugeBand_of_iMinusL (GammaLinkCircle.btz_data (Or.inr hC)).1
    ((GammaLinkCircle.HasType.iPlusL_iMinusL).2.1 hC).1

/-- **A BTZ-like past singularity** (`.btzPast`, `I = i⁺(ℓ(p))`): the gauge band with `κ = 1`, the
gauge increasing along future arcs. -/
theorem exists_isGaugeBand_btzPast (Δ : C.DevData) (hC : C.HasType .btzPast) :
    ∃ t₀, Δ.IsGaugeBand 1 t₀ :=
  Δ.exists_isGaugeBand_of_iPlusL (GammaLinkCircle.btz_data (Or.inl hC)).1
    ((GammaLinkCircle.HasType.iPlusL_iMinusL).1 hC).1

/-- `.btzFuture`: the gauge decreases strictly along every future arc leaving the band's point. -/
theorem IsGaugeBand.btzGauge_lt_of_isoFutArc {Δ : C.DevData} {t₀ ε : ℝ}
    (hb : Δ.IsGaugeBand (-1) t₀) (hε : ε ^ 2 = 1) {x y : BiSusp L} (hx0 : 0 < BiSusp.ht x)
    (hx1 : BiSusp.ht x < t₀) (h : Δ.suspStructure.IsoFutArc ε x y) (hne : y ≠ x) :
    Δ.btzGauge y < Δ.btzGauge x := by
  have := hb.lt_of_isoFutArc hε hx0 hx1 h hne
  linarith

/-- `.btzPast`: the gauge increases strictly along every future arc leaving the band's point. -/
theorem IsGaugeBand.lt_btzGauge_of_isoFutArc {Δ : C.DevData} {t₀ ε : ℝ}
    (hb : Δ.IsGaugeBand 1 t₀) (hε : ε ^ 2 = 1) {x y : BiSusp L} (hx0 : 0 < BiSusp.ht x)
    (hx1 : BiSusp.ht x < t₀) (h : Δ.suspStructure.IsoFutArc ε x y) (hne : y ≠ x) :
    Δ.btzGauge x < Δ.btzGauge y := by
  have := hb.lt_of_isoFutArc hε hx0 hx1 h hne
  linarith

/-- The band is not empty: `[E 0, t₀/2]` lies in it. -/
theorem IsGaugeBand.exists_mem {Δ : C.DevData} {κ t₀ : ℝ} (hb : Δ.IsGaugeBand κ t₀) :
    ∃ x : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ := by
  have hπ : t₀ / 2 ≤ Real.pi := by linarith [hb.lt_pi_div_two, Real.pi_gt_three]
  refine ⟨BiSusp.mk (Δ.E 0) ⟨t₀ / 2, by linarith [hb.pos], hπ⟩, ?_, ?_⟩ <;>
    simp only [BiSusp.ht_mk] <;> linarith [hb.pos]

end GammaLinkCircle.DevData

end Suspension

/-! ## 5. The instance -/

/-- **The instance at `p₀ = isoBasePt`, `.btzFuture`**: a circle of type `.btzFuture` at `p₀`
such that, for every developing data `Δ` (its suspension a causal singular HS-sphere) and both
`ε`, there is a gauge band of height `t₀`, a point `x` of it and a non-trivial future arc from
`x` to `y` in the band along which the gauge strictly decreases. -/
theorem btzGauge_instance_btzFuture :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzFuture ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ ∃ t₀, Δ.IsGaugeBand (-1) t₀ ∧
          ∃ x y : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧ 0 < BiSusp.ht y ∧
            BiSusp.ht y < t₀ ∧ y ≠ x ∧ Δ.suspStructure.IsoFutArc ε x y ∧
            Δ.btzGauge y < Δ.btzGauge x := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzFuture SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := Δ.btz_hsSphere (Or.inr rfl) hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzFuture hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨y, hy0, hy1, hne, harc, -⟩ := hb.exists_isoFutArc hε hx0 hx1
  exact ⟨h1, h2, h3, t₀, hb, x, y, hx0, hx1, hy0, hy1, hne, harc,
    hb.btzGauge_lt_of_isoFutArc hε hx0 hx1 harc hne⟩

/-- **The instance at `p₀ = isoBasePt`, `.btzPast`**: as `btzGauge_instance_btzFuture`, the gauge
strictly increasing along the arc. -/
theorem btzGauge_instance_btzPast :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      C.pt = SingularHSStructure.isoBasePt ∧ C.HasType .btzPast ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧
        Δ.suspStructure.IsCausal ∧ ∃ t₀, Δ.IsGaugeBand 1 t₀ ∧
          ∃ x y : BiSusp L, 0 < BiSusp.ht x ∧ BiSusp.ht x < t₀ ∧ 0 < BiSusp.ht y ∧
            BiSusp.ht y < t₀ ∧ y ≠ x ∧ Δ.suspStructure.IsoFutArc ε x y ∧
            Δ.btzGauge x < Δ.btzGauge y := by
  obtain ⟨L, _, C, hCp, hC⟩ := exists_hasType_btzPast SingularHSStructure.isoBasePt_mem
  refine ⟨L, inferInstance, C, hCp, hC, fun Δ ε hε => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := Δ.btz_hsSphere (Or.inl rfl) hC
  obtain ⟨t₀, hb⟩ := Δ.exists_isGaugeBand_btzPast hC
  obtain ⟨x, hx0, hx1⟩ := hb.exists_mem
  obtain ⟨y, hy0, hy1, hne, harc, -⟩ := hb.exists_isoFutArc hε hx0 hx1
  exact ⟨h1, h2, h3, t₀, hb, x, y, hx0, hx1, hy0, hy1, hne, harc,
    hb.lt_btzGauge_of_isoFutArc hε hx0 hx1 harc hne⟩

/-- Both `ε` of the instance, as terms: `1 ^ 2 = 1` and `(-1) ^ 2 = 1`. -/
theorem btzGauge_instance_eps : (1 : ℝ) ^ 2 = 1 ∧ (-1 : ℝ) ^ 2 = 1 := by norm_num

end GX
