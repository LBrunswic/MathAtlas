import GX.BBS.HSIsotropicOrient

/-!
# The label pair: `dS² ≅ ∂ℍ²₊ × ∂ℍ²₊ ∖ diagonal` (and `ℝP¹ × ℝP¹ ∖ 𝔇`)

Research target `T-bbs-ds-label-pair` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N53 § 4),
BBS § 5, `papers/bbs/legacy/labeled/colI_v1.tex` l.2106, a sentence inside the proof of
`bbsprop:hyphyp`. No ledger label has this sentence as its whole statement: **no label is
marked** (the master records research results). 0 `sorry`.

> Recall that $\dS^2$ is naturally identified with $\R\PP^1 \times \R\PP^1 \setminus \kD$, where
> $\kD$ is the diagonal. (l.2106)
>
> The developing map $\cD: \widetilde{T}' \to \R\PP^1 \times \R\PP^1 \setminus \kD$ maps every
> leaf of $\widetilde{\cF}'_{1}$ into a fiber $\{ \ast \} \times \R\PP^1$. (l.2107–2108)

## Main declarations

* **(1) The homeomorphism.** `GX.dsLabel ε hε σ = ι_ε σ` (PhotonCircles' `iota`), the end in
  `∂ℍ²₊` of the `ε`-isotropic line through `σ ∈ dS²`; `GX.dsLabelPair σ = (ι₁ σ, ι₋₁ σ)`.
  `GX.dsLabelHomeo : dS² ≃ₜ {p : ∂ℍ²₊ × ∂ℍ²₊ // p.1 ≠ p.2}` with the explicit inverse
  `GX.dsOfPair 1`: the ray of the Lorentz cross product
  `GX.labelPairVec u v = (u₀v₁ − u₁v₀, v₁ − u₁, u₀ − v₀)` of the two null vectors `(1, u)`,
  `(1, v)` (`GX.minkQ_labelPairVec`: `Q = (1 − ⟨u, v⟩)²`). `GX.dsOfPair ε` is the point whose
  `ε`-label is the first entry and whose `(−ε)`-label is the second (`GX.dsLabel_dsOfPair`,
  `GX.dsLabel_neg_dsOfPair`, `GX.dsOfPair_dsLabel`). Read through `ℝP¹ ≃ₜ ∂ℍ²₊`
  (`GX.rp1ToBdPlus`) this is l.2106 literally: `GX.dsLabelHomeoRP1 : dS² ≃ₜ {p : ℝP¹ × ℝP¹ //
  p.1 ≠ p.2}`.
* **(2) Equivariance and the antipode.** `GX.dsLabelPair_smul`: `SO₀(1,2)` acts diagonally;
  `GX.dsLabelHomeoRP1_smul`: `PSL(2,ℝ)` acts diagonally on `ℝP¹ × ℝP¹`;
  `GX.dsLabelPair_neg`: `σ ↦ −σ` swaps the labels.
* **(3) Leaves are fibres.** `GX.mem_isoLeaf_iff_dsLabel`: `τ ∈ isoLeaf ε σ ↔ ι_{−ε} τ = ι_{−ε} σ`;
  so the `1`-leaves are the fibres `· × {v}` and the `(−1)`-leaves the fibres `{u} × ·`
  (`GX.dsLabelHomeo_image_isoLeaf_one`, `GX.dsLabelHomeo_image_isoLeaf_neg_one`): the
  homeomorphism straightens both isotropic foliations of `dS²`.
* **(4) The other label along a leaf.** `GX.iota_neg_eq_rot`: on `dS² ∪ ∂ℍ²±`, `ι_{−ε} τ` is
  `ι_ε τ` rotated by the angle `2ε arccos t(τ)`; on the closed leaf `leafPtHS ε u t` the other
  label is `u` rotated by `2ε arccos t` (`GX.iota_neg_leafPtHS_eq_rot`). Along the future-parametrised `ε`-leaf
  `s ↦ GX.isoCurve ε σ s` (future: `GX.dsLe_isoCurve_iff`) the fixed label is `ι_{−ε} σ` and the
  other label `ι_ε` is `ι_{−ε} σ` rotated by `ε φ(s)`, `φ(s) = −2 arccos t(s) ∈ ]−2π, 0[`
  strictly increasing (`GX.dsLabel_isoCurve_eq_rot`, `GX.strictMono_isoCurveAngle`,
  `GX.isoCurveAngle_mem_Ioo`); and `GX.otherLabelHomeo ε σ : ℝ ≃ₜ {u // u ≠ ι_{−ε} σ}`,
  `s ↦ ι_ε (isoCurve ε σ s)`, is a homeomorphism (`GX.coe_otherLabelHomeo`).
* **Instances.** At `isoBasePt = [(0, 1, 0)]` the labels are `(1, 0, −1)` and `(1, 0, 1)`
  (`GX.dsLabel_isoBasePt`), `labelPairVec` at that pair is `(0, 2, 0)` and the inverse returns
  `isoBasePt` (`GX.labelPairVec_isoBasePt`, `GX.dsOfPair_isoBasePt`); at `[(3/5, 1, 0)]`
  (`GX.dsPt35`) the labels are `(1, 3/5, −4/5)` and `(1, 3/5, 4/5)` (`GX.dsLabel_dsPt35`).

## Hypothesis checklist

| BBS l.2106 / N53 § 4 | here |
|---|---|
| `dS²` | ✓ `HS.piece 2 .deSitter`, the space-like rays of `HS²` (the paper's `dS²` in `HS²`, BBS l.586–591) |
| `ℝP¹` | ✓ `∂ℍ²₊` and, through `rp1ToBdPlus`, `ℝP¹` itself (`dsLabelHomeoRP1`) |
| « naturally identified » | ✓ a homeomorphism, `SO₀(1,2)`- (resp. `PSL(2,ℝ)`-) equivariant for the diagonal action |
| l.2107–2108: leaves into fibres | ✓ both foliations, as exact fibres (minus the diagonal point) |
| N53 § 4: « rotated by `2ε arccos t` (sign to be fixed) » | ✓ the sign is fixed: `ι_{−ε} = R_{2ε arccos t} ι_ε` |

## SCOPE (disclosed)

* **(a) Reading.** The paper does not say which factor is which; the first factor is `ι₁`
  (PhotonCircles' `iotaL`), the second `ι₋₁`. Which of BBS's `𝓕₁`, `𝓕₂` is which is not fixed by
  the paper either: both are treated.
* **(b) Not here.** The developing map of `T̃′` (l.2107–2112) and the domain `W` (N53 § 5 and
  T-bbs-pospos-torus); the universal cover of `ℝP¹ × ℝP¹ ∖ 𝔇` (l.2115–2117).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`GX.BBS.HSIsotropicOrient` (and through it `PhotonCircles`, `HSIsotropic`,
`HSIsotropicFoliation`); no `Causal.*` import (DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 0. The labels -/

/-- **The `ε`-label** of `σ ∈ dS²`: `ι_ε σ ∈ ∂ℍ²₊`, the end of the `ε`-isotropic line through
`σ` (PhotonCircles' `iota`). -/
def dsLabel (ε : ℝ) (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) : HS.piece 2 .bdPlus :=
  iota ε hε ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩

/-- **The label pair** `σ ↦ (ι₁ σ, ι₋₁ σ)`. -/
def dsLabelPair (σ : HS.piece 2 .deSitter) : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus :=
  (dsLabel 1 (one_pow 2) σ, dsLabel (-1) neg_one_sq σ)

theorem coe_dsLabel {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    (((dsLabel ε hε σ : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = nullDir ε ((σ : HS 2) : 𝕄) := rfl

theorem dsLabel_congr {ε ε' : ℝ} (h : ε = ε') (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (σ : HS.piece 2 .deSitter) : dsLabel ε hε σ = dsLabel ε' hε' σ := by
  subst h; rfl

theorem iota_congr {ε ε' : ℝ} (h : ε = ε') (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (σ : HS.closedDS) : iota ε hε σ = iota ε' hε' σ := by
  subst h; rfl

theorem neg_sq_eq_one {ε : ℝ} (hε : ε ^ 2 = 1) : (-ε) ^ 2 = 1 := by rw [neg_sq]; exact hε

theorem deSitter_coord (σ : HS.piece 2 .deSitter) :
    ((σ : HS 2) : 𝕄).2 0 ^ 2 + ((σ : HS 2) : 𝕄).2 1 ^ 2 = 1 ∧ ((σ : HS 2) : 𝕄).1 ^ 2 < 1 := by
  refine ⟨(HS.closedDS_coord (mem_closedDS_of_mem_deSitter σ.2)).1, ?_⟩
  have := abs_lt.1 (HS.mem_deSitter_iff.1 σ.2).1
  nlinarith [this.1, this.2]

/-- The two labels of a point of `dS²` are distinct, for either order. -/
theorem dsLabel_ne {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    dsLabel ε hε σ ≠ dsLabel (-ε) (neg_sq_eq_one hε) σ := by
  have h := iotaL_ne_iotaR (σ := ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩) σ.2
  rcases eq_one_or_neg_one hε with rfl | rfl
  · exact h
  · intro h'
    apply h
    rw [dsLabel_congr (neg_neg (1 : ℝ)) _ (one_pow 2)] at h'
    exact h'.symm

/-! ## 1. The inverse: the Lorentz cross product of the two null vectors -/

/-- `(u₀v₁ − u₁v₀, v₁ − u₁, u₀ − v₀)`: up to a positive factor, the space-like vector orthogonal to
the null vectors `(1, u)` and `(1, v)` (the Lorentz cross product). -/
def labelPairVec (u v : 𝕄) : 𝕄 :=
  mink3 (u.2 0 * v.2 1 - u.2 1 * v.2 0) (v.2 1 - u.2 1) (u.2 0 - v.2 0)

/-- `Q(labelPairVec u v) = (1 − ⟨u, v⟩)²` for unit `u` (any `v`). -/
theorem minkQ_labelPairVec {u v : 𝕄} (hu : u.2 0 ^ 2 + u.2 1 ^ 2 = 1) :
    Causal.Flat.minkQ (labelPairVec u v) = (1 - (u.2 0 * v.2 0 + u.2 1 * v.2 1)) ^ 2 := by
  rw [minkQ_coords]
  simp only [labelPairVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
  linear_combination (1 - (v.2 0 ^ 2 + v.2 1 ^ 2)) * hu

theorem bdPlus_inner_lt_one {u v : HS.piece 2 .bdPlus} (h : u ≠ v) :
    (((u : HS 2) : 𝕄).2 0 * ((v : HS 2) : 𝕄).2 0 + ((u : HS 2) : 𝕄).2 1 * ((v : HS 2) : 𝕄).2 1) < 1 := by
  obtain ⟨hu1, hu⟩ := bdPlus_coord u.2
  obtain ⟨hv1, hv⟩ := bdPlus_coord v.2
  by_contra hc
  replace hc := not_lt.1 hc
  have e0 : ((u : HS 2) : 𝕄).2 0 = ((v : HS 2) : 𝕄).2 0 := by
    nlinarith [sq_nonneg (((u : HS 2) : 𝕄).2 0 - ((v : HS 2) : 𝕄).2 0),
      sq_nonneg (((u : HS 2) : 𝕄).2 1 - ((v : HS 2) : 𝕄).2 1)]
  have e1 : ((u : HS 2) : 𝕄).2 1 = ((v : HS 2) : 𝕄).2 1 := by
    nlinarith [sq_nonneg (((u : HS 2) : 𝕄).2 0 - ((v : HS 2) : 𝕄).2 0),
      sq_nonneg (((u : HS 2) : 𝕄).2 1 - ((v : HS 2) : 𝕄).2 1)]
  exact h (Subtype.ext (Subtype.ext (mink3_ext (hu1.trans hv1.symm) e0 e1)))

theorem minkQ_labelPairVec_pos {u v : HS.piece 2 .bdPlus} (h : u ≠ v) :
    0 < Causal.Flat.minkQ (labelPairVec ((u : HS 2) : 𝕄) ((v : HS 2) : 𝕄)) := by
  rw [minkQ_labelPairVec (bdPlus_coord u.2).2]
  have := bdPlus_inner_lt_one h
  nlinarith

theorem smul_labelPairVec_ne_zero {ε : ℝ} (hε : ε ^ 2 = 1) {u v : HS.piece 2 .bdPlus}
    (h : u ≠ v) : ε • labelPairVec ((u : HS 2) : 𝕄) ((v : HS 2) : 𝕄) ≠ 0 := by
  intro h0
  have := minkQ_labelPairVec_pos h
  have hq := congrArg Causal.Flat.minkQ h0
  rw [Causal.Flat.minkQ_smul, hε, one_mul, Causal.Flat.minkQ_zero] at hq
  linarith

/-- **The inverse**: the point of `dS²` whose `ε`-label is `p.1` and `(−ε)`-label is `p.2`, the
ray of `ε · labelPairVec p.1 p.2`. -/
def dsOfPair (ε : ℝ) (hε : ε ^ 2 = 1) (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
    HS.piece 2 .deSitter :=
  ⟨rayNormalize (HS.pole 2) (ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)), by
    show 0 < Causal.Flat.minkQ _
    rw [coe_rayNormalize _ (smul_labelPairVec_ne_zero hε p.2), Causal.Flat.minkQ_smul,
      Causal.Flat.minkQ_smul, hε, one_mul]
    have h0 := smul_labelPairVec_ne_zero hε p.2
    have : 0 < ‖ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)‖⁻¹ ^ 2 :=
      pow_pos (inv_pos.2 (norm_pos_iff.2 h0)) 2
    exact mul_pos this (minkQ_labelPairVec_pos p.2)⟩

theorem coe_dsOfPair {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
    (((dsOfPair ε hε p : HS.piece 2 .deSitter) : HS 2) : 𝕄) =
      ‖ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)‖⁻¹ •
        (ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)) :=
  coe_rayNormalize _ (smul_labelPairVec_ne_zero hε p.2)

/-- The core of the inverse: a null `(1, u)` orthogonal to `σ = k · ε W` (`k > 0`) on the `ε'`
side is `n_{ε'}(σ)`. -/
theorem nullDir_dsOfPair_aux {ε ε' : ℝ} (hε : ε ^ 2 = 1) (hε' : ε' ^ 2 = 1)
    (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) {u : HS.piece 2 .bdPlus}
    (horth : Causal.Flat.minkB (labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄))
      ((u : HS 2) : 𝕄) = 0)
    (hvol : 0 ≤ ε' * ε * vol3 (labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄))
      (mink3 1 0 0) ((u : HS 2) : 𝕄)) :
    nullDir ε' (((dsOfPair ε hε p : HS.piece 2 .deSitter) : HS 2) : 𝕄) = ((u : HS 2) : 𝕄) := by
  set W := labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)
  set σ : HS.piece 2 .deSitter := dsOfPair ε hε p
  obtain ⟨hx, ht⟩ := HS.closedDS_coord (mem_closedDS_of_mem_deSitter σ.2)
  obtain ⟨hu1, hu⟩ := bdPlus_coord u.2
  have hk : 0 < ‖ε • W‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (smul_labelPairVec_ne_zero hε p.2))
  have hσ : ((σ : HS 2) : 𝕄) = ‖ε • W‖⁻¹ • (ε • W) := coe_dsOfPair hε p
  have hn : Causal.Flat.IsFutureCausal ((u : HS 2) : 𝕄) :=
    ⟨by rw [hu1]; exact zero_le_one, (HS.mem_bdPlus_iff'.1 u.2).1.le⟩
  have hnq : Causal.Flat.minkQ ((u : HS 2) : 𝕄) = 0 := u.2.1
  have hn0 : ((u : HS 2) : 𝕄) ≠ 0 := raySphere_ne_zero _
  have ho : Causal.Flat.minkB ((σ : HS 2) : 𝕄) ((u : HS 2) : 𝕄) = 0 := by
    rw [hσ, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, horth, mul_zero, mul_zero]
  have hv : 0 ≤ ε' * vol3 ((σ : HS 2) : 𝕄) (mink3 1 0 0) ((u : HS 2) : 𝕄) := by
    rw [hσ, vol3_smul_left, vol3_smul_left]
    have : ε' * (‖ε • W‖⁻¹ * (ε * vol3 W (mink3 1 0 0) ((u : HS 2) : 𝕄))) =
      ‖ε • W‖⁻¹ * (ε' * ε * vol3 W (mink3 1 0 0) ((u : HS 2) : 𝕄)) := by ring
    rw [this]
    exact mul_nonneg hk.le hvol
  have := eq_smul_nullDir hε' hx ht hn hnq hn0 ho hv
  rw [hu1, one_smul] at this
  exact this.symm

/-- **The `ε`-label of `dsOfPair ε p` is `p.1`.** -/
theorem dsLabel_dsOfPair {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
    dsLabel ε hε (dsOfPair ε hε p) = p.1.1 := by
  obtain ⟨hu1, hu⟩ := bdPlus_coord p.1.1.2
  obtain ⟨hv1, hv⟩ := bdPlus_coord p.1.2.2
  have hc := bdPlus_inner_lt_one p.2
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_dsLabel]
  refine nullDir_dsOfPair_aux hε hε p ?_ ?_
  · rw [minkB_coords]
    simp only [labelPairVec, mink3_fst, mink3_snd_zero, mink3_snd_one, hu1]
    ring
  · have h3 : vol3 (labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)) (mink3 1 0 0)
        ((p.1.1 : HS 2) : 𝕄) = 1 - (((p.1.1 : HS 2) : 𝕄).2 0 * ((p.1.2 : HS 2) : 𝕄).2 0 +
          ((p.1.1 : HS 2) : 𝕄).2 1 * ((p.1.2 : HS 2) : 𝕄).2 1) := by
      rw [vol3_eq]
      simp only [labelPairVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination hu
    rw [h3]
    have : ε * ε = 1 := by rw [← sq]; exact hε
    rw [this]; linarith

/-- **The `(−ε)`-label of `dsOfPair ε p` is `p.2`.** -/
theorem dsLabel_neg_dsOfPair {ε : ℝ} (hε : ε ^ 2 = 1)
    (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
    dsLabel (-ε) (neg_sq_eq_one hε) (dsOfPair ε hε p) = p.1.2 := by
  obtain ⟨hu1, hu⟩ := bdPlus_coord p.1.1.2
  obtain ⟨hv1, hv⟩ := bdPlus_coord p.1.2.2
  have hc := bdPlus_inner_lt_one p.2
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_dsLabel]
  refine nullDir_dsOfPair_aux hε (neg_sq_eq_one hε) p ?_ ?_
  · rw [minkB_coords]
    simp only [labelPairVec, mink3_fst, mink3_snd_zero, mink3_snd_one, hv1]
    ring
  · have h3 : vol3 (labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)) (mink3 1 0 0)
        ((p.1.2 : HS 2) : 𝕄) = (((p.1.1 : HS 2) : 𝕄).2 0 * ((p.1.2 : HS 2) : 𝕄).2 0 +
          ((p.1.1 : HS 2) : 𝕄).2 1 * ((p.1.2 : HS 2) : 𝕄).2 1) - 1 := by
      rw [vol3_eq]
      simp only [labelPairVec, mink3_fst, mink3_snd_zero, mink3_snd_one]
      linear_combination -hv
    rw [h3]
    have : -ε * ε = -1 := by rw [neg_mul, ← sq, hε]
    rw [this]; linarith

/-- **The labels determine the point**: `dsOfPair ε (ι_ε σ, ι_{−ε} σ) = σ`. -/
theorem dsOfPair_dsLabel {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    dsOfPair ε hε ⟨(dsLabel ε hε σ, dsLabel (-ε) (neg_sq_eq_one hε) σ), dsLabel_ne hε σ⟩ = σ := by
  obtain ⟨hx, ht⟩ := deSitter_coord σ
  set v : 𝕄 := ((σ : HS 2) : 𝕄)
  have hS : 0 < √(1 - v.1 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs : √(1 - v.1 ^ 2) ^ 2 = 1 - v.1 ^ 2 := Real.sq_sqrt (by linarith)
  have key : ε • labelPairVec (nullDir ε v) (nullDir (-ε) v) = (2 * √(1 - v.1 ^ 2)) • v := by
    apply mink3_ext
    · simp only [labelPairVec, nullDir, mink3_fst, mink3_snd_zero, mink3_snd_one, Prod.smul_fst,
        smul_eq_mul]
      linear_combination (2 * v.1 * √(1 - v.1 ^ 2) * (v.2 0 ^ 2 + v.2 1 ^ 2)) * hε +
        (2 * v.1 * √(1 - v.1 ^ 2)) * hx
    · simp only [labelPairVec, nullDir, mink3_snd_zero, mink3_snd_one, Prod.smul_snd,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination (2 * √(1 - v.1 ^ 2) * v.2 0) * hε
    · simp only [labelPairVec, nullDir, mink3_snd_zero, mink3_snd_one, Prod.smul_snd,
        PiLp.smul_apply, smul_eq_mul]
      linear_combination (2 * √(1 - v.1 ^ 2) * v.2 1) * hε
  refine Subtype.ext ?_
  show rayNormalize (HS.pole 2) (ε • labelPairVec (nullDir ε v) (nullDir (-ε) v)) = (σ : HS 2)
  rw [key, rayNormalize_smul_of_pos _ (raySphere_ne_zero _) (by positivity),
    rayNormalize_raySphere]

/-! ## 2. The homeomorphism `dS² ≃ₜ ∂ℍ²₊ × ∂ℍ²₊ ∖ 𝔇` -/

theorem continuous_dsLabel {ε : ℝ} (hε : ε ^ 2 = 1) : Continuous (dsLabel ε hε) :=
  (continuous_iota hε).comp (continuous_subtype_val.subtype_mk _)

theorem continuous_labelPairVec : Continuous fun q : 𝕄 × 𝕄 => labelPairVec q.1 q.2 := by
  unfold labelPairVec
  have a0 : Continuous fun q : 𝕄 × 𝕄 => q.1.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_fst)
  have a1 : Continuous fun q : 𝕄 × 𝕄 => q.1.2 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_fst)
  have b0 : Continuous fun q : 𝕄 × 𝕄 => q.2.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp continuous_snd)
  have b1 : Continuous fun q : 𝕄 × 𝕄 => q.2.2 1 :=
    (PiLp.continuous_apply 2 _ 1).comp (continuous_snd.comp continuous_snd)
  exact continuous_mink3 ((a0.mul b1).sub (a1.mul b0)) (b1.sub a1) (a0.sub b0)

/-- **The inverse is continuous.** -/
theorem continuous_dsOfPair {ε : ℝ} (hε : ε ^ 2 = 1) : Continuous (dsOfPair ε hε) := by
  have hpair : Continuous fun p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} =>
      (((p.1.1 : HS 2) : 𝕄), ((p.1.2 : HS 2) : 𝕄)) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_subtype_val)))
  have hf : Continuous fun p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} =>
      ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄) :=
    (continuous_labelPairVec.comp hpair).const_smul ε
  refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
  exact ContinuousAt.comp (g := rayNormalize (HS.pole 2))
    (f := fun p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} =>
      ε • labelPairVec ((p.1.1 : HS 2) : 𝕄) ((p.1.2 : HS 2) : 𝕄)) (x := p)
    (continuousAt_rayNormalize (HS.pole 2) (smul_labelPairVec_ne_zero hε p.2)) hf.continuousAt

/-- **BBS l.2106 in `HS²`: `dS² ≅ ∂ℍ²₊ × ∂ℍ²₊ ∖ 𝔇`**, `σ ↦ (ι₁ σ, ι₋₁ σ)`, with the explicit
inverse `dsOfPair 1` (the ray of the Lorentz cross product of the two null directions). -/
def dsLabelHomeo :
    HS.piece 2 .deSitter ≃ₜ {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} where
  toFun σ := ⟨dsLabelPair σ, dsLabel_ne (one_pow 2) σ⟩
  invFun := dsOfPair 1 (one_pow 2)
  left_inv σ := dsOfPair_dsLabel (one_pow 2) σ
  right_inv p := Subtype.ext (Prod.ext (dsLabel_dsOfPair (one_pow 2) p)
    (dsLabel_neg_dsOfPair (one_pow 2) p))
  continuous_toFun :=
    ((continuous_dsLabel (one_pow 2)).prodMk (continuous_dsLabel neg_one_sq)).subtype_mk _
  continuous_invFun := continuous_dsOfPair (one_pow 2)

theorem coe_dsLabelHomeo (σ : HS.piece 2 .deSitter) :
    ((dsLabelHomeo σ : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
      HS.piece 2 .bdPlus × HS.piece 2 .bdPlus) = dsLabelPair σ := rfl

theorem dsLabelHomeo_symm_apply (p : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
    dsLabelHomeo.symm p = dsOfPair 1 (one_pow 2) p := rfl

/-- **BBS l.2106 literally: `dS² ≅ ℝP¹ × ℝP¹ ∖ 𝔇`**, through `ℝP¹ ≃ₜ ∂ℍ²₊` (`rp1ToBdPlus`). -/
def dsLabelHomeoRP1 : HS.piece 2 .deSitter ≃ₜ {p : RP1 × RP1 // p.1 ≠ p.2} :=
  dsLabelHomeo.trans ((rp1ToBdPlus.prodCongr rp1ToBdPlus).symm.subtype fun _ =>
    (rp1ToBdPlus.symm.injective.ne_iff).symm)

theorem coe_dsLabelHomeoRP1 (σ : HS.piece 2 .deSitter) :
    ((dsLabelHomeoRP1 σ : {p : RP1 × RP1 // p.1 ≠ p.2}) : RP1 × RP1) =
      (rp1ToBdPlus.symm (dsLabel 1 (one_pow 2) σ), rp1ToBdPlus.symm (dsLabel (-1) neg_one_sq σ)) :=
  rfl

/-! ## 3. Equivariance and the antipode -/

/-- **`ι_ε` on `dS²` is `SO₀(1,2)`-equivariant.** -/
theorem dsLabel_smul {ε : ℝ} (hε : ε ^ 2 = 1) (A : Causal.Flat.lorentz 2)
    (σ : HS.piece 2 .deSitter) : dsLabel ε hε (A • σ) = A • dsLabel ε hε σ :=
  iota_smul hε A ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩

/-- **`SO₀(1,2)` acts diagonally on the label pair.** -/
theorem dsLabelPair_smul (A : Causal.Flat.lorentz 2) (σ : HS.piece 2 .deSitter) :
    dsLabelPair (A • σ) = A • dsLabelPair σ :=
  Prod.ext (dsLabel_smul (one_pow 2) A σ) (dsLabel_smul neg_one_sq A σ)

theorem dsLabelHomeo_smul (A : Causal.Flat.lorentz 2) (σ : HS.piece 2 .deSitter) :
    ((dsLabelHomeo (A • σ) : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
      HS.piece 2 .bdPlus × HS.piece 2 .bdPlus) =
      A • ((dsLabelHomeo σ : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) :
        HS.piece 2 .bdPlus × HS.piece 2 .bdPlus) :=
  dsLabelPair_smul A σ

theorem rp1ToBdPlus_symm_smul (A : Causal.Flat.lorentz 2) (u : HS.piece 2 .bdPlus) :
    rp1ToBdPlus.symm (A • u) = pslEquivLorentz.symm A • rp1ToBdPlus.symm u := by
  apply rp1ToBdPlus.injective
  rw [Homeomorph.apply_symm_apply]
  refine Subtype.ext ?_
  rw [← smul_rp1ToBdPlus, Homeomorph.apply_symm_apply, coe_smul_piece]

/-- **`PSL(2,ℝ) ≅ SO₀(1,2)` acts diagonally on `ℝP¹ × ℝP¹ ∖ 𝔇`.** -/
theorem dsLabelHomeoRP1_smul (A : Causal.Flat.lorentz 2) (σ : HS.piece 2 .deSitter) :
    ((dsLabelHomeoRP1 (A • σ) : {p : RP1 × RP1 // p.1 ≠ p.2}) : RP1 × RP1) =
      pslEquivLorentz.symm A • ((dsLabelHomeoRP1 σ : {p : RP1 × RP1 // p.1 ≠ p.2}) : RP1 × RP1) := by
  rw [coe_dsLabelHomeoRP1, coe_dsLabelHomeoRP1, dsLabel_smul, dsLabel_smul,
    rp1ToBdPlus_symm_smul, rp1ToBdPlus_symm_smul]
  rfl

/-- The antipode `σ ↦ −σ` of `dS²`. -/
def deSitterNeg (σ : HS.piece 2 .deSitter) : HS.piece 2 .deSitter :=
  ⟨-(σ : HS 2), by
    show 0 < Causal.Flat.minkQ (((-(σ : HS 2) : HS 2)) : 𝕄)
    rw [coe_neg_sphere, Causal.Flat.minkQ_neg]; exact σ.2⟩

/-- **The antipode swaps the labels**: `(ι₁(−σ), ι₋₁(−σ)) = (ι₋₁ σ, ι₁ σ)`. -/
theorem dsLabelPair_neg (σ : HS.piece 2 .deSitter) :
    dsLabelPair (deSitterNeg σ) = (dsLabelPair σ).swap := by
  have hc : ((deSitterNeg σ : HS 2) : 𝕄) = -((σ : HS 2) : 𝕄) := coe_neg_sphere _
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_))
  · show nullDir 1 ((deSitterNeg σ : HS 2) : 𝕄) = nullDir (-1) ((σ : HS 2) : 𝕄)
    rw [hc]
    have := nullDir_neg (-1) ((σ : HS 2) : 𝕄)
    rwa [neg_neg] at this
  · show nullDir (-1) ((deSitterNeg σ : HS 2) : 𝕄) = nullDir 1 ((σ : HS 2) : 𝕄)
    rw [hc]
    exact nullDir_neg 1 _

/-! ## 4. The isotropic leaves are the fibres -/

/-- **The `ε`-leaf through `σ` is the fibre of the `(−ε)`-label.** -/
theorem mem_isoLeaf_iff_dsLabel {ε : ℝ} (hε : ε ^ 2 = 1) (σ τ : HS.piece 2 .deSitter) :
    (τ : HS 2) ∈ isoLeaf ε (σ : HS 2) ↔
      dsLabel (-ε) (neg_sq_eq_one hε) τ = dsLabel (-ε) (neg_sq_eq_one hε) σ := by
  rw [mem_isoLeaf_iff' hε σ.2]
  simp only [τ.2, true_and]
  rw [coe_isoField_eq_iota hε ⟨τ, mem_closedDS_of_mem_deSitter τ.2⟩,
    coe_isoField_eq_iota hε ⟨σ, mem_closedDS_of_mem_deSitter σ.2⟩]
  exact Subtype.coe_inj

/-- **The `1`-leaves are the fibres `· × {v}`** (minus the diagonal point). -/
theorem dsLabelHomeo_image_isoLeaf_one (σ : HS.piece 2 .deSitter) :
    dsLabelHomeo '' {τ | (τ : HS 2) ∈ isoLeaf 1 (σ : HS 2)} =
      {p : {q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // q.1 ≠ q.2} |
        (p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus).2 = (dsLabelPair σ).2} := by
  ext p
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (mem_isoLeaf_iff_dsLabel (one_pow 2) σ τ).1 hτ
  · intro hp
    refine ⟨dsLabelHomeo.symm p, ?_, dsLabelHomeo.apply_symm_apply p⟩
    show (dsLabelHomeo.symm p : HS 2) ∈ isoLeaf 1 (σ : HS 2)
    rw [mem_isoLeaf_iff_dsLabel (one_pow 2) σ]
    have h2 := congrArg (fun q : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} =>
      (q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus).2) (dsLabelHomeo.apply_symm_apply p)
    exact h2.trans hp

/-- **The `(−1)`-leaves are the fibres `{u} × ·`** (minus the diagonal point): BBS l.2107–2108's
« every leaf … into a fiber `{∗} × ℝP¹` ». -/
theorem dsLabelHomeo_image_isoLeaf_neg_one (σ : HS.piece 2 .deSitter) :
    dsLabelHomeo '' {τ | (τ : HS 2) ∈ isoLeaf (-1) (σ : HS 2)} =
      {p : {q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // q.1 ≠ q.2} |
        (p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus).1 = (dsLabelPair σ).1} := by
  have key : ∀ τ : HS.piece 2 .deSitter, (τ : HS 2) ∈ isoLeaf (-1) (σ : HS 2) ↔
      dsLabel 1 (one_pow 2) τ = dsLabel 1 (one_pow 2) σ := fun τ => by
    rw [mem_isoLeaf_iff_dsLabel neg_one_sq σ τ,
      dsLabel_congr (neg_neg (1 : ℝ)) _ (one_pow 2) τ, dsLabel_congr (neg_neg (1 : ℝ)) _ (one_pow 2) σ]
  ext p
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (key τ).1 hτ
  · intro hp
    refine ⟨dsLabelHomeo.symm p, (key _).2 ?_, dsLabelHomeo.apply_symm_apply p⟩
    have h1 := congrArg (fun q : {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2} =>
      (q : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus).1) (dsLabelHomeo.apply_symm_apply p)
    exact h1.trans hp

/-! ## 5. The other label along a leaf -/

/-- **The two labels differ by the rotation of angle `2ε arccos t`**: for `τ = (t, x, y)` in
`dS² ∪ ∂ℍ²±`, `ι_{−ε} τ = R_{2ε arccos t} ι_ε τ` (coordinates of `∂ℍ²₊ = {(1, p, q)}`). -/
theorem iota_neg_eq_rot {ε : ℝ} (hε : ε ^ 2 = 1) (τ : HS.closedDS) :
    let a := (((iota ε hε τ : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    let b := (((iota (-ε) (neg_sq_eq_one hε) τ : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    let θ := 2 * ε * Real.arccos ((τ : HS 2) : 𝕄).1
    b.2 0 = Real.cos θ * a.2 0 - Real.sin θ * a.2 1 ∧
      b.2 1 = Real.sin θ * a.2 0 + Real.cos θ * a.2 1 := by
  intro a b θ
  obtain ⟨hx, ht⟩ := HS.closedDS_coord τ.2
  set v : 𝕄 := ((τ : HS 2) : 𝕄)
  have hs : √(1 - v.1 ^ 2) ^ 2 = 1 - v.1 ^ 2 := Real.sq_sqrt (by linarith)
  have ht' := mem_Icc_of_sq_le_one ht
  have hcos : Real.cos θ = 2 * v.1 ^ 2 - 1 := by
    rcases eq_one_or_neg_one hε with rfl | rfl
    · simp only [θ, mul_one]
      rw [Real.cos_two_mul, Real.cos_arccos ht'.1 ht'.2]
    · have : θ = -(2 * Real.arccos v.1) := by simp only [θ]; ring
      rw [this, Real.cos_neg, Real.cos_two_mul, Real.cos_arccos ht'.1 ht'.2]
  have hsin : Real.sin θ = ε * (2 * √(1 - v.1 ^ 2) * v.1) := by
    rcases eq_one_or_neg_one hε with rfl | rfl
    · simp only [θ, mul_one, one_mul]
      rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos ht'.1 ht'.2]
    · have : θ = -(2 * Real.arccos v.1) := by simp only [θ]; ring
      rw [this, Real.sin_neg, Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos ht'.1 ht'.2]
      ring
  have ha : a = nullDir ε v := rfl
  have hb : b = nullDir (-ε) v := rfl
  rw [hcos, hsin, ha, hb]
  simp only [nullDir, mink3_snd_zero, mink3_snd_one]
  constructor
  · linear_combination (-2 * v.1 * v.2 0) * hs + (-2 * √(1 - v.1 ^ 2) ^ 2 * v.1 * v.2 0) * hε
  · linear_combination (-2 * v.1 * v.2 1) * hs + (-2 * √(1 - v.1 ^ 2) ^ 2 * v.1 * v.2 1) * hε

/-- **N53 § 4 on PhotonCircles' leaves, sign fixed**: on the closed `ε`-leaf over `u`
(`leafPtHS ε u t`, whose `ε`-label is `u`), the other label is `u` rotated by `2ε arccos t`. -/
theorem iota_neg_leafPtHS_eq_rot {ε : ℝ} (hε : ε ^ 2 = 1) (u : HS.piece 2 .bdPlus)
    (t : Icc (-1 : ℝ) 1) :
    let b := (((iota (-ε) (neg_sq_eq_one hε) (leafPtHS ε hε u t) : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    let θ := 2 * ε * Real.arccos t
    b.2 0 = Real.cos θ * ((u : HS 2) : 𝕄).2 0 - Real.sin θ * ((u : HS 2) : 𝕄).2 1 ∧
      b.2 1 = Real.sin θ * ((u : HS 2) : 𝕄).2 0 + Real.cos θ * ((u : HS 2) : 𝕄).2 1 := by
  intro b θ
  have h := iota_neg_eq_rot hε (leafPtHS ε hε u t)
  rw [iota_leafPtHS] at h
  exact h

/-- The point at parameter `s` of the future-parametrised `ε`-leaf through `σ`, in `dS²`. -/
def isoCurvePt {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) (s : ℝ) :
    HS.piece 2 .deSitter :=
  ⟨isoCurve ε (σ : HS 2) s, isoCurve_mem_deSitter hε σ.2 s⟩

/-- **The fixed label**: along the `ε`-leaf, `ι_{−ε}` is constant. -/
theorem dsLabel_neg_isoCurvePt {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) (s : ℝ) :
    dsLabel (-ε) (neg_sq_eq_one hε) (isoCurvePt hε σ s) = dsLabel (-ε) (neg_sq_eq_one hε) σ :=
  (mem_isoLeaf_iff_dsLabel hε σ _).1 (isoCurve_mem_isoLeaf ε σ s)

/-- The time coordinate `t(s)` of the leaf point at parameter `s`. -/
def isoCurveTime (ε : ℝ) (σ : HS 2) (s : ℝ) : ℝ := ((isoCurve ε σ s : HS 2) : 𝕄).1

/-- The angle `φ(s) = −2 arccos t(s)` by which the other label has turned. -/
def isoCurveAngle (ε : ℝ) (σ : HS 2) (s : ℝ) : ℝ := -(2 * Real.arccos (isoCurveTime ε σ s))

/-- **Along the `ε`-leaf the other label is the fixed one rotated by `ε φ(s)`.** -/
theorem dsLabel_isoCurve_eq_rot {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) (s : ℝ) :
    let a := (((dsLabel (-ε) (neg_sq_eq_one hε) σ : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    let b := (((dsLabel ε hε (isoCurvePt hε σ s) : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
    let θ := ε * isoCurveAngle ε (σ : HS 2) s
    b.2 0 = Real.cos θ * a.2 0 - Real.sin θ * a.2 1 ∧
      b.2 1 = Real.sin θ * a.2 0 + Real.cos θ * a.2 1 := by
  intro a b θ
  have h := iota_neg_eq_rot (neg_sq_eq_one hε)
    ⟨isoCurvePt hε σ s, mem_closedDS_of_mem_deSitter (isoCurvePt hε σ s).2⟩
  simp only at h
  have hθ : 2 * -ε * Real.arccos (((isoCurvePt hε σ s : HS 2) : 𝕄).1) = θ := by
    simp only [θ, isoCurveAngle, isoCurveTime, isoCurvePt]; ring
  rw [hθ, iota_congr (neg_neg ε) _ hε] at h
  have ha : a = (((iota (-ε) (neg_sq_eq_one hε) ⟨isoCurvePt hε σ s,
      mem_closedDS_of_mem_deSitter (isoCurvePt hε σ s).2⟩ : HS.piece 2 .bdPlus) : HS 2) : 𝕄) := by
    simp only [a]
    rw [← dsLabel_neg_isoCurvePt hε σ s]
    rfl
  rw [ha]
  exact h

/-- `t ↦ t/√(1 − t²)` is monotone on `]−1, 1[`. -/
theorem div_sqrt_one_sub_sq_mono {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) :
    (√(1 - a ^ 2))⁻¹ * a ≤ (√(1 - b ^ 2))⁻¹ * b := by
  have hA : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hB : 0 < √(1 - b ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hA hB]
  rcases le_or_gt 0 a with h0 | h0
  · have hBA : √(1 - b ^ 2) ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hBA h0, mul_le_mul_of_nonneg_right hab hA.le]
  · rcases le_or_gt b 0 with h1 | h1
    · have hAB : √(1 - a ^ 2) ≤ √(1 - b ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_right hab hB.le, mul_le_mul_of_nonpos_left hAB h1]
    · nlinarith [mul_pos h1 hA, mul_neg_of_neg_of_pos h0 hB]

theorem dsHat_fst_of_mem_deSitter (τ : HS.piece 2 .deSitter) :
    (dsHat (τ : HS 2)).1 = (√(1 - ((τ : HS 2) : 𝕄).1 ^ 2))⁻¹ * ((τ : HS 2) : 𝕄).1 := by
  obtain ⟨hx, -⟩ := deSitter_coord τ
  have hq : Causal.Flat.minkQ ((τ : HS 2) : 𝕄) = 1 - ((τ : HS 2) : 𝕄).1 ^ 2 := by
    rw [minkQ_coords]; linarith
  rw [dsHat, Prod.smul_fst, hq, smul_eq_mul]

/-- **The time coordinate increases along the future leaf.** -/
theorem strictMono_isoCurveTime {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    StrictMono (isoCurveTime ε (σ : HS 2)) := by
  intro s s' hss
  have hq := minkQ_pos_of_mem_deSitter σ.2
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ ((σ : HS 2) : 𝕄)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 hq)
  have hd : ∀ r, (dsHat (isoCurve ε (σ : HS 2) r)).1 =
      (Real.sqrt (Causal.Flat.minkQ ((σ : HS 2) : 𝕄)))⁻¹ * (((σ : HS 2) : 𝕄).1 + r) := fun r => by
    rw [dsHat_isoCurve hε σ.2, Prod.smul_fst, Prod.fst_add, Prod.smul_fst, isoDir_fst, smul_eq_mul,
      smul_eq_mul, mul_one]
  have hlt : (dsHat (isoCurve ε (σ : HS 2) s)).1 < (dsHat (isoCurve ε (σ : HS 2) s')).1 := by
    rw [hd, hd]; exact mul_lt_mul_of_pos_left (by linarith) hk
  rw [show (dsHat (isoCurve ε (σ : HS 2) s)).1 = _ from dsHat_fst_of_mem_deSitter (isoCurvePt hε σ s),
    show (dsHat (isoCurve ε (σ : HS 2) s')).1 = _ from
      dsHat_fst_of_mem_deSitter (isoCurvePt hε σ s')] at hlt
  by_contra hle
  replace hle := not_lt.1 hle
  have h1 := abs_lt.1 (HS.mem_deSitter_iff.1 (isoCurvePt hε σ s).2).1
  have h2 := abs_lt.1 (HS.mem_deSitter_iff.1 (isoCurvePt hε σ s').2).1
  exact absurd (div_sqrt_one_sub_sq_mono h2.1 hle h1.2) (not_le.2 hlt)

/-- **The other label turns monotonically along the future leaf**: `φ` is strictly increasing. -/
theorem strictMono_isoCurveAngle {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    StrictMono (isoCurveAngle ε (σ : HS 2)) := by
  intro s s' hss
  have h1 := abs_lt.1 (HS.mem_deSitter_iff.1 (isoCurvePt hε σ s).2).1
  have h2 := abs_lt.1 (HS.mem_deSitter_iff.1 (isoCurvePt hε σ s').2).1
  have : Real.arccos (isoCurveTime ε (σ : HS 2) s') < Real.arccos (isoCurveTime ε (σ : HS 2) s) :=
    Real.arccos_lt_arccos h1.1.le (strictMono_isoCurveTime hε σ hss) h2.2.le
  simp only [isoCurveAngle]
  linarith

/-- `φ(s) ∈ ]−2π, 0[`: the other label never meets the fixed one. -/
theorem isoCurveAngle_mem_Ioo {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) (s : ℝ) :
    isoCurveAngle ε (σ : HS 2) s ∈ Ioo (-(2 * π)) 0 := by
  have h1 := abs_lt.1 (HS.mem_deSitter_iff.1 (isoCurvePt hε σ s).2).1
  have hp : 0 < Real.arccos (isoCurveTime ε (σ : HS 2) s) := Real.arccos_pos.2 h1.2
  have hπ : Real.arccos (isoCurveTime ε (σ : HS 2) s) < π := Real.arccos_lt_pi.2 h1.1
  simp only [isoCurveAngle, mem_Ioo]
  constructor <;> linarith

/-- **A leaf of `dS²` is a line**: `s ↦ isoCurve ε σ s` is a homeomorphism of `ℝ` onto the fibre
`{τ | ι_{−ε} τ = ι_{−ε} σ}`, with inverse `isoParam σ`. -/
def isoLeafHomeo {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    ℝ ≃ₜ {τ : HS.piece 2 .deSitter //
      dsLabel (-ε) (neg_sq_eq_one hε) τ = dsLabel (-ε) (neg_sq_eq_one hε) σ} where
  toFun s := ⟨isoCurvePt hε σ s, dsLabel_neg_isoCurvePt hε σ s⟩
  invFun τ := isoParam (σ : HS 2) (τ : HS 2)
  left_inv s := isoParam_isoCurve hε σ.2 s
  right_inv τ := Subtype.ext (Subtype.ext
    (isoCurve_isoParam hε σ.2 ((mem_isoLeaf_iff_dsLabel hε σ τ.1).2 τ.2)))
  continuous_toFun := ((continuous_isoCurve hε σ.2).subtype_mk _).subtype_mk _
  continuous_invFun := (continuousOn_isoParam (σ : HS 2)).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun τ => τ.1.2

/-- **The fibre of the `(−ε)`-label over `u` is `∂ℍ²₊ ∖ {u}`**, through the `ε`-label. -/
def labelFibreHomeo {ε : ℝ} (hε : ε ^ 2 = 1) (u : HS.piece 2 .bdPlus) :
    {τ : HS.piece 2 .deSitter // dsLabel (-ε) (neg_sq_eq_one hε) τ = u} ≃ₜ
      {v : HS.piece 2 .bdPlus // v ≠ u} where
  toFun τ := ⟨dsLabel ε hε τ, fun h => dsLabel_ne hε τ.1 (h.trans τ.2.symm)⟩
  invFun v := ⟨dsOfPair ε hε ⟨(v.1, u), v.2⟩, dsLabel_neg_dsOfPair hε _⟩
  left_inv τ := by
    rcases τ with ⟨τ, hτ⟩
    subst hτ
    exact Subtype.ext (dsOfPair_dsLabel hε τ)
  right_inv v := Subtype.ext (dsLabel_dsOfPair hε _)
  continuous_toFun := ((continuous_dsLabel hε).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_dsOfPair hε).comp
    ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)).subtype_mk _

/-- **N53 § 4, (4): the other label along the future `ε`-leaf**: `s ↦ ι_ε (isoCurve ε σ s)` is a
homeomorphism of `ℝ` onto `∂ℍ²₊ ∖ {ι_{−ε} σ}` (`GX.coe_otherLabelHomeo`). -/
def otherLabelHomeo {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    ℝ ≃ₜ {v : HS.piece 2 .bdPlus // v ≠ dsLabel (-ε) (neg_sq_eq_one hε) σ} :=
  (isoLeafHomeo hε σ).trans (labelFibreHomeo hε _)

theorem coe_otherLabelHomeo {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) (s : ℝ) :
    ((otherLabelHomeo hε σ s : {v : HS.piece 2 .bdPlus // v ≠ dsLabel (-ε) (neg_sq_eq_one hε) σ}) :
      HS.piece 2 .bdPlus) = dsLabel ε hε (isoCurvePt hε σ s) := rfl

/-! ## 6. Instances -/

/-- `p₀ = [(0, 1, 0)]` as a point of `dS²`. -/
def isoBaseDS : HS.piece 2 .deSitter :=
  ⟨SingularHSStructure.isoBasePt, SingularHSStructure.isoBasePt_mem⟩

/-- **At `p₀ = [(0, 1, 0)]` the labels are `(1, 0, −1)` and `(1, 0, 1)`.** -/
theorem dsLabel_isoBasePt :
    (((dsLabel 1 (one_pow 2) isoBaseDS : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 0 (-1) ∧
      (((dsLabel (-1) neg_one_sq isoBaseDS : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 0 1 := by
  have hc : ((isoBaseDS : HS 2) : 𝕄) = mink3 0 1 0 := rfl
  rw [coe_dsLabel, coe_dsLabel, hc]
  constructor <;> apply mink3_ext <;> simp [nullDir]

/-- **The inverse at `((1, 0, −1), (1, 0, 1))`**: the cross product is `(0, 2, 0)`. -/
theorem labelPairVec_isoBasePt : labelPairVec (mink3 1 0 (-1)) (mink3 1 0 1) = mink3 0 2 0 := by
  apply mink3_ext <;> simp [labelPairVec]; norm_num

/-- **… and the inverse returns `p₀`.** -/
theorem dsOfPair_isoBasePt :
    dsOfPair 1 (one_pow 2) ⟨dsLabelPair isoBaseDS, dsLabel_ne (one_pow 2) isoBaseDS⟩ = isoBaseDS :=
  dsOfPair_dsLabel (one_pow 2) isoBaseDS

/-- The point `[(3/5, 1, 0)]` of `dS²`, off the base point. -/
def dsPt35 : HS.piece 2 .deSitter :=
  ⟨⟨mink3 (3 / 5) 1 0, mem_sphere_zero_iff_norm.2 (by
    simp [mink3, Prod.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [abs_of_pos])⟩, by
    show 0 < Causal.Flat.minkQ (mink3 (3 / 5) 1 0)
    rw [minkQ_coords]; norm_num⟩

/-- **At `[(3/5, 1, 0)]` the labels are `(1, 3/5, −4/5)` and `(1, 3/5, 4/5)`.** -/
theorem dsLabel_dsPt35 :
    (((dsLabel 1 (one_pow 2) dsPt35 : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 (3 / 5) (-(4 / 5)) ∧
      (((dsLabel (-1) neg_one_sq dsPt35 : HS.piece 2 .bdPlus) : HS 2) : 𝕄) = mink3 1 (3 / 5) (4 / 5) := by
  have hc : ((dsPt35 : HS 2) : 𝕄) = mink3 (3 / 5) 1 0 := rfl
  have hs : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [coe_dsLabel, coe_dsLabel, hc]
  constructor <;> apply mink3_ext <;> simp [nullDir, hs]

/-- **The inverse at `((1, 3/5, −4/5), (1, 3/5, 4/5))` returns `[(3/5, 1, 0)]`**; the cross product
there is `(24/25, 8/5, 0) = (8/5) · (3/5, 1, 0)`. -/
theorem labelPairVec_dsPt35 :
    labelPairVec (mink3 1 (3 / 5) (-(4 / 5))) (mink3 1 (3 / 5) (4 / 5)) = mink3 (24 / 25) (8 / 5) 0 := by
  apply mink3_ext <;> simp [labelPairVec] <;> norm_num

theorem dsOfPair_dsPt35 :
    dsOfPair 1 (one_pow 2) ⟨dsLabelPair dsPt35, dsLabel_ne (one_pow 2) dsPt35⟩ = dsPt35 :=
  dsOfPair_dsLabel (one_pow 2) dsPt35

end GX
