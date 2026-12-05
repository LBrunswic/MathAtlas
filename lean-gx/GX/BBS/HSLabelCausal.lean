import GX.BBS.HSCausal
import GX.BBS.HSPosposLeafReturn

/-!
# The label arc of `dS²` shrinks along causal steps

Research target `T-bbs-ds-label-causal` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N58
§ 3, piece (i) of the causality of T-bbs-pospos-surgery's (d)), BBS § 5: the label pair of l.2106
and the proof of `bbsprop:hyphyp` (l.2134–2141), and `bbsrem:pospos` l.2170–2171 (« which is
therefore causal »), `papers/bbs/legacy/labeled/colI_v1.tex`. No ledger label has this statement
as its whole claim: **no label is marked** (the master records research results). 0 `sorry`,
standard axioms only.

> every leaf of the new foliation $\cF_{2}$ in the new singular surface joins the two boundary
> components of the de Sitter region, which is therefore causal. (l.2170–2171)

N58 § 2 routes this causality through a time function `φ(ũ) − φ(ṽ)` of the two lifted labels;
the piece proved here is that along a future causal step of `dS²` the first lifted label does not
decrease, the second does not increase, and both stay put only at the same point.

## Main declarations

* **The label arc** `GX.dsLabelArc σ = {n ∈ ∂ℍ²₊ | 0 ≤ B(σ̂, n)}`, `σ̂ = dsHat σ` (N58 § 3's
  `A(σ)`); in coordinates `σ = (t, x, y)`, `n = (1, n₀, n₁)`: `t ≤ x n₀ + y n₁`
  (`GX.mem_dsLabelArc_iff`). Both labels lie on it (`GX.dsLabel_mem_dsLabelArc`: `B(σ̂, ι_ε σ) = 0`).
* **(1) It shrinks along causal steps.** `GX.dsLabelArc_subset_of_dsLe`:
  `DSLe σ τ → A(τ) ⊆ A(σ)` (`B(τ̂ − σ̂, n) ≤ 0` for `τ̂ − σ̂` future causal and `n` future null:
  `Causal.Flat.minkB_le_zero_of_isFutureCausal`, the inequality of `GX.dsTime_mono`).
* **(2) It is the closed arc from `ι₁ σ` to `ι₋₁ σ` in the positive sense.**
  `GX.dsLabelArc_eq_image`: if `ι₁ σ = bdPt a`, `ι₋₁ σ = bdPt b`, `a < b < a + 1`, then
  `A(σ) = bdPt '' [a, b]`. The orientation is N58 § 3's prediction (checked, a fact). On the way:
  `σ = (cos π(b − a), cos π(a + b), sin π(a + b))` (`GX.coords_of_dsLabel_eq_bdPt`). Every point
  has such lifts (`GX.exists_dsLabel_lift`), so (2) and (3) speak of every point of `dS²`.
* **(3) Lifted.** `GX.exists_dsLabel_lift_of_dsLe`: under (2)'s hypotheses and `DSLe σ τ` there
  are `a ≤ a′ < b′ ≤ b` with `ι₁ τ = bdPt a′`, `ι₋₁ τ = bdPt b′`, and `a′ = a ∧ b′ = b → σ = τ`
  (`dsLabelHomeo` is injective).
* **Instance.** `GX.dsLabelArc_isoBaseDS_dsPt35`: `DSLe isoBaseDS dsPt35`
  (`GX.dsLe_isoBaseDS_dsPt35`; the `dsHat` difference `(3/4, 1/4, 0)` is future time-like,
  `GX.isFutureTimelike_dsHat_dsPt35_sub`), `A(isoBaseDS) = bdPt '' [−1/4, 1/4]`,
  `A(dsPt35) = bdPt '' [−arccos(3/5)/2π, arccos(3/5)/2π]`, and
  `−1/4 < −arccos(3/5)/2π < arccos(3/5)/2π < 1/4`: both labels move strictly
  (`GX.dsLabel_isoBaseDS_eq_bdPt`, `GX.dsLabel_dsPt35_eq_bdPt`).
* Tool: `GX.cos_le_cos_two_pi_iff_exists_int` (`cos 2πh ≤ cos 2π(φ − m)` iff `φ ∈ [m − h, m + h]`
  modulo `ℤ`, `0 ≤ h ≤ 1/2`).

## Hypothesis checklist

| N58 § 3 / roadmap | here |
|---|---|
| `σ ∈ dS²` | ✓ `σ : HS.piece 2 .deSitter` |
| causal step | ✓ `DSLe σ τ` (causal, not only time-like) |
| `a < b < a + 1` | ✓ as stated; no other hypothesis (every point has such lifts: `exists_dsLabel_lift`) |
| orientation « from `ι₁` to `ι₋₁` positively » | ✓ as predicted, not reversed |

## SCOPE (disclosed)

* **(a) Not here.** The conjugacy `φ` (T-bbs-pospos-conjugacy) and the assembly `ψ` on the
  surgered region `D′` (T-bbs-pospos-causal); the causality of l.2171 itself is not claimed.
* **(b) Sharpness.** One label alone may stay put (along an isotropic leaf the other label is
  fixed: `GX.mem_isoLeaf_iff_dsLabel`), so (3)'s equality clause needs both.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSCausal` (`DSLe`, `dsHat`) and `GX.BBS.HSPosposLeafReturn` (`PosposLeaf.bdPt`, and
through it `GX.BBS.HSLabelPair`); no `Causal.*` import (DEC-33).
-/

noncomputable section

open Set Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open PosposLeaf (bdPt coe_bdPt bdPt_eq_bdPt_iff exists_bdPt_eq eq_of_bdPt_eq)

/-! ## 0. A periodic cosine inequality -/

/-- `cos 2πh ≤ cos 2π(φ − m)` iff `φ` is within `h` of `m` modulo `ℤ`, for `0 ≤ h ≤ 1/2`. -/
theorem cos_le_cos_two_pi_iff_exists_int {φ m h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1 / 2) :
    Real.cos (2 * π * h) ≤ Real.cos (2 * π * (φ - m)) ↔
      ∃ k : ℤ, φ + k ∈ Icc (m - h) (m + h) := by
  have hπ := Real.pi_pos
  constructor
  · intro hc
    refine ⟨-round (φ - m), ?_⟩
    set u := φ - m - (round (φ - m) : ℝ) with hu
    have hu2 : |u| ≤ 1 / 2 := abs_sub_round (φ - m)
    have he : Real.cos (2 * π * (φ - m)) = Real.cos |2 * π * u| := by
      rw [Real.cos_abs, ← Real.cos_sub_int_mul_two_pi (2 * π * (φ - m)) (round (φ - m)), hu]
      ring_nf
    rw [he] at hc
    have hle : |u| ≤ h := by
      by_contra hlt
      push Not at hlt
      have h2 : |2 * π * u| = 2 * π * |u| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * π * h) (y := |2 * π * u|)
        (by positivity) (by rw [h2]; nlinarith) (by rw [h2]; nlinarith)
      linarith
    obtain ⟨hl, hr⟩ := abs_le.1 hle
    push_cast
    constructor <;> linarith
  · rintro ⟨k, hk1, hk2⟩
    have he : Real.cos (2 * π * (φ - m)) = Real.cos |2 * π * (φ + k - m)| := by
      rw [Real.cos_abs, ← Real.cos_sub_int_mul_two_pi (2 * π * (φ + k - m)) k]
      ring_nf
    rw [he]
    have hv : |φ + k - m| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |2 * π * (φ + k - m)| = 2 * π * |φ + k - m| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith) (by rw [h2]; nlinarith)

/-! ## 1. The label arc -/

/-- **The label arc** of `σ ∈ dS²`: the photons `n ∈ ∂ℍ²₊` with `B(σ̂, n) ≥ 0`, `σ̂ = dsHat σ`
the point of the hyperboloid `{Q = 1}` on the ray `σ` (N58 § 3's `A(σ)`). -/
def dsLabelArc (σ : HS.piece 2 .deSitter) : Set (HS.piece 2 .bdPlus) :=
  {n | 0 ≤ Causal.Flat.minkB (dsHat (σ : HS 2)) ((n : HS 2) : 𝕄)}

/-- Membership in the label arc in coordinates: `σ = (t, x, y)` with `x² + y² = 1`,
`n = (1, n₀, n₁)`: `n ∈ A(σ) ↔ t ≤ x n₀ + y n₁`. -/
theorem mem_dsLabelArc_iff (σ : HS.piece 2 .deSitter) (n : HS.piece 2 .bdPlus) :
    n ∈ dsLabelArc σ ↔ ((σ : HS 2) : 𝕄).1 ≤
      ((σ : HS 2) : 𝕄).2 0 * ((n : HS 2) : 𝕄).2 0 +
        ((σ : HS 2) : 𝕄).2 1 * ((n : HS 2) : 𝕄).2 1 := by
  have hQ : 0 < Causal.Flat.minkQ ((σ : HS 2) : 𝕄) := σ.2
  have hc : 0 < (√(Causal.Flat.minkQ ((σ : HS 2) : 𝕄)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hQ)
  have h1 := (bdPlus_coord n.2).1
  have he : Causal.Flat.minkB (dsHat (σ : HS 2)) ((n : HS 2) : 𝕄) =
      (√(Causal.Flat.minkQ ((σ : HS 2) : 𝕄)))⁻¹ * (-((σ : HS 2) : 𝕄).1 +
        (((σ : HS 2) : 𝕄).2 0 * ((n : HS 2) : 𝕄).2 0 +
          ((σ : HS 2) : 𝕄).2 1 * ((n : HS 2) : 𝕄).2 1)) := by
    rw [minkB_coords, dsHat, h1]
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul]
    ring
  change 0 ≤ Causal.Flat.minkB _ _ ↔ _
  rw [he, mul_nonneg_iff_of_pos_left hc]
  constructor <;> intro h <;> linarith

/-- **The two labels lie on the label arc** (on its boundary: `B(σ̂, ι_ε σ) = 0`). -/
theorem dsLabel_mem_dsLabelArc {ε : ℝ} (hε : ε ^ 2 = 1) (σ : HS.piece 2 .deSitter) :
    dsLabel ε hε σ ∈ dsLabelArc σ := by
  rw [mem_dsLabelArc_iff, coe_dsLabel]
  obtain ⟨hx, -⟩ := deSitter_coord σ
  simp only [nullDir, mink3_snd_zero, mink3_snd_one]
  have : ((σ : HS 2) : 𝕄).1 = ((σ : HS 2) : 𝕄).2 0 * (((σ : HS 2) : 𝕄).1 * ((σ : HS 2) : 𝕄).2 0 +
      ε * √(1 - ((σ : HS 2) : 𝕄).1 ^ 2) * ((σ : HS 2) : 𝕄).2 1) +
      ((σ : HS 2) : 𝕄).2 1 * (((σ : HS 2) : 𝕄).1 * ((σ : HS 2) : 𝕄).2 1 -
        ε * √(1 - ((σ : HS 2) : 𝕄).1 ^ 2) * ((σ : HS 2) : 𝕄).2 0) := by
    linear_combination (-((σ : HS 2) : 𝕄).1) * hx
  exact this.le

/-- **(1) Along a causal step of `dS²` the label arc shrinks**: `DSLe σ τ → A(τ) ⊆ A(σ)`. -/
theorem dsLabelArc_subset_of_dsLe {σ τ : HS.piece 2 .deSitter} (h : DSLe σ τ) :
    dsLabelArc τ ⊆ dsLabelArc σ := by
  intro n hn
  obtain ⟨-, -, hv⟩ := h
  have hn' : Causal.Flat.IsFutureCausal (((n : HS 2) : 𝕄)) := by
    obtain ⟨h1, h2⟩ := bdPlus_coord n.2
    refine ⟨by rw [h1]; exact zero_le_one, ?_⟩
    rw [minkQ_coords, h1]; linarith
  have hB := Causal.Flat.minkB_le_zero_of_isFutureCausal hv hn'
  rw [Causal.Flat.minkB_sub_left] at hB
  change 0 ≤ Causal.Flat.minkB _ _
  change 0 ≤ Causal.Flat.minkB _ _ at hn
  linarith

/-- Every photon is `bdPt t` for some `t`. -/
theorem exists_bdPt_eq_self (n : HS.piece 2 .bdPlus) : ∃ t : ℝ, bdPt t = n := by
  obtain ⟨t, ht⟩ := RP1.proj_surjective (rp1ToBdPlus.symm n)
  exact ⟨t, by rw [PosposLeaf.bdPt, ht, Homeomorph.apply_symm_apply]⟩

/-- **The point of `dS²` read off lifted labels**: if `ι₁ σ = bdPt a`, `ι₋₁ σ = bdPt b`,
`a < b < a + 1`, then `σ = (cos π(b − a), cos π(a + b), sin π(a + b))`. -/
theorem coords_of_dsLabel_eq_bdPt {σ : HS.piece 2 .deSitter} {a b : ℝ}
    (ha : dsLabel 1 (one_pow 2) σ = bdPt a) (hb : dsLabel (-1) neg_one_sq σ = bdPt b)
    (hab : a < b) (hba : b < a + 1) :
    ((σ : HS 2) : 𝕄).2 0 = Real.cos (π * (a + b)) ∧ ((σ : HS 2) : 𝕄).2 1 = Real.sin (π * (a + b)) ∧
      ((σ : HS 2) : 𝕄).1 = Real.cos (π * (b - a)) := by
  obtain ⟨hx, ht⟩ := deSitter_coord σ
  have ha' := congrArg (fun n : HS.piece 2 .bdPlus => ((n : HS 2) : 𝕄)) ha
  have hb' := congrArg (fun n : HS.piece 2 .bdPlus => ((n : HS 2) : 𝕄)) hb
  simp only [coe_dsLabel, coe_bdPt] at ha' hb'
  have e1 := congrArg (fun v : 𝕄 => v.2 0) ha'
  have e2 := congrArg (fun v : 𝕄 => v.2 1) ha'
  have e3 := congrArg (fun v : 𝕄 => v.2 0) hb'
  have e4 := congrArg (fun v : 𝕄 => v.2 1) hb'
  simp only [nullDir, mink3_snd_zero, mink3_snd_one] at e1 e2 e3 e4
  set t := ((σ : HS 2) : 𝕄).1
  set x := ((σ : HS 2) : 𝕄).2 0
  set y := ((σ : HS 2) : 𝕄).2 1
  set s := √(1 - t ^ 2) with hs_def
  set M := π * (a + b)
  set H := π * (b - a)
  have hA : 2 * π * a = M - H := by simp only [M, H]; ring
  have hB : 2 * π * b = M + H := by simp only [M, H]; ring
  rw [hA, Real.cos_sub] at e1
  rw [hA, Real.sin_sub] at e2
  rw [hB, Real.cos_add] at e3
  rw [hB, Real.sin_add] at e4
  have hs2 : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hH0 : 0 < Real.sin H :=
    Real.sin_pos_of_pos_of_lt_pi (by simp only [H]; nlinarith [Real.pi_pos])
      (by simp only [H]; nlinarith [Real.pi_pos])
  have f1 : s * y = Real.sin M * Real.sin H := by linear_combination (e1 - e3) / 2
  have f2 : s * x = Real.cos M * Real.sin H := by linear_combination (e4 - e2) / 2
  have f3 : t * x = Real.cos M * Real.cos H := by linear_combination (e1 + e3) / 2
  have f4 : t * y = Real.sin M * Real.cos H := by linear_combination (e2 + e4) / 2
  have hsq : s ^ 2 = Real.sin H ^ 2 := by
    linear_combination (-s ^ 2) * hx + (s * x + Real.cos M * Real.sin H) * f2 +
      (s * y + Real.sin M * Real.sin H) * f1 + Real.sin H ^ 2 * Real.sin_sq_add_cos_sq M
  have hsH : s = Real.sin H := (sq_eq_sq₀ hs0.le hH0.le).1 hsq
  have hx' : x = Real.cos M := by
    apply mul_left_cancel₀ hs0.ne'; rw [f2, hsH]; ring
  have hy' : y = Real.sin M := by
    apply mul_left_cancel₀ hs0.ne'; rw [f1, hsH]; ring
  refine ⟨hx', hy', ?_⟩
  linear_combination (-t) * hx + x * f3 + y * f4 + Real.cos H * Real.cos M * hx' +
    Real.cos H * Real.sin M * hy' + Real.cos H * Real.sin_sq_add_cos_sq M

/-- **(2) The label arc is the closed arc from `ι₁ σ` to `ι₋₁ σ` in the positive sense**: if
`ι₁ σ = bdPt a`, `ι₋₁ σ = bdPt b` and `a < b < a + 1`, then `A(σ) = bdPt '' [a, b]`. -/
theorem dsLabelArc_eq_image {σ : HS.piece 2 .deSitter} {a b : ℝ}
    (ha : dsLabel 1 (one_pow 2) σ = bdPt a) (hb : dsLabel (-1) neg_one_sq σ = bdPt b)
    (hab : a < b) (hba : b < a + 1) : dsLabelArc σ = bdPt '' Icc a b := by
  obtain ⟨hx, hy, ht⟩ := coords_of_dsLabel_eq_bdPt ha hb hab hba
  ext n
  obtain ⟨φ, rfl⟩ := exists_bdPt_eq_self n
  rw [mem_dsLabelArc_iff, coe_bdPt, hx, hy, ht]
  simp only [mink3_snd_zero, mink3_snd_one]
  have e1 : Real.cos (π * (a + b)) * Real.cos (2 * π * φ) +
      Real.sin (π * (a + b)) * Real.sin (2 * π * φ) = Real.cos (2 * π * (φ - (a + b) / 2)) := by
    rw [show 2 * π * (φ - (a + b) / 2) = 2 * π * φ - π * (a + b) by ring, Real.cos_sub]; ring
  have e2 : π * (b - a) = 2 * π * ((b - a) / 2) := by ring
  rw [e1, e2, cos_le_cos_two_pi_iff_exists_int (by linarith) (by linarith)]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨φ + k, ?_, bdPt_eq_bdPt_iff.2 ⟨k, rfl⟩⟩
    have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
    have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
    rwa [h1, h2] at hk
  · rintro ⟨ψ, hψ, he⟩
    obtain ⟨k, hk⟩ := bdPt_eq_bdPt_iff.1 he
    refine ⟨k, ?_⟩
    have h1 : (a + b) / 2 - (b - a) / 2 = a := by ring
    have h2 : (a + b) / 2 + (b - a) / 2 = b := by ring
    rw [h1, h2, ← hk]
    exact hψ

/-- **(3) Lifted: along a causal step `ι₁` moves forward and `ι₋₁` backward**, inside the arc of
`σ`; both stay put only if `σ = τ`. -/
theorem exists_dsLabel_lift_of_dsLe {σ τ : HS.piece 2 .deSitter} {a b : ℝ}
    (ha : dsLabel 1 (one_pow 2) σ = bdPt a) (hb : dsLabel (-1) neg_one_sq σ = bdPt b)
    (hab : a < b) (hba : b < a + 1) (h : DSLe σ τ) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ dsLabel 1 (one_pow 2) τ = bdPt a' ∧
      dsLabel (-1) neg_one_sq τ = bdPt b' ∧ (a' = a ∧ b' = b → σ = τ) := by
  have hsub := dsLabelArc_subset_of_dsLe h
  have hA := dsLabelArc_eq_image ha hb hab hba
  obtain ⟨a', ha'I, ha'⟩ : dsLabel 1 (one_pow 2) τ ∈ bdPt '' Icc a b :=
    hA ▸ hsub (dsLabel_mem_dsLabelArc (one_pow 2) τ)
  have hne : dsLabel (-1) neg_one_sq τ ≠ bdPt a' := by
    rw [ha']; exact (dsLabel_ne (one_pow 2) τ).symm
  obtain ⟨b', hb'I, hb'⟩ := exists_bdPt_eq hne
  have hB := dsLabelArc_eq_image ha'.symm hb'.symm hb'I.1 hb'I.2
  have hb'b : b' ≤ b := by
    by_contra hlt
    push Not at hlt
    set c := (b + min b' (a + 1)) / 2 with hc
    have hm1 : b < min b' (a + 1) := lt_min hlt hba
    have hc1 : b < c := by linarith
    have hc2 : c < b' := by linarith [min_le_left b' (a + 1)]
    have hc3 : c < a + 1 := by linarith [min_le_right b' (a + 1)]
    have hmem : bdPt c ∈ dsLabelArc τ := hB ▸ ⟨c, ⟨by linarith [ha'I.2], hc2.le⟩, rfl⟩
    obtain ⟨ψ, hψ, he⟩ : bdPt c ∈ bdPt '' Icc a b := hA ▸ hsub hmem
    have := eq_of_bdPt_eq he.symm (by linarith [hψ.2]) (by linarith [hψ.1])
    linarith [hψ.2]
  refine ⟨a', b', ha'I.1, hb'I.1, hb'b, ha'.symm, hb'.symm, ?_⟩
  rintro ⟨rfl, rfl⟩
  apply dsLabelHomeo.injective
  apply Subtype.ext
  change dsLabelPair σ = dsLabelPair τ
  exact Prod.ext (ha.trans ha') (hb.trans hb')

/-- The general position: every `σ ∈ dS²` has lifted labels `a < b < a + 1`, so (2) and (3)
apply to every point of `dS²`. -/
theorem exists_dsLabel_lift (σ : HS.piece 2 .deSitter) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ dsLabel 1 (one_pow 2) σ = bdPt a ∧
      dsLabel (-1) neg_one_sq σ = bdPt b := by
  obtain ⟨a, ha⟩ := exists_bdPt_eq_self (dsLabel 1 (one_pow 2) σ)
  have hne : dsLabel (-1) neg_one_sq σ ≠ bdPt a := by
    rw [ha]; exact (dsLabel_ne (one_pow 2) σ).symm
  obtain ⟨b, hbI, hb⟩ := exists_bdPt_eq hne
  exact ⟨a, b, hbI.1, hbI.2, ha.symm, hb.symm⟩

/-! ## 2. The instance: `isoBaseDS ≤ dsPt35` -/

theorem dsHat_isoBaseDS : dsHat (isoBaseDS : HS 2) = mink3 0 1 0 := by
  have hc : ((isoBaseDS : HS 2) : 𝕄) = mink3 0 1 0 := rfl
  have hq : Causal.Flat.minkQ (mink3 0 1 0) = 1 := by rw [minkQ_coords]; simp
  rw [dsHat, hc, hq, Real.sqrt_one, inv_one, one_smul]

theorem dsHat_dsPt35 : dsHat (dsPt35 : HS 2) = mink3 (3 / 4) (5 / 4) 0 := by
  have hc : ((dsPt35 : HS 2) : 𝕄) = mink3 (3 / 5) 1 0 := rfl
  have hq : Causal.Flat.minkQ (mink3 (3 / 5) 1 0) = (4 / 5) ^ 2 := by
    rw [minkQ_coords]; simp; norm_num
  rw [dsHat, hc, hq, Real.sqrt_sq (by norm_num)]
  apply mink3_ext <;> norm_num [mink3]

/-- The `dsHat` difference from `isoBaseDS` to `dsPt35`, `(3/4, 1/4, 0)`, is future time-like. -/
theorem isFutureTimelike_dsHat_dsPt35_sub :
    Causal.Flat.IsFutureTimelike (dsHat (dsPt35 : HS 2) - dsHat (isoBaseDS : HS 2)) := by
  rw [dsHat_isoBaseDS, dsHat_dsPt35]
  constructor
  · norm_num [mink3]
  · rw [minkQ_coords]; norm_num [mink3]

/-- **`DSLe isoBaseDS dsPt35`**: `dsHat` difference `(3/4, 1/4, 0)`, future time-like. -/
theorem dsLe_isoBaseDS_dsPt35 : DSLe isoBaseDS dsPt35 :=
  ⟨isoBaseDS.2, dsPt35.2, isFutureTimelike_dsHat_dsPt35_sub.1.le,
    isFutureTimelike_dsHat_dsPt35_sub.2.le⟩

theorem bdPt_eq_of_coe_eq {n : HS.piece 2 .bdPlus} {t : ℝ}
    (h : ((n : HS 2) : 𝕄) = mink3 1 (Real.cos (2 * π * t)) (Real.sin (2 * π * t))) :
    bdPt t = n := by
  apply Subtype.ext; apply Subtype.ext
  rw [coe_bdPt, h]

theorem dsLabel_isoBaseDS_eq_bdPt :
    dsLabel 1 (one_pow 2) isoBaseDS = bdPt (-1 / 4) ∧
      dsLabel (-1) neg_one_sq isoBaseDS = bdPt (1 / 4) := by
  obtain ⟨h1, h2⟩ := dsLabel_isoBasePt
  refine ⟨(bdPt_eq_of_coe_eq ?_).symm, (bdPt_eq_of_coe_eq ?_).symm⟩
  · rw [h1, show 2 * π * (-1 / 4) = -(π / 2) by ring, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  · rw [h2, show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem dsLabel_dsPt35_eq_bdPt :
    dsLabel 1 (one_pow 2) dsPt35 = bdPt (-(Real.arccos (3 / 5)) / (2 * π)) ∧
      dsLabel (-1) neg_one_sq dsPt35 = bdPt (Real.arccos (3 / 5) / (2 * π)) := by
  obtain ⟨h1, h2⟩ := dsLabel_dsPt35
  have hs : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)
  have hπ : (2 * π) ≠ 0 := by positivity
  refine ⟨(bdPt_eq_of_coe_eq ?_).symm, (bdPt_eq_of_coe_eq ?_).symm⟩
  · rw [h1, show 2 * π * (-(Real.arccos (3 / 5)) / (2 * π)) = -Real.arccos (3 / 5) by
      field_simp, Real.cos_neg, Real.sin_neg, hs, hc]
  · rw [h2, show 2 * π * (Real.arccos (3 / 5) / (2 * π)) = Real.arccos (3 / 5) by
      field_simp, hs, hc]

/-- **The instance of (1)–(3)**: from `isoBaseDS` to `dsPt35` both labels move strictly,
`−1/4 < −arccos(3/5)/2π < arccos(3/5)/2π < 1/4`, and the arcs are
`bdPt '' [−1/4, 1/4] ⊋ bdPt '' [−arccos(3/5)/2π, arccos(3/5)/2π]`. -/
theorem dsLabelArc_isoBaseDS_dsPt35 :
    DSLe isoBaseDS dsPt35 ∧
      dsLabelArc isoBaseDS = bdPt '' Icc (-1 / 4) (1 / 4) ∧
      dsLabelArc dsPt35 = bdPt '' Icc (-(Real.arccos (3 / 5)) / (2 * π))
        (Real.arccos (3 / 5) / (2 * π)) ∧
      (-1 / 4 : ℝ) < -(Real.arccos (3 / 5)) / (2 * π) ∧
      -(Real.arccos (3 / 5)) / (2 * π) < Real.arccos (3 / 5) / (2 * π) ∧
      Real.arccos (3 / 5) / (2 * π) < 1 / 4 := by
  have hpos : 0 < Real.arccos (3 / 5) := Real.arccos_pos.2 (by norm_num)
  have hlt : Real.arccos (3 / 5) < π / 2 := Real.arccos_lt_pi_div_two.2 (by norm_num)
  have hπ : 0 < 2 * π := by positivity
  have hq : Real.arccos (3 / 5) / (2 * π) < 1 / 4 := by
    rw [div_lt_iff₀ hπ]; linarith
  have hq0 : 0 < Real.arccos (3 / 5) / (2 * π) := div_pos hpos hπ
  have hneg : -(Real.arccos (3 / 5)) / (2 * π) = -(Real.arccos (3 / 5) / (2 * π)) := neg_div _ _
  obtain ⟨i1, i2⟩ := dsLabel_isoBaseDS_eq_bdPt
  obtain ⟨d1, d2⟩ := dsLabel_dsPt35_eq_bdPt
  refine ⟨dsLe_isoBaseDS_dsPt35, dsLabelArc_eq_image i1 i2 (by norm_num) (by norm_num),
    dsLabelArc_eq_image d1 d2 (by rw [hneg]; linarith) (by rw [hneg]; linarith), ?_, ?_, hq⟩
  · rw [hneg]; linarith
  · rw [hneg]; linarith

end GX
