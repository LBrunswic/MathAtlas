import GX.BBS.HSPosposLeafEnds

/-!
# The pospos surgery for `λ < −tanh(ζ/4)`: every future `1`-leaf through the cut leaf comes, after finitely many backward returns, from a photon of `regPiece .bdMinus` or has the end `u₀` of the exit arc as its last backward twisted label

Research target `T-bbs-pospos-leaf-past` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N61 § 1, which corrects the exit condition of N60 § 3): the past half, on the cut leaf, of the
sentence of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171), read on DEC-296's
surgered surface (`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU = [1 : 0]`, `P = PosposGlue.parab λ`).
The future half is `GX.BBS.HSPosposLeafEnds`. **No label is marked**: `bbsrem:pospos` claims more
(every leaf, the two boundary components, the causality, the necessity of positivity in
`bbsprop:hyphyp`), and which sign of `λ` is the printed « negative way » (l.2169) is not decided
here. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

Namespace `PosposLeafPast`. `B = B_ζ = HS.boost 1 ζ`, `F₀ = F u₀`, `ℓpt w` is the point of the cut
leaf with `ι₋₁ = w` read in the surgered surface, `C = frameC`, and `v_{-n} = (P⁻¹ B)ⁿ v` is
`backSeq ζ P v n`.

* **(1) The iterated backward return** (any `u₀` over `I`, any `P` fixing it):
  `iterate_leafReturn_back`: if `B v_{-k}` is off the exit arc for every `k < n`, then `v_{-n} ≠ u₀`
  and `ℓpt v_{-n} →⁺ ℓpt v`. Each step is `GX.PosposLeaf.leafReturn` at `v_{-(k+1)}`, whose twisted
  label is `P v_{-(k+1)} = B v_{-k}`.
* **(2) The exit condition in the frame of `GX.Pospos`**: `boost_mem_exitArc_iff`:
  `B u ∈ exitArc ζ baseU ↔ C u ∈ E ζ 1`, at the label `u` itself, for every `ζ`; and
  `frameC_backSeq`: `C v_{-n} = (R_{−λ})ⁿ C v` (one step: `frameC_backStep`).
* **(3) Destruction, backwards** (`λ < −tanh(ζ/4)`): `exists_first_exit_back`: for **every** `v`, a
  first `n` with `B v_{-n}` on the exit arc (`n = 0` when `C v ∈ E ζ 1`, else the `R` clause of
  `GX.Pospos.destruction_sharp` at `−λ`, `z₀ = 1`).
* **(4) The past photon** (any `u₀`, `P`): `photon_start`: for `w ≠ u₀` with `B w` on the exit arc
  and `B w ≠ u₀`, the photon `q = ι₁ (π (−B w))` (`GX.PosposLeafEnds.bandMap_bandPt_eq`) lies in
  `(surgered).regPiece .bdMinus`, and there is a ray `c : ]a, b] → surgered` with `c t →⁺ ℓpt w`,
  `c t ∈ range ι₁` (so off the cut leaf: `GX.PosposLeaf.ι₂_ℓV_notMem_range_ι₁`), `c t →⁺ c t′` for
  `t ≤ t′`, and `c t → q` as `t → a⁺`. `photon_start_mem_closure`: every neighbourhood of `q`
  contains a `p` with `p →⁺ ℓpt w`.
  Steps: `pairVec_sub_one` and `tendsto_pairVec_sub_one` (`GX.PosposLeafEnds.pairVec α t` equals
  `−bdPt α` at `t = α − 1`: the inverse of the label pair extends continuously to the diagonal from
  above, with value the opposite photon), `inBand_neg` (`X` and `F` agree at `x` and `−x`),
  `GX.PosposLeafEnds.rel_band_leaf` on the leaf over `bdPt (α + 1) = bdPt α = B w`, and
  `band_to_leaf` (from the band into `V₋` and on to the cut leaf, the third arc of `leafReturn`).
* **(5) Assembly**: `leafEnds_past` (`λ < −tanh(ζ/4)`, every `v ≠ u₀`): the first `n` with
  `B v_{-n}` on the exit arc, `ℓpt v_{-n} →⁺ ℓpt v`, and either `B v_{-n} = u₀` or the increasing ray
  of (4), with `c t →⁺ ℓpt v`, from the photon `q = ι₁ (π (−B v_{-n})) ∈ regPiece .bdMinus`.
  `leafEnds_both`: its conjunction with `GX.PosposLeafEnds.leafEnds_future`. In the future conjunct
  the ray is **not** stated to be increasing (`leafEnds_future` does not state it;
  `GX.PosposLeafEnds.photon_end` does).
* **Instance** `leafStart_one_instance` (`ζ = 1`, `λ = −1 < −tanh(1/4)`, `v = [1 : −1]`): `B₁ v` is
  off the exit arc, `v₋₁ = [3 : −1]`, `B₁ v₋₁` is on it and `B₁ v₋₁ ≠ u₀`, `ℓpt v₋₁ →⁺ ℓpt v`. So the
  first backward exit is `n = 1`, one real backward return, and `q = ι₁ (π (−B₁ [3 : −1]))` is in
  `regPiece .bdMinus`, with the increasing ray to `ℓpt v`. The labels in the frame are
  `C v = ∞` (`frameC_vPast`) and `C [3 : −1] = pt 2` (`frameC_smul_three_neg_one`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-leaf-past) | here |
|---|---|
| (1) any `u₀` over `X > 0`, any `P` fixing it; `B v_{-k} ∉ exitArc` for `k < n` ⇒ `v_{-n} ≠ u₀`, `ℓpt v_{-n} →⁺ ℓpt v` | ✓ `iterate_leafReturn_back` (`v ≠ u₀` is needed for `ℓpt v` to exist) |
| (2) `B u ∈ exitArc ζ baseU ↔ C u ∈ E ζ 1`; `C v_{-n} = R ζ 1 (−λ)ⁿ C v` | ✓ `boost_mem_exitArc_iff`, `frameC_backSeq` |
| (3) `λ < −tanh(ζ/4)`, every `v`: a first `n` with `B v_{-n} ∈ exitArc ζ baseU` | ✓ `exists_first_exit_back` |
| (4) `w ≠ u₀`, `B w ∈ exitArc ζ u₀`, `B w ≠ u₀` ⇒ `q ∈ regPiece .bdMinus` and the ray on `Ioc a b` with its four clauses | ✓ `photon_start`; the other end `B u₀` is excluded by `w ≠ u₀` (`boost_smul_ne`) |
| (5) `leafEnds_past`, `leafEnds_both` | ✓ both; the monotone clause of the ray is carried in the past half |
| instance `ζ = 1`, `λ = −1`, `v = [1 : −1]`, first `n = 1`, photon in `regPiece .bdMinus` | ✓ `leafStart_one_instance` |
| state in `λ`, do not decide the sign of l.2169 | ✓ not decided |

## SCOPE (disclosed)

* **(a) Leaves through the cut leaf only.** Every statement is about the future `1`-isotropic leaf
  through a point `ℓpt v` of the cut leaf. « Every leaf » (l.2170) also needs that each leaf of the
  de Sitter region meets the cut leaf (T-bbs-pospos-leaf-cover); it is not proved here.
* **(b) Readings.** As `GX.BBS.HSPosposLeafEnds` SCOPE (a): the leaves of `𝓕₂` are the future
  `1`-isotropic leaves, and « the future leaf from `x` reaches `y` » is `IsoFutLeafRel 1 x y`. That
  the leaf meets the cut leaf nowhere between two consecutive returns, and that the maximal leaf
  through `ℓpt v` consists of this chain only, are not stated.
* **(c) The end.** `q` is a limit of the leaf towards the past; that `q` is not on the leaf, and that
  the leaf has no other accumulation point than its two ends, are not stated here
  (`GX.PosposLeafClosure.leaf_closure`). When `B v_{-n} = u₀` nothing is said
  beyond that equality (the end at an apex of the completed surface is not treated).
* **(d) Not here.** « joins the two boundary components » as printed (the boundary circles of the
  region are not identified: the ends are photons of `regPiece .bdMinus` and `regPiece .bdPlus`), the
  doubly surgered surface, the causality.
* **(e) Not decided.** Which sign of `λ` is the printed « negative way » (l.2169).
* **(f) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Nat.find`,
`intermediate_value_Ioo`, `Real.exp_one_gt_d9`; builds on the strict `GX.BBS.HSPosposLeafEnds` (and
through it `GX.BBS.HSPosposSurvival`, `GX.BBS.HSPosposLeafReturn`, `GX.BBS.HSPosposGlue`,
`GX.BBS.PosposThreshold`, `GX.BBS.HSTorusModel`, `GX.BBS.PhotonCircles`); lean-causal's
`Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposLeafPast

open PosposGlue PosposLeaf PosposCausal PosposSurvival PosposLeafEnds

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

/-! ## 1. The iterated backward return -/

/-- **The labels of the iterated backward return**: `(P⁻¹ B_ζ)ⁿ v`. -/
def backSeq (ζ : ℝ) (P : Causal.Flat.lorentz 2) (v : HS.piece 2 .bdPlus) (n : ℕ) :
    HS.piece 2 .bdPlus :=
  (P⁻¹ * HS.boost (1 : Fin 2) ζ) ^ n • v

theorem backSeq_zero (v : HS.piece 2 .bdPlus) : backSeq ζ P v 0 = v := by
  simp [backSeq]

theorem backSeq_succ (v : HS.piece 2 .bdPlus) (n : ℕ) :
    backSeq ζ P v (n + 1) = P⁻¹ • HS.boost (1 : Fin 2) ζ • backSeq ζ P v n := by
  rw [backSeq, backSeq, pow_succ', mul_smul, mul_smul]

/-- `u₀` is an end of the exit arc. -/
theorem u₀_mem_exitArc (hζ : 0 ≤ ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    (u₀ : HS 2) ∈ exitArc ζ u₀ :=
  ⟨bdPlus_mem_closedDS _, hu₀, le_rfl, by linarith⟩

/-- **(1) The iterated backward return**: while `B_ζ` of the backward labels stays off the exit
arc, the future `1`-leaf of the surgered surface from `ℓpt` of the `n`-th backward label reaches
`ℓpt v`. -/
theorem iterate_leafReturn_back (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) (n : ℕ)
    (hex : ∀ k < n, ((HS.boost (1 : Fin 2) ζ • backSeq ζ P v k : HS.piece 2 .bdPlus) : HS 2) ∉
      exitArc ζ u₀) :
    ∃ hn : backSeq ζ P v n ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hn))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) := by
  induction n with
  | zero =>
    refine ⟨by rw [backSeq_zero]; exact hv, ?_⟩
    rw [ℓV_congr hζ hu₀ hP (backSeq_zero (ζ := ζ) (P := P) v) _ hv]
    exact cutLeaf_rel_refl hζ hu₀ hP hv
  | succ n ih =>
    obtain ⟨hn, hrel⟩ := ih fun k hk => hex k (Nat.lt_succ_of_lt hk)
    have hexn := hex n (Nat.lt_succ_self n)
    have hPx : P • backSeq ζ P v (n + 1) = HS.boost (1 : Fin 2) ζ • backSeq ζ P v n := by
      rw [backSeq_succ, smul_inv_smul]
    have hx : backSeq ζ P v (n + 1) ≠ u₀ := fun h => hexn (by
      rw [← hPx, h, show P • u₀ = u₀ from Subtype.ext hP]
      exact u₀_mem_exitArc hζ.le hu₀)
    have hexit : ((P • backSeq ζ P v (n + 1) : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀ := by
      rw [hPx]; exact hexn
    have A := leafReturn hζ hu₀ hP hx hexit
    rw [ℓV_congr hζ hu₀ hP (show (HS.boost (1 : Fin 2) ζ)⁻¹ • P • backSeq ζ P v (n + 1) =
      backSeq ζ P v n by rw [hPx, inv_smul_smul]) _ hn] at A
    exact ⟨hx, SingularHSStructure.isoFutLeafRel_trans A hrel⟩

/-! ## 2. The exit condition in the frame, and the first backward exit -/

/-- One backward step in the frame of `GX.Pospos` is `R_{−λ}`. -/
theorem frameC_backStep (ζ l : ℝ) (u : HS.piece 2 .bdPlus) :
    frameC • rp1ToBdPlus.symm ((PosposGlue.parab l)⁻¹ • HS.boost (1 : Fin 2) ζ • u) =
      Pospos.R ζ 1 (-l) • frameC • rp1ToBdPlus.symm u := by
  have h := frameC_labelSeq ζ l ((PosposGlue.parab l)⁻¹ • HS.boost (1 : Fin 2) ζ • u) 1
  rw [labelSeq_succ, labelSeq_zero, smul_inv_smul, inv_smul_smul, pow_one] at h
  rw [h, smul_inv_smul]

/-- **(2) The exit condition, at the label itself**: `B_ζ u` lies on the exit arc iff
`C u ∈ E ζ 1 = pt '' [1, e^ζ]`. -/
theorem boost_mem_exitArc_iff (ζ : ℝ) (u : HS.piece 2 .bdPlus) :
    ((HS.boost (1 : Fin 2) ζ • u : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU ↔
      frameC • rp1ToBdPlus.symm u ∈ Pospos.E ζ 1 := by
  have h := mem_exitArc_parab_iff ζ 0 ((PosposGlue.parab 0)⁻¹ • HS.boost (1 : Fin 2) ζ • u)
  rwa [smul_inv_smul, frameC_backStep, inv_smul_smul] at h

/-- **(2) The frame labels of the backward return**: `C (P_λ⁻¹ B_ζ)ⁿ v = (R_{−λ})ⁿ C v`. -/
theorem frameC_backSeq (ζ l : ℝ) (v : HS.piece 2 .bdPlus) (n : ℕ) :
    frameC • rp1ToBdPlus.symm (backSeq ζ (PosposGlue.parab l) v n) =
      (Pospos.R ζ 1 (-l) ^ n) • frameC • rp1ToBdPlus.symm v := by
  induction n with
  | zero => rw [backSeq_zero, pow_zero, one_smul]
  | succ n ih => rw [backSeq_succ, frameC_backStep, ih, pow_succ', mul_smul]

/-- **(3) Destruction, backwards**: for `λ < −tanh(ζ/4)` and every `v`, a first `n` for which `B_ζ`
of the `n`-th backward label lies on the exit arc. -/
theorem exists_first_exit_back (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4))
    (v : HS.piece 2 .bdPlus) :
    ∃ n : ℕ, (∀ k < n, ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n : HS.piece 2 .bdPlus) :
        HS 2) ∈ exitArc ζ baseU := by
  have hk : ∃ k, ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v k :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU := by
    simp only [boost_mem_exitArc_iff, frameC_backSeq]
    by_cases h0 : frameC • rp1ToBdPlus.symm v ∈ Pospos.E ζ 1
    · exact ⟨0, by rwa [pow_zero, one_smul]⟩
    · obtain ⟨m, -, hm⟩ :=
        (Pospos.destruction_sharp hζ one_pos (show Real.tanh (ζ / 4) < -l * 1 by linarith) _ h0).1
      exact ⟨m, hm⟩
  classical
  exact ⟨Nat.find hk, fun k hk' => Nat.find_min hk hk', Nat.find_spec hk⟩

/-! ## 3. The past photon -/

/-- `pairVec α` at the lower end of `]α − 1, α[` is `−bdPt α`. -/
theorem pairVec_sub_one (α : ℝ) :
    pairVec α (α - 1) = ((-((bdPt α : HS.piece 2 .bdPlus) : HS 2) : HS 2) : 𝕄) := by
  rw [coe_neg_sphere, coe_bdPt, pairVec,
    show Real.pi * (α - (α - 1)) = Real.pi by ring,
    show Real.pi * (α + (α - 1)) = 2 * Real.pi * α - Real.pi by ring,
    Real.cos_pi, Real.cos_sub_pi, Real.sin_sub_pi]
  apply mink3_ext <;> simp [mink3]

/-- **The label pair at the lower end**: the point of `dS²` with labels `bdPt t`, `bdPt α` tends to
the photon `−bdPt α` of `∂ℍ²₋` as `t` decreases to `α − 1`. -/
theorem tendsto_pairVec_sub_one (α : ℝ) :
    Tendsto (fun t => rayNormalize (HS.pole 2) (pairVec α t)) (𝓝 (α - 1))
      (𝓝 (-((bdPt α : HS.piece 2 .bdPlus) : HS 2))) := by
  have hc : Continuous (pairVec α) := by
    unfold pairVec
    exact continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop)
  have e : rayNormalize (HS.pole 2) (pairVec α (α - 1)) =
      -((bdPt α : HS.piece 2 .bdPlus) : HS 2) := by
    rw [pairVec_sub_one, rayNormalize_raySphere]
  rw [← e]
  exact (continuousAt_rayNormalize _ (pairVec_ne_zero α (α - 1))).tendsto.comp
    (hc.tendsto (α - 1))

/-- `−x` is over the band when the photon `x` of `∂ℍ²₊` is. -/
theorem inBand_neg {x : HS.piece 2 .bdPlus} (h : InBand ζ u₀ (x : HS 2)) :
    InBand ζ u₀ (-(x : HS 2)) := by
  have hm : -(x : HS 2) ∈ HS.piece 2 .bdMinus := HS.neg_mem_bdMinus_iff.2 x.2
  have hc : -(x : HS 2) ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inr hm))
  have hi : ((iota 1 (one_pow 2) ⟨-(x : HS 2), hc⟩ : HS.piece 2 .bdPlus) : HS 2) = x := by
    rw [iota_of_mem_bdMinus (one_pow 2) (σ := ⟨-(x : HS 2), hc⟩) hm, neg_neg]
  have hX := hsTorusX_iota hc
  have hF := hsTorusF_iota hc
  rw [hi] at hX hF
  have h0 := (mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS x)).1 h.1
  refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS hc).2 (by rw [← hX]; exact h0), ?_, ?_⟩ <;>
    rw [hF]
  · exact h.2.1
  · exact h.2.2

/-- **From the band to the cut leaf** (the third arc of `GX.PosposLeaf.leafReturn`): on the leaf
over `bdPt β` with `B_ζ⁻¹ (bdPt β) = w ≠ u₀`, `β − 1` in the window, the point with moving label
`bdPt tb`, `F₀ + ζ < angF tb < F₀ + 2ζ`, `β − 1 < tb`, precedes `ℓpt w`. -/
theorem band_to_leaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀) {β tb : ℝ} (hβw : β - 1 ∈ Win)
    (hβ : HS.boost (1 : Fin 2) ζ • w = bdPt β) (htbw : tb ∈ Win) (hβb : tb ∈ Ioo (β - 1) β)
    (htb1 : hsTorusF (u₀ : HS 2) + ζ < angF tb) (htb2 : angF tb < hsTorusF (u₀ : HS 2) + 2 * ζ)
    (h : InBand ζ u₀ (pairPt (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb) : HS 2)) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1 (bandMap hζ hu₀ hP (bandPt h))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw)) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  set B := HS.boost (1 : Fin 2) ζ with hBdef
  have hmono := strictMonoOn_angF
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  -- `w` lies over the window, at `tw`, with `F (B w) = F w + 2ζ`
  have hβ1 : bdPt (β - 1) = bdPt β := bdPt_eq_bdPt_iff.2 ⟨-1, by push_cast; ring⟩
  have hwβ : w = B⁻¹ • bdPt β := by rw [← hβ, inv_smul_smul]
  obtain ⟨hXβ, hFβ⟩ := window_bdPt hβw
  rw [hβ1] at hXβ hFβ
  have hβc := bdPlus_mem_closedDS (bdPt β)
  have hwX : 0 < hsTorusX (w : HS 2) := by
    rw [hwβ, coe_smul_piece, hBdef, boost_inv]
    obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (-ζ) hβc
    rw [hcX]; exact mul_pos hc hXβ
  have hwF : hsTorusF (w : HS 2) = angF (β - 1) - 2 * ζ := by
    rw [hwβ, coe_smul_piece, hBdef, boost_inv,
      hsTorusF_boost _ ((mem_hsTorusOmega_iff_of_mem_closedDS hβc).2 hXβ.ne'), hFβ]
    ring
  obtain ⟨tw, htww, htwu⟩ := PosposLeaf.exists_window hwX
  have hFw : angF tw = angF (β - 1) - 2 * ζ := by rw [← hwF, ← htwu, (window_bdPt htww).2]
  have hγu : bdPt (tw + 1) = w := by
    rw [← htwu]; exact bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
  set γ := tw + 1 with hγdef
  -- back to the strip: `ρ = B⁻¹ τb ∈ V₋`, and `π τb = π ρ`
  set τb := pairPt (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb) with hτbdef
  have hτb := window_pairPt htbw (bdPt β) (bdPt_ne_of_mem hβb)
  have hτbc := mem_closedDS_of_mem_deSitter τb.2
  have hτbΩ : (τb : HS 2) ∈ hsTorusOmega :=
    (mem_hsTorusOmega_iff_of_mem_closedDS hτbc).2 hτb.1.ne'
  set ρ := B⁻¹ • τb with hρdef
  have hρF : hsTorusF (ρ : HS 2) = angF tb - 2 * ζ := by
    rw [hρdef, coe_smul_piece, hBdef, boost_inv, hsTorusF_boost _ hτbΩ, hτb.2]; ring
  have hρX : 0 < hsTorusX (ρ : HS 2) := by
    rw [hρdef, coe_smul_piece, hBdef, boost_inv]
    obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (-ζ) hτbc
    rw [hcX]; exact mul_pos hc hτb.1
  have hρV : (ρ : HS 2) ∈ VMinus ζ u₀ :=
    ⟨ρ.2, hρX, by show F₀ - ζ < _; rw [hρF]; linarith, by show _ < F₀; rw [hρF]; linarith⟩
  have E4 : bandMap hζ hu₀ hP (bandPt h) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨(ρ : HS 2), Or.inl (Or.inl hρV)⟩ := by
    have h' := Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hu₀ (P := P)) (j₂ := j₂ hζ hu₀ hP)
      (⟨(ρ : HS 2), Or.inl hρV⟩ : W ζ u₀ P)
    refine Eq.trans ?_ h'
    refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    rw [j₁_of_VMinus hζ hu₀ (w := ⟨(ρ : HS 2), Or.inl hρV⟩) hρV]
    have e : (bandPt h : HSTorus ζ) =
        (Multiplicative.ofAdd (1 : ℤ)) • HSTorus.mk ζ (ρ : HS 2) (strip_subset_omega _ _ hρV) := by
      apply HSTorus.ext
      rw [HSTorus.val_smul]
      show (τb : HS 2) =
        HS.boost (1 : Fin 2) ((Multiplicative.ofAdd (1 : ℤ)).toAdd * ζ) • (ρ : HS 2)
      rw [toAdd_ofAdd, Int.cast_one, one_mul, hρdef, coe_smul_piece, hBdef, smul_inv_smul]
    show orbitMk (Multiplicative ℤ) (bandPt h : HSTorus ζ) = _
    rw [e, orbitMk_smul]
  -- the arc from `tc` to `t₀` on the leaf over `w = bdPt γ`, in `V`
  have hρpair := smul_pairPt B⁻¹ (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb)
  have hXc : 0 < hsTorusX ((B⁻¹ • bdPt tb : HS.piece 2 .bdPlus) : HS 2) := by
    have e : hsTorusX (ρ : HS 2) = hsTorusX ((B⁻¹ • bdPt tb : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hρdef, hρpair, hsTorusX_pairPt]
    rw [← e]; exact hρX
  obtain ⟨tc, htcw, htcu⟩ := PosposLeaf.exists_window hXc
  have hβγ : B⁻¹ • bdPt β = bdPt γ := by rw [hγu, ← hwβ]
  have hne3 : bdPt tc ≠ bdPt γ := by
    rw [htcu, ← hβγ]; exact fun e => bdPt_ne_of_mem hβb (smul_left_cancel _ e)
  have hρ' : ρ = pairPt (bdPt tc) (bdPt γ) hne3 := by
    rw [hρdef, hρpair]; exact pairPt_congr _ htcu.symm hβγ
  have hFc : angF tc = angF tb - 2 * ζ := by
    rw [← hρF, hρ', (window_pairPt htcw _ hne3).2]
  have htc0 : tc < t₀ := (hmono.lt_iff_lt htcw ht₀).1 (by rw [hFc, hF₀]; linarith)
  have htwc : tw < tc := (hmono.lt_iff_lt htww htcw).1 (by
    rw [hFc, hFw]; linarith [hmono hβw htbw hβb.1])
  have hγc : tc ∈ Ioo (γ - 1) γ := ⟨by linarith, by linarith [htcw.2, htww.1]⟩
  have hγ0 : t₀ ∈ Ioo (γ - 1) γ := ⟨by linarith, by linarith [ht₀.2, htww.1]⟩
  obtain ⟨s₃, hs₃0, hs₃, hr₃⟩ := exists_leaf_param hγc hγ0 htc0.le
  have hV3 : ∀ r ∈ Icc 0 s₃,
      isoCurve 1 (pairPt (bdPt tc) (bdPt γ) (bdPt_ne_of_mem hγc) : HS 2) r ∈ V hζ hu₀ hP := by
    intro r hr
    obtain ⟨t, ht, htm', he⟩ := hr₃ r hr
    rw [he]
    rcases eq_or_lt_of_le ht.2 with h | h
    · subst h
      exact Or.inl (Or.inr ⟨mem_closedDS_of_mem_deSitter (pairPt _ _ _).2, (pairPt _ _ _).2,
        (dsLabel_pairPt _ _ _).trans ht₀u⟩)
    · have htw : t ∈ Win := hsubW htcw ht₀ ⟨ht.1, h.le⟩
      obtain ⟨hX, hF⟩ := window_pairPt htw _ (bdPt_ne_of_mem htm')
      refine Or.inl (Or.inl ⟨(pairPt _ _ _).2, hX, ?_, ?_⟩) <;> rw [hF]
      · show F₀ - ζ < angF t
        linarith [hmono.monotoneOn htcw htw ht.1]
      · show angF t < F₀
        rw [← hF₀]; exact hmono htw ht₀ h
  have A3 := isoFutLeafRel_ι₂ hζ hu₀ hP (pairPt (bdPt tc) (bdPt γ) (bdPt_ne_of_mem hγc)).2 hs₃0 hV3
  have E3 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨(ρ : HS 2), Or.inl (Or.inl hρV)⟩ =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨(pairPt (bdPt tc) (bdPt γ) (bdPt_ne_of_mem hγc) : HS 2),
          by simpa [isoCurve_zero] using hV3 0 ⟨le_rfl, hs₃0⟩⟩ :=
    congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext
      (show (ρ : HS 2) = (pairPt (bdPt tc) (bdPt γ) (bdPt_ne_of_mem hγc) : HS 2)
        from congrArg Subtype.val hρ'))
  have E5 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      ⟨isoCurve 1 (pairPt (bdPt tc) (bdPt γ) (bdPt_ne_of_mem hγc) : HS 2) s₃,
        hV3 s₃ ⟨hs₃0, le_rfl⟩⟩ =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw) := by
    refine congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    show _ = (pairPt u₀ w hw.symm : HS 2)
    exact hs₃.trans (congrArg Subtype.val (pairPt_congr _ ht₀u hγu))
  rw [E4, E3]
  rw [E5] at A3
  exact A3

/-- **(4) The past photon** (any `u₀` over `I`, any `P` fixing it): for `w ≠ u₀` with `B_ζ w` on the
exit arc and `B_ζ w ≠ u₀`, the photon `q = ι₁ (π (−B_ζ w))` is a regular point of the surgered
surface read in `∂ℍ²₋`, and there is a ray `c : ]a, b] → surgered` in `range ι₁`, increasing for the
future `1`-leaf relation, with `c t →⁺ ℓpt w` and `c t → q` as `t` decreases to `a`. -/
theorem photon_start (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀)
    (hin : ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hend : HS.boost (1 : Fin 2) ζ • w ≠ u₀) :
    ∃ h : InBand ζ u₀ (-((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2)),
      bandMap hζ hu₀ hP (bandPt h) ∈ (surgered hζ hu₀ hP).regPiece .bdMinus ∧
      ∃ (c : ℝ → Space hζ hu₀ hP) (a b : ℝ), a < b ∧
        (∀ t ∈ Ioc a b, (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t)
          (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw)) ∧
          c t ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP))) ∧
        (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' →
          (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) (c t')) ∧
        Tendsto c (𝓝[>] a) (𝓝 (bandMap hζ hu₀ hP (bandPt h))) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  obtain ⟨α, hαw, hαv⟩ := PosposLeaf.exists_window (w := HS.boost (1 : Fin 2) ζ • w) hin.2.1
  have hFα : hsTorusF ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) = angF α := by
    rw [← hαv]; exact (window_bdPt hαw).2
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = F₀ + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have hmono := strictMonoOn_angF
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  have hlo : F₀ < angF α := by
    have h0 := hin.2.2.1
    rw [hFα] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := hmono.injOn ht₀ hαw (show angF t₀ = angF α by rw [hF₀]; exact h)
      exact hend (by rw [← hαv, ← e, ht₀u])
  have hhi : angF α < F₀ + 2 * ζ := by
    have h0 := hin.2.2.2
    rw [hFα] at h0
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have e := hmono.injOn hαw ht₂ (show angF α = angF t₂ by rw [hF₂]; exact h)
      exact hw (smul_left_cancel (HS.boost (1 : Fin 2) ζ) (by rw [← hαv, e, ht₂u]))
  have hband : InBand ζ u₀ ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) :=
    ⟨(mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS _)).2 hin.2.1.ne',
      by rw [hFα]; exact hlo, by rw [hFα]; exact hhi⟩
  have h := inBand_neg hband
  refine ⟨h, ?_⟩
  -- the constant label is `bdPt β`, `β = α + 1`; the moving label runs in `]α, tb]`
  set β := α + 1 with hβdef
  have hβα : β - 1 = α := by rw [hβdef]; ring
  have hβv : HS.boost (1 : Fin 2) ζ • w = bdPt β := by
    rw [← hαv]; exact bdPt_eq_bdPt_iff.2 ⟨-1, by rw [hβdef]; push_cast; ring⟩
  have hα2 : α < t₂ := (hmono.lt_iff_lt hαw ht₂).1 (by rw [hF₂]; exact hhi)
  have hmax : max (angF α) (F₀ + ζ) < F₀ + 2 * ζ := max_lt hhi (by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_between hmax
  have hyα : angF α < y := lt_of_le_of_lt (le_max_left _ _) hy1
  have hyζ : F₀ + ζ < y := lt_of_le_of_lt (le_max_right _ _) hy1
  obtain ⟨tb, htb, htbF⟩ := intermediate_value_Ioo hα2.le (continuousOn_angF.mono (hsubW hαw ht₂))
    (show y ∈ Ioo (angF α) (angF t₂) from ⟨hyα, by rw [hF₂]; exact hy2⟩)
  have htbw : tb ∈ Win := hsubW hαw ht₂ ⟨htb.1.le, htb.2.le⟩
  have hIoo : ∀ t ∈ Ioc α tb, t ∈ Ioo (β - 1) β := fun t ht =>
    ⟨by rw [hβα]; exact ht.1, by rw [hβdef]; linarith [ht.2, htbw.2, hαw.1]⟩
  have hInB : ∀ (t : ℝ) (ht : t ∈ Ioo (β - 1) β), t ≤ tb →
      InBand ζ u₀ (pairPt (bdPt t) (bdPt β) (bdPt_ne_of_mem ht) : HS 2) := by
    intro t ht hle
    have hαt : α < t := by rw [← hβα]; exact ht.1
    have htw : t ∈ Win := hsubW hαw htbw ⟨hαt.le, hle⟩
    obtain ⟨hXt, hFt⟩ := window_pairPt htw _ (bdPt_ne_of_mem ht)
    refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hXt.ne', ?_, ?_⟩ <;> rw [hFt]
    · linarith [hmono hαw htw hαt]
    · linarith [hmono.monotoneOn htw htbw hle]
  have htbI : tb ∈ Ioc α tb := ⟨htb.1, le_rfl⟩
  have hrel := band_to_leaf hζ hu₀ hP hw (by rw [hβα]; exact hαw) hβv htbw (hIoo tb htbI)
    (by rw [htbF]; exact hyζ) (by rw [htbF]; exact hy2) (hInB tb (hIoo tb htbI) le_rfl)
  set q := bandMap hζ hu₀ hP (bandPt h) with hqdef
  set c : ℝ → Space hζ hu₀ hP := fun t =>
    bandExt hζ hu₀ hP q (rayNormalize (HS.pole 2) (pairVec β t)) with hcdef
  have hc : ∀ t (ht : t ∈ Ioc α tb),
      c t = bandMap hζ hu₀ hP (bandPt (hInB t (hIoo t ht) ht.2)) := by
    intro t ht
    simp only [hcdef]
    rw [← coe_pairPt_eq (hIoo t ht)]
    exact bandExt_of_mem hζ hu₀ hP q _
  have hinc : ∀ t (ht : t ∈ Ioc α tb), ∀ t' (ht' : t' ∈ Ioc α tb), t ≤ t' →
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 (c t) (c t') := by
    intro t ht t' ht' hle
    rw [hc t ht, hc t' ht']
    exact rel_band_leaf hζ hu₀ hP (hIoo t ht) (hIoo t' ht') hle
      (fun t'' ht'' h' => hInB t'' h' (le_trans ht''.2 ht'.2)) _ _
  refine ⟨?_, c, α, tb, htb.1, fun t ht => ⟨?_, ?_⟩, hinc, ?_⟩
  · obtain ⟨ψ, hz, hψ, hiso⟩ := exists_isIso_bandMap hζ hu₀ hP (bandPt h)
    rw [hqdef, ← hψ]
    refine mem_regPiece_of_isIso hiso hz ⟨(hsTorusChart ζ (bandPt h : HSTorus ζ)).subtypeRestr
      (s := band ζ u₀) ⟨bandPt h⟩, ⟨_, hsTorusChart_mem ζ _, _, rfl⟩, ?_,
      HS.neg_mem_bdMinus_iff.2 (HS.boost (1 : Fin 2) ζ • w).2⟩
    rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial
  · refine SingularHSStructure.isoFutLeafRel_trans (hinc t ht tb htbI ht.2) ?_
    rw [hc tb htbI]; exact hrel
  · rw [hc t ht]; exact ⟨_, rfl⟩
  · have h2 := tendsto_pairVec_sub_one β
    rw [← hβv, hβα] at h2
    have h3 := (continuousAt_bandExt hζ hu₀ hP q h).tendsto.comp h2
    rw [bandExt_of_mem hζ hu₀ hP q h] at h3
    exact h3.mono_left nhdsWithin_le_nhds

/-- **The past photon is an accumulation point of the leaf**: every neighbourhood of `q` contains a
point `p` with `p →⁺ ℓpt w`. -/
theorem photon_start_mem_closure (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀)
    (hin : ((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀)
    (hend : HS.boost (1 : Fin 2) ζ • w ≠ u₀) :
    ∃ h : InBand ζ u₀ (-((HS.boost (1 : Fin 2) ζ • w : HS.piece 2 .bdPlus) : HS 2)),
      bandMap hζ hu₀ hP (bandPt h) ∈ (surgered hζ hu₀ hP).regPiece .bdMinus ∧
      ∀ U ∈ 𝓝 (bandMap hζ hu₀ hP (bandPt h)), ∃ p ∈ U, (surgered hζ hu₀ hP).IsoFutLeafRel 1 p
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP w hw)) := by
  obtain ⟨h, hreg, c, a, b, hab, hc, -, hT⟩ := photon_start hζ hu₀ hP hw hin hend
  refine ⟨h, hreg, fun U hU => ?_⟩
  have h1 : ∀ᶠ t in 𝓝[>] a, c t ∈ U := hT hU
  have h2 : ∀ᶠ t in 𝓝[>] a, t ∈ Ioo a b := Ioo_mem_nhdsGT hab
  obtain ⟨t, htU, ht⟩ := (h1.and h2).exists
  exact ⟨c t, htU, (hc t (Ioo_subset_Ioc_self ht)).1⟩

/-- `B_ζ w` is never the end `B_ζ u₀` of the exit arc, for `w ≠ u₀`. -/
theorem boost_smul_ne {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀) :
    HS.boost (1 : Fin 2) ζ • w ≠ HS.boost (1 : Fin 2) ζ • u₀ := fun h =>
  hw (smul_left_cancel _ h)

/-! ## 4. Assembly -/

/-- **(5) The past ends of the leaves through the cut leaf** (`λ < −tanh(ζ/4)`, DEC-296's surgered
surface): with `v_{-n} = backSeq ζ P_λ v n` and `n` the first backward exit, the future `1`-leaf from
`ℓpt v_{-n}` reaches `ℓpt v`, and either `B_ζ v_{-n} = u₀`, or a future `1`-leaf ray `c`, off the cut
leaf (in `range ι₁`) and increasing, comes from the photon `q = ι₁ (π (−B_ζ v_{-n}))`, a point of
`regPiece .bdMinus`, and precedes `ℓpt v`. -/
theorem leafEnds_past (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4))
    {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    ∃ n : ℕ, (∀ k < n, ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n : HS.piece 2 .bdPlus) :
        HS 2) ∈ exitArc ζ baseU ∧
      ∃ hn : backSeq ζ (PosposGlue.parab l) v n ≠ baseU,
        (Surf hζ l).IsoFutLeafRel 1 (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) _ hn))
          (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) ∧
        (HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n = baseU ∨
          ∃ h : InBand ζ baseU
              (-((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n :
                HS.piece 2 .bdPlus) : HS 2)),
            bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) ∈
              (Surf hζ l).regPiece .bdMinus ∧
            ∃ (c : ℝ → Sp hζ l) (a b : ℝ), a < b ∧
              (∀ t ∈ Ioc a b, (Surf hζ l).IsoFutLeafRel 1 (c t)
                (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) ∧
                c t ∈ range (i₁ hζ l)) ∧
              (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' →
                (Surf hζ l).IsoFutLeafRel 1 (c t) (c t')) ∧
              Tendsto c (𝓝[>] a)
                (𝓝 (bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h)))) := by
  obtain ⟨n, hlt, hn⟩ := exists_first_exit_back hζ hl v
  obtain ⟨hn', hrel⟩ := iterate_leafReturn_back hζ hsTorusX_baseU (parab_smul_baseU l) hv n hlt
  refine ⟨n, hlt, hn, hn', hrel, ?_⟩
  by_cases hend : HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n = baseU
  · exact Or.inl hend
  · obtain ⟨h, hreg, c, a, b, hab, hc, hm, hT⟩ :=
      photon_start hζ hsTorusX_baseU (parab_smul_baseU l) hn' hn hend
    exact Or.inr ⟨h, hreg, c, a, b, hab, fun t ht =>
      ⟨SingularHSStructure.isoFutLeafRel_trans (hc t ht).1 hrel, (hc t ht).2⟩, hm, hT⟩

/-- **(5) Both ends of the leaves through the cut leaf** (`λ < −tanh(ζ/4)`, every `v ≠ u₀`): the
conjunction of `leafEnds_past` and `GX.PosposLeafEnds.leafEnds_future`. The exceptional alternatives
are `B_ζ v_{-n} = u₀` in the past and `P_λ v_m = B_ζ u₀` in the future. -/
theorem leafEnds_both (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4))
    {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU) :
    (∃ n : ℕ, (∀ k < n, ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n : HS.piece 2 .bdPlus) :
        HS 2) ∈ exitArc ζ baseU ∧
      ∃ hn : backSeq ζ (PosposGlue.parab l) v n ≠ baseU,
        (Surf hζ l).IsoFutLeafRel 1 (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) _ hn))
          (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) ∧
        (HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n = baseU ∨
          ∃ h : InBand ζ baseU
              (-((HS.boost (1 : Fin 2) ζ • backSeq ζ (PosposGlue.parab l) v n :
                HS.piece 2 .bdPlus) : HS 2)),
            bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) ∈
              (Surf hζ l).regPiece .bdMinus ∧
            ∃ (c : ℝ → Sp hζ l) (a b : ℝ), a < b ∧
              (∀ t ∈ Ioc a b, (Surf hζ l).IsoFutLeafRel 1 (c t)
                (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) ∧
                c t ∈ range (i₁ hζ l)) ∧
              (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' →
                (Surf hζ l).IsoFutLeafRel 1 (c t) (c t')) ∧
              Tendsto c (𝓝[>] a)
                (𝓝 (bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h))))) ∧
    (∃ m : ℕ, (∀ k < m, ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v k :
        HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ baseU) ∧
      ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v m : HS.piece 2 .bdPlus) : HS 2) ∈
        exitArc ζ baseU ∧
      ∃ hm : labelSeq ζ (PosposGlue.parab l) v m ≠ baseU,
        (Surf hζ l).IsoFutLeafRel 1 (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv))
          (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) _ hm)) ∧
        (PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v m =
            HS.boost (1 : Fin 2) ζ • baseU ∨
          ∃ h : InBand ζ baseU
              ((PosposGlue.parab l • labelSeq ζ (PosposGlue.parab l) v m :
                HS.piece 2 .bdPlus) : HS 2),
            bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h) ∈
              (Surf hζ l).regPiece .bdPlus ∧
            ∃ (c : ℝ → Sp hζ l) (a b : ℝ), a < b ∧
              (∀ t ∈ Ico a b, (Surf hζ l).IsoFutLeafRel 1
                (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) (c t) ∧
                c t ∈ range (i₁ hζ l)) ∧
              Tendsto c (𝓝[<] b)
                (𝓝 (bandMap hζ hsTorusX_baseU (parab_smul_baseU l) (bandPt h))))) :=
  ⟨leafEnds_past hζ hl hv, leafEnds_future hζ hl hv⟩

/-! ## 5. The instance `ζ = 1`, `λ = −1`, `v = [1 : −1]` -/

theorem one_neg_one_ne : (⟨1, -1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num at this

theorem three_neg_one_ne : (⟨3, -1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num at this

/-- The photon `[1 : −1]` (`X = 0`, `Y = −1`). -/
def vPast : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.mk ⟨1, -1⟩)

theorem vPast_ne : vPast ≠ baseU := fun h => by
  have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusY (w : HS 2)) h
  simp only [vPast, baseU, hsTorusY_rp1ToBdPlus, mk_im one_neg_one_ne] at this
  norm_num at this

/-- In the frame, `[1 : −1]` is `∞`. -/
theorem frameC_vPast : frameC • rp1ToBdPlus.symm vPast = Pospos.inf := by
  rw [vPast, Homeomorph.symm_apply_apply, frameC_smul_mk one_neg_one_ne, Pospos.inf,
    Pospos.mk_eq_mk_iff_cross _ one_ne_zero]
  · simp
  · intro h
    have := congrArg Complex.re h
    have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
    simp only [Complex.zero_re] at this
    linarith

/-- In the frame, `[3 : −1]` is `pt 2`. -/
theorem frameC_smul_three_neg_one : frameC • RP1.mk ⟨3, -1⟩ = Pospos.pt 2 := by
  rw [frameC_smul_mk three_neg_one_ne, Pospos.pt,
    Pospos.mk_eq_mk_iff_cross _ (Pospos.pt_vec_ne_zero _)]
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add]
    ring
  · intro h
    have := congrArg Complex.re h
    have hs : (0 : ℝ) < (√2)⁻¹ := by positivity
    simp only [Complex.zero_re] at this
    linarith

/-- The first backward label is `[3 : −1]`. -/
theorem backSeq_vPast_one :
    backSeq 1 (PosposGlue.parab (-1)) vPast 1 = rp1ToBdPlus (RP1.mk ⟨3, -1⟩) := by
  apply rp1ToBdPlus.symm.injective
  apply smul_left_cancel frameC
  rw [frameC_backSeq, frameC_vPast, pow_one, neg_neg, Pospos.R_one_smul_inf,
    Homeomorph.symm_apply_apply, frameC_smul_three_neg_one]

/-- **Instance** (`ζ = 1`, `λ = −1 < −tanh(1/4)`, `v = [1 : −1]`): `B₁ v` is off the exit arc, the
first backward label is `v₋₁ = [3 : −1]`, `B₁ v₋₁` is on the exit arc and is not its end `u₀`, and
`ℓpt v₋₁ →⁺ ℓpt v`; so the first backward exit is `n = 1`, and the future `1`-leaf through `ℓpt v` comes, along an increasing
ray off the cut leaf, from the photon `q = ι₁ (π (−B₁ [3 : −1]))`, a point of `regPiece .bdMinus`. -/
theorem leafStart_one_instance :
    (-1 : ℝ) < -Real.tanh (1 / 4) ∧
    (∀ k < 1, ((HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast k :
      HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU) ∧
    backSeq 1 (PosposGlue.parab (-1)) vPast 1 = rp1ToBdPlus (RP1.mk ⟨3, -1⟩) ∧
    ((HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast 1 :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc 1 baseU ∧
    HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast 1 ≠ baseU ∧
    (∃ hn : backSeq 1 (PosposGlue.parab (-1)) vPast 1 ≠ baseU,
      (Surf one_pos (-1)).IsoFutLeafRel 1
        (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) _ hn))
        (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) vPast vPast_ne))) ∧
    ∃ h : InBand 1 baseU (-((HS.boost (1 : Fin 2) 1 •
        backSeq 1 (PosposGlue.parab (-1)) vPast 1 : HS.piece 2 .bdPlus) : HS 2)),
      bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h) ∈
        (Surf one_pos (-1)).regPiece .bdMinus ∧
      ∃ (c : ℝ → Sp one_pos (-1)) (a b : ℝ), a < b ∧
        (∀ t ∈ Ioc a b, (Surf one_pos (-1)).IsoFutLeafRel 1 (c t)
          (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) vPast vPast_ne)) ∧
          c t ∈ range (i₁ one_pos (-1))) ∧
        (∀ t ∈ Ioc a b, ∀ t' ∈ Ioc a b, t ≤ t' →
          (Surf one_pos (-1)).IsoFutLeafRel 1 (c t) (c t')) ∧
        Tendsto c (𝓝[>] a)
          (𝓝 (bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h))) := by
  have ht := Pospos.tanh_quarter_one_lt_one
  have he : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hl : (-1 : ℝ) < -Real.tanh (1 / 4) := by linarith
  have h0 : ∀ k < 1, ((HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast k :
      HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU := fun k hk => by
    rw [show k = 0 by omega, backSeq_zero, boost_mem_exitArc_iff, frameC_vPast]
    exact Pospos.inf_notMem_E 1 1
  have hC : frameC • rp1ToBdPlus.symm (backSeq 1 (PosposGlue.parab (-1)) vPast 1) =
      Pospos.pt 2 := by
    rw [backSeq_vPast_one, Homeomorph.symm_apply_apply, frameC_smul_three_neg_one]
  have h1 : ((HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast 1 :
      HS.piece 2 .bdPlus) : HS 2) ∈ exitArc 1 baseU := by
    rw [boost_mem_exitArc_iff, hC, Pospos.pt_mem_E_iff]
    exact ⟨by norm_num, by linarith⟩
  -- the end `B₁ v₋₁ = u₀` would give `v₋₁ = B₁⁻¹ u₀`, i.e. `2 = e` in the frame
  have hend : HS.boost (1 : Fin 2) 1 • backSeq 1 (PosposGlue.parab (-1)) vPast 1 ≠ baseU := by
    intro h
    have h2 : backSeq 1 (PosposGlue.parab (-1)) vPast 1 = HS.boost (1 : Fin 2) (-1) • baseU := by
      rw [← h, ← boost_inv, inv_smul_smul]
    rw [h2, frameC_smul_boost_baseU, neg_neg] at hC
    linarith [Pospos.pt_injective hC]
  refine ⟨hl, h0, backSeq_vPast_one, h1, hend, ?_⟩
  obtain ⟨hn, hrel⟩ := iterate_leafReturn_back one_pos hsTorusX_baseU (parab_smul_baseU (-1))
    vPast_ne 1 h0
  obtain ⟨h, hreg, c, a, b, hab, hc, hm, hT⟩ :=
    photon_start one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hn h1 hend
  exact ⟨⟨hn, hrel⟩, h, hreg, c, a, b, hab, fun t ht =>
    ⟨SingularHSStructure.isoFutLeafRel_trans (hc t ht).1 hrel, (hc t ht).2⟩, hm, hT⟩

end PosposLeafPast

end GX
