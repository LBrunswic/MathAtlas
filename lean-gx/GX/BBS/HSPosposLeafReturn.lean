import GX.BBS.HSPosposGlue
import GX.BBS.HSLabelPair
import GX.BBS.PosposThreshold
import GX.BBS.HSApexDegree
import GX.BBS.HSBTZSpiral

/-!
# The pospos surgery: `F` increases along future `1`-leaves, and the first return map of the surgered surface along them is `B_ζ⁻¹ P`, conjugate to `R_{−λ}⁻¹`

Research target `T-bbs-pospos-leaf-return` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N57
§ 5), piece (d1) of T-bbs-pospos-surgery: the first return map of the proof of `bbsprop:hyphyp`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2134–2141), read on the surgered surface of
`bbsrem:pospos` (l.2165–2171) built in `GX.BBS.HSPosposGlue`. No label is marked: neither label
has this statement as its whole claim. 0 `sorry`, standard axioms only.

> We consider the first return $f'$ map from $L'_{1}$ to $L'_{1}$ along future oriented leaves of
> $\cF'_{2}$: it is defined on an interval $]-\infty, x_{\infty}[$ of $L'_{1}$ (l.2136–2137)
>
> Cut along $L$, and glue back by a parabolic isometry fixing $x$ and $y$. (l.2167)

## Main declarations

Data (namespace `GX.PosposLeaf`): as `GX.PosposGlue`, `ζ > 0`, a photon `u₀` over the arc
`I = {X > 0}`, any `P ∈ SO₀(1,2)` fixing `u₀`, the surgered surface `GX.PosposGlue.surgered`;
`B_ζ = HS.boost 1 ζ`; the photon of lifted angle `t` is `GX.PosposLeaf.bdPt t = [(1, cos 2πt,
sin 2πt)]`; the point of `dS²` with labels `ι₁ = w`, `ι₋₁ = v` is `GX.PosposLeaf.pairPt w v`
(`GX.dsOfPair 1`).

* **(1) The direction of `F` along future `1`-leaves** (the check the roadmap asked first). If
  `ι₋₁ σ = bdPt α`, the moving label along the future `1`-leaf is
  `ι₁ (isoCurve 1 σ s) = bdPt (α + φ(s)/2π)` (`GX.PosposLeaf.dsLabel_isoCurvePt`), its lifted
  angle `GX.PosposLeaf.leafAngle` strictly increasing, continuous, in `]α − 1, α[`;
  `F = angF` of it over the window `]−1/4, 1/4[` (`GX.PosposLeaf.hsTorusF_isoCurve`). Hence
  **`F` strictly increases along every future `1`-leaf, on any parameter interval along which the
  leaf stays over `I`** (`GX.PosposLeaf.hsTorusF_isoCurve_lt`, by the intermediate value theorem
  on `X = cos 2π(angle)`). The return map is therefore `B_ζ⁻¹ P`, not `B_ζ P⁻¹` (N57 § 5).
* **(2) The leaf by its labels.** `GX.PosposLeaf.exists_leaf_param`: on the future `1`-leaf over
  `bdPt α`, from `pairPt (bdPt t) (bdPt α)` to `pairPt (bdPt t′) (bdPt α)` (`t ≤ t′` in
  `]α − 1, α[`) the leaf runs forward through the points with moving label `bdPt t″`,
  `t″ ∈ [t, t′]`.
* **(3) Arcs of the surgered surface.** `GX.PosposLeaf.isoFutArc_restrictTo` (a leaf segment of
  `HS²` inside an open set `U` is a future arc of the restriction), pushed into the surgered
  surface by `ι₂` (`GX.PosposLeaf.isoFutLeafRel_ι₂`, `ι₂` an HS-isomorphism:
  `GX.PosposLeaf.isIso_ι₂Hom`) and, over the band `F₀ < F < F₀ + 2ζ` of `Ω` (`GX.PosposLeaf.band`,
  which misses the closed leaf `K`: `GX.PosposLeaf.orbitMk_notMem_K_of_band`), by `ι₁ ∘ π`
  (`GX.PosposLeaf.isoFutLeafRel_band`; locally an HS-isomorphism:
  `GX.PosposLeaf.exists_isIso_bandMap`).
* **(4) The first return** `GX.PosposLeaf.leafReturn`: for `v ≠ u₀` with `P v` off the **exit arc**
  (`GX.PosposLeaf.exitArc`: the closed arc of `∂ℍ²₊` over `I` with `F₀ ≤ F ≤ F₀ + 2ζ`, from `u₀`
  to `B_ζ u₀`), `IsoFutLeafRel surgered 1 (ι₂ (ℓpt v)) (ι₂ (ℓpt (B_ζ⁻¹ P v)))`, `ℓpt v`
  (`GX.PosposLeaf.ℓV`) the point of the cut leaf with `ι₋₁ = v`. Three steps: a short arc in `V`
  (into `V₊`), the twist `ι₂ σ = ι₁ (π (P σ))`, a long arc over the band on the leaf over `P v`, the
  identification `π τ = π (B_ζ⁻¹ τ)` with `B_ζ⁻¹ τ ∈ V₋`, a short arc in `V` back to the cut leaf.
  `B_ζ⁻¹ P v ≠ u₀` off the exit arc (`GX.PosposLeaf.returnLabel_ne`).
* **(5) The frame of `GX.Pospos`.** `GX.PosposLeaf.boostSL1 ζ` lifts `B_ζ`
  (`GX.PosposLeaf.spinLorentz_boostSL1`); with `C = (1/√2)[[1, −1], [1, 1]]`
  (`GX.PosposLeaf.frameC`, `[z : 1] = C [a : b]`), `C · U(2λ) · B̃_ζ = R_{−λ} · C`
  (`GX.PosposLeaf.frameC_mul_eq`), so for `P = parab λ` the return label is
  `C⁻¹ R_{−λ}⁻¹ C` of the label of `v` (`GX.PosposLeaf.returnLabel_rp1`), `R_{−λ} =
  GX.Pospos.R ζ 1 (−λ)`. The exit arc of `u₀ = [1 : 0]` is `C⁻¹ (pt '' [e^{−ζ}, 1])`
  (`GX.PosposLeaf.mem_exitArc_baseU_iff`). Assembly: `GX.PosposLeaf.leafReturn_frame`.
* **Instances.** `GX.PosposLeaf.hsTorusF_isoCurve_lt_instance` (a leaf segment over `I` with
  `s < s′`, the hypothesis of (1) met); `GX.PosposLeaf.leafReturn_five_instance` (`ζ = 1`,
  `u₀ = [1 : 0]`, `P = parab 5`, `v = [10 : 1]`: `X (P v) = −1`, so `P v` is off the exit arc, the
  return holds and its two ends are distinct).

## Hypothesis checklist

| roadmap / N57 § 5 | here |
|---|---|
| « the direction in which `F` moves along future `1`-leaves, to be fixed by a check » | ✓ fixed: `F` increases (`hsTorusF_isoCurve_lt`), so the return map is `B_ζ⁻¹ P` |
| `ζ > 0`, `u₀` over `I`, `P` fixing `u₀` | ✓ as `HSPosposGlue` (any `P ∈ SO₀(1,2)` with `P u₀ = u₀`, the parabolics included: ⚠ weakened as there) |
| `ℓpt v = dsOfPair 1 (u₀, v)`, `v ≠ u₀` | ✓ `ℓV v hv` (`pairPt u₀ v = dsOfPair 1 (u₀, v)`) |
| « for `v` off the exit arc » | ✓ read `P v ∉ exitArc ζ u₀` (`exitArc` the closed arc from `u₀` to `B_ζ u₀`; N57 § 5: « `v` off `P⁻¹` of the arc from `u₀` to `B_ζ u₀` ») |
| three `IsoFutArc` steps | ✓ three arcs, chained by `IsoFutLeafRel` (the oriented leaf relation of record, DEC-280 (b)); the middle one is pushed through the local HS-isomorphisms `ι₁ ∘ π`, so it is a chain of future arcs rather than one |
| conjugated to `Pospos.R ζ 1 (±λ)` through `slUpper_conj_eq` | ✓ `C (B̃_ζ⁻¹ U(−2λ)) C⁻¹ = R_{−λ}⁻¹` (`frameC_conj_return`), `C` in `SL(2,ℝ)` (`slUpper_conj_eq`'s matrix over `√2`) |
| « do not decide which sign of `λ` is the printed negative way » | ✓ not decided; every statement holds for every `λ` |

## SCOPE (disclosed)

* **(a) Readings.** The cut leaf `L′₁` is `ℓ = leafOver 1 u₀` (the fibre of `ι₁`), the transverse
  leaves of `𝓕′₂` the future `1`-isotropic leaves (fibres of `ι₋₁`), as `GX.BBS.HSTorusModel`
  SCOPE (a) reads them. « First return along future oriented leaves » is read as the oriented leaf
  relation `IsoFutLeafRel` of the surgered surface from `ℓpt v` to `ℓpt (B_ζ⁻¹ P v)`. That no point
  of `ℓ` is met in between (the return is the *first* one) is not stated: the chain meets `ℓ`
  only at its ends by construction (the band `F₀ < F < F₀ + 2ζ` and `V₊`, `V₋` miss `ℓ`), but the
  statement records only the relation.
* **(b) The frame.** The future return map is `R_{−λ}⁻¹` in the coordinate `w ↦ C w`, i.e. the
  past return map is `R_{−λ} = GX.Pospos.R ζ 1 (−λ)`: for `HSPosposGlue`'s `parab λ`, the regime
  of `GX.Pospos.destruction_sharp` (`(−λ) z₀ > tanh(ζ/4)`, `z₀ = 1`) is `λ < −tanh(ζ/4)`. Which sign
  of `λ` is the printed « negative way » (l.2168) is not decided here.
* **(c) Not here.** That the return is defined *only* off the exit arc (for `P v` in the open arc the
  leaf ends on the photon `P v` before returning); the fixed points and their dynamics on the
  surgered surface (`GX.BBS.PosposThreshold` has them in `ℝP¹`); the completion at `x`, `y`
  (T-bbs-pospos-complete); the causality of the surgered region (N57 § 6).
* **(d) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`intermediate_value_Icc`, `intermediate_value_Ioo`, `abs_sub_round`, `Real.cos_nonpos_of_pi_div_two_le_of_le`;
builds on the strict `GX.BBS.HSPosposGlue`, `GX.BBS.HSLabelPair`, `GX.BBS.PosposThreshold` (and
through it `GX.BBS.PosposReturnMap`), `GX.BBS.HSApexDegree` (`IsIso.symm`, `IsIso.trans`),
`GX.BBS.HSBTZSpiral` (`isoFutArc_of_param`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

local notation "𝕄" => Causal.Minkowski 2

namespace PosposLeaf

open PosposGlue

/-! ## 1. Labels as lifted angles, and the direction of `F` along future `1`-leaves -/

/-- The photon of angle `2π t`: `[(1, cos 2πt, sin 2πt)] = rp1ToBdPlus (proj t)`. -/
def bdPt (t : ℝ) : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.proj t)

theorem coe_bdPt (t : ℝ) : (((bdPt t : HS.piece 2 .bdPlus) : HS 2) : 𝕄) =
    mink3 1 (Real.cos (2 * Real.pi * t)) (Real.sin (2 * Real.pi * t)) := by
  rw [bdPt, coe_rp1ToBdPlus, proj_re, proj_im]

theorem bdPt_eq_bdPt_iff {s t : ℝ} : bdPt s = bdPt t ↔ ∃ n : ℤ, s = t + n := by
  rw [bdPt, bdPt, rp1ToBdPlus.injective.eq_iff, RP1.proj_eq_proj_iff]

theorem eq_of_bdPt_eq {s t : ℝ} (h : bdPt s = bdPt t) (h1 : t - 1 < s) (h2 : s < t + 1) :
    s = t := by
  obtain ⟨n, hn⟩ := bdPt_eq_bdPt_iff.1 h
  have h0 : (-1 : ℝ) < n := by linarith
  have h1' : (n : ℝ) < 1 := by linarith
  have : n = 0 := by
    have a : (-1 : ℤ) < n := by exact_mod_cast h0
    have b : n < (1 : ℤ) := by exact_mod_cast h1'
    omega
  rw [hn, this]; simp

theorem bdPt_ne_of_mem {α r : ℝ} (hr : r ∈ Ioo (α - 1) α) : bdPt r ≠ bdPt α := fun h =>
  absurd (eq_of_bdPt_eq h (by linarith [hr.1]) (by linarith [hr.2])) hr.2.ne

/-- Every photon other than `bdPt a` is `bdPt y` for one `y ∈ ]a, a + 1[`. -/
theorem exists_bdPt_eq {a : ℝ} {w : HS.piece 2 .bdPlus} (hw : w ≠ bdPt a) :
    ∃ y ∈ Ioo a (a + 1), bdPt y = w := by
  have hw' : rp1ToBdPlus.symm w ∉ RP1.proj '' Icc a a := by
    rintro ⟨s, hs, he⟩
    have : s = a := le_antisymm hs.2 hs.1
    subst this
    apply hw
    rw [bdPt, he, Homeomorph.apply_symm_apply]
  obtain ⟨y, hy, he⟩ := RP1.exists_mem_Ioo_proj_eq le_rfl hw'
  exact ⟨y, hy, by rw [bdPt, he, Homeomorph.apply_symm_apply]⟩

theorem lab_bdPt (t : ℝ) : lab ((bdPt t : HS.piece 2 .bdPlus) : HS 2) = RP1.proj t :=
  lab_rp1ToBdPlus _

/-- **The lifted angle of the moving label along the future `1`-leaf**: if `ι₋₁ σ = bdPt α`,
then `ι₁ (isoCurve 1 σ s) = bdPt (α + φ(s)/(2π))`, `φ = isoCurveAngle 1 σ`. -/
def leafAngle (α : ℝ) (σ : HS 2) (s : ℝ) : ℝ := α + isoCurveAngle 1 σ s / (2 * Real.pi)

theorem dsLabel_isoCurvePt {σ : HS.piece 2 .deSitter} {α : ℝ}
    (hα : dsLabel (-1) neg_one_sq σ = bdPt α) (s : ℝ) :
    dsLabel 1 (one_pow 2) (isoCurvePt (one_pow 2) σ s) = bdPt (leafAngle α (σ : HS 2) s) := by
  have h := dsLabel_isoCurve_eq_rot (one_pow 2) σ s
  simp only at h
  have hα' : dsLabel (-1) (neg_sq_eq_one (one_pow 2)) σ = bdPt α := hα
  rw [hα', coe_bdPt] at h
  simp only [mink3_snd_zero, mink3_snd_one, one_mul] at h
  obtain ⟨h0, h1⟩ := h
  set φ := isoCurveAngle 1 (σ : HS 2) s
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg : 2 * Real.pi * leafAngle α (σ : HS 2) s = 2 * Real.pi * α + φ := by
    simp only [leafAngle, φ]; field_simp
  apply Subtype.ext; apply Subtype.ext
  rw [coe_bdPt, harg, Real.cos_add, Real.sin_add]
  set b := (((dsLabel 1 (one_pow 2) (isoCurvePt (one_pow 2) σ s) : HS.piece 2 .bdPlus) : HS 2) : 𝕄)
  have hb1 : b.1 = 1 := (bdPlus_coord (dsLabel 1 (one_pow 2) (isoCurvePt (one_pow 2) σ s)).2).1
  rw [eq_mink3 b, hb1, h0, h1]
  congr 1 <;> ring

theorem continuous_isoCurveAngle {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    Continuous (isoCurveAngle 1 σ) := by
  have hc : Continuous (isoCurveTime 1 σ) :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_isoCurve (one_pow 2) hσ))
  exact (Real.continuous_arccos.comp hc).const_mul 2 |>.neg

theorem continuous_leafAngle {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (α : ℝ) :
    Continuous (leafAngle α σ) :=
  continuous_const.add ((continuous_isoCurveAngle hσ).div_const _)

theorem strictMono_leafAngle (σ : HS.piece 2 .deSitter) (α : ℝ) :
    StrictMono (leafAngle α (σ : HS 2)) := fun s s' h => by
  have := strictMono_isoCurveAngle (one_pow 2) σ h
  have hp : 0 < 2 * Real.pi := by positivity
  simp only [leafAngle]
  linarith [div_lt_div_of_pos_right this hp]

theorem leafAngle_mem (σ : HS.piece 2 .deSitter) (α s : ℝ) :
    leafAngle α (σ : HS 2) s ∈ Ioo (α - 1) α := by
  have h := isoCurveAngle_mem_Ioo (one_pow 2) σ s
  have hp : 0 < 2 * Real.pi := by positivity
  have e : isoCurveAngle 1 (σ : HS 2) s / (2 * Real.pi) ∈ Ioo (-1 : ℝ) 0 := by
    constructor
    · rw [lt_div_iff₀ hp]; linarith [h.1]
    · exact div_neg_of_neg_of_pos h.2 hp
  exact ⟨by simp only [leafAngle]; linarith [e.1], by simp only [leafAngle]; linarith [e.2]⟩

theorem lab_isoCurvePt {σ : HS.piece 2 .deSitter} {α : ℝ}
    (hα : dsLabel (-1) neg_one_sq σ = bdPt α) (s : ℝ) :
    lab (isoCurve 1 (σ : HS 2) s) = RP1.proj (leafAngle α (σ : HS 2) s) := by
  have h : isoCurve 1 (σ : HS 2) s ∈ HS.closedDS :=
    mem_closedDS_of_mem_deSitter (isoCurvePt (one_pow 2) σ s).2
  apply rp1ToBdPlus.injective
  rw [rp1ToBdPlus_lab h]
  exact dsLabel_isoCurvePt hα s

theorem hsTorusX_isoCurve {σ : HS.piece 2 .deSitter} {α : ℝ}
    (hα : dsLabel (-1) neg_one_sq σ = bdPt α) (s : ℝ) :
    hsTorusX (isoCurve 1 (σ : HS 2) s) = Real.cos (2 * Real.pi * leafAngle α (σ : HS 2) s) := by
  have h : isoCurve 1 (σ : HS 2) s ∈ HS.closedDS :=
    mem_closedDS_of_mem_deSitter (isoCurvePt (one_pow 2) σ s).2
  rw [hsTorusX_eq_lab h, lab_isoCurvePt hα, proj_re]

/-- **`F` on the future `1`-leaf, in a window of the lifted angle.** -/
theorem hsTorusF_isoCurve {σ : HS.piece 2 .deSitter} {α : ℝ}
    (hα : dsLabel (-1) neg_one_sq σ = bdPt α) {s : ℝ} {n : ℤ}
    (h : leafAngle α (σ : HS 2) s - n ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    0 < hsTorusX (isoCurve 1 (σ : HS 2) s) ∧
      hsTorusF (isoCurve 1 (σ : HS 2) s) = angF (leafAngle α (σ : HS 2) s - n) := by
  have hc : isoCurve 1 (σ : HS 2) s ∈ HS.closedDS :=
    mem_closedDS_of_mem_deSitter (isoCurvePt (one_pow 2) σ s).2
  have hl : lab (isoCurve 1 (σ : HS 2) s) = RP1.proj (leafAngle α (σ : HS 2) s - n) := by
    have := RP1.proj_add_int (leafAngle α (σ : HS 2) s - n) n
    rw [sub_add_cancel] at this
    rw [lab_isoCurvePt hα, this]
  have hX : 0 < hsTorusX (isoCurve 1 (σ : HS 2) s) := by
    rw [hsTorusX_eq_lab hc, hl, proj_re]; exact cos_pos_of_mem h
  exact ⟨hX, by rw [hsTorusF_eq_kLog hc hX.ne', hl, kLog_proj_im]⟩

theorem abs_lt_quarter_of_cos_pos {x : ℝ} (hx : |x| ≤ 1 / 2) (hc : 0 < Real.cos (2 * Real.pi * x)) :
    |x| < 1 / 4 := by
  by_contra h
  push Not at h
  have hp := Real.pi_pos
  have e : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x|) := by
    rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]
    · rw [h1, mul_neg, Real.cos_neg]
  rw [e] at hc
  have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * Real.pi * |x|) (by nlinarith)
    (by nlinarith)
  linarith

/-- **The direction of `F` along future `1`-leaves (the check of N57 § 5)**: on a future `1`-leaf of
`dS²`, on any parameter interval along which the leaf stays over the arc `I = {X > 0}`, `F`
strictly increases. -/
theorem hsTorusF_isoCurve_lt (σ : HS.piece 2 .deSitter) {s s' : ℝ} (hss : s < s')
    (hX : ∀ r ∈ Icc s s', 0 < hsTorusX (isoCurve 1 (σ : HS 2) r)) :
    hsTorusF (isoCurve 1 (σ : HS 2) s) < hsTorusF (isoCurve 1 (σ : HS 2) s') := by
  obtain ⟨α, hα⟩ : ∃ α, dsLabel (-1) neg_one_sq σ = bdPt α := by
    obtain ⟨t, ht⟩ := RP1.proj_surjective (rp1ToBdPlus.symm (dsLabel (-1) neg_one_sq σ))
    exact ⟨t, by rw [bdPt, ht, Homeomorph.apply_symm_apply]⟩
  set L := leafAngle α (σ : HS 2)
  have hLc : Continuous L := continuous_leafAngle σ.2 α
  set n := round (L s)
  have hs0 : L s - n ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    have h1 : |L s - n| ≤ 1 / 2 := abs_sub_round (L s)
    have h2 : 0 < Real.cos (2 * Real.pi * (L s - n)) := by
      have := hX s ⟨le_rfl, hss.le⟩
      rw [hsTorusX_isoCurve hα] at this
      rwa [mul_sub, show 2 * Real.pi * (n : ℝ) = (n : ℤ) * (2 * Real.pi) by ring,
        Real.cos_sub_int_mul_two_pi]
    exact abs_lt.1 (abs_lt_quarter_of_cos_pos h1 h2)
  have hmono := strictMono_leafAngle σ α hss
  have hs1 : L s' - n ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := by
    refine ⟨by linarith [hs0.1], ?_⟩
    by_contra hge
    push Not at hge
    have hIVT : (n : ℝ) + 1 / 4 ∈ Icc (L s) (L s') := ⟨by linarith [hs0.2], by linarith⟩
    obtain ⟨r, hr, hrL⟩ := intermediate_value_Icc hss.le hLc.continuousOn hIVT
    have := hX r hr
    rw [hsTorusX_isoCurve hα, show leafAngle α (σ : HS 2) r = L r from rfl, hrL,
      show 2 * Real.pi * ((n : ℝ) + 1 / 4) = Real.pi / 2 + (n : ℤ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this
  rw [(hsTorusF_isoCurve hα hs0).2, (hsTorusF_isoCurve hα hs1).2]
  exact strictMonoOn_angF hs0 hs1 (by linarith)

/-! ## 2. The points of a `1`-leaf by their labels -/

/-- The point of `dS²` with `ι₁ = w` and `ι₋₁ = v` (`GX.dsOfPair 1`). -/
def pairPt (w v : HS.piece 2 .bdPlus) (h : w ≠ v) : HS.piece 2 .deSitter :=
  dsOfPair 1 (one_pow 2) ⟨(w, v), h⟩

theorem dsLabel_pairPt (w v : HS.piece 2 .bdPlus) (h : w ≠ v) :
    dsLabel 1 (one_pow 2) (pairPt w v h) = w :=
  dsLabel_dsOfPair (one_pow 2) _

theorem dsLabel_neg_pairPt (w v : HS.piece 2 .bdPlus) (h : w ≠ v) :
    dsLabel (-1) neg_one_sq (pairPt w v h) = v :=
  dsLabel_neg_dsOfPair (one_pow 2) _

theorem eq_pairPt {σ : HS.piece 2 .deSitter} {w v : HS.piece 2 .bdPlus} (h : w ≠ v)
    (h1 : dsLabel 1 (one_pow 2) σ = w) (h2 : dsLabel (-1) neg_one_sq σ = v) : σ = pairPt w v h := by
  have e := dsOfPair_dsLabel (one_pow 2) σ
  rw [← e]
  unfold pairPt
  congr 2
  exact Prod.ext h1 h2

theorem smul_pairPt (A : Causal.Flat.lorentz 2) (w v : HS.piece 2 .bdPlus) (h : w ≠ v) :
    A • pairPt w v h = pairPt (A • w) (A • v) (fun e => h (smul_left_cancel A e)) :=
  eq_pairPt _ (by rw [dsLabel_smul, dsLabel_pairPt]) (by rw [dsLabel_smul, dsLabel_neg_pairPt])

/-- On the future `1`-leaf of `σ`, a parameter whose moving label is `bdPt t`, `t ∈ ]α − 1, α[`,
has lifted angle `t`. -/
theorem leafAngle_eq {σ : HS.piece 2 .deSitter} {α : ℝ} (hα : dsLabel (-1) neg_one_sq σ = bdPt α)
    {s t : ℝ} (ht : t ∈ Ioo (α - 1) α)
    (h : dsLabel 1 (one_pow 2) (isoCurvePt (one_pow 2) σ s) = bdPt t) :
    leafAngle α (σ : HS 2) s = t := by
  rw [dsLabel_isoCurvePt hα] at h
  have hm := leafAngle_mem σ α s
  exact eq_of_bdPt_eq h (by linarith [hm.1, ht.2]) (by linarith [hm.2, ht.1])

/-- **The future `1`-leaf over `v = bdPt α`, by the lifted angle of its moving label**: from the
point with `ι₁ = bdPt t` to the one with `ι₁ = bdPt t′` (`t ≤ t′` in `]α − 1, α[`) the leaf runs
forward, through the points with `ι₁ = bdPt t″`, `t″ ∈ [t, t′]`. -/
theorem exists_leaf_param {α t t' : ℝ} (ht : t ∈ Ioo (α - 1) α) (ht' : t' ∈ Ioo (α - 1) α)
    (htt : t ≤ t') :
    ∃ s' : ℝ, 0 ≤ s' ∧
      isoCurve 1 (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem ht) : HS 2) s' =
        (pairPt (bdPt t') (bdPt α) (bdPt_ne_of_mem ht') : HS 2) ∧
      ∀ r ∈ Icc 0 s', ∃ t'' ∈ Icc t t', ∃ h : t'' ∈ Ioo (α - 1) α,
        isoCurve 1 (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem ht) : HS 2) r =
          (pairPt (bdPt t'') (bdPt α) (bdPt_ne_of_mem h) : HS 2) := by
  set σ := pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem ht) with hσ
  set τ' := pairPt (bdPt t') (bdPt α) (bdPt_ne_of_mem ht')
  have hσα : dsLabel (-1) neg_one_sq σ = bdPt α := dsLabel_neg_pairPt _ _ _
  have hL0 : leafAngle α (σ : HS 2) 0 = t := by
    refine leafAngle_eq hσα ht ?_
    have : isoCurvePt (one_pow 2) σ 0 = σ := Subtype.ext (isoCurve_zero 1 _)
    rw [this]; exact dsLabel_pairPt _ _ _
  have hmem : (τ' : HS 2) ∈ isoLeaf 1 (σ : HS 2) := by
    rw [mem_isoLeaf_iff_dsLabel (one_pow 2) σ τ']
    exact (dsLabel_neg_pairPt _ _ _).trans (dsLabel_neg_pairPt _ _ _).symm
  set s' := isoParam (σ : HS 2) (τ' : HS 2)
  have hs' : isoCurve 1 (σ : HS 2) s' = τ' := isoCurve_isoParam (one_pow 2) σ.2 hmem
  have hLs' : leafAngle α (σ : HS 2) s' = t' := by
    refine leafAngle_eq hσα ht' ?_
    have : isoCurvePt (one_pow 2) σ s' = τ' := Subtype.ext hs'
    rw [this]; exact dsLabel_pairPt _ _ _
  have hmono := strictMono_leafAngle σ α
  refine ⟨s', ?_, hs', fun r hr => ?_⟩
  · by_contra hneg
    push Not at hneg
    have := hmono hneg
    rw [hL0, hLs'] at this
    linarith
  · refine ⟨leafAngle α (σ : HS 2) r, ⟨?_, ?_⟩, leafAngle_mem σ α r, ?_⟩
    · rw [← hL0]; exact hmono.monotone hr.1
    · rw [← hLs']; exact hmono.monotone hr.2
    · have e := eq_pairPt (σ := isoCurvePt (one_pow 2) σ r) (bdPt_ne_of_mem (leafAngle_mem σ α r))
        (dsLabel_isoCurvePt hσα r) ((dsLabel_neg_isoCurvePt (one_pow 2) σ r).trans hσα)
      exact congrArg Subtype.val e

/-! ## 3. Arcs of the surgered surface -/

/-- `max a (min r b)`. -/
def clampI (a b r : ℝ) : ℝ := max a (min r b)

theorem clampI_mem {a b : ℝ} (hab : a ≤ b) (r : ℝ) : clampI a b r ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem clampI_of_mem {a b r : ℝ} (hr : r ∈ Icc a b) : clampI a b r = r := by
  simp only [clampI, min_eq_left hr.2, max_eq_right hr.1]

theorem continuous_clampI (a b : ℝ) : Continuous (clampI a b) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem monotone_clampI (a b : ℝ) : Monotone (clampI a b) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

/-- **A future arc of `HS²` restricted to an open set**: the segment `[0, s′]` of the future
`1`-leaf of `σ`, when it lies in `U`. -/
theorem isoFutArc_restrictTo (U : Opens (HS 2)) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    {s' : ℝ} (hs' : 0 ≤ s') (hU : ∀ r ∈ Icc 0 s', isoCurve 1 σ r ∈ U) :
    ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo U).IsoFutArc 1
      ⟨σ, by simpa [isoCurve_zero] using hU 0 ⟨le_rfl, hs'⟩⟩
      ⟨isoCurve 1 σ s', hU s' ⟨hs', le_rfl⟩⟩ := by
  set c : ℝ → U := fun r => ⟨isoCurve 1 σ (clampI 0 s' r), hU _ (clampI_mem hs' r)⟩ with hcdef
  have hc : Continuous c :=
    ((continuous_isoCurve (one_pow 2) hσ).comp (continuous_clampI 0 s')).subtype_mk _
  have h0 : c 0 = ⟨σ, by simpa [isoCurve_zero] using hU 0 ⟨le_rfl, hs'⟩⟩ :=
    Subtype.ext (by simp only [hcdef]; rw [clampI_of_mem ⟨le_rfl, hs'⟩, isoCurve_zero])
  have h1 : c s' = ⟨isoCurve 1 σ s', hU s' ⟨hs', le_rfl⟩⟩ :=
    Subtype.ext (by simp only [hcdef]; rw [clampI_of_mem ⟨hs', le_rfl⟩])
  rw [← h0, ← h1]
  set e : OpenPartialHomeomorph U (HS 2) :=
    (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr (s := U) ⟨c 0⟩
  have he : e ∈ ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo U).atlas :=
    ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, _, rfl⟩
  refine SingularHSStructure.isoFutArc_of_param (one_pow 2) he 1 hσ hs' hc.continuousOn
    (fun r _ => ?_) (fun r _ => ?_) ((monotone_clampI 0 s').monotoneOn _)
  · rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial
  · rw [one_smul]; rfl

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

theorem nonempty_V (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    Nonempty (V hζ hu₀ hP) :=
  ⟨⟨_, Or.inl (Or.inl (boost_leafPt0_mem_VMinus hζ hu₀))⟩⟩

attribute [local instance] nonempty_V

/-- `ι₂ : V → surgered`, the HS-isomorphism onto its image. -/
abbrev ι₂Hom (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    OpenPartialHomeomorph (V hζ hu₀ hP) (Space hζ hu₀ hP) :=
  (SingularChartStructure.isOpenEmbedding_glue_ι₂ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)).toOpenPartialHomeomorph _

theorem isIso_ι₂Hom (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo (V hζ hu₀ hP)).IsIso
      (surgered hζ hu₀ hP) (ι₂Hom hζ hu₀ hP) :=
  SingularChartStructure.isIso_glue_ι₂ (isIsoEmbedding_j₁ hζ hu₀) (isIsoEmbedding_j₂ hζ hu₀ hP)

/-- **A future arc of the strip `V`, read in the surgered surface.** -/
theorem isoFutLeafRel_ι₂ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {s' : ℝ} (hs' : 0 ≤ s')
    (hU : ∀ r ∈ Icc 0 s', isoCurve 1 σ r ∈ V hζ hu₀ hP) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨σ, by simpa [isoCurve_zero] using hU 0 ⟨le_rfl, hs'⟩⟩)
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨isoCurve 1 σ s', hU s' ⟨hs', le_rfl⟩⟩) := by
  have h := (isIso_ι₂Hom hζ hu₀ hP).isoFutLeafRel_of_isoFutArc (one_pow 2)
    (IsOpenEmbedding.toOpenPartialHomeomorph_source _ _) (isoFutArc_restrictTo _ hσ hs' hU)
  simpa only [ι₂Hom, IsOpenEmbedding.toOpenPartialHomeomorph_apply] using h

/-- The band `F₀ < F < F₀ + 2ζ` of `Ω`, open. -/
def band (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Opens (HSTorus ζ) :=
  ⟨{x | hsTorusF (u₀ : HS 2) < HSTorus.logF x ∧ HSTorus.logF x < hsTorusF (u₀ : HS 2) + 2 * ζ},
    (isOpen_lt continuous_const HSTorus.continuous_logF).inter
      (isOpen_lt HSTorus.continuous_logF continuous_const)⟩

/-- The band `F₀ < F < F₀ + 2ζ` misses the closed leaf `K` of the torus. -/
theorem orbitMk_notMem_K_of_band (hζ : 0 < ζ) {x : HSTorus ζ} (hx : x ∈ band ζ u₀) :
    orbitMk (Multiplicative ℤ) x ∉ K ζ u₀ := by
  rintro ⟨y, hy, hyx⟩
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx
  have hl := HSTorus.logF_smul n y
  rw [hn] at hl
  have hy0 : HSTorus.logF y = hsTorusF (u₀ : HS 2) := hsTorusF_of_mem_closure_leaf hy
  obtain ⟨h1, h2⟩ := hx
  rw [hl, hy0] at h1 h2
  have a : (0 : ℝ) < n.toAdd := by nlinarith
  have b : (n.toAdd : ℝ) < 1 := by nlinarith
  have a' : (0 : ℤ) < n.toAdd := by exact_mod_cast a
  have b' : n.toAdd < (1 : ℤ) := by exact_mod_cast b
  omega

/-- The band, read in the surgered surface: `x ↦ ι₁ (π x)`. -/
def bandMap (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (x : band ζ u₀) : Space hζ hu₀ hP :=
  Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨orbitMk (Multiplicative ℤ) (x : HSTorus ζ),
    orbitMk_notMem_K_of_band hζ x.2⟩

/-- `ι₁ : M₁ → surgered`, the HS-isomorphism onto its image. -/
abbrev ι₁Hom (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    [Nonempty (M₁ hζ hu₀)] :
    OpenPartialHomeomorph (M₁ hζ hu₀) (Space hζ hu₀ hP) :=
  (SingularChartStructure.isOpenEmbedding_glue_ι₁ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)).toOpenPartialHomeomorph _

theorem isIso_ι₁Hom (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    [Nonempty (M₁ hζ hu₀)] :
    ((hsTorusQuotient hζ).restrictTo (M₁ hζ hu₀)).IsIso (surgered hζ hu₀ hP) (ι₁Hom hζ hu₀ hP) :=
  SingularChartStructure.isIso_glue_ι₁ (isIsoEmbedding_j₁ hζ hu₀) (isIsoEmbedding_j₂ hζ hu₀ hP)

/-- **`bandMap` is, near every point, an HS-isomorphism**: the inclusion of the band in `Ω`, then
`π` (a local HS-isomorphism), then the inverse of the inclusion of `M₁`, then `ι₁`. -/
theorem exists_isIso_bandMap (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) (z : band ζ u₀) :
    ∃ ψ : OpenPartialHomeomorph (band ζ u₀) (Space hζ hu₀ hP), z ∈ ψ.source ∧
      (ψ : band ζ u₀ → Space hζ hu₀ hP) = bandMap hζ hu₀ hP ∧
      ((hsTorusStructure ζ).restrictTo (band ζ u₀)).IsIso (surgered hζ hu₀ hP) ψ := by
  haveI hM : Nonempty (M₁ hζ hu₀) := ⟨⟨_, orbitMk_notMem_K_of_band hζ z.2⟩⟩
  obtain ⟨ψ₀, hz₀, hψ₀, hiso₀⟩ := exists_isIso_hsTorusQuotient hζ (z : HSTorus ζ)
  set i₁ := (band ζ u₀).openPartialHomeomorphSubtypeCoe ⟨z⟩
  set i₂ := (M₁ hζ hu₀).openPartialHomeomorphSubtypeCoe hM
  have hmem : ∀ x : band ζ u₀, ψ₀ (x : HSTorus ζ) ∈ (M₁ hζ hu₀ : Set (Tor ζ)) := fun x => by
    rw [hψ₀]; exact orbitMk_notMem_K_of_band hζ x.2
  have hsymm : ∀ x : band ζ u₀, i₂.symm (ψ₀ (x : HSTorus ζ)) =
      ⟨orbitMk (Multiplicative ℤ) (x : HSTorus ζ), orbitMk_notMem_K_of_band hζ x.2⟩ := fun x => by
    have ht : ψ₀ (x : HSTorus ζ) ∈ i₂.target := by
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hmem x
    apply Subtype.ext
    have := i₂.right_inv ht
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] at this
    rw [this, hψ₀]
  refine ⟨i₁.trans (ψ₀.trans (i₂.symm.trans (ι₁Hom hζ hu₀ hP))), ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    refine ⟨trivial, ?_⟩
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
    exact ⟨hz₀, hmem z, trivial⟩
  · funext x
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [show (i₁ x : HSTorus ζ) = (x : HSTorus ζ) from rfl, hsymm x,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rfl
  · exact (SingularHSStructure.isIso_restrictTo _ _ ⟨z⟩).trans (hiso₀.trans
      ((SingularHSStructure.isIso_restrictTo _ _ hM).symm.trans (isIso_ι₁Hom hζ hu₀ hP)))

/-- The points of `HS²` over the band. -/
def InBand (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (σ : HS 2) : Prop :=
  σ ∈ hsTorusOmega ∧ hsTorusF (u₀ : HS 2) < hsTorusF σ ∧ hsTorusF σ < hsTorusF (u₀ : HS 2) + 2 * ζ

/-- A point of `HS²` over the band, as a point of the band. -/
def bandPt {σ : HS 2} (h : InBand ζ u₀ σ) : band ζ u₀ := ⟨HSTorus.mk ζ σ h.1, h.2⟩

/-- **A future arc over the band, read in the surgered surface.** -/
theorem isoFutLeafRel_band (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {s' : ℝ} (hs' : 0 ≤ s')
    (hU : ∀ r ∈ Icc 0 s', InBand ζ u₀ (isoCurve 1 σ r)) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (bandMap hζ hu₀ hP (bandPt (by simpa [isoCurve_zero] using hU 0 ⟨le_rfl, hs'⟩)))
      (bandMap hζ hu₀ hP (bandPt (hU s' ⟨hs', le_rfl⟩))) := by
  set c : ℝ → band ζ u₀ := fun r => bandPt (hU _ (clampI_mem hs' r)) with hcdef
  have hc : Continuous c := by
    have h1 : Continuous fun r => isoCurve 1 σ (clampI 0 s' r) :=
      (continuous_isoCurve (one_pow 2) hσ).comp (continuous_clampI 0 s')
    have h2 : Continuous fun r => (HSTorus.mk ζ _ (hU _ (clampI_mem hs' r)).1 : HSTorus ζ) :=
      h1.subtype_mk _
    exact h2.subtype_mk _
  have h0 : c 0 = bandPt (by simpa [isoCurve_zero] using hU 0 ⟨le_rfl, hs'⟩) :=
    Subtype.ext (HSTorus.ext (by
      show isoCurve 1 σ (clampI 0 s' 0) = σ
      rw [clampI_of_mem ⟨le_rfl, hs'⟩, isoCurve_zero]))
  have h1 : c s' = bandPt (hU s' ⟨hs', le_rfl⟩) :=
    Subtype.ext (HSTorus.ext (by
      show isoCurve 1 σ (clampI 0 s' s') = isoCurve 1 σ s'
      rw [clampI_of_mem ⟨hs', le_rfl⟩]))
  rw [← h0, ← h1]
  set e : OpenPartialHomeomorph (band ζ u₀) (HS 2) :=
    (hsTorusChart ζ (c 0 : HSTorus ζ)).subtypeRestr (s := band ζ u₀) ⟨c 0⟩
  have he : e ∈ ((hsTorusStructure ζ).restrictTo (band ζ u₀)).atlas :=
    ⟨_, hsTorusChart_mem ζ _, _, rfl⟩
  have harc : ((hsTorusStructure ζ).restrictTo (band ζ u₀)).IsoFutArc 1 (c 0) (c s') := by
    refine SingularHSStructure.isoFutArc_of_param (one_pow 2) he 1 hσ hs' hc.continuousOn
      (fun r _ => ?_) (fun r _ => ?_) ((monotone_clampI 0 s').monotoneOn _)
    · rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial
    · rw [one_smul]; rfl
  exact harc.map_of_locally (one_pow 2) fun z _ => exists_isIso_bandMap hζ hu₀ hP z

/-! ## 4. Labels over the arc `I`, in the window `]−1/4, 1/4[` -/

/-- The window `]−1/4, 1/4[` of lifted angles over the arc `I = {X > 0}`. -/
abbrev Win : Set ℝ := Ioo (-(1 / 4) : ℝ) (1 / 4)

theorem bdPlus_mem_closedDS (w : HS.piece 2 .bdPlus) : (w : HS 2) ∈ HS.closedDS :=
  HS.mem_closedDS_iff.2 (Or.inr (Or.inl w.2))

theorem lab_bdPlus (w : HS.piece 2 .bdPlus) : lab (w : HS 2) = rp1ToBdPlus.symm w := by
  apply rp1ToBdPlus.injective
  rw [rp1ToBdPlus_lab (bdPlus_mem_closedDS w), Homeomorph.apply_symm_apply]
  exact Subtype.ext (iota_of_mem_bdPlus (one_pow 2) w.2)

theorem lab_pairPt (w v : HS.piece 2 .bdPlus) (h : w ≠ v) :
    lab (pairPt w v h : HS 2) = rp1ToBdPlus.symm w := by
  apply rp1ToBdPlus.injective
  rw [rp1ToBdPlus_lab (mem_closedDS_of_mem_deSitter (pairPt w v h).2), Homeomorph.apply_symm_apply]
  exact dsLabel_pairPt w v h

/-- Over the window, `X > 0` and `F = angF`, read off the label. -/
theorem window_of_lab {σ : HS 2} (hσ : σ ∈ HS.closedDS) {t : ℝ} (hl : lab σ = RP1.proj t)
    (ht : t ∈ Win) : 0 < hsTorusX σ ∧ hsTorusF σ = angF t := by
  have hX : 0 < hsTorusX σ := by rw [hsTorusX_eq_lab hσ, hl, proj_re]; exact cos_pos_of_mem ht
  exact ⟨hX, by rw [hsTorusF_eq_kLog hσ hX.ne', hl, kLog_proj_im]⟩

theorem window_bdPt {t : ℝ} (ht : t ∈ Win) :
    0 < hsTorusX ((bdPt t : HS.piece 2 .bdPlus) : HS 2) ∧
      hsTorusF ((bdPt t : HS.piece 2 .bdPlus) : HS 2) = angF t :=
  window_of_lab (bdPlus_mem_closedDS _) (lab_bdPt t) ht

theorem window_pairPt {t : ℝ} (ht : t ∈ Win) (v : HS.piece 2 .bdPlus) (h : bdPt t ≠ v) :
    0 < hsTorusX (pairPt (bdPt t) v h : HS 2) ∧ hsTorusF (pairPt (bdPt t) v h : HS 2) = angF t :=
  window_of_lab (mem_closedDS_of_mem_deSitter (pairPt _ v h).2)
    (by rw [lab_pairPt, bdPt, Homeomorph.symm_apply_apply]) ht

/-- A photon over `I` has a lifted angle in the window. -/
theorem exists_window {w : HS.piece 2 .bdPlus} (hX : 0 < hsTorusX (w : HS 2)) :
    ∃ t ∈ Win, bdPt t = w := by
  rw [hsTorusX_eq_lab (bdPlus_mem_closedDS w)] at hX
  obtain ⟨t, ht, he⟩ := exists_proj_of_re_pos hX
  refine ⟨t, ht, ?_⟩
  rw [bdPt, he, lab_bdPlus, Homeomorph.apply_symm_apply]

theorem boost_inv (a : ℝ) : (HS.boost (1 : Fin 2) a)⁻¹ = HS.boost (1 : Fin 2) (-a) := by
  rw [inv_eq_iff_mul_eq_one, ← boost_one_add, add_neg_cancel, boost_one_zero]

theorem pairPt_mem_leaf (v : HS.piece 2 .bdPlus) (h : u₀ ≠ v) :
    (pairPt u₀ v h : HS 2) ∈ leaf u₀ :=
  ⟨mem_closedDS_of_mem_deSitter (pairPt u₀ v h).2, (pairPt u₀ v h).2, dsLabel_pairPt u₀ v h⟩

theorem pairPt_congr {w w' v v' : HS.piece 2 .bdPlus} (h : w ≠ v) (hw : w = w') (hv : v = v') :
    pairPt w v h = pairPt w' v' (hw ▸ hv ▸ h) := by
  subst hw hv; rfl

theorem hsTorusX_pairPt (w v : HS.piece 2 .bdPlus) (h : w ≠ v) :
    hsTorusX (pairPt w v h : HS 2) = hsTorusX (w : HS 2) := by
  rw [hsTorusX_eq_lab (mem_closedDS_of_mem_deSitter (pairPt w v h).2), lab_pairPt,
    hsTorusX_eq_lab (bdPlus_mem_closedDS w), lab_bdPlus]

/-! ## 5. The first return map along future `1`-leaves -/

/-- **The exit arc**: the closed arc of `∂ℍ²₊` from `u₀` to `B_ζ u₀` over `I`
(`X > 0`, `F₀ ≤ F ≤ F₀ + 2ζ`). -/
def exitArc (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Set (HS 2) :=
  {w | w ∈ HS.closedDS ∧ 0 < hsTorusX w ∧ hsTorusF (u₀ : HS 2) ≤ hsTorusF w ∧
    hsTorusF w ≤ hsTorusF (u₀ : HS 2) + 2 * ζ}

theorem boost_smul_u₀ (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    0 < hsTorusX ((HS.boost (1 : Fin 2) ζ • u₀ : HS.piece 2 .bdPlus) : HS 2) ∧
      hsTorusF ((HS.boost (1 : Fin 2) ζ • u₀ : HS.piece 2 .bdPlus) : HS 2) =
        hsTorusF (u₀ : HS 2) + 2 * ζ := by
  have hc := bdPlus_mem_closedDS u₀
  rw [coe_smul_piece]
  obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost ζ hc
  exact ⟨by rw [hcX]; positivity,
    hsTorusF_boost ζ ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hu₀.ne')⟩

theorem boost_smul_mem_exitArc (hζ : 0 ≤ ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    ((HS.boost (1 : Fin 2) ζ • u₀ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀ := by
  obtain ⟨hX, hF⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  exact ⟨bdPlus_mem_closedDS _, hX, by rw [hF]; linarith, hF.le⟩

/-- Off the exit arc, the return label `B_ζ⁻¹ P v` is not `u₀`. -/
theorem returnLabel_ne (hζ : 0 ≤ ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {v : HS.piece 2 .bdPlus}
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v ≠ u₀ := fun h => by
  have e : P • v = HS.boost (1 : Fin 2) ζ • u₀ := by rw [← h, smul_inv_smul]
  rw [e] at hexit
  exact hexit (boost_smul_mem_exitArc hζ hu₀)

/-- **The point `ℓpt v` of the cut leaf** with `ι₋₁ = v` (`ι₁ = u₀`), as a point of the strip. -/
def ℓV (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    (v : HS.piece 2 .bdPlus) (hv : v ≠ u₀) : V hζ hu₀ hP :=
  ⟨(pairPt u₀ v hv.symm : HS 2), Or.inl (Or.inr (pairPt_mem_leaf v hv.symm))⟩

/-- **The first return map along future `1`-leaves** (the proof of `bbsprop:hyphyp`, l.2136, read on
the surgered surface of `bbsrem:pospos`): for `v ≠ u₀` with `P v` off the exit arc, the future
`1`-leaf of the surgered surface from the point of the cut leaf with `ι₋₁ = v` reaches the point
with `ι₋₁ = B_ζ⁻¹ P v`. -/
theorem leafReturn (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        (ℓV hζ hu₀ hP ((HS.boost (1 : Fin 2) ζ)⁻¹ • P • v) (returnLabel_ne hζ.le hu₀ hexit))) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  set B := HS.boost (1 : Fin 2) ζ with hBdef
  have hu₀c := bdPlus_mem_closedDS u₀
  -- the lifted angles `t₀` of `u₀`, `t₂` of `B u₀`
  obtain ⟨t₀, ht₀, ht₀u⟩ := exists_window hu₀
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := exists_window hX2
  have hF₂ : angF t₂ = F₀ + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have ht02 : t₀ < t₂ := (strictMonoOn_angF.lt_iff_lt ht₀ ht₂).1 (by linarith)
  have hmono := strictMonoOn_angF
  -- `v = bdPt α`, `P v = bdPt β`, `B⁻¹ P v = bdPt γ`, all three in `]t₀, t₀ + 1[`
  obtain ⟨α, hα, hαv⟩ := exists_bdPt_eq (a := t₀) (w := v) (by rw [ht₀u]; exact hv)
  have hPu : P • u₀ = u₀ := Subtype.ext hP
  have hPv : P • v ≠ bdPt t₀ := by
    rw [ht₀u]; intro h; exact hv (smul_left_cancel P (h.trans hPu.symm))
  obtain ⟨β, hβ, hβv⟩ := exists_bdPt_eq hPv
  have ht2β : t₂ < β := by
    by_contra hle
    push Not at hle
    have hβw : β ∈ Win := ⟨by linarith [ht₀.1, hβ.1], by linarith [ht₂.2]⟩
    obtain ⟨hX, hF⟩ := window_bdPt hβw
    apply hexit
    rw [← hβv]
    refine ⟨bdPlus_mem_closedDS _, hX, ?_, ?_⟩ <;> rw [hF]
    · show F₀ ≤ angF β
      rw [← hF₀]; exact (hmono ht₀ hβw hβ.1).le
    · show angF β ≤ F₀ + 2 * ζ
      rw [← hF₂]; exact hmono.monotoneOn hβw ht₂ hle
  set v' := B⁻¹ • P • v with hv'def
  have hv' : v' ≠ u₀ := returnLabel_ne hζ.le hu₀ hexit
  obtain ⟨γ, hγ, hγv⟩ := exists_bdPt_eq (a := t₀) (w := v') (by rw [ht₀u]; exact hv')
  -- the first arc: from `t₀` to `t₁` on the leaf over `v`, in `V`
  obtain ⟨δ, hδ, hside⟩ := side hζ hu₀ hP
  set tm := min α t₂ with htmdef
  have htm : t₀ < tm := lt_min hα.1 ht02
  have htmw : tm ∈ Win := ⟨by linarith [ht₀.1], lt_of_le_of_lt (min_le_right _ _) ht₂.2⟩
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  set m := min (min δ ζ) (angF tm - F₀) with hmdef
  have hm : 0 < m := lt_min (lt_min hδ hζ) (by have := hmono ht₀ htmw htm; linarith)
  have hm1 : m ≤ min δ ζ := min_le_left _ _
  have hm2 : m ≤ angF tm - F₀ := min_le_right _ _
  obtain ⟨t₁, ht₁, ht₁F⟩ := intermediate_value_Ioo htm.le (continuousOn_angF.mono (hsubW ht₀ htmw))
    (show F₀ + m / 2 ∈ Ioo (angF t₀) (angF tm) from ⟨by linarith, by linarith⟩)
  have ht₁w : t₁ ∈ Win := hsubW ht₀ htmw ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₁α : t₁ < α := lt_of_lt_of_le ht₁.2 (min_le_left _ _)
  have hα0 : t₀ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2], hα.1⟩
  have hα1 : t₁ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2, ht₁.1], ht₁α⟩
  have hVP : ∀ (t : ℝ) (h : t ∈ Ioo (α - 1) α), t₀ < t → t ≤ t₁ →
      (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ∈ VPlus ζ u₀ P := by
    intro t h h0 h1
    have htw : t ∈ Win := hsubW ht₀ ht₁w ⟨h0.le, h1⟩
    obtain ⟨hX, hF⟩ := window_pairPt htw _ (bdPt_ne_of_mem h)
    have hd := (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h)).2
    have hlo : F₀ < hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) := by
      rw [hF, ← hF₀]; exact hmono ht₀ htw h0
    have hhi : hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ≤ F₀ + m / 2 := by
      rw [hF, ← ht₁F]; exact hmono.monotoneOn htw ht₁w h1
    obtain ⟨r1, r2, r3⟩ := hside _ hd hX hlo (by linarith [min_le_left δ ζ])
    exact ⟨⟨hd, hX, hlo, by linarith [min_le_right δ ζ]⟩,
      ⟨(HS.smul_mem_piece_iff P).2 hd, r1, r2, r3⟩⟩
  obtain ⟨s₁, hs₁0, hs₁, hr₁⟩ := exists_leaf_param hα0 hα1 ht₁.1.le
  have hV1 : ∀ r ∈ Icc 0 s₁,
      isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) r ∈ V hζ hu₀ hP := by
    intro r hr
    obtain ⟨t, ht, htm', he⟩ := hr₁ r hr
    rw [he]
    rcases eq_or_lt_of_le ht.1 with h | h
    · subst h
      exact Or.inl (Or.inr ⟨mem_closedDS_of_mem_deSitter (pairPt _ _ _).2, (pairPt _ _ _).2,
        (dsLabel_pairPt _ _ _).trans ht₀u⟩)
    · exact Or.inr (hVP t htm' h ht.2)
  have A1 := isoFutLeafRel_ι₂ hζ hu₀ hP (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0)).2 hs₁0 hV1
  -- the twist: `ι₂ σ₁ = ι₁ (π (P σ₁))`, and `P σ₁` lies on the leaf over `P v = bdPt β`
  set σ₁ := pairPt (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1) with hσ₁def
  have hσ₁P : (σ₁ : HS 2) ∈ VPlus ζ u₀ P := hVP t₁ hα1 ht₁.1 le_rfl
  have hPσ₁ := smul_pairPt P (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1)
  have hX1 : 0 < hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
    have e : hsTorusX ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) =
        hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hPσ₁, hsTorusX_pairPt]
    rw [← e]; exact hσ₁P.2.2.1
  obtain ⟨ta, htaw, htau⟩ := exists_window hX1
  have hne1 : P • bdPt t₁ ≠ P • bdPt α := fun e => bdPt_ne_of_mem hα1 (smul_left_cancel P e)
  have hFa : hsTorusF (pairPt (P • bdPt t₁) (P • bdPt α) hne1 : HS 2) = angF ta := by
    have hne2 : bdPt ta ≠ P • bdPt α := by rw [htau]; exact hne1
    have := (window_pairPt htaw (P • bdPt α) hne2).2
    rwa [pairPt_congr hne2 htau (rfl : P • bdPt α = P • bdPt α)] at this
  have hFa1 : F₀ < angF ta ∧ angF ta < F₀ + ζ := by
    have h2 : F₀ < hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) ∧
        hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) < F₀ + ζ := hσ₁P.2.2.2
    rw [hPσ₁, hFa] at h2
    exact h2
  have hta0 : t₀ < ta := (hmono.lt_iff_lt ht₀ htaw).1 (by linarith [hFa1.1])
  have hta2 : ta < t₂ := (hmono.lt_iff_lt htaw ht₂).1 (by linarith [hFa1.2])
  have hβa : ta ∈ Ioo (β - 1) β := ⟨by linarith [hβ.2], by linarith⟩
  set τa := pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) with hτadef
  have hPσ₁τ : P • σ₁ = τa := by
    rw [hPσ₁]
    exact pairPt_congr _ htau.symm (by rw [hαv, hβv])
  -- the second arc: from `ta` to `tb` on the leaf over `P v`, over the band of the torus
  obtain ⟨tb, htb, htbF⟩ := intermediate_value_Ioo ht02.le (continuousOn_angF.mono (hsubW ht₀ ht₂))
    (show F₀ + 3 * ζ / 2 ∈ Ioo (angF t₀) (angF t₂) from
      ⟨by rw [hF₀]; linarith, by rw [hF₂]; linarith⟩)
  have htbw : tb ∈ Win := hsubW ht₀ ht₂ ⟨htb.1.le, htb.2.le⟩
  have hab : ta < tb := (hmono.lt_iff_lt htaw htbw).1 (by linarith [hFa1.2])
  have hβb : tb ∈ Ioo (β - 1) β := ⟨by linarith [hβ.2, htb.1], by linarith [htb.2]⟩
  obtain ⟨s₂, hs₂0, hs₂, hr₂⟩ := exists_leaf_param hβa hβb hab.le
  have hU2 : ∀ r ∈ Icc 0 s₂, InBand ζ u₀ (isoCurve 1 (τa : HS 2) r) := by
    intro r hr
    obtain ⟨t, ht, htm', he⟩ := hr₂ r hr
    rw [he]
    have htw : t ∈ Win := hsubW htaw htbw ht
    obtain ⟨hX, hF⟩ := window_pairPt htw _ (bdPt_ne_of_mem htm')
    refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hX.ne', ?_, ?_⟩ <;> rw [hF]
    · show F₀ < angF t
      linarith [hFa1.1, hmono.monotoneOn htaw htw ht.1]
    · show angF t < F₀ + 2 * ζ
      linarith [hmono.monotoneOn htw htbw ht.2]
  have A2 := isoFutLeafRel_band hζ hu₀ hP τa.2 hs₂0 hU2
  have E2 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      ⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ =
      bandMap hζ hu₀ hP (bandPt (by simpa [isoCurve_zero] using hU2 0 ⟨le_rfl, hs₂0⟩)) := by
    have e1 : (⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ : V hζ hu₀ hP) = j₂ hζ hu₀ hP ⟨σ₁, Or.inr hσ₁P⟩ := Subtype.ext hs₁
    rw [e1, ι₂_eq_ι₁_of_VPlus hζ hu₀ hP hσ₁P]
    refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    refine congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext ?_)
    show P • (σ₁ : HS 2) = (τa : HS 2)
    exact congrArg Subtype.val hPσ₁τ
  -- back to the strip: `ρ = B⁻¹ τb ∈ V₋`, and `π τb = π ρ`
  set τb := pairPt (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb) with hτbdef
  have hτb := window_pairPt htbw (bdPt β) (bdPt_ne_of_mem hβb)
  have hτbc := mem_closedDS_of_mem_deSitter τb.2
  have hτbΩ : (τb : HS 2) ∈ hsTorusOmega :=
    (mem_hsTorusOmega_iff_of_mem_closedDS hτbc).2 hτb.1.ne'
  set ρ := B⁻¹ • τb with hρdef
  have hρF : hsTorusF (ρ : HS 2) = F₀ - ζ / 2 := by
    rw [hρdef, coe_smul_piece, hBdef, boost_inv, hsTorusF_boost _ hτbΩ, hτb.2, htbF]; ring
  have hρX : 0 < hsTorusX (ρ : HS 2) := by
    rw [hρdef, coe_smul_piece, hBdef, boost_inv]
    obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (-ζ) hτbc
    rw [hcX]; exact mul_pos hc hτb.1
  have hρV : (ρ : HS 2) ∈ VMinus ζ u₀ :=
    ⟨ρ.2, hρX, by show F₀ - ζ < _; rw [hρF]; linarith, by show _ < F₀; rw [hρF]; linarith⟩
  have E4 : bandMap hζ hu₀ hP (bandPt (hU2 s₂ ⟨hs₂0, le_rfl⟩)) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨(ρ : HS 2), Or.inl (Or.inl hρV)⟩ := by
    have h := Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hu₀ (P := P)) (j₂ := j₂ hζ hu₀ hP)
      (⟨(ρ : HS 2), Or.inl hρV⟩ : W ζ u₀ P)
    refine Eq.trans ?_ h
    refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    rw [j₁_of_VMinus hζ hu₀ (w := ⟨(ρ : HS 2), Or.inl hρV⟩) hρV]
    have e : (bandPt (hU2 s₂ ⟨hs₂0, le_rfl⟩) : HSTorus ζ) =
        (Multiplicative.ofAdd (1 : ℤ)) • HSTorus.mk ζ (ρ : HS 2) (strip_subset_omega _ _ hρV) := by
      apply HSTorus.ext
      rw [HSTorus.val_smul]
      show isoCurve 1 (τa : HS 2) s₂ =
        HS.boost (1 : Fin 2) ((Multiplicative.ofAdd (1 : ℤ)).toAdd * ζ) •
        (ρ : HS 2)
      rw [hs₂, toAdd_ofAdd, Int.cast_one, one_mul, hρdef, coe_smul_piece, hBdef, smul_inv_smul]
    show orbitMk (Multiplicative ℤ) (bandPt (hU2 s₂ ⟨hs₂0, le_rfl⟩) : HSTorus ζ) = _
    rw [e, orbitMk_smul]
  -- the third arc: from `tc` to `t₀` on the leaf over `v' = B⁻¹ P v`, in `V`
  have hρpair := smul_pairPt B⁻¹ (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb)
  have hXc : 0 < hsTorusX ((B⁻¹ • bdPt tb : HS.piece 2 .bdPlus) : HS 2) := by
    have e : hsTorusX (ρ : HS 2) = hsTorusX ((B⁻¹ • bdPt tb : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hρdef, hρpair, hsTorusX_pairPt]
    rw [← e]; exact hρX
  obtain ⟨tc, htcw, htcu⟩ := exists_window hXc
  have hβγ : B⁻¹ • bdPt β = bdPt γ := by rw [hβv, hγv]
  have hne3 : bdPt tc ≠ bdPt γ := by
    rw [htcu, ← hβγ]; exact fun e => bdPt_ne_of_mem hβb (smul_left_cancel _ e)
  have hρ' : ρ = pairPt (bdPt tc) (bdPt γ) hne3 := by
    rw [hρdef, hρpair]; exact pairPt_congr _ htcu.symm hβγ
  have hFc : angF tc = F₀ - ζ / 2 := by
    rw [← hρF, hρ', (window_pairPt htcw _ hne3).2]
  have htc0 : tc < t₀ := (hmono.lt_iff_lt htcw ht₀).1 (by rw [hFc, hF₀]; linarith)
  have hγc : tc ∈ Ioo (γ - 1) γ := by
    refine ⟨?_, by linarith [hγ.1]⟩
    by_contra hle
    push Not at hle
    have hγw : γ - 1 ∈ Win := hsubW htcw ht₀ ⟨hle, by linarith [hγ.2]⟩
    have hv'γ : v' = bdPt (γ - 1) := by
      rw [← hγv]; exact bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
    obtain ⟨hX, hF⟩ := window_bdPt hγw
    rw [← hv'γ] at hX hF
    have hFlo : F₀ - ζ / 2 ≤ angF (γ - 1) := by rw [← hFc]; exact hmono.monotoneOn htcw hγw hle
    have hFhi : angF (γ - 1) < F₀ := by rw [← hF₀]; exact hmono hγw ht₀ (by linarith [hγ.2])
    have hv'c := bdPlus_mem_closedDS v'
    have hPvB : P • v = B • v' := by rw [hv'def, smul_inv_smul]
    apply hexit
    rw [hPvB, coe_smul_piece, hBdef]
    obtain ⟨c, hc, hcX⟩ := hsTorusX_boost ζ hv'c
    have hFB := hsTorusF_boost ζ ((mem_hsTorusOmega_iff_of_mem_closedDS hv'c).2 hX.ne')
    refine ⟨(HS.smul_mem_closedDS_iff _).2 hv'c, by rw [hcX]; exact mul_pos hc hX, ?_, ?_⟩
    · show F₀ ≤ _
      rw [hFB, hF]; linarith
    · show _ ≤ F₀ + 2 * ζ
      rw [hFB, hF]; linarith
  have hγ0 : t₀ ∈ Ioo (γ - 1) γ := ⟨by linarith [hγ.2], hγ.1⟩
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
  -- the chain
  have E0 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨(pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2),
          by simpa [isoCurve_zero] using hV1 0 ⟨le_rfl, hs₁0⟩⟩ :=
    congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext
      (show (pairPt u₀ v hv.symm : HS 2) = (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2)
        from congrArg Subtype.val (pairPt_congr _ ht₀u.symm hαv.symm)))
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
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v' hv') := by
    refine congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    show _ = (pairPt u₀ v' hv'.symm : HS 2)
    exact hs₃.trans (congrArg Subtype.val (pairPt_congr _ ht₀u hγv))
  rw [E0]
  rw [E2] at A1
  rw [E4, E3] at A2
  rw [E5] at A3
  exact SingularHSStructure.isoFutLeafRel_trans A1 (SingularHSStructure.isoFutLeafRel_trans A2 A3)

/-! ## 6. The return map in `ℝP¹`, and in the frame of `GX.Pospos` -/

/-- `[[cosh(ζ/2), sinh(ζ/2)], [sinh(ζ/2), cosh(ζ/2)]]`, a lift of the torus' boost `B_ζ`. -/
def boostSL1 (ζ : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cosh (ζ / 2), Real.sinh (ζ / 2); Real.sinh (ζ / 2), Real.cosh (ζ / 2)], by
    rw [Matrix.det_fin_two_of]; nlinarith [Real.cosh_sq_sub_sinh_sq (ζ / 2)]⟩

/-- **`B_ζ = HS.boost 1 ζ` is the image of `boostSL1 ζ`.** -/
theorem spinLorentz_boostSL1 (ζ : ℝ) : spinLorentz (boostSL1 ζ) = HS.boost (1 : Fin 2) ζ := by
  have h1 : Real.cosh (ζ / 2) ^ 2 + Real.sinh (ζ / 2) ^ 2 = Real.cosh ζ := by
    have := Real.cosh_two_mul (ζ / 2)
    rw [show 2 * (ζ / 2) = ζ by ring] at this
    rw [this]
  have h2 : 2 * Real.sinh (ζ / 2) * Real.cosh (ζ / 2) = Real.sinh ζ := by
    have := Real.sinh_two_mul (ζ / 2)
    rw [show 2 * (ζ / 2) = ζ by ring] at this
    rw [this]
  have h3 := Real.cosh_sq_sub_sinh_sq (ζ / 2)
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  show spinLinL (boostSL1 ζ) v = _
  rw [HS.boost_apply]
  apply mink3_ext
  · simp [spinLinL, boostSL1, spinL_apply]
    linear_combination v.1 * h1 + v.2 1 * h2 - (v.2 0 / 2) * h3
  · simp [spinLinL, boostSL1, spinL_apply]
    linear_combination (v.2 0 / 2) * h3
  · simp [spinLinL, boostSL1, spinL_apply]
    linear_combination v.1 * h2 + v.2 1 * h1

/-- `C = (1/√2) [[1, −1], [1, 1]]`: `[z : 1] = C [a : b]` with `z = (a − b)/(a + b)`, the affine
coordinate of `GX.Pospos.pt` (`GX.PosposGlue.kLog_mk_im`, `GX.PosposGlue.slUpper_conj_eq`). -/
def frameC : SL(2, ℝ) :=
  ⟨!![(√2)⁻¹, -(√2)⁻¹; (√2)⁻¹, (√2)⁻¹], by
    rw [Matrix.det_fin_two_of]
    have h : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h0 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp
    linarith⟩

theorem slUpper_mul (a b : ℝ) : slUpper a * slUpper b = slUpper (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slUpper, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem slUpper_inv (a : ℝ) : (slUpper a)⁻¹ = slUpper (-a) := by
  rw [inv_eq_iff_mul_eq_one, slUpper_mul, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slUpper]

/-- **The matrix identity**: `C · U(2λ) · B̃_ζ = R_{−λ} · C`, `R_{−λ} = GX.Pospos.R ζ 1 (−λ)`
(`P_{−λ} S` at `z₀ = 1`). -/
theorem frameC_mul_eq (ζ l : ℝ) :
    frameC * (slUpper (2 * l) * boostSL1 ζ) = Pospos.R ζ 1 (-l) * frameC := by
  have hc := Real.cosh_eq (ζ / 2)
  have hs := Real.sinh_eq (ζ / 2)
  have he : Real.exp (-(ζ / 2)) * Real.exp (ζ / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameC, slUpper, boostSL1, Pospos.R, Pospos.P, Pospos.S, Matrix.mul_apply,
      Fin.sum_univ_two, hc, hs] <;> ring

/-- **The future first return, conjugate to `R_{−λ}⁻¹`**: `C · (B̃_ζ⁻¹ U(−2λ)) · C⁻¹ = R_{−λ}⁻¹`. -/
theorem frameC_conj_return (ζ l : ℝ) :
    frameC * ((boostSL1 ζ)⁻¹ * slUpper (-(2 * l))) * frameC⁻¹ = (Pospos.R ζ 1 (-l))⁻¹ := by
  have h := frameC_mul_eq ζ l
  have h' : Pospos.R ζ 1 (-l) = frameC * (slUpper (2 * l) * boostSL1 ζ) * frameC⁻¹ := by
    rw [h, mul_inv_cancel_right]
  rw [h', ← slUpper_inv]
  group

theorem spinLorentz_smul_bdPlus (g : SL(2, ℝ)) (w : RP1) :
    spinLorentz g • rp1ToBdPlus w = rp1ToBdPlus (g • w) :=
  Subtype.ext (spinLorentz_smul_rp1ToBdPlus g w)

/-- **The return label in `ℝP¹`**, for `P = parab λ`: the label of `B_ζ⁻¹ P v` is that of `v` moved
by `C⁻¹ R_{−λ}⁻¹ C`. In the coordinate `w ↦ C · w` of `GX.Pospos` the future first return map is
`R_{−λ}⁻¹` (and the past one `R_{−λ} = GX.Pospos.R ζ 1 (−λ)`). -/
theorem returnLabel_rp1 (ζ l : ℝ) (v : HS.piece 2 .bdPlus) :
    rp1ToBdPlus.symm ((HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v) =
      (frameC⁻¹ * (Pospos.R ζ 1 (-l))⁻¹ * frameC) • rp1ToBdPlus.symm v := by
  have hg : (frameC⁻¹ * (Pospos.R ζ 1 (-l))⁻¹ * frameC) = (boostSL1 ζ)⁻¹ * slUpper (-(2 * l)) := by
    rw [← frameC_conj_return]; group
  rw [hg, ← spinLorentz_boostSL1, ← map_inv, PosposGlue.parab]
  conv_lhs => rw [← Homeomorph.apply_symm_apply rp1ToBdPlus v]
  rw [spinLorentz_smul_bdPlus, spinLorentz_smul_bdPlus, Homeomorph.symm_apply_apply, mul_smul]

/-! ## 7. Instances -/

/-- **The hypothesis of `GX.PosposLeaf.hsTorusF_isoCurve_lt` is met**: on the future `1`-leaf over
`bdPt (1/2) = [(1, −1, 0)]` through the point with `ι₁ = u₀ = bdPt 0`, the leaf stays over `I` on a
non-trivial parameter interval, along which `F` increases. -/
theorem hsTorusF_isoCurve_lt_instance :
    ∃ σ : HS.piece 2 .deSitter, ∃ s' : ℝ, 0 < s' ∧
      (∀ r ∈ Icc 0 s', 0 < hsTorusX (isoCurve 1 (σ : HS 2) r)) ∧
        hsTorusF (isoCurve 1 (σ : HS 2) 0) < hsTorusF (isoCurve 1 (σ : HS 2) s') := by
  have h0 : (0 : ℝ) ∈ Ioo (1 / 2 - 1) (1 / 2) := by norm_num
  have h1 : (1 / 8 : ℝ) ∈ Ioo (1 / 2 - 1) (1 / 2) := by norm_num
  obtain ⟨s', hs'0, hs', hr₀⟩ := exists_leaf_param h0 h1 (by norm_num)
  have hX : ∀ r ∈ Icc 0 s',
      0 < hsTorusX (isoCurve 1 (pairPt (bdPt 0) (bdPt (1 / 2)) (bdPt_ne_of_mem h0) : HS 2) r) := by
    intro r hr
    obtain ⟨t, ht, htm, he⟩ := hr₀ r hr
    rw [he]
    exact (window_pairPt ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ _).1
  have hpos : 0 < s' := by
    rcases eq_or_lt_of_le hs'0 with h | h
    · exfalso
      rw [← h, isoCurve_zero] at hs'
      have := congrArg (dsLabel 1 (one_pow 2)) (Subtype.ext hs')
      rw [dsLabel_pairPt, dsLabel_pairPt] at this
      have := eq_of_bdPt_eq this (by norm_num) (by norm_num)
      norm_num at this
    · exact h
  exact ⟨_, s', hpos, hX, hsTorusF_isoCurve_lt _ hpos hX⟩

/-- The photon `v₅ = [(1, 99/101, 20/101)]`, the label `[10 : 1]`. -/
def vFive : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.mk ⟨10, 1⟩)

theorem vFive_ne_zero : (⟨10, 1⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h; norm_num at this

theorem hsTorusX_vFive : 0 < hsTorusX (vFive : HS 2) := by
  rw [vFive, hsTorusX_rp1ToBdPlus, mk_re vFive_ne_zero]; norm_num

theorem vFive_ne : vFive ≠ baseU := fun h => by
  have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusY (w : HS 2)) h
  simp only [vFive, baseU, hsTorusY_rp1ToBdPlus, mk_im vFive_ne_zero] at this
  norm_num at this

theorem parab_five_smul_vFive : PosposGlue.parab 5 • vFive = rp1ToBdPlus (RP1.mk ⟨0, 1⟩) := by
  rw [vFive, PosposGlue.parab, spinLorentz_smul_bdPlus, slUpper_smul_mk _ vFive_ne_zero]
  congr 2
  apply Complex.ext <;> norm_num

theorem hsTorusX_parab_five_smul_vFive :
    hsTorusX ((PosposGlue.parab 5 • vFive : HS.piece 2 .bdPlus) : HS 2) = -1 := by
  have h0 : (⟨0, 1⟩ : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; norm_num at this
  rw [parab_five_smul_vFive, hsTorusX_rp1ToBdPlus, mk_re h0]; norm_num

theorem vFive_exit :
    ((PosposGlue.parab 5 • vFive : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU := fun h => by
  have := h.2.1
  rw [hsTorusX_parab_five_smul_vFive] at this
  norm_num at this

/-- **Instance of the return** (`ζ = 1`, `u₀ = [1 : 0]`, `P = PosposGlue.parab 5`, `v = [10 : 1]`):
`P v` is off
the exit arc (`X (P v) = −1`), the future `1`-leaf of the surgered surface from `ℓpt v` reaches
`ℓpt (B₁⁻¹ P v)`, and the two points are distinct (`X (B₁⁻¹ P v) < 0 < X v`). -/
theorem leafReturn_five_instance :
    (surgered one_pos hsTorusX_baseU (parab_smul_baseU 5)).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ one_pos hsTorusX_baseU)
        (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
        (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) vFive vFive_ne))
      (Causal.Gluing.ι₂ (j₁ one_pos hsTorusX_baseU)
        (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
        (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5)
          ((HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 5 • vFive)
          (returnLabel_ne zero_le_one hsTorusX_baseU vFive_exit))) ∧
    Causal.Gluing.ι₂ (j₁ one_pos hsTorusX_baseU)
        (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
        (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5) vFive vFive_ne) ≠
      Causal.Gluing.ι₂ (j₁ one_pos hsTorusX_baseU)
        (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
        (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 5)
          ((HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 5 • vFive)
          (returnLabel_ne zero_le_one hsTorusX_baseU vFive_exit)) := by
  refine ⟨leafReturn one_pos hsTorusX_baseU (parab_smul_baseU 5) vFive_ne vFive_exit, fun h => ?_⟩
  have h1 := (SingularChartStructure.isOpenEmbedding_glue_ι₂
    (isIsoEmbedding_j₁ one_pos hsTorusX_baseU)
    (isIsoEmbedding_j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))).injective h
  have h2 : pairPt baseU vFive vFive_ne.symm =
      pairPt baseU ((HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 5 • vFive)
        (returnLabel_ne zero_le_one hsTorusX_baseU vFive_exit).symm :=
    Subtype.ext (congrArg (fun x : V one_pos hsTorusX_baseU (parab_smul_baseU 5) => (x : HS 2)) h1)
  have h3 := congrArg (dsLabel (-1) neg_one_sq) h2
  rw [dsLabel_neg_pairPt, dsLabel_neg_pairPt] at h3
  have hX := hsTorusX_vFive
  rw [h3, coe_smul_piece, boost_inv] at hX
  obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (-1) (bdPlus_mem_closedDS (PosposGlue.parab 5 • vFive))
  rw [hcX, hsTorusX_parab_five_smul_vFive] at hX
  linarith

/-! ## 8. The exit arc in the frame of `GX.Pospos` -/

theorem frameC_smul_mk {z : ℂ} (hz : z ≠ 0) :
    frameC • RP1.mk z = RP1.mk ⟨(√2)⁻¹ * (z.re - z.im), (√2)⁻¹ * (z.re + z.im)⟩ := by
  rw [RP1.sl_smul_mk _ hz, slLin_apply]
  congr 1
  apply Complex.ext <;> simp [frameC] <;> ring

theorem log_ratio {a b : ℝ} (hab : a + b ≠ 0) (hab' : a - b ≠ 0) :
    Real.log ((a + b) ^ 2 / (a - b) ^ 2) = -(2 * Real.log ((a - b) / (a + b))) := by
  rw [show (a + b) ^ 2 / (a - b) ^ 2 = (((a - b) / (a + b)) ^ 2)⁻¹ by field_simp, Real.log_inv,
    Real.log_pow]
  push_cast; ring

/-- **For `u₀ = [1 : 0]`, the exit arc is `C⁻¹ (pt '' [e^{−ζ}, 1])`**: in the affine coordinate of
`GX.Pospos`, the arc from `u₀ = pt 1` to `B_ζ u₀ = pt e^{−ζ}`. -/
theorem mem_exitArc_baseU_iff (ζ : ℝ) (w : RP1) :
    ((rp1ToBdPlus w : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ baseU ↔
      frameC • w ∈ Pospos.pt '' Icc (Real.exp (-ζ)) 1 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z, z ≠ 0 ∧ RP1.mk z = w := ⟨RP1.rep w, RP1.rep_ne_zero w, RP1.mk_rep w⟩
  set a := z.re
  set b := z.im
  have hn : 0 < a ^ 2 + b ^ 2 := by
    have := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at this; nlinarith
  have hc := rp1ToBdPlus_mem_closedDS (RP1.mk z)
  have hX : hsTorusX ((rp1ToBdPlus (RP1.mk z) : HS.piece 2 .bdPlus) : HS 2) =
      (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2) := by
    rw [hsTorusX_rp1ToBdPlus, mk_re hz]
  have hv0 : (⟨(√2)⁻¹ * (a - b), (√2)⁻¹ * (a + b)⟩ : ℂ) ≠ 0 := by
    exact fun h => by
      have h1 : (√2)⁻¹ * (a - b) = 0 := congrArg Complex.re h
      have h2 : (√2)⁻¹ * (a + b) = 0 := congrArg Complex.im h
      have hs : (√2 : ℝ)⁻¹ ≠ 0 := by positivity
      have e1 := (mul_eq_zero.1 h1).resolve_left hs
      have e2 := (mul_eq_zero.1 h2).resolve_left hs
      exact hz (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith))
  have hcross : ∀ t : ℝ, Pospos.pt t = frameC • RP1.mk z ↔ a - b = t * (a + b) := by
    intro t
    rw [frameC_smul_mk hz, Pospos.pt, Pospos.mk_eq_mk_iff_cross (Pospos.pt_vec_ne_zero t) hv0]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
      Complex.ofReal_im, Complex.I_im, zero_add, one_mul]
    have hs : (√2 : ℝ)⁻¹ ≠ 0 := by positivity
    constructor
    · intro h
      have : (√2)⁻¹ * (a - b - t * (a + b)) = 0 := by linarith
      linarith [(mul_eq_zero.1 this).resolve_left hs]
    · intro h; rw [h]; ring
  have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
  constructor
  · rintro ⟨-, hXp, hF1, hF2⟩
    rw [hX] at hXp
    have hsq : b ^ 2 < a ^ 2 := by
      have := (div_pos_iff.1 hXp).resolve_right (fun h => by linarith [h.2]); linarith [this.1]
    have hab : a + b ≠ 0 := fun h => by
      have : b = -a := by linarith
      rw [this] at hsq; nlinarith
    have hab' : a - b ≠ 0 := fun h => by
      have : b = a := by linarith
      rw [this] at hsq; exact lt_irrefl _ hsq
    have hXn : hsTorusX ((rp1ToBdPlus (RP1.mk z) : HS.piece 2 .bdPlus) : HS 2) ≠ 0 := by
      rw [hX]; exact (div_pos (by linarith) hn).ne'
    have hF : hsTorusF ((rp1ToBdPlus (RP1.mk z) : HS.piece 2 .bdPlus) : HS 2) =
        -(2 * Real.log ((a - b) / (a + b))) := by
      rw [hsTorusF_eq_kLog hc hXn, lab_rp1ToBdPlus, kLog_mk_im hz (fun h => by
        rw [show z.re = a from rfl, show z.im = b from rfl] at h; linarith), ← log_ratio hab hab']
    set t := (a - b) / (a + b)
    have htpos : 0 < t := by
      have : t = (a - b) * (a + b) / (a + b) ^ 2 := by simp only [t]; field_simp
      rw [this]; exact div_pos (by nlinarith) (by positivity)
    rw [hF, hF0] at hF1 hF2
    refine ⟨t, ⟨?_, ?_⟩, (hcross t).2 (by simp only [t]; field_simp)⟩
    · rw [← Real.exp_log htpos, Real.exp_le_exp]; linarith
    · rw [← Real.log_nonpos_iff htpos.le]; linarith
  · rintro ⟨t, ⟨ht1, ht2⟩, he⟩
    have hrel := (hcross t).1 he
    have htpos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht1
    have hab : a + b ≠ 0 := fun h => by
      rw [h, mul_zero] at hrel
      exact hz (Complex.ext (by simp only [Complex.zero_re]; linarith)
        (by simp only [Complex.zero_im]; linarith))
    have hab' : a - b ≠ 0 := by rw [hrel]; exact mul_ne_zero htpos.ne' hab
    have htdef : t = (a - b) / (a + b) := by rw [hrel]; field_simp
    have hXp : 0 < hsTorusX ((rp1ToBdPlus (RP1.mk z) : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hX]
      refine div_pos ?_ hn
      have : a ^ 2 - b ^ 2 = t * (a + b) ^ 2 := by
        rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, hrel]; ring
      rw [this]; exact mul_pos htpos (by positivity)
    have hF : hsTorusF ((rp1ToBdPlus (RP1.mk z) : HS.piece 2 .bdPlus) : HS 2) =
        -(2 * Real.log t) := by
      rw [hsTorusF_eq_kLog hc hXp.ne', lab_rp1ToBdPlus, kLog_mk_im hz (fun h => by
        have : (a - b) * (a + b) = 0 := by
          rw [show z.re = a from rfl, show z.im = b from rfl] at h; linear_combination h
        exact mul_ne_zero hab' hab this), log_ratio hab hab', ← htdef]
    have hl1 : -ζ ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos _) ht1
      rwa [Real.log_exp] at this
    have hl2 : Real.log t ≤ 0 := Real.log_nonpos htpos.le ht2
    refine ⟨hc, hXp, ?_, ?_⟩ <;> rw [hF, hF0] <;> linarith

theorem mem_exitArc_baseU_iff' (ζ : ℝ) (w : HS.piece 2 .bdPlus) :
    (w : HS 2) ∈ exitArc ζ baseU ↔
      frameC • rp1ToBdPlus.symm w ∈ Pospos.pt '' Icc (Real.exp (-ζ)) 1 := by
  conv_lhs => rw [← rp1ToBdPlus.apply_symm_apply w]
  exact mem_exitArc_baseU_iff ζ _

/-- **The first return in the frame of `GX.Pospos`** (`u₀ = [1 : 0]`, `P = parab λ`): if, in the
coordinate `w ↦ C · w`, `P v` is off `pt '' [e^{−ζ}, 1]` (the exit arc from `pt 1 = C u₀` to
`pt e^{−ζ} = C B_ζ u₀`), the future `1`-leaf of the surgered surface from `ℓpt v` reaches
`ℓpt (B_ζ⁻¹ P v)`, and the return label is `R_{−λ}⁻¹` of the label of `v`,
`R_{−λ} = GX.Pospos.R ζ 1 (−λ)`. -/
theorem leafReturn_frame (hζ : 0 < ζ) (l : ℝ) {v : HS.piece 2 .bdPlus} (hv : v ≠ baseU)
    (hE : frameC • rp1ToBdPlus.symm (PosposGlue.parab l • v) ∉
      Pospos.pt '' Icc (Real.exp (-ζ)) 1) :
    (surgered hζ hsTorusX_baseU (parab_smul_baseU l)).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hsTorusX_baseU) (j₂ hζ hsTorusX_baseU (parab_smul_baseU l))
        (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv))
      (Causal.Gluing.ι₂ (j₁ hζ hsTorusX_baseU) (j₂ hζ hsTorusX_baseU (parab_smul_baseU l))
        (ℓV hζ hsTorusX_baseU (parab_smul_baseU l)
          ((HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v)
          (returnLabel_ne hζ.le hsTorusX_baseU ((mem_exitArc_baseU_iff' ζ _).not.2 hE)))) ∧
    frameC • rp1ToBdPlus.symm ((HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v) =
      (Pospos.R ζ 1 (-l))⁻¹ • frameC • rp1ToBdPlus.symm v := by
  refine ⟨leafReturn hζ hsTorusX_baseU (parab_smul_baseU l) hv
    ((mem_exitArc_baseU_iff' ζ _).not.2 hE), ?_⟩
  rw [returnLabel_rp1, mul_smul, mul_smul, smul_inv_smul]

end PosposLeaf
end GX
