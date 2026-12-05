import GX.BBS.HSTorusAnnuli
import GX.BBS.KStructureFamilyGlue

/-!
# The pospos surgery off `x` and `y`: the HS-torus minus the closed leaf `L`, glued to a strip about `L` along the identity on one side and a parabolic `P` fixing `x`, `y` on the other; regular, Hausdorff, an HS-surface

Research target `T-bbs-pospos-regular` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N56
§ 5 (a)), piece (a) of T-bbs-pospos-surgery: the surgered surface of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2165–2167) off the two photons `x`, `y`, read as a pair
gluing under **DEC-296** (`SingularChartStructure.glue` through DEC-281's bridge, as DEC-280 (a)
read the tachyon of l.1218–1227). No label is marked: `bbsrem:pospos` claims the surgered surface
with `x`, `y` and its causality (T-bbs-pospos-surgery), not this piece. 0 `sorry`, standard axioms
only.

> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. Cut along $L$, and glue back by a parabolic isometry
> fixing $x$ and $y$. (l.2165–2167)

## Main declarations

Data (namespace `GX.PosposGlue`): `ζ > 0`; a photon `u₀ ∈ ∂ℍ²₊` over the arc `I = {X > 0}`
(`0 < hsTorusX u₀`, `I` the arc of `GX.hsTorusWI`); **any** `P ∈ SO₀(1,2)` with `P u₀ = u₀`.
`F₀ = F(u₀)` (`GX.hsTorusF`); `x = −u₀`, `y = u₀`.

* **The side lemma** `GX.PosposGlue.side`: a point of `dS²` over `I` with `F₀ < F < F₀ + δ` is mapped
  by `P` over `I` with `F₀ < F < F₀ + ζ`. In `ℝP¹` (`GX.PosposGlue.side_rp1`) through a lift of
  `P` to `ℝ`, strictly increasing (`IsSLLift.strictMono`): `P` keeps the orientation of `ℝP¹`. The
  label of `σ ∈ dS² ∪ ∂ℍ²±` in `ℝP¹` is `GX.PosposGlue.lab` (`ι₁ σ = rp1ToBdPlus (lab σ)`,
  equivariant: `GX.PosposGlue.lab_smul`), and `X = Re`, `F = kLog ∘ Im` on it
  (`GX.PosposGlue.hsTorusX_eq_lab`, `GX.PosposGlue.hsTorusF_eq_kLog`).
* **The leaf** `ℓ = GX.PosposGlue.leaf u₀ = leafOver 1 u₀` (from `−u₀` to `u₀`): `σ ∈ ℓ` iff
  `σ ∈ dS²`, `X σ > 0`, `F σ = F₀` (`GX.PosposGlue.mem_leaf_iff`); `P ℓ = ℓ`
  (`GX.PosposGlue.smul_mem_leaf`). Its closure `ℓ ∪ {±u₀}` has image `K` in the torus
  (`GX.PosposGlue.K`), compact and closed (`GX.PosposGlue.isClosed_K`).
* **(1) `M₁`** = the torus `GX.hsTorusQuotient` minus `K` (`GX.PosposGlue.M₁`), with the restricted
  structure `A₁` (`restrictOpens` through `SingularHSStructure.toChart`).
* **(2) The strip** `V = V₋ ∪ ℓ ∪ V₊` (`GX.PosposGlue.V`, open: `GX.PosposGlue.isOpen_VSet`), with
  `J = {|F − F₀| < ζ}` (its `B_ζ`-translates are pairwise disjoint), `V₋ = {F₀ − ζ < F < F₀}`,
  `V₊ = {F₀ < F < F₀ + ζ} ∩ P⁻¹{F₀ < F < F₀ + ζ}` (`GX.PosposGlue.VMinus`, `GX.PosposGlue.VPlus`),
  all in `dS²` over `I`; `W = V ∖ ℓ = V₋ ⊔ V₊` (`GX.PosposGlue.W`). `j₂ : W → V` the inclusion,
  `j₁ : W → M₁` equal to `π` on `V₋` and `π ∘ P` on `V₊` (`GX.PosposGlue.j₁`,
  `GX.PosposGlue.j₁_of_VMinus`, `GX.PosposGlue.j₁_of_VPlus`); both embeddings of structures
  (`GX.PosposGlue.isIsoEmbedding_j₁`, `GX.PosposGlue.isIsoEmbedding_j₂`).
* **The surgered surface off `x`, `y`**: `GX.PosposGlue.glued` (`SingularChartStructure.glue`) on
  `Causal.Gluing j₁ j₂` (`GX.PosposGlue.Space`), read back as a singular HS-structure
  `GX.PosposGlue.surgered` (`SingularHSStructure.ofChart`); **regular**
  (`GX.PosposGlue.surgered_sing`), **Hausdorff** (`GX.PosposGlue.t2Space`, by `t2Space_glue_iff`:
  a net of `W` converging in `V` to `y' ∈ ℓ` has `j₁`-images near `π y'` or `π (P y')`, both in
  `K`), **an HS-surface** (`GX.PosposGlue.isHSSurface_surgered`). All of it with `ι₁`, `ι₂`
  embeddings, `ι₁ ∘ j₁ = ι₂ ∘ j₂` and `range ι₁ ∪ range ι₂ = univ`:
  **`GX.PosposGlue.surgered_spec`**.
* **The twist**: for `σ ∈ V₊` with `P σ ≠ σ`, `ι₂ σ = ι₁ (π (P σ))`
  (`GX.PosposGlue.ι₂_eq_ι₁_of_VPlus`), `π (P σ) ≠ π σ` (`GX.PosposGlue.orbitMk_smul_ne`) and
  `ι₂ σ ≠ ι₁ (π σ)` (`GX.PosposGlue.ι₂_ne_ι₁_of_VPlus`).
* **The parabolics** `GX.PosposGlue.parab λ = spinLorentz [[1, −2λ], [0, 1]]`, fixing
  `u₀ = [(1, 1, 0)]` (`GX.PosposGlue.baseU`, `F₀ = 0`; `GX.PosposGlue.parab_smul_baseU`). In the
  coordinate `z = (a − b)/(a + b)` of the label `[a : b]`, `e^F = ((a + b)/(a − b))²`
  (`GX.PosposGlue.kLog_mk_im`), so `B_ζ` acts by `z ↦ e^{−ζ} z` and `z₀ = 1`; and
  `C [[1, −2λ], [0, 1]] = P_λ C` with `C = [[1, −1], [1, 1]]`, `P_λ` N56 § 4's matrix at `z₀ = 1`
  (`GX.PosposGlue.slUpper_conj_eq`).
* **Instance** (`GX.PosposGlue.five_instance`, `ζ = 1`, `z₀ = 1`, `λ = 5`): the point
  `σ₁` at height `0` of the leaf over the label `[1 : 1/100]` lies in `V₊`, `P σ₁ ≠ σ₁`, the glued
  space is Hausdorff and regular, `ι₂ σ₁ = ι₁ (π (P σ₁))` and `π (P σ₁) ≠ π σ₁`.

## Hypothesis checklist

| roadmap / N56 § 5 (a) / DEC-296 | here |
|---|---|
| `ζ > 0` | ✓ `hζ` |
| `u₀` in the arc `I` of `∂ℍ²₊ ∖ {n±}` over `W_I` | ✓ `0 < hsTorusX u₀` |
| `P ≠ 1` in `SO₀(1,2)` fixing `u₀` (a parabolic) | ⚠ weakened: any `P ∈ SO₀(1,2)` with `P u₀ = u₀` (the identity and the hyperbolic elements fixing `u₀` included); the parabolics are the instance's |
| « fixing `x` and `y` » | ✓ `P u₀ = u₀` gives `P (−u₀) = −u₀` (`GX.PosposGlue.smul_neg_u₀`) |
| `ℓ = leafOver 1 u₀ ∩ dS²`, `closure ℓ = ℓ ∪ {±u₀}` | ✓ `leaf u₀ = leafOver 1 u₀` (already in `dS²`) |
| `M₁` = torus minus the image `K` of `closure ℓ` | ✓ `M₁`, `K` compact hence closed |
| `J` an open arc about `u₀` with pairwise disjoint `B_ζ`-translates | ✓ `J = {|F − F₀| < ζ}`, the widest such |
| `V₊` shrunk so that `P` maps its labels into `J` on the same side | ✓ `V₊ = {F₀ < F < F₀ + ζ} ∩ P⁻¹{F₀ < F < F₀ + ζ}`; `V` is open by the side lemma |
| `j₁ = π` on `V₋`, `π ∘ P` on `V₊`, `j₂` the inclusion, both `IsIsoEmbedding` | ✓ |
| the glued structure read back as a `SingularHSStructure`, regular, an HS-surface, Hausdorff | ✓ `surgered`, `surgered_sing`, `isHSSurface_surgered`, `t2Space` |
| instance `ζ = 1`, `z₀ = 1`, `λ = 5`, a point of `V₊` identified with `π (P σ) ≠ π σ` | ✓ `five_instance`, in the reading of SCOPE (b) |

## SCOPE (disclosed)

* **(a) Reading of record (DEC-296).** « Cut along `L`, and glue back by a parabolic isometry fixing
  `x` and `y` » (l.2167) is, off `x` and `y`, the pair gluing of `M₁` with `V` along the identity on
  the side `F < F₀` of `ℓ` and `P` on the side `F > F₀`. The space is the surgered surface **minus
  `x` and `y`** (it is not compact: `π (±u₀)` are not in it); `x`, `y` are added by links in a later
  step (T-bbs-pospos-surgery).
* **(b) The instance's frame.** N56 § 4 writes `P_λ` in the affine coordinate of
  `GX.Pospos.pt` (`GX.BBS.PosposReturnMap`, not imported, per the roadmap), where `S` is diagonal;
  the torus' boost is `HS.boost 1 ζ`. The coordinate `z = (a − b)/(a + b)` is the one in which
  `B_ζ` is `z ↦ e^{−ζ} z` (`kLog_mk_im`), and `parab λ` is `P_λ` carried by `C`
  (`slUpper_conj_eq`, a matrix identity; that `spinLorentz` of `C⁻¹ S C` is `HS.boost 1 ζ` is not
  formalized). Which sign of `λ` is the printed « negative way » is not decided (N56 § 5 (c)).
* **(c) Not here.** The points `x`, `y` and their links; the foliations `𝓕₁`, `𝓕₂` of the surgered
  surface, its closed leaves and its causality (l.2167–2171; T-bbs-pospos-surgery with the return
  map `GX.BBS.PosposReturnMap`); the other de Sitter region `D_J` (`X < 0`), the same construction
  with `X < 0`; that gluing by `P` on the side `F < F₀` instead gives an isomorphic surface.
* **(d) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsOpenEmbedding.of_continuous_injective_isOpenMap`, `isOpenMap_quotient_mk'_mul`,
`t2_separation`, `Topology.IsInducing.isCompact_preimage_iff`, `Real.strictMonoOn_sin`; builds on
the strict `GX.BBS.HSTorusAnnuli` (and through it `GX.BBS.HSTorusModel`, `GX.BBS.PhotonCircles`,
`GX.BBS.RP1Circles`, `GX.BBS.HSQuotient`) and `GX.BBS.KStructureFamilyGlue` (and through it
`GX.BBS.KStructureGlue`); lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace PosposGlue

/-! ## 1. The label coordinate and the side lemma -/

/-- `kLog y = log ((1 + y)/(1 − y))`: `F = kLog Y` on `dS² ∪ ∂ℍ²±` (`GX.hsTorusF_of_mem_closedDS`). -/
def kLog (y : ℝ) : ℝ := Real.log ((1 + y) / (1 - y))

theorem strictMonoOn_kLog : StrictMonoOn kLog (Ioo (-1) 1) := by
  intro y hy y' hy' h
  unfold kLog
  apply Real.log_lt_log
  · apply div_pos <;> linarith [hy.1, hy.2]
  · rw [div_lt_div_iff₀ (by linarith [hy.2]) (by linarith [hy'.2])]
    nlinarith

theorem continuousOn_kLog : ContinuousOn kLog (Ioo (-1) 1) := by
  intro y hy
  have h1 : (0 : ℝ) < 1 + y := by linarith [hy.1]
  have h2 : (0 : ℝ) < 1 - y := by linarith [hy.2]
  have hc : ContinuousAt (fun y : ℝ => (1 + y) / (1 - y)) y :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h2.ne'
  have hl : ContinuousAt Real.log ((1 + y) / (1 - y)) :=
    Real.continuousAt_log (div_pos h1 h2).ne'
  exact (hl.comp (f := fun y : ℝ => (1 + y) / (1 - y)) hc).continuousWithinAt

theorem sin_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    Real.sin (2 * Real.pi * t) ∈ Ioo (-1 : ℝ) 1 := by
  have hp := Real.pi_pos
  have h1 : 2 * Real.pi * t ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  constructor
  · have := Real.strictMonoOn_sin ⟨le_refl _, by linarith⟩ h1 (by nlinarith [ht.1])
    rwa [Real.sin_neg, Real.sin_pi_div_two] at this
  · have := Real.strictMonoOn_sin h1 ⟨by linarith, le_refl _⟩ (by nlinarith [ht.2])
    rwa [Real.sin_pi_div_two] at this

/-- `F` at the label `RP1.proj t`, `t ∈ ]−1/4, 1/4[` (the arc `I`). -/
def angF (t : ℝ) : ℝ := kLog (Real.sin (2 * Real.pi * t))

theorem strictMonoOn_angF : StrictMonoOn angF (Ioo (-(1 / 4)) (1 / 4)) := by
  intro s hs t ht h
  have hp := Real.pi_pos
  refine strictMonoOn_kLog (sin_mem_Ioo hs) (sin_mem_Ioo ht) ?_
  exact Real.strictMonoOn_sin ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ (by nlinarith)

theorem continuousOn_angF : ContinuousOn angF (Ioo (-(1 / 4)) (1 / 4)) :=
  continuousOn_kLog.comp (by fun_prop) fun _ ht => sin_mem_Ioo ht

theorem proj_re (t : ℝ) : ((RP1.proj t : RP1) : ℂ).re = Real.cos (2 * Real.pi * t) := by
  rw [RP1.proj, Circle.coe_exp, show ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
    ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I from rfl, Complex.exp_ofReal_mul_I_re]

theorem proj_im (t : ℝ) : ((RP1.proj t : RP1) : ℂ).im = Real.sin (2 * Real.pi * t) := by
  rw [RP1.proj, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

theorem hsTorusX_rp1ToBdPlus (w : RP1) : hsTorusX (rp1ToBdPlus w : HS 2) = (w : ℂ).re := by
  simp [hsTorusX, nullDir, coe_rp1ToBdPlus]

theorem hsTorusY_rp1ToBdPlus (w : RP1) : hsTorusY (rp1ToBdPlus w : HS 2) = (w : ℂ).im := by
  simp [hsTorusY, nullDir, coe_rp1ToBdPlus]

theorem hsTorusX_iota {σ : HS 2} (h : σ ∈ HS.closedDS) :
    hsTorusX ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) = hsTorusX σ := by
  have hb := (iota 1 (one_pow 2) ⟨σ, h⟩).2
  have hc : ((iota 1 (one_pow 2) ⟨σ, h⟩ : HS.piece 2 .bdPlus) : HS 2) ∈ HS.closedDS :=
    HS.mem_closedDS_iff.2 (Or.inr (Or.inl hb))
  have := congrArg (fun τ : HS 2 => (τ : 𝕄).2 0)
    (iota_of_mem_bdPlus (one_pow 2) (σ := ⟨_, hc⟩) hb)
  simp only [coe_iota] at this
  simp only [hsTorusX, coe_iota]
  exact this


theorem exists_proj_of_re_pos {w : RP1} (hw : 0 < (w : ℂ).re) :
    ∃ t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4), RP1.proj t = w := by
  have hp := Real.pi_pos
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  refine ⟨Complex.arg (w : ℂ) / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; nlinarith [ha.1]
  · rw [div_lt_iff₀ (by positivity)]; nlinarith [ha.2]
  · rw [RP1.proj, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]

theorem kLog_proj_im (t : ℝ) : kLog ((RP1.proj t : RP1) : ℂ).im = angF t := by
  rw [proj_im]; rfl

theorem cos_pos_of_mem {t : ℝ} (ht : t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4)) :
    0 < Real.cos (2 * Real.pi * t) := by
  have hp := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- **Every element of `SL(2,ℝ)` fixing a point `w₀` of the arc `Re > 0` of `ℝP¹` keeps the side
of `w₀`**: a label slightly to the right of `w₀` (in the coordinate `kLog ∘ Im`) is mapped into the
arc, to the right of `w₀`, and less than `ζ` further. Through a lift to `ℝ`, which is strictly
increasing (`IsSLLift.strictMono`). -/
theorem side_rp1 {ζ : ℝ} (hζ : 0 < ζ) (g : SL(2, ℝ)) {w₀ : RP1} (hw₀ : 0 < (w₀ : ℂ).re)
    (hg : g • w₀ = w₀) : ∃ δ > 0, ∀ w : RP1, 0 < (w : ℂ).re → kLog (w₀ : ℂ).im < kLog (w : ℂ).im →
      kLog (w : ℂ).im < kLog (w₀ : ℂ).im + δ →
      0 < ((g • w : RP1) : ℂ).re ∧ kLog (w₀ : ℂ).im < kLog ((g • w : RP1) : ℂ).im ∧
        kLog ((g • w : RP1) : ℂ).im < kLog (w₀ : ℂ).im + ζ := by
  obtain ⟨t₀, ht₀, rfl⟩ := exists_proj_of_re_pos hw₀
  obtain ⟨f, hf⟩ := exists_isSLLift g
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hf.proj_apply t₀).trans hg)
  have hf' := hf.add_int (-n)
  set f' : ℝ → ℝ := fun t => f t + ((-n : ℤ) : ℝ) with hf'def
  have hf't₀ : f' t₀ = t₀ := by simp only [hf'def, hn]; push_cast; ring
  have hmono := hf'.strictMono
  have hI : IsOpen (Ioo (-(1 / 4) : ℝ) (1 / 4)) := isOpen_Ioo
  have hcA : ContinuousAt angF t₀ := continuousOn_angF.continuousAt (hI.mem_nhds ht₀)
  have hev : ∀ᶠ t in 𝓝 t₀, f' t ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) ∧ angF (f' t) < angF t₀ + ζ := by
    have h1 : Tendsto f' (𝓝 t₀) (𝓝 t₀) := by
      have := hf'.continuous.tendsto t₀; rwa [hf't₀] at this
    have h2 : Tendsto (fun t => angF (f' t)) (𝓝 t₀) (𝓝 (angF t₀)) := hcA.tendsto.comp h1
    exact (h1.eventually (hI.mem_nhds ht₀)).and
      (h2.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 hev
  set η' := min (η / 2) ((1 / 4 - t₀) / 2) with hη'
  have hη'p : 0 < η' := lt_min (by linarith) (by linarith [ht₀.2])
  have hη'1 : η' ≤ η / 2 := min_le_left _ _
  have hη'2 : η' ≤ (1 / 4 - t₀) / 2 := min_le_right _ _
  have ht₁ : t₀ + η' ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith [ht₀.1], by linarith⟩
  have hδ : angF t₀ < angF (t₀ + η') := strictMonoOn_angF ht₀ ht₁ (by linarith)
  refine ⟨angF (t₀ + η') - angF t₀, by linarith, fun w hw h1 h2 => ?_⟩
  obtain ⟨t, ht, rfl⟩ := exists_proj_of_re_pos hw
  rw [kLog_proj_im, kLog_proj_im] at h1 h2
  rw [kLog_proj_im]
  have htt₀ : t₀ < t := (strictMonoOn_angF.lt_iff_lt ht₀ ht).1 h1
  have htt₁ : t < t₀ + η' := (strictMonoOn_angF.lt_iff_lt ht ht₁).1 (by linarith)
  have hd : dist t t₀ < η := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  obtain ⟨hft, hfF⟩ := hηs hd
  have e : g • RP1.proj t = RP1.proj (f' t) := (hf'.proj_apply t).symm
  rw [e, proj_re, kLog_proj_im]
  refine ⟨cos_pos_of_mem hft, ?_, hfF⟩
  have : t₀ < f' t := by rw [← hf't₀]; exact hmono htt₀
  exact strictMonoOn_angF ht₀ hft this


/-- **The `1`-label of `σ ∈ dS² ∪ ∂ℍ²±` read in `ℝP¹`**: `ι₁ σ = rp1ToBdPlus (lab σ)`
(`GX.PosposGlue.rp1ToBdPlus_lab`); a junk value off `dS² ∪ ∂ℍ²±`. -/
def lab (σ : HS 2) : RP1 :=
  haveI := Classical.dec (σ ∈ HS.closedDS)
  if h : σ ∈ HS.closedDS then rp1ToBdPlus.symm (iota 1 (one_pow 2) ⟨σ, h⟩) else 1

theorem rp1ToBdPlus_lab {σ : HS 2} (h : σ ∈ HS.closedDS) :
    rp1ToBdPlus (lab σ) = iota 1 (one_pow 2) ⟨σ, h⟩ := by
  simp only [lab, dif_pos h, Homeomorph.apply_symm_apply]

theorem hsTorusX_eq_lab {σ : HS 2} (h : σ ∈ HS.closedDS) : hsTorusX σ = (lab σ : ℂ).re := by
  rw [← hsTorusX_iota h, ← rp1ToBdPlus_lab h, hsTorusX_rp1ToBdPlus]

theorem hsTorusY_eq_lab {σ : HS 2} (h : σ ∈ HS.closedDS) : hsTorusY σ = (lab σ : ℂ).im := by
  rw [← hsTorusY_iota h, ← rp1ToBdPlus_lab h, hsTorusY_rp1ToBdPlus]

theorem hsTorusF_eq_kLog {σ : HS 2} (h : σ ∈ HS.closedDS) (hX : hsTorusX σ ≠ 0) :
    hsTorusF σ = kLog (lab σ : ℂ).im := by
  rw [hsTorusF_of_mem_closedDS h ((mem_hsTorusOmega_iff_of_mem_closedDS h).2 hX),
    hsTorusY_eq_lab h]
  rfl

/-- **The label is equivariant**: `lab (P σ) = P · lab σ` (`iota_smul`, `smul_rp1ToBdPlus`). -/
theorem lab_smul (P : Causal.Flat.lorentz 2) {σ : HS 2} (h : σ ∈ HS.closedDS) :
    lab (P • σ) = pslEquivLorentz.symm P • lab σ := by
  have h' : P • σ ∈ HS.closedDS := (HS.smul_mem_closedDS_iff P).2 h
  apply rp1ToBdPlus.injective
  apply Subtype.ext
  rw [← smul_rp1ToBdPlus, rp1ToBdPlus_lab h, rp1ToBdPlus_lab h']
  have := iota_smul (one_pow 2) P ⟨σ, h⟩
  rw [show (⟨P • σ, h'⟩ : HS.closedDS) = P • ⟨σ, h⟩ from rfl, this]
  rfl

/-- **The side lemma** (N56 § 5 (a): « `P` fixes `u₀` and preserves the orientation of `ℝP¹` »):
for every `P ∈ SO₀(1,2)` fixing a photon `u₀` of the arc `I = {X > 0}`, a point of `dS²` over `I`
whose label is slightly to the right of `u₀` (`F₀ < F < F₀ + δ`) is mapped by `P` to a point over
`I` whose label lies to the right of `u₀` and less than `ζ` further. -/
theorem side {ζ : ℝ} (hζ : 0 < ζ) {u₀ : HS.piece 2 .bdPlus} (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    {P : Causal.Flat.lorentz 2} (hP : P • (u₀ : HS 2) = u₀) :
    ∃ δ > 0, ∀ σ : HS 2, σ ∈ HS.piece 2 .deSitter → 0 < hsTorusX σ →
      hsTorusF u₀ < hsTorusF σ → hsTorusF σ < hsTorusF u₀ + δ →
      0 < hsTorusX (P • σ) ∧ hsTorusF u₀ < hsTorusF (P • σ) ∧
        hsTorusF (P • σ) < hsTorusF u₀ + ζ := by
  have hu₀c : (u₀ : HS 2) ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inl u₀.2))
  obtain ⟨g, hg⟩ := pslMk_surjective (pslEquivLorentz.symm P)
  have hgw : ∀ w : RP1, pslEquivLorentz.symm P • w = g • w := fun w => by
    rw [← hg, pslMk_smul]
  have hfix : g • lab (u₀ : HS 2) = lab (u₀ : HS 2) := by
    rw [← hgw, ← lab_smul P hu₀c, hP]
  rw [hsTorusX_eq_lab hu₀c] at hu₀
  obtain ⟨δ, hδ, hside⟩ := side_rp1 hζ g hu₀ hfix
  refine ⟨δ, hδ, fun σ hσ hX h1 h2 => ?_⟩
  have hσc : σ ∈ HS.closedDS := mem_closedDS_of_mem_deSitter hσ
  have hPc : P • σ ∈ HS.closedDS := (HS.smul_mem_closedDS_iff P).2 hσc
  rw [hsTorusF_eq_kLog hu₀c (by rw [hsTorusX_eq_lab hu₀c]; exact hu₀.ne')] at h1 h2 ⊢
  rw [hsTorusF_eq_kLog hσc hX.ne'] at h1 h2
  rw [hsTorusX_eq_lab hσc] at hX
  obtain ⟨r1, r2, r3⟩ := hside _ hX h1 h2
  have hXP : 0 < hsTorusX (P • σ) := by rw [hsTorusX_eq_lab hPc, lab_smul P hσc, hgw]; exact r1
  refine ⟨hXP, ?_, ?_⟩ <;> rw [hsTorusF_eq_kLog hPc hXP.ne', lab_smul P hσc, hgw]
  · exact r2
  · exact r3


/-! ## 2. The strips and the leaf -/

/-- **The strip** `{σ ∈ dS² : X σ > 0, a < F σ < b}` of points of `dS²` over the arc `I` whose label
has `F` in `]a, b[`. -/
def strip (a b : ℝ) : Set (HS 2) :=
  {σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ ∧ a < hsTorusF σ ∧ hsTorusF σ < b}

theorem strip_subset_omega (a b : ℝ) : strip a b ⊆ hsTorusOmega := fun _ h =>
  (mem_hsTorusOmega_iff_of_mem_closedDS (mem_closedDS_of_mem_deSitter h.1)).2 h.2.1.ne'

theorem isOpen_strip (a b : ℝ) : IsOpen (strip a b) := by
  have hO : IsOpen ((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo a b) :=
    continuousOn_hsTorusF.isOpen_inter_preimage hsTorusOmega.isOpen isOpen_Ioo
  have he : strip a b = (HS.piece 2 .deSitter ∩ {σ | 0 < hsTorusX σ}) ∩
      ((hsTorusOmega : Set (HS 2)) ∩ hsTorusF ⁻¹' Ioo a b) := by
    ext σ
    constructor
    · intro h; exact ⟨⟨h.1, h.2.1⟩, strip_subset_omega a b h, h.2.2.1, h.2.2.2⟩
    · rintro ⟨⟨h1, h2⟩, -, h3, h4⟩; exact ⟨h1, h2, h3, h4⟩
  rw [he]
  exact (HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)).inter hO

theorem im_mem_Ioo_of_re_pos {w : RP1} (hw : 0 < (w : ℂ).re) : (w : ℂ).im ∈ Ioo (-1 : ℝ) 1 := by
  have h := Circle.normSq_coe w
  rw [Complex.normSq_apply] at h
  have : (w : ℂ).im ^ 2 < 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- **A label over the arc `I` is determined by `F`.** -/
theorem eq_of_kLog_eq {w w' : RP1} (hw : 0 < (w : ℂ).re) (hw' : 0 < (w' : ℂ).re)
    (h : kLog (w : ℂ).im = kLog (w' : ℂ).im) : w = w' := by
  have him : (w : ℂ).im = (w' : ℂ).im :=
    strictMonoOn_kLog.injOn (im_mem_Ioo_of_re_pos hw) (im_mem_Ioo_of_re_pos hw') h
  have h1 := Circle.normSq_coe w
  have h2 := Circle.normSq_coe w'
  rw [Complex.normSq_apply] at h1 h2
  have hre : (w : ℂ).re = (w' : ℂ).re := by
    have : ((w : ℂ).re - (w' : ℂ).re) * ((w : ℂ).re + (w' : ℂ).re) = 0 := by
      rw [him] at h1; linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  exact Subtype.ext (Complex.ext hre him)

variable {u₀ : HS.piece 2 .bdPlus}

/-- **The leaf `ℓ`**: the open `1`-leaf of `dS²` over `u₀`, from `x = −u₀` to `y = u₀`. -/
abbrev leaf (u₀ : HS.piece 2 .bdPlus) : Set (HS 2) := leafOver 1 (one_pow 2) u₀

theorem mem_leaf_iff (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {σ : HS 2} :
    σ ∈ leaf u₀ ↔ σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ ∧ hsTorusF σ = hsTorusF u₀ := by
  have hu₀c : (u₀ : HS 2) ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inl u₀.2))
  constructor
  · rintro ⟨h, hd, hι⟩
    have hX : hsTorusX σ = hsTorusX (u₀ : HS 2) := by rw [← hsTorusX_iota h, hι]
    refine ⟨hd, hX ▸ hu₀, ?_⟩
    rw [hsTorusF_iota h, hι]
  · rintro ⟨hd, hX, hF⟩
    have h := mem_closedDS_of_mem_deSitter hd
    refine ⟨h, hd, ?_⟩
    have hu₀' := hu₀
    rw [hsTorusX_eq_lab hu₀c] at hu₀'
    rw [hsTorusF_eq_kLog h hX.ne', hsTorusF_eq_kLog hu₀c hu₀.ne'] at hF
    rw [hsTorusX_eq_lab h] at hX
    have hl := eq_of_kLog_eq hX hu₀' hF
    apply Subtype.ext
    rw [← rp1ToBdPlus_lab h, hl, rp1ToBdPlus_lab hu₀c]
    exact iota_of_mem_bdPlus (one_pow 2) u₀.2

/-- The point of `ℓ` at height `0`. -/
def leafPt0 (u₀ : HS.piece 2 .bdPlus) : HS 2 :=
  (leafPtHS 1 (one_pow 2) u₀ ⟨0, by norm_num, by norm_num⟩ : HS 2)

theorem leafPt0_mem (u₀ : HS.piece 2 .bdPlus) : leafPt0 u₀ ∈ leaf u₀ := by
  show leafPt0 u₀ ∈ leafOver 1 (one_pow 2) u₀
  rw [leafOver_eq]
  exact ⟨_, show (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 by norm_num, rfl⟩


/-! ## 3. The strip `V` about `ℓ`, its two sides, and `V ∖ ℓ` -/

/-- **`V₋`**: the points of `dS²` over `I` with `F₀ − ζ < F < F₀`, the left side of `ℓ`. -/
def VMinus (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Set (HS 2) :=
  strip (hsTorusF (u₀ : HS 2) - ζ) (hsTorusF (u₀ : HS 2))

/-- **`V₊`**: the points of `dS²` over `I` with `F₀ < F < F₀ + ζ` which `P` maps to a point with the
same property (`V₊` « shrunk so that `P` maps its labels into `J` on the same side »). -/
def VPlus (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) : Set (HS 2) :=
  strip (hsTorusF (u₀ : HS 2)) (hsTorusF (u₀ : HS 2) + ζ) ∩
    (fun σ => P • σ) ⁻¹' strip (hsTorusF (u₀ : HS 2)) (hsTorusF (u₀ : HS 2) + ζ)

theorem isOpen_VMinus (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : IsOpen (VMinus ζ u₀) := isOpen_strip _ _

theorem isOpen_VPlus (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) :
    IsOpen (VPlus ζ u₀ P) :=
  (isOpen_strip _ _).inter ((isOpen_strip _ _).preimage (continuous_const_smul P))

theorem disjoint_VMinus_VPlus (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) :
    Disjoint (VMinus ζ u₀) (VPlus ζ u₀ P) :=
  Set.disjoint_left.2 fun _ h1 h2 => lt_asymm h1.2.2.2 h2.1.2.2.1

/-- **`W = V ∖ ℓ = V₋ ⊔ V₊`**, open. -/
def W (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) : Opens (HS 2) :=
  ⟨VMinus ζ u₀ ∪ VPlus ζ u₀ P, (isOpen_VMinus ζ u₀).union (isOpen_VPlus ζ u₀ P)⟩

theorem leaf_disjoint_W (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (ζ : ℝ) (P : Causal.Flat.lorentz 2) :
    Disjoint (leaf u₀) (W ζ u₀ P : Set (HS 2)) := by
  refine Set.disjoint_left.2 fun σ hσ hW => ?_
  have hF := ((mem_leaf_iff hu₀).1 hσ).2.2
  rcases hW with h | h
  · exact absurd hF h.2.2.2.ne
  · exact absurd hF h.1.2.2.1.ne'

variable {ζ : ℝ} {P : Causal.Flat.lorentz 2}

/-- **`V = V₋ ∪ ℓ ∪ V₊` is open**: by the side lemma, a thin strip `|F − F₀| < δ` about `ℓ` lies
in it. -/
theorem isOpen_VSet (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    IsOpen (VMinus ζ u₀ ∪ leaf u₀ ∪ VPlus ζ u₀ P) := by
  obtain ⟨δ, hδ, hside⟩ := side hζ hu₀ hP
  set F₀ := hsTorusF (u₀ : HS 2)
  set δ' := min δ ζ
  have hδ'1 : δ' ≤ δ := min_le_left _ _
  have hδ'2 : δ' ≤ ζ := min_le_right _ _
  have hδ'p : 0 < δ' := lt_min hδ hζ
  have he : VMinus ζ u₀ ∪ leaf u₀ ∪ VPlus ζ u₀ P =
      VMinus ζ u₀ ∪ VPlus ζ u₀ P ∪ strip (F₀ - δ') (F₀ + δ') := by
    apply subset_antisymm
    · rintro σ ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · obtain ⟨hd, hX, hF⟩ := (mem_leaf_iff hu₀).1 h
        exact Or.inr ⟨hd, hX, by rw [hF]; linarith, by rw [hF]; linarith⟩
      · exact Or.inl (Or.inr h)
    · rintro σ ((h | h) | ⟨hd, hX, h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · rcases lt_trichotomy (hsTorusF σ) F₀ with hl | hl | hl
        · exact Or.inl (Or.inl ⟨hd, hX, by linarith, hl⟩)
        · exact Or.inl (Or.inr ((mem_leaf_iff hu₀).2 ⟨hd, hX, hl⟩))
        · obtain ⟨r1, r2, r3⟩ := hside σ hd hX hl (by linarith)
          exact Or.inr ⟨⟨hd, hX, hl, by linarith⟩, (HS.smul_mem_piece_iff P).2 hd, r1, r2, r3⟩
  rw [he]
  exact ((isOpen_VMinus ζ u₀).union (isOpen_VPlus ζ u₀ P)).union (isOpen_strip _ _)

/-- **The strip `V = V₋ ∪ ℓ ∪ V₊`** about the leaf, open (`GX.PosposGlue.isOpen_VSet`). -/
def V (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) : Opens (HS 2) :=
  ⟨VMinus ζ u₀ ∪ leaf u₀ ∪ VPlus ζ u₀ P, isOpen_VSet hζ hu₀ hP⟩

theorem W_le_V (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    W ζ u₀ P ≤ V hζ hu₀ hP := by
  rintro σ (h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr h

/-- `V ∖ W = ℓ`. -/
theorem mem_leaf_of_mem_V_notMem_W {hζ : 0 < ζ} {hu₀ : 0 < hsTorusX (u₀ : HS 2)}
    {hP : P • (u₀ : HS 2) = u₀} {σ : HS 2} (hV : σ ∈ V hζ hu₀ hP) (hW : σ ∉ W ζ u₀ P) :
    σ ∈ leaf u₀ := by
  rcases hV with (h | h) | h
  · exact absurd (Or.inl h) hW
  · exact h
  · exact absurd (Or.inr h) hW

/-- A point of `V₋`: the point of `ℓ` at height `0` moved by the boost `B_{−ζ/4}`. -/
theorem boost_leafPt0_mem_VMinus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    HS.boost (1 : Fin 2) (-(ζ / 4)) • leafPt0 u₀ ∈ VMinus ζ u₀ := by
  obtain ⟨hd, hX, hF⟩ := (mem_leaf_iff hu₀).1 (leafPt0_mem u₀)
  have hc := mem_closedDS_of_mem_deSitter hd
  have hΩ : leafPt0 u₀ ∈ hsTorusOmega := (mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne'
  obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost (-(ζ / 4)) hc
  refine ⟨(HS.smul_mem_piece_iff _).2 hd, by rw [hcX]; positivity, ?_, ?_⟩ <;>
    rw [hsTorusF_boost _ hΩ, hF] <;> linarith

theorem nonempty_W (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (P : Causal.Flat.lorentz 2) :
    Nonempty (W ζ u₀ P) :=
  ⟨⟨_, Or.inl (boost_leafPt0_mem_VMinus hζ hu₀)⟩⟩


/-! ## 4. The torus minus the closed leaf: `M₁` -/

/-- The orbit space of the HS-torus. -/
abbrev Tor (ζ : ℝ) : Type := Orbits (Multiplicative ℤ) (HSTorus ζ)

/-- **`K`**: the image in the torus of the closed leaf `closure ℓ = ℓ ∪ {u₀, −u₀}`. -/
def K (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Set (Tor ζ) :=
  orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | x.val ∈ closure (leaf u₀)}

theorem closure_leaf_subset_omega (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    closure (leaf u₀) ⊆ hsTorusOmega := by
  intro σ hσ
  obtain ⟨h, hι⟩ := (mem_closure_leafOver_iff u₀).1 hσ
  rw [SetLike.mem_coe, mem_hsTorusOmega_iff_of_mem_closedDS h, ← hsTorusX_iota h, hι]
  exact hu₀.ne'

theorem hsTorusF_of_mem_closure_leaf {σ : HS 2} (hσ : σ ∈ closure (leaf u₀)) :
    hsTorusF σ = hsTorusF (u₀ : HS 2) := by
  obtain ⟨h, hι⟩ := (mem_closure_leafOver_iff u₀).1 hσ
  rw [hsTorusF_iota h, hι]

theorem isCompact_K (hu₀ : 0 < hsTorusX (u₀ : HS 2)) : IsCompact (K ζ u₀) := by
  have hc : IsCompact (closure (leaf u₀)) := isClosed_closure.isCompact
  have hpre : IsCompact (HSTorus.val ⁻¹' closure (leaf u₀) : Set (HSTorus ζ)) := by
    refine (HSTorus.isEmbedding_val.isInducing.isCompact_preimage_iff ?_).2 hc
    intro σ hσ
    exact ⟨HSTorus.mk ζ σ (closure_leaf_subset_omega hu₀ hσ), rfl⟩
  exact hpre.image continuous_quot_mk

theorem isClosed_K (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) : IsClosed (K ζ u₀) :=
  haveI := t2Space_hsTorusOrbits hζ
  (isCompact_K hu₀).isClosed

/-- **`M₁`: the torus minus the closed leaf**, open. -/
def M₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) : Opens (Tor ζ) :=
  ⟨(K ζ u₀)ᶜ, (isClosed_K hζ hu₀).isOpen_compl⟩

/-- A class whose `F` is within `ζ` of `F₀` and different from it is off the closed leaf. -/
theorem orbitMk_notMem_K (hζ : 0 < ζ) {x : HSTorus ζ}
    (h1 : |HSTorus.logF x - hsTorusF (u₀ : HS 2)| < ζ) (h2 : HSTorus.logF x ≠ hsTorusF (u₀ : HS 2)) :
    orbitMk (Multiplicative ℤ) x ∉ K ζ u₀ := by
  rintro ⟨y, hy, hyx⟩
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq hyx
  have hl := HSTorus.logF_smul n y
  rw [hn] at hl
  have hy0 : HSTorus.logF y = hsTorusF (u₀ : HS 2) := hsTorusF_of_mem_closure_leaf hy
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (by rw [show (n.toAdd : ℝ) * (2 * ζ) = HSTorus.logF x - hsTorusF (u₀ : HS 2) by
      rw [hl, hy0]; ring]; linarith)
  apply h2
  rw [hl, hy0, hn1, toAdd_one, Int.cast_zero, zero_mul, add_zero]

/-! ## 5. The gluing map `j₁`: `π` on `V₋`, `π ∘ P` on `V₊` -/

open Classical in
/-- `q = id` off `V₊`, `P` on `V₊`. -/
def q (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) (σ : HS 2) : HS 2 :=
  if σ ∈ VPlus ζ u₀ P then P • σ else σ

theorem q_of_mem_VPlus {σ : HS 2} (h : σ ∈ VPlus ζ u₀ P) : q ζ u₀ P σ = P • σ := if_pos h

theorem q_of_notMem_VPlus {σ : HS 2} (h : σ ∉ VPlus ζ u₀ P) : q ζ u₀ P σ = σ := if_neg h

/-- `q` maps `W` into `V₋ ∪ strip F₀ (F₀ + ζ)`: into `Ω`, with `|F − F₀| < ζ`, `F ≠ F₀`. -/
theorem q_spec (w : W ζ u₀ P) : q ζ u₀ P w ∈ hsTorusOmega ∧
    |hsTorusF (q ζ u₀ P w) - hsTorusF (u₀ : HS 2)| < ζ ∧
      hsTorusF (q ζ u₀ P w) ≠ hsTorusF (u₀ : HS 2) := by
  by_cases h : (w : HS 2) ∈ VPlus ζ u₀ P
  · rw [q_of_mem_VPlus h]
    obtain ⟨_, h2⟩ := h
    exact ⟨strip_subset_omega _ _ h2, abs_lt.2 ⟨by linarith [h2.2.2.1, h2.2.2.2],
      by linarith [h2.2.2.2]⟩,
      h2.2.2.1.ne'⟩
  · rw [q_of_notMem_VPlus h]
    have h1 : (w : HS 2) ∈ VMinus ζ u₀ := w.2.resolve_right h
    exact ⟨strip_subset_omega _ _ h1, abs_lt.2 ⟨by linarith [h1.2.2.1],
      by linarith [h1.2.2.1, h1.2.2.2]⟩,
      h1.2.2.2.ne⟩

/-- `q` reads near every point of `W` as an element of `SO₀(1,2)` (`P` on `V₊`, `1` on `V₋`). -/
theorem q_eventually (w : W ζ u₀ P) : ∃ g : Causal.Flat.lorentz 2,
    ∀ᶠ w' : W ζ u₀ P in 𝓝 w, q ζ u₀ P (w' : HS 2) = g • (w' : HS 2) := by
  by_cases h : (w : HS 2) ∈ VPlus ζ u₀ P
  · refine ⟨P, ?_⟩
    filter_upwards [((isOpen_VPlus ζ u₀ P).preimage continuous_subtype_val).mem_nhds h]
      with w' hw'
    exact q_of_mem_VPlus hw'
  · refine ⟨1, ?_⟩
    have h1 : (w : HS 2) ∈ VMinus ζ u₀ := w.2.resolve_right h
    filter_upwards [((isOpen_VMinus ζ u₀).preimage continuous_subtype_val).mem_nhds h1]
      with w' hw'
    rw [one_smul]
    exact q_of_notMem_VPlus (Set.disjoint_left.1 (disjoint_VMinus_VPlus ζ u₀ P) hw')

theorem continuous_q_val : Continuous fun w : W ζ u₀ P => q ζ u₀ P (w : HS 2) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  obtain ⟨g, hg⟩ := q_eventually w
  exact (((continuous_const_smul g).comp continuous_subtype_val).continuousAt).congr
    (hg.mono fun _ h => h.symm)

/-- **`Q : W → Ω`**, `w ↦ q w`. -/
def Q (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) (w : W ζ u₀ P) : HSTorus ζ :=
  HSTorus.mk ζ (q ζ u₀ P w) (q_spec w).1

@[simp] theorem val_Q (w : W ζ u₀ P) : (Q ζ u₀ P w).val = q ζ u₀ P w := rfl

theorem continuous_Q : Continuous (Q ζ u₀ P) :=
  HSTorus.isEmbedding_val.continuous_iff.2 continuous_q_val

theorem injective_Q : Function.Injective (Q ζ u₀ P) := by
  intro w w' h
  have h' : q ζ u₀ P w = q ζ u₀ P w' := congrArg HSTorus.val h
  apply Subtype.ext
  by_cases hw : (w : HS 2) ∈ VPlus ζ u₀ P <;> by_cases hw' : (w' : HS 2) ∈ VPlus ζ u₀ P
  · rw [q_of_mem_VPlus hw, q_of_mem_VPlus hw'] at h'
    exact smul_left_cancel P h'
  · rw [q_of_mem_VPlus hw, q_of_notMem_VPlus hw'] at h'
    have h1 : (w' : HS 2) ∈ VMinus ζ u₀ := w'.2.resolve_right hw'
    have : hsTorusF (u₀ : HS 2) < hsTorusF (P • (w : HS 2)) := hw.2.2.2.1
    rw [h'] at this
    exact absurd h1.2.2.2 (not_lt.2 this.le)
  · rw [q_of_notMem_VPlus hw, q_of_mem_VPlus hw'] at h'
    have h1 : (w : HS 2) ∈ VMinus ζ u₀ := w.2.resolve_right hw
    have : hsTorusF (u₀ : HS 2) < hsTorusF (P • (w' : HS 2)) := hw'.2.2.2.1
    rw [← h'] at this
    exact absurd h1.2.2.2 (not_lt.2 this.le)
  · rwa [q_of_notMem_VPlus hw, q_of_notMem_VPlus hw'] at h'

theorem isOpenMap_Q : IsOpenMap (Q ζ u₀ P) := by
  intro U hU
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  have hO : IsOpen ((U' ∩ VMinus ζ u₀) ∪ (fun σ => P • σ) '' (U' ∩ VPlus ζ u₀ P)) :=
    (hU'.inter (isOpen_VMinus ζ u₀)).union
      (isOpenMap_smul P _ (hU'.inter (isOpen_VPlus ζ u₀ P)))
  have he : Q ζ u₀ P '' (Subtype.val ⁻¹' U') =
      HSTorus.val ⁻¹' ((U' ∩ VMinus ζ u₀) ∪ (fun σ => P • σ) '' (U' ∩ VPlus ζ u₀ P)) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases h : (w : HS 2) ∈ VPlus ζ u₀ P
      · right; exact ⟨w, ⟨hw, h⟩, (q_of_mem_VPlus h).symm⟩
      · left
        show q ζ u₀ P w ∈ _
        rw [q_of_notMem_VPlus h]
        exact ⟨hw, w.2.resolve_right h⟩
    · rintro (⟨h1, h2⟩ | ⟨σ, ⟨h1, h2⟩, h3⟩)
      · refine ⟨⟨x.val, Or.inl h2⟩, h1, HSTorus.ext ?_⟩
        rw [val_Q]
        exact q_of_notMem_VPlus (Set.disjoint_left.1 (disjoint_VMinus_VPlus ζ u₀ P) h2)
      · refine ⟨⟨σ, Or.inr h2⟩, h1, HSTorus.ext ?_⟩
        rw [val_Q, q_of_mem_VPlus h2]
        exact h3
  rw [he]
  exact hO.preimage HSTorus.continuous_val


/-- **`π ∘ Q : W → T`**, `π` on `V₋`, `π ∘ P` on `V₊`. -/
def piQ (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) (w : W ζ u₀ P) : Tor ζ :=
  orbitMk (Multiplicative ℤ) (Q ζ u₀ P w)

theorem logF_mk {σ : HS 2} (h : σ ∈ hsTorusOmega) :
    HSTorus.logF (HSTorus.mk ζ σ h) = hsTorusF σ := rfl

theorem logF_Q (w : W ζ u₀ P) : HSTorus.logF (Q ζ u₀ P w) = hsTorusF (q ζ u₀ P w) := rfl

/-- **`π ∘ Q` is injective**: two points of `W` with the same class have values of `F` within `2ζ`
of each other, so they differ by `B_ζ⁰`; and `Q` is injective (`P` keeps the side). -/
theorem injective_piQ (hζ : 0 < ζ) : Function.Injective (piQ ζ u₀ P) := by
  intro w w' h
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h
  have hl := HSTorus.logF_smul n (Q ζ u₀ P w)
  rw [hn, logF_Q, logF_Q] at hl
  have h1 := abs_lt.1 (q_spec w).2.1
  have h2 := abs_lt.1 (q_spec w').2.1
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  exact injective_Q hn

theorem continuous_piQ : Continuous (piQ ζ u₀ P) := continuous_quot_mk.comp continuous_Q

theorem isOpenMap_piQ : IsOpenMap (piQ ζ u₀ P) :=
  (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)).comp isOpenMap_Q

theorem isOpenEmbedding_piQ (hζ : 0 < ζ) : IsOpenEmbedding (piQ ζ u₀ P) :=
  .of_continuous_injective_isOpenMap continuous_piQ (injective_piQ hζ) isOpenMap_piQ

theorem piQ_notMem_K (hζ : 0 < ζ) (w : W ζ u₀ P) : piQ ζ u₀ P w ∉ K ζ u₀ :=
  orbitMk_notMem_K hζ (q_spec w).2.1 (q_spec w).2.2

/-- **The gluing map `j₁ : V ∖ ℓ → M₁`**: `π` on `V₋`, `π ∘ P` on `V₊` (`GX.PosposGlue.j₁_of_VMinus`,
`GX.PosposGlue.j₁_of_VPlus`). -/
def j₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (w : W ζ u₀ P) : M₁ hζ hu₀ :=
  ⟨piQ ζ u₀ P w, piQ_notMem_K hζ w⟩

theorem coe_j₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (w : W ζ u₀ P) :
    (j₁ hζ hu₀ w : Tor ζ) = piQ ζ u₀ P w := rfl

theorem isOpenEmbedding_j₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    IsOpenEmbedding (j₁ hζ hu₀ (P := P)) :=
  .of_continuous_injective_isOpenMap (continuous_piQ.subtype_mk _)
    (fun _ _ h => injective_piQ hζ (congrArg Subtype.val h))
    ((isOpenEmbedding_piQ hζ).isOpenMap.codRestrict (s := (M₁ hζ hu₀ : Set (Tor ζ)))
      (piQ_notMem_K hζ))

/-! ## 6. The three structures and the two embeddings -/

/-- **`A₁`**: the HS-torus restricted to `M₁` (DEC-281's bridge, `restrictOpens`). -/
abbrev A₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (M₁ hζ hu₀) :=
  (hsTorusQuotient hζ).toChart.restrictOpens (M₁ hζ hu₀)

/-- **`A₂`**: `HS²` restricted to the strip `V`. -/
abbrev A₂ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (V hζ hu₀ hP) :=
  (SingularHSStructure.ofHSSurface (HS 2)).toChart.restrictOpens (V hζ hu₀ hP)

/-- **`B`**: `HS²` restricted to `W = V ∖ ℓ`. -/
abbrev B (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) :
    SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (W ζ u₀ P) :=
  (SingularHSStructure.ofHSSurface (HS 2)).toChart.restrictOpens (W ζ u₀ P)

theorem B_apply {b : OpenPartialHomeomorph (W ζ u₀ P) (HS 2)} (hb : b ∈ (B ζ u₀ P).atlas)
    (w : W ζ u₀ P) : b w = (w : HS 2) := by
  obtain ⟨b₀, hb₀, hn, rfl⟩ := hb
  rw [SingularHSStructure.toChart_atlas, SingularHSStructure.mem_atlas_ofHSSurface_hs2] at hb₀
  subst hb₀
  rw [OpenPartialHomeomorph.subtypeRestr_coe]
  rfl

/-- **`j₁` is an embedding of structures** `B → A₁`: near every point it reads as `π` or `π ∘ P`,
and `π` is a local HS-isomorphism (`GX.exists_isIso_hsTorusQuotient`). -/
theorem isIsoEmbedding_j₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) :
    (B ζ u₀ P).IsIsoEmbedding (A₁ hζ hu₀) (j₁ hζ hu₀) := by
  haveI := nonempty_W hζ hu₀ P
  haveI : Nonempty (M₁ hζ hu₀) := ⟨j₁ hζ hu₀ (Classical.arbitrary (W ζ u₀ P))⟩
  refine SingularChartStructure.IsIsoEmbedding.of_comp (b := Subtype.val)
    (SingularChartStructure.isIsoEmbedding_restrictOpens_val _ (M₁ hζ hu₀)) ?_
    (isOpenEmbedding_j₁ hζ hu₀)
  refine SingularChartStructure.isIsoEmbedding_of_forall (j := piQ ζ u₀ P)
    (isOpenEmbedding_piQ hζ) (fun w => ?_) (fun w _ b hb hwb e he hwe => ?_)
  · simp [B, SingularHSStructure.ofHSSurface]
  · obtain ⟨ψ, hxψ, hψ, hiso⟩ := exists_isIso_hsTorusQuotient hζ (Q ζ u₀ P w)
    obtain ⟨g, hg⟩ := hiso.2 (Q ζ u₀ P w) hxψ (by simp [hsTorusStructure_sing])
      (hsTorusChart ζ (Q ζ u₀ P w)) (hsTorusChart_mem ζ _)
      (by rw [hsTorusChart_source]; trivial) e he (by rw [hψ]; exact hwe)
    obtain ⟨g', hg'⟩ := q_eventually w
    refine ⟨g * g', ?_⟩
    filter_upwards [continuous_Q.continuousAt.eventually hg, hg'] with w' h1 h2
    rw [hψ] at h1
    rw [B_apply hb, mul_smul, ← h2]
    exact h1

/-- **`j₂ : V ∖ ℓ → V`**, the inclusion. -/
abbrev j₂ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    W ζ u₀ P → V hζ hu₀ hP :=
  opensIncl (W_le_V hζ hu₀ hP)

theorem isIsoEmbedding_j₂ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) :
    (B ζ u₀ P).IsIsoEmbedding (A₂ hζ hu₀ hP) (j₂ hζ hu₀ hP) :=
  haveI := nonempty_W hζ hu₀ P
  SingularChartStructure.isIsoEmbedding_opensIncl _ (W_le_V hζ hu₀ hP)


/-! ## 7. The surgered surface off `x`, `y` -/

/-- **The glued space**: `M₁ ⊔ V` modulo `j₁ w ∼ j₂ w` (the quotient topology). -/
abbrev Space (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) : Type :=
  Causal.Gluing (j₁ hζ hu₀ (P := P)) (j₂ hζ hu₀ hP)

/-- **The glued `(SO₀(1,2), HS²)`-structure** (`SingularChartStructure.glue`). -/
def glued (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    SingularChartStructure (Causal.Flat.lorentz 2) (HS 2) (Space hζ hu₀ hP) :=
  SingularChartStructure.glue (isIsoEmbedding_j₁ hζ hu₀) (isIsoEmbedding_j₂ hζ hu₀ hP)

/-- **The surgered surface off `x`, `y`** (DEC-296), read back as a singular HS-structure through
DEC-281's bridge. -/
def surgered (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    SingularHSStructure (Space hζ hu₀ hP) :=
  SingularHSStructure.ofChart (glued hζ hu₀ hP)

/-- **It is regular.** -/
theorem surgered_sing (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    (surgered hζ hu₀ hP).sing = ∅ := by
  simp [surgered, glued, SingularHSStructure.ofHSSurface]

/-- **It is Hausdorff**: a net of `V ∖ ℓ` converging in `V` to `y ∈ ℓ` has `j₁`-images converging to
`π y` or `π (P y)`, both on the closed leaf `K` (`P ℓ = ℓ`), never in `M₁`. -/
theorem t2Space (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    T2Space (Space hζ hu₀ hP) := by
  haveI := t2Space_hsTorusOrbits hζ
  refine (SingularChartStructure.t2Space_glue_iff (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨-, hy, hn⟩
  -- `y` lies on the leaf
  have hyℓ : (y : HS 2) ∈ leaf u₀ := by
    refine mem_leaf_of_mem_V_notMem_W y.2 fun hyW => ?_
    rw [(isOpenEmbedding_opensIncl (W_le_V hζ hu₀ hP)).isOpen_range.frontier_eq] at hy
    exact hy.2 ⟨⟨y, hyW⟩, rfl⟩
  have hyc : (y : HS 2) ∈ closure (leaf u₀) := subset_closure hyℓ
  obtain ⟨hyC, hyι⟩ := (mem_closure_leafOver_iff u₀).1 hyc
  have hPyc : P • (y : HS 2) ∈ closure (leaf u₀) := by
    refine (mem_closure_leafOver_iff u₀).2 ⟨(HS.smul_mem_closedDS_iff P).2 hyC, ?_⟩
    rw [show (⟨P • (y : HS 2), (HS.smul_mem_closedDS_iff P).2 hyC⟩ : HS.closedDS) =
      P • ⟨(y : HS 2), hyC⟩ from rfl, iota_smul, hyι]
    exact Subtype.ext hP
  set a : Tor ζ := orbitMk (Multiplicative ℤ)
    (HSTorus.mk ζ (y : HS 2) (closure_leaf_subset_omega hu₀ hyc)) with ha
  set b : Tor ζ := orbitMk (Multiplicative ℤ)
    (HSTorus.mk ζ (P • (y : HS 2)) (closure_leaf_subset_omega hu₀ hPyc)) with hb
  have haK : a ∈ K ζ u₀ := ⟨_, hyc, rfl⟩
  have hbK : b ∈ K ζ u₀ := ⟨_, hPyc, rfl⟩
  have hxa : (x : Tor ζ) ≠ a := fun h => x.2 (h ▸ haK)
  have hxb : (x : Tor ζ) ≠ b := fun h => x.2 (h ▸ hbK)
  obtain ⟨N₁, O₁, hN₁, hO₁, hxN₁, haO₁, hd₁⟩ := t2_separation hxa
  obtain ⟨N₂, O₂, hN₂, hO₂, hxN₂, hbO₂, hd₂⟩ := t2_separation hxb
  -- the neighbourhoods in `HS²`
  have hπ : Continuous (orbitMk (Multiplicative ℤ) : HSTorus ζ → Tor ζ) := continuous_quot_mk
  set S₁ : Set (HS 2) := HSTorus.val '' (orbitMk (Multiplicative ℤ) ⁻¹' O₁) with hS₁
  set S₂ : Set (HS 2) := HSTorus.val '' (orbitMk (Multiplicative ℤ) ⁻¹' O₂) with hS₂
  have hval : IsOpenMap (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenMap_subtype_val
  have hS₁o : IsOpen S₁ := hval _ (hO₁.preimage hπ)
  have hS₂o : IsOpen S₂ := hval _ (hO₂.preimage hπ)
  have hmem : ∀ {O : Set (Tor ζ)} {σ : HS 2} (hσ : σ ∈ hsTorusOmega),
      σ ∈ HSTorus.val '' (orbitMk (Multiplicative ℤ) ⁻¹' O) →
        orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ hσ) ∈ O := by
    rintro O σ hσ ⟨τ, hτ, rfl⟩
    exact hτ
  have hyS₁ : (y : HS 2) ∈ S₁ := ⟨_, haO₁, rfl⟩
  have hPyS₂ : P • (y : HS 2) ∈ S₂ := ⟨_, hbO₂, rfl⟩
  have hU : (Subtype.val : M₁ hζ hu₀ → Tor ζ) ⁻¹' (N₁ ∩ N₂) ∈ 𝓝 x :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hN₁.inter hN₂).mem_nhds ⟨hxN₁, hxN₂⟩)
  have hU' : (Subtype.val : V hζ hu₀ hP → HS 2) ⁻¹' (S₁ ∩ (fun σ => P • σ) ⁻¹' S₂) ∈ 𝓝 y :=
    ((hS₁o.inter (hS₂o.preimage (continuous_const_smul P))).preimage
      continuous_subtype_val).mem_nhds ⟨hyS₁, hPyS₂⟩
  obtain ⟨w, ⟨hw1, hw2⟩, hw3, hw4⟩ := hn _ hU _ hU'
  have hw3' : (w : HS 2) ∈ S₁ := hw3
  have hw4' : P • (w : HS 2) ∈ S₂ := hw4
  by_cases hwP : (w : HS 2) ∈ VPlus ζ u₀ P
  · have : piQ ζ u₀ P w ∈ O₂ := by
      have hq := (q_spec w).1
      have e : Q ζ u₀ P w = HSTorus.mk ζ (P • (w : HS 2)) (q_of_mem_VPlus hwP ▸ hq) :=
        HSTorus.ext (q_of_mem_VPlus hwP)
      rw [piQ, e]
      exact hmem _ hw4'
    exact Set.disjoint_left.1 hd₂ hw2 this
  · have : piQ ζ u₀ P w ∈ O₁ := by
      have hq := (q_spec w).1
      have e : Q ζ u₀ P w = HSTorus.mk ζ (w : HS 2) (q_of_notMem_VPlus hwP ▸ hq) :=
        HSTorus.ext (q_of_notMem_VPlus hwP)
      rw [piQ, e]
      exact hmem _ hw3'
    exact Set.disjoint_left.1 hd₁ hw1 this

/-- **It is an HS-surface** (`GX.IsHSSurface`): its regular part, which is all of it. -/
theorem isHSSurface_surgered (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) :
    letI := (surgered hζ hu₀ hP).regChartedSpace
    IsHSSurface (surgered hζ hu₀ hP).regOpens :=
  haveI := t2Space hζ hu₀ hP
  (surgered hζ hu₀ hP).isHSSurface_reg


/-- **The surgered surface off `x`, `y`, all of it** (DEC-296): the glued space is Hausdorff, the
structure is regular, `M₁` (the torus minus the closed leaf) and `V` (the strip) embed by `ι₁`, `ι₂`
as HS-structures, `ι₁ ∘ j₁ = ι₂ ∘ j₂` (`j₁ = π` on `V₋`, `π ∘ P` on `V₊`), and the two images
cover the space. -/
theorem surgered_spec (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    T2Space (Space hζ hu₀ hP) ∧ (surgered hζ hu₀ hP).sing = ∅ ∧
      (A₁ hζ hu₀).IsIsoEmbedding (glued hζ hu₀ hP) (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) ∧
      (A₂ hζ hu₀ hP).IsIsoEmbedding (glued hζ hu₀ hP)
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) ∧
      Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ∘ j₁ hζ hu₀ =
        Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ∘ j₂ hζ hu₀ hP ∧
      range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) ∪
        range (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) = univ := by
  haveI := nonempty_W hζ hu₀ P
  haveI : Nonempty (M₁ hζ hu₀) := ⟨j₁ hζ hu₀ (Classical.arbitrary (W ζ u₀ P))⟩
  haveI : Nonempty (V hζ hu₀ hP) := ⟨j₂ hζ hu₀ hP (Classical.arbitrary (W ζ u₀ P))⟩
  refine ⟨t2Space hζ hu₀ hP, surgered_sing hζ hu₀ hP,
    SingularChartStructure.isIsoEmbedding_glue_ι₁ _ _,
    SingularChartStructure.isIsoEmbedding_glue_ι₂ _ _,
    SingularChartStructure.glue_ι₁_comp_j₁, ?_⟩
  refine eq_univ_of_forall fun z => ?_
  rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨y, rfl⟩

/-! ## 8. What the gluing does -/

theorem j₁_of_VMinus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {w : W ζ u₀ P}
    (h : (w : HS 2) ∈ VMinus ζ u₀) :
    (j₁ hζ hu₀ w : Tor ζ) =
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (w : HS 2) (strip_subset_omega _ _ h)) :=
  congrArg _ (HSTorus.ext (σ := Q ζ u₀ P w) (τ := HSTorus.mk ζ (w : HS 2) _)
    (q_of_notMem_VPlus (Set.disjoint_left.1 (disjoint_VMinus_VPlus ζ u₀ P) h)))

theorem j₁_of_VPlus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {w : W ζ u₀ P}
    (h : (w : HS 2) ∈ VPlus ζ u₀ P) :
    (j₁ hζ hu₀ w : Tor ζ) =
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (P • (w : HS 2)) (strip_subset_omega _ _ h.2)) :=
  congrArg _ (HSTorus.ext (σ := Q ζ u₀ P w) (τ := HSTorus.mk ζ (P • (w : HS 2)) _)
    (q_of_mem_VPlus h))

/-- **`P ℓ = ℓ`**: `P` fixes `u₀`, so it maps the leaf over `u₀` to itself. -/
theorem smul_mem_leaf (hP : P • (u₀ : HS 2) = u₀) {σ : HS 2} (hσ : σ ∈ leaf u₀) :
    P • σ ∈ leaf u₀ := by
  obtain ⟨h, hd, hι⟩ := hσ
  refine ⟨(HS.smul_mem_closedDS_iff P).2 h, (HS.smul_mem_piece_iff P).2 hd, ?_⟩
  rw [show (⟨P • σ, (HS.smul_mem_closedDS_iff P).2 h⟩ : HS.closedDS) = P • ⟨σ, h⟩ from rfl,
    iota_smul, hι]
  exact Subtype.ext hP

/-- **`P` fixes `x = −u₀` too.** -/
theorem smul_neg_u₀ (hP : P • (u₀ : HS 2) = u₀) : P • (-(u₀ : HS 2)) = -(u₀ : HS 2) := by
  rw [hs_smul_neg, hP]

/-- **The twist**: a point `σ ∈ V₊` not fixed by `P` has `π (P σ) ≠ π σ`. -/
theorem orbitMk_smul_ne {σ : HS 2} (h : σ ∈ VPlus ζ u₀ P) (hne : P • σ ≠ σ) :
    orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (P • σ) (strip_subset_omega _ _ h.2)) ≠
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ (strip_subset_omega _ _ h.1)) := by
  intro he
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq he
  have hl := HSTorus.logF_smul n (HSTorus.mk ζ (P • σ) (strip_subset_omega _ _ h.2))
  rw [hn] at hl
  have h1 : hsTorusF (u₀ : HS 2) < hsTorusF σ ∧ hsTorusF σ < hsTorusF (u₀ : HS 2) + ζ :=
    ⟨h.1.2.2.1, h.1.2.2.2⟩
  have h2 : hsTorusF (u₀ : HS 2) < hsTorusF (P • σ) ∧
      hsTorusF (P • σ) < hsTorusF (u₀ : HS 2) + ζ := ⟨h.2.2.2.1, h.2.2.2.2⟩
  change hsTorusF σ = hsTorusF (P • σ) + _ at hl
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  exact hne (congrArg HSTorus.val hn)

/-- **The class of `σ ∈ V₊` is identified with `π (P σ)`**: `ι₂ σ = ι₁ (π (P σ))`. -/
theorem ι₂_eq_ι₁_of_VPlus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS 2} (h : σ ∈ VPlus ζ u₀ P) :
    Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (j₂ hζ hu₀ hP ⟨σ, Or.inr h⟩) =
      Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (P • σ) (strip_subset_omega _ _ h.2)),
          by rw [← j₁_of_VPlus hζ hu₀ (w := ⟨σ, Or.inr h⟩) h]; exact (j₁ hζ hu₀ _).2⟩ := by
  rw [← Causal.Gluing.ι₁_j₁]
  congr 1
  exact Subtype.ext (j₁_of_VPlus hζ hu₀ h)

/-- **… and not with `π σ`** when `P σ ≠ σ`: the gluing is twisted there. -/
theorem ι₂_ne_ι₁_of_VPlus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS 2} (h : σ ∈ VPlus ζ u₀ P) (hne : P • σ ≠ σ) :
    Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (j₂ hζ hu₀ hP ⟨σ, Or.inr h⟩) ≠
      Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ (strip_subset_omega _ _ h.1)),
          orbitMk_notMem_K hζ (by rw [logF_mk]; exact abs_lt.2 ⟨by linarith [h.1.2.2.1,
            h.1.2.2.2], by linarith [h.1.2.2.2]⟩) (by rw [logF_mk]; exact h.1.2.2.1.ne')⟩ := by
  rw [ι₂_eq_ι₁_of_VPlus hζ hu₀ hP h]
  intro he
  have := (SingularChartStructure.isOpenEmbedding_glue_ι₁ (isIsoEmbedding_j₁ hζ hu₀)
    (isIsoEmbedding_j₂ hζ hu₀ hP)).injective he
  exact orbitMk_smul_ne h hne (congrArg Subtype.val this)


/-! ## 9. Labels in coordinates, and the parabolics fixing `u₀ = [(1, 1, 0)]` -/

theorem mk_re {z : ℂ} (hz : z ≠ 0) :
    (RP1.mk z : ℂ).re = (z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + z.im ^ 2) := by
  have hn : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.2 hz).ne'
  rw [RP1.coe_mk hz, Complex.div_re, Complex.conj_re, Complex.conj_im, Complex.normSq_conj,
    Complex.normSq_apply]
  field_simp
  ring

theorem mk_im {z : ℂ} (hz : z ≠ 0) :
    (RP1.mk z : ℂ).im = 2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2) := by
  have hn : z.re * z.re + z.im * z.im ≠ 0 := by
    rw [← Complex.normSq_apply]; exact (Complex.normSq_pos.2 hz).ne'
  rw [RP1.coe_mk hz, Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.normSq_conj,
    Complex.normSq_apply]
  field_simp
  ring

/-- **`F` in the coordinate `z = (a − b)/(a + b)`** of the label `[a : b]`: `e^F = ((a + b)/(a − b))²`,
so `F = −2 log z` and the boost `B_ζ` (`F ↦ F + 2ζ`) acts by `z ↦ e^{−ζ} z`, N56 § 4's affine
coordinate. -/
theorem kLog_mk_im {z : ℂ} (hz : z ≠ 0) (h : z.re ^ 2 ≠ z.im ^ 2) :
    kLog (RP1.mk z : ℂ).im = Real.log ((z.re + z.im) ^ 2 / (z.re - z.im) ^ 2) := by
  have hn : z.re ^ 2 + z.im ^ 2 ≠ 0 := by
    have := Complex.normSq_pos.2 hz
    rw [Complex.normSq_apply] at this
    nlinarith
  have h1 : z.re - z.im ≠ 0 := fun h' => h (by
    have : z.re = z.im := by linarith
    rw [this])
  rw [kLog, mk_im hz]
  congr 1
  have e1 : 1 + 2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2) =
      (z.re + z.im) ^ 2 / (z.re ^ 2 + z.im ^ 2) := by
    field_simp; ring
  have e2 : 1 - 2 * z.re * z.im / (z.re ^ 2 + z.im ^ 2) =
      (z.re - z.im) ^ 2 / (z.re ^ 2 + z.im ^ 2) := by
    field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hn]

theorem lab_rp1ToBdPlus (w : RP1) : lab (rp1ToBdPlus w : HS 2) = w :=
  rp1ToBdPlus.injective (Subtype.ext (by
    rw [rp1ToBdPlus_lab (rp1ToBdPlus_mem_closedDS w), iota_rp1ToBdPlus]))

theorem lab_of_mem_leaf {u : HS.piece 2 .bdPlus} {σ : HS 2} (hσ : σ ∈ leaf u) :
    lab σ = rp1ToBdPlus.symm u := by
  obtain ⟨h, -, hι⟩ := hσ
  apply rp1ToBdPlus.injective
  rw [Homeomorph.apply_symm_apply, rp1ToBdPlus_lab h, hι]

/-- **The base point `u₀ = [(1, 1, 0)]`**, the label `[1 : 0]` (`z₀ = 1` in N56's coordinate). -/
def baseU : HS.piece 2 .bdPlus := rp1ToBdPlus 1

theorem hsTorusX_baseU : 0 < hsTorusX (baseU : HS 2) := by
  rw [baseU, hsTorusX_rp1ToBdPlus, Circle.coe_one, Complex.one_re]; exact one_pos

theorem hsTorusF_baseU : hsTorusF (baseU : HS 2) = 0 := by
  have hX : hsTorusX ((rp1ToBdPlus 1 : HS.piece 2 .bdPlus) : HS 2) ≠ 0 := hsTorusX_baseU.ne'
  show hsTorusF ((rp1ToBdPlus 1 : HS.piece 2 .bdPlus) : HS 2) = 0
  rw [hsTorusF_eq_kLog (rp1ToBdPlus_mem_closedDS 1) hX, lab_rp1ToBdPlus,
    Circle.coe_one, Complex.one_im, kLog]
  norm_num

/-- **The parabolic `P_λ`** of N56 § 4 at `z₀ = 1`, carried to the torus' frame: the image under
`spinLorentz` of `[[1, −2λ], [0, 1]]`, which fixes `[1 : 0]` (`GX.PosposGlue.parab_smul_baseU`) and
acts by `w ↦ w + λ` in `w = 1/(z − 1)`, `z = (a − b)/(a + b)`
(`GX.PosposGlue.slUpper_conj_eq`). -/
def parab (l : ℝ) : Causal.Flat.lorentz 2 := spinLorentz (slUpper (-(2 * l)))

theorem pslEquivLorentz_symm_parab (l : ℝ) :
    pslEquivLorentz.symm (parab l) = pslMk (slUpper (-(2 * l))) := by
  rw [MulEquiv.symm_apply_eq, pslEquivLorentz_mk]; rfl

theorem slUpper_smul_mk (x : ℝ) {z : ℂ} (hz : z ≠ 0) :
    slUpper x • RP1.mk z = RP1.mk ⟨z.re + x * z.im, z.im⟩ := by
  rw [RP1.sl_smul_mk _ hz, slLin_apply]
  congr 1
  apply Complex.ext <;> simp [slUpper]

theorem parab_smul_baseU (l : ℝ) : parab l • (baseU : HS 2) = baseU := by
  rw [baseU, parab, spinLorentz_smul_rp1ToBdPlus]
  congr 2
  have h1 : (1 : RP1) = RP1.mk 1 := by
    have := RP1.mk_circle 1
    rw [Circle.coe_one, one_pow] at this
    exact this.symm
  rw [h1, slUpper_smul_mk _ one_ne_zero]
  congr 1
  apply Complex.ext <;> simp

/-- **`P_λ` in N56's affine coordinate**: with `C = [[1, −1], [1, 1]]` (`[z : 1] = C [a : b]`,
`det C = 2 > 0`), `C · [[1, −2λ], [0, 1]] = [[1 + λ, −λ], [λ, 1 − λ]] · C`, the matrix
`P_λ = [[1 + λz₀, −λz₀²], [λ, 1 − λz₀]]` of N56 § 4 at `z₀ = 1`. -/
theorem slUpper_conj_eq (l : ℝ) :
    !![(1 : ℝ), -1; 1, 1] * !![(1 : ℝ), -(2 * l); 0, 1] =
      !![1 + l, -l; l, 1 - l] * !![(1 : ℝ), -1; 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem lab_parab_smul (l : ℝ) {σ : HS 2} (h : σ ∈ HS.closedDS) :
    lab (parab l • σ) = slUpper (-(2 * l)) • lab σ := by
  rw [lab_smul _ h, pslEquivLorentz_symm_parab, pslMk_smul]

theorem kLog_pos_lt_one {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 3) : 0 < kLog y ∧ kLog y < 1 := by
  have hq : 1 < (1 + y) / (1 - y) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hq2 : (1 + y) / (1 - y) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨Real.log_pos hq, ?_⟩
  rw [kLog, Real.log_lt_iff_lt_exp (by linarith)]
  linarith [Real.exp_one_gt_d9]

/-! ## 10. The instance `ζ = 1`, `z₀ = 1`, `λ = 5` -/

/-- The label `[1 : 1/100]` of the instance's point. -/
def labOne : ℂ := ⟨1, 1 / 100⟩

theorem labOne_ne : labOne ≠ 0 := fun h => by
  have := congrArg Complex.re h; simp [labOne] at this

/-- **The instance's point `σ₁`**: the point at height `0` of the leaf over the label `[1 : 1/100]`,
just to the right of `ℓ`. -/
def σ₁ : HS 2 := leafPt0 (rp1ToBdPlus (RP1.mk labOne))

theorem parab_five_lab : slUpper (-(2 * 5)) • RP1.mk labOne = RP1.mk ⟨9 / 10, 1 / 100⟩ := by
  rw [slUpper_smul_mk _ labOne_ne]
  congr 1
  apply Complex.ext <;> norm_num [labOne]

theorem σ₁_spec : σ₁ ∈ HS.piece 2 .deSitter ∧ lab σ₁ = RP1.mk labOne := by
  have hm := leafPt0_mem (rp1ToBdPlus (RP1.mk labOne))
  exact ⟨leafOver_subset_deSitter _ _ hm, by
    unfold σ₁; rw [lab_of_mem_leaf hm, Homeomorph.symm_apply_apply]⟩

theorem σ₁_mem_VPlus : σ₁ ∈ VPlus 1 baseU (parab 5) := by
  obtain ⟨hd, hl⟩ := σ₁_spec
  have hc := mem_closedDS_of_mem_deSitter hd
  have hPd : parab 5 • σ₁ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hd
  have hPc := mem_closedDS_of_mem_deSitter hPd
  have hPl : lab (parab 5 • σ₁) = RP1.mk ⟨9 / 10, 1 / 100⟩ := by
    rw [lab_parab_smul 5 hc, hl, parab_five_lab]
  have hne : (⟨9 / 10, 1 / 100⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; norm_num at this
  have hX : 0 < hsTorusX σ₁ := by
    rw [hsTorusX_eq_lab hc, hl, mk_re labOne_ne]; simp [labOne]; norm_num
  have hPX : 0 < hsTorusX (parab 5 • σ₁) := by
    rw [hsTorusX_eq_lab hPc, hPl, mk_re hne]; norm_num
  have hF := kLog_pos_lt_one (y := (RP1.mk labOne : ℂ).im)
    (by rw [mk_im labOne_ne]; simp [labOne]; norm_num)
    (by rw [mk_im labOne_ne]; simp [labOne]; norm_num)
  have hPF := kLog_pos_lt_one (y := (RP1.mk ⟨9 / 10, 1 / 100⟩ : ℂ).im)
    (by rw [mk_im hne]; norm_num) (by rw [mk_im hne]; norm_num)
  refine ⟨⟨hd, hX, ?_, ?_⟩, hPd, hPX, ?_, ?_⟩ <;>
    simp only [hsTorusF_baseU, zero_add, hsTorusF_eq_kLog hc hX.ne', hl,
      hsTorusF_eq_kLog hPc hPX.ne', hPl]
  · exact hF.1
  · exact hF.2
  · exact hPF.1
  · exact hPF.2

theorem parab_five_smul_σ₁_ne : parab 5 • σ₁ ≠ σ₁ := by
  intro h
  have hd := σ₁_spec.1
  have hc := mem_closedDS_of_mem_deSitter hd
  have := congrArg lab h
  rw [lab_parab_smul 5 hc, σ₁_spec.2, parab_five_lab] at this
  have hne : (⟨9 / 10, 1 / 100⟩ : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; norm_num at this
  have him := congrArg (fun w : RP1 => (w : ℂ).im) this
  rw [mk_im hne, mk_im labOne_ne] at him
  norm_num [labOne] at him

/-- **The instance** (roadmap: `ζ = 1`, `u₀` of label `z₀ = 1`, `P` from `λ = 5`): the glued space
is Hausdorff and regular, the point `σ₁ ∈ V₊` (`P σ₁ ≠ σ₁`) is identified with `π (P σ₁)`, which
differs from `π σ₁` in the torus (the glued-space inequality is `ι₂_ne_ι₁_of_VPlus`). -/
theorem five_instance :
    σ₁ ∈ VPlus 1 baseU (parab 5) ∧ parab 5 • σ₁ ≠ σ₁ ∧
      T2Space (Space one_pos hsTorusX_baseU (parab_smul_baseU 5)) ∧
      (surgered one_pos hsTorusX_baseU (parab_smul_baseU 5)).sing = ∅ ∧
      Causal.Gluing.ι₂ (j₁ one_pos hsTorusX_baseU) (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5) ⟨σ₁, Or.inr σ₁_mem_VPlus⟩) =
        Causal.Gluing.ι₁ (j₁ one_pos hsTorusX_baseU)
          (j₂ one_pos hsTorusX_baseU (parab_smul_baseU 5))
          ⟨orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (parab 5 • σ₁)
            (strip_subset_omega _ _ σ₁_mem_VPlus.2)), by
              rw [← j₁_of_VPlus one_pos hsTorusX_baseU (w := ⟨σ₁, Or.inr σ₁_mem_VPlus⟩)
                σ₁_mem_VPlus]
              exact (j₁ one_pos hsTorusX_baseU _).2⟩ ∧
      orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (parab 5 • σ₁)
          (strip_subset_omega _ _ σ₁_mem_VPlus.2)) ≠
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 σ₁ (strip_subset_omega _ _ σ₁_mem_VPlus.1)) :=
  ⟨σ₁_mem_VPlus, parab_five_smul_σ₁_ne, t2Space _ _ _, surgered_sing _ _ _,
    ι₂_eq_ι₁_of_VPlus _ _ _ σ₁_mem_VPlus, orbitMk_smul_ne σ₁_mem_VPlus parab_five_smul_σ₁_ne⟩

end PosposGlue

end GX
