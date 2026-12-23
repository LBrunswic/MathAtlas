import GX.BBS.HSPosposCausal

/-!
# The pospos surgery for `λ ≥ −tanh(ζ/4)`: closed causal curves through the cut leaf, and the sharp dichotomy

Research target `T-bbs-pospos-survival` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N59
§ 1): the contrast of `GX.BBS.HSPosposCausal`, read on DEC-296's surgered surface
(`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU = [1 : 0]`, `P = PosposGlue.parab λ`) of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2171). **No label is marked**: `bbsrem:pospos`
also claims the necessity of positivity in `bbsprop:hyphyp`, the causality of the surgered region
and that every leaf of `𝓕₂` joins the two boundary components; and which sign of `λ` is the
printed « positive way » is not decided here. 0 `sorry`, standard axioms only.

> The main argument in the proof above is that if this surgery is performed in the positive way,
> so that $x$ and $y$ become positive tachyons, then the resulting spacetime still admits two CCC,
> leaves of the foliation $\cF_{2}$. (l.2167–2169)

## Main declarations

* **Base-pointed CCCs** (general, namespace `GX.PosposSurvival`):
  `GX.PosposSurvival.exists_ccc_of_futPathRel` / `…_of_isoFutLeafRel` (the loop of
  `SingularHSStructure.hasCCC_of_futPathRel` with `γ 0 = x` and `y` on it);
  `GX.PosposSurvival.isClosedCausalCurve_comp_of_isIso` (an HS-isomorphism defined everywhere pushes
  CCCs forward, the converse direction of `GX.PosposCausal.isClosedCausalCurve_symm_comp`);
  `GX.PosposSurvival.isClosedCausalCurve_restrictTo` (a CCC inside an open `U` is one of
  `restrictTo U`).
* **(1) The return with its midpoint** (any `u₀` over `I`, any `P` fixing `u₀`, as
  `GX.PosposLeaf.leafReturn`): `GX.PosposLeaf.leafReturn_mid`, `leafReturn`'s proof rerun with the
  end `q` of its first arc kept (`E2`: `q = bandMap …`, a point of `ι₁ (M₁)`): `ℓpt v →⁺ q →⁺
  ℓpt (B_ζ⁻¹ P v)`. `GX.PosposLeaf.ι₂_ℓV_notMem_range_ι₁`: the cut leaf misses `ι₁ (M₁)`.
* **(2) The fixed leaf** `GX.PosposLeaf.exists_ccc_of_returnFixed`: for `v ≠ u₀`,
  `B_ζ⁻¹ P v = v`, `P v` off the exit arc, a CCC `γ` of the surgered surface with `γ 0 = ℓpt v`.
* **(3) The frame**: `GX.PosposSurvival.frameC_mul_boostSL1` (`C B̃_ζ = S_ζ C`, so `B_ζ` is
  `z ↦ e^{−ζ} z` in the coordinate of `GX.Pospos`: `GX.PosposSurvival.S_smul_pt`),
  `GX.PosposSurvival.frameC_mul_slUpper` (`C U(−2λ) = S_ζ R_{−λ}⁻¹ C`). For `R_{−λ} w = w`,
  `v = C⁻¹ w` is a fixed label (`GX.PosposSurvival.returnLabel_fixed`), `v ≠ u₀`
  (`GX.PosposSurvival.ne_baseU_of_fixed`), and the label of `P_λ v` in the frame is `S_ζ w`, off
  `pt '' [e^{−ζ}, 1]` whenever `w ∉ E ζ 1 = pt '' [1, e^ζ]` (`GX.PosposSurvival.exit_of_fixed`).
  Assembly at a fixed point: `GX.PosposSurvival.exists_ccc_of_fixed` (any `λ`).
* **(Headline) The regime** `λ ≥ −tanh(ζ/4)`: `GX.PosposSurvival.exists_ccc_cutLeaf`, a photon
  `v ≠ u₀` with `B_ζ⁻¹ P_λ v = v` and a CCC through `ℓpt v ∈ D′` (`GX.Pospos.survival_orbit` at
  `R ζ 1 (−λ)`); for `λ > −tanh(ζ/4)`, `GX.PosposSurvival.exists_two_ccc_cutLeaf`, two such CCCs
  starting at two distinct points of the cut leaf (`GX.Pospos.survival`'s two fixed points).
* **(4) The dichotomy** `GX.PosposSurvival.ccc_meets_region_iff`: some CCC of the surgered surface
  meets `D′ = GX.PosposCausal.region` iff `−tanh(ζ/4) ≤ λ`.
* **The other component** `GX.PosposSurvival.hasCCC_otherComponent`: for every `λ`, a CCC of the
  surgered surface inside `GX.PosposCausal.regionMinus` (`D_J`, `X < 0`), the image under `ι₁` of
  the torus loop `GX.hsTorusLoopJ`, which misses the closed leaf `K`.
* **(5) The completed surface** `GX.PosposSurvival.completed_ccc_meets_iff` (`λ ≠ 0`): on the
  compact completed surface of `GX.PosposIso.pospos_complete_iso`, some CCC meets `Φ (D′)` iff
  `−tanh(ζ/4) ≤ λ`.
* **Instances** (`ζ = 1`): `GX.PosposSurvival.survival_one_instance` (`λ = 1`: `v` from
  `GX.Pospos.posposThreshold_survival_instance`'s fixed point of `R 1 1 (−1)`, `B₁⁻¹ P₁ v = v`, a
  CCC through `ℓpt v ∈ D′`; the dichotomy at `λ = −1`, no CCC meets `D′`, and at `λ = 1`, one
  does); `GX.PosposSurvival.returnFixed_one_instance` (the hypotheses of
  `exists_ccc_of_returnFixed` met); `GX.PosposSurvival.two_ccc_one_instance` (two CCCs with
  distinct base points in `D′`).

## Hypothesis checklist

| roadmap (T-bbs-pospos-survival) / N59 § 1 | here |
|---|---|
| (1) `leafReturn` with its midpoint `q ∈ range ι₁`, proved by rerunning the proof | ✓ `leafReturn_mid`, same hypotheses as `leafReturn` (general `u₀`, `P`); `HSPosposLeafReturn.lean` untouched |
| (1) `ι₂ (ℓV v) ∉ range ι₁` | ✓ `ι₂_ℓV_notMem_range_ι₁` |
| (2) `v ≠ u₀`, `B_ζ⁻¹ P v = v`, `P v` off the exit arc ⇒ a CCC through `ι₂ (ℓV v)` | ✓ `exists_ccc_of_returnFixed`, for any `u₀` over `I` and `P` fixing it (⚠ weakened: not only `baseU`, `parab λ`), with the base point `γ 0` |
| (3) `λ ≥ −tanh(ζ/4)`: `survival_orbit` at `R ζ 1 (−λ)`, `w = C • v`, `returnLabel_rp1`, the exit condition from `w ∉ E` | ✓ `exists_ccc_cutLeaf`; the frame gives `C B̃ C⁻¹ = S_ζ`, which sends `E ζ 1 = pt '' [1, e^ζ]` onto `pt '' [e^{−ζ}, 1]`, as the roadmap expected (`frameC_mul_boostSL1`, `S_smul_pt`) |
| (3) `λ > −tanh(ζ/4)`: two CCCs with `γ₁ 0 ≠ γ₂ 0` on the cut leaf | ✓ `exists_two_ccc_cutLeaf`; `γ₂ 0 ∉ range γ₁` not proved (welcome, not required) |
| (4) the dichotomy | ✓ `ccc_meets_region_iff` |
| (5) the completed surface, `λ ≠ 0` | ✓ `completed_ccc_meets_iff` |
| the other component keeps a CCC, every `λ` | ✓ `hasCCC_otherComponent` |
| instance `ζ = 1`, `λ = 1`; the dichotomy at `λ = −1` and `λ = 1` | ✓ `survival_one_instance` |
| « do not decide which sign of `λ` is the printed positive way » | ✓ not decided; everything is stated in `λ` |

## SCOPE (disclosed)

* **(a) Readings.** As `GX.BBS.HSPosposCausal`: `D′` is `GX.PosposCausal.region`; « leaves of the
  foliation `𝓕₂` » is `GX.BBS.HSTorusModel` SCOPE (a)'s `1`-isotropic leaves. The CCCs built here run
  along future `1`-leaves (they are the loops of chains of future `1`-arcs, `IsoFutLeafRel 1`), but
  the statements record only « CCC with base point on the cut leaf »; that these CCCs *are*
  closed leaves is not stated; `GX.BBS.HSPosposClosedLeaves` gives the closed leaves, each the range
  of a CCC built there.
* **(b) Not decided.** Which sign of `λ` is the printed « positive way » (l.2168). The regime proved
  is `λ ≥ −tanh(ζ/4)`, i.e. `(−λ) · 1 ≤ tanh(ζ/4)` for `GX.Pospos.R ζ 1 (−λ)`
  (`HSPosposLeafReturn` SCOPE (b)); it contains `λ = 0` (no surgery) and every `λ > 0`.
* **(c) « two CCC ».** For `λ > −tanh(ζ/4)` two CCCs start at two distinct points of the cut leaf;
  at `λ = −tanh(ζ/4)` one is proved through the cut leaf. Whether the printed « two » counts these,
  or the closed leaves of both de Sitter components (`hasCCC_otherComponent` gives one in `D_J` for
  every `λ`), is not decided.
* **(d) Not here.** The surgery in both components (T-bbs-pospos-both); the region's connectedness
  (`HSPosposCausal` SCOPE (0)); « every leaf joins the two boundary components ».
* **(e) Nothing printed is asserted or refuted.**
* **(f) Build.** `GX.PosposLeaf.leafReturn_mid` reruns `leafReturn`'s 250-line proof and needs
  `maxHeartbeats 400000` (the original statement fits in the default).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Int.fract_eq_self`,
`Metric.eventually_nhds_iff`, `OpenPartialHomeomorph.subtypeRestr_source`; builds on the strict
`GX.BBS.HSPosposCausal` (and through it `GX.BBS.HSPosposLeafReturn`, `GX.BBS.HSPosposGlue`,
`GX.BBS.PosposThreshold`, `GX.BBS.PosposReturnMap`, `GX.BBS.HSIsotropicOrient`,
`GX.BBS.HSTorusModel`, `GX.BBS.HSPosposIso`); lean-causal's `Causal.Gluing` only through them
(DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

namespace PosposSurvival

open PosposGlue PosposLeaf PosposCausal

/-! ## 1. Closed causal curves with a base point, pushed forward by HS-isomorphisms -/

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}

/-- **Two future causal paths `x → y → x` with `x ≠ y` give a closed causal curve through `x` and
`y`** (the construction of `GX.SingularHSStructure.hasCCC_of_futPathRel`, with its base point
`γ 0 = x` recorded). -/
theorem exists_ccc_of_futPathRel {x y : M} (h₁ : A.FutPathRel x y) (h₂ : A.FutPathRel y x)
    (hne : x ≠ y) : ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 = x ∧ ∃ t, γ t = y := by
  obtain ⟨γ₁, T₁, hT₁, hc₁, hx₁, hy₁⟩ := h₁
  obtain ⟨γ₂, T₂, hT₂, hc₂, hy₂, hx₂⟩ := h₂
  have hT₁p : 0 < T₁ := by
    rcases hT₁.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← hx₁ 0 le_rfl, hy₁ 0 (le_of_eq h.symm)]) hne
  have hT₂p : 0 < T₂ := by
    rcases hT₂.lt_or_eq with h | h
    · exact h
    · exact absurd (by rw [← hx₂ 0 (le_of_eq h.symm), hy₂ 0 le_rfl]) hne
  obtain ⟨hη, hηx, hηT, hηy⟩ :=
    SingularHSStructure.pathConcat_spec hT₁ hT₂ hc₁ hc₂ hx₁ hy₁ hy₂ hx₂
  set η := pathConcat γ₁ γ₂ T₁ with hηdef
  set T := T₁ + T₂ with hTdef
  have hT : 0 < T := by linarith
  obtain ⟨hζ, -, -, -⟩ := SingularHSStructure.pathConcat_spec hT.le hT.le hη hη hηx hηT hηx hηT
  have h0 : η (T * Int.fract (0 : ℝ)) = x := by
    rw [Int.fract_zero, mul_zero, hηx 0 le_rfl]
  have h1 : η (T * Int.fract (T₁ / T)) = y := by
    rw [Int.fract_eq_self.2 ⟨div_nonneg hT₁ hT.le, (div_lt_one hT).2 (by linarith)⟩,
      mul_div_cancel₀ _ hT.ne', hηy]
  refine ⟨fun t => η (T * Int.fract t),
    ⟨SingularHSStructure.isFutureCausalCurve_of_locally fun s => ?_,
      fun t => by simp only [Int.fract_add_one], 0, T₁ / T, ?_⟩, h0, T₁ / T, h1⟩
  · set n : ℤ := ⌊s⌋ with hn
    refine ⟨fun t => pathConcat η η T (T * t + T * (1 - n)), hζ.comp_affine_pos hT _, ?_⟩
    have hmem : Ioo ((n : ℝ) - 1) (n + 1) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith [Int.floor_le s]) (by linarith [Int.lt_floor_add_one s])
    filter_upwards [hmem] with t ht
    show η (T * Int.fract t) = pathConcat η η T (T * t + T * (1 - n))
    rcases lt_or_ge t n with htn | htn
    · have hf : Int.fract t = t - (n - 1) := by
        rw [Int.fract, show ⌊t⌋ = n - 1 from
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩]
        push_cast; ring
      rw [hf, pathConcat_of_le (by nlinarith)]
      congr 1; ring
    · have hf : Int.fract t = t - n := by
        rw [Int.fract, show ⌊t⌋ = n from Int.floor_eq_iff.2 ⟨htn, by linarith [ht.2]⟩]
      rw [hf]
      rcases htn.lt_or_eq with htn' | htn'
      · rw [pathConcat_of_lt (by nlinarith)]
        congr 1; ring
      · rw [← htn', sub_self, mul_zero, show T * (n : ℝ) + T * (1 - n) = T by ring,
          pathConcat_of_le le_rfl, hηx 0 le_rfl, hηT T le_rfl]
  · show η (T * Int.fract 0) ≠ η (T * Int.fract (T₁ / T))
    rw [h0, h1]
    exact hne

/-- **A closed oriented chain `x →⁺ y →⁺ x` with `x ≠ y` gives a CCC through `x` and `y`.** -/
theorem exists_ccc_of_isoFutLeafRel {ε : ℝ} {x y : M} (h₁ : A.IsoFutLeafRel ε x y)
    (h₂ : A.IsoFutLeafRel ε y x) (hne : x ≠ y) :
    ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 = x ∧ ∃ t, γ t = y :=
  exists_ccc_of_futPathRel h₁.futPathRel h₂.futPathRel hne

/-- **An HS-isomorphism defined everywhere pushes closed causal curves forward.** -/
theorem isClosedCausalCurve_comp_of_isIso {B : SingularHSStructure N}
    {Φ : OpenPartialHomeomorph M N} (hΦ : A.IsIso B Φ) (hsrc : Φ.source = univ) {γ : ℝ → M}
    (hγ : A.IsClosedCausalCurve γ) : B.IsClosedCausalCurve (Φ ∘ γ) := by
  obtain ⟨⟨hγc, hγl⟩, hper, s₁, s₂, hne⟩ := hγ
  have hΦc : Continuous Φ := by
    rw [← continuousOn_univ, ← hsrc]; exact Φ.continuousOn
  refine ⟨⟨hΦc.comp hγc, fun s => ?_⟩, fun s => by simp only [Function.comp_apply, hper s], s₁, s₂,
    fun h => hne (Φ.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial) h)⟩
  set x := γ s
  have hxs : x ∈ Φ.source := by rw [hsrc]; trivial
  have hxsing : x ∉ A.sing :=
    SingularHSStructure.IsFutureCausalCurve.notMem_sing ⟨hγc, hγl⟩ s
  have hΦx : Φ x ∉ B.sing := fun h => hxsing ((hΦ.1 x hxs).1 h)
  obtain ⟨e', he', hxe'⟩ := B.exists_chart hΦx
  obtain ⟨e, he, ε, hε, h⟩ := hγl s
  have hxe : x ∈ e.source := (h s ⟨by linarith, by linarith⟩).1
  obtain ⟨g, hg⟩ := hΦ.2 x hxs hxsing e he hxe e' he' hxe'
  have hev : ∀ᶠ t in 𝓝 s, e' (Φ (γ t)) = g • e (γ t) ∧ Φ (γ t) ∈ e'.source :=
    hγc.continuousAt.eventually (hg.and (hΦc.continuousAt.eventually
      (e'.open_source.mem_nhds hxe')))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨e', he', min ε δ, lt_min hε hδ, fun a ha => ?_⟩
  have m1 := min_le_left ε δ
  have m2 := min_le_right ε δ
  have hda : dist a s < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]
  refine ⟨(hball hda).2, fun b hb hab => ?_⟩
  have hdb : dist b s < δ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2]
  have ha' : a ∈ Ioo (s - ε) (s + ε) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : b ∈ Ioo (s - ε) (s + ε) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hd := (h a ha').2 b hb' hab
  simp only [Function.comp_apply]
  rw [(hball hda).1, (hball hdb).1, dsLe_smul_iff]
  exact hd

/-- **A closed causal curve with values in an open set `U` is one of the restriction to `U`**
(the converse of `GX.PosposCausal.isClosedCausalCurve_val`). -/
theorem isClosedCausalCurve_restrictTo {U : Opens M} {γ : ℝ → U}
    (hγ : A.IsClosedCausalCurve (Subtype.val ∘ γ)) : (A.restrictTo U).IsClosedCausalCurve γ := by
  obtain ⟨⟨hγc, hγl⟩, hper, s₁, s₂, hne⟩ := hγ
  refine ⟨⟨continuous_induced_rng.2 hγc, fun s => ?_⟩, fun s => Subtype.ext (hper s), s₁, s₂,
    fun h => hne (by simp only [Function.comp_apply, h])⟩
  obtain ⟨e, he, ε, hε, h⟩ := hγl s
  refine ⟨e.subtypeRestr ⟨γ s⟩, ⟨e, he, ⟨γ s⟩, rfl⟩, ε, hε, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · rw [OpenPartialHomeomorph.subtypeRestr_source]; exact (h a ha).1
  · exact (h a ha).2 b hb hab

end General

end PosposSurvival

/-! ## 2. The first return through `ι₁ (M₁)`, and the cut leaf off `ι₁ (M₁)` -/

namespace PosposLeaf

open PosposGlue

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

set_option maxHeartbeats 400000 in
/-- **The first return through a point of `M₁`** (the proof of `GX.PosposLeaf.leafReturn`, rerun
with its midpoint exposed): under `leafReturn`'s hypotheses, the chain from `ℓpt v` to
`ℓpt (B_ζ⁻¹ P v)` passes through a point `q` of `ι₁ (M₁)`, the end of the first arc read in the
band (`E2`). -/
theorem leafReturn_mid (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    ∃ q ∈ range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)),
      (surgered hζ hu₀ hP).IsoFutLeafRel 1
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) q ∧
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 q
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
  exact ⟨_, ⟨_, rfl⟩, A1, SingularHSStructure.isoFutLeafRel_trans A2 A3⟩

/-- **The cut leaf misses `ι₁ (M₁)`**: `ℓ` is disjoint from `W = V ∖ ℓ`
(`GX.PosposGlue.leaf_disjoint_W`), and `ι₁ m = ι₂ σ` forces `σ ∈ W`. -/
theorem ι₂_ℓV_notMem_range_ι₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) :
    Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) ∉
      range (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) := by
  rintro ⟨m, hm⟩
  obtain ⟨w, -, hw⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff (isOpenEmbedding_j₁ hζ hu₀).injective
    (isOpenEmbedding_opensIncl (W_le_V hζ hu₀ hP)).injective).1 hm
  have hwl : (w : HS 2) ∈ leaf u₀ := by
    have h := congrArg Subtype.val hw
    change (w : HS 2) = (pairPt u₀ v hv.symm : HS 2) at h
    rw [h]
    exact pairPt_mem_leaf v hv.symm
  exact Set.disjoint_left.1 (leaf_disjoint_W hu₀ ζ P) hwl w.2

/-- **A fixed point of the return map gives a closed causal curve through the cut leaf**: for
`v ≠ u₀` with `B_ζ⁻¹ P v = v` and `P v` off the exit arc, a CCC of the surgered surface with
`γ 0 = ℓpt v` (the chain `ℓpt v → q → ℓpt v` of `leafReturn_mid`, `q ∈ ι₁ (M₁)`, `q ≠ ℓpt v`). -/
theorem exists_ccc_of_returnFixed (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀)
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • P • v = v)
    (hexit : ((P • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc ζ u₀) :
    ∃ γ : ℝ → Space hζ hu₀ hP, (surgered hζ hu₀ hP).IsClosedCausalCurve γ ∧
      γ 0 = Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) := by
  obtain ⟨q, hq, h₁, h₂⟩ := leafReturn_mid hζ hu₀ hP hv hexit
  have e : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      (ℓV hζ hu₀ hP ((HS.boost (1 : Fin 2) ζ)⁻¹ • P • v) (returnLabel_ne hζ.le hu₀ hexit)) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) :=
    congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext
      (show (pairPt u₀ _ (returnLabel_ne hζ.le hu₀ hexit).symm : HS 2) =
          (pairPt u₀ v hv.symm : HS 2) from congrArg Subtype.val (pairPt_congr _ rfl hfix)))
  rw [e] at h₂
  have hne : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) ≠ q := fun h =>
    ι₂_ℓV_notMem_range_ι₁ hζ hu₀ hP hv (h ▸ hq)
  obtain ⟨γ, hγ, h0, -⟩ := PosposSurvival.exists_ccc_of_isoFutLeafRel h₁ h₂ hne
  exact ⟨γ, hγ, h0⟩

end PosposLeaf

namespace PosposSurvival

open PosposGlue PosposLeaf PosposCausal

/-! ## 3. Fixed points of `R_{−λ}` in the frame of `GX.Pospos` -/

/-- `C B̃_ζ = S_ζ C`: in the affine coordinate of `GX.Pospos`, `B_ζ` is `z ↦ e^{−ζ} z`. -/
theorem frameC_mul_boostSL1 (ζ : ℝ) : frameC * boostSL1 ζ = Pospos.S ζ * frameC := by
  have hc := Real.cosh_eq (ζ / 2)
  have hs := Real.sinh_eq (ζ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameC, boostSL1, Pospos.S, Matrix.mul_apply, Fin.sum_univ_two, hc, hs] <;> ring

/-- `S_ζ • pt t = pt (e^{−ζ} t)`. -/
theorem S_smul_pt (ζ t : ℝ) : Pospos.S ζ • Pospos.pt t = Pospos.pt (Real.exp (-ζ) * t) := by
  rw [Pospos.pt, Pospos.pt, RP1.sl_smul_mk _ (Pospos.pt_vec_ne_zero _),
    Pospos.mk_eq_mk_iff_cross (slLin_ne_zero _ (Pospos.pt_vec_ne_zero _))
      (Pospos.pt_vec_ne_zero _), slLin_apply]
  have hAB := Pospos.exp_half_mul ζ
  have hA := Pospos.exp_neg_eq_sq ζ
  simp [Pospos.S, -Complex.ofReal_exp, -Complex.ofReal_mul]
  rw [hA]
  linear_combination -(t * Real.exp (-(ζ / 2))) * hAB

/-- `C U(−2λ) = S_ζ R_{−λ}⁻¹ C`: in the frame, `P_λ` reads `S_ζ R_{−λ}⁻¹`. -/
theorem frameC_mul_slUpper (ζ l : ℝ) :
    frameC * slUpper (-(2 * l)) = Pospos.S ζ * (Pospos.R ζ 1 (-l))⁻¹ * frameC := by
  have hS : Pospos.S ζ = frameC * boostSL1 ζ * frameC⁻¹ := by
    rw [frameC_mul_boostSL1, mul_inv_cancel_right]
  rw [← frameC_conj_return ζ l, hS]
  group

/-- **A fixed point of `R_{−λ}` is a fixed label of the return map**: for `R_{−λ} w = w`, the photon
`v = C⁻¹ w` satisfies `B_ζ⁻¹ P_λ v = v`. -/
theorem returnLabel_fixed (ζ l : ℝ) {w : RP1} (hfix : Pospos.R ζ 1 (-l) • w = w) :
    (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w) =
      rp1ToBdPlus (frameC⁻¹ • w) := by
  apply rp1ToBdPlus.symm.injective
  have hinv : (Pospos.R ζ 1 (-l))⁻¹ • w = w := by rw [inv_smul_eq_iff, hfix]
  rw [returnLabel_rp1, Homeomorph.symm_apply_apply, mul_smul, mul_smul, smul_inv_smul, hinv]

/-- **The exit condition at a fixed point outside `E`**: for `R_{−λ} w = w` with `w ∉ E ζ 1`, the
label `C P_λ v = S_ζ w` of `P_λ v` (`v = C⁻¹ w`) is off `pt '' [e^{−ζ}, 1]`. -/
theorem exit_of_fixed (ζ l : ℝ) {w : RP1} (hfix : Pospos.R ζ 1 (-l) • w = w)
    (hw : w ∉ Pospos.E ζ 1) :
    frameC • rp1ToBdPlus.symm (PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w)) ∉
      Pospos.pt '' Icc (Real.exp (-ζ)) 1 := by
  rintro ⟨t, ht, he⟩
  have hinv : (Pospos.R ζ 1 (-l))⁻¹ • w = w := by rw [inv_smul_eq_iff, hfix]
  have h1 : frameC • rp1ToBdPlus.symm (PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w)) =
      Pospos.S ζ • w := by
    rw [PosposGlue.parab, spinLorentz_smul_bdPlus, Homeomorph.symm_apply_apply, ← mul_smul,
      frameC_mul_slUpper ζ l]
    simp only [mul_smul, smul_inv_smul]
    rw [hinv]
  have h2 : Pospos.S ζ • Pospos.pt (Real.exp ζ * t) = Pospos.S ζ • w := by
    rw [S_smul_pt, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, he, h1]
  have h3 := smul_left_cancel _ h2
  apply hw
  rw [← h3]
  refine ⟨Real.exp ζ * t, ⟨?_, ?_⟩, rfl⟩
  · have := mul_le_mul_of_nonneg_left ht.1 (Real.exp_pos ζ).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  · rw [mul_one]
    have := mul_le_mul_of_nonneg_left ht.2 (Real.exp_pos ζ).le
    rwa [mul_one] at this

/-- A fixed label of the return map is not `u₀ = baseU` (`B_ζ` moves `u₀`: `F` grows by `2ζ`). -/
theorem ne_baseU_of_fixed (hζ : 0 < ζ) (l : ℝ) {v : HS.piece 2 .bdPlus}
    (hfix : (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v) : v ≠ baseU := by
  rintro rfl
  have hP : PosposGlue.parab l • baseU = baseU := Subtype.ext (parab_smul_baseU l)
  rw [hP, inv_smul_eq_iff] at hfix
  have hF := (boost_smul_u₀ (ζ := ζ) hsTorusX_baseU).2
  rw [← hfix] at hF
  linarith

/-! ## 4. The regime `λ ≥ −tanh(ζ/4)`: closed causal curves through the cut leaf -/

/-- **A CCC of the surgered surface through the cut leaf at a fixed point of `R_{−λ}` outside `E`**
(any `λ`): `v = C⁻¹ w` is a fixed label of the return map, and the CCC starts at `ℓpt v`. -/
theorem exists_ccc_of_fixed (hζ : 0 < ζ) (l : ℝ) {w : RP1} (hw : w ∉ Pospos.E ζ 1)
    (hfix : Pospos.R ζ 1 (-l) • w = w) :
    ∃ hv : rp1ToBdPlus (frameC⁻¹ • w) ≠ baseU,
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w) =
        rp1ToBdPlus (frameC⁻¹ • w) ∧
      ∃ γ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ ∧
        γ 0 = i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) _ hv) := by
  have hfix' := returnLabel_fixed ζ l hfix
  have hv := ne_baseU_of_fixed hζ l hfix'
  refine ⟨hv, hfix', ?_⟩
  have hexit : ((PosposGlue.parab l • rp1ToBdPlus (frameC⁻¹ • w) : HS.piece 2 .bdPlus) : HS 2) ∉
      exitArc ζ baseU := (mem_exitArc_baseU_iff' ζ _).not.2 (exit_of_fixed ζ l hfix hw)
  exact exists_ccc_of_returnFixed hζ hsTorusX_baseU (parab_smul_baseU l) hv hfix' hexit

/-- **(Headline) For `λ ≥ −tanh(ζ/4)` the surgered surface has a closed causal curve through the cut
leaf**: a photon `v ≠ u₀` with `B_ζ⁻¹ P_λ v = v`, and a CCC `γ` with `γ 0 = ℓpt v ∈ D′`. -/
theorem exists_ccc_cutLeaf (hζ : 0 < ζ) {l : ℝ} (hl : -Real.tanh (ζ / 4) ≤ l) :
    ∃ v : HS.piece 2 .bdPlus, ∃ hv : v ≠ baseU,
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v = v ∧
      ∃ γ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ ∧
        γ 0 = i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv) ∧
        γ 0 ∈ region hζ l := by
  obtain ⟨w, hw, hfix, -⟩ :=
    Pospos.survival_orbit hζ one_pos (l := -l) (by rw [mul_one]; linarith)
  obtain ⟨hv, hfix', γ, hγ, h0⟩ := exists_ccc_of_fixed hζ l hw hfix
  exact ⟨_, hv, hfix', γ, hγ, h0, by rw [h0]; exact Or.inl ⟨_, rfl⟩⟩

/-- **Two closed causal curves through two distinct points of the cut leaf** for
`λ > −tanh(ζ/4)` (the two fixed points of `GX.Pospos.survival`). -/
theorem exists_two_ccc_cutLeaf (hζ : 0 < ζ) {l : ℝ} (hl : -Real.tanh (ζ / 4) < l) :
    ∃ v₁ v₂ : HS.piece 2 .bdPlus, ∃ (hv₁ : v₁ ≠ baseU) (hv₂ : v₂ ≠ baseU), v₁ ≠ v₂ ∧
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v₁ = v₁ ∧
      (HS.boost (1 : Fin 2) ζ)⁻¹ • PosposGlue.parab l • v₂ = v₂ ∧
      ∃ γ₁ γ₂ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ₁ ∧
        (Surf hζ l).IsClosedCausalCurve γ₂ ∧
        γ₁ 0 = i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v₁ hv₁) ∧
        γ₂ 0 = i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v₂ hv₂) ∧
        γ₁ 0 ≠ γ₂ 0 ∧ γ₁ 0 ∈ region hζ l ∧ γ₂ 0 ∈ region hζ l := by
  obtain ⟨-, w₁, w₂, hne, hfixiff, hw₁, hw₂⟩ :=
    Pospos.survival hζ one_pos (l := -l) (by rw [mul_one]; linarith)
  obtain ⟨hv₁, hfix₁, γ₁, hγ₁, h₁⟩ := exists_ccc_of_fixed hζ l hw₁ ((hfixiff w₁).2 (Or.inl rfl))
  obtain ⟨hv₂, hfix₂, γ₂, hγ₂, h₂⟩ := exists_ccc_of_fixed hζ l hw₂ ((hfixiff w₂).2 (Or.inr rfl))
  have hvne : rp1ToBdPlus (frameC⁻¹ • w₁) ≠ rp1ToBdPlus (frameC⁻¹ • w₂) := fun h =>
    hne (smul_left_cancel _ (rp1ToBdPlus.injective h))
  refine ⟨_, _, hv₁, hv₂, hvne, hfix₁, hfix₂, γ₁, γ₂, hγ₁, hγ₂, h₁, h₂, ?_,
    by rw [h₁]; exact Or.inl ⟨_, rfl⟩, by rw [h₂]; exact Or.inl ⟨_, rfl⟩⟩
  rw [h₁, h₂]
  intro h
  have h1 := (isOpenEmbedding_i₂ hζ l).injective h
  have h2 : pairPt baseU (rp1ToBdPlus (frameC⁻¹ • w₁)) hv₁.symm =
      pairPt baseU (rp1ToBdPlus (frameC⁻¹ • w₂)) hv₂.symm :=
    Subtype.ext (congrArg (fun x : V hζ hsTorusX_baseU (parab_smul_baseU l) => (x : HS 2)) h1)
  have h3 := congrArg (dsLabel (-1) neg_one_sq) h2
  rw [dsLabel_neg_pairPt, dsLabel_neg_pairPt] at h3
  exact hvne h3

/-- **The dichotomy**: some closed causal curve of the surgered surface meets `D′` iff
`λ ≥ −tanh(ζ/4)` (`GX.PosposCausal.ccc_avoids_region` below the threshold). -/
theorem ccc_meets_region_iff (hζ : 0 < ζ) (l : ℝ) :
    (∃ γ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ ∧ ∃ s, γ s ∈ region hζ l) ↔
      -Real.tanh (ζ / 4) ≤ l := by
  constructor
  · rintro ⟨γ, hγ, s, hs⟩
    by_contra h
    exact ccc_avoids_region hζ l (not_le.1 h) γ hγ s hs
  · intro hl
    obtain ⟨v, hv, -, γ, hγ, -, h0⟩ := exists_ccc_cutLeaf hζ hl
    exact ⟨γ, hγ, 0, h0⟩

/-! ## 5. The other de Sitter component keeps a closed causal curve -/

/-- **The untouched de Sitter region `D_J` keeps a closed causal curve, for every `λ`**: the loop
`GX.hsTorusLoopJ` of the torus (`X < 0`) misses the closed leaf `K` and is carried by `ι₁` into
`regionMinus`. -/
theorem hasCCC_otherComponent (hζ : 0 < ζ) (l : ℝ) :
    ∃ γ : ℝ → Sp hζ l, (Surf hζ l).IsClosedCausalCurve γ ∧ ∀ s, γ s ∈ regionMinus hζ l := by
  have hγ₀ := isClosedCausalCurve_hsTorusLoopJ hζ
  have hJ : ∀ r, hsTorusLeafPt ζ (hsTorus_neg_exp_ne_zero ζ r) ∈ hsTorusWJ ζ := fun r =>
    hsTorusLeafPt_mem_WJ (neg_lt_zero.2 (Real.exp_pos (-(ζ * r))))
  have hM : ∀ r, hsTorusLoopJ ζ r ∈ (M₁ hζ hsTorusX_baseU : Set (Tor ζ)) := by
    intro r
    show hsTorusLoopJ ζ r ∉ K ζ baseU
    rintro ⟨y, hy, hyx⟩
    obtain ⟨hc, hι⟩ := (mem_closure_leafOver_iff baseU).1 hy
    have hXy : 0 < hsTorusX y.val := by rw [← hsTorusX_iota hc, hι]; exact hsTorusX_baseU
    obtain ⟨c, hc0, hcX⟩ := hsTorusX_of_orbitMk_eq hyx hc
    have hneg := (hJ r).2
    rw [hcX] at hneg
    nlinarith
  set γ₁ : ℝ → M₁ hζ hsTorusX_baseU := fun r => ⟨hsTorusLoopJ ζ r, hM r⟩ with hγ₁def
  have h1 : ((hsTorusQuotient hζ).restrictTo (M₁ hζ hsTorusX_baseU)).IsClosedCausalCurve γ₁ :=
    isClosedCausalCurve_restrictTo hγ₀
  haveI : Nonempty (M₁ hζ hsTorusX_baseU) := ⟨γ₁ 0⟩
  have h2 := isClosedCausalCurve_comp_of_isIso
    (isIso_ι₁Hom hζ hsTorusX_baseU (parab_smul_baseU l))
    (IsOpenEmbedding.toOpenPartialHomeomorph_source _ _) h1
  refine ⟨_, h2, fun s => ?_⟩
  simp only [Function.comp_apply, ι₁Hom, IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  exact ⟨γ₁ s, ⟨hsTorusLeafPt ζ (hsTorus_neg_exp_ne_zero ζ s), rfl, (hJ s).1, (hJ s).2⟩, rfl⟩

/-! ## 6. The completed surface -/

open PosposComplete PosposLink in
/-- **The dichotomy on the completed surface** (`λ ≠ 0`): on the compact completed surface of
`GX.PosposIso.pospos_complete_iso`, with `Φ` the HS-isomorphism from the surgered surface onto the
complement of `{x̄, ȳ}`, some closed causal curve meets `Φ (D′)` iff `λ ≥ −tanh(ζ/4)`. -/
theorem completed_ccc_meets_iff {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl0 : l ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link xPt) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))) (hL : IsCircle L)
      (D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU),
      CompactSpace (D.Space hζ hsTorusX_baseU) ∧
      IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
      (D.completed hζ hsTorusX_baseU).sing =
        {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
      ∃ Φ : OpenPartialHomeomorph (Sp hζ l) (D.Space hζ hsTorusX_baseU),
        Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
        (Surf hζ l).IsIso (D.completed hζ hsTorusX_baseU) Φ ∧
        ((∃ γ : ℝ → D.Space hζ hsTorusX_baseU,
            (D.completed hζ hsTorusX_baseU).IsClosedCausalCurve γ ∧ ∃ s, γ s ∈ Φ '' region hζ l) ↔
          -Real.tanh (ζ / 4) ≤ l) := by
  obtain ⟨L, tL, cs, hcs, hL, -, -, -, -, -, -, -, -, -, -, D, hcpt, hsurf, hsing, Φ, hsrc, htgt,
    hiso, -, -⟩ := PosposIso.pospos_complete_iso hζ hl0
  refine ⟨L, tL, cs, hcs, hL, D, hcpt, hsurf, hsing, Φ, hsrc, htgt, hiso, ⟨?_, ?_⟩⟩
  · rintro ⟨γ, hγ, s, hs⟩
    by_contra h
    exact ccc_avoids_image hζ (not_le.1 h) _ Φ hsrc (by rw [htgt, hsing]) hiso γ hγ s hs
  · intro hl
    obtain ⟨γ, hγ, s, hs⟩ := (ccc_meets_region_iff hζ l).2 hl
    exact ⟨Φ ∘ γ, isClosedCausalCurve_comp_of_isIso hiso hsrc hγ, s, γ s, hs, rfl⟩

/-! ## 7. Instances -/

/-- **The hypotheses of `GX.PosposLeaf.exists_ccc_of_returnFixed` are met** (`ζ = 1`,
`u₀ = baseU`, `P = parab 1`): a photon `v ≠ u₀` with `B₁⁻¹ P v = v` and `P v` off the exit arc,
from the fixed point of `R 1 1 (−1)` outside `E` (`GX.Pospos.posposThreshold_survival_instance`). -/
theorem returnFixed_one_instance :
    ∃ v : HS.piece 2 .bdPlus, v ≠ baseU ∧
      (HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 1 • v = v ∧
      ((PosposGlue.parab 1 • v : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU := by
  obtain ⟨w, hw, hfix, -⟩ := Pospos.posposThreshold_survival_instance.1
  have hfix' := returnLabel_fixed 1 1 hfix
  exact ⟨_, ne_baseU_of_fixed one_pos 1 hfix', hfix',
    (mem_exitArc_baseU_iff' 1 _).not.2 (exit_of_fixed 1 1 hfix hw)⟩

/-- **Two closed causal curves at `ζ = 1`, `λ = 1`** (`−tanh(1/4) < 1`): the hypothesis of
`exists_two_ccc_cutLeaf` is met, so two CCCs start at two distinct points of the cut leaf. -/
theorem two_ccc_one_instance :
    ∃ γ₁ γ₂ : ℝ → Sp one_pos 1, (Surf one_pos 1).IsClosedCausalCurve γ₁ ∧
      (Surf one_pos 1).IsClosedCausalCurve γ₂ ∧ γ₁ 0 ≠ γ₂ 0 ∧
      γ₁ 0 ∈ region one_pos 1 ∧ γ₂ 0 ∈ region one_pos 1 := by
  have h : -Real.tanh (1 / 4) < (1 : ℝ) := by
    have := Pospos.tanh_quarter_pos (ζ := 1) one_pos
    linarith
  obtain ⟨-, -, -, -, -, -, -, γ₁, γ₂, h₁, h₂, -, -, hne, hr₁, hr₂⟩ := exists_two_ccc_cutLeaf one_pos h
  exact ⟨γ₁, γ₂, h₁, h₂, hne, hr₁, hr₂⟩

/-- **Instance** `ζ = 1`, `λ = 1` (`R 1 1 (−1)`, `GX.Pospos.posposThreshold_survival_instance`'s
first conjunct): a photon `v ≠ u₀` with `B₁⁻¹ P₁ v = v`, a CCC through `ℓpt v ∈ D′`; and the
dichotomy evaluated: at `λ = −1` no CCC meets `D′`, at `λ = 1` one does. -/
theorem survival_one_instance :
    (∃ v : HS.piece 2 .bdPlus, ∃ hv : v ≠ baseU,
      (HS.boost (1 : Fin 2) 1)⁻¹ • PosposGlue.parab 1 • v = v ∧
      ∃ γ : ℝ → Sp one_pos 1, (Surf one_pos 1).IsClosedCausalCurve γ ∧
        γ 0 = i₂ one_pos 1 (ℓV one_pos hsTorusX_baseU (parab_smul_baseU 1) v hv) ∧
        γ 0 ∈ region one_pos 1) ∧
    (¬ ∃ γ : ℝ → Sp one_pos (-1), (Surf one_pos (-1)).IsClosedCausalCurve γ ∧
        ∃ s, γ s ∈ region one_pos (-1)) ∧
    (∃ γ : ℝ → Sp one_pos 1, (Surf one_pos 1).IsClosedCausalCurve γ ∧
        ∃ s, γ s ∈ region one_pos 1) := by
  obtain ⟨w, hw, hfix, -⟩ := Pospos.posposThreshold_survival_instance.1
  obtain ⟨hv, hfix', γ, hγ, h0⟩ := exists_ccc_of_fixed one_pos 1 hw hfix
  have hr : γ 0 ∈ region one_pos 1 := by rw [h0]; exact Or.inl ⟨_, rfl⟩
  refine ⟨⟨_, hv, hfix', γ, hγ, h0, hr⟩, fun h => ?_, ⟨γ, hγ, 0, hr⟩⟩
  have h1 := (ccc_meets_region_iff one_pos (-1)).1 h
  have h2 := Pospos.tanh_quarter_one_lt_one
  linarith

end PosposSurvival

end GX
