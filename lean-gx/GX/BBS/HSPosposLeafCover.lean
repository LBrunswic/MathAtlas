import GX.BBS.HSPosposLeafEnds

/-!
# The pospos surgery: every leaf of the surgered de Sitter region meets the cut leaf

Research target `T-bbs-pospos-leaf-cover` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N61 § 5), a step towards « every leaf » in the sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2169–2171), read on DEC-296's surgered surface
(`GX.PosposCausal.Surf hζ λ`, `u₀ = baseU = [1 : 0]`, `P = PosposGlue.parab λ`), for **every**
`ζ > 0` and **every** `λ`. **No label is marked**: this file only says that each point of the region
is joined to the cut leaf along the future `1`-leaf relation; the ends of the leaves are not here,
and which sign of `λ` is the printed « negative way » (l.2169) is not decided. 0 `sorry`, standard
axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic
> element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
> foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
> Sitter region, which is therefore causal. (l.2169–2171)

## Main declarations

Namespace `GX.PosposLeafCover`. `B = B_ζ = HS.boost 1 ζ`, `F₀ = F u₀`, `ℓpt v = ι₂ (ℓV v)`
is the point of the cut leaf with `ι₋₁ = v`, `bdPt t` the photon of angle `2πt`,
`bdPt t₀ = u₀`, `bdPt t₂ = B u₀` with `t₀, t₂` in the window `]−1/4, 1/4[`.

* **The two cases by lifted angles** (any `u₀` over `X > 0`, any `P` fixing it), for the point `p` of
  the band with moving label `bdPt t`, `t₀ < t < t₂`, and fixed label `bdPt β`:
  `rel_from_cutLeaf`: if `t < β < t₀ + 1`, then `ℓpt (P⁻¹ (bdPt β)) →⁺ p`;
  `rel_to_cutLeaf`: if `t₂ < β < t + 1`, then `p →⁺ ℓpt (B⁻¹ (bdPt β))`.
  Since `t₂ < t₀ + 1`, the two cover `t < β < t + 1`, and both apply for `t₂ < β < t₀ + 1`.
  Arcs: `leaf_to_band_lt` (from `ℓpt v` into `V₊` and through the twist, the twisted label kept below
  any prescribed `c` of the window with `t₀ < c < β`), `GX.PosposLeafEnds.rel_band_leaf` (in the band), `band_to_leaf_of_lt`
  (from the band into `V₋` and on to the cut leaf, for `t₂ < β`).
* **The two cases by labels**, for `σ ∈ dS²` over the band with `X > 0` and `b = ι₋₁ σ`:
  `band_from_cutLeaf`: `ℓpt (P⁻¹ b) →⁺ ι₁ (π σ)` when `b` is off the exit arc, or on it with
  `F σ < F b`; `band_to_cutLeaf`: `ι₁ (π σ) →⁺ ℓpt (B⁻¹ b)` when `b` is off the exit arc, or on it
  with `F b < F σ`. `F b = F σ` does not occur when `X b > 0` (`F_label_ne`). `band_cover`: one of
  the two relations always holds, with these labels.
* **The region for any `u₀`, `P`**: `dsBand` (the image of the strip `V` and of the band of
  `dS² ∩ {X > 0}`), equal to `GX.PosposCausal.region hζ λ` at `baseU`, `parab λ`
  (`region_eq_dsBand`); `dsBand_cases`: each of its points is some `ℓpt v`, `v ≠ u₀`, or the class of a
  point of `dS² ∩ {X > 0}` over the band.
* **The cover** `leaf_cover` (any `u₀`, `P`, on `dsBand`) and `region_leaf_cover` (on
  `region hζ λ`, every `ζ > 0`, every `λ`): each point `p` has a `v ≠ u₀` with `ℓpt v →⁺ p` or
  `p →⁺ ℓpt v`.
* **Instances** (`ζ = 1`, `λ = −1`), two points of `region` with the moving label `B_{1/2} u₀`
  (`F = 1`): `cover_one_instance_from`, fixed label `B_{3/4} u₀`, on the exit arc,
  `ℓpt (P_{−1}⁻¹ B_{3/4} u₀) →⁺ p`; `cover_one_instance_to`, fixed label `[0 : 1]`, off the exit arc,
  `p →⁺ ℓpt (B₁⁻¹ [0 : 1])` (this point meets the hypothesis of the first case too).

## Hypothesis checklist

| roadmap (T-bbs-pospos-leaf-cover) / N61 § 5 | here |
|---|---|
| every `ζ > 0`, every `λ`, every `p ∈ region hζ λ`: some `v ≠ baseU` with `ℓpt v →⁺ p` or `p →⁺ ℓpt v` | ✓ `region_leaf_cover`, no hypothesis on `λ` |
| first for any `u₀` over `X > 0` and any `P` fixing it | ✓ `leaf_cover`, on `dsBand` (`region` is defined at `baseU` only; `region_eq_dsBand`) |
| case `β ≤ t₂`: from the cut leaf, at `v = P⁻¹ (bdPt β)` | ✓ `rel_from_cutLeaf`, ⚠ weakened hypothesis: `β < t₀ + 1` (`β ≤ t₂` implies it) |
| « `leaf_to_band` with its bound `min ζ (angF β − F₀)` replaced by `min ζ (angF t − F₀)` » | ✓ `leaf_to_band_lt` (at `c = t`) |
| case `t₂ < β`: to the cut leaf, at `v = B⁻¹ (bdPt β)`, « with `β − 1 < t` in place of the exit hypothesis » | ✓ `rel_to_cutLeaf`; the arc is `band_to_leaf_of_lt`, where `t₂ < β` and `β − 1 < tb` replace it (`β − 1 < t ≤ tb`) |
| on the cut leaf, `p = ℓpt v` by `eq_pairPt`, `cutLeaf_rel_refl` | ✓ `dsBand_cases`, `leaf_cover` |
| instances `ζ = 1`, `λ = −1`, moving label `B_{1/2} u₀`, fixed labels `B_{3/4} u₀` and `[0 : 1]` | ✓ `cover_one_instance_from`, `cover_one_instance_to` |
| do not decide the sign of l.2169 | ✓ not decided |

## SCOPE (disclosed)

* **(a) Readings.** As `GX.BBS.HSPosposLeafEnds` SCOPE (a): the leaves of `𝓕₂` are the future
  `1`-isotropic leaves, and « the future leaf from `x` reaches `y` » is `IsoFutLeafRel 1 x y`. « The
  leaf through `p` meets the cut leaf » is that relation between `p` and some `ℓpt v`, in one of the
  two orders; which one is given by the labels (`band_from_cutLeaf`, `band_to_cutLeaf`). That each of
  the two relations fails when its hypothesis does is not stated.
* **(b) Not here.** The ends of the leaves (`GX.PosposLeafEnds.leafEnds_future`,
  `GX.PosposLeafPast.leafEnds_past`) and their assembly with this file (T-bbs-pospos-leaf-every); the
  other de Sitter region; the doubly surgered surface; « the two boundary components » (l.2170–2171)
  as circles.
* **(c) Not decided.** Which sign of `λ` is the printed « negative way » (l.2169).
* **(d) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`intermediate_value_Ioo`, `StrictMonoOn.lt_iff_lt`; builds on the strict `GX.BBS.HSPosposLeafEnds`
(and through it `GX.BBS.HSPosposLeafReturn`, `GX.BBS.HSPosposGlue`, `GX.BBS.HSPosposCausal`,
`GX.BBS.HSLabelPair`); the region is split by `dsBand_cases`, not by the block's
`GX.PosposRegions.region_eq`; the proofs of `leaf_to_band_lt` and
`band_to_leaf_of_lt` are those of `GX.PosposLeafEnds.leaf_to_band` and
`GX.PosposLeafPast.band_to_leaf` with other bounds; lean-causal's `Causal.Gluing` only through them
(DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

namespace PosposLeafCover

open PosposGlue PosposLeaf PosposCausal PosposSurvival PosposLeafEnds

variable {ζ : ℝ} {u₀ : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2}

/-! ## 1. The two arcs -/

/-- **From the cut leaf into the band, below a prescribed label**: `GX.PosposLeafEnds.leaf_to_band`
with the twisted label `ta` kept below any `c` of the window with `t₀ < c < β` (`bdPt t₀ = u₀`,
`P v = bdPt β`), for `β < t₀ + 1`; `β` need not lie in the window. -/
theorem leaf_to_band_lt (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {v : HS.piece 2 .bdPlus} (hv : v ≠ u₀) {t₀ c β : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀)
    (hcw : c ∈ Win) (h0c : t₀ < c) (hcβ : c < β) (hβ1 : β < t₀ + 1) (hβv : P • v = bdPt β) :
    ∃ ta ∈ Win, t₀ < ta ∧ ta < c ∧
      ∃ (hβa : ta ∈ Ioo (β - 1) β)
        (h : InBand ζ u₀ (pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) : HS 2)),
        (surgered hζ hu₀ hP).IsoFutLeafRel 1
          (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv))
          (bandMap hζ hu₀ hP (bandPt h)) := by
  set F₀ := hsTorusF (u₀ : HS 2) with hF₀def
  have hF₀ : angF t₀ = F₀ := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hmono := strictMonoOn_angF
  have hcF : F₀ < angF c := by rw [← hF₀]; exact hmono ht₀ hcw h0c
  obtain ⟨α, hα, hαv⟩ := exists_bdPt_eq (a := t₀) (w := v) (by rw [ht₀u]; exact hv)
  set ζ' := min ζ (angF c - F₀) with hζ'def
  have hζ' : 0 < ζ' := lt_min hζ (by linarith)
  obtain ⟨δ, hδ, hside⟩ := side hζ hu₀ hP
  obtain ⟨δ', hδ', hside'⟩ := side hζ' hu₀ hP
  set tm := min α c with htmdef
  have htm : t₀ < tm := lt_min hα.1 h0c
  have htmw : tm ∈ Win := ⟨by linarith [ht₀.1], lt_of_le_of_lt (min_le_right _ _) hcw.2⟩
  have hsubW : ∀ {a b : ℝ}, a ∈ Win → b ∈ Win → Icc a b ⊆ Win := fun ha hb x hx =>
    ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
  set m := min (min δ δ') (min ζ (angF tm - F₀)) with hmdef
  have hm : 0 < m := lt_min (lt_min hδ hδ') (lt_min hζ (by have := hmono ht₀ htmw htm; linarith))
  have hm1 : m ≤ δ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hm1' : m ≤ δ' := le_trans (min_le_left _ _) (min_le_right _ _)
  have hm2 : m ≤ ζ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hm3 : m ≤ angF tm - F₀ := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨t₁, ht₁, ht₁F⟩ := intermediate_value_Ioo htm.le (continuousOn_angF.mono (hsubW ht₀ htmw))
    (show F₀ + m / 2 ∈ Ioo (angF t₀) (angF tm) from ⟨by linarith, by linarith⟩)
  have ht₁w : t₁ ∈ Win := hsubW ht₀ htmw ⟨ht₁.1.le, ht₁.2.le⟩
  have ht₁α : t₁ < α := lt_of_lt_of_le ht₁.2 (min_le_left _ _)
  have hα0 : t₀ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2], hα.1⟩
  have hα1 : t₁ ∈ Ioo (α - 1) α := ⟨by linarith [hα.2, ht₁.1], ht₁α⟩
  have hVP : ∀ (t : ℝ) (h : t ∈ Ioo (α - 1) α), t₀ < t → t ≤ t₁ →
      (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ∈ VPlus ζ u₀ P ∧
        hsTorusF (P • (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2)) < F₀ + ζ' := by
    intro t h h0 h1
    have htw : t ∈ Win := hsubW ht₀ ht₁w ⟨h0.le, h1⟩
    obtain ⟨hX, hF⟩ := window_pairPt htw _ (bdPt_ne_of_mem h)
    have hd := (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h)).2
    have hlo : F₀ < hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) := by
      rw [hF, ← hF₀]; exact hmono ht₀ htw h0
    have hhi : hsTorusF (pairPt (bdPt t) (bdPt α) (bdPt_ne_of_mem h) : HS 2) ≤ F₀ + m / 2 := by
      rw [hF, ← ht₁F]; exact hmono.monotoneOn htw ht₁w h1
    obtain ⟨r1, r2, r3⟩ := hside _ hd hX hlo (by linarith)
    obtain ⟨-, -, r3'⟩ := hside' _ hd hX hlo (by linarith)
    exact ⟨⟨⟨hd, hX, hlo, by linarith⟩, ⟨(HS.smul_mem_piece_iff P).2 hd, r1, r2, r3⟩⟩, r3'⟩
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
    · exact Or.inr (hVP t htm' h ht.2).1
  have A1 := isoFutLeafRel_ι₂ hζ hu₀ hP (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0)).2 hs₁0 hV1
  set σ₁ := pairPt (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1) with hσ₁def
  have hσ₁P : (σ₁ : HS 2) ∈ VPlus ζ u₀ P := (hVP t₁ hα1 ht₁.1 le_rfl).1
  have hσ₁ζ' : hsTorusF (P • (σ₁ : HS 2)) < F₀ + ζ' := (hVP t₁ hα1 ht₁.1 le_rfl).2
  have hPσ₁ := smul_pairPt P (bdPt t₁) (bdPt α) (bdPt_ne_of_mem hα1)
  have hX1 : 0 < hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
    have e : hsTorusX ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) =
        hsTorusX ((P • bdPt t₁ : HS.piece 2 .bdPlus) : HS 2) := by
      rw [hPσ₁, hsTorusX_pairPt]
    rw [← e]; exact hσ₁P.2.2.1
  obtain ⟨ta, htaw, htau⟩ := PosposLeaf.exists_window hX1
  have hne1 : P • bdPt t₁ ≠ P • bdPt α := fun e => bdPt_ne_of_mem hα1 (smul_left_cancel P e)
  have hFa : hsTorusF (pairPt (P • bdPt t₁) (P • bdPt α) hne1 : HS 2) = angF ta := by
    have hne2 : bdPt ta ≠ P • bdPt α := by rw [htau]; exact hne1
    have := (window_pairPt htaw (P • bdPt α) hne2).2
    rwa [pairPt_congr hne2 htau (rfl : P • bdPt α = P • bdPt α)] at this
  have hFa1 : F₀ < angF ta ∧ angF ta < F₀ + ζ ∧ angF ta < F₀ + ζ' := by
    have h2 : F₀ < hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) ∧
        hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) < F₀ + ζ := hσ₁P.2.2.2
    have h3 : hsTorusF ((P • σ₁ : HS.piece 2 .deSitter) : HS 2) < F₀ + ζ' := hσ₁ζ'
    rw [hPσ₁, hFa] at h2 h3
    exact ⟨h2.1, h2.2, h3⟩
  have htac : ta < c := (hmono.lt_iff_lt htaw hcw).1 (by
    have : ζ' ≤ angF c - F₀ := min_le_right _ _
    linarith [hFa1.2.2])
  have hta0 : t₀ < ta := (hmono.lt_iff_lt ht₀ htaw).1 (by rw [hF₀]; exact hFa1.1)
  have hβa : ta ∈ Ioo (β - 1) β := ⟨by linarith, by linarith⟩
  set τa := pairPt (bdPt ta) (bdPt β) (bdPt_ne_of_mem hβa) with hτadef
  have hPσ₁τ : P • σ₁ = τa := by
    rw [hPσ₁]
    exact pairPt_congr _ htau.symm (by rw [hαv, hβv])
  have hτaB : InBand ζ u₀ (τa : HS 2) := by
    obtain ⟨hX, hF⟩ := window_pairPt htaw _ (bdPt_ne_of_mem hβa)
    refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hX.ne', ?_, ?_⟩ <;> rw [hF]
    · exact hFa1.1
    · linarith [hFa1.2.1]
  refine ⟨ta, htaw, hta0, htac, hβa, hτaB, ?_⟩
  have E2 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
      ⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ = bandMap hζ hu₀ hP (bandPt hτaB) := by
    have e1 : (⟨isoCurve 1 (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2) s₁,
        hV1 s₁ ⟨hs₁0, le_rfl⟩⟩ : V hζ hu₀ hP) = j₂ hζ hu₀ hP ⟨σ₁, Or.inr hσ₁P⟩ := Subtype.ext hs₁
    rw [e1, ι₂_eq_ι₁_of_VPlus hζ hu₀ hP hσ₁P]
    refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
    refine congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext ?_)
    show P • (σ₁ : HS 2) = (τa : HS 2)
    exact congrArg Subtype.val hPσ₁τ
  have E0 : Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv) =
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        ⟨(pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2),
          by simpa [isoCurve_zero] using hV1 0 ⟨le_rfl, hs₁0⟩⟩ :=
    congrArg (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext
      (show (pairPt u₀ v hv.symm : HS 2) = (pairPt (bdPt t₀) (bdPt α) (bdPt_ne_of_mem hα0) : HS 2)
        from congrArg Subtype.val (pairPt_congr _ ht₀u.symm hαv.symm)))
  rw [E0]
  rw [E2] at A1
  exact A1

/-- **From the band to the cut leaf**: on the leaf over `bdPt β` with `B_ζ⁻¹ (bdPt β) = w ≠ u₀` and
`t₂ < β` (`bdPt t₂ = B_ζ u₀`), the point with moving label `bdPt tb`,
`F₀ + ζ < angF tb < F₀ + 2ζ`, `β − 1 < tb`, precedes `ℓpt w`. As `GX.PosposLeafPast.band_to_leaf`,
with `t₂ < β` in place of `β − 1` in the window. -/
theorem band_to_leaf_of_lt (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {w : HS.piece 2 .bdPlus} (hw : w ≠ u₀) {t₂ β tb : ℝ}
    (ht₂ : t₂ ∈ Win) (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) (h2β : t₂ < β)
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
  have hF₂ : angF t₂ = F₀ + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hu₀).2]
  have hwβ : w = B⁻¹ • bdPt β := by rw [← hβ, inv_smul_smul]
  -- `w = bdPt γ`, `γ ∈ ]t₀, t₀ + 1[`
  obtain ⟨γ, hγ, hγu⟩ := exists_bdPt_eq (a := t₀) (w := w) (by rw [ht₀u]; exact hw)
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
  have hγc : tc ∈ Ioo (γ - 1) γ := by
    refine ⟨?_, by linarith [hγ.1]⟩
    by_contra hle
    push Not at hle
    -- else `B w` lies over the window at some `s ∈ [tb, t₂[`, while `s = β` modulo `1`
    have hγw : γ - 1 ∈ Win := hsubW htcw ht₀ ⟨hle, by linarith [hγ.2]⟩
    have hwγ : w = bdPt (γ - 1) := by
      rw [← hγu]; exact bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
    obtain ⟨hX, hF⟩ := window_bdPt hγw
    rw [← hwγ] at hX hF
    have hwc := bdPlus_mem_closedDS w
    have hXB : 0 < hsTorusX ((B • w : HS.piece 2 .bdPlus) : HS 2) := by
      rw [coe_smul_piece, hBdef]
      obtain ⟨c, hc, hcX⟩ := hsTorusX_boost ζ hwc
      rw [hcX]; exact mul_pos hc hX
    have hFB : hsTorusF ((B • w : HS.piece 2 .bdPlus) : HS 2) = angF (γ - 1) + 2 * ζ := by
      rw [coe_smul_piece, hBdef,
        hsTorusF_boost ζ ((mem_hsTorusOmega_iff_of_mem_closedDS hwc).2 hX.ne'), hF]
    obtain ⟨s, hsw, hsu⟩ := PosposLeaf.exists_window hXB
    have hFs : angF s = angF (γ - 1) + 2 * ζ := by rw [← hFB, ← hsu, (window_bdPt hsw).2]
    have h1 : tb ≤ s := (hmono.le_iff_le htbw hsw).1 (by
      have := hmono.monotoneOn htcw hγw hle
      rw [hFs]; linarith)
    have h2 : s < t₂ := (hmono.lt_iff_lt hsw ht₂).1 (by
      have := hmono hγw ht₀ (by linarith [hγ.2])
      rw [hFs, hF₂]; linarith)
    have := eq_of_bdPt_eq (hsu.trans hβ) (by linarith [hβb.1]) (by linarith)
    linarith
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

/-! ## 2. The two cases, by lifted angles -/

/-- The points of the leaf over `bdPt β` with moving label in the window between `t₀` and `t₂` are
over the band. -/
theorem inBand_pairPt {t₀ t₂ t : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀) (ht₂ : t₂ ∈ Win)
    (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) (h0 : t₀ < t) (h2 : t < t₂)
    (v : HS.piece 2 .bdPlus) (h : bdPt t ≠ v) :
    InBand ζ u₀ (pairPt (bdPt t) v h : HS 2) := by
  have hu₀ : 0 < hsTorusX (u₀ : HS 2) := by rw [← ht₀u]; exact (window_bdPt ht₀).1
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hu₀).2]
  have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
  obtain ⟨hX, hF⟩ := window_pairPt htw v h
  refine ⟨(mem_hsTorusOmega_iff_of_mem_closedDS
    (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hX.ne', ?_, ?_⟩ <;> rw [hF]
  · rw [← hF₀]; exact strictMonoOn_angF ht₀ htw h0
  · rw [← hF₂]; exact strictMonoOn_angF htw ht₂ h2

/-- **From the cut leaf** (`t₀ < t < t₂`, `t < β < t₀ + 1`; the case `β ≤ t₂` of N61 § 5 is
included): the future `1`-leaf from `ℓpt (P⁻¹ (bdPt β))` reaches the point of the band with labels
`bdPt t`, `bdPt β`. -/
theorem rel_from_cutLeaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {t₀ t₂ t β : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀) (ht₂ : t₂ ∈ Win)
    (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) (h0 : t₀ < t) (h2 : t < t₂) (htβ : t < β)
    (hβ : β < t₀ + 1) (hne : bdPt t ≠ bdPt β)
    (h : InBand ζ u₀ (pairPt (bdPt t) (bdPt β) hne : HS 2)) :
    ∃ hv : P⁻¹ • bdPt β ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP (P⁻¹ • bdPt β) hv))
      (bandMap hζ hu₀ hP (bandPt h)) := by
  have hv : P⁻¹ • bdPt β ≠ u₀ := by
    intro e
    have e1 : bdPt β = u₀ := by
      rw [← smul_inv_smul P (bdPt β), e]; exact Subtype.ext hP
    have := eq_of_bdPt_eq (e1.trans ht₀u.symm) (by linarith) hβ
    linarith
  refine ⟨hv, ?_⟩
  have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
  obtain ⟨ta, htaw, hta0, htat, hβa, ha, hrel⟩ :=
    leaf_to_band_lt hζ hu₀ hP hv ht₀ ht₀u htw h0 htβ hβ (smul_inv_smul P (bdPt β))
  exact SingularHSStructure.isoFutLeafRel_trans hrel
    (rel_band_leaf hζ hu₀ hP hβa ⟨by linarith, htβ⟩ htat.le
      (fun t' ht' _ => inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [ht'.1]) (by linarith [ht'.2])
        _ _) ha h)

/-- **To the cut leaf** (`t₀ < t < t₂ < β < t + 1`): the future `1`-leaf from the point of the band
with labels `bdPt t`, `bdPt β` reaches `ℓpt (B_ζ⁻¹ (bdPt β))`. -/
theorem rel_to_cutLeaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {t₀ t₂ t β : ℝ} (ht₀ : t₀ ∈ Win) (ht₀u : bdPt t₀ = u₀) (ht₂ : t₂ ∈ Win)
    (ht₂u : bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀) (h0 : t₀ < t) (h2 : t < t₂) (h2β : t₂ < β)
    (hβ : β < t + 1) (hne : bdPt t ≠ bdPt β)
    (h : InBand ζ u₀ (pairPt (bdPt t) (bdPt β) hne : HS 2)) :
    ∃ hv : (HS.boost (1 : Fin 2) ζ)⁻¹ • bdPt β ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (bandMap hζ hu₀ hP (bandPt h))
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)
        (ℓV hζ hu₀ hP ((HS.boost (1 : Fin 2) ζ)⁻¹ • bdPt β) hv)) := by
  have hv : (HS.boost (1 : Fin 2) ζ)⁻¹ • bdPt β ≠ u₀ := by
    intro e
    have e1 : bdPt β = bdPt t₂ := by rw [ht₂u, ← e, smul_inv_smul]
    have := eq_of_bdPt_eq e1 (by linarith) (by linarith)
    linarith
  refine ⟨hv, ?_⟩
  have hmono := strictMonoOn_angF
  have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by
    rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hu₀).2]
  have ht2F := hmono htw ht₂ h2
  -- a label `tb ∈ ]t, t₂[` with `F₀ + ζ < angF tb`
  set y := max (angF t) (hsTorusF (u₀ : HS 2) + ζ) with hy
  have hy1 : angF t ≤ y := le_max_left _ _
  have hy2 : hsTorusF (u₀ : HS 2) + ζ ≤ y := le_max_right _ _
  have hy3 : y < angF t₂ := max_lt ht2F (by linarith)
  obtain ⟨tb, htb, htbF⟩ := intermediate_value_Ioo h2.le
    (continuousOn_angF.mono fun x hx => ⟨by linarith [htw.1, hx.1], by linarith [ht₂.2, hx.2]⟩)
    (show (y + angF t₂) / 2 ∈ Ioo (angF t) (angF t₂) from ⟨by linarith, by linarith⟩)
  have htbw : tb ∈ Win := ⟨by linarith [htw.1, htb.1], by linarith [ht₂.2, htb.2]⟩
  have hβb : tb ∈ Ioo (β - 1) β := ⟨by linarith [htb.1], by linarith [htb.2]⟩
  have hb : InBand ζ u₀ (pairPt (bdPt tb) (bdPt β) (bdPt_ne_of_mem hβb) : HS 2) :=
    inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [htb.1]) htb.2 _ _
  exact SingularHSStructure.isoFutLeafRel_trans
    (rel_band_leaf hζ hu₀ hP ⟨by linarith, by linarith⟩ hβb htb.1.le
      (fun t' ht' _ => inBand_pairPt ht₀ ht₀u ht₂ ht₂u (by linarith [ht'.1])
        (by linarith [ht'.2, htb.2]) _ _) h hb)
    (band_to_leaf_of_lt hζ hu₀ hP hv ht₂ ht₂u h2β (smul_inv_smul _ _) htbw hβb
      (by linarith) (by linarith) hb)

/-! ## 3. The points of the band, by their labels -/

/-- The lifted angles of a point `σ ∈ dS²` over the band with `X > 0`: `t₀ < t < t₂` in the window,
`t < β < t + 1`, `σ = pairPt (bdPt t) (bdPt β)`. -/
theorem exists_angles (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {σ : HS.piece 2 .deSitter}
    (hX : 0 < hsTorusX (σ : HS 2)) (h : InBand ζ u₀ (σ : HS 2)) :
    ∃ t₀ ∈ Win, ∃ t₂ ∈ Win, ∃ t β : ℝ, bdPt t₀ = u₀ ∧ bdPt t₂ = HS.boost (1 : Fin 2) ζ • u₀ ∧
      t₀ < t ∧ t < t₂ ∧ t < β ∧ β < t + 1 ∧ dsLabel (-1) neg_one_sq σ = bdPt β ∧
      hsTorusF (σ : HS 2) = angF t ∧ ∃ hne : bdPt t ≠ bdPt β, σ = pairPt (bdPt t) (bdPt β) hne := by
  have hmono := strictMonoOn_angF
  obtain ⟨t₀, ht₀, ht₀u⟩ := PosposLeaf.exists_window hu₀
  have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
  obtain ⟨hX2, hF2⟩ := boost_smul_u₀ (ζ := ζ) hu₀
  obtain ⟨t₂, ht₂, ht₂u⟩ := PosposLeaf.exists_window hX2
  have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by rw [← (window_bdPt ht₂).2, ht₂u, hF2]
  have hne : dsLabel 1 (one_pow 2) σ ≠ dsLabel (-1) neg_one_sq σ := dsLabel_ne (one_pow 2) σ
  have hσ := eq_pairPt hne rfl rfl
  have hX' : 0 < hsTorusX ((dsLabel 1 (one_pow 2) σ : HS.piece 2 .bdPlus) : HS 2) := by
    rw [← hsTorusX_pairPt _ _ hne, ← hσ]; exact hX
  obtain ⟨t, htw, ht⟩ := PosposLeaf.exists_window hX'
  obtain ⟨β, hβ, hβu⟩ := exists_bdPt_eq (a := t) (w := dsLabel (-1) neg_one_sq σ)
    (by rw [ht]; exact hne.symm)
  have hne' : bdPt t ≠ bdPt β := by rw [ht, hβu]; exact hne
  have hσ' : σ = pairPt (bdPt t) (bdPt β) hne' := eq_pairPt hne' ht.symm hβu.symm
  have hF : hsTorusF (σ : HS 2) = angF t := by rw [hσ']; exact (window_pairPt htw _ hne').2
  refine ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, ?_, ?_, hβ.1, hβ.2, hβu.symm, hF, hne', hσ'⟩
  · exact (hmono.lt_iff_lt ht₀ htw).1 (by rw [hF₀, ← hF]; exact h.2.1)
  · exact (hmono.lt_iff_lt htw ht₂).1 (by rw [hF₂, ← hF]; exact h.2.2)

/-- **A point of the band comes from the cut leaf** when its fixed label `b = ι₋₁ σ` is off the exit
arc, or on it with `F σ < F b`: `ℓpt (P⁻¹ b) →⁺ ι₁ (π σ)`. -/
theorem band_from_cutLeaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS.piece 2 .deSitter} (hX : 0 < hsTorusX (σ : HS 2))
    (h : InBand ζ u₀ (σ : HS 2))
    (hb : ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀ →
      hsTorusF (σ : HS 2) < hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2)) :
    ∃ hv : P⁻¹ • dsLabel (-1) neg_one_sq σ ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hv))
      (bandMap hζ hu₀ hP (bandPt h)) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, h0, h2, htβ, hβt, hβu, hF, hne, hσ⟩ :=
    exists_angles hu₀ hX h
  have hβ : β < t₀ + 1 := by
    by_contra hle
    push Not at hle
    -- else `b = bdPt (β − 1)` with `t₀ ≤ β − 1 < t`, on the exit arc, below `σ`
    have hw : β - 1 ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
    have hbu : dsLabel (-1) neg_one_sq σ = bdPt (β - 1) := by
      rw [hβu]; exact bdPt_eq_bdPt_iff.2 ⟨1, by push_cast; ring⟩
    obtain ⟨hXb, hFb⟩ := window_bdPt hw
    have hmono := strictMonoOn_angF
    have hF₀ : angF t₀ = hsTorusF (u₀ : HS 2) := by rw [← (window_bdPt ht₀).2, ht₀u]
    have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
    have hlt : angF (β - 1) < angF t := hmono hw htw (by linarith)
    have hge : angF t₀ ≤ angF (β - 1) := hmono.monotoneOn ht₀ hw (by linarith)
    have := h.2.2
    rw [hF] at this
    rw [hbu] at hb
    have := hb ⟨bdPlus_mem_closedDS _, hXb, by rw [hFb, ← hF₀]; exact hge,
      by rw [hFb]; linarith⟩
    rw [hF, hFb] at this
    linarith
  subst hσ
  rw [dsLabel_neg_pairPt]
  exact rel_from_cutLeaf hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u h0 h2 htβ hβ hne h

/-- **A point of the band goes to the cut leaf** when its fixed label `b = ι₋₁ σ` is off the exit
arc, or on it with `F b < F σ`: `ι₁ (π σ) →⁺ ℓpt (B_ζ⁻¹ b)`. -/
theorem band_to_cutLeaf (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
    (hP : P • (u₀ : HS 2) = u₀) {σ : HS.piece 2 .deSitter} (hX : 0 < hsTorusX (σ : HS 2))
    (h : InBand ζ u₀ (σ : HS 2))
    (hb : ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀ →
      hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) < hsTorusF (σ : HS 2)) :
    ∃ hv : (HS.boost (1 : Fin 2) ζ)⁻¹ • dsLabel (-1) neg_one_sq σ ≠ u₀,
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 (bandMap hζ hu₀ hP (bandPt h))
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hv)) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, h0, h2, htβ, hβt, hβu, hF, hne, hσ⟩ :=
    exists_angles hu₀ hX h
  have hβ : t₂ < β := by
    by_contra hle
    push Not at hle
    -- else `b = bdPt β` with `t < β ≤ t₂`, on the exit arc, above `σ`
    have hw : β ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
    obtain ⟨hXb, hFb⟩ := window_bdPt hw
    have hmono := strictMonoOn_angF
    have hF₂ : angF t₂ = hsTorusF (u₀ : HS 2) + 2 * ζ := by
      rw [← (window_bdPt ht₂).2, ht₂u, (boost_smul_u₀ (ζ := ζ) hu₀).2]
    have htw : t ∈ Win := ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩
    have hlt : angF t < angF β := hmono htw hw htβ
    have hge : angF β ≤ angF t₂ := hmono.monotoneOn hw ht₂ hle
    have := h.2.1
    rw [hF] at this
    rw [hβu] at hb
    have := hb ⟨bdPlus_mem_closedDS _, hXb, by rw [hFb]; linarith, by rw [hFb, ← hF₂]; exact hge⟩
    rw [hF, hFb] at this
    linarith
  subst hσ
  rw [dsLabel_neg_pairPt]
  exact rel_to_cutLeaf hζ hu₀ hP ht₀ ht₀u ht₂ ht₂u h0 h2 hβ hβt hne h

/-- For a point `σ` of the band with `X > 0` whose fixed label `b = ι₋₁ σ` has `X b > 0`,
`F b ≠ F σ`. -/
theorem F_label_ne (hu₀ : 0 < hsTorusX (u₀ : HS 2)) {σ : HS.piece 2 .deSitter}
    (hX : 0 < hsTorusX (σ : HS 2)) (h : InBand ζ u₀ (σ : HS 2))
    (hb : 0 < hsTorusX ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2)) :
    hsTorusF ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ≠ hsTorusF (σ : HS 2) := by
  obtain ⟨t₀, ht₀, t₂, ht₂, t, β, ht₀u, ht₂u, h0, h2, htβ, hβt, hβu, hF, hne, hσ⟩ :=
    exists_angles hu₀ hX h
  obtain ⟨s, hs, hsu⟩ := PosposLeaf.exists_window hb
  rw [← hsu, (window_bdPt hs).2, hF]
  intro e
  have := strictMonoOn_angF.injOn hs
    (show t ∈ Win from ⟨by linarith [ht₀.1], by linarith [ht₂.2]⟩) e
  exact hne (by rw [← hβu, ← hsu, this])

/-- **Every leaf through the band meets the cut leaf**: for `σ ∈ dS²` over the band with `X > 0` and
`b = ι₋₁ σ`, `ℓpt (P⁻¹ b) →⁺ ι₁ (π σ)` or `ι₁ (π σ) →⁺ ℓpt (B_ζ⁻¹ b)`. -/
theorem band_cover (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {σ : HS.piece 2 .deSitter} (hX : 0 < hsTorusX (σ : HS 2)) (h : InBand ζ u₀ (σ : HS 2)) :
    (∃ hv : P⁻¹ • dsLabel (-1) neg_one_sq σ ≠ u₀, (surgered hζ hu₀ hP).IsoFutLeafRel 1
      (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hv))
      (bandMap hζ hu₀ hP (bandPt h))) ∨
    ∃ hv : (HS.boost (1 : Fin 2) ζ)⁻¹ • dsLabel (-1) neg_one_sq σ ≠ u₀,
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 (bandMap hζ hu₀ hP (bandPt h))
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP _ hv)) := by
  by_cases hb : ((dsLabel (-1) neg_one_sq σ : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc ζ u₀
  · rcases (F_label_ne hu₀ hX h hb.2.1).lt_or_gt with hlt | hlt
    · exact Or.inr (band_to_cutLeaf hζ hu₀ hP hX h fun _ => hlt)
    · exact Or.inl (band_from_cutLeaf hζ hu₀ hP hX h fun _ => hlt)
  · exact Or.inl (band_from_cutLeaf hζ hu₀ hP hX h fun h' => absurd h' hb)

/-! ## 4. The surgered de Sitter region, for any `u₀` and `P` -/

/-- **The surgered de Sitter region for any `u₀` over `X > 0` and any `P` fixing it**: the image of
the strip `V` under `ι₂` and of the band of `dS² ∩ {X > 0}` under `ι₁ ∘ π`. At `u₀ = baseU`,
`P = parab λ` it is `GX.PosposCausal.region` (`region_eq_dsBand`). -/
def dsBand (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀) :
    Set (Space hζ hu₀ hP) :=
  range (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) ∪
    {p | ∃ σ ∈ HS.piece 2 .deSitter, 0 < hsTorusX σ ∧ ∃ h : InBand ζ u₀ σ,
      p = bandMap hζ hu₀ hP (bandPt h)}

theorem region_eq_dsBand (hζ : 0 < ζ) (l : ℝ) :
    region hζ l = dsBand hζ hsTorusX_baseU (parab_smul_baseU l) := by
  unfold region dsBand
  congr 1
  ext p
  constructor
  · rintro ⟨m, ⟨x, ⟨hxb, hxd, hxX⟩, hxm⟩, rfl⟩
    exact ⟨x.val, hxd, hxX, ⟨x.2, hxb.1, hxb.2⟩, congrArg _ (Subtype.ext hxm.symm)⟩
  · rintro ⟨σ, hd, hX, h, rfl⟩
    exact ⟨_, ⟨_, ⟨(bandPt h).2, hd, hX⟩, rfl⟩, rfl⟩

/-- A point of `V₋`, read in the surgered surface, is the class of its image by `B_ζ`, over the
band. -/
theorem ι₂_of_VMinus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {ρ : HS 2} (hρ : ρ ∈ VMinus ζ u₀) :
    ∃ h : InBand ζ u₀ (HS.boost (1 : Fin 2) ζ • ρ),
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨ρ, Or.inl (Or.inl hρ)⟩ =
        bandMap hζ hu₀ hP (bandPt h) := by
  obtain ⟨hd, hX, hF1, hF2⟩ := id hρ
  have hc := mem_closedDS_of_mem_deSitter hd
  have hΩ : ρ ∈ hsTorusOmega := strip_subset_omega _ _ hρ
  have hF := hsTorusF_boost ζ hΩ
  obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost ζ hc
  have h : InBand ζ u₀ (HS.boost (1 : Fin 2) ζ • ρ) :=
    ⟨(mem_hsTorusOmega_iff_of_mem_closedDS ((HS.smul_mem_closedDS_iff _).2 hc)).2
      (by rw [hcX]; positivity), by rw [hF]; linarith, by rw [hF]; linarith⟩
  refine ⟨h, ?_⟩
  have h' := Causal.Gluing.ι₁_j₁ (j₁ := j₁ hζ hu₀ (P := P)) (j₂ := j₂ hζ hu₀ hP)
    (⟨ρ, Or.inl hρ⟩ : W ζ u₀ P)
  refine Eq.trans h'.symm ?_
  refine congrArg (Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP)) (Subtype.ext ?_)
  rw [j₁_of_VMinus hζ hu₀ (w := ⟨ρ, Or.inl hρ⟩) hρ]
  have e : (bandPt h : HSTorus ζ) = (Multiplicative.ofAdd (1 : ℤ)) • HSTorus.mk ζ ρ hΩ := by
    apply HSTorus.ext
    rw [HSTorus.val_smul]
    show HS.boost (1 : Fin 2) ζ • ρ =
      HS.boost (1 : Fin 2) ((Multiplicative.ofAdd (1 : ℤ)).toAdd * ζ) • ρ
    rw [toAdd_ofAdd, Int.cast_one, one_mul]
  show _ = orbitMk (Multiplicative ℤ) (bandPt h : HSTorus ζ)
  rw [e, orbitMk_smul]

/-- A point of `V₊`, read in the surgered surface, is the class of its image by `P`, over the
band. -/
theorem ι₂_of_VPlus (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {ρ : HS 2} (hρ : ρ ∈ VPlus ζ u₀ P) :
    ∃ h : InBand ζ u₀ (P • ρ),
      Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨ρ, Or.inr hρ⟩ =
        bandMap hζ hu₀ hP (bandPt h) := by
  obtain ⟨hd, hX, hF1, hF2⟩ := hρ.2
  have h : InBand ζ u₀ (P • ρ) := ⟨strip_subset_omega _ _ hρ.2, hF1, by linarith⟩
  exact ⟨h, ι₂_eq_ι₁_of_VPlus hζ hu₀ hP hρ⟩

/-- **The region is the cut leaf and the band**: a point of `dsBand` is some `ℓpt v` or the class of
a point of `dS² ∩ {X > 0}` over the band. -/
theorem dsBand_cases (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {p : Space hζ hu₀ hP} (hp : p ∈ dsBand hζ hu₀ hP) :
    (∃ v, ∃ hv : v ≠ u₀, p = Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) ∨
    ∃ σ ∈ HS.piece 2 .deSitter, 0 < hsTorusX σ ∧ ∃ h : InBand ζ u₀ σ,
      p = bandMap hζ hu₀ hP (bandPt h) := by
  rcases hp with ⟨⟨ρ, (hρ | hρ) | hρ⟩, rfl⟩ | hp
  · obtain ⟨h, e⟩ := ι₂_of_VMinus hζ hu₀ hP hρ
    obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost ζ (mem_closedDS_of_mem_deSitter hρ.1)
    exact Or.inr ⟨_, (HS.smul_mem_piece_iff _).2 hρ.1,
      by rw [hcX]; exact mul_pos hc0 hρ.2.1, h, e⟩
  · obtain ⟨-, hd, hl⟩ := hρ
    have hne : u₀ ≠ dsLabel (-1) neg_one_sq ⟨ρ, hd⟩ := by
      have := dsLabel_ne (one_pow 2) ⟨ρ, hd⟩
      intro e
      exact this (hl.trans e)
    refine Or.inl ⟨_, hne.symm, congrArg _ (Subtype.ext ?_)⟩
    show ρ = (pairPt u₀ _ hne : HS 2)
    exact congrArg Subtype.val (eq_pairPt (σ := ⟨ρ, hd⟩) hne hl rfl)
  · obtain ⟨h, e⟩ := ι₂_of_VPlus hζ hu₀ hP hρ
    exact Or.inr ⟨_, hρ.2.1, hρ.2.2.1, h, e⟩
  · exact Or.inr hp

/-- **Every leaf of the surgered de Sitter region meets the cut leaf** (any `ζ > 0`, any `u₀` over
`X > 0`, any `P` fixing it): each point of the region is reached from, or reaches, a point `ℓpt v`
of the cut leaf along the future `1`-leaf relation. -/
theorem leaf_cover (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2)) (hP : P • (u₀ : HS 2) = u₀)
    {p : Space hζ hu₀ hP} (hp : p ∈ dsBand hζ hu₀ hP) :
    ∃ v, ∃ hv : v ≠ u₀,
      (surgered hζ hu₀ hP).IsoFutLeafRel 1
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) p ∨
      (surgered hζ hu₀ hP).IsoFutLeafRel 1 p
        (Causal.Gluing.ι₂ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) (ℓV hζ hu₀ hP v hv)) := by
  rcases dsBand_cases hζ hu₀ hP hp with ⟨v, hv, rfl⟩ | ⟨σ, hd, hX, h, rfl⟩
  · exact ⟨v, hv, Or.inl (cutLeaf_rel_refl hζ hu₀ hP hv)⟩
  · rcases band_cover hζ hu₀ hP (σ := ⟨σ, hd⟩) hX h with ⟨hv, hr⟩ | ⟨hv, hr⟩
    · exact ⟨_, hv, Or.inl hr⟩
    · exact ⟨_, hv, Or.inr hr⟩

/-- **Every leaf of the surgered de Sitter region of `Surf hζ λ` meets the cut leaf**, for every
`ζ > 0` and every `λ`. -/
theorem region_leaf_cover (hζ : 0 < ζ) (l : ℝ) {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ∃ v, ∃ hv : v ≠ baseU,
      (Surf hζ l).IsoFutLeafRel 1
        (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) p ∨
      (Surf hζ l).IsoFutLeafRel 1 p
        (i₂ hζ l (ℓV hζ hsTorusX_baseU (parab_smul_baseU l) v hv)) :=
  leaf_cover hζ hsTorusX_baseU (parab_smul_baseU l) (by rw [← region_eq_dsBand]; exact hp)

/-! ## 5. The instance `ζ = 1`, `λ = −1` -/

/-- `B_a u₀` for `u₀ = [1 : 0]`: `X > 0`, `F = 2a`. -/
theorem boost_baseU (a : ℝ) :
    0 < hsTorusX ((HS.boost (1 : Fin 2) a • baseU : HS.piece 2 .bdPlus) : HS 2) ∧
      hsTorusF ((HS.boost (1 : Fin 2) a • baseU : HS.piece 2 .bdPlus) : HS 2) = 2 * a := by
  have h := boost_smul_u₀ (ζ := a) hsTorusX_baseU
  rwa [hsTorusF_baseU, zero_add] at h

/-- The photon `[0 : 1]` (`X = −1`). -/
def vOpp : HS.piece 2 .bdPlus := rp1ToBdPlus (RP1.mk ⟨0, 1⟩)

theorem hsTorusX_vOpp : hsTorusX (vOpp : HS 2) = -1 := by
  have h0 : (⟨0, 1⟩ : ℂ) ≠ 0 := fun h => by have := congrArg Complex.im h; norm_num at this
  rw [vOpp, hsTorusX_rp1ToBdPlus, mk_re h0]; norm_num

/-- The common moving label `B_{1/2} u₀` of the two points of the instance (`F = 1`). -/
def mHalf : HS.piece 2 .bdPlus := HS.boost (1 : Fin 2) (1 / 2) • baseU

/-- The fixed label `B_{3/4} u₀` of the first point (`F = 3/2`). -/
def bNear : HS.piece 2 .bdPlus := HS.boost (1 : Fin 2) (3 / 4) • baseU

theorem mHalf_ne_bNear : mHalf ≠ bNear := fun h => by
  have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusF (w : HS 2)) h
  simp only [mHalf, bNear, (boost_baseU _).2] at this
  norm_num at this

theorem mHalf_ne_vOpp : mHalf ≠ vOpp := fun h => by
  have := (boost_baseU (1 / 2)).1
  rw [show HS.boost (1 : Fin 2) (1 / 2) • baseU = vOpp from h, hsTorusX_vOpp] at this
  norm_num at this

/-- The points with moving label `B_{1/2} u₀` have `X > 0`, `F = 1`: they are over the band at
`ζ = 1`. -/
theorem mHalf_pairPt (b : HS.piece 2 .bdPlus) (h : mHalf ≠ b) :
    0 < hsTorusX (pairPt mHalf b h : HS 2) ∧ hsTorusF (pairPt mHalf b h : HS 2) = 1 ∧
      InBand 1 baseU (pairPt mHalf b h : HS 2) := by
  obtain ⟨hX, hF⟩ := boost_baseU (1 / 2)
  obtain ⟨t, ht, htu⟩ := PosposLeaf.exists_window (w := mHalf) hX
  have hFt : angF t = 1 := by
    rw [← (window_bdPt ht).2, htu, mHalf, hF]; norm_num
  have hne : bdPt t ≠ b := by rw [htu]; exact h
  have hw := window_pairPt ht b hne
  rw [pairPt_congr hne htu rfl, hFt] at hw
  refine ⟨hw.1, hw.2, (mem_hsTorusOmega_iff_of_mem_closedDS
    (mem_closedDS_of_mem_deSitter (pairPt _ _ _).2)).2 hw.1.ne', ?_, ?_⟩ <;>
    rw [hw.2, hsTorusF_baseU] <;> norm_num

/-- **Instance of the first case** (`ζ = 1`, `λ = −1`): the point `p` of the region with moving label
`B_{1/2} u₀` and fixed label `B_{3/4} u₀`, which is on the exit arc, is reached from the cut leaf, at
`v = P_{−1}⁻¹ B_{3/4} u₀`. -/
theorem cover_one_instance_from :
    ((bNear : HS.piece 2 .bdPlus) : HS 2) ∈ exitArc 1 baseU ∧
    ∃ h : InBand 1 baseU (pairPt mHalf bNear mHalf_ne_bNear : HS 2),
      bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h) ∈ region one_pos (-1) ∧
      ∃ hv : (PosposGlue.parab (-1))⁻¹ • bNear ≠ baseU, (Surf one_pos (-1)).IsoFutLeafRel 1
        (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) _ hv))
        (bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h)) := by
  obtain ⟨hX, hF, h⟩ := mHalf_pairPt bNear mHalf_ne_bNear
  obtain ⟨hXb, hFb⟩ := boost_baseU (3 / 4)
  have key := band_from_cutLeaf one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hX h (fun _ => by
    rw [dsLabel_neg_pairPt, hF, bNear, hFb]; norm_num)
  rw [dsLabel_neg_pairPt] at key
  refine ⟨⟨bdPlus_mem_closedDS _, hXb, ?_, ?_⟩, h, ?_, key⟩
  · rw [bNear, hFb, hsTorusF_baseU]; norm_num
  · rw [bNear, hFb, hsTorusF_baseU]; norm_num
  · rw [region_eq_dsBand]
    exact Or.inr ⟨_, (pairPt _ _ _).2, hX, h, rfl⟩

/-- **Instance of the second case** (`ζ = 1`, `λ = −1`): the point `p` of the region with moving
label `B_{1/2} u₀` and fixed label `[0 : 1]`, which is off the exit arc, reaches the cut leaf, at
`v = B_1⁻¹ [0 : 1]`. (Its fixed label being off the exit arc, this point meets the hypothesis of the
first case too.) -/
theorem cover_one_instance_to :
    ((vOpp : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU ∧
    ∃ h : InBand 1 baseU (pairPt mHalf vOpp mHalf_ne_vOpp : HS 2),
      bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h) ∈ region one_pos (-1) ∧
      ∃ hv : (HS.boost (1 : Fin 2) 1)⁻¹ • vOpp ≠ baseU, (Surf one_pos (-1)).IsoFutLeafRel 1
        (bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h))
        (i₂ one_pos (-1) (ℓV one_pos hsTorusX_baseU (parab_smul_baseU (-1)) _ hv)) := by
  obtain ⟨hX, hF, h⟩ := mHalf_pairPt vOpp mHalf_ne_vOpp
  have hoff : ((vOpp : HS.piece 2 .bdPlus) : HS 2) ∉ exitArc 1 baseU := fun h' => by
    have := h'.2.1
    rw [hsTorusX_vOpp] at this
    norm_num at this
  have key := band_to_cutLeaf one_pos hsTorusX_baseU (parab_smul_baseU (-1)) hX h (fun h' => by
    rw [dsLabel_neg_pairPt] at h'; exact absurd h' hoff)
  rw [dsLabel_neg_pairPt] at key
  refine ⟨hoff, h, ?_, key⟩
  rw [region_eq_dsBand]
  exact Or.inr ⟨_, (pairPt _ _ _).2, hX, h, rfl⟩

end PosposLeafCover

end GX
