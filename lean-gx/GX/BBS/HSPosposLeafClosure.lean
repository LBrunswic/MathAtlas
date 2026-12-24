import GX.BBS.HSPosposSingleAssembly
import GX.BBS.HSPosposNormalisation
import GX.BBS.HSLeafEndsRegular

/-!
# The pospos surgery for `λ < −tanh(ζ/4)`: every leaf of `𝓕₂` in the surgered de Sitter region, with its two ends, is a closed arc from the past boundary circle to the future one

Research target `T-bbs-pospos-leaf-closure` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N63
§ 2), for one clause of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2172), on the
completed surface of `GX.PosposSingleAssembly.Single`. **No label is marked**: the remark makes other
claims, and which sign of `λ` is the printed « negative way » (l.2169) is not decided here.
0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently
> big parabolic element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation $\cF_{2}$
> in the new singular surface joins the two boundary components of the de Sitter region, which is therefore causal.
> (l.2169–2171)

## Main declarations (namespace `PosposLeafClosure`)

`Surf hζ λ` is the surgered surface **before completion**, `region hζ λ` its surgered de Sitter region,
`CSurf D hζ` the **completed** surface, `Φ : Surf → CSurf` the isomorphism onto the complement of the two
singular points `x̄ = D.xBar`, `ȳ = D.yBar`; `circS D hζ false`, `circS D hζ true` the past and the future
boundary circle of `Φ (region)`, which contain `x̄`, resp. `ȳ`. The leaf of `p` is `isoFolLeaf 1 p`.

* **`LeafClosure A B Φ Z p q₀ q₁`**, the conclusion for one leaf: `q₀ ∈ Z false`, `q₁ ∈ Z true`, `q₀ ≠ q₁`,
  none on the leaf; **in the completed surface** the closure of the image of the leaf is that image and
  `{q₀, q₁}` (`closure_eq`), and no other pair of points of the two circles has this property (`unique`);
  **in the surgered surface** the closure of the leaf adds `Φ⁻¹ {q₀, q₁}` (`closure_surgered`); from every
  point of the leaf the past half-leaf has a continuous parametrisation by `[0, ∞[`, going to the past, which
  converges to `q₀`, the future one, going to the future, to `q₁`, and to no other point (`pastEnd`, `futureEnd`, with
  `GX.LeafEndsRegular.PastEnd`, `FutureEnd`); `arc`: a homeomorphism from `[0, 1]` onto the closure,
  `0 ↦ q₀`, `1 ↦ q₁`, `]0, 1[` onto the leaf, increasing for the oriented leaf relation.
* **`leaf_closure`**: `LeafClosure` for every `p ∈ region hζ λ`, `λ < −tanh(ζ/4)`, for every `D` over a link
  at `x = −u₀` and every `Φ` with `Single D hζ λ Φ`; `q₀ = x̄` iff the leaf is exceptional in the past
  (`GX.PosposLeafEvery.PastExceptional`), and otherwise `q₀` is a regular photon of `∂ℍ²₋`; `q₁ = ȳ` iff it is
  exceptional in the future, and otherwise `q₁` is a regular photon of `∂ℍ²₊`. **`pospos_leaf_closure`**: such
  `D` and `Φ` exist, the same for all `p`. `ends_eq`: `q₀`, `q₁` are the photons of `ComesFrom`, `RunsTo`.
* **A leaf exceptional on both sides**: `exists_both_exceptional`, for every `ζ > 0`, at
  `λ = lamBoth ζ = −coth(ζ/2) < −tanh(ζ/4)`, the leaf through `ℓpt (B_ζ⁻¹ u₀)`, because
  `P_λ B_ζ⁻¹ u₀ = B_ζ u₀` (`parab_lamBoth`). `both_closure`: its closure adds exactly `x̄` and `ȳ`, and it is
  closed in the surgered surface.
* **At every `(u, P)`** `dsBand_leaf_closure`: `u` a photon with `X(u) > 0`, `P` a parabolic fixing it,
  `GX.PosposNormalisation.lam u P < −tanh(ζ/4)`: the same for every point of `dsBand hζ hu hP`, by the
  isomorphism `Θ` of `GX.PosposNormalisation.Theta_spec`.
* **Tools.** `exists_arc` (general topology): a set `L` with a continuous injective `ψ : L → ℝ`, two points
  of which lie on a compact connected subset of `L`, and whose image under `Φ` has limits `q₀`, `q₁` off
  `Φ(L)` as `ψ` decreases and increases, is an open arc whose image closes up to a curve on `[0, 1]`.
  `tail_of_ray`: one continuous increasing ray with limit outside decides the limit of the whole
  half-line. Here `ψ` is the time function of `GX.PosposCausal` (`leaf_order`). `LeafArc`: the closed arc
  as a map, and its consequences (closure, embedding, the two half-leaves).
* **Instances**: `leaf_closure_one_instance` (`ζ = 1`, `λ = −1`, on one completed surface: the leaf of
  `GX.PosposLeafEvery.leaf_every_one_instance` with its two ends named, one leaf with `q₁ = ȳ`, one with
  `q₀ = x̄`); `both_closure_one_instance` (`ζ = 1`, `λ = −coth(1/2)`); `dsBand_leaf_closure_instance`
  (`ζ = 1`, `u = B_{1/2} [1 : 0]`: the hypotheses at `(u, P)` are met).

## Hypothesis checklist

| roadmap (T-bbs-pospos-leaf-closure) / l.2169–2171 | here |
|---|---|
| `ζ > 0`, `λ < −tanh(ζ/4)`, every `p ∈ region hζ λ` | ✓ carried |
| `D` and `Φ` of `region_leaf_every_completed` | ✓ every `D` over a link at `x = −u₀` and every `Φ` with `Single D hζ λ Φ` (`leaf_closure`); they exist (`pospos_leaf_closure`) |
| `q₋ ∈ Φ '' regPiece .bdMinus ∪ {x̄}`, `q₊ ∈ Φ '' regPiece .bdPlus ∪ {ȳ}` | ✓ and which case holds, by the exceptional leaves; also on the circles `circS false`, `circS true` |
| the closure of the leaf is the leaf and `{q₋, q₊}` | ✓ `closure_eq`, in the completed surface; `closure_surgered`, before completion |
| `q₋`, `q₊` unique | ✓ `unique`; `q₋ ≠ q₊` |
| the limits of the past and the future rays from `p`, continuous | ✓ `pastEnd`, `futureEnd`, from every point of the leaf; `ends_eq` |
| « joins » as an arc | ✓ `arc` |
| not in the roadmap block: any photon `x = [−u]` of the past boundary of `D_I` (l.2165), any parabolic `P` fixing it (l.2167) | ✓ `dsBand_leaf_closure`; `P` parabolic is a hypothesis |
| the leaf of `leaf_every_one_instance`, one exceptional leaf | ✓ `leaf_closure_one_instance`, `both_closure_one_instance` |

## SCOPE (disclosed)

* **(a) Readings**, those of the strict files: DEC-296's gluing, `𝓕₂` the `1`-isotropic foliation, « every
  leaf […] in the new singular surface » the leaves of the surgered region, and DEC-316: `x̄` and `ȳ` are
  counted in the two boundary components. « Joins » is read as `arc`.
* **(b) The order** of `arc` is stated on `]0, 1[`, i.e. on the leaf: `IsoFutLeafRel` holds between regular
  de Sitter points only. **The rays** of `pastEnd`, `futureEnd` are continuous parametrisations built here.
  The families `c` of `GX.PosposLeafEvery.FutRay`, `PastRay` are not shown continuous (those structures
  admit discontinuous ones); `ends_eq` says that a photon which such a family reaches is the same end.
* **(c) At `(u, P)`** the completed surface is the one built at `[1 : 0]` and `parab λ`, reached through `Θ⁻¹`,
  as in `GX.PosposNormalisation` SCOPE (c); `circS` is its pair of circles, the frontier of the image of
  `dsBand`. The other clauses of `Single` (the regions and their adjacency along these circles, the
  positivity, the compact leaves) are not restated here at `(u, P)`: they are in `GX.BBS.HSModelGamma`
  (`GX.PosposRule.surgered_completed`).
* **(d) Not here.** For which `λ` other than `−coth(ζ/2)` some leaf is exceptional on both sides; the leaves
  of the other de Sitter region; the surgery made in `D_J` (`GX.BBS.HSModelGamma`); that the closed arcs vary continuously with
  the leaf, or that `Φ (region)` is an annulus; the doubly surgered surface.
* **(e) Not decided.** Which sign of `λ` is the printed « negative way » (l.2169). Nothing printed is
  refuted.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsPreconnected.intermediate_value`, `Continuous.isClosedEmbedding`, `ContinuousOn.image_closure`; builds on
the strict `GX.BBS.HSPosposSingleAssembly`, `GX.BBS.HSPosposNormalisation`, `GX.BBS.HSLeafEndsRegular` (and
through them `GX.BBS.HSPosposLeafEvery`, `GX.BBS.HSPosposCausal`, `GX.BBS.HSPosposClosedLeaves`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX


namespace PosposLeafClosure

open GX.PosposGlue GX.PosposLeaf GX.PosposCausal GX.PosposLeafEnds GX.PosposLeafCover
open GX.PosposBothComplete GX.PosposLeafEvery GX.PosposLink
open GX.PosposSingleAssembly (Single circS single isRegIso pospos_single_assembly)
open GX.LeafEndsRegular (FutureEnd PastEnd)
open GX.PosposComplete (CutChart)

/-! ## 1. A totally ordered leaf with two limits is an arc (general topology) -/

section Abstract

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]

/-- **The arc.** `L ⊆ M` with a continuous injective `ψ : L → ℝ`, such that two points of `L` lie on a
compact connected subset of `L`; `Φ : M → Y` continuous, `Φ w → q₀` as `ψ w` decreases along `L`,
`Φ w → q₁` as `ψ w` increases, `q₀, q₁ ∉ Φ(L)`. Then `L` is parametrised by `]0, 1[`, increasingly for
`ψ`, and `Φ` of it extends to a continuous curve with values `q₀` at `0` and `q₁` at `1`. -/
theorem exists_arc [T1Space Y] {L : Set M} {ψ : M → ℝ} (hψc : ContinuousOn ψ L)
    (hinj : InjOn ψ L) (hne : L.Nonempty)
    (hK : ∀ x ∈ L, ∀ y ∈ L, ψ x ≤ ψ y →
      ∃ K, IsCompact K ∧ IsPreconnected K ∧ K ⊆ L ∧ x ∈ K ∧ y ∈ K)
    {Φ : M → Y} (hΦ : Continuous Φ) {q₀ q₁ : Y}
    (h₀ : ∀ V ∈ 𝓝 q₀, ∃ x ∈ L, ∀ w ∈ L, ψ w ≤ ψ x → Φ w ∈ V)
    (h₁ : ∀ V ∈ 𝓝 q₁, ∃ x ∈ L, ∀ w ∈ L, ψ x ≤ ψ w → Φ w ∈ V)
    (hq₀ : q₀ ∉ Φ '' L) (hq₁ : q₁ ∉ Φ '' L) :
    ∃ (e : ℝ → Y) (g : ℝ → M), Continuous e ∧ e 0 = q₀ ∧ e 1 = q₁ ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, e t = Φ (g t)) ∧ g '' Ioo 0 1 = L ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (ψ (g s) ≤ ψ (g t) ↔ s ≤ t) := by
  -- no first and no last point
  have hmax : ∀ x ∈ L, ∃ y ∈ L, ψ x < ψ y := by
    intro x hx
    by_contra hno
    push Not at hno
    have hne' : Φ x ≠ q₁ := fun h => hq₁ ⟨x, hx, h⟩
    obtain ⟨x₁, hx₁, h⟩ := h₁ {Φ x}ᶜ (isOpen_compl_singleton.mem_nhds hne'.symm)
    exact h x hx (hno x₁ hx₁) rfl
  have hmin : ∀ x ∈ L, ∃ y ∈ L, ψ y < ψ x := by
    intro x hx
    by_contra hno
    push Not at hno
    have hne' : Φ x ≠ q₀ := fun h => hq₀ ⟨x, hx, h⟩
    obtain ⟨x₁, hx₁, h⟩ := h₀ {Φ x}ᶜ (isOpen_compl_singleton.mem_nhds hne'.symm)
    exact h x hx (hno x₁ hx₁) rfl
  -- a bounded parameter
  set ψ₁ : M → ℝ := fun x => Real.arctan (ψ x) with hψ₁
  have hle : ∀ {x y}, ψ₁ x ≤ ψ₁ y ↔ ψ x ≤ ψ y := Real.arctan_strictMono.le_iff_le
  have hlt : ∀ {x y}, ψ₁ x < ψ₁ y ↔ ψ x < ψ y := Real.arctan_strictMono.lt_iff_lt
  have hinj₁ : InjOn ψ₁ L := fun x hx y hy h => hinj hx hy (Real.arctan_injective h)
  have hc₁ : ContinuousOn ψ₁ L := Real.continuous_arctan.comp_continuousOn hψc
  have hba : BddAbove (ψ₁ '' L) :=
    ⟨Real.pi / 2, by rintro _ ⟨x, -, rfl⟩; exact (Real.arctan_lt_pi_div_two _).le⟩
  have hbb : BddBelow (ψ₁ '' L) :=
    ⟨-(Real.pi / 2), by rintro _ ⟨x, -, rfl⟩; exact (Real.neg_pi_div_two_lt_arctan _).le⟩
  have hneS : (ψ₁ '' L).Nonempty := hne.image _
  set α := sInf (ψ₁ '' L)
  set β := sSup (ψ₁ '' L)
  have hα : ∀ x ∈ L, α < ψ₁ x := fun x hx => by
    obtain ⟨y, hy, h⟩ := hmin x hx
    exact (csInf_le hbb ⟨y, hy, rfl⟩).trans_lt (hlt.2 h)
  have hβ : ∀ x ∈ L, ψ₁ x < β := fun x hx => by
    obtain ⟨y, hy, h⟩ := hmax x hx
    exact (hlt.2 h).trans_le (le_csSup hba ⟨y, hy, rfl⟩)
  have hαβ : α < β := by
    obtain ⟨x, hx⟩ := hne
    exact (hα x hx).trans (hβ x hx)
  have hsurj : ∀ r ∈ Ioo α β, ∃ x ∈ L, ψ₁ x = r := by
    intro r hr
    obtain ⟨_, ⟨x, hx, rfl⟩, hxr⟩ := exists_lt_of_csInf_lt hneS hr.1
    obtain ⟨_, ⟨y, hy, rfl⟩, hry⟩ := exists_lt_of_lt_csSup hneS hr.2
    obtain ⟨K, -, hKp, hKL, hxK, hyK⟩ := hK x hx y hy (hle.1 (hxr.trans hry).le)
    obtain ⟨k, hk, hkr⟩ := hKp.intermediate_value hxK hyK (hc₁.mono hKL) ⟨hxr.le, hry.le⟩
    exact ⟨k, hKL hk, hkr⟩
  set h : ℝ → ℝ := fun t => α + t * (β - α) with hh
  have hhc : Continuous h := by fun_prop
  have hhI : ∀ t ∈ Ioo (0 : ℝ) 1, h t ∈ Ioo α β := fun t ht =>
    ⟨by have := mul_pos ht.1 (sub_pos.2 hαβ); simp only [hh]; linarith,
      by have := mul_pos (sub_pos.2 ht.2) (sub_pos.2 hαβ); simp only [hh]; nlinarith⟩
  have hhm : ∀ {s t}, h s ≤ h t ↔ s ≤ t := fun {s t} => by
    simp only [hh, add_le_add_iff_left]
    exact mul_le_mul_iff_left₀ (sub_pos.2 hαβ)
  have hex : ∀ t, ∃ x, t ∈ Ioo (0 : ℝ) 1 → x ∈ L ∧ ψ₁ x = h t := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨x, hx, hx'⟩ := hsurj _ (hhI t ht); exact ⟨x, fun _ => ⟨hx, hx'⟩⟩
    · exact ⟨hne.some, fun h => absurd h ht⟩
  choose g hg using hex
  have hord : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (ψ (g s) ≤ ψ (g t) ↔ s ≤ t) :=
    fun s hs t ht => by rw [← hle, (hg s hs).2, (hg t ht).2, hhm]
  -- `g` is continuous
  have hgc : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt g t := by
    intro t ht
    obtain ⟨s, hs0, hst⟩ := exists_between ht.1
    obtain ⟨r, htr, hr1⟩ := exists_between ht.2
    have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hst.trans ht.2⟩
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨ht.1.trans htr, hr1⟩
    obtain ⟨K, hKc, hKp, hKL, hsK, hrK⟩ := hK _ (hg s hs).1 _ (hg r hr).1
      ((hord s hs r hr).2 (hst.trans htr).le)
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨U', hU'U, hU'o, hgU'⟩ := mem_nhds_iff.1 hU
    have hcl : IsClosed (ψ₁ '' (K \ U')) :=
      ((hKc.diff hU'o).image_of_continuousOn (hc₁.mono (sdiff_subset.trans hKL))).isClosed
    have hnot : h t ∉ ψ₁ '' (K \ U') := by
      rintro ⟨x, hx, hxt⟩
      exact hx.2 (hinj₁ (hKL hx.1) (hg t ht).1 (hxt.trans (hg t ht).2.symm) ▸ hgU')
    filter_upwards [hhc.continuousAt.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hnot),
      Ioo_mem_nhds hst htr] with u hu hsr
    have hu1 : u ∈ Ioo (0 : ℝ) 1 := ⟨hs0.trans hsr.1, hsr.2.trans hr1⟩
    obtain ⟨k, hk, hku⟩ := hKp.intermediate_value hsK hrK (hc₁.mono hKL)
      (show h u ∈ Icc _ _ by
        rw [(hg s hs).2, (hg r hr).2]; exact ⟨hhm.2 hsr.1.le, hhm.2 hsr.2.le⟩)
    have hkg : k = g u := hinj₁ (hKL hk) (hg u hu1).1 (hku.trans (hg u hu1).2.symm)
    show g u ∈ U
    rw [← hkg]
    by_contra hkU
    exact hu ⟨k, ⟨hk, fun h' => hkU (hU'U h')⟩, hku⟩
  set e : ℝ → Y := fun t => if t ≤ 0 then q₀ else if 1 ≤ t then q₁ else Φ (g t) with he
  have e0 : ∀ t ≤ 0, e t = q₀ := fun t ht => if_pos ht
  have e1 : ∀ t, 1 ≤ t → e t = q₁ := fun t ht => by
    simp only [he]; rw [if_neg (by linarith), if_pos ht]
  have eI : ∀ t ∈ Ioo (0 : ℝ) 1, e t = Φ (g t) := fun t ht => by
    simp only [he]; rw [if_neg ht.1.not_ge, if_neg ht.2.not_ge]
  refine ⟨e, g, continuous_iff_continuousAt.2 fun t => ?_, e0 0 le_rfl, e1 1 le_rfl, eI, ?_, hord⟩
  · rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact (continuousAt_const (y := q₀)).congr
        ((gt_mem_nhds ht).mono fun s hs => (e0 s (le_of_lt hs)).symm)
    · refine tendsto_def.2 fun V hV => ?_
      rw [e0 0 le_rfl] at hV
      obtain ⟨x, hx, hxV⟩ := h₀ V hV
      have h0 : h 0 < ψ₁ x := by simpa [hh] using hα x hx
      filter_upwards [hhc.continuousAt.eventually (gt_mem_nhds h0), gt_mem_nhds one_pos]
        with s hs hs1
      show e s ∈ V
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [e0 s hs0]; exact mem_of_mem_nhds hV
      · rw [eI s ⟨hs0, hs1⟩]
        obtain ⟨hgL, hge⟩ := hg s ⟨hs0, hs1⟩
        exact hxV _ hgL (hle.1 (by rw [hge]; exact hs.le))
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · refine (hΦ.continuousAt.comp (hgc t ⟨ht, ht1⟩)).congr ?_
        filter_upwards [Ioo_mem_nhds ht ht1] with s hs
        exact (eI s hs).symm
      · refine tendsto_def.2 fun V hV => ?_
        rw [e1 1 le_rfl] at hV
        obtain ⟨x, hx, hxV⟩ := h₁ V hV
        have h0 : ψ₁ x < h 1 := by simpa [hh] using hβ x hx
        filter_upwards [hhc.continuousAt.eventually (lt_mem_nhds h0), lt_mem_nhds one_pos]
          with s hs hs1
        show e s ∈ V
        rcases le_or_gt 1 s with hs0 | hs0
        · rw [e1 s hs0]; exact mem_of_mem_nhds hV
        · rw [eI s ⟨hs1, hs0⟩]
          obtain ⟨hgL, hge⟩ := hg s ⟨hs1, hs0⟩
          exact hxV _ hgL (hle.1 (by rw [hge]; exact hs.le))
      · exact (continuousAt_const (y := q₁)).congr
          ((lt_mem_nhds ht1).mono fun s hs => (e1 s (le_of_lt hs)).symm)
  · apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩; exact (hg t ht).1
    · intro x hx
      set t := (ψ₁ x - α) / (β - α) with ht
      have hd := sub_pos.2 hαβ
      have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (sub_pos.2 (hα x hx)) hd,
        (div_lt_one hd).2 (by linarith [hβ x hx])⟩
      refine ⟨t, htI, hinj₁ (hg t htI).1 hx ?_⟩
      rw [(hg t htI).2]
      simp only [hh, ht]
      rw [div_mul_cancel₀ _ hd.ne']; ring

/-- **A continuous increasing ray whose limit is outside decides the tail of the half-line.** `R`
transitive and total above `x`; each `R`-interval from `x` lies in a compact set; an
`R`-interval between two points of a connected `K ⊆ D` lies in `K`. If `c` is a continuous increasing
ray above `x` in `D` and `Ψ ∘ c → y ∉ Ψ(M)`, then every neighbourhood of `y` contains `Ψ w` for all `w`
after some point `z` with `R x z`. -/
theorem tail_of_ray [T2Space Y] {R : M → M → Prop} {D : Set M}
    (htr : ∀ {u v w}, R u v → R v w → R u w) {x : M}
    (htot : ∀ u v, R x u → R x v → R u v ∨ R v u)
    (hI : ∀ v, R x v → ∃ K, IsCompact K ∧ ∀ w, R x w → R w v → w ∈ K)
    (hC : ∀ K, IsPreconnected K → K ⊆ D → ∀ u ∈ K, ∀ v ∈ K, (∀ k ∈ K, R u k) →
      ∀ w, R u w → R w v → w ∈ K)
    {c : ℝ → M} {a b : ℝ} (hab : a < b) (hcx : ∀ t ∈ Ico a b, R x (c t))
    (hcm : ∀ t ∈ Ico a b, ∀ t' ∈ Ico a b, t ≤ t' → R (c t) (c t'))
    (hcc : ContinuousOn c (Ico a b)) (hcD : ∀ t ∈ Ico a b, c t ∈ D)
    {Ψ : M → Y} (hΨ : Continuous Ψ) {y : Y} (hcy : Tendsto (Ψ ∘ c) (𝓝[<] b) (𝓝 y))
    (hy : ∀ m, Ψ m ≠ y) {V : Set Y} (hV : V ∈ 𝓝 y) : ∃ z, R x z ∧ ∀ w, R z w → Ψ w ∈ V := by
  have hU : ∀ z, R x z → ∃ t ∈ Ico a b, R z (c t) := by
    intro z hz
    by_contra hno
    push Not at hno
    obtain ⟨K, hK, hKI⟩ := hI z hz
    have hev : ∀ᶠ t in 𝓝[<] b, (Ψ ∘ c) t ∈ Ψ '' K := by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      have ht' := Ioo_subset_Ico_self ht
      exact ⟨_, hKI _ (hcx t ht') ((htot _ _ (hcx t ht') hz).resolve_right (hno t ht')), rfl⟩
    obtain ⟨m, -, hm⟩ := (hK.image hΨ).isClosed.mem_of_tendsto hcy hev
    exact hy m hm
  obtain ⟨T, hT, hTV⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset hab).1 (hcy hV)
  obtain ⟨S, hS1, hS2⟩ := exists_between hT.2
  have hS : S ∈ Ico a b := ⟨by linarith [hT.1], hS2⟩
  refine ⟨c S, hcx S hS, fun w hw => ?_⟩
  obtain ⟨t, ht, hwt⟩ := hU w (htr (hcx S hS) hw)
  have ht₁ : max t S ∈ Ico a b := ⟨le_trans ht.1 (le_max_left _ _), max_lt ht.2 hS2⟩
  have h2 : R w (c (max t S)) := htr hwt (hcm t ht _ ht₁ (le_max_left _ _))
  have hsub : Icc S (max t S) ⊆ Ico a b := fun r hr => ⟨hS.1.trans hr.1, hr.2.trans_lt ht₁.2⟩
  obtain ⟨r, hr, rfl⟩ := hC (c '' Icc S (max t S))
    (isPreconnected_Icc.image c (hcc.mono hsub)) (by rintro _ ⟨r, hr, rfl⟩; exact hcD r (hsub hr))
    _ ⟨S, ⟨le_rfl, le_max_right _ _⟩, rfl⟩ _ ⟨max t S, ⟨le_max_right _ _, le_rfl⟩, rfl⟩
    (by rintro _ ⟨r, hr, rfl⟩; exact hcm _ hS _ (hsub hr) hr.1) _ hw h2
  exact hTV ⟨hS1.trans_le hr.1, (hsub hr).2⟩

end Abstract

/-! ## 2. A leaf with its two ends as a closed arc -/

section LeafArc

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {p q₀ q₁ w : M} {e : ℝ → M}

/-- **The closed arc.** `e : [0, 1] → M` is continuous and injective, `e 0 = q₀`, `e 1 = q₁`, `e` maps
`]0, 1[` onto the `1`-leaf of `p`, and on `]0, 1[` the order of the parameter is the oriented leaf
relation. (The values of `e` off `[0, 1]` are irrelevant.) -/
structure LeafArc (A : SingularHSStructure M) (p q₀ q₁ : M) (e : ℝ → M) : Prop where
  cont : ContinuousOn e (Icc 0 1)
  injOn : InjOn e (Icc 0 1)
  zero : e 0 = q₀
  one : e 1 = q₁
  image : e '' Ioo 0 1 = A.isoFolLeaf 1 p
  rel_iff : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, (A.IsoFutLeafRel 1 (e s) (e t) ↔ s ≤ t)

namespace LeafArc

variable (h : LeafArc A p q₀ q₁ e)
include h

/-- `e` restricted to `[0, 1]` is a closed embedding. -/
theorem isClosedEmbedding [T2Space M] : IsClosedEmbedding fun t : Icc (0 : ℝ) 1 => e t :=
  (continuousOn_iff_continuous_restrict.1 h.cont).isClosedEmbedding
    fun s t hst => Subtype.ext (h.injOn s.2 t.2 hst)

/-- The arc is the leaf and the two ends. -/
theorem image_Icc : e '' Icc 0 1 = A.isoFolLeaf 1 p ∪ {q₀, q₁} := by
  rw [← h.image, ← h.zero, ← h.one, ← image_pair, ← image_union]
  congr 1
  ext t
  simp only [mem_Icc, mem_union, mem_Ioo, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rcases h0.lt_or_eq with h0 | h0
    · rcases h1.lt_or_eq with h1 | h1
      · exact Or.inl ⟨h0, h1⟩
      · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h0.symm)
  · rintro (⟨h0, h1⟩ | rfl | rfl)
    · exact ⟨h0.le, h1.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩

/-- **The arc is the closure of the leaf.** -/
theorem image_eq_closure [T2Space M] : e '' Icc 0 1 = closure (A.isoFolLeaf 1 p) := by
  apply Subset.antisymm
  · rw [← h.image, ← closure_Ioo (zero_ne_one (α := ℝ))]
    refine ContinuousOn.image_closure ?_
    rw [closure_Ioo (zero_ne_one (α := ℝ))]
    exact h.cont
  · refine closure_minimal ?_ (isCompact_Icc.image_of_continuousOn h.cont).isClosed
    rw [h.image_Icc]
    exact subset_union_left

theorem closure_eq [T2Space M] : closure (A.isoFolLeaf 1 p) = A.isoFolLeaf 1 p ∪ {q₀, q₁} := by
  rw [← h.image_eq_closure, h.image_Icc]

theorem ne : q₀ ≠ q₁ := by
  rw [← h.zero, ← h.one]
  exact fun he => zero_ne_one (h.injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)

theorem zero_notMem : q₀ ∉ A.isoFolLeaf 1 p := by
  rw [← h.image, ← h.zero]
  rintro ⟨t, ht, he⟩
  exact ht.1.ne' (h.injOn (Ioo_subset_Icc_self ht) ⟨le_rfl, zero_le_one⟩ he)

theorem one_notMem : q₁ ∉ A.isoFolLeaf 1 p := by
  rw [← h.image, ← h.one]
  rintro ⟨t, ht, he⟩
  exact ht.2.ne (h.injOn (Ioo_subset_Icc_self ht) ⟨zero_le_one, le_rfl⟩ he)

/-- **The homeomorphism from `[0, 1]` onto the closure of the leaf.** -/
theorem exists_homeomorph [T2Space M] :
    ∃ H : Icc (0 : ℝ) 1 ≃ₜ closure (A.isoFolLeaf 1 p), ∀ t, (H t : M) = e t := by
  have hr : range (fun t : Icc (0 : ℝ) 1 => e t) = closure (A.isoFolLeaf 1 p) := by
    rw [← h.image_eq_closure, image_eq_range]
  exact ⟨h.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr), fun _ => rfl⟩

/-- **The future half-leaf of every point `w` of the leaf converges to `q₁`**: continuous ray from `w`,
onto the half-leaf, increasing (`GX.LeafEndsRegular.FutureEnd`). -/
theorem futureEnd (hw : w ∈ A.isoFolLeaf 1 p) : FutureEnd A 1 w q₁ := by
  have hw' := hw
  rw [← h.image] at hw'
  obtain ⟨t₀, ht₀, rfl⟩ := hw'
  have hd : 0 < 1 - t₀ := sub_pos.2 ht₀.2
  set k : ℝ → ℝ := fun s => 1 - (1 - t₀) / (1 + s) with hk
  have hk0 : ∀ s, 0 ≤ s → k s ∈ Ico t₀ 1 := fun s hs => by
    have h1 : 0 < 1 + s := by linarith
    refine ⟨?_, by simp only [hk]; linarith [div_pos hd h1]⟩
    have : (1 - t₀) / (1 + s) ≤ 1 - t₀ := div_le_self hd.le (by linarith)
    simp only [hk]; linarith
  have hkI : ∀ s, 0 ≤ s → k s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨ht₀.1.trans_le (hk0 s hs).1, (hk0 s hs).2⟩
  have hkm : ∀ s, 0 ≤ s → ∀ s', 0 ≤ s' → (k s ≤ k s' ↔ s ≤ s') := fun s hs s' hs' => by
    have h1 : 0 < 1 + s := by linarith
    have h2 : 0 < 1 + s' := by linarith
    simp only [hk, sub_le_sub_iff_left]
    rw [div_le_div_iff_of_pos_left hd h2 h1]
    exact add_le_add_iff_left 1
  have hkc : ContinuousOn k (Ici 0) := by
    refine continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun s hs => ?_)
    have : (0 : ℝ) ≤ s := hs
    linarith
  refine ⟨e ∘ k, h.cont.comp hkc fun s hs => Ioo_subset_Icc_self (hkI s hs), ?_,
    fun s hs s' hs' => (h.rel_iff _ (hkI s hs) _ (hkI s' hs')).trans (hkm s hs s' hs'), ?_, ?_⟩
  · simp [hk]
  · ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (h.rel_iff _ ht₀ _ (hkI s hs)).2 (hk0 s hs).1
    · intro hv
      have hvL : v ∈ A.isoFolLeaf 1 p := SingularHSStructure.isoLeafRel_trans hw
        (show A.IsoFutLeafRel 1 (e t₀) v from hv).isoLeafRel
      rw [← h.image] at hvL
      obtain ⟨t, ht, rfl⟩ := hvL
      have hle := (h.rel_iff _ ht₀ _ ht).1 hv
      have h1 : 0 < 1 - t := sub_pos.2 ht.2
      refine ⟨(1 - t₀) / (1 - t) - 1, ?_, ?_⟩
      · have : 1 ≤ (1 - t₀) / (1 - t) := (one_le_div h1).2 (by linarith)
        exact mem_Ici.2 (by linarith)
      · show e (k _) = e t
        congr 1
        simp only [hk]
        rw [add_sub_cancel, div_div_cancel₀ hd.ne']
        ring
  · have h1 : Tendsto k atTop (𝓝 1) := by
      have : Tendsto (fun s : ℝ => (1 - t₀) / (1 + s)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub this
    have h2 : Tendsto k atTop (𝓝[Icc 0 1] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, (eventually_ge_atTop 0).mono fun s hs =>
        Ioo_subset_Icc_self (hkI s hs)⟩
    have h3 := (h.cont 1 ⟨zero_le_one, le_rfl⟩).tendsto.comp h2
    rwa [h.one] at h3

/-- **The past half-leaf of every point `w` of the leaf converges to `q₀`**. -/
theorem pastEnd (hw : w ∈ A.isoFolLeaf 1 p) : PastEnd A 1 w q₀ := by
  have hw' := hw
  rw [← h.image] at hw'
  obtain ⟨t₀, ht₀, rfl⟩ := hw'
  have hd : 0 < t₀ := ht₀.1
  set k : ℝ → ℝ := fun s => t₀ / (1 + s) with hk
  have hk0 : ∀ s, 0 ≤ s → k s ∈ Ioc 0 t₀ := fun s hs =>
    ⟨div_pos hd (by linarith), div_le_self hd.le (by linarith)⟩
  have hkI : ∀ s, 0 ≤ s → k s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨(hk0 s hs).1, (hk0 s hs).2.trans_lt ht₀.2⟩
  have hkm : ∀ s, 0 ≤ s → ∀ s', 0 ≤ s' → (k s' ≤ k s ↔ s ≤ s') := fun s hs s' hs' => by
    simp only [hk]
    rw [div_le_div_iff_of_pos_left hd (by linarith) (by linarith)]
    exact add_le_add_iff_left 1
  have hkc : ContinuousOn k (Ici 0) := by
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    have : (0 : ℝ) ≤ s := hs
    linarith
  refine ⟨e ∘ k, h.cont.comp hkc fun s hs => Ioo_subset_Icc_self (hkI s hs), ?_,
    fun s hs s' hs' => (h.rel_iff _ (hkI s' hs') _ (hkI s hs)).trans (hkm s hs s' hs'), ?_, ?_⟩
  · simp [hk]
  · ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (h.rel_iff _ (hkI s hs) _ ht₀).2 (hk0 s hs).2
    · intro hv
      have hvL : v ∈ A.isoFolLeaf 1 p := SingularHSStructure.isoLeafRel_trans hw
        (SingularHSStructure.isoLeafRel_symm (one_pow 2)
          (show A.IsoFutLeafRel 1 v (e t₀) from hv).isoLeafRel)
      rw [← h.image] at hvL
      obtain ⟨t, ht, rfl⟩ := hvL
      have hle := (h.rel_iff _ ht _ ht₀).1 hv
      refine ⟨t₀ / t - 1, ?_, ?_⟩
      · have : 1 ≤ t₀ / t := (one_le_div ht.1).2 hle
        exact mem_Ici.2 (by linarith)
      · show e (k _) = e t
        congr 1
        simp only [hk]
        rw [add_sub_cancel, div_div_cancel₀ hd.ne']
  · have h1 : Tendsto k atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h2 : Tendsto k atTop (𝓝[Icc 0 1] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨h1, (eventually_ge_atTop 0).mono fun s hs =>
        Ioo_subset_Icc_self (hkI s hs)⟩
    have h3 := (h.cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp h2
    rwa [h.zero] at h3

end LeafArc

end LeafArc

/-! ## 3. The conclusion, for one leaf -/

section Conclusion

variable {M N Y : Type*} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Y]

/-- **The leaf of `p` and its two ends** `q₀` (past) and `q₁` (future). `A` is the surgered surface,
before completion; `B` is the completed one; `Φ : A → B`; `Z false`, `Z true` are the two boundary
circles of the surgered region in `B`. Closures are taken in the completed surface, except in
`closure_surgered`. -/
structure LeafClosure (A : SingularHSStructure M) (B : SingularHSStructure Y) (Φ : M → Y)
    (Z : Bool → Set Y) (p : M) (q₀ q₁ : Y) : Prop where
  /-- `q₀` is on the past circle, `q₁` on the future one; -/
  past_mem : q₀ ∈ Z false
  future_mem : q₁ ∈ Z true
  /-- they are two points, none on the leaf. -/
  ne : q₀ ≠ q₁
  notMem : q₀ ∉ Φ '' A.isoFolLeaf 1 p ∧ q₁ ∉ Φ '' A.isoFolLeaf 1 p
  /-- The image of the leaf is a leaf of the completed surface. -/
  image_leaf : Φ '' A.isoFolLeaf 1 p = B.isoFolLeaf 1 (Φ p)
  /-- **The closure in the completed surface** adds exactly `q₀` and `q₁`; -/
  closure_eq : closure (Φ '' A.isoFolLeaf 1 p) = Φ '' A.isoFolLeaf 1 p ∪ {q₀, q₁}
  /-- `q₀` and `q₁` are the only points of the two circles with this property. -/
  unique : ∀ a ∈ Z false, ∀ b ∈ Z true,
    closure (Φ '' A.isoFolLeaf 1 p) = Φ '' A.isoFolLeaf 1 p ∪ {a, b} → a = q₀ ∧ b = q₁
  /-- **The closure in the surgered surface**, before completion, adds those of the two points that are
  there (`x̄` and `ȳ` are not). -/
  closure_surgered : closure (A.isoFolLeaf 1 p) = A.isoFolLeaf 1 p ∪ Φ ⁻¹' {q₀, q₁}
  /-- **Continuous rays**: from every point `w` of the leaf the past half-leaf converges to `q₀` and to no
  other point, … -/
  pastEnd : ∀ w ∈ A.isoFolLeaf 1 p,
    PastEnd B 1 (Φ w) q₀ ∧ ∀ q, PastEnd B 1 (Φ w) q → q = q₀
  /-- … and the future half-leaf to `q₁` and to no other point. -/
  futureEnd : ∀ w ∈ A.isoFolLeaf 1 p,
    FutureEnd B 1 (Φ w) q₁ ∧ ∀ q, FutureEnd B 1 (Φ w) q → q = q₁
  /-- **The closed arc**: a homeomorphism from `[0, 1]` onto the closure, `0 ↦ q₀`, `1 ↦ q₁`, `]0, 1[` onto
  the leaf, increasing for the oriented leaf relation. -/
  arc : ∃ H : Icc (0 : ℝ) 1 ≃ₜ closure (Φ '' A.isoFolLeaf 1 p),
    (H ⟨0, le_rfl, zero_le_one⟩ : Y) = q₀ ∧ (H ⟨1, zero_le_one, le_rfl⟩ : Y) = q₁ ∧
      (∀ t : Icc (0 : ℝ) 1, (H t : Y) ∈ Φ '' A.isoFolLeaf 1 p ↔ (t : ℝ) ∈ Ioo (0 : ℝ) 1) ∧
      ∀ s t : Icc (0 : ℝ) 1, (s : ℝ) ∈ Ioo (0 : ℝ) 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 →
        (B.IsoFutLeafRel 1 (H s) (H t) ↔ s ≤ t)

variable {A : SingularHSStructure M} {B : SingularHSStructure Y} {Φ : M → Y} {Z : Bool → Set Y}
  {p : M} {q₀ q₁ : Y}

theorem LeafArc.leafClosure [T2Space Y] {e : ℝ → Y} (h : LeafArc B (Φ p) q₀ q₁ e)
    (hΦ : IsOpenEmbedding Φ) (hleaf : Φ '' A.isoFolLeaf 1 p = B.isoFolLeaf 1 (Φ p))
    (hZ : Disjoint (Z false) (Z true)) (hZL : ∀ b, Disjoint (Z b) (Φ '' A.isoFolLeaf 1 p))
    (h₀ : q₀ ∈ Z false) (h₁ : q₁ ∈ Z true) : LeafClosure A B Φ Z p q₀ q₁ := by
  have hcl : closure (Φ '' A.isoFolLeaf 1 p) = Φ '' A.isoFolLeaf 1 p ∪ {q₀, q₁} := by
    rw [hleaf]; exact h.closure_eq
  refine ⟨h₀, h₁, h.ne, ⟨Set.disjoint_left.1 (hZL _) h₀, Set.disjoint_left.1 (hZL _) h₁⟩, hleaf, hcl,
    fun a ha b hb hab => ?_, ?_, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · have key : ∀ c, c ∈ ({a, b} : Set Y) → (∀ i, c ∈ Z i → c ∉ Φ '' A.isoFolLeaf 1 p) →
        ∀ i, c ∈ Z i → c = q₀ ∨ c = q₁ := fun c hc hn i hi => by
      have : c ∈ closure (Φ '' A.isoFolLeaf 1 p) := by rw [hab]; exact Or.inr hc
      rw [hcl] at this
      exact this.resolve_left (hn i hi)
    have hn : ∀ c, ∀ i, c ∈ Z i → c ∉ Φ '' A.isoFolLeaf 1 p := fun c i hi =>
      Set.disjoint_left.1 (hZL i) hi
    constructor
    · refine (key a (Or.inl rfl) (hn a) _ ha).resolve_right ?_
      rintro rfl; exact Set.disjoint_left.1 hZ ha h₁
    · refine (key b (Or.inr rfl) (hn b) _ hb).resolve_left ?_
      rintro rfl; exact Set.disjoint_left.1 hZ h₀ hb
  · rw [hΦ.isEmbedding.closure_eq_preimage_closure_image, hcl, preimage_union,
      preimage_image_eq _ hΦ.injective]
  · have := h.pastEnd (w := Φ w) (by rw [← hleaf]; exact ⟨w, hw, rfl⟩)
    exact ⟨this, fun q hq => this.unique hq⟩
  · have := h.futureEnd (w := Φ w) (by rw [← hleaf]; exact ⟨w, hw, rfl⟩)
    exact ⟨this, fun q hq => this.unique hq⟩
  · rw [hleaf]
    obtain ⟨H, hH⟩ := h.exists_homeomorph
    refine ⟨H, by rw [hH]; exact h.zero, by rw [hH]; exact h.one, fun t => ?_, fun s t hs ht => ?_⟩
    · rw [hH, ← h.image]
      constructor
      · rintro ⟨s, hs, he⟩
        rw [← h.injOn (Ioo_subset_Icc_self hs) t.2 he]; exact hs
      · exact fun ht => ⟨t, ht, rfl⟩
    · rw [hH, hH, h.rel_iff _ hs _ ht]; exact Iff.rfl

/-- `LeafClosure` passes to another surface with the same leaves. -/
theorem LeafClosure.transport {A' : SingularHSStructure N} (h : LeafClosure A B Φ Z p q₀ q₁)
    (T : M ≃ₜ N) (hT : ∀ x, T '' A.isoFolLeaf 1 x = A'.isoFolLeaf 1 (T x)) :
    LeafClosure A' B (Φ ∘ T.symm) Z (T p) q₀ q₁ := by
  have hS : ∀ S : Set M, (Φ ∘ T.symm) '' (T '' S) = Φ '' S := fun S => by
    rw [image_image]
    exact image_congr fun x _ => congrArg Φ (T.symm_apply_apply x)
  have hL : (Φ ∘ T.symm) '' A'.isoFolLeaf 1 (T p) = Φ '' A.isoFolLeaf 1 p := by rw [← hT, hS]
  have hp : (Φ ∘ T.symm) (T p) = Φ p := congrArg Φ (T.symm_apply_apply p)
  have hw : ∀ w ∈ A'.isoFolLeaf 1 (T p), T.symm w ∈ A.isoFolLeaf 1 p := fun w hw => by
    rw [← hT] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    rwa [T.symm_apply_apply]
  refine ⟨h.past_mem, h.future_mem, h.ne, by rw [hL]; exact h.notMem, by rw [hL, hp]; exact h.image_leaf,
    by rw [hL]; exact h.closure_eq, by rw [hL]; exact h.unique, ?_, fun w hw' => h.pastEnd _ (hw w hw'),
    fun w hw' => h.futureEnd _ (hw w hw'), by rw [hL]; exact h.arc⟩
  rw [← hT, ← T.image_closure, h.closure_surgered, image_union, preimage_comp,
    T.image_eq_preimage_symm (Φ ⁻¹' _)]

end Conclusion

/-! ## 4. The leaves of the surgered region -/

section Region

variable {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ}

theorem surf_t2 : T2Space (Sp hζ l) := PosposGlue.t2Space hζ hsTorusX_baseU (parab_smul_baseU l)

/-- On the leaf of a point `p` of the region, `→⁺` is total. -/
theorem leaf_total {p x y : Sp hζ l} (hx : x ∈ (Surf hζ l).isoFolLeaf 1 p)
    (hy : y ∈ (Surf hζ l).isoFolLeaf 1 p) :
    (Surf hζ l).IsoFutLeafRel 1 x y ∨ (Surf hζ l).IsoFutLeafRel 1 y x := by
  haveI := surf_t2 hζ (l := l)
  exact SingularHSStructure.isoFutLeafRel_total (one_pow 2) hx hy

theorem mem_leaf_self {p : Sp hζ l} (hp : p ∈ region hζ l) : p ∈ (Surf hζ l).isoFolLeaf 1 p :=
  SingularHSStructure.isoLeafRel_refl (region_subset_regDeSitter hζ hp)

theorem mem_leaf_of_rel {p x y : Sp hζ l} (hx : x ∈ (Surf hζ l).isoFolLeaf 1 p)
    (h : (Surf hζ l).IsoFutLeafRel 1 x y ∨ (Surf hζ l).IsoFutLeafRel 1 y x) :
    y ∈ (Surf hζ l).isoFolLeaf 1 p := by
  refine SingularHSStructure.isoLeafRel_trans hx ?_
  rcases h with h | h
  · exact h.isoLeafRel
  · exact SingularHSStructure.isoLeafRel_symm (one_pow 2) h.isoLeafRel

/-- **The leaf of a point of the region stays in the region**, and there the time function `ψ` decides
the order: `x →⁺ y ↔ ψ x ≤ ψ y`, `ψ` is injective on the leaf, and two points of the leaf are in a
compact connected subset of it. -/
theorem leaf_order {φ : ℝ → ℝ} (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {p : Sp hζ l} (hp : p ∈ region hζ l) :
    (Surf hζ l).isoFolLeaf 1 p ⊆ region hζ l ∧
    (∀ x ∈ (Surf hζ l).isoFolLeaf 1 p, ∀ y ∈ (Surf hζ l).isoFolLeaf 1 p,
      ((Surf hζ l).IsoFutLeafRel 1 x y ↔ psi hζ l hφ x ≤ psi hζ l hφ y)) ∧
    InjOn (psi hζ l hφ) ((Surf hζ l).isoFolLeaf 1 p) ∧
    ∀ x ∈ (Surf hζ l).isoFolLeaf 1 p, ∀ y ∈ (Surf hζ l).isoFolLeaf 1 p,
      psi hζ l hφ x ≤ psi hζ l hφ y → ∃ K, IsCompact K ∧ IsPreconnected K ∧
        K ⊆ (Surf hζ l).isoFolLeaf 1 p ∧ x ∈ K ∧ y ∈ K := by
  have hsub : (Surf hζ l).isoFolLeaf 1 p ⊆ region hζ l := fun x hx => by
    rcases leaf_total hζ (mem_leaf_self hζ hp) hx with h | h
    · obtain ⟨⟨K, -, -, hK, -, hy, -⟩, -⟩ := rel_spec hζ hφm hφ h (Or.inl hp)
      exact hK hy
    · obtain ⟨⟨K, -, -, hK, hy, -⟩, -⟩ := rel_spec hζ hφm hφ h (Or.inr hp)
      exact hK hy
  have hinj : ∀ x ∈ (Surf hζ l).isoFolLeaf 1 p, ∀ y ∈ (Surf hζ l).isoFolLeaf 1 p,
      psi hζ l hφ x = psi hζ l hφ y → x = y := fun x hx y hy he => by
    rcases leaf_total hζ hx hy with h | h
    · exact (rel_spec hζ hφm hφ h (Or.inl (hsub hx))).2.2 he
    · exact ((rel_spec hζ hφm hφ h (Or.inl (hsub hy))).2.2 he.symm).symm
  have hord : ∀ x ∈ (Surf hζ l).isoFolLeaf 1 p, ∀ y ∈ (Surf hζ l).isoFolLeaf 1 p,
      ((Surf hζ l).IsoFutLeafRel 1 x y ↔ psi hζ l hφ x ≤ psi hζ l hφ y) := fun x hx y hy => by
    refine ⟨fun h => (rel_spec hζ hφm hφ h (Or.inl (hsub hx))).2.1, fun h => ?_⟩
    rcases leaf_total hζ hx hy with h' | h'
    · exact h'
    · have := (rel_spec hζ hφm hφ h' (Or.inl (hsub hy))).2.1
      obtain rfl := hinj x hx y hy (le_antisymm h this)
      exact h'
  refine ⟨hsub, hord, fun x hx y hy => hinj x hx y hy, fun x hx y hy h => ?_⟩
  obtain ⟨⟨K, h1, h2, -, h4, h5, h6⟩, -⟩ :=
    rel_spec hζ hφm hφ ((hord x hx y hy).2 h) (Or.inl (hsub hx))
  exact ⟨K, h1, h2, fun k hk => mem_leaf_of_rel hζ hx (Or.inl (h6 k hk).1), h4, h5⟩

end Region

/-! ## 5. The two ends on the completed surface -/

section Completed

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link xPt) L}
  {hcs : HasGroupoid L (gxGroupoid (GammaP xPt) (Link xPt))} {hL : IsCircle L}
  {D : CutChart (GammaLinkCircle.mk xPt cs hcs hL) baseU} {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ}
  {Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)}

/-- For two points of one leaf contained in the region, `Φ` carries the oriented leaf relation to that of
the completed surface, in both directions (`λ < −tanh(ζ/4)`). -/
theorem rel_image_iff (S : Single D hζ l Φ) (hl : l < -Real.tanh (ζ / 4)) {p x y : Sp hζ l}
    (hreg : (Surf hζ l).isoFolLeaf 1 p ⊆ region hζ l)
    (hx : x ∈ (Surf hζ l).isoFolLeaf 1 p) (hy : y ∈ (Surf hζ l).isoFolLeaf 1 p) :
    (CSurf D hζ).IsoFutLeafRel 1 (Φ x) (Φ y) ↔ (Surf hζ l).IsoFutLeafRel 1 x y := by
  have hR := isRegIso S.isCopyIso
  have hmap : ∀ {x y}, (Surf hζ l).IsoFutLeafRel 1 x y →
      (CSurf D hζ).IsoFutLeafRel 1 (Φ x) (Φ y) := fun h =>
    hR.isIso.isoFutLeafRel_map (one_pow 2) hR.source_eq h
  refine ⟨fun h => ?_, hmap⟩
  rcases leaf_total hζ hx hy with h' | h'
  · exact h'
  · by_cases hxy : x = y
    · subst hxy; exact h'
    · obtain ⟨γ, hγ, h0, -⟩ := PosposSurvival.exists_ccc_of_isoFutLeafRel h (hmap h')
        fun he => hxy (hR.injective he)
      exact (S.ccc_avoids hl γ hγ 0 (by rw [h0]; exact ⟨x, hreg hx, rfl⟩)).elim

/-- **The future end** `q` of the leaf of `p`, on the future circle: every neighbourhood of `q` contains
the leaf after some point; `q = ȳ` iff the leaf is exceptional in the future, and otherwise `q` is a
regular photon. -/
theorem future_tail (S : Single D hζ l Φ) (hl : l < -Real.tanh (ζ / 4)) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ∃ q ∈ circS D hζ true, (∀ V ∈ 𝓝 q, ∃ x ∈ (Surf hζ l).isoFolLeaf 1 p,
        ∀ w ∈ (Surf hζ l).isoFolLeaf 1 p, psi hζ l hφ x ≤ psi hζ l hφ w → Φ w ∈ V) ∧
      (q = D.yBar hζ hsTorusX_baseU ↔ FutExceptional hζ l p) ∧
      (¬ FutExceptional hζ l p → q ∈ Φ '' (Surf hζ l).regPiece .bdPlus) := by
  haveI := surf_t2 hζ (l := l)
  haveI := S.t2Space
  have hR := isRegIso S.isCopyIso
  have hΦ := hR.isOpenEmbedding.continuous
  obtain ⟨hsub, hord, -, -⟩ := leaf_order hζ hφm hφ hp
  have hpL := mem_leaf_self hζ hp
  -- from a tail for `→⁺` to a tail for `ψ`
  have conv : ∀ {q : CSpace D hζ}, (∀ V ∈ 𝓝 q, ∃ z, (Surf hζ l).IsoFutLeafRel 1 p z ∧
      ∀ w, (Surf hζ l).IsoFutLeafRel 1 z w → Φ w ∈ V) →
      ∀ V ∈ 𝓝 q, ∃ x ∈ (Surf hζ l).isoFolLeaf 1 p,
        ∀ w ∈ (Surf hζ l).isoFolLeaf 1 p, psi hζ l hφ x ≤ psi hζ l hφ w → Φ w ∈ V := by
    intro q h V hV
    obtain ⟨z, hz, h⟩ := h V hV
    have hzL := mem_leaf_of_rel hζ hpL (Or.inl hz)
    exact ⟨z, hzL, fun w hw hle => h w ((hord z hzL w hw).2 hle)⟩
  by_cases hE : FutExceptional hζ l p
  · have hF := ((region_future hζ hl hp).resolve_left
      fun h => (futPhoton_iff_not_exceptional hζ hl hp).1 h hE).2
    obtain ⟨t₀, t₂, ta, ht₀, ht₀u, ht₂, ht₂u, h0, h2, he⟩ := hF
    refine ⟨_, Or.inl rfl, conv fun V hV => ?_, iff_of_true rfl hE, fun h => absurd hE h⟩
    refine tail_of_ray (R := (Surf hζ l).IsoFutLeafRel 1) (D := region hζ l)
      (fun h1 h2 => SingularHSStructure.isoFutLeafRel_trans h1 h2)
      (fun u v hu hv => rel_total hζ (Or.inl hu) (Or.inl hv)) (fun v hv => ?_)
      (fun K hK hKD u hu v hv hk w h1 h2 => mem_of_between hζ hφc hφm hφ hK hKD hu hv (Or.inl hk)
        h1 h2) (he p).lt (he p).rel (he p).mono (fun t ht => ?_) (fun t ht => ?_) hΦ
      (tendsto_yBar D hζ S.isCopyIso.map_i₁ ht₂ ht₂u p) (fun m hm => ?_) hV
    · obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, -⟩ := rel_spec hζ hφm hφ hv (Or.inl hp)
      exact ⟨K, h1, fun w hw1 hw2 => mem_of_between hζ hφc hφm hφ h2 h3 h4 h5
        (Or.inl fun k hk => (h6 k hk).1) hw1 hw2⟩
    · have htI : t ∈ Ioo (t₂ - 1) t₂ := ⟨by linarith [ht₀.1, ht₂.2, ht.1], ht.2⟩
      exact (continuousAt_ray hζ htI (inBand_pairPt ht₀ ht₀u ht₂ ht₂u
        (by linarith [ht.1]) ht.2 _ _)).continuousWithinAt
    · exact hsub (mem_leaf_of_rel hζ hpL (Or.inl ((he p).rel t ht)))
    · have : Φ m ∈ Φ.target := Φ.map_source (hR.mem_source m)
      rw [S.isCopyIso.target_eq, hm] at this
      exact this (Or.inr rfl)
  · obtain ⟨q, hq, c, a, b, hc, hT⟩ := (futPhoton_iff_not_exceptional hζ hl hp).2 hE
    have hF : FutureEnd (Surf hζ l) 1 p q := LeafEndsRegular.futureEnd_of_mem_closure (one_pow 2) hq
      (mem_closure_of_tendsto hT (by
        filter_upwards [Ico_mem_nhdsLT hc.lt] with t ht using hc.rel t ht))
    have htail := conv (q := Φ q) fun V hV =>
      hF.eventually SingularHSStructure.isoFutLeafRel_trans (hΦ.continuousAt.preimage_mem_nhds hV)
    have hqC : Φ q ∈ (CSurf D hζ).regPiece .bdPlus := by rw [hR.regPiece_eq]; exact ⟨_, hq, rfl⟩
    refine ⟨Φ q, S.end_mem_circS true hqC ?_, htail, iff_of_false (fun h => ?_) hE,
      fun _ => ⟨q, hq, rfl⟩⟩
    · refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨x, hx, h⟩ := htail V hV
      exact ⟨Φ x, h x hx le_rfl, x, hsub hx, rfl⟩
    · refine (CSurf D hζ).regPiece_subset_compl_sing _ hqC ?_
      rw [h, S.sing_eq]; exact Or.inr rfl

/-- **The past end** `q` of the leaf of `p`, on the past circle: as `future_tail`, with `x̄`. -/
theorem past_tail (S : Single D hζ l Φ) (hl : l < -Real.tanh (ζ / 4)) {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ∃ q ∈ circS D hζ false, (∀ V ∈ 𝓝 q, ∃ x ∈ (Surf hζ l).isoFolLeaf 1 p,
        ∀ w ∈ (Surf hζ l).isoFolLeaf 1 p, psi hζ l hφ w ≤ psi hζ l hφ x → Φ w ∈ V) ∧
      (q = D.xBar hζ hsTorusX_baseU ↔ PastExceptional hζ l p) ∧
      (¬ PastExceptional hζ l p → q ∈ Φ '' (Surf hζ l).regPiece .bdMinus) := by
  haveI := surf_t2 hζ (l := l)
  haveI := S.t2Space
  have hR := isRegIso S.isCopyIso
  have hΦ := hR.isOpenEmbedding.continuous
  obtain ⟨hsub, hord, -, -⟩ := leaf_order hζ hφm hφ hp
  have hpL := mem_leaf_self hζ hp
  have conv : ∀ {q : CSpace D hζ}, (∀ V ∈ 𝓝 q, ∃ z, (Surf hζ l).IsoFutLeafRel 1 z p ∧
      ∀ w, (Surf hζ l).IsoFutLeafRel 1 w z → Φ w ∈ V) →
      ∀ V ∈ 𝓝 q, ∃ x ∈ (Surf hζ l).isoFolLeaf 1 p,
        ∀ w ∈ (Surf hζ l).isoFolLeaf 1 p, psi hζ l hφ w ≤ psi hζ l hφ x → Φ w ∈ V := by
    intro q h V hV
    obtain ⟨z, hz, h⟩ := h V hV
    have hzL := mem_leaf_of_rel hζ hpL (Or.inr hz)
    exact ⟨z, hzL, fun w hw hle => h w ((hord w hw z hzL).2 hle)⟩
  by_cases hE : PastExceptional hζ l p
  · have hF := ((region_past hζ hl hp).resolve_left
      fun h => (pastPhoton_iff_not_exceptional hζ hl hp).1 h hE).2
    obtain ⟨t₀, t₂, tb, ht₀, ht₀u, ht₂, ht₂u, h0, h2, he⟩ := hF
    have hneg : ∀ {a b t : ℝ}, t ∈ Ico (-b) (-a) → -t ∈ Ioc a b := fun ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    set E := ray hζ hsTorusX_baseU (parab_smul_baseU l) p (t₀ + 1) with hEdef
    have hEc : ∀ t ∈ Ioc t₀ tb, ContinuousAt E t := fun t ht => by
      have htI : t ∈ Ioo (t₀ + 1 - 1) (t₀ + 1) :=
        ⟨by linarith [ht.1], by linarith [ht₀.1, ht₂.2, ht.2]⟩
      exact continuousAt_ray hζ htI (inBand_pairPt ht₀ ht₀u ht₂ ht₂u ht.1
        (by linarith [ht.2]) _ _)
    refine ⟨_, Or.inl rfl, conv fun V hV => ?_, iff_of_true rfl hE, fun h => absurd hE h⟩
    refine tail_of_ray (R := fun u v => (Surf hζ l).IsoFutLeafRel 1 v u) (D := region hζ l)
      (fun h1 h2 => SingularHSStructure.isoFutLeafRel_trans h2 h1)
      (fun u v hu hv => rel_total hζ (Or.inr hv) (Or.inr hu)) (fun v hv => ?_)
      (fun K hK hKD u hu v hv hk w h1 h2 => mem_of_between hζ hφc hφm hφ hK hKD hv hu (Or.inr hk)
        h2 h1) (c := fun t => E (-t)) (neg_lt_neg (he p).lt) (fun t ht => (he p).rel _ (hneg ht))
      (fun t ht t' ht' hle => (he p).mono _ (hneg ht') _ (hneg ht) (neg_le_neg hle))
      (fun t ht => ?_) (fun t ht => ?_) hΦ
      ((tendsto_xBar D hζ S.isCopyIso.map_i₁ ht₀ ht₀u p).comp tendsto_neg_nhdsLT_neg)
      (fun m hm => ?_) hV
    · obtain ⟨⟨K, h1, h2, h3, h4, h5, h6⟩, -⟩ := rel_spec hζ hφm hφ hv (Or.inr hp)
      exact ⟨K, h1, fun w hw1 hw2 => mem_of_between hζ hφc hφm hφ h2 h3 h4 h5
        (Or.inl fun k hk => (h6 k hk).1) hw2 hw1⟩
    · exact (ContinuousAt.comp (g := E) (f := Neg.neg) (hEc _ (hneg ht))
        continuous_neg.continuousAt).continuousWithinAt
    · exact hsub (mem_leaf_of_rel hζ hpL (Or.inr ((he p).rel _ (hneg ht))))
    · have : Φ m ∈ Φ.target := Φ.map_source (hR.mem_source m)
      rw [S.isCopyIso.target_eq, hm] at this
      exact this (Or.inl rfl)
  · obtain ⟨q, hq, c, a, b, hc, hT⟩ := (pastPhoton_iff_not_exceptional hζ hl hp).2 hE
    have hF : PastEnd (Surf hζ l) 1 p q := LeafEndsRegular.pastEnd_of_mem_closure (one_pow 2) hq
      (mem_closure_of_tendsto hT (by
        filter_upwards [Ioc_mem_nhdsGT hc.lt] with t ht using hc.rel t ht))
    have htail := conv (q := Φ q) fun V hV =>
      hF.eventually (fun h1 h2 => SingularHSStructure.isoFutLeafRel_trans h2 h1)
        (hΦ.continuousAt.preimage_mem_nhds hV)
    have hqC : Φ q ∈ (CSurf D hζ).regPiece .bdMinus := by rw [hR.regPiece_eq]; exact ⟨_, hq, rfl⟩
    refine ⟨Φ q, S.end_mem_circS false hqC ?_, htail, iff_of_false (fun h => ?_) hE,
      fun _ => ⟨q, hq, rfl⟩⟩
    · refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨x, hx, h⟩ := htail V hV
      exact ⟨Φ x, h x hx le_rfl, x, hsub hx, rfl⟩
    · refine (CSurf D hζ).regPiece_subset_compl_sing _ hqC ?_
      rw [h, S.sing_eq]; exact Or.inl rfl

/-- The circles of the boundary do not meet the region. -/
theorem disjoint_circS_region (S : Single D hζ l Φ) (b : Bool) :
    Disjoint (circS D hζ b) (Φ '' region hζ l) := by
  have ho : IsOpen (Φ '' region hζ l) :=
    (isRegIso S.isCopyIso).isOpenEmbedding.isOpenMap _ (isOpen_region hζ l)
  have hf : circS D hζ b ⊆ frontier (Φ '' region hζ l) := by
    rw [S.frontier_region]
    cases b
    · exact subset_union_left
    · exact subset_union_right
  exact (disjoint_frontier_iff_isOpen.2 ho).mono_left hf

/-- **Every leaf of the surgered region, with its two ends, is a closed arc** (`λ < −tanh(ζ/4)`, every
`D` over a link at `x = −u₀` and every `Φ` with `Single D hζ λ Φ`, every `p ∈ region hζ λ`). There are
`q₀` on the past circle `circS false` and `q₁` on the future circle `circS true` with
`LeafClosure … p q₀ q₁`; `q₀ = x̄` iff the leaf is exceptional in the past, and otherwise `q₀` is a
regular photon of `∂ℍ²₋`; `q₁ = ȳ` iff the leaf is exceptional in the future, and otherwise `q₁` is a
regular photon of `∂ℍ²₊`. The two exceptions are independent clauses: a leaf exceptional on both sides
is covered. -/
theorem leaf_closure (S : Single D hζ l Φ) (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l}
    (hp : p ∈ region hζ l) :
    ∃ q₀ q₁ : CSpace D hζ, LeafClosure (Surf hζ l) (CSurf D hζ) Φ (circS D hζ) p q₀ q₁ ∧
      (q₀ = D.xBar hζ hsTorusX_baseU ↔ PastExceptional hζ l p) ∧
      (¬ PastExceptional hζ l p → q₀ ∈ Φ '' (Surf hζ l).regPiece .bdMinus) ∧
      (q₁ = D.yBar hζ hsTorusX_baseU ↔ FutExceptional hζ l p) ∧
      (¬ FutExceptional hζ l p → q₁ ∈ Φ '' (Surf hζ l).regPiece .bdPlus) := by
  haveI := S.t2Space
  have hR := isRegIso S.isCopyIso
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_conj hζ hl
  obtain ⟨hsub, hord, hinj, hK⟩ := leaf_order hζ hφm hφ hp
  obtain ⟨q₀, hq₀, ht₀, hx, hx'⟩ := past_tail S hl hφc hφm hφ hp
  obtain ⟨q₁, hq₁, ht₁, hy, hy'⟩ := future_tail S hl hφc hφm hφ hp
  have hZL : ∀ b, Disjoint (circS D hζ b) (Φ '' (Surf hζ l).isoFolLeaf 1 p) := fun b =>
    (disjoint_circS_region S b).mono_right (image_mono hsub)
  have hleaf : Φ '' (Surf hζ l).isoFolLeaf 1 p = (CSurf D hζ).isoFolLeaf 1 (Φ p) :=
    PosposClosedLeaves.image_isoFolLeaf_of_target_regular hR.isIso (one_pow 2) hR.source_eq
      hR.target_eq p
  have hn₀ := Set.disjoint_left.1 (hZL _) hq₀
  have hn₁ := Set.disjoint_left.1 (hZL _) hq₁
  obtain ⟨e, g, hec, he0, he1, heg, hgL, hgo⟩ := exists_arc
    (fun x hx => (continuousAt_psi hζ hφc hφ (hsub hx)).continuousWithinAt) hinj
    ⟨p, mem_leaf_self hζ hp⟩ hK hR.isOpenEmbedding.continuous ht₀ ht₁ hn₀ hn₁
  have hg : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ (Surf hζ l).isoFolLeaf 1 p := fun t ht => by
    rw [← hgL]; exact ⟨t, ht, rfl⟩
  have hne : q₀ ≠ q₁ := fun h => Set.disjoint_left.1 S.disjoint.1 hq₀ (h ▸ hq₁)
  have harc : LeafArc (CSurf D hζ) (Φ p) q₀ q₁ e := by
    have hI : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
      rcases ht.1.lt_or_eq with h | h
      · rcases ht.2.lt_or_eq with h' | h'
        · exact Or.inr (Or.inr ⟨h, h'⟩)
        · exact Or.inr (Or.inl h')
      · exact Or.inl h.symm
    have hin : ∀ t ∈ Ioo (0 : ℝ) 1, e t ∈ Φ '' (Surf hζ l).isoFolLeaf 1 p := fun t ht => by
      rw [heg t ht]; exact ⟨_, hg t ht, rfl⟩
    refine ⟨hec.continuousOn, fun s hs t ht hst => ?_, he0, he1, ?_, fun s hs t ht => ?_⟩
    · rcases hI s hs with rfl | rfl | hs' <;> rcases hI t ht with rfl | rfl | ht'
      · rfl
      · rw [he0, he1] at hst; exact absurd hst hne
      · rw [he0] at hst; exact absurd (hst ▸ hin t ht') hn₀
      · rw [he0, he1] at hst; exact absurd hst.symm hne
      · rfl
      · rw [he1] at hst; exact absurd (hst ▸ hin t ht') hn₁
      · rw [he0] at hst; exact absurd (hst ▸ hin s hs') hn₀
      · rw [he1] at hst; exact absurd (hst ▸ hin s hs') hn₁
      · rw [heg s hs', heg t ht'] at hst
        have h := hR.injective hst
        exact le_antisymm ((hgo s hs' t ht').1 (by rw [h])) ((hgo t ht' s hs').1 (by rw [h]))
    · rw [← hleaf, ← hgL, image_image]
      exact image_congr heg
    · rw [heg s hs, heg t ht, rel_image_iff S hl hsub (hg s hs) (hg t ht),
        hord _ (hg s hs) _ (hg t ht), hgo s hs t ht]
  exact ⟨q₀, q₁, harc.leafClosure hR.isOpenEmbedding hleaf S.disjoint.1 hZL hq₀ hq₁, hx, hx', hy, hy'⟩

/-- **The ends are the limits of the rays of the strict files**: with `q₀`, `q₁` as in `LeafClosure`, a
photon of `regPiece .bdMinus` from which a past ray comes to `p` (`GX.PosposLeafEvery.ComesFrom`) is
`q₀`, and a photon of `regPiece .bdPlus` to which a future ray runs is `q₁`. -/
theorem ends_eq (S : Single D hζ l Φ) (hl : l < -Real.tanh (ζ / 4)) {p : Sp hζ l}
    (hp : p ∈ region hζ l) {q₀ q₁ : CSpace D hζ}
    (h : LeafClosure (Surf hζ l) (CSurf D hζ) Φ (circS D hζ) p q₀ q₁) :
    (∀ q ∈ (Surf hζ l).regPiece .bdMinus,
      ComesFrom hζ hsTorusX_baseU (parab_smul_baseU l) p q → Φ q = q₀) ∧
    ∀ q ∈ (Surf hζ l).regPiece .bdPlus,
      RunsTo hζ hsTorusX_baseU (parab_smul_baseU l) p q → Φ q = q₁ := by
  have hR := isRegIso S.isCopyIso
  have hpL := mem_leaf_self hζ hp
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_conj hζ hl
  obtain ⟨hsub, -⟩ := leaf_order hζ hφm hφ hp
  have key : ∀ (b : Bool) (q : Sp hζ l), q ∈ (Surf hζ l).regPiece (bdPiece b) →
      q ∈ closure ((Surf hζ l).isoFolLeaf 1 p) → Φ q ∈ circS D hζ b ∧ (Φ q = q₀ ∨ Φ q = q₁) := by
    intro b q hq hcl
    have h1 : Φ q ∈ closure (Φ '' (Surf hζ l).isoFolLeaf 1 p) :=
      image_closure_subset_closure_image hR.isOpenEmbedding.continuous ⟨q, hcl, rfl⟩
    have h2 : Φ q ∈ circS D hζ b := S.end_mem_circS b (by rw [hR.regPiece_eq]; exact ⟨q, hq, rfl⟩)
      (closure_mono (image_mono hsub) h1)
    refine ⟨h2, ?_⟩
    rw [h.closure_eq] at h1
    exact h1.resolve_left fun h3 =>
      Set.disjoint_left.1 (disjoint_circS_region S b) h2 (image_mono hsub h3)
  constructor
  · rintro q hq ⟨c, a, b, hc, hT⟩
    obtain ⟨h1, h2⟩ := key false q hq (mem_closure_of_tendsto hT (by
      filter_upwards [Ioc_mem_nhdsGT hc.lt] with t ht using
        mem_leaf_of_rel hζ hpL (Or.inr (hc.rel t ht))))
    exact h2.resolve_right fun h3 => Set.disjoint_left.1 S.disjoint.1 h1 (h3 ▸ h.future_mem)
  · rintro q hq ⟨c, a, b, hc, hT⟩
    obtain ⟨h1, h2⟩ := key true q hq (mem_closure_of_tendsto hT (by
      filter_upwards [Ico_mem_nhdsLT hc.lt] with t ht using
        mem_leaf_of_rel hζ hpL (Or.inl (hc.rel t ht))))
    exact h2.resolve_left fun h3 => Set.disjoint_left.1 S.disjoint.1 (h3 ▸ h.past_mem) h1

end Completed

/-! ## 6. A leaf exceptional on both sides -/

section Both

variable {ζ : ℝ}

/-- `λ = −coth(ζ/2)`. -/
def lamBoth (ζ : ℝ) : ℝ := -(Real.cosh (ζ / 2) / Real.sinh (ζ / 2))

/-- `−coth(ζ/2) < −tanh(ζ/4)`: this `λ` is in the range of the theorems. -/
theorem lamBoth_lt (hζ : 0 < ζ) : lamBoth ζ < -Real.tanh (ζ / 4) := by
  have h1 : 0 < Real.sinh (ζ / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h2 : 1 < Real.cosh (ζ / 2) / Real.sinh (ζ / 2) :=
    (one_lt_div h1).2 (Real.sinh_lt_cosh _)
  have h3 : Real.tanh (ζ / 4) < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos _)]
    exact Real.sinh_lt_cosh _
  rw [lamBoth]; linarith

/-- In the frame of `GX.Pospos`: `R_{coth(ζ/2)} • 1 = e^ζ`. -/
theorem R_smul_pt_one (hζ : 0 < ζ) :
    Pospos.R ζ 1 (-lamBoth ζ) • Pospos.pt 1 = Pospos.pt (Real.exp ζ) := by
  rw [Pospos.pt, Pospos.pt, RP1.sl_smul_mk _ (Pospos.pt_vec_ne_zero _),
    Pospos.mk_eq_mk_iff_cross (slLin_ne_zero _ (Pospos.pt_vec_ne_zero _))
      (Pospos.pt_vec_ne_zero _), Pospos.slLin_R]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, mul_one, one_pow]
  have hAB := Pospos.exp_half_mul ζ
  have hs : 0 < Real.sinh (ζ / 2) := Real.sinh_pos_iff.2 (by linarith)
  have hl : -lamBoth ζ * (Real.exp (ζ / 2) - Real.exp (-(ζ / 2))) =
      Real.exp (ζ / 2) + Real.exp (-(ζ / 2)) := by
    have h1 : Real.exp (ζ / 2) - Real.exp (-(ζ / 2)) = 2 * Real.sinh (ζ / 2) := by
      rw [Real.sinh_eq]; ring
    have h2 : Real.exp (ζ / 2) + Real.exp (-(ζ / 2)) = 2 * Real.cosh (ζ / 2) := by
      rw [Real.cosh_eq]; ring
    rw [h1, h2, lamBoth]
    field_simp
  rw [Pospos.exp_eq_sq ζ]
  linear_combination (Real.exp (ζ / 2) ^ 2 - 1) * hl + Real.exp (ζ / 2) * hAB

/-- **`P_λ B_ζ⁻¹ u₀ = B_ζ u₀` for `λ = −coth(ζ/2)`.** -/
theorem parab_lamBoth (hζ : 0 < ζ) :
    PosposGlue.parab (lamBoth ζ) • (HS.boost (1 : Fin 2) ζ)⁻¹ • baseU =
      HS.boost (1 : Fin 2) ζ • baseU := by
  apply rp1ToBdPlus.symm.injective
  apply smul_left_cancel frameC
  have h1 := frameC_smul_boost_baseU (-ζ)
  rw [neg_neg, ← boost_inv] at h1
  have h2 : (Pospos.R ζ 1 (-lamBoth ζ))⁻¹ • Pospos.pt (Real.exp ζ) = Pospos.pt 1 := by
    rw [inv_smul_eq_iff, R_smul_pt_one hζ]
  rw [frameC_smul_boost_baseU, PosposGlue.parab]
  conv_lhs => rw [← Homeomorph.apply_symm_apply rp1ToBdPlus ((HS.boost (1 : Fin 2) ζ)⁻¹ • baseU)]
  rw [spinLorentz_smul_bdPlus, Homeomorph.symm_apply_apply, ← mul_smul,
    PosposSurvival.frameC_mul_slUpper ζ, mul_smul, h1, mul_smul, h2, PosposSurvival.S_smul_pt,
    mul_one]

/-- **At `λ = −coth(ζ/2)` one leaf is exceptional on both sides**: the one through the point `ℓpt w` of
the cut leaf, `w = B_ζ⁻¹ u₀ = P_λ⁻¹ B_ζ u₀`. -/
theorem exists_both_exceptional (hζ : 0 < ζ) :
    ∃ hw : (HS.boost (1 : Fin 2) ζ)⁻¹ • baseU ≠ baseU,
      cutPt hζ (lamBoth ζ) _ hw ∈ region hζ (lamBoth ζ) ∧
      PastExceptional hζ (lamBoth ζ) (cutPt hζ (lamBoth ζ) _ hw) ∧
      FutExceptional hζ (lamBoth ζ) (cutPt hζ (lamBoth ζ) _ hw) := by
  obtain ⟨-, hw, h, -⟩ := exists_exceptional hζ (lamBoth_lt hζ)
  exact ⟨hw, mem_region_cutPt hζ hw, h, _, hw, parab_lamBoth hζ,
    Or.inl (cutLeaf_rel_refl hζ hsTorusX_baseU (parab_smul_baseU _) hw)⟩

end Both

/-! ## 7. Assembly and instances -/

section Assembly

/-- What is said of the leaf of `p`, on one completed surface: `LeafClosure` for `q₀`, `q₁`, with
`q₀ = x̄` iff the leaf is exceptional in the past, `q₁ = ȳ` iff it is exceptional in the future, and
`q₀`, `q₁` regular photons otherwise. -/
def ClosesUp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (D : CutChart C baseU) {ζ : ℝ}
    (hζ : 0 < ζ) {l : ℝ} (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)) (p : Sp hζ l) : Prop :=
  ∃ q₀ q₁ : CSpace D hζ, LeafClosure (Surf hζ l) (CSurf D hζ) Φ (circS D hζ) p q₀ q₁ ∧
    (q₀ = D.xBar hζ hsTorusX_baseU ↔ PastExceptional hζ l p) ∧
    (¬ PastExceptional hζ l p → q₀ ∈ Φ '' (Surf hζ l).regPiece .bdMinus) ∧
    (q₁ = D.yBar hζ hsTorusX_baseU ↔ FutExceptional hζ l p) ∧
    (¬ FutExceptional hζ l p → q₁ ∈ Φ '' (Surf hζ l).regPiece .bdPlus)

/-- **T-bbs-pospos-leaf-closure**: for every `ζ > 0` and `λ < −tanh(ζ/4)`, on one completed surface
(`Single D hζ λ Φ`: the same `D` and `Φ` for every clause and every leaf), the leaf of `𝓕₂` through every
point of the surgered region, with its two ends, is a closed arc from the past circle to the future
one. -/
theorem pospos_leaf_closure {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp hζ l) (CSpace D hζ)), C.pt = xPt ∧ Single D hζ l Φ ∧
        ∀ p ∈ region hζ l, ClosesUp D hζ Φ p := by
  have hl0 : l ≠ 0 := by
    have := Pospos.tanh_quarter_pos hζ
    intro h; rw [h] at hl; linarith
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, Φ, S, -⟩ := pospos_single_assembly hζ hl0
  exact ⟨L, inferInstance, _, D, Φ, rfl, S, fun p hp => leaf_closure S hl hp⟩

/-- **A leaf exceptional on both sides**, `λ = −coth(ζ/2)`, every `ζ > 0`: on the completed surface its
closure adds exactly the two singular points `x̄` and `ȳ`; on the surgered surface, before completion, it
is a closed set. -/
theorem both_closure {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp hζ (lamBoth ζ)) (CSpace D hζ)), Single D hζ (lamBoth ζ) Φ ∧
        ∃ p ∈ region hζ (lamBoth ζ), PastExceptional hζ (lamBoth ζ) p ∧
          FutExceptional hζ (lamBoth ζ) p ∧
          LeafClosure (Surf hζ (lamBoth ζ)) (CSurf D hζ) Φ (circS D hζ) p
            (D.xBar hζ hsTorusX_baseU) (D.yBar hζ hsTorusX_baseU) ∧
          IsClosed ((Surf hζ (lamBoth ζ)).isoFolLeaf 1 p) := by
  obtain ⟨L, _, C, D, Φ, -, S, h⟩ := pospos_leaf_closure hζ (lamBoth_lt hζ)
  obtain ⟨hw, hp, h1, h2⟩ := exists_both_exceptional hζ
  obtain ⟨q₀, q₁, hc, hx, -, hy, -⟩ := h _ hp
  obtain rfl := hx.2 h1
  obtain rfl := hy.2 h2
  refine ⟨L, inferInstance, C, D, Φ, S, _, hp, h1, h2, hc, ?_⟩
  have he : (Φ : _ → _) ⁻¹' {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} = ∅ := by
    refine eq_empty_of_forall_notMem fun m hm => ?_
    have : Φ m ∈ Φ.target := Φ.map_source ((isRegIso S.isCopyIso).mem_source m)
    rw [S.isCopyIso.target_eq] at this
    exact this hm
  have := hc.closure_surgered
  rw [he, union_empty] at this
  exact closure_eq_iff_isClosed.1 this

/-- **Instance** `ζ = 1`, `λ = −1`, on one completed surface.
* The leaf of `GX.PosposLeafEvery.leaf_every_one_instance`, through the class `p` of the point of `dS²`
  with moving label `B_{1/2} u₀` and fixed label `[3 : 1]`: exceptional on neither side, its two ends are the
  regular photons `Φ (ι₁ (π (−B₁ [3 : −1])))` and `Φ (ι₁ (π [3 : 1]))`.
* The leaf through `ℓpt (P_λ⁻¹ B₁ u₀)`: its future end is `ȳ`.
* The leaf through `ℓpt (B₁⁻¹ u₀)`: its past end is `x̄`. -/
theorem leaf_closure_one_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp one_pos (-1)) (CSpace D one_pos)), Single D one_pos (-1) Φ ∧
      (∃ (h : InBand 1 baseU (pairPt mHalf bEnd mHalf_ne_bEnd : HS 2))
        (h₁ : InBand 1 baseU (-((HS.boost (1 : Fin 2) 1 • rp1ToBdPlus (RP1.mk ⟨3, -1⟩) :
          HS.piece 2 .bdPlus) : HS 2)))
        (h₂ : InBand 1 baseU (bEnd : HS 2)),
        let m := fun {σ : HS 2} (h : InBand 1 baseU σ) =>
          bandMap one_pos hsTorusX_baseU (parab_smul_baseU (-1)) (bandPt h)
        m h ∈ region one_pos (-1) ∧ ¬ PastExceptional one_pos (-1) (m h) ∧
          ¬ FutExceptional one_pos (-1) (m h) ∧
          LeafClosure (Surf one_pos (-1)) (CSurf D one_pos) Φ (circS D one_pos) (m h) (Φ (m h₁))
            (Φ (m h₂))) ∧
      (∃ hw : (PosposGlue.parab (-1))⁻¹ • HS.boost (1 : Fin 2) 1 • baseU ≠ baseU,
        cutPt one_pos (-1) _ hw ∈ region one_pos (-1) ∧ ∃ q₀,
          LeafClosure (Surf one_pos (-1)) (CSurf D one_pos) Φ (circS D one_pos)
            (cutPt one_pos (-1) _ hw) q₀ (D.yBar one_pos hsTorusX_baseU)) ∧
      ∃ hw : (HS.boost (1 : Fin 2) 1)⁻¹ • baseU ≠ baseU,
        cutPt one_pos (-1) _ hw ∈ region one_pos (-1) ∧ ∃ q₁,
          LeafClosure (Surf one_pos (-1)) (CSurf D one_pos) Φ (circS D one_pos)
            (cutPt one_pos (-1) _ hw) (D.xBar one_pos hsTorusX_baseU) q₁ := by
  obtain ⟨hl, h, h₁, h₂, hp, -, -, -, r1, r2, r3, r4, n1, n2⟩ := leaf_every_one_instance
  obtain ⟨L, _, cs, hcs, hL, -, -, -, -, -, -, -, -, D, Φ, S, -⟩ :=
    pospos_single_assembly one_pos (by norm_num : (-1 : ℝ) ≠ 0)
  obtain ⟨⟨hw, e1, -⟩, hw', e2, -⟩ := exists_exceptional one_pos hl
  refine ⟨L, inferInstance, _, D, Φ, S, ⟨h, h₁, h₂, hp, n1, n2, ?_⟩,
    ⟨hw, mem_region_cutPt one_pos hw, ?_⟩, hw', mem_region_cutPt one_pos hw', ?_⟩
  · obtain ⟨q₀, q₁, hc, -⟩ := leaf_closure S hl hp
    obtain ⟨k1, k2⟩ := ends_eq S hl hp hc
    obtain rfl := k1 _ r1 r2
    obtain rfl := k2 _ r3 r4
    exact hc
  · obtain ⟨q₀, q₁, hc, -, -, hy, -⟩ := leaf_closure S hl (mem_region_cutPt one_pos hw)
    obtain rfl := hy.2 e1
    exact ⟨q₀, hc⟩
  · obtain ⟨q₀, q₁, hc, hx, -⟩ := leaf_closure S hl (mem_region_cutPt one_pos hw')
    obtain rfl := hx.2 e2
    exact ⟨q₁, hc⟩

/-- **Instance** `ζ = 1`, `λ = −coth(1/2)`, of `both_closure`: a leaf whose two ends are `x̄` and `ȳ`. -/
theorem both_closure_one_instance :
    lamBoth 1 < -Real.tanh (1 / 4) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Sp one_pos (lamBoth 1)) (CSpace D one_pos)),
        Single D one_pos (lamBoth 1) Φ ∧ ∃ p ∈ region one_pos (lamBoth 1),
          LeafClosure (Surf one_pos (lamBoth 1)) (CSurf D one_pos) Φ (circS D one_pos) p
            (D.xBar one_pos hsTorusX_baseU) (D.yBar one_pos hsTorusX_baseU) := by
  obtain ⟨L, _, C, D, Φ, S, p, hp, -, -, h, -⟩ := both_closure one_pos
  exact ⟨lamBoth_lt one_pos, L, inferInstance, C, D, Φ, S, p, hp, h⟩

end Assembly

/-! ## 8. At every photon `u` and every parabolic `P` fixing it -/

section General

open GX.PosposNormalisation

variable {u : HS.piece 2 .bdPlus} {P : Causal.Flat.lorentz 2} {ζ : ℝ}

/-- **The same at any `(u, P)`**: `u` a photon of `∂ℍ²₊` with `X(u) > 0`, `P` a parabolic fixing it,
`λ = GX.PosposNormalisation.lam u P < −tanh(ζ/4)`, `GX.PosposLeafCover.dsBand hζ hu hP` the surgered
de Sitter region. The completed surface is the one built at `baseU`, as in
`GX.PosposNormalisation.JoinsOnCompletion`; `Φ` reads `ι₁ m ↦ ι₁ (β_{−a} m)`, `a = F(u)/2`, on the torus
piece. -/
theorem dsBand_leaf_closure (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) (hl : lam u P < -Real.tanh (ζ / 4)) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Φ : OpenPartialHomeomorph (Space hζ hu hP) (CSpace D hζ)),
      C.pt = xPt ∧ C.HasType (.lightlike false true 2) ∧
      IsSingularHSSurface (CSpace D hζ) (CSurf D hζ) ∧
      (CSurf D hζ).sing = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
      Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
      (surgered hζ hu hP).IsIso (CSurf D hζ) Φ ∧
      (∀ (m : M₁ (ζ := ζ) hζ hu),
        ∃ h : boTor (-(hsTorusF (u : HS 2) / 2)) (m : Tor ζ) ∉ K ζ baseU,
          Φ (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m) = c₁ D hζ ⟨_, h⟩) ∧
      frontier (Φ '' dsBand hζ hu hP) = circS D hζ false ∪ circS D hζ true ∧
      ∀ p ∈ dsBand hζ hu hP, ∃ q₀ q₁ : CSpace D hζ,
        LeafClosure (surgered hζ hu hP) (CSurf D hζ) Φ (circS D hζ) p q₀ q₁ ∧
        (q₀ = D.xBar hζ hsTorusX_baseU ↔ PastExceptionalAt hζ hu hP p) ∧
        (¬ PastExceptionalAt hζ hu hP p → q₀ ∈ (CSurf D hζ).regPiece .bdMinus) ∧
        (q₁ = D.yBar hζ hsTorusX_baseU ↔ FutExceptionalAt hζ hu hP p) ∧
        (¬ FutExceptionalAt hζ hu hP p → q₁ ∈ (CSurf D hζ).regPiece .bdPlus) := by
  obtain ⟨L, _, C, D, Φ, hpt, S, h⟩ := pospos_leaf_closure hζ hl
  have hR := isRegIso S.isCopyIso
  have J := isConj_lam hu hP hpar
  have hl' : lam u P < 0 := by linarith [Pospos.tanh_quarter_pos hζ]
  set T := Theta hζ hu hP hpar with hT
  have hcoe : ((T.symm.toOpenPartialHomeomorph.trans Φ : OpenPartialHomeomorph _ _) :
      Space hζ hu hP → CSpace D hζ) = Φ ∘ T.symm := rfl
  refine ⟨L, inferInstance, C, D, T.symm.toOpenPartialHomeomorph.trans Φ, hpt,
    by have := S.hasType; rwa [decide_eq_true hl'] at this, S.isSingularHSSurface, S.sing_eq, ?_, ?_,
    (isIso_Theta hζ hu hP hpar).symm.trans S.isCopyIso.isIso, fun m => ?_, ?_, fun p hp => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, S.isCopyIso.source_eq, preimage_univ, inter_univ]; rfl
  · rw [OpenPartialHomeomorph.trans_target, ← S.isCopyIso.target_eq]
    exact inter_eq_left.2 fun _ _ => trivial
  · refine ⟨fun h => m.2 (J.symm.boTor_mem_K_iff.1 h), ?_⟩
    exact S.isCopyIso.map_i₁ (mMap J.symm hζ hu hsTorusX_baseU m)
  · rw [hcoe, ← Theta_image_region hζ hu hP hpar, image_image, ← S.frontier_region]
    congr 1
    exact image_congr fun x _ => congrArg Φ (T.symm_apply_apply x)
  · rw [← Theta_image_region hζ hu hP hpar] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q₀, q₁, hc, h1, h2, h3, h4⟩ := h p hp
    refine ⟨q₀, q₁, hc.transport T (Theta_spec hζ hu hP hpar).2.2.2.2.2.2.1, ?_⟩
    rw [pastExceptionalAt_iff, futExceptionalAt_iff, hR.regPiece_eq, hR.regPiece_eq]
    exact ⟨h1, h2, h3, h4⟩

/-- **Instance** of `dsBand_leaf_closure`: `ζ = 1`, `u = B_{1/2} baseU ≠ baseU`,
`P = B_{1/2} P_{−1} B_{1/2}⁻¹`, `λ = −1`. The hypotheses are met and `dsBand` is not empty. -/
theorem dsBand_leaf_closure_instance :
    uHalf ≠ baseU ∧ 0 < hsTorusX (uHalf : HS 2) ∧
      PSL2.IsParabolic (pslEquivLorentz.symm (PHalf (-1))) ∧
      lam uHalf (PHalf (-1)) < -Real.tanh (1 / 4) ∧
      (dsBand one_pos X_uHalf (PHalf_smul (-1))).Nonempty := by
  obtain ⟨h1, h2, -, h4, -, h6, -, -, -, -, p, hp, -⟩ := half_instance
  exact ⟨h1, h2, h4, h6, p, hp⟩

end General

end PosposLeafClosure

end GX
