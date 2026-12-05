import GX.BBS.HSLabelCausal
import GX.BBS.PosposConjugacy
import GX.BBS.HSPosposIso

/-!
# The surgered de Sitter region of the pospos surgery is causal for `λ < −tanh(ζ/4)`: an explicit time function `φ(ũ) − φ(ṽ)`

Research target `T-bbs-pospos-causal` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N58 § 2,
piece (iii) of T-bbs-pospos-surgery's (d)): the causality claim of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2168–2171), for the surgered surface of DEC-296
(`GX.PosposGlue.surgered` at `u₀ = [1 : 0]`, `P = PosposGlue.parab λ`). **No label is marked**:
`bbsrem:pospos` also claims the necessity of positivity in `bbsprop:hyphyp`, the CCCs of the
positive surgery and that every leaf of `𝓕₂` joins the two boundary components, none of which this
file proves. 0 `sorry`, standard axioms only.

> But if the surgery is performed in the negative way, with a sufficiently big parabolic element,
> the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new foliation
> $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter region,
> which is therefore causal. (l.2168–2171)

## Main declarations (namespace `GX.PosposCausal`)

* **Lifted labels** over the arc `I = {X > 0}`: `uL σ = arg(lab σ)/2π ∈ ]−1/4, 1/4[`
  (`GX.PosposCausal.uL_spec`, `bdPt (uL σ) = ι₁ σ`: `GX.PosposCausal.bdPt_uL`), the width
  `dL σ = arccos t / π ∈ ]0, 1[` (`σ = (t, x, y)`, `GX.PosposCausal.dL_mem`) and
  `vL = uL + dL`, the lift of `ι₋₁ σ` in `]uL σ, uL σ + 1[` (`GX.PosposCausal.bdPt_add_dL`,
  `GX.PosposCausal.bdPt_vL`), all continuous.
* **The local time function** `GX.PosposCausal.labTime f σ = f (uL σ) − f (vL σ)`: for `f`
  strictly increasing, non-decreasing along causal steps of `dS²` on a neighbourhood of each point
  of `dS² ∩ {X > 0}`, strictly between distinct points (`GX.PosposCausal.labTime_local`, from
  `GX.exists_dsLabel_lift_of_dsLe`, T-bbs-ds-label-causal).
* **The lifts and the conjugacy** (T-bbs-pospos-conjugacy): `B̃ = GX.PosposCausal.bL ζ` (the lift of
  `boostSL1 ζ` fixing `±1/4`, the ends of `I`), `P̃ = GX.PosposCausal.pL λ` (the lift of
  `slUpper (−2λ)` fixing `0 = ũ₀`). `P̃⁻¹ B̃ > id` iff `λ < −tanh(ζ/4)`
  (`GX.PosposCausal.forall_lt_H_iff`: conjugate by the lift `c` of `frameC` with `c 0 = ptLift 1`
  to the normalised lift of `Pospos.R ζ 1 (−λ)`, `frameC_mul_eq`, through the lift `s` of
  `B_ζ⁻¹ u₀` over `GX.PosposCausal.wPt ζ`); hence a continuous strictly increasing `φ` with
  `φ ∘ B̃ = φ ∘ P̃ + 1`, i.e. `φ ∘ G̃ = φ + 1` for `G̃ = B̃ P̃⁻¹` (`GX.PosposCausal.exists_conj`),
  and **sharply**: some map `φ` with that property exists iff `λ < −tanh(ζ/4)`
  (`GX.PosposCausal.exists_conj_iff`).
* **The region** `D′ = GX.PosposCausal.region`: `ι₂ (V)` and `ι₁ ∘ π` of the band `0 < F < 2ζ` of
  `dS² ∩ {X > 0}` (`GX.PosposCausal.bandDS`); open (`GX.PosposCausal.isOpen_region`), not empty
  (`GX.PosposCausal.region_nonempty`), and closed in the de Sitter part: with the untouched region
  `GX.PosposCausal.regionMinus` (`X < 0`, open and disjoint from it) it covers every point that a
  chart sends into `dS²` (`GX.PosposCausal.cover_region`, through the chart relations
  `GX.PosposCausal.chart_rel_torus`, `GX.PosposCausal.chart_rel_strip`).
* **The time function** `GX.PosposCausal.psi` (`Causal.Gluing.desc` of `labTime φ` on the band and
  `labTime (φ ∘ B̃)` on `V`; one function: `GX.PosposCausal.g₁_j₁_eq`, `+1` and `−1` cancel on
  `V₊`), a local time function on `D′` in a chart at every point (`GX.PosposCausal.psi_local`).
* **(Headline) No closed causal curve meets `D′`** for `λ < −tanh(ζ/4)`
  (`GX.PosposCausal.ccc_avoids_region`, by `GX.PosposCausal.ccc_avoids_of_localTime`, the argument of
  `not_hasCCC_of_timeFunctionOn` with a function on the surface); **`D′` is causal** in the sense of
  `bbsdef:Hcausal` read for the open sub-surface (`GX.PosposCausal.isCausal_region`).
* **The completed surface** (T-bbs-pospos-iso): the same for the image of `D′` in the compact
  completed surface of `GX.PosposIso.pospos_complete_iso` (`GX.PosposCausal.completed_ccc_avoids`),
  through `GX.PosposCausal.isClosedCausalCurve_symm_comp` (an HS-isomorphism pulls CCCs back) and
  `GX.PosposCausal.ccc_avoids_image`.
* **Instance** `GX.PosposCausal.causal_one_instance` (`ζ = 1`, `λ = −1`): the hypothesis holds, `φ`
  exists, `D′ ≠ ∅`, no CCC meets it, `D′` is causal; at `λ = 0` no conjugacy exists.

## Hypothesis checklist

| roadmap (T-bbs-pospos-causal) / N58 § 2 | here |
|---|---|
| `PosposGlue.surgered hζ hsTorusX_baseU (parab_smul_baseU λ)` | ✓ `GX.PosposCausal.Surf hζ λ` |
| `D′` = band `{F₀ < F < F₀ + 2ζ} ∩ W_I` under `ι₁`, `V ∩ dS²` over `W_I` under `ι₂` | ✓ `region` (`V ⊆ dS² ∩ {X > 0}`: `V_sub`) |
| `ũ ∈ ]U₀, U₁[` on the band, about `U₀` on `V`; `ṽ ∈ ]ũ, ũ + 1[` | ✓ one window `]−1/4, 1/4[` for both (`B̃` maps it into itself: `bL_mem_Win`); `ṽ = ũ + arccos t / π` |
| `ψ = φ(ũ) − φ(ṽ)` on the band, `φ(B̃ũ) − φ(B̃ṽ)` on `V`, one function by `φ ∘ G̃ = φ + 1` | ✓ `psi`, `g₁_j₁_eq` |
| strictly increasing along future causal steps in every chart | ✓ on a neighbourhood of each point, in a chart there (`psi_local`), in every chart along a curve (`forall_chart`) |
| `λ < −tanh(ζ/4)` | ✓ `hl`; sharp for the conjugacy (`exists_conj_iff`) |
| no `IsClosedCausalCurve` of `surgered` meets `D′` | ✓ `ccc_avoids_region` |
| `D′` open and closed in the de Sitter part | ✓ `isOpen_region`, `isOpen_regionMinus`, `disjoint_region`, `cover_region` |
| the same on the completed surface off `{x̄, ȳ}` | ✓ `completed_ccc_avoids` |
| contrast for `λ ≥ −tanh(ζ/4)`: a closed `1`-leaf in `D′` | ✗ not built; only that no conjugacy exists there (`exists_conj_iff`) |
| instance `ζ = 1`, `λ = −1` | ✓ `causal_one_instance` |

## SCOPE (disclosed)

* **(0) The region.** `region` is D′ as the roadmap block defines it (N58 § 2). It is shown clopen in
  the de Sitter part (`isOpen_region`, `isOpen_regionMinus`, `disjoint_region`, `cover_region`); that
  it lies in `dsPart` holds by construction but is not stated as a lemma, and its connectedness (so
  that it is a single element of `dsRegions`) is not proved: it is a union of components.

* **(a) The region only.** The claim is made for the surgered de Sitter component `D′` (N58 § 4):
  the other component (`regionMinus`) keeps its closed leaves, so the surgered surface as a whole is
  not claimed causal.
* **(b) Readings.** « Causal » for a region is `bbsdef:Hcausal` for the open sub-surface
  (`restrictTo`): no singular point (`surgered` is regular) and no CCC; the headline is stronger
  (no CCC of the whole surface passes through `D′`). Which sign of `λ` is the printed « negative
  way » (l.2168) is not decided: everything is stated in `λ`, for the regime `λ < −tanh(ζ/4)` of
  `PosposThreshold`/`HSPosposLeafReturn` SCOPE (b).
* **(c) Not here.** That every leaf of `𝓕₂` joins the two boundary components (a properness
  statement, N58 § 5); the closed `1`-leaf below the threshold; the necessity claim of
  `bbsprop:hyphyp`.
* **(d) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `Complex.continuousAt_arg`,
`Real.arccos_cos`, `isClopen_iff`, `OpenPartialHomeomorph.image_mem_nhds`; builds on the strict
`GX.BBS.HSLabelCausal` (and through it `GX.BBS.HSCausal`, `GX.BBS.HSPosposLeafReturn`,
`GX.BBS.HSPosposGlue`), `GX.BBS.PosposConjugacy` (and `GX.BBS.PosposThreshold`) and
`GX.BBS.HSPosposIso`; lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace PosposCausal

open PosposGlue PosposLeaf

/-! ## 1. A local time function on a region excludes closed causal curves meeting it -/

/-- **A local time function on an open region `D` excludes the closed causal curves meeting
`D`**, provided `D` is closed in the de Sitter part (a disjoint open `D'` covers the rest of it). -/
theorem ccc_avoids_of_localTime {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M)
    (D D' : Set M) (hD : IsOpen D) (hD' : IsOpen D') (hdisj : Disjoint D D')
    (hcov : ∀ e ∈ A.atlas, ∀ p ∈ e.source, e p ∈ HS.piece 2 .deSitter → p ∈ D ∪ D')
    (ψ : M → ℝ)
    (hloc : ∀ p ∈ D, ∃ e ∈ A.atlas, p ∈ e.source ∧ ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ x' ∈ N,
      x ∈ e.source → x' ∈ e.source → DSLe (e x) (e x') → ψ x ≤ ψ x' ∧ (ψ x = ψ x' → x = x'))
    (γ : ℝ → M) (hγ : A.IsClosedCausalCurve γ) (s : ℝ) : γ s ∉ D := by
  obtain ⟨⟨hγc, hγ⟩, hper, s₁, s₂, hne⟩ := hγ
  intro hs
  have hall : ∀ t, γ t ∈ D ∪ D' := fun t => by
    obtain ⟨e, he, ε, hε, h⟩ := hγ t
    have ht : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
    exact hcov e he _ (h t ht).1 ((h t ht).2 t ht le_rfl).1
  have hclopen : IsClopen (γ ⁻¹' D) := by
    refine ⟨?_, hD.preimage hγc⟩
    have he : γ ⁻¹' D = (γ ⁻¹' D')ᶜ := by
      ext t
      constructor
      · intro h h'
        exact Set.disjoint_left.1 hdisj h h'
      · intro h
        rcases hall t with h1 | h1
        · exact h1
        · exact absurd h1 h
    rw [he]
    exact (hD'.preimage hγc).isClosed_compl
  have hD_all : ∀ t, γ t ∈ D := fun t => by
    have h := (isClopen_iff.1 hclopen).resolve_left (Set.nonempty_iff_ne_empty.1 ⟨s, hs⟩)
    rw [Set.eq_univ_iff_forall] at h
    exact h t
  have hloc' : ∀ t, ∃ ε > 0, ∀ a ∈ Ioo (t - ε) (t + ε), ∀ b ∈ Ioo (t - ε) (t + ε), a ≤ b →
      ψ (γ a) ≤ ψ (γ b) ∧ (ψ (γ a) = ψ (γ b) → γ a = γ b) := by
    intro t
    obtain ⟨e, he, hte, N, hN, hNm⟩ := hloc _ (hD_all t)
    obtain ⟨ε, hε, h⟩ :=
      SingularHSStructure.IsFutureCausalCurve.forall_chart (A := A) ⟨hγc, hγ⟩ he hte
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hγc.continuousAt.preimage_mem_nhds hN)
    refine ⟨min ε δ, lt_min hε hδ, fun a ha b hb hab => ?_⟩
    have h1 := min_le_left ε δ
    have h2 := min_le_right ε δ
    have ha' : a ∈ Ioo (t - ε) (t + ε) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b ∈ Ioo (t - ε) (t + ε) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have haN : γ a ∈ N := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2])
    have hbN : γ b ∈ N := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2])
    exact hNm _ haN _ hbN (h a ha').1 (h b hb').1 ((h a ha').2 b hb' hab)
  choose ε hε hm using hloc'
  have hmon : Monotone (ψ ∘ γ) := monotone_of_local fun t =>
    ⟨ε t, hε t, fun a ha b hb hab => (hm t a ha b hb hab).1⟩
  have hconst : ∀ t, ψ (γ t) = ψ (γ 0) := by
    have hp : Function.Periodic (ψ ∘ γ) 1 := fun t => by
      show ψ (γ (t + 1)) = ψ (γ t); rw [hper t]
    intro t
    have h1 : ψ (γ (t - ⌊t⌋)) = ψ (γ t) := by
      have := hp.sub_int_mul_eq ⌊t⌋ (x := t)
      simpa using this
    have h0 : ψ (γ 0) ≤ ψ (γ (t - ⌊t⌋)) := hmon (by linarith [Int.floor_le t])
    have h2 : ψ (γ (t - ⌊t⌋)) ≤ ψ (γ 1) := hmon (by linarith [Int.lt_floor_add_one t])
    have h3 : ψ (γ 1) = ψ (γ 0) := by
      have := hp 0; simpa using this
    linarith
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun t => ?_
    have ht : t ∈ Ioo (t - ε t) (t + ε t) := ⟨by linarith [hε t], by linarith [hε t]⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with a ha
    rcases le_total a t with h | h
    · exact (hm t a ha t ht h).2 (by rw [hconst a, hconst t])
    · exact ((hm t t ht a ha h).2 (by rw [hconst a, hconst t])).symm
  exact hne (hlc.apply_eq_of_preconnectedSpace s₁ s₂)

/-- **A local time function read through a local model.** -/
theorem localTime_of_model {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph Y M) (r : Y → HS 2) (hr : Continuous r)
    (hrinj : Function.Injective r) {y₀ : Y} (hy₀ : y₀ ∈ φ.source)
    (e : OpenPartialHomeomorph M (HS 2)) (g : Causal.Flat.lorentz 2)
    (hg : ∀ᶠ y in 𝓝 y₀, e (φ y) = g • r y) (ψ : M → ℝ) (Ψ : HS 2 → ℝ)
    (hψ : ∀ᶠ y in 𝓝 y₀, ψ (φ y) = Ψ (r y))
    (hΨ : ∃ N ∈ 𝓝 (r y₀), ∀ σ ∈ N, ∀ τ ∈ N, DSLe σ τ → Ψ σ ≤ Ψ τ ∧ (Ψ σ = Ψ τ → σ = τ)) :
    ∃ N ∈ 𝓝 (φ y₀), ∀ x ∈ N, ∀ x' ∈ N, x ∈ e.source → x' ∈ e.source →
      DSLe (e x) (e x') → ψ x ≤ ψ x' ∧ (ψ x = ψ x' → x = x') := by
  obtain ⟨N₀, hN₀, hΨN⟩ := hΨ
  have hS : ∀ᶠ y in 𝓝 y₀, y ∈ φ.source ∧ e (φ y) = g • r y ∧ ψ (φ y) = Ψ (r y) ∧ r y ∈ N₀ :=
    Filter.Eventually.and (φ.open_source.mem_nhds hy₀) (hg.and (hψ.and (hr.continuousAt.preimage_mem_nhds hN₀)))
  refine ⟨φ '' {y | y ∈ φ.source ∧ e (φ y) = g • r y ∧ ψ (φ y) = Ψ (r y) ∧ r y ∈ N₀},
    φ.image_mem_nhds hy₀ hS, ?_⟩
  rintro _ ⟨y, ⟨-, hy1, hy2, hy3⟩, rfl⟩ _ ⟨y', ⟨-, hy1', hy2', hy3'⟩, rfl⟩ - - hd
  rw [hy1, hy1', dsLe_smul_iff] at hd
  obtain ⟨h1, h2⟩ := hΨN _ hy3 _ hy3' hd
  rw [hy2, hy2']
  exact ⟨h1, fun h => by rw [hrinj (h2 h)]⟩

/-! ## 2. Lifted labels over the arc `I` -/

/-- **The lifted `1`-label** of a point over the arc `I = {X > 0}`: the angle in the window
`]−1/4, 1/4[` of its label in `ℝP¹`. -/
def uL (σ : HS 2) : ℝ := Complex.arg (lab σ : ℂ) / (2 * Real.pi)

/-- **The lifted width** `arccos t / π ∈ ]0, 1[` of a point `σ = (t, x, y)` of `dS²`: the
distance from the lifted `1`-label to the lifted `−1`-label. -/
def dL (σ : HS 2) : ℝ := Real.arccos ((σ : 𝕄).1) / Real.pi

/-- **The lifted `−1`-label**, `uL + dL`. -/
def vL (σ : HS 2) : ℝ := uL σ + dL σ

theorem uL_spec {σ : HS 2} (hσ : σ ∈ HS.closedDS) (hX : 0 < hsTorusX σ) :
    uL σ ∈ Win ∧ RP1.proj (uL σ) = lab σ := by
  have hre : 0 < (lab σ : ℂ).re := by rw [← hsTorusX_eq_lab hσ]; exact hX
  have hp := Real.pi_pos
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [uL, lt_div_iff₀ (by positivity)]; nlinarith [ha.1]
  · rw [uL, div_lt_iff₀ (by positivity)]; nlinarith [ha.2]
  · rw [uL, RP1.proj, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), Circle.exp_arg]

theorem bdPt_uL {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    bdPt (uL σ) = dsLabel 1 (one_pow 2) ⟨σ, hσ⟩ := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  rw [bdPt, (uL_spec hc hX).2, rp1ToBdPlus_lab hc]
  rfl

theorem dL_eq {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {a b : ℝ}
    (ha : dsLabel 1 (one_pow 2) ⟨σ, hσ⟩ = bdPt a) (hb : dsLabel (-1) neg_one_sq ⟨σ, hσ⟩ = bdPt b)
    (hab : a < b) (hba : b < a + 1) : dL σ = b - a := by
  obtain ⟨-, -, ht⟩ := coords_of_dsLabel_eq_bdPt (σ := ⟨σ, hσ⟩) ha hb hab hba
  have ht' : (σ : 𝕄).1 = Real.cos (Real.pi * (b - a)) := ht
  have hp := Real.pi_pos
  rw [dL, ht', Real.arccos_cos (by nlinarith) (by nlinarith)]
  field_simp

theorem dL_mem {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) : dL σ ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨a, b, hab, hba, ha, hb⟩ := exists_dsLabel_lift ⟨σ, hσ⟩
  rw [dL_eq hσ ha hb hab hba]
  exact ⟨by linarith, by linarith⟩

theorem bdPt_add_dL {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {a : ℝ}
    (ha : dsLabel 1 (one_pow 2) ⟨σ, hσ⟩ = bdPt a) :
    dsLabel (-1) neg_one_sq ⟨σ, hσ⟩ = bdPt (a + dL σ) := by
  obtain ⟨a₀, b₀, hab, hba, ha₀, hb₀⟩ := exists_dsLabel_lift ⟨σ, hσ⟩
  rw [dL_eq hσ ha₀ hb₀ hab hba, hb₀]
  obtain ⟨n, hn⟩ := bdPt_eq_bdPt_iff.1 (ha.symm.trans ha₀)
  exact bdPt_eq_bdPt_iff.2 ⟨-n, by rw [hn]; push_cast; ring⟩

theorem bdPt_vL {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    bdPt (vL σ) = dsLabel (-1) neg_one_sq ⟨σ, hσ⟩ :=
  (bdPt_add_dL hσ (bdPt_uL hσ hX).symm).symm

theorem continuousAt_uL {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    ContinuousAt uL σ := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  have hon : ContinuousOn lab HS.closedDS := by
    rw [continuousOn_iff_continuous_restrict]
    have : HS.closedDS.restrict lab = fun x : HS.closedDS => rp1ToBdPlus.symm (iota 1 (one_pow 2) x) := by
      funext x
      simp only [Set.restrict, lab, dif_pos x.2]
    rw [this]
    exact rp1ToBdPlus.symm.continuous.comp (continuous_iota _)
  have hlab : ContinuousAt lab σ :=
    hon.continuousAt (Filter.mem_of_superset (HS.isOpen_deSitter.mem_nhds hσ)
      fun _ h => mem_closedDS_of_mem_deSitter h)
  have hre : 0 < (lab σ : ℂ).re := by rw [← hsTorusX_eq_lab hc]; exact hX
  have harg : ContinuousAt Complex.arg (lab σ : ℂ) :=
    Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl hre))
  have hc' : ContinuousAt (fun τ : HS 2 => ((lab τ : RP1) : ℂ)) σ :=
    ContinuousAt.comp (g := fun z : RP1 => (z : ℂ)) RP1.continuous_coe.continuousAt hlab
  exact (ContinuousAt.comp (x := σ) (f := fun τ : HS 2 => ((lab τ : RP1) : ℂ)) harg hc').div_const _

theorem continuous_dL : Continuous dL := by
  exact (Real.continuous_arccos.comp (continuous_fst.comp continuous_subtype_val)).div_const _

/-- **The time function of the lifted labels**: `f (uL σ) − f (vL σ)`. -/
def labTime (f : ℝ → ℝ) (σ : HS 2) : ℝ := f (uL σ) - f (vL σ)

/-- **It is a local time function on `dS² ∩ {X > 0}`** for every strictly increasing `f`: along a
causal step the lifted `1`-label moves forward and the lifted `−1`-label backward
(`GX.exists_dsLabel_lift_of_dsLe`), on a neighbourhood small enough that the lifts follow. -/
theorem labTime_local {f : ℝ → ℝ} (hf : StrictMono f) {σ₀ : HS 2}
    (hσ₀ : σ₀ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ₀) :
    ∃ N ∈ 𝓝 σ₀, ∀ σ ∈ N, ∀ τ ∈ N, DSLe σ τ →
      labTime f σ ≤ labTime f τ ∧ (labTime f σ = labTime f τ → σ = τ) := by
  have hO : IsOpen {σ : HS 2 | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} :=
    HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)
  obtain ⟨hd0, hd1⟩ := dL_mem hσ₀
  set η := (1 - dL σ₀) / 2 with hη
  have hη0 : 0 < η := by linarith
  have hU := (continuousAt_uL hσ₀ hX).preimage_mem_nhds
    (Ioo_mem_nhds (show uL σ₀ - η / 2 < uL σ₀ by linarith) (show uL σ₀ < uL σ₀ + η / 2 by linarith))
  have hD := continuous_dL.continuousAt.preimage_mem_nhds (x := σ₀)
    (Ioo_mem_nhds (show dL σ₀ - η / 2 < dL σ₀ by linarith) (show dL σ₀ < dL σ₀ + η / 2 by linarith))
  refine ⟨_, inter_mem (inter_mem (hO.mem_nhds ⟨hσ₀, hX⟩) hU) hD, ?_⟩
  rintro σ ⟨⟨⟨hσ, hXσ⟩, hu1, hu2⟩, hd1', hd2'⟩ τ ⟨⟨⟨hτ, hXτ⟩, hv1, hv2⟩, he1, he2⟩ hst
  have ha := bdPt_uL hσ hXσ
  have hb := bdPt_vL hσ hXσ
  obtain ⟨dσ0, dσ1⟩ := dL_mem hσ
  obtain ⟨dτ0, dτ1⟩ := dL_mem hτ
  have hab : uL σ < vL σ := by unfold vL; linarith
  have hba : vL σ < uL σ + 1 := by unfold vL; linarith
  obtain ⟨a', b', h1, h2, h3, h4, h5, h6⟩ := exists_dsLabel_lift_of_dsLe (σ := ⟨σ, hσ⟩)
    (τ := ⟨τ, hτ⟩) ha.symm hb.symm hab hba hst
  have ea : a' = uL τ := by
    refine eq_of_bdPt_eq (h4.symm.trans (bdPt_uL hτ hXτ).symm) ?_ ?_
    · linarith
    · have : vL σ = uL σ + dL σ := rfl
      linarith
  have eb : b' = vL τ := by
    refine eq_of_bdPt_eq (h5.symm.trans (bdPt_vL hτ hXτ).symm) ?_ ?_
    · have : vL τ = uL τ + dL τ := rfl
      linarith
    · have : vL σ = uL σ + dL σ := rfl
      have : vL τ = uL τ + dL τ := rfl
      linarith
  subst ea eb
  have m1 := hf.monotone h1
  have m2 := hf.monotone h3
  refine ⟨by unfold labTime; linarith, fun heq => ?_⟩
  unfold labTime at heq
  have e1 : f (uL σ) = f (uL τ) := by linarith
  have e2 : f (vL τ) = f (vL σ) := by linarith
  have := h6 ⟨(hf.injective e1).symm, hf.injective e2⟩
  exact congrArg Subtype.val this

theorem bdPt_lift {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f) (t : ℝ) :
    bdPt (f t) = spinLorentz g • bdPt t := by
  rw [bdPt, hf.proj_apply, ← spinLorentz_smul_bdPlus]
  rfl

/-- **The lifted `−1`-label follows a lift that the lifted `1`-label follows.** -/
theorem vL_smul {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ)
    {g : SL(2, ℝ)} {f : ℝ → ℝ} (hf : IsSLLift g f)
    (hX' : 0 < hsTorusX (spinLorentz g • σ)) (hu : uL (spinLorentz g • σ) = f (uL σ)) :
    vL (spinLorentz g • σ) = f (vL σ) := by
  have hσ' : spinLorentz g • σ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hσ
  have hb := bdPt_vL hσ' hX'
  have e : dsLabel (-1) neg_one_sq ⟨spinLorentz g • σ, hσ'⟩ =
      spinLorentz g • dsLabel (-1) neg_one_sq ⟨σ, hσ⟩ :=
    dsLabel_smul neg_one_sq (spinLorentz g) ⟨σ, hσ⟩
  rw [e, ← bdPt_vL hσ hX, ← bdPt_lift hf] at hb
  obtain ⟨d0, d1⟩ := dL_mem hσ
  obtain ⟨d0', d1'⟩ := dL_mem hσ'
  have hv : vL σ = uL σ + dL σ := rfl
  have hv' : vL (spinLorentz g • σ) = uL (spinLorentz g • σ) + dL (spinLorentz g • σ) := rfl
  have m1 : f (uL σ) < f (vL σ) := hf.strictMono (by linarith)
  have m2 : f (vL σ) < f (uL σ) + 1 := by
    rw [← hf.add_one]; exact hf.strictMono (by linarith)
  refine eq_of_bdPt_eq hb ?_ ?_ <;> linarith

/-! ## 3. The lifts of `B_ζ` and `P_λ`, and the conjugacy -/

theorem proj_zero_eq_mk : RP1.proj 0 = RP1.mk 1 := by
  have h := RP1.mk_circle 1
  rw [Circle.coe_one, one_pow] at h
  rw [h]
  simp [RP1.proj]

theorem slUpper_zero : slUpper 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slUpper]

theorem eq_of_proj_eq {s t : ℝ} (h : RP1.proj s = RP1.proj t) (h1 : t - 1 < s) (h2 : s < t + 1) :
    s = t :=
  eq_of_bdPt_eq (by rw [bdPt, bdPt, h]) h1 h2

theorem proj_quarter : RP1.proj (1 / 4) = Pospos.pt 1 := by
  rw [← Pospos.proj_ptLift]
  congr 1
  rw [Pospos.ptLift, Real.arctan_one]
  field_simp
  ring

theorem proj_three_quarter : RP1.proj (3 / 4) = Pospos.pt (-1) := by
  rw [← Pospos.proj_ptLift]
  congr 1
  rw [Pospos.ptLift, Real.arctan_neg, Real.arctan_one]
  field_simp
  ring

theorem boostSL1_smul_pt_one (ζ : ℝ) : boostSL1 ζ • Pospos.pt 1 = Pospos.pt 1 := by
  rw [Pospos.pt, RP1.sl_smul_mk _ (Pospos.pt_vec_ne_zero _),
    Pospos.mk_eq_mk_iff_cross (slLin_ne_zero _ (Pospos.pt_vec_ne_zero _)) (Pospos.pt_vec_ne_zero _),
    slLin_apply]
  simp [boostSL1]

theorem boostSL1_smul_pt_neg_one (ζ : ℝ) : boostSL1 ζ • Pospos.pt (-1) = Pospos.pt (-1) := by
  rw [Pospos.pt, RP1.sl_smul_mk _ (Pospos.pt_vec_ne_zero _),
    Pospos.mk_eq_mk_iff_cross (slLin_ne_zero _ (Pospos.pt_vec_ne_zero _)) (Pospos.pt_vec_ne_zero _),
    slLin_apply]
  simp [boostSL1]

theorem exists_bLift (ζ : ℝ) : ∃ f : ℝ → ℝ, IsSLLift (boostSL1 ζ) f ∧ f (1 / 4) = 1 / 4 := by
  obtain ⟨f, hf⟩ := exists_isSLLift (boostSL1 ζ)
  have hend : boostSL1 ζ • RP1.proj (1 / 4) = RP1.proj (1 / 4) := by
    rw [proj_quarter, boostSL1_smul_pt_one]
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hf.proj_apply _).trans hend)
  exact ⟨_, hf.add_int (-n), by rw [hn]; push_cast; ring⟩

theorem exists_pLift (x : ℝ) : ∃ f : ℝ → ℝ, IsSLLift (slUpper x) f ∧ f 0 = 0 := by
  obtain ⟨f, hf⟩ := exists_isSLLift (slUpper x)
  have hend : slUpper x • RP1.proj 0 = RP1.proj 0 := by
    rw [proj_zero_eq_mk, slUpper_smul_mk _ one_ne_zero]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hf.proj_apply _).trans hend)
  exact ⟨_, hf.add_int (-n), by rw [hn]; push_cast; ring⟩

/-- The lift of `B_ζ` fixing the lifts `±1/4` of the ends of `I`. -/
def bL (ζ : ℝ) : ℝ → ℝ := (exists_bLift ζ).choose

theorem bL_spec (ζ : ℝ) : IsSLLift (boostSL1 ζ) (bL ζ) ∧ bL ζ (1 / 4) = 1 / 4 :=
  (exists_bLift ζ).choose_spec

/-- The lift of `P_λ = parab λ` fixing the lift `0` of `u₀`. -/
def pL (l : ℝ) : ℝ → ℝ := (exists_pLift (-(2 * l))).choose

theorem pL_spec (l : ℝ) : IsSLLift (slUpper (-(2 * l))) (pL l) ∧ pL l 0 = 0 :=
  (exists_pLift (-(2 * l))).choose_spec

theorem bL_mem_Win (ζ : ℝ) {t : ℝ} (ht : t ∈ Win) : bL ζ t ∈ Win := by
  obtain ⟨hb, hb4⟩ := bL_spec ζ
  have h34 : bL ζ (3 / 4) = 3 / 4 := by
    have hp : RP1.proj (bL ζ (3 / 4)) = RP1.proj (3 / 4) := by
      rw [hb.proj_apply, proj_three_quarter, boostSL1_smul_pt_neg_one]
    have m1 : bL ζ (1 / 4) < bL ζ (3 / 4) := hb.strictMono (by norm_num)
    have m2 : bL ζ (3 / 4) < bL ζ (1 / 4 + 1) := hb.strictMono (by norm_num)
    rw [hb.add_one] at m2
    exact eq_of_proj_eq hp (by linarith) (by linarith)
  have hm14 : bL ζ (-(1 / 4)) = -(1 / 4) := by
    have := hb.add_one (-(1 / 4))
    rw [show -(1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, h34] at this
    linarith
  exact ⟨by rw [← hm14]; exact hb.strictMono ht.1, by rw [← hb4]; exact hb.strictMono ht.2⟩

/-- The point `w = [cosh(ζ/2) : −sinh(ζ/2)]`: `B_ζ w = u₀` and `C w = pt e^ζ`, the lift of
`B_ζ⁻¹ u₀` that the normalisation of the pospos return lift needs. -/
def wPt (ζ : ℝ) : RP1 := RP1.mk ⟨Real.cosh (ζ / 2), -Real.sinh (ζ / 2)⟩

theorem wPt_vec_ne (ζ : ℝ) : (⟨Real.cosh (ζ / 2), -Real.sinh (ζ / 2)⟩ : ℂ) ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp only [Complex.zero_re] at this
  linarith [Real.cosh_pos (ζ / 2)]

theorem boostSL1_smul_wPt (ζ : ℝ) : boostSL1 ζ • wPt ζ = RP1.proj 0 := by
  rw [proj_zero_eq_mk, wPt, RP1.sl_smul_mk _ (wPt_vec_ne ζ),
    Pospos.mk_eq_mk_iff_cross (slLin_ne_zero _ (wPt_vec_ne ζ)) one_ne_zero, slLin_apply]
  simp [boostSL1]
  ring

theorem frameC_smul_wPt (ζ : ℝ) : frameC • wPt ζ = Pospos.pt (Real.exp ζ) := by
  rw [wPt, frameC_smul_mk (wPt_vec_ne ζ), Pospos.pt]
  have hv0 : (⟨(√2)⁻¹ * (Real.cosh (ζ / 2) - -Real.sinh (ζ / 2)),
      (√2)⁻¹ * (Real.cosh (ζ / 2) + -Real.sinh (ζ / 2))⟩ : ℂ) ≠ 0 := fun h => by
    have h2 := congrArg Complex.re h
    simp only [Complex.zero_re] at h2
    have : Real.cosh (ζ / 2) - -Real.sinh (ζ / 2) = Real.exp (ζ / 2) := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [this] at h2
    have := mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))) (Real.exp_pos (ζ / 2))
    linarith
  rw [Pospos.mk_eq_mk_iff_cross hv0 (Pospos.pt_vec_ne_zero _)]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero, Complex.add_im,
    Complex.ofReal_im, Complex.I_im, zero_add, mul_one]
  have e1 : Real.cosh (ζ / 2) - -Real.sinh (ζ / 2) = Real.exp (ζ / 2) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  have e2 : Real.cosh (ζ / 2) + -Real.sinh (ζ / 2) = Real.exp (-(ζ / 2)) := by
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [e1, e2, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem pL_neg_spec (l : ℝ) : IsSLLift (slUpper (2 * l)) (pL (-l)) ∧ pL (-l) 0 = 0 := by
  have h := pL_spec (-l)
  rwa [show -(2 * -l) = 2 * l by ring] at h

/-- `pL (−λ)` inverts `pL λ`, on both sides. -/
theorem pL_neg_pL (l t : ℝ) : pL (-l) (pL l t) = t ∧ pL l (pL (-l) t) = t := by
  obtain ⟨hp, hp0⟩ := pL_spec l
  obtain ⟨hpi, hpi0⟩ := pL_neg_spec l
  have key : ∀ {g g' : SL(2, ℝ)} {f f' : ℝ → ℝ}, IsSLLift g f → IsSLLift g' f' → g * g' = 1 →
      f 0 = 0 → f' 0 = 0 → ∀ t, f (f' t) = t := by
    intro g g' f f' hf hf' hgg hf0 hf'0 t
    have h := hf.comp hf'
    rw [hgg] at h
    obtain ⟨n, hn⟩ := isSLLift_one.eq_add_int h
    have h0 := hn 0
    simp only [Function.comp_apply, hf'0, hf0, id_eq, zero_add] at h0
    have := hn t
    simp only [Function.comp_apply, id_eq] at this
    rw [this, ← h0, add_zero]
  refine ⟨key hpi hp ?_ hpi0 hp0 t, key hp hpi ?_ hp0 hpi0 t⟩
  · rw [slUpper_mul, show 2 * l + -(2 * l) = 0 by ring, slUpper_zero]
  · rw [slUpper_mul, show -(2 * l) + 2 * l = 0 by ring, slUpper_zero]

/-- **The lift of `B_ζ⁻¹ u₀`**: a point `s ∈ ]−1/4, 0[` over `wPt ζ` with `B̃ s = 0`. -/
theorem exists_s {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ s : ℝ, s ∈ Win ∧ s < 0 ∧ RP1.proj s = wPt ζ ∧ bL ζ s = 0 := by
  obtain ⟨hb, -⟩ := bL_spec ζ
  have hw0 := wPt_vec_ne ζ
  have hwre : 0 < (wPt ζ : ℂ).re := by
    rw [wPt, mk_re hw0]
    apply div_pos _ (by positivity)
    simp only
    nlinarith [Real.cosh_sq_sub_sinh_sq (ζ / 2)]
  obtain ⟨s, hsW, hsw⟩ := exists_proj_of_re_pos hwre
  have hs0 : s < 0 := by
    by_contra hneg
    push Not at hneg
    have hp' := Real.pi_pos
    have h1 : 0 ≤ Real.sin (2 * Real.pi * s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [hsW.2])
    rw [← proj_im, hsw, wPt, mk_im hw0] at h1
    simp only at h1
    have hsh : 0 < Real.sinh (ζ / 2) := Real.sinh_pos_iff.2 (by linarith)
    have hch := Real.cosh_pos (ζ / 2)
    have hden : 0 < Real.cosh (ζ / 2) ^ 2 + (-Real.sinh (ζ / 2)) ^ 2 := by positivity
    have : 2 * Real.cosh (ζ / 2) * -Real.sinh (ζ / 2) < 0 := by nlinarith
    have := div_neg_of_neg_of_pos this hden
    linarith
  have hbs : bL ζ s = 0 := by
    have hp' : RP1.proj (bL ζ s) = RP1.proj 0 := by
      rw [hb.proj_apply, hsw, boostSL1_smul_wPt]
    have hW := bL_mem_Win ζ hsW
    exact eq_of_proj_eq hp' (by linarith [hW.1]) (by linarith [hW.2])
  exact ⟨s, hsW, hs0, hsw, hbs⟩

/-- **The threshold on the lift `H̃ = P̃⁻¹ B̃`** (N58 § 2 (ii), through `frameC_mul_eq`): `H̃` lies
above the identity iff `λ < −tanh(ζ/4)`; `H̃` is conjugate by the lift `c` of `frameC` with
`c 0 = ptLift 1` to the normalised lift of `R_{−λ}` (`GX.Pospos.forall_lt_self_iff`). -/
theorem forall_lt_H_iff {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ) :
    (∀ u, u < pL (-l) (bL ζ u)) ↔ l < -Real.tanh (ζ / 4) := by
  obtain ⟨hb, -⟩ := bL_spec ζ
  obtain ⟨hpi, hpi0⟩ := pL_neg_spec l
  -- the lift `c` of `frameC` with `c 0 = ptLift 1`, and its inverse `ci`
  obtain ⟨c0, hc0⟩ := exists_isSLLift frameC
  have hC0 : frameC • RP1.proj 0 = RP1.proj (Pospos.ptLift 1) := by
    rw [Pospos.proj_ptLift, proj_zero_eq_mk, frameC_smul_mk one_ne_zero, Pospos.pt,
      Pospos.mk_eq_mk_iff_cross _ (Pospos.pt_vec_ne_zero _)]
    · simp
    · intro h
      have := congrArg Complex.re h
      simp at this
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 ((hc0.proj_apply 0).trans hC0)
  set c : ℝ → ℝ := fun t => c0 t + ((-n : ℤ) : ℝ) with hcdef
  have hc : IsSLLift frameC c := hc0.add_int (-n)
  have hc00 : c 0 = Pospos.ptLift 1 := by simp only [hcdef, hn]; push_cast; ring
  obtain ⟨ci0, hci0⟩ := exists_isSLLift frameC⁻¹
  have h := hci0.comp hc
  rw [inv_mul_cancel] at h
  obtain ⟨m, hm⟩ := isSLLift_one.eq_add_int h
  set ci : ℝ → ℝ := fun t => ci0 t + ((-m : ℤ) : ℝ) with hcidef
  have hci : IsSLLift frameC⁻¹ ci := hci0.add_int (-m)
  have hcic : ∀ t, ci (c t) = t := fun t => by
    have := hm t
    simp only [Function.comp_apply, id_eq] at this
    simp only [hcidef, this]; push_cast; ring
  have hcci : ∀ t, c (ci t) = t := fun t => by
    obtain ⟨u, rfl⟩ := hc.bijective.2 t
    rw [hcic]
  obtain ⟨s, hsW, hs0, hsw, hbs⟩ := exists_s hζ
  have hcs : c s = Pospos.ptLift (Real.exp ζ * 1) := by
    have hp' : RP1.proj (c s) = RP1.proj (Pospos.ptLift (Real.exp ζ * 1)) := by
      rw [hc.proj_apply, hsw, frameC_smul_wPt, Pospos.proj_ptLift, mul_one]
    have m1 : c (-1) < c s := hc.strictMono (by linarith [hsW.1])
    have m2 : c s < c 0 := hc.strictMono hs0
    have e1 : c (-1) = c 0 - 1 := by
      have := hc.add_one (-1)
      rw [show (-1 : ℝ) + 1 = 0 by norm_num] at this
      linarith
    have l1 := Pospos.ptLift_exp_mul_lt hζ one_pos
    have l2 := Pospos.ptLift_sub_lt_one 1 (Real.exp ζ * 1)
    rw [e1, hc00] at m1
    rw [hc00] at m2
    exact eq_of_proj_eq hp' (by linarith) (by linarith)
  set H : ℝ → ℝ := fun t => pL (-l) (bL ζ t) with hH
  have hHl : IsSLLift (slUpper (2 * l) * boostSL1 ζ) H := hpi.comp hb
  have hR := (hc.comp hHl).comp hci
  rw [frameC_mul_eq, mul_inv_cancel_right] at hR
  have hend : ((c ∘ H) ∘ ci) (Pospos.ptLift (Real.exp ζ * 1)) = Pospos.ptLift 1 := by
    simp only [Function.comp_apply]
    rw [← hcs, hcic, hH]
    simp only
    rw [hbs, hpi0, hc00]
  have key0 := Pospos.forall_lt_self_iff hζ one_pos hR hend
  rw [show -l * 1 = -l by ring] at key0
  have hiff : l < -Real.tanh (ζ / 4) ↔ Real.tanh (ζ / 4) < -l := by
    constructor <;> intro h <;> linarith
  rw [hiff, ← key0]
  constructor
  · intro hHlt t
    simp only [Function.comp_apply]
    calc t = c (ci t) := (hcci t).symm
      _ < c (H (ci t)) := hc.strictMono (hHlt (ci t))
  · intro key u
    have := key (c u)
    simp only [Function.comp_apply, hcic] at this
    exact hc.strictMono.lt_iff_lt.1 this

/-- **The conjugacy of the surgery (N58 § 2)**: in the destruction regime `λ < −tanh(ζ/4)`, a
continuous strictly increasing `φ` with `φ ∘ B̃ = φ ∘ P̃ + 1`, i.e. `φ ∘ G̃ = φ + 1` for
`G̃ = B̃ P̃⁻¹`. -/
theorem exists_conj {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ t, φ (bL ζ t) = φ (pL l t) + 1 := by
  obtain ⟨hb, -⟩ := bL_spec ζ
  obtain ⟨hpi, -⟩ := pL_neg_spec l
  have hHlt := (forall_lt_H_iff hζ l).2 hl
  have hGlt : ∀ t, t < bL ζ (pL (-l) t) := fun t => by
    obtain ⟨u, rfl⟩ := hb.bijective.2 t
    exact hb.strictMono (hHlt u)
  obtain ⟨φ, hφc, hφm, hφ⟩ := exists_strictMono_conj_add_one (h := fun t => bL ζ (pL (-l) t))
    (hb.continuous.comp hpi.continuous) (hb.strictMono.comp hpi.strictMono) hGlt
  refine ⟨φ, hφc, hφm, fun t => ?_⟩
  have := hφ (pL l t)
  simp only [(pL_neg_pL l t).1] at this
  exact this

/-- **Sharp**: a map `φ` (of any kind) with `φ ∘ B̃ = φ ∘ P̃ + 1` exists iff `λ < −tanh(ζ/4)`; for
`λ ≥ −tanh(ζ/4)` (at and above the threshold) the time function of N58 § 2 does not exist. -/
theorem exists_conj_iff {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ) :
    (∃ φ : ℝ → ℝ, ∀ t, φ (bL ζ t) = φ (pL l t) + 1) ↔ l < -Real.tanh (ζ / 4) := by
  refine ⟨fun ⟨φ, hφ⟩ => ?_, fun hl => ?_⟩
  · obtain ⟨hb, -⟩ := bL_spec ζ
    obtain ⟨hp, hp0⟩ := pL_spec l
    obtain ⟨hpi, -⟩ := pL_neg_spec l
    have hG : ∀ t, φ (bL ζ (pL (-l) t)) = φ t + 1 := fun t => by
      have := hφ (pL (-l) t)
      rwa [(pL_neg_pL l t).2] at this
    have hne := apply_ne_of_conj_add_one (h := fun t => bL ζ (pL (-l) t)) hG
    obtain ⟨s, -, hs0, -, hbs⟩ := exists_s hζ
    have ha : pL l s < bL ζ (pL (-l) (pL l s)) := by
      rw [(pL_neg_pL l s).1, hbs, ← hp0]
      exact hp.strictMono hs0
    have hGlt := forall_lt_self_of_ne (hb.continuous.comp hpi.continuous) hne ha
    exact (forall_lt_H_iff hζ l).1 fun u => hb.strictMono.lt_iff_lt.1 (hGlt (bL ζ u))
  · obtain ⟨φ, -, -, hφ⟩ := exists_conj hζ hl
    exact ⟨φ, hφ⟩

/-! ## 4. The surgered de Sitter region and its time function -/

variable {ζ : ℝ} (hζ : 0 < ζ) (l : ℝ)

/-- The surgered surface of `GX.PosposGlue` at `u₀ = [1 : 0]`, `P = parab λ`. -/
abbrev Sp : Type := Space hζ hsTorusX_baseU (parab_smul_baseU l)

/-- Its structure. -/
abbrev Surf : SingularHSStructure (Sp hζ l) := surgered hζ hsTorusX_baseU (parab_smul_baseU l)

/-- `ι₁ : M₁ → Sp`. -/
abbrev i₁ : M₁ hζ hsTorusX_baseU → Sp hζ l :=
  Causal.Gluing.ι₁ (j₁ hζ hsTorusX_baseU) (j₂ hζ hsTorusX_baseU (parab_smul_baseU l))

/-- `ι₂ : V → Sp`. -/
abbrev i₂ : V hζ hsTorusX_baseU (parab_smul_baseU l) → Sp hζ l :=
  Causal.Gluing.ι₂ (j₁ hζ hsTorusX_baseU) (j₂ hζ hsTorusX_baseU (parab_smul_baseU l))

/-- The points of the band `0 < F < 2ζ` of `Ω` over `dS² ∩ {X > 0}`. -/
def bandDS (ζ : ℝ) : Set (HSTorus ζ) :=
  {x | x ∈ band ζ baseU ∧ x.val ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX x.val}

/-- **The surgered de Sitter region `D′`** (N58 § 2): the image of the band `0 < F < 2ζ` of
`dS² ∩ {X > 0}` under `ι₁ ∘ π` and of the strip `V` under `ι₂`. -/
def region : Set (Sp hζ l) :=
  range (i₂ hζ l) ∪ i₁ hζ l '' {m | ∃ x ∈ bandDS ζ, orbitMk (Multiplicative ℤ) x = (m : Tor ζ)}

/-- **The other de Sitter region** `dS² ∩ {X < 0}` of the torus, untouched by the surgery. -/
def regionMinus : Set (Sp hζ l) :=
  i₁ hζ l '' {m | ∃ x : HSTorus ζ, orbitMk (Multiplicative ℤ) x = (m : Tor ζ) ∧
    x.val ∈ HS.piece 2 .deSitter ∧ hsTorusX x.val < 0}

/-- The time function on `M₁`: `labTime φ` of the band representative. -/
def g₁ (φ : ℝ → ℝ) (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) : ℝ := by
  classical
  exact if h : ∃ x : HSTorus ζ, x ∈ band ζ baseU ∧ orbitMk (Multiplicative ℤ) x = (m : Tor ζ)
    then labTime φ h.choose.val else 0

/-- The time function on `V`: `labTime (φ ∘ B̃)`. -/
def g₂ (φ : ℝ → ℝ) (v : V hζ hsTorusX_baseU (parab_smul_baseU l)) : ℝ :=
  labTime (φ ∘ bL ζ) (v : HS 2)

theorem band_rep_unique {x x' : HSTorus ζ} (hx : x ∈ band ζ baseU) (hx' : x' ∈ band ζ baseU)
    (h : orbitMk (Multiplicative ℤ) x = orbitMk (Multiplicative ℤ) x') : x = x' := by
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq h
  have hl := HSTorus.logF_smul n x
  rw [hn] at hl
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h1', h2'⟩ := hx'
  have hn1 : n = 1 := DSMisner.eq_one_of_abs_lt (by linarith : (0 : ℝ) < 2 * ζ)
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [hn1, one_smul] at hn
  exact hn

theorem g₁_eq {φ : ℝ → ℝ} (m : M₁ (ζ := ζ) hζ hsTorusX_baseU) {x : HSTorus ζ}
    (hx : x ∈ band ζ baseU) (hm : orbitMk (Multiplicative ℤ) x = (m : Tor ζ)) :
    g₁ hζ φ m = labTime φ x.val := by
  have h : ∃ x : HSTorus ζ, x ∈ band ζ baseU ∧ orbitMk (Multiplicative ℤ) x = (m : Tor ζ) :=
    ⟨x, hx, hm⟩
  simp only [g₁, dif_pos h]
  rw [band_rep_unique h.choose_spec.1 hx (h.choose_spec.2.trans hm.symm)]

omit hζ in
/-- **The boost moves the lifted labels by `B̃`.** -/
theorem uL_vL_boost {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ) :
    uL (HS.boost (1 : Fin 2) ζ • σ) = bL ζ (uL σ) ∧
      vL (HS.boost (1 : Fin 2) ζ • σ) = bL ζ (vL σ) := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  obtain ⟨c, hc0, hcX⟩ := hsTorusX_boost ζ hc
  have hX' : 0 < hsTorusX (HS.boost (1 : Fin 2) ζ • σ) := by rw [hcX]; positivity
  have hσ' : HS.boost (1 : Fin 2) ζ • σ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hσ
  have hb := (bL_spec ζ).1
  have hu : uL (HS.boost (1 : Fin 2) ζ • σ) = bL ζ (uL σ) := by
    have e1 := bdPt_uL hσ' hX'
    have e2 : dsLabel 1 (one_pow 2) ⟨HS.boost (1 : Fin 2) ζ • σ, hσ'⟩ =
        HS.boost (1 : Fin 2) ζ • dsLabel 1 (one_pow 2) ⟨σ, hσ⟩ :=
      dsLabel_smul (one_pow 2) _ ⟨σ, hσ⟩
    have hl := bdPt_lift hb (uL σ)
    rw [spinLorentz_boostSL1] at hl
    rw [e2, ← bdPt_uL hσ hX, ← hl] at e1
    have w1 := (uL_spec (mem_closedDS_of_mem_deSitter hσ') hX').1
    have w2 := bL_mem_Win ζ (uL_spec hc hX).1
    exact eq_of_bdPt_eq e1 (by linarith [w1.1, w2.2]) (by linarith [w1.2, w2.1])
  refine ⟨hu, ?_⟩
  have := vL_smul hσ hX hb (by rwa [spinLorentz_boostSL1]) (by rwa [spinLorentz_boostSL1])
  rwa [spinLorentz_boostSL1] at this

omit hζ in
theorem uL_pos {σ : HS 2} (hσ : σ ∈ HS.closedDS) (hX : 0 < hsTorusX σ) (hF : 0 < hsTorusF σ) :
    0 < uL σ := by
  obtain ⟨hW, hp⟩ := uL_spec hσ hX
  have hF' := (window_of_lab hσ hp.symm hW).2
  have h0 : angF 0 = 0 := by simp [angF, kLog]
  have h0W : (0 : ℝ) ∈ Win := ⟨by norm_num, by norm_num⟩
  rw [hF', ← h0] at hF
  exact (strictMonoOn_angF.lt_iff_lt h0W hW).1 hF

omit hζ in
/-- **`P_λ` moves the lifted labels by `P̃`** on the side `F > 0` it keeps. -/
theorem uL_vL_parab {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hX : 0 < hsTorusX σ)
    (hF : 0 < hsTorusF σ) (hX' : 0 < hsTorusX (PosposGlue.parab l • σ))
    (hF' : 0 < hsTorusF (PosposGlue.parab l • σ)) :
    uL (PosposGlue.parab l • σ) = pL l (uL σ) ∧ vL (PosposGlue.parab l • σ) = pL l (vL σ) := by
  have hc := mem_closedDS_of_mem_deSitter hσ
  have hσ' : PosposGlue.parab l • σ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hσ
  obtain ⟨hp, hp0⟩ := pL_spec l
  have hu : uL (PosposGlue.parab l • σ) = pL l (uL σ) := by
    have e1 := bdPt_uL hσ' hX'
    have e2 : dsLabel 1 (one_pow 2) ⟨PosposGlue.parab l • σ, hσ'⟩ =
        PosposGlue.parab l • dsLabel 1 (one_pow 2) ⟨σ, hσ⟩ :=
      dsLabel_smul (one_pow 2) _ ⟨σ, hσ⟩
    have hl : bdPt (pL l (uL σ)) = PosposGlue.parab l • bdPt (uL σ) := bdPt_lift hp (uL σ)
    rw [e2, ← bdPt_uL hσ hX, ← hl] at e1
    have w1 := (uL_spec (mem_closedDS_of_mem_deSitter hσ') hX').1
    have u0 := uL_pos hc hX hF
    have u1 := uL_pos (mem_closedDS_of_mem_deSitter hσ') hX' hF'
    have w2 := (uL_spec hc hX).1
    have m1 : pL l 0 < pL l (uL σ) := hp.strictMono u0
    have m2 : pL l (uL σ) < pL l (0 + 1) := hp.strictMono (by linarith [w2.2])
    rw [hp.add_one, hp0] at m2
    rw [hp0] at m1
    exact eq_of_bdPt_eq e1 (by linarith [w1.2]) (by linarith [w1.2])
  exact ⟨hu, vL_smul (g := slUpper (-(2 * l))) hσ hX hp hX' hu⟩

theorem g₁_j₁_eq {φ : ℝ → ℝ} (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    (w : W ζ baseU (PosposGlue.parab l)) :
    g₁ hζ φ (j₁ hζ hsTorusX_baseU w) = g₂ hζ l φ (j₂ hζ hsTorusX_baseU (parab_smul_baseU l) w) := by
  have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
  show g₁ hζ φ (j₁ hζ hsTorusX_baseU w) = labTime (φ ∘ bL ζ) (w : HS 2)
  by_cases hw : (w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l)
  · obtain ⟨⟨hd, hX, hF1, hF2⟩, hd', hX', hF1', hF2'⟩ := id hw
    rw [hF0] at hF1 hF2 hF1' hF2'
    have hQ : Q ζ baseU (PosposGlue.parab l) w ∈ band ζ baseU := by
      refine ⟨?_, ?_⟩ <;> rw [logF_Q, q_of_mem_VPlus hw, hF0] <;> linarith
    rw [g₁_eq hζ _ hQ rfl, val_Q, q_of_mem_VPlus hw]
    obtain ⟨e1, e2⟩ := uL_vL_parab l hd hX hF1 hX' hF1'
    unfold labTime
    rw [e1, e2]
    simp only [Function.comp_apply]
    rw [hφ, hφ]
    ring
  · have hw' : (w : HS 2) ∈ VMinus ζ baseU := w.2.resolve_right hw
    obtain ⟨hd, hX, hF1, hF2⟩ := hw'
    rw [hF0] at hF1 hF2
    set x : HSTorus ζ := Multiplicative.ofAdd (1 : ℤ) • Q ζ baseU (PosposGlue.parab l) w with hxdef
    have hxv : x.val = HS.boost (1 : Fin 2) ζ • (w : HS 2) := by
      rw [hxdef, HSTorus.val_smul, val_Q, q_of_notMem_VPlus hw, toAdd_ofAdd, Int.cast_one, one_mul]
    have hx : x ∈ band ζ baseU := by
      have hl := HSTorus.logF_smul (Multiplicative.ofAdd (1 : ℤ)) (Q ζ baseU (PosposGlue.parab l) w)
      rw [logF_Q, q_of_notMem_VPlus hw, toAdd_ofAdd, Int.cast_one, one_mul] at hl
      refine ⟨?_, ?_⟩ <;> rw [hF0] <;> rw [← hxdef] at hl <;> rw [hl] <;> linarith
    rw [g₁_eq hζ _ hx (by rw [hxdef, orbitMk_smul]; rfl), hxv]
    obtain ⟨e1, e2⟩ := uL_vL_boost hd hX
    unfold labTime
    rw [e1, e2]
    rfl

/-- **The time function `ψ` of the surgered region**, one function on the glued space. -/
def psi {φ : ℝ → ℝ} (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1) : Sp hζ l → ℝ :=
  Causal.Gluing.desc (g₁ hζ φ) (g₂ hζ l φ) (g₁_j₁_eq hζ l hφ)

theorem injective_j₁' : Function.Injective (j₁ (P := PosposGlue.parab l) hζ hsTorusX_baseU) :=
  (isOpenEmbedding_j₁ hζ hsTorusX_baseU).injective

theorem injective_j₂' : Function.Injective (j₂ hζ hsTorusX_baseU (parab_smul_baseU l)) :=
  (isOpenEmbedding_opensIncl (W_le_V hζ hsTorusX_baseU (parab_smul_baseU l))).injective

theorem isOpenEmbedding_i₁ : IsOpenEmbedding (i₁ hζ l) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₁ (isIsoEmbedding_j₁ hζ hsTorusX_baseU)
    (isIsoEmbedding_j₂ hζ hsTorusX_baseU (parab_smul_baseU l))

theorem isOpenEmbedding_i₂ : IsOpenEmbedding (i₂ hζ l) :=
  SingularChartStructure.isOpenEmbedding_glue_ι₂ (isIsoEmbedding_j₁ hζ hsTorusX_baseU)
    (isIsoEmbedding_j₂ hζ hsTorusX_baseU (parab_smul_baseU l))

omit hζ in
/-- **`X` keeps its sign along a `B_ζ`-orbit.** -/
theorem hsTorusX_of_orbitMk_eq {x y : HSTorus ζ} (h : orbitMk (Multiplicative ℤ) x = orbitMk _ y)
    (hx : x.val ∈ HS.closedDS) : ∃ c : ℝ, 0 < c ∧ hsTorusX y.val = c * hsTorusX x.val := by
  obtain ⟨n, rfl⟩ := exists_smul_eq_of_orbitMk_eq h
  rw [HSTorus.val_smul]
  exact hsTorusX_boost _ hx

omit hζ in
theorem isOpen_orbitMk_image {S : Set (HSTorus ζ)} (hS : IsOpen S) :
    IsOpen (orbitMk (Multiplicative ℤ) '' S) :=
  isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _ hS

omit hζ in
theorem isOpen_bandDS : IsOpen (bandDS ζ) :=
  (band ζ baseU).isOpen.inter ((HS.isOpen_deSitter.preimage HSTorus.continuous_val).inter
    (isOpen_lt continuous_const (continuous_hsTorusX.comp HSTorus.continuous_val)))

/-- The points of `Ω` over `M₁`. -/
def U₁ : Opens (HSTorus ζ) :=
  ⟨{x | orbitMk (Multiplicative ℤ) x ∈ (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ))},
    (M₁ (ζ := ζ) hζ hsTorusX_baseU).isOpen.preimage continuous_quot_mk⟩

/-- **`ι₁ ∘ π` is, near every point of `Ω` over `M₁`, an HS-isomorphism** (as
`GX.PosposLeaf.exists_isIso_bandMap`, on all of `π⁻¹ M₁`). -/
theorem exists_isIso_torusMap (z : U₁ hζ) :
    ∃ ψ : OpenPartialHomeomorph (U₁ hζ) (Sp hζ l), z ∈ ψ.source ∧
      (∀ y : U₁ hζ, ψ y = i₁ hζ l ⟨orbitMk (Multiplicative ℤ) (y : HSTorus ζ), y.2⟩) ∧
      ((hsTorusStructure ζ).restrictTo (U₁ hζ)).IsIso (Surf hζ l) ψ := by
  haveI hM : Nonempty (M₁ (ζ := ζ) hζ hsTorusX_baseU) := ⟨⟨_, z.2⟩⟩
  obtain ⟨ψ₀, hz₀, hψ₀, hiso₀⟩ := exists_isIso_hsTorusQuotient hζ (z : HSTorus ζ)
  set k₁ := (U₁ hζ).openPartialHomeomorphSubtypeCoe ⟨z⟩
  set k₂ := (M₁ (ζ := ζ) hζ hsTorusX_baseU).openPartialHomeomorphSubtypeCoe hM
  have hmem : ∀ x : U₁ hζ, ψ₀ (x : HSTorus ζ) ∈ (M₁ (ζ := ζ) hζ hsTorusX_baseU : Set (Tor ζ)) :=
    fun x => by rw [hψ₀]; exact x.2
  have hsymm : ∀ x : U₁ hζ, k₂.symm (ψ₀ (x : HSTorus ζ)) =
      ⟨orbitMk (Multiplicative ℤ) (x : HSTorus ζ), x.2⟩ := fun x => by
    have ht : ψ₀ (x : HSTorus ζ) ∈ k₂.target := by
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact hmem x
    apply Subtype.ext
    have := k₂.right_inv ht
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe] at this
    rw [this, hψ₀]
  refine ⟨k₁.trans (ψ₀.trans (k₂.symm.trans (ι₁Hom hζ hsTorusX_baseU (parab_smul_baseU l)))),
    ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.trans_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, OpenPartialHomeomorph.symm_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    refine ⟨trivial, ?_⟩
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
    exact ⟨hz₀, hmem z, trivial⟩
  · intro x
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [show (k₁ x : HSTorus ζ) = (x : HSTorus ζ) from rfl, hsymm x,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
  · exact (SingularHSStructure.isIso_restrictTo _ _ ⟨z⟩).trans (hiso₀.trans
      ((SingularHSStructure.isIso_restrictTo _ _ hM).symm.trans
        (isIso_ι₁Hom hζ hsTorusX_baseU (parab_smul_baseU l))))

/-- **Charts of the surgered surface over `M₁` read as `g • val`.** -/
theorem chart_rel_torus {e : OpenPartialHomeomorph (Sp hζ l) (HS 2)} (he : e ∈ (Surf hζ l).atlas)
    (z : U₁ hζ) (hz : i₁ hζ l ⟨orbitMk (Multiplicative ℤ) (z : HSTorus ζ), z.2⟩ ∈ e.source) :
    ∃ ψ : OpenPartialHomeomorph (U₁ hζ) (Sp hζ l), z ∈ ψ.source ∧
      (∀ y : U₁ hζ, ψ y = i₁ hζ l ⟨orbitMk (Multiplicative ℤ) (y : HSTorus ζ), y.2⟩) ∧
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, e (ψ y) = g • (y : HSTorus ζ).val := by
  obtain ⟨ψ, hzψ, hψ, hiso⟩ := exists_isIso_torusMap hζ l z
  refine ⟨ψ, hzψ, hψ, ?_⟩
  have he₀ : (hsTorusChart ζ (z : HSTorus ζ)).subtypeRestr (s := U₁ hζ) ⟨z⟩ ∈
      ((hsTorusStructure ζ).restrictTo (U₁ hζ)).atlas := ⟨_, hsTorusChart_mem ζ _, _, rfl⟩
  have hz₀ : z ∈ ((hsTorusChart ζ (z : HSTorus ζ)).subtypeRestr (s := U₁ hζ) ⟨z⟩).source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, hsTorusChart_source]; trivial
  obtain ⟨g, hg⟩ := hiso.2 z hzψ (by simp [SingularHSStructure.restrictTo]) _ he₀ hz₀ e he
    (by rw [hψ z]; exact hz)
  exact ⟨g, hg.mono fun y hy => by rw [hy]; rfl⟩

/-- **Charts of the surgered surface over `V` read as `g • val`.** -/
theorem chart_rel_strip {e : OpenPartialHomeomorph (Sp hζ l) (HS 2)} (he : e ∈ (Surf hζ l).atlas)
    (v : V hζ hsTorusX_baseU (parab_smul_baseU l)) (hv : i₂ hζ l v ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 v,
      e (ι₂Hom hζ hsTorusX_baseU (parab_smul_baseU l) y) = g • (y : HS 2) := by
  have he₀ : (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr
      (s := V hζ hsTorusX_baseU (parab_smul_baseU l)) ⟨v⟩ ∈
      ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo
        (V hζ hsTorusX_baseU (parab_smul_baseU l))).atlas :=
    ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, ⟨v⟩, rfl⟩
  have hz₀ : v ∈ ((OpenPartialHomeomorph.refl (HS 2)).subtypeRestr
      (s := V hζ hsTorusX_baseU (parab_smul_baseU l)) ⟨v⟩).source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source]; trivial
  obtain ⟨g, hg⟩ := (isIso_ι₂Hom hζ hsTorusX_baseU (parab_smul_baseU l)).2 v
    (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
    (by simp [SingularHSStructure.restrictTo, SingularHSStructure.ofHSSurface]) _ he₀ hz₀ e he
    (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; exact hv)
  exact ⟨g, hg.mono fun y hy => by rw [hy]; rfl⟩

theorem isOpen_region : IsOpen (region hζ l) := by
  refine (isOpenEmbedding_i₂ hζ l).isOpen_range.union ((isOpenEmbedding_i₁ hζ l).isOpenMap _ ?_)
  have he : {m : M₁ (ζ := ζ) hζ hsTorusX_baseU | ∃ x ∈ bandDS ζ,
      orbitMk (Multiplicative ℤ) x = (m : Tor ζ)} =
      Subtype.val ⁻¹' (orbitMk (Multiplicative ℤ) '' bandDS ζ) := by
    ext m; simp [mem_image]
  rw [he]
  exact (isOpen_orbitMk_image isOpen_bandDS).preimage continuous_subtype_val

theorem isOpen_regionMinus : IsOpen (regionMinus hζ l) := by
  refine (isOpenEmbedding_i₁ hζ l).isOpenMap _ ?_
  have hS : IsOpen {x : HSTorus ζ | x.val ∈ HS.piece 2 .deSitter ∧ hsTorusX x.val < 0} :=
    (HS.isOpen_deSitter.preimage HSTorus.continuous_val).inter
      (isOpen_lt (continuous_hsTorusX.comp HSTorus.continuous_val) continuous_const)
  have he : {m : M₁ (ζ := ζ) hζ hsTorusX_baseU | ∃ x : HSTorus ζ,
      orbitMk (Multiplicative ℤ) x = (m : Tor ζ) ∧ x.val ∈ HS.piece 2 .deSitter ∧
        hsTorusX x.val < 0} =
      Subtype.val ⁻¹' (orbitMk (Multiplicative ℤ) ''
        {x : HSTorus ζ | x.val ∈ HS.piece 2 .deSitter ∧ hsTorusX x.val < 0}) := by
    ext m
    simp only [mem_setOf_eq, mem_preimage, mem_image]
    constructor
    · rintro ⟨x, h1, h2, h3⟩; exact ⟨x, ⟨h2, h3⟩, h1⟩
    · rintro ⟨x, ⟨h2, h3⟩, h1⟩; exact ⟨x, h1, h2, h3⟩
  rw [he]
  exact (isOpen_orbitMk_image hS).preimage continuous_subtype_val

theorem disjoint_region : Disjoint (region hζ l) (regionMinus hζ l) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨m, ⟨x, hxm, hxd, hxX⟩, rfl⟩
  rcases hp with ⟨v, hv⟩ | ⟨m', ⟨x', hx', hx'm⟩, hm'⟩
  · obtain ⟨w, hw1, -⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff (injective_j₁' hζ l) (injective_j₂' hζ l)).1
      hv.symm
    have h : orbitMk (Multiplicative ℤ) (Q ζ baseU (PosposGlue.parab l) w) =
        orbitMk (Multiplicative ℤ) x := by
      rw [hxm, ← hw1]; rfl
    have hqX : 0 < hsTorusX (q ζ baseU (PosposGlue.parab l) (w : HS 2)) := by
      by_cases hw : (w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l)
      · rw [q_of_mem_VPlus hw]; exact hw.2.2.1
      · rw [q_of_notMem_VPlus hw]; exact (w.2.resolve_right hw).2.1
    have hqc : (Q ζ baseU (PosposGlue.parab l) w).val ∈ HS.closedDS := by
      by_cases hw : (w : HS 2) ∈ VPlus ζ baseU (PosposGlue.parab l)
      · rw [val_Q, q_of_mem_VPlus hw]; exact mem_closedDS_of_mem_deSitter hw.2.1
      · rw [val_Q, q_of_notMem_VPlus hw]
        exact mem_closedDS_of_mem_deSitter (w.2.resolve_right hw).1
    obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq h hqc
    rw [val_Q] at hcX
    nlinarith
  · have hmm : m' = m := Causal.Gluing.injective_ι₁ (injective_j₁' hζ l) (injective_j₂' hζ l) hm'
    subst hmm
    have h : orbitMk (Multiplicative ℤ) x' = orbitMk (Multiplicative ℤ) x := hx'm.trans hxm.symm
    obtain ⟨c, hc, hcX⟩ := hsTorusX_of_orbitMk_eq h (mem_closedDS_of_mem_deSitter hx'.2.1)
    nlinarith [hx'.2.2]

omit hζ in
theorem V_sub {hζ : 0 < ζ} (v : V hζ hsTorusX_baseU (parab_smul_baseU l)) :
    (v : HS 2) ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX (v : HS 2) := by
  rcases v.2 with (h | h) | h
  · exact ⟨h.1, h.2.1⟩
  · obtain ⟨h1, h2, -⟩ := (mem_leaf_iff hsTorusX_baseU).1 h
    exact ⟨h1, h2⟩
  · exact ⟨h.1.1, h.1.2.1⟩

theorem sing_free (p : Sp hζ l) : p ∉ (Surf hζ l).sing := by
  rw [surgered_sing]; exact notMem_empty p

theorem cover_region {e : OpenPartialHomeomorph (Sp hζ l) (HS 2)} (he : e ∈ (Surf hζ l).atlas)
    {p : Sp hζ l} (hp : p ∈ e.source) (hdS : e p ∈ HS.piece 2 .deSitter) :
    p ∈ region hζ l ∪ regionMinus hζ l := by
  rcases Causal.Gluing.exists_ι p with ⟨m, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨x, hx⟩ := Quot.exists_rep (m : Tor ζ)
    have hx' : orbitMk (Multiplicative ℤ) x = (m : Tor ζ) := hx
    set z : U₁ hζ := ⟨x, show orbitMk (Multiplicative ℤ) x ∈ _ by rw [hx']; exact m.2⟩
    have hmz : (⟨orbitMk (Multiplicative ℤ) (z : HSTorus ζ), z.2⟩ :
        M₁ (ζ := ζ) hζ hsTorusX_baseU) = m := Subtype.ext hx'
    obtain ⟨ψ, -, hψ, g, hg⟩ := chart_rel_torus hζ l he z (by rw [hmz]; exact hp)
    have he' : e (i₁ hζ l m) = g • x.val := by
      have := hg.self_of_nhds
      rw [hψ z, hmz] at this
      exact this
    rw [he'] at hdS
    have hxd : x.val ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff g).1 hdS
    have hxc := mem_closedDS_of_mem_deSitter hxd
    have hX0 : hsTorusX x.val ≠ 0 := (mem_hsTorusOmega_iff_of_mem_closedDS hxc).1 x.val_mem
    rcases lt_or_gt_of_ne hX0 with hneg | hpos
    · exact Or.inr ⟨m, ⟨x, hx', hxd, hneg⟩, rfl⟩
    · refine Or.inl (Or.inr ?_)
      set k : ℤ := ⌊HSTorus.logF x / (2 * ζ)⌋ with hk
      set x' : HSTorus ζ := Multiplicative.ofAdd (-k) • x with hx'def
      have hl := HSTorus.logF_smul (Multiplicative.ofAdd (-k)) x
      rw [toAdd_ofAdd, ← hx'def] at hl
      have hk1 := Int.floor_le (HSTorus.logF x / (2 * ζ))
      have hk2 := Int.lt_floor_add_one (HSTorus.logF x / (2 * ζ))
      rw [← hk] at hk1 hk2
      have h2ζ : 0 < 2 * ζ := by linarith
      have e1 : (k : ℝ) * (2 * ζ) ≤ HSTorus.logF x := by rwa [le_div_iff₀ h2ζ] at hk1
      have e2 : HSTorus.logF x < ((k : ℝ) + 1) * (2 * ζ) := by rwa [div_lt_iff₀ h2ζ] at hk2
      have hv : x'.val = HS.boost (1 : Fin 2) (((-k : ℤ) : ℝ) * ζ) • x.val := by
        rw [hx'def, HSTorus.val_smul, toAdd_ofAdd]
      have hx'd : x'.val ∈ HS.piece 2 .deSitter := by
        rw [hv]; exact (HS.smul_mem_piece_iff _).2 hxd
      obtain ⟨c, hc, hcX⟩ := hsTorusX_boost (((-k : ℤ) : ℝ) * ζ) hxc
      have hx'X : 0 < hsTorusX x'.val := by rw [hv, hcX]; positivity
      have hF0 : hsTorusF (baseU : HS 2) = 0 := hsTorusF_baseU
      have hne : HSTorus.logF x' ≠ 0 := by
        intro h0
        apply m.2
        have hleaf : x'.val ∈ leaf baseU :=
          (mem_leaf_iff hsTorusX_baseU).2 ⟨hx'd, hx'X, by rw [hF0]; exact h0⟩
        exact ⟨x', subset_closure hleaf, by rw [hx'def, orbitMk_smul, hx']⟩
      have hband : x' ∈ band ζ baseU := by
        push_cast at hl
        have h0 : 0 ≤ HSTorus.logF x' := by rw [hl]; nlinarith
        refine ⟨?_, ?_⟩ <;> rw [hF0]
        · exact lt_of_le_of_ne h0 (Ne.symm hne)
        · rw [hl]; nlinarith
      exact ⟨m, ⟨x', ⟨hband, hx'd, hx'X⟩, by rw [hx'def, orbitMk_smul, hx']⟩, rfl⟩
  · exact Or.inl (Or.inl ⟨v, rfl⟩)

theorem psi_local {φ : ℝ → ℝ} (hφm : StrictMono φ) (hφ : ∀ t, φ (bL ζ t) = φ (pL l t) + 1)
    {p : Sp hζ l} (hp : p ∈ region hζ l) :
    ∃ e ∈ (Surf hζ l).atlas, p ∈ e.source ∧ ∃ N ∈ 𝓝 p, ∀ x ∈ N, ∀ x' ∈ N,
      x ∈ e.source → x' ∈ e.source → DSLe (e x) (e x') →
        psi hζ l hφ x ≤ psi hζ l hφ x' ∧ (psi hζ l hφ x = psi hζ l hφ x' → x = x') := by
  rcases hp with ⟨v, rfl⟩ | ⟨m, ⟨x, hx, hxm⟩, rfl⟩
  · obtain ⟨e, he, hve⟩ := (Surf hζ l).exists_chart (sing_free hζ l (i₂ hζ l v))
    obtain ⟨g, hg⟩ := chart_rel_strip hζ l he v hve
    have hvd := V_sub l v
    obtain ⟨N, hN, hNm⟩ := localTime_of_model (ι₂Hom hζ hsTorusX_baseU (parab_smul_baseU l))
      Subtype.val continuous_subtype_val Subtype.val_injective
      (by rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial) e g hg (psi hζ l hφ)
      (labTime (φ ∘ bL ζ))
      (Eventually.of_forall fun y => by rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply]; rfl)
      (labTime_local (hφm.comp (bL_spec ζ).1.strictMono) hvd.1 hvd.2)
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hN
    exact ⟨e, he, hve, N, hN, hNm⟩
  · obtain ⟨e, he, hme⟩ := (Surf hζ l).exists_chart (sing_free hζ l (i₁ hζ l m))
    set z : U₁ hζ := ⟨x, show orbitMk (Multiplicative ℤ) x ∈ _ by rw [hxm]; exact m.2⟩
    have hmz : (⟨orbitMk (Multiplicative ℤ) (z : HSTorus ζ), z.2⟩ :
        M₁ (ζ := ζ) hζ hsTorusX_baseU) = m := Subtype.ext hxm
    obtain ⟨ψ, hzψ, hψ, g, hg⟩ := chart_rel_torus hζ l he z (by rw [hmz]; exact hme)
    have hO : IsOpen ((fun y : U₁ hζ => (y : HSTorus ζ)) ⁻¹' (band ζ baseU : Set (HSTorus ζ))) :=
      (band ζ baseU).isOpen.preimage continuous_subtype_val
    have hband : ∀ᶠ y : U₁ hζ in 𝓝 z, (y : HSTorus ζ) ∈ band ζ baseU :=
      hO.mem_nhds (show (z : HSTorus ζ) ∈ band ζ baseU from hx.1)
    obtain ⟨N, hN, hNm⟩ := localTime_of_model ψ (fun y : U₁ hζ => (y : HSTorus ζ).val)
      (HSTorus.continuous_val.comp continuous_subtype_val)
      (fun a b h => Subtype.ext (HSTorus.ext h)) hzψ e g hg (psi hζ l hφ) (labTime φ)
      (hband.mono fun y hy => by
        rw [hψ y]
        exact g₁_eq hζ _ hy rfl)
      (labTime_local hφm hx.2.1 hx.2.2)
    rw [hψ z, hmz] at hN
    exact ⟨e, he, hme, N, hN, hNm⟩

/-- **No closed causal curve meets the surgered de Sitter region** in the destruction regime. -/
theorem ccc_avoids_region (hl : l < -Real.tanh (ζ / 4)) (γ : ℝ → Sp hζ l)
    (hγ : (Surf hζ l).IsClosedCausalCurve γ) (s : ℝ) : γ s ∉ region hζ l := by
  obtain ⟨φ, -, hφm, hφ⟩ := exists_conj hζ hl
  exact ccc_avoids_of_localTime (Surf hζ l) _ _ (isOpen_region hζ l) (isOpen_regionMinus hζ l)
    (disjoint_region hζ l) (fun e he p hp hd => cover_region hζ l he hp hd) (psi hζ l hφ)
    (fun p hp => psi_local hζ l hφm hφ hp) γ hγ s

/-- **A closed causal curve of a restriction is one of the whole surface.** -/
theorem isClosedCausalCurve_val {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}
    {U : Opens M} {γ : ℝ → U} (hγ : (A.restrictTo U).IsClosedCausalCurve γ) :
    A.IsClosedCausalCurve (Subtype.val ∘ γ) := by
  obtain ⟨⟨hγc, hγl⟩, hper, s₁, s₂, hne⟩ := hγ
  refine ⟨⟨continuous_subtype_val.comp hγc, fun s => ?_⟩,
    fun s => by simp only [Function.comp_apply, hper s], s₁, s₂, fun h => hne (Subtype.ext h)⟩
  obtain ⟨f, ⟨e, he, hU, rfl⟩, ε, hε, h⟩ := hγl s
  refine ⟨e, he, ε, hε, fun a ha => ⟨?_, fun b hb hab => ?_⟩⟩
  · have := (h a ha).1
    rwa [OpenPartialHomeomorph.subtypeRestr_source] at this
  · exact (h a ha).2 b hb hab

/-- `D′` as an open set. -/
def regionOpens : Opens (Sp hζ l) := ⟨region hζ l, isOpen_region hζ l⟩

/-- **The surgered de Sitter region is causal** (`bbsdef:Hcausal`, l.1115–1116, for the region read
as an open singular HS-surface: no singular point, and no CCC) in the destruction regime
`λ < −tanh(ζ/4)`: l.2171's « the de Sitter region, which is therefore causal », for the
library's parameter `λ`. -/
theorem isCausal_region (hl : l < -Real.tanh (ζ / 4)) :
    ((Surf hζ l).restrictTo (regionOpens hζ l)).IsCausal := by
  refine ⟨fun x hx => absurd hx ?_, fun ⟨γ, hγ⟩ => ?_⟩
  · show (x : Sp hζ l) ∉ (Surf hζ l).sing
    exact sing_free hζ l x
  · exact ccc_avoids_region hζ l hl _ (isClosedCausalCurve_val hγ) 0 (γ 0).2

/-- **`D′` is not empty**: it contains the cut leaf `ℓ` (here its point at height `0`). -/
theorem region_nonempty : (region hζ l).Nonempty :=
  ⟨i₂ hζ l ⟨leafPt0 baseU, Or.inl (Or.inr (leafPt0_mem baseU))⟩, Or.inl ⟨_, rfl⟩⟩

/-- **Instance** `ζ = 1`, `λ = −1` (`−1 < −tanh(1/4)`, the hypothesis met): the time function
exists, `D′` is not empty, no closed causal curve of the surgered surface meets it, and `D′` is
causal; at `λ = 0` (no surgery) no conjugacy exists. -/
theorem causal_one_instance :
    (-1 : ℝ) < -Real.tanh (1 / 4) ∧
      (∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ ∀ t, φ (bL 1 t) = φ (pL (-1) t) + 1) ∧
      (region one_pos (-1)).Nonempty ∧
      (∀ γ : ℝ → Sp one_pos (-1), (Surf one_pos (-1)).IsClosedCausalCurve γ →
        ∀ s, γ s ∉ region one_pos (-1)) ∧
      ((Surf one_pos (-1)).restrictTo (regionOpens one_pos (-1))).IsCausal ∧
      ¬ ∃ φ : ℝ → ℝ, ∀ t, φ (bL 1 t) = φ (pL 0 t) + 1 := by
  have h : (-1 : ℝ) < -Real.tanh (1 / 4) := by
    have := Pospos.tanh_quarter_one_lt_one
    linarith
  refine ⟨h, exists_conj one_pos h, region_nonempty one_pos (-1),
    fun γ hγ s => ccc_avoids_region one_pos (-1) h γ hγ s, isCausal_region one_pos (-1) h,
    fun h0 => ?_⟩
  have := (exists_conj_iff one_pos 0).1 h0
  have := Pospos.tanh_quarter_pos (ζ := 1) one_pos
  linarith

/-! ## 5. Transport to the completed surface -/

/-- **An HS-isomorphism pulls closed causal curves back**: a CCC of `B` inside the target of an
HS-isomorphism `Φ : A → B` defined everywhere is `Φ` of a CCC of `A`. -/
theorem isClosedCausalCurve_symm_comp {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {A : SingularHSStructure M} {B : SingularHSStructure N} {Φ : OpenPartialHomeomorph M N}
    (hΦ : A.IsIso B Φ) (hsrc : Φ.source = univ) {γ : ℝ → N} (hγ : B.IsClosedCausalCurve γ)
    (hγt : ∀ s, γ s ∈ Φ.target) : A.IsClosedCausalCurve (Φ.symm ∘ γ) := by
  obtain ⟨⟨hγc, hγl⟩, hper, s₁, s₂, hne⟩ := hγ
  have hc : Continuous (Φ.symm ∘ γ) :=
    Φ.continuousOn_symm.comp_continuous hγc hγt
  refine ⟨⟨hc, fun s => ?_⟩, fun s => by simp only [Function.comp_apply, hper s], s₁, s₂,
    fun h => hne ?_⟩
  · set x := Φ.symm (γ s)
    have hxs : x ∈ Φ.source := by rw [hsrc]; trivial
    have hΦx : Φ x = γ s := Φ.right_inv (hγt s)
    have hxsing : x ∉ A.sing := fun h =>
      SingularHSStructure.IsFutureCausalCurve.notMem_sing ⟨hγc, hγl⟩ s
        (hΦx ▸ (hΦ.1 x hxs).2 h)
    obtain ⟨e, he, hxe⟩ := A.exists_chart hxsing
    obtain ⟨e', he', ε, hε, h'⟩ := hγl s
    have hse' : γ s ∈ e'.source := (h' s ⟨by linarith, by linarith⟩).1
    obtain ⟨g, hg⟩ := hΦ.2 x hxs hxsing e he hxe e' he' (by rw [hΦx]; exact hse')
    have hev : ∀ᶠ t in 𝓝 s, e' (Φ ((Φ.symm ∘ γ) t)) = g • e ((Φ.symm ∘ γ) t) ∧
        (Φ.symm ∘ γ) t ∈ e.source :=
      hc.continuousAt.eventually (hg.and (e.open_source.mem_nhds hxe))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨e, he, min ε δ, lt_min hε hδ, fun a ha => ?_⟩
    have m1 := min_le_left ε δ
    have m2 := min_le_right ε δ
    have hda : dist a s < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]
    refine ⟨(hball hda).2, fun b hb hab => ?_⟩
    have hdb : dist b s < δ := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2]
    have ha' : a ∈ Ioo (s - ε) (s + ε) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have hb' : b ∈ Ioo (s - ε) (s + ε) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
    have hd := (h' a ha').2 b hb' hab
    have ea := (hball hda).1
    have eb := (hball hdb).1
    simp only [Function.comp_apply, Φ.right_inv (hγt a), Φ.right_inv (hγt b)] at ea eb
    rw [ea, eb, dsLe_smul_iff] at hd
    exact hd
  · simp only [Function.comp_apply] at h
    rw [← Φ.right_inv (hγt s₁), ← Φ.right_inv (hγt s₂), h]

/-- **No CCC of a surface HS-isomorphic to the surgered one off its singular set meets the image of
`D′`**, in the destruction regime. -/
theorem ccc_avoids_image {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) {N : Type*}
    [TopologicalSpace N] (B : SingularHSStructure N) (Φ : OpenPartialHomeomorph (Sp hζ l) N)
    (hsrc : Φ.source = univ) (htgt : Φ.target = B.singᶜ) (hiso : (Surf hζ l).IsIso B Φ)
    (γ : ℝ → N) (hγ : B.IsClosedCausalCurve γ) (s : ℝ) : γ s ∉ Φ '' region hζ l := by
  have hγt : ∀ t, γ t ∈ Φ.target := fun t => by
    rw [htgt]; exact SingularHSStructure.IsFutureCausalCurve.notMem_sing hγ.1 t
  rintro ⟨p, hp, hps⟩
  have h := ccc_avoids_region hζ l hl _ (isClosedCausalCurve_symm_comp hiso hsrc hγ hγt) s
  apply h
  simp only [Function.comp_apply, ← hps]
  rw [Φ.left_inv (by rw [hsrc]; trivial)]
  exact hp

open PosposComplete PosposLink in
/-- **The same on the completed surface** (T-bbs-pospos-iso): for `λ < −tanh(ζ/4)`, the completed
surgered surface of `GX.PosposIso.pospos_complete_iso`, a compact singular HS-surface with singular
set `{x̄, ȳ}`, has no closed causal curve meeting the image of `D′` under the HS-isomorphism `Φ`
from `PosposGlue.surgered` onto its complement of `{x̄, ȳ}`. -/
theorem completed_ccc_avoids {ζ : ℝ} (hζ : 0 < ζ) {l : ℝ} (hl : l < -Real.tanh (ζ / 4)) :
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
        (∀ m : M₁ hζ hsTorusX_baseU, Φ (i₁ hζ l m) =
          Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) m) ∧
        ∀ γ : ℝ → D.Space hζ hsTorusX_baseU,
          (D.completed hζ hsTorusX_baseU).IsClosedCausalCurve γ → ∀ s, γ s ∉ Φ '' region hζ l := by
  have hl0 : l ≠ 0 := by
    have := Pospos.tanh_quarter_pos hζ
    intro h; rw [h] at hl; linarith
  obtain ⟨L, tL, cs, hcs, hL, -, -, -, -, -, -, -, -, -, -, D, hcpt, hsurf, hsing, Φ, hsrc, htgt,
    hiso, hι, -⟩ := PosposIso.pospos_complete_iso hζ hl0
  refine ⟨L, tL, cs, hcs, hL, D, hcpt, hsurf, hsing, Φ, hsrc, htgt, hiso, hι, fun γ hγ s => ?_⟩
  exact ccc_avoids_image hζ hl _ Φ hsrc (by rw [htgt, hsing]) hiso γ hγ s

end PosposCausal

end GX
