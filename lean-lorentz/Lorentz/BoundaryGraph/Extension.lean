import Lorentz.C0Extension
import Lorentz.RegularFlowCharts.Assembly
import Lorentz.MinkowskiInextendible.Curves

/-!
# Extensions of a spacetime whose metric is C^l, their future and past boundaries

Programme target T-loc-c0-boundary-graph (`programme/roadmap.toml`; layer 3, model `C0`). **No label is marked**: the papers have no ledger. Sources: Sbierski, arXiv 1711.11380, Proposition 2.2, quoted by
the lines of `references/sbierski/text/sbierski2017proof.txt`, and arXiv 2312.07443, Proposition 2.1, `references/sbierski/text/sbierski2023c.txt`.

* `TimeOrientation.IsExtensionOfClass gM l k ι`: 2312.07443, Definition 1.2, for `C^k`; the metric of the spacetime is of class C^l. `IsCkExtension` (1507.00601, Definition 2.15) asks a smooth one, and
  connected manifolds; it is not changed, and gives this one (`IsCkExtension.isExtensionOfClass`).
* `TimeOrientation.futureBoundary`, `pastBoundary`: Definition 1.3. `mem_futureBoundary_of_isPiecewiseTimelikeCurve`: a piecewise smooth curve will do.
* `TimeOrientation.IsPastCkInextendible`: Definition 1.4.
* **`TimeOrientation.IsMetOnce.not_forall_mem_future`**: no timelike curve without past end point stays in `I⁺(Σ)`.

## Hypothesis checklist, for `IsExtensionOfClass`

| paper | here |
|---|---|
| `g ∈ C²` (2312.07443, `:116`, `:329`) | C^l, a parameter; the results of this directory do not use it |
| `ι` a smooth isometric embedding, equal dimensions, `∂ι(M) ≠ ∅` | as printed |
| Lorentzian manifolds | smooth, Hausdorff, second countable, of dimension at least two (`IsSettingManifold`); connectedness is not asked. For a connected `N` this changes neither boundary: `M` can be replaced by its component that contains `ι(N)` |

## SCOPE (disclosed)

* In Definition 1.2 an extension of regularity `Γ` has `g̃` `Γ`-regular; only `Γ = C^k` is here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

section Def

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} {τ : TimeOrientation gN}

/-- **Sbierski 2312.07443, Definition 1.2** (`:125–132`), for the regularity class `C^k`: a smooth isometric embedding `ι` of `(N, gN)`, here with a metric of class `C^l`, into a Lorentzian manifold
`(M, gM)` of the same dimension, `gM` of class `C^k`, with `∂ι(N) ≠ ∅`. The manifolds are smooth, Hausdorff and second countable, of dimension at least two; none is asked to be connected. -/
structure TimeOrientation.IsExtensionOfClass (_τ : TimeOrientation gN) (gM : Metric E' M) (l k : ℕ∞) (ι : N → M) : Prop where
  setting_source : IsSettingManifold E N
  isCkMetric_source : gN.IsCkMetric l
  setting : IsSettingManifold E' M
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι
  isEmbedding : IsEmbedding ι
  val_mfderiv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x),
    gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w) = gN.val x v w
  frontier_nonempty : (frontier (range ι)).Nonempty
  finrank_eq : finrank ℝ E = finrank ℝ E'
  isCkMetric : gM.IsCkMetric k

/-- An extension in the sense of Sbierski 1507.00601, Definition 2.15, is one here, with `l = ∞`. -/
theorem TimeOrientation.IsCkExtension.isExtensionOfClass (h : τ.IsCkExtension gM k ι) : τ.IsExtensionOfClass gM ⊤ k ι where
  setting_source := h.setting_source
  isCkMetric_source := h.isCkMetric_source
  setting := h.setting
  contMDiff := h.contMDiff
  isEmbedding := h.isEmbedding
  val_mfderiv := h.val_mfderiv
  frontier_nonempty := by
    haveI := h.connected_source
    haveI := h.connected
    exact nonempty_frontier_iff.2 ⟨range_nonempty ι, h.range_ne_univ⟩
  finrank_eq := h.finrank_eq
  isCkMetric := h.isCkMetric

namespace TimeOrientation.IsExtensionOfClass

variable (h : τ.IsExtensionOfClass gM l k ι)
include h

theorem isIsometricMap : gN.IsIsometricMap gM ι := ⟨h.contMDiff.of_le (by simp), h.val_mfderiv⟩

theorem isOpenEmbedding : IsOpenEmbedding ι :=
  haveI := h.setting_source.finiteDimensional
  haveI := h.setting.finiteDimensional
  h.isIsometricMap.isOpenEmbedding h.finrank_eq h.isEmbedding.injective

/-- The classes can be lowered. -/
theorem of_le {l' k' : ℕ∞} (hl : l' ≤ l) (hk : k' ≤ k) : τ.IsExtensionOfClass gM l' k' ι :=
  { h with
    isCkMetric_source := h.isCkMetric_source.of_le (by exact_mod_cast hl)
    isCkMetric := h.isCkMetric.of_le (by exact_mod_cast hk) }

/-- It does not depend on the time orientation of `N`. -/
theorem congr (τ' : TimeOrientation gN) : τ'.IsExtensionOfClass gM l k ι :=
  ⟨h.setting_source, h.isCkMetric_source, h.setting, h.contMDiff, h.isEmbedding, h.val_mfderiv, h.frontier_nonempty, h.finrank_eq, h.isCkMetric⟩

end TimeOrientation.IsExtensionOfClass

variable (gM ι) in
/-- **The future boundary `∂⁺ι(N)`** (2312.07443, Definition 1.3, `:142–146`): the points `p ∈ ∂ι(N)` for which there is a smooth timelike curve `γ̃ : [-1, 0] → M`, `γ̃([-1, 0[) ⊆ ι(N)`, `γ̃(0) = p`, with
`ι⁻¹ ∘ γ̃` over `[-1, 0[` future-directed in `N`. -/
def TimeOrientation.futureBoundary (τ : TimeOrientation gN) : Set M :=
  {p | p ∈ frontier (range ι) ∧ ∃ γ' : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ γ' (Icc (-1) 0) ∧ gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ γ' 0 = p ∧
    ∃ γ : ℝ → N, τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) γ ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)}

variable (gM ι) in
/-- **The past boundary `∂⁻ι(N)`**, « defined analogously »: `ι⁻¹ ∘ γ̃` is past-directed. -/
def TimeOrientation.pastBoundary (τ : TimeOrientation gN) : Set M := τ.reverse.futureBoundary gM ι

theorem TimeOrientation.pastBoundary_reverse : τ.reverse.pastBoundary gM ι = τ.futureBoundary gM ι := by
  rw [pastBoundary, reverse_reverse]

/-- **Piecewise smooth curves give the same boundary** (1711.11380, `:85–88`, where the curve is a timelike curve, piecewise smooth): the last smooth piece of the curve is enough. -/
theorem TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve {p : M} (hp : p ∈ frontier (range ι)) {γ' : ℝ → M} (hγ' : gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ') (h0 : γ' 0 = p)
    {γ : ℝ → N} (hγ : τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) γ) (he : EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)) : p ∈ τ.futureBoundary gM ι := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨a, ha, hsm⟩ := hγ'.piecewise.left 0 (by norm_num) (-1) (by norm_num) (by norm_num)
  have hk : 0 < -a := neg_pos.2 ha.2
  have hI1 : (fun s : ℝ ↦ -a * s + 0) ⁻¹' Icc a 0 = Icc (-1) 0 := by
    ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [ha.2]
  have hI2 : (fun s : ℝ ↦ -a * s + 0) ⁻¹' Ico a 0 = Ico (-1) 0 := by
    ext s; simp only [mem_preimage, mem_Ico]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith [ha.2]
  have h1 := (hγ'.mono hn (Icc_subset_Icc_left ha.1) ordConnected_Icc ⟨a, left_mem_Icc.2 ha.2.le, 0, right_mem_Icc.2 ha.2.le, ha.2.ne⟩).comp_affine hn hk 0
  have h2 := (((isFutureDirectedCurve_iff hn).1 hγ).2.mono (Ico_subset_Ico_left ha.1) ordConnected_Ico).comp_affine hn hk 0
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ∞ (fun s : ℝ ↦ γ' (-a * s + 0)) ((fun s : ℝ ↦ -a * s + 0) ⁻¹' Icc a 0) :=
    hsm.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) fun _ hs ↦ hs
  rw [hI1] at h1 h3; rw [hI2] at h2
  refine ⟨hp, _, h3, h1, by simpa using h0, _, (isFutureDirectedCurve_iff hn).2 ⟨⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩, h2⟩, fun s hs ↦ he ?_⟩
  have : s ∈ (fun s : ℝ ↦ -a * s + 0) ⁻¹' Ico a 0 := hI2 ▸ hs
  exact ⟨ha.1.trans this.1, this.2⟩

end Def

/-- **« Past C^k-inextendible »** (Definition 1.4, `:147–150`): no C^k-extension has a past boundary point. The extensions have their model space in `Type u'` and their points in `Type v'`.

`IsExtensionOfClass` contains hypotheses on `N`. If `N` is not a setting manifold, or `gN` is not of class `C^l`, there is no extension and this is true for no reason: a theorem that concludes it must also
give `IsSettingManifold E N` and `gN.IsCkMetric l`. -/
def TimeOrientation.IsPastCkInextendible {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {gN : Metric E N} (τ : TimeOrientation gN) (l k : ℕ∞) : Prop :=
  ∀ (E' : Type u') [NormedAddCommGroup E'] [NormedSpace ℝ E'] (M : Type v') [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M] (gM : Metric E' M) (ι : N → M),
    τ.IsExtensionOfClass gM l k ι → τ.pastBoundary gM ι = ∅

/-! ### Curves that end outside `N`, and the set `Σ` -/

section Cauchy

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N] {gN : Metric E N} {τ : TimeOrientation gN}

theorem TimeOrientation.IsMetOnce.reverse {S : Set N} (h : τ.IsMetOnce ∞ S) : τ.reverse.IsMetOnce ∞ S :=
  (TimeOrientation.isMetOnce_iff_forall_timelike (by simp)).2 ((TimeOrientation.isMetOnce_iff_forall_timelike (by simp)).1 h)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **A timelike curve without past end point that stays in `I⁺(Σ)` does not exist**, `Σ` met exactly once by every inextendible timelike curve. This is « a contradiction to `Σ` being a Cauchy hypersurface »,
four times in the proof of Proposition 2.2 of 1711.11380. -/
theorem TimeOrientation.IsMetOnce.not_forall_mem_future {S : Set N} (hS : Preperfect S) (h : τ.IsMetOnce ∞ S) {J : Set ℝ} {c : ℝ → N} (hc : τ.IsPiecewiseTimelike ∞ J c)
    (hne : J.Nonempty) (hend : ∀ p, ¬ IsPastEnd J c p) (hfut : ∀ t ∈ J, ∃ z ∈ S, τ.causality.lt ⊤ z (c t)) : False := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨z, hz, hzc⟩ := hfut t₀ ht₀
  obtain ⟨t, ht, htS⟩ := h.reverse.exists_mem_of_lt hS (hc.reverse hn) (fun p hp ↦ hend p (isFutureEnd_neg.1 hp)) (t₀ := -t₀) (by simpa using ht₀) hz
    (by rw [reverse_lt_iff, neg_neg]; exact hzc)
  obtain ⟨z', hz', hz'c⟩ := hfut (-t) ht
  exact h.not_lt hS hz' htS hz'c

end Cauchy

end Lorentz
