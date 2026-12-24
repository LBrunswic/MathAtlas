import Lorentz.BoundaryGraph
import Lorentz.MinkowskiInextendible

/-!
# Sbierski's Lemma 1.8, and « future and past inextendible, then inextendible »

Programme target T-loc-flrw-c0-inextendible-both (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443,
`references/sbierski/text/sbierski2023c.txt`, a text extraction; line numbers refer to it, and the formulas were read on the PDF, page 4.

> (`:234–239`) Note that if a Lorentzian manifold is future and past C⁰-inextendible, then it is (globally) C⁰-inextendible. This follows from the following lemma, which is a reformulation of Lemma 2.17 in [13]:
> Lemma 1.8. Let (M, g) be a time-oriented Lorentzian manifold and ι : M ↪ M̃ a C⁰-extension of M. Then ∂⁺ι(M) ∪ ∂⁻ι(M) ≠ ∅.

* `TimeOrientation.IsInextendibleOfClass τ l k`: Definition 1.2 (`:126–133`), « Γ-inextendible » for `Γ = C^k`. `TimeOrientation.IsFutureCkInextendible τ l k`: Definition 1.4 (`:147–149`); the past one is in
  `Lorentz.BoundaryGraph.Extension`. `l` is the class of the metric of the spacetime.
* **`TimeOrientation.IsExtensionOfClass.boundary_nonempty`**: Lemma 1.8.
* **`TimeOrientation.IsFutureCkInextendible.isInextendibleOfClass`**: the note; `TimeOrientation.isInextendibleOfClass_iff`, with the converse.
* `TimeOrientation.IsInextendibleOfClass.isCkInextendible`: for a smooth metric, it gives the notion of 1507.00601, Definition 2.15 (`IsCkInextendible`), used for Minkowski space and the Schwarzschild spacetimes.

The proof is the one of Lemma 2.17: a timelike curve that leaves `ι(M)`, taken in the connected component of a boundary point. Its part before the exit lifts to `M`, and is future or past directed.

## Hypothesis checklist, Lemma 1.8

| paper | here |
|---|---|
| `(M, g)` time-oriented, `g ∈ C²` | ✓ any class C^l, `l = 0` included |
| `ι` a C⁰-extension (Definition 1.2) | ✓ `IsExtensionOfClass`, for every class `C^k` |
| `M`, `M̃` connected | ✓ not asked, as in Definition 1.2 |

## SCOPE (disclosed)

* Inextendible means: for extensions with a model space in `Type u'` and points in `Type v'`; the universes are free. Of the classes `Γ`, only `C^k`, `k ≤ ∞`; an extension of a stronger class is a `C⁰`-extension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {gN : Metric E N} (τ : TimeOrientation gN)

/-- **« `(N, gN)` is `C^k`-inextendible »** (2312.07443, Definition 1.2, `:125–133`): it has no `C^k`-extension. The metric of `N` is of class C^l. The extensions have their model space in `Type u'` and their points in `Type v'`.

If `N` is not a manifold of the setting, or `gN` is not of class C^l, this is true for no reason: a theorem that concludes it must give both. -/
def TimeOrientation.IsInextendibleOfClass (l k : ℕ∞) : Prop :=
  ∀ (E' : Type u') [NormedAddCommGroup E'] [NormedSpace ℝ E'] (M : Type v') [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M] (gM : Metric E' M) (ι : N → M), ¬ τ.IsExtensionOfClass gM l k ι

/-- **« Future `C^k`-inextendible »** (Definition 1.4, `:147–150`): no `C^k`-extension has a future boundary point. The disclaimer of `IsInextendibleOfClass` applies. -/
def TimeOrientation.IsFutureCkInextendible (l k : ℕ∞) : Prop :=
  ∀ (E' : Type u') [NormedAddCommGroup E'] [NormedSpace ℝ E'] (M : Type v') [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M] (gM : Metric E' M) (ι : N → M),
    τ.IsExtensionOfClass gM l k ι → τ.futureBoundary gM ι = ∅

variable {τ}

/-- **Sbierski 2312.07443, Lemma 1.8** (`:237–239`), « a reformulation of Lemma 2.17 in [13] »: an extension has a future or a past boundary point. As in Definition 1.2, neither manifold is asked to be connected. -/
theorem TimeOrientation.IsExtensionOfClass.boundary_nonempty {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
    {gM : Metric E' M} {ι : N → M} {l k : ℕ∞} (X : τ.IsExtensionOfClass gM l k ι) : (τ.futureBoundary gM ι ∪ τ.pastBoundary gM ι).Nonempty := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  haveI := X.setting_source.finiteDimensional
  haveI := X.setting_source.smooth
  haveI := X.setting.finiteDimensional
  haveI := X.setting.smooth
  haveI := X.setting.t2
  haveI : LocallyConnectedSpace E' := inferInstance
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E' M
  have hR := X.isOpenEmbedding.isOpen_range
  -- the connected component of a boundary point
  obtain ⟨p, hp⟩ := X.frontier_nonempty
  rw [hR.frontier_eq] at hp
  let C : Opens M := ⟨connectedComponent p, isOpen_connectedComponent⟩
  haveI : PreconnectedSpace C := Subtype.preconnectedSpace isPreconnected_connectedComponent
  let O : Set C := Subtype.val ⁻¹' range ι
  have hOne : O.Nonempty := by
    obtain ⟨x, hx, hxR⟩ := mem_closure_iff.1 hp.1 C C.isOpen mem_connectedComponent
    exact ⟨⟨x, hx⟩, hxR⟩
  have hOn : O ≠ univ := fun h ↦ hp.2 (h.superset (mem_univ (⟨p, mem_connectedComponent⟩ : C)))
  obtain ⟨c, hc, hcO, hc1⟩ := (gM.restrict C).exists_timelikeCurve_leaving_of_isOpen (n := ∞) hn (hR.preimage continuous_subtype_val) hOne hOn
  -- over `[-1, 0]`
  let γ' : ℝ → M := fun s ↦ (c (1 * s + 1)).1
  have hγ' : gM.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' := by
    have h1 := hc.opens_val.comp_affine hn one_pos 1
    have h2 : (fun s : ℝ ↦ 1 * s + 1) ⁻¹' Icc 0 1 = Icc (-1) 0 := by
      ext s; simp only [mem_preimage, mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rwa [h2] at h1
  have hmaps : MapsTo γ' (Ico (-1) 0) (range ι) := fun s hs ↦ hcO ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h0 : γ' 0 ∉ range ι := by
    change (c (1 * 0 + 1)).1 ∉ range ι
    rw [mul_zero, zero_add]; exact hc1
  have hne : (Ico (-1 : ℝ) 0).Nontrivial := ⟨-1, by norm_num, -1 / 2, by norm_num, by norm_num⟩
  obtain ⟨γ, hγ, he⟩ := X.isIsometricMap.exists_lift X.finrank_eq X.isEmbedding.injective hn X.contMDiff (hγ'.mono hn Ico_subset_Icc_self ordConnected_Ico hne) hmaps
  have hfr : γ' 0 ∈ frontier (range ι) := by
    rw [hR.frontier_eq]
    refine ⟨?_, h0⟩
    have hcont : ContinuousOn γ' (Icc (-1) 0) := hγ'.piecewise.continuousOn hn ordConnected_Icc
    exact closure_mono (show γ' '' Ico (-1) 0 ⊆ range ι from image_subset_iff.2 hmaps) (((hcont 0 (by norm_num)).mono Ico_subset_Icc_self).mem_closure_image (by rw [closure_Ico (by norm_num)]; norm_num))
  rcases TimeOrientation.isFutureDirectedCurve_or_isPastDirectedCurve τ hn hγ with h | h
  · exact ⟨_, .inl (TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve hfr hγ' rfl h he)⟩
  · exact ⟨_, .inr (TimeOrientation.mem_futureBoundary_of_isPiecewiseTimelikeCurve hfr hγ' rfl (TimeOrientation.isPastDirectedCurve_iff_reverse.1 h) he)⟩

/-- **« If a Lorentzian manifold is future and past `C⁰`-inextendible, then it is (globally) `C⁰`-inextendible »** (`:234–236`), for every class `C^k`. -/
theorem TimeOrientation.IsFutureCkInextendible.isInextendibleOfClass {l k : ℕ∞} (hf : TimeOrientation.IsFutureCkInextendible.{u, u', v, v'} τ l k) (hp : TimeOrientation.IsPastCkInextendible.{u, u', v, v'} τ l k) :
    TimeOrientation.IsInextendibleOfClass.{u, u', v, v'} τ l k := fun E' _ _ M _ _ _ gM ι X ↦ by
  have h := X.boundary_nonempty
  rw [hf E' M gM ι X, hp E' M gM ι X, union_empty] at h
  exact not_nonempty_empty h

/-- The converse: an inextendible spacetime is so to the future and to the past. -/
theorem TimeOrientation.isInextendibleOfClass_iff {l k : ℕ∞} : TimeOrientation.IsInextendibleOfClass.{u, u', v, v'} τ l k ↔
    TimeOrientation.IsFutureCkInextendible.{u, u', v, v'} τ l k ∧ TimeOrientation.IsPastCkInextendible.{u, u', v, v'} τ l k :=
  ⟨fun h ↦ ⟨fun E' _ _ M _ _ _ gM ι X ↦ (h E' M gM ι X).elim, fun E' _ _ M _ _ _ gM ι X ↦ (h E' M gM ι X).elim⟩, fun h ↦ h.1.isInextendibleOfClass h.2⟩

end

/-- **The notion of 1507.00601, Definition 2.15**, that of the theorems on Minkowski space and on the Schwarzschild spacetimes: it follows, for a smooth metric. -/
theorem TimeOrientation.IsInextendibleOfClass.isCkInextendible {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    {gN : Metric E N} {τ : TimeOrientation gN} {k : ℕ∞} (h : TimeOrientation.IsInextendibleOfClass.{u, u, v, v} τ ⊤ k) : τ.IsCkInextendible k := fun ⟨X⟩ ↦ h _ _ _ _ X.isCkExtension.isExtensionOfClass

end Lorentz
