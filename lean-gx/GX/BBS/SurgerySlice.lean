import GX.BBS.AcausalSlice

/-!
# A space-like slice through the interaction of `M̂`, carried to the spacetime without interaction (BBS § 7.2)

Research target `T-bbs-s7-example-slice` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N71 § 3), a step towards `bbsprop:example` (`papers/bbs/legacy/labeled/colI_v1.tex` l.3062–3071, proof l.3073–3089) with the slab of l.3053–3059. No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> Take an open deformation retract $M'\subset M$ with spacelike boundary such that $\partial_\pm C\subset\partial M'$. […] We say that $\hat M$ is obtained by a surgery on $M'$. (l.3053–3059)
>
> Let $\hat M$ be a spacetime with conical singularities homeomorphic to $S\times\mathbb R$ containing only one interaction between particles. […] Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. (l.3064–3070)

`GX.SurgeryExample.example_surgery` gives the spacetime `M⁰` without interaction and an isometry `Ψ` of `M'` less `I^±(p₀)` on `M⁰` less `I^±(p)`. Here a slice `S₀ ∋ p₀` of `M̂` is given. It is carried by `Ψ`, and the cylindrical neighbourhoods and the slabs are built in `M⁰`, which has particles only.

## Main declarations

* **`IsInteractionSlice`**, a space-like slice through an interaction `p₀`: closed; off `p₀`, edgeless and acausal for the curves of record; near `p₀`, only `p₀` in `J⁺(p₀) ∪ J⁻(p₀)`, and met by every time-like curve from `I⁻(p₀)` to `I⁺(p₀)`, all four for the own curves of `e(Σ)` (DEC-331). `mem_closedCones_iff`: `closedCones B` is `J⁺ ∪ J⁻` for these.
* **`example_slice`**, the theorem: for every `C₀ ⊆ M'` of `example_surgery` with `S₀ ⊆ M'`, and `S₀` in the closed cones of `C₀` at `p₀` only, `M'` is obtained by the surgery from an `M⁰` without interaction, second countable, in which `Ψ(S₀)` is as in `IsCarriedSlice`. Such `C₀`, `M'` exist, `M'` being `M̂` less two closed caps in a given neighbourhood of `p₀`.
* **`IsCarriedSlice`**: closed, edgeless, acausal (for the curves of record and for `≤`), through `p`, homeomorphic to `S₀`; and for all `0 < δ < r` small the tube `{|t − t₀| < δ, σ < r}` of the chart `ψ` of the surgery is cylindrical at `p`, in a slab `N₀ ≃ₜ S₀ × ℝ` of frontier `S₋ ∪ S₊`, `S± ≃ₜ S₀` being `C^∞` off the lines; tube and slab are in given neighbourhoods of `p` and of `Ψ(S₀)`.
* The steps, for any `M'`, `N` in the relation `IsSurgery`: `carried_facts`, `isAcausal_carried`, `isEdgeless_carried`, `exists_flat_isSlabFor`, `isCarriedSlice_carried`; `IsInteractionSlice.restrict`, from `M̂` to `M'`.
* **For the slab** `exists_matched`: one `Φ` for the surgery and for cylindrical neighbourhoods `C₀` of the vertex, arbitrarily small, with `C^∞` slices, that correspond by `Φ` to the tubes. `isKeyEmbedding_of_isKeyCollar`: a collar of the vertex restricts to an embedding of the key lemma.
* **Instance** `instance_slice`: all the hypotheses of `example_slice` at once, every `θ > 0`, three singular lines through the vertex of `M̂ = e(Σ) ≃ₜ ℂ × ℝ`, `S₀ ≃ₜ ℂ`. `isInteractionSlice_levelSlice`: for every `Σ` as in the key lemma, the part `levelSlice` of `e(Σ)` over `{t = t₀}` is a slice through the vertex.

## The proof

*Acausal.* The closed cones `{σ ≤ t − t₀}`, `{σ ≤ t₀ − t}` of `p` in `C` are closed in `M⁰`, because the closed caps are not in `M'`. So a future causal curve does not leave the first (`future_trap`) and does not enter the second (`past_trap`). If a causal curve between two points of `Ψ(S₀)` meets one of them, its ends are `p`, and it is constant; if not, it is a curve of `M'` that avoids `p₀`.
*Edgeless at `p`.* If a causal curve from `I⁻(p)` to `I⁺(p)` avoids `Ψ(S₀)`, so does a time-like one, by push-up in the complement. Its part between the two light cones is read in `e(Σ)` by `Φ⁻¹`; there it goes from the past light cone of `p₀` to the future one, by trapping (`exists_ownCurve`), and is replaced by a time-like curve from `I⁻(p₀)` to `I⁺(p₀)` that still avoids `S₀`, the relation `≪` being open.
*The slab.* `GX.AcausalSlice`, in the chart `ψ`.

## Hypothesis checklist

| the paper, the target | here |
|---|---|
| `M̂`, `p₀`, `Σ`, `φ` (l.3064–3069) | ✓ as in `GX.SurgeryExample.example_surgery` |
| (not printed) a space-like slice through `p₀` | ⚠ added: `IsInteractionSlice` |
| (not printed) `M̂` second countable | ⚠ added, as in `GX.AcausalSlice` |
| « homeomorphic to `S × ℝ` » (l.3064–3065) | ⚠ not asked; the `S` of the conclusion is the type of `S₀` (DEC-292) |
| « no point of `S₀` reached from the closed cones by a causal curve of `M̂ ∖ {p₀}` » (target) | ✓ dropped: not used |
| « no point of `S₀` but `p₀` in the closed cones » (target) | ✓ weakened: near `p₀` only |

## SCOPE (disclosed)

* **(a) Nothing comes back to `M̂` here**: no slab of `M̂`, no homeomorphism of an `M'` with `S × ℝ`, no retraction. This is `T-bbs-s7-example-slab`.
* **(b) The clause `cones`** follows from the others, by hand (`campaign/T-bbs-s7-example-slice/REPORT.json`); this is not compiled, so it is a hypothesis.
* **(c) `S₀` is not said to be acausal in `M̂`** for curves through `p₀`. By hand it is, for the causal curves that are own ones of `e(Σ)` at `p₀`: by `crossing`, a point `≠ p₀` of the future cone, close to `p₀`, is after a point of `S₀` by a time-like curve that avoids `p₀`, so by `acausal` no causal curve goes from it to `S₀`; dually for the past. This is not used.
* **(d)** `S₀` and `Ψ(S₀)` may be rough; the slab is about a smooth surface close to `Ψ(S₀)`, and is not said to contain it.
* **(e)** Some `M̂` have no such slice (by hand); none is built here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33). `exists_flat_isSlabFor` is the proof of `GX.AcausalSlice.exists_flat_isSlabFor_of_isAcausal` for a given chart; `bdPart_subset_photonPart` is a step of `GX.BigBangFuture.parts`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample
open GX.ParticleChart GX.SliceFlat GX.SmoothGraph GX.CylindricalRetract GX.AcausalSlice

namespace GX.SurgerySlice

universe u v

/-! ## 1. Curves of record: through an embedding of a subset, and in `𝒫_θ` -/

section Curves

variable {κ : ℝ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : SingularKStructure κ X}
  {A' : SingularKStructure κ Y} {K : Set X} {Φ : K → Y}

/-- **Curves of record on the two sides of an embedding of a subset**: a path `c` in `K` at regular points, and its
image `γ = Φ ∘ c`, are curves of record together. -/
theorem isCurve_iff_of_isEmbeddingOn (h : IsEmbeddingOn A K A' Φ) {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {c : ℝ → K} (hreg : ∀ s ∈ Icc (0 : ℝ) 1, (c s : X) ∉ A.sing) :
    A.IsCurve R (fun s => (c s : X)) ↔ A'.IsCurve R fun s => Φ (c s) := by
  have hreg' : ∀ s ∈ Icc (0 : ℝ) 1, Φ (c s) ∉ A'.sing := fun s hs k => hreg s hs ((h.sing _).1 k)
  have hcont : ContinuousOn (fun s => (c s : X)) (Icc 0 1) ↔ ContinuousOn (fun s => Φ (c s)) (Icc 0 1) :=
    (IsInducing.subtypeVal.continuousOn_iff (f := c)).symm.trans h.embedding.isInducing.continuousOn_iff
  -- near each parameter the two readings differ by one element of `G`
  have key : ContinuousOn (fun s => (c s : X)) (Icc 0 1) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ A.atlas, (c s : X) ∈ e.source →
      ∀ e' ∈ A'.atlas, Φ (c s) ∈ e'.source → ∃ δ > 0, ∀ s₁ ∈ parWin s δ, (c s₁ : X) ∈ e.source ∧ Φ (c s₁) ∈ e'.source ∧
        ∀ s₂ ∈ parWin s δ, (R (e' (Φ (c s₁)) : KAmb 2) (e' (Φ (c s₂)) : KAmb 2) ↔
          R (e (c s₁) : KAmb 2) (e (c s₂) : KAmb 2)) := by
    intro hc s hs e he hse e' he' hse'
    obtain ⟨g, hg⟩ := h.reads (c s) e he hse e' he' hse'
    have h1 : {y : K | (y : X) ∈ e.source ∧ Φ y ∈ e'.source ∧ e' (Φ y) = g • e y} ∈ 𝓝 (c s) := by
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse),
        h.embedding.continuous.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hse'), hg] with y k1 k2 k3
      exact ⟨k1, k2, k3⟩
    obtain ⟨δ, hδ, hw⟩ := exists_parWin_mapsTo ((IsInducing.subtypeVal.continuousOn_iff (f := c)).2 hc) hs h1
    refine ⟨δ, hδ, fun s₁ h₁ => ⟨(hw s₁ h₁).1, (hw s₁ h₁).2.1, fun s₂ h₂ => ?_⟩⟩
    rw [(hw s₁ h₁).2.2, (hw s₂ h₂).2.2]
    exact hR g _ _ (e (c s₁)).2
  constructor
  · intro hc
    refine ⟨hcont.1 hc.1, fun s hs _ => ?_, fun s hs hl => absurd hl.1 (hreg' s hs)⟩
    obtain ⟨e, he, ε, hε, hw⟩ := hc.2.1 s hs (hreg s hs)
    obtain ⟨e', he', hse'⟩ := A'.exists_chart (hreg' s hs)
    obtain ⟨δ, hδ, hw'⟩ := key hc.1 s hs e he (hw s (LiftedSingularHSStructure.mem_parWin_self hs hε)).1 e' he' hse'
    refine ⟨e', he', min ε δ, lt_min hε hδ, fun s₁ h₁ => ⟨(hw' s₁ (parWin_subset_of_le (min_le_right _ _) h₁)).2.1,
      fun s₂ h₂ h12 => ?_⟩⟩
    exact ((hw' s₁ (parWin_subset_of_le (min_le_right _ _) h₁)).2.2 s₂ (parWin_subset_of_le (min_le_right _ _) h₂)).2
      ((hw s₁ (parWin_subset_of_le (min_le_left _ _) h₁)).2 s₂ (parWin_subset_of_le (min_le_left _ _) h₂) h12)
  · intro hc
    refine ⟨hcont.2 hc.1, fun s hs _ => ?_, fun s hs hl => absurd hl.1 (hreg s hs)⟩
    obtain ⟨e', he', ε, hε, hw⟩ := hc.2.1 s hs (hreg' s hs)
    obtain ⟨e, he, hse⟩ := A.exists_chart (hreg s hs)
    obtain ⟨δ, hδ, hw'⟩ := key (hcont.2 hc.1) s hs e he hse e' he' (hw s (LiftedSingularHSStructure.mem_parWin_self hs hε)).1
    refine ⟨e, he, min ε δ, lt_min hε hδ, fun s₁ h₁ => ⟨(hw' s₁ (parWin_subset_of_le (min_le_right _ _) h₁)).1,
      fun s₂ h₂ h12 => ?_⟩⟩
    exact ((hw' s₁ (parWin_subset_of_le (min_le_right _ _) h₁)).2.2 s₂ (parWin_subset_of_le (min_le_right _ _) h₂)).1
      ((hw s₁ (parWin_subset_of_le (min_le_left _ _) h₁)).2 s₂ (parWin_subset_of_le (min_le_left _ _) h₂) h12)

end Curves

section Particle

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N}
  {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {t₀ : ℝ}

/-- **The ends of a causal curve of record in the source of a chart into `𝒫_θ`** satisfy `d ≤ t′ − t`; `d < t′ − t` for
a time-like one. -/
theorem dist_le_of_isCurve (hψ : A₀.IsIso (particleStructure θ) ψ) {γ : ℝ → N} (hs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.source) :
    (A₀.IsCurve (KLe (-1)) γ → dist (ψ (γ 0)).2 (ψ (γ 1)).2 ≤ (ψ (γ 1)).1 - (ψ (γ 0)).1) ∧
      (A₀.IsCurve (KLt (-1)) γ → dist (ψ (γ 0)).2 (ψ (γ 1)).2 < (ψ (γ 1)).1 - (ψ (γ 0)).1) := by
  have hC := (eq_staticCausality_iff (θ := θ)).2 rfl
  exact ⟨fun hγ => Causal.staticCausality.le_top_iff.1 ((le_iff_of_toPrecausality hC ⊤ _ _).2
      (.single ⟨ψ ∘ γ, hψ.isCurve (isKInvariant_kle _) hγ hs, fun _ _ => trivial, rfl, rfl⟩)),
    fun hγ => Causal.staticCausality.lt_top_iff.1 ((lt_iff_of_toPrecausality hC ⊤ _ _).2
      (.single ⟨ψ ∘ γ, hψ.isCurve (isKInvariant_klt _) hγ hs, fun _ _ => trivial, rfl, rfl⟩))⟩

/-- The same between two parameters. -/
theorem dist_le_of_isCurve_sub (hψ : A₀.IsIso (particleStructure θ) ψ) {γ : ℝ → N} (hγ : A₀.IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (hs : ∀ s ∈ Icc a b, γ s ∈ ψ.source) :
    dist (ψ (γ a)).2 (ψ (γ b)).2 ≤ (ψ (γ b)).1 - (ψ (γ a)).1 := by
  have := (dist_le_of_isCurve hψ (γ := fun s => γ (a + (b - a) * s)) fun s hs' => hs _
    ⟨by nlinarith [hs'.1], by nlinarith [hs'.2]⟩).1 (hγ.comp_affine ha hab hb)
  simpa using this

omit hθ0 in
theorem rad_le_add_dist (y z : SphHemiCone θ) : rad z ≤ rad y + dist y z := by
  show dist apex z ≤ dist apex y + dist y z; exact dist_triangle _ _ _

/-- **A closed cone of `p` in `C` is not left**: `ψ.source ∩ {σ ≤ t − t₀}`, if closed in `N`, contains a future causal
curve from the time it contains one of its points. This is where the closed caps are not in `N`. -/
theorem future_trap (hψ : A₀.IsIso (particleStructure θ) ψ) (hcl : IsClosed (ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀}))
    {γ : ℝ → N} (hγ : A₀.IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : γ a ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀}) : γ b ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := by
  set J := ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀}
  have hc : ContinuousOn γ (Icc a b) := hγ.1.mono (Icc_subset_Icc ha hb)
  have key : Icc a b ⊆ γ ⁻¹' J := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ h fun s hs y hy => ?_
    · rw [inter_comm]; exact hc.preimage_isClosed_of_isClosed isClosed_Icc hcl
    obtain ⟨δ, hδ, hw⟩ := exists_parWin_mapsTo hγ.1 (s := s) ⟨ha.trans hs.2.1, hs.2.2.le.trans hb⟩
      (ψ.open_source.mem_nhds hs.1.1)
    have hy' : s < y := hy
    have hz : s < min (min y b) (s + δ / 2) := lt_min (lt_min hy' hs.2.2) (by linarith)
    have z1 : min (min y b) (s + δ / 2) ≤ y := (min_le_left _ _).trans (min_le_left _ _)
    have z2 : min (min y b) (s + δ / 2) ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have z3 : min (min y b) (s + δ / 2) ≤ s + δ / 2 := min_le_right _ _
    have hsrc : ∀ u ∈ Icc s (min (min y b) (s + δ / 2)), γ u ∈ ψ.source := fun u hu =>
      hw u ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hu.1, hs.2.1], by linarith [hu.2]⟩
    refine ⟨_, ⟨hsrc _ (right_mem_Icc.2 hz.le), ?_⟩, hz, z1⟩
    have h1 := dist_le_of_isCurve_sub hψ hγ (ha.trans hs.2.1) hz (z2.trans hb) hsrc
    have h2 := rad_le_add_dist (ψ (γ s)).2 (ψ (γ (min (min y b) (s + δ / 2)))).2
    have h3 : rad (ψ (γ s)).2 ≤ (ψ (γ s)).1 - t₀ := hs.1.2
    show rad _ ≤ _ - t₀
    linarith
  exact key (right_mem_Icc.2 hab)

/-- The past closed cone is not entered. -/
theorem past_trap (hψ : A₀.IsIso (particleStructure θ) ψ) (hcl : IsClosed (ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1}))
    {γ : ℝ → N} (hγ : A₀.IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : γ b ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1}) : γ a ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := by
  set J := ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1}
  have hm : ∀ s ∈ Icc (-b) (-a), -s ∈ Icc a b := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s => γ (-s)) (Icc (-b) (-a)) :=
    (hγ.1.mono (Icc_subset_Icc ha hb)).comp continuousOn_neg hm
  have key : Icc (-b) (-a) ⊆ (fun s => γ (-s)) ⁻¹' J := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simpa using h) fun s hs y hy => ?_
    · rw [inter_comm]; exact hc.preimage_isClosed_of_isClosed isClosed_Icc hcl
    have hs1 := hs.2.1
    have hs2 := hs.2.2
    obtain ⟨δ, hδ, hw⟩ := exists_parWin_mapsTo hγ.1 (s := -s) ⟨by linarith, by linarith⟩ (ψ.open_source.mem_nhds hs.1.1)
    have hy' : s < y := hy
    have hz : s < min (min y (-a)) (s + δ / 2) := lt_min (lt_min hy' hs.2.2) (by linarith)
    have z1 : min (min y (-a)) (s + δ / 2) ≤ y := (min_le_left _ _).trans (min_le_left _ _)
    have z2 : min (min y (-a)) (s + δ / 2) ≤ -a := (min_le_left _ _).trans (min_le_right _ _)
    have z3 : min (min y (-a)) (s + δ / 2) ≤ s + δ / 2 := min_le_right _ _
    have hsrc : ∀ u ∈ Icc (-min (min y (-a)) (s + δ / 2)) (-s), γ u ∈ ψ.source := fun u hu =>
      hw u ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨_, ⟨hsrc _ (left_mem_Icc.2 (by linarith)), ?_⟩, hz, z1⟩
    have h1 := dist_le_of_isCurve_sub hψ hγ (a := -min (min y (-a)) (s + δ / 2)) (b := -s) (by linarith) (by linarith)
      (by linarith) hsrc
    have h2 := rad_le_add_dist (ψ (γ (-s))).2 (ψ (γ (-min (min y (-a)) (s + δ / 2)))).2
    have h3 : rad (ψ (γ (-s))).2 ≤ t₀ - (ψ (γ (-s))).1 := hs.1.2
    rw [dist_comm] at h2
    show rad _ ≤ t₀ - _
    linarith
  simpa using key (right_mem_Icc.2 (neg_le_neg hab))

/-- **The part of a path between the two closed cones.** `u = t − t₀`, `ρ = σ ≥ 0` along a path from `{σ < t₀ − t}` to
`{σ < t − t₀}` that avoids `p`: it leaves the past cone for the last time at `a`, and is first in the future cone, after
`a`, at `b > a`. -/
theorem exists_between {U ρ : ℝ → ℝ} (hu : ContinuousOn U (Icc 0 1)) (hρ : ContinuousOn ρ (Icc 0 1)) (h0 : U 0 + ρ 0 < 0)
    (h1 : 0 < U 1 - ρ 1) (hpos : ∀ s, 0 ≤ ρ s) (hne : ∀ s ∈ Icc (0 : ℝ) 1, ¬ (U s = 0 ∧ ρ s = 0)) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ U a = -ρ a ∧ U b = ρ b ∧ ∀ s ∈ Ioo a b, |U s| < ρ s := by
  have hf := hu.add hρ
  have hg := hu.sub hρ
  have k1 : IsClosed (Icc (0 : ℝ) 1 ∩ (fun s => U s + ρ s) ⁻¹' Iic 0) := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  obtain ⟨a, ⟨ha, ha0⟩, hamax⟩ := (isCompact_Icc.of_isClosed_subset k1 inter_subset_left).exists_isGreatest
    ⟨0, ⟨le_rfl, zero_le_one⟩, h0.le⟩
  have ha0 : U a + ρ a ≤ 0 := ha0
  have hafter : ∀ s ∈ Icc (0 : ℝ) 1, a < s → 0 < U s + ρ s := fun s hs h => by
    by_contra hn; exact h.not_ge (hamax ⟨hs, not_lt.1 hn⟩)
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne ha.2 ?_
    rintro rfl
    linarith [hpos 1]
  have hsub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc ha.1 le_rfl
  have haeq : U a + ρ a = 0 := by
    refine le_antisymm ha0 (not_lt.1 fun hn => ?_)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ha1.le (hf.mono hsub)
      (show (0 : ℝ) ∈ Icc (U a + ρ a) (U 1 + ρ 1) from ⟨hn.le, by linarith [hpos 1]⟩)
    have hs0 : U s + ρ s = 0 := hs0
    rcases hs.1.eq_or_lt with h | h
    · rw [← h] at hs0; linarith
    · linarith [hafter s (hsub hs) h]
  have k2 : IsClosed (Icc a 1 ∩ (fun s => U s - ρ s) ⁻¹' Ici 0) := (hg.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  obtain ⟨b, ⟨hb, hb0⟩, hbmin⟩ := (isCompact_Icc.of_isClosed_subset k2 inter_subset_left).exists_isLeast
    ⟨1, ⟨ha1.le, le_rfl⟩, h1.le⟩
  have hb0 : 0 ≤ U b - ρ b := hb0
  have hga : U a - ρ a < 0 := by
    by_contra hn
    have := hpos a
    exact hne a ha ⟨by linarith, by linarith⟩
  have hab : a < b := lt_of_le_of_ne hb.1 fun h => by rw [← h] at hb0; linarith
  have hbefore : ∀ s ∈ Icc a 1, s < b → U s - ρ s < 0 := fun s hs h => by
    by_contra hn; exact h.not_ge (hbmin ⟨hs, not_lt.1 hn⟩)
  have hbeq : U b - ρ b = 0 := by
    refine le_antisymm (not_lt.1 fun hn => ?_) hb0
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc hab.le (hg.mono ((Icc_subset_Icc le_rfl hb.2).trans hsub))
      (show (0 : ℝ) ∈ Icc (U a - ρ a) (U b - ρ b) from ⟨hga.le, hn.le⟩)
    have hs0 : U s - ρ s = 0 := hs0
    rcases hs.2.eq_or_lt with h | h
    · rw [h] at hs0; linarith
    · linarith [hbefore s ⟨hs.1, hs.2.trans hb.2⟩ h]
  refine ⟨a, b, ha.1, hab, hb.2, by linarith, by linarith, fun s hs => abs_lt.2 ⟨?_, ?_⟩⟩
  · linarith [hafter s ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩ hs.1]
  · linarith [hbefore s ⟨hs.1.le, hs.2.le.trans hb.2⟩ hs.2]

end Particle

/-! ## 2. From the light cones of the vertex into its past and its future -/

section Vertex

variable {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}

/-- On a sphere as in the key lemma, a photon of sign `b` is a limit of points of the hyperbolic part of sign `b`. -/
theorem bdPart_subset_closure {A : SingularHSStructure S} (hA : IsRegularSphere A) {b : Bool} {σ : S} (hσ : σ ∈ A.photonPart)
    (h : σ ∈ PhotonSides.bdPart A b) : σ ∈ closure (A.hypPart b) := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
  have hsub : ∀ b, ∀ H ∈ A.hypRegions b, H ⊆ A.hypPart b := fun b H hH => by
    obtain ⟨p, -, rfl⟩ := hH; exact connectedComponentIn_subset _ _
  have hm : closure Hm ⊆ closure (A.hypPart false) := closure_mono (hsub false Hm (by rw [hP.past]; rfl))
  have hp : closure Hp ⊆ closure (A.hypPart true) := closure_mono (hsub true Hp (by rw [hP.future]; rfl))
  obtain ⟨V, hV, hd⟩ := PhotonSides.exists_nhds_disjoint_hypPart h
  have key : ∀ b', σ ∈ closure (A.hypPart b') → b' = b := fun b' h' => by
    by_contra hne
    have : b' = !b := by cases b <;> cases b' <;> simp_all
    obtain ⟨y, h1, h2⟩ := mem_closure_iff_nhds.1 h' V hV
    exact disjoint_left.1 hd h1 (this ▸ h2)
  rw [hP.photons] at hσ
  rcases hσ with h1 | h1
  · have h2 := hm (frontier_subset_closure (hP.frontier_past ▸ h1))
    rwa [key _ h2] at h2
  · have h2 := hp (frontier_subset_closure (hP.frontier_future ▸ h1))
    rwa [key _ h2] at h2

/-- A point of the light cone of the vertex, the vertex excepted, has a sign `b`: it is in the closed cone of sign `b`,
and a limit of points of the open one. -/
theorem exists_sign (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S)))
    {z : Susp S} (h1 : z ∈ offFutures B x) (h2 : z ∈ closedCones B) (hne : z ≠ x) :
    ∃ b, z ∈ B.causHull b ∧ z ∈ closure (suspCone (B.toSingular.hypPart b)) := by
  rw [offFutures, B.compl_ownChron_vertex hB hx] at h1
  obtain ⟨hr, h3⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 (h1.resolve_left hne)
  have h4 : z.dir ∈ B.toSingular.photonPart := h3.resolve_left fun h => h2 (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h⟩)
  obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hB.isSingularHSSurface h4
  refine ⟨b, Or.inr (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, Or.inr hb⟩), ?_⟩
  have h5 : MapsTo (fun σ : S => Susp.mk (σ, z.r)) (B.toSingular.hypPart b) (suspCone (B.toSingular.hypPart b)) :=
    fun τ hτ => ⟨(τ, z.r), ⟨hτ, hr⟩, rfl⟩
  have := map_mem_closure (Susp.continuous_mk_left z.r) (bdPart_subset_closure hA h4 hb) h5
  rwa [Susp.mk_dir_r] at this

/-- The closed cones of the vertex do not meet `e(dS²(Σ))`. -/
theorem notMem_causHull (B : LiftedSingularHSStructure S) {z : Susp S} (hz : z ∈ suspCone B.toSingular.dsPart) (b : Bool) : z ∉ B.causHull b := by
  obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
  rintro (h | h)
  · exact Susp.notMem_O_iff.2 h1 h
  · exact disjoint_left.1 (B.disjoint_causPart_dsPart b) (LiftedSingularHSStructure.mem_suspCone_iff.1 h).2 h2

/-- **A time-like curve between the two light cones, through `e(dS²(Σ))`, is replaced by an own time-like curve of
`e(Σ)` from `I⁻(x)` to `I⁺(x)`** in any given open set of regular points that contains it. It goes from the past light
cone to the future one: a curve that starts on the future light cone does not enter `e(dS²(Σ))`. -/
theorem exists_ownCurve (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S)))
    {c : ℝ → Susp S} (hc : (B.kSuspStructure (-1)).IsCurve (KLt (-1)) c) (E : Opens (Susp S)) (hE : ∀ z ∈ E, z ∉ (B.kSuspStructure (-1)).sing)
    (hcE : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ E) (hoff : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ offFutures B x) (h0 : c 0 ∈ closedCones B) (h1 : c 1 ∈ closedCones B)
    (hm : ∀ s ∈ Ioo (0 : ℝ) 1, c s ∈ suspCone B.toSingular.dsPart) :
    ∃ Γ, B.IsOwnCurve (-1) (KLt (-1)) Γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ E) ∧ Γ 0 ∈ B.ownChronPast (-1) x ∧ Γ 1 ∈ B.ownChronFuture (-1) x := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ih : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hO : ∀ z ∈ E, z ∉ (Susp.O : Set (Susp S)) := fun z hz h => hE z hz (Or.inl h)
  have hown : B.IsOwnCurve (-1) (KLe (-1)) c :=
    ((B.isOwnCurve_iff_isCurve fun s hs => hO _ (hcE s hs)).2 hc).mono fun _ _ => KLt.kle
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, c s ≠ x := fun s hs h => hO _ (hcE s hs) (h ▸ hx)
  -- the signs of the two ends
  have k0 : c 0 ∈ closure (suspCone (B.toSingular.hypPart false)) := by
    obtain ⟨b, h2, h3⟩ := exists_sign hB hA hx (hoff 0 i0) h0 (hne 0 i0)
    cases b
    · exact h3
    · exact absurd (hown.mem_causHull_future hB i0 ⟨ih.1.le, ih.2.le⟩ ih.1.le h2) (notMem_causHull B (hm _ ih) _)
  have k1 : c 1 ∈ closure (suspCone (B.toSingular.hypPart true)) := by
    obtain ⟨b, h2, h3⟩ := exists_sign hB hA hx (hoff 1 i1) h1 (hne 1 i1)
    cases b
    · exact absurd (hown.mem_causHull_past hB i1 ⟨ih.1.le, ih.2.le⟩ ih.2.le h2) (notMem_causHull B (hm _ ih) _)
    · exact h3
  -- the relation of record in `E`, whose futures and pasts are open
  set A' := (B.kSuspStructure (-1)).restrictOpens E
  have hA' : A'.IsParticleStructure := fun z hz => absurd hz (hE z z.2)
  set C := A'.adsParticleCausality hA'
  have hC : C.toPrecausality = A'.precausality := A'.adsParticleCausality_toPrecausality hA'
  have hlt : C.lt ⊤ ⟨c 0, hcE 0 i0⟩ ⟨c 1, hcE 1 i1⟩ := by
    rw [lt_iff_of_toPrecausality hC, transGen_curveJoin_restrictOpens_iff (isKInvariant_klt _)]
    exact .single ⟨c, hc, fun s hs => ⟨⟨c s, hcE s hs⟩, trivial, rfl⟩, rfl, rfl⟩
  have step : ∀ {W : Set E} {z : E} {H : Set (Susp S)}, IsOpen W → z ∈ W → (z : Susp S) ∈ closure H → ∃ y ∈ W, (y : Susp S) ∈ H := by
    intro W z H hW hz hH
    obtain ⟨_, ⟨y, hy, rfl⟩, h3⟩ := mem_closure_iff.1 hH _ (E.isOpen.isOpenMap_subtype_val _ hW) ⟨z, hz, rfl⟩
    exact ⟨y, hy, h3⟩
  obtain ⟨y, hy, hyP⟩ := step (C.isOpen_lt_left ⊤ ⟨c 1, hcE 1 i1⟩) hlt k0
  obtain ⟨y', hy', hyF⟩ := step (C.isOpen_lt_right ⊤ y) hy k1
  obtain ⟨γ, hγ, -, h2, h3⟩ := curveJoin_of_lt hC hy'
  have hγ' := (isCurve_restrictOpens_iff (isKInvariant_klt _)).1 hγ
  refine ⟨_, (B.isOwnCurve_iff_isCurve fun s _ => hO _ (γ s).2).2 hγ', fun s _ => (γ s).2, ?_, ?_⟩
  · rw [B.ownChronPast_vertex hB hx]; show (γ 0 : Susp S) ∈ _; rw [h2]; exact hyP
  · rw [B.ownChronFuture_vertex hB hx]; show (γ 1 : Susp S) ∈ _; rw [h3]; exact hyF

end Vertex

/-! ## 3. A slice through an interaction, and its image in the spacetime without interaction -/

section Slice

variable {S : Type v} [TopologicalSpace S]

/-- **A space-like slice through an interaction `p₀`** of a singular AdS spacetime, `φ` an isometry of a neighbourhood of `p₀` on an open part of `e(Σ)`.
* `closed`, `mem`; `edgeless`, `acausal`: `S₀ ∖ {p₀}` is edgeless, and no non-trivial future causal curve of record that avoids `p₀` joins two points of `S₀`;
* at `p₀`, where the curves of record have no clause, the own causal curves of `e(Σ)` are used: `cones`, near `p₀` the slice has only `p₀` in the closed cones `J⁺(p₀) ∪ J⁻(p₀)` (`mem_closedCones_iff`); `crossing`, near `p₀` every own time-like curve from `I⁻(p₀)` to `I⁺(p₀)` meets it.
Nothing is asked of a tangent plane. -/
structure IsInteractionSlice {M : Type*} [TopologicalSpace M] (A : SingularKStructure (-1) M) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)) (p₀ : M) (S₀ : Set M) : Prop where
  closed : IsClosed S₀
  mem : p₀ ∈ S₀
  edgeless : A.IsEdgeless (S₀ \ {p₀})
  acausal : A.IsAcausalIn {p₀}ᶜ S₀
  cones : ∀ᶠ y in 𝓝 p₀, y ∈ S₀ → φ y ∈ closedCones B → y = p₀
  crossing : ∃ O ∈ 𝓝 (φ p₀), ∀ Γ, B.IsOwnCurve (-1) (KLt (-1)) Γ → (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ O) → Γ 0 ∈ B.ownChronPast (-1) (φ p₀) → Γ 1 ∈ B.ownChronFuture (-1) (φ p₀) →
    ∃ s ∈ Icc (0 : ℝ) 1, Γ s ∈ φ '' (S₀ ∩ φ.source)

/-- The closed cones of the vertex are `J⁺(x) ∪ J⁻(x)` for the own causal curves. -/
theorem mem_closedCones_iff {B : LiftedSingularHSStructure S} {x : Susp S} (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) {z : Susp S} :
    z ∈ closedCones B ↔ z ∈ B.ownCausalFuture (-1) x ∪ B.ownCausalPast (-1) x := by
  constructor
  · intro h
    rw [B.ownCausalFuture_vertex hB hx, B.ownCausalPast_vertex hB hx]
    by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · exact Or.inl (Or.inl (Susp.eq_of_mem_O hz hx))
    have hr := Susp.notMem_O_iff.1 hz
    have key : ∀ b, z.dir ∈ B.causPart b → z ∈ suspCone (B.causPart b) := fun b h => LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h⟩
    rcases B.toSingular.mem_parts z.dir with h1 | h1 | h1 | h1
    · exact Or.inl (Or.inr (key true (Or.inl h1)))
    · exact Or.inr (Or.inr (key false (Or.inl h1)))
    · exact absurd (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, h1⟩) h
    · obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hB.isSingularHSSurface h1
      cases b
      · exact Or.inr (Or.inr (key false (Or.inr hb)))
      · exact Or.inl (Or.inr (key true (Or.inr hb)))
  · intro h hz
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.notMem_ownCausal_of_dsPart hB (-1) hx hz
    exact h.elim h1 h2

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {N : Type u} {M' : Type u} [TopologicalSpace N] [TopologicalSpace M'] {A₀ : SingularKStructure (-1) N}
  {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)}
  {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N} {p₀ : M'} {S₀ : Set M'}

/-- **The image of the slice** in the spacetime from which `M'` is obtained by the surgery. -/
def carried (Ψ : offCones B x φ → N) (S₀ : Set M') : Set N := Ψ '' {y | (y : M') ∈ S₀}

/-- The two closed cones of `p` in `C`, each closed in `N`. -/
theorem isClosed_half (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) :
    IsClosed (ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀}) ∧ IsClosed (ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1}) := by
  have hc : ContinuousOn ψ (ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀) := ψ.continuousOn.mono inter_subset_left
  have r : Continuous fun w : ParticleSpace θ => rad w.2 := continuous_rad.comp continuous_snd
  constructor
  · have h1 := hc.preimage_isClosed_of_isClosed h.closed (isClosed_le r (continuous_fst.sub continuous_const) : IsClosed {w : ParticleSpace θ | rad w.2 ≤ w.1 - t₀})
    convert h1 using 1
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, (show rad _ ≤ |_| from (show rad _ ≤ _ from hz.2).trans (le_abs_self _))⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  · have h1 := hc.preimage_isClosed_of_isClosed h.closed (isClosed_le r (continuous_const.sub continuous_fst) : IsClosed {w : ParticleSpace θ | rad w.2 ≤ t₀ - w.1})
    convert h1 using 1
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, (show rad (ψ z).2 ≤ |(ψ z).1 - t₀| from (show rad (ψ z).2 ≤ t₀ - (ψ z).1 from hz.2).trans (by rw [abs_sub_comm]; exact le_abs_self _))⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩

section Facts

variable (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (hp₀ : p₀ ∈ φ.source) (hφp : φ p₀ = x)
  (hcone : ∀ y ∈ S₀, y ∈ φ.source → φ y ∈ closedCones B → y = p₀)
include hB hx h hp₀ hφp

/-- `p₀` is off the open cones, and goes to `p`. -/
theorem vertex_facts : ∃ hv : p₀ ∈ offCones B x φ, Ψ ⟨p₀, hv⟩ = ψ.symm (t₀, apex) := by
  have hv : p₀ ∈ offCones B x φ := fun k => k.2 (by rw [hφp]; exact vertex_mem_offFutures hB hx)
  exact ⟨hv, h.map_vertex ⟨p₀, hv⟩ (show p₀ = φ.symm x by subst hφp; exact (φ.left_inv hp₀).symm)⟩

include hcone

/-- The slice is off the open cones, and its image has only `p` in the closed cones of `p` in `C`. -/
theorem slice_facts : S₀ ⊆ offCones B x φ ∧ ∀ z ∈ carried Ψ S₀, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex) := by
  constructor
  · rintro y hy ⟨h1, h2⟩
    have := hcone y hy h1 (compl_offFutures_subset hB hx h2)
    rw [mem_preimage, this, hφp] at h2
    exact h2 (vertex_mem_offFutures hB hx)
  · rintro _ ⟨y, hy, rfl⟩ h1 h2
    have h3 := (h.source_iff y).1 h1
    obtain ⟨h4, h5⟩ := h.reads y h3
    rw [h5, h.key.cone] at h2
    have h6 := hcone y hy h3 h2
    obtain ⟨hv, h7⟩ := vertex_facts hB hx h hp₀ hφp
    rw [← h7]; exact congrArg Ψ (Subtype.ext h6)

/-- **The image is closed, contains `p`, and is homeomorphic to the slice.** -/
theorem carried_facts (hcl : IsClosed S₀) (hmem : p₀ ∈ S₀) : IsClosed (carried Ψ S₀) ∧ ψ.symm (t₀, apex) ∈ carried Ψ S₀ ∧ Nonempty (carried Ψ S₀ ≃ₜ S₀) := by
  obtain ⟨hv, h7⟩ := vertex_facts hB hx h hp₀ hφp
  have hsub := (slice_facts hB hx h hp₀ hφp hcone).1
  refine ⟨?_, ⟨⟨p₀, hv⟩, hmem, h7⟩, ⟨?_⟩⟩
  · have h1 : IsClosed (range Ψ) := by
      rw [h.range]; exact (ψ.isOpen_inter_preimage (isOpen_particleCones θ t₀)).isClosed_compl
    exact (IsClosedEmbedding.mk h.emb.embedding h1).isClosedMap _ (hcl.preimage continuous_subtype_val)
  · exact (h.emb.embedding.homeomorphImage _).symm.trans
      { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, hsub y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }

/-- **The image is acausal for the curves of record.** -/
theorem isAcausal_carried (hA : IsRegularSphere B.toSingular) (hac : A'.IsAcausalIn {p₀}ᶜ S₀) : A₀.IsAcausal (carried Ψ S₀) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hsub, hJ⟩ := slice_facts hB hx h hp₀ hφp hcone
  obtain ⟨cF, cP⟩ := isClosed_half h
  have hpt := h.mem
  rintro γ hγ - g0 g1 ⟨s, hs, hne⟩
  -- the point `p` is in both closed cones
  have pF : ∀ u, γ u = ψ.symm (t₀, apex) → γ u ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} ∧ γ u ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := fun u hu => by
    have e : ψ (γ u) = (t₀, apex) := by rw [hu, ψ.right_inv hpt]
    have hr : rad (apex : SphHemiCone θ) = 0 := dist_self _
    refine ⟨⟨hu ▸ ψ.map_target hpt, ?_⟩, hu ▸ ψ.map_target hpt, ?_⟩ <;> rw [mem_preimage, e] <;> show rad _ ≤ _ <;> rw [hr, sub_self]
  -- a curve with both ends at `p` is constant
  have pin : γ 0 = ψ.symm (t₀, apex) → γ 1 = ψ.symm (t₀, apex) → False := fun e0 e1 => by
    have key : ∀ u ∈ Icc (0 : ℝ) 1, γ u = ψ.symm (t₀, apex) := fun u hu => by
      have a1 := future_trap h.iso cF hγ le_rfl hu.1 hu.2 (pF 0 e0).1
      have a2 := past_trap h.iso cP hγ hu.1 hu.2 le_rfl (pF 1 e1).2
      have b1 : rad (ψ (γ u)).2 ≤ (ψ (γ u)).1 - t₀ := a1.2
      have b2 : rad (ψ (γ u)).2 ≤ t₀ - (ψ (γ u)).1 := a2.2
      have b3 := rad_nonneg (ψ (γ u)).2
      have e : ψ (γ u) = (t₀, apex) := Prod.ext (by show _ = t₀; linarith) (rad_eq_zero.1 (by linarith))
      rw [← e, ψ.left_inv a1.1]
    exact hne ((key s hs).trans (key 0 i0).symm)
  by_cases hmeet : ∃ u ∈ Icc (0 : ℝ) 1, γ u ∈ ψ.source ∩ ψ ⁻¹' closedParticleCones θ t₀
  · obtain ⟨u, hu, hu1, hu2⟩ := hmeet
    have hu2 : rad (ψ (γ u)).2 ≤ |(ψ (γ u)).1 - t₀| := hu2
    rcases le_total 0 ((ψ (γ u)).1 - t₀) with hsg | hsg
    · rw [abs_of_nonneg hsg] at hu2
      have a1 := future_trap h.iso cF hγ hu.1 hu.2 le_rfl ⟨hu1, hu2⟩
      have e1 := hJ _ g1 a1.1 (show rad _ ≤ |_| from a1.2.trans (le_abs_self _))
      have a0 := past_trap h.iso cP hγ le_rfl zero_le_one le_rfl (pF 1 e1).2
      exact pin (hJ _ g0 a0.1 (show rad _ ≤ |_| from a0.2.trans (by rw [abs_sub_comm]; exact le_abs_self _))) e1
    · rw [abs_of_nonpos hsg, neg_sub] at hu2
      have a0 := past_trap h.iso cP hγ le_rfl hu.1 hu.2 ⟨hu1, hu2⟩
      have e0 := hJ _ g0 a0.1 (show rad _ ≤ |_| from a0.2.trans (by rw [abs_sub_comm]; exact le_abs_self _))
      have a1 := future_trap h.iso cF hγ le_rfl zero_le_one le_rfl (pF 0 e0).1
      exact pin e0 (hJ _ g1 a1.1 (show rad _ ≤ |_| from a1.2.trans (le_abs_self _)))
  · -- off the cones it is a curve of `M'` that avoids `p₀`
    push Not at hmeet
    obtain ⟨Ξ, s1, s2, s3, s4⟩ := h.exists_isIso hB hA hx
    have ht : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ Ξ.target := fun u hu => by rw [s2]; exact hmeet u hu
    obtain ⟨c1, c2⟩ := s4.isCurve_symm_comp (isKInvariant_kle (-1)) (subset_refl Ξ.source) hγ fun u hu => by
      rw [Ξ.image_source_eq_target]; exact ht u hu
    have hend : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ carried Ψ S₀ → Ξ.symm (γ u) ∈ S₀ := by
      rintro u hu ⟨y, hy, e⟩
      have h1 : (y : M') ∈ (φ.source ∩ φ ⁻¹' closedCones B)ᶜ := by
        rintro ⟨k1, k2⟩
        obtain ⟨k3, k4⟩ := h.reads y k1
        refine hmeet u hu ⟨e ▸ (h.source_iff y).2 k1, ?_⟩
        rw [mem_preimage, ← e, k4, h.key.cone]; exact k2
      rw [← e, ← s3 y h1, Ξ.left_inv (by rw [s1]; exact h1)]; exact hy
    refine hac _ c1 (fun u hu e => ?_) (hend 0 i0 g0) (hend 1 i1 g1) ⟨s, hs, fun e => hne ?_⟩
    · have h1 := (c2 u hu).1
      rw [s1, show Ξ.symm (γ u) = p₀ from e] at h1
      exact h1 ⟨hp₀, by rw [mem_preimage, hφp]; exact mem_closedCones_of_eq_vertex hx⟩
    · rw [← (c2 s hs).2, ← (c2 0 i0).2]; exact congrArg Ξ e

omit hcone hB hx h hp₀ hφp in
/-- **The image is edgeless**, `N` without interaction. Off `p` this is « edgeless » off `p₀`, carried by the isometry. At `p`, a causal curve from `I⁻(p)` to `I⁺(p)` that avoided the image would
give, between the light cones of `p`, a time-like curve of `e(Σ)` between those of `p₀`, hence one from `I⁻(p₀)` to `I⁺(p₀)` that avoids the slice. -/
theorem isEdgeless_carried (hA : IsRegularSphere B.toSingular) (hB : IsLiftedSingularHSSurface S B) (hx : φ p₀ ∈ (Susp.O : Set (Susp S))) {Φ : offFutures B (φ p₀) → ParticleSpace θ} {Ψ : offCones B (φ p₀) φ → N}
    (h : IsSurgery A₀ ψ A' φ B (φ p₀) t₀ Φ Ψ) (hN : A₀.IsParticleStructure) (hp₀ : p₀ ∈ φ.source) (hcone : ∀ y ∈ S₀, y ∈ φ.source → φ y ∈ closedCones B → y = p₀) (hS : IsInteractionSlice A' B φ p₀ S₀) :
    A₀.IsEdgeless (carried Ψ S₀) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hsub, hJ⟩ := slice_facts hB hx h hp₀ rfl hcone
  obtain ⟨hcl, hpS, -⟩ := carried_facts hB hx h hp₀ rfl hcone hS.closed hS.mem
  obtain ⟨hv, hΨp⟩ := vertex_facts hB hx h hp₀ rfl
  refine ⟨(isAcausal_carried hB hx h hp₀ rfl hcone hA hS.acausal).isAchronal.isLocallyAchronal, ?_⟩
  rintro z ⟨y, hy, rfl⟩
  by_cases hyp : (y : M') = p₀
  swap
  · obtain ⟨Ξ, s1, s2, s3, s4⟩ := h.exists_isIso hB hA hx
    have h1 : S₀ \ {p₀} ⊆ Ξ.source := fun w hw => by rw [s1]; exact fun k => hw.2 (hcone w hw.1 k.1 k.2)
    have h2 := h1 ⟨hy, hyp⟩
    have e : ∀ w (hw : w ∈ S₀ \ {p₀}), Ξ w = Ψ ⟨w, hsub hw.1⟩ := fun w hw => s3 ⟨w, hsub hw.1⟩ (s1 ▸ h1 hw)
    obtain ⟨U, hU, hE⟩ := (s4.isEdgeless_image h1 hS.edgeless).2 (Ψ y) ⟨y, ⟨hy, hyp⟩, e y ⟨hy, hyp⟩⟩
    refine ⟨U, hU, fun γ g1 g2 g3 g4 => ?_⟩
    obtain ⟨s, hs, w, hw, e'⟩ := hE γ g1 g2 g3 g4
    exact ⟨s, hs, ⟨w, hsub hw.1⟩, hw.1, by rw [← e w hw, e']⟩
  obtain rfl : y = ⟨p₀, hv⟩ := Subtype.ext hyp
  rw [hΨp]
  set p := ψ.symm (t₀, apex) with hp
  have hps : p ∈ ψ.source := ψ.map_target h.mem
  have hψp : ψ p = (t₀, apex) := ψ.right_inv h.mem
  obtain ⟨O, hO, hcross⟩ := hS.crossing
  -- the neighbourhood of `p`
  have hnear : {y : offCones B (φ p₀) φ | (y : M') ∈ φ.source ∧ φ y ∈ interior O} ∈ 𝓝 (⟨p₀, hv⟩ : offCones B (φ p₀) φ) := by
    have k1 : φ.source ∩ φ ⁻¹' interior O ∈ 𝓝 p₀ := inter_mem (φ.open_source.mem_nhds hp₀) (φ.continuousAt hp₀ (interior_mem_nhds.2 hO))
    exact (continuous_subtype_val.continuousAt (x := (⟨p₀, hv⟩ : offCones B (φ p₀) φ))).preimage_mem_nhds k1
  rw [h.emb.embedding.nhds_eq_comap, hΨp] at hnear
  obtain ⟨U', hU', hUO⟩ := mem_comap.1 hnear
  let U : Opens N := ⟨interior U' ∩ ψ.source, isOpen_interior.inter ψ.open_source⟩
  let V : Opens N := ⟨U ∩ (carried Ψ S₀)ᶜ, U.isOpen.inter hcl.isOpen_compl⟩
  refine ⟨U, U.isOpen.mem_nhds ⟨mem_interior_iff_mem_nhds.2 hU', hps⟩, fun γ hγ hγU hpast hfut => ?_⟩
  by_contra hno
  push Not at hno
  set C := A₀.adsParticleCausality hN
  have hC : C.toPrecausality = A₀.precausality := A₀.adsParticleCausality_toPrecausality hN
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V := fun s hs => ⟨hγU s hs, hno s hs⟩
  -- a time-like curve `β` in `V`, from a point before `γ 0` to `γ 1`
  have hle : C.le V (γ 0) (γ 1) := (le_iff_of_toPrecausality hC V _ _).2 (.single ⟨γ, hγ, hγV, rfl, rfl⟩)
  have hNV : (A₀.restrictOpens V).IsParticleStructure := hN.restrictOpens
  have hCV := toPrecausality_restrict_toSubtype (A := A₀) (U := V) hC
  obtain ⟨y, _, rfl, hy0⟩ := (IsRegularOrParticle.nonempty hCV (hNV (⟨γ 0, hγV 0 i0⟩ : V))).2
  have hy1 : C.lt V y (γ 1) := sub_lt_iff.1 ((pushUp_particle hNV hCV).lt_of_lt_of_le hy0
    (sub_le_iff.2 hle : (sub C V).le ⊤ ⟨γ 0, hγV 0 i0⟩ ⟨γ 1, hγV 1 i1⟩))
  have hyp' : C.lt U y p := C.lt_trans (C.lt_mono (show V ≤ U from fun _ k => k.1) (sub_lt_iff.1 hy0)) ((lt_iff_of_toPrecausality hC U _ _).2 (.single hpast))
  obtain ⟨β₀, b1, b2, b3, b4⟩ := curveJoin_of_lt hC hyp'
  obtain ⟨β₁, d1, d2, d3, d4⟩ := hfut
  obtain ⟨β, hβ, hβV, e0, e1⟩ := curveJoin_of_lt hC hy1
  have low := (dist_le_of_isCurve h.iso fun s hs => (b2 s hs).2).2 b1
  have high := (dist_le_of_isCurve h.iso fun s hs => (d2 s hs).2).2 d1
  rw [b3, b4, hψp, dist_comm] at low
  rw [d3, d4, hψp] at high
  have low : rad (ψ y).2 < t₀ - (ψ y).1 := low
  have high : rad (ψ (γ 1)).2 < (ψ (γ 1)).1 - t₀ := high
  have hβs : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ ψ.source := fun s hs => (hβV s hs).1.2
  have hβp : ∀ s ∈ Icc (0 : ℝ) 1, ψ (β s) ≠ (t₀, apex) := fun s hs k => (hβV s hs).2 (by
    have : β s = p := by rw [hp, ← k, ψ.left_inv (hβs s hs)]
    rw [this]; exact hpS)
  have hcont : ContinuousOn (fun s => ψ (β s)) (Icc 0 1) := ψ.continuousOn.comp hβ.1 hβs
  obtain ⟨a, b, ha, hab, hb, ua, ub, hmid⟩ := exists_between (U := fun s => (ψ (β s)).1 - t₀) (ρ := fun s => rad (ψ (β s)).2)
    ((continuous_fst.comp_continuousOn hcont).sub continuousOn_const) ((continuous_rad.comp continuous_snd).comp_continuousOn hcont)
    (by simp only [e0]; linarith) (by simp only [e1]; linarith) (fun s => rad_nonneg _)
    (fun s hs k => hβp s hs (Prod.ext (by show _ = t₀; linarith [k.1]) (rad_eq_zero.1 k.2)))
  have hba : 0 < b - a := sub_pos.2 hab
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc (0 : ℝ) 1 := fun s hs => affine_mem_Icc ha hab hb hs
  have hclosed : ∀ s ∈ Icc (0 : ℝ) 1, |(ψ (β (a + (b - a) * s))).1 - t₀| ≤ rad (ψ (β (a + (b - a) * s))).2 := fun s hs => by
    rcases hs.1.eq_or_lt with k | k
    · rw [← k, mul_zero, add_zero, show (ψ (β a)).1 - t₀ = _ from ua, abs_neg, abs_of_nonneg (rad_nonneg _)]
    rcases hs.2.eq_or_lt with k' | k'
    · rw [k', mul_one, add_sub_cancel, show (ψ (β b)).1 - t₀ = _ from ub, abs_of_nonneg (rad_nonneg _)]
    · exact (hmid _ ⟨by nlinarith, by nlinarith⟩).le
  -- it is read in `e(Σ)`
  have hr : ∀ s : ℝ, ∃ y : offCones B (φ p₀) φ, s ∈ Icc (0 : ℝ) 1 → Ψ y = β (a + (b - a) * s) := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have : β (a + (b - a) * s) ∈ range Ψ := by
        rw [h.range]; exact fun k => (not_lt.2 (hclosed s hs)) k.2
      obtain ⟨y, hy⟩ := this
      exact ⟨y, fun _ => hy⟩
    · exact ⟨⟨p₀, hv⟩, fun k => absurd k hs⟩
  choose Y hY using hr
  have hY1 : ∀ s ∈ Icc (0 : ℝ) 1, (Y s : M') ∈ φ.source ∧ φ (Y s) ∈ interior O := fun s hs =>
    hUO (show Ψ (Y s) ∈ U' by rw [hY s hs]; exact interior_subset (hβV _ (hI s hs)).1.1)
  classical
  let c : ℝ → offFutures B (φ p₀) := fun s => if k : φ (Y s) ∈ offFutures B (φ p₀) then ⟨φ (Y s), k⟩ else ⟨φ p₀, vertex_mem_offFutures hB hx⟩
  have hc1 : ∀ s ∈ Icc (0 : ℝ) 1, (c s : Susp S) = φ (Y s) ∧ Φ (c s) = ψ (β (a + (b - a) * s)) := fun s hs => by
    obtain ⟨k1, k2⟩ := h.reads (Y s) (hY1 s hs).1
    have : c s = ⟨φ (Y s), k1⟩ := dif_pos k1
    rw [this]; exact ⟨rfl, by rw [← k2, hY s hs]⟩
  have hreg : ∀ s ∈ Icc (0 : ℝ) 1, (c s : Susp S) ∉ (B.kSuspStructure (-1)).sing := fun s hs k => by
    have k1 := h.key.vertex _ ((mem_sing_iff_eq_vertex hB hA hx (c s).2).1 k)
    rw [(hc1 s hs).2] at k1
    exact hβp _ (hI s hs) k1
  have hcc : (B.kSuspStructure (-1)).IsCurve (KLt (-1)) fun s => (c s : Susp S) := by
    refine (isCurve_iff_of_isEmbeddingOn h.key.emb (isKInvariant_klt _) hreg).2 ?_
    exact GX.SlicePush.isCurve_congr_Icc (h.iso.isCurve (isKInvariant_klt _) (hβ.comp_affine ha hab hb) fun s hs => hβs _ (hI s hs)) fun s hs => (hc1 s hs).2
  let E : Opens (Susp S) := ⟨(φ.symm.source ∩ φ.symm ⁻¹' S₀ᶜ) ∩ (interior O ∩ (B.kSuspStructure (-1)).singᶜ),
    (φ.symm.isOpen_inter_preimage hS.closed.isOpen_compl).inter (isOpen_interior.inter (B.kSuspStructure (-1)).isClosed_sing.isOpen_compl)⟩
  obtain ⟨Γ, g1, g2, g3, g4⟩ := exists_ownCurve hB hA hx hcc E (fun z hz => hz.2.2) (fun s hs => by
      obtain ⟨k1, k2⟩ := hY1 s hs
      refine ⟨⟨?_, ?_⟩, ?_, hreg s hs⟩
      · rw [(hc1 s hs).1]; exact φ.map_source k1
      · rw [mem_preimage, (hc1 s hs).1, φ.left_inv k1]
        exact fun k => (hβV _ (hI s hs)).2 (hY s hs ▸ ⟨Y s, k, rfl⟩)
      · rw [(hc1 s hs).1]; exact k2) (fun s _ => (c s).2)
    ((h.key.cone _).1 (by
      show rad _ ≤ |_ - t₀|
      rw [(hc1 0 i0).2, mul_zero, add_zero, show (ψ (β a)).1 - t₀ = _ from ua, abs_neg]; exact le_abs_self _))
    ((h.key.cone _).1 (by
      show rad _ ≤ |_ - t₀|
      rw [(hc1 1 i1).2, mul_one, add_sub_cancel, show (ψ (β b)).1 - t₀ = _ from ub]; exact le_abs_self _))
    (fun s hs => by
      by_contra k
      have k1 : rad (Φ (c s)).2 ≤ |(Φ (c s)).1 - t₀| := (h.key.cone _).2 k
      rw [(hc1 s ⟨hs.1.le, hs.2.le⟩).2] at k1
      exact k1.not_gt (hmid _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩))
  obtain ⟨s, hs, w, ⟨hw1, hw2⟩, hw3⟩ := hcross Γ g1 (fun s hs => interior_subset (g2 s hs).2.1) g3 g4
  refine (g2 s hs).1.2 ?_
  rw [← hw3, φ.left_inv hw2]; exact hw1

end Facts

end Slice

/-! ## 4. The slab about the image, in the chart of the surgery -/

section Slab

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N}
  {C : Causal.Causality N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {t₀ : ℝ} {S₀ O : Set N} {T : Type*} [TopologicalSpace T]

/-- **Flat tubes in a given chart** `ψ` into `𝒫_θ`, about a point `p`, `ψ p = (t₀, c)`, of an acausal slice of a spacetime with particles only: `GX.AcausalSlice.exists_flat_isSlabFor_of_isAcausal`, which chooses its chart, for the chart of the surgery. -/
theorem exists_flat_isSlabFor [T2Space N] [SecondCountableTopology N] (hN : A₀.IsParticleStructure) (hC : C.toPrecausality = A₀.precausality) (hψ : A₀.IsIso (particleStructure θ) ψ)
    (hcl : IsClosed S₀) (hS : A₀.IsEdgeless S₀) (hac : C.IsAcausal S₀) (hT : Nonempty (S₀ ≃ₜ T)) {p : N} (hp : p ∈ S₀) (hpψ : p ∈ ψ.source) (h0 : ψ p = (t₀, apex)) (hO : IsOpen O) (hSO : S₀ ⊆ O) {Q : Set N} (hQ : Q ∈ 𝓝 p) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube ψ t₀ δ r ⊆ Q ∧
      ∃ N₀ Sm Sp : Set N, IsSlabFor A₀ C T p (particleTube ψ t₀ δ r) N₀ Sm Sp ∧ IsSmoothSpacelikeSurface A₀ Sm ∧ IsSmoothSpacelikeSurface A₀ Sp ∧ closure N₀ ⊆ O ∧
        ψ '' (particleTube ψ t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p})) = {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2} := by
  haveI := locallyCompactSpace_of_isParticleStructure hN
  obtain ⟨W, hpW, O₁, hO₁, hSO₁, -, -, hA', hC', hs, hu, hT', key⟩ := exists_reduction hC hcl hS hac (fun x _ => hN x) hT hp hO hSO
  have hne : Nonempty W := ⟨⟨p, hpW⟩⟩
  set gW := (W.openPartialHomeomorphSubtypeCoe hne).trans ψ with hgW
  have hsrc : ∀ w : W, w ∈ gW.source ↔ (w : N) ∈ ψ.source := fun w => by
    rw [hgW, OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter]; rfl
  -- the small tubes of `ψ` are in `W`
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (h0 ▸ ψ.image_mem_nhds hpψ (inter_mem (W.isOpen.mem_nhds hpW) (ψ.open_source.mem_nhds hpψ)))
  have hW : ∀ δ r, δ < r → r ≤ r₁ → particleTube ψ t₀ δ r ⊆ W := fun δ r h1 h2 z hz => by
    obtain ⟨w, hw, e⟩ := hball (show ψ z ∈ Metric.ball (t₀, apex) r₁ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_apex]
      exact max_lt (hz.2.1.trans (h1.trans_le h2)) (hz.2.2.trans_le h2))
    exact ψ.injOn hw.2 hz.1 e ▸ hw.1
  have htube : ∀ δ r, δ < r → r ≤ r₁ → (Subtype.val : W → N) '' particleTube gW t₀ δ r = particleTube ψ t₀ δ r := fun δ r k1 k2 => by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨(hsrc w).1 h1, h2⟩
    · rintro hz; exact ⟨⟨z, hW δ r k1 k2 hz⟩, ⟨(hsrc _).2 hz.1, hz.2⟩, rfl⟩
  obtain ⟨r₀, hr₀, hall⟩ := exists_flat_slab_of_isSided (g := gW) (t₀ := t₀) hA' hC'
    ((A₀.isIso_restrictOpens_incl W hne).trans hψ) hs hu (hcl.preimage continuous_subtype_val) hT' (p := ⟨p, hpW⟩) hp
    ((hsrc _).2 hpψ) (show gW ⟨p, hpW⟩ = _ from h0) (hO₁.preimage continuous_subtype_val) (fun z hz => hSO₁ hz)
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hQ))
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun δ r hδ hδr hr => ?_⟩
  have ht := htube δ r hδr (hr.trans (min_le_right _ _))
  obtain ⟨h1, Sm, Sp, h2, hi, h3, h4, h5, h6, h7⟩ := hall δ r hδ hδr (hr.trans (min_le_left _ _))
  obtain ⟨k1, k2, k3, k4, k5⟩ := key h2 h3 h4 h5 h6 h7
  rw [ht] at k1
  refine ⟨ht ▸ image_subset_iff.2 h1, _, _, _, k1, k2, k3, k4, ?_⟩
  rw [← hi, ← ht]
  have hc : ∀ w ∈ particleTube gW t₀ δ r, w ∈ closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) := fun w hw => subset_closure (h2.subset hw)
  ext v
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hn⟩, rfl⟩
    refine ⟨w, ⟨hw, fun h => hn ?_⟩, rfl⟩
    rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
    · exact Or.inl ⟨_, rfl, (k5 w (hc w hw)).1.2 h⟩
    · exact Or.inr ⟨_, rfl, (k5 w (hc w hw)).2.2 h⟩
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨w, ⟨⟨w, hw, rfl⟩, fun h => hn ?_⟩, rfl⟩
    rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
    · exact Or.inl ⟨_, rfl, (k5 w (hc w hw)).1.1 h⟩
    · exact Or.inr ⟨_, rfl, (k5 w (hc w hw)).2.1 h⟩

end Slab

/-! ## 5. The theorem -/

section Main

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)] {N : Type u} {M' : Type u} [TopologicalSpace N] [TopologicalSpace M'] {A₀ : SingularKStructure (-1) N}
  {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)}
  {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N} {p₀ : M'} {S₀ : Set M'}

/-- **The spacetime without interaction is second countable** if `M'` is. -/
theorem secondCountableTopology_of_isSurgery [SecondCountableTopology M'] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) : SecondCountableTopology N := by
  obtain ⟨Ξ, -, s2, -, -⟩ := h.exists_isIso hB hA hx
  let U : Bool → Set N := fun b => if b then Ξ.target else ψ.source
  haveI : ∀ b, SecondCountableTopology (U b) := fun b => by
    cases b
    · exact ψ.toHomeomorphSourceTarget.secondCountableTopology
    · exact Ξ.symm.toHomeomorphSourceTarget.secondCountableTopology
  refine secondCountableTopology_of_countable_cover (U := U) (fun b => ?_) (eq_univ_of_forall fun z => mem_iUnion.2 ?_)
  · cases b
    exacts [ψ.open_source, Ξ.open_target]
  · by_cases hz : z ∈ ψ.source
    · exact ⟨false, hz⟩
    · exact ⟨true, by show z ∈ Ξ.target; rw [s2]; exact fun k => hz k.1⟩

/-- **What the image `S₀⁰` of the slice is in `M⁰ = N`**, `p = ψ⁻¹(t₀, c)`, `C` the Causality of record of `N`: a closed, edgeless, acausal slice through `p`, homeomorphic to `T`, with only `p` in the closed cones of `p` in the source of `ψ`; and, for every open `O ⊇ S₀⁰` and every neighbourhood `Q` of `p`,
for all `0 < δ < r` small, the tube `{|t − t₀| < δ, σ < r}` of the chart `ψ` of the surgery is in `Q`, is cylindrical at `p`, with slices `S₋`, `S₊` homeomorphic to `T` and `C^∞` off the lines, and an open `N₀ ≃ₜ T × ℝ`, of frontier `S₋ ∪ S₊` and of closure in `O`, contains it (`GX.CylindricalRetract.IsSlabFor`); off `I^±(p)` its image is `{|t − t₀| < δ, σ < r, |t − t₀| ≤ σ}`. -/
structure IsCarriedSlice (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (t₀ : ℝ) (T : Type*) [TopologicalSpace T] (S₁ : Set N) : Prop where
  closed : IsClosed S₁
  mem : ψ.symm (t₀, apex) ∈ S₁
  edgeless : A₀.IsEdgeless S₁
  acausal_record : A₀.IsAcausal S₁
  acausal : C.IsAcausal S₁
  homeo : Nonempty (S₁ ≃ₜ T)
  cones : ∀ z ∈ S₁, z ∈ ψ.source → ψ z ∈ closedParticleCones θ t₀ → z = ψ.symm (t₀, apex)
  slab : ∀ O, IsOpen O → S₁ ⊆ O → ∀ Q ∈ 𝓝 (ψ.symm (t₀, apex)), ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube ψ t₀ δ r ⊆ Q ∧
    ∃ N₀ Sm Sp : Set N, IsSlabFor A₀ C T (ψ.symm (t₀, apex)) (particleTube ψ t₀ δ r) N₀ Sm Sp ∧ IsSmoothSpacelikeSurface A₀ Sm ∧ IsSmoothSpacelikeSurface A₀ Sp ∧ closure N₀ ⊆ O ∧
      ψ '' (particleTube ψ t₀ δ r \ (C.Iplus ⊤ {ψ.symm (t₀, apex)} ∪ C.Iminus ⊤ {ψ.symm (t₀, apex)})) = {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2}

/-- **A slice through the interaction is carried by the surgery backwards to a slice through `p`** of the spacetime without interaction, for any `M'` and `N` in the relation `IsSurgery`, if the slice has only `p₀` in the closed cones of `p₀` in `C₀ = φ.source`. -/
theorem isCarriedSlice_carried {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) [SecondCountableTopology M'] [T2Space N] (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S)))
    (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (hφp : φ p₀ = x) (hN : A₀.IsParticleStructure) (hp₀ : p₀ ∈ φ.source)
    (hS : IsInteractionSlice A' B φ p₀ S₀) (hcone : ∀ y ∈ S₀, y ∈ φ.source → φ y ∈ closedCones B → y = p₀) {C : Causal.Causality N} (hC : C.toPrecausality = A₀.precausality) :
    IsCarriedSlice A₀ C ψ t₀ T (carried Ψ S₀) := by
  subst hφp
  haveI := secondCountableTopology_of_isSurgery hB hA hx h
  obtain ⟨h1, h2, h3⟩ := carried_facts hB hx h hp₀ rfl hcone hS.closed hS.mem
  have h4 := isAcausal_carried hB hx h hp₀ rfl hcone hA hS.acausal
  have h5 := isEdgeless_carried hA hB hx h hN hp₀ hcone hS
  have h6 := isAcausal_of_record hC h4
  have h3 : Nonempty (carried Ψ S₀ ≃ₜ T) := h3.elim fun e => hT.map e.trans
  exact ⟨h1, h2, h5, h4, h6, h3, (slice_facts hB hx h hp₀ rfl hcone).2, fun O hO hSO Q hQ =>
    exists_flat_isSlabFor hN hC h.iso h1 h5 h6 h3 h2 (ψ.map_target h.mem) (ψ.right_inv h.mem) hO hSO hQ⟩

variable {M : Type u} [TopologicalSpace M] {𝓐 : SingularKStructure (-1) M}

omit hθ0 in
/-- **A slice through the interaction of `M̂` is one of every open `M' ⊇ S₀`**, in the chart with source `C₀`. -/
theorem IsInteractionSlice.restrict {φ : OpenPartialHomeomorph M (Susp S)} {p₀ : M} {S₀ : Set M} {C₀ M' : Opens M} (h : IsInteractionSlice 𝓐 B φ p₀ S₀) (hp : p₀ ∈ C₀) (hCM : C₀ ≤ M') (hCφ : (C₀ : Set M) ⊆ φ.source) (hSM : S₀ ⊆ M') :
    IsInteractionSlice (𝓐.restrictOpens M') B (localChart φ C₀ M' ⟨p₀, hCM hp⟩) ⟨p₀, hCM hp⟩ (Subtype.val ⁻¹' S₀) := by
  have hL := fun y => mem_localChart_source (φ := φ) (C₀ := C₀) (M' := M') (p := ⟨p₀, hCM hp⟩) (y := y) hCφ
  refine ⟨h.closed.preimage continuous_subtype_val, h.mem, ?_, fun γ hγ hne g0 g1 hnt => ?_, ?_, ?_⟩
  · have h1 := isEdgeless_restrict (sdiff_subset.trans hSM : S₀ \ {p₀} ⊆ M') h.edgeless ⟨⟨p₀, hCM hp⟩⟩
    convert h1 using 1
    ext z
    exact ⟨fun k => ⟨k.1, fun e => k.2 (Subtype.ext e)⟩, fun k => ⟨k.1, fun e => k.2 (congrArg Subtype.val e)⟩⟩
  · obtain ⟨s, hs, hne'⟩ := hnt
    exact h.acausal _ ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ) (fun s hs e => hne s hs (Subtype.ext e)) g0 g1 ⟨s, hs, fun e => hne' (Subtype.ext e)⟩
  · filter_upwards [(continuous_subtype_val.tendsto (⟨p₀, hCM hp⟩ : M')).eventually h.cones] with y h1 h2 h3
    exact Subtype.ext (h1 h2 h3)
  · obtain ⟨O, hO, h1⟩ := h.crossing
    refine ⟨O ∩ φ '' C₀, inter_mem hO ((φ.isOpen_image_of_subset_source C₀.isOpen hCφ).mem_nhds ⟨p₀, hp, rfl⟩), fun Γ g1 g2 g3 g4 => ?_⟩
    obtain ⟨s, hs, y, ⟨k1, k2⟩, k3⟩ := h1 Γ g1 (fun s hs => (g2 s hs).1) g3 g4
    obtain ⟨y', k4, k5⟩ := (g2 s hs).2
    obtain rfl := φ.injOn (hCφ k4) k2 (k5.trans k3.symm)
    exact ⟨s, hs, ⟨y', hCM k4⟩, ⟨k1, (hL _).2 k4⟩, k3⟩

omit hθ0 in
/-- **`M̂` with a slice through its interaction `p₀`, and the spacetime without interaction** (l.3062–3071, towards the slab of l.3053–3059). `M̂`, `p₀`, `φ`, `Σ`, `θ` as in `GX.SurgeryExample.example_surgery`, `M̂` second countable; `S₀` a slice through `p₀` (`IsInteractionSlice`). For every `t₀` and every embedding `Φ` as in the key lemma:
(1) for all open `C₀ ⊆ M'` as in `example_surgery` with `S₀ ⊆ M'` and `S₀` in the closed cones of `p₀` in `C₀` at `p₀` only, and every open `V ⊆ 𝒫_θ` that corresponds to `C₀` by `Φ`, `M'` is obtained by the surgery that replaces `C ≅ V` by `C₀` from an `M⁰ = N` without interaction in which the image of `S₀` is a slice through `p` as in `IsCarriedSlice`: closed, edgeless, acausal, homeomorphic to `S₀`, with the cylindrical tubes, their slices homeomorphic to `S₀`, and the slabs homeomorphic to `S₀ × ℝ`;
(2) such `C₀`, `M'` exist, `C₀` in any neighbourhood `O` of `p₀` and `M'` containing `M̂ ∖ O`: `M̂ ∖ M'` is the two closed caps, the image by an embedding `i` of `Σ` of the complement of the de Sitter part. -/
theorem example_slice {φ : OpenPartialHomeomorph M (Susp S)} {p₀ : M} {S₀ : Set M} [SecondCountableTopology M] (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source)
    (hS₀ : IsInteractionSlice 𝓐 B φ p₀ S₀) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, (∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ) ∧ ∀ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ →
        (∀ (C₀ M' : Opens M) (hp : p₀ ∈ C₀) (hCM : C₀ ≤ M'), (C₀ : Set M) ⊆ φ.source → ConesClosed φ B C₀ M' → S₀ ⊆ M' → (∀ y ∈ S₀, y ∈ C₀ → φ y ∈ closedCones B → y = p₀) →
          ∀ V : Opens (ParticleSpace θ), (∀ z, Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀) →
            ∃ (N : Type u) (_ : TopologicalSpace N) (A₀ : SingularKStructure (-1) N), IsSingularAdSSpacetime N A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧ SecondCountableTopology N ∧
              ∃ (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hCM hp⟩) → N), ψ.target = V ∧
                IsSurgery A₀ ψ (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hCM hp⟩) B (φ p₀) t₀ Φ Ψ ∧
                (∃ C : Causal.Causality N, C.toPrecausality = A₀.precausality) ∧
                ∀ C : Causal.Causality N, C.toPrecausality = A₀.precausality → IsCarriedSlice A₀ C ψ t₀ S₀ (carried Ψ (Subtype.val ⁻¹' S₀))) ∧
        ∀ O ∈ 𝓝 p₀, ∃ C₀ M' : Opens M, p₀ ∈ C₀ ∧ C₀ ≤ M' ∧ (C₀ : Set M) ⊆ φ.source ∧ ConesClosed φ B C₀ M' ∧ S₀ ⊆ M' ∧ (∀ y ∈ S₀, y ∈ C₀ → φ y ∈ closedCones B → y = p₀) ∧
          (∃ V : Opens (ParticleSpace θ), ∀ z, Φ z ∈ V ↔ (z : Susp S) ∈ φ '' C₀) ∧ (C₀ : Set M) ⊆ O ∧ Oᶜ ⊆ (M' : Set M) ∧
          ∃ i : S → M, IsClosedEmbedding i ∧ (M' : Set M)ᶜ = i '' (B.toSingular.dsPart)ᶜ := by
  haveI := h.spacetime.1.t2Space
  obtain ⟨hx, h0, h1⟩ := example_surgery h hB hS hφ hp₀
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨hx, h0, fun t₀ => ⟨(h1 t₀).1, fun Φ key => ⟨fun C₀ M' hp hCM hCφ hcl hSM hcone V hV => ?_, fun O hO => ?_⟩⟩⟩
  · obtain ⟨N, tN, A₀, k1, k2, k3, ψ, Ψ, k4, k5⟩ := (((h1 t₀).2 Φ key).1 C₀ M' hp hCM hCφ hcl).2 V hV
    haveI := k1.1.t2Space
    have hL := fun y => mem_localChart_source (φ := φ) (C₀ := C₀) (M' := M') (p := ⟨p₀, hCM hp⟩) (y := y) hCφ
    refine ⟨N, tN, A₀, k1, k2, k3, secondCountableTopology_of_isSurgery hB hS.regular hx k5, ψ, Ψ, k4, k5, ⟨_, A₀.adsParticleCausality_toPrecausality k2⟩, fun C hC => ?_⟩
    refine isCarriedSlice_carried (p₀ := ⟨p₀, hCM hp⟩) ⟨?_⟩ hB hS.regular hx k5 (localChart_apply _ _) k2 ((hL _).2 hp) (hS₀.restrict hp hCM hCφ hSM) (fun y hy hy' hy'' => Subtype.ext (hcone y hy ((hL y).1 hy') hy'')) hC
    exact { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, hSM y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  · obtain ⟨C₀, M', ⟨h2, h3, h4, h5⟩, h6, ⟨i, i1, i2, ε, hε, i3⟩, h7, -⟩ := exists_place hB hS.regular hp₀ hx (inter_mem hO hS₀.cones)
    have hCφ := subset_closure.trans h7
    obtain ⟨V, -, hV⟩ := exists_open_piece key hCφ
    refine ⟨C₀, M', h2, h3, hCφ, h6, fun y hy => ?_, fun y hy hy' => (h4 hy').2 hy, ⟨V, hV⟩, fun y hy => (h4 hy).1, fun y hy => h5 fun k => hy k.1, i, i1, i2⟩
    by_contra hyM
    obtain ⟨σ, hσ, rfl⟩ : y ∈ i '' (B.toSingular.dsPart)ᶜ := i2 ▸ hyM
    have k1 : i σ ∈ O ∩ {y | y ∈ S₀ → φ y ∈ closedCones B → y = p₀} := by by_contra k; exact hyM (h5 k)
    refine hyM ((k1.2 hy ?_) ▸ h3 h2)
    rw [(i3 σ).2, closedCones, mem_compl_iff, LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos hε]
    exact fun k => hσ k.2

end Main

/-! ## 6. The embedding `Φ` that matches the cylindrical neighbourhoods of the vertex -/

section Matched

open GX.AnnulusCollar GX.ConeSlice GX.ConeSliceSmooth

variable {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {D : Set S} {Ψ : (insert x (suspCone D) : Set (Susp S)) → ParticleSpace θ}

/-- **A collar of the vertex restricts to an embedding as in the key lemma.** -/
theorem isKeyEmbedding_of_isKeyCollar (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsKeyCollar B x t₀ D Ψ) :
    IsKeyEmbedding B x t₀ fun z => Ψ ⟨z, h.subset z.2⟩ := by
  have hoff : ∀ z : (insert x (suspCone D) : Set (Susp S)), Ψ z ∉ particleCones θ t₀ ↔ (z : Susp S) ∈ offFutures B x := fun z => by
    rw [mem_particleCones_iff, h.future, h.past]; rfl
  refine ⟨⟨h.emb.embedding.comp (IsEmbedding.inclusion h.subset), fun z => h.emb.sing _, fun z e he hze e' he' hze' => ?_⟩, fun z hz => h.vertex _ hz, ?_, fun z => not_iff_not.1 ?_⟩
  · obtain ⟨g, hg⟩ := h.emb.reads ⟨z, h.subset z.2⟩ e he hze e' he' hze'
    exact ⟨g, (IsEmbedding.inclusion h.subset).continuous.continuousAt.eventually hg⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩; exact (hoff _).2 z.2
    · intro hw
      obtain ⟨z, rfl⟩ := h.range hw
      exact ⟨⟨z, (hoff z).1 hw⟩, rfl⟩
  · rw [closedCones, mem_compl_iff, not_not]
    constructor
    · intro hz
      have hzx : (z : Susp S) ≠ x := fun e => hz (by rw [h.vertex _ e]; show rad (apex : SphHemiCone θ) ≤ _; rw [show rad (apex : SphHemiCone θ) = 0 from dist_self _]; exact abs_nonneg _)
      refine mem_suspCone_of_mem_nhds hB hA hx hzx ?_
      have h1 : (z : Susp S) ∈ suspCone D := (h.subset z.2).resolve_left hzx
      have h2 := h.emb.embedding.continuous.continuousAt.preimage_mem_nhds ((isClosed_closedParticleCones θ t₀).isOpen_compl.mem_nhds hz)
      rw [nhds_subtype_eq_comap] at h2
      obtain ⟨W, hW, h3⟩ := mem_comap.1 h2
      filter_upwards [hW, (SurgeryKey.isOpen_suspCone h.isOpen).mem_nhds h1] with y k1 k2
      exact (hoff ⟨y, Or.inr k2⟩).1 fun k => (show (⟨y, Or.inr k2⟩ : (insert x (suspCone D) : Set (Susp S))) ∈ Ψ ⁻¹' (closedParticleCones θ t₀)ᶜ from h3 k1) (particleCones_subset θ t₀ k)
    · intro hz
      refine notMem_closedParticleCones_of_mem_nhds ?_
      have ho : IsOpen (Subtype.val ⁻¹' suspCone B.toSingular.dsPart : Set (insert x (suspCone D) : Set (Susp S))) := (SurgeryKey.isOpen_suspCone (isOpen_dsPart hA).1).preimage continuous_subtype_val
      obtain ⟨W, hW, e⟩ := h.emb.embedding.isInducing.isOpen_iff.1 ho
      have hzx : (z : Susp S) ≠ x := fun k => Susp.notMem_O_iff.2 (LiftedSingularHSStructure.mem_suspCone_iff.1 hz).1 (by rw [k]; exact hx)
      refine mem_of_superset ((hW.inter h.isOpen_image).mem_nhds ⟨?_, ⟨_, hzx, rfl⟩⟩) ?_
      · show (⟨z, h.subset z.2⟩ : (insert x (suspCone D) : Set (Susp S))) ∈ Ψ ⁻¹' W; rw [e]; exact hz
      · rintro _ ⟨k1, y, -, rfl⟩
        have k2 : (y : Susp S) ∈ suspCone B.toSingular.dsPart := by
          have : y ∈ Ψ ⁻¹' W := k1
          rw [e] at this; exact this
        exact (hoff y).2 (suspCone_dsPart_subset hB hx k2)

/-- **One `Φ` for the surgery and for the cylindrical neighbourhoods `C₀` of the vertex.** For `Σ` as in the key lemma there is an embedding `Φ` as in it such that in every neighbourhood of `x`, for all `0 < δ < R` small, there is a cylindrical `C₀`, with its smooth slices, that corresponds by `Φ` to the tube `{|t − t₀| < δ, σ < R}`:
this is the hypothesis on `V` in `example_surgery` and `example_slice`, for `C₀` read in `M̂`, off `I^±(p)`. -/
theorem exists_matched (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hx : x ∈ (Susp.O : Set (Susp S))) (t₀ : ℝ) :
    ∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ ∧ ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ C₀ : Set (Susp S),
      IsCylindricalWith (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) (SurgeryCorollary.ownLt B) ℂ x C₀ ∧ closure C₀ ⊆ O ∧ ∀ z : offFutures B x, (|(Φ z).1 - t₀| < δ ∧ rad (Φ z).2 < R) ↔ (z : Susp S) ∈ C₀ := by
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  obtain ⟨-, h0, h1⟩ := cone_slice_smooth hS.regular hP hf he hθ
  obtain ⟨D, Ψ, -, k1, -, -, k2⟩ := h1 B rfl hB x hx t₀
  refine ⟨_, isKeyEmbedding_of_isKeyCollar hB hS.regular hx k1, fun O hO => ?_⟩
  obtain ⟨r₀, m1, -, m2⟩ := k2 O hO
  refine ⟨r₀, m1, fun δ R d1 d2 d3 => ?_⟩
  obtain ⟨Sm, Sp, C₀, c1, c2⟩ := m2 δ R d1 d2 d3
  refine ⟨C₀, SurgeryCorollary.isCylindricalWith_of_isConeSlice c1.toIsConeSlice c1.smooth_past c1.smooth_future, c2, fun z => ?_⟩
  have e := Set.ext_iff.1 c1.diff_eq z
  have hz : (z : Susp S) ∉ B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x := z.2
  constructor
  · intro k; exact (e.2 ⟨⟨⟨z, k1.subset z.2⟩, k, rfl⟩, hz⟩).1
  · intro k
    obtain ⟨⟨y, k3, k4⟩, -⟩ := e.1 ⟨k, hz⟩
    have : y = ⟨z, k1.subset z.2⟩ := Subtype.ext k4
    rw [this] at k3; exact k3

end Matched

/-! ## 7. The slice of `e(Σ)` that corresponds to `{t = t₀}` -/

section Instance

variable {S : Type v} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ}

/-- The level `{t = t₀}` of `𝒫_θ` is acausal and edgeless for the curves of record. -/
theorem level_facts (t₀ : ℝ) : (particleStructure θ).IsAcausal {w : ParticleSpace θ | w.1 = t₀} ∧ (particleStructure θ).IsEdgeless {w : ParticleSpace θ | w.1 = t₀} := by
  have hid := (particleStructure θ).isIso_refl
  have hac : (particleStructure θ).IsAcausal {w : ParticleSpace θ | w.1 = t₀} := by
    rintro γ hγ - g0 g1 ⟨s, hs, hne⟩
    have g0 : (γ 0).1 = t₀ := g0
    have g1 : (γ 1).1 = t₀ := g1
    have h0 : 0 < s := lt_of_le_of_ne hs.1 fun e => hne (by rw [← e])
    have k1 : dist (γ 0).2 (γ s).2 ≤ (γ s).1 - (γ 0).1 := dist_le_of_isCurve_sub hid hγ le_rfl h0 hs.2 fun _ _ => trivial
    have k2 : (γ s).1 ≤ (γ 1).1 := by
      rcases hs.2.eq_or_lt with e | h1
      · rw [e]
      · have : dist (γ s).2 (γ 1).2 ≤ (γ 1).1 - (γ s).1 := dist_le_of_isCurve_sub hid hγ hs.1 h1 le_rfl fun _ _ => trivial
        linarith [dist_nonneg (x := (γ s).2) (y := (γ 1).2)]
    have k3 := dist_nonneg (x := (γ 0).2) (y := (γ s).2)
    exact hne (Prod.ext (by linarith) (dist_le_zero.1 (by linarith) : (γ 0).2 = (γ s).2).symm)
  refine ⟨hac, hac.isAchronal.isLocallyAchronal, fun y hy => ⟨univ, univ_mem, fun γ hγ _ hpast hfut => ?_⟩⟩
  obtain ⟨β, b1, -, b3, b4⟩ := hpast
  obtain ⟨β', d1, -, d3, d4⟩ := hfut
  have hy : y.1 = t₀ := hy
  have l1 : dist (β 0).2 (β 1).2 < (β 1).1 - (β 0).1 := (dist_le_of_isCurve hid fun _ _ => trivial).2 b1
  have l2 : dist (β' 0).2 (β' 1).2 < (β' 1).1 - (β' 0).1 := (dist_le_of_isCurve hid fun _ _ => trivial).2 d1
  rw [b3, b4] at l1
  rw [d3, d4] at l2
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) (continuous_fst.comp_continuousOn hγ.1)
    (show t₀ ∈ Icc (γ 0).1 (γ 1).1 from ⟨by linarith [dist_nonneg (x := (γ 0).2) (y := y.2)], by linarith [dist_nonneg (x := y.2) (y := (γ 1).2)]⟩)
  exact ⟨s, hs, e⟩

/-- **The part of `e(Σ)` over `{t = t₀}`** by an embedding of the key lemma: `x`, and a cone over a circle of `dS²(Σ)`. -/
def levelSlice (Φ : offFutures B x → ParticleSpace θ) (t₀ : ℝ) : Set (Susp S) := Subtype.val '' (Φ ⁻¹' {w | w.1 = t₀})

/-- The boundary parts `∂ℍ²±(Σ)` are made of photons. -/
theorem bdPart_subset_photonPart (A : SingularHSStructure S) (b : Bool) : PhotonSides.bdPart A b ⊆ A.photonPart := by
  intro σ hσ
  rcases hσ with ⟨e, he, hx, hP⟩ | ⟨L, _, C, hC, hP⟩
  · have hns := (A.mem_regPiece_iff.1 ⟨e, he, hx, hP⟩).1
    refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hns).2 fun e' he' hx' => ?_
    have := (A.mem_regPiece_iff.1 ⟨e, he, hx, hP⟩).2 e' he' hx'
    cases b
    · exact Or.inr this
    · exact Or.inl this
  · refine hC.mem_photonPart_iff_minkQ.2 ?_
    cases b <;> exact hP.1

/-- On a sphere as in the key lemma `{x} ∪ e(ℍ²±(Σ) ∪ ∂ℍ²±(Σ))` is closed, and `e(ℍ²±(Σ))` is open. -/
theorem isClosed_causHull (hA : IsRegularSphere B.toSingular) (b : Bool) : IsClosed (B.causHull b) ∧ IsOpen (suspCone (B.toSingular.hypPart b)) := by
  have ho : ∀ b, IsOpen (B.toSingular.hypPart b) := fun b => by
    rw [← B.toSingular.sUnion_hypRegions]
    exact isOpen_sUnion fun H hH => hA.surface.isOpen_of_mem_hypRegions hH
  have hcl : closure (B.toSingular.hypPart b) ⊆ B.causPart b := by
    obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := hA.exists_picture
    have hf : frontier (B.toSingular.hypPart b) ⊆ B.toSingular.photonPart := by
      rw [hP.photons, ← B.toSingular.sUnion_hypRegions]
      cases b
      · rw [hP.past, sUnion_singleton, hP.frontier_past]; exact subset_union_left
      · rw [hP.future, sUnion_singleton, hP.frontier_future]; exact subset_union_right
    intro σ hσ
    by_cases h1 : σ ∈ B.toSingular.hypPart b
    · exact Or.inl h1
    have h2 := hf (by rw [(ho b).frontier_eq]; exact ⟨hσ, h1⟩)
    obtain ⟨b', hb'⟩ := PhotonSides.exists_mem_bdPart hA.surface h2
    by_cases hbb : b' = b
    · exact Or.inr (hbb ▸ hb')
    obtain ⟨V, hV, hd⟩ := PhotonSides.exists_nhds_disjoint_hypPart hb'
    obtain ⟨y, k1, k2⟩ := mem_closure_iff_nhds.1 hσ V hV
    have : b = !b' := by cases b <;> cases b' <;> simp_all
    exact absurd (this ▸ k2) (disjoint_left.1 hd k1)
  have hcl' : IsClosed (B.causPart b) := by
    refine isClosed_of_closure_subset (((closure_minimal ?_ isClosed_closure).trans hcl))
    rintro σ (h1 | h1)
    · exact subset_closure h1
    · exact bdPart_subset_closure hA (bdPart_subset_photonPart _ b h1) h1
  refine ⟨?_, SurgeryKey.isOpen_suspCone (ho b)⟩
  have : B.causHull b = (suspCone (B.causPart b)ᶜ)ᶜ := by
    ext z
    rw [mem_compl_iff, LiftedSingularHSStructure.mem_suspCone_iff, LiftedSingularHSStructure.causHull, mem_union, LiftedSingularHSStructure.mem_suspCone_iff, mem_compl_iff]
    by_cases hz : z ∈ (Susp.O : Set (Susp S))
    · exact iff_of_true (Or.inl hz) fun k => Susp.notMem_O_iff.2 k.1 hz
    · have := Susp.notMem_O_iff.1 hz
      simp only [hz, this, false_or, true_and, not_not]
  rw [this]
  exact (SurgeryKey.isOpen_suspCone hcl'.isOpen_compl).isClosed_compl

/-- **The part of an own time-like curve between the two closed cones**, from `I⁻(x)` to `I⁺(x)`, if it avoids `x`. -/
theorem exists_between_cones (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) {Γ : ℝ → Susp S} (hΓ : B.IsOwnCurve (-1) (KLt (-1)) Γ)
    (h0 : Γ 0 ∈ B.ownChronPast (-1) x) (h1 : Γ 1 ∈ B.ownChronFuture (-1) x) (hne : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ≠ x) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ (∀ s ∈ Icc a b, Γ s ∈ offFutures B x) ∧ Γ a ∈ closedCones B ∧ Γ b ∈ closedCones B ∧ ∀ s ∈ Ioo a b, Γ s ∈ suspCone B.toSingular.dsPart := by
  rw [B.ownChronPast_vertex hB hx] at h0
  rw [B.ownChronFuture_vertex hB hx] at h1
  have hc := hΓ.1
  have hsc : ∀ b, suspCone (B.toSingular.hypPart b) ⊆ B.causHull b := fun b z hz => Or.inr (by
    obtain ⟨k1, k2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    exact LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨k1, Or.inl k2⟩)
  -- the two closed cones meet at `x` only
  have hdisj : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ B.causHull false → Γ s ∈ B.causHull true → False := fun s hs k1 k2 => by
    have hO : Γ s ∉ (Susp.O : Set (Susp S)) := fun k => hne s hs (Susp.eq_of_mem_O k hx)
    have hr := Susp.notMem_O_iff.1 hO
    have j1 := (LiftedSingularHSStructure.mem_suspCone_iff.1 (k1.resolve_left hO)).2
    have j2 := (LiftedSingularHSStructure.mem_suspCone_iff.1 (k2.resolve_left hO)).2
    rcases j1 with j1 | j1 <;> rcases j2 with j2 | j2
    · exact disjoint_left.1 B.toSingular.disjoint_hypPart j2 j1
    · exact bdPart_subset_photonPart _ _ j2 (Or.inl (Or.inr j1))
    · exact bdPart_subset_photonPart _ _ j1 (Or.inl (Or.inl j2))
    · exact absurd (PhotonSides.bdPart_sign_unique (bdPart_subset_photonPart _ _ j1) j1 j2) (by decide)
  have hcov : ∀ z : Susp S, z ∈ closedCones B → z ∈ B.causHull false ∨ z ∈ B.causHull true := fun z hz => by
    rcases (mem_closedCones_iff hB hx).1 hz with k | k
    · exact Or.inr (B.ownCausalFuture_subset hB _ hx k)
    · exact Or.inl (B.ownCausalPast_subset hB _ hx k)
  have hcov' : ∀ b, ∀ z : Susp S, z ∈ B.causHull b → z ∈ closedCones B := fun b z hz k => notMem_causHull B k b hz
  have k1 : IsClosed (Icc (0 : ℝ) 1 ∩ Γ ⁻¹' B.causHull false) := hc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_causHull hA false).1
  obtain ⟨a, ⟨ha, ha0⟩, hamax⟩ := (isCompact_Icc.of_isClosed_subset k1 inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, hsc _ h0⟩
  have hsub : Icc a 1 ⊆ Icc 0 1 := Icc_subset_Icc ha.1 le_rfl
  have k2 : IsClosed (Icc a 1 ∩ Γ ⁻¹' B.causHull true) := (hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_causHull hA true).1
  obtain ⟨b, ⟨hb, hb0⟩, hbmin⟩ := (isCompact_Icc.of_isClosed_subset k2 inter_subset_left).exists_isLeast ⟨1, ⟨ha.2, le_rfl⟩, hsc _ h1⟩
  have hab : a < b := lt_of_le_of_ne hb.1 fun e => hdisj a ha ha0 (e ▸ hb0)
  have hmid : ∀ s ∈ Ioo a b, Γ s ∈ suspCone B.toSingular.dsPart := fun s hs => by
    by_contra k
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1.le, hs.2.le.trans hb.2⟩
    rcases hcov _ k with j | j
    · exact hs.1.not_ge (hamax ⟨hs1, j⟩)
    · exact hs.2.not_ge (hbmin ⟨⟨hs.1.le, hs1.2⟩, j⟩)
  have hnear : ∀ s ∈ Icc a b, ∀ b' : Bool, Γ s ∉ suspCone (B.toSingular.hypPart b') := fun s hs b' hz => by
    -- an open set which does not meet `e(dS²(Σ))`, near a limit of parameters of `]a, b[`
    have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    have k3 : Γ ⁻¹' suspCone (B.toSingular.hypPart b') ∈ 𝓝[Icc 0 1] s := hc s hs1 ((isClosed_causHull hA b').2.mem_nhds hz)
    have k4 : s ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact hs
    obtain ⟨W, hW, k5⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 k3
    obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.1 k4 W hW
    exact hcov' b' _ (hsc b' (k5 ⟨hu1, ha.1.trans hu2.1.le, hu2.2.le.trans hb.2⟩)) (hmid u hu2)
  refine ⟨a, b, ha.1, hab, hb.2, fun s hs => ?_, hcov' _ _ ha0, hcov' _ _ hb0, hmid⟩
  rw [offFutures, B.ownChronPast_vertex hB hx, B.ownChronFuture_vertex hB hx]
  exact fun k => k.elim (hnear s hs true) (hnear s hs false)

/-- **`e(Σ)` has a slice through its vertex**, for every `Σ` as in the key lemma: the part over `{t = t₀}`. -/
theorem isInteractionSlice_levelSlice (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hx : x ∈ (Susp.O : Set (Susp S))) (key : IsKeyEmbedding B x t₀ Φ) :
    IsInteractionSlice (B.kSuspStructure (-1)) B (OpenPartialHomeomorph.refl (Susp S)) x (levelSlice Φ t₀) ∧ Nonempty (levelSlice Φ t₀ ≃ₜ ℂ) := by
  have hvx : x ∈ offFutures B x := vertex_mem_offFutures hB hx
  have hΦx : Φ ⟨x, hvx⟩ = (t₀, apex) := key.vertex _ rfl
  obtain ⟨Θ, t1, t2, t3, t4⟩ := key.exists_isIso hB hA hx
  -- the slice has only `x` in the closed cones
  have hcone : ∀ z ∈ levelSlice Φ t₀, z ∈ closedCones B → z = x := by
    rintro _ ⟨z, hz, rfl⟩ h1
    have h2 : rad (Φ z).2 ≤ |(Φ z).1 - t₀| := (key.cone z).2 h1
    have hz : (Φ z).1 = t₀ := hz
    rw [hz, sub_self, abs_zero] at h2
    have h3 : Φ z = Φ ⟨x, hvx⟩ := by rw [hΦx]; exact Prod.ext hz (rad_eq_zero.1 (le_antisymm h2 (rad_nonneg _)))
    exact congrArg Subtype.val (key.emb.embedding.injective h3)
  have hmem : ∀ z (hz : z ∈ suspCone B.toSingular.dsPart), z ∈ levelSlice Φ t₀ ↔ (Θ z).1 = t₀ := fun z hz => by
    rw [t3 ⟨z, suspCone_dsPart_subset hB hx hz⟩ hz]
    exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun h => ⟨_, h, rfl⟩⟩
  have hx0 : ∀ z, z ∈ suspCone B.toSingular.dsPart → z ≠ x := fun z hz e => Susp.notMem_O_iff.2 (LiftedSingularHSStructure.mem_suspCone_iff.1 hz).1 (e ▸ hx)
  refine ⟨⟨?_, ⟨⟨x, hvx⟩, by show (Φ _).1 = t₀; rw [hΦx], rfl⟩, ?_, ?_, Eventually.of_forall hcone, univ, univ_mem, ?_⟩, ?_⟩
  · exact (GX.AnnulusCollar.isClosed_offFutures hB hA hx).isClosedEmbedding_subtypeVal.isClosedMap _ ((isClosed_singleton.preimage continuous_fst).preimage key.emb.embedding.continuous)
  · -- edgeless off `x`: carried from `𝒫_θ` by the inverse of `Θ`
    have h1 : {w : ParticleSpace θ | w.1 = t₀} ∩ ({(t₀, apex)}ᶜ : Set (ParticleSpace θ)) ⊆ Θ.symm.source := by
      rintro w ⟨h1, h2⟩
      have h1 : w.1 = t₀ := h1
      rw [Θ.symm_source, t2]
      intro h3
      have h3 : rad w.2 ≤ |w.1 - t₀| := h3
      rw [h1, sub_self, abs_zero] at h3
      exact h2 (Prod.ext h1 (rad_eq_zero.1 (le_antisymm h3 (rad_nonneg _))))
    have h2 := t4.symm.isEdgeless_image h1 (isEdgeless_inter (level_facts t₀).2 ⟨_, isOpen_compl_singleton⟩)
    convert h2 using 1
    ext z
    constructor
    · rintro ⟨hz, hne⟩
      have h3 : z ∈ Θ.source := by rw [t1]; by_contra k; exact hne (hcone z hz k)
      refine ⟨Θ z, ⟨(hmem z (t1 ▸ h3)).1 hz, fun e => ?_⟩, Θ.left_inv h3⟩
      have h4 := Θ.map_source h3
      rw [t2, show Θ z = (t₀, apex) from e] at h4
      exact h4 (show rad (apex : SphHemiCone θ) ≤ _ by rw [show rad (apex : SphHemiCone θ) = 0 from dist_self _]; exact abs_nonneg _)
    · rintro ⟨w, hw, rfl⟩
      have h3 := Θ.map_target (h1 hw)
      rw [t1] at h3
      exact ⟨(hmem _ h3).2 (by rw [Θ.right_inv (h1 hw)]; exact hw.1), hx0 _ h3⟩
  · -- acausal off `x`: a causal curve between two of its points stays in `e(dS²(Σ))`
    rintro γ hγ hne g0 g1 ⟨s, hs, hns⟩
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hown : B.IsOwnCurve (-1) (KLe (-1)) γ := (B.isOwnCurve_iff_isCurve fun s hs k => hne s hs (Susp.eq_of_mem_O k hx)).2 hγ
    have hds : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ suspCone B.toSingular.dsPart := fun u hu => by
      by_contra k
      rcases (mem_closedCones_iff hB hx).1 k with j | j
      · have := hown.mem_causHull_future hB hu i1 hu.2 (B.ownCausalFuture_subset hB _ hx j)
        exact hne 1 i1 (hcone _ g1 fun k' => notMem_causHull B k' _ this)
      · have := hown.mem_causHull_past hB hu i0 hu.1 (B.ownCausalPast_subset hB _ hx j)
        exact hne 0 i0 (hcone _ g0 fun k' => notMem_causHull B k' _ this)
    refine (level_facts t₀).1 _ (t4.isCurve (isKInvariant_kle _) hγ fun u hu => t1 ▸ hds u hu) (fun _ _ => trivial) ((hmem _ (hds 0 i0)).1 g0) ((hmem _ (hds 1 i1)).1 g1) ⟨s, hs, fun e => hns ?_⟩
    exact Θ.injOn (t1 ▸ hds s hs) (t1 ▸ hds 0 i0) e
  · -- crossing
    rintro Γ hΓ - h0 h1
    simp only [OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_source, inter_univ]
    by_cases hv : ∃ s ∈ Icc (0 : ℝ) 1, Γ s = x
    · obtain ⟨s, hs, e⟩ := hv
      exact ⟨s, hs, x, ⟨⟨x, hvx⟩, by show (Φ _).1 = t₀; rw [hΦx], rfl⟩, e.symm⟩
    push Not at hv
    obtain ⟨a, b, ha, hab, hb, hoff, ca, cb, hmid⟩ := exists_between_cones hB hA hx hΓ h0 h1 hv
    have hba : 0 < b - a := sub_pos.2 hab
    have hI : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc a b := fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    classical
    let c : ℝ → offFutures B x := fun s => if k : Γ (a + (b - a) * s) ∈ offFutures B x then ⟨_, k⟩ else ⟨x, hvx⟩
    have hc1 : ∀ s ∈ Icc (0 : ℝ) 1, (c s : Susp S) = Γ (a + (b - a) * s) := fun s hs => by
      have : c s = ⟨_, hoff _ (hI s hs)⟩ := dif_pos _
      rw [this]
    have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, a + (b - a) * s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨ha.trans (hI s hs).1, (hI s hs).2.trans hb⟩
    have hcne : ∀ s ∈ Icc (0 : ℝ) 1, (c s : Susp S) ≠ x := fun s hs => by rw [hc1 s hs]; exact hv _ (hIcc s hs)
    have hreg : ∀ s ∈ Icc (0 : ℝ) 1, (c s : Susp S) ∉ (B.kSuspStructure (-1)).sing := fun s hs k => hcne s hs ((mem_sing_iff_eq_vertex hB hA hx (c s).2).1 k)
    have hΓ' : (B.kSuspStructure (-1)).IsCurve (KLt (-1)) Γ := (B.isOwnCurve_iff_isCurve fun s hs k => hv s hs (Susp.eq_of_mem_O k hx)).1 hΓ
    have hγ := (isCurve_iff_of_isEmbeddingOn key.emb (isKInvariant_klt _) hreg).1 (GX.SlicePush.isCurve_congr_Icc (hΓ'.comp_affine ha hab hb) hc1)
    have hγ' := hγ.mono fun _ _ => KLt.kle
    have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have ih : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hrg : ∀ s, |(Φ (c s)).1 - t₀| ≤ rad (Φ (c s)).2 := fun s => by
      have : Φ (c s) ∈ range Φ := mem_range_self _
      rw [key.range] at this; exact not_lt.1 this
    have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rad (Φ (c s)).2 := fun s hs => by
      refine lt_of_le_of_ne (rad_nonneg _) fun e => hcne s hs ?_
      have h2 := hrg s
      rw [← e] at h2
      have h3 : Φ (c s) = Φ ⟨x, hvx⟩ := by
        rw [hΦx]; exact Prod.ext (by have := abs_eq_zero.1 (le_antisymm h2 (abs_nonneg _)); show (Φ (c s)).1 = t₀; linarith) (rad_eq_zero.1 e.symm)
      exact congrArg Subtype.val (key.emb.embedding.injective h3)
    have hhalf : |(Φ (c (1 / 2))).1 - t₀| < rad (Φ (c (1 / 2))).2 := by
      by_contra k
      refine (key.cone _).1 (show rad _ ≤ |_ - t₀| from not_lt.1 k) ?_
      rw [hc1 _ ih]; exact hmid _ ⟨by linarith, by linarith⟩
    have hid := (particleStructure θ).isIso_refl
    have d0 : dist (Φ (c 0)).2 (Φ (c (1 / 2))).2 ≤ (Φ (c (1 / 2))).1 - (Φ (c 0)).1 := dist_le_of_isCurve_sub hid hγ' le_rfl (by norm_num) ih.2 fun _ _ => trivial
    have d1 : dist (Φ (c (1 / 2))).2 (Φ (c 1)).2 ≤ (Φ (c 1)).1 - (Φ (c (1 / 2))).1 := dist_le_of_isCurve_sub hid hγ' ih.1 (by norm_num) le_rfl fun _ _ => trivial
    have e0 : rad (Φ (c 0)).2 ≤ |(Φ (c 0)).1 - t₀| := (key.cone _).2 (by rw [hc1 0 i0, mul_zero, add_zero]; exact ca)
    have e1 : rad (Φ (c 1)).2 ≤ |(Φ (c 1)).1 - t₀| := (key.cone _).2 (by rw [hc1 1 i1, mul_one, add_sub_cancel]; exact cb)
    have r0 := rad_le_add_dist (Φ (c 0)).2 (Φ (c (1 / 2))).2
    have r1 := rad_le_add_dist (Φ (c 1)).2 (Φ (c (1 / 2))).2
    rw [dist_comm] at r1
    have hh := abs_lt.1 hhalf
    have p0 := hpos 0 i0
    have p1 := hpos 1 i1
    have s0 : (Φ (c 0)).1 < t₀ := by
      by_contra k
      rw [abs_of_nonneg (by linarith)] at e0
      linarith [hh.2]
    have s1 : t₀ < (Φ (c 1)).1 := by
      by_contra k
      rw [abs_of_nonpos (by linarith)] at e1
      linarith [hh.1]
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc (zero_le_one (α := ℝ)) (continuous_fst.comp_continuousOn hγ.1) (show t₀ ∈ Icc (Φ (c 0)).1 (Φ (c 1)).1 from ⟨s0.le, s1.le⟩)
    exact ⟨_, hIcc s hs, c s, ⟨c s, e, rfl⟩, hc1 s hs⟩
  · -- homeomorphic to the disc `H_θ`
    have h1 : levelSlice Φ t₀ ≃ₜ (Φ ⁻¹' {w | w.1 = t₀} : Set (offFutures B x)) := (IsEmbedding.subtypeVal.homeomorphImage _).symm
    have h2 : (Φ ⁻¹' {w | w.1 = t₀} : Set (offFutures B x)) ≃ₜ (Φ '' (Φ ⁻¹' {w | w.1 = t₀}) : Set (ParticleSpace θ)) := key.emb.embedding.homeomorphImage _
    have h3 : Φ '' (Φ ⁻¹' {w | w.1 = t₀}) = {w | w.1 = t₀} := image_preimage_eq_of_subset fun w hw => by
      rw [key.range]
      intro k
      have k : rad w.2 < |w.1 - t₀| := k
      rw [show w.1 = t₀ from hw, sub_self, abs_zero] at k
      exact k.not_ge (rad_nonneg _)
    have h4 : ({w | w.1 = t₀} : Set (ParticleSpace θ)) ≃ₜ SphHemiCone θ :=
      { toFun := fun w => w.1.2, invFun := fun y => ⟨(t₀, y), rfl⟩, left_inv := fun w => Subtype.ext (Prod.ext (show t₀ = w.1.1 from w.2.symm) rfl), right_inv := fun _ => rfl,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    exact ⟨h1.trans (h2.trans ((Homeomorph.setCongr h3).trans (h4.trans SphHemiCone.polarHomeo)))⟩

omit [TopologicalSpace S] hθ0 in
/-- **All the hypotheses of `example_slice` at once**, for every `θ > 0`: `M̂ = e(Σ)`, homeomorphic to `ℂ × ℝ`, its vertex an interaction with three singular lines, `φ` the identity (`GX.SurgeryExample.instance_three_lines`), and `S₀ ≃ₜ ℂ` the part over `{t = 0}`. -/
theorem instance_slice {θ : ℝ} (hθ : 0 < θ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (x : Susp S) (S₀ : Set (Susp S)), IsLiftedSingularHSSurface S B ∧ IsKeySphere B.toSingular θ ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧
      SecondCountableTopology (Susp S) ∧ IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧ (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp S)) ∧ x ∈ (OpenPartialHomeomorph.refl (Susp S)).source ∧
      IsInteractionSlice (B.kSuspStructure (-1)) B (OpenPartialHomeomorph.refl (Susp S)) x S₀ ∧ Nonempty (S₀ ≃ₜ ℂ) ∧ Nonempty (Susp S ≃ₜ ℂ × ℝ) := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨S, _, B, x, hB, hK, h3, hI, hid, hxs, -⟩ := instance_three_lines hθ
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, ha⟩ := hK.angle
  have hx : x ∈ (Susp.O : Set (Susp S)) := hI.interaction.map_mem_O hB hid hxs
  obtain ⟨Φ, key⟩ := exists_keyEmbedding hB hK.regular hP hf he ha hx 0
  obtain ⟨h1, h2⟩ := isInteractionSlice_levelSlice hB hK.regular hx key
  obtain ⟨e⟩ := SurgeryCorollary.nonempty_susp_homeo hK.regular.sphere.some
  exact ⟨S, inferInstance, B, x, levelSlice Φ 0, hB, hK, h3, e.secondCountableTopology, hI, hid, hxs, h1, h2, ⟨e⟩⟩

end Instance

end GX.SurgerySlice
