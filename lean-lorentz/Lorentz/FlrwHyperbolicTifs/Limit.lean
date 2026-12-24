import Lorentz.FlrwHyperbolicModel

/-!
# The limit in Minkowski space of a curve of an FLRW spacetime with `K = -1`

Programme target T-loc-flrw-hyperbolic-tifs (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.8,
quoted by the lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (Footnote 12, `:875–877`) Exact Milne spacetime embeds isometrically into Minkowski spacetime. This embedding can be used to give an alternative proof of Proposition 3.8.

This is that proof. `γ` over `]0, 1]` is chronal (`IsChronalPast`; the timelike curves are), `X(s) = ρ(t) (√(1 + |x|²), x)` its image in the light cone of the origin of Minkowski space (`Lorentz.FlrwHyperbolicModel`).

* `exists_limit_of_cone`, `IsChronalPast.exists_isConeLimit`: `X(s)` has a limit `P` as `s → 0`, with `|P₂| ≤ P₁`, below all the `X(s)` (`IsConeLimit`).
* **`IsConeLimit.mem_futureUnion_iff`**: `y ∈ ⋃ I⁺(γ(s))` if and only if the image of `y` is in `I⁺(P)`.
* **`IsConeLimit.norm_eq`**: without particle horizons and without a past end point of `γ`, `|P₂| = P₁`: `P` is on the light cone, `P = 0` included.

## Hypothesis checklist

| paper | here |
|---|---|
| `J = ]0, ∞[`, `a` of class C² | ⚠ weakened: an open interval, `a` continuous |
| `γ` timelike, piecewise smooth | ⚠ weakened: chronal; continuity is not asked |
| no particle horizons | ✓ in `norm_eq` only |

## SCOPE (disclosed)

* With particle horizons `P` can be a point of the hyperboloid `|P| = inf ρ > 0`; this case is not described.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The limit of a decreasing curve in Minkowski space -/

omit [InnerProductSpace ℝ V] in
/-- A curve over `]0, 1]` that increases for `≤` of Minkowski space and stays in the future cone of the origin has a limit at `0`, in the closed cone, below all its points. -/
theorem exists_limit_of_cone [CompleteSpace V] {X : ℝ → ℝ × V} (hX : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(X s).2‖ < (X s).1)
    (hle : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) 1, s ≤ s' → ‖(X s').2 - (X s).2‖ ≤ (X s').1 - (X s).1) :
    ∃ P : ℝ × V, Tendsto X (𝓝[>] 0) (𝓝 P) ∧ ‖P.2‖ ≤ P.1 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ‖(X s).2 - P.2‖ ≤ (X s).1 - P.1 := by
  have hI : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
  have hmono : MonotoneOn (fun s ↦ (X s).1) (Ioo 0 1) := fun s hs s' hs' h ↦
    sub_nonneg.1 ((norm_nonneg _).trans (hle s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ h))
  have h1 := hmono.tendsto_nhdsWithin_Ioo_right (by simp) ⟨0, by
    rintro _ ⟨s, hs, rfl⟩; exact (norm_nonneg _).trans (hX s ⟨hs.1, hs.2.le⟩).le⟩
  set P₁ := sInf ((fun s ↦ (X s).1) '' Ioo 0 1)
  -- the space part is Cauchy
  have h2 : Cauchy (map (fun s ↦ (X s).2) (𝓝[>] (0 : ℝ))) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 ∧ dist (X s).1 P₁ < ε / 2 :=
      Filter.Eventually.and hI (Metric.tendsto_nhds.1 h1 _ (half_pos hε))
    refine ⟨_, image_mem_map h3, ?_⟩
    rintro _ ⟨s, ⟨hs, hsd⟩, rfl⟩ _ ⟨s', ⟨hs', hsd'⟩, rfl⟩
    rw [Real.dist_eq, abs_lt] at hsd hsd'
    have key : ∀ u v, u ∈ Ioc (0 : ℝ) 1 → v ∈ Ioc (0 : ℝ) 1 → u ≤ v → (X v).1 - (X u).1 < ε → dist (X u).2 (X v).2 < ε := fun u v hu hv h h' ↦ by
      rw [dist_comm, dist_eq_norm]; exact (hle u hu v hv h).trans_lt h'
    rcases le_total s s' with h | h
    · exact key s s' hs hs' h (by linarith)
    · rw [dist_comm]; exact key s' s hs' hs h (by linarith)
  obtain ⟨P₂, h3⟩ := CompleteSpace.complete h2
  replace h3 : Tendsto (fun s ↦ (X s).2) (𝓝[>] 0) (𝓝 P₂) := h3
  have h4 : Tendsto X (𝓝[>] 0) (𝓝 (P₁, P₂)) := h1.prodMk_nhds h3
  refine ⟨(P₁, P₂), h4, le_of_tendsto_of_tendsto h3.norm h1 ?_, fun s hs ↦ ?_⟩
  · filter_upwards [hI] with s hs using (hX s hs).le
  · refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub h3).norm) (tendsto_const_nhds.sub h1) ?_
    filter_upwards [Ioc_mem_nhdsGT hs.1] with s' hs'
    exact hle s' ⟨hs'.1, hs'.2.trans hs.2⟩ s hs hs'.2

/-! ### The future of the limit -/

section Flrw

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t} (h₀ : t₀ ∈ J) {γ : ℝ → J × V}

variable (ha ha0) in
/-- `γ` over `]0, 1]` is **chronal**: `γ(s) ≪ γ(s')` for `s < s'`. The future-directed timelike curves are (`IsPiecewiseTimelike.lt_of_lt`). -/
def IsChronalPast (γ : ℝ → J × V) : Prop := ∀ s ∈ Ioc (0 : ℝ) 1, ∀ s' ∈ Ioc (0 : ℝ) 1, s < s' → (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ (γ s) (γ s')

variable (ha ha0) in
/-- **The TIF of `γ`**, `⋃ I⁺(γ(s))` over `]0, 1]`. -/
def futureUnion (γ : ℝ → J × V) : Set (J × V) := ⋃ s ∈ Ioc (0 : ℝ) 1, (flrwTime J (hypMetric V) ha ha0).causality.Iplus ⊤ {γ s}

theorem mem_futureUnion {y : J × V} : y ∈ futureUnion ha ha0 γ ↔ ∃ s ∈ Ioc (0 : ℝ) 1, (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ (γ s) y := by
  simp only [futureUnion, mem_iUnion₂, Causal.Precausality.mem_Iplus_singleton, exists_prop]

theorem isChronalPast_of_isPiecewiseTimelike {n : ℕ∞ω} (hn : n ≠ 0) (h : (flrwTime J (hypMetric V) ha ha0).IsPiecewiseTimelike n (Ioc 0 1) γ) : IsChronalPast ha ha0 γ :=
  fun _ hs _ hs' hss ↦ h.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' hss

/-- `P` is **the limit of `γ` in Minkowski space**, by `(t, x) ↦ ρ(t) (√(1 + |x|²), x)`. -/
structure IsConeLimit (a : ℝ → ℝ) (t₀ : ℝ) (γ : ℝ → J × V) (P : ℝ × V) : Prop where
  tendsto : Tendsto (fun s ↦ coneMap a t₀ (γ s)) (𝓝[>] 0) (𝓝 P)
  mem : ‖P.2‖ ≤ P.1
  le : ∀ s ∈ Ioc (0 : ℝ) 1, ‖(coneMap a t₀ (γ s)).2 - P.2‖ ≤ (coneMap a t₀ (γ s)).1 - P.1

include hJ h₀ in
theorem IsChronalPast.exists_isConeLimit [CompleteSpace V] (h : IsChronalPast ha ha0 γ) : ∃ P, IsConeLimit a t₀ γ P := by
  obtain ⟨P, h1, h2, h3⟩ := exists_limit_of_cone (X := fun s ↦ coneMap a t₀ (γ s)) (fun s _ ↦ coneMap_mem_cone _) fun s hs s' hs' hss ↦ by
    rcases hss.eq_or_lt with rfl | hss
    · simp
    · exact (minkowskiTime_lt_iff.1 ((flrw_hyp_lt_iff_minkowski hJ h₀ _ _).1 (h s hs s' hs' hss))).le
  exact ⟨P, h1, h2, h3⟩

include hJ h₀ in
/-- **The futures of the points of `γ` cover the future of its limit `P`**: `y ∈ ⋃ I⁺(γ(s))` if and only if the image of `y` is in `I⁺(P)`. -/
theorem IsConeLimit.mem_futureUnion_iff {P : ℝ × V} (h : IsConeLimit a t₀ γ P) {y : J × V} :
    y ∈ futureUnion ha ha0 γ ↔ ‖(coneMap a t₀ y).2 - P.2‖ < (coneMap a t₀ y).1 - P.1 := by
  simp only [mem_futureUnion, flrw_hyp_lt_iff_minkowski hJ h₀, minkowskiTime_lt_iff]
  constructor
  · rintro ⟨s, hs, h1⟩
    have h2 := norm_sub_le_norm_sub_add_norm_sub (coneMap a t₀ y).2 (coneMap a t₀ (γ s)).2 P.2
    linarith [h.le s hs]
  · intro h1
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖(coneMap a t₀ y).2 - (coneMap a t₀ (γ s)).2‖ < (coneMap a t₀ y).1 - (coneMap a t₀ (γ s)).1 :=
      (tendsto_const_nhds.sub ((continuous_snd.tendsto P).comp h.tendsto)).norm.eventually_lt (tendsto_const_nhds.sub ((continuous_fst.tendsto P).comp h.tendsto)) h1
    obtain ⟨s, h3, h4⟩ := (h2.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨s, h4, h3⟩

include hJ ha ha0 h₀ in
/-- **Without particle horizons, a curve without a past end point has its limit on the light cone** `{|P₂| = P₁}`. -/
theorem IsConeLimit.norm_eq {P : ℝ × V} (h : IsConeLimit a t₀ γ P) (hH : HasNoHorizon J a) (hend : ∀ x, ¬ IsPastEnd (Ioc 0 1) γ x) : ‖P.2‖ = P.1 := by
  by_contra hne
  have hP : ‖P.2‖ < P.1 := lt_of_le_of_ne h.mem hne
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := by simp
  have hK : P ∈ coneBand V (radiusInterval hJ ha ha0 h₀) := ⟨hP, Ioc_subset_radiusInterval hH (flrwRadius_mem (γ 1).1) ⟨coneNorm_pos hP, by
    rw [← coneNorm_coneMap (V := V)]; exact (coneNorm_le hP (h.le 1 h1)).2⟩⟩
  let e := coneDiffeo V hJ ha ha0 h₀ (m := 0) (by simpa using ha)
  have h2 : Tendsto (fun s ↦ e (γ s)) (𝓝[>] 0) (𝓝 ⟨P, hK⟩) := tendsto_subtype_rng.2 h.tendsto
  have h3 : Tendsto γ (𝓝[>] 0) (𝓝 (e.symm ⟨P, hK⟩)) := by
    have := (e.symm.contMDiff.continuous.tendsto ⟨P, hK⟩).comp h2
    simpa [comp_def] using this
  refine hend (e.symm ⟨P, hK⟩) fun O hO ↦ ?_
  obtain ⟨ε, hε, h4⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h3 hO)
  exact ⟨min ε 1, ⟨lt_min hε one_pos, min_le_right _ _⟩, fun s hs hsm ↦ h4 ⟨hs.1, hsm.trans (min_le_left _ _)⟩⟩

end Flrw

end WarpedProduct

end Lorentz
