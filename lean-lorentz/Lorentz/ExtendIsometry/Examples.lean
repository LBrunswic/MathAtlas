import Lorentz.ExtendIsometry.Main
import Lorentz.IsometryRigid.Examples

/-!
# Instance of Lemma 3.8: a half-space of Minkowski space and a boost

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked.

* `isTimelikeCauchyOn_halfSpace`: `t = 0` is a Cauchy surface of the half-space `t < a`, `a > 0`, of `ℝ × F`.
* `boost_halfSpace_isCommonDevelopment`: the half-plane `t < a` with a boost `ψ` satisfies **every hypothesis of the
  lemma** (`TimeOrientation.IsCommonDevelopment`), for two copies of the Minkowski plane and `S = {t = 0}`.
* `boost_halfSpace_correspondingSet`: there `C` is the whole line `t = a`, so the conclusion is not empty.
* `boost_halfSpace_extension`: the extension given by the lemma is the boost on `t ≤ a`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` finite-dimensional | ✓ carried for the half-space; `F = ℝ` for the boosts |

## SCOPE (disclosed)

* In this instance the extension is isometric everywhere, the spaces being flat. That `φ` need not be isometric
  beyond `closure U` for smooth metrics is not shown.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section HalfSpace

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The half-space `t < a` of Minkowski space. -/
def halfSpace (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (a : ℝ) : Opens (ℝ × F) :=
  ⟨{z | z.1 < a}, isOpen_lt continuous_fst continuous_const⟩

/-- A causal curve of Minkowski space whose time is bounded above has a future end point. -/
theorem exists_isFutureEnd_of_bddAbove {I : Set ℝ} {c : ℝ → ℝ × F} (hI : I.Nonempty)
    (hc : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1) {B : ℝ}
    (hB : ∀ t ∈ I, (c t).1 ≤ B) : ∃ y : ℝ × F, y.1 ≤ B ∧ IsFutureEnd I c y := by
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  haveI : Nonempty I := hI.to_subtype
  have hbdd : BddAbove ((fun t ↦ (c t).1) '' I) := ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
  have hne : ((fun t ↦ (c t).1) '' I).Nonempty := hI.image _
  set b := sSup ((fun t ↦ (c t).1) '' I) with hb
  have hub : ∀ t ∈ I, (c t).1 ≤ b := fun t ht ↦ le_csSup hbdd (mem_image_of_mem _ ht)
  have hcauchy : Cauchy (map (fun t : I ↦ c t) atTop) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne (show b - ε / 2 < b by linarith)
    refine ⟨_, image_mem_map (Ici_mem_atTop (⟨t, ht⟩ : I)), ?_⟩
    have key : ∀ s ∈ I, t ≤ s → dist (c s) (c t) < ε / 2 := fun s hs hts ↦ by
      have h2 := hc t ht s hs hts
      have h3 := hub s hs
      have h4 : (c t).1 ≤ (c s).1 := by linarith [norm_nonneg ((c s).2 - (c t).2)]
      have h1 : b - ε / 2 < (c t).1 := h1
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_of_nonneg (by linarith), dist_eq_norm]
      constructor <;> linarith
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    have h5 := dist_triangle_right (c s) (c s') (c t)
    linarith [key s s.2 hs, key s' s'.2 hs']
  obtain ⟨y, hy⟩ := CompleteSpace.complete hcauchy
  have hy' : Tendsto (fun t : I ↦ c t) atTop (𝓝 y) := hy
  refine ⟨y, ?_, fun O hO ↦ ?_⟩
  · exact le_of_tendsto ((continuous_fst.tendsto y).comp hy') (Eventually.of_forall fun t ↦ hB t t.2)
  · obtain ⟨t, ht⟩ := eventually_atTop.1 (hy'.eventually hO)
    exact ⟨t, t.2, fun s hs hts ↦ ht ⟨s, hs⟩ hts⟩

/-- **The slice `t = 0` is a Cauchy surface of the half-space `t < a`, `a > 0`**, for the timelike curves
piecewise of class C^n, `n ≠ 0`. -/
theorem isTimelikeCauchyOn_halfSpace {n : ℕ∞ω} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a) :
    (minkowskiTime F).IsTimelikeCauchyOn n (halfSpace F a) {z | z.1 = 0} := by
  intro I c hc
  have hlt : ∀ s ∈ I, ∀ t ∈ I, s < t → ‖(c t).2 - (c s).2‖ < (c t).1 - (c s).1 := fun s hs t ht h ↦
    minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun s hs t ht h ↦ by
    rcases h.eq_or_lt with rfl | h
    · simp
    · exact (hlt s hs t ht h).le
  have hpos : ∃ t ∈ I, 0 ≤ (c t).1 := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove hc.nonempty hle fun t ht ↦ (hn t ht).le
    exact hc.not_isFutureEnd y (show y.1 < a by linarith) hend
  have hneg : ∃ t ∈ I, (c t).1 ≤ 0 := by
    by_contra hn
    push Not at hn
    -- the time-reversed curve
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove (I := -I) (B := 0)
      (c := fun t ↦ (-(c (-t)).1, (c (-t)).2)) (by
        obtain ⟨t, ht⟩ := hc.nonempty; exact ⟨-t, by simpa using ht⟩)
      (fun s hs t ht hst ↦ by
        have h1 := hle (-t) ht (-s) hs (by linarith)
        rw [norm_sub_rev] at h1
        change ‖(c (-t)).2 - (c (-s)).2‖ ≤ -(c (-t)).1 - -(c (-s)).1
        linarith) (fun t ht ↦ by
        have h1 := hn (-t) ht
        change -(c (-t)).1 ≤ 0
        linarith)
    have hend' : IsPastEnd I c (-y.1, y.2) := by
      rw [← isFutureEnd_neg]
      intro O hO
      have hcont : Continuous fun z : ℝ × F ↦ (-z.1, z.2) := by fun_prop
      obtain ⟨t, ht, h1⟩ := hend _ (hcont.continuousAt.preimage_mem_nhds hO)
      exact ⟨t, ht, fun s hs hts ↦ by simpa using h1 s hs hts⟩
    -- its time is at most the one of a point of the curve
    obtain ⟨s, hs⟩ := hc.nonempty
    refine hc.not_isPastEnd _ (?_ : -y.1 < a) hend'
    have h2 : -y.1 ≤ (c s).1 := by
      by_contra h3
      push Not at h3
      obtain ⟨t, ht, h4⟩ := hend' {z | (c s).1 < z.1}
        ((isOpen_lt continuous_const continuous_fst).mem_nhds h3)
      have h5 : min t s ∈ I := by rcases min_choice t s with h | h <;> rw [h] <;> assumption
      have h6 : (c s).1 < (c (min t s)).1 := h4 _ h5 (min_le_left _ _)
      have h7 := hle _ h5 s hs (min_le_right _ _)
      linarith [norm_nonneg ((c s).2 - (c (min t s)).2)]
    exact h2.trans_lt (hc.mapsTo hs)
  obtain ⟨t₁, ht₁, h1⟩ := hneg
  obtain ⟨t₂, ht₂, h2⟩ := hpos
  have hex : ∃ t ∈ I, (c t).1 = 0 := by
    rcases le_total t₁ t₂ with h | h
    · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h (continuous_fst.comp_continuousOn
        ((hc.continuousOn hn).mono (hc.ordConnected.out ht₁ ht₂))) (show (0 : ℝ) ∈ _ from ⟨h1, h2⟩)
      exact ⟨t, hc.ordConnected.out ht₁ ht₂ ht, ht0⟩
    · have := (norm_nonneg _).trans (hle t₂ ht₂ t₁ ht₁ h)
      exact ⟨t₁, ht₁, by linarith⟩
  obtain ⟨t, ht, ht0⟩ := hex
  refine ⟨c t, ⟨mem_image_of_mem c ht, ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : (c s).1 = 0 := hs0
  rcases lt_trichotomy s t with h | h | h
  · have := (norm_nonneg _).trans_lt (hlt s hs t ht h); linarith
  · rw [h]
  · have := (norm_nonneg _).trans_lt (hlt t ht s hs h); linarith

end HalfSpace

/-! ### A boost of the half-plane -/

section Boost

variable {b s : ℝ}

theorem boost_injective (h : b ^ 2 - s ^ 2 = 1) : Injective (boost b s) := by
  intro v w hvw
  have h1 : b * v.1 + s * v.2 = b * w.1 + s * w.2 := congrArg Prod.fst hvw
  have h2 : s * v.1 + b * v.2 = s * w.1 + b * w.2 := congrArg Prod.snd hvw
  refine Prod.ext ?_ ?_
  · linear_combination b * h1 - s * h2 - (v.1 - w.1) * h
  · linear_combination b * h2 - s * h1 - (v.2 - w.2) * h

theorem boost_surjective (h : b ^ 2 - s ^ 2 = 1) : Surjective (boost b s) := fun v ↦
  ⟨(b * v.1 - s * v.2, b * v.2 - s * v.1), by
    refine Prod.ext ?_ ?_
    · change b * (b * v.1 - s * v.2) + s * (b * v.2 - s * v.1) = v.1
      linear_combination v.1 * h
    · change s * (b * v.1 - s * v.2) + b * (b * v.2 - s * v.1) = v.2
      linear_combination v.2 * h⟩

/-- **The half-plane `t < a` of the Minkowski plane, with a boost**, satisfies every hypothesis of the lemma:
it is a common development of two copies of the plane, `S = {t = 0}`. -/
theorem boost_halfSpace_isCommonDevelopment (h : b ^ 2 - s ^ 2 = 1) (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    (minkowskiTime ℝ).IsCommonDevelopment (minkowskiTime ℝ) ∞ ∞ (halfSpace ℝ a) (boost b s)
      {z | z.1 = 0} := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hS := TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (n := ∞) hn
    (minkowskiTime_isCauchySurface (F := ℝ))
  exact
    { isMorOn := boost_isMorOn h hb _ _
      injOn := (boost_injective h).injOn
      globallyHyperbolic := minkowskiTime_globallyHyperbolic
      globallyHyperbolic' := minkowskiTime_globallyHyperbolic
      subset := fun z hz ↦ by
        change z.1 < a
        rw [show z.1 = 0 from hz]; exact ha
      cauchy := hS
      cauchyOn := isTimelikeCauchyOn_halfSpace hn ha
      cauchy' := hS.image rfl hn (boost_isMorOn h hb _ ⊤) (boost_injective h).injOn
        (by simp [(boost_surjective h).range_eq]) fun _ _ ↦ trivial }

/-- In this instance `C` is the whole boundary line `t = a`. -/
theorem boost_halfSpace_correspondingSet {a : ℝ} : Causal.CBG.correspondingSet
    (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) = {z | z.1 = a} := by
  have hfr : frontier (halfSpace ℝ a : Set (ℝ × ℝ)) = {z | z.1 = a} := by
    have h1 : (halfSpace ℝ a : Set (ℝ × ℝ)) = Iio a ×ˢ univ := by ext z; simp [halfSpace]
    rw [h1, frontier_prod_univ_eq, frontier_Iio]
    ext z; simp
  ext p
  constructor
  · intro hp; rw [← hfr]; exact hp.1
  · intro hp
    rw [← hfr] at hp
    haveI := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hp)
    exact ⟨hp, boost b s p, Causal.CBG.corresponds_iff_mapClusterPt.2
      (((boost b s).continuous.tendsto p).mono_left nhdsWithin_le_nhds).mapClusterPt⟩

/-- **The lemma for the half-plane and a boost**: `ψ` extends to `t ≤ a`, and the extension is the boost. -/
theorem boost_halfSpace_extension (h : b ^ 2 - s ^ 2 = 1) (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ, EqOn Ψ (boost b s) {z | z.1 ≤ a} ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Ψ {z | z.1 ≤ a} ∧ InjOn Ψ {z | z.1 ≤ a} := by
  obtain ⟨-, Ψ, h1, h2, h3, h4, -⟩ := (boost_halfSpace_isCommonDevelopment h hb ha).sbierski_lemma_3_8 rfl
    (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)
  have hU : (halfSpace ℝ a : Set (ℝ × ℝ)) ∪ Causal.CBG.correspondingSet
      (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) = {z | z.1 ≤ a} := by
    rw [boost_halfSpace_correspondingSet]
    ext z
    change z.1 < a ∨ z.1 = a ↔ z.1 ≤ a
    exact le_iff_lt_or_eq.symm
  rw [hU] at h3 h4
  refine ⟨Ψ, fun z hz ↦ ?_, h4, h3⟩
  rcases (le_iff_lt_or_eq.1 (show z.1 ≤ a from hz)) with h5 | h5
  · exact h1 h5
  · have hzC : z ∈ Causal.CBG.correspondingSet (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) := by
      rw [boost_halfSpace_correspondingSet]; exact h5
    exact (h2 z hzC).2.eq_of_tendsto (((boost b s).continuous.tendsto z).mono_left nhdsWithin_le_nhds)

end Boost

end Lorentz
