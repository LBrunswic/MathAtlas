import Lorentz.SmoothCausal.Corresponding
import Lorentz.SmoothCausal.Immersion
import Lorentz.ExtendIsometry.Examples

/-!
# Instances: a Cauchy surface with a null piece in the Minkowski plane

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**

* `nullStep`, the graph `t = max 0 (min x 1)`: `nullStep_isTimelikeCauchyOn`, a Cauchy surface for the timelike curves;
  `nullStep_not_isCauchySurface`, **not one of ETT**, since it has a null piece. So the theorems for `IsTimelikeCauchyOn`
  are not consequences of those for ETT's notion. `nullStep_compactSlabs`: its slabs, in the plane and in `t < a`.
* `nullStep_isCommonDevelopment`: the half-plane `t < a`, `a > 1`, with a boost `ψ` and this surface, satisfies every
  hypothesis of the setting. `nullStep_prop_3_7`, `nullStep_lemma_3_9_and_3_11`, `nullStep_lemma_3_3`: the four statements
  there, the hypothesis of Lemma 3.9 (`C ∩ J⁺(S) ≠ ∅`) included.
* `boost_five_four`: a boost that is not the identity.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of `IsCommonDevelopment` | ✓ all proved for this instance |

## SCOPE (disclosed)

* The metric is flat. `nullStep` is not a smooth hypersurface at its two corners; the theorems do not ask it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

/-! ## 1. A Cauchy surface with a null piece -/

/-- The function `0` for `x ≤ 0`, `x` on `[0, 1]`, `1` for `x ≥ 1`. -/
def nullStepFun (x : ℝ) : ℝ := max 0 (min x 1)

/-- **The graph `t = nullStepFun x`** in the Minkowski plane. It contains the null segment from `(0, 0)` to
`(1, 1)`. -/
def nullStep : Set (ℝ × ℝ) := {z | z.1 = nullStepFun z.2}

theorem nullStepFun_mem (x : ℝ) : nullStepFun x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem abs_nullStepFun_sub_le (x y : ℝ) : |nullStepFun x - nullStepFun y| ≤ |x - y| := by
  unfold nullStepFun
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]

theorem continuous_nullStepFun : Continuous nullStepFun := by unfold nullStepFun; fun_prop

/-- **`nullStep` is a Cauchy surface for the timelike curves** of every open set `W` that contains `{t ≤ 1}` and
the points below its own points in time: the plane, the half-planes `t < a`, `a > 1`. -/
theorem nullStep_isTimelikeCauchyOn {n : ℕ∞ω} (hn : n ≠ 0) {W : Opens (ℝ × ℝ)}
    (hW : ∀ z : ℝ × ℝ, z.1 ≤ 1 → z ∈ W) (hW' : ∀ z ∈ W, ∀ y : ℝ × ℝ, y.1 ≤ z.1 → y ∈ W) :
    (minkowskiTime ℝ).IsTimelikeCauchyOn n W nullStep := by
  intro I c hc
  have hlt : ∀ s ∈ I, ∀ t ∈ I, s < t → ‖(c t).2 - (c s).2‖ < (c t).1 - (c s).1 := fun s hs t ht h ↦
    minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)
  have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun s hs t ht h ↦ by
    rcases h.eq_or_lt with rfl | h
    · simp
    · exact (hlt s hs t ht h).le
  let f : ℝ → ℝ := fun t ↦ (c t).1 - nullStepFun (c t).2
  have hf : ∀ s ∈ I, ∀ t ∈ I, s < t → f s < f t := fun s hs t ht h ↦ by
    have h1 := hlt s hs t ht h
    have h2 := (abs_le.1 (abs_nullStepFun_sub_le (c t).2 (c s).2)).2
    rw [Real.norm_eq_abs] at h1
    simp only [f]; linarith
  have hpos : ∃ t ∈ I, 0 ≤ f t := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ t ∈ I, (c t).1 ≤ 1 := fun t ht ↦ by
      have := hcon t ht
      simp only [f] at this
      linarith [(nullStepFun_mem (c t).2).2]
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove hc.nonempty hle h1
    exact hc.not_isFutureEnd y (hW y hy) hend
  have hneg : ∃ t ∈ I, f t ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ t ∈ I, 0 ≤ (c t).1 := fun t ht ↦ by
      have := hcon t ht
      simp only [f] at this
      linarith [(nullStepFun_mem (c t).2).1]
    -- the time-reversed curve
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove (I := -I) (B := 0)
      (c := fun t ↦ (-(c (-t)).1, (c (-t)).2)) hc.nonempty.neg
      (fun s hs t ht hst ↦ by
        have h1 := hle (-t) ht (-s) hs (by linarith)
        rw [norm_sub_rev] at h1
        change ‖(c (-t)).2 - (c (-s)).2‖ ≤ -(c (-t)).1 - -(c (-s)).1
        linarith) (fun t ht ↦ by
        have h1 := h0 (-t) ht
        change -(c (-t)).1 ≤ 0
        linarith)
    have hend' : IsPastEnd I c (-y.1, y.2) := by
      rw [← isFutureEnd_neg]
      intro O hO
      have hcont : Continuous fun z : ℝ × ℝ ↦ (-z.1, z.2) := by fun_prop
      obtain ⟨t, ht, h1⟩ := hend _ (hcont.continuousAt.preimage_mem_nhds hO)
      exact ⟨t, ht, fun s hs hts ↦ by simpa using h1 s hs hts⟩
    obtain ⟨s, hs⟩ := hc.nonempty
    refine hc.not_isPastEnd _ (hW' _ (hc.mapsTo hs) _ (?_ : -y.1 ≤ (c s).1)) hend'
    by_contra h3
    push Not at h3
    obtain ⟨t, ht, h4⟩ := hend' {z | (c s).1 < z.1}
      ((isOpen_lt continuous_const continuous_fst).mem_nhds h3)
    have h5 : min t s ∈ I := by rcases min_choice t s with h | h <;> rw [h] <;> assumption
    have h6 : (c s).1 < (c (min t s)).1 := h4 _ h5 (min_le_left _ _)
    have h7 := hle _ h5 s hs (min_le_right _ _)
    linarith [norm_nonneg ((c s).2 - (c (min t s)).2)]
  obtain ⟨t₁, ht₁, h1⟩ := hneg
  obtain ⟨t₂, ht₂, h2⟩ := hpos
  have hcf : ContinuousOn f I := (continuous_fst.comp_continuousOn (hc.continuousOn hn)).sub
    ((continuous_nullStepFun.comp continuous_snd).comp_continuousOn (hc.continuousOn hn))
  obtain ⟨t, ht, ht0⟩ := hc.ordConnected.isPreconnected.intermediate_value ht₁ ht₂ hcf ⟨h1, h2⟩
  refine ⟨c t, ⟨mem_image_of_mem c ht, sub_eq_zero.1 ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : f s = 0 := sub_eq_zero.2 hs0
  rcases lt_trichotomy s t with h | h | h
  · have := hf s hs t ht h; linarith
  · rw [h]
  · have := hf t ht s hs h; linarith

/-- **`nullStep` is not a Cauchy surface of ETT**: it is not acausal. So `IsTimelikeCauchyOn` is strictly weaker
than ETT's notion, on the Minkowski plane. -/
theorem nullStep_not_isCauchySurface : ¬ (minkowskiTime ℝ).causality.IsCauchySurface nullStep := by
  intro h
  have h1 := TimeOrientation.isAcausal_of_isCauchySurface h (0, 0) (by simp [nullStep, nullStepFun])
    (1, 1) (by simp [nullStep, nullStepFun]) (minkowskiTime_le_iff.2 (by simp))
  simpa using congrArg Prod.fst h1

/-- Its slabs are compact, by `IsTimelikeCauchyOn.compactSlabs`, in the plane and in `t < a`. -/
theorem nullStep_compactSlabs {a : ℝ} (ha : 1 < a) :
    (minkowskiTime ℝ).causality.CompactSlabs ⊤ nullStep ∧
      (minkowskiTime ℝ).causality.CompactSlabs (halfSpace ℝ a) nullStep := by
  have hm : ((⊤ : ℕ∞) : ℕ∞ω) ≠ 0 := by simp
  have h1 := nullStep_isTimelikeCauchyOn (W := ⊤) hm (fun _ _ ↦ trivial) fun _ _ _ _ ↦ trivial
  have h2 := nullStep_isTimelikeCauchyOn (W := halfSpace ℝ a) hm (fun z hz ↦ lt_of_le_of_lt hz ha)
    fun z hz y hy ↦ lt_of_le_of_lt hy hz
  have hG := minkowskiTime_globallyHyperbolic (F := ℝ)
  refine ⟨h1.compactSlabs (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp)
    (minkowski_isCkMetric ℝ ∞) hG, h2.compactSlabs_opens (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp)
    (by simp) (minkowski_isCkMetric ℝ ∞) ?_⟩
  exact Causal.Causality.GloballyHyperbolicOn.of_causallyConvexIn
    (minkowskiTime ℝ).causality_causallyArcConnected hG (h1.causallyConvexIn (m := ⊤) (by simp) (n := ∞)
      (k := ∞) (by simp) (by simp) (minkowski_isCkMetric ℝ ∞) h2 hG.1)

/-! ## 2. The four statements of Sbierski on this surface -/

section Boost

variable {b s : ℝ} (h : b ^ 2 - s ^ 2 = 1) (hb : 0 < b) {a : ℝ} (ha : 1 < a)
include h hb ha

/-- **The half-plane `t < a` with a boost and the surface `nullStep`** satisfies every hypothesis of
`IsCommonDevelopment`: the Cauchy surface has a null piece. -/
theorem nullStep_isCommonDevelopment :
    (minkowskiTime ℝ).IsCommonDevelopment (minkowskiTime ℝ) ∞ ∞ (halfSpace ℝ a) (boost b s) nullStep := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hS := nullStep_isTimelikeCauchyOn (W := ⊤) hn (fun _ _ ↦ trivial) fun _ _ _ _ ↦ trivial
  exact
    { isMorOn := boost_isMorOn h hb _ _
      injOn := (boost_injective h).injOn
      globallyHyperbolic := minkowskiTime_globallyHyperbolic
      globallyHyperbolic' := minkowskiTime_globallyHyperbolic
      subset := fun z hz ↦ by
        change z.1 < a
        rw [show z.1 = nullStepFun z.2 from hz]
        exact (nullStepFun_mem z.2).2.trans_lt ha
      cauchy := hS
      cauchyOn := nullStep_isTimelikeCauchyOn hn (fun z hz ↦ lt_of_le_of_lt hz ha)
        fun z hz y hy ↦ lt_of_le_of_lt hy hz
      cauchy' := hS.image rfl hn (boost_isMorOn h hb _ ⊤) (boost_injective h).injOn
        (by simp [(boost_surjective h).range_eq]) fun _ _ ↦ trivial }

/-- **Lemma 3.9 and Lemma 3.11 on this instance**, their hypothesis `C ∩ J⁺(S) ≠ ∅` being checked: some `p` with
`t = a` has (3.10), and every neighbourhood of it contains the part outside `t < a` of a slab. -/
theorem nullStep_lemma_3_9_and_3_11 : ∃ p : ℝ × ℝ, p.1 = a ∧
    (minkowskiTime ℝ).causality.Jminus ⊤ {p} ∩ frontier (halfSpace ℝ a : Set (ℝ × ℝ)) ∩
      (minkowskiTime ℝ).causality.Jplus ⊤ nullStep = {p} ∧
    ∀ W ∈ 𝓝 p, ∃ q ∈ (minkowskiTime ℝ).causality.Iplus ⊤ {p},
      (minkowskiTime ℝ).causality.Jminus ⊤ {q} ∩ (halfSpace ℝ a : Set (ℝ × ℝ))ᶜ ∩
        (minkowskiTime ℝ).causality.Jplus ⊤ nullStep ⊆ W := by
  have hD := nullStep_isCommonDevelopment h hb ha
  have hC := hD.correspondingSet_eq rfl (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)
  rw [boost_halfSpace_correspondingSet] at hC
  obtain ⟨p, hp, h1⟩ := hD.sbierski_lemma_3_9 rfl (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)
    ⟨(a, 0), by rw [← hC]; rfl, (0, 0), by simp [nullStep, nullStepFun],
      minkowskiTime_le_iff.2 (by simpa using (zero_lt_one.trans ha).le)⟩
  refine ⟨p, by rw [← hC] at hp; exact hp, h1, fun W hW ↦ ?_⟩
  exact TimeOrientation.sbierski_lemma_3_11 (m := ⊤) (by simp) (n := ∞) (k := ∞) (by simp) (by simp)
    (minkowski_isCkMetric ℝ ∞) minkowskiTime_globallyHyperbolic hD.subset hD.cauchy hD.cauchyOn hp.1 h1 hW

/-- **Prop 3.7 on this instance**: the points corresponding to a `p` with `t = a` are `ψ p` only, and (ii) holds for
it. -/
theorem nullStep_prop_3_7 {p : ℝ × ℝ} (hp : p.1 = a) :
    (∀ p', Causal.CBG.Corresponds (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) p p' ↔ p' = boost b s p) ∧
      ∀ ε > (0 : ℝ), ∀ γ : ℝ → ℝ × ℝ, (minkowski ℝ).IsTimelikeCurve ∞ (Ioo (-ε) 0) γ →
        MapsTo γ (Ioo (-ε) 0) (halfSpace ℝ a) → Tendsto γ (𝓝[<] 0) (𝓝 p) →
          Tendsto (boost b s ∘ γ) (𝓝[<] 0) (𝓝 (boost b s p)) := by
  have hD := nullStep_isCommonDevelopment h hb ha
  have hpC : p ∈ Causal.CBG.correspondingSet (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) := by
    rw [boost_halfSpace_correspondingSet]; exact hp
  haveI := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hpC.1)
  have h1 : Causal.CBG.Corresponds (halfSpace ℝ a : Set (ℝ × ℝ)) (boost b s) p (boost b s p) :=
    Causal.CBG.corresponds_iff_mapClusterPt.2
      (((boost b s).continuous.tendsto p).mono_left nhdsWithin_le_nhds).mapClusterPt
  have h2 := (hD.sbierski_prop_3_7 rfl (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞)).2 p hpC.1
  have h3 := hD.prop_3_7_tfae (m := ⊤) rfl (by simp) (n := ∞) (k := ∞) (by simp) (by simp)
    (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞) le_rfl hpC.1 (boost b s p)
  exact ⟨fun p' ↦ ⟨fun h4 ↦ h2 _ _ h4 h1, fun h4 ↦ h4 ▸ h1⟩, (h3.out 0 1).1 h1⟩

omit ha in
/-- **Lemma 3.3 on this instance**: a boost of the plane, injective on `nullStep`, is an embedding with a smooth
inverse. -/
theorem nullStep_lemma_3_3 : IsOpenEmbedding (boost b s) ∧ ∃ φ : ℝ × ℝ → ℝ × ℝ,
    LeftInverse φ (boost b s) ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ (range (boost b s)) := by
  have hD := nullStep_isCommonDevelopment h hb one_lt_two
  have h1 := boost_isMorOn h hb ∞ ⊤
  exact TimeOrientation.sbierski_lemma_3_3 (τ := minkowskiTime ℝ) (τ' := minkowskiTime ℝ) rfl
    (minkowski_isCkMetric ℝ ∞) (minkowski_isCkMetric ℝ ∞) minkowskiTime_globallyHyperbolic hD.cauchy
    hD.cauchy' ⟨(boost b s).contDiff.contMDiff, fun x ↦ h1.val_mfderiv x trivial⟩
    (boost b s).contDiff.contMDiff (mapsTo_image _ _) (boost_injective h).injOn

end Boost

/-- The boost with `b = 5/4`, `s = 3/4` is one of these, and not the identity. -/
theorem boost_five_four : (5 / 4 : ℝ) ^ 2 - (3 / 4) ^ 2 = 1 ∧ (0 : ℝ) < 5 / 4 ∧
    boost (5 / 4) (3 / 4) ≠ ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
  refine ⟨by norm_num, by norm_num, fun h ↦ ?_⟩
  have := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ ↦ (L (1, 0)).1) h
  norm_num [boost_apply] at this

end Lorentz
