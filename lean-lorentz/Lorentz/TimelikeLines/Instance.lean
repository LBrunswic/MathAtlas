import Lorentz.TimelikeLines.Lemma470
import Lorentz.TimelikeLines.EndPoints

/-!
# ERS Lemma 4.70: an instance with a metric depending on `u` and `du`

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3). No label.

`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²` on `ℝ × F` (`Quasilinear.exG`), `u = t`, a solution of
`g^{μν}(u, du) ∂_μ ∂_ν u = 0`, on the bands `{a < t < b}`; `T = (1 + t²) ∂₀`, `S = {t = 0}`.

* `exG_isTimelikeField`: (4.62). `instance_inextensibleNestedOn`: the nesting on a band.
* `bandTime_isTimelikeCauchyOn`, `bandTime_isCauchySurfaceOn`: `S` is a Cauchy surface of the band, for the timelike
  curves and in ETT's sense, for all causal curves.
* `instance_ers_lemma_4_70_printed`, `instance_ers_lemma_4_70`: the two forms of the lemma apply to
  `U₁ = {-1 < t < 1}`, `U₂ = {-2 < t < 1/2}`. Their conclusion is of course evident here.

## Hypothesis checklist

| hypothesis of the lemma | here |
|---|---|
| all those of `ers_lemma_4_70_printed` (`n = ∞`) and of `ers_lemma_4_70` | ✓ proved |
| `F` | a real inner product space of finite dimension, not zero in `instance_ers_lemma_4_70_printed` only, where the metric is shown not to be constant |

## SCOPE (disclosed)

* The two solutions are the same function `t`, so the instance tests the hypotheses, not the conclusion.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

namespace Quasilinear

/-! ## 4. An instance -/

section Instance

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The band `{a < t < b}`. -/
def band (a b : ℝ) : Opens (ℝ × F) :=
  ⟨{x | a < x.1 ∧ x.1 < b}, (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)⟩

/-- `(1 + t²) ∂₀`: not constant, not complete. -/
def exT (x : ℝ × F) : ℝ × F := (1 + x.1 ^ 2, 0)

theorem contDiff_exT {n : ℕ∞ω} : ContDiff ℝ n (exT F) := by unfold exT; fun_prop

/-- `(1 + t²) ∂₀` satisfies (4.62) for `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`. -/
theorem exG_isTimelikeField : IsTimelikeField (exG F) (exT F) := fun a p _ x ↦ by
  have : 0 < 1 + x.1 ^ 2 := by positivity
  simp only [exG, exT, stretchForm_apply, inner_zero_left, mul_zero, add_zero]
  nlinarith

/-- The time orientation of the band by `∂₀`. -/
def bandTime (a b : ℝ) : TimeOrientation (metric (exU_isHyperbolicOn F (band F a b))) :=
  TimeOrientation.ofFieldOn (fun _ ↦ ((1, 0) : ℝ × F)) continuousOn_const fun x ↦ by
    change field (exG F) (exU F) x _ _ < 0
    rw [field_exU, stretchForm_apply]; simp

/-- **A curve of the band inside the light cones of Minkowski, without end point in the band, meets `{t = 0}`
in exactly one point.** -/
theorem existsUnique_mem_of_no_end [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) {I : Set ℝ}
    {c : ℝ → ℝ × F} (hne : I.Nonempty) (hord : I.OrdConnected) (hcont : ContinuousOn c I)
    (hmem : ∀ t ∈ I, c t ∈ band F a b)
    (hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1)
    (hf : ∀ y ∈ band F a b, ¬ IsFutureEnd I c y) (hp : ∀ y ∈ band F a b, ¬ IsPastEnd I c y) :
    ∃! x, x ∈ c '' I ∩ {z : ℝ × F | z.1 = 0} := by
  have hsl : ∀ t ∈ I, a < (c t).1 ∧ (c t).1 < b := hmem
  have hpos : ∃ t ∈ I, 0 ≤ (c t).1 := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, hend⟩ := exists_isFutureEnd_of_bddAbove hne hle fun t ht ↦ (hn t ht).le
    obtain ⟨s, hs⟩ := hne
    have h2 : (c s).1 ≤ y.1 := by
      by_contra h3
      push Not at h3
      obtain ⟨t, ht, h4⟩ := hend {z | z.1 < (c s).1}
        ((isOpen_lt continuous_fst continuous_const).mem_nhds h3)
      have h5 : max t s ∈ I := by rcases max_choice t s with h | h <;> rw [h] <;> assumption
      have h6 : (c (max t s)).1 < (c s).1 := h4 _ h5 (le_max_left _ _)
      linarith [(norm_nonneg _).trans (hle s hs _ h5 (le_max_right _ _))]
    exact hf y ⟨(hsl s hs).1.trans_le h2, hy.trans_lt hb⟩ hend
  have hneg : ∃ t ∈ I, (c t).1 ≤ 0 := by
    by_contra hn
    push Not at hn
    obtain ⟨y, hy, hend⟩ := exists_isPastEnd_of_bddBelow F hne hle fun t ht ↦ (hn t ht).le
    obtain ⟨s, hs⟩ := hne
    have h2 : y.1 ≤ (c s).1 := by
      by_contra h3
      push Not at h3
      obtain ⟨t, ht, h4⟩ := hend {z | (c s).1 < z.1}
        ((isOpen_lt continuous_const continuous_fst).mem_nhds h3)
      have h5 : min t s ∈ I := by rcases min_choice t s with h | h <;> rw [h] <;> assumption
      have h6 : (c s).1 < (c (min t s)).1 := h4 _ h5 (min_le_left _ _)
      linarith [(norm_nonneg _).trans (hle _ h5 s hs (min_le_right _ _))]
    exact hp y ⟨ha.trans_le hy, h2.trans_lt (hsl s hs).2⟩ hend
  obtain ⟨t₁, ht₁, h1⟩ := hneg
  obtain ⟨t₂, ht₂, h2⟩ := hpos
  obtain ⟨t, ht, ht0⟩ : ∃ t ∈ I, (c t).1 = 0 := by
    rcases le_total t₁ t₂ with h | h
    · obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h (continuous_fst.comp_continuousOn
        (hcont.mono (hord.out ht₁ ht₂))) (show (0 : ℝ) ∈ _ from ⟨h1, h2⟩)
      exact ⟨t, hord.out ht₁ ht₂ ht, ht0⟩
    · have := (norm_nonneg _).trans (hle t₂ ht₂ t₁ ht₁ h)
      exact ⟨t₁, ht₁, by linarith⟩
  have key : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (c s).1 = 0 → (c t).1 = 0 → c s = c t := fun s hs t ht h h1 h2 ↦ by
    have h3 := hle s hs t ht h
    rw [h1, h2, sub_zero, norm_le_zero_iff, sub_eq_zero] at h3
    exact Prod.ext (h1.trans h2.symm) h3.symm
  refine ⟨c t, ⟨mem_image_of_mem c ht, ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  rcases le_total s t with h | h
  · exact key s hs t ht h hs0 ht0
  · exact (key t ht s hs h ht0 hs0).symm

/-- The causal relation of `g(u, du)`, `u = t`, on the band is inside that of Minkowski. -/
theorem norm_le_of_bandTime_le {a b : ℝ} {N : Opens (ℝ × F)} {x y : ℝ × F}
    (h : (bandTime F a b).ambientCausality.le N x y) : ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F a b))
  exact minkowskiTime_norm_le_of_le ((nested_minkowski hs (σ := bandTime F a b) fun _ ↦ one_pos).1 h)

/-- **`{t = 0}` is a Cauchy surface of the band for `g(u, du)`, `u = t`**, for the timelike curves. -/
theorem bandTime_isTimelikeCauchyOn [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) {n : ℕ∞ω}
    (hn : n ≠ 0) : (bandTime F a b).IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' {z : ℝ × F | z.1 = 0}) := by
  intro I c hc
  obtain ⟨x, ⟨⟨t, ht, rfl⟩, hx⟩, hu⟩ := existsUnique_mem_of_no_end F ha hb (c := fun t ↦ (c t).1) hc.nonempty
    hc.ordConnected (continuous_subtype_val.comp_continuousOn (hc.continuousOn hn)) (fun t _ ↦ (c t).2)
    (fun s hs t ht hst ↦ by
      refine norm_le_of_bandTime_le F (a := a) (b := b) (N := band F a b)
        (((bandTime F a b).ambientCausality_le_iff le_rfl _ _).2 ?_)
      refine (bandTime F a b).causality.le_mono ?_ ((hc.causalCurveIn hn hc.mapsTo hc.nonempty).le_of_le hs ht hst)
      exact fun x _ ↦ x.2)
    (fun y hy h ↦ hc.not_isFutureEnd ⟨y, hy⟩ trivial fun O hO ↦ by
      obtain ⟨O', hO', h1⟩ := mem_nhds_subtype _ _ _ |>.1 hO
      obtain ⟨t, ht, h2⟩ := h O' hO'
      exact ⟨t, ht, fun r hr hrt ↦ h1 (h2 r hr hrt)⟩)
    (fun y hy h ↦ hc.not_isPastEnd ⟨y, hy⟩ trivial fun O hO ↦ by
      obtain ⟨O', hO', h1⟩ := mem_nhds_subtype _ _ _ |>.1 hO
      obtain ⟨t, ht, h2⟩ := h O' hO'
      exact ⟨t, ht, fun r hr hrt ↦ h1 (h2 r hr hrt)⟩)
  refine ⟨c t, ⟨mem_image_of_mem c ht, hx⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  exact Subtype.ext (hu _ ⟨⟨s, hs, rfl⟩, hs0⟩)

/-- Every maximal integral curve of `(1 + t²) ∂₀` meets `{t = 0}` at most once. -/
theorem exT_subsingleton {I : Set ℝ} {γ : ℝ → ℝ × F} (hγ : IsMaximalIntegralCurve (exT F) I γ) :
    (γ '' I ∩ {z : ℝ × F | z.1 = 0}).Subsingleton := by
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩ _ ⟨⟨t, ht, rfl⟩, ht0⟩
  have h := strictMonoOn_of_isIntegralCurveOn (L := ContinuousLinearMap.fst ℝ ℝ F) hγ.ordConnected
    hγ.isIntegralCurveOn fun t _ ↦ by change 0 < 1 + (γ t).1 ^ 2; positivity
  rw [h.injOn hs ht (show (γ s).1 = (γ t).1 from hs0.trans ht0.symm)]

theorem isConnected_zero : IsConnected {z : ℝ × F | z.1 = 0} := by
  have : {z : ℝ × F | z.1 = 0} = range fun x : F ↦ ((0 : ℝ), x) := by
    ext ⟨t, x⟩; simp [eq_comm]
  rw [this]; exact isConnected_range (by fun_prop)

omit [InnerProductSpace ℝ F] in
theorem zero_subset_band {a b : ℝ} (ha : a < 0) (hb : 0 < b) : {z : ℝ × F | z.1 = 0} ⊆ band F a b :=
  fun z hz ↦ by
    have hz : z.1 = 0 := hz
    exact ⟨hz ▸ ha, hz ▸ hb⟩

/-- **`ers_lemma_4_70_printed` applied**: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u₁ = u₂ = t`,
`T = (1 + t²) ∂₀`, `S = {t = 0}`, `U₁ = {-1 < t < 1}`, `U₂ = {-2 < t < 1/2}`. The metric is not constant, nor is
`T`, and neither of `U₁`, `U₂` contains the other. -/
theorem instance_ers_lemma_4_70_printed [FiniteDimensional ℝ F] [Nontrivial F] :
    (∃ x y : band F (-1) 1, (metric (exU_isHyperbolicOn F (band F (-1) 1))).form x ≠
      (metric (exU_isHyperbolicOn F (band F (-1) 1))).form y) ∧
    (∃ x y, exT F x ≠ exT F y) ∧ ¬ band F (-1) 1 ≤ band F (-2) (1 / 2) ∧ ¬ band F (-2) (1 / 2) ≤ band F (-1) 1 ∧
    IsConnected ((band F (-1) 1 : Set (ℝ × F)) ∩ band F (-2) (1 / 2)) := by
  refine ⟨?_, ⟨(0, 0), (1, 0), fun h ↦ ?_⟩, fun h ↦ ?_, fun h ↦ ?_,
    ers_lemma_4_70_printed (n := ⊤) (T := exT F) (S := {z : ℝ × F | z.1 = 0}) (bandTime F (-1) 1)
      (bandTime F (-2) (1 / 2)) (by simp) (contDiff_exT F) (exG_isTimelikeField F) (isConnected_zero F)
      (zero_subset_band F (by norm_num) (by norm_num)) (zero_subset_band F (by norm_num) (by norm_num))
      (bandTime_isTimelikeCauchyOn F (by norm_num) (by norm_num) (by simp))
      (bandTime_isTimelikeCauchyOn F (by norm_num) (by norm_num) (by simp)) fun _ _ h ↦ exT_subsingleton F h⟩
  · obtain ⟨w, hw⟩ := exists_ne (0 : F)
    refine ⟨⟨(0, 0), by constructor <;> norm_num⟩, ⟨(1 / 2, 0), by constructor <;> norm_num⟩, fun he ↦ ?_⟩
    change field (exG F) (exU F) (0, 0) = field (exG F) (exU F) (1 / 2, 0) at he
    rw [field_exU, field_exU] at he
    have := congrArg (fun L ↦ L ((0, w) : ℝ × F) (0, w)) he
    simp only [stretchForm_apply, real_inner_self_eq_norm_sq] at this
    nlinarith [pow_pos (norm_pos_iff.2 hw) 2]
  · have := congrArg Prod.fst h
    norm_num [exT] at this
  · have := (h (show ((3 / 4 : ℝ), (0 : F)) ∈ band F (-1) 1 by constructor <;> norm_num)).2
    norm_num at this
  · have := (h (show ((-3 / 2 : ℝ), (0 : F)) ∈ band F (-2) (1 / 2) by constructor <;> norm_num)).1
    norm_num at this

/-- `(1 + t²) ∂₀` is future-directed on the band. -/
theorem exT_isFutureCausal (a b : ℝ) (x : band F a b) :
    (bandTime F a b).IsFutureCausal (x := x) (exT F x : ℝ × F) := by
  refine ⟨Metric.IsTimelike.isCausalVector ((exG_isTimelikeField F).neg_of_mem (exU_isHyperbolicOn F _) x), ?_⟩
  change field (exG F) (exU F) x (1, 0) (exT F x) < 0
  rw [field_exU, stretchForm_apply]
  have : 0 < 1 + x.1.1 ^ 2 := by positivity
  simp only [exT, inner_zero_left, mul_zero, add_zero, one_mul]
  linarith

/-- **The nesting on the band**: an inextensible curve of `(1 + t²) ∂₀` in the band is an inextensible causal
curve of `-dt² + (2 + t²) |dx|²`. -/
theorem instance_inextensibleNestedOn [CompleteSpace F] (a b : ℝ) : Causal.Causality.InextensibleNestedOn
    (fieldLines (exT F)) (bandTime F a b).ambientCausality (band F a b) := by
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F a b))
  exact TimeOrientation.inextensibleNestedOn_fieldLines_of_isCausal (contDiff_exT F).contDiffOn
    (exT_isFutureCausal F a b)
    (TimeOrientation.causality_isCausal_of_ambient (ambientCausality_isCausal hs fun _ ↦ one_pos))

/-- **`{t = 0}` is a Cauchy surface of the band for `g(u, du)`, `u = t`, in ETT's sense**: every inextensible
causal curve, only continuous, meets it once. -/
theorem bandTime_isCauchySurfaceOn [FiniteDimensional ℝ F] {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (bandTime F a b).ambientCausality.IsCauchySurfaceOn (band F a b) {z : ℝ × F | z.1 = 0} := by
  have hs := (exG_isSubluminal F).isSubluminalOn (exU_isHyperbolicOn F (band F a b))
  have hk : (metric (exU_isHyperbolicOn F (band F a b))).IsCkMetric 2 :=
    metric_isCkMetric _ (contDiff_exG F 2) contDiff_fst.contDiffOn
  have hcaus := ambientCausality_isCausal hs (σ := bandTime F a b) fun _ ↦ one_pos
  have hcaus' : ∀ ⦃x y : ℝ × F⦄, (bandTime F a b).ambientCausality.le (band F a b) x y →
      (bandTime F a b).ambientCausality.le (band F a b) y x → x = y := fun x y h h' ↦
    hcaus ((bandTime F a b).ambientCausality.le_mono le_top h)
      ((bandTime F a b).ambientCausality.le_mono le_top h')
  intro I c hc
  exact existsUnique_mem_of_no_end F ha hb hc.1.nonempty hc.1.ordConnected hc.1.continuousOn
    (fun t ht ↦ hc.1.mem ht) (fun s hs t ht h ↦ norm_le_of_bandTime_le F (hc.1.le_of_le hs ht h))
    (fun y hy ↦ TimeOrientation.not_isFutureEnd_of_inextensible hk (contDiff_exT F).contDiffOn
      (exT_isFutureCausal F a b) hcaus' hc hy)
    fun y hy ↦ TimeOrientation.not_isPastEnd_of_inextensible hk (contDiff_exT F).contDiffOn
      (exT_isFutureCausal F a b) hcaus' hc hy

/-- **`ers_lemma_4_70` applied** to the same two developments, `S` a Cauchy surface in ETT's sense. -/
theorem instance_ers_lemma_4_70 [FiniteDimensional ℝ F] :
    IsConnected ((band F (-1) 1 ⊓ band F (-2) (1 / 2) : Opens (ℝ × F)) : Set (ℝ × F)) :=
  ers_lemma_4_70 (T := exT F) (S := {z : ℝ × F | z.1 = 0}) (bandTime F (-1) 1) (bandTime F (-2) (1 / 2))
    (contDiff_exT F) (exG_isTimelikeField F) (isConnected_zero F)
    (zero_subset_band F (by norm_num) (by norm_num)) (zero_subset_band F (by norm_num) (by norm_num))
    (bandTime_isCauchySurfaceOn F (by norm_num) (by norm_num))
    (bandTime_isCauchySurfaceOn F (by norm_num) (by norm_num)) fun _ _ h ↦ exT_subsingleton F h

end Instance

end Quasilinear

end Lorentz
