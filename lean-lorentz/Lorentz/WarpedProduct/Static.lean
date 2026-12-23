import Lorentz.WarpedProduct.Product

/-!
# `-dt² + a(t)² h`, and the static case `-dt² + h`

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

* `lineMetric`, `lineTime`: the line with `-dt²`; its `≤` and `≪` increase the time, and `lineTime_lt`: `s ≪_U t` when `s < t` and `[s, t] ⊆ U`.
* `flrwMetric J h ha ha0`, `flrwTime`: `-dt² + a(t)² h` on `J × F`, `J ⊆ ℝ` open; C^m, locally Lipschitz when `a` and `h` are; the future causal vectors `(s, b)` are `0 < s`, `a² h(b, b) ≤ s²`;
  the time increases along `≤`; causal; the observers at rest.
* `staticMetric h`, `staticTime`: `-dt² + h` on `ℝ × F`. The future timelike vectors are `0 < s`, `h(b, b) < s²`. **`staticTime_isArc_timelike`**: a C¹ curve `σ` of `F` with
  `h(σ′, σ′) < (t - s)²` over `[0, 1]`, speed `< 1` in the time, gives a future timelike arc from `(s, σ 0)` to `(t, σ 1)`; `staticTime_isArc_causal`, `≤`.

## SCOPE (disclosed)

* No statement on homotopies of timelike curves (Sbierski 1507.00601, Prop. 4.12, Step 1), nor on conformal time.
* The converse of `staticTime_isArc_timelike`, a timelike arc parametrised by its time, is not here; the vectors are characterised by an equivalence.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u' v'

namespace WarpedProduct

/-! ### The line with `-dt²` -/

/-- The form `-dt²` on `ℝ`. -/
def lineForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -ContinuousLinearMap.mul ℝ ℝ

@[simp] theorem lineForm_apply (a b : ℝ) : lineForm a b = -(a * b) := rfl

theorem isLorentzForm_lineForm : IsLorentzForm lineForm := by
  refine ⟨fun v w ↦ by simp [mul_comm], 1, by simp, fun v hv hv0 ↦ absurd ?_ hv0⟩
  simpa using hv

/-- **The line `ℝ` with the metric `-dt²`.** -/
def lineMetric : Metric ℝ ℝ := Metric.ofFormSpace (fun _ ↦ lineForm) (fun _ ↦ isLorentzForm_lineForm) continuous_const

theorem lineMetric_isCkMetric (n : ℕ∞ω) : lineMetric.IsCkMetric n := (Metric.ofFormSpace_isCkMetric_iff _ _ _ n).2 contDiff_const

/-- Its time orientation by `∂_t`. -/
def lineTime : TimeOrientation lineMetric := TimeOrientation.ofFieldSpace (fun _ ↦ 1) continuous_const fun _ ↦ by simp [lineMetric]

theorem lineTime_isFutureTimelike_iff {t : ℝ} {a : ℝ} : lineTime.IsFutureTimelike (x := t) a ↔ 0 < a := by
  change -(a * a) < 0 ∧ -(1 * a) < 0 ↔ 0 < a
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨by nlinarith, by linarith⟩

theorem lineTime_isFutureCausal_iff {t : ℝ} {a : ℝ} : lineTime.IsFutureCausal (x := t) a ↔ 0 < a := by
  constructor
  · rintro ⟨-, h⟩
    change -(1 * a) < 0 at h
    linarith
  · exact fun h ↦ (lineTime_isFutureTimelike_iff.2 h).isFutureCausal

/-- Along a causal arc the time increases. -/
theorem lineTime_lt_of_causalStep {U : Opens ℝ} {s t : ℝ} (hst : lineTime.CausalStep U s t) : s < t := by
  obtain ⟨γ, hγ⟩ := hst
  have hc : ContDiffOn ℝ 1 γ (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 hγ.contMDiffOn
  have hm : StrictMonoOn γ (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun u hu ↦ ?_
    have hu' := interior_subset hu
    have h1 := (hc.differentiableOn one_ne_zero u hu').hasDerivWithinAt
    have h2 := lineTime_isFutureCausal_iff.1 (hγ.velocity u hu')
    rw [velocity_eq_of_hasDerivWithinAt hu' h1] at h2
    rwa [(h1.hasDerivAt (mem_interior_iff_mem_nhds.1 hu)).deriv]
  simpa only [hγ.source, hγ.target] using hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

theorem lineTime_eq_or_lt_of_le {U : Opens ℝ} {s t : ℝ} (hst : lineTime.causality.le U s t) : s = t ∨ s < t := by
  rcases hst with ⟨h, -⟩ | h
  · exact .inl h
  · right
    induction h with
    | single h => exact lineTime_lt_of_causalStep h
    | tail _ h ih => exact ih.trans (lineTime_lt_of_causalStep h)

theorem lineTime_lt_of_lt {U : Opens ℝ} {s t : ℝ} (hst : lineTime.causality.lt U s t) : s < t := by
  change TransGen (lineTime.TimelikeStep U) s t at hst
  induction hst with
  | single h => exact lineTime_lt_of_causalStep h.causalStep
  | tail _ h ih => exact ih.trans (lineTime_lt_of_causalStep h.causalStep)

/-- The affine parametrisation of the segment from `s` to `t` is C¹. -/
theorem contMDiffOn_segment (s t : ℝ) : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun u : ℝ ↦ s + u * (t - s)) (Icc 0 1) :=
  contMDiffOn_iff_contDiffOn.2 (by fun_prop)

theorem velocity_segment (s t : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : (velocity (E := ℝ) (fun u : ℝ ↦ s + u * (t - s)) u : ℝ) = t - s :=
  velocity_eq_of_hasDerivWithinAt hu (by simpa using (((hasDerivAt_id u).mul_const (t - s)).const_add s).hasDerivWithinAt)

/-- **`s ≪_U t` on the line when `s < t` and `[s, t] ⊆ U`.** -/
theorem lineTime_lt {U : Opens ℝ} {s t : ℝ} (hst : s < t) (hU : Icc s t ⊆ U) : lineTime.causality.lt U s t := by
  refine TransGen.single ⟨fun u ↦ s + u * (t - s), contMDiffOn_segment s t, fun u hu ↦ hU ⟨?_, ?_⟩, fun u hu ↦ ?_, by simp, by simp⟩
  · nlinarith [hu.1]
  · nlinarith [hu.2]
  · exact lineTime_isFutureTimelike_iff.2 ((velocity_segment s t hu).symm ▸ sub_pos.2 hst)

/-- `(ℝ, -dt²)` is causal. -/
theorem lineTime_isCausal : lineTime.causality.IsCausal := fun s t h1 h2 ↦ by
  rcases lineTime_eq_or_lt_of_le h1 with h | h
  · exact h
  · rcases lineTime_eq_or_lt_of_le h2 with h' | h'
    · exact h'.symm
    · exact absurd h (lt_asymm h')

/-! ### `-dt² + a(t)² h` over an open set `J` of times -/

section Interval

variable (J : Opens ℝ) {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} (h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)) {a : ℝ → ℝ} (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t)

/-- **The metric `-dt² + a(t)² h`** on `J × F`, `J ⊆ ℝ` open, `a > 0` continuous on `J`. -/
def flrwMetric : Metric (ℝ × E') (J × F) :=
  warpedMetric (lineMetric.restrict J) h (fun t : J ↦ a t) (continuousOn_iff_continuous_restrict.1 ha) fun t ↦ ha0 t t.2

/-- Its time orientation by `∂_t`. -/
def flrwTime : TimeOrientation (flrwMetric J h ha ha0) := warpedTime h _ _ (lineTime.restrict J)

variable {J h}

theorem flrwMetric_isCkMetric {m : ℕ∞ω} (hh : IsCkForm h.inner m) (ham : ContDiffOn ℝ m a J) : (flrwMetric J h ha ha0).IsCkMetric m :=
  warpedMetric_isCkMetric _ _ ((lineMetric_isCkMetric m).restrict J) hh fun t ↦
    contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 (ham.contDiffAt (J.isOpen.mem_nhds t.2)))

theorem flrwMetric_isLocallyLipschitz [IsManifold 𝓘(ℝ, E') 2 F] (hh : IsLocallyLipschitzForm h.inner) (haL : LocallyLipschitzOn (J : Set ℝ) a) :
    (flrwMetric J h ha ha0).IsLocallyLipschitz :=
  warpedMetric_isLocallyLipschitz _ _ ((lineMetric_isCkMetric 1).isLocallyLipschitz.restrict J) hh (isLocallyLipschitzInCharts_opens haL)

variable {ha ha0}

/-- **The future causal vectors `(s, b)`**: `0 < s` and `a² h(b, b) ≤ s²`. -/
theorem flrwTime_isFutureCausal_iff {x : J × F} {v : ℝ × E'} :
    (flrwTime J h ha ha0).IsFutureCausal (x := x) v ↔ 0 < v.1 ∧ a x.1 ^ 2 * formAt h.inner x.2 v.2 v.2 ≤ v.1 ^ 2 := by
  refine isFutureCausal_iff.trans (and_congr (lineTime_isFutureCausal_iff (t := x.1)) ?_)
  change _ ≤ -(-(v.1 * v.1)) ↔ _
  rw [neg_neg, ← sq]

/-- **The future timelike vectors `(s, b)`**: `0 < s` and `a² h(b, b) < s²`. -/
theorem flrwTime_isFutureTimelike_iff {x : J × F} {v : ℝ × E'} :
    (flrwTime J h ha ha0).IsFutureTimelike (x := x) v ↔ 0 < v.1 ∧ a x.1 ^ 2 * formAt h.inner x.2 v.2 v.2 < v.1 ^ 2 := by
  refine isFutureTimelike_iff.trans (and_congr (lineTime_isFutureTimelike_iff (t := x.1)) ?_)
  change _ < -(-(v.1 * v.1)) ↔ _
  rw [neg_neg, ← sq]

/-- **The time increases along `≤`** in `(J × F, -dt² + a² h)`. -/
theorem flrwTime_eq_or_lt_of_le {U : Opens (J × F)} {x y : J × F} (hxy : (flrwTime J h ha ha0).causality.le U x y) : x.1 = y.1 ∨ x.1.1 < y.1.1 := by
  have h1 := (lineTime.restrict_precausality_le_iff _ _ _).1 (le_fst hxy)
  exact (lineTime_eq_or_lt_of_le h1).imp Subtype.ext id

theorem flrwTime_lt_of_lt {U : Opens (J × F)} {x y : J × F} (hxy : (flrwTime J h ha ha0).causality.lt U x y) : x.1.1 < y.1.1 :=
  lineTime_lt_of_lt ((lineTime.restrict_precausality_lt_iff _ _ _).1 (lt_fst hxy))

/-- **The observer at rest at `q`**: `(s, q) ≪ (t, q)` for `s < t` and `[s, t] ⊆ J`. -/
theorem flrwTime_lt_slice (q : F) {s t : J} (hst : s.1 < t.1) (hJ : Icc s.1 t.1 ⊆ J) : (flrwTime J h ha ha0).causality.lt ⊤ (s, q) (t, q) := by
  refine lt_slice (V := ⊤) (U := ⊤) q (fun _ _ ↦ trivial) ((lineTime.restrict_precausality_lt_iff _ _ _).2 (lineTime_lt hst fun u hu ↦ ?_))
  exact Causal.val_mem_imageOpens (x := (⟨u, hJ hu⟩ : J)).2 trivial

variable (J) in
/-- `(J, -dt²)` is causal. -/
theorem lineTime_restrict_isCausal : (lineTime.restrict J).causality.IsCausal := fun _ _ h1 h2 ↦
  Subtype.ext (lineTime_isCausal (lineTime.causality.le_mono le_top ((lineTime.restrict_precausality_le_iff _ _ _).1 h1))
    (lineTime.causality.le_mono le_top ((lineTime.restrict_precausality_le_iff _ _ _).1 h2)))

/-- `(J × F, -dt² + a² h)` is causal. -/
theorem flrwTime_isCausal : (flrwTime J h ha ha0).causality.IsCausal := isCausal (lineTime_restrict_isCausal J)

/-- Two distinct points of one time are not related. -/
theorem flrwTime_eq_of_le {U : Opens (J × F)} {t : J} {q q' : F} (hq : (flrwTime J h ha ha0).causality.le U (t, q) (t, q')) : q = q' :=
  congrArg Prod.snd (eq_of_le_of_fst_eq (lineTime_restrict_isCausal J) hq rfl)

end Interval

/-! ### The static case `(ℝ × F, -dt² + h)` -/

section Static

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} (h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x))

/-- **The static metric `-dt² + h`** on `ℝ × F`. -/
def staticMetric : Metric (ℝ × E') (ℝ × F) := warpedMetric lineMetric h (fun _ ↦ 1) continuous_const fun _ ↦ one_pos

/-- Its time orientation by `∂_t`. -/
def staticTime : TimeOrientation (staticMetric h) := warpedTime h _ _ lineTime

variable {h}

theorem staticMetric_isCkMetric {m : ℕ∞ω} (hh : IsCkForm h.inner m) : (staticMetric h).IsCkMetric m :=
  warpedMetric_isCkMetric _ _ (lineMetric_isCkMetric m) hh contMDiff_const

theorem staticMetric_isLocallyLipschitz [IsManifold 𝓘(ℝ, E') 2 F] (hh : IsLocallyLipschitzForm h.inner) : (staticMetric h).IsLocallyLipschitz :=
  warpedMetric_isLocallyLipschitz _ _ (lineMetric_isCkMetric 1).isLocallyLipschitz hh (isLocallyLipschitzInCharts_of_contMDiff contMDiff_const)

/-- **The future causal vectors `(s, b)`** of `-dt² + h`: `0 < s` and `h(b, b) ≤ s²`. -/
theorem staticTime_isFutureCausal_iff {x : ℝ × F} {v : ℝ × E'} :
    (staticTime h).IsFutureCausal (x := x) v ↔ 0 < v.1 ∧ formAt h.inner x.2 v.2 v.2 ≤ v.1 ^ 2 := by
  refine isFutureCausal_iff.trans (and_congr (lineTime_isFutureCausal_iff (t := x.1)) ?_)
  change 1 ^ 2 * _ ≤ -(-(v.1 * v.1)) ↔ _
  rw [neg_neg, ← sq, one_pow, one_mul]

/-- **The future timelike vectors `(s, b)`** of `-dt² + h`: `0 < s` and `h(b, b) < s²`. -/
theorem staticTime_isFutureTimelike_iff {x : ℝ × F} {v : ℝ × E'} :
    (staticTime h).IsFutureTimelike (x := x) v ↔ 0 < v.1 ∧ formAt h.inner x.2 v.2 v.2 < v.1 ^ 2 := by
  refine isFutureTimelike_iff.trans (and_congr (lineTime_isFutureTimelike_iff (t := x.1)) ?_)
  change 1 ^ 2 * _ < -(-(v.1 * v.1)) ↔ _
  rw [neg_neg, ← sq, one_pow, one_mul]

/-- The curve `u ↦ (s + u (t - s), σ(u))`: the projection `σ` to `F`, parametrised by the time up to an affine change. -/
def graphCurve (s t : ℝ) (σ : ℝ → F) (u : ℝ) : ℝ × F := (s + u * (t - s), σ u)

/-- **A curve of `F` of speed `< 1` in the time gives a future timelike arc of `-dt² + h`**: `h(σ′, σ′) < (t - s)²`. -/
theorem staticTime_isArc_timelike {s t : ℝ} (hst : s < t) {σ : ℝ → F} (hσ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 σ (Icc 0 1)) {U : Opens (ℝ × F)}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, graphCurve s t σ u ∈ U)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, h.inner (σ u) (velocity (E := E') σ u) (velocity (E := E') σ u) < (t - s) ^ 2) :
    TimeOrientation.IsArc (fun v ↦ (staticTime h).IsFutureTimelike v) U (graphCurve s t σ) (s, σ 0) (t, σ 1) := by
  refine ⟨contMDiffOn_prodMk (contMDiffOn_segment s t) hσ, hU, fun u hu ↦ ?_, by simp [graphCurve], by simp [graphCurve]⟩
  have h1 := velocity_prodMk (contMDiffOn_segment s t) hσ hu
  rw [velocity_segment s t hu] at h1
  refine (iff_of_eq (congrArg (fun v : ℝ × E' ↦ (staticTime h).IsFutureTimelike (x := graphCurve s t σ u) v) h1)).2 ?_
  exact staticTime_isFutureTimelike_iff.2 ⟨sub_pos.2 hst, hh u hu⟩

/-- The same for causal arcs, speed `≤ 1`. -/
theorem staticTime_isArc_causal {s t : ℝ} (hst : s < t) {σ : ℝ → F} (hσ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 σ (Icc 0 1)) {U : Opens (ℝ × F)}
    (hU : ∀ u ∈ Icc (0 : ℝ) 1, graphCurve s t σ u ∈ U)
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, h.inner (σ u) (velocity (E := E') σ u) (velocity (E := E') σ u) ≤ (t - s) ^ 2) :
    TimeOrientation.IsArc (fun v ↦ (staticTime h).IsFutureCausal v) U (graphCurve s t σ) (s, σ 0) (t, σ 1) := by
  refine ⟨contMDiffOn_prodMk (contMDiffOn_segment s t) hσ, hU, fun u hu ↦ ?_, by simp [graphCurve], by simp [graphCurve]⟩
  have h1 := velocity_prodMk (contMDiffOn_segment s t) hσ hu
  rw [velocity_segment s t hu] at h1
  refine (iff_of_eq (congrArg (fun v : ℝ × E' ↦ (staticTime h).IsFutureCausal (x := graphCurve s t σ u) v) h1)).2 ?_
  exact staticTime_isFutureCausal_iff.2 ⟨sub_pos.2 hst, hh u hu⟩

/-- The time increases along `≤`. -/
theorem staticTime_eq_or_lt_of_le {U : Opens (ℝ × F)} {x y : ℝ × F} (hxy : (staticTime h).causality.le U x y) : x.1 = y.1 ∨ x.1 < y.1 :=
  lineTime_eq_or_lt_of_le (le_fst hxy)

/-- The observer at rest at `q`: `(s, q) ≪ (t, q)` if and only if `s < t`. -/
theorem staticTime_lt_slice_iff (q : F) {s t : ℝ} : (staticTime h).causality.lt ⊤ (s, q) (t, q) ↔ s < t :=
  ⟨fun h1 ↦ lineTime_lt_of_lt (lt_fst h1), fun h1 ↦ lt_slice (V := ⊤) (U := ⊤) q (fun _ _ ↦ trivial) (lineTime_lt h1 fun _ _ ↦ trivial)⟩

theorem staticTime_isCausal : (staticTime h).causality.IsCausal := isCausal lineTime_isCausal

end Static

end WarpedProduct
end Lorentz
