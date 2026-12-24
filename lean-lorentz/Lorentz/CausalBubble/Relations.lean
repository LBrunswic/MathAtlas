import Lorentz.CausalBubble.Metric
import Lorentz.CausalBubble.Curves
import Causal.CausalIsoInvariance
import Causal.OpenSetDictionary

/-!
# The causality of the metric of Example 1.11

Programme target `T-loc-c0-causal-bubble`. For an exponent `0 < a < 1` and the causality
`(holderTime ha).causality` of the piecewise C¹ causal curves.

* `wave_lt_of_lt`: `p ≪_U q` implies `wave a p < wave a q`, for every open `U` and all `p`, `q`.
* `upper = {u > 0}` is a future set (`mem_upper_of_le`, `le_upper_of_le`), and the metric has push-up on
  it (`pushUpOn_upper`): it is smooth there.
* Curves: `le_climb` (the null curves `u = climb a (x - b)`, C¹ through the axis), `le_axis` (the axis),
  `lt_vertical` (the lines `x = const`).
* `isCausalIso_neg`: `(u, x) ↦ (-u, -x)` is a causal isomorphism onto the time-reversed spacetime.
* `holderTime_isCausal`: the spacetime is causal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.CausalBubble

variable {a : ℝ} {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ}

/-! ### Arcs of the plane -/

/-- A C¹ curve of a normed space has its velocity as derivative. -/
theorem hasDerivWithinAt_of_contMDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F}
    (h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, F) 1 γ (Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt γ (velocity (E := F) γ t : F) (Icc 0 1) t := by
  have h1 := (((contMDiffOn_iff_contDiffOn.1 h) t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  rwa [← velocity_eq_of_hasDerivWithinAt ht h1] at h1

theorem isConeCurve_of_isArc (ha : 0 < a) {γ : ℝ → ℝ × ℝ}
    (h : TimeOrientation.IsArc (fun v ↦ (holderTime ha).IsFutureCausal v) U γ p q) :
    IsConeCurve a 0 1 (fun t ↦ (γ t).1) (fun t ↦ (γ t).2)
      (fun t ↦ (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).1) (fun t ↦ (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).2) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).1 ≠ 0 ∨
      (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).2 ≠ 0 := by
  refine ⟨⟨fun _ ht ↦ (hasDerivWithinAt_of_contMDiffOn h.contMDiffOn ht).fst,
    fun _ ht ↦ (hasDerivWithinAt_of_contMDiffOn h.contMDiffOn ht).snd,
    fun t ht ↦ ((isFutureCausal_iff ha _).1 (h.velocity t ht)).2⟩, fun t ht ↦ ?_⟩
  by_contra hc
  push Not at hc
  exact ((isFutureCausal_iff ha _).1 (h.velocity t ht)).1 (Prod.ext hc.1 hc.2)

theorem isTimeCurve_of_isArc (ha : 0 < a) {γ : ℝ → ℝ × ℝ}
    (h : TimeOrientation.IsArc (fun v ↦ (holderTime ha).IsFutureTimelike v) U γ p q) :
    IsTimeCurve a 0 1 (fun t ↦ (γ t).1) (fun t ↦ (γ t).2)
      (fun t ↦ (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).1) (fun t ↦ (velocity (E := ℝ × ℝ) γ t : ℝ × ℝ).2) :=
  ⟨fun _ ht ↦ (hasDerivWithinAt_of_contMDiffOn h.contMDiffOn ht).fst,
    fun _ ht ↦ (hasDerivWithinAt_of_contMDiffOn h.contMDiffOn ht).snd,
    fun t ht ↦ (isFutureTimelike_iff ha _).1 (h.velocity t ht)⟩

/-- A curve of the plane over `[l, r]`, reparametrised over `[0, 1]`. -/
theorem isArc_of_hasDerivAt {P : ∀ {x : ℝ × ℝ}, TangentSpace 𝓘(ℝ, ℝ × ℝ) x → Prop} {c c' : ℝ → ℝ × ℝ}
    {l r : ℝ} (hlr : l < r) (hc' : Continuous c') (hc : ∀ t, HasDerivAt c (c' t) t)
    (hU : ∀ t ∈ Icc l r, c t ∈ U)
    (hP : ∀ t ∈ Icc l r, P (x := c t) ((r - l) • c' t : ℝ × ℝ)) :
    TimeOrientation.IsArc (E := ℝ × ℝ) P U (fun s ↦ c (l + s * (r - l))) (c l) (c r) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, l + s * (r - l) ∈ Icc l r := fun s hs ↦
    ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hd : ∀ s, HasDerivAt (fun s ↦ c (l + s * (r - l))) ((r - l) • c' (l + s * (r - l))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ l + s * (r - l)) (r - l) s := by
      simpa using ((hasDerivAt_id s).mul_const (r - l)).const_add l
    exact (hc _).scomp s h1
  have h1 : ContDiff ℝ 1 fun s ↦ c (l + s * (r - l)) := by
    refine contDiff_one_iff_deriv.2 ⟨fun s ↦ (hd s).differentiableAt, ?_⟩
    rw [show deriv (fun s ↦ c (l + s * (r - l))) = fun s ↦ (r - l) • c' (l + s * (r - l)) from
      funext fun s ↦ (hd s).deriv]
    fun_prop
  refine ⟨contMDiffOn_iff_contDiffOn.2 h1.contDiffOn, fun s hs ↦ hU _ (hm s hs), fun s hs ↦ ?_,
    by simp, by simp⟩
  have hv := velocity_eq_of_hasDerivWithinAt hs (hd s).hasDerivWithinAt
  have := hP _ (hm s hs)
  rw [← hv] at this
  exact this

/-! ### The three families of curves -/

/-- The lines `x = const` are timelike. -/
theorem lt_vertical (ha : 0 < a) {u u' x : ℝ} (h : u < u') (hU : ∀ t ∈ Icc u u', (t, x) ∈ U) :
    (holderTime ha).causality.lt U (u, x) (u', x) := by
  refine TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun t ↦ (t, x)) (c' := fun _ ↦ (1, 0)) h
    continuous_const (fun t ↦ (hasDerivAt_id t).prodMk (hasDerivAt_const t x)) hU fun t _ ↦ ?_⟩
  refine (isFutureTimelike_iff ha _).2 ?_
  change |((u' - u) • ((1, 0) : ℝ × ℝ)).2| < ((u' - u) • ((1, 0) : ℝ × ℝ)).1 +
    (1 - |t| ^ a) * ((u' - u) • ((1, 0) : ℝ × ℝ)).2
  simp [h]

/-- The axis `u = 0` is a null curve. -/
theorem le_axis (ha : 0 < a) {s t : ℝ} (h : s ≤ t) (hU : ∀ y ∈ Icc s t, ((0 : ℝ), y) ∈ U) :
    (holderTime ha).causality.le U (0, s) (0, t) := by
  rcases h.eq_or_lt with rfl | h
  · exact (holderTime ha).causality.le_refl (hU s ⟨le_rfl, le_rfl⟩)
  refine Or.inr (TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun t ↦ (0, t)) (c' := fun _ ↦ (0, 1)) h
    continuous_const (fun t ↦ (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)) hU fun y _ ↦ ?_⟩)
  refine (isFutureCausal_iff ha _).2 ?_
  have h1 : 0 < t - s := sub_pos.2 h
  change (t - s) • ((0, 1) : ℝ × ℝ) ≠ 0 ∧ |((t - s) • ((0, 1) : ℝ × ℝ)).2| ≤
    ((t - s) • ((0, 1) : ℝ × ℝ)).1 + (1 - |(0 : ℝ)| ^ a) * ((t - s) • ((0, 1) : ℝ × ℝ)).2
  refine ⟨smul_ne_zero h1.ne' (by simp), ?_⟩
  simp [abs_of_pos h1, Real.zero_rpow ha.ne']

/-- **The bifurcating curves (1.21)** `u = climb a (x - b)` are null, through the axis included. -/
theorem le_climb (ha : 0 < a) (ha1 : a < 1) (b : ℝ) {s t : ℝ} (h : s ≤ t)
    (hU : ∀ y ∈ Icc s t, (climb a (y - b), y) ∈ U) :
    (holderTime ha).causality.le U (climb a (s - b), s) (climb a (t - b), t) := by
  rcases h.eq_or_lt with rfl | h
  · exact (holderTime ha).causality.le_refl (hU s ⟨le_rfl, le_rfl⟩)
  refine Or.inr (TransGen.single ⟨_, isArc_of_hasDerivAt (c := fun y ↦ (climb a (y - b), y))
    (c' := fun y ↦ (|climb a (y - b)| ^ a, 1)) h ?_ (fun y ↦ ?_) hU fun y _ ↦ ?_⟩)
  · exact ((continuous_profile ha).comp ((continuous_climb ha ha1).comp
      (continuous_id.sub continuous_const))).prodMk continuous_const
  · have h1 := (hasDerivAt_climb ha ha1 (y - b)).comp y ((hasDerivAt_id y).sub_const b)
    rw [mul_one] at h1
    exact h1.prodMk (hasDerivAt_id y)
  refine (isFutureCausal_iff ha _).2 ?_
  have h1 : 0 < t - s := sub_pos.2 h
  change (t - s) • ((|climb a (y - b)| ^ a, 1) : ℝ × ℝ) ≠ 0 ∧
    |((t - s) • ((|climb a (y - b)| ^ a, 1) : ℝ × ℝ)).2| ≤
    ((t - s) • ((|climb a (y - b)| ^ a, 1) : ℝ × ℝ)).1 + (1 - |climb a (y - b)| ^ a) *
      ((t - s) • ((|climb a (y - b)| ^ a, 1) : ℝ × ℝ)).2
  refine ⟨smul_ne_zero h1.ne' (by simp), ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, abs_of_pos h1]
  linarith

/-- Every point is on the curve of the family with `b = -wave a p`. -/
theorem climb_wave (ha1 : a < 1) (p : ℝ × ℝ) : (climb a (p.2 - -wave a p), p.2) = p := by
  rw [wave, show p.2 - -(slide a p.1 - p.2) = slide a p.1 by ring, climb_slide ha1]

/-! ### What the relations keep -/

/-- **`wave` increases strictly along `≪`.** -/
theorem wave_lt_of_lt (ha : 0 < a) (ha1 : a < 1) (h : (holderTime ha).causality.lt U p q) :
    wave a p < wave a q := by
  have hs : ∀ {p q}, (holderTime ha).TimelikeStep U p q → wave a p < wave a q := by
    rintro p q ⟨γ, h⟩
    have := (isTimeCurve_of_isArc ha h).wave_lt ha ha1 one_pos
    simp only [h.source, h.target] at this
    exact this
  change TransGen ((holderTime ha).TimelikeStep U) p q at h
  induction h with
  | single h => exact hs h
  | tail _ h ih => exact ih.trans (hs h)

/-- The half-plane `u > 0`. -/
def upper : Opens (ℝ × ℝ) := ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst⟩

/-- **A causal curve does not leave `u > 0`**, and `u ≥ 0` neither. -/
theorem sign_of_le (ha : 0 < a) (h : (holderTime ha).causality.le U p q) :
    (0 ≤ p.1 → 0 ≤ q.1) ∧ (0 < p.1 → 0 < q.1) := by
  rcases h with ⟨rfl, -⟩ | h
  · exact ⟨id, id⟩
  have hs : ∀ {p q}, (holderTime ha).CausalStep U p q → (0 ≤ p.1 → 0 ≤ q.1) ∧ (0 < p.1 → 0 < q.1) := by
    rintro p q ⟨γ, h⟩
    have h1 := (isConeCurve_of_isArc ha h).1
    rw [← h.source, ← h.target]
    exact ⟨fun h0 ↦ h1.nonneg ha h0 1 (by simp), fun h0 ↦ h1.pos ha h0 1 (by simp)⟩
  induction h with
  | single h => exact hs h
  | tail _ h ih => exact ⟨(hs h).1 ∘ ih.1, (hs h).2 ∘ ih.2⟩

theorem le_upper_of_le (ha : 0 < a) (hp : 0 < p.1) (h : (holderTime ha).causality.le ⊤ p q) :
    (holderTime ha).causality.le upper p q := by
  rcases h with ⟨rfl, -⟩ | h
  · exact Or.inl ⟨rfl, hp⟩
  refine Or.inr ?_
  have hs : ∀ {p q}, 0 < p.1 → (holderTime ha).CausalStep ⊤ p q →
      (holderTime ha).CausalStep upper p q := by
    rintro p q hp ⟨γ, h⟩
    refine ⟨γ, h.contMDiffOn, fun t ht ↦ ?_, h.velocity, h.source, h.target⟩
    exact (isConeCurve_of_isArc ha h).1.pos ha (by rwa [h.source]) t ht
  induction h with
  | single h => exact .single (hs hp h)
  | @tail b c hab h ih =>
    exact ih.tail (hs ((sign_of_le ha (Or.inr hab : (holderTime ha).causality.le ⊤ p b)).2 hp) h)

/-- The metric is smooth off the axis, so it has push-up there. -/
theorem pushUpOn_offAxis (ha : 0 < a) : (holderTime ha).causality.PushUpOn offAxis := by
  rw [Causal.Causality.pushUpOn_iff_toSubtype, ← TimeOrientation.restrict_causality]
  exact ((holderTime ha).restrict offAxis).causality_pushUp
    (holderMetric_restrict_isCkMetric ha 1).isLocallyLipschitz

theorem pushUpOn_upper (ha : 0 < a) : (holderTime ha).causality.PushUpOn upper :=
  (pushUpOn_offAxis ha).mono fun _ hp ↦ ne_of_gt hp

/-- **Push-up from the closed half-plane**: `p` below `p'` on a line `x = const`, `u(p) ≥ 0`, and `p' ≤ q`
give `p ≪ q`. -/
theorem lt_of_vertical_of_le (ha : 0 < a) {u u' x : ℝ} (hu : 0 ≤ u) (h : u < u')
    (hq : (holderTime ha).causality.le ⊤ (u', x) q) : (holderTime ha).causality.lt ⊤ (u, x) q := by
  have h1 := le_upper_of_le ha (p := (u', x)) (hu.trans_lt h) hq
  have h2 : (holderTime ha).causality.lt ⊤ (u, x) ((u + u') / 2, x) :=
    lt_vertical ha (by linarith) fun _ _ ↦ trivial
  have h3 : (holderTime ha).causality.lt upper ((u + u') / 2, x) (u', x) :=
    lt_vertical ha (by linarith) fun t ht ↦ by change 0 < t; linarith [ht.1]
  exact (holderTime ha).causality.lt_trans h2
    ((holderTime ha).causality.lt_mono le_top ((pushUpOn_upper ha upper le_rfl).1 h3 h1))

/-! ### The time-reversing isometry -/

theorem isArc_neg {P : ∀ {x : ℝ × ℝ}, TangentSpace 𝓘(ℝ, ℝ × ℝ) x → Prop} {γ : ℝ → ℝ × ℝ}
    {V : Opens (ℝ × ℝ)} (hV : ∀ z ∈ U, -z ∈ V)
    (hP : ∀ (x v : ℝ × ℝ), P (x := x) (v : ℝ × ℝ) → P (x := -x) (v : ℝ × ℝ))
    (h : TimeOrientation.IsArc (E := ℝ × ℝ) P U γ p q) :
    TimeOrientation.IsArc (E := ℝ × ℝ) P V (fun t ↦ -γ (1 - t)) (-q) (-p) := by
  have hm : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 : ContDiffOn ℝ 1 (fun t ↦ -γ (1 - t)) (Icc 0 1) :=
    ((contMDiffOn_iff_contDiffOn.1 h.contMDiffOn).comp (by fun_prop) hm).neg
  refine ⟨contMDiffOn_iff_contDiffOn.2 h1, fun t ht ↦ hV _ (h.mem _ (hm ht)), fun t ht ↦ ?_,
    by simp [h.target], by simp [h.source]⟩
  have h2 := ((hasDerivWithinAt_of_contMDiffOn h.contMDiffOn (hm ht)).scomp t
    (((hasDerivAt_id t).const_sub 1).hasDerivWithinAt (s := Icc 0 1)) hm).neg
  have h3 := velocity_eq_of_hasDerivWithinAt ht h2
  rw [neg_smul, one_smul, neg_neg] at h3
  have := hP _ _ (h.velocity _ (hm ht))
  rw [← h3] at this
  exact this

theorem causalStep_neg (ha : 0 < a) {V : Opens (ℝ × ℝ)} (hV : ∀ z ∈ U, -z ∈ V)
    (h : (holderTime ha).CausalStep U p q) : (holderTime ha).CausalStep V (-q) (-p) := by
  obtain ⟨γ, h⟩ := h
  refine ⟨_, isArc_neg hV (fun x v hv ↦ ?_) h⟩
  have := (isFutureCausal_iff ha (p := x) v).1 hv
  refine (isFutureCausal_iff ha (p := -x) v).2 ?_
  rwa [Prod.fst_neg, abs_neg]

theorem timelikeStep_neg (ha : 0 < a) {V : Opens (ℝ × ℝ)} (hV : ∀ z ∈ U, -z ∈ V)
    (h : (holderTime ha).TimelikeStep U p q) : (holderTime ha).TimelikeStep V (-q) (-p) := by
  obtain ⟨γ, h⟩ := h
  refine ⟨_, isArc_neg hV (fun x v hv ↦ ?_) h⟩
  have := (isFutureTimelike_iff ha (p := x) v).1 hv
  refine (isFutureTimelike_iff ha (p := -x) v).2 ?_
  rwa [Prod.fst_neg, abs_neg]

theorem le_neg_of_le (ha : 0 < a) {V : Opens (ℝ × ℝ)} (hV : ∀ z ∈ U, -z ∈ V)
    (h : (holderTime ha).causality.le U p q) : (holderTime ha).causality.le V (-q) (-p) := by
  rcases h with ⟨rfl, h⟩ | h
  · exact Or.inl ⟨rfl, hV _ h⟩
  · exact Or.inr (TransGen.lift (r := fun x y ↦ (holderTime ha).CausalStep U y x) (fun z ↦ -z)
      (fun _ _ h ↦ causalStep_neg ha hV h) (transGen_swap.2 h))

theorem lt_neg_of_lt (ha : 0 < a) {V : Opens (ℝ × ℝ)} (hV : ∀ z ∈ U, -z ∈ V)
    (h : (holderTime ha).causality.lt U p q) : (holderTime ha).causality.lt V (-q) (-p) :=
  TransGen.lift (r := fun x y ↦ (holderTime ha).TimelikeStep U y x) (fun z ↦ -z)
    (fun _ _ h ↦ timelikeStep_neg ha hV h) (transGen_swap.2 h)

/-- **« Negative `x` can be handled using the isometry `(x, u) ↦ (-x, -u)` »**: it reverses the time
orientation, so it is a causal isomorphism onto the time-reversed spacetime. -/
theorem isCausalIso_neg (ha : 0 < a) : Causal.IsCausalIso (holderTime ha).causality
    (holderTime ha).causality.dual (Homeomorph.neg (ℝ × ℝ)) := by
  refine Causal.isCausalIso_iff.2 fun U x y ↦ ?_
  have h1 : ∀ z ∈ U, -z ∈ (Homeomorph.neg (ℝ × ℝ)).opensCongr U := fun z hz ↦
    (Causal.mem_opensCongr (Homeomorph.neg (ℝ × ℝ))).2 hz
  have h2 : ∀ z ∈ (Homeomorph.neg (ℝ × ℝ)).opensCongr U, -z ∈ U := fun z hz ↦
    (Causal.mem_opensCongr (Homeomorph.neg (ℝ × ℝ)) (x := -z)).1 (by
      change - -z ∈ _; rwa [neg_neg])
  have h3 : ∀ z, -(Homeomorph.neg (ℝ × ℝ)) z = z := fun z ↦ neg_neg z
  constructor
  · refine ⟨fun h ↦ le_neg_of_le ha h1 h, fun h ↦ ?_⟩
    have := le_neg_of_le ha h2 (h : (holderTime ha).causality.le _ (-y) (-x))
    rwa [h3, h3] at this
  · refine ⟨fun h ↦ lt_neg_of_lt ha h1 h, fun h ↦ ?_⟩
    have := lt_neg_of_lt ha h2 (h : (holderTime ha).causality.lt _ (-y) (-x))
    rwa [h3, h3] at this

/-! ### The spacetime is causal -/

/-- `(wave, x)` in lexicographic order. -/
def LexLt (a : ℝ) (p q : ℝ × ℝ) : Prop := wave a p < wave a q ∨ (wave a p = wave a q ∧ p.2 < q.2)

theorem LexLt.trans {p q r : ℝ × ℝ} (h : LexLt a p q) (h' : LexLt a q r) : LexLt a p r := by
  rcases h with h | ⟨h, h1⟩ <;> rcases h' with h' | ⟨h', h2⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq h')
  · exact Or.inl (h.trans_lt h')
  · exact Or.inr ⟨h.trans h', h1.trans h2⟩

theorem causalStep_order (ha : 0 < a) (ha1 : a < 1) (h : (holderTime ha).CausalStep U p q) :
    (0 < p.1 → LexLt a p q) ∧ (p.1 = 0 → q.1 = 0 → p.2 < q.2) ∧ (q.1 < 0 → LexLt a p q) := by
  obtain ⟨γ, h⟩ := h
  obtain ⟨h1, h2⟩ := isConeCurve_of_isArc ha h
  rw [← h.source, ← h.target]
  refine ⟨fun h0 ↦ h1.lex_lt ha1 one_pos (fun t ht ↦ (h1.pos ha h0 t (Ioo_subset_Icc_self ht)).ne') h2,
    fun h0 h0' ↦ h1.x_lt_of_axis ha one_pos h0 h0' h2, fun h0 ↦ ?_⟩
  refine h1.lex_lt ha1 one_pos (fun t ht ↦ ?_) h2
  have := h1.reflect.pos ha (by simpa using h0) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simp only [neg_neg] at this
  exact (neg_pos.1 this).ne

/-- **The spacetime is causal**: no closed causal curve. -/
theorem holderTime_isCausal (ha : 0 < a) (ha1 : a < 1) : (holderTime ha).causality.IsCausal := by
  have key : ∀ {p q : ℝ × ℝ}, TransGen ((holderTime ha).CausalStep ⊤) p q →
      (0 < p.1 → LexLt a p q) ∧ (p.1 = 0 → q.1 = 0 → p.2 < q.2) ∧ (q.1 < 0 → LexLt a p q) := by
    intro p q h
    induction h with
    | single h => exact causalStep_order ha ha1 h
    | @tail b c hab h ih =>
      have h1 := sign_of_le ha (Or.inr hab : (holderTime ha).causality.le ⊤ p b)
      have h2 := sign_of_le ha (Or.inr (.single h) : (holderTime ha).causality.le ⊤ b c)
      have h3 := causalStep_order ha ha1 h
      refine ⟨fun h0 ↦ (ih.1 h0).trans (h3.1 (h1.2 h0)), fun h0 h0' ↦ ?_, fun h0 ↦ ?_⟩
      · have hb : b.1 = 0 := le_antisymm (not_lt.1 fun hb ↦ (h2.2 hb).ne' h0') (h1.1 h0.ge)
        exact (ih.2.1 h0 hb).trans (h3.2.1 hb h0')
      · have hb : b.1 < 0 := not_le.1 fun hb ↦ absurd h0 (not_lt.2 (h2.1 hb))
        exact (ih.2.2 hb).trans (h3.2.2 h0)
  intro p q hpq hqp
  rcases hpq with ⟨h, -⟩ | hpq
  · exact h
  rcases hqp with ⟨h, -⟩ | hqp
  · exact h.symm
  exfalso
  have h := key (hpq.trans hqp)
  have hirr : ¬ LexLt a p p := by rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h
  rcases lt_trichotomy p.1 0 with h0 | h0 | h0
  · exact hirr (h.2.2 h0)
  · exact lt_irrefl _ (h.2.1 h0 h0)
  · exact hirr (h.1 h0)

end Lorentz.CausalBubble
