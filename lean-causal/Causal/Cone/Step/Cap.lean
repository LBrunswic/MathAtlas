import Causal.Cone.Step.Slope
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Caps: a local function that does not decrease along the narrow cones outside a future set of the wide ones

Target `T-cone-step-function`, the local step. No label of ETT is certified. It replaces the de Rham smoothing of
Bernard–Suhr, arXiv 1512.08410, § 4.2 (Lemmas 4.2–4.5).

* `IsFutureSet Ω A`: `I⁺_Ω(A) ⊆ A`, `Ω` an open cone field; `IsFutureSet.mem_of_mem_closure`: a point after a point of
  `closure A` is in `A`; `IsFutureSet.mem_interior_of_zero_mem`: a point of `closure A` where the open cone is the full
  cone is interior to `A`.
* `exists_forms_margin`: `C(x)` regular, `C(x) ⊆ Ω(x)`: finitely many linear forms `l`, positive on `C(x)`; the unit vectors `w` with
  `l w ≥ -1` for each `l` are in `Ω(x)`. `ClosedConeField.exists_forms` (`T-cone-enlargements`) has `l w ≥ 0` instead, on a
  neighbourhood, and asks `C ⊆ Ω` everywhere; the cap needs the margin, and here the inclusion is asked at `x` only.
* **`exists_cap`**: near `x` there is `V` such that for each future set `A` of `Ω` and each `q ∈ V ∩ closure A` there is a
  function `f ≥ 0`, of the class of `M`, with support in a given neighbourhood of `x`, `f x > 0`, `df > 0` on `C(x)`, and
  `df ≥ 0` on `C` at **every** point outside `A`.

The function. In the chart at `x`, `w(y) = N + 1 - Σ_l exp(-k l(y - q))`, `N` the number of forms, and
`f = χ · g(w)`, `g = expNegInvGlue`, `χ` a bump function at `x`. `w(q) = 1` and `dw > 0` on `C`. If `w(y) > 0`, each
`l(y - q) ≥ -log(N + 1)/k`; for `k` large, `y - q` is then in the wide cone as soon as `y` is not very close to `q`, so `y ∈ A`. So
outside `A`, where `χ` is not constant, `g(w)` and its derivative are zero. The method is that of the caps of `GX.TimeStep`
(lean-gx, particle spacetimes), with these exponential sums for the radial graphs.

## SCOPE (disclosed)

* Finite dimension (compact sphere), `M` Hausdorff (extension by zero). `Ω(x)` may be empty: then `C(x)` is, and `f` is a
  bump. No causality, no metric.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

/-! ### Profiles -/

theorem deriv_expNegInvGlue_pos {s : ℝ} (hs : 0 < s) : 0 < deriv expNegInvGlue s := by
  have h1 : expNegInvGlue =ᶠ[𝓝 s] fun s ↦ Real.exp (-s⁻¹) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [expNegInvGlue, if_neg (not_le.2 ht)]
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s⁻¹)) (Real.exp (-s⁻¹) * (- -(s ^ 2)⁻¹)) s :=
    (hasDerivAt_inv hs.ne').neg.exp
  rw [h1.deriv_eq, h2.deriv, neg_neg]
  positivity

theorem differentiable_expNegInvGlue : Differentiable ℝ expNegInvGlue :=
  (expNegInvGlue.contDiff (n := 1)).differentiable one_ne_zero

theorem deriv_smoothTransition_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < deriv Real.smoothTransition s := by
  have hd : ∀ t, HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t := fun t ↦
    (differentiable_expNegInvGlue t).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ expNegInvGlue (1 - t)) (-deriv expNegInvGlue (1 - s)) s := by
    simpa using (hd (1 - s)).comp_const_sub 1 s
  have h3 := (hd s).div ((hd s).add h2) (Real.smoothTransition.pos_denom s).ne'
  have h4 : deriv Real.smoothTransition s = _ := h3.deriv
  rw [h4]
  refine div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom s) 2)
  have k1 := deriv_expNegInvGlue_pos h0
  have k2 := deriv_expNegInvGlue_pos (sub_pos.2 h1)
  have k3 := expNegInvGlue.pos_of_pos h0
  have k4 := expNegInvGlue.pos_of_pos (sub_pos.2 h1)
  simp only [Pi.add_apply]
  nlinarith [mul_pos k1 k4, mul_pos k3 k2]

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### Future sets -/

/-- `A` contains its chronological future for the open cone field `Ω`: `I⁺_Ω(A) ⊆ A`. -/
def IsFutureSet (Ω : OpenConeField E M) (A : Set M) : Prop := ∀ a ∈ A, ∀ y, ConeLt Ω.carrier univ a y → y ∈ A

/-- `I⁺_Ω(S)` is a future set. -/
theorem isFutureSet_future (Ω : OpenConeField E M) (S : Set M) :
    IsFutureSet Ω {y | ∃ s ∈ S, ConeLt Ω.carrier univ s y} := by
  rintro a ⟨s, hs, h⟩ y hy
  exact ⟨s, hs, Relation.TransGen.trans h hy⟩

variable {C : ClosedConeField E M} {Ω : OpenConeField E M} {A : Set M}

/-- A point chronologically after a point of the closure of a future set is in it. -/
theorem IsFutureSet.mem_of_mem_closure (hA : IsFutureSet Ω A) {q y : M} (hq : q ∈ closure A)
    (h : ConeLt Ω.carrier univ q y) : y ∈ A := by
  obtain ⟨a, h1, h2⟩ := mem_closure_iff.1 hq _ (isOpen_coneLt_left Ω.isOpen isOpen_univ y) h
  exact hA a h2 y h1

/-- The cone of `Ω` read in a chart is stable by positive multiples. -/
theorem OpenConeField.smul_chartVec_mem (Ω : OpenConeField E M) {y : M} {q w : E} {k : ℝ} (hk : 0 < k)
    (h : chartVec y (q, w) ∈ Ω.carrier) : chartVec y (q, k • w) ∈ Ω.carrier := by
  have := (Ω.isCone _).smul hk h
  rw [← map_smul] at this
  exact this

/-- **A segment of a chart with direction in the open cones is timelike.** -/
theorem coneLt_of_segment {S : Set (TangentBundle 𝓘(ℝ, E) M)} {y : M} {a b : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ (chartAt E y).target ∧ chartVec y (a + t • (b - a), b - a) ∈ S) :
    ConeLt S univ ((chartAt E y).symm a) ((chartAt E y).symm b) := by
  have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ a + t • (b - a)) (b - a) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
  refine .single ⟨fun t ↦ (chartAt E y).symm (a + t • (b - a)), 0, 1, ⟨zero_lt_one, fun _ _ ↦ trivial,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩, by simp, by simp⟩
  · exact (contMDiffAt_chart_symm (h t ht).1).comp t (contMDiffAt_iff_contDiffAt.2 (by fun_prop) :
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ ↦ a + t • (b - a)) t)
  · rw [vel_chart_symm (hder t) (h t ht).1]
    exact (h t ht).2

/-- A point of the closure of a future set where the zero vector is in the open cone is interior to the set. -/
theorem IsFutureSet.mem_interior_of_zero_mem (hA : IsFutureSet Ω A) {p : M} (hp : p ∈ closure A)
    (h0 : (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ Ω.carrier) : p ∈ interior A := by
  have hs := mem_chart_source E p
  have h : ConeLt Ω.carrier univ p p := by
    have := coneLt_of_segment (S := Ω.carrier) (y := p) (a := chartAt E p p) (b := chartAt E p p) fun t _ ↦ by
      rw [sub_self, smul_zero, add_zero, chartVec_zero, (chartAt E p).left_inv hs]
      exact ⟨(chartAt E p).map_source hs, h0⟩
    rwa [(chartAt E p).left_inv hs] at this
  exact mem_interior.2 ⟨_, fun y hy ↦ hA.mem_of_mem_closure hp hy, isOpen_coneLt_right Ω.isOpen isOpen_univ p, h⟩

/-! ### Finitely many forms -/

/-- **Finitely many forms, positive on `C(x)`, that cut a cone out of `Ω(x)`**, with a margin. -/
theorem exists_forms_margin [FiniteDimensional ℝ E] {x : M} (hCΩ : coneAt C.carrier x ⊆ coneAt Ω.carrier x)
    (hreg : IsRegularCone (coneAt C.carrier x)) :
    ∃ L : Finset (E →L[ℝ] ℝ), L.Nonempty ∧ (∀ l ∈ L, ∀ w ∈ C.inChart x (chartAt E x x), 0 < l w) ∧
      ∀ w : E, ‖w‖ = 1 → (∀ l ∈ L, -1 ≤ l w) → chartVec x (chartAt E x x, w) ∈ Ω.carrier := by
  classical
  set q₀ := chartAt E x x with hq₀
  have hq : q₀ ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hsub : ∀ w, chartVec x (q₀, w) ∈ C.carrier → chartVec x (q₀, w) ∈ Ω.carrier := by
    intro w hw
    have h1 : coneAt C.carrier ((chartAt E x).symm q₀) ⊆ coneAt Ω.carrier ((chartAt E x).symm q₀) := by
      rw [hq₀, (chartAt E x).left_inv (mem_chart_source E x)]; exact hCΩ
    exact h1 hw
  have hcont : Continuous fun w : E ↦ (chartVec x (q₀, w) : TangentBundle 𝓘(ℝ, E) M) :=
    (continuousOn_chartVec x).comp_continuous (by fun_prop) fun w ↦ ⟨hq, trivial⟩
  set K : Set E := Metric.sphere 0 1 ∩ {w | chartVec x (q₀, w) ∉ Ω.carrier} with hK
  have hKc : IsCompact K := (isCompact_sphere 0 1).inter_right (Ω.isOpen.isClosed_compl.preimage hcont)
  obtain ⟨p₀, hp₀⟩ := ClosedConeField.inChart_isRegular hreg
  have key : ∃ L : Finset (E →L[ℝ] ℝ), (∀ l ∈ L, ∀ w ∈ C.inChart x q₀, 0 < l w) ∧ ∀ w ∈ K, ∃ l ∈ L, l w < -1 := by
    refine hKc.induction_on
      (p := fun s ↦ ∃ L : Finset (E →L[ℝ] ℝ), (∀ l ∈ L, ∀ w ∈ C.inChart x q₀, 0 < l w) ∧ ∀ w ∈ s, ∃ l ∈ L, l w < -1)
      ⟨∅, by simp, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨L, h1, h2⟩
      exact ⟨L, h1, fun w hw ↦ h2 w (hst hw)⟩
    · rintro s t ⟨L, h1, h2⟩ ⟨L', h1', h2'⟩
      refine ⟨L ∪ L', fun l hl ↦ (Finset.mem_union.1 hl).elim (h1 l) (h1' l), ?_⟩
      rintro w (hw | hw)
      · obtain ⟨l, h3, h4⟩ := h2 w hw
        exact ⟨l, Finset.mem_union_left _ h3, h4⟩
      · obtain ⟨l, h3, h4⟩ := h2' w hw
        exact ⟨l, Finset.mem_union_right _ h3, h4⟩
    · rintro w₀ ⟨h1, h2⟩
      have hw0 : w₀ ≠ 0 := fun h ↦ by simp [h] at h1
      obtain ⟨p, hp1, hp2⟩ := exists_form_neg (C.inChart_isCone x q₀) (C.isClosed_inChart hq)
        (C.inChart_full_or_regular x q₀) (v := w₀) (by
          rintro (h | h)
          exacts [h2 (hsub _ h), hw0 h])
      have hc : 0 < 2 / -(p w₀) := div_pos two_pos (neg_pos.2 hp2)
      refine ⟨{w | ((2 / -(p w₀)) • p) w < -1}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt ((2 / -(p w₀)) • p).continuous continuous_const).mem_nhds ?_), {(2 / -(p w₀)) • p}, ?_, ?_⟩
      · have hne : p w₀ ≠ 0 := hp2.ne
        have : 2 / -(p w₀) * p w₀ = -2 := by
          rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
        simp only [mem_setOf_eq, smul_apply, smul_eq_mul, this]
        norm_num
      · intro l hl w hw
        rw [Finset.mem_singleton.1 hl]
        exact mul_pos hc (hp1 w hw)
      · exact fun w hw ↦ ⟨_, Finset.mem_singleton_self _, hw⟩
  obtain ⟨L, h1, h2⟩ := key
  refine ⟨insert p₀ L, Finset.insert_nonempty _ _, fun l hl ↦ ?_, fun w hw hl ↦ ?_⟩
  · rcases Finset.mem_insert.1 hl with rfl | hl
    exacts [hp₀, h1 l hl]
  · by_contra hcon
    obtain ⟨l, h3, h4⟩ := h2 w ⟨by simpa using hw, hcon⟩
    exact absurd (hl l (Finset.mem_insert_of_mem h3)) (not_le.2 h4)

/-! ### The cap in the model space -/

section Model

variable (L : Finset (E →L[ℝ] ℝ)) (k : ℝ) (q : E)

/-- `N + 1 - Σ exp(-k l(y - q))`. -/
def capHeight (y : E) : ℝ := (L.card + 1 : ℝ) - ∑ l ∈ L, Real.exp (-k * l (y - q))

theorem contDiff_capHeight {n : ℕ∞ω} : ContDiff ℝ n (capHeight L k q) := by
  unfold capHeight
  fun_prop

theorem capHeight_self : capHeight L k q q = 1 := by simp [capHeight]

theorem continuous_capHeight₂ : Continuous fun z : E × E ↦ capHeight L k z.1 z.2 := by
  unfold capHeight
  fun_prop

theorem hasFDerivAt_capHeight (y : E) : HasFDerivAt (capHeight L k q)
    (∑ l ∈ L, (k * Real.exp (-k * l (y - q))) • l) y := by
  have h : ∀ l ∈ L, HasFDerivAt (fun y ↦ Real.exp (-k * l (y - q)))
      (Real.exp (-k * l (y - q)) • ((-k) • l)) y := fun l _ ↦
    (((l.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const q))).const_mul (-k)).exp
  have h1 := (HasFDerivAt.fun_sum h).const_sub (L.card + 1 : ℝ)
  have h2 : (∑ l ∈ L, (k * Real.exp (-k * l (y - q))) • l) =
      -∑ l ∈ L, Real.exp (-k * l (y - q)) • ((-k) • l) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    module
  rw [h2]
  exact h1

theorem fderiv_capHeight_pos {L : Finset (E →L[ℝ] ℝ)} (hL : L.Nonempty) {k : ℝ} (hk : 0 < k) {q y v : E}
    (h : ∀ l ∈ L, 0 < l v) : 0 < fderiv ℝ (capHeight L k q) y v := by
  rw [(hasFDerivAt_capHeight L k q y).fderiv, sum_apply]
  exact Finset.sum_pos (fun l hl ↦ mul_pos (mul_pos hk (Real.exp_pos _)) (h l hl)) hL

/-- Where the height is positive, each form is bounded below. -/
theorem lt_of_capHeight_pos {L : Finset (E →L[ℝ] ℝ)} {k : ℝ} (hk : 0 < k) {q y : E} (h : 0 < capHeight L k q y)
    {l : E →L[ℝ] ℝ} (hl : l ∈ L) : -(Real.log (L.card + 1) / k) < l (y - q) := by
  have h1 : Real.exp (-k * l (y - q)) < L.card + 1 :=
    (Finset.single_le_sum (f := fun l : E →L[ℝ] ℝ ↦ Real.exp (-k * l (y - q)))
      (fun l _ ↦ (Real.exp_pos _).le) hl).trans_lt (sub_pos.1 h)
  have h2 := (Real.lt_log_iff_exp_lt (by positivity)).2 h1
  rw [neg_lt, lt_div_iff₀ hk]
  linarith

end Model

/-! ### Extension by zero -/

/-- A function of the chart at `x`, extended by zero. -/
def ofChart (x : M) (g : E → ℝ) (z : M) : ℝ := by
  classical exact if z ∈ (chartAt E x).source then g (chartAt E x z) else 0

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem ofChart_of_mem {x z : M} {g : E → ℝ} (hz : z ∈ (chartAt E x).source) : ofChart x g z = g (chartAt E x z) :=
  if_pos hz

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem ofChart_of_notMem {x z : M} {g : E → ℝ} (hz : z ∉ (chartAt E x).source) : ofChart x g z = 0 := if_neg hz

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 M] in
theorem tsupport_ofChart_subset [T2Space M] {x : M} {g : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hKt : K ⊆ (chartAt E x).target) (hg : ∀ q, q ∉ K → g q = 0) :
    tsupport (ofChart x g) ⊆ (chartAt E x).symm '' K := by
  have hc : IsClosed ((chartAt E x).symm '' K) :=
    (hK.image_of_continuousOn ((chartAt E x).continuousOn_symm.mono hKt)).isClosed
  refine closure_minimal (fun z hz ↦ ?_) hc
  by_cases hs : z ∈ (chartAt E x).source
  · rw [Function.mem_support, ofChart_of_mem hs] at hz
    exact ⟨chartAt E x z, by_contra fun h ↦ hz (hg _ h), (chartAt E x).left_inv hs⟩
  · exact absurd (ofChart_of_notMem hs) hz

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem contMDiff_ofChart [T2Space M] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] {x : M} {g : E → ℝ} {K : Set E}
    (hK : IsCompact K) (hKt : K ⊆ (chartAt E x).target) (hg : ∀ q, q ∉ K → g q = 0) (hgn : ContDiff ℝ n g) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (ofChart x g) := by
  refine contMDiff_of_tsupport fun z hz ↦ ?_
  obtain ⟨q, hq, rfl⟩ := tsupport_ofChart_subset hK hKt hg hz
  have hs : (chartAt E x).symm q ∈ (chartAt E x).source := (chartAt E x).map_target (hKt hq)
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (g ∘ chartAt E x) ((chartAt E x).symm q) :=
    (contMDiffAt_iff_contDiffAt.2 hgn.contDiffAt).comp _
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := n) _ hs).contMDiffAt ((chartAt E x).open_source.mem_nhds hs))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_source.mem_nhds hs] with z hz using ofChart_of_mem hz

/-- The derivative of the extension at a point of the source. -/
theorem dAt_ofChart {x z : M} {g : E → ℝ} (hz : z ∈ (chartAt E x).source)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (ofChart x g) z) {v : TangentSpace 𝓘(ℝ, E) z} {w : E}
    (hw : chartVec x (chartAt E x z, w) = (⟨z, v⟩ : TangentBundle 𝓘(ℝ, E) M)) :
    dAt (ofChart x g) ⟨z, v⟩ = fderiv ℝ g (chartAt E x z) w := by
  have hq := (chartAt E x).map_source hz
  rw [← hw, dAt_chartVec hq (by rwa [(chartAt E x).left_inv hz])]
  have : ofChart x g ∘ (chartAt E x).symm =ᶠ[𝓝 (chartAt E x z)] g := by
    filter_upwards [(chartAt E x).open_target.mem_nhds hq] with q hq
    simp only [Function.comp_apply]
    rw [ofChart_of_mem ((chartAt E x).map_target hq), (chartAt E x).right_inv hq]
  rw [this.fderiv_eq]

/-! ### The cap -/

/-- **Caps.** `C ⊆ Ω` at `x`, `x` not a singular point of `C`, `O` a neighbourhood of `x`. There is a neighbourhood `V` of `x`
such that, for every future set `A` of `Ω` and every `q ∈ V` in the closure of `A`, some `f : M → [0, ∞)`, of the class of
`M` up to `C^∞`, has its support in `O`, `f x > 0`, `df > 0` on `C(x)`, and `df ≥ 0` on `C(z)` for every `z ∉ A`. -/
theorem exists_cap [FiniteDimensional ℝ E] [T2Space M] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    {x : M} (hCΩ : coneAt C.carrier x ⊆ coneAt Ω.carrier x) (hreg : IsRegularCone (coneAt C.carrier x)) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ A : Set M, IsFutureSet Ω A → ∀ q ∈ V, q ∈ closure A →
      ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f ∧ (∀ z, 0 ≤ f z) ∧ tsupport f ⊆ O ∧ 0 < f x ∧ IncAt C f x ∧
        ∀ z ∉ A, NondecAt C f z := by
  set e := chartAt E x with he
  have hxs : x ∈ e.source := mem_chart_source E x
  have hqt : e x ∈ e.target := e.map_source hxs
  obtain ⟨L, hL, hL1, hL2⟩ := exists_forms_margin hCΩ hreg
  -- the region where the forms are positive on `C` and the wide directions are in `Ω`
  set Q : Set E := Metric.sphere 0 1 ∩ {w | ∀ l ∈ L, -1 ≤ l w} with hQ
  have hQc : IsCompact Q := by
    refine (isCompact_sphere 0 1).inter_right ?_
    simp only [setOf_forall]
    exact isClosed_biInter fun l _ ↦ isClosed_le continuous_const l.continuous
  have hE1 : ∀ᶠ y in 𝓝 (e x), ∀ l ∈ L, ∀ w ∈ C.inChart x y, 0 < l w :=
    (Finset.eventually_all L).2 fun l hl ↦ C.eventually_pos (G := fun _ ↦ l) hqt continuousAt_const (hL1 l hl)
  have hE2 : ∀ᶠ y in 𝓝 (e x), ∀ w ∈ Q, chartVec x (y, w) ∈ Ω.carrier := by
    refine hQc.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have ht : e.target ×ˢ (univ : Set E) ∈ 𝓝 (e x, w) := (e.open_target.prod isOpen_univ).mem_nhds ⟨hqt, trivial⟩
    exact ((continuousOn_chartVec x).continuousAt ht).eventually
      (Ω.isOpen.mem_nhds (hL2 w (by simpa using hw.1) hw.2))
  have hE3 : ∀ᶠ y in 𝓝 (e x), y ∈ e.target ∧ e.symm y ∈ O :=
    (eventually_mem_set.2 (e.open_target.mem_nhds hqt)).and
      ((e.continuousAt_symm hqt).eventually (by rw [e.left_inv hxs]; exact hO))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hE1.and (hE2.and hE3))
  -- the slope `k`, and the neighbourhood of the vertices
  set c := Real.log (L.card + 1) with hc
  have hc0 : 0 ≤ c := Real.log_nonneg (by simp)
  set k := 4 * c / r + 1 with hk
  have hk0 : 0 < k := by positivity
  have hck : c / k ≤ r / 4 := by
    rw [div_le_iff₀ hk0, hk]
    have : r / 4 * (4 * c / r + 1) = c + r / 4 := by field_simp
    rw [this]; linarith
  have hV1 : ∀ᶠ y in 𝓝 (e x), 0 < capHeight L k y (e x) := by
    have h1 : ContinuousAt (fun y ↦ capHeight L k y (e x)) (e x) :=
      ((continuous_capHeight₂ L k).comp (Continuous.prodMk_left (e x))).continuousAt
    exact h1.eventually (lt_mem_nhds (by simp only [capHeight_self]; exact one_pos))
  refine ⟨{z | z ∈ e.source ∧ e z ∈ Metric.ball (e x) (r / 4) ∧ 0 < capHeight L k (e z) (e x)}, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hxs, (e.continuousAt hxs).eventually
      (Metric.ball_mem_nhds _ (by positivity : 0 < r / 4)), (e.continuousAt hxs).eventually hV1] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rintro A hA q ⟨hqs, hqb, hqh⟩ hqA
  -- outside `A`, the height is not positive away from the vertex
  have hout : ∀ z ∈ e.source, z ∉ A → r / 2 ≤ dist (e z) (e x) → dist (e z) (e x) ≤ r → capHeight L k (e q) (e z) ≤ 0 := by
    intro z hzs hzA h1 h2
    by_contra hpos
    rw [not_le] at hpos
    refine hzA (hA.mem_of_mem_closure hqA ?_)
    have h3 : r / 4 ≤ ‖e z - e q‖ := by
      rw [← dist_eq_norm]
      have := dist_triangle (e z) (e q) (e x)
      have h4 : dist (e q) (e x) < r / 4 := hqb
      linarith
    have h4 : 0 < ‖e z - e q‖ := lt_of_lt_of_le (by positivity) h3
    have h5 : ‖e z - e q‖⁻¹ • (e z - e q) ∈ Q := by
      refine ⟨by simp [norm_smul, h4.ne'], fun l hl ↦ ?_⟩
      have h6 := lt_of_capHeight_pos hk0 hpos hl
      rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ h4]
      linarith
    have := coneLt_of_segment (S := Ω.carrier) (y := x) (a := e q) (b := e z) fun t ht ↦ by
      have hin : e q + t • (e z - e q) ∈ Metric.closedBall (e x) r :=
        (convex_closedBall (e x) r).add_smul_sub_mem (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith) hqb)) h2 ht
      refine ⟨(hball hin).2.2.1, ?_⟩
      have h7 := Ω.smul_chartVec_mem h4 ((hball hin).2.1 _ h5)
      rwa [smul_inv_smul₀ h4.ne'] at h7
    rwa [← he, e.left_inv hqs, e.left_inv hzs] at this
  -- the function
  let χ : ContDiffBump (e x) := ⟨r / 2, r, by positivity, by linarith⟩
  set g : E → ℝ := fun y ↦ χ y * expNegInvGlue (capHeight L k (e q) y) with hg
  have hgs : ContDiff ℝ ∞ g := χ.contDiff.mul ((expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_capHeight L k (e q)))
  have hg0 : ∀ y, y ∉ Metric.closedBall (e x) r → g y = 0 := fun y hy ↦ by
    have : χ y = 0 := χ.zero_of_le_dist (not_le.1 fun h ↦ hy h).le
    rw [hg]; simp only [this, zero_mul]
  have hKt : Metric.closedBall (e x) r ⊆ e.target := fun y hy ↦ (hball hy).2.2.1
  have hKc : IsCompact (Metric.closedBall (e x) r) := isCompact_closedBall _ _
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n (ofChart x g) := contMDiff_ofChart hKc hKt hg0 (hgs.of_le hn)
  have hfd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (ofChart x g) z := fun z ↦
    (hf z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  have hts := tsupport_ofChart_subset (x := x) hKc hKt hg0
  -- its derivative
  have hder : ∀ y w, fderiv ℝ g y w = fderiv ℝ χ y w * expNegInvGlue (capHeight L k (e q) y) +
      χ y * (deriv expNegInvGlue (capHeight L k (e q) y) * fderiv ℝ (capHeight L k (e q)) y w) := by
    intro y w
    have h1 : HasFDerivAt χ (fderiv ℝ χ y) y := (χ.contDiff (n := 1)).differentiable one_ne_zero y |>.hasFDerivAt
    have h2 : HasFDerivAt (capHeight L k (e q)) (fderiv ℝ (capHeight L k (e q)) y) y :=
      (hasFDerivAt_capHeight L k (e q) y).differentiableAt.hasFDerivAt
    have h3 := (differentiable_expNegInvGlue (capHeight L k (e q) y)).hasDerivAt.comp_hasFDerivAt y h2
    have h4 := h1.mul h3
    rw [show fderiv ℝ g y = _ from h4.fderiv]
    simp
    ring
  refine ⟨ofChart x g, hf, fun z ↦ ?_, hts.trans ?_, ?_, fun v hv ↦ ?_, fun z hz v hv ↦ ?_⟩
  · by_cases hzs : z ∈ e.source
    · rw [ofChart_of_mem hzs]
      exact mul_nonneg χ.nonneg (expNegInvGlue.nonneg _)
    · exact (ofChart_of_notMem hzs).ge
  · rintro _ ⟨y, hy, rfl⟩
    exact (hball hy).2.2.2
  · rw [ofChart_of_mem hxs]
    refine mul_pos ?_ (expNegInvGlue.pos_of_pos hqh)
    exact χ.pos_of_mem_ball (Metric.mem_ball_self hr)
  · obtain ⟨w, hw⟩ := exists_chartVec_eq_of_mem hxs v
    rw [dAt_ofChart hxs (hfd x) hw, hder]
    have h1 : fderiv ℝ χ (e x) = 0 := by
      rw [(χ.eventuallyEq_one).fderiv_eq]
      exact fderiv_const_apply 1
    have h2 : χ (e x) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    have h3 : w ∈ C.inChart x (e x) := show chartVec x (e x, w) ∈ C.carrier from hw ▸ hv
    rw [h1, h2]
    simp only [zero_apply, zero_mul, zero_add, one_mul]
    exact mul_pos (deriv_expNegInvGlue_pos hqh)
      (fderiv_capHeight_pos hL hk0 fun l hl ↦ hL1 l hl w h3)
  · by_cases hzs : z ∈ e.source
    swap
    · have : ofChart x g =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have : z ∉ tsupport (ofChart x g) := fun h ↦ by
          obtain ⟨y, hy, rfl⟩ := hts h
          exact hzs (e.map_target (hKt hy))
        exact notMem_tsupport_iff_eventuallyEq.1 this
      rw [dAt_congr this, dAt_const]
    obtain ⟨w, hw⟩ := exists_chartVec_eq_of_mem hzs v
    have hwC : w ∈ C.inChart x (e z) := show chartVec x (e z, w) ∈ C.carrier from hw ▸ hv
    rw [dAt_ofChart hzs (hfd z) hw, hder]
    have hd0 : ∀ s : ℝ, 0 ≤ deriv expNegInvGlue s := fun s ↦ expNegInvGlue.monotone.deriv_nonneg
    rcases lt_or_ge (dist (e z) (e x)) (r / 2) with h1 | h1
    · have h2 : fderiv ℝ χ (e z) = 0 := by
        have : χ =ᶠ[𝓝 (e z)] fun _ ↦ 1 := χ.eventuallyEq_one_of_mem_ball h1
        rw [this.fderiv_eq]
        exact fderiv_const_apply 1
      have h3 : e z ∈ Metric.closedBall (e x) r := by
        rw [Metric.mem_closedBall]; linarith
      rw [h2]
      simp only [zero_apply, zero_mul, zero_add]
      exact mul_nonneg χ.nonneg (mul_nonneg (hd0 _)
        (fderiv_capHeight_pos hL hk0 fun l hl ↦ (hball h3).1 l hl w hwC).le)
    · rcases le_or_gt (dist (e z) (e x)) r with h2 | h2
      · have h3 := hout z hzs hz h1 h2
        have h4 : deriv expNegInvGlue (capHeight L k (e q) (e z)) = 0 := by
          have hmin : IsMinOn expNegInvGlue univ (capHeight L k (e q) (e z)) := fun s _ ↦ by
            rw [mem_setOf_eq, expNegInvGlue.zero_of_nonpos h3]; exact expNegInvGlue.nonneg s
          exact (hmin.isLocalMin univ_mem).deriv_eq_zero
        rw [h4, expNegInvGlue.zero_of_nonpos h3]
        simp
      · have h3 : g =ᶠ[𝓝 (e z)] fun _ ↦ 0 := by
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds
            (show e z ∈ (Metric.closedBall (e x) r)ᶜ from not_le.2 h2)] with y hy using hg0 y hy
        rw [← hder, h3.fderiv_eq]
        simp

end Causal
