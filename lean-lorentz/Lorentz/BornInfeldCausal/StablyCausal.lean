import Lorentz.CauchyNotions
import Causal.CurvesExtend

/-!
# Stably causal metrics, and global time functions

Programme target T-loc-born-infeld-causal (`programme/roadmap.toml`; layer 3). **No label is marked.** « Stably causal » in Eperon–Reall–Sbierski
1802.03020 (`ghd_02_19.tex:108`, `:349`) is not defined there; it is deduced from « a global time function ».

* `Metric.IsStablyCausal n g`: some C^n metric `g'` for which every `g`-causal vector is timelike is still causal. This is the usual definition (the cones
  can be opened a little everywhere without a closed causal curve). `IsStablyCausal.isCausal_of_cones`: then so is every metric whose
  cones lie in those of `g'`.
* `TimeOrientation.IsTemporal τ T`: `T` is C¹ and `dT(v) > 0` for every future causal `v`; the paper's « global time function », `-dT^♯` being then
  timelike and future-directed. `IsTemporal.eq_or_lt_of_le`: `T` strictly increases along `≤`; `IsTemporal.hasTimeFunction`: ETT's ladder node
  `time_function`.
* `Metric.isStablyCausal_of_isTemporal`: on an open set of a vector space of finite dimension, **a metric with such a function is stably causal**, with
  `g' = g - dT ⊗ dT`, for which `T` is still one.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g`, `T` smooth | ⚠ weakened: `g` of class C^n, `T` of class C^(n+1) |
| the spacetime is an open set of `ℝ^{d+1}` | ✓ carried by `isStablyCausal_of_isTemporal` only |

## SCOPE (disclosed)

* The converse (a stably causal spacetime has a temporal function) is not proved.
* `g'` is asked one time orientation with a causal causality. On a connected manifold every other one gives the same causality or its dual, which is causal too.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **`g` is stably causal**: there is a metric `g'`, of class C^n, whose timelike cones contain the causal cones of `g`, that is causal. -/
def Metric.IsStablyCausal (n : ℕ∞ω) (g : Metric E M) : Prop :=
  ∃ (g' : Metric E M) (τ' : TimeOrientation g'), g'.IsCkMetric n ∧
    (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g.IsCausalVector v → g'.IsTimelike v) ∧ τ'.causality.IsCausal

/-- If the causal vectors of `k` are causal for `g'` and `g'` is causal, `k` is causal, `M` preconnected. -/
theorem Metric.isCausal_of_cones [PreconnectedSpace M] {g' k : Metric E M} (τ' : TimeOrientation g') (σ : TimeOrientation k)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), k.IsCausalVector v → g'.IsCausalVector v) (hc : τ'.causality.IsCausal) :
    σ.causality.IsCausal := by
  have hF : Continuous fun x ↦ g'.val x (τ'.field x) (σ.field x) := τ'.continuous_val_field.comp σ.continuous_field
  have hne : ∀ x, g'.val x (τ'.field x) (σ.field x) ≠ 0 := fun x ↦ τ'.val_field_ne_zero (h x _ (σ.timelike x).isCausalVector)
  have key : ∀ τ₂ : TimeOrientation g', τ₂.causality.IsCausal → (∀ x, g'.val x (τ₂.field x) (σ.field x) < 0) → σ.causality.IsCausal := by
    intro τ₂ h2 h3 x y hxy hyx
    have h4 := (TimeOrientation.nested_of_cones (τ₁ := σ) (τ₂ := τ₂) fun x _ ↦
      TimeOrientation.isFutureCausal_of_isCausalVector σ τ₂ (h x) (h3 x)).1
    exact h2 (h4 hxy) (h4 hyx)
  by_cases hneg : ∀ x, g'.val x (τ'.field x) (σ.field x) < 0
  · exact key τ' hc hneg
  · push Not at hneg
    obtain ⟨x₀, hx₀⟩ := hneg
    refine key τ'.reverse (by rw [TimeOrientation.reverse_causality]; exact Causal.Causality.dual_isCausal.2 hc) fun x ↦ ?_
    have hpos : 0 < g'.val x (τ'.field x) (σ.field x) := by
      by_contra hx
      obtain ⟨z, hz⟩ := mem_range_of_exists_le_of_exists_ge hF ⟨x, not_lt.1 hx⟩ ⟨x₀, hx₀⟩
      exact hne z hz
    simpa [TimeOrientation.reverse] using hpos

/-- **The usual form**: some `g'` has cones strictly wider than those of `g`, and every metric `k` whose causal cones lie in those of `g'` is causal,
for each of its time orientations; so `k` has no closed timelike curve. `k = g` in particular. -/
theorem Metric.IsStablyCausal.isCausal_of_cones [PreconnectedSpace M] {n : ℕ∞ω} {g : Metric E M} (h : g.IsStablyCausal n) :
    ∃ g' : Metric E M, g'.IsCkMetric n ∧ (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), g.IsCausalVector v → g'.IsTimelike v) ∧
      ∀ (k : Metric E M) (σ : TimeOrientation k), (∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), k.IsCausalVector v → g'.IsCausalVector v) →
        σ.causality.IsCausal := by
  obtain ⟨g', τ', hn, h1, h2⟩ := h
  exact ⟨g', hn, h1, fun k σ hk ↦ Metric.isCausal_of_cones τ' σ hk h2⟩

/-- A stably causal metric is causal. -/
theorem Metric.IsStablyCausal.isCausal [PreconnectedSpace M] {n : ℕ∞ω} {g : Metric E M} (h : g.IsStablyCausal n)
    (τ : TimeOrientation g) : τ.causality.IsCausal := by
  obtain ⟨g', -, h1, h2⟩ := h.isCausal_of_cones
  exact h2 g τ fun x v hv ↦ (h1 x v hv).isCausalVector

/-! ### Temporal functions -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} {T : M → ℝ}

/-- **`T` is a global time function** of the time-oriented metric `g`, in the sense of a C¹ function with `dT(v) > 0` for every future causal vector. -/
structure IsTemporal (τ : TimeOrientation g) (T : M → ℝ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T
  pos : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v

/-- **`T` strictly increases along `≤`.** -/
theorem IsTemporal.eq_or_lt_of_le (h : τ.IsTemporal T) {U : Opens M} {x y : M} (hxy : τ.causality.le U x y) : x = y ∨ T x < T y := by
  refine hxy.imp And.left fun H ↦ ?_
  have key : ∀ {a b : M}, τ.CausalStep U a b → T a < T b := fun ⟨_, hγ⟩ ↦
    hγ.lt_of_mfderiv_pos (fun z _ ↦ h.contMDiff.mdifferentiable one_ne_zero z) fun z _ v hv ↦ h.pos z v hv
  clear hxy
  induction H with
  | single H => exact key H
  | tail _ H ih => exact ih.trans (key H)

theorem IsTemporal.hasTimeFunction (h : τ.IsTemporal T) : τ.causality.HasTimeFunction :=
  ⟨T, h.contMDiff.continuous, fun _ _ hxy hne ↦ (h.eq_or_lt_of_le hxy).resolve_left hne⟩

theorem IsTemporal.isCausal (h : τ.IsTemporal T) : τ.causality.IsCausal := h.hasTimeFunction.isCausal

/-- A causal vector is not in the kernel of `dT`. -/
theorem IsTemporal.ne_zero (h : τ.IsTemporal T) {x : M} {v : TangentSpace 𝓘(ℝ, E) x} (hv : g.IsCausalVector v) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v : ℝ) ≠ 0 := by
  rcases lt_or_gt_of_ne (τ.val_field_ne_zero hv) with h1 | h1
  · exact (h.pos x v ⟨hv, h1⟩).ne'
  · intro h0
    have h2 := h.pos x (-v) ⟨⟨neg_ne_zero.2 hv.1, by simpa using hv.2⟩, by simpa using h1⟩
    have h3 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x (-v) : ℝ) = -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x v : ℝ) := map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x) v
    rw [h3, h0, neg_zero] at h2
    exact lt_irrefl _ h2

end TimeOrientation

/-! ### `g - dT ⊗ dT` -/

/-- If no causal vector of the Lorentzian form `B` is in the kernel of `p`, then `B - p ⊗ p` is Lorentzian. -/
theorem IsLorentzForm.sub_smulRight [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ} (hB : IsLorentzForm B) {p : E →L[ℝ] ℝ}
    (hp : ∀ v ≠ 0, B v v ≤ 0 → p v ≠ 0) : IsLorentzForm (B - p.smulRight p) := by
  have e : ∀ v w, (B - p.smulRight p) v w = B v w - p v * p w := fun v w ↦ by simp
  obtain ⟨t, ht, -⟩ := hB.signature
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hpos : ∀ v, p v = 0 → v ≠ 0 → 0 < B v v := fun v h0 hv ↦ not_le.1 fun h ↦ hp v hv h h0
  set n := B.inverse (-p) with hn
  have hBn : ∀ w, B n w = -p w := fun w ↦ congrArg (fun L : E →L[ℝ] ℝ ↦ L w) (hB.isInvertible.self_apply_inverse (-p))
  have hpn : 0 < p n := by
    rcases lt_trichotomy (p n) 0 with h | h | h
    · exfalso
      have h1 : p (p n • t - p t • n) = 0 := by simp; ring
      have h2 : B (p n • t - p t • n) (p n • t - p t • n) = p n ^ 2 * B t t + p n * p t ^ 2 := by
        simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hB.symm t n, hBn]; ring
      have h3 : B (p n • t - p t • n) (p n • t - p t • n) < 0 := by
        rw [h2]; nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_neg h) ht, mul_nonneg (neg_nonneg.2 h.le) (sq_nonneg (p t))]
      exact hp _ (fun h0 ↦ by rw [h0] at h3; simp at h3) h3.le h1
    · exfalso
      have h1 : n = 0 := by
        by_contra h0
        have := hpos n h h0
        rw [hBn, h] at this
        simp at this
      have := hBn t
      rw [h1] at this
      exact hp t ht0 ht.le (by simpa using this)
    · exact h
  refine ⟨fun v w ↦ by rw [e, e, hB.symm v w, mul_comm], n, ?_, fun v hv hv0 ↦ ?_⟩
  · rw [e, hBn]; nlinarith
  · rw [e, hBn] at hv
    have h1 : p v = 0 := by
      have : (1 + p n) * p v = 0 := by linear_combination -hv
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    rw [e, h1]; simpa using hpos v h1 hv0

/-- If `X`, `v` are in one causal cone of `B`, `X` timelike, and `p(X) > 0 > p(v)`, a positive combination of them is timelike and in the kernel of `p`. -/
private theorem exists_neg_of_mem_ker {B : E →L[ℝ] E →L[ℝ] ℝ} {p : E →L[ℝ] ℝ} (hs : ∀ v w, B v w = B w v) {X v : E} (hX : B X X < 0)
    (hv : B v v ≤ 0) (hXv : B X v < 0) (hpX : 0 < p X) (hpv : p v < 0) : ∃ w, p w = 0 ∧ B w w < 0 := by
  refine ⟨p X • v - p v • X, by simp; ring, ?_⟩
  have h7 : B (p X • v - p v • X) (p X • v - p v • X) = p X ^ 2 * B v v - 2 * (p X * p v) * B X v + p v ^ 2 * B X X := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hs v X]; ring
  rw [h7]
  have h8 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (p X)) hv
  have h9 := mul_neg_of_pos_of_neg (sq_pos_of_neg hpv) hX
  have h10 := mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hpX hpv) hXv
  linarith

section Open

variable [FiniteDimensional ℝ E] {U : Opens E} {g : Metric E U} {τ : TimeOrientation g}

/-- **A metric with a global time function is stably causal**: `g' = g - dT ⊗ dT`. -/
theorem Metric.isStablyCausal_of_isTemporal {n : ℕ∞ω} (hg : g.IsCkMetric n) {T : U → ℝ} (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (n + 1) T)
    (h : τ.IsTemporal T) : g.IsStablyCausal n := by
  let p : U → E →L[ℝ] ℝ := fun x ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x
  -- `p` is of class C^n
  have hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] ℝ) n p := by
    intro x
    haveI : Nonempty U := ⟨x⟩
    have hs := U.isOpen
    let F : E → ℝ := Function.extend Subtype.val T 0
    have hF : ∀ y : U, F y = T y := fun y ↦ Subtype.val_injective.extend_apply _ _ _
    have h1 : ContDiffOn ℝ (n + 1) F U := fun y hy ↦
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_subtype_iff (U := U) (x := ⟨y, hy⟩)).1
        ((hT ⟨y, hy⟩).congr_of_eventuallyEq (Eventually.of_forall hF)))).contDiffWithinAt
    have h2 : ∀ y : U, p y = fderiv ℝ F y := fun y ↦ by
      have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y.1 :=
        ((h1.contDiffAt (hs.mem_nhds y.2)).differentiableAt (by simp)).mdifferentiableAt
      have h4 := mfderiv_comp y h3 (contMDiff_subtype_val (n := 1).mdifferentiable one_ne_zero y)
      have h5 : F ∘ Subtype.val = T := funext hF
      rw [h5, mfderiv_eq_fderiv] at h4
      refine ContinuousLinearMap.ext fun v ↦ ?_
      refine (congrArg (fun A : E →L[ℝ] ℝ ↦ A v) h4).trans ?_
      exact congrArg (fderiv ℝ F y.1) (mfderiv_opens_val U y v)
    have h6 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] ℝ) n (fun y : U ↦ fderiv ℝ F y) x :=
      contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2
        ((h1.fderiv_of_isOpen hs le_rfl).contDiffAt (hs.mem_nhds x.2)))
    rwa [show p = fun y : U ↦ fderiv ℝ F y from funext h2]
  let G : U → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ g.form x - (p x).smulRight (p x)
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) n G := by
    have h1 : ContDiff ℝ n fun q : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦ q.1 - q.2.smulRight q.2 :=
      contDiff_fst.sub (contDiff_snd.smulRight contDiff_snd)
    exact h1.contMDiff.comp (((g.isCkMetric_iff_contMDiff_form n).1 hg).prodMk_space hp)
  have h0 : ∀ (x : U) (v : E), v ≠ 0 → g.form x v v ≤ 0 → p x v ≠ 0 := fun x v hv hv' ↦ h.ne_zero (x := x) ⟨hv, hv'⟩
  have hL : ∀ x, IsLorentzForm (G x) := fun x ↦ (g.isLorentzForm_form x).sub_smulRight (h0 x)
  have e : ∀ x (v w : E), G x v w = g.form x v w - p x v * p x w := fun x v w ↦ by simp [G]
  have hX : ∀ x, g.form x (τ.field x : E) (τ.field x : E) < 0 := fun x ↦ τ.timelike x
  have hpX : ∀ x, 0 < p x (τ.field x) := fun x ↦ h.pos x _ (τ.isFutureTimelike_field x).isFutureCausal
  let g' : Metric E U := Metric.ofForm U G hL hG.continuous
  let τ' : TimeOrientation g' := TimeOrientation.ofField τ.field τ.continuous_field_opens_model fun x ↦ by
    change G x _ _ < 0
    rw [e]; nlinarith [hX x, mul_self_nonneg (p x (τ.field x))]
  refine ⟨g', τ', (Metric.ofForm_isCkMetric_iff _ _ _ n).2 hG, fun x v hv ↦ ?_, ?_⟩
  · change G x v v < 0
    have h1 : g.form x v v ≤ 0 := hv.2
    rw [e]
    have := mul_self_pos.2 (h0 x v hv.1 h1)
    linarith
  · refine TimeOrientation.IsTemporal.isCausal (T := T) ⟨h.contMDiff, fun x v hv ↦ ?_⟩
    change 0 < p x v
    have hv0 : (v : E) ≠ 0 := hv.1.1
    have h1 : G x v v ≤ 0 := hv.1.2
    have h2 : G x (τ.field x) v < 0 := hv.2
    have h3 : G x (τ.field x) (τ.field x) < 0 := τ'.timelike x
    by_contra hn
    rcases lt_or_eq_of_le (not_lt.1 hn) with h4 | h4
    · obtain ⟨w, h5, h6⟩ := exists_neg_of_mem_ker (hL x).symm h3 h1 h2 (hpX x) h4
      rw [e, h5] at h6
      exact h0 x w (fun h7 ↦ by rw [h7] at h6; simp at h6) (by linarith) h5
    · rw [e, h4] at h1
      exact h0 x v hv0 (by linarith) h4

end Open

end Lorentz
