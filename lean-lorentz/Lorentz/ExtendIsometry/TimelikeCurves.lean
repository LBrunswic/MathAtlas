import Lorentz.GloballyHyperbolic
import Lorentz.Geodesic

/-!
# Piecewise smooth timelike curves without end points, and the Cauchy surfaces they define

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked.

Sbierski does not define a Cauchy surface. His proofs use that every inextendible **timelike** curve meets it
exactly once (`Maximal_GHD2.tex:473, 502, 699, 767`), which is O'Neill's definition (Ch. 14, Def. 28; number
from memory). ETT's
(`Causal.Causality.IsCauchySurface`) counts all the inextensible **causal** curves, which are only continuous.
Here the first notion, which asks less; so a theorem with this hypothesis holds for both (OQ-114, OQ-184).

* `TimeOrientation.IsTimelikeSegment`, `IsPiecewiseTimelike`: future-directed timelike curves, piecewise C^n, over
  an interval. `IsPiecewiseTimelike.lt_of_lt`, `chronalCurveOn`: they are chronal curves of ETT.
* `IsFutureEnd`, `IsPastEnd`: the end points. `TimeOrientation.IsInextendibleTimelike n W I c`: a timelike curve of
  the open `W` without end point in `W`.
* `TimeOrientation.IsTimelikeCauchyOn n W S`: each of them meets `S` in exactly one point.
* `TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn`: **a Cauchy surface of ETT is one for timelike
  curves**, by `IsInextendibleTimelike.inextensible`.
* `IsInextendibleTimelike.component`: the component of such a curve in an open `U ⊆ W` is one of `U`.
* `IsPiecewiseTimelike.exists_glue`: concatenation.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric smooth | ⚠ weakened: continuous |
| the curves piecewise smooth | ⚠ weakened: piecewise C^n, `n ≠ 0`; `n = ∞` is the paper's |
| Hausdorff | ✓ carried in `component` only |

## SCOPE (disclosed)

* Only future-directed curves are counted. A past-directed one is a future-directed one run backwards, with the
  same points.
* « Exactly one point » is about points and not times. On a causal spacetime this is the same.
* That a Cauchy surface for timelike curves is one of ETT, for a spacelike hypersurface, is
  `Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff` (`Lorentz.CauchyNotions`), for a C² metric and a globally
  hyperbolic `W`; for a surface with a null piece it is false (`nullStep_not_isCauchySurface`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff Interval

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- The classes of the package: `m ≠ 0` and `m + 1 ≤ n` give `2 ≤ n`. -/
theorem two_le_of_succ_le {m : ℕ∞} (hm : m ≠ 0) {n : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) : 2 ≤ n := by
  refine le_trans ?_ hmn
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num]
  exact add_le_add_left (by exact_mod_cast Order.one_le_iff_ne_zero.2 hm) 1

theorem three_le_of_succ_le {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n)
    (hk : n + 1 ≤ k) : 3 ≤ k := by
  refine le_trans ?_ hk
  rw [show (3 : ℕ∞ω) = 2 + 1 by norm_num]
  exact add_le_add_left (two_le_of_succ_le hm hmn) 1

/-! ### End points -/

/-- `y` is a **future end point** of the curve `c` over `I`: `c(t)` tends to `y` as `t` increases in `I`. -/
def IsFutureEnd {X : Type*} [TopologicalSpace X] (I : Set ℝ) (c : ℝ → X) (y : X) : Prop :=
  ∀ O ∈ 𝓝 y, ∃ t ∈ I, ∀ s ∈ I, t ≤ s → c s ∈ O

/-- `y` is a **past end point** of the curve `c` over `I`: `c(t)` tends to `y` as `t` decreases in `I`. -/
def IsPastEnd {X : Type*} [TopologicalSpace X] (I : Set ℝ) (c : ℝ → X) (y : X) : Prop :=
  ∀ O ∈ 𝓝 y, ∃ t ∈ I, ∀ s ∈ I, s ≤ t → c s ∈ O

section Ends

variable {X : Type*} [TopologicalSpace X] {I J : Set ℝ} {c : ℝ → X} {y : X}

theorem isFutureEnd_neg : IsFutureEnd (-I) (fun t ↦ c (-t)) y ↔ IsPastEnd I c y := by
  constructor
  · intro h O hO
    obtain ⟨t, ht, h1⟩ := h O hO
    exact ⟨-t, ht, fun s hs hst ↦ by
      have := h1 (-s) (by simpa using hs) (by linarith)
      simpa using this⟩
  · intro h O hO
    obtain ⟨t, ht, h1⟩ := h O hO
    exact ⟨-t, by simpa using ht, fun s hs hst ↦ h1 (-s) hs (by linarith)⟩

/-- **The component of a curve in an open set** `U` ends only where the curve ends: if the component `J` of
`I ∩ c⁻¹(U)` at `t₀` has the future end point `y ∈ U`, then `c` over `I` has it. -/
theorem IsFutureEnd.of_ordConnectedComponent [T2Space X] (hI : I.OrdConnected) (hc : ContinuousOn c I)
    {U : Set X} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ht₀U : c t₀ ∈ U) (hy : y ∈ U)
    (h : IsFutureEnd (ordConnectedComponent (I ∩ c ⁻¹' U) t₀) c y) : IsFutureEnd I c y := by
  set J := ordConnectedComponent (I ∩ c ⁻¹' U) t₀ with hJ
  have hJI : J ⊆ I ∩ c ⁻¹' U := ordConnectedComponent_subset
  have hJo : J.OrdConnected := inferInstance
  have ht₀J : t₀ ∈ J := self_mem_ordConnectedComponent.2 ⟨ht₀, ht₀U⟩
  by_cases hcof : ∀ i ∈ I, ∃ j ∈ J, i ≤ j
  · intro O hO
    obtain ⟨t, ht, h1⟩ := h O hO
    refine ⟨t, (hJI ht).1, fun s hs hst ↦ ?_⟩
    obtain ⟨j, hj, hsj⟩ := hcof s hs
    exact h1 s (hJo.out ht hj ⟨hst, hsj⟩) hst
  · exfalso
    push Not at hcof
    obtain ⟨i, hi, hiJ⟩ := hcof
    have hbdd : BddAbove J := ⟨i, fun j hj ↦ (hiJ j hj).le⟩
    set b := sSup J with hb
    have hJb : ∀ j ∈ J, j ≤ b := fun j hj ↦ le_csSup hbdd hj
    have hbi : b ≤ i := csSup_le ⟨t₀, ht₀J⟩ fun j hj ↦ (hiJ j hj).le
    have hbI : b ∈ I := hI.out ht₀ hi ⟨hJb _ ht₀J, hbi⟩
    -- `c b = y`
    have hcb : c b = y := by
      by_contra hne
      obtain ⟨A, B, hA, hB, hbA, hyB, hAB⟩ := t2_separation hne
      obtain ⟨t, ht, h1⟩ := h B (hB.mem_nhds hyB)
      have h2 := hc b hbI (hA.mem_nhds hbA)
      obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
      obtain ⟨j, hj, hjb⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀J⟩ (show b - ε < sSup J by linarith)
      have h4 : max j t ∈ J := by rcases max_choice j t with h | h <;> rw [h] <;> assumption
      refine Set.disjoint_left.1 hAB (h3 ⟨?_, (hJI h4).1⟩) (h1 _ h4 (le_max_right _ _))
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_left j t], by linarith [hJb _ h4]⟩
    -- so `c` stays in `U` beyond `b`
    have hbU : c b ∈ U := hcb ▸ hy
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hc b hbI (hU.mem_nhds hbU))
    have hseg : ∀ r ∈ Icc t₀ i, r < b + ε → r ∈ I ∩ c ⁻¹' U := by
      intro r hr hrb
      rcases lt_or_ge r b with h4 | h4
      · obtain ⟨j, hj, hjb⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀J⟩ h4
        exact hJI (hJo.out ht₀J hj ⟨hr.1, hjb.le⟩)
      · refine ⟨hI.out ht₀ hi hr, h3 ⟨?_, hI.out ht₀ hi hr⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
    have hmem : ∀ r ∈ Icc t₀ i, r < b + ε → r ∈ J := by
      intro r hr hrb
      refine mem_ordConnectedComponent.2 fun x hx ↦ ?_
      rw [uIcc_of_le hr.1] at hx
      exact hseg x ⟨hx.1, hx.2.trans hr.2⟩ (hx.2.trans_lt hrb)
    have hbJ : b ∈ J := hmem b ⟨hJb _ ht₀J, hbi⟩ (by linarith)
    have hlt : b < i := hiJ b hbJ
    have h5 := hmem (min i (b + ε / 2)) ⟨le_min (hiJ _ ht₀J).le (by linarith [hJb _ ht₀J]),
      min_le_left _ _⟩ ((min_le_right _ _).trans_lt (by linarith))
    have h6 := hJb _ h5
    have h7 : b < min i (b + ε / 2) := lt_min hlt (by linarith)
    linarith

theorem IsPastEnd.of_ordConnectedComponent [T2Space X] (hI : I.OrdConnected) (hc : ContinuousOn c I)
    {U : Set X} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ht₀U : c t₀ ∈ U) (hy : y ∈ U)
    (h : IsPastEnd (ordConnectedComponent (I ∩ c ⁻¹' U) t₀) c y) : IsPastEnd I c y := by
  have h0 : -ordConnectedComponent (I ∩ c ⁻¹' U) t₀ =
      ordConnectedComponent (-I ∩ (fun t ↦ c (-t)) ⁻¹' U) (-t₀) := by
    ext r
    rw [Set.mem_neg, mem_ordConnectedComponent, mem_ordConnectedComponent]
    have h1 : ∀ r : ℝ, [[-t₀, r]] = -[[t₀, -r]] := fun r ↦ by
      rw [Set.neg_uIcc, neg_neg]
    rw [h1]
    constructor
    · intro h x hx
      have := h (Set.mem_neg.1 hx)
      exact ⟨by simpa using this.1, by simpa using this.2⟩
    · intro h x hx
      have := h (show -x ∈ -[[t₀, -r]] by rw [Set.mem_neg, neg_neg]; exact hx)
      simpa using this
  rw [← isFutureEnd_neg] at h ⊢
  rw [h0] at h
  refine IsFutureEnd.of_ordConnectedComponent (t₀ := -t₀)
    ⟨fun x hx y hy z hz ↦ hI.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩ ?_ hU (by simpa using ht₀)
    (by simpa using ht₀U) hy h
  exact hc.comp continuous_neg.continuousOn fun x hx ↦ hx

/-- An end point depends only on the last part of the curve. -/
theorem IsFutureEnd.of_tail {c' : ℝ → X} (h : IsFutureEnd I c y) (hJI : J ⊆ I) {j : ℝ} (hj : j ∈ J)
    (htail : ∀ s ∈ I, j ≤ s → s ∈ J) (heq : EqOn c' c J) : IsFutureEnd J c' y := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  have h2 : max j t ∈ I := by
    rcases max_choice j t with h | h <;> rw [h]
    exacts [hJI hj, ht]
  exact ⟨max j t, htail _ h2 (le_max_left _ _), fun s hs hst ↦ by
    rw [heq hs]; exact h1 s (hJI hs) ((le_max_right _ _).trans hst)⟩

theorem IsPastEnd.of_tail {c' : ℝ → X} (h : IsPastEnd I c y) (hJI : J ⊆ I) {j : ℝ} (hj : j ∈ J)
    (htail : ∀ s ∈ I, s ≤ j → s ∈ J) (heq : EqOn c' c J) : IsPastEnd J c' y := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  have h2 : min j t ∈ I := by
    rcases min_choice j t with h | h <;> rw [h]
    exacts [hJI hj, ht]
  exact ⟨min j t, htail _ h2 (min_le_left _ _), fun s hs hst ↦ by
    rw [heq hs]; exact h1 s (hJI hs) (hst.trans (min_le_right _ _))⟩

/-- Conversely, the end points of the last part are those of the curve. -/
theorem IsFutureEnd.of_subset {c' : ℝ → X} (h : IsFutureEnd J c' y) (hJI : J ⊆ I)
    (htail : ∀ j ∈ J, ∀ s ∈ I, j ≤ s → s ∈ J) (heq : EqOn c' c J) : IsFutureEnd I c y := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  exact ⟨t, hJI ht, fun s hs hst ↦ by
    have h2 := htail t ht s hs hst; rw [← heq h2]; exact h1 s h2 hst⟩

theorem IsPastEnd.of_subset {c' : ℝ → X} (h : IsPastEnd J c' y) (hJI : J ⊆ I)
    (htail : ∀ j ∈ J, ∀ s ∈ I, s ≤ j → s ∈ J) (heq : EqOn c' c J) : IsPastEnd I c y := fun O hO ↦ by
  obtain ⟨t, ht, h1⟩ := h O hO
  exact ⟨t, hJI ht, fun s hs hst ↦ by
    have h2 := htail t ht s hs hst; rw [← heq h2]; exact h1 s h2 hst⟩

end Ends

/-! ### Timelike curves -/

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g) (n : ℕ∞ω)

/-- `c` is a **timelike segment of class C^n** over `[a, b]`: C^n, with a timelike future-directed velocity at
every point, one-sided at the ends. -/
def IsTimelikeSegment (c : ℝ → M) (a b : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c (Icc a b) ∧
    ∀ t ∈ Icc a b, τ.IsFutureTimelike (Metric.velocityOn (E := E) c (Icc a b) t)

/-- `c` is a **future-directed timelike curve, piecewise of class C^n**, over the interval `I`: on each side
of each `t ∈ I`, `c` is a timelike segment near `t`. By compactness there are finitely many breaks on each
segment contained in `I`. -/
structure IsPiecewiseTimelike (I : Set ℝ) (c : ℝ → M) : Prop where
  ordConnected : I.OrdConnected
  left : ∀ t ∈ I, ∀ r ∈ I, r < t → ∃ a ∈ Ico r t, τ.IsTimelikeSegment n c a t
  right : ∀ t ∈ I, ∀ r ∈ I, t < r → ∃ b ∈ Ioc t r, τ.IsTimelikeSegment n c t b

/-- `c` over `I` is an **inextendible timelike curve of the open set `W`**, piecewise of class C^n and
future-directed: a non-empty timelike curve of `W` without a future or a past end point in `W`. (O'Neill,
Ch. 5 and 14. The past-directed ones are these, run backwards.) -/
structure IsInextendibleTimelike (W : Opens M) (I : Set ℝ) (c : ℝ → M) : Prop
    extends τ.IsPiecewiseTimelike n I c where
  nonempty : I.Nonempty
  mapsTo : MapsTo c I W
  not_isFutureEnd : ∀ y ∈ W, ¬ IsFutureEnd I c y
  not_isPastEnd : ∀ y ∈ W, ¬ IsPastEnd I c y

/-- `S` is a **Cauchy surface of the open set `W`, in the sense of timelike curves**: every inextendible
timelike curve of `W`, piecewise of class C^n, meets `S` in exactly one point. For `n = ∞` it is O'Neill's
definition (14.28), and what Sbierski's proofs use (`Maximal_GHD2.tex:502, 767`; he gives no definition). -/
def IsTimelikeCauchyOn (W : Opens M) (S : Set M) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), τ.IsInextendibleTimelike n W I c → ∃! x, x ∈ c '' I ∩ S

variable {τ n} {W U : Opens M} {I I' : Set ℝ} {c c' : ℝ → M} {a b : ℝ}

theorem IsTimelikeSegment.of_le {m : ℕ∞ω} (h : τ.IsTimelikeSegment n c a b) (hmn : m ≤ n) :
    τ.IsTimelikeSegment m c a b := ⟨h.1.of_le hmn, h.2⟩

theorem IsPiecewiseTimelike.of_le {m : ℕ∞ω} (h : τ.IsPiecewiseTimelike n I c) (hmn : m ≤ n) :
    τ.IsPiecewiseTimelike m I c :=
  ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.of_le hmn⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ h ↦ ⟨h.1, h.2.of_le hmn⟩⟩

/-- The fewer the curves, the weaker the notion: a Cauchy surface for the class C^m is one for C^n, `m ≤ n`. -/
theorem IsTimelikeCauchyOn.of_le {m : ℕ∞ω} {S : Set M} (h : τ.IsTimelikeCauchyOn m W S) (hmn : m ≤ n) :
    τ.IsTimelikeCauchyOn n W S := fun I c hc ↦
  h I c ⟨hc.toIsPiecewiseTimelike.of_le hmn, hc.nonempty, hc.mapsTo, hc.not_isFutureEnd,
    hc.not_isPastEnd⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem velocityOn_comp_affine_of_mdifferentiable {J : Set ℝ} (k d : ℝ) {s : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J (k * s + d))
    (hs : UniqueDiffWithinAt ℝ ((fun s ↦ k * s + d) ⁻¹' J) s) :
    (Metric.velocityOn (E := E) (fun s ↦ c (k * s + d)) ((fun s ↦ k * s + d) ⁻¹' J) s : E) =
      k • (Metric.velocityOn (E := E) c J (k * s + d) : E) := by
  have h1 : HasDerivWithinAt (fun s : ℝ ↦ k * s + d) k ((fun s ↦ k * s + d) ⁻¹' J) s := by
    simpa using (((hasDerivAt_id s).const_mul k).add_const d).hasDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (f := fun s : ℝ ↦ k * s + d) s hc.hasMFDerivWithinAt
    h1.hasFDerivWithinAt.hasMFDerivWithinAt (mapsTo_preimage _ _)
  refine Metric.velocityOn_of_hasMFDerivWithinAt hs (h2.congr_mfderiv ?_)
  ext
  let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J (k * s + d)
  change A (ContinuousLinearMap.toSpanSingleton ℝ k (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ (k • A 1) (1 : ℝ)
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    one_smul, ← map_smul, smul_eq_mul, mul_one]

/-- A timelike segment with an affine reparametrisation of positive speed. -/
theorem IsTimelikeSegment.comp_affine (hn : n ≠ 0) (hab : a < b) (h : τ.IsTimelikeSegment n c a b) {k d : ℝ}
    (hk : 0 < k) : τ.IsTimelikeSegment n (fun s ↦ c (k * s + d)) ((a - d) / k) ((b - d) / k) := by
  have h0 : (fun s ↦ k * s + d) ⁻¹' Icc a b = Icc ((a - d) / k) ((b - d) / k) := by
    ext s
    simp only [mem_preimage, mem_Icc, div_le_iff₀ hk, le_div_iff₀ hk]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlt : (a - d) / k < (b - d) / k := div_lt_div_of_pos_right (by linarith) hk
  rw [IsTimelikeSegment, ← h0]
  refine ⟨h.1.comp (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_preimage _ _), fun s hs ↦ ?_⟩
  have h1 := velocityOn_comp_affine_of_mdifferentiable (E := E) (J := Icc a b) k d (s := s)
    ((h.1 _ hs).mdifferentiableWithinAt hn) (by rw [h0] at hs ⊢; exact uniqueDiffOn_Icc hlt s hs)
  have h2 := (h.2 _ hs).smul hk
  exact (iff_of_eq (congrArg (fun a : E ↦ τ.IsFutureTimelike (x := c (k * s + d)) a) h1)).2 h2

/-- A timelike segment of `W` is a chronal curve, in lean-causal's sense. -/
theorem IsTimelikeSegment.chronalCurveOn (hn : n ≠ 0) (hab : a < b) (h : τ.IsTimelikeSegment n c a b)
    (hW : MapsTo c (Icc a b) W) : τ.causality.ChronalCurveOn W c a b := by
  have hk : 0 < b - a := by linarith
  have h1 := h.comp_affine hn hab (d := a) hk
  rw [sub_self, zero_div, div_self hk.ne'] at h1
  have h2 : IsArc (fun v ↦ τ.IsFutureTimelike v) W (fun s ↦ c ((b - a) * s + a)) (c a) (c b) :=
    ⟨h1.1.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn),
      fun t ht ↦ hW ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, h1.2, by simp, by simp⟩
  have h3 : Causal.CurveOn τ.causality.lt W (fun s ↦ c ((b - a) * s + a)) ((b - a)⁻¹ * a + -((b - a)⁻¹ * a))
      ((b - a)⁻¹ * b + -((b - a)⁻¹ * a)) := by
    have e1 : (b - a)⁻¹ * a + -((b - a)⁻¹ * a) = 0 := by ring
    have e2 : (b - a)⁻¹ * b + -((b - a)⁻¹ * a) = 1 := by field_simp; ring
    rw [e1, e2]; exact h2.chronalCurveOn
  have h4 := Causal.CurveOn.comp_affine (inv_pos.2 hk) h3
  have h5 : ∀ s, (b - a) * ((b - a)⁻¹ * s + -((b - a)⁻¹ * a)) + a = s := fun s ↦ by
    rw [mul_add, mul_inv_cancel_left₀ hk.ne', mul_neg, mul_inv_cancel_left₀ hk.ne']; ring
  exact h4.congr fun s _ ↦ congrArg c (h5 s)

/-- **A piecewise timelike curve of `W` is a chronal curve of `W`** over every segment. -/
theorem IsPiecewiseTimelike.chronalCurveOn (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c)
    (hW : MapsTo c I W) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) :
    τ.causality.ChronalCurveOn W c s s' := by
  have hsub := h.ordConnected.out hs hs'
  refine ⟨fun t ht ↦ hW (hsub ht), fun t ht O hO htO ↦ ?_⟩
  have hr := τ.causality.isRelFamily_lt
  -- the left side of `t`
  have hl : ∃ a < t, ∀ x ∈ Icc s s', ∀ y ∈ Icc s s', a < x → x < y → y ≤ t →
      τ.causality.lt O (c x) (c y) := by
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact ⟨t - 1, by linarith, fun x hx y hy _ h2 h3 ↦ by linarith [hx.1]⟩
    · obtain ⟨a, ha, h1⟩ := h.left t (hsub ht) s hs h0
      obtain ⟨a', u, ha', hu, h2⟩ := (h1.chronalCurveOn hn ha.2 (W := W) fun r hr ↦
        hW (hsub ⟨ha.1.trans hr.1, hr.2.trans ht.2⟩)).rel t ⟨ha.2.le, le_rfl⟩ O hO htO
      refine ⟨max a a', max_lt ha.2 ha', fun x hx y hy h3 h4 h5 ↦ ?_⟩
      have h6 := (le_max_left a a').trans_lt h3
      exact h2 x ⟨h6.le, h4.le.trans h5⟩ y ⟨(h6.trans h4).le, h5⟩ ((le_max_right a a').trans_lt h3) h4
        (h5.trans_lt hu)
  have hrt : ∃ b > t, ∀ x ∈ Icc s s', ∀ y ∈ Icc s s', t ≤ x → x < y → y < b →
      τ.causality.lt O (c x) (c y) := by
    rcases eq_or_lt_of_le ht.2 with h0 | h0
    · exact ⟨t + 1, by linarith, fun x hx y hy h1 h2 _ ↦ by linarith [hy.2]⟩
    · obtain ⟨b, hb, h1⟩ := h.right t (hsub ht) s' hs' h0
      obtain ⟨l, b', hl, hb', h2⟩ := (h1.chronalCurveOn hn hb.1 (W := W) fun r hr ↦
        hW (hsub ⟨ht.1.trans hr.1, hr.2.trans hb.2⟩)).rel t ⟨le_rfl, hb.1.le⟩ O hO htO
      refine ⟨min b b', lt_min hb.1 hb', fun x hx y hy h3 h4 h5 ↦ ?_⟩
      have h6 := h5.trans_le (min_le_left b b')
      exact h2 x ⟨h3, (h4.trans h6).le⟩ y ⟨h3.trans h4.le, h6.le⟩ (hl.trans_le h3) h4
        (h5.trans_le (min_le_right b b'))
  obtain ⟨a, ha, h1⟩ := hl
  obtain ⟨b, hb, h2⟩ := hrt
  refine ⟨a, b, ha, hb, fun x hx y hy h3 h4 h5 ↦ ?_⟩
  rcases le_or_gt y t with h6 | h6
  · exact h1 x hx y hy h3 h4 h6
  · rcases lt_or_ge x t with h7 | h7
    · exact τ.causality.lt_trans (h1 x hx t ht h3 h7 le_rfl) (h2 t ht y hy le_rfl h6 h5)
    · exact h2 x hx y hy h7 h4 h5

theorem IsPiecewiseTimelike.lt_of_lt (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c) (hW : MapsTo c I W)
    {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) (hss' : s < s') : τ.causality.lt W (c s) (c s') :=
  (h.chronalCurveOn hn hW hs hs').lt_of_lt le_rfl hss' le_rfl

theorem IsPiecewiseTimelike.causalCurveIn (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c)
    (hW : MapsTo c I W) (hI : I.Nonempty) : τ.causality.CausalCurveIn W I c :=
  ⟨hI, h.ordConnected, fun _ hs _ hs' ↦ (h.chronalCurveOn hn hW hs hs').causalCurveOn⟩

theorem IsPiecewiseTimelike.continuousOn (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c) :
    ContinuousOn c I := by
  intro t ht
  -- one side at a time
  have hL : ContinuousWithinAt c (I ∩ Iic t) t := by
    by_cases h0 : ∃ r ∈ I, r < t
    · obtain ⟨r, hr, hrt⟩ := h0
      have h1 := Causal.CurveOn.continuousOn τ.causality.isRelFamily_lt
        (h.chronalCurveOn hn (W := ⊤) (fun _ _ ↦ trivial) hr ht) t ⟨hrt.le, le_rfl⟩
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with x hx hx'
      exact ⟨le_of_lt hx', hx.2⟩
    · push Not at h0
      refine continuousWithinAt_singleton.mono fun x hx ↦ ?_
      exact le_antisymm hx.2 (h0 x hx.1)
  have hR : ContinuousWithinAt c (I ∩ Ici t) t := by
    by_cases h0 : ∃ r ∈ I, t < r
    · obtain ⟨r, hr, hrt⟩ := h0
      have h1 := Causal.CurveOn.continuousOn τ.causality.isRelFamily_lt
        (h.chronalCurveOn hn (W := ⊤) (fun _ _ ↦ trivial) ht hr) t ⟨le_rfl, hrt.le⟩
      refine h1.mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hrt)] with x hx hx'
      exact ⟨hx.2, le_of_lt hx'⟩
    · push Not at h0
      refine continuousWithinAt_singleton.mono fun x hx ↦ ?_
      exact le_antisymm (h0 x hx.1) hx.2
  refine (hL.union hR).mono fun x hx ↦ ?_
  rcases le_total x t with h1 | h1
  exacts [.inl ⟨hx, h1⟩, .inr ⟨hx, h1⟩]

/-- **A causal curve without end point is inextensible**, for every causality: a strict extension would give it an end point. -/
theorem inextensible_of_not_isEnd {X : Type*} [TopologicalSpace X] {C : Causal.Causality X} {W : Opens X} {I : Set ℝ} {c : ℝ → X}
    (hc : C.CausalCurveIn W I c) (h1 : ∀ y ∈ W, ¬ IsFutureEnd I c y) (h2 : ∀ y ∈ W, ¬ IsPastEnd I c y) : C.Inextensible W I c := by
  refine ⟨hc, ?_⟩
  rintro ⟨I', c', hc', ⟨φ, hφ, hφI, hφo, hφc⟩, t', ht', hnew⟩
  have hcont : ContinuousOn c' I' := by
    intro r hr
    have hr' := hc'.curve
    have hL : ContinuousWithinAt c' (I' ∩ Iic r) r := by
      by_cases h0 : ∃ q ∈ I', q < r
      · obtain ⟨q, hq, hqr⟩ := h0
        have h1 := Causal.CurveOn.continuousOn C.isRelFamily_le (hr' q hq r hr) r ⟨hqr.le, le_rfl⟩
        refine h1.mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hqr)] with x hx hx'
        exact ⟨le_of_lt hx', hx.2⟩
      · push Not at h0
        exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm hx.2 (h0 x hx.1)
    have hR : ContinuousWithinAt c' (I' ∩ Ici r) r := by
      by_cases h0 : ∃ q ∈ I', r < q
      · obtain ⟨q, hq, hqr⟩ := h0
        have h1 := Causal.CurveOn.continuousOn C.isRelFamily_le (hr' r hr q hq) r ⟨le_rfl, hqr.le⟩
        refine h1.mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hqr)] with x hx hx'
        exact ⟨hx.2, le_of_lt hx'⟩
      · push Not at h0
        exact continuousWithinAt_singleton.mono fun x hx ↦ le_antisymm (h0 x hx.1) hx.2
    refine (hL.union hR).mono fun x hx ↦ ?_
    rcases le_total x r with h1 | h1
    exacts [.inl ⟨hx, h1⟩, .inr ⟨hx, h1⟩]
  have hside : (∀ t ∈ I, φ t < t') ∨ ∀ t ∈ I, t' < φ t := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨t₁, ht₁, h1⟩, t₂, ht₂, h2⟩ := hcon
    obtain ⟨t, ht, htt⟩ := hφo.out (mem_image_of_mem φ ht₂) (mem_image_of_mem φ ht₁) ⟨h2, h1⟩
    exact hnew t ht (by rw [← htt]; exact hφc t ht)
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  rcases hside with hs | hs
  · have hbdd : BddAbove (φ '' I) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le⟩
    have hne : (φ '' I).Nonempty := ⟨_, mem_image_of_mem φ ht₀⟩
    set b := sSup (φ '' I)
    have hub : ∀ t ∈ I, φ t ≤ b := fun t ht ↦ le_csSup hbdd (mem_image_of_mem φ ht)
    have hbI : b ∈ I' := hc'.ordConnected.out (hφI ht₀) ht'
      ⟨hub t₀ ht₀, csSup_le hne (by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le)⟩
    refine h1 (c' b) (hc'.mem hbI) fun O hO ↦ ?_
    obtain ⟨ε, hε, h3⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hcont b hbI hO)
    obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hne (show b - ε < sSup (φ '' I) by
      change b - ε < b; linarith)
    refine ⟨t, ht, fun s hs hts ↦ ?_⟩
    rw [← hφc s hs]
    refine h3 ⟨?_, hφI hs⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hφ.monotoneOn ht hs hts], by linarith [hub s hs]⟩
  · have hbdd : BddBelow (φ '' I) := ⟨t', by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le⟩
    have hne : (φ '' I).Nonempty := ⟨_, mem_image_of_mem φ ht₀⟩
    set b := sInf (φ '' I)
    have hub : ∀ t ∈ I, b ≤ φ t := fun t ht ↦ csInf_le hbdd (mem_image_of_mem φ ht)
    have hbI : b ∈ I' := hc'.ordConnected.out ht' (hφI ht₀)
      ⟨le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact (hs t ht).le), hub t₀ ht₀⟩
    refine h2 (c' b) (hc'.mem hbI) fun O hO ↦ ?_
    obtain ⟨ε, hε, h3⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hcont b hbI hO)
    obtain ⟨_, ⟨t, ht, rfl⟩, h4⟩ := exists_lt_of_csInf_lt hne (show sInf (φ '' I) < b + ε by
      change b < b + ε; linarith)
    refine ⟨t, ht, fun s hs hts ↦ ?_⟩
    rw [← hφc s hs]
    refine h3 ⟨?_, hφI hs⟩
    rw [_root_.Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hub s hs], by linarith [hφ.monotoneOn hs ht hts]⟩

/-- **An inextendible timelike curve is an inextensible causal curve of ETT**: a strict extension would give
it an end point. -/
theorem IsInextendibleTimelike.inextensible (hn : n ≠ 0) (h : τ.IsInextendibleTimelike n W I c) :
    τ.causality.Inextensible W I c :=
  inextensible_of_not_isEnd (h.causalCurveIn hn h.mapsTo h.nonempty) h.not_isFutureEnd h.not_isPastEnd

/-- **A Cauchy surface of ETT is one for timelike curves**, of every class. -/
theorem isTimelikeCauchyOn_of_isCauchySurfaceOn (hn : n ≠ 0) {S : Set M}
    (h : τ.causality.IsCauchySurfaceOn W S) : τ.IsTimelikeCauchyOn n W S :=
  fun I c hc ↦ h I c (hc.inextensible hn)

/-- **The component in `U` of an inextendible timelike curve** is an inextendible timelike curve of `U`. -/
theorem IsInextendibleTimelike.component [T2Space M] (hn : n ≠ 0) (h : τ.IsInextendibleTimelike n W I c)
    (hUW : U ≤ W) {t₀ : ℝ} (ht₀ : t₀ ∈ I) (ht₀U : c t₀ ∈ U) :
    τ.IsInextendibleTimelike n U (ordConnectedComponent (I ∩ c ⁻¹' U) t₀) c := by
  have hJI := ordConnectedComponent_subset (s := I ∩ c ⁻¹' (U : Set M)) (x := t₀)
  have hc := h.continuousOn hn
  exact
    { ordConnected := inferInstance
      left := fun t ht r hr ↦ h.left t (hJI ht).1 r (hJI hr).1
      right := fun t ht r hr ↦ h.right t (hJI ht).1 r (hJI hr).1
      nonempty := ⟨t₀, self_mem_ordConnectedComponent.2 ⟨ht₀, ht₀U⟩⟩
      mapsTo := fun t ht ↦ (hJI ht).2
      not_isFutureEnd := fun y hy hf ↦ h.not_isFutureEnd y (hUW hy)
        (hf.of_ordConnectedComponent h.ordConnected hc U.isOpen ht₀ ht₀U hy)
      not_isPastEnd := fun y hy hf ↦ h.not_isPastEnd y (hUW hy)
        (hf.of_ordConnectedComponent h.ordConnected hc U.isOpen ht₀ ht₀U hy) }

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A segment depends only on the values of the curve. -/
theorem _root_.Lorentz.Metric.velocityOn_congr {J : Set ℝ} (h : EqOn c' c J) {t : ℝ} (ht : t ∈ J) :
    (Metric.velocityOn (E := E) c' J t : E) = Metric.velocityOn (E := E) c J t := by
  unfold Metric.velocityOn
  rw [mfderivWithin_congr h (h ht)]
  rfl

theorem IsTimelikeSegment.congr (h : τ.IsTimelikeSegment n c a b) (heq : EqOn c' c (Icc a b)) :
    τ.IsTimelikeSegment n c' a b := by
  refine ⟨h.1.congr heq, fun t ht ↦ ?_⟩
  have h1 := Metric.velocityOn_congr (E := E) heq ht
  have key : ∀ (x y : M) (v w : E), x = y → v = w → τ.IsFutureTimelike (x := y) w →
      τ.IsFutureTimelike (x := x) v := by rintro x _ v _ rfl rfl h; exact h
  exact key _ _ _ _ (heq ht) h1 (h.2 t ht)

theorem IsPiecewiseTimelike.congr (h : τ.IsPiecewiseTimelike n I c) (heq : EqOn c' c I) :
    τ.IsPiecewiseTimelike n I c' :=
  ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.congr fun _ hx ↦
      heq (h.1.out hr ht ⟨ha.1.1.trans hx.1, hx.2⟩)⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.congr fun _ hx ↦
      heq (h.1.out ht hr ⟨hx.1, hx.2.trans ha.1.2⟩)⟩⟩

/-- Translation of the time. -/
theorem IsPiecewiseTimelike.comp_add (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c) (d : ℝ) :
    τ.IsPiecewiseTimelike n ((fun s ↦ s + d) ⁻¹' I) (fun s ↦ c (s + d)) := by
  refine ⟨h.1.preimage_mono fun _ _ h ↦ by gcongr, fun t ht r hr hrt ↦ ?_, fun t ht r hr hrt ↦ ?_⟩
  · obtain ⟨a, ha, h1⟩ := h.left _ ht _ hr (show r + d < t + d by linarith)
    refine ⟨a - d, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
    simpa using h1.comp_affine hn ha.2 (k := 1) (d := d) one_pos
  · obtain ⟨a, ha, h1⟩ := h.right _ ht _ hr (show t + d < r + d by linarith)
    refine ⟨a - d, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
    simpa using h1.comp_affine hn ha.1 (k := 1) (d := d) one_pos

/-- **Gluing at a time**: a curve timelike on `I`, whose greatest time is `t₀`, and on `I'`, whose least time is
`t₀`, is timelike on `I ∪ I'`. -/
theorem IsPiecewiseTimelike.union (h : τ.IsPiecewiseTimelike n I c) (h' : τ.IsPiecewiseTimelike n I' c)
    {t₀ : ℝ} (h0 : IsGreatest I t₀) (h0' : IsLeast I' t₀) : τ.IsPiecewiseTimelike n (I ∪ I') c := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · rintro x (hx | hx) y (hy | hy) z hz
    · exact .inl (h.1.out hx hy hz)
    · rcases le_total z t₀ with h1 | h1
      exacts [.inl (h.1.out hx h0.1 ⟨hz.1, h1⟩), .inr (h'.1.out h0'.1 hy ⟨h1, hz.2⟩)]
    · have h1 := h0'.2 hx
      have h2 := h0.2 hy
      have h3 : z = t₀ := le_antisymm (hz.2.trans h2) (h1.trans hz.1)
      exact h3 ▸ .inl h0.1
    · exact .inr (h'.1.out hx hy hz)
  · rintro t (ht | ht) r (hr | hr) hrt
    · exact h.left t ht r hr hrt
    · linarith [h0.2 ht, h0'.2 hr]
    · rcases eq_or_lt_of_le (h0'.2 ht) with h1 | h1
      · subst h1; exact h.left _ h0.1 r hr hrt
      · obtain ⟨a, ha, h2⟩ := h'.left t ht t₀ h0'.1 h1
        exact ⟨a, ⟨(h0.2 hr).trans ha.1, ha.2⟩, h2⟩
    · exact h'.left t ht r hr hrt
  · rintro t (ht | ht) r (hr | hr) hrt
    · exact h.right t ht r hr hrt
    · rcases eq_or_lt_of_le (h0.2 ht) with h1 | h1
      · subst h1; exact h'.right _ h0'.1 r hr hrt
      · obtain ⟨a, ha, h2⟩ := h.right t ht t₀ h0.1 h1
        exact ⟨a, ⟨ha.1, ha.2.trans (h0'.2 hr)⟩, h2⟩
    · linarith [h0.2 hr, h0'.2 ht]
    · exact h'.right t ht r hr hrt

theorem IsPiecewiseTimelike.mono (h : τ.IsPiecewiseTimelike n I c) (hsub : I' ⊆ I)
    (hI' : I'.OrdConnected) : τ.IsPiecewiseTimelike n I' c :=
  ⟨hI', fun t ht r hr ↦ h.left t (hsub ht) r (hsub hr), fun t ht r hr ↦ h.right t (hsub ht) r (hsub hr)⟩

/-- **Concatenation** of a curve with a last time `t₀` and a curve with a first time `t₀'`, from the end of the
first. The second one is translated. -/
theorem IsPiecewiseTimelike.exists_glue (hn : n ≠ 0) (h : τ.IsPiecewiseTimelike n I c)
    (h' : τ.IsPiecewiseTimelike n I' c') {t₀ t₀' : ℝ} (h0 : IsGreatest I t₀) (h0' : IsLeast I' t₀')
    (he : c t₀ = c' t₀') : ∃ d : ℝ → M,
      τ.IsPiecewiseTimelike n (I ∪ (fun s ↦ s + (t₀' - t₀)) ⁻¹' I') d ∧ EqOn d c I ∧
      EqOn d (fun s ↦ c' (s + (t₀' - t₀))) ((fun s ↦ s + (t₀' - t₀)) ⁻¹' I') ∧
      IsLeast ((fun s ↦ s + (t₀' - t₀)) ⁻¹' I') t₀ := by
  have hL : IsLeast ((fun s ↦ s + (t₀' - t₀)) ⁻¹' I') t₀ :=
    ⟨by simpa using h0'.1, fun s hs ↦ by have := h0'.2 hs; simp only at this; linarith⟩
  let d : ℝ → M := fun t ↦ if t ≤ t₀ then c t else c' (t + (t₀' - t₀))
  have h1 : EqOn d c I := fun t ht ↦ by simp [d, h0.2 ht]
  have h2 : EqOn d (fun s ↦ c' (s + (t₀' - t₀))) ((fun s ↦ s + (t₀' - t₀)) ⁻¹' I') := fun t ht ↦ by
    rcases eq_or_lt_of_le (hL.2 ht) with h4 | h4
    · subst h4
      simp only [d, le_refl, if_true]
      rw [show t₀ + (t₀' - t₀) = t₀' by ring, he]
    · simp [d, not_le.2 h4]
  exact ⟨d, (h.congr h1).union ((h'.comp_add hn _).congr h2) h0 hL, h1, h2, hL⟩

end TimeOrientation

end Lorentz
