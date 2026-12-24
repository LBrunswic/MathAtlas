import GX.Lorentz.MetricDomination
import GX.BBS.StableClass
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.GroupLieAlgebra

/-!
# BBS § 6.3: causal curves and time functions of a smooth Lorentzian metric; a `C^∞` function with `dT ≠ 0` on the causal vectors makes `g` stably causal; on the null cylinder the weaker notion of time function does not

Target `T-bbs-s6-temporal-metric` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2). It is a
part of `bbsthm:stabletime` (`colI_v1.tex` l.2394–2398) in the printed notions, for the metrics of
`GX/Lorentz/MetricDomination.lean`. No label is marked: the theorem itself is not proved here. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only.

> As in the regular case, we can define time functions as maps $T: M \to \RR$ which are strictly increasing along any
> future oriented causal curve. (l.2375–2376)
>
> A Lorentzian manifold $(M, g)$ admits a time function if and only if it is \textit{stably causal.} Moreover, when a time
> function exists, then there is a smooth time function. (l.2395–2398)

## Main declarations

`g ≺ g′` is `LorentzMetric.Dominates`; `V` is a time orientation; all is in `GX.MetricDomination`.
* **`dT ≠ 0` on the causal vectors ⇒ stably causal.** `LorentzMetric.isStablyCausal_of_temporal`: if `T` is `C^∞` and `dT(v) ≠ 0` for every causal
  `v`, then `g` is stably causal, with the witness `g − dT²` (`subDiffSq`). On every manifold, without time orientation.
* **Causal curves.** `LorentzMetric.IsCausalCurveOn g V J c`: `c` is continuous on the interval `J` and, for every `g′` with
  `g ≺ g′`, near each `s₀` and in each neighbourhood of `c(s₀)`, `c s = c t` or `c s ≪ c t` for `g′` when `s < t`. The class
  contains the future causal arcs (`IsCausalArc.isCausalCurveOn`), all curves that are locally chains of them
  (`isCausalCurveOn_of_locally`), and the locally uniform limits of its members over one interval
  (`isCausalCurveOn_of_tendsto`). It is not too large: a
  derivative of a curve of the class is `0` or future causal (`IsCausalCurveOn.velocity`). From local to global:
  `IsCausalCurveOn.eq_or_chron`, `IsCausalCurveOn.chron`.
* **Time functions.** `LorentzMetric.IsTimeFunction g V T`: `T` is continuous, and `T(c r) < T(c r′)` for `r < r′` when the
  causal curve `c` is not constant on `[r, r′]`. `isTimeFunction_of_temporal`: a `C^∞` `T` with `dT(v) > 0` for `v` future
  causal is one. `IsTimeFunction.of_dominates`: a time function of `g` is one of every `g₀ ≺ g`.
* **Metrics.** `mix`: `(1 − a) g + a g′`; `mix_dominates`: it increases with `a` for `≺`. `Dominates.exists_between`.
  `exists_dominates`: every time-oriented metric has a wider one.
* **The Causality of `(g, V)`** exists, on a manifold without boundary: `causality`, `isCausalityOf_causality`; the sets
  `{z | y ≪ z}` are open, `isOpen_chron_right`. `exists_local_cone`: near `p`, `≪` compared with one closed cone in a chart.
* **The null cylinder** `ℝ × 𝕊¹`, `−du dv` (`nullCylinder`, `nullCylinder_covering`): `u` does not decrease along the future
  causal arcs (`nullCylinder_fst_le`), increases strictly along the time-like ones (`nullCylinder_fst_lt`), and is a time
  function of the Causality in the sense of `Causal.Causality.IsTimeFunction`, the reading DEC-259 (c)
  (`nullCylinder_fst_isTimeFunction`); `g` is not stably causal (`nullCylinder_isStablyCausal_false`).
* **The cited input as we carried it is false.** `bee96StableTimeIn_printedClass_false`: `GX.BEE96StableTimeIn 𝒦` fails on
  `ℝ × 𝕊¹` for `𝒦 = printedClass`, the smooth metrics with domination on tangent vectors, see (e); and for every `𝒦` that contains the
  Causality of the null cylinder (`nullCylinder_bee96StableTimeIn_false`).
* **The right input.** For metrics, `StableTimeTheorem`; for a stable class, `StableTimeStrictIn 𝒦`, with « `T x < T y` for
  `x ≤ y`, `x ≠ y` » (`IsStrictTime`). With it the argument of `bbsrem:stablecausal` gives a time function as printed
  (`exists_isStrictTime_of_isStablyCausalIn`). The null cylinder has no such function (`nullCylinder_no_isTimeFunction`,
  `nullCylinder_no_isStrictTime`).
* Instance with both sides true: the plane, `plane_isTimeFunction` and `plane_isStablyCausal`.

## Hypothesis checklist

| the paper | here |
|---|---|
| « Lorentzian manifold » | ✓ `LorentzMetric I X`, DEC-336 (b); boundary, dimension, separation: see each theorem |
| « future oriented » | ✓ a time orientation `V`, a continuous time-like field; none for stable causality |
| « causal curve » | ✓ `IsCausalCurveOn`: continuous, may stop; the class is not printed, see (a) |
| « strictly increasing along any … curve » | ✓ when the curve is not constant between the two parameters, DEC-338 (b) |
| time functions are « maps » | ⚠ « continuous » is added, see (b) |
| « smooth time function » | ✓ `C^∞`; `dT(v) > 0` (`≠ 0`) on the causal vectors is a hypothesis, see (c) |

## SCOPE (disclosed)

* **(a) The class of the curves.** [beem] asks, near each point, `c s ≤ c t` by a causal curve in a convex neighbourhood. By
  hand: the same class, but for the stops, on a Hausdorff, second countable manifold of finite dimension without boundary,
  a limit of the relations `≪` of the `g′ ≻ g` in a convex neighbourhood being `≤`. This needs geodesics and is not
  proved. For the time functions it is not needed: strictly increasing along the `C¹` arcs or along this class is the same,
  `isTimeFunction_iff_arcs` (`GX/Lorentz/MetricArcs.lean`). Proved: the arcs, their limits, the velocities. If `g` had no wider metric the condition would be empty;
  `exists_dominates` excludes it for `X` of finite dimension, Hausdorff and σ-compact, `exists_dominates_val` for a `C^∞` field `V`.
* **(b) Continuous.** Without it the theorem is false, by hand: `GX/Lorentz/TimeAcrossLines.lean`, SCOPE (a).
* **(c)** A `C^∞` time function may have `dT(v) = 0` somewhere (`t³` on the line), so « time function, `C^∞` ⇒ stably causal »
  is not proved here; nor is the existence of a smooth one, which is `IsTimeFunction.exists_smooth`
  (`GX/Lorentz/MetricTimeSmooth.lean`). « Stably causal ⇒ time function » is proved in
  `GX/Lorentz/HawkingTime.lean` (`IsStablyCausal.exists_isTimeFunction`).
* **(d) `GX.bbsrem_stablecausal`** uses « stably causal ⇒ time function » alone, which is not refuted, but assumes the
  equivalence. So it says nothing for a class with the Causality of the null cylinder; and its conclusion is weaker than
  l.2375. By hand, it says nothing either on `S × ℝ`, `S` any surface, for a class with all the smooth metrics: in a disc
  of `S` take `−du² + dr² + ε r² dθ² − 2κ r² du dθ`, `ε(r) ≥ 0`, zero at `r = 1` only, `κ(1) = 1`, and `ε = 1`, `κ = 0` for
  `r` far from `1`: `u` does not decrease to the future, and the circles `r = 1`, `u = cte` are light-like.
* **(e) `printedClass`** has time-oriented metrics only, on manifolds without boundary: the others have no Causality here. In it
  `g₀ ≺ g` asks that `g₀` be the Causality of a smooth metric too. For the singular `g₀` of `bbsrem:stablecausal` a class
  with more dominations would be needed; `GX/Lorentz/SingularDomination.lean` proves the row without a class (DEC-345).
* **(f) Gluing.** At the pin of lean-causal in this package a `Causality` has no gluing clause; `arcPrecausality_glues` is it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

open Bundle Set TopologicalSpace Relation Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]

/-! ### § 1. Lorentzian forms -/

section Forms

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {B : F →ₗ[ℝ] F →ₗ[ℝ] ℝ}

/-- The reversed Cauchy–Schwarz inequality, as a statement on signs: `u`, `v` time-like, `w` causal; if `v` and `w` are
on the side of `u`, then `w` is on the side of `v`. -/
theorem form_neg_of_same_side (hs : ∀ v w, B v w = B w v)
    (hL : ∃ t, B t t < 0 ∧ ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v) {u v w : F} (hu : B u u < 0) (hv : B v v < 0)
    (hw : B w w ≤ 0) (huv : B u v < 0) (huw : B u w < 0) : B v w < 0 := by
  obtain ⟨t, -, ht⟩ := hL
  by_contra hn
  push Not at hn
  have h0 : B u ((B v w) • u - (B v u) • w) < 0 := by
    have : B u ((B v w) • u - (B v u) • w) = B v w * B u u - B v u * B u w := by simp
    rw [this, hs v u]
    nlinarith [mul_pos_of_neg_of_neg huv huw]
  have hz : (B v w) • u - (B v u) • w ≠ 0 := fun h => by rw [h, map_zero] at h0; exact h0.false
  have h1 : B v ((B v w) • u - (B v u) • w) = 0 := by simp; ring
  have h2 := pos_of_orthogonal B hs ht hv h1 hz
  have h3 : B ((B v w) • u - (B v u) • w) ((B v w) • u - (B v u) • w) =
      B v w ^ 2 * B u u - 2 * (B v w * B v u) * B u w + B v u ^ 2 * B w w := by
    simp [hs w u]; ring
  rw [h3, hs v u] at h2
  nlinarith [mul_nonneg (sq_nonneg (B v w)) (neg_nonneg.2 hu.le), mul_nonneg (sq_nonneg (B u v)) (neg_nonneg.2 hw),
    mul_nonneg hn (mul_pos_of_neg_of_neg huv huw).le]

/-- The closed future cone is the dual of the open one: if `B(w, v) ≤ 0` for every `w` in the open cone of `u`, then `v`
is `0` or is causal on the side of `u`. -/
theorem form_dual (hs : ∀ v w, B v w = B w v)
    (hL : ∃ t, B t t < 0 ∧ ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v) {u v : F} (hu : B u u < 0)
    (h : ∀ w, B w w < 0 → B u w < 0 → B w v ≤ 0) : v = 0 ∨ B v v ≤ 0 ∧ B u v < 0 := by
  obtain ⟨t, -, ht⟩ := hL
  rcases eq_or_ne v 0 with hv0 | hv0
  · exact .inl hv0
  have h1 : B u v ≤ 0 := h u hu hu
  have key : B v v ≤ 0 := by
    by_contra hn
    push Not at hn
    set a := -B u u with ha
    have ha0 : 0 < a := by simp only [ha]; linarith
    set α := -B u v / a with hα
    have hα0 : 0 ≤ α := div_nonneg (by linarith) ha0.le
    have hαa : α * a = -B u v := div_mul_cancel₀ _ ha0.ne'
    set k := B v v + α ^ 2 * a with hk
    have hk0 : 0 < k := by positivity
    -- `v = α u + h`, `h` orthogonal to `u`, `B(h, h) = k`
    have hak : α ^ 2 * a < k := by linarith
    have hsq : (α * a / k) ^ 2 < a / k := by
      rw [div_pow, div_lt_div_iff₀ (by positivity) hk0]
      nlinarith [mul_pos (mul_pos ha0 hk0) (sub_pos.2 hak)]
    obtain ⟨s, hs1, hs2⟩ := exists_between (Real.lt_sqrt_of_sq_lt hsq)
    have hs0 : 0 ≤ α * a / k := by positivity
    have hs3 : s ^ 2 * k < a := by
      have : s ^ 2 < a / k := (Real.lt_sqrt (hs0.trans hs1.le)).1 hs2
      rwa [lt_div_iff₀ hk0] at this
    have hs4 : α * a < s * k := by rwa [div_lt_iff₀ hk0] at hs1
    have e0 : B u u = -a := by simp [ha]
    have e1 : B u v = -(α * a) := by linarith
    have e2 : B v v = k - α ^ 2 * a := by simp [hk]
    have e3 : B v u = -(α * a) := by rw [hs v u, e1]
    have := h (u + s • (v - α • u)) (by simp [e0, e1, e2, e3]; nlinarith) (by simp [e0, e1]; nlinarith)
    simp [e1, e2] at this
    nlinarith
  refine .inr ⟨key, lt_of_le_of_ne h1 fun h0 => ?_⟩
  exact absurd (pos_of_orthogonal B hs ht hu h0 hv0) (not_lt.2 key)

/-- A form negative at `t` and positive on a hyperplane that does not contain `t` is positive on the orthogonal of `t`. -/
theorem pos_of_hyperplane (hs : ∀ v w, B v w = B w v) {t : F} (ht : B t t < 0) {ℓ : F →ₗ[ℝ] ℝ} (hℓ : ℓ t ≠ 0)
    (hpos : ∀ v, ℓ v = 0 → v ≠ 0 → 0 < B v v) {v : F} (hv : B t v = 0) (hv0 : v ≠ 0) : 0 < B v v := by
  set h := ℓ t • v - ℓ v • t with hh
  have h1 : ℓ h = 0 := by simp [hh]; ring
  have h2 : B h h = ℓ t ^ 2 * B v v + ℓ v ^ 2 * B t t := by simp [hh, hv, hs v t]; ring
  have ht2 : 0 < ℓ t ^ 2 := by positivity
  by_cases hz : h = 0
  · have h3 : B t h = -(ℓ v * B t t) := by simp [hh, hv]
    rw [hz, map_zero] at h3
    have h4 : ℓ v = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h3.symm) with h | h
      · exact h
      · exact absurd h ht.ne
    exact hpos v h4 hv0
  · have := hpos h h1 hz
    rw [h2] at this
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg ht2.le (neg_nonneg.2 hn), mul_nonneg (sq_nonneg (ℓ v)) (neg_nonneg.2 ht.le)]

end Forms

variable {I : ModelWithCorners ℝ E H}
  {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-! ### § 1′. The relational form of the printed time functions -/

section Strict

variable {M : Type*} [TopologicalSpace M]

/-- A **strict time function** of a Causality: continuous, and `T x < T y` for `x ≤ y`, `x ≠ y`. This is « strictly
increasing along any future oriented causal curve » (l.2375–2376) in relations, as in `GX.TimeAcrossLines.isTimeFunctionFor_iff`;
`Causal.Causality.IsTimeFunction` asks `T x < T y` for `x ≪ y` only. -/
def IsStrictTime (γ : Causal.Causality M) (T : M → ℝ) : Prop :=
  Continuous T ∧ ∀ x y, γ.le ⊤ x y → x ≠ y → T x < T y

/-- **The input that should replace `GX.BEE96StableTimeIn 𝒦`**: the cited theorem for the members of `𝒦`, with strict time
functions. A `def`, not proved here and never an axiom; nothing is said here of the `𝒦` for which it is true. -/
def StableTimeStrictIn (𝒦 : GX.StableClass M) : Prop :=
  ∀ g : Causal.Causality M, 𝒦.mem g → (GX.IsStablyCausalIn 𝒦 g ↔ ∃ T : M → ℝ, IsStrictTime g T)

/-- The argument of `bbsrem:stablecausal` (l.2413–2418) with this input: the time function found is strictly increasing
along the causal curves of `g₀`, as printed. -/
theorem exists_isStrictTime_of_isStablyCausalIn {𝒦 : GX.StableClass M} (hB : StableTimeStrictIn 𝒦)
    {g₀ : Causal.Causality M} (h : GX.IsStablyCausalIn 𝒦 g₀) : ∃ T : M → ℝ, IsStrictTime g₀ T := by
  obtain ⟨g', hm', hd, hchr⟩ := h
  obtain ⟨g, hm, hd₀, hd₁⟩ := 𝒦.interpose hm' hd
  obtain ⟨T, hT⟩ := (hB g hm).1 ⟨g', hm', hd₁, hchr⟩
  exact ⟨T, hT.1, fun x y hxy => hT.2 x y ((𝒦.dom_sub hd₀ ⊤ x y).1 hxy)⟩

end Strict

namespace LorentzMetric

open scoped LorentzMetric

variable {g g' g'' : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x}

/-- `form_neg_of_same_side` at a point of `X`. -/
theorem neg_of_same_side {x : X} {u v w : TangentSpace I x} (hu : g.IsTimelike u) (hv : g.IsTimelike v)
    (hw : g.IsCausal w) (huv : g.val x u v < 0) (huw : g.val x u w < 0) : g.val x v w < 0 :=
  form_neg_of_same_side (B := g.form x) (g.symm x) (g.signature x) hu hv hw.2 huv huw

/-- A causal vector is not orthogonal to a time-like one. -/
theorem IsTimelike.val_ne_zero {x : X} {u v : TangentSpace I x} (hu : g.IsTimelike u) (hv : g.IsCausal v) :
    g.val x u v ≠ 0 := fun h => absurd (hu.pos_of_orthogonal h hv.1) (not_lt.2 hv.2)

/-! ### § 2. New metrics from old ones -/

/-- The metric `g − ℓ²`, for a field `ℓ` of linear forms without zero on the causal vectors of `g`. Its cones are wider:
`dominates_subSq`. -/
def subSq (g : LorentzMetric I X) (ℓ : ∀ x : X, TangentSpace I x →L[ℝ] ℝ)
    (hℓ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x ((ℓ x).smulRight (ℓ x))))
    (hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → ℓ x v ≠ 0) : LorentzMetric I X where
  val x := g.val x - (ℓ x).smulRight (ℓ x)
  symm x v w := by
    show g.val x v w - ℓ x v * ℓ x w = g.val x w v - ℓ x w * ℓ x v
    rw [g.symm x v w, mul_comm]
  signature x := by
    obtain ⟨t, ht, -⟩ := g.signature x
    have hDt := hd x t (IsTimelike.isCausal ht)
    have hs : ∀ v w : TangentSpace I x, g.val x v w - ℓ x v * ℓ x w = g.val x w v - ℓ x w * ℓ x v := fun v w => by
      rw [g.symm x v w, mul_comm]
    have ht' : g.val x t t - ℓ x t * ℓ x t < 0 := by nlinarith [mul_self_pos.2 hDt]
    refine ⟨t, ht', fun v hv hv0 => ?_⟩
    refine pos_of_hyperplane (B := ContinuousLinearMap.coeLM ℝ ∘ₗ (g.val x - (ℓ x).smulRight (ℓ x)).toLinearMap)
      hs ht' (ℓ := (ℓ x).toLinearMap) hDt (fun w hw hw0 => ?_) hv hv0
    show 0 < g.val x w w - ℓ x w * ℓ x w
    have hw' : ℓ x w = 0 := hw
    rw [hw', mul_zero, sub_zero]
    by_contra hn
    exact hd x w ⟨hw0, not_lt.1 hn⟩ hw'
  smooth := g.smooth.sub_section hℓ

theorem subSq_val {ℓ : ∀ x : X, TangentSpace I x →L[ℝ] ℝ} {hℓ hd} (x : X) (v w : TangentSpace I x) :
    (g.subSq ℓ hℓ hd).val x v w = g.val x v w - ℓ x v * ℓ x w := rfl

theorem dominates_subSq {ℓ : ∀ x : X, TangentSpace I x →L[ℝ] ℝ} {hℓ hd} : g ≺ g.subSq ℓ hℓ hd := fun x v hv => by
  show (g.subSq ℓ hℓ hd).val x v v < 0
  rw [subSq_val]
  nlinarith [hv.2, mul_self_pos.2 (hd x v hv)]

/-- The metric `(1 − a) g + a g′`, for `g ≺ g′` and `a ∈ [0, 1]`. -/
def mix (h : g ≺ g') (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : LorentzMetric I X where
  val x := (1 - a) • g.val x + a • g'.val x
  symm x v w := by
    show (1 - a) * g.val x v w + a * g'.val x v w = (1 - a) * g.val x w v + a * g'.val x w v
    rw [g.symm x v w, g'.symm x v w]
  signature x := by
    obtain ⟨t, ht, -⟩ := g.signature x
    have ht1 : g'.val x t t < 0 := h x t (IsTimelike.isCausal ht)
    have ht0 : (1 - a) * g.val x t t + a * g'.val x t t < 0 := by
      rcases ha.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.2 h0) ht1, mul_nonneg (sub_nonneg.2 ha.2) (neg_nonneg.2 ht.le)]
    refine ⟨t, ht0, fun v hv hv0 => ?_⟩
    refine pos_of_hyperplane (B := ContinuousLinearMap.coeLM ℝ ∘ₗ ((1 - a) • g.val x + a • g'.val x).toLinearMap)
      (fun v w => ?_) ht0 (ℓ := (g'.val x t).toLinearMap) ht1.ne (fun w hw hw0 => ?_) hv hv0
    · show (1 - a) * g.val x v w + a * g'.val x v w = (1 - a) * g.val x w v + a * g'.val x w v
      rw [g.symm x v w, g'.symm x v w]
    · show 0 < (1 - a) * g.val x w w + a * g'.val x w w
      have h1 : 0 < g'.val x w w := IsTimelike.pos_of_orthogonal (g := g') ht1 hw hw0
      have h2 : 0 < g.val x w w := by
        by_contra hn
        exact absurd (h x w ⟨hw0, not_lt.1 hn⟩) (not_lt.2 h1.le)
      rcases ha.1.eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [mul_pos h0 h1, mul_nonneg (sub_nonneg.2 ha.2) h2.le]
  smooth := (g.smooth.const_smul_section (a := 1 - a)).add_section (g'.smooth.const_smul_section (a := a))

theorem mix_val (h : g ≺ g') {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : X) (v w : TangentSpace I x) :
    (mix h a ha).val x v w = (1 - a) * g.val x v w + a * g'.val x v w := rfl

/-- `(1 − a) g + a g′ ≺ (1 − b) g + b g′` for `a < b`. -/
theorem mix_dominates (h : g ≺ g') {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a < b) :
    mix h a ha ≺ mix h b hb := fun x v hv => by
  show (mix h b hb).val x v v < 0
  have h1 := hv.2
  rw [mix_val] at h1 ⊢
  have hb0 : 0 < b := ha.1.trans_lt hab
  by_cases h2 : g.val x v v ≤ 0
  · have h3 : g'.val x v v < 0 := h x v ⟨hv.1, h2⟩
    nlinarith [mul_pos hb0 (neg_pos.2 h3), mul_nonneg (sub_nonneg.2 hb.2) (neg_nonneg.2 h2)]
  · push Not at h2
    have h3 : a * (g'.val x v v - g.val x v v) ≤ - g.val x v v := by linarith
    have h4 : g'.val x v v - g.val x v v < 0 := by
      by_contra hn
      push Not at hn
      nlinarith [mul_nonneg ha.1 hn]
    nlinarith

/-- **Interposition** (l.2414–2415): between `g ≺ g′` there is a metric. -/
theorem Dominates.exists_between (h : g ≺ g') : ∃ m : LorentzMetric I X, g ≺ m ∧ m ≺ g' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨mix h _ h2, fun x v hv => mix_dominates h h0 h2 (by norm_num) x v ⟨hv.1, ?_⟩, fun x v hv => ?_⟩
  · rw [mix_val]; simpa using hv.2
  · have := mix_dominates h h2 h1 (by norm_num) x v hv
    unfold IsTimelike at this ⊢
    rw [mix_val] at this
    simpa using this

/-! ### § 3. A function whose differential has no zero on the causal vectors makes `g` stably causal -/

/-- The differential of a real function, with real values. -/
def dreal (T : X → ℝ) (x : X) : TangentSpace I x →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) T x

theorem contMDiff_sq_dreal {T : X → ℝ} (hT : ContMDiff I 𝓘(ℝ, ℝ) ∞ T) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((dreal (I := I) T x).smulRight (dreal (I := I) T x))) :=
  contMDiff_pullback (I := I) (ContinuousLinearMap.mul ℝ ℝ) hT

/-- The metric `g − dT²`. -/
def subDiffSq (g : LorentzMetric I X) (T : X → ℝ) (hT : ContMDiff I 𝓘(ℝ, ℝ) ∞ T)
    (hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → dreal T x v ≠ 0) : LorentzMetric I X :=
  g.subSq (dreal T) (contMDiff_sq_dreal hT) hd

theorem subDiffSq_val {T : X → ℝ} {hT} {hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → dreal T x v ≠ 0}
    (x : X) (v w : TangentSpace I x) :
    (g.subDiffSq T hT hd).val x v w = g.val x v w - dreal T x v * dreal T x w := rfl

/-- On the time-like vectors of `g − dT²` the form `dT` has no zero. -/
theorem dreal_ne_zero_of_subDiffSq {T : X → ℝ} {hT}
    {hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → dreal T x v ≠ 0} {x : X} {v : TangentSpace I x}
    (hv : (g.subDiffSq T hT hd).IsTimelike v) : dreal T x v ≠ 0 := fun h0 => by
  have h1 : (g.subDiffSq T hT hd).val x v v < 0 := hv
  rw [subDiffSq_val, h0, mul_zero, sub_zero] at h1
  exact hd x v (IsTimelike.isCausal h1) h0

/-- **A `C^∞` function `T` with `dT(v) ≠ 0` for every causal vector `v` makes `g` stably causal**, in the printed sense:
the witness is `g − dT²`. No time orientation, no hypothesis on the manifold. -/
theorem isStablyCausal_of_temporal (g : LorentzMetric I X) {T : X → ℝ} (hT : ContMDiff I 𝓘(ℝ, ℝ) ∞ T)
    (hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → dreal T x v ≠ 0) : g.IsStablyCausal :=
  ⟨g.subDiffSq T hT hd, dominates_subSq, isChronological_of_mfderiv_ne_zero (f := T)
    (hT.mdifferentiable (by simp)) fun _ _ hv => dreal_ne_zero_of_subDiffSq hv⟩

/-! ### § 4. Arcs -/

omit [IsManifold I ∞ X] in
/-- The velocity of `c ∘ θ`, `θ(s) = a + k s` a map of `[0, 1]` into itself. -/
theorem mfderivWithin_comp_affine {c : ℝ → X} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) {a k : ℝ}
    (hθ : MapsTo (fun s : ℝ => a + k * s) (Icc 0 1) (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun s => c (a + k * s)) (Icc 0 1) s (1 : ℝ) =
      k • mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) (a + k * s) (1 : ℝ) := by
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => a + k * s) (Icc 0 1) s
      (ContinuousLinearMap.toSpanSingleton ℝ k) := by
    have : HasDerivAt (fun s : ℝ => a + k * s) k s := by simpa using ((hasDerivAt_id s).const_mul k).const_add a
    exact this.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := ((hc _ (hθ hs)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have hθ' : Icc (0 : ℝ) 1 ⊆ (fun s : ℝ => a + k * s) ⁻¹' Icc 0 1 := hθ
  have h3 := (h2.comp s h1 hθ').mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc one_pos s hs))
  have h4 := congrArg (fun L => L (1 : ℝ)) h3
  refine h4.trans ?_
  show mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) (a + k * s) ((1 : ℝ) • k) = _
  rw [one_smul]
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) (a + k * s)) (show (k : ℝ) = k • (1 : ℝ) by simp)).trans
    (map_smul _ _ _)

theorem mapsTo_affine {r r' : ℝ} (h : r ≤ r') :
    MapsTo (fun s : ℝ => r + (r' - r) * s) (Icc 0 1) (Icc r r') := fun s hs => by
  constructor
  · nlinarith [hs.1]
  · nlinarith [hs.2]

/-- A piece of a future causal arc is a future causal arc. -/
theorem IsCausalArc.piece {U U' : Set X} {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) {r r' : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (h : r < r') (hU : MapsTo c (Icc r r') U') :
    g.IsCausalArc V U' (fun s => c (r + (r' - r) * s)) (c r) (c r') := by
  have hm := mapsTo_affine h.le
  have hm' : MapsTo (fun s : ℝ => r + (r' - r) * s) (Icc 0 1) (Icc 0 1) := hm.mono_right (Icc_subset_Icc hr.1 hr'.2)
  have hk : 0 < r' - r := sub_pos.2 h
  refine ⟨hc.contMDiffOn.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn hm', by simp, by simp,
    hU.comp hm, fun s hs => ?_, fun s hs => ?_⟩
  · rw [mfderivWithin_comp_affine hc.contMDiffOn hm' hs]
    have h1 := hc.causal _ (hm' hs)
    refine ⟨smul_ne_zero hk.ne' h1.1, ?_⟩
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_pos hk hk).le (neg_nonneg.2 h1.2)]
  · rw [mfderivWithin_comp_affine hc.contMDiffOn hm' hs, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hk (hc.future _ (hm' hs))

/-- A piece of a future time-like arc is a future time-like arc. -/
theorem IsTimelikeArc.piece {U U' : Set X} {c : ℝ → X} {y z : X} (hc : g.IsTimelikeArc V U c y z) {r r' : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (h : r < r') (hU : MapsTo c (Icc r r') U') :
    g.IsTimelikeArc V U' (fun s => c (r + (r' - r) * s)) (c r) (c r') := by
  have hm' : MapsTo (fun s : ℝ => r + (r' - r) * s) (Icc 0 1) (Icc 0 1) :=
    (mapsTo_affine h.le).mono_right (Icc_subset_Icc hr.1 hr'.2)
  refine ⟨hc.1.piece hr hr' h hU, fun s hs => ?_⟩
  rw [mfderivWithin_comp_affine hc.1.contMDiffOn hm' hs]
  have h1 : g.val _ _ _ < 0 := hc.2 _ (hm' hs)
  have hk : 0 < r' - r := sub_pos.2 h
  simp only [IsTimelike, map_smul, _root_.smul_apply, smul_eq_mul]
  nlinarith [mul_pos (mul_pos hk hk) (neg_pos.2 h1)]

/-- Time reversal: an arc run backwards is an arc for the opposite time orientation. -/
theorem IsTimelikeArc.reverse {U : Set X} {c : ℝ → X} {y z : X} (hc : g.IsTimelikeArc V U c y z) :
    g.IsTimelikeArc (fun x => -V x) U (fun s => c (1 + (-1) * s)) z y := by
  have hm : MapsTo (fun s : ℝ => 1 + (-1) * s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, g.IsTimelike
      (mfderivWithin 𝓘(ℝ, ℝ) I (fun s => c (1 + (-1) * s)) (Icc 0 1) s (1 : ℝ)) := fun s hs => by
    rw [mfderivWithin_comp_affine hc.1.contMDiffOn hm hs]
    have h1 : g.val _ _ _ < 0 := hc.2 _ (hm hs)
    simpa [IsTimelike] using h1
  refine ⟨⟨hc.1.contMDiffOn.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn hm, by simpa using hc.1.right,
    by simpa using hc.1.left, hc.1.mapsTo.comp hm, fun s hs => (hv s hs).isCausal, fun s hs => ?_⟩, hv⟩
  rw [mfderivWithin_comp_affine hc.1.contMDiffOn hm hs]
  have := hc.1.future _ (hm hs)
  simpa using this

theorem IsTimelikeArc.mono {U U' : Set X} {c : ℝ → X} {y z : X} (hc : g.IsTimelikeArc V U c y z) (h : U ⊆ U') :
    g.IsTimelikeArc V U' c y z :=
  ⟨⟨hc.1.contMDiffOn, hc.1.left, hc.1.right, hc.1.mapsTo.mono_right h, hc.1.causal, hc.1.future⟩, hc.2⟩

theorem IsCausalArc.mono {U U' : Set X} {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) (h : U ⊆ U') :
    g.IsCausalArc V U' c y z :=
  ⟨hc.contMDiffOn, hc.left, hc.right, hc.mapsTo.mono_right h, hc.causal, hc.future⟩

omit [IsManifold I ∞ X] in
/-- The derivative of `f` along a `C¹` arc. -/
theorem hasDerivWithinAt_along {c : ℝ → X} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) {f : X → ℝ} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s)) :
    HasDerivWithinAt (f ∘ c) (dreal f (c s) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ))) (Icc 0 1) s := by
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt s
    ((hc s hs).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
  have h2 : HasFDerivWithinAt (f ∘ c) (show ℝ →L[ℝ] ℝ from
      (mfderiv I 𝓘(ℝ, ℝ) f (c s)).comp (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s)) (Icc 0 1) s := h1.hasFDerivWithinAt
  exact h2.hasDerivWithinAt

omit [IsManifold I ∞ X] in
/-- A function whose differential is positive on the velocities of a `C¹` arc increases strictly along it. -/
theorem strictMonoOn_along {c : ℝ → X} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) {f : X → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 < dreal f (c s) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ))) :
    StrictMonoOn (f ∘ c) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    (fun s hs => (hasDerivWithinAt_along hc hs (hf s hs)).continuousWithinAt) fun s hs => ?_
  rw [interior_Icc] at hs
  have hs' := Ioo_subset_Icc_self hs
  rw [((hasDerivWithinAt_along hc hs' (hf s hs')).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  exact h s hs'

omit [IsManifold I ∞ X] in
/-- A function whose differential is not negative on the velocities of a `C¹` arc does not decrease along it. -/
theorem monotoneOn_along {c : ℝ → X} (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)) {f : X → ℝ}
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, MDifferentiableAt I 𝓘(ℝ, ℝ) f (c s))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ dreal f (c s) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ))) :
    MonotoneOn (f ∘ c) (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun s hs => (hasDerivWithinAt_along hc hs (hf s hs)).continuousWithinAt) (fun s hs => ?_) fun s hs => ?_
  all_goals
    rw [interior_Icc] at hs
    have hs' := Ioo_subset_Icc_self hs
    have h1 := (hasDerivWithinAt_along hc hs' (hf s hs')).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  · exact h1.differentiableAt.differentiableWithinAt
  · rw [h1.deriv]; exact h s hs'

/-! ### § 5. The chronological relation of a metric, causal curves, time functions -/

/-- `y ≪ z` in `U`, for `(g, V)`: a finite non-empty chain of future time-like arcs in `U` goes from `y` to `z`. This is
`lt_iff` of `IsCausalityOf`. -/
def Chron (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (U : Set X) (y z : X) : Prop :=
  TransGen (fun a b => ∃ c, g.IsTimelikeArc V U c a b) y z

/-- `y ≤ z` in `U`, for `(g, V)`, by arcs: a finite chain, maybe empty, of future causal arcs in `U` goes from `y` to `z`.
This is `le_iff` of `IsCausalityOf`, without `y ∈ U`. -/
def ArcLe (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (U : Set X) (y z : X) : Prop :=
  ReflTransGen (fun a b => ∃ c, g.IsCausalArc V U c a b) y z

/-- **A causal curve of `(X, g, V)`** over the interval `J`: `c` is continuous, and for every metric `g′` with `g ≺ g′` it is
locally chronological for `g′`: near every `s₀ ∈ J`, and in every neighbourhood `U` of `c(s₀)`, for `s < t` either
`c s = c t` or `c s ≪ c t` in `U` for `g′`. The curve is future oriented, it may stop, and no derivative is asked. -/
structure IsCausalCurveOn (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (J : Set ℝ) (c : ℝ → X) : Prop where
  ordConnected : J.OrdConnected
  continuousOn : ContinuousOn c J
  local_chron : ∀ g' : LorentzMetric I X, g ≺ g' → ∀ s₀ ∈ J, ∀ U ∈ 𝓝 (c s₀), ∃ N ∈ 𝓝 s₀,
    ∀ s ∈ J ∩ N, ∀ t ∈ J ∩ N, s < t → c s = c t ∨ g'.Chron V U (c s) (c t)

/-- **A time function of `(X, g, V)`** (l.2375–2376: « maps `T : M → ℝ` which are strictly increasing along any future
oriented causal curve »), here also continuous: `T(c r) < T(c r′)` for `r < r′` as soon as the causal curve `c` is not
constant on `[r, r′]`, as in DEC-338 (b). -/
def IsTimeFunction (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (T : X → ℝ) : Prop :=
  Continuous T ∧ ∀ (J : Set ℝ) (c : ℝ → X), g.IsCausalCurveOn V J c → ∀ r ∈ J, ∀ r' ∈ J,
    (∃ s ∈ Icc r r', c s ≠ c r) → T (c r) < T (c r')

theorem Chron.mono {U U' : Set X} {y z : X} (h : g.Chron V U y z) (hU : U ⊆ U') : g.Chron V U' y z :=
  TransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, hc.mono hU⟩) h

theorem ArcLe.mono {U U' : Set X} {y z : X} (h : g.ArcLe V U y z) (hU : U ⊆ U') : g.ArcLe V U' y z :=
  ReflTransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, hc.mono hU⟩) h

theorem Chron.arcLe {U : Set X} {y z : X} (h : g.Chron V U y z) : g.ArcLe V U y z :=
  (TransGen.mono (fun _ _ ⟨c, hc⟩ => ⟨c, hc.1⟩) h).to_reflTransGen

/-- If `g ≺ g′`, points joined by causal arcs of `g` are equal or `≪` for `g′`, in the same set. -/
theorem ArcLe.eq_or_chron (hV : g.IsTimeOrientation V) (h : g ≺ g') {U : Set X} {y z : X} (hyz : g.ArcLe V U y z) :
    y = z ∨ g'.Chron V U y z := by
  rcases reflTransGen_iff_eq_or_transGen.1 hyz with h1 | h1
  · exact .inl h1.symm
  · exact .inr (h1.mono fun _ _ ⟨_, hc⟩ => ⟨_, h.isTimelikeArc hV hc⟩)

theorem chron_reverse {U : Set X} {y z : X} (h : g.Chron V U y z) : g.Chron (fun x => -V x) U z y :=
  transGen_swap.1 (TransGen.mono (fun _ _ ⟨_, hc⟩ => ⟨_, hc.reverse⟩) h)

/-- **Curves that are locally chains of causal arcs are causal curves.** This is the test for the causal curves of
another theory, continuous only. -/
theorem isCausalCurveOn_of_locally (hV : g.IsTimeOrientation V) {J : Set ℝ} {c : ℝ → X} (hJ : J.OrdConnected)
    (hc : ContinuousOn c J) (h : ∀ s₀ ∈ J, ∀ U ∈ 𝓝 (c s₀), ∃ N ∈ 𝓝 s₀, ∀ s ∈ J ∩ N, ∀ t ∈ J ∩ N, s < t →
      g.ArcLe V U (c s) (c t)) : g.IsCausalCurveOn V J c :=
  ⟨hJ, hc, fun _ hg' s₀ hs₀ U hU => (h s₀ hs₀ U hU).imp fun _ ⟨hN, hN'⟩ =>
    ⟨hN, fun s hs t ht hst => (hN' s hs t ht hst).eq_or_chron hV hg'⟩⟩

/-- **Every future causal arc is a causal curve** over `[0, 1]`. -/
theorem IsCausalArc.isCausalCurveOn (hV : g.IsTimeOrientation V) {U : Set X} {c : ℝ → X} {y z : X}
    (hc : g.IsCausalArc V U c y z) : g.IsCausalCurveOn V (Icc 0 1) c := by
  refine isCausalCurveOn_of_locally hV ordConnected_Icc hc.contMDiffOn.continuousOn fun s₀ hs₀ U hU => ?_
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1 (hc.contMDiffOn.continuousOn s₀ hs₀ hU)
  refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun s hs t ht hst => .single ⟨_, hc.piece hs.1 ht.1 hst fun r hr => hN ⟨?_, ?_⟩⟩⟩
  · exact (convex_ball s₀ ε).ordConnected.out hs.2 ht.2 hr
  · exact ordConnected_Icc.out hs.1 ht.1 hr

/-- If `g₀ ≺ g`, a causal curve of `g₀` is one of `g` (l.2418). -/
theorem Dominates.isCausalCurveOn (h : g ≺ g') {J : Set ℝ} {c : ℝ → X} (hc : g.IsCausalCurveOn V J c) :
    g'.IsCausalCurveOn V J c :=
  ⟨hc.ordConnected, hc.continuousOn, fun g'' hg'' => hc.local_chron g'' (h.trans hg'')⟩

/-- **A time function of `g` is one of every `g₀ ≺ g`** (l.2416–2418). -/
theorem IsTimeFunction.of_dominates {T : X → ℝ} (hT : g'.IsTimeFunction V T) (h : g ≺ g') : g.IsTimeFunction V T :=
  ⟨hT.1, fun J c hc => hT.2 J c (h.isCausalCurveOn hc)⟩

omit [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] in
/-- A transitive relation that holds locally along `c`, up to equality, holds from one end to the other, up to equality. -/
theorem eq_or_rel_of_locally {R : X → X → Prop} (hR : ∀ {x y z}, R x y → R y z → R x z) {c : ℝ → X} {s t : ℝ}
    (hst : s ≤ t) (h : ∀ s₀ ∈ Icc s t, ∃ N ∈ 𝓝 s₀, ∀ a ∈ Icc s t ∩ N, ∀ b ∈ Icc s t ∩ N, a < b →
      c a = c b ∨ R (c a) (c b)) : c s = c t ∨ R (c s) (c t) := by
  choose! N hN hN' using h
  obtain ⟨τ, h0, hmono, ⟨m, hm⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc hst
    (c := fun s₀ : Icc s t => Subtype.val ⁻¹' interior (N s₀)) (fun s₀ => isOpen_interior.preimage continuous_subtype_val)
    fun s₀ _ => mem_iUnion.2 ⟨s₀, mem_interior_iff_mem_nhds.2 (hN s₀ s₀.2)⟩
  have key : ∀ n, c s = c (τ n) ∨ R (c s) (c (τ n)) := fun n => by
    induction n with
    | zero => rw [h0]; exact .inl rfl
    | succ n ih =>
      obtain ⟨s₀, hs₀⟩ := hτ n
      have hle := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with h1 | h1
      · rwa [← h1]
      have h2 := hN' s₀ s₀.2 (τ n) ⟨(τ n).2, interior_subset (hs₀ ⟨le_rfl, hle⟩)⟩ (τ (n + 1))
        ⟨(τ (n + 1)).2, interior_subset (hs₀ ⟨hle, le_rfl⟩)⟩ h1
      rcases ih with h3 | h3 <;> rcases h2 with h4 | h4
      · exact .inl (h3.trans h4)
      · exact .inr (h3 ▸ h4)
      · exact .inr (h4 ▸ h3)
      · exact .inr (hR h3 h4)
  have := key m
  rwa [hm m le_rfl] at this

/-- **From local to global**: along a causal curve of `g` that stays in the open set `U` over `[s, t]`, for `g ≺ g′` the ends
are equal or `c s ≪ c t` in `U` for `g′`. -/
theorem IsCausalCurveOn.eq_or_chron {J : Set ℝ} {c : ℝ → X} (hc : g.IsCausalCurveOn V J c) (h : g ≺ g') {U : Set X}
    (hU : IsOpen U) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s ≤ t) (hcU : MapsTo c (Icc s t) U) :
    c s = c t ∨ g'.Chron V U (c s) (c t) := by
  have hJ : Icc s t ⊆ J := hc.ordConnected.out hs ht
  refine eq_or_rel_of_locally (R := g'.Chron V U) (fun h1 h2 => h1.trans h2) hst fun s₀ h0 => ?_
  obtain ⟨N, hN, hN'⟩ := hc.local_chron g' h s₀ (hJ h0) U (hU.mem_nhds (hcU h0))
  exact ⟨N, hN, fun a ha b hb => hN' a ⟨hJ ha.1, ha.2⟩ b ⟨hJ hb.1, hb.2⟩⟩

/-- Along a causal curve of `g` that is not constant on `[s, t]`, `c s ≪ c t` for every `g′` with `g ≺ g′`. -/
theorem IsCausalCurveOn.chron {J : Set ℝ} {c : ℝ → X} (hc : g.IsCausalCurveOn V J c) (h : g ≺ g') {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (hne : ∃ r ∈ Icc s t, c r ≠ c s) : g'.Chron V univ (c s) (c t) := by
  obtain ⟨r, hr, hne⟩ := hne
  have hrJ := hc.ordConnected.out hs ht hr
  have h1 := (hc.eq_or_chron h isOpen_univ hs hrJ hr.1 (mapsTo_univ _ _)).resolve_left hne.symm
  rcases hc.eq_or_chron h isOpen_univ hrJ ht hr.2 (mapsTo_univ _ _) with h2 | h2
  · exact h2 ▸ h1
  · exact h1.trans h2

/-- `f` increases strictly from `y` to `z` if `y ≪ z` and `df(v) > 0` on the future time-like vectors. -/
theorem Chron.lt {U : Set X} {y z : X} (h : g.Chron V U y z) {f : X → ℝ} (hf : ∀ x ∈ U, MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hpos : ∀ x ∈ U, ∀ v : TangentSpace I x, g.IsTimelike v → g.val x (V x) v < 0 → 0 < dreal f x v) : f y < f z := by
  have key : ∀ a b, (∃ c, g.IsTimelikeArc V U c a b) → f a < f b := by
    rintro a b ⟨c, hc⟩
    have := strictMonoOn_along hc.1.contMDiffOn (fun s hs => hf _ (hc.1.mapsTo hs))
      (fun s hs => hpos _ (hc.1.mapsTo hs) _ (hc.2 s hs) (hc.1.future s hs)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) one_pos
    simpa [hc.1.left, hc.1.right] using this
  induction h with
  | single h => exact key _ _ h
  | tail _ h ih => exact ih.trans (key _ _ h)

/-- **A `C^∞` function with `dT(v) > 0` for every future causal `v` is a time function.** A causal curve is chronological
for the metric `g − dT²` of § 3. -/
theorem isTimeFunction_of_temporal (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : ContMDiff I 𝓘(ℝ, ℝ) ∞ T)
    (hpos : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → g.val x (V x) v < 0 → 0 < dreal T x v) :
    g.IsTimeFunction V T := by
  have hd : ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → dreal T x v ≠ 0 := fun x v hv => by
    rcases lt_or_gt_of_ne ((hV.timelike x).val_ne_zero hv) with h | h
    · exact (hpos x v hv h).ne'
    · have h1 := hpos x (-v) ⟨neg_ne_zero.2 hv.1, by simpa using hv.2⟩ (by simpa using h)
      intro h0
      rw [map_neg, h0, neg_zero] at h1
      exact h1.false
  refine ⟨hT.continuous, fun J c hc r hr r' hr' hne => (hc.chron (g' := g.subDiffSq T hT hd) dominates_subSq hr hr'
    hne).lt (fun x _ => hT.mdifferentiable (by simp) x) fun x _ v hv hVv => ?_⟩
  have h0 := dreal_ne_zero_of_subDiffSq hv
  by_contra hn
  have hneg : dreal T x v < 0 := lt_of_le_of_ne (not_lt.1 hn) h0
  have hV0 : 0 < dreal T x (V x) := hpos x (V x) (hV.timelike x).isCausal (hV.timelike x)
  have hV1 : (g.subDiffSq T hT hd).IsTimelike (V x) := dominates_subSq x _ (hV.timelike x).isCausal
  have hv1 : (g.subDiffSq T hT hd).val x v v < 0 := hv
  have hV2 : (g.subDiffSq T hT hd).val x (V x) (V x) < 0 := hV1
  refine dreal_ne_zero_of_subDiffSq (hd := hd) (hT := hT) (v := (-dreal T x v) • V x + dreal T x (V x) • v) ?_
    (by simp; ring)
  have h1 : (g.subDiffSq T hT hd).val x ((-dreal T x v) • V x + dreal T x (V x) • v)
      ((-dreal T x v) • V x + dreal T x (V x) • v) =
      dreal T x v ^ 2 * (g.subDiffSq T hT hd).val x (V x) (V x) -
        2 * (dreal T x v * dreal T x (V x)) * (g.subDiffSq T hT hd).val x (V x) v +
        dreal T x (V x) ^ 2 * (g.subDiffSq T hT hd).val x v v := by
    simp [(g.subDiffSq T hT hd).symm x v (V x)]; ring
  show (g.subDiffSq T hT hd).val x _ _ < 0
  rw [h1]
  nlinarith [mul_pos (pow_pos (neg_pos.2 hneg) 2) (neg_pos.2 hV2), mul_pos (pow_pos hV0 2) (neg_pos.2 hv1),
    mul_pos (mul_pos (neg_pos.2 hneg) hV0) (neg_pos.2 hVv)]

/-- A future causal arc is not constant. -/
theorem IsCausalArc.exists_ne {U : Set X} {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) :
    ∃ s ∈ Icc (0 : ℝ) 1, c s ≠ c 0 := by
  by_contra hn
  push Not at hn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine (hc.causal 0 h0).1 ?_
  rw [mfderivWithin_congr (f₁ := c) (f := fun _ => c 0) hn rfl, mfderivWithin_const]
  rfl

/-- **A time function increases strictly from one end of a future causal arc to the other.** -/
theorem IsTimeFunction.lt_of_arc (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) {U : Set X}
    {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) : T y < T z := by
  have := hT.2 _ c (hc.isCausalCurveOn hV) 0 (by simp) 1 (by simp) hc.exists_ne
  rwa [hc.left, hc.right] at this

/-! ### § 6. The cones in a chart -/

section Chart

/-- The differential at `x` of the chart of `X` at `p`. -/
def toE (p x : X) : TangentSpace I x →L[ℝ] E := (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x

/-- Its inverse. -/
def ofE (p x : X) : E →L[ℝ] TangentSpace I x := (trivializationAt E (TangentSpace I) p).symmL ℝ x

omit [IsManifold I ∞ X] in
theorem mem_baseSet_iff [IsManifold I 1 X] {p x : X} :
    x ∈ (trivializationAt E (TangentSpace I) p).baseSet ↔ x ∈ (extChartAt I p).source := by
  rw [TangentBundle.trivializationAt_baseSet, extChartAt_source]

theorem ofE_toE {p x : X} (hx : x ∈ (extChartAt I p).source) (v : TangentSpace I x) : ofE p x (toE p x v) = v :=
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  (trivializationAt E (TangentSpace I) p).symmL_continuousLinearMapAt (mem_baseSet_iff.2 hx) v

theorem toE_ofE {p x : X} (hx : x ∈ (extChartAt I p).source) (u : E) : toE (I := I) p x (ofE p x u) = u :=
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  (trivializationAt E (TangentSpace I) p).continuousLinearMapAt_symmL (mem_baseSet_iff.2 hx) u

/-- The form `g_x` read in the chart at `p`. -/
def coordForm (g : LorentzMetric I X) (p x : X) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (ofE p x)).comp ((g.val x).comp (ofE p x))

theorem coordForm_apply (p x : X) (u v : E) : g.coordForm p x u v = g.val x (ofE p x u) (ofE p x v) := rfl

theorem contMDiffAt_coordForm (g : LorentzMetric I X) (p : X) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (g.coordForm p) p := by
  have h1 := (contMDiffAt_section p).1 (g.smooth p)
  have hU : ∀ᶠ x in 𝓝 p, x ∈ (chartAt H p).source := (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  refine h1.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  ext v w
  symm
  refine (inCoordinates_apply_eq₂ (F₁ := E) (E₁ := fun x : X ↦ TangentSpace I x) (F₂ := E)
    (E₂ := fun x : X ↦ TangentSpace I x) (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ)
    (by simpa using hx) (by simpa using hx) (by simp)).trans ?_
  simp [coordForm_apply, ofE]

theorem continuousAt_toE (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle I X)) (p : X) :
    ContinuousAt (fun x => toE p x (V x)) p := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have h1 := ((FiberBundle.continuousAt_totalSpace E _).1 (hV.continuousAt (x := p))).2
  have hU : ∀ᶠ x in 𝓝 p, x ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    (trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ p)
  refine h1.congr (hU.mono fun x hx => ?_)
  show _ = (trivializationAt E (TangentSpace I) p).linearMapAt ℝ x (V x)
  rw [Trivialization.coe_linearMapAt_of_mem _ hx]

/-- The vector `u` of `E` is, at `x`, in the open future cone of `(g, V)`. -/
def InCone (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (p x : X) (u : E) : Prop :=
  g.IsTimelike (ofE p x u) ∧ g.val x (V x) (ofE p x u) < 0

/-- Being in the open future cone is an open condition on the point and the vector. -/
theorem eventually_inCone (hV : g.IsTimeOrientation V) {p : X} {u : E} (h : g.InCone V p p u) :
    ∀ᶠ q : X × E in 𝓝 (p, u), g.InCone V p q.1 q.2 := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hB : ContinuousAt (fun q : X × E => g.coordForm p q.1) (p, u) :=
    (contMDiffAt_coordForm g p).continuousAt.comp_of_eq continuousAt_fst rfl
  have hv : ContinuousAt (fun q : X × E => toE p q.1 (V q.1)) (p, u) :=
    (continuousAt_toE hV.continuous p).comp_of_eq continuousAt_fst rfl
  have h1 : ContinuousAt (fun q : X × E => g.coordForm p q.1 q.2 q.2) (p, u) :=
    (hB.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have h2 : ContinuousAt (fun q : X × E => g.coordForm p q.1 (toE p q.1 (V q.1)) q.2) (p, u) :=
    (hB.clm_apply hv).clm_apply continuousAt_snd
  have hs : ∀ᶠ q : X × E in 𝓝 (p, u), q.1 ∈ (extChartAt I p).source :=
    continuousAt_fst.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  have h2p : g.coordForm p p (toE p p (V p)) u < 0 := by rw [coordForm_apply, ofE_toE hp]; exact h.2
  filter_upwards [h1.eventually_lt_const h.1, h2.eventually_lt_const h2p, hs] with q hq1 hq2 hq3
  rw [coordForm_apply, ofE_toE hq3] at hq2
  exact ⟨hq1, hq2⟩

/-- Being out of the closed future cone is an open condition on the point and the vector. -/
theorem eventually_pos (hV : g.IsTimeOrientation V) {p : X} {u : E}
    (h : 0 < g.val p (ofE p p u) (ofE p p u) ∨ 0 < g.val p (V p) (ofE p p u)) :
    ∀ᶠ q : X × E in 𝓝 (p, u), 0 < g.val q.1 (ofE p q.1 q.2) (ofE p q.1 q.2) ∨ 0 < g.val q.1 (V q.1) (ofE p q.1 q.2) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hB : ContinuousAt (fun q : X × E => g.coordForm p q.1) (p, u) :=
    (contMDiffAt_coordForm g p).continuousAt.comp_of_eq continuousAt_fst rfl
  have hv : ContinuousAt (fun q : X × E => toE p q.1 (V q.1)) (p, u) :=
    (continuousAt_toE hV.continuous p).comp_of_eq continuousAt_fst rfl
  have h1 : ContinuousAt (fun q : X × E => g.coordForm p q.1 q.2 q.2) (p, u) :=
    (hB.clm_apply continuousAt_snd).clm_apply continuousAt_snd
  have h2 : ContinuousAt (fun q : X × E => g.coordForm p q.1 (toE p q.1 (V q.1)) q.2) (p, u) :=
    (hB.clm_apply hv).clm_apply continuousAt_snd
  have hs : ∀ᶠ q : X × E in 𝓝 (p, u), q.1 ∈ (extChartAt I p).source :=
    continuousAt_fst.eventually ((isOpen_extChartAt_source p).mem_nhds hp)
  rcases h with h | h
  · exact (h1.eventually_const_lt h).mono fun q hq => .inl hq
  · have h2p : 0 < g.coordForm p p (toE p p (V p)) u := by rw [coordForm_apply, ofE_toE hp]; exact h
    filter_upwards [h2.eventually_const_lt h2p, hs] with q hq2 hq3
    rw [coordForm_apply, ofE_toE hq3] at hq2
    exact .inr hq2

omit [IsManifold I ∞ X] in
/-- Around `p`, a neighbourhood given by a ball of the chart, in which a given condition holds. -/
theorem exists_chart_ball [BoundarylessManifold I X] {p : X} {P : X → Prop} (hP : ∀ᶠ x in 𝓝 p, P x) :
    ∃ r > 0, Metric.ball (extChartAt I p p) r ⊆ (extChartAt I p).target ∧
      ∀ y ∈ Metric.ball (extChartAt I p p) r, P ((extChartAt I p).symm y) := by
  have h1 : ∀ᶠ y in 𝓝 (extChartAt I p p), P ((extChartAt I p).symm y) :=
    (continuousAt_extChartAt_symm p).eventually (by rwa [extChartAt_to_inv])
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (mem_interior_iff_mem_nhds.1
    ((I.isInteriorPoint_iff (x := p)).1 BoundarylessManifold.isInteriorPoint)))
  exact ⟨r, hr, fun y hy => (h y hy).2, fun y hy => (h y hy).1⟩

/-- **A segment of a chart is a time-like arc** if its direction is in the open future cone at each of its points. -/
theorem isTimelikeArc_segment [BoundarylessManifold I X] {p a b : X} {U : Set X} (ha : a ∈ (extChartAt I p).source)
    (hb : b ∈ (extChartAt I p).source)
    (hs : ∀ y ∈ segment ℝ (extChartAt I p a) (extChartAt I p b), y ∈ (extChartAt I p).target ∧
      (extChartAt I p).symm y ∈ U ∧ g.InCone V p ((extChartAt I p).symm y) (extChartAt I p b - extChartAt I p a)) :
    ∃ c, g.IsTimelikeArc V U c a b := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  set φ := extChartAt I p with hφ
  set γ : ℝ → E := fun s => φ a + s • (φ b - φ a) with hγ
  have hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ segment ℝ (φ a) (φ b) := fun s hs => by
    rw [segment_eq_image']; exact ⟨s, hs, rfl⟩
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (fun s => φ.symm (γ s)) (Icc 0 1) :=
    ((contMDiffOn_extChartAt_symm (n := 1) p).comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn
      fun s h => (hs _ (hγs s h)).1)
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (fun s => φ.symm (γ s)) (Icc 0 1) s (1 : ℝ) =
      ofE p (φ.symm (γ s)) (φ b - φ a) := fun s h => by
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) s
        (ContinuousLinearMap.toSpanSingleton ℝ (φ b - φ a)) := by
      have : HasDerivAt γ (φ b - φ a) s := by
        simpa [hγ] using ((hasDerivAt_id s).smul_const (φ b - φ a)).const_add (φ a)
      exact this.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
    have ht := (hs _ (hγs s h)).1
    have h2 := (mdifferentiableWithinAt_extChartAt_symm (I := I) (x := p) ht).hasMFDerivWithinAt
    have h3 := (h2.comp s h1 fun r hr =>
      extChartAt_target_subset_range p (hs _ (hγs r hr)).1).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc one_pos s h))
    have h4 := congrArg (fun L => L (1 : ℝ)) h3
    refine h4.trans ?_
    have hx : φ.symm (γ s) ∈ (chartAt H p).source := by
      rw [← extChartAt_source I p]; exact φ.map_target ht
    rw [ofE, TangentBundle.symmL_trivializationAt hx, φ.right_inv ht]
    show mfderivWithin 𝓘(ℝ, E) I φ.symm (range I) (γ s) ((1 : ℝ) • (φ b - φ a)) = _
    rw [one_smul]
    rfl
  have hv' : ∀ s ∈ Icc (0 : ℝ) 1, g.IsTimelike (mfderivWithin 𝓘(ℝ, ℝ) I (fun s => φ.symm (γ s)) (Icc 0 1) s (1 : ℝ)) :=
    fun s h => by rw [hv s h]; exact (hs _ (hγs s h)).2.2.1
  refine ⟨_, ⟨hsm, by simp only [hγ, zero_smul, add_zero]; exact φ.left_inv ha, by simp only [hγ, one_smul, add_sub_cancel]; exact φ.left_inv hb,
    fun s h => (hs _ (hγs s h)).2.1, fun s h => (hv' s h).isCausal, fun s h => ?_⟩, hv'⟩
  rw [hv s h]
  exact (hs _ (hγs s h)).2.2.2

theorem InCone.smul {p x : X} {u : E} (h : g.InCone V p x u) {k : ℝ} (hk : 0 < k) : g.InCone V p x (k • u) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : g.val x (ofE p x u) (ofE p x u) < 0 := h1
  refine ⟨?_, ?_⟩
  · show g.val x (ofE p x (k • u)) (ofE p x (k • u)) < 0
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    nlinarith [mul_pos (mul_pos hk hk) (neg_pos.2 h1')]
  · rw [map_smul, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hk h2

/-- The velocity of `φ ∘ c` in the chart `φ` at `p`. -/
theorem hasDerivWithinAt_chart {c : ℝ → X} {J : Set ℝ} {s : ℝ} {L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (c s)}
    (hc : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c J s L) {p : X} (hs : c s ∈ (extChartAt I p).source) :
    HasDerivWithinAt (fun r => extChartAt I p (c r)) (toE p (c s) (L (1 : ℝ))) J s := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hs' : c s ∈ (chartAt H p).source := by rwa [← extChartAt_source I p]
  have h1 := (mdifferentiableAt_extChartAt (I := I) hs').hasMFDerivAt.comp_hasMFDerivWithinAt s hc
  have h2 : HasFDerivWithinAt (fun r => extChartAt I p (c r)) (show ℝ →L[ℝ] E from
      (mfderiv I 𝓘(ℝ, E) (extChartAt I p) (c s)).comp L) J s := h1.hasFDerivWithinAt
  rw [toE, TangentBundle.continuousLinearMapAt_trivializationAt hs']
  exact h2.hasDerivWithinAt

/-- The end of a time-like arc can be moved: from `b` one still goes to every point near `c 1`. -/
theorem IsTimelikeArc.eventually_chron [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {U : Set X} (hU : IsOpen U)
    {c : ℝ → X} {b z : X} (hc : g.IsTimelikeArc V U c b z) : ∀ᶠ z' in 𝓝 z, g.Chron V U b z' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain rfl := hc.1.left
  obtain rfl := hc.1.right
  set φ := extChartAt I (c 1) with hφ
  have hp : c 1 ∈ φ.source := mem_extChartAt_source (c 1)
  set u := toE (c 1) (c 1) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) 1 (1 : ℝ)) with hu
  have hcone : g.InCone V (c 1) (c 1) u := by
    refine ⟨?_, ?_⟩ <;> rw [hu, ofE_toE hp]
    · exact hc.2 1 h1
    · exact hc.1.future 1 h1
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (by simpa only [nhds_prod_eq] using eventually_inCone hV hcone)
  obtain ⟨r, hr, hrt, hrP⟩ := exists_chart_ball (I := I) (hP.and (hU.mem_nhds (hc.1.mapsTo h1)))
  have hQ' : ∀ᶠ v in 𝓝 u, ∀ᶠ w in 𝓝 v, Q w := hQ.eventually_nhds
  have hder := hasDerivWithinAt_chart (((hc.1.contMDiffOn 1 h1).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt) hp
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hder
  -- a parameter `s < 1` near `1`
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ)).NeBot :=
    accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc one_pos 1 h1))
  have hcont : Tendsto c (𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ)) (𝓝 (c 1)) :=
    (hc.1.contMDiffOn.continuousOn 1 h1).mono_left (nhdsWithin_mono _ sdiff_subset)
  have hball : ∀ᶠ x in 𝓝 (c 1), x ∈ φ.source ∧ φ x ∈ Metric.ball (φ (c 1)) r :=
    (eventually_mem_set.2 ((isOpen_extChartAt_source (c 1)).mem_nhds hp)).and
      ((continuousAt_extChartAt (c 1)).eventually (Metric.ball_mem_nhds _ hr))
  have hpos : ∀ᶠ s : ℝ in 𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ), 0 < s := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  have hself : ∀ᶠ s : ℝ in 𝓝[Icc (0 : ℝ) 1 \ {1}] (1 : ℝ), s ∈ Icc (0 : ℝ) 1 \ {1} := self_mem_nhdsWithin
  obtain ⟨s, hsQ, hsb, hs0, hsm⟩ := ((hslope.eventually hQ').and ((hcont.eventually hball).and (hpos.and hself))).exists
  have hs1 : s < 1 := lt_of_le_of_ne hsm.1.2 hsm.2
  have hk : 0 < 1 - s := sub_pos.2 hs1
  have hslope_eq : slope (fun r => φ (c r)) 1 s = (1 - s)⁻¹ • (φ (c 1) - φ (c s)) := by
    rw [slope_def_module, ← neg_sub (1 : ℝ) s, inv_neg, neg_smul, ← smul_neg, neg_sub]
  have hlim : Tendsto (fun z' => (1 - s)⁻¹ • (φ z' - φ (c s))) (𝓝 (c 1)) (𝓝 ((1 - s)⁻¹ • (φ (c 1) - φ (c s)))) :=
    ((continuousAt_extChartAt (c 1)).sub continuousAt_const).const_smul _
  rw [hslope_eq] at hsQ
  filter_upwards [hlim.eventually hsQ, hball] with z' hz1 hz2
  have h3 : g.Chron V U (c 0) (c s) := .single ⟨_, hc.piece (by simp) hsm.1 hs0
    (hc.1.mapsTo.mono_left (Icc_subset_Icc_right hs1.le))⟩
  refine h3.tail (isTimelikeArc_segment (p := c 1) hsb.1 hz2.1 fun y hy => ?_)
  have hy' : y ∈ Metric.ball (φ (c 1)) r := (convex_ball _ _).segment_subset hsb.2 hz2.2 hy
  refine ⟨hrt hy', (hrP y hy').2, ?_⟩
  have := (hPQ (hrP y hy').1 hz1).smul hk
  rwa [smul_smul, mul_inv_cancel₀ hk.ne', one_smul] at this

/-- **The chronological future is open**: `{z | y ≪ z in U}`, `U` open. -/
theorem isOpen_chron_right [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {U : Set X} (hU : IsOpen U) (y : X) :
    IsOpen {z | g.Chron V U y z} := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  rcases TransGen.tail'_iff.1 hz with ⟨b, hb, c, hc⟩
  refine (hc.eventually_chron hV hU).mono fun z' hz' => ?_
  exact TransGen.trans_right hb hz'

theorem IsTimeOrientation.neg (hV : g.IsTimeOrientation V) : g.IsTimeOrientation (fun x => -V x) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  refine ⟨?_, fun x => by simpa [IsTimelike] using hV.timelike x⟩
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E)) 0 fun x ↦ (⟨x, V x⟩ : TangentBundle I X) := contMDiff_zero_iff.2 hV.continuous
  exact contMDiff_zero_iff.1 h1.neg_section

/-- **The chronological past is open.** -/
theorem isOpen_chron_left [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {U : Set X} (hU : IsOpen U) (y : X) :
    IsOpen {z | g.Chron V U z y} := by
  have : {z | g.Chron V U z y} = {z | g.Chron (fun x => -V x) U y z} := by
    ext z
    refine ⟨chron_reverse, fun h => ?_⟩
    have h1 := chron_reverse (show g.Chron (fun x => -V x) U y z from h)
    simp only [neg_neg] at h1
    exact h1
  rw [this]
  exact isOpen_chron_right hV.neg hU y

end Chart

/-! ### § 7. The Causality of a time-oriented metric -/

section Causality

theorem ArcLe.mem_right {U : Set X} {y z : X} (h : g.ArcLe V U y z) (hy : y ∈ U) : z ∈ U := by
  rcases ReflTransGen.cases_tail h with h1 | ⟨b, -, c, hc⟩
  · exact h1 ▸ hy
  · exact hc.right ▸ hc.mapsTo (by simp)

theorem Chron.mem {U : Set X} {y z : X} (h : g.Chron V U y z) : y ∈ U ∧ z ∈ U := by
  have h1 : y ∈ U := by
    rcases TransGen.head'_iff.1 h with ⟨b, ⟨c, hc⟩, -⟩
    exact hc.1.left ▸ hc.1.mapsTo (by simp)
  exact ⟨h1, h.arcLe.mem_right h1⟩

/-- The precausality of `(g, V)`: chains of arcs in each open set. -/
def arcPrecausality (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) : Causal.Precausality X where
  le U y z := y ∈ U ∧ g.ArcLe V U y z
  lt U y z := g.Chron V U y z
  le_mem_left h := h.1
  le_mem_right h := h.2.mem_right h.1
  lt_mem_left h := h.mem.1
  lt_mem_right h := h.mem.2
  le_refl h := ⟨h, .refl⟩
  le_trans h h' := ⟨h.1, h.2.trans h'.2⟩
  lt_trans h h' := h.trans h'
  le_mono hU _ _ h := ⟨hU h.1, h.2.mono hU⟩
  lt_mono hU _ _ h := h.mono hU

/-- A relation given by the pieces of a curve is a chain of the same relation in the members of a cover. -/
theorem transGen_of_cover {R : Set X → X → X → Prop} {c : ℝ → X} (hc : ContinuousOn c (Icc 0 1))
    (hR : ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, r < r' → ∀ U, MapsTo c (Icc r r') U → R U (c r) (c r'))
    {S : Set (Opens X)} {W : Opens X} (hW : MapsTo c (Icc 0 1) W) (hS : ∀ x ∈ W, ∃ O ∈ S, x ∈ O) :
    TransGen (fun a b => ∃ O ∈ S, R ((W ⊓ O : Opens X) : Set X) a b) (c 0) (c 1) := by
  have hc' : Continuous fun s : Icc (0 : ℝ) 1 => c s := continuousOn_iff_continuous_restrict.1 hc
  obtain ⟨τ, h0, hmono, ⟨m, hm⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc (zero_le_one' ℝ)
    (c := fun O : S => (fun s : Icc (0 : ℝ) 1 => c s) ⁻¹' ((W ⊓ O.1 : Opens X) : Set X))
    (fun O => (W ⊓ O.1).isOpen.preimage hc') fun s _ => by
      obtain ⟨O, hO, hsO⟩ := hS _ (hW s.2)
      exact mem_iUnion.2 ⟨⟨O, hO⟩, hW s.2, hsO⟩
  have key : ∀ n, (τ n : ℝ) = 0 ∨ TransGen (fun a b => ∃ O ∈ S, R ((W ⊓ O : Opens X) : Set X) a b) (c 0) (c (τ n)) := by
    intro n
    induction n with
    | zero => rw [h0]; exact .inl rfl
    | succ n ih =>
      have hle := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with h1 | h1
      · rwa [← h1]
      obtain ⟨O, hO⟩ := hτ n
      have h2 := hR (τ n) (τ n).2 (τ (n + 1)) (τ (n + 1)).2 h1 ((W ⊓ O.1 : Opens X) : Set X) fun s hs =>
        hO (show (⟨s, (τ n).2.1.trans hs.1, hs.2.trans (τ (n + 1)).2.2⟩ : Icc (0 : ℝ) 1) ∈ _ from ⟨hs.1, hs.2⟩)
      rcases ih with h3 | h3
      · rw [h3] at h2; exact .inr (.single ⟨O.1, O.2, h2⟩)
      · exact .inr (h3.tail ⟨O.1, O.2, h2⟩)
  have := key m
  rw [hm m le_rfl] at this
  exact this.resolve_left one_ne_zero

/-- **The relations glue** (lean-causal's `Glues`, unfolded: the clause is a field of its `Causality` at a later version
than the one of this package): for a cover `S` of `W`, a relation in `U ⊆ W` is a chain of relations in the `U ∩ O`,
`O ∈ S`. -/
theorem arcPrecausality_glues (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (W : Opens X)
    (S : Set (Opens X)) (hS : ∀ x ∈ W, ∃ O ∈ S, x ∈ O) (U : Opens X) (hU : U ≤ W) (x y : X) :
    ((g.arcPrecausality V).le U x y → TransGen (fun a b => ∃ O ∈ S, (g.arcPrecausality V).le (U ⊓ O) a b) x y) ∧
      ((g.arcPrecausality V).lt U x y → TransGen (fun a b => ∃ O ∈ S, (g.arcPrecausality V).lt (U ⊓ O) a b) x y) := by
  have hS' : ∀ x ∈ U, ∃ O ∈ S, x ∈ O := fun x hx => hS x (hU hx)
  constructor
  · rintro ⟨hx, h⟩
    have h0 : TransGen (fun a b => ∃ O ∈ S, (g.arcPrecausality V).le (U ⊓ O) a b) x x := by
      obtain ⟨O, hO, hxO⟩ := hS' x hx
      exact .single ⟨O, hO, ⟨hx, hxO⟩, .refl⟩
    change ReflTransGen _ x y at h
    induction h with
    | refl => exact h0
    | tail _ h ih =>
      obtain ⟨c, hc⟩ := h
      refine ih.trans ?_
      rw [← hc.left, ← hc.right]
      refine TransGen.mono (fun a b ⟨O, hO, ha, h⟩ => ⟨O, hO, ha, h⟩) (transGen_of_cover
        (R := fun U a b => a ∈ U ∧ g.ArcLe V U a b) hc.contMDiffOn.continuousOn (fun r hr r' hr' hrr U' hU' =>
          ⟨hU' ⟨le_rfl, hrr.le⟩, .single ⟨_, hc.piece hr hr' hrr hU'⟩⟩) hc.mapsTo hS')
  · intro h
    change TransGen _ x y at h
    refine TransGen.trans_induction_on h (fun ⟨c, hc⟩ => ?_) fun _ _ h1 h2 => h1.trans h2
    rw [← hc.1.left, ← hc.1.right]
    exact transGen_of_cover (R := fun U a b => g.Chron V U a b) hc.1.contMDiffOn.continuousOn
      (fun r hr r' hr' hrr U' hU' => .single ⟨_, hc.piece hr hr' hrr hU'⟩) hc.1.mapsTo hS'

/-- **The Causality of a time-oriented Lorentzian metric** on a manifold without boundary: chains of future causal arcs,
chains of future time-like arcs, in each open set. -/
def causality [BoundarylessManifold I X] (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x)
    (hV : g.IsTimeOrientation V) : Causal.Causality X where
  toPrecausality := g.arcPrecausality V
  le_of_lt h := ⟨h.mem.1, h.arcLe⟩
  isOpen_lt_right U x := isOpen_chron_right hV U.isOpen x
  isOpen_lt_left U x := isOpen_chron_left hV U.isOpen x

/-- `causality g V` is the Causality of `(g, V)` in the sense of `IsCausalityOf`: it always exists. -/
theorem isCausalityOf_causality [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) :
    g.IsCausalityOf V (g.causality V hV) := ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

end Causality

/-! ### § 8. The class of the causal curves: limits, and velocities -/

section Limits

/-- The vector `u` of `E` is, at `x`, in the closed future cone of `(g, V)`. -/
def InClosedCone (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (p x : X) (u : E) : Prop :=
  g.val x (ofE p x u) (ofE p x u) ≤ 0 ∧ g.val x (V x) (ofE p x u) ≤ 0

theorem isClosed_inClosedCone (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (p x : X) :
    IsClosed {u | g.InClosedCone V p x u} := by
  have h1 : Continuous fun u => g.coordForm p x u u := ((g.coordForm p x).continuous).clm_apply continuous_id
  have h2 : Continuous fun u : E => g.val x (V x) (ofE p x u) := (g.val x (V x)).continuous.comp (ofE p x).continuous
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

theorem InClosedCone.smul {p x : X} {u : E} (h : g.InClosedCone V p x u) {k : ℝ} (hk : 0 ≤ k) :
    g.InClosedCone V p x (k • u) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg hk hk) (neg_nonneg.2 h1)]
  · rw [map_smul, map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hk h2

theorem ofE_ne_zero {p x : X} (hx : x ∈ (extChartAt I p).source) {u : E} (hu : u ≠ 0) : ofE (I := I) p x u ≠ 0 := fun h => by
  have := toE_ofE hx u
  rw [h, map_zero] at this
  exact hu this.symm

/-- **The cones of `g′ ≻ g` stay wider at the neighbouring points**, in the chart at `p`, `E` of finite dimension. -/
theorem eventually_cone_subset [FiniteDimensional ℝ E] (hV : g.IsTimeOrientation V) (h : g ≺ g') (p : X) :
    ∀ᶠ q : X × X in 𝓝 (p, p), ∀ u : E, u ≠ 0 → g.InClosedCone V p q.1 u → g'.InCone V p q.2 u := by
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have h1 : ∀ᶠ q : X × X in 𝓝 (p, p), ∀ u ∈ Metric.sphere (0 : E) 1,
      g.InClosedCone V p q.1 u → g'.InCone V p q.2 u := by
    refine (isCompact_sphere (0 : E) 1).eventually_forall_of_forall_eventually fun u hu => ?_
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have t1 : Tendsto (fun z : (X × X) × E => (z.1.1, z.2)) (𝓝 ((p, p), u)) (𝓝 (p, u)) :=
      (Continuous.tendsto (by fun_prop) _)
    have t2 : Tendsto (fun z : (X × X) × E => (z.1.2, z.2)) (𝓝 ((p, p), u)) (𝓝 (p, u)) :=
      (Continuous.tendsto (by fun_prop) _)
    by_cases hc : g.InClosedCone V p p u
    · have hne := ofE_ne_zero hp hu0
      have h2 := h.future (hV.timelike p) ⟨hne, hc.1⟩
        (lt_of_le_of_ne hc.2 ((hV.timelike p).val_ne_zero ⟨hne, hc.1⟩))
      exact (t2.eventually (eventually_inCone (h.isTimeOrientation hV) h2)).mono fun _ hz _ => hz
    · have h2 : 0 < g.val p (ofE p p u) (ofE p p u) ∨ 0 < g.val p (V p) (ofE p p u) := by
        by_contra hn
        push Not at hn
        exact hc hn
      refine (t1.eventually (eventually_pos hV h2)).mono fun z hz hz' => ?_
      rcases hz with hz | hz
      · exact absurd hz'.1 (not_le.2 hz)
      · exact absurd hz'.2 (not_le.2 hz)
  refine h1.mono fun q hq u hu hcu => ?_
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h2 := hq (‖u‖⁻¹ • u) (by simp [norm_smul, hn.ne']) (hcu.smul (inv_pos.2 hn).le)
  have h3 := h2.smul hn
  rwa [smul_smul, mul_inv_cancel₀ hn.ne', one_smul] at h3

/-- **The chords of the time-like arcs**: if near `p` the cones of `g` are, in the chart at `p`, in the open cone of `m`
at `p`, then the chords of the chains of arcs of `g` are in the closed cone of `m` at `p`. -/
theorem Chron.chord_mem {m : LorentzMetric I X} (hV : m.IsTimeOrientation V) {p : X} {W : Set X} (hW : W ⊆ (extChartAt I p).source)
    (hcone : ∀ x ∈ W, ∀ u : E, u ≠ 0 → g.InClosedCone V p x u → m.InCone V p p u) {a b : X} (h : g.Chron V W a b) :
    m.InClosedCone V p p (extChartAt I p b - extChartAt I p a) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hu : m.form p (V p) (V p) < 0 := hV.timelike p
  have key : ∀ w : TangentSpace I p, m.form p w w < 0 → m.form p (V p) w < 0 →
      m.form p w (ofE p p (extChartAt I p b - extChartAt I p a)) ≤ 0 := fun w hw hVw => by
    set L : E →L[ℝ] ℝ := -(m.val p w).comp (ofE p p) with hL
    have hd : ∀ x ∈ W, HasMFDerivAt I 𝓘(ℝ, ℝ) (fun x => L (extChartAt I p x)) x (L.comp (toE p x)) := fun x hx => by
      have hx' : x ∈ (chartAt H p).source := by rw [← extChartAt_source I p]; exact hW hx
      have h1 := (mdifferentiableAt_extChartAt (I := I) hx').hasMFDerivAt
      rw [toE, TangentBundle.continuousLinearMapAt_trivializationAt hx']
      exact L.hasMFDerivAt.comp x h1
    have h1 := h.lt (f := fun x => L (extChartAt I p x)) (fun x hx => (hd x hx).mdifferentiableAt) fun x hx v hv hVv => by
      rw [dreal, (hd x hx).mfderiv]
      show 0 < -(m.val p w (ofE p p (toE p x v)))
      have hv0 : toE p x v ≠ 0 := fun h0 => by
        have := ofE_toE (hW hx) v
        rw [h0, map_zero] at this
        exact hv.ne_zero this.symm
      have h2 := hcone x hx (toE p x v) hv0 ⟨by rw [ofE_toE (hW hx)]; exact le_of_lt hv, by
        rw [ofE_toE (hW hx)]; exact hVv.le⟩
      exact neg_pos.2 (neg_of_same_side (hV.timelike p) hw h2.1.isCausal hVw h2.2)
    have h3 : L (extChartAt I p b - extChartAt I p a) = L (extChartAt I p b) - L (extChartAt I p a) := map_sub _ _ _
    have h4 : 0 < L (extChartAt I p b - extChartAt I p a) := by rw [h3]; exact sub_pos.2 h1
    have h5 : L (extChartAt I p b - extChartAt I p a) =
      -(m.val p w (ofE p p (extChartAt I p b - extChartAt I p a))) := rfl
    rw [h5] at h4
    exact (neg_pos.1 h4).le
  rcases form_dual (B := m.form p) (m.symm p) (m.signature p) hu key with h0 | ⟨h1, h2⟩
  · refine ⟨?_, ?_⟩ <;> rw [h0, map_zero]
  · exact ⟨h1, h2.le⟩

/-- **Local comparison with one cone**, for `g ≺ g′` on a manifold of finite dimension without boundary: each `p` has
small open neighbourhoods `W` with a closed set `K` of vectors, containing `0`, such that in the chart `φ` at `p`:
if `a ≪ b` in `W` for `g`, `φ(b) − φ(a) ∈ K`; if `φ(b) − φ(a) ∈ K` and `a ≠ b`, then `a ≪ b` in `W` for `g′`. -/
theorem exists_local_cone [FiniteDimensional ℝ E] [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) (h : g ≺ g')
    (p : X) {U : Set X} (hU : U ∈ 𝓝 p) : ∃ (W : Set X) (K : Set E), IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧
      W ⊆ (extChartAt I p).source ∧ IsClosed K ∧ (0 : E) ∈ K ∧
      (∀ a b, g.Chron V W a b → extChartAt I p b - extChartAt I p a ∈ K) ∧
      ∀ a ∈ W, ∀ b ∈ W, extChartAt I p b - extChartAt I p a ∈ K → a ≠ b → g'.Chron V W a b := by
  obtain ⟨m, h1, h2⟩ := h.exists_between
  have hVm := h1.isTimeOrientation hV
  have e1 : ∀ᶠ x in 𝓝 p, ∀ u : E, u ≠ 0 → g.InClosedCone V p x u → m.InCone V p p u :=
    (Continuous.tendsto (f := fun x : X => (x, p)) (by fun_prop) p).eventually (eventually_cone_subset hV h1 p)
  have e2 : ∀ᶠ x in 𝓝 p, ∀ u : E, u ≠ 0 → m.InClosedCone V p p u → g'.InCone V p x u :=
    (Continuous.tendsto (f := fun x : X => (p, x)) (by fun_prop) p).eventually (eventually_cone_subset hVm h2 p)
  obtain ⟨r, hr, hrt, hrP⟩ := exists_chart_ball (I := I) (e1.and (e2.and (eventually_mem_set.2 hU)))
  set φ := extChartAt I p with hφ
  set W := φ.source ∩ φ ⁻¹' Metric.ball (φ p) r with hW
  have hWo : IsOpen W := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) Metric.isOpen_ball
  have hWP : ∀ x ∈ W, _ := fun x hx => by
    have := hrP _ hx.2
    rwa [φ.left_inv hx.1] at this
  refine ⟨W, {u | m.InClosedCone V p p u}, hWo, ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩,
    fun x hx => (hWP x hx).2.2, fun x hx => hx.1, isClosed_inClosedCone m V p p, by simp [InClosedCone],
    fun a b hab => hab.chord_mem hVm (fun x hx => hx.1) fun x hx => (hWP x hx).1, fun a ha b hb hab hne => ?_⟩
  refine .single (isTimelikeArc_segment (p := p) ha.1 hb.1 fun y hy => ?_)
  have hy' : y ∈ Metric.ball (φ p) r := (convex_ball _ _).segment_subset ha.2 hb.2 hy
  refine ⟨hrt hy', ⟨φ.map_target (hrt hy'), ?_⟩, (hrP y hy').2.1 _ (sub_ne_zero.2 fun h0 => hne ?_) hab⟩
  · show φ (φ.symm y) ∈ Metric.ball (φ p) r
    rwa [φ.right_inv (hrt hy')]
  · exact (φ.injOn hb.1 ha.1 h0).symm

/-- **The class of the causal curves is closed under limits**, on a manifold of finite dimension without boundary: if the
`c n` are causal curves over `J` and `c n s → c s₀` when `n → ∞` and `s → s₀`, for each `s₀ ∈ J` (uniform convergence on
compact sets), then the continuous limit `c` is a causal curve. -/
theorem isCausalCurveOn_of_tendsto [FiniteDimensional ℝ E] [BoundarylessManifold I X] (hV : g.IsTimeOrientation V)
    {ι : Type*} {l : Filter ι} [l.NeBot] {J : Set ℝ} {c : ι → ℝ → X} {c₀ : ℝ → X} (hJ : J.OrdConnected)
    (hc₀ : ContinuousOn c₀ J) (hc : ∀ n, g.IsCausalCurveOn V J (c n))
    (hlim : ∀ s₀ ∈ J, Tendsto (fun q : ι × ℝ => c q.1 q.2) (l ×ˢ 𝓝[J] s₀) (𝓝 (c₀ s₀))) : g.IsCausalCurveOn V J c₀ := by
  refine ⟨hJ, hc₀, fun g' hg' s₀ hs₀ U hU => ?_⟩
  obtain ⟨m, h1, h2⟩ := hg'.exists_between
  obtain ⟨W, K, hW, hpW, hWU, hWs, hK, hK0, hchord, hback⟩ := exists_local_cone (h1.isTimeOrientation hV) h2 (c₀ s₀) hU
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 ((hlim s₀ hs₀).eventually (hW.mem_nhds hpW))
  obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1 (hQ.and (hc₀ s₀ hs₀ (hW.mem_nhds hpW)))
  have hpt : ∀ s ∈ J, Tendsto (fun n => c n s) l (𝓝 (c₀ s)) := fun s hs =>
    (hlim s hs).comp (tendsto_id.prodMk (tendsto_const_pure.mono_right (pure_le_nhdsWithin hs)))
  refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun s hs t ht hst => ?_⟩
  have hsW : c₀ s ∈ W := (hN ⟨hs.2, hs.1⟩).2
  have htW : c₀ t ∈ W := (hN ⟨ht.2, ht.1⟩).2
  have hmem : extChartAt I (c₀ s₀) (c₀ t) - extChartAt I (c₀ s₀) (c₀ s) ∈ K := by
    have hcont : ∀ x ∈ W, ContinuousAt (extChartAt I (c₀ s₀)) x := fun x hx => continuousAt_extChartAt' (hWs hx)
    refine hK.mem_of_tendsto (((hcont _ htW).tendsto.comp (hpt t ht.1)).sub ((hcont _ hsW).tendsto.comp (hpt s hs.1)))
      (hP.mono fun n hn => ?_)
    have hm : MapsTo (c n) (Icc s t) W := fun r hr => hPQ hn
      (hN ⟨(convex_ball s₀ ε).ordConnected.out hs.2 ht.2 hr, hJ.out hs.1 ht.1 hr⟩).1
    rcases (hc n).eq_or_chron h1 hW hs.1 ht.1 hst.le hm with h | h
    · simp only [Function.comp_apply, h, sub_self]; exact hK0
    · exact hchord _ _ h
  by_cases hne : c₀ s = c₀ t
  · exact .inl hne
  · exact .inr ((hback _ hsW _ htW hmem hne).mono hWU)

/-- The square of `g(V, ·)`, for a `C^∞` field `V`, is a `C^∞` section. -/
theorem contMDiff_sq_val (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x ↦ (⟨x, V x⟩ : TangentBundle I X)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        ((g.val x (V x)).smulRight (g.val x (V x)))) := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  intro p
  rw [contMDiffAt_section]
  have h1 := contMDiffAt_coordForm g p
  have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => (trivializationAt E (TangentSpace I) p ⟨x, V x⟩).2) p :=
    (contMDiffAt_section p).1 (hV p)
  have h3 := h1.clm_apply h2
  have h4 := ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp p h3).clm_apply h3
  have hU : ∀ᶠ x in 𝓝 p, x ∈ (chartAt H p).source := (chartAt H p).open_source.mem_nhds (mem_chart_source H p)
  refine h4.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  have hx' : x ∈ (trivializationAt E (TangentSpace I) p).baseSet := by simpa using hx
  have hx2 : x ∈ (extChartAt I p).source := mem_baseSet_iff.1 hx'
  have hVx : ofE p x (trivializationAt E (TangentSpace I) p ⟨x, V x⟩).2 = V x := by
    have := ofE_toE hx2 (V x)
    have h5 : toE p x (V x) = (trivializationAt E (TangentSpace I) p).linearMapAt ℝ x (V x) := rfl
    rwa [h5, Trivialization.coe_linearMapAt_of_mem _ hx'] at this
  ext v w
  refine (inCoordinates_apply_eq₂ (F₁ := E) (E₁ := fun x : X ↦ TangentSpace I x) (F₂ := E)
    (E₂ := fun x : X ↦ TangentSpace I x) (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ)
    hx' hx' (by simp)).trans ?_
  simp only [ofE, Trivialization.symmL_apply] at hVx
  simp [coordForm_apply, ofE, hVx]

/-- **There are metrics as little wider than `g` as one wants**, if there is a `C^∞` time orientation `V`:
`g − k g(V, ·)²`, `k > 0`. -/
theorem exists_dominates_val (hV : g.IsTimeOrientation V)
    (hVs : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x ↦ (⟨x, V x⟩ : TangentBundle I X)) {k : ℝ} (hk : 0 < k) :
    ∃ m : LorentzMetric I X, g ≺ m ∧ ∀ (x : X) (v w : TangentSpace I x),
      m.val x v w = g.val x v w - k * (g.val x (V x) v * g.val x (V x) w) := by
  have h1 : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ fun x ↦ (⟨x, √k • V x⟩ : TangentBundle I X) := hVs.const_smul_section
  refine ⟨g.subSq (fun x => g.val x (√k • V x)) (contMDiff_sq_val h1) fun x v hv h0 => ?_, dominates_subSq,
    fun x v w => ?_⟩
  · rw [map_smul] at h0
    exact (hV.timelike x).val_ne_zero hv ((mul_eq_zero.1 h0).resolve_left (Real.sqrt_pos.2 hk).ne')
  · rw [subSq_val]
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    linear_combination (-(g.val x (V x) v * g.val x (V x) w)) * Real.mul_self_sqrt hk.le

/-- On a Hausdorff, σ-compact manifold of finite dimension a time orientation can be taken `C^∞`, on the same side. -/
theorem exists_contMDiff_timeOrientation [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) : ∃ V' : ∀ x : X, TangentSpace I x, g.IsTimeOrientation V' ∧
      ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun x ↦ (⟨x, V' x⟩ : TangentBundle I X)) ∧ ∀ x, g.val x (V x) (V' x) < 0 := by
  haveI : IsManifold I 1 X := .of_le (n := ∞) (by simp)
  have hconv : ∀ x : X, Convex ℝ {v : TangentSpace I x | g.val x v v < 0 ∧ g.val x (V x) v < 0} := by
    intro x v hv w hw a b ha hb hab
    have h1 : g.val x v w < 0 := neg_of_same_side (hV.timelike x) hv.1 (IsTimelike.isCausal hw.1) hv.2 hw.2
    have h2 : g.val x (a • v + b • w) (a • v + b • w) =
        a ^ 2 * g.val x v v + 2 * (a * b) * g.val x v w + b ^ 2 * g.val x w w := by
      simp [g.symm x w v]; ring
    have h3 : g.val x (V x) (a • v + b • w) = a * g.val x (V x) v + b * g.val x (V x) w := by simp
    have h4 : 0 < a ∨ 0 < b := by
      by_contra hn
      push Not at hn
      linarith
    refine ⟨?_, ?_⟩
    · show g.val x (a • v + b • w) (a • v + b • w) < 0
      rw [h2]
      have p1 := mul_nonneg (sq_nonneg a) (neg_nonneg.2 (le_of_lt hv.1))
      have p2 := mul_nonneg (mul_nonneg ha hb) (neg_nonneg.2 h1.le)
      have p3 := mul_nonneg (sq_nonneg b) (neg_nonneg.2 (le_of_lt hw.1))
      rcases h4 with h4 | h4
      · nlinarith [mul_pos (pow_pos h4 2) (neg_pos.2 hv.1)]
      · nlinarith [mul_pos (pow_pos h4 2) (neg_pos.2 hw.1)]
    · show g.val x (V x) (a • v + b • w) < 0
      rw [h3]
      have p1 := mul_nonneg ha (neg_nonneg.2 (le_of_lt hv.2))
      have p2 := mul_nonneg hb (neg_nonneg.2 (le_of_lt hw.2))
      rcases h4 with h4 | h4
      · nlinarith [mul_pos h4 (neg_pos.2 hv.2)]
      · nlinarith [mul_pos h4 (neg_pos.2 hw.2)]
  have hloc : ∀ p : X, ∃ U ∈ 𝓝 p, ∃ s : (x : X) → TangentSpace I x,
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) (⊤ : ℕ∞) (fun x ↦ (⟨x, s x⟩ : TangentBundle I X)) U ∧
        ∀ y ∈ U, s y ∈ {v : TangentSpace I y | g.val y v v < 0 ∧ g.val y (V y) v < 0} := by
    intro p
    have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
    have h1 : g.InCone V p p (toE p p (V p)) := by
      refine ⟨?_, ?_⟩ <;> rw [ofE_toE hp] <;> exact hV.timelike p
    have h2 : ∀ᶠ x in 𝓝 p, g.InCone V p x (toE p p (V p)) :=
      (Continuous.tendsto (f := fun x : X => (x, toE p p (V p))) (by fun_prop) p).eventually (eventually_inCone hV h1)
    set e := trivializationAt E (TangentSpace I) p with he
    have hb : e.baseSet ∈ 𝓝 p := e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ p)
    refine ⟨_, Filter.inter_mem h2 hb, fun x => ofE p x (toE p p (V p)), ?_, fun y hy => hy.1⟩
    refine ContMDiffOn.mono ?_ inter_subset_right
    refine (e.contMDiffOn_section_iff e.open_baseSet subset_rfl).2 ?_
    refine contMDiffOn_const (c := toE p p (V p)) |>.congr fun x hx => ?_
    have h3 : e.linearMapAt ℝ x (ofE p x (toE p p (V p))) = toE p p (V p) := toE_ofE (mem_baseSet_iff.1 hx) _
    rwa [Trivialization.coe_linearMapAt_of_mem _ hx] at h3
  obtain ⟨σ, hσ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := ⊤) (F_fiber := E)
    (fun x : X => TangentSpace I x) _ hconv hloc
  exact ⟨σ, ⟨σ.contMDiff.continuous, fun x => (hσ x).1⟩, σ.contMDiff, fun x => (hσ x).2⟩

/-- **On a manifold as in [beem] every time-oriented metric has wider metrics**, so that the condition of
`IsCausalCurveOn` is not empty. -/
theorem exists_dominates [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X] (hV : g.IsTimeOrientation V) :
    ∃ g' : LorentzMetric I X, g ≺ g' := by
  obtain ⟨V', h1, h2, -⟩ := exists_contMDiff_timeOrientation hV
  obtain ⟨m, hm, -⟩ := exists_dominates_val h1 h2 one_pos
  exact ⟨m, hm⟩

/-- **The velocities of the causal curves**: where a causal curve has a derivative `v`, `v = 0` or `v` is causal and future
directed. So the class has no more `C¹` curves than the usual one, the zeros of the velocity apart. -/
theorem IsCausalCurveOn.velocity [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {J : Set ℝ} {c : ℝ → X} (hc : g.IsCausalCurveOn V J c) {s : ℝ} (hs : s ∈ J)
    (hu : UniqueDiffWithinAt ℝ J s) {L : TangentSpace 𝓘(ℝ, ℝ) s →L[ℝ] TangentSpace I (c s)}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c J s L) :
    L (1 : ℝ) = 0 ∨ g.IsCausal (L (1 : ℝ)) ∧ g.val (c s) (V (c s)) (L (1 : ℝ)) < 0 := by
  have hp : c s ∈ (extChartAt I (c s)).source := mem_extChartAt_source _
  -- the velocity is in the closed cone of every metric wider than `g`
  have key : ∀ m : LorentzMetric I X, g ≺ m → m.val (c s) (L (1 : ℝ)) (L (1 : ℝ)) ≤ 0 ∧
      m.val (c s) (V (c s)) (L (1 : ℝ)) ≤ 0 := fun m hm => by
    obtain ⟨n, h1, h2⟩ := hm.exists_between
    have e1 : ∀ᶠ x in 𝓝 (c s), ∀ u : E, u ≠ 0 → n.InClosedCone V (c s) x u → m.InCone V (c s) (c s) u :=
      (Continuous.tendsto (f := fun x : X => (x, c s)) (by fun_prop) (c s)).eventually
        (eventually_cone_subset (h1.isTimeOrientation hV) h2 (c s))
    obtain ⟨W, hWP, hW, hsW⟩ := _root_.eventually_nhds_iff.1
      (e1.and (eventually_mem_set.2 ((isOpen_extChartAt_source (c s)).mem_nhds hp)))
    obtain ⟨N, hN, hN'⟩ := hc.local_chron n h1 s hs W (hW.mem_nhds hsW)
    have hsN := mem_of_mem_nhds hN
    have hchord : ∀ r ∈ J ∩ N, ∀ t ∈ J ∩ N, r < t →
        m.InClosedCone V (c s) (c s) (extChartAt I (c s) (c t) - extChartAt I (c s) (c r)) := fun r hr t ht hrt => by
      rcases hN' r hr t ht hrt with h | h
      · rw [h, sub_self]; simp [InClosedCone]
      · exact h.chord_mem (hm.isTimeOrientation hV) (fun x hx => (hWP x hx).2) fun x hx => (hWP x hx).1
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_chart hL hp)
    haveI : (𝓝[J \ {s}] s).NeBot := accPt_principal_iff_nhdsWithin.1 (uniqueDiffWithinAt_iff_accPt.1 hu)
    have hN'' : ∀ᶠ t in 𝓝[J \ {s}] s, t ∈ N ∧ t ∈ J \ {s} :=
      (eventually_mem_set.2 (mem_nhdsWithin_of_mem_nhds hN)).and self_mem_nhdsWithin
    have hmem := (isClosed_inClosedCone m V (c s) (c s)).mem_of_tendsto hslope (hN''.mono fun t ht => ?_)
    · obtain ⟨h3, h4⟩ : m.InClosedCone V (c s) (c s) _ := hmem
      rw [ofE_toE hp] at h3 h4
      exact ⟨h3, h4⟩
    · show m.InClosedCone V (c s) (c s) _
      rw [slope_def_module]
      rcases lt_or_gt_of_ne (show t ≠ s from ht.2.2) with h | h
      · rw [← neg_sub (s : ℝ) t, inv_neg, neg_smul, ← smul_neg, neg_sub]
        exact (hchord t ⟨ht.2.1, ht.1⟩ s ⟨hs, hsN⟩ h).smul (inv_pos.2 (sub_pos.2 h)).le
      · exact (hchord s ⟨hs, hsN⟩ t ⟨ht.2.1, ht.1⟩ h).smul (inv_pos.2 (sub_pos.2 h)).le
  obtain ⟨V', hV', hVs, -⟩ := exists_contMDiff_timeOrientation hV
  have hsmall : ∀ a b : ℝ, (∀ k > 0, a - k * b ≤ 0) → a ≤ 0 := fun a b h => by
    by_contra ha
    push Not at ha
    have h1 := h (a / (2 * (|b| + 1))) (by positivity)
    have h2 : a / (2 * (|b| + 1)) * b ≤ a / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self b, abs_nonneg b]
    linarith
  set v := L (1 : ℝ) with hv
  have h1 : g.val (c s) v v ≤ 0 := hsmall _ (g.val (c s) (V' (c s)) v * g.val (c s) (V' (c s)) v) fun k hk => by
    obtain ⟨m, hm, hmv⟩ := exists_dominates_val hV' hVs hk
    rw [← hmv]; exact (key m hm).1
  have h2 : g.val (c s) (V (c s)) v ≤ 0 :=
    hsmall _ (g.val (c s) (V' (c s)) (V (c s)) * g.val (c s) (V' (c s)) v) fun k hk => by
      obtain ⟨m, hm, hmv⟩ := exists_dominates_val hV' hVs hk
      rw [← hmv]; exact (key m hm).2
  rcases eq_or_ne v 0 with h0 | h0
  · exact .inl h0
  · exact .inr ⟨⟨h0, h1⟩, lt_of_le_of_ne h2 ((hV.timelike _).val_ne_zero ⟨h0, h1⟩)⟩

end Limits

/-! ### § 9. The class of DEC-270 for smooth metrics, and the right form of the cited theorem -/

section PrintedClass

/-- Between the ends of a causal arc a continuous function takes all the values between its values at the ends. -/
theorem Icc_subset_of_arcs {T : X → ℝ} (hT : Continuous T) {U : Set X} {A : Set ℝ} (hA : MapsTo T U A)
    (hmono : ∀ a b, (∃ c, g.IsCausalArc V U c a b) → T a ≤ T b) {y z : X} (hy : y ∈ U) (h : g.ArcLe V U y z) :
    T y ≤ T z ∧ Icc (T y) (T z) ⊆ A := by
  induction h with
  | refl => exact ⟨le_rfl, by simpa using hA hy⟩
  | tail _ h ih =>
    have h1 := hmono _ _ h
    obtain ⟨c, hc⟩ := h
    refine ⟨ih.1.trans h1, Icc_subset_Icc_union_Icc.trans (union_subset ih.2 ?_)⟩
    have h2 := intermediate_value_Icc zero_le_one (hT.comp_continuousOn hc.contMDiffOn.continuousOn)
    simp only [Function.comp_apply, hc.left, hc.right] at h2
    refine h2.trans ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hA (hc.mapsTo hs)

/-- Through every point there is a time-like arc, as short as one wants, before and after the point. -/
theorem exists_arcs_through [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) (p : X) {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ a b, (∃ c, g.IsTimelikeArc V U c a p) ∧ ∃ c, g.IsTimelikeArc V U c p b := by
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  set φ := extChartAt I p with hφ
  set u := toE p p (V p) with hu
  have h1 : g.InCone V p p u := by refine ⟨?_, ?_⟩ <;> rw [hu, ofE_toE hp] <;> exact hV.timelike p
  have h2 : ∀ᶠ x in 𝓝 p, g.InCone V p x u :=
    (Continuous.tendsto (f := fun x : X => (x, u)) (by fun_prop) p).eventually (eventually_inCone hV h1)
  obtain ⟨r, hr, hrt, hrP⟩ := exists_chart_ball (I := I) (h2.and (eventually_mem_set.2 hU))
  have h3 : ∀ᶠ k : ℝ in 𝓝[>] 0, φ p + k • u ∈ Metric.ball (φ p) r ∧ φ p - k • u ∈ Metric.ball (φ p) r := by
    refine mem_nhdsWithin_of_mem_nhds (((Continuous.tendsto' (f := fun k : ℝ => φ p + k • u) (by fun_prop) 0 (φ p)
      (by simp)).eventually (Metric.ball_mem_nhds _ hr)).and ((Continuous.tendsto' (f := fun k : ℝ => φ p - k • u)
      (by fun_prop) 0 (φ p) (by simp)).eventually (Metric.ball_mem_nhds _ hr)))
  obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := (h3.and self_mem_nhdsWithin).exists
  have hk0 : 0 < k := hk
  have hs : ∀ y ∈ Metric.ball (φ p) r, y ∈ φ.target ∧ φ.symm y ∈ U ∧ g.InCone V p (φ.symm y) (k • u) := fun y hy =>
    ⟨hrt hy, (hrP y hy).2, (hrP y hy).1.smul hk0⟩
  have e1 := φ.right_inv (hrt hk1)
  have e2 := φ.right_inv (hrt hk2)
  refine ⟨φ.symm (φ p - k • u), φ.symm (φ p + k • u), isTimelikeArc_segment (φ.map_target (hrt hk2)) hp fun y hy => ?_,
    isTimelikeArc_segment hp (φ.map_target (hrt hk1)) fun y hy => ?_⟩
  · rw [← hφ, e2] at hy ⊢
    rw [sub_sub_cancel]
    exact hs y ((convex_ball _ _).segment_subset hk2 (Metric.mem_ball_self hr) hy)
  · rw [← hφ, e1] at hy ⊢
    rw [add_sub_cancel_left]
    exact hs y ((convex_ball _ _).segment_subset (Metric.mem_ball_self hr) hk1 hy)

/-- A continuous function that does not decrease along the future causal arcs and increases strictly along the future
time-like ones is a time function of the Causality of `(g, V)` in the sense of `Causal.Causality.IsTimeFunction`, the
reading DEC-259 (c). -/
theorem isTimeFunction_causality [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {γ : Causal.Causality X}
    (hγ : g.IsCausalityOf V γ) {T : X → ℝ} (hT : Continuous T)
    (h1 : ∀ (U : Set X) (c : ℝ → X) (a b : X), g.IsCausalArc V U c a b → T a ≤ T b)
    (h2 : ∀ (U : Set X) (c : ℝ → X) (a b : X), g.IsTimelikeArc V U c a b → T a < T b) : γ.IsTimeFunction T := by
  refine ⟨hT, IsOpenMap.of_nhds_le fun p => ?_, fun U W hW x y hxy => ?_, fun U W hW x y hxy => ?_⟩
  · intro s hs
    obtain ⟨a, b, ⟨c, hc⟩, c', hc'⟩ := exists_arcs_through hV p (mem_map.1 hs)
    have h3 := (Icc_subset_of_arcs hT (fun x (hx : x ∈ T ⁻¹' s) => hx) (fun a b ⟨c, hc⟩ => h1 _ c a b hc)
      (hc.1.left ▸ hc.1.mapsTo (by simp)) (.tail (.single ⟨c, hc.1⟩) ⟨c', hc'.1⟩)).2
    exact mem_of_superset (Icc_mem_nhds (h2 _ _ _ _ hc) (h2 _ _ _ _ hc')) h3
  · obtain ⟨hx, h⟩ := (hγ.le_iff W x y).1 hxy
    exact Icc_subset_of_arcs hT (fun x hx => by rw [hW] at hx; exact hx) (fun a b ⟨c, hc⟩ => h1 _ c a b hc) hx h
  · have h : g.Chron V W x y := (hγ.lt_iff W x y).1 hxy
    refine ⟨?_, (Icc_subset_of_arcs hT (fun x hx => by rw [hW] at hx; exact hx) (fun a b ⟨c, hc⟩ => h1 _ c a b hc)
      h.mem.1 h.arcLe).2⟩
    change TransGen _ x y at h
    induction h with
    | single h => obtain ⟨c, hc⟩ := h; exact h2 _ _ _ _ hc
    | tail h' h ih =>
      obtain ⟨c, hc⟩ := h
      exact (ih ((hγ.lt_iff W _ _).2 h')).trans (h2 _ _ _ _ hc)

/-- **A time function in the printed sense is one in the sense of `Causal.Causality.IsTimeFunction`.** The converse is
false: `nullCylinder_fst_isTimeFunction`, `nullCylinder_no_isTimeFunction`. -/
theorem IsTimeFunction.causality [BoundarylessManifold I X] (hV : g.IsTimeOrientation V) {γ : Causal.Causality X}
    (hγ : g.IsCausalityOf V γ) {T : X → ℝ} (hT : g.IsTimeFunction V T) : γ.IsTimeFunction T :=
  isTimeFunction_causality hV hγ hT.1 (fun _ _ _ _ hc => (hT.lt_of_arc hV hc).le) fun _ _ _ _ hc => hT.lt_of_arc hV hc.1

/-- If `γ′` dominates the Causality `γ` of `(g, V)`, even in the relational sense of `GX.Dominates`, a future causal arc of
`g` goes from `y` to `z` with `y ≪ z` for `γ′`. -/
theorem IsCausalArc.lt_of_dominates {γ γ' : Causal.Causality X} (hγ : g.IsCausalityOf V γ) (hd : GX.Dominates γ γ')
    {U : Set X} {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) : γ'.lt ⊤ y z := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → c s = c t ∨ γ'.lt ⊤ (c s) (c t) := fun s hs t ht hst => by
    refine eq_or_rel_of_locally (R := γ'.lt ⊤) (fun h1 h2 => γ'.lt_trans h1 h2) hst fun s₀ h0 => ?_
    have hst' : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs.1 ht.2
    obtain ⟨W, hsW, -, hW⟩ := hd (c s₀) univ univ_mem
    obtain ⟨ε, hε, hN⟩ := Metric.mem_nhdsWithin_iff.1
      (hc.contMDiffOn.continuousOn s₀ (hst' h0) (W.isOpen.mem_nhds hsW))
    refine ⟨_, Metric.ball_mem_nhds s₀ hε, fun a ha b hb hab => or_iff_not_imp_left.2 fun hne => ?_⟩
    have hm : MapsTo c (Icc a b) W := fun r hr => hN ⟨(convex_ball s₀ ε).ordConnected.out ha.2 hb.2 hr,
      ordConnected_Icc.out (hst' ha.1) (hst' hb.1) hr⟩
    exact γ'.lt_mono le_top (hW _ _ ((hγ.le_iff W _ _).2 ⟨hm ⟨le_rfl, hab.le⟩, .single
      ⟨_, hc.piece (hst' ha.1) (hst' hb.1) hab hm⟩⟩) hne)
  obtain ⟨r, hr, hne⟩ := hc.exists_ne
  have h1 := (key 0 (by simp) r hr hr.1).resolve_left hne.symm
  rw [← hc.left, ← hc.right]
  rcases key r hr 1 (by simp) hr.2 with h2 | h2
  · exact h2 ▸ h1
  · exact γ'.lt_trans h1 h2

/-- A metric with a closed future causal arc has a Causality that is not stably causal, even in the relational sense. -/
theorem IsCausalArc.relational_isStablyCausal_false {γ : Causal.Causality X} (hγ : g.IsCausalityOf V γ) {U : Set X}
    {c : ℝ → X} {x : X} (hc : g.IsCausalArc V U c x x) : ¬ GX.IsStablyCausal γ :=
  fun ⟨_, hd, hchr⟩ => hchr x (hc.lt_of_dominates hγ hd)

variable (I X)

/-- **The class of the smooth metrics**, the printed class of DEC-270 as far as `g₀` is smooth too (SCOPE (e)): on a
manifold without boundary, the members are the Causalities of the time-oriented smooth Lorentzian metrics, and `γ ≺ γ′` if they are the Causalities of two metrics
`g ≺ g′`, on tangent vectors, with one time orientation. The axioms of `GX.StableClass`, interposition included, are
theorems. -/
def printedClass [BoundarylessManifold I X] : GX.StableClass X where
  mem γ := ∃ (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x), g.IsTimeOrientation V ∧ g.IsCausalityOf V γ
  dom γ γ' := ∃ (g g' : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x), g.IsTimeOrientation V ∧ g ≺ g' ∧
    g.IsCausalityOf V γ ∧ g'.IsCausalityOf V γ'
  dom_le := fun ⟨_, _, _, hV, h, h1, h2⟩ => h.relational hV h1 h2
  dom_sub := fun ⟨g, g', V, hV, h, h1, h2⟩ U x y => by
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · obtain ⟨hx, hc⟩ := (h1.le_iff U x y).1 hxy
      exact (h2.le_iff U x y).2 ⟨hx, hc.mono fun a b ⟨c, hc⟩ => ⟨c, (h.isTimelikeArc hV hc).1⟩⟩
    · exact (h2.lt_iff U x y).2 (((h1.lt_iff U x y).1 hxy).mono fun a b ⟨c, hc⟩ => ⟨c, h.isTimelikeArc hV hc.1⟩)
  interpose := by
    rintro γ γ' - ⟨g, g', V, hV, h, h1, h2⟩
    obtain ⟨m, hm, hm'⟩ := h.exists_between
    have hVm := hm.isTimeOrientation hV
    exact ⟨m.causality V hVm, ⟨m, V, hVm, isCausalityOf_causality hVm⟩, ⟨g, m, V, hV, hm, h1, isCausalityOf_causality hVm⟩,
      m, g', V, hVm, hm', isCausalityOf_causality hVm, h2⟩

/-- **The cited theorem in the printed notions** (l.2394–2396), its first sentence, for the manifold `X`: a time-oriented
Lorentzian metric is stably causal if and only if it has a time function, strictly increasing along every causal curve.
This is the right input, in the place of `GX.BEE96StableTimeIn`; a `def`, proved in `GX/Lorentz/MetricTimeSmooth.lean`
(`stableTimeTheorem`). To be used for
`X` Hausdorff, second countable, without boundary, of finite dimension; nothing is claimed for the others. One half is
`isStablyCausal_of_temporal` when the time function is `C^∞` with `dT > 0` on the future causal vectors; the other, for
these `X`, is `IsStablyCausal.exists_isTimeFunction` (`GX/Lorentz/HawkingTime.lean`). -/
def StableTimeTheorem : Prop :=
  ∀ (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x), g.IsTimeOrientation V →
    (g.IsStablyCausal ↔ ∃ T : X → ℝ, g.IsTimeFunction V T)

variable {I X}

/-- In relations: a time function of `(g, V)` is strictly increasing for the relation `≤` of its Causality. -/
theorem IsTimeFunction.isStrictTime (hV : g.IsTimeOrientation V) {γ : Causal.Causality X} (hγ : g.IsCausalityOf V γ)
    {T : X → ℝ} (hT : g.IsTimeFunction V T) : IsStrictTime γ T := by
  refine ⟨hT.1, fun x y hxy hne => ?_⟩
  have h := (reflTransGen_iff_eq_or_transGen.1 ((hγ.le_iff ⊤ x y).1 hxy).2).resolve_left hne.symm
  clear hxy hne
  induction h with
  | single h => obtain ⟨c, hc⟩ := h; exact hT.lt_of_arc hV hc
  | tail _ h ih => obtain ⟨c, hc⟩ := h; exact ih.trans (hT.lt_of_arc hV hc)

/-- With a closed future causal arc no function is strictly increasing for `≤`. -/
theorem IsCausalArc.no_isStrictTime {γ : Causal.Causality X} (hγ : g.IsCausalityOf V γ) {U : Set X} {c : ℝ → X} {x : X}
    (hc : g.IsCausalArc V U c x x) {T : X → ℝ} : ¬ IsStrictTime γ T := fun hT => by
  obtain ⟨r, hr, hne⟩ := hc.exists_ne
  have h0 : r ≠ 0 := by rintro rfl; exact hne rfl
  have h1 : r ≠ 1 := by rintro rfl; exact hne (hc.right.trans hc.left.symm)
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → γ.le ⊤ (c s) (c t) := fun s hs t ht hst =>
    (hγ.le_iff ⊤ _ _).2 ⟨trivial, .single ⟨_, hc.piece hs ht hst (mapsTo_univ _ _)⟩⟩
  have h2 := hT.2 _ _ (hle 0 (by simp) r hr (lt_of_le_of_ne hr.1 h0.symm)) hne.symm
  have h3 := hT.2 _ _ (hle r hr 1 (by simp) (lt_of_le_of_ne hr.2 h1)) fun h => hne (h.trans (hc.right.trans hc.left.symm))
  rw [hc.right, ← hc.left] at h3
  exact h2.not_gt h3

/-- With a time function no future causal arc is closed. -/
theorem IsTimeFunction.no_closed_arc (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) {U : Set X}
    {c : ℝ → X} {x : X} : ¬ g.IsCausalArc V U c x x := fun hc => (hT.lt_of_arc hV hc).false

end PrintedClass

end LorentzMetric

/-! ### § 10. The null cylinder `ℝ × 𝕊¹`, `−du dv` -/

section NullCylinder

open LorentzMetric

/-- The bilinear form of the quadratic form `Im(ā b)` on `ℂ × ℂ`. -/
def nullForm : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  let ar := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let ai := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let br := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let bi := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (2⁻¹ : ℝ) • (ar.smulRight bi - ai.smulRight br + bi.smulRight ar - br.smulRight ai)

theorem nullForm_apply (v w : ℂ × ℂ) :
    nullForm v w = 2⁻¹ * (v.1.re * w.2.im - v.1.im * w.2.re + v.2.im * w.1.re - v.2.re * w.1.im) := by
  simp [nullForm]

/-- The map `(u, z) ↦ (z, u z)` from `ℝ × 𝕊¹` to `ℂ × ℂ`. -/
def nullIncl (p : ℝ × Circle) : ℂ × ℂ := (circleIncl p.2, p.1 • circleIncl p.2)

theorem contMDiff_nullIncl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ nullIncl :=
  (contMDiff_circleIncl.comp contMDiff_snd).prodMk_space (contMDiff_fst.smul (contMDiff_circleIncl.comp contMDiff_snd))

/-- The angular form `dv` of the circle: `dv(e) = Im(z̄ e)`, for `e` tangent at `z`. -/
def dangle (z : Circle) (e : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (z : ℂ).re * (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z e : ℂ).im - (z : ℂ).im * (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z e : ℂ).re

theorem mfderiv_nullIncl_apply (p : ℝ × Circle) (x : ℝ) (e : EuclideanSpace ℝ (Fin 1)) :
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) nullIncl p (x, e) =
      ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.2 e : ℂ),
        (p.1 • (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.2 e) + x • (p.2 : ℂ) : ℂ)) := by
  have h1 := (contMDiff_circleIncl.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) p)
  have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ) (fun p : ℝ × Circle => (p.1, circleIncl p.2)) p
      ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 1))).prod
        ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.2).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 1))))) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) p).prodMk h1
  have h3 : HasFDerivAt (fun q : ℝ × ℂ => (q.2, q.1 • q.2)) _ (p.1, circleIncl p.2) :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (p.1, circleIncl p.2))).prodMk
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (p.1, circleIncl p.2))).smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (p.1, circleIncl p.2))))
  have h4 := (h3.hasMFDerivAt.comp p h2).mfderiv
  exact congrArg (fun L => L (x, e)) h4

/-- `−½ (du ⊗ dv + dv ⊗ du)`, in the coordinates `(u, z)`. -/
theorem nullForm_pull (p : ℝ × Circle) (x x' : ℝ) (e e' : EuclideanSpace ℝ (Fin 1)) :
    nullForm (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) nullIncl p (x, e))
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) nullIncl p (x', e')) =
      -(2⁻¹ * (x * dangle p.2 e' + x' * dangle p.2 e)) := by
  rw [mfderiv_nullIncl_apply, mfderiv_nullIncl_apply, nullForm_apply, dangle, dangle]
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- The differential of `s ↦ e^{is}` as a tangent vector of the circle at `e^{is}`. -/
theorem mfderiv_circleIncl_exp (s : ℝ) :
    (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl (Circle.exp s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ)) : ℂ) =
      (Circle.exp s : ℂ) * Complex.I := by
  have h1 : HasDerivAt (circleIncl ∘ Circle.exp) ((Circle.exp s : ℂ) * Complex.I) s := by
    have h : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) (Complex.exp (s * Complex.I) * (1 * Complex.I)) s :=
      ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).cexp
    rw [one_mul] at h
    exact h
  have h2 := mfderiv_comp s (contMDiff_circleIncl.mdifferentiable (by simp) (Circle.exp s))
    (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) s)
  rw [mfderiv_eq_fderiv, h1.hasFDerivAt.fderiv] at h2
  have h3 := congrArg (fun L => L (1 : ℝ)) h2
  refine h3.symm.trans ?_
  exact one_smul ℝ _

theorem circle_normSq (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num

theorem dangle_exp (s : ℝ) : dangle (Circle.exp s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ)) = 1 := by
  rw [dangle, mfderiv_circleIncl_exp]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  linear_combination circle_normSq (Circle.exp s)

theorem dangle_smul (z : Circle) (k : ℝ) (e : EuclideanSpace ℝ (Fin 1)) : dangle z (k • e) = k * dangle z e := by
  have h : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z (k • e) : ℂ) =
      k • (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z e) := map_smul _ _ _
  rw [dangle, h, dangle, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  ring

/-- `dv` is a coordinate of the tangent line of the circle. -/
theorem exists_dangle_eq_one (z : Circle) : ∃ e₁, dangle z e₁ = 1 ∧ ∀ e, e = dangle z e • e₁ := by
  obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
  have h1 := dangle_exp s
  refine ⟨_, h1, fun e => ?_⟩
  set e₁ : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ) with he
  have h0 : e₁ ≠ 0 := fun h => by
    have := dangle_smul (Circle.exp s) 0 e₁
    rw [zero_smul, ← h, h1] at this
    norm_num at this
  obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) h0 e
  rw [← hk, dangle_smul, h1, mul_one]

/-- The **null cylinder**: the manifold `ℝ × 𝕊¹`, with coordinates `u ∈ ℝ` and `v` of period `2π`, and the metric `−du dv`.
It is the pull-back of a constant form of `ℂ × ℂ` by `(u, z) ↦ (z, u z)`. -/
def nullCylinder : LorentzMetric (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle) where
  val p := pullbackForm nullForm nullIncl p
  symm p v w := by
    rw [pullbackForm_apply, pullbackForm_apply, nullForm_apply, nullForm_apply]
    ring
  signature p := by
    obtain ⟨e₁, h1, he⟩ := exists_dangle_eq_one p.2
    refine ⟨((1 : ℝ), e₁), ?_, ?_⟩
    · have := nullForm_pull p 1 1 e₁ e₁
      rw [pullbackForm_apply, this, h1]; norm_num
    · rintro ⟨x, e⟩ h hv
      have h2 := nullForm_pull p 1 x e₁ e
      rw [pullbackForm_apply, h2, h1] at h
      have h3 := nullForm_pull p x x e e
      rw [pullbackForm_apply, h3]
      have h4 : dangle p.2 e = -x := by linarith
      have hx : x ≠ 0 := by
        rintro rfl
        refine hv ?_
        rw [he e, h4, neg_zero, zero_smul]
        rfl
      rw [h4]
      have := mul_self_pos.2 hx
      linarith
  smooth := contMDiff_pullback _ contMDiff_nullIncl

theorem nullCylinder_val (p : ℝ × Circle) (x x' : ℝ) (e e' : EuclideanSpace ℝ (Fin 1)) :
    nullCylinder.val p (x, e) (x', e') = -(2⁻¹ * (x * dangle p.2 e' + x' * dangle p.2 e)) := nullForm_pull p x x' e e'

/-- The covering of the null cylinder by the plane, `(u, v) ↦ (u, e^{iv})`. -/
def nullCover (q : ℝ × ℝ) : ℝ × Circle := (q.1, Circle.exp q.2)

theorem contMDiff_nullCover : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ nullCover :=
  contDiff_fst.contMDiff.prodMk (contMDiff_circleExp.comp contDiff_snd.contMDiff)

theorem mfderiv_nullCover (q w : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) nullCover q w =
    (w.1, w.2 • (show EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp q.2 (1 : ℝ))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) q (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.snd : ℝ × ℝ → ℝ) q (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
    hasFDerivAt_snd.hasMFDerivAt
  have h3 := (contMDiff_circleExp.mdifferentiable (n := ∞) (by simp) q.2).hasMFDerivAt.comp q h2
  have h4 := congrArg (fun L => L w) (h1.prodMk h3).mfderiv
  refine h4.trans (Prod.ext rfl ?_)
  show mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp q.2 w.2 = _
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp q.2) (show (w.2 : ℝ) = w.2 • (1 : ℝ) by simp)).trans (map_smul _ _ _)

/-- **In the coordinates `(u, v)` the metric is `−du dv`**: `g(w, w) = −w₁ w₂`, for the covering `(u, v) ↦ (u, e^{iv})`. -/
theorem nullCylinder_covering (q w w' : ℝ × ℝ) :
    nullCylinder.val (nullCover q) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) nullCover q w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) nullCover q w') = -(2⁻¹ * (w.1 * w'.2 + w'.1 * w.2)) := by
  rw [mfderiv_nullCover, mfderiv_nullCover]
  refine (nullCylinder_val _ _ _ _ _).trans ?_
  have h : ∀ k : ℝ, dangle (nullCover q).2 (k • (show EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp q.2 (1 : ℝ))) = k := fun k => by
    rw [dangle_smul]; exact (congrArg (k * ·) (dangle_exp q.2)).trans (mul_one k)
  rw [h, h]

/-- A unit tangent vector of the circle at `1`. -/
def unitAtOne : GroupLieAlgebra (𝓡 1) Circle := (exists_dangle_eq_one 1).choose

/-- The time orientation `∂_u + ∂_v`: both coordinates increase to the future. -/
def nullOrientation (p : ℝ × Circle) : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p :=
  ((1 : ℝ), mulInvariantVectorField unitAtOne p.2)

theorem dangle_invariant (z : Circle) : dangle z (mulInvariantVectorField unitAtOne z) = 1 := by
  have h1 : dangle 1 unitAtOne = 1 := (exists_dangle_eq_one 1).choose_spec.1
  have hm : MDifferentiableAt (𝓡 1) (𝓡 1) (z * ·) (1 : Circle) :=
    ((contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := z)).mdifferentiable (by simp)) 1
  have h2 := mfderiv_comp (1 : Circle) (contMDiff_circleIncl.mdifferentiable (by simp) (z * 1)) hm
  have h3 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (circleIncl ∘ (z * ·)) (1 : Circle)
      ((ContinuousLinearMap.mul ℝ ℂ (z : ℂ)).comp (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl 1)) := by
    have h4 := (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)).hasMFDerivAt.comp (1 : Circle)
      (contMDiff_circleIncl.mdifferentiable (by simp) (1 : Circle)).hasMFDerivAt
    have h5 : (circleIncl ∘ (z * ·)) = (ContinuousLinearMap.mul ℝ ℂ (z : ℂ)) ∘ circleIncl := by
      ext w; simp [circleIncl]
    rw [h5]; exact h4
  rw [h3.mfderiv] at h2
  have h6 := congrArg (fun L => L unitAtOne) h2
  have h7 : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z (mulInvariantVectorField unitAtOne z) : ℂ) =
      (z : ℂ) * (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl 1 unitAtOne) := by
    have : ∀ w, w = z → (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl w : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ)
        (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1 unitAtOne) =
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ)
        (mfderiv (𝓡 1) (𝓡 1) (z * ·) 1 unitAtOne) := by rintro w rfl; rfl
    exact (this (z * 1) (mul_one z)).symm.trans h6.symm
  rw [dangle] at h1 ⊢
  rw [h7]
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero] at h1
  simp only [Complex.mul_re, Complex.mul_im]
  linear_combination (circle_normSq z) * (show ℂ from mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl 1 unitAtOne).im + h1

theorem nullCylinder_isTimeOrientation : nullCylinder.IsTimeOrientation nullOrientation := by
  refine ⟨?_, fun p => ?_⟩
  · have h1 : ContMDiff (𝓡 1) (𝓡 1).tangent 0
        (fun z : Circle ↦ (mulInvariantVectorField unitAtOne z : TangentBundle (𝓡 1) Circle)) :=
      (contMDiff_mulInvariantVectorField unitAtOne).of_le (by simp)
    have h2 : Continuous fun x : ℝ ↦ (⟨x, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := timeLine_isTimeOrientation.continuous
    have h3 : Continuous (equivTangentBundleProd 𝓘(ℝ, ℝ) ℝ (𝓡 1) Circle).symm :=
      (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
    exact h3.comp ((h2.comp continuous_fst).prodMk (h1.continuous.comp continuous_snd))
  · show nullCylinder.val p _ _ < 0
    refine (nullCylinder_val p 1 1 _ _).trans_lt ?_
    rw [dangle_invariant]; norm_num

/-- The future causal vectors: `du ≥ 0` and `dv ≥ 0`. -/
theorem nullCylinder_future {p : ℝ × Circle} {v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p} (hv : nullCylinder.IsCausal v)
    (hf : nullCylinder.val p (nullOrientation p) v < 0) : 0 ≤ v.1 ∧ 0 ≤ dangle p.2 v.2 := by
  have h1 := (nullCylinder_val p v.1 v.1 v.2 v.2).symm.trans_le hv.2
  have h2 := (nullCylinder_val p 1 v.1 _ v.2).symm.trans_lt hf
  rw [dangle_invariant] at h2
  constructor <;> by_contra hn <;> push Not at hn <;> nlinarith

/-- On the future time-like vectors `du > 0`. -/
theorem nullCylinder_future_timelike {p : ℝ × Circle} {v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p}
    (hv : nullCylinder.IsTimelike v) (hf : nullCylinder.val p (nullOrientation p) v < 0) : 0 < v.1 := by
  have h0 := (nullCylinder_future hv.isCausal hf).1
  refine lt_of_le_of_ne h0 fun h => ?_
  have h1 := (nullCylinder_val p v.1 v.1 v.2 v.2).symm.trans_lt hv
  rw [← h] at h1
  norm_num at h1

theorem dreal_fst (p : ℝ × Circle) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 1)) p) :
    dreal (I := 𝓘(ℝ, ℝ).prod (𝓡 1)) Prod.fst p v = v.1 := by
  rw [dreal, mfderiv_fst]; rfl

theorem mdifferentiable_fst_cylinder : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × Circle → ℝ) :=
  mdifferentiable_fst

/-- `u` does not decrease along the future causal arcs. -/
theorem nullCylinder_fst_le {U : Set (ℝ × Circle)} {c : ℝ → ℝ × Circle} {a b : ℝ × Circle}
    (hc : nullCylinder.IsCausalArc nullOrientation U c a b) : a.1 ≤ b.1 := by
  have := monotoneOn_along hc.contMDiffOn (f := Prod.fst) (fun s _ => mdifferentiable_fst_cylinder _) (fun s hs => by
    rw [dreal_fst]; exact (nullCylinder_future (hc.causal s hs) (hc.future s hs)).1) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) zero_le_one
  simpa [hc.left, hc.right] using this

/-- `u` increases strictly along the future time-like arcs. -/
theorem nullCylinder_fst_lt {U : Set (ℝ × Circle)} {c : ℝ → ℝ × Circle} {a b : ℝ × Circle}
    (hc : nullCylinder.IsTimelikeArc nullOrientation U c a b) : a.1 < b.1 := by
  have := strictMonoOn_along hc.1.contMDiffOn (f := Prod.fst) (fun s _ => mdifferentiable_fst_cylinder _) (fun s hs => by
    rw [dreal_fst]; exact nullCylinder_future_timelike (hc.2 s hs) (hc.1.future s hs)) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) one_pos
  simpa [hc.1.left, hc.1.right] using this

/-- The circle `u = u₀`, run by `s ↦ e^{is}`. -/
def nullCircle (u₀ s : ℝ) : ℝ × Circle := nullCover (u₀, s)

theorem contMDiff_nullCircle (u₀ : ℝ) : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞ (nullCircle u₀) :=
  contMDiff_nullCover.comp (ContDiff.contMDiff (f := fun s : ℝ => (u₀, s)) (by fun_prop))

theorem mfderiv_nullCircle (u₀ s : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) (nullCircle u₀) s (1 : ℝ) =
    ((0 : ℝ), (show EuclideanSpace ℝ (Fin 1) from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (u₀, s)) s
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const u₀ s).prodMk (hasFDerivAt_id (𝕜 := ℝ) s)).hasMFDerivAt
  have h2 := ((contMDiff_nullCover.mdifferentiable (by simp) (u₀, s)).hasMFDerivAt.comp s h1).mfderiv
  refine (congrArg (fun L => L (1 : ℝ)) h2).trans ((mfderiv_nullCover (u₀, s) ((0 : ℝ), (1 : ℝ))).trans ?_)
  rw [one_smul]

theorem nullCircle_velocity (u₀ s : ℝ) :
    nullCylinder.IsCausal (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) (nullCircle u₀) s (1 : ℝ)) ∧
      nullCylinder.val (nullCircle u₀ s) (nullOrientation (nullCircle u₀ s))
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) (nullCircle u₀) s (1 : ℝ)) < 0 := by
  rw [mfderiv_nullCircle]
  have h1 : dangle (nullCircle u₀ s).2 (show EuclideanSpace ℝ (Fin 1) from
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp s (1 : ℝ)) = 1 := dangle_exp s
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have h2 := congrArg Prod.snd h
    have h3 := dangle_smul (nullCircle u₀ s).2 0 0
    rw [zero_smul, zero_mul] at h3
    exact one_ne_zero (h1.symm.trans ((congrArg (dangle (nullCircle u₀ s).2) h2).trans h3))
  · refine (nullCylinder_val _ 0 0 _ _).trans_le ?_
    simp
  · refine (nullCylinder_val _ 1 0 _ _).trans_lt ?_
    rw [h1]; norm_num

/-- **The null cylinder is not stably causal**, in the printed sense: its circles `u = u₀` are periodic light-like curves. -/
theorem nullCylinder_isStablyCausal_false : ¬ nullCylinder.IsStablyCausal := fun h =>
  h.no_periodic_causal ((contMDiff_nullCircle 0).of_le (by simp)) (T := 2 * Real.pi) (by positivity)
    (fun s => by simp [nullCircle, nullCover]) fun s => (nullCircle_velocity 0 s).1

/-- A closed future causal arc through every point `(u₀, 1)`: the circle, on `[0, 1]`. -/
theorem nullCylinder_closed_arc (u₀ : ℝ) :
    ∃ c, nullCylinder.IsCausalArc nullOrientation univ c (u₀, 1) (u₀, 1) := by
  have hk : (0 : ℝ) < 2 * Real.pi := by positivity
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1))
      (fun s => nullCircle u₀ ((2 * Real.pi) * s)) (Icc 0 1) s (1 : ℝ) = (2 * Real.pi) •
        mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) (nullCircle u₀) ((2 * Real.pi) * s) (1 : ℝ) := fun s hs => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (2 * Real.pi) * s) s
        (ContinuousLinearMap.toSpanSingleton ℝ (2 * Real.pi)) := by
      have : HasDerivAt (fun s : ℝ => (2 * Real.pi) * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      exact this.hasFDerivAt.hasMFDerivAt
    have h2 := (((contMDiff_nullCircle u₀).mdifferentiable (by simp) ((2 * Real.pi) * s)).hasMFDerivAt.comp s
      h1).hasMFDerivWithinAt.mfderivWithin (s := Icc 0 1)
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc one_pos s hs))
    refine (congrArg (fun L => L (1 : ℝ)) h2).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 1)) (nullCircle u₀) ((2 * Real.pi) * s))
      (show (1 : ℝ) • (2 * Real.pi : ℝ) = (2 * Real.pi) • (1 : ℝ) by simp)).trans (map_smul _ _ _)
  refine ⟨fun s => nullCircle u₀ ((2 * Real.pi) * s), ⟨?_, by simp [nullCircle, nullCover], by simp [nullCircle, nullCover],
    mapsTo_univ _ _, fun s hs => ?_, fun s hs => ?_⟩⟩
  · exact (((contMDiff_nullCircle u₀).comp (ContDiff.contMDiff (f := fun s : ℝ => (2 * Real.pi) * s)
      (by fun_prop))).of_le (by simp)).contMDiffOn
  · rw [hv s hs]
    have h1 := (nullCircle_velocity u₀ ((2 * Real.pi) * s)).1
    refine ⟨smul_ne_zero hk.ne' h1.1, ?_⟩
    simp only [map_smul, _root_.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (mul_pos hk hk).le (neg_nonneg.2 h1.2)]
  · rw [hv s hs, map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hk (nullCircle_velocity u₀ ((2 * Real.pi) * s)).2

/-- **The null cylinder has no time function**, in the printed sense. -/
theorem nullCylinder_no_isTimeFunction : ¬ ∃ T : ℝ × Circle → ℝ, nullCylinder.IsTimeFunction nullOrientation T := by
  rintro ⟨T, hT⟩
  obtain ⟨c, hc⟩ := nullCylinder_closed_arc 0
  exact hT.no_closed_arc nullCylinder_isTimeOrientation hc

/-- **But `u` is a time function of its Causality in the sense of `Causal.Causality.IsTimeFunction`**, the reading
DEC-259 (c): continuous, open, not decreasing for `≤`, strictly increasing for `≪`. -/
theorem nullCylinder_fst_isTimeFunction {γ : Causal.Causality (ℝ × Circle)}
    (hγ : nullCylinder.IsCausalityOf nullOrientation γ) : γ.IsTimeFunction Prod.fst :=
  isTimeFunction_causality nullCylinder_isTimeOrientation hγ continuous_fst (fun _ _ _ _ hc => nullCylinder_fst_le hc)
    fun _ _ _ _ hc => nullCylinder_fst_lt hc

/-- **The null cylinder refutes `GX.BEE96StableTimeIn 𝒦` for every stable class `𝒦` that contains its Causality**: this
Causality has a time function in the sense of DEC-259 (c), and no chronological Causality dominates it, even in the
relational sense. -/
theorem nullCylinder_bee96StableTimeIn_false {γ : Causal.Causality (ℝ × Circle)}
    (hγ : nullCylinder.IsCausalityOf nullOrientation γ) (𝒦 : GX.StableClass (ℝ × Circle)) (hmem : 𝒦.mem γ) :
    ¬ GX.BEE96StableTimeIn 𝒦 := fun h => by
  obtain ⟨c, hc⟩ := nullCylinder_closed_arc 0
  exact hc.relational_isStablyCausal_false hγ ((h γ hmem).2 ⟨_, nullCylinder_fst_isTimeFunction hγ⟩).isStablyCausal

/-- **Our transcription of the cited theorem is false**: `GX.BEE96StableTimeIn` fails on `ℝ × 𝕊¹` for the class of the
smooth Lorentzian metrics with domination on tangent vectors; so also, by the theorem above, for every class with more
dominations, as DEC-270 needs for a singular `g₀`. -/
theorem bee96StableTimeIn_printedClass_false :
    ¬ GX.BEE96StableTimeIn (printedClass (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle)) :=
  nullCylinder_bee96StableTimeIn_false (isCausalityOf_causality nullCylinder_isTimeOrientation) _
    ⟨_, _, nullCylinder_isTimeOrientation, isCausalityOf_causality nullCylinder_isTimeOrientation⟩

/-- With strict time functions the null cylinder is no counterexample: its Causality has none. -/
theorem nullCylinder_no_isStrictTime {γ : Causal.Causality (ℝ × Circle)}
    (hγ : nullCylinder.IsCausalityOf nullOrientation γ) : ¬ ∃ T, IsStrictTime γ T := by
  rintro ⟨T, hT⟩
  obtain ⟨c, hc⟩ := nullCylinder_closed_arc 0
  exact hc.no_isStrictTime hγ hT

/-- On the null cylinder the equivalence of the cited theorem holds in the printed notions, its two sides being false. -/
theorem nullCylinder_stableTime : nullCylinder.IsStablyCausal ↔
    ∃ T : ℝ × Circle → ℝ, nullCylinder.IsTimeFunction nullOrientation T :=
  iff_of_false nullCylinder_isStablyCausal_false nullCylinder_no_isTimeFunction

end NullCylinder

/-! ### § 11. The plane: an instance of §§ 3, 5 and 8 -/

/-- `∂_t` is a time orientation of the plane `x² − a t²`. -/
theorem plane_isTimeOrientation (a : ℝ) (ha : 0 < a) :
    (plane a ha).IsTimeOrientation fun _ ↦ ((1 : ℝ), (0 : ℝ)) := by
  refine ⟨(tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y := ((1 : ℝ), (0 : ℝ))))), fun x ↦ ?_⟩
  show (plane a ha).val x _ _ < 0
  rw [plane_val]; simpa using ha

/-- `t` is a time function of the plane `x² − a t²`, in the printed sense: both sides of the cited theorem are true. -/
theorem plane_isTimeFunction (a : ℝ) (ha : 0 < a) :
    (plane a ha).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) Prod.fst := by
  refine LorentzMetric.isTimeFunction_of_temporal (plane_isTimeOrientation a ha) contDiff_fst.contMDiff fun x v _ hv => ?_
  have h1 : LorentzMetric.dreal (I := 𝓘(ℝ, ℝ × ℝ)) Prod.fst x v = v.1 := by
    rw [LorentzMetric.dreal, mfderiv_eq_fderiv, fderiv_fst]; rfl
  rw [h1]
  rw [plane_val] at hv
  simp only [zero_mul, one_mul, zero_sub] at hv
  by_contra hn
  push Not at hn
  nlinarith

end GX.MetricDomination
