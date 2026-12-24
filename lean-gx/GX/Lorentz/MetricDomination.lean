import GX.BBS.StableCausality
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# BBS § 6.3 on tangent vectors: smooth Lorentzian metrics, domination `g ≺ g′`, stably causal metrics

* **`bbsdef:two_lorentzian_metrics_same`** — `colI_v1.tex:2379` — `LorentzMetric.Dominates`.
* **`bbsdef:lorentzian_metric_stably_causal`** — `colI_v1.tex:2387` — `LorentzMetric.IsStablyCausal`.

Both as printed, on tangent vectors, in the readings of record DEC-336. Target `T-bbs-metric-domination`
(`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N68 § 3); `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms.

> Let $g$, $g'$ be two Lorentzian metrics on the same manifold $X$. Then, $g'$ dominates $g$ if every
> causal tangent vector for $g$ is time-like for $g'$. We denote this relation by $g \prec g'$.
> (l.2380–2383)
>
> A Lorentzian metric $g$ is stably causal if there is a metric $g'$ such that $g \prec g'$, and such
> that $(X, g')$ is chronological, i.e. admits no periodic time-like curve. (l.2389–2391)

## Main declarations

* § 1, the definitions: `LorentzMetric I X`; `LorentzMetric.IsTimelike`, `.IsCausal`; `.Dominates`
  (`g ≺ g'`); `.IsPeriodicTimelikeCurve`; `.IsChronological`; `.IsStablyCausal`.
* § 2: `signature_iff`, `LorentzMetric.sigNeg_eq_one` (in dimension `n`: one minus sign, `n − 1` plus
  signs); `LorentzMetric.nontrivial` (no metric on a nonempty manifold of dimension `0`).
* § 3: `≺` is transitive (`Dominates.trans`), irreflexive if `X ≠ ∅` and `2 ≤ dim X < ∞`
  (`Dominates.irrefl`); in dimension `1`, `g ≺ g'` for all `g`, `g'` (`dominates_of_finrank_eq_one`).
* § 4: stably causal ⇒ chronological; `isChronological_of_mfderiv_ne_zero`, a criterion.
* § 5, against the relational notions of `GX/BBS/StableCausality.lean`: `Dominates.relational`.
* §§ 7–8, instances: `x² − a t² ≺ x² − b t²` iff `a < b` (`plane_dominates_iff`); the plane is stably
  causal (`plane_isStablyCausal`); the flat cylinder `Circle × ℝ` with circular time is not
  (`cylinder_isStablyCausal_false`), its metric being `dx² − a dθ²` (`cylinder_covering`).

## Hypothesis checklist

| the paper | here |
|---|---|
| « manifold $X$ » (l.2380) | ✓ a mathlib `C^∞` manifold (`IsManifold I ∞ X`). ⚠ weakened: any model `I`, so boundary, infinite dimension, not Hausdorff and empty are allowed |
| « two … on the same manifold » (l.2380) | ✓ `g g' : LorentzMetric I X`, the same `X` with the same smooth structure |
| « Lorentzian metrics » (l.2380) | ✓ a symmetric bilinear form on each `T_xX`, of signature `(−, +, …, +)`, `C^∞` in `x`. Smoothness is not printed in the definition; « smooth regular metric » is at l.2409–2410, « smooth Lorentzian metric » at l.2411, 2414, 2441 (DEC-336 (b)) |
| « tangent vector » (l.2382) | ✓ every `v : TangentSpace I x`, at every `x : X` |
| « every causal … for $g$ » (l.2382) | ✓ `v ≠ 0`, `g(v, v) ≤ 0`: light-like vectors included. The zero vector is excluded: it is never time-like (DEC-336 (c)) |
| « is time-like for $g'$ » (l.2382) | ✓ `g'(v, v) < 0` |
| « there is a metric $g'$ such that $g \prec g'$ » (l.2389–2390) | ✓ `∃ g' : LorentzMetric I X, g ≺ g' ∧ …`, a smooth Lorentzian metric on `X` |
| « $(X, g')$ is chronological, i.e. admits no » (l.2390) | ✓ `¬ ∃ c : ℝ → X, …` |
| « periodic » (l.2390) | ✓ `c (s + T) = c s` for all `s`, for some `T > 0` |
| « time-like curve » (l.2390–2391) | ✓ `c : ℝ → X` of class `C¹`, `g'(c'(s), c'(s)) < 0` for every `s`. The class is not printed: DEC-336 (d), SCOPE (a) |

## SCOPE (disclosed)

* **(a) `C¹` against piecewise `C¹`.** Proved in `GX/Lorentz/TimelikeCorners.lean`: on a manifold without
  boundary, Hausdorff or not, of any dimension, `(X, g)` has a `C¹` periodic time-like curve iff it has a piecewise `C¹`
  one whose two velocities `u`, `w` at each corner lie in one time cone (`GX.TimelikeCorners.isChronological_iff_corneredLoop`), and iff it has a `C^∞` one
  (`GX.TimelikeCorners.isChronological_iff_smooth`). With a time orientation: iff a finite nonempty chain
  of future time-like arcs goes from a point to itself (`GX.TimelikeCorners.isChronological_iff_chain`).
  With a boundary nothing is claimed.
* **(b) Dimension.** On the empty manifold every metric is stably causal
  (`LorentzMetric.isStablyCausal_of_isEmpty`); in dimension `0` only the empty manifold has a metric;
  in dimension `1` every nonzero vector is time-like, and `g ≺ g`.
* **(c) Time orientation.** The paper requires spacetimes oriented and time oriented (l.497); these two
  definitions do not mention it, and neither do these (DEC-336 (e)). A time orientation of `g` is one of every `g'`
  with `g ≺ g'` (`Dominates.isTimeOrientation`): for a time-oriented `g`, asking it of `g'` changes nothing.
* **(d) The relational notions** (DEC-259 (c)). Proved: if `g ≺ g'`, `V` time-orients `g`, and `γ`, `γ'`
  are the Causalities of `(g, V)`, `(g', V)` (`IsCausalityOf`), then `GX.Dominates γ γ'`. That such a `γ`
  exists is proved on every manifold without boundary in `GX/Lorentz/TemporalMetric.lean`
  (`GX.MetricDomination.LorentzMetric.isCausalityOf_causality`); here on `(ℝ, −dt²)`, of dimension `1` (`timeLine_isCausalityOf`). Proved, without boundary:
  if the witness `g'` has such a `γ'`, `g` stably causal ⇒ `GX.IsStablyCausal γ` (`GX.TimelikeCorners.isStablyCausal_relational`). The converse of the first is false (argued,
  `GX/BBS/StableCausality.lean`, SCOPE (a)); that of the second is not claimed.
* **(e) Not here.** The singular metric `g₀` of `bbsrem:stablecausal` (l.2402) and `bbslem:singstable`: it
  is not a `LorentzMetric`. Its domination and stable causality, on tangent vectors, are in `GX/Lorentz/SingularDomination.lean` (DEC-345).
  On the regular part it is one: `GX.RegularMetric.restrictedMetric` (`GX/Lorentz/RegularMetric.lean`, DEC-346).
  `bbsthm:stabletime` is proved with the definitions of this file in `GX/Lorentz/MetricTimeSmooth.lean`
  (`GX.MetricDomination.LorentzMetric.bbsthm_stabletime`, DEC-342).
* **(f)** `LorentzMetric` duplicates `Lorentz.Metric` of lean-lorentz (continuous, there), which lean-gx
  does not import; to be removed when the packages merge (DEC-158).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set TopologicalSpace Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination


universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H]

/-! ### § 1. Lorentzian metrics -/

section Defs

variable (I : ModelWithCorners ℝ E H)
  (X : Type w) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A **Lorentzian metric** on the smooth manifold `X`: a symmetric bilinear form on each tangent
space `T_xX`, of signature `(−, +, …, +)`, depending smoothly (`C^∞`) on `x`. -/
structure LorentzMetric where
  /-- The bilinear form `g_x` on `T_xX`. -/
  val : ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ
  /-- `g_x` is symmetric. -/
  symm : ∀ (x : X) (v w : TangentSpace I x), val x v w = val x w v
  /-- `g_x` has signature `(−, +, …, +)`: it is negative on some vector `t` and positive definite
  on the orthogonal of `t`. In finite dimension this is « one minus sign, all the other signs plus »
  (`LorentzMetric.sigNeg_eq_one`, `signature_iff`). -/
  signature : ∀ x : X, ∃ t : TangentSpace I x, val x t t < 0 ∧
    ∀ v : TangentSpace I x, val x t v = 0 → v ≠ 0 → 0 < val x v v
  /-- `x ↦ g_x` is a `C^∞` section of the bundle of bilinear forms on the tangent spaces. -/
  smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
      (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (val x))

end Defs

variable {I : ModelWithCorners ℝ E H}
  {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

namespace LorentzMetric

/-- The tangent vector `v` is **time-like** for `g`: `g(v, v) < 0`. -/
def IsTimelike (g : LorentzMetric I X) {x : X} (v : TangentSpace I x) : Prop := g.val x v v < 0

/-- The tangent vector `v` is **causal** for `g`, that is time-like or light-like: `v ≠ 0` and
`g(v, v) ≤ 0`. -/
def IsCausal (g : LorentzMetric I X) {x : X} (v : TangentSpace I x) : Prop :=
  v ≠ 0 ∧ g.val x v v ≤ 0

/-- **Domination**, `g ≺ g′` (l.2380–2383): « every causal tangent vector for `g` is time-like for
`g′` ». -/
def Dominates (g g' : LorentzMetric I X) : Prop :=
  ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → g'.IsTimelike v

@[inherit_doc] scoped infix:50 " ≺ " => LorentzMetric.Dominates

/-- `c` is a **periodic time-like curve** of `(X, g)`: a `C¹` map `c : ℝ → X`, periodic of some
period `T > 0`, whose velocity `c′(s)` is time-like for `g` at every `s`. -/
structure IsPeriodicTimelikeCurve (g : LorentzMetric I X) (c : ℝ → X) : Prop where
  /-- `c` is of class `C¹`. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I 1 c
  /-- `c` is periodic. -/
  periodic : ∃ T : ℝ, 0 < T ∧ Function.Periodic c T
  /-- The velocity of `c` is time-like. -/
  timelike : ∀ s : ℝ, g.IsTimelike (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ))

/-- `(X, g)` is **chronological** (l.2390–2391): it « admits no periodic time-like curve ». -/
def IsChronological (g : LorentzMetric I X) : Prop := ¬ ∃ c : ℝ → X, g.IsPeriodicTimelikeCurve c

/-- `g` is **stably causal** (l.2389–2391): « there is a metric `g′` such that `g ≺ g′`, and such
that `(X, g′)` is chronological ». -/
def IsStablyCausal (g : LorentzMetric I X) : Prop :=
  ∃ g' : LorentzMetric I X, g ≺ g' ∧ g'.IsChronological

end LorentzMetric

open scoped LorentzMetric

/-! ### § 2. The signature, and the dimension -/

/-- A symmetric form positive on the nonzero vectors orthogonal to one vector `t` is positive on
those orthogonal to any `u` with `B(u, u) < 0` (as in `Lorentz.Metric`, lean-lorentz). -/
theorem pos_of_orthogonal {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, B v w = B w v) {t : V}
    (ht : ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v) {u : V} (hu : B u u < 0) {v : V}
    (huv : B u v = 0) (hv : v ≠ 0) : 0 < B v v := by
  by_contra hn
  push Not at hn
  have h1 : B t ((B t v) • u - (B t u) • v) = 0 := by simp; ring
  have h2 : B ((B t v) • u - (B t u) • v) ((B t v) • u - (B t u) • v)
      = (B t v) ^ 2 * B u u + (B t u) ^ 2 * B v v := by
    simp [huv, hs v u]; ring
  have h3 : (B t v) • u - (B t u) • v = 0 := by
    by_contra h
    have := ht _ h1 h
    rw [h2] at this
    nlinarith [sq_nonneg (B t v), sq_nonneg (B t u)]
  have h4 : B u ((B t v) • u - (B t u) • v) = (B t v) * B u u := by simp [huv]
  rw [h3, map_zero] at h4
  exact absurd (ht v ((mul_eq_zero.1 h4.symm).resolve_right hu.ne) hv) (not_lt.2 hn)

/-- **The signature**, in finite dimension: the condition « `B(t, t) < 0` for some `t`, and `B` is
positive definite on the orthogonal of `t` » holds iff `B` has exactly one minus sign and
`dim V − 1` plus signs (mathlib's `sigNeg`, `sigPos`), so that no sign is `0`. -/
theorem signature_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (hs : ∀ v w, B v w = B w v) :
    (∃ t, B t t < 0 ∧ ∀ v, B t v = 0 → v ≠ 0 → 0 < B v v) ↔
      sigNeg B.toQuadraticMap = 1 ∧ sigPos B.toQuadraticMap + 1 = Module.finrank ℝ V := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  constructor
  · rintro ⟨t, ht, hpos⟩
    have ht0 : t ≠ 0 := by rintro rfl; simp at ht
    have h1 : 1 ≤ sigNeg B.toQuadraticMap := by
      rw [← finrank_span_singleton (K := ℝ) ht0]
      refine le_sigNeg_of_negDef _ fun ⟨x, hx⟩ hx0 ↦ ?_
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have ha : a ≠ 0 := by rintro rfl; simp at hx0
      have : 0 < a * a := mul_self_pos.2 ha
      simp only [QuadraticMap.restrict_apply, QuadraticMap.neg_apply,
        LinearMap.BilinMap.toQuadraticMap_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      nlinarith
    have h2 : Module.finrank ℝ (LinearMap.ker (B t)) ≤ sigPos B.toQuadraticMap := by
      refine le_sigPos_of_posDef _ fun ⟨x, hx⟩ hx0 ↦ ?_
      exact hpos x (LinearMap.mem_ker.1 hx) (fun h ↦ hx0 (Subtype.ext h))
    have h3 := LinearMap.finrank_range_add_finrank_ker (B t)
    have h4 : Module.finrank ℝ (LinearMap.range (B t)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (B t))
    omega
  · rintro ⟨h1, h2⟩
    obtain ⟨W, hW, hWneg⟩ := exists_finrank_eq_sigNeg_and_negDef B.toQuadraticMap
    rw [h1] at hW
    obtain ⟨⟨t, htW⟩, ht0, -⟩ := finrank_eq_one_iff'.1 hW
    have ht : B t t < 0 := by
      have := hWneg ⟨t, htW⟩ ht0
      simpa using this
    refine ⟨t, ht, fun v htv hv ↦ ?_⟩
    by_contra hn
    push Not at hn
    have hli : LinearIndependent ℝ ![t, v] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h3 : B t (a • t + b • v) = a * B t t := by simp [htv]
      rw [hab, map_zero] at h3
      have ha : a = 0 := (mul_eq_zero.1 h3.symm).resolve_right ht.ne
      subst ha
      exact ⟨rfl, by simpa [hv] using hab⟩
    have h4 : Module.finrank ℝ (Submodule.span ℝ (range ![t, v])) = 2 := by
      simpa using finrank_span_eq_card hli
    have h5 : ∀ x ∈ Submodule.span ℝ (range ![t, v]), B.toQuadraticMap x ≤ 0 := by
      intro x hx
      simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union] at hx
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hx
      have h6 : B (a • t + b • v) (a • t + b • v) = a ^ 2 * B t t + b ^ 2 * B v v := by
        simp [htv, hs v t]; ring
      rw [LinearMap.BilinMap.toQuadraticMap_apply, h6]
      nlinarith [sq_nonneg a, sq_nonneg b]
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos h5
    omega

namespace LorentzMetric

variable {g g' g'' : LorentzMetric I X}

/-- The form `g_x` as a mathlib bilinear form on `T_xX`. -/
def form (g : LorentzMetric I X) (x : X) : LinearMap.BilinForm ℝ (TangentSpace I x) :=
  ContinuousLinearMap.coeLM ℝ ∘ₗ (g.val x).toLinearMap

@[simp] theorem form_apply (g : LorentzMetric I X) (x : X) (v w : TangentSpace I x) :
    g.form x v w = g.val x v w := rfl

/-- On a manifold of finite dimension `n`, each `g_x` has exactly one minus sign and `n − 1` plus
signs. -/
theorem sigNeg_eq_one [FiniteDimensional ℝ E] (g : LorentzMetric I X) (x : X) :
    sigNeg (g.form x).toQuadraticMap = 1 ∧
      sigPos (g.form x).toQuadraticMap + 1 = Module.finrank ℝ E := by
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  exact (signature_iff (g.form x) (g.symm x)).1 (g.signature x)

theorem IsTimelike.ne_zero {x : X} {v : TangentSpace I x} (h : g.IsTimelike v) : v ≠ 0 := by
  rintro rfl
  simp [IsTimelike] at h

theorem IsTimelike.isCausal {x : X} {v : TangentSpace I x} (h : g.IsTimelike v) : g.IsCausal v :=
  ⟨h.ne_zero, le_of_lt h⟩

/-- A nonzero vector orthogonal to a time-like one is space-like. -/
theorem IsTimelike.pos_of_orthogonal {x : X} {u v : TangentSpace I x} (hu : g.IsTimelike u)
    (huv : g.val x u v = 0) (hv : v ≠ 0) : 0 < g.val x v v := by
  obtain ⟨t, -, ht⟩ := g.signature x
  exact MetricDomination.pos_of_orthogonal (g.form x) (g.symm x) ht hu huv hv

/-- A point where there is a Lorentzian metric has a nonzero tangent space: in dimension `0` a
nonempty manifold has no Lorentzian metric. -/
theorem nontrivial (g : LorentzMetric I X) (x : X) : Nontrivial E := by
  obtain ⟨t, ht, -⟩ := g.signature x
  exact ⟨(t : E), 0, IsTimelike.ne_zero (g := g) ht⟩

/-! ### § 3. Domination -/

/-- `g ≺ g′`, unfolded: `g(v, v) ≤ 0` and `v ≠ 0` imply `g′(v, v) < 0`. -/
theorem dominates_iff : g ≺ g' ↔ ∀ (x : X) (v : TangentSpace I x), v ≠ 0 → g.val x v v ≤ 0 →
    g'.val x v v < 0 := by
  exact ⟨fun h x v hv hle ↦ h x v ⟨hv, hle⟩, fun h x v hv ↦ h x v hv.1 hv.2⟩

/-- `≺` is transitive. -/
theorem Dominates.trans (h : g ≺ g') (h' : g' ≺ g'') : g ≺ g'' := by
  exact fun x v hv ↦ h' x v (h x v hv).isCausal

/-- In finite dimension at least `2` there is a light-like vector at every point. -/
theorem exists_lightlike (hE : 1 < Module.finrank ℝ E) (g : LorentzMetric I X) (x : X) :
    ∃ v : TangentSpace I x, v ≠ 0 ∧ g.val x v v = 0 := by
  obtain ⟨t, ht, hpos⟩ := g.signature x
  haveI : FiniteDimensional ℝ (TangentSpace I x) :=
    Module.finite_of_finrank_pos (show 0 < Module.finrank ℝ E by omega)
  have hker : LinearMap.ker (g.form x t) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_self]; exact hE)
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have htw : g.val x t w = 0 := hw
  have hww := hpos w htw hw0
  set a := Real.sqrt (g.val x w w) with ha
  set b := Real.sqrt (-g.val x t t) with hb
  have ha0 : 0 < a := Real.sqrt_pos.2 hww
  have ha2 : a * a = g.val x w w := Real.mul_self_sqrt hww.le
  have hb2 : b * b = -g.val x t t := Real.mul_self_sqrt (by linarith)
  refine ⟨a • t + b • w, fun h0 ↦ ?_, ?_⟩
  · have h1 : g.val x t (a • t + b • w) = a * g.val x t t := by simp [htw]
    rw [h0, map_zero] at h1
    exact (mul_neg_of_pos_of_neg ha0 ht).ne h1.symm
  · have h1 : g.val x (a • t + b • w) (a • t + b • w)
        = (a * a) * g.val x t t + (b * b) * g.val x w w := by
      simp [htw, g.symm x w t]; ring
    rw [h1, ha2, hb2]; ring

/-- `≺` is irreflexive on a nonempty manifold of finite dimension at least `2`. -/
theorem Dominates.irrefl [Nonempty X] (hE : 1 < Module.finrank ℝ E) (g : LorentzMetric I X) :
    ¬ g ≺ g := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨v, hv, h0⟩ := g.exists_lightlike hE x
  exact (h x v ⟨hv, h0.le⟩).ne h0

/-- `≺` is asymmetric on a nonempty manifold of finite dimension at least `2`. -/
theorem Dominates.asymm [Nonempty X] (hE : 1 < Module.finrank ℝ E) (h : g ≺ g') : ¬ g' ≺ g := by
  exact fun h' ↦ Dominates.irrefl hE g (h.trans h')

/-- In dimension `1` every nonzero vector is time-like, for every metric; so any two metrics
dominate each other, and `g ≺ g`. -/
theorem dominates_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) (g g' : LorentzMetric I X) :
    g ≺ g' := by
  intro x v hv
  obtain ⟨t, ht, -⟩ := g'.signature x
  have hE' : Module.finrank ℝ (TangentSpace I x) = 1 := hE
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one hE' (IsTimelike.ne_zero (g := g') ht) v
  have ha : a ≠ 0 := by rintro rfl; exact hv.1 (zero_smul _ _)
  have : 0 < a * a := mul_self_pos.2 ha
  have h1 : g'.val x (a • t) (a • t) = (a * a) * g'.val x t t := by simp; ring
  rw [IsTimelike, h1]
  exact mul_neg_of_pos_of_neg this ht

/-- On the empty manifold every metric dominates every other one. -/
theorem dominates_of_isEmpty [IsEmpty X] (g g' : LorentzMetric I X) : g ≺ g' := by
  exact fun x ↦ isEmptyElim x

/-! ### § 4. Chronological and stably causal metrics -/

/-- On the empty manifold every metric is stably causal. -/
theorem isStablyCausal_of_isEmpty [IsEmpty X] (g : LorentzMetric I X) : g.IsStablyCausal := by
  exact ⟨g, dominates_of_isEmpty g g, fun ⟨c, _⟩ ↦ isEmptyElim (c 0)⟩

/-- A metric dominated by a chronological one is chronological. -/
theorem Dominates.isChronological (h : g ≺ g') (h' : g'.IsChronological) : g.IsChronological := by
  exact fun ⟨c, hc⟩ ↦ h' ⟨c, hc.contMDiff, hc.periodic, fun s ↦ h _ _ (hc.timelike s).isCausal⟩

/-- A stably causal metric is chronological. -/
theorem IsStablyCausal.isChronological (h : g.IsStablyCausal) : g.IsChronological := by
  obtain ⟨g', h1, h2⟩ := h
  exact h1.isChronological h2

/-- A metric dominated by a stably causal one is stably causal. -/
theorem Dominates.isStablyCausal (h : g ≺ g') (h' : g'.IsStablyCausal) : g.IsStablyCausal := by
  exact ⟨g', h, h'.isChronological⟩

/-- A stably causal metric has no periodic **causal** `C¹` curve, light-like ones included. -/
theorem IsStablyCausal.no_periodic_causal (h : g.IsStablyCausal) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic c T) :
    ¬ ∀ s : ℝ, g.IsCausal (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)) := by
  obtain ⟨g', h1, h2⟩ := h
  exact fun h3 ↦ h2 ⟨c, hc, ⟨T, hT, hper⟩, fun s ↦ h1 _ _ (h3 s)⟩

/-- A criterion: `g` is chronological if there is a differentiable function `f : X → ℝ` whose
differential is nonzero on every time-like vector (by Rolle's theorem along the curve). -/
theorem isChronological_of_mfderiv_ne_zero {f : X → ℝ} (hf : MDifferentiable I 𝓘(ℝ, ℝ) f)
    (h : ∀ (x : X) (v : TangentSpace I x), g.IsTimelike v → (mfderiv I 𝓘(ℝ, ℝ) f x v : ℝ) ≠ 0) :
    g.IsChronological := by
  rintro ⟨c, hc, ⟨T, hT, hper⟩, htl⟩
  have hd : ∀ s, HasDerivAt (f ∘ c) (mfderiv I 𝓘(ℝ, ℝ) f (c s) (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ))) s := by
    intro s
    have h1 := (hf (c s)).hasMFDerivAt.comp s ((hc.mdifferentiable one_ne_zero) s).hasMFDerivAt
    have h2 : HasFDerivAt (f ∘ c) (show ℝ →L[ℝ] ℝ from
        (mfderiv I 𝓘(ℝ, ℝ) f (c s)).comp (mfderiv 𝓘(ℝ, ℝ) I c s)) s := h1.hasFDerivAt
    exact h2.hasDerivAt
  obtain ⟨s, -, hs⟩ := exists_hasDerivAt_eq_zero (f := f ∘ c) hT
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (by simp [hper.eq]) (fun s _ ↦ hd s)
  exact h _ _ (htl s) hs

/-! ### § 5. Time orientation, and the relational notions `GX.Dominates`, `GX.IsStablyCausal` -/

/-- A **time orientation** of `(X, g)`: a continuous vector field `V`, time-like everywhere. -/
structure IsTimeOrientation (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) : Prop where
  continuous : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle I X)
  timelike : ∀ x, g.IsTimelike (V x)

/-- If `g ≺ g′`, a time orientation of `g` is one of `g′`. -/
theorem Dominates.isTimeOrientation (h : g ≺ g') {V : ∀ x : X, TangentSpace I x}
    (hV : g.IsTimeOrientation V) : g'.IsTimeOrientation V := by
  exact ⟨hV.continuous, fun x ↦ h x _ (hV.timelike x).isCausal⟩

/-- If `g ≺ g′`, a `g`-causal vector on the side of the `g`-time-like vector `u` (the future of a
time orientation) is `g′`-time-like and on the same side for `g′`. -/
theorem Dominates.future (h : g ≺ g') {x : X} {u v : TangentSpace I x} (hu : g.IsTimelike u)
    (hv : g.IsCausal v) (huv : g.val x u v < 0) : g'.IsTimelike v ∧ g'.val x u v < 0 := by
  refine ⟨h x v hv, ?_⟩
  by_contra hn
  push Not at hn
  have hu' : g'.val x u u < 0 := h x u hu.isCausal
  -- a point of the segment `[u, v]` where `g′(u, ·)` vanishes
  set a := g'.val x u v with ha
  set b := -g'.val x u u with hb
  have hb0 : 0 < b := by simp only [hb]; linarith
  have huu : g.val x u u < 0 := hu
  have hw0 : a • u + b • v ≠ 0 := by
    intro h0
    have h1 : g.val x u (a • u + b • v) = a * g.val x u u + b * g.val x u v := by simp
    rw [h0, map_zero] at h1
    nlinarith [mul_neg_of_pos_of_neg hb0 huv]
  have hw : g.IsCausal (a • u + b • v) := by
    refine ⟨hw0, ?_⟩
    have h1 : g.val x (a • u + b • v) (a • u + b • v)
        = a ^ 2 * g.val x u u + 2 * (a * b) * g.val x u v + b ^ 2 * g.val x v v := by
      simp [g.symm x v u]; ring
    rw [h1]
    nlinarith [mul_nonneg (sq_nonneg a) (neg_nonneg.2 huu.le), mul_nonneg (mul_nonneg hn hb0.le)
      (neg_nonneg.2 huv.le), mul_nonneg (sq_nonneg b) (neg_nonneg.2 hv.2)]
  have h2 : g'.val x u (a • u + b • v) = 0 := by simp [← ha, hb]; ring
  exact absurd (IsTimelike.pos_of_orthogonal (g := g') hu' h2 hw0) (not_lt.2 (le_of_lt (h x _ hw)))

/-- `c`, on `[0, 1]`, is a **future causal arc** of `(X, g, V)` in `U` from `y` to `z`: `c` is `C¹`
on `[0, 1]`, stays in `U`, and its velocity is causal and future-directed, `g(V, c′) < 0`. -/
structure IsCausalArc (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (U : Set X)
    (c : ℝ → X) (y z : X) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc 0 1)
  left : c 0 = y
  right : c 1 = z
  mapsTo : MapsTo c (Icc 0 1) U
  causal : ∀ s ∈ Icc (0 : ℝ) 1, g.IsCausal (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ))
  future : ∀ s ∈ Icc (0 : ℝ) 1,
    g.val (c s) (V (c s)) (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ)) < 0

/-- A future causal arc whose velocity is time-like: a **future time-like arc**. -/
def IsTimelikeArc (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (U : Set X)
    (c : ℝ → X) (y z : X) : Prop :=
  g.IsCausalArc V U c y z ∧
    ∀ s ∈ Icc (0 : ℝ) 1, g.IsTimelike (mfderivWithin 𝓘(ℝ, ℝ) I c (Icc 0 1) s (1 : ℝ))

/-- `γ` is **the Causality of the time-oriented metric** `(g, V)`: in every open `U`, `y ≤_U z` iff a
finite chain of future causal arcs in `U` (a piecewise `C¹` future causal curve, or the point `y`
alone) joins `y` to `z`, and `y ≪_U z` iff a finite nonempty chain of future time-like arcs does. -/
structure IsCausalityOf (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x)
    (γ : Causal.Causality X) : Prop where
  le_iff : ∀ (U : Opens X) (y z : X), γ.le U y z ↔
    y ∈ U ∧ ReflTransGen (fun a b ↦ ∃ c, g.IsCausalArc V U c a b) y z
  lt_iff : ∀ (U : Opens X) (y z : X), γ.lt U y z ↔
    TransGen (fun a b ↦ ∃ c, g.IsTimelikeArc V U c a b) y z

/-- If `g ≺ g′`, a future causal arc for `g` is a future time-like arc for `g′`, in the same open
set, for the same time orientation. -/
theorem Dominates.isTimelikeArc (h : g ≺ g') {V : ∀ x : X, TangentSpace I x}
    (hV : g.IsTimeOrientation V) {U : Set X} {c : ℝ → X} {y z : X} (hc : g.IsCausalArc V U c y z) :
    g'.IsTimelikeArc V U c y z := by
  have h1 := fun s hs ↦ h.future (hV.timelike (c s)) (hc.causal s hs) (hc.future s hs)
  exact ⟨⟨hc.contMDiffOn, hc.left, hc.right, hc.mapsTo, fun s hs ↦ (h1 s hs).1.isCausal,
    fun s hs ↦ (h1 s hs).2⟩, fun s hs ↦ (h1 s hs).1⟩

/-- **The printed domination implies the relational one**: if `g ≺ g′` on tangent vectors, the
Causality of `(g′, V)` dominates that of `(g, V)` in the sense of `GX.Dominates` (DEC-259 (c)), for
every time orientation `V` of `g`; and this on every open set, not only on small ones. -/
theorem Dominates.relational (h : g ≺ g') {V : ∀ x : X, TangentSpace I x}
    (hV : g.IsTimeOrientation V) {γ γ' : Causal.Causality X} (hγ : g.IsCausalityOf V γ)
    (hγ' : g'.IsCausalityOf V γ') : GX.Dominates γ γ' := by
  refine GX.Dominates.of_forall fun U y z hyz hne ↦ ?_
  obtain ⟨-, h1⟩ := (hγ.le_iff U y z).1 hyz
  refine (hγ'.lt_iff U y z).2 ?_
  rcases reflTransGen_iff_eq_or_transGen.1 h1 with h2 | h2
  · exact absurd h2.symm hne
  · exact h2.mono fun a b ⟨c, hc⟩ ↦ ⟨c, h.isTimelikeArc hV hc⟩

end LorentzMetric

/-! ### § 6. Smoothness of the metrics of the instances -/

set_option backward.isDefEq.respectTransparency false in
/-- The constant form `B` is a smooth section over the vector space `F`. -/
theorem contMDiff_const_form {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun x : F ↦ TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ) x B) := by
  intro x
  rw [contMDiffAt_section]
  convert! contMDiffAt_const (c := B)
  ext v w
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The pull-back `(φ*B)_x(v, w) = B(dφ_x v, dφ_x w)` of a constant form `B` on `F` by `φ : X → F`. -/
def pullbackForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (φ : X → F) (x : X) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (show TangentSpace I x →L[ℝ] F from mfderiv I 𝓘(ℝ, F) φ x)).comp
    (B.comp (show TangentSpace I x →L[ℝ] F from mfderiv I 𝓘(ℝ, F) φ x))

omit [IsManifold I ∞ X] in
theorem pullbackForm_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) (φ : X → F) (x : X) (v w : TangentSpace I x) :
    pullbackForm B φ x v w = B (mfderiv I 𝓘(ℝ, F) φ x v) (mfderiv I 𝓘(ℝ, F) φ x w) := rfl

/-- The pull-back `φ*B` of a constant form `B` on the vector space `F` by a smooth map `φ : X → F`
is a smooth section. -/
theorem contMDiff_pullback {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F →L[ℝ] F →L[ℝ] ℝ) {φ : X → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : X ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (pullbackForm B φ x)) := by
  intro x₀
  rw [contMDiffAt_section]
  have h1 := (hφ x₀).mfderiv_const (m := ∞) (by simp)
  set D := inTangentCoordinates I 𝓘(ℝ, F) id φ (mfderiv I 𝓘(ℝ, F) φ) x₀ with hD
  have h2 : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
      (fun x ↦ ((ContinuousLinearMap.compL ℝ E F ℝ).flip (D x)).comp (B.comp (D x))) x₀ :=
    (ContMDiffAt.clm_comp (contMDiffAt_const (c := (ContinuousLinearMap.compL ℝ E F ℝ).flip)
      |>.clm_apply h1) (contMDiffAt_const.clm_comp h1))
  have hU : ∀ᶠ x in nhds x₀, x ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  refine h2.congr_of_eventuallyEq (hU.mono fun x hx ↦ ?_)
  ext v w
  refine (inCoordinates_apply_eq₂ (F₁ := E) (E₁ := fun x : X ↦ TangentSpace I x) (F₂ := E)
    (E₂ := fun x : X ↦ TangentSpace I x) (F₃ := ℝ) (E₃ := fun _ : X ↦ ℝ)
    (by simpa using hx) (by simpa using hx) (by simp)).trans ?_
  simp [hD, ContinuousLinearMap.inCoordinates, inTangentCoordinates, pullbackForm_apply]
  rfl

/-! ### § 7. The plane -/

/-- The bilinear form of the quadratic form `x² − a t²` on `ℝ × ℝ`, a point being `(t, x)`. -/
def planeForm (a : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ) -
    a • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem planeForm_apply (a : ℝ) (v w : ℝ × ℝ) :
    planeForm a v w = v.2 * w.2 - a * (v.1 * w.1) := by
  simp [planeForm]

/-- The flat metric `dx² − a dt²` of the plane `ℝ × ℝ`, `a > 0`. -/
def plane (a : ℝ) (ha : 0 < a) : LorentzMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  val _ := planeForm a
  symm _ v w := by
    change planeForm a v w = planeForm a w v
    rw [planeForm_apply, planeForm_apply]; ring
  signature _ := by
    refine ⟨((1 : ℝ), (0 : ℝ)), ?_, fun v h hv ↦ ?_⟩
    · change planeForm a (1, 0) (1, 0) < 0
      rw [planeForm_apply]; simpa using ha
    · change planeForm a (1, 0) v = 0 at h
      change 0 < planeForm a v v
      rw [planeForm_apply] at h ⊢
      have h1 : v.1 = 0 := (mul_eq_zero.1 (by linarith : a * v.1 = 0)).resolve_left ha.ne'
      have h2 : v.2 ≠ 0 := fun h2 ↦ hv (Prod.ext h1 h2)
      rw [h1]
      have := mul_self_pos.2 h2
      linarith
  smooth := contMDiff_const_form _

theorem plane_val (a : ℝ) (ha : 0 < a) (p v w : ℝ × ℝ) :
    (plane a ha).val p v w = v.2 * w.2 - a * (v.1 * w.1) := by
  exact planeForm_apply a v w

/-- `x² − a t² ≺ x² − b t²` iff `a < b`. -/
theorem plane_dominates_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    plane a ha ≺ plane b hb ↔ a < b := by
  rw [LorentzMetric.dominates_iff]
  constructor
  · intro h
    have hs : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
    have h1 := h (0, 0) (1, Real.sqrt a) (fun h0 ↦ one_ne_zero (congrArg Prod.fst h0))
      (by rw [plane_val]; simp only; rw [hs]; linarith)
    rw [plane_val] at h1
    simp only at h1
    rw [hs] at h1
    linarith
  · intro hab x v hv hle
    rw [plane_val] at hle ⊢
    have h1 : v.1 ≠ 0 := fun h0 ↦ hv (by
      rw [h0] at hle
      exact Prod.ext h0 (mul_self_eq_zero.1 (le_antisymm (by linarith) (mul_self_nonneg _))))
    nlinarith [mul_self_pos.2 h1]

/-- The plane `x² − a t²` is chronological: `t` has no critical point along a time-like curve. -/
theorem plane_isChronological (a : ℝ) (ha : 0 < a) : (plane a ha).IsChronological := by
  refine LorentzMetric.isChronological_of_mfderiv_ne_zero (f := Prod.fst)
    differentiable_fst.mdifferentiable fun x v hv h0 ↦ ?_
  have h1 : v.1 = 0 := by
    rw [mfderiv_eq_fderiv, fderiv_fst] at h0
    exact h0
  have h2 : (plane a ha).val x v v < 0 := hv
  rw [plane_val, h1] at h2
  nlinarith [mul_self_nonneg v.2]

/-- The plane `x² − a t²` is stably causal, with the witness `x² − (a + 1) t²`. -/
theorem plane_isStablyCausal (a : ℝ) (ha : 0 < a) : (plane a ha).IsStablyCausal := by
  exact ⟨plane (a + 1) (by linarith), (plane_dominates_iff _ _).2 (by linarith),
    plane_isChronological _ _⟩

/-! ### § 8. The flat cylinder with circular time -/

/-- The bilinear form of `x² − a |z|²` on `ℂ × ℝ`, a point being `(z, x)`. -/
def cylinderForm (a : ℝ) : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℂ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℂ ℝ) -
    a • ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) +
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).smulRight
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)))

theorem cylinderForm_apply (a : ℝ) (v w : ℂ × ℝ) :
    cylinderForm a v w = v.2 * w.2 - a * (v.1.re * w.1.re + v.1.im * w.1.im) := by
  simp [cylinderForm]
  ring

/-- The inclusion of the unit circle in `ℂ`. -/
def circleIncl (z : Circle) : ℂ := z

/-- The inclusion of the cylinder `Circle × ℝ` in `ℂ × ℝ`. -/
def cylinderIncl (p : Circle × ℝ) : ℂ × ℝ := (circleIncl p.1, p.2)

theorem contMDiff_circleIncl : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ circleIncl :=
  haveI := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ) (n := 1)

theorem mfderiv_circleIncl_injective (z : Circle) :
    Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl z) :=
  haveI := finrank_real_complex_fact'
  mfderiv_coe_sphere_injective (E := ℂ) (n := 1) z

theorem contMDiff_cylinderIncl :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ cylinderIncl :=
  (contMDiff_circleIncl.comp contMDiff_fst).prodMk_space contMDiff_snd

theorem mfderiv_cylinderIncl_apply (p : Circle × ℝ) (e : EuclideanSpace ℝ (Fin 1)) (x : ℝ) :
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) cylinderIncl p (e, x) =
      ((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.1 e : ℂ), x) := by
  have h1 := (contMDiff_circleIncl.mdifferentiable (by simp) p.1).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) p)
  have h2 : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) cylinderIncl p
      (((mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) ℝ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h1.prodMk (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) p)
  rw [h2.mfderiv]
  rfl

/-- The **flat cylinder with circular time**: the manifold `Circle × ℝ` with the metric induced by
`dx² − a |dz|²` of `ℂ × ℝ`, that is `dx² − a dθ²` (`cylinder_covering`), `a > 0`. -/
def cylinder (a : ℝ) (ha : 0 < a) : LorentzMetric ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) where
  val p := pullbackForm (cylinderForm a) cylinderIncl p
  symm p v w := by
    rw [pullbackForm_apply, pullbackForm_apply, cylinderForm_apply, cylinderForm_apply]
    ring
  signature p := by
    set e₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he₁
    set z : ℂ := mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.1 e₁ with hz
    have he₁0 : e₁ ≠ 0 := by simp [he₁]
    have hz0 : z ≠ 0 := fun h ↦ he₁0 (mfderiv_circleIncl_injective p.1 (h.trans (map_zero _).symm))
    have hz1 : 0 < z.re * z.re + z.im * z.im := Complex.normSq_pos.2 hz0
    refine ⟨(e₁, (0 : ℝ)), ?_, fun v h hv ↦ ?_⟩
    · rw [pullbackForm_apply, cylinderForm_apply, mfderiv_cylinderIncl_apply]
      change (0 : ℝ) * 0 - a * (z.re * z.re + z.im * z.im) < 0
      have := mul_pos ha hz1
      linarith
    · obtain ⟨e, x⟩ := v
      have he : e = (e 0 : ℝ) • e₁ := by
        ext i
        fin_cases i
        simp [he₁]
      have hd : (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) circleIncl p.1 e : ℂ) = (e 0 : ℝ) • z := by
        conv_lhs => rw [he]
        exact map_smul _ _ _
      rw [pullbackForm_apply, cylinderForm_apply, mfderiv_cylinderIncl_apply] at h ⊢
      rw [mfderiv_cylinderIncl_apply] at h
      rw [hd] at h ⊢
      change (0 : ℝ) * x - a * (z.re * ((e 0 : ℝ) • z).re + z.im * ((e 0 : ℝ) • z).im) = 0 at h
      change (0 : ℝ) < x * x - a * (((e 0 : ℝ) • z).re * ((e 0 : ℝ) • z).re +
        ((e 0 : ℝ) • z).im * ((e 0 : ℝ) • z).im)
      simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul] at h ⊢
      have h1 : (e 0 : ℝ) = 0 := by
        have h2 : (a * (z.re * z.re + z.im * z.im)) * (e 0 : ℝ) = 0 := by linarith
        exact (mul_eq_zero.1 h2).resolve_left (mul_pos ha hz1).ne'
      have hx : x ≠ 0 := by
        rintro rfl
        refine hv ?_
        rw [he, h1, zero_smul]
        rfl
      rw [h1]
      have := mul_self_pos.2 hx
      linarith
  smooth := contMDiff_pullback _ contMDiff_cylinderIncl

/-- The covering of the cylinder by the plane, `(θ, x) ↦ (e^{iθ}, x)`. -/
def cylinderCover (q : ℝ × ℝ) : Circle × ℝ := (Circle.exp q.1, q.2)

theorem contMDiff_cylinderCover :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ cylinderCover :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff

/-- The covering of the cylinder by the plane is a local isometry: the metric of `cylinder a` is
`dx² − a dθ²` in the coordinates `(θ, x)`, that of `plane a`. -/
theorem cylinder_covering (a : ℝ) (ha : 0 < a) (q v w : ℝ × ℝ) :
    (cylinder a ha).val (cylinderCover q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderCover q v)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderCover q w) = (plane a ha).val q v w := by
  set z : ℂ := Complex.exp (q.1 * Complex.I) with hz
  have hz1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h1 : HasFDerivAt (cylinderIncl ∘ cylinderCover) _ q :=
    ((((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).hasFDerivAt (x := q)).mul_const
      Complex.I).cexp).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
  have h2 := mfderiv_comp q (contMDiff_cylinderIncl.mdifferentiable (by simp) (cylinderCover q))
    (contMDiff_cylinderCover.mdifferentiable (by simp) q)
  have h3 : ∀ u : ℝ × ℝ, mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) cylinderIncl (cylinderCover q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderCover q u) =
        (z * ((u.1 : ℂ) * Complex.I), u.2) := by
    intro u
    have h4 := congrArg (fun L ↦ L u) h2
    rw [mfderiv_eq_fderiv, h1.fderiv] at h4
    refine h4.symm.trans ?_
    change (Complex.exp ((q.1 : ℂ) * Complex.I) • Complex.I • (u.1 : ℂ), u.2) = _
    rw [← hz, smul_eq_mul, smul_eq_mul, mul_comm Complex.I]
  change pullbackForm (cylinderForm a) cylinderIncl (cylinderCover q) _ _ = _
  rw [pullbackForm_apply, cylinderForm_apply, h3, h3, plane_val]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  linear_combination (-a * v.1 * w.1) * hz1

/-- The time circle `s ↦ (e^{is}, 0)` is a periodic time-like curve of the cylinder. -/
theorem cylinder_periodic (a : ℝ) (ha : 0 < a) :
    (cylinder a ha).IsPeriodicTimelikeCurve fun s ↦ cylinderCover (s, 0) := by
  have hi : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ ↦ (s, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨(contMDiff_cylinderCover.comp hi).of_le (by simp), ⟨2 * Real.pi, by positivity, fun s ↦ ?_⟩,
    fun s ↦ ?_⟩
  · simp [cylinderCover]
  · have h1 := mfderiv_comp s (contMDiff_cylinderCover.mdifferentiable (by simp) (s, (0 : ℝ)))
      (hi.mdifferentiable (by simp) s)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, (0 : ℝ))) s (1 : ℝ) = ((1 : ℝ), (0 : ℝ)) := by
      have h3 : HasFDerivAt (fun s : ℝ ↦ (s, (0 : ℝ))) _ s :=
        (hasFDerivAt_id (𝕜 := ℝ) s).prodMk (hasFDerivAt_const (0 : ℝ) s)
      rw [mfderiv_eq_fderiv, h3.fderiv]
      rfl
    have h4 : mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (fun s ↦ cylinderCover (s, 0)) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) cylinderCover (s, 0) ((1 : ℝ), (0 : ℝ)) := by
      rw [← h2]
      exact congrArg (fun L ↦ L (1 : ℝ)) h1
    change (cylinder a ha).val _ _ _ < 0
    rw [h4, cylinder_covering, plane_val]
    simpa using ha

/-- The flat cylinder with circular time is not chronological, hence **not stably causal**. -/
theorem cylinder_isStablyCausal_false (a : ℝ) (ha : 0 < a) :
    ¬ (cylinder a ha).IsStablyCausal := by
  exact fun h ↦ h.isChronological ⟨_, cylinder_periodic a ha⟩

/-! ### § 9. The time line: an instance of `IsCausalityOf` -/

/-- The metric `−dt²` of the line `ℝ`. -/
def timeLine : LorentzMetric 𝓘(ℝ, ℝ) ℝ where
  val _ := -(ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  symm _ v w := congrArg Neg.neg (mul_comm (G := ℝ) v w)
  signature _ := by
    refine ⟨(1 : ℝ), ?_, fun v h hv ↦ ?_⟩
    · change -((1 : ℝ) * 1) < 0
      norm_num
    · have h1 : -((1 : ℝ) * (show ℝ from v)) = 0 := h
      exact absurd (show (show ℝ from v) = 0 by linarith) hv
  smooth := contMDiff_const_form _

theorem timeLine_val (t v w : ℝ) : timeLine.val t v w = -(v * w) := rfl

/-- `∂_t` is a time orientation of the time line. -/
theorem timeLine_isTimeOrientation : timeLine.IsTimeOrientation fun _ ↦ (1 : ℝ) := by
  refine ⟨?_, fun x ↦ ?_⟩
  · exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  · change -((1 : ℝ) * 1) < 0
    norm_num

/-- A future causal arc of the time line goes up, and covers the interval between its ends. -/
theorem timeLine_arc {U : Set ℝ} {c : ℝ → ℝ} {y z : ℝ}
    (h : timeLine.IsCausalArc (fun _ ↦ (1 : ℝ)) U c y z) : y < z ∧ Icc y z ⊆ U := by
  have h1 : ContDiffOn ℝ 1 c (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 h.contMDiffOn
  have h2 : StrictMonoOn c (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) h1.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have h3 : -((1 : ℝ) * (show ℝ from mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) c (Icc 0 1) s (1 : ℝ))) < 0 :=
      h.future s (Ioo_subset_Icc_self hs)
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)] at h3
    have h4 : -((1 : ℝ) * fderiv ℝ c s 1) < 0 := h3
    change (0 : ℝ) < fderiv ℝ c s 1
    linarith
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [← h.left, ← h.right]
  exact ⟨h2 h01 h11 one_pos, (intermediate_value_Icc zero_le_one h1.continuousOn).trans
    (image_subset_iff.2 h.mapsTo)⟩

/-- Two points `y < z` with `[y, z] ⊆ U` are joined by a future time-like arc of the time line. -/
theorem timeLine_exists_arc {U : Set ℝ} {y z : ℝ} (h : y < z) (hU : Icc y z ⊆ U) :
    ∃ c, timeLine.IsTimelikeArc (fun _ ↦ (1 : ℝ)) U c y z := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ y + s * (z - y)) (z - y) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).mul_const (z - y)).const_add y
  have hv : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ y + s * (z - y))
      (Icc 0 1) s (1 : ℝ) = z - y := by
    intro s hs
    rw [mfderivWithin_eq_fderivWithin]
    exact ((hd s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos s hs) :)
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, timeLine.IsTimelike (x := y + s * (z - y))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s ↦ y + s * (z - y)) (Icc 0 1) s (1 : ℝ)) := by
    intro s hs
    rw [hv s hs]
    change -((z - y) * (z - y)) < 0
    nlinarith
  refine ⟨fun s ↦ y + s * (z - y), ⟨?_, by simp, by simp, fun s hs ↦ hU ⟨?_, ?_⟩,
    fun s hs ↦ (hT s hs).isCausal, fun s hs ↦ ?_⟩, hT⟩
  · exact contMDiffOn_iff_contDiffOn.2 (by fun_prop)
  · nlinarith [hs.1]
  · nlinarith [hs.2]
  · rw [hv s hs]
    change -((1 : ℝ) * (z - y)) < 0
    linarith

/-- The Causality of `(ℝ, −dt², ∂_t)` is `Causal.timelikeLine`: `IsCausalityOf` has an instance. -/
theorem timeLine_isCausalityOf : timeLine.IsCausalityOf (fun _ ↦ (1 : ℝ)) Causal.timelikeLine := by
  have h1 : ∀ (U : Opens ℝ) (y z : ℝ),
      TransGen (fun a b ↦ ∃ c, timeLine.IsCausalArc (fun _ ↦ (1 : ℝ)) U c a b) y z →
        Causal.timelikeLine.lt U y z := by
    intro U y z h
    induction h with
    | single h => exact timeLine_arc h.choose_spec
    | tail _ h ih => exact Causal.timelikeLine.lt_trans ih (timeLine_arc h.choose_spec)
  refine ⟨fun U y z ↦ ⟨fun h ↦ ⟨Causal.timelikeLine.le_mem_left h, ?_⟩, fun ⟨hy, h⟩ ↦ ?_⟩,
    fun U y z ↦ ⟨fun h ↦ .single (timeLine_exists_arc h.1 h.2), fun h ↦ h1 U y z ?_⟩⟩
  · rcases h.1.eq_or_lt with h2 | h2
    · exact h2 ▸ .refl
    · obtain ⟨c, hc⟩ := timeLine_exists_arc h2 h.2
      exact .single ⟨c, hc.1⟩
  · rcases reflTransGen_iff_eq_or_transGen.1 h with h2 | h2
    · subst h2; exact Causal.timelikeLine.le_refl hy
    · exact Causal.timelikeLine.le_of_lt (h1 U y z h2)
  · exact h.mono fun a b ⟨c, hc⟩ ↦ ⟨c, hc.1⟩

end GX.MetricDomination
