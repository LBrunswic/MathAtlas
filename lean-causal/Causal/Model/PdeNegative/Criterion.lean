import Causal.Cone.DominatingConverse
import Causal.Dominating
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equations which are not dominated: the common tools

Target `T-loc-pde-negative-examples` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The
examples are in the other files of this directory, `Causal.Model.PdeNegative.*`.

* `not_determinedByPast_of_nhds`: `not_determinedByPast_of_eventuallyEq` with a hypothesis near `p` only: the points before `p` in one open
  set `N` which contains `p`.
* `exists_opens_lt`: a linear form `l` which is positive on the closed cone at `p` increases strictly along `≤_N`, for an open `N ∋ p`.
* `eq_zero_of_abs_deriv_le`: Grönwall's lemma: `f(a) = 0` and `|f'| ≤ K |f|` between `a` and `b` give `f(b) = 0`, for `b` after or before `a`;
  `eventually_eq_zero_of_abs_deriv_le`: the same near `a`.
* `flat a σ`: the function `s ↦ exp (-1/(σ(s-a)))` where `σ (s - a) > 0`, and `0` elsewhere. It is of class `C^∞`, and is not `0` near `a`.

## Hypothesis checklist

No text. All the hypotheses are in the statements.

## SCOPE (disclosed)

* `exists_opens_lt` is on a normed space of finite dimension, with a linear form; the statement on a manifold is `IncAt.exists_nhds_lt`
  (`Causal.Cone.DominatingConverse`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.PdeNegative

open Set TopologicalSpace Topology Filter Manifold Causality
open scoped ContDiff

universe u v

section Criterion

variable {M : Type u} {B : Type v} [TopologicalSpace M] {C : Causality M} {E : Equation M B} {u : M → B}

/-- **A criterion for « not determined by the past »**, near `p`: another solution, equal to `u` near each point which is before `p` in the
open set `N`, and not equal to `u` near `p`. -/
theorem not_determinedByPast_of_nhds {v : M → B} (hv : E.IsSolution v) {p : M} (N : Opens M) (hpN : p ∈ N)
    (h : ∀ y, C.le N y p → y ≠ p → v =ᶠ[𝓝 y] u) (hp : ¬ v =ᶠ[𝓝 p] u) : ¬ C.DeterminedByPast E u := fun hu => by
  obtain ⟨U, hpU, hUN, hU⟩ := hu p N (N.isOpen.mem_nhds hpN)
  refine hp ?_
  have h1 := hU (fun x : U => v x) (hv.restrict U) fun y hy hne =>
    (h y (C.le_mono hUN hy) hne).mono fun z hz _ => hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU using hz hzU

end Criterion

section Cones

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A linear form which is positive on the closed cone at `p` increases strictly along `≤_N`**, for an open set `N` which contains `p`. -/
theorem exists_opens_lt (P : ConePair V V) {p : V} (l : V →L[ℝ] ℝ)
    (hl : ∀ v : V, v ∈ coneAt P.causal.carrier p → 0 < l v) :
    ∃ N : Opens V, p ∈ N ∧ ∀ x y, P.causality.le N x y → x ≠ y → l x < l y := by
  have hinc : IncAt P.causal (l : V → ℝ) p := fun v hv => by
    have h := hl v hv
    unfold dAt; rw [mfderiv_eq_fderiv, l.fderiv]; exact h
  obtain ⟨N, hN, h⟩ := hinc.exists_nhds_lt l.contDiff.contMDiff.contMDiffAt
  obtain ⟨O, hON, hO, hp⟩ := mem_nhds_iff.1 hN
  exact ⟨⟨O, hO⟩, hp, fun x y hxy => h x y (ConeLe.mono hxy Subset.rfl hON)⟩

end Cones

section Flat

/-- **Grönwall's lemma**: `f(a) = 0` and `|f'| ≤ K |f|` between `a` and `b` give `f(b) = 0`; `b` may be before `a`. -/
theorem eq_zero_of_abs_deriv_le {f f' : ℝ → ℝ} {K a b : ℝ} (hf : ∀ s ∈ uIcc a b, HasDerivAt f (f' s) s)
    (h : ∀ s ∈ uIcc a b, |f' s| ≤ K * |f s|) (ha : f a = 0) : f b = 0 := by
  rcases le_total a b with h0 | h0
  · rw [uIcc_of_le h0] at hf h
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := f') (K := K) (a := a) (b := b)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => (hf t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ha
      (fun t ht => h t ⟨ht.1, ht.2.le⟩) b ⟨h0, le_rfl⟩
  · rw [uIcc_of_ge h0] at hf h
    have key : ∀ t ∈ Icc (-a) (-b), -t ∈ Icc b a := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 : ∀ t ∈ Icc (-a) (-b), HasDerivAt (fun t => f (-t)) (-f' (-t)) t := fun t ht => by
      simpa [Function.comp_def] using (hf _ (key t ht)).scomp t (hasDerivAt_neg t)
    have := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun t => f (-t)) (f' := fun t => -f' (-t)) (K := K)
      (a := -a) (b := -b) (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (by simpa using ha)
      (fun t ht => by simpa using h _ (key t ⟨ht.1, ht.2.le⟩)) (-b) ⟨by linarith, le_rfl⟩
    simpa using this

/-- **Grönwall's lemma near a point**: `f(a) = 0` and `|f'| ≤ K |f|` near `a` give `f = 0` near `a`, on both sides. -/
theorem eventually_eq_zero_of_abs_deriv_le {f f' : ℝ → ℝ} {K a : ℝ} (hf : ∀ᶠ s in 𝓝 a, HasDerivAt f (f' s) s)
    (h : ∀ᶠ s in 𝓝 a, |f' s| ≤ K * |f s|) (ha : f a = 0) : ∀ᶠ s in 𝓝 a, f s = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hf.and h)
  refine Metric.eventually_nhds_iff_ball.2 ⟨r, hr, fun s hs => ?_⟩
  have hsub : uIcc a s ⊆ Metric.ball a r := by
    rw [← segment_eq_uIcc]
    exact (convex_ball a r).segment_subset (Metric.mem_ball_self hr) hs
  exact eq_zero_of_abs_deriv_le (fun t ht => (hb t (hsub ht)).1) (fun t ht => (hb t (hsub ht)).2) ha

/-- The function `exp (-1/(σ(s-a)))` where `σ (s - a) > 0`, and `0` elsewhere. -/
noncomputable def flat (a σ s : ℝ) : ℝ := expNegInvGlue (σ * (s - a))

variable {a σ : ℝ}

theorem flat_contDiff : ContDiff ℝ ∞ (flat a σ) :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem flat_eq_zero_iff {s : ℝ} : flat a σ s = 0 ↔ σ * (s - a) ≤ 0 := expNegInvGlue.zero_iff_nonpos

theorem flat_self : flat a σ a = 0 := flat_eq_zero_iff.2 (by simp)

/-- `flat a σ` is not `0` near `a`. -/
theorem flat_not_eventually_zero (hσ : σ ≠ 0) : ¬ ∀ᶠ s in 𝓝 a, flat a σ s = 0 := fun h => by
  have h1 : Tendsto (fun k : ℝ => a + σ * k) (𝓝[>] 0) (𝓝 a) := by
    have : Tendsto (fun k : ℝ => a + σ * k) (𝓝 0) (𝓝 (a + σ * 0)) := (by fun_prop : Continuous fun k : ℝ => a + σ * k).tendsto 0
    rw [mul_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨k, hk, hk0⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
  have h2 := flat_eq_zero_iff.1 hk
  rw [show σ * (a + σ * k - a) = σ ^ 2 * k by ring] at h2
  exact absurd (mul_pos (by positivity : 0 < σ ^ 2) hk0) (not_lt.2 h2)

/-- Where `σ (s - a) < 0`, `flat a σ` and all its derivatives are `0`. -/
theorem flat_eventuallyEq_zero {s : ℝ} (hs : σ * (s - a) < 0) : flat a σ =ᶠ[𝓝 s] fun _ => 0 := by
  filter_upwards [(by fun_prop : Continuous fun s : ℝ => σ * (s - a)).continuousAt.eventually_lt continuousAt_const hs] with t ht
  exact flat_eq_zero_iff.2 (le_of_lt ht)

end Flat

end Causal.PdeNegative
