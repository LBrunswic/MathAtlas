import Lorentz.ConvexCausality.GloballyHyperbolic

/-!
# The causality of a convex set: Minkowski space, `e^{2x} (-dt² + dx²)`, a curved metric

* `Lorentz.minkowski_convex_facts`: every convex open set `V` of Minkowski space, seen as a spacetime, is
  causal, strongly causal, and `≤_V` is the solid light cone (`Lorentz.minkowski_convex_le_iff`).
* `Lorentz.disc_not_globallyHyperbolic`: **a convex set that is not globally hyperbolic**, the round disc
  `t² + x² < 1` of the Minkowski plane. It has the hypotheses of T-abs-inextensible-nested-local
  (`Metric.IsConvexNormal.nestedLocal_facts`) without global hyperbolicity.
* `Lorentz.rindler_plane_le_iff`: for `e^{2x} (-dt² + dx²)`, whose geodesics
  are not affine, the initial velocity `conformalVel p q` gives back `|Δx| ≤ Δt`, the conformal invariance of
  the light cone. `Lorentz.rindler_plane_facts`: the whole plane is strongly causal with a closed `≤`.
* `Lorentz.curved_exists_globallyHyperbolic`: for the curved metric `e^{2x²} (-dt² + dx²)`, small convex
  globally hyperbolic neighbourhoods of every point.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` finite-dimensional | ✓ carried for Minkowski space `ℝ × F`, for `≤` (push-up) |
| `V` open and convex | ✓ carried, in the sense of vector spaces, for Minkowski space |

## SCOPE (disclosed)

* `e^{2x} (-dt² + dx²)` is flat: it tests geodesics that are not affine, not curvature.
* The curved instance is existential: neither `V` nor `w` is computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **`≤_V` of a convex open set of Minkowski space**, from `Metric.IsConvexNormal.le_iff_nonpos` and
`w x y = y - x`: the solid light cone. -/
theorem minkowski_convex_le_iff {V : Opens (ℝ × F)} (hV : Convex ℝ (V : Set (ℝ × F))) {x y : ℝ × F}
    (hx : x ∈ V) (hy : y ∈ V) :
    (minkowskiTime F).causality.le V x y ↔ ‖y.2 - x.2‖ ≤ y.1 - x.1 := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  rw [(minkowski_isConvexNormal 1 V.isOpen hV).le_iff_nonpos one_ne_zero (minkowski_isCkMetric F 2) hx hy]
  change minkowskiForm F (y - x) (y - x) ≤ 0 ∧ minkowskiForm F (1, 0) (y - x) ≤ 0 ↔ _
  simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm,
    inner_zero_left]
  have h1 := norm_nonneg (y.2 - x.2)
  constructor
  · rintro ⟨h2, h3⟩
    exact abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
  · intro h2
    exact ⟨by nlinarith, by linarith⟩

/-- A convex open set of Minkowski space is a causal and strongly causal spacetime with a closed `≤`. -/
theorem minkowski_convex_facts (V : Opens (ℝ × F)) (hV : Convex ℝ (V : Set (ℝ × F))) :
    ((minkowskiTime F).restrict V).causality.IsCausal ∧
      ((minkowskiTime F).restrict V).causality.StronglyCausal ∧
      IsClosed {p : V × V | ((minkowskiTime F).restrict V).causality.le ⊤ p.1 p.2} := by
  haveI : CompleteSpace F := FiniteDimensional.complete ℝ F
  have h := minkowski_isConvexNormal 1 V.isOpen hV
  have hg := minkowski_isCkMetric F 2
  exact ⟨h.isCausal one_ne_zero hg, h.stronglyCausal one_ne_zero hg, h.isClosed_le one_ne_zero hg⟩

/-- The round disc `t² + x² < 1` of the Minkowski plane. -/
def disc : Opens (ℝ × ℝ) :=
  ⟨{p | p.1 ^ 2 + p.2 ^ 2 < 1}, isOpen_lt (by fun_prop) continuous_const⟩

theorem convex_disc : Convex ℝ (disc : Set (ℝ × ℝ)) := by
  intro p hp q hq a b ha hb hab
  change (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 < 1
  have hp : p.1 ^ 2 + p.2 ^ 2 < 1 := hp
  have hq : q.1 ^ 2 + q.2 ^ 2 < 1 := hq
  have h1 : (a * p.1 + b * q.1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤
      a * (p.1 ^ 2 + p.2 ^ 2) + b * (q.1 ^ 2 + q.2 ^ 2) := by
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (p.1 - q.1)) (sq_nonneg (p.2 - q.2)))]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    linarith
  · nlinarith

/-- **A convex set that is not globally hyperbolic**: the round disc of the Minkowski plane is convex for the
geodesics, so causal and strongly causal, and the diamond from `(-3/5, 3/5)` to `(3/5, 3/5)` is not compact: it
contains `(0, s)` for `3/5 ≤ s < 1`. -/
theorem disc_not_globallyHyperbolic :
    (minkowski ℝ).IsConvexNormal ∞ (disc : Set (ℝ × ℝ)) (fun x y : ℝ × ℝ ↦ (y - x : ℝ × ℝ)) ∧
      ((minkowskiTime ℝ).restrict disc).causality.StronglyCausal ∧
      ¬ ((minkowskiTime ℝ).restrict disc).causality.GloballyHyperbolic := by
  refine ⟨minkowski_isConvexNormal ∞ disc.isOpen convex_disc,
    (minkowski_convex_facts disc convex_disc).2.1, fun h ↦ ?_⟩
  let p : disc := ⟨(-3 / 5, 3 / 5), by change (-3 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 < 1; norm_num⟩
  let q : disc := ⟨(3 / 5, 3 / 5), by change (3 / 5 : ℝ) ^ 2 + (3 / 5) ^ 2 < 1; norm_num⟩
  have hmem : ∀ s : ℝ, ∀ hs : 3 / 5 ≤ s ∧ s < 1, (⟨(0, s), by
      change (0 : ℝ) ^ 2 + s ^ 2 < 1; nlinarith [hs.1, hs.2]⟩ : disc) ∈
        ((minkowskiTime ℝ).restrict disc).causality.diamond ⊤ p q := fun s hs ↦ by
    rw [Causal.Causality.mem_diamond, TimeOrientation.restrict_le_top_iff,
      TimeOrientation.restrict_le_top_iff, minkowski_convex_le_iff convex_disc p.2 (Subtype.mem _),
      minkowski_convex_le_iff convex_disc (Subtype.mem _) q.2]
    change ‖s - 3 / 5‖ ≤ 0 - (-3 / 5) ∧ ‖3 / 5 - s‖ ≤ 3 / 5 - 0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
    constructor <;> constructor <;> linarith [hs.1, hs.2]
  obtain ⟨z, hz, hmax⟩ := (h.2 p q).exists_isMaxOn ⟨_, hmem (3 / 5) (by norm_num)⟩
    (by fun_prop : Continuous fun z : disc ↦ z.1.2).continuousOn
  have h1 : (3 / 5 : ℝ) ≤ z.1.2 := hmax (hmem (3 / 5) (by norm_num))
  have h2 : z.1.2 < 1 := by
    have h3 : z.1.1 ^ 2 + z.1.2 ^ 2 < 1 := z.2
    nlinarith [sq_nonneg z.1.1]
  have h3 : (z.1.2 + 1) / 2 ≤ z.1.2 := hmax (hmem ((z.1.2 + 1) / 2) ⟨by linarith, by linarith⟩)
  linarith

end Minkowski

section Conformal

/-- The time orientation of `e^{2x} (-dt² + dx²)` by `∂_t`. -/
abbrev rindlerTime : TimeOrientation rindlerMetric := conformalTime ℝ Prod.snd continuous_snd

theorem rindler_plane_isConvexNormal (m : ℕ∞ω) :
    rindlerMetric.IsConvexNormal m ((⊤ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) conformalVel :=
  conformalMinkowski_isConvexNormal_univ m

/-- **`≤` for `e^{2x} (-dt² + dx²)`, read off the initial velocities of its geodesics**: `|Δx| ≤ Δt`, as for
the conformal metric `-dt² + dx²`. -/
theorem rindler_plane_le_iff (p q : ℝ × ℝ) :
    rindlerTime.causality.le ⊤ p q ↔ |q.2 - p.2| ≤ q.1 - p.1 := by
  rw [(rindler_plane_isConvexNormal 1).le_iff_nonpos one_ne_zero (rindler_isCkMetric 2) trivial trivial]
  have hE := Real.exp_pos (2 * p.2)
  set A := Real.exp (q.2 + q.1 - (p.2 + p.1)) with hA
  set B := Real.exp (q.2 - q.1 - (p.2 - p.1)) with hB
  have hA0 : 0 < A := Real.exp_pos _
  have hB0 : 0 < B := Real.exp_pos _
  have h1 : rindlerMetric.val p (conformalVel p q) (conformalVel p q) =
      Real.exp (2 * p.2) * ((A - 1) * (B - 1)) := by
    change Real.exp (2 * p.2) * minkowskiForm ℝ (conformalVel p q) (conformalVel p q) = _
    simp only [minkowskiForm_apply, conformalVel, real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs,
      abs_mul_abs_self, ← hA, ← hB]
    ring
  have h2 : rindlerMetric.val p (rindlerTime.field p) (conformalVel p q) =
      Real.exp (2 * p.2) * ((B - A) / 2) := by
    change Real.exp (2 * p.2) * minkowskiForm ℝ (1, 0) (conformalVel p q) = _
    simp only [minkowskiForm_apply, conformalVel, ← hA, ← hB, inner_zero_left]
    ring
  have hN : ∀ r : ℝ, Real.exp (2 * p.2) * r ≤ 0 ↔ r ≤ 0 := fun r ↦
    ⟨fun h ↦ by by_contra hn; push Not at hn; exact absurd (mul_pos hE hn) (not_lt.2 h),
      mul_nonpos_of_nonneg_of_nonpos hE.le⟩
  rw [h1, h2, hN, hN, abs_le]
  have hA1 : 1 ≤ A ↔ 0 ≤ q.2 + q.1 - (p.2 + p.1) := Real.one_le_exp_iff
  have hB1 : B ≤ 1 ↔ q.2 - q.1 - (p.2 - p.1) ≤ 0 := Real.exp_le_one_iff
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : 1 ≤ A := by by_contra hn; push Not at hn; nlinarith
    have h6 : B ≤ 1 := by by_contra hn; push Not at hn; nlinarith
    constructor <;> linarith [hA1.1 h5, hB1.1 h6]
  · rintro ⟨h3, h4⟩
    have h5 := hA1.2 (by linarith)
    have h6 := hB1.2 (by linarith)
    exact ⟨mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith), by linarith⟩

/-- The plane with `e^{2x} (-dt² + dx²)` is causal and strongly causal with a closed `≤`, though its geodesics
are not complete. -/
theorem rindler_plane_facts : (rindlerTime.restrict ⊤).causality.IsCausal ∧
    (rindlerTime.restrict ⊤).causality.StronglyCausal ∧
      IsClosed {z : (⊤ : Opens (ℝ × ℝ)) × (⊤ : Opens (ℝ × ℝ)) |
        (rindlerTime.restrict ⊤).causality.le ⊤ z.1 z.2} := by
  have h := rindler_plane_isConvexNormal 1
  have hg := rindler_isCkMetric 2
  exact ⟨h.isCausal one_ne_zero hg, h.stronglyCausal one_ne_zero hg, h.isClosed_le one_ne_zero hg⟩

/-- **A curved instance**, `e^{2x²} (-dt² + dx²)`: every point has arbitrarily small convex globally
hyperbolic neighbourhoods, with a smooth `w`. -/
theorem curved_exists_globallyHyperbolic (x₀ : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x₀) :
    ∃ V : Opens (ℝ × ℝ), x₀ ∈ V ∧ IsCompact (closure (V : Set (ℝ × ℝ))) ∧
      closure (V : Set (ℝ × ℝ)) ⊆ U ∧ IsConnected (V : Set (ℝ × ℝ)) ∧
      (∃ w, (conformalMinkowski ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)).IsConvexNormal ∞ (V : Set (ℝ × ℝ)) w) ∧
        ((conformalTime ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)).restrict V).causality.GloballyHyperbolic :=
  Metric.exists_isConvexNormal_globallyHyperbolic (m := ⊤) (by simp) (n := ω) (k := ω) le_top le_top
    (conformalMinkowski_isCkMetric _ (by fun_prop)) _ x₀ hU

end Conformal

end Lorentz
