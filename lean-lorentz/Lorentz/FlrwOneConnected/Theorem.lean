import Lorentz.CommonClock

/-!
# FLRW spacetimes are future one-connected: the cases `K = 1` and `K = 0`

Programme target T-loc-flrw-one-connected (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. Source: Sbierski, arXiv 2312.07443, Proposition 3.1,
`references/sbierski/text/sbierski2023c.txt:477–478`, a text extraction. **No label is marked**: the paper has no ledger.

> Let d ≥ 2. Any (d + 1)-dimensional FLRW spacetime as defined in the introduction is future one-connected.

* **`flrw_sphere_isFutureOneConnected`**: `K = 1`: `J × S^n`, `n ≥ 2`, with `-dt² + a(t)² γ`, `γ` the round metric. `J` is any open set of times, `]0, ∞[` in the paper; `a` is any positive continuous function on `J`.
  `sbierski_prop_3_1_sphere`: the same on `]0, ∞[ × S^d`.
* **`flrw_flat_isFutureOneConnected`**: `K = 0`: `J × V`, `V` a real inner product space, with `-dt² + a(t)² |dx|²`; `d = 1`, which the Proposition excludes, included. `sbierski_prop_3_1_flat`: the same on
  `]0, ∞[ × ℝ^d`.
* `WarpedProduct.timelikeHomotopic_of_fst_eq_flat`: over any base `B`, two timelike curves of `(B × V, g_B + r² |dx|²)` with the same ends and the same projection to `B` are timelike homotopic, by convex
  combinations in `V`. (For the fibre `S^n` this is `WarpedProduct.timelikeHomotopic_of_fst_eq`.)
* `dustTime_isFutureOneConnected`: the scale factor `t^{2/3}`, on `]0, ∞[ × S^n`.

## The proof, and the printed one

The paper passes to the conformal metric `-dτ² + g_K` (`:481–488`), parametrises the curves by `τ`, and contracts a curve along geodesics; on the sphere it first perturbs the curve (`:540–543`, `:579`). Here there is no conformal
change, so `a` need not be integrated. The sphere is replaced by a line (`WarpedProduct.isFutureOneConnected_of_line`); `t` is a clock (`TimeOrientation.isFutureOneConnected_of_clock`); at the same `t(s)`, the
condition `a(t)² |x′|² < t′²` is convex in `x′`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `K ∈ {-1, 0, 1}` | `K = 1` and `K = 0` here; `K = -1` is `sbierski_prop_3_1_hyperbolic` (`Lorentz.FlrwHyperbolicModel`) |
| `a : (0, ∞) → (0, ∞)` twice continuously differentiable (`:115–117`) | ⚠ weakened: continuous |
| `a(t) → 0` for `t → 0` | ⚠ weakened: not used |
| with or without particle horizons (`:479–480`) | ✓ no condition on `∫ dt/a` |
| `g_K` in polar normal coordinates (`:84–110`) | the round metric of the unit sphere, induced by the Euclidean space; the Euclidean metric |
| `d ≥ 2` | ✓ carried for `K = 1`; not used for `K = 0` |
| `(0, ∞)` | ⚠ weakened: any open set of times |
| piecewise smooth curves, and homotopies through such curves | ✓ `k = ∞`; besides, for each natural number `k ≠ 0`, curves and homotopies of class C^k |

## SCOPE (disclosed)

* The case `K = -1`, hyperbolic space, is not in this file but in `Lorentz.FlrwHyperbolicModel.OneConnected`.
* That `d ≥ 2` is needed for `K = 1` is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

namespace WarpedProduct

/-! ### A flat fibre, over any base -/

section Flat

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type v} [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) 1 B]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {g : Metric E B} {r : B → ℝ} {hr : Continuous r} {hr0 : ∀ b, 0 < r b} {τ : TimeOrientation g} {m : ℕ∞ω}

/-- The future timelike segments of `g_B + r² |dx|²`. -/
theorem isTimelikeSegment_flat_iff (hm : m ≠ 0) {β : ℝ → B} {x : ℝ → V} {a b : ℝ} (hab : a < b) :
    (warpedTime (riemannianMetricVectorSpace V) hr hr0 τ).IsTimelikeSegment m (fun t ↦ (β t, x t)) a b ↔ τ.IsTimelikeSegment m β a b ∧ ContDiffOn ℝ m x (Icc a b) ∧ ∀ t ∈ Icc a b,
      r (β t) ^ 2 * ‖derivWithin x (Icc a b) t‖ ^ 2 < -g.form (β t) (Metric.velocityOn (E := E) β (Icc a b) t) (Metric.velocityOn (E := E) β (Icc a b) t) := by
  rw [isTimelikeSegment_warped_iff hm hab, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have h1 : ∀ v : V, formAt (riemannianMetricVectorSpace V).inner (x t) v v = ‖v‖ ^ 2 := fun v ↦ real_inner_self_eq_norm_sq v
  rw [← velocityOn_eq_derivWithin]
  exact iff_of_eq (congrArg (fun y : ℝ ↦ r (β t) ^ 2 * y < _) (h1 _))

/-- **Two future-directed timelike curves of `(B × V, g_B + r² |dx|²)` with the same ends and the same projection to `B` are timelike homotopic**, by convex combinations in `V`. -/
theorem timelikeHomotopic_of_fst_eq_flat (hm : m ≠ 0) {c₀ c₁ : ℝ → B × V} (h0 : (warpedTime (riemannianMetricVectorSpace V) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₀)
    (h1 : (warpedTime (riemannianMetricVectorSpace V) hr hr0 τ).IsFutureDirectedCurve m (Icc 0 1) c₁) (ha : c₀ 0 = c₁ 0) (hb : c₀ 1 = c₁ 1)
    (hβ : ∀ s ∈ Icc (0 : ℝ) 1, (c₀ s).1 = (c₁ s).1) : (warpedTime (riemannianMetricVectorSpace V) hr hr0 τ).TimelikeHomotopic m c₀ c₁ := by
  have hc0 := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h0).2.continuousOn hm
  have hc1 := ((TimeOrientation.isFutureDirectedCurve_iff hm).1 h1).2.continuousOn hm
  have hend : ∀ (u s : ℝ), c₀ s = c₁ s → ((c₀ s).1, (1 - u) • (c₀ s).2 + u • (c₁ s).2) = c₀ s := fun u s h ↦ Prod.ext rfl (by dsimp only; rw [← h]; module)
  refine TimeOrientation.timelikeHomotopic_of_segments hm h0 h1 (G := fun u s ↦ ((c₀ s).1, (1 - u) • (c₀ s).2 + u • (c₁ s).2)) ?_ (fun u hu {x y} hxy hsub k0 k1 ↦ ?_)
    (fun u _ ↦ hend u 0 ha) (fun u _ ↦ hend u 1 hb) (fun s _ ↦ Prod.ext rfl (by dsimp only; module)) fun s hs ↦ Prod.ext (hβ s hs) (by dsimp only; module)
  · have e0 : ContinuousOn (fun z : ℝ × ℝ ↦ c₀ z.2) (Icc 0 1 ×ˢ Icc 0 1) := hc0.comp continuousOn_snd fun z hz ↦ hz.2
    have e1 : ContinuousOn (fun z : ℝ × ℝ ↦ c₁ z.2) (Icc 0 1 ×ˢ Icc 0 1) := hc1.comp continuousOn_snd fun z hz ↦ hz.2
    exact (continuous_fst.comp_continuousOn e0).prodMk (((continuousOn_const.sub continuousOn_fst).smul (continuous_snd.comp_continuousOn e0)).add
      (continuousOn_fst.smul (continuous_snd.comp_continuousOn e1)))
  · -- the same `β′`, and `|x′|` is convex
    have k1' : (warpedTime (riemannianMetricVectorSpace V) hr hr0 τ).IsTimelikeSegment m (fun s ↦ ((c₀ s).1, (c₁ s).2)) x y := k1.congr fun s hs ↦ Prod.ext (hβ s (hsub hs)) rfl
    obtain ⟨a1, a2, a3⟩ := (isTimelikeSegment_flat_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ (c₀ s).2) hm hxy).1 k0
    obtain ⟨-, b2, b3⟩ := (isTimelikeSegment_flat_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ (c₁ s).2) hm hxy).1 k1'
    refine (isTimelikeSegment_flat_iff (β := fun s ↦ (c₀ s).1) (x := fun s ↦ (1 - u) • (c₀ s).2 + u • (c₁ s).2) hm hxy).2
      ⟨a1, (contDiffOn_const.smul a2).add (contDiffOn_const.smul b2), fun s hs ↦ ?_⟩
    have hd := (((a2.differentiableOn hm s hs).hasDerivWithinAt.const_smul (1 - u)).add ((b2.differentiableOn hm s hs).hasDerivWithinAt.const_smul u)).derivWithin (uniqueDiffOn_Icc hxy s hs)
    have hd' : derivWithin (fun s ↦ (1 - u) • (c₀ s).2 + u • (c₁ s).2) (Icc x y) s = _ := hd
    rw [hd']
    have c1 := a3 s hs
    have c2 := b3 s hs
    have hr' := pow_pos (hr0 (c₀ s).1) 2
    set p := derivWithin (fun s ↦ (c₀ s).2) (Icc x y) s
    set q := derivWithin (fun s ↦ (c₁ s).2) (Icc x y) s
    have h3 : ‖(1 - u) • p + u • q‖ ≤ max ‖p‖ ‖q‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖p‖ ‖q‖) (sub_nonneg.2 hu.2), mul_le_mul_of_nonneg_left (le_max_right ‖p‖ ‖q‖) hu.1]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hr'.le).trans_lt ?_
    rcases max_choice ‖p‖ ‖q‖ with h | h <;> rw [h]
    exacts [c1, c2]

end Flat

/-! ### FLRW metrics -/

section Flrw

variable {J : Opens ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) {k : ℕ∞}

/-- `t` increases along the future timelike vectors of `-dt² + a² h`, any fibre. -/
theorem flrw_clock {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type*} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F] {n : ℕ∞ω}
    (h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)) : ContMDiff 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) k (fun x : J × F ↦ (x.1 : ℝ)) ∧
      ∀ (x : J × F) (v : TangentSpace 𝓘(ℝ, ℝ × E') x), (flrwTime J h ha ha0).IsFutureTimelike v → (0 : ℝ) < mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun x : J × F ↦ (x.1 : ℝ)) x v := by
  refine ⟨contMDiff_subtype_val.comp contMDiff_fst, fun x v hv ↦ ?_⟩
  have h1 := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := J)).mdifferentiable one_ne_zero x.1).hasMFDerivAt.comp x (hasMFDerivAt_fst (E := ℝ) (E' := E') x)
  have h2 : (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ) (fun x : J × F ↦ (x.1 : ℝ)) x v : ℝ) = (v : ℝ × E').1 :=
    (congrArg (fun L : ℝ × E' →L[ℝ] ℝ ↦ L v) h1.mfderiv).trans (mfderiv_opens_val J x.1 (v : ℝ × E').1)
  rw [h2]
  exact (flrwTime_isFutureTimelike_iff.1 hv).1

/-- **Sbierski 2312.07443, Proposition 3.1, `K = 0`**: `J × V`, `V` a real inner product space, with `-dt² + a(t)² |dx|²` is future one-connected, for every positive continuous `a` on the open set `J` of
times. `V` can have dimension 1, or infinite dimension. -/
theorem flrw_flat_isFutureOneConnected (hk : k ≠ 0) (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : (flrwTime J (riemannianMetricVectorSpace V) ha ha0).IsFutureOneConnected k := by
  obtain ⟨h1, h2⟩ := flrw_clock (k := k) ha ha0 (riemannianMetricVectorSpace V)
  exact TimeOrientation.isFutureOneConnected_of_clock hk h1 h2 fun c₀ c₁ h0 h1 ha hb hf ↦
    timelikeHomotopic_of_fst_eq_flat (by exact_mod_cast hk) h0 h1 ha hb fun s hs ↦ Subtype.ext (hf s hs)

/-- **Sbierski 2312.07443, Proposition 3.1, `K = 1`**: `J × S^n`, `n ≥ 2`, with `-dt² + a(t)² γ`, `γ` the round metric, is future one-connected (Definition 2.7: two future-directed timelike curves with the
same ends are timelike homotopic with fixed ends), for every positive continuous `a` on the open set `J` of times. The sphere is the unit sphere of a Euclidean space `V` of dimension `n + 1`. -/
theorem flrw_sphere_isFutureOneConnected (hk : k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = n + 1)] :
    (flrwTime J (roundMetric V n) ha ha0).IsFutureOneConnected k :=
  isFutureOneConnected_of_line hn (by exact_mod_cast hk) (flrw_flat_isFutureOneConnected ha ha0 hk ℝ)

/-- `dim ℝ^{d+1} = d + 1`. -/
theorem fact_finrank_succ (d : ℕ) : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank_succ

/-- **Proposition 3.1 for `K = 1`, on `(0, ∞) × S^d`**, `d ≥ 2`, with the hypotheses of the introduction that are used: `a : (0, ∞) → (0, ∞)`, continuous. The curves are piecewise smooth. -/
theorem sbierski_prop_3_1_sphere {d : ℕ} (hd : 2 ≤ d) {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) :
    (flrwTime posLine (roundMetric (EuclideanSpace ℝ (Fin (d + 1))) d) (a := a) ha ha0).IsFutureOneConnected ∞ :=
  flrw_sphere_isFutureOneConnected (J := posLine) ha ha0 (k := ⊤) (by simp) hd _

/-- **Proposition 3.1 for `K = 0`, on `(0, ∞) × ℝ^d`**, every `d`; the hypotheses on `a` are those of `sbierski_prop_3_1_sphere`. The curves are piecewise smooth. -/
theorem sbierski_prop_3_1_flat (d : ℕ) {a : ℝ → ℝ} (ha : ContinuousOn a (Ioi 0)) (ha0 : ∀ t ∈ Ioi (0 : ℝ), 0 < a t) :
    (flrwTime posLine (riemannianMetricVectorSpace (EuclideanSpace ℝ (Fin d))) (a := a) ha ha0).IsFutureOneConnected ∞ :=
  flrw_flat_isFutureOneConnected (J := posLine) ha ha0 (k := ⊤) (by simp) _

/-- The scale factor `t^{2/3}`, with particle horizons: `Lorentz.WarpedProduct.dustTime`. -/
theorem dustTime_isFutureOneConnected (hk : k ≠ 0) {n : ℕ} (hn : 2 ≤ n) (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = n + 1)] :
    (dustTime V n).IsFutureOneConnected k := flrw_sphere_isFutureOneConnected _ _ hk hn V

end Flrw

end WarpedProduct

end Lorentz
