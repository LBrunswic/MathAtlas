import Lorentz.C0Curves
import Lorentz.NoUGHDFlat.Product

/-!
# Warped products by their two projections: causal vectors, relations, slices

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`TimeOrientation.IsWarpedProductWith τN τB π p r h`: the manifold `N` is, by `x ↦ (π x, p x)`, the product `B × F` with the metric `g_N = π^* g_B + (r ∘ π)² p^* h` and the time
orientation of `B`. It generalises `IsProductWith` (`Lorentz.NoUGHDFlat.Product`: `F` Euclidean, `r = 1`; `IsProductWith.isWarpedProductWith`), and as there `N` can have any charts.

* **`isFutureCausal_iff`, `isFutureTimelike_iff`**: `v` is future causal iff its projection `a` to `B` is and `r² h(b, b) ≤ -g_B(a, a)`, `b` its component in `F`; future timelike, `<`. In
  particular `a ≠ 0`. In Sbierski 1507.00601, proof of Theorem 4.9 (`InexSchwarzschild2.tex:800`), it reduces `γ̇_u > 0`, `γ̇_v > 0` to the same signs for a future timelike vector of the
  Kruskal plane; that plane is not here.
* **`le_fst`, `lt_fst`**: `x ≤_U y` and `x ≪_U y` in `N` give the same between the projections, in any open `V ⊇ π(U)`. `isPiecewiseTimelike_fst`, `isFutureDirectedCurve_fst`: the projection
  of a piecewise C^n timelike curve is one.
* **Slices.** For `s : B → N` of class C¹ with `π ∘ s = id` and `p ∘ s` constant: `val_slice` (isometric), `isArc_causal_slice_iff`, `isArc_timelike_slice_iff`,
  `isPiecewiseTimelike_slice_iff` (the curves of the slice are those of `B`), `le_slice_iff`, `lt_slice_iff`.
* `isCausal`: `N` is causal when `B` is; `eq_of_le_of_fst_eq`: two related points of one fibre are then equal.
* `TimeOrientation.le_map_of_cones`, `lt_map_of_cones`, `IsPiecewiseTimelike.map_of_cones`: the same for any map whose differential sends future cones into future cones, no isometry.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g_B`, `g_N` | continuous |
| `B`, `N` | C¹; no finite dimension, separation or countability |
| `r` | positive; its continuity is not asked, `g_N` being a metric |

## SCOPE (disclosed)

* Global hyperbolicity is proved for a Euclidean `F` and `r = 1` only (`IsProductWith.globallyHyperbolic`), not here. The estimate of that proof uses the norm of `F`.
* `≤` is the package's, the relation of piecewise C¹ curves (`Lorentz.Curves`). The curves projected and lifted are C¹ arcs and piecewise C^n timelike curves.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u₁ u₂ v v₁ v₂

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E₁ : Type u₁} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {B : Type v₁} [TopologicalSpace B] [ChartedSpace E₁ B] [IsManifold 𝓘(ℝ, E₁) 1 B]
  {E₂ : Type u₂} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {F : Type v₂} [TopologicalSpace F] [ChartedSpace E₂ F]

/-! ### Maps that send future vectors to future vectors -/

namespace TimeOrientation

section Cones

variable {gN : Metric E N} {gB : Metric E₁ B} {τN : TimeOrientation gN} {τB : TimeOrientation gB} {ψ : N → B} {U : Opens N} {V : Opens B} {x y : N}

/-- A C¹ map whose differential sends future causal vectors to future causal ones, and `U` into `V`, sends `≤_U` into `≤_V`. No isometry is asked. -/
theorem le_map_of_cones (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 ψ)
    (hc : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureCausal v → τB.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x v)) (hUV : MapsTo ψ U V)
    (hxy : τN.causality.le U x y) : τB.causality.le V (ψ x) (ψ y) := by
  rcases hxy with ⟨rfl, hx⟩ | hxy
  · exact τB.causality.le_refl (hUV hx)
  · exact Or.inr (hxy.lift ψ fun _ _ ⟨γ, hγ⟩ ↦ ⟨ψ ∘ γ, hγ.map hψ hc hUV⟩)

/-- The same for the future timelike vectors and `≪`. -/
theorem lt_map_of_cones (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 ψ)
    (hc : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureTimelike v → τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x v)) (hUV : MapsTo ψ U V)
    (hxy : τN.causality.lt U x y) : τB.causality.lt V (ψ x) (ψ y) :=
  TransGen.lift ψ (fun _ _ ⟨γ, hγ⟩ ↦ ⟨ψ ∘ γ, hγ.map hψ hc hUV⟩) hxy

variable {n : ℕ∞ω} {c : ℝ → N} {I : Set ℝ} {a b : ℝ}

theorem IsTimelikeSegment.map_of_cones (hn : n ≠ 0) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n ψ)
    (hc : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureTimelike v → τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x v)) (hab : a < b)
    (h : τN.IsTimelikeSegment n c a b) : τB.IsTimelikeSegment n (fun t ↦ ψ (c t)) a b := by
  refine ⟨hψ.comp_contMDiffOn h.1, fun t ht ↦ ?_⟩
  have h1 := ((h.1 t ht).mdifferentiableWithinAt hn).hasMFDerivWithinAt
  have h2 := (hψ.mdifferentiable hn (c t)).hasMFDerivAt.comp_hasMFDerivWithinAt t h1
  have h3 : (Metric.velocityOn (E := E₁) (fun t ↦ ψ (c t)) (Icc a b) t : E₁) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ (c t) (Metric.velocityOn (E := E) c (Icc a b) t) : E₁) := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hab t ht) (h2.congr_mfderiv ?_)
    ext
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ (c t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc a b) t (1 : ℝ)) = (1 : ℝ) • _
    rw [one_smul]
    rfl
  exact (iff_of_eq (congrArg (fun q : E₁ ↦ τB.IsFutureTimelike (x := ψ (c t)) q) h3)).2 (hc _ _ (h.2 t ht))

/-- **The image of a future-directed piecewise C^n timelike curve** by a C^n map whose differential sends future timelike vectors to future timelike ones. -/
theorem IsPiecewiseTimelike.map_of_cones (hn : n ≠ 0) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n ψ)
    (hc : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureTimelike v → τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x v))
    (h : τN.IsPiecewiseTimelike n I c) : τB.IsPiecewiseTimelike n I (fun t ↦ ψ (c t)) :=
  ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.map_of_cones hn hψ hc ha.1.2⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.map_of_cones hn hψ hc ha.1.1⟩⟩

/-- The same for the future-directed timelike curves of Sbierski's Definitions 2.1 and 2.2. -/
theorem IsFutureDirectedCurve.map_of_cones (hn : n ≠ 0) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n ψ)
    (hc : ∀ (x : N) (v : TangentSpace 𝓘(ℝ, E) x), τN.IsFutureTimelike v → τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) ψ x v))
    (h : τN.IsFutureDirectedCurve n I c) : τB.IsFutureDirectedCurve n I (fun t ↦ ψ (c t)) := by
  rw [isFutureDirectedCurve_iff hn] at h ⊢
  exact ⟨h.1, h.2.map_of_cones hn hψ hc⟩

end Cones

/-- In a causal spacetime no chain of causal arcs comes back. -/
theorem not_transGen_causalStep_self {gN : Metric E N} {τN : TimeOrientation gN} (hc : τN.causality.IsCausal) (x : N) :
    ¬ TransGen (τN.CausalStep ⊤) x x := by
  intro hx
  obtain ⟨z, ⟨γ, hγ⟩, hz⟩ := TransGen.head'_iff.1 hx
  have hzx : τN.causality.le ⊤ z x := by
    rcases reflTransGen_iff_eq_or_transGen.1 hz with h | h
    · exact Or.inl ⟨h.symm, trivial⟩
    · exact Or.inr h
  have h1 := hγ.causalCurveOn
  have h2 : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ 1 → τN.causality.le ⊤ (γ s) (γ t) := fun hs hst ht ↦
    h1.rel_of_lt τN.precausality.isRelFamily_le hs hst ht
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, γ t = x := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hγ.source]
    refine (hc (hγ.source ▸ h2 le_rfl h ht.2) ?_).symm
    rcases ht.2.eq_or_lt with h' | h'
    · rwa [h', hγ.target]
    · exact τN.causality.le_trans (hγ.target ▸ h2 ht.1 h' le_rfl) hzx
  have h4 : (velocity (E := E) γ 0 : E) = 0 := by
    have h5 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) 0 (0 : ℝ →L[ℝ] E) :=
      (hasMFDerivWithinAt_const x (Icc (0 : ℝ) 1) 0).congr_of_eventuallyEq (Filter.eventually_of_mem self_mem_nhdsWithin h3) (h3 0 (by simp))
    exact congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) (h5.mfderivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp)).uniqueMDiffWithinAt)
  exact (hγ.velocity 0 (by simp)).1.1 h4

/-! ### Warped products, by their two projections -/

/-- **`N` is the warped product `B × F` with `g_N = π^* g_B + (r ∘ π)² p^* h`**, by `x ↦ (π x, p x)`: a homeomorphism on `B × F`, of class C¹, `h` a field of
positive definite forms on `F` and `r > 0`; and `N` has the time orientation of `B`: its field has no component in `F` and its projection is future-directed.
With `F` Euclidean and `r = 1` this is `IsProductWith` (`IsProductWith.isWarpedProductWith`). -/
structure IsWarpedProductWith {gN : Metric E N} {gB : Metric E₁ B} (τN : TimeOrientation gN) (τB : TimeOrientation gB) (π : N → B) (p : N → F) (r : B → ℝ)
    (h : ∀ q : F, TangentSpace 𝓘(ℝ, E₂) q →L[ℝ] TangentSpace 𝓘(ℝ, E₂) q →L[ℝ] ℝ) : Prop where
  isHomeomorph : IsHomeomorph fun x ↦ (π x, p x)
  contMDiff_fst : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 π
  contMDiff_snd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₂) 1 p
  radius_pos : ∀ b, 0 < r b
  pos : ∀ (q : F) (w : TangentSpace 𝓘(ℝ, E₂) q), w ≠ 0 → 0 < h q w w
  val_eq : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x), gN.val x v w =
    gB.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x w) +
      r (π x) ^ 2 * h (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x w)
  field_snd : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x (τN.field x) = 0
  field_fst : ∀ x, gB.val (π x) (τB.field (π x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x (τN.field x)) < 0

/-- The product with a Euclidean space of `Lorentz.NoUGHDFlat.Product` is a warped product, `r = 1`. -/
theorem IsProductWith.isWarpedProductWith {K : Type u₂} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {gN : Metric E N} {gB : Metric E₁ B}
    {τN : TimeOrientation gN} {τB : TimeOrientation gB} {π : N → B} {f : N → K} (h : τN.IsProductWith τB π f) :
    τN.IsWarpedProductWith τB π f (fun _ ↦ 1) (fun _ : K ↦ innerForm K) where
  isHomeomorph := h.isHomeomorph
  contMDiff_fst := h.contMDiff_fst
  contMDiff_snd := h.contMDiff_snd
  radius_pos _ := one_pos
  pos _ w hw := (real_inner_self_pos (F := K) (x := w)).2 hw
  val_eq x v w := by
    rw [h.val_eq, one_pow, one_mul]
    rfl
  field_snd := h.field_snd
  field_fst := h.field_fst

namespace IsWarpedProductWith

variable {gN : Metric E N} {gB : Metric E₁ B} {τN : TimeOrientation gN} {τB : TimeOrientation gB} {π : N → B} {p : N → F} {r : B → ℝ}
  {h : ∀ q : F, TangentSpace 𝓘(ℝ, E₂) q →L[ℝ] TangentSpace 𝓘(ℝ, E₂) q →L[ℝ] ℝ} (H : τN.IsWarpedProductWith τB π p r h)
include H

theorem fibre_nonneg {x : N} (v : TangentSpace 𝓘(ℝ, E) x) :
    0 ≤ r (π x) ^ 2 * h (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) := by
  refine mul_nonneg (sq_nonneg _) ?_
  by_cases hw : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v = 0
  · rw [hw, map_zero]
  · exact (H.pos _ _ hw).le

/-- `g_N(T_N, v) = g_B(dπ T_N, dπ v)`. -/
theorem val_field {x : N} (v : TangentSpace 𝓘(ℝ, E) x) : gN.val x (τN.field x) v =
    gB.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x (τN.field x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) := by
  rw [H.val_eq, H.field_snd, map_zero, _root_.zero_apply, mul_zero, add_zero]

/-- The projection of the orienting field is timelike. -/
theorem isFutureTimelike_field_fst (x : N) : τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x (τN.field x)) :=
  ⟨(H.val_field (τN.field x)).symm.trans_lt (τN.timelike x), H.field_fst x⟩

/-- For a vector with causal projection, the two orienting fields read the same direction of time. -/
theorem val_field_neg_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} (hv : gB.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v)) :
    gN.val x (τN.field x) v < 0 ↔ gB.val (π x) (τB.field (π x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) < 0 := by
  rw [H.val_field]
  have h1 := (H.isFutureTimelike_field_fst x).1
  exact ⟨fun h2 ↦ gB.val_neg_of_val_neg h1 (τB.timelike (π x)) (by rw [gB.symm]; exact H.field_fst x) hv h2,
    fun h2 ↦ gB.val_neg_of_val_neg (τB.timelike (π x)) h1 (H.field_fst x) hv h2⟩

/-- **The future causal vectors of a warped product**: `v` is future causal if and only if its projection `a` to `B` is and its component `b` in `F` has
`r² h(b, b) ≤ -g_B(a, a)`. -/
theorem isFutureCausal_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} : τN.IsFutureCausal v ↔ τB.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) ∧
    r (π x) ^ 2 * h (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) ≤
      -gB.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) := by
  have h1 := H.val_eq x v v
  have h2 := H.fibre_nonneg v
  constructor
  · rintro ⟨⟨hv0, hvv⟩, hTv⟩
    have h3 : gB.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) := by
      refine ⟨fun h0 ↦ ?_, by linarith⟩
      rw [H.val_field, h0, map_zero] at hTv
      exact lt_irrefl _ hTv
    exact ⟨⟨h3, (H.val_field_neg_iff h3).1 hTv⟩, by linarith⟩
  · rintro ⟨h3, h4⟩
    refine ⟨⟨fun h0 ↦ h3.1.1 (by rw [h0, map_zero]), by linarith⟩, (H.val_field_neg_iff h3.1).2 h3.2⟩

/-- **The future timelike vectors of a warped product**: `r² h(b, b) < -g_B(a, a)`. -/
theorem isFutureTimelike_iff {x : N} {v : TangentSpace 𝓘(ℝ, E) x} : τN.IsFutureTimelike v ↔ τB.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) ∧
    r (π x) ^ 2 * h (p x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p x v) <
      -gB.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π x v) := by
  have h1 := H.val_eq x v v
  have h2 := H.fibre_nonneg v
  constructor
  · rintro h
    have h3 := (H.isFutureCausal_iff.1 h.isFutureCausal).1
    have h4 : gN.val x v v < 0 := h.1
    exact ⟨⟨show gB.val (π x) _ _ < 0 by linarith, h3.2⟩, by linarith⟩
  · rintro ⟨h3, h4⟩
    exact ⟨show gN.val x v v < 0 by linarith, (H.val_field_neg_iff h3.isFutureCausal.1).2 h3.2⟩

/-! #### The relations -/

/-- **`x ≤_U y` in the warped product gives `π x ≤_V π y` in `B`**, `V ⊇ π(U)`. -/
theorem le_fst {U : Opens N} {V : Opens B} (hUV : MapsTo π U V) {x y : N} (hxy : τN.causality.le U x y) : τB.causality.le V (π x) (π y) :=
  le_map_of_cones H.contMDiff_fst (fun _ _ hv ↦ (H.isFutureCausal_iff.1 hv).1) hUV hxy

/-- **`x ≪_U y` in the warped product gives `π x ≪_V π y` in `B`**, `V ⊇ π(U)`. -/
theorem lt_fst {U : Opens N} {V : Opens B} (hUV : MapsTo π U V) {x y : N} (hxy : τN.causality.lt U x y) : τB.causality.lt V (π x) (π y) :=
  lt_map_of_cones H.contMDiff_fst (fun _ _ hv ↦ (H.isFutureTimelike_iff.1 hv).1) hUV hxy

/-- **The projection to `B` of a future-directed timelike curve is one**, for the piecewise C^n curves; `π` is of class C^n. -/
theorem isPiecewiseTimelike_fst {n : ℕ∞ω} (hn : n ≠ 0) (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n π) {I : Set ℝ} {c : ℝ → N} (hc : τN.IsPiecewiseTimelike n I c) :
    τB.IsPiecewiseTimelike n I (fun t ↦ π (c t)) :=
  hc.map_of_cones hn hπ fun _ _ hv ↦ (H.isFutureTimelike_iff.1 hv).1

/-- The same for Sbierski's curves. -/
theorem isFutureDirectedCurve_fst {n : ℕ∞ω} (hn : n ≠ 0) (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n π) {I : Set ℝ} {c : ℝ → N} (hc : τN.IsFutureDirectedCurve n I c) :
    τB.IsFutureDirectedCurve n I (fun t ↦ π (c t)) :=
  hc.map_of_cones hn hπ fun _ _ hv ↦ (H.isFutureTimelike_iff.1 hv).1

/-- **Over a causal base, two causally related points of one fibre are equal.** -/
theorem eq_of_le_of_fst_eq (hc : τB.causality.IsCausal) {U : Opens N} {x y : N} (hxy : τN.causality.le U x y) (hπ : π x = π y) : x = y := by
  rcases hxy with ⟨hxy, -⟩ | h1
  · exact hxy
  · have h2 : TransGen (τB.CausalStep ⊤) (π x) (π y) := h1.lift π fun _ _ ⟨γ, hγ⟩ ↦
      ⟨π ∘ γ, hγ.map H.contMDiff_fst (W := ⊤) (fun _ _ hv ↦ (H.isFutureCausal_iff.1 hv).1) fun _ _ ↦ trivial⟩
    exact absurd (hπ ▸ h2) (not_transGen_causalStep_self hc _)

/-- **A warped product over a causal base is causal.** -/
theorem isCausal (hc : τB.causality.IsCausal) : τN.causality.IsCausal := fun _ _ h1 h2 ↦
  H.eq_of_le_of_fst_eq hc h1 (hc (H.le_fst (V := ⊤) (fun _ _ ↦ trivial) h1) (H.le_fst (V := ⊤) (fun _ _ ↦ trivial) h2))

/-! #### The slices `B × {q}` -/

section Slice

variable {s : B → N} {q : F} (hs : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) 1 s) (h1 : ∀ b, π (s b) = b) (h2 : ∀ b, p (s b) = q)
include hs h1 h2

omit H [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E₁) 1 B] in
theorem mfderiv_slice (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) 1 π) (hp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₂) 1 p) (b : B) (v : E₁) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) : E₁) = v ∧
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) : E₂) = 0 := by
  have a1 := mfderiv_comp b (hπ.mdifferentiable one_ne_zero (s b)) (hs.mdifferentiable one_ne_zero b)
  have a2 := mfderiv_comp b (hp.mdifferentiable one_ne_zero (s b)) (hs.mdifferentiable one_ne_zero b)
  rw [show π ∘ s = id from funext h1, mfderiv_id] at a1
  rw [show p ∘ s = fun _ ↦ q from funext h2, mfderiv_const] at a2
  exact ⟨(congrArg (fun L : E₁ →L[ℝ] E₁ ↦ L v) a1).symm, (congrArg (fun L : E₁ →L[ℝ] E₂ ↦ L v) a2).symm⟩

/-- **The slice is isometric**: `g_N(ds v, ds w) = g_B(v, w)`. -/
theorem val_slice (b : B) (v w : TangentSpace 𝓘(ℝ, E₁) b) :
    gN.val (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b w) = gB.val b v w := by
  have a1 := mfderiv_slice hs h1 h2 H.contMDiff_fst H.contMDiff_snd b
  rw [H.val_eq]
  have e1 : ∀ (b' : B) (_ : b' = b) (v' w' : E₁), v' = v → w' = w → gB.val b' v' w' = gB.val b v w := by
    rintro b' rfl v' w' rfl rfl; rfl
  have e2 : h (p (s b)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v)) = 0 := by
    rw [show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₂) p (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) = 0 from (a1 v).2, map_zero]
  rw [e1 _ (h1 b) _ _ (a1 v).1 (a1 w).1, e2, _root_.zero_apply, mul_zero, add_zero]

/-- The differential of the slice sends the future causal vectors of `B`, and these only, to future causal ones. -/
theorem isFutureCausal_slice_iff {b : B} {v : TangentSpace 𝓘(ℝ, E₁) b} :
    τN.IsFutureCausal (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) ↔ τB.IsFutureCausal v := by
  have a1 := mfderiv_slice hs h1 h2 H.contMDiff_fst H.contMDiff_snd b
  have e0 : ∀ (b' : B) (_ : b' = b) (v' : E₁), v' = v → (τB.IsFutureCausal (x := b') v' ↔ τB.IsFutureCausal v) := by
    rintro b' rfl v' rfl; rfl
  have e1 := e0 _ (h1 b) _ (a1 v).1
  refine ⟨fun h3 ↦ e1.1 (H.isFutureCausal_iff.1 h3).1, fun h3 ↦ ?_⟩
  have h4 : gB.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E₁) π (s b) (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v)) := (e1.2 h3).1
  refine ⟨⟨fun h0 ↦ h4.1 (by rw [h0, map_zero]), ?_⟩, (H.val_field_neg_iff h4).2 (e1.2 h3).2⟩
  rw [H.val_slice hs h1 h2]
  exact h3.1.2

/-- The same for the future timelike vectors. -/
theorem isFutureTimelike_slice_iff {b : B} {v : TangentSpace 𝓘(ℝ, E₁) b} :
    τN.IsFutureTimelike (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) ↔ τB.IsFutureTimelike v := by
  have h3 : gN.IsTimelike (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E) s b v) ↔ gB.IsTimelike v := by
    unfold Metric.IsTimelike
    rw [H.val_slice hs h1 h2]
  constructor
  · exact fun h4 ↦ ⟨h3.1 h4.1, ((H.isFutureCausal_slice_iff hs h1 h2).1 h4.isFutureCausal).2⟩
  · exact fun h4 ↦ ⟨h3.2 h4.1, ((H.isFutureCausal_slice_iff hs h1 h2).2 h4.isFutureCausal).2⟩

variable {U : Opens N} {V : Opens B} (hVU : MapsTo s V U)
include hVU

/-- `≤_V` of `B` lifts to the slice. -/
theorem le_slice {a b : B} (hab : τB.causality.le V a b) : τN.causality.le U (s a) (s b) :=
  le_map_of_cones hs (fun _ _ hv ↦ (H.isFutureCausal_slice_iff hs h1 h2).2 hv) hVU hab

/-- `≪_V` of `B` lifts to the slice. -/
theorem lt_slice {a b : B} (hab : τB.causality.lt V a b) : τN.causality.lt U (s a) (s b) :=
  lt_map_of_cones hs (fun _ _ hv ↦ (H.isFutureTimelike_slice_iff hs h1 h2).2 hv) hVU hab

variable (hUV : MapsTo π U V)
include hUV

/-- **The relation `≤` between points of one slice is that of `B`.** -/
theorem le_slice_iff {a b : B} : τN.causality.le U (s a) (s b) ↔ τB.causality.le V a b :=
  ⟨fun h3 ↦ by simpa only [h1] using H.le_fst hUV h3, H.le_slice hs h1 h2 hVU⟩

/-- **The relation `≪` between points of one slice is that of `B`.** -/
theorem lt_slice_iff {a b : B} : τN.causality.lt U (s a) (s b) ↔ τB.causality.lt V a b :=
  ⟨fun h3 ↦ by simpa only [h1] using H.lt_fst hUV h3, H.lt_slice hs h1 h2 hVU⟩

/-- **The future causal arcs of a slice are those of `B`.** -/
theorem isArc_causal_slice_iff {γ : ℝ → B} {a b : B} :
    IsArc (fun v ↦ τN.IsFutureCausal v) U (s ∘ γ) (s a) (s b) ↔ IsArc (fun v ↦ τB.IsFutureCausal v) V γ a b := by
  refine ⟨fun h3 ↦ ?_, fun h3 ↦ h3.map hs (fun _ _ hv ↦ (H.isFutureCausal_slice_iff hs h1 h2).2 hv) hVU⟩
  have h4 := h3.map H.contMDiff_fst (Q := fun v ↦ τB.IsFutureCausal v) (fun _ _ hv ↦ (H.isFutureCausal_iff.1 hv).1) hUV
  rwa [← Function.comp_assoc, show π ∘ s = id from funext h1, Function.id_comp, h1, h1] at h4

/-- **The future timelike arcs of a slice are those of `B`.** -/
theorem isArc_timelike_slice_iff {γ : ℝ → B} {a b : B} :
    IsArc (fun v ↦ τN.IsFutureTimelike v) U (s ∘ γ) (s a) (s b) ↔ IsArc (fun v ↦ τB.IsFutureTimelike v) V γ a b := by
  refine ⟨fun h3 ↦ ?_, fun h3 ↦ h3.map hs (fun _ _ hv ↦ (H.isFutureTimelike_slice_iff hs h1 h2).2 hv) hVU⟩
  have h4 := h3.map H.contMDiff_fst (Q := fun v ↦ τB.IsFutureTimelike v) (fun _ _ hv ↦ (H.isFutureTimelike_iff.1 hv).1) hUV
  rwa [← Function.comp_assoc, show π ∘ s = id from funext h1, Function.id_comp, h1, h1] at h4

omit hs hVU hUV in
/-- **The piecewise C^n timelike curves of a slice are those of `B`**; `s` and `π` are of class C^n. -/
theorem isPiecewiseTimelike_slice_iff {n : ℕ∞ω} (hn : n ≠ 0) (hsn : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) n s) (hπ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E₁) n π)
    {I : Set ℝ} {γ : ℝ → B} : τN.IsPiecewiseTimelike n I (fun t ↦ s (γ t)) ↔ τB.IsPiecewiseTimelike n I γ := by
  have hs : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) 1 s := hsn.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)
  refine ⟨fun h3 ↦ ?_, fun h3 ↦ h3.map_of_cones hn hsn fun _ _ hv ↦ (H.isFutureTimelike_slice_iff hs h1 h2).2 hv⟩
  simpa only [h1] using H.isPiecewiseTimelike_fst hn hπ h3

end Slice

end IsWarpedProductWith
end TimeOrientation
end Lorentz
