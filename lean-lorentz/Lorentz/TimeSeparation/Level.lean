import Lorentz.TimeSeparation.Basic
import Causal.ErsUniqueness

/-!
# The time separation along causal curves, and its level sets

Target T-lor-time-separation. `V` is convex for the geodesics and `τ_q = τ.pastTimeSep V w q`.

* `Metric.IsConvexNormal.lt_of_le_of_lt`: `r ≤_V r' ≪_V q` gives `r ≪_V q`, without finite dimension.
* `Metric.IsConvexNormal.pastTimeSep_lt_of_le`: **`r ≤_V r' ≪_V q` and `r ≠ r'` give `τ_q(r') < τ_q(r)`**.
  `Metric.IsConvexNormal.pastTimeSep_anti`: `r ≤_V r'` gives `τ_q(r') ≤ τ_q(r)`, with no other condition.
* `Metric.IsConvexNormal.strictAntiOn_pastTimeSep_of_isArc`: along a causal arc, `τ_q` decreases strictly in
  the time as long as the arc is in `I⁻_V(q)`; `antitoneOn_pastTimeSep_of_causalCurveOn` for a causal curve
  of ETT.
* `Metric.IsConvexNormal.isAcausalOn_level`: **the level set `{τ_q = c}`, `c > 0`, is acausal in `V`**
  (`Causal.Causality.IsAcausalOn`). `subsingleton_inter_level`: a causal curve of `V` meets it in at most one
  point; `subsingleton_times_level`: a causal arc, at one time at most.
* What the choice of a slice uses (`exists_isMaxOn`, `exists_gt_mem`, `notMem_interior_of_isMaxOn`,
  `mem_closure_of_isMaxOn`, `eq_of_le_of_isMaxOn`): a compact set of `V` that meets `I⁻_V(q)` has a point `r₀` where `τ_q` is maximal,
  `τ_q(r₀) > 0`; it is in the frontier of the compact set, and no other point of it is in `J⁻_V(r₀)`.
* `Metric.IsConvexNormal.exists_level_nonempty`: these level sets exist, near any `q ∈ V`.
* The future forms: `futureTimeSep_lt_of_le`, `isAcausalOn_level_future`.

## Uses in Sbierski, *On the existence of a maximal Cauchy development* (arXiv:1309.7591), Thm 3.6

`papers/sbierski-mghd/legacy/labeled/Maximal_GHD2.tex`, lines 662–702. All are for `τ_q` in the convex `V`.

| use | lemma |
|---|---|
| (GivenByExp), `τ_q(r) = √(-g(exp_q⁻¹ r, exp_q⁻¹ r))` | the definition, `pastTimeSep_of_lt` |
| `τ_q` is the maximal length | `Length.lean`: `isGreatest_length`, for C¹ causal arcs of `V` |
| smooth on `I⁻(q) ∩ W`, continuous on `V` | `contMDiffOn_pastTimeSep`, `continuousOn_pastTimeSep` |
| a maximum `τ₀ > 0` on a compact set | `exists_isMaxOn` |
| it is attained on `∂U` only, by moving a little to the past | `exists_gt_mem`, `notMem_interior_of_isMaxOn` |
| `S = {τ_q = τ₀}` is a smooth hypersurface | `contMDiffOn_pastTimeSep`, `contMDiffOn_succ_pastTimeSep`, `mfderiv_pastTimeSep_ne_zero` |
| its normal is the radial vector, timelike, so `S` is spacelike | `hasMFDerivAt_pastTimeSep`, `isFutureTimelike_gradient`, `pos_of_mfderiv_pastTimeSep_eq_zero` |
| `S ⊆ closure U`, and `r₀ ∈ ∂U` (`A = U`, `P` the open part of `W` where `J⁺(Σ)` is a neighbourhood) | `mem_closure_of_isMaxOn` |
| condition (3.10) again, at the maximum (T-loc-vacuum-slice), which is about `≤_M` | `eq_of_le_of_isMaxOn` for `≤_V`, `TimeOrientation.le_top_iff_le_of_diamond_subset` |
| `I⁻_M(q) ∩ W = I⁻_V(q) ∩ W`, `W` causally convex | `TimeOrientation.lt_top_iff_lt_of_diamond_subset` |
| `S ⊆ J⁻(q)`, as `τ_q > 0` there only | `lt_of_pastTimeSep_pos` |
| `S` is acausal in `V`, and for `≤_M` in `W` (ERS, Step 5, for `g(u₁)`; not said by Sbierski) | `isAcausalOn_level`, `TimeOrientation.le_top_iff_le_of_diamond_subset` |

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³, `M` Hausdorff | ✓ carried |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |
| `V` with `IsConvexNormal g m V w` | ✓ carried, `m ≠ 0` |
| `V` simply connected and the level set closed, for the acausality (O'Neill Ch. 14, Cor. 46, cited by ERS) | ⚠ weakened: not used |

## SCOPE (disclosed)

* The hypersurface is « `τ_q` is C^m near the level, with a timelike differential on it »: no definition of a
  hypersurface is made or used. For a C² metric `m = 1`, and the level sets are of class C^{m+1} = C²
  (`contMDiffOn_succ_pastTimeSep`), which a second fundamental form asks for.
* The acausality is for the metric whose time separation `τ_q` is. ERS's Step 5 also needs it for a second
  metric `g(u₂)`: not here.
* The relations are those of `V`. For a `τ_q` of the whole of `M`, as in Sbierski's paper, one needs moreover
  that `≪_M` and `≪_V` agree on a causally convex `W ⊆ V`, which is
  `TimeOrientation.lt_top_iff_lt_of_diamond_subset`; ERS take `τ_q` in the convex set, as here. That the
  supremum of the lengths over `M` is `τ_q` on `W` is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- **On a causally convex open `W ⊆ V`, `≪_M` and `≪_V` agree.** So `I⁻_M(q) ∩ W` is the set where `τ_q`,
computed in `V`, is positive on `W`. No regularity: a continuous metric, any `V`. -/
theorem TimeOrientation.lt_top_iff_lt_of_diamond_subset {g : Metric E M} (τ : TimeOrientation g)
    {W V : Opens M} (hWV : W ≤ V)
    (hW : ∀ a ∈ W, ∀ b ∈ W, τ.causality.diamond ⊤ a b ⊆ (W : Set M)) {r q : M} (hr : r ∈ W) (hq : q ∈ W) :
    τ.causality.lt ⊤ r q ↔ τ.causality.lt V r q := by
  refine ⟨fun h ↦ ?_, fun h ↦ τ.causality.lt_mono le_top h⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.lt_iff_exists_curveOn ⊤ r q).1 h
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → τ.causality.le ⊤ (c s) (c t) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with rfl | hst
    · exact τ.causality.le_refl trivial
    · exact τ.causality.le_of_lt (hc.rel_of_lt τ.precausality.isRelFamily_lt hs.1 hst ht.2)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h2 := hc.restrict le_rfl le_rfl le_top fun t ht ↦
    hW _ hr _ hq (Causal.Causality.mem_diamond.2 ⟨h1 0 h0 t ht ht.1, h1 t ht 1 h0' ht.2⟩)
  exact τ.causality.lt_mono hWV ((τ.lt_iff_exists_curveOn W _ _).2 ⟨c, h2, rfl, rfl⟩)

/-- **On a causally convex open `W ⊆ V`, `≤_M` and `≤_V` agree.** So the acausality of a level set, and
`J⁻(r₀) ∩ K = {r₀}` at a maximum, pass from `≤_V` to `≤_M` for points of `W`. -/
theorem TimeOrientation.le_top_iff_le_of_diamond_subset {g : Metric E M} (τ : TimeOrientation g)
    {W V : Opens M} (hWV : W ≤ V)
    (hW : ∀ a ∈ W, ∀ b ∈ W, τ.causality.diamond ⊤ a b ⊆ (W : Set M)) {r q : M} (hr : r ∈ W) (hq : q ∈ W) :
    τ.causality.le ⊤ r q ↔ τ.causality.le V r q := by
  refine ⟨fun h ↦ ?_, fun h ↦ τ.causality.le_mono le_top h⟩
  obtain ⟨c, hc, rfl, rfl⟩ := (τ.le_iff_exists_curveOn ⊤ r q).1 h
  have hc' : τ.causality.CausalCurveOn ⊤ c 0 1 := hc
  have h2 := hc.restrict le_rfl le_rfl le_top fun t ht ↦
    hW _ hr _ hq (Causal.Causality.mem_diamond.2
      ⟨hc'.le_of_le le_rfl ht.1 ht.2, hc'.le_of_le ht.1 ht.2 le_rfl⟩)
  exact τ.causality.le_mono hWV ((τ.le_iff_exists_curveOn W _ _).2 ⟨c, h2, rfl, rfl⟩)

namespace Metric

namespace IsConvexNormal

variable {g : Metric E M} {τ : TimeOrientation g} {m : ℕ∞ω} {V : Opens M}
  {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {q r r' : M}
  [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-! ### Monotony -/

/-- `r ≤_V r' ≪_V q` gives `r ≪_V q`, and `τ_q(r') < τ_q(r)` if `r ≠ r'`. -/
theorem lt_and_pastTimeSep_lt_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hle : τ.causality.le V r r') (hlt : τ.causality.lt V r' q) :
    τ.causality.lt V r q ∧ (r' = r ∨ τ.pastTimeSep V w q r' < τ.pastTimeSep V w q r) := by
  have hq : q ∈ V := τ.causality.lt_mem_right hlt
  have hr : r ∈ V := τ.causality.le_mem_left hle
  have hr' : r' ∈ V := τ.causality.le_mem_right hle
  obtain ⟨Φ, h1, h2, -, h4⟩ := h.exists_isNormalNbhd hm hq
  have h5 := h1.toIsExpDiffeo.isFutureTimelike_neg_symm_of_le (τ := τ) hg h2 (y := r') (z := r)
    (by rw [h4 r' hr']; exact (h.lt_iff_past hm hg hq hr').1 hlt) hle
  rw [h4 r hr] at h5
  have h6 : τ.causality.lt V r q := (h.lt_iff_past hm hg hq hr).2 h5.1
  refine ⟨h6, h5.2.imp_right fun h7 ↦ ?_⟩
  rw [radialSq, radialSq, h4 r hr, h4 r' hr'] at h7
  rw [TimeOrientation.pastTimeSep_of_lt h6, TimeOrientation.pastTimeSep_of_lt hlt]
  exact Real.sqrt_lt_sqrt (h.neg_val_pos_of_lt hm hg hlt).le (neg_lt_neg h7)

/-- **`r ≤_V r' ≪_V q` gives `r ≪_V q`.** -/
theorem lt_of_le_of_lt (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hle : τ.causality.le V r r') (hlt : τ.causality.lt V r' q) : τ.causality.lt V r q :=
  (h.lt_and_pastTimeSep_lt_of_le hm hg hle hlt).1

/-- **Strict monotony**: `r ≤_V r' ≪_V q` and `r ≠ r'` give `τ_q(r') < τ_q(r)`. -/
theorem pastTimeSep_lt_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hle : τ.causality.le V r r') (hlt : τ.causality.lt V r' q) (hne : r ≠ r') :
    τ.pastTimeSep V w q r' < τ.pastTimeSep V w q r :=
  (h.lt_and_pastTimeSep_lt_of_le hm hg hle hlt).2.resolve_left hne.symm

/-- **`τ_q` does not increase along `≤_V`**, everywhere. -/
theorem pastTimeSep_anti (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hle : τ.causality.le V r r') : τ.pastTimeSep V w q r' ≤ τ.pastTimeSep V w q r := by
  by_cases hlt : τ.causality.lt V r' q
  · rcases (h.lt_and_pastTimeSep_lt_of_le hm hg hle hlt).2 with h1 | h1
    exacts [by rw [h1], h1.le]
  · rw [TimeOrientation.pastTimeSep_of_not_lt hlt]
    exact TimeOrientation.pastTimeSep_nonneg

/-- The future form of `lt_of_le_of_lt`: `q ≪_V r' ≤_V r` gives `q ≪_V r`. -/
theorem lt_of_lt_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hlt : τ.causality.lt V q r') (hle : τ.causality.le V r' r) : τ.causality.lt V q r :=
  TimeOrientation.reverse_lt_iff.1 (h.lt_of_le_of_lt (τ := τ.reverse) hm hg
    (TimeOrientation.reverse_le_iff.2 hle) (TimeOrientation.reverse_lt_iff.2 hlt))

/-- **The future form**: `q ≪_V r' ≤_V r` and `r ≠ r'` give `τ⁺_q(r') < τ⁺_q(r)`. -/
theorem futureTimeSep_lt_of_le (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hlt : τ.causality.lt V q r') (hle : τ.causality.le V r' r) (hne : r ≠ r') :
    τ.futureTimeSep V w q r' < τ.futureTimeSep V w q r :=
  h.pastTimeSep_lt_of_le (τ := τ.reverse) hm hg (TimeOrientation.reverse_le_iff.2 hle)
    (TimeOrientation.reverse_lt_iff.2 hlt) hne

/-- `τ⁺_q` does not decrease along `≤_V`. -/
theorem futureTimeSep_mono (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hle : τ.causality.le V r' r) : τ.futureTimeSep V w q r' ≤ τ.futureTimeSep V w q r :=
  h.pastTimeSep_anti (τ := τ.reverse) hm hg (TimeOrientation.reverse_le_iff.2 hle)

/-! ### Along curves -/

/-- The derivative of `τ_q` along an arc, in `I⁻_V(q)`. -/
theorem hasDerivWithinAt_pastTimeSep_comp (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {P : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {γ : ℝ → M} {y z : M}
    (hγ : TimeOrientation.IsArc (E := E) P V γ y z) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hlt : τ.causality.lt V (γ t) q) :
    HasDerivWithinAt (fun s ↦ τ.pastTimeSep V w q (γ s))
      (mvfderiv 𝓘(ℝ, E) (τ.pastTimeSep V w q) (γ t) (velocity (E := E) γ t)) (Icc 0 1) t := by
  rw [h.mfderiv_pastTimeSep hm hg hlt]
  exact hasDerivWithinAt_comp_of_isArc hγ ht (h.hasMFDerivAt_pastTimeSep hm hg hlt)

/-- **Along a causal arc `τ_q` decreases strictly**, as long as the arc is in `I⁻_V(q)`. -/
theorem strictAntiOn_pastTimeSep_of_isArc (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) {γ : ℝ → M} {y z : M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ y z) {b : ℝ}
    (hb : b ≤ 1) (hlt : τ.causality.lt V (γ b) q) :
    StrictAntiOn (fun t ↦ τ.pastTimeSep V w q (γ t)) (Icc 0 b) := by
  have hc : τ.causality.CausalCurveOn V γ 0 1 := hγ.causalCurveOn
  have hsub : Icc 0 b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hb
  have h1 : ∀ t ∈ Icc 0 b, τ.causality.lt V (γ t) q := fun t ht ↦
    h.lt_of_le_of_lt hm hg (hc.le_of_le ht.1 ht.2 hb) hlt
  have h2 : ∀ t ∈ Icc 0 b, _ := fun t ht ↦
    h.hasDerivWithinAt_pastTimeSep_comp hm hg hγ (hsub ht) (h1 t ht)
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 b)
    (fun t ht ↦ ((h2 t ht).mono hsub).continuousWithinAt)
    (fun t ht ↦ (h2 t (interior_subset ht)).mono (interior_subset.trans hsub))
    fun t ht ↦ h.mfderiv_pastTimeSep_neg hm hg (h1 t (interior_subset ht))
      (hγ.velocity t (hsub (interior_subset ht)))

/-- Along a causal curve of `V` (`Causal.Causality.CausalCurveOn`), `τ_q` does not increase. -/
theorem antitoneOn_pastTimeSep_of_causalCurveOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w)
    (hg : g.IsCkMetric 2) {γ : ℝ → M} {a b : ℝ} (hγ : τ.causality.CausalCurveOn V γ a b) :
    AntitoneOn (fun t ↦ τ.pastTimeSep V w q (γ t)) (Icc a b) := fun _ hs _ ht hst ↦
  h.pastTimeSep_anti hm hg (hγ.le_of_le hs.1 hst ht.2)

/-! ### Level sets -/

/-- **The level sets `{τ_q = c}`, `c > 0`, are acausal in `V`.** -/
theorem isAcausalOn_level (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (q : M)
    {c : ℝ} (hc : 0 < c) : τ.causality.IsAcausalOn V {r | τ.pastTimeSep V w q r = c} := by
  intro x hx y hy hxy
  by_contra hne
  have h1 := h.pastTimeSep_lt_of_le hm hg hxy
    (TimeOrientation.lt_of_pastTimeSep_pos (hc.trans_eq (Eq.symm hy))) hne
  exact h1.ne (Eq.trans hy (Eq.symm hx))

/-- The level sets of the future time separation are acausal in `V`. -/
theorem isAcausalOn_level_future (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (q : M)
    {c : ℝ} (hc : 0 < c) : τ.causality.IsAcausalOn V {r | τ.futureTimeSep V w q r = c} :=
  fun x hx y hy hxy ↦ (h.isAcausalOn_level (τ := τ.reverse) hm hg q hc y hy x hx
    (TimeOrientation.reverse_le_iff.2 hxy)).symm

/-- **A causal curve of `V` meets a level set in at most one point.** The curve may be constant there. -/
theorem subsingleton_inter_level (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (q : M)
    {c : ℝ} (hc : 0 < c) {γ : ℝ → M} {a b : ℝ} (hγ : τ.causality.CausalCurveOn V γ a b) :
    (γ '' Icc a b ∩ {r | τ.pastTimeSep V w q r = c}).Subsingleton := by
  rintro _ ⟨⟨s, hs, rfl⟩, hs'⟩ _ ⟨⟨t, ht, rfl⟩, ht'⟩
  rcases le_total s t with hst | hst
  · exact h.isAcausalOn_level hm hg q hc _ hs' _ ht' (hγ.le_of_le hs.1 hst ht.2)
  · exact (h.isAcausalOn_level hm hg q hc _ ht' _ hs' (hγ.le_of_le ht.1 hst hs.2)).symm

/-- **A causal arc of `V` meets a level set at one time at most.** -/
theorem subsingleton_times_level (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) (q : M)
    {c : ℝ} (hc : 0 < c) {γ : ℝ → M} {y z : M}
    (hγ : TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ y z) :
    {t ∈ Icc (0 : ℝ) 1 | τ.pastTimeSep V w q (γ t) = c}.Subsingleton := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → τ.pastTimeSep V w q (γ s) = c →
      τ.pastTimeSep V w q (γ t) = c → False := fun s hs t ht hst hs' ht' ↦ by
    have h1 := h.strictAntiOn_pastTimeSep_of_isArc hm hg hγ ht.2
      (TimeOrientation.lt_of_pastTimeSep_pos (hc.trans_eq ht'.symm)) ⟨hs.1, hst.le⟩ ⟨ht.1, le_rfl⟩ hst
    exact h1.ne (ht'.trans hs'.symm)
  rintro s ⟨hs, hs'⟩ t ⟨ht, ht'⟩
  rcases lt_trichotomy s t with hst | hst | hst
  exacts [(key s hs t ht hst hs' ht').elim, hst, (key t ht s hs hst ht' hs').elim]

/-! ### The maximum on a compact set -/

/-- **`τ_q` increases a little to the past**: every open `O ∋ r` of `V`, `r ≪_V q`, has a point `r₁ ≪_O r`
with `τ_q(r) < τ_q(r₁)`. -/
theorem exists_gt_mem (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hrq : τ.causality.lt V r q) {O : Opens M} (hO : O ≤ V) (hr : r ∈ O) :
    ∃ r₁ ∈ O, τ.causality.lt O r₁ r ∧ τ.causality.lt V r₁ q ∧
      τ.pastTimeSep V w q r < τ.pastTimeSep V w q r₁ := by
  obtain ⟨r₁, h1, h2⟩ := τ.causality_chronalPastNeighbours O r hr
  have h3 : τ.causality.lt O r₁ r := h2
  have h4 : τ.causality.lt V r₁ r := τ.causality.lt_mono hO h3
  refine ⟨r₁, h1, h3, τ.causality.lt_trans h4 hrq,
    h.pastTimeSep_lt_of_le hm hg (τ.causality.le_of_lt h4) hrq ?_⟩
  rintro rfl
  have h5 := (h.isFutureTimelike_of_lt hm hg h4).1
  rw [h.self (hO hr)] at h5
  exact h5.isCausalVector.1 rfl

/-- **`τ_q` has a maximum on a compact set of `V`**, and it is positive if the set meets `I⁻_V(q)`. -/
theorem exists_isMaxOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {K : Set M}
    (hK : IsCompact K) (hKV : K ⊆ V) {p : M} (hp : p ∈ K) (hpq : τ.causality.lt V p q) :
    ∃ r₀ ∈ K, IsMaxOn (τ.pastTimeSep V w q) K r₀ ∧ 0 < τ.pastTimeSep V w q r₀ ∧
      τ.causality.lt V r₀ q := by
  obtain ⟨r₀, h1, h2⟩ := hK.exists_isMaxOn ⟨p, hp⟩
    ((h.continuousOn_pastTimeSep (τ := τ) hm hg (τ.causality.lt_mem_right hpq)).mono hKV)
  have h3 : 0 < τ.pastTimeSep V w q r₀ := ((h.pastTimeSep_pos_iff hm hg).2 hpq).trans_le (h2 hp)
  exact ⟨r₀, h1, h2, h3, TimeOrientation.lt_of_pastTimeSep_pos h3⟩

/-- **The maximum of `τ_q` on a set is not in its interior.** -/
theorem notMem_interior_of_isMaxOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {K : Set M} (hmax : IsMaxOn (τ.pastTimeSep V w q) K r) (hrq : τ.causality.lt V r q) :
    r ∉ interior K := fun hr ↦ by
  obtain ⟨r₁, h1, -, -, h2⟩ := h.exists_gt_mem hm hg hrq
    (O := ⟨interior K ∩ V, isOpen_interior.inter V.isOpen⟩) (fun _ hx ↦ hx.2)
    ⟨hr, τ.causality.lt_mem_left hrq⟩
  exact absurd (hmax (interior_subset h1.1)) (not_le.2 h2)

/-- **At a maximum `r` of `τ_q` on `K`, `r` is in the closure of `A`**, if `K` contains the points of an open
`P ∋ r` that are not in `A`. For `A = U`, this gives `r₀ ∈ ∂U` and `{τ_q = τ₀} ∩ P ⊆ closure U`. -/
theorem mem_closure_of_isMaxOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    {K A P : Set M} (hmax : IsMaxOn (τ.pastTimeSep V w q) K r) (hrq : τ.causality.lt V r q)
    (hP : IsOpen P) (hrP : r ∈ P) (hK : Aᶜ ∩ P ⊆ K) : r ∈ closure A := by
  by_contra hn
  refine h.notMem_interior_of_isMaxOn hm hg hmax hrq (mem_interior.2
    ⟨(closure A)ᶜ ∩ P, ?_, isClosed_closure.isOpen_compl.inter hP, hn, hrP⟩)
  exact fun x hx ↦ hK ⟨fun hxA ↦ hx.1 (subset_closure hxA), hx.2⟩

/-- **At a maximum `r₀` of `τ_q` on `K`, `J⁻_V(r₀) ∩ K = {r₀}`** (condition (3.10) of Sbierski's paper, again
at `r₀`). -/
theorem eq_of_le_of_isMaxOn (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2) {K : Set M}
    (hmax : IsMaxOn (τ.pastTimeSep V w q) K r) (hrq : τ.causality.lt V r q) (hr' : r' ∈ K)
    (hle : τ.causality.le V r' r) : r' = r := by
  by_contra hne
  exact absurd (hmax hr') (not_le.2 (h.pastTimeSep_lt_of_le hm hg hle hrq hne))

/-- Every neighbourhood of `q ∈ V` meets a level set `{τ_q = c}`, `c > 0`. -/
theorem exists_level_nonempty (hm : m ≠ 0) (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) (hq : q ∈ V) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ c > 0, (N ∩ {r | τ.pastTimeSep V w q r = c}).Nonempty := by
  set O : Opens M := ⟨interior N ∩ V, isOpen_interior.inter V.isOpen⟩
  have hO : O ≤ V := fun _ hx ↦ hx.2
  obtain ⟨r, h1, h2⟩ := τ.causality_chronalPastNeighbours O q ⟨mem_interior_iff_mem_nhds.2 hN, hq⟩
  have h3 : τ.causality.lt O r q := h2
  exact ⟨_, (h.pastTimeSep_pos_iff (τ := τ) hm hg).2 (τ.causality.lt_mono hO h3), r,
    interior_subset h1.1, rfl⟩

end IsConvexNormal

end Metric

end Lorentz
