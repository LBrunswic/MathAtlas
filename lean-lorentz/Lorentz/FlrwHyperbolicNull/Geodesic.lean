import Lorentz.FlrwHyperbolicNull.Open
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A null geodesic does not enter the chronological future of its origin; Proposition 3.11

Programme target T-loc-flrw-hyperbolic-null (`programme/roadmap.toml`; layer 3, model `flrw`), part 2. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (Prop 3.11, `:911–915`) Let d ≥ 1 and consider any (d+1)-dimensional FLRW spacetime (M, g) as defined in the introduction with K = −1 and without particle horizons. Consider two points r, s ∈ M with
> r ∈ I⁻(s, M). Then no past directed null geodesic emanating from r intersects a past directed null geodesic emanating from s.

* `HasLocalNullCones.not_lt_self`: for a C² metric, `HasLocalNullCones` excludes `x ≪ x`.
* **`TimeOrientation.IsNullGeodesicOn.not_lt`**: any spacetime with a C² metric, `HasLocalNullCones` and `NullLinesOverlap`: a null geodesic `γ` on `[0, b]` has not `γ(0) ≪ γ(t)`.
* `IsNullGeodesicOn.causalCurveOn`: a null geodesic is a causal curve of ETT.
* `NullLinesOverlap`: two null segments with a common part make one: `minkowskiTime_nullLinesOverlap`, `flrw_hyp_nullLinesOverlap`.
* `flrw_hyp_null_not_lt`, `flrw_hyp_null_not_lt_past`: FLRW, `K = -1`. **`flrw_hyp_prop_3_11`**: the Proposition.

The paper writes the null geodesics in the coordinates `(τ, r, ω)` (3.12). Here the geodesic equation is not solved: near each time a null geodesic is `≤` and not `≪` in a convex set, so not `≪` in the spacetime by
`HasLocalNullCones`, and these facts add up along `[0, b]`.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `J = ]0, ∞[`, `a` of class C² | ✓ C², for the geodesics; ⚠ weakened: any open interval |
| `d ≥ 1` | ⚠ weakened: every finite `d` |
| no particle horizons, `a → 0` | ⚠ weakened: not used |
| past directed null geodesics from `r` and `s` | ✓ `IsNullGeodesicOn` for the reversed time orientation, on `[0, b]` and `[0, c]`, of any length, ends included; a point where two maximal ones meet is at finite parameters |
| `r ∈ I⁻(s, M)` | ✓ `r ≪ s` |

## SCOPE (disclosed)

* That the null geodesics are the curves (3.12) is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-- **Null lines do not turn**: if `x ≤ p ≤ m ≤ q`, `p ≠ m`, neither `x ≪ m` nor `p ≪ q`, then not `x ≪ q`. -/
def NullLinesOverlap {M : Type u} [TopologicalSpace M] (C : Causal.Causality M) : Prop :=
  ∀ x p m q : M, C.le ⊤ x p → C.le ⊤ p m → C.le ⊤ m q → p ≠ m → ¬ C.lt ⊤ x m → ¬ C.lt ⊤ p q → ¬ C.lt ⊤ x q

theorem NullLinesOverlap.dual {M : Type u} [TopologicalSpace M] {C : Causal.Causality M} (h : NullLinesOverlap C) : NullLinesOverlap C.dual :=
  fun x p m q h1 h2 h3 hne h4 h5 ↦ h q m p x h3 h2 h1 hne.symm h5 h4

/-! ### A null geodesic never enters the chronological future of its origin -/

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {g : Metric E M} {τ : TimeOrientation g} {γ : ℝ → M} {b : ℝ}

namespace TimeOrientation

/-- In a convex set: two points of a null geodesic are different, in the relation `≤`, not `≪`. -/
theorem IsNullGeodesicOn.local_facts {m : ℕ∞ω} (hm : m ≠ 0) {W : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} (hW : g.IsConvexNormal m W w) (hg : g.IsCkMetric 2)
    (h : τ.IsNullGeodesicOn γ (Icc 0 b)) {s t : ℝ} (hs : s ∈ Icc 0 b) (ht : t ∈ Icc 0 b) (hst : s < t) (hmem : ∀ r ∈ Icc s t, γ r ∈ W) :
    γ s ≠ γ t ∧ τ.causality.le W (γ s) (γ t) ∧ ¬ τ.causality.lt W (γ s) (γ t) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) b) := uniqueDiffOn_Icc (hs.1.trans_lt (hst.trans_le ht.2))
  have h1 := hW.eq_sub_smul_velocityOn hg h.1 ordConnected_Icc hu hs ht (by rwa [uIcc_of_le hst.le])
  have h2 : τ.IsFutureNull (w (γ s) (γ t)) := by rw [h1]; exact (h.2 s hs).smul (sub_pos.2 hst)
  have hsW := hmem s ⟨le_rfl, hst.le⟩
  have htW := hmem t ⟨hst.le, le_rfl⟩
  refine ⟨fun e ↦ h2.1.1.1 ((hW.eq_zero_iff hsW htW).2 e.symm), (hW.le_iff hm hg hsW htW).2 (.inr h2.1), fun h3 ↦ ?_⟩
  exact absurd ((hW.lt_iff hm hg hsW htW).1 h3).1 (not_lt.2 h2.2.ge)

/-- Every time has a convex neighbourhood of the geodesic there, in a given open set. -/
theorem IsNullGeodesicOn.exists_local (hg : g.IsCkMetric 2) (h : τ.IsNullGeodesicOn γ (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) {N : Set M} (hN : N ∈ 𝓝 (γ t)) :
    ∃ W : Opens M, (W : Set M) ⊆ N ∧ ∃ ε > 0, (∀ s ∈ Icc 0 b, |s - t| < ε → γ s ∈ W) ∧ ∀ s ∈ Icc 0 b, ∀ s' ∈ Icc 0 b, |s - t| < ε → |s' - t| < ε → s < s' →
      γ s ≠ γ s' ∧ τ.causality.le W (γ s) (γ s') ∧ ¬ τ.causality.lt W (γ s) (γ s') := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨W, hWN, htW, -, w, hw⟩ := Metric.exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg hN
  have hc : ContinuousOn γ (Icc 0 b) := by
    rcases (ht.1.trans ht.2).eq_or_lt with h0 | h0
    · rw [← h0, Icc_self]; exact continuousOn_singleton _ _
    · exact (h.1.contMDiffOn (hg.of_le (by norm_num)) (uniqueDiffOn_Icc h0)).continuousOn
  obtain ⟨ε, hε, h1⟩ := _root_.Metric.mem_nhdsWithin_iff.1 (hc t ht (hw.isOpen.mem_nhds htW))
  have h2 : ∀ s ∈ Icc 0 b, |s - t| < ε → γ s ∈ W := fun s hs hst ↦ h1 ⟨by rwa [_root_.Metric.mem_ball, Real.dist_eq], hs⟩
  refine ⟨⟨W, hw.isOpen⟩, hWN, ε, hε, h2, fun s hs s' hs' h3 h4 hss ↦ h.local_facts (W := ⟨W, hw.isOpen⟩) (m := 1) one_ne_zero hw hg hs hs' hss fun r hr ↦ h2 r ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩ ?_⟩
  rw [abs_lt] at h3 h4 ⊢
  exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- A null geodesic is a causal curve of ETT. -/
theorem IsNullGeodesicOn.causalCurveOn (hg : g.IsCkMetric 2) (h : τ.IsNullGeodesicOn γ (Icc 0 b)) : τ.causality.CausalCurveOn ⊤ γ 0 b := by
  refine ⟨fun _ _ ↦ trivial, fun t ht N _ htN ↦ ?_⟩
  obtain ⟨W, hWN, ε, hε, h1, h2⟩ := h.exists_local hg ht (N.isOpen.mem_nhds htN)
  refine ⟨t - ε, t + ε, by linarith, by linarith, fun s hs s' hs' h3 h4 h5 ↦ τ.causality.le_mono hWN ?_⟩
  exact (h2 s hs s' hs' (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩) h4).2.1

/-- For a C² metric `HasLocalNullCones` excludes `x ≪ x`: it would give `x ≪_W x` in a convex set `W`. -/
theorem _root_.Lorentz.HasLocalNullCones.not_lt_self (hloc : HasLocalNullCones τ.causality) (hg : g.IsCkMetric 2) (x : M) : ¬ τ.causality.lt ⊤ x x := fun h ↦ by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨W, -, hxW, -, w, hw⟩ := Metric.exists_isConvexNormal (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg (x₀ := x) Filter.univ_mem
  have hxO : x ∈ (⟨W, hw.isOpen⟩ : Opens M) := hxW
  have h1 := (Metric.IsConvexNormal.lt_iff (V := ⟨W, hw.isOpen⟩) one_ne_zero hw hg hxO hxO).1 (hloc _ x x (τ.causality.le_refl hxO) h)
  rw [hw.self hxW] at h1
  have h2 : g.val x 0 0 < 0 := h1.1
  simp at h2

/-- **A null geodesic does not enter the chronological future of its origin**, in a spacetime with `HasLocalNullCones` and `NullLinesOverlap`: for a C² metric, `γ` null on `[0, b]`, not `γ(0) ≪ γ(t)`. -/
theorem IsNullGeodesicOn.not_lt (hg : g.IsCkMetric 2) (hloc : HasLocalNullCones τ.causality) (hov : NullLinesOverlap τ.causality)
    (h : τ.IsNullGeodesicOn γ (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) : ¬ τ.causality.lt ⊤ (γ 0) (γ t) := by
  have hc := h.causalCurveOn hg
  have hcont : ContinuousOn γ (Icc 0 b) := Causal.CurveOn.continuousOn τ.causality.isRelFamily_le hc
  have key : Icc 0 b ⊆ {t | ¬ τ.causality.lt ⊤ (γ 0) (γ t)} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (hloc.not_lt_self hg _) fun t ⟨ht0, ht⟩ y hy ↦ ?_
    · have := hcont.preimage_isClosed_of_isClosed isClosed_Icc (τ.causality.isOpen_lt_right ⊤ (γ 0)).isClosed_compl
      rwa [inter_comm] at this
    have hy : t < y := hy
    have ht' : t ∈ Icc 0 b := Ico_subset_Icc_self ht
    obtain ⟨W, -, ε, hε, h1, h2⟩ := h.exists_local hg ht' Filter.univ_mem
    -- `q` just after `t`
    set q := min (min y b) (t + ε / 2) with hq
    have hq1 : t < q := lt_min (lt_min hy ht.2) (by linarith)
    have hq2 : q ≤ b := (min_le_left _ _).trans (min_le_right _ _)
    have hq3 : q ≤ y := (min_le_left _ _).trans (min_le_left _ _)
    have hq4 : q ≤ t + ε / 2 := min_le_right _ _
    have hqm : q ∈ Icc 0 b := ⟨ht'.1.trans hq1.le, hq2⟩
    refine ⟨q, ?_, hq1, hq3⟩
    have hnl : ∀ s ∈ Icc 0 b, ∀ s' ∈ Icc 0 b, |s - t| < ε → |s' - t| < ε → s < s' → ¬ τ.causality.lt ⊤ (γ s) (γ s') := fun s hs s' hs' h3 h4 h5 h6 ↦ by
      obtain ⟨-, h7, h8⟩ := h2 s hs s' hs' h3 h4 h5
      exact h8 (hloc _ _ _ h7 h6)
    have hqε : |q - t| < ε := by rw [abs_lt]; constructor <;> linarith
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0
      exact hnl 0 ht' q hqm (by simpa using hε) hqε hq1
    · set p := max 0 (t - ε / 2) with hp
      have hp1 : p < t := max_lt h0 (by linarith)
      have hp2 : t - ε / 2 ≤ p := le_max_right _ _
      have hpm : p ∈ Icc 0 b := ⟨le_max_left _ _, hp1.le.trans ht.2.le⟩
      have hpε : |p - t| < ε := by rw [abs_lt]; constructor <;> linarith
      exact hov (γ 0) (γ p) (γ t) (γ q) (hc.le_of_le le_rfl hpm.1 hpm.2) (hc.le_of_le hpm.1 hp1.le ht'.2) (hc.le_of_le ht'.1 hq1.le hq2)
        (h2 p hpm t ht' hpε (by simpa using hε) hp1).1 ht0 (hnl p hpm q hqm hpε hqε (hp1.trans hq1))
  exact key ht

end TimeOrientation

end General

/-! ### Minkowski space -/

/-- Null vectors with a null sum are parallel: `NullLinesOverlap` for Minkowski space. -/
theorem minkowskiTime_nullLinesOverlap (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : NullLinesOverlap (minkowskiTime F).causality := fun x p m q h1 h2 h3 hne h4 h5 ↦ by
  rw [minkowskiTime_le_iff] at h1 h2 h3
  rw [minkowskiTime_lt_iff, not_lt] at h4 h5 ⊢
  have e1 : m.2 - x.2 = (p.2 - x.2) + (m.2 - p.2) := by abel
  have e2 : q.2 - p.2 = (m.2 - p.2) + (q.2 - m.2) := by abel
  have e3 : q.2 - x.2 = ((p.2 - x.2) + (m.2 - p.2)) + (q.2 - m.2) := by abel
  rw [e1] at h4
  rw [e2] at h5
  have n1 := norm_add_le (p.2 - x.2) (m.2 - p.2)
  have n2 := norm_add_le (m.2 - p.2) (q.2 - m.2)
  have s1 : SameRay ℝ (p.2 - x.2) (m.2 - p.2) := sameRay_iff_norm_add.2 (by linarith)
  have s2 : SameRay ℝ (m.2 - p.2) (q.2 - m.2) := sameRay_iff_norm_add.2 (by linarith)
  have hv : m.2 - p.2 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at h2
    rw [h0, add_zero] at h4
    refine hne (Prod.ext (by linarith) (sub_eq_zero.1 h0).symm)
  have s3 : SameRay ℝ (p.2 - x.2) (q.2 - m.2) := s1.trans s2 fun h ↦ absurd h hv
  have s4 := (s3.add_left s2).norm_add
  rw [e3, s4]
  linarith

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : Opens ℝ} {a : ℝ → ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}
include hJ

theorem flrw_hyp_nullLinesOverlap : NullLinesOverlap (flrwTime J (hypMetric V) ha ha0).causality := fun x p m q ↦ by
  have hinj : p ≠ m → coneMap (V := V) a x.1 p ≠ coneMap a x.1 m := fun hne h ↦
    hne ((coneDiffeo V hJ ha ha0 x.1.2 (m := 0) (by simpa using ha)).injective (Subtype.ext h))
  simp only [flrw_hyp_le_iff_minkowski hJ x.1.2, flrw_hyp_lt_iff_minkowski hJ x.1.2]
  exact fun h1 h2 h3 hne ↦ minkowskiTime_nullLinesOverlap V _ _ _ _ h1 h2 h3 (hinj hne)

variable [FiniteDimensional ℝ V] (haC : ContDiffOn ℝ 2 a J) {b c : ℝ} {γ δ : ℝ → J × V}
include haC

/-- **A null geodesic of an FLRW spacetime with `K = -1` does not enter the chronological future of its origin**, `a` of class C²: there are no null cut points. -/
theorem flrw_hyp_null_not_lt (h : (flrwTime J (hypMetric V) ha ha0).IsNullGeodesicOn γ (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ¬ (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ (γ 0) (γ t) :=
  h.not_lt (flrwMetric_isCkMetric ha ha0 (isCkForm_hypMetric 2) haC) (flrw_hyp_hasLocalNullCones hJ) (flrw_hyp_nullLinesOverlap hJ) ht

/-- The same for the past directed ones. -/
theorem flrw_hyp_null_not_lt_past (h : (flrwTime J (hypMetric V) ha ha0).reverse.IsNullGeodesicOn γ (Icc 0 b)) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ¬ (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ (γ t) (γ 0) := by
  have := h.not_lt (flrwMetric_isCkMetric ha ha0 (isCkForm_hypMetric 2) haC) (by rw [TimeOrientation.reverse_causality]; exact (flrw_hyp_hasLocalNullCones hJ).dual)
    (by rw [TimeOrientation.reverse_causality]; exact (flrw_hyp_nullLinesOverlap hJ).dual) ht
  rwa [TimeOrientation.reverse_causality] at this

/-- **Sbierski 2312.07443, Proposition 3.11**: if `r ≪ s`, no past directed null geodesic from `r` meets one from `s`. -/
theorem flrw_hyp_prop_3_11 {r s : J × V} (hrs : (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ r s)
    (hγ : (flrwTime J (hypMetric V) ha ha0).reverse.IsNullGeodesicOn γ (Icc 0 b)) (h0 : γ 0 = r) (hδ : (flrwTime J (hypMetric V) ha ha0).reverse.IsNullGeodesicOn δ (Icc 0 c)) (h1 : δ 0 = s) :
    Disjoint (γ '' Icc 0 b) (δ '' Icc 0 c) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  have h2 := (hγ.causalCurveOn (flrwMetric_isCkMetric ha ha0 (isCkForm_hypMetric 2) haC)).le_of_le le_rfl ht.1 ht.2
  rw [TimeOrientation.reverse_causality] at h2
  have h2 : (flrwTime J (hypMetric V) ha ha0).causality.le ⊤ (γ t) (γ 0) := h2
  refine flrw_hyp_null_not_lt_past hJ haC hδ hu ?_
  rw [he, h1]
  exact ((Causal.Causality.pushUp_iff.1 (flrw_hyp_pushUp hJ)) ⊤).2 (h0 ▸ h2) hrs

end WarpedProduct

end Lorentz
