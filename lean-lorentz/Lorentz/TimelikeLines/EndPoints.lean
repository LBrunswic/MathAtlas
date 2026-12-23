import Lorentz.TimelikeLines.IntegralCurves
import Lorentz.ConvexCausality.Relations

/-!
# An inextensible causal curve of a C² metric has no end point

Target T-loc-quasilinear-timelike-lines (`programme/roadmap.toml`; layer 3). No label. `k` is a C² metric
on an open `W` of a finite-dimensional space, read in the ambient space
(`TimeOrientation.ambientCausality`), and the curves are the continuous causal curves of ETT.

* `TimeOrientation.ambient_isCausalFutureEnd`: the limit `y ∈ W` of a causal curve is its causal end point:
  `≤` is closed in a convex neighbourhood of `y`.
* `TimeOrientation.not_isFutureEnd_of_inextensible`, `not_isPastEnd_of_inextensible`: an inextensible curve has
  no end point in `W`, if `≤_W` is antisymmetric and some C¹ field is future causal on `W`.

* `TimeOrientation.inextensibleNestedOn_of_curveNestedOn`: so `InextensibleNestedOn` follows from
  `CurveNestedOn` for such a metric (compare target T-loc-quasilinear-inextensible).

Used for the instance of ERS Lemma 4.70 with Cauchy surfaces in ETT's sense.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metric | of class C², on an open `W` of a finite-dimensional space |
| the spacetime `(W, k)` causal | ✓ as `≤_W` antisymmetric; not asked in `ambient_isCausalFutureEnd` |
| a future causal field | C¹ on `W`; not asked in `ambient_isCausalFutureEnd` |
| second countable, connected, globally hyperbolic | not used |

## SCOPE (disclosed)

* The field is there to leave `y` along a causal curve. The orienting field is only continuous.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace TimeOrientation

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {W : Opens E} {k : Metric E W} {σ : TimeOrientation k} {I : Set ℝ} {c : ℝ → E} {y : E} {T : E → E}

/-- **The limit of a causal curve of a C² metric is its causal end point.** -/
theorem ambient_isCausalFutureEnd (hk : k.IsCkMetric 2) (hc : σ.ambientCausality.CausalCurveIn W I c)
    (hy : y ∈ W) (hend : IsFutureEnd I c y) : σ.ambientCausality.IsCausalFutureEnd W I c y := by
  intro N hN hyN
  have hsc : Continuous (Subtype.val : W → E) := continuous_subtype_val
  obtain ⟨V, hyV, hVN, -, -, -, hcl, -⟩ := Metric.exists_nestedLocal_nhds hk σ (⟨y, hy⟩ : W)
    (U := Subtype.val ⁻¹' (N : Set E)) (hsc.continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds hyN))
  set V' : Opens E := Causal.imageOpens V with hV'
  have hV'N : V' ≤ N := by rintro _ ⟨x, hx, rfl⟩; exact hVN hx
  have hV'W : V' ≤ W := hV'N.trans hN
  have hpre : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) V' = V := by
    ext x
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ Subtype.ext hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hyV' : y ∈ V' := ⟨⟨y, hy⟩, hyV, rfl⟩
  obtain ⟨t₁, ht₁, h1⟩ := hend _ (V'.isOpen.mem_nhds hyV')
  have hVmem : ∀ z (hz : z ∈ V'), (⟨z, hV'W hz⟩ : W) ∈ V := by
    rintro _ ⟨x, hx, rfl⟩; exact hx
  have hiff : ∀ (a b : E) (ha : a ∈ V') (hb : b ∈ V'), σ.ambientCausality.le V' a b ↔
      (σ.restrict V).causality.le ⊤ ⟨⟨a, hV'W ha⟩, hVmem a ha⟩ ⟨⟨b, hV'W hb⟩, hVmem b hb⟩ := fun a b ha hb ↦ by
    rw [σ.restrict_le_top_iff]
    have := σ.ambientCausality_le_iff hV'W ⟨a, hV'W ha⟩ ⟨b, hV'W hb⟩
    rwa [hpre] at this
  refine ⟨t₁, ht₁, fun s hs hts ↦ ?_⟩
  have hsV := h1 s hs hts
  refine σ.ambientCausality.le_mono hV'N ((hiff _ _ hsV hyV').2 ?_)
  have hcl' := hcl ⟨⟨c s, hV'W hsV⟩, hVmem _ hsV⟩
  have hmem : (⟨⟨y, hy⟩, hyV⟩ : V) ∈
      (σ.restrict V).causality.Jplus ⊤ {⟨⟨c s, hV'W hsV⟩, hVmem _ hsV⟩} := by
    rw [← hcl'.closure_eq, mem_closure_iff_nhds]
    intro O hO
    obtain ⟨O₁, hO₁, h2⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    obtain ⟨O₂, hO₂, h3⟩ := mem_nhds_subtype _ _ _ |>.1 hO₁
    obtain ⟨t, ht, h4⟩ := hend O₂ hO₂
    have h5 : max s t ∈ I := by rcases max_choice s t with h | h <;> rw [h] <;> assumption
    have h6 := h1 _ h5 (hts.trans (le_max_left _ _))
    refine ⟨⟨⟨c (max s t), hV'W h6⟩, hVmem _ h6⟩, h2 (h3 (h4 _ h5 (le_max_right _ _))), _, rfl, ?_⟩
    refine (hiff _ _ hsV h6).1 (Causal.Causality.CausalCurveOn.le_of_le (Causal.CurveOn.restrict
      (hc.curve s hs _ h5) le_rfl le_rfl hV'W fun r hr ↦ ?_) le_rfl (le_max_left _ _) le_rfl)
    exact h1 r (hc.ordConnected.out hs h5 hr) (hts.trans hr.1)
  obtain ⟨x, hx, h2⟩ := hmem
  rw [mem_singleton_iff] at hx
  subst hx
  exact h2

/-- **An inextensible causal curve of a C² metric has no future end point in `W`**, if `≤_W` is antisymmetric and some
C¹ field is future causal on `W`. -/
theorem not_isFutureEnd_of_inextensible (hk : k.IsCkMetric 2) (hT : ContDiffOn ℝ 1 T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E))
    (hcaus : ∀ ⦃x y : E⦄, σ.ambientCausality.le W x y → σ.ambientCausality.le W y x → x = y)
    (hc : σ.ambientCausality.Inextensible W I c) (hy : y ∈ W) : ¬ IsFutureEnd I c y := fun hend ↦ by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨e, he, he0, he1⟩ := exists_curve_fieldLines hT hy (hF ⟨y, hy⟩).1.1
  exact hc.2 (Causal.Causality.futureExtensible_of_isCausalFutureEnd hcaus hc.1 hy
    (ambient_isCausalFutureEnd hk hc.1 hy hend) (fieldLines_curveNestedOn hT.continuousOn hF he) he0
    he1).extensible

theorem not_isPastEnd_of_inextensible (hk : k.IsCkMetric 2) (hT : ContDiffOn ℝ 1 T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E))
    (hcaus : ∀ ⦃x y : E⦄, σ.ambientCausality.le W x y → σ.ambientCausality.le W y x → x = y)
    (hc : σ.ambientCausality.Inextensible W I c) (hy : y ∈ W) : ¬ IsPastEnd I c y := by
  rw [← isFutureEnd_neg]
  refine not_isFutureEnd_of_inextensible (σ := σ.reverse) (T := -T) hk hT.neg (fun x ↦ ?_) ?_ ?_ hy
  · refine ⟨⟨neg_ne_zero.2 (hF x).1.1, ?_⟩, ?_⟩
    · have h2 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (w : E), B (-w) (-w) = B w w := fun B w ↦ by simp
      exact (h2 (k.form x) (T x)).trans_le (hF x).1.2
    · have h2 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E), B (-v) (-w) = B v w := fun B v w ↦ by simp
      exact (h2 (k.form x) (σ.field x) (T x)).trans_lt (hF x).2
  · rw [reverse_ambientCausality]; exact fun x y h h' ↦ hcaus h' h
  · rw [reverse_ambientCausality]; exact hc.dual_reverse

/-- **Inextensibility is nested from a C² metric to any causality** `C'` with more causal curves: a causal
metric on `W` for which some C¹ field is future causal. -/
theorem inextensibleNestedOn_of_curveNestedOn (hk : k.IsCkMetric 2) (hT : ContDiffOn ℝ 1 T W)
    (hF : ∀ x : W, σ.IsFutureCausal (x := x) (T x : E))
    (hcaus : ∀ ⦃x y : E⦄, σ.ambientCausality.le W x y → σ.ambientCausality.le W y x → x = y)
    {C' : Causal.Causality E} (hn : Causal.Causality.CurveNestedOn σ.ambientCausality C' W) :
    Causal.Causality.InextensibleNestedOn σ.ambientCausality C' W := by
  intro I c hc
  refine ⟨hn.causalCurveIn hc.1, fun he ↦ ?_⟩
  rcases (Causal.Causality.extensible_iff hc.1.nonempty).1 he with h | h
  · obtain ⟨y, hy, hend⟩ := Causal.Causality.exists_isFutureEnd_of_futureExtensible (C := C'.dual) (I := -I)
      (c := fun t ↦ c (-t)) hc.1.nonempty.neg
      (Causal.Causality.FutureExtensible.of_dual_reverse (by simpa using h))
    exact not_isPastEnd_of_inextensible hk hT hF hcaus hc hy (isFutureEnd_neg.1 hend)
  · obtain ⟨y, hy, hend⟩ := Causal.Causality.exists_isFutureEnd_of_futureExtensible hc.1.nonempty h
    exact not_isFutureEnd_of_inextensible hk hT hF hcaus hc hy hend

end TimeOrientation

end Lorentz
