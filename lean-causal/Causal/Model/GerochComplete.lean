import Causal.GerochComplete
import Causal.Model.Complete
import Causal.Model.MeasuresEAlpha
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Complete spacetimes without compact diamonds, and without closed relations

Target `T-abs-geroch-complete` (DEC-376), part (D); layer 3: the static spacetimes `ℝ × X` of `Causal.Static`. **No label is
marked.**

> the static spacetime over a separable infinite-dimensional Hilbert space […] Minkowski space without the light: complete,
> clock, not closed (the dispatch)

## What is proved

* `static_complete_iff`: `ℝ × X`, `X` geodesic, is complete iff `X` is a complete metric space.
  `static_causallyCompact_iff`: its diamonds are compact iff the closed balls of `X` are.
* `static_exists_admissible_of_separable`: over a complete separable `X`, one measure is admissible in the past and in the future.
* `static_exists_isCauchyTimeFunction_gerochTime`: every hypothesis of `Complete.isCauchyTimeFunction_gerochTime` holds over such an
  `X`; the clock of Geroch.
* **`static_ell2`**: `ℝ × ℓ²`: every hypothesis, a clock, and no compact diamonds.
* `Causality.withoutLight`: a causality in which `≤` is replaced by « `≪` or equal »; it is complete, causally arc-connected and
  strongly causal if the first one is, and limits attach.
* **`staticWithoutLight_example`**: `ℝ × X` without its light, `X` complete with two points: complete, the time is a strict Cauchy time
  function, `≤` is not closed. For `X = ℝⁿ`, `n ≥ 1`, it is Minkowski space without the light.

## Hypothesis checklist

| the target | here |
|---|---|
| a separable infinite-dimensional Hilbert space | ✓ `ℓ²(ℕ, ℝ)`; ⚠ weakened for the clock: any complete separable geodesic space |
| Minkowski space without the light | ⚠ weakened: any complete geodesic `X` |

## SCOPE (disclosed)

* The example without light is also in a scaffold file which waits on OQ-202 (`CausalScaffold.GerochCauchy`). It is not imported
  and nothing is copied: here the light is taken away from any causality, and completeness is inherited.
* For `X = ℝⁿ`, « without the light » is `staticWithoutLight (EuclideanSpace ℝ (Fin n))`; it is not compared with
  `Causal.minkowski`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter MeasureTheory

namespace Causal

open Causality

section Static

variable {X : Type*} [MetricSpace X] [GeodesicSpace X]

/-- **A static spacetime `ℝ × X`, `X` geodesic, is complete iff `X` is a complete metric space.** -/
theorem static_complete_iff : (staticCausality X).Complete ↔ CompleteSpace X := by
  constructor
  · intro h
    refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2 : ℝ) ^ n) (fun n => by positivity)
      fun u hu => ?_
    have h1 : ∀ n, dist (u n) (u (n + 1)) ≤ (1 / 2 : ℝ) ^ n := fun n => (hu n n (n + 1) le_rfl n.le_succ).le
    have hsum : ∀ n, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := fun n =>
      (Summable.sum_le_tsum _ (fun _ _ => by positivity) summable_geometric_two).trans tsum_geometric_two.le
    have hdist : ∀ n, dist (u n) (u 0) ≤ 2 := fun n => by
      rw [dist_comm]
      exact (dist_le_range_sum_dist u n).trans ((Finset.sum_le_sum fun k _ => h1 k).trans (hsum n))
    obtain ⟨p, hp⟩ := h.2 (fun n => (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k, u n)) (4, u 0)
      (fun n => staticCausality.le_top_iff.2 (by simp only [Finset.sum_range_succ]; linarith [h1 n]))
      fun n => staticCausality.le_top_iff.2 (by simp only; linarith [hsum n, hdist n])
    exact ⟨p.2, (continuous_snd.tendsto p).comp hp⟩
  · intro h; exact staticCausality.complete

/-- **Its diamonds are compact iff the closed balls of `X` are compact.** -/
theorem static_causallyCompact_iff : (staticCausality X).CausallyCompact ↔ ProperSpace X := by
  refine ⟨fun h => ⟨fun x r => ?_⟩, fun _ => staticCausality.globallyHyperbolic.2⟩
  have h1 := (h (-r, x) (r, x)).inter_right (isClosed_singleton.preimage continuous_fst : IsClosed (Prod.fst ⁻¹' {(0 : ℝ)}))
  convert h1.image continuous_snd using 1
  ext y
  simp only [Metric.mem_closedBall, mem_image, mem_inter_iff, mem_diamond, staticCausality.le_top_iff, mem_preimage,
    mem_singleton_iff, Prod.exists, exists_eq_right]
  constructor
  · intro hy; exact ⟨by simpa [dist_comm] using hy, by simpa using hy⟩
  · rintro ⟨-, hy⟩; simpa using hy

variable [MeasurableSpace X] [BorelSpace X]

/-- **One measure admissible in the past and in the future**, over a separable complete `X`: `dt` times a sum of Dirac
masses on a dense sequence, made finite. No local compactness: finite measures on a complete separable metric space are
regular. -/
theorem static_exists_admissible_of_separable [CompleteSpace X] [SeparableSpace X] [Nonempty X] :
    ∃ μ : Measure (ℝ × X), (staticCausality X).AdmissiblePast μ ∧ (staticCausality X).AdmissibleFuture μ := by
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let ν : Measure X := Measure.sum fun n => Measure.dirac (denseSeq X n)
  haveI : ν.IsOpenPosMeasure := ⟨fun U hU hne h0 => by
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_mem_open hU hne
    have h1 := (Measure.le_sum_apply (fun n => Measure.dirac (denseSeq X n)) U).trans' (ENNReal.le_tsum n)
    rw [show Measure.sum (fun n => Measure.dirac (denseSeq X n)) U = 0 from h0, Measure.dirac_apply_of_mem hn] at h1
    exact absurd h1 (by simp)⟩
  set μ := ((volume : Measure ℝ).prod ν).toFinite with hμ
  have h₁ : μ ≪ (volume : Measure ℝ).prod ν := toFinite_absolutelyContinuous _
  have h₂ : (volume : Measure ℝ).prod ν ≪ μ := absolutelyContinuous_toFinite _
  refine ⟨μ, MeasuresEAlpha.static_mesure_dieckmann_of inferInstance (measure_lt_top μ univ) (fun O hO hne => ?_)
    fun A => ⟨h₁ (MeasuresEAlpha.static_prod_frontier_Iminus ν A), h₁ (MeasuresEAlpha.static_prod_frontier_Iplus ν A)⟩⟩
  exact pos_iff_ne_zero.2 fun h0 => (hO.measure_pos ((volume : Measure ℝ).prod ν) hne).ne' (h₂ h0)

/-- **Every hypothesis of the theorem of Geroch for complete spacetimes holds over a separable complete `X`**, and the
conclusion: for some admissible measures, the clock of Geroch is a strict Cauchy time function. -/
theorem static_exists_isCauchyTimeFunction_gerochTime [CompleteSpace X] [SeparableSpace X] [Nonempty X] :
    ∃ μ : Measure (ℝ × X), (staticCausality X).AdmissiblePast μ ∧ (staticCausality X).AdmissibleFuture μ ∧
      (staticCausality X).IsCauchyTimeFunction (gerochTime (staticCausality X) μ μ) ∧
      ∀ x y, (staticCausality X).le ⊤ x y → x ≠ y →
        gerochTime (staticCausality X) μ μ x < gerochTime (staticCausality X) μ μ y := by
  haveI : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨μ, h1, h2⟩ := static_exists_admissible_of_separable (X := X)
  exact ⟨μ, h1, h2, (static_complete_iff.2 inferInstance).isCauchyTimeFunction_gerochTime h2 h1 staticCausality.isClosed_setOf_le
    (StronglyCausal.limitsAttach staticCausality.stronglyCausal staticCausality.causallyArcConnected
      staticCausality.isClosed_setOf_le) staticCausality.causallyArcConnected
    staticCausality.Jminus_ne_singleton staticCausality.Jplus_ne_singleton,
    fun _ _ => gerochTime_lt_of_isClosed_le h2 h1 staticCausality.isClosed_setOf_le staticCausality.Jminus_ne_singleton
      staticCausality.Jplus_ne_singleton⟩

end Static

/-! ### The Hilbert space `ℓ²` -/

/-- `ℓ²(ℕ)`. -/
abbrev Ell2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- The standard Hilbert basis of `ℓ²`. -/
noncomputable def ell2Basis : HilbertBasis ℕ ℝ Ell2 := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ Ell2)

instance : SeparableSpace Ell2 := by
  have h : (univ : Set Ell2) = closure (Submodule.span ℝ (range ell2Basis) : Set Ell2) := by
    rw [← Submodule.topologicalClosure_coe, ell2Basis.dense_span]; rfl
  rw [← isSeparable_univ_iff, h]
  exact ((countable_range _).isSeparable.span (R := ℝ)).closure

theorem not_finiteDimensional_ell2 : ¬ FiniteDimensional ℝ Ell2 := fun _ =>
  haveI : Finite ℕ := ell2Basis.orthonormal.linearIndependent.finite
  not_finite ℕ

/-- **A complete spacetime whose diamonds are not compact**: `ℝ × ℓ²`. It satisfies every hypothesis of the theorem of
Geroch for complete spacetimes, admissible measures included, and has a strict Cauchy time function. -/
theorem static_ell2 : (staticCausality Ell2).Complete ∧ ¬ (staticCausality Ell2).CausallyCompact ∧
    ((staticCausality Ell2).CausallyArcConnected ∧ (staticCausality Ell2).Tarentin ∧ (staticCausality Ell2).PushUp ∧
      (staticCausality Ell2).StronglyCausal ∧ IsClosed {z : (ℝ × Ell2) × (ℝ × Ell2) | (staticCausality Ell2).le ⊤ z.1 z.2} ∧
      ∃ (_ : MeasurableSpace (ℝ × Ell2)) (_ : BorelSpace (ℝ × Ell2)) (μ : Measure (ℝ × Ell2)),
        (staticCausality Ell2).AdmissiblePast μ ∧ (staticCausality Ell2).AdmissibleFuture μ) ∧
    ∃ T : ℝ × Ell2 → ℝ, (staticCausality Ell2).IsCauchyTimeFunction T ∧
      ∀ x y, (staticCausality Ell2).le ⊤ x y → x ≠ y → T x < T y := by
  haveI : SecondCountableTopology Ell2 := UniformSpace.secondCountable_of_separable Ell2
  refine ⟨static_complete_iff.2 inferInstance, fun h => ?_, ⟨staticCausality.causallyArcConnected, staticCausality.tarentin,
    staticCausality.pushUp, staticCausality.stronglyCausal, staticCausality.isClosed_setOf_le, ?_⟩, ?_⟩
  · haveI := static_causallyCompact_iff.1 h
    exact not_finiteDimensional_ell2 (FiniteDimensional.of_locallyCompactSpace ℝ)
  · letI : MeasurableSpace Ell2 := borel _
    haveI : BorelSpace Ell2 := ⟨rfl⟩
    obtain ⟨μ, h1, h2⟩ := static_exists_admissible_of_separable (X := Ell2)
    exact ⟨inferInstance, inferInstance, μ, h1, h2⟩
  · letI : MeasurableSpace Ell2 := borel _
    haveI : BorelSpace Ell2 := ⟨rfl⟩
    obtain ⟨μ, -, -, h1, h2⟩ := static_exists_isCauchyTimeFunction_gerochTime (X := Ell2)
    exact ⟨_, h1, h2⟩

/-! ### A spacetime without its light -/

section WithoutLight

variable {M : Type*} [TopologicalSpace M]

/-- **`C` without its light**: `≤` is `≪` or equality, `≪` is not changed. The relations are still given by curves, so
they glue. -/
def Causality.withoutLight (C : Causality M) (hC : C.CausallyArcConnected) : Causality M :=
  let P : Precausality M :=
    { le := fun U p q => C.lt U p q ∨ p = q ∧ p ∈ U
      lt := C.lt
      le_mem_left := fun h => h.elim C.lt_mem_left fun h => h.2
      le_mem_right := fun h => h.elim C.lt_mem_right fun h => h.1 ▸ h.2
      lt_mem_left := C.lt_mem_left
      lt_mem_right := C.lt_mem_right
      le_refl := fun h => Or.inr ⟨rfl, h⟩
      le_trans := by
        rintro U x y z (h | ⟨rfl, h⟩) (h' | ⟨rfl, h'⟩)
        exacts [Or.inl (C.lt_trans h h'), Or.inl h, Or.inl h', Or.inr ⟨rfl, h⟩]
      lt_trans := C.lt_trans
      le_mono := fun hVU _ _ h => h.imp (C.lt_mono hVU) fun h => ⟨h.1, hVU h.2⟩
      lt_mono := C.lt_mono }
  { toPrecausality := P
    le_of_lt := Or.inl
    isOpen_lt_right := C.isOpen_lt_right
    isOpen_lt_left := C.isOpen_lt_left
    glues := P.glues_of_curves
      (fun U p q h => by
        rcases h with h | ⟨rfl, h⟩
        · obtain ⟨c, hc, h0, h1⟩ := (hC U le_top p q).2.1 h
          exact ⟨c, ⟨hc.mem, fun t ht N hN htN => by
            obtain ⟨l, u, a, b, e⟩ := hc.rel t ht N hN htN
            exact ⟨l, u, a, b, fun s hs s' hs' h1 h2 h3 => Or.inl (e s hs s' hs' h1 h2 h3)⟩⟩, h0, h1⟩
        · exact ⟨fun _ => p, ⟨fun _ _ => h, fun t _ N _ htN => ⟨t - 1, t + 1, by linarith, by linarith,
            fun _ _ _ _ _ _ _ => Or.inr ⟨rfl, htN⟩⟩⟩, rfl, rfl⟩)
      fun U p q h => (hC U le_top p q).2.1 h }

namespace Causality

variable {C : Causality M} {hC : C.CausallyArcConnected} {U : Opens M} {p q : M}

theorem withoutLight_le_iff : (C.withoutLight hC).le U p q ↔ C.lt U p q ∨ p = q ∧ p ∈ U := Iff.rfl

theorem withoutLight_lt_iff : (C.withoutLight hC).lt U p q ↔ C.lt U p q := Iff.rfl

theorem le_of_withoutLight (h : (C.withoutLight hC).le U p q) : C.le U p q :=
  h.elim C.le_of_lt fun h => h.1 ▸ C.le_refl h.2

/-- A causality with fewer relations than a complete one is complete. -/
theorem Complete.of_le {C' : Causality M} (h : C.Complete) (hle : ∀ x y, C'.le ⊤ x y → C.le ⊤ x y) : C'.Complete :=
  ⟨fun x q hx hq => h.1 x q (fun n => hle _ _ (hx n)) fun n => hle _ _ (hq n),
    fun x q hx hq => h.2 x q (fun n => hle _ _ (hx n)) fun n => hle _ _ (hq n)⟩

theorem withoutLight_complete (h : C.Complete) : (C.withoutLight hC).Complete :=
  h.of_le fun _ _ => le_of_withoutLight

theorem withoutLight_curve {W : Opens M} {c : ℝ → M} {a b : ℝ} (hc : (C.withoutLight hC).CausalCurveOn W c a b) :
    C.CausalCurveOn W c a b := ⟨hc.mem, fun t ht N hN htN => by
  obtain ⟨l, u, h1, h2, e⟩ := hc.rel t ht N hN htN
  exact ⟨l, u, h1, h2, fun s hs s' hs' a b c => le_of_withoutLight (e s hs s' hs' a b c)⟩⟩

theorem withoutLight_causallyArcConnected : (C.withoutLight hC).CausallyArcConnected := by
  intro U hU p q
  refine ⟨⟨fun h => ?_, ?_⟩, (hC U hU p q).2⟩
  · rcases h with h | ⟨rfl, h⟩
    · obtain ⟨c, hc, h0, h1⟩ := (hC U hU p q).2.1 h
      exact ⟨c, ⟨hc.mem, fun t ht N hN htN => by
        obtain ⟨l, u, a, b, e⟩ := hc.rel t ht N hN htN
        exact ⟨l, u, a, b, fun s hs s' hs' h1 h2 h3 => Or.inl (e s hs s' hs' h1 h2 h3)⟩⟩, h0, h1⟩
    · exact ⟨fun _ => p, causalCurveOn_const h, rfl, rfl⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl

/-- Limits attach without the light too: a point which is before all the points of a curve is far before them. -/
theorem withoutLight_attachesPast (hP : C.PushUp) {x : M} (h : C.AttachesPast x) [T2Space M] :
    (C.withoutLight hC).AttachesPast x := by
  intro c a b hab hc hlim N hxN
  have hc' : C.CausalCurveIn ⊤ (Ioc a b) c := ⟨hc.nonempty, hc.ordConnected, fun s hs t ht => withoutLight_curve (hc.curve s hs t ht)⟩
  obtain ⟨δ, hδ, -, hrel⟩ := eventually_le_of_tendsto hab hc hlim N hxN
  obtain ⟨δ', hδ', hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h c a b hab hc' hlim N hxN)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hδ')] with t ht
  by_cases hall : ∀ s, a < s → s < t → c s = c t
  · have : Tendsto c (𝓝[>] a) (𝓝 (c t)) := tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs using (hall s hs.1 hs.2).symm)
    rw [← tendsto_nhds_unique hlim this]
    exact Or.inr ⟨rfl, hxN⟩
  · push Not at hall
    obtain ⟨s, h1, h2, h3⟩ := hall
    rcases hrel s t h1 h2.le (ht.2.trans_le (min_le_left _ _)) with h4 | h4
    · exact Or.inl ((pushUp_iff.1 hP N).2 (hsub ⟨h1, h2.trans (ht.2.trans_le (min_le_right _ _))⟩) h4)
    · exact absurd h4.1 h3

theorem withoutLight_stronglyCausal (h : C.StronglyCausal) : (C.withoutLight hC).StronglyCausal := fun p N hN => by
  obtain ⟨V, hV, hVN, hVc⟩ := h p N hN
  exact ⟨V, hV, hVN, hVc.1, fun x hx y hy z hz => hVc.2 x hx y hy
    (mem_diamond.2 ⟨le_of_withoutLight (mem_diamond.1 hz).1, le_of_withoutLight (mem_diamond.1 hz).2⟩)⟩

end Causality

end WithoutLight

section StaticWithoutLight

variable (X : Type*) [MetricSpace X] [GeodesicSpace X]

/-- The static spacetime without its light; for `X = ℝⁿ`, Minkowski space without the light. -/
noncomputable def staticWithoutLight : Causality (ℝ × X) :=
  (staticCausality X).withoutLight staticCausality.causallyArcConnected

variable {X}

theorem staticWithoutLight_le_iff {p q : ℝ × X} :
    (staticWithoutLight X).le ⊤ p q ↔ dist p.2 q.2 < q.1 - p.1 ∨ p = q := by
  rw [staticWithoutLight, withoutLight_le_iff, staticCausality.lt_top_iff]
  exact or_congr_right (and_iff_left trivial)

theorem staticWithoutLight_strict (x y : ℝ × X) (h : (staticWithoutLight X).le ⊤ x y) (hne : x ≠ y) : x.1 < y.1 := by
  rcases staticWithoutLight_le_iff.1 h with h | h
  · linarith [dist_nonneg (x := x.2) (y := y.2)]
  · exact absurd h hne

theorem staticWithoutLight_Jminus_ne (p : ℝ × X) : (staticWithoutLight X).Jminus ⊤ {p} ≠ {p} := fun h => by
  have h1 : (p.1 - 1, p.2) ∈ (staticWithoutLight X).Jminus ⊤ {p} := by
    simp only [Precausality.mem_Jminus_singleton, staticWithoutLight_le_iff]; exact Or.inl (by simp)
  rw [h] at h1
  have := congrArg Prod.fst (mem_singleton_iff.1 h1)
  simp only at this; linarith

theorem staticWithoutLight_Jplus_ne (p : ℝ × X) : (staticWithoutLight X).Jplus ⊤ {p} ≠ {p} := fun h => by
  have h1 : (p.1 + 1, p.2) ∈ (staticWithoutLight X).Jplus ⊤ {p} := by
    simp only [Precausality.mem_Jplus_singleton, staticWithoutLight_le_iff]; exact Or.inl (by simp)
  rw [h] at h1
  have := congrArg Prod.fst (mem_singleton_iff.1 h1)
  simp only at this; linarith

/-- **`≤` is not closed**, as soon as `X` has two points: from `(0, x)`, light reaches `(d(x, y), y)`. -/
theorem staticWithoutLight_not_isClosed_le [Nontrivial X] :
    ¬ IsClosed {z : (ℝ × X) × (ℝ × X) | (staticWithoutLight X).le ⊤ z.1 z.2} := fun h => by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hc : Continuous fun ε : ℝ => (((0 : ℝ), x), (dist x y + ε, y)) := by fun_prop
  have h1 : (((0 : ℝ), x), (dist x y + 0, y)) ∈ {z : (ℝ × X) × (ℝ × X) | (staticWithoutLight X).le ⊤ z.1 z.2} :=
    h.mem_of_tendsto ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact staticWithoutLight_le_iff.2 (Or.inl (by simpa using hε)))
  rcases staticWithoutLight_le_iff.1 h1 with h2 | h2
  · simp at h2
  · exact hxy (congrArg Prod.snd h2)

theorem staticWithoutLight_attaches : (staticWithoutLight X).LimitsAttach := fun p => by
  have h := StronglyCausal.limitsAttach staticCausality.stronglyCausal (staticCausality.causallyArcConnected (X := X))
    staticCausality.isClosed_setOf_le p
  refine ⟨withoutLight_attachesPast staticCausality.pushUp h.1, ?_⟩
  have h2 := withoutLight_attachesPast (hC := dual_causallyArcConnectedOn.2 (staticCausality.causallyArcConnected (X := X)))
    (dual_pushUp.2 staticCausality.pushUp) h.2
  have e : ∀ U x y, ((staticCausality X).dual.withoutLight (dual_causallyArcConnectedOn.2
      staticCausality.causallyArcConnected)).le U x y ↔ (staticWithoutLight X).dual.le U x y := fun U x y =>
    or_congr Iff.rfl ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
  intro c a b hab hc hlim N hp
  refine (h2 c a b hab ⟨hc.nonempty, hc.ordConnected, fun s hs t ht => ⟨fun _ _ => trivial, fun u hu O hO huO => ?_⟩⟩ hlim N
    hp).mono fun t ht => (e _ _ _).1 ht
  obtain ⟨l, v, h1, h2, h3⟩ := (hc.curve s hs t ht).rel u hu O hO huO
  exact ⟨l, v, h1, h2, fun x hx y hy a b c => (e _ _ _).2 (h3 x hx y hy a b c)⟩

theorem staticWithoutLight_dist {c : ℝ → ℝ × X} (hc : (staticWithoutLight X).CausalCurveIn ⊤ univ c) {s t : ℝ}
    (hst : s ≤ t) : dist (c s).2 (c t).2 ≤ (c t).1 - (c s).1 :=
  staticCausality.le_top_iff.1 (le_of_withoutLight (hc.le_of_le trivial trivial hst))

theorem staticWithoutLight_monotone {c : ℝ → ℝ × X} (hc : (staticWithoutLight X).CausalCurveIn ⊤ univ c) :
    Monotone fun s => (c s).1 := fun s t hst => by
  have h1 := staticWithoutLight_dist hc hst
  have h2 := dist_nonneg (x := (c s).2) (y := (c t).2)
  show (c s).1 ≤ (c t).1
  linarith

/-- The time tends to `-∞` along a past-inextensible curve, `X` being complete: if it were bounded below, a point would be
before the whole curve. -/
theorem staticWithoutLight_tendsto_atBot [CompleteSpace X] {c : ℝ → ℝ × X}
    (hc : (staticWithoutLight X).PastInextensible ⊤ univ c) : Tendsto (fun s => (c s).1) atBot atBot := by
  by_contra h
  obtain ⟨L, hL⟩ : ∃ L, ∀ s, L < (c s).1 := by
    by_contra h'
    push Not at h'
    exact h (tendsto_atBot_atBot_of_monotone (staticWithoutLight_monotone hc.1) h')
  have hcomp : (staticWithoutLight X).Complete := withoutLight_complete (static_complete_iff.2 inferInstance)
  have hq : ∀ s ≤ (0 : ℝ), (staticWithoutLight X).le ⊤ (2 * L - (c 0).1 - 1, (c 0).2) (c s) := fun s hs => by
    refine staticWithoutLight_le_iff.2 (Or.inl ?_)
    have h1 := staticWithoutLight_dist hc.1 hs
    rw [dist_comm] at h1
    show dist (c 0).2 (c s).2 < (c s).1 - (2 * L - (c 0).1 - 1)
    linarith [hL s]
  refine hc.2 (hcomp.1.pastExtensible_of_forall_le withoutLight_causallyArcConnected
    (fun p => (staticWithoutLight_attaches p).1) staticWithoutLight_Jminus_ne hc.1
    (q := (2 * L - (c 0).1 - 1, (c 0).2)) fun s _ => ?_)
  rcases le_total s 0 with hs | hs
  · exact hq s hs
  · exact (staticWithoutLight X).le_trans (hq 0 le_rfl) (hc.1.le_of_le trivial trivial hs)

/-- The time tends to `+∞` along a future-inextensible curve. -/
theorem staticWithoutLight_tendsto_atTop [CompleteSpace X] {c : ℝ → ℝ × X}
    (hc : (staticWithoutLight X).FutureInextensible ⊤ univ c) : Tendsto (fun s => (c s).1) atTop atTop := by
  by_contra h
  obtain ⟨L, hL⟩ : ∃ L, ∀ s, (c s).1 < L := by
    by_contra h'
    push Not at h'
    exact h (tendsto_atTop_atTop_of_monotone (staticWithoutLight_monotone hc.1) h')
  have hcomp : (staticWithoutLight X).Complete := withoutLight_complete (static_complete_iff.2 inferInstance)
  have hq : ∀ s ≥ (0 : ℝ), (staticWithoutLight X).le ⊤ (c s) (2 * L - (c 0).1 + 1, (c 0).2) := fun s hs => by
    refine staticWithoutLight_le_iff.2 (Or.inl ?_)
    have h1 := staticWithoutLight_dist hc.1 hs
    rw [dist_comm] at h1
    show dist (c s).2 (c 0).2 < 2 * L - (c 0).1 + 1 - (c s).1
    linarith [hL s]
  refine hc.2 (FutureExtensible.of_dual_reverse ((dual_pastComplete.2 hcomp.2).pastExtensible_of_forall_le
    (dual_causallyArcConnectedOn.2 withoutLight_causallyArcConnected) (fun p => (staticWithoutLight_attaches p).2)
    staticWithoutLight_Jplus_ne hc.1.reverse (q := (2 * L - (c 0).1 + 1, (c 0).2)) fun s _ => ?_))
  rcases le_total 0 (-s) with hs | hs
  · exact hq (-s) hs
  · exact (staticWithoutLight X).le_trans (hc.1.le_of_le trivial trivial hs) (hq 0 le_rfl)

/-- **A complete spacetime with a clock, whose relation is not closed**: `ℝ × X` without its light, `X` geodesic and
complete with at least two points (Minkowski space without the light, for `X = ℝⁿ`). Its relations are given by curves,
the time is a strict Cauchy time function, and `≤` is not closed. -/
theorem staticWithoutLight_example [CompleteSpace X] [Nontrivial X] : (staticWithoutLight X).CausallyArcConnected ∧
    (staticWithoutLight X).Complete ∧ (staticWithoutLight X).StronglyCausal ∧
    ((staticWithoutLight X).IsCauchyTimeFunction Prod.fst ∧
      ∀ x y, (staticWithoutLight X).le ⊤ x y → x ≠ y → x.1 < y.1) ∧
    ¬ IsClosed {z : (ℝ × X) × (ℝ × X) | (staticWithoutLight X).le ⊤ z.1 z.2} := by
  refine ⟨withoutLight_causallyArcConnected, withoutLight_complete (static_complete_iff.2 inferInstance),
    withoutLight_stronglyCausal staticCausality.stronglyCausal, ⟨⟨isTimeFunction_of_strict
      withoutLight_causallyArcConnected staticWithoutLight_Jminus_ne staticWithoutLight_Jplus_ne continuous_fst
      staticWithoutLight_strict, fun c hc => ?_⟩, staticWithoutLight_strict⟩, staticWithoutLight_not_isClosed_le⟩
  have h := inextensible_iff.1 hc
  exact ⟨staticWithoutLight_tendsto_atBot h.1, staticWithoutLight_tendsto_atTop h.2⟩

end StaticWithoutLight

end Causal
