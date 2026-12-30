import Causal.Complete.Compact
import Causal.GerochComplete.Attach
import Causal.Geroch
import Causal.LimitCurves
import Causal.CompactJ

/-!
# The theorem of Geroch for complete spacetimes

Target `T-abs-geroch-complete` (DEC-376), parts (A) and (C); layer 1. **No label is marked**: `theo:geroch` — `ETT.tex:1256` — is
stated for globally hyperbolic spacetimes, and its implication (i) ⇒ (ii) is `Causal.Geroch`.

> I was thinking that the right context for geroch theorem instead of "compact diamonds" is that of "completeness" (the author,
> DEC-376)

## What is proved

* `isTimeFunction_of_strict`: a continuous function strictly increasing along `≤` is a time function (an open map, DEC-10), if
  relations are given by curves and no point is an end. It answers the SCOPE of `Causal.LimitCurves`. Neither tarentin nor
  strong causality.
* `gerochTime_lt_of_isClosed_le`, `continuous_gerochTime_of_isClosed_le`, `isTimeFunction_gerochTime_of_isClosed_le`: the clock
  `log(μ₋(J⁻)/μ₊(J⁺))` is a strict time function as soon as `≤` is closed.
* **`Complete.isCauchyTimeFunction_gerochTime`**: if moreover `C` is complete, and limits attach, it is a Cauchy time function.
  `Complete.isCauchySurface_gerochTime_level`: its levels are Cauchy surfaces.
* **`complete_and_limitsAttach_iff`**: complete and limits attach, iff there is a strict Cauchy time function. So the condition is
  the exact one. `complete_iff_exists_isCauchyTimeFunction`: complete iff there is a strict Cauchy time function, if limits attach.
* `complete_tfae_isCauchyTimeFunction`: locally compact, and no local hypothesis: complete, complete on one side, globally
  hyperbolic, a strict Cauchy time function are the same.
* `Complete.isCauchyTimeFunction_gerochTime_of_pushUp`: with push-up and the usual limits, no local hypothesis and no local
  compactness.
* The statement of `Causal.Geroch`'s `geroch_i_imp_ii` is a case: `example` at the end.

## Hypothesis checklist

| the target | here |
|---|---|
| causally arc-connected, without end point, `≤` closed, admissible measures | ✓ carried |
| tarentin | ⚠ weakened: not used |
| `≤_V` closed for small `V`, or strongly causal | ⚠ weakened: `LimitsAttach`, which is necessary; the suppliers are in `GerochComplete.Attach` |
| no compact diamond, no local compactness | ✓ none |
| Hausdorff, countable basis | ⚠ weakened for the clock: Hausdorff and first countable; ✓ for the equivalence |

## SCOPE (disclosed)

* `≤` closed serves the volumes only. It is not implied by completeness, and there are complete spacetimes with a clock where it
  fails (`staticWithoutLight_example`). Whether a complete spacetime has a clock without it is open.
* A Cauchy surface alone does not give completeness without local compactness: by hand, in `campaign/T-abs-geroch-complete` (REPORT,
  hand_proofs, 3; read again in AUDIT-1), with `≤` closed and every local property, tarentin included.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter MeasureTheory

universe u

namespace Causal.Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {c : ℝ → M} {T : M → ℝ}

/-! ### A continuous function strictly increasing along `≤` is a time function -/

/-- A function strictly increasing along `≤` excludes time loops. -/
theorem isCausal_of_strict (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) : C.IsCausal := fun x y h1 h2 => by
  by_contra h
  exact absurd (hs _ _ h1 h) (not_lt.2 (hs _ _ h2 (Ne.symm h)).le)

/-- The values just below `T x` are taken near `x`. The curve from a point before `x` is cut at the first time at which
`T` has the value `T x`: it is at `x` then, since `T` is strict. -/
theorem exists_Icc_subset_image_of_strict (hC : C.CausallyArcConnected) (hT : Continuous T)
    (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {x : M} (hx : C.Jminus ⊤ {x} ≠ {x}) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ v < T x, Icc v (T x) ⊆ T '' O := by
  obtain ⟨q, hqJ, hqne⟩ := exists_ne_of_ne_singleton
    (by simpa using C.le_refl (show x ∈ (⊤ : Opens M) from trivial) : x ∈ C.Jminus ⊤ {x}) hx
  have hqx : C.le ⊤ q x := by simpa using hqJ
  obtain ⟨γ, hγ, h0, h1⟩ := (hC ⊤ le_rfl q x).1.1 hqx
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn C.isRelFamily_le
  have hTc : ContinuousOn (T ∘ γ) (Icc 0 1) := hT.comp_continuousOn hγc
  obtain ⟨b, ⟨hbI, hbx⟩, hbmin⟩ := (hTc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := T x))
    |> isCompact_Icc.of_isClosed_subset <| inter_subset_left).exists_isLeast
      (s := Icc (0 : ℝ) 1 ∩ T ∘ γ ⁻¹' {T x}) ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h1]⟩
  have hbx' : T (γ b) = T x := hbx
  have hγb : γ b = x := by
    by_contra hne
    exact absurd hbx' (hs _ _ (h1 ▸ hγ.le_of_le hbI.1 hbI.2 le_rfl) hne).ne
  have hb0 : 0 < b := lt_of_le_of_ne hbI.1 fun h => hqne (by rw [← h0, h, hγb])
  have hnear : ∀ᶠ t in 𝓝[Icc 0 1] b, γ t ∈ O := (hγc b hbI).eventually (by rwa [hγb])
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (eventually_nhdsWithin_iff.1 hnear)
  set a := max 0 ((l + b) / 2) with ha
  have hab : a < b := max_lt hb0 (by have := hlu.1; linarith)
  have hla : l < a := lt_of_lt_of_le (by have := hlu.1; linarith) (le_max_right _ _)
  have haI : a ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hab.le.trans hbI.2⟩
  have hsub' : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc haI.1 hbI.2
  refine ⟨T (γ a), hs _ _ (h1 ▸ hγ.le_of_le haI.1 haI.2 le_rfl) fun h => ?_, fun v hv => ?_⟩
  · exact absurd (hbmin ⟨haI, by simp [h]⟩) (not_le.2 hab)
  · obtain ⟨t, ht, htv⟩ := intermediate_value_Icc hab.le (hTc.mono hsub')
      (show v ∈ Icc ((T ∘ γ) a) ((T ∘ γ) b) by simpa [hbx'] using hv)
    exact ⟨γ t, hsub ⟨hla.trans_le ht.1, ht.2.trans_lt hlu.2⟩ (hsub' ht), htv⟩

/-- **A continuous function strictly increasing along `≤` is an open map**, when relations are given by curves and no
point is an end. Neither tarentin nor strong causality. -/
theorem isOpenMap_of_strict (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hT : Continuous T) (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) :
    IsOpenMap T := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨v, hv, h1⟩ := exists_Icc_subset_image_of_strict hC hT hs (hJm x) (hO.mem_nhds hx)
  obtain ⟨w, hw, h2⟩ := exists_Icc_subset_image_of_strict (C := C.dual) (T := fun x => -T x)
    (dual_causallyArcConnectedOn.2 hC) hT.neg (fun x y hxy hne => neg_lt_neg (hs y x hxy (Ne.symm hne))) (hJp x)
    (hO.mem_nhds hx)
  refine mem_of_superset (Ioo_mem_nhds hv (show T x < -w by linarith)) fun z hz => ?_
  rcases le_total z (T x) with h | h
  · exact h1 ⟨hz.1.le, h⟩
  · obtain ⟨y, hy, hyz⟩ := h2 (show -z ∈ Icc w (-T x) from ⟨by have := hz.2; linarith, by linarith⟩)
    exact ⟨y, hy, neg_injective hyz⟩

/-- **A continuous function strictly increasing along `≤` is a time function**, when relations are given by curves and no
point is an end. -/
theorem isTimeFunction_of_strict [T1Space M] (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hT : Continuous T) (hs : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) :
    C.IsTimeFunction T := by
  rw [isTimeFunction_iff_order hC, isTimeFunctionOrder_iff]
  refine ⟨hT, isOpenMap_of_strict hC hJm hJp hT hs, fun x y hxy => ?_, fun x y hxy =>
    hs x y (C.le_of_lt hxy) (ne_of_lt_top hC (isCausal_of_strict hs) hJm hxy)⟩
  rcases eq_or_ne x y with h | h
  · rw [h]
  · exact (hs x y hxy h).le

/-! ### The clock of Geroch, with `≤` closed -/

variable [MeasurableSpace M] {μp μm : Measure M}

/-- `T = log(μ₋(J⁻)/μ₊(J⁺))` is strictly increasing, if `≤` is closed. -/
theorem gerochTime_lt_of_isClosed_le [BorelSpace M] (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) {x y : M} (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    gerochTime C μp μm x < gerochTime C μp μm y := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have hle' : IsClosed {z : M × M | C.dual.le ⊤ z.1 z.2} := hle.preimage continuous_swap
  have ha := ENNReal.toReal_strict_mono (measure_ne_top _ _) (hμm.lt_of_le_of_ne_of_isClosed_le hle hxy hne)
  have hb := ENNReal.toReal_strict_mono (measure_ne_top _ _)
    ((dual_admissiblePast.2 hμp).lt_of_le_of_ne_of_isClosed_le hle' (x := y) (y := x) hxy (Ne.symm hne))
  have hax := toReal_measure_Jminus_pos hμm hJm x
  have hay := toReal_measure_Jminus_pos hμm hJm y
  have hbx := toReal_measure_Jplus_pos hμp hJp x
  have hby := toReal_measure_Jplus_pos hμp hJp y
  unfold gerochTime
  apply Real.log_lt_log (div_pos hax hbx)
  calc (μm (C.Jminus ⊤ {x})).toReal / (μp (C.Jplus ⊤ {x})).toReal
      < (μm (C.Jminus ⊤ {y})).toReal / (μp (C.Jplus ⊤ {x})).toReal := div_lt_div_of_pos_right ha hbx
    _ < (μm (C.Jminus ⊤ {y})).toReal / (μp (C.Jplus ⊤ {y})).toReal := div_lt_div_of_pos_left hay hby hb

/-- `T` is continuous, if `≤` is closed. -/
theorem continuous_gerochTime_of_isClosed_le [T2Space M] [FirstCountableTopology M] [BorelSpace M]
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    Continuous (gerochTime C μp μm) := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have hle' : IsClosed {z : M × M | C.dual.le ⊤ z.1 z.2} := hle.preimage continuous_swap
  have hA : Continuous fun x => (μm (C.Jminus ⊤ {x})).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (hμm.continuous_measure_Jminus_of_isClosed_le hle)
      fun _ => measure_ne_top μm _
  have hB : Continuous fun x => (μp (C.Jplus ⊤ {x})).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous
      ((dual_admissiblePast.2 hμp).continuous_measure_Jminus_of_isClosed_le hle') fun _ => measure_ne_top μp _
  exact (hA.div hB fun x => (toReal_measure_Jplus_pos hμp hJp x).ne').log fun x =>
    (div_pos (toReal_measure_Jminus_pos hμm hJm x) (toReal_measure_Jplus_pos hμp hJp x)).ne'

/-- **`T` is a time function, if `≤` is closed.** Neither tarentin, nor global hyperbolicity, nor completeness. -/
theorem isTimeFunction_gerochTime_of_isClosed_le [T2Space M] [FirstCountableTopology M] [BorelSpace M]
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.IsTimeFunction (gerochTime C μp μm) :=
  isTimeFunction_of_strict hC hJm hJp (continuous_gerochTime_of_isClosed_le hμp hμm hle hJm hJp)
    fun _ _ => gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp

/-- Where `T` is bounded below along a curve, a point is before the whole curve: the volumes of the pasts decrease to
that of their intersection, which is not empty. Only the pasts of the points are closed. -/
theorem exists_le_of_gerochTime_bddBelow [BorelSpace M] (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hc : C.CausalCurveIn ⊤ univ c) {L : ℝ}
    (hL : ∀ s, L < gerochTime C μp μm (c s)) : ∃ q, ∀ s, C.le ⊤ q (c s) := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have hmono : ∀ s s', s ≤ s' → C.le ⊤ (c s) (c s') := fun s s' h => hc.le_of_le trivial trivial h
  set l := Real.exp L * (μp (C.Jplus ⊤ {c 0})).toReal with hl_def
  have hl : 0 < l := mul_pos (Real.exp_pos L) (toReal_measure_Jplus_pos hμp hJp _)
  have hbound : ∀ s ≤ 0, l ≤ (μm (C.Jminus ⊤ {c s})).toReal := fun s hs => by
    have hbs := toReal_measure_Jplus_pos hμp hJp (c s)
    have h1 : Real.exp L < (μm (C.Jminus ⊤ {c s})).toReal / (μp (C.Jplus ⊤ {c s})).toReal :=
      (Real.lt_log_iff_exp_lt (div_pos (toReal_measure_Jminus_pos hμm hJm _) hbs)).1 (hL s)
    rw [lt_div_iff₀ hbs] at h1
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Precausality.Jplus_singleton_subset (hmono s 0 hs)))) (Real.exp_pos L).le).trans h1.le
  set E : ℕ → Set M := fun n => C.Jminus ⊤ {c (-(n : ℝ))} with hE
  have hanti : Antitone E := fun n n' h => Precausality.Jminus_singleton_subset (hmono _ _ (by
    have : (n : ℝ) ≤ n' := by exact_mod_cast h
    linarith))
  have hinter := hanti.measure_iInter (fun n => (hcl _).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top μm _⟩
  have hpos : μm (⋂ n, E n) ≠ 0 := by
    rw [hinter]
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hl) (le_iInf fun n => ?_)).ne'
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hbound _ (by simp)
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨q, fun s => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-s)
  exact C.le_trans (by simpa [hE] using mem_iInter.1 hq n) (hmono (-(n : ℝ)) s (by linarith))

/-- The past end: `T → -∞` along a past-inextensible curve. -/
theorem PastComplete.tendsto_gerochTime [T2Space M] [BorelSpace M] (hP : C.PastComplete)
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hL : C.LimitsAttach) (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hc : C.PastInextensible ⊤ univ c) :
    Tendsto (gerochTime C μp μm ∘ c) atBot atBot := by
  have hmono : Monotone (gerochTime C μp μm ∘ c) := fun s s' h => by
    rcases eq_or_ne (c s) (c s') with e | e
    · simp [Function.comp, e]
    · exact (gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp (hc.1.le_of_le trivial trivial h) e).le
  by_contra h
  have hbdd : ∃ L, ∀ s, L < gerochTime C μp μm (c s) := by
    by_contra h'
    push Not at h'
    exact h (tendsto_atBot_atBot_of_monotone hmono h')
  obtain ⟨L, hbL⟩ := hbdd
  obtain ⟨q, hq⟩ := exists_le_of_gerochTime_bddBelow hμp hμm
    (fun x => by
      have e : C.Jminus ⊤ {x} = (fun y => (y, x)) ⁻¹' {z : M × M | C.le ⊤ z.1 z.2} := by ext y; simp
      rw [e]; exact hle.preimage (Continuous.prodMk_left x)) hJm hJp hc.1 hbL
  exact hc.2 (hP.pastExtensible_of_forall_le hC (fun p => (hL p).1) hJm hc.1 fun s _ => hq s)

/-- **The theorem of Geroch for complete spacetimes.** Let `M` be Hausdorff and first countable, causally arc-connected,
without end point, with `≤` closed, in which a causal curve which converges at an end is completed by its limit. If `C` is complete,
the clock of Geroch, for two admissible measures, is a Cauchy time function; it is strict by
`gerochTime_lt_of_isClosed_le`. No compact diamond, no local compactness, no tarentin. -/
theorem Complete.isCauchyTimeFunction_gerochTime [T2Space M] [FirstCountableTopology M] [BorelSpace M]
    (h : C.Complete) (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.IsCauchyTimeFunction (gerochTime C μp μm) := by
  refine ⟨isTimeFunction_gerochTime_of_isClosed_le hμp hμm hle hC hJm hJp, fun c hc =>
    ⟨h.1.tendsto_gerochTime hμp hμm hle hL hC hJm hJp (inextensible_iff.1 hc).1, ?_⟩⟩
  have hrev : C.dual.PastInextensible ⊤ univ fun t => c (-t) := by
    simpa using dual_pastInextensible_iff.2 (inextensible_iff.1 hc).2
  have h1 := (dual_pastComplete.2 h.2).tendsto_gerochTime (μp := μm) (μm := μp) (dual_admissibleFuture.2 hμm)
    (dual_admissiblePast.2 hμp) (hle.preimage continuous_swap) hL.dual
    (dual_causallyArcConnectedOn.2 hC) hJp hJm hrev
  have h2 : Tendsto (fun t => -gerochTime C μp μm (c (-t))) atBot atBot := h1.congr fun t => gerochTime_dual (c (-t))
  exact ((tendsto_neg_atBot_iff.1 h2).comp tendsto_neg_atTop_atBot).congr fun t => by simp [Function.comp]

/-- **Geroch's equivalence, for complete spacetimes.** On a Hausdorff space with a countable basis, with the hypotheses
of `Complete.isCauchyTimeFunction_gerochTime`: `C` is complete iff it has a strict Cauchy time function. From right to
left, neither the strictness, nor the measures, nor the closedness are used (`IsCauchyTimeFunction.complete`). -/
theorem complete_iff_exists_isCauchyTimeFunction [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hL : C.LimitsAttach) (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.Complete ↔ ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=
  ⟨fun h => ⟨_, h.isCauchyTimeFunction_gerochTime hμp hμm hle hL hC hJm hJp,
    fun _ _ => gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp⟩, fun ⟨_, hT, _⟩ => hT.complete hC⟩

/-- **The exact form**: with the measures, `≤` closed, causal arcs and no end point, there is a strict Cauchy time function if and
only if `C` is complete **and limits attach**. -/
theorem complete_and_limitsAttach_iff [T2Space M] [SecondCountableTopology M] [BorelSpace M]
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.Complete ∧ C.LimitsAttach ↔ ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=
  ⟨fun h => (complete_iff_exists_isCauchyTimeFunction hμp hμm hle h.2 hC hJm hJp).1 h.1,
    fun ⟨_, hT, _⟩ => ⟨hT.complete hC, hT.limitsAttach⟩⟩

/-- **Each level of the clock is a Cauchy surface.** -/
theorem Complete.isCauchySurface_gerochTime_level [T2Space M] [FirstCountableTopology M] [BorelSpace M]
    (h : C.Complete) (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (s : ℝ) :
    C.IsCauchySurface (gerochTime C μp μm ⁻¹' {s}) :=
  (h.isCauchyTimeFunction_gerochTime hμp hμm hle hL hC hJm hJp).isCauchySurface_level_of_strict
    (fun _ _ => gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp) s

/-! ### The theorem of Geroch in the locally compact case, and with push-up -/

/-- **Geroch's equivalence on a locally compact spacetime**, with `≤` closed: complete, globally hyperbolic, and « there is
a strict Cauchy time function » are the same. No local hypothesis: limits attach. The first equivalence is that of
`complete_tfae_of_isClosed_le`. -/
theorem complete_tfae_isCauchyTimeFunction [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [BorelSpace M] (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y] := by
  have h := complete_tfae_of_isClosed_le hC hle
  tfae_have 1 ↔ 2 := h.out 0 1
  tfae_have 1 ↔ 3 := h.out 0 2
  tfae_have 1 ↔ 4 := h.out 0 3
  tfae_have 1 ↔ 5 := ⟨fun h1 => (complete_iff_exists_isCauchyTimeFunction hμp hμm hle
    (limitsAttach_of_locallyCompact hC h1.1.isCausal hle) hC hJm hJp).1 h1, fun ⟨_, hT, _⟩ => hT.complete hC⟩
  tfae_finish

/-- **The theorem of Geroch for complete spacetimes with push-up and the usual limits**, on a regular space (for instance
metrizable): no local hypothesis on `≤`, no local compactness. The hypotheses `hfut`, `hpast` hold if no `I^±(x)` is
empty, and at the points of BTZ lines (`Causal.Remarks.GerochComplete`). -/
theorem Complete.isCauchyTimeFunction_gerochTime_of_pushUp [T2Space M] [RegularSpace M] [FirstCountableTopology M]
    [BorelSpace M] (h : C.Complete) (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hC : C.CausallyArcConnected) (hpu : C.PushUp)
    (hfut : ∀ x, (C.Iplus ⊤ {x}).Nonempty ∨ ∀ z, C.le ⊤ x z → z ≠ x → C.Jminus ⊤ {z} ∈ 𝓝 x)
    (hpast : ∀ x, (C.Iminus ⊤ {x}).Nonempty ∨ ∀ z, C.le ⊤ z x → z ≠ x → C.Jplus ⊤ {z} ∈ 𝓝 x)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.IsCauchyTimeFunction (gerochTime C μp μm) :=
  h.isCauchyTimeFunction_gerochTime hμp hμm hle (h.limitsAttach hC hpu hle hfut hpast) hC hJm hJp

/-- **The statement of `geroch_i_imp_ii` is a case** of the theorem for complete spacetimes. -/
example [T2Space M] [FirstCountableTopology M] [BorelSpace M]
    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hG : C.GloballyHyperbolic) :
    ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=
  have hle := (hG.isClosed_le_and_isClosed_J hT).1
  ⟨gerochTime C μp μm, hG.complete.isCauchyTimeFunction_gerochTime hμp hμm hle
    ((hG.stronglyCausal hT).limitsAttach hC hle) hC hJm hJp,
    fun _ _ => gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp⟩

end Causal.Causality
