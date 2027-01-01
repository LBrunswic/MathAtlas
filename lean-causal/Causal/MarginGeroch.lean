import Causal.MarginMeasure
import Causal.GerochComplete
import Causal.CauchyClosedOrder
import Causal.Complete.Closed

/-!
# The theorem of Geroch, and completeness, with one relation

Layer 1: no metric, no model. No paper label is certified. The author decided on 2027-01-01 that the lecture notes `lectures/ett` are
rebuilt on the relations `≤_U` alone. This module does it for the theorem of Geroch (`thm:geroch`), for the definition of a time function
(`def:time-function`), and for completeness (`thm:hopf-rinow`). The measures are those of `Causal.MarginMeasure`.

## What is proved

* **`Margin.map_lt`**: an open map `T : M → ℝ` which increases along `≤` increases strictly along `≺`, hence along `≪`
  (`map_lt_of_isOpenMap`). So the clause on `≪` of the definition of a time function follows from the other ones
  (`isTimeFunction_iff_le`).
* **`Complete.isCauchyTimeFunction_margin_gerochTime`**: on a complete spacetime, `T = log(μ₋(J⁻)/μ₊(J⁺))` is a Cauchy time function, for
  `μ₋` margin-admissible for the past and `μ₊` for the future. It is strict (`margin_gerochTime_lt_of_isClosed_le`), and its levels are
  Cauchy surfaces (`Complete.isCauchySurface_margin_gerochTime_level`). `complete_iff_exists_isCauchyTimeFunction_of_margin`,
  `complete_and_limitsAttach_iff_of_margin`: the equivalences.
* `GloballyHyperbolic.isCauchyTimeFunction_margin_gerochTime` (`cor:geroch` (1)), `geroch_of_isCausal_of_margin` (`cor:three-forms`).
* **`PastComplete.isClosed_le_of_pastOpen`**: on a locally compact, causally arc-connected, tarentin spacetime, where `≤` is closed on small
  open sets and **the past of an open set is open**, complete towards the past implies `≤` closed.
  **`complete_tfae_of_pastOpen`**: then complete, complete towards the past, and globally hyperbolic are the same. This is item (3) of
  `thm:hopf-rinow`. **`complete_tfae_of_open`**: with the futures open too, complete towards the future is in the list.
* `PushUp.pastOpen`: the old hypotheses (push-up, and each point is a limit of its chronological future) imply the new one. So
  `Causality.complete_tfae` is a case (`example`).
* **`complete_tfae_isCauchyTimeFunction_of_local`**: all together, with the measures given locally.
  `lightlikeLine_complete_tfae_isCauchyTimeFunction`: its hypotheses hold on the light-like line, where `≪` is empty.

## Hypothesis checklist

| the notes | here |
|---|---|
| `def:time-function`: `x ≪ y ⇒ T(x) < T(y)` | not needed: it follows from « open » and « increasing » |
| `thm:geroch`: `μ₋`, `μ₊` admissible | ⚠ weakened: margin-admissible |
| causally arc-connected, without end point, `≤` closed | ✓ carried |
| `≤` locally closed | ⚠ weakened: `LimitsAttach`, as in `Causal.GerochComplete` (`limitsAttach_of_isClosed_small` gives it) |
| Hausdorff, countable basis | ⚠ weakened for the clock: Hausdorff and first countable; ✓ for the equivalence |
| `thm:hopf-rinow` (3): push-up; `x` is a limit of `I⁺(x)` | ⚠ weakened: both replaced by `PastOpen`, the past of an open set is open |
| tarentin, locally compact, causally arc-connected | ✓ carried |
| `≤_U` closed in `U × U` for one `U` around each point | ⚠ weakened: `LocalLimitsLe` (`localLimits_of_isClosed` gives it) |
| `cor:three-forms`: metrizable, locally compact, tarentin, arcs, no end point | ✓ carried |

## SCOPE (disclosed)

* The statements use `C.IsTimeFunction`, whose definition in the library reads `≪`. By `isTimeFunction_iff_le` it does not depend on `≪`,
  if relations are given by curves, and this is a hypothesis of every statement here on time functions except `Margin.map_lt`.
* The proofs of § 2 and § 3 are those of `Causal.GerochComplete` and `Causal.Complete.Closed`. They are written again, because these modules
  state them for `AdmissiblePast` and for `K⁺`.
* `PastComplete.isClosed_le_of_margin` does not contain `PastComplete.isClosed_le_of_Kplus`: the growth of `K⁺` along `≤` is not compared
  with that of the margin. Whether `PastOpen` may be omitted in `PastComplete.isClosed_le_of_pastOpen` is not known here.
* The imports contain modules of the directory `Causal.CBG` (through `Causal.GerochComplete` and `Causal.Complete.Closed`); they are
  layer 1 too, without model.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory

universe u

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {T : M → ℝ} {c : ℝ → M} {x y : M}

/-! ## 1. Time functions -/

/-- **An open map which increases along `≤` increases strictly along `≺`.** Neither continuity nor curves. -/
theorem Margin.map_lt (hO : IsOpenMap T) (hT : ∀ x y, C.le ⊤ x y → T x ≤ T y) (h : C.Margin ⊤ x y) : T x < T y := by
  have h1 : T '' interior (C.Jplus ⊤ {x}) ∈ 𝓝 (T y) := (hO _ isOpen_interior).mem_nhds (mem_image_of_mem T h)
  obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨T y - 1, by linarith⟩
  obtain ⟨v, hlv, hvy⟩ := exists_between hl
  obtain ⟨w, hw, rfl⟩ := hsub ⟨hlv, hvy.le⟩
  exact (hT x w (Margin.le hw)).trans_lt hvy

/-- The same for `≪`, since `x ≪ y` implies `x ≺ y`. So this clause of the definition of a time function is not needed. -/
theorem map_lt_of_isOpenMap (hO : IsOpenMap T) (hT : ∀ x y, C.le ⊤ x y → T x ≤ T y) (h : C.lt ⊤ x y) : T x < T y :=
  Margin.map_lt (C := C) hO hT (interior_maximal (fun z hz => by simpa using C.le_of_lt hz) (C.isOpen_lt_right ⊤ x) h)

/-- **A time function is a continuous open map which increases along `≤`**, if relations are given by curves. -/
theorem isTimeFunction_iff_le (hC : C.CausallyArcConnected) :
    C.IsTimeFunction T ↔ Continuous T ∧ IsOpenMap T ∧ ∀ x y, C.le ⊤ x y → T x ≤ T y := by
  rw [isTimeFunction_iff_order hC, isTimeFunctionOrder_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, fun _ _ => map_lt_of_isOpenMap h.2.1 h.2.2⟩⟩

/-! ## 2. The clock: the ratio of the two volumes -/

section Clock

variable [MeasurableSpace M] {μp μm : Measure M}

/-- The volume of the past is positive, if no point is alone in its past. -/
theorem MarginAdmissiblePast.toReal_measure_Jminus_pos (hμm : C.MarginAdmissiblePast μm)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (x : M) : 0 < (μm (C.Jminus ⊤ {x})).toReal := by
  obtain ⟨q, hqJ, hqne⟩ := exists_ne_of_ne_singleton
    (by simpa using C.le_refl (show x ∈ (⊤ : Opens M) from trivial) : x ∈ C.Jminus ⊤ {x}) (hJm x)
  exact ENNReal.toReal_pos ((hμm.pos (by simpa using hqJ) hqne).trans_le (measure_mono sdiff_subset)).ne'
    ((measure_mono (subset_univ _)).trans_lt hμm.finite).ne

/-- The volume of the future is positive, if no point is alone in its future. -/
theorem MarginAdmissibleFuture.toReal_measure_Jplus_pos (hμp : C.MarginAdmissibleFuture μp)
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (x : M) : 0 < (μp (C.Jplus ⊤ {x})).toReal :=
  MarginAdmissiblePast.toReal_measure_Jminus_pos (C := C.dual) hμp hJp x

/-- **`T = log(μ₋(J⁻)/μ₊(J⁺))` is strictly increasing**, if the pasts and the futures of points are closed. -/
theorem margin_gerochTime_lt [OpensMeasurableSpace M] (hμp : C.MarginAdmissibleFuture μp)
    (hμm : C.MarginAdmissiblePast μm) (hcm : ∀ x, IsClosed (C.Jminus ⊤ {x})) (hcp : ∀ x, IsClosed (C.Jplus ⊤ {x}))
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    gerochTime C μp μm x < gerochTime C μp μm y := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have ha := ENNReal.toReal_strict_mono (measure_ne_top _ _) (hμm.measure_Jminus_lt hcm hxy hne)
  have hb := ENNReal.toReal_strict_mono (measure_ne_top _ _) (hμp.measure_Jplus_lt hcp hxy hne)
  have hax := hμm.toReal_measure_Jminus_pos hJm x
  have hay := hμm.toReal_measure_Jminus_pos hJm y
  have hbx := hμp.toReal_measure_Jplus_pos hJp x
  have hby := hμp.toReal_measure_Jplus_pos hJp y
  unfold gerochTime
  apply Real.log_lt_log (div_pos hax hbx)
  calc (μm (C.Jminus ⊤ {x})).toReal / (μp (C.Jplus ⊤ {x})).toReal
      < (μm (C.Jminus ⊤ {y})).toReal / (μp (C.Jplus ⊤ {x})).toReal := div_lt_div_of_pos_right ha hbx
    _ < (μm (C.Jminus ⊤ {y})).toReal / (μp (C.Jplus ⊤ {y})).toReal := div_lt_div_of_pos_left hay hby hb

/-- `margin_gerochTime_lt`, with `≤` closed. -/
theorem margin_gerochTime_lt_of_isClosed_le [OpensMeasurableSpace M] (hμp : C.MarginAdmissibleFuture μp)
    (hμm : C.MarginAdmissiblePast μm) (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2})
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    gerochTime C μp μm x < gerochTime C μp μm y :=
  margin_gerochTime_lt hμp hμm (isClosed_Jminus_singleton_of_isClosed_le hle)
    (isClosed_Jminus_singleton_of_isClosed_le (C := C.dual) (hle.preimage continuous_swap)) hJm hJp hxy hne

/-- `T` is continuous, if `≤` is closed. -/
theorem margin_continuous_gerochTime [FirstCountableTopology M] [OpensMeasurableSpace M]
    (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) : Continuous (gerochTime C μp μm) := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have hA : Continuous fun x => (μm (C.Jminus ⊤ {x})).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (hμm.continuous_measure_Jminus hle) fun _ => measure_ne_top μm _
  have hB : Continuous fun x => (μp (C.Jplus ⊤ {x})).toReal :=
    ENNReal.continuousOn_toReal.comp_continuous (hμp.continuous_measure_Jplus hle) fun _ => measure_ne_top μp _
  exact (hA.div hB fun x => (hμp.toReal_measure_Jplus_pos hJp x).ne').log fun x =>
    (div_pos (hμm.toReal_measure_Jminus_pos hJm x) (hμp.toReal_measure_Jplus_pos hJp x)).ne'

/-- **`T` is a time function, if `≤` is closed.** -/
theorem margin_isTimeFunction_gerochTime [T1Space M] [FirstCountableTopology M] [OpensMeasurableSpace M]
    (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.IsTimeFunction (gerochTime C μp μm) :=
  isTimeFunction_of_strict hC hJm hJp (margin_continuous_gerochTime hμp hμm hle hJm hJp)
    fun _ _ => margin_gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp

/-- Where `T` is bounded below along a curve, a point is before the whole curve. -/
theorem exists_le_of_margin_gerochTime_bddBelow [OpensMeasurableSpace M] (hμp : C.MarginAdmissibleFuture μp)
    (hμm : C.MarginAdmissiblePast μm) (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hc : C.CausalCurveIn ⊤ univ c) {L : ℝ}
    (hL : ∀ s, L < gerochTime C μp μm (c s)) : ∃ q, ∀ s, C.le ⊤ q (c s) := by
  haveI : IsFiniteMeasure μp := ⟨hμp.finite⟩
  haveI : IsFiniteMeasure μm := ⟨hμm.finite⟩
  have hmono : ∀ s s', s ≤ s' → C.le ⊤ (c s) (c s') := fun s s' h => hc.le_of_le trivial trivial h
  have hl : 0 < Real.exp L * (μp (C.Jplus ⊤ {c 0})).toReal :=
    mul_pos (Real.exp_pos L) (hμp.toReal_measure_Jplus_pos hJp _)
  -- the volumes of the pasts are bounded below by a positive number
  have hbound : ∀ s ≤ 0, Real.exp L * (μp (C.Jplus ⊤ {c 0})).toReal ≤ (μm (C.Jminus ⊤ {c s})).toReal := fun s hs => by
    have hbs := hμp.toReal_measure_Jplus_pos hJp (c s)
    have h1 : Real.exp L < (μm (C.Jminus ⊤ {c s})).toReal / (μp (C.Jplus ⊤ {c s})).toReal :=
      (Real.lt_log_iff_exp_lt (div_pos (hμm.toReal_measure_Jminus_pos hJm _) hbs)).1 (hL s)
    rw [lt_div_iff₀ hbs] at h1
    exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Precausality.Jplus_singleton_subset (hmono s 0 hs)))) (Real.exp_pos L).le).trans h1.le
  have hanti : Antitone fun n : ℕ => C.Jminus ⊤ {c (-(n : ℝ))} := fun n n' h =>
    Precausality.Jminus_singleton_subset (hmono _ _ (neg_le_neg (by exact_mod_cast h)))
  have hpos : μm (⋂ n : ℕ, C.Jminus ⊤ {c (-(n : ℝ))}) ≠ 0 := by
    rw [hanti.measure_iInter (fun n => (hcl _).measurableSet.nullMeasurableSet) ⟨0, measure_ne_top μm _⟩]
    refine (lt_of_lt_of_le (ENNReal.ofReal_pos.2 hl) (le_iInf fun n => ?_)).ne'
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    exact hbound _ (by simp)
  obtain ⟨q, hq⟩ := nonempty_of_measure_ne_zero hpos
  refine ⟨q, fun s => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (-s)
  exact C.le_trans (by simpa using mem_iInter.1 hq n) (hmono (-(n : ℝ)) s (by linarith))

/-- The past end: `T → -∞` along a curve which is inextensible towards the past. -/
theorem PastComplete.tendsto_margin_gerochTime [T2Space M] [OpensMeasurableSpace M] (hP : C.PastComplete)
    (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hc : C.PastInextensible ⊤ univ c) :
    Tendsto (gerochTime C μp μm ∘ c) atBot atBot := by
  have hmono : Monotone (gerochTime C μp μm ∘ c) := fun s s' h => by
    rcases eq_or_ne (c s) (c s') with e | e
    · simp [Function.comp, e]
    · exact (margin_gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp (hc.1.le_of_le trivial trivial h) e).le
  by_contra h
  have hbdd : ∃ L, ∀ s, L < gerochTime C μp μm (c s) := by
    by_contra h'
    push Not at h'
    exact h (tendsto_atBot_atBot_of_monotone hmono h')
  obtain ⟨L, hbL⟩ := hbdd
  obtain ⟨q, hq⟩ := exists_le_of_margin_gerochTime_bddBelow hμp hμm (isClosed_Jminus_singleton_of_isClosed_le hle)
    hJm hJp hc.1 hbL
  exact hc.2 (hP.pastExtensible_of_forall_le hC (fun p => (hL p).1) hJm hc.1 fun s _ => hq s)

/-- **The theorem of Geroch, with one relation.** Let `M` be Hausdorff and first countable, causally arc-connected, without end point,
with `≤` closed, where a causal curve which converges is completed by its limit. Let `μ₋` be margin-admissible for the past and `μ₊` for
the future. If `M` is complete, `T = log(μ₋(J⁻)/μ₊(J⁺))` is a Cauchy time function. It is strict: `margin_gerochTime_lt_of_isClosed_le`. -/
theorem Complete.isCauchyTimeFunction_margin_gerochTime [T2Space M] [FirstCountableTopology M] [OpensMeasurableSpace M]
    (h : C.Complete) (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.IsCauchyTimeFunction (gerochTime C μp μm) := by
  refine ⟨margin_isTimeFunction_gerochTime hμp hμm hle hC hJm hJp, fun c hc =>
    ⟨h.1.tendsto_margin_gerochTime hμp hμm hle hL hC hJm hJp (inextensible_iff.1 hc).1, ?_⟩⟩
  have hrev : C.dual.PastInextensible ⊤ univ fun t => c (-t) := by
    simpa using dual_pastInextensible_iff.2 (inextensible_iff.1 hc).2
  have h1 := (dual_pastComplete.2 h.2).tendsto_margin_gerochTime (μp := μm) (μm := μp) hμm hμp
    (hle.preimage continuous_swap) hL.dual (dual_causallyArcConnectedOn.2 hC) hJp hJm hrev
  have h2 : Tendsto (fun t => -gerochTime C μp μm (c (-t))) atBot atBot := h1.congr fun t => gerochTime_dual (c (-t))
  exact ((tendsto_neg_atBot_iff.1 h2).comp tendsto_neg_atTop_atBot).congr fun t => by simp [Function.comp]

/-- **Each level of the clock is a Cauchy surface.** -/
theorem Complete.isCauchySurface_margin_gerochTime_level [T2Space M] [FirstCountableTopology M] [OpensMeasurableSpace M]
    (h : C.Complete) (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (s : ℝ) :
    C.IsCauchySurface (gerochTime C μp μm ⁻¹' {s}) :=
  (h.isCauchyTimeFunction_margin_gerochTime hμp hμm hle hL hC hJm hJp).isCauchySurface_level_of_strict
    (fun _ _ => margin_gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp) s

/-- **The equivalence**: complete, and limits attach, if and only if there is a strict Cauchy time function. -/
theorem complete_and_limitsAttach_iff_of_margin [T2Space M] [SecondCountableTopology M] [OpensMeasurableSpace M]
    (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.Complete ∧ C.LimitsAttach ↔ ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=
  ⟨fun h => ⟨_, h.1.isCauchyTimeFunction_margin_gerochTime hμp hμm hle h.2 hC hJm hJp,
    fun _ _ => margin_gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp⟩,
    fun ⟨_, hT, _⟩ => ⟨hT.complete hC, hT.limitsAttach⟩⟩

/-- **The equivalence of `thm:geroch`**: if limits attach, complete if and only if there is a strict Cauchy time function. -/
theorem complete_iff_exists_isCauchyTimeFunction_of_margin [T2Space M] [SecondCountableTopology M]
    [OpensMeasurableSpace M] (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hle : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) (hL : C.LimitsAttach) (hC : C.CausallyArcConnected)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) :
    C.Complete ↔ ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=
  ⟨fun h => (complete_and_limitsAttach_iff_of_margin hμp hμm hle hC hJm hJp).1 ⟨h, hL⟩, fun ⟨_, hT, _⟩ => hT.complete hC⟩

/-- **Globally hyperbolic and tarentin** (`cor:geroch` (1)): the clock is a strict Cauchy time function, and its levels are Cauchy
surfaces. -/
theorem GloballyHyperbolic.isCauchyTimeFunction_margin_gerochTime [T2Space M] [FirstCountableTopology M]
    [OpensMeasurableSpace M] (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hμp : C.MarginAdmissibleFuture μp)
    (hμm : C.MarginAdmissiblePast μm) (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) : C.IsCauchyTimeFunction (gerochTime C μp μm) ∧
      (∀ x y, C.le ⊤ x y → x ≠ y → gerochTime C μp μm x < gerochTime C μp μm y) ∧
      ∀ s : ℝ, C.IsCauchySurface (gerochTime C μp μm ⁻¹' {s}) :=
  have hle := (hG.isClosed_le_and_isClosed_J hT).1
  have hL := (hG.stronglyCausal hT).limitsAttach hC hle
  ⟨hG.complete.isCauchyTimeFunction_margin_gerochTime hμp hμm hle hL hC hJm hJp,
    fun _ _ => margin_gerochTime_lt_of_isClosed_le hμp hμm hle hJm hJp,
    hG.complete.isCauchySurface_margin_gerochTime_level hμp hμm hle hL hC hJm hJp⟩

/-- **The three forms** (`cor:three-forms`), with margin-admissible measures: globally hyperbolic; there is a strict Cauchy time
function; there is no time loop, and a Cauchy surface. -/
theorem geroch_of_isCausal_of_margin [MetrizableSpace M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [BorelSpace M] (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.MarginAdmissibleFuture μp) (hμm : C.MarginAdmissiblePast μm)
    (hL : C.LocalLimitsLe) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      C.IsCausal ∧ ∃ S : Set M, C.IsCauchySurface S] := by
  tfae_have 1 → 2 := fun hG =>
    have h := hG.isCauchyTimeFunction_margin_gerochTime hT hμp hμm hC hJm hJp
    ⟨_, h.1, h.2.1⟩
  tfae_have 2 → 3 := fun ⟨_, hT', hstrict⟩ =>
    let h := hT'.isCausal_and_isCauchySurface hC hJm hJp hstrict
    ⟨h.1, _, h.2⟩
  tfae_have 3 → 1 := fun ⟨hcaus, _, hS⟩ => hS.globallyHyperbolic_of_localLimitsLe hT hC hcaus hL
  tfae_finish

end Clock

/-! ## 3. Completeness closes the relation -/

/-- On a tarentin spacetime, each point is a limit of points which are after it with a margin, for the opposite causality. -/
theorem Tarentin.mem_closure_dual_margin (hT : C.Tarentin) (x : M) : x ∈ closure {u | C.dual.Margin ⊤ u x} := by
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨p, -, q, hq, hx⟩ := hT x N hN
  exact ⟨q, hq, interior_mono (fun w hw => hw.1) hx⟩

/-- **Sequences which are above `q` only at the limit**, with margins in place of `K⁺`. -/
theorem PastComplete.exists_tendsto_of_margin [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hD : ∀ x, x ∈ closure {u | C.dual.Margin ⊤ u x})
    (hM : ∀ x y u, C.le ⊤ x y → C.dual.Margin ⊤ u y → C.dual.Margin ⊤ u x) {q : M} {x : ℕ → M}
    (hq : ∀ n u, C.dual.Margin ⊤ u (x n) → C.le ⊤ q u) (hx : ∀ n, C.le ⊤ (x (n + 1)) (x n)) :
    ∃ l, Tendsto x atTop (𝓝 l) := by
  letI : MetricSpace M := metrizableSpaceMetric M
  obtain ⟨u₀, hd₀, hu₀⟩ := mem_closure_iff_nhds.1 (hD (x 0)) _ (Metric.ball_mem_nhds _ one_pos)
  -- a decreasing sequence `u n`, with `x n` before `u n` with a margin, which is closer and closer to `x`
  have step : ∀ (n : ℕ) (u : M), ∃ u', C.dual.Margin ⊤ u (x n) →
      C.dual.Margin ⊤ u' (x (n + 1)) ∧ C.le ⊤ u' u ∧ dist u' (x (n + 1)) < 1 / ((n : ℝ) + 1 + 1) := by
    intro n u
    by_cases hu : C.dual.Margin ⊤ u (x n)
    · obtain ⟨u', ⟨h2, h3⟩, h4⟩ := mem_closure_iff_nhds.1 (hD (x (n + 1))) _ (inter_mem
        ((C.dual.isOpen_margin ⊤ u).mem_nhds (hM _ _ _ (hx n) hu))
        (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1 + 1))))
      exact ⟨u', fun _ => ⟨h4, Margin.le (C := C.dual) h2, h3⟩⟩
    · exact ⟨u, fun h' => absurd h' hu⟩
  choose f hf using step
  let u : ℕ → M := fun n => Nat.rec u₀ (fun n v => f n v) n
  have hu : ∀ n, u (n + 1) = f n (u n) := fun _ => rfl
  have hxu : ∀ n, C.dual.Margin ⊤ (u n) (x n) := fun n => by
    induction n with
    | zero => exact hu₀
    | succ n ih => rw [hu]; exact (hf n _ ih).1
  have hdist : ∀ n, dist (u n) (x n) ≤ 1 / ((n : ℝ) + 1) := fun n => by
    cases n with
    | zero =>
      have h1 : dist u₀ (x 0) ≤ 1 / (((0 : ℕ) : ℝ) + 1) := by simpa using (Metric.mem_ball.1 hd₀).le
      exact h1
    | succ n => rw [hu]; push_cast; exact (hf n _ (hxu n)).2.2.le
  obtain ⟨l, hl⟩ := h u q (fun n => by rw [hu]; exact (hf n _ (hxu n)).2.1) fun n => hq n _ (hxu n)
  exact ⟨l, (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) hdist
    tendsto_one_div_add_atTop_nhds_zero_nat)).1 hl⟩

/-- **Completeness closes the relation, with margins.** On a locally compact Hausdorff space with a countable basis, let `C` be causally
arc-connected, with local limits related. Assume that each `x` is a limit of points `u` such that `x ∈ Int J⁻(u)`, that this set of points
`u` decreases along `≤`, and that `x` is in the interior of some `J⁺(q)`. If `C` is complete towards the past, `≤` is closed. -/
theorem PastComplete.isClosed_le_of_margin [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hC : C.CausallyArcConnected) (hD : ∀ x, x ∈ closure {u | C.dual.Margin ⊤ u x})
    (hM : ∀ x y u, C.le ⊤ x y → C.dual.Margin ⊤ u y → C.dual.Margin ⊤ u x)
    (hT : ∀ x, ∃ q, C.Margin ⊤ q x) (hL : C.LocalLimitsLe) : IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, w₀⟩ hw₀
  by_contra hxw₀
  obtain ⟨q, hq⟩ := hT x
  -- what is after a limit is after `q`, up to a margin
  let E : Set M := {z | ∀ u, C.dual.Margin ⊤ u z → C.le ⊤ q u}
  have hE : ∀ a ∈ E, ∀ b, C.le ⊤ a b → b ∈ E := fun a ha b hab u hu => ha u (hM _ _ _ hab hu)
  have hQE : ∀ w, (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} → w ∈ E := by
    intro w hw u hu
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := mem_closure_iff_nhds.1 hw _
      (prod_mem_nhds (margin_iff_mem_nhds.1 hq) (margin_iff_mem_nhds.1 hu))
    exact C.le_trans (Precausality.mem_Jplus_singleton.1 ha) (C.le_trans hab (Precausality.mem_Jminus_singleton.1 hb))
  have hconv : ∀ y : ℕ → M, (∀ n, y n ∈ E) → (∀ n, C.le ⊤ (y (n + 1)) (y n)) →
      ∃ l, Tendsto y atTop (𝓝 l) := fun y hyE hy => h.exists_tendsto_of_margin hD hM hyE hy
  -- a minimal bad point
  obtain ⟨w, ⟨hw, hxw⟩, -, hmin⟩ := exists_minimal_of_seq (r := C.le ⊤)
    (P := {w | (x, w) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} ∧ ¬ C.le ⊤ x w})
    (fun _ => C.le_refl trivial) C.le_trans (fun y hyP hy => by
      obtain ⟨l, hl, hly⟩ := exists_tendsto_lowerBound hC hL hE hconv (fun n => hQE _ (hyP n).1) hy
      refine ⟨l, ⟨?_, fun hxl => (hyP 0).2 (C.le_trans hxl (hly 0))⟩, hl, hly⟩
      exact isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hl)
        (Eventually.of_forall fun n => (hyP n).1)) (w₀ := w₀) ⟨hw₀, hxw₀⟩
  -- the last exits from a small neighbourhood of `w` give another one before it
  obtain ⟨U, hwU, hU⟩ := hL w
  obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (U.isOpen.mem_nhds hwU)
  obtain ⟨s, hs, hsl⟩ := mem_closure_iff_seq_limit.1 hw
  have hsa : Tendsto (fun n => (s n).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hsl
  have hsb : Tendsto (fun n => (s n).2) atTop (𝓝 w) := (continuous_snd.tendsto _).comp hsl
  by_cases hf : ∃ᶠ n in atTop, (s n).1 ∈ K ∧ C.le U (s n).1 (s n).2
  · refine hxw (hU (a := (x, w)) ⟨mem_closure_of_frequently_of_tendsto (hf.mono fun n hn => hn.2) hsl,
      hKU (hKc.isClosed.mem_of_frequently_of_tendsto (hf.mono fun n hn => hn.1) hsa), hwU⟩)
  · rw [not_frequently] at hf
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hf.and (hsb.eventually (interior_mem_nhds.2 hK)))
    have hex : ∀ n, ∃ z ∈ frontier K, C.le ⊤ (s (n + N)).1 z ∧ C.le U z (s (n + N)).2 := fun n =>
      (le_opens_or_exists_frontier hC hKc.isClosed hKU (hN _ (Nat.le_add_left _ _)).2 (hs _)).resolve_left
        (hN _ (Nat.le_add_left _ _)).1
    choose z hzf hz1 hz2 using hex
    have hfK : IsCompact (frontier K) := hKc.of_isClosed_subset isClosed_frontier hKc.isClosed.frontier_subset
    obtain ⟨z₀, hz₀, φ, hφ, hφl⟩ := hfK.tendsto_subseq hzf
    have hφN : Tendsto (fun n => φ n + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hφ.tendsto_atTop
    have hzw : C.le ⊤ z₀ w := hU (a := (z₀, w)) ⟨mem_closure_of_tendsto
      (hφl.prodMk_nhds (hsb.comp hφN)) (Eventually.of_forall fun n => hz2 (φ n)),
      hKU (hKc.isClosed.frontier_subset hz₀), hwU⟩
    have hxz : (x, z₀) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} := mem_closure_of_tendsto
      ((hsa.comp hφN).prodMk_nhds hφl) (Eventually.of_forall fun n => hz1 (φ n))
    obtain rfl := hmin z₀ ⟨hxz, fun h' => hxw (C.le_trans h' hzw)⟩ hzw
    exact hz₀.2 (mem_interior_iff_mem_nhds.2 hK)

/-- **Completeness closes the relation**, on a tarentin spacetime where the pasts of the open sets are open. No `≪`, no push-up. -/
theorem PastComplete.isClosed_le_of_pastOpen [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.PastComplete) (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hO : C.PastOpen) (hL : C.LocalLimitsLe) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} :=
  h.isClosed_le_of_margin hC hT.mem_closure_dual_margin
    (fun _ _ _ hxy hu => FutureOpen.margin_of_le_right (C := C.dual) hO hu hxy)
    (fun x => by
      obtain ⟨p, -, q, -, hx⟩ := hT x univ univ_mem
      exact ⟨p, interior_mono (fun w hw => hw.2) hx⟩) hL

/-- **The other side of time**: complete towards the future, if the futures of the open sets are open. -/
theorem FutureComplete.isClosed_le_of_futureOpen [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (h : C.FutureComplete) (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hO : C.FutureOpen) (hL : C.LocalLimitsLe) :
    IsClosed {z : M × M | C.le ⊤ z.1 z.2} := by
  have h1 := PastComplete.isClosed_le_of_pastOpen (C := C.dual) h (dual_causallyArcConnectedOn.2 hC) (dual_tarentin.2 hT)
    hO fun p => by
      obtain ⟨U, hp, hU⟩ := hL p
      refine ⟨U, hp, ?_⟩
      rintro ⟨a, b⟩ ⟨hab, ha, hb⟩
      have h2 := map_mem_closure continuous_swap hab (t := {z : M × M | C.le U z.1 z.2}) fun z hz => hz
      exact hU (a := (b, a)) ⟨h2, hb, ha⟩
  exact h1.preimage continuous_swap

/-- **Item (3) of `thm:hopf-rinow`, with one relation.** On a locally compact Hausdorff space with a countable basis, let `C` be causally
arc-connected and tarentin, with the pasts of the open sets open, and local limits related. Then complete, complete towards the past and
globally hyperbolic are the same. -/
theorem complete_tfae_of_pastOpen [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hO : C.PastOpen) (hL : C.LocalLimitsLe) :
    List.TFAE [C.Complete, C.PastComplete, C.GloballyHyperbolic] := by
  tfae_have 1 → 2 := fun h => h.1
  tfae_have 2 → 3 := fun h => ⟨h.isCausal, h.causallyCompact hC (h.isClosed_le_of_pastOpen hC hT hO hL)⟩
  tfae_have 3 → 1 := fun h => h.complete
  tfae_finish

/-- **The four forms**: if the futures of the open sets are open too, complete towards the future is enough. -/
theorem complete_tfae_of_open [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hF : C.FutureOpen) (hP : C.PastOpen) (hL : C.LocalLimitsLe) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic] := by
  have h0 := complete_tfae_of_pastOpen hC hT hP hL
  tfae_have 1 ↔ 2 := h0.out 0 1
  tfae_have 1 ↔ 4 := h0.out 0 2
  tfae_have 1 → 3 := fun h => h.2
  tfae_have 3 → 4 := fun h => ⟨h.isCausal, h.causallyCompact hC (h.isClosed_le_of_futureOpen hC hT hF hL)⟩
  tfae_finish

/-- **The old hypotheses imply the new one**: with push-up, if each point is a limit of its chronological future, the pasts of the open
sets are open. So `complete_tfae_of_pastOpen` contains `complete_tfae`. -/
theorem PushUp.pastOpen (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus) : C.PastOpen := by
  intro V
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨v, hv, hxv⟩
  obtain ⟨w, hvw, hwV⟩ := hZ v V (V.isOpen.mem_nhds hv)
  have hxw : C.lt ⊤ x w := hP.lt_of_le_of_lt hxv (by simpa using hvw)
  exact mem_of_superset ((C.isOpen_lt_left ⊤ w).mem_nhds hxw) fun z hz => ⟨w, hwV, C.le_of_lt hz⟩

/-- The future side. -/
theorem PushUp.futureOpen (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zminus) : C.FutureOpen := by
  intro V
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨v, hv, hvx⟩
  obtain ⟨w, hwv, hwV⟩ := hZ v V (V.isOpen.mem_nhds hv)
  have hwx : C.lt ⊤ w x := hP.lt_of_lt_of_le (by simpa using hwv) hvx
  exact mem_of_superset ((C.isOpen_lt_right ⊤ w).mem_nhds hwx) fun z hz => ⟨w, hwV, C.le_of_lt hz⟩

/-- `Causal.Causality.complete_tfae` is a case. -/
example [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hP : C.PushUp) (hZ : ∀ x, x ∈ C.Zplus)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ IsClosed {z : U × U | C.le U z.1 z.2}) :
    List.TFAE [C.Complete, C.PastComplete, C.GloballyHyperbolic] :=
  complete_tfae_of_pastOpen hC hT (hP.pastOpen hZ) (localLimits_of_isClosed hL)

/-! ## 4. Everything together -/

/-- **From local hypotheses to the clock, with one relation.** On a locally compact Hausdorff space with a countable basis, let `C` be
causally arc-connected, tarentin and without end point, with the futures and the pasts of the open sets open, and local limits related. Let
each point have an open causally convex neighbourhood with a margin-admissible measure for the past, and one with a margin-admissible
measure for the future. Then: complete, complete on one side, globally hyperbolic, and « there is a strict Cauchy time function » are the
same. All the hypotheses are local, but « causally convex », « tarentin » and the openness, which are read in `M`. -/
theorem complete_tfae_isCauchyTimeFunction_of_local [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [OpensMeasurableSpace M]
    (hC : C.CausallyArcConnected) (hT : C.Tarentin) (hF : C.FutureOpen) (hP : C.PastOpen) (hL : C.LocalLimitsLe)
    (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p}) (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p})
    (hm : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.CausallyConvexIn (U : Set M) ⊤ ∧ ∃ ν : Measure M, C.MarginAdmissiblePastOn U ν)
    (hp : ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.CausallyConvexIn (U : Set M) ⊤ ∧
      ∃ ν : Measure M, C.MarginAdmissibleFutureOn U ν) :
    List.TFAE [C.Complete, C.PastComplete, C.FutureComplete, C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y] := by
  obtain ⟨μm, hμm⟩ := exists_marginAdmissiblePast_of_local hC hm hF
  obtain ⟨μp, hμp⟩ := exists_marginAdmissibleFuture_of_local hC hp hP
  have h0 := complete_tfae_of_open hC hT hF hP hL
  tfae_have 1 ↔ 2 := h0.out 0 1
  tfae_have 1 ↔ 3 := h0.out 0 2
  tfae_have 1 ↔ 4 := h0.out 0 3
  tfae_have 4 → 5 := fun hG =>
    have h := hG.isCauchyTimeFunction_margin_gerochTime hT hμp hμm hC hJm hJp
    ⟨_, h.1, h.2.1⟩
  tfae_have 5 → 1 := fun ⟨_, hT', _⟩ => hT'.complete hC
  tfae_finish

end Causality

/-- **The hypotheses are met together**, on a spacetime where `≪` is empty: the light-like line, with the Gaussian measure. It is complete,
and no point is a limit of its chronological future, so `Causality.complete_tfae` does not apply to it. -/
theorem lightlikeLine_complete_tfae_isCauchyTimeFunction : lightlikeLine.Zplus = ∅ ∧ lightlikeLine.Complete ∧
    List.TFAE [lightlikeLine.Complete, lightlikeLine.PastComplete, lightlikeLine.FutureComplete,
      lightlikeLine.GloballyHyperbolic, ∃ T : ℝ → ℝ, lightlikeLine.IsCauchyTimeFunction T ∧
        ∀ x y, lightlikeLine.le ⊤ x y → x ≠ y → T x < T y] := by
  have hO : timelikeLine.CausallyOpen := timelikeLine_causallyOpen_of_chronalNeighbours
  have hG : lightlikeLine.GloballyHyperbolic := timelikeLine_globallyHyperbolic
  have hT : lightlikeLine.Tarentin := timelikeLine_tarentin
  have hC : lightlikeLine.CausallyArcConnected := by
    rw [Causality.CausallyArcConnected, Causality.causallyArcConnectedOn_iff]
    refine fun U _ p q => ⟨fun hpq => ?_, fun h => h.elim⟩
    rcases hpq.1.eq_or_lt with h | h
    · subst h
      exact ⟨fun _ => p, Causality.causalCurveOn_const (hpq.2 (left_mem_Icc.2 le_rfl)), rfl, rfl⟩
    · exact ⟨fun t => p + t * (q - p), (timelikeLine_chronalCurveOn_affine h hpq.2).causalCurveOn, by simp, by simp⟩
  have hμ := lightlikeLine_admissible_past_and_future
  have hconv : lightlikeLine.CausallyConvexIn ((⊤ : Opens ℝ) : Set ℝ) ⊤ := ⟨fun _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  refine ⟨eq_empty_iff_forall_notMem.2 fun x hx => ?_, hG.complete, Causality.complete_tfae_isCauchyTimeFunction_of_local hC hT
    hO.futureOpen hO.pastOpen (fun p => ⟨⊤, trivial, fun z hz => ?_⟩) timelikeLine_Jminus_ne timelikeLine_Jplus_ne
    (fun p => ⟨⊤, trivial, hconv, _, Causality.marginAdmissiblePastOn_top.2 hμ.1.marginAdmissiblePast⟩)
    (fun p => ⟨⊤, trivial, hconv, _, Causality.marginAdmissiblePastOn_top.2 hμ.2.marginAdmissibleFuture⟩)⟩
  · obtain ⟨y, hy, -⟩ := hx univ univ_mem
    exact Precausality.mem_Iplus_singleton.1 hy
  · exact (hG.isClosed_le_and_isClosed_J hT).1.closure_subset hz.1

end Causal
