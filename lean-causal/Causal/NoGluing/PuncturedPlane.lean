import Causal.LinesReachable
import Causal.GluingModels.Tools
import Causal.NoGluing.Basic
import Causal.NoGluing.Measures

/-!
# The punctured null plane, as a precausality that does not glue

Programme target `T-abs-gluing-retype-constructions` (DEC-167, DEC-309;
`lean-causal/docs/GLUING-DESIGN.md`, §§ 3–4, step 2). Not marked: `rem:K_plongement_hypotheses` —
`ETT.tex:951`. ETT-layer imports only, no model, no metric notion. It restates, for the precausality
`NoGluing.puncturedPlane`, every theorem of `Causal.LinesReachable`, `Causal.GluingModels.NonMinimal`
and `Causal.GluingGeneric.OfRelation` on the causality `Causal.puncturedPlane`, under the same name
with `NoGluing` after `Causal`.

> Neither hypothesis can be dispensed with. Without $(a)$ one only gets
> $x\in \overline{J^-(y)}$; global hyperbolicity supplies $(a)$ through Proposition
> \ref{prop:GH_Jferme}. (`rem:K_plongement_hypotheses`, `ETT.tex:951`)

* **The object** — `puncturedPlane` (`ℝ² ∖ {0}`, the product order with the null rays through the
  puncture blocked, restricted to each open set), `puncturedPlane_openChronology`,
  `puncturedPlane_not_glues`: `(1, 1) ≤ (2, 2)` in every open set holding both.
* **The history it carries** (DEC-309) — `hypothesis_a_needed`: hypothesis (a) of
  `prop:K_plongement_ordre`, the closedness of `J^±(x)`, cannot be dropped among precausalities with
  an open chronology.
* **The lemmas on `K^±` it needs**, copied on precausalities: `Precausality.mem_Kminus_singleton`,
  `Kplus_subset_Jplus`, `Kminus_subset_Jminus`, `OpenChronology.Iminus_subset_Kminus`,
  `OpenChronology.Iplus_subset_Kplus`, `mem_closure_Jminus_of_Kminus_subset`,
  `mem_closure_Jplus_of_Kplus_subset`, `Jminus_subset_closure_Iminus_of_pushUp`,
  `Jplus_subset_closure_Iplus_of_pushUp`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `puncturedPlane` as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |
| the lemmas on `K^±`: a causality | ⚠ weakened: a precausality; `OpenChronology` where axiom (c) is used |

## SCOPE (disclosed)

* **`hypothesis_a_needed` says nothing about causalities that glue.** The remark's sentence is about
  topological spacetimes. The causality of the monotone curves of `ℝ² ∖ {0}`, which glues, has the
  same relations in `M`, which are all that the statement reads:
  `puncturedPlaneCurve_hypothesis_a_needed` (`Causal.PuncturedPlaneCurve`).
* The plane itself (`PuncturedPlane`, `R`, `S`, `exists_shift`, `xm`, `xp`, `tendsto_shift`) names no
  causality and is used from `Causal.LinesReachable`.
* `Causal.GluingModels.puncturedPlane_not_minimal` and `Causal.puncturedPlane_not_absolutelyMinimal`
  are one statement; both names are kept.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u

/-! ### `K^±` of a precausality -/

namespace Precausality

variable {M : Type u} [TopologicalSpace M] {P : Precausality M} {U : Opens M} {A : Set M} {p x y : M}

theorem mem_Kminus_singleton : y ∈ P.Kminus U {p} ↔ ∀ u : ℕ → M, Tendsto u atTop (𝓝 p) →
    ∃ N : ℕ, y ∈ interiorWithin (P.Jminus U {p})
      (P.Jminus U {p} ∩ ⋂ n ≥ N, P.Jminus U {u n}) :=
  mem_Kplus_singleton (P := P.dual)

theorem Kplus_subset_Jplus : P.Kplus U A ⊆ P.Jplus U A := by
  intro y hy
  obtain ⟨p, hp, hy⟩ := mem_Kplus.1 hy
  obtain ⟨N, hN⟩ := hy (fun _ => p) tendsto_const_nhds
  have : y ∈ P.Jplus U {p} := interiorWithin_subset_left hN
  exact Precausality.Jplus_mono (singleton_subset_iff.2 hp) this

theorem Kminus_subset_Jminus : P.Kminus U A ⊆ P.Jminus U A :=
  Kplus_subset_Jplus (P := P.dual)

/-- If the chronological relation of `M` is open in `M × M`, then `I^-(p) ⊂ K^-(p)`. -/
theorem OpenChronology.Iminus_subset_Kminus (hP : P.OpenChronology)
    (hO : IsOpen {z : M × M | P.lt ⊤ z.1 z.2}) :
    P.Iminus ⊤ {p} ⊆ P.Kminus ⊤ {p} := by
  intro w hw
  have hwp : P.lt ⊤ w p := by simpa using hw
  obtain ⟨O, hO', Q, hQ, hOQ⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds (show (w, p) ∈ _ from hwp))
  rw [mem_Kminus_singleton]
  intro v hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually hQ)
  refine ⟨N, mem_interiorWithin_of_mem_nhds (by simpa using hP.le_of_lt hwp) ?_⟩
  refine mem_of_superset hO' fun a ha => ⟨?_, ?_⟩
  · have : P.lt ⊤ a p := hOQ (show (a, p) ∈ O ×ˢ Q from ⟨ha, mem_of_mem_nhds hQ⟩)
    simpa using hP.le_of_lt this
  · simp only [mem_iInter]
    intro n hn
    have : P.lt ⊤ a (v n) := hOQ (show (a, v n) ∈ O ×ˢ Q from ⟨ha, hN n hn⟩)
    simpa using hP.le_of_lt this

/-- If the chronological relation of `M` is open in `M × M`, then `I^+(p) ⊂ K^+(p)`. -/
theorem OpenChronology.Iplus_subset_Kplus (hP : P.OpenChronology)
    (hO : IsOpen {z : M × M | P.lt ⊤ z.1 z.2}) :
    P.Iplus ⊤ {p} ⊆ P.Kplus ⊤ {p} :=
  hP.dual.Iminus_subset_Kminus (hO.preimage continuous_swap)

/-- `rem:K_plongement_hypotheses`: "without (a) one only gets `x ∈ cl J^-(y)`". -/
theorem mem_closure_Jminus_of_Kminus_subset (hK : P.Jminus ⊤ {x} ⊆ closure (P.Kminus ⊤ {x}))
    (h : P.Kminus ⊤ {x} ⊆ P.Kminus ⊤ {y}) : x ∈ closure (P.Jminus ⊤ {y}) := by
  have hx : x ∈ P.Jminus ⊤ {x} := by simpa using P.le_refl (U := ⊤) (x := x) trivial
  exact closure_mono (h.trans Kminus_subset_Jminus) (hK hx)

/-- `rem:K_plongement_hypotheses`, the `K^+` form: one only gets `y ∈ cl J^+(x)`. -/
theorem mem_closure_Jplus_of_Kplus_subset (hK : P.Jplus ⊤ {y} ⊆ closure (P.Kplus ⊤ {y}))
    (h : P.Kplus ⊤ {y} ⊆ P.Kplus ⊤ {x}) : y ∈ closure (P.Jplus ⊤ {x}) :=
  mem_closure_Jminus_of_Kminus_subset (P := P.dual) hK h

/-- `rem:K_plongement_hypotheses`, "(b) is where push-up enters": with push-up, `I^-(x)` is dense
in `J^-(x)` as soon as every point of `J^-(x)` is strongly tarentin in the past. -/
theorem Jminus_subset_closure_Iminus_of_pushUp (hU : P.PushUp)
    (hZ : P.Jminus ⊤ {x} ⊆ P.Zminus) : P.Jminus ⊤ {x} ⊆ closure (P.Iminus ⊤ {x}) := by
  intro z hz
  have hzx : P.le ⊤ z x := by simpa using hz
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨w, hw, hwN⟩ := hZ hz N hN
  have hwz : P.lt ⊤ w z := by simpa using hw
  exact ⟨w, hwN, by simpa using ((pushUp_iff.1 hU) ⊤).1 hwz hzx⟩

theorem Jplus_subset_closure_Iplus_of_pushUp (hU : P.PushUp)
    (hZ : P.Jplus ⊤ {x} ⊆ P.Zplus) : P.Jplus ⊤ {x} ⊆ closure (P.Iplus ⊤ {x}) := by
  have hU' : P.dual.PushUp := by
    rw [pushUp_iff] at hU ⊢
    intro U a b c
    exact ⟨fun h₁ h₂ => (hU U).2 h₂ h₁, fun h₁ h₂ => (hU U).1 h₂ h₁⟩
  exact Jminus_subset_closure_Iminus_of_pushUp (P := P.dual) hU' hZ

end Precausality

namespace NoGluing

open Causal.PuncturedPlane (R S R_refl R_trans S_trans S_R isOpen_S isOpen_S_right isOpen_S_left
  exists_shift xm xp tendsto_shift)

/-! ### The object -/

/-- The **punctured null plane**, a precausality: on an open `U`, the restriction to `U` of the
product order with the null rays through the puncture blocked. It has an open chronology
(`puncturedPlane_openChronology`) and does not glue (`puncturedPlane_not_glues`). -/
def puncturedPlane : Precausality PuncturedPlane :=
  Precausality.ofRelation R S R_refl R_trans S_trans

/-- The punctured null plane has an open chronology: it is a causality but for gluing. -/
theorem puncturedPlane_openChronology : puncturedPlane.OpenChronology :=
  Precausality.ofRelation_openChronology S_R isOpen_S_right isOpen_S_left

/-! ### It does not glue -/

/-- **The punctured null plane is not absolutely minimal**: `(1, 1) ≤ (2, 2)` in every open set
containing both. -/
theorem GluingModels.puncturedPlane_not_minimal : ¬ puncturedPlane.AbsolutelyMinimal := by
  let p : PuncturedPlane := ⟨(1, 1), by simp⟩
  let q : PuncturedPlane := ⟨(2, 2), by simp⟩
  have hne : p ≠ q := fun h => by
    have := congrArg (fun z : PuncturedPlane => z.1.1) h
    norm_num [p, q] at this
  have hR : R p q := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [p, q]
  exact Causal.GluingModels.not_absolutelyMinimal_of_le_of_ne hne fun V hp hq => ⟨hp, hq, hR⟩

theorem puncturedPlane_not_absolutelyMinimal : ¬ puncturedPlane.AbsolutelyMinimal :=
  GluingModels.puncturedPlane_not_minimal

/-- **The punctured null plane does not glue** (DEC-167). -/
theorem puncturedPlane_not_glues : ¬ puncturedPlane.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal puncturedPlane_not_absolutelyMinimal

theorem GluingModels.puncturedPlane_not_hereditary :
    ¬ ∀ W, puncturedPlane.AbsolutelyMinimalOn W := puncturedPlane_not_glues

/-! ### `rem:K_plongement_hypotheses`: (a) cannot be dispensed with -/

namespace PuncturedPlane

variable {p q : PuncturedPlane}

@[simp] theorem le_top_iff : puncturedPlane.le ⊤ p q ↔ R p q := by
  simp [puncturedPlane, Precausality.ofRelation]

@[simp] theorem lt_top_iff : puncturedPlane.lt ⊤ p q ↔ S p q := by
  simp [puncturedPlane, Precausality.ofRelation]

theorem isOpen_lt : IsOpen {z : PuncturedPlane × PuncturedPlane | puncturedPlane.lt ⊤ z.1 z.2} := by
  simpa using isOpen_S

/-- Every point of the punctured null plane is strongly tarentin in the past. -/
theorem mem_Zminus (z : PuncturedPlane) : z ∈ puncturedPlane.Zminus := by
  intro N hN
  obtain ⟨v, hvN, δ, hδ, h1, h2⟩ := exists_shift z hN (Or.inr rfl)
  refine ⟨v, ?_, hvN⟩
  rw [Precausality.mem_Iminus_singleton, lt_top_iff]
  exact ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩

/-- Every point of the punctured null plane is strongly tarentin in the future. -/
theorem mem_Zplus (z : PuncturedPlane) : z ∈ puncturedPlane.Zplus := by
  intro N hN
  obtain ⟨v, hvN, δ, hδ, h1, h2⟩ := exists_shift z hN (Or.inl rfl)
  refine ⟨v, ?_, hvN⟩
  rw [Precausality.mem_Iplus_singleton, lt_top_iff]
  exact ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩

theorem pushUp : puncturedPlane.PushUp := by
  rw [Precausality.pushUp_iff]
  intro U a b c
  refine ⟨fun h₁ h₂ => ⟨h₁.1, h₂.2.1, ?_⟩, fun h₁ h₂ => ⟨h₁.1, h₂.2.1, ?_⟩⟩
  · exact ⟨h₁.2.2.1.trans_le h₂.2.2.1, h₁.2.2.2.trans_le h₂.2.2.2.1⟩
  · exact ⟨h₁.2.2.1.trans_lt h₂.2.2.1, h₁.2.2.2.1.trans_lt h₂.2.2.2⟩

theorem isCausal : puncturedPlane.IsCausal := by
  intro p q hpq hqp
  rw [le_top_iff] at hpq hqp
  exact Subtype.ext (Prod.ext (le_antisymm hpq.1 hqp.1) (le_antisymm hpq.2.1 hqp.2.1))

/-- Hypothesis (b) of `prop:K_plongement_ordre` holds at every point, for the past. -/
theorem hypothesis_b_minus (x : PuncturedPlane) :
    puncturedPlane.Jminus ⊤ {x} ⊆ closure (puncturedPlane.Kminus ⊤ {x}) :=
  (Precausality.Jminus_subset_closure_Iminus_of_pushUp pushUp fun z _ => mem_Zminus z).trans
    (closure_mono (puncturedPlane_openChronology.Iminus_subset_Kminus isOpen_lt))

/-- Hypothesis (b) of `prop:K_plongement_ordre` holds at every point, for the future. -/
theorem hypothesis_b_plus (x : PuncturedPlane) :
    puncturedPlane.Jplus ⊤ {x} ⊆ closure (puncturedPlane.Kplus ⊤ {x}) :=
  (Precausality.Jplus_subset_closure_Iplus_of_pushUp pushUp fun z _ => mem_Zplus z).trans
    (closure_mono (puncturedPlane_openChronology.Iplus_subset_Kplus isOpen_lt))

theorem not_le_xm_xp : ¬ puncturedPlane.le ⊤ xm xp := by
  rw [le_top_iff]
  rintro ⟨-, -, h, -⟩
  exact h ⟨rfl, rfl, by norm_num [xm], by norm_num [xp]⟩

theorem Kminus_xm_subset : puncturedPlane.Kminus ⊤ {xm} ⊆ puncturedPlane.Kminus ⊤ {xp} := by
  intro z hz
  have hne : ∀ n : ℕ, ((-1 : ℝ) + (-1) * (1 / ((n : ℝ) + 1)), (0 : ℝ) + (-1) * (1 / ((n : ℝ) + 1)))
      ≠ 0 := fun n h => by
    have := congrArg Prod.snd h
    simp only [Prod.snd_zero, zero_add, neg_mul, one_mul, neg_eq_zero] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨N, hN⟩ := Precausality.mem_Kminus_singleton.1 hz _
    (tendsto_shift (-1) 0 (-1) hne xm.2)
  have hmem := interiorWithin_subset hN
  simp only [mem_inter_iff, mem_iInter] at hmem
  have hzq := hmem.2 N le_rfl
  rw [Precausality.mem_Jminus_singleton, le_top_iff] at hzq
  have hε : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨h1, h2, -, -⟩ := hzq
  refine puncturedPlane_openChronology.Iminus_subset_Kminus isOpen_lt ?_
  rw [Precausality.mem_Iminus_singleton, lt_top_iff]
  refine ⟨?_, ?_⟩
  · show z.1.1 < 1
    have : z.1.1 ≤ -1 + -1 * (1 / ((N : ℝ) + 1)) := h1
    linarith
  · show z.1.2 < 0
    have : z.1.2 ≤ 0 + -1 * (1 / ((N : ℝ) + 1)) := h2
    linarith

theorem Kplus_xp_subset : puncturedPlane.Kplus ⊤ {xp} ⊆ puncturedPlane.Kplus ⊤ {xm} := by
  intro z hz
  have hne : ∀ n : ℕ, ((1 : ℝ) + 1 * (1 / ((n : ℝ) + 1)), (0 : ℝ) + 1 * (1 / ((n : ℝ) + 1)))
      ≠ 0 := fun n h => by
    have := congrArg Prod.snd h
    simp only [Prod.snd_zero, zero_add, one_mul] at this
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨N, hN⟩ := Precausality.mem_Kplus_singleton.1 hz _
    (tendsto_shift 1 0 1 hne xp.2)
  have hmem := interiorWithin_subset hN
  simp only [mem_inter_iff, mem_iInter] at hmem
  have hzq := hmem.2 N le_rfl
  rw [Precausality.mem_Jplus_singleton, le_top_iff] at hzq
  have hε : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
  obtain ⟨h1, h2, -, -⟩ := hzq
  refine puncturedPlane_openChronology.Iplus_subset_Kplus isOpen_lt ?_
  rw [Precausality.mem_Iplus_singleton, lt_top_iff]
  refine ⟨?_, ?_⟩
  · show (-1 : ℝ) < z.1.1
    have : 1 + 1 * (1 / ((N : ℝ) + 1)) ≤ z.1.1 := h1
    linarith
  · show (0 : ℝ) < z.1.2
    have : 0 + 1 * (1 / ((N : ℝ) + 1)) ≤ z.1.2 := h2
    linarith

end PuncturedPlane

open PuncturedPlane in
/-- `rem:K_plongement_hypotheses`: **(a) is needed**, among precausalities with an open chronology.
The punctured null plane is causal,
hypothesis (b) of `prop:K_plongement_ordre` holds at every point for both signs, the causal past
of `(1,0)` is not closed (it misses `(-1,0)`, which is in its closure), and both implications of
`prop:K_plongement_ordre` fail at the pair `(-1,0)`, `(1,0)`. -/
theorem hypothesis_a_needed :
    puncturedPlane.OpenChronology ∧ puncturedPlane.IsCausal ∧
      (∀ x, puncturedPlane.Jplus ⊤ {x} ⊆ closure (puncturedPlane.Kplus ⊤ {x})) ∧
      (∀ x, puncturedPlane.Jminus ⊤ {x} ⊆ closure (puncturedPlane.Kminus ⊤ {x})) ∧
      xm ∈ closure (puncturedPlane.Jminus ⊤ {xp}) ∧ xm ∉ puncturedPlane.Jminus ⊤ {xp} ∧
      ¬ IsClosed (puncturedPlane.Jminus ⊤ {xp}) ∧
      puncturedPlane.Kminus ⊤ {xm} ⊆ puncturedPlane.Kminus ⊤ {xp} ∧
      puncturedPlane.Kplus ⊤ {xp} ⊆ puncturedPlane.Kplus ⊤ {xm} ∧
      ¬ puncturedPlane.le ⊤ xm xp := by
  have hcl : xm ∈ closure (puncturedPlane.Jminus ⊤ {xp}) :=
    Precausality.mem_closure_Jminus_of_Kminus_subset (hypothesis_b_minus xm) Kminus_xm_subset
  have hnot : xm ∉ puncturedPlane.Jminus ⊤ {xp} := by
    rw [Precausality.mem_Jminus_singleton]; exact not_le_xm_xp
  refine ⟨puncturedPlane_openChronology, isCausal, hypothesis_b_plus, hypothesis_b_minus, hcl, hnot, fun h => ?_,
    Kminus_xm_subset, Kplus_xp_subset, not_le_xm_xp⟩
  rw [h.closure_eq] at hcl
  exact hnot hcl

end NoGluing

end Causal
