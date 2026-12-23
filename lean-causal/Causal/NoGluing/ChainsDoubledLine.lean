import Causal.GluingModels.Tools
import Causal.Chains
import Causal.NoGluing.Curves
import Causal.NoGluing.Morphisms

/-!
# The doubled line as a precausality, and a causality with a time function which is not causal

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `defi:fonction_temps` — `ETT.tex:1028`.

> A time function $T$ on $M$ is a morphism of topological spacetimes
> $(M,\leq,\ll)\xrightarrow{~~T~~}(\RR,\leq,<)$. (`defi:fonction_temps`, `ETT.tex:1028`)

* **`NoGluing.doubledLine`** — `ℝ × Bool` with `p ≤_U q` iff `p = q ∈ U`, or `p.1 ≤ q.1` and the two
  fibres over `[p.1, q.1]` lie in `U`: a precausality with an open chronology which does not glue, with a
  time function (`doubledLine_isTimeFunction_fst`) and not causal (`doubledLine_not_isCausal`),
  conjoined in `doubledLine_separates_isTimeFunction`.
* **`NoGluing.exists_isTimeFunction_not_isCausal`** — there is a **causality**, which glues, with a time
  function and not causal. This is `Causal.exists_isTimeFunction_not_isCausal` on `ℝ × ℝ` instead of
  `ℝ × Bool`; its first witness, the doubled line, does not glue.
* **The new witness**, `NoGluing.twoWayFibres`, on `ℝ × ℝ`: `p ≤_U q` iff `p.1 = q.1` and the vertical
  segment from `p` to `q` lies in `U`, in either direction; no chronology. It is causally arc-connected
  (`twoWayFibresPre_causallyArcConnected`), so it glues (`twoWayFibresPre_glues`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| time function: a morphism to `(ℝ, ≤, <)` | ✓ carried (`IsTimeFunction`, DEC-10) |
| the spacetime is a causality | ✓ in `exists_isTimeFunction_not_isCausal`; restated (precausality) for the doubled line |

## SCOPE (disclosed)

* `twoWayFibres` is not in the old library: it is added so that a statement about causalities, which the
  ladder and a binder cite, stays one. The old statement, on `ℝ × Bool`, follows from
  `doubledLine_separates_isTimeFunction` (`NoGluing.AgreementChains`). When the field `glues` exists it takes `twoWayFibresPre_glues`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

open Set TopologicalSpace Topology Relation

/-! ### The doubled line -/

/-- The doubled line `ℝ × Bool`: `p ≤_U q` iff `p = q ∈ U`, or `p.1 ≤ q.1` and the two fibres
over `[p.1, q.1]` lie in `U`;
no chronology. It has an open chronology (`doubledLine_openChronology`) and does not glue
(`doubledLine_not_glues`). -/
def doubledLine : Precausality (ℝ × Bool) where
  le U p q := (p = q ∧ p ∈ U) ∨ (p.1 ≤ q.1 ∧ Icc p.1 q.1 ×ˢ (univ : Set Bool) ⊆ U)
  lt _ _ _ := False
  le_mem_left h := by
    rcases h with ⟨-, hp⟩ | ⟨hpq, hsub⟩
    · exact hp
    · exact hsub ⟨left_mem_Icc.2 hpq, trivial⟩
  le_mem_right h := by
    rcases h with ⟨rfl, hp⟩ | ⟨hpq, hsub⟩
    · exact hp
    · exact hsub ⟨right_mem_Icc.2 hpq, trivial⟩
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans := @fun U p q r h₁ h₂ => by
    rcases h₁ with ⟨rfl, -⟩ | ⟨h1, s1⟩
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | ⟨h2, s2⟩
      · exact Or.inr ⟨h1, s1⟩
      · refine Or.inr ⟨h1.trans h2, fun z hz => ?_⟩
        rcases le_total z.1 q.1 with hz' | hz'
        · exact s1 ⟨⟨hz.1.1, hz'⟩, hz.2⟩
        · exact s2 ⟨⟨hz', hz.1.2⟩, hz.2⟩
  lt_trans h _ := h
  le_mono := @fun U V hVU p q h' => by
    rcases h' with ⟨rfl, hp⟩ | ⟨h1, s1⟩
    · exact Or.inl ⟨rfl, hVU hp⟩
    · exact Or.inr ⟨h1, fun z hz => hVU (s1 hz)⟩
  lt_mono _ _ _ h' := h'

theorem doubledLine_isTimeFunction_fst : doubledLine.IsTimeFunction Prod.fst := by
  refine (⟨continuous_fst, isOpenMap_fst, ?_, fun _ _ _ _ _ h => h.elim⟩ :
    doubledLine.StrongMorphism timelikeLine.toPrecausality Prod.fst)
  intro O V hV p q hpq
  rcases hpq with ⟨rfl, hp⟩ | ⟨h1, s1⟩
  · have hp' : p ∈ (V : Set (ℝ × Bool)) := hp
    rw [hV] at hp'
    exact ⟨le_rfl, by simpa using hp'⟩
  · refine ⟨h1, fun z hz => ?_⟩
    have hz' : ((z, true) : ℝ × Bool) ∈ (V : Set (ℝ × Bool)) := s1 ⟨hz, trivial⟩
    rw [hV] at hz'
    exact hz'

theorem doubledLine_not_isCausal : ¬ doubledLine.IsCausal := by
  intro h
  have hle : ∀ b b' : Bool, doubledLine.le ⊤ ((0 : ℝ), b) ((0 : ℝ), b') :=
    fun _ _ => Or.inr ⟨le_rfl, fun _ _ => trivial⟩
  have := h (hle false true) (hle true false)
  simp at this

theorem doubledLine_openChronology : doubledLine.OpenChronology where
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [doubledLine]
  isOpen_lt_left _ _ := by simp [doubledLine]

/-- **The doubled line is not absolutely minimal**: `(0, true) ≤ (0, false)` in `ℝ × Bool`, and
over the cover by the two sheets `ℝ × {b}` every step is trivial. -/
theorem GluingModels.doubledLine_not_minimal : ¬ doubledLine.AbsolutelyMinimal := by
  intro h
  let sheet : Bool → Opens (ℝ × Bool) := fun b =>
    ⟨univ ×ˢ {b}, isOpen_univ.prod (isOpen_discrete _)⟩
  have hS : ∀ z ∈ (⊤ : Opens (ℝ × Bool)), ∃ O ∈ range sheet, z ∈ O :=
    fun z _ => ⟨sheet z.2, mem_range_self _, ⟨trivial, rfl⟩⟩
  have hc := ((Precausality.absolutelyMinimal_iff.1 h) _ hS ⊤ le_rfl (0, true) (0, false)).1
    (Or.inr ⟨le_rfl, fun _ _ => trivial⟩)
  have step : ∀ a b, (∃ O ∈ range sheet, doubledLine.le (⊤ ⊓ O) a b) → a = b := by
    rintro a b ⟨_, ⟨c, rfl⟩, hab⟩
    rcases hab with ⟨rfl, -⟩ | ⟨hab, hsub⟩
    · rfl
    · exfalso
      have h1 := (hsub (show ((a.1, true) : ℝ × Bool) ∈ Icc a.1 b.1 ×ˢ (univ : Set Bool) from
        ⟨left_mem_Icc.2 hab, mem_univ _⟩)).2
      have h2 := (hsub (show ((a.1, false) : ℝ × Bool) ∈ Icc a.1 b.1 ×ˢ (univ : Set Bool) from
        ⟨left_mem_Icc.2 hab, mem_univ _⟩)).2
      have e1 : true = c := h1.2
      have e2 : false = c := h2.2
      exact Bool.noConfusion (e1.trans e2.symm)
  have := eq_of_transGen_eq step hc
  exact Bool.noConfusion (congrArg Prod.snd this)

theorem doubledLine_not_glues : ¬ doubledLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimal GluingModels.doubledLine_not_minimal

theorem GluingModels.doubledLine_not_hereditary : ¬ ∀ W, doubledLine.AbsolutelyMinimalOn W :=
  doubledLine_not_glues

/-- **The doubled line**: a precausality with an open chronology, which does not glue, with a time
function in the sense of `defi:fonction_temps`, and not causal. -/
theorem doubledLine_separates_isTimeFunction :
    doubledLine.OpenChronology ∧ ¬ doubledLine.Glues ∧ doubledLine.IsTimeFunction Prod.fst ∧
      ¬ doubledLine.IsCausal :=
  ⟨doubledLine_openChronology, doubledLine_not_glues, doubledLine_isTimeFunction_fst,
    doubledLine_not_isCausal⟩

/-! ### A causality with a time function which is not causal -/

/-- The precausality of `twoWayFibres`: `p ≤_U q` iff `p.1 = q.1` and the vertical segment between them
lies in `U`; no chronology. -/
def twoWayFibresPre : Precausality (ℝ × ℝ) where
  le U p q := p.1 = q.1 ∧ ∀ z ∈ uIcc p.2 q.2, (p.1, z) ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2 _ left_mem_uIcc
  le_mem_right := @fun U p q h => by
    have := h.2 _ right_mem_uIcc
    rwa [h.1] at this
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl := @fun U p hp => ⟨rfl, fun z hz => by
    rw [uIcc_self, mem_singleton_iff] at hz
    subst hz
    exact hp⟩
  le_trans := @fun U p q r h₁ h₂ => ⟨h₁.1.trans h₂.1, fun z hz => by
    rcases uIcc_subset_uIcc_union_uIcc (b := q.2) hz with hz | hz
    · exact h₁.2 z hz
    · rw [h₁.1]; exact h₂.2 z hz⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, fun z hz => h (h'.2 z hz)⟩
  lt_mono _ _ _ h' := h'

/-- Two points of one fibre are joined by the segment between them. -/
theorem twoWayFibresPre_causalCurveOn_segment {U : Opens (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : twoWayFibresPre.le U p q) :
    twoWayFibresPre.CausalCurveOn U (fun t => (p.1, p.2 + t * (q.2 - p.2))) 0 1 := by
  have hcont : Continuous fun t : ℝ => ((p.1, p.2 + t * (q.2 - p.2)) : ℝ × ℝ) := by fun_prop
  refine ⟨fun t ht => h.2 _ ?_, fun t _ N _ htN => ?_⟩
  · rcases le_total p.2 q.2 with hpq | hpq
    · rw [uIcc_of_le hpq]
      constructor <;> nlinarith [ht.1, ht.2]
    · rw [uIcc_of_ge hpq]
      constructor <;> nlinarith [ht.1, ht.2]
  · obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 ((N.isOpen.preimage hcont).mem_nhds htN)
    refine ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ⟨rfl, fun z hz => ?_⟩⟩
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc (f := fun t => p.2 + t * (q.2 - p.2))
      (a := s) (b := s') (by fun_prop) hz
    rw [uIcc_of_le h2.le] at hr
    exact hsub ⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩

theorem twoWayFibresPre_causallyArcConnected : twoWayFibresPre.CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun h => ⟨_, twoWayFibresPre_causalCurveOn_segment h, by simp, ?_⟩, ?_⟩,
    ⟨fun h => h.elim, ?_⟩⟩
  · exact Prod.ext h.1 (by simp)
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, -, -⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

theorem twoWayFibresPre_glues : twoWayFibresPre.Glues := fun _ =>
  Precausality.CausallyArcConnectedOn.absolutelyMinimalOn fun U _ =>
    twoWayFibresPre_causallyArcConnected U le_top

/-- **A causality whose fibres are run both ways**: `p ≤_U q` iff `p.1 = q.1` and the vertical segment
between them lies in `U`; no chronology. It glues (`twoWayFibresPre_glues`). -/
def twoWayFibres : Causality (ℝ × ℝ) where
  toPrecausality := twoWayFibresPre
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp [twoWayFibresPre]
  isOpen_lt_left _ _ := by simp [twoWayFibresPre]

theorem twoWayFibres_isTimeFunction_fst : twoWayFibres.IsTimeFunction Prod.fst := by
  refine (⟨continuous_fst, isOpenMap_fst, ?_, fun _ _ _ _ _ h => h.elim⟩ :
    Causal.StrongMorphism twoWayFibres timelikeLine Prod.fst)
  intro O V hV p q hpq
  have hp : p ∈ (V : Set (ℝ × ℝ)) := twoWayFibres.le_mem_left hpq
  rw [hV] at hp
  refine ⟨hpq.1.le, ?_⟩
  rw [← hpq.1, Icc_self]
  exact singleton_subset_iff.2 hp

theorem twoWayFibres_not_isCausal : ¬ twoWayFibres.IsCausal := by
  intro h
  have := h (x := (0, 0)) (y := (0, 1)) ⟨rfl, fun _ _ => trivial⟩ ⟨rfl, fun _ _ => trivial⟩
  exact zero_ne_one (congrArg Prod.snd this)

/-- **A time function in the sense of `defi:fonction_temps` does not make the causality causal**:
it is non-decreasing along `≤`, not strictly increasing. The witness, `twoWayFibres`, glues. -/
theorem exists_isTimeFunction_not_isCausal :
    ∃ (C : Causality (ℝ × ℝ)) (T : ℝ × ℝ → ℝ), C.Glues ∧ C.IsTimeFunction T ∧ ¬ C.IsCausal :=
  ⟨twoWayFibres, Prod.fst, twoWayFibresPre_glues, twoWayFibres_isTimeFunction_fst,
    twoWayFibres_not_isCausal⟩

end NoGluing

end Causal
