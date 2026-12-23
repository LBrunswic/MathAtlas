import Causal.Morphism
import Causal.LinesReachable
import Mathlib.Topology.Order.T5

/-!
# Causal chains, maximal chains, causal connectedness and causal completeness

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `linearCausality`, `linearCausality_le`,
`linearCausality_real`, `Causality.IsCausalChainMap`, `Causality.IsCausalChainMap.isEmbedding`,
`Causality.IsCausalChainMap.weakMorphism`, `WeakMorphism.le_of_Icc_subset`,
`Causality.IsCausalChainMap.isCausalChain_range`, `Causality.isCausalChainMap_of_isCausalChain`,
`Causality.isCausalChainMap_real_iff`, `timelikeLine_isCausalChainMap_id`,
`spacelikeLine_not_isCausalChainMap_id`, in `Causal.NoGluing.ChainsLinear`; `bowtie`, `bowtie_le`,
`bowtie_isCausalChain`, `bowtie_isMaximalChain_univ`, `bowtie_isCausal`, `bowtie_causallyCompact`,
`bowtie_not_causallyComplete`, `not_causallyCompact_imp_causallyComplete`, `totalLine`,
`totalLine_le`, `totalLine_isCausalChain`, `totalLine_causallyComplete`,
`totalLine_not_causallyCompact`, `fan`, `fan_le`, `fan_isCausal`, `fan_isCausalChain`,
`fan_not_causallyCompact`, `fan_causallyComplete`, `not_causallyComplete_imp_causallyCompact`, in
`Causal.NoGluing.ChainsOfRelation`. Where the text below calls one of them a causality, read a
precausality with an open chronology.

`def:causal_chain` — `ETT.tex:329`. `def:maximal_chain` — `ETT.tex:334`.
`def:causally_connected` — `ETT.tex:337`. `def:causally_complete` — `ETT.tex:353`.
`rem:causal_completeness_slightly_weaker` — `ETT.tex:356`.
None is marked: each definition rests on a reading (SCOPE (a)–(d)). Of the remark ("compact ⇒
complete, and not conversely"), the strictness half is confirmed for
precausalities (`fan`) and for a causality (`Causal.not_causallyCompleteOrder_imp_causallyCompact`,
maximal chains read as in DEC-21); the implication, in this file's reading of maximal chains, is refuted
for precausalities that do not glue only (`bowtie`) and is not settled in Lean for causalities. In
DEC-21's reading it holds on Hausdorff spaces (`Causality.CausallyCompact.causallyCompleteOrder`,
`Causal.ChainsOrderCompact`).

> A causal chain is an embedding $c:(X,\leq) \rightarrow M$ where $(X,\leq)$ is linearly ordered
> and endowed with the order topology, and where $c$ is a causal morphism. A subset $S\subset M$
> is a causal chain of $M$ if for every $x\in S$ and every neighbourhood $\U$ of $x$ there exists
> a neighbourhood $\V\subset \U$ of $x$ such that $S\cap \V$ is totally ordered for $\leq_\V$.

> A causal chain of $M$ is maximal if it is maximal for the inclusion among causal chains of $M$.

> $M$ is causally connected if for all $p,q\in M$ such that $p\leq_M q$ there exists a connected
> maximal causal chain from $p$ to $q$.

> $M$ is causally complete if every maximal causal chain is Dedekind-complete.

> Causal completeness is slightly weaker than causal compactness.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| (1) `c` an embedding | ✓ carried (`IsEmbedding`); DEC-6 drops injectivity for curves only |
| (1) `c` a causal morphism | ⚠ reading (a), OQ-12: `WeakMorphism` from `linearCausality X`, whose `≪` is empty and whose `≤_W` asks `Icc x y ⊆ W` |
| (1) ⇒ (2): the image of a chain map is a subset chain | ⚠ strengthened: `X` conditionally complete, densely ordered (`isCausalChain_range`) |
| (2) ⇒ (1) | ⚠ strengthened: `S = range e`, `e` an embedding of a linear order reflected by `≤_M` (`isCausalChainMap_of_isCausalChain`) |
| the remark, "compact ⇒ complete" | ✗ refuted for a precausality that does not glue only: `not_causallyCompact_imp_causallyComplete` (`bowtie`, `ofRelation`, kb/0014; causal, `T2`, second countable, not absolutely minimal); not settled in Lean for causalities (the last SCOPE item but one describes a witness) |
| the remark, "not conversely" (strictness) | ✓ confirmed for a precausality that does not glue: `not_causallyComplete_imp_causallyCompact` (`fan`, causal, `T2`, second countable) |

## SCOPE (disclosed)

* **(a)** `(X, ≤)` carries `linearCausality X`: `x ≤_W y` iff `x ≤ y` and `[x, y] ⊆ W`, `≪`
  empty; on `ℝ` it is the lightlike line (`linearCausality_real`), so a chain map from `ℝ` is an
  injective DEC-6 causal curve (`isCausalChainMap_real_iff`).
* **(b)** In (2) the neighbourhood `V` is read *open* (`≤_V` is indexed by open sets), `U` any
  neighbourhood. "Totally ordered" is read: any two points comparable for `≤_V`; antisymmetry
  is not asked (it is automatic in a causal spacetime, `≤_V ⊂ ≤_M`).
* **(c)** "A chain from `p` to `q`" is read: containing `p` and `q`.
* **(d)** "Dedekind-complete" is read for the preorder `≤_M` induced on `S` (`chainPreorder`):
  every non-empty subset bounded above has an `IsLUB`; the `IsGLB` half follows
  (`DedekindComplete.exists_isGLB`).
* **Findings.** In a `T1` space a maximal chain is dense (`IsMaximalChain.dense`), so there is
  none where every point has a neighbourhood `U` with two unrelated open sets for `≤_U` in each
  open subset (`not_isMaximalChain_of_hasUnrelatedOpensIn`): the spacelike line, and Lorentzian
  manifolds of dimension ≥ 2 (prose; for Minkowski space `ℝ^{1,n}`, `n ≥ 1`, it is the theorem
  `minkowski_not_isMaximalChain` of `Causal.Minkowski`). Their causal completeness is vacuous.
* **The remark's witnesses here are no causalities.** `bowtie` and `fan` are discrete, built with
  `Precausality.ofRelation` (kb/0014). On a discrete space an absolutely minimal causality has
  `≤` the diagonal and `≪` inside it (not necessarily empty: `diagonalCausality_lt`), hence is
  causally compact and complete (`AbsolutelyMinimalOn.causallyComplete_of_discrete`). A local
  witness — the two null lines through the origin of 1+1 Minkowski space — is described in the
  report and NOT formalized (not cheap).
* `diagonalCausality` is built on `diagonalPrecausality`, which glues on every space
  (`diagonalPrecausality_glues`; `docs/GLUING-DESIGN.md`, § 4, step 1).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u v

/-! ### The causality of a linearly ordered space -/

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable (C : Causality M)

/-! ### The definitions -/

/-- `def:causal_chain` (2): "for every `x ∈ S` and every neighbourhood `U` of `x` there exists a
neighbourhood `V ⊂ U` of `x` such that `S ∩ V` is totally ordered for `≤_V`." `V` is open. -/
def IsCausalChain (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V : Opens M, x ∈ V ∧ (V : Set M) ⊆ U ∧
    ∀ y ∈ S ∩ V, ∀ z ∈ S ∩ V, C.le V y z ∨ C.le V z y

/-- `def:maximal_chain`: maximal for the inclusion among causal chains. -/
def IsMaximalChain (S : Set M) : Prop := Maximal C.IsCausalChain S

/-- `def:causally_connected`, reading (c): for `p ≤_M q`, a connected maximal causal chain
containing `p` and `q`. -/
def CausallyConnected : Prop :=
  ∀ p q : M, C.le ⊤ p q → ∃ S : Set M, C.IsMaximalChain S ∧ IsConnected S ∧ p ∈ S ∧ q ∈ S

/-- The preorder `≤_M` induced on a subset `S`, reading (d). -/
@[reducible] def chainPreorder (S : Set M) : Preorder S where
  le a b := C.le ⊤ a b
  le_refl a := C.le_refl (show (a : M) ∈ (⊤ : Opens M) from trivial)
  le_trans _ _ _ := C.le_trans

/-- Reading (d) of "Dedekind-complete" (`MR1631533`): for the preorder `≤_M` induced on `S`,
every non-empty subset bounded above has a least upper bound. -/
def DedekindComplete (S : Set M) : Prop :=
  letI := C.chainPreorder S
  ∀ A : Set S, A.Nonempty → BddAbove A → ∃ s, IsLUB A s

/-- `def:causally_complete`: every maximal causal chain is Dedekind-complete. -/
def CausallyComplete : Prop := ∀ S : Set M, C.IsMaximalChain S → C.DedekindComplete S

variable {C}

/-- `DedekindComplete`, unfolded. -/
theorem dedekindComplete_iff {S : Set M} :
    C.DedekindComplete S ↔ ∀ A : Set S, A.Nonempty → (∃ b : S, ∀ a ∈ A, C.le ⊤ a b) →
      ∃ s : S, (∀ a ∈ A, C.le ⊤ a s) ∧ ∀ b : S, (∀ a ∈ A, C.le ⊤ a b) → C.le ⊤ s b :=
  Iff.rfl

/-- The other half of Dedekind completeness: a non-empty subset bounded below has a greatest
lower bound, the least upper bound of its lower bounds. Stated as the completeness of the
time-reversed preorder. -/
theorem DedekindComplete.dual {S : Set M} (h : C.DedekindComplete S) :
    C.dual.DedekindComplete S := by
  rw [dedekindComplete_iff] at h ⊢
  intro A hA hbdd
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨s, hs₁, hs₂⟩ := h {l | ∀ a ∈ A, C.le ⊤ l a} hbdd ⟨a₀, fun l hl => hl a₀ ha₀⟩
  exact ⟨s, fun a ha => hs₂ a fun l hl => hl a ha, fun b hb => hs₁ b hb⟩

/-- `DedekindComplete.exists_isGLB`, in mathlib's vocabulary. -/
theorem DedekindComplete.exists_isGLB {S : Set M} (h : C.DedekindComplete S) :
    letI := C.chainPreorder S
    ∀ A : Set S, A.Nonempty → BddBelow A → ∃ s, IsGLB A s :=
  h.dual

theorem dual_dedekindComplete {S : Set M} : C.dual.DedekindComplete S ↔ C.DedekindComplete S :=
  ⟨fun h => h.dual, fun h => h.dual⟩

theorem dual_isCausalChain {S : Set M} : C.dual.IsCausalChain S ↔ C.IsCausalChain S := by
  refine ⟨fun h x hx U hU => ?_, fun h x hx U hU => ?_⟩ <;>
  · obtain ⟨V, hxV, hVU, htot⟩ := h x hx U hU
    exact ⟨V, hxV, hVU, fun y hy z hz => (htot y hy z hz).symm⟩

theorem dual_isMaximalChain {S : Set M} : C.dual.IsMaximalChain S ↔ C.IsMaximalChain S := by
  have : C.dual.IsCausalChain = C.IsCausalChain := funext fun _ => propext dual_isCausalChain
  simp only [IsMaximalChain, this]

theorem dual_causallyConnected : C.dual.CausallyConnected ↔ C.CausallyConnected := by
  refine ⟨fun h p q hpq => ?_, fun h p q hpq => ?_⟩
  · obtain ⟨S, hS, hc, hq, hp⟩ := h q p hpq
    exact ⟨S, dual_isMaximalChain.1 hS, hc, hp, hq⟩
  · obtain ⟨S, hS, hc, hq, hp⟩ := h q p hpq
    exact ⟨S, dual_isMaximalChain.2 hS, hc, hp, hq⟩

theorem dual_causallyComplete : C.dual.CausallyComplete ↔ C.CausallyComplete :=
  ⟨fun h S hS => dual_dedekindComplete.1 (h S (dual_isMaximalChain.2 hS)),
    fun h S hS => dual_dedekindComplete.2 (h S (dual_isMaximalChain.1 hS))⟩

/-! ### First facts on subset chains -/

theorem isCausalChain_empty : C.IsCausalChain ∅ := fun _ h => h.elim

/-- A point is a causal chain. -/
theorem isCausalChain_singleton (x : M) : C.IsCausalChain {x} := by
  rintro y rfl U hU
  refine ⟨⟨interior U, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hU, interior_subset, ?_⟩
  rintro a ⟨rfl, -⟩ b ⟨rfl, hb⟩
  exact Or.inl (C.le_refl hb)

/-- A subset of a causal chain is a causal chain. -/
theorem IsCausalChain.mono {S T : Set M} (hS : C.IsCausalChain S) (hT : T ⊆ S) :
    C.IsCausalChain T := by
  intro x hx U hU
  obtain ⟨V, hxV, hVU, htot⟩ := hS x (hT hx) U hU
  exact ⟨V, hxV, hVU, fun y hy z hz => htot y ⟨hT hy.1, hy.2⟩ z ⟨hT hz.1, hz.2⟩⟩

/-- In a `T1` space a point outside the closure of a chain can be added to it. -/
theorem IsCausalChain.insert_of_notMem_closure [T1Space M] {S : Set M}
    (hS : C.IsCausalChain S) {z : M}
    (hz : z ∉ closure S) : C.IsCausalChain (insert z S) := by
  rintro x (rfl | hx) U hU
  · let V : Opens M :=
      ⟨interior U ∩ (closure S)ᶜ, isOpen_interior.inter isClosed_closure.isOpen_compl⟩
    refine ⟨V, ⟨mem_interior_iff_mem_nhds.2 hU, hz⟩, fun y hy => interior_subset hy.1, ?_⟩
    have key : ∀ y ∈ insert x S ∩ V, y = x := by
      rintro y ⟨rfl | hy, hyV⟩
      · rfl
      · exact absurd (subset_closure hy) hyV.2
    rintro y hy w hw
    rw [key y hy, key w hw]
    exact Or.inl (C.le_refl (show x ∈ V from ⟨mem_interior_iff_mem_nhds.2 hU, hz⟩))
  · have hxz : x ≠ z := fun h => hz (h ▸ subset_closure hx)
    obtain ⟨V, hxV, hVU, htot⟩ :=
      hS x hx (U ∩ {z}ᶜ) (Filter.inter_mem hU (isOpen_compl_singleton.mem_nhds hxz))
    refine ⟨V, hxV, fun y hy => (hVU hy).1, ?_⟩
    have key : ∀ y ∈ insert z S ∩ V, y ∈ S ∩ V := by
      rintro y ⟨rfl | hy, hyV⟩
      · exact absurd rfl (hVU hyV).2
      · exact ⟨hy, hyV⟩
    exact fun y hy w hw => htot y (key y hy) w (key w hw)

/-- **Finding.** In a `T1` space a maximal causal chain is dense. -/
theorem IsMaximalChain.dense [T1Space M] {S : Set M} (h : C.IsMaximalChain S) : Dense S := by
  intro z
  by_contra hz
  exact hz (subset_closure
    (h.2 (h.1.insert_of_notMem_closure hz) (subset_insert z S) (mem_insert z S)))

variable (C) in
/-- Every non-empty open subset of the open `U` contains two non-empty open sets with no `≤_U`
relation between their points. -/
def HasUnrelatedOpensIn (U : Opens M) : Prop :=
  ∀ O : Set M, IsOpen O → O.Nonempty → O ⊆ U → ∃ O₁ O₂ : Set M, IsOpen O₁ ∧ IsOpen O₂ ∧
    O₁.Nonempty ∧ O₂.Nonempty ∧ O₁ ⊆ O ∧ O₂ ⊆ O ∧
      ∀ a ∈ O₁, ∀ b ∈ O₂, ¬ C.le U a b ∧ ¬ C.le U b a

/-- **Finding.** If every point has an open neighbourhood `U` with `HasUnrelatedOpensIn U`, a
`T1` spacetime has no maximal causal chain: a maximal chain is dense, so it meets two unrelated
open sets inside the neighbourhood `V ⊂ U` where it is totally ordered, and `≤_V ⊂ ≤_U`. The
neighbourhoods are local, so no causality condition (no absence of loops) is used. -/
theorem not_isMaximalChain_of_hasUnrelatedOpensIn [T1Space M] [Nonempty M]
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ C.HasUnrelatedOpensIn U) (S : Set M) :
    ¬ C.IsMaximalChain S := by
  intro hS
  obtain ⟨s, hs⟩ := hS.dense.nonempty
  obtain ⟨U, hsU, hU⟩ := h s
  obtain ⟨V, hsV, hVU, htot⟩ := hS.1 s hs U (U.isOpen.mem_nhds hsU)
  obtain ⟨O₁, O₂, hO₁, hO₂, hne₁, hne₂, h₁, h₂, hun⟩ := hU V V.isOpen ⟨s, hsV⟩ hVU
  obtain ⟨a, ha, haS⟩ := hS.dense.inter_open_nonempty O₁ hO₁ hne₁
  obtain ⟨b, hb, hbS⟩ := hS.dense.inter_open_nonempty O₂ hO₂ hne₂
  have hVU' : V ≤ U := hVU
  rcases htot a ⟨haS, h₁ ha⟩ b ⟨hbS, h₂ hb⟩ with h' | h'
  · exact (hun a ha b hb).1 (C.le_mono hVU' h')
  · exact (hun a ha b hb).2 (C.le_mono hVU' h')

/-- The global form: two unrelated open sets for `≤_M` in every non-empty open set. -/
theorem not_isMaximalChain_of_hasUnrelatedOpensIn_top [T1Space M] [Nonempty M]
    (h : C.HasUnrelatedOpensIn ⊤) (S : Set M) : ¬ C.IsMaximalChain S :=
  not_isMaximalChain_of_hasUnrelatedOpensIn (fun _ => ⟨⊤, trivial, h⟩) S

end Causality

/-! ### The lines: the definitions are not empty, and not trivial -/

open Causality

/-- Every subset of the timelike line is a causal chain. -/
theorem timelikeLine_isCausalChain (S : Set ℝ) : timelikeLine.IsCausalChain S := by
  intro x _ U hU
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hU
  refine ⟨⟨Ioo l u, isOpen_Ioo⟩, ⟨hl, hu⟩, hlu, fun y hy z hz => ?_⟩
  rcases le_total y z with h | h
  · exact Or.inl ⟨h, Icc_subset_Ioo hy.2.1 hz.2.2⟩
  · exact Or.inr ⟨h, Icc_subset_Ioo hz.2.1 hy.2.2⟩

/-- The spacelike line is not a causal chain of itself (a point is, `isCausalChain_singleton`). -/
theorem spacelikeLine_not_isCausalChain_univ : ¬ spacelikeLine.IsCausalChain (univ : Set ℝ) := by
  intro h
  obtain ⟨V, h0V, -, htot⟩ := h 0 trivial univ Filter.univ_mem
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_Ioo_subset_opens h0V
  have hu2 : u / 2 ∈ (V : Set ℝ) := hlu ⟨by linarith, by linarith⟩
  rcases htot 0 ⟨trivial, h0V⟩ (u / 2) ⟨trivial, hu2⟩ with h' | h'
  · linarith [h'.1]
  · linarith [h'.1]

/-- The timelike line has exactly one maximal chain, the line. -/
theorem timelikeLine_isMaximalChain_iff {S : Set ℝ} :
    timelikeLine.IsMaximalChain S ↔ S = univ := by
  refine ⟨fun h => eq_univ_of_univ_subset (h.2 (timelikeLine_isCausalChain univ) (subset_univ S)),
    ?_⟩
  rintro rfl
  exact ⟨timelikeLine_isCausalChain univ, fun T _ _ => subset_univ T⟩

/-- **Finding.** The spacelike line has no maximal causal chain. -/
theorem spacelikeLine_not_isMaximalChain (S : Set ℝ) : ¬ spacelikeLine.IsMaximalChain S := by
  intro h
  obtain ⟨s, hs⟩ := h.dense.nonempty
  obtain ⟨V, hsV, -, htot⟩ := h.1 s hs univ Filter.univ_mem
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_Ioo_subset_opens hsV
  obtain ⟨y, hy, hyS⟩ := h.dense.inter_open_nonempty (Ioo s u) isOpen_Ioo ⟨(s + u) / 2,
    by linarith, by linarith⟩
  have hyV : y ∈ (V : Set ℝ) := hlu ⟨hl.trans hy.1, hy.2⟩
  rcases htot s ⟨hs, hsV⟩ y ⟨hyS, hyV⟩ with h' | h'
  · linarith [h'.1, hy.1]
  · linarith [h'.1, hy.1]

theorem timelikeLine_causallyConnected : timelikeLine.CausallyConnected := by
  exact fun _ _ _ => ⟨univ, timelikeLine_isMaximalChain_iff.2 rfl,
    ⟨univ_nonempty, PreconnectedSpace.isPreconnected_univ⟩, trivial,
    trivial⟩

theorem spacelikeLine_not_causallyConnected : ¬ spacelikeLine.CausallyConnected := by
  intro h
  obtain ⟨S, hS, -⟩ := h 0 0 ⟨rfl, trivial⟩
  exact spacelikeLine_not_isMaximalChain S hS

theorem timelikeLine_causallyComplete : timelikeLine.CausallyComplete := by
  intro S hS
  obtain rfl := timelikeLine_isMaximalChain_iff.1 hS
  rw [dedekindComplete_iff]
  rintro A ⟨a₀, ha₀⟩ ⟨b, hb⟩
  have hne : (Subtype.val '' A).Nonempty := ⟨a₀.1, a₀, ha₀, rfl⟩
  have hbdd : BddAbove (Subtype.val '' A) := ⟨b.1, by rintro _ ⟨a, ha, rfl⟩; exact (hb a ha).1⟩
  refine ⟨⟨sSup (Subtype.val '' A), trivial⟩, fun a ha => ⟨le_csSup hbdd ⟨a, ha, rfl⟩,
    fun _ _ => trivial⟩, fun b' hb' => ⟨csSup_le hne ?_, fun _ _ => trivial⟩⟩
  rintro _ ⟨a, ha, rfl⟩
  exact (hb' a ha).1

/-- The spacelike line has unrelated open sets everywhere, so
`not_isMaximalChain_of_hasUnrelatedOpensIn_top` gives `spacelikeLine_not_isMaximalChain` again. -/
theorem spacelikeLine_hasUnrelatedOpensIn_top : spacelikeLine.HasUnrelatedOpensIn ⊤ := by
  rintro O hO ⟨x, hx⟩ -
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds hx)
  refine ⟨Ioo l x, Ioo x u, isOpen_Ioo, isOpen_Ioo, ⟨(l + x) / 2, by linarith, by linarith⟩,
    ⟨(x + u) / 2, by linarith, by linarith⟩, fun z hz => hlu ⟨hz.1, hz.2.trans hu⟩,
    fun z hz => hlu ⟨hl.trans hz.1, hz.2⟩, fun a ha b hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · linarith [h.1, ha.2, hb.1]
  · linarith [h.1, ha.2, hb.1]

/-- The spacelike line is causally complete, vacuously. -/
theorem spacelikeLine_causallyComplete : spacelikeLine.CausallyComplete :=
  fun S hS => absurd hS (spacelikeLine_not_isMaximalChain S)

/-! ### `rem:causal_completeness_slightly_weaker`: refuted as read -/

/-- Four events: two in the past, `a₁, a₂`, two in the future, `b₁, b₂`. -/
inductive Bowtie
  | a₁ | a₂ | b₁ | b₂
  deriving DecidableEq

namespace Bowtie

instance : TopologicalSpace Bowtie := ⊥

instance : DiscreteTopology Bowtie := ⟨rfl⟩

/-- An enumeration. -/
def toFin : Bowtie → Fin 4
  | a₁ => 0 | a₂ => 1 | b₁ => 2 | b₂ => 3

instance : Finite Bowtie :=
  Finite.of_injective toFin fun x y h => by cases x <;> cases y <;> first | rfl | cases h

instance : SecondCountableTopology Bowtie := inferInstance

/-- A past event. -/
def IsPast : Bowtie → Prop
  | a₁ | a₂ => True
  | b₁ | b₂ => False

/-- The causal order: each past event precedes each future event. -/
def R (x y : Bowtie) : Prop := x = y ∨ (IsPast x ∧ ¬ IsPast y)

end Bowtie

/-! ### Why the bowtie does not glue: a causality on a discrete space is trivial -/

section Discrete

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

omit [TopologicalSpace M] in
/-- A chain of steps each of which is an equality is an equality. -/
theorem eq_of_transGen_eq {r : M → M → Prop} (hr : ∀ a b, r a b → a = b) {x y : M}
    (h : Relation.TransGen r x y) : x = y := by
  induction h with
  | single h => exact hr _ _ h
  | tail _ h ih => exact ih.trans (hr _ _ h)

/-- On a discrete space an absolutely minimal causality is trivial: `≤_U` is the diagonal of `U`
and `≪_U` is contained in it (the cover by points). `≪` need not be empty:
`diagonalCausality_lt`. -/
theorem AbsolutelyMinimalOn.eq_of_discrete [DiscreteTopology M]
    (h : C.AbsolutelyMinimalOn ⊤) {U : Opens M} {x y : M} :
    (C.le U x y → x = y) ∧ (C.lt U x y → x = y) := by
  let S : Set (Opens M) := range fun z : M => (⟨{z}, isOpen_discrete _⟩ : Opens M)
  have hS : ∀ z ∈ (⊤ : Opens M), ∃ O ∈ S, z ∈ O := fun z _ => ⟨_, ⟨z, rfl⟩, rfl⟩
  have key : ∀ (r : Opens M → M → M → Prop), (∀ {N : Opens M} {a b : M}, r N a b → a ∈ N) →
      (∀ {N : Opens M} {a b : M}, r N a b → b ∈ N) →
      ∀ a b, (∃ O ∈ S, r (U ⊓ O) a b) → a = b := by
    rintro r hl hr a b ⟨_, ⟨z, rfl⟩, hab⟩
    have ha : a = z := (hl hab).2
    have hb : b = z := (hr hab).2
    rw [ha, hb]
  obtain ⟨hle, hlt⟩ := h S hS U le_top x y
  exact ⟨fun hxy => eq_of_transGen_eq (key _ C.le_mem_left C.le_mem_right) (hle hxy),
    fun hxy => eq_of_transGen_eq (key _ C.lt_mem_left C.lt_mem_right) (hlt hxy)⟩

/-- A causality whose relation `≤_M` is contained in the diagonal is causally compact. -/
theorem causallyCompact_of_le_top_eq (h : ∀ x y, C.le ⊤ x y → x = y) : C.CausallyCompact := by
  intro p q
  have hsub : C.diamond ⊤ p q ⊆ {p} := fun z hz => (h p z (mem_diamond.1 hz).1).symm
  exact (subsingleton_singleton.anti hsub).isCompact

/-- A causality whose relation `≤_M` is contained in the diagonal is causally complete. -/
theorem causallyComplete_of_le_top_eq (h : ∀ x y, C.le ⊤ x y → x = y) : C.CausallyComplete := by
  intro S _
  rw [dedekindComplete_iff]
  rintro A ⟨a₀, ha₀⟩ ⟨b, hb⟩
  refine ⟨b, hb, fun b' hb' => ?_⟩
  have h₁ : (a₀ : M) = b := h _ _ (hb a₀ ha₀)
  have h₂ : (a₀ : M) = b' := h _ _ (hb' a₀ ha₀)
  rw [← h₁, ← h₂]
  exact C.le_refl trivial

theorem AbsolutelyMinimalOn.causallyCompact_of_discrete [DiscreteTopology M]
    (h : C.AbsolutelyMinimalOn ⊤) : C.CausallyCompact :=
  causallyCompact_of_le_top_eq fun _ _ hxy => (AbsolutelyMinimalOn.eq_of_discrete h).1 hxy

theorem AbsolutelyMinimalOn.causallyComplete_of_discrete [DiscreteTopology M]
    (h : C.AbsolutelyMinimalOn ⊤) : C.CausallyComplete :=
  causallyComplete_of_le_top_eq fun _ _ hxy => (AbsolutelyMinimalOn.eq_of_discrete h).1 hxy

end Discrete

/-- The precausality of `diagonalCausality`. -/
def diagonalPrecausality (M : Type u) [TopologicalSpace M] : Precausality M where
  le U x y := x ∈ U ∧ y ∈ U ∧ x = y
  lt U x y := x ∈ U ∧ y ∈ U ∧ x = y
  le_mem_left h := h.1
  le_mem_right h := h.2.1
  lt_mem_left h := h.1
  lt_mem_right h := h.2.1
  le_refl hx := ⟨hx, hx, rfl⟩
  le_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  lt_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  le_mono h _ _ h' := ⟨h h'.1, h h'.2.1, h'.2.2⟩
  lt_mono h _ _ h' := ⟨h h'.1, h h'.2.1, h'.2.2⟩

/-- **The diagonal glues**, on any space: the gluing of `diagonalCausality`. -/
theorem diagonalPrecausality_glues (M : Type u) [TopologicalSpace M] :
    (diagonalPrecausality M).Glues := by
  intro W S hS V hV x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩ <;>
  · obtain ⟨hx, -, rfl⟩ := hxy
    obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
    exact Relation.TransGen.single ⟨O, hO, ⟨hx, hxO⟩, ⟨hx, hxO⟩, rfl⟩

/-- On a discrete space, the causality whose two relations are the diagonal. -/
def diagonalCausality (M : Type u) [TopologicalSpace M] [DiscreteTopology M] : Causality M where
  toPrecausality := diagonalPrecausality M
  le_of_lt h := h
  isOpen_lt_right _ _ := isOpen_discrete _
  isOpen_lt_left _ _ := isOpen_discrete _
  glues := diagonalPrecausality_glues M

theorem diagonalCausality_toPrecausality (M : Type u) [TopologicalSpace M] [DiscreteTopology M] :
    (diagonalCausality M).toPrecausality = diagonalPrecausality M := rfl

/-- `diagonalCausality` is absolutely minimal. -/
theorem diagonalCausality_absolutelyMinimalOn (M : Type u) [TopologicalSpace M]
    [DiscreteTopology M] : (diagonalCausality M).AbsolutelyMinimalOn ⊤ :=
  diagonalPrecausality_glues M ⊤

/-- In `diagonalCausality` every point is chronologically related to itself: on a discrete space
an absolutely minimal `≪` is contained in the diagonal, not necessarily empty. -/
theorem diagonalCausality_lt (M : Type u) [TopologicalSpace M] [DiscreteTopology M] (x : M) :
    (diagonalCausality M).lt ⊤ x x :=
  ⟨trivial, trivial, rfl⟩

/-! A causal witness for the converse: the fan on `ℕ`, discrete, where `0` precedes and `1`
follows every event, the others being pairwise unrelated. -/

/-- The order of the fan. -/
def fanRel (x y : ℕ) : Prop := x = y ∨ x = 0 ∨ y = 1

end Causal
