import Causal.Chains
import Causal.NoGluing.Morphisms

/-!
# The order of a linearly ordered space as a precausality, and the chain maps it reads

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). Not marked: `def:causal_chain` — `ETT.tex:329`.

> A causal chain is an embedding $c:(X,\leq) \rightarrow M$ where $(X,\leq)$ is linearly ordered
> and endowed with the order topology, and where $c$ is a causal morphism. (`ETT.tex:331`)

* **`NoGluing.linearCausality X`** — `x ≤_W y` iff `x ≤ y` and `[x, y] ⊆ W`, no chronology: a
  precausality. It has an open chronology, and in the order topology it glues iff the closed intervals of
  `X` are connected: both are in `NoGluing.ChainsLinearGluing`.
* **The chain maps**, whose definition names it: `Precausality.IsCausalChainMap`, and
  `NoGluing.Causality.IsCausalChainMap`, its case for a causality, with the four theorems of
  `Causal.Chains` on it. The general forms are proved for any precausality.
* **The copied predicates**, each `Causal.Precausality.X`, word for word `Causal.Causality.X`, with a
  bridge `Causality.x_iff_toPrecausality` (`Iff.rfl`): `IsCausalChain`, `IsMaximalChain`,
  `chainPreorder`, `DedekindComplete`, `CausallyComplete`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` linearly ordered, with the order topology | ✓ carried by the chain maps; `linearCausality` asks a topology only |
| a causality `C` on the target | ⚠ weakened: any precausality, except in `isCausalChainMap_real_iff` |
| (1) ⇒ (2) | as in `Causal.Chains`: `X` conditionally complete, densely ordered |

## SCOPE (disclosed)

* The readings (a)–(d) are those of `Causal.Chains`, unchanged.
* **This module imports `Causal.Chains` and `Causal.NoGluing.Morphisms` only**, because
  `Causal.ChainsCurves` (`Causality.CausalCurveIn.isCausalChain_range`) uses the chain maps: when the
  old `linearCausality` is deleted, `Causal.ChainsCurves` imports this module, so it must stay
  below it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology

universe u v

/-! ### The precausality of a linearly ordered space -/

/-- `def:causal_chain` (1), reading (a): the precausality carried by a linearly ordered space
`(X, ≤)`: `x ≤_W y` iff `x ≤ y` and `[x, y] ⊆ W`; no chronological relation. -/
def NoGluing.linearCausality (X : Type v) [LinearOrder X] [TopologicalSpace X] :
    Precausality X where
  le W x y := x ≤ y ∧ Icc x y ⊆ (W : Set X)
  lt _ _ _ := False
  le_mem_left h := h.2 (left_mem_Icc.2 h.1)
  le_mem_right h := h.2 (right_mem_Icc.2 h.1)
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨le_rfl, by simpa using hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Icc_subset_Icc_union_Icc.trans (union_subset h₁.2 h₂.2)⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, fun _ hz => h (h'.2 hz)⟩
  lt_mono _ _ _ h' := h'

@[simp] theorem NoGluing.linearCausality_le {X : Type v} [LinearOrder X] [TopologicalSpace X]
    {W : Opens X} {x y : X} :
    (NoGluing.linearCausality X).le W x y ↔ x ≤ y ∧ Icc x y ⊆ (W : Set X) := Iff.rfl

/-- On `ℝ` the precausality of the order is that of the lightlike line, which glues. -/
theorem NoGluing.linearCausality_real :
    NoGluing.linearCausality ℝ = lightlikeLine.toPrecausality := rfl

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

/-! ### The chains of a precausality -/

section Defs

variable (P : Precausality M)

/-- `def:causal_chain` (1): an embedding `c : X → M`, `X` linearly ordered with the order
topology, which is a causal morphism, read as a weak morphism from `NoGluing.linearCausality X`. -/
structure IsCausalChainMap {X : Type v} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
    (c : X → M) : Prop where
  isEmbedding : IsEmbedding c
  weakMorphism : WeakMorphism (NoGluing.linearCausality X) P c

/-- `def:causal_chain` (2): "for every `x ∈ S` and every neighbourhood `U` of `x` there exists a
neighbourhood `V ⊂ U` of `x` such that `S ∩ V` is totally ordered for `≤_V`." `V` is open. -/
def IsCausalChain (S : Set M) : Prop :=
  ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V : Opens M, x ∈ V ∧ (V : Set M) ⊆ U ∧
    ∀ y ∈ S ∩ V, ∀ z ∈ S ∩ V, P.le V y z ∨ P.le V z y

/-- `def:maximal_chain`: maximal for the inclusion among causal chains. -/
def IsMaximalChain (S : Set M) : Prop := Maximal P.IsCausalChain S

/-- The preorder `≤_M` induced on a subset `S`, reading (d) of `Causal.Chains`. -/
@[reducible] def chainPreorder (S : Set M) : Preorder S where
  le a b := P.le ⊤ a b
  le_refl a := P.le_refl (show (a : M) ∈ (⊤ : Opens M) from trivial)
  le_trans _ _ _ := P.le_trans

/-- Reading (d) of "Dedekind-complete" (`MR1631533`): for the preorder `≤_M` induced on `S`,
every non-empty subset bounded above has a least upper bound. -/
def DedekindComplete (S : Set M) : Prop :=
  letI := P.chainPreorder S
  ∀ A : Set S, A.Nonempty → BddAbove A → ∃ s, IsLUB A s

/-- `def:causally_complete`: every maximal causal chain is Dedekind-complete. -/
def CausallyComplete : Prop := ∀ S : Set M, P.IsMaximalChain S → P.DedekindComplete S

end Defs

variable {P : Precausality M}

/-- `DedekindComplete`, unfolded. -/
theorem dedekindComplete_iff {S : Set M} :
    P.DedekindComplete S ↔ ∀ A : Set S, A.Nonempty → (∃ b : S, ∀ a ∈ A, P.le ⊤ a b) →
      ∃ s : S, (∀ a ∈ A, P.le ⊤ a s) ∧ ∀ b : S, (∀ a ∈ A, P.le ⊤ a b) → P.le ⊤ s b :=
  Iff.rfl

/-! ### Chain maps and subset chains -/

section ChainMaps

variable {X : Type v} [TopologicalSpace X]

/-- The core of (1) ⇒ (2): along a weak morphism from a conditionally complete, densely ordered
`X`, two points whose segment is mapped into the open set `V` are related by `≤_V`. The
generalisation of `CurveOn.rel_of_lt` from `ℝ` to `X`, by a supremum argument. -/
theorem WeakMorphism.le_of_Icc_subset [ConditionallyCompleteLinearOrder X]
    [DenselyOrdered X]
    [OrderTopology X] {c : X → M} (hc : WeakMorphism (NoGluing.linearCausality X) P c) {V : Opens M}
    {y z : X} (hyz : y ≤ z) (hV : ∀ s ∈ Icc y z, c s ∈ V) : P.le V (c y) (c z) := by
  set T : Set X := {s | s ∈ Icc y z ∧ ∀ s' ∈ Icc y s, P.le V (c y) (c s')} with hT
  have hyT : y ∈ T := ⟨⟨le_rfl, hyz⟩, fun s' hs' => by
    have : s' = y := le_antisymm hs'.2 hs'.1
    subst this; exact P.le_refl (hV _ ⟨le_rfl, hyz⟩)⟩
  have hTne : T.Nonempty := ⟨y, hyT⟩
  have hTbdd : BddAbove T := ⟨z, fun s hs => hs.1.2⟩
  have hym : y ≤ sSup T := le_csSup hTbdd hyT
  have hmz : sSup T ≤ z := csSup_le hTne fun s hs => hs.1.2
  obtain ⟨N, hmN, -, hle, -⟩ := hc.local_mono (sSup T) V (hV _ ⟨hym, hmz⟩)
  have hN : (N : Set X) ∈ 𝓝 (sSup T) := N.isOpen.mem_nhds hmN
  obtain ⟨p, hpT, hpN⟩ : ∃ p ∈ T, Icc p (sSup T) ⊆ N := by
    rcases hym.eq_or_lt with h | h
    · refine ⟨y, hyT, ?_⟩
      rw [← h, Icc_self]
      exact singleton_subset_iff.2 (h ▸ hmN)
    · obtain ⟨l, hlm, hl⟩ := exists_Ioc_subset_of_mem_nhds hN ⟨y, h⟩
      obtain ⟨p, hpT, hlp⟩ := exists_lt_of_lt_csSup hTne hlm
      exact ⟨p, hpT, fun s hs => hl ⟨hlp.trans_le hs.1, hs.2⟩⟩
  have key : ∀ q, sSup T ≤ q → q ≤ z → Icc p q ⊆ N → q ∈ T := by
    intro q hmq hqz hpq
    refine ⟨⟨hym.trans hmq, hqz⟩, fun s' hs' => ?_⟩
    by_cases hs'p : s' ≤ p
    · exact hpT.2 s' ⟨hs'.1, hs'p⟩
    · have hps' : p ≤ s' := (not_le.1 hs'p).le
      have h1 : P.le V (c y) (c p) := hpT.2 p ⟨hpT.1.1, le_rfl⟩
      have h2 : P.le V (c p) (c s') := hle ⟨hps', (Icc_subset_Icc_right hs'.2).trans hpq⟩
      exact P.le_trans h1 h2
  have hmT : sSup T ∈ T := key _ le_rfl hmz hpN
  rcases hmz.eq_or_lt with h | h
  · have := hmT.2 (sSup T) ⟨hym, le_rfl⟩
    rwa [h] at this
  · exfalso
    obtain ⟨u, hmu, hu⟩ := exists_Ico_subset_of_mem_nhds hN ⟨z, h⟩
    obtain ⟨q, hmq, hq⟩ := exists_between (lt_min hmu h)
    have hpq : Icc p q ⊆ N := by
      intro s hs
      by_cases hsm : s ≤ sSup T
      · exact hpN ⟨hs.1, hsm⟩
      · exact hu ⟨(not_le.1 hsm).le, hs.2.trans_lt (hq.trans_le (min_le_left _ _))⟩
    have hqT : q ∈ T := key q hmq.le (hq.trans_le (min_le_right _ _)).le hpq
    exact absurd (le_csSup hTbdd hqT) (not_le.2 hmq)

/-- `def:causal_chain`, (1) ⇒ (2): the image of a chain map from a conditionally complete,
densely ordered `X` (an interval of `ℝ`, say) is a subset chain. -/
theorem IsCausalChainMap.isCausalChain_range [ConditionallyCompleteLinearOrder X]
    [DenselyOrdered X] [OrderTopology X] {c : X → M} (hc : P.IsCausalChainMap c) :
    P.IsCausalChain (range c) := by
  rintro _ ⟨t, rfl⟩ U hU
  let U₀ : Opens M := ⟨interior U, isOpen_interior⟩
  have htU₀ : c t ∈ U₀ := mem_interior_iff_mem_nhds.2 hU
  have hs : IsOpen (c ⁻¹' (U₀ : Set M)) := U₀.isOpen.preimage hc.isEmbedding.continuous
  have hWopen : IsOpen (ordConnectedComponent (c ⁻¹' (U₀ : Set M)) t) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [ordConnectedComponent_eq (mem_ordConnectedComponent.1 hx)]
    exact ordConnectedComponent_mem_nhds.2 (hs.mem_nhds (ordConnectedComponent_subset hx))
  obtain ⟨O, hO, hOW⟩ := hc.isEmbedding.isInducing.isOpen_iff.1 hWopen
  have hmemW : ∀ {r}, r ∈ ordConnectedComponent (c ⁻¹' (U₀ : Set M)) t ↔ c r ∈ O := by
    intro r; rw [← hOW]; rfl
  let V : Opens M := ⟨O, hO⟩ ⊓ U₀
  have htW : t ∈ ordConnectedComponent (c ⁻¹' (U₀ : Set M)) t :=
    self_mem_ordConnectedComponent.2 htU₀
  refine ⟨V, ⟨hmemW.1 htW, htU₀⟩, fun x hx => interior_subset hx.2, ?_⟩
  have hsub : ∀ {a b}, c a ∈ V → c b ∈ V → ∀ r ∈ Icc a b, c r ∈ V := by
    intro a b ha hb r hr
    have hrW : r ∈ ordConnectedComponent (c ⁻¹' (U₀ : Set M)) t :=
      (inferInstance : OrdConnected (ordConnectedComponent (c ⁻¹' (U₀ : Set M)) t)).out
        (hmemW.2 ha.1) (hmemW.2 hb.1) hr
    exact ⟨hmemW.1 hrW, (ordConnectedComponent_subset hrW : r ∈ c ⁻¹' (U₀ : Set M))⟩
  rintro _ ⟨⟨y, rfl⟩, hyV⟩ _ ⟨⟨z, rfl⟩, hzV⟩
  rcases le_total y z with h | h
  · exact Or.inl (hc.weakMorphism.le_of_Icc_subset h (hsub hyV hzV))
  · exact Or.inr (hc.weakMorphism.le_of_Icc_subset h (hsub hzV hyV))

/-- `def:causal_chain`, (2) ⇒ (1): a subset chain `S = range e`, where `e : X → M` is an
embedding of a linearly ordered space with the order topology whose order is reflected by `≤_M`,
is the image of a chain map: `e` is one. -/
theorem isCausalChainMap_of_isCausalChain [LinearOrder X] [OrderTopology X] {e : X → M}
    (he : IsEmbedding e) (hS : P.IsCausalChain (range e))
    (hrefl : ∀ x y, P.le ⊤ (e x) (e y) → x ≤ y) : P.IsCausalChainMap e := by
  refine ⟨he, he.continuous, fun x U hxU => ?_⟩
  obtain ⟨V, hxV, hVU, htot⟩ := hS (e x) ⟨x, rfl⟩ U (U.isOpen.mem_nhds hxU)
  refine ⟨⟨e ⁻¹' V, V.isOpen.preimage he.continuous⟩, hxV, fun y hy => hVU hy, ?_,
    fun _ _ h => h.elim⟩
  rintro y z ⟨hyz, hsub⟩
  have hy : e y ∈ V := hsub (left_mem_Icc.2 hyz)
  have hz : e z ∈ V := hsub (right_mem_Icc.2 hyz)
  rcases htot _ ⟨⟨y, rfl⟩, hy⟩ _ ⟨⟨z, rfl⟩, hz⟩ with h | h
  · exact P.le_mono (show V ≤ U from hVU) h
  · have hzy : z ≤ y := hrefl z y (P.le_mono le_top h)
    have : y = z := le_antisymm hyz hzy
    subst this
    exact P.le_refl (hVU hy)

end ChainMaps

end Precausality

/-! ### The bridges -/

namespace Causality

variable (C : Causality M)

theorem isCausalChain_iff_toPrecausality (S : Set M) :
    C.IsCausalChain S ↔ C.toPrecausality.IsCausalChain S := Iff.rfl

theorem isMaximalChain_iff_toPrecausality (S : Set M) :
    C.IsMaximalChain S ↔ C.toPrecausality.IsMaximalChain S := Iff.rfl

theorem chainPreorder_eq_toPrecausality (S : Set M) :
    C.chainPreorder S = C.toPrecausality.chainPreorder S := rfl

theorem dedekindComplete_iff_toPrecausality (S : Set M) :
    C.DedekindComplete S ↔ C.toPrecausality.DedekindComplete S := Iff.rfl

theorem causallyComplete_iff_toPrecausality :
    C.CausallyComplete ↔ C.toPrecausality.CausallyComplete := Iff.rfl

end Causality

/-! ### The chain maps of a causality -/

namespace NoGluing

variable {C : Causality M}

/-- `Causality.IsCausalChainMap`, restated: its source is the precausality
`NoGluing.linearCausality X`. -/
def Causality.IsCausalChainMap (C : Causality M) {X : Type v} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (c : X → M) : Prop :=
  C.toPrecausality.IsCausalChainMap c

theorem Causality.IsCausalChainMap.isEmbedding {X : Type v} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {c : X → M} (h : Causality.IsCausalChainMap C c) : IsEmbedding c :=
  Precausality.IsCausalChainMap.isEmbedding h

theorem Causality.IsCausalChainMap.weakMorphism {X : Type v} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {c : X → M} (h : Causality.IsCausalChainMap C c) :
    (linearCausality X).WeakMorphism C.toPrecausality c :=
  Precausality.IsCausalChainMap.weakMorphism h

section ChainMaps

variable {X : Type v} [TopologicalSpace X]

/-- `Precausality.WeakMorphism.le_of_Icc_subset`, into a causality. -/
theorem WeakMorphism.le_of_Icc_subset [ConditionallyCompleteLinearOrder X] [DenselyOrdered X]
    [OrderTopology X] {c : X → M} (hc : (linearCausality X).WeakMorphism C.toPrecausality c)
    {V : Opens M} {y z : X} (hyz : y ≤ z) (hV : ∀ s ∈ Icc y z, c s ∈ V) : C.le V (c y) (c z) :=
  Precausality.WeakMorphism.le_of_Icc_subset hc hyz hV

/-- `def:causal_chain`, (1) ⇒ (2): the image of a chain map from a conditionally complete,
densely ordered `X` (an interval of `ℝ`, say) is a subset chain. -/
theorem Causality.IsCausalChainMap.isCausalChain_range [ConditionallyCompleteLinearOrder X]
    [DenselyOrdered X] [OrderTopology X] {c : X → M} (hc : Causality.IsCausalChainMap C c) :
    C.IsCausalChain (range c) :=
  Precausality.IsCausalChainMap.isCausalChain_range hc

/-- `def:causal_chain`, (2) ⇒ (1): a subset chain `S = range e`, where `e : X → M` is an
embedding of a linearly ordered space with the order topology whose order is reflected by `≤_M`,
is the image of a chain map: `e` is one. -/
theorem Causality.isCausalChainMap_of_isCausalChain [LinearOrder X] [OrderTopology X] {e : X → M}
    (he : IsEmbedding e) (hS : C.IsCausalChain (range e))
    (hrefl : ∀ x y, C.le ⊤ (e x) (e y) → x ≤ y) : Causality.IsCausalChainMap C e :=
  Precausality.isCausalChainMap_of_isCausalChain he hS hrefl

end ChainMaps

/-- Chain maps from `ℝ` are the injective DEC-6 causal curves: embeddings which are future causal
curves of `M` over every segment. -/
theorem Causality.isCausalChainMap_real_iff {c : ℝ → M} :
    Causality.IsCausalChainMap C c ↔ IsEmbedding c ∧ ∀ a b, C.CausalCurveOn ⊤ c a b :=
  ⟨fun h => ⟨h.isEmbedding, Causal.weakMorphism_lightlikeLine_iff.1
      ((lightlikeLine.weakMorphism_iff_toPrecausality C c).2 h.weakMorphism)⟩,
    fun h => ⟨h.1, (lightlikeLine.weakMorphism_iff_toPrecausality C c).1
      (Causal.weakMorphism_lightlikeLine_iff.2 h.2)⟩⟩

/-- The identity of `ℝ` is a chain map into the timelike line. -/
theorem timelikeLine_isCausalChainMap_id :
    Causality.IsCausalChainMap timelikeLine (id : ℝ → ℝ) :=
  ⟨IsEmbedding.id, continuous_id, fun _ U hx =>
    ⟨U, hx, mapsTo_id _, fun _ _ h => h, fun _ _ h => h.elim⟩⟩

/-- The identity of `ℝ` is not a chain map into the spacelike line. -/
theorem spacelikeLine_not_isCausalChainMap_id :
    ¬ Causality.IsCausalChainMap spacelikeLine (id : ℝ → ℝ) := by
  intro h
  obtain ⟨V, h0V, -, hle, -⟩ := h.weakMorphism.local_mono 0 ⊤ trivial
  obtain ⟨l, u, hl, hu, hlu⟩ := exists_Ioo_subset_opens h0V
  have h' : spacelikeLine.le ⊤ 0 (u / 2) :=
    hle ⟨by linarith, fun r hr => hlu ⟨by linarith [hr.1], by linarith [hr.2]⟩⟩
  have := h'.1
  linarith

end NoGluing

end Causal
