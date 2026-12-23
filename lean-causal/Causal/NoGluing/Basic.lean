import Causal.CauchyExtension
import Causal.ChronalTarentin
import Causal.CurvesExtend
import Causal.GluingGeneric.Basic

/-!
# Precausalities with an open chronology: the predicates of a causality, one level below

Programme target `T-abs-gluing-retype` (`programme/roadmap.toml`; DEC-167, DEC-308, DEC-309; the
design is `lean-causal/docs/GLUING-DESIGN.md`, §§ 2–4). No label of `ETT.tex` is certified by this
file. ETT-layer imports only, no model, no metric notion.

> The objects that do not glue are restated as statements about precausalities. Their findings are
> kept as history and none is retired. (DEC-309, `lean-causal/docs/GLUING-DESIGN.md:14`)

* **`Precausality.OpenChronology`** — axiom (c) and the openness of `I^±_U(x)`: what a `Causality`
  has besides being a precausality (`Causality.openChronology`), and all it has until its gluing
  field exists.
* **The copied predicates**, each `Causal.Precausality.X`, word for word `Causal.Causality.X`, with
  the bridge `Causality.x_iff_toPrecausality` (`Iff.rfl`), or `Causality.X_eq_toPrecausality` (`rfl`)
  for a set or a topology: `CausallyPlain`, `PushUp`, `PushUpOn`, `LocallyPushUp`, `diamond`,
  `openDiamond`, `CausallyCompact`, `alexandrovTopology`, `IsCausal`, `CausallyConvexIn`,
  `StronglyCausal`, `StronglyCausalOpen`, `Tarentin`, `CausallyOpenFuture`, `CausallyOpenFutureOn`,
  `CausallyOpen`, `LocallyCausallyOpenFuture`, `LocallyCausallyOpen`, `Zplus`, `Zminus`,
  `GloballyHyperbolic`, `GloballyHyperbolicOn`, `ChronalFutureNeighbours`, `ChronalPastNeighbours`,
  `ChronalNeighbours`, `HasChronalNeighbour`, `HasChronalNeighbourEverywhere`,
  `NonemptyChronalCones`, `HasTimeFunction`.
* **`Precausality.ofRelation`** — the restrictions to the open sets of one global pair of relations,
  its open chronology (`ofRelation_openChronology`), its plainness (`ofRelation_causallyPlain`), and
  its gluing: on a Hausdorff space it glues only on the diagonal
  (`ofRelation_absolutelyMinimalOn_all_iff`, `ofRelation_absolutelyMinimal_iff`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| axiom (c) and the openness of `≪` (`defi:causalite`, `ETT.tex:237`) | ✓ the hypothesis `P.OpenChronology`, asked only where it is used |
| gluing (DEC-167) | not assumed: it is `P.Glues`, which the objects of `Causal.NoGluing` refute |
| `ofRelation`: `S ⊂ R` with open sections | ⚠ moved from the definition to `ofRelation_openChronology` |

## SCOPE (disclosed)

* The curve predicates are in `NoGluing.Curves`, the morphisms in `NoGluing.Morphisms`, the reachable
  sets and measures in `NoGluing.Measures`.
* Only what the restated theorems use is copied. The general theorems of the library stay on
  `Causality`; the few lemmas below repeat the proofs of their originals.
* `Precausality.ofRelation` takes neither `S ⊂ R` nor the openness of the sections: they are not
  needed for a precausality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u v

variable {M : Type u} [TopologicalSpace M]

/-! ### A precausality with an open chronology -/

/-- **What `defi:causalite` asks of a precausality besides gluing**: axiom (c) and the openness of
the chronological futures and pasts. A `Causality` is a precausality with it
(`Causality.openChronology`); once `Causality` has its gluing field (DEC-167, DEC-308) it is a
precausality with `OpenChronology` and `Glues`. The objects of `Causal.NoGluing` satisfy it and do
not glue. -/
structure Precausality.OpenChronology (P : Precausality M) : Prop where
  /-- (c), in relational form. -/
  le_of_lt : ∀ {U : Opens M} {x y : M}, P.lt U x y → P.le U x y
  /-- `I^+_U(x)` is open. -/
  isOpen_lt_right : ∀ (U : Opens M) (x : M), IsOpen {y | P.lt U x y}
  /-- `I^-_U(x)` is open. -/
  isOpen_lt_left : ∀ (U : Opens M) (x : M), IsOpen {y | P.lt U y x}

/-- The precausality of a causality has an open chronology. -/
theorem Causality.openChronology (C : Causality M) : C.toPrecausality.OpenChronology :=
  ⟨C.le_of_lt, C.isOpen_lt_right, C.isOpen_lt_left⟩

namespace Precausality

/-- Time reversal keeps an open chronology. -/
theorem OpenChronology.dual {P : Precausality M} (h : P.OpenChronology) : P.dual.OpenChronology :=
  ⟨fun h' => h.le_of_lt h', h.isOpen_lt_left, h.isOpen_lt_right⟩

theorem dual_openChronology {P : Precausality M} : P.dual.OpenChronology ↔ P.OpenChronology :=
  ⟨fun h => h.dual, fun h => h.dual⟩

/-- A precausality not absolutely minimal on `M` does not glue. -/
theorem not_glues_of_not_absolutelyMinimal {P : Precausality M} (h : ¬ P.AbsolutelyMinimal) :
    ¬ P.Glues := fun h' => h (absolutelyMinimal_iff.2 (h' ⊤))

/-- A precausality not absolutely minimal on some open set does not glue. -/
theorem not_glues_of_not_absolutelyMinimalOn {P : Precausality M} {W : Opens M}
    (h : ¬ P.AbsolutelyMinimalOn W) : ¬ P.Glues := fun h' => h (h' W)

/-! ### The predicates, copied word for word -/

section Defs

variable (P : Precausality M)

/-- `defi:causalement_plat`. "A topological spacetime `M` is *causally plain* if for every open
subset `U` of `M` and every `A ⊂ U`, `Int(J^±_U(A)) ⊂ closure(I^±_U(A))`." -/
def CausallyPlain : Prop :=
  ∀ (U : Opens M) (A : Set M),
    interior (P.Jplus U A) ⊆ closure (P.Iplus U A) ∧
    interior (P.Jminus U A) ⊆ closure (P.Iminus U A)

/-- `defi:pushup`. "`M` has the *push-up property* if for every open subset `U` of `M` and every
`x ∈ U`, `J^±_U(I^±_U(x)) ⊂ I^±_U(x)` and `I^±_U(J^±_U(x)) ⊂ I^±_U(x)`." -/
def PushUp : Prop :=
  ∀ (U : Opens M) (x : M),
    (P.Jplus U (P.Iplus U {x}) ⊆ P.Iplus U {x} ∧ P.Jminus U (P.Iminus U {x}) ⊆ P.Iminus U {x}) ∧
    (P.Iplus U (P.Jplus U {x}) ⊆ P.Iplus U {x} ∧ P.Iminus U (P.Jminus U {x}) ⊆ P.Iminus U {x})

/-- `def:diamonds`. "`J_U(p,q) := J^-_U(q) ∩ J^+_U(p)`, the full diamond from `p` to `q`." -/
def diamond (U : Opens M) (p q : M) : Set M := P.Jminus U {q} ∩ P.Jplus U {p}

/-- `def:diamonds`. "`\ring J_U(p,q) := Int(J_U(p,q))`, the open diamond from `p` to `q`." -/
def openDiamond (U : Opens M) (p q : M) : Set M := interior (P.diamond U p q)

/-- `def:causally_compact`. "`M` is causally compact if the diamond `J(p,q)` is compact for all
`p, q ∈ M`." -/
def CausallyCompact : Prop := ∀ p q : M, IsCompact (P.diamond ⊤ p q)

/-- `def:alexandrov_topology`. "The Alexandrov topology on `M` is the topology generated by the
open diamonds of `M`." Not mathlib's `AlexandrovDiscrete`, which is unrelated. -/
@[reducible] def alexandrovTopology : TopologicalSpace M :=
  TopologicalSpace.generateFrom {S | ∃ p q : M, S = P.openDiamond ⊤ p q}

/-- `def:causal_spacetime`. "A topological spacetime is causal if the relation `≤_M` is an order
relation on `M`": antisymmetry, reflexivity and transitivity being axiom (a). -/
def IsCausal : Prop := ∀ ⦃x y : M⦄, P.le ⊤ x y → P.le ⊤ y x → x = y

/-- `defi:convexite_causale`, for an arbitrary subset `V` of the open `U`: "`V` is causally
convex in `U` if for all `p, q ∈ V` the full diamond `J_U(p,q)` is contained in `V`." -/
def CausallyConvexIn (V : Set M) (U : Opens M) : Prop :=
  V ⊆ U ∧ ∀ p ∈ V, ∀ q ∈ V, P.diamond U p q ⊆ V

/-- `def:strongly_causal_spacetime`, *neighbourhood* read as not necessarily open: "for every
`p ∈ M` and every neighbourhood `U` of `p` there exists a neighbourhood `V ⊂ U` of `p` which is
causally convex in `M`." -/
def StronglyCausal : Prop :=
  ∀ (p : M), ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ P.CausallyConvexIn V ⊤

/-- `def:strongly_causal_spacetime`, with `V` open as `defi:convexite_causale` has it. -/
def StronglyCausalOpen : Prop :=
  ∀ (p : M), ∀ U ∈ 𝓝 p, ∃ V : Opens M, p ∈ V ∧ (V : Set M) ⊆ U ∧ P.CausallyConvexIn V ⊤

/-- `def:tarentin_spacetime`. "`M` is tarentin if for every `x ∈ M` and every neighbourhood `U`
of `x` there exist `p, q ∈ U` such that `x ∈ Int(J_M(p,q))`." -/
def Tarentin : Prop :=
  ∀ (x : M), ∀ U ∈ 𝓝 x, ∃ p ∈ U, ∃ q ∈ U, x ∈ P.openDiamond ⊤ p q

/-- `def:causally_open_spacetime_open`, as written: "for every open subset `U` of `M` and every
open subset `V ⊂ U` the set `J^+_U(V)` is open." -/
def CausallyOpenFuture : Prop :=
  ∀ U V : Opens M, V ≤ U → IsOpen (P.Jplus U V)

/-- `def:causally_open_spacetime_open`, as written, for the open subset `W` seen as a
spacetime. -/
def CausallyOpenFutureOn (W : Opens M) : Prop :=
  ∀ U V : Opens M, U ≤ W → V ≤ U → IsOpen (P.Jplus U V)

/-- Causal openness in the future and in the past (DEC-8). -/
def CausallyOpen : Prop :=
  (∀ U V : Opens M, V ≤ U → IsOpen (P.Jplus U V)) ∧
    ∀ U V : Opens M, V ≤ U → IsOpen (P.Jminus U V)

/-- `def:strongly_tarentin_point`. "A point `p ∈ M` is strongly tarentin in the future if for
every neighbourhood `U` of `p` the set `I^+(p) ∩ U` is non-empty"; `Z^+(M)` is the set of such
points. -/
def Zplus : Set M := {p | ∀ U ∈ 𝓝 p, (P.Iplus ⊤ {p} ∩ U).Nonempty}

/-- `def:strongly_tarentin_point`, in the past: `Z^-(M)`. -/
def Zminus : Set M := {p | ∀ U ∈ 𝓝 p, (P.Iminus ⊤ {p} ∩ U).Nonempty}

/-- `def:globally_hyperbolic`. "`M` is globally hyperbolic if `M` is causal and if `J_M(p,q)` is
compact for all `p, q ∈ M`." -/
def GloballyHyperbolic : Prop := P.IsCausal ∧ ∀ p q : M, IsCompact (P.diamond ⊤ p q)

/-- `def:globally_hyperbolic` for the open subset `W` seen as a spacetime (kb/0001): `≤_W` is
antisymmetric and the diamonds `J_W(p, q)` are compact. -/
def GloballyHyperbolicOn (W : Opens M) : Prop :=
  (∀ ⦃x y : M⦄, P.le W x y → P.le W y x → x = y) ∧ ∀ p q : M, IsCompact (P.diamond W p q)

/-- `defi:pushup`, for the open subset `W` seen as a spacetime, in relational form. -/
def PushUpOn (W : Opens M) : Prop :=
  ∀ U : Opens M, U ≤ W → ∀ ⦃x y z : M⦄,
    (P.lt U x y → P.le U y z → P.lt U x z) ∧ (P.le U x y → P.lt U y z → P.lt U x z)

/-- **Local push-up** (ladder `locally_push_up`): every point has an open neighbourhood `W` having
push-up as a spacetime (`PushUpOn W`). The side condition of `lem:pushup_local`
(`CausallyArcConnected.pushUp`), whose cover `(O i)` is this up to `choose`. -/
def LocallyPushUp : Prop := ∀ x : M, ∃ W : Opens M, x ∈ W ∧ P.PushUpOn W

/-- **Local causal openness in the future** (ladder `locally_causally_open_future`): every point
has an open neighbourhood `W` whose causality is open in the sense of
`def:causally_open_spacetime_open` as printed (`CausallyOpenFutureOn W`). The hypothesis of
`prop:topological_spacetime_absolutely_minimal`. -/
def LocallyCausallyOpenFuture : Prop :=
  ∀ x : M, ∃ W : Opens M, x ∈ W ∧ P.CausallyOpenFutureOn W

/-- **Local causal openness** (ladder `locally_causally_open`), two-sided as `CausallyOpen`
(DEC-8): local causal openness in the future and in the past. Equivalently, one open
neighbourhood serves both (`locallyCausallyOpen_iff`). -/
def LocallyCausallyOpen : Prop :=
  P.LocallyCausallyOpenFuture ∧ P.dual.LocallyCausallyOpenFuture

/-- **Chronal future neighbours in every open set**: every point `v` of every open `V` has a
point `p ∈ V` with `v ≪_V p`, chronology taken in `V`. The base of the one-sided chronal notions
(DEC-166 (a)), as `CausallyOpenFuture` is of causal openness: the past form is
`ChronalPastNeighbours`, the chronal future neighbours of `P.dual`. -/
def ChronalFutureNeighbours : Prop := ∀ (V : Opens M), ∀ v ∈ V, ∃ p ∈ V, P.lt V v p

/-- **Chronal past neighbours in every open set**: every point `v` of every open `V` has a point
`p ∈ V` with `p ≪_V v`, chronology taken in `V` (`chronalPastNeighbours_def`); defined as the
chronal future neighbours of the time reversal `P.dual` (DEC-166 (a)). Past neighbours give causal
openness in the future, under push-up (`PushUp.causallyOpenFuture_of_chronalPastNeighbours`). -/
def ChronalPastNeighbours : Prop := P.dual.ChronalFutureNeighbours

/-- **Chronal neighbours in every open set** (ladder `chronal_neighbours`): every point `v` of
every open `V` has `p, p' ∈ V` with `p ≪_V v ≪_V p'`, the past side first (`.1`, i.e.
`P.dual.ChronalFutureNeighbours`) and the future side second (`.2`). The `under` of
`push_up ⇒ causally_open` (`hZm`, `hZp` of `causallyOpen_of_pushUp`, `Causal.LemmaK`). -/
def ChronalNeighbours : Prop := P.ChronalPastNeighbours ∧ P.ChronalFutureNeighbours

/-- **A point with a chronal neighbour** (`Causality.HasChronalNeighbour`, the ladder node
`has_chronal_neighbour` at a point): `p` is chronologically related to some point of `M`, to the
future or to the past. -/
def HasChronalNeighbour (p : M) : Prop :=
  (P.Iplus ⊤ {p}).Nonempty ∨ (P.Iminus ⊤ {p}).Nonempty

/-- **A chronal neighbour at every point** (proposed ladder `has_chronal_neighbour`; OQ-51):
every point `p` is chronologically related to some point of `M`, to the future or to the past
(`HasChronalNeighbour` of `Causal.LocateExtension` at every point). One-sided: the endpoint of the
closed half-line qualifies (`closedHalfLine_hasChronalNeighbourEverywhere`). -/
def HasChronalNeighbourEverywhere : Prop := ∀ p : M, P.HasChronalNeighbour p

/-- **Non-empty chronological cones** (proposed ladder `nonempty_chronal_cones`): every point has
a non-empty chronological future and a non-empty chronological past in `M`. Verbatim the
hypothesis `hI` of `rem:lorentz_tarentin` and `cor:K_lorentzien` in the library
(`Causality.Zplus_Zminus_eq_univ`, `Causality.K_lorentzien`). Under absolute minimality on a `T1`
space, or under causal arc-connectedness, it is `ChronalNeighbours`. -/
def NonemptyChronalCones : Prop :=
  ∀ x : M, (P.Iplus ⊤ {x}).Nonempty ∧ (P.Iminus ⊤ {x}).Nonempty

/-- `Causality.HasTimeFunction`: a continuous function strictly increasing along `≤_M` (the ladder
node `time_function`). -/
def HasTimeFunction : Prop :=
  ∃ T : M → ℝ, Continuous T ∧ ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y

end Defs

end Precausality

/-! ### The bridges

Each copied predicate is the original one on the precausality of a causality, by `Iff.rfl` (`rfl` for
the sets): a bridge fails to compile if the two definitions drift apart. -/

namespace Causality

variable (C : Causality M)

theorem causallyPlain_iff_toPrecausality :
    C.CausallyPlain ↔ C.toPrecausality.CausallyPlain := Iff.rfl

theorem pushUp_iff_toPrecausality :
    C.PushUp ↔ C.toPrecausality.PushUp := Iff.rfl

theorem diamond_eq_toPrecausality (U : Opens M) (p q : M) :
    C.diamond U p q = C.toPrecausality.diamond U p q := rfl

theorem openDiamond_eq_toPrecausality (U : Opens M) (p q : M) :
    C.openDiamond U p q = C.toPrecausality.openDiamond U p q := rfl

theorem alexandrovTopology_eq_toPrecausality :
    C.alexandrovTopology = C.toPrecausality.alexandrovTopology := rfl

theorem Zplus_eq_toPrecausality :
    C.Zplus = C.toPrecausality.Zplus := rfl

theorem Zminus_eq_toPrecausality :
    C.Zminus = C.toPrecausality.Zminus := rfl

theorem causallyCompact_iff_toPrecausality :
    C.CausallyCompact ↔ C.toPrecausality.CausallyCompact := Iff.rfl

theorem isCausal_iff_toPrecausality :
    C.IsCausal ↔ C.toPrecausality.IsCausal := Iff.rfl

theorem stronglyCausal_iff_toPrecausality :
    C.StronglyCausal ↔ C.toPrecausality.StronglyCausal := Iff.rfl

theorem stronglyCausalOpen_iff_toPrecausality :
    C.StronglyCausalOpen ↔ C.toPrecausality.StronglyCausalOpen := Iff.rfl

theorem tarentin_iff_toPrecausality :
    C.Tarentin ↔ C.toPrecausality.Tarentin := Iff.rfl

theorem causallyOpenFuture_iff_toPrecausality :
    C.CausallyOpenFuture ↔ C.toPrecausality.CausallyOpenFuture := Iff.rfl

theorem causallyOpen_iff_toPrecausality :
    C.CausallyOpen ↔ C.toPrecausality.CausallyOpen := Iff.rfl

theorem globallyHyperbolic_iff_toPrecausality :
    C.GloballyHyperbolic ↔ C.toPrecausality.GloballyHyperbolic := Iff.rfl

theorem locallyPushUp_iff_toPrecausality :
    C.LocallyPushUp ↔ C.toPrecausality.LocallyPushUp := Iff.rfl

theorem locallyCausallyOpenFuture_iff_toPrecausality :
    C.LocallyCausallyOpenFuture ↔ C.toPrecausality.LocallyCausallyOpenFuture := Iff.rfl

theorem locallyCausallyOpen_iff_toPrecausality :
    C.LocallyCausallyOpen ↔ C.toPrecausality.LocallyCausallyOpen := Iff.rfl

theorem chronalFutureNeighbours_iff_toPrecausality :
    C.ChronalFutureNeighbours ↔ C.toPrecausality.ChronalFutureNeighbours := Iff.rfl

theorem chronalPastNeighbours_iff_toPrecausality :
    C.ChronalPastNeighbours ↔ C.toPrecausality.ChronalPastNeighbours := Iff.rfl

theorem chronalNeighbours_iff_toPrecausality :
    C.ChronalNeighbours ↔ C.toPrecausality.ChronalNeighbours := Iff.rfl

theorem hasChronalNeighbourEverywhere_iff_toPrecausality :
    C.HasChronalNeighbourEverywhere ↔ C.toPrecausality.HasChronalNeighbourEverywhere := Iff.rfl

theorem nonemptyChronalCones_iff_toPrecausality :
    C.NonemptyChronalCones ↔ C.toPrecausality.NonemptyChronalCones := Iff.rfl

theorem hasTimeFunction_iff_toPrecausality :
    C.HasTimeFunction ↔ C.toPrecausality.HasTimeFunction := Iff.rfl

theorem causallyOpenFutureOn_iff_toPrecausality (W : Opens M) :
    C.CausallyOpenFutureOn W ↔ C.toPrecausality.CausallyOpenFutureOn W := Iff.rfl

theorem globallyHyperbolicOn_iff_toPrecausality (W : Opens M) :
    C.GloballyHyperbolicOn W ↔ C.toPrecausality.GloballyHyperbolicOn W := Iff.rfl

theorem pushUpOn_iff_toPrecausality (W : Opens M) :
    C.PushUpOn W ↔ C.toPrecausality.PushUpOn W := Iff.rfl

theorem causallyConvexIn_iff_toPrecausality (V : Set M) (U : Opens M) :
    C.CausallyConvexIn V U ↔ C.toPrecausality.CausallyConvexIn V U := Iff.rfl

theorem hasChronalNeighbour_iff_toPrecausality (p : M) :
    C.HasChronalNeighbour p ↔ C.toPrecausality.HasChronalNeighbour p := Iff.rfl

end Causality

namespace Precausality

/-! ### First consequences -/

variable {P : Precausality M} {U V W W' : Opens M} {A : Set M} {p q x y z : M}

theorem mem_diamond : x ∈ P.diamond U p q ↔ P.le U p x ∧ P.le U x q := by
  simp [diamond, and_comm]

/-- `defi:pushup`, the "equivalently": "concatenating a causal relation with a chronological one
produces a chronological one." -/
theorem pushUp_iff :
    P.PushUp ↔ ∀ (U : Opens M) ⦃x y z : M⦄,
      (P.lt U x y → P.le U y z → P.lt U x z) ∧ (P.le U x y → P.lt U y z → P.lt U x z) := by
  constructor
  · intro h U x y z
    refine ⟨fun hxy hyz => ?_, fun hxy hyz => ?_⟩
    · have := (h U x).1.1 ⟨y, by simpa using hxy, hyz⟩
      simpa using this
    · have := (h U z).1.2 ⟨y, by simpa using hyz, hxy⟩
      simpa using this
  · intro h U x
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rintro z ⟨y, hy, hyz⟩
      have hxy : P.lt U x y := by simpa using hy
      simpa using (h U).1 hxy hyz
    · rintro z ⟨y, hy, hzy⟩
      have hyx : P.lt U y x := by simpa using hy
      simpa using (h U).2 hzy hyx
    · rintro z ⟨y, hy, hyz⟩
      have hxy : P.le U x y := by simpa using hy
      simpa using (h U).2 hxy hyz
    · rintro z ⟨y, hy, hzy⟩
      have hyx : P.le U y x := by simpa using hy
      simpa using (h U).1 hzy hyx

/-- The open form of strong causality implies the neighbourhood form. -/
theorem StronglyCausalOpen.stronglyCausal (h : P.StronglyCausalOpen) : P.StronglyCausal := by
  intro p N hN
  obtain ⟨V, hpV, hVN, hV⟩ := h p N hN
  exact ⟨V, V.isOpen.mem_nhds hpV, hVN, hV⟩

theorem CausallyOpen.future (h : P.CausallyOpen) : P.CausallyOpenFuture := h.1

theorem globallyHyperbolicOn_top : P.GloballyHyperbolicOn ⊤ ↔ P.GloballyHyperbolic := Iff.rfl

theorem pushUpOn_top : P.PushUpOn ⊤ ↔ P.PushUp := by
  rw [pushUp_iff]
  exact ⟨fun h U => h U le_top, fun h U _ => h U⟩

/-- **Push-up is local push-up** (`push_up ⇒ locally_push_up`). -/
theorem PushUp.locallyPushUp (h : P.PushUp) : P.LocallyPushUp :=
  fun _ => ⟨⊤, trivial, pushUpOn_top.2 h⟩

/-- Causal openness in the future of an open set passes to its open subsets. -/
theorem CausallyOpenFutureOn.mono (h : P.CausallyOpenFutureOn W) (hW : W' ≤ W) :
    P.CausallyOpenFutureOn W' :=
  fun U V hU hVU => h U V (hU.trans hW) hVU

/-- `locally_causally_open ⇒ locally_causally_open_future`. -/
theorem LocallyCausallyOpen.future (h : P.LocallyCausallyOpen) : P.LocallyCausallyOpenFuture :=
  h.1

/-- Local two-sided causal openness with one neighbourhood for both time directions. -/
theorem locallyCausallyOpen_iff : P.LocallyCausallyOpen ↔
    ∀ x : M, ∃ W : Opens M, x ∈ W ∧ P.CausallyOpenFutureOn W ∧ P.dual.CausallyOpenFutureOn W := by
  constructor
  · rintro ⟨hf, hp⟩ x
    obtain ⟨W₁, hx₁, h₁⟩ := hf x
    obtain ⟨W₂, hx₂, h₂⟩ := hp x
    exact ⟨W₁ ⊓ W₂, ⟨hx₁, hx₂⟩, CausallyOpenFutureOn.mono h₁ inf_le_left,
      CausallyOpenFutureOn.mono (P := P.dual) h₂ inf_le_right⟩
  · intro h
    exact ⟨fun x => let ⟨W, hx, hW, _⟩ := h x; ⟨W, hx, hW⟩,
      fun x => let ⟨W, hx, _, hW⟩ := h x; ⟨W, hx, hW⟩⟩

/-- Non-empty chronological cones give a chronal neighbour at every point. -/
theorem NonemptyChronalCones.hasChronalNeighbourEverywhere (h : P.NonemptyChronalCones) :
    P.HasChronalNeighbourEverywhere :=
  fun x => Or.inl (h x).1

/-- With no chronology on any open set, push-up holds vacuously (`pushUp_iff`). -/
theorem pushUp_of_forall_not_lt (h : ∀ (U : Opens M) x y, ¬ P.lt U x y) : P.PushUp :=
  pushUp_iff.2 fun U _ _ _ => ⟨fun hxy _ => (h U _ _ hxy).elim, fun _ hyz => (h U _ _ hyz).elim⟩

/-- With no chronology in `M`, on a non-empty space, some point has no chronal neighbour. -/
theorem not_hasChronalNeighbourEverywhere_of_forall_not_lt [Nonempty M]
    (h : ∀ x y, ¬ P.lt ⊤ x y) : ¬ P.HasChronalNeighbourEverywhere := by
  intro hN
  obtain ⟨p⟩ := ‹Nonempty M›
  rcases hN p with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact h _ _ (Precausality.mem_Iplus_singleton.1 hy)
  · exact h _ _ (Precausality.mem_Iminus_singleton.1 hy)

/-- With no chronology in `M`, on a non-empty space, `P` is not causally plain:
`Int J⁺_M(M) = M` while `I⁺_M(M) = ∅`. -/
theorem not_causallyPlain_of_forall_not_lt [Nonempty M] (h : ∀ x y, ¬ P.lt ⊤ x y) :
    ¬ P.CausallyPlain := by
  intro hP
  obtain ⟨p⟩ := ‹Nonempty M›
  have hJ : P.Jplus ⊤ univ = univ := eq_univ_of_forall fun y => ⟨y, trivial, P.le_refl trivial⟩
  have hI : P.Iplus ⊤ univ = ∅ := eq_empty_of_forall_notMem fun _ ⟨_, _, hl⟩ => h _ _ hl
  have hp := (hP ⊤ univ).1 (show p ∈ interior (P.Jplus ⊤ univ) by rw [hJ, interior_univ]; trivial)
  rw [hI, closure_empty] at hp
  exact hp

/-- **The chronological diamond `I⁺_U(p) ∩ I⁻_U(q)` lies in the open diamond `Int J_U(p, q)`**: it
is open (`isOpen_lt_right`, `isOpen_lt_left`, axioms of a causality) and contained in `J_U(p, q)`
by axiom (c) (`le_of_lt`). -/
theorem OpenChronology.Iplus_inter_Iminus_subset_openDiamond (hP : P.OpenChronology) (U : Opens M) (p q : M) :
    P.Iplus U {p} ∩ P.Iminus U {q} ⊆ P.openDiamond U p q := by
  have hopen : IsOpen (P.Iplus U {p} ∩ P.Iminus U {q}) := by
    have h₁ : P.Iplus U {p} = {y | P.lt U p y} :=
      Set.ext fun _ => Precausality.mem_Iplus_singleton
    have h₂ : P.Iminus U {q} = {y | P.lt U y q} :=
      Set.ext fun _ => Precausality.mem_Iminus_singleton
    rw [h₁, h₂]
    exact (hP.isOpen_lt_right U p).inter (hP.isOpen_lt_left U q)
  refine interior_maximal (fun y hy => ?_) hopen
  exact mem_diamond.2 ⟨hP.le_of_lt (Precausality.mem_Iplus_singleton.1 hy.1),
    hP.le_of_lt (Precausality.mem_Iminus_singleton.1 hy.2)⟩

/-- A point chronologically between `p` and `q` in `U` lies in the open diamond `Int J_U(p, q)`. -/
theorem OpenChronology.mem_openDiamond_of_lt_of_lt (hP : P.OpenChronology) (hpx : P.lt U p x)
    (hxq : P.lt U x q) :
    x ∈ P.openDiamond U p q :=
  hP.Iplus_inter_Iminus_subset_openDiamond U p q
    ⟨Precausality.mem_Iplus_singleton.2 hpx, Precausality.mem_Iminus_singleton.2 hxq⟩

/-- **Every point strongly tarentin in the future and in the past gives the tarentin property**
(`Z⁺ = Z⁻ = M ⇒ tarentin`), with no separation axiom: `Causality.tarentin_of_Zplus_Zminus`, for a
precausality with an open chronology. -/
theorem OpenChronology.tarentin_of_Zplus_Zminus (hP : P.OpenChronology) (hZp : P.Zplus = univ)
    (hZm : P.Zminus = univ) : P.Tarentin := by
  intro x N hN
  obtain ⟨a, ha, haN⟩ := (show x ∈ P.Zminus from hZm ▸ mem_univ x) N hN
  obtain ⟨b, hb, hbN⟩ := (show x ∈ P.Zplus from hZp ▸ mem_univ x) N hN
  exact ⟨a, haN, b, hbN, hP.mem_openDiamond_of_lt_of_lt (mem_Iminus_singleton.1 ha)
    (mem_Iplus_singleton.1 hb)⟩

/-! ### A precausality from one global relation -/

/-- The precausality whose relations on an open `U` are the restrictions to `U` of a global preorder
`R` and of a global transitive relation `S` (`Causality.ofRelation` without its three hypotheses on
`S`, which are `ofRelation_openChronology`). -/
def ofRelation (R S : M → M → Prop) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hStrans : ∀ x y z, S x y → S y z → S x z) :
    Precausality M where
  le U x y := x ∈ U ∧ y ∈ U ∧ R x y
  lt U x y := x ∈ U ∧ y ∈ U ∧ S x y
  le_mem_left h := h.1
  le_mem_right h := h.2.1
  lt_mem_left h := h.1
  lt_mem_right h := h.2.1
  le_refl hx := ⟨hx, hx, hrefl _⟩
  le_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, htrans _ _ _ h₁.2.2 h₂.2.2⟩
  lt_trans h₁ h₂ := ⟨h₁.1, h₂.2.1, hStrans _ _ _ h₁.2.2 h₂.2.2⟩
  le_mono h _ _ h' := ⟨h h'.1, h h'.2.1, h'.2.2⟩
  lt_mono h _ _ h' := ⟨h h'.1, h h'.2.1, h'.2.2⟩

section OfRelation

variable {R S : M → M → Prop} {hrefl : ∀ x, R x x} {htrans : ∀ x y z, R x y → R y z → R x z}
  {hStrans : ∀ x y z, S x y → S y z → S x z}

@[simp] theorem ofRelation_le :
    (ofRelation R S hrefl htrans hStrans).le U x y ↔ x ∈ U ∧ y ∈ U ∧ R x y := Iff.rfl

@[simp] theorem ofRelation_lt :
    (ofRelation R S hrefl htrans hStrans).lt U x y ↔ x ∈ U ∧ y ∈ U ∧ S x y := Iff.rfl

/-- `ofRelation R S` has an open chronology when `S ⊂ R` has open sections: the three hypotheses of
`Causality.ofRelation`. -/
theorem ofRelation_openChronology (hSR : ∀ x y, S x y → R x y) (hright : ∀ x, IsOpen {y | S x y})
    (hleft : ∀ y, IsOpen {x | S x y}) :
    (ofRelation R S hrefl htrans hStrans).OpenChronology where
  le_of_lt h := ⟨h.1, h.2.1, hSR _ _ h.2.2⟩
  isOpen_lt_right U x := by
    by_cases hx : x ∈ U
    · have : {y | x ∈ U ∧ y ∈ U ∧ S x y} = (U : Set M) ∩ {y | S x y} := by
        ext y; simp [hx]
      show IsOpen {y | x ∈ U ∧ y ∈ U ∧ S x y}
      rw [this]; exact U.isOpen.inter (hright x)
    · have : {y | x ∈ U ∧ y ∈ U ∧ S x y} = ∅ := by ext y; simp [hx]
      show IsOpen {y | x ∈ U ∧ y ∈ U ∧ S x y}
      rw [this]; exact isOpen_empty
  isOpen_lt_left U y := by
    by_cases hy : y ∈ U
    · have : {x | x ∈ U ∧ y ∈ U ∧ S x y} = (U : Set M) ∩ {x | S x y} := by
        ext x; simp [hy]
      show IsOpen {x | x ∈ U ∧ y ∈ U ∧ S x y}
      rw [this]; exact U.isOpen.inter (hleft y)
    · have : {x | x ∈ U ∧ y ∈ U ∧ S x y} = ∅ := by ext x; simp [hy]
      show IsOpen {x | x ∈ U ∧ y ∈ U ∧ S x y}
      rw [this]; exact isOpen_empty

end OfRelation

/-- A precausality built from one global relation (`ofRelation`) is causally plain as
soon as the global relations are. -/
theorem ofRelation_causallyPlain {R S : M → M → Prop} (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (hStrans : ∀ x y z, S x y → S y z → S x z)
    (hfut : ∀ A : Set M, interior {b | ∃ a ∈ A, R a b} ⊆ closure {b | ∃ a ∈ A, S a b})
    (hpast : ∀ A : Set M, interior {b | ∃ a ∈ A, R b a} ⊆ closure {b | ∃ a ∈ A, S b a}) :
    (ofRelation R S hrefl htrans hStrans).CausallyPlain := by
  intro U A
  set P := ofRelation R S hrefl htrans hStrans with hPdef
  have hJp : P.Jplus U A = (U : Set M) ∩ {b | ∃ a ∈ A ∩ U, R a b} := by
    ext b
    simp only [Precausality.Jplus, hPdef, ofRelation, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨a, ha, haU, hbU, hab⟩
      exact ⟨hbU, a, ⟨ha, haU⟩, hab⟩
    · rintro ⟨hbU, a, ⟨ha, haU⟩, hab⟩
      exact ⟨a, ha, haU, hbU, hab⟩
  have hIp : P.Iplus U A = (U : Set M) ∩ {b | ∃ a ∈ A ∩ U, S a b} := by
    ext b
    simp only [Precausality.Iplus, hPdef, ofRelation, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨a, ha, haU, hbU, hab⟩
      exact ⟨hbU, a, ⟨ha, haU⟩, hab⟩
    · rintro ⟨hbU, a, ⟨ha, haU⟩, hab⟩
      exact ⟨a, ha, haU, hbU, hab⟩
  have hJm : P.Jminus U A = (U : Set M) ∩ {b | ∃ a ∈ A ∩ U, R b a} := by
    ext b
    simp only [Precausality.Jminus, hPdef, ofRelation, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hbU, haU, hab⟩
      exact ⟨hbU, a, ⟨ha, haU⟩, hab⟩
    · rintro ⟨hbU, a, ⟨ha, haU⟩, hab⟩
      exact ⟨a, ha, hbU, haU, hab⟩
  have hIm : P.Iminus U A = (U : Set M) ∩ {b | ∃ a ∈ A ∩ U, S b a} := by
    ext b
    simp only [Precausality.Iminus, hPdef, ofRelation, mem_setOf_eq, mem_inter_iff]
    constructor
    · rintro ⟨a, ha, hbU, haU, hab⟩
      exact ⟨hbU, a, ⟨ha, haU⟩, hab⟩
    · rintro ⟨hbU, a, ⟨ha, haU⟩, hab⟩
      exact ⟨a, ha, hbU, haU, hab⟩
  refine ⟨?_, ?_⟩
  · rw [hJp, hIp, interior_inter, U.isOpen.interior_eq]
    exact (inter_subset_inter_right _ (hfut _)).trans U.isOpen.inter_closure
  · rw [hJm, hIm, interior_inter, U.isOpen.interior_eq]
    exact (inter_subset_inter_right _ (hpast _)).trans U.isOpen.inter_closure

section OfRelationGluing

variable {R S : M → M → Prop} (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
  (hStrans : ∀ x y z, S x y → S y z → S x z)

/-- `ofRelation R S` with `R` and `S` inside the diagonal is absolutely minimal on every open
set. -/
theorem ofRelation_absolutelyMinimalOn_of_eq (hR : ∀ x y, R x y → x = y)
    (hS : ∀ x y, S x y → x = y) (W : Opens M) :
    (ofRelation R S hrefl htrans hStrans).AbsolutelyMinimalOn W := by
  intro S' hS' V hV x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨hx, hy, hxy'⟩ := hxy
    obtain rfl := hR x y hxy'
    obtain ⟨O, hO, hxO⟩ := hS' x (hV hx)
    exact TransGen.single ⟨O, hO, ⟨hx, hxO⟩, ⟨hx, hxO⟩, hxy'⟩
  · obtain ⟨hx, hy, hxy'⟩ := hxy
    obtain rfl := hS x y hxy'
    obtain ⟨O, hO, hxO⟩ := hS' x (hV hx)
    exact TransGen.single ⟨O, hO, ⟨hx, hxO⟩, ⟨hx, hxO⟩, hxy'⟩

/-- **`ofRelation`, hereditary form**: on a Hausdorff space, `ofRelation R S` is absolutely minimal
on every open set iff `R` and `S` are contained in the diagonal. -/
theorem ofRelation_absolutelyMinimalOn_all_iff [T2Space M] :
    (∀ W : Opens M,
        (ofRelation R S hrefl htrans hStrans).AbsolutelyMinimalOn W) ↔
      (∀ x y, R x y → x = y) ∧ (∀ x y, S x y → x = y) := by
  constructor
  · intro h
    have key : ∀ (r : Opens M → M → M → Prop) (T : M → M → Prop),
        (∀ (U : Opens M) x y, x ∈ U → y ∈ U → T x y → r U x y) →
        (∀ (A B : Opens M) x y, Disjoint (A : Set M) B → x ∈ A → r (A ⊔ B) x y → y ∈ A) →
        ∀ x y, T x y → x = y := by
      intro r T hr hjump x y hxy
      by_contra hne
      obtain ⟨A, B, hA, hB, hxA, hyB, hAB⟩ := t2_separation hne
      have hyA := hjump ⟨A, hA⟩ ⟨B, hB⟩ x y hAB hxA
        (hr _ x y (Opens.mem_sup.2 (Or.inl hxA)) (Opens.mem_sup.2 (Or.inr hyB)) hxy)
      exact Set.disjoint_left.1 hAB hyA hyB
    exact ⟨key (ofRelation R S hrefl htrans hStrans).le R
        (fun U x y hx hy h => ⟨hx, hy, h⟩)
        (fun A B x y hAB hx h' => ((h (A ⊔ B)).mem_of_le_sup_of_disjoint hAB hx).1 h'),
      key (ofRelation R S hrefl htrans hStrans).lt S
        (fun U x y hx hy h => ⟨hx, hy, h⟩)
        (fun A B x y hAB hx h' => ((h (A ⊔ B)).mem_of_le_sup_of_disjoint hAB hx).2 h')⟩
  · rintro ⟨hR, hS⟩ W
    exact ofRelation_absolutelyMinimalOn_of_eq hrefl htrans hStrans hR hS W

/-- **`ofRelation`, M-only form**: on a `T₂.₅` space, `ofRelation R S` is absolutely minimal iff
`R` and `S` are contained in the diagonal. -/
theorem ofRelation_absolutelyMinimal_iff [T25Space M] :
    (ofRelation R S hrefl htrans hStrans).AbsolutelyMinimal ↔
      (∀ x y, R x y → x = y) ∧ (∀ x y, S x y → x = y) := by
  constructor
  · intro h
    rw [Precausality.absolutelyMinimal_iff] at h
    have key : ∀ (r : Opens M → M → M → Prop) (T : M → M → Prop),
        (∀ (U : Opens M) x y, x ∈ U → y ∈ U → T x y → r U x y) →
        (∀ (A B : Opens M) x y,
          (∀ z ∈ (⊤ : Opens M), z ∉ closure (A : Set M) ∨ z ∉ closure (B : Set M)) →
            x ∈ A → r (A ⊔ B) x y → y ∈ A) →
        ∀ x y, T x y → x = y := by
      intro r T hr hjump x y hxy
      by_contra hne
      obtain ⟨u, hxu, hu, v, hyv, hv, huv⟩ := exists_open_nhds_disjoint_closure hne
      have hcl : ∀ z ∈ (⊤ : Opens M), z ∉ closure u ∨ z ∉ closure v := by
        intro z _
        by_cases hz : z ∈ closure u
        · exact Or.inr fun hz' => Set.disjoint_left.1 huv hz hz'
        · exact Or.inl hz
      have hyA := hjump ⟨u, hu⟩ ⟨v, hv⟩ x y hcl hxu
        (hr _ x y (Opens.mem_sup.2 (Or.inl hxu)) (Opens.mem_sup.2 (Or.inr hyv)) hxy)
      exact Set.disjoint_left.1 huv (subset_closure hyA) (subset_closure hyv)
    exact ⟨key (ofRelation R S hrefl htrans hStrans).le R
        (fun U x y hx hy h => ⟨hx, hy, h⟩)
        (fun A B x y hcl hx h' => (h.mem_of_le_sup le_top le_top hcl hx).1 h'),
      key (ofRelation R S hrefl htrans hStrans).lt S
        (fun U x y hx hy h => ⟨hx, hy, h⟩)
        (fun A B x y hcl hx h' => (h.mem_of_le_sup le_top le_top hcl hx).2 h')⟩
  · rintro ⟨hR, hS⟩
    exact Precausality.absolutelyMinimal_iff.2
      (ofRelation_absolutelyMinimalOn_of_eq hrefl htrans hStrans hR hS ⊤)

end OfRelationGluing

end Precausality

/-- `Precausality.ofRelation` relating two distinct points of a `T2.5` space is not absolutely
minimal (`Causal.GluingModels.ofRelation_not_absolutelyMinimal`, restated). -/
theorem NoGluing.GluingModels.ofRelation_not_absolutelyMinimal [T25Space M] {R S : M → M → Prop}
    {hrefl : ∀ x, R x x} {htrans : ∀ x y z, R x y → R y z → R x z}
    {hStrans : ∀ x y z, S x y → S y z → S x z} {x y : M} (hne : x ≠ y) (hR : R x y) :
    ¬ (Precausality.ofRelation R S hrefl htrans hStrans).AbsolutelyMinimal := fun h =>
  hne (((Precausality.ofRelation_absolutelyMinimal_iff hrefl htrans hStrans).1 h).1 x y hR)

end Causal
