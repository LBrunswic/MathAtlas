import Causal.CBG.CausalConvex
import Causal.NestedConverse
import Causal.TimelikeHomotopy
import Causal.NoGluing.Basic

/-!
# Curves, Cauchy surfaces and abstract morphisms of a precausality

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label of `ETT.tex` is certified by this file. ETT-layer imports only.

* **The copied predicates**, each `Causal.Precausality.X`, word for word the original:
  `CausalCurveOn`, `ChronalCurveOn`, `CausallyArcConnectedOn`, `CausallyArcConnected`,
  `CausalCurveIn`, `StrictlyExtends`, `Extensible`, `Inextensible`, `CurvesExtend`,
  `CurvesExtendOn`, `IsCauchySurfaceOn`, `IsCauchySurface`, `IsCauchyInclusion`, `LeNested`,
  `CurveNestedOn`, `ChronalHomotopyOn`, `ChronallyHomotopicOn`, `FutureOneConnectedOn`,
  `FutureOneConnected`, `IsTimeGraph`, `IsEMorphismOn`, `IsEMorphism`.
* **The bridges** `Causality.x_iff_toPrecausality`: `Iff.rfl` over `CurveOn`, field by field for the
  four structures `CausalCurveIn`, `StrictlyExtends`, `ChronalHomotopyOn`, `IsEMorphismOn`, and
  through them for the rest. `IsTimeGraph` is internal to a proof and has none.
* **The lemmas the restated theorems use**: causal arc-connectedness gives absolute minimality; a
  time function makes curves extend (`HasTimeFunction.curvesExtend`); a Cauchy surface is transported
  by an abstract morphism (`IsEMorphismOn.isCauchySurfaceOn_image_iff`). Their proofs are those of
  `Causal.CurvesExtend` and `Causal.CauchyExtension`, which use neither axiom (c), nor the openness
  of `≪`, nor gluing.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a causality `C` | ⚠ weakened: any precausality, without `OpenChronology` |

## SCOPE (disclosed)

* The general theorems on curves stay on `Causality`; only what the objects of `Causal.NoGluing` need
  is here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function Relation

universe u v

namespace Precausality

variable {M : Type u} [TopologicalSpace M]

/-! ### The predicates -/

section Defs

variable (P : Precausality M)

/-- A future causal curve of the open set `W` over `[a, b]`. -/
def CausalCurveOn (W : Opens M) (c : ℝ → M) (a b : ℝ) : Prop := CurveOn P.le W c a b

/-- A future chronal curve of the open set `W` over `[a, b]`. -/
def ChronalCurveOn (W : Opens M) (c : ℝ → M) (a b : ℝ) : Prop := CurveOn P.lt W c a b

/-- `def:causal_arc_connectedness`, for the open subset `W` seen as a spacetime. -/
def CausallyArcConnectedOn (W : Opens M) : Prop :=
  ∀ U : Opens M, U ≤ W → ∀ p q : M,
    (P.le U p q ↔ ∃ c : ℝ → M, P.CausalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q) ∧
    (P.lt U p q ↔ ∃ c : ℝ → M, P.ChronalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q)

/-- `def:causal_arc_connectedness`. -/
def CausallyArcConnected : Prop := P.CausallyArcConnectedOn ⊤

/-- A **future causal curve of the open set `W` over the interval `I`**: `I` is a non-empty
interval, and `c` is a future causal curve of `W` over every segment of `I`. -/
structure CausalCurveIn (W : Opens M) (I : Set ℝ) (c : ℝ → M) : Prop where
  nonempty : I.Nonempty
  ordConnected : I.OrdConnected
  curve : ∀ a ∈ I, ∀ b ∈ I, P.CausalCurveOn W c a b

/-- `(I', c')` **strictly extends** `(I, c)`: `c'` is a future causal curve of `W` over the
interval `I'`, a reparametrisation of `c` is a sub-arc of `c'`, and the image grows. -/
structure StrictlyExtends (W : Opens M) (I : Set ℝ) (c : ℝ → M) (I' : Set ℝ) (c' : ℝ → M) :
    Prop where
  curve : P.CausalCurveIn W I' c'
  reparam : ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I I' ∧ (φ '' I).OrdConnected ∧
    ∀ t ∈ I, c' (φ t) = c t
  grows : ∃ t' ∈ I', ∀ t ∈ I, c' t' ≠ c t

/-- `c` over `I` is **extensible** in `W`: some causal curve of `W` strictly extends it. -/
def Extensible (W : Opens M) (I : Set ℝ) (c : ℝ → M) : Prop :=
  ∃ I' c', P.StrictlyExtends W I c I' c'

/-- DEC-11: `c` is an **inextensible** causal curve of `W` over `I`: a causal curve which no
causal curve strictly extends. -/
def Inextensible (W : Opens M) (I : Set ℝ) (c : ℝ → M) : Prop :=
  P.CausalCurveIn W I c ∧ ¬ P.Extensible W I c

/-- **A model fact, carried as a named hypothesis** (kb/0012): every future causal curve over a
segment lies on an inextensible causal curve. In a Lorentzian manifold this is the existence of
inextensible extensions (Zorn). On every T1, second countable topological space it is a theorem,
for any causality (`Causality.curvesExtend_of_t1_secondCountable`, `Causal.CurvesExtendSecondCountable`). -/
def CurvesExtend : Prop :=
  ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → P.CausalCurveOn ⊤ c a b →
    ∃ (I : Set ℝ) (c' : ℝ → M), P.Inextensible ⊤ I c' ∧ c '' Icc a b ⊆ c' '' I

/-- **`CurvesExtend` relative to the open set `W`** (a named model fact, kb/0012): every future
causal curve of `W` over a segment lies on an inextensible causal curve of `W`. For `W = ⊤` it is
`CurvesExtend` (`curvesExtendOn_top`). -/
def CurvesExtendOn (W : Opens M) : Prop :=
  ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → P.CausalCurveOn W c a b →
    ∃ (I : Set ℝ) (c' : ℝ → M), P.Inextensible W I c' ∧ c '' Icc a b ⊆ c' '' I

/-- `def:cauchy_surface` (DEC-14): every inextensible causal curve of
the open set `W` meets `S` in exactly one point. -/
def IsCauchySurfaceOn (W : Opens M) (S : Set M) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), P.Inextensible W I c → ∃! x, x ∈ c '' I ∩ S

/-- `def:cauchy_surface` (DEC-14), for `M`. -/
def IsCauchySurface (S : Set M) : Prop := P.IsCauchySurfaceOn ⊤ S

/-- **Sbierski Def 2.13 (1), the homotopy**: `Γ` is a *chronal homotopy with fixed endpoints* in
the open `W` between `γ₀` and `γ₁`. It is continuous on `[0, 1]²`, every `Γ t`, `t ∈ [0, 1]`, is
a future chronal curve of `W` over `[0, 1]` from `γ₀ 0` to `γ₀ 1`, and `Γ 0 = γ₀`, `Γ 1 = γ₁`
on `[0, 1]`. -/
structure ChronalHomotopyOn (W : Opens M) (Γ : ℝ → ℝ → M) (γ₀ γ₁ : ℝ → M) : Prop where
  continuousOn : ContinuousOn (uncurry Γ) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  chronalCurveOn : ∀ t ∈ Icc (0 : ℝ) 1, P.ChronalCurveOn W (Γ t) 0 1
  fix_zero : ∀ t ∈ Icc (0 : ℝ) 1, Γ t 0 = γ₀ 0
  fix_one : ∀ t ∈ Icc (0 : ℝ) 1, Γ t 1 = γ₀ 1
  eqOn_zero : EqOn (Γ 0) γ₀ (Icc 0 1)
  eqOn_one : EqOn (Γ 1) γ₁ (Icc 0 1)

/-- **Sbierski Def 2.13 (1), the relation**: `γ₀` and `γ₁` are *chronally homotopic with fixed
endpoints* in `W`. The premise of the definition (two future chronal curves with the same
endpoints) follows (`ChronalHomotopyOn.chronalCurveOn_left`, `right_zero`, …). -/
def ChronallyHomotopicOn (W : Opens M) (γ₀ γ₁ : ℝ → M) : Prop :=
  ∃ Γ : ℝ → ℝ → M, P.ChronalHomotopyOn W Γ γ₀ γ₁

/-- **Sbierski Def 2.13 (2)**, for the open `W` seen as a spacetime: for all `p, q`, any two
future chronal curves of `W` over `[0, 1]` from `p` to `q` are chronally homotopic with fixed
endpoints in `W`. -/
def FutureOneConnectedOn (W : Opens M) : Prop :=
  ∀ p q : M, ∀ γ₀ γ₁ : ℝ → M,
    P.ChronalCurveOn W γ₀ 0 1 → γ₀ 0 = p → γ₀ 1 = q →
    P.ChronalCurveOn W γ₁ 0 1 → γ₁ 0 = p → γ₁ 1 = q →
    P.ChronallyHomotopicOn W γ₀ γ₁

/-- **Sbierski Def 2.13 (2)**: the spacetime is future one-connected. -/
def FutureOneConnected : Prop := P.FutureOneConnectedOn ⊤

end Defs

/-- **Nesting for the causal relation**: `P'` is wider than `P` when every `x ≤_U y` of `P` is an
`x ≤_U y` of `P'`, for every open `U`. -/
def LeNested (P P' : Precausality M) : Prop :=
  ∀ ⦃U : Opens M⦄ ⦃x y : M⦄, P.le U x y → P'.le U x y

/-- **Nesting for the causal curves of `W`**: every future causal curve of `W` for `P`, over a
segment, is one for `P'`. Implied by `LeNested` (`LeNested.curveNestedOn`). -/
def CurveNestedOn (P P' : Precausality M) (W : Opens M) : Prop :=
  ∀ ⦃c : ℝ → M⦄ ⦃a b : ℝ⦄, P.CausalCurveOn W c a b → P'.CausalCurveOn W c a b

/-- `def:cauchy_embedding_cauchy_extension` for the inclusion of an open set `A` into an open set
`B` of one spacetime, both seen as spacetimes with the restricted causality (kb/0001): both are
globally hyperbolic, and some Cauchy surface of `A` is a Cauchy surface of `B`. That the inclusion
is an injective abstract morphism on `A` with values in `B` is not part of the definition: it holds
for every pair of open sets `A ≤ B` (`IsCauchyInclusion.isEMorphismOn_id`), the relations of the
open subsets of `A` being those of `M` restricted. -/
def IsCauchyInclusion (P : Precausality M) (A B : Opens M) : Prop :=
  A ≤ B ∧ P.GloballyHyperbolicOn A ∧ P.GloballyHyperbolicOn B ∧
    ∃ S : Set M, S ⊆ A ∧ P.IsCauchySurfaceOn A S ∧ P.IsCauchySurfaceOn B S

/-! ### Curves -/

section Curves

variable {P : Precausality M} {T : M → ℝ} {W : Opens M} {I I' J : Set ℝ} {c d : ℝ → M} {a b : ℝ}
  {p : M}

/-- A constant map is a future causal curve. -/
theorem causalCurveOn_const (hp : p ∈ W) : P.CausalCurveOn W (fun _ => p) a b where
  mem _ _ := hp
  rel t _ N _ htN := ⟨t - 1, t + 1, by linarith, by linarith, fun _ _ _ _ _ _ _ => P.le_refl htN⟩

/-- Along a future causal curve of `W` the causal relation of `W` holds in the order of the
parameters. -/
theorem CausalCurveOn.le_of_le (hc : P.CausalCurveOn W c a b) {s s' : ℝ} (hs : a ≤ s)
    (hss' : s ≤ s') (hs' : s' ≤ b) : P.le W (c s) (c s') := by
  rcases hss'.eq_or_lt with h | h
  · subst h
    exact P.le_refl (hc.mem s ⟨hs, hs'⟩)
  · exact CurveOn.rel_of_lt P.isRelFamily_le hc hs h hs'

/-- Along a future chronal curve of `W` the chronological relation of `W` holds in the strict
order of the parameters. -/
theorem ChronalCurveOn.lt_of_lt (hc : P.ChronalCurveOn W c a b) {s s' : ℝ} (hs : a ≤ s)
    (hss' : s < s') (hs' : s' ≤ b) : P.lt W (c s) (c s') :=
  CurveOn.rel_of_lt P.isRelFamily_lt hc hs hss' hs'

/-- A curve constant on its segment is a future causal curve of every causality. -/
theorem causalCurveOn_of_forall_eq (hmem : ∀ t ∈ Icc a b, c t ∈ W)
    (hc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, c s = c t) : P.CausalCurveOn W c a b where
  mem := hmem
  rel t ht N _ htN := ⟨t - 1, t + 1, by linarith, by linarith, fun s hs s' hs' _ _ _ => by
    rw [hc s hs t ht, hc s' hs' t ht]; exact P.le_refl htN⟩

/-- `cor:causalement_connexe_minimal`, for every open subset: a causally arc-connected open
subset is absolutely minimal. -/
theorem CausallyArcConnectedOn.absolutelyMinimalOn (h : P.CausallyArcConnectedOn W) :
    P.AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨c, hc, rfl, rfl⟩ := (h V hV x y).1.1 hxy
    exact CurveOn.transGen_link hc S
      (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl
  · obtain ⟨c, hc, rfl, rfl⟩ := (h V hV x y).2.1 hxy
    exact CurveOn.transGen_link hc S
      (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl

/-- `cor:causalement_connexe_minimal`. "If `M` is causally arc-connected, then the causality of
`M` is absolutely minimal." -/
theorem CausallyArcConnected.absolutelyMinimal (h : P.CausallyArcConnected) :
    P.AbsolutelyMinimal :=
  Precausality.absolutelyMinimal_iff.2 (CausallyArcConnectedOn.absolutelyMinimalOn h)

/-- Along a curve over `I`, the causal relation of `W` holds in the order of the parameters. -/
theorem CausalCurveIn.le_of_le (hc : P.CausalCurveIn W I c) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I)
    (h : s ≤ s') : P.le W (c s) (c s') :=
  (hc.curve s hs s' hs').le_of_le le_rfl h le_rfl

theorem CausalCurveIn.mem (hc : P.CausalCurveIn W I c) {s : ℝ} (hs : s ∈ I) : c s ∈ W :=
  (hc.curve s hs s hs).mem s ⟨le_rfl, le_rfl⟩

theorem CausalCurveIn.congr {W : Opens M} {I : Set ℝ} {c d : ℝ → M}
    (hc : P.CausalCurveIn W I c) (h : EqOn c d I) : P.CausalCurveIn W I d :=
  ⟨hc.nonempty, hc.ordConnected, fun a ha b hb => by
    rcases le_or_gt a b with hab | hab
    · exact CurveOn.congr (hc.curve a ha b hb) (h.mono (hc.ordConnected.out ha hb))
    · exact CurveOn.of_lt hab⟩

/-- A causal curve over `I` is continuous on every segment of `I`. -/
theorem CausalCurveIn.continuousOn_Icc {W : Opens M} {I : Set ℝ} {c : ℝ → M}
    (hc : P.CausalCurveIn W I c) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    ContinuousOn c (Icc a b) :=
  CurveOn.continuousOn P.isRelFamily_le (hc.curve a ha b hb)

theorem Extensible.congr {W : Opens M} {I : Set ℝ} {c d : ℝ → M} (hc : P.Extensible W I c)
    (h : EqOn c d I) : P.Extensible W I d := by
  obtain ⟨I', c', hcurve, ⟨φ, h1, h2, h3, h4⟩, ⟨t', ht', h5⟩⟩ := hc
  exact ⟨I', c', hcurve, ⟨φ, h1, h2, h3, fun t ht => (h4 t ht).trans (h ht)⟩,
    ⟨t', ht', fun t ht => (h ht) ▸ h5 t ht⟩⟩

/-- Only the values on `I` matter for inextensibility. -/
theorem inextensible_congr {W : Opens M} {I : Set ℝ} {c d : ℝ → M} (h : EqOn c d I) :
    P.Inextensible W I c ↔ P.Inextensible W I d :=
  ⟨fun hc => ⟨hc.1.congr h, fun he => hc.2 (he.congr h.symm)⟩,
    fun hd => ⟨hd.1.congr h.symm, fun he => hd.2 (he.congr h)⟩⟩

/-- **An inextensible curve of `W` inside an open `W' ≤ W` is inextensible in `W'`** (any
causality): its strict extensions in `W'` are strict extensions in `W`. -/
theorem inextensible_of_le_of_mem {M : Type u} [TopologicalSpace M] {P : Precausality M}
    {W W' : Opens M} {I : Set ℝ} {c : ℝ → M} (hW : W' ≤ W) (hc : P.Inextensible W I c)
    (hmem : ∀ t ∈ I, c t ∈ W') : P.Inextensible W' I c := by
  refine ⟨⟨hc.1.nonempty, hc.1.ordConnected, fun a ha b hb => CurveOn.restrict
    (hc.1.curve a ha b hb) le_rfl le_rfl hW fun t ht => hmem t (hc.1.ordConnected.out ha hb ht)⟩,
    fun ⟨I', c', hS⟩ => hc.2 ⟨I', c', ⟨⟨hS.curve.nonempty, hS.curve.ordConnected,
      fun a ha b hb => CurveOn.mono_opens P.isRelFamily_le (hS.curve.curve a ha b hb) hW⟩,
      hS.reparam, hS.grows⟩⟩⟩

/-- **Future one-connectedness without chronology**: if no `x ≪_W y`, the open `W` is future
one-connected as a spacetime, vacuously. A future chronal curve `γ` of `W` over `[0, 1]` would have
`γ 0 ≪_W γ 1` (`ChronalCurveOn.lt_of_lt`), so there is none. -/
theorem futureOneConnectedOn_of_forall_not_lt (h : ∀ x y, ¬ P.lt W x y) :
    P.FutureOneConnectedOn W :=
  fun _ _ _ _ h₀ _ _ _ _ _ => (h _ _ (h₀.lt_of_lt le_rfl zero_lt_one le_rfl)).elim

end Curves

/-! ### Curves extend where there is a time function -/

section TimeFunction

variable {P : Precausality M} {T : M → ℝ} {W : Opens M} {I : Set ℝ} {c : ℝ → M} {a b : ℝ}

/-- A future causal curve over a segment is a curve over the interval `[a, b]`. -/
theorem CausalCurveOn.causalCurveIn_Icc (hc : P.CausalCurveOn W c a b) (hab : a ≤ b) :
    P.CausalCurveIn W (Icc a b) c :=
  ⟨nonempty_Icc.2 hab, ordConnected_Icc, fun _ ha' _ hb' =>
    CurveOn.restrict hc ha'.1 hb'.2 le_rfl fun t ht => hc.mem t ⟨ha'.1.trans ht.1, ht.2.trans hb'.2⟩⟩

/-- Along a causal curve, a function strictly increasing along `≤_M` separates distinct points:
two parameters with the same value of `T` give the same point. -/
theorem CausalCurveIn.eq_of_time_eq (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y)
    (hc : P.CausalCurveIn W I c) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I)
    (h : T (c s) = T (c s')) : c s = c s' := by
  by_contra hne
  rcases le_total s s' with hle | hle
  · exact (hT _ _ (P.isRelFamily_le.mono le_top (hc.le_of_le hs hs' hle)) hne).ne h
  · exact (hT _ _ (P.isRelFamily_le.mono le_top (hc.le_of_le hs' hs hle)) (Ne.symm hne)).ne h.symm

/-- Along a causal curve, a function strictly increasing along `≤_M` is non-decreasing. -/
theorem CausalCurveIn.time_mono (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y)
    (hc : P.CausalCurveIn W I c) {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) (hle : s ≤ s') :
    T (c s) ≤ T (c s') := by
  rcases eq_or_ne (c s) (c s') with e | e
  · rw [e]
  · exact (hT _ _ (P.isRelFamily_le.mono le_top (hc.le_of_le hs hs' hle)) e).le

/-- **Reparametrisation by the time function.** If `γ (T (c s)) = c s` on `I`, then `γ` is a
causal curve over the interval `T(c(I))`. -/
theorem CausalCurveIn.timeReparam (hTc : Continuous T)
    (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y) (hc : P.CausalCurveIn W I c) {γ : ℝ → M}
    (hγ : ∀ s ∈ I, γ (T (c s)) = c s) : P.CausalCurveIn W ((fun s => T (c s)) '' I) γ := by
  have hcont : ∀ a ∈ I, ∀ b ∈ I, ContinuousOn (fun s => T (c s)) (Icc a b) := fun a ha b hb =>
    hTc.comp_continuousOn (CurveOn.continuousOn P.isRelFamily_le (hc.curve a ha b hb))
  have key : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≤ s₂ → P.CausalCurveOn W γ (T (c s₁)) (T (c s₂)) :=
    fun s₁ hs₁ s₂ hs₂ h12 =>
      CurveOn.of_comp_monotoneOn (h := fun s => T (c s)) P.isRelFamily_le h12
        (hc.curve s₁ hs₁ s₂ hs₂)
        (fun x hx y hy hxy => hc.time_mono hT (hc.ordConnected.out hs₁ hs₂ hx)
          (hc.ordConnected.out hs₁ hs₂ hy) hxy)
        (hcont s₁ hs₁ s₂ hs₂) fun s hs => hγ s (hc.ordConnected.out hs₁ hs₂ hs)
  refine ⟨hc.nonempty.image _, ⟨?_⟩, ?_⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ z hz
    rcases le_total s₁ s₂ with h12 | h21
    · obtain ⟨s, hs, e⟩ := intermediate_value_Icc h12 (hcont s₁ hs₁ s₂ hs₂) hz
      exact ⟨s, hc.ordConnected.out hs₁ hs₂ hs, e⟩
    · have : z = T (c s₁) := le_antisymm (hz.2.trans (hc.time_mono hT hs₂ hs₁ h21)) hz.1
      exact ⟨s₁, hs₁, this.symm⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    rcases le_total s₁ s₂ with h12 | h21
    · exact key s₁ hs₁ s₂ hs₂ h12
    · rcases (hc.time_mono hT hs₂ hs₁ h21).lt_or_eq with hlt | heq
      · exact CurveOn.of_lt hlt
      · show P.CausalCurveOn W γ (T (c s₁)) (T (c s₂))
        rw [← heq]
        exact key s₂ hs₂ s₂ hs₂ le_rfl

section

variable [Nonempty M]

/-- `K` is a **time graph** of `W` for `T`: `T` is injective on `K`, and the inverse of `T` on
`K` is a causal curve of `W` over `T(K)`. -/
def IsTimeGraph (P : Precausality M) (W : Opens M) (T : M → ℝ) (K : Set M) : Prop :=
  InjOn T K ∧ P.CausalCurveIn W (T '' K) (invFunOn T K)

namespace IsTimeGraph

variable {K : Set M}

omit [TopologicalSpace M] in
/-- On `T(K)`, the inverse lands in `K` and is a right inverse of `T`. -/
theorem time_invFunOn {τ : ℝ} (hτ : τ ∈ T '' K) : invFunOn T K τ ∈ K ∧ T (invFunOn T K τ) = τ :=
  invFunOn_pos hτ

/-- On a time graph, the inverse is a left inverse of `T`. -/
theorem invFunOn_time (hK : P.IsTimeGraph W T K) {x : M} (hx : x ∈ K) :
    invFunOn T K (T x) = x :=
  hK.1 (time_invFunOn (mem_image_of_mem T hx)).1 hx (time_invFunOn (mem_image_of_mem T hx)).2

/-- A time graph is the image of its curve. -/
theorem image_invFunOn (hK : P.IsTimeGraph W T K) : invFunOn T K '' (T '' K) = K := by
  refine Subset.antisymm ?_ fun x hx => ⟨T x, mem_image_of_mem T hx, hK.invFunOn_time hx⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact (time_invFunOn hτ).1

end IsTimeGraph

/-- **The image of a causal curve is a time graph.** -/
theorem CausalCurveIn.isTimeGraph_image (hTc : Continuous T)
    (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y) (hc : P.CausalCurveIn W I c) :
    P.IsTimeGraph W T (c '' I) := by
  have hinj : InjOn T (c '' I) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ e
    exact hc.eq_of_time_eq hT hs hs' e
  refine ⟨hinj, ?_⟩
  rw [image_image]
  refine hc.timeReparam hTc hT fun s hs => ?_
  have hex : T (c s) ∈ T '' (c '' I) := mem_image_of_mem T (mem_image_of_mem c hs)
  exact hinj (IsTimeGraph.time_invFunOn hex).1 (mem_image_of_mem c hs)
    (IsTimeGraph.time_invFunOn hex).2

/-- **The union of a chain of time graphs is a time graph**: two points of the union lie in one
member, and the curves of the members agree on their common parameters. -/
theorem isTimeGraph_sUnion {ch : Set (Set M)} (hch : IsChain (· ⊆ ·) ch) (hne : ch.Nonempty)
    (h : ∀ K ∈ ch, P.IsTimeGraph W T K) : P.IsTimeGraph W T (⋃₀ ch) := by
  have hpair : ∀ x ∈ ⋃₀ ch, ∀ y ∈ ⋃₀ ch, ∃ K ∈ ch, x ∈ K ∧ y ∈ K := by
    rintro x ⟨K₁, hK₁, hx⟩ y ⟨K₂, hK₂, hy⟩
    rcases eq_or_ne K₁ K₂ with e | e
    · exact ⟨K₂, hK₂, e ▸ hx, hy⟩
    rcases hch hK₁ hK₂ e with h12 | h21
    · exact ⟨K₂, hK₂, h12 hx, hy⟩
    · exact ⟨K₁, hK₁, hx, h21 hy⟩
  have hinj : InjOn T (⋃₀ ch) := by
    intro x hx y hy e
    obtain ⟨K, hK, hxK, hyK⟩ := hpair x hx y hy
    exact (h K hK).1 hxK hyK e
  have heq : ∀ K ∈ ch, ∀ τ ∈ T '' K, invFunOn T K τ = invFunOn T (⋃₀ ch) τ := by
    intro K hK τ hτ
    have h1 := IsTimeGraph.time_invFunOn hτ
    have h2 := IsTimeGraph.time_invFunOn (image_mono (subset_sUnion_of_mem hK) hτ)
    exact hinj (subset_sUnion_of_mem hK h1.1) h2.1 (h1.2.trans h2.2.symm)
  have hpairT : ∀ a ∈ T '' ⋃₀ ch, ∀ b ∈ T '' ⋃₀ ch, ∃ K ∈ ch, a ∈ T '' K ∧ b ∈ T '' K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨K, hK, hxK, hyK⟩ := hpair x hx y hy
    exact ⟨K, hK, mem_image_of_mem T hxK, mem_image_of_mem T hyK⟩
  refine ⟨hinj, ⟨?_, ⟨fun a ha b hb z hz => ?_⟩, fun a ha b hb => ?_⟩⟩
  · obtain ⟨K, hK⟩ := hne
    obtain ⟨τ, hτ⟩ := (h K hK).2.nonempty
    exact ⟨τ, image_mono (subset_sUnion_of_mem hK) hτ⟩
  · obtain ⟨K, hK, haK, hbK⟩ := hpairT a ha b hb
    exact image_mono (subset_sUnion_of_mem hK) ((h K hK).2.ordConnected.out haK hbK hz)
  · obtain ⟨K, hK, haK, hbK⟩ := hpairT a ha b hb
    exact CurveOn.congr ((h K hK).2.curve a haK b hbK) fun τ hτ =>
      heq K hK τ ((h K hK).2.ordConnected.out haK hbK hτ)

/-- **A maximal time graph is an inextensible curve**: a strict extension would be a curve whose
image is a strictly larger time graph. -/
theorem IsTimeGraph.inextensible_of_maximal (hTc : Continuous T)
    (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y) {K : Set M}
    (hK : Maximal (fun K => P.IsTimeGraph W T K) K) : P.Inextensible W (T '' K) (invFunOn T K) := by
  refine ⟨hK.1.2, ?_⟩
  rintro ⟨I', c', hcurve, ⟨φ, -, hφmaps, -, hφeq⟩, ⟨t', ht', hgrow⟩⟩
  have hsub : K ⊆ c' '' I' := fun x hx => by
    have hτ : T x ∈ T '' K := mem_image_of_mem T hx
    refine ⟨φ (T x), hφmaps hτ, ?_⟩
    rw [hφeq _ hτ]
    exact hK.1.invFunOn_time hx
  have hmem : c' t' ∈ K := hK.2 (hcurve.isTimeGraph_image hTc hT) hsub (mem_image_of_mem c' ht')
  exact hgrow (T (c' t')) (mem_image_of_mem T hmem) (hK.1.invFunOn_time hmem).symm

end

/-- **Every causal curve lies on an inextensible one, parametrised by the time function** — in
any causality carrying a continuous function `T` strictly increasing along `≤_M`, for curves of
any open set `W` over any interval. The inextensible curve `γ` over `J` satisfies `T ∘ γ = id` on
`J`: it is Barbot's "the restriction of `t` on this extended curve is a diffeomorphism onto"
its image, `J`. Zorn's lemma on time graphs ordered by inclusion. -/
theorem exists_inextensible_of_timeFunction (hTc : Continuous T)
    (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y) (hc : P.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), P.Inextensible W J γ ∧ c '' I ⊆ γ '' J ∧ ∀ τ ∈ J, T (γ τ) = τ := by
  haveI : Nonempty M := ⟨c hc.nonempty.some⟩
  obtain ⟨K, hsub, hK⟩ := zorn_subset_nonempty {K | P.IsTimeGraph W T K}
    (fun ch hch hchain hne => ⟨⋃₀ ch, isTimeGraph_sUnion hchain hne hch,
      fun _ hs => subset_sUnion_of_mem hs⟩) (c '' I) (hc.isTimeGraph_image hTc hT)
  refine ⟨T '' K, invFunOn T K, IsTimeGraph.inextensible_of_maximal hTc hT hK, ?_,
    fun τ hτ => (IsTimeGraph.time_invFunOn hτ).2⟩
  rw [hK.1.image_invFunOn]
  exact hsub

theorem curvesExtendOn_top : P.CurvesExtendOn ⊤ ↔ P.CurvesExtend := Iff.rfl

/-- **`CurvesExtendOn W` holds for every open `W`** in a causality with a continuous function
strictly increasing along `≤_M` (`exists_inextensible_of_timeFunction`, `CurvesExtend.lean`). -/
theorem curvesExtendOn_of_timeFunction {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, P.le ⊤ x y → x ≠ y → T x < T y) (W : Opens M) : P.CurvesExtendOn W :=
  fun _ _ _ hab hc => by
    obtain ⟨J, γ, h1, h2, -⟩ :=
      exists_inextensible_of_timeFunction hTc hT (hc.causalCurveIn_Icc hab)
    exact ⟨J, γ, h1, h2⟩

/-- **Curves extend where there is a time function** (`time_function ⇒ curves_extend`). -/
theorem HasTimeFunction.curvesExtend (h : P.HasTimeFunction) : P.CurvesExtend := by
  obtain ⟨_, hTc, hT⟩ := h
  exact curvesExtendOn_top.1 (curvesExtendOn_of_timeFunction hTc hT ⊤)

end TimeFunction

/-! ### Abstract morphisms -/

section Morphism

variable {N : Type v} [TopologicalSpace N]

/-- **An abstract `𝕄≥0`-morphism defined on the open set `W` of `M`** (reading of
`ETT.tex:1849–1852`: "a local homeomorphism and a morphism of topological spacetimes", made a
local isomorphism). `φ` is continuous on `W`, maps the open subsets of `W` to open sets, maps the
relations of every open `V ⊆ W` into those of every open `U ⊇ φ(V)` (a strong morphism, in the
form `StrongMorphism.le_of_mapsTo`), and every point of `W` has an open neighbourhood on which `φ`
is injective and matches the relations of every smaller open set with those of its image (a local
isomorphism, `LocalIsomorphism`). -/
structure IsEMorphismOn (P : Precausality M) (Q : Precausality N) (W : Opens M) (φ : M → N) :
    Prop where
  continuousOn : ContinuousOn φ W
  isOpen_image : ∀ V : Opens M, V ≤ W → IsOpen (φ '' V)
  map_le : ∀ (V : Opens M) (U : Opens N), V ≤ W → MapsTo φ V U →
    ∀ ⦃x y : M⦄, P.le V x y → Q.le U (φ x) (φ y)
  map_lt : ∀ (V : Opens M) (U : Opens N), V ≤ W → MapsTo φ V U →
    ∀ ⦃x y : M⦄, P.lt V x y → Q.lt U (φ x) (φ y)
  locally : ∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ InjOn φ V ∧
    ∀ V' : Opens M, V' ≤ V → ∀ U : Opens N, (U : Set N) = φ '' V' → ∀ y ∈ V', ∀ z ∈ V',
      (P.le V' y z ↔ Q.le U (φ y) (φ z)) ∧ (P.lt V' y z ↔ Q.lt U (φ y) (φ z))

/-- **An abstract `𝕄≥0`-morphism** `M → N`: `IsEMorphismOn` on `M` itself. It is exactly a strong
morphism which is a local isomorphism (`isEMorphism_iff`). -/
def IsEMorphism (P : Precausality M) (Q : Precausality N) (φ : M → N) : Prop := IsEMorphismOn P Q ⊤ φ

variable {P : Precausality M} {Q : Precausality N} {W : Opens M} {φ : M → N}

namespace IsEMorphismOn

/-- **Push-forward of a causal curve**: the image of a future causal curve of `V ⊆ W` is a future
causal curve of every open `U ⊇ φ(V)`. -/
theorem causalCurveOn_comp (h : IsEMorphismOn P Q W φ) {V : Opens M} (hVW : V ≤ W)
    {U : Opens N} (hVU : MapsTo φ V U) {d : ℝ → M} {a b : ℝ} (hd : P.CausalCurveOn V d a b) :
    Q.CausalCurveOn U (φ ∘ d) a b where
  mem t ht := hVU (hd.mem t ht)
  rel t ht N' hN' hN't := by
    have hO : IsOpen ((W : Set M) ∩ φ ⁻¹' N') :=
      h.continuousOn.isOpen_inter_preimage W.isOpen N'.isOpen
    let V' : Opens M := V ⊓ ⟨_, hO⟩
    obtain ⟨l, u, hl, hu, hrel⟩ :=
      hd.rel t ht V' inf_le_left ⟨hd.mem t ht, hVW (hd.mem t ht), hN't⟩
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
      h.map_le V' N' (inf_le_left.trans hVW) (fun z hz => hz.2.2) (hrel s hs s' hs' h1 h2 h3)⟩

/-- The image of a causal curve over an interval. -/
theorem causalCurveIn_comp (h : IsEMorphismOn P Q W φ) {V : Opens M} (hVW : V ≤ W)
    {U : Opens N} (hVU : MapsTo φ V U) {I : Set ℝ} {d : ℝ → M} (hd : P.CausalCurveIn V I d) :
    Q.CausalCurveIn U I (φ ∘ d) :=
  ⟨hd.nonempty, hd.ordConnected, fun a ha b hb => h.causalCurveOn_comp hVW hVU (hd.curve a ha b hb)⟩

/-- A left inverse of `φ` on `W` inverts it on the image of every `V ⊆ W`. -/
theorem leftInvOn_image {g : N → M} (hg : LeftInvOn g φ W) {V : Opens M} (hVW : V ≤ W)
    {U : Opens N} (hU : (U : Set N) = φ '' V) {y : N} (hy : y ∈ U) : g y ∈ V ∧ φ (g y) = y := by
  rw [← SetLike.mem_coe, hU] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [hg (hVW hx)]
  exact ⟨hx, rfl⟩

/-- **Pull-back of a causal curve** along a morphism injective on `W`: a future causal curve of
the image `U = φ(V)` of an open `V ⊆ W`, read through a left inverse of `φ`, is a future causal
curve of `V`. -/
theorem causalCurveOn_invComp (h : IsEMorphismOn P Q W φ) {g : N → M} (hg : LeftInvOn g φ W)
    {V : Opens M} (hVW : V ≤ W) {U : Opens N} (hU : (U : Set N) = φ '' V) {e : ℝ → N} {a b : ℝ}
    (he : Q.CausalCurveOn U e a b) : P.CausalCurveOn V (g ∘ e) a b where
  mem t ht := (leftInvOn_image hg hVW hU (he.mem t ht)).1
  rel t ht N' hN' hxN' := by
    have hkey := leftInvOn_image hg hVW hU (he.mem t ht)
    obtain ⟨V0, hV0W, hxV0, -, hmatch⟩ := h.locally (g (e t)) (hVW hkey.1)
    let V'' : Opens M := N' ⊓ V0
    let U'' : Opens N := ⟨φ '' V'', h.isOpen_image V'' (inf_le_right.trans hV0W)⟩
    have hetU'' : e t ∈ U'' := ⟨g (e t), ⟨hxN', hxV0⟩, hkey.2⟩
    have hU''U : U'' ≤ U := by
      rintro y ⟨z, hz, rfl⟩
      rw [← SetLike.mem_coe, hU]
      exact ⟨z, hN' hz.1, rfl⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := he.rel t ht U'' hU''U hetU''
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    have hD := hrel s hs s' hs' h1 h2 h3
    obtain ⟨y, hy, hys⟩ := Q.le_mem_left hD
    obtain ⟨y', hy', hys'⟩ := Q.le_mem_right hD
    have hgy : g (e s) = y := by rw [← hys, hg (hV0W hy.2)]
    have hgy' : g (e s') = y' := by rw [← hys', hg (hV0W hy'.2)]
    have hC : P.le V'' y y' :=
      ((hmatch V'' inf_le_right U'' rfl y hy y' hy').1).2 (by rw [hys, hys']; exact hD)
    show P.le N' (g (e s)) (g (e s'))
    rw [hgy, hgy']
    exact P.le_mono inf_le_left hC

theorem causalCurveIn_invComp (h : IsEMorphismOn P Q W φ) {g : N → M} (hg : LeftInvOn g φ W)
    {V : Opens M} (hVW : V ≤ W) {U : Opens N} (hU : (U : Set N) = φ '' V) {I : Set ℝ}
    {e : ℝ → N} (he : Q.CausalCurveIn U I e) : P.CausalCurveIn V I (g ∘ e) :=
  ⟨he.nonempty, he.ordConnected, fun a ha b hb => h.causalCurveOn_invComp hg hVW hU (he.curve a ha b hb)⟩

/-- **Inextensibility is transported** along a morphism injective on `W`, between an open `V ⊆ W`
and its image `U = φ(V)`, each seen as a spacetime. -/
theorem inextensible_iff_invComp (h : IsEMorphismOn P Q W φ) (hinj : InjOn φ W) {g : N → M}
    (hg : LeftInvOn g φ W) {V : Opens M} (hVW : V ≤ W) {U : Opens N}
    (hU : (U : Set N) = φ '' V) {I : Set ℝ} {e : ℝ → N} (heU : ∀ t ∈ I, e t ∈ U) :
    Q.Inextensible U I e ↔ P.Inextensible V I (g ∘ e) := by
  have hmaps : MapsTo φ V U := fun x hx => by
    show φ x ∈ (U : Set N); rw [hU]; exact mem_image_of_mem φ hx
  have hφg : ∀ t ∈ I, φ (g (e t)) = e t := fun t ht => (leftInvOn_image hg hVW hU (heU t ht)).2
  constructor
  · rintro ⟨hcurve, hnot⟩
    refine ⟨h.causalCurveIn_invComp hg hVW hU hcurve, ?_⟩
    rintro ⟨I', c', hc', ⟨ψ, h1, h2, h3, h4⟩, ⟨t', ht', h5⟩⟩
    refine hnot ⟨I', φ ∘ c', h.causalCurveIn_comp hVW hmaps hc',
      ⟨ψ, h1, h2, h3, fun t ht => ?_⟩, ⟨t', ht', fun t ht heq => h5 t ht ?_⟩⟩
    · simp only [comp_apply]; rw [h4 t ht]; exact hφg t ht
    · refine hinj (hVW (hc'.mem ht')) (hVW (leftInvOn_image hg hVW hU (heU t ht)).1) ?_
      simp only [comp_apply] at heq ⊢
      rw [heq, hφg t ht]
  · rintro ⟨hcurve, hnot⟩
    refine ⟨(h.causalCurveIn_comp hVW hmaps hcurve).congr fun t ht => hφg t ht, ?_⟩
    rintro ⟨I', e', he', ⟨ψ, h1, h2, h3, h4⟩, ⟨t', ht', h5⟩⟩
    refine hnot ⟨I', g ∘ e', h.causalCurveIn_invComp hg hVW hU he',
      ⟨ψ, h1, h2, h3, fun t ht => ?_⟩, ⟨t', ht', fun t ht heq => h5 t ht ?_⟩⟩
    · simp only [comp_apply]; rw [h4 t ht]
    · have h' := congrArg φ heq
      simp only [comp_apply] at h'
      rwa [(leftInvOn_image hg hVW hU (he'.mem ht')).2, hφg t ht] at h'

/-- The same transport, read from `M`: a curve `d` of `V` is inextensible in `V` iff `φ ∘ d` is
inextensible in `φ(V)`. -/
theorem inextensible_iff_comp (h : IsEMorphismOn P Q W φ) (hinj : InjOn φ W) {g : N → M}
    (hg : LeftInvOn g φ W) {V : Opens M} (hVW : V ≤ W) {U : Opens N}
    (hU : (U : Set N) = φ '' V) {I : Set ℝ} {d : ℝ → M} (hdV : ∀ t ∈ I, d t ∈ V) :
    P.Inextensible V I d ↔ Q.Inextensible U I (φ ∘ d) := by
  have hmaps : MapsTo φ V U := fun x hx => by
    show φ x ∈ (U : Set N); rw [hU]; exact mem_image_of_mem φ hx
  rw [h.inextensible_iff_invComp hinj hg hVW hU (e := φ ∘ d) (fun t ht => hmaps (hdV t ht))]
  exact (inextensible_congr fun t ht => by
    simp only [comp_apply]; exact hg (hVW (hdV t ht))).symm

/-- **Cauchy surfaces are transported** along a morphism injective on `W`: `S ⊆ V` is a Cauchy
surface of `V` iff `φ(S)` is a Cauchy surface of `φ(V)`. -/
theorem isCauchySurfaceOn_image_iff (h : IsEMorphismOn P Q W φ) (hinj : InjOn φ W)
    {V : Opens M} (hVW : V ≤ W) {U : Opens N} (hU : (U : Set N) = φ '' V) {S : Set M}
    (hS : S ⊆ V) : P.IsCauchySurfaceOn V S ↔ Q.IsCauchySurfaceOn U (φ '' S) := by
  have hmaps : MapsTo φ V U := fun x hx => by
    show φ x ∈ (U : Set N); rw [hU]; exact mem_image_of_mem φ hx
  constructor
  · intro hC I e he
    obtain ⟨t₀, ht₀⟩ := he.1.nonempty
    have hne : Nonempty M := by
      have := he.1.mem ht₀
      rw [← SetLike.mem_coe, hU] at this
      obtain ⟨x, -, -⟩ := this
      exact ⟨x⟩
    set g := invFunOn φ W
    have hg : LeftInvOn g φ W := hinj.leftInvOn_invFunOn
    have heU : ∀ t ∈ I, e t ∈ U := fun t ht => he.1.mem ht
    obtain ⟨x, ⟨⟨t, ht, rfl⟩, hxS⟩, huniq⟩ :=
      hC I (g ∘ e) ((h.inextensible_iff_invComp hinj hg hVW hU heU).1 he)
    have hφg := (leftInvOn_image hg hVW hU (heU t ht)).2
    refine ⟨e t, ⟨⟨t, ht, rfl⟩, ⟨_, hxS, hφg⟩⟩, ?_⟩
    rintro y ⟨⟨t', ht', rfl⟩, ⟨s, hs, hse⟩⟩
    have hgs : g (e t') = s := by rw [← hse, hg (hVW (hS hs))]
    have := huniq (g (e t')) ⟨⟨t', ht', rfl⟩, hgs ▸ hs⟩
    rw [← (leftInvOn_image hg hVW hU (heU t' ht')).2, this, comp_apply, hφg]
  · intro hD I d hd
    obtain ⟨t₀, ht₀⟩ := hd.1.nonempty
    haveI : Nonempty M := ⟨d t₀⟩
    set g := invFunOn φ W
    have hg : LeftInvOn g φ W := hinj.leftInvOn_invFunOn
    have hdV : ∀ t ∈ I, d t ∈ V := fun t ht => hd.1.mem ht
    obtain ⟨y, ⟨⟨t, ht, rfl⟩, ⟨s, hs, hse⟩⟩, huniq⟩ :=
      hD I (φ ∘ d) ((h.inextensible_iff_comp hinj hg hVW hU hdV).1 hd)
    have hds : d t = s := hinj (hVW (hdV t ht)) (hVW (hS hs)) hse.symm
    refine ⟨d t, ⟨⟨t, ht, rfl⟩, hds ▸ hs⟩, ?_⟩
    rintro x ⟨⟨t', ht', rfl⟩, hx⟩
    have := huniq (φ (d t')) ⟨⟨t', ht', rfl⟩, ⟨d t', hx, rfl⟩⟩
    exact hinj (hVW (hdV t' ht')) (hVW (hdV t ht)) this

end IsEMorphismOn

end Morphism

end Precausality

/-! ### The bridges

By `Iff.rfl` for the predicates which are definitions over `CurveOn`, and field by field for the
structures and what is built on them. -/

namespace Causality

section Bridges

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] (C : Causality M)

theorem causalCurveOn_iff_toPrecausality (W : Opens M) (c : ℝ → M) (a b : ℝ) :
    C.CausalCurveOn W c a b ↔ C.toPrecausality.CausalCurveOn W c a b := Iff.rfl

theorem chronalCurveOn_iff_toPrecausality (W : Opens M) (c : ℝ → M) (a b : ℝ) :
    C.ChronalCurveOn W c a b ↔ C.toPrecausality.ChronalCurveOn W c a b := Iff.rfl

theorem causallyArcConnectedOn_iff_toPrecausality (W : Opens M) :
    C.CausallyArcConnectedOn W ↔ C.toPrecausality.CausallyArcConnectedOn W := Iff.rfl

theorem causallyArcConnected_iff_toPrecausality :
    C.CausallyArcConnected ↔ C.toPrecausality.CausallyArcConnected := Iff.rfl

theorem leNested_iff_toPrecausality (C' : Causality M) :
    C.LeNested C' ↔ C.toPrecausality.LeNested C'.toPrecausality := Iff.rfl

theorem curveNestedOn_iff_toPrecausality (C' : Causality M) (W : Opens M) :
    C.CurveNestedOn C' W ↔ C.toPrecausality.CurveNestedOn C'.toPrecausality W := Iff.rfl

theorem causalCurveIn_iff_toPrecausality (W : Opens M) (I : Set ℝ) (c : ℝ → M) :
    C.CausalCurveIn W I c ↔ C.toPrecausality.CausalCurveIn W I c :=
  ⟨fun h => ⟨h.nonempty, h.ordConnected, h.curve⟩, fun h => ⟨h.nonempty, h.ordConnected, h.curve⟩⟩

theorem strictlyExtends_iff_toPrecausality (W : Opens M) (I : Set ℝ) (c : ℝ → M) (I' : Set ℝ)
    (c' : ℝ → M) :
    C.StrictlyExtends W I c I' c' ↔ C.toPrecausality.StrictlyExtends W I c I' c' :=
  ⟨fun h => ⟨(C.causalCurveIn_iff_toPrecausality W I' c').1 h.curve, h.reparam, h.grows⟩,
    fun h => ⟨(C.causalCurveIn_iff_toPrecausality W I' c').2 h.curve, h.reparam, h.grows⟩⟩

theorem extensible_iff_toPrecausality (W : Opens M) (I : Set ℝ) (c : ℝ → M) :
    C.Extensible W I c ↔ C.toPrecausality.Extensible W I c :=
  exists_congr fun I' => exists_congr fun c' => C.strictlyExtends_iff_toPrecausality W I c I' c'

theorem inextensible_iff_toPrecausality (W : Opens M) (I : Set ℝ) (c : ℝ → M) :
    C.Inextensible W I c ↔ C.toPrecausality.Inextensible W I c :=
  and_congr (C.causalCurveIn_iff_toPrecausality W I c)
    (not_congr (C.extensible_iff_toPrecausality W I c))

theorem curvesExtendOn_iff_toPrecausality (W : Opens M) :
    C.CurvesExtendOn W ↔ C.toPrecausality.CurvesExtendOn W :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
      and_congr (C.inextensible_iff_toPrecausality W _ _) Iff.rfl

theorem curvesExtend_iff_toPrecausality :
    C.CurvesExtend ↔ C.toPrecausality.CurvesExtend :=
  C.curvesExtendOn_iff_toPrecausality ⊤

theorem isCauchySurfaceOn_iff_toPrecausality (W : Opens M) (S : Set M) :
    C.IsCauchySurfaceOn W S ↔ C.toPrecausality.IsCauchySurfaceOn W S :=
  forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr (C.inextensible_iff_toPrecausality W _ _) Iff.rfl

theorem isCauchySurface_iff_toPrecausality (S : Set M) :
    C.IsCauchySurface S ↔ C.toPrecausality.IsCauchySurface S :=
  C.isCauchySurfaceOn_iff_toPrecausality ⊤ S

theorem isCauchyInclusion_iff_toPrecausality (A B : Opens M) :
    Causal.IsCauchyInclusion C A B ↔ C.toPrecausality.IsCauchyInclusion A B :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun S =>
    and_congr Iff.rfl (and_congr (C.isCauchySurfaceOn_iff_toPrecausality A S)
      (C.isCauchySurfaceOn_iff_toPrecausality B S)))))

theorem chronalHomotopyOn_iff_toPrecausality (W : Opens M) (Γ : ℝ → ℝ → M) (γ₀ γ₁ : ℝ → M) :
    C.ChronalHomotopyOn W Γ γ₀ γ₁ ↔ C.toPrecausality.ChronalHomotopyOn W Γ γ₀ γ₁ :=
  ⟨fun h => ⟨h.continuousOn, h.chronalCurveOn, h.fix_zero, h.fix_one, h.eqOn_zero, h.eqOn_one⟩,
    fun h => ⟨h.continuousOn, h.chronalCurveOn, h.fix_zero, h.fix_one, h.eqOn_zero, h.eqOn_one⟩⟩

theorem chronallyHomotopicOn_iff_toPrecausality (W : Opens M) (γ₀ γ₁ : ℝ → M) :
    C.ChronallyHomotopicOn W γ₀ γ₁ ↔ C.toPrecausality.ChronallyHomotopicOn W γ₀ γ₁ :=
  exists_congr fun Γ => C.chronalHomotopyOn_iff_toPrecausality W Γ γ₀ γ₁

theorem futureOneConnectedOn_iff_toPrecausality (W : Opens M) :
    C.FutureOneConnectedOn W ↔ C.toPrecausality.FutureOneConnectedOn W :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun γ₀ => forall_congr' fun γ₁ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => forall_congr' fun _ =>
        C.chronallyHomotopicOn_iff_toPrecausality W γ₀ γ₁

theorem futureOneConnected_iff_toPrecausality :
    C.FutureOneConnected ↔ C.toPrecausality.FutureOneConnected :=
  C.futureOneConnectedOn_iff_toPrecausality ⊤

theorem isEMorphismOn_iff_toPrecausality (D : Causality N) (W : Opens M) (φ : M → N) :
    Causal.IsEMorphismOn C D W φ ↔ C.toPrecausality.IsEMorphismOn D.toPrecausality W φ :=
  ⟨fun h => ⟨h.continuousOn, h.isOpen_image, h.map_le, h.map_lt, h.locally⟩,
    fun h => ⟨h.continuousOn, h.isOpen_image, h.map_le, h.map_lt, h.locally⟩⟩

theorem isEMorphism_iff_toPrecausality (D : Causality N) (φ : M → N) :
    Causal.IsEMorphism C D φ ↔ C.toPrecausality.IsEMorphism D.toPrecausality φ :=
  C.isEMorphismOn_iff_toPrecausality D ⊤ φ

end Bridges

end Causality

end Causal
