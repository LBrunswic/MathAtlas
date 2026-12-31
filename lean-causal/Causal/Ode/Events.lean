import Causal.Ode.Solutions
import Causal.Complete.Compact
import Causal.ExtensibleAlongCurve
import Causal.GluingCurves
import Causal.LadderLocal
import Causal.Morphism

/-!
# The spacetime of events of an ordinary differential equation

`def:ode-causality` and `thm:ode-events` of `lectures/ett/14-ode.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> For an open set $U$ of $\Omega$, and $p=(t,x)$ and $q=(t',x')$ in $U$, we write $p\leq_Uq$ if $p=q$, or if $t<t'$ and if there is a solution $\xi$ on
> $[t,t']$ with $\xi(t)=x$, $\xi(t')=x'$, and $(s,\xi(s))\in U$ for all $s\in[t,t']$. The relation $\ll_U$ is empty. (`def:ode-causality`)

> (1) The relations $\leq_U$ and $\ll_U$ form a causality on $\Omega$. The spacetime $\Omega$ is causally arc-connected and without end point.
> (2) It is globally hyperbolic, hence complete. (3) A causal curve $c:I\to\Omega$ is inextensible if and only if its image is the graph of a maximal
> solution. (`thm:ode-events`)

The spacetime is the subtype `F.dom`, that is `Ω` with the topology induced by `ℝ × E`; an event is `p : F.dom`, its time is `p.1.1`
and its position `p.1.2`.

* `Field.life p`, `Field.sol p`: the interval of definition and the values of the maximal solution through `p`
  (`isOpen_life`, `ordConnected_life`, `isSolution_sol`, `subset_life`, `eqOn_sol`); `Field.orbit p`: its graph.
* `causality F`: `p ≤_U q` if a solution on `[t, t']` goes from `p` to `q` in `U`; `≪_U` is empty. `causality_le_iff` is the
  printed form, `le_iff_orbit` the form with the maximal solution.
* `causallyArcConnected`, `noCausalEndpoint`, `globallyHyperbolic`, `complete`.
* `inextensible_iff`: a causal curve is inextensible if and only if its image is the graph of a maximal solution. The constant
  curves are included: they are extensible.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: not separable |
| `Ω` not empty | ⚠ weakened: not used |
| (3) any causal curve, a constant one included | ✓ carried; the graph of a maximal solution is never one point |
| « maximal solution » | ✓ `F.life p`, `F.sol p`; it is `Ode.Maximal` by `maximal_sol` (`Causal.Ode.Speed`) |

## SCOPE (disclosed)

`E` is any real Banach space: it is not asked to be separable. The definition of the causality and `causallyArcConnected` do not use
that `E` is complete.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The causality -/

section Causality

variable (F : Field E)

/-- `p ≤_U q`: a solution goes from `p` to `q` in `U`. For `t = t'` this says `p = q ∈ U`. -/
def Field.Le (U : Set F.dom) (p q : F.dom) : Prop :=
  p.1.1 ≤ q.1.1 ∧ ∃ ξ : ℝ → E, ξ p.1.1 = p.1.2 ∧ ξ q.1.1 = q.1.2 ∧ F.IsSolution (Icc p.1.1 q.1.1) ξ ∧
    ∀ s ∈ Icc p.1.1 q.1.1, (s, ξ s) ∈ (Subtype.val '' U : Set (ℝ × E))

variable {F} {U V : Set F.dom} {p q r : F.dom}

theorem isSolution_singleton {t : ℝ} {ξ : ℝ → E} (h : (t, ξ t) ∈ F.dom) : F.IsSolution (Icc t t) ξ := by
  intro s hs
  obtain rfl : s = t := le_antisymm hs.2 hs.1
  exact ⟨h, HasFDerivWithinAt.of_subsingleton (by simp)⟩

theorem Field.Le.refl (h : p ∈ U) : F.Le U p p := by
  refine ⟨le_rfl, fun _ => p.1.2, rfl, rfl, isSolution_singleton p.2, fun s hs => ?_⟩
  obtain rfl : s = p.1.1 := le_antisymm hs.2 hs.1
  exact ⟨p, h, rfl⟩

theorem Field.Le.mem_left (h : F.Le U p q) : p ∈ U := by
  obtain ⟨hle, ξ, h1, -, -, h4⟩ := h
  obtain ⟨m, hm, e⟩ := h4 _ ⟨le_rfl, hle⟩
  rwa [show m = p from Subtype.ext (by rw [e, h1])] at hm

theorem Field.Le.mem_right (h : F.Le U p q) : q ∈ U := by
  obtain ⟨hle, ξ, -, h1, -, h4⟩ := h
  obtain ⟨m, hm, e⟩ := h4 _ ⟨hle, le_rfl⟩
  rwa [show m = q from Subtype.ext (by rw [e, h1])] at hm

theorem Field.Le.trans (h : F.Le U p q) (h' : F.Le U q r) : F.Le U p r := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  obtain ⟨hle', ζ, k1, k2, k3, k4⟩ := h'
  refine ⟨hle.trans hle', _, ?_, ?_, h3.piecewise hle hle' k3 (h2.trans k1.symm), fun s hs => ?_⟩
  · simpa [hle] using h1
  · rcases hle'.eq_or_lt with e | hlt
    · simp only [e, le_refl, if_true]; rw [← e, h2, ← k1, e, k2]
    · simpa [not_le.2 hlt] using k2
  · by_cases hsq : s ≤ q.1.1
    · simpa [hsq] using h4 s ⟨hs.1, hsq⟩
    · simpa [hsq] using k4 s ⟨(not_le.1 hsq).le, hs.2⟩

theorem Field.Le.mono (hUV : U ⊆ V) (h : F.Le U p q) : F.Le V p q := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  exact ⟨hle, ξ, h1, h2, h3, fun s hs => image_mono hUV (h4 s hs)⟩

/-- `p = q` when the times are equal. -/
theorem Field.Le.eq_of_time (h : F.Le U p q) (ht : p.1.1 = q.1.1) : p = q := by
  obtain ⟨-, ξ, h1, h2, -, -⟩ := h
  exact Subtype.ext (Prod.ext ht (by rw [← h1, ← h2, ht]))

variable (F)

/-- The precausality of the events. -/
def precausality : Precausality F.dom where
  le U := F.Le U
  lt _ _ _ := False
  le_mem_left h := h.mem_left
  le_mem_right h := h.mem_right
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl h := Field.Le.refl h
  le_trans h h' := h.trans h'
  lt_trans h _ := h
  le_mono h _ _ h' := h'.mono h
  lt_mono _ _ _ h := h

variable {F}

open scoped Classical in
/-- The graph of `ξ`, as a map to the events; `p₀` is a value off the domain. -/
noncomputable def Field.lift (F : Field E) (p₀ : F.dom) (ξ : ℝ → E) (s : ℝ) : F.dom :=
  if h : (s, ξ s) ∈ F.dom then ⟨(s, ξ s), h⟩ else p₀

omit [NormedSpace ℝ E] in
theorem Field.lift_val {p₀ : F.dom} {ξ : ℝ → E} {s : ℝ} (h : (s, ξ s) ∈ F.dom) : (F.lift p₀ ξ s).1 = (s, ξ s) := by
  rw [Field.lift, dif_pos h]

omit [NormedSpace ℝ E] in
theorem Field.lift_eq {p₀ : F.dom} {ξ : ℝ → E} (h : ξ p.1.1 = p.1.2) : F.lift p₀ ξ p.1.1 = p :=
  Subtype.ext (by rw [Field.lift_val (by rw [h]; exact p.2), h])

/-- **A graph is a causal curve.** -/
theorem curveOn_lift {W : Opens F.dom} {p₀ : F.dom} {ξ : ℝ → E} {a b : ℝ} (h : F.IsSolution (Icc a b) ξ)
    (hW : ∀ s ∈ Icc a b, F.lift p₀ ξ s ∈ W) : CurveOn (precausality F).le W (F.lift p₀ ξ) a b := by
  refine ⟨hW, fun t ht N _ htN => ?_⟩
  have hc : ContinuousWithinAt (fun s => (s, ξ s)) (Icc a b) t := continuousWithinAt_id.prodMk (h.continuousOn t ht)
  have hN : Subtype.val '' (N : Set F.dom) ∈ 𝓝 (t, ξ t) :=
    (F.dom.isOpen.isOpenMap_subtype_val _ N.isOpen).mem_nhds ⟨_, htN, Field.lift_val (h t ht).1⟩
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1 (hc hN)
  refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 => ?_⟩
  have e := Field.lift_val (p₀ := p₀) (h s hs).1
  have e' := Field.lift_val (p₀ := p₀) (h s' hs').1
  refine ⟨by rw [e, e']; exact h2.le, ξ, by rw [e], by rw [e'], ?_, ?_⟩ <;> rw [e, e']
  · exact h.mono (Icc_subset_Icc hs.1 hs'.2)
  · intro x hx
    refine hδN ⟨?_, Icc_subset_Icc hs.1 hs'.2 hx⟩
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

theorem exists_curveOn {W : Opens F.dom} (h : F.Le W p q) :
    ∃ c : ℝ → F.dom, CurveOn (precausality F).le W c 0 1 ∧ c 0 = p ∧ c 1 = q := by
  rcases h.1.eq_or_lt with e | hlt
  · rw [← h.eq_of_time e]
    exact CurveOn.exists_const (fun _ h => (precausality F).le_refl h) h.mem_left
  · obtain ⟨-, ξ, h1, h2, h3, h4⟩ := h
    obtain ⟨c, hc, e0, e1⟩ := (curveOn_lift (W := W) (p₀ := p) h3 (fun s hs => by
      obtain ⟨m, hm, e⟩ := h4 s hs
      rwa [show F.lift p ξ s = m from Subtype.ext (by rw [Field.lift_val (h3 s hs).1, e])])).exists_unit hlt
    exact ⟨c, hc, e0.trans (Field.lift_eq h1), e1.trans (Field.lift_eq h2)⟩

variable (F)

/-- **The causality of the equation** (`def:ode-causality`; `thm:ode-events` (1)). -/
def causality : Causality F.dom where
  toPrecausality := precausality F
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues := (precausality F).glues_of_curves (fun _ _ _ h => exists_curveOn h) (fun _ _ _ h => h.elim)

variable {F}

theorem causality_le {W : Opens F.dom} : (causality F).le W p q ↔ F.Le W p q := Iff.rfl

theorem causality_not_lt {W : Opens F.dom} : ¬ (causality F).lt W p q := id

/-- `def:ode-causality` as printed. -/
theorem causality_le_iff {W : Opens F.dom} (hp : p ∈ W) : (causality F).le W p q ↔ p = q ∨ p.1.1 < q.1.1 ∧ ∃ ξ : ℝ → E,
    F.IsSolution (Icc p.1.1 q.1.1) ξ ∧ ξ p.1.1 = p.1.2 ∧ ξ q.1.1 = q.1.2 ∧
      ∀ s ∈ Icc p.1.1 q.1.1, ∃ m ∈ W, m.1 = (s, ξ s) := by
  constructor
  · intro h
    rcases h.1.eq_or_lt with e | hlt
    · exact .inl (Field.Le.eq_of_time h e)
    · obtain ⟨-, ξ, h1, h2, h3, h4⟩ := h
      exact .inr ⟨hlt, ξ, h3, h1, h2, h4⟩
  · rintro (rfl | ⟨hlt, ξ, h3, h1, h2, h4⟩)
    · exact (causality F).le_refl hp
    · exact ⟨hlt.le, ξ, h1, h2, h3, h4⟩

/-- `thm:ode-events` (1): causally arc-connected. -/
theorem causallyArcConnected (F : Field E) : (causality F).CausallyArcConnected := by
  intro U _ p q
  refine ⟨⟨fun h => exists_curveOn h, ?_⟩, ⟨fun h => h.elim, ?_⟩⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.le_of_le le_rfl zero_le_one le_rfl
  · rintro ⟨c, hc, rfl, rfl⟩
    exact hc.lt_of_lt le_rfl zero_lt_one le_rfl

/-- Time increases. -/
theorem time_lt {W : Opens F.dom} (h : (causality F).le W p q) (hne : p ≠ q) : p.1.1 < q.1.1 :=
  lt_of_le_of_ne h.1 fun e => hne (Field.Le.eq_of_time h e)

theorem isCausal (F : Field E) : (causality F).IsCausal := by
  intro p q h h'
  exact Field.Le.eq_of_time h (le_antisymm h.1 h'.1)

omit [NormedSpace ℝ E] in
theorem continuous_time : Continuous fun p : F.dom => p.1.1 := by fun_prop

end Causality

/-! ### The maximal solution through an event -/

section Life

/-- The interval of definition of the maximal solution through `p`. -/
def Field.life (F : Field E) (p : F.dom) : Set ℝ := {s | ∃ ξ : ℝ → E, ξ p.1.1 = p.1.2 ∧ F.IsSolution (uIcc p.1.1 s) ξ}

open scoped Classical in
/-- The values of the maximal solution through `p`. -/
noncomputable def Field.sol (F : Field E) (p : F.dom) (s : ℝ) : E := if h : s ∈ F.life p then h.choose s else 0

/-- The graph of the maximal solution through `p`. -/
def Field.orbit (F : Field E) (p : F.dom) : Set F.dom := {q | q.1.1 ∈ F.life p ∧ F.sol p q.1.1 = q.1.2}

variable {F : Field E} {p q r : F.dom}

/-- **Every solution through `p` is a restriction of the maximal one**, the interval. -/
theorem subset_life {I : Set ℝ} (hI : I.OrdConnected) {ξ : ℝ → E} (h : F.IsSolution I ξ) (hp : p.1.1 ∈ I) (he : ξ p.1.1 = p.1.2) :
    I ⊆ F.life p := fun _ hs => ⟨ξ, he, h.mono (hI.uIcc_subset hp hs)⟩

/-- **Every solution through `p` is a restriction of the maximal one**, the values. -/
theorem eqOn_sol {I : Set ℝ} (hI : I.OrdConnected) {ξ : ℝ → E} (h : F.IsSolution I ξ) (hp : p.1.1 ∈ I) (he : ξ p.1.1 = p.1.2) :
    EqOn (F.sol p) ξ I := by
  intro s hs
  have hl := subset_life hI h hp he hs
  have h1 := hl.choose_spec
  rw [Field.sol, dif_pos hl]
  exact Solution.eqOn ordConnected_uIcc h1.2 (h.mono (hI.uIcc_subset hp hs)) left_mem_uIcc (h1.1.trans he.symm) right_mem_uIcc

theorem mem_life (p : F.dom) : p.1.1 ∈ F.life p :=
  ⟨fun _ => p.1.2, rfl, by rw [uIcc_self, ← Icc_self]; exact isSolution_singleton p.2⟩

theorem sol_time (p : F.dom) : F.sol p p.1.1 = p.1.2 := by
  have := eqOn_sol (p := p) ordConnected_Icc (isSolution_singleton (ξ := fun _ => p.1.2) p.2) ⟨le_rfl, le_rfl⟩ rfl
  exact this ⟨le_rfl, le_rfl⟩

theorem ordConnected_life (p : F.dom) : (F.life p).OrdConnected := by
  have key : ∀ s ∈ F.life p, uIcc p.1.1 s ⊆ F.life p := fun s ⟨ξ, h1, h2⟩ => subset_life ordConnected_uIcc h2 left_mem_uIcc h1
  refine ⟨fun x hx y hy z hz => ?_⟩
  rcases le_total p.1.1 z with h | h
  · exact key y hy (mem_uIcc.2 (.inl ⟨h, hz.2⟩))
  · exact key x hx (mem_uIcc.2 (.inr ⟨hz.1, h⟩))

theorem mem_orbit_self (p : F.dom) : p ∈ F.orbit p := ⟨mem_life p, sol_time p⟩

variable [CompleteSpace E]

/-- Around a segment of the life of `p`, there is a larger one, on which the maximal solution is a solution. -/
theorem exists_Icc_life {s : ℝ} (hs : s ∈ F.life p) :
    ∃ a c : ℝ, p.1.1 ∈ Ioo a c ∧ s ∈ Ioo a c ∧ Icc a c ⊆ F.life p ∧ F.IsSolution (Icc a c) (F.sol p) := by
  obtain ⟨ξ, h1, h2⟩ := hs
  obtain ⟨ε, hε, ζ, k2, k1⟩ := exists_extension min_le_max h2
  have hp : p.1.1 ∈ Ioo (min p.1.1 s - ε) (max p.1.1 s + ε) :=
    ⟨by linarith [min_le_left p.1.1 s], by linarith [le_max_left p.1.1 s]⟩
  have hs : s ∈ Ioo (min p.1.1 s - ε) (max p.1.1 s + ε) :=
    ⟨by linarith [min_le_right p.1.1 s], by linarith [le_max_right p.1.1 s]⟩
  have he : ζ p.1.1 = p.1.2 := (k1 left_mem_uIcc).trans h1
  exact ⟨_, _, hp, hs, subset_life ordConnected_Icc k2 (Ioo_subset_Icc_self hp) he,
    k2.congr (eqOn_sol ordConnected_Icc k2 (Ioo_subset_Icc_self hp) he)⟩

theorem isOpen_life (p : F.dom) : IsOpen (F.life p) := by
  refine isOpen_iff_mem_nhds.2 fun s hs => ?_
  obtain ⟨a, c, -, h, hsub, -⟩ := exists_Icc_life hs
  exact Filter.mem_of_superset (Icc_mem_nhds h.1 h.2) hsub

/-- **The maximal solution is a solution.** -/
theorem isSolution_sol (p : F.dom) : F.IsSolution (F.life p) (F.sol p) := by
  intro s hs
  obtain ⟨a, c, -, h, hsub, h'⟩ := exists_Icc_life hs
  have := h' s (Ioo_subset_Icc_self h)
  exact ⟨this.1, (this.2.hasDerivAt (Icc_mem_nhds h.1 h.2)).hasDerivWithinAt⟩

omit [CompleteSpace E] in
/-- The event of the maximal solution through `p` at the time `s`. -/
theorem mem_orbit_iff : q ∈ F.orbit p ↔ ∃ s ∈ F.life p, q.1 = (s, F.sol p s) :=
  ⟨fun h => ⟨_, h.1, Prod.ext rfl h.2.symm⟩, fun ⟨s, hs, e⟩ => by rw [Field.orbit, mem_setOf_eq, e]; exact ⟨hs, rfl⟩⟩

theorem life_subset_of_mem_orbit (h : q ∈ F.orbit p) : F.life p ⊆ F.life q :=
  subset_life (ordConnected_life p) (isSolution_sol p) h.1 h.2

theorem mem_orbit_symm (h : q ∈ F.orbit p) : p ∈ F.orbit q :=
  ⟨life_subset_of_mem_orbit h (mem_life p), by
    rw [eqOn_sol (ordConnected_life p) (isSolution_sol p) h.1 h.2 (mem_life p), sol_time]⟩

theorem life_eq (h : q ∈ F.orbit p) : F.life q = F.life p :=
  (life_subset_of_mem_orbit (mem_orbit_symm h)).antisymm (life_subset_of_mem_orbit h)

theorem sol_eqOn (h : q ∈ F.orbit p) : EqOn (F.sol q) (F.sol p) (F.life p) :=
  eqOn_sol (ordConnected_life p) (isSolution_sol p) h.1 h.2

theorem orbit_eq (h : q ∈ F.orbit p) : F.orbit q = F.orbit p := by
  ext r
  rw [Field.orbit, Field.orbit, mem_setOf_eq, mem_setOf_eq, life_eq h]
  exact and_congr_right fun hr => by rw [sol_eqOn h hr]

omit [CompleteSpace E] in
/-- Two events of one solution at the same time are equal. -/
theorem eq_of_mem_orbit (h : q ∈ F.orbit p) (h' : r ∈ F.orbit p) (ht : q.1.1 = r.1.1) : q = r :=
  Subtype.ext (Prod.ext ht (by rw [← h.2, ← h'.2, ht]))

/-- **The order, with the maximal solution.** -/
theorem le_iff_orbit {W : Opens F.dom} : (causality F).le W p q ↔
    p.1.1 ≤ q.1.1 ∧ q ∈ F.orbit p ∧ ∀ s ∈ Icc p.1.1 q.1.1, ∃ m ∈ W, m.1 = (s, F.sol p s) := by
  constructor
  · rintro ⟨hle, ξ, h1, h2, h3, h4⟩
    have he := eqOn_sol ordConnected_Icc h3 ⟨le_rfl, hle⟩ h1
    refine ⟨hle, ⟨subset_life ordConnected_Icc h3 ⟨le_rfl, hle⟩ h1 ⟨hle, le_rfl⟩, by rw [he ⟨hle, le_rfl⟩, h2]⟩, fun s hs => ?_⟩
    rw [he hs]
    exact h4 s hs
  · rintro ⟨hle, h1, h2⟩
    exact ⟨hle, _, sol_time p, h1.2, (isSolution_sol p).mono ((ordConnected_life p).out (mem_life p) h1.1), h2⟩

theorem le_top_iff : (causality F).le ⊤ p q ↔ p.1.1 ≤ q.1.1 ∧ q ∈ F.orbit p := by
  rw [le_iff_orbit]
  refine and_congr_right fun hle => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ?_⟩⟩
  exact ⟨⟨_, (isSolution_sol p s ((ordConnected_life p).out (mem_life p) h.1 hs)).1⟩, trivial, rfl⟩

/-- Two events are related, in one direction or in the other, if and only if they are on one solution. -/
theorem mem_orbit_iff_le : q ∈ F.orbit p ↔ (causality F).le ⊤ p q ∨ (causality F).le ⊤ q p := by
  rw [le_top_iff, le_top_iff]
  constructor
  · intro h
    exact (le_total p.1.1 q.1.1).imp (fun h' => ⟨h', h⟩) fun h' => ⟨h', mem_orbit_symm h⟩
  · rintro (h | h)
    · exact h.2
    · exact mem_orbit_symm h.2

/-- The point of the maximal solution through `p` at the time `s` of its life. -/
noncomputable def Field.at (F : Field E) (p : F.dom) {s : ℝ} (hs : s ∈ F.life p) : F.dom := ⟨(s, F.sol p s), (isSolution_sol p s hs).1⟩

theorem at_mem_orbit {s : ℝ} (hs : s ∈ F.life p) : F.at p hs ∈ F.orbit p := ⟨hs, rfl⟩

/-! ### `thm:ode-events` -/

/-- `thm:ode-events` (1): no end point. There are events before and after each event. -/
theorem noCausalEndpoint (F : Field E) : (causality F).NoCausalEndpoint := by
  have key : ∀ p : F.dom, ∃ a c : F.dom, (causality F).le ⊤ a p ∧ (causality F).le ⊤ p c ∧ a ≠ p ∧ c ≠ p := by
    intro p
    obtain ⟨a, c, h, -, hsub, -⟩ := exists_Icc_life (mem_life p)
    have ha : a ∈ F.life p := hsub ⟨le_rfl, (h.1.trans h.2).le⟩
    have hc : c ∈ F.life p := hsub ⟨(h.1.trans h.2).le, le_rfl⟩
    exact ⟨F.at p ha, F.at p hc, le_top_iff.2 ⟨h.1.le, mem_orbit_symm (at_mem_orbit ha)⟩, le_top_iff.2 ⟨h.2.le, at_mem_orbit hc⟩,
      fun e => h.1.ne (congrArg (fun q : F.dom => q.1.1) e), fun e => h.2.ne' (congrArg (fun q : F.dom => q.1.1) e)⟩
  constructor
  · intro p hp
    obtain ⟨a, -, h, -, hne, -⟩ := key p
    exact hne (hp.subset (show a ∈ (causality F).Jminus ⊤ {p} by simpa using h))
  · intro p hp
    obtain ⟨-, c, -, h, -, hne⟩ := key p
    exact hne (hp.subset (show c ∈ (causality F).Jplus ⊤ {p} by simpa using h))

/-- The curve of the maximal solution. -/
theorem causalCurveIn_sol (p : F.dom) : (causality F).CausalCurveIn ⊤ (F.life p) (F.lift p (F.sol p)) :=
  ⟨⟨_, mem_life p⟩, ordConnected_life p, fun _ ha _ hb =>
    curveOn_lift ((isSolution_sol p).mono ((ordConnected_life p).out ha hb)) fun _ _ => trivial⟩

theorem lift_sol {s : ℝ} (hs : s ∈ F.life p) : F.lift p (F.sol p) s = F.at p hs :=
  Subtype.ext (Field.lift_val (isSolution_sol p s hs).1)

theorem image_lift_sol (p : F.dom) : F.lift p (F.sol p) '' F.life p = F.orbit p := by
  ext q
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [lift_sol hs]; exact at_mem_orbit hs
  · intro h
    exact ⟨_, h.1, by rw [lift_sol h.1]; exact Subtype.ext (Prod.ext rfl h.2)⟩

/-- `thm:ode-events` (2): **globally hyperbolic.** -/
theorem globallyHyperbolic (F : Field E) : (causality F).GloballyHyperbolic := by
  refine ⟨isCausal F, fun p q => ?_⟩
  by_cases hpq : (causality F).le ⊤ p q
  · have hpq := le_top_iff.1 hpq
    have hsub := (ordConnected_life p).out (mem_life p) hpq.2.1
    have : (causality F).diamond ⊤ p q = F.lift p (F.sol p) '' Icc p.1.1 q.1.1 := by
      ext m
      rw [Causality.mem_diamond, le_top_iff, le_top_iff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨m.1.1, ⟨h1.1, h2.1⟩, ?_⟩
        rw [lift_sol h1.2.1]
        exact Subtype.ext (Prod.ext rfl h1.2.2)
      · rintro ⟨s, hs, rfl⟩
        have hm := at_mem_orbit (hsub hs)
        rw [lift_sol (hsub hs)]
        exact ⟨⟨hs.1, hm⟩, hs.2, by rw [orbit_eq hm]; exact hpq.2⟩
    rw [this]
    exact isCompact_Icc.image_of_continuousOn ((causalCurveIn_sol p).continuousOn_interval.mono hsub)
  · have : (causality F).diamond ⊤ p q = ∅ := by
      ext m
      rw [Causality.mem_diamond]
      exact ⟨fun h => hpq ((causality F).le_trans h.1 h.2), fun h => h.elim⟩
    rw [this]; exact isCompact_empty

/-- `thm:ode-events` (2): **complete.** -/
theorem complete (F : Field E) : (causality F).Complete := (globallyHyperbolic F).complete

variable {I : Set ℝ} {c : ℝ → F.dom}

/-- A causal curve goes along one solution. -/
theorem image_subset_orbit {W : Opens F.dom} (hc : (causality F).CausalCurveIn W I c) {t : ℝ} (ht : t ∈ I) : c '' I ⊆ F.orbit (c t) := by
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_orbit_iff_le]
  exact (le_total t s).imp (fun h => (causality F).le_mono le_top (hc.le_of_le ht hs h))
    fun h => (causality F).le_mono le_top (hc.le_of_le hs ht h)

/-- If the image is the graph of a maximal solution, the curve is inextensible. -/
theorem inextensible_of_image (hc : (causality F).CausalCurveIn ⊤ I c) {p : F.dom} (h : c '' I = F.orbit p) :
    (causality F).Inextensible ⊤ I c := by
  refine ⟨hc, ?_⟩
  rintro ⟨I', c', hc', ⟨φ, -, hφ, -, he⟩, ⟨t', ht', hn⟩⟩
  obtain ⟨t, ht⟩ := hc.nonempty
  have h1 := image_subset_orbit hc' (hφ ht) (mem_image_of_mem _ ht')
  have h2 : c t ∈ F.orbit p := h ▸ mem_image_of_mem _ ht
  rw [he t ht, orbit_eq h2, ← h] at h1
  obtain ⟨s, hs, e⟩ := h1
  exact hn s hs e.symm

theorem image_eq_orbit (hc : (causality F).Inextensible ⊤ I c) {t : ℝ} (ht : t ∈ I) : c '' I = F.orbit (c t) := by
  set p := c t with hp
  have hsub := image_subset_orbit hc.1 ht
  refine hsub.antisymm fun q hq => ?_
  by_contra hqI
  have hh : ∀ s ∈ I, (c s).1.1 ∈ F.life p := fun s hs => (hsub (mem_image_of_mem _ hs)).1
  have he : ∀ s ∈ I, F.lift p (F.sol p) (c s).1.1 = c s := fun s hs => Field.lift_eq (hsub (mem_image_of_mem _ hs)).2
  have hq1 : F.lift p (F.sol p) q.1.1 = q := Field.lift_eq hq.2
  have hcont : ContinuousOn (fun s => (c s).1.1) I := continuous_time.comp_continuousOn hc.1.continuousOn_interval
  have hmono : MonotoneOn (fun s => (c s).1.1) I := fun s hs s' hs' hss => (hc.1.le_of_le hs hs' hss).1
  have hoc : ((fun s => (c s).1.1) '' I).OrdConnected :=
    isPreconnected_iff_ordConnected.1 (hc.1.ordConnected.isPreconnected.image _ hcont)
  have hqn : q.1.1 ∉ (fun s => (c s).1.1) '' I := by
    rintro ⟨s, hs, e⟩
    exact hqI ⟨s, hs, eq_of_mem_orbit (hsub (mem_image_of_mem _ hs)) hq e⟩
  have hnew : ∀ s ∈ I, q ≠ c s := fun s hs e => hqI ⟨s, hs, e.symm⟩
  rcases le_total p.1.1 q.1.1 with hle | hle
  · refine hc.2 (Causality.extensible_of_eq_comp_monotoneOn (causalCurveIn_sol p) hc.1 hmono hcont hh he hq.1 (fun s hs => ?_)
      (fun s hs => by rw [hq1]; exact hnew s hs))
    by_contra hlt
    exact hqn (hoc.out (mem_image_of_mem _ ht) (mem_image_of_mem _ hs) ⟨hle, (not_le.1 hlt).le⟩)
  · refine hc.2 (Causality.Extensible.of_dual_reverse (Causality.extensible_of_eq_comp_monotoneOn (t' := -q.1.1)
      (h := fun s => -(c (-s)).1.1) (causalCurveIn_sol p).reverse hc.1.reverse ?_ ?_ ?_ ?_ ?_ ?_ ?_))
    · intro s hs s' hs' hss
      exact neg_le_neg (hmono hs' hs (neg_le_neg hss))
    · exact (hcont.comp continuousOn_neg fun s hs => hs).neg
    · intro s hs
      simpa using hh (-s) hs
    · intro s hs
      simpa using he (-s) hs
    · simpa using hq.1
    · intro s hs
      refine neg_le_neg ?_
      by_contra hlt
      exact hqn (hoc.out (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) ⟨(not_le.1 hlt).le, hle⟩)
    · intro s hs
      simp only [neg_neg]
      rw [hq1]; exact hnew (-s) hs

/-- `thm:ode-events` (3): **a causal curve is inextensible if and only if its image is the graph of a maximal solution.** -/
theorem inextensible_iff (hc : (causality F).CausalCurveIn ⊤ I c) :
    (causality F).Inextensible ⊤ I c ↔ ∃ p : F.dom, c '' I = F.orbit p := by
  refine ⟨fun h => ?_, fun ⟨p, h⟩ => inextensible_of_image hc h⟩
  obtain ⟨t, ht⟩ := hc.nonempty
  exact ⟨_, image_eq_orbit h ht⟩

/-- The curve of the maximal solution is inextensible. -/
theorem inextensible_sol (p : F.dom) : (causality F).Inextensible ⊤ (F.life p) (F.lift p (F.sol p)) :=
  inextensible_of_image (causalCurveIn_sol p) (image_lift_sol p)

end Life

end Causal.Ode
