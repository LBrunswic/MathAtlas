import Causal.Model.MarginTools
import Causal.Ode.Domain
import Causal.Ode.GeometryStructure

/-!
# The spacetime of events of an ordinary differential equation, and its line of time

Examples of `lectures/ett`, chapter 14, for the theory with one relation (`Causal.Margin`). No paper label is certified.

`F` is a field on an open set `Ω = F.dom` of `ℝ × E`, continuous and locally Lipschitz in the second variable. In the spacetime of events
(`def:ode-causality`), `p ≤_U q` if the solution through `p` goes to `q` in `U`.

## What is proved

* **`Jminus_eq`**: the past of the event `p = (t, x(t))` is exactly the set of the `(s, x(s))`, `s ≤ t`, `s` in the interval of definition of the
  maximal solution `x` through `p`. `Jplus_eq`: the future.
* **`causallyOpen`**: the spacetime of events is causally open. This is the continuous dependence on the initial condition.
* **`tarentin_iff`, `interiorNeighbours_iff`**: if `Ω` is not empty, the spacetime of events is tarentin, or in the classical case, if and only if
  `E = {0}`. `not_tarentin`: if `E ≠ {0}`, it is neither; `margin_empty`: then `≺` is empty.
* **`structure_classical`**: the line of time of a solution (a connected Hausdorff space with an `f`-structure, `def:ode-geometry`) is tarentin,
  causally open, in the classical case, and `≪ = ≺`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: not separable |
| `Ω` not empty | ✓ asked where it is used |
| « `E` is not a point » | `Nontrivial E` |

## SCOPE (disclosed)

* The equation is locally Lipschitz, so that the solution is unique. With a field which is only continuous, the same causality of half-lines may
  not be causally open (by hand, for `x' = 2√|x|` at `x = 0`); this is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Field E} {p q : F.dom} {U : Opens F.dom}

/-! ## 1. The past of an event -/

/-- **The past of an event `p`**: the events `(s, x(s))`, for `s` at most the time of `p`, in the interval of definition of the maximal solution
`x` through `p`. -/
theorem Jminus_eq (p : F.dom) : (causality F).Jminus ⊤ {p} = {q | ∃ s ∈ F.life p, s ≤ p.1.1 ∧ q.1 = (s, F.sol p s)} := by
  ext q
  rw [Precausality.mem_Jminus_singleton, le_top_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 := mem_orbit_symm h2
    exact ⟨q.1.1, h3.1, h1, Prod.ext rfl h3.2.symm⟩
  · rintro ⟨s, hs, h1, h2⟩
    have h3 : q ∈ F.orbit p := mem_orbit_iff.2 ⟨s, hs, h2⟩
    exact ⟨by rw [h2]; exact h1, mem_orbit_symm h3⟩

/-- **The future of an event `p`**: the events `(s, x(s))`, for `s` at least the time of `p`. -/
theorem Jplus_eq (p : F.dom) : (causality F).Jplus ⊤ {p} = {q | ∃ s ∈ F.life p, p.1.1 ≤ s ∧ q.1 = (s, F.sol p s)} := by
  ext q
  rw [Precausality.mem_Jplus_singleton, le_top_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.1.1, h2.1, h1, Prod.ext rfl h2.2.symm⟩
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨by rw [h2]; exact h1, mem_orbit_iff.2 ⟨s, hs, h2⟩⟩

/-! ## 2. Causally open -/

/-- **The spacetime of events is causally open.** -/
theorem causallyOpen (F : Field E) : (causality F).CausallyOpen := by
  -- one statement for the two directions: `x` and `y` on one orbit
  have key : ∀ (U V : Opens F.dom) (x y : F.dom), x ∈ V → x ∈ F.orbit y → (∀ s ∈ uIcc x.1.1 y.1.1, ∃ m ∈ U, m.1 = (s, F.sol y s)) →
      ∀ᶠ z : F.dom in 𝓝 y, ∃ w ∈ V, w ∈ F.orbit z ∧ w.1.1 - z.1.1 = x.1.1 - y.1.1 ∧
        ∀ s ∈ uIcc w.1.1 z.1.1, ∃ m ∈ U, m.1 = (s, F.sol z s) := by
    intro U V x y hx hxy hU
    have hsub : uIcc x.1.1 y.1.1 ⊆ F.life y := (ordConnected_life y).uIcc_subset hxy.1 (mem_life y)
    -- the times of `z` close to that of `y`
    have h3 : ∀ᶠ w : F.dom × ℝ in 𝓝 y ×ˢ 𝓝 (0 : ℝ), ∀ s ∈ uIcc x.1.1 y.1.1, (w.1, s + w.2) ∈ F.lifeSet ∧
        ((s + w.2, F.sol w.1 (s + w.2)) : ℝ × E) ∈ (Subtype.val '' (U : Set F.dom)) := by
      rw [← nhds_prod_eq]
      refine isCompact_uIcc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hz : (y, s) ∈ F.lifeSet := hsub hs
      have hO : IsOpen (Subtype.val '' (U : Set F.dom) : Set (ℝ × E)) := F.dom.isOpen.isOpenMap_subtype_val _ U.isOpen
      have hm : Tendsto (fun w : (F.dom × ℝ) × ℝ => (w.1.1, w.2 + w.1.2)) (𝓝 ((y, 0), s)) (𝓝 (y, s)) := by
        have : Continuous fun w : (F.dom × ℝ) × ℝ => (w.1.1, w.2 + w.1.2) := by fun_prop
        simpa using this.tendsto ((y, 0), s)
      have hc : ContinuousAt (fun w : F.dom × ℝ => ((w.2, F.sol w.1 w.2) : ℝ × E)) (y, s) := continuousAt_snd.prodMk (continuousAt_sol hz)
      exact (hm.eventually ((isOpen_lifeSet F).mem_nhds hz)).and
        (hm.eventually (hc.eventually (hO.mem_nhds (by obtain ⟨m, hm, e⟩ := hU s hs; exact ⟨m, hm, e⟩))))
    have h4 : ∀ᶠ w : F.dom × ℝ in 𝓝 y ×ˢ 𝓝 (0 : ℝ), (w.1, x.1.1 + w.2) ∈ F.lifeSet ∧
        ((x.1.1 + w.2, F.sol w.1 (x.1.1 + w.2)) : ℝ × E) ∈ (Subtype.val '' (V : Set F.dom)) := by
      rw [← nhds_prod_eq]
      have hz : (y, x.1.1) ∈ F.lifeSet := hxy.1
      have hO : IsOpen (Subtype.val '' (V : Set F.dom) : Set (ℝ × E)) := F.dom.isOpen.isOpenMap_subtype_val _ V.isOpen
      have hm : Tendsto (fun w : F.dom × ℝ => (w.1, x.1.1 + w.2)) (𝓝 (y, 0)) (𝓝 (y, x.1.1)) := by
        have : Continuous fun w : F.dom × ℝ => (w.1, x.1.1 + w.2) := by fun_prop
        simpa using this.tendsto (y, 0)
      have hc : ContinuousAt (fun w : F.dom × ℝ => ((w.2, F.sol w.1 w.2) : ℝ × E)) (y, x.1.1) := continuousAt_snd.prodMk (continuousAt_sol hz)
      exact (hm.eventually ((isOpen_lifeSet F).mem_nhds hz)).and
        (hm.eventually (hc.eventually (hO.mem_nhds ⟨x, hx, Prod.ext rfl hxy.2.symm⟩)))
    have ht : Tendsto (fun z : F.dom => (z, z.1.1 - y.1.1)) (𝓝 y) (𝓝 y ×ˢ 𝓝 (0 : ℝ)) := by
      have : Continuous fun z : F.dom => (z, z.1.1 - y.1.1) := by fun_prop
      have := this.tendsto y
      rwa [sub_self, nhds_prod_eq] at this
    filter_upwards [ht.eventually h3, ht.eventually h4] with z k3 ⟨k4, w, hw, k5⟩
    have k5 : w.1 = (x.1.1 + (z.1.1 - y.1.1), F.sol z (x.1.1 + (z.1.1 - y.1.1))) := k5
    have e1 : w.1.1 = x.1.1 + (z.1.1 - y.1.1) := congrArg Prod.fst k5
    refine ⟨w, hw, mem_orbit_iff.2 ⟨_, k4, k5⟩, by rw [e1]; ring, fun s hs => ?_⟩
    have hs' : s - (z.1.1 - y.1.1) ∈ uIcc x.1.1 y.1.1 := by
      rw [e1] at hs
      rw [mem_uIcc] at hs ⊢
      rcases hs with h | h
      · exact .inl ⟨by linarith [h.1], by linarith [h.2]⟩
      · exact .inr ⟨by linarith [h.1], by linarith [h.2]⟩
    obtain ⟨-, m, hm, e⟩ := k3 _ hs'
    refine ⟨m, hm, ?_⟩
    rw [e, sub_add_cancel]
  refine ⟨fun U V _ => isOpen_iff_mem_nhds.2 ?_, fun U V _ => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro y ⟨x, hx, hxy⟩
    obtain ⟨h1, h2, h3⟩ := le_iff_orbit.1 hxy
    have h4 := mem_orbit_symm h2
    filter_upwards [key U V x y hx h4 fun s hs => by
      rw [uIcc_of_le h1] at hs
      obtain ⟨m, hm, e⟩ := h3 s hs
      exact ⟨m, hm, by rw [e, sol_eqOn h2 ((ordConnected_life x).out (mem_life x) h2.1 hs)]⟩] with z ⟨w, hw, k1, k2, k3⟩
    have hwz : w.1.1 ≤ z.1.1 := by linarith
    refine ⟨w, hw, le_iff_orbit.2 ⟨hwz, mem_orbit_symm k1, fun s hs => ?_⟩⟩
    obtain ⟨m, hm, e⟩ := k3 s (by rwa [uIcc_of_le hwz])
    refine ⟨m, hm, ?_⟩
    rw [e, sol_eqOn k1 ((ordConnected_life z).out k1.1 (mem_life z) hs)]
  · rintro y ⟨x, hx, hyx⟩
    obtain ⟨h1, h2, h3⟩ := le_iff_orbit.1 hyx
    filter_upwards [key U V x y hx h2 fun s hs => h3 s (by rwa [uIcc_of_ge h1] at hs)] with z ⟨w, hw, k1, k2, k3⟩
    have hwz : z.1.1 ≤ w.1.1 := by linarith
    exact ⟨w, hw, le_iff_orbit.2 ⟨hwz, k1, fun s hs => k3 s (by rwa [uIcc_of_ge hwz])⟩⟩

/-! ## 3. Tarentin if and only if the space of states is a point -/

omit [CompleteSpace E] in
/-- If `E ≠ {0}`, a part of one solution has an empty interior. -/
theorem interior_orbit_eq_empty [Nontrivial E] (p : F.dom) : interior (F.orbit p) = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hO : IsOpen (Subtype.val '' interior (F.orbit p) : Set (ℝ × E)) := F.dom.isOpen.isOpenMap_subtype_val _ isOpen_interior
  have hc : Continuous fun s : ℝ => ((q.1.1, q.1.2 + s • v) : ℝ × E) := by fun_prop
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ((q.1.1, q.1.2 + s • v) : ℝ × E) ∈ (Subtype.val '' interior (F.orbit p) : Set (ℝ × E)) :=
    (hc.continuousAt.eventually (hO.mem_nhds ⟨q, hq, by simp⟩)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, ⟨r, hr, e⟩, hs⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 : r = q := eq_of_mem_orbit (interior_subset hr) (interior_subset hq) (by rw [e])
  rw [h2] at e
  have h3 : q.1.2 = q.1.2 + s • v := congrArg Prod.snd e
  have h4 : s • v = 0 := by simpa using h3
  exact (smul_ne_zero hs hv) h4

/-- **If `E ≠ {0}`, nothing is before anything with a margin.** -/
theorem margin_empty [Nontrivial E] (U : Opens F.dom) (p q : F.dom) : ¬ (causality F).Margin U p q := fun h => by
  have hsub : (causality F).Jplus U {p} ⊆ F.orbit p := fun r hr => (le_iff_orbit.1 (Precausality.mem_Jplus_singleton.1 hr)).2.1
  have := interior_mono hsub h
  rw [interior_orbit_eq_empty] at this
  exact this

/-- **If `E ≠ {0}`, no event is in the interior of an interval**: the spacetime of events, if it is not empty, is neither tarentin nor in the classical
case. -/
theorem not_tarentin [Nontrivial E] [Nonempty F.dom] : ¬ (causality F).Tarentin ∧ ¬ (causality F).InteriorNeighbours := by
  obtain ⟨x⟩ := ‹Nonempty F.dom›
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, -, q, -, hx⟩ := h x univ univ_mem
    exact margin_empty ⊤ p x (interior_mono Causality.diamond_subset_Jplus hx)
  · obtain ⟨y, hy⟩ := (h ⊤ x trivial).2
    exact margin_empty ⊤ x y hy

/-- If `E = {0}`, the spacetime of events is in the classical case. -/
theorem interiorNeighbours_of_subsingleton [Subsingleton E] : (causality F).InteriorNeighbours := by
  intro U x hx
  obtain ⟨a, c, h, -, hsub, -⟩ := exists_Icc_life (mem_life x)
  have hO : IsOpen (Subtype.val '' (U : Set F.dom) : Set (ℝ × E)) := F.dom.isOpen.isOpenMap_subtype_val _ U.isOpen
  have hc : Continuous fun s : ℝ => ((s, x.1.2) : ℝ × E) := by fun_prop
  have h1 : ∀ᶠ s in 𝓝 x.1.1, ((s, x.1.2) : ℝ × E) ∈ (Subtype.val '' (U : Set F.dom) : Set (ℝ × E)) :=
    hc.continuousAt.eventually (hO.mem_nhds ⟨x, hx, rfl⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (h1.and (Ioo_mem_nhds h.1 h.2))
  have hmem : ∀ s, |s - x.1.1| < δ → ∃ m : F.dom, m ∈ U ∧ m.1.1 = s ∧ m ∈ F.orbit x := fun s hs => by
    obtain ⟨⟨m, hm, e⟩, hs'⟩ := hb (by rwa [Real.dist_eq])
    have e1 : m.1.1 = s := congrArg Prod.fst e
    exact ⟨m, hm, e1, by rw [e1]; exact hsub (Ioo_subset_Icc_self hs'), Subsingleton.elim _ _⟩
  have hev : ∀ m : F.dom, |m.1.1 - x.1.1| < δ → m ∈ F.orbit x := fun m hm => by
    obtain ⟨m', -, e1, h'⟩ := hmem _ hm
    rwa [show m = m' from Subtype.ext (Prod.ext e1.symm (Subsingleton.elim _ _))]
  have hseg : ∀ y z : F.dom, |y.1.1 - x.1.1| < δ → |z.1.1 - x.1.1| < δ → y.1.1 ≤ z.1.1 → (causality F).le U y z := fun y z hy hz hyz => by
    have h3 := hev y hy
    refine le_iff_orbit.2 ⟨hyz, by rw [orbit_eq h3]; exact hev z hz, fun s hs => ?_⟩
    rw [abs_lt] at hy hz
    obtain ⟨m, hm, e1, -⟩ := hmem s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    exact ⟨m, hm, Prod.ext e1 (Subsingleton.elim _ _)⟩
  have hx0 : |x.1.1 - x.1.1| < δ := by simpa using hδ
  have hct : Continuous fun m : F.dom => m.1.1 := continuous_time
  have hd : ∀ k : ℝ, |k| < δ → ∃ m : F.dom, m.1.1 = x.1.1 + k := fun k hk => by
    obtain ⟨m, -, e, -⟩ := hmem (x.1.1 + k) (by simpa using hk)
    exact ⟨m, e⟩
  obtain ⟨m₁, e₁⟩ := hd (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
  obtain ⟨m₂, e₂⟩ := hd (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
  refine ⟨⟨m₁, interior_maximal (t := {m : F.dom | m.1.1 ∈ Ioo (x.1.1 - δ) x.1.1}) (fun m hm => ?_) (isOpen_Ioo.preimage hct) ?_⟩,
    ⟨m₂, interior_maximal (t := {m : F.dom | m.1.1 ∈ Ioo x.1.1 (x.1.1 + δ)}) (fun m hm => ?_) (isOpen_Ioo.preimage hct) ?_⟩⟩
  · exact Precausality.mem_Jminus_singleton.2 (hseg m x (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩) hx0 hm.2.le)
  · exact ⟨by rw [e₁]; linarith, by rw [e₁]; linarith⟩
  · exact Precausality.mem_Jplus_singleton.2 (hseg x m hx0 (abs_lt.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩) hm.1.le)
  · exact ⟨by rw [e₂]; linarith, by rw [e₂]; linarith⟩

/-- **The classical case is « the space of states is a point ».** -/
theorem interiorNeighbours_iff [Nonempty F.dom] : (causality F).InteriorNeighbours ↔ Subsingleton E := by
  refine ⟨fun h => ?_, fun h => interiorNeighbours_of_subsingleton⟩
  by_contra hE
  haveI := not_subsingleton_iff_nontrivial.1 hE
  exact not_tarentin.2 h

/-- **Tarentin is « the space of states is a point ».** -/
theorem tarentin_iff [Nonempty F.dom] : (causality F).Tarentin ↔ Subsingleton E := by
  refine ⟨fun h => ?_, fun h => (causallyOpen F).tarentin interiorNeighbours_of_subsingleton⟩
  by_contra hE
  haveI := not_subsingleton_iff_nontrivial.1 hE
  exact not_tarentin.1 h

/-! ## 4. The line of time of a solution -/

omit [CompleteSpace E] in
/-- **The line of time of a solution**: tarentin, causally open, classical case, and `≪ = ≺`. -/
theorem structure_classical {M : Type u} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M] (s : Structure F M) :
    s.causality.Tarentin ∧ s.causality.CausallyOpen ∧ s.causality.InteriorNeighbours ∧
      ∀ U x y, s.causality.lt U x y ↔ s.causality.Margin U x y := by
  refine s.pushUp.classical ⟨fun V v hv => ?_, fun V v hv => ?_⟩
  · have hV : s.time '' V ∈ 𝓝 (s.time v) := (s.imageOpens V).isOpen.mem_nhds ⟨v, hv, rfl⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨p, hp, e⟩ := hb (show s.time v - δ / 2 ∈ ball (s.time v) δ by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine ⟨p, hp, (s.rel_iff_image V p v).2.2 ⟨by rw [e]; linarith, fun t ht => hb ?_⟩⟩
    rw [e] at ht
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · have hV : s.time '' V ∈ 𝓝 (s.time v) := (s.imageOpens V).isOpen.mem_nhds ⟨v, hv, rfl⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨p, hp, e⟩ := hb (show s.time v + δ / 2 ∈ ball (s.time v) δ by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    refine ⟨p, hp, (s.rel_iff_image V v p).2.2 ⟨by rw [e]; linarith, fun t ht => hb ?_⟩⟩
    rw [e] at ht
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

end Causal.Ode
