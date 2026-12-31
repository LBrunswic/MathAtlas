import Causal.CauchySeparation
import Causal.Determination
import Causal.PastInextensibleMeetsCauchy
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.ShrinkingLemma

/-!
# What an initial condition determines, up to gauge

Target `T-abs-determination-gauge` (`programme/roadmap.toml`; `programme/pde/QUESTIONS.md`, Q7); layer 1: no model is imported. **No label is
marked**: there is no label. The text it extends is `thm:determination` of the lecture notes, `lectures/ett/15-determination.tex`
(`Causal.Determination`), with equivalences in place of equalities. The proof by hand is `campaign/T-abs-determination-gauge/HAND.md`.

> A sheaf of groups acts on the solutions of an equation. Let `u` be determined by the past up to gauge: an equivalence between `u` and another
> solution near the events before `p` extends near `p`. If two solutions `u`, `v` are equivalent near a closed set `S`, are they equivalent near
> `D⁺(S)`, by an equivalence which is the given one near `S`?

**Not without more hypotheses.** It is true under three of them, and none can be left out (`Causal.Model.DeterminationGauge`):

1. the stabilisers of `u` are determined by the past: an equivalence between `u` and `u` which is `1` near the events before `p` is `1` near `p`;
2. `S` is not reached again from its domain of dependence (`NotReachedAgain`);
3. `≤` is locally closed (`SmallClosedLe`).

If the action is free, 1 holds, and neither 2, nor 3, nor local compactness is needed (`DeterminedByPast.exists_equiv_of_free`).

## What is proved

* `Equation.exists_isSectionOn_of_germs`: in a metrizable space, a coherent family of germs of sections along any subset `Z` is given by one section on
  an open set which contains `Z`.
* `GaugeAction E G`: a sheaf `gauge` of maps with values in the group `G`, which acts on the solutions of `E`, over each open set, compatibly with
  restriction. The action may use the germ of `χ`: `A ↦ A + dχ`. `GaugeAction.IsEquiv`, `GaugeAction.equivSheaf`: the equivalences between `u`
  and `v` are the sections of a sheaf.
* `GaugeAction.DeterminedByPast`, `GaugeAction.StabiliserDeterminedByPast`; the second holds for a free action
  (`StabiliserDeterminedByPast.of_free`). For the trivial group, the first is `Causality.DeterminedByPast` (`trivialAction_determinedByPast_iff`), and
  the theorem for a free action is `thm:determination`, for a solution `u` (`determination_of_trivial`).
* **`GaugeAction.DeterminedByPast.exists_equiv`**: the theorem, for `D⁺(S)`; `exists_equiv_pastDomain`: for `D⁻(S)`;
  **`DeterminedByPast.exists_equiv_of_free`**: for a free action, for every closed `S`, without `NotReachedAgain`, `SmallClosedLe`, nor local compactness;
  `StabiliserDeterminedByPast.eventuallyEq`: the extension is unique;
  **`DeterminedByPast.exists_equiv_of_isCauchySurface`**: with a Cauchy surface, `u` and `v` are equivalent on `M`.
* `ExtendsFromPast.exists_section`, `IsCauchySurface.exists_section`: the same for any sheaf of maps, whose sections extend from the past and are
  separated by the past. The theorems above are the case of `equivSheaf`.
* `IsAcausal.notReachedAgain`: an acausal `S` with `D⁺(S)` closed is not reached again, if there is no time loop; `IsCauchySurface.notReachedAgain`.
* `ConnectedBefore`: a function which is constant near each event before `p` is constant on these events, near `p`. It is the condition for
  Maxwell's potential.
* Tools: `mem_futureDomain_of_le` (`D⁺(S)` contains the past of its points, off `S`), `exists_first_of_mem_futureDomain` (a first point; in `Causal.Determination`),
  `exists_frontier_le` (the last exit), `IsCauchySurface.futureDomain_eq` (`D⁺(S) = J⁺(S)`).

## Hypothesis checklist

| the target | here |
|---|---|
| `M` a topological spacetime, causally arc-connected | ✓ carried; Hausdorff, second countable, locally compact, `≤` locally closed: ⚠ added |
| `S` closed | ✓ carried; not reached again: ⚠ added |
| « determined by the past up to gauge » at `u` | ✓; the new equivalence agrees with the old one at the events which are before `p` in the smaller `N'`: ⚠ weakened |
| the stabilisers of `u` are determined by the past | ⚠ added |
| `u`, `v` solutions on `M` | ✓ carried, both |

## SCOPE (disclosed)

* The three added hypotheses are necessary, in the sense that the theorem is false without any one of them. This is for an equivalence which is the given one
  near `S`. If one asks only for some equivalence near `D⁺(S)`, `not_exists_equiv_winding` still says that 1 is necessary; the two other examples have `v = u`,
  and say nothing. By hand, not in Lean: 2 is necessary for this weaker conclusion too, with `dA = 0` on `ℝ × (ℝ² ∖ disc)`, `A = 0`, `A' = dθ`, and `S` a
  ring with a gap at `t = 0`, and a piece which covers the gap at `t = 1/2` (`HAND.md`, section 3). For 3 it is not known.
* That `M` is locally compact is used, and no counter-example without it is given.
* `IsAcausal.notReachedAgain` is a sufficient condition: that `D⁺(S)` be closed does not follow from « `S` closed and acausal ». By hand, not in Lean:
  `S = {t = -√(1 + x²)}` in `ℝ × ℝ`; the point `(0, 0)` is in the closure of `D⁺(S)`, and not in it. This `S` is not reached again.
* A gauge transformation is a map `U → G`. The changes of gauge which are not maps (the diffeomorphisms, for the metrics) are not treated;
  `ExtendsFromPast.exists_section` is on a sheaf of maps too, and not on an abstract sheaf.
* `Causal.Determination` asks neither local compactness, nor that `≤` be locally closed, nor `NotReachedAgain`: so `thm:determination` is not a case of
  `exists_equiv`. It is a case of `exists_equiv_of_free`, for a solution `u` (`determination_of_trivial`); `Causal.Determination` does not ask that `u` be one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u v w

/-! ### Sections of a sheaf of maps -/

namespace Equation

variable {M : Type u} {G : Type w} [TopologicalSpace M] {I : Equation M G}

/-- The restriction to the open set `O` of the map `f` of `M` is in `I`. Outside `O`, `f` is anything. -/
def IsSectionOn (I : Equation M G) (O : Opens M) (f : M → G) : Prop := (fun x : O => f x) ∈ I.Sol O

theorem IsSectionOn.mono {O O' : Opens M} {f : M → G} (h : I.IsSectionOn O f) (hO : O' ≤ O) : I.IsSectionOn O' f :=
  I.restrict hO h

theorem IsSectionOn.congr {O : Opens M} {f f' : M → G} (h : I.IsSectionOn O f) (hf : EqOn f' f O) : I.IsSectionOn O f' := by
  have : (fun x : O => f' x) = fun x : O => f x := funext fun x => hf x.2
  rw [IsSectionOn, this]; exact h

/-- To be a section can be checked near each point, on another map with the same values there. -/
theorem isSectionOn_of_forall {O : Opens M} {f : M → G}
    (h : ∀ x ∈ O, ∃ (O' : Opens M) (f' : M → G), x ∈ O' ∧ I.IsSectionOn O' f' ∧ f =ᶠ[𝓝 x] f') : I.IsSectionOn O f := by
  refine I.glue {O' | O' ≤ O ∧ I.IsSectionOn O' f} (fun O' hO' => hO'.1) (fun x hx => ?_) _ fun O' hO' => hO'.2
  obtain ⟨O', f', hx', hf', he⟩ := h x hx
  obtain ⟨T, hT, hTo, hxT⟩ := mem_nhds_iff.1 he
  exact ⟨O ⊓ O' ⊓ ⟨T, hTo⟩, ⟨inf_le_left.trans inf_le_left, (hf'.mono (inf_le_left.trans inf_le_right)).congr
    fun y hy => hT hy.2⟩, ⟨hx, hx'⟩, hxT⟩

open Classical in
/-- A map on `O` is the restriction of a map of `M`. -/
theorem exists_isSectionOn [Nonempty G] {O : Opens M} {g : O → G} (hg : g ∈ I.Sol O) :
    ∃ f : M → G, I.IsSectionOn O f ∧ ∀ x : O, f x = g x := by
  refine ⟨fun x => if h : x ∈ O then g ⟨x, h⟩ else Classical.arbitrary G, ?_, fun x => dif_pos x.2⟩
  have : (fun x : O => (fun x => if h : x ∈ O then g ⟨x, h⟩ else Classical.arbitrary G) (x : M)) = g :=
    funext fun x => dif_pos x.2
  rw [IsSectionOn, this]; exact hg

/-- **Sections along a set extend to a neighbourhood** (metrizable spaces; the theorem of Godement for closed sets). For each `z` of
a set `Z`, which need not be closed, let `σ z` be a section near `z`, such that the germs of `σ z` and `σ w` at `w` are equal for the `w ∈ Z` near `z`.
Then there is one section, on an open set which contains `Z`, with the germ of `σ z` at each `z ∈ Z`. -/
theorem exists_isSectionOn_of_germs [MetrizableSpace M] {Z : Set M} (σ : M → M → G)
    (hσ : ∀ z ∈ Z, ∃ O : Opens M, z ∈ O ∧ I.IsSectionOn O (σ z) ∧ ∀ w ∈ Z, w ∈ O → σ w =ᶠ[𝓝 w] σ z) :
    ∃ (O : Opens M) (f : M → G), Z ⊆ O ∧ I.IsSectionOn O f ∧ ∀ z ∈ Z, f =ᶠ[𝓝 z] σ z := by
  classical
  choose! O hzO hsec hcoh using hσ
  -- the union `T` of the open sets, paracompact and normal, with a locally finite shrinking of the cover
  set T : Set M := ⋃ z : Z, (O z : Set M) with hT
  have hTo : IsOpen T := isOpen_iUnion fun z => (O z).isOpen
  have hZT : ∀ z ∈ Z, z ∈ T := fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzO z hz⟩
  letI : MetricSpace T := metrizableSpaceMetric T
  haveI : ParacompactSpace T := inferInstance
  obtain ⟨V, hVo, hVc, hVf, hVO⟩ := precise_refinement (X := T) (fun z : Z => ((↑) : T → M) ⁻¹' (O z : Set M))
    (fun z => (O z).isOpen.preimage continuous_subtype_val)
    (eq_univ_of_forall fun x => mem_iUnion.2 (by simpa using mem_iUnion.1 x.2))
  obtain ⟨W, hWc, hWo, hWV⟩ := _root_.exists_iUnion_eq_closure_subset hVo hVf.point_finite hVc
  -- where all the sections whose closed sets contain `x` have the same germ
  set Ω : Set T := {x | ∀ z z' : Z, x ∈ closure (W z) → x ∈ closure (W z') → σ z =ᶠ[𝓝 (x : M)] σ z'} with hΩ
  have hΩo : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨T', hT', hfin⟩ := hVf x
    have h1 : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z : Z | (V z ∩ T').Nonempty}, y ∈ closure (W z) → x ∈ closure (W z) := by
      rw [Filter.eventually_all_finite hfin]
      intro z _
      by_cases hz : x ∈ closure (W z)
      · exact Eventually.of_forall fun _ _ => hz
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy hy' using absurd hy' hy
    have h2 : ∀ᶠ y : T in 𝓝 x, ∀ z ∈ {z : Z | (V z ∩ T').Nonempty}, ∀ z' ∈ {z : Z | (V z ∩ T').Nonempty},
        x ∈ closure (W z) → x ∈ closure (W z') → σ z =ᶠ[𝓝 (y : M)] σ z' := by
      rw [Filter.eventually_all_finite hfin]; intro z _
      rw [Filter.eventually_all_finite hfin]; intro z' _
      by_cases hz : x ∈ closure (W z) ∧ x ∈ closure (W z')
      · have := (hx z z' hz.1 hz.2).eventuallyEq_nhds
        have h3 : ∀ᶠ y : T in 𝓝 x, σ z =ᶠ[𝓝 (y : M)] σ z' := continuous_subtype_val.continuousAt.eventually this
        exact h3.mono fun y hy _ _ => hy
      · exact Eventually.of_forall fun y h h' => absurd ⟨h, h'⟩ hz
    filter_upwards [h1, h2, hT'] with y h1 h2 hy z z' hz hz'
    have hzT : (V z ∩ T').Nonempty := ⟨y, hWV z hz, hy⟩
    have hzT' : (V z' ∩ T').Nonempty := ⟨y, hWV z' hz', hy⟩
    exact h2 z hzT z' hzT' (h1 z hzT hz) (h1 z' hzT' hz')
  have hex : ∀ x : T, ∃ z : Z, x ∈ W z := fun x => mem_iUnion.1 (hWc.symm.subset (mem_univ x))
  choose ζ hζ using hex
  obtain ⟨Ω', hΩ', hΩe⟩ := isOpen_induced_iff.1 hΩo
  have hmem : ∀ x : M, x ∈ T ∩ Ω' → ∃ h : x ∈ T, (⟨x, h⟩ : T) ∈ Ω := fun x hx => ⟨hx.1, hΩe.subset hx.2⟩
  let f : M → G := fun x => if h : x ∈ T then σ (ζ ⟨x, h⟩) x else σ x x
  -- near a point of `Ω`, `f` is any of the sections whose closed set contains it
  have hf : ∀ (x : T), x ∈ Ω → f =ᶠ[𝓝 (x : M)] σ (ζ x) := fun x hx => by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ y ∈ W (ζ x) := (hΩo.inter (hWo _)).mem_nhds ⟨hx, hζ x⟩
    have h2 : ∀ᶠ y in 𝓝 (x : M), ∀ h : y ∈ T, (⟨y, h⟩ : T) ∈ Ω ∧ (⟨y, h⟩ : T) ∈ W (ζ x) := by
      rw [nhds_subtype_eq_comap, eventually_comap] at h1
      exact h1.mono fun y hy h => hy _ rfl
    filter_upwards [h2, hTo.mem_nhds x.2] with y hy hyT
    simp only [f, dif_pos hyT]
    exact ((hy hyT).1 _ _ (subset_closure (hζ _)) (subset_closure (hy hyT).2)).self_of_nhds
  refine ⟨⟨T ∩ Ω', hTo.inter hΩ'⟩, f, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · refine ⟨hZT z hz, hΩe.symm.subset (show (⟨z, hZT z hz⟩ : T) ∈ Ω from fun a b ha hb => ?_)⟩
    exact ((hcoh a a.2 z hz (hVO a (hWV a ha))).symm).trans (hcoh b b.2 z hz (hVO b (hWV b hb)))
  · refine isSectionOn_of_forall fun x hx => ?_
    obtain ⟨hxT, hxΩ⟩ := hmem x hx
    exact ⟨O (ζ ⟨x, hxT⟩), σ (ζ ⟨x, hxT⟩), hVO _ (hWV _ (subset_closure (hζ _))), hsec _ (ζ _).2, hf ⟨x, hxT⟩ hxΩ⟩
  · have hzΩ : (⟨z, hZT z hz⟩ : T) ∈ Ω := fun a b ha hb =>
      ((hcoh a a.2 z hz (hVO a (hWV a ha))).symm).trans (hcoh b b.2 z hz (hVO b (hWV b hb)))
    exact (hf ⟨z, hZT z hz⟩ hzΩ).trans (hcoh _ (ζ _).2 z hz (hVO _ (hWV _ (subset_closure (hζ _))))).symm

end Equation

namespace Causality

variable {M : Type u} {B : Type v} {G : Type w} [TopologicalSpace M]

section Defs

variable (C : Causality M)

/-- **Sections extend from the past**: every point `p` has arbitrarily small open neighbourhoods `U` such that a section on an open set which contains
the `y ≤_U p` other than `p` has near each of those which are before `p` in some open `N' ∋ p`, `N' ⊆ U`, the values of a section on `N'`. -/
def ExtendsFromPast (I : Equation M G) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ O : Opens M, (∀ y, C.le U y p → y ≠ p → y ∈ O) →
    ∀ g ∈ I.Sol O, ∃ N' : Opens M, p ∈ N' ∧ N' ≤ U ∧ ∃ h ∈ I.Sol N', ∀ y, C.le N' y p → y ≠ p →
      ∀ᶠ z in 𝓝 y, ∀ (hz : z ∈ N') (hz' : z ∈ O), h ⟨z, hz⟩ = g ⟨z, hz'⟩

/-- **Sections are separated by the past**: every point `p` has arbitrarily small open neighbourhoods `U` such that two sections on `U` which are equal
near each `y ≤_U p` other than `p` are equal near `p`. -/
def SeparatedByPast (I : Equation M G) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ g ∈ I.Sol U, ∀ h ∈ I.Sol U,
    (∀ y, C.le U y p → y ≠ p → ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, g ⟨z, hz⟩ = h ⟨z, hz⟩) →
      ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, g ⟨z, hz⟩ = h ⟨z, hz⟩

/-- **`S` is not reached again** from its future domain of dependence: near a point `s` of `S`, the limits of the points of `D⁺(S) ∖ S` are not strictly before
`s`. It is so for a Cauchy surface `S` with `J⁺(S)` closed; it is not so for the slices `{t = 0} ∪ {t = 1}` of `ℝ × ℝ`. -/
def NotReachedAgain (S : Set M) : Prop :=
  ∀ s ∈ S, ∃ U : Opens M, s ∈ U ∧ ∀ y ∈ closure (C.futureDomain ⊤ S \ S), C.le U y s → y = s

/-- **Connected just before each point**: every point `p` has arbitrarily small open neighbourhoods `U` such that a function which is constant near each
point of an open set containing the `y ≤_U p` other than `p` takes only one value at those of an open `N' ∋ p`. -/
def ConnectedBefore : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ O : Opens M, (∀ y, C.le U y p → y ≠ p → y ∈ O) →
    ∀ c : M → ℝ, (∀ y ∈ O, ∀ᶠ z in 𝓝 y, c z = c y) → ∃ N' : Opens M, p ∈ N' ∧ N' ≤ U ∧
      ∀ y y', C.le N' y p → y ≠ p → C.le N' y' p → y' ≠ p → c y = c y'

variable {C}

/-- It is enough that the events before `p` in `U`, without `p`, are a connected set, for arbitrarily small `U`. -/
theorem connectedBefore_of_isPreconnected
    (h : ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ IsPreconnected {y | C.le U y p ∧ y ≠ p}) :
    C.ConnectedBefore := fun p N hN => by
  obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun O hO c hc => ⟨U, hpU, le_rfl, fun y y' hy hne hy' hne' => ?_⟩⟩
  haveI := Subtype.preconnectedSpace hU
  have hloc : IsLocallyConstant fun x : {y | C.le U y p ∧ y ≠ p} => c x := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (continuous_subtype_val.tendsto x).eventually (hc x (hO x x.2.1 x.2.2))
  exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy, hne⟩ ⟨y', hy', hne'⟩

end Defs

variable {C : Causality M} {S : Set M} {I : Equation M G}

theorem SeparatedByPast.eventuallyEq_of_forall (hR : C.SeparatedByPast I) {O : Opens M} {f f' : M → G} (hf : I.IsSectionOn O f)
    (hf' : I.IsSectionOn O f') {p : M} (hp : p ∈ O) (h : ∀ y, C.le O y p → y ≠ p → f =ᶠ[𝓝 y] f') : f =ᶠ[𝓝 p] f' := by
  obtain ⟨U, hpU, hUO, hU⟩ := hR p O (O.isOpen.mem_nhds hp)
  have h1 := hU _ (hf.mono hUO) _ (hf'.mono hUO) fun y hy hne => (h y (C.le_mono hUO hy) hne).mono fun z hz _ => hz
  filter_upwards [h1, U.isOpen.mem_nhds hpU] with z hz hzU using hz hzU

/-! ### Tools on the order -/

section Order

/-- The complement of `S`, an open set. -/
def offClosed (hS : IsClosed S) : Opens M := ⟨Sᶜ, hS.isOpen_compl⟩

/-- What is before a point of `D⁺(S)`, off `S`, is in `D⁺(S)`. -/
theorem mem_futureDomain_of_le (hC : C.CausallyArcConnected) (hS : IsClosed S) {p q : M} (hp : p ∈ C.futureDomain ⊤ S)
    (hqp : C.le (offClosed hS) q p) : q ∈ C.futureDomain ⊤ S := by
  refine ⟨trivial, fun I c b hc hb hcb => ?_⟩
  obtain ⟨d, hd, hd0, hd1⟩ := (hC _ le_top q p).1.1 hqp
  -- the curve, then the arc, moved to begin at `b`
  have hdS : ∀ t ∈ Icc (0 : ℝ) 1, d t ∉ S := fun t ht => hd.mem t ht
  have hdT : C.CausalCurveOn ⊤ (fun t => d (1 * t + (-b))) b (b + 1) :=
    CurveOn.comp_affine (k := 1) (m := -b) one_pos (by
      rw [show (1 : ℝ) * b + -b = 0 by ring, show (1 : ℝ) * (b + 1) + -b = 1 by ring]
      exact hd.mono_opens C.isRelFamily_le le_top)
  set K : Set ℝ := I ∪ Icc b (b + 1) with hK
  set k : ℝ → M := fun t => if t ≤ b then c t else d (1 * t + (-b)) with hk
  have hkI : ∀ t, t ≤ b → k t = c t := fun t ht => if_pos ht
  have hkJ : ∀ t, b ≤ t → k t = d (1 * t + (-b)) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hkI _ le_rfl, hcb, ← hd0]; congr 1; ring
    · exact if_neg (not_le.2 h)
  have hKle : ∀ t ∈ K, t ≤ b → t ∈ I := by
    rintro t (h | h) ht
    · exact h
    · rw [le_antisymm ht h.1]; exact hb.1
  have hKge : ∀ t ∈ K, b ≤ t → t ∈ Icc b (b + 1) := by
    rintro t (h | h) ht
    · rw [le_antisymm (hb.2 h) ht]; exact ⟨le_rfl, by linarith⟩
    · exact h
  have hKc : C.CausalCurveIn ⊤ K k := by
    refine ⟨⟨b, Or.inl hb.1⟩, ⟨fun x hx y hy z hz => ?_⟩, fun x hx y hy => ?_⟩
    · rcases le_total z b with h | h
      · exact Or.inl (hc.1.ordConnected.out (hKle x hx (hz.1.trans h)) hb.1 ⟨hz.1, h⟩)
      · exact Or.inr ⟨h, hz.2.trans (hKge y hy (h.trans hz.2)).2⟩
    · rcases lt_or_ge y x with h | hxy
      · exact CurveOn.of_lt h
      have hdc : ∀ x y, x ∈ Icc b (b + 1) → y ∈ Icc b (b + 1) → C.CausalCurveOn ⊤ (fun t => d (1 * t + (-b))) x y :=
        fun x y hx hy => CurveOn.restrict hdT hx.1 hy.2 le_rfl fun _ _ => trivial
      rcases le_total y b with h | h
      · exact (hc.1.curve x (hKle x hx (hxy.trans h)) y (hKle y hy h)).congr fun t ht => (hkI t (ht.2.trans h)).symm
      rcases le_total b x with h' | h'
      · exact (hdc x y (hKge x hx h') (hKge y hy h)).congr fun t ht => (hkJ t (h'.trans ht.1)).symm
      · exact CurveOn.concat C.isRelFamily_le (hc.1.curve x (hKle x hx h') b hb.1)
          (hdc b y ⟨le_rfl, by linarith⟩ (hKge y hy h)) h' h (by rw [← hkJ b le_rfl, hkI b le_rfl])
  have hKi : C.PastInextensible ⊤ K k := by
    refine ⟨hKc, fun h => hc.2 ?_⟩
    refine PastExtensible.of_dual_reverse ?_
    have h' : C.dual.FutureExtensible ⊤ (-K) fun t => k (-t) := by
      by_contra h'
      exact (dual_futureInextensible_iff.1 ⟨hKc.reverse, h'⟩ : C.PastInextensible ⊤ K k).2 h
    refine h'.of_subArc hc.1.reverse.nonempty (φ := id) strictMonoOn_id (fun t ht => Or.inl ht) ?_ fun t ht => hkI _ (hb.2 ht)
    rw [image_id]; exact hc.1.reverse.ordConnected
  obtain ⟨_, ⟨t, ht, rfl⟩, hS'⟩ := hp.2 K k (b + 1) hKi
    ⟨Or.inr ⟨by linarith, le_rfl⟩, fun t ht => ht.elim (fun h => by linarith [hb.2 h]) fun h => h.2⟩
    (by rw [hkJ _ (by linarith), ← hd1]; congr 1; ring)
  rcases le_total t b with h | h
  · exact ⟨k t, ⟨t, hKle t ht h, (hkI t h).symm⟩, hS'⟩
  · have := hKge t ht h
    rw [hkJ t h] at hS'
    exact absurd hS' (hdS _ ⟨by linarith [this.1], by linarith [this.2]⟩)

/-- **The last exit** of a causal curve from an open set `N` with closure in `U`: if `y ≤_V w`, `w ∈ N` and `y ∉ N`, a point `z` of the frontier of `N` is
between them in `V`, and before `w` in `U`. -/
theorem exists_frontier_le (hC : C.CausallyArcConnected) {U V N : Opens M} (hNU : closure (N : Set M) ⊆ U) {y w : M} (hyw : C.le V y w)
    (hw : w ∈ N) (hy : y ∉ N) : ∃ z ∈ frontier (N : Set M), C.le V y z ∧ C.le V z w ∧ C.le U z w := by
  obtain ⟨c, hc, h0, h1⟩ := (hC V le_top y w).1.1 hyw
  have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_le hc
  set T : Set ℝ := Icc 0 1 ∩ c ⁻¹' (N : Set M)ᶜ with hT
  have hTc : IsClosed T := hcont.preimage_isClosed_of_isClosed isClosed_Icc N.isOpen.isClosed_compl
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, h0]; exact hy⟩
  have hTb : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
  set τ := sSup T with hτ
  have hτT : τ ∈ T := hTc.csSup_mem hTne hTb
  have hafter : ∀ t ∈ Ioc τ 1, c t ∈ N := fun t ht => by
    by_contra h
    exact absurd (le_csSup hTb ⟨⟨hτT.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  have hτ1 : τ < 1 := lt_of_le_of_ne hτT.1.2 fun h => hτT.2 (by rw [h, h1]; exact hw)
  have hcl : c τ ∈ closure (N : Set M) := by
    have h2 : τ ∈ closure (Ioc τ 1) := by rw [closure_Ioc hτ1.ne]; exact ⟨le_rfl, hτ1.le⟩
    exact ((hcont τ hτT.1).mono fun t ht => ⟨hτT.1.1.trans ht.1.le, ht.2⟩).mem_closure h2 hafter
  have hU : C.CausalCurveOn (V ⊓ U) c τ 1 := CurveOn.restrict hc hτT.1.1 le_rfl inf_le_left fun t ht =>
    ⟨hc.mem t ⟨hτT.1.1.trans ht.1, ht.2⟩, hNU (ht.1.eq_or_lt.elim (fun h => h ▸ hcl) fun h => subset_closure (hafter t ⟨h, ht.2⟩))⟩
  have hle := hU.le_of_le le_rfl hτ1.le le_rfl
  rw [h1] at hle
  refine ⟨c τ, ⟨hcl, fun h => hτT.2 (interior_subset h)⟩, ?_, C.le_mono inf_le_left hle, C.le_mono inf_le_right hle⟩
  rw [← h0]; exact hc.le_of_le le_rfl hτT.1.1 hτT.1.2

/-- If `≤_U` is closed, and no point of a compact `K` is before `x` in `U`, none is before the points near `x`. -/
theorem eventually_forall_not_le {U : Opens M}
    (hU : closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le U z.1 z.2}) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ U) {x : M} (hx : x ∈ U) (h : ∀ y ∈ K, ¬ C.le U y x) : ∀ᶠ w in 𝓝 x, ∀ y ∈ K, ¬ C.le U y w := by
  refine hK.eventually_forall_of_forall_eventually (P := fun w y => ¬ C.le U y w) fun y hy => ?_
  have h1 : (y, x) ∉ closure {z : M × M | C.le U z.1 z.2} := fun h' => h y hy (hU ⟨h', hKU hy, hx⟩)
  have h2 : ∀ᶠ z in 𝓝 (y, x), z ∈ (closure {z : M × M | C.le U z.1 z.2})ᶜ := isClosed_closure.isOpen_compl.mem_nhds h1
  have h3 : Tendsto (fun z : M × M => (z.2, z.1)) (𝓝 (x, y)) (𝓝 (y, x)) := (continuous_swap.tendsto (x, y))
  exact (h3.eventually h2).mono fun z hz h' => hz (subset_closure h')

/-- Small open sets where `≤` is closed, with a relatively compact one inside. -/
theorem SmallClosedLe.exists_compact [T2Space M] [LocallyCompactSpace M] (hL : C.SmallClosedLe) {x : M} {N : Opens M} (hx : x ∈ N) :
    ∃ U W : Opens M, U ≤ N ∧ x ∈ W ∧ closure (W : Set M) ⊆ U ∧ IsCompact (closure (W : Set M)) ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆ {z : M × M | C.le U z.1 z.2} := by
  obtain ⟨U, hUN, hxU, hU⟩ := hL x N hx
  obtain ⟨W, hW, hxW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure (isCompact_singleton (x := x)) U.isOpen
    (singleton_subset_iff.2 hxU)
  exact ⟨U, ⟨W, hW⟩, hUN, hxW rfl, hWU, hWc, hU⟩

end Order

/-! ### The theorem for a sheaf of maps -/

section Core

/-- The points of `D⁺(S)` whose past, off `S`, is contained in `O`. -/
def controlled (C : Causality M) (hS : IsClosed S) (O : Opens M) : Set M :=
  {p | p ∈ C.futureDomain ⊤ S ∧ ∀ y, C.le (offClosed hS) y p → y ∈ O}

variable {hS : IsClosed S} {O : Opens M}

theorem mem_of_mem_controlled (hSO : S ⊆ O) {p : M} (hp : p ∈ controlled C hS O) : p ∈ O := by
  by_cases h : p ∈ S
  · exact hSO h
  · exact hp.2 p (C.le_refl h)

theorem controlled_of_le (hC : C.CausallyArcConnected) {p q : M} (hp : p ∈ controlled C hS O) (hqp : C.le (offClosed hS) q p) :
    q ∈ controlled C hS O :=
  ⟨mem_futureDomain_of_le hC hS hp.1 hqp, fun y hy => hp.2 y (C.le_trans hy hqp)⟩

theorem subset_controlled : S ⊆ controlled C hS O := fun _ hs =>
  ⟨subset_futureDomain (W := ⊤) (subset_univ _) hs, fun _ hy => absurd hs (C.le_mem_right hy)⟩

variable [T2Space M] [SecondCountableTopology M]

/-- **Uniqueness**: two sections equal near `S`, on open sets which contain the past of `p` down to `S`, are equal near `p`. -/
theorem SeparatedByPast.eventuallyEq_of_mem_controlled (hC : C.CausallyArcConnected) (hR : C.SeparatedByPast I) {O' : Opens M}
    {f f' : M → G} (hf : I.IsSectionOn O f) (hf' : I.IsSectionOn O' f') (hff : ∀ s ∈ S, f =ᶠ[𝓝 s] f') {p : M}
    (hp : p ∈ controlled C hS O) (hp' : p ∈ controlled C hS O') : f =ᶠ[𝓝 p] f' := by
  by_contra hbad
  have hop : IsOpen {w | f =ᶠ[𝓝 w] f'} := isOpen_setOf_eventually_nhds
  obtain ⟨w, hwB, hwp, hmin⟩ := exists_first_of_mem_futureDomain hC (V := offClosed hS) (S := S) (fun _ h => h)
    (B := {w | f =ᶠ[𝓝 w] f'}ᶜ) hop.isClosed_compl (fun w hw hwS => hw (hff w hwS)) hp.1 hbad
  refine hwB ?_
  refine hR.eventuallyEq_of_forall (O := O ⊓ O' ⊓ offClosed hS) (hf.mono (inf_le_left.trans inf_le_left))
    (hf'.mono (inf_le_left.trans inf_le_right)) ⟨⟨hp.2 w hwp, hp'.2 w hwp⟩, C.le_mem_left hwp⟩ fun y hy hne => ?_
  by_contra h
  exact hne (hmin y h (C.le_mono inf_le_right hy))

variable [LocallyCompactSpace M]

omit [SecondCountableTopology M] in
/-- If no limit of points of `D⁺(S)` which are not controlled is strictly before `x`, then all the points of `D⁺(S)` near `x` are controlled. -/
theorem eventually_mem_controlled_of_forall (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hSO : S ⊆ O) {x : M}
    (hx : x ∈ controlled C hS O) {U₀ : Opens M} (hxU₀ : x ∈ U₀)
    (h : ∀ y ∈ closure (C.futureDomain ⊤ S \ controlled C hS O), C.le U₀ y x → y = x) :
    ∀ᶠ w in 𝓝 x, w ∈ C.futureDomain ⊤ S → w ∈ controlled C hS O := by
  obtain ⟨U, W, hUO, hxW, hWU, hWc, hU⟩ := hL.exists_compact (N := O ⊓ U₀) (x := x) ⟨mem_of_mem_controlled hSO hx, hxU₀⟩
  have hK : IsCompact (frontier (W : Set M) ∩ closure (C.futureDomain ⊤ S \ controlled C hS O)) :=
    (hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure).inter_right isClosed_closure
  have hev := eventually_forall_not_le hU hK (fun y hy => hWU (frontier_subset_closure hy.1)) (hWU (subset_closure hxW))
    fun y hy hyx => by
      have := h y hy.2 (C.le_mono (hUO.trans inf_le_right) hyx)
      subst this
      exact hy.1.2 (by rwa [W.isOpen.interior_eq])
  filter_upwards [hev, W.isOpen.mem_nhds hxW] with w hw hwW hwD
  by_contra hwn
  obtain ⟨y, hyw, hyO⟩ : ∃ y, C.le (offClosed hS) y w ∧ y ∉ O := by
    by_contra hcon; push Not at hcon; exact hwn ⟨hwD, hcon⟩
  obtain ⟨z, hz, hyz, hzw, hzU⟩ := exists_frontier_le hC hWU hyw hwW fun hy =>
    hyO (hUO (hWU (subset_closure hy))).1
  exact hw z ⟨hz, subset_closure ⟨mem_futureDomain_of_le hC hS hwD hzw, fun h' => hyO (h'.2 y hyz)⟩⟩ hzU

/-- **`controlled` is open in `D⁺(S)`**, if `S` is not reached again. -/
theorem eventually_mem_controlled (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hA : C.NotReachedAgain S) (hSO : S ⊆ O)
    {x : M} (hx : x ∈ controlled C hS O) : ∀ᶠ w in 𝓝 x, w ∈ C.futureDomain ⊤ S → w ∈ controlled C hS O := by
  have key : ∀ {x : M}, x ∈ controlled C hS O → (∀ᶠ w in 𝓝 x, w ∈ C.futureDomain ⊤ S → w ∈ controlled C hS O) →
      x ∉ closure (C.futureDomain ⊤ S \ controlled C hS O) := fun _ h hcl => by
    obtain ⟨w, hw, hw'⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually h |>.exists
    exact hw.2 (hw' hw.1)
  have hSB : ∀ s ∈ S, s ∉ closure (C.futureDomain ⊤ S \ controlled C hS O) := fun s hs => by
    obtain ⟨U, hsU, hU⟩ := hA s hs
    exact key (subset_controlled hs) (eventually_mem_controlled_of_forall hC hL hSO (subset_controlled hs) hsU
      fun y hy => hU y (closure_mono (sdiff_subset_sdiff_right subset_controlled) hy))
  by_contra hbad
  have hxB : x ∈ closure (C.futureDomain ⊤ S \ controlled C hS O) := by
    rw [mem_closure_iff_frequently]
    exact fun h => hbad (h.mono fun w hw hwD => by by_contra h'; exact hw ⟨hwD, h'⟩)
  obtain ⟨w, hwB, hwx, hmin⟩ := exists_first_of_mem_futureDomain hC (V := offClosed hS) (S := S) (fun _ h => h) isClosed_closure
    (fun w hw hwS => hSB w hwS hw) hx.1 hxB
  have hwc := controlled_of_le hC hx hwx
  exact key hwc (eventually_mem_controlled_of_forall hC hL hSO hwc (C.le_mem_left hwx) hmin) hwB

/-- **A section near `S` extends to the domain of dependence.** -/
theorem ExtendsFromPast.exists_section [Nonempty G] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe) (hE : C.ExtendsFromPast I)
    (hR : C.SeparatedByPast I) (hS : IsClosed S) (hA : C.NotReachedAgain S) {O₀ : Opens M} (hO₀ : S ⊆ O₀) {f₀ : M → G}
    (hf₀ : I.IsSectionOn O₀ f₀) :
    ∃ (O : Opens M) (f : M → G), C.futureDomain ⊤ S ⊆ O ∧ I.IsSectionOn O f ∧ ∀ s ∈ S, f =ᶠ[𝓝 s] f₀ := by
  haveI : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  let good : Opens M → (M → G) → Prop := fun O f => S ⊆ O ∧ I.IsSectionOn O f ∧ ∀ s ∈ S, f =ᶠ[𝓝 s] f₀
  set Z : Set M := {p | ∃ O f, good O f ∧ p ∈ controlled C hS O} with hZ
  have hZD : Z ⊆ C.futureDomain ⊤ S := fun p ⟨O, f, _, hp⟩ => hp.1
  have hSZ : S ⊆ Z := fun s hs => ⟨O₀, f₀, ⟨hO₀, hf₀, fun _ _ => .rfl⟩, subset_controlled hs⟩
  have hZle : ∀ {p q : M}, p ∈ Z → C.le (offClosed hS) q p → q ∈ Z := fun ⟨O, f, h, hp⟩ hqp => ⟨O, f, h, controlled_of_le hC hp hqp⟩
  have hZo : ∀ {p : M}, p ∈ Z → ∀ᶠ w in 𝓝 p, w ∈ C.futureDomain ⊤ S → w ∈ Z := fun ⟨O, f, h, hp⟩ =>
    (eventually_mem_controlled hC hL hA h.1 hp).mono fun w hw hwD => ⟨O, f, h, hw hwD⟩
  -- one section near `Z`
  obtain ⟨O₁, f₁, hZO, hf₁, hf₁S⟩ : ∃ (O : Opens M) (f : M → G), Z ⊆ O ∧ I.IsSectionOn O f ∧ ∀ s ∈ S, f =ᶠ[𝓝 s] f₀ := by
    choose! O f hgood hcon using fun (p : M) (hp : p ∈ Z) => hp
    obtain ⟨O₁, f₁, h1, h2, h3⟩ := Equation.exists_isSectionOn_of_germs (I := I) (Z := Z) f fun z hz => by
      obtain ⟨T, hT, hTo, hzT⟩ := mem_nhds_iff.1 (eventually_mem_controlled hC hL hA (hgood z hz).1 (hcon z hz))
      refine ⟨O z ⊓ ⟨T, hTo⟩, ⟨mem_of_mem_controlled (hgood z hz).1 (hcon z hz), hzT⟩, (hgood z hz).2.1.mono inf_le_left,
        fun w hw hwO => ?_⟩
      exact hR.eventuallyEq_of_mem_controlled hC (hgood w hw).2.1 (hgood z hz).2.1
        (fun s hs => ((hgood w hw).2.2 s hs).trans ((hgood z hz).2.2 s hs).symm) (hcon w hw) (hT hwO.2 (hZD hw))
    exact ⟨O₁, f₁, h1, h2, fun s hs => (h3 s (hSZ hs)).trans ((hgood s (hSZ hs)).2.2 s hs)⟩
  refine ⟨O₁, f₁, fun p hp => hZO ?_, hf₁, hf₁S⟩
  by_contra hpZ
  -- a first point which is not in `Z`
  have hnot : ∀ {x : M}, x ∈ Z → x ∉ closure (C.futureDomain ⊤ S \ Z) := fun h hcl => by
    obtain ⟨w, hw, hw'⟩ := (mem_closure_iff_frequently.1 hcl).and_eventually (hZo h) |>.exists
    exact hw.2 (hw' hw.1)
  obtain ⟨w, hwB, hwp, hmin⟩ := exists_first_of_mem_futureDomain hC (V := offClosed hS) (S := S) (fun _ h => h) isClosed_closure
    (fun w hw hwS => hnot (hSZ hwS) hw) hp (subset_closure ⟨hp, hpZ⟩)
  have hwZ : w ∉ Z := fun h => hnot h hwB
  have hwS : w ∈ offClosed hS := C.le_mem_left hwp
  have hwD : w ∈ C.futureDomain ⊤ S := mem_futureDomain_of_le hC hS hp hwp
  have hpast : ∀ y, C.le (offClosed hS) y w → y ≠ w → y ∈ Z := fun y hy hne => by
    by_contra h
    exact hne (hmin y (subset_closure ⟨mem_futureDomain_of_le hC hS hwD hy, h⟩) hy)
  -- the section extends near `w`
  obtain ⟨U, hwU, hUS, hU⟩ := hE w _ ((offClosed hS).isOpen.mem_nhds hwS)
  obtain ⟨N, hwN, hNU, h', hh', hagree⟩ := hU O₁ (fun y hy hne => hZO (hpast y (C.le_mono hUS hy) hne)) _ hf₁
  obtain ⟨h, hh, hhe⟩ := Equation.exists_isSectionOn hh'
  have hNS : N ≤ offClosed hS := hNU.trans hUS
  have hagr : ∀ y, C.le N y w → y ≠ w → f₁ =ᶠ[𝓝 y] h := fun y hy hne => by
    filter_upwards [hagree y hy hne, N.isOpen.mem_nhds (C.le_mem_left hy),
      O₁.isOpen.mem_nhds (hZO (hpast y (C.le_mono hNS hy) hne))] with z hz hzN hzO
    rw [hhe ⟨z, hzN⟩, hz hzN hzO]
  -- and it is the first one, near the points of `Z` which are near `w`
  have hnear : ∀ᶠ q in 𝓝 w, q ∈ Z → f₁ =ᶠ[𝓝 q] h := by
    obtain ⟨V, W, hVN, hwW, hWV, hWc, hV⟩ := hL.exists_compact hwN
    have hop : IsOpen {q | f₁ =ᶠ[𝓝 q] h} := isOpen_setOf_eventually_nhds
    have hK : IsCompact (frontier (W : Set M) ∩ {q | f₁ =ᶠ[𝓝 q] h}ᶜ) :=
      (hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure).inter_right hop.isClosed_compl
    have hev := eventually_forall_not_le hV hK (fun y hy => hWV (frontier_subset_closure hy.1)) (hWV (subset_closure hwW))
      fun y hy hyw => hy.2 (hagr y (C.le_mono hVN hyw) (by
        rintro rfl; exact hy.1.2 (by rwa [W.isOpen.interior_eq])))
    filter_upwards [hev, W.isOpen.mem_nhds hwW] with q hq hqW hqZ
    by_contra hbad
    obtain ⟨x, ⟨hxW, hxb⟩, hxq, hxmin⟩ := exists_first_of_mem_futureDomain hC (V := V) (S := S) (fun x hx => hNS (hVN hx))
      (isClosed_closure.inter hop.isClosed_compl) (fun x hx => hWV hx.1) (hZD hqZ)
      (show q ∈ closure (W : Set M) ∩ {q | f₁ =ᶠ[𝓝 q] h}ᶜ from ⟨subset_closure hqW, hbad⟩)
    by_cases hx : x ∈ W
    · have hxZ : x ∈ Z := hZle hqZ (C.le_mono (hVN.trans hNS) hxq)
      refine hxb (hR.eventuallyEq_of_forall (O := O₁ ⊓ W) (hf₁.mono inf_le_left)
        (hh.mono (inf_le_right.trans fun y hy => hVN (hWV (subset_closure hy)))) ⟨hZO hxZ, hx⟩ fun y hy hne => ?_)
      by_contra hyb
      exact hne (hxmin y ⟨subset_closure (C.le_mem_left hy).2, hyb⟩
        (C.le_mono (inf_le_right.trans fun z hz => hWV (subset_closure hz)) hy))
    · exact hq x ⟨⟨hxW, by rwa [W.isOpen.interior_eq]⟩, hxb⟩ hxq
  -- so there is a section on a neighbourhood of `Z ∪ {w}`
  obtain ⟨T, hT, hTo, hwT⟩ := mem_nhds_iff.1 hnear
  classical
  obtain ⟨O₂, f₂, h1, h2, h3⟩ := Equation.exists_isSectionOn_of_germs (I := I) (Z := insert w Z) (fun z => if z = w then h else f₁)
    fun z hz => by
      by_cases hzw : z = w
      · subst hzw
        refine ⟨N ⊓ ⟨T, hTo⟩, ⟨hwN, hwT⟩, by simpa using hh.mono inf_le_left, fun q hq hqO => ?_⟩
        by_cases hqw : q = z
        · subst hqw; exact .rfl
        · simp only [hqw, if_false, if_true]
          exact hT hqO.2 (hq.resolve_left hqw)
      · have hzZ : z ∈ Z := hz.resolve_left hzw
        refine ⟨O₁ ⊓ ⟨{w}ᶜ, isOpen_compl_singleton⟩, ⟨hZO hzZ, hzw⟩, by simpa [hzw] using hf₁.mono inf_le_left, fun q _ hqO => ?_⟩
        have hqw : q ≠ w := hqO.2
        simp only [hqw, hzw, if_false]; exact .rfl
  refine hwZ ⟨O₂, f₂, ⟨fun s hs => h1 (Or.inr (hSZ hs)), h2, fun s hs => ?_⟩, hwD, fun y hy => h1 ?_⟩
  · have := h3 s (Or.inr (hSZ hs))
    have hsw : s ≠ w := fun h => hwS (h ▸ hs)
    simp only [hsw, if_false] at this
    exact this.trans (hf₁S s hs)
  · by_cases h' : y = w
    · exact Or.inl h'
    · exact Or.inr (hpast y hy h')

end Core

/-! ### When `S` is not reached again -/

section Reached

variable [T2Space M] [SecondCountableTopology M]

/-- Each point is the end of a causal curve which is inextensible before its beginning. -/
theorem exists_pastInextensible_to (p : M) :
    ∃ (J : Set ℝ) (γ : ℝ → M) (b : ℝ), C.PastInextensible ⊤ J γ ∧ IsGreatest J b ∧ γ b = p := by
  obtain ⟨J, γ, hγ, -, φ, -, hφm, -, hφe, hφend⟩ := exists_pastInextensible_of_t1_secondCountable (C := C) (W := ⊤) (I := {0}) (c := fun _ => p)
    ⟨singleton_nonempty _, ordConnected_singleton, fun _ _ _ _ => causalCurveOn_const trivial⟩
  refine ⟨J, γ, φ 0, hγ, ⟨hφm rfl, fun t ht => ?_⟩, hφe 0 rfl⟩
  by_contra h
  obtain ⟨t', ht', h'⟩ := hφend 0 rfl t ht (not_le.1 h).le
  rw [mem_singleton_iff.1 ht'] at h'
  exact h h'.symm.le

/-- Each point of `D⁺(S)` is after a point of `S`. -/
theorem futureDomain_subset_Jplus : C.futureDomain ⊤ S ⊆ C.Jplus ⊤ S := fun p hp => by
  obtain ⟨J, γ, b, hγ, hb, rfl⟩ := exists_pastInextensible_to (C := C) p
  obtain ⟨_, ⟨t, ht, rfl⟩, htS⟩ := hp.2 J γ b hγ hb rfl
  exact ⟨γ t, htS, hγ.1.le_of_le ht hb.1 (hb.2 ht)⟩

/-- **An acausal set whose domain of dependence is closed is not reached again.** -/
theorem IsAcausal.notReachedAgain (hA : C.IsAcausal S) (hcaus : C.IsCausal) (hD : IsClosed (C.futureDomain ⊤ S)) : C.NotReachedAgain S := by
  refine fun s hs => ⟨⊤, trivial, fun y hy hys => ?_⟩
  have hyD : y ∈ C.futureDomain ⊤ S := closure_minimal sdiff_subset hD hy
  obtain ⟨x, hxS, h1⟩ := futureDomain_subset_Jplus hyD
  rw [hA _ hxS s hs (C.le_trans h1 hys)] at h1
  exact hcaus hys h1

/-- For a Cauchy surface, `D⁺(S) = J⁺(S)`. -/
theorem IsCauchySurface.futureDomain_eq (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (h : C.IsCauchySurface S) :
    C.futureDomain ⊤ S = C.Jplus ⊤ S := by
  refine futureDomain_subset_Jplus.antisymm fun p hp => ⟨trivial, fun I c b hc hb hcb => ?_⟩
  obtain ⟨t, ht, htS⟩ := PastInextensible.exists_mem_of_mem_Jplus h hC hcaus hc ⟨b, hb.1, hcb.symm ▸ hp⟩
  exact ⟨c t, ⟨t, ht, rfl⟩, htS⟩

/-- **A Cauchy surface `S` with `J⁺(S)` closed is not reached again.** -/
theorem IsCauchySurface.notReachedAgain (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (h : C.IsCauchySurface S)
    (hJ : IsClosed (C.Jplus ⊤ S)) : C.NotReachedAgain S :=
  (h.isAcausal_of_t1_secondCountable hC).notReachedAgain hcaus (by rwa [h.futureDomain_eq hC hcaus])

omit [T2Space M] [SecondCountableTopology M] in
theorem SmallClosedLe.dual (h : C.SmallClosedLe) : C.dual.SmallClosedLe := fun p N hp => by
  obtain ⟨V, hVN, hpV, hV⟩ := h p N hp
  refine ⟨V, hVN, hpV, ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  exact hV ⟨map_mem_closure (f := Prod.swap) (t := {z : M × M | C.le V z.1 z.2}) continuous_swap hcl fun z hz => hz, hb, ha⟩

/-- **With a Cauchy surface, a section near `S` extends to `M`**, if the sections extend from the past and from the future. -/
theorem IsCauchySurface.exists_section [LocallyCompactSpace M] [Nonempty G] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe)
    (hcaus : C.IsCausal) (hSc : C.IsCauchySurface S) (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S))
    (hE : C.ExtendsFromPast I) (hE' : C.dual.ExtendsFromPast I) (hR : C.SeparatedByPast I) (hR' : C.dual.SeparatedByPast I)
    {O₀ : Opens M} (hO₀ : S ⊆ O₀) {f₀ : M → G} (hf₀ : I.IsSectionOn O₀ f₀) :
    ∃ f : M → G, I.IsSectionOn ⊤ f ∧ ∀ s ∈ S, f =ᶠ[𝓝 s] f₀ := by
  haveI : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have hint : C.Jplus ⊤ S ∩ C.Jminus ⊤ S = S := IsAcausal.Jplus_inter_Jminus hcaus (hSc.isAcausal_of_t1_secondCountable hC)
  have hS : IsClosed S := hint ▸ hJp.inter hJm
  have hSc' : C.dual.IsCauchySurface S := dual_isCauchySurfaceOn.2 hSc
  have hcaus' : C.dual.IsCausal := fun x y h1 h2 => hcaus h2 h1
  have hC' : C.dual.CausallyArcConnected := dual_causallyArcConnectedOn.2 hC
  obtain ⟨O, f, hO, hf, hfS⟩ := hE.exists_section hC hL hR hS (hSc.notReachedAgain hC hcaus hJp) hO₀ hf₀
  obtain ⟨O', f', hO', hf', hfS'⟩ := hE'.exists_section hC' hL.dual hR' hS (hSc'.notReachedAgain hC' hcaus' hJm) hO₀ hf₀
  rw [hSc.futureDomain_eq hC hcaus] at hO
  rw [hSc'.futureDomain_eq hC' hcaus'] at hO'
  have hcov : ∀ z, z ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S := hSc.cover_of_t1_secondCountable
  classical
  obtain ⟨T, F, hT, hF, hFe⟩ := Equation.exists_isSectionOn_of_germs (I := I) (Z := univ)
    (fun z => if z ∈ C.Jplus ⊤ S then f else f') fun z _ => by
      by_cases hzp : z ∈ C.Jplus ⊤ S
      · by_cases hzm : z ∈ C.Jminus ⊤ S
        · have hzS : z ∈ S := hint.subset ⟨hzp, hzm⟩
          obtain ⟨A, hA, hAo, hzA⟩ := mem_nhds_iff.1 ((hfS z hzS).trans (hfS' z hzS).symm).eventuallyEq_nhds
          refine ⟨O ⊓ ⟨A, hAo⟩, ⟨hO hzp, hzA⟩, by simpa [hzp] using hf.mono inf_le_left, fun w _ hw => ?_⟩
          by_cases hwp : w ∈ C.Jplus ⊤ S
          · simp only [hzp, hwp, if_true]; exact .rfl
          · simp only [hzp, hwp, if_true, if_false]; exact (hA hw.2).symm
        · refine ⟨O ⊓ ⟨(C.Jminus ⊤ S)ᶜ, hJm.isOpen_compl⟩, ⟨hO hzp, hzm⟩, by simpa [hzp] using hf.mono inf_le_left, fun w _ hw => ?_⟩
          have hwp : w ∈ C.Jplus ⊤ S := (hcov w).resolve_right hw.2
          simp only [hzp, hwp, if_true]; exact .rfl
      · refine ⟨O' ⊓ ⟨(C.Jplus ⊤ S)ᶜ, hJp.isOpen_compl⟩, ⟨hO' ((hcov z).resolve_left hzp), hzp⟩,
          by simpa [hzp] using hf'.mono inf_le_left, fun w _ hw => ?_⟩
        have hwp : w ∉ C.Jplus ⊤ S := hw.2
        simp only [hzp, hwp, if_false]; exact .rfl
  have hTt : T = ⊤ := top_le_iff.1 fun x _ => hT (mem_univ x)
  subst hTt
  refine ⟨F, hF, fun s hs => ?_⟩
  have h1 := hFe s (mem_univ s)
  have hsp : s ∈ C.Jplus ⊤ S := (hint.symm.subset hs).1
  simp only [hsp, if_true] at h1
  exact h1.trans (hfS s hs)

end Reached

end Causality

/-! ### Equations on which a sheaf of groups acts -/

/-- **A sheaf of groups which acts on an equation** `E`, with values in the group `G`: over each open set `U`, a group of maps `U → G`, which acts on the
solutions on `U`; the action commutes with the restrictions. It need not be pointwise. The laws are asked on `gauge.Sol U` and `E.Sol U` only. -/
structure GaugeAction {M : Type u} {B : Type v} [TopologicalSpace M] (E : Equation M B) (G : Type w) [Group G] where
  /-- The changes of gauge: a sheaf of maps with values in `G`. -/
  gauge : Equation M G
  one_mem : ∀ U : Opens M, (1 : U → G) ∈ gauge.Sol U
  mul_mem : ∀ {U : Opens M} {χ χ' : U → G}, χ ∈ gauge.Sol U → χ' ∈ gauge.Sol U → χ * χ' ∈ gauge.Sol U
  inv_mem : ∀ {U : Opens M} {χ : U → G}, χ ∈ gauge.Sol U → χ⁻¹ ∈ gauge.Sol U
  /-- The action over the open set `U`. -/
  act : ∀ U : Opens M, (U → G) → (U → B) → U → B
  act_mem : ∀ {U : Opens M} {χ : U → G} {u : U → B}, χ ∈ gauge.Sol U → u ∈ E.Sol U → act U χ u ∈ E.Sol U
  act_restrict : ∀ {U V : Opens M} (h : V ≤ U) {χ : U → G} {u : U → B}, χ ∈ gauge.Sol U → u ∈ E.Sol U →
    act V (fun x => χ ⟨x, h x.2⟩) (fun x => u ⟨x, h x.2⟩) = fun x : V => act U χ u ⟨x, h x.2⟩
  act_one : ∀ {U : Opens M} {u : U → B}, u ∈ E.Sol U → act U 1 u = u
  act_mul : ∀ {U : Opens M} {χ χ' : U → G} {u : U → B}, χ ∈ gauge.Sol U → χ' ∈ gauge.Sol U → u ∈ E.Sol U →
    act U (χ * χ') u = act U χ (act U χ' u)

namespace GaugeAction

variable {M : Type u} {B : Type v} {G : Type w} [TopologicalSpace M] {E : Equation M B} [Group G] (𝒜 : GaugeAction E G)

/-- `χ` is **an equivalence between `u` and `v`** on the open set `U`. -/
def IsEquiv (U : Opens M) (χ : U → G) (u v : U → B) : Prop := χ ∈ 𝒜.gauge.Sol U ∧ 𝒜.act U χ u = v

/-- **The sheaf of the equivalences** between two solutions on `M`. -/
def equivSheaf {u : M → B} (hu : E.IsSolution u) (v : M → B) : Equation M G where
  Sol U := {χ | 𝒜.IsEquiv U χ (fun x => u x) fun x => v x}
  restrict {U V} h χ hχ := ⟨𝒜.gauge.restrict h hχ.1, by
    have := 𝒜.act_restrict h hχ.1 (hu.restrict U)
    rw [hχ.2] at this
    exact this⟩
  glue {U} 𝒪 h𝒪 hcov χ hχ := by
    have h1 : χ ∈ 𝒜.gauge.Sol U := 𝒜.gauge.glue 𝒪 h𝒪 hcov χ fun O hO => (hχ O hO).1
    refine ⟨h1, funext fun x => ?_⟩
    obtain ⟨O, hO, hxO⟩ := hcov x x.2
    have h2 := 𝒜.act_restrict (h𝒪 O hO) h1 (hu.restrict U)
    rw [(hχ O hO).2] at h2
    exact (congrFun h2 ⟨x, hxO⟩).symm

variable (C : Causality M)

/-- **`u` is determined by the past, up to gauge**: every point `p` has arbitrarily small open neighbourhoods `U` such that, for each solution `v` on `U`,
and each equivalence `χ` between `u` and `v` on an open set which contains the `y ≤_U p` other than `p`, there is an equivalence `χ'` between `u` and
`v` on an open `N' ∋ p`, equal to `χ` near each `y ≤_{N'} p` other than `p`. -/
def DeterminedByPast (u : M → B) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ v ∈ E.Sol U, ∀ (O : Opens M) (hO : O ≤ U),
    (∀ y, C.le U y p → y ≠ p → y ∈ O) → ∀ χ : O → G, 𝒜.IsEquiv O χ (fun x => u x) (fun x => v ⟨x, hO x.2⟩) →
      ∃ (N' : Opens M) (hN' : N' ≤ U), p ∈ N' ∧ ∃ χ' : N' → G, 𝒜.IsEquiv N' χ' (fun x => u x) (fun x => v ⟨x, hN' x.2⟩) ∧
        ∀ y, C.le N' y p → y ≠ p → ∀ᶠ z in 𝓝 y, ∀ (hz : z ∈ N') (hz' : z ∈ O), χ' ⟨z, hz⟩ = χ ⟨z, hz'⟩

/-- **The stabilisers of `u` are determined by the past**: every point `p` has arbitrarily small open neighbourhoods `U` such that an equivalence between
`u` and `u` on `U` which is `1` near each `y ≤_U p` other than `p` is `1` near `p`. -/
def StabiliserDeterminedByPast (u : M → B) : Prop :=
  ∀ p : M, ∀ N ∈ 𝓝 p, ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ χ : U → G, 𝒜.IsEquiv U χ (fun x => u x) (fun x => u x) →
    (∀ y, C.le U y p → y ≠ p → ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, χ ⟨z, hz⟩ = 1) → ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, χ ⟨z, hz⟩ = 1

variable {𝒜 C} {u v : M → B} {S : Set M}

/-- It says that the constant `1` is determined by the past, for the sheaf of the equivalences between `u` and `u`. -/
theorem stabiliserDeterminedByPast_iff (hu : E.IsSolution u) :
    𝒜.StabiliserDeterminedByPast C u ↔ C.DeterminedByPast (𝒜.equivSheaf hu u) fun _ => 1 := Iff.rfl

/-- **A free action**: without stabilisers, nothing is asked. -/
theorem StabiliserDeterminedByPast.of_free (h : ∀ (U : Opens M) (χ : U → G), 𝒜.IsEquiv U χ (fun x => u x) (fun x => u x) → χ = 1) :
    𝒜.StabiliserDeterminedByPast C u := fun p N hN =>
  ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun χ hχ _ =>
    Eventually.of_forall fun z hz => by rw [h _ χ hχ]; rfl⟩

/-- Then the equivalences between `u` and `v` are separated by the past: `χ'⁻¹ χ` is in the stabiliser. -/
theorem StabiliserDeterminedByPast.separatedByPast (hu : E.IsSolution u) (h : 𝒜.StabiliserDeterminedByPast C u) (v : M → B) :
    C.SeparatedByPast (𝒜.equivSheaf hu v) := fun p N hN => by
  obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun g hg k hk hy => ?_⟩
  have huU := hu.restrict U
  have h1 : 𝒜.IsEquiv U (k⁻¹ * g) (fun x => u x) (fun x => u x) := by
    refine ⟨𝒜.mul_mem (𝒜.inv_mem hk.1) hg.1, ?_⟩
    rw [𝒜.act_mul (𝒜.inv_mem hk.1) hg.1 huU, hg.2, ← hk.2, ← 𝒜.act_mul (𝒜.inv_mem hk.1) hk.1 huU, inv_mul_cancel, 𝒜.act_one huU]
  exact (hU _ h1 fun y hyp hne => (hy y hyp hne).mono fun z hz hzU => by simp [hz hzU]).mono fun z hz hzU =>
    (inv_mul_eq_one.1 (hz hzU)).symm

/-- The equivalences between `u` and a solution `v` on `M` extend from the past. -/
theorem DeterminedByPast.extendsFromPast (hu : E.IsSolution u) (hv : E.IsSolution v) (h : 𝒜.DeterminedByPast C u) :
    C.ExtendsFromPast (𝒜.equivSheaf hu v) := fun p N hN => by
  obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
  refine ⟨U, hpU, hUN, fun O hO g hg => ?_⟩
  obtain ⟨N', hN'U, hpN', χ', hχ', hagr⟩ := hU _ (hv.restrict U) (O ⊓ U) inf_le_right (fun y hy hne => ⟨hO y hy hne, C.le_mem_left hy⟩)
    _ ((𝒜.equivSheaf hu v).restrict (inf_le_left : O ⊓ U ≤ O) hg)
  exact ⟨N', hpN', hN'U, χ', hχ', fun y hy hne => (hagr y hy hne).mono fun z hz hzN hzO => hz hzN ⟨hzO, hN'U hzN⟩⟩

/-- The action of the trivial group. -/
def trivialAction (E : Equation M B) : GaugeAction E PUnit where
  gauge := ⟨fun _ => univ, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  one_mem _ := trivial
  mul_mem _ _ := trivial
  inv_mem _ := trivial
  act _ _ u := u
  act_mem _ h := h
  act_restrict _ _ _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- **For the trivial group, « determined by the past up to gauge » is « determined by the past ».** -/
theorem trivialAction_determinedByPast_iff : (trivialAction E).DeterminedByPast C u ↔ C.DeterminedByPast E u := by
  have hiff : ∀ {O : Opens M} {χ : O → PUnit} {w w' : O → B}, (trivialAction E).IsEquiv O χ w w' ↔ w = w' := fun {_ _ _ _} =>
    ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  constructor
  · intro h p N hN
    obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
    refine ⟨U, hpU, hUN, fun v hv hy => ?_⟩
    set O : Opens M := ⟨interior {z | ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z}, isOpen_interior⟩ ⊓ U with hO
    obtain ⟨N', hN'U, hpN', χ', hχ', -⟩ := hU v hv O inf_le_right (fun y hyp hne => ⟨mem_interior_iff_mem_nhds.2 (hy y hyp hne), C.le_mem_left hyp⟩)
      (fun _ => PUnit.unit) (hiff.2 (funext fun x => (interior_subset x.2.1 x.2.2).symm))
    filter_upwards [N'.isOpen.mem_nhds hpN'] with z hz _ using (congrFun (hiff.1 hχ') ⟨z, hz⟩).symm
  · intro h p N hN
    obtain ⟨U, hpU, hUN, hU⟩ := h p N hN
    refine ⟨U, hpU, hUN, fun v hv O hO hPO χ hχ => ?_⟩
    have h1 := hU v hv fun y hy hne => by
      filter_upwards [O.isOpen.mem_nhds (hPO y hy hne)] with z hz _ using (congrFun (hiff.1 hχ) ⟨z, hz⟩).symm
    obtain ⟨T, hT, hTo, hpT⟩ := mem_nhds_iff.1 h1
    exact ⟨U ⊓ ⟨T, hTo⟩, inf_le_left, ⟨hpU, hpT⟩, fun _ => PUnit.unit, hiff.2 (funext fun x => (hT x.2.2 x.2.1).symm),
      fun _ _ _ => Eventually.of_forall fun _ _ _ => rfl⟩

section Theorem

variable [T2Space M] [SecondCountableTopology M]

/-- **An equivalence near `S` extends to the domain of dependence of `S`.** Let `u` be a solution which is determined by the past up to gauge, and whose
stabilisers are determined by the past; let `S` be closed, and not reached again. An equivalence `χ₀` between `u` and a solution `v` on an open set which
contains `S` gives an equivalence on an open set which contains `D⁺(S)`, equal to `χ₀` near each point of `S`. -/
theorem DeterminedByPast.exists_equiv [LocallyCompactSpace M] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe)
    (h : 𝒜.DeterminedByPast C u) (hst : 𝒜.StabiliserDeterminedByPast C u) (hu : E.IsSolution u) (hv : E.IsSolution v)
    (hS : IsClosed S) (hA : C.NotReachedAgain S) {O₀ : Opens M} (hO₀ : S ⊆ O₀) {χ₀ : O₀ → G}
    (hχ₀ : 𝒜.IsEquiv O₀ χ₀ (fun x => u x) (fun x => v x)) :
    ∃ (O : Opens M) (χ : O → G), C.futureDomain ⊤ S ⊆ O ∧ 𝒜.IsEquiv O χ (fun x => u x) (fun x => v x) ∧
      ∀ s ∈ S, ∀ᶠ z in 𝓝 s, ∀ (hz : z ∈ O) (hz' : z ∈ O₀), χ ⟨z, hz⟩ = χ₀ ⟨z, hz'⟩ := by
  obtain ⟨f₀, hf₀, he⟩ := Equation.exists_isSectionOn (I := 𝒜.equivSheaf hu v) hχ₀
  obtain ⟨O, f, hO, hf, hfS⟩ := (h.extendsFromPast hu hv).exists_section hC hL (hst.separatedByPast hu v) hS hA hO₀ hf₀
  exact ⟨O, fun x => f x, hO, hf, fun s hs => (hfS s hs).mono fun z hz hzO hz' => hz.trans (he ⟨z, hz'⟩)⟩

/-- **The past domain of dependence**, by time reversal. -/
theorem DeterminedByPast.exists_equiv_pastDomain [LocallyCompactSpace M] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe)
    (h : 𝒜.DeterminedByPast C.dual u) (hst : 𝒜.StabiliserDeterminedByPast C.dual u) (hu : E.IsSolution u) (hv : E.IsSolution v)
    (hS : IsClosed S) (hA : C.dual.NotReachedAgain S) {O₀ : Opens M} (hO₀ : S ⊆ O₀) {χ₀ : O₀ → G}
    (hχ₀ : 𝒜.IsEquiv O₀ χ₀ (fun x => u x) (fun x => v x)) :
    ∃ (O : Opens M) (χ : O → G), C.pastDomain ⊤ S ⊆ O ∧ 𝒜.IsEquiv O χ (fun x => u x) (fun x => v x) ∧
      ∀ s ∈ S, ∀ᶠ z in 𝓝 s, ∀ (hz : z ∈ O) (hz' : z ∈ O₀), χ ⟨z, hz⟩ = χ₀ ⟨z, hz'⟩ :=
  h.exists_equiv (C := C.dual) (Causality.dual_causallyArcConnectedOn.2 hC) hL.dual hst hu hv hS hA hO₀ hχ₀

/-- **With a Cauchy surface, two solutions which are equivalent near `S` are equivalent on `M`**, by an equivalence which is the given one near `S`. -/
theorem DeterminedByPast.exists_equiv_of_isCauchySurface [LocallyCompactSpace M] (hC : C.CausallyArcConnected) (hL : C.SmallClosedLe)
    (hcaus : C.IsCausal) (hSc : C.IsCauchySurface S) (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S))
    (h : 𝒜.DeterminedByPast C u) (h' : 𝒜.DeterminedByPast C.dual u) (hst : 𝒜.StabiliserDeterminedByPast C u)
    (hst' : 𝒜.StabiliserDeterminedByPast C.dual u) (hu : E.IsSolution u) (hv : E.IsSolution v) {O₀ : Opens M} (hO₀ : S ⊆ O₀)
    {χ₀ : O₀ → G} (hχ₀ : 𝒜.IsEquiv O₀ χ₀ (fun x => u x) (fun x => v x)) :
    ∃ χ : (⊤ : Opens M) → G, 𝒜.IsEquiv ⊤ χ (fun x => u x) (fun x => v x) ∧
      ∀ s ∈ S, ∀ᶠ z in 𝓝 s, ∀ hz' : z ∈ O₀, χ ⟨z, trivial⟩ = χ₀ ⟨z, hz'⟩ := by
  obtain ⟨f₀, hf₀, he⟩ := Equation.exists_isSectionOn (I := 𝒜.equivSheaf hu v) hχ₀
  obtain ⟨f, hf, hfS⟩ := hSc.exists_section hC hL hcaus hJp hJm (h.extendsFromPast hu hv) (h'.extendsFromPast hu hv)
    (hst.separatedByPast hu v) (hst'.separatedByPast hu v) hO₀ hf₀
  exact ⟨fun x => f x, hf, fun s hs => (hfS s hs).mono fun z hz hz' => hz.trans (he ⟨z, hz'⟩)⟩

/-- **The extension is unique**, on `D⁺(S)`. Only the hypothesis on the stabilisers is used. -/
theorem StabiliserDeterminedByPast.eventuallyEq (hC : C.CausallyArcConnected) (hst : 𝒜.StabiliserDeterminedByPast C u)
    (hu : E.IsSolution u) (hS : IsClosed S) {O O' : Opens M} {χ : O → G} {χ' : O' → G}
    (hχ : 𝒜.IsEquiv O χ (fun x => u x) (fun x => v x)) (hχ' : 𝒜.IsEquiv O' χ' (fun x => u x) (fun x => v x))
    (hSO : S ⊆ O) (hSO' : S ⊆ O') (heq : ∀ s ∈ S, ∀ᶠ z in 𝓝 s, ∀ (hz : z ∈ O) (hz' : z ∈ O'), χ ⟨z, hz⟩ = χ' ⟨z, hz'⟩)
    (hO : C.futureDomain ⊤ S ⊆ O) (hO' : C.futureDomain ⊤ S ⊆ O') {p : M} (hp : p ∈ C.futureDomain ⊤ S) :
    ∀ᶠ z in 𝓝 p, ∀ (hz : z ∈ O) (hz' : z ∈ O'), χ ⟨z, hz⟩ = χ' ⟨z, hz'⟩ := by
  obtain ⟨f, hf, he⟩ := Equation.exists_isSectionOn (I := 𝒜.equivSheaf hu v) hχ
  obtain ⟨f', hf', he'⟩ := Equation.exists_isSectionOn (I := 𝒜.equivSheaf hu v) hχ'
  have h1 := (hst.separatedByPast hu v).eventuallyEq_of_mem_controlled hC (hS := hS) hf hf' (fun s hs => by
    filter_upwards [heq s hs, O.isOpen.mem_nhds (hSO hs), O'.isOpen.mem_nhds (hSO' hs)] with z hz hzO hzO'
    rw [he ⟨z, hzO⟩, he' ⟨z, hzO'⟩, hz hzO hzO']) ⟨hp, fun y hy => hO (Causality.mem_futureDomain_of_le hC hS hp hy)⟩
    ⟨hp, fun y hy => hO' (Causality.mem_futureDomain_of_le hC hS hp hy)⟩
  exact h1.mono fun z hz hzO hzO' => by rw [← he ⟨z, hzO⟩, ← he' ⟨z, hzO'⟩, hz]

omit [T2Space M] [SecondCountableTopology M] in
/-- Without stabilisers, two equivalences are equal where both are defined. -/
theorem IsEquiv.eq_of_free (hfree : ∀ (U : Opens M) (χ : U → G), 𝒜.IsEquiv U χ (fun x => u x) (fun x => u x) → χ = 1) (hu : E.IsSolution u)
    {O O' : Opens M} {f f' : M → G} (hf : (𝒜.equivSheaf hu v).IsSectionOn O f) (hf' : (𝒜.equivSheaf hu v).IsSectionOn O' f') {z : M}
    (hz : z ∈ O) (hz' : z ∈ O') : f z = f' z := by
  have huU := hu.restrict (O ⊓ O')
  have hg := hf.mono (inf_le_left : O ⊓ O' ≤ O)
  have hk := hf'.mono (inf_le_right : O ⊓ O' ≤ O')
  have h1 := hfree (O ⊓ O') ((fun x : ↥(O ⊓ O') => f' x)⁻¹ * fun x : ↥(O ⊓ O') => f x) ⟨𝒜.mul_mem (𝒜.inv_mem hk.1) hg.1, by
    rw [𝒜.act_mul (𝒜.inv_mem hk.1) hg.1 huU, hg.2, ← hk.2, ← 𝒜.act_mul (𝒜.inv_mem hk.1) hk.1 huU, inv_mul_cancel, 𝒜.act_one huU]⟩
  exact (inv_mul_eq_one.1 (congrFun h1 ⟨z, hz, hz'⟩)).symm

/-- **A free action**: neither « not reached again », nor `≤` locally closed, nor locally compact. -/
theorem DeterminedByPast.exists_equiv_of_free (hC : C.CausallyArcConnected)
    (h : 𝒜.DeterminedByPast C u) (hfree : ∀ (U : Opens M) (χ : U → G), 𝒜.IsEquiv U χ (fun x => u x) (fun x => u x) → χ = 1)
    (hu : E.IsSolution u) (hv : E.IsSolution v) (hS : IsClosed S) {O₀ : Opens M} (hO₀ : S ⊆ O₀) {χ₀ : O₀ → G}
    (hχ₀ : 𝒜.IsEquiv O₀ χ₀ (fun x => u x) (fun x => v x)) :
    ∃ (O : Opens M) (χ : O → G), C.futureDomain ⊤ S ⊆ O ∧ 𝒜.IsEquiv O χ (fun x => u x) (fun x => v x) ∧
      ∀ z (hz : z ∈ O) (hz' : z ∈ O₀), χ ⟨z, hz⟩ = χ₀ ⟨z, hz'⟩ := by
  set I := 𝒜.equivSheaf hu v with hI
  obtain ⟨f₀, hf₀, he⟩ := Equation.exists_isSectionOn (I := I) hχ₀
  have heq := fun {O O' : Opens M} {f f' : M → G} (h1 : I.IsSectionOn O f) (h2 : I.IsSectionOn O' f') {z : M} (hz : z ∈ O) (hz' : z ∈ O') =>
    IsEquiv.eq_of_free hfree hu h1 h2 hz hz'
  -- the points near which there is an equivalence, and the only one there
  set T : Opens M := ⟨{p | ∃ (O : Opens M) (f : M → G), p ∈ O ∧ I.IsSectionOn O f},
    isOpen_iff_mem_nhds.2 fun p ⟨O, f, hp, hf⟩ => mem_of_superset (O.isOpen.mem_nhds hp) fun q hq => ⟨O, f, hq, hf⟩⟩ with hT
  have hT' : ∀ p ∈ T, ∃ (O : Opens M) (f : M → G), p ∈ O ∧ I.IsSectionOn O f := fun p hp => hp
  choose! O f hpO hf using hT'
  have hF : I.IsSectionOn T fun p => f p p := Equation.isSectionOn_of_forall fun p hp =>
    ⟨O p, f p, hpO p hp, hf p hp, by
      filter_upwards [(O p).isOpen.mem_nhds (hpO p hp), T.isOpen.mem_nhds hp] with q hq hqT
      exact heq (hf q hqT) (hf p hp) (hpO q hqT) hq⟩
  refine ⟨T, fun x => f x x, fun p hp => ?_, hF, fun z hz hz' => (heq (hf z hz) hf₀ (hpO z hz) hz').trans (he ⟨z, hz'⟩)⟩
  by_contra hbad
  obtain ⟨w, hwB, hwp, hmin⟩ := Causality.exists_first_of_mem_futureDomain hC (V := Causality.offClosed hS) (S := S) (fun _ h => h)
    (B := (T : Set M)ᶜ) T.isOpen.isClosed_compl (fun w hw hwS => hw ⟨O₀, f₀, hO₀ hwS, hf₀⟩) hp hbad
  obtain ⟨U, hwU, hUS, hU⟩ := h.extendsFromPast hu hv w _ ((Causality.offClosed hS).isOpen.mem_nhds (C.le_mem_left hwp))
  obtain ⟨N, hwN, -, g, hg, -⟩ := hU T (fun y hy hne => by
    by_contra hy'
    exact hne (hmin y hy' (C.le_mono hUS hy))) _ hF
  obtain ⟨g', hg', -⟩ := Equation.exists_isSectionOn hg
  exact hwB ⟨N, g', hwN, hg'⟩

/-- **`thm:determination` is the case of the trivial group**, for a solution `u`. -/
theorem determination_of_trivial (hC : C.CausallyArcConnected) (hd : C.DeterminedByPast E u)
    (hu : E.IsSolution u) (hv : E.IsSolution v) (hS : IsClosed S) (huv : ∀ x ∈ S, v =ᶠ[𝓝 x] u) {p : M} (hp : p ∈ C.futureDomain ⊤ S) :
    v =ᶠ[𝓝 p] u := by
  obtain ⟨O, χ, hO, hχ, -⟩ := (trivialAction_determinedByPast_iff.{u, v, 0}.2 hd).exists_equiv_of_free hC (fun _ _ _ => rfl) hu hv hS
    (O₀ := ⟨interior {z | v z = u z}, isOpen_interior⟩) (fun s hs => mem_interior_iff_mem_nhds.2 (huv s hs)) (χ₀ := fun _ => PUnit.unit)
    ⟨trivial, funext fun x => (show v x = u x from (interior_subset x.2 : (x : M) ∈ {z | v z = u z})).symm⟩
  filter_upwards [O.isOpen.mem_nhds (hO hp)] with z hz using (congrFun hχ.2 ⟨z, hz⟩).symm

end Theorem

end GaugeAction

end Causal
