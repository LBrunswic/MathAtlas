import Causal.Flat.GerochFlat
import Causal.Flat.CauchyComplete
import Causal.CompactSlabsBase

/-!
# `J⁻(p) ∩ Σ` and `J⁺(p) ∩ Σ` are compact for a Cauchy surface `Σ`, without limit curves

R1's last input for the flat instance of the CBG campaign (design `docs/CBG-DESIGN.md` §5, risk
R1; `Flat/CBG.lean`'s `flat_isCompact_Jminus_inter_of_isCauchySurface` and its past form, which
this module discharges). **No label is marked**: the result is an input of `theo:CBG`
(`ETT.tex:1884`), which the CBG campaign does not mark (`docs/CBG-DESIGN.md:5–6`). Cited, unmarked:
O'Neill 14.40ff, Hawking–Ellis 6.6 (the classical statement, proved there by limit curves).

> Let $M_0$ be a globally hyperbolic singular flat spacetime. Then $M_0$ admits a maximal Cauchy
> extension, and that extension is unique up to isomorphism. (`theo:CBG`, `ETT.tex:1885–1886`)

> Risks: R1 `sigmaCompact` (compactness of J⁺(Σ) ∩ J⁻(p)) (`docs/CBG-DESIGN.md` §5)

## What is proved

* **The general theorem** `Causality.isCompact_Jminus_inter_of_isCauchySurface` (model-free,
  sorry-free; in `Causal.CompactSlabsBase` since T-abs-compact-slabs, with its GH and past forms
  and the lemmas of steps 1 and 2 below): in a T2 locally compact causality, causal (`IsCausal`),
  causally arc-connected,
  with **closed** causal relation, a continuous `τ` strictly increasing along `≤`, and `J⁻(W)` open
  for every open `W`, if `Σ` is an acausal Cauchy surface with `J^±(Σ)` closed then `J⁻(p) ∩ Σ` is
  compact for every `p`. **Compactness of diamonds is not used**; it enters the flat instance only
  through the closedness of `≤` (`GloballyHyperbolic.isClosed_le`) and the time function.
* **Its GH form** `Causality.GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface` and the
  past forms `isCompact_Jplus_inter_of_isCauchySurface` (by `C.dual`, kb/0002).
* **The flat instance** `flat_isCompact_Jminus_inter_cauchy`, `flat_isCompact_Jplus_inter_cauchy`
  (sorry-free), with **exactly** the hypotheses and conclusion of
  `CBG.flat_isCompact_Jminus_inter_of_isCauchySurface` / `…Jplus…` of `Flat/CBG.lean`: the time
  function is the Geroch time (`exists_admissible_measure`, `geroch_i_imp_ii`), openness of `J^∓`
  of open sets is push-up along the chronal causal flow (`flat_hasChronalCausalFlow`,
  `flatCausality_pushUp`), closedness of `J^±(Σ)` is the Cauchy splitting.

## The proof: Zorn on time graphs instead of limit curves

Call `x` **past-noncompact** (`PastNoncompactAt Σ x`) if for every neighbourhood `V` of `x`,
`J⁻(V) ∩ Σ` lies in no compact set. Let `B` be the set of such points.
1. `B` is closed (`pastNoncompactAt_of_mem_closure`), and a future set: `x ∈ B`, `x ≤ w` ⇒ `w ∈ B`
   (`PastNoncompactAt.of_le`; `J⁻(int W)` is an open neighbourhood of `x`).
2. **The step** (`exists_pastNoncompactAt_frontier`): for `y ∈ B` and a compact `N` with
   `y ∈ int N`, some `z ∈ ∂N ∩ J⁻(y) ∩ J⁺(Σ)` is in `B`. Otherwise finitely many neighbourhoods
   `W_z` with `J⁻(W_z) ∩ Σ` bounded cover the compact `Z = ∂N ∩ J⁻(y) ∩ J⁺(Σ)`; the points `ℓ ∈ N`
   above some `z ∈ ∂N ∩ J⁺(Σ) ∖ W` form a compact set (closed relation) missing `y`; off it, every
   `x ∈ Σ ∩ J⁻(ℓ)` outside `N` reaches `ℓ` through a frontier point (`exists_frontier_of_le`, a
   causal curve and connectedness), which lies in `W`: `y ∉ B`. In particular `B ∩ Σ = ∅` (a point
   of `Σ` has no `z ≠ y` in `J⁻(y) ∩ J⁺(Σ)`, `Σ` acausal).
3. **Zorn** (`CurvesExtend.lean`'s time graphs, ordered by inclusion, now constrained to lie in `B`):
   if `p ∈ B`, a maximal time graph `K ⊆ B` exists. It has no least point (the step, then
   `exists_prepend`: the prepended arc lies above a point of `B`). It is **inextensible**: a strict
   extension `c'` either adds a point above a point of `K` (the up-closure lies in `B`, so it is in
   `K` by maximality), or only points below all of `K`; then `c'(inf)` is in `closure K ⊆ B`, the arc
   above it lies in `B`, so `c'(inf) ∈ K` is its least point — excluded.
4. `Σ` is Cauchy, so the inextensible `K` meets `Σ`, inside `B`: contradiction. So `p ∉ B`, and
   `J⁻(p) ∩ Σ` (closed) lies in a compact set.

## Hypothesis checklist

| paper / design | here |
|---|---|
| `M` globally hyperbolic (ETT `def:globally_hyperbolic`, `Causal/Properties.lean:144`) | ✓ carried (flat instance); ⚠ weakened in the general theorem: only causality and closed `≤` |
| `Σ` Cauchy (`def:cauchy_surface`, DEC-14) | ✓ carried; acausality derived in the flat instance (`IsCauchySurface.isAcausal`) |
| limit curves (O'Neill, Hawking–Ellis) | not used: Zorn on time graphs (`CurvesExtend.lean`) |
| statement of `CBG.flat_isCompact_Jminus_inter_of_isCauchySurface` (`Flat/CBG.lean:463`) | ✓ identical hypotheses and conclusion (`flat_isCompact_Jminus_inter_cauchy`); past form likewise |

## SCOPE (disclosed)

* Nothing is left: the module is sorry-free. It does not import `Flat/CBG.lean` (which may import
  it) nor `Flat/Cla/Cover*`. Integration: the two bodies in `Flat/CBG.lean` become
  `flat_isCompact_Jminus_inter_cauchy hGH hS p` and `flat_isCompact_Jplus_inter_cauchy hGH hS p`.
* The general theorem asks `J⁻(W)` open for open `W` (causal openness, past half); the flat
  instance proves it from push-up and the chronal flow (`flat_isOpen_Jminus_of_isOpen`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

/-! ### The flat instance -/

section Flat

open Flat

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [ChartedSpace (Minkowski d) M] [HasGroupoid M (gxGroupoid (isom d) (Minkowski d))]

/-- In a flat spacetime, `J⁻(W)` is open for every open `W`: push the point of `W` up along the
chronal causal flow, then push-up. -/
theorem flat_isOpen_Jminus_of_isOpen {W : Set M} (hW : IsOpen W) :
    IsOpen ((flatCausality d M).Jminus ⊤ W) := by
  obtain ⟨φ, -, hch⟩ := (flat_hasChronalCausalFlow : (flatCausality d M).HasChronalCausalFlow)
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w, hw, hxw⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), φ t w ∈ W := by
    have hc : Continuous fun t : ℝ => φ t w := φ.continuous continuous_id continuous_const
    have := hc.tendsto 0
    rw [φ.map_zero_apply] at this
    exact this (hW.mem_nhds hw)
  obtain ⟨t, htW, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hlt : (flatCausality d M).lt ⊤ w (φ t w) := by
    have := hch.lt w (s := 0) (t := t) ht
    rwa [φ.map_zero_apply] at this
  have hpush := ((flatCausality_pushUp (N := FlatSpacetime.of (d := d) M)) ⊤ (φ t w)).1.2
  have hx : x ∈ (flatCausality d M).Iminus ⊤ {φ t w} :=
    hpush ⟨w, Precausality.mem_Iminus_singleton.2 hlt, hxw⟩
  refine mem_of_superset (Causality.isOpen_Iminus.mem_nhds hx) ?_
  intro y hy
  exact ⟨φ t w, htW, (flatCausality d M).le_of_lt (Precausality.mem_Iminus_singleton.1 hy)⟩

/-- In a flat spacetime, `J⁺(W)` is open for every open `W` (the flow run backwards). -/
theorem flat_isOpen_Jplus_of_isOpen {W : Set M} (hW : IsOpen W) :
    IsOpen ((flatCausality d M).Jplus ⊤ W) := by
  obtain ⟨φ, -, hch⟩ := (flat_hasChronalCausalFlow : (flatCausality d M).HasChronalCausalFlow)
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w, hw, hwx⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), φ t w ∈ W := by
    have hc : Continuous fun t : ℝ => φ t w := φ.continuous continuous_id continuous_const
    have := hc.tendsto 0
    rw [φ.map_zero_apply] at this
    exact this (hW.mem_nhds hw)
  obtain ⟨t, htW, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  have hlt : (flatCausality d M).lt ⊤ (φ t w) w := by
    have := hch.lt w (s := t) (t := 0) ht
    rwa [φ.map_zero_apply] at this
  have hpush := ((flatCausality_pushUp (N := FlatSpacetime.of (d := d) M)) ⊤ (φ t w)).1.1
  have hx : x ∈ (flatCausality d M).Iplus ⊤ {φ t w} :=
    hpush ⟨w, Precausality.mem_Iplus_singleton.2 hlt, hwx⟩
  refine mem_of_superset (Causality.isOpen_Iplus.mem_nhds hx) ?_
  intro y hy
  exact ⟨φ t w, htW, (flatCausality d M).le_of_lt (Precausality.mem_Iplus_singleton.1 hy)⟩

/-- The flat inputs of the general theorem: local compactness, acausality of `Σ`, closedness of
`J^±(Σ)` (Cauchy splitting), and a continuous time function (Geroch time). -/
theorem flat_cbgCompact_inputs (hGH : (flatCausality d M).GloballyHyperbolic) {S : Set M}
    (hS : (flatCausality d M).IsCauchySurface S) :
    (flatCausality d M).IsAcausal S ∧ IsClosed ((flatCausality d M).Jplus ⊤ S) ∧
      IsClosed ((flatCausality d M).Jminus ⊤ S) ∧
      ∃ τ : M → ℝ, Continuous τ ∧ ∀ x y, (flatCausality d M).le ⊤ x y → x ≠ y → τ x < τ y := by
  obtain ⟨φ, hφ, hch⟩ := (flat_hasChronalCausalFlow : (flatCausality d M).HasChronalCausalFlow)
  have hac : (flatCausality d M).IsAcausal S :=
    hS.isAcausal (flatCausality_causallyArcConnected d M) (curvesExtend_of_isCausalFlow hφ)
  obtain ⟨ψ, hψ⟩ := (flat_hasChronalCausalFlow : (flatCausality d M).HasChronalCausalFlow)
    |>.nonempty_isCauchySplitting hGH.1 hS hac
  refine ⟨hac, ?_, ?_, ?_⟩
  · rw [hψ.Jplus_eq hGH.1 hac]
    exact ψ.isClosedMap _ (isClosed_univ.prod isClosed_Ici)
  · rw [hψ.Jminus_eq hGH.1 hac]
    exact ψ.isClosedMap _ (isClosed_univ.prod isClosed_Iic)
  · let N : FlatSpacetime.{0} d := FlatSpacetime.of M
    letI : MeasurableSpace N := borel N
    haveI : BorelSpace N := ⟨rfl⟩
    have hGH' : (flatCausality d N).GloballyHyperbolic := hGH
    obtain ⟨μ, hp, hm⟩ := exists_admissible_measure N hGH'
    obtain ⟨T, hT, hTs⟩ := Causality.geroch_i_imp_ii hp hm flatCausality_tarentin
      (flatCausality_causallyArcConnected d N) (jminus_ne_singleton_of_isCausalFlow hφ)
      (jplus_ne_singleton_of_isCausalFlow hφ) hGH'
    exact ⟨T, hT.1.continuous, hTs⟩

/-- **`J⁻(p) ∩ Σ` is compact in a GH flat spacetime with Cauchy surface `Σ`** — the statement of
`CBG.flat_isCompact_Jminus_inter_of_isCauchySurface` (`Flat/CBG.lean`), proved. -/
theorem flat_isCompact_Jminus_inter_cauchy
    (hGH : (flatCausality d M).GloballyHyperbolic) {S : Set M}
    (hS : (flatCausality d M).IsCauchySurface S) (p : M) :
    IsCompact ((flatCausality d M).Jminus ⊤ {p} ∩ S) := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Minkowski d) M
  obtain ⟨hac, hSp, hSm, τ, hτc, hτ⟩ := flat_cbgCompact_inputs hGH hS
  exact Causality.GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface
    flatCausality_tarentin hGH (flatCausality_causallyArcConnected d M) hτc hτ
    (fun _ hW => flat_isOpen_Jminus_of_isOpen (d := d) hW) hS hac hSp hSm p

/-- **`J⁺(p) ∩ Σ` is compact in a GH flat spacetime with Cauchy surface `Σ`** — the statement of
`CBG.flat_isCompact_Jplus_inter_of_isCauchySurface` (`Flat/CBG.lean`), proved. -/
theorem flat_isCompact_Jplus_inter_cauchy
    (hGH : (flatCausality d M).GloballyHyperbolic) {S : Set M}
    (hS : (flatCausality d M).IsCauchySurface S) (p : M) :
    IsCompact ((flatCausality d M).Jplus ⊤ {p} ∩ S) := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Minkowski d) M
  obtain ⟨hac, hSp, hSm, τ, hτc, hτ⟩ := flat_cbgCompact_inputs hGH hS
  exact Causality.GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface
    flatCausality_tarentin hGH (flatCausality_causallyArcConnected d M) hτc hτ
    (fun _ hW => flat_isOpen_Jplus_of_isOpen (d := d) hW) hS hac hSp hSm p

end Flat

end Causal
