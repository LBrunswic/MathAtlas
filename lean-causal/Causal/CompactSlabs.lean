import Causal.ErsSecondCountable
import Causal.GluedPgcd
import Causal.Ladder.Rules
import Causal.CompactSlabsBase

/-!
# The slabs under a Cauchy surface are compact

Programme target `T-abs-compact-slabs` (`programme/roadmap.toml`; layer 1, ETT-layer imports only,
no model, no metric). **No label is marked.** Cited, unmarked: O'Neill Ch. 14 (Lemma 14.40 ff.),
the classical form. Sbierski (arXiv 1309.7591, proof of Lemma 3.11) and Eperon–Reall–Sbierski
(arXiv 1802.03020, proof of Thm 4.64, Step 3, used again for Thm 4.82) take this compactness from
global hyperbolicity, without a reference at that place.

> By the global hyperbolicity of U1 we know that J − (q0 , U1 ) ∩ J + (S, U1 ) is compact
> (ERS, proof of Theorem 4.64, Step 3, `references/sbierski/text/eperon2018predictability.txt:1667`)

## What is proved

* `Causality.compactSlabs_of_isCauchySurface`: `C.CompactSlabs ⊤ S` (`Causal.ErsUniqueness`),
  that is `J⁻(q) ∩ J⁺(S)` and `J⁺(q) ∩ J⁻(S)` compact for every `q`, for a Cauchy surface `S` of a
  globally hyperbolic, causally arc-connected causality with push-up and chronal neighbours, on a
  Hausdorff, second countable space.
* `Causality.isClosed_Jplus_of_isCauchySurface`, `…Jminus…`: `J^±(S)` are closed, without a causal
  flow; both in `isClosed_Jplus_and_Jminus_of_isCauchySurface`.
* `Causality.compactSlabs_of_isCauchySurfaceOn`: the form on an open set `W`, every hypothesis read
  on `W`; `…_of_ladder` with the ladder properties of `M`;
  `closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn`: `J^±_W(S)` closed in `W`.
* `Causality.compactSlabs_of_isCauchySurface_of_isClosed`: the form without chronal neighbours,
  `J^±(S)` closed and `C` causally open being given.

## The proof

`J⁺(S)` is closed: see `isClosed_Jplus_of_isCauchySurface`. The flat layer took this from a
chronal causal flow; `IsCauchySurface.sigma_separe_of_nonemptyChronalCones`
(`Causal.CauchySeparation`) has it without a flow, for a causality with no past endpoint
(`NoPastEndpoint`, not a consequence of the hypotheses here: a one-point space with `≪` total) and
without global hyperbolicity or tarentin. Neither statement contains the other.

Then `J⁻(q) ∩ S` is compact by the Zorn argument on time graphs of
`Causal.CompactSlabsBase`, and finitely many diamonds `J(a, q)` cover the
slab. The time function is Levin's, `S` is acausal by
`IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable`, `J^±` of open sets are open by push-up and
chronal neighbours, `M` is locally compact by the diamonds. The past forms are the future ones for
`C.dual` (kb/0002). The form on `W` is the theorem for the space `↥W`, with the causality
`(C.restrict W).toSubtype` (kb/0325).

## Hypothesis checklist

| the target's title | here |
|---|---|
| Hausdorff, second countable | ✓ carried (`M`; on `W`, still asked of `M`) |
| globally hyperbolic | ✓ carried |
| tarentin | ⚠ weakened: not asked, chronal neighbours give it (`ChronalNeighbours.tarentin`) |
| causally arc-connected | ✓ carried |
| push-up | ✓ carried; ⚠ weakened for `J^±(S)` closed, which does not use it |
| chronal neighbours | ✓ carried; ⚠ weakened for `J⁺(S)` closed: `I⁺(p) ≠ ∅` for every `p` (`J⁻(S)`: `I⁻(p) ≠ ∅`), with tarentin |
| `S` a Cauchy surface (`def:cauchy_surface`, DEC-14) | ✓ carried; acausality is derived |
| the form on an open `W` | ✓ all hypotheses on `W`; `S ⊆ W` is not asked |

## SCOPE (disclosed)

* **Global hyperbolicity is a hypothesis**, as in both papers, whose developments are globally
  hyperbolic by definition. Under the other hypotheses a Cauchy surface gives neither it nor the
  compact slabs: chronological Minkowski space `ℝ^{1,n}`, `n ≥ 1`, satisfies them, has the Cauchy
  surface `{t = 0}` and is not globally hyperbolic (`chronoMinkowski_counterexample`,
  `chronoMinkowski_robust`, `CausalScaffold.GerochCauchy`; `chronoMinkowski_chronalNeighbours`,
  `chronoMinkowski_not_compactSlabs`, `CausalScaffold.CompactSlabsCounterexample`). Its slab
  `J⁻(1, 0) ∩ J⁺({t = 0})` is not closed: it contains `(0, s e)` for `‖e‖ = 1` and `0 < s < 1`, and not `(0, e)`. Sufficient
  conditions without global hyperbolicity: `globallyHyperbolic_of_isCauchySurface_of_isOpen`
  (`CausalScaffold.GerochEquiv`).
* `lean-gx` has the two slabs at `W = ⊤`: `GX.CauchySlabs.isCompact_slabs_of_pushUp`
  (`GX/Lorentz/CauchySlabs.lean`), which asks a time function, local compactness, `Z^± = M`,
  non-empty chronal cones, tarentin and `NoPastEndpoint`; and
  `GX.CauchySlabsLevin.causalInputs_of_levin` (`GX/Lorentz/CauchySlabsLevin.lean`), which asks
  neither the time function nor local compactness nor the cones. Here tarentin is derived and
  `NoPastEndpoint` is not asked.
* Whether each of the other hypotheses is necessary is not examined.
* `ChronalNeighboursOn` is new: `ChronalNeighbours` read on an open set (`chronalNeighboursOn_top`).
* Non-vacuity: the timelike line here (`timelikeLine_compactSlabs_zero`); Minkowski space, a slab of
  it and the flat spacetimes in `Causal.Model.CompactSlabs`. No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C : Causality M} {W : Opens M} {S : Set M}

/-! ## 1. Compact slabs and time reversal -/

/-- Time reversal exchanges the two slabs. -/
theorem dual_compactSlabs : C.dual.CompactSlabs W S ↔ C.CompactSlabs W S :=
  ⟨fun h q => ⟨(h q).2, (h q).1⟩, fun h q => ⟨(h q).2, (h q).1⟩⟩

/-! ## 2. `J^±(S)` are closed -/

/-- **`J⁺(S)` is closed for a Cauchy surface `S`** of a tarentin globally hyperbolic, causally
arc-connected spacetime (Hausdorff, second countable) in which every point has a non-empty
chronological future. No causal flow and no push-up.

Let `p ∉ J⁺(S)` and `p ≪ r`, along a chronal curve `c`. An inextensible causal curve through `c`
meets `S` at some `z`, and `z ≰ p`. As `J⁺(z)` is closed, `z ≰ c t` for some small `t > 0`; both
lie on one causal curve, so `c t ≤ z`. Then `c t ∉ J⁺(S)`: `s ≤ c t ≤ z` with `s ∈ S` gives
`s = z` (`S` acausal), and `z ≤ c t`. So `I⁻(c t)` is a neighbourhood of `p` missing `J⁺(S)`. -/
theorem isClosed_Jplus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hI : ∀ p : M, (C.Iplus ⊤ {p}).Nonempty) (hS : C.IsCauchySurface S) :
    IsClosed (C.Jplus ⊤ S) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  by_contra hpJ
  obtain ⟨r, hr⟩ := hI p
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl p r).2.1 (Precausality.mem_Iplus_singleton.1 hr)
  obtain ⟨I, c', hc', hsub⟩ :=
    curvesExtendOn_of_t1_secondCountable C ⊤ c 0 1 zero_le_one hc.causalCurveOn
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, hzS⟩, -⟩ := hS I c' hc'
  -- `c t ∉ J⁺(z)` for some `t ∈ ]0, 1]`
  have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_lt hc
  have hzp : c 0 ∈ (C.Jplus ⊤ {c' u})ᶜ := fun h =>
    hpJ ⟨c' u, hzS, hc0 ▸ Precausality.mem_Jplus_singleton.1 h⟩
  have hev : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), c t ∈ (C.Jplus ⊤ {c' u})ᶜ :=
    (hcont 0 ⟨le_rfl, zero_le_one⟩).eventually
      ((hG.isClosed_Jplus_singleton hT _).isOpen_compl.mem_nhds hzp)
  have hev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.2
      (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self))
  obtain ⟨t, htz, ht⟩ := ((hev.filter_mono hle).and hev').exists
  have hzt : ¬ C.le ⊤ (c' u) (c t) := fun h => htz (Precausality.mem_Jplus_singleton.2 h)
  -- on the inextensible curve, `c t ≤ z`
  have htle : C.le ⊤ (c t) (c' u) := by
    obtain ⟨v, hv, hvt⟩ := hsub (mem_image_of_mem c (Ioc_subset_Icc_self ht))
    rw [← hvt] at hzt ⊢
    rcases le_total v u with h | h
    · exact hc'.1.le_of_le hv hu h
    · exact absurd (hc'.1.le_of_le hu hv h) hzt
  have hpt : C.lt ⊤ p (c t) := hc0 ▸ hc.lt_of_lt le_rfl ht.1 ht.2
  obtain ⟨q, hq, s, hsS, hsq⟩ := mem_closure_iff_nhds.1 hp _
    ((isOpen_Iminus (C := C) (U := ⊤) (A := {c t})).mem_nhds (Precausality.mem_Iminus_singleton.2 hpt))
  have hst : C.le ⊤ s (c t) :=
    C.le_trans hsq (C.le_of_lt (Precausality.mem_Iminus_singleton.1 hq))
  have hsz : s = c' u :=
    IsCauchySurfaceOn.eq_of_le_of_t1_secondCountable hS hC hsS hzS (C.le_trans hst htle)
  exact hzt (hsz ▸ hst)

/-- **`J⁻(S)` is closed**, the past form (`C.dual`, kb/0002). -/
theorem isClosed_Jminus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hI : ∀ p : M, (C.Iminus ⊤ {p}).Nonempty) (hS : C.IsCauchySurface S) :
    IsClosed (C.Jminus ⊤ S) :=
  isClosed_Jplus_of_isCauchySurface (C := C.dual) (dual_globallyHyperbolic.2 hG)
    (dual_tarentin.2 hT) (dual_causallyArcConnectedOn.2 hC) hI (dual_isCauchySurfaceOn.2 hS)

/-! ## 3. The slabs are compact -/

/-- **The slabs are compact, `J^±(S)` closed being given**: a tarentin globally hyperbolic,
causally arc-connected, causally open spacetime (Hausdorff, second countable), `S` a Cauchy surface
with `J^±(S)` closed. No chronal neighbours: the form for spacetimes whose chronological pasts may
be empty. The time function is Levin's (`GloballyHyperbolic.hasTimeFunction`), acausality is
`IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable`. -/
theorem compactSlabs_of_isCauchySurface_of_isClosed [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hO : C.CausallyOpen) (hS : C.IsCauchySurface S) (hSp : IsClosed (C.Jplus ⊤ S))
    (hSm : IsClosed (C.Jminus ⊤ S)) : C.CompactSlabs ⊤ S := by
  haveI := locallyCompactSpace_of_globallyHyperbolic hT hG
  obtain ⟨τ, hτc, hτ⟩ : C.HasTimeFunction := by causal_ladder
  have hac : C.IsAcausal S := IsCauchySurfaceOn.isAcausalOn_of_t1_secondCountable hS hC
  intro q
  constructor
  · rw [inter_comm]
    exact CBG.isCompact_Jplus_inter_Jminus_of_isCompact hT hG hSp
      (GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface hT hG hC hτc hτ
        (fun V hV => hO.2 ⊤ ⟨V, hV⟩ le_top) hS hac hSp hSm q)
  · rw [inter_comm]
    exact CBG.isCompact_Jminus_inter_Jplus_of_isCompact hT hG hSm
      (GloballyHyperbolic.isCompact_Jplus_inter_of_isCauchySurface hT hG hC hτc hτ
        (fun V hV => hO.1 ⊤ ⟨V, hV⟩ le_top) hS hac hSp hSm q)

/-- **Slabs under a Cauchy surface are compact** (target `T-abs-compact-slabs`): in a globally
hyperbolic, causally arc-connected causality with push-up and chronal neighbours, on a Hausdorff,
second countable space, a Cauchy surface `S` has `J⁻(q) ∩ J⁺(S)` and `J⁺(q) ∩ J⁻(S)` compact for
every `q`. The tarentin property is not a hypothesis: chronal neighbours give it
(`ChronalNeighbours.tarentin`). -/
theorem compactSlabs_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurface S) : C.CompactSlabs ⊤ S := by
  have hT : C.Tarentin := by causal_ladder
  have hO : C.CausallyOpen := by causal_ladder
  exact compactSlabs_of_isCauchySurface_of_isClosed hG hT hC hO hS
    (isClosed_Jplus_of_isCauchySurface hG hT hC hN.Iplus_nonempty hS)
    (isClosed_Jminus_of_isCauchySurface hG hT hC hN.Iminus_nonempty hS)

/-- **`J^±(S)` are closed**, under the hypotheses of `compactSlabs_of_isCauchySurface`, push-up
excepted. -/
theorem isClosed_Jplus_and_Jminus_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hC : C.CausallyArcConnected) (hN : C.ChronalNeighbours)
    (hS : C.IsCauchySurface S) : IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) :=
  ⟨isClosed_Jplus_of_isCauchySurface hG hN.tarentin hC hN.Iplus_nonempty hS,
    isClosed_Jminus_of_isCauchySurface hG hN.tarentin hC hN.Iminus_nonempty hS⟩

/-! ## 4. The form on an open set `W` -/

/-- **Chronal neighbours in every open subset of `W`**: `ChronalNeighbours` for the open set `W`
seen as a spacetime (kb/0001). -/
def ChronalNeighboursOn (C : Causality M) (W : Opens M) : Prop :=
  ∀ V : Opens M, V ≤ W → ∀ v ∈ V, (∃ p ∈ V, C.lt V p v) ∧ ∃ p ∈ V, C.lt V v p

theorem chronalNeighboursOn_top : C.ChronalNeighboursOn ⊤ ↔ C.ChronalNeighbours :=
  ⟨fun h => ⟨fun V v hv => (h V le_top v hv).1, fun V v hv => (h V le_top v hv).2⟩,
    fun h V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩⟩

theorem ChronalNeighbours.chronalNeighboursOn (h : C.ChronalNeighbours) (W : Opens M) :
    C.ChronalNeighboursOn W := fun V _ v hv => ⟨h.1 V v hv, h.2 V v hv⟩

section Subtype

private theorem toSubtype_le_top {x y : W} : ((C.restrict W).toSubtype).le ⊤ x y ↔ C.le W x y := by
  show C.le (imageOpens (⊤ : Opens W)) x y ↔ _
  rw [imageOpens_top]

/-- A curve of `imageOpens V` is a curve of `V` in the space `↥W`. -/
private theorem exists_curveOn_toSubtype {r : Opens M → M → M → Prop} {V : Opens W} {p q : W}
    (h : ∃ c : ℝ → M, CurveOn r (imageOpens V) c 0 1 ∧ c 0 = p ∧ c 1 = q) :
    ∃ c : ℝ → W, CurveOn (fun (N : Opens W) (x y : W) => r (imageOpens N) x y) V c 0 1 ∧
      c 0 = p ∧ c 1 = q := by
  classical
  obtain ⟨c, hc, hc0, hc1⟩ := h
  have hcW : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ W := fun t ht => imageOpens_le _ (hc.mem t ht)
  let d : ℝ → W := fun t => if h : c t ∈ W then ⟨c t, h⟩ else p
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, (d t : M) = c t := fun t ht => by
    simp only [d, dif_pos (hcW t ht)]
  refine ⟨d, ⟨fun t ht => ?_, fun t ht N hN htN => ?_⟩, Subtype.ext ?_, Subtype.ext ?_⟩
  · exact val_mem_imageOpens.1 (by rw [hd t ht]; exact hc.mem t ht)
  · obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht (imageOpens N) (imageOpens_mono hN)
      (by rw [← hd t ht]; exact val_mem_imageOpens.2 htN)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    show r (imageOpens N) (d s) (d s')
    rw [hd s hs, hd s' hs']
    exact hrel s hs s' hs' h1 h2 h3
  · rw [hd 0 ⟨le_rfl, zero_le_one⟩, hc0]
  · rw [hd 1 ⟨zero_le_one, le_rfl⟩, hc1]

/-- Causal arc-connectedness of `W` is that of the space `↥W` (the direction used). -/
theorem CausallyArcConnectedOn.toSubtype (h : C.CausallyArcConnectedOn W) :
    ((C.restrict W).toSubtype).CausallyArcConnected :=
  causallyArcConnectedOn_iff.2 fun V _ p q =>
    ⟨fun hpq => exists_curveOn_toSubtype ((h (imageOpens V) (imageOpens_le V) p q).1.1 hpq),
      fun hpq => exists_curveOn_toSubtype ((h (imageOpens V) (imageOpens_le V) p q).2.1 hpq)⟩

/-- Push-up in `W` is push-up of the space `↥W` (the direction used). -/
theorem PushUpOn.toSubtype (h : C.PushUpOn W) : ((C.restrict W).toSubtype).PushUp :=
  pushUp_iff.2 fun V x y z =>
    h (imageOpens V) (imageOpens_le V) (x := x) (y := y) (z := z)

/-- Chronal neighbours in the open subsets of `W` are those of the space `↥W` (the direction
used). -/
theorem ChronalNeighboursOn.toSubtype (h : C.ChronalNeighboursOn W) : ((C.restrict W).toSubtype).ChronalNeighbours := by
  refine ⟨fun V v hv => ?_, fun V v hv => ?_⟩
  · obtain ⟨p, ⟨p', hp', rfl⟩, hpv⟩ :=
      (h (imageOpens V) (imageOpens_le V) v (val_mem_imageOpens.2 hv)).1
    exact ⟨p', hp', hpv⟩
  · obtain ⟨p, ⟨p', hp', rfl⟩, hpv⟩ :=
      (h (imageOpens V) (imageOpens_le V) v (val_mem_imageOpens.2 hv)).2
    exact ⟨p', hp', hpv⟩

/-- A Cauchy surface of `W` traces a Cauchy surface of the space `↥W`; `S ⊆ W` is not asked. -/
theorem IsCauchySurfaceOn.toSubtype (h : C.IsCauchySurfaceOn W S) :
    ((C.restrict W).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
  have h' : C.IsCauchySurfaceOn W (S ∩ W) := h.of_inter_eq (by rw [inter_assoc, inter_self])
  have key := IsEMorphismOn.isCauchySurfaceOn_image_iff (isEMorphism_val_restrict C W)
    Subtype.val_injective.injOn (V := ⊤) le_rfl (U := W)
    (by rw [Opens.coe_top, image_univ, Subtype.range_coe]) (subset_univ (Subtype.val ⁻¹' S))
  rw [image_preimage_eq_inter_range, Subtype.range_coe] at key
  exact key.2 h'

private theorem preimage_Jplus :
    Subtype.val ⁻¹' C.Jplus W S = ((C.restrict W).toSubtype).Jplus ⊤ (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨⟨s, C.le_mem_left hsx⟩, hs, toSubtype_le_top.2 hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, toSubtype_le_top.1 hsx⟩

private theorem preimage_Jminus :
    Subtype.val ⁻¹' C.Jminus W S = ((C.restrict W).toSubtype).Jminus ⊤ (Subtype.val ⁻¹' S) := by
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    exact ⟨⟨s, C.le_mem_right hsx⟩, hs, toSubtype_le_top.2 hsx⟩
  · rintro ⟨s, hs, hsx⟩
    exact ⟨s, hs, toSubtype_le_top.1 hsx⟩

private theorem isCompact_of_preimage {K : Set M} (hK : K ⊆ W)
    (h : IsCompact (Subtype.val ⁻¹' K : Set W)) : IsCompact K :=
  (IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hK)).1 h

/-- Compact slabs of the space `↥W` are compact slabs of `W`. -/
theorem compactSlabs_of_toSubtype (h : ((C.restrict W).toSubtype).CompactSlabs ⊤ (Subtype.val ⁻¹' S)) :
    C.CompactSlabs W S := by
  intro q
  by_cases hq : q ∈ W
  · have hsing : (Subtype.val ⁻¹' {q} : Set W) = {⟨q, hq⟩} := by
      ext x; simp [Subtype.ext_iff]
    have h1 := h ⟨q, hq⟩
    rw [← hsing, ← preimage_Jminus, ← preimage_Jplus, ← preimage_Jplus, ← preimage_Jminus,
      ← preimage_inter, ← preimage_inter] at h1
    exact ⟨isCompact_of_preimage (fun x ⟨⟨_, _, hx⟩, _⟩ => C.le_mem_left hx) h1.1,
      isCompact_of_preimage (fun x ⟨⟨_, _, hx⟩, _⟩ => C.le_mem_right hx) h1.2⟩
  · have hm : C.Jminus W {q} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hq (C.le_mem_right (Precausality.mem_Jminus_singleton.1 hx))
    have hp : C.Jplus W {q} = ∅ := eq_empty_of_forall_notMem fun x hx =>
      hq (C.le_mem_left (Precausality.mem_Jplus_singleton.1 hx))
    rw [hm, hp, empty_inter, empty_inter]
    exact ⟨isCompact_empty, isCompact_empty⟩

end Subtype

/-- **Slabs under a Cauchy surface of an open set `W` are compact**: every hypothesis is read on
`W` alone. `S ⊆ W` is not asked. `W = ⊤` is `compactSlabs_of_isCauchySurface`, applied here to the
space `↥W`. -/
theorem compactSlabs_of_isCauchySurfaceOn [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W)
    (hN : C.ChronalNeighboursOn W) (hS : C.IsCauchySurfaceOn W S) : C.CompactSlabs W S :=
  compactSlabs_of_toSubtype (compactSlabs_of_isCauchySurface (globallyHyperbolic_toSubtype hG)
    hC.toSubtype hP.toSubtype hN.toSubtype hS.toSubtype)

/-- **The form on `W` from the ladder properties of `M`**: only global hyperbolicity and the Cauchy
surface are read on `W`; the other properties pass to open sets. -/
theorem compactSlabs_of_isCauchySurfaceOn_of_ladder [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hN : C.ChronalNeighbours) (hS : C.IsCauchySurfaceOn W S) : C.CompactSlabs W S :=
  compactSlabs_of_isCauchySurfaceOn hG (CausallyArcConnectedOn.mono hC le_top)
    (fun U _ => pushUp_iff.1 hP U) (hN.chronalNeighboursOn W) hS

/-- **`J^±_W(S)` are closed in `W`**, for a Cauchy surface `S` of `W`; push-up is not used. -/
theorem closure_Jplus_Jminus_inter_subset_of_isCauchySurfaceOn [T2Space M]
    [SecondCountableTopology M] (hG : C.GloballyHyperbolicOn W) (hC : C.CausallyArcConnectedOn W)
    (hN : C.ChronalNeighboursOn W) (hS : C.IsCauchySurfaceOn W S) :
    closure (C.Jplus W S) ∩ W ⊆ C.Jplus W S ∧ closure (C.Jminus W S) ∩ W ⊆ C.Jminus W S := by
  obtain ⟨h1, h2⟩ := isClosed_Jplus_and_Jminus_of_isCauchySurface
    (globallyHyperbolic_toSubtype hG) hC.toSubtype hN.toSubtype hS.toSubtype
  rw [← preimage_Jplus] at h1
  rw [← preimage_Jminus] at h2
  have key : ∀ A : Set M, A ⊆ W → IsClosed (Subtype.val ⁻¹' A : Set W) → closure A ∩ W ⊆ A := by
    rintro A hA h x ⟨hx, hxW⟩
    have : (⟨x, hxW⟩ : W) ∈ closure (Subtype.val ⁻¹' A : Set W) := by
      rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hA]
      exact hx
    rwa [h.closure_eq] at this
  exact ⟨key _ (fun x ⟨_, _, hx⟩ => C.le_mem_right hx) h1,
    key _ (fun x ⟨_, _, hx⟩ => C.le_mem_left hx) h2⟩

/-! ## 5. Non-vacuity on the timelike line -/

/-- **Witness** (kb/0011): the hypotheses of `compactSlabs_of_isCauchySurface` hold together on
the timelike line with `S = {0}`, and the theorem applies. Minkowski space of every dimension is in
`Causal.Model.CompactSlabs`. -/
theorem timelikeLine_compactSlabs_zero : timelikeLine.CompactSlabs ⊤ ({0} : Set ℝ) :=
  compactSlabs_of_isCauchySurface timelikeLine_globallyHyperbolic
    timelikeLine_causallyArcConnected timelikeLine_pushUp timelikeLine_chronalNeighbours
    timelikeLine_isCauchySurface_zero

end Causality

end Causal
