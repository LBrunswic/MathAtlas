import Causal.GerochClosedOnly.Chains
import Causal.Geroch

/-!
# The generalised Geroch theorem holds under local causal closedness alone (DEC-148)

`theo:geroch` — `ETT.tex:1256` (statement l.1256–1267; (iii)⇒(i) l.1301–1306), as ruled: with the
hypothesis DEC-148 adds, local causal closedness, and with no other. **Not marked**: the file is in the strict library
since DEC-384; whether the label is marked in this form is asked in OQ-202. The printed form, without it, is
false (`Causal.not_gerochIIIImpIAsPrinted`, `CausalScaffold.GerochCauchy`).

> Let $M$ be a metrizable, locally compact topological spacetime. Assume moreover that $M$ is
> tarentin, causally arc-connected and locally causally convex, and that $J^\pm(p)\neq \{p\}$ for
> every $p\in M$. If $M$ admits a pair $(\mu_+,\mu_-)$ of measures admissible respectively in the
> future and in the past, then the following are equivalent: (i) $M$ is globally hyperbolic;
> (ii) $M$ admits a Cauchy time function; (iii) $M$ admits a Cauchy hypersurface.

## What is proved

* `geroch_of_locallyClosedLe`: (i) ⇔ (ii) ⇔ (iii) under the paper's hypotheses and local causal
  closedness; `geroch_of_forall_exists_closedOn`, the same with DEC-148 read on one open set `U ∋ p`
  with `≤_U` closed in `U × U`. No causal openness, no chronology, no closedness of `J^±(S)`.
* `IsCauchySurface.globallyHyperbolic_of_locallyClosedLe`: (iii)⇒(i). Tarentin, causally
  arc-connected, strongly causal, `≤` closed near every point; no measure, and no `J^±(p) ≠ {p}`.
* `IsCauchySurface.globallyHyperbolic_of_isClosed`: the same without tarentin, when `J^±(S)` are
  closed. It is the engine of `CausalScaffold.GerochEquiv` without its two openness hypotheses.
* `IsCauchySurface.isClosed_Jplus_of_tarentin`, its dual, and `IsCauchySurface.isClosed_of_tarentin`:
  in a tarentin, causally arc-connected, causal spacetime, `J^±(S)` and `S` are closed for every
  Cauchy surface `S`. No local compactness, no strong causality, no closedness of `≤`.
* `IsCauchySurface.exists_isCompact_Jminus_inter_Jplus`: `J⁻(q) ∩ J⁺(S)` lies in a compact set.
* `geroch_tfae_locallyClosedLe`: (i) ⇔ (ii) ∧ L ⇔ (iii) ∧ L, L not assumed.

## Why openness is not needed

One fact, `GerochClosedOnly.exists_tendsto_of_chain_mem_Jplus`: a strictly decreasing chain in
`J⁺(S)` converges. A curve through the chain meets `S` at one point `w`; a term `z ≤ w` of the chain
is above a point of `S`, which is `w` by acausality, so `z = w`, and this happens at most once: `w`
is below the chain. Then:

1. *`J⁺(S)` is closed.* Let `x` be in its closure. Tarentin gives points `r₀ ≥ r₁ ≥ …` tending to `x`
   with `J⁻(rₖ)` a neighbourhood of `x`, so `rₖ ∈ J⁺(S)`; the chain converges in `J⁺(S)`, to `x`.
2. *`J⁻(q) ∩ J⁺(S)` is bounded.* Otherwise the engine's step gives a strictly decreasing chain without
   limit, of points `z` near which the pasts are unbounded; each is in `J⁺(S)`. The engine
   (`CausalScaffold.GerochEquiv`) then showed that the point where the curve meets `S` is again
   such a point, and used that `J⁻` of an open set is open. The chain alone is a contradiction.

## Hypothesis checklist (`geroch_of_locallyClosedLe`)

| paper hypothesis | here |
|---|---|
| metrizable, locally compact | ✓ carried |
| a topological spacetime: Hausdorff, second countable (`ETT.tex:255`) | ✓ carried (`SecondCountableTopology M`; T2 from metrizability) |
| tarentin, causally arc-connected, `J^±(p) ≠ {p}` | ✓ carried |
| locally causally convex | ⚠ reading: `StronglyCausal` (DEC-7) |
| a pair `(μ₊, μ₋)` | ✓ carried; `BorelSpace M` |
| — | ⚠ strengthened, as ruled (DEC-148): `≤` closed near every point, `LocallyClosedLe` |
| (ii) DEC-15; (iii) DEC-14 | ✓ carried |

## SCOPE (disclosed)

* **Reading of DEC-148.** `LocallyClosedLe` is its literal wording: every point has a neighbourhood
  `W` with the relation of `M` closed in `W × W`. The other reading (one open `U ∋ p` with `≤_U`
  closed in `U × U`) implies it, under strong causality and causal arc-connectedness
  (`locallyClosedLe_of_forall_exists_closedOn`). (i) implies both (`U = M`).
* Local causal closedness cannot be dropped: chronological Minkowski space
  (`Causal.chronoMinkowski`; `Causal.not_gerochIIIImpIAsPrinted`, `CausalScaffold.GerochCauchy`).
* Tarentin is used in (iii)⇒(i) only for the closedness of `J^±(S)`, and there only through the points
  `q` near `x` with `J⁻(q)` a neighbourhood of `x`, and the dual. Without it `J^±(S)` need not be
  closed: the plane with vertical lightlike lines (kb/0393), which is globally hyperbolic. Whether
  (iii)⇒(i) itself can fail without tarentin is not studied.
* The witness, `timelikeLine_geroch_of_locallyClosedLe`, takes strong causality, which its Cauchy
  surface `{0}` also uses, and local causal closedness from global hyperbolicity: it shows that the
  hypotheses hold together, no more.
* `causal_ladder` proves neither the closedness of `J^±(S)` nor (iii)⇒(i): the ladder has no node
  for them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory GerochClosedOnly

universe u

namespace Causality

section LocallyClosed

variable {M : Type*} [TopologicalSpace M] {C : Causality M}

variable (C) in
/-- **`≤` is closed near every point** (DEC-148): every point has a neighbourhood `W` such that a
pair of points of `W` which is a limit of related pairs is related. -/
def LocallyClosedLe : Prop :=
  ∀ p : M, ∃ W ∈ 𝓝 p,
    closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (W ×ˢ W) ⊆ {z : M × M | C.le ⊤ z.1 z.2}

theorem locallyClosedLe_of_isClosed_le (h : IsClosed {z : M × M | C.le ⊤ z.1 z.2}) :
    C.LocallyClosedLe := fun _ => ⟨univ, univ_mem, fun _ hz => h.closure_subset hz.1⟩

/-- (i) implies local causal closedness on a tarentin Hausdorff spacetime (`prop:GH_Jferme`). -/
theorem GloballyHyperbolic.locallyClosedLe [T2Space M] (hT : C.Tarentin)
    (hG : C.GloballyHyperbolic) : C.LocallyClosedLe :=
  locallyClosedLe_of_isClosed_le (hG.isClosed_le hT)

/-- Time reversal. -/
theorem LocallyClosedLe.dual (h : C.LocallyClosedLe) : C.dual.LocallyClosedLe := fun p => by
  obtain ⟨W, hW, hWR⟩ := h p
  refine ⟨W, hW, ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  have h' : Prod.swap ((a, b) : M × M) ∈ closure {z : M × M | C.le ⊤ z.1 z.2} :=
    map_mem_closure continuous_swap hcl fun z hz => hz
  exact hWR ⟨h', hb, ha⟩

/-- The two readings of DEC-148: if every point has an open neighbourhood `U` with `≤_U` closed in
`U × U`, then `≤_M` is closed near every point (strong causality, causal arc-connectedness). -/
theorem locallyClosedLe_of_forall_exists_closedOn (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2}) : C.LocallyClosedLe := by
  intro p
  obtain ⟨U, hpU, hU⟩ := hL p
  obtain ⟨V, hV, hVU, hVc⟩ := hSC p U (U.isOpen.mem_nhds hpU)
  refine ⟨interior V, interior_mem_nhds.2 hV, ?_⟩
  rintro ⟨a, b⟩ ⟨hcl, ha, hb⟩
  have hsub : (interior V ×ˢ interior V) ∩ {z : M × M | C.le ⊤ z.1 z.2} ⊆
      {z : M × M | C.le U z.1 z.2} := by
    rintro ⟨c, d⟩ ⟨⟨hc, hd⟩, hcd⟩
    exact le_of_causallyConvexIn hC hVc hVU (interior_subset hc) (interior_subset hd) hcd
  have hmem : ((a, b) : M × M) ∈ closure {z : M × M | C.le U z.1 z.2} :=
    closure_mono hsub ((isOpen_interior.prod isOpen_interior).inter_closure ⟨⟨ha, hb⟩, hcl⟩)
  exact C.le_mono le_top (hU ⟨hmem, hVU (interior_subset ha), hVU (interior_subset hb)⟩)

/-- The compact form: a compact neighbourhood on which `≤` is closed. -/
theorem LocallyClosedLe.exists_isCompact [LocallyCompactSpace M] (hL : C.LocallyClosedLe) (p : M) :
    ∃ K ∈ 𝓝 p, IsCompact K ∧
      closure {z : M × M | C.le ⊤ z.1 z.2} ∩ (K ×ˢ K) ⊆ {z : M × M | C.le ⊤ z.1 z.2} := by
  obtain ⟨W, hW, hWR⟩ := hL p
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  exact ⟨K, hK, hKc, fun z hz => hWR ⟨hz.1, hKW hz.2.1, hKW hz.2.2⟩⟩

end LocallyClosed

/-! ### `J^±(S)` is closed in a tarentin spacetime -/

section Closed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  {C : Causality M} {S : Set M}

/-- **`J⁺(S)` is closed** for a Cauchy surface `S`, as soon as every point `x` has, in each of its
neighbourhoods, a point `q` with `J⁻(q)` a neighbourhood of `x`. -/
theorem IsCauchySurface.isClosed_Jplus_of_forall_exists_mem_nhds (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hT : ∀ x : M, ∀ U ∈ 𝓝 x, ∃ q ∈ U, C.Jminus ⊤ {q} ∈ 𝓝 x) : IsClosed (C.Jplus ⊤ S) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hxS
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  -- a point `q` with `J⁻(q)` a neighbourhood of `x` is in `J⁺(S)`
  have hmem : ∀ q, C.Jminus ⊤ {q} ∈ 𝓝 x → q ∈ C.Jplus ⊤ S := by
    intro q hq
    obtain ⟨y, hyq, σ, hσ, hσy⟩ := mem_closure_iff_nhds.1 hx _ hq
    exact ⟨σ, hσ, C.le_trans hσy (Precausality.mem_Jminus_singleton.1 hyq)⟩
  have hnext : ∀ (n : ℕ) (a : {q // C.Jminus ⊤ {q} ∈ 𝓝 x}), ∃ b : {q // C.Jminus ⊤ {q} ∈ 𝓝 x},
      b.1 ∈ u n ∧ C.le ⊤ b.1 a.1 ∧ b.1 ≠ a.1 := by
    rintro n ⟨a, ha⟩
    have hax : x ≠ a := fun h => hxS (h ▸ hmem a ha)
    obtain ⟨b, ⟨⟨hbu, hba⟩, hne⟩, hb⟩ :=
      hT x _ (inter_mem (inter_mem (hu.mem n) ha) (isOpen_ne.mem_nhds hax))
    exact ⟨⟨b, hb⟩, hbu, Precausality.mem_Jminus_singleton.1 hba, hne⟩
  choose next hnu hnle hnne using hnext
  obtain ⟨q₀, -, hq₀⟩ := hT x univ univ_mem
  let r : ℕ → {q // C.Jminus ⊤ {q} ∈ 𝓝 x} := fun k => Nat.rec ⟨q₀, hq₀⟩ (fun n a => next n a) k
  have hlim : Tendsto (fun k => (r k).1) atTop (𝓝 x) :=
    (tendsto_add_atTop_iff_nat 1).1 (hu.tendsto fun k => hnu k (r k))
  obtain ⟨y, hy, hlim'⟩ := exists_tendsto_of_chain_mem_Jplus hC hcaus hS (z := fun k => (r k).1)
    (fun k => hnle k (r k)) (fun k => hnne k (r k)) fun k => hmem _ (r k).2
  exact hxS (tendsto_nhds_unique hlim hlim' ▸ hy)

/-- **`J⁺(S)` is closed** for every Cauchy surface `S` of a tarentin, causally arc-connected, causal
spacetime. -/
theorem IsCauchySurface.isClosed_Jplus_of_tarentin (hS : C.IsCauchySurface S) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) : IsClosed (C.Jplus ⊤ S) :=
  hS.isClosed_Jplus_of_forall_exists_mem_nhds hC hcaus fun x U hU =>
    let ⟨_, _, q, hq, hx⟩ := hT x U hU
    ⟨q, hq, mem_of_superset (mem_interior_iff_mem_nhds.1 hx) inter_subset_left⟩

/-- **`J⁻(S)` is closed**, by time reversal. -/
theorem IsCauchySurface.isClosed_Jminus_of_tarentin (hS : C.IsCauchySurface S) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) : IsClosed (C.Jminus ⊤ S) :=
  IsCauchySurface.isClosed_Jplus_of_tarentin (C := C.dual) (dual_isCauchySurfaceOn.2 hS)
    (dual_tarentin.2 hT) (dual_causallyArcConnectedOn.2 hC) (dual_isCausal.2 hcaus)

/-- **A Cauchy surface is closed** in a tarentin, causally arc-connected, causal spacetime. -/
theorem IsCauchySurface.isClosed_of_tarentin (hS : C.IsCauchySurface S) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) : IsClosed S := by
  rw [← (hS.isAcausal_of_t1_secondCountable hC).Jplus_inter_Jminus hcaus]
  exact (hS.isClosed_Jplus_of_tarentin hT hC hcaus).inter (hS.isClosed_Jminus_of_tarentin hT hC hcaus)

end Closed

/-! ### (iii)⇒(i) -/

section Engine

variable {M : Type*} [TopologicalSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
  [MetrizableSpace M] {C : Causality M} {S : Set M}

/-- **`J⁻(q) ∩ J⁺(S)` lies in a compact set**, for a Cauchy surface `S` with `J⁺(S)` closed, when `≤`
is closed near every point. -/
theorem IsCauchySurface.exists_isCompact_Jminus_inter_Jplus (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hL : C.LocallyClosedLe)
    (hSp : IsClosed (C.Jplus ⊤ S)) (q : M) :
    ∃ K : Set M, IsCompact K ∧ C.Jminus ⊤ {q} ∩ C.Jplus ⊤ S ⊆ K := by
  have hAf : ∀ x ∈ C.Jplus ⊤ S, ∀ z, C.le ⊤ x z → z ∈ C.Jplus ⊤ S :=
    fun x ⟨σ, hσ, hσx⟩ z hxz => ⟨σ, hσ, C.le_trans hσx hxz⟩
  have hq : ¬ C.PastNoncompactAt (C.Jplus ⊤ S) q := by
    intro hq
    obtain ⟨K, hK, hKc, hKR⟩ := hL.exists_isCompact q
    obtain ⟨z₀, -, -, hz₀⟩ :=
      exists_pastNoncompactAt_frontier_of_closedOn hC hSp hAf hq hKc (mem_interior_iff_mem_nhds.2 hK) hKR
    obtain ⟨z, -, hzP, hzR, hzne, hzlim⟩ :=
      exists_antitone_chain (R := {w : M × M | C.le ⊤ w.1 w.2}) hL.exists_isCompact
        (P := {x | x ∈ C.Jplus ⊤ S ∧ C.PastNoncompactAt (C.Jplus ⊤ S) x})
        (fun y hy N hN hyN hNR => exists_pastNoncompactAt_frontier_of_closedOn hC hSp hAf hy.2 hN hyN hNR) hz₀
    obtain ⟨y, -, hy⟩ := exists_tendsto_of_chain_mem_Jplus hC hcaus hS hzR hzne fun k => (hzP k).1
    exact hzlim y hy
  unfold PastNoncompactAt at hq
  push Not at hq
  obtain ⟨V, hV, K, hK, hVK⟩ := hq
  exact ⟨K, hK, fun x hx => hVK
    ⟨⟨q, mem_of_mem_nhds hV, Precausality.mem_Jminus_singleton.1 hx.1⟩, hx.2⟩⟩

/-- **`J⁺(p)` is closed**, when `M` has a Cauchy surface `S` with `J^±(S)` closed and `≤` is closed near
every point. The proof is the engine's (`CausalScaffold.GerochEquiv`), without the openness. -/
theorem IsCauchySurface.isClosed_Jplus_singleton (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal) (hL : C.LocallyClosedLe)
    (hSp : IsClosed (C.Jplus ⊤ S)) (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) :
    IsClosed (C.Jplus ⊤ {p}) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  by_contra hxJ
  obtain ⟨z, hz0, hzP, hzR, -, hzlim⟩ :=
    exists_antitone_chain (R := {w : M × M | C.le ⊤ w.1 w.2}) hL.exists_isCompact
      (P := closure (C.Jplus ⊤ {p}) \ C.Jplus ⊤ {p})
      (fun y hy N hN hyN hNR =>
        let ⟨z, hzfr, hzy, hzcl, hzJ⟩ := exists_frontier_closure_Jplus hC hy.1 hy.2 hN hyN hNR
        ⟨z, hzfr, hzy, hzcl, hzJ⟩) ⟨hx, hxJ⟩
  have hmono : ∀ k, C.le ⊤ (z k) x := by
    intro k
    induction k with
    | zero => rw [hz0]; exact C.le_refl trivial
    | succ k ih => exact C.le_trans (hzR k) ih
  obtain ⟨K₁, hK₁, hK₁sub⟩ :=
    hS.exists_isCompact_Jminus_inter_Jplus hC hSC.isCausal hL hSp x
  obtain ⟨K₂, hK₂, hK₂sub⟩ := IsCauchySurface.exists_isCompact_Jminus_inter_Jplus (C := C.dual)
    (dual_isCauchySurfaceOn.2 hS) (dual_causallyArcConnectedOn.2 hC)
    (dual_isCausal.2 hSC.isCausal) hL.dual hSm p
  have hsub₂ : (C.Jplus ⊤ S)ᶜ ∩ C.Jplus ⊤ {p} ⊆ K₂ := by
    rintro w ⟨hwS, hwp⟩
    exact hK₂sub ⟨hwp, (hS.cover_of_t1_secondCountable w).resolve_left hwS⟩
  have hin : ∀ k, z k ∈ K₁ ∪ K₂ := by
    intro k
    by_cases h : z k ∈ C.Jplus ⊤ S
    · exact Or.inl (hK₁sub ⟨Precausality.mem_Jminus_singleton.2 (hmono k), h⟩)
    · exact Or.inr (hK₂.isClosed.closure_subset (closure_mono hsub₂
        (hSp.isOpen_compl.inter_closure ⟨h, (hzP k).1⟩)))
  obtain ⟨y, -, hy⟩ := (hK₁.union hK₂).exists_mapClusterPt (f := atTop) (u := z)
    (tendsto_principal.2 (Eventually.of_forall hin))
  exact hzlim y (tendsto_of_mapClusterPt_of_chain hSC hzR hy)

/-- **(iii)⇒(i) when `J^±(S)` are closed**, without tarentin: a second countable, locally compact,
metrizable spacetime, causally arc-connected, strongly causal, with `≤` closed near every point, is
globally hyperbolic as soon as it has a Cauchy surface `S` with `J^±(S)` closed. -/
theorem IsCauchySurface.globallyHyperbolic_of_isClosed (hS : C.IsCauchySurface S)
    (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal) (hL : C.LocallyClosedLe)
    (hSp : IsClosed (C.Jplus ⊤ S)) (hSm : IsClosed (C.Jminus ⊤ S)) : C.GloballyHyperbolic := by
  have hcaus := hSC.isCausal
  have hS' : C.dual.IsCauchySurface S := dual_isCauchySurfaceOn.2 hS
  have hC' : C.dual.CausallyArcConnected := dual_causallyArcConnectedOn.2 hC
  refine ⟨hcaus, fun p q => ?_⟩
  have hclp := hS.isClosed_Jplus_singleton hC hSC hL hSp hSm p
  have hclq : IsClosed (C.Jminus ⊤ {q}) :=
    hS'.isClosed_Jplus_singleton hC' (dual_stronglyCausal.2 hSC) hL.dual hSm hSp q
  obtain ⟨K₁, hK₁, hK₁sub⟩ := hS.exists_isCompact_Jminus_inter_Jplus hC hcaus hL hSp q
  obtain ⟨K₂, hK₂, hK₂sub⟩ :=
    hS'.exists_isCompact_Jminus_inter_Jplus hC' (dual_isCausal.2 hcaus) hL.dual hSm p
  refine (hK₁.union hK₂).of_isClosed_subset (hclq.inter hclp) fun x hx => ?_
  rcases hS.cover_of_t1_secondCountable x with h | h
  · exact Or.inl (hK₁sub ⟨hx.1, h⟩)
  · exact Or.inr (hK₂sub ⟨hx.2, h⟩)

/-- **`theo:geroch`, (iii)⇒(i)**: a second countable, locally compact, metrizable spacetime, tarentin,
causally arc-connected, strongly causal, with `≤` closed near every point (DEC-148), is globally
hyperbolic as soon as it has a Cauchy surface. -/
theorem IsCauchySurface.globallyHyperbolic_of_locallyClosedLe (hS : C.IsCauchySurface S)
    (hT : C.Tarentin) (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal)
    (hL : C.LocallyClosedLe) : C.GloballyHyperbolic :=
  hS.globallyHyperbolic_of_isClosed hC hSC hL (hS.isClosed_Jplus_of_tarentin hT hC hSC.isCausal)
    (hS.isClosed_Jminus_of_tarentin hT hC hSC.isCausal)

end Engine

/-! ### `theo:geroch`, as ruled (DEC-148) -/

section Ruled

variable {M : Type u} [TopologicalSpace M] [MetrizableSpace M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {C : Causality M}
  {μp μm : Measure M}

/-- **`theo:geroch`, as ruled (DEC-148)**: under the paper's hypotheses and local causal closedness,
(i) ⇔ (ii) ⇔ (iii). -/
theorem geroch_of_locallyClosedLe (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) (hL : C.LocallyClosedLe) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set M, C.IsCauchySurface S] := by
  tfae_have 1 → 2 := geroch_i_imp_ii hμp hμm hT hC hJm hJp
  tfae_have 2 → 3 := geroch_ii_imp_iii hC hSC hJm hJp
  tfae_have 3 → 1 := fun ⟨_, hS⟩ => hS.globallyHyperbolic_of_locallyClosedLe hT hC hSC hL
  tfae_finish

/-- `theo:geroch` with DEC-148 read on one open neighbourhood `U` of each point, `≤_U` closed in
`U × U`. -/
theorem geroch_of_forall_exists_closedOn (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm)
    (hL : ∀ p : M, ∃ U : Opens M, p ∈ U ∧
      closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | C.le U z.1 z.2}) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set M, C.IsCauchySurface S] :=
  geroch_of_locallyClosedLe hT hC hSC hJm hJp hμp hμm
    (locallyClosedLe_of_forall_exists_closedOn hC hSC hL)

/-- **`theo:geroch` with local causal closedness (L) in the conditions**: (i) ⇔ (ii) ∧ L ⇔ (iii) ∧ L
under the paper's hypotheses alone. -/
theorem geroch_tfae_locallyClosedLe (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) :
    List.TFAE [C.GloballyHyperbolic,
      (∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
        C.LocallyClosedLe,
      (∃ S : Set M, C.IsCauchySurface S) ∧ C.LocallyClosedLe] := by
  tfae_have 1 → 2 := fun hG => ⟨geroch_i_imp_ii hμp hμm hT hC hJm hJp hG, hG.locallyClosedLe hT⟩
  tfae_have 2 → 3 := fun ⟨h, hL⟩ => ⟨geroch_ii_imp_iii hC hSC hJm hJp h, hL⟩
  tfae_have 3 → 1 := fun ⟨⟨_, hS⟩, hL⟩ => hS.globallyHyperbolic_of_locallyClosedLe hT hC hSC hL
  tfae_finish

end Ruled

end Causality

/-- **The hypotheses are met together**: the timelike line has them all, and `{0}` is a Cauchy
surface. -/
theorem timelikeLine_geroch_of_locallyClosedLe :
    timelikeLine.LocallyClosedLe ∧ timelikeLine.IsCauchySurface ({0} : Set ℝ) ∧
    List.TFAE [timelikeLine.GloballyHyperbolic,
      ∃ T : ℝ → ℝ, timelikeLine.IsCauchyTimeFunction T ∧
        ∀ x y, timelikeLine.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set ℝ, timelikeLine.IsCauchySurface S] := by
  have hL : timelikeLine.LocallyClosedLe :=
    Causality.GloballyHyperbolic.locallyClosedLe timelikeLine_tarentin
      timelikeLine_globallyHyperbolic
  have h := Causality.geroch_of_locallyClosedLe timelikeLine_tarentin timelikeLine_causallyArcConnected
    timelikeLine_stronglyCausal timelikeLine_Jminus_ne timelikeLine_Jplus_ne
    timelikeLine_admissible_past_and_future.2 timelikeLine_admissible_past_and_future.1 hL
  exact ⟨hL, timelikeLine_isCauchySurface_zero, h⟩

end Causal
