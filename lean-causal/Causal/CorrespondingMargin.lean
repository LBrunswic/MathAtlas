import Causal.CompactSlabsBase
import Causal.CorrespondingSpacelike
import Causal.GerochClosedOnly
import Causal.LevinTimeFunction
import Causal.Margin

/-!
# Corresponding boundary points, with the relation `≤` only

Layer 1: no model. No paper label is certified. `Causal.CorrespondingPoints` and `Causal.CorrespondingSpacelike` prove the steps
of Sbierski's argument (arXiv 1309.7591, § 3.4) with the sets `K⁻(p)`, and the properties of `K⁻` come from the second relation `≪`.
This module proves the steps which the theorem of the maximal Cauchy extension uses with the past with a margin, `{z | z ≺ p}`
(`Causality.Margin`: `p` is in the interior of `J⁺(z)`). Nothing here reads `C.lt`, but § 3.

## What is proved

* `Margin.mem_of_causallyConvexIn`: `U` causally convex, `S ⊆ U`, `p ∈ closure U`; a point of `J⁺(S)` which is before `p` with a margin
  is in `U`. `mem_closure_of_mem_Jminus_of_margin`, `spacelike_iff_of_margin`: the two forms of Sbierski's (3.10) are equivalent.
* **`GloballyHyperbolic.isCompact_Jplus_inter_Jminus`, `…_Jminus_inter_Jplus`**: `J⁺(S) ∩ J⁻(p)` and `J⁻(S) ∩ J⁺(p)` are compact for a
  Cauchy surface `S` of a globally hyperbolic, tarentin, causally arc-connected spacetime in which the pasts, or the futures, of the
  open sets are open. So this compactness is not a condition on a geometry.
* `CBG.MarginSide C S`: what the argument uses of the future of `S`; `MarginSide.of_globallyHyperbolic` proves it, and
  `MarginSide.dual_of_globallyHyperbolic` is the past side.
* `CBG.IsCorrPair.exists_corresponds_of_le_of_margin`: a boundary point below a corresponding boundary point corresponds.
* **`futureOpen_of_Kminus`**: if `K⁻` is dense in `J⁻` and grows along `≤`, then the futures of the open sets are open. So the conditions
  used here are consequences of the ones on `K⁻`.

## SCOPE (disclosed)

* `IsCorrPair` has a field on `≪` (`lt_iff`). No proof here uses it.
* Non-vacuity: `Causal.CBG.EventsGeometry`, where `≪` is empty.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u v

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {U : Opens M} {S : Set M} {p x y : M}

/-! ## 1. The past with a margin and causal convexity -/

/-- What is before `p` with a margin is before some point of every set to which `p` adheres. -/
theorem Margin.exists_le_of_mem_closure {A : Set M} (h : C.Margin ⊤ y p) (hp : p ∈ closure A) : ∃ a ∈ A, C.le ⊤ y a := by
  obtain ⟨a, ha, haA⟩ := mem_closure_iff_nhds.1 hp _ (margin_iff_mem_nhds.1 h)
  exact ⟨a, haA, by simpa using ha⟩

/-- `U` causally convex, `S ⊆ U`, `p ∈ closure U`: a point of `J⁺(S)` which is before `p` with a margin is in `U`. -/
theorem Margin.mem_of_causallyConvexIn (h : C.Margin ⊤ y p) (hU : C.CausallyConvexIn (U : Set M) ⊤) (hSU : S ⊆ U)
    (hp : p ∈ closure (U : Set M)) (hy : y ∈ C.Jplus ⊤ S) : y ∈ U := by
  obtain ⟨σ, hσ, hσy⟩ := hy
  obtain ⟨u, hu, hyu⟩ := h.exists_le_of_mem_closure hp
  exact hU.2 σ (hSU hσ) u hu (mem_diamond.2 ⟨hσy, hyu⟩)

/-- A point of `J⁻(p) ∩ J⁺(S)` is in `closure U`, for `p ∈ closure U`, `U` causally convex and `S ⊆ U`. -/
theorem mem_closure_of_mem_Jminus_of_margin (hU : C.CausallyConvexIn (U : Set M) ⊤) (hSU : S ⊆ U)
    (hd : C.Jminus ⊤ {p} ⊆ closure {z | C.Margin ⊤ z p}) (hsep : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y)
    (hp : p ∈ closure (U : Set M)) (hx : x ∈ C.Jminus ⊤ {p}) (hxS : x ∈ C.Jplus ⊤ S) : x ∈ closure (U : Set M) := by
  by_contra hxc
  have hxnS : x ∉ S := fun hm => hxc (subset_closure (hSU hm))
  obtain ⟨r, ⟨hrc, hrS⟩, hr⟩ := mem_closure_iff_nhds.1 (hd hx) _
    (inter_mem (isClosed_closure.isOpen_compl.mem_nhds hxc) (hsep x ⟨hxS, hxnS⟩))
  exact hrc (subset_closure (Margin.mem_of_causallyConvexIn hr hU hSU hp hrS))

/-- **The two forms of (3.10)** (`prop:Cauchy_point_min`, `ETT.tex:2272`): for `p ∈ ∂U`, `J⁻(p) ∩ ∂U ∩ J⁺(S) ⊆ {p}` iff
`J⁺(S) ∩ J⁻(p) ∖ {p} ⊆ U`. This is `spacelike_iff` with the past with a margin in place of `K⁻(p)`. -/
theorem spacelike_iff_of_margin (hU : C.CausallyConvexIn (U : Set M) ⊤) (hSU : S ⊆ U)
    (hd : C.Jminus ⊤ {p} ⊆ closure {z | C.Margin ⊤ z p}) (hsep : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y)
    (hp : p ∈ frontier (U : Set M)) :
    C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p} ↔ (C.Jplus ⊤ S ∩ C.Jminus ⊤ {p}) \ {p} ⊆ U := by
  constructor
  · rintro h x ⟨⟨hxS, hxp⟩, hxne⟩
    by_contra hxU
    have hcl := mem_closure_of_mem_Jminus_of_margin hU hSU hd hsep (frontier_subset_closure hp) hxp hxS
    exact hxne (h ⟨⟨hxp, hcl, by rwa [U.isOpen.interior_eq]⟩, hxS⟩)
  · rintro h x ⟨⟨hxp, hxf⟩, hxS⟩
    by_contra hxne
    have hxU := h ⟨⟨hxS, hxp⟩, hxne⟩
    rw [U.isOpen.frontier_eq] at hxf
    exact hxf.2 hxU

/-! ## 2. The two sides of a Cauchy surface -/

section Cauchy

variable [T2Space M] [SecondCountableTopology M]

/-- `J⁺(S)` is a neighbourhood of each point of `J⁺(S) ∖ S`, for a Cauchy surface `S` of a tarentin spacetime (`lem:Sigma_separe`,
`ETT.tex:2062`): `J⁻(S)` is closed, and `J⁺(S) ∖ S` is its complement. -/
theorem IsCauchySurface.Jplus_mem_nhds_of_tarentin (hS : C.IsCauchySurface S) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hy : y ∈ C.Jplus ⊤ S \ S) : C.Jplus ⊤ S ∈ 𝓝 y := by
  have hac := hS.isAcausal_of_t1_secondCountable hC
  have hyn : y ∉ C.Jminus ⊤ S := by
    rintro ⟨σ', hσ', hyσ'⟩
    obtain ⟨⟨σ, hσ, hσy⟩, hyS⟩ := hy
    obtain rfl := hac σ hσ σ' hσ' (C.le_trans hσy hyσ')
    exact hyS (hcaus hyσ' hσy ▸ hσ)
  refine mem_of_superset ((hS.isClosed_Jminus_of_tarentin hT hC hcaus).isOpen_compl.mem_nhds hyn) fun z hz => ?_
  exact (hS.cover_of_t1_secondCountable z).resolve_right hz

/-- **`J⁺(S) ∩ J⁻(p)` is compact** for a Cauchy surface `S` of a globally hyperbolic, tarentin, causally arc-connected spacetime in
which the past of an open set is open. Only `≤` is used. -/
theorem GloballyHyperbolic.isCompact_Jplus_inter_Jminus (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hO : C.PastOpen) (hS : C.IsCauchySurface S) (p : M) :
    IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {p}) := by
  haveI := locallyCompactSpace_of_globallyHyperbolic hT hG
  obtain ⟨τ, hτc, hτ⟩ := hG.hasTimeFunction hT
  have hSp := hS.isClosed_Jplus_of_tarentin hT hC hG.1
  exact CBG.isCompact_Jplus_inter_Jminus_of_isCompact hT hG hSp
    (GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface hT hG hC hτc hτ (fun V hV => hO ⟨V, hV⟩) hS
      (hS.isAcausal_of_t1_secondCountable hC) hSp (hS.isClosed_Jminus_of_tarentin hT hC hG.1) p)

/-- **`J⁻(S) ∩ J⁺(p)` is compact**, where the future of an open set is open. -/
theorem GloballyHyperbolic.isCompact_Jminus_inter_Jplus (hG : C.GloballyHyperbolic) (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hO : C.FutureOpen) (hS : C.IsCauchySurface S) (p : M) :
    IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {p}) :=
  GloballyHyperbolic.isCompact_Jplus_inter_Jminus (C := C.dual) (dual_globallyHyperbolic.2 hG) (dual_tarentin.2 hT)
    (dual_causallyArcConnectedOn.2 hC) hO (dual_isCauchySurfaceOn.2 hS) p

end Cauchy

/-! ## 3. The comparison with `K⁻` -/

/-- **The futures of the open sets are open, if `K⁻` is dense in `J⁻` and grows along `≤`**. -/
theorem futureOpen_of_Kminus [FirstCountableTopology M] (hd : ∀ x, C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}))
    (hm : ∀ x y, C.le ⊤ x y → C.Kminus ⊤ {x} ⊆ C.Kminus ⊤ {y}) : C.FutureOpen := by
  intro V
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff_nhds.1 (hd x (by simpa using C.le_refl (U := ⊤) (x := x) trivial)) V
    (V.isOpen.mem_nhds hx)
  exact mem_of_superset (Jplus_mem_nhds_of_mem_Kminus (hm x y hxy hz)) fun w hw => ⟨z, hzV, by simpa using hw⟩

/-- **The pasts of the open sets are open, if `K⁺` is dense in `J⁺` and decreases along `≤`**. -/
theorem pastOpen_of_Kplus [FirstCountableTopology M] (hd : ∀ x, C.Jplus ⊤ {x} ⊆ closure (C.Kplus ⊤ {x}))
    (hm : ∀ x y, C.le ⊤ x y → C.Kplus ⊤ {y} ⊆ C.Kplus ⊤ {x}) : C.PastOpen :=
  futureOpen_of_Kminus (C := C.dual) hd fun _ _ h => hm _ _ h

end Causality

namespace CBG

/-! ## 4. Corresponding points -/

/-- **What the argument uses of the future of `S`**, with `≤` only. It replaces `KSide` in the proof of the maximal Cauchy extension. -/
structure MarginSide {M : Type u} [TopologicalSpace M] (C : Causality M) (S : Set M) : Prop where
  causal : C.IsCausal
  isClosed_Jplus : ∀ x, IsClosed (C.Jplus ⊤ {x})
  isClosed_Jminus : ∀ x, IsClosed (C.Jminus ⊤ {x})
  /-- The past with a margin is dense in the past. -/
  dense : ∀ x, C.Jminus ⊤ {x} ⊆ closure {z | C.Margin ⊤ z x}
  /-- The past with a margin grows along `≤`. -/
  mono : ∀ {x y z}, C.Margin ⊤ z x → C.le ⊤ x y → C.Margin ⊤ z y
  separates : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y
  isCompact : ∀ x, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {x})

section Side

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {C : Causality M} {S : Set M}

/-- The future side of a Cauchy surface. -/
theorem MarginSide.of_globallyHyperbolic (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hp : C.FutureOpen) (hm : C.PastOpen) (hS : C.IsCauchySurface S) : MarginSide C S where
  causal := hG.1
  isClosed_Jplus := hG.isClosed_Jplus_singleton hT
  isClosed_Jminus := hG.isClosed_Jminus_singleton hT
  dense := hT.Jminus_subset_closure_margin hp
  mono := hp.margin_of_le_right
  separates _ hy := hS.Jplus_mem_nhds_of_tarentin hT hC hG.1 hy
  isCompact := hG.isCompact_Jplus_inter_Jminus hT hC hm hS

/-- The past side, read in the opposite causality. -/
theorem MarginSide.dual_of_globallyHyperbolic (hG : C.GloballyHyperbolic) (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hp : C.FutureOpen) (hm : C.PastOpen) (hS : C.IsCauchySurface S) : MarginSide C.dual S :=
  .of_globallyHyperbolic (Causality.dual_globallyHyperbolic.2 hG) (Causality.dual_tarentin.2 hT)
    (Causality.dual_causallyArcConnectedOn.2 hC) hm hp (Causality.dual_isCauchySurfaceOn.2 hS)

end Side

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {C : Causality M} {D : Causality N} {U : Opens M} {V : Opens N} {ψ : M → N} {g : N → M}

/-- **What is before a corresponding boundary point corresponds** (the core of Sbierski's Lemma 3.9), with the past with a margin in
place of `K⁻`: let `p₀` correspond to `p₀'`, and let `q ∈ ∂U` be such that what is before `q` with a margin is before `p₀` with a margin
(as it is if `q ≤ p₀`). Then `q` corresponds to some `q' ≤ p₀'`, a cluster point of `ψ` along the points of `J⁺(S)` which are before `q`
with a margin. -/
theorem IsCorrPair.exists_corresponds_of_le_of_margin (h : IsCorrPair C D U V ψ g) (hcvM : C.CausallyConvexIn (U : Set M) ⊤)
    {S : Set M} (hSU : S ⊆ U) {q p₀ : M} {p₀' : N} (hq : q ∈ frontier (U : Set M)) (hsep : C.Jplus ⊤ S ∈ 𝓝 q)
    (hdense : q ∈ closure {z | C.Margin ⊤ z q}) (hmono : ∀ z, C.Margin ⊤ z q → C.Margin ⊤ z p₀)
    (hcl : ∀ y, IsClosed (D.Jplus ⊤ {y})) (hcpt : IsCompact (D.Jplus ⊤ (ψ '' S) ∩ D.Jminus ⊤ {p₀'}))
    (hc : Corresponds (U : Set M) ψ p₀ p₀') :
    ∃ q', q' ∈ D.Jplus ⊤ (ψ '' S) ∩ D.Jminus ⊤ {p₀'} ∧ Corresponds (U : Set M) ψ q q' := by
  have hpass : {z | C.Margin ⊤ z q} ∩ C.Jplus ⊤ S ⊆ U := fun z hz =>
    Causality.Margin.mem_of_causallyConvexIn hz.1 hcvM hSU (frontier_subset_closure hq) hz.2
  have hqA : q ∈ closure ({z | C.Margin ⊤ z q} ∩ C.Jplus ⊤ S) := by
    rw [mem_closure_iff_nhds] at hdense ⊢
    intro O hO
    obtain ⟨z, ⟨hzO, hzS⟩, hz⟩ := hdense (O ∩ C.Jplus ⊤ S) (inter_mem hO hsep)
    exact ⟨z, hzO, hz, hzS⟩
  haveI : NeBot (𝓝[{z | C.Margin ⊤ z q} ∩ C.Jplus ⊤ S] q) := mem_closure_iff_nhdsWithin_neBot.1 hqA
  have hle : map ψ (𝓝[{z | C.Margin ⊤ z q} ∩ C.Jplus ⊤ S] q) ≤ 𝓟 (D.Jplus ⊤ (ψ '' S) ∩ D.Jminus ⊤ {p₀'}) := by
    rw [le_principal_iff, mem_map]
    refine mem_of_superset self_mem_nhdsWithin fun x hx => ?_
    have hxU : x ∈ U := hpass hx
    obtain ⟨hxq, σ, hσ, hσx⟩ := hx
    refine ⟨⟨ψ σ, mem_image_of_mem ψ hσ, (h.le_iff σ (hSU hσ) x hxU).1 hσx⟩, ?_⟩
    rw [Precausality.mem_Jminus_singleton]
    exact h.le_of_corresponds (hcl _) hxU (Causality.margin_iff_mem_nhds.1 (hmono x hxq)) hc
  obtain ⟨q', hq'K, hcl'⟩ := hcpt hle
  exact ⟨q', hq'K, corresponds_iff_mapClusterPt.2 (MapClusterPt.mono hcl' (nhdsWithin_mono q hpass))⟩

end CBG

end Causal
