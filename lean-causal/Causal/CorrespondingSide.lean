import Causal.CorrespondingPoints

/-!
# Corresponding boundary points along any curve, BTZ points included

ETT programme, layer 1 (T-loc-singular-restart): no model, no metric. **No label is marked.** Cited, for its setting:
`cor:ext_continue` (`ETT.tex:2144`), which is not proved here. `U ⊆ M` and `V ⊆ N` are matched by `ψ`,
`g = ψ⁻¹`; `p ∈ ∂U ∩ J⁺(S)` and `q ∈ ∂V` correspond (Sbierski, Def. 3.5; `Causal.CBG.Corresponds`).

* `CorrSide.tendsto`: `ψ(b) → q` when `b → p` in `U ∩ J⁻(p)`. It is Sbierski's Proposition 3.7 (ii) for these `b`, before
  any extension of `ψ` at `p`. The points `b` are not asked to be in `K⁻(p)`: this is what is needed at a BTZ point in
  the past of `S`, where the points `b` of the singular line just after `p` are in `J⁺(p)` and not in `K⁺(p) = I⁺(p)`.
  They are limits of points of `K^±(b) ⊆ K^±(p)`, whose images are on the right side of `q`; so `ψ(b)` is on that side too,
  by closedness, and in a compact slab, where `q` is the only point which corresponds to `p`.
* `CorrSide.subset_of_spacelike`: if `J⁻(p) ∩ J⁺(S) ⊆ U ∪ {p}`, then `J⁻(q) ∩ J⁺(ψ(S)) ⊆ V ∪ {q}`: the condition on `p`
  passes to `q`.

`CorrSide` collects what is used, for one side in time; the past form is `CorrSide` for `C.dual`, `D.dual`. The restart, or any
consequence of it (`Causal.CBG.CGHDData.exists_germ`, `ext_continue`, `tendsto_comp`), is not used.

## SCOPE (disclosed)

* One corresponding boundary point `p`, and `b → p` inside `J⁻(p)` only: `cor:ext_continue`, all of `U` near `p`, is
  `Causal.CBG.CGHDData.ext_continue`, from the restart.
* `CorrSide` is a list of hypotheses, not minimal. It holds for the `E_{≥0}`-manifolds, both sides in time
  (`Causal.SingularRestart.corrSide`, `Causal.Remarks.SingularRestart`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u v

namespace CBG

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M} {D : Causality N}
  {U : Opens M} {V : Opens N} {ψ : M → N} {g : N → M} {S SingM : Set M} {SingN : Set N} {p : M} {q : N}

/-- **What the two sides of a common sub-development give**, above the Cauchy surface `S`. -/
structure CorrSide (C : Causality M) (D : Causality N) (U : Opens M) (V : Opens N) (ψ : M → N) (g : N → M)
    (S SingM : Set M) (SingN : Set N) : Prop where
  pair : IsCorrPair C D U V ψ g
  sideM : KSide C S SingM
  sideN : KSide D (ψ '' S) SingN
  monoM : ∀ ⦃x y : M⦄, C.le ⊤ x y → C.Kminus ⊤ {x} ⊆ C.Kminus ⊤ {y}
  monoN : ∀ ⦃x y : N⦄, D.le ⊤ x y → D.Kminus ⊤ {x} ⊆ D.Kminus ⊤ {y}
  convM : C.CausallyConvexIn (U : Set M) ⊤
  convN : D.CausallyConvexIn (V : Set N) ⊤
  sub : S ⊆ U
  acausal : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → C.le ⊤ x y → x = y
  openM : IsOpen (C.Jplus ⊤ S \ S)
  openN : IsOpen (D.Jplus ⊤ (ψ '' S) \ ψ '' S)
  closedM : IsClosed (C.Jplus ⊤ S)
  closedN : IsClosed (D.Jplus ⊤ (ψ '' S))

namespace CorrSide

theorem image_image (h : CorrSide C D U V ψ g S SingM SingN) : g '' (ψ '' S) = S :=
  h.pair.leftInvOn.image_image' h.sub

theorem symm (h : CorrSide C D U V ψ g S SingM SingN) : CorrSide D C V U g ψ (ψ '' S) SingN SingM where
  pair := h.pair.symm
  sideM := h.sideN
  sideN := by rw [h.image_image]; exact h.sideM
  monoM := h.monoN
  monoN := h.monoM
  convM := h.convN
  convN := h.convM
  sub := (h.pair.mapsTo.mono_left h.sub).image_subset
  acausal := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hxy
    rw [h.acausal hx hy ((h.pair.le_iff x (h.sub hx) y (h.sub hy)).2 hxy)]
  openM := h.openN
  openN := by rw [h.image_image]; exact h.openM
  closedM := h.closedN
  closedN := by rw [h.image_image]; exact h.closedM

theorem notMem (hp : p ∈ frontier (U : Set M)) : p ∉ U := by
  rw [U.isOpen.frontier_eq] at hp; exact hp.2

/-- A boundary point above `S` is strictly above `S`. -/
theorem mem_above (h : CorrSide C D U V ψ g S SingM SingN) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S) : p ∈ C.Jplus ⊤ S \ S := ⟨hpS, fun hm => notMem hp (h.sub hm)⟩

/-- The point `q` is above `ψ(S)`. -/
theorem mem_Jplus (h : CorrSide C D U V ψ g S SingM SingN) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S)
    (hc : Corresponds (U : Set M) ψ p q) : q ∈ D.Jplus ⊤ (ψ '' S) := by
  refine h.closedN.closure_subset (mem_closure_iff_nhds.2 fun O hO => ?_)
  obtain ⟨x, hxU, ⟨⟨σ, hσ, hσx⟩, -⟩, hx⟩ := hc _ (h.openM.mem_nhds (h.mem_above hp hpS)) O hO
  exact ⟨ψ x, hx, ψ σ, mem_image_of_mem ψ hσ, (h.pair.le_iff σ (h.sub hσ) x hxU).1 hσx⟩

variable [FirstCountableTopology M] [FirstCountableTopology N] [T2Space M]

/-- The points of `U` below `p` have their images below `q`. -/
theorem le_of_le (h : CorrSide C D U V ψ g S SingM SingN) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S)
    (hc : Corresponds (U : Set M) ψ p q) {b : M} (hbU : b ∈ U) (hbA : b ∈ C.Jplus ⊤ S \ S) (hb : C.le ⊤ b p) :
    D.le ⊤ (ψ b) q := by
  have hqS := h.mem_Jplus hp hpS hc
  have hq := h.pair.mem_frontier_of_corresponds hp hc
  have himg := h.pair.image_Kminus_subset h.sideM h.sideN h.convM h.convN h.sub hp hq hqS hc
  have hbcl : b ∈ closure (C.Kminus ⊤ {b}) :=
    h.sideM.dense b (Precausality.mem_Jminus_singleton.2 (C.le_refl trivial))
  have hψb : ψ b ∈ closure (D.Jminus ⊤ {q}) := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    have h1 : ψ ⁻¹' O ∈ 𝓝 b := (h.pair.continuousOn.continuousAt (U.isOpen.mem_nhds hbU)).preimage_mem_nhds hO
    obtain ⟨z, ⟨hzO, hzA⟩, hzK⟩ := mem_closure_iff_nhds.1 hbcl _ (inter_mem h1 (h.openM.mem_nhds hbA))
    exact ⟨ψ z, hzO, Causality.Kminus_subset_Jminus (himg ⟨z, ⟨h.monoM hb hzK, hzA.1⟩, rfl⟩).1⟩
  rw [(h.sideN.isClosed_Jminus q).closure_eq] at hψb
  exact Precausality.mem_Jminus_singleton.1 hψb

/-- **`ψ(b) → q` when `b → p` in `U ∩ J⁻(p)`.** -/
theorem tendsto (h : CorrSide C D U V ψ g S SingM SingN) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S)
    (hc : Corresponds (U : Set M) ψ p q) {ι : Type*} {F : Filter ι} {b : ι → M} (hb : Tendsto b F (𝓝 p))
    (hbU : ∀ᶠ i in F, b i ∈ U ∧ C.le ⊤ (b i) p) : Tendsto (fun i => ψ (b i)) F (𝓝 q) := by
  have hqS := h.mem_Jplus hp hpS hc
  have hq := h.pair.mem_frontier_of_corresponds hp hc
  have hslab : ∀ᶠ i in F, ψ (b i) ∈ D.Jplus ⊤ (ψ '' S) ∩ D.Jminus ⊤ {q} := by
    filter_upwards [hbU, hb.eventually (h.openM.mem_nhds (h.mem_above hp hpS))] with i hi hiA
    obtain ⟨σ, hσ, hσb⟩ := hiA.1
    exact ⟨⟨ψ σ, mem_image_of_mem ψ hσ, (h.pair.le_iff σ (h.sub hσ) _ hi.1).1 hσb⟩,
      Precausality.mem_Jminus_singleton.2 (h.le_of_le hp hpS hc hi.1 hiA hi.2)⟩
  refine (h.sideN.isCompact q).tendsto_nhds_of_unique_mapClusterPt hslab fun q' hq' hcl => ?_
  have hc' : Corresponds (U : Set M) ψ p q' := by
    obtain ⟨u, hu, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    exact corresponds_of_tendsto (F := (u : Filter ι)) (tendsto_nhdsWithin_iff.2 ⟨hb.mono_left hu,
      (hbU.filter_mono hu).mono fun _ h => h.1⟩) hlim
  exact (h.pair.eq_of_corresponds h.sideM h.sideN h.convM h.convN h.sub hp hq
    (h.pair.mem_frontier_of_corresponds hp hc') hpS hqS hq'.1 hc hc').symm

/-- **The condition on `p` passes to `q`.** -/
theorem subset_of_spacelike [T2Space N] (h : CorrSide C D U V ψ g S SingM SingN) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S) (hc : Corresponds (U : Set M) ψ p q)
    (hsp : C.Jminus ⊤ {p} ∩ C.Jplus ⊤ S ⊆ U ∪ {p}) :
    D.Jminus ⊤ {q} ∩ D.Jplus ⊤ (ψ '' S) ⊆ V ∪ {q} := by
  have hqS := h.mem_Jplus hp hpS hc
  have hq := h.pair.mem_frontier_of_corresponds hp hc
  have himg := h.pair.image_Kminus_eq h.sideM h.sideN h.convM h.convN h.sub hp hq hpS hqS hc
  rintro r ⟨hrq, hrS⟩
  by_contra hno
  rw [mem_union, not_or] at hno
  obtain ⟨hrV, hne⟩ := hno
  have hrA : r ∈ D.Jplus ⊤ (ψ '' S) \ ψ '' S := ⟨hrS, fun hm => hrV (h.symm.sub hm)⟩
  have hrcl : r ∈ closure (D.Kminus ⊤ {q} ∩ D.Jplus ⊤ (ψ '' S)) := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨z, ⟨hzO, hzA⟩, hzK⟩ := mem_closure_iff_nhds.1
      (h.sideN.dense r (Precausality.mem_Jminus_singleton.2 (D.le_refl trivial))) _
      (inter_mem hO (h.openN.mem_nhds hrA))
    exact ⟨z, hzO, h.monoN (Precausality.mem_Jminus_singleton.1 hrq) hzK, hzA.1⟩
  rw [← himg] at hrcl
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_ultrafilter.1 hrcl
  haveI : Nonempty M := ⟨p⟩
  have hex : ∀ᶠ z in (u : Filter N), ∃ x, x ∈ C.Kminus ⊤ {p} ∩ C.Jplus ⊤ S ∧ ψ x = z := hu
  obtain ⟨x, hx⟩ := hex.choice
  have hpass := Causality.Kminus_inter_Jplus_subset_of_causallyConvexIn h.convM h.sub (frontier_subset_closure hp)
  obtain ⟨x₀, hx₀, hx₀lim⟩ := (h.sideM.isCompact p).ultrafilter_le_nhds' (u.map x)
    (hx.mono fun z hz => ⟨hz.1.2, Causality.Kminus_subset_Jminus hz.1.1⟩)
  have hxlim : Tendsto x (u : Filter N) (𝓝 x₀) := hx₀lim
  have hψx : Tendsto (ψ ∘ x) (u : Filter N) (𝓝 r) :=
    (show Tendsto id (u : Filter N) (𝓝 r) from hlim).congr' (hx.mono fun z hz => hz.2.symm)
  rcases hsp ⟨hx₀.2, hx₀.1⟩ with hU | hxp
  · have h1 : Tendsto (ψ ∘ x) (u : Filter N) (𝓝 (ψ x₀)) :=
      (h.pair.continuousOn.continuousAt (U.isOpen.mem_nhds hU)).tendsto.comp hxlim
    exact hrV (tendsto_nhds_unique hψx h1 ▸ h.pair.mapsTo hU)
  · rw [mem_singleton_iff] at hxp
    subst hxp
    have hc' : Corresponds (U : Set M) ψ x₀ r := corresponds_of_tendsto (F := (u : Filter N))
      (tendsto_nhdsWithin_iff.2 ⟨hxlim, hx.mono fun z hz => hpass hz.1⟩) hψx
    exact hne (h.pair.eq_of_corresponds h.sideM h.sideN h.convM h.convN h.sub hp hq
      (h.pair.mem_frontier_of_corresponds hp hc') hpS hqS hrS hc hc').symm

end CorrSide

end CBG

end Causal
