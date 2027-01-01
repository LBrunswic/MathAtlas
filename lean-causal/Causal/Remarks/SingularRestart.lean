import Causal.Remarks.SingularRestart.Germ
import Causal.CBG.SliceOrder
import Causal.Remarks.SingularPreGeometry

/-!
# The restart at a corresponding boundary point, for every singular flat spacetime

Programme target `T-loc-singular-restart` (layer 3), for `theo:CBG` (`ETT.tex:1884`) at the `E_{≥0}`-manifolds, massive and
BTZ lines together. **No label is marked.** Cited, `prop:Cauchy_non_max` — `ETT.tex:2178`:

> If there exists $(p,q)\in C$ with $J_{M_1}(\Sigma_1,p)\setminus\{p\}\subset j_1(N)$, then $N$ is not
> maximal among the common sub-extensions of $M_1$ and $M_2$.

Proved here is the enlargement at such a `p ∈ ∂U`, in the form of Sbierski 1309.7591, Theorem 3.6, for both directions of time: `U`
is contained strictly in a globally hyperbolic `U'` with the Cauchy surface `S`, and `ψ` extends to a morphism of `U'`. That `U'` is
again a common sub-extension, that is that this morphism is a Cauchy embedding in `N`, is not said here.

* **`massStr_geometry`**: the `Causal.CBG.KGeometry` of all `E_{≥0}`-manifolds, with no hypothesis.
* **`massStr_restart_future`**, **`massStr_restart_past`**: the fields `restart_future`, `restart_past` of
  `Causal.CBG.Geometry` for `massPreGeometry`, that is `RestartFuture` and `RestartPast` of `Causal.Remarks.SingularPreGeometry`,
  with no hypothesis left; at a regular, a massive or a BTZ point.

## The argument, in the future (the past is the same for the dual causality)

`ψ : U → N` is an injective morphism, `S ⊆ U` a Cauchy surface of `M`, `U`; `p ∈ ∂U` with `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`; `q` a
cluster point of `ψ` at `p`.

1. `J⁻(p) ∩ J⁺(S) ⊆ U ∪ {p}` (`Jminus_inter_Jplus_subset_of_frontier`). So the vertical line of a chart, just below `p`, is in
   `U`: the singular line, if `p` is singular (`exists_line`).
2. `ψ(b) → q` as `b → p` in `U ∩ J⁻(p)` (`CorrSide.tendsto`). In the past, at a BTZ point `p`, the points `b` just after `p` on
   the line are in `J⁺(p)` and not in `K⁺(p) = I⁺(p)`: they are limits of points of `I⁺(b) ⊆ I⁺(p)`.
3. `p` and `q` have the same type: `sing_α(N)` is closed; and the condition on `p` passes to `q`
   (`CorrSide.subset_of_spacelike`), so that `p` and `q` can be exchanged (`mem_sing_of_corresponds`).
4. In a chart at `p` and one at `q`, into the same model, `ψ` is near each point of the line one isometry, or one
   rotation-translation, the same along the line (`exists_const_along`). It sends `p` to `q`. This defines `φ` near `p`.
5. `φ = ψ` on `O ∩ U` strictly above `S`: this set is connected, for a box `O` over a disc inside `U` (`exists_box`), and
   morphisms are rigid (`IsMorOn.eqOn`).
6. The enlargement of `U` by the causal order (`PreGeometry.exists_restart_future_of_germ`).

The loop argument of the thesis at a BTZ point is not needed, nor `cor:ext_continue`, which follows from the restart.

## Hypothesis checklist

| field of `Causal.CBG.Geometry` | here |
|---|---|
| `M`, `N` Hausdorff, second countable, globally hyperbolic; `S` Cauchy in `M`, `U`; `ψ(S)` in `N`, `ψ(U)`; `ψ` injective | ✓ used |
| `M`, `N` connected; `U`, `ψ(U)` globally hyperbolic | carried by the field, not used |

## SCOPE (disclosed)

* `U' ∋ p` is proved and not in the field: `exists_restart_future`, `exists_restart_past`.
* `prop:Cauchy_non_max` itself, for Cauchy extensions, and `theo:CBG` are not stated here. For the printed `C`, which contains
  the pairs `(p, ψ p)` with `p ∈ U`, the proposition is false (`Causal.CBG.ett_cauchy_non_max_literal_false`); here
  `p ∈ ∂U`. The paper's proof is not the one followed: it uses `cor:model_corresponding` and `cor:ext_continue`, and Cauchy
  developments in the charts.
* Instances, at a BTZ line and at a massive line, future and past: `Causal.Remarks.SingularRestart.Example`. In all four
  `ψ` is the identity on `U`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace SingularRigid CBG

namespace SingularRestart

universe u

/-! ### The two sides of a common sub-development -/

section Restart

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [SecondCountableTopology M]
  [T2Space N] [SecondCountableTopology N] {s : massPreGeometry.{u}.Str M} {t : massPreGeometry.{u}.Str N}
  {U : Opens M} {ψ : M → N} {S : Set M}

omit [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] in
/-- **`ψ : U → ψ(U)` matches the two causalities.** -/
theorem isCorrPair [Nonempty M] (h : massPreGeometry.IsMor s t U ψ) (hinj : InjOn ψ U)
    (hA : (massPreGeometry.causality s).CausallyArcConnected) (hA' : (massPreGeometry.causality t).CausallyArcConnected)
    (hU : (massPreGeometry.causality s).CausallyConvexIn (U : Set M) ⊤)
    (hV : (massPreGeometry.causality t).CausallyConvexIn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl : Set N) ⊤) :
    IsCorrPair (massPreGeometry.causality s) (massPreGeometry.causality t) U
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) ψ (invFunOn ψ U) := by
  have hE := massPreGeometry_isEMorphismOn h
  have hE' := massPreGeometry_isEMorphismOn (massPreGeometry_laws.2.2.2.2.2.2.1 h hinj)
  have hl := hinj.leftInvOn_invFunOn
  have hmaps : MapsTo ψ U ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) := fun z hz => ⟨z, hz, rfl⟩
  refine
    { mapsTo := hmaps
      mapsTo_inv := fun y hy => invFunOn_mem hy
      leftInvOn := hl
      rightInvOn := fun y hy => invFunOn_eq hy
      continuousOn := hE.continuousOn
      continuousOn_inv := hE'.continuousOn
      le_iff := fun x hx y hy => ⟨fun hxy => ?_, fun hxy => ?_⟩
      lt_iff := fun x hx y hy => ⟨fun hxy => ?_, fun hxy => ?_⟩ }
  · exact (massPreGeometry.causality t).le_mono le_top (hE.map_le U _ le_rfl hmaps
      (Causality.le_of_causallyConvexIn_of_le hA hU subset_rfl le_top hx hy hxy))
  · have hV' := Causality.le_of_causallyConvexIn_of_le hA' hV subset_rfl le_top (hmaps hx) (hmaps hy) hxy
    have := hE'.map_le _ ⊤ le_rfl (fun _ _ => trivial) hV'
    rwa [hl hx, hl hy] at this
  · exact (massPreGeometry.causality t).lt_mono le_top (hE.map_lt U _ le_rfl hmaps
      (Causality.lt_of_causallyConvexIn hA hU hx hy hxy))
  · have hV' := Causality.lt_of_causallyConvexIn hA' hV (hmaps hx) (hmaps hy) hxy
    have := hE'.map_lt _ ⊤ le_rfl (fun _ _ => trivial) hV'
    rwa [hl hx, hl hy] at this

/-- **The two sides, in the future and in the past.** -/
theorem corrSide [Nonempty M] (h : massPreGeometry.IsMor s t U ψ) (hinj : InjOn ψ U)
    (hG : (massPreGeometry.causality s).GloballyHyperbolic) (hG' : (massPreGeometry.causality t).GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : (massPreGeometry.causality s).IsCauchySurface S)
    (hSU' : (massPreGeometry.causality s).IsCauchySurfaceOn U S)
    (hS' : (massPreGeometry.causality t).IsCauchySurface (ψ '' S))
    (hSV : (massPreGeometry.causality t).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) (ψ '' S)) :
    CorrSide (massPreGeometry.causality s) (massPreGeometry.causality t) U
        ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) ψ (invFunOn ψ U) S (massSing s 0) (massSing t 0) ∧
      CorrSide (massPreGeometry.causality s).dual (massPreGeometry.causality t).dual U
        ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) ψ (invFunOn ψ U) S ∅ ∅ := by
  have hA := massStr_a2Facts s hG
  have hA' := massStr_a2Facts t hG'
  have hU := Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hG.1 hA.causallyArcConnected le_top
    hSU hSU' hS
  have hV := Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hG'.1 hA'.causallyArcConnected le_top
    (show ψ '' S ⊆ ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl : Set N) from image_mono hSU) hSV hS'
  have hp := isCorrPair h hinj hA.causallyArcConnected hA'.causallyArcConnected hU hV
  have hac := hS.isAcausal_of_t1_secondCountable hA.causallyArcConnected
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hA.isClosed_isOpen hG hS
  obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := hA'.isClosed_isOpen hG' hS'
  exact
  ⟨{ pair := hp
     sideM := hA.kSide hG hS
     sideN := hA'.kSide hG' hS'
     monoM := fun _ _ hxy => hA.kPastDense.Kminus_subset_of_le hG.1 hA.pushUp hA.stronglyTarentinPast
       hA.chronalPastEmpty hA.kPast hxy
     monoN := fun _ _ hxy => hA'.kPastDense.Kminus_subset_of_le hG'.1 hA'.pushUp hA'.stronglyTarentinPast
       hA'.chronalPastEmpty hA'.kPast hxy
     convM := hU
     convN := hV
     sub := hSU
     acausal := fun x y hx hy hxy => hac x hx y hy hxy
     openM := h2
     openN := h2'
     closedM := h1
     closedN := h1' },
   { pair := hp.dual
     sideM := hA.kSide_dual hG hS
     sideN := hA'.kSide_dual hG' hS'
     monoM := fun _ _ hxy => hA.stronglyTarentinFuture.Kplus_subset_of_le hA.pushUp hxy
     monoN := fun _ _ hxy => hA'.stronglyTarentinFuture.Kplus_subset_of_le hA'.pushUp hxy
     convM := Causality.dual_causallyConvexIn.2 hU
     convN := Causality.dual_causallyConvexIn.2 hV
     sub := hSU
     acausal := fun x y hx hy hxy => (hac y hy x hx hxy).symm
     openM := h4
     openN := h4'
     closedM := h3
     closedN := h3' }⟩

/-- **The restart in the future**, with `p ∈ U'`. -/
theorem exists_restart_future (h : massPreGeometry.IsMor s t U ψ) (hinj : InjOn ψ U)
    (hG : (massPreGeometry.causality s).GloballyHyperbolic) (hG' : (massPreGeometry.causality t).GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : (massPreGeometry.causality s).IsCauchySurface S)
    (hSU' : (massPreGeometry.causality s).IsCauchySurfaceOn U S)
    (hS' : (massPreGeometry.causality t).IsCauchySurface (ψ '' S))
    (hSV : (massPreGeometry.causality t).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) (ψ '' S)) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M))
    (hsp : (massPreGeometry.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩
      (massPreGeometry.causality s).Jplus ⊤ S = {p}) (hq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), p ∈ U' ∧ U < U' ∧ massPreGeometry.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (massPreGeometry.causality s).GloballyHyperbolicOn U' ∧
      (massPreGeometry.causality s).IsCauchySurfaceOn U' S := by
  haveI : Nonempty M := ⟨p⟩
  have hA := massStr_a2Facts s hG
  have hside := (corrSide h hinj hG hG' hSU hS hSU' hS' hSV).1
  have hpS := (hsp.symm.subset (mem_singleton p)).2
  have hsub := Causality.Jminus_inter_Jplus_subset_of_frontier hA.causallyArcConnected hG.1 hSU hsp.subset
  letI := s.1; letI := t.1
  obtain ⟨O, φ, hpO, hφ, heq⟩ := exists_germ hside (chartsVert (isAtlas_massPreGeometry s))
    (chartsVert (isAtlas_massPreGeometry t)) s.2 t.2 h (massPreGeometry_laws.2.2.2.2.2.2.1 h hinj) hp hpS hsub
    (corresponds_iff_mapClusterPt.2 hq)
  exact massPreGeometry.exists_restart_future_of_germ massPreGeometry_laws.1 massPreGeometry_laws.2.1
    massPreGeometry_laws.2.2.2.2.1 hG hA.tarentin hA.causallyArcConnected h hSU hS hSU'
    (hA.isCompact_Jplus_inter_Jminus S hS) (hA.isCompact_Jminus_inter_Jplus S hS) hp hsp hpO hφ heq

/-- **The restart in the past**, with `p ∈ U'`. -/
theorem exists_restart_past (h : massPreGeometry.IsMor s t U ψ) (hinj : InjOn ψ U)
    (hG : (massPreGeometry.causality s).GloballyHyperbolic) (hG' : (massPreGeometry.causality t).GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : (massPreGeometry.causality s).IsCauchySurface S)
    (hSU' : (massPreGeometry.causality s).IsCauchySurfaceOn U S)
    (hS' : (massPreGeometry.causality t).IsCauchySurface (ψ '' S))
    (hSV : (massPreGeometry.causality t).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn h).imageOpens U le_rfl) (ψ '' S)) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M))
    (hsp : (massPreGeometry.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩
      (massPreGeometry.causality s).Jminus ⊤ S = {p}) (hq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), p ∈ U' ∧ U < U' ∧ massPreGeometry.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (massPreGeometry.causality s).GloballyHyperbolicOn U' ∧
      (massPreGeometry.causality s).IsCauchySurfaceOn U' S := by
  haveI : Nonempty M := ⟨p⟩
  have hA := massStr_a2Facts s hG
  have hside := (corrSide h hinj hG hG' hSU hS hSU' hS' hSV).2
  have hpS := (hsp.symm.subset (mem_singleton p)).2
  have hsub := Causality.Jminus_inter_Jplus_subset_of_frontier (C := (massPreGeometry.causality s).dual)
    (Causality.dual_causallyArcConnectedOn.2 hA.causallyArcConnected) (Causality.dual_isCausal.2 hG.1) hSU hsp.subset
  letI := s.1; letI := t.1
  obtain ⟨O, φ, hpO, hφ, heq⟩ := exists_germ hside (chartsVert_dual (isAtlas_massPreGeometry s))
    (chartsVert_dual (isAtlas_massPreGeometry t)) s.2 t.2 h (massPreGeometry_laws.2.2.2.2.2.2.1 h hinj) hp hpS hsub
    (corresponds_iff_mapClusterPt.2 hq)
  exact massPreGeometry.exists_restart_past_of_germ massPreGeometry_laws.1 massPreGeometry_laws.2.1
    massPreGeometry_laws.2.2.2.2.1 hG hA.tarentin hA.causallyArcConnected h hSU hS hSU'
    (hA.isCompact_Jplus_inter_Jminus S hS) (hA.isCompact_Jminus_inter_Jplus S hS) hp hsp hpO hφ heq

end Restart

/-! ### The fields of `Causal.CBG.Geometry` -/

/-- **The field `restart_future` of `Causal.CBG.Geometry` for the `E_{≥0}`-structures.** -/
theorem massStr_restart_future : RestartFuture.{u} := by
  intro M N _ _ _ _ _ _ _ _ s t U ψ S h hinj hG hG' _ _ hSU hS hSU' hS' hSV p q hp hsp hq
  obtain ⟨U', ψ', -, h1⟩ := exists_restart_future h hinj hG hG' hSU hS hSU' hS' hSV hp hsp hq
  exact ⟨U', ψ', h1⟩

/-- **The field `restart_past` of `Causal.CBG.Geometry` for the `E_{≥0}`-structures.** -/
theorem massStr_restart_past : RestartPast.{u} := by
  intro M N _ _ _ _ _ _ _ _ s t U ψ S h hinj hG hG' _ _ hSU hS hSU' hS' hSV p q hp hsp hq
  obtain ⟨U', ψ', -, h1⟩ := exists_restart_past h hinj hG hG' hSU hS hSU' hS' hSV hp hsp hq
  exact ⟨U', ψ', h1⟩

/-- **The `E_{≥0}`-structures are a `Causal.CBG.KGeometry`**, so a `Causal.CBG.Geometry`: `massGeometry` with its two restarts proved. -/
noncomputable def massStr_geometry : CBG.KGeometry.{u} := massGeometry massStr_restart_future massStr_restart_past

end SingularRestart

end Causal
