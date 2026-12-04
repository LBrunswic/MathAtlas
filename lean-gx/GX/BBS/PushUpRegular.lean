import GX.BBS.AdSCoverStatic
import GX.BBS.ChronalNeighbours
import GX.BBS.PushOff
import GX.BTZ.LocalModel

/-!
# BBS § 6, push-up at the regular points of a singular AdS spacetime: every Causality extending the precausality of a singular `(−1)`-structure has push-up on its regular part; push-up when there is no singular point; `bbscor:bordgh` with no push-up hypothesis for targets without particles

Target `T-bbs-s6-pushup-regular` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N20 § 2 and N21 § 3; DEC-213, DEC-214, DEC-276 (a)). Source
`papers/bbs/legacy/labeled/colI_v1.tex` § 6 (l.2635–2647 for the corollary). No label of its own,
so nothing is marked: `bbscor:bordgh` is marked in `GX.BBS.BordGH` under DEC-276 (a), which carries
`D.LocallyPushUp`; here that hypothesis is discharged for targets without singular points.
Imports the strict `GX.BBS.AdSCoverStatic`, `GX.BBS.ChronalNeighbours`, `GX.BBS.PushOff` and
`GX.BTZ.LocalModel` (lean-causal only through them, DEC-33). **0 `sorry`**, standard axioms only.

> The proof is straightforward and left to the reader. (l.2646–2647, the proof of
> `bbscor:bordgh`, which uses push-up through « the past of `S⁺` » without naming it)

## Main declarations

* § 1 **`GX.pushUpOn_of_cover`**: push-up on a causally arc-connected open set `W` covered by open
  sets with push-up (the cover is of `W` only; lean-causal's `CausallyArcConnected.pushUp`,
  `lem:pushup_local`, is the case `W = ⊤`), with its first half `GX.lt_of_lt_of_le_of_coverOn`.
* § 2 **`GX.SingularChartStructure.IsIso.chartIso`** (every κ): an isomorphism `ψ` of singular
  κ-structures is a lean-causal chart isomorphism `Causal.ChartIso C D ψ` for every `C`, `D`
  extending the precausalities.
* § 3 **`GX.SingularChartStructure.exists_isIso_adsCover`** (κ = −1): at a regular point `x`, a
  chart `e` of `A` at `x` followed by the inverse of a local section of the covering
  `π : ũAdS₃ → X₋₁` (`isCoveringMap_adsCover`) is an isomorphism `A ⟶ adsCoverStructure` on an
  open set containing `x` and contained in `A.singᶜ` (the maximal atlas of `ũAdS₃` is the
  pull-back atlas, `maximalAtlas_adsCover`).
* § 4 **the statements** (κ = −1, every Causality `C` with `C.toPrecausality = A.precausality`):
  **`…exists_pushUpOn_of_notMem_sing`** (a regular `x` has an open `W ∋ x`, `W ⊆ A.singᶜ`, with
  `C.PushUpOn W` for every such `C`: `pushUpOn_of_chartIso` and `adsCoverCausality_pushUp`);
  **`…pushUpOn_regOpens`** (`C.PushUpOn A.regOpens`: push-up on the whole regular part, every open
  `U ⊆ M ∖ 𝓛`, by § 1 and causal arc-connectedness); **`…pushUp_of_sing_eq_empty`**
  (`A.sing = ∅ ⇒ C.PushUp`, through `pushUp_of_locallyPushUp`);
  **`…IsCauchyEmbeddingFor.bordgh_of_sing_eq_empty`** (`bbscor:bordgh` for a target `B` with
  `B.sing = ∅`, Hausdorff and second countable, `D` causal: no push-up and no chronal-neighbour
  hypothesis).
* § 5 instances: `GX.adsCover_pushUpRegular_instance` (`ũAdS₃`: its singular set empty, its
  Causality extending its precausality, push-up recovered by the chart route) and
  `GX.exists_singular_pushUpRegular_instance` (the elliptic local model `e(𝔢(L))` of cone angle
  `π` at κ = −1, `exists_isMassiveParticleStructure`, singular set non-empty: a regular point, its
  push-up neighbourhood, and push-up on the regular part for its § 6 Causality).

## Hypothesis checklist

| roadmap row (N20 § 2, N21 § 3) | here |
|---|---|
| a regular `x` of a singular κ-structure at κ = −1 | ✓ `x ∉ A.sing`, every singular `(−1)`-structure (no particle, manifold, Hausdorff or countability hypothesis) |
| « an open `W ∋ x` with `C.PushUpOn W` for every Causality `C` extending `A.precausality` » | ✓ `W` independent of `C`; generalised: `C.PushUpOn A.regOpens`, the whole regular part |
| corollary: `A.sing = ∅ ⇒ C.PushUp` | ✓ |
| corollary: `bbscor:bordgh` for targets without particles, no push-up hypothesis | ✓ `B.sing = ∅`; the chronal-neighbour hypothesis `hZ` is discharged too (`bordgh_of_isParticleStructure`, vacuous particle clause) |

## SCOPE (disclosed)

* **(a) Line points.** Push-up at a point of a singular line (`T-bbs-s6-pushup`) is not here; at a
  line point the chart route has no model with push-up (N20 § 3).
* **(b) Push-up on `A.regOpens` is relative to `A.regOpens` seen as a spacetime**: `U ⊆ M ∖ 𝓛`
  in `PushUpOn`; chains through singular points are not covered.
* **(c) No full instance of the bordgh corollary.** No Lean instance yet satisfies every
  hypothesis of `IsCauchyEmbeddingFor.bordgh_of_sing_eq_empty` at κ = −1: `ũAdS₃` is not globally
  hyperbolic, so it carries no Cauchy embedding, and only the new hypothesis `B.sing = ∅` is
  instantiated (`adsCoverStructure`). A full instance waits on a κ = −1 Cauchy embedding
  (`T-bbs-ads-domain-cauchy`, then `T-bbs-ads-cauchy-record`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.AdSCoverStatic`, `GX.BBS.ChronalNeighbours`, `GX.BBS.PushOff` and `GX.BTZ.LocalModel`.
-/

noncomputable section

open Set Filter Topology Relation

namespace GX

section Cover

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-- The first push-up form on `U ≤ W`, `W` causally arc-connected and covered by push-up sets. -/
theorem lt_of_lt_of_le_of_coverOn {ι : Type*} {W U : TopologicalSpace.Opens M}
    {O : ι → TopologicalSpace.Opens M} (h : C.CausallyArcConnectedOn W)
    (hcover : ∀ x ∈ W, ∃ i, x ∈ O i) (hO : ∀ i, C.PushUpOn (O i)) (hU : U ≤ W) {x y z : M}
    (hxy : C.lt U x y) (hyz : C.le U y z) : C.lt U x z := by
  have step : ∀ (w v : M), C.lt U x v → (∃ O' ∈ range O, C.le (U ⊓ O') v w) → C.lt U x w := by
    rintro w v hxv ⟨_, ⟨i, rfl⟩, hvw⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := (h U hU x v).2.1 hxv
    have hvN : γ 1 ∈ U ⊓ O i := C.le_mem_left hvw
    obtain ⟨l, u, hl, hu, hrel⟩ := hγ.rel 1 ⟨zero_le_one, le_rfl⟩ (U ⊓ O i) inf_le_left hvN
    have hmax : max l 0 < 1 := max_lt hl zero_lt_one
    obtain ⟨s, hs1, hs2⟩ := exists_between hmax
    have hl_s : l < s := (le_max_left _ _).trans_lt hs1
    have h0_s : 0 < s := (le_max_right _ _).trans_lt hs1
    have hv' : C.lt (U ⊓ O i) (γ s) (γ 1) :=
      hrel s ⟨h0_s.le, hs2.le⟩ 1 ⟨zero_le_one, le_rfl⟩ hl_s hs2 hu
    have hv'w : C.lt (U ⊓ O i) (γ s) w := ((hO i) (U ⊓ O i) inf_le_right).1 hv' hvw
    have hxv' : C.lt U (γ 0) (γ s) := hγ.lt_of_lt le_rfl h0_s hs2.le
    exact C.lt_trans hxv' (C.lt_mono inf_le_left hv'w)
  have hchain := ((Causal.Causality.CausallyArcConnectedOn.absolutelyMinimalOn h) (range O)
    (fun w hw => by obtain ⟨i, hi⟩ := hcover w hw; exact ⟨O i, mem_range_self i, hi⟩)
    U hU y z).1 hyz
  clear hyz
  induction hchain with
  | single hl => exact step _ _ hxy hl
  | tail _ hl ih => exact step _ _ ih hl

/-- **Push-up on a causally arc-connected open set `W` covered by open sets with push-up**: the
local form of lean-causal's `CausallyArcConnected.pushUp` (`lem:pushup_local`), the cover being
of `W` only. -/
theorem pushUpOn_of_cover {ι : Type*} {W : TopologicalSpace.Opens M}
    {O : ι → TopologicalSpace.Opens M} (h : C.CausallyArcConnectedOn W)
    (hcover : ∀ x ∈ W, ∃ i, x ∈ O i) (hO : ∀ i, C.PushUpOn (O i)) : C.PushUpOn W := by
  intro U hU x y z
  refine ⟨fun h₁ h₂ => lt_of_lt_of_le_of_coverOn h hcover hO hU h₁ h₂, fun h₁ h₂ => ?_⟩
  have h' : C.dual.CausallyArcConnectedOn W := Causal.Causality.dual_causallyArcConnectedOn.2 h
  have hO' : ∀ i, C.dual.PushUpOn (O i) := fun i => Causal.Causality.dual_pushUpOn.2 (hO i)
  exact lt_of_lt_of_le_of_coverOn (C := C.dual) h' hcover hO' hU h₂ h₁

end Cover

namespace SingularChartStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **An isomorphism of singular κ-structures is a chart isomorphism** (`Causal.ChartIso`, every
κ) of any Causalities `C`, `D` extending `A.precausality`, `B.precausality`: on every open
`U ⊆ ψ.source`, `x ≤_U y ↔ ψ x ≤_{ψ(U)} ψ y` and the same for `≪`. -/
theorem IsIso.chartIso {κ : ℝ} {A : SingularKStructure κ M} {B : SingularKStructure κ N}
    {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso B ψ) {C : Causal.Causality M}
    {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) : Causal.ChartIso C D ψ := by
  intro U hU x hx y hy
  have hUs : (U : Set M) ⊆ ψ.source := hU
  have himg : ((Causal.chartImage ψ U : TopologicalSpace.Opens N) : Set N) = ψ '' U := by
    show ψ '' (ψ.source ∩ U) = ψ '' U
    rw [inter_eq_right.2 hUs]
  have hmaps : MapsTo ψ U (Causal.chartImage ψ U) := fun w hw => by
    rw [himg]; exact mem_image_of_mem _ hw
  refine ⟨⟨fun h => (le_iff_of_toPrecausality hD _ _ _).2
      (hψ.transGen_curveJoin (isKInvariant_kle κ) hUs hmaps
        ((le_iff_of_toPrecausality hC U x y).1 h)), fun h => ?_⟩,
    ⟨fun h => (lt_iff_of_toPrecausality hD _ _ _).2
      (hψ.transGen_curveJoin (isKInvariant_klt κ) hUs hmaps
        ((lt_iff_of_toPrecausality hC U x y).1 h)), fun h => ?_⟩⟩
  · have h' := (le_iff_of_toPrecausality hD _ _ _).1 h
    rw [himg] at h'
    have := hψ.transGen_curveJoin_symm (isKInvariant_kle κ) hUs h'
    rw [ψ.left_inv (hUs hx), ψ.left_inv (hUs hy)] at this
    exact (le_iff_of_toPrecausality hC U x y).2 this
  · have h' := (lt_iff_of_toPrecausality hD _ _ _).1 h
    rw [himg] at h'
    have := hψ.transGen_curveJoin_symm (isKInvariant_klt κ) hUs h'
    rw [ψ.left_inv (hUs hx), ψ.left_inv (hUs hy)] at this
    exact (lt_iff_of_toPrecausality hC U x y).2 this

variable {A : SingularKStructure (-1) M}

/-- **A chart of a regular point lifted to `ũAdS₃`** (κ = −1): a chart `e` of `A` at `x` followed by
the inverse of a local section of `π : ũAdS₃ → X₋₁` is an isomorphism `A ⟶ adsCoverStructure` on
an open set containing `x`, inside the regular part. -/
theorem exists_isIso_adsCover {x : M} (hx : x ∉ A.sing) :
    ∃ ψ : OpenPartialHomeomorph M (AdSCover 2), x ∈ ψ.source ∧ ψ.source ⊆ A.singᶜ ∧
      A.IsIso adsCoverStructure ψ := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  obtain ⟨z, hz⟩ := surjective_adsCover (d := 2) (e x)
  obtain ⟨h, hzh, hh⟩ := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph z
  have hsrc : (e.trans h.symm).source ⊆ A.singᶜ := fun y hy => by
    rw [← A.support_eq]; exact mem_support.2 ⟨e, he, hy.1⟩
  refine ⟨e.trans h.symm, ⟨hxe, ?_⟩, hsrc, fun y hy => ?_, ?_⟩
  · show e x ∈ h.symm.source
    rw [OpenPartialHomeomorph.symm_source, ← hz, hh]
    exact h.map_source hzh
  · simp only [adsCoverStructure_sing, mem_empty_iff_false, false_iff]
    exact hsrc hy
  · intro y hy _ e₁ he₁ hye₁ e' he' hye'
    obtain ⟨g₁, hg₁⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e he) hye₁ hy.1
    have he'' : e' ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
      rw [← maximalAtlas_adsCover]; exact he'
    obtain ⟨g₂, hg₂⟩ := he'' _ hye'
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    filter_upwards [hg₁, ((e.trans h.symm).continuousAt hy).eventually hg₂,
      (e.trans h.symm).open_source.mem_nhds hy] with w hw1 hw2 hw3
    simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hw2
    have hcov : adsCover ((e.trans h.symm) w) = e w := by
      have hw3' : e w ∈ h.target := hw3.2
      rw [hh]
      exact h.right_inv hw3'
    rw [mul_smul, ← hw1, ← hcov, hw2, inv_smul_smul]

/-- **Local push-up at a regular point** (κ = −1, N20 § 2): a regular `x` has an open
neighbourhood `W ⊆ A.singᶜ` on which every Causality extending `A.precausality` has push-up. -/
theorem exists_pushUpOn_of_notMem_sing {x : M} (hx : x ∉ A.sing) :
    ∃ W : TopologicalSpace.Opens M, x ∈ W ∧ (W : Set M) ⊆ A.singᶜ ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality → C.PushUpOn W := by
  obtain ⟨ψ, hxψ, hs, hψ⟩ := exists_isIso_adsCover hx
  exact ⟨Causal.chartSource ψ, hxψ, hs, fun C hC => E0LM.pushUpOn_of_chartIso
    (hψ.chartIso hC (adsCoverStructure.regularCausality_toPrecausality _ _))
    adsCoverCausality_pushUp⟩

/-- **Push-up on the regular part** (κ = −1): every Causality extending `A.precausality` has
push-up in every open subset of `M ∖ 𝓛`. -/
theorem pushUpOn_regOpens {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) :
    C.PushUpOn A.regOpens := by
  have hW : ∀ x : A.regOpens, ∃ W : TopologicalSpace.Opens M, (x : M) ∈ W ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality → C.PushUpOn W := fun x => by
    obtain ⟨W, hxW, -, hWp⟩ := exists_pushUpOn_of_notMem_sing (A := A) x.2
    exact ⟨W, hxW, hWp⟩
  choose W hxW hWp using hW
  exact pushUpOn_of_cover ((causallyArcConnected hC).mono le_top)
    (fun x hx => ⟨⟨x, hx⟩, hxW _⟩) (fun i => hWp i C hC)

/-- **Push-up without singular points** (κ = −1): `A.sing = ∅` gives `C.PushUp` for every
Causality extending `A.precausality`. -/
theorem pushUp_of_sing_eq_empty (hA : A.sing = ∅) {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) : C.PushUp :=
  (causallyArcConnected hC).pushUp_of_locallyPushUp fun x => by
    obtain ⟨W, hxW, -, hW⟩ := exists_pushUpOn_of_notMem_sing (A := A) (x := x)
      (by rw [hA]; exact notMem_empty x)
    exact ⟨W, hxW, hW C hC⟩

variable {B : SingularKStructure (-1) N} {C : Causal.Causality M} {D : Causal.Causality N}
  {i : M → N} {S : Set M}

/-- **`bbscor:bordgh` for a target without particles, no push-up hypothesis** (κ = −1, DEC-276
(a)): the conclusion of `IsCauchyEmbeddingFor.bordgh` for `B.sing = ∅`, with `D.LocallyPushUp`
(`pushUp_of_sing_eq_empty`) and `i '' S ⊆ D.Zminus ∩ D.Zplus` (`bordgh_of_isParticleStructure`)
discharged. -/
theorem IsCauchyEmbeddingFor.bordgh_of_sing_eq_empty [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hB : B.sing = ∅) (hD : D.IsCausal) :
    frontier (range i) = bordPlus D (range i) ∪ bordMinus D (range i) ∧
      Disjoint (bordPlus D (range i)) (bordMinus D (range i)) ∧
      IsClosed (bordPlus D (range i)) ∧ IsClosed (bordMinus D (range i)) ∧
      B.IsAchronal (bordPlus D (range i)) ∧ B.IsAchronal (bordMinus D (range i)) ∧
      D.IsAchronal (bordPlus D (range i)) ∧ D.IsAchronal (bordMinus D (range i)) ∧
      B.IsEdgeless (bordPlus D (range i)) ∧ B.IsEdgeless (bordMinus D (range i)) ∧
      D.Iminus ⊤ (bordPlus D (range i)) ∩ D.Iplus ⊤ (bordMinus D (range i)) ⊆ range i ∧
      range i ∩ D.Iminus ⊤ (range i)ᶜ ⊆ D.Iminus ⊤ (bordPlus D (range i)) ∧
      range i ∩ D.Iplus ⊤ (range i)ᶜ ⊆ D.Iplus ⊤ (bordMinus D (range i)) :=
  h.bordgh_of_isParticleStructure (fun x hx => absurd hx (by rw [hB]; exact notMem_empty x)) hD
    (pushUp_of_sing_eq_empty hB h.2.2.1).locallyPushUp

end SingularChartStructure

open SingularChartStructure

/-- **Instance, regular**: `ũAdS₃` meets the hypotheses (no singular point, its Causality extends
its precausality), and the conclusions hold. -/
theorem adsCover_pushUpRegular_instance :
    adsCoverStructure.sing = ∅ ∧ adsCoverCausality.toPrecausality = adsCoverStructure.precausality ∧
      adsCoverCausality.PushUpOn adsCoverStructure.regOpens ∧ adsCoverCausality.PushUp :=
  ⟨rfl, rfl, pushUpOn_regOpens rfl, pushUp_of_sing_eq_empty rfl rfl⟩

/-- **Instance, singular**: the elliptic local model `e(𝔢(L))` of cone angle `π` at κ = −1, a
particle structure with singular points, has a regular point `x`; its § 6 Causality has push-up
on an open `W ∋ x` and on its whole regular part. -/
theorem exists_singular_pushUpRegular_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧ (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
      ∃ x, x ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        ∃ W : TopologicalSpace.Opens (Susp (BiSusp L)), x ∈ W ∧
          ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).PushUpOn W ∧
          ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).PushUpOn
            (Δ.liftedSusp.kSuspStructure (-1)).regOpens := by
  obtain ⟨L, _, C, Δ, hθ, h⟩ := exists_isMassiveParticleStructure
  obtain ⟨hA, x₀, hx₀⟩ := h (-1)
  have hP := hA.isParticleStructure
  obtain ⟨x, -, hx⟩ := hP.exists_notMem_sing isOpen_univ (mem_univ x₀)
  have hD := adsParticleCausality_toPrecausality (Δ.liftedSusp.kSuspStructure (-1)) hP
  obtain ⟨W, hxW, -, hW⟩ := exists_pushUpOn_of_notMem_sing hx
  exact ⟨L, inferInstance, C, Δ, hP, hθ, ⟨x₀, hx₀⟩, x, hx, W, hxW, hW _ hD, pushUpOn_regOpens hD⟩

end GX
