import GX.BTZ.CommonRegIso
import GX.BTZ.CauchyEasy
import GX.BTZ.SurfaceGroupNonMetabelian
import GX.BTZ.BluntSpear
import Causal.Flat.Abel

/-!
# btz § 6: the holonomy is injective, without a citation; and it is not for `s = 0`

Target `T-btz-hol-injective` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77 § 6).
`papers/btz/legacy/labeled/BTZ_1.tex`, the proof of the main theorem, l.1650–1655. The row
`btzthm:princ` is certified in `GX/BTZ/Headline.lean`; this file has one step of its proof, « the holonomy map […] is
injective », for which the paper cites Remark 4.19 of Barbot 2004. The remark is not used here.

* **§ 2, the injectivity.** `GX.BTZHolInj.hol_injective`: two `𝔼₀`-manifolds `M`, `N` (connected,
  globally hyperbolic, Cauchy-compact, Cauchy-maximal, each with a BTZ line, `π₁(Reg M)` not
  metabelian), an isomorphism `θ : π₁(Reg M) ≃* π₁(Reg N)` and holonomies with `ρ'(θγ) = g ρ(γ) g⁻¹`
  for one `g ∈ Isom(𝐌³)`. Then there is a homeomorphism `F : M ≃ₜ N`, an `𝔼₀`-morphism both ways,
  which keeps the causal and the chronological orders (so the time orientation), and a lift `L` of
  `F` to the universal covers of the regular parts with `L ∘ γ = θ(γ) ∘ L` and `𝒟' ∘ L = g ∘ 𝒟`.
  `GX.BTZHolInj.hol_injective_marked`: the same with two markings `μ`, `μ'` of the regular parts by
  the surface group of l.1140, `2g − 2 + s > 0` and `s > 0`; the lines and « not metabelian » are
  deduced. `GX.BTZHolInj.hol_injective_iff`: with the converse, which needs none of the hypotheses
  (`GX.BTZHolInj.hol_conj_of_isE0Mor`).
* **§ 3, § 4, `s = 0`.** `GX.BTZHolInj.hol_not_injective_of_cocompact`: for `Γ` which fixes the
  origin and acts freely and properly on the hyperboloid with compact quotient, not metabelian (the
  group of a closed surface of genus `≥ 2`), `P = Γ∖I⁺(0)` and `Q = Γ∖I⁻(0)`, read as
  `𝔼₀`-manifolds, are globally hyperbolic, Cauchy-compact, Cauchy-maximal, have the same holonomy
  through an isomorphism of the deck groups, and there is no `𝔼₀`-morphism `P → Q` at all. So all
  the hypotheses of `hol_injective` hold except the BTZ lines, and its conclusion fails. For the
  theorem of l.1648, which says « can be identified », see SCOPE (e).

> By Corollary cor:common_reg, the map `M_{g,s}(𝔼₀) → M_{g,s}(𝔼)` (Reg) is injective and, as a direct
> consequence of Remark 4.19 of [barbot_globally_2004], the holonomy map `M_{g,s}(𝔼) → T𝒯_{g,s}` is
> injective. Then so is the composition of the two (l.1652–1655)

## The proof

`GX.btz_uniformization_regFuture` gives, for `(g ∘ 𝒟, g ρ g⁻¹)` and `(𝒟', ρ')`, injective
developing maps with the same image `Ω⁺(Λ)`, `Λ` the limit set of the common group. This is where
the BTZ line is used: without it the image is `Ω⁺(Λ)` or `Ω⁻(Λ)`, and § 4 has the two cases for one
group. Then `𝒟'⁻¹ ∘ g𝒟` descends to an isometry `Reg M → Reg N` (`exists_isometry_of_range_eq`),
which extends to `M → N` by `GX.BTZCommonRegIso.common_reg_of_isometry`.

For `s = 0`: `Ω(ℋ) = I⁺(0)` and `Ω(−ℋ) = I⁻(0)` (`omegaS_hyp`, `omegaS_neg_hyp`); the quotients are
globally hyperbolic (`Causal.Flat.Lox.bcor_loxo_proper_both`), `Γ∖(±ℋ)` is a Cauchy surface (lemma K
of lean-causal), they are absolutely maximal among the flat spacetimes, and an `𝔼₀`-manifold which
extends them has no BTZ line, since it would meet `Γ∖(±ℋ)`. A morphism `P → Q` lifts to a `g`
of `Isom(𝐌³)` with `g(I⁺(0)) ⊆ I⁻(0)`: impossible, `g` keeps the future direction.

## Hypothesis checklist (`hol_injective`, `hol_injective_marked`)

| paper | here |
|---|---|
| `𝔼₀`-manifolds (Hausdorff, second countable, l.261) | ✓ carried, in the charted class of `GX/BTZ` |
| homeomorphic to `Σ × ℝ`, `Σ` closed (l.1648) | ⚠ weakened: connected, with a compact `C¹` spacelike Cauchy surface (l.227 in the reading of DEC-107, that of the uniformization) |
| globally hyperbolic, Cauchy-maximal | ✓ carried |
| exactly `s` marked singular lines | ⚠ weakened: one line in `M`, one in `N`, and nothing asks that the `cⱼ` turn around distinct lines; ⚠ added: `s > 0`, needed (§ 4) |
| `2 − 2g − s < 0` (l.1648) | ✓ `0 < 2g − 2 + s` in the marked form; weakened to « not metabelian » in `hol_injective`, asked of `M` only |
| the marking by `Σ* × ℝ` (l.1651) | read on `π₁`: an isomorphism of the deck groups of the universal covers of the regular parts; in the marked form isomorphisms from the group of l.1140, each `cⱼ` sent to a loop around a line |
| the same point of `T𝒯_{g,s}` | ✓ holonomies conjugate in `Isom₀(𝐌³)`, not only equal; for any developing pairs. L.1166–1168 do not name the group of the conjugation; under `−1 ∉ Isom₀(𝐌³)` the classes of `(ρ_L, τ)` and `(ρ_L, −τ)` would be one |
| Barbot 2004, Remark 4.19 | ✓ not used, not assumed |

## Instances

* `GX.BTZHolInj.hol_injective_inner`: `N = M`, `θ` the conjugation by a deck transformation `δ`,
  `g = ρ(δ)`, `L = δ` is a solution; it is not the case `θ = 1`.
* All the hypotheses on `M` at once, a marking included: `GX.SurjConstruct.exists_level_two`, `(g, s) = (0, 3)`, from
  the level 2 subgroup of `PSL₂(ℤ)`. By hand, this is the only class for `(0, 3)`, up to the sense of the `cⱼ`:
  `T𝒯_{0,3}` is a point. For each admissible `ρ`, `s ≥ 1`: `GX.SurjConstruct.exists_of_isAdmissible`; that there are
  some with `ρ` not conjugate to a linear one, `(1, 1)` or `(0, 4)`, with a tangent cocycle, is by hand.
* Another: `GX.LevelFour.exists_level_four_maximal`, an `𝔼₀`-manifold of the printed class (`GX/BTZ/E0Class.lean`),
  connected, globally hyperbolic, Cauchy-compact, Cauchy-maximal, with six BTZ lines and `π₁(Reg M)` not
  metabelian: the hypotheses of `hol_injective` on `M`. No marking of it is given.
* `IsCocompactFuchsian`: `GX.CocompactFuchsian.isCocompactFuchsian`, a group of integral matrices
  (SCOPE (c)).

## SCOPE (disclosed)

* (a) The deformation space and `T𝒯_{g,s}` are not defined here; for the first, and for the classes of
  representations in place of the second, see `GX/BTZ/DeformationSpace.lean`. The statement
  is the injectivity on representatives: conjugate holonomies through the marking give an
  isomorphism which carries one marking to the other on `π₁`. That markings with the same action on
  `π₁` are homotopic is not stated, nor that `F` sends the line of `μ(cⱼ)` to that of `μ'(cⱼ)`:
  that is `GX.DeformationSpace.MarkedMfd.IsIso.image_line`.
* (b) The BTZ line of `N` is a hypothesis, as in the paper (`s` lines in both); it is not deduced
  from that of `M`.
* (c) `hol_not_injective_of_cocompact` is for every `Γ` with `IsCocompactFuchsian Γ`. One such `Γ`
  is in `GX/BTZ/CocompactFuchsian.lean`, not imported: the integral matrices that preserve
  `x² + y² − 3t²` and the future and are `1` modulo 3; `GX.CocompactFuchsian.hol_not_injective` is this
  theorem for it, without hypothesis. There too, for every such `Γ`: `P` and `Q` are homeomorphic to
  `Σ × ℝ`, `Σ = Γ∖ℋ` a closed connected surface. That `Σ` is orientable, and its genus, are by hand.
* (d) `no_isLocalIsometry_future_past` and `same_hol_no_isE0Mor` need no hypothesis on `Γ` besides
  the quotients; the trivial group satisfies them.
* (e) For `s = 0` the Lean refutes the injectivity of the map of the proof (l.1652–1655). L.1648 names
  no map. By hand: with no line, `M` is `Γ∖Ω⁺` or `Γ∖Ω⁻`, and each class of admissible
  representations gives one of each, so the deformation space is two copies of `T𝒯_{g,0}`, not
  connected when each copy is open; only a bijection of sets with no geometric meaning is left.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned
in `lake-manifest.json`.
-/

namespace GX

open Set Function TopologicalSpace Filter Topology
open E0CBG E0Spear

namespace BTZHolInj

/-! ## § 1 Two flat spacetimes with the same developed image and the same holonomy -/

section FlatPart

open Causal.Flat

variable {P Q : FlatSpacetime.{0} 2} {p₀ : P} {q₀ : Q}
  {D : Causal.UniversalCover P p₀ → Causal.Minkowski 2}
  {ρ : Causal.Deck (Causal.UniversalCover.proj P p₀) →* isom 2}
  {D' : Causal.UniversalCover Q q₀ → Causal.Minkowski 2}
  {ρ' : Causal.Deck (Causal.UniversalCover.proj Q q₀) →* isom 2}

/-- A developing map is a local isometry of the universal cover. -/
theorem isLocalIsometry_dev (hpair : IsDevelopingPair p₀ D ρ) :
    letI := flatCoverChartedSpace 2 P p₀
    IsLocalIsometry 2 D := by
  letI := flatCoverChartedSpace 2 P p₀
  exact isLocalIsometry_iff_eventually.2 ⟨hpair.gx.1, hpair.gx.2⟩

/-- **A change of developing pair**: with `(𝒟, ρ)`, `(g ∘ 𝒟, g ρ g⁻¹)` is a developing pair for
every `g ∈ Isom(𝐌³)`. -/
theorem isDevelopingPair_conj (hpair : IsDevelopingPair p₀ D ρ) (g : isom 2) :
    IsDevelopingPair p₀ (fun z => g • D z) ((MulAut.conj g).toMonoidHom.comp ρ) := by
  letI := flatCoverChartedSpace 2 P p₀
  refine ⟨?_, fun γ z => ?_⟩
  · have h := (isIsometricEmbedding_smul g).1.comp (isLocalIsometry_dev hpair)
    exact ⟨h.1, (isLocalIsometry_iff_eventually.1 h).2⟩
  · simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, comp_apply, MulAut.conj_apply,
      hpair.equiv, mul_smul, inv_smul_smul]

/-- **Two isometries of `𝐌³` that agree along an open map are equal.** -/
theorem isom_eq_of_smul_dev {X : Type*} [TopologicalSpace X] [Nonempty X]
    {E : X → Causal.Minkowski 2} (hE : IsOpenMap E) {g h : isom 2}
    (hgh : ∀ x, g • E x = h • E x) : g = h := by
  refine BTZAdm.isom_eq_of_eqOn hE.isOpen_range (range_nonempty E) ?_
  rintro _ ⟨x, rfl⟩
  exact hgh x

/-- **Same developed image and same holonomy ⇒ isometric** (flat spacetimes): if `𝒟` and `𝒟'` are
injective with the same image and `ρ' ∘ θ = ρ` for an isomorphism `θ` of the deck groups, then
`𝒟'⁻¹ ∘ 𝒟` is a homeomorphism of the universal covers, equivariant for `θ`, and descends to an
isometry `P → Q`. -/
theorem exists_isometry_of_range_eq (hpair : IsDevelopingPair p₀ D ρ)
    (hpair' : IsDevelopingPair q₀ D' ρ') (hD : Injective D) (hD' : Injective D')
    (hr : range D = range D')
    (θ : Causal.Deck (Causal.UniversalCover.proj P p₀) ≃*
      Causal.Deck (Causal.UniversalCover.proj Q q₀))
    (hθ : ∀ γ, ρ' (θ γ) = ρ γ) :
    ∃ (L : Causal.UniversalCover P p₀ ≃ₜ Causal.UniversalCover Q q₀) (f : P → Q),
      IsIsometricEmbedding 2 f ∧ Surjective f ∧
      (∀ z, D' (L z) = D z) ∧ (∀ γ z, L (γ.1 z) = (θ γ).1 (L z)) ∧
      ∀ z, f (Causal.UniversalCover.proj P p₀ z) = Causal.UniversalCover.proj Q q₀ (L z) := by
  letI := flatCoverChartedSpace 2 P p₀
  letI := flatCoverChartedSpace 2 Q q₀
  haveI := locPathConnectedSpace_of_flat 2 P
  haveI : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  haveI := locPathConnectedSpace_of_flat 2 Q
  haveI : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hDl : IsLocalIsometry 2 D := isLocalIsometry_dev hpair
  have hDl' : IsLocalIsometry 2 D' := isLocalIsometry_dev hpair'
  have hDe : IsOpenEmbedding D := IsIsometricEmbedding.isOpenEmbedding ⟨hDl, hD⟩
  have hDe' : IsOpenEmbedding D' := IsIsometricEmbedding.isOpenEmbedding ⟨hDl', hD'⟩
  set L : Causal.UniversalCover P p₀ ≃ₜ Causal.UniversalCover Q q₀ :=
    (hDe.toHomeomorph.trans (Homeomorph.setCongr hr)).trans hDe'.toHomeomorph.symm with hL
  have hDL : ∀ z, D' (L z) = D z := fun z =>
    congrArg Subtype.val (hDe'.toHomeomorph.apply_symm_apply
      ((hDe.toHomeomorph.trans (Homeomorph.setCongr hr)) z))
  have heq : ∀ γ z, L (γ.1 z) = (θ γ).1 (L z) := fun γ z => hD' (by
    rw [hDL, hpair.equiv, hpair'.equiv, hDL, hθ])
  have hLl : IsLocalIsometry 2 L :=
    IsLocalIsometry.of_comp_left ⟨hDl', hD'⟩ (by
      rw [show D' ∘ L = D from funext hDL]; exact hDl)
  have hqs : Surjective (Causal.UniversalCover.proj P p₀) := Causal.UniversalCover.proj_surjective
  have hqs' : Surjective (Causal.UniversalCover.proj Q q₀) := Causal.UniversalCover.proj_surjective
  set f : P → Q := fun x => Causal.UniversalCover.proj Q q₀ (L (surjInv hqs x)) with hf
  have key : ∀ z, f (Causal.UniversalCover.proj P p₀ z) = Causal.UniversalCover.proj Q q₀ (L z) := by
    intro z
    obtain ⟨γ, hγ⟩ := UniversalCover.exists_deck_apply_eq z
      (surjInv hqs (Causal.UniversalCover.proj P p₀ z))
      (surjInv_eq hqs (Causal.UniversalCover.proj P p₀ z)).symm
    simp only [hf]
    rw [← hγ, heq, proj_deck_apply]
  have hfl : IsLocalIsometry 2 f :=
    (isLocalIsometry_flatCover_proj p₀).of_comp_right hqs (by
      rw [show f ∘ Causal.UniversalCover.proj P p₀ = Causal.UniversalCover.proj Q q₀ ∘ L from
        funext key]
      exact (isLocalIsometry_flatCover_proj q₀).comp hLl)
  refine ⟨L, f, ⟨hfl, fun x x' hxx' => ?_⟩, fun y => ?_, hDL, heq, key⟩
  · obtain ⟨z, rfl⟩ := hqs x
    obtain ⟨z', rfl⟩ := hqs x'
    rw [key, key] at hxx'
    obtain ⟨δ, hδ⟩ := UniversalCover.exists_deck_apply_eq (L z) (L z') hxx'
    obtain ⟨γ, rfl⟩ := θ.surjective δ
    rw [← heq] at hδ
    rw [← L.injective hδ, proj_deck_apply]
  · obtain ⟨w, rfl⟩ := hqs' y
    exact ⟨Causal.UniversalCover.proj P p₀ (L.symm w), by rw [key, L.apply_symm_apply]⟩

/-- **The converse**: a local isometry `f` of flat spacetimes covered by a continuous map `L` of the
universal covers which is equivariant for a homomorphism `θ` of the deck groups conjugates the
holonomies: `𝒟' ∘ L = g ∘ 𝒟` and `ρ' ∘ θ = g ρ g⁻¹` for one `g ∈ Isom(𝐌³)`. -/
theorem exists_conj_of_lift (hpair : IsDevelopingPair p₀ D ρ) (hpair' : IsDevelopingPair q₀ D' ρ')
    {f : P → Q} (hf : IsLocalIsometry 2 f)
    {L : Causal.UniversalCover P p₀ → Causal.UniversalCover Q q₀} (hLc : Continuous L)
    (hL : ∀ z, f (Causal.UniversalCover.proj P p₀ z) = Causal.UniversalCover.proj Q q₀ (L z)) :
    ∃ g : isom 2, (∀ z, D' (L z) = g • D z) ∧
      ∀ θ : Causal.Deck (Causal.UniversalCover.proj P p₀) →
          Causal.Deck (Causal.UniversalCover.proj Q q₀),
        (∀ γ z, L (γ.1 z) = (θ γ).1 (L z)) → ∀ γ, ρ' (θ γ) = g * ρ γ * g⁻¹ := by
  letI := flatCoverChartedSpace 2 P p₀
  letI := flatCoverChartedSpace 2 Q q₀
  haveI := locPathConnectedSpace_of_flat 2 P
  haveI : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hDl : IsLocalIsometry 2 D := isLocalIsometry_dev hpair
  have hDl' : IsLocalIsometry 2 D' := isLocalIsometry_dev hpair'
  have hLl : IsLocalIsometry 2 L := by
    refine IsLocalIsometry.of_comp_left_of_continuous (isLocalIsometry_flatCover_proj q₀) hLc ?_
    rw [show Causal.UniversalCover.proj Q q₀ ∘ L = f ∘ Causal.UniversalCover.proj P p₀ from
      funext fun z => (hL z).symm]
    exact hf.comp (isLocalIsometry_flatCover_proj p₀)
  have hloc : ∀ x, ∃ g : isom 2, ∀ᶠ y in 𝓝 x, D' (L y) = g • D y := by
    intro x
    obtain ⟨g₁, h₁⟩ := (isLocalIsometry_iff_eventually.1 (hDl'.comp hLl)).2 x
    obtain ⟨g₂, h₂⟩ := (isLocalIsometry_iff_eventually.1 hDl).2 x
    refine ⟨g₁ * g₂⁻¹, ?_⟩
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    have e₁ : D' (L y) = g₁ • chartAt (Causal.Minkowski 2) x y := hy₁
    have e₂ : D y = g₂ • chartAt (Causal.Minkowski 2) x y := hy₂
    rw [e₁, e₂, mul_smul, inv_smul_smul]
  haveI : Nonempty (Causal.UniversalCover P p₀) := ⟨Causal.UniversalCover.base p₀⟩
  obtain ⟨g, hg'⟩ := exists_isom_eq_of_locally (hDl'.comp hLl).isOpenMap hloc
  have hg : ∀ z, D' (L z) = g • D z := hg'
  refine ⟨g, hg, fun θ hθ γ => ?_⟩
  refine isom_eq_of_smul_dev (hDl'.comp hLl).isOpenMap fun z => ?_
  simp only [comp_apply]
  rw [← hpair'.equiv, ← hθ, hg, hpair.equiv, hg, mul_smul, mul_smul, inv_smul_smul]

end FlatPart

/-! ## § 2 The injectivity of the holonomy -/

section Main

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid]
variable {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [SecondCountableTopology N]
  [ChartedSpace E0Y N] [HasGroupoid N e0Groupoid]

omit [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
  [SecondCountableTopology N] in
/-- **An isomorphism of `𝔼₀`-manifolds keeps the time orientation**: a homeomorphism which is an
`𝔼₀`-morphism preserves and reflects the causal and the chronological orders. -/
theorem rel_iff_of_isE0Mor (F : M ≃ₜ N) (hF : IsE0Mor F univ) (hF' : IsE0Mor F.symm univ)
    (x y : M) :
    ((CE M).le ⊤ x y ↔ (CE N).le ⊤ (F x) (F y)) ∧
      ((CE M).lt ⊤ x y ↔ (CE N).lt ⊤ (F x) (F y)) := by
  have hE : Causal.IsEMorphismOn (CE M) (CE N) ⊤ F :=
    Causal.CBG.isEMorphismOn_of_liftPropOn E0.chartIso_mem_e0Groupoid
      E0.absolutelyMinimalOn_YBTZ hF
  have hE' : Causal.IsEMorphismOn (CE N) (CE M) ⊤ F.symm :=
    Causal.CBG.isEMorphismOn_of_liftPropOn E0.chartIso_mem_e0Groupoid
      E0.absolutelyMinimalOn_YBTZ hF'
  refine ⟨⟨fun h => hE.map_le ⊤ ⊤ le_rfl (mapsTo_univ _ _) h, fun h => ?_⟩,
    ⟨fun h => hE.map_lt ⊤ ⊤ le_rfl (mapsTo_univ _ _) h, fun h => ?_⟩⟩
  · simpa using hE'.map_le ⊤ ⊤ le_rfl (mapsTo_univ _ _) h
  · simpa using hE'.map_lt ⊤ ⊤ le_rfl (mapsTo_univ _ _) h

/-- **The holonomy is injective** (l.1652–1655), Barbot's Remark 4.19 not used: `M`, `N` globally
hyperbolic, Cauchy-compact, Cauchy-maximal `𝔼₀`-manifolds with a BTZ line, `π₁(Reg M)` not
metabelian, whose holonomies are conjugate by `g ∈ Isom(𝐌³)` through an isomorphism `θ` of the deck
groups. Then there is an isomorphism `F : M → N` of `𝔼₀`-manifolds, which keeps the time
orientation, and a lift `L` to the universal covers of the regular parts, equivariant for `θ`, with
`𝒟' ∘ L = g ∘ 𝒟`. -/
theorem hol_injective (hGM : (CE M).GloballyHyperbolic) (hGN : (CE N).GloballyHyperbolic)
    (hKM : ∃ S : Set M, E0Surgery.IsE0C1SpacelikeCauchy M S)
    (hKN : ∃ S : Set N, E0Surgery.IsE0C1SpacelikeCauchy N S)
    (hCM : IsE0CauchyMaximal M) (hCN : IsE0CauchyMaximal N)
    (hsM : (Causal.CBG.chartedSing e0SingY M 0).Nonempty)
    (hsN : (Causal.CBG.chartedSing e0SingY N 0).Nonempty)
    (x₀ : e0RegMFlat M) (y₀ : e0RegMFlat N)
    (hnm : ¬IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀)))
    (D : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.Minkowski 2)
    (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* Causal.Flat.isom 2)
    (hpair : Causal.Flat.IsDevelopingPair x₀ D ρ)
    (D' : Causal.UniversalCover (e0RegMFlat N) y₀ → Causal.Minkowski 2)
    (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀) →* Causal.Flat.isom 2)
    (hpair' : Causal.Flat.IsDevelopingPair y₀ D' ρ')
    (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) ≃*
      Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀))
    (g : Causal.Flat.isom 2) (hθ : ∀ γ, ρ' (θ γ) = g * ρ γ * g⁻¹) :
    ∃ (F : M ≃ₜ N) (L : Causal.UniversalCover (e0RegMFlat M) x₀ ≃ₜ
        Causal.UniversalCover (e0RegMFlat N) y₀),
      IsE0Mor F univ ∧ IsE0Mor F.symm univ ∧
      (∀ x y, ((CE M).le ⊤ x y ↔ (CE N).le ⊤ (F x) (F y)) ∧
        ((CE M).lt ⊤ x y ↔ (CE N).lt ⊤ (F x) (F y))) ∧
      (∀ z, F (E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ z)) =
        E0Surgery.regVal N (Causal.UniversalCover.proj (e0RegMFlat N) y₀ (L z))) ∧
      (∀ γ z, L (γ.1 z) = (θ γ).1 (L z)) ∧ ∀ z, D' (L z) = g • D z := by
  set ρ₁ := (MulAut.conj g).toMonoidHom.comp ρ with hρ₁
  have hpair₁ : Causal.Flat.IsDevelopingPair x₀ (fun z => g • D z) ρ₁ :=
    isDevelopingPair_conj hpair g
  have hθ₁ : ∀ γ, ρ' (θ γ) = ρ₁ γ := hθ
  have hnm' : ¬IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀)) :=
    BTZAdm.not_isMetabelianGroup_of_injective θ.toMonoidHom θ.injective hnm
  obtain ⟨-, hDi, -, -, -, -, -, hr, -⟩ :=
    btz_uniformization_regFuture hGM hKM hCM hsM x₀ hnm _ ρ₁ hpair₁
  obtain ⟨-, hDi', -, -, -, -, -, hr', -⟩ :=
    btz_uniformization_regFuture hGN hKN hCN hsN y₀ hnm' D' ρ' hpair'
  have hrange : ρ₁.range = ρ'.range := by
    ext h
    constructor
    · rintro ⟨γ, rfl⟩; exact ⟨θ γ, hθ₁ γ⟩
    · rintro ⟨δ, rfl⟩
      exact ⟨θ.symm δ, by rw [← hθ₁, θ.apply_symm_apply]⟩
  obtain ⟨L, f, hf, hfs, hDL, hLθ, hLf⟩ := exists_isometry_of_range_eq hpair₁ hpair' hDi hDi'
    (by rw [hr, hr', hrange]) θ hθ₁
  obtain ⟨F, hF, hF', hFf⟩ := BTZCommonRegIso.common_reg_of_isometry hGM hGN hCM hCN
    (E0AbsMax.e0CauchyCompact_of_C1 hGM hKM) (E0AbsMax.e0CauchyCompact_of_C1 hGN hKN) f hf hfs
  refine ⟨F, L, hF, hF', rel_iff_of_isE0Mor F hF hF', fun z => ?_, hLθ, hDL⟩
  rw [← hLf]
  exact congrFun hFf _

omit [SecondCountableTopology M] [SecondCountableTopology N] in
/-- **The converse** (no hypothesis on `M`, `N`): an `𝔼₀`-morphism `F : M → N` covered on the
regular parts by a continuous `L` equivariant for `θ` conjugates the holonomies. -/
theorem hol_conj_of_isE0Mor {x₀ : e0RegMFlat M} {y₀ : e0RegMFlat N}
    {D : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.Minkowski 2}
    {ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* Causal.Flat.isom 2}
    (hpair : Causal.Flat.IsDevelopingPair x₀ D ρ)
    {D' : Causal.UniversalCover (e0RegMFlat N) y₀ → Causal.Minkowski 2}
    {ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀) →* Causal.Flat.isom 2}
    (hpair' : Causal.Flat.IsDevelopingPair y₀ D' ρ')
    (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →
      Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀))
    {F : M → N} (hF : IsE0Mor F univ)
    {L : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.UniversalCover (e0RegMFlat N) y₀}
    (hLc : Continuous L)
    (hL : ∀ z, F (E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ z)) =
        E0Surgery.regVal N (Causal.UniversalCover.proj (e0RegMFlat N) y₀ (L z)))
    (hθ : ∀ γ z, L (γ.1 z) = (θ γ).1 (L z)) :
    ∃ g : Causal.Flat.isom 2, ∀ γ, ρ' (θ γ) = g * ρ γ * g⁻¹ := by
  let f : e0RegMFlat M → e0RegMFlat N := BTZCauchyEasy.regMap hF
  obtain ⟨g, -, hg⟩ := exists_conj_of_lift hpair hpair' (f := f)
    (BTZCauchyEasy.isLocalIsometry_regMap hF) hLc (fun z => Subtype.ext (hL z))
  exact ⟨g, hg θ hθ⟩

/-- **Same holonomy up to conjugacy iff isomorphic as marked manifolds**: under the hypotheses of
`hol_injective`, `ρ' ∘ θ` and `ρ` are conjugate in `Isom(𝐌³)` iff there is an isomorphism
`F : M → N` of `𝔼₀`-manifolds with a lift equivariant for `θ`. -/
theorem hol_injective_iff (hGM : (CE M).GloballyHyperbolic) (hGN : (CE N).GloballyHyperbolic)
    (hKM : ∃ S : Set M, E0Surgery.IsE0C1SpacelikeCauchy M S)
    (hKN : ∃ S : Set N, E0Surgery.IsE0C1SpacelikeCauchy N S)
    (hCM : IsE0CauchyMaximal M) (hCN : IsE0CauchyMaximal N)
    (hsM : (Causal.CBG.chartedSing e0SingY M 0).Nonempty)
    (hsN : (Causal.CBG.chartedSing e0SingY N 0).Nonempty)
    (x₀ : e0RegMFlat M) (y₀ : e0RegMFlat N)
    (hnm : ¬IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀)))
    (D : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.Minkowski 2)
    (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* Causal.Flat.isom 2)
    (hpair : Causal.Flat.IsDevelopingPair x₀ D ρ)
    (D' : Causal.UniversalCover (e0RegMFlat N) y₀ → Causal.Minkowski 2)
    (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀) →* Causal.Flat.isom 2)
    (hpair' : Causal.Flat.IsDevelopingPair y₀ D' ρ')
    (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) ≃*
      Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀)) :
    (∃ g : Causal.Flat.isom 2, ∀ γ, ρ' (θ γ) = g * ρ γ * g⁻¹) ↔
      ∃ (F : M ≃ₜ N) (L : Causal.UniversalCover (e0RegMFlat M) x₀ ≃ₜ
          Causal.UniversalCover (e0RegMFlat N) y₀),
        IsE0Mor F univ ∧ IsE0Mor F.symm univ ∧
        (∀ z, F (E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ z)) =
          E0Surgery.regVal N (Causal.UniversalCover.proj (e0RegMFlat N) y₀ (L z))) ∧
        ∀ γ z, L (γ.1 z) = (θ γ).1 (L z) := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨F, L, h1, h2, -, h4, h5, -⟩ := hol_injective hGM hGN hKM hKN hCM hCN hsM hsN x₀ y₀ hnm
      D ρ hpair D' ρ' hpair' θ g hg
    exact ⟨F, L, h1, h2, h4, h5⟩
  · rintro ⟨F, L, h1, -, h4, h5⟩
    exact hol_conj_of_isE0Mor hpair hpair' θ h1 L.continuous h4 h5

/-- **An instance with `θ ≠ 1`**: `N = M` and `θ` the conjugation by a deck transformation `δ`; the
holonomies are conjugate by `g = ρ(δ)`. -/
theorem hol_injective_inner (hGM : (CE M).GloballyHyperbolic)
    (hKM : ∃ S : Set M, E0Surgery.IsE0C1SpacelikeCauchy M S) (hCM : IsE0CauchyMaximal M)
    (hsM : (Causal.CBG.chartedSing e0SingY M 0).Nonempty) (x₀ : e0RegMFlat M)
    (hnm : ¬IsMetabelianGroup (Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀)))
    (δ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀)) :
    ∃ (F : M ≃ₜ M) (L : Causal.UniversalCover (e0RegMFlat M) x₀ ≃ₜ
        Causal.UniversalCover (e0RegMFlat M) x₀),
      IsE0Mor F univ ∧ IsE0Mor F.symm univ ∧
      (∀ z, F (E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ z)) =
        E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ (L z))) ∧
      ∀ γ z, L (γ.1 z) = (δ * γ * δ⁻¹).1 (L z) := by
  obtain ⟨D, ρ, hpair⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) x₀
  exact (hol_injective_iff hGM hGM hKM hKM hCM hCM hsM hsM x₀ x₀ hnm D ρ hpair D ρ hpair
    (MulAut.conj δ)).1 ⟨ρ δ, fun γ => by
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv]⟩

omit [SecondCountableTopology M] in
/-- A loop around a BTZ line needs a BTZ point. -/
theorem sing_nonempty_of_isBTZLoop {x₀ : e0RegMFlat M}
    {γ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀)}
    (h : BTZAdm.IsBTZLoop x₀ γ) : (Causal.CBG.chartedSing e0SingY M 0).Nonempty := by
  obtain ⟨C, -, hC, -⟩ := h
  exact ⟨C.x, not_not.1 hC⟩

/-- **The holonomy is injective, marked form** (l.1652–1655, `s > 0`): `M`, `N` globally hyperbolic,
Cauchy-compact, Cauchy-maximal, their regular parts marked by the surface group `Γ_{n,s}` of l.1140,
`2n − 2 + s > 0`, `s > 0`, each `cⱼ` a loop around a BTZ line. If the marked holonomies `ρ ∘ μ` and
`ρ' ∘ μ'` are conjugate by `g`, there is an isomorphism `F : M → N` which keeps the time orientation
and carries `μ` to `μ'`. -/
theorem hol_injective_marked (hGM : (CE M).GloballyHyperbolic) (hGN : (CE N).GloballyHyperbolic)
    (hKM : ∃ S : Set M, E0Surgery.IsE0C1SpacelikeCauchy M S)
    (hKN : ∃ S : Set N, E0Surgery.IsE0C1SpacelikeCauchy N S)
    (hCM : IsE0CauchyMaximal M) (hCN : IsE0CauchyMaximal N)
    {n s : ℕ} (hgs : 0 < 2 * (n : ℤ) - 2 + s) (hs : 0 < s)
    (x₀ : e0RegMFlat M) (y₀ : e0RegMFlat N)
    (μ : BTZAdm.SurfaceGroup n s ≃* Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀))
    (hμ : ∀ j, BTZAdm.IsBTZLoop x₀ (μ (BTZAdm.SurfaceGroup.c j)))
    (μ' : BTZAdm.SurfaceGroup n s ≃* Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀))
    (hμ' : ∀ j, BTZAdm.IsBTZLoop y₀ (μ' (BTZAdm.SurfaceGroup.c j)))
    (D : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.Minkowski 2)
    (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* Causal.Flat.isom 2)
    (hpair : Causal.Flat.IsDevelopingPair x₀ D ρ)
    (D' : Causal.UniversalCover (e0RegMFlat N) y₀ → Causal.Minkowski 2)
    (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀) →* Causal.Flat.isom 2)
    (hpair' : Causal.Flat.IsDevelopingPair y₀ D' ρ')
    (g : Causal.Flat.isom 2) (hhol : ∀ c, ρ' (μ' c) = g * ρ (μ c) * g⁻¹) :
    ∃ (F : M ≃ₜ N) (L : Causal.UniversalCover (e0RegMFlat M) x₀ ≃ₜ
        Causal.UniversalCover (e0RegMFlat N) y₀),
      IsE0Mor F univ ∧ IsE0Mor F.symm univ ∧
      (∀ x y, ((CE M).le ⊤ x y ↔ (CE N).le ⊤ (F x) (F y)) ∧
        ((CE M).lt ⊤ x y ↔ (CE N).lt ⊤ (F x) (F y))) ∧
      (∀ z, F (E0Surgery.regVal M (Causal.UniversalCover.proj (e0RegMFlat M) x₀ z)) =
        E0Surgery.regVal N (Causal.UniversalCover.proj (e0RegMFlat N) y₀ (L z))) ∧
      (∀ c z, L ((μ c).1 z) = (μ' c).1 (L z)) ∧ ∀ z, D' (L z) = g • D z := by
  obtain ⟨F, L, h1, h2, h3, h4, h5, h6⟩ := hol_injective hGM hGN hKM hKN hCM hCN
    (sing_nonempty_of_isBTZLoop (hμ ⟨0, hs⟩)) (sing_nonempty_of_isBTZLoop (hμ' ⟨0, hs⟩)) x₀ y₀
    (BTZAdm.not_isMetabelianGroup_of_injective μ.toMonoidHom μ.injective
      (BTZAdm.SurfaceGroup.not_isMetabelianGroup hgs))
    D ρ hpair D' ρ' hpair' (μ.symm.trans μ') g (fun γ => by
      have := hhol (μ.symm γ)
      rwa [μ.apply_symm_apply] at this)
  refine ⟨F, L, h1, h2, h3, h4, fun c z => ?_, h6⟩
  rw [h5, MulEquiv.trans_apply, μ.symm_apply_apply]

end Main

/-! ## § 3 Without a line: the future and the past cone -/

section Cones

open Causal.Flat

/-- The open past cone `I⁻(0)`. -/
def pastTimelikeCone : Opens (Causal.Minkowski 2) :=
  ⟨{p | IsFutureTimelike (-p)}, isOpen_setOf_isFutureTimelike.preimage continuous_neg⟩

/-- The past cone is convex. -/
theorem convex_pastTimelikeCone : Convex ℝ (pastTimelikeCone : Set (Causal.Minkowski 2)) :=
  convex_isFutureTimelike.is_linear_preimage (IsLinearMap.isLinearMap_neg)

/-- The past cone is not empty. -/
theorem nonempty_pastTimelikeCone : (pastTimelikeCone : Set (Causal.Minkowski 2)).Nonempty :=
  ⟨-(1, 0), by show IsFutureTimelike (- -((1, 0) : Causal.Minkowski 2)); rw [neg_neg];
               exact isFutureTimelike_vertical⟩

/-- Two deck transformations that agree at a point are equal. -/
theorem deck_eq_of_apply_eq {P : FlatSpacetime.{0} 2} {p₀ : P}
    {δ δ' : Causal.Deck (Causal.UniversalCover.proj P p₀)} {z : Causal.UniversalCover P p₀}
    (h : δ.1 z = δ'.1 z) : δ = δ' := by
  have h4 : (δ'⁻¹ * δ).1 z = z := by
    show δ'⁻¹.1 (δ.1 z) = z
    rw [h]
    show (δ'⁻¹ * δ').1 z = z
    rw [inv_mul_cancel]; rfl
  exact (inv_mul_eq_one.1 (deck_eq_one_of_apply_eq 2 _ h4)).symm

/-- **The holonomy of a quotient** `P = Γ∖Ω`, `Ω` convex: a developing pair `(𝒟, ρ)` with `𝒟`
injective of image `Ω`, `ρ` injective of image `Γ`. -/
theorem exists_devPair_proj_of_isQuotientOf (P : FlatSpacetime.{0} 2) (p₀ : P)
    {Γ : Subgroup (isom 2)} {Ω : Opens (Causal.Minkowski 2)} (hq : IsQuotientOf P Γ Ω)
    (hcv : Convex ℝ (Ω : Set (Causal.Minkowski 2)))
    (hne : (Ω : Set (Causal.Minkowski 2)).Nonempty) :
    ∃ (D : Causal.UniversalCover P p₀ → Causal.Minkowski 2)
      (ρ : Causal.Deck (Causal.UniversalCover.proj P p₀) →* isom 2) (π : Ω → P),
      IsDevelopingPair p₀ D ρ ∧ Injective D ∧ range D = Ω ∧ Injective ρ ∧ ρ.range = Γ ∧
        IsLocalIsometry 2 π ∧ Surjective π ∧
        (∀ p q : Ω, π p = π q ↔ ∃ γ ∈ Γ, γ • (p : Causal.Minkowski 2) = q) ∧
        ∀ (z) (p : Ω), D z = p → Causal.UniversalCover.proj P p₀ z = π p := by
  letI := flatCoverChartedSpace 2 P p₀
  haveI := locPathConnectedSpace_of_flat 2 P
  haveI : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨D₀, ρ₀, hpair₀⟩ := exists_isDevelopingPair (d := 2) p₀
  obtain ⟨π, hπl, hπs, hfib, F, hFl, hF, g, hg⟩ :=
    exists_lift_of_isQuotientOf hq hcv hne P isLocalIsometry_id hpair₀
  have hpair := isDevelopingPair_conj hpair₀ g⁻¹
  set D : Causal.UniversalCover P p₀ → Causal.Minkowski 2 := fun z => g⁻¹ • D₀ z with hD
  set ρ := (MulAut.conj g⁻¹).toMonoidHom.comp ρ₀ with hρ
  have hDF : ∀ p : Ω, D (F p) = p := fun p => by simp only [hD]; rw [hg, inv_smul_smul]
  have hFπ : ∀ p : Ω, Causal.UniversalCover.proj P p₀ (F p) = π p := fun p => congrFun hF p
  have key : ∀ γ ∈ Γ, ∃ δ, ρ δ = γ ∧ ∀ p q : Ω, (q : Causal.Minkowski 2) = γ • (p : Causal.Minkowski 2) →
      F q = δ.1 (F p) := by
    intro γ hγ
    obtain ⟨δ, hδ, h⟩ := exists_deck_of_lift hq.inv hcv hne P hpair₀ hfib hFl.continuous hF
      hg hγ
    refine ⟨δ, ?_, h⟩
    show g⁻¹ * ρ₀ δ * g⁻¹⁻¹ = γ
    rw [hδ]; group
  -- `F` is onto: the image is open and closed
  have hFs : Surjective F := by
    have hop : IsOpen (range F) := hFl.isOpenMap.isOpen_range
    have hcl : IsClosed (range F) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      obtain ⟨p, hp⟩ := hπs (Causal.UniversalCover.proj P p₀ z)
      obtain ⟨δ, hδ⟩ := UniversalCover.exists_deck_apply_eq (F p) z ((hFπ p).trans hp)
      refine mem_of_superset ((δ.1.isOpenMap _ hop).mem_nhds ⟨F p, mem_range_self p, hδ⟩) ?_
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ ⟨b, hb⟩
      obtain ⟨γ, hγ, hγb⟩ := (hfib a b).1 (by rw [← hFπ, ← hFπ, hb, proj_deck_apply])
      obtain ⟨δ', -, h'⟩ := key γ hγ
      have h1 := deck_eq_of_apply_eq (z := F a) ((h' a b hγb.symm).symm.trans hb)
      have hp' : γ • (p : Causal.Minkowski 2) ∈ (Ω : Set (Causal.Minkowski 2)) := by
        rw [← hq.inv γ hγ]; exact ⟨p, p.2, rfl⟩
      exact hz ⟨⟨_, hp'⟩, by rw [h' p ⟨_, hp'⟩ rfl, h1, hδ]⟩
    have huniv := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨F ⟨_, hne.some_mem⟩, mem_range_self _⟩
    exact range_eq_univ.1 huniv
  have hDi : Injective D := by
    intro a b hab
    obtain ⟨p, rfl⟩ := hFs a
    obtain ⟨q, rfl⟩ := hFs b
    rw [hDF, hDF] at hab
    rw [Subtype.ext hab]
  have hr : range D = Ω := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨p, rfl⟩ := hFs z
      rw [hDF]; exact p.2
    · intro hx; exact ⟨F ⟨x, hx⟩, hDF _⟩
  refine ⟨D, ρ, π, hpair, hDi, hr, ?_, ?_, hπl, hπs, hfib, fun z p hz => ?_⟩
  rotate_left 2
  · rw [← hFπ, hDi (hz.trans (hDF p).symm)]
  · refine (injective_iff_map_eq_one ρ).2 fun δ hδ => ?_
    refine deck_eq_one_of_apply_eq 2 δ (z := Causal.UniversalCover.base p₀) (hDi ?_)
    rw [hpair.equiv, hδ, one_smul]
  · obtain ⟨a, ha⟩ := hne
    ext γ
    constructor
    · rintro ⟨δ, rfl⟩
      obtain ⟨q, hqδ⟩ := hFs (δ.1 (F ⟨a, ha⟩))
      have h1 : π ⟨a, ha⟩ = π q := by
        rw [← hFπ, ← hFπ, hqδ, proj_deck_apply]
      obtain ⟨γ, hγ, hγq⟩ := (hfib _ _).1 h1
      obtain ⟨δ', hδ', h'⟩ := key γ hγ
      have h2 : δ'.1 (F ⟨a, ha⟩) = δ.1 (F ⟨a, ha⟩) := by rw [← h' _ q hγq.symm, hqδ]
      rw [← deck_eq_of_apply_eq h2, hδ']; exact hγ
    · intro hγ
      obtain ⟨δ, hδ, -⟩ := key γ hγ
      exact ⟨δ, hδ⟩

/-- **The holonomy of a quotient**, without the projection. -/
theorem exists_devPair_of_isQuotientOf (P : FlatSpacetime.{0} 2) (p₀ : P)
    {Γ : Subgroup (isom 2)} {Ω : Opens (Causal.Minkowski 2)} (hq : IsQuotientOf P Γ Ω)
    (hcv : Convex ℝ (Ω : Set (Causal.Minkowski 2)))
    (hne : (Ω : Set (Causal.Minkowski 2)).Nonempty) :
    ∃ (D : Causal.UniversalCover P p₀ → Causal.Minkowski 2)
      (ρ : Causal.Deck (Causal.UniversalCover.proj P p₀) →* isom 2),
      IsDevelopingPair p₀ D ρ ∧ Injective D ∧ range D = Ω ∧ Injective ρ ∧ ρ.range = Γ := by
  obtain ⟨D, ρ, -, h1, h2, h3, h4, h5, -⟩ := exists_devPair_proj_of_isQuotientOf P p₀ hq hcv hne
  exact ⟨D, ρ, h1, h2, h3, h4, h5⟩

/-- **No local isometry from a quotient of `I⁺(0)` to a quotient of `I⁻(0)`.** -/
theorem no_isLocalIsometry_future_past {P Q : FlatSpacetime.{0} 2} {Γ Γ' : Subgroup (isom 2)}
    (hP : IsQuotientOf P Γ (futureTimelikeCone 2)) (hQ : IsQuotientOf Q Γ' pastTimelikeCone)
    (f : P → Q) : ¬ IsLocalIsometry 2 f := by
  intro hf
  obtain ⟨q₀⟩ : Nonempty Q := inferInstance
  obtain ⟨D, ρ, hpair, -, hr, -⟩ :=
    exists_devPair_of_isQuotientOf Q q₀ hQ convex_pastTimelikeCone nonempty_pastTimelikeCone
  obtain ⟨π, -, -, -, F, -, -, g, hg⟩ := exists_lift_of_isQuotientOf hP
    (convex_isFutureTimelike (d := 2)) ⟨_, isFutureTimelike_vertical⟩ Q hf hpair
  set v : Causal.Minkowski 2 := (1, 0) with hv
  have hvt : IsFutureTimelike v := isFutureTimelike_vertical
  have hmem : ∀ t : ℝ, 0 < t → t • v ∈ futureTimelikeCone 2 := fun t ht => by
    show IsFutureTimelike (t • v)
    rw [isFutureTimelike_iff_norm_lt]
    simpa [hv] using ht
  have hneg : ∀ t : ℝ, 0 < t → (g • (t • v)).1 < 0 := fun t ht => by
    have h := hg ⟨t • v, hmem t ht⟩
    have h1 : g • (t • v) ∈ (pastTimelikeCone : Set (Causal.Minkowski 2)) := by
      rw [← hr]; exact ⟨_, h⟩
    have h2 : 0 < (-(g • (t • v))).1 := h1.1
    simpa using h2
  have hlin : ∀ t : ℝ, g • (t • v) = g • (0 : Causal.Minkowski 2) + t • linOf g v := fun t => by
    rw [smul_eq_lin_add, smul_eq_lin_add g 0, map_zero, map_smul]
    abel
  have hw : IsFutureTimelike (linOf g v) :=
    lorentz.isFutureTimelike_apply (linOf_mem g) hvt
  have hw1 : 0 < (linOf g v).1 := hw.1
  set b := (g • (0 : Causal.Minkowski 2)).1 with hb
  set t : ℝ := (|b| + 1) / (linOf g v).1 with ht
  have ht0 : 0 < t := by positivity
  have h := hneg t ht0
  rw [hlin] at h
  have h' : b + t * (linOf g v).1 < 0 := h
  rw [ht, div_mul_cancel₀ _ hw1.ne'] at h'
  linarith [neg_abs_le b]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid]
variable {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N]
  [ChartedSpace E0Y N] [HasGroupoid N e0Groupoid]

/-- **Same holonomy, no morphism**: if `Reg M = Γ∖I⁺(0)` and `Reg N = Γ∖I⁻(0)`, there are
developing pairs with the same holonomy, faithful of image `Γ`, through an isomorphism of the deck
groups, and there is no `𝔼₀`-morphism `M → N`. -/
theorem same_hol_no_isE0Mor {Γ : Subgroup (isom 2)}
    (hM : IsQuotientOf (e0RegMFlat M) Γ (futureTimelikeCone 2))
    (hN : IsQuotientOf (e0RegMFlat N) Γ pastTimelikeCone) (x₀ : e0RegMFlat M)
    (y₀ : e0RegMFlat N) :
    (∃ (D : Causal.UniversalCover (e0RegMFlat M) x₀ → Causal.Minkowski 2)
      (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) →* isom 2)
      (D' : Causal.UniversalCover (e0RegMFlat N) y₀ → Causal.Minkowski 2)
      (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀) →* isom 2)
      (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat M) x₀) ≃*
        Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat N) y₀)),
      IsDevelopingPair x₀ D ρ ∧ IsDevelopingPair y₀ D' ρ' ∧ Injective ρ ∧ ρ.range = Γ ∧
        ∀ γ, ρ' (θ γ) = ρ γ) ∧
      ∀ F : M → N, ¬ IsE0Mor F univ := by
  refine ⟨?_, fun F hF => no_isLocalIsometry_future_past hM hN _ (BTZCauchyEasy.isLocalIsometry_regMap hF)⟩
  obtain ⟨D, ρ, hp, -, -, hρ, hr⟩ := exists_devPair_of_isQuotientOf _ x₀ hM
    (convex_isFutureTimelike (d := 2)) ⟨_, isFutureTimelike_vertical⟩
  obtain ⟨D', ρ', hp', -, -, hρ', hr'⟩ := exists_devPair_of_isQuotientOf _ y₀ hN
    convex_pastTimelikeCone nonempty_pastTimelikeCone
  let θ := ((MonoidHom.ofInjective hρ).trans
    (MulEquiv.subgroupCongr (hr.trans hr'.symm))).trans (MonoidHom.ofInjective hρ').symm
  refine ⟨D, ρ, D', ρ', θ, hp, hp', hρ, hr, fun γ => ?_⟩
  have h := (MonoidHom.ofInjective hρ').apply_symm_apply
    ((MulEquiv.subgroupCongr (hr.trans hr'.symm)) (MonoidHom.ofInjective hρ γ))
  exact congrArg Subtype.val h

/-- A flat spacetime, read as an `𝔼₀`-manifold, has no BTZ point. -/
theorem mem_e0RegM_flatE0 {P : FlatSpacetime.{0} 2} (y : E0AbsMax.FlatE0 P) :
    y ∈ E0LM.e0RegM (E0AbsMax.FlatE0 P) := by
  rw [E0LM.mem_e0RegM_iff (mem_chart_source E0Y y)]
  exact inl_mem_e0Reg _

/-- The regular part of a flat spacetime `P`, read as an `𝔼₀`-manifold, is `P`: the identity. -/
noncomputable def flatE0Reg (P : FlatSpacetime.{0} 2) : P ≃ₜ e0RegMFlat (E0AbsMax.FlatE0 P) where
  toFun y := (⟨y, mem_e0RegM_flatE0 y⟩ : E0LM.e0RegM (E0AbsMax.FlatE0 P))
  invFun y := (E0Surgery.regVal _ y : E0AbsMax.FlatE0 P)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_id (X := E0AbsMax.FlatE0 P)).subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- `flatE0Reg` is a local isometry. -/
theorem isLocalIsometry_flatE0Reg (P : FlatSpacetime.{0} 2) : IsLocalIsometry 2 (flatE0Reg P) := by
  let ι : e0RegMFlat (E0AbsMax.FlatE0 P) → P := fun y => (E0Surgery.regVal _ y : E0AbsMax.FlatE0 P)
  have hιl : IsLocalIsometry 2 ι := by
    refine isLocalIsometry_iff_eventually.2 ⟨continuous_subtype_val, fun x => ?_⟩
    set c := chartAt (Causal.Minkowski 2) (ι x) with hc
    set R := E0LM.regAtlasChart (M := E0AbsMax.FlatE0 P) x with hR
    have hmR : e0Inl (c (ι x)) ∈ R.source :=
      E0LM.mem_regAtlasChart_source (M := E0AbsMax.FlatE0 P) x
    have hz0 : R (e0Inl (c (ι x))) ∈
        (R.symm.trans ((OpenPartialHomeomorph.refl E0Y).trans e0Inl.symm)).source := by
      simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
        OpenPartialHomeomorph.symm_source, R.left_inv hmR]
      exact ⟨R.map_source hmR, mem_univ _, by
        show _ ∈ e0Inl.symm.source
        rw [e0Inl_symm_source]; exact ⟨_, rfl⟩⟩
    obtain ⟨g, hg⟩ := E0LM.e0_flat_transition_aux e0Groupoid.id_mem
      (E0LM.regAtlasChart_mem (M := E0AbsMax.FlatE0 P) x) e0Inl_symm_mem_e0Atlas _ hz0
    refine ⟨g, ?_⟩
    have hιc : Continuous ι := continuous_subtype_val
    have h1 : ContinuousAt (fun y => e0Inl (c (ι y))) x :=
      (e0Inl.continuousAt (by rw [e0Inl_source]; trivial)).comp
        ((c.continuousAt (mem_chart_source _ _)).comp hιc.continuousAt)
    have h2 : ContinuousAt (fun y => R (e0Inl (c (ι y)))) x :=
      ContinuousAt.comp (f := fun y => e0Inl (c (ι y))) (g := R) (R.continuousAt hmR) h1
    filter_upwards [h1.preimage_mem_nhds (R.open_source.mem_nhds hmR), h2.eventually hg]
      with y hy1 hy2
    simp only [OpenPartialHomeomorph.coe_trans, comp_apply] at hy2
    rw [show (E0LM.regAtlasChart (M := E0AbsMax.FlatE0 P) x).symm (R (e0Inl (c (ι y)))) =
      e0Inl (c (ι y)) from R.left_inv hy1] at hy2
    have hc2 : chartAt (Causal.Minkowski 2) x y = R (e0Inl (c (ι y))) := by
      show ((E0LM.regChartM (M := E0AbsMax.FlatE0 P) x).subtypeRestr ⟨x⟩) y = _
      rw [E0AbsMax.regChart_subtypeRestr_eq]
      rfl
    rw [hc2, ← hy2]
    show c (ι y) = e0Inl.symm (e0Inl (c (ι y)))
    rw [e0Inl_apply, e0Inl_symm_inl]
  exact IsLocalIsometry.of_comp_left (h := ι) ⟨hιl, Subtype.val_injective⟩ isLocalIsometry_id

/-- `P` read as an `𝔼₀`-manifold is a quotient `Γ∖Ω` when `P` is. -/
theorem isQuotientOf_e0RegMFlat_flatE0 {P : FlatSpacetime.{0} 2} {Γ : Subgroup (isom 2)}
    {Ω : Opens (Causal.Minkowski 2)} (h : IsQuotientOf P Γ Ω) :
    IsQuotientOf (e0RegMFlat (E0AbsMax.FlatE0 P)) Γ Ω := by
  obtain ⟨hinv, π, hπc, hπl, hπs, hfib⟩ := h
  exact ⟨hinv, flatE0Reg P ∘ π, hπc.homeomorph_comp _, (isLocalIsometry_flatE0Reg P).comp hπl,
    (flatE0Reg P).surjective.comp hπs, fun p q => (flatE0Reg P).injective.eq_iff.trans (hfib p q)⟩

end Cones

/-! ## § 4 Without a line: the hypotheses, for a cocompact group -/

section Cocompact

open Causal.Flat

open scoped Pointwise

/-- The hyperboloid `{⟨x, x⟩ = −1, t > 0}` of `𝐌³`. -/
local notation "ℋ" => (Causal.Flat.graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- Being spacelike Lipschitz descends along a local isometry `q : X → Q`. -/
theorem isSpacelikeLipschitz_of_preimage {X Q : Type*} [TopologicalSpace X]
    [ChartedSpace (Causal.Minkowski 2) X] [TopologicalSpace Q] [ChartedSpace (Causal.Minkowski 2) Q]
    {q : X → Q} (hq : IsLocalIsometry 2 q) {T : Set Q} (hT : T ⊆ range q)
    (hS : IsSpacelikeLipschitz 2 (q ⁻¹' T)) : IsSpacelikeLipschitz 2 T := by
  rintro x hx
  obtain ⟨p, rfl⟩ := hT hx
  obtain ⟨g, hg⟩ := (isLocalIsometry_iff_eventually.1 hq).2 p
  obtain ⟨V₀, hpV₀, hV₀t, hV₀⟩ := hS p hx
  set eX := chartAt (Causal.Minkowski 2) p with heX
  set eQ := chartAt (Causal.Minkowski 2) (q p) with heQ
  have hsrc : ∀ᶠ y in 𝓝 p, q y ∈ eQ.source :=
    hq.continuous.continuousAt.preimage_mem_nhds (eQ.open_source.mem_nhds (mem_chart_source _ _))
  have hsrcX : ∀ᶠ y in 𝓝 p, y ∈ eX.source := eX.open_source.mem_nhds (mem_chart_source _ _)
  have hinV : ∀ᶠ y in 𝓝 p, eX y ∈ V₀ :=
    (eX.continuousAt (mem_chart_source _ _)).preimage_mem_nhds (V₀.isOpen.mem_nhds hpV₀)
  obtain ⟨W, hWsub, hWo, hpW⟩ := mem_nhds_iff.1 (((hg.and hsrc).and hsrcX).and hinV)
  have hWmo : IsOpen (eX '' W) := eX.isOpen_image_of_subset_source hWo fun y hy => (hWsub hy).1.2
  set V : Opens (Causal.Minkowski 2) := Causal.smulOpens g ⟨eX '' W, hWmo⟩ with hVdef
  have hV : ∀ z, z ∈ (V : Set (Causal.Minkowski 2)) ↔ ∃ y ∈ W, g • eX y = z := by
    intro z
    rw [hVdef, coe_smulOpens]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨eX y, ⟨y, hy, rfl⟩, rfl⟩
  have hW : ∀ y ∈ W, eQ (q y) = g • eX y ∧ q y ∈ eQ.source ∧ y ∈ eX.source ∧ eX y ∈ V₀ :=
    fun y hy => ⟨(hWsub hy).1.1.1, (hWsub hy).1.1.2, (hWsub hy).1.2, (hWsub hy).2⟩
  refine ⟨V, (hV _).2 ⟨p, hpW, (hW p hpW).1.symm⟩, fun z hz => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := (hV z).1 hz
    rw [← (hW y hy).1]
    exact eQ.map_source (hW y hy).2.1
  have hset : eQ '' (T ∩ eQ.source) ∩ V =
      g • (eX '' (q ⁻¹' T ∩ eX.source) ∩ (V₀ : Set (Causal.Minkowski 2))) ∩
        (V : Set (Causal.Minkowski 2)) := by
    ext z
    constructor
    · rintro ⟨⟨m, ⟨hmS, hmsrc⟩, rfl⟩, hzV⟩
      refine ⟨?_, hzV⟩
      obtain ⟨y, hy, hyz⟩ := (hV _).1 hzV
      have hm : q y = m := eQ.injOn (hW y hy).2.1 hmsrc ((hW y hy).1.trans hyz)
      rw [← hyz]
      exact ⟨eX y, ⟨⟨y, ⟨by rw [mem_preimage, hm]; exact hmS, (hW y hy).2.2.1⟩, rfl⟩,
        (hW y hy).2.2.2⟩, rfl⟩
    · rintro ⟨⟨_, ⟨⟨w, ⟨hw, hws⟩, rfl⟩, -⟩, rfl⟩, hzV⟩
      obtain ⟨y, hy, hyz⟩ := (hV _).1 hzV
      have hyw : y = w := eX.injOn (hW y hy).2.2.1 hws ((smul_left_cancel_iff g).1 hyz)
      subst hyw
      exact ⟨⟨q y, ⟨hw, (hW y hy).2.1⟩, (hW y hy).1⟩, hzV⟩
  rw [hset]
  refine (hV₀.smul isom_strongMorphism g).restrict fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := (hV z).1 hz
  rw [← SetLike.mem_coe, coe_smulOpens]
  exact smul_mem_smul_set (hW y hy).2.2.2

/-- The trace on an open set of a spacelike Lipschitz hypersurface of `𝐌³`. -/
theorem isSpacelikeLipschitz_val {Ω : Opens (Causal.Minkowski 2)} {S : Set (Causal.Minkowski 2)}
    (hL : IsSpacelikeLipschitzIn ⊤ S) :
    IsSpacelikeLipschitz 2 (Subtype.val ⁻¹' S : Set Ω) := by
  rintro x hx
  have hval : ∀ y : Ω, chartAt (Causal.Minkowski 2) x y = (y : Causal.Minkowski 2) :=
    Lox.quot_chartAt_opens_apply Ω x
  have hsrc : (chartAt (Causal.Minkowski 2) x).source = univ := by
    rw [TopologicalSpace.Opens.chartAt_eq]; simp
  refine ⟨Ω, by rw [hval]; exact x.2, fun z hz => ?_, ?_⟩
  · show z ∈ _
    rw [show z = chartAt (Causal.Minkowski 2) x (⟨z, hz⟩ : Ω) from (hval ⟨z, hz⟩).symm]
    exact (chartAt (Causal.Minkowski 2) x).map_source (by rw [hsrc]; trivial)
  · have hset : (chartAt (Causal.Minkowski 2) x) '' (Subtype.val ⁻¹' S ∩
        (chartAt (Causal.Minkowski 2) x).source) ∩ (Ω : Set (Causal.Minkowski 2)) =
        S ∩ (Ω : Set (Causal.Minkowski 2)) := by
      rw [hsrc, inter_univ]
      ext z
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩; exact ⟨by rw [hval]; exact hy, hz⟩
      · rintro ⟨hz, hzΩ⟩; exact ⟨⟨⟨z, hzΩ⟩, hz, hval _⟩, hzΩ⟩
    rw [hset]
    exact hL.restrict le_top

/-- A group of isometries of `𝐌³` which fixes the origin and acts freely and properly on the
hyperboloid `ℋ`, with compact quotient, and is not metabelian: the holonomy of a closed hyperbolic
surface of genus `≥ 2`. -/
structure IsCocompactFuchsian (Γ : Subgroup (isom 2)) : Prop where
  fix : ∀ γ ∈ Γ, γ • (0 : Causal.Minkowski 2) = 0
  free : ∀ γ ∈ Γ, γ ≠ 1 → ∀ x ∈ ℋ, γ • x ≠ x
  proper : ∀ K ⊆ ℋ, IsCompact K → {γ : isom 2 | γ ∈ Γ ∧ (γ • K ∩ K).Nonempty}.Finite
  cocompact : ∃ K ⊆ ℋ, IsCompact K ∧ ∀ x ∈ ℋ, ∃ γ ∈ Γ, ∃ y ∈ K, γ • y = x
  nonmetabelian : ¬ IsMetabelianGroup Γ

variable {Γ : Subgroup (isom 2)}

/-- An isometry which fixes the origin commutes with `x ↦ −x`. -/
theorem smul_neg_of_fix {γ : isom 2} (h : γ • (0 : Causal.Minkowski 2) = 0)
    (x : Causal.Minkowski 2) : γ • (-x) = -(γ • x) := by
  rw [smul_eq_lin_add, map_zero, zero_add] at h
  rw [smul_eq_lin_add, smul_eq_lin_add γ x, h, map_neg, add_zero, add_zero]

/-- `Γ` acts on `ℋ` as in Barbot's § 8. -/
theorem IsCocompactFuchsian.ccAction (h : IsCocompactFuchsian Γ) : CCAction Γ ℋ where
  cc := ccPrime_graph_hyperboloid
  inv γ hγ := smul_graph_hyperboloid (h.fix γ hγ)
  free := h.free
  proper := h.proper

/-- Membership in `−ℋ`. -/
theorem mem_neg_hyp {x : Causal.Minkowski 2} : x ∈ (fun p => -p) '' ℋ ↔ -x ∈ ℋ :=
  ⟨by rintro ⟨y, hy, rfl⟩; rwa [neg_neg], fun h => ⟨-x, h, neg_neg x⟩⟩

/-- The past sheet `−ℋ` satisfies (CC′). -/
theorem ccPrime_neg : CCPrime ((fun p : Causal.Minkowski 2 => -p) '' ℋ) := by
  obtain ⟨⟨hac, hme⟩, hns⟩ := ccPrime_graph_hyperboloid (d := 2)
  refine ⟨⟨fun x hx y hy hxy => ?_, fun p v hv => ?_⟩, fun p ℓ hℓ0 hℓ ⟨q, hq, hqp⟩ r hr => ?_⟩
  · exact (neg_injective (hac _ (mem_neg_hyp.1 hy) _ (mem_neg_hyp.1 hx)
      (Cla.rC_le_top_neg hxy))).symm
  · obtain ⟨s, hs⟩ := hme (-p) v hv
    refine ⟨-s, mem_neg_hyp.2 ?_⟩
    rwa [neg_smul, neg_add, neg_neg]
  · have hneg : ∀ a : Causal.Minkowski 2, minkB (-a - -p) ℓ = -minkB (a - p) ℓ := fun a => by
      rw [← minkB_neg_left]; congr 1; abel
    obtain ⟨s, hs⟩ := hns (-p) ℓ hℓ0 hℓ ⟨-q, mem_neg_hyp.1 hq, by rw [hneg, hqp, neg_zero]⟩ (-r)
      (by rw [hneg, hr, neg_zero])
    refine ⟨-s, mem_neg_hyp.2 ?_⟩
    rwa [neg_smul, neg_add, neg_neg]

/-- `Γ` acts on `−ℋ` as in Barbot's § 8. -/
theorem IsCocompactFuchsian.ccAction_neg (h : IsCocompactFuchsian Γ) :
    CCAction Γ ((fun p => -p) '' ℋ) where
  cc := ccPrime_neg
  inv γ hγ := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem, mem_neg_hyp, mem_neg_hyp,
      ← smul_neg_of_fix (h.fix _ (Γ.inv_mem hγ)), ← mem_smul_set_iff_inv_smul_mem,
      smul_graph_hyperboloid (h.fix γ hγ)]
  free γ hγ h1 x hx hfix := h.free γ hγ h1 (-x) (mem_neg_hyp.1 hx) (by
    rw [smul_neg_of_fix (h.fix γ hγ), hfix])
  proper K hK hKc := by
    refine (h.proper ((fun p => -p) '' K) ?_ (hKc.image continuous_neg)).subset ?_
    · rintro _ ⟨x, hx, rfl⟩; exact mem_neg_hyp.1 (hK hx)
    · rintro γ ⟨hγ, _, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨hγ, -(γ • x), ⟨-x, ⟨x, hx, rfl⟩, smul_neg_of_fix (h.fix γ hγ) x⟩, ⟨_, hy, rfl⟩⟩

/-- `Γ` has a loxodromic element. -/
theorem IsCocompactFuchsian.exists_lox (h : IsCocompactFuchsian Γ) :
    ∃ γ ∈ Γ, IsLoxodromic (linOf γ) := by
  refine exists_isLoxodromic_of_not_metabelian fun hm => h.nonmetabelian ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨e, he⟩
  exact Subtype.ext (hm a ha b hb c hc e he)

/-- **The quotient of `Ω(S)`**: globally hyperbolic, with the compact Cauchy surface `Γ∖S`, and
absolutely maximal; and `Ω(S)` is in the domain of dependence of `S`. -/
theorem quotient_package {S : Set (Causal.Minkowski 2)} (hcc : CCAction Γ S)
    (hlox : ∃ γ ∈ Γ, IsLoxodromic (linOf γ)) (hSc : IsConnected S)
    (hK : ∃ K ⊆ S, IsCompact K ∧ ∀ x ∈ S, ∃ γ ∈ Γ, ∃ y ∈ K, γ • y = x)
    (hL : IsSpacelikeLipschitzIn ⊤ S) :
    omegaS Γ S ⊆ (Causal.minkowski 2).dependenceDomain ⊤ S ∧
    ∃ B : FlatSpacetime.{0} 2, IsQuotientOf B Γ (omegaSOpens Γ S) ∧ GH B ∧
      (∃ T : Set B, (flatCausality 2 B).IsCauchySurface T ∧ IsCompact T ∧
        IsSpacelikeLipschitz 2 T) ∧
      ∀ N : FlatSpacetime.{0} 2, GH N → IsCauchyComplete 2 N → ∀ f : B → N,
        IsLocalIsometry 2 f → Surjective f := by
  obtain ⟨-, B, hq, hGH, -, Sc, hSc', hac⟩ := Lox.bcor_loxo_proper_both hcc hlox
  have hsub : S ⊆ omegaS Γ S := subset_omegaS hcc
  have hne : (omegaS Γ S).Nonempty := hSc.nonempty.mono hsub
  have hcv : Convex ℝ (omegaS Γ S) := by
    rcases blem_loxregular hcc hlox with ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he]
    · exact convex_omegaPlus _
    · exact convex_omegaMinus _
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  obtain ⟨D, ρ, π, hpair, hDi, hr, -, hρr, hπl, hπs, hfib, hπD⟩ :=
    exists_devPair_proj_of_isQuotientOf B b₀ hq hcv hne
  set T : Set B := π '' (Subtype.val ⁻¹' S) with hT
  have hpre : π ⁻¹' T = Subtype.val ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨q, hqS, hqp⟩
      obtain ⟨γ, hγ, h⟩ := (hfib q p).1 hqp
      rw [mem_preimage, ← h]
      exact hcc.smul_mem hγ hqS
    · intro hp; exact ⟨p, hp, rfl⟩
  have hTL : IsSpacelikeLipschitz 2 T := by
    refine isSpacelikeLipschitz_of_preimage hπl (fun _ _ => hπs _) ?_
    rw [hpre]; exact isSpacelikeLipschitz_val hL
  have hval : ∀ A ⊆ S, (Subtype.val '' (Subtype.val ⁻¹' A : Set (omegaSOpens Γ S))) = A :=
    fun A hA => by
      ext x
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hsub (hA hx)⟩, hx, rfl⟩⟩
  have hTc : IsCompact T := by
    obtain ⟨K, hKS, hKc, hKΓ⟩ := hK
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set (omegaSOpens Γ S)) := by
      rw [Subtype.isCompact_iff, hval K hKS]; exact hKc
    have : T = π '' (Subtype.val ⁻¹' K) := by
      refine Subset.antisymm ?_ (image_mono (preimage_mono hKS))
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨γ, hγ, y, hy, hyp⟩ := hKΓ p hp
      exact ⟨⟨y, hsub (hKS hy)⟩, hy, (hfib _ _).2 ⟨γ, hγ, hyp⟩⟩
    rw [this]; exact hK'.image hπl.continuous
  have hTconn : IsConnected T := by
    refine IsConnected.image ?_ π hπl.continuous.continuousOn
    exact hSc.preimage_of_isOpenMap Subtype.val_injective
      (omegaSOpens Γ S).isOpen.isOpenMap_subtype_val (by rw [Subtype.range_coe]; exact hsub)
  have hTS := Cla.isCauchySurface_of_isSpacelikeLipschitz hGH hSc' hac hTc hTconn hTL
  have hDS : D '' (Causal.UniversalCover.proj B b₀ ⁻¹' T) = S := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzΩ : D z ∈ (omegaSOpens Γ S : Set (Causal.Minkowski 2)) := hr ▸ mem_range_self z
      have h := hπD z ⟨D z, hzΩ⟩ rfl
      rw [mem_preimage, h] at hz
      exact (hpre.subset hz : _)
    · intro hx
      obtain ⟨z, hz⟩ : x ∈ range D := by rw [hr]; exact hsub hx
      refine ⟨z, ?_, hz⟩
      rw [mem_preimage, hπD z ⟨x, hsub hx⟩ hz]
      exact ⟨_, hx, rfl⟩
  have hdev : DevelopsCC b₀ D T := ⟨hTS, hDi.injOn, by rw [hDS]; exact hcc.cc⟩
  refine ⟨?_, B, hq, hGH, ⟨T, hTS, hTc, hTL⟩, fun N hN hNc f hf => ?_⟩
  · have h := range_subset_dependenceDomain_of_developsCC hpair hGH.1 hdev
    rw [hDS, hr] at h; exact h
  · rcases blem_loxregular hcc hlox with ⟨-, he⟩ | ⟨-, he⟩
    · have : omegaSOpens Γ S = limitOpensPlus Γ := Opens.ext he
      rw [this] at hq
      exact surjective_of_isQuotientOf_limitOpensPlus hq N hN hNc hf
    · have : omegaSOpens Γ S = limitOpensMinus Γ := Opens.ext he
      rw [this] at hq
      exact surjective_of_isQuotientOf_limitOpensMinus hq N hN hNc hf

/-- **A globally hyperbolic flat spacetime with a compact spacelike Cauchy surface, absolutely
maximal, read as an `𝔼₀`-manifold**, is globally hyperbolic, Cauchy-compact and Cauchy-maximal: in
an `𝔼₀`-manifold which extends it no BTZ line exists, since it would meet the Cauchy surface. -/
theorem flatE0_hypotheses {B : FlatSpacetime.{0} 2} (hGH : GH B) {T : Set B}
    (hT : (flatCausality 2 B).IsCauchySurface T) (hTc : IsCompact T)
    (hTL : IsSpacelikeLipschitz 2 T)
    (hmax : ∀ N : FlatSpacetime.{0} 2, GH N → IsCauchyComplete 2 N → ∀ f : B → N,
        IsLocalIsometry 2 f → Surjective f) :
    (CE (E0AbsMax.FlatE0 B)).GloballyHyperbolic ∧
      E0Surgery.IsE0C1SpacelikeCauchy (E0AbsMax.FlatE0 B) T ∧
      IsE0CauchyMaximal (E0AbsMax.FlatE0 B) := by
  have hce := E0BluntSpear.ce_flatE0_eq B
  have hGH' : (CE (E0AbsMax.FlatE0 B)).GloballyHyperbolic := by
    have h : (flatCausality 2 B).GloballyHyperbolic := hGH
    rw [← hce] at h; exact h
  have hT' : (CE (E0AbsMax.FlatE0 B)).IsCauchySurface T := by
    have h := hT
    rw [← hce] at h; exact h
  refine ⟨hGH', ⟨hT', hTc, ?_, ?_⟩, ?_⟩
  · -- the flat charts of `Reg` are those of `B`, up to isometries
    have h := isSpacelikeLipschitz_of_preimage
      (T := E0Surgery.regSet (E0AbsMax.FlatE0 B) T) (isLocalIsometry_flatE0Reg B)
      (fun x _ => (flatE0Reg B).surjective x) hTL
    exact h
  · -- there is no spear
    intro R v W ψ τS hR hW hsub hψ _ _ _ _
    exfalso
    have hmem : E0.paperInY ((v, 0) : E0) ∈ W := hsub ⟨(v, 0), axis_mem_spear hR.le le_rfl, rfl⟩
    have h := (Causal.CBG.mem_chartedSing_iff_of_liftPropOn e0_sing_mem hW hψ hmem le_rfl).1
      (by
        show chartAt E0Y (E0.paperInY ((v, 0) : E0)) (E0.paperInY ((v, 0) : E0)) ∈ e0SingY 0
        rw [chartAt_self_eq]
        exact (E0Surgery.SpearSurgeryDatum.paperInY_mem_e0SingY_iff _).2 (E0.rad_eq_zero.2 rfl))
    exact mem_e0RegM_flatE0 _ h
  · intro N _ _ _ _ _ _ f hc hf
    have hGN : (CE N).GloballyHyperbolic := hc.globallyHyperbolic_target
    refine ⟨hc.injective, ?_⟩
    obtain ⟨S₀, hS₀, hS₀'⟩ := hc.exists_cauchy
    have hfT : (CE N).IsCauchySurface (f '' T) :=
      hc.isEMorphism.isCauchySurface_image hc.injective hGN.1 hS₀ hS₀' hT'
    have hreg : ∀ y : N, y ∈ E0LM.e0RegM N := by
      intro y hy
      obtain ⟨γ, -, -, hγ, hγr⟩ := (E0LM.e0_globalBTZ (M := N)).line y hy
      obtain ⟨z, ⟨⟨t, -, rfl⟩, b, -, hb⟩, -⟩ := hfT _ _ hγ
      have h1 : γ t ∈ S0 N := connectedComponentIn_subset _ _ (hγr ▸ mem_range_self t)
      rw [← hb, mem_S0_iff_of_isE0Mor hf] at h1
      exact mem_e0RegM_flatE0 _ h1
    let f' : B → e0RegMFlat N := BTZCauchyEasy.regMap hf ∘ flatE0Reg B
    have hf'l : IsLocalIsometry 2 f' :=
      (BTZCauchyEasy.isLocalIsometry_regMap hf).comp (isLocalIsometry_flatE0Reg B)
    have hf'v : ∀ b, E0Surgery.regVal N (f' b) = f b := fun _ => rfl
    have hGN' : GH (e0RegMFlat N) := E0AbsMax.gh_e0RegMFlat_e0 hGN
    have hv : Causal.IsEMorphism (flatCausality 2 (e0RegMFlat N)) (CE N)
        (E0Surgery.regVal N) := by
      have h := Causal.CBG.isEMorphismOn_of_liftPropOn (W := ⊤) E0.chartIso_mem_e0Groupoid
        E0.absolutelyMinimalOn_YBTZ (isE0Mor_val (E0LM.e0RegM N))
      show Causal.IsEMorphismOn (flatCausality 2 (E0LM.e0RegM N)) (CE N) ⊤ Subtype.val
      rw [E0AbsMax.flatCausality_e0RegM_eq]
      exact h
    have himg : E0Surgery.regVal N '' (f' '' T) = f '' T := by
      rw [image_image]; rfl
    have hT'' : (flatCausality 2 (e0RegMFlat N)).IsCauchySurface (f' '' T) := by
      rw [hv.isCauchySurface_iff Subtype.val_injective, himg]
      have htop : hv.imageOpens ⊤ le_rfl = ⊤ := by
        refine Opens.ext ?_
        rw [Causal.IsEMorphismOn.coe_imageOpens]
        ext y
        exact ⟨fun _ => trivial, fun _ => ⟨(⟨y, hreg y⟩ : E0LM.e0RegM N), trivial, rfl⟩⟩
      rw [htop]
      exact hfT
    have hac : (flatCausality 2 (e0RegMFlat N)).IsAcausal (f' '' T) := by
      intro a ha b hb hab
      have h1 := hv.map_le ⊤ ⊤ le_rfl (mapsTo_univ _ _) hab
      exact Subtype.ext (E0AbsMax.isAcausal_of_isCauchySurface_e0 hGN hfT _
        (himg ▸ mem_image_of_mem _ ha) _ (himg ▸ mem_image_of_mem _ hb) h1)
    have hs := hmax _ hGN' (isCauchyComplete_of_cauchyCompact _ hGN'
      ⟨_, hT'', hTc.image hf'l.continuous, hac⟩) f' hf'l
    intro y
    obtain ⟨b, hb⟩ := hs (⟨y, hreg y⟩ : E0LM.e0RegM N)
    exact ⟨b, (hf'v b).symm.trans (congrArg (E0Surgery.regVal N) hb)⟩

/-! ### The two domains -/

/-- A point all of whose null lines meet `ℋ` is in the future cone. -/
theorem isFutureTimelike_of_mem_dependenceDomain {p : Causal.Minkowski 2}
    (h : ∀ ℓ : Causal.Minkowski 2, ℓ ≠ 0 → Causal.Flat.minkQ ℓ = 0 → ∃ s : ℝ, p + s • ℓ ∈ ℋ) :
    IsFutureTimelike p := by
  have h1 : p ∈ omegaPlus (univ ×ˢ {0} : Set (PenroseSphere 2 × ℝ)) := by
    rw [mem_omegaPlus]
    rintro ⟨u, c⟩ ⟨-, rfl⟩
    have hu : (nullVec u).1 = 1 := rfl
    have h2 := (exists_mem_graph_hyperboloid_null_iff (r := p) (ℓ := nullVec u)
      (fun h0 => by rw [h0] at hu; simp at hu) (minkQ_nullVec u)).1
      (h _ (fun h0 => by rw [h0] at hu; simp at hu) (minkQ_nullVec u))
    rw [hu, one_mul, minkB_comm] at h2
    exact h2
  rw [omegaPlus_cone two_pos] at h1
  exact h1

/-- The point `(√(1 + r²), r u)` of the hyperboloid. -/
theorem hypPt_mem (u : PenroseSphere 2) (r : ℝ) :
    ((√(1 + r ^ 2), r • (u : EuclideanSpace ℝ (Fin 2))) : Causal.Minkowski 2) ∈ ℋ ∧
      minkB (nullVec u) ((√(1 + r ^ 2), r • (u : EuclideanSpace ℝ (Fin 2))) :
        Causal.Minkowski 2) = -√(1 + r ^ 2) + r := by
  constructor
  · rw [graph_hyperboloid]
    refine ⟨?_, by positivity⟩
    simp only [Causal.Flat.minkQ, norm_smul, norm_penroseSphere, mul_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by positivity)]; ring
  · rw [minkB_nullVec, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_penroseSphere]
    ring

/-- The future cone is below every null plane through the origin. -/
theorem isFutureTimelike_minkB_neg {p : Causal.Minkowski 2} (hp : IsFutureTimelike p)
    (u : PenroseSphere 2) : minkB (nullVec u) p < 0 := by
  have h1 : p ∈ omegaPlus (univ ×ˢ {0} : Set (PenroseSphere 2 × ℝ)) := by
    rw [omegaPlus_cone two_pos]; exact hp
  exact mem_omegaPlus.1 h1 (u, 0) ⟨trivial, rfl⟩

/-- The height of a null plane below which the hyperboloid lies is `≥ 0`. -/
theorem nonneg_of_hyp_lt (u : PenroseSphere 2) {c : ℝ}
    (h : ∀ x ∈ ℋ, minkB (nullVec u) x < c) : 0 ≤ c := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨hm, he⟩ := hypPt_mem u (1 / (-c))
  have h1 := h _ hm
  rw [he] at h1
  set r := 1 / (-c) with hr
  have hr0 : 0 < r := by rw [hr]; exact one_div_pos.2 (by linarith)
  have hrc : r * (-c) = 1 := by rw [hr]; exact one_div_mul_cancel (by linarith)
  have h2 : √(1 + r ^ 2) < r + (-c) := by
    rw [Real.sqrt_lt' (by linarith)]; nlinarith
  linarith

/-- No null plane is below the hyperboloid. -/
theorem false_of_lt_hyp (u : PenroseSphere 2) (c : ℝ) (h : ∀ x ∈ ℋ, c < minkB (nullVec u) x) :
    False := by
  obtain ⟨hm, he⟩ := hypPt_mem u (-|c|)
  have h1 := h _ hm
  rw [he] at h1
  have h2 : 0 < √(1 + (-|c|) ^ 2) := by positivity
  linarith [neg_abs_le c]

/-- `ℋ` is connected. -/
theorem isConnected_hyp : IsConnected ℋ := by
  have h : ℋ = range fun x : EuclideanSpace ℝ (Fin 2) =>
      ((hyperboloid 2 x, x) : Causal.Minkowski 2) := by
    ext ⟨t, x⟩
    constructor
    · intro hx
      have hx' : t = hyperboloid 2 x := hx
      exact ⟨x, by rw [hx']⟩
    · rintro ⟨y, hy⟩
      rw [← hy]; rfl
  rw [h]
  exact isConnected_range (continuous_hyperboloid.prodMk continuous_id)

/-- `ℋ` is spacelike Lipschitz in `𝐌³`. -/
theorem isSpacelikeLipschitzIn_hyp : IsSpacelikeLipschitzIn ⊤ ℋ := by
  rw [← cosmoLevel_cone_one (d := 2) two_pos]
  exact Lox.isSpacelikeLipschitzIn_top_cosmoLevel (cosmoRegular_cone two_pos) one_pos

/-- `−ℋ` is spacelike Lipschitz in `𝐌³`. -/
theorem isSpacelikeLipschitzIn_neg_hyp :
    IsSpacelikeLipschitzIn ⊤ ((fun p : Causal.Minkowski 2 => -p) '' ℋ) := by
  have h := Cla.rC_isSpacelikeLipschitzIn_neg isSpacelikeLipschitzIn_hyp
  rwa [show Cla.rC_negOpens (⊤ : Opens (Causal.Minkowski 2)) = ⊤ from
    Opens.ext (by ext; simp [Cla.rC_mem_negOpens])] at h

/-- **Barbot's domain of `ℋ` is the future cone.** -/
theorem omegaS_hyp (h : IsCocompactFuchsian Γ)
    (hdd : omegaS Γ ℋ ⊆ (Causal.minkowski 2).dependenceDomain ⊤ ℋ) :
    omegaSOpens Γ ℋ = futureTimelikeCone 2 := by
  have hcc := h.ccAction
  obtain ⟨γ₀, hγ₀, hl₀⟩ := h.exists_lox
  obtain ⟨w₀, hw₀, -⟩ := exists_two_loxRepSet hγ₀ hl₀
  have hw₀' : w₀ ∈ limitSetJ Γ := loxRepSet_subset_limitSetJ _ hw₀
  have hsub : ℋ ⊆ omegaS Γ ℋ := subset_omegaS hcc
  refine Opens.ext (Subset.antisymm (fun p hp => ?_) fun p hp => ?_)
  · exact isFutureTimelike_of_mem_dependenceDomain fun ℓ hℓ0 hℓ =>
      exists_mem_nullLine_of_mem_dependenceDomain (hdd hp) hℓ0 hℓ
  · rcases blem_loxregular hcc h.exists_lox with ⟨-, he⟩ | ⟨-, he⟩
    · show p ∈ omegaS Γ ℋ
      rw [he, mem_omegaPlus]
      exact fun w hw => (isFutureTimelike_minkB_neg hp w.1).trans_le
        (nonneg_of_hyp_lt w.1 fun x hx => mem_omegaPlus.1 (he ▸ hsub hx) w hw)
    · exact (false_of_lt_hyp w₀.1 w₀.2
        fun x hx => mem_omegaMinus.1 (he ▸ hsub hx) w₀ hw₀').elim

/-- **Barbot's domain of `−ℋ` is the past cone.** -/
theorem omegaS_neg_hyp (h : IsCocompactFuchsian Γ)
    (hdd : omegaS Γ ((fun p => -p) '' ℋ) ⊆
      (Causal.minkowski 2).dependenceDomain ⊤ ((fun p => -p) '' ℋ)) :
    omegaSOpens Γ ((fun p => -p) '' ℋ) = pastTimelikeCone := by
  have hcc := h.ccAction_neg
  obtain ⟨γ₀, hγ₀, hl₀⟩ := h.exists_lox
  obtain ⟨w₀, hw₀, -⟩ := exists_two_loxRepSet hγ₀ hl₀
  have hw₀' : w₀ ∈ limitSetJ Γ := loxRepSet_subset_limitSetJ _ hw₀
  have hsub := subset_omegaS hcc
  have hsub' : ∀ x ∈ ℋ, -x ∈ omegaS Γ ((fun p => -p) '' ℋ) := fun x hx => hsub ⟨x, hx, rfl⟩
  refine Opens.ext (Subset.antisymm (fun p hp => ?_) fun p hp => ?_)
  · refine isFutureTimelike_of_mem_dependenceDomain fun ℓ hℓ0 hℓ => ?_
    obtain ⟨s, hs⟩ := exists_mem_nullLine_of_mem_dependenceDomain (hdd hp) hℓ0 hℓ
    refine ⟨-s, ?_⟩
    have := mem_neg_hyp.1 hs
    rwa [neg_add, ← neg_smul] at this
  · rcases blem_loxregular hcc h.exists_lox with ⟨-, he⟩ | ⟨-, he⟩
    · refine (false_of_lt_hyp w₀.1 (-w₀.2) fun x hx => ?_).elim
      have := mem_omegaPlus.1 (he ▸ hsub' x hx) w₀ hw₀'
      rw [minkB_neg_right] at this
      linarith
    · show p ∈ omegaS Γ _
      rw [he, mem_omegaMinus]
      intro w hw
      have h1 := nonneg_of_hyp_lt w.1 (c := -w.2) fun x hx => by
        have := mem_omegaMinus.1 (he ▸ hsub' x hx) w hw
        rw [minkB_neg_right] at this
        linarith
      have h2 := isFutureTimelike_minkB_neg (p := -p) hp w.1
      rw [minkB_neg_right] at h2
      linarith

/-- **For `s = 0` the holonomy is not injective** (l.1648 allows `s = 0`, `g ≥ 2`): for `Γ` the
group of a closed hyperbolic surface, there are `P = Γ∖I⁺(0)` and `Q = Γ∖I⁻(0)`, the first two
clauses, which, read as `𝔼₀`-manifolds, are
globally hyperbolic, Cauchy-compact, Cauchy-maximal, with `π₁` not metabelian and the same holonomy,
of image `Γ`, through an isomorphism `θ` of the deck groups; and there is no `𝔼₀`-morphism `P → Q`,
so no isomorphism which keeps the time orientation. Except the BTZ lines, these are the hypotheses
of `hol_injective`, with `g = 1`. -/
theorem hol_not_injective_of_cocompact (hΓ : IsCocompactFuchsian Γ) :
    ∃ P Q : FlatSpacetime.{0} 2,
      IsQuotientOf P Γ (futureTimelikeCone 2) ∧ IsQuotientOf Q Γ pastTimelikeCone ∧
      ((CE (E0AbsMax.FlatE0 P)).GloballyHyperbolic ∧
        (∃ S, E0Surgery.IsE0C1SpacelikeCauchy (E0AbsMax.FlatE0 P) S) ∧
        IsE0CauchyMaximal (E0AbsMax.FlatE0 P)) ∧
      ((CE (E0AbsMax.FlatE0 Q)).GloballyHyperbolic ∧
        (∃ S, E0Surgery.IsE0C1SpacelikeCauchy (E0AbsMax.FlatE0 Q) S) ∧
        IsE0CauchyMaximal (E0AbsMax.FlatE0 Q)) ∧
      (∀ (x₀ : e0RegMFlat (E0AbsMax.FlatE0 P)) (y₀ : e0RegMFlat (E0AbsMax.FlatE0 Q)),
        ¬ IsMetabelianGroup (Causal.Deck
            (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀)) ∧
        ∃ (D : Causal.UniversalCover (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀ → Causal.Minkowski 2)
          (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀) →*
            isom 2)
          (D' : Causal.UniversalCover (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀ → Causal.Minkowski 2)
          (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀) →*
            isom 2)
          (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀) ≃*
            Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀)),
          IsDevelopingPair x₀ D ρ ∧ IsDevelopingPair y₀ D' ρ' ∧ Injective ρ ∧ ρ.range = Γ ∧
            ∀ γ, ρ' (θ γ) = ρ γ) ∧
      ∀ F : E0AbsMax.FlatE0 P → E0AbsMax.FlatE0 Q, ¬ IsE0Mor F univ := by
  have hKneg : ∃ K ⊆ (fun p : Causal.Minkowski 2 => -p) '' ℋ, IsCompact K ∧
      ∀ x ∈ (fun p : Causal.Minkowski 2 => -p) '' ℋ, ∃ γ ∈ Γ, ∃ y ∈ K, γ • y = x := by
    obtain ⟨K, hK, hKc, hKΓ⟩ := hΓ.cocompact
    refine ⟨(fun p => -p) '' K, image_mono hK, hKc.image continuous_neg, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ, hγ, y, hy, rfl⟩ := hKΓ x hx
    exact ⟨γ, hγ, -y, ⟨y, hy, rfl⟩, smul_neg_of_fix (hΓ.fix γ hγ) y⟩
  obtain ⟨h1, P, hP, hPG, ⟨T, hT, hTc, hTL⟩, hPm⟩ := quotient_package hΓ.ccAction hΓ.exists_lox
    isConnected_hyp hΓ.cocompact isSpacelikeLipschitzIn_hyp
  obtain ⟨h2, Q, hQ, hQG, ⟨T', hT', hTc', hTL'⟩, hQm⟩ := quotient_package hΓ.ccAction_neg
    hΓ.exists_lox (isConnected_hyp.image _ continuous_neg.continuousOn) hKneg
    isSpacelikeLipschitzIn_neg_hyp
  rw [omegaS_hyp hΓ h1] at hP
  rw [omegaS_neg_hyp hΓ h2] at hQ
  obtain ⟨a1, a2, a3⟩ := flatE0_hypotheses hPG hT hTc hTL hPm
  obtain ⟨b1, b2, b3⟩ := flatE0_hypotheses hQG hT' hTc' hTL' hQm
  have hP' := isQuotientOf_e0RegMFlat_flatE0 hP
  have hQ' := isQuotientOf_e0RegMFlat_flatE0 hQ
  refine ⟨P, Q, hP, hQ, ⟨a1, ⟨T, a2⟩, a3⟩, ⟨b1, ⟨T', b2⟩, b3⟩, fun x₀ y₀ => ?_, ?_⟩
  · obtain ⟨D, ρ, D', ρ', θ, h3, h4, h5, h6, h7⟩ := (same_hol_no_isE0Mor hP' hQ' x₀ y₀).1
    refine ⟨fun hm => hΓ.nonmetabelian ?_, D, ρ, D', ρ', θ, h3, h4, h5, h6, h7⟩
    subst h6
    exact not_not.1 fun hn => BTZAdm.not_isMetabelianGroup_of_injective
      (MonoidHom.ofInjective h5).symm.toMonoidHom (MonoidHom.ofInjective h5).symm.injective hn hm
  · obtain ⟨x₀⟩ : Nonempty (e0RegMFlat (E0AbsMax.FlatE0 P)) := inferInstance
    obtain ⟨y₀⟩ : Nonempty (e0RegMFlat (E0AbsMax.FlatE0 Q)) := inferInstance
    exact (same_hol_no_isE0Mor hP' hQ' x₀ y₀).2

end Cocompact

end BTZHolInj

end GX
