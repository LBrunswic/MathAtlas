import GX.BBS.HSThierryFull

/-!
# A de Sitter region beside a circle of photons that does not develop onto `ℝP̃¹` ends in a black or a white hole

Research target `T-3p1-g0-not-onto` (`roadmap/roadmap.toml`): Proposition G0 of `papers/bbs/NOTES-3+1.md` N5, in the stronger form of N75 § 1. **No label is marked**: there is no printed statement. 0 `sorry`, standard axioms only.
`bbsprop:hyphyp` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2063) is the case where `H̄` is not a disc.

> **Proposition G0 (BBS's proof, re-hypothesised).** Let Σ be a positive, causal singular HS-surface.
> Let T be a de Sitter region adjacent to a hyperbolic region H along a photon circle C, and assume C
> is hyperbolic of degree 0 from the hyperbolic side. Then **either** T is a disc containing exactly
> one BTZ-like singularity, **or** ∂T = C ⊔ {one extreme BTZ-like singularity}. In particular, T does
> not connect H to a hyperbolic region of the opposite time orientation. (N5)

## Main declarations

`A` is the HS-structure on `Σ = M`; `T ∈ A.dsRegions`; `H ∈ A.hypRegions b`, `b = true` future, `false` past; `IsAdjacentAlong A T H C`. The `ℝP¹`-structure of `C` from the side of `H` is given by its developing pairs `(E, D)`, `GX.HypExpDisc.IsHypSidePair A C H b E D`, and `f ∈ G̃` is the
lifted holonomy, `D (s + 1) = f (D s)`. `S₂ = GX.LeafExtended.sTwo A`: the points with a link based at a point of `dS²`, of degree `2`. **(R)**: `Σ` closed, connected, causal (`IsClosedCausalHSSurface A`), `A.IsPositiveGlue`, the points of `T ∩ S₂` of non-trivial holonomy (`HasHolonomyAt`).

* **The condition.** `fixed_iff_not_surjective`: `D` is not onto iff `f` has a fixed point. `hyperbolic_or_parabolic_iff`: iff `f` is hyperbolic or parabolic, with a fixed point. `surjective_of_elliptic`: if `f` is elliptic or central, `D` is onto. `surjective_iff_of_pairs`: the choice of the pair does not matter.
  `degreeZero_tfae`: one pair or all, on `D` or on `f`, five equivalent forms. `circleOfDegreeZero_iff_not_surjective`: without singular point on `C`, it is « of degree `0` » for the charts of `A`.
* **The outcome** `black_hole`: (R), `D` not onto. Then `HyphypConcl A T C`, the two alternatives of G0; and `GX.Thierry.HolePicture A b T H C`, which adds the sign: every BTZ-like point of `T`, or the extreme one, is of the sign `!b`, so **future if `H` is past (a black hole), past if `H` is future (a white hole)**.
  And `T` reaches nothing else: a hyperbolic region of either sign whose closure meets `closure T` is `H`, and a circle of photons along which `T` is adjacent to anything is `C`. Nothing is asked of `H`.
  `black_hole_of_fixed`: the hypothesis on `f`. `black_hole_of_circleOfDegreeZero`: on the charts. `surjective_of_reaches`, the contrapositive: if `T` reaches some `H' ≠ H`, every `D` is onto and no `f` has a fixed point.
* **The whole surface** `whole_surface`: (R) with all the points of `S₂` of non-trivial holonomy, `D` not onto for one circle. Then `H` is **the only hyperbolic region of `Σ`**, of either sign, and every de Sitter region is as in `HolePicture`: only holes of the sign `!b`.
* **The general forms.** `holePicture_of_not_surjective`: `M` compact, no photon of degree `≥ 4`, no closed causal curve and no closed continued leaf in `T`, its singular points BTZ-like or in `S₂`, positive of record on `T ∩ S₂` and on `C`; trivial holonomy allowed. `reaches_only`: from `HyphypConcl` alone. `hyphypConcl_of_holePicture`.
* **Checks.** `disc_or_concl_again`, `hyphypConcl_again`: the statements of `GX.HyphypTachyon.disc_or_concl` and `hyphypConcl_of_hyps`, derived from this file.
* **Hypotheses that are used.** `causal_needed`: the regular HS-torus (l.2162), every `ζ > 0`, both signs: all the hypotheses but « causal », `f` hyperbolic with a fixed point; the conclusion fails, and `T` reaches the hyperbolic region of the other sign. `isPositive_not_enough`: the same on `S̄₂`, with `A.IsPositive` in place of `A.IsPositiveGlue`.
* **Instances**, both signs `b`, with all the hypotheses of `whole_surface` (`Example`). `instance_btz`: `f` hyperbolic, `T` a disc, `H = H̄` an annulus. `instance_extreme`: `f` parabolic, `T` an annulus with one extreme end, `H` not a disc and `H̄` a disc, so that `bbsprop:hyphyp` does not apply.

## The proof

That of `GX.HyphypTachyon.disc_or_concl`, stopped before its last line. `T` is a disc with one BTZ-like point, or an annulus (`GX.RegionShapesTachyon.shape_of_adjacent`), whose other end is an extreme point or a component of the non-isolated photons. In the last case `C` develops onto `ℝP̃¹` from the side of `T` (`GX.TurnTachyon.turn_tachyon`), hence from the side of `H`
(`GX.SideLocal.Hyps.surjective_of_positiveGlue`). The sign: `T` has an end of the sign `!b` (`GX.RegionShapesTachyon.end_cases`), and `C` is of the sign `b`. `whole_surface` is read off `GX.Thierry.thierry`.

## Hypothesis checklist

| N5, G0 | here |
|---|---|
| « positive » | ✓ `A.IsPositiveGlue` (the author, OQ-179, DEC-388); for `IsPositive` it is false, `isPositive_not_enough` |
| « causal » | ✓ `A.IsCausal`; used, `causal_needed` |
| closed, connected (l.1862) | ✓; connected is used in `whole_surface` only |
| « hyperbolic of degree 0 from the hyperbolic side » | ⚠ weakened: `D` not onto; parabolic of degree `0` too |
| — | ✗ **added**: the points of `T ∩ S₂` of non-trivial holonomy (DEC-323) |
| « either […] or » | ✓ `HyphypConcl`; not both, `GX.HyphypTachyon.alternatives_exclusive` |
| « does not connect H to […] the opposite time orientation » | ✓ stronger: to no other region of either sign |

## SCOPE (disclosed)

* **(a) `H` a disc.** Nothing is asked of `H`, but no instance here has an `H` that is a disc. `GX.BBS.GottBlackHole` gives such instances, `H` a disc with two cone points: `GX.GottHole.HoleTriangle.black_hole`.
* **(b) Tachyons in `T`** are allowed; no instance here has one.
* **(c) The holonomy at the BTZ-like point** (N5, « whose holonomy is P_in⁻¹ ») is not computed here; nor is it said that `f` parabolic gives the extreme alternative and `f` hyperbolic the other. Both are in `GX.BBS.HSHoleHolonomy`, for `T ∩ S₂ = ∅` and `C` without singular point: `GX.HoleHolonomy.table`. A converse, `D` onto implies that `T` reaches another region, is not claimed.
* **(d)** Whether the condition on the holonomies is needed is not decided. That `D` is not onto if `H̄` is a disc, the cone angles of `H` are `< 2π` and `f` is hyperbolic or parabolic (N9, Lemma F) is not used and not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSThierryFull`. The compiled sketch of N75 § 1 is contained in `holePicture_of_not_surjective` and `black_hole`.
-/

noncomputable section

open Set Filter Topology GX
open GX.RegionGraph GX.HyphypNonPositive GX.PhotonSides GX.AnnulusSides GX.RegionFrontier GX.LeafExtended
open GX.HypDegreeZero (AnglesLe)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.CycleReturn (HasHolonomyAt)
open GX.HypExpDisc (IsHypSidePair)
open GX.ExtLeafProduct (IsBTZOfSign isBTZLikeAt_iff)
open GX.Thierry (HolePicture)

namespace GX.BlackHole

universe u

/-! ## 1. « Not onto » is « degree `0` » -/

section Degree

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H C : Set M} {b : Bool} {E E' : ℝ → M} {D D' : ℝ → ℝ} {f : GTilde}

/-- **`D` is not onto if and only if the lifted holonomy has a fixed point.** `(E, D)` a hyperbolic-side pair of `C`, `H`, `b`; `f ∈ G̃` with `D (s + 1) = f (D s)`. Light-like points on `C` are allowed. -/
theorem fixed_iff_not_surjective (hP : IsHypSidePair A C H b E D) (hf : ∀ s, D (s + 1) = f (D s)) : (∃ y, f y = y) ↔ ¬ Function.Surjective D := by
  rw [ConeRecutCircle.surjective_iff_ne hP.contD (ConeRecutCircle.strictMono_or_strictAnti hP) hf]
  push Not
  exact Iff.rfl

/-- **« Not onto » is « hyperbolic or parabolic, of degree `0` »** (l.696–698, l.705–710: `f` hyperbolic or parabolic with a fixed point in `ℝP̃¹`). The third type of element of `G̃` with a fixed point, the identity, does not occur: `D` is injective. -/
theorem hyperbolic_or_parabolic_iff (hP : IsHypSidePair A C H b E D) (hf : ∀ s, D (s + 1) = f (D s)) :
    ¬ Function.Surjective D ↔ (GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f) ∧ ∃ y, f y = y := by
  rw [← fixed_iff_not_surjective hP hf]
  refine ⟨fun hfix => ⟨?_, hfix⟩, And.right⟩
  rcases PSL2.trichotomy (GTilde.toPSL f) with h | h | h | h
  · exfalso
    rw [GTilde.toPSL_eq_one_iff_of_fixed hfix] at h
    have h1 := hf 0
    rw [h, GTilde.one_apply] at h1
    have := (ConeRecutCircle.strictMono_or_strictAnti hP).elim StrictMono.injective StrictAnti.injective h1
    norm_num at this
  · obtain ⟨y, hy⟩ := hfix
    exact absurd hy (GTilde.IsElliptic.apply_ne h y)
  · exact Or.inr h
  · exact Or.inl h

/-- **An elliptic holonomy, or a central one `δᵏ`, develops onto `ℝP̃¹`**: the case « elliptic holonomy and `D` not onto » is empty. -/
theorem surjective_of_elliptic (hP : IsHypSidePair A C H b E D) (hf : ∀ s, D (s + 1) = f (D s)) (h : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) :
    Function.Surjective D := by
  by_contra hno
  obtain ⟨h1, h2⟩ := (hyperbolic_or_parabolic_iff hP hf).1 hno
  rcases h with h | h
  · obtain ⟨y, hy⟩ := h2; exact h.apply_ne y hy
  · rcases h1 with h1 | h1
    · exact h1.toPSL_ne_one h
    · exact h1.2 h

/-- **« Onto » does not depend on the pair**: two hyperbolic-side pairs of the same `C`, `H`, `b` in a singular HS-surface. -/
theorem surjective_iff_of_pairs (hA : IsSingularHSSurface M A) (hP : IsHypSidePair A C H b E D) (hP' : IsHypSidePair A C H b E' D') :
    Function.Surjective D ↔ Function.Surjective D' := by
  obtain ⟨f, hf, -⟩ := ConeRecutCircle.existsUnique_holonomy hA hP
  obtain ⟨f', hf', -⟩ := ConeRecutCircle.existsUnique_holonomy hA hP'
  rw [← not_iff_not, ← fixed_iff_not_surjective hP hf, ← fixed_iff_not_surjective hP' hf']
  obtain ⟨Γ, rfl | rfl⟩ := HypDegreeLightlike.holonomy_conj hA hP hP' hf hf'
  · constructor
    · rintro ⟨y, hy⟩
      exact ⟨Γ y, by simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply, hy]⟩
    · rintro ⟨y, hy⟩
      refine ⟨Γ⁻¹ y, ?_⟩
      simp only [GTilde.coe_mul_apply] at hy
      conv_rhs => rw [← hy, GTilde.inv_apply_apply]
  · constructor
    · rintro ⟨y, hy⟩
      refine ⟨Γ y, ?_⟩
      simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply]
      conv_lhs => rw [← hy, GTilde.inv_apply_apply]
    · rintro ⟨y, hy⟩
      refine ⟨Γ⁻¹ y, ?_⟩
      simp only [GTilde.coe_mul_apply] at hy
      have h1 : f⁻¹ (Γ⁻¹ y) = Γ⁻¹ y := by conv_rhs => rw [← hy, GTilde.inv_apply_apply]
      conv_lhs => rw [← h1, GTilde.apply_inv_apply]

/-- **One pair or every pair, `D` or its holonomy: five forms of one condition** on the circle of photons `C` from the side of `H`. `A` a singular HS-surface no photon of which has degree `≥ 4`, `C ⊆ A.photonPart` homeomorphic to `Circle`, singular points allowed,
`H ∈ A.hypRegions b` with `C ∩ closure H` non-empty. In order: `D` is not onto for one pair; for every pair; the holonomy has a fixed point for one pair; for every pair; it is hyperbolic or parabolic with a fixed point for one pair. -/
theorem degreeZero_tfae (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hCP : C ⊆ A.photonPart)
    (hC : IsCircle C) (hH : H ∈ A.hypRegions b) (hm : (C ∩ closure H).Nonempty) :
    [∃ E D, IsHypSidePair A C H b E D ∧ ¬ Function.Surjective D,
      ∀ E D, IsHypSidePair A C H b E D → ¬ Function.Surjective D,
      ∃ E D, ∃ f : GTilde, IsHypSidePair A C H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ ∃ y, f y = y,
      ∀ E D, ∀ f : GTilde, IsHypSidePair A C H b E D → (∀ s, D (s + 1) = f (D s)) → ∃ y, f y = y,
      ∃ E D, ∃ f : GTilde, IsHypSidePair A C H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f) ∧ ∃ y, f y = y].TFAE := by
  obtain ⟨z, hz, -⟩ := id hm
  obtain ⟨E₀, hE₀⟩ := exists_isPeriodicCover hC
  obtain ⟨D₀, hP₀⟩ := HypDegreeLightlike.exists_isHypSidePair hA hhd (HypDegreeLightlike.photonCircle_eq_component hA hhd hCP hC hz).2 hC hH hm hE₀
  obtain ⟨f₀, hf₀, -⟩ := ConeRecutCircle.existsUnique_holonomy hA hP₀
  tfae_have 1 → 2 := fun ⟨E, D, hP, h⟩ E' D' hP' => (surjective_iff_of_pairs hA hP hP').not.1 h
  tfae_have 2 → 4 := fun h E D f hP hf => (fixed_iff_not_surjective hP hf).2 (h E D hP)
  tfae_have 4 → 5 := fun h => ⟨_, D₀, f₀, hP₀, hf₀, (hyperbolic_or_parabolic_iff hP₀ hf₀).1 ((fixed_iff_not_surjective hP₀ hf₀).1 (h _ _ _ hP₀ hf₀))⟩
  tfae_have 5 → 3 := fun ⟨E, D, f, hP, hf, _, h⟩ => ⟨E, D, f, hP, hf, h⟩
  tfae_have 3 → 1 := fun ⟨E, D, f, hP, hf, h⟩ => ⟨E, D, hP, (fixed_iff_not_surjective hP hf).1 h⟩
  tfae_finish

/-- **Without singular point on `C`, « not onto » is « of degree `0` » for the charts of `A`** (`GX.AnnulusFullTurn.CircleOfDegreeZero`, l.1903–1905). -/
theorem circleOfDegreeZero_iff_not_surjective (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hCc : ∃ x ∈ A.photonPart, C = connectedComponentIn A.photonPart x)
    (hC : IsCircle C) (hns : ∀ z ∈ C, z ∉ A.sing) (hCH : C ⊆ closure H) (hP : IsHypSidePair A C H b E D) :
    AnnulusFullTurn.CircleOfDegreeZero A C ↔ ¬ Function.Surjective D := by
  obtain ⟨z₀, hz₀, rfl⟩ := hCc
  have hE : ∀ s, E s ∈ connectedComponentIn A.photonPart z₀ := fun s => hP.range ▸ mem_range_self s
  exact AnnulusFullTurn.circleOfDegreeZero_iff ((HypDegreeZero.isDev_iff_isHypSidePair hA hH hz₀ hC hns hCH
    (E := fun s => ⟨⟨E s, hns _ (hE s)⟩, hE s⟩)).2 hP)

end Degree

/-! ## 2. The outcome: what `T` is, and that it reaches nothing else -/

section Local

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool} {E' : ℝ → M} {D' : ℝ → ℝ}

/-- **The outcome, in its general form.** `A` a singular HS-surface on a compact `M`, no photon of which has degree `≥ 4`; `T` contains no closed causal curve and, for `ε = ±1`, no closed `ε`-leaf continued through `S₂`; its singular points are BTZ-like or in `S₂`, those in `S₂` positive of record;
`T` is adjacent to `H`, of sign `b`, along `C`, the singular points of which are positive of record; and `C` does not develop onto `ℝP̃¹` from the side of `H`. Then `T` is an open disc with `frontier T = C` and exactly one BTZ-like point, of the sign `!b`; or an open annulus without BTZ-like point, `frontier T` the disjoint union of
`C` and one extreme BTZ-like point `x` of the sign `!b`, and `T ∪ {x}` an open disc. Nothing is asked of `H`; points of `S₂` of trivial holonomy are allowed. -/
theorem holePicture_of_not_surjective [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x)
    (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z)
    (hD : IsHypSidePair A C H b E' D') (hno : ¬ Function.Surjective D') : HolePicture A b T H C := by
  haveI := hA.1.t2Space
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  obtain ⟨z₀, hz₀, hz₀'⟩ := id hadj.component
  have hzC : z₀ ∈ C := hz₀' ▸ mem_connectedComponentIn hz₀
  -- the end of `T` of the other sign
  have hsign : ∀ z ∈ C, z ∉ bdPart A (!b) := fun z hz h => by
    have := bdPart_sign_unique (hadj.subset_photonPart hz) (hS.sign hz) h
    cases b <;> exact absurd this (by decide)
  have hend : ∃ z, LeafEndsNoTachyon.IsEnd A T (!b) z := by
    rcases RegionShapesTachyon.end_cases hA hhd (one_pow 2) hT hc (hx 1 (one_pow 2)) hs (!b) with ⟨z, hz, -⟩ | ⟨Z, ⟨x, hx, hxZ⟩, hZ, -⟩
    · exact ⟨z, hz.isEnd hT⟩
    · exact ⟨x, Or.inr (hZ (hxZ ▸ mem_connectedComponentIn hx))⟩
  obtain ⟨y, hy⟩ := hend
  refine ⟨hadj, hS.sign, ?_⟩
  rcases RegionShapesTachyon.shape_of_adjacent hA hhd (one_pow 2) hT hc (hx 1 (one_pow 2)) hs hCn
    ⟨z₀, hzC, hS.closure_ds hzC⟩ hadj.circle with ⟨hR, hb⟩ | ⟨hdk, hu⟩
  swap
  · have hf := frontier_dsRegion_disk_eq hA hT hdk hadj
    refine Or.inl ⟨hdk, hf, hu, fun x hxT hxb => ?_⟩
    rcases hy with ⟨hyT, hyb⟩ | ⟨hyf, hyb⟩
    · exact hu.unique ⟨hyT, isBTZLikeAt_iff.2 ⟨_, hyb⟩⟩ ⟨hxT, hxb⟩ ▸ hyb
    · exact absurd hyb (hsign y (hf ▸ hyf))
  obtain ⟨C', -, -, -, hd, hf, h | h⟩ := dsRegion_other_boundary_component hA hhd hT hR hadj
  · obtain ⟨x, rfl, -, hxe⟩ := h
    have hf' : frontier T = insert x C := by rw [hf, union_singleton]
    obtain ⟨h1, -, h2⟩ := HSAnnulusFill.dsAnnulus_fill hA hT hR isClosed_closure.isCompact hxe (frontier_subset_closure (hf' ▸ mem_insert _ _))
    refine Or.inr ⟨hR, hb, x, h1, fun h => disjoint_left.1 hd h rfl, hf', h2, ?_⟩
    obtain ⟨hyf, hyb⟩ := hy.resolve_left fun ⟨hyT, h⟩ => hb y hyT (isBTZLikeAt_iff.2 ⟨_, h⟩)
    rw [hf'] at hyf
    obtain rfl : y = x := hyf.resolve_right fun h => hsign y h hyb
    obtain ⟨L, _, K, hK, c, hc⟩ := hxe
    obtain ⟨hP, hc', -⟩ := extremeBTZ_germ hK hc
    exact ⟨L, inferInstance, K, hK, bdPart_sign_unique hP hyb hc' ▸ hc⟩
  -- the other end is not a circle
  exfalso
  have hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := by
    rw [hf]
    exact fun z hz => hz.elim (HyphypNoTachyon.nonisolated_of_mem hCn) (HyphypNoTachyon.nonisolated_of_mem h)
  have h2 : ∀ x ∈ T ∩ A.sing, x ∈ sTwo A := fun x hx => (hs x hx).resolve_left (hb x hx.1)
  have hm : (C ∩ closure T ∩ bdPart A b).Nonempty := ⟨z₀, ⟨hzC, hS.closure_ds hzC⟩, hS.sign hzC⟩
  obtain ⟨⟨E, DS, hP⟩, hon⟩ := TurnTachyon.turn_tachyon hA hhd hT hc hx (fun x hx => ⟨h2 x hx, hp x ⟨hx.1, h2 x hx⟩⟩) hiso hCn hadj.circle hm
  obtain ⟨H', h'⟩ := SideLocal.Hyps.of_adjacent hA hhd hT hCn hadj.circle hm
  obtain ⟨-, rfl⟩ := h'.sides.hyp_unique b H hH ⟨z₀, hzC, (hadj.subset hzC).2⟩
  exact hno (h'.surjective_of_positiveGlue hpos hP (hon E DS hP) hD)

/-- **The picture gives the printed conclusion** of `bbsprop:hyphyp` (l.2061–2062), and G0's. -/
theorem hyphypConcl_of_holePicture (h : HolePicture A b T H C) : HyphypConcl A T C := by
  rcases h.hole with ⟨h1, -, h2, -⟩ | ⟨-, -, x, -, h1, h2, -, L, _, K, hK, ht⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨x, h1, ⟨L, inferInstance, K, hK, _, ht⟩, h2⟩

/-- **`T` reaches nothing but `H`, and only along `C`**, as soon as the printed conclusion of `bbsprop:hyphyp` holds: a hyperbolic region `H'`, of either sign, whose closure meets `closure T` is `H`; and `T` is adjacent to anything along `C` only. `M` compact, no photon of degree `≥ 4`. -/
theorem reaches_only [CompactSpace M] (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C) (h : HyphypConcl A T C) :
    (∀ b', ∀ H' ∈ A.hypRegions b', (closure T ∩ closure H').Nonempty → b' = b ∧ H' = H) ∧ ∀ H' C', IsAdjacentAlong A T H' C' → C' = C := by
  haveI := hA.1.t2Space
  have hS := sides_of_isAdjacentAlong hA hhd hT hH hadj
  have hCn := mem_nonisolatedComponents_of_sides hA hhd hadj.component hS
  have hfr : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z → z ∈ C := by
    intro z hz hni
    rcases h with ⟨hD, -⟩ | ⟨x, -, hxe, hf⟩
    · rwa [frontier_dsRegion_disk_eq hA hT hD hadj] at hz
    · rw [hf] at hz
      exact hz.resolve_left fun h => hni (h ▸ ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hxe)
  have key : ∀ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ closure T → Z = C := by
    intro Z hZ hZT
    obtain ⟨z, hz, hzZ⟩ := component_of_mem_nonisolatedComponents hZ
    have hzm : z ∈ Z := hzZ ▸ mem_connectedComponentIn hz
    have hzf : z ∈ frontier T := IsRegion.subset_frontier hA (Or.inl hT) (singleton_subset_iff.2 hz) (singleton_subset_iff.2 (hZT hzm)) rfl
    have hzC := hfr z hzf (HyphypNoTachyon.nonisolated_of_mem hZ hzm)
    obtain ⟨w, -, rfl⟩ := hadj.component
    exact hzZ.trans (connectedComponentIn_eq hzC).symm
  refine ⟨fun b' H' hH' hm => ?_, fun H' C' h' => ?_⟩
  · obtain ⟨Z, hZ, hS'⟩ := Thierry.exists_sides_of_closures hA hhd hT hH' hm
    obtain rfl := key Z hZ hS'.closure_ds
    obtain ⟨z, hz, hzZ⟩ := component_of_mem_nonisolatedComponents hZ
    have hzm : z ∈ Z := hzZ ▸ mem_connectedComponentIn hz
    exact hS.hyp_unique b' H' hH' ⟨z, hzm, hS'.closure_hyp hzm⟩
  · obtain ⟨φ⟩ := id h'.circle
    exact key C' (HypDegreeLightlike.photonCircle_eq_component hA hhd h'.subset_photonPart h'.circle (φ.symm 1).2).2 fun z hz => (h'.subset hz).1

end Local

/-! ## 3. The surfaces of record -/

section Record

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}

/-- **A black or a white hole** (N5, Proposition G0, in the form of N75 § 1). `Σ` closed, connected, causal, `A.IsPositiveGlue`; `T` a de Sitter region adjacent to a hyperbolic region `H`, of sign `b`, along a circle of photons `C`; the points of `T ∩ S₂` of non-trivial holonomy. If the developing map `D` of `C` from the side of `H` is not onto
`ℝP̃¹`, then `T` is an open disc with exactly one BTZ-like point, or `frontier T` is the disjoint union of `C` and one extreme BTZ-like point; this point is of the sign `!b`; no other hyperbolic region, of either sign, has a closure that meets `closure T`; and `T` is adjacent along no other circle. One pair `(E, D)` is enough, by
`degreeZero_tfae`. -/
theorem black_hole (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions)
    (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C)
    (hD : IsHypSidePair A C H b E D) (hno : ¬ Function.Surjective D) :
    HyphypConcl A T C ∧ HolePicture A b T H C ∧
      (∀ b', ∀ H' ∈ A.hypRegions b', (closure T ∩ closure H').Nonempty → b' = b ∧ H' = H) ∧ ∀ H' C', IsAdjacentAlong A T H' C' → C' = C := by
  haveI := hS.compactSpace
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h1, _⟩ => hS.isCausal.2 ⟨γ, h1⟩
  have h := holePicture_of_not_surjective hS.isSingularHSSurface hhd hT hc
    (fun ε hε => TachyonCycle.noClosedExtLeafIn_surface hS.isSingularHSSurface hε hT hc fun x hx => ⟨hp x (sTwo_subset_sing hx.2), hh x hx⟩)
    (fun x hx => MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (dsRegions_subset hT hx.1)) (fun x hx => hp x (sTwo_subset_sing hx.2)) hH hadj
    (fun z _ hz => hp z hz) hD hno
  exact ⟨hyphypConcl_of_holePicture h, h, reaches_only hS.isSingularHSSurface hhd hT hH hadj (hyphypConcl_of_holePicture h)⟩

/-- **The same, on the lifted holonomy** `f ∈ G̃`, `D (s + 1) = f (D s)`: if `f` has a fixed point in `ℝP̃¹`, that is if `C` is hyperbolic or parabolic of degree `0` from the side of `H` (`hyperbolic_or_parabolic_iff`). -/
theorem black_hole_of_fixed (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions)
    (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C)
    (hD : IsHypSidePair A C H b E D) (hf : ∀ s, D (s + 1) = f (D s)) (hfix : ∃ y, f y = y) :
    HyphypConcl A T C ∧ HolePicture A b T H C ∧
      (∀ b', ∀ H' ∈ A.hypRegions b', (closure T ∩ closure H').Nonempty → b' = b ∧ H' = H) ∧ ∀ H' C', IsAdjacentAlong A T H' C' → C' = C :=
  black_hole hS hp hT hh hH hadj hD ((fixed_iff_not_surjective hD hf).1 hfix)

/-- **The same, on the charts of `A`**: `C` has no singular point and is of degree `0` (`GX.AnnulusFullTurn.CircleOfDegreeZero`, l.705–710). -/
theorem black_hole_of_circleOfDegreeZero (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions)
    (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing)
    (h0 : AnnulusFullTurn.CircleOfDegreeZero A C) :
    HyphypConcl A T C ∧ HolePicture A b T H C ∧
      (∀ b', ∀ H' ∈ A.hypRegions b', (closure T ∩ closure H').Nonempty → b' = b ∧ H' = H) ∧ ∀ H' C', IsAdjacentAlong A T H' C' → C' = C := by
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hCH : C ⊆ closure H := fun z hz => (hadj.subset hz).2
  obtain ⟨φ⟩ := id hadj.circle
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hadj.circle
  obtain ⟨D, hD⟩ := HypDegreeLightlike.exists_isHypSidePair hS.isSingularHSSurface hhd
    (HypDegreeLightlike.photonCircle_eq_component hS.isSingularHSSurface hhd hadj.subset_photonPart hadj.circle (φ.symm 1).2).2 hadj.circle hH
    ⟨_, (φ.symm 1).2, hCH (φ.symm 1).2⟩ hE
  exact black_hole hS hp hT hh hH hadj hD ((circleOfDegreeZero_iff_not_surjective hS.isSingularHSSurface hH hadj.component hadj.circle hns hCH hD).1 h0)

/-- **If `T` reaches another hyperbolic region, `C` develops onto `ℝP̃¹`** from the side of `H`, and no lifted holonomy has a fixed point: it is elliptic, central, or of degree `≠ 0`. The hypotheses on `Σ`, `T`, `H`, `C` are those of `black_hole`; `H' ≠ H` is of either sign. -/
theorem surjective_of_reaches (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions)
    (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C)
    {b' : Bool} {H' : Set M} (hH' : H' ∈ A.hypRegions b') (hm : (closure T ∩ closure H').Nonempty) (hne : H' ≠ H) :
    ∀ E D, IsHypSidePair A C H b E D → Function.Surjective D ∧ ∀ f : GTilde, (∀ s, D (s + 1) = f (D s)) → ∀ y, f y ≠ y := by
  intro E D hD
  have h1 : Function.Surjective D := by
    by_contra hno
    exact hne ((black_hole hS hp hT hh hH hadj hD hno).2.2.1 b' H' hH' hm).2
  exact ⟨h1, fun f hf y hy => (fixed_iff_not_surjective hD hf).1 ⟨y, hy⟩ h1⟩

/-- **One such circle decides the whole surface.** The hypotheses of `black_hole`, all the points of `S₂` being of non-trivial holonomy. Then `H` is the only hyperbolic region of `Σ`, there is none of the other sign, and every de Sitter region `T'` is adjacent to `H` along some circle of photons and is as in `GX.Thierry.HolePicture`: a disc with one
BTZ-like point, or an annulus with one extreme end, of the sign `!b`. If `H` is past, `Σ` has no future hyperbolic region, and all its holes are black. -/
theorem whole_surface (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions)
    (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C)
    (hD : IsHypSidePair A C H b E D) (hno : ¬ Function.Surjective D) :
    A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ ∀ T' ∈ A.dsRegions, ∃ C', HolePicture A b T' H C' := by
  obtain ⟨-, -, hr, -⟩ := black_hole hS hp hT (fun x hx => hh x hx.2) hH hadj hD hno
  obtain ⟨d1, d2, -, -⟩ := Thierry.situations_described hS hp hh
  obtain ⟨-, i, hi, -⟩ := Thierry.thierry hS hp hh
  fin_cases i
  · exfalso
    obtain ⟨T₀, Hm, Hp, Cm, Cp, P⟩ := d1 hi
    obtain rfl : T = T₀ := by have := hT; rw [P.ds] at this; exact this
    have key : ∀ {c K Y}, K ∈ A.hypRegions c → IsAdjacentAlong A T K Y → c = b := fun {c K Y} hK hY => by
      obtain ⟨φ⟩ := id hY.circle
      exact (hr c K hK ⟨_, hY.subset (φ.symm 1).2⟩).1
    exact absurd ((key (by rw [P.past]; rfl) P.adj_past).trans (key (by rw [P.future]; rfl) P.adj_future).symm) (by decide)
  · obtain ⟨c, K, h1, h2, -, h4⟩ := d2 hi
    have hcb : c = b := by
      by_contra hne
      have : b = !c := by cases b <;> cases c <;> simp_all
      rw [this, h2] at hH; exact hH
    subst hcb
    obtain rfl : H = K := by rw [h1] at hH; exact hH
    exact ⟨h1, h2, h4⟩
  · exfalso
    obtain ⟨_, h, -⟩ := hi
    rw [h] at hT; exact hT
  · exfalso
    obtain ⟨h1, h2, -⟩ := hi
    cases b
    · rw [h2] at hH; exact hH
    · rw [h1] at hH; exact hH

end Record

/-! ## 4. The proposition of the paper, derived again -/

section Check

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool}

/-- **The statement of `GX.HyphypTachyon.disc_or_concl`, derived from this file**: with the cone angles of `H` `≤ 2π`, either `D` is onto and `H` is a disc, or it is not and the printed conclusion holds. -/
theorem disc_or_concl_again [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x)
    (hH : H ∈ A.hypRegions b) (hang : AnglesLe A H) (hadj : IsAdjacentAlong A T H C)
    (hpos : ∀ z ∈ C, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (IsOpenDisk H ∧ frontier H = C ∧ hypCompletion A H = H) ∨ HyphypConcl A T C := by
  obtain ⟨φ⟩ := id hadj.circle
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hadj.circle
  obtain ⟨D, hD⟩ := HypDegreeLightlike.exists_isHypSidePair hA hhd
    (HypDegreeLightlike.photonCircle_eq_component hA hhd hadj.subset_photonPart hadj.circle (φ.symm 1).2).2 hadj.circle hH
    ⟨_, (φ.symm 1).2, (hadj.subset (φ.symm 1).2).2⟩ hE
  by_cases h : Function.Surjective D
  · exact Or.inl (HypDegreeZero.isOpenDisk_of_surjective hA hH isClosed_closure.isCompact hang hD h)
  · exact Or.inr (hyphypConcl_of_holePicture (holePicture_of_not_surjective hA hhd hT hc hx hs hp hH hadj hpos hD h))

/-- **The statement of `GX.HyphypTachyon.hyphypConcl_of_hyps`, derived from this file**, by the printed route: `H̄` is not a disc, so `C` is hyperbolic of degree `0` (`bbsprop:hypdegree0`), so the conclusion. -/
theorem hyphypConcl_again (h : HyphypHyps A T H C) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ T ∩ sTwo A, HasHolonomyAt A x) :
    HyphypConcl A T C := by
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  obtain ⟨⟨E, D, hD⟩, hall⟩ := HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle h.surface (Or.inr hp) h.adjacent.subset_photonPart h.adjacent.circle hH
    (fun z hz => (h.adjacent.subset hz).2) h.completion_not_disk
  obtain ⟨⟨f, hf, -⟩, h1⟩ := hall E D hD
  exact (black_hole_of_fixed h.surface hp h.mem_dsRegions hh hH h.adjacent hD hf (h1 f hf).1).1

end Check

/-! ## 5. Two hypotheses are needed -/

section Needed

/-- **« Causal » cannot be dropped**: the regular HS-torus (l.2162–2166), every `ζ > 0`, both signs `b`. It is compact, connected, without singular point, so positive and without point of `S₂` or of high degree; `C` is hyperbolic of degree `0` from the side of `H`. But `T` contains a closed causal curve, the conclusion fails, and `T` is adjacent
to the hyperbolic region of the other sign too. -/
theorem causal_needed {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let T := TorusAdjacent.dsReg ζ true
    let H := A.hypPart b
    let C := TorusAdjacent.photonCircle ζ true b
    IsSingularHSSurface _ A ∧ CompactSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧ ConnectedSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧ A.sing = ∅ ∧ A.IsPositiveGlue ∧
      (∀ x ∈ sTwo A, HasHolonomyAt A x) ∧ (∀ x ∈ A.sing, ¬ A.HasHighDegreeAt x) ∧ T ∈ A.dsRegions ∧ H ∈ A.hypRegions b ∧ IsAdjacentAlong A T H C ∧
      (∃ E D, ∃ f : GTilde, IsHypSidePair A C H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f ∧ ¬ Function.Surjective D) ∧
      (∃ γ : ℝ → Orbits (Multiplicative ℤ) (HSTorus ζ), A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ ¬ HyphypConcl A T C ∧
      A.hypPart (!b) ∈ A.hypRegions (!b) ∧ IsAdjacentAlong A T (A.hypPart (!b)) (TorusAdjacent.photonCircle ζ true (!b)) := by
  intro A T H C
  obtain ⟨hK, hA, hT, -, hc, -⟩ := AnnulusFullTurn.no_ccc_needed_torus hζ b
  obtain ⟨-, -, -, -, hH, -, -, -, -, -, E, D, f, hP, hf, hfix, hhy⟩ := HypDegreeLightlike.instance_torus hζ b
  have hs : A.sing = ∅ := hsTorusQuotient_sing hζ
  have hs' : ∀ x, x ∉ A.sing := fun x hx => by rw [hs] at hx; exact hx
  exact ⟨hA, hK, TorusAdjacent.connectedSpace_torus hζ, hs, fun x hx => absurd hx (hs' x), fun x hx => absurd (sTwo_subset_sing hx) (hs' x), fun x hx => absurd hx (hs' x),
    hT, hH, TorusAdjacent.isAdjacentAlong hζ true b, ⟨E, D, f, hP, hf, hfix, hhy, (fixed_iff_not_surjective hP hf).1 hfix⟩, hc,
    not_hyphypConcl (fun x => ⟨fun ⟨L, _, K, hK, _⟩ => hs' x hK.mem_sing, fun ⟨L, _, K, hK, _⟩ => hs' x hK.mem_sing⟩) _ _,
    (HypDegreeLightlike.instance_torus hζ (!b)).2.2.2.2.1, TorusAdjacent.isAdjacentAlong hζ true (!b)⟩

/-- **With `A.IsPositive` in place of `A.IsPositiveGlue` the statement is false**: the completed double `S̄₂` of `GX.HyphypTachyon.isPositive_not_enough`, closed, connected, causal, without point of `S₂`; `C` is hyperbolic of degree `0` from the side of `H`, and the conclusion fails. The author means `A.IsPositiveGlue` (OQ-179, DEC-388). -/
theorem isPositive_not_enough : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M) (T H C : Set M) (b : Bool),
    IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ sTwo A = ∅ ∧ T ∈ A.dsRegions ∧ H ∈ A.hypRegions b ∧ IsAdjacentAlong A T H C ∧
      (∃ E D, ∃ f : GTilde, IsHypSidePair A C H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f ∧ ¬ Function.Surjective D) ∧
      ¬ HyphypConcl A T C := by
  obtain ⟨M, _, A, T, H, C, h, hp, hng, hs, hn⟩ := HyphypTachyon.isPositive_not_enough
  obtain ⟨b, hH⟩ := h.mem_hypRegions
  obtain ⟨⟨E, D, hD⟩, hall⟩ := HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle h.surface (Or.inl hp) h.adjacent.subset_photonPart h.adjacent.circle hH
    (fun z hz => (h.adjacent.subset hz).2) h.completion_not_disk
  obtain ⟨⟨f, hf, -⟩, h1⟩ := hall E D hD
  obtain ⟨h2, h3, -⟩ := h1 f hf
  exact ⟨M, inferInstance, A, T, H, C, b, h.surface, hp, hng, hs, h.mem_dsRegions, hH, h.adjacent, ⟨E, D, f, hD, hf, h2, h3, (fixed_iff_not_surjective hD hf).1 h2⟩, hn⟩

end Needed

/-! ## 6. Instances -/

section Instances

/-- **All the hypotheses of `whole_surface` at once**, and so those of `black_hole` and `black_hole_of_fixed`, for the lifted holonomy `f`. -/
structure Example {M : Type} [TopologicalSpace M] (A : SingularHSStructure M) (b : Bool) (T H C : Set M) (f : GTilde) : Prop where
  surface : IsClosedCausalHSSurface A
  positive : A.IsPositiveGlue
  holonomy : ∀ x ∈ sTwo A, HasHolonomyAt A x
  mem_ds : T ∈ A.dsRegions
  mem_hyp : H ∈ A.hypRegions b
  adjacent : IsAdjacentAlong A T H C
  pair : ∃ E D, IsHypSidePair A C H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ ¬ Function.Surjective D
  fixed : ∃ y, f y = y

/-- **Hyperbolic of degree `0`, the first alternative**, both signs: the suspension of a BTZ-like circle. `H` is an open annulus and `H̄ = H`; `T` is an open disc. -/
theorem instance_btz (b : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (Δ : K.DevData) (T H C : Set (BiSusp L)) (f : GTilde),
    K.HasType (GammaLinkCircle.btzType b) ∧ Example Δ.suspStructure b T H C f ∧ GTilde.IsHyperbolic f ∧ IsOpenAnnulus H ∧ hypCompletion Δ.suspStructure H = H ∧
      IsOpenDisk T ∧ HolePicture Δ.suspStructure b T H C := by
  obtain ⟨L, _, K, Δ, hK⟩ := HyphypTachyon.exists_btz b
  haveI := K.nonempty
  obtain ⟨-, hp, T, H, C, h, ⟨hH, -, h3, h4⟩, ⟨h5, -, -⟩, -⟩ := btz_hyphyp Δ hK
  have hs := (HyphypRegular.instance_btz Δ hK).1.hyps.btz
  have hh : ∀ x ∈ sTwo Δ.suspStructure, HasHolonomyAt Δ.suspStructure x := fun x hx =>
    absurd hx (HyphypTachyon.notMem_sTwo_of_btz (hs x (sTwo_subset_sing hx) (sTwo_subset_dsPart hx)))
  have hHm : H ∈ Δ.suspStructure.hypRegions b := by rw [hH]; rfl
  obtain ⟨⟨E, D, hD⟩, hall⟩ := HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle h.surface (Or.inr hp) h.adjacent.subset_photonPart h.adjacent.circle hHm
    (fun z hz => (h.adjacent.subset hz).2) h.completion_not_disk
  obtain ⟨⟨f, hf, -⟩, h1⟩ := hall E D hD
  obtain ⟨h2, h6, -⟩ := h1 f hf
  exact ⟨L, inferInstance, K, Δ, T, H, C, f, hK, ⟨h.surface, hp, hh, h.mem_dsRegions, hHm, h.adjacent, ⟨E, D, hD, hf, (fixed_iff_not_surjective hD hf).1 h2⟩, h2⟩, h6, h3, h4, h5,
    (black_hole_of_fixed h.surface hp h.mem_dsRegions (fun x hx => hh x hx.2) hHm h.adjacent hD hf h2).2.1⟩

/-- **Parabolic of degree `0`, the second alternative**, both signs: the suspension of an extreme BTZ-like circle. `T` is an open annulus with one extreme end; `H` is not a disc, but `H̄`, `H` with one cuspidal point, is one, so this surface is not covered by `bbsprop:hyphyp`. -/
theorem instance_extreme (b : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (Δ : K.DevData) (T H C : Set (BiSusp L)) (f : GTilde),
    K.HasType (.extremeBTZ (!b)) ∧ Example Δ.suspStructure b T H C f ∧ GTilde.IsParabolic f ∧ ¬ IsOpenDisk H ∧ IsOpenDisk (hypCompletion Δ.suspStructure H) ∧
      IsOpenAnnulus T ∧ HolePicture Δ.suspStructure b T H C := by
  obtain ⟨L, _, K, Δ, H, C, hK, hS, -, hp, h2, hdisc, ⟨E, D, f, hD, hf, hfix, hpar⟩, -⟩ := HypDegreeHyperbolic.completion_needed b
  obtain ⟨hex, T, hT, H', hH', C', hadj, hone, -, hext, hfr, -⟩ := HyphypRegular.instance_extreme Δ hK
  rw [Bool.not_not] at hH'
  have hA := hS.isSingularHSSurface
  haveI := hS.compactSpace
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hCP : C ⊆ Δ.suspStructure.photonPart := by obtain ⟨z, -, hz⟩ := h2.component; rw [hz]; exact connectedComponentIn_subset _ _
  obtain ⟨z, hz, hzC⟩ := id h2.component
  have hzm : z ∈ C := hzC ▸ mem_connectedComponentIn hz
  obtain rfl : C = C' := by
    have := (HypDegreeLightlike.photonCircle_eq_component hA hhd hCP h2.circle hzm).2
    rw [hone] at this; exact this
  obtain ⟨-, rfl⟩ := (sides_of_isAdjacentAlong hA hhd hT hH' hadj).hyp_unique b H h2.region ⟨z, hzm, h2.subset hzm⟩
  have hh : ∀ x ∈ sTwo Δ.suspStructure, HasHolonomyAt Δ.suspStructure x := fun x hx =>
    absurd hx (HyphypTachyon.notMem_sTwo_of_btz (hex.hyps.btz x (sTwo_subset_sing hx) (sTwo_subset_dsPart hx)))
  have h := (black_hole_of_fixed hS hp hT (fun x hx => hh x hx.2) h2.region hadj hD hf hfix).2.1
  refine ⟨L, inferInstance, K, Δ, T, H, C, f, hK, ⟨hS, hp, hh, hT, h2.region, hadj, ⟨E, D, hD, hf, (fixed_iff_not_surjective hD hf).1 hfix⟩, hfix⟩, hpar, fun h => h2.no_disc h.2, hdisc, ?_, h⟩
  rcases h.hole with ⟨-, h4, -⟩ | ⟨h4, -⟩
  · exfalso
    haveI := K.nonempty
    have hx : @BiSusp.north L K.nonempty ∈ C := by rw [← h4, hfr]; exact mem_insert _ _
    exact HyphypNoTachyon.nonisolated_of_mem (by rw [hone]; rfl) hx (ThierryAssembly.isIsolatedPt_of_isExtremeBTZLikeAt hext)
  · exact h4

end Instances

end GX.BlackHole
