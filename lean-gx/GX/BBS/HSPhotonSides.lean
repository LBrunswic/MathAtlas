import GX.BBS.HSPhotonSidesApex
import GX.BBS.HSHyphypNonPositive
import GX.BBS.HSPhotonGlobal

/-!
# BBS § 5, research: the two sides of the photons, one de Sitter region and one hyperbolic region along each circle of photons, one region around each isolated photon, and `H̄` is open

Target `T-bbs-photon-sides` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md` N62 § 4).
`papers/bbs/legacy/labeled/colI_v1.tex` l.1866–1890, l.1898–1907 and l.1941–1942. No label is marked:
l.1866–1907 carries no `\label`, and of `bbsprop:hypdegree0` only the word « open » of its
hypothesis (l.1941) is proved. The local half is `GX.BBS.HSPhotonSidesApex`.

> Consider first the hyperbolic side, *i.e.* the component $A_{H}$ of $A \setminus C$ comprising
> time-like elements. Reducing $A$ if necessary we can assume that $A_{H}$ is contained in one
> hyperbolic region. (l.1900–1901) […] Consider now the component $A_{S}$ in the de Sitter region
> adjacent to $C$. (l.1907)
>
> The boundary of every hyperbolic region is a finite union of circles of photons and of cuspidal
> (parabolic) singularities. (l.1880–1881) […] Every de Sitter region is a singular dS surface,
> whose closure is compact and with boundary made of circles of photons and of a finite number of
> extreme parabolic singularities. (l.1888–1890)
>
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. (l.1941–1942)

## Main declarations (all proved, 0 `sorry`)

All names in `GX.PhotonSides`; `A : GX.SingularHSStructure M`, `𝒫 = A.photonPart`,
`hypAll A = ℍ²₊(Σ) ∪ ℍ²₋(Σ)`.

* **The sign of a photon.** `bdPart A b` (`∂ℍ²±(Σ)`, defined as `hypPart` is); every photon of a
  singular HS-surface has one sign (`exists_mem_bdPart`, `bdPart_sign_unique`), and near a photon of
  sign `b` there is no point of `ℍ²(Σ)` of the other sign (`exists_nhds_disjoint_hypPart`).
* **`Sides A Z b D H`**: `D` is a de Sitter region and `H` a hyperbolic region of sign `b`; the points
  of `Z` have sign `b` and lie in `closure D` and `closure H`; an open `W ⊇ Z` has all its de Sitter
  points in `D` and all its hyperbolic points, of either sign, in `H`; no other region, of either kind
  or sign, has a point of `Z` in its closure. `Sides.existsUnique`: the form « exactly one de Sitter
  region, exactly one hyperbolic region over both signs ».
* **(1)** `photon_sides`: in a singular HS-surface, for a photon `x` with `¬ A.HasHighDegreeAt x`,
  not isolated in `𝒫`, there are `b`, `D`, `H` with `Sides A {x} b D H`. `germs_of_photon`: the local
  statement, for every neighbourhood of `x`.
* **(3)** `component_sides`, `component_existsUnique`: for `Z ∈ nonisolatedComponents 𝒫`, in a singular
  HS-surface no singular photon of which has degree `≥ 4`; `component_existsUnique_of_isCausal`
  through `not_highDegree_of_isCausal`. `sides_of_isPreconnected`: for every connected set `Z` of
  non-isolated photons. `sides_of_isAdjacentAlong`: if `T` is adjacent to `H` along `Z` in the sense
  of DEC-314 (a), `T` and `H` are the sides of `Z`.
* **(2)** `PuncturedIn A x U`: `x` has a non-empty punctured neighbourhood inside `U`, and is in the
  closure of `U` and of no other region. `cuspidal_puncturedIn`: a point with a link at `p̄` of type
  `.cuspidal b`, in every singular HS-structure: `U` is a hyperbolic region, of sign `b`.
  `extremeBTZ_puncturedIn`: type `.extremeBTZ b`, `U` a de Sitter region. `cuspidal_germ`,
  `extremeBTZ_germ`: the `OneGerm` behind them. `isolated_photon_sides`: an
  isolated photon of a singular HS-surface with no singularity of degree `≥ 4` there is in one
  of these two situations, given by the common type of all its links at `p̄`.
* **`H̄` is open** (l.1941): `isOpen_hypCompletion`, for `GX.HyphypNonPositive.hypCompletion`
  (DEC-314 (b)), every hyperbolic region of every singular HS-surface; no hypothesis on degrees.
* **Instances.** `hs2_sides b` (`HS²`, each circle `∂ℍ²±`, with sides `dS²` and `ℍ²±`);
  `exists_massless_sides b c` (the four types `.lightlike b c 2`); `exists_trivialHolonomy_sides b`;
  `exists_cuspidal_punctured b` (with `H̄` open and `H̄ ≠ H`), `exists_extremeBTZ_punctured b`;
  `assembled_sides` (the completed double of `GX.BBS.HSPosposBothAssembly`: four circles of photons
  through one singularity of degree `2` each, for every `Assembled`), `exists_double_sides c` (the
  double at `ζ = 1`, `λ = −1` and `λ = 1`, one for each sign `c` of the light-like type, the four
  circles of each).

## Hypothesis checklist

| N62 § 4 / BBS | here |
|---|---|
| « a closed connected positive causal HS-surface » (l.1862) | ⚠ weakened: a singular HS-surface; compactness, connectedness and positivity are not used, also in (3) |
| « no singularity of degree `≥ 4` » (l.1116) | ✓ (1) `¬ A.HasHighDegreeAt x` at the one point `x`; (3) `∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x`, the hypothesis of `GX.BBS.HSPhotonGlobal`. It follows from the first clause of `A.IsCausal`; the CCC clause is not used |
| « `x` is not isolated in `photonPart` » | ✓ `¬ IsIsolatedPt A.photonPart x` |
| (2) « if its links at `p̄` have type `.cuspidal b` » | ⚠ weakened: one link of that type, no degree hypothesis, every `SingularHSStructure` |
| `H̄` open « under the same hypothesis » | ⚠ weakened: no degree hypothesis (`H̄` adds cuspidal points only) |

## SCOPE (disclosed)

* **(a)** `Sides.collar` is a neighbourhood of `Z`, as far as the regions are concerned. That `Z` has
  an annular neighbourhood (l.1898), cut by `Z` into two annuli, is not claimed.
* **(b)** That the frontier of a region is a finite union of circles of photons and of cuspidal,
  respectively extreme BTZ-like, points (l.1880–1881, l.1889–1890) is not stated here.
* **(c)** The hypothesis on degrees in (1) and (3) is not shown to be necessary.
* **(d)** `Sides` says that all the de Sitter points near `Z` are in the one region `D`. It does not
  say by itself that an annular `D` reaches `Z` by one end only. That follows from the local
  statement `germs_of_photon`, not from `Sides`, and is proved in `GX.BBS.HSAnnulusSides`.
* **(e)** That `D` and `H` differ for two circles, or that `H̄` is a surface of finite type, is not
  claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through the
strict `GX.BBS` modules only (DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX.PhotonSides

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The sign of a photon -/

section Sign

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}

/-- **The photons of sign `b`**, `∂ℍ²±(Σ)`: the regular points read in `∂ℍ²±`, and the singular
points with a link at `p̄` at a point of `∂ℍ²±` (`b = true` future), as `hypPart` for `ℍ²±`. -/
def bdPart (A : SingularHSStructure M) (b : Bool) : Set M :=
  A.regPiece (bdPiece b) ∪ A.singPiece (bdPiece b)

theorem bdPart_subset_readIn (b : Bool) :
    bdPart A b ⊆ PosposBothAssembly.readIn A (PosposBothAssembly.signSet b) := by
  rintro y (hy | ⟨L, _, C, hC, hp⟩)
  · exact PosposBothAssembly.mem_readIn_of_regPiece hy
  · exact PosposBothAssembly.mem_readIn_of_isApexLink hC (HS.region_eq_of_mem hp)

/-- **Every photon of a singular HS-surface has a sign.** -/
theorem exists_mem_bdPart (hA : IsSingularHSSurface M A) (hx : x ∈ A.photonPart) :
    ∃ b, x ∈ bdPart A b := by
  by_cases hs : x ∈ A.sing
  · obtain ⟨⟨L, _, C, hC⟩, h⟩ := hA.photon_sing_lightlike hs hx
    rcases h L inferInstance C hC with h | h
    · exact ⟨true, Or.inr ⟨L, inferInstance, C, hC, h⟩⟩
    · exact ⟨false, Or.inr ⟨L, inferInstance, C, hC, h⟩⟩
  · obtain ⟨e, he, hxe⟩ := A.exists_chart hs
    rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hs).1 hx e he hxe with h | h
    · exact ⟨true, Or.inl ⟨e, he, hxe, h⟩⟩
    · exact ⟨false, Or.inl ⟨e, he, hxe, h⟩⟩

/-- A photon has one sign only. -/
theorem bdPart_sign_unique (hx : x ∈ A.photonPart) {b b' : Bool} (h : x ∈ bdPart A b)
    (h' : x ∈ bdPart A b') : b = b' := by
  by_contra hne
  have h1 := bdPart_subset_readIn b h
  have h2 := bdPart_subset_readIn b' h'
  cases b <;> cases b'
  · exact hne rfl
  · exact PosposBothAssembly.not_mem_readIn_both hx h2 h1
  · exact PosposBothAssembly.not_mem_readIn_both hx h1 h2
  · exact hne rfl

/-- The points of `ℍ²∓(Σ)` are not read on the side `b = ±`. -/
theorem disjoint_readIn_hypPart (b : Bool) :
    Disjoint (PosposBothAssembly.readIn A (PosposBothAssembly.signSet b)) (A.hypPart !b) := by
  refine Set.disjoint_left.2 fun y h₁ h₂ => ?_
  have key : ∀ σ : HS 2, σ ∈ PosposBothAssembly.signSet b → HS.region σ ≠ hypPiece !b :=
    fun σ h => (PosposBothAssembly.mem_signSet_iff.1 h).1
  rcases h₁ with ⟨e, he, hye, hs⟩ | ⟨L, _, C, hC, hs⟩ <;> rcases h₂ with h₂ | h₂
  · exact key _ hs ((A.mem_regPiece_iff_region he hye).1 h₂)
  · exact (A.mem_regPiece_iff.1 ⟨e, he, hye, HS.mem_piece_region _⟩).1 (A.singPiece_subset_sing _ h₂)
  · exact A.regPiece_subset_compl_sing _ h₂ hC.mem_sing
  · obtain ⟨L', _, C', hC', hp⟩ := h₂
    exact key _ hs ((hC'.region_eq_all hC).trans (HS.region_eq_of_mem hp))

/-- **Near a photon of sign `b` there is no point of the other hyperbolic part.** -/
theorem exists_nhds_disjoint_hypPart {b : Bool} (hx : x ∈ bdPart A b) :
    ∃ V ∈ 𝓝 x, Disjoint V (A.hypPart !b) :=
  ⟨_, (PosposBothAssembly.isOpen_readIn_signSet b).mem_nhds (bdPart_subset_readIn b hx),
    disjoint_readIn_hypPart b⟩

theorem hypPart_subset_hypAll (b : Bool) : A.hypPart b ⊆ hypAll A := by
  cases b
  · exact subset_union_right
  · exact subset_union_left

theorem mem_hypAll_cases {y : M} (hy : y ∈ hypAll A) (b : Bool) :
    y ∈ A.hypPart b ∨ y ∈ A.hypPart !b := by
  cases b
  · exact hy.symm
  · exact hy

theorem exists_nhds_hypAll_eq {b : Bool} (hx : x ∈ bdPart A b) :
    ∃ V ∈ 𝓝 x, V ∩ hypAll A = V ∩ A.hypPart b := by
  obtain ⟨V, hV, hd⟩ := exists_nhds_disjoint_hypPart hx
  refine ⟨V, hV, Subset.antisymm ?_ (inter_subset_inter_right _ (hypPart_subset_hypAll b))⟩
  rintro y ⟨hyV, hy⟩
  exact ⟨hyV, (mem_hypAll_cases hy b).resolve_right (Set.disjoint_left.1 hd hyV)⟩

end Sign

/-! ## 2. (1) The two sides of a photon which is not isolated -/

section Sides

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}

/-- **The local statement at every non-isolated photon with no singularity of degree `≥ 4`**: `dS²(Σ)`
and `ℍ²(Σ) = ℍ²₊(Σ) ∪ ℍ²₋(Σ)` have one germ each at `x`. -/
theorem germs_of_photon (hA : IsSingularHSSurface M A) (hx : x ∈ A.photonPart)
    (hhd : ¬ A.HasHighDegreeAt x) (hni : ¬ IsIsolatedPt A.photonPart x) :
    OneGerm A.dsPart x ∧ OneGerm (hypAll A) x := by
  by_cases hs : x ∈ A.sing
  · obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks x hs
    obtain ⟨Δ, φ, h⟩ := exists_lightChart_of_isApexLink hC hx
    refine h.germs_of_ncard_two ?_
    have hT := C.hasType_linkType
    rcases hC.photon_types hx hhd hT with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, c, hb⟩ | hb <;> rw [hb] at hT
    · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨b, Or.inl rfl⟩ hT) hni
    · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨b, Or.inr rfl⟩ hT) hni
    · exact_mod_cast (Δ.ncard_zeros_of_lightlike hT).2
    · exact_mod_cast Δ.ncard_zeros_of_trivialHolonomy h.null hT
  · obtain ⟨p, Δ, φ, h⟩ := exists_lightChart_of_regular hs hx
    refine h.germs_of_ncard_two ?_
    have hr : HS.region p ≠ .hypPlus ∧ HS.region p ≠ .hypMinus := by
      have hq : ¬ Causal.Flat.minkQ (p : 𝕄) < 0 := h.null.not_lt
      rw [← region_eq_hypPiece_iff] at hq
      exact ⟨fun h' => hq ⟨true, h'⟩, fun h' => hq ⟨false, h'⟩⟩
    exact_mod_cast Δ.ncard_zeros_of_trivialHolonomy h.null (hasType_regular hr)

/-- **The sides of a set `Z` of photons**: `D` is a de Sitter region and `H` a hyperbolic region of
sign `b`, the photons of `Z` have sign `b` and lie in the closures of `D` and of `H`; an open
neighbourhood `W` of `Z` has all its de Sitter points in `D` and all its hyperbolic points, of
either sign, in `H`; and no other region of either kind has a point of `Z` in its closure. -/
structure Sides (A : SingularHSStructure M) (Z : Set M) (b : Bool) (D H : Set M) : Prop where
  mem_ds : D ∈ A.dsRegions
  mem_hyp : H ∈ A.hypRegions b
  sign : Z ⊆ bdPart A b
  closure_ds : Z ⊆ closure D
  closure_hyp : Z ⊆ closure H
  collar : ∃ W, IsOpen W ∧ Z ⊆ W ∧ W ∩ A.dsPart ⊆ D ∧ W ∩ hypAll A ⊆ H
  ds_unique : ∀ D' ∈ A.dsRegions, (Z ∩ closure D').Nonempty → D' = D
  hyp_unique : ∀ b', ∀ H' ∈ A.hypRegions b', (Z ∩ closure H').Nonempty → b' = b ∧ H' = H

theorem hypRegions_subset {b : Bool} {H : Set M} (hH : H ∈ A.hypRegions b) : H ⊆ A.hypPart b := by
  obtain ⟨y, -, rfl⟩ := hH; exact connectedComponentIn_subset _ _

theorem dsRegions_subset {D : Set M} (hD : D ∈ A.dsRegions) : D ⊆ A.dsPart := by
  obtain ⟨y, -, rfl⟩ := hD; exact connectedComponentIn_subset _ _

/-- **(1) The two sides of a photon** (N62 § 4): in a singular HS-surface, a photon `x` which is not
isolated in the photon part and has no singularity of degree `≥ 4` has a de Sitter side `D` and a
hyperbolic side `H`, of the sign `b` of `x`. -/
theorem photon_sides (hA : IsSingularHSSurface M A) (hx : x ∈ A.photonPart)
    (hhd : ¬ A.HasHighDegreeAt x) (hni : ¬ IsIsolatedPt A.photonPart x) :
    ∃ b D H, Sides A {x} b D H := by
  obtain ⟨b, hb⟩ := exists_mem_bdPart hA hx
  obtain ⟨h1, h2⟩ := germs_of_photon hA hx hhd hni
  obtain ⟨V₀, hV₀, hd⟩ := exists_nhds_disjoint_hypPart hb
  obtain ⟨y, hy, ⟨V, hV, hVD⟩, hcl, huniq⟩ := h1.exists_component
  obtain ⟨z, hz, ⟨W, hW, hWH⟩, hclH, huniqH⟩ :=
    (h2.congr (exists_nhds_hypAll_eq hb)).exists_component
  refine ⟨b, connectedComponentIn A.dsPart y, connectedComponentIn (A.hypPart b) z, ⟨y, hy, rfl⟩,
    ⟨z, hz, rfl⟩, singleton_subset_iff.2 hb, singleton_subset_iff.2 hcl, singleton_subset_iff.2 hclH,
    ⟨interior (V ∩ W ∩ V₀), isOpen_interior, singleton_subset_iff.2
      (mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hV hW) hV₀)), ?_, ?_⟩, ?_, ?_⟩
  · rintro w ⟨hw, hwS⟩
    exact hVD ⟨(interior_subset hw).1.1, hwS⟩
  · rintro w ⟨hw, hwS⟩
    exact hWH ⟨(interior_subset hw).1.2, (mem_hypAll_cases hwS b).resolve_right
      (Set.disjoint_left.1 hd (interior_subset hw).2)⟩
  · rintro _ ⟨y', hy', rfl⟩ ⟨w, rfl, hw⟩
    exact huniq y' hy' hw
  · rintro b' _ ⟨z', hz', rfl⟩ ⟨w, rfl, hw⟩
    have hbb : b' = b := by
      by_contra hne
      obtain ⟨v, hv, hv'⟩ := mem_closure_iff_nhds.1 hw V₀ hV₀
      have := connectedComponentIn_subset _ _ hv'
      rw [Bool.eq_not_of_ne hne] at this
      exact Set.disjoint_left.1 hd hv this
    subst hbb
    exact ⟨rfl, huniqH z' hz' hw⟩

/-- **(1), the form of N62 § 4**: `x` is in the closure of exactly one de Sitter region and of
exactly one hyperbolic region over both signs. -/
theorem Sides.existsUnique {Z : Set M} (hZ : Z.Nonempty) {b : Bool} {D H : Set M}
    (h : Sides A Z b D H) : (∃! D', D' ∈ A.dsRegions ∧ Z ⊆ closure D') ∧
      (∃! H', (∃ b', H' ∈ A.hypRegions b') ∧ Z ⊆ closure H') := by
  obtain ⟨z, hz⟩ := hZ
  exact ⟨⟨D, ⟨h.mem_ds, h.closure_ds⟩, fun D' h' => h.ds_unique D' h'.1 ⟨z, hz, h'.2 hz⟩⟩,
    ⟨H, ⟨⟨b, h.mem_hyp⟩, h.closure_hyp⟩, fun H' ⟨⟨b', h1⟩, h2⟩ =>
      (h.hyp_unique b' H' h1 ⟨z, hz, h2 hz⟩).2⟩⟩

/-! ## 3. (3) Along a connected set of non-isolated photons -/

/-- **The region is locally constant along a connected set of photons.** -/
theorem sides_of_isPreconnected (hA : IsSingularHSSurface M A)
    {Z : Set M} (hZ : IsPreconnected Z) (hne : Z.Nonempty) (hZP : Z ⊆ A.photonPart)
    (hhd : ∀ x ∈ Z, ¬ A.HasHighDegreeAt x) (hni : ∀ x ∈ Z, ¬ IsIsolatedPt A.photonPart x) :
    ∃ b D H, Sides A Z b D H := by
  choose! b D H hS using fun x (hx : x ∈ Z) => photon_sides hA (hZP hx) (hhd x hx) (hni x hx)
  obtain ⟨x₀, hx₀⟩ := hne
  -- the regions agree at neighbouring points
  have hloc : ∀ x ∈ Z, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ Z, y ∈ W → b y = b x ∧ D y = D x ∧ H y = H x := by
    intro x hx
    obtain ⟨W, hW, hxW, h1, h2⟩ := (hS x hx).collar
    refine ⟨W, hW, hxW rfl, fun y hy hyW => ?_⟩
    have hyD : y ∈ closure (D x) := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨z, ⟨hzV, hzW⟩, hz⟩ := mem_closure_iff_nhds.1 ((hS y hy).closure_ds rfl) _
        (inter_mem hV (hW.mem_nhds hyW))
      exact ⟨z, hzV, h1 ⟨hzW, dsRegions_subset (hS y hy).mem_ds hz⟩⟩
    have hyH : y ∈ closure (H x) := by
      refine mem_closure_iff_nhds.2 fun V hV => ?_
      obtain ⟨z, ⟨hzV, hzW⟩, hz⟩ := mem_closure_iff_nhds.1 ((hS y hy).closure_hyp rfl) _
        (inter_mem hV (hW.mem_nhds hyW))
      exact ⟨z, hzV, h2 ⟨hzW, hypPart_subset_hypAll _ (hypRegions_subset (hS y hy).mem_hyp hz)⟩⟩
    obtain ⟨e1, e2⟩ := (hS y hy).hyp_unique _ _ (hS x hx).mem_hyp ⟨y, rfl, hyH⟩
    exact ⟨e1.symm, ((hS y hy).ds_unique _ (hS x hx).mem_ds ⟨y, rfl, hyD⟩).symm, e2.symm⟩
  choose! W hWo hxW hW using hloc
  have hall : ∀ y ∈ Z, b y = b x₀ ∧ D y = D x₀ ∧ H y = H x₀ := by
    set P : M → Prop := fun y => b y = b x₀ ∧ D y = D x₀ ∧ H y = H x₀
    set U := ⋃ y ∈ {y ∈ Z | P y}, W y with hU
    set U' := ⋃ y ∈ {y ∈ Z | ¬ P y}, W y with hU'
    have hUo : IsOpen U := isOpen_biUnion fun y hy => hWo y hy.1
    have hUo' : IsOpen U' := isOpen_biUnion fun y hy => hWo y hy.1
    have h1 : ∀ y ∈ Z, y ∈ U → P y := fun y hy hyU => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyU
      obtain ⟨e1, e2, e3⟩ := hW z hz.1 y hy hyz
      exact ⟨e1.trans hz.2.1, e2.trans hz.2.2.1, e3.trans hz.2.2.2⟩
    have h2 : ∀ y ∈ Z, y ∈ U' → ¬ P y := fun y hy hyU hP => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 hyU
      obtain ⟨e1, e2, e3⟩ := hW z hz.1 y hy hyz
      exact hz.2 ⟨e1.symm.trans hP.1, e2.symm.trans hP.2.1, e3.symm.trans hP.2.2⟩
    intro y hy
    by_contra hP
    obtain ⟨z, hz, hzU, hzU'⟩ := hZ U U' hUo hUo' (fun w hw => by
      by_cases hw' : P w
      · exact Or.inl (mem_iUnion₂.2 ⟨w, ⟨hw, hw'⟩, hxW w hw⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨w, ⟨hw, hw'⟩, hxW w hw⟩))
      ⟨x₀, hx₀, mem_iUnion₂.2 ⟨x₀, ⟨hx₀, rfl, rfl, rfl⟩, hxW x₀ hx₀⟩⟩
      ⟨y, hy, mem_iUnion₂.2 ⟨y, ⟨hy, hP⟩, hxW y hy⟩⟩
    exact h2 z hz hzU' (h1 z hz hzU)
  have hS' : ∀ y ∈ Z, Sides A {y} (b x₀) (D x₀) (H x₀) := fun y hy => by
    obtain ⟨e1, e2, e3⟩ := hall y hy
    rw [← e1, ← e2, ← e3]; exact hS y hy
  refine ⟨b x₀, D x₀, H x₀, (hS x₀ hx₀).mem_ds, (hS x₀ hx₀).mem_hyp, fun y hy => (hS' y hy).sign rfl,
    fun y hy => (hS' y hy).closure_ds rfl, fun y hy => (hS' y hy).closure_hyp rfl, ?_, ?_, ?_⟩
  · choose! V hVo hyV hV1 hV2 using fun y hy => (hS' y hy).collar
    refine ⟨⋃ y ∈ Z, V y, isOpen_biUnion hVo, fun y hy => mem_iUnion₂.2 ⟨y, hy, hyV y hy rfl⟩, ?_, ?_⟩
    · rintro z ⟨hz, hzS⟩
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
      exact hV1 y hy ⟨hzy, hzS⟩
    · rintro z ⟨hz, hzS⟩
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hz
      exact hV2 y hy ⟨hzy, hzS⟩
  · rintro D' hD' ⟨y, hy, hyD⟩
    exact (hS' y hy).ds_unique D' hD' ⟨y, rfl, hyD⟩
  · rintro b' H' hH' ⟨y, hy, hyH⟩
    exact (hS' y hy).hyp_unique b' H' hH' ⟨y, rfl, hyH⟩

/-- **(3) The two sides of a component `Z` of the non-isolated photons** (N62 § 4), in a singular
HS-surface no singular photon of which has degree `≥ 4`. Compactness is not used. -/
theorem component_sides (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {Z : Set M}
    (hZ : Z ∈ nonisolatedComponents A.photonPart) : ∃ b D H, Sides A Z b D H := by
  obtain ⟨x, hx, rfl⟩ := hZ
  have hsub := connectedComponentIn_subset (A.photonPart \ isolatedPts A.photonPart) x
  exact sides_of_isPreconnected hA isPreconnected_connectedComponentIn
    ⟨x, mem_connectedComponentIn hx⟩ (fun y hy => (hsub hy).1)
    (fun y hy h => by
      obtain ⟨L, _, C, hC, h'⟩ := h
      exact hhd y hC.mem_sing (hsub hy).1 ⟨L, inferInstance, C, hC, h'⟩)
    fun y hy h => (hsub hy).2 ⟨(hsub hy).1, h⟩

/-- **(3), the statement of the target**: `Z` lies in the closure of exactly one de Sitter region and
of exactly one hyperbolic region (over both signs). -/
theorem component_existsUnique (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {Z : Set M}
    (hZ : Z ∈ nonisolatedComponents A.photonPart) :
    (∃! D, D ∈ A.dsRegions ∧ Z ⊆ closure D) ∧
      (∃! H, (∃ b, H ∈ A.hypRegions b) ∧ Z ⊆ closure H) := by
  obtain ⟨b, D, H, h⟩ := component_sides hA hhd hZ
  obtain ⟨x, hx, rfl⟩ := hZ
  exact h.existsUnique ⟨x, mem_connectedComponentIn hx⟩

/-- **The degree hypothesis follows from causality** (`bbsdef:Hcausal`, first clause only). -/
theorem not_highDegree_of_isCausal (hc : A.IsCausal) :
    ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := fun x hx _ => hc.1 x hx

/-- **(3) in a causal singular HS-surface.** -/
theorem component_existsUnique_of_isCausal (hA : IsSingularHSSurface M A) (hc : A.IsCausal)
    {Z : Set M} (hZ : Z ∈ nonisolatedComponents A.photonPart) :
    (∃! D, D ∈ A.dsRegions ∧ Z ⊆ closure D) ∧
      (∃! H, (∃ b, H ∈ A.hypRegions b) ∧ Z ⊆ closure H) :=
  component_existsUnique hA (not_highDegree_of_isCausal hc) hZ

/-- **Adjacency along a circle of photons determines the two regions** (DEC-314 (a)): if `T` is
adjacent to `H` along `Z` (`IsAdjacentAlong`), with `T` a de Sitter region and `H` a hyperbolic one,
they are the two sides of `Z`. -/
theorem sides_of_isAdjacentAlong (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) {T H Z : Set M} {b : Bool}
    (hT : T ∈ A.dsRegions) (hH : H ∈ A.hypRegions b)
    (hZ : PosposBothAssembly.IsAdjacentAlong A T H Z) : Sides A Z b T H := by
  haveI := hA.1.t2Space
  obtain ⟨x, hx, hZe⟩ := hZ.component
  have hsub : Z ⊆ A.photonPart := hZe ▸ connectedComponentIn_subset _ _
  have hpre : IsPreconnected Z := hZe ▸ isPreconnected_connectedComponentIn
  obtain ⟨e⟩ := hZ.circle
  have hnt : Z.Nontrivial := by
    refine ⟨e.symm 1, (e.symm 1).2, e.symm (-1), (e.symm (-1)).2, fun h => ?_⟩
    have h2 := congrArg (Subtype.val : Circle → ℂ) (e.symm.injective (Subtype.ext h))
    norm_num at h2
  have hni : ∀ y ∈ Z, ¬ IsIsolatedPt A.photonPart y := by
    rintro y hy ⟨U, hU, hUy⟩
    obtain ⟨z, ⟨hzU, hzZ⟩, hzy⟩ := accPt_iff_nhds.1 (hpre.preperfect_of_nontrivial hnt y hy) U hU
    have : z ∈ U ∩ A.photonPart := ⟨hzU, hsub hzZ⟩
    rw [hUy] at this
    exact hzy this
  obtain ⟨b', D, H', h⟩ := sides_of_isPreconnected hA hpre hnt.nonempty hsub
    (fun y hy h => by
      obtain ⟨L, _, C, hC, h'⟩ := h
      exact hhd y hC.mem_sing (hsub hy) ⟨L, inferInstance, C, hC, h'⟩) hni
  obtain ⟨z, hz⟩ := hnt.nonempty
  have e1 := h.ds_unique T hT ⟨z, hz, (hZ.subset hz).1⟩
  obtain ⟨e2, e3⟩ := h.hyp_unique b H hH ⟨z, hz, (hZ.subset hz).2⟩
  rw [e1, e2, e3]; exact h

end Sides

/-! ## 4. (2) The isolated photons, and `H̄` is open -/

section Isolated

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}

/-- **`x` has a punctured neighbourhood inside the region `U`, and is in the closure of no other
region, de Sitter or hyperbolic.** -/
structure PuncturedIn (A : SingularHSStructure M) (x : M) (U : Set M) : Prop where
  nhds : ∃ V, IsOpen V ∧ x ∈ V ∧ (V \ {x}).Nonempty ∧ V \ {x} ⊆ U
  mem_closure : x ∈ closure U
  ds_unique : ∀ D ∈ A.dsRegions, x ∈ closure D → D = U
  hyp_unique : ∀ b, ∀ H ∈ A.hypRegions b, x ∈ closure H → H = U

/-- A set with one germ at `x` and containing a punctured neighbourhood: some component contains a
punctured neighbourhood. -/
theorem exists_punctured_component {S : Set M} (h : OneGerm S x) (hV : ∃ V ∈ 𝓝 x, V \ {x} ⊆ S) :
    ∃ y ∈ S, (∃ V, IsOpen V ∧ x ∈ V ∧ V \ {x} ⊆ connectedComponentIn S y) ∧
      x ∈ closure (connectedComponentIn S y) := by
  obtain ⟨V, hV, hVS⟩ := hV
  obtain ⟨y, hy, ⟨W, hW, hWS⟩, hcl, -⟩ := h.exists_component
  refine ⟨y, hy, ⟨interior (V ∩ W), isOpen_interior, mem_interior_iff_mem_nhds.2 (inter_mem hV hW),
    fun z hz => ?_⟩, hcl⟩
  have h1 := interior_subset hz.1
  exact hWS ⟨h1.2, hVS ⟨h1.1, hz.2⟩⟩

theorem puncturedIn_of {U : Set M} (hx : x ∈ A.photonPart)
    (hU : U ∈ A.dsRegions ∨ ∃ b, U ∈ A.hypRegions b)
    (hV : ∃ V, IsOpen V ∧ x ∈ V ∧ V \ {x} ⊆ U) (hcl : x ∈ closure U) : PuncturedIn A x U := by
  obtain ⟨V, hVo, hxV, hVU⟩ := hV
  have hxU : x ∉ U := fun h => by
    rcases hU with hU | ⟨b, hU⟩
    · exact notMem_dsPart_of_photon hx (dsRegions_subset hU h)
    · exact notMem_hypAll_of_photon hx (hypPart_subset_hypAll b (hypRegions_subset hU h))
  have hmeet : ∀ {S : Set M}, x ∉ S → x ∈ closure S → ∃ z ∈ S, z ∈ U := fun {S} hxS hS => by
    obtain ⟨z, hzV, hzS⟩ := mem_closure_iff.1 hS V hVo hxV
    exact ⟨z, hzS, hVU ⟨hzV, fun h => hxS (h ▸ hzS)⟩⟩
  refine ⟨⟨V, hVo, hxV, ?_, hVU⟩, hcl, fun D hD hxD => ?_, fun b H hH hxH => ?_⟩
  · obtain ⟨z, hzV, hzU⟩ := mem_closure_iff.1 hcl V hVo hxV
    exact ⟨z, hzV, fun h => hxU (h ▸ hzU)⟩
  · obtain ⟨z, hzD, hzU⟩ := hmeet
      (fun h => notMem_dsPart_of_photon hx (dsRegions_subset hD h)) hxD
    rcases hU with hU | ⟨b, hU⟩
    · by_contra hne
      exact Set.disjoint_left.1 (A.pairwiseDisjoint_dsRegions hD hU hne) hzD hzU
    · exact absurd (dsRegions_subset hD hzD)
        (Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (hypRegions_subset hU hzU))
  · obtain ⟨z, hzH, hzU⟩ := hmeet (fun h => notMem_hypAll_of_photon hx
      (hypPart_subset_hypAll b (hypRegions_subset hH h))) hxH
    have hzb := hypRegions_subset hH hzH
    rcases hU with hU | ⟨b', hU⟩
    · exact absurd (dsRegions_subset hU hzU) (Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hzb)
    · have hzb' := hypRegions_subset hU hzU
      have hbb : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd hzb (Set.disjoint_left.1 A.disjoint_hypPart hzb')
        · exact absurd hzb' (Set.disjoint_left.1 A.disjoint_hypPart hzb)
        · rfl
      subst hbb
      by_contra hne
      exact Set.disjoint_left.1 (A.pairwiseDisjoint_hypRegions b hH hU hne) hzH hzU

/-- **The germ at a cuspidal photon**: at a point with a link at `p̄` of type `.cuspidal b`, a photon
of sign `b`, `ℍ²±(Σ)` of sign `b` has one germ and contains a punctured neighbourhood. -/
theorem cuspidal_germ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) {b : Bool} (hC : C.HasType (.cuspidal b)) :
    x ∈ A.photonPart ∧ x ∈ bdPart A b ∧ OneGerm (A.hypPart b) x ∧
      ∃ V ∈ 𝓝 x, V \ {x} ⊆ A.hypPart b := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inl rfl⟩ hC).1
  have hx : x ∈ A.photonPart := h.mem_photonPart_iff_minkQ.2 hp
  have hb : x ∈ bdPart A b := by
    refine Or.inr ⟨L, inferInstance, C, h, HS.mem_piece_iff_region.2 ?_⟩
    obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
    cases b <;> exact hT.1
  obtain ⟨Δ, φ, hφ⟩ := exists_lightChart_of_isApexLink h hx
  obtain ⟨h₀, hh0, hneg⟩ := exists_ht_neg_of_neg Δ.continuous_photonB Δ.continuous_photonQ
    Δ.photonB_add_int Δ.photonQ_add_int (photonB_neg_of_cuspidal Δ hC)
  have hrd := fun y hy s t ht0 htπ he => hφ.mem_hypAll_iff (y := y) hy (s := s) (t := t) ht0 htπ he
  have hg := (hφ.oneGerm (notMem_hypAll_of_photon hx) hrd (planeGerm_of_forall hh0 hneg)).congr
    (exists_nhds_hypAll_eq hb)
  obtain ⟨V, hV, hVS⟩ := hφ.punctured hrd hh0 hneg
  obtain ⟨W, hW, hWe⟩ := exists_nhds_hypAll_eq hb
  refine ⟨hx, hb, hg, V ∩ W, inter_mem hV hW, fun z hz => ?_⟩
  have : z ∈ W ∩ A.hypPart b := hWe ▸ ⟨hz.1.2, hVS ⟨hz.1.1, hz.2⟩⟩
  exact this.2

/-- **(2) A cuspidal photon**: a point with a link at `p̄` of type `.cuspidal b` has a punctured
neighbourhood inside one hyperbolic region, of sign `b`. In every singular HS-structure. -/
theorem cuspidal_puncturedIn {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) {b : Bool} (hC : C.HasType (.cuspidal b)) :
    x ∈ bdPart A b ∧ ∃ H ∈ A.hypRegions b, PuncturedIn A x H := by
  obtain ⟨hx, hb, hg, hV⟩ := cuspidal_germ h hC
  obtain ⟨y, hy, h1, h2⟩ := exists_punctured_component hg hV
  have hH : connectedComponentIn (A.hypPart b) y ∈ A.hypRegions b := ⟨y, hy, rfl⟩
  exact ⟨hb, _, hH, puncturedIn_of hx (Or.inr ⟨b, hH⟩) h1 h2⟩

/-- **The germ at an extreme BTZ-like photon**: at a point with a link at `p̄` of type
`.extremeBTZ b`, a photon of sign `b`, `dS²(Σ)` has one germ and contains a punctured
neighbourhood. -/
theorem extremeBTZ_germ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    x ∈ A.photonPart ∧ x ∈ bdPart A b ∧ OneGerm A.dsPart x ∧ ∃ V ∈ 𝓝 x, V \ {x} ⊆ A.dsPart := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  have hx : x ∈ A.photonPart := h.mem_photonPart_iff_minkQ.2 hp
  have hb : x ∈ bdPart A b := by
    refine Or.inr ⟨L, inferInstance, C, h, HS.mem_piece_iff_region.2 ?_⟩
    obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
    cases b <;> exact hT.1
  obtain ⟨Δ, φ, hφ⟩ := exists_lightChart_of_isApexLink h hx
  obtain ⟨h₀, hh0, hpos⟩ := exists_ht_pos_of_pos Δ.continuous_photonB Δ.continuous_photonQ
    Δ.photonB_add_int Δ.photonQ_add_int (photonB_pos_of_extremeBTZ Δ hC)
  have hrd := fun y hy s t ht0 htπ he => hφ.mem_dsPart_iff (y := y) hy (s := s) (t := t) ht0 htπ he
  exact ⟨hx, hb, hφ.oneGerm (notMem_dsPart_of_photon hx) hrd (planeGerm_of_forall hh0 hpos),
    hφ.punctured hrd hh0 hpos⟩

/-- **(2) An extreme BTZ-like photon**: a point with a link at `p̄` of type `.extremeBTZ b` has a
punctured neighbourhood inside one de Sitter region. In every singular HS-structure. -/
theorem extremeBTZ_puncturedIn {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : A.IsApexLink x C) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    x ∈ bdPart A b ∧ ∃ D ∈ A.dsRegions, PuncturedIn A x D := by
  obtain ⟨hx, hb, hg, hV⟩ := extremeBTZ_germ h hC
  obtain ⟨y, hy, h1, h2⟩ := exists_punctured_component hg hV
  have hD : connectedComponentIn A.dsPart y ∈ A.dsRegions := ⟨y, hy, rfl⟩
  exact ⟨hb, _, hD, puncturedIn_of hx (Or.inl hD) h1 h2⟩

/-- **(2) The isolated photons** (N62 § 4): in a singular HS-surface, an isolated photon with no
singularity of degree `≥ 4` is singular, of a sign `b`, and either all its links at `p̄` have type
`.cuspidal b` and it has a punctured neighbourhood inside one hyperbolic region, of sign `b`, or
they all have type `.extremeBTZ b` and it has one inside one de Sitter region. -/
theorem isolated_photon_sides (hA : IsSingularHSSurface M A) (hx : x ∈ A.photonPart)
    (hhd : ¬ A.HasHighDegreeAt x) (hiso : IsIsolatedPt A.photonPart x) :
    x ∈ A.sing ∧ ∃ b, x ∈ bdPart A b ∧
      (((∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
          C.HasType (.cuspidal b)) ∧ ∃ H ∈ A.hypRegions b, PuncturedIn A x H) ∨
        ((∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
          C.HasType (.extremeBTZ b)) ∧ ∃ D ∈ A.dsRegions, PuncturedIn A x D)) := by
  have hs : x ∈ A.sing := by
    by_contra hs
    exact (A.hasRealLineChart_photonPart hs hx).nonisolated hiso
  obtain ⟨L, _, C, h⟩ := hA.hasApexLinks x hs
  have hT := C.hasType_linkType
  have hall : ∀ (L' : Type) [TopologicalSpace L'] (C' : GammaLinkCircle L'), A.IsApexLink x C' →
      C'.HasType C.linkType := fun L' _ C' hC' => by
    rw [GammaLinkCircle.hasType_iff]; exact h.linkType_eq hC'
  refine ⟨hs, ?_⟩
  rcases h.photon_types hx hhd hT with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, c, hb⟩ | hb <;> rw [hb] at hT hall
  · obtain ⟨h1, h2⟩ := cuspidal_puncturedIn h hT
    exact ⟨b, h1, Or.inl ⟨hall, h2⟩⟩
  · obtain ⟨h1, h2⟩ := extremeBTZ_puncturedIn h hT
    exact ⟨b, h1, Or.inr ⟨hall, h2⟩⟩
  · obtain ⟨U, hU, hxU, f, hf, -, hr⟩ := h.photon_interval_of_lightlike_two hT
    exact absurd hiso (HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hr⟩)
  · obtain ⟨U, hU, hxU, f, hf, -, hr⟩ :=
      h.photon_interval_of_trivialHolonomy_two (h.mem_photonPart_iff_minkQ.1 hx) hT
    exact absurd hiso (HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hr⟩)

/-- **`H̄` is open** (l.1941, « the open domain in `Σ` comprising `H` and all cuspidal singularities
contained in the closure of `H` »): for every hyperbolic region of every singular HS-surface. No
hypothesis on the degrees is needed. -/
theorem isOpen_hypCompletion (hA : IsSingularHSSurface M A) {b : Bool} {H : Set M}
    (hH : H ∈ A.hypRegions b) : IsOpen (HyphypNonPositive.hypCompletion A H) := by
  rw [isOpen_iff_mem_nhds]
  rintro x (hx | ⟨hx, L, _, C, hC, b', hT⟩)
  · exact mem_of_superset ((hA.isOpen_of_mem_hypRegions hH).mem_nhds hx) subset_union_left
  · obtain ⟨-, H', -, hP⟩ := cuspidal_puncturedIn hC hT
    obtain ⟨V, hV, hxV, -, hVH⟩ := hP.nhds
    rw [← hP.hyp_unique b H hH hx] at hVH
    refine mem_of_superset (hV.mem_nhds hxV) fun y hy => ?_
    by_cases hyx : y = x
    · rw [hyx]; exact Or.inr ⟨hx, L, inferInstance, C, hC, b', hT⟩
    · exact Or.inl (hVH ⟨hy, hyx⟩)

end Isolated

/-! ## 5. Instances -/

section Instances

/-- **Instance (`HS²`)**: for each sign `b`, the circle of photons `∂ℍ²±` is a component of the
non-isolated photons, with de Sitter side `dS²` and hyperbolic side `ℍ²±`; the hypotheses of
`component_sides` hold. -/
theorem hs2_sides (b : Bool) :
    IsSingularHSSurface (HS 2) (SingularHSStructure.ofHSSurface (HS 2)) ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).sing,
        x ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart →
          ¬ (SingularHSStructure.ofHSSurface (HS 2)).HasHighDegreeAt x) ∧
      HS.piece 2 (bdPiece b) ∈
        nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart ∧
      Sides (SingularHSStructure.ofHSSurface (HS 2)) (HS.piece 2 (bdPiece b)) b
        (HS.piece 2 .deSitter) (HS.piece 2 (hypPiece b)) := by
  obtain ⟨-, hA, hhd, -, hN, -⟩ := photonPart_global_hs2
  have hZ : HS.piece 2 (bdPiece b) ∈
      nonisolatedComponents (SingularHSStructure.ofHSSurface (HS 2)).photonPart := by
    rw [hN]; cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ⟨hA, hhd, hZ, ?_⟩
  obtain ⟨b', D, H, h⟩ := component_sides hA hhd hZ
  obtain ⟨σ, hσ⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  have hσP : σ ∈ (SingularHSStructure.ofHSSurface (HS 2)).photonPart := by
    rw [SingularHSStructure.photonPart_ofHSSurface_hs2]; cases b
    · exact Or.inr hσ
    · exact Or.inl hσ
  have hb : b' = b := bdPart_sign_unique hσP (h.sign hσ) (Or.inl (by
    rw [SingularHSStructure.regPiece_ofHSSurface_hs2]; exact hσ))
  subst hb
  have hD := h.mem_ds
  have hH := h.mem_hyp
  rw [SingularHSStructure.dsRegions_ofHSSurface_hs2, mem_singleton_iff] at hD
  rw [SingularHSStructure.hypRegions_ofHSSurface_hs2, mem_singleton_iff] at hH
  rwa [hD, hH] at h

/-- The sign of an apex is that of the point of its link. -/
theorem sides_apex_sign {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}
    {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hC : A.IsApexLink x C) {b b' : Bool}
    (hx : x ∈ A.photonPart) (hp : HS.region C.pt = bdPiece b) {D H : Set M}
    (h : Sides A {x} b' D H) : b' = b :=
  bdPart_sign_unique hx (h.sign rfl)
    (Or.inr ⟨L, inferInstance, C, hC, HS.mem_piece_iff_region.2 hp⟩)

/-- **Instance (the massless particles)**: for each `b` and each `c`, the apex `p̄` of the suspension
of a circle of type `.lightlike b c 2` satisfies the hypotheses of `photon_sides` (singular
HS-surface, photon, no degree `≥ 4`, not isolated), and has its two sides, of sign `b`. -/
theorem exists_massless_sides (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c 2) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.sing ∧
      @BiSusp.north L C.nonempty ∈ Δ.suspStructure.photonPart ∧
      ¬ Δ.suspStructure.HasHighDegreeAt (@BiSusp.north L C.nonempty) ∧
      ¬ IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
      ∃ D H, Sides Δ.suspStructure {@BiSusp.north L C.nonempty} b D H := by
  obtain ⟨L, _, C, Δ, hC, hA, hs, hx, hhd, U, hU, hxU, f, hf, -, hr⟩ :=
    exists_massless_photon_sing_local b c
  haveI := C.nonempty
  have hni : ¬ IsIsolatedPt Δ.suspStructure.photonPart (BiSusp.north L) :=
    HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hr⟩
  obtain ⟨b', D, H, h⟩ := photon_sides hA hx hhd hni
  have hp : HS.region C.pt = bdPiece b := by
    obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
    cases c <;> exact hT.1
  have hb := sides_apex_sign Δ.isApexLink_north hx hp h
  subst hb
  exact ⟨L, inferInstance, C, Δ, hC, hA, hs, hx, hhd, hni, D, H, h⟩

/-- **Instance (the trivial holonomy `δ²` at a point declared singular)**: for each `b`, at some
`p ∈ ∂ℍ²±` the regular link has type `.trivialHolonomy 2`, and the apex `p̄` of its suspension, for
every developing data, satisfies the hypotheses of `photon_sides` and has its two sides, of
sign `b`. -/
theorem exists_trivialHolonomy_sides (b : Bool) :
    ∃ p ∈ HS.piece 2 (bdPiece b), (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) ∧
      ∀ Δ : (GammaLinkCircle.regular p).DevData,
        IsSingularHSSurface (BiSusp (Link p)) Δ.suspStructure ∧
        @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∈ Δ.suspStructure.sing ∧
        @BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty ∈ Δ.suspStructure.photonPart ∧
        ¬ Δ.suspStructure.HasHighDegreeAt
          (@BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty) ∧
        ¬ IsIsolatedPt Δ.suspStructure.photonPart
          (@BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty) ∧
        ∃ D H, Sides Δ.suspStructure
          {@BiSusp.north (Link p) (GammaLinkCircle.regular p).nonempty} b D H := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  have hr : HS.region p = bdPiece b := HS.region_eq_of_mem hp
  have hC : (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) :=
    hasType_regular (by rw [hr]; cases b <;> decide)
  have hq : Causal.Flat.minkQ (p : 𝕄) = 0 := by cases b <;> exact hp.1
  refine ⟨p, hp, hC, fun Δ => ?_⟩
  haveI := (GammaLinkCircle.regular p).nonempty
  have hl := Δ.isApexLink_north
  have hx := hl.mem_photonPart_iff_minkQ.2 hq
  have hhd := Δ.not_hasHighDegreeAt
    (by rw [GammaLinkCircle.hasType_iff.1 hC]; simp [LinkType.IsHighDegree]) _ hl.mem_sing
  obtain ⟨U, hU, hxU, f, hf, -, hf'⟩ := hl.photon_interval_of_trivialHolonomy_two hq hC
  have hni : ¬ IsIsolatedPt Δ.suspStructure.photonPart (BiSusp.north (Link p)) :=
    HasRealLineChart.nonisolated ⟨U, hU, hxU, f, hf, hf'⟩
  obtain ⟨b', D, H, h⟩ := photon_sides Δ.isSingularHSSurface hx hhd hni
  have hb := sides_apex_sign hl hx hr h
  subst hb
  exact ⟨Δ.isSingularHSSurface, hl.mem_sing, hx, hhd, hni, D, H, h⟩

/-- **Instance of (2), cuspidal, and of the openness of `H̄`**: for each `b`, the apex `p̄` of the
suspension of a circle of type `.cuspidal b` is an isolated photon with a punctured neighbourhood in
a hyperbolic region `H` of sign `b`; `H̄` is open, contains `p̄`, and `H` does not. -/
theorem exists_cuspidal_punctured (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.cuspidal b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
      ¬ Δ.suspStructure.HasHighDegreeAt (@BiSusp.north L C.nonempty) ∧
      ∃ H ∈ Δ.suspStructure.hypRegions b,
        PuncturedIn Δ.suspStructure (@BiSusp.north L C.nonempty) H ∧
        IsOpen (HyphypNonPositive.hypCompletion Δ.suspStructure H) ∧
        @BiSusp.north L C.nonempty ∈ HyphypNonPositive.hypCompletion Δ.suspStructure H ∧
        @BiSusp.north L C.nonempty ∉ H := by
  obtain ⟨L, _, C, Δ, hC, hA, -, hx, hhd, hiso⟩ :=
    exists_cuspExtreme_photon_sing_local b (.cuspidal b) (Or.inl rfl)
  haveI := C.nonempty
  obtain ⟨-, H, hH, hP⟩ := cuspidal_puncturedIn Δ.isApexLink_north hC
  exact ⟨L, inferInstance, C, Δ, hC, hA, hiso, hhd, H, hH, hP, isOpen_hypCompletion hA hH,
    Or.inr ⟨hP.mem_closure, L, inferInstance, C, Δ.isApexLink_north, b, hC⟩,
    fun h => notMem_hypAll_of_photon hx (hypPart_subset_hypAll b (hypRegions_subset hH h))⟩

/-- **Instance of (2), extreme BTZ-like**: for each `b`, the apex `p̄` of the suspension of a circle of
type `.extremeBTZ b` is an isolated photon with a punctured neighbourhood in a de Sitter region. -/
theorem exists_extremeBTZ_punctured (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      IsIsolatedPt Δ.suspStructure.photonPart (@BiSusp.north L C.nonempty) ∧
      ¬ Δ.suspStructure.HasHighDegreeAt (@BiSusp.north L C.nonempty) ∧
      ∃ D ∈ Δ.suspStructure.dsRegions,
        PuncturedIn Δ.suspStructure (@BiSusp.north L C.nonempty) D := by
  obtain ⟨L, _, C, Δ, hC, hA, -, hx, hhd, hiso⟩ :=
    exists_cuspExtreme_photon_sing_local b (.extremeBTZ b) (Or.inr rfl)
  haveI := C.nonempty
  obtain ⟨-, D, hD, hP⟩ := extremeBTZ_puncturedIn Δ.isApexLink_north hC
  exact ⟨L, inferInstance, C, Δ, hC, hA, hiso, hhd, D, hD, hP⟩

section Double

open PosposBothAssembly PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
  {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}

/-- The completed double has no singularity of degree `≥ 4`, causal or not. -/
theorem assembled_not_highDegree (h : Assembled D hζ l Ψ) (x : SbarSpace D hζ) :
    ¬ (Sbar D hζ).HasHighDegreeAt x := by
  rintro ⟨L', _, C', hC', hd⟩
  obtain ⟨b, hb⟩ := HyphypNonPositive.linkType_of_assembled h hC'
  rw [hb] at hd
  simp [LinkType.IsHighDegree] at hd

/-- **Instance (the completed double `S̄₂` of `GX.BBS.HSPosposBothAssembly`)**, whose circles of
photons each pass through one light-like singularity of degree `2`: for each sign `b`, the circle
`circ b` through `apex₁ b` has the sides `Ψ(D_I)` and `ℍ²±(S̄₂)`, its image under the swap has the
sides `Ψ(D_J)` and `ℍ²±(S̄₂)`. -/
theorem assembled_sides (h : Assembled D hζ l Ψ) (b : Bool) :
    circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₁ D hζ b} ∧
      Sides (Sbar D hζ) (circ D hζ Ψ b) b (Ψ '' DI hζ l) ((Sbar D hζ).hypPart b) ∧
      Tbar D hζ '' circ D hζ Ψ b ∩ (Sbar D hζ).sing = {apex₂ D hζ b} ∧
      Sides (Sbar D hζ) (Tbar D hζ '' circ D hζ Ψ b) b (Ψ '' DJ hζ l) ((Sbar D hζ).hypPart b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.adjacent b
  have hhd := fun x (_ : x ∈ (Sbar D hζ).sing) (_ : x ∈ (Sbar D hζ).photonPart) =>
    assembled_not_highDegree h x
  have hH : (Sbar D hζ).hypPart b ∈ (Sbar D hζ).hypRegions b := by
    rw [(h.hypRegions_eq b).1]; rfl
  exact ⟨h2, sides_of_isAdjacentAlong h.isSingularHSSurface hhd
      (by rw [h.dsRegions_eq]; exact Or.inl rfl) hH h1,
    h4, sides_of_isAdjacentAlong h.isSingularHSSurface hhd
      (by rw [h.dsRegions_eq]; exact Or.inr rfl) hH h3⟩

end Double

open PosposBothAssembly PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete in
/-- **The double at `ζ = 1`**, for `λ = −1` (`c = true`: causal, link of type
`.lightlike false true 2`) and `λ = 1` (`c = false`: not causal, link of type
`.lightlike false false 2`): one surface each, with the conclusion of `assembled_sides` for its four
circles, two for each sign `b`. -/
theorem exists_double_sides (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (D : CutChart C baseU)
      (Ψ : OpenPartialHomeomorph (S₂Space one_pos (cond c (-1) 1)) (SbarSpace D one_pos)),
      C.HasType (.lightlike false c 2) ∧ Assembled D one_pos (cond c (-1) 1) Ψ ∧
      ((Sbar D one_pos).IsCausal ↔ c = true) ∧ ∀ b,
        circ D one_pos Ψ b ∩ (Sbar D one_pos).sing = {apex₁ D one_pos b} ∧
        Sides (Sbar D one_pos) (circ D one_pos Ψ b) b (Ψ '' DI one_pos (cond c (-1) 1))
          ((Sbar D one_pos).hypPart b) ∧
        Tbar D one_pos '' circ D one_pos Ψ b ∩ (Sbar D one_pos).sing = {apex₂ D one_pos b} ∧
        Sides (Sbar D one_pos) (Tbar D one_pos '' circ D one_pos Ψ b) b
          (Ψ '' DJ one_pos (cond c (-1) 1)) ((Sbar D one_pos).hypPart b) := by
  obtain ⟨⟨L, _, C, D, Ψ, h, hc, -⟩, ⟨L', _, C', D', Ψ', h', hc', -⟩⟩ := both_assembly_one_instance
  cases c
  · refine ⟨L', inferInstance, C', D', Ψ', ?_, h', by simp [hc'], assembled_sides h'⟩
    have := h'.hasType
    rwa [show decide ((1 : ℝ) < 0) = false by simp] at this
  · refine ⟨L, inferInstance, C, D, Ψ, ?_, h, by simp [hc], assembled_sides h⟩
    have := h.hasType
    rwa [show decide ((-1 : ℝ) < 0) = true by simp] at this

end Instances

end GX.PhotonSides
