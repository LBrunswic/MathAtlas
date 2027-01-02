import GX.BBS.ScatterPairMore
import GX.BBS.HSHoleHolonomy

/-!
# The total momentum of massive particles decides

For Theorem « The total momentum decides » of `lectures/particles`, Chapter 7. Written by the auditor of `T-gx-scatter-pair-more`; it puts together strict theorems. No ledger label is claimed. 0 `sorry`.

`Σ` is a closed, connected, causal singular HS-surface, positive, whose points of degree 2 over `dS²` have a non-trivial holonomy. `H` is a hyperbolic region, a disc with its circle of light `Z`, without singular point on `Z`; `T` is the de Sitter
region on the other side of `Z`. `f` is the lifted holonomy of `Z`: the total momentum is its image `F`.

* `momentum_scattering`, (1): if `F` is a rotation and if there is no tachyon in `T`, then `Σ` is a scattering. No condition on the singular points of `H`.
* `momentum_hole`, (2): if `H` contains at least one particle, if its particles are massive of angles in `]0, 2π[`, and if `F` is not a rotation, then `F ≠ 1`, `H` is the only hyperbolic region of `Σ`, and every de Sitter region ends in a hole, black if
  `H` is past. If `F` is a rotation it is not `1` either, by definition.

* `isLightDisc_of_adjacent`: a hyperbolic region which is a disc and touches `T` along a circle without singular point is a disc with its circle of light.
* Instances, with all the hypotheses: `instance_scattering` (the double of a triangle, two particles into one), `instance_hole` (two particles which make a black hole).

## Hypothesis checklist

| `thm:momentum` | here |
|---|---|
| `Σ` compact, connected, causal, attracting | ✓ `IsClosedCausalHSSurface`, `IsPositiveGlue`. No tachyon is trivial: `HasHolonomyAt`, as in `GX.Thierry.thierry` |
| `H` a past region, a disc, no photon on its circle `C` | ✓ `IsLightDisc`, by `isLightDisc_of_adjacent`. `b = false` is the past; both signs here. That `H` is the only past region is not used |
| `k ≥ 1` singular points, massive | ✓ in (2), with angles in `]0, 2π[`, since `Σ` is attracting; not used in (1) |
| `T` the Lorentzian region on the other side of `C` | ✓ `IsAdjacentAlong A T H Z` |
| `F` the total momentum: a rotation; a boost or a `P_φ` | ✓ the image of `f`: `GTilde.IsElliptic f`, or its negation. In (2), `F ≠ 1` is a conclusion, so the negation is « a boost or a `P_φ` » |
| « no tachyon in `T` » | ✓ `T ∩ sTwo A = ∅` |
| « `Σ` is a scattering » | ✓ `A.ThierryRegular` |
| « `Σ` has black holes, and no future region » | ✓ `HolePicture A b T' H C'` for every de Sitter region `T'`, and there is one, `T`; the hole has the sign `!b` |

## SCOPE (disclosed)

* **(a)** With tachyons in `T`, (1) is false: one particle and a tachyon, by hand, in the same chapter.
* **(b)** A light-like singular point on the circle is not allowed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set

namespace GX.ScatterPair

open GX.ScatterGlue (HasParticle IsLightDisc)
open GX.EndsProjective (HasHolonomy)
open GX.LeafExtended (sTwo)
open GX.HyphypNonPositive (IsClosedCausalHSSurface)
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.CycleReturn (HasHolonomyAt)
open GX.Thierry (HolePicture)
open GX.HoleHolonomy (hyps_of_adjacent hole_btz hole_extreme)

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool} {f : GTilde}

/-- **A region which is a disc is a disc with its circle of light**, if it touches another region along a circle without singular point. So the hypotheses of the chapter, « a disc », « no photon on its circle », give
`GX.ScatterGlue.IsLightDisc`. -/
theorem isLightDisc_of_adjacent (hS : IsClosedCausalHSSurface A) (hH : H ∈ A.hypRegions b) (hD : IsOpenDisk H) (hadj : IsAdjacentAlong A T H Z) (hZ : ∀ z ∈ Z, z ∉ A.sing) : IsLightDisc A H Z b := by
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  have hR : GX.RegionFrontier.IsRegion A H := Or.inr ⟨b, hH⟩
  obtain ⟨z, hz, hzZ⟩ := hadj.component
  obtain ⟨-, x, -, -, hsub⟩ := GX.RegionFrontier.IsRegion.disk hA hR hD
  have hZf : Z ⊆ frontier H := GX.RegionFrontier.IsRegion.subset_frontier hA hR (hzZ ▸ connectedComponentIn_subset _ _) fun y hy => (hadj.subset hy).2
  have hfr : frontier H = Z := subset_antisymm (by
    rw [hzZ, ← connectedComponentIn_eq (hsub (hZf (hzZ ▸ mem_connectedComponentIn hz)))]; exact hsub) hZf
  exact ⟨hA, hH, hD, isClosed_closure.isCompact, hfr, hadj.circle, hZ⟩

/-- **(1) A rotation gives a scattering**, if there is no tachyon beyond the circle: one past and one future region, two discs, and one de Sitter region, an annulus between them. -/
theorem momentum_scattering (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (l : IsLightDisc A H Z b) (hT : T ∈ A.dsRegions)
    (hadj : IsAdjacentAlong A T H Z) (ht : T ∩ sTwo A = ∅) (hf : HasHolonomy A Z f) (hF : GTilde.IsElliptic f) : A.ThierryRegular := by
  have hy := hyps_of_adjacent hS hT ht l.region hadj
  have hs := (AnnulusIso.hasSideHolonomy_iff_hasHolonomy hy l.regular).2 hf
  have noH : ∀ {K Y : Set M} {c : Bool}, HolePicture A c T K Y → False := fun {K Y c} P => by
    rcases P.hole with ⟨-, -, ⟨x, ⟨hx, L, _, C, hC, hty⟩, -⟩, -⟩ | ⟨-, -, x, hxT, -, hfr, -, L, _, C, hC, hty⟩
    · exact absurd hF (hole_btz hy hs hx hC hty.symm).2.not_isElliptic
    · exact absurd hF (hole_extreme hy hs (hfr ▸ mem_insert _ _) hC hty).2.1.not_isElliptic
  obtain ⟨-, d2, -, -⟩ := Thierry.situations_described hS hp hh
  obtain ⟨-, i, hi, -⟩ := Thierry.thierry hS hp hh
  fin_cases i
  · exact hi
  · obtain ⟨c, K, -, -, -, h⟩ := d2 hi
    obtain ⟨Y, P⟩ := h T hT
    exact (noH P).elim
  · obtain ⟨c, h1, -⟩ := hi
    exact absurd hT (h1 ▸ notMem_empty _)
  · obtain ⟨h1, h2, -⟩ := hi
    have := l.region
    cases b
    · exact absurd this (h2 ▸ notMem_empty _)
    · exact absurd this (h1 ▸ notMem_empty _)

/-- **(2) A total momentum which is not a rotation gives holes only**, and it is not `1`. Tachyons in `T` are allowed. -/
theorem momentum_hole (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (l : IsLightDisc A H Z b) (hT : T ∈ A.dsRegions)
    (hadj : IsAdjacentAlong A T H Z) (hf : HasHolonomy A Z f) (hne : (H ∩ A.sing).Nonempty) {θ : M → ℝ} (hθ : ∀ x ∈ H ∩ A.sing, HasParticle A x (θ x) ∧ 0 < θ x ∧ θ x < 2 * Real.pi)
    (hF : ¬ GTilde.IsElliptic f) : GTilde.toPSL f ≠ 1 ∧ A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ ∀ T' ∈ A.dsRegions, ∃ C', HolePicture A b T' H C' := by
  rcases isSlow_or_fixed l hf hne hθ with h | ⟨h1, -, h2⟩
  · exact absurd h.1 hF
  obtain ⟨E, D, hE, -, hD⟩ := ScatterProduct.exists_pair l hf
  have hP := ScatterProduct.isHypSidePair_of_cov l hE
  exact ⟨h2, GX.BlackHole.whole_surface hS hp hT hh l.region hadj hP ((GX.BlackHole.fixed_iff_not_surjective hP hD).1 h1)⟩

/-! ## Instances -/

section Instances

open GX.HSTri (Dbl vertex HSTriangle)

/-- A disc with its circle of light has a lifted holonomy. -/
theorem exists_hasHolonomy_of_disc (l : IsLightDisc A H Z b) : ∃ f, HasHolonomy A Z f := by
  have hC := l.isPhotonCircle
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨f, hf⟩ := hC.exists_hasLiftedHolonomy
  exact ⟨f, hC, hf⟩

/-- **Instance of (1)**: the double of a triangle with two past vertices and a future one. All the hypotheses of `momentum_scattering` hold, for its past disc. -/
theorem instance_scattering (T : HSTriangle) : ∃ (U H Z : Set Dbl) (f : GTilde), IsClosedCausalHSSurface T.double ∧ T.double.IsPositiveGlue ∧ (∀ x ∈ sTwo T.double, HasHolonomyAt T.double x) ∧
    IsLightDisc T.double H Z false ∧ U ∈ T.double.dsRegions ∧ IsAdjacentAlong T.double U H Z ∧ U ∩ sTwo T.double = ∅ ∧ HasHolonomy T.double Z f ∧ GTilde.IsElliptic f ∧ (H ∩ T.double.sing).Nonempty := by
  have hR := T.isRegularSphere
  obtain ⟨U, Hm, Hp, Cm, Cp, hP⟩ := hR.exists_picture
  obtain ⟨d₁, -⟩ := ScatterGlue.lightDiscs hR hP
  obtain ⟨y1, y2, -, -⟩ := hR.annulus hP
  have h2 : sTwo T.double = ∅ := GX.Thierry.sTwo_eq_empty fun x hx hd => by
    obtain ⟨c, hc⟩ := hR.timelike x hx
    exact (Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart c) (Or.inr hc) hd).elim
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
  have hf := ((hh₀.isProjIso y1 y2 d₁.regular (ScatterGlue.lightDiscs hR hP).2.regular).invariants.1 _).2 (T.hasHolonomy hP)
  refine ⟨U, Hm, Cm, _, GX.Thierry.surface_of_sphere hR.surface hR.causal hR.sphere, T.isPositiveGlue, fun x hx => absurd (h2 ▸ hx) (notMem_empty x), d₁, by rw [hP.ds]; rfl, hP.adj_past, by rw [h2, inter_empty], hf, ?_,
    vertex 1, ?_, ⟨1, rfl⟩⟩
  · have ha := T.angle_mem 0
    show PSL2.IsElliptic _
    rw [GTilde.toPSL_rot, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact PSL2.isElliptic_slRot ha.1 ha.2
  · rw [← (ScatterGlue.IsReplaced.parts_old hP).1]
    have := T.vertex_mem_singPiece 1
    rw [GX.HSTri.sgV, decide_eq_false (by decide)] at this
    exact Or.inr this

/-- **Instance of (2)**: two past particles which make a black hole, the double of a triangle of `GX.GottHole.HoleTriangle`. All the hypotheses of `momentum_hole` hold; that the total momentum is not a rotation is here a consequence of (1). -/
theorem instance_hole (T : GX.GottHole.HoleTriangle) : ∃ (f : GTilde) (θ : Dbl → ℝ), IsClosedCausalHSSurface T.double ∧ T.double.IsPositiveGlue ∧ (∀ x ∈ sTwo T.double, HasHolonomyAt T.double x) ∧
    IsLightDisc T.double T.H T.photons false ∧ T.D ∈ T.double.dsRegions ∧ IsAdjacentAlong T.double T.D T.H T.photons ∧ HasHolonomy T.double T.photons f ∧ (T.H ∩ T.double.sing).Nonempty ∧
    (∀ x ∈ T.H ∩ T.double.sing, HasParticle T.double x (θ x) ∧ 0 < θ x ∧ θ x < 2 * Real.pi) ∧ ¬ GTilde.IsElliptic f := by
  classical
  obtain ⟨p1, p2, -, -⟩ := T.picture'
  have hT : T.D ∈ T.double.dsRegions := by rw [p1]; rfl
  have hH : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  have l : IsLightDisc T.double T.H T.photons false := isLightDisc_of_adjacent T.surface hH T.isOpenDisk_H p2.adj (by
    rintro _ hz ⟨i, rfl⟩
    exact T.notMem_photonPart (i := i) (by rw [T.photonPart_eq]; exact hz))
  obtain ⟨f, hf⟩ := exists_hasHolonomy_of_disc l
  have h2 := T.sTwo_eq
  refine ⟨f, fun x => if x = vertex 1 then 2 * T.angle 1 else 2 * T.angle 2, T.surface, T.isPositiveGlue, T.holonomy, l, hT, p2.adj, hf, ⟨vertex 1, T.foldV_vertex_hyp (by decide), 1, rfl⟩, ?_, fun he => ?_⟩
  · have key : ∀ i : Fin 3, i ≠ 0 → HasParticle T.double (vertex i) (2 * T.angle i) := fun i hi => by
      haveI := T.fact hi
      exact ⟨_, inferInstance, _, T.isApexLink hi (T.fact hi), GX.HSTri.minkQ_ellLink _ _, GX.HSTri.coneAngle_ellLink _ _⟩
    have a1 := T.angle_mem (i := 1) (by decide)
    have a2 := T.angle_mem (i := 2) (by decide)
    rintro _ ⟨hx, i, rfl⟩
    fin_cases i
    · exfalso
      have h0 : vertex 0 ∈ T.double.hypPart false := by rw [T.hypPart_false]; exact hx
      exact Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart false) h0 (Or.inr T.vertex_zero_mem)
    · show HasParticle _ (vertex 1) (if vertex 1 = vertex 1 then _ else _) ∧ 0 < (if vertex 1 = vertex 1 then _ else _) ∧ (if vertex 1 = vertex 1 then _ else _) < _
      simp only [if_true]
      exact ⟨key 1 (by decide), by linarith [a1.1], by linarith [a1.2]⟩
    · have hne : (vertex 2 : Dbl) ≠ vertex 1 := GX.HSTri.vertex_injective.ne (by decide)
      show HasParticle _ (vertex 2) (if vertex 2 = vertex 1 then _ else _) ∧ 0 < (if vertex 2 = vertex 1 then _ else _) ∧ (if vertex 2 = vertex 1 then _ else _) < _
      simp only [if_neg hne]
      exact ⟨key 2 (by decide), by linarith [a2.1], by linarith [a2.2]⟩
  · obtain ⟨-, -, V, -, -, h3, -⟩ := momentum_scattering T.surface T.isPositiveGlue T.holonomy l hT p2.adj (by rw [h2, inter_empty]) hf he
    rw [T.hypRegions_eq.2] at h3
    exact absurd (mem_singleton V) (h3 ▸ notMem_empty V)

end Instances

end GX.ScatterPair
