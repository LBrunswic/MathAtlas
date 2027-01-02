import GX.BBS.ScatterPairDouble
import GX.BBS.PairTable

/-!
# Three complements on the discs of massive particles

Target `T-gx-scatter-pair-more` (`roadmap/roadmap.toml`; research target). Written by the auditor of `T-gx-scatter-pair-double`, for Chapters 7 and 8 of `lectures/particles`. No ledger label is claimed. 0 `sorry`.

* `isSlow_or_fixed`: for a disc with at least one particle, all of angles in `]0, 2π[`, the lifted holonomy of the circle is elliptic of real angle in `]0, 2π[`, or it has a fixed point, and then it is over a boost or a null turn.
  So, if the total momentum is not a rotation, the circle does not make a full turn (`GX.BlackHole.fixed_iff_not_surjective`), and the total momentum is never `1`.
* `isRigid_two`: a past disc of two particles, of elliptic circle, is rigid.
* `exists_disc_of_rapidity`: the disc of two particles of given relative rapidity `η`, with `cos (Θ/2) = Δ`.

## Hypothesis checklist

| chapter | here |
|---|---|
| Theorem « The total momentum decides », (2) and « `F ≠ 1` » | ✓ the disc and its circle: `isSlow_or_fixed`. What is behind the circle: `GX.BlackHole.whole_surface` |
| Proposition « The disc of two particles », (1) | ✓ `exists_disc_of_rapidity`: `η` is the distance of the two past vertices of the triangle |
| « An isometry of this disc which fixes the two particles is the identity » | ✓ `isRigid_two`, for every past disc slower than light; `GX.ScatterGlue.IsRigid.neg` gives its mirror image, a future disc |

## SCOPE (disclosed)

* **(a)** `isSlow_or_fixed` asks that there is no singular point on the circle (`IsLightDisc`), and angles less than `2π`. The scaffold theorem `GX.types_of_pair` allows light-like points on the circle and the angle `2π`; it is not used here.
* **(b)** Discs with more than two particles are not shown to be rigid.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterPair

open GX.ScatterGlue (HasParticle IsLightDisc IsDiscMap IsRigid isRigid_triangle lightDiscs)
open GX.EndsProjective (HasHolonomy)
open GX.HSTri
open Causal.Flat (minkB)

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {f : GTilde} {x x' : M} {β β' η : ℝ}

/-- **The circle of a disc of massive particles: slower than light, or with a fixed point.** `H` is a disc with its circle of light `Z`, with at least one particle, all of angles in `]0, 2π[`. Its lifted
holonomy `f` is elliptic of real angle in `]0, 2π[`, or it has a fixed point; in the second case it is neither elliptic nor over the identity, so it is over a boost or a null turn. In both cases it is not over `1`. -/
theorem isSlow_or_fixed (h : IsLightDisc A H Z b) (hf : HasHolonomy A Z f) (hne : (H ∩ A.sing).Nonempty) {θ : M → ℝ}
    (hθ : ∀ x ∈ H ∩ A.sing, HasParticle A x (θ x) ∧ 0 < θ x ∧ θ x < 2 * Real.pi) :
    GX.Scatter.IsSlow f ∨ (∃ y, f y = y) ∧ ¬ GTilde.IsElliptic f ∧ GTilde.toPSL f ≠ 1 := by
  obtain ⟨E, D, -, hm, hD⟩ := ScatterProduct.exists_pair h hf
  have h0 : ∀ s, D s < f (D s) := fun s => by rw [← hD]; exact hm (by linarith)
  by_cases hx : ∃ y, f y = y
  · obtain ⟨y, hy⟩ := hx
    refine Or.inr ⟨⟨y, hy⟩, fun he => he.apply_ne y hy, fun h1 => ?_⟩
    have h2 := (GTilde.toPSL_eq_one_iff_of_fixed (g := f) ⟨y, hy⟩).1 h1
    have h3 := h0 0
    rw [h2] at h3
    exact lt_irrefl _ h3
  · push Not at hx
    exact Or.inl (ScatterProduct.isSlow_of_lt h hf (GTilde.lt_apply_of_forall_ne hx (h0 0)) hne hθ)

/-- **Every past disc of two particles is rigid**: if its circle is elliptic, an isometry which fixes the two particles is the identity. For the mirror image, a future disc: `GX.ScatterGlue.IsRigid.neg`. -/
theorem isRigid_two (l : IsLightDisc A H Z false) (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f) (hx : HasParticle A x (2 * β)) (hx' : HasParticle A x' (2 * β')) (hβ : β ∈ Ioo 0 Real.pi)
    (hβ' : β' ∈ Ioo 0 Real.pi) (hne : x ≠ x') (h1 : H ∩ A.sing = {x, x'}) : IsRigid A H := by
  obtain ⟨-, T, -, -, -, ⟨Z', d⟩, P, hP, p1, p2⟩ := exists_triangle l hf he hx hx' hβ hβ' hne h1
  obtain ⟨Ud, Hm, Hp, Cm, Cp, hT⟩ := T.isRegularSphere.exists_picture
  have hr : IsRigid T.double (T.double.hypPart false) := (ScatterGlue.IsReplaced.parts_old hT).1.symm ▸ isRigid_triangle T hT
  intro u hu hfix
  have hxH : x ∈ H := (h1 ▸ Or.inl rfl : x ∈ H ∩ A.sing).1
  have hxH' : x' ∈ H := (h1 ▸ Or.inr rfl : x' ∈ H ∩ A.sing).1
  have hw : IsDiscMap T.double T.double (T.double.hypPart false) (T.double.hypPart false) (P.symm.trans (u.trans P)) := (hP.symm l d).trans (hu.trans hP l l) d l
  have h2 := hr _ hw fun z hz hzs => by
    obtain ⟨y, hy, rfl⟩ := (hP.image ▸ hz : z ∈ P '' H)
    have hys : y ∈ A.sing := (hP.iso.1 y (hP.source (subset_closure hy))).1 hzs
    show P (u (P.symm (P y))) = P y
    rw [P.left_inv (hP.source (subset_closure hy)), hfix y hy hys]
  intro z hz
  have hzs := hP.source hz
  have h3 := h2 (P z) (hP.image_closure l d ▸ mem_image_of_mem P hz)
  have h4 : P (u z) = P z := by
    have : P (u (P.symm (P z))) = P z := h3
    rwa [P.left_inv hzs] at this
  exact P.injOn (hP.source (hu.image_closure l l ▸ mem_image_of_mem u hz)) hzs h4

/-- **The disc of two particles of relative rapidity `η`**: for `β + β' > π`, `η > 0` and `Δ = cosh η sin β sin β' − cos β cos β' < 1` there is a triangle with the angles `β`, `β'` at its two past vertices, at the
distance `η`; the past disc of its double has these two particles, and an elliptic circle of real angle `Θ` in `]0, 2π[`, with `cos (Θ/2) = Δ`. -/
theorem exists_disc_of_rapidity (hβ : β ∈ Ioo 0 Real.pi) (hβ' : β' ∈ Ioo 0 Real.pi) (hη : 0 < η) (hs : Real.pi < β + β') (hΔ : GX.Scatter.Dl η β β' < 1) :
    ∃ (T : HSTriangle) (Zd : Set Dbl) (g : GTilde), T.angle 1 = β ∧ T.angle 2 = β' ∧ minkB (T.v 1) (T.v 2) = -Real.cosh η ∧
      IsLightDisc T.double (T.double.hypPart false) Zd false ∧ T.double.hypPart false ∩ T.double.sing = {vertex 1, vertex 2} ∧ HasParticle T.double (vertex 1) (2 * β) ∧ HasParticle T.double (vertex 2) (2 * β') ∧
      HasHolonomy T.double Zd g ∧ GX.Scatter.IsSlow g ∧ GTilde.angle g = 2 * T.angle 0 ∧ Real.cos (GTilde.angle g / 2) = GX.Scatter.Dl η β β' := by
  obtain ⟨T, t1, t2, t3⟩ := (HSTriangle.exists_iff hβ hβ' hη).2 ⟨hs, by rw [GX.Scatter.Dl] at hΔ; linarith⟩
  obtain ⟨Ud, Hm, Hp, Cm, Cp, hP⟩ := T.isRegularSphere.exists_picture
  obtain ⟨d₁, d₂⟩ := lightDiscs T.isRegularSphere hP
  have o1 := (ScatterGlue.IsReplaced.parts_old hP).1
  obtain ⟨y1, y2, -, -⟩ := T.isRegularSphere.annulus hP
  obtain ⟨h₀, hh₀, -⟩ := EndsProjective.existsUnique_projectiveEnds y1 y2 (one_pow 2)
  have hf := ((hh₀.isProjIso y1 y2 d₁.regular d₂.regular).invariants.1 _).2 (T.hasHolonomy hP)
  have hs1 : Hm ∩ T.double.sing = {vertex 1, vertex 2} := by
    ext z
    constructor
    · rintro ⟨hz, i, rfl⟩
      fin_cases i
      · exfalso
        have h0 : vertex 0 ∈ T.double.hypPart true := Or.inr (by have := T.vertex_mem_singPiece 0; rwa [sgV, decide_eq_true rfl] at this)
        have hz : vertex 0 ∈ Hm := hz
        rw [← o1] at hz
        exact Set.disjoint_left.1 T.double.disjoint_hypPart h0 hz
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have key : ∀ i : Fin 3, i ≠ 0 → vertex i ∈ Hm := fun i hi => o1 ▸ Or.inr (by
        have := T.vertex_mem_singPiece i
        rwa [sgV, decide_eq_false hi] at this)
      rintro (rfl | rfl)
      exacts [⟨key 1 (by decide), ⟨1, rfl⟩⟩, ⟨key 2 (by decide), ⟨2, rfl⟩⟩]
  have hpa : ∀ i : Fin 3, HasParticle T.double (vertex i) (2 * T.angle i) := fun i => ⟨_, inferInstance, _, T.isApexLink i, minkQ_ellLink _ _, coneAngle_ellLink _ _⟩
  have ha := T.angle_mem 0
  have hang : GTilde.angle (GTilde.rot (2 * T.angle 0)) = 2 * T.angle 0 := GTilde.angle_rot _
  refine ⟨T, Cm, _, t1, t2, t3, o1.symm ▸ d₁, o1.symm ▸ hs1, t1 ▸ hpa 1, t2 ▸ hpa 2, hf, ?_, hang, ?_⟩
  · exact GX.Scatter.isSlow_iff.2 fun y => by
      rw [GTilde.rot_apply]
      have hδ : GTilde.delta y = y + 1 := by have := GTilde.delta_zpow_apply 1 y; simpa using this
      have hπ := Real.pi_pos
      rw [hδ]
      have k1 : 0 < 2 * T.angle 0 / (2 * Real.pi) := div_pos (by linarith [ha.1]) (by positivity)
      have k2 : 2 * T.angle 0 / (2 * Real.pi) < 1 := by rw [div_lt_one (by positivity)]; linarith [ha.2]
      exact ⟨by linarith, by linarith⟩
  · rw [hang, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), T.cos_angle_zero, t1, t2, t3, GX.Scatter.Dl]; ring

end GX.ScatterPair
