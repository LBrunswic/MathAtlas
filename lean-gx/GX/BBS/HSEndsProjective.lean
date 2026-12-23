import GX.BBS.HSThierryFull
import GX.BBS.HSSideLocal

/-!
# The two circles of photons of a causally regular HS-sphere are projectively isomorphic, by the leaves of the de Sitter annulus

* **`bbsrem:causally_regular_hs_sphere_containing`** — `colI_v1.tex:3013` — `projective_isomorphism`, in the readings of record DEC-249, DEC-330.

Research target `T-bbs-ends-projective` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 4); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only.

> If $\Sigma$ is a causally regular HS-sphere containing only elliptic singularities,
> the map $\iota'_L:\tilde C_-\rightarrow\tilde C_+$ induces a projective
> isomorphism $\bar\iota:C_-\rightarrow C_+$. (l.3014–3016)
>
> Thus we have a continuous projection
> $\iota_L:\tilde{dS_2}\cup R_-\cup R_+\rightarrow R_+$, obtained by sending a point $x$
> to the $\omega$-limit of the leaf of the left foliation trough it. […]
> Since $D$ does not contain singularities, we have an analogous  proper submersion
> $\iota'_L:\tilde D\cup\tilde C_-\cup\tilde C_+\rightarrow\tilde C_+$,
> where $\tilde C_+$, $\tilde C_-$ are the universal covering of the circle of photons of $\Sigma$. (l.2987–2995)
>
> \textit{Causally regular case: } There is a unique de Sitter component, which is an annulus connecting one past hyperbolic region
> homeomorphic to the disk to a future hyperbolic region homeomorphic to the disk. (l.2181–2182)
>
> an elliptic HS-singularity is a (massive) particle (l.1487)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`; `T` a de Sitter region; `Zm`, `Zp` its past and its future circle of photons; `ε = ±1` the foliation; `ℝP̃¹ = ℝ`.

* **The remark** `projective_isomorphism`: `Σ` a singular HS-surface homeomorphic to the sphere, causal, causally regular (`A.ThierryRegular`), every singular point of which has a link at a point of `ℍ²±`. Then `Σ` is the picture of l.2181–2182 with its two
  circles `Cm`, `Cp` (`GX.Thierry.RegularPicture`), and for each `ε` there is exactly one homeomorphism `h : Cm ≃ₜ Cp` with `IsProjectiveEnds` and `IsProjIso`.
* **The map induced by `ι′_L`** `IsProjectiveEnds A T Zm Zp ε h`: the `ε`-leaf of `p ∈ T` comes from `z` if and only if it goes to `h z` (`IsEndMap`); the projection `ι : T ∪ Zm ∪ Zp → Zp` that sends a point of `T` to the `ω`-limit of its `ε`-leaf, is the identity on `Zp` and
  is continuous (`IsLeafProj`) exists, is unique, and is `h` on `Zm`; `(E, D)` is a de Sitter-side pair of `Zm` if and only if `(h ∘ E, D)` is one of `Zp`, **with the same `D`**, so that along the coverings `E` and `h ∘ E` the lift of `h` is the identity of `ℝ`; along any two coverings
  `E`, `E′` that belong to pairs `(E, D)`, `(E′, D′)`, `h` has a lift, and every continuous lift `κ : ℝ → ℝ` is a monotone bijection, satisfies `κ (s + 1) = κ s + 1` if it increases, `κ (s + 1) = κ s − 1` if it decreases, and is projective: `D′ ∘ κ = g ∘ D` for exactly one `g ∈ G̃`.
* **« Projective isomorphism »** `IsProjIso`: no point of the two circles is singular, and `h` and `h⁻¹` are morphisms for the `(PSL(2, ℝ), ℝP¹)`-structures of the charts of `A` (`GX.IsPhotonCircle.rp1ChartedSpace`).
* **(1), for any region with two circles** `existsUnique_projectiveEnds`: under `GX.DeSitterSide.Hyps A T Zm false` and `GX.DeSitterSide.Hyps A T Zp true` there is exactly one `h` with `IsProjectiveEnds`, for each `ε`; light-like points on the circles are allowed.
  `isGXMorphism_side`: `h` and `h⁻¹` are projective for the structures from the de Sitter side, `GX.DeSitterSide.sideChartedSpace`. `IsProjectiveEnds.isProjIso`: `IsProjIso`, if the circles have no singular point. `sing_eq_empty`: such a `T` has no singular point.
* **The reason** `isoField_antipode`, `reads_neg_iff`: the `ε`-leaf of `σ ∈ dS²` is the line `σ + s v`, with the ends `v` and `−v`, one point of `ℝP¹`; so the element of `SO₀(1,2)` that reads the past ends near `p` reads the future ends.
* **(2) with light-like points** `projectiveEnds_of_regular`: `Σ` closed, connected, causal, causally regular, no singular point of which is in `dS²(Σ)`: the picture, the hypotheses of (1), `T ∪ Cm ∪ Cp = closure T`, and the `h` of (1).
* **The form of DEC-249** `same_invariants`: some projective isomorphism `Cm ≃ₜ Cp`; and the two circles have the same lifted holonomies, the same angle and the same degree (`HasHolonomy`, `HasAngle`, `HasDeg`).
* **Instances.** `instance_hs2`: `HS²`, where `h z = −z` for both `ε`. `instance_elliptic`: for every `θ > 0`, a surface with the hypotheses of `projective_isomorphism` and exactly two singular points, elliptic of cone angle `θ`; if `θ > 2π` it is not positive.
  `instance_lightlike`: for every circle of type `.lightlike b false 2` (they exist, `GX.HyphypNoTachyon.exists_instances`), a surface with the hypotheses of `projectiveEnds_of_regular` whose two singular points are light-like.

## Hypothesis checklist

`projective_isomorphism`, word by word.

| BBS | here |
|---|---|
| « HS-sphere » | ✓ `IsSingularHSSurface M A`, `Nonempty (M ≃ₜ Sph2)`; « an oriented surface » (l.949) is not asked |
| « causally regular » (l.2181–2182) | ✓ `A.ThierryRegular` (DEC-293). It is a case of `bbsthm:thierry` (l.2176), for a « singular causal positive HS-surface, homeomorphic to the sphere »: `A.IsCausal` is carried (l.1116) |
| positive (l.2176, l.1509–1511) | ⚠ weakened: not used. The cone angles may be `≥ 2π` (`instance_elliptic`) |
| « containing only elliptic singularities » | ✓ every singular point has a link at a point of `ℍ²₊` or `ℍ²₋`, l.1487. `A.ThierryRegular` does not give it: `GX.Thierry.example_spacelike` is causally regular with two tachyons |
| « `C₋`, `C₊` » | ✓ the past and the future circle of photons, `frontier T = Cm ∪ Cp`, all the photons |
| « the map `ι′_L : C̃₋ → C̃₊` » | ✓ read, SCOPE (a), DEC-330 (c) |
| « left » foliation | ⚠ strengthened conclusion: both foliations |
| « induces » | ✓ `IsProjectiveEnds.proj`, `proj_eq`, `lift`, `lift_proj` |
| « a projective isomorphism `ῑ : C₋ → C₊` » | ✓ `IsProjIso` |

## SCOPE (disclosed)

* **(a) The universal coverings.** `ι′_L` is printed on the universal covering of the closed annulus. Here the projection `ι` is on the closed annulus `T ∪ C₋ ∪ C₊ = closure T` itself, and `ι′_L : C̃₋ → C̃₊` is read as a continuous lift `κ` of `ι|C₋` along coverings `ℝ → C₋`, `ℝ → C₊` of
  period `1` that belong to pairs. The universal covering of the annulus is not built; the restriction to `C̃₋` of a continuous lift of `ι` to it is such a `κ`, so `lift_proj` holds of it. That `ι` is a submersion is not stated; it is not in the remark.
* **(b) Orientation.** No orientation of the circles is chosen, hence the two cases, `κ (s + 1) = κ s + 1` or `κ s − 1`.
* **(c) The two foliations.** The statements are for `ε = 1` and `ε = −1`; which one is « left » is not fixed here, and whether the two `h` differ is not stated.
* **(d) The structures.** For circles without singular point the structure of record is that of the charts of `A` (DEC-321 (b)); its developing pairs are the hyperbolic-side ones (`GX.HypDegreeZero.isDev_iff_isHypSidePair`) and the de Sitter-side ones (`GX.DeSitterSide.isDev_iff_isSidePair`). For the circles of (1) and of `projectiveEnds_of_regular`, which may contain light-like points, only the structure from the de Sitter side is concerned.
* **(e) Hypotheses of (1)**: those of `GX.DeSitterSide.Hyps`, for both circles: `Σ` compact, no photon of degree `≥ 4`, no closed causal curve in `T`, every singular point of `T` BTZ-like (there is then none).
* **(f)** `bbslem:surgery_key` (l.2950–3011) is not proved here; it is `GX.SurgeryKey.surgery_key`, under the hypotheses of `projective_isomorphism` and if `C₊` has an elliptic or central lifted holonomy of real angle `θ`. For the closed annulus as a quotient of a strip of the plane of labels see `GX.AnnulusNormalForm.exists_form`. Under the hypotheses of `projective_isomorphism`, if `C₊` has an elliptic or central lifted holonomy of real angle `θ`, the closed annulus is isomorphic to the one of the suspension of a circle of cone angle `θ` over a point of `ℍ²₊`: `GX.AnnulusIso.iso_suspension`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSThierryFull` and `GX.BBS.HSSideLocal` (and through them on `GX.BBS.HSDeSitterSide`, `GX.BBS.HSRegionAnnulus`).
-/

noncomputable section

open Set Filter Topology
open GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionAnnulus GX.DeSitterSide
open GX.AnnulusFullTurn (Reads signed regSet regSetHomeo)
open GX.SingularHSStructure (negChart negChart_apply negChart_source)
open scoped MatrixGroups

namespace GX.EndsProjective

/-! ## 1. One element reads the two ends of a leaf -/

section Reads

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Zm Zp : Set M} {ε : ℝ} {p z : M}

/-- **The two ends of a null line have one label.** The `ε`-leaf of `σ ∈ dS²` is `σ + s v`, `v = isoField ε σ` a future null direction; its future end is `v` and its past end `−v`. In the antipodal structure `σ` is read as `−σ`, the leaf as a
`(−ε)`-leaf, and its past end `−v` as `v`: the label is the same point of `∂ℍ²₊ ≅ ℝP¹`. -/
theorem isoField_antipode (ε : ℝ) (σ : HS 2) : isoField (-ε) (-σ) = isoField ε σ := by
  have hdir : isoDir (-ε) (((-σ : HS 2) : Causal.Minkowski 2)) = isoDir ε (σ : Causal.Minkowski 2) := by
    unfold isoDir
    rw [coe_neg_sphere, Prod.snd_neg, norm_neg, smul_neg, neg_neg]
    have := nullDir_neg (-ε) (‖(σ : Causal.Minkowski 2).2‖⁻¹ • (σ : Causal.Minkowski 2))
    rwa [neg_neg] at this
  unfold isoField
  rw [hdir]
  exact Subtype.ext (by rw [coe_rayNormalize _ (isoDir_ne_zero _ _), coe_rayNormalize _ (isoDir_ne_zero _ _)])

/-- The past ends of the `ε`-leaves of `A` are the future ends of the `(−ε)`-leaves of the antipodal structure. -/
theorem pastEnd_iff_neg (hε : ε ^ 2 = 1) : PastEnd A ε p z ↔ FutureEnd A.neg (-ε) p z := by
  rw [LeafSink.pastEnd_eq hε]; rfl

/-- **`h` follows the `ε`-leaves of `T`**: the `ε`-leaf of `p ∈ T` comes from `z ∈ Zm` if and only if it goes to `h z ∈ Zp`. -/
def IsEndMap (A : SingularHSStructure M) (T : Set M) {Zm Zp : Set M} (ε : ℝ) (h : Zm → Zp) : Prop :=
  ∀ p ∈ T, ∀ z : Zm, PastEnd A ε p z ↔ FutureEnd A ε p (h z)

variable {h : Zm → Zp} {E : ℝ → Zm} {D : ℝ → ℝ} {a : ℝ} {G : Causal.Flat.lorentz 2}

/-- **The element that reads the past ends reads the future ends**, with the same `D`: in a chart `e` of `A` at `p`, and in `−e` for the antipodal structure, whose future ends are the past ends of `A`. -/
theorem reads_neg_iff (hε : ε ^ 2 = 1) (hh : IsEndMap A T ε h) {e : OpenPartialHomeomorph M (HS 2)} :
    Reads A.neg T (fun a => (E a : M)) D (-ε) (negChart e) p a G ↔ Reads A T (fun a => (h (E a) : M)) D ε e p a G := by
  refine eventually_congr (Eventually.of_forall fun x => forall_congr' fun hT => ?_)
  rw [← pastEnd_iff_neg hε, hh _ hT, negChart_apply, isoField_antipode]

theorem readsEnds_neg_iff (hε : ε ^ 2 = 1) (hh : IsEndMap A T ε h) :
    ReadsEnds A.neg T E D (-ε) ↔ ReadsEnds A T (h ∘ E) D ε := by
  constructor
  · intro hR a p hp hE e he hpe
    obtain ⟨G, hG⟩ := hR a p hp ((pastEnd_iff_neg hε).1 ((hh p hp _).2 hE)) (negChart e) ⟨e, he, rfl⟩ (by rwa [negChart_source])
    exact ⟨G, (reads_neg_iff hε hh).1 hG⟩
  · rintro hR a p hp hE _ ⟨e, he, rfl⟩ hpe
    rw [negChart_source] at hpe
    obtain ⟨G, hG⟩ := hR a p hp ((hh p hp _).1 ((pastEnd_iff_neg hε).2 hE)) e he hpe
    exact ⟨G, (reads_neg_iff hε hh).2 hG⟩

end Reads

/-! ## 2. The map of the ends -/

section EndMap

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Zm Zp : Set M} {ε : ℝ}

/-- An end map is determined by the leaves. -/
theorem IsEndMap.eq [T2Space M] (hm : Side A.neg T Zm) (hε : ε ^ 2 = 1) {h h' : Zm → Zp} (hh : IsEndMap A T ε h) (hh' : IsEndMap A T ε h') : h = h' := by
  funext z
  obtain ⟨p, hp, hE⟩ := hm.exists_leaf (neg_sq_eq_one hε) z
  rw [← pastEnd_iff_neg hε] at hE
  exact Subtype.ext (futureEnd_unique ((hh p hp z).1 hE) ((hh' p hp z).1 hE))

/-- **The homeomorphism of the ends**: `T ∖ 𝒮 ≃ₜ Zm × ℝ` by the past ends and `T ∖ 𝒮 ≃ₜ Zp × ℝ` by the future ends, for the same leaves. -/
theorem exists_endMap [T2Space M] (hm : Side A.neg T Zm) (hp : Side A T Zp) (hε : ε ^ 2 = 1) : ∃ h : Zm ≃ₜ Zp, IsEndMap A T ε h := by
  obtain ⟨Φ, a1, a2⟩ : ∃ Φ : ↥(T \ A.sing) ≃ₜ Zm × ℝ, (∀ p : ↥(T \ A.sing), FutureEnd A.neg (-ε) p (Φ p).1) ∧
      ∀ p p' : ↥(T \ A.sing), A.neg.IsoFutLeafRel (-ε) p p' ↔ (Φ p).1 = (Φ p').1 ∧ (Φ p).2 ≤ (Φ p').2 := hm.prod (-ε) (neg_sq_eq_one hε)
  obtain ⟨Ψ, b1, b2⟩ := hp.prod ε hε
  have key : ∀ p p' : ↥(T \ A.sing), (Φ p).1 = (Φ p').1 ↔ (Ψ p).1 = (Ψ p').1 := fun p p' => by
    have hr : ∀ q q' : ↥(T \ A.sing), A.neg.IsoFutLeafRel (-ε) q' q ↔ A.IsoFutLeafRel ε q q' := fun q q' => isoFutLeafRel_antipodal_iff hε
    constructor
    · intro h
      rcases le_total (Φ p).2 (Φ p').2 with h' | h'
      · exact ((b2 p' p).1 ((hr p' p).1 ((a2 p p').2 ⟨h, h'⟩))).1.symm
      · exact ((b2 p p').1 ((hr p p').1 ((a2 p' p).2 ⟨h.symm, h'⟩))).1
    · intro h
      rcases le_total (Ψ p).2 (Ψ p').2 with h' | h'
      · exact ((a2 p' p).1 ((hr p p').2 ((b2 p p').2 ⟨h, h'⟩))).1.symm
      · exact ((a2 p p').1 ((hr p' p).2 ((b2 p' p).2 ⟨h.symm, h'⟩))).1
  have e1 : ∀ z, Φ (Φ.symm (z, 0)) = (z, 0) := fun z => Φ.apply_symm_apply _
  have e2 : ∀ z, Ψ (Ψ.symm (z, 0)) = (z, 0) := fun z => Ψ.apply_symm_apply _
  let h : Zm ≃ₜ Zp :=
    { toFun := fun z => (Ψ (Φ.symm (z, 0))).1
      invFun := fun z => (Φ (Ψ.symm (z, 0))).1
      left_inv := fun z => by
        have := (key (Ψ.symm ((Ψ (Φ.symm (z, 0))).1, 0)) (Φ.symm (z, 0))).2 (by rw [e2])
        simpa only [e1] using this
      right_inv := fun z => by
        have := (key (Φ.symm ((Φ (Ψ.symm (z, 0))).1, 0)) (Ψ.symm (z, 0))).1 (by rw [e1])
        simpa only [e2] using this
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hval : ∀ p : ↥(T \ A.sing), h (Φ p).1 = (Ψ p).1 := fun p => (key _ _).1 (by rw [e1])
  refine ⟨h, fun p hpT z => ⟨fun hE => ?_, fun hE => ?_⟩⟩
  · rw [pastEnd_iff_neg hε] at hE
    have hd : p ∈ A.regDeSitter := by rw [← SingularHSStructure.regDeSitter_neg]; exact mem_of_futureEnd (neg_sq_eq_one hε) hE
    let p' : ↥(T \ A.sing) := ⟨p, hpT, (A.mem_regDeSitter_iff.1 hd).1⟩
    have h1 : z = (Φ p').1 := Subtype.ext (futureEnd_unique hE (a1 p'))
    rw [h1, hval]; exact b1 p'
  · let p' : ↥(T \ A.sing) := ⟨p, hpT, (A.mem_regDeSitter_iff.1 (mem_of_futureEnd hε hE)).1⟩
    have h1 : h z = (Ψ p').1 := Subtype.ext (futureEnd_unique hE (b1 p'))
    rw [← hval] at h1
    rw [pastEnd_iff_neg hε, h.injective h1]; exact a1 p'

/-- **The projection of the closed annulus along the `ε`-leaves** (l.2986–2993): `ι : T ∪ Zm ∪ Zp → Zp` continuous, `ι x` the `ω`-limit of the `ε`-leaf of `x ∈ T`, `ι = id` on `Zp`. Its value on `Zm` is not prescribed. -/
structure IsLeafProj (A : SingularHSStructure M) (T Zm Zp : Set M) (ε : ℝ) (ι : ↥(T ∪ Zm ∪ Zp) → Zp) : Prop where
  cont : Continuous ι
  ends : ∀ x : ↥(T ∪ Zm ∪ Zp), (x : M) ∈ T → FutureEnd A ε x (ι x)
  fixed : ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ Zp), ι x = ⟨x, hx⟩

/-- **The projection exists, and on `Zm` it is the map of the ends.** -/
theorem exists_leafProj [T2Space M] (hm : Side A.neg T Zm) (hp : Side A T Zp) (hε : ε ^ 2 = 1) (hTo : IsOpen T) (hTd : T ⊆ A.regDeSitter)
    (hmc : IsClosed Zm) (hpc : IsClosed Zp) (hd : Disjoint Zm Zp) (hTm : Disjoint T Zm) (hTp : Disjoint T Zp)
    {h : Zm ≃ₜ Zp} (hh : IsEndMap A T ε h) :
    ∃ ι, IsLeafProj A T Zm Zp ε ι ∧ ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ Zm), ι x = h ⟨x, hx⟩ := by
  classical
  have hε' := neg_sq_eq_one hε
  have hend : ∀ x : T, ∃ z : Zp, FutureEnd A ε x z := fun x => by
    obtain ⟨Ψ, b1, -⟩ := hp.prod ε hε
    exact ⟨_, b1 ⟨x, x.2, (A.mem_regDeSitter_iff.1 (hTd x.2)).1⟩⟩
  have hpast : ∀ x ∈ T, ∃ z : Zm, PastEnd A ε x z := fun x hx => by
    obtain ⟨Φ, a1, -⟩ := hm.prod (-ε) hε'
    exact ⟨_, (pastEnd_iff_neg hε).2 (a1 ⟨x, hx, (A.mem_regDeSitter_iff.1 (hTd hx)).1⟩)⟩
  choose f hf using hend
  let ι : ↥(T ∪ Zm ∪ Zp) → Zp := fun x => if hx : (x : M) ∈ T then f ⟨x, hx⟩ else if hx' : (x : M) ∈ Zm then h ⟨x, hx'⟩ else
    ⟨x, (x.2.resolve_left fun h' => h'.elim hx hx')⟩
  have i1 : ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ T), ι x = f ⟨x, hx⟩ := fun x hx => dif_pos hx
  have i2 : ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ Zm), ι x = h ⟨x, hx⟩ := fun x hx => by
    simp only [ι]; rw [dif_neg fun h' => Set.disjoint_left.1 hTm h' hx, dif_pos hx]
  have i3 : ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ Zp), ι x = ⟨x, hx⟩ := fun x hx => by
    simp only [ι]; rw [dif_neg fun h' => Set.disjoint_left.1 hTp h' hx, dif_neg fun h' => Set.disjoint_left.1 hd h' hx]
  have i4 : ∀ x : ↥(T ∪ Zm ∪ Zp), (x : M) ∈ T → ∀ z : M, FutureEnd A ε x z → (ι x : M) = z := fun x hx z hz => by
    rw [i1 x hx]; exact futureEnd_unique (hf ⟨x, hx⟩) hz
  have hι : IsLeafProj A T Zm Zp ε ι := by
    refine ⟨continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun x V hV => ?_), fun x hx => by rw [i1 x hx]; exact hf ⟨x, hx⟩, i3⟩
    show ∀ᶠ y : ↥(T ∪ Zm ∪ Zp) in 𝓝 x, (ι y : M) ∈ V
    replace hV : V ∈ 𝓝 (ι x : M) := hV
    have hval := continuous_subtype_val (p := fun y => y ∈ T ∪ Zm ∪ Zp) |>.continuousAt (x := x)
    rcases x.2 with (hx | hx) | hx
    · have hE := hf ⟨x, hx⟩
      rw [i1 x hx] at hV
      filter_upwards [hval.eventually (hp.eventually_end hε hE (continuous_subtype_val.continuousAt.preimage_mem_nhds hV)), hval.eventually (hTo.mem_nhds hx)] with y h1 h2
      rw [i1 y h2]; exact h1 _ (hf ⟨y, h2⟩)
    · rw [i2 x hx] at hV
      obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1 ((continuous_subtype_val.comp h.continuous).continuousAt.preimage_mem_nhds (x := ⟨x, hx⟩) hV)
      filter_upwards [hval.eventually (hm.sink (-ε) hε' x hx W hW), hval.eventually hW,
        hval.eventually (hpc.isOpen_compl.mem_nhds (Set.disjoint_left.1 hd hx))] with y h1 h2 h3
      rcases y.2 with (hy | hy) | hy
      · obtain ⟨z', hz', -, h4, -⟩ := h1 (by rw [SingularHSStructure.regDeSitter_neg]; exact hTd hy)
        obtain ⟨z, hz⟩ := hpast y hy
        obtain rfl : (z : M) = z' := futureEnd_unique ((pastEnd_iff_neg hε).1 hz) h4
        rw [i4 y hy _ ((hh y hy z).1 hz)]; exact hWV hz'
      · rw [i2 y hy]; exact hWV (a := ⟨y, hy⟩) h2
      · exact absurd hy h3
    · rw [i3 x hx] at hV
      filter_upwards [hval.eventually (hp.sink ε hε x hx V hV), hval.eventually hV,
        hval.eventually (hmc.isOpen_compl.mem_nhds (Set.disjoint_right.1 hd hx))] with y h1 h2 h3
      rcases y.2 with (hy | hy) | hy
      · obtain ⟨z', hz', -, h4, -⟩ := h1 (hTd hy)
        rw [i4 y hy _ h4]; exact hz'
      · exact absurd hy h3
      · rw [i3 y hy]; exact h2
  exact ⟨ι, hι, i2⟩

/-- **There is one projection**, `T` being dense in `T ∪ Zm`: its value on `Zm` is forced. -/
theorem IsLeafProj.eq [T2Space M] (hmT : Zm ⊆ closure T) {ι κ : ↥(T ∪ Zm ∪ Zp) → Zp}
    (hι : IsLeafProj A T Zm Zp ε ι) (hκ : IsLeafProj A T Zm Zp ε κ) : ι = κ := by
  funext x
  rcases x.2 with (hx | hx) | hx
  · exact Subtype.ext (futureEnd_unique (hι.ends x hx) (hκ.ends x hx))
  · haveI : (comap ((↑) : ↥(T ∪ Zm ∪ Zp) → M) (𝓝[T] (x : M))).NeBot := by
      haveI := mem_closure_iff_nhdsWithin_neBot.1 (hmT hx)
      refine comap_neBot_iff.2 fun t ht => ?_
      obtain ⟨y, hy, hyT⟩ := Filter.nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
      exact ⟨⟨y, Or.inl (Or.inl hyT)⟩, hy⟩
    have hle : comap ((↑) : ↥(T ∪ Zm ∪ Zp) → M) (𝓝[T] (x : M)) ≤ 𝓝 x := by
      rw [nhds_subtype]; exact comap_mono nhdsWithin_le_nhds
    refine tendsto_nhds_unique ((hι.cont.tendsto x).mono_left hle) (((hκ.cont.tendsto x).mono_left hle).congr' ?_)
    filter_upwards [preimage_mem_comap (self_mem_nhdsWithin (a := (x : M)) (s := T))] with y hy
    exact Subtype.ext (futureEnd_unique (hκ.ends y hy) (hι.ends y hy))
  · rw [hι.fixed x hx, hκ.fixed x hx]

end EndMap

/-! ## 3. The pairs, and the lifts -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Zm Zp : Set M} {ε : ℝ}

/-- **A region with a past and a future circle has no singular point**: a singular point of `T` would be a past BTZ-like point because of `Zp`, and there is none because of `Zm`. -/
theorem sing_eq_empty (hm : Hyps A T Zm false) (hp : Hyps A T Zp true) : T ∩ A.sing = ∅ := by
  haveI := hm.compact
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  exact (regionOver_of_adjacent hm.surface hm.degrees hm.region hm.no_ccc hm.btz hm.component hm.adjacent).no_btz x hx.1
    ((regionOver_of_adjacent hp.surface hp.degrees hp.region hp.no_ccc hp.btz hp.component hp.adjacent).btz x hx)

theorem isClosed_of_isCircle [T2Space M] {Z : Set M} (hZ : IsCircle Z) : IsClosed Z := by
  obtain ⟨φ⟩ := hZ
  haveI : CompactSpace Z := φ.symm.compactSpace
  exact (isCompact_iff_compactSpace.2 this).isClosed

/-- **The map `h : Zm → Zp` of the ends of the `ε`-leaves of `T` is projective**, for the `ℝP¹`-structures from the de Sitter side, and is induced by the projection along the leaves. -/
structure IsProjectiveEnds (A : SingularHSStructure M) (T Zm Zp : Set M) (ε : ℝ) (h : Zm ≃ₜ Zp) : Prop where
  /-- the `ε`-leaf of `p ∈ T` comes from `z` if and only if it goes to `h z` -/
  ends : IsEndMap A T ε h
  /-- every `ε`-leaf of `T` comes from a point of `Zm` -/
  past : ∀ p ∈ T, ∃ z : Zm, PastEnd A ε p z
  /-- every point of `Zm` is the past end of an `ε`-leaf of `T` -/
  leaf : ∀ z : Zm, ∃ p ∈ T, PastEnd A ε p z
  /-- the projection `T ∪ Zm ∪ Zp → Zp` along the `ε`-leaves exists, and there is only one -/
  proj : ∃! ι, IsLeafProj A T Zm Zp ε ι
  /-- on `Zm` it is `h` -/
  proj_eq : ∀ ι, IsLeafProj A T Zm Zp ε ι → ∀ (x : ↥(T ∪ Zm ∪ Zp)) (hx : (x : M) ∈ Zm), ι x = h ⟨x, hx⟩
  /-- `(E, D)` is a pair of `Zm` if and only if `(h ∘ E, D)` is a pair of `Zp`: along `E` and `h ∘ E` the lift of `h` is the identity of `ℝ`, and the developing map is the same -/
  pair : ∀ (E : ℝ → Zm) (D : ℝ → ℝ), IsSidePair A T Zm false E D ↔ IsSidePair A T Zp true (h ∘ E) D
  /-- for any pairs of `Zm` and of `Zp` the map `h` has a lift -/
  lift : ∀ {E D E' D'}, IsSidePair A T Zm false E D → IsSidePair A T Zp true E' D' → ∃ κ : ℝ → ℝ, Continuous κ ∧ ∀ s, E' (κ s) = h (E s)
  /-- every continuous lift is a monotone bijection, commutes with the deck transformations (increasing) or reverses them (decreasing), and in the developed coordinates it is an element of `G̃` -/
  lift_proj : ∀ {E D E' D'}, IsSidePair A T Zm false E D → IsSidePair A T Zp true E' D' → ∀ κ : ℝ → ℝ, Continuous κ → (∀ s, E' (κ s) = h (E s)) →
    Function.Surjective κ ∧ ((StrictMono κ ∧ ∀ s, κ (s + 1) = κ s + 1) ∨ StrictAnti κ ∧ ∀ s, κ (s + 1) = κ s - 1) ∧ ∃! g : GTilde, ∀ s, D' (κ s) = g (D s)

theorem isPeriodicCover_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) {E : ℝ → X} (hE : IsPeriodicCover E) : IsPeriodicCover (h ∘ E) :=
  ⟨hE.isCoveringMap.homeomorph_comp h, h.surjective.comp hE.surjective, fun s => congrArg h (hE.add_one s), fun s t h' => hE.fiber s t (h.injective h')⟩

theorem isPeriodicCover_comp_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (h : X ≃ₜ Y) {E : ℝ → X} : IsPeriodicCover (h ∘ E) ↔ IsPeriodicCover E := by
  refine ⟨fun hE => ?_, isPeriodicCover_homeomorph_comp h⟩
  have := isPeriodicCover_homeomorph_comp h.symm hE
  rwa [← Function.comp_assoc, h.symm_comp_self, Function.id_comp] at this

/-- **(1) The map of the ends of the leaves of `T` is a projective isomorphism** `Zm → Zp`, for each of the two foliations. `Zm` and `Zp` may contain light-like points. -/
theorem existsUnique_projectiveEnds (hm : Hyps A T Zm false) (hp : Hyps A T Zp true) (hε : ε ^ 2 = 1) :
    ∃! h : Zm ≃ₜ Zp, IsProjectiveEnds A T Zm Zp ε h := by
  have hA := hm.surface
  haveI := hA.1.t2Space
  have sm : Side A.neg T Zm := hm.side
  have sp : Side A T Zp := hp.side
  obtain ⟨h, hh⟩ := exists_endMap sm sp hε
  refine ⟨h, ?_, fun h' hh' => Homeomorph.ext (congrFun (IsEndMap.eq sm hε hh'.ends hh))⟩
  have hTd : T ⊆ A.regDeSitter := fun x hx =>
    ((PhotonSides.dsRegions_subset hm.region hx).resolve_right fun h' => (sing_eq_empty hm hp ▸ (⟨hx, A.singPiece_subset_sing _ h'⟩ : x ∈ T ∩ A.sing) : x ∈ (∅ : Set M)))
  have hph : ∀ {Z : Set M} {b : Bool}, Hyps A T Z b → Z ⊆ A.photonPart := fun hZ => by
    obtain ⟨x, hx, he⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ.component
    exact he ▸ connectedComponentIn_subset _ _
  have hTZ : ∀ {Z : Set M} {b : Bool}, Hyps A T Z b → Disjoint T Z := fun hZ => Set.disjoint_left.2 fun x hx hx' =>
    hph hZ hx' (Or.inr (PhotonSides.dsRegions_subset hm.region hx))
  have hd : Disjoint Zm Zp := Set.disjoint_left.2 fun x hx hx' =>
    absurd (PhotonSides.bdPart_sign_unique (hph hm hx) (hm.photon.2 hx) (hp.photon.2 hx')) (by decide)
  obtain ⟨ι, hι, hιm⟩ := exists_leafProj sm sp hε (hA.isOpen_of_mem_dsRegions hm.region) hTd (isClosed_of_isCircle hm.circle) (isClosed_of_isCircle hp.circle) hd (hTZ hm) (hTZ hp) hh
  have hpair : ∀ (E : ℝ → Zm) (D : ℝ → ℝ), IsSidePair A T Zm false E D ↔ IsSidePair A T Zp true (h ∘ E) D := fun E D => by
    rw [isSidePair_iff_one hm (neg_sq_eq_one hε), isSidePair_iff_one hp hε, isPeriodicCover_comp_iff h]
    exact and_congr_right fun _ => and_congr_right fun _ => readsEnds_neg_iff hε hh
  obtain ⟨H, hpH⟩ := SideLocal.Hyps.of_deSitterSide hp
  have hpast : ∀ p ∈ T, ∃ z : Zm, PastEnd A ε p z := fun p hpT => by
    obtain ⟨Φ, a1, -⟩ := sm.prod (-ε) (neg_sq_eq_one hε)
    exact ⟨_, (pastEnd_iff_neg hε).2 (a1 ⟨p, hpT, (A.mem_regDeSitter_iff.1 (hTd hpT)).1⟩)⟩
  have hleaf : ∀ z : Zm, ∃ p ∈ T, PastEnd A ε p z := fun z =>
    (sm.exists_leaf (neg_sq_eq_one hε) z).imp fun p h => ⟨h.1, (pastEnd_iff_neg hε).2 h.2⟩
  refine ⟨hh, hpast, hleaf, ⟨ι, hι, fun κ hκ => hκ.eq hm.photon.1 hι⟩, fun κ hκ x hx => by rw [hκ.eq hm.photon.1 hι]; exact hιm x hx, hpair, fun h1 h2 => ?_, fun {E D E' D'} h1 h2 κ hκ hκE => ?_⟩
  · obtain ⟨g, ψ, hψ, -, -, hE, -⟩ := hpH.exists_eq h2 ((hpair _ _).1 h1)
    exact ⟨ψ, hψ, fun s => (hE s).symm⟩
  · obtain ⟨-, ψ, hψ, hs, hmono, hE, -⟩ := hpH.exists_eq h2 ((hpair _ _).1 h1)
    obtain ⟨m, hm0⟩ := h2.cover.fiber (ψ 0) (κ 0) (by rw [← hE, hκE]; rfl)
    have hκψ : ∀ s, κ s = ψ s + m := congrFun (h2.cover.isCoveringMap.eq_of_comp_eq (g₁ := κ) (g₂ := fun s => ψ s + m) hκ (hψ.add continuous_const) (funext fun s => by
      simp only [Function.comp_apply]; rw [h2.cover.add_int, hκE, ← hE]; rfl) 0 hm0)
    refine ⟨fun y => ?_, ?_, ?_⟩
    · obtain ⟨s, hs⟩ := hs (y - m)
      exact ⟨s, by rw [hκψ, hs]; ring⟩
    · rcases hmono with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · exact Or.inl ⟨fun s t hst => by rw [hκψ, hκψ]; linarith [a1 hst], fun s => by rw [hκψ, hκψ, a2]; ring⟩
      · exact Or.inr ⟨fun s t hst => by rw [hκψ, hκψ]; linarith [a1 hst], fun s => by rw [hκψ, hκψ, a2]; ring⟩
    · obtain ⟨g, hg, hu⟩ := hpH.existsUnique_eq h2 ((hpair _ _).1 h1) hκ fun s => (hκE s).symm
      refine ⟨g⁻¹, fun s => by rw [hg, GTilde.inv_apply_apply], fun g' hg' => ?_⟩
      rw [← hu g'⁻¹ fun s => by rw [hg', GTilde.inv_apply_apply], inv_inv]

/-! ## 4. The `ℝP¹`-structures -/

/-- Two developing maps that are equal along `E` and `h ∘ E` make `h` projective. -/
theorem isGXMorphism_of_devAlong {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace RP1 X] [ChartedSpace RP1 Y] {h : X → Y} (hc : Continuous h)
    {E : ℝ → X} {D : ℝ → RP1} (hE : IsPeriodicCover E) (h1 : IsDevAlong E D) (h2 : IsDevAlong (h ∘ E) D) : IsGXMorphism PSL(2, ℝ) RP1 h := by
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨s, rfl⟩ := hE.surjective x
  obtain ⟨g, hg⟩ := h1 s
  obtain ⟨g', hg'⟩ := h2 s
  refine ⟨g'⁻¹ * g, ?_⟩
  filter_upwards [hE.isCoveringMap.isLocalHomeomorph.isOpenMap.image_mem_nhds (hg.and hg')]
  rintro _ ⟨s', ⟨h3, h4⟩, rfl⟩
  rw [mul_smul, ← h3, h4, inv_smul_smul]; rfl

/-- The same for a homeomorphism and its inverse. -/
theorem isGXMorphism_both {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace RP1 X] [ChartedSpace RP1 Y] (h : X ≃ₜ Y)
    {E : ℝ → X} {D : ℝ → RP1} (hE : IsPeriodicCover E) (h1 : IsDevAlong E D) (h2 : IsDevAlong (h ∘ E) D) :
    IsGXMorphism PSL(2, ℝ) RP1 h ∧ IsGXMorphism PSL(2, ℝ) RP1 h.symm := by
  refine ⟨isGXMorphism_of_devAlong h.continuous hE h1 h2, isGXMorphism_of_devAlong h.symm.continuous (isPeriodicCover_homeomorph_comp h hE) h2 ?_⟩
  rwa [← Function.comp_assoc, h.symm_comp_self, Function.id_comp]

/-- **`h` and `h⁻¹` are projective for the `ℝP¹`-structures from the de Sitter side** (`GX.DeSitterSide.sideChartedSpace`, l.1907–1916); light-like points on the circles are allowed. -/
theorem isGXMorphism_side (hm : Hyps A T Zm false) (hp : Hyps A T Zp true) {h : Zm ≃ₜ Zp} (hh : IsProjectiveEnds A T Zm Zp ε h) :
    letI := sideChartedSpace hm
    letI := sideChartedSpace hp
    IsGXMorphism PSL(2, ℝ) RP1 h ∧ IsGXMorphism PSL(2, ℝ) RP1 h.symm := by
  letI := sideChartedSpace hm
  letI := sideChartedSpace hp
  obtain ⟨E, D, hP⟩ := exists_isSidePair hm
  have h1 := (isSidePair_iff_isDevPair hm).1 hP
  have h2 := (isSidePair_iff_isDevPair hp).1 ((hh.pair E D).1 hP)
  exact isGXMorphism_both h h1.1 h1.2.2 h2.2.2

/-- **A projective isomorphism between two circles of photons without singular point**, for the `ℝP¹`-structures of record, those of the charts of `A` (`GX.IsPhotonCircle.rp1ChartedSpace`): `h` and `h⁻¹` are read, in the charts of `ℝP¹`, as elements of `PSL(2, ℝ)`. -/
def IsProjIso (A : SingularHSStructure M) (Zm Zp : Set M) (h : Zm ≃ₜ Zp) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ (hns : ∀ z ∈ Zm, z ∉ A.sing) (hns' : ∀ z ∈ Zp, z ∉ A.sing) (hC : IsPhotonCircle (regSet A Zm)) (hC' : IsPhotonCircle (regSet A Zp)),
    letI := hC.rp1ChartedSpace
    letI := hC'.rp1ChartedSpace
    IsGXMorphism PSL(2, ℝ) RP1 ((regSetHomeo hns).trans (h.trans (regSetHomeo hns').symm)) ∧
      IsGXMorphism PSL(2, ℝ) RP1 ((regSetHomeo hns).trans (h.trans (regSetHomeo hns').symm)).symm

/-- **`h` is a projective isomorphism for the structures of record**, if the circles have no singular point. -/
theorem IsProjectiveEnds.isProjIso (hm : Hyps A T Zm false) (hp : Hyps A T Zp true) {h : Zm ≃ₜ Zp} (hh : IsProjectiveEnds A T Zm Zp ε h)
    (hns : ∀ z ∈ Zm, z ∉ A.sing) (hns' : ∀ z ∈ Zp, z ∉ A.sing) : IsProjIso A Zm Zp h := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨E, D, hP⟩ := exists_isSidePair hm
  obtain ⟨hC, h1⟩ := (isSidePair_iff_isDev hm hns).1 hP
  obtain ⟨hC', h2⟩ := (isSidePair_iff_isDev hp hns').1 ((hh.pair E D).1 hP)
  letI := hC.rp1ChartedSpace
  letI := hC'.rp1ChartedSpace
  refine ⟨hns, hns', hC, hC', isGXMorphism_both _ h1.1 h1.2.2 ?_⟩
  exact h2.2.2

/-! ## 5. The invariants of the circles -/

/-- `f ∈ G̃` is a lifted holonomy of the circle of photons `Z`, without singular point, for the canonical orientation (`GX.HasLiftedHolonomy`, l.729–737). -/
def HasHolonomy (A : SingularHSStructure M) (Z : Set M) (f : GTilde) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ hC : IsPhotonCircle (regSet A Z), @HasLiftedHolonomy _ _ hC.rp1ChartedSpace f

/-- `θ` is the angle of the circle of photons `Z` (`GX.HasRealAngle`, l.742–744). -/
def HasAngle (A : SingularHSStructure M) (Z : Set M) (θ : ℝ) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ hC : IsPhotonCircle (regSet A Z), @HasRealAngle _ _ hC.rp1ChartedSpace θ

/-- `Z` is of degree `k` (l.739–740): a lifted holonomy is `δᵏ f₀`, `f₀` with a fixed point in `ℝP̃¹`. -/
def HasDeg (A : SingularHSStructure M) (Z : Set M) (k : ℤ) : Prop :=
  ∃ f f₀ : GTilde, HasHolonomy A Z f ∧ (∃ x, f₀ x = x) ∧ f = GTilde.delta ^ k * f₀

theorem hasLiftedHolonomy_of_morphism {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace RP1 X] [ChartedSpace RP1 Y] {h : X ≃ₜ Y}
    (hh : IsGXMorphism PSL(2, ℝ) RP1 h) {f : GTilde} (hf : HasLiftedHolonomy X f) : HasLiftedHolonomy Y f := by
  obtain ⟨E, D, hE, hDc, hDm, hD, hDf⟩ := hf
  refine ⟨h ∘ E, D, isPeriodicCover_homeomorph_comp h hE, hDc, hDm, fun s => ?_, hDf⟩
  obtain ⟨g, hg⟩ := hD s
  obtain ⟨k, hk⟩ := hh.exists_smul_eq (E s)
  refine ⟨g * k⁻¹, ?_⟩
  filter_upwards [hg, hE.isCoveringMap.continuous.continuousAt.eventually hk] with s' h1 h2
  rw [h1, mul_smul]
  simp only [Function.comp_apply]
  rw [h2, inv_smul_smul]

/-- **Projectively isomorphic circles of photons have the same lifted holonomies, the same angle and the same degree.** -/
theorem IsProjIso.invariants {h : Zm ≃ₜ Zp} (hh : IsProjIso A Zm Zp h) :
    (∀ f, HasHolonomy A Zm f ↔ HasHolonomy A Zp f) ∧ (∀ θ, HasAngle A Zm θ ↔ HasAngle A Zp θ) ∧ ∀ k, HasDeg A Zm k ↔ HasDeg A Zp k := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hns, hns', hC, hC', h1, h2⟩ := hh
  letI := hC.rp1ChartedSpace
  letI := hC'.rp1ChartedSpace
  have key : ∀ f, HasHolonomy A Zm f ↔ HasHolonomy A Zp f := fun f =>
    ⟨fun ⟨_, hf⟩ => ⟨hC', hasLiftedHolonomy_of_morphism h1 hf⟩, fun ⟨_, hf⟩ => ⟨hC, hasLiftedHolonomy_of_morphism h2 hf⟩⟩
  refine ⟨key, fun θ => ⟨fun ⟨_, f, hf, h⟩ => ⟨hC', f, hasLiftedHolonomy_of_morphism h1 hf, h⟩, fun ⟨_, f, hf, h⟩ => ⟨hC, f, hasLiftedHolonomy_of_morphism h2 hf, h⟩⟩, fun k => ?_⟩
  exact exists_congr fun f => exists_congr fun f₀ => and_congr_left fun _ => key f

/-- A circle of photons without singular point that has a projective isomorphism has a lifted holonomy and an angle. -/
theorem IsProjIso.exists_holonomy {h : Zm ≃ₜ Zp} (hh : IsProjIso A Zm Zp h) : (∃ f, HasHolonomy A Zm f) ∧ ∃ θ, HasAngle A Zm θ := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨-, -, hC, -⟩ := hh
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  obtain ⟨f, hf⟩ := exists_hasLiftedHolonomy hC.isCircle
  exact ⟨⟨f, hC, hf⟩, GTilde.angle f, hC, f, hf, rfl⟩

end Main

/-! ## 6. The causally regular sphere -/

section Sphere

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Hm Hp Cm Cp : Set M}

/-- **The two circles of a causally regular surface satisfy the hypotheses of (1)**, if `dS²(Σ)` has no singular point. -/
theorem hyps_of_picture [CompactSpace M] (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hs : ∀ x ∈ A.sing, x ∉ A.dsPart)
    (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) : Hyps A T Cm false ∧ Hyps A T Cp true := by
  haveI := hA.1.t2Space
  have hhd := PhotonSides.not_highDegree_of_isCausal hc
  have hT : T ∈ A.dsRegions := by rw [hP.ds]; rfl
  have key : ∀ {b : Bool} {H Z : Set M}, H ∈ A.hypRegions b → PosposBothAssembly.IsAdjacentAlong A T H Z → Hyps A T Z b := fun {b H Z} hH hadj => by
    have hS := PhotonSides.sides_of_isAdjacentAlong hA hhd hT hH hadj
    obtain ⟨z, hz, hZ⟩ := hadj.component
    have hzZ : z ∈ Z := hZ ▸ mem_connectedComponentIn hz
    exact ⟨inferInstance, hA, hhd, hT, fun ⟨γ, h, _⟩ => hc.2 ⟨γ, h⟩, fun x hx => absurd (PhotonSides.dsRegions_subset hT hx.1) (hs x hx.2),
      RegionGraph.mem_nonisolatedComponents_of_sides hA hhd hadj.component hS, ⟨z, ⟨hzZ, hS.closure_ds hzZ⟩, hS.sign hzZ⟩, hadj.circle⟩
  exact ⟨key (by rw [hP.past]; rfl) hP.adj_past, key (by rw [hP.future]; rfl) hP.adj_future⟩

/-- Without singular point in `dS²(Σ)`, a causal surface has no closed continued leaf. -/
theorem noClosedExtLeaf_of_regular (hS : HyphypNonPositive.IsClosedCausalHSSurface A) (hs : ∀ x ∈ A.sing, x ∉ A.dsPart) :
    ∀ T ∈ A.dsRegions, ∀ ε : ℝ, ε ^ 2 = 1 → ¬ LeafExtended.HasClosedExtLeafIn A ε T := fun _ hT _ hε =>
  TachyonCycle.noClosedExtLeafIn_surface hS.isSingularHSSurface hε hT (fun ⟨γ, h, _⟩ => hS.isCausal.2 ⟨γ, h⟩)
    fun x hx => absurd (PhotonSides.dsRegions_subset hT hx.1) (hs x (LeafExtended.sTwo_subset_sing hx.2))

/-- **(2), light-like points allowed.** `Σ` a closed connected causal singular HS-surface, causally regular, no singular point of which is in `dS²(Σ)`. -/
theorem projectiveEnds_of_regular (hS : HyphypNonPositive.IsClosedCausalHSSurface A) (hr : A.ThierryRegular) (hs : ∀ x ∈ A.sing, x ∉ A.dsPart) :
    ∃ T Hm Hp Cm Cp, Thierry.RegularPicture A T Hm Hp Cm Cp ∧ Hyps A T Cm false ∧ Hyps A T Cp true ∧ T ∪ Cm ∪ Cp = closure T ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ∃! h : Cm ≃ₜ Cp, IsProjectiveEnds A T Cm Cp ε h := by
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  haveI := hA.1.t2Space
  obtain ⟨T, Hm, Hp, Cm, Cp, hP⟩ := Thierry.exists_regularPicture hA (PhotonSides.not_highDegree_of_isCausal hS.isCausal)
    (Thierry.dsRegions_shapes_of_noClosedExtLeaf hS (noClosedExtLeaf_of_regular hS hs)).2 (Thierry.circles hS) hr
  obtain ⟨h1, h2⟩ := hyps_of_picture hA hS.isCausal hs hP
  refine ⟨T, Hm, Hp, Cm, Cp, hP, h1, h2, ?_, fun ε hε => existsUnique_projectiveEnds h1 h2 hε⟩
  rw [union_assoc, ← hP.frontier_ds, closure_eq_self_union_frontier]

/-- **The remark** (l.3013–3017). `Σ` a singular HS-surface homeomorphic to the sphere, causal and causally regular, every singular point of which is time-like. -/
theorem projective_isomorphism (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hs : Nonempty (M ≃ₜ Sph2)) (hr : A.ThierryRegular)
    (he : ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b)) :
    ∃ T Hm Hp Cm Cp, Thierry.RegularPicture A T Hm Hp Cm Cp ∧ T ∪ Cm ∪ Cp = closure T ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ∃! h : Cm ≃ₜ Cp, IsProjectiveEnds A T Cm Cp ε h ∧ IsProjIso A Cm Cp h := by
  have hh : ∀ x ∈ A.sing, ∃ b, x ∈ A.hypPart b := fun x hx => (he x hx).imp fun b h => Or.inr h
  obtain ⟨T, Hm, Hp, Cm, Cp, hP, h1, h2, h3, h4⟩ := projectiveEnds_of_regular (Thierry.surface_of_sphere hA hc hs) hr fun x hx hd => by
    obtain ⟨b, hb⟩ := hh x hx
    exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hb hd
  have hns : ∀ x ∈ A.photonPart, x ∉ A.sing := fun x hx hxs => by
    obtain ⟨b, hb⟩ := hh x hxs
    refine hx (Or.inl ?_)
    cases b
    · exact Or.inr hb
    · exact Or.inl hb
  rw [hP.photons] at hns
  refine ⟨T, Hm, Hp, Cm, Cp, hP, h3, fun ε hε => ?_⟩
  obtain ⟨h, h5, h6⟩ := h4 ε hε
  exact ⟨h, ⟨h5, h5.isProjIso h1 h2 (fun z hz => hns z (Or.inl hz)) fun z hz => hns z (Or.inr hz)⟩, fun h' hh' => h6 h' hh'.1⟩

/-- **The form of DEC-249**: under the hypotheses of `projective_isomorphism` the past and the future circle are projectively isomorphic, and have the same lifted holonomies, the same angle, the same degree; a holonomy and an angle exist. -/
theorem same_invariants (hA : IsSingularHSSurface M A) (hc : A.IsCausal) (hs : Nonempty (M ≃ₜ Sph2)) (hr : A.ThierryRegular)
    (he : ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b)) :
    ∃ T Hm Hp Cm Cp, Thierry.RegularPicture A T Hm Hp Cm Cp ∧ (∃ h : Cm ≃ₜ Cp, IsProjIso A Cm Cp h) ∧ (∃ f, HasHolonomy A Cm f) ∧ (∃ θ, HasAngle A Cm θ) ∧
      (∀ f, HasHolonomy A Cm f ↔ HasHolonomy A Cp f) ∧ (∀ θ, HasAngle A Cm θ ↔ HasAngle A Cp θ) ∧ ∀ k, HasDeg A Cm k ↔ HasDeg A Cp k := by
  obtain ⟨T, Hm, Hp, Cm, Cp, hP, -, h⟩ := projective_isomorphism hA hc hs hr he
  obtain ⟨h, ⟨-, h1⟩, -⟩ := h 1 (one_pow 2)
  exact ⟨T, Hm, Hp, Cm, Cp, hP, ⟨h, h1⟩, h1.exists_holonomy.1, h1.exists_holonomy.2, h1.invariants⟩

end Sphere

/-! ## 7. Instances -/

section Instances

local notation "𝕄" => Causal.Minkowski 2

/-- In a chart onto `HS²` whose source is everything, the future end of the `ε`-leaf of `q` is the end in `dS²` of the leaf of `e q`. -/
theorem futureEnd_global {M : Type*} [TopologicalSpace M] [T2Space M] {A : SingularHSStructure M} {ε : ℝ} (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    (hs : e.source = univ) (ht : e.target = univ) {q : M} (hq : q ∈ A.regDeSitter) : FutureEnd A ε q (e.symm (isoField ε (e q))) := by
  have hT : ∀ σ, σ ∈ e.target := fun σ => ht ▸ mem_univ σ
  have hqe : q ∈ e.source := hs ▸ mem_univ q
  have hd : e q ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 hq).2 e he hqe
  have hzb : e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus :=
    ⟨e, he, e.map_target (hT _), by rw [e.right_inv (hT _)]; exact isoField_mem_bdPlus hε hd⟩
  have hlim : Tendsto (fun s => e.symm (isoCurve ε (e q) s)) atTop (𝓝 (e.symm (isoField ε (e q)))) :=
    (e.continuousAt_symm (hT _)).tendsto.comp (tendsto_isoCurve_atTop hε hd)
  have hread : LeafSinkLight.ReadsLeaf A ε (e q) fun s => e.symm (isoCurve ε (e q) s) :=
    ⟨hd, e.continuousOn_symm.comp (continuous_isoCurve hε hd).continuousOn fun s _ => hT _,
      fun r _ => ⟨e, he, 1, 1, one_pos, fun r' _ _ => ⟨e.map_target (hT _), by rw [e.right_inv (hT _), one_smul]⟩⟩⟩
  have hE := hread.futureEnd hε hlim (notMem_regDeSitter_of_bdPlus hzb)
  rw [isoCurve_zero, e.left_inv hqe] at hE
  exact hE.1

/-- **Instance `HS²`**: all the hypotheses of `projective_isomorphism`; and for `dS²`, `∂ℍ²₋`, `∂ℍ²₊` the map of the ends is the antipodal map, for both foliations. -/
theorem instance_hs2 :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    (IsSingularHSSurface (HS 2) A ∧ A.IsCausal ∧ Nonempty (HS 2 ≃ₜ Sph2) ∧ A.ThierryRegular ∧ ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b)) ∧
      Hyps A T (HS.piece 2 .bdMinus) false ∧ Hyps A T (HS.piece 2 .bdPlus) true ∧
        ∀ ε : ℝ, ε ^ 2 = 1 → ∃ h : HS.piece 2 .bdMinus ≃ₜ HS.piece 2 .bdPlus, IsProjectiveEnds A T _ _ ε h ∧ IsProjIso A _ _ h ∧ ∀ z, (h z : HS 2) = -(z : HS 2) := by
  intro A T
  have hE := Thierry.example_hs2
  have hm : Hyps A T (HS.piece 2 .bdMinus) false := (DeSitterSide.instance_hs2 false).1
  have hp : Hyps A T (HS.piece 2 .bdPlus) true := (DeSitterSide.instance_hs2 true).1
  haveI : T2Space (HS 2) := hm.surface.1.t2Space
  refine ⟨⟨hE.surface.isSingularHSSurface, hE.surface.isCausal, hE.sphere, hE.situation, fun x hx => absurd hx (notMem_empty x)⟩, hm, hp, fun ε hε => ?_⟩
  obtain ⟨h, hh, -⟩ := existsUnique_projectiveEnds hm hp hε
  refine ⟨h, hh, hh.isProjIso hm hp (fun z _ => notMem_empty z) fun z _ => notMem_empty z, fun z => ?_⟩
  obtain ⟨e, he, hee⟩ : ∃ e ∈ A.atlas, e = OpenPartialHomeomorph.refl (HS 2) := ⟨_, rfl, rfl⟩
  obtain ⟨q, hq, hqz⟩ := hm.side.exists_leaf (neg_sq_eq_one hε) z
  have hq' : PastEnd A ε q z := (pastEnd_iff_neg hε).2 hqz
  have hqd := mem_of_futureEnd (neg_sq_eq_one hε) hqz
  have h1 := futureEnd_global (A := A.neg) (neg_sq_eq_one hε) (e := negChart e) ⟨e, he, rfl⟩ (by rw [negChart_source, hee]; rfl) (by rw [hee]; ext; simp [negChart]) hqd
  have h2 := futureEnd_global (A := A) hε he (by rw [hee]; rfl) (by rw [hee]; rfl) (by rwa [← SingularHSStructure.regDeSitter_neg])
  rw [futureEnd_unique ((hh.ends q hq z).1 hq') h2, futureEnd_unique hqz h1]
  subst hee
  show isoField ε q = - -isoField (-ε) (-q)
  rw [neg_neg, isoField_antipode]

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- On a segment from a future time-like `p` to `−p` through `u ⊥ p`, `Q(u) = −Q(p)`: the point at angle `t ∈ [0, π]` is in `ℍ²₊` if and only if `t < π/4`, in `ℍ²₋` if and only if `t > 3π/4`, in `dS²` if and only if `π/4 < t < 3π/4`. -/
theorem region_arcPt_timelike {p : HS 2} (hp : p ∈ HS.piece 2 .hypPlus) {u : 𝕄} (hB : Causal.Flat.minkB (p : 𝕄) u = 0)
    (hQ : Causal.Flat.minkQ u = -Causal.Flat.minkQ (p : 𝕄)) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    (arcPt p u t ∈ HS.piece 2 (hypPiece true) ↔ t < Real.pi / 4) ∧ (arcPt p u t ∈ HS.piece 2 (hypPiece false) ↔ 3 * Real.pi / 4 < t) ∧
      (arcPt p u t ∈ HS.piece 2 .deSitter ↔ Real.pi / 4 < t ∧ t < 3 * Real.pi / 4) := by
  have hP : Causal.Flat.minkQ (p : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  have hpi := Real.pi_pos
  have hu0 : tpMk p u ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
    rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at hB
    have hc0 : c = 0 := (mul_eq_zero.1 hB).resolve_right hP.ne
    rw [hc, hc0, zero_smul, Causal.Flat.minkQ_zero] at hQ
    linarith
  set v := arcVec p u t with hvdef
  have hv0 : v ≠ 0 := arcVec_ne_zero p hu0 t
  have hcoe : (arcPt p u t : 𝕄) = ‖v‖⁻¹ • v := coe_rayNormalize _ hv0
  have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv0)
  have hQv : Causal.Flat.minkQ v = Causal.Flat.minkQ (p : 𝕄) * (Real.cos t ^ 2 - Real.sin t ^ 2) := by
    rw [hvdef, arcVec, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul,
      Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hB, hQ]
    ring
  have hBv : Causal.Flat.minkB v (p : 𝕄) = Real.cos t * Causal.Flat.minkQ (p : 𝕄) := by
    rw [hvdef, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_comm u, hB, ← Causal.Flat.minkQ_eq_minkB]
    ring
  have hTL : ∀ ε' : Bool, arcPt p u t ∈ HS.piece 2 (hypPiece ε') ↔ ThierryTL ε' v := by
    intro ε'
    rw [mem_piece_hypPiece_iff_thierryTL]
    refine ⟨fun h => ?_, fun h => hcoe ▸ h.smul hn⟩
    have := h.smul (inv_pos.2 hn)
    rwa [hcoe, smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at this
  have h1 : t < Real.pi / 4 → ThierryTL true v := fun h => by
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith⟩
    have h2 := (thierry_cos_sq_sub_pos_iff ht).2 (Or.inl h)
    exact ThierryTL.of_minkB_neg (u := (p : 𝕄)) (mem_piece_hypPiece_iff_thierryTL (ε := true).1 hp) (by rw [hQv]; exact mul_neg_of_neg_of_pos hP h2)
      (by rw [hBv]; exact mul_neg_of_pos_of_neg hc hP)
  have h2 : 3 * Real.pi / 4 < t → ThierryTL false v := fun h => by
    have hc : Real.cos t < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [ht.2])
    have h2 := (thierry_cos_sq_sub_pos_iff ht).2 (Or.inr h)
    refine ThierryTL.of_minkB_neg (u := -(p : 𝕄)) ?_ (by rw [hQv]; exact mul_neg_of_neg_of_pos hP h2)
      (by rw [Causal.Flat.minkB_neg_right, hBv]; nlinarith)
    show Causal.Flat.IsFutureTimelike (-(-(p : 𝕄)))
    rw [neg_neg]; exact hp
  have h3 : ∀ b, ThierryTL b v → t < Real.pi / 4 ∨ 3 * Real.pi / 4 < t := fun b h => by
    rw [← thierry_cos_sq_sub_pos_iff ht]
    have := h.minkQ_neg
    rw [hQv] at this
    exact (neg_iff_pos_of_mul_neg this).1 hP
  have h4 : ThierryTL true v → ThierryTL false v → False := fun a b => by
    have h5 := a.1; have h6 := b.1
    simp only [cond_true, cond_false, Prod.fst_neg] at h5 h6
    linarith
  rw [hTL, hTL]
  refine ⟨⟨fun h => (h3 _ h).resolve_right fun h' => h4 h (h2 h'), h1⟩, ⟨fun h => (h3 _ h).resolve_left fun h' => h4 (h1 h') h, h2⟩, ?_⟩
  show 0 < Causal.Flat.minkQ (arcPt p u t : 𝕄) ↔ _
  rw [hcoe, Causal.Flat.minkQ_smul, hQv, ← thierry_cos_sq_sub_neg_iff ht]
  have h5 : 0 < ‖v‖⁻¹ ^ 2 := by positivity
  constructor
  · intro h
    have := pos_of_mul_pos_right h h5.le
    by_contra h'
    linarith [mul_nonpos_of_nonpos_of_nonneg hP.le (not_lt.1 h')]
  · intro h
    exact mul_pos h5 (mul_pos_of_neg_of_neg hP h)

/-- **The parts of the suspension of an elliptic circle**, every cone angle: up to a homeomorphism `G` along the segments, `ℍ²₊(Σ)` is the cone `{t < π/4}` about `p̄`, `ℍ²₋(Σ)` the cone `{t > 3π/4}` about `−p̄`, `dS²(Σ)` the band between. -/
theorem exists_timelike_parts (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) : ∃ G : BiSusp L ≃ₜ BiSusp L,
    Δ.suspStructure.hypPart true = G ⁻¹' {y | BiSusp.ht y < Real.pi / 4} ∧ Δ.suspStructure.hypPart false = G ⁻¹' {y | 3 * Real.pi / 4 < BiSusp.ht y} ∧
      Δ.suspStructure.dsPart = G ⁻¹' {y | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4} := by
  haveI := C.nonempty
  have hP : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  have hπ := Real.pi_pos
  set r : ℝ → ℝ := fun s => √(arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄)) with hr
  have hr2 : ∀ s, r s ^ 2 = arcPerpQ C.pt (Δ.vlift s) / -Causal.Flat.minkQ (C.pt : 𝕄) := fun s =>
    Real.sq_sqrt (div_pos (AnnulusFullTurn.arcPerpQ_pos hP (Δ.tpMk_vlift_ne s)) (by linarith)).le
  have hr0 : ∀ s, 0 < r s := fun s => Real.sqrt_pos.2 (div_pos (AnnulusFullTurn.arcPerpQ_pos hP (Δ.tpMk_vlift_ne s)) (by linarith))
  obtain ⟨aL, haL, haE⟩ := Δ.periodic.exists_descend (f := r) (Δ.continuous_arcPerpQ_vlift.div_const _).sqrt fun s => by
    simp only [hr, Δ.arcPerpQ_vlift_add_one]
  obtain ⟨bL, hbL, hbE⟩ := Δ.periodic.exists_descend Δ.continuous_arcLam_vlift fun s => Δ.arcLam_vlift_add_one s
  have ha0 : ∀ σ, 0 < aL σ := fun σ => by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    rw [haE]; exact hr0 s
  set G := BiSusp.reparamHomeo haL hbL ha0 with hGdef
  have hG : ∀ σ t, BiSusp.ht (G (BiSusp.mk σ t)) = suspAngle (aL σ) (bL σ) t := fun σ t => by
    rw [hGdef, BiSusp.reparamHomeo_apply, BiSusp.reparam_mk, BiSusp.ht_mk]
  have hGN : BiSusp.ht (G (BiSusp.north L)) = 0 := by
    obtain ⟨σ, t, h⟩ := BiSusp.mk_surjective (BiSusp.north L)
    rw [← h, hG, suspAngle_eq_zero_iff (ha0 σ) _ t.2, ← BiSusp.ht_mk σ t, h]; rfl
  have hGS : BiSusp.ht (G (BiSusp.south L)) = Real.pi := by
    obtain ⟨σ, t, h⟩ := BiSusp.mk_surjective (BiSusp.south L)
    rw [← h, hG, suspAngle_eq_pi_iff (ha0 σ) _ t.2, ← BiSusp.ht_mk σ t, h]; rfl
  set A := Δ.suspStructure
  have hN : BiSusp.north L ∈ A.hypPart true := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hS : BiSusp.south L ∈ A.hypPart false := Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hp⟩
  have hhh : ∀ x, x ∈ A.hypPart true → x ∈ A.hypPart false → False := fun x h h' => Set.disjoint_left.1 A.disjoint_hypPart h h'
  -- the regular points
  have key : ∀ y ∉ BiSusp.poles L, ∃ u : 𝕄, Causal.Flat.minkB (C.pt : 𝕄) u = 0 ∧ Causal.Flat.minkQ u = -Causal.Flat.minkQ (C.pt : 𝕄) ∧
      ∀ P : HSPiece, y ∈ A.regPiece P ∪ A.singPiece P ↔ arcPt C.pt u (BiSusp.ht (G y)) ∈ HS.piece 2 P := by
    intro y hy
    obtain ⟨e, he, hye⟩ := A.exists_chart (x := y) hy
    have hreg : ∀ P, y ∈ A.regPiece P ∪ A.singPiece P ↔ e y ∈ HS.piece 2 P := fun P =>
      ⟨fun h => (A.mem_regPiece_iff.1 (h.resolve_right fun h' => hy (A.singPiece_subset_sing P h'))).2 e he hye, fun h => Or.inl ⟨e, he, hye, h⟩⟩
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have h0 := BiSusp.notMem_poles_iff.1 hy
    rw [BiSusp.ht_mk] at h0
    obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' (X := Unit) (x₀ := ()) he (ŝ := fun _ => s) continuous_const (τ := fun _ => t) h0.1 h0.2 hye
    have hrs := (hr0 s).ne'
    have hu : ((r s * Causal.Flat.minkQ (C.pt : 𝕄))⁻¹ • perpLin C.pt (Δ.vlift s) : 𝕄) =
        (r s)⁻¹ • Δ.vlift s + (-(r s)⁻¹ * arcLam C.pt (Δ.vlift s)) • (C.pt : 𝕄) := by
      rw [perpLin_apply, arcLam]
      have := hP.ne
      match_scalars <;> field_simp
    refine ⟨(r s * Causal.Flat.minkQ (C.pt : 𝕄))⁻¹ • perpLin C.pt (Δ.vlift s), by rw [Causal.Flat.minkB_smul_right, minkB_perpLin, mul_zero], ?_, fun P => ?_⟩
    · have h1 : Causal.Flat.minkQ (perpLin C.pt (Δ.vlift s)) = r s ^ 2 * -Causal.Flat.minkQ (C.pt : 𝕄) * Causal.Flat.minkQ (C.pt : 𝕄) ^ 2 := by
        have := hP.ne
        rw [hr2, arcPerpQ]; field_simp
      rw [Causal.Flat.minkQ_smul, h1]
      have := hP.ne
      field_simp
    · rw [hreg, hg.self_of_nhds, HS.smul_mem_piece_iff, hG, haE, hbE, arcPt_eq_arcPt_suspAngle C.pt (Δ.tpMk_vlift_ne s) (inv_pos.2 (hr0 s)) hu t.2, inv_inv]
      rw [show -(-(r s)⁻¹ * arcLam C.pt (Δ.vlift s)) / (r s)⁻¹ = arcLam C.pt (Δ.vlift s) by field_simp]
  refine ⟨G, ?_, ?_, ?_⟩ <;> ext y <;> by_cases hy : y ∈ BiSusp.poles L
  · rw [BiSusp.poles_eq] at hy
    rcases hy with rfl | rfl
    · exact iff_of_true hN (by show BiSusp.ht _ < _; rw [hGN]; linarith)
    · exact iff_of_false (fun h => hhh _ h hS) (by show ¬ BiSusp.ht _ < _; rw [hGS]; linarith)
  · obtain ⟨u, hB, hQ, hk⟩ := key y hy
    exact (hk _).trans (region_arcPt_timelike hp hB hQ (BiSusp.ht_mem _)).1
  · rw [BiSusp.poles_eq] at hy
    rcases hy with rfl | rfl
    · exact iff_of_false (fun h => hhh _ hN h) (by show ¬ _ < BiSusp.ht _; rw [hGN]; linarith)
    · exact iff_of_true hS (by show _ < BiSusp.ht _; rw [hGS]; linarith)
  · obtain ⟨u, hB, hQ, hk⟩ := key y hy
    exact (hk _).trans (region_arcPt_timelike hp hB hQ (BiSusp.ht_mem _)).2.1
  · rw [BiSusp.poles_eq] at hy
    rcases hy with rfl | rfl
    · exact iff_of_false (fun h => Set.disjoint_left.1 (A.disjoint_hypPart_dsPart _) hN h) (by rintro ⟨h, -⟩; rw [hGN] at h; linarith)
    · exact iff_of_false (fun h => Set.disjoint_left.1 (A.disjoint_hypPart_dsPart _) hS h) (by rintro ⟨-, h⟩; rw [hGS] at h; linarith)
  · obtain ⟨u, hB, hQ, hk⟩ := key y hy
    exact (hk _).trans (region_arcPt_timelike hp hB hQ (BiSusp.ht_mem _)).2.2

/-- A circle of regular photons beside a region whose closure has no singular point satisfies the hypotheses, and there is a hyperbolic region of its sign on the other side. -/
theorem hyps_of_regular_photon {M : Type*} [TopologicalSpace M] [CompactSpace M] {A : SingularHSStructure M} {T : Set M} {b : Bool} {z : M} (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hTs : closure T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hz : z ∈ closure T) (hzb : z ∈ A.regPiece (bdPiece b)) (hZ : IsCircle (connectedComponentIn A.photonPart z)) :
    Hyps A T (connectedComponentIn A.photonPart z) b ∧ ∃ H ∈ A.hypRegions b, z ∈ closure H := by
  haveI := hA.1.t2Space
  have hzP := AnnulusFullTurn.mem_photonPart_of_regPiece hzb
  have hzz := mem_connectedComponentIn hzP
  obtain ⟨b', H, hS⟩ := AnnulusFullTurn.component_sides_regular hA hT hTs hz hzP
  obtain rfl := PhotonSides.bdPart_sign_unique hzP (hS.sign hzz) (Or.inl hzb)
  exact ⟨⟨inferInstance, hA, hhd, hT, hc, fun x hx => absurd (hTs ▸ (⟨subset_closure hx.1, hx.2⟩ : x ∈ closure T ∩ A.sing) : x ∈ (∅ : Set M)) (notMem_empty x),
    RegionGraph.mem_nonisolatedComponents_of_sides hA hhd ⟨z, hzP, rfl⟩ hS, ⟨z, ⟨hzz, hz⟩, Or.inl hzb⟩, hZ⟩, H, hS.mem_hyp, hS.closure_hyp hzz⟩

/-- **The suspension of an elliptic circle satisfies the hypotheses of `projective_isomorphism`, whatever its cone angle**: `p̄` and `−p̄` are its only singular points, both time-like. -/
theorem hypotheses_of_timelike (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) :
    IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Δ.suspStructure.IsCausal ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧ Δ.suspStructure.ThierryRegular ∧
      ∀ x ∈ Δ.suspStructure.sing, ∃ b, x ∈ Δ.suspStructure.singPiece (hypPiece b) := by
  haveI := C.nonempty
  have φ : L ≃ₜ Circle := Classical.choice C.isCircle
  haveI : ConnectedSpace L := φ.symm.surjective.connectedSpace φ.symm.continuous
  haveI := HyphypNonPositive.compactSpace_biSusp φ
  have hA := Δ.isSingularHSSurface
  haveI := hA.1.t2Space
  have hP : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hp
  obtain ⟨G, gp, gm, gd⟩ := exists_timelike_parts Δ hp
  set A := Δ.suspStructure
  have dp : IsOpenDisk (G ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 4}) := (BiSusp.isOpenDisk_ht_lt φ).preimage_homeomorph G
  have dm : IsOpenDisk (G ⁻¹' {y : BiSusp L | 3 * Real.pi / 4 < BiSusp.ht y}) := (BiSusp.isOpenDisk_ht_gt φ).preimage_homeomorph G
  set T := G ⁻¹' {y : BiSusp L | Real.pi / 4 < BiSusp.ht y ∧ BiSusp.ht y < 3 * Real.pi / 4} with hTdef
  have hTc : IsConnected T := by
    have := (BiSusp.isConnected_band (S := L)).image _ G.symm.continuous.continuousOn
    rwa [G.image_symm] at this
  have hds : A.dsRegions = {T} := by
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = _
    rw [gd]; exact thierry_components_eq_singleton hTc
  have hhp : A.hypRegions true = {G ⁻¹' {y : BiSusp L | BiSusp.ht y < Real.pi / 4}} := by
    show {U | ∃ x ∈ A.hypPart true, U = connectedComponentIn (A.hypPart true) x} = _
    rw [gp]; exact thierry_components_eq_singleton (isConnected_of_homeomorph dp.2.some)
  have hhm : A.hypRegions false = {G ⁻¹' {y : BiSusp L | 3 * Real.pi / 4 < BiSusp.ht y}} := by
    show {U | ∃ x ∈ A.hypPart false, U = connectedComponentIn (A.hypPart false) x} = _
    rw [gm]; exact thierry_components_eq_singleton (isConnected_of_homeomorph dm.2.some)
  have hT : T ∈ A.dsRegions := by rw [hds]; rfl
  have hsing : ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b) := fun x hx => by
    have hx' : x ∈ BiSusp.poles L := hx
    rw [BiSusp.poles_eq] at hx'
    rcases hx' with rfl | rfl
    · exact ⟨true, L, inferInstance, C, Δ.isApexLink_north, hp⟩
    · exact ⟨false, L, inferInstance, C.antipode, Δ.isApexLink_south, HS.neg_mem_hypMinus_iff.2 hp⟩
  have hTs : closure T ∩ A.sing = ∅ := LeafEndsRegular.closure_inter_sing_of_hyp (fun x hx => by
    obtain ⟨b, hb⟩ := hsing x hx
    cases b
    · exact Or.inr (Or.inr hb)
    · exact Or.inl (Or.inr hb)) hT
  have hdeg : ∀ x ∈ A.sing, ¬ A.HasHighDegreeAt x := by
    obtain ⟨b, hb⟩ := GammaLinkCircle.exists_linkType_eq_timelike hP
    exact Δ.not_hasHighDegreeAt (by rw [hb]; simp [LinkType.IsHighDegree])
  have hccc : ¬ A.HasCCC := Δ.not_hasCCC_of_timelike hP
  have hc : ¬ ∃ γ : ℝ → BiSusp L, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h, _⟩ => hccc ⟨γ, h⟩
  obtain ⟨q, hq⟩ := hTc.nonempty
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := LeafEndsRegular.leaf_ends hA (one_pow 2) hT hTs hc hq
  have hcirc : ∀ {b : Bool} {z : BiSusp L}, z ∈ A.regPiece (bdPiece b) → IsCircle (connectedComponentIn A.photonPart z) := fun h =>
    AnnulusFullTurn.isCircle_component Δ hP (AnnulusFullTurn.mem_photonPart_of_regPiece h) (HyphypRegular.photon_regular Δ hP.ne)
  obtain ⟨h1, H, hH, hzH⟩ := hyps_of_regular_photon (b := true) hA (fun x hx _ => hdeg x hx) hT hTs hc hz.1.1 hz.2 (hcirc (b := true) hz.2)
  obtain ⟨-, H', hH', hzH'⟩ := hyps_of_regular_photon (b := false) hA (fun x hx _ => hdeg x hx) hT hTs hc hz'.1.1 hz'.2 (hcirc (b := false) hz'.2)
  have hann := (regionOver_of_adjacent h1.surface h1.degrees h1.region h1.no_ccc h1.btz h1.component h1.adjacent).annulus h1.circle
  rw [AnnulusFullTurn.diff_sing_of_closure hTs] at hann
  rw [hhp] at hH
  rw [hhm] at hH'
  obtain rfl := hH
  obtain rfl := hH'
  exact ⟨hA, ⟨hdeg, hccc⟩, ⟨C.suspHomeomorph.trans hs2HomeomorphSph2⟩, ⟨T, _, _, hds, hhm, hhp, hann, dm, dp, ⟨z', hz'.1.1, hzH'⟩, ⟨z, hz.1.1, hzH⟩⟩, hsing⟩

/-- **Instance with singular points**: for every `θ > 0` a surface with the hypotheses of `projective_isomorphism` and exactly two singular points, elliptic of cone angle `θ`. For `θ > 2π` it is not positive, in either convention. -/
theorem instance_elliptic {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      let A := Δ.suspStructure
      A.IsApexLink (BiSusp.north L) C ∧ A.IsApexLink (BiSusp.south L) C.antipode ∧ C.coneAngle = θ ∧ C.antipode.coneAngle = θ ∧ BiSusp.north L ≠ BiSusp.south L ∧
      A.sing = {BiSusp.north L, BiSusp.south L} ∧
      (IsSingularHSSurface (BiSusp L) A ∧ A.IsCausal ∧ Nonempty (BiSusp L ≃ₜ Sph2) ∧ A.ThierryRegular ∧ ∀ x ∈ A.sing, ∃ b, x ∈ A.singPiece (hypPiece b)) ∧
      (2 * Real.pi < θ → ¬ A.IsPositive ∧ ¬ A.IsPositiveGlue) := by
  obtain ⟨L, _, C, Δ, hpt, hang, -, -, -⟩ := exists_susp_elliptic_hypPart hθ
  haveI := C.nonempty
  have hP : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hpt
  refine ⟨L, inferInstance, C, Δ, Δ.isApexLink_north, Δ.isApexLink_south, hang, by rw [C.coneAngle_antipode, hang], fun h => ?_, BiSusp.poles_eq, hypotheses_of_timelike Δ hpt, fun h => ?_⟩
  · have := congrArg BiSusp.ht h
    exact Real.pi_pos.ne this
  · have hreg : ¬ C.IsRegular := fun h' => by
      rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hP, hang] at h'
      exact h.ne' h'
    rw [Δ.isPositive_iff, Δ.isPositiveGlue_iff, GammaLinkCircle.isPositive_iff_of_timelike hP hreg, GammaLinkCircle.isPositiveGlue_iff_of_timelike hP hreg, hang]
    exact ⟨not_lt.2 h.le, not_lt.2 h.le⟩

/-- **Instance with light-like points on the circles**: the suspension of every circle of type `.lightlike b false 2` has the hypotheses of `projectiveEnds_of_regular`; its two singular points are light-like, of non-trivial holonomy. -/
theorem instance_lightlike (Δ : C.DevData) {b : Bool} (hC : C.HasType (.lightlike b false 2)) :
    haveI := C.nonempty
    HyphypNonPositive.IsClosedCausalHSSurface Δ.suspStructure ∧ Δ.suspStructure.ThierryRegular ∧ (∀ x ∈ Δ.suspStructure.sing, x ∉ Δ.suspStructure.dsPart) ∧
      Δ.suspStructure.sing = {BiSusp.north L, BiSusp.south L} ∧
      LightlikeSides.Twisted Δ.suspStructure (BiSusp.north L) ∧ LightlikeSides.Twisted Δ.suspStructure (BiSusp.south L) := by
  haveI := C.nonempty
  obtain ⟨h1, -, h2, h3⟩ := Thierry.example_lightlike Δ hC
  obtain ⟨-, -, -, -, -, T, hT, H, hH, H', hH', Z, Z', a, a', hN, hS, -⟩ := HyphypNoTachyon.instance_lightlike Δ hC
  refine ⟨h1.surface, h1.situation, fun x hx hd => ?_, BiSusp.poles_eq, h2, h3⟩
  have hx' : x ∈ BiSusp.poles L := hx
  rw [BiSusp.poles_eq] at hx'
  rcases hx' with rfl | rfl
  · exact a.subset_photonPart hN (Or.inr hd)
  · exact a'.subset_photonPart hS (Or.inr hd)

end Instances

end GX.EndsProjective
