import GX.BBS.LeafModel
import GX.BBS.PPSO12
import GX.BBS.LinkTypeMoved
import GX.BBS.FlatCones
import GX.Spherical.TroyanovTwoPi

/-!
# The type of a sheet of codimension `2` of `ℝ^{1,n}`: it depends on no choice, it is determined by the point, and for `n = 2` it is the type of the line

Target `T-gx-sheet-type` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label). Source, by hand:
`lean-gx/campaign/T-gx-leaf-reduction/AUDIT-1.json`, « question », steps 1 to 4, for Chapter 4 of `lectures/particles`. 0 `sorry`, standard axioms
only. No row of a paper is claimed. « Sheet » is the « leaf » of `GX.Lorentz.LeafReduction` and `GX.BBS.LeafModel`; `n = 2 + m`.

## Main declarations

* **Step 1, two splittings** (`GX.Leaf`). `exists_isometry_of_splittings`: if `P = F(ℝ p × ℝᵐ) = F'(ℝ p' × ℝᵐ)`, a linear isometry `T` of
  `ℝ^{1,k}` keeps the future, `T p ∈ ℝ p'`, and `F(v, 0) − F'(T v, 0) ∈ P` for every `v`. It comes from an isometry of the ambient space which is
  the identity modulo `P` and carries the one Euclidean factor to the other (`exists_isometry_of_leaf_eq`): the identity or one
  reflection (`reflect`) if the form is not degenerate on `P`, a null rotation (`nullRot`) if it is.
* **Step 3, reflections** (`GX.Mirror`). `linkType_mirrorCircle`: the image of a `(Γ_p, ℓ(p))`-circle by a reflection of `ℝ^{1,2}` which fixes `p` has the
  same type; its lifted developing pair is `(E(−s), −D(−s), mirror f⁻¹)`. `exists_eq_move_refl`, `class_invariant`.
* **The type of a sheet.** `Reading P`: a frame `F` and a ray `p` with `P = F(ℝ p × ℝᵐ)`, so the choice of `W`, of the identification of `W^⊥` with
  `ℝ^{1,2}` and of `p`; `Reading.circle`, the circle read in `ℝ^{1,2}`. `Reading.linkType_eq_or_antipode`: two readings give `t` and `t`, or `t` and `t⁻`.
  **`sheetClass`**, the class `{t, t⁻}` (`GX.LinkType.antiClass`), and `sheetClass_eq`: it is the one of every reading; `antiClass_leafCircle_eq`, the
  same without readings. `sheetClass_line`: the sheet `F(ℝ p × ℝᵐ)` over a circle of type `t` has the type `{t, t⁻}`.
* **The models** (`SheetDev`, `SheetDev.model`): `ℂ × P` with the structure developed by `v + r u(θ)`, `u` a lift of the developing map of the
  circle; every circle has one (`nonempty_sheetDev`). The points of the sheet are all singular or all regular (`SheetDev.sing_eq`), singular when the
  holonomy is not `1`.
* **Rigidity.** `exists_isometry_of_germ`: an isomorphism between neighbourhoods of points of the sheets of two models, which carries sheet to sheet,
  comes from an isomorphism of the circles. Conversely `SheetDev.Iso.exists_model_iso`: isomorphic circles (`IsSheetIso`) give isomorphic models;
  `IsSheetIso.sheetClass_eq`: isomorphic circles have the same type; `exists_isIso_of_isSheetIso`.
* **The type at a point.** `HasSheetType m x c`: `x`, a singular point of a singular flat manifold of dimension `n + 1`, has a neighbourhood isomorphic to an
  open set of a model, `x` goes to the sheet, and the type of the circle is `c`. **`HasSheetType.unique`**: `c` is determined by `x`;
  `HasSheetType.eventually`: it is the same at the singular points near `x`.
* **`n = 2`**, `hasSheetType_iff_hasLineClass`: for `x` singular, `HasSheetType 0 x c` iff `x` is on a line of class `c`, the type of record (DEC-254), through the identification of the
  cone `e(𝔢(L))`, `κ = 0`, with the model along `ℝ p` (`exists_bridge`).
* **`HasSheetType.prod`**: if `x` is on a line of class `c` of a spacetime `N` of dimension `2 + 1`, each `(x, w) ∈ N × ℝᵐ` is on a sheet of type `c`.
* **Instances**, in every dimension: `string_hasSheetType_iff`, the string of angle `α ≠ 2π` has the type `{.timelike true α, .timelike false α}` and no other;
  `hasSheetType_line`, every circle of `ℝ^{1,2}` whose holonomy is not `1`.

## Hypothesis checklist

| target | here |
|---|---|
| « two splittings give circles which differ by a linear isometry of `ℝ^{1,2}` which keeps the future » | ✓ for `ℝ^{1,k}`, every `k`; time-like, space-like and degenerate `P` |
| « reflections included » | ✓ `Mirror.linkType_mirrorCircle` |
| « nor under `p → −p` » | ✓ `Reading.linkType_neg`: `t` becomes `t⁻` |
| « depends neither on `W`, nor on `p`, nor on the frame » | ✓ `sheetClass_eq`, `antiClass_leafCircle_eq`; the frame keeps the future, its determinant is free |
| « for `n = 2` it is the type of the line » | ✓ for the circle and for the point |
| « two sheets of the same type have isomorphic models when the circles are isomorphic » | ✓ `SheetDev.Iso.exists_model_iso`; the equality of the types is a consequence, not a hypothesis |
| « `t` is determined by `x` » | ✓ for `x` singular, see SCOPE (a) |

## SCOPE (disclosed)

* **(a)** `HasSheetType` asks that `x` is singular. A regular point has neighbourhoods isomorphic to those of the models of the trivial circles, which
  have two types (time-like of angle `2π`, and degree `2` with holonomy `1`, at a `p` not time-like): without this clause it would have two (by hand).
* **(b)** That sheets of one type are isomorphic is not stated: the class forgets the conjugacy class of the holonomy, and the rest of the
  complete invariants. Nor that a circle and its mirror image give isomorphic models for `m ≥ 1`, or for `m = 0`.
* **(c)** That every singular point of a flat manifold on a submanifold of codimension `2` has such a neighbourhood is not claimed: it is the definition.
* **(d)** A cone along a space-like subspace `W` of codimension `3` is not treated. Defined by the charts `(σ, r, w) ↦ w + r φ(σ)`, `φ` a chart of the
  link lifted to `W^⊥`, it is the product `N × ℝᵐ` of `flat_prod` by definition; a definition which does not choose `W^⊥` is not given.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BBS.FlatCones`.
-/

noncomputable section

open Set Filter Topology

namespace GX.Mirror

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The form of `ℝ^{1,2}`. -/
local notation "𝐐" => Causal.Flat.minkQ

open Causal.Flat (IsFutureTimelike)

/-- **A reflection which fixes `p`**: a linear isometry `R` of `ℝ^{1,2}` which keeps the time coordinate (so the future),
of determinant `−1`, with `R p = p`. -/
structure Refl (p : HS 2) where
  /-- the linear map -/
  R : 𝕄 ≃ₗ[ℝ] 𝕄
  isom : ∀ v, 𝐐 (R v) = 𝐐 v
  fst : ∀ v, (R v).1 = v.1
  det : LinearMap.det (R : 𝕄 →ₗ[ℝ] 𝕄) = -1
  fix : R p = p

/-- Every ray is fixed by a reflection. -/
theorem nonempty_refl (p : HS 2) : Nonempty (Refl p) := by
  obtain ⟨u, hu0, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 ∧ inner ℝ u (p : 𝕄).2 = 0 := by
    by_cases h : (p : 𝕄).2 = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by rw [h, inner_zero_right]⟩
    · refine ⟨!₂[-(p : 𝕄).2 1, (p : 𝕄).2 0], fun h0 => h ?_, ?_⟩
      · have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h0
        have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h0
        ext i; fin_cases i
        · simpa using h2
        · simpa using h1
      · simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  let S := (ℝ ∙ u)ᗮ.reflection
  refine ⟨⟨(LinearEquiv.refl ℝ ℝ).prodCongr S.toLinearEquiv, fun v => ?_, fun v => rfl, ?_, ?_⟩⟩
  · show -v.1 ^ 2 + ‖S v.2‖ ^ 2 = -v.1 ^ 2 + ‖v.2‖ ^ 2
    rw [S.norm_map]
  · have h := LinearMap.det_prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (S.toLinearEquiv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    rw [LinearMap.det_id, one_mul, det_reflection_orthogonal_singleton hu0] at h
    exact h
  · refine Prod.ext rfl ?_
    exact Submodule.reflection_mem_subspace_eq_self
      ((Submodule.mem_orthogonal_singleton_iff_inner_right).2 hu)

variable {p : HS 2} (ρ : Refl p)

namespace Refl

theorem ray : linRaySmul ρ.R p = p := by
  apply Subtype.ext
  rw [coe_linRaySmul, ρ.fix, norm_raySphere, inv_one, one_smul]

theorem minkB_apply (v w : 𝕄) : Causal.Flat.minkB (ρ.R v) (ρ.R w) = Causal.Flat.minkB v w :=
  Causal.Flat.minkB_map_of_minkQ (A := (ρ.R : 𝕄 →ₗ[ℝ] 𝕄)) ρ.isom v w

theorem isom_symm (v : 𝕄) : 𝐐 (ρ.R.symm v) = 𝐐 v := by
  rw [← ρ.isom, LinearEquiv.apply_symm_apply]

theorem fst_symm (v : 𝕄) : (ρ.R.symm v).1 = v.1 := by
  rw [← ρ.fst, LinearEquiv.apply_symm_apply]

/-- `A ↦ R A R⁻¹` on `Γ_p`. -/
def conj (A : GammaP p) : GammaP p :=
  ⟨⟨ρ.R * ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * ρ.R⁻¹, by
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · show 𝐐 (ρ.R (A.1.1 (ρ.R.symm v))) = _
      rw [ρ.isom, Causal.Flat.lorentz.minkQ_apply A.1.2, ρ.isom_symm]
    · have h := Causal.Flat.lorentz.isFutureCausal_apply A.1.2
        (v := ρ.R.symm v) ⟨by rw [ρ.fst_symm]; exact hv.1, by rw [ρ.isom_symm]; exact hv.2⟩
      exact ⟨by show 0 ≤ (ρ.R _).1; rw [ρ.fst]; exact h.1, by
        show 𝐐 (ρ.R _) ≤ 0; rw [ρ.isom]; exact h.2⟩
    · have := LinearMap.det_conj (A.1.1 : 𝕄 →ₗ[ℝ] 𝕄) ρ.R
      exact this.trans A.1.2.2.2⟩, by
    show ρ.R (A.1.1 (ρ.R.symm p)) = p
    rw [(LinearEquiv.symm_apply_eq ρ.R).2 ρ.fix.symm, show A.1.1 p = p from A.2, ρ.fix]⟩

/-- `R` on the directions at `p`. -/
def link : Link p ≃ₜ Link p := linkMoveL ρ.R ρ.ray

theorem coe_link (σ : Link p) : ((ρ.link σ : Link p) : TpHS p) =
    ‖tpMoveL ρ.R ρ.ray σ‖⁻¹ • tpMoveL ρ.R ρ.ray σ := rfl

/-- `R` carries the action of `A` to the action of `R A R⁻¹`. -/
theorem link_smul (A : GammaP p) (σ : Link p) : ρ.link (A • σ) = ρ.conj A • ρ.link σ := by
  have h : ∀ z : TpHS p, tpMoveL ρ.R ρ.ray (GammaP.tangent A z) =
      GammaP.tangent (ρ.conj A) (tpMoveL ρ.R ρ.ray z) := fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H w =>
      show tpMk p (ρ.R (A.1.1 w)) = tpMk p (ρ.R (A.1.1 (ρ.R.symm (ρ.R w))))
      rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [coe_link, gammaP_smul_def, gammaP_smul_def, coe_linRaySmul, coe_linRaySmul,
    coe_link, map_smul, map_smul, h,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero p A σ))),
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
      (raySphere_ne_zero σ))))]

theorem dsProj_tp (z : TpHS p) : dsProj p (tpMoveL ρ.R ρ.ray z) = ρ.R (dsProj p z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    show perpLin p (ρ.R w) = ρ.R (perpLin p w)
    rw [perpLin_apply, perpLin_apply, map_sub, map_smul, map_smul, ρ.fix]
    congr 2
    conv_lhs => rw [← ρ.fix]
    rw [ρ.minkB_apply]

theorem nullPairing_tp (z : TpHS p) : nullPairing p (tpMoveL ρ.R ρ.ray z) = nullPairing p z := by
  by_cases hQ : 𝐐 (p : 𝕄) = 0
  · induction z using Submodule.Quotient.induction_on with
    | H w =>
      show nullPairing p (tpMk p (ρ.R w)) = nullPairing p (tpMk p w)
      rw [nullPairing_mk _ hQ, nullPairing_mk _ hQ]
      conv_lhs => rw [← ρ.fix]
      rw [ρ.minkB_apply]
  · rw [nullPairing, dif_neg hQ]; simp

theorem pos (σ : Link p) : 0 < ‖tpMoveL ρ.R ρ.ray σ‖⁻¹ :=
  inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)))

theorem isFutureTimelike_smul {c : ℝ} (hc : 0 < c) (v : 𝕄) :
    IsFutureTimelike (c • ρ.R v) ↔ IsFutureTimelike v := by
  rw [HS.isFutureTimelike_smul_iff hc, IsFutureTimelike, IsFutureTimelike, ρ.isom, ρ.fst]

theorem nullPairing_link (σ : Link p) : ∃ c : ℝ, 0 < c ∧ nullPairing p (ρ.link σ : TpHS p) = c * nullPairing p σ :=
  ⟨_, ρ.pos σ, by rw [coe_link, map_smul, ρ.nullPairing_tp, smul_eq_mul]⟩

/-- `R` keeps `i⁺`. -/
theorem mem_iPlus (σ : Link p) : ρ.link σ ∈ iPlus p ↔ σ ∈ iPlus p := by
  obtain ⟨c, hc, e⟩ := ρ.nullPairing_link σ
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iPlus, hk, mem_empty_iff_false]
  · simp only [iPlus, hk, mem_empty_iff_false]
  · simp only [iPlus, hk]
    show IsFutureTimelike (dsProj p (ρ.link σ : TpHS p)) ↔ IsFutureTimelike (dsProj p σ)
    rw [coe_link, map_smul, ρ.dsProj_tp, ρ.isFutureTimelike_smul (ρ.pos σ)]
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    simp only [iPlus, hk, lightDomain_hypPlus_eq hp, mem_setOf_eq, e]
    exact ⟨fun h1 => neg_of_mul_neg_right h1 hc.le, fun h1 => mul_neg_of_pos_of_neg hc h1⟩
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    simp only [iPlus, hk, lightDomain_deSitter_eq hp.1, mem_setOf_eq, e]
    exact mul_nonneg_iff_of_pos_left hc

/-- `R` keeps `i⁻`. -/
theorem mem_iMinus (σ : Link p) : ρ.link σ ∈ iMinus p ↔ σ ∈ iMinus p := by
  obtain ⟨c, hc, e⟩ := ρ.nullPairing_link σ
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iMinus, hk, mem_empty_iff_false]
  · simp only [iMinus, hk, mem_empty_iff_false]
  · simp only [iMinus, hk]
    show IsFutureTimelike (-dsProj p (ρ.link σ : TpHS p)) ↔ IsFutureTimelike (-dsProj p σ)
    rw [coe_link, map_smul, ρ.dsProj_tp, ← smul_neg, ← map_neg, ρ.isFutureTimelike_smul (ρ.pos σ)]
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    simp only [iMinus, hk, lightDomain_deSitter_eq hp.1, mem_setOf_eq, e]
    exact mul_nonneg_iff_of_pos_left hc
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    simp only [iMinus, hk, lightDomain_hypMinus_eq hp, mem_setOf_eq, e]
    exact ⟨fun h1 => neg_of_mul_neg_right h1 hc.le, fun h1 => mul_neg_of_pos_of_neg hc h1⟩

/-- `R` keeps the tangent directions of a light-like `p`. -/
theorem mem_tangentDirs (σ : Link p) : ρ.link σ ∈ tangentDirs p ↔ σ ∈ tangentDirs p := by
  obtain ⟨c, hc, e⟩ := ρ.nullPairing_link σ
  simp only [tangentDirs, mem_setOf_eq, e, mul_eq_zero, hc.ne', false_or]

theorem minkQ_link (σ : Link p) : 0 < 𝐐 (dsProj p (ρ.link σ : TpHS p)) ↔ 0 < 𝐐 (dsProj p σ) := by
  rw [coe_link, map_smul, ρ.dsProj_tp, Causal.Flat.minkQ_smul, ρ.isom]
  exact mul_pos_iff_of_pos_left (pow_pos (ρ.pos σ) 2)

/-- The oriented identification `T_p ≃ ℂ` after the reflection. -/
def tangent (θ : TpHS p ≃ₗ[ℝ] ℂ) : TpHS p ≃ₗ[ℝ] ℂ := ((tpMoveL ρ.R ρ.ray).symm.trans θ).trans conjLE

theorem tangent_symm (θ : TpHS p ≃ₗ[ℝ] ℂ) (z : ℂ) :
    (ρ.tangent θ).symm z = tpMoveL ρ.R ρ.ray (θ.symm (starRingEnd ℂ z)) := by
  simp only [tangent, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm, conjLE_symm_apply]

/-- The identification after the reflection is oriented. -/
theorem isOrientedTangent {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ) :
    IsOrientedTangent p (ρ.tangent θ) := by
  intro w₁ w₂ h₁ h₂
  rw [tangent_symm, map_one] at h₁
  rw [tangent_symm, Complex.conj_I, map_neg, map_neg] at h₂
  have h₁' : tpMk p (ρ.R.symm w₁) = θ.symm 1 := (tpMoveL ρ.R ρ.ray).injective (by
    rw [tpMoveL_mk, LinearEquiv.apply_symm_apply]; exact h₁)
  have h₂' : tpMk p (-ρ.R.symm w₂) = θ.symm Complex.I := (tpMoveL ρ.R ρ.ray).injective (by
    rw [tpMoveL_mk, map_neg, LinearEquiv.apply_symm_apply,
      show tpMk p (-w₂) = -tpMk p w₂ from Submodule.Quotient.mk_neg _]
    exact neg_eq_iff_eq_neg.2 h₂)
  have h := hθ _ _ h₁' h₂'
  have h3 := vol3_map (ρ.R : 𝕄 →ₗ[ℝ] 𝕄) p (ρ.R.symm w₁) (ρ.R.symm w₂)
  rw [ρ.det] at h3
  have h4 : vol3 p w₁ w₂ = -1 * vol3 p (ρ.R.symm w₁) (ρ.R.symm w₂) := by
    rw [← h3]
    show _ = vol3 (ρ.R p) (ρ.R (ρ.R.symm w₁)) (ρ.R (ρ.R.symm w₂))
    rw [ρ.fix, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [vol3_neg_right] at h
  linarith

/-- In the two identifications `R` is `t ↦ −t`. -/
theorem linkCover_tangent (θ : TpHS p ≃ₗ[ℝ] ℂ) (t : ℝ) :
    linkCover p (ρ.tangent θ) t = ρ.link (linkCover p θ (-t)) := by
  apply Subtype.ext
  have hc : starRingEnd ℂ ((Circle.exp (Real.pi * t) : Circle) : ℂ) =
      ((Circle.exp (Real.pi * -t) : Circle) : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, mul_neg, Circle.exp_neg]
  have hne : θ.symm (Circle.exp (Real.pi * -t)) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _)
  rw [coe_link, coe_linkCover, coe_linkCover, tangent_symm, hc, map_smul,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 hne))]

end Refl

variable {L : Type*} [TopologicalSpace L]

/-- **The mirror image of a circle** by a reflection `R` which fixes `p`: its charts, followed by `R`. -/
def mirrorCircle (C : GammaLinkCircle L) (ρ : Refl C.pt) : GammaLinkCircle L where
  pt := C.pt
  atlas :=
    { atlas := (fun φ => φ.transHomeomorph ρ.link) '' C.atlas.atlas
      chartAt := fun x => (C.atlas.chartAt x).transHomeomorph ρ.link
      mem_chart_source := fun x => C.atlas.mem_chart_source x
      chart_mem_atlas := fun x => ⟨_, C.atlas.chart_mem_atlas x, rfl⟩ }
  hasGroupoid := by
    refine @HasGroupoid.mk (Link C.pt) _ L _ (_) _ ?_
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid
      (C.hasGroupoid.compatible hφ hφ') hx.1 hx.2
    refine ⟨ρ.conj g, hg.mono fun y hy => ?_⟩
    show ρ.link (φ' y) = ρ.conj g • ρ.link (φ y)
    rw [hy, ρ.link_smul]
  isCircle := C.isCircle

section

variable {C : GammaLinkCircle L} (ρ : Refl C.pt) {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L} {D : ℝ → ℝ}
  {f : GTilde}

/-- The lifted developing pair of the mirror image: `E(−s)`, `−D(−s)`, and the mirror of `f⁻¹`. -/
theorem isLiftedDev_mirror (h : C.IsLiftedDev θ E D f) :
    (mirrorCircle C ρ).IsLiftedDev (ρ.tangent θ) (E ∘ Neg.neg) (fun s => -D (-s)) (GTilde.mirror f⁻¹) := by
  obtain ⟨hE, hDc, hDm, hd, hDf⟩ := h
  refine ⟨hE.comp_neg, (hDc.comp continuous_neg).neg, fun a b hab => neg_lt_neg (hDm (neg_lt_neg hab)),
    fun s => ?_, fun s => ?_⟩
  · obtain ⟨A, hA⟩ := (hd.comp_reparam continuous_neg) s
    refine ⟨ρ.conj A, hA.mono fun s' hs' => ?_⟩
    show linkCover C.pt (ρ.tangent θ) (-D (-s')) = ρ.conj A • ρ.link _
    rw [ρ.linkCover_tangent, neg_neg, ← ρ.link_smul]
    exact congrArg ρ.link hs'
  · rw [GTilde.mirror_apply, neg_neg]
    have := hDf (-(s + 1))
    rw [show -(s + 1) + 1 = -s by ring] at this
    rw [this, GTilde.inv_apply_apply]

/-- **A reflection keeps the type read on a pair.** -/
theorem pairType_mirror {p : HS 2} (ρ : Refl p) {θ : TpHS p ≃ₗ[ℝ] ℂ} {D : ℝ → ℝ} {f : GTilde} {t : LinkType}
    (ht : PairType p θ D f t) : PairType p (ρ.tangent θ) (fun s => -D (-s)) (GTilde.mirror f⁻¹) t := by
  have himg : linkCover p (ρ.tangent θ) '' range (fun s => -D (-s)) =
      ρ.link '' (linkCover p θ '' range D) := by
    ext τ
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨-s, rfl⟩, rfl⟩, by rw [ρ.linkCover_tangent, neg_neg]⟩
    · rintro ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨-s, rfl⟩, by rw [ρ.linkCover_tangent, neg_neg, neg_neg]⟩
  have hset : ∀ S : Set (Link p), (∀ σ, ρ.link σ ∈ S ↔ σ ∈ S) → ρ.link '' S = S := by
    intro S H
    ext τ
    refine ⟨?_, fun hτ => ⟨ρ.link.symm τ, (H _).1 (by simpa using hτ), by simp⟩⟩
    rintro ⟨σ, hσ, rfl⟩
    exact (H σ).2 hσ
  have hP := ρ.mem_iPlus
  have hM := ρ.mem_iMinus
  have hMT : ∀ σ, ρ.link σ ∈ iMinus p \ tangentDirs p ↔ σ ∈ iMinus p \ tangentDirs p :=
    fun σ => by simp only [Set.mem_sdiff, hM, ρ.mem_tangentDirs]
  have hPT : ∀ σ, ρ.link σ ∈ iPlus p \ tangentDirs p ↔ σ ∈ iPlus p \ tangentDirs p :=
    fun σ => by simp only [Set.mem_sdiff, hP, ρ.mem_tangentDirs]
  have hfix : (∃ x, f x = x) → ∃ x, GTilde.mirror f⁻¹ x = x := fun ⟨x, hx⟩ => ⟨-x, GTilde.mirror_fixed hx⟩
  have hhyp := GTilde.isHyperbolic_mirror_inv_iff f
  have hpar := GTilde.isParabolic_mirror_inv_iff f
  rcases t with ⟨b, a⟩ | _ | _ | _ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _, k⟩ | ⟨b, _ | _, k⟩ | k <;>
    dsimp only [PairType] at ht ⊢
  · exact ⟨ht.1, by rw [GTilde.angle_mirror_inv]; exact ht.2⟩
  · exact ⟨ht.1, hhyp.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hP⟩
  · exact ⟨ht.1, hhyp.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hM⟩
  · refine ⟨ht.1, hhyp.2 ht.2.1, hfix ht.2.2.1, ?_⟩
    rw [himg]
    rintro _ ⟨σ, hσ, rfl⟩
    exact (ρ.minkQ_link σ).2 (ht.2.2.2 hσ)
  · exact ⟨ht.1, hpar.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hM⟩
  · exact ⟨ht.1, hpar.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hP⟩
  · exact ⟨ht.1, hpar.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hPT⟩
  · exact ⟨ht.1, hpar.2 ht.2.1, hfix ht.2.2.1, by rw [himg, ht.2.2.2]; exact hset _ hMT⟩
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    refine ⟨h1, hk, _, hg', (GTilde.isHyperbolic_mirror_inv_iff g).2 hgh, hf', fun s hs' => ?_⟩
    rw [ρ.linkCover_tangent, neg_neg, hP] at hs'
    rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff]
    have := (GTilde.strictMono g⁻¹).monotone (hs _ hs')
    rwa [GTilde.inv_apply_apply] at this
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    refine ⟨h1, hk, _, hg', (GTilde.isHyperbolic_mirror_inv_iff g).2 hgh, hf', fun s hs' => ?_⟩
    rw [ρ.linkCover_tangent, neg_neg, hP] at hs'
    rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff]
    have := (GTilde.strictMono g⁻¹).monotone (hs _ hs')
    rwa [GTilde.inv_apply_apply] at this
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    exact ⟨h1, hk, _, hg', (GTilde.isParabolic_mirror_inv_iff g).2 hgh, hf', GTilde.mirror_inv_apply_le hs⟩
  · obtain ⟨h1, hk, g, hg, hgh, hfg, hs⟩ := ht
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    exact ⟨h1, hk, _, hg', (GTilde.isParabolic_mirror_inv_iff g).2 hgh, hf', GTilde.le_mirror_inv_apply hs⟩
  · obtain ⟨a, b, rfl⟩ := ht
    exact ⟨a, b, GTilde.mirror_inv_delta_zpow k⟩

/-- **A reflection keeps the type of a circle.** -/
theorem linkType_mirrorCircle (C : GammaLinkCircle L) (ρ : Refl C.pt) : (mirrorCircle C ρ).linkType = C.linkType := by
  obtain ⟨θ, hθ, E, D, f, h, hp⟩ := C.hasType_linkType
  exact GammaLinkCircle.hasType_iff.1
    ⟨ρ.tangent θ, ρ.isOrientedTangent hθ, _, _, _, isLiftedDev_mirror ρ h, pairType_mirror ρ hp⟩

end

/-- **An isometry `T` of `ℝ^{1,2}` which keeps the future, of determinant `−1`**, is a reflection which fixes `p` followed by
an element of `SO₀(1,2)`. -/
theorem exists_eq_move_refl (ρ : Refl p) {T : 𝕄 ≃ₗ[ℝ] 𝕄} (hQ : ∀ v, 𝐐 (T v) = 𝐐 v)
    (hF : ∀ v, Causal.Flat.IsFutureCausal v → Causal.Flat.IsFutureCausal (T v))
    (hd : LinearMap.det (T : 𝕄 →ₗ[ℝ] 𝕄) = -1) : ∃ B : Causal.Flat.lorentz 2, ∀ v, T v = B.1 (ρ.R v) := by
  refine ⟨⟨ρ.R.symm.trans T, fun v => ?_, fun v hv => ?_, ?_⟩, fun v => ?_⟩
  · show 𝐐 (T (ρ.R.symm v)) = _
    rw [hQ, ρ.isom_symm]
  · exact hF (ρ.R.symm v) ⟨(ρ.fst_symm v).symm ▸ hv.1, (ρ.isom_symm v).trans_le hv.2⟩
  · have h1 : LinearMap.det ((ρ.R.symm.trans T : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄) * LinearMap.det (ρ.R : 𝕄 →ₗ[ℝ] 𝕄) =
        LinearMap.det (T : 𝕄 →ₗ[ℝ] 𝕄) := by
      rw [← LinearMap.det_comp]
      congr 1
      refine LinearMap.ext fun v => ?_
      show T (ρ.R.symm (ρ.R v)) = T v
      rw [LinearEquiv.symm_apply_apply]
    rw [ρ.det, hd] at h1
    linarith
  · show _ = T (ρ.R.symm (ρ.R v))
    rw [LinearEquiv.symm_apply_apply]

/-- **The type does not see the isometries of `ℝ^{1,2}` which keep the future, nor which end of the line is `p`**: the
class `{t, t⁻}` and the line type are the same for the image of `C` by an element of `SO₀(1,2)`, by a reflection followed by
such an element, and for the antipodal circles. -/
theorem class_invariant (C : GammaLinkCircle L) (ρ : Refl C.pt) (B : Causal.Flat.lorentz 2) :
    (C.moveBy B).linkType = C.linkType ∧ ((mirrorCircle C ρ).moveBy B).linkType = C.linkType ∧
      C.antipode.linkType = C.linkType.antipode ∧ C.antipode.linkType.toLine = C.linkType.toLine :=
  ⟨C.linkType_moveBy B, by rw [GammaLinkCircle.linkType_moveBy, linkType_mirrorCircle], C.linkType_antipode,
    C.linkType_antipode_toLine⟩

end GX.Mirror


namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

variable {m : ℕ} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- Polar coordinates: for a continuous `w : ℝ → V ∖ {0}` whose direction `d` is a local homeomorphism to the unit sphere,
`(r, θ) ↦ r w(θ)`, `r > 0`, is a local homeomorphism. -/
theorem isLocalHomeomorph_polar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : ℝ → V}
    (hw : Continuous w) (h0 : ∀ θ, w θ ≠ 0) {d : ℝ → Metric.sphere (0 : V) 1} (hd : IsLocalHomeomorph d)
    (hdw : ∀ θ, (d θ : V) = ‖w θ‖⁻¹ • w θ) :
    IsLocalHomeomorph fun y : Ioi (0 : ℝ) × ℝ => (y.1 : ℝ) • w y.2 := by
  have hp : ∀ θ, 0 < ‖w θ‖ := fun θ => norm_pos_iff.2 (h0 θ)
  let e : (Ioi (0 : ℝ) × ℝ) ≃ₜ ℝ × Ioi (0 : ℝ) :=
    { toFun := fun y => (y.2, ⟨y.1 * ‖w y.2‖, mul_pos y.1.2 (hp _)⟩)
      invFun := fun y => (⟨y.2 * ‖w y.1‖⁻¹, mul_pos y.2.2 (inv_pos.2 (hp _))⟩, y.1)
      left_inv := fun y => by
        refine Prod.ext (Subtype.ext ?_) rfl
        show (y.1 : ℝ) * _ * _ = _
        rw [mul_assoc, mul_inv_cancel₀ (hp _).ne', mul_one]
      right_inv := fun y => by
        refine Prod.ext rfl (Subtype.ext ?_)
        show (y.2 : ℝ) * _ * _ = _
        rw [mul_assoc, inv_mul_cancel₀ (hp _).ne', mul_one]
      continuous_toFun := by
        refine continuous_snd.prodMk (Continuous.subtype_mk ?_ _)
        exact (continuous_subtype_val.comp continuous_fst).mul (hw.norm.comp continuous_snd)
      continuous_invFun := by
        refine (Continuous.subtype_mk ?_ _).prodMk continuous_fst
        exact (continuous_subtype_val.comp continuous_snd).mul ((hw.norm.comp continuous_fst).inv₀ fun y => (hp _).ne') }
  have h1 : IsLocalHomeomorph (Prod.map d (id : Ioi (0 : ℝ) → Ioi (0 : ℝ))) :=
    (isLocalHomeomorph_prodMap_id_iff (E := Ioi (0 : ℝ))).2 hd
  have h2 : IsLocalHomeomorph fun x : Metric.sphere (0 : V) 1 × Ioi (0 : ℝ) => (x.2 : ℝ) • (x.1 : V) :=
    (isOpen_compl_singleton (x := (0 : V))).isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
      (homeomorphUnitSphereProd V).symm.isLocalHomeomorph
  have h4 : (fun y : Ioi (0 : ℝ) × ℝ => (y.1 : ℝ) • w y.2) =
      (fun x : Metric.sphere (0 : V) 1 × Ioi (0 : ℝ) => (x.2 : ℝ) • (x.1 : V)) ∘ Prod.map d id ∘ e := funext fun y => by
    show _ = ((y.1 : ℝ) * ‖w y.2‖) • (d y.2 : V)
    rw [hdw, smul_smul, mul_assoc, mul_inv_cancel₀ (hp _).ne', mul_one]
  rw [h4]
  exact h2.comp (h1.comp e.isLocalHomeomorph)

/-- If `(r, θ) ↦ r q(w(θ))` is a local homeomorphism to `Q`, `q : V → Q` linear, onto, of kernel `P`, then `(r, θ, v) ↦ v + r w(θ)`, `v ∈ P`, is one to `V`. -/
theorem isLocalHomeomorph_add_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] (P : Submodule ℝ V) (q : V →ₗ[ℝ] Q)
    (hq : Function.Surjective q) (hker : ∀ v, q v = 0 ↔ v ∈ P) {w : ℝ → V} (hw : Continuous w)
    (h : IsLocalHomeomorph fun y : Ioi (0 : ℝ) × ℝ => (y.1 : ℝ) • q (w y.2)) :
    IsLocalHomeomorph fun y : Ioi (0 : ℝ) × ℝ × P => (y.2.2 : V) + (y.1 : ℝ) • w y.2.1 := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have hsc : Continuous s := LinearMap.continuous_of_finiteDimensional s
  have hqc : Continuous q := LinearMap.continuous_of_finiteDimensional q
  have hqs : ∀ z, q (s z) = z := fun z => LinearMap.congr_fun hs z
  have hmem : ∀ v, v - s (q v) ∈ P := fun v => by
    have h : q (v - s (q v)) = 0 := by rw [map_sub, hqs, sub_self]
    exact (hker _).1 h
  have h0 : ∀ v : P, q (v : V) = 0 := fun v => (hker _).2 v.2
  let σ : (Q × P) ≃ₜ V :=
    { toFun := fun x => s x.1 + x.2
      invFun := fun v => (q v, ⟨v - s (q v), hmem v⟩)
      left_inv := fun x => by
        have h : q (s x.1 + x.2) = x.1 := by rw [map_add, hqs, h0, add_zero]
        refine Prod.ext h (Subtype.ext ?_)
        show s x.1 + x.2 - s (q (s x.1 + x.2)) = x.2
        rw [h, add_sub_cancel_left]
      right_inv := fun v => by show s (q v) + (v - s (q v)) = v; abel
      continuous_toFun := (hsc.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := hqc.prodMk ((continuous_id.sub (hsc.comp hqc)).subtype_mk _) }
  let c : ℝ → P := fun θ => ⟨w θ - s (q (w θ)), hmem _⟩
  have hcc : Continuous c := (hw.sub (hsc.comp (hqc.comp hw))).subtype_mk _
  let Θ : (Ioi (0 : ℝ) × ℝ × P) ≃ₜ (Ioi (0 : ℝ) × ℝ) × P :=
    { toFun := fun y => ((y.1, y.2.1), y.2.2 + (y.1 : ℝ) • c y.2.1)
      invFun := fun y => (y.1.1, y.1.2, y.2 - (y.1.1 : ℝ) • c y.1.2)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 := (isLocalHomeomorph_prodMap_id_iff (E := P)).2 h
  have h2 : (fun y : Ioi (0 : ℝ) × ℝ × P => (y.2.2 : V) + (y.1 : ℝ) • w y.2.1) = σ ∘
      Prod.map (fun y : Ioi (0 : ℝ) × ℝ => (y.1 : ℝ) • q (w y.2)) (id : P → P) ∘ Θ := funext fun y => by
    show (y.2.2 : V) + (y.1 : ℝ) • w y.2.1 = s ((y.1 : ℝ) • q (w y.2.1)) +
      ((y.2.2 : V) + (y.1 : ℝ) • (w y.2.1 - s (q (w y.2.1))))
    rw [map_smul, smul_sub]
    abel
  rw [h2]
  exact σ.isLocalHomeomorph.comp (h1.comp Θ.isLocalHomeomorph)

/-- **The developing map of a line over any circle**: `(r, θ, v) ↦ v + r w(θ)`, `v ∈ ℝ p`, `w` the lift of the developing
data, is a local homeomorphism. -/
theorem isLocalHomeomorph_leafDev_vlift (Δ : C.DevData) :
    IsLocalHomeomorph (leafDev (ℝ ∙ (C.pt : 𝕄 2)) Δ.vlift) := by
  have hq : Continuous (tpMk C.pt) := continuous_quot_mk
  have hd : ∀ θ, ((Δ.d θ : Link C.pt) : TpHS C.pt) = ‖tpMk C.pt (Δ.vlift θ)‖⁻¹ • tpMk C.pt (Δ.vlift θ) := fun θ => by
    rw [← Δ.dirOf_vlift, coe_dirOf _ (Δ.tpMk_vlift_ne _)]
  have h := isLocalHomeomorph_polar (V := TpHS C.pt) (w := fun θ => tpMk C.pt (Δ.vlift θ)) (d := Δ.d)
    (hq.comp Δ.continuous_vlift) Δ.tpMk_vlift_ne Δ.isLocalHomeomorph_d hd
  let q : 𝕄 2 →ₗ[ℝ] TpHS C.pt := (ℝ ∙ (C.pt : 𝕄 2)).mkQ
  exact isLocalHomeomorph_add_smul (ℝ ∙ (C.pt : 𝕄 2)) q (Submodule.mkQ_surjective _)
    (fun v => Submodule.Quotient.mk_eq_zero _) Δ.continuous_vlift h

/-- **Every circle gives a model along the sheet.** Let `C` be a `(Γ_p, ℓ(p))`-circle with developing data `Δ`, `F` a frame
and `P = F(ℝ p × ℝᵐ)`. The section `u(θ) = F(w(θ), 0)`, `w` the lift of the developing data, satisfies all the hypotheses of
`leaf_model`, with the extension of the holonomy of `C`. So every structure on a circle with values in the directions at a
subspace of codimension `2` (`isGXAtlas_leaf_iff`) is the link of a model along this subspace, and this model is the one
of the line times `ℝᵐ`. -/
theorem exists_leafDev_of_circle (F : Frame 2 m) (Δ : C.DevData) :
    ∃ A : fixer (F.leaf (ℝ ∙ (C.pt : 𝕄 2))), Continuous (fun θ => F (Δ.vlift θ, 0)) ∧
      (∀ θ, F (Δ.vlift (θ + 1), 0) = A.1.1 (F (Δ.vlift θ, 0))) ∧
      IsLocalHomeomorph (leafDev (F.leaf (ℝ ∙ (C.pt : 𝕄 2))) fun θ => F (Δ.vlift θ, 0)) ∧
      F.fstPart (fun θ => F (Δ.vlift θ, 0)) = Δ.vlift ∧
      ∀ v w, A.1.1 (F (v, w)) = F (Δ.hol.1.1 v, w) := by
  have hR : Δ.hol.1 ∈ fixer (ℝ ∙ (C.pt : 𝕄 2)) := by rw [fixer_span]; exact Δ.hol.2
  have hc : Continuous (fun θ => F (Δ.vlift θ, 0)) :=
    F.homeo.continuous.comp (Δ.continuous_vlift.prodMk continuous_const)
  have hu : ∀ θ, F (Δ.vlift (θ + 1), 0) = (F.fixerEquiv _ ⟨Δ.hol.1, hR⟩).1.1 (F (Δ.vlift θ, 0)) := fun θ => by
    rw [F.fixerEquiv_apply, Δ.vlift_add_one]
  have h0 : F.fstPart (fun θ => F (Δ.vlift θ, 0)) = Δ.vlift := funext fun θ =>
    congrArg Prod.fst (F.homeo.symm_apply_apply (Δ.vlift θ, (0 : 𝔼 m)))
  exact ⟨_, hc, hu, (leaf_model F _ hc _ hu).2.2.1.2 (by rw [h0]; exact isLocalHomeomorph_leafDev_vlift Δ), h0,
    fun v w => F.fixerEquiv_apply _ ⟨Δ.hol.1, hR⟩ v w⟩

end GX.Leaf

/-! ## Two splittings of one sheet -/

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- The form of `ℝ^{1,d}`. -/
local notation "𝐐" => Causal.Flat.minkQ

/-- Its polar form. -/
local notation "𝐁" => Causal.Flat.minkB

open Causal.Flat (minkOrth lorentz IsFutureCausal IsFutureTimelike timeUnit)

section Splittings

variable {d k m : ℕ}

/-- A linear isometry of `ℝ^{1,d}` which carries one future time-like vector to a future time-like vector keeps the
future cone. -/
theorem isFutureCausal_of_one {G : 𝕄 d ≃ₗ[ℝ] 𝕄 d} (hG : ∀ v, 𝐐 (G v) = 𝐐 v) {x : 𝕄 d} (hx : IsFutureTimelike x)
    (hGx : IsFutureTimelike (G x)) {v : 𝕄 d} (hv : IsFutureCausal v) : IsFutureCausal (G v) := by
  have hQ : 𝐐 (G v) ≤ 0 := by rw [hG]; exact hv.2
  refine ⟨le_of_not_gt fun h => ?_, hQ⟩
  have h1 : IsFutureCausal (-(G v)) := ⟨by simp; linarith, by simpa using hQ⟩
  have h0 : -(G v) ≠ 0 := fun h' => by
    have := congrArg Prod.fst h'; simp at this; linarith
  have h2 := Causal.Flat.minkB_neg_of_future h1 h0 hGx
  have h3 : 𝐁 (G v) (G x) = 𝐁 v x :=
    Causal.Flat.minkB_map_of_minkQ (A := (G : 𝕄 d →ₗ[ℝ] 𝕄 d)) hG v x
  have h4 := Causal.Flat.minkB_nonpos_of_isFutureCausal hv ⟨hx.1.le, hx.2.le⟩
  rw [Causal.Flat.minkB_neg_left, h3] at h2
  linarith

/-- **The reflection** in the hyperplane orthogonal to `u`, `𝐐 u ≠ 0`. -/
def reflect (u : 𝕄 d) (hu : 𝐐 u ≠ 0) : 𝕄 d ≃ₗ[ℝ] 𝕄 d :=
  LinearEquiv.ofInvolutive
    { toFun := fun v => v - (2 * 𝐁 v u / 𝐐 u) • u
      map_add' := fun v w => by
        rw [Causal.Flat.minkB_add_left, mul_add, add_div, add_smul]; abel
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        rw [Causal.Flat.minkB_smul_left, smul_sub, smul_smul]
        congr 2; ring } fun v => by
      show v - (2 * 𝐁 v u / 𝐐 u) • u - (2 * 𝐁 (v - (2 * 𝐁 v u / 𝐐 u) • u) u / 𝐐 u) • u = v
      rw [Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, sub_sub, ← add_smul]
      have h : 2 * 𝐁 v u / 𝐐 u + 2 * (𝐁 v u - 2 * 𝐁 v u / 𝐐 u * 𝐐 u) / 𝐐 u = 0 := by field_simp; ring
      rw [h, zero_smul, sub_zero]

theorem reflect_apply (u : 𝕄 d) (hu : 𝐐 u ≠ 0) (v : 𝕄 d) : reflect u hu v = v - (2 * 𝐁 v u / 𝐐 u) • u := rfl

theorem minkQ_sub_smul (v u : 𝕄 d) (c : ℝ) : 𝐐 (v - c • u) = 𝐐 v - 2 * c * 𝐁 v u + c ^ 2 * 𝐐 u := by
  rw [sub_eq_add_neg, ← neg_smul, Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul]
  ring

/-- The reflection is an isometry. -/
theorem minkQ_reflect (u : 𝕄 d) (hu : 𝐐 u ≠ 0) (v : 𝕄 d) : 𝐐 (reflect u hu v) = 𝐐 v := by
  rw [reflect_apply, minkQ_sub_smul]
  field_simp
  ring

/-- The reflection in `q − q'` exchanges `q` and `q'`, of the same square. -/
theorem reflect_sub_apply {q q' : 𝕄 d} (hq : 𝐐 q = 𝐐 q') (hu : 𝐐 (q - q') ≠ 0) : reflect (q - q') hu q = q' := by
  have h1 : 𝐐 (q - q') = 2 * 𝐁 q (q - q') := by
    have e := minkQ_sub_smul q q' 1
    rw [one_smul] at e
    have e2 : 𝐁 q (q - q') = 𝐐 q - 𝐁 q q' := by
      rw [Causal.Flat.minkB_comm q, Causal.Flat.minkB_sub_left, ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm q']
    rw [e, e2, ← hq]; ring
  rw [reflect_apply, ← h1, div_self hu, one_smul, sub_sub_cancel]

/-- **The null rotation** of `ℝ^{1,d}` given by `N` light-like and `a` orthogonal to `N`:
`v ↦ v + B(a,v) N − B(N,v) a − ½ q(a) B(N,v) N`. -/
def nullRot (N a : 𝕄 d) (hN : 𝐐 N = 0) (ha : 𝐁 a N = 0) : 𝕄 d ≃ₗ[ℝ] 𝕄 d :=
  have add : ∀ a v w : 𝕄 d, v + w + (𝐁 a (v + w) - 𝐐 a / 2 * 𝐁 N (v + w)) • N - 𝐁 N (v + w) • a =
      (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) + (w + (𝐁 a w - 𝐐 a / 2 * 𝐁 N w) • N - 𝐁 N w • a) := by
    intro a v w
    rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_add_right]; module
  have smul : ∀ (a : 𝕄 d) (c : ℝ) (v : 𝕄 d), c • v + (𝐁 a (c • v) - 𝐐 a / 2 * 𝐁 N (c • v)) • N - 𝐁 N (c • v) • a =
      c • (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) := by
    intro a c v
    rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right]; module
  have inv : ∀ a : 𝕄 d, 𝐁 a N = 0 → ∀ v : 𝕄 d,
      (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) + (𝐁 (-a) (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) -
        𝐐 (-a) / 2 * 𝐁 N (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a)) • N -
        𝐁 N (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) • (-a) = v := by
    intro a ha v
    have h1 : 𝐁 N (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) = 𝐁 N v := by
      rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
        Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hN, Causal.Flat.minkB_comm N a, ha]; ring
    have h2 : 𝐁 (-a) (v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a) = -𝐁 a v + 𝐁 N v * 𝐐 a := by
      rw [Causal.Flat.minkB_neg_left, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_add_right,
        Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, ha]; ring
    rw [h1, h2, Causal.Flat.minkQ_neg]
    module
  { toFun := fun v => v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a
    invFun := fun v => v + (𝐁 (-a) v - 𝐐 (-a) / 2 * 𝐁 N v) • N - 𝐁 N v • (-a)
    map_add' := add a
    map_smul' := smul a
    left_inv := inv a ha
    right_inv := fun v => by
      have h := inv (-a) (by rw [Causal.Flat.minkB_neg_left, ha, neg_zero]) v
      rwa [neg_neg] at h }

theorem nullRot_apply {N a : 𝕄 d} (hN : 𝐐 N = 0) (ha : 𝐁 a N = 0) (v : 𝕄 d) :
    nullRot N a hN ha v = v + (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a := rfl

theorem minkB_nullRot {N a : 𝕄 d} (hN : 𝐐 N = 0) (ha : 𝐁 a N = 0) (v : 𝕄 d) :
    𝐁 N (nullRot N a hN ha v) = 𝐁 N v := by
  rw [nullRot_apply, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
    Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hN, Causal.Flat.minkB_comm N a, ha]
  ring

/-- The null rotation is an isometry. -/
theorem minkQ_nullRot {N a : 𝕄 d} (hN : 𝐐 N = 0) (ha : 𝐁 a N = 0) (v : 𝕄 d) :
    𝐐 (nullRot N a hN ha v) = 𝐐 v := by
  rw [nullRot_apply, minkQ_sub_smul, Causal.Flat.minkQ_add, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, Causal.Flat.minkQ_smul, hN, Causal.Flat.minkB_comm N a, ha,
    Causal.Flat.minkB_comm v a, Causal.Flat.minkB_comm v N]
  ring

/-- **Two frames with the same Euclidean factor** differ by an isometry of `ℝ^{1,k}` which keeps the future. -/
theorem Frame.exists_isometry_of_euc_eq (F F' : Frame k m) (h : F.euc = F'.euc) :
    ∃ T : 𝕄 k ≃ₗ[ℝ] 𝕄 k, (∀ v, 𝐐 (T v) = 𝐐 v) ∧ (∀ v, IsFutureCausal v → IsFutureCausal (T v)) ∧
      ∀ v, F (v, 0) = F' (T v, 0) := by
  let T : 𝕄 k →ₗ[ℝ] 𝕄 k := LinearMap.fst ℝ _ _ ∘ₗ
    ((F.toEquiv.trans F'.toEquiv.symm : (𝕄 k × 𝔼 m) ≃ₗ[ℝ] 𝕄 k × 𝔼 m) :
      (𝕄 k × 𝔼 m) →ₗ[ℝ] 𝕄 k × 𝔼 m) ∘ₗ LinearMap.inl ℝ _ _
  have hT : ∀ v, F (v, 0) = F' (T v, 0) := fun v => by
    have h1 : F (v, 0) ∈ F'.mink := by
      rw [← F'.minkOrth_euc, ← h, F.minkOrth_euc]; exact F.apply_mem_mink.2 rfl
    obtain ⟨⟨a, b⟩, hab⟩ := F'.exists_apply_eq (F (v, 0))
    have hb : b = 0 := F'.apply_mem_mink.1 (by rw [hab]; exact h1)
    have hTv : T v = a := by
      show (F'.toEquiv.symm (F (v, 0))).1 = a
      rw [← hab, LinearEquiv.symm_apply_apply]
    rw [hTv, ← hab, hb]
  have hinj : Function.Injective T := fun v w hvw => by
    have h1 : F (v, 0) = F (w, 0) := by rw [hT, hT, hvw]
    exact congrArg Prod.fst (F.toEquiv.injective h1)
  have hQ : ∀ v, 𝐐 (T v) = 𝐐 v := fun v => by
    have h1 := congrArg 𝐐 (hT v)
    rw [F.minkQ_apply, F'.minkQ_apply] at h1
    simpa using h1.symm
  refine ⟨LinearEquiv.ofInjectiveEndo T hinj, hQ, fun v hv => ?_, hT⟩
  have h1 := F.future' v hv
  rw [show F.toEquiv (v, 0) = F' (T v, 0) from hT v, F'.isFutureCausal_apply_iff] at h1
  exact ⟨h1.1, by show 𝐐 (T v) ≤ 0; rw [hQ]; exact hv.2⟩

/-- A frame followed by a linear isometry which keeps the future, of determinant `1` or `−1`. -/
def Frame.followed (F : Frame k m) (G : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m)) (hQ : ∀ v, 𝐐 (G v) = 𝐐 v)
    (hG : ∀ v, IsFutureCausal v → IsFutureCausal (G v)) : Frame k m where
  toEquiv := F.toEquiv.trans G
  minkQ_apply' x := (hQ _).trans (F.minkQ_apply x)
  future' v hv := hG _ (F.future' v hv)

/-- The vectors of a leaf over a line `ℝ p` are the `F(c p, w)`. -/
theorem Frame.mem_leaf_line {F : Frame k m} {p : 𝕄 k} {v : 𝕄 (k + m)} :
    v ∈ F.leaf (ℝ ∙ p) ↔ ∃ (c : ℝ) (w : 𝔼 m), v = F (c • p, w) := by
  constructor
  · intro hv
    obtain ⟨⟨a, b⟩, rfl⟩ := F.exists_apply_eq v
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F.apply_mem_leaf.1 hv)
    have hc : c • p = a := hc
    exact ⟨c, b, by rw [hc]⟩
  · rintro ⟨c, w, rfl⟩
    exact F.apply_mem_leaf.2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem Frame.smul_fst (F : Frame k m) (c : ℝ) (v : 𝕄 k) : F (c • v, 0) = c • F (v, 0) := by
  have := map_smul F.toEquiv c (v, (0 : 𝔼 m))
  rw [Prod.smul_mk, smul_zero] at this
  exact this

/-- If `G` sends each `F(0, w)` into the Euclidean factor of `F'`, it carries the Euclidean factor of `F` onto it. -/
theorem euc_followed_eq (F F' : Frame k m) {G : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m)} (hQ : ∀ v, 𝐐 (G v) = 𝐐 v)
    (hG : ∀ v, IsFutureCausal v → IsFutureCausal (G v)) (h : ∀ w, G (F (0, w)) ∈ F'.euc) :
    (F.followed G hQ hG).euc = F'.euc := by
  refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ?_) ?_
  · obtain ⟨⟨a, b⟩, rfl⟩ := (F.followed G hQ hG).exists_apply_eq v
    have ha : a = 0 := (F.followed G hQ hG).apply_mem_euc.1 hv
    subst ha
    exact h b
  · rw [Frame.euc, Frame.euc, Frame.finrank_leaf, Frame.finrank_leaf]

/-- **Two splittings of one sheet differ by an isometry of the ambient space which is the identity modulo the sheet**:
let `P = F(ℝ p × ℝᵐ) = F'(ℝ p' × ℝᵐ)`. There is a linear isometry `G` of `ℝ^{1,k+m}` which keeps the future, with
`G v − v ∈ P` for every `v`, and which carries `F(0 × ℝᵐ)` onto `F'(0 × ℝᵐ)`. -/
theorem exists_isometry_of_leaf_eq (F F' : Frame k m) {p p' : 𝕄 k} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (h : F.leaf (ℝ ∙ p) = F'.leaf (ℝ ∙ p')) :
    ∃ (G : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m)) (hQ : ∀ v, 𝐐 (G v) = 𝐐 v)
      (hG : ∀ v, IsFutureCausal v → IsFutureCausal (G v)), (∀ v, G v - v ∈ F.leaf (ℝ ∙ p)) ∧
        (F.followed G hQ hG).euc = F'.euc := by
  set P := F.leaf (ℝ ∙ p) with hPdef
  have hm : F (p, 0) ∈ P := F.apply_mem_leaf.2 (Submodule.mem_span_singleton_self _)
  have hm' : F' (p', 0) ∈ P := by rw [h]; exact F'.apply_mem_leaf.2 (Submodule.mem_span_singleton_self _)
  have hw : ∀ w, F (0, w) ∈ P := fun w => F.apply_mem_leaf.2 (Submodule.zero_mem _)
  have hw' : ∀ w, F' (0, w) ∈ P := fun w => by rw [h]; exact F'.apply_mem_leaf.2 (Submodule.zero_mem _)
  have hq0 : F (p, 0) ≠ 0 := fun h0 => hp (congrArg Prod.fst (F.toEquiv.map_eq_zero_iff.1 h0))
  have hq0' : F' (p', 0) ≠ 0 := fun h0 => hp' (congrArg Prod.fst (F'.toEquiv.map_eq_zero_iff.1 h0))
  have hQp : ∀ (F : Frame k m) v, 𝐐 (F (v, 0)) = 𝐐 v := fun F v => by rw [F.minkQ_apply]; simp
  have hort : ∀ (F : Frame k m) v w, 𝐁 (F (0, w)) (F (v, 0)) = 0 := fun F v w => by
    rw [F.minkB_apply]; simp
  obtain ⟨l1, l2, l3⟩ := line_types hp
  obtain ⟨l1', l2', l3'⟩ := line_types hp'
  rw [← F.isTimelike_leaf_iff, ← hPdef] at l1
  rw [← F.isPosDef_leaf_iff, ← hPdef] at l2
  rw [← F.isDegenerate_leaf_iff, ← hPdef] at l3
  rw [← F'.isTimelike_leaf_iff, ← h] at l1'
  rw [← F'.isPosDef_leaf_iff, ← h] at l2'
  rw [← F'.isDegenerate_leaf_iff, ← h] at l3'
  by_cases hnull : 𝐐 p = 0
  · -- the degenerate case: a null rotation
    have hnull' : 𝐐 p' = 0 := l3'.1 (l3.2 hnull)
    set N := F (p, 0) with hN
    have hNQ : 𝐐 N = 0 := by rw [hN, hQp, hnull]
    -- `F'(p', 0)` is a multiple of `N`
    obtain ⟨c, hc⟩ : ∃ c : ℝ, F' (p', 0) = c • N := by
      obtain ⟨c, w, hcw⟩ := F.mem_leaf_line.1 hm'
      have h1 : 𝐁 (F (0, w)) (F' (p', 0)) = 0 := by
        obtain ⟨c', w', e⟩ := F'.mem_leaf_line.1 (show F (0, w) ∈ F'.leaf (ℝ ∙ p') by rw [← h]; exact hw w)
        rw [e, F'.minkB_apply, Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hnull']; simp
      rw [hcw, F.minkB_apply] at h1
      have hw0 : w = 0 := by
        rw [Causal.Flat.minkB_zero_left, zero_add] at h1
        exact inner_self_eq_zero.1 h1
      exact ⟨c, by rw [hcw, hw0, F.smul_fst]⟩
    have hc0 : c ≠ 0 := fun h0 => hq0' (by rw [hc, h0, zero_smul])
    -- the linear form `λ` with `F(0, w) + λ(w) N ∈ W'`
    let lam : (𝔼 m) →ₗ[ℝ] ℝ :=
      { toFun := fun w => 𝐁 (timeUnit (k + m)) (F' (0, (F'.toEquiv.symm (F (0, w))).2)) / 𝐁 (timeUnit (k + m)) N -
          𝐁 (timeUnit (k + m)) (F (0, w)) / 𝐁 (timeUnit (k + m)) N
        map_add' := fun v w => by
          have e1 : F (0, v + w) = F (0, v) + F (0, w) := by rw [← F.add_apply]; simp
          have e2 : ∀ a b : 𝔼 m, F' (0, a + b) = F' (0, a) + F' (0, b) := fun a b => by
            rw [← F'.add_apply]; simp
          rw [e1, map_add, Prod.snd_add, e2, Causal.Flat.minkB_add_right, Causal.Flat.minkB_add_right]; ring
        map_smul' := fun a w => by
          have e1 : F (0, a • w) = a • F (0, w) := by
            have := map_smul F.toEquiv a ((0 : 𝕄 k), w); rw [Prod.smul_mk, smul_zero] at this; exact this
          have e2 : ∀ b : 𝔼 m, F' (0, a • b) = a • F' (0, b) := fun b => by
            have := map_smul F'.toEquiv a ((0 : 𝕄 k), b); rw [Prod.smul_mk, smul_zero] at this; exact this
          rw [e1, map_smul, Prod.smul_snd, e2, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right]
          simp only [RingHom.id_apply, smul_eq_mul]; ring }
    have hN1 : 𝐁 (timeUnit (k + m)) N ≠ 0 := fun h0 => by
      rw [Causal.Flat.minkB_comm, Frame.minkB_timeUnit, neg_eq_zero] at h0
      exact hq0 (Causal.Flat.eq_zero_of_fst_eq_zero h0 hNQ.le)
    have hlam : ∀ w, F (0, w) + lam w • N ∈ F'.euc := fun w => by
      obtain ⟨c', w', e⟩ := F'.mem_leaf_line.1 (show F (0, w) ∈ F'.leaf (ℝ ∙ p') by rw [← h]; exact hw w)
      have e1 : (F'.toEquiv.symm (F (0, w))).2 = w' := by rw [e, LinearEquiv.symm_apply_apply]
      have e2 : F (0, w) = (c' * c) • N + F' (0, w') := by rw [e, F'.apply_eq, F'.smul_fst, hc, smul_smul]
      have e3 : lam w = -(c' * c) := by
        show 𝐁 (timeUnit (k + m)) (F' (0, (F'.toEquiv.symm (F (0, w))).2)) / 𝐁 (timeUnit (k + m)) N -
          𝐁 (timeUnit (k + m)) (F (0, w)) / 𝐁 (timeUnit (k + m)) N = _
        rw [e1, e2, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right]
        field_simp; ring
      rw [e3, e2, neg_smul, add_neg_cancel_comm]
      exact F'.apply_mem_euc.2 rfl
    let a₀ : 𝔼 m := (InnerProductSpace.toDual ℝ (𝔼 m)).symm (LinearMap.toContinuousLinearMap lam)
    have ha₀ : ∀ w, inner ℝ a₀ w = lam w := fun w => by
      have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := w) (y := LinearMap.toContinuousLinearMap lam)
      exact this
    set a := F (0, a₀) with ha
    have haN : 𝐁 a N = 0 := hort F p a₀
    have hQ := minkQ_nullRot hNQ haN
    have hGt : IsFutureTimelike (nullRot N a hNQ haN (timeUnit (k + m))) := by
      have h1 : 𝐐 (nullRot N a hNQ haN (timeUnit (k + m))) < 0 := by
        rw [hQ, Causal.Flat.minkQ_timeUnit]; norm_num
      have ht : IsFutureTimelike (timeUnit (k + m)) := ⟨one_pos, by rw [Causal.Flat.minkQ_timeUnit]; norm_num⟩
      refine (Causal.Flat.isFutureTimelike_or_neg h1).resolve_right fun h2 => ?_
      have h3 := minkB_nullRot hNQ haN (timeUnit (k + m))
      have hpair : ∀ n : 𝕄 (k + m), IsFutureCausal n → n ≠ 0 →
          𝐁 n (nullRot N a hNQ haN (timeUnit (k + m))) = 𝐁 n (timeUnit (k + m)) → False := fun n hn hn0 e => by
        have h4 := Causal.Flat.minkB_neg_of_future hn hn0 h2
        have h5 := Causal.Flat.minkB_neg_of_future hn hn0 ht
        rw [Causal.Flat.minkB_neg_right, e] at h4
        linarith
      rcases le_total 0 N.1 with h4 | h4
      · exact hpair N ⟨h4, hNQ.le⟩ hq0 h3
      · refine hpair (-N) ⟨by simpa using h4, by rw [Causal.Flat.minkQ_neg, hNQ]⟩ (neg_ne_zero.2 hq0) ?_
        rw [Causal.Flat.minkB_neg_left, Causal.Flat.minkB_neg_left, h3]
    have hG : ∀ v, IsFutureCausal v → IsFutureCausal (nullRot N a hNQ haN v) := fun v hv =>
      isFutureCausal_of_one hQ ⟨one_pos, by rw [Causal.Flat.minkQ_timeUnit]; norm_num⟩ hGt hv
    refine ⟨nullRot N a hNQ haN, hQ, hG, fun v => ?_, euc_followed_eq F F' hQ hG fun w => ?_⟩
    · have e : nullRot N a hNQ haN v - v = (𝐁 a v - 𝐐 a / 2 * 𝐁 N v) • N - 𝐁 N v • a := by
        rw [nullRot_apply]; abel
      rw [e]
      exact P.sub_mem (P.smul_mem _ hm) (P.smul_mem _ (hw a₀))
    · have e : nullRot N a hNQ haN (F (0, w)) = F (0, w) + lam w • N := by
        have e1 : 𝐁 N (F (0, w)) = 0 := by rw [Causal.Flat.minkB_comm]; exact hort F p w
        have e2 : 𝐁 a (F (0, w)) = lam w := by rw [ha, F.minkB_apply, Causal.Flat.minkB_zero_left, zero_add, ha₀]
        rw [nullRot_apply, e1, e2]; module
      rw [e]; exact hlam w
  · -- the form is not degenerate on `P`: the identity, or a reflection
    have hnull' : 𝐐 p' ≠ 0 := fun h0 => hnull (l3.1 (l3'.2 h0))
    have hm0 : 𝐐 (F (p, 0)) = 𝐐 p := hQp F p
    have hr : 0 < 𝐐 p / 𝐐 p' := by
      rcases lt_or_gt_of_ne hnull with h1 | h1
      · exact div_pos_of_neg_of_neg h1 (l1'.1 (l1.2 h1))
      · exact div_pos h1 (l2'.1 (l2.2 h1))
    obtain ⟨b, hb0, hbQ, hbT⟩ : ∃ b : ℝ, b ≠ 0 ∧ 𝐐 (b • F' (p', 0)) = 𝐐 p ∧
        (𝐐 p < 0 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ IsFutureTimelike (e • F (p, 0)) ∧
          IsFutureTimelike (e • (b • F' (p', 0)))) := by
      set b := √(𝐐 p / 𝐐 p') with hb
      have hb1 : b ^ 2 * 𝐐 p' = 𝐐 p := by rw [hb, Real.sq_sqrt hr.le]; field_simp
      have hbp : 0 < b := Real.sqrt_pos.2 hr
      have hQb : ∀ s : ℝ, s ^ 2 = 1 → 𝐐 ((s * b) • F' (p', 0)) = 𝐐 p := fun s hs => by
        rw [Causal.Flat.minkQ_smul, hQp, mul_pow, hs, one_mul, hb1]
      by_cases hneg : 𝐐 p < 0
      · have t1 := Causal.Flat.isFutureTimelike_or_neg (v := F (p, 0)) (by rw [hm0]; exact hneg)
        have t2 := Causal.Flat.isFutureTimelike_or_neg (v := (1 * b) • F' (p', 0)) (by rw [hQb 1 (by norm_num)]; exact hneg)
        have n1 : ∀ v : 𝕄 (k + m), (-1 : ℝ) • v = -v := fun v => by module
        have n2 : ((-1 : ℝ) * b) • F' (p', 0) = -((1 * b) • F' (p', 0)) := by module
        rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
        · exact ⟨1 * b, by positivity, hQb 1 (by norm_num), fun _ => ⟨1, Or.inl rfl, by rwa [one_smul], by rwa [one_smul]⟩⟩
        · exact ⟨-1 * b, by simp [hbp.ne'], hQb (-1) (by norm_num), fun _ => ⟨1, Or.inl rfl, by rwa [one_smul], by
            rw [one_smul, n2]; exact t2⟩⟩
        · exact ⟨-1 * b, by simp [hbp.ne'], hQb (-1) (by norm_num), fun _ => ⟨-1, Or.inr rfl, by rw [n1]; exact t1, by
            rw [n1, n2, neg_neg]; exact t2⟩⟩
        · exact ⟨1 * b, by positivity, hQb 1 (by norm_num), fun _ => ⟨-1, Or.inr rfl, by rw [n1]; exact t1, by
            rw [n1]; exact t2⟩⟩
      · exact ⟨1 * b, by positivity, hQb 1 (by norm_num), fun h0 => absurd h0 hneg⟩
    set q := F (p, 0) with hq
    set q' := b • F' (p', 0) with hq'
    have hqq : 𝐐 q = 𝐐 q' := by rw [hm0, hbQ]
    have hq'P : q' ∈ P := P.smul_mem _ hm'
    obtain ⟨G, hQ, hG, hGP, hGq⟩ : ∃ (G : 𝕄 (k + m) ≃ₗ[ℝ] 𝕄 (k + m)) (_ : ∀ v, 𝐐 (G v) = 𝐐 v)
        (_ : ∀ v, IsFutureCausal v → IsFutureCausal (G v)), (∀ v, G v - v ∈ P) ∧ G q = q' := by
      by_cases hu : q - q' = 0
      · exact ⟨LinearEquiv.refl ℝ _, fun _ => rfl, fun _ h => h, fun v => by
          rw [LinearEquiv.refl_apply, sub_self]; exact P.zero_mem, sub_eq_zero.1 hu⟩
      have huP : q - q' ∈ P := P.sub_mem hm hq'P
      have hGP : ∀ (hu : 𝐐 (q - q') ≠ 0) v, reflect (q - q') hu v - v ∈ P := fun hu v => by
        rw [reflect_apply, sub_sub_cancel_left]; exact P.neg_mem (P.smul_mem _ huP)
      rcases lt_or_gt_of_ne hnull with h1 | h1
      · obtain ⟨e, he, t1, t2⟩ := hbT h1
        have hu0 : 𝐐 (q - q') ≠ 0 := fun h0 => hu (by
          have e1 : 𝐁 q (q - q') = 0 := by
            have e1 := minkQ_sub_smul q q' 1
            rw [one_smul, h0, ← hqq] at e1
            rw [Causal.Flat.minkB_comm q, Causal.Flat.minkB_sub_left, ← Causal.Flat.minkQ_eq_minkB,
              Causal.Flat.minkB_comm q']
            linarith
          by_contra hu'
          have e2 : ∀ x : 𝕄 (k + m), IsFutureCausal x → x ≠ 0 → 𝐁 x (e • q) = 0 → False := fun x hx hx0 e3 =>
            absurd e3 (Causal.Flat.minkB_neg_of_future hx hx0 t1).ne
          have e3 : 𝐁 (q - q') (e • q) = 0 := by
            rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, e1, mul_zero]
          rcases le_total 0 (q - q').1 with h4 | h4
          · exact e2 _ ⟨h4, h0.le⟩ hu' e3
          · exact e2 (-(q - q')) ⟨by simpa using h4, by rw [Causal.Flat.minkQ_neg, h0]⟩ (neg_ne_zero.2 hu')
              (by rw [Causal.Flat.minkB_neg_left, e3, neg_zero]))
        have e4 := reflect_sub_apply hqq hu0
        exact ⟨reflect _ hu0, minkQ_reflect _ hu0, fun v hv => isFutureCausal_of_one (minkQ_reflect _ hu0) t1
          (by rw [map_smul, e4]; exact t2) hv, hGP hu0, e4⟩
      · have hu0 : 0 < 𝐐 (q - q') := l2.2 h1 _ huP hu
        have hpos : IsPosDef (ℝ ∙ (q - q')) := (line_types hu).2.1.2 hu0
        obtain ⟨x, hx, hxt⟩ := hpos.exists_isFutureTimelike
        have e5 : reflect _ hu0.ne' x = x := by
          rw [reflect_apply, Causal.Flat.minkB_comm, Causal.Flat.mem_minkOrth_span_singleton.1 hx]; simp
        exact ⟨reflect _ hu0.ne', minkQ_reflect _ hu0.ne', fun v hv =>
          isFutureCausal_of_one (minkQ_reflect _ hu0.ne') hxt (by rw [e5]; exact hxt) hv, hGP hu0.ne',
          reflect_sub_apply hqq hu0.ne'⟩
    refine ⟨G, hQ, hG, hGP, euc_followed_eq F F' hQ hG fun w => ?_⟩
    have h1 : G (F (0, w)) ∈ P := by
      have := P.add_mem (hGP (F (0, w))) (hw w)
      rwa [sub_add_cancel] at this
    obtain ⟨c, w', e⟩ := F'.mem_leaf_line.1 (show G (F (0, w)) ∈ F'.leaf (ℝ ∙ p') by rw [← h]; exact h1)
    have h2 : 𝐁 (G (F (0, w))) q' = 0 := by
      rw [← hGq]
      exact (Causal.Flat.minkB_map_of_minkQ (A := (G : 𝕄 (k + m) →ₗ[ℝ] 𝕄 (k + m))) hQ _ _).trans (hort F p w)
    rw [e, hq', Causal.Flat.minkB_smul_right, F'.minkB_apply, inner_zero_right, add_zero,
      Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB] at h2
    have hc : c = 0 := by
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hb0
      · exact (mul_eq_zero.1 h3).resolve_right hnull'
    rw [e, hc, zero_smul]
    exact F'.apply_mem_euc.2 rfl

/-- **Step 1. Two splittings of one sheet differ by an isometry of `ℝ^{1,k}` which keeps the future** and carries the line `ℝ p` to
the line `ℝ p'`: if `F(ℝ p × ℝᵐ) = F'(ℝ p' × ℝᵐ) = P`, there is a linear isometry `T` of `ℝ^{1,k}` which keeps the future,
with `T p ∈ ℝ p'` and `F(v, 0) − F'(T v, 0) ∈ P` for every `v`. Its determinant may be `−1`. -/
theorem exists_isometry_of_splittings (F F' : Frame k m) {p p' : 𝕄 k} (hp : p ≠ 0) (hp' : p' ≠ 0)
    (h : F.leaf (ℝ ∙ p) = F'.leaf (ℝ ∙ p')) :
    ∃ T : 𝕄 k ≃ₗ[ℝ] 𝕄 k, (∀ v, 𝐐 (T v) = 𝐐 v) ∧ (∀ v, IsFutureCausal v → IsFutureCausal (T v)) ∧
      (∃ c : ℝ, c ≠ 0 ∧ T p = c • p') ∧ ∀ v, F (v, 0) - F' (T v, 0) ∈ F.leaf (ℝ ∙ p) := by
  obtain ⟨G, hQ, hG, hGP, he⟩ := exists_isometry_of_leaf_eq F F' hp hp' h
  obtain ⟨T, hTQ, hTF, hT⟩ := (F.followed G hQ hG).exists_isometry_of_euc_eq F' he
  have h1 : ∀ v, F (v, 0) - F' (T v, 0) ∈ F.leaf (ℝ ∙ p) := fun v => by
    rw [← hT, ← neg_sub]; exact Submodule.neg_mem _ (hGP (F (v, 0)))
  have h2 : F' (T p, 0) ∈ F'.leaf (ℝ ∙ p') := by
    have h3 := Submodule.sub_mem _ (F.apply_mem_leaf.2 (Submodule.mem_span_singleton_self p) : F (p, 0) ∈ _) (h1 p)
    rw [sub_sub_cancel] at h3
    rwa [← h]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (F'.apply_mem_leaf.1 h2)
  have hc : c • p' = T p := hc
  exact ⟨T, hTQ, hTF, ⟨c, fun h0 => hp (T.map_eq_zero_iff.1 (by rw [← hc, h0, zero_smul])), hc.symm⟩, h1⟩

end Splittings

/-! ## The type of a sheet -/

section SheetType

open Module

variable {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))}

/-- Composition of linear isomorphisms, read on the rays. -/
theorem raySphereHomeomorph_trans {V₁ V₂ V₃ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    [NormedAddCommGroup V₃] [NormedSpace ℝ V₃] [FiniteDimensional ℝ V₃] (A : V₁ ≃ₗ[ℝ] V₂) (B : V₂ ≃ₗ[ℝ] V₃)
    (σ : RaySphere V₁) : raySphereHomeomorph (A.trans B) σ = raySphereHomeomorph B (raySphereHomeomorph A σ) := by
  have h1 : 0 < ‖A σ‖ := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff A).2 (raySphere_ne_zero σ))
  have h2 : ∀ x : V₁, x ≠ 0 → 0 < ‖B (A x)‖ := fun x hx => norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff B).2 ((LinearEquiv.map_ne_zero_iff A).2 hx))
  have h3 : 0 < ‖B (raySphereHomeomorph A σ : V₂)‖ :=
    norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff B).2 (raySphere_ne_zero _))
  refine ray_ext (c := ‖B (A σ)‖⁻¹ * (‖B (raySphereHomeomorph A σ : V₂)‖ * ‖A σ‖))
    (mul_pos (inv_pos.2 (h2 _ (raySphere_ne_zero σ))) (mul_pos h3 h1)) ?_
  have e1 : ((raySphereHomeomorph (A.trans B) σ : RaySphere V₃) : V₃) = ‖B (A σ)‖⁻¹ • B (A σ) := rfl
  have e2 : ((raySphereHomeomorph B (raySphereHomeomorph A σ) : RaySphere V₃) : V₃) =
      ‖B (raySphereHomeomorph A σ : V₂)‖⁻¹ • B (raySphereHomeomorph A σ : V₂) := rfl
  have e3 : ((raySphereHomeomorph A σ : RaySphere V₂) : V₂) = ‖A σ‖⁻¹ • A σ := rfl
  rw [e1, e2, mul_smul, mul_comm ‖B (raySphereHomeomorph A σ : V₂)‖, mul_smul, smul_inv_smul₀ h3.ne', e3, map_smul,
    smul_inv_smul₀ h1.ne']

/-- The move by `1` is the identity. -/
theorem linkMove_one {p : HS 2} (h : (1 : Causal.Flat.lorentz 2) • p = p) (σ : Link p) : linkMove 1 h σ = σ := by
  refine ray_ext (c := ‖tpMove 1 h σ‖⁻¹) (inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ)))) ?_
  rw [coe_linkMove]
  congr 1
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (σ.1 : TpHS p)
  rw [← hv]; rfl

/-- **A reading of `P`**: a frame `F` and a ray `p` of `ℝ^{1,2}` with `P = F(ℝ p × ℝᵐ)`. It is the choice of a positive
definite `W = F(0 × ℝᵐ)` in `P`, of an identification of `W^⊥` with `ℝ^{1,2}` which keeps the future, and of one of the two
rays of the line `P ∩ W^⊥`. -/
structure Reading (P : Submodule ℝ (𝕄 (2 + m))) where
  /-- the frame -/
  F : Frame 2 m
  /-- the ray -/
  p : HS 2
  leaf_eq : F.leaf (ℝ ∙ (p : 𝕄 2)) = P

/-- Every subspace of codimension `2` has a reading, with a prescribed `W`. -/
theorem exists_reading (hP : finrank ℝ P = m + 1) {W : Submodule ℝ (𝕄 (2 + m))} (hWP : W ≤ P)
    (hW : finrank ℝ W = m) (hpos : IsPosDef W) : ∃ R : Reading P, R.F.euc = W := by
  obtain ⟨g, p, h1, -, h3⟩ := exists_frame_of_codim_two hP hWP hW hpos
  exact ⟨⟨_, p, h3⟩, h1⟩

/-- Every subspace of codimension `2` has a reading. -/
theorem nonempty_reading (hP : finrank ℝ P = m + 1) : Nonempty (Reading P) := by
  obtain ⟨W, h1, h2, h3⟩ := exists_isPosDef_le hP
  obtain ⟨R, -⟩ := exists_reading hP h1 h2 h3
  exact ⟨R⟩

namespace Reading

variable (R R' : Reading P)

/-- `ℝ^{1,n}/P ≃ ℝ^{1,2}/ℝ p`. -/
def quot : (𝕄 (2 + m) ⧸ P) ≃ₗ[ℝ] TpHS R.p :=
  (Submodule.quotEquivOfEq _ _ R.leaf_eq.symm).trans (R.F.quotEquiv _).symm

/-- `[F(v, w)] ↦ [v]`. -/
theorem quot_mk (v : 𝕄 2) (w : 𝔼 m) : R.quot (Submodule.Quotient.mk (R.F (v, w))) = tpMk R.p v := by
  obtain ⟨F, p, rfl⟩ := R
  have h1 : (Submodule.Quotient.mk (F (v, w)) : 𝕄 (2 + m) ⧸ F.leaf (ℝ ∙ (p : 𝕄 2))) =
      F.quotEquiv (ℝ ∙ (p : 𝕄 2)) (Submodule.Quotient.mk v) := by
    rw [F.quotEquiv_mk]
    refine (Submodule.Quotient.eq _).2 ?_
    rw [F.apply_eq v w, add_sub_cancel_left]
    exact F.apply_mem_leaf.2 (Submodule.zero_mem _)
  have h2 : ∀ x, (Reading.mk F p rfl).quot x = (F.quotEquiv (ℝ ∙ (p : 𝕄 2))).symm x := fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v => rfl
  rw [h2, h1]
  exact LinearEquiv.symm_apply_apply _ _

/-- **The directions at `P` read in the circle `ℓ(p)`**: `F(v, w) ↦ [v]`. -/
def dir : Dir P ≃ₜ Link R.p := raySphereHomeomorph R.quot

/-- Two readings which differ on the quotients by `A` differ on the directions by the map of `A`. -/
theorem dir_eq_of {p' : HS 2} {q' : (𝕄 (2 + m) ⧸ P) ≃ₗ[ℝ] TpHS p'} (A : TpHS R.p ≃ₗ[ℝ] TpHS p')
    (h : ∀ v w, q' (Submodule.Quotient.mk (R.F (v, w))) = A (tpMk R.p v)) (σ : Dir P) :
    raySphereHomeomorph q' σ = raySphereHomeomorph A (R.dir σ) := by
  have h1 : q' = R.quot.trans A := LinearEquiv.ext fun x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨⟨a, b⟩, rfl⟩ := R.F.exists_apply_eq v
      rw [LinearEquiv.trans_apply, R.quot_mk]
      exact h a b
  rw [h1]
  exact raySphereHomeomorph_trans R.quot A σ

/-- The stabiliser of `P` read in `Γ_p`: the restriction to `W^⊥`. -/
def grp : fixer P ≃* GammaP R.p :=
  (MulEquiv.subgroupCongr (by rw [R.leaf_eq])).trans ((R.F.fixerEquiv _).symm.trans
    (MulEquiv.subgroupCongr (fixer_span R.p)))

/-- `A F(v, w) = F(A' v, w)`, `A'` the restriction of `A`. -/
theorem grp_apply (A : fixer P) (v : 𝕄 2) (w : 𝔼 m) : A.1.1 (R.F (v, w)) = R.F ((R.grp A).1.1 v, w) := by
  have h := R.F.fixerEquiv_apply _ ((R.F.fixerEquiv _).symm (MulEquiv.subgroupCongr
    (show fixer P = fixer (R.F.leaf (ℝ ∙ (R.p : 𝕄 2))) by rw [R.leaf_eq]) A)) v w
  rw [MulEquiv.apply_symm_apply] at h
  exact h

/-- The two actions on the directions are the same. -/
theorem dir_smul (A : fixer P) (σ : Dir P) : R.dir (A • σ) = R.grp A • R.dir σ := by
  rw [fixer_smul_def, gammaP_smul_def]
  refine raySphereHomeomorph_linRaySmul _ (fun x => ?_) σ
  induction x using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨⟨a, b⟩, rfl⟩ := R.F.exists_apply_eq v
    rw [fixer.tangent_mk, R.grp_apply, R.quot_mk, R.quot_mk]; rfl

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] [HasGroupoid L (gxGroupoid (fixer P) (Dir P))]
  (hC : IsCircle L)

/-- **The circle of a sheet in a reading**: a `(Γ_P, S(V/P))`-circle as a `(Γ_p, ℓ(p))`-circle, `GX.Leaf.leafCircle`. -/
def circle : GammaLinkCircle L := leafCircle R.grp R.dir R.dir_smul hC

theorem circle_chartAt (x y : L) : @chartAt (Link (R.circle hC).pt) _ L _ (R.circle hC).atlas x y =
    R.dir (chartAt (Dir P) x y) := rfl

/-- The same frame, with the opposite ray. -/
def neg : Reading P where
  F := R.F
  p := -R.p
  leaf_eq := by rw [span_neg_hs]; exact R.leaf_eq

/-- With the opposite ray the directions are read through `ℓ(p) = ℓ(−p)`. -/
theorem dir_neg (σ : Dir P) : R.neg.dir σ = linkNeg R.p (R.dir σ) :=
  R.dir_eq_of (p' := -R.p) (q' := R.neg.quot) (tpNeg R.p) (fun v w => R.neg.quot_mk v w) σ

/-- The opposite ray gives the antipodal type. -/
theorem linkType_neg : (R.neg.circle hC).linkType = (R.circle hC).linkType.antipode := by
  rw [← GammaLinkCircle.linkType_antipode]
  have h1 : (1 : Causal.Flat.lorentz 2) • (R.circle hC).antipode.pt = (R.neg.circle hC).pt := one_smul _ _
  refine GammaLinkCircle.IsIsoVia.linkType_eq (B := 1) (h := h1) (φ := Homeomorph.refl L) fun x =>
    ⟨1, Eventually.of_forall fun y => ?_⟩
  rw [one_smul]
  rw [GammaLinkCircle.antipode_chartAt]
  exact (R.dir_neg _).trans (linkMove_one (p := -R.p) h1 _).symm

/-- **Two readings of `P` with `T p = c p'`, `c > 0`, give the same type**, `T` of determinant `1` or `−1`. -/
theorem linkType_eq_of_pos {T : 𝕄 2 ≃ₗ[ℝ] 𝕄 2} (hQ : ∀ v, 𝐐 (T v) = 𝐐 v)
    (hF : ∀ v, IsFutureCausal v → IsFutureCausal (T v)) {c : ℝ} (hc : 0 < c) (hT : T R.p = c • (R'.p : 𝕄 2))
    (h : ∀ v, R.F (v, 0) - R'.F (T v, 0) ∈ P) : (R'.circle hC).linkType = (R.circle hC).linkType := by
  -- `T` on the quotients
  have hquot : ∀ v w, R'.quot (Submodule.Quotient.mk (R.F (v, w))) = tpMk R'.p (T v) := fun v w => by
    rw [← R'.quot_mk (T v) 0]
    congr 1
    refine (Submodule.Quotient.eq _).2 ?_
    rw [R.F.apply_eq v w, add_sub_right_comm]
    refine P.add_mem (h v) ?_
    exact R.leaf_eq.le (R.F.apply_mem_leaf.2 (Submodule.zero_mem _))
  have hray : ∀ S : 𝕄 2 ≃ₗ[ℝ] 𝕄 2, S R.p = c • (R'.p : 𝕄 2) → linRaySmul S R.p = R'.p := fun S hS =>
    linRaySmul_eq_iff.2 ⟨c, hc, hS⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((Causal.Flat.det_sq_of_minkQ (A := (T : 𝕄 2 →ₗ[ℝ] 𝕄 2)) hQ).trans
    (one_pow 2).symm) with hd | hd
  · -- determinant `1`: a move of `SO₀(1,2)`
    let B : Causal.Flat.lorentz 2 := ⟨T, hQ, hF, hd⟩
    have hB : B • (R.circle hC).pt = (R'.circle hC).pt := hray T hT
    refine GammaLinkCircle.IsIsoVia.linkType_eq (B := B) (h := hB) (φ := Homeomorph.refl L) fun x =>
      ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul]
    exact R.dir_eq_of (q' := R'.quot) (tpMove B hB) hquot _
  · -- determinant `−1`: a reflection which fixes `p`, then a move
    obtain ⟨ρ⟩ := Mirror.nonempty_refl R.p
    obtain ⟨B, hBT⟩ := Mirror.exists_eq_move_refl ρ hQ hF hd
    have hB : B • R.p = R'.p := hray B.1 (by rw [← hT, hBT, ρ.fix])
    have h1 := Mirror.linkType_mirrorCircle (R.circle hC) ρ
    rw [← h1]
    refine GammaLinkCircle.IsIsoVia.linkType_eq (C := Mirror.mirrorCircle (R.circle hC) ρ) (B := B) (h := hB)
      (φ := Homeomorph.refl L) fun x => ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul]
    have h2 := R.dir_eq_of (q' := R'.quot) ((tpMoveL ρ.R ρ.ray).trans (tpMove B hB)) (fun v w => by
      rw [hquot, hBT]; rfl)
    exact (h2 _).trans (raySphereHomeomorph_trans _ _ _)

/-- **Two readings of one sheet give the same type, up to the antipode.** -/
theorem linkType_eq_or_antipode : (R'.circle hC).linkType = (R.circle hC).linkType ∨
    (R'.circle hC).linkType = (R.circle hC).linkType.antipode := by
  obtain ⟨T, hQ, hF, ⟨c, hc, hT⟩, h⟩ := exists_isometry_of_splittings R.F R'.F (raySphere_ne_zero R.p)
    (raySphere_ne_zero R'.p) (R.leaf_eq.trans R'.leaf_eq.symm)
  rw [R.leaf_eq] at h
  rcases lt_or_gt_of_ne hc with hc | hc
  · right
    have h1 := R.linkType_eq_of_pos R'.neg hC hQ hF (neg_pos.2 hc) (by
      show T R.p = -c • ((-R'.p : HS 2) : 𝕄 2)
      rw [coe_neg_hs, smul_neg, neg_smul, neg_neg, hT]) h
    rw [R'.linkType_neg] at h1
    rw [← h1, LinkType.antipode_antipode]
  · exact Or.inl (R.linkType_eq_of_pos R' hC hQ hF hc hT h)

/-- **The class `{t, t⁻}` does not depend on the reading.** -/
theorem antiClass_eq : (R'.circle hC).linkType.antiClass = (R.circle hC).linkType.antiClass :=
  LinkType.antiClass_eq_iff.2 (R.linkType_eq_or_antipode R' hC)

/-- The reading of the image of `P` by an element of `SO₀(1, 2 + m)`. -/
def map (g : lorentz (2 + m)) {P' : Submodule ℝ (𝕄 (2 + m))}
    (h : P.map (g.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P') : Reading P' where
  F := R.F.comp g
  p := R.p
  leaf_eq := (Submodule.map_comp _ _ _).trans ((congrArg _ R.leaf_eq).trans h)

end Reading

variable {L : Type*} [TopologicalSpace L]

/-- **The type of a sheet.** Let `P` be a subspace of codimension `2` of `ℝ^{1,2+m}` and `L` a circle with a
`(Γ_P, S(V/P))`-structure. Its type is the class `{t, t⁻}` (`GX.LinkType.antiClass`, DEC-254) of the type `t` of `L` read in `ℝ^{1,2}` by
any reading of `P`, `sheetClass_eq`. -/
def sheetClass (hP : finrank ℝ P = m + 1) [ChartedSpace (Dir P) L]
    [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] (hC : IsCircle L) : Set LinkType :=
  ((Classical.choice (nonempty_reading hP)).circle hC).linkType.antiClass

/-- **The type of a sheet depends neither on `W`, nor on the frame, nor on the ray `p`.** -/
theorem sheetClass_eq (hP : finrank ℝ P = m + 1) [ChartedSpace (Dir P) L]
    [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] (hC : IsCircle L) (R : Reading P) :
    sheetClass hP hC = (R.circle hC).linkType.antiClass := R.antiClass_eq _ hC

/-- **The same statement without readings.** For two positive definite subspaces `W`, `W'` of `P` of dimension `m`, two frames
`F`, `F'` with these Euclidean factors, two rays `p`, `p'` with `P = F(ℝ p × ℝᵐ) = F'(ℝ p' × ℝᵐ)`, and all maps `e, h`, `e', h'` which
read `(Γ_P, S(V/P))` in `(Γ_p, ℓ(p))` and `(Γ_{p'}, ℓ(p'))` as in `exists_link_of_line`, the two circles of the library have
the same class. -/
theorem antiClass_leafCircle_eq [ChartedSpace (Dir P) L] [HasGroupoid L (gxGroupoid (fixer P) (Dir P))]
    (hC : IsCircle L) {F F' : Frame 2 m} {p p' : HS 2} (hF : F.leaf (ℝ ∙ (p : 𝕄 2)) = P)
    (hF' : F'.leaf (ℝ ∙ (p' : 𝕄 2)) = P) {e : fixer P ≃* GammaP p} {h : Dir P ≃ₜ Link p}
    (he : ∀ A σ, h (A • σ) = e A • h σ) {e' : fixer P ≃* GammaP p'} {h' : Dir P ≃ₜ Link p'}
    (he' : ∀ A σ, h' (A • σ) = e' A • h' σ)
    (hh : ∀ (σ : Dir P) v w, (σ : 𝕄 (2 + m) ⧸ P) = Submodule.Quotient.mk (F (v, w)) →
      ∃ c : ℝ, 0 < c ∧ (h σ : TpHS p) = c • (Submodule.Quotient.mk v : TpHS p))
    (hh' : ∀ (σ : Dir P) v w, (σ : 𝕄 (2 + m) ⧸ P) = Submodule.Quotient.mk (F' (v, w)) →
      ∃ c : ℝ, 0 < c ∧ (h' σ : TpHS p') = c • (Submodule.Quotient.mk v : TpHS p')) :
    (leafCircle e' h' he' hC).linkType.antiClass = (leafCircle e h he hC).linkType.antiClass := by
  have key : ∀ (R : Reading P) (e : fixer P ≃* GammaP R.p) (h : Dir P ≃ₜ Link R.p)
      (he : ∀ A σ, h (A • σ) = e A • h σ),
      (∀ (σ : Dir P) v w, (σ : 𝕄 (2 + m) ⧸ P) = Submodule.Quotient.mk (R.F (v, w)) →
        ∃ c : ℝ, 0 < c ∧ (h σ : TpHS R.p) = c • (Submodule.Quotient.mk v : TpHS R.p)) →
      (leafCircle e h he hC).linkType = (R.circle hC).linkType := by
    intro R e h he hh
    have hd : ∀ σ, h σ = R.dir σ := fun σ => by
      obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (σ.1 : 𝕄 (2 + m) ⧸ P)
      obtain ⟨⟨a, b⟩, rfl⟩ := R.F.exists_apply_eq v
      obtain ⟨c, hc, h1⟩ := hh σ a b hv.symm
      have h2 : ((R.dir σ : Link R.p) : TpHS R.p) = ‖R.quot σ‖⁻¹ • tpMk R.p a := by
        rw [← R.quot_mk a b, hv]; rfl
      have h0 : 0 < ‖R.quot σ‖ := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ))
      refine ray_ext (c := c * ‖R.quot σ‖) (mul_pos hc h0) ?_
      rw [h1, h2, smul_smul, mul_assoc, mul_inv_cancel₀ h0.ne', mul_one]
    have h1 : (1 : Causal.Flat.lorentz 2) • (R.circle hC).pt = (leafCircle e h he hC).pt := one_smul _ _
    refine GammaLinkCircle.IsIsoVia.linkType_eq (C := R.circle hC) (B := 1) (h := h1)
      (φ := Homeomorph.refl L) fun x => ⟨1, Eventually.of_forall fun y => ?_⟩
    rw [one_smul]
    refine (hd _).trans (R.dir_eq_of (q' := R.quot) (tpMove 1 h1) (fun v w => ?_) _)
    rw [R.quot_mk]; rfl
  rw [key ⟨F, p, hF⟩ e h he hh, key ⟨F', p', hF'⟩ e' h' he' hh']
  exact Reading.antiClass_eq _ _ hC

section Line

variable (F : Frame 2 m) (C : GammaLinkCircle L)

/-- The reading of `F(ℝ p × ℝᵐ)` by `F` and `p`, `p` the point of a circle `C`. -/
def lineReading : Reading (F.leaf (ℝ ∙ (C.pt : 𝕄 2))) := ⟨F, C.pt, rfl⟩

/-- A `(Γ_p, ℓ(p))`-circle as the circle of the sheet `F(ℝ p × ℝᵐ)`: its charts, read in the directions at the sheet. -/
@[reducible] def sheetCharts : ChartedSpace (Dir (F.leaf (ℝ ∙ (C.pt : 𝕄 2)))) L where
  atlas := (fun φ => φ.transHomeomorph (lineReading F C).dir.symm) '' C.atlas.atlas
  chartAt x := (C.atlas.chartAt x).transHomeomorph (lineReading F C).dir.symm
  mem_chart_source x := C.atlas.mem_chart_source x
  chart_mem_atlas x := ⟨_, C.atlas.chart_mem_atlas x, rfl⟩

/-- The charts of `C`, read at the sheet, form a `(Γ_P, S(V/P))`-structure. -/
theorem hasGroupoid_sheetCharts : letI := sheetCharts F C
    HasGroupoid L (gxGroupoid (fixer (F.leaf (ℝ ∙ (C.pt : 𝕄 2)))) (Dir (F.leaf (ℝ ∙ (C.pt : 𝕄 2))))) := by
  letI := sheetCharts F C
  refine ⟨?_⟩
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨φ', hφ', rfl⟩
  refine symm_trans_mem_gxGroupoid fun x hx => ?_
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (C.hasGroupoid.compatible hφ hφ') hx.1 hx.2
  refine ⟨(lineReading F C).grp.symm g, hg.mono fun y hy => ?_⟩
  show (lineReading F C).dir.symm (φ' y) = _ • (lineReading F C).dir.symm (φ y)
  rw [Homeomorph.symm_apply_eq, Reading.dir_smul, MulEquiv.apply_symm_apply, Homeomorph.apply_symm_apply, hy]; rfl

/-- **The sheet `F(ℝ p × ℝᵐ)` over a circle `C` of type `t` has the type `{t, t⁻}`**, the type of the line `ℝ p` over `C`. For `m = 0`
the sheet is the line, and this is the type of record of a line (DEC-254, `GX.SingularChartStructure.HasLineClass`). -/
theorem sheetClass_line : letI := sheetCharts F C; haveI := hasGroupoid_sheetCharts F C
    sheetClass (P := F.leaf (ℝ ∙ (C.pt : 𝕄 2))) (by
      rw [F.finrank_leaf, finrank_span_singleton (raySphere_ne_zero C.pt), add_comm]) C.isCircle =
      C.linkType.antiClass := by
  letI := sheetCharts F C
  haveI := hasGroupoid_sheetCharts F C
  rw [sheetClass_eq _ _ (lineReading F C)]
  congr 1
  have h1 : (1 : Causal.Flat.lorentz 2) • C.pt = ((lineReading F C).circle C.isCircle).pt := one_smul _ _
  refine GammaLinkCircle.IsIsoVia.linkType_eq (C := C) (B := 1) (h := h1)
    (φ := Homeomorph.refl L) fun x => ⟨1, Eventually.of_forall fun y => ?_⟩
  rw [one_smul]
  exact ((lineReading F C).dir.apply_symm_apply _).trans (linkMove_one (p := C.pt) h1 _).symm

end Line

end SheetType

end GX.Leaf

namespace GX.Leaf

/-! ## The germ of a model along a sheet -/

section Box

set_option linter.unusedSectionVars false

variable {Z Z' : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

/-- The box `]0, ε[ × ℝ × B(z₀, ρ)` of the cylinder. -/
abbrev Box (ε : ℝ) (z₀ : Z) (ρ : ℝ) : Type _ := Ioo (0 : ℝ) ε × ℝ × Metric.ball z₀ ρ

namespace Box

variable {ε ρ : ℝ} {z₀ : Z}

/-- The box in the cylinder. -/
def incl (y : Box ε z₀ ρ) : Ioi (0 : ℝ) × ℝ × Z := (⟨y.1, y.1.2.1⟩, y.2.1, y.2.2)

/-- The translation of `θ` by an integer. -/
def shift (n : ℤ) (y : Box ε z₀ ρ) : Box ε z₀ ρ := (y.1, y.2.1 + n, y.2.2)

theorem incl_shift (n : ℤ) (y : Box ε z₀ ρ) : (y.shift n).incl = cylShift Z n y.incl := rfl

theorem continuous_shift (n : ℤ) : Continuous (shift n : Box ε z₀ ρ → Box ε z₀ ρ) := by unfold shift; fun_prop

theorem isOpenEmbedding_incl : IsOpenEmbedding (incl : Box ε z₀ ρ → Ioi (0 : ℝ) × ℝ × Z) := by
  have h1 : IsOpenEmbedding fun r : Ioo (0 : ℝ) ε => (⟨r, r.2.1⟩ : Ioi (0 : ℝ)) :=
    (Topology.IsOpenEmbedding.inclusion (s := Ioo (0 : ℝ) ε) (t := Ioi 0) (fun _ h => h.1)
      (isOpen_Ioo.preimage continuous_subtype_val))
  exact h1.prodMap (IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal)

theorem continuous_incl : Continuous (incl : Box ε z₀ ρ → Ioi (0 : ℝ) × ℝ × Z) := isOpenEmbedding_incl.continuous

theorem contractible (hε : 0 < ε) (hρ : 0 < ρ) : ContractibleSpace (Box ε z₀ ρ) := by
  haveI : ContractibleSpace (Ioo (0 : ℝ) ε) := (convex_Ioo 0 ε).contractibleSpace (nonempty_Ioo.2 hε)
  haveI : ContractibleSpace (Metric.ball z₀ ρ) := (convex_ball z₀ ρ).contractibleSpace ⟨z₀, Metric.mem_ball_self hρ⟩
  infer_instance

instance : LocPathConnectedSpace (Box ε z₀ ρ) := by
  have h : IsOpenEmbedding fun y : Box ε z₀ ρ => (((y.1 : ℝ), y.2.1, (y.2.2 : Z)) : ℝ × ℝ × Z) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap
      (IsOpenEmbedding.id.prodMap Metric.isOpen_ball.isOpenEmbedding_subtypeVal)
  exact h.locPathConnectedSpace

end Box

/-- **Two continuous maps with the same image by the projection of the cylinder differ by one translation** of `θ` by an
integer, on a connected space. -/
theorem exists_shift_eq {K : Type*} [TopologicalSpace K] [PreconnectedSpace K] [Nonempty K]
    {a b : K → Ioi (0 : ℝ) × ℝ × Z} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ y, cylProj Z (a y) = cylProj Z (b y)) : ∃ n : ℤ, ∀ y, b y = cylShift Z n (a y) := by
  choose n hn using fun y => cylProj_eq_iff.1 (h y)
  have hθ : ∀ y, ((n y : ℤ) : ℝ) = (b y).2.1 - (a y).2.1 := fun y => by rw [hn y]; simp [cylShift]
  have hc : Continuous fun y => ((n y : ℤ) : ℝ) := by
    simp only [hθ]
    exact (continuous_fst.comp (continuous_snd.comp hb)).sub (continuous_fst.comp (continuous_snd.comp ha))
  obtain ⟨y₀⟩ := ‹Nonempty K›
  refine ⟨n y₀, fun y => ?_⟩
  have h1 : n y = n y₀ := by
    refine eq_of_locally_const (isPreconnected_univ (α := K)) (f := n) (fun x _ => ?_) (mem_univ y) (mem_univ y₀)
    have h2 := hc.continuousAt (x := x) (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [h2] with z hz _
    have h3 : |((n z : ℤ) : ℝ) - ((n x : ℤ) : ℝ)| < 1 := hz
    have h4 : |n z - n x| < 1 := by exact_mod_cast h3
    have := Int.abs_lt_one_iff.1 h4
    omega
  rw [← h1]; exact hn y

/-- **Lifting to the cylinder**: a continuous map of a simply connected, locally path-connected space, for example a box, to `ℂ × Z'`
which avoids `{0} × Z'` lifts. -/
theorem exists_lift_cyl {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] [LocPathConnectedSpace K]
    {f : K → ℂ × Z'} (hf : Continuous f) (h0 : ∀ y, (f y).1 ≠ 0) :
    ∃ Θ : K → Ioi (0 : ℝ) × ℝ × Z', Continuous Θ ∧ ∀ y, cylProj Z' (Θ y) = f y := by
  obtain ⟨y₀⟩ : Nonempty K := inferInstance
  let f₁ : C(K, ℂ) := ⟨fun y => (f y).1, continuous_fst.comp hf⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f₁
    (a₀ := y₀) (e₀ := Complex.log (f₁ y₀)) (Complex.exp_log (h0 _)) (fun y => h0 y)
  have hLf : ∀ y, Complex.exp (L y) = (f y).1 := fun y => congrFun hL y
  refine ⟨fun y => (⟨‖(f y).1‖, norm_pos_iff.2 (h0 y)⟩, (L y).im / (2 * Real.pi), (f y).2), ?_, fun y => ?_⟩
  · refine Continuous.prodMk ((continuous_norm.comp f₁.continuous).subtype_mk _) (Continuous.prodMk ?_ (continuous_snd.comp hf))
    exact (Complex.continuous_im.comp L.continuous).div_const _
  · refine Prod.ext ?_ rfl
    show ((‖(f y).1‖ : ℝ) : ℂ) * Complex.exp ((2 * Real.pi * ((L y).im / (2 * Real.pi)) : ℝ) * Complex.I) = (f y).1
    rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    conv_rhs => rw [← hLf y, ← Complex.re_add_im (L y), Complex.exp_add]
    rw [← hLf y, Complex.norm_exp, Complex.ofReal_exp]

theorem Box.cylProj_mem {W : Type*} [NormedAddCommGroup W] {ε ρ : ℝ} {w₀ : W} (y : Box ε w₀ ρ) :
    cylProj W y.incl ∈ Metric.ball (0 : ℂ) ε ×ˢ Metric.ball w₀ ρ :=
  ⟨by rw [mem_ball_zero_iff, norm_cylProj_fst]; exact y.1.2.2, y.2.2.2⟩

/-- **A germ of homeomorphism which keeps the axis turns once**: let `ψ` be a homeomorphism from a neighbourhood of `(0, z₀)` in
`ℂ × Z` onto an open set of `ℂ × Z'` which carries the axis to the axis and its complement to the complement. On a small box it
lifts to the cylinders, and the lift carries one turn to one turn, in one sense or the other. -/
theorem exists_lift_germ {ψ : OpenPartialHomeomorph (ℂ × Z) (ℂ × Z')} {z₀ : Z} (h0 : ((0 : ℂ), z₀) ∈ ψ.source)
    (hax : ∀ x ∈ ψ.source, (ψ x).1 = 0 ↔ x.1 = 0) :
    ∃ (ε ρ : ℝ) (_ : 0 < ε) (_ : 0 < ρ) (Θ : Box ε z₀ ρ → Ioi (0 : ℝ) × ℝ × Z') (n : ℤ),
      Metric.ball (0 : ℂ) ε ×ˢ Metric.ball z₀ ρ ⊆ ψ.source ∧ Continuous Θ ∧
      (∀ y : Box ε z₀ ρ, cylProj Z y.incl ∈ ψ.source) ∧ (∀ y, cylProj Z' (Θ y) = ψ (cylProj Z y.incl)) ∧
      (n = 1 ∨ n = -1) ∧ ∀ y, Θ (y.shift 1) = cylShift Z' n (Θ y) := by
  -- a box around the image of the point, in the target
  set p' := ψ (0, z₀) with hp'
  have hp0 : p'.1 = 0 := (hax _ h0).2 rfl
  have ht : ψ.target ∈ 𝓝 ((0 : ℂ), p'.2) := by
    have : ((0 : ℂ), p'.2) = p' := Prod.ext hp0.symm rfl
    rw [this]; exact ψ.open_target.mem_nhds (ψ.map_source h0)
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨ε', hε', hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨ρ', hρ', hρv⟩ := Metric.mem_nhds_iff.1 hv
  have hbox' : Metric.ball (0 : ℂ) ε' ×ˢ Metric.ball p'.2 ρ' ⊆ ψ.target := (prod_mono hεu hρv).trans huv
  -- a box in the source whose image is in it
  have hs : ψ.source ∩ ψ ⁻¹' (Metric.ball (0 : ℂ) ε' ×ˢ Metric.ball p'.2 ρ') ∈ 𝓝 ((0 : ℂ), z₀) := by
    refine inter_mem (ψ.open_source.mem_nhds h0) ((ψ.continuousAt h0).preimage_mem_nhds ?_)
    refine (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨?_, Metric.mem_ball_self hρ'⟩
    show (ψ (0, z₀)).1 ∈ _
    rw [← hp', hp0]; exact Metric.mem_ball_self hε'
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hs
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.1 hu
  obtain ⟨ρ, hρ, hρv⟩ := Metric.mem_nhds_iff.1 hv
  have hbox : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball z₀ ρ ⊆
      ψ.source ∩ ψ ⁻¹' (Metric.ball (0 : ℂ) ε' ×ˢ Metric.ball p'.2 ρ') := (prod_mono hεu hρv).trans huv
  have hin : ∀ y : Box ε z₀ ρ, cylProj Z y.incl ∈ ψ.source ∩ ψ ⁻¹' (Metric.ball (0 : ℂ) ε' ×ˢ Metric.ball p'.2 ρ') :=
    fun y => hbox y.cylProj_mem
  have hin' : ∀ y : Box ε' p'.2 ρ', cylProj Z' y.incl ∈ ψ.target := fun y => hbox' y.cylProj_mem
  haveI := Box.contractible (z₀ := z₀) hε hρ
  haveI := Box.contractible (z₀ := p'.2) hε' hρ'
  have hcyl : Continuous (cylProj Z) := isLocalHomeomorph_cylProj.continuous
  have hcyl' : Continuous (cylProj Z') := isLocalHomeomorph_cylProj.continuous
  obtain ⟨Θ, hΘc, hΘ⟩ := exists_lift_cyl (K := Box ε z₀ ρ) (f := fun y => ψ (cylProj Z y.incl))
    (ψ.continuousOn.comp_continuous (hcyl.comp Box.continuous_incl) fun y => (hin y).1)
    fun y h => cylProj_fst_ne_zero _ ((hax _ (hin y).1).1 h)
  obtain ⟨Θ', hΘc', hΘ'⟩ := exists_lift_cyl (K := Box ε' p'.2 ρ') (f := fun y => ψ.symm (cylProj Z' y.incl))
    (ψ.continuousOn_symm.comp_continuous (hcyl'.comp Box.continuous_incl) hin')
    fun y h => cylProj_fst_ne_zero y.incl (by
      have h1 := (hax _ (ψ.map_target (hin' y))).2 h
      rwa [ψ.right_inv (hin' y)] at h1)
  -- the lift takes its values in the second box
  have hr : ∀ y, ((Θ y).1 : ℝ) < ε' ∧ (Θ y).2.2 ∈ Metric.ball p'.2 ρ' := fun y => by
    have h1 := (hin y).2
    rw [mem_preimage, ← hΘ y] at h1
    exact ⟨by have := h1.1; rwa [mem_ball_zero_iff, norm_cylProj_fst] at this, h1.2⟩
  let Ξ : Box ε z₀ ρ → Box ε' p'.2 ρ' := fun y =>
    (⟨(Θ y).1, (Θ y).1.2, (hr y).1⟩, (Θ y).2.1, ⟨(Θ y).2.2, (hr y).2⟩)
  have hΞ : ∀ y, (Ξ y).incl = Θ y := fun y => rfl
  have hΞc : Continuous Ξ :=
    ((continuous_subtype_val.comp (continuous_fst.comp hΘc)).subtype_mk _).prodMk
      ((continuous_fst.comp (continuous_snd.comp hΘc)).prodMk
        ((continuous_snd.comp (continuous_snd.comp hΘc)).subtype_mk _))
  obtain ⟨n, hn⟩ := exists_shift_eq (a := Θ) (b := fun y => Θ (y.shift 1)) hΘc (hΘc.comp (Box.continuous_shift 1)) fun y => by
    rw [hΘ, hΘ, Box.incl_shift, cylProj_eq_iff.2 ⟨1, rfl⟩]
  obtain ⟨n', hn'⟩ := exists_shift_eq (a := Θ') (b := fun y => Θ' (y.shift 1)) hΘc' (hΘc'.comp (Box.continuous_shift 1)) fun y => by
    rw [hΘ', hΘ', Box.incl_shift, cylProj_eq_iff.2 ⟨1, rfl⟩]
  obtain ⟨N, hN⟩ := exists_shift_eq (a := Box.incl) (b := fun y => Θ' (Ξ y)) Box.continuous_incl (hΘc'.comp hΞc) fun y => by
    rw [hΘ', hΞ, hΘ, ψ.left_inv (hin y).1]
  have hadd : ∀ (W : Type _) (a b : ℤ) (y : Ioi (0 : ℝ) × ℝ × W), cylShift W a (cylShift W b y) = cylShift W (b + a) y :=
    fun W a b y => by simp only [cylShift]; push_cast; rw [add_assoc]
  have hsadd : ∀ (a b : ℤ) (y : Box ε' p'.2 ρ'), (y.shift b).shift a = y.shift (b + a) := fun a b y => by
    simp only [Box.shift]; push_cast; rw [add_assoc]
  have hs0 : ∀ y : Box ε' p'.2 ρ', y.shift 0 = y := fun y => by simp [Box.shift]
  have hc0 : ∀ y : Ioi (0 : ℝ) × ℝ × Z, cylShift Z 0 y = y := fun y => by simp [cylShift]
  have hpow : ∀ (j : ℤ) (y : Box ε' p'.2 ρ'), Θ' (y.shift j) = cylShift Z (j * n') (Θ' y) := fun j => by
    induction j using Int.induction_on with
    | zero => intro y; rw [hs0, zero_mul, hc0]
    | succ k ih => intro y; rw [← hsadd, hn', ih, hadd]; congr 1; ring
    | pred k ih =>
      intro y
      have h1 := hn' (y.shift (-(k : ℤ) - 1))
      simp only [hsadd, sub_add_cancel] at h1
      rw [ih] at h1
      have h2 := congrArg (cylShift Z (-n')) h1
      rw [hadd, hadd, add_neg_cancel, hc0] at h2
      rw [← h2]; congr 1; ring
  obtain ⟨y₀⟩ : Nonempty (Box ε z₀ ρ) := inferInstance
  have hunit : n * n' = 1 := by
    have h1 : Ξ (y₀.shift 1) = (Ξ y₀).shift n := by
      have h2 := hn y₀
      refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ (Subtype.ext ?_))
      · exact congrArg (fun v => (v.1 : ℝ)) h2
      · exact congrArg (fun v => v.2.1) h2
      · exact congrArg (fun v => v.2.2) h2
    have h2 := hN (y₀.shift 1)
    rw [h1, hpow, hN y₀, Box.incl_shift, hadd, hadd] at h2
    have h3 := congrArg (fun v => v.2.1) h2
    simp only [cylShift] at h3
    have h4 : ((N + n * n' : ℤ) : ℝ) = ((1 + N : ℤ) : ℝ) := by linarith
    have h5 : N + n * n' = 1 + N := by exact_mod_cast h4
    linarith
  refine ⟨ε, ρ, hε, hρ, Θ, n, hbox.trans inter_subset_left, hΘc, fun y => (hin y).1, hΘ, ?_, hn⟩
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hunit)

end Box

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz)
open Module

section Dev

variable {d : ℕ} {P : Submodule ℝ (𝕄 d)}

/-- The direction `σ` of `S(V/P)` is the one of the vector `v`. -/
def Points (σ : Dir P) (v : 𝕄 d) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (Submodule.Quotient.mk v : 𝕄 d ⧸ P) = c • (σ : 𝕄 d ⧸ P)

/-- A vector has one direction. -/
theorem Points.unique {σ σ' : Dir P} {v : 𝕄 d} (h : Points σ v) (h' : Points σ' v) : σ = σ' := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨c', hc', h'⟩ := h'
  refine ray_ext (c := c⁻¹ * c') (mul_pos (inv_pos.2 hc) hc') ?_
  rw [mul_smul, ← h', h, inv_smul_smul₀ hc.ne']

theorem Points.notMem {σ : Dir P} {v : 𝕄 d} (h : Points σ v) : v ∉ P := fun hv => by
  obtain ⟨c, hc, h⟩ := h
  rw [(Submodule.Quotient.mk_eq_zero P).2 hv] at h
  exact smul_ne_zero hc.ne' (raySphere_ne_zero σ) h.symm

theorem exists_points {v : 𝕄 d} (hv : v ∉ P) : ∃ σ : Dir P, Points σ v := by
  have h0 : (Submodule.Quotient.mk v : 𝕄 d ⧸ P) ≠ 0 := fun h => hv ((Submodule.Quotient.mk_eq_zero P).1 h)
  have h1 : ‖(Submodule.Quotient.mk v : 𝕄 d ⧸ P)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  exact ⟨⟨‖(Submodule.Quotient.mk v : 𝕄 d ⧸ P)‖⁻¹ • Submodule.Quotient.mk v,
    mem_sphere_zero_iff_norm.2 (norm_inv_smul_self h0)⟩, _, norm_pos_iff.2 h0, (smul_inv_smul₀ h1 _).symm⟩

theorem Points.smul {σ : Dir P} {v : 𝕄 d} (h : Points σ v) (A : fixer P) : Points (A • σ) (A.1.1 v) := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨b, hb, h1⟩ := linRaySmul_eq_iff.1 (rfl : linRaySmul (fixer.tangent A) σ = _)
  refine ⟨c * b, mul_pos hc hb, ?_⟩
  rw [← fixer.tangent_mk, h, map_smul, h1, smul_smul]; rfl

/-- Positive multiples modulo `P` have the same direction. -/
theorem Points.of_eq {σ : Dir P} {v w : 𝕄 d} (h : Points σ v) {c : ℝ} (hc : 0 < c)
    (hw : (Submodule.Quotient.mk w : 𝕄 d ⧸ P) = c • Submodule.Quotient.mk v) : Points σ w := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨c * b, mul_pos hc hb, by rw [hw, h, smul_smul]⟩

variable (P) in
/-- **Developing data of the circle of a sheet**: the universal covering `E : ℝ → L` of a circle with a
`(Γ_P, S(V/P))`-structure, a developing map `δ`, its holonomy `A ∈ Γ_P`, and a continuous lift `u` of `δ` to `ℝ^{1,d}` with
`u(θ + 1) = A u(θ)`. -/
structure SheetDev (L : Type*) [TopologicalSpace L] [ChartedSpace (Dir P) L] where
  /-- the universal covering -/
  E : ℝ → L
  periodic : IsPeriodicCover E
  /-- the developing map -/
  δ : ℝ → Dir P
  dev : ∀ θ, ∃ a : fixer P, ∀ᶠ t in 𝓝 θ, δ t = a • chartAt (Dir P) (E θ) (E t)
  /-- the holonomy -/
  A : fixer P
  /-- the lift -/
  u : ℝ → 𝕄 d
  continuous_u : Continuous u
  points : ∀ θ, Points (δ θ) (u θ)
  add_one : ∀ θ, u (θ + 1) = A.1.1 (u θ)

namespace SheetDev

variable {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] (Δ : SheetDev P L)

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_δ : IsLocalHomeomorph Δ.δ := by
  have h1 : IsLocalHomeomorph Δ.E := Δ.periodic.isCoveringMap.isLocalHomeomorph
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  refine IsLocalHomeomorphOn.mk _ _ fun θ _ => ?_
  obtain ⟨a, ha⟩ := Δ.dev θ
  obtain ⟨e, he, hee⟩ := h1 θ
  obtain ⟨O, hO, hOo, hθ⟩ := mem_nhds_iff.1 ha
  let c := chartAt (Dir P) (Δ.E θ)
  refine ⟨((e.trans c).transHomeomorph (Homeomorph.smul a)).restrOpen O hOo, ⟨⟨he, ?_⟩, hθ⟩, fun t ht => ?_⟩
  · show e θ ∈ c.source
    rw [← hee]; exact mem_chart_source _ _
  · rw [hO ht.2]
    show a • c (Δ.E t) = a • c (e t)
    rw [hee]

theorem δ_add_one (θ : ℝ) : Δ.δ (θ + 1) = Δ.A • Δ.δ θ :=
  (Δ.points _).unique (by rw [Δ.add_one]; exact (Δ.points θ).smul Δ.A)

/-- After `n` turns the lift is followed by `Aⁿ`. -/
theorem u_add_int (n : ℤ) (θ : ℝ) : Δ.u (θ + n) = (Δ.A ^ n).1.1 (Δ.u θ) := by
  induction n using Int.induction_on generalizing θ with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, Δ.add_one, ih, add_comm (k : ℤ) 1, zpow_one_add]; rfl
  | pred k ih =>
    have h := Δ.add_one (θ + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show θ + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring, ih] at h
    have h2 : Δ.A.1.1 ((Δ.A ^ (-(k : ℤ) - 1)).1.1 (Δ.u θ)) = (Δ.A ^ (-(k : ℤ))).1.1 (Δ.u θ) := by
      have : Δ.A * Δ.A ^ (-(k : ℤ) - 1) = Δ.A ^ (-(k : ℤ)) := by rw [← zpow_one_add]; congr 1; ring
      rw [← this]; rfl
    exact Δ.A.1.1.injective (h.symm.trans h2.symm)

/-- The developing map of the model along `P` over the circle is a local homeomorphism. -/
theorem isLocalHomeomorph_leafDev : IsLocalHomeomorph (leafDev P Δ.u) := by
  have hq : Continuous fun v : 𝕄 d => (Submodule.Quotient.mk v : 𝕄 d ⧸ P) := continuous_quot_mk
  have hne : ∀ θ, (Submodule.Quotient.mk (Δ.u θ) : 𝕄 d ⧸ P) ≠ 0 := fun θ h =>
    (Δ.points θ).notMem ((Submodule.Quotient.mk_eq_zero P).1 h)
  have hd : ∀ θ, ((Δ.δ θ : Dir P) : 𝕄 d ⧸ P) =
      ‖(Submodule.Quotient.mk (Δ.u θ) : 𝕄 d ⧸ P)‖⁻¹ • Submodule.Quotient.mk (Δ.u θ) := fun θ => by
    obtain ⟨c, hc, h⟩ := Δ.points θ
    rw [h, norm_smul, norm_raySphere, mul_one, Real.norm_of_nonneg hc.le, inv_smul_smul₀ hc.ne']
  have h := isLocalHomeomorph_polar (V := 𝕄 d ⧸ P) (w := fun θ => Submodule.Quotient.mk (Δ.u θ)) (d := Δ.δ)
    (hq.comp Δ.continuous_u) hne Δ.isLocalHomeomorph_δ hd
  exact isLocalHomeomorph_add_smul P P.mkQ (Submodule.mkQ_surjective _)
    (fun v => Submodule.Quotient.mk_eq_zero _) Δ.continuous_u h

end SheetDev

end Dev

section Exists

variable {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L]
  [HasGroupoid L (gxGroupoid (fixer P) (Dir P))]

/-- **The circle of every sheet has developing data.** -/
theorem nonempty_sheetDev (hP : finrank ℝ P = m + 1) (hC : IsCircle L) : Nonempty (SheetDev P L) := by
  obtain ⟨R⟩ := nonempty_reading hP
  obtain ⟨Δ⟩ := (R.circle hC).nonempty_devData
  have hpt : ∀ (σ : Dir P) (w : 𝕄 2), tpMk R.p w ≠ 0 → dirOf R.p w = R.dir σ → Points σ (R.F (w, 0)) := by
    intro σ w hw h
    have h1 : 0 < ‖tpMk R.p w‖ := norm_pos_iff.2 hw
    have h2 : 0 < ‖R.quot σ‖ := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ))
    refine ⟨‖tpMk R.p w‖ * ‖R.quot σ‖⁻¹, mul_pos h1 (inv_pos.2 h2), R.quot.injective ?_⟩
    have h3 : ((R.dir σ : Link R.p) : TpHS R.p) = ‖R.quot σ‖⁻¹ • R.quot σ := rfl
    have h4 := congrArg (Subtype.val) h
    rw [coe_dirOf _ hw, h3] at h4
    rw [R.quot_mk, map_smul, mul_smul, ← h4, smul_inv_smul₀ h1.ne']
  refine ⟨⟨Δ.E, Δ.periodic, fun θ => R.dir.symm (Δ.d θ), fun θ => ?_, R.grp.symm Δ.hol, fun θ => R.F (Δ.vlift θ, 0),
    R.F.homeo.continuous.comp (Δ.continuous_vlift.prodMk continuous_const), fun θ => ?_, fun θ => ?_⟩⟩
  · obtain ⟨a, ha⟩ := Δ.dev θ
    refine ⟨R.grp.symm a, ha.mono fun t ht => ?_⟩
    rw [Homeomorph.symm_apply_eq, Reading.dir_smul, MulEquiv.apply_symm_apply, ht]; rfl
  · exact hpt _ _ (Δ.tpMk_vlift_ne θ) (by rw [Homeomorph.apply_symm_apply]; exact Δ.dirOf_vlift θ)
  · rw [R.grp_apply, MulEquiv.apply_symm_apply, Δ.vlift_add_one]

omit [ChartedSpace (Dir P) L] [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] [TopologicalSpace L] in
/-- **An element of `Γ_P` which is not `1` fixes exactly `P`**, `P` of codimension `2`. -/
theorem mem_of_fixed (hP : finrank ℝ P = m + 1) {A : fixer P} (hA : A ≠ 1) {v : 𝕄 (2 + m)} (hv : A.1.1 v = v) :
    v ∈ P := by
  obtain ⟨R⟩ := nonempty_reading hP
  obtain ⟨⟨a, b⟩, rfl⟩ := R.F.exists_apply_eq v
  rw [R.grp_apply] at hv
  have h1 : (R.grp A).1.1 a = a := congrArg Prod.fst (R.F.toEquiv.injective hv)
  obtain ⟨c, hc⟩ := GammaP.eq_smul_of_apply_eq_self (fun h => hA (R.grp.injective (h.trans (map_one _).symm))) h1
  have h2 : R.F (a, b) ∈ R.F.leaf (ℝ ∙ (R.p : 𝕄 2)) :=
    R.F.apply_mem_leaf.2 (Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩)
  exact R.leaf_eq.le h2

end Exists

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

section Germ

/-- An isometry is its linear part, up to a translation. -/
theorem isom_smul_eq {d : ℕ} (g : 𝐈 d) (v w : 𝕄 d) : g • (v + w) = g • v + (linearPart g).1 w := by
  have h := Causal.Flat.isom_sub (g : 𝕄 d ≃ᵃ[ℝ] 𝕄 d) v (v + w)
  rw [add_sub_cancel_left] at h
  rw [Causal.Flat.isom_smul_def, Causal.Flat.isom_smul_def, Causal.Flat.linearPart_apply, ← h]; abel

variable {m : ℕ} {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
  [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L']

/-- A homeomorphism `ℝ → ℝ` with `h(θ + 1) = h(θ) ± 1`, from a locally injective continuous map. -/
theorem exists_homeo_of_locally_injOn {h : ℝ → ℝ} (hc : Continuous h) (hi : ∀ s, ∃ U ∈ 𝓝 s, InjOn h U)
    {n : ℤ} (hn : n = 1 ∨ n = -1) (h1 : ∀ θ, h (θ + 1) = h θ + n) : ∃ H : ℝ ≃ₜ ℝ, ∀ θ, H θ = h θ := by
  have hinj := FlatCones.injective_of_locally_injOn hc hi
  have hint : ∀ (k : ℤ) θ, h (θ + k) = h θ + k * n := fun k θ => by
    have h2 : Function.Periodic (fun θ => h θ - θ * n) 1 := fun θ => by simp only [h1]; ring
    have h3 := h2.int_mul k θ
    simp only [mul_one] at h3
    linarith
  have hnn : (n : ℝ) * n = 1 := by rcases hn with rfl | rfl <;> norm_num
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨k, hk⟩ := exists_int_gt |y - h 0|
    have e1 : h ((k * n : ℤ) : ℝ) = h 0 + k := by
      have := hint (k * n) 0; rw [zero_add] at this; rw [this]; push_cast; linear_combination (k : ℝ) * hnn
    have e2 : h ((-(k * n) : ℤ) : ℝ) = h 0 - k := by
      have := hint (-(k * n)) 0; rw [zero_add] at this; rw [this]; push_cast; linear_combination -(k : ℝ) * hnn
    have h3 := abs_lt.1 hk
    have hy : y ∈ uIcc (h ((-(k * n) : ℤ) : ℝ)) (h ((k * n : ℤ) : ℝ)) := by
      rw [e1, e2, mem_uIcc]; left; constructor <;> linarith
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn hy
    exact ⟨s, hs⟩
  rcases hc.strictMono_of_inj hinj with hm | hm
  · exact ⟨(hm.orderIsoOfSurjective _ hsurj).toHomeomorph, fun _ => rfl⟩
  · have hs' : Function.Surjective fun θ => -h θ := fun y => by
      obtain ⟨s, hs⟩ := hsurj (-y); exact ⟨s, by simp [hs]⟩
    exact ⟨((show StrictMono fun θ => -h θ from fun a b hab => neg_lt_neg (hm hab)).orderIsoOfSurjective _
      hs').toHomeomorph.trans (Homeomorph.neg ℝ), fun θ => neg_neg _⟩

/-- The lift of an isomorphism of germs is read by one isometry `g` of `ℝ^{1,2+m}`, which carries the holonomy of the first
model to that of the second, or to its inverse. -/
theorem exists_isom_of_germ (Δ : SheetDev P L)
    (Δ' : SheetDev P' L') {ψ : OpenPartialHomeomorph (ℂ × P) (ℂ × P')} {v₀ : P} (h0 : ((0 : ℂ), v₀) ∈ ψ.source)
    (hax : ∀ x ∈ ψ.source, (ψ x).1 = 0 ↔ x.1 = 0)
    (hψ : ∀ e ∈ cylCharts (leafDev P Δ.u), ∀ e' ∈ cylCharts (leafDev P' Δ'.u), ∀ x ∈ ψ.source, x ∈ e.source →
      ψ x ∈ e'.source → ∃ g : 𝐈 (2 + m), ∀ᶠ z in 𝓝 x, e' (ψ z) = g • e z) :
    ∃ (ε ρ : ℝ) (_ : 0 < ε) (_ : 0 < ρ) (Θ : Box ε v₀ ρ → Ioi (0 : ℝ) × ℝ × P') (n : ℤ) (g : 𝐈 (2 + m)),
      Metric.ball (0 : ℂ) ε ×ˢ Metric.ball v₀ ρ ⊆ ψ.source ∧ Continuous Θ ∧
      (∀ y, cylProj P' (Θ y) = ψ (cylProj P y.incl)) ∧ (n = 1 ∨ n = -1) ∧ (∀ y, Θ (y.shift 1) = cylShift P' n (Θ y)) ∧
      (∀ y, leafDev P' Δ'.u (Θ y) = g • leafDev P Δ.u y.incl) ∧
      ∀ x : 𝕄 (2 + m), g • toIsom Δ.A.1 • x = toIsom (Δ'.A ^ n).1 • g • x := by
  obtain ⟨ε, ρ, hε, hρ, Θ, n, hbox, hΘc, hin, hΘ, hn, hΘs⟩ := exists_lift_germ h0 hax
  have hD := Δ.isLocalHomeomorph_leafDev
  have hD' := Δ'.isLocalHomeomorph_leafDev
  haveI := Box.contractible (z₀ := v₀) hε hρ
  -- one isometry reads the lift in the developing maps
  have hDi : IsLocalHomeomorph fun y : Box ε v₀ ρ => leafDev P Δ.u y.incl :=
    hD.comp Box.isOpenEmbedding_incl.isLocalHomeomorph
  obtain ⟨g, hg⟩ : ∃ g : 𝐈 (2 + m), ∀ y, leafDev P' Δ'.u (Θ y) = g • leafDev P Δ.u y.incl := by
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := 𝐈 (2 + m)) (O := univ) (S := univ)
      (f := fun y : Box ε v₀ ρ => leafDev P Δ.u y.incl) (F := fun y => leafDev P' Δ'.u (Θ y)) isOpen_univ
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hDi) isPreconnected_univ subset_rfl fun y _ => by
        obtain ⟨e, he, hye, hev⟩ := exists_mem_cylCharts_eventually hD y.incl
        obtain ⟨e', he', hye', hev'⟩ := exists_mem_cylCharts_eventually hD' (Θ y)
        obtain ⟨g, hg⟩ := hψ e he e' he' _ (hin y) hye (by rw [← hΘ]; exact hye')
        refine ⟨g, ?_⟩
        have hc : Continuous fun y : Box ε v₀ ρ => cylProj P y.incl :=
          isLocalHomeomorph_cylProj.continuous.comp Box.continuous_incl
        filter_upwards [Box.continuous_incl.continuousAt.eventually hev, hΘc.continuousAt.eventually hev',
          hc.continuousAt.eventually hg] with z h1 h2 h3
        rw [← h1, ← h2, hΘ, h3]
    exact ⟨g, fun y => hg y (mem_univ _)⟩
  -- the isometry commutes with the holonomies
  have hcomm : ∀ x : 𝕄 (2 + m), g • toIsom Δ.A.1 • x = toIsom (Δ'.A ^ n).1 • g • x := by
    have h1 := IsRigidAction.smul_eq_of_eqOn (g := g * toIsom Δ.A.1) (h := toIsom (Δ'.A ^ n).1 * g)
      (U := range fun y : Box ε v₀ ρ => leafDev P Δ.u y.incl) hDi.isOpenMap.isOpen_range (range_nonempty _) (by
        rintro _ ⟨y, rfl⟩
        show (g * toIsom Δ.A.1) • leafDev P Δ.u y.incl = (toIsom (Δ'.A ^ n).1 * g) • leafDev P Δ.u y.incl
        rw [mul_smul, mul_smul, ← hg, ← leafDev_add_one Δ.A Δ.add_one]
        have h2 : leafDev P Δ.u (y.shift 1).incl = leafDev P Δ.u (y.incl.1, y.incl.2.1 + 1, y.incl.2.2) := by
          rw [Box.incl_shift]; simp [cylShift]
        refine (congrArg (g • ·) h2.symm).trans ?_
        show g • leafDev P Δ.u (y.shift 1).incl = _
        rw [← hg, hΘs, toIsom_smul]
        simp only [leafDev, cylShift]
        rw [Δ'.u_add_int, map_add, map_smul, (Δ'.A ^ n).2 _ (Θ y).2.2.2])
    intro x
    have := h1 x
    rwa [mul_smul, mul_smul] at this
  exact ⟨ε, ρ, hε, hρ, Θ, n, g, hbox, hΘc, hΘ, hn, hΘs, hg, hcomm⟩

/-- **The isometry carries the sheet into the sheet.** If the holonomy `A'` is not `1`, the points of `g P` are fixed by `A'^{±1}`, so
they are in `P'`. If it is `1`, the lift `u'` has period `1`, it is bounded, and the image of `v + r u(0)` tends to the image of
`v` when `r → 0`. -/
theorem isom_smul_mem_of_germ (hP' : finrank ℝ P' = m + 1) (Δ : SheetDev P L) (Δ' : SheetDev P' L')
    {ψ : OpenPartialHomeomorph (ℂ × P) (ℂ × P')} {v₀ : P} (hax : ∀ x ∈ ψ.source, (ψ x).1 = 0 ↔ x.1 = 0) {ε ρ : ℝ}
    (hε : 0 < ε) {Θ : Box ε v₀ ρ → Ioi (0 : ℝ) × ℝ × P'} {n : ℤ} {g : 𝐈 (2 + m)}
    (hbox : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball v₀ ρ ⊆ ψ.source)
    (hΘ : ∀ y, cylProj P' (Θ y) = ψ (cylProj P y.incl)) (hn : n = 1 ∨ n = -1)
    (hg : ∀ y, leafDev P' Δ'.u (Θ y) = g • leafDev P Δ.u y.incl)
    (hcomm : ∀ x : 𝕄 (2 + m), g • toIsom Δ.A.1 • x = toIsom (Δ'.A ^ n).1 • g • x) {z : P}
    (hz : z ∈ Metric.ball v₀ ρ) : g • (z : 𝕄 (2 + m)) ∈ P' := by
  by_cases hA : Δ'.A = 1
  · -- the lift `u'` has period `1`, so it is bounded
    have hper : Function.Periodic Δ'.u 1 := fun θ => by rw [Δ'.add_one, hA]; rfl
    obtain ⟨K, hK⟩ := (hper.isBounded_of_continuous one_ne_zero Δ'.continuous_u).exists_norm_le
    have hψc : ContinuousAt ψ ((0 : ℂ), z) := ψ.continuousAt (hbox ⟨Metric.mem_ball_self hε, hz⟩)
    have hψ0 : (ψ ((0 : ℂ), z)).1 = 0 := (hax _ (hbox ⟨Metric.mem_ball_self hε, hz⟩)).2 rfl
    -- the curve `r ↦ (r, 0, z)`
    let y : ℕ → Box ε v₀ ρ := fun k => (⟨ε / (k + 2), by positivity, div_lt_self hε (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])⟩,
      0, ⟨z, hz⟩)
    have hr : Tendsto (fun k : ℕ => ε / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hyc : Tendsto (fun k => cylProj P (y k).incl) atTop (𝓝 ((0 : ℂ), z)) := by
      refine Tendsto.prodMk_nhds ?_ tendsto_const_nhds
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      refine hr.congr fun k => ?_
      exact (norm_cylProj_fst (y k).incl).symm
    have hlim := hψc.tendsto.comp hyc
    have hr' : Tendsto (fun k => ((Θ (y k)).1 : ℝ)) atTop (𝓝 0) := by
      have h1 := (continuous_norm.comp continuous_fst).continuousAt.tendsto.comp hlim
      have h2 : ‖(ψ ((0 : ℂ), z)).1‖ = 0 := by rw [hψ0, norm_zero]
      simp only [Function.comp_def] at h1
      rw [h2] at h1
      refine h1.congr fun k => ?_
      rw [← hΘ, norm_cylProj_fst]
    have hv' : Tendsto (fun k => ((Θ (y k)).2.2 : 𝕄 (2 + m))) atTop (𝓝 ((ψ ((0 : ℂ), z)).2 : 𝕄 (2 + m))) := by
      have h1 := (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
      refine h1.congr fun k => ?_
      show ((ψ (cylProj P (y k).incl)).2 : 𝕄 (2 + m)) = _
      rw [← hΘ]; rfl
    have hL : Tendsto (fun k => leafDev P' Δ'.u (Θ (y k))) atTop (𝓝 ((ψ ((0 : ℂ), z)).2 : 𝕄 (2 + m))) := by
      have h1 : Tendsto (fun k => ((Θ (y k)).1 : ℝ) • Δ'.u (Θ (y k)).2.1) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => ?_) (by simpa using hr'.mul_const K)
        rw [norm_smul, Real.norm_of_nonneg (Θ (y k)).1.2.le]
        exact mul_le_mul_of_nonneg_left (hK _ (mem_range_self _)) (Θ (y k)).1.2.le
      have h2 := hv'.add h1
      rw [add_zero] at h2
      exact h2
    have hRlim : Tendsto (fun k => leafDev P' Δ'.u (Θ (y k))) atTop (𝓝 (g • (z : 𝕄 (2 + m)))) := by
      have h1 : Tendsto (fun k : ℕ => (z : 𝕄 (2 + m)) + (ε / ((k : ℝ) + 2)) • Δ.u 0) atTop (𝓝 (z : 𝕄 (2 + m))) := by
        have := (hr.smul_const (Δ.u 0)).const_add (z : 𝕄 (2 + m))
        rwa [zero_smul, add_zero] at this
      have h2 := (continuous_const_smul g).continuousAt.tendsto.comp h1
      refine h2.congr fun k => ?_
      rw [hg]; rfl
    rw [tendsto_nhds_unique hRlim hL]
    exact (ψ ((0 : ℂ), z)).2.2
  · have hAn : Δ'.A ^ n ≠ 1 := by
      rcases hn with rfl | rfl
      · rwa [zpow_one]
      · rw [zpow_neg_one]; exact fun h => hA (inv_eq_one.1 h)
    refine mem_of_fixed hP' hAn ?_
    have h1 := hcomm (z : 𝕄 (2 + m))
    have h2 : toIsom Δ.A.1 • (z : 𝕄 (2 + m)) = z := Δ.A.2 _ z.2
    rw [h2] at h1
    exact h1.symm

/-- **An isomorphism of germs of two models at points of their sheets comes from an isomorphism of the circles.** Let `Δ`, `Δ'`
be developing data of circles of two sheets `P`, `P'`, and `ψ` a homeomorphism from a neighbourhood of `(0, v₀)` in `ℂ × P`
onto an open set of `ℂ × P'`, which carries sheet to sheet, and off them is an isomorphism for the structures developed by
`v + r u(θ)` and `v + r u'(θ)`. There are `G ∈ SO₀(1, 2 + m)` with `G P = P'` and a homeomorphism `h` of `ℝ`, with
`h(θ + 1) = h(θ) ± 1`, such that `G u(θ)` and `u'(h(θ))` have the same direction modulo `P'`, for every `θ`. -/
theorem exists_isometry_of_germ (hP : finrank ℝ P = m + 1) (hP' : finrank ℝ P' = m + 1) (Δ : SheetDev P L)
    (Δ' : SheetDev P' L') {ψ : OpenPartialHomeomorph (ℂ × P) (ℂ × P')} {v₀ : P} (h0 : ((0 : ℂ), v₀) ∈ ψ.source)
    (hax : ∀ x ∈ ψ.source, (ψ x).1 = 0 ↔ x.1 = 0)
    (hψ : ∀ e ∈ cylCharts (leafDev P Δ.u), ∀ e' ∈ cylCharts (leafDev P' Δ'.u), ∀ x ∈ ψ.source, x ∈ e.source →
      ψ x ∈ e'.source → ∃ g : 𝐈 (2 + m), ∀ᶠ z in 𝓝 x, e' (ψ z) = g • e z) :
    ∃ (G : lorentz (2 + m)) (h : ℝ ≃ₜ ℝ) (n : ℤ), P.map (G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P' ∧
      (n = 1 ∨ n = -1) ∧ (∀ θ, h (θ + 1) = h θ + n) ∧ ∀ θ, Points (Δ'.δ (h θ)) (G.1 (Δ.u θ)) := by
  obtain ⟨ε, ρ, hε, hρ, Θ, n, g, hbox, hΘc, hΘ, hn, hΘs, hg, hcomm⟩ := exists_isom_of_germ Δ Δ' h0 hax hψ
  have hPP : ∀ z ∈ Metric.ball v₀ ρ, g • (z : 𝕄 (2 + m)) ∈ P' := fun z hz =>
    isom_smul_mem_of_germ hP' Δ Δ' hax hε hbox hΘ hn hg hcomm hz
  set G : lorentz (2 + m) := linearPart g with hG
  -- the linear part carries `P` onto `P'`
  have hGP : P.map (G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P' := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      by_cases hw0 : w = 0
      · rw [hw0, map_zero]; exact P'.zero_mem
      have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      set t : ℝ := ρ / (2 * ‖w‖) with ht
      have ht0 : 0 < t := by positivity
      have h1 := hPP (v₀ + t • ⟨w, hw⟩) (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
        show t * ‖w‖ < ρ
        rw [ht]; field_simp; linarith)
      have h2 := hPP v₀ (Metric.mem_ball_self hρ)
      have h3 : g • ((v₀ + t • (⟨w, hw⟩ : P) : P) : 𝕄 (2 + m)) = g • (v₀ : 𝕄 (2 + m)) + t • G.1 w := by
        have := isom_smul_eq g (v₀ : 𝕄 (2 + m)) (t • w)
        rw [map_smul] at this
        exact this
      rw [h3] at h1
      have h4 := P'.sub_mem h1 h2
      rw [add_sub_cancel_left] at h4
      exact (P'.smul_mem_iff ht0.ne').1 h4
    · rw [hP', ← hP]; exact LinearEquiv.finrank_map_eq G.1 P
  -- the directions
  let r₀ : Ioo (0 : ℝ) ε := ⟨ε / 2, by positivity, half_lt_self hε⟩
  let y : ℝ → Box ε v₀ ρ := fun θ => (r₀, θ, ⟨v₀, Metric.mem_ball_self hρ⟩)
  have hyc : Continuous y := by fun_prop
  have hdir : ∀ θ, Points (Δ'.δ (Θ (y θ)).2.1) (G.1 (Δ.u θ)) := fun θ => by
    have h1 := hg (y θ)
    have h2 : g • leafDev P Δ.u (y θ).incl = g • (v₀ : 𝕄 (2 + m)) + (ε / 2) • G.1 (Δ.u θ) := by
      have := isom_smul_eq g (v₀ : 𝕄 (2 + m)) ((ε / 2) • Δ.u θ)
      rw [map_smul] at this
      exact this
    have h3 : (Submodule.Quotient.mk (G.1 (Δ.u θ)) : 𝕄 (2 + m) ⧸ P') =
        ((ε / 2)⁻¹ * ((Θ (y θ)).1 : ℝ)) • Submodule.Quotient.mk (Δ'.u (Θ (y θ)).2.1) := by
      have h4 := congrArg (fun v => (Submodule.Quotient.mk v : 𝕄 (2 + m) ⧸ P')) (h1.trans h2)
      simp only [leafDev, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul] at h4
      rw [(Submodule.Quotient.mk_eq_zero P').2 (Θ (y θ)).2.2.2,
        (Submodule.Quotient.mk_eq_zero P').2 (hPP v₀ (Metric.mem_ball_self hρ)), zero_add, zero_add] at h4
      rw [mul_smul, h4, inv_smul_smul₀ (by positivity)]
    exact (Δ'.points _).of_eq (mul_pos (by positivity) (Θ (y θ)).1.2) h3
  have hhc : Continuous fun θ => (Θ (y θ)).2.1 := continuous_fst.comp (continuous_snd.comp (hΘc.comp hyc))
  have hh1 : ∀ θ, (Θ (y (θ + 1))).2.1 = (Θ (y θ)).2.1 + n := fun θ => by
    have h1 : y (θ + 1) = (y θ).shift 1 := by simp [y, Box.shift]
    rw [h1, hΘs]; rfl
  obtain ⟨H, hH⟩ := exists_homeo_of_locally_injOn hhc (fun s => by
    obtain ⟨e, hse, he⟩ := Δ.isLocalHomeomorph_δ s
    refine ⟨e.source, e.open_source.mem_nhds hse, fun a ha b hb hab => e.injOn ha hb ?_⟩
    rw [← he]
    have h1 := hdir a
    have h2 := hdir b
    simp only at hab
    rw [hab] at h1
    obtain ⟨c, hc, h3⟩ := h1
    obtain ⟨c', hc', h4⟩ := h2
    -- `G (c' u(a) − c u(b)) ∈ P'`
    have h5 : c' • Δ.u a - c • Δ.u b ∈ P := by
      have h6 : G.1 (c' • Δ.u a - c • Δ.u b) ∈ P' := by
        refine (Submodule.Quotient.mk_eq_zero P').1 ?_
        rw [map_sub, map_smul, map_smul, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
          Submodule.Quotient.mk_smul, h3, h4, smul_comm, sub_self]
      rw [← hGP] at h6
      obtain ⟨w, hw, h7⟩ := h6
      rwa [← G.1.injective h7]
    refine ((Δ.points a).unique (((Δ.points b).of_eq (c := c'⁻¹ * c) (mul_pos (inv_pos.2 hc') hc) ?_)))
    have h6 := (Submodule.Quotient.mk_eq_zero P).2 h5
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_eq_zero] at h6
    rw [mul_smul, ← h6, inv_smul_smul₀ hc'.ne']) hn hh1
  exact ⟨G, H, n, hGP, hn, fun θ => by rw [hH, hH, hh1], fun θ => by rw [hH]; exact hdir θ⟩

end Germ

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

section SheetIso

section Dir

variable {d : ℕ} {P P' : Submodule ℝ (𝕄 d)} (G : lorentz d) (h : P.map (G.1 : 𝕄 d →ₗ[ℝ] 𝕄 d) = P')

/-- **An isometry which carries `P` to `P'` carries the directions at `P` to the directions at `P'`.** -/
def dirMap : Dir P ≃ₜ Dir P' := raySphereHomeomorph (Submodule.Quotient.equiv P P' G.1 h)

theorem Points.map {σ : Dir P} {v : 𝕄 d} (hv : Points σ v) : Points (dirMap G h σ) (G.1 v) := by
  obtain ⟨c, hc, hv⟩ := hv
  have h1 : 0 < ‖Submodule.Quotient.equiv P P' G.1 h σ‖ :=
    norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ))
  refine ⟨c * ‖Submodule.Quotient.equiv P P' G.1 h σ‖, mul_pos hc h1, ?_⟩
  have h2 : ((dirMap G h σ : Dir P') : 𝕄 d ⧸ P') = ‖Submodule.Quotient.equiv P P' G.1 h σ‖⁻¹ •
    Submodule.Quotient.equiv P P' G.1 h σ := rfl
  have h3 : (Submodule.Quotient.mk (G.1 v) : 𝕄 d ⧸ P') = Submodule.Quotient.equiv P P' G.1 h (Submodule.Quotient.mk v) := rfl
  rw [h3, hv, map_smul, h2, mul_smul, smul_inv_smul₀ h1.ne']

theorem exists_vector (σ : Dir P) : ∃ v, Points σ v := by
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (σ.1 : 𝕄 d ⧸ P)
  exact ⟨v, 1, one_pos, by rw [one_smul]; exact hv⟩

/-- `A ↦ G A G⁻¹`, from `Γ_P` to `Γ_{P'}`. -/
def fixerMap (A : fixer P) : fixer P' := ⟨G * A.1 * G⁻¹, fun v hv => by
  obtain ⟨w, hw, rfl⟩ := h.symm ▸ hv
  show G.1 (A.1.1 (G.1.symm (G.1 w))) = G.1 w
  rw [LinearEquiv.symm_apply_apply, A.2 w hw]⟩

theorem fixerMap_apply (A : fixer P) (v : 𝕄 d) : (fixerMap G h A).1.1 (G.1 v) = G.1 (A.1.1 v) := by
  show G.1 (A.1.1 (G.1.symm (G.1 v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `G` carries the action of `A` on the directions to the action of `G A G⁻¹`. -/
theorem dirMap_smul (A : fixer P) (σ : Dir P) : dirMap G h (A • σ) = fixerMap G h A • dirMap G h σ := by
  obtain ⟨v, hv⟩ := exists_vector σ
  refine ((hv.smul A).map G h).unique ?_
  rw [← fixerMap_apply G h]
  exact (hv.map G h).smul _

end Dir

/-- **The action of `Γ_P` on the directions is faithful and rigid**, `P` of codimension `2`. -/
theorem isAnalyticAction_fixer {m : ℕ} {P : Submodule ℝ (𝕄 (2 + m))} (hP : finrank ℝ P = m + 1) :
    IsAnalyticAction (fixer P) (Dir P) := by
  obtain ⟨R⟩ := nonempty_reading hP
  haveI : Nonempty (Dir P) := ⟨R.dir.symm ((isCircle_link R.p).some.symm 1)⟩
  refine IsAnalyticAction.of_eq_of_eqOn fun {g k U} hU hne heq => R.grp.injective ?_
  refine eq_of_eqOn (R.dir.isOpenMap U hU) (hne.image _) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  show R.grp g • R.dir σ = R.grp k • R.dir σ
  rw [← R.dir_smul, ← R.dir_smul]
  exact congrArg R.dir (heq hσ)

variable {m : ℕ} {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
  [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L']

variable (P P' L L') in
/-- **The circles of two sheets are isomorphic**: an isometry `G ∈ SO₀(1, 2 + m)` with `G P = P'`, and a homeomorphism `φ : L → L'`
which, read in the charts, is `G` on the directions followed by elements of `Γ_{P'}`. -/
def IsSheetIso : Prop :=
  ∃ (G : lorentz (2 + m)) (h : P.map (G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P') (φ : L ≃ₜ L'),
    ∀ x, ∃ a : fixer P', ∀ᶠ y in 𝓝 x,
      chartAt (Dir P') (φ x) (φ y) = a • dirMap G h (chartAt (Dir P) x y)

/-- **Isomorphic circles have the same type.** -/
theorem IsSheetIso.sheetClass_eq [HasGroupoid L (gxGroupoid (fixer P) (Dir P))]
    [HasGroupoid L' (gxGroupoid (fixer P') (Dir P'))] (H : IsSheetIso P P' L L') (hP : finrank ℝ P = m + 1)
    (hP' : finrank ℝ P' = m + 1) (hC : IsCircle L) (hC' : IsCircle L') :
    sheetClass hP hC = sheetClass hP' hC' := by
  obtain ⟨G, h, φ, hφ⟩ := H
  obtain ⟨R⟩ := nonempty_reading hP
  rw [Leaf.sheetClass_eq hP hC R, Leaf.sheetClass_eq hP' hC' (R.map G h)]
  congr 1
  have hd : ∀ σ, (R.map G h).dir (dirMap G h σ) = R.dir σ := fun σ => by
    have h1 := R.dir_eq_of (q' := (Submodule.Quotient.equiv P P' G.1 h).trans (R.map G h).quot)
      (LinearEquiv.refl ℝ (TpHS R.p)) (fun v w => (R.map G h).quot_mk v w) σ
    rw [raySphereHomeomorph_trans] at h1
    refine h1.trans ?_
    exact ray_ext (c := 1) one_pos (by
      rw [one_smul]
      show ‖((R.dir σ : Link R.p) : TpHS R.p)‖⁻¹ • ((R.dir σ : Link R.p) : TpHS R.p) = _
      rw [norm_raySphere, inv_one, one_smul])
  have h1 : (1 : Causal.Flat.lorentz 2) • (R.circle hC).pt = ((R.map G h).circle hC').pt := one_smul _ _
  symm
  refine GammaLinkCircle.IsIsoVia.linkType_eq (C := R.circle hC) (C' := (R.map G h).circle hC') (B := 1) (h := h1)
    (φ := φ) fun x => ?_
  obtain ⟨a, ha⟩ := hφ x
  refine ⟨(R.map G h).grp a, ha.mono fun y hy => ?_⟩
  refine ((congrArg (R.map G h).dir hy).trans ((R.map G h).dir_smul a _)).trans ?_
  rw [hd]
  exact congrArg (((R.map G h).grp a) • ·) (linkMove_one (p := R.p) h1 _).symm

/-- **An isomorphism of the developing data**: `G ∈ SO₀(1, 2 + m)` with `G P = P'` and a homeomorphism `h` of `ℝ`, with
`h(θ + 1) = h(θ) ± 1`, such that `G u(θ)` has the direction `δ'(h(θ))` modulo `P'`. -/
structure SheetDev.Iso (Δ : SheetDev P L) (Δ' : SheetDev P' L') where
  /-- the isometry -/
  G : lorentz (2 + m)
  map_eq : P.map (G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P'
  /-- the change of parameter -/
  h : ℝ ≃ₜ ℝ
  /-- the sense -/
  n : ℤ
  hn : n = 1 ∨ n = -1
  add_one : ∀ θ, h (θ + 1) = h θ + n
  points : ∀ θ, Points (Δ'.δ (h θ)) (G.1 (Δ.u θ))

namespace SheetDev.Iso

variable {Δ : SheetDev P L} {Δ' : SheetDev P' L'} (I : Δ.Iso Δ')

theorem n_mul_n : I.n * I.n = 1 := by rcases I.hn with h | h <;> rw [h] <;> rfl

theorem add_int (k : ℤ) (θ : ℝ) : I.h (θ + k) = I.h θ + k * I.n := by
  have h2 : Function.Periodic (fun θ => I.h θ - θ * I.n) 1 := fun θ => by simp only [I.add_one]; ring
  have h3 := h2.int_mul k θ
  simp only [mul_one] at h3
  linarith

theorem symm_add_int (k : ℤ) (s : ℝ) : I.h.symm (s + k) = I.h.symm s + k * I.n := by
  rw [Homeomorph.symm_apply_eq]
  have h1 := I.add_int (k * I.n) (I.h.symm s)
  push_cast at h1
  rw [h1, Homeomorph.apply_symm_apply]
  have h2 : ((I.n : ℝ) * I.n) = 1 := by exact_mod_cast I.n_mul_n
  linear_combination (-(k : ℝ)) * h2

/-- The developing maps correspond by `G` and `h`. -/
theorem dir_eq (θ : ℝ) : Δ'.δ (I.h θ) = dirMap I.G I.map_eq (Δ.δ θ) :=
  (I.points θ).unique ((Δ.points θ).map I.G I.map_eq)

include I in
/-- **The circles are isomorphic.** -/
theorem isSheetIso : IsSheetIso P P' L L' := by
  have hq : IsOpenQuotientMap Δ.E := ⟨Δ.periodic.surjective, Δ.periodic.isCoveringMap.continuous,
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  have hq' : IsOpenQuotientMap Δ'.E := ⟨Δ'.periodic.surjective, Δ'.periodic.isCoveringMap.continuous,
    Δ'.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap⟩
  let f : L → L' := fun x => Δ'.E (I.h (Classical.choose (Δ.periodic.surjective x)))
  let f' : L' → L := fun x => Δ.E (I.h.symm (Classical.choose (Δ'.periodic.surjective x)))
  have hf : ∀ θ, f (Δ.E θ) = Δ'.E (I.h θ) := fun θ => by
    obtain ⟨k, hk⟩ := Δ.periodic.fiber _ _ (Classical.choose_spec (Δ.periodic.surjective (Δ.E θ))).symm
    show Δ'.E (I.h (Classical.choose (Δ.periodic.surjective (Δ.E θ)))) = _
    rw [hk, I.add_int]
    have := Δ'.periodic.add_int (I.h θ) (k * I.n)
    push_cast at this; exact this
  have hf' : ∀ s, f' (Δ'.E s) = Δ.E (I.h.symm s) := fun s => by
    obtain ⟨k, hk⟩ := Δ'.periodic.fiber _ _ (Classical.choose_spec (Δ'.periodic.surjective (Δ'.E s))).symm
    show Δ.E (I.h.symm (Classical.choose (Δ'.periodic.surjective (Δ'.E s)))) = _
    rw [hk, I.symm_add_int]
    have := Δ.periodic.add_int (I.h.symm s) (k * I.n)
    push_cast at this; exact this
  let φ : L ≃ₜ L' :=
    { toFun := f
      invFun := f'
      left_inv := fun x => by
        obtain ⟨θ, rfl⟩ := Δ.periodic.surjective x
        rw [hf, hf', Homeomorph.symm_apply_apply]
      right_inv := fun x => by
        obtain ⟨s, rfl⟩ := Δ'.periodic.surjective x
        rw [hf', hf, Homeomorph.apply_symm_apply]
      continuous_toFun := hq.isQuotientMap.continuous_iff.2 (by
        rw [show f ∘ Δ.E = Δ'.E ∘ I.h from funext hf]; exact hq'.continuous.comp I.h.continuous)
      continuous_invFun := hq'.isQuotientMap.continuous_iff.2 (by
        rw [show f' ∘ Δ'.E = Δ.E ∘ I.h.symm from funext hf']; exact hq.continuous.comp I.h.symm.continuous) }
  have hφ : ∀ θ, φ (Δ.E θ) = Δ'.E (I.h θ) := hf
  refine ⟨I.G, I.map_eq, φ, fun x => ?_⟩
  obtain ⟨θ, rfl⟩ := Δ.periodic.surjective x
  obtain ⟨a, ha⟩ := Δ.dev θ
  obtain ⟨a', ha'⟩ := Δ'.dev (I.h θ)
  refine ⟨a'⁻¹ * fixerMap I.G I.map_eq a, ?_⟩
  rw [← Δ.periodic.isCoveringMap.isLocalHomeomorph.map_nhds_eq θ, eventually_map]
  filter_upwards [ha, I.h.continuous.continuousAt.eventually ha'] with t h1 h2
  rw [hφ, hφ, mul_smul, ← dirMap_smul, ← h1, ← I.dir_eq, h2, inv_smul_smul]

end SheetDev.Iso

/-- **An isomorphism of the circles gives an isomorphism of any developing data.** -/
theorem IsSheetIso.nonempty_iso (H : IsSheetIso P P' L L') (hP' : finrank ℝ P' = m + 1) (Δ : SheetDev P L)
    (Δ' : SheetDev P' L') : Nonempty (Δ.Iso Δ') := by
  obtain ⟨G, hG, φ, hφ⟩ := H
  haveI := isAnalyticAction_fixer hP'
  -- the lift of `φ`
  let f : C(ℝ, L') := ⟨fun θ => φ (Δ.E θ), φ.continuous.comp Δ.periodic.isCoveringMap.continuous⟩
  obtain ⟨s₀, hs₀⟩ := Δ'.periodic.surjective (f 0)
  obtain ⟨h, ⟨-, hh⟩, -⟩ := Δ'.periodic.isCoveringMap.existsUnique_continuousMap_lifts f 0 s₀ hs₀
  have hh' : ∀ θ, Δ'.E (h θ) = φ (Δ.E θ) := fun θ => congrFun hh θ
  have hinj : Function.Injective h := FlatCones.injective_of_locally_injOn h.continuous fun s => by
    obtain ⟨e, hse, he⟩ := Δ.periodic.isCoveringMap.isLocalHomeomorph s
    refine ⟨e.source, e.open_source.mem_nhds hse, fun a ha b hb hab => e.injOn ha hb ?_⟩
    rw [← he]
    exact φ.injective (by rw [← hh', ← hh', hab])
  -- one turn goes to an integer number of turns
  have hint : ∀ θ, ∃ k : ℤ, h (θ + 1) = h θ + k := fun θ =>
    Δ'.periodic.fiber _ _ (by rw [hh', hh', Δ.periodic.add_one])
  choose k hk using hint
  have hkc : ∀ θ, k θ = k 0 := fun θ => by
    have hc : Continuous fun θ => ((k θ : ℤ) : ℝ) := by
      have : (fun θ => ((k θ : ℤ) : ℝ)) = fun θ => h (θ + 1) - h θ := funext fun θ => by rw [hk]; ring
      rw [this]; fun_prop
    refine eq_of_locally_const (isPreconnected_univ (α := ℝ)) (f := k) (fun x _ => ?_) (mem_univ θ) (mem_univ 0)
    filter_upwards [hc.continuousAt (x := x) (Metric.ball_mem_nhds _ one_pos)] with z hz _
    have h3 : |((k z : ℤ) : ℝ) - ((k x : ℤ) : ℝ)| < 1 := hz
    have h4 : |k z - k x| < 1 := by exact_mod_cast h3
    have := Int.abs_lt_one_iff.1 h4
    omega
  set n := k 0 with hn
  have h1 : ∀ θ, h (θ + 1) = h θ + n := fun θ => by rw [hk, hkc]
  -- this number is `1` or `−1`
  have hn1 : n = 1 ∨ n = -1 := by
    have hne : n ≠ 0 := fun h0 => by
      have h2 := h1 0
      rw [h0, Int.cast_zero, add_zero] at h2
      have := hinj h2
      norm_num at this
    have key : ∀ δ : ℝ, (δ = 1 ∨ δ = -1) → h 0 + δ ∈ uIcc (h 0) (h (0 + 1)) → h 0 + δ ≠ h (0 + 1) → False := by
      intro δ hδ hmem hne'
      obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc h.continuous.continuousOn hmem
      rw [uIcc_of_le (by norm_num)] at ht
      have h2 : Δ.E 0 = Δ.E t := φ.injective (by
        rw [← hh', ← hh', hte]
        rcases hδ with rfl | rfl
        · exact (Δ'.periodic.add_one _).symm
        · have := Δ'.periodic.add_one (h 0 + -1)
          rw [neg_add_cancel_right] at this; exact this)
      obtain ⟨j, hj⟩ := Δ.periodic.fiber _ _ h2
      rw [zero_add] at hj
      rw [hj] at ht hte
      have h3 : (0 : ℤ) ≤ j := by exact_mod_cast ht.1
      have h4 : j ≤ (1 : ℤ) := by have := ht.2; rw [zero_add] at this; exact_mod_cast this
      have h5 : j = 0 ∨ j = 1 := by omega
      rcases h5 with rfl | rfl
      · rw [Int.cast_zero] at hte
        rcases hδ with rfl | rfl <;> linarith
      · refine hne' ?_
        rw [← hte]; norm_num
    by_contra hcon
    push Not at hcon
    have h2 := h1 0
    rcases lt_or_gt_of_ne hne with h3 | h3
    · have h4 : n ≤ -2 := by omega
      have h5 : (n : ℝ) ≤ -2 := by exact_mod_cast h4
      refine key (-1) (Or.inr rfl) ?_ ?_
      · rw [h2, mem_uIcc]; right; constructor <;> linarith
      · rw [h2]; intro h6; linarith
    · have h4 : 2 ≤ n := by omega
      have h5 : (2 : ℝ) ≤ n := by exact_mod_cast h4
      refine key 1 (Or.inl rfl) ?_ ?_
      · rw [h2, mem_uIcc]; left; constructor <;> linarith
      · rw [h2]; intro h6; linarith
  obtain ⟨H, hH⟩ := exists_homeo_of_locally_injOn h.continuous (fun s => ⟨univ, univ_mem, hinj.injOn⟩) hn1 h1
  -- the directions, up to one element of `Γ_{P'}`
  obtain ⟨a, ha⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := fixer P') (O := univ) (S := univ)
    (f := fun θ => dirMap G hG (Δ.δ θ)) (F := fun θ => Δ'.δ (h θ)) isOpen_univ
    (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1
      ((dirMap G hG).isLocalHomeomorph.comp Δ.isLocalHomeomorph_δ)) isPreconnected_univ subset_rfl fun θ _ => by
      obtain ⟨b, hb⟩ := Δ.dev θ
      obtain ⟨b', hb'⟩ := Δ'.dev (h θ)
      obtain ⟨c, hc⟩ := hφ (Δ.E θ)
      refine ⟨b' * c * (fixerMap G hG b)⁻¹, ?_⟩
      filter_upwards [hb, h.continuous.continuousAt.eventually hb',
        Δ.periodic.isCoveringMap.continuous.continuousAt.eventually hc] with t e1 e2 e3
      rw [e2, hh', hh', e3, e1, dirMap_smul, mul_smul, mul_smul, inv_smul_smul]
  have hmap : P.map ((a.1 * G).1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P' := by
    refine Submodule.ext fun v => ⟨?_, fun hv => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      have h2 : G.1 w ∈ P' := hG.le ⟨w, hw, rfl⟩
      show a.1.1 (G.1 w) ∈ P'
      rw [a.2 _ h2]; exact h2
    · obtain ⟨w, hw, rfl⟩ := hG.ge hv
      exact ⟨w, hw, a.2 _ hv⟩
  exact ⟨⟨a.1 * G, hmap, H, n, hn1, fun θ => by rw [hH, hH, h1], fun θ => by
    rw [hH, ha θ (mem_univ _)]; exact ((Δ.points θ).map G hG).smul a⟩⟩

end SheetIso

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

/-- `ℝ^{1,d}`, its subspaces and the spaces `ℂ × P` are locally connected. Stated once, because the search for these instances is slow. -/
theorem locallyConnected_mink (d : ℕ) : LocallyConnectedSpace (𝕄 d) := inferInstance

theorem locallyConnected_sheet {d : ℕ} (P : Submodule ℝ (𝕄 d)) : LocallyConnectedSpace P := inferInstance

theorem locallyConnected_model {d : ℕ} (P : Submodule ℝ (𝕄 d)) : LocallyConnectedSpace (ℂ × P) := inferInstance

attribute [local instance] locallyConnected_mink locallyConnected_sheet locallyConnected_model

section Models

/-- Two structures on `ℂ × Z` and `ℂ × Z'` developed by `D` and `D'`: a homeomorphism `Ψ` which lifts to the cylinders by `Θ`
with `D' ∘ Θ = g D` is an isomorphism. -/
theorem isAEMorphismOf_cyl {G X Z Z' : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [TopologicalSpace Z] [TopologicalSpace Z']
    [LocallyConnectedSpace Z] {D : Ioi (0 : ℝ) × ℝ × Z → X} (hD : IsLocalHomeomorph D)
    {D' : Ioi (0 : ℝ) × ℝ × Z' → X} (hD' : IsLocalHomeomorph D') {𝓜 : Set (OpenPartialHomeomorph (ℂ × Z) X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) (hS : cylCharts D ⊆ 𝓜) {𝓜' : Set (OpenPartialHomeomorph (ℂ × Z') X)}
    (h𝓜' : IsMaximalAEAtlas G 𝓜') (hS' : cylCharts D' ⊆ 𝓜') (Ψ : (ℂ × Z) ≃ₜ ℂ × Z')
    {Θ : Ioi (0 : ℝ) × ℝ × Z → Ioi (0 : ℝ) × ℝ × Z'} (hΘ : Continuous Θ)
    (h1 : ∀ y, cylProj Z' (Θ y) = Ψ (cylProj Z y)) {g : G} (h2 : ∀ y, D' (Θ y) = g • D y) :
    IsAEMorphismOf G 𝓜 𝓜' Ψ := by
  have key : ∀ x ∈ {x : ℂ × Z | x.1 = 0}ᶜ, ∃ e ∈ 𝓜, ∃ e' ∈ 𝓜', x ∈ e.source ∧ Ψ x ∈ e'.source ∧
      ∃ g : G, ∀ᶠ z in 𝓝 x, e' (Ψ z) = g • e z := by
    intro x hx
    obtain ⟨y, rfl⟩ := exists_cylProj_eq hx
    obtain ⟨c, hc, hyc, hcev⟩ := exists_mem_cylCharts_eventually hD y
    obtain ⟨c', hc', hyc', hcev'⟩ := exists_mem_cylCharts_eventually hD' (Θ y)
    refine ⟨c, hS hc, c', hS' hc', hyc, h1 y ▸ hyc', g, ?_⟩
    rw [← isLocalHomeomorph_cylProj.map_nhds_eq, eventually_map]
    filter_upwards [hΘ.continuousAt.eventually hcev', hcev] with v h3 h4
    rw [← h1, h3, h4, h2]
  have hP : IsPortly {x : ℂ × Z | x.1 = 0}ᶜ := isSkeletal_axis
  refine (isAEMorphismOf_iff h𝓜'.1).2 ⟨Ψ.continuous, _, hP, IsRegularOn.of_exists h𝓜.1.1 h𝓜'.1.1 hP.isOpen
    (fun x hx => ?_) (fun x hx => ?_) Ψ.continuous.continuousOn key⟩
  · obtain ⟨e, he, -, -, hxe, -⟩ := key x hx
    exact mem_support.2 ⟨e, he, hxe⟩
  · obtain ⟨-, -, e', he', -, hxe, -⟩ := key x hx
    exact mem_support.2 ⟨e', he', hxe⟩

section Structure

variable {d : ℕ} {P : Submodule ℝ (𝕄 d)} {L : Type*} [TopologicalSpace L] [ChartedSpace (Dir P) L] (Δ : SheetDev P L)

/-- **The model along `P` over the circle `L`**: `ℂ × P` with the structure of singular flat manifold developed by
`(r, θ, v) ↦ v + r u(θ)`. -/
@[reducible] def SheetDev.model : SingularGXStructure (𝐈 d) (𝕄 d) (ℂ × P) :=
  ⟨maximalAEAtlas (𝐈 d) (cylCharts (leafDev P Δ.u)),
    IsAEAtlas.isMaximalAEAtlas_maximalAEAtlas ⟨isGXAtlas_cylCharts (leafDev_add_one Δ.A Δ.add_one), by
      rw [support_cylCharts Δ.isLocalHomeomorph_leafDev]; exact isSkeletal_axis⟩⟩

/-- The charts of the developing map are charts of the model. -/
theorem SheetDev.cylCharts_subset : cylCharts (leafDev P Δ.u) ⊆ Δ.model.aeAtlas :=
  IsAEAtlas.subset_maximalAEAtlas ⟨isGXAtlas_cylCharts (leafDev_add_one Δ.A Δ.add_one), by
    rw [support_cylCharts Δ.isLocalHomeomorph_leafDev]; exact isSkeletal_axis⟩

/-- The singular points of the model are on the sheet. -/
theorem SheetDev.sing_subset : letI := Δ.model; Sing (𝐈 d) (𝕄 d) (ℂ × P) ⊆ {x | x.1 = 0} := by
  letI := Δ.model
  intro x hx
  by_contra h0
  refine hx (support_mono Δ.cylCharts_subset ?_)
  rw [support_cylCharts Δ.isLocalHomeomorph_leafDev]; exact h0

/-- The translation by `w ∈ P` is an automorphism of the model. -/
theorem SheetDev.isAEMorphismOf_translation (w : P) :
    IsAEMorphismOf (𝐈 d) Δ.model.aeAtlas Δ.model.aeAtlas
      ((Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight w)) := by
  let g : 𝐈 d := ⟨AffineEquiv.constVAdd ℝ (𝕄 d) (w : 𝕄 d), Causal.Flat.constVAdd_mem_isom _⟩
  refine isAEMorphismOf_cyl (G := 𝐈 d) Δ.isLocalHomeomorph_leafDev Δ.isLocalHomeomorph_leafDev
    Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset _
    (Θ := fun y => (y.1, y.2.1, y.2.2 + w)) (by fun_prop) (fun _ => rfl) (g := g) fun y => ?_
  show ((y.2.2 : 𝕄 d) + (w : 𝕄 d)) + _ = (w : 𝕄 d) + ((y.2.2 : 𝕄 d) + _)
  abel

/-- **The points of the sheet are all singular, or all regular.** -/
theorem SheetDev.sing_eq {v : P} (hv : letI := Δ.model; ((0 : ℂ), v) ∈ Sing (𝐈 d) (𝕄 d) (ℂ × P)) :
    letI := Δ.model; Sing (𝐈 d) (𝕄 d) (ℂ × P) = {x | x.1 = 0} := by
  letI := Δ.model
  refine Subset.antisymm Δ.sing_subset fun x hx => ?_
  obtain ⟨z, w⟩ := x
  have hz : z = 0 := hx
  subst hz
  have h := (Δ.isAEMorphismOf_translation (w - v)).preimage_support_eq Δ.model.isMaximalAEAtlas_aeAtlas
    Δ.model.isMaximalAEAtlas_aeAtlas (Homeomorph.isLocalHomeomorph _)
  have h1 : ((0 : ℂ), v) ∈ ((Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight (w - v))) ⁻¹' (support Δ.model.aeAtlas)ᶜ := by
    rw [h.2]; exact hv
  have h2 : ((Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight (w - v))) ((0 : ℂ), v) = ((0 : ℂ), w) :=
    Prod.ext rfl (add_sub_cancel v w)
  rw [mem_preimage, h2] at h1
  exact h1

/-- If the holonomy is not `1`, the whole sheet is singular. -/
theorem SheetDev.sing_eq_of_ne_one (hA : Δ.A ≠ 1) :
    letI := Δ.model; Sing (𝐈 d) (𝕄 d) (ℂ × P) = {x | x.1 = 0} := by
  letI := Δ.model
  refine Δ.sing_eq (v := 0) fun h => hA (Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_)))
  exact cylinder_smul_eq_of_regular Δ.isLocalHomeomorph_leafDev (leafDev_add_one Δ.A Δ.add_one)
    Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset h v

end Structure

section Iso

variable {m : ℕ} {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
  [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] {Δ : SheetDev P L} {Δ' : SheetDev P' L'} (I : Δ.Iso Δ')

namespace SheetDev.Iso

/-- `G A G⁻¹ = A'^{±1}`. -/
theorem holonomy (hP' : finrank ℝ P' = m + 1) (v : 𝕄 (2 + m)) :
    I.G.1 (Δ.A.1.1 v) = (Δ'.A ^ I.n).1.1 (I.G.1 v) := by
  haveI := isAnalyticAction_fixer hP'
  have hδ : ∀ θ, Δ'.δ (θ + I.n) = Δ'.A ^ I.n • Δ'.δ θ := fun θ =>
    (Δ'.points _).unique (by rw [Δ'.u_add_int]; exact (Δ'.points θ).smul _)
  have h : fixerMap I.G I.map_eq Δ.A = Δ'.A ^ I.n := by
    refine eq_of_eqOn Δ'.isLocalHomeomorph_δ.isOpenMap.isOpen_range (range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨θ, rfl⟩ := I.h.surjective s
    show fixerMap I.G I.map_eq Δ.A • Δ'.δ (I.h θ) = Δ'.A ^ I.n • Δ'.δ (I.h θ)
    rw [← hδ, ← I.add_one, I.dir_eq, I.dir_eq, Δ.δ_add_one, dirMap_smul]
  rw [← fixerMap_apply I.G I.map_eq, h]

/-- `G u(θ) = c(θ) u'(h(θ)) + w(θ)`, `c > 0`, `w(θ) ∈ P'`, both continuous and of period `1`. -/
theorem exists_coeff (hP' : finrank ℝ P' = m + 1) : ∃ (c : ℝ → ℝ) (w : ℝ → P'), Continuous c ∧ Continuous w ∧
    (∀ θ, 0 < c θ) ∧ Function.Periodic c 1 ∧ Function.Periodic w 1 ∧
      ∀ θ, I.G.1 (Δ.u θ) = (w θ : 𝕄 (2 + m)) + c θ • Δ'.u (I.h θ) := by
  have hq : Continuous fun v : 𝕄 (2 + m) => (Submodule.Quotient.mk v : 𝕄 (2 + m) ⧸ P') := continuous_quot_mk
  have hGc : Continuous I.G.1 := LinearMap.continuous_of_finiteDimensional (I.G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m))
  have hne : ∀ s, (Submodule.Quotient.mk (Δ'.u s) : 𝕄 (2 + m) ⧸ P') ≠ 0 := fun s h =>
    (Δ'.points s).notMem ((Submodule.Quotient.mk_eq_zero P').1 h)
  have hpos : ∀ s, 0 < ‖(Submodule.Quotient.mk (Δ'.u s) : 𝕄 (2 + m) ⧸ P')‖ := fun s => norm_pos_iff.2 (hne s)
  let c : ℝ → ℝ := fun θ => ‖(Submodule.Quotient.mk (I.G.1 (Δ.u θ)) : 𝕄 (2 + m) ⧸ P')‖ *
    ‖(Submodule.Quotient.mk (Δ'.u (I.h θ)) : 𝕄 (2 + m) ⧸ P')‖⁻¹
  have hcc : Continuous c := (hq.comp (hGc.comp Δ.continuous_u)).norm.mul
    ((hq.comp (Δ'.continuous_u.comp I.h.continuous)).norm.inv₀ fun θ => (hpos _).ne')
  have hc0 : ∀ θ, 0 < c θ := fun θ => mul_pos (norm_pos_iff.2 fun h =>
    (I.points θ).notMem ((Submodule.Quotient.mk_eq_zero P').1 h)) (inv_pos.2 (hpos _))
  have hmk : ∀ θ, (Submodule.Quotient.mk (I.G.1 (Δ.u θ)) : 𝕄 (2 + m) ⧸ P') = c θ • Submodule.Quotient.mk (Δ'.u (I.h θ)) := by
    intro θ
    obtain ⟨a, ha, h1⟩ := I.points θ
    obtain ⟨b, hb, h2⟩ := Δ'.points (I.h θ)
    show _ = (_ * _) • _
    rw [h1, h2, norm_smul, norm_smul, norm_raySphere, mul_one, mul_one, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, smul_smul, mul_assoc, inv_mul_cancel₀ hb.ne', mul_one]
  have hmem : ∀ θ, I.G.1 (Δ.u θ) - c θ • Δ'.u (I.h θ) ∈ P' := fun θ => by
    refine (Submodule.Quotient.mk_eq_zero P').1 ?_
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hmk, sub_self]
  let w : ℝ → P' := fun θ => ⟨_, hmem θ⟩
  have hdec : ∀ θ, I.G.1 (Δ.u θ) = (w θ : 𝕄 (2 + m)) + c θ • Δ'.u (I.h θ) := fun θ => (sub_add_cancel _ _).symm
  have hturn : ∀ θ, I.G.1 (Δ.u (θ + 1)) = (w θ : 𝕄 (2 + m)) + c θ • Δ'.u (I.h (θ + 1)) := fun θ => by
    rw [Δ.add_one, I.holonomy hP', hdec, map_add, map_smul, (Δ'.A ^ I.n).2 _ (w θ).2, I.add_one, Δ'.u_add_int]
  have hcp : Function.Periodic c 1 := fun θ => by
    have h1 := hmk (θ + 1)
    rw [hturn, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, (Submodule.Quotient.mk_eq_zero P').2 (w θ).2,
      zero_add] at h1
    exact (smul_left_injective ℝ (hne _) h1).symm
  refine ⟨c, w, hcc, ((hGc.comp Δ.continuous_u).sub (hcc.smul (Δ'.continuous_u.comp I.h.continuous))).subtype_mk _,
    hc0, hcp, fun θ => Subtype.ext ?_, hdec⟩
  have h1 := (hdec (θ + 1)).symm.trans (hturn θ)
  rw [hcp θ] at h1
  exact add_right_cancel h1

/-- **Isomorphic circles give isomorphic models**: a homeomorphism `Ψ` of `ℂ × P` onto `ℂ × P'` which is an isomorphism of singular
flat manifolds, and is `G` on the sheet. -/
theorem exists_model_iso (hP' : finrank ℝ P' = m + 1) : ∃ Ψ : (ℂ × P) ≃ₜ ℂ × P',
    (∀ v : P, ((Ψ (0, v)).1 = 0 ∧ ((Ψ (0, v)).2 : 𝕄 (2 + m)) = I.G.1 v)) ∧ (∀ x, (Ψ x).1 = 0 ↔ x.1 = 0) ∧
      IsAEMorphismOf (𝐈 (2 + m)) Δ.model.aeAtlas Δ'.model.aeAtlas Ψ ∧
      IsAEMorphismOf (𝐈 (2 + m)) Δ'.model.aeAtlas Δ.model.aeAtlas Ψ.symm := by
  obtain ⟨c, w, hc, hw, hc0, hcp, hwp, hdec⟩ := I.exists_coeff hP'
  have hGc : Continuous I.G.1 := LinearMap.continuous_of_finiteDimensional (I.G.1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m))
  have hGc' : Continuous I.G.1.symm :=
    LinearMap.continuous_of_finiteDimensional (I.G.1.symm : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m))
  have hGP : ∀ v : P, I.G.1 v ∈ P' := fun v => I.map_eq.le ⟨v, v.2, rfl⟩
  have hGP' : ∀ v : P', I.G.1.symm v ∈ P := fun v => by
    obtain ⟨u, hu, h⟩ := I.map_eq.ge v.2
    have : I.G.1.symm v = u := by rw [LinearEquiv.symm_apply_eq]; exact h.symm
    rw [this]; exact hu
  -- the unit complex number of angle `s`
  let e : ℝ → ℂ := fun s => Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)
  have hec : Continuous e := by fun_prop
  have hen : ∀ s, ‖e s‖ = 1 := fun s => Complex.norm_exp_ofReal_mul_I _
  have hep : ∀ s (k : ℤ), e (s + k) = e s := fun s k => by
    have h1 : cylProj Unit ((⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ)), s, ()) = cylProj Unit ((⟨1, mem_Ioi.2 one_pos⟩ : Ioi (0 : ℝ)), s + k, ()) :=
      cylProj_eq_iff.2 ⟨k, rfl⟩
    have h2 := congrArg Prod.fst h1
    simp only [cylProj, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  have hcyl : ∀ {Z : Type} (y : Ioi (0 : ℝ) × ℝ × Z), (cylProj Z y).1 = (y.1 : ℝ) • e y.2.1 := fun y => rfl
  -- the two changes of the first coordinate
  let ζ : ℝ → ℂ := fun θ => c θ • e (I.h θ)
  let ζ' : ℝ → ℂ := fun s => (c (I.h.symm s))⁻¹ • e (I.h.symm s)
  have hζp : Function.Periodic ζ 1 := fun θ => by
    show c (θ + 1) • e (I.h (θ + 1)) = _
    rw [hcp, I.add_one, hep]
  have hs1 : ∀ s, I.h.symm (s + 1) = I.h.symm s + I.n := fun s => by
    have := I.symm_add_int 1 s; simpa using this
  have hζp' : Function.Periodic ζ' 1 := fun s => by
    show (c (I.h.symm (s + 1)))⁻¹ • e (I.h.symm (s + 1)) = _
    rw [hs1, hep]
    have := hcp.int_mul I.n (I.h.symm s)
    rw [mul_one] at this; rw [this]
  let w' : ℝ → P := fun s => -((c (I.h.symm s))⁻¹ • (⟨I.G.1.symm (w (I.h.symm s)), hGP' _⟩ : P))
  have hwp' : Function.Periodic w' 1 := fun s => by
    show -((c (I.h.symm (s + 1)))⁻¹ • (⟨I.G.1.symm (w (I.h.symm (s + 1))), _⟩ : P)) = _
    have h1 := hcp.int_mul I.n (I.h.symm s)
    have h2 := hwp.int_mul I.n (I.h.symm s)
    rw [mul_one] at h1 h2
    simp only [hs1, h1, h2]; rfl
  have hζc : Continuous ζ := hc.smul (hec.comp I.h.continuous)
  have hζc' : Continuous ζ' := ((hc.comp I.h.symm.continuous).inv₀ fun s => (hc0 _).ne').smul (hec.comp I.h.symm.continuous)
  have hwc' : Continuous w' := (((hc.comp I.h.symm.continuous).inv₀ fun s => (hc0 _).ne').smul
    ((hGc'.comp (continuous_subtype_val.comp (hw.comp I.h.symm.continuous))).subtype_mk _)).neg
  let f : ℂ × P → ℂ × P' := fun x => (twist ζ x.1, ⟨I.G.1 x.2, hGP x.2⟩ + twist w x.1)
  let f' : ℂ × P' → ℂ × P := fun x => (twist ζ' x.1, ⟨I.G.1.symm x.2, hGP' x.2⟩ + twist w' x.1)
  have hfy : ∀ (r : Ioi (0 : ℝ)) θ (v : P), f (cylProj P (r, θ, v)) =
      cylProj P' (⟨r * c θ, mul_pos r.2 (hc0 θ)⟩, I.h θ, ⟨I.G.1 v, hGP v⟩ + (r : ℝ) • w θ) := fun r θ v => by
    refine Prod.ext ?_ ?_
    · show twist ζ (cylProj P (r, θ, v)).1 = _
      rw [twist_cylProj hζp, hcyl]
      show (r : ℝ) • c θ • e (I.h θ) = ((r : ℝ) * c θ) • e (I.h θ)
      rw [mul_smul]
    · show _ + twist w (cylProj P (r, θ, v)).1 = _
      rw [twist_cylProj hwp]; rfl
  have hfy' : ∀ (r : Ioi (0 : ℝ)) s (v : P'), f' (cylProj P' (r, s, v)) =
      cylProj P (⟨r * (c (I.h.symm s))⁻¹, mul_pos r.2 (inv_pos.2 (hc0 _))⟩, I.h.symm s,
        ⟨I.G.1.symm v, hGP' v⟩ + (r : ℝ) • w' s) := fun r s v => by
    refine Prod.ext ?_ ?_
    · show twist ζ' (cylProj P' (r, s, v)).1 = _
      rw [twist_cylProj hζp', hcyl]
      show (r : ℝ) • (c (I.h.symm s))⁻¹ • e (I.h.symm s) = ((r : ℝ) * (c (I.h.symm s))⁻¹) • e (I.h.symm s)
      rw [mul_smul]
    · show _ + twist w' (cylProj P' (r, s, v)).1 = _
      rw [twist_cylProj hwp']; rfl
  have hf0 : ∀ v : P, f (0, v) = (0, ⟨I.G.1 v, hGP v⟩) := fun v => by
    show ((twist ζ 0, _ + twist w 0) : ℂ × P') = _
    rw [twist_zero, twist_zero, add_zero]
  have hf0' : ∀ v : P', f' (0, v) = (0, ⟨I.G.1.symm v, hGP' v⟩) := fun v => by
    show ((twist ζ' 0, _ + twist w' 0) : ℂ × P) = _
    rw [twist_zero, twist_zero, add_zero]
  have hff' : ∀ x, f' (f x) = x := fun x => by
    by_cases hx : x.1 = 0
    · obtain ⟨z, v⟩ := x
      have hz : z = 0 := hx
      subst hz
      rw [hf0, hf0']
      exact Prod.ext rfl (Subtype.ext (I.G.1.symm_apply_apply _))
    · obtain ⟨⟨r, θ, v⟩, rfl⟩ := exists_cylProj_eq hx
      rw [hfy, hfy']
      have h1 : I.h.symm (I.h θ) = θ := I.h.symm_apply_apply θ
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Prod.ext h1 (Subtype.ext ?_))
      · show (r : ℝ) * c θ * (c (I.h.symm (I.h θ)))⁻¹ = r
        rw [h1, mul_assoc, mul_inv_cancel₀ (hc0 θ).ne', mul_one]
      · show I.G.1.symm (I.G.1 v + (r : ℝ) • (w θ : 𝕄 (2 + m))) +
          ((r : ℝ) * c θ) • -((c (I.h.symm (I.h θ)))⁻¹ • I.G.1.symm (w (I.h.symm (I.h θ)) : 𝕄 (2 + m))) = v
        rw [h1, map_add, map_smul, LinearEquiv.symm_apply_apply, smul_neg, smul_smul, mul_assoc,
          mul_inv_cancel₀ (hc0 θ).ne', mul_one, add_neg_cancel_right]
  have hf'f : ∀ x, f (f' x) = x := fun x => by
    by_cases hx : x.1 = 0
    · obtain ⟨z, v⟩ := x
      have hz : z = 0 := hx
      subst hz
      rw [hf0', hf0]
      exact Prod.ext rfl (Subtype.ext (I.G.1.apply_symm_apply _))
    · obtain ⟨⟨r, s, v⟩, rfl⟩ := exists_cylProj_eq hx
      rw [hfy', hfy]
      have h1 : I.h (I.h.symm s) = s := I.h.apply_symm_apply s
      congr 1
      refine Prod.ext (Subtype.ext ?_) (Prod.ext h1 (Subtype.ext ?_))
      · show (r : ℝ) * (c (I.h.symm s))⁻¹ * c (I.h.symm s) = r
        rw [mul_assoc, inv_mul_cancel₀ (hc0 _).ne', mul_one]
      · show I.G.1 (I.G.1.symm v + (r : ℝ) • -((c (I.h.symm s))⁻¹ • I.G.1.symm (w (I.h.symm s) : 𝕄 (2 + m)))) +
          ((r : ℝ) * (c (I.h.symm s))⁻¹) • (w (I.h.symm s) : 𝕄 (2 + m)) = v
        rw [map_add, map_smul, map_neg, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
          smul_neg, smul_smul, neg_add_cancel_right]
  let Ψ : (ℂ × P) ≃ₜ ℂ × P' :=
    { toFun := f
      invFun := f'
      left_inv := hff'
      right_inv := hf'f
      continuous_toFun := ((continuous_twist hζc hζp).comp continuous_fst).prodMk
        (((hGc.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _).add
          ((continuous_twist hw hwp).comp continuous_fst))
      continuous_invFun := ((continuous_twist hζc' hζp').comp continuous_fst).prodMk
        (((hGc'.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _).add
          ((continuous_twist hwc' hwp').comp continuous_fst)) }
  have hiso : IsAEMorphismOf (𝐈 (2 + m)) Δ.model.aeAtlas Δ'.model.aeAtlas Ψ := by
    refine isAEMorphismOf_cyl (G := 𝐈 (2 + m)) Δ.isLocalHomeomorph_leafDev Δ'.isLocalHomeomorph_leafDev
      Δ.model.isMaximalAEAtlas_aeAtlas Δ.cylCharts_subset Δ'.model.isMaximalAEAtlas_aeAtlas Δ'.cylCharts_subset Ψ
      (Θ := fun y => (⟨y.1 * c y.2.1, mul_pos y.1.2 (hc0 _)⟩, I.h y.2.1, ⟨I.G.1 y.2.2, hGP y.2.2⟩ + (y.1 : ℝ) • w y.2.1))
      ?_ (fun y => (hfy y.1 y.2.1 y.2.2).symm) (g := toIsom I.G) fun y => ?_
    · refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.prodMk ?_ (Continuous.add (Continuous.subtype_mk ?_ _) ?_))
      · exact (continuous_subtype_val.comp continuous_fst).mul (hc.comp (continuous_fst.comp continuous_snd))
      · exact I.h.continuous.comp (continuous_fst.comp continuous_snd)
      · exact hGc.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
      · exact (continuous_subtype_val.comp continuous_fst).smul (hw.comp (continuous_fst.comp continuous_snd))
    · rw [toIsom_smul]
      show (I.G.1 y.2.2 + (y.1 : ℝ) • (w y.2.1 : 𝕄 (2 + m))) + ((y.1 : ℝ) * c y.2.1) • Δ'.u (I.h y.2.1) =
        I.G.1 ((y.2.2 : 𝕄 (2 + m)) + (y.1 : ℝ) • Δ.u y.2.1)
      rw [map_add, map_smul, hdec, smul_add, smul_smul, add_assoc]
  refine ⟨Ψ, fun v => ⟨congrArg Prod.fst (hf0 v), congrArg (fun x : ℂ × P' => (x.2 : 𝕄 (2 + m))) (hf0 v)⟩, fun x => ?_, hiso,
    hiso.symm_of_homeomorph Δ.model.isMaximalAEAtlas_aeAtlas Δ'.model.isMaximalAEAtlas_aeAtlas⟩
  constructor
  · intro h
    by_contra hx
    obtain ⟨⟨r, θ, v⟩, rfl⟩ := exists_cylProj_eq hx
    have h1 : (f (cylProj P (r, θ, v))).1 = 0 := h
    rw [hfy] at h1
    exact cylProj_fst_ne_zero _ h1
  · obtain ⟨z, v⟩ := x
    intro hx
    have hz : z = 0 := hx
    subst hz
    exact congrArg Prod.fst (hf0 v)

end SheetDev.Iso

end Iso

end Models

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

attribute [local instance] locallyConnected_mink locallyConnected_sheet locallyConnected_model

section Point

variable {m : ℕ}

/-- A germ of isomorphism between two models at a singular point of the sheet of the first gives an isomorphism of the
developing data of the circles. -/
theorem SheetDev.nonempty_iso_of_germ {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L]
    [TopologicalSpace L'] [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] (hP : finrank ℝ P = m + 1)
    (hP' : finrank ℝ P' = m + 1) (Δ : SheetDev P L) (Δ' : SheetDev P' L')
    {ψ : OpenPartialHomeomorph (ℂ × P) (ℂ × P')} {x : ℂ × P} (hx : x ∈ ψ.source) (hx0 : x.1 = 0) (hx1 : (ψ x).1 = 0)
    (hs : letI := Δ.model; x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P))
    (hψ : Δ.model.toChartStructure.IsIso Δ'.model.toChartStructure ψ) : Nonempty (Δ.Iso Δ') := by
  obtain ⟨z, v₀⟩ := x
  have hz : z = 0 := hx0
  subst hz
  have h1 : Δ.model.toChartStructure.sing = {x | x.1 = 0} := Δ.sing_eq hs
  have h2 : Δ'.model.toChartStructure.sing = {x | x.1 = 0} := by
    obtain ⟨z', v'⟩ : ℂ × P' := ψ (0, v₀)
    refine Δ'.sing_eq (v := (ψ (0, v₀)).2) ?_
    have h3 : ψ (0, v₀) ∈ Δ'.model.toChartStructure.sing := (hψ.1 _ hx).2 hs
    have h4 : ψ (0, v₀) = (0, (ψ (0, v₀)).2) := Prod.ext hx1 rfl
    rw [h4] at h3; exact h3
  have hax : ∀ x ∈ ψ.source, (ψ x).1 = 0 ↔ x.1 = 0 := fun x hx => by
    have := hψ.1 x hx
    rw [h1, h2] at this
    exact this
  obtain ⟨G, h, n, a, b, c, d⟩ := exists_isometry_of_germ hP hP' Δ Δ' hx hax fun e he e' he' x hxs hxe hxe' =>
    hψ.2 x hxs (fun h => SingularChartStructure.notMem_sing_of_mem_atlas (A := Δ.model.toChartStructure)
      (Δ.cylCharts_subset he) hxe h) e (Δ.cylCharts_subset he) hxe e' (Δ'.cylCharts_subset he') hxe'
  exact ⟨⟨G, a, h, n, b, c, d⟩⟩

variable {M : Type*} [TopologicalSpace M] [S : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) M]

variable (m) in
/-- **« `x` is on a sheet of type `c` »**, for a singular point `x` of a singular flat manifold `M` of dimension `n + 1`, `n = 2 + m`: an open
neighbourhood of `x` is isomorphic to an open set of a model `ℂ × P` along a subspace `P` of codimension `2`, over a circle `L`,
`x` goes to a point of the sheet `{0} × P`, and the type of `L` is `c` (`sheetClass`). -/
def HasSheetType (x : M) (c : Set LinkType) : Prop :=
  x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M ∧
    ∃ (P : Submodule ℝ (𝕄 (2 + m))) (hP : finrank ℝ P = m + 1) (L : Type) (_ : TopologicalSpace L)
      (_ : ChartedSpace (Dir P) L) (_ : HasGroupoid L (gxGroupoid (fixer P) (Dir P))) (hC : IsCircle L)
      (Δ : SheetDev P L) (φ : OpenPartialHomeomorph M (ℂ × P)), x ∈ φ.source ∧ (φ x).1 = 0 ∧
        S.toChartStructure.IsIso Δ.model.toChartStructure φ ∧ sheetClass hP hC = c

/-- **The type of a sheet is determined by the point.** -/
theorem HasSheetType.unique {x : M} {c c' : Set LinkType} (h : HasSheetType m x c) (h' : HasSheetType m x c') : c = c' := by
  obtain ⟨hx, P, hP, L, _, _, _, hC, Δ, φ, hxφ, h0, hφ, rfl⟩ := h
  obtain ⟨-, P', hP', L', _, _, _, hC', Δ', φ', hxφ', h0', hφ', rfl⟩ := h'
  have hsrc : φ x ∈ (φ.symm.trans φ').source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hxφ, by rw [mem_preimage, φ.left_inv hxφ]; exact hxφ'⟩
  obtain ⟨I⟩ := Δ.nonempty_iso_of_germ hP hP' Δ' (ψ := φ.symm.trans φ') hsrc h0
    (by rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hxφ]; exact h0')
    ((hφ.1 x hxφ).2 hx) (hφ.symm.trans hφ')
  exact I.isSheetIso.sheetClass_eq hP hP' hC hC'

/-- **The type is the same at the singular points near `x`.** -/
theorem HasSheetType.eventually {x : M} {c : Set LinkType} (h : HasSheetType m x c) :
    ∀ᶠ y in 𝓝 x, y ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) M → HasSheetType m y c := by
  obtain ⟨hx, P, hP, L, _, _, _, hC, Δ, φ, hxφ, h0, hφ, hc⟩ := h
  filter_upwards [φ.open_source.mem_nhds hxφ] with y hy hys
  exact ⟨hys, P, hP, L, _, _, _, hC, Δ, φ, hy, Δ.sing_subset ((hφ.1 y hy).2 hys), hφ, hc⟩

/-- **The points of the sheet of a model have the type of its circle**, when they are singular; they are when the holonomy
of the circle is not `1`. -/
theorem SheetDev.hasSheetType {P : Submodule ℝ (𝕄 (2 + m))} {L : Type} [TopologicalSpace L] [ChartedSpace (Dir P) L]
    [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] (hP : finrank ℝ P = m + 1) (hC : IsCircle L) (Δ : SheetDev P L) {v : P}
    (hv : letI := Δ.model; ((0 : ℂ), v) ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (ℂ × P)) :
    letI := Δ.model; HasSheetType m (M := ℂ × P) ((0 : ℂ), v) (sheetClass hP hC) := by
  letI := Δ.model
  exact ⟨hv, P, hP, L, _, _, _, hC, Δ, OpenPartialHomeomorph.refl _, trivial, rfl, SingularChartStructure.isIso_refl _, rfl⟩

/-- A homeomorphism which is an a.e. `(G, X)`-morphism is an isomorphism of the chart structures. -/
theorem isIso_of_isAEMorphismOf {G X N N' : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [TopologicalSpace N] [TopologicalSpace N']
    {S₁ : SingularGXStructure G X N} {S₂ : SingularGXStructure G X N'} {Ψ : N ≃ₜ N'}
    (h : IsAEMorphismOf G S₁.aeAtlas S₂.aeAtlas Ψ) :
    S₁.toChartStructure.IsIso S₂.toChartStructure Ψ.toOpenPartialHomeomorph := by
  have hp := (h.preimage_support_eq S₁.isMaximalAEAtlas_aeAtlas S₂.isMaximalAEAtlas_aeAtlas Ψ.isLocalHomeomorph).1
  refine ⟨fun x _ => ?_, fun x _ hx e he hxe e' he' hxe' => ?_⟩
  · show Ψ x ∈ (support S₂.aeAtlas)ᶜ ↔ x ∈ (support S₁.aeAtlas)ᶜ
    rw [← hp]; rfl
  · refine (isRegularOn_regLocusOf (G := G) S₁.aeAtlas S₂.aeAtlas Ψ).exists_smul_eq x ?_ e he e' he' hxe hxe'
    rw [h.regLocusOf_eq S₁.isMaximalAEAtlas_aeAtlas.1 S₂.isMaximalAEAtlas_aeAtlas.1]
    exact ⟨mem_support.2 ⟨e, he, hxe⟩, mem_support.2 ⟨e', he', hxe'⟩⟩

/-- **Two sheets of the same circle have isomorphic neighbourhoods**: for two singular points `x ∈ M`, `y ∈ N` on sheets whose
circles are isomorphic, an open neighbourhood of `x` is isomorphic to one of `y`. -/
theorem exists_isIso_of_isSheetIso {N : Type*} [TopologicalSpace N] [S' : SingularGXStructure (𝐈 (2 + m)) (𝕄 (2 + m)) N]
    {P P' : Submodule ℝ (𝕄 (2 + m))} {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']
    [ChartedSpace (Dir P) L] [ChartedSpace (Dir P') L'] (hP' : finrank ℝ P' = m + 1) {Δ : SheetDev P L}
    {Δ' : SheetDev P' L'} (H : IsSheetIso P P' L L') {φ : OpenPartialHomeomorph M (ℂ × P)}
    {φ' : OpenPartialHomeomorph N (ℂ × P')} {x : M} {y : N} (hx : x ∈ φ.source) (hx0 : (φ x).1 = 0)
    (hφ : S.toChartStructure.IsIso Δ.model.toChartStructure φ) (hy : y ∈ φ'.source) (hy0 : (φ' y).1 = 0)
    (hφ' : S'.toChartStructure.IsIso Δ'.model.toChartStructure φ') :
    ∃ ψ : OpenPartialHomeomorph M N, x ∈ ψ.source ∧ ψ x = y ∧ S.toChartStructure.IsIso S'.toChartStructure ψ := by
  obtain ⟨I⟩ := H.nonempty_iso hP' Δ Δ'
  obtain ⟨Ψ, h1, h2, h3, -⟩ := I.exists_model_iso hP'
  let τ : (ℂ × P') ≃ₜ ℂ × P' := (Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight ((φ' y).2 - (Ψ (φ x)).2))
  have hiso := ((hφ.trans (isIso_of_isAEMorphismOf h3)).trans (isIso_of_isAEMorphismOf (Ψ := τ) (Δ'.isAEMorphismOf_translation _))).trans hφ'.symm
  have hv : τ (Ψ (φ x)) = φ' y := Prod.ext (((h2 _).2 hx0).trans hy0.symm) (add_sub_cancel _ _)
  refine ⟨_, ?_, ?_, hiso⟩
  · simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    refine ⟨⟨⟨hx, trivial⟩, trivial⟩, ?_⟩
    show τ (Ψ (φ x)) ∈ φ'.target
    rw [hv]; exact φ'.map_source hy
  · show φ'.symm (τ (Ψ (φ x))) = y
    rw [hv, φ'.left_inv hy]

end Point

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

attribute [local instance] locallyConnected_mink locallyConnected_sheet locallyConnected_model

section LineSheet

variable {m : ℕ} (F : Frame 2 m) {L : Type*} [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData)

/-- **The developing data of the sheet `F(ℝ p × ℝᵐ)` over a circle `C` of `ℝ^{1,2}`**: the lift is `F(w(θ), 0)`, `w` the lift of
the developing data of `C`, and the holonomy is the one of `C`, extended by the identity. -/
def lineSheetDev : letI := sheetCharts F C; SheetDev (F.leaf (ℝ ∙ (C.pt : 𝕄 2))) L :=
  letI := sheetCharts F C
  { E := Δ.E
    periodic := Δ.periodic
    δ := fun θ => (lineReading F C).dir.symm (Δ.d θ)
    dev := fun θ => by
      obtain ⟨a, ha⟩ := Δ.dev θ
      refine ⟨(lineReading F C).grp.symm a, ha.mono fun t ht => ?_⟩
      rw [Homeomorph.symm_apply_eq, Reading.dir_smul, MulEquiv.apply_symm_apply, ht]
      exact congrArg (a • ·) ((lineReading F C).dir.apply_symm_apply _).symm
    A := (lineReading F C).grp.symm Δ.hol
    u := fun θ => F (Δ.vlift θ, 0)
    continuous_u := F.homeo.continuous.comp (Δ.continuous_vlift.prodMk continuous_const)
    points := fun θ => by
      set R := lineReading F C
      have hw := Δ.tpMk_vlift_ne θ
      set σ : Dir (F.leaf (ℝ ∙ (C.pt : 𝕄 2))) := R.dir.symm (Δ.d θ) with hσ
      have h1 : 0 < ‖tpMk C.pt (Δ.vlift θ)‖ := norm_pos_iff.2 hw
      have h2 : 0 < ‖R.quot σ‖ := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero σ))
      refine ⟨‖tpMk C.pt (Δ.vlift θ)‖ * ‖R.quot σ‖⁻¹, mul_pos h1 (inv_pos.2 h2), R.quot.injective ?_⟩
      have h3 : ((R.dir σ : Link R.p) : TpHS R.p) = ‖R.quot σ‖⁻¹ • R.quot σ := rfl
      have h5 : R.dir σ = Δ.d θ := R.dir.apply_symm_apply _
      have h4 := congrArg (Subtype.val) ((Δ.dirOf_vlift θ).trans h5.symm)
      rw [coe_dirOf _ hw, h3] at h4
      refine (R.quot_mk (Δ.vlift θ) 0).trans ?_
      rw [map_smul, mul_smul, ← h4]
      exact (smul_inv_smul₀ h1.ne' _).symm
    add_one := fun θ => by
      have h := (lineReading F C).grp_apply ((lineReading F C).grp.symm Δ.hol) (Δ.vlift θ) 0
      rw [MulEquiv.apply_symm_apply] at h
      refine Eq.trans ?_ h.symm
      rw [Δ.vlift_add_one]; rfl }

/-- **Every circle of `ℝ^{1,2}` whose holonomy is not `1` gives, in every dimension, a singular flat manifold with a sheet of its
type**: all the points of the sheet are singular, and of type `{t, t⁻}`, `t` the type of the circle. -/
theorem hasSheetType_line {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L) (Δ : C.DevData) (hΔ : Δ.hol ≠ 1)
    (v : F.leaf (ℝ ∙ (C.pt : 𝕄 2))) :
    letI := sheetCharts F C; letI := (lineSheetDev F C Δ).model
    HasSheetType m (M := ℂ × F.leaf (ℝ ∙ (C.pt : 𝕄 2))) ((0 : ℂ), v) C.linkType.antiClass := by
  letI := sheetCharts F C
  haveI := hasGroupoid_sheetCharts F C
  letI := (lineSheetDev F C Δ).model
  have hA : (lineSheetDev F C Δ).A ≠ 1 := fun h => hΔ ((lineReading F C).grp.symm.injective
    (h.trans (map_one _).symm))
  have h1 := (lineSheetDev F C Δ).sing_eq_of_ne_one hA
  have h2 := (lineSheetDev F C Δ).hasSheetType (by
    rw [F.finrank_leaf, finrank_span_singleton (raySphere_ne_zero C.pt), add_comm]) C.isCircle (v := v)
    (by rw [h1]; rfl)
  rw [sheetClass_line F C] at h2
  exact h2

/-- **The circle of a sheet is the circle of a sheet `F(ℝ p × ℝᵐ)` of a given frame**, the standard one. -/
theorem exists_isSheetIso_line {P : Submodule ℝ (𝕄 (2 + m))} (hP : finrank ℝ P = m + 1) [ChartedSpace (Dir P) L]
    [HasGroupoid L (gxGroupoid (fixer P) (Dir P))] (hC : IsCircle L) :
    ∃ R : Reading P, letI := sheetCharts (Frame.std 2 m) (R.circle hC)
      IsSheetIso P ((Frame.std 2 m).leaf (ℝ ∙ (((R.circle hC).pt : HS 2) : 𝕄 2))) L L := by
  obtain ⟨W, h1, h2, h3⟩ := exists_isPosDef_le hP
  obtain ⟨g, p, -, -, hgp⟩ := exists_frame_of_codim_two hP h1 h2 h3
  let R : Reading P := ⟨(Frame.std 2 m).comp g, p, hgp⟩
  refine ⟨R, ?_⟩
  letI := sheetCharts (Frame.std 2 m) (R.circle hC)
  set P' := (Frame.std 2 m).leaf (ℝ ∙ (((R.circle hC).pt : HS 2) : 𝕄 2)) with hP'
  have hmap : P.map ((g⁻¹).1 : 𝕄 (2 + m) →ₗ[ℝ] 𝕄 (2 + m)) = P' := by
    refine Submodule.ext fun v => ⟨?_, fun hv => ?_⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, h4⟩ := hgp.ge hw
      refine ⟨y, hy, ?_⟩
      have h5 : w = g.1 ((Frame.std 2 m) y) := h4.symm
      show _ = g.1.symm w
      rw [h5, LinearEquiv.symm_apply_apply]; rfl
    · obtain ⟨y, hy, rfl⟩ := hv
      refine ⟨g.1 ((Frame.std 2 m) y), hgp.le ⟨y, hy, rfl⟩, ?_⟩
      show g.1.symm (g.1 _) = _
      rw [LinearEquiv.symm_apply_apply]; rfl
  refine ⟨g⁻¹, hmap, Homeomorph.refl L, fun x => ⟨1, Eventually.of_forall fun y => ?_⟩⟩
  rw [one_smul]
  let R' := lineReading (Frame.std 2 m) (R.circle hC)
  show R'.dir.symm (R.dir (chartAt (Dir P) x y)) = dirMap g⁻¹ hmap (chartAt (Dir P) x y)
  rw [Homeomorph.symm_apply_eq]
  have h6 := R.dir_eq_of (q' := (Submodule.Quotient.equiv P P' (g⁻¹).1 hmap).trans R'.quot)
    (LinearEquiv.refl ℝ (TpHS R.p)) (fun v w => by
      have h7 : (g⁻¹).1 (R.F (v, w)) = (Frame.std 2 m) (v, w) := LinearEquiv.symm_apply_apply g.1 _
      refine (congrArg R'.quot ?_).trans (R'.quot_mk v w)
      show (Submodule.Quotient.mk ((g⁻¹).1 (R.F (v, w))) : 𝕄 (2 + m) ⧸ P') = _
      rw [h7]; rfl) (chartAt (Dir P) x y)
  rw [raySphereHomeomorph_trans] at h6
  refine Eq.symm (h6.trans ?_)
  exact ray_ext (c := 1) one_pos (by
    rw [one_smul]
    show ‖((R.dir _ : Link R.p) : TpHS R.p)‖⁻¹ • ((R.dir _ : Link R.p) : TpHS R.p) = _
    rw [norm_raySphere, inv_one, one_smul])

end LineSheet

/-! ### Dimension `2 + 1`: the type of a sheet is the type of record of a line -/

section Dim3

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- For `m = 0` the standard frame is the identity of `ℝ^{1,2}`. -/
theorem std_zero_apply (v : 𝕄 2) : (Frame.std 2 0) (v, 0) = (v : 𝕄 (2 + 0)) := by
  refine Prod.ext rfl ?_
  ext i
  exact split_snd_castAdd (v, (0 : 𝔼 0)) i

/-- The cylinder of a circle, read by its own developing data. -/
def lineRead (Δ : C.DevData) :
    FlatCones.Reading Δ 1 (fun q : DInfty × ℝ => q.2 • ((C.pt : HS 2) : 𝕄 2) + q.1.r • Δ.vlift q.1.θ) where
  G := 1
  l := 1
  l_ne := one_ne_zero
  h := fun _ => 0
  ρ := fun _ => 1
  ψ := id
  continuous_h := continuous_const
  continuous_ρ := continuous_const
  continuous_ψ := continuous_id
  ρ_pos := fun _ => one_pos
  h_add_one := fun _ => rfl
  ρ_add_one := fun _ => rfl
  ε := 1
  hε := Or.inl rfl
  ψ_add_one := fun s => by simp
  ψ_injective := Function.injective_id
  dev := fun s a b hb => by
    simp only [mul_one, one_mul, mul_zero, add_zero, id]
    rw [FlatCones.polarPt_r hb.le, FlatCones.polarPt_θ hb]; rfl

/-- The line `ℝ` and the sheet `F(ℝ p × ℝ⁰)`. -/
def lineParam (p : HS 2) : ℝ ≃ₜ (Frame.std 2 0).leaf (ℝ ∙ (p : 𝕄 2)) :=
  (LinearEquiv.toSpanNonzeroSingleton ℝ (𝕄 2) (p : 𝕄 2) (raySphere_ne_zero p)).toContinuousLinearEquiv.toHomeomorph.trans
    ((Homeomorph.prodPUnit _).symm.trans
      (((Homeomorph.refl _).prodCongr ((Homeomorph.homeomorphOfUnique PUnit.{1} (𝔼 0)))).trans
        ((Frame.std 2 0).leafHomeo _)))

theorem coe_lineParam (p : HS 2) (t : ℝ) : (lineParam p t : 𝕄 (2 + 0)) = (t • (p : 𝕄 2) : 𝕄 2) := by
  refine Eq.trans ?_ (std_zero_apply (t • (p : 𝕄 2)))
  show (Frame.std 2 0) (_, _) = _
  congr 1
  exact Prod.ext rfl (Subsingleton.elim _ _)

/-- **The cone `e(𝔢(L))` of bbs, `κ = 0`, over a circle `L` is the model along the line `ℝ p` over `L`**: a homeomorphism which
carries the line to the sheet, and off the line reads the charts of the one in the charts of the other. -/
theorem exists_bridge (Δ : C.DevData) : letI := sheetCharts (Frame.std 2 0) C
    ∃ B : Susp (BiSusp L) ≃ₜ ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)),
      (∀ z, (B z).1 = 0 ↔ z ∈ (Δ.liftedSusp.kSuspStructure 0).sing) ∧
      ∀ z ∉ (Δ.liftedSusp.kSuspStructure 0).sing, ∀ e ∈ (Δ.liftedSusp.kSuspStructure 0).atlas, z ∈ e.source →
        ∀ c ∈ (lineSheetDev (Frame.std 2 0) C Δ).model.aeAtlas, B z ∈ c.source →
          ∃ g : 𝐈 2, ∀ᶠ w in 𝓝 z, e w = sheetChart (g • (c (B w) : 𝕄 2)) := by
  letI := sheetCharts (Frame.std 2 0) C
  let R := lineRead Δ
  let S := lineSheetDev (Frame.std 2 0) C Δ
  let B : Susp (BiSusp L) ≃ₜ ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)) :=
    (R.homeo one_ne_zero).trans ((cylHomeomorph one_ne_zero ℝ).trans
      ((Homeomorph.refl ℂ).prodCongr (lineParam C.pt)))
  have hB : ∀ y, B (R.ofCylAux one_ne_zero y) = (DInfty.cplx 1 y.1, lineParam C.pt y.2) := fun y => by
    show ((Homeomorph.refl ℂ).prodCongr (lineParam C.pt)) (cylHomeomorph one_ne_zero ℝ (R.homeo one_ne_zero _)) = _
    rw [R.homeo_ofCylAux]; rfl
  have hB' : ∀ y : Ioi (0 : ℝ) × ℝ × ℝ, B (R.ofCylAux one_ne_zero (cylIncl ℝ y)) =
      cylProj _ (y.1, y.2.1, lineParam C.pt y.2.2) := fun y => by rw [hB, cylProj_eq]; rfl
  refine ⟨B, fun z => ?_, fun z hz e he hze c hc hzc => ?_⟩
  · obtain ⟨y, rfl⟩ := R.exists_ofCylAux one_ne_zero z
    rw [hB, ← R.homeo_mem_axis_iff one_ne_zero, R.homeo_ofCylAux, FlatCones.orbitMk_mem_axis_iff]
    show DInfty.cplx 1 y.1 = 0 ↔ _
    rw [← norm_eq_zero, DInfty.norm_cplx]
  · obtain ⟨y, hy, rfl⟩ := R.exists_pos_of_notMem one_ne_zero hz
    obtain ⟨y₀, rfl⟩ : y ∈ range (cylIncl ℝ) := by rw [range_cylIncl]; exact hy
    obtain ⟨g, hg⟩ := R.exists_reads one_ne_zero hy he hze
    set v₀ : Ioi (0 : ℝ) × ℝ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)) :=
      (y₀.1, y₀.2.1, lineParam C.pt y₀.2.2) with hv₀
    obtain ⟨c₀, hc₀, hvc₀, hev⟩ := exists_mem_cylCharts_eventually S.isLocalHomeomorph_leafDev v₀
    rw [hB'] at hzc
    obtain ⟨g', hg'⟩ := S.model.isMaximalAEAtlas_aeAtlas.1.1.eventually_smul_eq hc (S.cylCharts_subset hc₀) hzc hvc₀
    refine ⟨g * g', R.eventually_of_cyl one_ne_zero ?_⟩
    rw [← isOpenEmbedding_cylIncl.map_nhds_eq, eventually_map]
    rw [← isOpenEmbedding_cylIncl.map_nhds_eq, eventually_map] at hg
    have hcont : Continuous fun y : Ioi (0 : ℝ) × ℝ × ℝ => ((y.1, y.2.1, lineParam C.pt y.2.2) :
        Ioi (0 : ℝ) × ℝ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) := by
      have := (lineParam C.pt).continuous
      fun_prop
    filter_upwards [hg, hcont.continuousAt.eventually hev,
      (isLocalHomeomorph_cylProj.continuous.comp hcont).continuousAt.eventually hg'] with y h1 h2 h3
    rw [h1, hB']
    congr 1
    have h4 : (g' • (c (cylProj _ (y.1, y.2.1, lineParam C.pt y.2.2)) : 𝕄 2) : 𝕄 2) =
        y.2.2 • ((C.pt : HS 2) : 𝕄 2) + (y.1 : ℝ) • Δ.vlift y.2.1 := by
      refine h3.symm.trans (h2.trans ?_)
      show (lineParam C.pt y.2.2 : 𝕄 (2 + 0)) + (y.1 : ℝ) • (Frame.std 2 0) (Δ.vlift y.2.1, 0) = _
      rw [coe_lineParam, std_zero_apply]
    rw [mul_smul, h4]; rfl

variable {M : Type*} [TopologicalSpace M] [S : SingularGXStructure (𝐈 2) (𝕄 2) M]

/-- An isomorphism onto an open set of the cone is an isomorphism onto an open set of the model, and conversely. -/
theorem isIso_bridge_iff (Δ : C.DevData) {x : M} (hx : x ∈ Sing (𝐈 2) (𝕄 2) M) : letI := sheetCharts (Frame.std 2 0) C
    ∀ {B : Susp (BiSusp L) ≃ₜ ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))},
      (∀ z, (B z).1 = 0 ↔ z ∈ (Δ.liftedSusp.kSuspStructure 0).sing) →
      (∀ z ∉ (Δ.liftedSusp.kSuspStructure 0).sing, ∀ e ∈ (Δ.liftedSusp.kSuspStructure 0).atlas, z ∈ e.source →
        ∀ c ∈ (lineSheetDev (Frame.std 2 0) C Δ).model.aeAtlas, B z ∈ c.source →
          ∃ g : 𝐈 2, ∀ᶠ w in 𝓝 z, e w = sheetChart (g • (c (B w) : 𝕄 2))) →
      ∀ {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}, x ∈ φ.source → (B (φ x)).1 = 0 →
        ((FlatCones.kStructure M).IsIso (Δ.liftedSusp.kSuspStructure 0) φ ↔
          SingularChartStructure.IsIso (G := 𝐈 2) (X := 𝕄 2) S.toChartStructure
            (lineSheetDev (Frame.std 2 0) C Δ).model.toChartStructure (φ.trans B.toOpenPartialHomeomorph)) := by
  letI := sheetCharts (Frame.std 2 0) C
  intro B hB1 hB2 φ hxφ hx0
  let N := (lineSheetDev (Frame.std 2 0) C Δ).model
  have hM := isMaximalAEAtlas_aeAtlas (𝐈 2) (𝕄 2) M
  have hN : IsMaximalAEAtlas (𝐈 2) (X := 𝕄 2) N.aeAtlas := N.isMaximalAEAtlas_aeAtlas
  have hsrc : ∀ y, y ∈ (φ.trans B.toOpenPartialHomeomorph).source ↔ y ∈ φ.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source]; simp
  constructor
  · intro h
    -- off the line, a chart of the model after the map differs from a chart of `M` by an isometry
    have hcomp : ∀ y ∈ φ.source, y ∉ Sing (𝐈 2) (𝕄 2) M → ∀ c ∈ N.aeAtlas, B (φ y) ∈ c.source →
        ∀ c' ∈ aeAtlas (𝐈 2) (𝕄 2) M, y ∈ c'.source → ∃ g : 𝐈 2, ∀ᶠ w in 𝓝 y, (c (B (φ w)) : 𝕄 2) = g • c' w := by
      intro y hy hys c hc hyc c' hc' hyc'
      have hk : φ y ∉ (Δ.liftedSusp.kSuspStructure 0).sing := fun h' => hys ((h.1 y hy).1 h')
      obtain ⟨e, he, hye⟩ := (Δ.liftedSusp.kSuspStructure 0).exists_chart hk
      obtain ⟨g, hg⟩ := hB2 _ hk e he hye c hc hyc
      obtain ⟨g₀, hg₀⟩ := h.2 y hy hys _ (FlatCones.trans_mem_atlas hc') ⟨hyc', trivial⟩ e he hye
      have h3 : ∀ᶠ w in 𝓝 y, sheetChart (g • (c (B (φ w)) : 𝕄 2)) = g₀ • sheetChart (c' w) := by
        filter_upwards [(φ.continuousAt hy).eventually hg, hg₀] with w h1 h2
        exact h1.symm.trans h2
      obtain ⟨i, hi⟩ := FlatCones.exists_kIso_eq h3.self_of_nhds
      refine ⟨g⁻¹ * i, ?_⟩
      filter_upwards [h3] with w hw
      rw [hi, FlatCones.kIso_smul] at hw
      rw [mul_smul, ← flatPt_injective hw, inv_smul_smul]
    -- so the point `x` goes to a singular point of the model, and the whole sheet is singular
    have hsx : letI := N; B (φ x) ∈ Sing (𝐈 2) (𝕄 2) (ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) := by
      letI := N
      intro hreg
      obtain ⟨c, hc, hxc⟩ := mem_support.1 hreg
      refine hx (mem_support.2 ⟨(φ.trans B.toOpenPartialHomeomorph).trans c, hM.mem_of_compatible fun c' hc' y hy => ?_,
        ⟨(hsrc x).2 hxφ, hxc⟩⟩)
      have hyφ := (hsrc y).1 hy.1.1
      obtain ⟨g, hg⟩ := hcomp y hyφ (fun h' => h' (mem_support.2 ⟨c', hc', hy.2⟩)) c hc hy.1.2 c' hc' hy.2
      refine ⟨g⁻¹, hg.mono fun w hw => ?_⟩
      show c' w = g⁻¹ • (c (B (φ w)) : 𝕄 2)
      rw [hw, inv_smul_smul]
    have hN1 : N.toChartStructure.sing = {x | x.1 = 0} :=
      (lineSheetDev (Frame.std 2 0) C Δ).sing_eq (v := (B (φ x)).2) (by
        have h4 : B (φ x) = (0, (B (φ x)).2) := Prod.ext hx0 rfl
        rw [h4] at hsx; exact hsx)
    refine ⟨fun y hy => ?_, fun y hy hys c' hc' hyc' c hc hyc =>
      hcomp y ((hsrc y).1 hy) hys c hc hyc c' hc' hyc'⟩
    rw [hN1]
    exact (hB1 (φ y)).trans (h.1 y ((hsrc y).1 hy))
  · intro h
    have hsx : B (φ x) ∈ N.toChartStructure.sing := (h.1 x ((hsrc x).2 hxφ)).2 hx
    have hN1 : N.toChartStructure.sing = {x | x.1 = 0} :=
      (lineSheetDev (Frame.std 2 0) C Δ).sing_eq (v := (B (φ x)).2) (by
        have h4 : B (φ x) = (0, (B (φ x)).2) := Prod.ext hx0 rfl
        rw [h4] at hsx; exact hsx)
    have hs : ∀ y ∈ φ.source, φ y ∈ (Δ.liftedSusp.kSuspStructure 0).sing ↔ y ∈ Sing (𝐈 2) (𝕄 2) M := fun y hy => by
      have h1 := h.1 y ((hsrc y).2 hy)
      rw [hN1] at h1
      exact (hB1 (φ y)).symm.trans h1
    refine ⟨hs, ?_⟩
    rintro y hy hys _ ⟨c', hc', -, rfl⟩ hyc' e he hye
    have hk : φ y ∉ (Δ.liftedSusp.kSuspStructure 0).sing := fun h' => hys ((hs y hy).1 h')
    have hr : B (φ y) ∉ N.toChartStructure.sing := by rw [hN1]; exact fun h' => hk ((hB1 _).1 h')
    obtain ⟨c, hc, hyc⟩ := N.toChartStructure.exists_chart hr
    obtain ⟨g, hg⟩ := hB2 _ hk e he hye c hc hyc
    obtain ⟨g', hg'⟩ := h.2 y ((hsrc y).2 hy) hys c' hc' hyc'.1 c hc hyc
    refine ⟨FlatCones.kIso (g * g'), ?_⟩
    filter_upwards [(φ.continuousAt hy).eventually hg, hg'] with w h1 h2
    show e (φ w) = FlatCones.kIso (g * g') • sheetChart (c' w)
    have h3 : (c (B (φ w)) : 𝕄 2) = g' • c' w := h2
    rw [h1, h3, FlatCones.kIso_smul, mul_smul]

/-- **For `n = 2` the type of a sheet is the type of record of a line (DEC-254)**: for a singular point `x` of a singular flat spacetime
of dimension `2 + 1`, « `x` is on a sheet of type `c` » iff `x` is on a singular line of class `c`. -/
theorem hasSheetType_iff_hasLineClass {x : M} (hx : x ∈ Sing (𝐈 2) (𝕄 2) M) (c : Set LinkType) :
    HasSheetType 0 (M := M) (S := S) x c ↔ (FlatCones.kStructure M).HasLineClass x c := by
  constructor
  · rintro ⟨-, P, hP, L, _, _, _, hC, Δ₀, φ, hxφ, h0, hφ, rfl⟩
    obtain ⟨R, hR⟩ := exists_isSheetIso_line hP hC
    obtain ⟨Δ⟩ := (R.circle hC).nonempty_devData
    letI := sheetCharts (Frame.std 2 0) (R.circle hC)
    have hP' : finrank ℝ ((Frame.std 2 0).leaf (ℝ ∙ (((R.circle hC).pt : HS 2) : 𝕄 2))) = 0 + 1 := by
      rw [Frame.finrank_leaf, finrank_span_singleton (raySphere_ne_zero _), add_comm]
    obtain ⟨I⟩ := hR.nonempty_iso hP' Δ₀ (lineSheetDev (Frame.std 2 0) (R.circle hC) Δ)
    obtain ⟨Ψ, -, h2, h3, -⟩ := I.exists_model_iso hP'
    obtain ⟨B, hB1, hB2⟩ := exists_bridge Δ
    set e := φ.trans Ψ.toOpenPartialHomeomorph with he
    have h4 := hφ.trans (isIso_of_isAEMorphismOf h3)
    have hxe : x ∈ e.source := by rw [he, OpenPartialHomeomorph.trans_source]; exact ⟨hxφ, trivial⟩
    have h5 : (e.trans B.symm.toOpenPartialHomeomorph).trans B.toOpenPartialHomeomorph = e := by
      rw [OpenPartialHomeomorph.trans_assoc, ← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.symm_trans_self,
        Homeomorph.refl_toOpenPartialHomeomorph, OpenPartialHomeomorph.trans_refl]
    have hxe' : x ∈ (e.trans B.symm.toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxe, trivial⟩
    have h6 : (B ((e.trans B.symm.toOpenPartialHomeomorph) x)).1 = 0 := by
      show (B (B.symm (Ψ (φ x)))).1 = 0
      rw [B.apply_symm_apply]; exact (h2 _).2 h0
    have h7 := (isIso_bridge_iff Δ hx hB1 hB2 hxe' h6).2 (by rw [h5]; exact h4)
    have h8 := FlatCones.isSingLinePointVia_of_isIso Δ h7.symm (OpenPartialHomeomorph.map_source _ hxe')
      ((hB1 _).1 h6)
    rw [OpenPartialHomeomorph.left_inv _ hxe'] at h8
    exact ⟨L, _, R.circle hC, Δ, h8, (sheetClass_eq hP hC R).symm⟩
  · rintro ⟨L, _, C, Δ, ⟨φ, hxφ, -, hφ⟩, rfl⟩
    letI := sheetCharts (Frame.std 2 0) C
    obtain ⟨B, hB1, hB2⟩ := exists_bridge Δ
    have h0 : (B (φ x)).1 = 0 := (hB1 _).2 ((hφ.1 x hxφ).2 hx)
    have h1 := (isIso_bridge_iff Δ hx hB1 hB2 hxφ h0).1 hφ
    exact ⟨hx, (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)), _, L, _, sheetCharts (Frame.std 2 0) C,
      hasGroupoid_sheetCharts (Frame.std 2 0) C, C.isCircle, lineSheetDev (Frame.std 2 0) C Δ,
      φ.trans B.toOpenPartialHomeomorph, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxφ, trivial⟩, h0, h1,
      sheetClass_line (Frame.std 2 0) C⟩

end Dim3

end GX.Leaf

namespace GX.Leaf

/-- `ℝ^{1,d}`. -/
local notation "𝕄" => Causal.Minkowski

/-- `ℝᵐ`. -/
local notation "𝔼" m => EuclideanSpace ℝ (Fin m)

/-- `Isom₀(ℝ^{1,d})`. -/
local notation "𝐈" => Causal.Flat.isom

open Causal.Flat (lorentz linearPart)
open Module

/-! ### A singular point of a flat spacetime of dimension `2 + 1`, times `ℝᵐ` -/

attribute [local instance] locallyConnected_mink locallyConnected_sheet locallyConnected_model

section Product

variable {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N'] [LocallyConnectedSpace N] [LocallyConnectedSpace N']

theorem smul_three {G X : Type*} [Group G] [MulAction G X] {a g b : G} {p q r s : X} (h₁ : q = a • p) (h₂ : r = g • q)
    (h₃ : s = b • r) : s = (b * g * a) • p := by rw [h₃, h₂, h₁, mul_smul, mul_smul]

/-- An isomorphism of open sets, times the identity, is an isomorphism for the products by `ℝᵐ`. -/
theorem isIso_prod_refl {k m : ℕ} (F : Frame k m) [S₁ : SingularGXStructure (𝐈 k) (𝕄 k) N]
    [S₂ : SingularGXStructure (𝐈 k) (𝕄 k) N'] {φ : OpenPartialHomeomorph N N'}
    (h : S₁.toChartStructure.IsIso S₂.toChartStructure φ) :
    (F.model.prodStructure (N := N)).toChartStructure.IsIso (F.model.prodStructure (N := N')).toChartStructure
      (φ.prod (OpenPartialHomeomorph.refl (𝔼 m))) := by
  have hs₁ : (F.model.prodStructure (N := N)).toChartStructure.sing = Sing (𝐈 k) (𝕄 k) N ×ˢ (univ : Set (𝔼 m)) :=
    F.model.sing_prod
  have hs₂ : (F.model.prodStructure (N := N')).toChartStructure.sing = Sing (𝐈 k) (𝕄 k) N' ×ˢ (univ : Set (𝔼 m)) :=
    F.model.sing_prod
  refine ⟨fun x hx => ?_, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
  · rw [hs₁, hs₂, mem_prod, mem_prod]
    simp only [mem_univ, and_true]
    exact h.1 x.1 hx.1
  · rw [hs₁] at hxs
    have hx1 : x.1 ∉ Sing (𝐈 k) (𝕄 k) N := fun h' => hxs ⟨h', trivial⟩
    have hx2 : φ x.1 ∉ Sing (𝐈 k) (𝕄 k) N' := fun h' => hx1 ((h.1 x.1 hx.1).1 h')
    obtain ⟨c, hc, hxc⟩ := mem_support.1 (not_not.1 hx1)
    obtain ⟨c', hc', hxc'⟩ := mem_support.1 (not_not.1 hx2)
    obtain ⟨g, hg⟩ := h.2 x.1 hx.1 hx1 c hc hxc c' hc' hxc'
    obtain ⟨a, ha⟩ := (F.model.prodStructure (N := N)).isMaximalAEAtlas_aeAtlas.1.1.eventually_smul_eq he
      (F.model.charts_subset ⟨c, hc, rfl⟩) hxe (F.model.mem_chart_source.2 hxc)
    have hyc' : ((φ x.1, x.2) : N' × 𝔼 m) ∈ (F.model.chart c').source := F.model.mem_chart_source.2 hxc'
    obtain ⟨b, hb⟩ := (F.model.prodStructure (N := N')).isMaximalAEAtlas_aeAtlas.1.1.eventually_smul_eq
      (F.model.charts_subset ⟨c', hc', rfl⟩) he' hyc' hxe'
    have hcont : ContinuousAt (fun z : N × 𝔼 m => ((φ z.1, z.2) : N' × 𝔼 m)) x :=
      ((φ.continuousAt hx.1).comp continuousAt_fst).prodMk continuousAt_snd
    refine ⟨b * F.model.ρ g * a, ?_⟩
    filter_upwards [ha, hcont.eventually hb, continuous_fst.continuousAt.eventually hg] with z h1 h2 h3
    have h4 : F.model.chart c' (φ z.1, z.2) = F.model.ρ g • F.model.chart c z := by
      rw [F.model.chart_apply, F.model.chart_apply]
      show F.model.σ (c' (φ z.1), z.2) = _
      rw [h3, F.model.smul_eq]
    exact smul_three h1 h4 h2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The model along the line `ℝ p`, times `ℝᵐ`, is the model along the sheet `F(ℝ p × ℝᵐ)`, over the same circle. -/
theorem exists_line_prod (Δ : C.DevData) (m : ℕ) :
    letI := sheetCharts (Frame.std 2 0) C; letI := sheetCharts (Frame.std 2 m) C
    letI : SingularGXStructure (𝐈 2) (𝕄 2) (ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) :=
      (lineSheetDev (Frame.std 2 0) C Δ).model
    ∃ J : ((ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) × 𝔼 m) ≃ₜ
        ℂ × (Frame.std 2 m).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)),
      (∀ x, (J x).1 = x.1.1) ∧
      IsAEMorphismOf (𝐈 (2 + m)) ((Frame.std 2 m).model.prodStructure
        (N := ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)))).aeAtlas
        (lineSheetDev (Frame.std 2 m) C Δ).model.aeAtlas J := by
  letI := sheetCharts (Frame.std 2 0) C
  letI := sheetCharts (Frame.std 2 m) C
  letI S₀ : SingularGXStructure (𝐈 2) (𝕄 2) (ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) :=
    (lineSheetDev (Frame.std 2 0) C Δ).model
  let j : (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)) ≃ₜ (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)) :=
    ((Frame.std 2 0).leafHomeo _).symm.trans
      (((Homeomorph.refl _).prodCongr (Homeomorph.homeomorphOfUnique (𝔼 0) PUnit.{1})).trans (Homeomorph.prodPUnit _))
  have hj : ∀ l : (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)), ((j l : 𝕄 2) : 𝕄 2) = (l : 𝕄 (2 + 0)) := fun l => by
    obtain ⟨⟨a, b⟩, rfl⟩ := ((Frame.std 2 0).leafHomeo _).surjective l
    have h1 : j ((Frame.std 2 0).leafHomeo _ (a, b)) = a := by
      show (((Frame.std 2 0).leafHomeo _).symm ((Frame.std 2 0).leafHomeo _ (a, b))).1 = a
      rw [Homeomorph.symm_apply_apply]
    rw [h1, Frame.coe_leafHomeo, Subsingleton.elim b 0]
    exact (std_zero_apply (a : 𝕄 2)).symm
  let J : ((ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) × 𝔼 m) ≃ₜ
      ℂ × (Frame.std 2 m).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)) :=
    (Homeomorph.prodAssoc _ _ _).trans ((Homeomorph.refl ℂ).prodCongr
      ((j.prodCongr (Homeomorph.refl (𝔼 m))).trans ((Frame.std 2 m).leafHomeo _)))
  refine ⟨J, fun _ => rfl, ?_⟩
  refine (Frame.std 2 m).model.isAEMorphismOf_cylinder (D := leafDev _ (lineSheetDev (Frame.std 2 0) C Δ).u)
    (lineSheetDev (Frame.std 2 0) C Δ).isLocalHomeomorph_leafDev (lineSheetDev (Frame.std 2 0) C Δ).cylCharts_subset
    (lineSheetDev (Frame.std 2 m) C Δ).model.isMaximalAEAtlas_aeAtlas
    (lineSheetDev (Frame.std 2 m) C Δ).isLocalHomeomorph_leafDev (lineSheetDev (Frame.std 2 m) C Δ).cylCharts_subset J
    (Θ := fun x => (x.1.1, x.1.2.1, (Frame.std 2 m).leafHomeo _ (j x.1.2.2, x.2))) ?_ (fun _ _ => rfl) fun y w => ?_
  · have h1 := ((Frame.std 2 m).leafHomeo (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))).continuous
    have h2 := j.continuous
    fun_prop
  · show (Frame.std 2 m) (j y.2.2, w) + (y.1 : ℝ) • (Frame.std 2 m) (Δ.vlift y.2.1, 0) =
      (Frame.std 2 m) (((y.2.2 : 𝕄 (2 + 0)) + (y.1 : ℝ) • (Frame.std 2 0) (Δ.vlift y.2.1, 0) : 𝕄 (2 + 0)), w)
    rw [std_zero_apply, ← Frame.smul_fst, ← Frame.add_apply, hj]
    congr 1
    exact Prod.ext rfl (add_zero w)

/-- **A singular point of a line of type `c`, times `ℝᵐ`, is on a sheet of type `c`**: if `x ∈ N`, `N` a singular flat spacetime of dimension
`2 + 1`, is on a line of class `c`, each `(x, w) ∈ N × ℝᵐ` is on a sheet of type `c`. -/
theorem HasSheetType.prod [S : SingularGXStructure (𝐈 2) (𝕄 2) N] {x : N} {c : Set LinkType}
    (h : HasSheetType 0 (M := N) (S := S) x c) (m : ℕ) (w : 𝔼 m) :
    HasSheetType m (M := N × 𝔼 m) (S := flatProd N 2 m) (x, w) c := by
  have hx : x ∈ Sing (𝐈 2) (𝕄 2) N := h.1
  obtain ⟨L, _, C, Δ, ⟨φ, hxφ, -, hφ⟩, rfl⟩ := (hasSheetType_iff_hasLineClass hx c).1 h
  letI := sheetCharts (Frame.std 2 0) C
  letI := sheetCharts (Frame.std 2 m) C
  haveI := hasGroupoid_sheetCharts (Frame.std 2 m) C
  obtain ⟨B, hB1, hB2⟩ := exists_bridge Δ
  have h0 : (B (φ x)).1 = 0 := (hB1 _).2 ((hφ.1 x hxφ).2 hx)
  have h1 := (isIso_bridge_iff Δ hx hB1 hB2 hxφ h0).1 hφ
  letI S₀ : SingularGXStructure (𝐈 2) (𝕄 2) (ℂ × (Frame.std 2 0).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) :=
    (lineSheetDev (Frame.std 2 0) C Δ).model
  obtain ⟨J, hJ, hJ'⟩ := exists_line_prod Δ m
  have h2 := (isIso_prod_refl (Frame.std 2 m) (S₁ := S) (S₂ := S₀) h1).trans (isIso_of_isAEMorphismOf hJ')
  have hP : finrank ℝ ((Frame.std 2 m).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2))) = m + 1 := by
    rw [Frame.finrank_leaf, finrank_span_singleton (raySphere_ne_zero C.pt), add_comm]
  refine ⟨?_, (Frame.std 2 m).leaf (ℝ ∙ ((C.pt : HS 2) : 𝕄 2)), hP, L, _, _, hasGroupoid_sheetCharts (Frame.std 2 m) C,
    C.isCircle, lineSheetDev (Frame.std 2 m) C Δ, _, ?_, ?_, h2, sheetClass_line (Frame.std 2 m) C⟩
  · have h3 : letI := flatProd N 2 m
        Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (N × 𝔼 m) = Sing (𝐈 2) (𝕄 2) N ×ˢ (univ : Set (𝔼 m)) :=
      (Frame.std 2 m).model.sing_prod
    rw [h3]; exact ⟨hx, trivial⟩
  · simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨⟨⟨hxφ, trivial⟩, trivial⟩, trivial⟩
  · exact (hJ _).trans h0

end Product

section Instances

open scoped Real

/-- **The string of angle `α ≠ 2π` is a sheet of time-like type and angle `α`**: each point of the sheet of `𝔼_α × ℝᵐ` is on a sheet
of type `{.timelike true α, .timelike false α}`, and of no other. -/
theorem string_hasSheetType_iff {α : ℝ} (h : 0 < α) (h2 : α ≠ 2 * π) (m : ℕ) {x : MassModel α × 𝔼 m}
    (hx : letI := stringStructure h m; x ∈ Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m)) (c : Set LinkType) :
    letI := stringStructure h m
    HasSheetType m x c ↔ c = {.timelike true α, .timelike false α} := by
  letI := BTZType.coneStructure h
  haveI := locallyConnectedSpace_massModel h
  letI := stringStructure h m
  have hS : Sing (𝐈 (2 + m)) (𝕄 (2 + m)) (MassModel α × 𝔼 m) =
      Sing (𝐈 2) (𝕄 2) (MassModel α) ×ˢ (univ : Set (𝔼 m)) := (Frame.std 2 m).model.sing_prod
  rw [hS] at hx
  have hs : FlatCones.massAxis α = Sing (𝐈 2) (𝕄 2) (MassModel α) := FlatCones.massKStructure_sing h h2
  have hk : FlatCones.massKStructure h = FlatCones.kStructure (MassModel α) := FlatCones.markedStructure_eq _ _ hs
  have h3 : HasSheetType m x {.timelike true α, .timelike false α} := by
    refine HasSheetType.prod (x := x.1) ?_ m x.2
    refine (hasSheetType_iff_hasLineClass hx.1 _).2 ?_
    have h4 : x.1 ∈ FlatCones.massAxis α := by rw [hs]; exact hx.1
    rw [← hk]
    exact (FlatCones.mass_hasLineClass_iff h h4 _).2 rfl
  exact ⟨fun h' => h'.unique h3, fun h' => h' ▸ h3⟩

end Instances

end GX.Leaf
