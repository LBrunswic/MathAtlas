import GX.BBS.ParticleStructure
import GX.BBS.HSPositiveMass

/-!
# BBS § 3: the elliptic `(Γ_p, ℓ(p))`-circle of every cone angle

Target `T-bbs-elliptic-every-angle` (`roadmap/roadmap.toml`; a research target of
`papers/bbs/NOTES-3+1.md` N45 § 3, no label of its own, so nothing is marked; DEC-213 (widened:
definitional choices), DEC-214, DEC-217, DEC-288 (a)). Source `papers/bbs/legacy/labeled/colI_v1.tex`.
Imports the strict `GX.BBS.ParticleStructure` and `GX.BBS.HSPositiveMass` only (no Lorentzian
import, DEC-33 unaffected). **0 `sorry`**, standard axioms only.

* **The rotations of `Γ_p`** (§ 1): at a time-like `p`, for every unit complex number `a`,
  `GX.TFrame.gammaRot F a ∈ Γ_p` (`F : GX.TFrame p` a frame with `p` on its time axis) is the
  rotation of `T_p HS²` by `a`: it fixes the time coordinate and multiplies the space coordinate by
  `a` (`GX.TFrame.ta_gammaRot`, `GX.TFrame.cz_gammaRot`). `GX.gammaHalfTurn` is the case `a = −1`
  up to the choice of frame. Read through the developing cover `GX.linkCover` of an oriented
  `θ`: `GX.exists_linkCover_add_eq_smul` (one `θ` for all angles: for every real `α` some
  `ρ_α ∈ Γ_p` with `linkCover p θ (t + α/π) = ρ_α • linkCover p θ t` for all `t`).
* **The circle** (§ 2): `GX.exists_elliptic_coneAngle` — for every time-like `p` and every
  `θ > 0`, a `(Γ_p, ℓ(p))`-circle `ℝ/⟨R̃(2θ)⟩` with `C.pt = p`, cone angle `θ` and lifted
  holonomy the rotation lift `GX.GTilde.rot (2θ)` (DEC-217: a link's angle is twice its cone
  angle); `GX.exists_elliptic_coneAngle_iff` — at a time-like `p` the cone angles realised are
  exactly the positive reals (`GX.GammaLinkCircle.coneAngle_pos_of_timelike`). This generalises
  `GX.exists_elliptic_pi` (`θ = π`, holonomy `δ = R̃(2π)`) and `GX.HSCheminsing.exists_mass_neg`
  (`θ = 3π`, `δ³`).
* **The corollary** (§ 3, every `κ`): `GX.exists_isParticleStructure_coneAngle` — `e(𝔢(L))` is a
  particle structure whose every singular point has cone angle `θ`, and it is a massive particle
  structure iff `θ < 2π`.
* **Instances** (§ 4): `GX.exists_isParticleStructure_coneAngle_half_pi` (`θ = π/2`, massive),
  `…_pi` (`θ = π`, massive), `…_two_pi` (`θ = 2π`, not massive), `…_five_pi` (`θ = 5π`, not
  massive), at the pole and every `κ`.

> Let $S$ be a hyperbolic surface with one cone point $p$ of angle
> $\theta$. (l.2791–2792)
>
> The circle. `IsParticleStructure` needs a `GammaLinkCircle` of cone angle `θ` with a time-like
> point, for **every** `θ > 0`. (`papers/bbs/NOTES-3+1.md` l.8257–8258, N45 § 3, [r])

## Hypothesis checklist

| N45 § 3 / target | here |
|---|---|
| « every time-like `p` » | ✓ `hp : Q(p) < 0` |
| « every `θ > 0` » | ✓ `0 < θ`; necessary (`exists_elliptic_coneAngle_iff`) |
| `ρ_θ ∈ Γ_p` the rotation of `T_p` by `θ` | ✓ `GX.TFrame.gammaRot`, in a frame; on `ℓ(p)`, `GX.exists_linkCover_add_eq_smul` |
| lifted holonomy `GTilde.rot (2θ)` | ✓ the circle carries a lifted developing pair with holonomy `rot (2θ)` |
| « massive iff `θ < 2π` » | ✓ for the structure `e(𝔢(L))`, through the invariance of the cone angle at a point |

## SCOPE (disclosed)

* **(a) The frame.** The rotation is built in a frame `F : TFrame p`, not intrinsically; its sign
  convention against an oriented `θ` is the sign `σ = ±1` of `GX.TFrame.exists_theta`, absorbed
  by rotating by `σ α`.
* **(b) Not claimed.** Uniqueness of the circle of cone angle `θ` up to isomorphism, and whether
  the circle of cone angle `2π` is the regular one (argued: `R̃(4π) = δ²`, so it is `ℓ(p)`), are
  not formalized here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The rotations of `Γ_p` at a time-like `p` -/

section Rotation

/-- **The rotation of `ℝ²` by a unit complex number `a`**, as an element of `SO(2)`, read through
the orthonormal basis `(1, i)` of `ℂ`. -/
def specialOrthOfCircle (a : Circle) : SpecialOrth (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
      Complex.orthonormalBasisOneI.repr, by
    show LinearMap.det (((Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
      Complex.orthonormalBasisOneI.repr).toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1
    have h : ((((Complex.orthonormalBasisOneI.repr.symm.trans (rotation a)).trans
        Complex.orthonormalBasisOneI.repr).toLinearEquiv :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) =
        (Complex.orthonormalBasisOneI.repr.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
          ((rotation a).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ
          (Complex.orthonormalBasisOneI.repr.toLinearEquiv.symm :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ) :=
      LinearMap.ext fun z => rfl
    rw [h, LinearMap.det_conj]
    exact det_rotation a⟩

theorem specialOrthOfCircle_apply (a : Circle) (x : EuclideanSpace ℝ (Fin 2)) :
    ((specialOrthOfCircle a : SpecialOrth (EuclideanSpace ℝ (Fin 2))) :
      EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) x =
      Complex.orthonormalBasisOneI.repr ((a : ℂ) * Complex.orthonormalBasisOneI.repr.symm x) :=
  rfl

namespace TFrame

variable {p : HS 2} (F : TFrame p)

/-- **The rotation by `a` about `p`**, `A R_a A⁻¹` in the frame `F`: an element of `Γ_p`. -/
def gammaRot (a : Circle) : GammaP p :=
  ⟨F.A * HS.rot (specialOrthOfCircle a) * F.A⁻¹, by
    show ((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (((HS.rot (specialOrthOfCircle a) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (F.co p)) = p
    rw [F.co_p, map_smul, HS.rot_apply]
    have h0 : (Causal.Flat.timeUnit 2 : 𝕄).2 = 0 := rfl
    rw [h0, map_zero]
    have h1 : ((Causal.Flat.timeUnit 2 : 𝕄).1, (0 : EuclideanSpace ℝ (Fin 2))) =
        Causal.Flat.timeUnit 2 := by rw [← h0]
    rw [h1, F.hp, map_smul]⟩

theorem co_gammaRot (a : Circle) (y : 𝕄) :
    F.co (((F.gammaRot a : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y) =
      ((HS.rot (specialOrthOfCircle a) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (F.co y) := by
  show ((F.A⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (((F.A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
    (((HS.rot (specialOrthOfCircle a) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (F.co y))) = _
  rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
  rfl

theorem cz_eq (y : 𝕄) : F.cz y = Complex.orthonormalBasisOneI.repr.symm (F.co y).2 := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [cz]

theorem ta_gammaRot (a : Circle) (y : 𝕄) :
    F.ta (((F.gammaRot a : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y) = F.ta y := by
  rw [ta, co_gammaRot, HS.rot_apply]
  rfl

theorem cz_gammaRot (a : Circle) (y : 𝕄) :
    F.cz (((F.gammaRot a : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y) = (a : ℂ) * F.cz y := by
  rw [cz_eq, co_gammaRot, HS.rot_apply, specialOrthOfCircle_apply,
    LinearIsometryEquiv.symm_apply_apply, cz_eq]

end TFrame

/-- **`Γ_p` contains the rotation of `ℓ(p)` by every angle**, read through `linkCover`: at a
time-like `p` there is an oriented `θ` such that for every real `α` some `ρ ∈ Γ_p` satisfies
`linkCover p θ (t + α/π) = ρ • linkCover p θ t` for all `t` (`α = π`: the half-turn). -/
theorem exists_linkCover_add_eq_smul {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) :
    ∃ θ : TpHS p ≃ₗ[ℝ] ℂ, IsOrientedTangent p θ ∧ ∀ α : ℝ, ∃ ρ : GammaP p,
      ∀ t, linkCover p θ (t + α / π) = ρ • linkCover p θ t := by
  obtain ⟨F⟩ := exists_tFrame hp
  obtain ⟨θ, hθ, σ, hσ, hdir⟩ := F.exists_theta
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨θ, hθ, fun α => ⟨F.gammaRot (Circle.exp (σ * α)), fun t => ?_⟩⟩
  obtain ⟨v, hv⟩ := F.theta.surjective (Circle.exp (σ * π * t) : ℂ)
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have hy : F.cz y = ((1 : ℝ) : ℂ) * (Circle.exp (σ * π * t) : ℂ) := by
    rw [Complex.ofReal_one, one_mul, ← hv]; rfl
  have hy0 : tpMk p y ≠ 0 := F.tpMk_ne_zero_iff.2 (by
    rw [hy, Complex.ofReal_one, one_mul]; exact Circle.coe_ne_zero _)
  have h1 := hdir y _ 1 one_pos hy
  have h2 := hdir (((F.gammaRot (Circle.exp (σ * α)) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y)
    (σ * π * t + σ * α) 1 one_pos (by
      rw [TFrame.cz_gammaRot, hy, Complex.ofReal_one, one_mul, one_mul, ← Circle.coe_mul,
        ← Circle.exp_add, add_comm])
  have h3 := dirOf_gammaP p (F.gammaRot (Circle.exp (σ * α))) hy0
  have e1 : σ * (σ * π * t) / π = t := by
    rw [show σ * (σ * π * t) = (σ * σ) * (π * t) by ring, hσ2, one_mul,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  have e2 : σ * (σ * π * t + σ * α) / π = t + α / π := by
    rw [show σ * (σ * π * t + σ * α) = (σ * σ) * (π * t + α) by ring, hσ2, one_mul, add_div,
      mul_div_cancel_left₀ _ Real.pi_ne_zero]
  rw [h1, e1] at h3
  rw [e2] at h2
  exact h2.symm.trans h3

end Rotation

/-! ## 2. The elliptic circle of every cone angle -/

section Circle

/-- **An elliptic `(Γ_p, ℓ(p))`-circle of every cone angle** `θ > 0` at every time-like `p`: the
circle `ℝ/⟨R̃(2θ)⟩`, with a lifted developing pair of holonomy the rotation lift `R̃(2θ)`. -/
theorem exists_elliptic_coneAngle {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.coneAngle = θ ∧ ∃ θ₀ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ₀ ∧
        ∃ (E : ℝ → L) (D : ℝ → ℝ), C.IsLiftedDev θ₀ E D (GTilde.rot (2 * θ)) := by
  obtain ⟨θ₀, hθ₀, hrot⟩ := exists_linkCover_add_eq_smul hp
  obtain ⟨ρ, hρ⟩ := hrot θ
  have hlt : ∀ x, x < GTilde.rot (2 * θ) x := fun x => by
    rw [GTilde.rot_apply]
    have : 0 < 2 * θ / (2 * π) := by positivity
    linarith
  have hDf : ∀ x, linkCover p θ₀ (GTilde.rot (2 * θ) x) = ρ • linkCover p θ₀ x := fun x => by
    rw [GTilde.rot_apply, mul_div_mul_left θ π two_ne_zero]
    exact hρ x
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ :=
    exists_gammaLinkCircle_quotient_of_forall_lt p
      (isCoveringMap_linkCover p θ₀).isLocalHomeomorph hlt hDf
  have hD : (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ₀ E ψ (GTilde.rot (2 * θ)) :=
    ⟨hE, hψc, hψm, hdev, hψf⟩
  refine ⟨L, inferInstance, GammaLinkCircle.mk p cs hcs hL, rfl, ?_, θ₀, hθ₀, E, ψ, hD⟩
  rw [GammaLinkCircle.coneAngle_eq (C := GammaLinkCircle.mk p cs hcs hL) hθ₀ hD,
    GTilde.angle_rot]
  ring

/-- **The cone angles of the `(Γ_p, ℓ(p))`-circles at a time-like `p` are exactly the positive
reals.** -/
theorem exists_elliptic_coneAngle_iff {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) (θ : ℝ) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.coneAngle = θ) ↔ 0 < θ := by
  constructor
  · rintro ⟨L, _, C, hpt, hθ⟩
    rw [← hθ]
    exact C.coneAngle_pos_of_timelike (hpt ▸ hp)
  · intro hθ
    obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle hp hθ
    exact ⟨L, inferInstance, C, hpt, hca⟩

end Circle

/-! ## 3. The particle structure of every cone angle -/

section Particle

/-- **`e(𝔢(L))` is a particle structure of cone angle `θ`**, every `κ`, every time-like `p`,
every `θ > 0`: every vertex reading of every singular point is time-like of cone angle `θ`, and
the structure is massive iff `θ < 2π`. -/
theorem exists_isParticleStructure_coneAngle {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0)
    {θ : ℝ} (hθ : 0 < θ) (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = p ∧ C.coneAngle = θ ∧ (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
      (∀ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing, ∀ (L' : Type) [TopologicalSpace L']
        (C' : GammaLinkCircle L') (Δ' : C'.DevData),
        (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia x Δ' →
          Causal.Flat.minkQ ((C'.pt : HS 2) : 𝕄) < 0 ∧ C'.coneAngle = θ) ∧
      ((Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure ↔ θ < 2 * π) := by
  obtain ⟨L, _, C, hpt, hca, -⟩ := exists_elliptic_coneAngle hp hθ
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp' : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 := hpt ▸ hp
  have hall : ∀ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing, ∀ (L' : Type) [TopologicalSpace L']
      (C' : GammaLinkCircle L') (Δ' : C'.DevData),
      (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia x Δ' →
        Causal.Flat.minkQ ((C'.pt : HS 2) : 𝕄) < 0 ∧ C'.coneAngle = θ := by
    intro x hx L' _ C' Δ' h'
    rw [Δ.kSuspStructure_sing_eq κ] at hx
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨e, hq⟩ := h'.coneAngle_eq_of_timelike (Δ.isSingLinePointVia_singLine κ s) hp'
    exact ⟨hq, e.trans hca⟩
  refine ⟨L, inferInstance, C, Δ, hpt, hca, Δ.isParticleStructure κ hp', hall, ?_⟩
  constructor
  · intro hA
    have hx : singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
      rw [Δ.kSuspStructure_sing_eq κ]; exact ⟨0, rfl⟩
    obtain ⟨L', _, C', Δ', h', hq', hθ'⟩ := hA _ hx
    rw [← (hall _ hx L' C' Δ' h').2]
    exact hθ'
  · intro h
    exact Δ.isMassiveParticleStructure κ hp' (hca ▸ h)

end Particle

/-! ## 4. Instances: `θ = π/2, π, 2π, 5π` at the pole -/

section Instances

/-- **Instance, `θ = π/2`**: a massive particle structure of cone angle `π/2`, every `κ`. -/
theorem exists_isParticleStructure_coneAngle_half_pi (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = π / 2 ∧ (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure := by
  obtain ⟨L, _, C, Δ, -, hca, hP, -, hM⟩ :=
    exists_isParticleStructure_coneAngle minkQ_pole_neg (θ := π / 2) (by positivity) κ
  exact ⟨L, inferInstance, C, Δ, hca, hP, hM.2 (by linarith [Real.pi_pos])⟩

/-- **Instance, `θ = π`**: a massive particle structure of cone angle `π`, every `κ`. -/
theorem exists_isParticleStructure_coneAngle_pi (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = π ∧ (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure := by
  obtain ⟨L, _, C, Δ, -, hca, hP, -, hM⟩ :=
    exists_isParticleStructure_coneAngle minkQ_pole_neg Real.pi_pos κ
  exact ⟨L, inferInstance, C, Δ, hca, hP, hM.2 (by linarith [Real.pi_pos])⟩

/-- **Instance, `θ = 2π`**: a particle structure of cone angle `2π` (mass `0`), not massive,
every `κ`. -/
theorem exists_isParticleStructure_coneAngle_two_pi (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = 2 * π ∧ C.mass = 0 ∧ (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        ¬ (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure := by
  obtain ⟨L, _, C, Δ, -, hca, hP, -, hM⟩ :=
    exists_isParticleStructure_coneAngle minkQ_pole_neg (θ := 2 * π) (by positivity) κ
  exact ⟨L, inferInstance, C, Δ, hca, GammaLinkCircle.mass_eq_zero_iff.2 hca, hP,
    fun h => lt_irrefl _ (hM.1 h)⟩

/-- **Instance, `θ = 5π`**: a particle structure of cone angle `5π` (negative mass), not
massive, every `κ`. -/
theorem exists_isParticleStructure_coneAngle_five_pi (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = 5 * π ∧ C.mass < 0 ∧ (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        ¬ (Δ.liftedSusp.kSuspStructure κ).IsMassiveParticleStructure := by
  obtain ⟨L, _, C, Δ, -, hca, hP, -, hM⟩ :=
    exists_isParticleStructure_coneAngle minkQ_pole_neg (θ := 5 * π) (by positivity) κ
  refine ⟨L, inferInstance, C, Δ, hca, ?_, hP, fun h => ?_⟩
  · rw [GammaLinkCircle.mass_neg_iff, hca]; linarith [Real.pi_pos]
  · have := hM.1 h; linarith [Real.pi_pos]

end Instances

end GX
