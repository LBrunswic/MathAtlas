import GX.BBS.HSPosposCausal

/-!
# The involution of the regular HS-torus swapping its two de Sitter regions

Research target `T-bbs-pospos-torus-swap` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N59
§ 2), on the surface of the first sentence of `bbsrem:pospos`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2162–2164), the torus of record `GX.hsTorusQuotient`
(DEC-281's quotient). No label is marked: `bbsrem:pospos` claims the surgery, not this symmetry;
`` `bbsrem:pospos` `` is only the source of « two de Sitter regions isometric to the region
`T′` », of which this file proves that the two regions are HS-isomorphic to each other. 0 `sorry`,
standard axioms only.

> consider a regular HS-surface made of one annular past hyperbolic region connected to one
> annular future hyperbolic region by two de Sitter regions isometric to the region
> $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}.
> (l.2162–2164)

## Main declarations (namespace `GX.TorusSwap`)

* **(1) `R_π`.** `GX.TorusSwap.rotPi = HS.rot (−1)`, `(t, x₁, x₂) ↦ (t, −x₁, −x₂)`
  (`…rotPi_mink3`), an involution (`…rotPi_mul_self`) with `R_π B_a = B_{−a} R_π`
  (`…rotPi_mul_boost`), so `R_π B_ζ R_π⁻¹ = B_ζ⁻¹` (`…rotPi_conj_boost`): it normalises `⟨B_ζ⟩`.
  On `HS²` it acts without rescaling (`…coe_rotPi_smul`), `P ∘ R_π = M`, `M ∘ R_π = P`
  (`…hsTorusP_rotPi_smul`, `…hsTorusM_rotPi_smul`), so `R_π Ω = Ω`
  (`…rotPi_smul_mem_hsTorusOmega_iff`), `F ∘ R_π = −F`, `X ∘ R_π = −X`, `Y ∘ R_π = −Y`
  (`…hsTorusF_rotPi_smul`, `…hsTorusX_rotPi_smul`, `…hsTorusY_rotPi_smul`), everywhere on `HS²`.
* **(2) `τ`.** `τ̃ = R_π` on `Ω` (`GX.TorusSwap.swapT`), with `τ̃ (n • σ) = n⁻¹ • τ̃ σ`
  (`…swapT_smul`) and `τ̃ τ̃ = id`; it descends to `GX.TorusSwap.swap` on the orbit space
  (`…swap_orbitMk`), a continuous involution (`…swap_swap`, `…continuous_swap`,
  `…swapHomeo`); as an open partial homeomorphism with source and target `univ`
  (`GX.TorusSwap.swapIso`) it is an **HS-automorphism of the torus**
  (`GX.TorusSwap.isIso_swapIso`): in a pair of charts it reads `g′ R_π g⁻¹`.
* **(3) Regions and leaves.** `τ (D_I) = D_J`, `τ (D_J) = D_I` (`…swap_image_DI`, `…swap_image_DJ`),
  `τ (ℍ²±(T)) = ℍ²±(T)` (`…swap_image_hypPart`), `τ (dS²(T)) = dS²(T)`; the closed `1`-leaves are
  equivariant under all of `SO₀(1,2)` (`…smul_mem_closure_leafOver_iff`), so `τ (K ζ u₀)` is the
  closed leaf `K ζ (R_π u₀)` (`…swap_image_K`), with `X(R_π u₀) = −X(u₀)`
  (`…hsTorusX_rotPi_smul_piece`). **`D_I ≅ D_J`**: `τ` restricts to an HS-isomorphism of the
  restricted structures (`GX.TorusSwap.regionI`, `…regionJ`, `…swapRegionHomeo`,
  `…isIso_swapRegion`).
* **(4) Loops.** `τ` maps closed causal curves to closed causal curves
  (`…isClosedCausalCurve_swap_comp`, through `GX.PosposCausal.isClosedCausalCurve_symm_comp`);
  `τ ∘ hsTorusLoopI = hsTorusLoopJ'` and the other three exchanges
  (`…swap_comp_hsTorusLoopI`, …), so `τ ∘ hsTorusLoopI` is a closed causal curve in `D_J`
  (`…isClosedCausalCurve_swap_comp_hsTorusLoopI`). Assembly: **`GX.TorusSwap.swap_spec`**;
  instance `ζ = 1`: `GX.TorusSwap.swap_one_instance`.

## Hypothesis checklist

| roadmap / N59 § 2 | here |
|---|---|
| `R_π := HS.rot (−1) ∈ SO₀(1,2)`, `R_π B_a R_π⁻¹ = B_{−a}` | ✓ `rotPi`, `rotPi_mul_boost`, `rotPi_conj_boost` |
| `P ∘ R_π = M`, `R_π Ω = Ω`, `F ∘ R_π = −F` on `Ω`, `X ∘ R_π = −X` on `dS² ∪ ∂ℍ²±` | ✓ on all of `HS²` (weakened: no domain hypothesis) |
| `τ̃ (n • σ) = n⁻¹ • τ̃ σ`, descends, `τ ∘ τ = id`, a homeomorphism | ✓ |
| `τ` (source `univ`) an HS-isomorphism of `hsTorusQuotient hζ` | ✓ `isIso_swapIso` |
| `τ (D_I) = D_J` and back, each `hypPart b` onto itself | ✓ |
| `τ (K ζ u₀)` = the image of `closure (leafOver 1 (R_π u₀))`, `X(R_π u₀) < 0` | ✓ `swap_image_K` (for every `u₀`; the sign for `X(u₀) > 0`) |
| `τ ∘ hsTorusLoopI` a closed causal curve in `D_J` | ✓, and it is `hsTorusLoopJ'` |
| « `D_J ≅ D_I = W_I/⟨B_ζ⟩` » | ✓ `isIso_swapRegion` (HS-isomorphism of the restricted structures) |
| instance `ζ = 1` | ✓ `swap_one_instance` |

## SCOPE (disclosed)

* **(a) What is settled.** Half of HSTorusModel's ⚠ « isometric to the region `T′` »: `D_J` is
  HS-isomorphic to `D_I = W_I/⟨B_ζ⟩`, and `W_I` is the `W` of l.2117–2119 by construction. The
  isometry with the `T′` of an abstract surface `Σ` is not stated (HSTorusModel SCOPE (b)).
* **(b) Not here.** The surgeries (T-bbs-pospos-both); that `τ` conjugates the whole
  `1`-foliation of the torus to itself (N59 § 2 argues it from the equivariance of `ι₁`; only the
  closed leaves `K` are transported here).
* **(c) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`isOpenMap_quotient_mk'_mul`, `Continuous.quotient_lift`, `Homeomorph.toOpenPartialHomeomorph`;
builds on the strict `GX.BBS.HSPosposCausal` (and through it `GX.BBS.HSPosposGlue`,
`GX.BBS.HSTorusModel`, `GX.BBS.HSQuotient`, `GX.BBS.HSApexDegree`); lean-causal only through them
(DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace TorusSwap

/-- `−1 ∈ SO(2)`. -/
def negOrth : SpecialOrth (EuclideanSpace ℝ (Fin 2)) :=
  ⟨LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2)), by
    show LinearMap.det ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = 1
    have : ((LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 2))).toLinearEquiv :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = (-1 : ℝ) • LinearMap.id :=
      LinearMap.ext fun v => by simp
    rw [this, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace, Fintype.card_fin]
    norm_num⟩

/-- **`R_π = HS.rot (−1)`**, `(t, x₁, x₂) ↦ (t, −x₁, −x₂)`. -/
def rotPi : Causal.Flat.lorentz 2 := HS.rot negOrth

theorem rotPi_apply (v : 𝕄) : (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v = (v.1, -v.2) := rfl

theorem rotPi_mink3 (t x y : ℝ) : (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 t x y) = mink3 t (-x) (-y) := by
  rw [rotPi_apply]
  exact mink3_ext rfl (by simp) (by simp)

theorem norm_rotPi (v : 𝕄) : ‖(rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v‖ = ‖v‖ := by
  rw [rotPi_apply, Prod.norm_def, Prod.norm_def, norm_neg]

theorem rotPi_mul_self : rotPi * rotPi = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext fun w => ?_
  show (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) w) = w
  rw [rotPi_apply, rotPi_apply, neg_neg]

theorem rotPi_mul_boost (a : ℝ) :
    rotPi * HS.boost (1 : Fin 2) a = HS.boost (1 : Fin 2) (-a) * rotPi := by
  apply Subtype.ext
  apply LinearEquiv.ext fun w => ?_
  show (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.boost (1 : Fin 2) a : 𝕄 ≃ₗ[ℝ] 𝕄) w) =
    (HS.boost (1 : Fin 2) (-a) : 𝕄 ≃ₗ[ℝ] 𝕄) ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) w)
  rw [eq_mink3 w, boost_one_mink3, rotPi_mink3, rotPi_mink3, boost_one_mink3, Real.cosh_neg,
    Real.sinh_neg]
  exact mink3_ext (by simp) (by simp) (by simp; ring)

theorem coe_rotPi_smul (σ : HS 2) : ((rotPi • σ : HS 2) : 𝕄) = (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) σ := by
  rw [coe_hs_smul, norm_rotPi, norm_eq_of_mem_sphere σ, inv_one, one_smul]

theorem minkQ_rotPi (v : 𝕄) : Causal.Flat.minkQ ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v) = Causal.Flat.minkQ v :=
  Causal.Flat.lorentz.minkQ_apply rotPi.2 v

theorem nullDir_rotPi (ε : ℝ) (v : 𝕄) :
    nullDir ε ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v) = (rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) (nullDir ε v) := by
  rw [rotPi_apply, rotPi_apply]
  exact mink3_ext rfl (by simp [nullDir]; ring) (by simp [nullDir]; ring)

theorem dsMisnerV_rotPi (v : 𝕄) : dsMisnerV ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v) = hsTorusW v := by
  simp [rotPi_apply, dsMisnerV, hsTorusW, sub_eq_add_neg]

theorem hsTorusW_rotPi (v : 𝕄) : hsTorusW ((rotPi : 𝕄 ≃ₗ[ℝ] 𝕄) v) = dsMisnerV v := by
  simp [rotPi_apply, dsMisnerV, hsTorusW]

theorem minkQ_rotPi_smul (σ : HS 2) :
    Causal.Flat.minkQ ((rotPi • σ : HS 2) : 𝕄) = Causal.Flat.minkQ (σ : 𝕄) := by
  rw [coe_rotPi_smul, minkQ_rotPi]

/-- **`X ∘ R_π = −X`** (everywhere: `X` is read off `n₁`). -/
theorem hsTorusX_rotPi_smul (σ : HS 2) : hsTorusX (rotPi • σ) = -hsTorusX σ := by
  rw [hsTorusX, hsTorusX, coe_rotPi_smul, nullDir_rotPi, rotPi_apply]
  rfl

theorem hsTorusY_rotPi_smul (σ : HS 2) : hsTorusY (rotPi • σ) = -hsTorusY σ := by
  rw [hsTorusY, hsTorusY, coe_rotPi_smul, nullDir_rotPi, rotPi_apply]
  rfl

/-- **`P ∘ R_π = M`.** -/
theorem hsTorusP_rotPi_smul (σ : HS 2) : hsTorusP (rotPi • σ) = hsTorusM σ := by
  unfold hsTorusP hsTorusM
  rw [minkQ_rotPi_smul, coe_rotPi_smul, dsMisnerV_rotPi, nullDir_rotPi, dsMisnerV_rotPi]

/-- **`M ∘ R_π = P`.** -/
theorem hsTorusM_rotPi_smul (σ : HS 2) : hsTorusM (rotPi • σ) = hsTorusP σ := by
  unfold hsTorusP hsTorusM
  rw [minkQ_rotPi_smul, coe_rotPi_smul, hsTorusW_rotPi, nullDir_rotPi, hsTorusW_rotPi]

/-- **`R_π Ω = Ω`.** -/
theorem rotPi_smul_mem_hsTorusOmega_iff {σ : HS 2} :
    rotPi • σ ∈ hsTorusOmega ↔ σ ∈ hsTorusOmega := by
  rw [mem_hsTorusOmega, mem_hsTorusOmega, hsTorusP_rotPi_smul, hsTorusM_rotPi_smul, and_comm]

/-- **`F ∘ R_π = −F`.** -/
theorem hsTorusF_rotPi_smul (σ : HS 2) : hsTorusF (rotPi • σ) = -hsTorusF σ := by
  rw [hsTorusF, hsTorusF, hsTorusP_rotPi_smul, hsTorusM_rotPi_smul]; ring

theorem rotPi_smul_rotPi_smul (σ : HS 2) : rotPi • rotPi • σ = σ := by
  rw [← mul_smul, rotPi_mul_self, one_smul]

/-- **`R_π B_a = B_{−a} R_π`** on `HS²`. -/
theorem rotPi_smul_boost_smul (a : ℝ) (σ : HS 2) :
    rotPi • HS.boost (1 : Fin 2) a • σ = HS.boost (1 : Fin 2) (-a) • rotPi • σ := by
  rw [← mul_smul, rotPi_mul_boost, mul_smul]

theorem rotPi_smul_mem_piece_iff {σ : HS 2} {k : HSPiece} :
    rotPi • σ ∈ HS.piece 2 k ↔ σ ∈ HS.piece 2 k := HS.smul_mem_piece_iff rotPi

theorem rotPi_smul_pole : rotPi • HS.pole 2 = HS.pole 2 := by
  apply Subtype.ext
  rw [coe_rotPi_smul, rotPi_apply]
  simp [HS.pole]

/-! ## The involution upstairs and on the torus -/

variable {ζ : ℝ}

/-- **`τ̃ : Ω → Ω`, `σ ↦ R_π σ`.** -/
def swapT (σ : HSTorus ζ) : HSTorus ζ :=
  HSTorus.mk ζ (rotPi • σ.val) (rotPi_smul_mem_hsTorusOmega_iff.2 σ.val_mem)

@[simp] theorem swapT_val (σ : HSTorus ζ) : (swapT σ).val = rotPi • σ.val := rfl

theorem swapT_swapT (σ : HSTorus ζ) : swapT (swapT σ) = σ :=
  HSTorus.ext (by rw [swapT_val, swapT_val, rotPi_smul_rotPi_smul])

/-- **`τ̃ (n • σ) = n⁻¹ • τ̃ σ`.** -/
theorem swapT_smul (n : Multiplicative ℤ) (σ : HSTorus ζ) : swapT (n • σ) = n⁻¹ • swapT σ :=
  HSTorus.ext (by
    rw [swapT_val, HSTorus.val_smul, HSTorus.val_smul, swapT_val, rotPi_smul_boost_smul, toAdd_inv,
      Int.cast_neg, neg_mul])

theorem continuous_swapT : Continuous (swapT : HSTorus ζ → HSTorus ζ) :=
  Continuous.subtype_mk ((continuous_const_smul rotPi).comp HSTorus.continuous_val) _

/-- `τ̃` as a homeomorphism of `Ω` (its own inverse). -/
def swapTHomeo (ζ : ℝ) : HSTorus ζ ≃ₜ HSTorus ζ where
  toFun := swapT
  invFun := swapT
  left_inv := swapT_swapT
  right_inv := swapT_swapT
  continuous_toFun := continuous_swapT
  continuous_invFun := continuous_swapT

/-- **`τ`, the involution of the torus `Ω/⟨B_ζ⟩`** induced by `R_π`. -/
def swap : Orbits (Multiplicative ℤ) (HSTorus ζ) → Orbits (Multiplicative ℤ) (HSTorus ζ) :=
  Quotient.lift (fun σ => orbitMk (Multiplicative ℤ) (swapT σ)) fun a b h => by
    obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) (Quotient.sound h)
    show orbitMk _ (swapT a) = orbitMk _ (swapT (γ • a))
    rw [swapT_smul, orbitMk_smul]

@[simp] theorem swap_orbitMk (σ : HSTorus ζ) :
    swap (orbitMk (Multiplicative ℤ) σ) = orbitMk (Multiplicative ℤ) (swapT σ) := rfl

theorem swap_swap (x : Orbits (Multiplicative ℤ) (HSTorus ζ)) : swap (swap x) = x := by
  induction x using Quotient.inductionOn with
  | h σ => exact congrArg (orbitMk (Multiplicative ℤ)) (swapT_swapT σ)

theorem continuous_swap : Continuous (swap : Orbits (Multiplicative ℤ) (HSTorus ζ) → _) :=
  (continuous_quot_mk.comp continuous_swapT).quotient_lift _

/-- `τ` as a homeomorphism of the torus (its own inverse). -/
def swapHomeo (ζ : ℝ) :
    Orbits (Multiplicative ℤ) (HSTorus ζ) ≃ₜ Orbits (Multiplicative ℤ) (HSTorus ζ) where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  continuous_toFun := continuous_swap
  continuous_invFun := continuous_swap

/-- `τ` as an open partial homeomorphism with source and target `univ`. -/
def swapIso (ζ : ℝ) :
    OpenPartialHomeomorph (Orbits (Multiplicative ℤ) (HSTorus ζ))
      (Orbits (Multiplicative ℤ) (HSTorus ζ)) :=
  (swapHomeo ζ).toOpenPartialHomeomorph

@[simp] theorem coe_swapIso : (swapIso ζ : Orbits (Multiplicative ℤ) (HSTorus ζ) → _) = swap := rfl

@[simp] theorem coe_swapIso_symm :
    ((swapIso ζ).symm : Orbits (Multiplicative ℤ) (HSTorus ζ) → _) = swap := rfl

theorem swapIso_source : (swapIso ζ).source = univ := rfl

theorem swapIso_target : (swapIso ζ).target = univ := rfl

/-- **`τ` is an HS-automorphism of the torus**: in every pair of charts it reads as `g R_π g'⁻¹`. -/
theorem isIso_swapIso (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsIso (hsTorusQuotient hζ) (swapIso ζ) := by
  refine ⟨fun x _ => by simp, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  induction x using Quotient.inductionOn with
  | h σ =>
  obtain ⟨ψ₁, hσ₁, hψ₁, hiso₁⟩ := exists_isIso_hsTorusQuotient hζ σ
  obtain ⟨ψ₂, hσ₂, hψ₂, hiso₂⟩ := exists_isIso_hsTorusQuotient hζ (swapT σ)
  obtain ⟨g, hg⟩ := hiso₁.2 σ hσ₁ (by simp) (hsTorusChart ζ σ) (hsTorusChart_mem ζ σ)
    (by rw [hsTorusChart_source]; trivial) e he (by rw [hψ₁]; exact hxe)
  obtain ⟨g', hg'⟩ := hiso₂.2 (swapT σ) hσ₂ (by simp) (hsTorusChart ζ (swapT σ))
    (hsTorusChart_mem ζ _) (by rw [hsTorusChart_source]; trivial) e' he'
    (by rw [hψ₂]; exact hxe')
  have hg'' : ∀ᶠ y in 𝓝 σ, e' (orbitMk (Multiplicative ℤ) (swapT y)) = g' • rotPi • y.val :=
    (continuous_swapT.continuousAt.eventually hg').mono fun y hy => by
      rw [hψ₂, hsTorusChart_apply, swapT_val] at hy; exact hy
  refine ⟨g' * rotPi * g⁻¹, ?_⟩
  have hev : ∀ᶠ y in 𝓝 σ, e' (swapIso ζ (orbitMk (Multiplicative ℤ) y)) =
      (g' * rotPi * g⁻¹) • e (orbitMk (Multiplicative ℤ) y) := by
    filter_upwards [hg, hg''] with y h1 h2
    rw [hψ₁, hsTorusChart_apply] at h1
    rw [coe_swapIso, swap_orbitMk, h2, h1, mul_smul, mul_smul, inv_smul_smul]
  exact (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)).nhds_le σ
    (eventually_map.2 hev)

/-! ## What `τ` does to the regions, the closed leaves and the loops -/

theorem hsTorusX_swapT (σ : HSTorus ζ) : hsTorusX (swapT σ).val = -hsTorusX σ.val :=
  hsTorusX_rotPi_smul _

/-- **`F ∘ τ̃ = −F`.** -/
theorem logF_swapT (σ : HSTorus ζ) : HSTorus.logF (swapT σ) = -HSTorus.logF σ :=
  hsTorusF_rotPi_smul _

theorem swapT_mem_hsTorusWJ_iff {σ : HSTorus ζ} : swapT σ ∈ hsTorusWJ ζ ↔ σ ∈ hsTorusWI ζ := by
  simp only [hsTorusWI, hsTorusWJ, mem_setOf_eq, swapT_val, rotPi_smul_mem_piece_iff,
    hsTorusX_rotPi_smul, neg_lt_zero]

theorem swapT_mem_hsTorusWI_iff {σ : HSTorus ζ} : swapT σ ∈ hsTorusWI ζ ↔ σ ∈ hsTorusWJ ζ := by
  simp only [hsTorusWI, hsTorusWJ, mem_setOf_eq, swapT_val, rotPi_smul_mem_piece_iff,
    hsTorusX_rotPi_smul, neg_pos]

/-- `τ` of the image of `S` is the image of `T` when `τ̃ σ ∈ T ↔ σ ∈ S`. -/
theorem swap_image_orbitMk {S T : Set (HSTorus ζ)} (h : ∀ σ, swapT σ ∈ T ↔ σ ∈ S) :
    swap '' (orbitMk (Multiplicative ℤ) '' S) = orbitMk (Multiplicative ℤ) '' T := by
  rw [image_image]
  ext x
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨swapT σ, (h σ).2 hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨swapT σ, (h (swapT σ)).1 (by rw [swapT_swapT]; exact hσ), ?_⟩
    show orbitMk _ (swapT (swapT σ)) = _
    rw [swapT_swapT]

/-- **`τ (D_I) = D_J`.** -/
theorem swap_image_DI :
    swap '' (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) =
      orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ :=
  swap_image_orbitMk fun _ => swapT_mem_hsTorusWJ_iff

/-- **`τ (D_J) = D_I`.** -/
theorem swap_image_DJ :
    swap '' (orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ) =
      orbitMk (Multiplicative ℤ) '' hsTorusWI ζ :=
  swap_image_orbitMk fun _ => swapT_mem_hsTorusWI_iff

/-- **`τ` preserves each hyperbolic region** `ℍ²±(T)`. -/
theorem swap_image_hypPart (hζ : 0 < ζ) (b : Bool) :
    swap '' (hsTorusQuotient hζ).hypPart b = (hsTorusQuotient hζ).hypPart b := by
  rw [hsTorusQuotient_hypPart]
  exact swap_image_orbitMk fun σ => by
    simp only [mem_setOf_eq, swapT_val, rotPi_smul_mem_piece_iff]

/-- **`τ` preserves the de Sitter part** of the torus. -/
theorem swap_image_dsPart (hζ : 0 < ζ) :
    swap '' (hsTorusQuotient hζ).dsPart = (hsTorusQuotient hζ).dsPart := by
  rw [hsTorusQuotient_dsPart_eq, image_union, swap_image_DI, swap_image_DJ, union_comm]

/-- **Equivariance of the closed `1`-leaves**: `A σ` lies on the closed leaf over `A u` iff `σ`
lies on the closed leaf over `u`, for every `A ∈ SO₀(1,2)`. -/
theorem smul_mem_closure_leafOver_iff (A : Causal.Flat.lorentz 2) (u : HS.piece 2 .bdPlus)
    {σ : HS 2} :
    A • σ ∈ closure (leafOver 1 (one_pow 2) (A • u)) ↔ σ ∈ closure (leafOver 1 (one_pow 2) u) := by
  rw [mem_closure_leafOver_iff, mem_closure_leafOver_iff]
  constructor
  · rintro ⟨h, hι⟩
    have h' : σ ∈ HS.closedDS := (HS.smul_mem_closedDS_iff A).1 h
    have he : (⟨A • σ, h⟩ : HS.closedDS) = A • (⟨σ, h'⟩ : HS.closedDS) := rfl
    rw [he, iota_smul] at hι
    exact ⟨h', smul_left_cancel A hι⟩
  · rintro ⟨h, hι⟩
    refine ⟨(HS.smul_mem_closedDS_iff A).2 h, ?_⟩
    have he : (⟨A • σ, (HS.smul_mem_closedDS_iff A).2 h⟩ : HS.closedDS) =
      A • (⟨σ, h⟩ : HS.closedDS) := rfl
    rw [he, iota_smul, hι]

theorem hsTorusX_rotPi_smul_piece (u : HS.piece 2 .bdPlus) :
    hsTorusX ((rotPi • u : HS.piece 2 .bdPlus) : HS 2) = -hsTorusX (u : HS 2) := by
  rw [coe_smul_piece, hsTorusX_rotPi_smul]

/-- **`τ` sends the closed leaf `K ζ u₀` to the closed leaf over `R_π u₀`**, whose `X` is
`−X(u₀)` (negative when `u₀` is over the arc `I`). -/
theorem swap_image_K (u₀ : HS.piece 2 .bdPlus) :
    swap '' PosposGlue.K ζ u₀ = PosposGlue.K ζ (rotPi • u₀) :=
  swap_image_orbitMk fun σ => by
    simp only [mem_setOf_eq, swapT_val]
    exact smul_mem_closure_leafOver_iff rotPi u₀

theorem rotPi_smul_dsMisnerLeaf (s : ℝ) : rotPi • dsMisnerLeaf s = hsTorusLeaf' s := by
  apply Subtype.ext
  rw [coe_rotPi_smul, coe_dsMisnerLeaf, coe_hsTorusLeaf', map_smul, rotPi_mink3,
    show ‖mink3 s (-1) (-s)‖ = ‖mink3 s 1 s‖ by rw [← rotPi_mink3, norm_rotPi]]

theorem swapT_hsTorusLeafPt {s : ℝ} (hs : s ≠ 0) :
    swapT (hsTorusLeafPt ζ hs) = hsTorusLeafPt' ζ hs :=
  HSTorus.ext (by rw [swapT_val, hsTorusLeafPt_val, hsTorusLeafPt'_val, rotPi_smul_dsMisnerLeaf])

theorem swapT_hsTorusLeafPt' {s : ℝ} (hs : s ≠ 0) :
    swapT (hsTorusLeafPt' ζ hs) = hsTorusLeafPt ζ hs := by
  rw [← swapT_hsTorusLeafPt hs, swapT_swapT]

/-- **`τ` carries the loop of `D_I` (on the leaf of `e₁`) onto the second loop of `D_J` (on the
leaf of `−e₁`).** -/
theorem swap_comp_hsTorusLoopI : swap ∘ hsTorusLoopI ζ = hsTorusLoopJ' ζ :=
  funext fun _ => congrArg (orbitMk (Multiplicative ℤ)) (swapT_hsTorusLeafPt _)

theorem swap_comp_hsTorusLoopJ : swap ∘ hsTorusLoopJ ζ = hsTorusLoopI' ζ :=
  funext fun _ => congrArg (orbitMk (Multiplicative ℤ)) (swapT_hsTorusLeafPt _)

theorem swap_comp_hsTorusLoopJ' : swap ∘ hsTorusLoopJ' ζ = hsTorusLoopI ζ :=
  funext fun _ => congrArg (orbitMk (Multiplicative ℤ)) (swapT_hsTorusLeafPt' _)

theorem swap_comp_hsTorusLoopI' : swap ∘ hsTorusLoopI' ζ = hsTorusLoopJ ζ :=
  funext fun _ => congrArg (orbitMk (Multiplicative ℤ)) (swapT_hsTorusLeafPt' _)

/-- **`τ` maps closed causal curves to closed causal curves** (transport by the
HS-automorphism). -/
theorem isClosedCausalCurve_swap_comp (hζ : 0 < ζ) {γ : ℝ → Orbits (Multiplicative ℤ) (HSTorus ζ)}
    (hγ : (hsTorusQuotient hζ).IsClosedCausalCurve γ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (swap ∘ γ) :=
  PosposCausal.isClosedCausalCurve_symm_comp (isIso_swapIso hζ) swapIso_source hγ fun _ => trivial

/-- **(4) `τ ∘ hsTorusLoopI` is a closed causal curve of the torus in `D_J`.** -/
theorem isClosedCausalCurve_swap_comp_hsTorusLoopI (hζ : 0 < ζ) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (swap ∘ hsTorusLoopI ζ) ∧
      range (swap ∘ hsTorusLoopI ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ := by
  refine ⟨isClosedCausalCurve_swap_comp hζ (isClosedCausalCurve_hsTorusLoopI hζ), ?_⟩
  rw [swap_comp_hsTorusLoopI]
  exact range_subset_iff.2 hsTorusLoopJ'_mem

/-! ## `D_J ≅ D_I` -/

/-- **`D_I = W_I/⟨B_ζ⟩`** as an open set of the torus. -/
def regionI (ζ : ℝ) : TopologicalSpace.Opens (Orbits (Multiplicative ℤ) (HSTorus ζ)) :=
  ⟨orbitMk (Multiplicative ℤ) '' hsTorusWI ζ,
    hsTorus_isOpen_image isOpen_hsTorusWI fun n _ h => smul_mem_hsTorusWI n h⟩

/-- **`D_J = W_J/⟨B_ζ⟩`** as an open set of the torus. -/
def regionJ (ζ : ℝ) : TopologicalSpace.Opens (Orbits (Multiplicative ℤ) (HSTorus ζ)) :=
  ⟨orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ,
    hsTorus_isOpen_image isOpen_hsTorusWJ fun n _ h => smul_mem_hsTorusWJ n h⟩

theorem swap_mem_regionJ {x : Orbits (Multiplicative ℤ) (HSTorus ζ)} (hx : x ∈ regionI ζ) :
    swap x ∈ regionJ ζ := by
  show swap x ∈ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ
  rw [← swap_image_DI]
  exact mem_image_of_mem _ hx

theorem swap_mem_regionI {x : Orbits (Multiplicative ℤ) (HSTorus ζ)} (hx : x ∈ regionJ ζ) :
    swap x ∈ regionI ζ := by
  show swap x ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ
  rw [← swap_image_DJ]
  exact mem_image_of_mem _ hx

/-- `τ : D_I → D_J`, a homeomorphism (inverse `τ : D_J → D_I`). -/
def swapRegionHomeo (ζ : ℝ) : regionI ζ ≃ₜ regionJ ζ where
  toFun x := ⟨swap (x : Orbits (Multiplicative ℤ) (HSTorus ζ)), swap_mem_regionJ x.2⟩
  invFun y := ⟨swap (y : Orbits (Multiplicative ℤ) (HSTorus ζ)), swap_mem_regionI y.2⟩
  left_inv _ := Subtype.ext (swap_swap _)
  right_inv _ := Subtype.ext (swap_swap _)
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

/-- **`D_I ≅ D_J`**: `τ` restricts to an HS-isomorphism of the two de Sitter regions, each with the
structure restricted from the torus. -/
theorem isIso_swapRegion (hζ : 0 < ζ) :
    ((hsTorusQuotient hζ).restrictTo (regionI ζ)).IsIso
      ((hsTorusQuotient hζ).restrictTo (regionJ ζ))
      (swapRegionHomeo ζ).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => by simp [SingularHSStructure.restrictTo], fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  obtain ⟨e₀', he₀', h', rfl⟩ := he'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe hxe'
  obtain ⟨g, hg⟩ := (isIso_swapIso hζ).2 (x : Orbits (Multiplicative ℤ) (HSTorus ζ)) trivial
    (by simp) e₀ he₀ hxe e₀' he₀' hxe'
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

/-! ## The group-theoretic identity and the instance -/

theorem boost_one_neg (a : ℝ) : HS.boost (1 : Fin 2) (-a) = (HS.boost (1 : Fin 2) a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← boost_one_add, neg_add_cancel, boost_one_zero])

theorem rotPi_inv : rotPi⁻¹ = rotPi :=
  inv_eq_of_mul_eq_one_left rotPi_mul_self

/-- **`R_π B_ζ R_π⁻¹ = B_ζ⁻¹`**: `R_π` normalises `⟨B_ζ⟩` (N59 § 2's refutation test). -/
theorem rotPi_conj_boost (a : ℝ) :
    rotPi * HS.boost (1 : Fin 2) a * rotPi⁻¹ = (HS.boost (1 : Fin 2) a)⁻¹ := by
  rw [rotPi_mul_boost, mul_assoc, mul_inv_cancel, mul_one, boost_one_neg]

/-- **The instance `ζ = 1`.** `τ` sends the point `[(1, 1, 1)]` of `D_I` to `[(1, −1, −1)]`, which
lies in `D_J`; `τ τ = id` there; `τ` fixes the class of the pole; and `τ (K 1 u₀)`,
`u₀ = [(1, 1, 0)]` (`PosposGlue.baseU`), is the closed leaf over `R_π u₀`, with
`X(R_π u₀) = −X(u₀) < 0`. -/
theorem swap_one_instance :
    orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero) ∈
        orbitMk (Multiplicative ℤ) '' hsTorusWI 1 ∧
      swap (orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero)) =
        orbitMk (Multiplicative ℤ) (hsTorusLeafPt' 1 one_ne_zero) ∧
      ((hsTorusLeafPt' 1 one_ne_zero).val : 𝕄) = ‖mink3 1 (-1) (-1)‖⁻¹ • mink3 1 (-1) (-1) ∧
      orbitMk (Multiplicative ℤ) (hsTorusLeafPt' 1 one_ne_zero) ∈
        orbitMk (Multiplicative ℤ) '' hsTorusWJ 1 ∧
      swap (swap (orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero))) =
        orbitMk (Multiplicative ℤ) (hsTorusLeafPt 1 one_ne_zero) ∧
      swap (orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (HS.pole 2) pole_mem_hsTorusOmega)) =
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 (HS.pole 2) pole_mem_hsTorusOmega) ∧
      swap '' PosposGlue.K 1 PosposGlue.baseU = PosposGlue.K 1 (rotPi • PosposGlue.baseU) ∧
      hsTorusX ((rotPi • PosposGlue.baseU : HS.piece 2 .bdPlus) : HS 2) =
        -hsTorusX (PosposGlue.baseU : HS 2) ∧
      hsTorusX ((rotPi • PosposGlue.baseU : HS.piece 2 .bdPlus) : HS 2) < 0 ∧
      (hsTorusQuotient one_pos).IsIso (hsTorusQuotient one_pos) (swapIso 1) ∧
      (hsTorusQuotient one_pos).IsClosedCausalCurve (swap ∘ hsTorusLoopI 1) := by
  refine ⟨⟨_, hsTorusLeafPt_mem_WI one_pos, rfl⟩,
    congrArg (orbitMk (Multiplicative ℤ)) (swapT_hsTorusLeafPt _), coe_hsTorusLeaf' 1,
    ⟨_, hsTorusLeafPt'_mem_WJ one_pos, rfl⟩, swap_swap _,
    congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext rotPi_smul_pole), swap_image_K _,
    hsTorusX_rotPi_smul_piece _, ?_, isIso_swapIso one_pos,
    isClosedCausalCurve_swap_comp one_pos (isClosedCausalCurve_hsTorusLoopI one_pos)⟩
  rw [hsTorusX_rotPi_smul_piece]
  exact neg_lt_zero.2 PosposGlue.hsTorusX_baseU

/-- **The involution of the regular HS-torus swapping its two de Sitter regions** (N59 § 2), for
every `ζ > 0`. `R_π` normalises `⟨B_ζ⟩`; it negates `X` and `F`; `τ̃ = R_π` on `Ω` is twisted
equivariant; the induced `τ` is a continuous involution of the torus and, with source `univ`, an
HS-automorphism; `τ (D_I) = D_J`, `τ (D_J) = D_I`, `τ` preserves each hyperbolic region; for `u₀`
over the arc `I`, `τ` sends `K ζ u₀` onto the closed leaf over `R_π u₀`, over the arc `J`;
`τ : D_I → D_J` is an HS-isomorphism of the restricted structures; `τ ∘ hsTorusLoopI` is the loop
`hsTorusLoopJ'`, a closed causal curve of the torus in `D_J`. -/
theorem swap_spec (hζ : 0 < ζ) :
    rotPi * HS.boost (1 : Fin 2) ζ * rotPi⁻¹ = (HS.boost (1 : Fin 2) ζ)⁻¹ ∧
      (∀ σ : HS 2, hsTorusX (rotPi • σ) = -hsTorusX σ ∧ hsTorusF (rotPi • σ) = -hsTorusF σ ∧
        (rotPi • σ ∈ hsTorusOmega ↔ σ ∈ hsTorusOmega)) ∧
      (∀ (n : Multiplicative ℤ) (σ : HSTorus ζ), swapT (n • σ) = n⁻¹ • swapT σ) ∧
      (∀ x : Orbits (Multiplicative ℤ) (HSTorus ζ), swap (swap x) = x) ∧
      Continuous (swap : Orbits (Multiplicative ℤ) (HSTorus ζ) → _) ∧
      (swapIso ζ).source = univ ∧ (swapIso ζ).target = univ ∧
      (hsTorusQuotient hζ).IsIso (hsTorusQuotient hζ) (swapIso ζ) ∧
      swap '' (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) =
        orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ ∧
      swap '' (orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ) =
        orbitMk (Multiplicative ℤ) '' hsTorusWI ζ ∧
      (∀ b : Bool, swap '' (hsTorusQuotient hζ).hypPart b = (hsTorusQuotient hζ).hypPart b) ∧
      (∀ u₀ : HS.piece 2 .bdPlus, 0 < hsTorusX (u₀ : HS 2) →
        swap '' PosposGlue.K ζ u₀ = PosposGlue.K ζ (rotPi • u₀) ∧
          hsTorusX ((rotPi • u₀ : HS.piece 2 .bdPlus) : HS 2) < 0) ∧
      ((hsTorusQuotient hζ).restrictTo (regionI ζ)).IsIso
        ((hsTorusQuotient hζ).restrictTo (regionJ ζ)) (swapRegionHomeo ζ).toOpenPartialHomeomorph ∧
      swap ∘ hsTorusLoopI ζ = hsTorusLoopJ' ζ ∧
      (hsTorusQuotient hζ).IsClosedCausalCurve (swap ∘ hsTorusLoopI ζ) ∧
      range (swap ∘ hsTorusLoopI ζ) ⊆ orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ :=
  ⟨rotPi_conj_boost ζ,
    fun σ => ⟨hsTorusX_rotPi_smul σ, hsTorusF_rotPi_smul σ, rotPi_smul_mem_hsTorusOmega_iff⟩,
    swapT_smul, swap_swap, continuous_swap, swapIso_source, swapIso_target, isIso_swapIso hζ,
    swap_image_DI, swap_image_DJ, swap_image_hypPart hζ,
    fun u₀ hu₀ => ⟨swap_image_K u₀, by rw [hsTorusX_rotPi_smul_piece]; exact neg_lt_zero.2 hu₀⟩,
    isIso_swapRegion hζ, swap_comp_hsTorusLoopI,
    (isClosedCausalCurve_swap_comp_hsTorusLoopI hζ).1,
    (isClosedCausalCurve_swap_comp_hsTorusLoopI hζ).2⟩

end TorusSwap

end GX
