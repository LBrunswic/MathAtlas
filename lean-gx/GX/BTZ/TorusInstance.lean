import GX.BTZ.Headline

/-!
# Torus with one puncture: the admissible representations with one linear part, up to conjugation, are a plane, and each is the holonomy of a marked `𝔼₀`-manifold

Target `T-btz-torus-fibre` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`, § 4, for `(g, s) = (1, 1)`. 0 `sorry`, standard axioms, no cited input.
**No row is marked**: this is an example of `btzthm:princ` (l.291, l.1648), of which `btzprop:mr_mr` (l.1166) is the cited half.

> The tangent bundle of the Teichmüller space of `Σ*` identifies with the set of equivalence classes of admissible representations of `π₁(Σ*)` into `Isom(𝕄)`. (l.1166)
>
> The deformation space of globally hyperbolic Cauchy-maximal `𝔼₀`-manifolds homeomorphic to `Σ × ℝ` with exactly `s` marked singular lines can be identified to the tangent
> bundle of Teichmüller space of `Σ*`. (l.291)

The other marked manifold of the library, `GX.DeformationSpace.exists_markedMfd_zero_three`, is of genus 0 and has a linear holonomy. Here the holonomies are conjugate to no linear representation, but for `α = β = 0`.

## Results

`Γ = ⟨a, b, c | ⁅a, b⁆ c = 1⟩`. `L : SL(2) → SO₀(1, 2)`, `A = (1 1; 1 2)`, `B = (1 −1; −1 2)`. For `u, v ∈ 𝕄`, `ρ_{u,v}` (`rep u v`) is `a ↦ L(A) + u`, `b ↦ L(B) + v`.

* (a) `isAdmissible_rep_iff`: `ρ_{u,v}` is admissible if and only if `−u₀ + u₁ + 2u₂ + v₀ − v₁ + 2v₂ = 0`. `isDirect_rep`: it is direct for all `u`, `v`.
* (b) `α = ⟨u, (0, 2, 1)⟩` (`al`), `β = ⟨v, (0, −2, 1)⟩` (`be`), the vectors being fixed by `L(A)` and `L(B)` (`fixed_a_b`). `isConjRep_rep_iff`: two admissible ones are conjugate in
  `Isom₀(𝕄)` if and only if they have the same `α` and the same `β`. `rep_U_V`: each `(α, β)` occurs, with `u = (α/2)(1, 1, 0)`, `v = −(β/2)(1, 1, 0)`.
  `isConjRep_linear_iff`: `ρ_{u,v}` is conjugate to a linear representation if and only if `α = β = 0`.
* (c) `bijOn_pt`: `(α, β) ↦ pt (α, β)` is a bijection from `ℝ²` onto a whole fibre of `DefSpace 1 1 → LinClass 1 1`, `X ↦ [ρ_L]`: the marked manifolds whose holonomy has a linear part
  conjugate to `L ∘ (a ↦ A, b ↦ B)`; it is in the direct part. `mk_eq_pt_iff`: `X` is of class `pt (α, β)` if and only if `ρ_{u,v}` is a holonomy of `X`.
  `isHol_linear_iff`: the holonomy of `X` is then conjugate to a linear one if and only if `α = β = 0`. `range_admPt`: the same plane in the classes of representations.
* `bijOn_pt_reflect`: the other sense of the parabolic. The marking being composed with the reflection `r` of `Γ`, one has a plane in the opposite part, the fibre of another class.
* (d) `exists_mfd`: for each `(α, β)`, a manifold `N ≅ Σ × ℝ`, `Σ` a compact smooth Cauchy surface, with one BTZ line and the holonomy `ρ_{u,v}`, conjugate to no linear one for `(α, β) ≠ 0`.
* `instance_two_zero`: `α = 2`, `β = 0`; `ρ(a)` has no fixed point.

**« Conjugate » or « given » linear part.** For the classes it is one condition: `linPart_eq_iff`. A representation with a linear part conjugate to the given one is conjugate to one with that very
linear part, so to a `ρ_{u,v}` (`linearPart_eq_iff`).

## The proof

`L(A)`, `L(B)` play ping-pong on the future time-like vectors (`inj0`); the image is in that of `SL(2, ℤ)`, so it is discrete; `⁅A, B⁆⁻¹` is `−1` times a unipotent, and
`⟨ρ(c)·O, (1, −1, 0)⟩` is the form of (a) (`minkB_tr_c`). Nothing but `1` commutes with `L(A)` and `L(B)` in `SO₀(1, 2)` (`eq_one_of_commute`), so a conjugation is a translation `w`, which adds
`((1 − L(A))w, (1 − L(B))w)` to `(u, v)` (`isConjRep_rep_iff_exists`): `α`, `β` do not change, and if they are equal the form of (a) gives `w`. (c), (d): `GX.DeformationSpace.btzthm_princ`,
`GX.SurjConstruct.exists_of_isAdmissible_printed`.

Credit: the ping-pong, the discreteness, the parabolic and the case `u = (1, 1, 0)`, `v = 0` are the probe `probe_torus` of the audit of `T-btz-surj-construct`
(`campaign/T-btz-surj-construct/AUDIT-2.json`); the linear form, `α` and `β` are of the plan of the target, found by hand and proved here.

## Hypothesis checklist

| the text | here |
|---|---|
| admissible (l.1139–1146) | ✓ `IsAdmissible` |
| equivalence classes (l.1167, no group named) | ⚠ under `Isom₀(𝕄)`. By hand, `x ↦ −x` conjugates `ρ_{u,v}` to `ρ_{−u,−v}`: with it `(α, β)` and `(−α, −β)` would be one class |
| the sense of `cⱼ` | ⚠ both are said; the main theorem takes the direct one (DEC-393). `pt` is in the direct part, where `ρ(c)` turns as `θ ↦ θ − 2π`, the reverse of l.1242; `(pt p).reflect` in the opposite one |
| Teichmüller space | ⚠ in its place `LinClass`, all the homomorphisms `Γ → SO₀(1, 2)` up to conjugation by `SO₀(1, 2)`; here only the classes of `lin₀` and `lin₀ ∘ r` matter |

## SCOPE (disclosed)

* **One linear part only**, and its composite with `r`. That the set of all the classes is a bundle over Teichmüller space, or that the plane is the **tangent** plane at `[lin₀]` (l.291, l.1166),
  is not proved: `btzprop:mr_mr` stays cited, and this is no form of it. By hand, `α/√5` and `β/√5` are the displacements of `ρ(a)` and `ρ(b)` along their axes.
* **No topology** is put on `DefSpace` or `AdmClass`: « a plane » is a bijection with `ℝ²`. It is not said that it is linear for a structure on the fibre.
* **The torus** is by hand: `exists_mfd` gives `Σ` compact and connected with `π₁(Σ ∖ {q}) ≅ Γ`, free on two generators; that `Σ` is orientable, so a torus, is not in Lean.
* Under a group with the reflections of `ℍ²` the two fibres are one, by hand: `diag(1, −1)` conjugates `A` and `B`, and `r` exchanges `a` and `b`. Here the group is `SO₀(1, 2)`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

namespace TorusInstance

open Function BTZAdm Causal.Flat DeformationSpace
open BTZAdm.LevelTwo (toLorentz toLorentz_neg toLorentz_fst toLorentz_T_sq)
open scoped MatrixGroups commutatorElement

/-- `𝕄`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The linear part, and the representations -/

/-- `A = (1 1; 1 2)`. -/
def A : SL(2, ℤ) := ⟨!![1, 1; 1, 2], by simp⟩
/-- `B = (1 −1; −1 2)`. -/
def B : SL(2, ℤ) := ⟨!![1, -1; -1, 2], by simp⟩

/-- The generators `a ↦ A`, `b ↦ B`. -/
def G0 : SurfGen 1 0 → SL(2, ℤ)
  | .a _ => A
  | .b _ => B
  | .c j => j.elim0

/-- The coordinates of `toLorentz M v`. -/
theorem lor (M : SL(2, ℤ)) (v : 𝕄) : (toLorentz M : 𝕄 ≃ₗ[ℝ] 𝕄) v = spinL (M 0 0 : ℝ) (M 0 1 : ℝ) (M 1 0 : ℝ) (M 1 1 : ℝ) v := by
  show spinLinL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) M) v = _
  rw [spinLinL]; simp

/-- The future timelike vectors. -/
abbrev TL := {v : 𝕄 // IsFutureTimelike v}

/-- `SO₀(1, 2)` on them. -/
noncomputable local instance : MulAction (lorentz 2) TL where
  smul g v := ⟨(g : 𝕄 ≃ₗ[ℝ] 𝕄) v.1, lorentz.isFutureTimelike_apply g.2 v.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem smul_val (g : lorentz 2) (v : TL) : (g • v).1 = (g : 𝕄 ≃ₗ[ℝ] 𝕄) v.1 := rfl

/-- The sets of the ping-pong: `fX ≥ 0` and `fY > 0`. -/
def fX : SurfGen 1 0 → 𝕄 → ℝ
  | .a _, v => -v.1 - v.2 0 + v.2 1
  | .b _, v => -v.1 - v.2 0 - v.2 1
  | .c j, _ => j.elim0
/-- See `fX`. -/
def fY : SurfGen 1 0 → 𝕄 → ℝ
  | .a _, v => -v.1 + v.2 0 - v.2 1
  | .b _, v => -v.1 + v.2 0 + v.2 1
  | .c j, _ => j.elim0

theorem bounds (v : TL) : |v.1.2 0| < v.1.1 ∧ |v.1.2 1| < v.1.1 := by
  obtain ⟨h0, h1⟩ := v.2
  have h2 : v.1.2 0 ^ 2 + v.1.2 1 ^ 2 < v.1.1 ^ 2 := by
    have := h1; rw [minkQ_coords] at this; nlinarith
  constructor <;> exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (v.1.2 0), sq_nonneg (v.1.2 1)]) h0.le

theorem move (i : SurfGen 1 0) (v : 𝕄) : fX i ((toLorentz (G0 i) : 𝕄 ≃ₗ[ℝ] 𝕄) v) = -fY i v := by
  rw [lor, spinL_apply]
  rcases i with i | i | j
  · simp [fX, fY, G0, A]; ring
  · simp [fX, fY, G0, B]; ring
  · exact j.elim0

local instance : Nontrivial (SurfGen 1 0) := ⟨.a 0, .b 0, by simp⟩

/-- **`A`, `B` generate a free group in `SO₀(1, 2)`**: ping-pong on the future time-like vectors. -/
theorem inj0 : Injective (FreeGroup.lift fun t => toLorentz (G0 t)) := by
  refine FreeGroup.injective_lift_of_ping_pong (α := TL) _ (fun i => {v | 0 ≤ fX i v.1}) (fun i => {v | 0 < fY i v.1}) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i | i | j)
    · refine ⟨⟨mink3 5 (-4) 2, by simp [IsFutureTimelike, minkQ_coords]; norm_num⟩, ?_⟩
      simp [fX]; norm_num
    · refine ⟨⟨mink3 5 (-4) (-2), by simp [IsFutureTimelike, minkQ_coords]; norm_num⟩, ?_⟩
      simp [fX]; norm_num
    · exact j.elim0
  · intro i j hij
    refine Set.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨b1, b2⟩ := bounds v
    rw [abs_lt] at b1 b2
    rcases i with i | i | i <;> rcases j with j | j | j <;> first | exact i.elim0 | exact j.elim0 | exact absurd (congrArg _ (Subsingleton.elim i j)) hij |
      (simp only [Set.mem_setOf_eq, fX] at h1 h2; linarith)
  · intro i j hij
    refine Set.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨b1, b2⟩ := bounds v
    rw [abs_lt] at b1 b2
    rcases i with i | i | i <;> rcases j with j | j | j <;> first | exact i.elim0 | exact j.elim0 | exact absurd (congrArg _ (Subsingleton.elim i j)) hij |
      (simp only [Set.mem_setOf_eq, fY] at h1 h2; linarith)
  · intro i j
    refine Set.disjoint_left.2 fun v h1 h2 => ?_
    obtain ⟨b1, b2⟩ := bounds v
    rw [abs_lt] at b1 b2
    rcases i with i | i | i <;> rcases j with j | j | j <;> first | exact i.elim0 | exact j.elim0 |
      (simp only [Set.mem_setOf_eq, fX, fY] at h1 h2; linarith)
  · rintro i _ ⟨v, hv, rfl⟩
    have hv : ¬ 0 < fY i v.1 := hv
    show 0 ≤ fX i ((toLorentz (G0 i) : 𝕄 ≃ₗ[ℝ] 𝕄) v.1)
    rw [move]; linarith
  · rintro i _ ⟨v, hv, rfl⟩
    have hv : ¬ 0 ≤ fX i v.1 := hv
    show 0 < fY i (((toLorentz (G0 i))⁻¹ : lorentz 2) • v).1
    have h := move i (((toLorentz (G0 i))⁻¹ : lorentz 2) • v).1
    rw [← smul_val, smul_inv_smul] at h
    linarith

/-- `x ↦ L(M) x + t`. -/
noncomputable def aff (M : SL(2, ℤ)) (t : 𝕄) : isom 2 :=
  ⟨(toLorentz M : 𝕄 ≃ₗ[ℝ] 𝕄).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ 𝕄 t), (toLorentz M).2⟩

theorem aff_smul (M : SL(2, ℤ)) (t x : 𝕄) : aff M t • x = (toLorentz M : 𝕄 ≃ₗ[ℝ] 𝕄) x + t := add_comm _ _
theorem linearPart_aff (M : SL(2, ℤ)) (t : 𝕄) : linearPart (aff M t) = toLorentz M := Subtype.ext rfl

/-- `a ↦ L(A) + u`, `b ↦ L(B) + v`. -/
noncomputable def G1 (u v : 𝕄) : SurfGen 1 0 → isom 2
  | .a _ => aff A u
  | .b _ => aff B v
  | .c j => j.elim0

/-- **`ρ_{u,v}`**, from the group `⟨a, b, c | ⁅a, b⁆ c = 1⟩` to `Isom₀(𝕄)`: `ρ_{u,v}(a) = L(A) + u`, `ρ_{u,v}(b) = L(B) + v`. -/
noncomputable def rep (u v : 𝕄) : SurfaceGroup 1 1 →* isom 2 := (FreeGroup.lift (G1 u v)).comp (SurfaceGroup.freeEquiv 1 0).toMonoidHom

/-- Its linear part, in `SL(2, ℤ)`. -/
def toSL : SurfaceGroup 1 1 →* SL(2, ℤ) := (FreeGroup.lift G0).comp (SurfaceGroup.freeEquiv 1 0).toMonoidHom

theorem rep_a (u v : 𝕄) : rep u v (SurfaceGroup.a 0) = aff A u := by
  show FreeGroup.lift (G1 u v) ((SurfaceGroup.freeEquiv 1 0) (SurfaceGroup.a 0)) = _
  rw [SurfaceGroup.freeEquiv_a, FreeGroup.lift_apply_of]; rfl

theorem rep_b (u v : 𝕄) : rep u v (SurfaceGroup.b 0) = aff B v := by
  show FreeGroup.lift (G1 u v) ((SurfaceGroup.freeEquiv 1 0) (SurfaceGroup.b 0)) = _
  rw [SurfaceGroup.freeEquiv_b, FreeGroup.lift_apply_of]; rfl

theorem toSL_a : toSL (SurfaceGroup.a 0) = A := by
  show FreeGroup.lift G0 ((SurfaceGroup.freeEquiv 1 0) (SurfaceGroup.a 0)) = _
  rw [SurfaceGroup.freeEquiv_a, FreeGroup.lift_apply_of]; rfl

theorem toSL_b : toSL (SurfaceGroup.b 0) = B := by
  show FreeGroup.lift G0 ((SurfaceGroup.freeEquiv 1 0) (SurfaceGroup.b 0)) = _
  rw [SurfaceGroup.freeEquiv_b, FreeGroup.lift_apply_of]; rfl

/-- A representation of this group is given by its values at `a` and `b`. -/
theorem hom_ext {G : Type*} [Group G] {φ ψ : SurfaceGroup 1 1 →* G} (ha : φ (SurfaceGroup.a 0) = ψ (SurfaceGroup.a 0))
    (hb : φ (SurfaceGroup.b 0) = ψ (SurfaceGroup.b 0)) : φ = ψ := by
  have h : φ.comp (SurfaceGroup.freeEquiv 1 0).symm.toMonoidHom = ψ.comp (SurfaceGroup.freeEquiv 1 0).symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun t => ?_
    rcases t with i | i | j
    · obtain rfl := Subsingleton.elim i 0
      show φ ((SurfaceGroup.freeEquiv 1 0).symm _) = ψ ((SurfaceGroup.freeEquiv 1 0).symm _)
      rw [← SurfaceGroup.freeEquiv_a, MulEquiv.symm_apply_apply]; exact ha
    · obtain rfl := Subsingleton.elim i 0
      show φ ((SurfaceGroup.freeEquiv 1 0).symm _) = ψ ((SurfaceGroup.freeEquiv 1 0).symm _)
      rw [← SurfaceGroup.freeEquiv_b, MulEquiv.symm_apply_apply]; exact hb
    · exact j.elim0
  refine MonoidHom.ext fun γ => ?_
  have := DFunLike.congr_fun h (SurfaceGroup.freeEquiv 1 0 γ)
  simpa using this

theorem lin_free (u v : 𝕄) : linearPart.comp (FreeGroup.lift (G1 u v)) = FreeGroup.lift fun t => toLorentz (G0 t) := by
  refine FreeGroup.ext_hom _ _ fun t => ?_
  rcases t with i | i | j
  · simp [G1, G0, linearPart_aff]
  · simp [G1, G0, linearPart_aff]
  · exact j.elim0

theorem lin_free' : toLorentz.comp (FreeGroup.lift G0) = FreeGroup.lift fun t => toLorentz (G0 t) :=
  FreeGroup.ext_hom _ _ fun t => by simp

theorem lin (u v : 𝕄) (γ : SurfaceGroup 1 1) : linearPart (rep u v γ) = toLorentz (toSL γ) :=
  (DFunLike.congr_fun (lin_free u v) _).trans (DFunLike.congr_fun lin_free' _).symm

/-- The linear part is injective. -/
theorem faithful (u v : 𝕄) : Injective (linearPart.comp (rep u v)) := by
  have : (linearPart.comp (rep u v) : SurfaceGroup 1 1 → lorentz 2) = (FreeGroup.lift fun t => toLorentz (G0 t)) ∘ (SurfaceGroup.freeEquiv 1 0) :=
    funext fun γ => DFunLike.congr_fun (lin_free u v) _
  rw [this]; exact inj0.comp (SurfaceGroup.freeEquiv 1 0).injective

theorem c_eq : (SurfaceGroup.freeEquiv 1 0) (SurfaceGroup.c 0) = ⁅FreeGroup.of (SurfGen.a (g := 1) (s := 0) 0), FreeGroup.of (SurfGen.b (g := 1) (s := 0) 0)⁆⁻¹ := by
  refine (SurfaceGroup.freeEquiv_c_last (g := 1) (s := 0)).trans ?_
  simp [surfaceRel]

theorem toSL_c : toSL (SurfaceGroup.c 0) = -(ModularGroup.S⁻¹ * (ModularGroup.T ^ (2 : ℤ)) ^ (3 : ℤ) * ModularGroup.S) := by
  refine (congrArg (FreeGroup.lift G0) c_eq).trans ?_
  rw [map_inv, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
  rw [← zpow_mul, commutatorElement_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [G0, A, B, ModularGroup.coe_T_zpow, ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The linear part of `ρ(c)` is conjugate to the holonomy `θ ↦ θ − 6` of `𝔼₀`. -/
theorem lin_c (u v : 𝕄) : ∃ X ∈ lorentz 2, linOf (rep u v (SurfaceGroup.c 0)) = X * linOf (btzHol 0 6) * X⁻¹ := by
  refine ⟨toLorentz ModularGroup.S⁻¹, (toLorentz _).2, ?_⟩
  have h : (toLorentz ((ModularGroup.T ^ (2 : ℤ)) ^ (3 : ℤ))) = linearPart (btzHol 0 6) := by
    have h1 : toLorentz (ModularGroup.T ^ (2 : ℤ)) = linearPart (btzHol 0 2) := Subtype.ext (by rw [toLorentz_T_sq, linOf_eq_linearPart])
    rw [map_zpow, h1, ← map_zpow, CuspTube.btzHol_zpow]; norm_num
  rw [linOf_eq_linearPart, lin, toSL_c, toLorentz_neg, map_mul, map_mul, h, linOf_eq_linearPart, ← inv_inv (toLorentz ModularGroup.S), ← map_inv]
  rfl

theorem sq4 {M : SL(2, ℤ)} (h : ((toLorentz M : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).1 < 3 / 2) : M ^ 4 = 1 := by
  rw [toLorentz_fst] at h
  have hd := Matrix.det_fin_two M.1
  rw [M.2] at hd
  have h' : (M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 < 3 := by
    have : (((M 0 0) ^ 2 + (M 0 1) ^ 2 + (M 1 0) ^ 2 + (M 1 1) ^ 2 : ℤ) : ℝ) < 3 := by push_cast; linarith
    exact_mod_cast this
  -- `(a − d)² + (b + c)² = |M|² − 2 < 1`
  have e1 : (M 0 0 - M 1 1) ^ 2 + (M 0 1 + M 1 0) ^ 2 < 1 := by nlinarith
  have e2 : M 1 1 = M 0 0 := by nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0), sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg (M 0 1 + M 1 0)] : (M 0 0 - M 1 1) ^ 2 ≤ 0) (sq_nonneg _))]
  have e3 : M 1 0 = - M 0 1 := by
    have := sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg (M 0 0 - M 1 1)] : (M 0 1 + M 1 0) ^ 2 ≤ 0) (sq_nonneg _))
    linarith
  rw [e2, e3] at hd
  have hz : M 0 0 = 0 ∨ M 0 1 = 0 := by
    by_contra hc
    push Not at hc
    nlinarith [Int.one_le_abs hc.1, Int.one_le_abs hc.2, sq_abs (M 0 0), sq_abs (M 0 1)]
  have e : (M : Matrix (Fin 2) (Fin 2) ℤ) = !![M 0 0, M 0 1; -M 0 1, M 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e2, e3]
  refine Subtype.ext ?_
  rw [Matrix.SpecialLinearGroup.coe_pow, e]
  rcases hz with h0 | h0 <;> rw [h0] at hd ⊢ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith

theorem one_of_small {γ : SurfaceGroup 1 1} (h : ((toLorentz (toSL γ) : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).1 < 3 / 2) : γ = 1 := by
  haveI := surfaceGroup_isMulTorsionFree (g := 1) (s := 1) one_pos
  have h2 : γ ^ 4 = 1 ^ 4 := faithful 0 0 (by
    show linearPart (rep 0 0 _) = linearPart (rep 0 0 _)
    rw [lin, lin, map_pow, sq4 h, one_pow, map_one, map_one, map_one])
  exact pow_left_injective (by norm_num) h2

/-! ## 2. Admissible -/

/-- The inverse of `L(M) + t`. -/
theorem aff_inv_smul (M : SL(2, ℤ)) (t x : 𝕄) : (aff M t)⁻¹ • x = (toLorentz M⁻¹ : 𝕄 ≃ₗ[ℝ] 𝕄) (x - t) := by
  rw [inv_smul_eq_iff, aff_smul, map_inv]
  exact (sub_add_cancel x t).symm.trans (congrArg (· + t) (LinearEquiv.apply_symm_apply _ _).symm)

/-- The **form** of the tangency at `c`: `ℓ(u, v) = −u₀ + u₁ + 2u₂ + v₀ − v₁ + 2v₂`. -/
def tanForm (u v : 𝕄) : ℝ := -u.1 + u.2 0 + 2 * u.2 1 + v.1 - v.2 0 + 2 * v.2 1

/-- The vectors fixed by the linear part of `ρ(c)` are the multiples of `(1, −1, 0)`. -/
theorem fixed_c_iff (u v x : 𝕄) : linOf (rep u v (SurfaceGroup.c 0)) x = x ↔ x.2 0 = -x.1 ∧ x.2 1 = 0 := by
  have hM : ∀ i j, (toSL (SurfaceGroup.c 0)) i j = (!![-1, 0; 6, -1] : Matrix (Fin 2) (Fin 2) ℤ) i j := fun i j => by
    rw [toSL_c, ← zpow_mul]
    fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_T_zpow, ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [linOf_eq_linearPart, lin, lor, spinL_apply, hM, hM, hM, hM]
  constructor
  · intro hv
    have h0 := congrArg (fun w : 𝕄 => w.1) hv
    have h1 := congrArg (fun w : 𝕄 => w.2 0) hv
    have h2 := congrArg (fun w : 𝕄 => w.2 1) hv
    simp at h0 h1 h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply mink3_ext <;> simp [h1, h2] <;> ring

/-- `ρ(c)·O`, on the fixed vector. -/
theorem minkB_tr_c (u v : 𝕄) : minkB (trOf (rep u v (SurfaceGroup.c 0))) (mink3 1 (-1) 0) = tanForm u v := by
  have hc : rep u v (SurfaceGroup.c 0) = ⁅aff A u, aff B v⁆⁻¹ := by
    refine (congrArg (FreeGroup.lift (G1 u v)) c_eq).trans ?_
    rw [map_inv, map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]; rfl
  have ht : trOf (rep u v (SurfaceGroup.c 0)) = rep u v (SurfaceGroup.c 0) • (0 : 𝕄) := by rw [smul_eq_lin_add, map_zero, zero_add]
  rw [ht, hc, commutatorElement_inv, commutatorElement_def, mul_smul, mul_smul, mul_smul, aff_smul, aff_smul, aff_inv_smul, aff_inv_smul]
  simp only [lor, spinL_apply, minkB_coords, A, B, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, tanForm]
  simp
  ring

theorem isTangentTranslation_c_iff (u v : 𝕄) : IsTangentTranslation (rep u v (SurfaceGroup.c 0)) ↔ tanForm u v = 0 := by
  constructor
  · intro h
    rw [← minkB_tr_c]
    exact h _ ((fixed_c_iff u v _).2 (by simp))
  · intro h x hx
    obtain ⟨h1, h2⟩ := (fixed_c_iff u v x).1 hx
    have e : x = x.1 • mink3 1 (-1) 0 := by apply mink3_ext <;> simp [h1, h2]
    rw [e, minkB_smul_right, minkB_tr_c, h, mul_zero]

/-- **`ρ_{u,v}` is direct**, for all `u`, `v`: the linear part of `ρ(c)` turns in the sense of `θ ↦ θ − 2π`. -/
theorem isDirect_rep (u v : 𝕄) : IsDirect (rep u v) := fun j => by
  obtain rfl := Subsingleton.elim j 0
  obtain ⟨X, hX, h⟩ := lin_c u v; rw [h]; exact ((turnsDirect_btzHol (by norm_num)).2 (by norm_num)).conj hX

/-- **(a)** `ρ_{u,v}` is admissible if and only if `−u₀ + u₁ + 2u₂ + v₀ − v₁ + 2v₂ = 0`: its linear part is always faithful, discrete and parabolic at `c`, and the equation is that `ρ(c)`
has a tangent translation part. -/
theorem isAdmissible_rep_iff (u v : 𝕄) : IsAdmissible (rep u v) ↔ -u.1 + u.2 0 + 2 * u.2 1 + v.1 - v.2 0 + 2 * v.2 1 = 0 := by
  refine ⟨fun h => (isTangentTranslation_c_iff u v).1 (h.tangent 0), fun h => ⟨faithful u v, ?_, fun j => ?_, fun j => ?_⟩⟩
  · haveI : ContinuousMul (linearPart.comp (rep u v)).range := (linearPart.comp (rep u v)).range.toSubmonoid.continuousMul
    refine discreteTopology_of_isOpen_singleton_one ?_
    have hc : Continuous fun A : lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).1 :=
      continuous_fst.comp ((ContinuousLinearMap.apply ℝ 𝕄 (mink3 1 0 0)).continuous.comp continuous_lorentz_linToCLM)
    have ho := (isOpen_lt (hc.comp continuous_subtype_val) continuous_const : IsOpen {A : (linearPart.comp (rep u v)).range |
      ((A.1 : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).1 < (3 / 2 : ℝ)})
    convert ho using 1
    ext ⟨A, γ, rfl⟩
    constructor
    · intro h
      have h1 : (linearPart.comp (rep u v)) γ = 1 := congrArg Subtype.val h
      show (((linearPart.comp (rep u v)) γ : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0)).1 < 3 / 2
      rw [h1]; show (1 : ℝ) < 3 / 2; norm_num
    · intro h
      obtain rfl := one_of_small (γ := γ) (by rw [← lin u v]; exact h)
      exact Subtype.ext (map_one _)
  · obtain rfl := Subsingleton.elim j 0
    obtain ⟨X, hX, h⟩ := lin_c u v; rw [h]
    exact IsParabolic.conj (by rw [linOf_eq_linearPart]; exact btzHol_isParabolic 0 (by norm_num)) hX
  · obtain rfl := Subsingleton.elim j 0
    exact (isTangentTranslation_c_iff u v).2 h

/-! ## 3. Conjugate -/

/-- `L(A)`, in coordinates. -/
theorem lor_A (v : 𝕄) : (toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) v = mink3 (7 / 2 * v.1 - 3 / 2 * v.2 0 + 3 * v.2 1) (-(3 / 2) * v.1 + 3 / 2 * v.2 0 - v.2 1) (3 * v.1 - v.2 0 + 3 * v.2 1) := by
  rw [lor, spinL_apply]
  apply mink3_ext <;> simp [A] <;> ring

/-- `L(B)`, in coordinates. -/
theorem lor_B (v : 𝕄) : (toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) v = mink3 (7 / 2 * v.1 - 3 / 2 * v.2 0 - 3 * v.2 1) (-(3 / 2) * v.1 + 3 / 2 * v.2 0 + v.2 1) (-(3 * v.1) + v.2 0 + 3 * v.2 1) := by
  rw [lor, spinL_apply]
  apply mink3_ext <;> simp [B] <;> ring

/-- **`L(A)` and `L(B)` have no common commuting element but `1` in `SO₀(1, 2)`.** -/
theorem eq_one_of_commute {X : lorentz 2} (hA : X * toLorentz A = toLorentz A * X) (hB : X * toLorentz B = toLorentz B * X) : X = 1 := by
  have hA' : ∀ w, (X : 𝕄 ≃ₗ[ℝ] 𝕄) ((toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) w) = (toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) ((X : 𝕄 ≃ₗ[ℝ] 𝕄) w) := fun w =>
    congrArg (fun Y : lorentz 2 => (Y : 𝕄 ≃ₗ[ℝ] 𝕄) w) hA
  have hB' : ∀ w, (X : 𝕄 ≃ₗ[ℝ] 𝕄) ((toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) w) = (toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) ((X : 𝕄 ≃ₗ[ℝ] 𝕄) w) := fun w =>
    congrArg (fun Y : lorentz 2 => (Y : 𝕄 ≃ₗ[ℝ] 𝕄) w) hB
  obtain ⟨p, hp⟩ : ∃ p, p = (X : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 1 0 0) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (X : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 1 0) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (X : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 0 1) := ⟨_, rfl⟩
  have hX : ∀ a b c : ℝ, (X : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 a b c) = a • p + b • q + c • r := fun a b c => by
    rw [hp, hq, hr, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    apply mink3_ext <;> simp
  have a0 := hA' (mink3 1 0 0)
  have a1 := hA' (mink3 0 1 0)
  have a2 := hA' (mink3 0 0 1)
  have b0 := hB' (mink3 1 0 0)
  have b1 := hB' (mink3 0 1 0)
  have b2 := hB' (mink3 0 0 1)
  rw [← hp] at a0 b0
  rw [← hq] at a1 b1
  rw [← hr] at a2 b2
  rw [lor_A, lor_A, hX] at a0 a1 a2
  rw [lor_B, lor_B, hX] at b0 b1 b2
  have k1 : ∀ x y : 𝕄, (x + y).1 = x.1 + y.1 ∧ (x + y).2 0 = x.2 0 + y.2 0 ∧ (x + y).2 1 = x.2 1 + y.2 1 := fun _ _ => ⟨rfl, rfl, rfl⟩
  have k2 : ∀ (c : ℝ) (x : 𝕄), (c • x).1 = c * x.1 ∧ (c • x).2 0 = c * x.2 0 ∧ (c • x).2 1 = c * x.2 1 := fun _ _ => ⟨rfl, rfl, rfl⟩
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] at a0 a1 a2 b0 b1 b2
  have coor : ∀ {x y : 𝕄}, x = y → x.1 = y.1 ∧ x.2 0 = y.2 0 ∧ x.2 1 = y.2 1 := by rintro x _ rfl; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨a00, a01, a02⟩ := coor a0
  obtain ⟨a10, a11, a12⟩ := coor a1
  obtain ⟨a20, a21, a22⟩ := coor a2
  obtain ⟨b00, b01, b02⟩ := coor b0
  obtain ⟨b10, b11, b12⟩ := coor b1
  obtain ⟨b20, b21, b22⟩ := coor b2
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, (k1 _ _).1, (k1 _ _).2.1, (k1 _ _).2.2, (k2 _ _).1, (k2 _ _).2.1, (k2 _ _).2.2] at a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22
  have e1 : p.2 0 = 0 := by linear_combination (3/16) * a00 + (-1/16) * a01 + (-1/2) * a02 + (9/16) * a10 + (-9/16) * a11 + (-3/4) * a12 + (1/8) * b01 + (-1/4) * b02
  have e2 : p.2 1 = 0 := by linear_combination (-3/8) * a00 + (-7/8) * a01 + (1/2) * a02 + (-9/8) * a10 + (-15/8) * a11 + (-1/4) * b01 + (1/2) * b02
  have e3 : q.1 = 0 := by linear_combination (17/48) * a00 + (7/16) * a01 + (-1/2) * a02 + (17/16) * a10 + (15/16) * a11 + (-3/4) * a12 + (1/8) * b01 + (-1/4) * b02
  have e4 : q.2 1 = 0 := by linear_combination (-1/8) * a00 + (-7/24) * a01 + (-1/6) * a02 + (-3/8) * a10 + (-5/8) * a11 + (-1/12) * b01 + (-1/6) * b02
  have e5 : r.1 = 0 := by linear_combination (1/24) * a00 + (-5/8) * a01 + (1/2) * a02 + (-7/8) * a10 + (-9/8) * a11 + (-1/4) * b01 + (1/2) * b02
  have e6 : r.2 0 = 0 := by linear_combination (1/8) * a00 + (11/24) * a01 + (-1/6) * a02 + (3/8) * a10 + (5/8) * a11 + (-1/12) * b01 + (-1/6) * b02
  have e7 : q.2 0 = p.1 := by linear_combination (1/4) * a00 + (-5/12) * a01 + (-2/3) * a02 + (3/4) * a10 + (-3/4) * a11 + (-1) * a12 + (-1/6) * b01 + (-1/3) * b02
  have e8 : r.2 1 = p.1 := by linear_combination (-1/16) * a00 + (1/48) * a01 + (1/3) * a02 + (-3/16) * a10 + (3/16) * a11 + (1/4) * a12 + (-1/24) * b01 + (-1/12) * b02
  have h1 : IsFutureTimelike p := hp ▸ lorentz.isFutureTimelike_apply X.2 (by simp [IsFutureTimelike, minkQ_coords])
  have h2 : minkB p p = minkB (mink3 1 0 0) (mink3 1 0 0) := hp ▸ lorentz.minkB_apply X.2 _ _
  have h3 : p.1 = 1 := by
    have h0 : 0 < p.1 := h1.1
    rw [minkB_coords, minkB_coords, e1, e2] at h2
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] at h2
    have h4 : (p.1 - 1) * (p.1 + 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.1 h4 with h5 | h5
    · linarith only [h5]
    · linarith only [h5, h0]
  refine Subtype.ext (LinearEquiv.ext fun w => ?_)
  rw [eq_mink3 w, hX]
  show _ = mink3 _ _ _
  apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, (k1 _ _).1, (k1 _ _).2.1, (k1 _ _).2.2, (k2 _ _).1, (k2 _ _).2.1, (k2 _ _).2.2, e1, e2, e3, e4, e5, e6, e7, e8, h3] <;> ring

/-- The translation by `w`. -/
noncomputable def trans (w : 𝕄) : isom 2 := aff 1 w

theorem trans_smul (w x : 𝕄) : trans w • x = x + w := by rw [trans, aff_smul, map_one]; rfl

/-- `x ↦ L(M)x + t`, conjugated by the translation of vector `w`, is `x ↦ L(M)x + t + (w − L(M)w)`. -/
theorem trans_mul_aff (M : SL(2, ℤ)) (t t' w : 𝕄) : aff M t' * trans w = trans w * aff M t ↔ t' = t + (w - (toLorentz M : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
  constructor
  · intro h
    have := congrArg (fun k : isom 2 => k • (0 : 𝕄)) h
    simp only [mul_smul, trans_smul, aff_smul, map_zero, zero_add] at this
    rw [← eq_sub_iff_add_eq'] at this
    rw [this]; abel
  · rintro rfl
    refine CuspTube.isom_eq_of_eqOn' fun x => ?_
    simp only [mul_smul, trans_smul, aff_smul, map_add]; abel

/-- **A conjugation between two of the `ρ_{u,v}` is a translation**, `w`: it adds the coboundary `((1 − L(A))w, (1 − L(B))w)` to `(u, v)`. -/
theorem isConjRep_rep_iff_exists (u v u' v' : 𝕄) : IsConjRep (rep u v) (rep u' v') ↔
    ∃ w, u' = u + (w - (toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) w) ∧ v' = v + (w - (toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) w) := by
  constructor
  · rintro ⟨k, hk⟩
    have ha := eq_mul_inv_iff_mul_eq.1 (hk (SurfaceGroup.a 0))
    have hb := eq_mul_inv_iff_mul_eq.1 (hk (SurfaceGroup.b 0))
    rw [rep_a, rep_a] at ha
    rw [rep_b, rep_b] at hb
    have h1 : linearPart k = 1 := eq_one_of_commute
      (by have := congrArg linearPart ha; rw [map_mul, map_mul, linearPart_aff, linearPart_aff] at this; exact this.symm)
      (by have := congrArg linearPart hb; rw [map_mul, map_mul, linearPart_aff, linearPart_aff] at this; exact this.symm)
    have h2 : k = trans (trOf k) := CuspTube.isom_eq_of_eqOn' fun x => by
      rw [trans_smul, smul_eq_lin_add, linOf_eq_linearPart, h1]; rfl
    rw [h2] at ha hb
    exact ⟨trOf k, (trans_mul_aff _ _ _ _).1 ha, (trans_mul_aff _ _ _ _).1 hb⟩
  · rintro ⟨w, hu, hv⟩
    refine ⟨trans w, fun γ => ?_⟩
    have h : rep u' v' = (MulAut.conj (trans w)).toMonoidHom.comp (rep u v) := hom_ext
      (by rw [rep_a]; show _ = trans w * rep u v _ * (trans w)⁻¹; rw [rep_a]; exact eq_mul_inv_iff_mul_eq.2 ((trans_mul_aff _ _ _ _).2 hu))
      (by rw [rep_b]; show _ = trans w * rep u v _ * (trans w)⁻¹; rw [rep_b]; exact eq_mul_inv_iff_mul_eq.2 ((trans_mul_aff _ _ _ _).2 hv))
    exact DFunLike.congr_fun h γ

/-- `α = ⟨u, (0, 2, 1)⟩`: the translation part of `ρ(a)` along the vector fixed by `L(A)`. -/
noncomputable def al (u : 𝕄) : ℝ := minkB u (mink3 0 2 1)

/-- `β = ⟨v, (0, −2, 1)⟩`: the translation part of `ρ(b)` along the vector fixed by `L(B)`. -/
noncomputable def be (v : 𝕄) : ℝ := minkB v (mink3 0 (-2) 1)

theorem al_eq (u : 𝕄) : al u = 2 * u.2 0 + u.2 1 := by simp [al, minkB_coords]; ring

theorem be_eq (v : 𝕄) : be v = -2 * v.2 0 + v.2 1 := by simp [be, minkB_coords]; ring

/-- `(0, 2, 1)` is fixed by `L(A)`, `(0, −2, 1)` by `L(B)`. -/
theorem fixed_a_b : (toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 2 1) = mink3 0 2 1 ∧ (toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 (-2) 1) = mink3 0 (-2) 1 := by
  constructor <;> first | rw [lor_A] | rw [lor_B]
  all_goals apply mink3_ext <;> simp <;> norm_num

/-- `α` and `β` vanish on the coboundaries. -/
theorem al_be_cob (w : 𝕄) : al (w - (toLorentz A : 𝕄 ≃ₗ[ℝ] 𝕄) w) = 0 ∧ be (w - (toLorentz B : 𝕄 ≃ₗ[ℝ] 𝕄) w) = 0 := by
  rw [al_eq, be_eq, lor_A, lor_B]
  constructor <;> simp <;> ring

theorem al_add (u u' : 𝕄) : al (u + u') = al u + al u' := by simp [al_eq]; ring

theorem be_add (v v' : 𝕄) : be (v + v') = be v + be v' := by simp [be_eq]; ring

/-- **(b)** For `(u, v)`, `(u', v')` with `ρ_{u,v}`, `ρ_{u',v'}` admissible, these are conjugate in `Isom₀(𝕄)` if and only if `α = α'` and `β = β'`. -/
theorem isConjRep_rep_iff {u v u' v' : 𝕄} (h : IsAdmissible (rep u v)) (h' : IsAdmissible (rep u' v')) :
    IsConjRep (rep u v) (rep u' v') ↔ al u = al u' ∧ be v = be v' := by
  rw [isConjRep_rep_iff_exists]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    rw [al_add, be_add, (al_be_cob w).1, (al_be_cob w).2, add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨ha, hb⟩
    rw [isAdmissible_rep_iff] at h h'
    rw [al_eq, al_eq] at ha
    rw [be_eq, be_eq] at hb
    -- `P = (d₁ + e₁)/2`, `Q = (d₀ + e₀)/2`, `d = u' − u`, `e = v' − v`
    refine ⟨mink3 (3 / 2 * ((u'.2 0 - u.2 0 + (v'.2 0 - v.2 0)) / 2) + 1 / 2 * ((u'.1 - u.1 + (v'.1 - v.1)) / 2))
      (5 / 2 * ((u'.2 0 - u.2 0 + (v'.2 0 - v.2 0)) / 2) + 3 / 2 * ((u'.1 - u.1 + (v'.1 - v.1)) / 2)) ((u'.2 0 - u.2 0 - (v'.2 0 - v.2 0)) / 2), ?_, ?_⟩ <;>
      first | rw [lor_A] | rw [lor_B]
    all_goals apply mink3_ext <;> simp <;> linarith

/-- `u = (α/2)(1, 1, 0)`. -/
noncomputable def U (α : ℝ) : 𝕄 := (α / 2) • mink3 1 1 0

/-- `v = −(β/2)(1, 1, 0)`. -/
noncomputable def V (β : ℝ) : 𝕄 := -(β / 2) • mink3 1 1 0

/-- **(b), every `(α, β)` occurs**: with `u = (α/2)(1, 1, 0)`, `v = −(β/2)(1, 1, 0)`. -/
theorem rep_U_V (α β : ℝ) : IsAdmissible (rep (U α) (V β)) ∧ al (U α) = α ∧ be (V β) = β := by
  refine ⟨(isAdmissible_rep_iff _ _).2 ?_, ?_, ?_⟩
  · simp [U, V]
  · rw [al_eq]; simp [U]; ring
  · rw [be_eq]; simp [V]; ring

/-- A representation is **linear** when its translation parts are zero; its image is in `SO₀(1, 2)`. -/
def IsLinear {g s : ℕ} (ρ : SurfaceGroup g s →* isom 2) : Prop := ∀ γ, trOf (ρ γ) = 0

theorem isLinear_rep_zero : IsLinear (rep 0 0) := fun γ => by
  have h0 : ∀ M, aff M 0 = acdnLorentzToIsom (toLorentz M) := fun M => CuspTube.isom_eq_of_eqOn' fun x => by
    rw [aff_smul, add_zero]; rfl
  have h : rep 0 0 = acdnLorentzToIsom.comp (toLorentz.comp toSL) := hom_ext
    (by rw [rep_a, h0]; show _ = acdnLorentzToIsom (toLorentz (toSL _)); rw [toSL_a])
    (by rw [rep_b, h0]; show _ = acdnLorentzToIsom (toLorentz (toSL _)); rw [toSL_b])
  rw [h]
  show trOf (acdnLorentzToIsom (toLorentz (toSL γ))) = 0
  have h1 := smul_eq_lin_add (acdnLorentzToIsom (toLorentz (toSL γ))) 0
  rw [map_zero, zero_add] at h1
  exact h1.symm.trans (map_zero (toLorentz (toSL γ) : 𝕄 ≃ₗ[ℝ] 𝕄))

/-- **`ρ_{u,v}`, admissible, is conjugate to a linear representation if and only if `α = β = 0`.** -/
theorem isConjRep_linear_iff {u v : 𝕄} (h : IsAdmissible (rep u v)) : (∃ σ, IsLinear σ ∧ IsConjRep (rep u v) σ) ↔ al u = 0 ∧ be v = 0 := by
  constructor
  · rintro ⟨σ, h0, k, hk⟩
    have h1 : ∀ γ, rep u v γ • (k⁻¹ • (0 : 𝕄)) = k⁻¹ • (0 : 𝕄) := fun γ => by
      have h2 : σ γ • (0 : 𝕄) = 0 := by rw [smul_eq_lin_add, map_zero, zero_add, h0]
      rw [hk, mul_smul, mul_smul] at h2
      rw [eq_inv_smul_iff]; exact h2
    have ha := h1 (SurfaceGroup.a 0)
    have hb := h1 (SurfaceGroup.b 0)
    rw [rep_a, aff_smul, ← eq_sub_iff_add_eq'] at ha
    rw [rep_b, aff_smul, ← eq_sub_iff_add_eq'] at hb
    rw [ha, hb]; exact al_be_cob _
  · rintro ⟨ha, hb⟩
    have h0 : IsAdmissible (rep 0 0) := (isAdmissible_rep_iff 0 0).2 (by simp)
    exact ⟨rep 0 0, isLinear_rep_zero, (isConjRep_rep_iff h h0).2 ⟨by rw [ha, al_eq]; simp, by rw [hb, be_eq]; simp⟩⟩

/-! ## 4. A marked manifold for each `(α, β)` -/

/-- `2g − 2 + s > 0` for `(1, 1)`. -/
theorem one_one : 0 < 2 * ((1 : ℕ) : ℤ) - 2 + (1 : ℕ) := by norm_num

section Mfd

open EGeZeroBridge E0Class HolonomyPrinted

/-- **(d)** For each `(α, β)` there is a connected globally hyperbolic Cauchy-maximal `𝔼₀`-manifold `N`, with a compact connected Cauchy surface `Σ`, smooth, space-like at its regular
points, and `N ≅ Σ × ℝ`, whose singular points are **one** BTZ line `{q} × ℝ`, `π₁(Σ ∖ {q})` being the group of the torus with one puncture, with a marking and a developing pair of `reg(N)` whose holonomy
is `ρ_{u,v}`, `u = (α/2)(1, 1, 0)`, `v = −(β/2)(1, 1, 0)`. For `(α, β) ≠ 0` it is conjugate to no linear representation. -/
theorem exists_mfd (α β : ℝ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure (isom 2) 𝕄 N) (_ : T2Space N) (_ : ConnectedSpace N) (D : Causal.Causality N) (Sig : Set N),
      (IsSpacetime D ∧ BTZType.IsEManifold N {0} ∧ D.GloballyHyperbolic ∧ IsCauchyMaximal D {0}) ∧
      (CuspCauchy.IsSmoothCauchySurface D Sig ∧ EGeZeroAddParam.IsSurface (⊤ : ℕ∞) Sig ∧ IsCompact Sig ∧ IsConnected Sig) ∧
        ∃ (x₀ : regOpens N) (μ : Marking N 1 1 x₀),
          (∃ (ψ : Sig × ℝ ≃ₜ N) (q : Sig), (∀ x, ψ (x, 0) = x) ∧ (μ.line 0).1 = ψ '' ({q} ×ˢ Set.univ) ∧
            Sing (isom 2) 𝕄 N = ψ '' ({q} ×ˢ Set.univ) ∧ ∀ c : (({q} : Set Sig)ᶜ : Set Sig), Nonempty (SurfaceGroup 1 1 ≃* FundamentalGroup (({q} : Set Sig)ᶜ : Set Sig) c)) ∧
          ∃ (𝒟 : Causal.UniversalCover (regFlat N) x₀ → 𝕄) (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat N) x₀) →* isom 2),
            IsDevelopingPair (M := regFlat N) x₀ 𝒟 ϱ ∧ (ϱ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom = rep (U α) (V β) ∧
              (α ≠ 0 ∨ β ≠ 0 → ¬ ∃ σ, IsLinear σ ∧ IsConjRep ((ϱ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) σ) := by
  obtain ⟨h, h1, h2⟩ := rep_U_V α β
  obtain ⟨N, i1, i2, i3, i4, D, Sig, k1, k2, x₀, μ, ⟨ψ, q, l1, -, l3, l4, l5⟩, 𝒟, ϱ, m1, m2⟩ := SurjConstruct.exists_of_isAdmissible_printed one_one one_pos h
  have hq : Set.range q = {q 0} := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; rw [Subsingleton.elim j 0]; rfl
    · rintro rfl; exact ⟨0, rfl⟩
  rw [hq] at l4 l5
  refine ⟨N, i1, i2, i3, i4, D, Sig, k1, k2, x₀, μ, ⟨ψ, q 0, l1, l3 0, l4, l5⟩, 𝒟, ϱ, m1, m2, fun hne => ?_⟩
  rw [m2, isConjRep_linear_iff h, h1, h2]
  rintro ⟨rfl, rfl⟩
  exact hne.elim (· rfl) (· rfl)

end Mfd

/-! ## 5. The plane in the deformation space -/

section Fibre

variable {g s : ℕ}

/-- The homomorphisms `Γ → SO₀(1, 2)`, up to conjugation by `SO₀(1, 2)`. -/
def linSetoid (g s : ℕ) : Setoid (SurfaceGroup g s →* lorentz 2) where
  r l l' := ∃ X : lorentz 2, ∀ γ, l' γ = X * l γ * X⁻¹
  iseqv := ⟨fun _ => ⟨1, fun _ => by group⟩, fun ⟨X, h⟩ => ⟨X⁻¹, fun γ => by rw [h]; group⟩, fun ⟨X, h⟩ ⟨Y, h'⟩ => ⟨Y * X, fun γ => by rw [h', h]; group⟩⟩

/-- The set of their classes. No Teichmüller space is defined here. By hand, the classes of the linear parts of the admissible representations are two copies of
it, one for each orientation of `Σ*`. -/
def LinClass (g s : ℕ) : Type := Quotient (linSetoid g s)

/-- The class of a homomorphism. -/
def LinClass.mk (l : SurfaceGroup g s →* lorentz 2) : LinClass g s := Quotient.mk _ l

theorem LinClass.mk_eq_iff {l l' : SurfaceGroup g s →* lorentz 2} : LinClass.mk l = LinClass.mk l' ↔ ∃ X : lorentz 2, ∀ γ, l' γ = X * l γ * X⁻¹ :=
  Quotient.eq (r := linSetoid g s)

/-- **The projection `[ρ] ↦ [ρ_L]`**. By hand, it is `T𝒯_{g,s} → 𝒯_{g,s}` on each of the two copies, one for each orientation of `Σ*`. -/
noncomputable def linPart : AdmClass g s → LinClass g s :=
  Quotient.lift (s := admSetoid g s) (fun ρ => LinClass.mk (linearPart.comp ρ.1)) fun _ _ ⟨k, hk⟩ =>
    LinClass.mk_eq_iff.2 ⟨linearPart k, fun γ => by simp only [MonoidHom.comp_apply, hk, map_mul, map_inv]⟩

theorem linPart_mk {ρ : SurfaceGroup g s →* isom 2} (h : IsAdmissible ρ) : linPart (.mk ρ h) = .mk (linearPart.comp ρ) := rfl

/-- To be admissible does not change under a conjugation. -/
theorem isAdmissible_of_isConjRep {ρ ρ' : SurfaceGroup g s →* isom 2} (h : IsAdmissible ρ) (hc : IsConjRep ρ ρ') : IsAdmissible ρ' := by
  obtain ⟨k, hk⟩ := hc
  have hl : ∀ γ, linearPart (ρ' γ) = linearPart k * linearPart (ρ γ) * (linearPart k)⁻¹ := fun γ => by rw [hk, map_mul, map_mul, map_inv]
  refine ⟨fun x y hxy => h.faithful ?_, ?_, fun j => ?_, fun j => ?_⟩
  · have h1 : linearPart (ρ' x) = linearPart (ρ' y) := hxy
    rw [hl, hl] at h1
    exact mul_left_cancel (mul_right_cancel h1)
  · haveI := Lox.lorentz_isTopologicalGroup (d := 2)
    haveI := h.discrete
    refine DiscreteTopology.of_continuous_injective (f := fun x : (linearPart.comp ρ').range =>
      (⟨(linearPart k)⁻¹ * x.1 * linearPart k, by
        obtain ⟨_, γ, rfl⟩ := x
        refine ⟨γ, ?_⟩
        show linearPart (ρ γ) = (linearPart k)⁻¹ * linearPart (ρ' γ) * linearPart k
        rw [hl]; group⟩ : (linearPart.comp ρ).range)) ?_ fun x y hxy => ?_
    · exact Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
    · exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  · rw [hk, linOf_mul, linOf_mul, linOf_inv]; exact (h.parabolic j).conj (linOf_mem _)
  · rw [hk, isTangentTranslation_conj]; exact h.tangent j

/-- **« Conjugate linear part » and « given linear part » are the same condition on a class**: if `[ρ_L] = [l]`, the class of `ρ` has a representative of linear part `l`. -/
theorem linPart_eq_iff {a : AdmClass g s} {l : SurfaceGroup g s →* lorentz 2} :
    linPart a = .mk l ↔ ∃ (ρ : SurfaceGroup g s →* isom 2) (h : IsAdmissible ρ), AdmClass.mk ρ h = a ∧ linearPart.comp ρ = l := by
  constructor
  · obtain ⟨ρ, h, rfl⟩ := a.exists_mk
    intro h1
    obtain ⟨X, hX⟩ := LinClass.mk_eq_iff.1 h1
    have hc : IsConjRep ρ ((MulAut.conj (acdnLorentzToIsom X)).toMonoidHom.comp ρ) := ⟨acdnLorentzToIsom X, fun _ => rfl⟩
    have h2 := isAdmissible_of_isConjRep h hc
    refine ⟨_, h2, (AdmClass.mk_eq_iff.2 hc).symm, MonoidHom.ext fun γ => ?_⟩
    rw [hX]
    show linearPart (acdnLorentzToIsom X * ρ γ * (acdnLorentzToIsom X)⁻¹) = _
    rw [map_mul, map_mul, map_inv, show linearPart (acdnLorentzToIsom X) = X from Subtype.ext rfl]; rfl
  · rintro ⟨ρ, h, rfl, rfl⟩; rfl

/-- The linear part `a ↦ L(A)`, `b ↦ L(B)`. -/
noncomputable def lin₀ : SurfaceGroup 1 1 →* lorentz 2 := toLorentz.comp toSL

theorem linearPart_rep (u v : 𝕄) : linearPart.comp (rep u v) = lin₀ := MonoidHom.ext fun γ => lin u v γ

/-- The representations of linear part `lin₀` are the `ρ_{u,v}`. -/
theorem linearPart_eq_iff {ρ : SurfaceGroup 1 1 →* isom 2} : linearPart.comp ρ = lin₀ ↔ ∃ u v, ρ = rep u v := by
  constructor
  · intro h
    have h1 : ∀ γ, linearPart (ρ γ) = linearPart (rep 0 0 γ) := fun γ => (DFunLike.congr_fun h γ).trans (lin 0 0 γ).symm
    refine ⟨trOf (ρ (SurfaceGroup.a 0)), trOf (ρ (SurfaceGroup.b 0)), hom_ext ?_ ?_⟩ <;> refine CuspTube.isom_eq_of_eqOn' fun x => ?_
    · rw [rep_a, aff_smul, smul_eq_lin_add, linOf_eq_linearPart, h1, rep_a, linearPart_aff]
    · rw [rep_b, aff_smul, smul_eq_lin_add, linOf_eq_linearPart, h1, rep_b, linearPart_aff]
  · rintro ⟨u, v, rfl⟩; exact linearPart_rep u v

/-- The class of `ρ_{u,v}`, `u = (α/2)(1, 1, 0)`, `v = −(β/2)(1, 1, 0)`. -/
noncomputable def admPt (p : ℝ × ℝ) : AdmClass 1 1 := .mk (rep (U p.1) (V p.2)) (rep_U_V p.1 p.2).1

/-- The classes of `ρ_{u,v}` are given by `(α, β)`. -/
theorem mk_rep {u v : 𝕄} (h : IsAdmissible (rep u v)) : AdmClass.mk (rep u v) h = admPt (al u, be v) := by
  obtain ⟨h0, h1, h2⟩ := rep_U_V (al u) (be v)
  exact AdmClass.mk_eq_iff.2 ((isConjRep_rep_iff h h0).2 ⟨h1.symm, h2.symm⟩)

theorem admPt_injective : Injective admPt := fun p q h => by
  obtain ⟨h1, h2⟩ := (isConjRep_rep_iff (rep_U_V p.1 p.2).1 (rep_U_V q.1 q.2).1).1 (AdmClass.mk_eq_iff.1 h)
  rw [(rep_U_V p.1 p.2).2.1, (rep_U_V q.1 q.2).2.1] at h1
  rw [(rep_U_V p.1 p.2).2.2, (rep_U_V q.1 q.2).2.2] at h2
  exact Prod.ext h1 h2

/-- **The classes of admissible representations over `[lin₀]` are a plane.** -/
theorem range_admPt : Set.range admPt = {a | linPart a = .mk lin₀} := by
  ext a; constructor
  · rintro ⟨p, rfl⟩; exact congrArg LinClass.mk (linearPart_rep _ _)
  · intro h
    obtain ⟨ρ, h1, rfl, h2⟩ := linPart_eq_iff.1 h
    obtain ⟨u, v, rfl⟩ := linearPart_eq_iff.1 h2
    exact ⟨_, (mk_rep h1).symm⟩

/-- **The marked manifold of `(α, β)`**, up to isomorphism: the one of holonomy `ρ_{u,v}`, `u = (α/2)(1, 1, 0)`, `v = −(β/2)(1, 1, 0)`. -/
noncomputable def pt (p : ℝ × ℝ) : DefSpace 1 1 := surjInv (btzthm_princ one_one one_pos).2.2 (admPt p)

theorem hol_pt (p : ℝ × ℝ) : hol one_one (pt p) = admPt p := surjInv_eq _ _

/-- **`pt (α, β)` is given by the translation parts**: a marked manifold `X` has the class `pt (⟨u, (0, 2, 1)⟩, ⟨v, (0, −2, 1)⟩)` if and only if the admissible `ρ_{u,v}` is a holonomy
of `X`. -/
theorem mk_eq_pt_iff {X : MarkedMfd 1 1} {u v : 𝕄} (h : IsAdmissible (rep u v)) : DefSpace.mk X = pt (al u, be v) ↔ X.IsHol (rep u v) := by
  rw [← hol_mk_eq_iff one_one (h := h), mk_rep, ← hol_pt]
  exact (btzthm_princ one_one one_pos).2.1.eq_iff.symm

/-- **(c)** `(α, β) ↦ pt (α, β)` is a bijection from `ℝ²` onto the fibre over `[lin₀]` of `DefSpace 1 1 → LinClass 1 1`, `X ↦ [ρ_L]`, `ρ` a holonomy of `X`: the
`X` for which `ρ_L` is conjugate to `lin₀` in `SO₀(1, 2)`; by `linPart_eq_iff` the same as those that have a holonomy of linear part `lin₀`. This fibre is in the direct part. -/
theorem bijOn_pt : Set.BijOn pt Set.univ {x : DefSpace 1 1 | linPart (hol one_one x) = .mk lin₀} ∧ ∀ p, (pt p).IsDirect := by
  refine ⟨⟨fun p _ => ?_, fun p _ q _ h => admPt_injective (by rw [← hol_pt, ← hol_pt, h]), fun x hx => ?_⟩, fun p => ?_⟩
  · have : admPt p ∈ {a | linPart a = .mk lin₀} := range_admPt ▸ Set.mem_range_self p
    rw [← hol_pt] at this; exact this
  · obtain ⟨p, hp⟩ : hol one_one x ∈ Set.range admPt := range_admPt ▸ hx
    exact ⟨p, trivial, (btzthm_princ one_one one_pos).2.1 ((hol_pt p).trans hp)⟩
  · refine (isDirect_hol_iff one_one _).1 ?_
    rw [hol_pt]; exact isDirect_rep _ _

/-- **The other sense**: `(α, β) ↦ (pt (α, β)).reflect`, the marking composed with the reflection `r` of the group, is a bijection from `ℝ²` onto the fibre over `[lin₀ ∘ r]`, which is in the
opposite part. The two fibres are disjoint. -/
theorem bijOn_pt_reflect : Set.BijOn (fun p => (pt p).reflect) Set.univ {x : DefSpace 1 1 | linPart (hol one_one x) = .mk (lin₀.comp BTZAdm.reflect)} ∧
    (∀ p, (pt p).reflect.IsOpposite ∧ ¬ (pt p).reflect.IsDirect) ∧ LinClass.mk lin₀ ≠ .mk (lin₀.comp BTZAdm.reflect) := by
  have key : ∀ (a : AdmClass 1 1) (l : SurfaceGroup 1 1 →* lorentz 2), linPart a = .mk l → linPart a.reflect = .mk (l.comp BTZAdm.reflect) := fun a l h => by
    obtain ⟨ρ, h1, rfl, rfl⟩ := linPart_eq_iff.1 h
    rfl
  have hr : (lin₀.comp BTZAdm.reflect).comp BTZAdm.reflect = lin₀ := MonoidHom.ext fun γ => congrArg lin₀ (BTZAdm.reflect_reflect γ)
  have hop : ∀ p, (pt p).reflect.IsOpposite ∧ ¬ (pt p).reflect.IsDirect := fun p => by
    have h : (pt p).reflect.IsOpposite := by
      have h1 : ¬ (pt p).IsOpposite := fun h => (DefSpace.isOpposite_iff one_one one_pos (pt p)).1 h (bijOn_pt.2 p)
      rw [DefSpace.isOpposite_iff one_one one_pos, DefSpace.isDirect_reflect_iff]; exact h1
    exact ⟨h, (DefSpace.isOpposite_iff one_one one_pos (pt p).reflect).1 h⟩
  have hm : ∀ p, linPart (hol one_one (pt p).reflect) = .mk (lin₀.comp BTZAdm.reflect) := fun p => by
    rw [hol_reflect]; exact key _ _ (bijOn_pt.1.mapsTo trivial)
  refine ⟨⟨fun p _ => hm p, fun p _ q _ h => ?_, fun x hx => ?_⟩, hop, fun h => ?_⟩
  · have h1 := congrArg DefSpace.reflect h
    simp only [DefSpace.reflect_reflect] at h1
    exact bijOn_pt.1.injOn trivial trivial h1
  · have h1 : linPart (hol one_one x.reflect) = .mk lin₀ := by
      rw [hol_reflect]; have := key _ _ hx; rwa [hr] at this
    obtain ⟨p, -, hp⟩ := bijOn_pt.1.surjOn h1
    exact ⟨p, trivial, by simp only [hp, DefSpace.reflect_reflect]⟩
  · obtain ⟨p, -, hp⟩ := bijOn_pt.1.surjOn (show linPart (hol one_one (pt 0).reflect) = .mk lin₀ from (hm 0).trans h.symm)
    exact (hop 0).2 (hp ▸ bijOn_pt.2 p)

/-- **On the manifolds**: a holonomy of a marked manifold of class `pt (α, β)` is conjugate to a linear representation if and only if `α = β = 0`. -/
theorem isHol_linear_iff {X : MarkedMfd 1 1} {p : ℝ × ℝ} (hX : DefSpace.mk X = pt p) {ρ : SurfaceGroup 1 1 →* isom 2} (hρ : X.IsHol ρ) :
    (∃ σ, IsLinear σ ∧ IsConjRep ρ σ) ↔ p = 0 := by
  have h := hol_pt p
  rw [← hX, admPt, hol_mk_eq_iff] at h
  have hc : IsConjRep ρ (rep (U p.1) (V p.2)) := hρ.isConjRep h (.refl X)
  have htr : ∀ {ρ₁ ρ₂ ρ₃ : SurfaceGroup 1 1 →* isom 2}, IsConjRep ρ₁ ρ₂ → IsConjRep ρ₂ ρ₃ → IsConjRep ρ₁ ρ₃ := fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l * k, fun c => by rw [hl, hk]; group⟩
  obtain ⟨h1, h2, h3⟩ := rep_U_V p.1 p.2
  have h4 := isConjRep_linear_iff h1
  rw [h2, h3] at h4
  rw [Prod.ext_iff]
  exact Iff.trans ⟨fun ⟨σ, k1, k2⟩ => ⟨σ, k1, htr hc.symm k2⟩, fun ⟨σ, k1, k2⟩ => ⟨σ, k1, htr hc k2⟩⟩ h4

end Fibre

/-! ## 6. The instance `α = 2`, `β = 0` -/

/-- **An instance**, `(α, β) = (2, 0)`: `u = (1, 1, 0)`, `v = 0`. `ρ` is admissible and direct, `ρ(a)` has no fixed point, `ρ` is conjugate to no linear representation, and it is the holonomy of a
marked manifold, direct, whose class is not that of `(0, 0)`. -/
theorem instance_two_zero : U 2 = mink3 1 1 0 ∧ V 0 = 0 ∧ IsAdmissible (rep (mink3 1 1 0) 0) ∧ IsDirect (rep (mink3 1 1 0) 0) ∧
    (∀ x : 𝕄, rep (mink3 1 1 0) 0 (SurfaceGroup.a 0) • x ≠ x) ∧ (¬ ∃ σ, IsLinear σ ∧ IsConjRep (rep (mink3 1 1 0) 0) σ) ∧
      ∃ X : MarkedMfd 1 1, X.IsHol (rep (mink3 1 1 0) 0) ∧ X.IsDirect ∧ DefSpace.mk X = pt (2, 0) ∧ DefSpace.mk X ≠ pt (0, 0) := by
  have hU : U 2 = mink3 1 1 0 := by simp [U]
  have hV : V 0 = 0 := by simp [V]
  obtain ⟨h1, h2, h3⟩ := rep_U_V 2 0
  rw [hU] at h1 h2; rw [hV] at h1 h3
  obtain ⟨X, hX⟩ := (pt (2, 0)).exists_mk
  have hh := hol_pt (2, 0)
  rw [← hX, admPt, hol_mk_eq_iff] at hh
  simp only [hU, hV] at hh
  refine ⟨hU, hV, h1, isDirect_rep _ _, fun x hx => ?_, fun h => ?_, X, hh, hh.isDirect_iff.1 (isDirect_rep _ _), hX, fun h => ?_⟩
  · rw [rep_a, aff_smul, ← eq_sub_iff_add_eq'] at hx
    rw [hx, (al_be_cob x).1] at h2; norm_num at h2
  · rw [isConjRep_linear_iff h1, h2] at h; exact two_ne_zero h.1
  · have := bijOn_pt.1.injOn trivial trivial (hX.symm.trans h)
    simp at this

end TorusInstance

end GX
