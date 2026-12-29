import GX.BTZ.HolonomyPrinted
import GX.BBS.PhotonCircles

/-!
# The marked surface group with punctures: its peripheral elements, its freeness, its reflection, and the two copies of the admissible representations

Target `T-btz-surj-peripheral` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 1.3 and § 2, step 1). A step towards the
surjectivity of `papers/btz/legacy/labeled/BTZ_1.tex` § 4.2 (`btzprop:surjective`), which is not proved here.

> Let $\Gamma = \left\langle a_1,b_1,\cdots,a_g,b_g, c_1,\cdots,c_s \left |  \prod_{i=1}^g [a_i,b_i] \prod_{j=1}^s c_j=1\right.\right\rangle$
> be a marked surface group. (l.1139)

> Since $\rho_L$ is faithful, the $u_i$ are distinct (l.1192)

`Γ` is `GX.BTZAdm.SurfaceGroup g s`.

* **The peripheral elements**, `2g − 2 + s > 0`. `c_eq_zpow`: `cⱼ = xᵏ` gives `k = ±1`; more, `cⱼᵐ = xᵏ` gives `k ∣ m` (`dvd_of_c_zpow_eq_zpow`).
  `isConj_c_zpow_iff`: `cᵢᵐ` and `cⱼⁿ` are conjugate if and only if `i = j` and `m = n`, or `m = n = 0`. So `cⱼ` has infinite order, is not conjugate to its
  inverse, and `cᵢ`, `i ≠ j`, is conjugate neither to `cⱼ` nor to `cⱼ⁻¹` (`c_zpow_eq_one_iff`, `c_isConj_inv_false`, `eq_of_isConj_c`).
* **The `uᵢ` are distinct**, `eq_of_mem_zpowers`: if `cᵢ` and `γcⱼγ⁻¹` are in one cyclic group `⟨q⟩`, then `i = j`, they are equal, and `⟨q⟩ = ⟨cᵢ⟩`. The step
  from the lines of `ρ_L` to such a `q` is not here. It asks `ρ_L` faithful and the `ρ_L(cᵢ)` parabolic, not `ρ_L` discrete: elements that fix one light-like
  vector commute, and in a free group elements that commute are in one cyclic group. It is
  `GX.CuspOrbits.eq_and_mem_zpowers`.
* **Freeness**, `s ≥ 1`. `freeEquiv`: `Γ` is free on all its generators but `c_s`; `nonempty_equiv_freeGroup`: on `2g + s − 1` generators. So it is without
  torsion (`surfaceGroup_isMulTorsionFree`), and so is `ρ(Γ)` (`IsAdmissible.range_properties`, with the other hypotheses on the group for the surface `S_κ`).
* **The reflection** `reflect`, an involutive automorphism of `Γ` that sends each `cⱼ` to a conjugate of `cⱼ⁻¹`.
* **The sense**. `TurnsDirect A`, for `A` in `SO₀(1, 2)` that fixes the future light-like `u`: `det(u, Ax, x) > 0`. It is read on one `x` of `ℋ`
  (`turnsDirect_iff`), is invariant under conjugation, and holds for one and only one of `A`, `A⁻¹`, `A` parabolic (`turnsDirect_inv_iff`). The holonomy
  `btzHol 0 α` of `𝔼₀` is direct for `α > 0`.
* **The two copies**, `two_copies`: `ρ ↦ ρ ∘ r` is a bijection from the admissible `ρ` that are direct (each `ρ_L(cⱼ)` is) onto those that are opposite. It
  respects the classes under `Isom₀(𝕄)`, and for `s ≥ 1` no class meets both sets. For `s ≥ 1` and `ρ` admissible, direct or not, `ρ` and `ρ ∘ r` are
  not conjugate (`IsAdmissible.false_of_isConjRep_reflect`).
* **The manifolds**. The holonomy of a loop around a singular line is direct (`turnsDirect_of_isLoopAround`); a marking has a direct holonomy if and only if
  each `cⱼ` goes around its line in the positive direction (`Marking.isDirect_iff`); `Marking.reflect`; and a class of loops goes around one line only
  (`Marking.connectedComponentIn_eq`).

## The proof

For `g ≥ 1`, `a₁ ↦ x`, `b₁ ↦ y`, `cᵢ ↦ [x, y]⁻¹`, the rest to `1`, is a morphism onto the Heisenberg group over `ℤ`, where `[x, y]⁻¹` is central and is no
proper power. For `g = 0`, `s ≥ 3`, `cᵢ ↦ 1`, `c_l ↦ −1`, the rest to `0`, is a morphism to `ℤ`, with `l` neither `i` nor `j`.

## Hypothesis checklist

| the text | here |
|---|---|
| `2g − 2 + s > 0` (l.1181) | ✓ `0 < 2 * (g : ℤ) - 2 + s` in § 2; needed (`c_eq_inv_zero_two`, `c_eq_one_zero_one`). ⚠ weakened: not used for the freeness and the two copies |
| `s > 0` (l.1181) | ✓ `0 < s`, for the freeness and for « no class meets both »; in § 2 it follows from the given `cⱼ` |
| admissible (l.1139–1146) | ✓ `GX.BTZAdm.IsAdmissible` |

## Instances

* `LevelTwo.isAdmissible_rep`: for `(g, s) = (0, 3)`, `c₁ ↦ (1 2; 0 1)`, `c₂ ↦ (1 0; −2 1)`, `c₃ ↦ (c₁c₂)⁻¹`, through `SL₂(ℤ) → SO₀(1, 2)`, is admissible and
  direct. Free by ping-pong on the upper half plane, discrete because it is of level 2 (`toSL_mem`). By hand: its image in `SO₀(1, 2)` is that of the whole
  level 2 subgroup, the image in `SL₂(ℤ)` being the matrices of level 2 with `a ≡ d ≡ 1` modulo 4; the quotient is the sphere with three cusps.
* `exists_two_copies`: this `ρ` and `ρ ∘ r`, one in each copy.

## SCOPE (disclosed)

* (a) That an admissible `ρ` is direct or opposite, so that there are two copies and no more, is not proved here: for `s ≥ 1` and
  `2g − 2 + s > 0` it is `GX.CuspCover.same_direction`, which is not algebra in `Γ`.
* (b) For `s = 0`, no torsion is not proved, and nothing here tells the two orientations apart: `IsDirect` is void.
* (c) No instance of a `Marking` with `2g − 2 + s > 0` is given here: it is `GX.SurjConstruct.exists_level_two`, for
  `LevelTwo.rep`, and `GX.SurjConstruct.exists_of_isAdmissible` for each admissible `ρ`, `s ≥ 1`.
* (d) The two copies are sets of classes; no topology is put on them, and Teichmüller space is not defined.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Function
open scoped commutatorElement

namespace BTZAdm

variable {g s : ℕ}

/-! ## § 1 Morphisms from the marked surface group -/

namespace SurfaceGroup

/-- A morphism from `Γ`, given by the images of the generators. -/
def lift {G : Type*} [Group G] (f : SurfGen g s → G)
    (h : (List.ofFn fun i : Fin g => ⁅f (.a i), f (.b i)⁆).prod * (List.ofFn fun j : Fin s => f (.c j)).prod = 1) :
    SurfaceGroup g s →* G :=
  PresentedGroup.toGroup (f := f) (by rintro r rfl; rw [lift_surfaceRel]; exact h)

section Lift

variable {G : Type*} [Group G] {f : SurfGen g s → G}
  {h : (List.ofFn fun i : Fin g => ⁅f (.a i), f (.b i)⁆).prod * (List.ofFn fun j : Fin s => f (.c j)).prod = 1}

@[simp] theorem lift_a (i : Fin g) : lift f h (SurfaceGroup.a i) = f (.a i) := PresentedGroup.toGroup.of _
@[simp] theorem lift_b (i : Fin g) : lift f h (SurfaceGroup.b i) = f (.b i) := PresentedGroup.toGroup.of _
@[simp] theorem lift_c (j : Fin s) : lift f h (SurfaceGroup.c j) = f (.c j) := PresentedGroup.toGroup.of _

/-- Two morphisms from `Γ` are equal if they agree on the generators. -/
theorem hom_ext {φ ψ : SurfaceGroup g s →* G} (ha : ∀ i, φ (SurfaceGroup.a i) = ψ (SurfaceGroup.a i))
    (hb : ∀ i, φ (SurfaceGroup.b i) = ψ (SurfaceGroup.b i)) (hc : ∀ j, φ (SurfaceGroup.c j) = ψ (SurfaceGroup.c j)) : φ = ψ :=
  PresentedGroup.ext fun t => by
    cases t with
    | a i => exact ha i
    | b i => exact hb i
    | c j => exact hc j

end Lift

/-- For two punctures `i ≠ l`, the morphism `Γ → ℤ` with `cᵢ ↦ 1`, `c_l ↦ −1`, all the other generators to `0`. -/
theorem exists_toInt {i l : Fin s} (hil : i ≠ l) : ∃ φ : SurfaceGroup g s →* Multiplicative ℤ,
    φ (SurfaceGroup.c i) = Multiplicative.ofAdd 1 ∧ ∀ j, j ≠ i → j ≠ l → φ (SurfaceGroup.c j) = 1 := by
  let z : Multiplicative ℤ := Multiplicative.ofAdd 1
  let f : SurfGen g s → Multiplicative ℤ
    | .a _ => 1
    | .b _ => 1
    | .c j => (Pi.mulSingle i z : Fin s → _) j * (Pi.mulSingle l z⁻¹ : Fin s → _) j
  refine ⟨lift f ?_, ?_, fun j h1 h2 => ?_⟩
  · simp only [f, List.prod_ofFn, commutatorElement_self, Finset.prod_const_one, one_mul, Finset.prod_mul_distrib]
    rw [Finset.prod_pi_mulSingle', Finset.prod_pi_mulSingle']
    simp
  · rw [lift_c]; simp [f, z, hil]
  · rw [lift_c]; simp [f, h1, h2]

end SurfaceGroup

/-- **The Heisenberg group** over `ℤ`: the matrix `(1 p r; 0 1 q; 0 0 1)`. -/
@[ext] structure Heis where
  /-- the entry `(1, 2)` -/
  p : ℤ
  /-- the entry `(2, 3)` -/
  q : ℤ
  /-- the entry `(1, 3)` -/
  r : ℤ

namespace Heis

instance : Mul Heis := ⟨fun x y => ⟨x.p + y.p, x.q + y.q, x.r + y.r + x.p * y.q⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.p, -x.q, -x.r + x.p * x.q⟩⟩

@[simp] theorem mul_p (x y : Heis) : (x * y).p = x.p + y.p := rfl
@[simp] theorem mul_q (x y : Heis) : (x * y).q = x.q + y.q := rfl
@[simp] theorem mul_r (x y : Heis) : (x * y).r = x.r + y.r + x.p * y.q := rfl
@[simp] theorem one_p : (1 : Heis).p = 0 := rfl
@[simp] theorem one_q : (1 : Heis).q = 0 := rfl
@[simp] theorem one_r : (1 : Heis).r = 0 := rfl
@[simp] theorem inv_p (x : Heis) : (x⁻¹).p = -x.p := rfl
@[simp] theorem inv_q (x : Heis) : (x⁻¹).q = -x.q := rfl
@[simp] theorem inv_r (x : Heis) : (x⁻¹).r = -x.r + x.p * x.q := rfl

instance : Group Heis :=
  Group.ofLeftAxioms (fun x y z => by ext <;> simp <;> ring) (fun x => by ext <;> simp) (fun x => by ext <;> simp)

/-- The centre `r ↦ (1 0 r; 0 1 0; 0 0 1)`. -/
def zeta : Multiplicative ℤ →* Heis where
  toFun n := ⟨0, 0, n.toAdd⟩
  map_one' := rfl
  map_mul' m n := by ext <;> simp

theorem zeta_apply (n : Multiplicative ℤ) : zeta n = ⟨0, 0, n.toAdd⟩ := rfl

/-- `p` and `q` are additive. -/
def ab : Heis →* Multiplicative ℤ × Multiplicative ℤ where
  toFun x := (Multiplicative.ofAdd x.p, Multiplicative.ofAdd x.q)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The commutator of the two generators is the generator of the centre. -/
theorem commutator_eq : ⁅(⟨1, 0, 0⟩ : Heis), (⟨0, 1, 0⟩ : Heis)⁆ = zeta (Multiplicative.ofAdd 1) := by
  rw [commutatorElement_def, zeta_apply]; ext <;> simp

/-- An element of the centre is conjugate to itself only. -/
theorem eq_of_isConj_zeta {m n : Multiplicative ℤ} (h : IsConj (zeta m) (zeta n)) : m = n := by
  obtain ⟨x, hx⟩ := isConj_iff.1 h
  have := congrArg Heis.r hx
  simp only [zeta_apply, mul_p, mul_r, inv_q, inv_r] at this
  exact Multiplicative.toAdd.injective (by linarith)

/-- If `ζᵐ` is a `k`-th power, `k` divides `m`. -/
theorem dvd_of_zeta_eq_zpow {m k : ℤ} {x : Heis} (h : zeta (Multiplicative.ofAdd m) = x ^ k) : k ∣ m := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [zpow_zero] at h
    have := congrArg Heis.r h
    simp [zeta_apply] at this
    simp [this]
  · have h1 := congrArg ab h
    rw [map_zpow] at h1
    have hp := congrArg (fun y => Multiplicative.toAdd y.1) h1
    have hq := congrArg (fun y => Multiplicative.toAdd y.2) h1
    simp [ab, zeta_apply, hk] at hp hq
    have hx : x = zeta (Multiplicative.ofAdd x.r) := by rw [zeta_apply]; ext <;> simp [hp, hq]
    rw [hx, ← map_zpow] at h
    have h2 := congrArg Heis.r h
    simp only [zeta_apply, toAdd_ofAdd, toAdd_zpow, smul_eq_mul] at h2
    exact ⟨_, h2⟩

end Heis

namespace SurfaceGroup

/-- For `g ≥ 1` and a puncture `i`, the morphism of `Γ` onto the Heisenberg group with `a₁ ↦ x`, `b₁ ↦ y`, `cᵢ ↦ [x, y]⁻¹`, all the other generators
to `1`. -/
theorem exists_toHeis (hg : 0 < g) (i : Fin s) : ∃ φ : SurfaceGroup g s →* Heis,
    φ (SurfaceGroup.c i) = Heis.zeta (Multiplicative.ofAdd (-1)) ∧ ∀ j, j ≠ i → φ (SurfaceGroup.c j) = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.ne'
  let f : SurfGen (n + 1) s → Heis
    | .a k => if k = 0 then ⟨1, 0, 0⟩ else 1
    | .b k => if k = 0 then ⟨0, 1, 0⟩ else 1
    | .c j => Heis.zeta ((Pi.mulSingle i (Multiplicative.ofAdd (-1)) : Fin s → _) j)
  refine ⟨lift f ?_, ?_, fun j h1 => ?_⟩
  · have h1 : (List.ofFn fun j : Fin s => f (.c j)).prod = Heis.zeta (Multiplicative.ofAdd (-1)) := by
      have : (List.ofFn fun j : Fin s => f (.c j)) =
          (List.ofFn (Pi.mulSingle i (Multiplicative.ofAdd (-1)) : Fin s → Multiplicative ℤ)).map Heis.zeta := by
        rw [List.map_ofFn]; rfl
      rw [this, ← map_list_prod, List.prod_ofFn, Finset.prod_pi_mulSingle']
      simp
    rw [h1, List.ofFn_succ, List.prod_cons]
    simp only [f, if_true, Fin.succ_ne_zero, if_false, commutatorElement_self, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
    rw [Heis.commutator_eq, ← map_mul, ← map_one Heis.zeta]
    rfl
  · rw [lift_c]; simp [f]
  · rw [lift_c]; simp [f, h1]

/-! ## § 2 The peripheral elements -/

/-- A second puncture, and a third, when `g = 0`. -/
theorem exists_ne_ne (h : 0 < 2 * (g : ℤ) - 2 + s) (hg : g = 0) (i j : Fin s) : ∃ l, i ≠ l ∧ j ≠ l := by
  have hs : 2 < s := by subst hg; push_cast at h; omega
  have h1 : ({i, j} : Finset (Fin s)).card < Fintype.card (Fin s) :=
    (Finset.card_le_two).trans_lt (by simpa using hs)
  obtain ⟨l, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := ({i, j} : Finset (Fin s))) (t := Finset.univ) (by simpa using h1)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  exact ⟨l, Ne.symm hl.2.1, Ne.symm hl.2.2⟩

/-- **The roots of the powers of `cⱼ`**: for `2g − 2 + s > 0`, if `cⱼᵐ = xᵏ` then `k` divides `m`. -/
theorem dvd_of_c_zpow_eq_zpow (h : 0 < 2 * (g : ℤ) - 2 + s) (j : Fin s) {x : SurfaceGroup g s} {m k : ℤ}
    (hx : SurfaceGroup.c j ^ m = x ^ k) : k ∣ m := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · obtain ⟨l, hl, -⟩ := exists_ne_ne h hg j j
    obtain ⟨φ, h1, -⟩ := exists_toInt (g := g) hl
    have h2 := congrArg (fun y => Multiplicative.toAdd (φ y)) hx
    simp only [map_zpow, h1, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one] at h2
    exact ⟨_, h2⟩
  · obtain ⟨φ, h1, -⟩ := exists_toHeis hg j
    have h2 := congrArg φ hx
    rw [map_zpow, map_zpow, h1, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_neg_one] at h2
    exact (dvd_neg).1 (Heis.dvd_of_zeta_eq_zpow h2)

/-- **`cⱼ` is no proper power**: for `2g − 2 + s > 0`, if `cⱼ = xᵏ` then `k = ±1`. -/
theorem c_eq_zpow (h : 0 < 2 * (g : ℤ) - 2 + s) (j : Fin s) {x : SurfaceGroup g s} {k : ℤ}
    (hx : SurfaceGroup.c j = x ^ k) : k = 1 ∨ k = -1 :=
  Int.isUnit_iff.1 (isUnit_of_dvd_one (dvd_of_c_zpow_eq_zpow h j (m := 1) (by rw [zpow_one]; exact hx)))

/-- **The powers of the peripheral elements are conjugate only when they must**: for `2g − 2 + s > 0`, `cᵢᵐ` and `cⱼⁿ` are conjugate in `Γ` if and only
if `i = j` and `m = n`, or `m = n = 0`. -/
theorem isConj_c_zpow_iff (h : 0 < 2 * (g : ℤ) - 2 + s) {i j : Fin s} {m n : ℤ} :
    IsConj ((SurfaceGroup.c i : SurfaceGroup g s) ^ m) (SurfaceGroup.c j ^ n) ↔ (i = j ∧ m = n) ∨ (m = 0 ∧ n = 0) := by
  constructor
  swap
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact IsConj.refl _
    · simp
  intro hc
  -- the value of a morphism on the two
  have key : ∀ i j : Fin s, ∀ m n : ℤ, IsConj ((SurfaceGroup.c i : SurfaceGroup g s) ^ m) (SurfaceGroup.c j ^ n) →
      (i = j → m = n) ∧ (i ≠ j → m = 0) := by
    clear hc
    intro i j m n hc
    rcases Nat.eq_zero_or_pos g with hg | hg
    · obtain ⟨l, h1, h2⟩ := exists_ne_ne h hg i j
      obtain ⟨φ, h3, h4⟩ := exists_toInt (g := g) h1
      have h5 := isConj_iff_eq.1 (φ.map_isConj hc)
      rw [map_zpow, map_zpow, h3, ← ofAdd_zsmul] at h5
      constructor
      · rintro rfl
        rw [h3, ← ofAdd_zsmul] at h5
        simpa using h5
      · intro hij
        rw [h4 j hij.symm h2, one_zpow] at h5
        simpa using h5
    · obtain ⟨φ, h3, h4⟩ := exists_toHeis hg i
      have h5 := φ.map_isConj hc
      rw [map_zpow, map_zpow, h3, ← map_zpow Heis.zeta] at h5
      constructor
      · rintro rfl
        rw [h3, ← map_zpow Heis.zeta] at h5
        have := Heis.eq_of_isConj_zeta h5
        rw [← ofAdd_zsmul, ← ofAdd_zsmul] at this
        simpa using this
      · intro hij
        rw [h4 j hij.symm, one_zpow, ← map_one Heis.zeta] at h5
        have := Heis.eq_of_isConj_zeta h5
        rw [← ofAdd_zsmul] at this
        simpa using this
  by_cases hij : i = j
  · exact Or.inl ⟨hij, (key i j m n hc).1 hij⟩
  · exact Or.inr ⟨(key i j m n hc).2 hij, (key j i n m hc.symm).2 (Ne.symm hij)⟩

/-- **No powers of `cᵢ` and `cⱼ`, `i ≠ j`, are conjugate**, but the trivial ones. -/
theorem isConj_c_zpow (h : 0 < 2 * (g : ℤ) - 2 + s) {i j : Fin s} {m n : ℤ}
    (hc : IsConj ((SurfaceGroup.c i : SurfaceGroup g s) ^ m) (SurfaceGroup.c j ^ n)) (hij : i ≠ j) : m = 0 ∧ n = 0 :=
  ((isConj_c_zpow_iff h).1 hc).resolve_left fun h => hij h.1

/-- `cⱼ` has infinite order. -/
theorem c_zpow_eq_one_iff (h : 0 < 2 * (g : ℤ) - 2 + s) (j : Fin s) {m : ℤ} :
    (SurfaceGroup.c j : SurfaceGroup g s) ^ m = 1 ↔ m = 0 := by
  refine ⟨fun hm => ?_, by rintro rfl; exact zpow_zero _⟩
  have := (isConj_c_zpow_iff h (i := j) (j := j) (m := m) (n := 0)).1 (by rw [hm, zpow_zero])
  rcases this with h | h
  · exact h.2
  · exact h.1

theorem c_ne_one (h : 0 < 2 * (g : ℤ) - 2 + s) (j : Fin s) : (SurfaceGroup.c j : SurfaceGroup g s) ≠ 1 := fun h1 =>
  one_ne_zero ((c_zpow_eq_one_iff h j (m := 1)).1 (by rw [zpow_one, h1]))

/-- `cᵢ` is conjugate to `cⱼ` or to its inverse only for `i = j`. -/
theorem eq_of_isConj_c (h : 0 < 2 * (g : ℤ) - 2 + s) {i j : Fin s}
    (hc : IsConj (SurfaceGroup.c i : SurfaceGroup g s) (SurfaceGroup.c j) ∨ IsConj (SurfaceGroup.c i : SurfaceGroup g s) (SurfaceGroup.c j)⁻¹) :
    i = j := by
  by_contra hij
  rcases hc with hc | hc
  · exact one_ne_zero (isConj_c_zpow h (m := 1) (n := 1) (by simpa using hc) hij).1
  · exact one_ne_zero (isConj_c_zpow h (m := 1) (n := -1) (by simpa using hc) hij).1

/-- `cⱼ` is not conjugate to its inverse. -/
theorem c_isConj_inv_false (h : 0 < 2 * (g : ℤ) - 2 + s) (j : Fin s) :
    ¬IsConj (SurfaceGroup.c j : SurfaceGroup g s) (SurfaceGroup.c j)⁻¹ := fun hc => by
  have := (isConj_c_zpow_iff h (i := j) (j := j) (m := 1) (n := -1)).1 (by simpa using hc)
  omega

/-- **The form for a stabilizer**: let `cᵢ` and a conjugate of `cⱼ` be in one cyclic subgroup `⟨q⟩` of `Γ`. Then `i = j`, the two are equal, and
`⟨q⟩ = ⟨cᵢ⟩`. For `ρ` admissible, `ρ_L(q)` a generator of the stabilizer of the line fixed by `ρ_L(cᵢ)`: the fixed lines of `cᵢ` and `cⱼ`, `i ≠ j`, are not
in one orbit. -/
theorem eq_of_mem_zpowers (h : 0 < 2 * (g : ℤ) - 2 + s) {i j : Fin s} {q γ : SurfaceGroup g s}
    (hi : SurfaceGroup.c i ∈ Subgroup.zpowers q) (hj : γ * SurfaceGroup.c j * γ⁻¹ ∈ Subgroup.zpowers q) :
    i = j ∧ γ * SurfaceGroup.c j * γ⁻¹ = SurfaceGroup.c i ∧ Subgroup.zpowers q = Subgroup.zpowers (SurfaceGroup.c i) := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hi
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hj
  have hm1 := c_eq_zpow h i hm.symm
  have hn1 : n = 1 ∨ n = -1 := c_eq_zpow h j (x := γ⁻¹ * q * γ) (k := n) (by
    have h1 : (γ⁻¹ * q * γ) ^ n = γ⁻¹ * q ^ n * γ := by
      have := conj_zpow (i := n) (a := γ⁻¹) (b := q); rwa [inv_inv] at this
    rw [h1, hn]; group)
  have hc : IsConj ((SurfaceGroup.c i : SurfaceGroup g s) ^ n) (SurfaceGroup.c j ^ m) := by
    rw [← hm, ← zpow_mul, mul_comm m n, zpow_mul, hn, conj_zpow]
    exact (isConj_iff.2 ⟨γ, rfl⟩ : IsConj (SurfaceGroup.c j ^ m) _).symm
  obtain ⟨hij, hnm⟩ := ((isConj_c_zpow_iff h).1 hc).resolve_right fun h0 => by omega
  refine ⟨hij, by rw [← hn, ← hm, hnm], ?_⟩
  rcases hm1 with h1 | h1
  · rw [← hm, h1, zpow_one]
  · rw [← hm, h1, zpow_neg_one, Subgroup.zpowers_inv]

/-! ## § 3 With a puncture, `Γ` is free -/

/-- The images of the generators in the free group on all of them but `c_s`. -/
def freeGen (g s : ℕ) : SurfGen g (s + 1) → FreeGroup (SurfGen g s)
  | .a i => FreeGroup.of (.a i)
  | .b i => FreeGroup.of (.b i)
  | .c j => Fin.lastCases (surfaceRel g s)⁻¹ (fun j => FreeGroup.of (.c j)) j

/-- The morphism from `Γ` to the free group on all the generators but `c_s`. -/
def toFree (g s : ℕ) : SurfaceGroup g (s + 1) →* FreeGroup (SurfGen g s) :=
  lift (freeGen g s) (by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, ← mul_assoc]
    simp only [freeGen, Fin.lastCases_castSucc, Fin.lastCases_last, List.prod_singleton]
    exact mul_inv_cancel (surfaceRel g s))

theorem toFree_a (i : Fin g) : toFree g s (SurfaceGroup.a i) = FreeGroup.of (.a i) := lift_a (f := freeGen g s) i
theorem toFree_b (i : Fin g) : toFree g s (SurfaceGroup.b i) = FreeGroup.of (.b i) := lift_b (f := freeGen g s) i
theorem toFree_c (j : Fin s) : toFree g s (SurfaceGroup.c j.castSucc) = FreeGroup.of (.c j) :=
  (lift_c (f := freeGen g s) _).trans (by simp [freeGen])
theorem toFree_c_last : toFree g s (SurfaceGroup.c (Fin.last s)) = (surfaceRel g s)⁻¹ :=
  (lift_c (f := freeGen g s) _).trans (by simp [freeGen])

/-- The generators but `c_s`, in `Γ`. -/
def ofFreeGen (g s : ℕ) : SurfGen g s → SurfaceGroup g (s + 1)
  | .a i => SurfaceGroup.a i
  | .b i => SurfaceGroup.b i
  | .c j => SurfaceGroup.c j.castSucc

/-- **For `s ≥ 1` the marked surface group is free** on all the generators but `c_s`. -/
def freeEquiv (g s : ℕ) : SurfaceGroup g (s + 1) ≃* FreeGroup (SurfGen g s) :=
  MonoidHom.toMulEquiv (toFree g s) (FreeGroup.lift (ofFreeGen g s))
    (hom_ext (fun i => by simp [toFree_a, ofFreeGen]) (fun i => by simp [toFree_b, ofFreeGen]) (fun j => by
      induction j using Fin.lastCases with
      | cast j => simp [toFree_c, ofFreeGen]
      | last =>
        have h := SurfaceGroup.rel g (s + 1)
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, ← mul_assoc, List.prod_singleton] at h
        rw [MonoidHom.comp_apply, MonoidHom.id_apply, toFree_c_last, map_inv, lift_surfaceRel]
        exact (eq_inv_of_mul_eq_one_right h).symm))
    (FreeGroup.ext_hom _ _ fun t => by cases t <;> simp [ofFreeGen, toFree_a, toFree_b, toFree_c])

@[simp] theorem freeEquiv_a (i : Fin g) : freeEquiv g s (SurfaceGroup.a i) = FreeGroup.of (.a i) := toFree_a i
@[simp] theorem freeEquiv_b (i : Fin g) : freeEquiv g s (SurfaceGroup.b i) = FreeGroup.of (.b i) := toFree_b i
@[simp] theorem freeEquiv_c (j : Fin s) : freeEquiv g s (SurfaceGroup.c j.castSucc) = FreeGroup.of (.c j) := toFree_c j
/-- `c_s = (∏[aᵢ, bᵢ] c₁ ⋯ c_{s−1})⁻¹`. -/
theorem freeEquiv_c_last : freeEquiv g s (SurfaceGroup.c (Fin.last s)) = (surfaceRel g s)⁻¹ := toFree_c_last

end SurfaceGroup

/-- There are `2g + s` generators. -/
def SurfGen.equivFin (g s : ℕ) : SurfGen g s ≃ Fin (2 * g + s) :=
  (show SurfGen g s ≃ (Fin g ⊕ Fin g) ⊕ Fin s from
    { toFun := fun | .a i => .inl (.inl i) | .b i => .inl (.inr i) | .c j => .inr j
      invFun := fun | .inl (.inl i) => .a i | .inl (.inr i) => .b i | .inr j => .c j
      left_inv := fun t => by cases t <;> rfl
      right_inv := fun t => by rcases t with (t | t) | t <;> rfl }).trans
  (((Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr (by ring)))

namespace SurfaceGroup

/-- **For `s ≥ 1`, `Γ` is free on `2g + s − 1` generators.** -/
theorem nonempty_equiv_freeGroup (hs : 0 < s) : Nonempty (SurfaceGroup g s ≃* FreeGroup (Fin (2 * g + s - 1))) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hs.ne'
  exact ⟨(freeEquiv g s).trans (FreeGroup.freeGroupCongr (SurfGen.equivFin g s))⟩

end SurfaceGroup

/-- **For `s ≥ 1`, `Γ` is without torsion**: `xⁿ = yⁿ`, `n ≠ 0`, gives `x = y`. -/
theorem surfaceGroup_isMulTorsionFree {g s : ℕ} (hs : 0 < s) : IsMulTorsionFree (SurfaceGroup g s) := by
  obtain ⟨e⟩ := SurfaceGroup.nonempty_equiv_freeGroup (g := g) hs
  refine ⟨fun n hn x y h => e.injective (pow_left_injective hn ?_)⟩
  simpa using congrArg e h

/-- For `s ≥ 1`, an element of finite order of `Γ` is trivial. -/
theorem SurfaceGroup.eq_one_of_isOfFinOrder (hs : 0 < s) {x : SurfaceGroup g s} (hx : IsOfFinOrder x) : x = 1 := by
  haveI := surfaceGroup_isMulTorsionFree (g := g) hs
  exact (isOfFinOrder_iff_eq_one x).1 hx

/-- For `s ≥ 1`, the image of `Γ` by an injective morphism is without torsion; so `ρ(Γ)` and `ρ_L(Γ)` for `ρ` admissible. -/
theorem isTorsionFreeSubgroup_range (hs : 0 < s) {G : Type*} [Group G] {ρ : SurfaceGroup g s →* G} (hρ : Injective ρ) :
    Causal.Flat.IsTorsionFreeSubgroup ρ.range := by
  rintro _ ⟨x, rfl⟩ hx
  rw [SurfaceGroup.eq_one_of_isOfFinOrder hs ((hρ.isOfFinOrder_iff).1 hx), map_one]

/-! ## § 4 The reflection of `Γ` -/

section PartialProd

variable {G : Type*} [Group G]

/-- The partial product `x₀ x₁ ⋯ x_{k-1}`. -/
def partialProd {n : ℕ} (x : Fin n → G) (k : ℕ) : G := ((List.ofFn x).take k).prod

theorem partialProd_zero {n : ℕ} (x : Fin n → G) : partialProd x 0 = 1 := by simp [partialProd]

theorem partialProd_succ {n : ℕ} (x : Fin n → G) (j : Fin n) : partialProd x (j + 1) = partialProd x j * x j := by
  unfold partialProd
  rw [List.prod_take_succ _ _ (by simp)]
  simp

theorem partialProd_n {n : ℕ} (x : Fin n → G) : partialProd x n = (List.ofFn x).prod := by
  unfold partialProd; rw [List.take_of_length_le (by simp)]

/-- A sequence whose steps are `y` is that of the partial products of `y`. -/
theorem partialProd_unique {n : ℕ} (y : Fin n → G) (Q : ℕ → G) (h0 : Q 0 = 1) (h : ∀ j : Fin n, Q (j + 1) = Q j * y j) :
    ∀ k ≤ n, partialProd y k = Q k := by
  intro k
  induction k with
  | zero => intro _; rw [partialProd_zero, h0]
  | succ k ih => intro hk; have := partialProd_succ y ⟨k, hk⟩; have h' := h ⟨k, hk⟩; simp only at this h'; rw [this, h', ih (by omega)]

/-- The reflected family: `P_j x_j⁻¹ P_j⁻¹`. -/
def reflectFam {n : ℕ} (x : Fin n → G) (j : Fin n) : G := partialProd x j * (x j)⁻¹ * (partialProd x j)⁻¹

theorem partialProd_reflectFam {n : ℕ} (x : Fin n → G) : ∀ k ≤ n, partialProd (reflectFam x) k = (partialProd x k)⁻¹ :=
  partialProd_unique _ (fun k => (partialProd x k)⁻¹) (by simp [partialProd_zero]) fun j => by simp only [reflectFam, partialProd_succ]; group

theorem map_partialProd {H : Type*} [Group H] (f : G →* H) {n : ℕ} (x : Fin n → G) (k : ℕ) : f (partialProd x k) = partialProd (fun j => f (x j)) k := by
  simp [partialProd, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]

end PartialProd

variable {g s : ℕ}

/-- The commutator `[aᵢ, bᵢ]`. -/
def relComm (i : Fin g) : SurfaceGroup g s := ⁅(SurfaceGroup.a i : SurfaceGroup g s), (SurfaceGroup.b i : SurfaceGroup g s)⁆

/-- The family of the `cⱼ`. -/
def perGen (j : Fin s) : SurfaceGroup g s := SurfaceGroup.c j

/-- The images of the generators by the reflection. -/
def reflectGen : SurfGen g s → SurfaceGroup g s
  | .a i => partialProd relComm i * SurfaceGroup.b i * (partialProd relComm i)⁻¹
  | .b i => partialProd relComm i * SurfaceGroup.a i * (partialProd relComm i)⁻¹
  | .c j => reflectFam perGen j

/-- **The reflection of the marked surface group**: `r(cⱼ) = Pⱼ cⱼ⁻¹ Pⱼ⁻¹`, `Pⱼ = c₁⋯c_{j−1}`; `r(aᵢ) = Qᵢ bᵢ Qᵢ⁻¹`, `r(bᵢ) = Qᵢ aᵢ Qᵢ⁻¹`,
`Qᵢ = ∏_{k<i}[a_k, b_k]`. -/
def reflect : SurfaceGroup g s →* SurfaceGroup g s :=
  PresentedGroup.toGroup (f := reflectGen) (by
    intro r hr
    obtain rfl := Set.mem_singleton_iff.1 hr
    have h1 : ∀ i : Fin g, ⁅(reflectGen (.a i) : SurfaceGroup g s), (reflectGen (.b i) : SurfaceGroup g s)⁆ = reflectFam relComm i := by
      intro i; simp only [reflectGen, reflectFam, relComm, commutatorElement_def]; group
    simp only [surfaceRel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement, FreeGroup.lift_apply_of, h1]
    have h2 : (List.ofFn fun j : Fin s => reflectGen (g := g) (.c j)).prod = (partialProd perGen s)⁻¹ := by
      rw [← partialProd_reflectFam perGen s le_rfl, partialProd_n]; rfl
    have h3 : (List.ofFn fun i : Fin g => reflectFam (relComm (s := s)) i).prod = (partialProd relComm g)⁻¹ := by
      rw [← partialProd_reflectFam relComm g le_rfl, partialProd_n]
    rw [h2, h3, ← mul_inv_rev, inv_eq_one, partialProd_n, partialProd_n]
    exact mul_eq_one_comm.1 (SurfaceGroup.rel g s))

theorem reflect_a (i : Fin g) : reflect (s := s) (SurfaceGroup.a i) = partialProd relComm i * SurfaceGroup.b i * (partialProd relComm i)⁻¹ := PresentedGroup.toGroup.of _

theorem reflect_b (i : Fin g) : reflect (s := s) (SurfaceGroup.b i) = partialProd relComm i * SurfaceGroup.a i * (partialProd relComm i)⁻¹ := PresentedGroup.toGroup.of _

theorem reflect_c (j : Fin s) : reflect (g := g) (SurfaceGroup.c j) = partialProd perGen j * (SurfaceGroup.c j)⁻¹ * (partialProd perGen j)⁻¹ := PresentedGroup.toGroup.of _

/-- The reflection is an involution. -/
theorem reflect_reflect (x : SurfaceGroup g s) : reflect (reflect x) = x := by
  have hP : ∀ i : Fin g, reflect (s := s) (partialProd relComm i) = (partialProd relComm i)⁻¹ := fun i => by
    rw [map_partialProd, ← partialProd_reflectFam relComm i i.2.le]
    congr 1; funext k
    simp only [relComm, reflectFam, commutatorElement_def, map_mul, map_inv, reflect_a, reflect_b]; group
  have hQ : ∀ i : Fin s, reflect (g := g) (partialProd perGen i) = (partialProd perGen i)⁻¹ := fun i => by
    rw [map_partialProd, ← partialProd_reflectFam perGen i i.2.le]
    congr 1; funext k; exact reflect_c k
  have : (reflect.comp reflect : SurfaceGroup g s →* _) = MonoidHom.id _ := by
    refine PresentedGroup.ext fun t => ?_
    cases t with
    | a i => show reflect (reflect (SurfaceGroup.a i)) = SurfaceGroup.a i; rw [reflect_a, map_mul, map_mul, map_inv, hP, reflect_b]; group
    | b i => show reflect (reflect (SurfaceGroup.b i)) = SurfaceGroup.b i; rw [reflect_b, map_mul, map_mul, map_inv, hP, reflect_a]; group
    | c i => show reflect (reflect (SurfaceGroup.c i)) = SurfaceGroup.c i; rw [reflect_c, map_mul, map_mul, map_inv, map_inv, hQ, reflect_c]; group
  exact DFunLike.congr_fun this x

theorem reflect_injective : Injective (reflect : SurfaceGroup g s →* SurfaceGroup g s) :=
  (show LeftInverse reflect reflect from reflect_reflect).injective

/-- The reflection, as an automorphism. -/
def reflectEquiv (g s : ℕ) : SurfaceGroup g s ≃* SurfaceGroup g s where
  toFun := reflect
  invFun := reflect
  left_inv := reflect_reflect
  right_inv := reflect_reflect
  map_mul' := map_mul _

@[simp] theorem reflectEquiv_apply (x : SurfaceGroup g s) : reflectEquiv g s x = reflect x := rfl

/-- The reflection sends `cⱼ` to a conjugate of its inverse. -/
theorem isConj_reflect_c (j : Fin s) : IsConj (SurfaceGroup.c j : SurfaceGroup g s)⁻¹ (reflect (SurfaceGroup.c j)) :=
  isConj_iff.2 ⟨_, (reflect_c j).symm⟩

/-! ## § 5 The sense in which a parabolic element turns -/

section Sense

open Causal.Flat

variable {A X : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2} {u : Causal.Minkowski 2}

/-- `A` **turns in the direct sense** around the future light-like vector `u` that it fixes: `det(u, A x, x) > 0` for all `x` off the plane `u^⊥`, so for all `x`
of `ℋ`. The sign is that of the holonomy of `𝔼₀` around its line (`turnsDirect_btzHol`). -/
def TurnsDirect (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) : Prop :=
  ∃ u : Causal.Minkowski 2, u ≠ 0 ∧ IsFutureCausal u ∧ Causal.Flat.minkQ u = 0 ∧ A u = u ∧ ∀ x, minkB x u ≠ 0 → 0 < vol3 u (A x) x

/-- `det(u, A x, x) = k⟨x, u⟩²`, `k ≠ 0`, for `A ≠ 1` that fixes the light-like `u`. -/
theorem exists_vol3_eq (hA : A ∈ lorentz 2) (hA1 : A ≠ 1) (hu0 : u ≠ 0) (hq : Causal.Flat.minkQ u = 0) (hAu : A u = u) :
    ∃ k : ℝ, k ≠ 0 ∧ ∀ x, vol3 u (A x) x = k * minkB x u ^ 2 := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have N := F.isNullRot2_of_fix hA hAu
  set a := -minkB (A e) w
  have ha0 : a ≠ 0 := fun h0 => hA1 (by rw [h0] at N; exact N.eq_one F)
  have hv : vol3 u e w ≠ 0 := by
    have h1 := (basis3.isUnit_det F.basis).ne_zero
    have h2 : (F.basis : Fin 3 → Causal.Minkowski 2) = ![u, e, w] := funext F.basis_apply
    rwa [h2, ← vol3_eq_det] at h1
  refine ⟨a * vol3 u e w, mul_ne_zero ha0 hv, fun x => ?_⟩
  have h1 := F.expand x
  set α := -minkB x w
  set β := minkB x e
  set γ := -minkB x u with hγ
  have hAx : A x = (β + γ * a) • e + γ • w + (α + β * a + γ * (a ^ 2 / 2)) • u := by
    conv_lhs => rw [h1]
    rw [map_add, map_add, map_smul, map_smul, map_smul, N.hu, N.he, N.hw]; module
  have hx : x = β • e + γ • w + α • u := by rw [h1]; abel
  rw [hAx]
  conv_lhs => rw [hx]
  rw [vol3_add_smul, vol3_lin, show minkB x u = -γ by rw [hγ, neg_neg]]; ring

/-- The sense is read on one vector, and with any future vector of the fixed line. -/
theorem turnsDirect_iff (hA : A ∈ lorentz 2) (hP : IsParabolic A) (hu0 : u ≠ 0) (hu : IsFutureCausal u) (hAu : A u = u)
    {x : Causal.Minkowski 2} (hx : minkB x u ≠ 0) : TurnsDirect A ↔ 0 < vol3 u (A x) x := by
  obtain ⟨v, hv0, hvq, hline⟩ := exists_fixedLine_of_isParabolic hA hP
  have hA1 := (exists_fixed_null_of_isParabolic hA hP).1
  have hq : Causal.Flat.minkQ u = 0 := by
    obtain ⟨t, rfl⟩ := (hline u).1 hAu
    rw [Causal.Flat.minkQ_smul, hvq, mul_zero]
  constructor
  · rintro ⟨u', hu'0, hu', -, hAu', h⟩
    obtain ⟨t, ht⟩ := (hline u).1 hAu
    obtain ⟨t', ht'⟩ := (hline u').1 hAu'
    have ht0 : t ≠ 0 := by rintro rfl; exact hu0 (by rw [ht, zero_smul])
    have ht'0 : t' ≠ 0 := by rintro rfl; exact hu'0 (by rw [ht', zero_smul])
    have h1 : u' = (t' / t) • u := by rw [ht, ht', smul_smul, div_mul_cancel₀ _ ht0]
    have hr0 : t' / t ≠ 0 := div_ne_zero ht'0 ht0
    have hr : 0 < t' / t := by
      refine lt_of_le_of_ne ?_ hr0.symm
      have h2 : 0 < u.1 := lt_of_le_of_ne hu.1 fun h0 => hu0 (eq_zero_of_fst_eq_zero h0.symm hq.le)
      have h3 : 0 ≤ (t' / t) * u.1 := by have := hu'.1; rwa [h1] at this
      exact nonneg_of_mul_nonneg_left h3 h2
    have h4 := h x (by rw [h1, minkB_smul_right]; exact mul_ne_zero hr0 hx)
    rw [h1, vol3_smul_left] at h4
    exact pos_of_mul_pos_right h4 hr.le
  · intro h
    obtain ⟨k, -, hk⟩ := exists_vol3_eq hA hA1 hu0 hq hAu
    refine ⟨u, hu0, hu, hq, hAu, fun y hy => ?_⟩
    rw [hk] at h ⊢
    exact mul_pos (pos_of_mul_pos_left h (sq_nonneg _)) (by positivity)

/-- The sense is invariant under conjugation in `SO₀(1, 2)`. -/
theorem TurnsDirect.conj (h : TurnsDirect A) (hX : X ∈ lorentz 2) : TurnsDirect (X * A * X⁻¹) := by
  obtain ⟨u, hu0, hu, hq, hAu, h⟩ := h
  have hi : ∀ y, X⁻¹ (X y) = y := X.symm_apply_apply
  refine ⟨X u, fun h0 => hu0 (X.map_eq_zero_iff.1 h0), hX.2.1 _ hu, by rw [lorentz.minkQ_apply hX, hq], ?_, fun x hx => ?_⟩
  · show X (A (X⁻¹ (X u))) = X u
    rw [hi, hAu]
  · obtain ⟨y, rfl⟩ := X.surjective x
    rw [lorentz.minkB_apply hX] at hx
    show 0 < vol3 (X u) (X (A (X⁻¹ (X y)))) (X y)
    rw [hi]
    exact (vol3_lorentz ⟨X, hX⟩ u (A y) y).symm ▸ h y hx

theorem turnsDirect_conj_iff (hX : X ∈ lorentz 2) : TurnsDirect (X * A * X⁻¹) ↔ TurnsDirect A := by
  refine ⟨fun h => ?_, fun h => h.conj hX⟩
  have := h.conj ((lorentz 2).inv_mem hX)
  rwa [show X⁻¹ * (X * A * X⁻¹) * X⁻¹⁻¹ = A by group] at this

/-- **One sense or the other**: a parabolic `A` turns in the direct sense, or its inverse does, not both. -/
theorem turnsDirect_inv_iff (hA : A ∈ lorentz 2) (hP : IsParabolic A) : TurnsDirect A⁻¹ ↔ ¬TurnsDirect A := by
  obtain ⟨hA1, v, hv0, hvq, hAv⟩ := exists_fixed_null_of_isParabolic hA hP
  obtain ⟨u, hu0, hu, hq, huv⟩ := exists_future_null_rep hv0 hvq
  have hAu : A u = u := by rcases huv with rfl | rfl <;> simp [hAv]
  have hi : ∀ y, A⁻¹ (A y) = y := A.symm_apply_apply
  have hAu' : A⁻¹ u = u := by conv_lhs => rw [← hAu]; exact hi u
  have hA' := (lorentz 2).inv_mem hA
  have hA1' : A⁻¹ ≠ 1 := inv_ne_one.2 hA1
  obtain ⟨k, hk0, hk⟩ := exists_vol3_eq hA hA1 hu0 hq hAu
  obtain ⟨k', -, hk'⟩ := exists_vol3_eq hA' hA1' hu0 hq hAu'
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have hw : minkB w u ≠ 0 := by rw [F.wu]; norm_num
  have hAw : minkB (A w) u = minkB w u := by
    conv_lhs => rw [← hAu]
    exact lorentz.minkB_apply hA w u
  have hkk : k' = -k := by
    have h1 := hk' (A w)
    have h2 := hk w
    rw [hi, hAw, F.wu] at h1
    rw [F.wu] at h2
    have h3 : vol3 u w (A w) = -vol3 u (A w) w := by rw [vol3_eq, vol3_eq]; ring
    linarith
  have hsign : ∀ {B : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2} {l : ℝ}, B ∈ lorentz 2 → IsParabolic B → B u = u →
      (∀ x, vol3 u (B x) x = l * minkB x u ^ 2) → (TurnsDirect B ↔ 0 < l) := by
    intro B l hB hPB hBu hl
    rw [turnsDirect_iff hB hPB hu0 hu hBu hw, hl, F.wu]; norm_num
  have hP' : IsParabolic A⁻¹ := by
    have h1 := IsParabolic.zpow_linOf (g := acdnLorentzToIsom ⟨A, hA⟩) (n := -1) hP (by norm_num)
    rwa [zpow_neg_one, linOf_inv] at h1
  rw [hsign hA' hP' hAu' hk', hsign hA hP hAu hk, hkk]
  constructor
  · intro h1 h2; linarith
  · intro h1
    have := lt_of_le_of_ne (not_lt.1 h1) hk0
    linarith

/-- A parabolic element of `SO₀(1, 2)` is not conjugate to its inverse in `SO₀(1, 2)`. -/
theorem conj_ne_inv (hA : A ∈ lorentz 2) (h : IsParabolic A) (hX : X ∈ lorentz 2) : X * A * X⁻¹ ≠ A⁻¹ := fun hc => by
  have h1 := turnsDirect_inv_iff hA h
  rw [← hc, turnsDirect_conj_iff hX] at h1
  exact iff_not_self h1

/-- The holonomy `btzHol 0 α` of the model turns in the direct sense if and only if `α > 0`. -/
theorem turnsDirect_btzHol {α : ℝ} (hα : α ≠ 0) : TurnsDirect (linOf (btzHol 0 α)) ↔ 0 < α := by
  have h1 := btzHol_isParabolic 0 hα
  rw [← linOf_eq_linearPart] at h1
  obtain ⟨h2, h3, h4⟩ := linearPart_btzHol_nullU 0 α
  rw [← linOf_eq_linearPart] at h2
  have hx : minkB (nullToMink (0, 1, 0)) (nullToMink nullU) = -(1 / 2) := by rw [minkB_coords]; simp [nullU, nullToMink_apply]; try norm_num
  rw [turnsDirect_iff (linOf_mem _) h1 h4 ⟨by rw [fst_nullToMink]; simp [nullU], h3.le⟩ h2 (x := nullToMink (0, 1, 0)) (by rw [hx]; norm_num),
    linOf_eq_linearPart, linearPart_btzHol_apply, vol3_eq]
  simp only [nullToMink_apply, parab_apply, nullU]
  simp
  constructor <;> intro h <;> nlinarith

end Sense

/-! ## § 6 The two copies of the admissible representations -/

section Copies

open Causal.Flat

variable {ρ ρ' : SurfaceGroup g s →* isom 2}

/-- `ρ` is **direct**: each `ρ_L(cⱼ)` turns in the direct sense. -/
def IsDirect (ρ : SurfaceGroup g s →* isom 2) : Prop := ∀ j : Fin s, TurnsDirect (linOf (ρ (SurfaceGroup.c j)))

/-- `ρ` is **opposite**: each `ρ_L(cⱼ)⁻¹` turns in the direct sense. -/
def IsOpposite (ρ : SurfaceGroup g s →* isom 2) : Prop := ∀ j : Fin s, TurnsDirect (linOf (ρ (SurfaceGroup.c j)))⁻¹

/-- `ρ'` and `ρ` are one class: conjugate under `Isom₀(𝕄)`. -/
def IsConjRep (ρ ρ' : SurfaceGroup g s →* isom 2) : Prop := ∃ k : isom 2, ∀ γ, ρ' γ = k * ρ γ * k⁻¹

/-- The holonomy of `r(cⱼ)`. -/
theorem linOf_reflect_c (ρ : SurfaceGroup g s →* isom 2) (j : Fin s) : ∃ X ∈ lorentz 2,
    linOf (ρ (reflect (SurfaceGroup.c j))) = X * (linOf (ρ (SurfaceGroup.c j)))⁻¹ * X⁻¹ :=
  ⟨linOf (ρ (partialProd perGen j)), linOf_mem _, by rw [reflect_c, map_mul, map_mul, map_inv, map_inv, linOf_mul, linOf_mul, linOf_inv, linOf_inv]⟩

theorem IsAdmissible.reflect (h : IsAdmissible ρ) : IsAdmissible (ρ.comp BTZAdm.reflect) := by
  have hc : ∀ j : Fin s, ρ (BTZAdm.reflect (SurfaceGroup.c j)) = ρ (partialProd perGen j) * (ρ (SurfaceGroup.c j))⁻¹ * (ρ (partialProd perGen j))⁻¹ := fun j => by
    rw [reflect_c, map_mul, map_mul, map_inv, map_inv]
  have hinv : ∀ j : Fin s, IsParabolic (linOf (ρ (SurfaceGroup.c j))⁻¹) ∧ IsTangentTranslation (ρ (SurfaceGroup.c j))⁻¹ := fun j =>
    HolonomyPrinted.parabolic_tangent_inv (h.parabolic j) (h.tangent j)
  refine ⟨h.faithful.comp reflect_injective, ?_, fun j => ?_, fun j => ?_⟩
  · have : ((linearPart.comp (ρ.comp BTZAdm.reflect)).range : Set (lorentz 2)) = (linearPart.comp ρ).range := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact ⟨BTZAdm.reflect y, rfl⟩
      · rintro ⟨y, rfl⟩; exact ⟨BTZAdm.reflect y, by show linearPart (ρ (BTZAdm.reflect (BTZAdm.reflect y))) = _; rw [reflect_reflect]; rfl⟩
    rw [SetLike.coe_injective this]; exact h.discrete
  · show IsParabolic (linOf (ρ (BTZAdm.reflect (SurfaceGroup.c j))))
    rw [hc, linOf_mul, linOf_mul, linOf_inv (ρ (partialProd perGen j))]
    exact (hinv j).1.conj (linOf_mem _)
  · show IsTangentTranslation (ρ (BTZAdm.reflect (SurfaceGroup.c j)))
    rw [hc, isTangentTranslation_conj]; exact (hinv j).2

/-- **The group of an admissible holonomy**, `s ≥ 1`: `γ ↦ L(γ)` is injective on it, with a discrete image, and it is without torsion. These are the
hypotheses on the group for a surface `{κx + f(x)}` to be acted on freely and properly. -/
theorem IsAdmissible.range_properties (h : IsAdmissible ρ) (hs : 0 < s) : (∀ γ ∈ ρ.range, linearPart γ = 1 → γ = 1) ∧
    DiscreteTopology (ρ.range.map linearPart) ∧ IsTorsionFreeSubgroup ρ.range := by
  refine ⟨?_, ?_, isTorsionFreeSubgroup_range hs (Injective.of_comp (f := linearPart) h.faithful)⟩
  · rintro _ ⟨x, rfl⟩ hx
    have : x = 1 := h.faithful (hx.trans (map_one _).symm)
    rw [this, map_one]
  · rw [MonoidHom.map_range]; exact h.discrete

theorem comp_reflect_reflect (ρ : SurfaceGroup g s →* isom 2) : (ρ.comp reflect).comp reflect = ρ := MonoidHom.ext fun x => congrArg ρ (reflect_reflect x)

theorem isDirect_comp_reflect_iff : IsDirect (ρ.comp reflect) ↔ IsOpposite ρ := forall_congr' fun j => by
  obtain ⟨X, hX, h⟩ := linOf_reflect_c ρ j
  show TurnsDirect (linOf (ρ (reflect (SurfaceGroup.c j)))) ↔ _
  rw [h, turnsDirect_conj_iff hX]

theorem isOpposite_comp_reflect_iff : IsOpposite (ρ.comp reflect) ↔ IsDirect ρ := by
  rw [← isDirect_comp_reflect_iff, comp_reflect_reflect]

theorem IsConjRep.symm (h : IsConjRep ρ ρ') : IsConjRep ρ' ρ := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k⁻¹, fun γ => by rw [hk]; group⟩

theorem IsConjRep.comp_reflect (h : IsConjRep ρ ρ') : IsConjRep (ρ.comp reflect) (ρ'.comp reflect) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun γ => hk (reflect γ)⟩

/-- The reflection respects the classes. -/
theorem isConjRep_comp_reflect_iff : IsConjRep (ρ.comp reflect) (ρ'.comp reflect) ↔ IsConjRep ρ ρ' :=
  ⟨fun h => by have := h.comp_reflect; rwa [comp_reflect_reflect, comp_reflect_reflect] at this, IsConjRep.comp_reflect⟩

theorem IsDirect.of_isConjRep (h : IsDirect ρ) (hc : IsConjRep ρ ρ') : IsDirect ρ' := fun j => by
  obtain ⟨k, hk⟩ := hc
  rw [hk, linOf_mul, linOf_mul, linOf_inv]
  exact (h j).conj (linOf_mem k)

/-- For `s ≥ 1`, a direct admissible representation is not opposite. -/
theorem IsAdmissible.false_of_isDirect_of_isOpposite (h : IsAdmissible ρ) (hs : 0 < s) (h1 : IsDirect ρ) (h2 : IsOpposite ρ) : False :=
  (turnsDirect_inv_iff (linOf_mem _) (h.parabolic ⟨0, hs⟩)).1 (h2 _) (h1 _)

/-- For `s ≥ 1`, `ρ` and `ρ ∘ r` are not conjugate. -/
theorem IsAdmissible.false_of_isConjRep_reflect (h : IsAdmissible ρ) (hs : 0 < s) : ¬IsConjRep ρ (ρ.comp BTZAdm.reflect) := by
  rintro ⟨k, hk⟩
  obtain ⟨X, hX, h1⟩ := linOf_reflect_c ρ ⟨0, hs⟩
  have h2 : linOf (ρ (BTZAdm.reflect (SurfaceGroup.c ⟨0, hs⟩))) = linOf k * linOf (ρ (SurfaceGroup.c ⟨0, hs⟩)) * (linOf k)⁻¹ := by
    rw [← linOf_inv, ← linOf_mul, ← linOf_mul, ← hk]; rfl
  refine conj_ne_inv (linOf_mem _) (h.parabolic ⟨0, hs⟩) ((lorentz 2).mul_mem ((lorentz 2).inv_mem hX) (linOf_mem k)) ?_
  rw [h1] at h2
  calc _ = X⁻¹ * (linOf k * linOf (ρ (SurfaceGroup.c ⟨0, hs⟩)) * (linOf k)⁻¹) * X := by group
    _ = _ := by rw [← h2]; group

/-- **The two copies, one for each orientation.** `ρ ↦ ρ ∘ r` is a bijection of the direct admissible representations onto the opposite ones, its own inverse,
which respects the classes under `Isom₀(𝕄)`. For `s ≥ 1` no representation is in the two sets, and no class meets both. -/
theorem two_copies (g s : ℕ) :
    Set.BijOn (fun ρ : SurfaceGroup g s →* isom 2 => ρ.comp reflect) {ρ | IsAdmissible ρ ∧ IsDirect ρ} {ρ | IsAdmissible ρ ∧ IsOpposite ρ} ∧
    (∀ ρ : SurfaceGroup g s →* isom 2, (ρ.comp reflect).comp reflect = ρ) ∧
    (∀ ρ ρ' : SurfaceGroup g s →* isom 2, IsConjRep (ρ.comp reflect) (ρ'.comp reflect) ↔ IsConjRep ρ ρ') ∧
    (0 < s → ∀ ρ ρ' : SurfaceGroup g s →* isom 2, IsAdmissible ρ' → IsDirect ρ → IsOpposite ρ' → ¬IsConjRep ρ ρ') := by
  refine ⟨⟨fun ρ h => ⟨h.1.reflect, isOpposite_comp_reflect_iff.2 h.2⟩, fun ρ _ ρ' _ h => ?_, fun ρ h => ?_⟩, comp_reflect_reflect,
    fun _ _ => isConjRep_comp_reflect_iff, fun hs ρ ρ' h h1 h2 hc => h.false_of_isDirect_of_isOpposite hs (h1.of_isConjRep hc) h2⟩
  · rw [← comp_reflect_reflect ρ, ← comp_reflect_reflect ρ']; exact congrArg (fun σ : SurfaceGroup g s →* isom 2 => σ.comp reflect) h
  · exact ⟨ρ.comp reflect, ⟨h.1.reflect, isDirect_comp_reflect_iff.2 h.2⟩, comp_reflect_reflect ρ⟩

end Copies

/-! ## § 7 Instances -/

section Instances

open Causal.Flat
open scoped MatrixGroups UpperHalfPlane
open Matrix.SpecialLinearGroup (map)

namespace LevelTwo

/-- The two parabolic matrices `(1 2; 0 1)` and `(1 0; −2 1)` of level 2. -/
def gen : Fin 2 → SL(2, ℤ)
  | 0 => ModularGroup.T ^ (2 : ℤ)
  | 1 => ModularGroup.S⁻¹ * ModularGroup.T ^ (2 : ℤ) * ModularGroup.S

/-- `S · z = −1/z`: the real part. -/
theorem re_S_smul (z : ℍ) : (ModularGroup.S • z).re * (z.re ^ 2 + z.im ^ 2) = -z.re := by
  have hz : z.re ^ 2 + z.im ^ 2 ≠ 0 := by have := z.im_pos; positivity
  have h : (ModularGroup.S • z).re = -z.re / (z.re ^ 2 + z.im ^ 2) := by
    rw [UpperHalfPlane.modular_S_smul]
    show ((-z : ℂ)⁻¹).re = _
    rw [Complex.inv_re, Complex.normSq_neg, Complex.normSq_apply, Complex.neg_re, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, pow_two, pow_two]
  rw [h, div_mul_cancel₀ _ hz]

/-- The domains of the ping-pong: `Re z ≥ 1`, and its image by `z ↦ −1/z`. -/
def domX : Fin 2 → Set ℍ
  | 0 => {z | 1 ≤ z.re}
  | 1 => {z | 1 ≤ (ModularGroup.S • z).re}

/-- `Re z < −1`, and its image by `z ↦ −1/z`. -/
def domY : Fin 2 → Set ℍ
  | 0 => {z | z.re < -1}
  | 1 => {z | (ModularGroup.S • z).re < -1}

theorem re_bounds (z : ℍ) : (1 ≤ (ModularGroup.S • z).re → -1 < z.re ∧ z.re < 0) ∧ ((ModularGroup.S • z).re < -1 → 0 < z.re ∧ z.re < 1) := by
  have h1 := re_S_smul z
  have h2 := z.im_pos
  set a := (ModularGroup.S • z).re
  have h3 : 0 < z.im ^ 2 := by positivity
  have h4 : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
  constructor <;> intro h <;> constructor <;> nlinarith [mul_le_mul_of_nonneg_right (le_of_lt h4) h4.le, mul_nonneg (sub_nonneg.2 (le_of_eq h1)) h4.le,
    mul_pos h4 h4, sq_nonneg z.re]

/-- **The two matrices generate a free group**, by ping-pong on the upper half plane: `Re z ≥ 1`, `Re z < −1`, and their images by `z ↦ −1/z`. -/
theorem lift_gen_injective : Injective (FreeGroup.lift gen) := by
  have hT : ∀ (n : ℤ) (z : ℍ), ModularGroup.S • (ModularGroup.S⁻¹ * ModularGroup.T ^ n * ModularGroup.S) • z =
      ModularGroup.T ^ n • ModularGroup.S • z := fun n z => by
    rw [mul_smul, mul_smul, smul_inv_smul]
  have hinv : (gen 1)⁻¹ = ModularGroup.S⁻¹ * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S := by rw [gen, zpow_neg]; group
  have hinv0 : (gen 0)⁻¹ = ModularGroup.T ^ (-2 : ℤ) := by rw [gen, zpow_neg]
  have hne : ∀ r : ℝ, ∃ z : ℍ, z.re = r := fun r => ⟨⟨⟨r, 1⟩, one_pos⟩, rfl⟩
  refine FreeGroup.injective_lift_of_ping_pong gen domX domY ?_ ?_ ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    · obtain ⟨z, hz⟩ := hne 1; exact ⟨z, hz.ge⟩
    · obtain ⟨z, hz⟩ := hne 1
      refine ⟨ModularGroup.S⁻¹ • z, ?_⟩
      show 1 ≤ (ModularGroup.S • ModularGroup.S⁻¹ • z).re
      rw [smul_inv_smul, hz]
  · intro i j hij
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have hb := (re_bounds z).1
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
    · have h1 : 1 ≤ z.re := h1
      have := hb h2; linarith
    · have h2 : 1 ≤ z.re := h2
      have := hb h1; linarith
  · intro i j hij
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have hb := (re_bounds z).2
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | skip
    · have h1 : z.re < -1 := h1
      have := hb h2; linarith
    · have h2 : z.re < -1 := h2
      have := hb h1; linarith
  · intro i j
    refine Set.disjoint_left.2 fun z h1 h2 => ?_
    have hb := re_bounds z
    fin_cases i <;> fin_cases j
    · have h1 : 1 ≤ z.re := h1
      have h2 : z.re < -1 := h2
      linarith
    · have h1 : 1 ≤ z.re := h1
      have := hb.2 h2; linarith
    · have h2 : z.re < -1 := h2
      have := hb.1 h1; linarith
    · have h1 : 1 ≤ (ModularGroup.S • z).re := h1
      have h2 : (ModularGroup.S • z).re < -1 := h2
      linarith
  · intro i
    rintro _ ⟨z, hz, rfl⟩
    fin_cases i
    · have hz : ¬z.re < -1 := hz
      show 1 ≤ (ModularGroup.T ^ (2 : ℤ) • z).re
      rw [ModularGroup.re_T_zpow_smul]; push_cast; linarith
    · have hz : ¬(ModularGroup.S • z).re < -1 := hz
      show 1 ≤ (ModularGroup.S • (ModularGroup.S⁻¹ * ModularGroup.T ^ (2 : ℤ) * ModularGroup.S) • z).re
      rw [hT, ModularGroup.re_T_zpow_smul]; push_cast; linarith
  · intro i
    rintro _ ⟨z, hz, rfl⟩
    fin_cases i
    · have hz : ¬1 ≤ z.re := hz
      show ((gen 0)⁻¹ • z).re < -1
      rw [hinv0, ModularGroup.re_T_zpow_smul]; push_cast; linarith
    · have hz : ¬1 ≤ (ModularGroup.S • z).re := hz
      show (ModularGroup.S • (gen 1)⁻¹ • z).re < -1
      rw [hinv, hT, ModularGroup.re_T_zpow_smul]; push_cast; linarith

/-- The generators of `Γ` for `(g, s) = (0, 3)`, but the last, are the two of the free group. -/
def index : SurfGen 0 2 ≃ Fin 2 where
  toFun | .a i => i.elim0 | .b i => i.elim0 | .c j => j
  invFun j := .c j
  left_inv t := by rcases t with i | i | j; exacts [i.elim0, i.elim0, rfl]
  right_inv _ := rfl

/-- `Γ → SL₂(ℤ)` for `(g, s) = (0, 3)`: `c₁ ↦ (1 2; 0 1)`, `c₂ ↦ (1 0; −2 1)`, `c₃ ↦ (c₁c₂)⁻¹`. -/
def toSL : SurfaceGroup 0 3 →* SL(2, ℤ) :=
  ((FreeGroup.lift gen).comp (FreeGroup.freeGroupCongr index).toMonoidHom).comp (SurfaceGroup.freeEquiv 0 2).toMonoidHom

theorem toSL_injective : Injective toSL :=
  (lift_gen_injective.comp (FreeGroup.freeGroupCongr index).injective).comp (SurfaceGroup.freeEquiv 0 2).injective

theorem toSL_c (j : Fin 2) : toSL (SurfaceGroup.c j.castSucc) = gen j := by
  show FreeGroup.lift gen (FreeGroup.freeGroupCongr index (SurfaceGroup.freeEquiv 0 2 (SurfaceGroup.c j.castSucc))) = _
  rw [SurfaceGroup.freeEquiv_c]; simp [index]

theorem toSL_c_last : toSL (SurfaceGroup.c (Fin.last 2)) = (gen 0 * gen 1)⁻¹ := by
  show FreeGroup.lift gen (FreeGroup.freeGroupCongr index (SurfaceGroup.freeEquiv 0 2 (SurfaceGroup.c (Fin.last 2)))) = _
  rw [SurfaceGroup.freeEquiv_c_last]; simp [surfaceRel, index]

/-- The three `cⱼ` are conjugate to `±(1 2; 0 1)`. -/
theorem exists_conj (j : Fin 3) : ∃ C : SL(2, ℤ), toSL (SurfaceGroup.c j) = C * ModularGroup.T ^ (2 : ℤ) * C⁻¹ ∨
    toSL (SurfaceGroup.c j) = -(C * ModularGroup.T ^ (2 : ℤ) * C⁻¹) := by
  fin_cases j
  · exact ⟨1, Or.inl ((toSL_c 0).trans (by simp [gen]))⟩
  · exact ⟨ModularGroup.S⁻¹, Or.inl ((toSL_c 1).trans (by simp [gen]))⟩
  · refine ⟨⟨!![1, 0; 1, 1], by simp⟩, Or.inr (toSL_c_last.trans ?_)⟩
    rw [gen, gen]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.coe_T_zpow, ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

theorem toSL_mem (γ : SurfaceGroup 0 3) : toSL γ ∈ CongruenceSubgroup.Gamma 2 := by
  have h : ∀ x : FreeGroup (Fin 2), FreeGroup.lift gen x ∈ CongruenceSubgroup.Gamma 2 := fun x => by
    have hr : (FreeGroup.lift gen).range ≤ CongruenceSubgroup.Gamma 2 := by
      refine FreeGroup.range_lift_le ?_
      rintro _ ⟨i, rfl⟩
      fin_cases i <;> simp only [SetLike.mem_coe, CongruenceSubgroup.Gamma_mem, gen, ModularGroup.coe_T_zpow] <;>
        simp [ModularGroup.coe_T_zpow, ModularGroup.S, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
        decide
    exact hr ⟨x, rfl⟩
  exact h _

/-- `SL₂(ℤ) → SO₀(1, 2)`. -/
noncomputable def toLorentz : SL(2, ℤ) →* lorentz 2 := spinLorentz.comp (map (Int.castRingHom ℝ))

theorem toLorentz_neg (A : SL(2, ℤ)) : toLorentz (-A) = toLorentz A := Subtype.ext (LinearEquiv.ext fun v => by
  show spinLinL (map (Int.castRingHom ℝ) (-A)) v = spinLinL (map (Int.castRingHom ℝ) A) v
  rw [spinLinL, spinLinL]
  simp [spinL_neg])

/-- The time coordinate of the image of the vector `(1, 0, 0)`. -/
theorem toLorentz_fst (A : SL(2, ℤ)) : ((toLorentz A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 =
    ((A 0 0 : ℝ) ^ 2 + (A 0 1 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 + (A 1 1 : ℝ) ^ 2) / 2 := by
  show (spinLinL (map (Int.castRingHom ℝ) A) (mink3 1 0 0)).1 = _
  rw [spinLinL, spinL_apply]
  simp

/-- An element of level 2 whose image in `SO₀(1, 2)` moves `(1, 0, 0)` a little is `±1`. -/
theorem eq_one_or_neg_one {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma 2)
    (h : ((toLorentz A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 < 3 / 2) : A = 1 ∨ A = -1 := by
  rw [toLorentz_fst] at h
  obtain ⟨h1, h2, h3, h4⟩ := CongruenceSubgroup.Gamma_mem.1 hA
  have hd := Matrix.det_fin_two A.1
  rw [A.2] at hd
  have h' : (A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 < 3 := by
    have : (((A 0 0) ^ 2 + (A 0 1) ^ 2 + (A 1 0) ^ 2 + (A 1 1) ^ 2 : ℤ) : ℝ) < 3 := by push_cast; linarith
    exact_mod_cast this
  have e2 : (2 : ℤ) ∣ A 0 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
  have e3 : (2 : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h3
  have z2 : A 0 1 = 0 := by
    obtain ⟨k, hk⟩ := e2
    have : k = 0 := by
      by_contra hk0
      have : 1 ≤ k ^ 2 := Int.one_le_abs hk0 |>.trans (by rw [← sq_abs]; nlinarith [Int.one_le_abs hk0])
      rw [hk] at h'; nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    rw [hk, this, mul_zero]
  have z3 : A 1 0 = 0 := by
    obtain ⟨k, hk⟩ := e3
    have : k = 0 := by
      by_contra hk0
      have : 1 ≤ k ^ 2 := Int.one_le_abs hk0 |>.trans (by rw [← sq_abs]; nlinarith [Int.one_le_abs hk0])
      rw [hk] at h'; nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 1 1)]
    rw [hk, this, mul_zero]
  have hd' : A 0 0 * A 1 1 = 1 := by rw [z2, z3] at hd; linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd' with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h5, h6, z2, z3]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h5, h6, z2, z3]

/-- **The representation of level 2**: by hand, the holonomy, without translation, of the sphere with three cusps. -/
noncomputable def rep : SurfaceGroup 0 3 →* isom 2 := acdnLorentzToIsom.comp (toLorentz.comp toSL)

theorem linearPart_rep (γ : SurfaceGroup 0 3) : linearPart (rep γ) = toLorentz (toSL γ) := Subtype.ext rfl

theorem eq_one_of_small {γ : SurfaceGroup 0 3}
    (h : ((toLorentz (toSL γ) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 < 3 / 2) : γ = 1 := by
  rcases eq_one_or_neg_one (toSL_mem γ) h with h1 | h1
  · exact toSL_injective (by rw [h1, map_one])
  · haveI := surfaceGroup_isMulTorsionFree (g := 0) (s := 3) (by norm_num)
    have h2 : γ ^ 2 = 1 ^ 2 := toSL_injective (by rw [map_pow, h1, one_pow, map_one, neg_one_sq])
    exact pow_left_injective two_ne_zero h2

/-- The image of `(1 2; 0 1)` is the linear part of `btzHol 0 2`. -/
theorem toLorentz_T_sq : (toLorentz (ModularGroup.T ^ (2 : ℤ)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) = linOf (btzHol 0 2) := by
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨y, rfl⟩ := nullToMink.surjective v
  rw [linOf_eq_linearPart, linearPart_btzHol_apply]
  show spinLinL (map (Int.castRingHom ℝ) (ModularGroup.T ^ (2 : ℤ))) (nullToMink y) = _
  have e : ∀ i j, (map (Int.castRingHom ℝ) (ModularGroup.T ^ (2 : ℤ)) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j => by
    rw [← ModularGroup.coe_T_zpow]; rfl
  rw [spinLinL, spinL_apply, e, e, e, e]
  apply mink3_ext <;> simp [nullToMink_apply, parab_apply] <;> ring

theorem linOf_rep_c (j : Fin 3) : ∃ X ∈ lorentz 2, linOf (rep (SurfaceGroup.c j)) = X * linOf (btzHol 0 2) * X⁻¹ := by
  obtain ⟨C, hC⟩ := exists_conj j
  refine ⟨toLorentz C, (toLorentz C).2, ?_⟩
  have h1 : toLorentz (toSL (SurfaceGroup.c j)) = toLorentz C * toLorentz (ModularGroup.T ^ (2 : ℤ)) * (toLorentz C)⁻¹ := by
    rcases hC with h | h
    · rw [h, map_mul, map_mul, map_inv]
    · rw [h, toLorentz_neg, map_mul, map_mul, map_inv]
  rw [← toLorentz_T_sq, linOf_eq_linearPart, linearPart_rep, h1]
  rfl

/-- **An admissible representation with `2g − 2 + s > 0`**, for `(g, s) = (0, 3)`: a group of level 2. All three `cⱼ` turn in the direct sense. -/
theorem isAdmissible_rep : IsAdmissible rep ∧ IsDirect rep := by
  have hP : IsParabolic (linOf (btzHol 0 2)) := by
    rw [linOf_eq_linearPart]; exact btzHol_isParabolic 0 two_ne_zero
  have h0 : ((1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 < 3 / 2 := by
    show (1 : ℝ) < 3 / 2; norm_num
  refine ⟨⟨?_, ?_, fun j => ?_, fun j v _ => ?_⟩, fun j => ?_⟩
  · refine (injective_iff_map_eq_one _).2 fun γ hγ => eq_one_of_small ?_
    have h1 : toLorentz (toSL γ) = 1 := hγ
    rw [h1]; exact h0
  · haveI : ContinuousMul (linearPart.comp rep).range := (linearPart.comp rep).range.toSubmonoid.continuousMul
    refine discreteTopology_of_isOpen_singleton_one ?_
    have hc : Continuous fun A : lorentz 2 => ((A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 :=
      continuous_fst.comp ((ContinuousLinearMap.apply ℝ (Causal.Minkowski 2) (mink3 1 0 0)).continuous.comp continuous_lorentz_linToCLM)
    have ho := (isOpen_lt (hc.comp continuous_subtype_val) continuous_const : IsOpen {A : (linearPart.comp rep).range |
      ((A.1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 < (3 / 2 : ℝ)})
    convert ho using 1
    ext ⟨A, γ, rfl⟩
    constructor
    · intro h
      have h1 : (linearPart.comp rep) γ = 1 := congrArg Subtype.val h
      show (((linearPart.comp rep) γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (mink3 1 0 0)).1 < 3 / 2
      rw [h1]; exact h0
    · intro h
      obtain rfl := eq_one_of_small (γ := γ) h
      exact Subtype.ext (map_one _)
  · obtain ⟨X, hX, h⟩ := linOf_rep_c j
    rw [h]; exact hP.conj hX
  · have : trOf (rep (SurfaceGroup.c j)) = 0 := map_zero (toLorentz (toSL (SurfaceGroup.c j)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)
    rw [this, minkB_zero_left]
  · obtain ⟨X, hX, h⟩ := linOf_rep_c j
    rw [h]; exact ((turnsDirect_btzHol two_ne_zero).2 two_pos).conj hX

end LevelTwo

/-- **An instance of the two copies**, `(g, s) = (0, 3)`: the representation of level 2 is direct, its reflection is opposite, both are admissible, and they
are not conjugate under `Isom₀(𝕄)`. -/
theorem exists_two_copies : ∃ ρ : SurfaceGroup 0 3 →* isom 2, IsAdmissible ρ ∧ IsDirect ρ ∧ IsAdmissible (ρ.comp reflect) ∧ IsOpposite (ρ.comp reflect) ∧
    ¬IsConjRep ρ (ρ.comp reflect) :=
  ⟨LevelTwo.rep, LevelTwo.isAdmissible_rep.1, LevelTwo.isAdmissible_rep.2, LevelTwo.isAdmissible_rep.1.reflect,
    isOpposite_comp_reflect_iff.2 LevelTwo.isAdmissible_rep.2, LevelTwo.isAdmissible_rep.1.false_of_isConjRep_reflect (by norm_num)⟩

/-- **The bound `2g − 2 + s > 0` is needed**, `(g, s) = (0, 2)`: there `c₁` and `c₂⁻¹` are equal, and `c₁` has infinite order. -/
theorem c_eq_inv_zero_two : (SurfaceGroup.c 0 : SurfaceGroup 0 2) = (SurfaceGroup.c 1)⁻¹ ∧
    ∀ m : ℤ, (SurfaceGroup.c 0 : SurfaceGroup 0 2) ^ m = 1 → m = 0 := by
  refine ⟨?_, fun m hm => ?_⟩
  · have h := SurfaceGroup.rel 0 2
    simp [List.ofFn_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  · obtain ⟨φ, h1, -⟩ := SurfaceGroup.exists_toInt (g := 0) (show (0 : Fin 2) ≠ 1 by decide)
    have h2 := congrArg (fun y => Multiplicative.toAdd (φ y)) hm
    simpa only [map_zpow, h1, map_one φ, toAdd_zpow, toAdd_ofAdd, toAdd_one, smul_eq_mul, mul_one] using h2

/-- The bound is needed, `(g, s) = (0, 1)`: there `c₁ = 1`, a square. -/
theorem c_eq_one_zero_one : (SurfaceGroup.c 0 : SurfaceGroup 0 1) = 1 := by
  have h := SurfaceGroup.rel 0 1
  simpa [List.ofFn_succ] using h

end Instances

end BTZAdm

/-! ## § 8 The marked manifolds -/

namespace HolonomyPrinted

open EGeZeroBridge E0Class BTZAdm Causal.Flat
open scoped Real

/-- The structure group. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- The model space. -/
local notation "𝐗" => Causal.Minkowski 2

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {g s : ℕ} {x₀ : regOpens M}

/-- **The marking reflected**: `μ ∘ r`, with the same numbering of the lines. -/
noncomputable def Marking.reflect (μ : Marking M g s x₀) : Marking M g s x₀ where
  equiv := (reflectEquiv g s).trans μ.equiv
  line := μ.line
  peripheral j := by
    obtain ⟨p, hp, h⟩ := μ.peripheral j
    have hc : IsConj (μ.equiv (SurfaceGroup.c j))⁻¹ (((reflectEquiv g s).trans μ.equiv) (SurfaceGroup.c j)) := by
      rw [← map_inv]; exact μ.equiv.toMonoidHom.map_isConj (isConj_reflect_c j)
    have hi : IsConj (((reflectEquiv g s).trans μ.equiv) (SurfaceGroup.c j))⁻¹ (μ.equiv (SurfaceGroup.c j)) := by
      obtain ⟨c, hc⟩ := isConj_iff.1 hc
      rw [← hc]; exact IsConj.symm (isConj_iff.2 ⟨c, by group⟩)
    exact ⟨p, hp, h.symm.imp (fun h => h.of_isConj hc.symm) fun h => h.of_isConj hi⟩

/-- The reflected marking has the holonomy `ρ ∘ μ ∘ r`. -/
theorem Marking.reflect_equiv (μ : Marking M g s x₀) : μ.reflect.equiv.toMonoidHom = μ.equiv.toMonoidHom.comp BTZAdm.reflect := rfl

variable [T2Space M] [ConnectedSpace M] {D : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
  {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆} {p q : M} {γ γ' : FundamentalGroup (regOpens M) x₀}

/-- **The holonomy of a loop around a singular line turns in the direct sense.** -/
theorem turnsDirect_of_isLoopAround (hM : BTZType.IsEManifold M {0}) (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ)
    (h : IsLoopAround (regOpens M) p γ) : TurnsDirect (linOf (ρ (Causal.UniversalCover.deckHom γ))) := by
  obtain ⟨k, hk⟩ := holonomy_isLoopAround hM hpair h
  rw [hk, linOf_mul, linOf_mul, linOf_inv]
  exact ((turnsDirect_btzHol (by positivity)).2 (by positivity)).conj (linOf_mem k)

/-- For a peripheral element, the sense of the holonomy says in which direction it goes around the line. -/
theorem turnsDirect_iff_isLoopAround (hM : BTZType.IsEManifold M {0}) (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ)
    (h : IsLoopAround (regOpens M) p γ ∨ IsLoopAround (regOpens M) p γ⁻¹) :
    TurnsDirect (linOf (ρ (Causal.UniversalCover.deckHom γ))) ↔ IsLoopAround (regOpens M) p γ := by
  refine ⟨fun h1 => h.resolve_right fun h2 => ?_, turnsDirect_of_isLoopAround hM hpair⟩
  have h3 := turnsDirect_of_isLoopAround hM hpair h2
  have h4 : linOf (ρ (Causal.UniversalCover.deckHom γ⁻¹)) = (linOf (ρ (Causal.UniversalCover.deckHom γ)))⁻¹ := by
    rw [← linOf_inv, ← map_inv]
    exact congrArg (fun x => linOf (ρ x)) (map_inv (Causal.UniversalCover.deckHom (Y := regFlat M) (y₀ := x₀)) γ)
  exact (turnsDirect_inv_iff (linOf_mem _) (parabolic_tangent_of_isLoopAround hM hpair h).1).1 (Eq.mp (congrArg TurnsDirect h4) h3) h1

/-- **A marking is direct if and only if its holonomy is**: each `cⱼ` goes around its line in the positive direction, if and only if `ρ ∘ μ` is direct. -/
theorem Marking.isDirect_iff (μ : Marking M g s x₀) (hM : BTZType.IsEManifold M {0}) (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ) :
    IsDirect ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) ↔
      ∀ j, ∃ p ∈ (μ.line j).1, IsLoopAround (regOpens M) p (μ.equiv (SurfaceGroup.c j)) := by
  refine forall_congr' fun j => ?_
  obtain ⟨p, hp, h⟩ := μ.peripheral j
  refine ⟨fun h1 => ⟨p, hp, (turnsDirect_iff_isLoopAround hM hpair h).1 h1⟩, ?_⟩
  rintro ⟨q, -, h2⟩
  exact turnsDirect_of_isLoopAround hM hpair h2

/-- **A class of loops goes around one line only**: `M` with a marking, `2g − 2 + s > 0`. If `γ` is a loop around `p`, and `γ` or `γ⁻¹` one around `q`, then `p`
and `q` are on the same singular line. -/
theorem Marking.connectedComponentIn_eq (μ : Marking M g s x₀) (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hM : BTZType.IsEManifold M {0})
    (hp : IsLoopAround (regOpens M) p γ)
    (hq : IsLoopAround (regOpens M) q γ ∨ IsLoopAround (regOpens M) q γ⁻¹) :
    connectedComponentIn (Sing 𝐆 𝐗 M) p = connectedComponentIn (Sing 𝐆 𝐗 M) q := by
  haveI := pathConnectedSpace_of_subset_reg (regOpens M) subset_rfl
  -- a loop around `x` is conjugate to `cᵢ` or to its inverse, `i` the number of the line of `x`
  have key : ∀ {x : M} {δ : FundamentalGroup (regOpens M) x₀}, IsLoopAround (regOpens M) x δ → ∃ i, (μ.line i).1 = connectedComponentIn (Sing 𝐆 𝐗 M) x ∧
      (IsConj δ (μ.equiv (SurfaceGroup.c i)) ∨ IsConj δ (μ.equiv (SurfaceGroup.c i))⁻¹) := by
    intro x δ hx
    refine ⟨μ.line.symm ⟨_, x, hx.mem_sing, rfl⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    obtain ⟨y, hy, h⟩ := μ.peripheral (μ.line.symm ⟨_, x, hx.mem_sing, rfl⟩)
    rw [Equiv.apply_symm_apply] at hy
    exact h.imp (isLoopAround_iff_isConj hM subset_rfl hx hy).1 (isLoopAround_iff_isConj hM subset_rfl hx hy).1
  have hinv : ∀ {a b : FundamentalGroup (regOpens M) x₀}, IsConj a b → IsConj a⁻¹ b⁻¹ := fun {a b} h => by
    obtain ⟨c, rfl⟩ := isConj_iff.1 h
    exact isConj_iff.2 ⟨c, by group⟩
  obtain ⟨i, hi, h1⟩ := key hp
  obtain ⟨j, hj, h2⟩ : ∃ j, (μ.line j).1 = connectedComponentIn (Sing 𝐆 𝐗 M) q ∧
      (IsConj γ (μ.equiv (SurfaceGroup.c j)) ∨ IsConj γ (μ.equiv (SurfaceGroup.c j))⁻¹) := by
    rcases hq with hq | hq
    · exact key hq
    · obtain ⟨j, hj, h⟩ := key hq
      refine ⟨j, hj, h.symm.imp (fun h => ?_) fun h => ?_⟩
      · have := hinv h; rwa [inv_inv, inv_inv] at this
      · have := hinv h; rwa [inv_inv] at this
  have h3 : IsConj (μ.equiv (SurfaceGroup.c i)) (μ.equiv (SurfaceGroup.c j)) ∨ IsConj (μ.equiv (SurfaceGroup.c i)) (μ.equiv (SurfaceGroup.c j))⁻¹ := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.symm.trans h2)
    · exact Or.inr (h1.symm.trans h2)
    · right; have := hinv (h1.symm.trans h2); rwa [inv_inv] at this
    · left; have := hinv (h1.symm.trans h2); rwa [inv_inv, inv_inv] at this
  have hback : ∀ {a b : SurfaceGroup g s}, IsConj (μ.equiv a) (μ.equiv b) → IsConj a b := fun {a b} h => by
    have := μ.equiv.symm.toMonoidHom.map_isConj h
    simpa using this
  have h4 : i = j := SurfaceGroup.eq_of_isConj_c hgs (h3.imp hback fun h => hback (by rwa [map_inv]))
  rw [← hi, ← hj, h4]

end HolonomyPrinted

end GX
