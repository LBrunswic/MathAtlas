import GX.BTZ.SurfaceGroupPeripheral
import GX.BTZ.KappaSurface
import GX.BTZ.CuspTube

/-!
# The light-like vectors of the cusps of an admissible representation: their stabilizers, the discreteness of their orbits, the bound of their pairings, and the horoballs

Target `T-btz-surj-cusp-orbits` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 9, the part with no signed count).
`papers/btz/legacy/labeled/BTZ_1.tex`, § 4.2. 0 `sorry`, standard axioms, no cited input. **No row is marked**: this is one step of `btzprop:surjective` (l.1250).

> Let $(u_{i})_{i\in \lsem 1,s\rsem} \in (\partial \mathbb K)^s$ such that $\rho_L(c_i)\in \stab(u_i)$ […] Define
> $\Lambda := \{\rho_L(\gamma) u_i:i\in \lsem1,s\rsem, \gamma \in \Gamma \}\subset \partial\mathbb K$ (l.1190–1191)

> Since $\rho_L$ is faithful, the $u_i$ are distinct and so are the $\Delta_i$ (l.1192)

`ρ` is admissible (`GX.BTZAdm.IsAdmissible`, l.1139–1146), `2g − 2 + s > 0`, and `uⱼ` is light-like, future, fixed by `ρ_L(cⱼ)` (`IsCuspVec ρ u`; such `u` exist,
`exists_isCuspVec`, and two of them differ by positive factors, `IsCuspVec.eq_smul`). `cuspVecs ρ u` is the union of the orbits of the `uⱼ` under `ρ_L(Γ)`.

## Results, `cusp_orbits` for the first four

* **The stabilizer of the ray** of `uⱼ` is `⟨cⱼ⟩`: `stabilizer_eq_zpowers`; it fixes the vector itself (`lin_eq_self_iff`).
* **Two cusps**: for `i ≠ j` no `ρ_L(γ)uᵢ` is a multiple of `uⱼ` (`lin_ne_smul`); both are `eq_and_mem_zpowers`. So `(j, γ⟨cⱼ⟩) ↦ ρ_L(γ)uⱼ` is a bijection onto
  `cuspVecs` (`lin_eq_lin_iff`), and points `pⱼ` fixed by the `ρ(cⱼ)` extend to an equivariant map on `cuspVecs` (`exists_cuspPoint`).
* **Discreteness**: finitely many vectors of `cuspVecs` have a height `≤ T` (`finite_cuspVecs_le`), so `cuspVecs` is closed and discrete (`orbit_null_discrete`)
  and does not accumulate at `0`: its heights are at least some `m > 0` (`exists_le_fst`).
* **The pairings**: one `m > 0` with `−⟨ρ_L(γ)uᵢ, uⱼ⟩ ≥ m` for all `i, j, γ`, except when `i = j` and `γ ∈ ⟨cⱼ⟩` (`exists_pairing_bound`), where it is `0`
  (`pairing_eq_zero_iff`). For two vectors of the orbits: `exists_pairing_bound_vecs`.
* **The horoballs**, `exists_horoballs`: there is `t₀ > 0` such that, if `x ∈ ℋ` is in the horoball `−⟨·, uᵢ⟩ < t₀` and `ρ_L(γ)x` in that of `uⱼ`, then `i = j` and
  `γ ∈ ⟨cⱼ⟩`; and for a given `T`, in the horoball `< t₀` of `uⱼ` no other `v` of the orbits has `−⟨x, v⟩ ≤ T`. `exists_range_horoballs`: the same for the group
  `ρ(Γ) ⊆ Isom₀(𝕄)`, in the form of `GX.CuspTube.IsCusp.stab` for the surface `S_κ` and of the disjointness of its cusp parts.
* **Local finiteness**: for `K` compact in `I⁺(0)`, finitely many `v` of the orbits have `−⟨x, v⟩ ≤ t` at some `x ∈ K` (`finite_pairing_le`); near a point,
  `exists_nhds_finite`.
* `exists_compact_period`: the band `t₁ ≤ −⟨x, uⱼ⟩ ≤ t₂` of `ℋ`, `t₁ > 0`, is compact modulo `⟨cⱼ⟩`. `finite_image_inter`: `Γ` is proper on `ℋ`.

## The proof

*The stabilizers.* If `ρ_L(γ)uᵢ` is on the line of `uⱼ`, then `γcᵢγ⁻¹` fixes `uⱼ`, so it commutes with `cⱼ`; in the free group `Γ` two elements that commute are in one
cyclic group, and `GX.BTZAdm.SurfaceGroup.eq_of_mem_zpowers` applies. *Discreteness.* `A = ρ_L(γcⱼγ⁻¹)` fixes `v = ρ_L(γ)uⱼ`, and `−⟨o, Ao⟩ = 1 + k v₀²` for `o = (1, 0)`,
`v₀` the height of `v`, `k` the same for the whole orbit. As `Γ` is proper on `ℋ`, a bound on `v₀` leaves finitely many `γcⱼγ⁻¹`, so finitely many `γ⟨cⱼ⟩`. *The pairings.* A power
of `ρ_L(cⱼ)` brings `v` to a vector of height at most `M r`, `r = −⟨v, uⱼ⟩` (`exists_zpow_fst_le`); this height is at least `m`, so `r ≥ m/M`. No sequence is taken.
*The horoballs*: `−⟨v, v'⟩ ≤ 2⟨x, v⟩⟨x, v'⟩` on `ℋ` (`neg_minkB_le`).

## Hypothesis checklist

| the title | here |
|---|---|
| `ρ` admissible | ✓ `IsAdmissible ρ`. ⚠ weakened: the tangency of `τ(cⱼ)` is used nowhere, and for the stabilizers only « `ρ_L` faithful » is |
| `2g − 2 + s > 0` | ✓ carried. Needed: `exists_zero_two`, for `(0, 2)` there is an admissible `ρ`, and `u₂` is a multiple of `u₁` |
| `s ≥ 1` | ⚠ not asked: for `s = 0` there is no `uⱼ`, and the statements are empty |
| `uⱼ` | ✓ any choice; `m` and `t₀` depend on it, by its positive factors |
| « discrete, does not accumulate at 0 » | ✓, and more: finitely many vectors in each compact part of `𝕄` |

## Instances

* `instance_level_two`: the hypotheses at once, `(g, s) = (0, 3)`, `GX.BTZAdm.LevelTwo.rep`, a group of level 2.
* `exists_isAdmissible_zero_two`: an admissible `ρ` for `(0, 2)`, cyclic, where the conclusion fails.

## SCOPE (disclosed)

* (a) That each `x ∈ ℋ` is in some horoball `−⟨x, ρ_L(γ)uⱼ⟩ ≤ t` (l.1159, the finite area), and that all the `ρ_L(cⱼ)` turn in one sense, are not here: they need the
  signed count, and are `GX.CuspCover.exists_cusp_cover` and `GX.CuspCover.same_direction` (`T-btz-surj-cusp-cover`).
* (b) `m` and `t₀` are not explicit. The orbits are of vectors of `𝕄`; that is not so of the rays: by hand, `Λ` as a part of `∂𝕂` is not discrete.
* (c) No point `pⱼ` is given (it is the tangency that gives one, `GX.CuspPotential.exists_fixed_of_tangent`), and no instance has a translation part; `exists_cuspPoint` takes the `pⱼ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function
open scoped Pointwise

namespace CuspOrbits

open BTZAdm Causal.Flat
open KappaSurface (finite_linOf_image_inter isCompact_hyperboloid_le minkQ_of_mem isFutureTimelike_of_mem linOf_mem_hyperboloid)
open CuspTube (null_linOf neg_minkB_nonneg eq_smul_of_minkB_eq_zero)

local notation "𝕄" => Causal.Minkowski 2
local notation "𝐐" => Causal.Flat.minkQ
local notation "ℋ" => (graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-! ## § 1 Algebra: the elements that fix a light-like line -/

/-- In a free group two elements that commute are in one cyclic subgroup. -/
theorem exists_mem_zpowers_of_commute {G : Type*} [Group G] [IsFreeGroup G] {x y : G} (h : Commute x y) :
    ∃ q, x ∈ Subgroup.zpowers q ∧ y ∈ Subgroup.zpowers q := by
  let H := Subgroup.closure ({x, y} : Set G)
  have hcomm : ∀ a b : H, a * b = b * a := by
    have : IsMulCommutative H := Subgroup.isMulCommutative_closure (by
      rintro a (rfl | rfl) b (rfl | rfl)
      exacts [rfl, h, h.symm, rfl])
    exact fun a b => mul_comm' a b
  -- `H` is free and commutative: at most one generator, as the Heisenberg group is not commutative
  let e := IsFreeGroup.toFreeGroup H
  have hsub : Subsingleton (IsFreeGroup.Generators H) := ⟨fun a b => by
    classical
    by_contra hab
    let f : IsFreeGroup.Generators H → Heis := fun t => if t = a then ⟨1, 0, 0⟩ else ⟨0, 1, 0⟩
    have h1 : (FreeGroup.of a * FreeGroup.of b : FreeGroup (IsFreeGroup.Generators H)) = FreeGroup.of b * FreeGroup.of a :=
      e.symm.injective (by rw [map_mul, map_mul]; exact hcomm _ _)
    have h2 := congrArg (fun z => (FreeGroup.lift f z).r) h1
    simp [f, Ne.symm hab] at h2⟩
  have hc : IsCyclic (FreeGroup (IsFreeGroup.Generators H)) := by
    rcases isEmpty_or_nonempty (IsFreeGroup.Generators H) with h0 | ⟨⟨a⟩⟩
    · infer_instance
    · haveI : Unique (IsFreeGroup.Generators H) := ⟨⟨a⟩, fun b => Subsingleton.elim _ _⟩
      infer_instance
  obtain ⟨q, hq⟩ := (isCyclic_of_surjective e.symm e.symm.surjective : IsCyclic H).exists_generator
  have key : ∀ z : H, (z : G) ∈ Subgroup.zpowers (q : G) := fun z => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hq z)
    exact Subgroup.mem_zpowers_iff.2 ⟨n, by rw [← hn]; rfl⟩
  exact ⟨q, key ⟨x, Subgroup.subset_closure (by simp)⟩, key ⟨y, Subgroup.subset_closure (by simp)⟩⟩

variable {g s : ℕ} {ρ : SurfaceGroup g s →* isom 2} {i j : Fin s} {u : Fin s → 𝕄}

theorem isFreeGroup (hs : 0 < s) : IsFreeGroup (SurfaceGroup g s) := by
  obtain ⟨e⟩ := SurfaceGroup.nonempty_equiv_freeGroup (g := g) hs
  exact IsFreeGroup.ofMulEquiv e.symm

/-- **If `cᵢ` commutes with a conjugate of `cⱼ`**, they are equal and `i = j`. -/
theorem eq_of_commute (hgs : 0 < 2 * (g : ℤ) - 2 + s) {γ : SurfaceGroup g s}
    (h : Commute (SurfaceGroup.c i) (γ * SurfaceGroup.c j * γ⁻¹)) : i = j ∧ γ * SurfaceGroup.c j * γ⁻¹ = SurfaceGroup.c i := by
  haveI := isFreeGroup (g := g) i.pos
  obtain ⟨q, h1, h2⟩ := exists_mem_zpowers_of_commute h
  obtain ⟨h3, h4, -⟩ := SurfaceGroup.eq_of_mem_zpowers hgs h1 h2
  exact ⟨h3, h4⟩

/-- **The centralizer of `cⱼ` is `⟨cⱼ⟩`.** -/
theorem commute_c_iff (hgs : 0 < 2 * (g : ℤ) - 2 + s) {γ : SurfaceGroup g s} :
    Commute (SurfaceGroup.c j) γ ↔ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  constructor
  · intro h
    haveI := isFreeGroup (g := g) j.pos
    obtain ⟨q, h1, h2⟩ := exists_mem_zpowers_of_commute h
    rwa [← (SurfaceGroup.eq_of_mem_zpowers hgs (γ := 1) (j := j) h1 (by simpa using h1)).2.2]
  · intro h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    exact Commute.zpow_right (Commute.refl _) n

theorem lin_mul (a b : SurfaceGroup g s) (v : 𝕄) : linOf (ρ (a * b)) v = linOf (ρ a) (linOf (ρ b) v) := by
  rw [map_mul, linOf_mul]; rfl

theorem lin_one (v : 𝕄) : linOf (ρ 1) v = v := by rw [map_one]; rfl

theorem lin_inv_lin (a : SurfaceGroup g s) (v : 𝕄) : linOf (ρ a⁻¹) (linOf (ρ a) v) = v := by
  rw [← lin_mul, inv_mul_cancel, lin_one]

theorem lin_lin_inv (a : SurfaceGroup g s) (v : 𝕄) : linOf (ρ a) (linOf (ρ a⁻¹) v) = v := by
  rw [← lin_mul, mul_inv_cancel, lin_one]

theorem lin_zpow_fix {a : SurfaceGroup g s} {v : 𝕄} (h : linOf (ρ a) v = v) (n : ℤ) : linOf (ρ (a ^ n)) v = v := by
  let S : Subgroup (SurfaceGroup g s) :=
    { carrier := {x | linOf (ρ x) v = v}
      one_mem' := lin_one v
      mul_mem' := fun {a b} ha hb => by rw [mem_setOf_eq] at *; rw [lin_mul, hb, ha]
      inv_mem' := fun {a} ha => by rw [mem_setOf_eq] at *; conv_lhs => rw [← ha]
                                   exact lin_inv_lin a v }
  exact S.zpow_mem (show a ∈ S from h) n

/-- The representation that `ρ` induces in `SO₀(1, 2)` is injective. -/
theorem eq_of_linOf_eq (hf : Injective (linearPart.comp ρ)) {x y : SurfaceGroup g s} (h : linOf (ρ x) = linOf (ρ y)) : x = y :=
  hf (Subtype.ext h)

/-! ## § 2 The light-like vectors of the cusps -/

/-- **The vectors of the cusps**: `uⱼ` is light-like, future, and fixed by `ρ_L(cⱼ)`. For `ρ` admissible they exist and each is unique up to a positive factor. -/
structure IsCuspVec (ρ : SurfaceGroup g s →* isom 2) (u : Fin s → 𝕄) : Prop where
  null : ∀ j, 𝐐 (u j) = 0
  fst_pos : ∀ j, 0 < (u j).1
  fix : ∀ j, linOf (ρ (SurfaceGroup.c j)) (u j) = u j

theorem ne_zero_of_fst_pos {v : 𝕄} (h : 0 < v.1) : v ≠ 0 := fun h0 => by rw [h0] at h; exact lt_irrefl _ h

/-- An admissible `ρ` has vectors of the cusps. -/
theorem exists_isCuspVec (h : IsAdmissible ρ) : ∃ u, IsCuspVec ρ u := by
  have key : ∀ j, ∃ v : 𝕄, 𝐐 v = 0 ∧ 0 < v.1 ∧ linOf (ρ (SurfaceGroup.c j)) v = v := fun j => by
    obtain ⟨-, v, hv0, hvq, hAv⟩ := exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)
    obtain ⟨w, hw0, hw, hq, hwv⟩ := exists_future_null_rep hv0 hvq
    refine ⟨w, hq, lt_of_le_of_ne hw.1 fun h0 => hw0 (eq_zero_of_fst_eq_zero h0.symm hq.le), ?_⟩
    rcases hwv with rfl | rfl <;> simp [hAv]
  choose u h1 h2 h3 using key
  exact ⟨u, h1, h2, h3⟩

theorem IsCuspVec.ne_zero (hu : IsCuspVec ρ u) (j : Fin s) : u j ≠ 0 := ne_zero_of_fst_pos (hu.fst_pos j)

theorem IsCuspVec.lin (hu : IsCuspVec ρ u) (j : Fin s) (γ : SurfaceGroup g s) : 𝐐 (linOf (ρ γ) (u j)) = 0 ∧ 0 < (linOf (ρ γ) (u j)).1 :=
  null_linOf _ (hu.null j) (hu.fst_pos j)

/-- Two choices of the vectors differ by positive factors. -/
theorem IsCuspVec.eq_smul (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) {u' : Fin s → 𝕄} (hu' : IsCuspVec ρ u') (j : Fin s) :
    ∃ l : ℝ, 0 < l ∧ u' j = l • u j := by
  obtain ⟨w, hw0, -, hl⟩ := exists_fixedLine_of_isParabolic (linOf_mem _) (h.parabolic j)
  obtain ⟨a, ha⟩ := (hl _).1 (hu.fix j)
  obtain ⟨b, hb⟩ := (hl _).1 (hu'.fix j)
  have ha0 : a ≠ 0 := by rintro rfl; exact hu.ne_zero j (by rw [ha, zero_smul])
  have h1 : u' j = (b / a) • u j := by rw [ha, hb, smul_smul, div_mul_cancel₀ _ ha0]
  refine ⟨b / a, ?_, h1⟩
  have h2 : 0 < (b / a) * (u j).1 := by have := hu'.fst_pos j; rwa [h1] at this
  exact pos_of_mul_pos_left h2 (hu.fst_pos j).le

/-! ### The stabilizers, and two cusps are not in one orbit -/

/-- **If `ρ_L(γ)uᵢ` is a multiple of `uⱼ`, then `i = j` and `γ` is a power of `cⱼ`.** No discreteness is used, nor that `ρ_L(cᵢ)` is parabolic. -/
theorem eq_and_mem_zpowers (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {γ : SurfaceGroup g s} {t : ℝ}
    (hγ : linOf (ρ γ) (u i) = t • u j) : i = j ∧ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  have ht : t ≠ 0 := fun h0 => (ne_zero_of_fst_pos (hu.lin i γ).2) (by rw [hγ, h0, zero_smul])
  -- `γ cᵢ γ⁻¹` fixes `uⱼ`
  have h1 : linOf (ρ (γ * SurfaceGroup.c i * γ⁻¹)) (u j) = u j := by
    have h2 : linOf (ρ γ⁻¹) (u j) = t⁻¹ • u i := by
      have h3 : u j = t⁻¹ • linOf (ρ γ) (u i) := by rw [hγ, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [h3, map_smul, lin_inv_lin]
    rw [lin_mul, lin_mul, h2, map_smul, hu.fix i, map_smul, hγ, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have hc : Commute (SurfaceGroup.c j) (γ * SurfaceGroup.c i * γ⁻¹) := eq_of_linOf_eq hf (by
    rw [map_mul ρ (SurfaceGroup.c j), map_mul ρ (γ * SurfaceGroup.c i * γ⁻¹), linOf_mul, linOf_mul]
    exact lorentz2_commute_of_fix_null (hu.ne_zero j) (hu.null j) (linOf_mem _) (linOf_mem _) (hu.fix j) h1)
  obtain ⟨rfl, h3⟩ := eq_of_commute hgs hc
  exact ⟨rfl, (commute_c_iff hgs).1 (mul_inv_eq_iff_eq_mul.1 h3).symm⟩

/-- **The stabilizer of the ray of `uⱼ` is `⟨cⱼ⟩`.** -/
theorem stabilizer_eq_zpowers (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {γ : SurfaceGroup g s} :
    (∃ t : ℝ, linOf (ρ γ) (u j) = t • u j) ↔ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  refine ⟨fun ⟨t, ht⟩ => (eq_and_mem_zpowers hgs hf hu ht).2, fun h => ⟨1, ?_⟩⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [one_smul, lin_zpow_fix (hu.fix j)]

/-- The stabilizer of the vector `uⱼ` is `⟨cⱼ⟩` too. -/
theorem lin_eq_self_iff (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {γ : SurfaceGroup g s} :
    linOf (ρ γ) (u j) = u j ↔ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  refine ⟨fun h => (stabilizer_eq_zpowers hgs hf hu).1 ⟨1, by rw [h, one_smul]⟩, fun h => ?_⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  exact lin_zpow_fix (hu.fix j) n

/-- **No `ρ_L(γ)uᵢ` is a multiple of `uⱼ`**, `i ≠ j`; l.1192, « the `u_i` are distinct », is the case `γ = 1`. -/
theorem lin_ne_smul (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) (hij : i ≠ j) (γ : SurfaceGroup g s) (t : ℝ) :
    linOf (ρ γ) (u i) ≠ t • u j := fun h => hij (eq_and_mem_zpowers hgs hf hu h).1

/-- `ρ_L(γ)uᵢ = ρ_L(γ')uⱼ` if and only if `i = j` and `γ⁻¹γ' ∈ ⟨cⱼ⟩`: the vectors of the cusps are the pairs of a `j` and a coset of `⟨cⱼ⟩`. -/
theorem lin_eq_lin_iff (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {γ γ' : SurfaceGroup g s} :
    linOf (ρ γ) (u i) = linOf (ρ γ') (u j) ↔ i = j ∧ γ⁻¹ * γ' ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  constructor
  · intro h
    have h1 : linOf (ρ (γ'⁻¹ * γ)) (u i) = (1 : ℝ) • u j := by rw [lin_mul, h, lin_inv_lin, one_smul]
    obtain ⟨h2, h3⟩ := eq_and_mem_zpowers hgs hf hu h1
    refine ⟨h2, ?_⟩
    have := Subgroup.inv_mem _ h3
    rwa [mul_inv_rev, inv_inv] at this
  · rintro ⟨rfl, h⟩
    conv_lhs => rw [← (lin_eq_self_iff hgs hf hu).2 h]
    rw [← lin_mul, mul_inv_cancel_left]

/-- **The orbits of the `uⱼ`.** -/
def cuspVecs (ρ : SurfaceGroup g s →* isom 2) (u : Fin s → 𝕄) : Set 𝕄 := {v | ∃ (j : Fin s) (γ : SurfaceGroup g s), linOf (ρ γ) (u j) = v}

theorem lin_mem_cuspVecs {v : 𝕄} (hv : v ∈ cuspVecs ρ u) (γ : SurfaceGroup g s) : linOf (ρ γ) v ∈ cuspVecs ρ u := by
  obtain ⟨j, γ', rfl⟩ := hv
  exact ⟨j, γ * γ', lin_mul _ _ _⟩

theorem mem_cuspVecs (j : Fin s) : u j ∈ cuspVecs ρ u := ⟨j, 1, lin_one _⟩

theorem IsCuspVec.of_mem (hu : IsCuspVec ρ u) {v : 𝕄} (hv : v ∈ cuspVecs ρ u) : 𝐐 v = 0 ∧ 0 < v.1 := by
  obtain ⟨j, γ, rfl⟩ := hv
  exact hu.lin j γ

/-- **The fixed points along the orbits**: if `ρ(cⱼ)` fixes `pⱼ`, there is a map `P` with `P(ρ_L(γ)uⱼ) = ρ(γ)pⱼ`, and it is equivariant on the orbits. -/
theorem exists_cuspPoint (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {p : Fin s → 𝕄}
    (hp : ∀ j, ρ (SurfaceGroup.c j) • p j = p j) : ∃ P : 𝕄 → 𝕄, (∀ j γ, P (linOf (ρ γ) (u j)) = ρ γ • p j) ∧ (∀ j, P (u j) = p j) ∧
      ∀ v ∈ cuspVecs ρ u, ∀ γ, P (linOf (ρ γ) v) = ρ γ • P v := by
  classical
  let P : 𝕄 → 𝕄 := fun v => if h : ∃ x : Fin s × SurfaceGroup g s, linOf (ρ x.2) (u x.1) = v then ρ h.choose.2 • p h.choose.1 else 0
  have h1 : ∀ j γ, P (linOf (ρ γ) (u j)) = ρ γ • p j := by
    intro j γ
    have h : ∃ x : Fin s × SurfaceGroup g s, linOf (ρ x.2) (u x.1) = linOf (ρ γ) (u j) := ⟨(j, γ), rfl⟩
    have e : P (linOf (ρ γ) (u j)) = ρ h.choose.2 • p h.choose.1 := dif_pos h
    obtain ⟨h2, h3⟩ := (lin_eq_lin_iff hgs hf hu).1 h.choose_spec
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h3
    have h4 : ρ (SurfaceGroup.c j ^ n) • p j = p j := by
      have : ρ (SurfaceGroup.c j) ∈ MulAction.stabilizer (isom 2) (p j) := hp j
      rw [map_zpow]; exact Subgroup.zpow_mem _ this n
    have h5 : γ = h.choose.2 * SurfaceGroup.c j ^ n := inv_mul_eq_iff_eq_mul.1 hn.symm
    calc P (linOf (ρ γ) (u j)) = ρ h.choose.2 • ρ (SurfaceGroup.c j ^ n) • p j := by rw [e, h2, h4]
      _ = ρ γ • p j := by rw [← mul_smul, ← map_mul, ← h5]
  refine ⟨P, h1, fun j => ?_, ?_⟩
  · have := h1 j 1
    rwa [lin_one, map_one, one_smul] at this
  · rintro _ ⟨j, γ', rfl⟩ γ
    rw [← lin_mul, h1, h1, map_mul, mul_smul]

/-! ## § 3 The orbits are discrete -/

/-- `⟨x, Ax⟩ = ⟨x, x⟩ − k⟨x, u⟩²`, `k ≥ 0`, for `A` in `SO₀(1, 2)` that fixes the light-like `u`. -/
theorem exists_minkB_fix {A : 𝕄 ≃ₗ[ℝ] 𝕄} {u : 𝕄} (hA : A ∈ lorentz 2) (hu0 : u ≠ 0) (hq : 𝐐 u = 0) (hAu : A u = u) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x, minkB x (A x) = 𝐐 x - k * minkB x u ^ 2 := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 hu0 hq
  have N := F.isNullRot2_of_fix hA hAu
  set a := -minkB (A e) w
  refine ⟨a ^ 2 / 2, by positivity, fun x => ?_⟩
  have hx := F.expand x
  have hAx : A x = (-minkB x w) • u + minkB x e • (a • u + e) + (-minkB x u) • ((a ^ 2 / 2) • u + a • e + w) := by
    conv_lhs => rw [hx]
    rw [map_add, map_add, map_smul, map_smul, map_smul, N.hu, N.he, N.hw]
  rw [Causal.Flat.minkQ_eq_minkB, F.minkB_eq x x, hAx]
  simp only [minkB_add_right, minkB_smul_right]
  ring

/-- The point `(1, 0)` of `ℋ`. -/
noncomputable def basePt : 𝕄 := (1, 0)

theorem basePt_mem : basePt ∈ ℋ := by
  rw [graph_hyperboloid]
  exact ⟨by simp [basePt, Causal.Flat.minkQ], by show (0 : ℝ) < 1; exact one_pos⟩

theorem minkB_basePt (v : 𝕄) : minkB basePt v = -v.1 := by simp [basePt, minkB]

/-- **`Γ` is proper on `ℋ`**, as a set of elements of the abstract group. -/
theorem finite_image_inter (h : IsAdmissible ρ) {K : Set 𝕄} (hKH : K ⊆ ℋ) (hK : IsCompact K) :
    {γ : SurfaceGroup g s | (linOf (ρ γ) '' K ∩ K).Nonempty}.Finite := by
  have h1 : ∀ γ ∈ ρ.range, linearPart γ = 1 → γ = 1 := by
    rintro _ ⟨x, rfl⟩ hx
    rw [h.faithful (a₁ := x) (a₂ := 1) (hx.trans (map_one _).symm), map_one]
  have h2 : DiscreteTopology (ρ.range.map linearPart) := by rw [MonoidHom.map_range]; exact h.discrete
  refine Set.Finite.of_finite_image (f := ρ) ((finite_linOf_image_inter h1 h2 hKH hK).subset ?_)
    (Injective.of_comp (f := linearPart) h.faithful).injOn
  rintro _ ⟨γ, hγ, rfl⟩
  exact ⟨⟨γ, rfl⟩, hγ⟩

/-- **The vectors of bounded height in the orbit of `uⱼ` are finitely many.** The unipotent `ρ_L(γcⱼγ⁻¹)` moves `(1, 0)` by an amount that the height of
`ρ_L(γ)uⱼ` bounds, and it gives `ρ_L(γ)uⱼ` back. -/
theorem finite_orbit_le (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (j : Fin s) (T : ℝ) :
    ((fun γ => linOf (ρ γ) (u j)) '' {γ | (linOf (ρ γ) (u j)).1 ≤ T}).Finite := by
  classical
  obtain ⟨k, hk, hkx⟩ := exists_minkB_fix (linOf_mem (ρ (SurfaceGroup.c j))) (hu.ne_zero j) (hu.null j) (hu.fix j)
  set G := {γ : SurfaceGroup g s | (linOf (ρ γ) (u j)).1 ≤ T}
  let f : SurfaceGroup g s → SurfaceGroup g s := fun γ => γ * SurfaceGroup.c j * γ⁻¹
  have hK := isCompact_hyperboloid_le basePt_mem (2 * (k * T ^ 2))
  have h1 : (f '' G).Finite := by
    refine (finite_image_inter h (fun x hx => hx.1) hK).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hv := (hu.lin j γ).2
    have e : minkB basePt (linOf (ρ (f γ)) basePt) = -1 - k * (linOf (ρ γ) (u j)).1 ^ 2 := by
      have e1 : linOf (ρ (f γ)) basePt = linOf (ρ γ) (linOf (ρ (SurfaceGroup.c j)) (linOf (ρ γ⁻¹) basePt)) := by rw [← lin_mul, ← lin_mul]
      have e2 := lin_lin_inv (ρ := ρ) γ basePt
      have e3 : minkB (linOf (ρ γ⁻¹) basePt) (u j) = -(linOf (ρ γ) (u j)).1 := by
        rw [← minkB_basePt, ← minkB_linOf (ρ γ), e2]
      have e4 : 𝐐 (linOf (ρ γ⁻¹) basePt) = -1 := (lorentz.minkQ_apply (linOf_mem _) basePt).trans (minkQ_of_mem basePt_mem)
      conv_lhs => rw [e1, ← e2]
      rw [minkB_linOf, lin_inv_lin, hkx, e3, e4]; ring
    have h0 : 0 ≤ 2 * (k * T ^ 2) := by positivity
    refine ⟨linOf (ρ (f γ)) basePt, ⟨basePt, ⟨basePt_mem, ?_⟩, rfl⟩, linOf_mem_hyperboloid _ basePt_mem, ?_⟩
    · rw [sub_self]; simpa [Causal.Flat.minkQ] using h0
    · rw [minkQ_sub_eq, minkQ_of_mem basePt_mem, minkQ_of_mem (linOf_mem_hyperboloid _ basePt_mem), minkB_comm, e]
      have h2 : (linOf (ρ γ) (u j)).1 ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hv.le hγ 2
      nlinarith [mul_le_mul_of_nonneg_left h2 hk]
  refine (h1.image fun x => linOf (ρ (invFunOn f G x)) (u j)).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  refine ⟨f γ, ⟨γ, hγ, rfl⟩, ?_⟩
  have h2 : f (invFunOn f G (f γ)) = f γ := invFunOn_eq ⟨γ, hγ, rfl⟩
  set γ' := invFunOn f G (f γ)
  show linOf (ρ γ') (u j) = linOf (ρ γ) (u j)
  rw [lin_eq_lin_iff hgs h.faithful hu]
  refine ⟨rfl, (commute_c_iff hgs).1 ?_⟩
  have h3 : γ' * SurfaceGroup.c j * γ'⁻¹ = γ * SurfaceGroup.c j * γ⁻¹ := h2
  show SurfaceGroup.c j * (γ'⁻¹ * γ) = γ'⁻¹ * γ * SurfaceGroup.c j
  calc SurfaceGroup.c j * (γ'⁻¹ * γ) = γ'⁻¹ * (γ' * SurfaceGroup.c j * γ'⁻¹) * γ := by group
    _ = γ'⁻¹ * γ * SurfaceGroup.c j := by rw [h3]; group

/-- **The orbits together**: finitely many vectors of bounded height. -/
theorem finite_cuspVecs_le (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (T : ℝ) :
    {v ∈ cuspVecs ρ u | v.1 ≤ T}.Finite := by
  refine (finite_iUnion fun j => finite_orbit_le hgs h hu j T).subset ?_
  rintro _ ⟨⟨j, γ, rfl⟩, hv⟩
  exact mem_iUnion.2 ⟨j, γ, hv, rfl⟩

/-- **The orbits do not accumulate at `0`**: their heights are at least some `m > 0`. -/
theorem exists_le_fst (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) : ∃ m > 0, ∀ v ∈ cuspVecs ρ u, m ≤ v.1 := by
  have hF := finite_cuspVecs_le hgs h hu 1
  rcases {v ∈ cuspVecs ρ u | v.1 ≤ 1}.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_pos, fun v hv => le_of_not_ge fun h1 => (h0 ▸ (⟨hv, h1⟩ : v ∈ {v ∈ cuspVecs ρ u | v.1 ≤ 1}) : v ∈ (∅ : Set 𝕄))⟩
  · obtain ⟨w, hw, hmin⟩ := exists_min_image _ (fun v : 𝕄 => v.1) hF h0
    exact ⟨w.1, (hu.of_mem hw.1).2, fun v hv => (le_total v.1 1).elim (fun h1 => hmin v ⟨hv, h1⟩) hw.2.trans⟩

/-- **Discreteness**: a compact part of `𝕄` contains finitely many vectors of the orbits. -/
theorem finite_cuspVecs_inter (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) {K : Set 𝕄} (hK : IsCompact K) :
    (cuspVecs ρ u ∩ K).Finite := by
  obtain ⟨T, hT⟩ := (hK.image (continuous_fst (X := ℝ) (Y := EuclideanSpace ℝ (Fin 2)))).bddAbove
  exact (finite_cuspVecs_le hgs h hu T).subset fun v hv => ⟨hv.1, hT ⟨v, hv.2, rfl⟩⟩

/-- **The orbits of the `uⱼ` are a closed discrete part of `𝕄`**, without `0`. -/
theorem orbit_null_discrete (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    IsClosed (cuspVecs ρ u) ∧ IsDiscrete (cuspVecs ρ u) ∧ (0 : 𝕄) ∉ cuspVecs ρ u := by
  have h1 : IsClosed (cuspVecs ρ u) ∧ IsDiscrete (cuspVecs ρ u) := by
    rw [isClosed_and_discrete_iff]
    intro x
    obtain ⟨K, hK, hx⟩ := exists_compact_mem_nhds x
    have hF := finite_cuspVecs_inter hgs h hu hK
    rw [disjoint_principal_right]
    have h2 : ((cuspVecs ρ u ∩ K) \ {x})ᶜ ∈ 𝓝 x := (hF.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds hx, self_mem_nhdsWithin] with y h3 h4 h5 h6
    exact h3 ⟨⟨h6, h4⟩, h5⟩
  exact ⟨h1.1, h1.2, fun h0 => lt_irrefl _ (hu.of_mem h0).2⟩

/-! ## § 4 Local finiteness of the horoballs -/

/-- `(x₀ − ‖x⃗‖) v₀ ≤ −⟨x, v⟩` for `v` light-like and future. -/
theorem mul_fst_le {x v : 𝕄} (hv : 𝐐 v = 0) (hv0 : 0 < v.1) : (x.1 - ‖x.2‖) * v.1 ≤ -minkB x v := by
  have h1 : ‖v.2‖ = v.1 := by
    have h2 : ‖v.2‖ ^ 2 = v.1 ^ 2 := by have : -v.1 ^ 2 + ‖v.2‖ ^ 2 = 0 := hv; linarith
    exact (pow_left_inj₀ (norm_nonneg _) hv0.le two_ne_zero).1 h2
  have h2 := real_inner_le_norm x.2 v.2
  rw [h1] at h2
  rw [minkB]; linarith

/-- **Local finiteness**: for `K` compact in `I⁺(0)`, so for `K` compact in `ℋ`, finitely many vectors `v` of the orbits have `−⟨x, v⟩ ≤ t` at a point `x` of `K`. -/
theorem finite_pairing_le (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) {K : Set 𝕄} (hK : IsCompact K)
    (hKt : ∀ x ∈ K, IsFutureTimelike x) (t : ℝ) : {v ∈ cuspVecs ρ u | ∃ x ∈ K, -minkB x v ≤ t}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne (f := fun x : 𝕄 => x.1 - ‖x.2‖) (by fun_prop)
  have hε : 0 < y.1 - ‖y.2‖ := sub_pos.2 (norm_snd_lt_fst (hKt y hy))
  refine (finite_cuspVecs_le hgs h hu (t / (y.1 - ‖y.2‖))).subset ?_
  rintro v ⟨hv, x, hx, hxv⟩
  obtain ⟨h1, h2⟩ := hu.of_mem hv
  refine ⟨hv, ?_⟩
  rw [le_div_iff₀ hε]
  have h3 : y.1 - ‖y.2‖ ≤ x.1 - ‖x.2‖ := hmin hx
  nlinarith [mul_fst_le (x := x) h1 h2, mul_le_mul_of_nonneg_right h3 h2.le]

/-- **Local finiteness, near a point** of `I⁺(0)`: the form for « a sum over the orbits is smooth ». -/
theorem exists_nhds_finite (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) {x : 𝕄} (hx : IsFutureTimelike x) (t : ℝ) :
    ∃ U ∈ 𝓝 x, {v ∈ cuspVecs ρ u | ∃ y ∈ U, -minkB y v ≤ t}.Finite := by
  have ho : IsOpen {y : 𝕄 | IsFutureTimelike y} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt Causal.Flat.continuous_minkQ continuous_const)
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset ho hx
  exact ⟨K, mem_interior_iff_mem_nhds.1 hxK, finite_pairing_le hgs h hu hK hKs t⟩

/-! ## § 5 The pairings are bounded below -/

/-- **One turn around `u`**: for `A ≠ 1` that fixes the light-like future `u` there is `M` such that each causal `v` with `r = −⟨v, u⟩ > 0` is brought by a
power of `A` to a vector of height at most `M(r − ⟨v, v⟩/r)`. For `v` light-like this is `Mr`. -/
theorem exists_zpow_fst_le {A : 𝕄 ≃ₗ[ℝ] 𝕄} {u : 𝕄} (hA : A ∈ lorentz 2) (hA1 : A ≠ 1) (hu0 : 0 < u.1) (hq : 𝐐 u = 0) (hAu : A u = u) :
    ∃ M > 0, ∀ v, 𝐐 v ≤ 0 → 0 < -minkB v u → ∃ n : ℤ, ((A ^ n) v).1 ≤ M * (-minkB v u + -𝐐 v / -minkB v u) := by
  obtain ⟨e, w, F⟩ := exists_isNullFrame2 (ne_zero_of_fst_pos hu0) hq
  have N := F.isNullRot2_of_fix hA hAu
  set a := -minkB (A e) w
  have ha0 : a ≠ 0 := fun h0 => hA1 (by rw [h0] at N; exact N.eq_one F)
  have hAe : ∀ v, minkB (A v) e = minkB v e + a * -minkB v u := fun v => by
    conv_lhs => rw [F.expand v]
    rw [map_add, map_add, map_smul, map_smul, map_smul, N.hu, N.he, N.hw]
    simp only [minkB_add_left, minkB_smul_left, F.ue, F.ee, F.we]; ring
  have hAu' : ∀ v, minkB (A v) u = minkB v u := fun v => by conv_lhs => rw [← hAu]
                                                            exact lorentz.minkB_apply hA v u
  -- the coordinates of `Aⁿv`
  have hn : ∀ n : ℤ, ∀ v, minkB ((A ^ n) v) e = minkB v e + n * (a * -minkB v u) := by
    intro n
    induction n using Int.induction_on with
    | zero => intro v; rw [zpow_zero]; simp
    | succ n ih =>
      intro v
      rw [zpow_add_one]
      show minkB ((A ^ (n : ℤ)) (A v)) e = _
      rw [ih, hAe, hAu']; push_cast; ring
    | pred n ih =>
      intro v
      obtain ⟨v, rfl⟩ := A.surjective v
      have : (A ^ (-(n : ℤ) - 1)) (A v) = (A ^ (-(n : ℤ))) v := by
        conv_rhs => rw [← sub_add_cancel (-(n : ℤ)) 1, zpow_add_one]
        rfl
      rw [this, ih, hAe, hAu']; push_cast; ring
  have hmem : ∀ n : ℤ, A ^ n ∈ lorentz 2 := fun n => (lorentz 2).zpow_mem hA n
  have hnu : ∀ n : ℤ, (A ^ n) u = u := fun n => by
    let S : Subgroup (𝕄 ≃ₗ[ℝ] 𝕄) := MulAction.stabilizer _ u
    exact S.zpow_mem (show A ∈ S from hAu) n
  refine ⟨(a ^ 2 + 1) * u.1 + |a| * |e.1| + |w.1|, by positivity, fun v hv hr => ?_⟩
  set r := -minkB v u with hrdef
  have har : a * r ≠ 0 := mul_ne_zero ha0 hr.ne'
  set q := minkB v e / (a * r)
  refine ⟨-round q, ?_⟩
  set z := (A ^ (-round q)) v with hz
  have h1 : minkB z e = (q - round q) * (a * r) := by
    rw [hz, hn, sub_mul, div_mul_cancel₀ _ har]; push_cast; ring
  have h2 : -minkB z u = r := by rw [hrdef, hz]; conv_lhs => rw [← hnu (-round q)]
                                 rw [lorentz.minkB_apply (hmem _)]
  have h3 : 𝐐 z = 𝐐 v := lorentz.minkQ_apply (hmem _) v
  have h4 : |minkB z e| ≤ |a| * r := by
    rw [h1, abs_mul, abs_mul, abs_of_pos hr]
    have := abs_sub_round q
    have h5 : 0 ≤ |a| * r := by positivity
    nlinarith
  have h5 : -minkB z w = (minkB z e ^ 2 - 𝐐 v) / (2 * r) := by
    have := F.minkB_eq z z
    rw [← Causal.Flat.minkQ_eq_minkB, h3] at this
    rw [eq_div_iff (by positivity)]
    have h6 : minkB z u = -r := by linarith
    rw [h6] at this; linarith
  have h6 : -minkB z w ≤ a ^ 2 * r + -𝐐 v / r := by
    rw [h5, div_le_iff₀ (by positivity), add_mul, show -𝐐 v / r * (2 * r) = 2 * -𝐐 v by field_simp]
    have h7 : minkB z e ^ 2 ≤ (|a| * r) ^ 2 := sq_le_sq' (abs_le.1 h4).1 (abs_le.1 h4).2
    rw [mul_pow, sq_abs] at h7
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg r)]
  have hx := congrArg Prod.fst (F.expand z)
  have hx' : z.1 = -minkB z w * u.1 + minkB z e * e.1 + -minkB z u * w.1 := hx
  rw [h2] at hx'
  have h8 : minkB z e * e.1 ≤ |a| * r * |e.1| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h4 (abs_nonneg _))
  have h9 : r * w.1 ≤ r * |w.1| := mul_le_mul_of_nonneg_left (le_abs_self _) hr.le
  have h10 : 0 ≤ -𝐐 v / r := div_nonneg (by linarith) hr.le
  have h11 := mul_le_mul_of_nonneg_right h6 hu0.le
  rw [hx']
  have h12 : 0 ≤ (a ^ 2 * u.1 + |a| * |e.1| + |w.1|) * (-𝐐 v / r) := by positivity
  nlinarith [mul_nonneg hu0.le hr.le]

/-- The pairing of `ρ_L(γ)uᵢ` with `uⱼ` is `0` when `i = j` and `γ ∈ ⟨cⱼ⟩`, and only then. -/
theorem pairing_eq_zero_iff (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hf : Injective (linearPart.comp ρ)) (hu : IsCuspVec ρ u) {γ : SurfaceGroup g s} :
    minkB (linOf (ρ γ) (u i)) (u j) = 0 ↔ i = j ∧ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := hu.lin i γ
    obtain ⟨l, hl⟩ := eq_smul_of_minkB_eq_zero (hu.null j) (hu.fst_pos j) ⟨h2.le, h1.le⟩ h
    exact eq_and_mem_zpowers hgs hf hu hl
  · rintro ⟨rfl, h⟩
    rw [(lin_eq_self_iff hgs hf hu).2 h, ← Causal.Flat.minkQ_eq_minkB, hu.null]

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ m > 0, ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min f
    exact ⟨f i, hf i, hi⟩

/-- **The pairings are bounded below**: there is one `m > 0` with `−⟨ρ_L(γ)uᵢ, uⱼ⟩ ≥ m` for all `i`, `j`, `γ`, except when `i = j` and `γ ∈ ⟨cⱼ⟩`, where it is `0`. -/
theorem exists_pairing_bound (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    ∃ m > 0, ∀ (i j : Fin s) (γ : SurfaceGroup g s), ¬(i = j ∧ γ ∈ Subgroup.zpowers (SurfaceGroup.c j)) → m ≤ -minkB (linOf (ρ γ) (u i)) (u j) := by
  obtain ⟨l, hl, hle⟩ := exists_le_fst hgs h hu
  choose M hM hMv using fun j => exists_zpow_fst_le (linOf_mem (ρ (SurfaceGroup.c j)))
    (exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)).1 (hu.fst_pos j) (hu.null j) (hu.fix j)
  obtain ⟨m, hm, hmj⟩ := exists_pos_le (fun j => l / M j) fun j => div_pos hl (hM j)
  refine ⟨m, hm, fun i j γ hn => (hmj j).trans ?_⟩
  obtain ⟨h1, h2⟩ := hu.lin i γ
  have h3 : 0 < -minkB (linOf (ρ γ) (u i)) (u j) :=
    lt_of_le_of_ne (neg_minkB_nonneg (hu.null j) (hu.fst_pos j) ⟨h2.le, h1.le⟩) fun h0 =>
      hn ((pairing_eq_zero_iff hgs h.faithful hu).1 (by linarith))
  obtain ⟨n, h4⟩ := hMv j _ h1.le h3
  rw [h1, neg_zero, zero_div, add_zero, ← linOf_zpow, ← map_zpow, ← lin_mul] at h4
  rw [div_le_iff₀ (hM j), mul_comm]
  exact (hle _ ⟨i, _, rfl⟩).trans h4

/-- The same for two vectors of the orbits: `−⟨v, v'⟩ ≥ m` for `v ≠ v'`. -/
theorem exists_pairing_bound_vecs (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    ∃ m > 0, ∀ v ∈ cuspVecs ρ u, ∀ v' ∈ cuspVecs ρ u, v ≠ v' → m ≤ -minkB v v' := by
  obtain ⟨m, hm, hb⟩ := exists_pairing_bound hgs h hu
  refine ⟨m, hm, ?_⟩
  rintro _ ⟨i, γ, rfl⟩ _ ⟨j, γ', rfl⟩ hne
  have h1 : minkB (linOf (ρ γ) (u i)) (linOf (ρ γ') (u j)) = minkB (linOf (ρ (γ'⁻¹ * γ)) (u i)) (u j) := by
    conv_rhs => rw [← minkB_linOf (ρ γ'), lin_mul, lin_lin_inv]
  rw [h1]
  refine hb i j _ fun h2 => hne ((lin_eq_lin_iff hgs h.faithful hu).2 ⟨h2.1, ?_⟩)
  have := Subgroup.inv_mem _ h2.2
  rwa [mul_inv_rev, inv_inv] at this

/-! ## § 6 The horoballs -/

/-- `−⟨u, v⟩ ≤ 2⟨x, u⟩⟨x, v⟩` for `x ∈ ℋ` and `u`, `v` future light-like. -/
theorem neg_minkB_le {x u v : 𝕄} (hx : x ∈ ℋ) (hu : 𝐐 u = 0) (hu0 : 0 < u.1) (hv : 𝐐 v = 0) (hv0 : 0 < v.1) :
    0 < -minkB x u ∧ 0 < -minkB x v ∧ -minkB u v ≤ 2 * (-minkB x u * -minkB x v) := by
  have hF := isFutureTimelike_of_mem hx
  have hx := minkQ_of_mem hx
  have ha0 := minkB_neg_of_isFutureTimelike hF (⟨hu0.le, hu.le⟩ : IsFutureCausal u) (ne_zero_of_fst_pos hu0)
  have hb0 := minkB_neg_of_isFutureTimelike hF (⟨hv0.le, hv.le⟩ : IsFutureCausal v) (ne_zero_of_fst_pos hv0)
  set a := minkB x u with ha
  set b := minkB x v with hb
  have h4 := mul_pos_of_neg_of_neg ha0 hb0
  -- `y = bu + av + 2abx` is orthogonal to `x`, so `⟨y, y⟩ ≥ 0`
  have h1 : minkB x (b • u + a • v + (2 * a * b) • x) = 0 := by
    rw [minkB_add_right, minkB_add_right, minkB_smul_right, minkB_smul_right, minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hx, ← ha, ← hb]; ring
  have h2 : 𝐐 (b • u + a • v + (2 * a * b) • x) = 2 * (a * b) * (minkB u v + 2 * (a * b)) := by
    rw [minkQ_add, minkQ_add, minkQ_smul, minkQ_smul, minkQ_smul, hu, hv, hx, minkB_add_left, minkB_smul_left, minkB_smul_left, minkB_smul_right,
      minkB_smul_right, minkB_smul_right, minkB_smul_left a v x, minkB_comm u x, minkB_comm v x, ← ha, ← hb]; ring
  have h3 := minkQ_nonneg_of_orth_timelike (u := x) (by rw [hx]; norm_num) h1
  rw [h2] at h3
  refine ⟨by linarith, by linarith, ?_⟩
  have h5 := nonneg_of_mul_nonneg_right h3 (by linarith)
  linarith

/-- **Disjoint horoballs**: with the bound `m` of the pairings and `2tt' ≤ m`, no `x ∈ ℋ` has `−⟨x, v⟩ < t` and `−⟨x, v'⟩ ≤ t'` for `v ≠ v'` in the orbits. -/
theorem eq_of_mem_horoballs (hu : IsCuspVec ρ u) {m t t' : ℝ} (hb : ∀ v ∈ cuspVecs ρ u, ∀ v' ∈ cuspVecs ρ u, v ≠ v' → m ≤ -minkB v v')
    (ht : 2 * (t * t') ≤ m) {x v v' : 𝕄} (hx : x ∈ ℋ) (hv : v ∈ cuspVecs ρ u) (hv' : v' ∈ cuspVecs ρ u) (h1 : -minkB x v < t) (h2 : -minkB x v' ≤ t') :
    v = v' := by
  by_contra hne
  obtain ⟨h3, h4⟩ := hu.of_mem hv
  obtain ⟨h5, h6⟩ := hu.of_mem hv'
  obtain ⟨h7, h8, h9⟩ := neg_minkB_le hx h3 h4 h5 h6
  have h10 := hb v hv v' hv' hne
  have h11 : -minkB x v * -minkB x v' < t * t' := mul_lt_mul h1 h2 h8 (h7.trans h1).le
  linarith

/-- **The horoballs of the cusps**, for one `t₀ > 0`.
(1) If `x` is in the horoball `−⟨·, uᵢ⟩ < t₀` and `ρ_L(γ)x` in the horoball `−⟨·, uⱼ⟩ < t₀`, then `i = j` and `γ ∈ ⟨cⱼ⟩`.
(2) In the horoball `< t₀` of `uⱼ`, no other vector `v` of the orbits has `−⟨x, v⟩ ≤ T`; `T` is given first. -/
theorem exists_horoballs (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (T : ℝ) :
    ∃ t₀ > 0, ∀ t ≤ t₀, (∀ (i j : Fin s) (γ : SurfaceGroup g s), ∀ x ∈ ℋ, -minkB x (u i) < t → -minkB (linOf (ρ γ) x) (u j) < t →
        i = j ∧ γ ∈ Subgroup.zpowers (SurfaceGroup.c j)) ∧
      ∀ (j : Fin s), ∀ x ∈ ℋ, -minkB x (u j) < t → ∀ v ∈ cuspVecs ρ u, -minkB x v ≤ T → v = u j := by
  obtain ⟨m, hm, hb⟩ := exists_pairing_bound_vecs hgs h hu
  set T' := max T 1
  have hT' : 1 ≤ T' := le_max_right _ _
  refine ⟨min 1 (m / (2 * T')), by positivity, fun t ht => ?_⟩
  have ht1 : t ≤ 1 := ht.trans (min_le_left _ _)
  have ht2 : 2 * (t * T') ≤ m := by
    have := (le_div_iff₀ (by positivity)).1 (ht.trans (min_le_right _ _)); linarith
  refine ⟨fun i j γ x hx h1 h2 => ?_, fun j x hx h1 v hv h2 => ?_⟩
  · have e := eq_of_mem_horoballs hu hb ht2 (linOf_mem_hyperboloid (ρ γ) hx) (v := linOf (ρ γ) (u i)) (v' := u j) ⟨i, γ, rfl⟩ (mem_cuspVecs j)
      (by rwa [minkB_linOf]) (h2.le.trans (ht1.trans hT'))
    exact eq_and_mem_zpowers hgs h.faithful hu (t := 1) (by rw [e, one_smul])
  · exact (eq_of_mem_horoballs hu hb ht2 hx (mem_cuspVecs j) hv h1 (h2.trans (le_max_left _ _))).symm

/-! ### The forms on `Γ = ρ(π₁) ⊆ Isom₀(𝕄)`, for the cusps of the surface `S_κ` -/

theorem mem_zpowers_range_iff (hf : Injective (linearPart.comp ρ)) {γ : SurfaceGroup g s} :
    ρ γ ∈ Subgroup.zpowers (ρ (SurfaceGroup.c j)) ↔ γ ∈ Subgroup.zpowers (SurfaceGroup.c j) := by
  rw [Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
  refine exists_congr fun n => ?_
  rw [← map_zpow]
  exact (Injective.of_comp (f := linearPart) hf).eq_iff

/-- **What the cusps of `S_κ` ask of `Γ`**, one `t₀ > 0` for all of them, and each smaller `t`:
(a) an element of `Γ` that is not a power of `ρ(cⱼ)` has `2t² ≤ −⟨L(γ)uⱼ, uⱼ⟩`;
(b) an element of `Γ` that takes a point of the horoball `< t` of `uⱼ` in that horoball is a power of `ρ(cⱼ)`;
(c) for `i ≠ j` no element of `Γ` takes a point of the horoball `< t` of `uᵢ` in the horoball `< t` of `uⱼ`. -/
theorem exists_range_horoballs (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    ∃ t₀ > 0, ∀ t, 0 < t → t ≤ t₀ →
      (∀ j, ∀ γ ∈ ρ.range, γ ∉ Subgroup.zpowers (ρ (SurfaceGroup.c j)) → 2 * (t * t) ≤ -minkB (linOf γ (u j)) (u j)) ∧
      (∀ j, ∀ γ ∈ ρ.range, ∀ x ∈ ℋ, -minkB x (u j) < t → -minkB (linOf γ x) (u j) < t → γ ∈ Subgroup.zpowers (ρ (SurfaceGroup.c j))) ∧
      ∀ i j, i ≠ j → ∀ γ ∈ ρ.range, ∀ x ∈ ℋ, -minkB x (u i) < t → t ≤ -minkB (linOf γ x) (u j) := by
  obtain ⟨t₀, ht₀, H⟩ := exists_horoballs hgs h hu 1
  obtain ⟨m, hm, hb⟩ := exists_pairing_bound hgs h hu
  refine ⟨min t₀ (min 1 (m / 2)), by positivity, fun t ht0 ht => ⟨?_, ?_, ?_⟩⟩
  · rintro j _ ⟨γ, rfl⟩ hγ
    have h1 : t ≤ 1 := ht.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : t ≤ m / 2 := ht.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := hb j j γ fun h0 => hγ ((mem_zpowers_range_iff h.faithful).2 h0.2)
    nlinarith
  · rintro j _ ⟨γ, rfl⟩ x hx h1 h2
    exact (mem_zpowers_range_iff h.faithful).2 ((H t (ht.trans (min_le_left _ _))).1 j j γ x hx h1 h2).2
  · rintro i j hij _ ⟨γ, rfl⟩ x hx h1
    by_contra h2
    exact hij ((H t (ht.trans (min_le_left _ _))).1 i j γ x hx h1 (not_le.1 h2)).1

/-- **A band of the horoball of `uⱼ` is compact modulo `⟨cⱼ⟩`**: `{x ∈ ℋ : t₁ ≤ −⟨x, uⱼ⟩ ≤ t₂}`, `t₁ > 0`. -/
theorem exists_compact_period (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) (j : Fin s) {t₁ : ℝ} (ht₁ : 0 < t₁) (t₂ : ℝ) :
    ∃ K ⊆ ℋ, IsCompact K ∧ ∀ x ∈ ℋ, t₁ ≤ -minkB x (u j) → -minkB x (u j) ≤ t₂ →
      ∃ n : ℤ, linOf (ρ (SurfaceGroup.c j ^ n)) x ∈ K := by
  obtain ⟨M, hM, hMv⟩ := exists_zpow_fst_le (linOf_mem (ρ (SurfaceGroup.c j)))
    (exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)).1 (hu.fst_pos j) (hu.null j) (hu.fix j)
  refine ⟨_, fun x hx => hx.1, isCompact_hyperboloid_le basePt_mem (2 * (M * (t₂ + 1 / t₁))), fun x hx h1 h2 => ?_⟩
  have h0 := ht₁.trans_le h1
  obtain ⟨n, hn⟩ := hMv x (by rw [minkQ_of_mem hx]; norm_num) h0
  rw [← linOf_zpow, ← map_zpow, minkQ_of_mem hx, neg_neg] at hn
  refine ⟨n, linOf_mem_hyperboloid _ hx, ?_⟩
  rw [minkQ_sub_eq, minkQ_of_mem basePt_mem, minkQ_of_mem (linOf_mem_hyperboloid _ hx), minkB_comm, minkB_basePt]
  have h3 : 1 / -minkB x (u j) ≤ 1 / t₁ := one_div_le_one_div_of_le ht₁ h1
  have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hM.le
  linarith

/-! ## § 7 The theorem -/

/-- **The light-like vectors of the cusps of an admissible `ρ`**, `2g − 2 + s > 0`. -/
theorem cusp_orbits (hgs : 0 < 2 * (g : ℤ) - 2 + s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    (∀ (j : Fin s) (γ : SurfaceGroup g s), (∃ t : ℝ, linOf (ρ γ) (u j) = t • u j) ↔ γ ∈ Subgroup.zpowers (SurfaceGroup.c j)) ∧
    (∀ i j : Fin s, i ≠ j → ∀ (γ : SurfaceGroup g s) (t : ℝ), linOf (ρ γ) (u i) ≠ t • u j) ∧
    (IsClosed (cuspVecs ρ u) ∧ IsDiscrete (cuspVecs ρ u) ∧ ∃ m > 0, ∀ v ∈ cuspVecs ρ u, m ≤ v.1) ∧
    ∃ m > 0, ∀ (i j : Fin s) (γ : SurfaceGroup g s), ¬(i = j ∧ γ ∈ Subgroup.zpowers (SurfaceGroup.c j)) → m ≤ -minkB (linOf (ρ γ) (u i)) (u j) :=
  ⟨fun _ _ => stabilizer_eq_zpowers hgs h.faithful hu, fun _ _ hij => lin_ne_smul hgs h.faithful hu hij,
    ⟨(orbit_null_discrete hgs h hu).1, (orbit_null_discrete hgs h hu).2.1, exists_le_fst hgs h hu⟩, exists_pairing_bound hgs h hu⟩

/-! ## § 8 Instances -/

/-- **The hypotheses hold at once**, `(g, s) = (0, 3)`, the representation of level 2. -/
theorem instance_level_two : 0 < 2 * ((0 : ℕ) : ℤ) - 2 + (3 : ℕ) ∧ IsAdmissible LevelTwo.rep ∧ ∃ u, IsCuspVec LevelTwo.rep u :=
  ⟨by norm_num, LevelTwo.isAdmissible_rep.1, exists_isCuspVec LevelTwo.isAdmissible_rep.1⟩

/-- The cyclic subgroup `⟨c₁⟩` of the group `(0, 3)`, as the group `(0, 2)`. -/
theorem exists_hom_zero_two : ∃ φ : SurfaceGroup 0 2 →* SurfaceGroup 0 3, Injective φ ∧
    ∀ j, φ (SurfaceGroup.c j) = SurfaceGroup.c 0 ∨ φ (SurfaceGroup.c j) = (SurfaceGroup.c 0)⁻¹ := by
  have hc : (SurfaceGroup.c 1 : SurfaceGroup 0 2) = (SurfaceGroup.c 0)⁻¹ := by rw [c_eq_inv_zero_two.1, inv_inv]
  obtain ⟨ψ, hψ, -⟩ := SurfaceGroup.exists_toInt (g := 0) (show (0 : Fin 2) ≠ 1 by decide)
  have h1 : (zpowersHom (SurfaceGroup 0 2) (SurfaceGroup.c 0)) (ψ (SurfaceGroup.c 0)) = SurfaceGroup.c 0 := by
    rw [hψ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hid : (zpowersHom (SurfaceGroup 0 2) (SurfaceGroup.c 0)).comp ψ = MonoidHom.id _ := by
    refine SurfaceGroup.hom_ext (fun i => i.elim0) (fun i => i.elim0) fun j => ?_
    rw [MonoidHom.comp_apply, MonoidHom.id_apply]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact h1
    · rw [hc, map_inv, map_inv, h1]
  have hpow : ∀ x : SurfaceGroup 0 2, SurfaceGroup.c 0 ^ (ψ x).toAdd = x := fun x => DFunLike.congr_fun hid x
  have h2 : (zpowersHom (SurfaceGroup 0 3) (SurfaceGroup.c 0)) (ψ (SurfaceGroup.c 0)) = SurfaceGroup.c 0 := by
    rw [hψ, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  refine ⟨(zpowersHom (SurfaceGroup 0 3) (SurfaceGroup.c 0)).comp ψ, (injective_iff_map_eq_one _).2 fun x hx => ?_, fun j => ?_⟩
  · rw [MonoidHom.comp_apply, zpowersHom_apply, SurfaceGroup.c_zpow_eq_one_iff (by norm_num)] at hx
    rw [← hpow x, hx, zpow_zero]
  · rw [MonoidHom.comp_apply]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact Or.inl h2
    · right; rw [hc, map_inv, map_inv, h2]

/-- An admissible representation of the group `(0, 2)`, cyclic. -/
theorem exists_isAdmissible_zero_two : ∃ ρ : SurfaceGroup 0 2 →* isom 2, IsAdmissible ρ := by
  obtain ⟨φ, hφ, hj⟩ := exists_hom_zero_two
  have H := LevelTwo.isAdmissible_rep.1
  generalize LevelTwo.rep = σ at H
  have h1 := HolonomyPrinted.parabolic_tangent_inv (H.parabolic 0) (H.tangent 0)
  have hj' : ∀ j : Fin 2, IsParabolic (linOf ((σ.comp φ) (SurfaceGroup.c j))) ∧ IsTangentTranslation ((σ.comp φ) (SurfaceGroup.c j)) := fun j => by
    rw [MonoidHom.comp_apply]
    rcases hj j with h | h <;> rw [h]
    · exact ⟨H.parabolic 0, H.tangent 0⟩
    · rw [map_inv]; exact h1
  refine ⟨σ.comp φ, H.faithful.comp hφ, ?_, fun j => (hj' j).1, fun j => (hj' j).2⟩
  refine DiscreteTopology.of_subset (s := ((linearPart.comp σ).range : Set (lorentz 2))) H.discrete ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨φ x, rfl⟩

/-- **The bound `2g − 2 + s > 0` is needed**: for `(g, s) = (0, 2)` there is an admissible `ρ`, and for each one `u₂` is a multiple of `u₁`. -/
theorem exists_zero_two : (∃ ρ : SurfaceGroup 0 2 →* isom 2, IsAdmissible ρ) ∧
    ∀ (ρ : SurfaceGroup 0 2 →* isom 2) (u : Fin 2 → 𝕄), IsAdmissible ρ → IsCuspVec ρ u → ∃ t : ℝ, linOf (ρ 1) (u 1) = t • u 0 := by
  have hc : (SurfaceGroup.c 1 : SurfaceGroup 0 2) = (SurfaceGroup.c 0)⁻¹ := by rw [c_eq_inv_zero_two.1, inv_inv]
  refine ⟨exists_isAdmissible_zero_two, ?_⟩
  · intro ρ u h hu
    have h1 : linOf (ρ (SurfaceGroup.c 0)) (u 1) = u 1 := by
      conv_lhs => rw [← hu.fix 1, hc]
      exact lin_lin_inv _ _
    obtain ⟨w, -, -, hl⟩ := exists_fixedLine_of_isParabolic (linOf_mem _) (h.parabolic 0)
    obtain ⟨a, ha⟩ := (hl _).1 (hu.fix 0)
    obtain ⟨b, hb⟩ := (hl _).1 h1
    have ha0 : a ≠ 0 := by rintro rfl; exact hu.ne_zero 0 (by rw [ha, zero_smul])
    exact ⟨b / a, by rw [lin_one, ha, hb, smul_smul, div_mul_cancel₀ _ ha0]⟩

end CuspOrbits

end GX
