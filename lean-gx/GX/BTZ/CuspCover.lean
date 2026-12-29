import GX.BTZ.SignedCount
import GX.BTZ.CuspOrbits

/-!
# The horoballs of the cusps of an admissible representation cover the hyperbolic plane, and its parabolic generators turn in one sense

Target `T-btz-surj-cusp-cover` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 9, the part with the signed count).
`papers/btz/legacy/labeled/BTZ_1.tex`, § 4.1, § 4.2. 0 `sorry`, standard axioms, no cited input. **No row is marked**: this is one step of `btzprop:surjective`
(l.1250).

> The marked representation $\rho_L : \Gamma\rightarrow \GG$ is thus the holonomy of a unique marked finite volume complete hyperbolic surface with exactly $s$ cusps
> (l.1159)

> Let $\mathcal T:= \left(T_i\right)_{i\in \lsem 1,n\rsem}$ be an ideal triangulation of $\rho_L\backslash \mathbb K$ (l.1190)

L.1159 has no reference for this, and Troyanov–Hulin for what follows from it; l.1190 takes a triangulation of that surface. What the construction of l.1190–1250 needs of
them is proved here, with no surface, no area and no triangulation.

## Results

`ρ` is admissible (`GX.BTZAdm.IsAdmissible`), `s ≥ 1`, `2g − 2 + s > 0`, and `uⱼ` is a future light-like vector fixed by `ρ_L(cⱼ)` (`GX.CuspOrbits.IsCuspVec`).

* `exists_cusp_cover`: there is `t` such that each `x ∈ ℋ` has `−⟨x, ρ_L(γ)uⱼ⟩ ≤ t` for some `γ` and `j`: the horoballs of the cusps cover `ℋ`.
* `same_direction`: all the `ρ_L(cⱼ)` turn in the direct sense, or all in the other (`GX.BTZAdm.IsDirect`, `GX.BTZAdm.IsOpposite`). Both are `cusp_cover`.
* `exists_degree_fan`: the same for a closed word in any group with a representation in `SO₀(1, 2)`, from three facts: properness on `ℋ`, the orbits of the `uⱼ` do not
  accumulate at `0`, their pairings are bounded below. `sidePairing_relator`: the triangles, and how their sides cancel.
* `instance_level_two`: the hypotheses at once, `(g, s) = (0, 3)`, `GX.BTZAdm.LevelTwo.rep`.

## The proof

The relator `∏[aᵢ, bᵢ]∏cⱼ`, of `N = 4g + s` letters, is a closed polygon `o, w₁o, …, w_N o = o`. Its fan is the family of the triangles `(o, w_k o, w_{k+1} o)`; on each side
`cⱼ` one more is put, `(cⱼo, o, uⱼ)`. Modulo `Γ` the sides cancel in pairs: those at `o` one with the next, that of a letter with that of its inverse, that of `cⱼ` with the
added triangle, and the two sides at `uⱼ` by `cⱼ`. So the signed number `d` of the triangles of the family over a point does not depend on the point
(`GX.SignedCount.exists_degree_orbit`). In a small horoball of `uⱼ` only the translates of the `j`-th added triangle by `⟨cⱼ⟩` are left (`exists_deep_mem`), and they count for
`1` or `−1`, by the sense in which `ρ_L(cⱼ)` turns (`GX.SignedCount.strip_count`). So the senses agree; and `d ≠ 0`, so the triangles cover `ℋ`. On a triangle `−⟨x, uⱼ⟩` is
bounded: a vertex in `ℋ` has a coefficient at most `1` (`coeff_le_one`), and `⟨uⱼ, uⱼ⟩ = 0`.

## Hypothesis checklist

| the title | here |
|---|---|
| `ρ` admissible | ✓ `IsAdmissible ρ`; the tangency of `τ(cⱼ)` is used nowhere |
| `2g − 2 + s > 0` | ✓ carried. By hand, needed: for `(0, 2)` an admissible `ρ` exists (`GX.CuspOrbits.exists_isAdmissible_zero_two`); there `c₂ = c₁⁻¹`, so the senses differ, and all the horoballs are at one light-like line and do not cover |
| `s ≥ 1` | ✓ carried. For `s = 0` there is no horoball, and « one sense » is empty |
| `uⱼ` | ✓ any choice, `t` depends on it; `same_direction` has no `u` |

## SCOPE (disclosed)

* (a) That the area of `Γ∖ℋ` is finite, that it has exactly `s` cusps, and the triangulation of l.1190 are not stated: the covering takes their place.
* (b) `t` is not explicit.
* (c) That `ρ_L` is « the holonomy of a unique marked » surface (l.1159) is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX.CuspCover

open Set Filter Topology BTZAdm SignedCount Causal.Flat
open CuspOrbits (IsCuspVec exists_isCuspVec exists_le_fst exists_pairing_bound)
open Function hiding graph mem_graph
open scoped commutatorElement

/-! ## A. The fan of a closed polygon and its side pairing -/

section Fan

variable {Γ : Type*} [Group Γ] {N s : ℕ}

/-- **The triangles**, `w_k` the product of the first `k` letters: the fan `(o, w_k o, w_{k+1} o)`, `k < N`, and the cusp triangles `(c_j o, o, u_j)`. -/
noncomputable def fan (L : Γ →* lorentz 2) (o : Causal.Minkowski 2) (u : Fin s → Causal.Minkowski 2) (x : Fin N → Γ) (c : Fin s → Γ) :
    Fin N ⊕ Fin s → Fin 3 → Causal.Minkowski 2
  | .inl k => ![o, (L (partialProd x k) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o, (L (partialProd x (k + 1)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o]
  | .inr j => ![(L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o, o, u j]

/-- The outer side of a triangle: the side `(w_k o, w_{k+1} o)` of the polygon, the side `(c_j o, o)` of a cusp triangle. -/
def outer : Fin N ⊕ Fin s → (Fin N ⊕ Fin s) × Fin 3
  | .inl k => (.inl k, 1)
  | .inr j => (.inr j, 0)

/-- The pairing of the sides: `r` moves the triangles of the fan by one, for the sides at `o`; `β` pairs the outer sides; the two sides at `u_j` go one to the other. -/
def pairFun (r : Equiv.Perm (Fin N)) (β : Equiv.Perm (Fin N ⊕ Fin s)) : (Fin N ⊕ Fin s) × Fin 3 → (Fin N ⊕ Fin s) × Fin 3
  | (.inl k, 0) => (.inl (r.symm k), 2)
  | (.inl k, 1) => outer (β (.inl k))
  | (.inl k, 2) => (.inl (r k), 0)
  | (.inr j, 0) => outer (β (.inr j))
  | (.inr j, 1) => (.inr j, 2)
  | (.inr j, 2) => (.inr j, 1)

theorem pairFun_outer (r : Equiv.Perm (Fin N)) (β : Equiv.Perm (Fin N ⊕ Fin s)) (t) : pairFun r β (outer t) = outer (β t) := by
  rcases t with k | j <;> rfl

theorem pairFun_pairFun (r : Equiv.Perm (Fin N)) (β : Equiv.Perm (Fin N ⊕ Fin s)) (e) : pairFun r β.symm (pairFun r β e) = e := by
  rcases e with ⟨k | j, i⟩ <;> fin_cases i
  · show pairFun r β.symm (.inl (r.symm k), 2) = _; simp [pairFun]
  · show pairFun r β.symm (outer (β (.inl k))) = _; rw [pairFun_outer, Equiv.symm_apply_apply]; rfl
  · show pairFun r β.symm (.inl (r k), 0) = _; simp [pairFun]
  · show pairFun r β.symm (outer (β (.inr j))) = _; rw [pairFun_outer, Equiv.symm_apply_apply]; rfl
  · rfl
  · rfl

/-- `pairFun` as a permutation. -/
def pairPerm (r : Equiv.Perm (Fin N)) (β : Equiv.Perm (Fin N ⊕ Fin s)) : Equiv.Perm ((Fin N ⊕ Fin s) × Fin 3) where
  toFun := pairFun r β
  invFun := pairFun r β.symm
  left_inv := pairFun_pairFun r β
  right_inv e := by have := pairFun_pairFun r β.symm e; rwa [Equiv.symm_symm] at this

/-- The base point `h` and the letter `y` of the outer side, which goes from `h·o` to `h y·o`. -/
def base (x : Fin N → Γ) (c : Fin s → Γ) : Fin N ⊕ Fin s → Γ
  | .inl k => partialProd x k
  | .inr j => c j

/-- The letter of the outer side, see `base`. -/
def letter (x : Fin N → Γ) (c : Fin s → Γ) : Fin N ⊕ Fin s → Γ
  | .inl k => x k
  | .inr j => (c j)⁻¹

/-- The element of the group that sends a side, reversed, to the side it is paired with. -/
def pairElt (x : Fin N → Γ) (c : Fin s → Γ) (β : Equiv.Perm (Fin N ⊕ Fin s)) : (Fin N ⊕ Fin s) × Fin 3 → Γ
  | (.inl k, 1) => base x c (β (.inl k)) * (letter x c (.inl k))⁻¹ * (base x c (.inl k))⁻¹
  | (.inr j, 0) => base x c (β (.inr j)) * (letter x c (.inr j))⁻¹ * (base x c (.inr j))⁻¹
  | (.inr j, 1) => (c j)
  | (.inr j, 2) => (c j)⁻¹
  | _ => 1

variable {L : Γ →* lorentz 2} {o : Causal.Minkowski 2} {u : Fin s → Causal.Minkowski 2} {x : Fin N → Γ} {c : Fin s → Γ}

theorem act_mul (a b : Γ) (z : Causal.Minkowski 2) : (L (a * b) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z =
    (L a : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L b : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z) := by rw [map_mul]; rfl

theorem act_one (z : Causal.Minkowski 2) : (L 1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z = z := by rw [map_one]; rfl

theorem fan_outer (t : Fin N ⊕ Fin s) : fan L o u x c (outer t).1 (outer t).2 = (L (base x c t) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o ∧
    fan L o u x c (outer t).1 ((outer t).2 + 1) = (L (base x c t * letter x c t) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o := by
  rcases t with k | j
  · refine ⟨rfl, ?_⟩
    rw [base, letter, ← partialProd_succ]; rfl
  · refine ⟨rfl, ?_⟩
    rw [base, letter, mul_inv_cancel, act_one]; rfl

/-- **The fan of a closed polygon, with a triangle at each cusp**, has its sides paired: `x₀⋯x_{N−1} = 1`, and `β` pairs each letter with its inverse, `c_j` with
the cusp `j`. All the factors are `1`. -/
theorem sidePairing_fan (hx : partialProd x N = 1) (β : Equiv.Perm (Fin N ⊕ Fin s)) (hβ : ∀ t, letter x c (β t) = (letter x c t)⁻¹)
    (hu : ∀ j, (L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j) :
    SidePairing L (fan L o u x c) (pairPerm (finRotate N) β) (pairElt x c β) := by
  have hrot : ∀ k : Fin N, partialProd x (finRotate N k) = partialProd x (k + 1) := fun k => by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.pos; omega⟩
    rw [coe_finRotate]
    split_ifs with h
    · rw [h, Fin.val_last, hx, partialProd_zero]
    · rfl
  have hout : ∀ t, (∃ r : ℝ, 0 < r ∧ fan L o u x c (outer (β t)).1 (outer (β t)).2 =
        r • (L (base x c (β t) * (letter x c t)⁻¹ * (base x c t)⁻¹) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (fan L o u x c (outer t).1 ((outer t).2 + 1))) ∧
      ∃ r : ℝ, 0 < r ∧ fan L o u x c (outer (β t)).1 ((outer (β t)).2 + 1) =
        r • (L (base x c (β t) * (letter x c t)⁻¹ * (base x c t)⁻¹) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (fan L o u x c (outer t).1 (outer t).2) := fun t => by
    refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul]
    · rw [(fan_outer _).1, (fan_outer t).2, ← act_mul]; congr 3; group
    · rw [(fan_outer _).2, (fan_outer t).1, ← act_mul, hβ]; congr 3; group
  rintro ⟨k | j, i⟩ <;> fin_cases i
  · refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul]
    · show (L (partialProd x ((finRotate N).symm k + 1)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o = (L 1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _
      rw [← hrot, Equiv.apply_symm_apply, act_one]; rfl
    · show fan L o u x c (.inl ((finRotate N).symm k)) ((2 : Fin 3) + 1) = (L 1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o
      rw [show (2 : Fin 3) + 1 = 0 from rfl, act_one]; rfl
  · exact hout (.inl k)
  · refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul]
    · exact (act_one (L := L) o).symm
    · show (L (partialProd x (finRotate N k)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o = (L 1 : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) _
      rw [hrot, act_one]; rfl
  · exact hout (.inr j)
  · refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul]
    · exact (hu j).symm
    · show fan L o u x c (.inr j) ((2 : Fin 3) + 1) = (L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o
      rw [show (2 : Fin 3) + 1 = 0 from rfl]; rfl
  · refine ⟨⟨1, one_pos, ?_⟩, 1, one_pos, ?_⟩ <;> rw [one_smul]
    · show o = (L (c j)⁻¹ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)
      rw [← act_mul, inv_mul_cancel, act_one]
    · show u j = (L (c j)⁻¹ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j)
      conv_rhs => rw [← hu j]
      rw [← act_mul, inv_mul_cancel, act_one]

end Fan

/-! ## B. The relator of the marked surface group -/

section Relator

variable {g s : ℕ}

/-- The letter `r` of `[aᵢ, bᵢ] = aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹`. -/
def comLetter (i : Fin g) : Fin 4 → SurfaceGroup g s := ![SurfaceGroup.a i, SurfaceGroup.b i, (SurfaceGroup.a i)⁻¹, (SurfaceGroup.b i)⁻¹]

/-- The word of the relator, `4g + s` letters. -/
def relWord (g s : ℕ) : Fin (g * 4 + s) → SurfaceGroup g s :=
  Fin.append (fun m => comLetter (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2) SurfaceGroup.c

theorem partialProd_relWord (g s : ℕ) : partialProd (relWord g s) (g * 4 + s) = 1 := by
  rw [partialProd_n, relWord, List.ofFn_fin_append, List.prod_append, ← SurfaceGroup.rel g s]
  congr 1
  rw [List.ofFn_mul, List.prod_flatten, List.map_ofFn]
  congr 1
  refine congrArg List.ofFn (funext fun i => ?_)
  have h : ∀ (j : Fin 4) h, finProdFinEquiv.symm (⟨i * 4 + j, h⟩ : Fin (g * 4)) = (i, j) := fun j h => by
    rw [Equiv.symm_apply_eq]; ext; simp [finProdFinEquiv]; ring
  simp only [Function.comp_def, h]
  simp [comLetter, List.ofFn_succ, commutatorElement_def, mul_assoc]

/-- Each letter with its inverse, `c_j` with the cusp `j`. -/
def relPair (g s : ℕ) : Equiv.Perm (Fin (g * 4 + s) ⊕ Fin s) :=
  ((((finProdFinEquiv.sumCongr (Equiv.refl (Fin s))).trans finSumFinEquiv).sumCongr (Equiv.refl (Fin s))).symm.trans
    ((Equiv.sumAssoc _ _ _).trans ((((Equiv.refl (Fin g)).prodCongr (Equiv.addRight (2 : Fin 4))).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm))).trans
    ((finProdFinEquiv.sumCongr (Equiv.refl (Fin s))).trans finSumFinEquiv |>.sumCongr (Equiv.refl (Fin s)))

theorem letter_relPair (t) : letter (relWord g s) SurfaceGroup.c (relPair g s t) = (letter (relWord g s) SurfaceGroup.c t)⁻¹ := by
  obtain ⟨t, rfl⟩ := (((finProdFinEquiv.sumCongr (Equiv.refl (Fin s))).trans finSumFinEquiv).sumCongr (Equiv.refl (Fin s))).surjective t
  rcases t with (⟨i, r⟩ | j) | j
  · fin_cases r <;> simp [relPair, letter, relWord, comLetter, -finProdFinEquiv_symm_apply]
  · simp [relPair, letter, relWord]
  · simp [relPair, letter, relWord]

/-- **The sides of the fan of the relator cancel modulo `Γ`.** -/
theorem sidePairing_relator (L : SurfaceGroup g s →* lorentz 2) (o : Causal.Minkowski 2) {u : Fin s → Causal.Minkowski 2}
    (hu : ∀ j, (L (SurfaceGroup.c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j) :
    SidePairing L (fan L o u (relWord g s) SurfaceGroup.c) (pairPerm (finRotate _) (relPair g s)) (pairElt (relWord g s) SurfaceGroup.c (relPair g s)) :=
  sidePairing_fan (partialProd_relWord g s) _ letter_relPair hu

end Relator

/-! ## C. The count near a cusp, and the covering -/

section Cover

theorem exists_fst_mul_le {o : Causal.Minkowski 2} (ho : IsFutureTimelike o) : ∃ a > 0, ∀ v, IsFutureCausal v → a * v.1 ≤ -minkB o v := by
  refine ⟨o.1 - ‖o.2‖, sub_pos.2 (isFutureTimelike_iff_norm_lt.1 ho), fun v hv => ?_⟩
  have h1 := isFutureCausal_iff_norm_le.1 hv
  have h2 := real_inner_le_norm o.2 v.2
  have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg o.2)
  unfold minkB
  linarith

/-- The coefficient of a point of `ℋ` in a point of `ℋ` is at most `1`: `exists_coeff_bound` is not for this, its constant depends on a bound of the height. -/
theorem coeff_le_one {o y w : Causal.Minkowski 2} {r : ℝ} (ho : o ∈ graph (hyperboloid 2)) (hy : y ∈ graph (hyperboloid 2)) (hw : IsFutureCausal w) (hr : 0 ≤ r)
    (h : y = r • o + w) : r ≤ 1 := by
  have h1 : Causal.Flat.minkQ y = r ^ 2 * Causal.Flat.minkQ o + 2 * r * minkB o w + Causal.Flat.minkQ w := by
    rw [h, minkQ_eq_minkB, minkQ_eq_minkB, minkQ_eq_minkB]
    simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_comm w o]; ring
  have h2 := mul_nonneg hr (neg_nonneg.2 (minkB_nonpos_of_isFutureCausal (future_of_mem ho).isFutureCausal hw))
  rw [graph_hyperboloid] at ho hy
  rw [ho.1, hy.1] at h1
  nlinarith [hw.2]

variable {Γ T : Type*} [Group Γ]

/-- **Deep in a horoball of `u` only the triangles with a vertex on the ray of `u` are left**: if the pairings with `u` of all the vertices of all the other triangles are at
least `m > 0`; `P` says which triangles are kept. The pairings between the vertices of one triangle are bounded, `T` being finite. -/
theorem exists_deep_mem [Finite T] {L : Γ →* lorentz 2} {W : T → Fin 3 → Causal.Minkowski 2} {u : Causal.Minkowski 2} {P : Γ × T → Prop}
    {m : ℝ} (hm : 0 < m) (h : ∀ i k, ¬P i → m ≤ -minkB (orbit L W i k) u) :
    ∃ ε > 0, ∀ x ∈ graph (hyperboloid 2), -minkB x u < ε → ∀ i, x ∈ triCone (orbit L W i) → P i := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : T × Fin 3 × Fin 3 => -minkB (W p.1 p.2.1) (W p.1 p.2.2)).bddAbove
  have hM' : ∀ i k l, -minkB (orbit L W i k) (orbit L W i l) ≤ max M 1 := fun i k l => by
    have : minkB (orbit L W i k) (orbit L W i l) = minkB (W i.2 k) (W i.2 l) := lorentz.minkB_apply (L i.1).2 _ _
    rw [this]; exact (hM ⟨(i.2, k, l), rfl⟩).trans (le_max_left _ _)
  set N := max M 1
  have hN : 1 ≤ N := le_max_right _ _
  refine ⟨m / N, by positivity, fun x hx hxu i hi => ?_⟩
  by_contra hP
  obtain ⟨r, s, t, hr, hs, ht, he⟩ := hi
  have b := fun k => h i k hP
  have hx' : Causal.Flat.minkQ x = -1 := by rw [graph_hyperboloid] at hx; exact hx.1
  have h1 : -minkB x u = r * -minkB (orbit L W i 0) u + s * -minkB (orbit L W i 1) u + t * -minkB (orbit L W i 2) u := by
    rw [he]; simp only [minkB_add_left, minkB_smul_left]; ring
  have h2 : m * (r + s + t) ≤ -minkB x u := by
    rw [h1]; nlinarith [mul_le_mul_of_nonneg_left (b 0) hr, mul_le_mul_of_nonneg_left (b 1) hs, mul_le_mul_of_nonneg_left (b 2) ht]
  have h3 : 1 ≤ N * (r + s + t) ^ 2 := by
    have e : -Causal.Flat.minkQ x = r * r * -minkB (orbit L W i 0) (orbit L W i 0) + s * s * -minkB (orbit L W i 1) (orbit L W i 1) +
        t * t * -minkB (orbit L W i 2) (orbit L W i 2) + 2 * (r * s) * -minkB (orbit L W i 0) (orbit L W i 1) + 2 * (r * t) * -minkB (orbit L W i 0) (orbit L W i 2) +
        2 * (s * t) * -minkB (orbit L W i 1) (orbit L W i 2) := by
      rw [he, minkQ_eq_minkB]
      simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_comm (orbit L W i 1) (orbit L W i 0),
        minkB_comm (orbit L W i 2) (orbit L W i 0), minkB_comm (orbit L W i 2) (orbit L W i 1)]; ring
    rw [hx', neg_neg] at e
    rw [e]
    have c := fun k l => hM' i k l
    nlinarith [mul_le_mul_of_nonneg_left (c 0 0) (mul_nonneg hr hr), mul_le_mul_of_nonneg_left (c 1 1) (mul_nonneg hs hs), mul_le_mul_of_nonneg_left (c 2 2) (mul_nonneg ht ht),
      mul_le_mul_of_nonneg_left (c 0 1) (mul_nonneg hr hs), mul_le_mul_of_nonneg_left (c 0 2) (mul_nonneg hr ht), mul_le_mul_of_nonneg_left (c 1 2) (mul_nonneg hs ht)]
  have hN0 : 0 < N := by linarith
  have h4 : m * (r + s + t) * N < m := by
    have := h2.trans_lt hxu
    rwa [lt_div_iff₀ hN0] at this
  have h5 : (r + s + t) * N < 1 := by
    by_contra! h0; nlinarith [mul_le_mul_of_nonneg_left h0 hm.le]
  have h6 : 0 ≤ r + s + t := by positivity
  nlinarith [mul_nonneg h6 hN0.le]

variable {N s : ℕ} {L : Γ →* lorentz 2} {o : Causal.Minkowski 2} {u : Fin s → Causal.Minkowski 2} {x : Fin N → Γ} {c : Fin s → Γ}

theorem act_mem_H (γ : Γ) (ho : o ∈ graph (hyperboloid 2)) : (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o ∈ graph (hyperboloid 2) := by
  have h := (L γ).2.2.1 o (future_of_mem ho).isFutureCausal
  have h2 := (L γ).2.1 o
  rw [graph_hyperboloid] at ho ⊢
  rw [ho.1] at h2
  exact ⟨h2, h.1.lt_of_ne fun h0 => by have := minkQ_nonneg_of_fst_eq_zero h0.symm; rw [h2] at this; norm_num at this⟩

theorem vertices_fan (ho : o ∈ graph (hyperboloid 2)) (hu0 : ∀ j, u j ≠ 0) (huc : ∀ j, IsFutureCausal (u j)) : Vertices (fan L o u x c) := by
  have h : ∀ {z}, z ∈ graph (hyperboloid 2) → z ≠ 0 ∧ IsFutureCausal z := fun hz =>
    ⟨fun h0 => by have := (future_of_mem hz).1; rw [h0] at this; exact lt_irrefl _ this, (future_of_mem hz).isFutureCausal⟩
  rintro (k | j) i <;> fin_cases i
  · exact h ho
  · exact h (act_mem_H _ ho)
  · exact h (act_mem_H _ ho)
  · exact h (act_mem_H _ ho)
  · exact h ho
  · exact ⟨hu0 j, huc j⟩

/-- **The degree of the closed polygon with its cusps, and the covering**, from three facts: properness on `ℋ`, `haway` (the orbits of the `u_j` do not accumulate
at `0`) and `hdeep` (the bound `m` of the pairings). `d` is the signed number of the triangles over a point. -/
theorem exists_degree_fan (hx : partialProd x N = 1) (β : Equiv.Perm (Fin N ⊕ Fin s)) (hβ : ∀ t, letter x c (β t) = (letter x c t)⁻¹)
    (ho : o ∈ graph (hyperboloid 2)) (hu0 : ∀ j, u j ≠ 0) (huc : ∀ j, IsFutureCausal (u j)) (hq : ∀ j, Causal.Flat.minkQ (u j) = 0)
    (hu : ∀ j, (L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j) (hc : ∀ j, (L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ≠ 1)
    (hprop : ∀ K ⊆ graph (hyperboloid 2), IsCompact K → {γ : Γ | ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) '' K ∩ K).Nonempty}.Finite)
    {a : ℝ} (ha : 0 < a) (haway : ∀ γ j, a ≤ ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j)).1)
    {m : ℝ} (hm : 0 < m) (hdeep : ∀ γ i j, ¬(i = j ∧ γ ∈ Subgroup.zpowers (c j)) → m ≤ -minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u i)) (u j)) :
    (∃ d : ℤ, ∀ j, d = -(SignType.sign (vol3 (u j) o ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) : ℤ)) ∧
      (0 < s → ∃ t : ℝ, ∀ z ∈ graph (hyperboloid 2), ∃ γ j, -minkB z ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j)) ≤ t) := by
  set W := fan L o u x c with hWdef
  have hW : Vertices W := vertices_fan ho hu0 huc
  have hoT := future_of_mem ho
  have hno : ∀ z ∈ graph (hyperboloid 2), Causal.Flat.minkQ z ≠ 0 := fun z hz => (future_of_mem hz).2.ne
  have hfin : LocFin (orbit L W) := locFin_orbit fun t => locFin_of_proper hW hprop t (by
    rcases t with k | j <;> intro i <;> fin_cases i
    · exact fun h => absurd h (hno _ ho)
    · exact fun h => absurd h (hno _ (act_mem_H _ ho))
    · exact fun h => absurd h (hno _ (act_mem_H _ ho))
    · exact fun h => absurd h (hno _ (act_mem_H _ ho))
    · exact fun h => absurd h (hno _ ho)
    · exact fun _ => ⟨a, ha, fun γ => haway γ j⟩)
  obtain ⟨d, hd, hcov⟩ := exists_degree_orbit hW hfin (sidePairing_fan hx β hβ hu)
  -- the count near the cusp `j`
  have key : ∀ j, d = -(SignType.sign (vol3 (u j) o ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) : ℤ) := fun j => by
    obtain ⟨b, hb, hob⟩ := exists_fst_mul_le hoT
    have hpair : ∀ γ, a * b ≤ -minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) := fun γ => by
      have h1 : minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) = minkB o ((L γ⁻¹ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j)) := by
        rw [← lorentz.minkB_apply (L γ⁻¹).2 ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j), ← act_mul, inv_mul_cancel, act_one]
      rw [h1]
      have h2 := hob _ ((L γ⁻¹).2.2.1 _ (huc j))
      nlinarith [haway γ⁻¹ j]
    obtain ⟨ε, hε, hP⟩ := exists_deep_mem (L := L) (W := W) (u := u j) (P := fun i => i.2 = .inr j ∧ i.1 ∈ Subgroup.zpowers (c j)) (lt_min hm (mul_pos ha hb)) (by
      rintro ⟨γ, k | l⟩ i hi
      · refine (min_le_right _ _).trans ?_
        fin_cases i
        · exact hpair γ
        · show _ ≤ -minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L _ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) (u j)
          rw [← act_mul]; exact hpair _
        · show _ ≤ -minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L _ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) (u j)
          rw [← act_mul]; exact hpair _
      · fin_cases i
        · refine (min_le_right _ _).trans ?_
          show _ ≤ -minkB ((L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L _ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) (u j)
          rw [← act_mul]; exact hpair _
        · exact (min_le_right _ _).trans (hpair γ)
        · refine (min_le_left _ _).trans (hdeep γ l j ?_)
          rintro ⟨rfl, h⟩; exact hi ⟨rfl, h⟩)
    obtain ⟨ε', hε', hstrip⟩ := strip_count (L (c j)).2 (hc j) (hu0 j) (huc j) (hq j) (hu j) ho (-1)
    have hfix : ∀ n : ℤ, (L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) = (L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ^ n := fun n => by
      rw [map_zpow]; rfl
    have hfixu : ∀ n : ℤ, (L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j := fun n => by
      let S : Subgroup Γ :=
        { carrier := {y | (L y : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j}
          one_mem' := act_one _
          mul_mem' := fun {p q} hp hq => by show (L (p * q) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j; rw [act_mul, hq, hp]
          inv_mem' := fun {p} hp => by
            show (L p⁻¹ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j
            conv_lhs => rw [← show (L p : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (u j) = u j from hp]
            rw [← act_mul, inv_mul_cancel, act_one] }
      exact S.zpow_mem (show c j ∈ S from hu j) n
    have hinj : Injective fun n : ℤ => c j ^ n := by
      -- the plane of `Aⁿo`, `u` turns, so the powers are distinct
      have hstep := fun y => vol3_step (L (c j)).2 (hu0 j) (hq j) (hu j) y o
      have hκ := vol3_fix_ne_zero (L (c j)).2 (hc j) (hu0 j) (hq j) (hu j) (minkB_neg_of_isFutureTimelike hoT (huc j) (hu0 j)).ne
      set κ := vol3 (u j) o ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)
      have hou := (minkB_neg_of_isFutureTimelike hoT (huc j) (hu0 j)).ne
      have h : ∀ n : ℤ, vol3 ((L (c j ^ (n + 1)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) o =
          vol3 ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) o + κ := fun n => by
        have h1 := hstep ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)
        have h2 : minkB ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) = minkB o (u j) := by
          conv_lhs => rw [← hfixu n]
          exact lorentz.minkB_apply (L (c j ^ n)).2 o (u j)
        have h3 : vol3 (u j) ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)
            ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o)) = κ := by
          rw [← act_mul, ← zpow_one_add, add_comm, zpow_add_one, act_mul]
          conv_lhs => rw [← hfixu n]
          exact vol3_lorentz (L (c j ^ n)) _ _ _
        rw [h2, h3, ← act_mul, ← zpow_one_add, add_comm 1 n] at h1
        have := mul_left_cancel₀ hou h1
        linarith
      have h' : ∀ n : ℤ, vol3 ((L (c j ^ n) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) o = n * κ := fun n => by
        induction n using Int.induction_on with
        | zero => rw [zpow_zero, act_one, vol3_self_outer]; simp
        | succ i ih => rw [h, ih]; push_cast; ring
        | pred i ih =>
          have h1 := h (-(i : ℤ) - 1)
          rw [sub_add_cancel, ih] at h1
          push_cast at h1 ⊢; linarith
      intro p q hpq
      have h1 : (p : ℝ) * κ = q * κ := by rw [← h', ← h']; exact congrArg (fun y => vol3 ((L y : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) (u j) o) hpq
      exact_mod_cast mul_right_cancel₀ hκ h1
    have hfam : (orbit L W) ∘ (fun n : ℤ => (c j ^ (n - 1), (.inr j : Fin N ⊕ Fin s))) = fun n : ℤ =>
        ![((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ^ n) o, ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ^ (n + -1)) o, u j] := by
      funext n i
      fin_cases i
      · show (L (c j ^ (n - 1)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) ((L (c j) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o) = _
        rw [← act_mul, ← zpow_add_one, sub_add_cancel, hfix]; rfl
      · show (L (c j ^ (n - 1)) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) o = _
        rw [hfix]; rfl
      · exact hfixu _
    -- a point of the horoball on no side
    obtain ⟨z₀, hz₀, hz₀u⟩ : ∃ z ∈ graph (hyperboloid 2), -minkB z (u j) < min ε ε' := by
      have hou := minkB_neg_of_isFutureTimelike hoT (huc j) (hu0 j)
      obtain ⟨R, hR, hR'⟩ : ∃ R : ℝ, 0 < R ∧ -minkB o (u j) < min ε ε' * R := by
        refine ⟨-minkB o (u j) / min ε ε' + 1, by have := div_pos (neg_pos.2 hou) (lt_min hε hε'); linarith, ?_⟩
        rw [mul_add, mul_div_cancel₀ _ (lt_min hε hε').ne']; linarith [lt_min hε hε']
      -- `o + λu`, brought back to `ℋ`
      set l := R ^ 2 / (2 * -minkB o (u j)) with hl
      have hl0 : 0 < l := div_pos (by positivity) (by linarith)
      have hz : IsFutureTimelike (o + l • u j) := isFutureTimelike_add hoT ⟨mul_nonneg hl0.le (huc j).1, by rw [Causal.Flat.minkQ_smul, hq, mul_zero]⟩
      have hQ : -Causal.Flat.minkQ (o + l • u j) = 1 + R ^ 2 := by
        have h1 : Causal.Flat.minkQ o = -1 := by have := ho; rw [graph_hyperboloid] at this; exact this.1
        rw [minkQ_eq_minkB]; simp only [minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_comm (u j) o]
        rw [← minkQ_eq_minkB, ← minkQ_eq_minkB, h1, hq, hl]; have := hou.ne; field_simp; ring
      refine ⟨toH (o + l • u j), toH_mem hz, ?_⟩
      have hs : R < √(-Causal.Flat.minkQ (o + l • u j)) := by rw [hQ]; exact Real.lt_sqrt_of_sq_lt (by linarith)
      have hq' : minkB (u j) (u j) = 0 := by rw [← minkQ_eq_minkB, hq]
      rw [toH, minkB_smul_left, minkB_add_left, minkB_smul_left, hq', mul_zero, add_zero, ← mul_neg, inv_mul_lt_iff₀ (hR.trans hs)]
      nlinarith [mul_lt_mul_of_pos_left hs (lt_min hε hε')]
    have hopen : IsOpen {z : Causal.Minkowski 2 | -minkB z (u j) < min ε ε'} := by
      have : Continuous fun z : Causal.Minkowski 2 => -minkB z (u j) := by unfold minkB; fun_prop
      exact isOpen_lt this continuous_const
    obtain ⟨z, ⟨hzu, hzH⟩, gz⟩ := exists_offSides hfin hz₀ (hopen.mem_nhds hz₀u)
    have hzu' : -minkB z (u j) < min ε ε' := hzu
    rw [← hd z hzH gz, ← count_comp (i := fun n : ℤ => (c j ^ (n - 1), (.inr j : Fin N ⊕ Fin s))) (fun p q h => by
        have := hinj (Prod.ext_iff.1 h).1; simpa using this) (by
        rintro ⟨γ, t⟩ hi
        obtain ⟨h1, h2⟩ := hP z hzH (hzu'.trans_le (min_le_left _ _)) _ hi
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h2
        exact ⟨n + 1, by simp only at h1; simp [h1]⟩), hfam, hstrip z hzH (hzu'.trans_le (min_le_right _ _)) (by
        rw [← hfam]; exact fun n k => gz _ k)]
    ring
  refine ⟨⟨d, key⟩, fun hs => ?_⟩
  have hd0 : d ≠ 0 := by
    rw [key ⟨0, hs⟩, neg_ne_zero]
    have hκ := vol3_fix_ne_zero (L (c ⟨0, hs⟩)).2 (hc _) (hu0 _) (hq _) (hu _) (minkB_neg_of_isFutureTimelike hoT (huc _) (hu0 _)).ne
    rcases lt_or_gt_of_ne hκ with h | h
    · rw [sign_neg h]; decide
    · rw [sign_pos h]; decide
  -- the bound: the time-like vertices have coefficients at most `1`
  let j₀ : Fin s := ⟨0, hs⟩
  let b : Fin N ⊕ Fin s → Fin s := Sum.elim (fun _ => j₀) id
  obtain ⟨C, hC⟩ := (Set.finite_range fun p : (Fin N ⊕ Fin s) × Fin 3 => -minkB (W p.1 p.2) (u (b p.1))).bddAbove
  have hC' : ∀ t k, -minkB (W t k) (u (b t)) ≤ C := fun t k => hC ⟨(t, k), rfl⟩
  refine ⟨3 * max C 0, fun z hz => ?_⟩
  obtain ⟨γ, t, r₀, r₁, r₂, h0, h1, h2, he⟩ := hcov hd0 z hz
  refine ⟨γ, b t, ?_⟩
  set y := r₀ • W t 0 + r₁ • W t 1 + r₂ • W t 2 with hy
  have hzy : z = (L γ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) y := by rw [he, hy, map_add, map_add, map_smul, map_smul, map_smul]
  have hyH : y ∈ graph (hyperboloid 2) := by
    have : y = (L γ⁻¹ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z := by rw [hzy, ← act_mul, inv_mul_cancel, act_one]
    rw [this]; exact act_mem_H _ hz
  rw [hzy, lorentz.minkB_apply (L γ).2]
  have w0 := Causal.Flat.isFutureCausal_smul h0 (hW t 0).2
  have w1 := Causal.Flat.isFutureCausal_smul h1 (hW t 1).2
  have w2 := Causal.Flat.isFutureCausal_smul h2 (hW t 2).2
  have e : -minkB y (u (b t)) = r₀ * -minkB (W t 0) (u (b t)) + r₁ * -minkB (W t 1) (u (b t)) + r₂ * -minkB (W t 2) (u (b t)) := by
    rw [hy]; simp only [minkB_add_left, minkB_smul_left]; ring
  have hD : ∀ k r, 0 ≤ r → r ≤ 1 → r * -minkB (W t k) (u (b t)) ≤ max C 0 := fun k r hr hr1 => by
    have h3 := (hC' t k).trans (le_max_left C 0)
    have h4 := le_max_right C 0
    nlinarith [mul_le_mul_of_nonneg_left h3 hr, mul_le_mul_of_nonneg_right hr1 h4]
  have b0 : W t 0 ∈ graph (hyperboloid 2) := by
    rcases t with k | j
    · exact ho
    · exact act_mem_H _ ho
  have b1 : W t 1 ∈ graph (hyperboloid 2) := by
    rcases t with k | j
    · exact act_mem_H _ ho
    · exact ho
  have d0 := hD 0 r₀ h0 (coeff_le_one b0 hyH (isFutureCausal_add w1 w2) h0 (by rw [hy]; abel))
  have d1 := hD 1 r₁ h1 (coeff_le_one b1 hyH (isFutureCausal_add w0 w2) h1 (by rw [hy]; abel))
  have d2 : r₂ * -minkB (W t 2) (u (b t)) ≤ max C 0 := by
    rcases t with k | j
    · exact hD 2 r₂ h2 (coeff_le_one (act_mem_H _ ho) hyH (isFutureCausal_add w0 w1) h2 (by rw [hy]; abel))
    · have : minkB (W (.inr j) 2) (u (b (.inr j))) = 0 := by show minkB (u j) (u j) = 0; rw [← minkQ_eq_minkB, hq]
      rw [this, neg_zero, mul_zero]; exact le_max_right _ _
  rw [e]; linarith

end Cover

/-! ## D. For an admissible `ρ` -/

section Admissible

variable {g s : ℕ} {ρ : SurfaceGroup g s →* isom 2} {u : Fin s → Causal.Minkowski 2}

/-- **The horoballs of the cusps cover `ℋ`, and the `ρ_L(cⱼ)` turn in one sense.** -/
theorem cusp_cover (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) (hv : IsCuspVec ρ u) :
    (∃ t : ℝ, ∀ z ∈ graph (hyperboloid 2), ∃ γ j, -minkB z (linOf (ρ γ) (u j)) ≤ t) ∧ (IsDirect ρ ∨ IsOpposite ρ) := by
  have hu0 := hv.ne_zero
  have huc : ∀ j, IsFutureCausal (u j) := fun j => ⟨(hv.fst_pos j).le, (hv.null j).le⟩
  have hq := hv.null
  have hu := hv.fix
  obtain ⟨a, ha, haway⟩ := exists_le_fst hgs h hv
  obtain ⟨m, hm, hdeep⟩ := exists_pairing_bound hgs h hv
  have ho : mink3 1 0 0 ∈ graph (hyperboloid 2) := by
    rw [graph_hyperboloid]; exact ⟨by rw [minkQ_coords]; simp, by simp⟩
  obtain ⟨p1, p2, -⟩ := h.range_properties hs
  have hinj : Injective ρ := Injective.of_comp (f := linearPart) h.faithful
  obtain ⟨⟨d, hd⟩, hcov⟩ := exists_degree_fan (L := linearPart.comp ρ) (partialProd_relWord g s) _ letter_relPair ho hu0 huc hq hu
    (fun j => (exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)).1)
    (fun K hK hKc => ((KappaSurface.finite_linOf_image_inter p1 p2 hK hKc).preimage hinj.injOn).subset fun γ hγ => ⟨⟨γ, rfl⟩, hγ⟩) ha (fun γ j => haway _ ⟨j, γ, rfl⟩) hm
    (fun γ i j => hdeep i j γ)
  refine ⟨hcov hs, ?_⟩
  have hou : ∀ j, minkB (mink3 1 0 0) (u j) ≠ 0 := fun j => (minkB_neg_of_isFutureTimelike (future_of_mem ho) (huc j) (hu0 j)).ne
  have hdir : ∀ j, TurnsDirect (linOf (ρ (SurfaceGroup.c j))) ↔ d = 1 := fun j => by
    have hκ := vol3_fix_ne_zero (linOf_mem _) (exists_fixed_null_of_isParabolic (linOf_mem _) (h.parabolic j)).1 (hu0 j) (hq j) (hu j) (hou j)
    have h1 : vol3 (u j) (linOf (ρ (SurfaceGroup.c j)) (mink3 1 0 0)) (mink3 1 0 0) = -vol3 (u j) (mink3 1 0 0) (linOf (ρ (SurfaceGroup.c j)) (mink3 1 0 0)) := by
      rw [vol3_eq, vol3_eq]; ring
    rw [turnsDirect_iff (linOf_mem _) (h.parabolic j) (hu0 j) (huc j) (hu j) (hou j), h1, neg_pos]
    have hd' : d = -(SignType.sign (vol3 (u j) (mink3 1 0 0) (linOf (ρ (SurfaceGroup.c j)) (mink3 1 0 0))) : ℤ) := hd j
    rcases lt_or_gt_of_ne hκ with n | n
    · rw [sign_neg n] at hd'; exact iff_of_true n (by rw [hd']; decide)
    · rw [sign_pos n] at hd'; exact iff_of_false n.not_gt (by rw [hd']; decide)
  by_cases h1 : d = 1
  · exact .inl fun j => (hdir j).2 h1
  · exact .inr fun j => (turnsDirect_inv_iff (linOf_mem _) (h.parabolic j)).2 fun h2 => h1 ((hdir j).1 h2)

/-- **The horoballs of the cusps cover `ℋ`**: there is `t` such that each `x ∈ ℋ` has `−⟨x, ρ_L(γ)uⱼ⟩ ≤ t` for some `γ`, `j`. -/
theorem exists_cusp_cover (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) (hu : IsCuspVec ρ u) :
    ∃ t : ℝ, ∀ z ∈ graph (hyperboloid 2), ∃ γ j, -minkB z (linOf (ρ γ) (u j)) ≤ t := (cusp_cover hgs hs h hu).1

/-- **The `ρ_L(cⱼ)` turn in one sense.** -/
theorem same_direction (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) : IsDirect ρ ∨ IsOpposite ρ := by
  obtain ⟨u, hu⟩ := exists_isCuspVec h
  exact (cusp_cover hgs hs h hu).2

/-- **The hypotheses hold at once**, `(g, s) = (0, 3)`, the representation of level 2. -/
theorem instance_level_two : 0 < 2 * ((0 : ℕ) : ℤ) - 2 + (3 : ℕ) ∧ IsAdmissible LevelTwo.rep ∧ ∃ u : Fin 3 → Causal.Minkowski 2, IsCuspVec LevelTwo.rep u ∧
    ∃ t : ℝ, ∀ z ∈ graph (hyperboloid 2), ∃ γ j, -minkB z (linOf (LevelTwo.rep γ) (u j)) ≤ t := by
  obtain ⟨u, hu⟩ := exists_isCuspVec LevelTwo.isAdmissible_rep.1
  exact ⟨by norm_num, LevelTwo.isAdmissible_rep.1, u, hu, exists_cusp_cover (by norm_num) (by norm_num) LevelTwo.isAdmissible_rep.1 hu⟩

end Admissible

end GX.CuspCover
