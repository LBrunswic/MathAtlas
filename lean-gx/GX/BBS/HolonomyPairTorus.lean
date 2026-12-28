import GX.BBS.DualDomainEnds
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# Two one-holed tori with one boundary length (BBS § 7.3): pairs of holonomies with (H1)–(H4), not conjugate, `I` the whole boundary

Target `T-bbs-s7-pp-instance` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N74 § 1), instances for
`GX.HolonomyPair` and `GX.HolonomyPair.nonempty_singularSpacetime`. Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.3182–3194, 3243–3250. No ledger label is marked. 0 `sorry`, standard axioms only.

> Let us fix a surface $S$ with some boundary component and negative Euler characteristic. Consider on $S$ two
> hyperbolic metrics $\mu_l$ and $\mu_r$ with geodesic boundary such that each boundary component has the same length with
> respect to those metrics. (l.3182–3187)

## Main declarations

* **The family**: for `p = (t, s)` with `t, s > 1` and `(t − 1)(s − 1) > 2` (`GX.Torus.Params`), `GX.Torus.hom p` takes the two
  generators of the free group to `A = diag(t, t⁻¹)` and to `B`, of eigenvalue `s` and axis `−1, 1`; the two axes are
  perpendicular. `GX.Torus.loop = A B A⁻¹ B⁻¹`, of trace `2 − bd p ² / 4`, `bd p = (t − t⁻¹)(s − s⁻¹)`
  (`GX.Torus.trace_loop`).
* **The pairs**: **`GX.Torus.torusPair p q`**, a `GX.HolonomyPair` for all `p`, `q` with `bd p = bd q`, the one boundary loop
  being `loop`. For `p ≠ q`, `h_l` and `h_r` are not conjugate in `PSL(2, ℝ)` (**`GX.Torus.torusPair_ne_conj`**): the first
  generator has two different lengths (`GX.Torus.trSq_ne`).
* **The spacetime**: `GX.Torus.nonempty_singularSpacetime_torusPair`: `M̂` exists for all these pairs, with one future and one
  past BTZ-type line, disjoint and not empty.
* **The instance in numbers**: `GX.Torus.examplePair`, `(t, s) = (3, 7)` and `(15/7, 11)`, commutators of trace `−3998/49`;
  `GX.Torus.examplePair_ne_conj`, `GX.Torus.nonempty_singularSpacetime_examplePair`.
* **(H3) in general**: **`GX.HolonomyFamily.cyclic`**. For any group `Γ` and any family of representations in `SL(2, ℝ)`,
  continuous on a connected space, all of whose non-trivial elements are hyperbolic, two members of the family have their
  attracting points in the same cyclic order. No ping-pong and no surface is in it.

## The proof

*(H3).* `N = 2τ(M − λ⁻¹)`, `λ` the large eigenvalue of `M`, is continuous in `M`, and `N Nᵀ` is a positive multiple of `ξ ξᵀ`. So a
positive multiple of `cyclicDet` is continuous on the family. It vanishes only if two attracting points coincide; then the two
elements commute, by (H2) for the commutator; and for two elements that commute, « `x⁺` coincide » and « `x⁺(γ) = x⁺(δ⁻¹)` » are
two closed conditions, of which exactly one holds. So coincidences are constant, and the sign too. `Params` is convex.

*Ping-pong.* Four closed intervals `cone x ≥ 0`, `x` a letter, bounded by the isometric circles of `A⁻¹`, `A`,
`B⁻¹`, `B` for the norm of `ℝ²`; disjoint iff `(t − 1)(s − 1) > 2` (used: if). `x` takes the complement of the interval of `x⁻¹` on that of `x`, and the interval of each
`y ≠ x⁻¹` strictly in it, with `‖x ξ‖² ≥ κ ‖ξ‖²`, `κ > 1` (`word`, `word_open`). (H1): words of length `n` have norm `≥ κ^((n−1)/2)`. (H2): a
cyclically reduced word takes the interval of its first letter strictly in itself, so in the basis of the two ends its four
entries have one sign, and `a d = 1 + b c > 1` gives `|a + d| > 2` (`four_lt_of_interval`).

*(H4), the side.* No `γ ≠ 1` fixes a point off the four open intervals (`free`), so no translate of an attracting point is such a
point (`Lim`). If `ξ` were on the short side of the axis of `c = A B A⁻¹ B⁻¹`, the arc between the intervals of `A` and `B`, then
`A⁻¹ξ` is on the arc of the next gap, and so on; after four steps `c⁻¹ξ` is on the first arc again, with norm divided by
`√κ` at least (this is for `ξ` in the interval of `A`; from that of `B` the four steps give `c ξ`). But `det(ξ, c ξ)` does not change: absurd (`walk`, `gap_nonpos_of_lim`). If `ξ` is an end of the axis, `γ` commutes
with `c`; reading the itinerary of the end, `γ` is a power of `c` (`peel_comm`, `mem_zpowers_of_fix`).

## Hypothesis checklist

| `GX.HolonomyPair` | here |
|---|---|
| (H1) `finite_bounded` | ✓ `finite_bounded`, for `h_l` alone |
| (H2) `hyperbolic_left`, `_right`, `exists_three` | ✓ `four_lt`; `A`, `A⁻¹`, `B` |
| (H3) `cyclic` | ✓ `HolonomyFamily.cyclic` |
| (H4) `c_ne_one`, `side` | ✓ `loop_ne_one`, `planeDet_loop_neg` |
| (H4) `eq_of_conj` | ✓ void: one loop |
| (H4) `length_eq` | ✓ `trace_loop` and `bd p = bd q` |

## SCOPE (disclosed)

* **(a)** That `ℍ/⟨A, B⟩`, cut at its geodesic boundary, is a torus with one hole, and that `loop` is its whole boundary, is
  said by hand: the axes of `A` and `B` cross, the ends of the four intervals are paired so that the four gaps make one
  cycle. Lean has the group, the representations and the loop. That « `I` is the whole boundary » is not a statement of the file.
* **(b)** « Not conjugate » is for the two marked representations, in `PSL(2, ℝ)`. An element of determinant
  `−1` does not conjugate them either: it keeps `tr²`, so `trSq_ne` excludes it (not stated). That the two tori are not
  isometric by a map that changes the marking is not proved. For `q = (s, t)`, `p = (t, s)` they are isometric; by hand, for
  no other `q ≠ p`: the shortest simple closed geodesic off the boundary has the eigenvalue `min(t, s)`.
* **(c)** Only pairs of generators with perpendicular axes (all of them: `(t − 1)(s − 1) > 2` iff `bd p > 4`, that is, iff the
  trace of `loop` is `< −2`, by hand): a family with two parameters, not all of the space of
  one-holed tori, and no other topological type. `GX.HolonomyFamily.cyclic` serves for the others.
* **(d)** A pair of pants with its three loops has no such instance: three lengths determine it (by hand).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups Matrix

namespace GX

/-! ## 1. (H3) from a connected family of representations -/

namespace HolonomyFamily

/-- `2τ (M − λ⁻¹)` for the eigenvalue `λ` of largest absolute value of `M`, `τ = tr M`: its columns are on the
attracting line. It is continuous in `M`. -/
def attrMat (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * M.trace) • M - (M.trace ^ 2 - |M.trace| * √(M.trace ^ 2 - 4)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem continuous_attrMat : Continuous attrMat := by
  unfold attrMat; fun_prop

/-- `N Nᵀ` for `N = attrMat M`, its three entries: a positive multiple of `ξ ξᵀ` for the attracting `ξ` of `M` -/
def symA (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := attrMat M 0 0 ^ 2 + attrMat M 0 1 ^ 2
/-- the second entry -/
def symB (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := attrMat M 0 0 * attrMat M 1 0 + attrMat M 0 1 * attrMat M 1 1
/-- the third entry -/
def symC (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := attrMat M 1 0 ^ 2 + attrMat M 1 1 ^ 2

theorem continuous_entry (i j : Fin 2) : Continuous fun M => attrMat M i j :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_attrMat)

theorem continuous_symA : Continuous symA :=
  ((continuous_entry 0 0).pow 2).add ((continuous_entry 0 1).pow 2)
theorem continuous_symB : Continuous symB :=
  ((continuous_entry 0 0).mul (continuous_entry 1 0)).add ((continuous_entry 0 1).mul (continuous_entry 1 1))
theorem continuous_symC : Continuous symC :=
  ((continuous_entry 1 0).pow 2).add ((continuous_entry 1 1).pow 2)

/-- An attracting vector is an eigenvector of any lift, of an eigenvalue of square `> 1`. -/
theorem exists_eigen {A : SL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec (pslMk A) ξ) :
    ∃ m : ℝ, 1 < m ^ 2 ∧ slVec A ξ = m • ξ := by
  obtain ⟨-, B, l, hB, hl, he⟩ := h
  rcases eq_or_eq_neg_of_pslMk_eq hB with h | h
  · exact ⟨l, by nlinarith, by rw [h, he]⟩
  · exact ⟨-l, by nlinarith, by rw [h, slVec_neg, he, neg_smul]⟩

theorem exists_sym {A : SL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec (pslMk A) ξ) : ∃ ρ : ℝ, 0 < ρ ∧
    symA A = ρ * ξ 0 ^ 2 ∧ symB A = ρ * (ξ 0 * ξ 1) ∧ symC A = ρ * ξ 1 ^ 2 := by
  obtain ⟨m, hm, he⟩ := exists_eigen h
  have hξ := h.1
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have ht := trSq_eq_of_eigen hξ hm0 he
  set τ := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) with hτ
  have hmi : m * m⁻¹ = 1 := mul_inv_cancel₀ hm0
  have hi2 : m⁻¹ ^ 2 < 1 := by
    rw [inv_pow]; exact inv_lt_one_of_one_lt₀ hm
  have hs : |τ| * √(τ ^ 2 - 4) = m ^ 2 - m⁻¹ ^ 2 := by
    have h4 : τ ^ 2 - 4 = (m - m⁻¹) ^ 2 := by rw [ht]; linear_combination 4 * hmi
    rw [h4, Real.sqrt_sq_eq_abs, ← abs_mul, ht, abs_of_pos] <;> nlinarith
  have hN : ∀ i j, attrMat (A : Matrix (Fin 2) (Fin 2) ℝ) i j =
      2 * τ * ((A : Matrix (Fin 2) (Fin 2) ℝ) i j - m⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) := by
    intro i j
    simp only [attrMat, ← hτ, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hs]
    rw [ht]; ring
  have hcol : ∀ j, ∃ w : ℝ, ∀ i, attrMat (A : Matrix (Fin 2) (Fin 2) ℝ) i j = w * ξ i := by
    intro j
    have h1 : planeDet ξ (fun i => attrMat (A : Matrix (Fin 2) (Fin 2) ℝ) i j) = 0 := by
      have e0 := congrFun he 0
      have e1 := congrFun he 1
      rw [slVec_zero_eq] at e0
      rw [slVec_one_eq] at e1
      simp only [Pi.smul_apply, smul_eq_mul] at e0 e1
      have hd := sl_det_entries A
      have key : planeDet ξ (fun i => attrMat (A : Matrix (Fin 2) (Fin 2) ℝ) i j) = 2 * τ * m⁻¹ *
          (m * (ξ 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 j - ξ 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 j) -
            (ξ 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 j - ξ 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 j)) := by
        simp only [planeDet, hN]
        linear_combination (-2 * τ * (ξ 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 j -
          ξ 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 0 j)) * hmi
      rw [key]
      refine mul_eq_zero_of_right _ ?_
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · rw [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]
        linear_combination (-(A : Matrix (Fin 2) (Fin 2) ℝ) 1 0) * e0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * e1 - ξ 1 * hd
      · rw [Matrix.one_apply_eq, Matrix.one_apply_ne (by decide)]
        linear_combination (-(A : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * e0 + (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * e1 + ξ 0 * hd
    obtain ⟨w, hw⟩ := exists_eq_smul_of_planeDet_eq_zero hξ h1
    exact ⟨w, fun i => congrFun hw i⟩
  obtain ⟨w₀, h0⟩ := hcol 0
  obtain ⟨w₁, h1⟩ := hcol 1
  refine ⟨w₀ ^ 2 + w₁ ^ 2, ?_, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (by positivity) fun h2 => ?_
    have a0 : w₀ = 0 := by nlinarith [sq_nonneg w₀, sq_nonneg w₁]
    have a1 : w₁ = 0 := by nlinarith [sq_nonneg w₀, sq_nonneg w₁]
    have hτ0 : τ ≠ 0 := by
      rw [ht]; intro h3
      have : m * (m + m⁻¹) = 0 := by rw [h3, mul_zero]
      nlinarith
    have hA : ∀ i j, (A : Matrix (Fin 2) (Fin 2) ℝ) i j = m⁻¹ * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
      intro i j
      have h3 : attrMat (A : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 := by
        fin_cases j
        · simpa [a0] using h0 i
        · simpa [a1] using h1 i
      rw [hN] at h3
      linarith [(mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero hτ0)]
    have hd := sl_det_entries A
    simp only [hA] at hd
    simp at hd
    have : m⁻¹ ^ 2 = 1 := by rw [← hd]; field_simp
    linarith
  · simp only [symA, h0, h1]; ring
  · simp only [symB, h0, h1]; ring
  · simp only [symC, h0, h1]; ring

/-- a continuous function of two matrices, a positive multiple of `det(ξ, η)²` -/
def coinc (M N : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := symA M * symC N - 2 * (symB M * symB N) + symC M * symA N

/-- a continuous function of three matrices, a positive multiple of the cyclic determinant -/
def cyc (M N P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := symA M * (symB N * symC P - symC N * symB P) -
  symB M * (symA N * symC P - symC N * symA P) + symC M * (symA N * symB P - symB N * symA P)

theorem coinc_eq_zero_iff {A B : SL(2, ℝ)} {ξ η : Fin 2 → ℝ} (h : IsAttractingVec (pslMk A) ξ)
    (h' : IsAttractingVec (pslMk B) η) : coinc A B = 0 ↔ planeDet ξ η = 0 := by
  obtain ⟨r, hr, a, b, c⟩ := exists_sym h
  obtain ⟨s, hs, a', b', c'⟩ := exists_sym h'
  have e : coinc A B = r * s * planeDet ξ η ^ 2 := by
    simp only [coinc, a, b, c, a', b', c', planeDet]; ring
  rw [e, mul_eq_zero, or_iff_right (by positivity), sq_eq_zero_iff]

theorem exists_cyc {A B C : SL(2, ℝ)} {ξ η ζ : Fin 2 → ℝ} (h : IsAttractingVec (pslMk A) ξ)
    (h' : IsAttractingVec (pslMk B) η) (h'' : IsAttractingVec (pslMk C) ζ) :
    ∃ r : ℝ, 0 < r ∧ cyc A B C = r * cyclicDet η ξ ζ := by
  obtain ⟨r, hr, a, b, c⟩ := exists_sym h
  obtain ⟨s, hs, a', b', c'⟩ := exists_sym h'
  obtain ⟨t, ht, a'', b'', c''⟩ := exists_sym h''
  refine ⟨r * s * t, by positivity, ?_⟩
  simp only [cyc, a, b, c, a', b', c', a'', b'', c'', planeDet, cyclicDet]; ring

variable {Γ T : Type*} [Group Γ] {h : T → Γ →* SL(2, ℝ)}

/-- Two elements with a common eigenvector commute, in a group all of whose non-trivial elements are hyperbolic. -/
theorem commute_of_common {h : Γ →* SL(2, ℝ)} (hh : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (pslMk (h γ))) {γ δ : Γ}
    {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0) (h1 : slVec (h γ) ξ = l • ξ)
    (h2 : slVec (h δ) ξ = m • ξ) : γ * δ = δ * γ := by
  by_contra hne
  have h3 : γ * δ * γ⁻¹ * δ⁻¹ ≠ 1 := fun h => hne (by rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h; exact h)
  have i1 : slVec (h γ)⁻¹ ξ = l⁻¹ • ξ := by rw [eq_inv_smul_iff₀ hl, ← slVec_smul, ← h1, slVec_inv_slVec]
  have i2 : slVec (h δ)⁻¹ ξ = m⁻¹ • ξ := by rw [eq_inv_smul_iff₀ hm, ← slVec_smul, ← h2, slVec_inv_slVec]
  have h4 : slVec (h (γ * δ * γ⁻¹ * δ⁻¹)) ξ = (1 : ℝ) • ξ := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, slVec_mul, slVec_mul, slVec_mul, i2, slVec_smul, i1, slVec_smul,
      slVec_smul, slVec_smul, h2, slVec_smul, slVec_smul, h1, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  have h5 := trSq_eq_of_eigen hξ one_ne_zero h4
  have h6 : 4 < Matrix.trace (h (γ * δ * γ⁻¹ * δ⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := hh _ h3
  rw [h5] at h6; norm_num at h6

/-- The attracting points of two commuting elements coincide, or that of the first is that of the inverse of the second. -/
theorem planeDet_or_of_commute {A B : SL(2, ℝ)} (hc : A * B = B * A) {ξ η η' : Fin 2 → ℝ}
    (h1 : IsAttractingVec (pslMk A) ξ) (h2 : IsAttractingVec (pslMk B) η) (h3 : IsAttractingVec (pslMk B)⁻¹ η') :
    planeDet ξ η = 0 ∨ planeDet ξ η' = 0 := by
  obtain ⟨l, hl, e⟩ := exists_eigen h1
  have h4 : slVec A (slVec B ξ) = l • slVec B ξ := by rw [← slVec_mul, hc, slVec_mul, e, slVec_smul]
  have h5 : planeDet ξ (slVec B ξ) = 0 := by
    by_contra h0
    have := eigen_mul_eq_one e h4 h0
    nlinarith
  obtain ⟨r, hr⟩ := exists_eq_smul_of_planeDet_eq_zero h1.1 h5
  have hB : PSL2.IsHyperbolic (pslMk B) := by
    obtain ⟨m, hm, e'⟩ := exists_eigen h2
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    have ht := trSq_eq_of_eigen h2.1 hm0 e'
    change 4 < Matrix.trace (B : Matrix (Fin 2) (Fin 2) ℝ) ^ 2
    rw [ht]
    have : m * m⁻¹ = 1 := mul_inv_cancel₀ hm0
    have h7 : m - m⁻¹ ≠ 0 := fun h => by
      rw [← sub_eq_zero.1 h] at this; nlinarith
    have : 0 < (m - m⁻¹) ^ 2 := by positivity
    nlinarith
  rcases isAttracting_or_of_eigen hB h1.1 hr with h | h
  · exact Or.inl (h.planeDet_eq_zero h2)
  · exact Or.inr (h.planeDet_eq_zero h3)

variable [TopologicalSpace T] [PreconnectedSpace T]

/-- **Coincidences are constant in a connected family.** -/
theorem coinc_const (hc : ∀ γ, Continuous fun p => (h p γ : Matrix (Fin 2) (Fin 2) ℝ))
    (hh : ∀ p γ, γ ≠ 1 → PSL2.IsHyperbolic (pslMk (h p γ))) {γ δ : Γ} (hγ : γ ≠ 1) (hδ : δ ≠ 1) :
    (∀ p, coinc (h p γ) (h p δ) = 0) ∨ ∀ p, coinc (h p γ) (h p δ) ≠ 0 := by
  have hcc : ∀ α β, Continuous fun p => coinc (h p α) (h p β) := fun α β =>
    (((continuous_symA.comp (hc α)).mul (continuous_symC.comp (hc β))).sub
      (continuous_const.mul ((continuous_symB.comp (hc α)).mul (continuous_symB.comp (hc β))))).add
      ((continuous_symC.comp (hc α)).mul (continuous_symA.comp (hc β)))
  by_cases hcom : γ * δ = δ * γ
  · have hclopen : IsClopen {p | coinc (h p γ) (h p δ) = 0} := by
      refine ⟨isClosed_eq (hcc γ δ) continuous_const, ?_⟩
      have : {p | coinc (h p γ) (h p δ) = 0} = {p | coinc (h p γ) (h p δ⁻¹) ≠ 0} := by
        ext p
        obtain ⟨ξ, h1⟩ := exists_isAttracting (hh p γ hγ)
        obtain ⟨η, h2⟩ := exists_isAttracting (hh p δ hδ)
        obtain ⟨η', h3⟩ := exists_isAttracting (isHyperbolic_inv (hh p δ hδ))
        have h3' : IsAttractingVec (pslMk (h p δ⁻¹)) η' := by rw [map_inv]; exact h3
        have hor := planeDet_or_of_commute (by rw [← map_mul, hcom, map_mul]) h1 h2 h3
        rw [mem_setOf_eq, mem_setOf_eq, coinc_eq_zero_iff h1 h2, Ne, coinc_eq_zero_iff h1 h3']
        constructor
        · intro a b
          exact h2.planeDet_ne_zero h3 (planeDet_eq_zero_of_common h1.1
            (by rw [planeDet_swap, a, neg_zero]) (by rw [planeDet_swap, b, neg_zero]))
        · exact hor.resolve_right
      rw [this]
      exact (isClosed_eq (hcc γ δ⁻¹) continuous_const).isOpen_compl
    rcases isClopen_iff.1 hclopen with h0 | h0
    · right; intro p hp
      have : p ∈ ({p | coinc (h p γ) (h p δ) = 0} : Set T) := hp
      rw [h0] at this; exact this
    · left; intro p
      have : p ∈ ({p | coinc (h p γ) (h p δ) = 0} : Set T) := by rw [h0]; trivial
      exact this
  · right; intro p hp
    obtain ⟨ξ, h1⟩ := exists_isAttracting (hh p γ hγ)
    obtain ⟨η, h2⟩ := exists_isAttracting (hh p δ hδ)
    obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h1.1 ((coinc_eq_zero_iff h1 h2).1 hp)
    have hr : r ≠ 0 := fun h0 => h2.1 (by rw [h0, zero_smul])
    obtain ⟨l, hl, e⟩ := exists_eigen h1
    obtain ⟨m, hm, e'⟩ := exists_eigen h2
    rw [slVec_smul, smul_comm] at e'
    exact hcom (commute_of_common (hh p) h1.1 (by rintro rfl; norm_num at hl) (by rintro rfl; norm_num at hm) e
      (smul_right_injective _ hr e'))

/-- **(H3) in a connected family.** Let `h p : Γ → SL(2, ℝ)`, `p ∈ T`, be a family of representations, continuous on the
connected space `T`, all of whose non-trivial elements are hyperbolic. Then the attracting points are in the same cyclic
order for any two members of the family. -/
theorem cyclic (hc : ∀ γ, Continuous fun p => (h p γ : Matrix (Fin 2) (Fin 2) ℝ))
    (hh : ∀ p γ, γ ≠ 1 → PSL2.IsHyperbolic (pslMk (h p γ))) (p q : T) (γ₁ γ₂ γ₃ : Γ) (ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ)
    (h₁ : IsAttractingVec (pslMk (h p γ₁)) ξ₁) (h₂ : IsAttractingVec (pslMk (h p γ₂)) ξ₂)
    (h₃ : IsAttractingVec (pslMk (h p γ₃)) ξ₃) (k₁ : IsAttractingVec (pslMk (h q γ₁)) η₁)
    (k₂ : IsAttractingVec (pslMk (h q γ₂)) η₂) (k₃ : IsAttractingVec (pslMk (h q γ₃)) η₃) :
    0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃ := by
  have hne : ∀ γ ξ, IsAttractingVec (pslMk (h p γ)) ξ → γ ≠ 1 := by
    rintro γ ξ h' rfl
    obtain ⟨m, hm, e⟩ := exists_eigen h'
    rw [map_one, slVec_one] at e
    have : m = 1 := by
      have h0 : (m - 1) • ξ = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
      linarith [(smul_eq_zero.1 h0).resolve_right h'.1]
    rw [this] at hm; norm_num at hm
  -- a coincidence
  have hz : ∀ {γ δ ξ ξ' η η'}, IsAttractingVec (pslMk (h p γ)) ξ → IsAttractingVec (pslMk (h p δ)) ξ' →
      IsAttractingVec (pslMk (h q γ)) η → IsAttractingVec (pslMk (h q δ)) η' →
      (∀ r, coinc (h r γ) (h r δ) = 0) → planeDet ξ ξ' = 0 ∧ planeDet η η' = 0 := fun a b c d e =>
    ⟨(coinc_eq_zero_iff a b).1 (e p), (coinc_eq_zero_iff c d).1 (e q)⟩
  rcases coinc_const hc hh (hne _ _ h₁) (hne _ _ h₂) with a | a
  · obtain ⟨b, b'⟩ := hz h₁ h₂ k₁ k₂ a
    simp [cyclicDet, b, b']
  rcases coinc_const hc hh (hne _ _ h₂) (hne _ _ h₃) with a' | a'
  · obtain ⟨b, b'⟩ := hz h₂ h₃ k₂ k₃ a'
    simp [cyclicDet, b, b']
  rcases coinc_const hc hh (hne _ _ h₃) (hne _ _ h₁) with a'' | a''
  · obtain ⟨b, b'⟩ := hz h₃ h₁ k₃ k₁ a''
    simp [cyclicDet, b, b']
  have hcont : Continuous fun r => cyc (h r γ₂) (h r γ₁) (h r γ₃) := by
    have hA := fun α => continuous_symA.comp (hc α)
    have hB := fun α => continuous_symB.comp (hc α)
    have hC := fun α => continuous_symC.comp (hc α)
    exact (((hA γ₂).mul (((hB γ₁).mul (hC γ₃)).sub ((hC γ₁).mul (hB γ₃)))).sub
      ((hB γ₂).mul (((hA γ₁).mul (hC γ₃)).sub ((hC γ₁).mul (hA γ₃))))).add
      ((hC γ₂).mul (((hA γ₁).mul (hB γ₃)).sub ((hB γ₁).mul (hA γ₃))))
  have hnz : ∀ r, cyc (h r γ₂) (h r γ₁) (h r γ₃) ≠ 0 := by
    intro r
    obtain ⟨ζ₁, l₁⟩ := exists_isAttracting (hh r γ₁ (hne _ _ h₁))
    obtain ⟨ζ₂, l₂⟩ := exists_isAttracting (hh r γ₂ (hne _ _ h₂))
    obtain ⟨ζ₃, l₃⟩ := exists_isAttracting (hh r γ₃ (hne _ _ h₃))
    obtain ⟨u, hu, e⟩ := exists_cyc l₂ l₁ l₃
    rw [e]
    refine mul_ne_zero hu.ne' (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
    · exact fun h0 => a r ((coinc_eq_zero_iff l₁ l₂).2 h0)
    · exact fun h0 => a' r ((coinc_eq_zero_iff l₂ l₃).2 h0)
    · exact fun h0 => a'' r ((coinc_eq_zero_iff l₃ l₁).2 h0)
  obtain ⟨u, hu, e⟩ := exists_cyc h₂ h₁ h₃
  obtain ⟨v, hv, e'⟩ := exists_cyc k₂ k₁ k₃
  have mono : ∀ r r', 0 < cyc (h r γ₂) (h r γ₁) (h r γ₃) → 0 < cyc (h r' γ₂) (h r' γ₁) (h r' γ₃) := by
    intro r r' h0
    by_contra h1
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨r', not_lt.1 h1⟩ ⟨r, h0.le⟩
    exact hnz x hx
  have key : 0 < cyc (h p γ₂) (h p γ₁) (h p γ₃) ↔ 0 < cyc (h q γ₂) (h q γ₁) (h q γ₃) := ⟨mono p q, mono q p⟩
  rwa [e, e', mul_pos_iff_of_pos_left hu, mul_pos_iff_of_pos_left hv] at key

end HolonomyFamily
/-! ## 2. The representations -/

namespace Torus

/-- `t`, `s` are the eigenvalues of the two generators; the condition says that the four intervals are disjoint. -/
def Adm (p : ℝ × ℝ) : Prop := 1 < p.1 ∧ 1 < p.2 ∧ 2 < (p.1 - 1) * (p.2 - 1)

/-- the parameters -/
abbrev Params := {p : ℝ × ℝ // Adm p}

theorem convex_adm : Convex ℝ {p : ℝ × ℝ | Adm p} := by
  rintro ⟨t, s⟩ ⟨h1, h2, h3⟩ ⟨t', s'⟩ ⟨h1', h2', h3'⟩ a b ha hb hab
  simp only at h1 h2 h3 h1' h2' h3'
  have e1 : a * t + b * t' - 1 = a * (t - 1) + b * (t' - 1) := by linear_combination hab
  have e2 : a * s + b * s' - 1 = a * (s - 1) + b * (s' - 1) := by linear_combination hab
  have hu : 0 < t - 1 := by linarith
  have hv : 0 < s - 1 := by linarith
  have hu' : 0 < t' - 1 := by linarith
  have hv' : 0 < s' - 1 := by linarith
  set u := t - 1
  set v := s - 1
  set u' := t' - 1
  set v' := s' - 1
  have hab' : 0 < a ∨ 0 < b := by
    by_contra h; push Not at h; linarith [h.1, h.2]
  have hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < a * x + b * y := fun x y hx hy => by
    rcases hab' with h | h
    · have := mul_pos h hx; have := mul_nonneg hb hy.le; linarith
    · have := mul_pos h hy; have := mul_nonneg ha hx.le; linarith
  have h4 : 4 < u * v' + u' * v := by
    have p1 : 0 < u * v' + u' * v := by positivity
    have p2 : 4 < (u * v) * (u' * v') := by nlinarith
    nlinarith [sq_nonneg (u * v' - u' * v)]
  have key : 2 < (a * u + b * u') * (a * v + b * v') := by
    have e : (a * u + b * u') * (a * v + b * v') - 2 =
        a * (a * (u * v - 2)) + b * (b * (u' * v' - 2)) + a * (b * (u * v' + u' * v - 4)) + 2 * ((a + b) ^ 2 - 1) := by ring
    have h5 := hpos (a * (u * v - 2) + b * (u * v' + u' * v - 4)) (b * (u' * v' - 2) + a * (u * v' + u' * v - 4))
      (hpos _ _ (by linarith) (by linarith)) (by rcases hab' with h | h
                                                 · have := mul_pos h (sub_pos.2 h4); have := mul_nonneg hb (sub_pos.2 h3').le; linarith
                                                 · have := mul_pos h (sub_pos.2 h3'); have := mul_nonneg ha (sub_pos.2 h4).le; linarith)
    rw [hab] at e
    have h6 : 0 ≤ a * (a * (u * v - 2)) := mul_nonneg ha (mul_nonneg ha (by linarith))
    have h7 : 0 ≤ b * (b * (u' * v' - 2)) := mul_nonneg hb (mul_nonneg hb (by linarith))
    have h8 : 0 ≤ a * (b * (u * v' + u' * v - 4)) := mul_nonneg ha (mul_nonneg hb (by linarith))
    nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  · linarith [hpos _ _ hu hu']
  · linarith [hpos _ _ hv hv']
  · rw [e1, e2]; exact key

instance : PreconnectedSpace Params := Subtype.preconnectedSpace convex_adm.isPreconnected

variable (p : Params)

/-- the eigenvalue of the generator `j` -/
def par (j : Bool) : ℝ := cond j p.1.1 p.1.2

theorem one_lt_par (j : Bool) : 1 < par p j := by cases j; exacts [p.2.2.1, p.2.1]

theorem two_lt_par (j : Bool) : 2 < (par p j - 1) * (par p (!j) - 1) := by
  have := p.2.2.2
  cases j
  · change 2 < (p.1.2 - 1) * (p.1.1 - 1); linarith
  · exact this

/-- `A = diag(t, t⁻¹)`, of axis `0, ∞`, and `B`, of axis `−1, 1` and eigenvalue `s`. The two axes are perpendicular. -/
def gen : Bool → SL(2, ℝ)
  | true => ⟨!![p.1.1, 0; 0, p.1.1⁻¹], by
      have : p.1.1 ≠ 0 := by have := p.2.1; linarith
      rw [Matrix.det_fin_two_of, mul_inv_cancel₀ this]; norm_num⟩
  | false => ⟨!![(p.1.2 + p.1.2⁻¹) / 2, (p.1.2 - p.1.2⁻¹) / 2; (p.1.2 - p.1.2⁻¹) / 2, (p.1.2 + p.1.2⁻¹) / 2], by
      have : p.1.2 ≠ 0 := by have := p.2.2.1; linarith
      rw [Matrix.det_fin_two_of]; linear_combination mul_inv_cancel₀ this⟩

/-- the representation of the free group -/
def hom : FreeGroup Bool →* SL(2, ℝ) := FreeGroup.lift (gen p)

theorem continuous_hom (γ : FreeGroup Bool) : Continuous fun p => (hom p γ : Matrix (Fin 2) (Fin 2) ℝ) := by
  have c1 : Continuous fun p : Params => p.1.1 := continuous_fst.comp continuous_subtype_val
  have c2 : Continuous fun p : Params => p.1.2 := continuous_snd.comp continuous_subtype_val
  have c1' : Continuous fun p : Params => p.1.1⁻¹ := c1.inv₀ fun p => by have := p.2.1; linarith
  have c2' : Continuous fun p : Params => p.1.2⁻¹ := c2.inv₀ fun p => by have := p.2.2.1; linarith
  have hg : ∀ j, Continuous fun p => (gen p j : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro j
    refine continuous_matrix fun a b => ?_
    cases j <;> fin_cases a <;> fin_cases b <;> simp [gen] <;> fun_prop
  induction γ using FreeGroup.induction_on with
  | C1 => simpa using continuous_const
  | of j => simpa [hom] using hg j
  | inv_of j _ =>
    have : (fun p => (hom p (FreeGroup.of j)⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun p => (gen p j : Matrix (Fin 2) (Fin 2) ℝ).adjugate := by
      ext1 p; rw [map_inv, Matrix.SpecialLinearGroup.coe_inv]; simp [hom]
    exact this ▸ (hg j).matrix_adjugate
  | mul a b ha hb =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul]; exact ha.matrix_mul hb

/-! ## 3. Ping-pong -/

/-- the coordinate that the generator `j` multiplies by its eigenvalue -/
def uu (j : Bool) (ξ : Fin 2 → ℝ) : ℝ := cond j (ξ 0) (ξ 0 + ξ 1)
/-- the coordinate that the generator `j` divides by its eigenvalue -/
def ww (j : Bool) (ξ : Fin 2 → ℝ) : ℝ := cond j (ξ 1) (ξ 0 - ξ 1)

/-- a letter -/
def letter (x : Bool × Bool) : SL(2, ℝ) := cond x.2 (gen p x.1) (gen p x.1)⁻¹

/-- The interval of a letter: `cone x ξ ≥ 0` on the closed one, `> 0` on the open one. -/
def cone (x : Bool × Bool) (ξ : Fin 2 → ℝ) : ℝ :=
  cond x.2 (uu x.1 ξ ^ 2 - par p x.1 ^ 2 * ww x.1 ξ ^ 2) (ww x.1 ξ ^ 2 - par p x.1 ^ 2 * uu x.1 ξ ^ 2)

/-- the square of the norm of `ℝ²` -/
def nsq (ξ : Fin 2 → ℝ) : ℝ := ξ 0 ^ 2 + ξ 1 ^ 2

theorem nsq_eq (j : Bool) (ξ : Fin 2 → ℝ) : uu j ξ ^ 2 + ww j ξ ^ 2 = cond j 1 2 * nsq ξ := by
  cases j <;> simp only [uu, ww, nsq, cond_true, cond_false] <;> ring

theorem nsq_nonneg (ξ : Fin 2 → ℝ) : 0 ≤ nsq ξ := by unfold nsq; positivity

theorem nsq_pos {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : 0 < nsq ξ := Pants.sq_add_sq_pos h

theorem nsq_smul (r : ℝ) (ξ : Fin 2 → ℝ) : nsq (r • ξ) = r ^ 2 * nsq ξ := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul]; ring

theorem cone_smul (x : Bool × Bool) (r : ℝ) (ξ : Fin 2 → ℝ) : cone p x (r • ξ) = r ^ 2 * cone p x ξ := by
  obtain ⟨j, a⟩ := x
  cases j <;> cases a <;> simp only [cone, uu, ww, cond_true, cond_false, Pi.smul_apply, smul_eq_mul] <;> ring

theorem gen_coord (j : Bool) (ξ : Fin 2 → ℝ) : uu j (slVec (gen p j) ξ) = par p j * uu j ξ ∧
    ww j (slVec (gen p j) ξ) = (par p j)⁻¹ * ww j ξ := by
  cases j <;> constructor <;> simp [uu, ww, par, gen, slVec_zero_eq, slVec_one_eq] <;> ring

theorem gen_inv_coord (j : Bool) (ξ : Fin 2 → ℝ) : uu j (slVec (gen p j)⁻¹ ξ) = (par p j)⁻¹ * uu j ξ ∧
    ww j (slVec (gen p j)⁻¹ ξ) = par p j * ww j ξ := by
  have hk : par p j ≠ 0 := by have := one_lt_par p j; linarith
  obtain ⟨h1, h2⟩ := gen_coord p j (slVec (gen p j)⁻¹ ξ)
  rw [slVec_slVec_inv] at h1 h2
  exact ⟨by rw [h1, inv_mul_cancel_left₀ hk], by rw [h2, mul_inv_cancel_left₀ hk]⟩

/-- A letter takes the complement of the interval of its inverse on its own interval. -/
theorem cone_letter (x : Bool × Bool) (ξ : Fin 2 → ℝ) :
    cone p x (slVec (letter p x) ξ) = -cone p (x.1, !x.2) ξ := by
  obtain ⟨j, a⟩ := x
  have hk : par p j ≠ 0 := by have := one_lt_par p j; linarith
  cases a
  · simp only [cone, letter, cond_false, Bool.not_false, cond_true]
    rw [(gen_inv_coord p j ξ).1, (gen_inv_coord p j ξ).2]; field_simp; ring
  · simp only [cone, letter, cond_false, Bool.not_true, cond_true]
    rw [(gen_coord p j ξ).1, (gen_coord p j ξ).2]; field_simp; ring

theorem num_spread {l u w : ℝ} (hl : 1 < l) (h : 0 ≤ u ^ 2 - l ^ 2 * w ^ 2) :
    (l - 1) ^ 2 * (u - w) ^ 2 ≤ (l + 1) ^ 2 * (u + w) ^ 2 := by
  have h1 : |l * w| ≤ |u| := sq_le_sq.1 (by nlinarith)
  have h2 : |w| ≤ |l * w| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < l)]; nlinarith [abs_nonneg w]
  have h3 : |w| ≤ |l * u| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < l)]; nlinarith [abs_nonneg u]
  have e : (l + 1) ^ 2 * (u + w) ^ 2 - (l - 1) ^ 2 * (u - w) ^ 2 = 4 * ((u + l * w) * (l * u + w)) := by ring
  have h4 : 0 ≤ (u + l * w) * (l * u + w) := by
    rcases le_total 0 u with hu | hu
    · have hlu : 0 ≤ l * u := by positivity
      rw [abs_of_nonneg hu] at h1; rw [abs_of_nonneg hlu] at h3
      exact mul_nonneg (by linarith [neg_abs_le (l * w)]) (by linarith [neg_abs_le w])
    · have hlu : l * u ≤ 0 := by nlinarith
      rw [abs_of_nonpos hu] at h1; rw [abs_of_nonpos hlu] at h3
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [le_abs_self (l * w)]) (by linarith [le_abs_self w])
  linarith

theorem num_lt {k l : ℝ} (hl : 1 < l) (h : 2 < (k - 1) * (l - 1)) : (l + 1) ^ 2 < k ^ 2 * (l - 1) ^ 2 := by
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (by nlinarith) (by linarith) two_ne_zero

theorem num_excl {k l U W : ℝ} (hl : 1 < l) (h : 2 < (k - 1) * (l - 1))
    (h1 : (l - 1) ^ 2 * W ^ 2 ≤ (l + 1) ^ 2 * U ^ 2) (h2 : 0 < U ^ 2 + W ^ 2) : W ^ 2 - k ^ 2 * U ^ 2 < 0 := by
  have h3 := num_lt hl h
  have h4 : 0 < (l - 1) ^ 2 := by have : 0 < l - 1 := by linarith
                                  positivity
  have hU : 0 < U ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg U) fun h0 => ?_
    rw [← h0] at h1 h2; nlinarith
  by_contra h5
  nlinarith [mul_pos (sub_pos.2 h3) hU, mul_nonneg h4.le (not_lt.1 h5)]

/-- What the interval of `y` gives for the coordinates of another letter `x`. -/
theorem spread {x y : Bool × Bool} (hxy : x.1 = y.1 → x.2 = y.2) {ξ : Fin 2 → ℝ} (h : 0 ≤ cone p y ξ) :
    cond x.2 ((par p (!x.1) - 1) ^ 2 * ww x.1 ξ ^ 2 ≤ (par p (!x.1) + 1) ^ 2 * uu x.1 ξ ^ 2)
      ((par p (!x.1) - 1) ^ 2 * uu x.1 ξ ^ 2 ≤ (par p (!x.1) + 1) ^ 2 * ww x.1 ξ ^ 2) := by
  obtain ⟨j, a⟩ := x
  obtain ⟨i, b⟩ := y
  have hk := one_lt_par p j
  have hl := one_lt_par p (!j)
  by_cases hij : i = j
  · subst hij
    have hab := hxy rfl
    simp only at hab; subst hab
    have aux : ∀ U W : ℝ, 0 ≤ U ^ 2 - par p i ^ 2 * W ^ 2 → (par p (!i) - 1) ^ 2 * W ^ 2 ≤ (par p (!i) + 1) ^ 2 * U ^ 2 := by
      intro U W h
      have h1 : W ^ 2 ≤ U ^ 2 := by
        have : 1 < par p i ^ 2 := by nlinarith
        nlinarith [sq_nonneg W]
      exact mul_le_mul (by nlinarith) h1 (sq_nonneg _) (sq_nonneg _)
    cases a
    · exact aux _ _ h
    · exact aux _ _ h
  · obtain rfl : i = !j := by cases i <;> cases j <;> simp_all
    have h1 := fun u w => num_spread (u := u) (w := w) hl
    cases j <;> cases a <;> cases b <;>
      simp only [cone, uu, ww, cond_true, cond_false, Bool.not_true, Bool.not_false] at h h1 ⊢
    · linarith [h1 (ξ 1) (-ξ 0) (by linarith)]
    · linarith [h1 (ξ 0) (-ξ 1) (by linarith)]
    · linarith [h1 (ξ 1) (ξ 0) (by linarith)]
    · linarith [h1 (ξ 0) (ξ 1) (by linarith)]
    · linarith [h1 (ξ 0 - ξ 1) (-(ξ 0 + ξ 1)) (by linarith)]
    · linarith [h1 (ξ 0 + ξ 1) (-(ξ 0 - ξ 1)) (by linarith)]
    · linarith [h1 (ξ 0 - ξ 1) (ξ 0 + ξ 1) (by linarith)]
    · linarith [h1 (ξ 0 + ξ 1) (ξ 0 - ξ 1) (by linarith)]

/-- The four closed intervals are disjoint. -/
theorem excl {y z : Bool × Bool} (hzy : z ≠ y) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : 0 ≤ cone p y ξ) : cone p z ξ < 0 := by
  obtain ⟨j, a⟩ := z
  have h1 := spread p (x := (j, !a)) (y := y) (fun h1 => by
    by_contra h2
    refine hzy (Prod.ext h1 ?_)
    revert h2; cases a <;> cases y.2 <;> simp) h
  have h2 : 0 < uu j ξ ^ 2 + ww j ξ ^ 2 := by
    rw [nsq_eq]; have := nsq_pos hξ; cases j <;> simp only [cond_true, cond_false] <;> linarith
  have h3 := fun U W => num_excl (U := U) (W := W) (one_lt_par p (!j)) (two_lt_par p j)
  cases a
  · exact h3 _ _ h1 h2
  · exact h3 _ _ h1 (by linarith)

theorem num_exp {k l : ℝ} (hk : 1 < k) (hl : 1 < l) (h : 2 < (k - 1) * (l - 1)) : ∃ κ : ℝ, 1 < κ ∧ ∀ U W : ℝ,
    (l - 1) ^ 2 * W ^ 2 ≤ (l + 1) ^ 2 * U ^ 2 → κ * (U ^ 2 + W ^ 2) ≤ (k * U) ^ 2 + (k⁻¹ * W) ^ 2 := by
  have h3 := num_lt hl h
  have h4 : 0 < (l - 1) ^ 2 := by have : 0 < l - 1 := by linarith
                                  positivity
  have hi : k⁻¹ ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hki : k ^ 2 * k⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
  set i := k⁻¹ ^ 2
  set N := (l - 1) ^ 2
  set M := (l + 1) ^ 2 with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  set ε := (1 - i) * (k ^ 2 * N - M) / (N + M) with hε
  have hε0 : 0 < ε := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hεe : ε * (N + M) = (1 - i) * (k ^ 2 * N - M) := div_mul_cancel₀ _ (by linarith)
  refine ⟨1 + ε, by linarith, fun U W h5 => ?_⟩
  have e1 : (k * U) ^ 2 + (k⁻¹ * W) ^ 2 - (U ^ 2 + W ^ 2) = (1 - i) * (k ^ 2 * U ^ 2 - W ^ 2) := by
    simp only [mul_pow]; linear_combination U ^ 2 * hki
  have h6 : N * (ε * (U ^ 2 + W ^ 2)) ≤ N * ((1 - i) * (k ^ 2 * U ^ 2 - W ^ 2)) := by
    calc N * (ε * (U ^ 2 + W ^ 2)) = ε * (N * U ^ 2 + N * W ^ 2) := by ring
      _ ≤ ε * (N * U ^ 2 + M * U ^ 2) := by gcongr
      _ = (ε * (N + M)) * U ^ 2 := by ring
      _ = (1 - i) * (k ^ 2 * N * U ^ 2 - M * U ^ 2) := by rw [hεe]; ring
      _ ≤ (1 - i) * (k ^ 2 * N * U ^ 2 - N * W ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_left h6 h4
  linarith

theorem exists_exp : ∃ κ : ℝ, 1 < κ ∧ ∀ (x y : Bool × Bool) (ξ : Fin 2 → ℝ), (x.1 = y.1 → x.2 = y.2) →
    0 ≤ cone p y ξ → κ * nsq ξ ≤ nsq (slVec (letter p x) ξ) := by
  choose κ h1 h2 using fun j => num_exp (one_lt_par p j) (one_lt_par p (!j)) (two_lt_par p j)
  refine ⟨min (κ true) (κ false), lt_min (h1 _) (h1 _), fun x y ξ hxy h => ?_⟩
  have h3 := spread p hxy h
  obtain ⟨j, a⟩ := x
  have h4 : min (κ true) (κ false) ≤ κ j := by cases j; exacts [min_le_right _ _, min_le_left _ _]
  have h5 : κ j * nsq ξ ≤ nsq (slVec (letter p (j, a)) ξ) := by
    have e := nsq_eq j ξ
    have e' := nsq_eq j (slVec (letter p (j, a)) ξ)
    have hc : (0 : ℝ) < cond j 1 2 := by cases j <;> norm_num
    refine le_of_mul_le_mul_left ?_ hc
    rw [← e']
    cases a
    · have h6 := h2 j _ _ h3
      simp only [letter, cond_false]
      rw [(gen_inv_coord p j ξ).1, (gen_inv_coord p j ξ).2]
      calc _ = κ j * (cond j 1 2 * nsq ξ) := by ring
        _ = κ j * (ww j ξ ^ 2 + uu j ξ ^ 2) := by rw [← e]; ring
        _ ≤ _ := by linarith
    · have h6 := h2 j _ _ h3
      simp only [letter, cond_true]
      rw [(gen_coord p j ξ).1, (gen_coord p j ξ).2]
      calc _ = κ j * (cond j 1 2 * nsq ξ) := by ring
        _ = κ j * (uu j ξ ^ 2 + ww j ξ ^ 2) := by rw [← e]
        _ ≤ _ := h6
  exact (mul_le_mul_of_nonneg_right h4 (nsq_nonneg ξ)).trans h5

/-- a factor of expansion -/
def kap : ℝ := (exists_exp p).choose

theorem one_lt_kap : 1 < kap p := (exists_exp p).choose_spec.1

theorem kap_le {x y : Bool × Bool} {ξ : Fin 2 → ℝ} (hxy : x.1 = y.1 → x.2 = y.2) (h : 0 ≤ cone p y ξ) :
    kap p * nsq ξ ≤ nsq (slVec (letter p x) ξ) := (exists_exp p).choose_spec.2 x y ξ hxy h

/-- the action of a word -/
def act (L : List (Bool × Bool)) (ξ : Fin 2 → ℝ) : Fin 2 → ℝ := slVec (hom p (FreeGroup.mk L)) ξ

theorem act_cons (x : Bool × Bool) (L : List (Bool × Bool)) (ξ : Fin 2 → ℝ) :
    act p (x :: L) ξ = slVec (letter p x) (act p L ξ) := by
  have e : FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L := by rw [FreeGroup.mul_mk]; rfl
  have e' : hom p (FreeGroup.mk [x]) = letter p x := by
    obtain ⟨j, a⟩ := x
    cases a <;> simp [hom, letter]
  rw [act, act, e, map_mul, e', slVec_mul]

theorem act_nil (ξ : Fin 2 → ℝ) : act p [] ξ = ξ := by
  rw [act, ← FreeGroup.one_eq_mk, map_one, slVec_one]

theorem act_append (L L' : List (Bool × Bool)) (ξ : Fin 2 → ℝ) : act p (L ++ L') ξ = act p L (act p L' ξ) := by
  rw [act, act, act, ← FreeGroup.mul_mk, map_mul, slVec_mul]

theorem act_ne_zero (L : List (Bool × Bool)) {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : act p L ξ ≠ 0 := slVec_ne_zero _ h

theorem act_smul (L : List (Bool × Bool)) (r : ℝ) (ξ : Fin 2 → ℝ) : act p L (r • ξ) = r • act p L ξ := slVec_smul _ _ _

theorem reduced_tail {x : Bool × Bool} {L : List (Bool × Bool)} (h : FreeGroup.IsReduced (x :: L)) :
    FreeGroup.IsReduced L := by
  cases L with
  | nil => exact FreeGroup.IsReduced.nil
  | cons y L => exact (FreeGroup.isReduced_cons_cons.1 h).2

/-- **Ping-pong**, one letter: the letter `x` takes the closed interval of `y ≠ x⁻¹` in the open interval of `x`. -/
theorem step {x y : Bool × Bool} (hxy : x.1 = y.1 → x.2 = y.2) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : 0 ≤ cone p y ξ) :
    0 < cone p x (slVec (letter p x) ξ) := by
  rw [cone_letter, neg_pos]
  refine excl p (fun h1 => ?_) hξ h
  subst h1
  have h2 := hxy rfl
  cases h4 : x.2 <;> simp [h4] at h2

/-- **Ping-pong.** If `L z` is a reduced word, then `L` takes the closed interval of `z` in that of its first letter,
and multiplies the squares of the norms by `κ ^ |L|` at least. -/
theorem word {L : List (Bool × Bool)} {z : Bool × Bool} (hL : FreeGroup.IsReduced (L ++ [z])) {ξ : Fin 2 → ℝ}
    (hξ : ξ ≠ 0) (hz : 0 ≤ cone p z ξ) : (∀ y ∈ (L ++ [z]).head?, 0 ≤ cone p y (act p L ξ)) ∧
      kap p ^ L.length * nsq ξ ≤ nsq (act p L ξ) := by
  induction L with
  | nil => simp [act_nil, hz]
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := ih (reduced_tail hL)
    have hk := one_lt_kap p
    obtain ⟨y, hy⟩ : ∃ y, y ∈ (L ++ [z]).head? := by cases L <;> simp
    have hxy : x.1 = y.1 → x.2 = y.2 := by
      cases L with
      | nil => simp at hy; subst hy; exact (FreeGroup.isReduced_cons_cons.1 hL).1
      | cons y' L => simp at hy; subst hy; exact (FreeGroup.isReduced_cons_cons.1 hL).1
    rw [act_cons]
    refine ⟨?_, ?_⟩
    · simpa using (step p hxy (act_ne_zero p L hξ) (h1 y hy)).le
    · calc _ = kap p * (kap p ^ L.length * nsq ξ) := by rw [List.length_cons, pow_succ]; ring
        _ ≤ kap p * nsq (act p L ξ) := by gcongr
        _ ≤ _ := kap_le p hxy (h1 y hy)

/-- The same, in the open interval. -/
theorem word_open {x : Bool × Bool} {L : List (Bool × Bool)} {z : Bool × Bool} (hL : FreeGroup.IsReduced (x :: L ++ [z]))
    {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (hz : 0 ≤ cone p z ξ) : 0 < cone p x (act p (x :: L) ξ) := by
  obtain ⟨h1, -⟩ := word p (reduced_tail hL) hξ hz
  rw [act_cons]
  cases L with
  | nil => exact step p (FreeGroup.isReduced_cons_cons.1 hL).1 (act_ne_zero p _ hξ) (h1 z (by simp))
  | cons y L => exact step p (FreeGroup.isReduced_cons_cons.1 hL).1 (act_ne_zero p _ hξ) (h1 y (by simp))

/-- **No element `≠ 1` fixes a point off the four open intervals.** -/
theorem free {γ : FreeGroup Bool} (hγ : γ ≠ 1) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : ∀ z, cone p z ξ ≤ 0) {r : ℝ}
    (hr : slVec (hom p γ) ξ = r • ξ) : False := by
  have hr' : act p γ.toWord ξ = r • ξ := by rw [act, FreeGroup.mk_toWord, hr]
  have hL := FreeGroup.isReduced_toWord (x := γ)
  have hne : γ.toWord ≠ [] := fun h => hγ (FreeGroup.toWord_eq_nil_iff.1 h)
  generalize γ.toWord = L at hr' hL hne
  obtain ⟨L, z, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
  rw [List.concat_eq_append] at hr' hL
  rw [act_append, act_cons, act_nil] at hr'
  have h1 : 0 ≤ cone p z (slVec (letter p z) ξ) := by rw [cone_letter]; linarith [h (z.1, !z.2)]
  have h0 : slVec (letter p z) ξ ≠ 0 := slVec_ne_zero _ hξ
  cases L with
  | nil =>
    rw [act_nil] at hr'
    have h2 := step p (x := z) (y := z) (fun _ => rfl) h0 h1
    rw [hr', slVec_smul, hr', cone_smul, cone_smul] at h2
    have := h z
    have h3 : 0 ≤ r ^ 2 * r ^ 2 := by positivity
    nlinarith
  | cons x L =>
    have h2 := word_open p hL h0 h1
    rw [hr', cone_smul] at h2
    have := h x
    nlinarith [sq_nonneg r]

/-! ## 4. (H2) and (H1) -/

/-- A matrix of determinant `1` that takes a closed interval in the open interval is hyperbolic. -/
theorem four_lt_of_interval (A : SL(2, ℝ)) {e₁ e₂ : Fin 2 → ℝ} (h0 : planeDet e₁ e₂ ≠ 0)
    (h : ∀ v, v ≠ 0 → 0 ≤ planeDet v e₂ * planeDet e₁ v → 0 < planeDet (slVec A v) e₂ * planeDet e₁ (slVec A v)) :
    4 < Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  have n1 : e₁ ≠ 0 := by rintro rfl; simp [planeDet] at h0
  have n2 : e₂ ≠ 0 := by rintro rfl; simp [planeDet] at h0
  set D := planeDet e₁ e₂
  set a := planeDet (slVec A e₁) e₂
  set c := planeDet e₁ (slVec A e₁)
  set b := planeDet (slVec A e₂) e₂
  set d := planeDet e₁ (slVec A e₂)
  have hac : 0 < a * c := h e₁ n1 (by rw [planeDet_self, mul_zero])
  have hbd : 0 < b * d := h e₂ n2 (by rw [planeDet_self, zero_mul])
  have hdet : a * d - b * c = D ^ 2 := by
    have h1 := sl_det_entries A
    simp only [a, b, c, d, D, planeDet, slVec_zero_eq, slVec_one_eq]
    linear_combination (e₁ 0 * e₂ 1 - e₁ 1 * e₂ 0) ^ 2 * h1
  have htr : a + d = Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * D := by
    simp only [a, d, D, planeDet, slVec_zero_eq, slVec_one_eq, Matrix.trace_fin_two]; ring
  have hab : 0 < a * b := by
    have ha : a ≠ 0 := by rintro h; rw [h] at hac; simp at hac
    have hb : b ≠ 0 := by rintro h; rw [h] at hbd; simp at hbd
    by_contra hn
    have hn' : a * b < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero ha hb)
    -- the vector `b² e₁ − a b e₂`
    have h3 := h (b ^ 2 • e₁ + (-(a * b)) • e₂) (fun h4 => by
      have h5 : planeDet (b ^ 2 • e₁ + (-(a * b)) • e₂) e₂ = b ^ 2 * D := by
        simp only [D, planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h4] at h5
      have h6 : planeDet 0 e₂ = 0 := by simp [planeDet]
      rw [h6] at h5
      exact mul_ne_zero (pow_ne_zero 2 hb) h0 h5.symm) (by
      have h5 : planeDet (b ^ 2 • e₁ + (-(a * b)) • e₂) e₂ * planeDet e₁ (b ^ 2 • e₁ + (-(a * b)) • e₂) =
          -(a * b) * (b * D) ^ 2 := by
        simp only [D, planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h5]; exact mul_nonneg (by linarith) (sq_nonneg _))
    have h7 : planeDet (slVec A (b ^ 2 • e₁ + (-(a * b)) • e₂)) e₂ = b ^ 2 * a + (-(a * b)) * b := by
      rw [HolonomyPair.slVec_add, slVec_smul, slVec_smul]
      simp only [a, b, planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h7] at h3
    have : b ^ 2 * a + (-(a * b)) * b = 0 := by ring
    rw [this, zero_mul] at h3; exact lt_irrefl _ h3
  have hbc : 0 < b * c := by
    by_contra hn
    have := mul_pos hac hab
    nlinarith [sq_nonneg a]
  have h8 : D ^ 2 < a * d := by linarith
  have h9 : 4 * D ^ 2 < Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 * D ^ 2 := by
    rw [← mul_pow, ← htr]; nlinarith [sq_nonneg (a - d)]
  exact lt_of_mul_lt_mul_right h9 (sq_nonneg D)

/-- the interval of a letter by its two ends -/
theorem exists_ends (x : Bool × Bool) : ∃ e₁ e₂ : Fin 2 → ℝ, planeDet e₁ e₂ ≠ 0 ∧
    ∀ ξ, cone p x ξ = planeDet ξ e₂ * planeDet e₁ ξ := by
  obtain ⟨j, a⟩ := x
  have hk := one_lt_par p j
  cases j <;> cases a
  · refine ⟨![par p false - 1, -(1 + par p false)], ![1 + par p false, 1 - par p false], ?_, fun ξ => ?_⟩
    · simp [planeDet]; nlinarith
    · simp [planeDet, cone, uu, ww]; ring
  · refine ⟨![1 - par p false, -(1 + par p false)], ![-(1 + par p false), 1 - par p false], ?_, fun ξ => ?_⟩
    · simp [planeDet]; nlinarith
    · simp [planeDet, cone, uu, ww]; ring
  · refine ⟨![1, -par p true], ![-1, -par p true], ?_, fun ξ => ?_⟩
    · simp [planeDet]; linarith
    · simp [planeDet, cone, uu, ww]; ring
  · refine ⟨![par p true, -1], ![par p true, 1], ?_, fun ξ => ?_⟩
    · simp [planeDet]; linarith
    · simp [planeDet, cone, uu, ww]; ring

/-- (H2) -/
theorem four_lt {γ : FreeGroup Bool} (hγ : γ ≠ 1) : 4 < Matrix.trace (hom p γ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  have hL := FreeGroup.isReduced_toWord (x := γ)
  set L := FreeGroup.reduceCyclically γ.toWord with hLdef
  have hcyc : FreeGroup.IsCyclicallyReduced L := FreeGroup.reduceCyclically.isCyclicallyReduced hL
  have e : γ = FreeGroup.mk (FreeGroup.reduceCyclically.conjugator γ.toWord) * FreeGroup.mk L *
      (FreeGroup.mk (FreeGroup.reduceCyclically.conjugator γ.toWord))⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, hLdef,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  rw [e, map_mul, map_mul, map_inv, sl_trace_conj]
  have hne : L ≠ [] := fun h => hγ (by rw [e, h, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel])
  obtain ⟨x, L', hxL⟩ := List.exists_cons_of_ne_nil hne
  rw [hxL] at hcyc ⊢
  have hred : FreeGroup.IsReduced (x :: L' ++ [x]) := by
    obtain ⟨h1, h2⟩ := hcyc
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨h1, List.isChain_singleton _, fun a ha b hb => ?_⟩
    simp at hb; subst hb
    exact h2 a ha x (by simp)
  obtain ⟨e₁, e₂, h0, h1⟩ := exists_ends p x
  refine four_lt_of_interval _ h0 fun v hv h2 => ?_
  rw [← h1] at h2 ⊢
  exact word_open p hred hv h2

theorem hyp {γ : FreeGroup Bool} (h : γ ≠ 1) : PSL2.IsHyperbolic (pslMk (hom p γ)) := four_lt p h

/-- a point off the four open intervals -/
theorem exists_off : ∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ ∀ z, cone p z ξ ≤ 0 := by
  have h0 : (![par p true, 1] : Fin 2 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 1
  have h1 : cone p (true, true) ![par p true, 1] = 0 := by simp [cone, uu, ww]
  refine ⟨_, h0, fun z => ?_⟩
  by_cases hz : z = (true, true)
  · rw [hz, h1]
  · exact (excl p hz h0 h1.ge).le

/-- (H1) -/
theorem finite_bounded (C : ℝ) : {γ | ∃ A : SL(2, ℝ), pslMk A = pslMk (hom p γ) ∧
    ∀ m n, |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite := by
  obtain ⟨ξ, hξ, hoff⟩ := exists_off p
  have hk := one_lt_kap p
  have hN := nsq_pos hξ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * C ^ 2) hk
  refine ((List.finite_length_le (Bool × Bool) n).preimage FreeGroup.toWord_injective.injOn).subset ?_
  rintro γ ⟨A, hA, hC⟩
  change γ.toWord.length ≤ n
  by_contra hlen
  have hb : nsq (slVec (hom p γ) ξ) ≤ 4 * C ^ 2 * nsq ξ := by
    have h1 : nsq (slVec (hom p γ) ξ) = nsq (slVec A ξ) := by
      rcases eq_or_eq_neg_of_pslMk_eq hA with h | h
      · rw [h]
      · rw [h, slVec_neg, ← neg_one_smul ℝ (slVec A ξ), nsq_smul]; ring
    rw [h1]
    have h2 : ∀ m n, (A : Matrix (Fin 2) (Fin 2) ℝ) m n ^ 2 ≤ C ^ 2 := fun m n =>
      sq_le_sq.2 ((hC m n).trans (le_abs_self C))
    have h3 : ∀ a b x y : ℝ, a ^ 2 ≤ C ^ 2 → b ^ 2 ≤ C ^ 2 → (a * x + b * y) ^ 2 ≤ 2 * C ^ 2 * (x ^ 2 + y ^ 2) := by
      intro a b x y ha hb
      nlinarith [sq_nonneg (a * x - b * y), mul_le_mul_of_nonneg_right ha (sq_nonneg x),
        mul_le_mul_of_nonneg_right hb (sq_nonneg y)]
    simp only [nsq, slVec_zero_eq, slVec_one_eq]
    linarith [h3 _ _ (ξ 0) (ξ 1) (h2 0 0) (h2 0 1), h3 _ _ (ξ 0) (ξ 1) (h2 1 0) (h2 1 1)]
  have hr' : act p γ.toWord ξ = slVec (hom p γ) ξ := by rw [act, FreeGroup.mk_toWord]
  have hL := FreeGroup.isReduced_toWord (x := γ)
  rw [← hr'] at hb
  generalize γ.toWord = L at hb hL hlen
  have hne : L ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨L, z, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
  rw [List.concat_eq_append] at hb hL hlen
  have h1 : 0 ≤ cone p z (slVec (letter p z) ξ) := by rw [cone_letter]; linarith [hoff (z.1, !z.2)]
  have h2 := (word p hL (slVec_ne_zero _ hξ) h1).2
  rw [act_append, act_cons, act_nil] at hb
  -- the first letter does not contract
  have h3 : nsq ξ ≤ nsq (slVec (letter p z) ξ) := by
    have h4 := hoff (z.1, !z.2)
    obtain ⟨j, a⟩ := z
    have hkj := one_lt_par p j
    have hc : (0 : ℝ) < cond j 1 2 := by cases j <;> norm_num
    refine le_of_mul_le_mul_left ?_ hc
    rw [← nsq_eq, ← nsq_eq]
    have aux : ∀ k U W : ℝ, 1 < k → W ^ 2 - k ^ 2 * U ^ 2 ≤ 0 → U ^ 2 + W ^ 2 ≤ (k * U) ^ 2 + (k⁻¹ * W) ^ 2 := by
      intro k U W hk h
      have hi : k⁻¹ ^ 2 < 1 := by rw [inv_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have hki : k ^ 2 * k⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by linarith), one_pow]
      have e1 : (k * U) ^ 2 + (k⁻¹ * W) ^ 2 - (U ^ 2 + W ^ 2) = (1 - k⁻¹ ^ 2) * (k ^ 2 * U ^ 2 - W ^ 2) := by
        simp only [mul_pow]; linear_combination U ^ 2 * hki
      have := mul_nonneg (sub_pos.2 hi).le (sub_nonneg.2 (sub_nonpos.1 h))
      linarith
    cases a
    · simp only [letter, cond_false]
      rw [(gen_inv_coord p j ξ).1, (gen_inv_coord p j ξ).2]
      linarith [aux _ _ _ hkj h4]
    · simp only [letter, cond_true]
      rw [(gen_coord p j ξ).1, (gen_coord p j ξ).2]
      exact aux _ _ _ hkj h4
  have h5 : n ≤ L.length := by simp at hlen; omega
  have h6 : kap p ^ n ≤ kap p ^ L.length := pow_le_pow_right₀ hk.le h5
  have h7 : 4 * C ^ 2 * nsq ξ < kap p ^ L.length * nsq (slVec (letter p z) ξ) :=
    calc _ < kap p ^ L.length * nsq ξ := mul_lt_mul_of_pos_right (hn.trans_le h6) hN
      _ ≤ _ := by gcongr
  linarith

/-! ## 5. The boundary loop -/

/-- the commutator `x y x⁻¹ y⁻¹` of the letters `x = (j, a)` and `y = (!j, b)` -/
def comm (j a b : Bool) : List (Bool × Bool) := [(j, a), (!j, b), (j, !a), (!j, !b)]

/-- the boundary loop, the commutator of the two generators -/
def loop : FreeGroup Bool :=
  FreeGroup.of true * FreeGroup.of false * (FreeGroup.of true)⁻¹ * (FreeGroup.of false)⁻¹

theorem loop_eq : loop = FreeGroup.mk (comm true true true) := rfl

theorem loop_inv_eq : loop⁻¹ = FreeGroup.mk (comm false true true) := by decide

theorem reduced_comm (j a b : Bool) : FreeGroup.IsReduced (comm j a b ++ [(j, a)]) := by
  cases j <;> cases a <;> cases b <;> simp [comm, FreeGroup.isReduced_cons_cons]

theorem comm_ne_one (j a b : Bool) : FreeGroup.mk (comm j a b) ≠ 1 := by
  cases j <;> cases a <;> cases b <;> decide

theorem loop_ne_one : loop ≠ 1 := comm_ne_one _ _ _

theorem act_comm_eq (j a b : Bool) (ξ : Fin 2 → ℝ) : act p (comm j a b) ξ = slVec (letter p (j, a))
    (slVec (letter p (!j, b)) (slVec (letter p (j, !a)) (slVec (letter p (!j, !b)) ξ))) := by
  rw [comm, act_cons, act_cons, act_cons, act_cons, act_nil]

theorem letter_inv (j a : Bool) (ξ : Fin 2 → ℝ) : slVec (letter p (j, a)) (slVec (letter p (j, !a)) ξ) = ξ := by
  cases a
  · exact slVec_inv_slVec _ _
  · exact slVec_slVec_inv _ _

/-- `f v` is, up to a positive factor, `det(v, C v)` for the commutator `C` whose axis passes the gap between the
intervals `(true, a)` and `(false, b)`; positive on the side of this gap. -/
def form (a b : Bool) (ξ : Fin 2 → ℝ) : ℝ :=
  -(p.1.2 ^ 2 + 1) * cond a (ξ 0 ^ 2 + p.1.1 ^ 2 * ξ 1 ^ 2) (p.1.1 ^ 2 * ξ 0 ^ 2 + ξ 1 ^ 2) +
    cond b 1 (-1) * ((p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) * (ξ 0 * ξ 1))

/-- the form of the gap between `(j, a)` and `(!j, b)` -/
def gap (j a b : Bool) (ξ : Fin 2 → ℝ) : ℝ := cond j (form p a b ξ) (form p b a ξ)

theorem gap_letter (j a b : Bool) (ξ : Fin 2 → ℝ) : gap p j a b (slVec (letter p (j, a)) ξ) = gap p (!j) b (!a) ξ := by
  have ht : p.1.1 ≠ 0 := by have := p.2.1; linarith
  have hs : p.1.2 ≠ 0 := by have := p.2.2.1; linarith
  cases j <;> cases a <;> cases b <;>
    simp [gap, form, letter, gen, slVec_zero_eq, slVec_one_eq, Matrix.adjugate_fin_two] <;> field_simp <;> ring

/-- the form of a gap is `≤ 0` on the two intervals that are not beside this gap -/
theorem gap_nonpos {j a b : Bool} {z : Bool × Bool} (h1 : z ≠ (j, a)) (h2 : z ≠ (!j, b)) {ξ : Fin 2 → ℝ}
    (h : 0 ≤ cone p z ξ) : gap p j a b ξ ≤ 0 := by
  have ht := p.2.1
  have hs := p.2.2.1
  have ht2 : 1 < p.1.1 ^ 2 := by nlinarith
  have hs2 : 1 < p.1.2 ^ 2 := by nlinarith
  -- the interval of the other end of the axis `0, ∞`
  have kA : ∀ (e x y : ℝ), (e = 1 ∨ e = -1) → 0 ≤ y ^ 2 - p.1.1 ^ 2 * x ^ 2 →
      -(p.1.2 ^ 2 + 1) * (x ^ 2 + p.1.1 ^ 2 * y ^ 2) +
        e * ((p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) * (x * y)) ≤ 0 := by
    intro e x y he h
    have h3 : |x| ≤ |y| := sq_le_sq.1 (by nlinarith [mul_nonneg (sub_pos.2 ht2).le (sq_nonneg x)])
    have h4 : e * (x * y) ≤ |x| * |y| := by
      rw [← abs_mul]
      rcases he with rfl | rfl
      · linarith [le_abs_self (x * y)]
      · linarith [neg_abs_le (x * y)]
    have h5 : 0 ≤ (|y| - |x|) * (p.1.1 ^ 2 * |y| - |x|) :=
      mul_nonneg (by linarith) (by nlinarith [abs_nonneg y, mul_nonneg (sub_pos.2 ht2).le (abs_nonneg y)])
    have h6 : (1 + p.1.1 ^ 2) * (|x| * |y|) ≤ x ^ 2 + p.1.1 ^ 2 * y ^ 2 := by
      rw [← sq_abs x, ← sq_abs y]; linarith
    have h7 : 0 ≤ (p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) := mul_nonneg (by nlinarith) (by positivity)
    have h8 := mul_le_mul_of_nonneg_left h4 h7
    have h9 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ p.1.2 ^ 2 + 1)
    have h10 : 0 ≤ (p.1.1 ^ 2 + 1) * (|x| * |y|) := by positivity
    nlinarith
  -- the interval of the other end of the axis `−1, 1`
  have kB : ∀ (e m x y : ℝ), 0 ≤ m → e * (x * y) ≤ 0 →
      -(p.1.2 ^ 2 + 1) * m + e * ((p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) * (x * y)) ≤ 0 := by
    intro e m x y hm h
    have h7 : 0 ≤ (p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) := mul_nonneg (by nlinarith) (by positivity)
    nlinarith [mul_nonneg h7 (neg_nonneg.2 h), mul_nonneg (by positivity : 0 ≤ p.1.2 ^ 2 + 1) hm]
  have kB' : ∀ U W : ℝ, 0 ≤ U ^ 2 - p.1.2 ^ 2 * W ^ 2 → W ^ 2 ≤ U ^ 2 := fun U W h => by
    nlinarith [mul_nonneg (sub_pos.2 hs2).le (sq_nonneg W)]
  have key : ∀ a b z, z ≠ (true, a) → z ≠ (false, b) → 0 ≤ cone p z ξ → form p a b ξ ≤ 0 := by
    rintro a b ⟨i, c⟩ h1 h2 h
    cases i
    · have hc : c = !b := by cases c <;> cases b <;> simp_all
      subst hc
      refine kB _ _ _ _ (by cases a <;> simp only [cond_true, cond_false] <;> positivity) ?_
      cases b <;> simp only [cone, uu, ww, par, cond_true, cond_false, Bool.not_true, Bool.not_false] at h ⊢ <;>
        linarith [kB' _ _ h]
    · have hc : c = !a := by cases c <;> cases a <;> simp_all
      subst hc
      have he : (cond b 1 (-1) : ℝ) = 1 ∨ (cond b 1 (-1) : ℝ) = -1 := by cases b <;> simp
      cases a <;> simp only [cone, uu, ww, par, cond_true, cond_false, Bool.not_true, Bool.not_false, form] at h ⊢
      · linarith [kA _ (ξ 1) (ξ 0) he h]
      · linarith [kA _ (ξ 0) (ξ 1) he h]
  cases j
  · exact key b a z h2 h1 h
  · exact key a b z h1 h2 h

/-- `det(v, C v)` for the boundary loop -/
theorem planeDet_loop (ξ : Fin 2 → ℝ) : planeDet ξ (slVec (hom p loop) ξ) =
    (p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 - 1) / (4 * p.1.2 ^ 2 * p.1.1 ^ 2) * gap p true true true ξ := by
  have ht : p.1.1 ≠ 0 := by have := p.2.1; linarith
  have hs : p.1.2 ≠ 0 := by have := p.2.2.1; linarith
  change planeDet ξ (act p (comm true true true) ξ) = _
  rw [act_comm_eq]
  simp [planeDet, gap, form, letter, gen, slVec_zero_eq, slVec_one_eq, Matrix.adjugate_fin_two]
  field_simp; ring

/-- no translate of `ξ` is off the four open intervals -/
def Lim (ξ : Fin 2 → ℝ) : Prop := ∀ δ, ∃ z, 0 < cone p z (slVec (hom p δ) ξ)

variable {p}

theorem Lim.slVec {ξ : Fin 2 → ℝ} (h : Lim p ξ) (δ : FreeGroup Bool) : Lim p (slVec (hom p δ) ξ) := fun ε => by
  rw [← slVec_mul, ← map_mul]; exact h _

theorem Lim.letter {ξ : Fin 2 → ℝ} (h : Lim p ξ) (x : Bool × Bool) : Lim p (GX.slVec (Torus.letter p x) ξ) := by
  have := h.slVec (FreeGroup.mk [x])
  rwa [show GX.slVec (hom p (FreeGroup.mk [x])) ξ = act p [x] ξ from rfl, act_cons, act_nil] at this

/-- One step along the arc that the boundary loop cuts off. -/
theorem walk_step {j a b : Bool} {ξ : Fin 2 → ℝ} (h : Lim p ξ) (h1 : 0 < gap p j a b ξ) (h2 : 0 < cone p (j, a) ξ) :
    Lim p (slVec (letter p (j, !a)) ξ) ∧ 0 < gap p (!j) b (!a) (slVec (letter p (j, !a)) ξ) ∧
      0 < cone p (!j, b) (slVec (letter p (j, !a)) ξ) ∧ kap p * nsq (slVec (letter p (j, !a)) ξ) ≤ nsq ξ := by
  have hL := h.letter (j, !a)
  have e := letter_inv p j a ξ
  have h3 : 0 < gap p (!j) b (!a) (slVec (letter p (j, !a)) ξ) := by rw [← gap_letter, e]; exact h1
  have h4 : cone p (j, !a) (slVec (letter p (j, !a)) ξ) < 0 := by
    have := cone_letter p (j, a) (slVec (letter p (j, !a)) ξ)
    rw [e] at this; simp only at this; linarith
  obtain ⟨z, hz⟩ := hL 1
  rw [map_one, slVec_one] at hz
  have hz1 : z = (!j, b) := by
    by_contra hz1
    have hz2 : z ≠ (!!j, !a) := by rw [Bool.not_not]; rintro rfl; linarith
    linarith [gap_nonpos p hz1 hz2 hz.le]
  subst hz1
  refine ⟨hL, h3, hz, ?_⟩
  have := kap_le p (x := (j, a)) (y := (!j, b)) (fun h => by cases j <;> simp at h) hz.le
  rwa [e] at this

/-- The inverse of the commutator contracts the arc towards its end. -/
theorem walk {j a b : Bool} {ξ : Fin 2 → ℝ} (h : Lim p ξ) (h1 : 0 < gap p j a b ξ) (h2 : 0 < cone p (j, a) ξ) :
    ∃ η, Lim p η ∧ gap p j a b η = gap p j a b ξ ∧ 0 < cone p (j, a) η ∧ kap p * nsq η ≤ nsq ξ := by
  obtain ⟨l1, g1, c1, n1⟩ := walk_step h h1 h2
  obtain ⟨l2, g2, c2, n2⟩ := walk_step l1 g1 c1
  obtain ⟨l3, g3, c3, n3⟩ := walk_step l2 g2 c2
  obtain ⟨l4, g4, c4, n4⟩ := walk_step l3 g3 c3
  simp only [Bool.not_not] at l2 g2 c2 n2 l3 g3 c3 n3 l4 g4 c4 n4
  refine ⟨_, l4, ?_, c4, ?_⟩
  · have e1 := gap_letter p j a b (slVec (letter p (j, !a)) ξ)
    rw [letter_inv] at e1
    have e2 := gap_letter p (!j) b (!a) (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ))
    rw [letter_inv] at e2
    simp only [Bool.not_not] at e2
    have e3 := gap_letter p j (!a) (!b) (slVec (letter p (j, a)) (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ)))
    have i3 := letter_inv p j (!a) (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ))
    rw [Bool.not_not] at i3
    rw [i3] at e3
    simp only [Bool.not_not] at e3
    have e4 := gap_letter p (!j) (!b) a (slVec (letter p (!j, b)) (slVec (letter p (j, a))
      (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ))))
    have i4 := letter_inv p (!j) (!b) (slVec (letter p (j, a)) (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ)))
    rw [Bool.not_not] at i4
    rw [i4] at e4
    simp only [Bool.not_not] at e4
    rw [e1, e2, e3, e4]
  · have hk := one_lt_kap p
    have a1 := fun v => nsq_nonneg v
    have : ∀ v, nsq v ≤ kap p * nsq v := fun v => by nlinarith [a1 v]
    linarith [this (slVec (letter p (j, !a)) ξ), this (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ)),
      this (slVec (letter p (j, a)) (slVec (letter p (!j, !b)) (slVec (letter p (j, !a)) ξ)))]

/-- **The gap is not a limit**: a point of the arc that the boundary loop cuts off has a translate off the four open
intervals. -/
theorem gap_nonpos_of_lim {ξ : Fin 2 → ℝ} (h : Lim p ξ) : gap p true true true ξ ≤ 0 := by
  by_contra h0
  push Not at h0
  have hk := one_lt_kap p
  -- the walk goes on for ever and the norm goes to `0`
  have key : ∀ j a b, 0 < gap p j a b ξ → 0 < cone p (j, a) ξ → False := by
    intro j a b g c
    have iter : ∀ n : ℕ, ∃ η, Lim p η ∧ gap p j a b η = gap p j a b ξ ∧ 0 < cone p (j, a) η ∧ kap p ^ n * nsq η ≤ nsq ξ := by
      intro n
      induction n with
      | zero => exact ⟨ξ, h, rfl, c, by simp⟩
      | succ n ih =>
        obtain ⟨η, l, g', c', hn⟩ := ih
        obtain ⟨η', l', g'', c'', hn'⟩ := walk l (g' ▸ g) c'
        refine ⟨η', l', g''.trans g', c'', ?_⟩
        calc _ = kap p ^ n * (kap p * nsq η') := by rw [pow_succ]; ring
          _ ≤ kap p ^ n * nsq η := by gcongr
          _ ≤ _ := hn
    set C := (p.1.2 ^ 2 - 1) * (p.1.1 ^ 2 + 1) with hC
    have hC0 : 0 < C := mul_pos (by nlinarith [p.2.2.1]) (by positivity)
    have hf : ∀ a b η, form p a b η ≤ C * nsq η := by
      intro a b η
      have h1 : 0 ≤ (p.1.2 ^ 2 + 1) * cond a (η 0 ^ 2 + p.1.1 ^ 2 * η 1 ^ 2) (p.1.1 ^ 2 * η 0 ^ 2 + η 1 ^ 2) := by
        cases a <;> simp only [cond_true, cond_false] <;> positivity
      have h2 : cond b 1 (-1) * (η 0 * η 1) ≤ nsq η := by
        cases b <;> simp only [cond_true, cond_false, nsq] <;> nlinarith [sq_nonneg (η 0 - η 1), sq_nonneg (η 0 + η 1)]
      have h3 := mul_le_mul_of_nonneg_left h2 hC0.le
      unfold form; rw [← hC]; linarith
    have hg : ∀ η, gap p j a b η ≤ C * nsq η := fun η => by cases j; exacts [hf _ _ _, hf _ _ _]
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * nsq ξ / gap p j a b ξ) hk
    obtain ⟨η, -, g', -, hn'⟩ := iter n
    rw [div_lt_iff₀ g] at hn
    have h1 := hg η
    rw [g'] at h1
    have h2 : 0 < kap p ^ n := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2.le
    have h4 := mul_le_mul_of_nonneg_left hn' hC0.le
    linarith
  obtain ⟨z, hz⟩ := h 1
  rw [map_one, slVec_one] at hz
  by_cases h1 : z = (true, true)
  · subst h1; exact key true true true h0 hz
  by_cases h2 : z = (false, true)
  · subst h2; exact key false true true h0 hz
  · linarith [gap_nonpos p (j := true) h1 h2 hz.le]

/-- The attracting points are limits. -/
theorem lim_of_eigen {γ : FreeGroup Bool} (hγ : γ ≠ 1) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) {r : ℝ}
    (hr : slVec (hom p γ) ξ = r • ξ) : Lim p ξ := by
  intro δ
  by_contra h
  push Not at h
  refine free p (γ := δ * γ * δ⁻¹) (fun h1 => hγ (conj_eq_one_iff.1 h1)) (slVec_ne_zero _ hξ) h (r := r) ?_
  rw [map_mul, map_mul, map_inv, slVec_mul, slVec_mul, slVec_inv_slVec, hr, slVec_smul]

/-! ## 6. The centraliser of the boundary loop -/

/-- The attracting point of a commutator is in the open interval of its first letter. -/
theorem open_first {j a b : Bool} {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) {m : ℝ} (hm : 1 < m ^ 2)
    (h : act p (comm j a b) ξ = m • ξ) : 0 < cone p (j, a) ξ := by
  obtain ⟨z, hz⟩ := lim_of_eigen (comm_ne_one j a b) hξ h 1
  rw [map_one, slVec_one] at hz
  by_cases hzb : z = (!j, b)
  · exfalso
    subst hzb
    -- the inverse of the commutator expands there
    have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
    have hinv : act p (comm (!j) b a) (m • ξ) = ξ := by
      rw [← h, ← act_append, act]
      have : FreeGroup.mk (comm (!j) b a ++ comm j a b) = 1 := by cases j <;> cases a <;> cases b <;> decide
      rw [this, map_one, slVec_one]
    have h1 := (word p (reduced_comm (!j) b a) hξ hz.le).2
    rw [act_smul] at hinv
    have h2 : nsq ξ = m ^ 2 * nsq (act p (comm (!j) b a) ξ) := by rw [← nsq_smul, hinv]
    have h3 := nsq_pos hξ
    have h4 : 1 < kap p ^ (comm (!j) b a).length := one_lt_pow₀ (one_lt_kap p) (by simp [comm])
    have h5 := nsq_nonneg (act p (comm (!j) b a) ξ)
    nlinarith
  · have hred : FreeGroup.IsReduced (comm j a b ++ [z]) := by
      obtain ⟨i, c⟩ := z
      revert hzb
      cases j <;> cases a <;> cases b <;> cases i <;> cases c <;>
        simp [comm, FreeGroup.isReduced_cons_cons]
    have h1 := word_open p hred hξ hz.le
    change 0 < cone p (j, a) (act p (comm j a b) ξ) at h1
    rw [h, cone_smul] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg m)

/-- The next point of the itinerary. -/
theorem comm_next {j a b : Bool} {ξ : Fin 2 → ℝ} {m : ℝ} (h : act p (comm j a b) ξ = m • ξ) :
    act p (comm (!j) b (!a)) (slVec (letter p (j, !a)) ξ) = m • slVec (letter p (j, !a)) ξ := by
  rw [← slVec_smul, ← h, act_comm_eq, act_comm_eq]
  have := letter_inv p j (!a)
  simp only [Bool.not_not] at this ⊢
  rw [this, letter_inv]

/-- Peel off one letter. -/
theorem peel {x y : Bool × Bool} {L : List (Bool × Bool)} (hL : FreeGroup.IsReduced (L ++ [x])) {ξ η : Fin 2 → ℝ}
    (hξ : ξ ≠ 0) (hη : η ≠ 0) (hx : 0 < cone p x ξ) (hy : 0 < cone p y η) {r : ℝ} (h : act p L ξ = r • η) :
    (L = [] ∧ y = x) ∨ ∃ L', L = y :: L' ∧ act p L' ξ = r • slVec (letter p (y.1, !y.2)) η := by
  have hr : r ≠ 0 := by rintro rfl; exact act_ne_zero p L hξ (by rw [h, zero_smul])
  cases L with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    rw [act_nil] at h
    by_contra hne
    have h1 := excl p hne hξ hx.le
    rw [h, cone_smul] at h1
    nlinarith [sq_nonneg r]
  | cons z L =>
    right
    have h1 := word_open p hL hξ hx.le
    rw [h, cone_smul] at h1
    have hz : z = y := by
      by_contra hne
      have h2 := excl p hne hη hy.le
      nlinarith [sq_nonneg r]
    subst hz
    refine ⟨L, rfl, ?_⟩
    rw [act_cons] at h
    have h2 := letter_inv p z.1 (!z.2) (act p L ξ)
    rw [Bool.not_not, h, slVec_smul] at h2
    exact h2.symm

/-- A word that fixes the attracting point of a commutator, and does not end by the inverse of its first letter,
begins by this commutator. -/
theorem peel_comm {j a b : Bool} {L : List (Bool × Bool)} (hL : FreeGroup.IsReduced (L ++ [(j, a)])) (hne : L ≠ [])
    {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) {m r : ℝ} (hm : 1 < m ^ 2) (h : act p (comm j a b) ξ = m • ξ) (hr : act p L ξ = r • ξ) :
    ∃ L', L = comm j a b ++ L' := by
  have k1 := comm_next h
  have k2 := comm_next k1
  have k3 := comm_next k2
  have n1 : slVec (letter p (j, !a)) ξ ≠ 0 := slVec_ne_zero _ hξ
  have n2 := slVec_ne_zero (letter p (!j, !b)) n1
  have n3 := slVec_ne_zero (letter p (!!j, !!a)) n2
  have o0 := open_first hξ hm h
  have o1 := open_first n1 hm k1
  have o2 := open_first n2 hm k2
  have o3 := open_first n3 hm k3
  simp only [Bool.not_not] at o2 o3 n3
  have ne1 : (!j, b) ≠ (j, a) := by cases j <;> simp
  have ne2 : (j, !a) ≠ (j, a) := by cases a <;> simp
  have ne3 : (!j, !b) ≠ (j, a) := by cases j <;> simp
  rcases peel hL hξ hξ o0 o0 hr with ⟨h0, -⟩ | ⟨L1, rfl, h1⟩
  · exact absurd h0 hne
  rcases peel (reduced_tail hL) hξ n1 o0 o1 h1 with ⟨-, h0⟩ | ⟨L2, rfl, h2⟩
  · exact absurd h0 ne1
  rcases peel (reduced_tail (reduced_tail hL)) hξ n2 o0 o2 h2 with ⟨-, h0⟩ | ⟨L3, rfl, h3⟩
  · exact absurd h0 ne2
  simp only [Bool.not_not] at h3
  rcases peel (reduced_tail (reduced_tail (reduced_tail hL))) hξ n3 o0 o3 h3 with ⟨-, h0⟩ | ⟨L4, rfl, h4⟩
  · exact absurd h0 ne3
  exact ⟨L4, rfl⟩

/-- An element that fixes both ends of the axis of the boundary loop is a power of it. -/
theorem mem_zpowers_of_fix {ξ η : Fin 2 → ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0) {m m' : ℝ} (hm : 1 < m ^ 2) (hm' : 1 < m' ^ 2)
    (h1 : slVec (hom p loop) ξ = m • ξ) (h2 : slVec (hom p loop⁻¹) η = m' • η) {γ : FreeGroup Bool} {r r' : ℝ}
    (h3 : slVec (hom p γ) ξ = r • ξ) (h4 : slVec (hom p γ) η = r' • η) : γ ∈ Subgroup.zpowers loop := by
  have hm0 : m ≠ 0 := by rintro rfl; norm_num at hm
  have hm0' : m' ≠ 0 := by rintro rfl; norm_num at hm'
  rw [loop_eq] at h1
  have h2' : act p (comm false true true) η = m' • η := by rw [act, ← loop_inv_eq, h2]
  have key : ∀ (n : ℕ) (L : List (Bool × Bool)), L.length ≤ n → FreeGroup.IsReduced L →
      (∃ r : ℝ, act p L ξ = r • ξ) → (∃ r : ℝ, act p L η = r • η) → FreeGroup.mk L ∈ Subgroup.zpowers loop := by
    intro n
    induction n with
    | zero =>
      intro L hn _ _ _
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hn), ← FreeGroup.one_eq_mk]; exact Subgroup.one_mem _
    | succ n ih =>
      rintro L hn hL ⟨u, hu⟩ ⟨u', hu'⟩
      by_cases hne : L = []
      · rw [hne, ← FreeGroup.one_eq_mk]; exact Subgroup.one_mem _
      -- `L` does not end by both inverses
      have hor : FreeGroup.IsReduced (L ++ [(true, true)]) ∨ FreeGroup.IsReduced (L ++ [(false, true)]) := by
        obtain ⟨L', z, rfl⟩ := List.eq_nil_or_concat L |>.resolve_left hne
        rw [List.concat_eq_append] at hL ⊢
        obtain ⟨i, c⟩ := z
        cases i
        · left
          rw [FreeGroup.IsReduced, List.isChain_append]
          exact ⟨hL, List.isChain_singleton _, by simp⟩
        · right
          rw [FreeGroup.IsReduced, List.isChain_append]
          exact ⟨hL, List.isChain_singleton _, by simp⟩
      -- what is left of the word
      have rest : ∀ (j a b : Bool) (L' : List (Bool × Bool)), L = comm j a b ++ L' →
          ∀ (ζ : Fin 2 → ℝ) (s v : ℝ), s ≠ 0 → act p L ζ = v • ζ → act p (comm j a b) ζ = s • ζ →
            act p L' ζ = (s⁻¹ * v) • ζ := by
        rintro j a b L' rfl ζ s v hs h5 h6
        rw [act_append] at h5
        have e : ∀ w, slVec (hom p (FreeGroup.mk (comm j a b)))⁻¹ (act p (comm j a b) w) = w := fun w => slVec_inv_slVec _ _
        have e1 := e (act p L' ζ)
        have e2 := e ζ
        rw [h5, slVec_smul] at e1
        rw [h6, slVec_smul] at e2
        rw [← eq_inv_smul_iff₀ hs] at e2
        rw [← e1, e2, smul_smul, mul_comm]
      have hsub : ∀ (j a b : Bool) (L' : List (Bool × Bool)), L = comm j a b ++ L' → L'.length ≤ n ∧ FreeGroup.IsReduced L' := by
        rintro j a b L' rfl
        simp only [comm, List.cons_append, List.nil_append, List.length_cons] at hn hL
        exact ⟨by omega, reduced_tail (reduced_tail (reduced_tail (reduced_tail hL)))⟩
      -- the ends of the axis of the loop and of its inverse
      have i1 : ∀ {x y : FreeGroup Bool} {ζ : Fin 2 → ℝ} {s : ℝ}, x * y = 1 → s ≠ 0 → slVec (hom p x) ζ = s • ζ →
          slVec (hom p y) ζ = s⁻¹ • ζ := by
        intro x y ζ s hxy hs h
        rw [eq_inv_smul_iff₀ hs, ← slVec_smul, ← h, ← slVec_mul, ← map_mul, mul_eq_one_comm.1 hxy, map_one, slVec_one]
      rcases hor with hor | hor
      · obtain ⟨L', hL'⟩ := peel_comm (b := true) hor hne hξ hm h1 hu
        have h7 : act p (comm true true true) η = m'⁻¹ • η := i1 (inv_mul_cancel loop) hm0' h2
        rw [hL', ← FreeGroup.mul_mk]
        exact mul_mem (Subgroup.mem_zpowers loop) (ih L' (hsub _ _ _ _ hL').1 (hsub _ _ _ _ hL').2
          ⟨_, rest _ _ _ _ hL' ξ m u hm0 hu h1⟩ ⟨_, rest _ _ _ _ hL' η _ u' (inv_ne_zero hm0') hu' h7⟩)
      · obtain ⟨L', hL'⟩ := peel_comm (b := true) hor hne hη hm' h2' hu'
        have h7 : act p (comm false true true) ξ = m⁻¹ • ξ := by
          rw [act, ← loop_inv_eq]; exact i1 (mul_inv_cancel loop) hm0 h1
        rw [hL', ← FreeGroup.mul_mk, ← loop_inv_eq]
        exact mul_mem (inv_mem (Subgroup.mem_zpowers loop)) (ih L' (hsub _ _ _ _ hL').1 (hsub _ _ _ _ hL').2
          ⟨_, rest _ _ _ _ hL' ξ _ u (inv_ne_zero hm0) hu h7⟩ ⟨_, rest _ _ _ _ hL' η m' u' hm0' hu' h2'⟩)
  have := key γ.toWord.length γ.toWord le_rfl FreeGroup.isReduced_toWord ⟨r, by rw [act, FreeGroup.mk_toWord, h3]⟩
    ⟨r', by rw [act, FreeGroup.mk_toWord, h4]⟩
  rwa [FreeGroup.mk_toWord] at this

/-- (H4), **the side**: the attracting points off `⟨c⟩` are strictly on one side of the axis of the boundary loop. -/
theorem planeDet_loop_neg {γ : FreeGroup Bool} (hγ : γ ∉ Subgroup.zpowers loop) {ξ : Fin 2 → ℝ}
    (h : IsAttractingVec (pslMk (hom p γ)) ξ) : planeDet ξ (slVec (hom p loop) ξ) < 0 := by
  have hγ1 : γ ≠ 1 := fun h => hγ (h ▸ Subgroup.one_mem _)
  obtain ⟨l, hl, e⟩ := HolonomyFamily.exists_eigen h
  have h1 := gap_nonpos_of_lim (lim_of_eigen hγ1 h.1 e)
  have ht := p.2.1
  have hs := p.2.2.1
  have h2 : planeDet ξ (slVec (hom p loop) ξ) ≤ 0 := by
    rw [planeDet_loop]
    refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg ?_ ?_) (by positivity)) h1 <;> nlinarith
  refine lt_of_le_of_ne h2 fun h0 => hγ ?_
  obtain ⟨m, hm⟩ := exists_eq_smul_of_planeDet_eq_zero h.1 h0
  have hl0 : l ≠ 0 := by rintro rfl; norm_num at hl
  have hm0 : m ≠ 0 := by rintro rfl; exact slVec_ne_zero _ h.1 (by rw [hm, zero_smul])
  have hcom := HolonomyFamily.commute_of_common (h := hom p) (fun γ => hyp p) h.1 hl0 hm0 e hm
  -- `γ` keeps the two ends of the axis
  obtain ⟨P, hP⟩ := exists_isAttracting (hyp p loop_ne_one)
  obtain ⟨Q, hQ⟩ := exists_isAttracting (hyp p (inv_ne_one.2 loop_ne_one))
  obtain ⟨u, hu, eP⟩ := HolonomyFamily.exists_eigen hP
  obtain ⟨v, hv, eQ⟩ := HolonomyFamily.exists_eigen hQ
  have fixes : ∀ {δ : FreeGroup Bool} {ζ : Fin 2 → ℝ} {w : ℝ}, γ * δ = δ * γ → ζ ≠ 0 → 1 < w ^ 2 →
      slVec (hom p δ) ζ = w • ζ → ∃ r : ℝ, slVec (hom p γ) ζ = r • ζ := by
    intro δ ζ w hc hζ hw he
    have h4 : slVec (hom p δ) (slVec (hom p γ) ζ) = w • slVec (hom p γ) ζ := by
      rw [← slVec_mul, ← map_mul, ← hc, map_mul, slVec_mul, he, slVec_smul]
    refine exists_eq_smul_of_planeDet_eq_zero hζ ?_
    by_contra h5
    have := eigen_mul_eq_one he h4 h5
    nlinarith
  obtain ⟨r, hr⟩ := fixes hcom hP.1 hu eP
  obtain ⟨r', hr'⟩ := fixes (Commute.inv_right hcom) hQ.1 hv eQ
  exact mem_zpowers_of_fix hP.1 hQ.1 hu hv eP eQ hr hr'

/-- In terms of the two ends of the axis. -/
theorem side_eq {A : SL(2, ℝ)} {P Q ξ : Fin 2 → ℝ} {m : ℝ} (h1 : slVec A P = m • P)
    (h2 : slVec A Q = m⁻¹ • Q) : cyclicDet P ξ Q * (m - m⁻¹) = planeDet P Q ^ 2 * planeDet ξ (slVec A ξ) := by
  have h3 := planeDet_smul_eq P Q ξ
  have h4 : planeDet P Q • slVec A ξ = (planeDet ξ Q * m) • P + (planeDet P ξ * m⁻¹) • Q := by
    rw [← slVec_smul, h3, HolonomyPair.slVec_add, slVec_smul, slVec_smul, h1, h2, smul_smul, smul_smul]
  have h5 : planeDet P Q ^ 2 * planeDet ξ (slVec A ξ) = planeDet (planeDet P Q • ξ) (planeDet P Q • slVec A ξ) := by
    rw [planeDet_smul_left, planeDet_smul_right]; ring
  rw [h5, h3, h4]
  simp only [cyclicDet, planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-! ## 7. The pairs -/

/-- the representation in `PSL(2, ℝ)` -/
def pslHom (p : Params) : FreeGroup Bool →* PSL(2, ℝ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp (hom p)

theorem pslHom_apply (p : Params) (γ : FreeGroup Bool) : pslHom p γ = pslMk (hom p γ) := rfl

/-- `4 sinh a sinh b` for the half-lengths `a`, `b` of the two generators: it determines the length of the boundary. -/
def bd (p : Params) : ℝ := (p.1.1 - p.1.1⁻¹) * (p.1.2 - p.1.2⁻¹)

/-- The trace of the boundary loop is `2 − 4 sinh² a sinh² b`. -/
theorem trace_loop (p : Params) : Matrix.trace (hom p loop : Matrix (Fin 2) (Fin 2) ℝ) = 2 - bd p ^ 2 / 4 := by
  have ht : p.1.1 ≠ 0 := by have := p.2.1; linarith
  have hs : p.1.2 ≠ 0 := by have := p.2.2.1; linarith
  have h : ∀ A : SL(2, ℝ), Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = slVec A ![1, 0] 0 + slVec A ![0, 1] 1 := by
    intro A; simp [slVec_zero_eq, slVec_one_eq, Matrix.trace_fin_two]
  have h' : ∀ ξ, slVec (hom p loop) ξ = act p (comm true true true) ξ := fun ξ => rfl
  rw [h, h', h', act_comm_eq, act_comm_eq]
  simp [bd, letter, gen, slVec_zero_eq, slVec_one_eq, Matrix.adjugate_fin_two]
  field_simp; ring

theorem hom_of (p : Params) (j : Bool) : hom p (FreeGroup.of j) = gen p j := by simp [hom]

theorem trace_gen (p : Params) (j : Bool) :
    Matrix.trace (hom p (FreeGroup.of j) : Matrix (Fin 2) (Fin 2) ℝ) = par p j + (par p j)⁻¹ := by
  rw [hom_of]; cases j <;> simp [gen, par, Matrix.trace_fin_two]

/-- (H3) for the family: `Params` is connected. -/
theorem cyclic (p q : Params) (γ₁ γ₂ γ₃ : FreeGroup Bool) (ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ)
    (h₁ : IsAttractingVec (pslHom p γ₁) ξ₁) (h₂ : IsAttractingVec (pslHom p γ₂) ξ₂)
    (h₃ : IsAttractingVec (pslHom p γ₃) ξ₃) (k₁ : IsAttractingVec (pslHom q γ₁) η₁)
    (k₂ : IsAttractingVec (pslHom q γ₂) η₂) (k₃ : IsAttractingVec (pslHom q γ₃) η₃) :
    0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃ :=
  HolonomyFamily.cyclic (h := hom) continuous_hom (fun p _ h => hyp p h) p q γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ h₁ h₂ h₃ k₁ k₂ k₃

/-- **The holonomies of two one-holed tori with one boundary length**, for all parameters `p = (t, s)`, `q = (t', s')`
with `(t − 1)(s − 1) > 2`, `(t' − 1)(s' − 1) > 2` and `bd p = bd q`; the boundary loop is the commutator of the two
generators. All of (H1)–(H4) is proved. -/
def torusPair (p q : Params) (hpq : bd p = bd q) : HolonomyPair (FreeGroup Bool) Unit where
  hl := pslHom p
  hr := pslHom q
  finite_bounded C := (finite_bounded p C).subset fun _ ⟨A, _, hA, _, hC, _⟩ => ⟨A, hA, hC⟩
  hyperbolic_left _ h := hyp p h
  hyperbolic_right _ h := hyp q h
  exists_three := by
    have h1 := fun j => one_lt_par p j
    have ha : ∀ j, IsAttractingVec (pslHom p (FreeGroup.of j)) ![1, cond j 0 1] := fun j => by
      refine ⟨fun h => by simpa using congrFun h 0, gen p j, par p j, by rw [pslHom_apply, hom_of], h1 j, ?_⟩
      ext i; cases j <;> fin_cases i <;> simp [slVec_zero_eq, slVec_one_eq, gen, par] <;> ring
    have hb : IsAttractingVec (pslHom p (FreeGroup.of true)⁻¹) ![0, 1] := by
      refine ⟨fun h => by simpa using congrFun h 1, (gen p true)⁻¹, par p true, by rw [pslHom_apply, map_inv, hom_of],
        h1 true, ?_⟩
      ext i; fin_cases i <;> simp [slVec_zero_eq, slVec_one_eq, gen, par, Matrix.adjugate_fin_two]
    exact ⟨_, _, _, _, _, _, ha true, hb, ha false, by simp [cyclicDet, planeDet]⟩
  cyclic := cyclic p q
  c _ := loop
  c_ne_one _ := loop_ne_one
  side := by
    intro _ P Q hP hQ γ γ' ξ ξ' hγ hγ' h h'
    obtain ⟨A, l, hA, hl, e1, e2⟩ := hP.exists_lift hQ
    have hD : 0 < planeDet P Q ^ 2 := by have := hP.planeDet_ne_zero hQ; positivity
    have hl2 : 0 < l - l⁻¹ := by have := inv_lt_one_of_one_lt₀ hl; linarith
    have a := planeDet_loop_neg hγ h
    have b := planeDet_loop_neg hγ' h'
    have e := fun z => side_eq (ξ := z) e1 e2
    have hprod : 0 < planeDet ξ (slVec A ξ) * planeDet ξ' (slVec A ξ') := by
      rcases eq_or_eq_neg_of_pslMk_eq (hA : pslMk A = pslMk (hom p loop)) with h | h <;> rw [h] at a b
      · exact mul_pos_of_neg_of_neg a b
      · have hn : ∀ z, planeDet z (slVec (-A) z) = -planeDet z (slVec A z) := fun z => by
          rw [slVec_neg]; simp only [planeDet, Pi.neg_apply]; ring
        rw [hn] at a b
        exact mul_pos (by linarith) (by linarith)
    have h1 : 0 < cyclicDet P ξ Q * cyclicDet P ξ' Q * (l - l⁻¹) ^ 2 := by
      calc 0 < planeDet P Q ^ 2 * planeDet P Q ^ 2 * (planeDet ξ (slVec A ξ) * planeDet ξ' (slVec A ξ')) := by positivity
        _ = (planeDet P Q ^ 2 * planeDet ξ (slVec A ξ)) * (planeDet P Q ^ 2 * planeDet ξ' (slVec A ξ')) := by ring
        _ = _ := by rw [← e, ← e]; ring
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  eq_of_conj _ _ _ _ := rfl
  length_eq _ := by
    change Matrix.trace (hom p loop : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
      Matrix.trace (hom q loop : Matrix (Fin 2) (Fin 2) ℝ) ^ 2
    rw [trace_loop, trace_loop, hpq]

/-- Two different parameters with one boundary length: the first generator has two different lengths. -/
theorem trSq_ne {p q : Params} (hpq : bd p = bd q) (hne : p ≠ q) :
    PSL2.trSq (pslHom p (FreeGroup.of true)) ≠ PSL2.trSq (pslHom q (FreeGroup.of true)) := by
  intro h
  change Matrix.trace (hom p (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 =
    Matrix.trace (hom q (FreeGroup.of true) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 at h
  rw [trace_gen, trace_gen] at h
  revert h hne hpq
  obtain ⟨⟨t, s⟩, ht, hs, -⟩ := p
  obtain ⟨⟨t', s'⟩, ht', hs', -⟩ := q
  simp only at ht hs ht' hs'
  intro hpq hne h
  simp only [bd] at hpq
  change (t + t⁻¹) ^ 2 = (t' + t'⁻¹) ^ 2 at h
  have it : 0 < t⁻¹ := by positivity
  have it' : 0 < t'⁻¹ := by positivity
  have is : 0 < s⁻¹ := by positivity
  have is' : 0 < s'⁻¹ := by positivity
  have m1 : t * t⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have m2 : t' * t'⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have m3 : s * s⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have m4 : s' * s'⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have h1 : t + t⁻¹ = t' + t'⁻¹ := (sq_eq_sq₀ (by positivity) (by positivity)).1 h
  have h2 : (t - t') * (1 - t⁻¹ * t'⁻¹) = 0 := by linear_combination h1 - t'⁻¹ * m1 + t⁻¹ * m2
  have h3 : t⁻¹ * t'⁻¹ < 1 := by
    have a := inv_lt_one_of_one_lt₀ ht
    have b := inv_lt_one_of_one_lt₀ ht'
    nlinarith
  have h4 : t = t' := by linarith [(mul_eq_zero.1 h2).resolve_right (by linarith)]
  subst h4
  have h5 : t - t⁻¹ ≠ 0 := by have := inv_lt_one_of_one_lt₀ ht; linarith
  have h6 : s - s⁻¹ = s' - s'⁻¹ := mul_left_cancel₀ h5 hpq
  have h7 : (s - s') * (1 + s⁻¹ * s'⁻¹) = 0 := by linear_combination h6 + s'⁻¹ * m3 - s⁻¹ * m4
  have h8 : s = s' := by
    have : 0 < s⁻¹ * s'⁻¹ := by positivity
    linarith [(mul_eq_zero.1 h7).resolve_right (by linarith)]
  exact hne (Subtype.ext (Prod.ext rfl h8))

/-- **`h_l` and `h_r` are not conjugate** in `PSL(2, ℝ)`, as soon as the parameters differ. -/
theorem torusPair_ne_conj {p q : Params} (hpq : bd p = bd q) (hne : p ≠ q) (g : PSL(2, ℝ)) :
    ∃ γ, (torusPair p q hpq).hr γ ≠ g * (torusPair p q hpq).hl γ * g⁻¹ := by
  refine ⟨FreeGroup.of true, fun h => trSq_ne hpq hne ?_⟩
  obtain ⟨P, rfl⟩ := pslMk_surjective g
  change pslMk (hom q (FreeGroup.of true)) = pslMk P * pslMk (hom p (FreeGroup.of true)) * (pslMk P)⁻¹ at h
  rw [← pslMk_conj] at h
  rw [pslHom_apply, pslHom_apply, h]
  change _ = Matrix.trace ((P * hom p (FreeGroup.of true) * P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2
  rw [sl_trace_conj]; rfl

/-- **The spacetime `M̂` for every such pair**: there is one, and it has two disjoint non-empty singular lines, one future
and one past. -/
theorem nonempty_singularSpacetime_torusPair (p q : Params) (hpq : bd p = bd q) :
    ∃ N : (torusPair p q hpq).SingularSpacetime,
      (∀ b, (N.line () b).Nonempty) ∧ Disjoint (N.line () true) (N.line () false) := by
  obtain ⟨N⟩ := (torusPair p q hpq).nonempty_singularSpacetime
  exact ⟨N, fun b => (N.isSingularLine () b).1.nonempty, N.disjoint () true () false (by simp)⟩

/-! ## 8. The instance -/

/-- `t = 3`, `s = 7` -/
def pL : Params := ⟨(3, 7), by norm_num, by norm_num, by norm_num⟩

/-- `t = 15/7`, `s = 11` -/
def pR : Params := ⟨(15 / 7, 11), by norm_num, by norm_num, by norm_num⟩

theorem bd_eq : bd pL = bd pR := by norm_num [bd, pL, pR]

theorem pL_ne_pR : pL ≠ pR := fun h => by
  have := congrArg (fun p : Params => p.1.2) h
  norm_num [pL, pR] at this

/-- **An instance with `h_l`, `h_r` not conjugate and the whole boundary**: the generators have eigenvalues `3, 7` for
`h_l` and `15/7, 11` for `h_r`, and the commutator has trace `−3998/49` for both. -/
def examplePair : HolonomyPair (FreeGroup Bool) Unit := torusPair pL pR bd_eq

theorem trace_loop_example : Matrix.trace (hom pL loop : Matrix (Fin 2) (Fin 2) ℝ) = -3998 / 49 ∧
    Matrix.trace (hom pR loop : Matrix (Fin 2) (Fin 2) ℝ) = -3998 / 49 := by
  rw [trace_loop, trace_loop, ← bd_eq]; norm_num [bd, pL]

theorem examplePair_ne_conj (g : PSL(2, ℝ)) : ∃ γ, examplePair.hr γ ≠ g * examplePair.hl γ * g⁻¹ :=
  torusPair_ne_conj bd_eq pL_ne_pR g

/-- **`M̂` exists for it**, with one future and one past singular line. -/
theorem nonempty_singularSpacetime_examplePair : ∃ N : examplePair.SingularSpacetime,
    (∀ b, (N.line () b).Nonempty) ∧ Disjoint (N.line () true) (N.line () false) :=
  nonempty_singularSpacetime_torusPair pL pR bd_eq

end Torus

end GX
