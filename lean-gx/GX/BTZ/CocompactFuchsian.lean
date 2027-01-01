import GX.BTZ.DomainQuotient
import GX.BBS.HSModel

/-!
# btz l.1648 for `s = 0`: a cocompact Fuchsian group in Lean, and the holonomy is not injective, for one closed surface, without hypothesis

Target `T-btz-cocompact-fuchsian` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77).
`papers/btz/legacy/labeled/BTZ_1.tex`, the main theorem and its proof, l.1648–1655. No row is marked:
the row `btzthm:princ` is printed for all `(g, s)`; this file has a counterexample to one sentence
of its proof, for `s = 0`. The author has added « `s ≥ 1` » to the theorem (DEC-394), which is
certified in `GX/BTZ/Headline.lean`. **0 `sorry`**.

> Let `Σ*` be a surface of genus `g` with exactly `s` marked points such that `2 − 2g − s < 0`. The
> deformation space of globally hyperbolic Cauchy-maximal `𝔼₀`-manifolds homeomorphic to `Σ × ℝ`
> with exactly `s` marked singular lines can be identified to the tangent bundle of the Teichmüller
> space of `Σ*` (l.1648) […] so the holonomy map obtained in Proposition [hol_map] is injective (l.1654)

* `arithGroup`: the image in `Isom₀(𝐌³)` of the integral matrices that preserve `f = x² + y² − 3t²`
  and the future and are `1` modulo 3; `mem_arithGroup_iff` says it with matrices of `SL₃(ℤ)`,
  `matrixEquiv` that the matrices and the isometries are the same group.
* `isCocompactFuchsian`: this group satisfies `GX.BTZHolInj.IsCocompactFuchsian`, all five clauses.
* `surface`: `Σ = Γ∖ℋ` is compact, connected, Hausdorff and locally homeomorphic to the plane.
  `exists_homeomorph_future`, `exists_homeomorph_past`: `Γ∖I⁺(0)` and `Γ∖I⁻(0)` are homeomorphic to
  `Σ × ℝ`, by `([x], s) ↦ [±eˢ x]`. These three are for every `Γ` with `IsCocompactFuchsian Γ`.
* `hol_not_injective`: `GX.BTZHolInj.hol_not_injective_of_cocompact` with no hypothesis left, and
  with the product structure.

## What « not injective » means

The space: the `𝔼₀`-manifolds `M` with no singular line, globally hyperbolic, Cauchy-compact,
Cauchy-maximal, homeomorphic to `Σ × ℝ` for one closed surface `Σ`, with an isomorphism of `Γ` onto
`π₁(M)` as marking, up to the isomorphisms of `𝔼₀`-manifolds that respect the markings on `π₁`. The
map: `M` goes to its holonomy `Γ → Isom₀(𝐌³)`, up to conjugation. `P = Γ∖I⁺(0)` and `Q = Γ∖I⁻(0)`,
with the markings inverse to their holonomies `ρ : π₁(P) → Γ` and `ρ' : π₁(Q) → Γ`, go to the same
point, the inclusion of `Γ`: this is `ρ'(θγ) = ρ(γ)` for the isomorphism `θ = ρ'⁻¹ρ`. And there is no
`𝔼₀`-morphism `P → Q`, with or without a condition on the markings: they are two points. An
`𝔼₀`-morphism keeps the time orientation. So does the paper's, which is locally in
`Isom₀(𝐌³)` (l.263). `x ↦ −x` induces a homeomorphism `P → Q` which respects the markings and
reverses the time: if such maps were isomorphisms, `P` and `Q` would be one point.

## The proof

`√3 t` is the time of `𝐌³` (`emb`). For `N` with `ᵗN J N = J`, `J = diag(−3, 1, 1)`, all the entries
are bounded by `2N₀₀` (`abs_entry_le`), and `N₀₀ ≤ 6 t(v) t(Nv)` for `v` with `f(v) = −1`, `t > 0`
(`entry_le`). So finitely many `N` keep `t` bounded: the action is proper, and the orbit of `v` has a
point with the least `t`. There `|x|, |y| ≤ t`, for otherwise a sign, the exchange of `x` and `y`,
and the reflection `(t, x, y) ↦ (2t − x, 3t − 2x, y)` lower `t`. So `1 = 3t² − x² − y² ≥ t²`: a
compact set (`exists_reduced`). No reduction of ternary forms is used. One matrix for each class
modulo 3 gives a compact set for the subgroup. Free: a stabiliser is finite by properness, and an
integral matrix `≡ 1` modulo 3 of finite order is `1` (`eq_one_of_pow_eq_one`, Minkowski). The
determinant is `±1` and `≡ 1`, so `1` (`det_eq_one`). Not metabelian: four explicit matrices.

## Hypothesis checklist

| `IsCocompactFuchsian` | here |
|---|---|
| fixes the origin | ✓ the action is linear |
| free on `ℋ` | ✓ `free_aux` |
| proper on `ℋ` | ✓ `proper_aux`, for each compact set |
| compact quotient | ✓ `cocompact_aux`; as a space, `surface` |
| not metabelian | ✓ `⁅⁅a, b⁆, ⁅c, e⁆⁆ ≠ 1`, on matrices |

| l.1648, `s = 0` | here |
|---|---|
| homeomorphic to `Σ × ℝ`, `Σ` closed | ✓ `hol_not_injective`, the same `Σ` for `P` and `Q` |
| globally hyperbolic, Cauchy-maximal, no singular line | ✓ as in `GX/BTZ/HolInjective.lean`; flat manifolds read as `𝔼₀`-manifolds |
| of genus `g`, `2 − 2g < 0` | ⚠ `π₁` is not metabelian; the genus, and that `Σ` is orientable, are by hand (SCOPE (a)) |

## Instances

* `exists_element`: `a = (28 −15 −6; −18 10 3; −45 24 10)`, rows, acting on columns `(t, x, y)`, is in
  the group, with its action on `𝐌³` and its trace, `48`.
* `reduce_point`: `(7, 11, 5) ↦ (3, −1, 5) ↦ (3, 5, −1) ↦ (1, −1, −1)`.

## SCOPE (disclosed)

* (a) `Γ` is not identified with the surface group `GX.BTZAdm.SurfaceGroup g 0` of any `g`. So
  neither the genus of `Σ`, nor that it is orientable, is a theorem here, and no term of the marked
  manifolds `GX.DeformationSpace.MarkedMfd g 0` is given: that `GX.DeformationSpace.hol` is not
  injective on `DefSpace g 0` stays by hand. By hand: `Σ` is orientable, an element of `Γ` being of
  determinant `1` and keeping the future, so keeping the orientation of `ℋ`; as `π₁` is not
  metabelian, the genus is `≥ 2`. By hand and by machine, not in Lean: the reflections of
  the proof generate the group of the triangle `(π/2, π/4, π/6)`, of area `π/12`, which is all of
  `O'(f, ℤ)`; its image modulo 3 has order `144`; so `Σ` has area `12π`, and genus `4`.
* (b) One `Γ` only, and a linear holonomy: two marked manifolds with one holonomy, for one surface.
  For another genus the hypothesis of `hol_not_injective_of_cocompact` stays.
* (c) That the deformation space for `s = 0` is two copies of `T𝒯_{g,0}` is by hand, as in
  `GX/BTZ/HolInjective.lean`, SCOPE (e). L.1648 names no map: what is refuted is the sentence of
  l.1654, not every identification.
* (d) « Surface » is topological: `Σ` has no hyperbolic metric here, `ℋ` being used as a set with the
  topology of `𝐌³`; that `ℋ` is the hyperbolic plane is classical. `Σ` is second countable, being the
  image of `ℋ` by an open map; this is not in the statement.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned
in `lake-manifest.json`.
-/

namespace GX

open Set Function TopologicalSpace Filter Topology Matrix

namespace CocompactFuchsian

/-! ## § 1 The integral matrices that preserve `x² + y² − 3t²` and the future -/

section Arithmetic

/-- The matrix of the form `x² + y² − 3t²`, in the order `(t, x, y)`. -/
def formMat : Matrix (Fin 3) (Fin 3) ℤ := !![-3, 0, 0; 0, 1, 0; 0, 0, 1]

/-- The form `f(t, x, y) = x² + y² − 3t²` on `ℝ³`; `v 0 = t`, `v 1 = x`, `v 2 = y`. -/
def form (v : Fin 3 → ℝ) : ℝ := v 1 ^ 2 + v 2 ^ 2 - 3 * v 0 ^ 2

/-- The image of the column `v` by the integral matrix `N`. -/
def act (N : GL (Fin 3) ℤ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := (N.1.map (Int.cast : ℤ → ℝ)) *ᵥ v

/-- The coordinates of the image. -/
theorem act_apply (N : GL (Fin 3) ℤ) (v : Fin 3 → ℝ) (i : Fin 3) :
    act N v i = N.1 i 0 * v 0 + N.1 i 1 * v 1 + N.1 i 2 * v 2 := by
  simp [act, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The action of a product. -/
theorem act_mul (N M : GL (Fin 3) ℤ) (v : Fin 3 → ℝ) : act (N * M) v = act N (act M v) := by
  simp only [act, Units.val_mul]
  rw [Matrix.mulVec_mulVec]
  congr 1
  exact Matrix.map_mul (f := Int.castRingHom ℝ)

@[simp] theorem act_one (v : Fin 3 → ℝ) : act 1 v = v := by
  ext i; fin_cases i <;> simp [act_apply]

/-- The action is odd. -/
theorem act_neg (N : GL (Fin 3) ℤ) (v : Fin 3 → ℝ) : act N (-v) = -act N v := Matrix.mulVec_neg _ _

/-- The nine entries of `ᵗN J N = J`: the columns of `N`. -/
theorem columns {N : Matrix (Fin 3) (Fin 3) ℤ} (h : Nᵀ * formMat * N = formMat) :
    (N 1 0 ^ 2 + N 2 0 ^ 2 = 3 * N 0 0 ^ 2 - 3 ∧ N 1 1 ^ 2 + N 2 1 ^ 2 = 3 * N 0 1 ^ 2 + 1 ∧
      N 1 2 ^ 2 + N 2 2 ^ 2 = 3 * N 0 2 ^ 2 + 1) ∧
    N 1 0 * N 1 1 + N 2 0 * N 2 1 = 3 * N 0 0 * N 0 1 ∧
      N 1 0 * N 1 2 + N 2 0 * N 2 2 = 3 * N 0 0 * N 0 2 ∧
      N 1 1 * N 1 2 + N 2 1 * N 2 2 = 3 * N 0 1 * N 0 2 := by
  have e := fun i j => congrFun (congrFun h i) j
  have h00 := e 0 0
  have h11 := e 1 1
  have h22 := e 2 2
  have h01 := e 0 1
  have h02 := e 0 2
  have h12 := e 1 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, formMat] at h00 h11 h22 h01 h02 h12
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> linarith

/-- The first row of `N`: `N J' ᵗN = J'` for `J' = diag(−1, 3, 3)`. -/
theorem row {N : GL (Fin 3) ℤ} (h : N.1ᵀ * formMat * N.1 = formMat) :
    N.1 0 0 ^ 2 = 1 + 3 * N.1 0 1 ^ 2 + 3 * N.1 0 2 ^ 2 := by
  set J' : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 0, 0; 0, 3, 0; 0, 0, 3]
  have hJ : J' * formMat = (3 : ℤ) • 1 := by decide +kernel
  have hJ' : formMat * J' = (3 : ℤ) • 1 := by decide +kernel
  have h1 : N.1 * J' * N.1ᵀ * formMat = (3 : ℤ) • 1 := by
    have h2 : N.1 * J' * N.1ᵀ * formMat * N.1 = ((3 : ℤ) • 1) * N.1 := by
      calc _ = N.1 * J' * (N.1ᵀ * formMat * N.1) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h, Matrix.mul_assoc, hJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
              Matrix.one_mul]
    have h3 := congrArg (· * (N⁻¹).1) h2
    simpa only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] using h3
  have h4 : (3 : ℤ) • (N.1 * J' * N.1ᵀ) = (3 : ℤ) • J' := by
    have h5 := congrArg (· * J') h1
    simp only [Matrix.mul_assoc] at h5
    rw [hJ'] at h5
    simpa only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc] using h5
  have h6 := congrFun (congrFun h4 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_three, J'] at h6
  linarith

/-- `N` preserves the form. -/
theorem form_act {N : GL (Fin 3) ℤ} (h : N.1ᵀ * formMat * N.1 = formMat) (v : Fin 3 → ℝ) :
    form (act N v) = form v := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := columns h
  have h1' : (N.1 1 0 : ℝ) ^ 2 + N.1 2 0 ^ 2 = 3 * N.1 0 0 ^ 2 - 3 := by exact_mod_cast h1
  have h2' : (N.1 1 1 : ℝ) ^ 2 + N.1 2 1 ^ 2 = 3 * N.1 0 1 ^ 2 + 1 := by exact_mod_cast h2
  have h3' : (N.1 1 2 : ℝ) ^ 2 + N.1 2 2 ^ 2 = 3 * N.1 0 2 ^ 2 + 1 := by exact_mod_cast h3
  have h4' : (N.1 1 0 : ℝ) * N.1 1 1 + N.1 2 0 * N.1 2 1 = 3 * N.1 0 0 * N.1 0 1 := by
    exact_mod_cast h4
  have h5' : (N.1 1 0 : ℝ) * N.1 1 2 + N.1 2 0 * N.1 2 2 = 3 * N.1 0 0 * N.1 0 2 := by
    exact_mod_cast h5
  have h6' : (N.1 1 1 : ℝ) * N.1 1 2 + N.1 2 1 * N.1 2 2 = 3 * N.1 0 1 * N.1 0 2 := by
    exact_mod_cast h6
  simp only [form, act_apply]
  linear_combination v 0 ^ 2 * h1' + v 1 ^ 2 * h2' + v 2 ^ 2 * h3' + 2 * v 0 * v 1 * h4' +
    2 * v 0 * v 2 * h5' + 2 * v 1 * v 2 * h6'

/-- The future cone `{f < 0, t > 0}`. -/
def IsFut (v : Fin 3 → ℝ) : Prop := form v < 0 ∧ 0 < v 0

/-- The time of the image: `t(v) t(Nv) ≥ N₀₀ (−f(v))/6` for `v` in the future cone. -/
theorem time_act_ge {N : GL (Fin 3) ℤ} (h : N.1ᵀ * formMat * N.1 = formMat) (h0 : 0 < N.1 0 0)
    {v : Fin 3 → ℝ} (hv : IsFut v) : (N.1 0 0 : ℝ) * (-form v) ≤ 6 * v 0 * act N v 0 := by
  have hr : (N.1 0 0 : ℝ) ^ 2 = 1 + 3 * N.1 0 1 ^ 2 + 3 * N.1 0 2 ^ 2 := by exact_mod_cast row h
  have ha : (0 : ℝ) < N.1 0 0 := by exact_mod_cast h0
  obtain ⟨h1, h2⟩ := hv
  rw [act_apply]
  set a : ℝ := ((N.1 0 0 : ℤ) : ℝ)
  set d : ℝ := ((N.1 0 1 : ℤ) : ℝ)
  set e : ℝ := ((N.1 0 2 : ℤ) : ℝ)
  set t := v 0
  set x := v 1
  set y := v 2
  set q := -form v with hq
  have hq' : x ^ 2 + y ^ 2 = 3 * t ^ 2 - q := by simp only [hq, form]; ring
  have hq0 : 0 < q := by rw [hq]; linarith
  have hqt : q ≤ 3 * t ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  -- `(dx + ey)² ≤ (d² + e²)(x² + y²)`
  have hcs : (d * x + e * y) ^ 2 ≤ (d ^ 2 + e ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (d * y - e * x)]
  have hcs2 : 3 * (d * x + e * y) ^ 2 ≤ a ^ 2 * (3 * t ^ 2 - q) := by
    rw [hq'] at hcs
    nlinarith
  have hB : 0 ≤ a * (6 * t ^ 2 - q) := by apply mul_nonneg ha.le; nlinarith
  have hs : (6 * t * (d * x + e * y)) ^ 2 ≤ (a * (6 * t ^ 2 - q)) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hcs2 (by positivity : (0 : ℝ) ≤ 12 * t ^ 2)
    nlinarith [sq_nonneg (a * q)]
  have := neg_le_of_abs_le (abs_le_of_sq_le_sq hs hB)
  nlinarith

/-- `N` maps the future cone into itself. -/
theorem isFut_act {N : GL (Fin 3) ℤ} (h : N.1ᵀ * formMat * N.1 = formMat) (h0 : 0 < N.1 0 0)
    {v : Fin 3 → ℝ} (hv : IsFut v) : IsFut (act N v) := by
  refine ⟨by rw [form_act h]; exact hv.1, ?_⟩
  have h1 := time_act_ge h h0 hv
  have ha : (0 : ℝ) < N.1 0 0 := by exact_mod_cast h0
  have h2 : 0 < (N.1 0 0 : ℝ) * (-form v) := mul_pos ha (by linarith [hv.1])
  have h3 := hv.2
  by_contra hc
  nlinarith

/-- The vector `(1, 0, 0)`. -/
def e0 : Fin 3 → ℝ := ![1, 0, 0]

/-- `(1, 0, 0)` is in the future cone. -/
theorem isFut_e0 : IsFut e0 := by constructor <;> simp [form, e0]

/-- The time of the image of `(1, 0, 0)` is `N₀₀`. -/
theorem act_e0 (N : GL (Fin 3) ℤ) : act N e0 0 = N.1 0 0 := by simp [act_apply, e0]

/-- **The group `O'(f, ℤ)`**: the integral matrices that preserve `f = x² + y² − 3t²`, `ᵗN J N = J`,
and the future, `N₀₀ > 0`. Of determinant `1` or `−1`: the reflections are in it. -/
def fullGroup : Subgroup (GL (Fin 3) ℤ) where
  carrier := {N | N.1ᵀ * formMat * N.1 = formMat ∧ 0 < N.1 0 0}
  one_mem' := by constructor <;> simp
  mul_mem' := by
    rintro N M ⟨hN, hN0⟩ ⟨hM, hM0⟩
    refine ⟨?_, ?_⟩
    · calc _ = M.1ᵀ * (N.1ᵀ * formMat * N.1) * M.1 := by
            simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [hN, hM]
    · have h := (isFut_act hN hN0 (isFut_act hM hM0 isFut_e0)).2
      rw [← act_mul, act_e0] at h
      exact_mod_cast h
  inv_mem' := by
    rintro N ⟨hN, hN0⟩
    have hi : (N⁻¹).1ᵀ * formMat * (N⁻¹).1 = formMat := by
      have h1 : N.1 * (N⁻¹).1 = 1 := N.mul_inv
      calc _ = (N⁻¹).1ᵀ * (N.1ᵀ * formMat * N.1) * (N⁻¹).1 := by rw [hN]
        _ = (N.1 * (N⁻¹).1)ᵀ * formMat * (N.1 * (N⁻¹).1) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp
    refine ⟨hi, ?_⟩
    have hf : form (act N⁻¹ e0) < 0 := by rw [form_act hi]; exact isFut_e0.1
    rcases lt_trichotomy (act N⁻¹ e0 0) 0 with h | h | h
    · exfalso
      have h2 := (isFut_act hN hN0 (v := -act N⁻¹ e0)
        ⟨by simpa [form] using hf, by simpa using h⟩).2
      rw [act_neg, ← act_mul, mul_inv_cancel, act_one] at h2
      simp [e0] at h2
      linarith
    · exfalso
      simp only [form, h] at hf
      nlinarith [sq_nonneg (act N⁻¹ e0 1), sq_nonneg (act N⁻¹ e0 2)]
    · rw [act_e0] at h; exact_mod_cast h

/-- The hyperboloid `{f = −1, t > 0}`. -/
def sheet : Set (Fin 3 → ℝ) := {v | form v = -1 ∧ 0 < v 0}

/-- The sheet is in the future cone. -/
theorem isFut_of_mem {v : Fin 3 → ℝ} (hv : v ∈ sheet) : IsFut v := ⟨by rw [hv.1]; norm_num, hv.2⟩

/-- The sheet is invariant. -/
theorem act_mem_sheet {N : GL (Fin 3) ℤ} (hN : N ∈ fullGroup) {v : Fin 3 → ℝ} (hv : v ∈ sheet) :
    act N v ∈ sheet := ⟨by rw [form_act hN.1]; exact hv.1, (isFut_act hN.1 hN.2 (isFut_of_mem hv)).2⟩

/-- **The entries are bounded by the first one**: `|Nᵢⱼ| ≤ 2 N₀₀`. -/
theorem abs_entry_le {N : GL (Fin 3) ℤ} (hN : N ∈ fullGroup) (i j : Fin 3) :
    |N.1 i j| ≤ 2 * N.1 0 0 := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := columns hN.1
  have hr := row hN.1
  have h0 := hN.2
  apply abs_le_of_sq_le_sq _ (by linarith)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    nlinarith [sq_nonneg (N.1 0 1), sq_nonneg (N.1 0 2), sq_nonneg (N.1 1 0), sq_nonneg (N.1 2 0),
      sq_nonneg (N.1 1 1), sq_nonneg (N.1 2 1), sq_nonneg (N.1 1 2), sq_nonneg (N.1 2 2)]

/-- **Finiteness**: finitely many elements of `O'(f, ℤ)` have a bounded first entry. -/
theorem finite_le (C : ℤ) : {N : GL (Fin 3) ℤ | N ∈ fullGroup ∧ N.1 0 0 ≤ C}.Finite := by
  refine Set.Finite.of_finite_image (f := fun N i j => N.1 i j)
    ((Set.finite_Icc (fun _ _ => -(2 * C) : Fin 3 → Fin 3 → ℤ) (fun _ _ => 2 * C)).subset ?_) ?_
  · rintro _ ⟨N, ⟨hN, hC⟩, rfl⟩
    have h := fun i j => abs_le.1 ((abs_entry_le hN i j).trans (by linarith : _ ≤ 2 * C))
    exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩
  · intro N _ M _ h
    exact Units.ext h

/-- For `v` on the sheet, `N₀₀ ≤ 6 t(v) t(Nv)`. -/
theorem entry_le {N : GL (Fin 3) ℤ} (hN : N ∈ fullGroup) {v : Fin 3 → ℝ} (hv : v ∈ sheet) :
    (N.1 0 0 : ℝ) ≤ 6 * v 0 * act N v 0 := by
  have h := time_act_ge hN.1 hN.2 (isFut_of_mem hv)
  rw [hv.1] at h
  linarith

/-! ### The descent -/

/-- A matrix that is its own inverse. -/
def invol (A : Matrix (Fin 3) (Fin 3) ℤ) (h : A * A = 1) : GL (Fin 3) ℤ := ⟨A, A, h, h⟩

/-- The reflection `x ↦ −x`. -/
def sX : GL (Fin 3) ℤ := invol !![1, 0, 0; 0, -1, 0; 0, 0, 1] (by decide +kernel)

/-- The reflection `x ↔ y`. -/
def sXY : GL (Fin 3) ℤ := invol !![1, 0, 0; 0, 0, 1; 0, 1, 0] (by decide +kernel)

/-- The reflection `(t, x, y) ↦ (2t − x, 3t − 2x, y)`, in the vector `(1, 3, 0)`. -/
def sR : GL (Fin 3) ℤ := invol !![2, -1, 0; 3, -2, 0; 0, 0, 1] (by decide +kernel)

/-- `sX` preserves the form and the future. -/
theorem sX_mem : sX ∈ fullGroup := by constructor <;> decide +kernel
/-- So does `sXY`. -/
theorem sXY_mem : sXY ∈ fullGroup := by constructor <;> decide +kernel
/-- So does `sR`. -/
theorem sR_mem : sR ∈ fullGroup := by constructor <;> decide +kernel

/-- `(t, x, y) ↦ (t, −x, y)`. -/
theorem act_sX (v : Fin 3 → ℝ) : act sX v = ![v 0, -v 1, v 2] := by
  ext i; fin_cases i <;> simp [act_apply, sX, invol]
/-- `(t, x, y) ↦ (t, y, x)`. -/
theorem act_sXY (v : Fin 3 → ℝ) : act sXY v = ![v 0, v 2, v 1] := by
  ext i; fin_cases i <;> simp [act_apply, sXY, invol]
/-- `(t, x, y) ↦ (2t − x, 3t − 2x, y)`. -/
theorem act_sR (v : Fin 3 → ℝ) : act sR v = ![2 * v 0 - v 1, 3 * v 0 - 2 * v 1, v 2] := by
  ext i; fin_cases i <;> simp [act_apply, sR, invol] <;> ring

/-- **The reduction**: each point of the sheet has an image by `O'(f, ℤ)` with `t ≤ 1`. The image
with the least `t` exists by `finite_le`; it has `|x|, |y| ≤ t`, for otherwise a sign, the exchange
of `x` and `y` and `sR` lower `t` to `2t − |x|`; so `1 = 3t² − x² − y² ≥ t²`. -/
theorem exists_reduced {v : Fin 3 → ℝ} (hv : v ∈ sheet) : ∃ N ∈ fullGroup, act N v 0 ≤ 1 := by
  have hv0 := hv.2
  have hfin : {N : GL (Fin 3) ℤ | N ∈ fullGroup ∧ act N v 0 ≤ v 0}.Finite := by
    refine (finite_le ⌊6 * v 0 * v 0⌋).subset ?_
    rintro N ⟨hN, hle⟩
    refine ⟨hN, Int.le_floor.2 ((entry_le hN hv).trans ?_)⟩
    exact mul_le_mul_of_nonneg_left hle (by linarith)
  obtain ⟨N, ⟨hN, hNv⟩, hmin⟩ := Set.exists_min_image _ (fun N => act N v 0) hfin
    ⟨1, fullGroup.one_mem, by simp⟩
  have hall : ∀ M ∈ fullGroup, act N v 0 ≤ act M (act N v) 0 := fun M hM => by
    rw [← act_mul]
    by_cases h : act (M * N) v 0 ≤ v 0
    · exact hmin _ ⟨fullGroup.mul_mem hM hN, h⟩
    · exact hNv.trans (not_le.1 h).le
  refine ⟨N, hN, ?_⟩
  have hp := act_mem_sheet hN hv
  set p := act N v
  have h1 := hall _ sR_mem
  have h2 := hall _ (fullGroup.mul_mem sR_mem sX_mem)
  have h3 := hall _ (fullGroup.mul_mem sR_mem sXY_mem)
  have h4 := hall _ (fullGroup.mul_mem sR_mem (fullGroup.mul_mem sX_mem sXY_mem))
  simp only [act_mul, act_sR, act_sX, act_sXY] at h1 h2 h3 h4
  simp at h1 h2 h3 h4
  have h5 : p 1 ^ 2 ≤ p 0 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h6 : p 2 ^ 2 ≤ p 0 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have h7 := hp.1
  simp only [form] at h7
  nlinarith [hp.2]

/-! ### Congruent to `1` modulo `3` -/

/-- Reduction modulo 3. -/
def red : GL (Fin 3) ℤ →* GL (Fin 3) (ZMod 3) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))

/-- **The group, in integral matrices**: the kernel of the reduction modulo 3 on `O'(f, ℤ)`. -/
def congGroup : Subgroup (GL (Fin 3) ℤ) := fullGroup ⊓ red.ker

/-- `N ≡ 1` modulo 3 if and only if `N = 1 + 3A`. -/
theorem red_eq_one_iff (N : GL (Fin 3) ℤ) :
    red N = 1 ↔ ∃ A : Matrix (Fin 3) (Fin 3) ℤ, N.1 = 1 + (3 : ℤ) • A := by
  have h : ∀ i j, (red N).1 i j = (N.1 i j : ZMod 3) := fun i j => rfl
  have h1 : red N = 1 ↔ ∀ i j, (N.1 i j : ZMod 3) = ((1 : Matrix (Fin 3) (Fin 3) ℤ) i j : ℤ) := by
    constructor
    · intro e i j
      rw [← h, e]
      simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · intro e
      refine Units.ext (Matrix.ext fun i j => ?_)
      rw [h, e]
      simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
  rw [h1]
  constructor
  · intro e
    have h2 : ∀ i j, ∃ a : ℤ, N.1 i j = (1 : Matrix (Fin 3) (Fin 3) ℤ) i j + 3 * a := fun i j => by
      obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (e i j)
      exact ⟨-a, by push_cast at ha; linarith⟩
    choose A hA using h2
    exact ⟨Matrix.of A, Matrix.ext fun i j => by
      rw [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]⟩
  · rintro ⟨A, hA⟩ i j
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [hA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [h3, zero_mul, add_zero]

/-- The determinant of `n + 3B` is `n³` modulo 3. -/
theorem det_mod' (n : ℤ) (B : Matrix (Fin 3) (Fin 3) ℤ) :
    ∃ k : ℤ, (n • 1 + (3 : ℤ) • B).det = n ^ 3 + 3 * k := by
  refine ⟨n ^ 2 * (B 0 0 + B 1 1 + B 2 2) + 3 * n * (B 0 0 * B 1 1 - B 0 1 * B 1 0 +
    B 0 0 * B 2 2 - B 0 2 * B 2 0 + B 1 1 * B 2 2 - B 1 2 * B 2 1) + 9 * B.det, ?_⟩
  simp only [Matrix.det_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    Fin.isValue, Fin.reduceEq, if_true, if_false]
  ring

/-- The determinant of `1 + 3A` is `1` modulo 3. -/
theorem det_mod (A : Matrix (Fin 3) (Fin 3) ℤ) : ∃ k : ℤ, (1 + (3 : ℤ) • A).det = 1 + 3 * k := by
  simpa using det_mod' 1 A

/-- **The determinant is `1`**: it is `1` or `−1`, and `−1` is not `1` modulo 3. So the group is in
`SL₃(ℤ)`. -/
theorem det_eq_one {N : GL (Fin 3) ℤ} (h : red N = 1) : N.1.det = 1 := by
  obtain ⟨A, hA⟩ := (red_eq_one_iff N).1 h
  obtain ⟨k, hk⟩ := det_mod A
  rw [← hA] at hk
  have hu : IsUnit N.1.det := (Matrix.isUnit_iff_isUnit_det _).1 N.isUnit
  rcases Int.isUnit_iff.1 hu with h1 | h1 <;> omega

/-- **Minkowski's lemma for 3**: an integral matrix `≡ 1` modulo 3 of finite order is `1`. For `k`
prime to 3, `1 + N + ⋯ + N^{k−1}` is `k` modulo 3, so invertible over `ℚ`; and
`1 + N + N² = 3(1 + 3A + 3A²)` for `N = 1 + 3A`. -/
theorem eq_one_of_pow_eq_one {n : ℕ} (hn : 0 < n) :
    ∀ {N : GL (Fin 3) ℤ}, red N = 1 → N ^ n = 1 → N = 1 := by
  have cancel : ∀ {X S : Matrix (Fin 3) (Fin 3) ℤ}, X * S = 0 → S.det ≠ 0 → X = 0 := by
    intro X S h hS
    have h1 : X * (S * S.adjugate) = 0 := by rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
    rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h1
    exact (smul_eq_zero.1 h1).resolve_left hS
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN hNn
    obtain ⟨A, hA⟩ := (red_eq_one_iff N).1 hN
    by_cases h3 : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h3
      have h4 : N ^ 3 = 1 := ih m (by omega) (by omega) (by rw [map_pow, hN, one_pow])
        (by rw [← pow_mul]; exact hNn)
      have h5 : A * (1 + (3 : ℤ) • (A + A * A)) = 0 := by
        have h6 : N.1 ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, h4]; rfl
        rw [hA] at h6
        have h7 : (1 + (3 : ℤ) • A) ^ 3 - 1 = (9 : ℤ) • (A * (1 + (3 : ℤ) • (A + A * A))) := by noncomm_ring
        rw [h6, sub_self] at h7
        exact (smul_eq_zero.1 h7.symm).resolve_left (by norm_num)
      obtain ⟨k, hk⟩ := det_mod (A + A * A)
      have h8 := cancel h5 (by omega)
      exact Units.ext (by rw [hA, h8, smul_zero, add_zero]; rfl)
    · have hS : ∀ m : ℕ, ∃ B : Matrix (Fin 3) (Fin 3) ℤ,
          ∑ i ∈ Finset.range m, N.1 ^ i = (m : ℤ) • 1 + (3 : ℤ) • B := by
        have hp : ∀ i : ℕ, ∃ B : Matrix (Fin 3) (Fin 3) ℤ, N.1 ^ i = 1 + (3 : ℤ) • B := fun i => by
          have := (red_eq_one_iff (N ^ i)).1 (by rw [map_pow, hN, one_pow])
          simpa using this
        intro m
        induction m with
        | zero => exact ⟨0, by simp⟩
        | succ m ihm =>
          obtain ⟨B, hB⟩ := ihm
          obtain ⟨B', hB'⟩ := hp m
          refine ⟨B + B', ?_⟩
          rw [Finset.sum_range_succ, hB, hB']
          push_cast
          simp only [add_smul, smul_add, one_smul]
          abel
      obtain ⟨B, hB⟩ := hS n
      have h5 : (N.1 - 1) * ∑ i ∈ Finset.range n, N.1 ^ i = 0 := by
        rw [mul_geom_sum, ← Units.val_pow_eq_pow_val, hNn]; simp
      refine Units.ext (sub_eq_zero.1 (cancel h5 fun h0 => h3 ?_))
      obtain ⟨k, hk⟩ := det_mod' n B
      rw [← hB, h0] at hk
      have h6 : (3 : ℤ) ∣ (n : ℤ) ^ 3 := ⟨-k, by linarith⟩
      exact_mod_cast Int.prime_three.dvd_of_dvd_pow h6

end Arithmetic

/-! ## § 2 The group in `Isom(𝐌³)` -/

section Isometries

open Causal.Flat
open scoped Pointwise

/-- The hyperboloid `{⟨x, x⟩ = −1, t > 0}` of `𝐌³`. -/
local notation "ℋ" => (Causal.Flat.graph (hyperboloid 2) : Set (Causal.Minkowski 2))

/-- The coordinates: `(t, x, y) ↦ (√3 t, (x, y))`, which carries `f` to the form of `𝐌³`. -/
noncomputable def emb : (Fin 3 → ℝ) ≃ₗ[ℝ] Causal.Minkowski 2 where
  toFun v := (√3 * v 0, !₂[v 1, v 2])
  invFun p := ![p.1 / √3, p.2 0, p.2 1]
  map_add' v w := by
    refine Prod.ext ?_ ?_
    · simp [mul_add]
    · ext i; fin_cases i <;> simp
  map_smul' c v := by
    refine Prod.ext ?_ ?_
    · simp; ring
    · ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp; field_simp
    · ext i; fin_cases i <;> simp

/-- The formula of `emb`. -/
theorem emb_apply (v : Fin 3 → ℝ) : emb v = (√3 * v 0, !₂[v 1, v 2]) := rfl

/-- `emb` carries `f` to `⟨x, x⟩`. -/
theorem minkQ_emb (v : Fin 3 → ℝ) : Causal.Flat.minkQ (emb v) = form v := by
  rw [minkQ_two, emb_apply]
  simp only [mul_pow, form]
  rw [Real.sq_sqrt (by norm_num)]
  simp; ring

/-- `emb` keeps the sign of the time. -/
theorem emb_fst_pos {v : Fin 3 → ℝ} : 0 < (emb v).1 ↔ 0 < v 0 := by
  rw [emb_apply]; exact mul_pos_iff_of_pos_left (by positivity)

/-- `emb` carries the sheet to `ℋ`. -/
theorem emb_mem_hyp {v : Fin 3 → ℝ} : emb v ∈ ℋ ↔ v ∈ sheet := by
  rw [graph_hyperboloid]
  show Causal.Flat.minkQ (emb v) = -1 ∧ 0 < (emb v).1 ↔ _
  rw [minkQ_emb, emb_fst_pos]; rfl

/-- `emb` is continuous. -/
theorem continuous_emb : Continuous emb := emb.toLinearMap.continuous_of_finiteDimensional

/-- An integral invertible matrix, as a linear automorphism of `𝐌³` in the coordinates `emb`. -/
noncomputable def lin (N : GL (Fin 3) ℤ) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 :=
  (emb.symm.trans (Matrix.toLin'OfInv (M := (N⁻¹).1.map (Int.castRingHom ℝ))
    (M' := N.1.map (Int.castRingHom ℝ))
    (by rw [← Matrix.map_mul, N.inv_mul]; simp) (by rw [← Matrix.map_mul, N.mul_inv]; simp))).trans emb

/-- `lin N` is the action of `N` read by `emb`. -/
theorem lin_emb (N : GL (Fin 3) ℤ) (v : Fin 3 → ℝ) : lin N (emb v) = emb (act N v) := by
  show emb (Matrix.toLin' (N.1.map (Int.castRingHom ℝ)) (emb.symm (emb v))) = _
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- `lin N` is conjugate to the matrix. -/
theorem lin_eq_conj (N : GL (Fin 3) ℤ) : (lin N : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) =
    emb.conj (Matrix.toLin' (N.1.map (Int.castRingHom ℝ))) := LinearMap.ext fun _ => rfl

/-- The determinant is that of the matrix. -/
theorem det_lin (N : GL (Fin 3) ℤ) :
    LinearMap.det (lin N : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = N.1.det := by
  rw [lin_eq_conj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
    LinearMap.det_toLin']
  exact ((Int.castRingHom ℝ).map_det N.1).symm

/-- The trace is that of the matrix. -/
theorem trace_lin (N : GL (Fin 3) ℤ) :
    LinearMap.trace ℝ _ (lin N : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = N.1.trace := by
  rw [lin_eq_conj, LinearMap.trace_conj', Matrix.trace_toLin'_eq]
  simp [Matrix.trace]

/-- **From matrices to `SO₀(1, 2)`**: a matrix of `O'(f, ℤ)` of determinant `1` is in the identity
component. -/
theorem lin_mem_lorentz {N : GL (Fin 3) ℤ} (hN : N ∈ fullGroup) (hd : N.1.det = 1) :
    lin N ∈ lorentz 2 := by
  refine ⟨fun p => ?_, fun p hp => ?_, by rw [det_lin, hd, Int.cast_one]⟩
  · obtain ⟨v, rfl⟩ := emb.surjective p
    rw [lin_emb, minkQ_emb, minkQ_emb, form_act hN.1]
  · obtain ⟨v, rfl⟩ := emb.surjective p
    obtain ⟨h1, h2⟩ := hp
    rw [minkQ_emb] at h2
    have h3 : (0 : ℝ) < √3 := by positivity
    have h1' : 0 ≤ v 0 := nonneg_of_mul_nonneg_right h1 h3
    refine ⟨?_, by rw [lin_emb, minkQ_emb, form_act hN.1]; exact h2⟩
    rw [lin_emb]
    refine mul_nonneg h3.le (le_of_forall_pos_le_add fun ε hε => ?_)
    have h4 : (0 : ℝ) < N.1 0 0 := by exact_mod_cast hN.2
    have h5 : IsFut (v + (ε / N.1 0 0) • e0) := by
      have h6 : 0 < ε / N.1 0 0 := div_pos hε h4
      constructor
      · simp only [form] at h2 ⊢
        simp [e0]
        nlinarith [mul_nonneg h1' h6.le, mul_pos h6 h6]
      · simp [e0]; linarith
    have h7 := (isFut_act hN.1 hN.2 h5).2
    simp only [act_apply] at h7 ⊢
    simp [e0] at h7
    have h8 : (N.1 0 0 : ℝ) * (ε / N.1 0 0) = ε := by field_simp
    linarith

/-- A matrix of the group acts in `SO₀(1, 2)`. -/
theorem toIsom_mem {N : GL (Fin 3) ℤ} (hN : N ∈ congGroup) : lin N ∈ lorentz 2 :=
  lin_mem_lorentz hN.1 (det_eq_one hN.2)

/-- **The passage from the matrices to the isometries of `𝐌³`**, a homomorphism: `N` acts by
`(√3 t, x, y) ↦ (√3 t', x', y')`, `(t', x', y') = N (t, x, y)`, columns. -/
noncomputable def toIsom : congGroup →* isom 2 where
  toFun N := ⟨(lin N.1).toAffineEquiv, toIsom_mem N.2⟩
  map_one' := isom_ext_smul fun p => by
    obtain ⟨v, rfl⟩ := emb.surjective p
    show lin 1 (emb v) = emb v
    rw [lin_emb, act_one]
  map_mul' N M := isom_ext_smul fun p => by
    obtain ⟨v, rfl⟩ := emb.surjective p
    show lin (N.1 * M.1) (emb v) = lin N.1 (lin M.1 (emb v))
    rw [lin_emb, lin_emb, lin_emb, act_mul]

/-- The action of `toIsom N`. -/
theorem toIsom_smul_emb (N : congGroup) (v : Fin 3 → ℝ) : toIsom N • emb v = emb (act N.1 v) :=
  lin_emb N.1 v

/-- The linear part of `toIsom N`. -/
theorem linOf_toIsom (N : congGroup) : linOf (toIsom N) = lin N.1 := rfl

/-- The matrix is determined by the isometry. -/
theorem toIsom_injective : Injective toIsom := by
  intro N M h
  have h1 : ∀ v, act N.1 v = act M.1 v := fun v => emb.injective (by
    rw [← toIsom_smul_emb, h, toIsom_smul_emb])
  have h2 : ∀ (K : GL (Fin 3) ℤ) (i j : Fin 3), act K (Pi.single j 1) i = K.1 i j := fun K i j => by
    rw [act_apply]; fin_cases j <;> simp
  refine Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))
  have h3 := congrFun (h1 (Pi.single j 1)) i
  rw [h2, h2] at h3
  exact_mod_cast h3

/-- **The group**: the image in `Isom₀(𝐌³)` of the integral matrices that preserve `x² + y² − 3t²`
and the future and are `1` modulo 3. -/
noncomputable def arithGroup : Subgroup (isom 2) := toIsom.range

/-- The group is isomorphic to the group of matrices. -/
noncomputable def matrixEquiv : congGroup ≃* arithGroup := MonoidHom.ofInjective toIsom_injective

/-- **Membership**, in the terms of the title: `γ` is in the group if and only if it acts, in the
coordinates `emb`, by a matrix `N` of `SL₃(ℤ)`, `N ≡ 1` modulo 3, `ᵗN J N = J`, `N₀₀ > 0`. -/
theorem mem_arithGroup_iff {γ : isom 2} : γ ∈ arithGroup ↔
    ∃ N : Matrix (Fin 3) (Fin 3) ℤ, N.det = 1 ∧ (∃ A : Matrix (Fin 3) (Fin 3) ℤ, N = 1 + (3 : ℤ) • A) ∧
      Nᵀ * formMat * N = formMat ∧ 0 < N 0 0 ∧
      ∀ v : Fin 3 → ℝ, γ • emb v = emb ((N.map (Int.cast : ℤ → ℝ)) *ᵥ v) := by
  constructor
  · rintro ⟨N, rfl⟩
    exact ⟨N.1.1, det_eq_one N.2.2, (red_eq_one_iff _).1 N.2.2, N.2.1.1, N.2.1.2, toIsom_smul_emb N⟩
  · rintro ⟨N, hd, hA, hJ, h0, hγ⟩
    let U : GL (Fin 3) ℤ := Matrix.GeneralLinearGroup.mk'' N (by rw [hd]; exact isUnit_one)
    have hU : U ∈ congGroup := ⟨⟨hJ, h0⟩, (red_eq_one_iff U).2 hA⟩
    refine ⟨⟨U, hU⟩, isom_ext_smul fun p => ?_⟩
    obtain ⟨v, rfl⟩ := emb.surjective p
    rw [hγ]; exact toIsom_smul_emb ⟨U, hU⟩ v

/-! ### The five properties -/

/-- A compact part of `ℋ` has bounded times. -/
theorem exists_time_le {K : Set (Causal.Minkowski 2)} (hK : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ ∀ v, emb v ∈ K → v 0 ≤ T := by
  obtain ⟨T, hT⟩ := (hK.image continuous_fst).bddAbove
  refine ⟨max T 1, by positivity, fun v hv => ?_⟩
  have h1 : √3 * v 0 ≤ T := hT ⟨_, hv, rfl⟩
  have h2 : (1 : ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
  rcases le_total (v 0) 0 with h | h
  · exact h.trans (by positivity)
  · exact le_max_of_le_left (by nlinarith)

/-- The action on `ℋ` is proper. -/
theorem proper_aux {K : Set (Causal.Minkowski 2)} (hK : K ⊆ ℋ) (hKc : IsCompact K) :
    {γ : isom 2 | γ ∈ arithGroup ∧ (γ • K ∩ K).Nonempty}.Finite := by
  obtain ⟨T, hT0, hT⟩ := exists_time_le hKc
  have hF := (finite_le ⌊6 * T * T⌋).preimage (f := fun N : congGroup => N.1)
    Subtype.val_injective.injOn
  refine (hF.image toIsom).subset ?_
  rintro γ ⟨⟨N, rfl⟩, _, ⟨p, hp, rfl⟩, hq⟩
  obtain ⟨v, rfl⟩ := emb.surjective p
  refine ⟨N, ⟨N.2.1, Int.le_floor.2 ?_⟩, rfl⟩
  have hv := emb_mem_hyp.1 (hK hp)
  have hq' : emb (act N.1 v) ∈ K := by rw [← toIsom_smul_emb]; exact hq
  have h1 := entry_le N.2.1 hv
  have h2 := (act_mem_sheet N.2.1 hv).2
  have h3 := hT v hp
  have h4 := hT _ hq'
  have h5 := hv.2
  calc _ ≤ 6 * v 0 * act N.1 v 0 := h1
    _ ≤ 6 * T * T := by gcongr

/-- The action on `ℋ` is free: a stabiliser is finite, and the group has no torsion. -/
theorem free_aux {γ : isom 2} (hγ : γ ∈ arithGroup) {x : Causal.Minkowski 2} (hx : x ∈ ℋ)
    (h : γ • x = x) : γ = 1 := by
  have hfin := proper_aux (K := {x}) (by simpa using hx) isCompact_singleton
  have hpow : ∀ n : ℕ, γ ^ n • x = x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_smul, h, ih]
  have h1 : (Set.range fun n : ℕ => γ ^ n).Finite := hfin.subset (by
    rintro _ ⟨n, rfl⟩
    exact ⟨arithGroup.pow_mem hγ n, x, ⟨x, rfl, hpow n⟩, rfl⟩)
  have h2 : IsOfFinOrder γ := by
    by_contra hn
    exact Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hn) h1
  obtain ⟨n, hn, h3⟩ := isOfFinOrder_iff_pow_eq_one.1 h2
  obtain ⟨N, rfl⟩ := hγ
  have h4 : N ^ n = 1 := toIsom_injective (by rw [map_pow, h3, map_one])
  have h5 : N = 1 := Subtype.ext (eq_one_of_pow_eq_one hn N.2.2 (congrArg Subtype.val h4))
  rw [h5, map_one]

/-- The reduced part `{t ≤ 1}` of the sheet is compact. -/
theorem isCompact_reduced : IsCompact {v : Fin 3 → ℝ | v ∈ sheet ∧ v 0 ≤ 1} := by
  have hc : IsClosed {v : Fin 3 → ℝ | form v = -1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1} := by
    have h1 : Continuous form := by unfold form; fun_prop
    exact (isClosed_eq h1 continuous_const).inter
      ((isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const))
  have he : {v : Fin 3 → ℝ | v ∈ sheet ∧ v 0 ≤ 1} =
      {v : Fin 3 → ℝ | form v = -1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1} := by
    ext v
    refine ⟨fun h => ⟨h.1.1, h.1.2.le, h.2⟩, fun h => ⟨⟨h.1, lt_of_le_of_ne h.2.1 fun h0 => ?_⟩, h.2.2⟩⟩
    have := h.1
    simp only [form, ← h0] at this
    nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  rw [he]
  refine (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset
    hc ?_
  rintro v ⟨h1, h2, h3⟩ i -
  simp only [form] at h1
  refine abs_le.1 (abs_le_of_sq_le_sq ?_ (by norm_num))
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]

/-- The action of a matrix is continuous. -/
theorem continuous_act (N : GL (Fin 3) ℤ) : Continuous (act N) :=
  Continuous.matrix_mulVec continuous_const continuous_id

/-- The quotient is compact: `ℋ` is covered by the images of one compact set. -/
theorem cocompact_aux : ∃ K ⊆ ℋ, IsCompact K ∧ ∀ x ∈ ℋ, ∃ γ ∈ arithGroup, ∃ y ∈ K, γ • y = x := by
  classical
  -- one matrix of `O'(f, ℤ)` for each class modulo 3
  have hrep : ∀ c : GL (Fin 3) (ZMod 3), ∃ g ∈ fullGroup, ∀ N ∈ fullGroup, red N = c → red g = c :=
    fun c => by
      by_cases h : ∃ N ∈ fullGroup, red N = c
      · obtain ⟨N, hN, hc⟩ := h; exact ⟨N, hN, fun _ _ _ => hc⟩
      · exact ⟨1, fullGroup.one_mem, fun N hN hc => (h ⟨N, hN, hc⟩).elim⟩
  choose g hg hgc using hrep
  set K₀ := {v : Fin 3 → ℝ | v ∈ sheet ∧ v 0 ≤ 1}
  refine ⟨⋃ c, (fun v => emb (act (g c)⁻¹ v)) '' K₀, ?_, ?_, ?_⟩
  · refine iUnion_subset fun c => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact emb_mem_hyp.2 (act_mem_sheet (fullGroup.inv_mem (hg c)) hv.1)
  · exact isCompact_iUnion fun c =>
      isCompact_reduced.image (continuous_emb.comp (continuous_act _))
  · intro x hx
    obtain ⟨v, rfl⟩ := emb.surjective x
    have hv := emb_mem_hyp.1 hx
    obtain ⟨N, hN, h1⟩ := exists_reduced hv
    have hh : N⁻¹ * g (red N) ∈ congGroup := by
      refine ⟨fullGroup.mul_mem (fullGroup.inv_mem hN) (hg _), ?_⟩
      show red _ = 1
      rw [map_mul, map_inv, hgc _ N hN rfl, inv_mul_cancel]
    refine ⟨toIsom ⟨_, hh⟩, ⟨_, rfl⟩, _, mem_iUnion.2 ⟨red N, act N v, ⟨act_mem_sheet hN hv, h1⟩, rfl⟩, ?_⟩
    rw [toIsom_smul_emb]
    show emb (act (N⁻¹ * g (red N)) _) = _
    rw [← act_mul, ← act_mul]
    congr 1
    rw [show N⁻¹ * g (red N) * (g (red N))⁻¹ * N = 1 by group, act_one]

/-! ### Four elements -/

/-- `a`, with its inverse; the columns are the images of the vectors of the axes `t`, `x`, `y`. -/
def matA : GL (Fin 3) ℤ :=
  ⟨!![28, -15, -6; -18, 10, 3; -45, 24, 10], !![28, 6, 15; 45, 10, 24; 18, 3, 10], by decide +kernel,
    by decide +kernel⟩

/-- `b`. -/
def matB : GL (Fin 3) ℤ :=
  ⟨!![28, -6, -15; -45, 10, 24; -18, 3, 10], !![28, 15, 6; 18, 10, 3; 45, 24, 10], by decide +kernel,
    by decide +kernel⟩

/-- `c`. -/
def matC : GL (Fin 3) ℤ :=
  ⟨!![28, -15, 6; -18, 10, -3; 45, -24, 10], !![28, 6, -15; 45, 10, -24; -18, -3, 10],
    by decide +kernel, by decide +kernel⟩

/-- `e`. -/
def matE : GL (Fin 3) ℤ :=
  ⟨!![28, -6, 15; -45, 10, -24; 18, -3, 10], !![28, 15, -6; 18, 10, -3; -45, -24, 10],
    by decide +kernel, by decide +kernel⟩

/-- `a` is in the group. -/
theorem matA_mem : matA ∈ congGroup :=
  ⟨by constructor <;> decide +kernel, Units.ext (by decide +kernel)⟩
/-- `b` is in the group. -/
theorem matB_mem : matB ∈ congGroup :=
  ⟨by constructor <;> decide +kernel, Units.ext (by decide +kernel)⟩
/-- `c` is in the group. -/
theorem matC_mem : matC ∈ congGroup :=
  ⟨by constructor <;> decide +kernel, Units.ext (by decide +kernel)⟩
/-- `e` is in the group. -/
theorem matE_mem : matE ∈ congGroup :=
  ⟨by constructor <;> decide +kernel, Units.ext (by decide +kernel)⟩

open scoped commutatorElement in
/-- `⁅⁅a, b⁆, ⁅c, e⁆⁆ ≠ 1`. -/
theorem commutator_ne_one : ⁅⁅matA, matB⁆, ⁅matC, matE⁆⁆ ≠ 1 := fun h =>
  absurd (congrArg (fun N : GL (Fin 3) ℤ => N.1 0 0) h) (by decide +kernel)

/-- The group is not metabelian. -/
theorem nonmetabelian_aux : ¬ IsMetabelianGroup arithGroup := by
  refine BTZAdm.not_isMetabelianGroup_of_injective matrixEquiv.toMonoidHom matrixEquiv.injective
    fun h => commutator_ne_one ?_
  exact congrArg Subtype.val (h ⟨_, matA_mem⟩ ⟨_, matB_mem⟩ ⟨_, matC_mem⟩ ⟨_, matE_mem⟩)

/-- **The group is cocompact, free and proper on `ℋ`, and not metabelian**. -/
theorem isCocompactFuchsian : BTZHolInj.IsCocompactFuchsian arithGroup where
  fix := by
    rintro _ ⟨N, rfl⟩
    have h := toIsom_smul_emb N 0
    rw [map_zero] at h
    rw [h]; simp [act]
  free _ hγ h1 _ hx h := h1 (free_aux hγ hx h)
  proper _ hK hKc := proper_aux hK hKc
  cocompact := cocompact_aux
  nonmetabelian := nonmetabelian_aux

/-! ### Instances -/

/-- **An explicit element**: `a`, `a(√3 t, x, y) = (√3 (28t − 15x − 6y), −18t + 10x + 3y,
−45t + 24x + 10y)`, is in the group, its linear part has trace `48`, so it is not `1`. -/
theorem exists_element : ∃ γ ∈ arithGroup, (∀ t x y : ℝ, γ • ((√3 * t, !₂[x, y]) : Causal.Minkowski 2) =
      (√3 * (28 * t - 15 * x - 6 * y), !₂[-18 * t + 10 * x + 3 * y, -45 * t + 24 * x + 10 * y])) ∧
    LinearMap.trace ℝ _ (linOf γ : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = 48 ∧ γ ≠ 1 := by
  have ht : LinearMap.trace ℝ _ (linOf (toIsom ⟨matA, matA_mem⟩) :
      Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = 48 := by
    rw [linOf_toIsom, trace_lin, show (matA.1).trace = 48 by decide +kernel]; norm_num
  refine ⟨toIsom ⟨matA, matA_mem⟩, ⟨_, rfl⟩, fun t x y => ?_, ht, fun h => ?_⟩
  · have h := toIsom_smul_emb ⟨matA, matA_mem⟩ ![t, x, y]
    have e : act matA ![t, x, y] =
        ![28 * t - 15 * x - 6 * y, -18 * t + 10 * x + 3 * y, -45 * t + 24 * x + 10 * y] := by
      ext i; fin_cases i <;> simp [act_apply, matA]
      ring
    rw [show (⟨matA, matA_mem⟩ : congGroup).1 = matA from rfl, e] at h
    exact h
  · rw [h, show linOf (1 : isom 2) = LinearEquiv.refl ℝ _ from rfl] at ht
    have h1 : LinearMap.trace ℝ _ (LinearMap.id : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = 48 := ht
    rw [LinearMap.trace_id] at h1
    have h2 : Module.finrank ℝ (Causal.Minkowski 2) = 3 := by
      rw [← emb.finrank_eq]; simp
    rw [h2] at h1; norm_num at h1

/-- **A point reduced step by step**: `(7, 11, 5)`, of `f = −1`, has `x > t`; `sR` sends it to
`(3, −1, 5)`, `sXY` to `(3, 5, −1)`, `sR` to `(1, −1, −1)`, and `t = 1`. -/
theorem reduce_point : (![7, 11, 5] : Fin 3 → ℝ) ∈ sheet ∧ act sR ![7, 11, 5] = ![3, -1, 5] ∧
    act sXY ![3, -1, 5] = ![3, 5, -1] ∧ act sR ![3, 5, -1] = ![1, -1, -1] ∧
    act (sR * sXY * sR) ![7, 11, 5] = ![1, -1, -1] := by
  have h1 : act sR ![7, 11, 5] = ![3, -1, 5] := by
    rw [act_sR]; ext i; fin_cases i <;> (norm_num; try rfl)
  have h2 : act sXY ![3, -1, 5] = ![3, 5, -1] := by
    rw [act_sXY]; ext i; fin_cases i <;> simp
  have h3 : act sR ![3, 5, -1] = ![1, -1, -1] := by
    rw [act_sR]; ext i; fin_cases i <;> (norm_num; try rfl)
  refine ⟨⟨by simp [form]; norm_num, by simp⟩, h1, h2, h3, ?_⟩
  rw [act_mul, act_mul, h1, h2, h3]

end Isometries

/-! ## § 3 The surface `Γ∖ℋ` and the product structure of the quotients of the two cones -/

section Topology

open Causal.Flat BTZHolInj

/-- The hyperboloid `{⟨x, x⟩ = −1, t > 0}` of `𝐌³`. -/
local notation "ℋ" => (Causal.Flat.graph (hyperboloid 2) : Set (Causal.Minkowski 2))

variable {Γ : Subgroup (isom 2)}

/-- The hyperboloid with the action of `Γ`. -/
def hypAct (h : IsCocompactFuchsian Γ) : SubMulAction Γ (Causal.Minkowski 2) where
  carrier := ℋ
  smul_mem' γ _ hx := h.ccAction.smul_mem γ.2 hx

/-- The action on `ℋ` is that on `𝐌³`. -/
theorem coe_smul_hypAct (h : IsCocompactFuchsian Γ) (γ : Γ) (x : hypAct h) :
    ((γ • x : hypAct h) : Causal.Minkowski 2) = (γ : isom 2) • (x : Causal.Minkowski 2) := by
  rw [SubMulAction.val_smul, Subgroup.smul_def]

/-- **The surface `Σ = Γ∖ℋ`**: the orbit space, with the quotient topology. -/
def Surf (h : IsCocompactFuchsian Γ) : Type := MulAction.orbitRel.Quotient Γ (hypAct h)

instance (h : IsCocompactFuchsian Γ) : TopologicalSpace (Surf h) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient Γ (hypAct h)))

/-- The projection `ℋ → Σ`. -/
noncomputable def surfMk (h : IsCocompactFuchsian Γ) (x : hypAct h) : Surf h :=
  (Quotient.mk _ x : MulAction.orbitRel.Quotient Γ (hypAct h))

/-- The fibres of `ℋ → Σ` are the orbits. -/
theorem surfMk_eq_iff (h : IsCocompactFuchsian Γ) {x y : hypAct h} :
    surfMk h x = surfMk h y ↔ ∃ γ ∈ Γ, γ • (x : Causal.Minkowski 2) = y := by
  rw [eq_comm]
  show (Quotient.mk _ y : MulAction.orbitRel.Quotient Γ (hypAct h)) = Quotient.mk _ x ↔ _
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, γ.2, (coe_smul_hypAct h γ x).symm.trans (congrArg _ hγ)⟩
  · rintro ⟨γ, hγ, e⟩
    exact ⟨⟨γ, hγ⟩, Subtype.ext ((coe_smul_hypAct h ⟨γ, hγ⟩ x).trans e)⟩

instance (h : IsCocompactFuchsian Γ) : ContinuousConstSMul Γ (hypAct h) :=
  ⟨fun γ => ((continuous_const_smul (γ : isom 2)).comp continuous_subtype_val).subtype_mk _⟩

/-- The projection is open. -/
theorem isOpenQuotientMap_surfMk (h : IsCocompactFuchsian Γ) : IsOpenQuotientMap (surfMk h) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- `ℋ` is homeomorphic to the plane, by `(t, x, y) ↦ (x, y)`. -/
noncomputable def hypHomeo (h : IsCocompactFuchsian Γ) : hypAct h ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun p := (p : Causal.Minkowski 2).2
  invFun x := ⟨(hyperboloid 2 x, x), rfl⟩
  left_inv p := Subtype.ext (Prod.ext (show hyperboloid 2 _ = _ from (p.2 : _ = _).symm) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_hyperboloid.prodMk continuous_id).subtype_mk _

instance (h : IsCocompactFuchsian Γ) : LocallyCompactSpace (hypAct h) :=
  (hypHomeo h).isClosedEmbedding.locallyCompactSpace

instance (h : IsCocompactFuchsian Γ) : ProperlyDiscontinuousSMul Γ (hypAct h) where
  finite_disjoint_inter_image := by
    intro K L hK hL
    have h1 := h.proper (Subtype.val '' (K ∪ L)) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
      ((hK.union hL).image continuous_subtype_val)
    refine Set.Finite.of_finite_image (h1.subset ?_) (f := Subtype.val) Subtype.val_injective.injOn
    rintro _ ⟨γ, ⟨_, ⟨x, hx, rfl⟩, hy⟩, rfl⟩
    exact ⟨γ.2, _, ⟨x, ⟨x, Or.inl hx, rfl⟩, rfl⟩, ⟨_, Or.inr hy, rfl⟩⟩

instance (h : IsCocompactFuchsian Γ) : IsCancelSMul Γ (hypAct h) := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  intro γ x hx
  by_contra h1
  exact h.free γ γ.2 (fun e => h1 (Subtype.ext e)) x x.2 (congrArg Subtype.val hx)

instance (h : IsCocompactFuchsian Γ) : T2Space (Surf h) :=
  inferInstanceAs (T2Space (Quotient (MulAction.orbitRel Γ (hypAct h))))

/-- The projection is a covering. -/
theorem isCoveringMap_surfMk (h : IsCocompactFuchsian Γ) : IsCoveringMap (surfMk h) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := hypAct h)).isCoveringMap

/-- **`Σ = Γ∖ℋ` is a closed connected surface**: compact, connected, Hausdorff, locally homeomorphic
to the plane; and `ℋ → Σ` is a covering of it by a space homeomorphic to the plane. -/
theorem surface (h : IsCocompactFuchsian Γ) : CompactSpace (Surf h) ∧ ConnectedSpace (Surf h) ∧
    IsTopologicalSurface (Surf h) ∧ IsCoveringMap (surfMk h) := by
  have hq := isOpenQuotientMap_surfMk h
  have hcov := isCoveringMap_surfMk h
  refine ⟨⟨?_⟩, ?_, ⟨inferInstance, fun q => ?_⟩, hcov⟩
  · obtain ⟨K, hK, hKc, hKΓ⟩ := h.cocompact
    have hK' : IsCompact (Subtype.val ⁻¹' K : Set (hypAct h)) := by
      rw [Subtype.isCompact_iff, show (Subtype.val '' (Subtype.val ⁻¹' K : Set (hypAct h))) = K from ?_]
      · exact hKc
      · ext x
        exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hK hx⟩, hx, rfl⟩⟩
    have hu : (univ : Set (Surf h)) = surfMk h '' (Subtype.val ⁻¹' K) := by
      refine (eq_univ_of_forall fun q => ?_).symm
      obtain ⟨x, rfl⟩ := hq.surjective q
      obtain ⟨γ, hγ, y, hy, e⟩ := hKΓ x x.2
      exact ⟨⟨y, hK hy⟩, hy, (surfMk_eq_iff h).2 ⟨γ, hγ, e⟩⟩
    rw [hu]; exact hK'.image hq.continuous
  · haveI : ConnectedSpace (hypAct h) := (hypHomeo h).symm.surjective.connectedSpace
      (hypHomeo h).symm.continuous
    exact hq.surjective.connectedSpace hq.continuous
  · obtain ⟨x, rfl⟩ := hq.surjective q
    obtain ⟨e, hx, he⟩ := hcov.isLocalHomeomorph x
    refine ⟨e.symm.trans (hypHomeo h).toOpenPartialHomeomorph, ?_⟩
    rw [he]
    simpa using e.map_source hx

/-- Two open quotient maps with the same fibres have homeomorphic images. -/
theorem exists_homeomorph_of_fibres {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Y} {g : X → Z} (hf : IsOpenQuotientMap f)
    (hg : IsOpenQuotientMap g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ Φ : Y ≃ₜ Z, ∀ x, Φ (f x) = g x := by
  have key : ∀ x, g (surjInv hf.surjective (f x)) = g x := fun x =>
    (h _ _).1 (surjInv_eq hf.surjective (f x))
  have key' : ∀ x, f (surjInv hg.surjective (g x)) = f x := fun x =>
    (h _ _).2 (surjInv_eq hg.surjective (g x))
  refine ⟨⟨⟨fun y => g (surjInv hf.surjective y), fun z => f (surjInv hg.surjective z), fun y => ?_,
    fun z => ?_⟩, ?_, ?_⟩, key⟩
  · exact (key' _).trans (surjInv_eq hf.surjective y)
  · exact (key _).trans (surjInv_eq hg.surjective z)
  · exact hf.isQuotientMap.continuous_iff.2 (by simpa only [comp_def, key] using hg.continuous)
  · exact hg.isQuotientMap.continuous_iff.2 (by simpa only [comp_def, key'] using hf.continuous)

/-- An isometry which fixes the origin commutes with the homotheties. -/
theorem smul_smul_of_fix {γ : isom 2} (h : γ • (0 : Causal.Minkowski 2) = 0) (c : ℝ)
    (x : Causal.Minkowski 2) : γ • (c • x) = c • (γ • x) := by
  rw [smul_eq_lin_add, map_zero, zero_add] at h
  rw [smul_eq_lin_add, smul_eq_lin_add γ x, h, map_smul, add_zero, add_zero]

/-- A point `eˢ x`, `x ∈ ℋ`, of the future cone. -/
theorem exp_smul_mem {x : Causal.Minkowski 2} (hx : x ∈ ℋ) (s : ℝ) :
    Real.exp s • x ∈ futureTimelikeCone 2 := by
  rw [graph_hyperboloid] at hx
  have h1 := Real.exp_pos s
  refine ⟨mul_pos h1 hx.2, ?_⟩
  rw [minkQ_smul, hx.1]; nlinarith [sq_pos_of_pos h1]

/-- A point `−eˢ x`, `x ∈ ℋ`, of the past cone. -/
theorem neg_exp_smul_mem {x : Causal.Minkowski 2} (hx : x ∈ ℋ) (s : ℝ) :
    -(Real.exp s • x) ∈ pastTimelikeCone := by
  show IsFutureTimelike (- -(Real.exp s • x))
  rw [neg_neg]
  exact exp_smul_mem hx s

/-- **Polar coordinates**: `(x, s) ↦ eˢ x` is a homeomorphism of `ℋ × ℝ` onto the future cone. -/
noncomputable def polar (h : IsCocompactFuchsian Γ) : hypAct h × ℝ ≃ₜ futureTimelikeCone 2 where
  toFun p := ⟨Real.exp p.2 • (p.1 : Causal.Minkowski 2), exp_smul_mem p.1.2 p.2⟩
  invFun p := (⟨(√(-Causal.Flat.minkQ (p : Causal.Minkowski 2)))⁻¹ • (p : Causal.Minkowski 2), by
      have hp : IsFutureTimelike (p : Causal.Minkowski 2) := p.2
      have h1 : 0 < √(-Causal.Flat.minkQ (p : Causal.Minkowski 2)) := Real.sqrt_pos.2 (by linarith [hp.2])
      show _ ∈ ℋ
      rw [graph_hyperboloid]
      refine ⟨?_, mul_pos (inv_pos.2 h1) hp.1⟩
      rw [minkQ_smul, inv_pow, Real.sq_sqrt (by linarith [hp.2])]
      have := hp.2.ne
      field_simp⟩, Real.log (√(-Causal.Flat.minkQ (p : Causal.Minkowski 2))))
  left_inv p := by
    obtain ⟨x, s⟩ := p
    have hx : (x : Causal.Minkowski 2) ∈ ℋ := x.2
    rw [graph_hyperboloid] at hx
    have h1 : √(-Causal.Flat.minkQ (Real.exp s • (x : Causal.Minkowski 2))) = Real.exp s := by
      rw [minkQ_smul, hx.1, show -(Real.exp s ^ 2 * -1) = Real.exp s ^ 2 by ring,
        Real.sqrt_sq (Real.exp_pos s).le]
    refine Prod.ext (Subtype.ext ?_) ?_
    · show (√(-Causal.Flat.minkQ (Real.exp s • (x : Causal.Minkowski 2))))⁻¹ • Real.exp s • _ = _
      rw [h1, inv_smul_smul₀ (Real.exp_pos s).ne']
    · show Real.log (√(-Causal.Flat.minkQ (Real.exp s • (x : Causal.Minkowski 2)))) = s
      rw [h1, Real.log_exp]
  right_inv p := by
    have hp : IsFutureTimelike (p : Causal.Minkowski 2) := p.2
    have h1 : 0 < √(-Causal.Flat.minkQ (p : Causal.Minkowski 2)) := Real.sqrt_pos.2 (by linarith [hp.2])
    refine Subtype.ext ?_
    show Real.exp (Real.log _) • _⁻¹ • (p : Causal.Minkowski 2) = p
    rw [Real.exp_log h1, smul_inv_smul₀ h1.ne']
  continuous_toFun := ((Real.continuous_exp.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun := by
    have h1 : Continuous fun p : futureTimelikeCone 2 =>
        √(-Causal.Flat.minkQ (p : Causal.Minkowski 2)) :=
      Real.continuous_sqrt.comp (continuous_minkQ.comp continuous_subtype_val).neg
    have h2 : ∀ p : futureTimelikeCone 2, √(-Causal.Flat.minkQ (p : Causal.Minkowski 2)) ≠ 0 := fun p => by
      have hp : IsFutureTimelike (p : Causal.Minkowski 2) := p.2
      exact (Real.sqrt_pos.2 (by linarith [hp.2])).ne'
    exact (((h1.inv₀ h2).smul continuous_subtype_val).subtype_mk _).prodMk (h1.log h2)

/-- `eˢ x` and `eˢ' x'` are in the same orbit if and only if `s = s'` and `x`, `x'` are. -/
theorem polar_orbit_iff (h : IsCocompactFuchsian Γ) (x y : hypAct h) (s t : ℝ) :
    (∃ γ ∈ Γ, γ • (Real.exp s • (x : Causal.Minkowski 2)) = Real.exp t • (y : Causal.Minkowski 2)) ↔
      surfMk h x = surfMk h y ∧ s = t := by
  rw [surfMk_eq_iff]
  constructor
  · rintro ⟨γ, hγ, e⟩
    rw [smul_smul_of_fix (h.fix γ hγ)] at e
    have h1 : γ • (x : Causal.Minkowski 2) ∈ ℋ := h.ccAction.smul_mem hγ x.2
    have h2 := (polar h).injective (a₁ := (⟨_, h1⟩, s)) (a₂ := (y, t)) (Subtype.ext e)
    exact ⟨⟨γ, hγ, congrArg (fun p => (p.1 : Causal.Minkowski 2)) h2⟩, congrArg Prod.snd h2⟩
  · rintro ⟨⟨γ, hγ, e⟩, rfl⟩
    exact ⟨γ, hγ, by rw [smul_smul_of_fix (h.fix γ hγ), e]⟩

/-- **The product structure, future cone**: a quotient `P = Γ∖I⁺(0)` is homeomorphic to `Σ × ℝ`,
`Σ = Γ∖ℋ`, by `([x], s) ↦ [eˢ x]`. -/
theorem exists_homeomorph_future (h : IsCocompactFuchsian Γ) {P : FlatSpacetime.{0} 2}
    (hP : IsQuotientOf P Γ (futureTimelikeCone 2)) :
    ∃ (π : futureTimelikeCone 2 → P) (Φ : Surf h × ℝ ≃ₜ P), DomainQuotient.IsQuotProj Γ π ∧
      ∀ (x : hypAct h) (s : ℝ),
        Φ (surfMk h x, s) = π ⟨Real.exp s • (x : Causal.Minkowski 2), exp_smul_mem x.2 s⟩ := by
  obtain ⟨π, hπ⟩ := DomainQuotient.exists_isQuotProj hP
  have h1 : IsOpenQuotientMap (Prod.map (surfMk h) (id : ℝ → ℝ)) :=
    (isOpenQuotientMap_surfMk h).prodMap IsOpenQuotientMap.id
  have h2 : IsOpenQuotientMap (π ∘ polar h) :=
    (⟨hπ.surjective, hπ.covering.continuous, hπ.covering.isOpenMap⟩ : IsOpenQuotientMap π).comp
      (polar h).isOpenQuotientMap
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fibres h1 h2 (by
    rintro ⟨x, s⟩ ⟨y, t⟩
    exact Prod.mk_inj.trans ((polar_orbit_iff h x y s t).symm.trans
      (hπ.fibre (polar h (x, s)) (polar h (y, t))).symm))
  exact ⟨π, Φ, hπ, fun x s => hΦ (x, s)⟩

/-- The same for `−eˢ x`. -/
theorem polar_orbit_neg_iff (h : IsCocompactFuchsian Γ) (x y : hypAct h) (s t : ℝ) :
    (∃ γ ∈ Γ, γ • (-(Real.exp s • (x : Causal.Minkowski 2))) =
        -(Real.exp t • (y : Causal.Minkowski 2))) ↔ surfMk h x = surfMk h y ∧ s = t := by
  rw [← polar_orbit_iff h x y s t]
  refine exists_congr fun γ => and_congr_right fun hγ => ?_
  rw [smul_neg_of_fix (h.fix γ hγ), neg_inj]

/-- `p ↦ −p`, from the future cone to the past cone. -/
def negCone : futureTimelikeCone 2 ≃ₜ pastTimelikeCone :=
  (Homeomorph.neg (Causal.Minkowski 2)).subtype fun p => by
    show _ ↔ IsFutureTimelike (- -p)
    rw [neg_neg]; rfl

/-- **The product structure, past cone**: a quotient `Q = Γ∖I⁻(0)` is homeomorphic to `Σ × ℝ`, by
`([x], s) ↦ [−eˢ x]`. -/
theorem exists_homeomorph_past (h : IsCocompactFuchsian Γ) {Q : FlatSpacetime.{0} 2}
    (hQ : IsQuotientOf Q Γ pastTimelikeCone) :
    ∃ (π : pastTimelikeCone → Q) (Φ : Surf h × ℝ ≃ₜ Q), DomainQuotient.IsQuotProj Γ π ∧
      ∀ (x : hypAct h) (s : ℝ), Φ (surfMk h x, s) = π ⟨-(Real.exp s • (x : Causal.Minkowski 2)),
        neg_exp_smul_mem x.2 s⟩ := by
  obtain ⟨π, hπ⟩ := DomainQuotient.exists_isQuotProj hQ
  have h1 : IsOpenQuotientMap (Prod.map (surfMk h) (id : ℝ → ℝ)) :=
    (isOpenQuotientMap_surfMk h).prodMap IsOpenQuotientMap.id
  have h2 : IsOpenQuotientMap (π ∘ (negCone ∘ polar h)) :=
    (⟨hπ.surjective, hπ.covering.continuous, hπ.covering.isOpenMap⟩ : IsOpenQuotientMap π).comp
      (negCone.isOpenQuotientMap.comp (polar h).isOpenQuotientMap)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_fibres h1 h2 (by
    rintro ⟨x, s⟩ ⟨y, t⟩
    exact Prod.mk_inj.trans ((polar_orbit_neg_iff h x y s t).symm.trans
      (hπ.fibre (negCone (polar h (x, s))) (negCone (polar h (y, t)))).symm))
  exact ⟨π, Φ, hπ, fun x s => hΦ (x, s)⟩

end Topology

/-! ## § 4 For `s = 0` the holonomy is not injective -/

section Main

open Causal.Flat BTZHolInj
open E0CBG E0Spear

/-- **For `s = 0` the holonomy is not injective, for one closed surface** (l.1652–1655; l.1648 allows
`s = 0`), without hypothesis. `Γ = arithGroup`, an explicit group of integral matrices, and `Σ = Γ∖ℋ`, a closed
connected surface. `P = Γ∖I⁺(0)` and `Q = Γ∖I⁻(0)`, read as `𝔼₀`-manifolds with no singular line, are
globally hyperbolic, Cauchy-compact, Cauchy-maximal and homeomorphic to `Σ × ℝ`; `π₁(P)` is not
metabelian; for every base points they have developing pairs with the same holonomy, faithful of
image `Γ`, through an isomorphism `θ` of `π₁(P)` onto `π₁(Q)`; and there is no `𝔼₀`-morphism `P → Q`
at all, so none that respects `θ`. In words: the map which sends a marked manifold (the marking read
on `π₁`) to its holonomy takes the same value at two marked manifolds that are not isomorphic. That
`Σ` is orientable, and its genus, are not in the statement (SCOPE (a)). -/
theorem hol_not_injective :
    ∃ P Q : FlatSpacetime.{0} 2,
      IsQuotientOf P arithGroup (futureTimelikeCone 2) ∧ IsQuotientOf Q arithGroup pastTimelikeCone ∧
      ((CE (E0AbsMax.FlatE0 P)).GloballyHyperbolic ∧
        (∃ S, E0Surgery.IsE0C1SpacelikeCauchy (E0AbsMax.FlatE0 P) S) ∧
        IsE0CauchyMaximal (E0AbsMax.FlatE0 P)) ∧
      ((CE (E0AbsMax.FlatE0 Q)).GloballyHyperbolic ∧
        (∃ S, E0Surgery.IsE0C1SpacelikeCauchy (E0AbsMax.FlatE0 Q) S) ∧
        IsE0CauchyMaximal (E0AbsMax.FlatE0 Q)) ∧
      (∀ (x₀ : e0RegMFlat (E0AbsMax.FlatE0 P)) (y₀ : e0RegMFlat (E0AbsMax.FlatE0 Q)),
        ¬ IsMetabelianGroup (Causal.Deck
            (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀)) ∧
        ∃ (D : Causal.UniversalCover (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀ → Causal.Minkowski 2)
          (ρ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀) →*
            isom 2)
          (D' : Causal.UniversalCover (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀ → Causal.Minkowski 2)
          (ρ' : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀) →*
            isom 2)
          (θ : Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 P)) x₀) ≃*
            Causal.Deck (Causal.UniversalCover.proj (e0RegMFlat (E0AbsMax.FlatE0 Q)) y₀)),
          IsDevelopingPair x₀ D ρ ∧ IsDevelopingPair y₀ D' ρ' ∧ Injective ρ ∧ ρ.range = arithGroup ∧
            ∀ γ, ρ' (θ γ) = ρ γ) ∧
      (∀ F : E0AbsMax.FlatE0 P → E0AbsMax.FlatE0 Q, ¬ IsE0Mor F univ) ∧
      (CompactSpace (Surf isCocompactFuchsian) ∧ ConnectedSpace (Surf isCocompactFuchsian) ∧
        IsTopologicalSurface (Surf isCocompactFuchsian)) ∧
      Nonempty (Surf isCocompactFuchsian × ℝ ≃ₜ E0AbsMax.FlatE0 P) ∧
      Nonempty (Surf isCocompactFuchsian × ℝ ≃ₜ E0AbsMax.FlatE0 Q) := by
  obtain ⟨P, Q, hP, hQ, h1, h2, h3, h4⟩ := hol_not_injective_of_cocompact isCocompactFuchsian
  obtain ⟨-, Φ, -⟩ := exists_homeomorph_future isCocompactFuchsian hP
  obtain ⟨-, Ψ, -⟩ := exists_homeomorph_past isCocompactFuchsian hQ
  obtain ⟨s1, s2, s3, -⟩ := surface isCocompactFuchsian
  exact ⟨P, Q, hP, hQ, h1, h2, h3, h4, ⟨s1, s2, s3⟩, ⟨Φ⟩, ⟨Ψ⟩⟩

end Main

end CocompactFuchsian

end GX
