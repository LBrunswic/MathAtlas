import GX.Lorentz.HypTriangle
import GX.BBS.HSCausal
import GX.BBS.HSIsotropicFoliation

/-!
# BBS § 7, the data of the white hole–black hole double: a de Sitter triangle with three time-like sides, its reflections, its vertex holonomies, and the rational kite triangle

Target `T-bbs-wbh-data` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N52 § 1, after N51 § 3; DEC-213, DEC-214). **No label is marked here.**
This is step (a) of five toward the second sentence of `bbsrem:easy_construct_singular_hyperbolic`
(`colI_v1.tex` l.2233–2253) and case (4) of `bbsthm:thierry` (l.2191–2192): the double of the
triangle built here is T-bbs-wbh-double. **0 `sorry`**, standard axioms only.

> The existence of interactions of a white hole with black hole is slightly less obvious.
> (`colI_v1.tex` l.2233)

> If $\bar{q}'$ is well-chosen, $l'_{1}$ and $l'_{2}$ have the same proper time. Then we can glue
> one to the other by a hyperbolic isometry. (`colI_v1.tex` l.2250)

## Main declarations

* **(1) The structure** `GX.DSTriangle`, parallel to `GX.HypTriangle`: vertices `v i` on the
  hyperboloid `{Q = 1}` of `dS²` with `0 < x`, inward unit normals `n k` (side `k` opposite `v k`)
  with `⟨n_j, v_i⟩ = 0` for `j ≠ i` and `⟨n_i, v_i⟩ > 0`, and time-like sides,
  `1 < ⟨v_i, v_j⟩` for `i ≠ j` (`GX.DSTriangle.minkQ_v_sub_v_neg`). The cone
  `GX.DSTriangle.T = {z : ∀ k, ⟨n_k, z⟩ ≥ 0}` is spanned by the vertices
  (`GX.DSTriangle.eq_sum`); **the Gram bound** `(Σ μ_i)² ≤ Q z` on `T`
  (`GX.DSTriangle.sq_sum_μ_le`) gives **`T ∖ {0} ⊂ dS²`** (`GX.DSTriangle.minkQ_pos_of_mem_T`), and
  `T ∖ {0} ⊂ {x > 0}` (`GX.DSTriangle.x_pos_of_mem_T`).
* **(2) Reflections and holonomies.** `GX.DSTriangle.σ k = minkRefl (n k)` fixes the side `k`
  (`GX.DSTriangle.σ_side`, `GX.DSTriangle.σ_v`) and reverses `n k`; the vertex holonomy
  `GX.DSTriangle.g i = σ_{i+1} σ_{i+2} ∈ SO₀(1,2)` fixes `v i` (`GX.DSTriangle.g_v`), lies in
  `Γ` of the ray `GX.DSTriangle.vRay i` (`GX.DSTriangle.g_mem_gammaP`, `GX.DSTriangle.gP`) and is
  not `1` (`GX.DSTriangle.g_ne_one`). The ray is in `dS²` and its hyperboloid point is `v i`
  (`GX.DSTriangle.dsHat_vRay`), so `DSLe` of two vertex rays is read on `v_j − v_i`
  (`GX.DSTriangle.dsLe_vRay_iff`).
* **(3) The instance** `GX.dsKite` (N52 § 1): `p = (0, 1, 0)`, `q = (−25/32, 5/4, 7/32)`,
  `q′ = (−4/3, 5/3, 0)`, normals `(−5/4, 1, −5/4)`, `(0, 0, 1)`, `(7/24, 0, −25/24)`. Every field
  and every identity of N52 § 1 by `norm_num`: `GX.dsKite_minkB_n_v` (`1, 7/32, 7/18`),
  `GX.dsKite_gram` (`−25/24, 5/3, −5/4`), `GX.dsKite_minkB_v_v` (`5/4, 25/24, 5/3`) and the proper
  times `log 2, log (4/3), log 3` (`GX.dsKite_minkB_v_v_cosh`), `GX.dsKite_t_sub`
  (`25/32, 53/96, 4/3`); **the strict causal order `q′ ≺ q ≺ p`** (`GX.dsKite_isFutureTimelike`,
  `GX.dsKite_dsLe`); the ray of `p` is `isoBasePt` (`GX.dsKite_vRay_zero`); **the kite reading**:
  `g 0 = HS.boost 1 (log (16/9))` (`GX.dsKite_g_zero`), `σ₁ q = γ₀ q` (`GX.dsKite_σ_one_v_one`),
  and `h = σ₁σ₀` (`GX.dsKiteH`) fixes `q′`, lies in `Γ_{q′}` and maps `q` to `γ₀ q`
  (`GX.dsKiteH_spec`).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « $\bar{q}'$ well-chosen », « the same proper time » (l.2250) | ✓ read through N52 § 1: the quadrilateral is the double of `T = (p, q, q′)`; the data are `GX.dsKite` |
| « a hyperbolic isometry » gluing the sides (l.2250) | ✓ `GX.dsKite_g_zero` (`γ₀` a boost) and `GX.dsKiteH_spec` (`h` fixes `q′`, `h q = γ₀ q`) |
| a de Sitter triangle with time-like sides (N52 § 1) | ✓ `GX.DSTriangle`, a definitional choice (DEC-213): the printed text gives no definition |

## SCOPE (disclosed)

* **(a) Not the double.** No singular HS-structure is built here: the double `Sph2`, its fold and
  its side charts are T-bbs-wbh-double; the links at the vertices T-bbs-wbh-circles; the vertex
  types (black hole at `p`, white hole at `q′`, tachyon at `q`) are predictions of N52 § 1, not
  proved here (the Gram signs `< −1` at `p`, `q′` and `> 1` at `q` are, `GX.dsKite_gram`).
* **(b) No orientation field.** Unlike `GX.HypTriangle.orient`, the orientation of the normals is
  not fixed (no frame at a vertex is built here); for `dsKite`, `vol3 (n 0) (n 1) (n 2) = 7/24` (`GX.dsKite_vol3`).
* **(c) The vertices are data**, as in `GX.HypTriangle`; the field `timelike` is stated for every
  ordered pair `i ≠ j` (the symmetric form), and the condition `0 < x` makes `T` lie in the affine
  chart `{x > 0}` that replaces the Klein disc.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypTriangle` (`minkRefl`, `minkRefl_mul_mem_lorentz`),
`GX.BBS.HSCausal` (`DSLe`, `dsHat`, `GammaP`, `HS.boost`), `GX.BBS.HSIsotropicFoliation`
(`isoBasePt`) (DEC-33).
-/

noncomputable section

open Set Real

namespace GX

local notation "𝕄" => Causal.Minkowski 2

section DSTri

open Causal.Flat

/-- A de Sitter triangle with time-like sides. -/
structure DSTriangle where
  /-- The inward unit normals of the sides (the side `k` is opposite the vertex `v k`). -/
  n : Fin 3 → 𝕄
  /-- The vertices, on the hyperboloid `{Q = 1}`. -/
  v : Fin 3 → 𝕄
  unit : ∀ k, Causal.Flat.minkQ (n k) = 1
  v_unit : ∀ i, Causal.Flat.minkQ (v i) = 1
  v_x_pos : ∀ i, 0 < (v i).2 0
  v_orth₁ : ∀ i, minkB (n (i + 1)) (v i) = 0
  v_orth₂ : ∀ i, minkB (n (i + 2)) (v i) = 0
  v_inside : ∀ i, 0 < minkB (n i) (v i)
  timelike : ∀ i j, i ≠ j → 1 < minkB (v i) (v j)

namespace DSTriangle

variable (t : DSTriangle)

/-- The closed cone. -/
def T : Set 𝕄 := {z | ∀ k, 0 ≤ minkB (t.n k) z}

/-- The reflection in the side `k`. -/
def σ (k : Fin 3) : 𝕄 ≃ₗ[ℝ] 𝕄 := minkRefl (t.n k) (t.unit k)

/-- The vertex holonomy. -/
def g (i : Fin 3) : Causal.Flat.lorentz 2 :=
  ⟨t.σ (i + 1) * t.σ (i + 2), minkRefl_mul_mem_lorentz _ _⟩

theorem n_v (i j : Fin 3) (h : j ≠ i) : minkB (t.n j) (t.v i) = 0 := by
  have h1 := t.v_orth₁ i
  have h2 := t.v_orth₂ i
  fin_cases i <;> fin_cases j <;> simp_all

theorem v_ne_zero (i : Fin 3) : t.v i ≠ 0 := fun h => by
  have := t.v_unit i
  rw [h, Causal.Flat.minkQ_eq_minkB] at this
  simp [Causal.Flat.minkB] at this

/-- `μ_i(z) = ⟨n_i, z⟩ / ⟨n_i, v_i⟩`. -/
def μ (z : 𝕄) (i : Fin 3) : ℝ := minkB (t.n i) z / minkB (t.n i) (t.v i)

/-- The linear map `z ↦ (⟨n_j, z⟩)_j`. -/
def nCoord : 𝕄 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun z j := minkB (t.n j) z
  map_add' a b := funext fun j => minkB_add_right _ _ _
  map_smul' c a := funext fun j => by simp [minkB_smul_right]

theorem nCoord_surjective : Function.Surjective t.nCoord := by
  intro f
  refine ⟨∑ i, (f i / minkB (t.n i) (t.v i)) • t.v i, funext fun j => ?_⟩
  simp only [nCoord, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, minkB_add_right,
    minkB_smul_right]
  have hc : ∀ j, minkB (t.n j) (t.v j) ≠ 0 := fun j => (t.v_inside j).ne'
  fin_cases j <;>
    simp [t.n_v 1 0 (by decide), t.n_v 2 0 (by decide), t.n_v 0 1 (by decide),
      t.n_v 2 1 (by decide), t.n_v 0 2 (by decide), t.n_v 1 2 (by decide), hc]

theorem nCoord_injective : Function.Injective t.nCoord := by
  have h : Module.finrank ℝ 𝕄 = Module.finrank ℝ (Fin 3 → ℝ) := by
    simp [Module.finrank_prod, finrank_euclideanSpace]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 t.nCoord_surjective

theorem eq_zero_of_minkB_n {y : 𝕄} (hy : ∀ j, minkB (t.n j) y = 0) : y = 0 :=
  t.nCoord_injective (by rw [map_zero]; exact funext hy)

theorem eq_sum (z : 𝕄) : z = ∑ i, t.μ z i • t.v i := by
  rw [← sub_eq_zero]
  refine t.eq_zero_of_minkB_n fun j => ?_
  have hμ : ∀ j, t.μ z j * minkB (t.n j) (t.v j) = minkB (t.n j) z := fun j =>
    div_mul_cancel₀ _ (t.v_inside j).ne'
  simp only [Fin.sum_univ_three, minkB_sub_right, minkB_add_right, minkB_smul_right]
  have e0 := hμ 0
  have e1 := hμ 1
  have e2 := hμ 2
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, t.n_v 1 0 (by decide),
      t.n_v 2 0 (by decide), t.n_v 0 1 (by decide), t.n_v 2 1 (by decide),
      t.n_v 0 2 (by decide), t.n_v 1 2 (by decide)] <;> linarith

theorem μ_nonneg {z : 𝕄} (hz : z ∈ t.T) (i : Fin 3) : 0 ≤ t.μ z i :=
  div_nonneg (hz i) (t.v_inside i).le

/-- **The Gram bound**: on the cone `T`, `(μ₀ + μ₁ + μ₂)² ≤ Q z`. -/
theorem sq_sum_μ_le {z : 𝕄} (hz : z ∈ t.T) :
    (∑ i, t.μ z i) ^ 2 ≤ Causal.Flat.minkQ z := by
  have hQ : Causal.Flat.minkQ z = minkB (∑ i, t.μ z i • t.v i) (∑ i, t.μ z i • t.v i) := by
    rw [Causal.Flat.minkQ_eq_minkB, ← t.eq_sum z]
  have h0 := t.μ_nonneg hz 0
  have h1 := t.μ_nonneg hz 1
  have h2 := t.μ_nonneg hz 2
  have b01 := t.timelike 0 1 (by decide)
  have b02 := t.timelike 0 2 (by decide)
  have b12 := t.timelike 1 2 (by decide)
  have u : ∀ i, minkB (t.v i) (t.v i) = 1 := fun i => by
    rw [← Causal.Flat.minkQ_eq_minkB, t.v_unit]
  rw [hQ]
  simp only [Fin.sum_univ_three, minkB_add_left, minkB_add_right, minkB_smul_left,
    minkB_smul_right, u, minkB_comm (t.v 1) (t.v 0), minkB_comm (t.v 2) (t.v 0),
    minkB_comm (t.v 2) (t.v 1)]
  nlinarith [mul_nonneg h0 h1, mul_nonneg h0 h2, mul_nonneg h1 h2]

/-- **`T ∖ {0} ⊂ dS²`**: every non-zero `z ∈ T` has `0 < Q z`. -/
theorem minkQ_pos_of_mem_T {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) :
    0 < Causal.Flat.minkQ z := by
  refine lt_of_lt_of_le ?_ (t.sq_sum_μ_le hz)
  have hs : 0 < ∑ i, t.μ z i := by
    rcases (Finset.sum_nonneg fun i _ => t.μ_nonneg hz i).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => t.μ_nonneg hz i).1 h.symm
      exact h0 (by rw [t.eq_sum z]; simp [hz0])
  positivity

/-- **`T ∖ {0}` lies in `{x > 0}`.** -/
theorem x_pos_of_mem_T {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) : 0 < z.2 0 := by
  have hs : ∃ i, 0 < t.μ z i := by
    by_contra hc
    push Not at hc
    exact h0 (by rw [t.eq_sum z]; simp [fun i => le_antisymm (hc i) (t.μ_nonneg hz i)])
  obtain ⟨i, hi⟩ := hs
  have e := congrArg (fun w : 𝕄 => w.2 0) (t.eq_sum z)
  simp only [Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] at e
  rw [e]
  have x0 := t.v_x_pos 0
  have x1 := t.v_x_pos 1
  have x2 := t.v_x_pos 2
  have m0 := t.μ_nonneg hz 0
  have m1 := t.μ_nonneg hz 1
  have m2 := t.μ_nonneg hz 2
  fin_cases i <;> simp at hi <;> nlinarith [mul_nonneg m0 x0.le, mul_nonneg m1 x1.le,
    mul_nonneg m2 x2.le, mul_pos hi x0, mul_pos hi x1, mul_pos hi x2]

/-- **The sides are time-like**: `Q (v_i − v_j) < 0` for `i ≠ j`. -/
theorem minkQ_v_sub_v_neg {i j : Fin 3} (h : i ≠ j) :
    Causal.Flat.minkQ (t.v i - t.v j) < 0 := by
  have hb := t.timelike i j h
  have hc : minkB (t.v j) (t.v i) = minkB (t.v i) (t.v j) := minkB_comm _ _
  rw [Causal.Flat.minkQ_eq_minkB, minkB_sub_left, minkB_sub_right, minkB_sub_right,
    ← Causal.Flat.minkQ_eq_minkB, ← Causal.Flat.minkQ_eq_minkB, t.v_unit, t.v_unit, hc]
  linarith

theorem σ_apply (k : Fin 3) (x : 𝕄) : t.σ k x = x - (2 * minkB (t.n k) x) • t.n k := rfl

/-- `σ_k` fixes the vertices of the side `k`. -/
theorem σ_v {k i : Fin 3} (h : k ≠ i) : t.σ k (t.v i) = t.v i :=
  minkRefl_of_minkB_eq_zero _ (t.n_v i k h)

/-- **`σ_k` fixes the span of the side `k`.** -/
theorem σ_side (k : Fin 3) (a b : ℝ) :
    t.σ k (a • t.v (k + 1) + b • t.v (k + 2)) = a • t.v (k + 1) + b • t.v (k + 2) := by
  have h1 : k ≠ k + 1 := by fin_cases k <;> decide
  have h2 : k ≠ k + 2 := by fin_cases k <;> decide
  rw [map_add, map_smul, map_smul, t.σ_v h1, t.σ_v h2]

theorem σ_n (k : Fin 3) : t.σ k (t.n k) = -t.n k := minkRefl_self _

theorem σ_σ (k : Fin 3) (x : 𝕄) : t.σ k (t.σ k x) = x := minkRefl_minkRefl _ _ _

theorem minkB_σ (k : Fin 3) (x y : 𝕄) : minkB (t.σ k x) (t.σ k y) = minkB x y :=
  minkB_minkRefl _ _ _

theorem g_apply (i : Fin 3) (x : 𝕄) :
    (t.g i : 𝕄 ≃ₗ[ℝ] 𝕄) x = t.σ (i + 1) (t.σ (i + 2) x) := rfl

/-- **The vertex holonomy `g_i = σ_{i+1} σ_{i+2}` fixes `v_i`.** -/
theorem g_v (i : Fin 3) : (t.g i : 𝕄 ≃ₗ[ℝ] 𝕄) (t.v i) = t.v i := by
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  rw [g_apply, t.σ_v h2, t.σ_v h1]

/-- The ray of the vertex `v_i`, a point of `HS²`. -/
def vRay (i : Fin 3) : HS 2 :=
  ⟨‖t.v i‖⁻¹ • t.v i, mem_sphere_zero_iff_norm.2 (norm_inv_smul_self (t.v_ne_zero i))⟩

theorem coe_vRay (i : Fin 3) : (t.vRay i : 𝕄) = ‖t.v i‖⁻¹ • t.v i := rfl

theorem vRay_mem_deSitter (i : Fin 3) : t.vRay i ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ (t.vRay i : 𝕄)
  rw [coe_vRay, Causal.Flat.minkQ_smul, t.v_unit, mul_one]
  have := norm_pos_iff.2 (t.v_ne_zero i)
  positivity

/-- **The point of the hyperboloid on the ray of `v_i` is `v_i`.** -/
theorem dsHat_vRay (i : Fin 3) : dsHat (t.vRay i) = t.v i := by
  have hn := norm_pos_iff.2 (t.v_ne_zero i)
  rw [dsHat, coe_vRay, Causal.Flat.minkQ_smul, t.v_unit, mul_one,
    Real.sqrt_sq (inv_pos.2 hn).le, inv_inv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

/-- **`g_i ∈ Γ_{v_i}`**, the stabiliser of the ray of `v_i`. -/
theorem g_mem_gammaP (i : Fin 3) : t.g i ∈ GammaP (t.vRay i) := by
  show (t.g i : 𝕄 ≃ₗ[ℝ] 𝕄) (t.vRay i : 𝕄) = t.vRay i
  rw [coe_vRay, map_smul, t.g_v]

/-- `g_i` as an element of `Γ_{v_i}`. -/
def gP (i : Fin 3) : GammaP (t.vRay i) := ⟨t.g i, t.g_mem_gammaP i⟩

/-- **`g_i ≠ 1`**: otherwise `n_{i+2}` would be a multiple of `n_{i+1}`, which vanishes at
`v_{i+2}`. -/
theorem g_ne_one (i : Fin 3) : t.g i ≠ 1 := by
  intro h
  have e : (t.g i : 𝕄 ≃ₗ[ℝ] 𝕄) (t.n (i + 2)) = t.n (i + 2) := by rw [h]; rfl
  rw [g_apply, σ_n, map_neg, σ_apply] at e
  have e' : t.n (i + 2) = minkB (t.n (i + 1)) (t.n (i + 2)) • t.n (i + 1) := by
    linear_combination (norm := module) (-(1 / 2 : ℝ)) • e
  have hv := t.v_inside (i + 2)
  have h0 : minkB (t.n (i + 1)) (t.v (i + 2)) = 0 :=
    t.n_v _ _ (by fin_cases i <;> decide)
  rw [e', minkB_smul_left, h0, mul_zero] at hv
  exact lt_irrefl _ hv

end DSTriangle

namespace DSTriangle

variable (t : DSTriangle)

/-- Distinct vertices have distinct rays. -/
theorem v_eq_of_vRay_eq {i j : Fin 3} (h : t.vRay i = t.vRay j) : t.v i = t.v j := by
  rw [← t.dsHat_vRay i, ← t.dsHat_vRay j, h]

/-- **The causal order of two vertices is read on the hyperboloid**: `v_j − v_i` future causal
gives `DSLe` of their rays. -/
theorem dsLe_vRay_iff (i j : Fin 3) :
    DSLe (t.vRay i) (t.vRay j) ↔ Causal.Flat.IsFutureCausal (t.v j - t.v i) := by
  unfold DSLe
  rw [t.dsHat_vRay, t.dsHat_vRay]
  exact ⟨fun h => h.2.2, fun h => ⟨t.vRay_mem_deSitter i, t.vRay_mem_deSitter j, h⟩⟩

end DSTriangle

/-! ## 6. The instance `dsKite` (N52 § 1) -/

/-- The vertices of the kite triangle: `p = (0, 1, 0)`, `q = (−25/32, 5/4, 7/32)`,
`q′ = (−4/3, 5/3, 0)`. -/
def dsKiteV : Fin 3 → 𝕄 :=
  ![mink3 0 1 0, mink3 (-25 / 32) (5 / 4) (7 / 32), mink3 (-4 / 3) (5 / 3) 0]

/-- The inward unit normals of the kite triangle (the side `k` opposite the vertex `k`). -/
def dsKiteN : Fin 3 → 𝕄 :=
  ![mink3 (-5 / 4) 1 (-5 / 4), mink3 0 0 1, mink3 (7 / 24) 0 (-25 / 24)]

@[simp] theorem dsKiteV_zero : dsKiteV 0 = mink3 0 1 0 := rfl

@[simp] theorem dsKiteV_one : dsKiteV 1 = mink3 (-25 / 32) (5 / 4) (7 / 32) := rfl

@[simp] theorem dsKiteV_two : dsKiteV 2 = mink3 (-4 / 3) (5 / 3) 0 := rfl

@[simp] theorem dsKiteN_zero : dsKiteN 0 = mink3 (-5 / 4) 1 (-5 / 4) := rfl

@[simp] theorem dsKiteN_one : dsKiteN 1 = mink3 0 0 1 := rfl

@[simp] theorem dsKiteN_two : dsKiteN 2 = mink3 (7 / 24) 0 (-25 / 24) := rfl

/-- **The kite triangle** `(p, q, q′)` of N52 § 1: every field is checked by `norm_num` on the
rational data. -/
def dsKite : DSTriangle where
  n := dsKiteN
  v := dsKiteV
  unit
    | 0 | 1 | 2 => by norm_num [minkQ_coords]
  v_unit
    | 0 | 1 | 2 => by norm_num [minkQ_coords]
  v_x_pos
    | 0 | 1 | 2 => by norm_num
  v_orth₁
    | 0 => show minkB (dsKiteN 1) (dsKiteV 0) = 0 by norm_num [minkB_coords]
    | 1 => show minkB (dsKiteN 2) (dsKiteV 1) = 0 by norm_num [minkB_coords]
    | 2 => show minkB (dsKiteN 0) (dsKiteV 2) = 0 by norm_num [minkB_coords]
  v_orth₂
    | 0 => show minkB (dsKiteN 2) (dsKiteV 0) = 0 by norm_num [minkB_coords]
    | 1 => show minkB (dsKiteN 0) (dsKiteV 1) = 0 by norm_num [minkB_coords]
    | 2 => show minkB (dsKiteN 1) (dsKiteV 2) = 0 by norm_num [minkB_coords]
  v_inside
    | 0 | 1 | 2 => by norm_num [minkB_coords]
  timelike
    | 0, 0, h | 1, 1, h | 2, 2, h => absurd rfl h
    | 0, 1, _ | 0, 2, _ | 1, 0, _ | 1, 2, _ | 2, 0, _ | 2, 1, _ => by norm_num [minkB_coords]

@[simp] theorem dsKite_n : dsKite.n = dsKiteN := rfl

@[simp] theorem dsKite_v : dsKite.v = dsKiteV := rfl

/-- The inner products `⟨n_i, v_i⟩` (N52 § 1): `1`, `7/32`, `7/18`. -/
theorem dsKite_minkB_n_v :
    minkB (dsKite.n 0) (dsKite.v 0) = 1 ∧ minkB (dsKite.n 1) (dsKite.v 1) = 7 / 32 ∧
      minkB (dsKite.n 2) (dsKite.v 2) = 7 / 18 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [minkB_coords]

/-- **The Gram entries at the vertices** (N52 § 1): `⟨n₁, n₂⟩ = −25/24` at `p`,
`⟨n₂, n₀⟩ = 5/3` at `q`, `⟨n₀, n₁⟩ = −5/4` at `q′`. -/
theorem dsKite_gram :
    minkB (dsKite.n 1) (dsKite.n 2) = -25 / 24 ∧ minkB (dsKite.n 2) (dsKite.n 0) = 5 / 3 ∧
      minkB (dsKite.n 0) (dsKite.n 1) = -5 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [minkB_coords]

/-- The orientation of the normals of `dsKite` (SCOPE (b)): `vol3 (n 0) (n 1) (n 2) = 7/24`. -/
theorem dsKite_vol3 : vol3 (dsKite.n 0) (dsKite.n 1) (dsKite.n 2) = 7 / 24 := by
  rw [vol3_eq]; norm_num

/-- **The sides** (N52 § 1): `⟨p, q⟩ = 5/4`, `⟨q, q′⟩ = 25/24`, `⟨p, q′⟩ = 5/3`. -/
theorem dsKite_minkB_v_v :
    minkB (dsKite.v 0) (dsKite.v 1) = 5 / 4 ∧ minkB (dsKite.v 1) (dsKite.v 2) = 25 / 24 ∧
      minkB (dsKite.v 0) (dsKite.v 2) = 5 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [minkB_coords]

/-- **The proper times of the sides** are `log 2`, `log (4/3)`, `log 3`: `⟨v_i, v_j⟩` is their
hyperbolic cosine. -/
theorem dsKite_minkB_v_v_cosh :
    minkB (dsKite.v 0) (dsKite.v 1) = Real.cosh (Real.log 2) ∧
      minkB (dsKite.v 1) (dsKite.v 2) = Real.cosh (Real.log (4 / 3)) ∧
      minkB (dsKite.v 0) (dsKite.v 2) = Real.cosh (Real.log 3) := by
  obtain ⟨h1, h2, h3⟩ := dsKite_minkB_v_v
  rw [h1, h2, h3, Real.cosh_log (by norm_num), Real.cosh_log (by norm_num),
    Real.cosh_log (by norm_num)]
  norm_num

/-- The `t`-coordinates of `p − q`, `q − q′`, `p − q′` (N52 § 1): `25/32`, `53/96`, `4/3`. -/
theorem dsKite_t_sub :
    (dsKite.v 0 - dsKite.v 1).1 = 25 / 32 ∧ (dsKite.v 1 - dsKite.v 2).1 = 53 / 96 ∧
      (dsKite.v 0 - dsKite.v 2).1 = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- **The strict causal order `q′ ≺ q ≺ p`**: the differences on the hyperboloid are future
time-like, so `DSLe` holds and the rays are distinct. -/
theorem dsKite_isFutureTimelike :
    Causal.Flat.IsFutureTimelike (dsKite.v 0 - dsKite.v 1) ∧
      Causal.Flat.IsFutureTimelike (dsKite.v 1 - dsKite.v 2) ∧
      Causal.Flat.IsFutureTimelike (dsKite.v 0 - dsKite.v 2) := by
  obtain ⟨h1, h2, h3⟩ := dsKite_t_sub
  refine ⟨⟨by rw [h1]; norm_num, dsKite.minkQ_v_sub_v_neg (by decide)⟩,
    ⟨by rw [h2]; norm_num, dsKite.minkQ_v_sub_v_neg (by decide)⟩,
    ⟨by rw [h3]; norm_num, dsKite.minkQ_v_sub_v_neg (by decide)⟩⟩

/-- **`q′ ≺ q ≺ p` in `dS²`** (`GX.DSLe` of the rays, with the rays distinct). -/
theorem dsKite_dsLe :
    DSLe (dsKite.vRay 2) (dsKite.vRay 1) ∧ DSLe (dsKite.vRay 1) (dsKite.vRay 0) ∧
      DSLe (dsKite.vRay 2) (dsKite.vRay 0) ∧ dsKite.vRay 2 ≠ dsKite.vRay 1 ∧
      dsKite.vRay 1 ≠ dsKite.vRay 0 ∧ dsKite.vRay 2 ≠ dsKite.vRay 0 := by
  obtain ⟨h01, h12, h02⟩ := dsKite_isFutureTimelike
  have ne : ∀ i j : Fin 3, (dsKite.v i).1 ≠ (dsKite.v j).1 → dsKite.vRay i ≠ dsKite.vRay j :=
    fun i j h e => h (by rw [dsKite.v_eq_of_vRay_eq e])
  refine ⟨(dsKite.dsLe_vRay_iff 2 1).2 ⟨h12.1.le, h12.2.le⟩,
    (dsKite.dsLe_vRay_iff 1 0).2 ⟨h01.1.le, h01.2.le⟩,
    (dsKite.dsLe_vRay_iff 2 0).2 ⟨h02.1.le, h02.2.le⟩,
    ne 2 1 (by norm_num), ne 1 0 (by norm_num), ne 2 0 (by norm_num)⟩

/-- **The ray of `p` is `SingularHSStructure.isoBasePt`.** -/
theorem dsKite_vRay_zero : dsKite.vRay 0 = SingularHSStructure.isoBasePt := by
  have h : ‖(mink3 0 1 0 : 𝕄)‖ = 1 := norm_raySphere SingularHSStructure.isoBasePt
  apply Subtype.ext
  rw [DSTriangle.coe_vRay]
  simp only [dsKite_v, dsKiteV_zero, h, inv_one, one_smul]
  rfl

/-- **`γ₀ = g₀ = σ₁ σ₂` is the boost `HS.boost 1 (log (16/9))`** (N52 § 1). -/
theorem dsKite_g_zero : dsKite.g 0 = HS.boost (d := 2) 1 (Real.log (16 / 9)) := by
  have hc : Real.cosh (Real.log (16 / 9)) = 337 / 288 := by
    rw [Real.cosh_log (by norm_num)]; norm_num
  have hs : Real.sinh (Real.log (16 / 9)) = 175 / 288 := by
    rw [Real.sinh_log (by norm_num)]; norm_num
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  rw [DSTriangle.g_apply, HS.boost_apply, hc, hs]
  apply mink3_ext <;>
    simp [DSTriangle.σ_apply, minkB_coords] <;> ring

/-- **`σ₁ q = γ₀ q = (−25/32, 5/4, −7/32)`** (N52 § 1). -/
theorem dsKite_σ_one_v_one :
    dsKite.σ 1 (dsKite.v 1) = (dsKite.g 0 : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.v 1) ∧
      dsKite.σ 1 (dsKite.v 1) = mink3 (-25 / 32) (5 / 4) (-7 / 32) := by
  have h2 : dsKite.σ 2 (dsKite.v 1) = dsKite.v 1 := dsKite.σ_v (by decide)
  refine ⟨by rw [DSTriangle.g_apply]; exact congrArg (dsKite.σ 1) h2.symm, ?_⟩
  apply mink3_ext <;> norm_num [DSTriangle.σ_apply, minkB_coords]

/-- **The second side pairing** `h = σ₁ σ₀ ∈ SO₀(1,2)`. -/
def dsKiteH : Causal.Flat.lorentz 2 :=
  ⟨dsKite.σ 1 * dsKite.σ 0, minkRefl_mul_mem_lorentz _ _⟩

/-- **The kite reading** (N52 § 1): `h = σ₁ σ₀` fixes `q′` (so `h ∈ Γ_{q′}`) and maps `q` to
`γ₀ q`. -/
theorem dsKiteH_spec :
    (dsKiteH : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.v 2) = dsKite.v 2 ∧ dsKiteH ∈ GammaP (dsKite.vRay 2) ∧
      (dsKiteH : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.v 1) = (dsKite.g 0 : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.v 1) := by
  have hv2 : (dsKiteH : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.v 2) = dsKite.v 2 := by
    show dsKite.σ 1 (dsKite.σ 0 (dsKite.v 2)) = dsKite.v 2
    rw [dsKite.σ_v (by decide), dsKite.σ_v (by decide)]
  refine ⟨hv2, ?_, ?_⟩
  · show (dsKiteH : 𝕄 ≃ₗ[ℝ] 𝕄) (dsKite.vRay 2 : 𝕄) = dsKite.vRay 2
    rw [DSTriangle.coe_vRay, map_smul, hv2]
  · show dsKite.σ 1 (dsKite.σ 0 (dsKite.v 1)) = _
    rw [dsKite.σ_v (by decide), (dsKite_σ_one_v_one).1]

end DSTri

end GX
