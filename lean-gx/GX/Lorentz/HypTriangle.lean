import GX.Lorentz.HypConeSurface
import GX.BBS.PhotonCircles
import GX.BTZ.Holonomy
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# BBS § 7.1, the first piece of the double of a hyperbolic triangle: the triangle from its angles, its reflections, the rotations at its vertices, its Klein picture, and the morphism `SO₀(1,2) →* G_n` that carries them into the isometries of `S_n`

Target `T-bbs-hyp-triangle` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N49 § 1; DEC-213, DEC-214). **No label is marked here.** This is research
toward `bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2231–2233): the double itself (a
`GX.HypConeStructure` on a sphere with three cone points) is the next target,
T-bbs-hyp-triangle-double. **0 `sorry`**, standard axioms only.

> It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take
> for example the double of a hyperbolic triangle. (`colI_v1.tex` l.2232–2233)

## Main declarations

* **(1) The isometries of `S_n` from `SO₀(1,2)`.** The swap `GX.kSwap d : (x₀, (t, y)) ↦ (t, (x₀, y))`
  reverses the AdS time (`GX.kTime_kSwap`) and keeps `F₋₁`, its polar form and the metric; so
  `GX.kSwapConj A = τ ∘ kLin A ∘ τ` lies in `G₋₁` (`GX.kSwapConj_mem_kGroup`, any `d`), fixes
  `n = adsNormalVec`, and **`GX.hypGnOfLorentz : SO₀(1,2) →* G_n`** (injective,
  `GX.hypGnOfLorentz_injective`). Its value at `minkSpaceRot (exp c)` is `snRot c`
  (`GX.hypGnOfLorentz_minkSpaceRot`); it keeps the upper sheet (`GX.hypGnOfLorentz_smul_mem_hypUpper`);
  it is `A` on `ℍ²` through `GX.snEmb`, `GX.hypSnPt` (`GX.hypGnOfLorentz_smul_hypSnPt`).
* **(2) Reflections.** `GX.minkRefl n hn : v ↦ v − 2⟨n, v⟩ n` for `minkQ n = 1`: an involution
  keeping `minkB` (`GX.minkB_minkRefl`) and the future cone (`GX.isFutureCausal_minkRefl`, through
  the fixed future time-like `GX.reflAxis n ∈ n^⊥`), of determinant `−1` (`GX.det_minkRefl`); a
  product of two lies in `SO₀(1,2)` (`GX.minkRefl_mul_mem_lorentz`). Orthonormal frames give
  elements of `SO₀(1,2)` (`GX.IsOrthoFrame2.toLin`, `GX.IsOrthoFrame2.toLin_mem_lorentz`).
* **(3) The triangle** `GX.HypTriangle` (angles `α`, inward unit normals `n`, vertices `v`), its
  set `GX.HypTriangle.T ⊆ ℍ²₊`, **compact** (`GX.HypTriangle.isCompact_T`), spanned as a cone by the
  vertices (`GX.HypTriangle.eq_sum`); the reflections `GX.HypTriangle.σ k` fixing the sides; the
  frames `GX.HypTriangle.R i ∈ SO₀(1,2)` with `R i e_t = v i` (`GX.HypTriangle.R_mem`,
  `GX.HypTriangle.R_et`); **`R_i⁻¹ σ_{i+2} R_i = ρ`** (`GX.HypTriangle.R_σ_add_two`) and
  **`σ_{i+1} σ_{i+2} = R_i rot(2α_i) R_i⁻¹`** (`GX.HypTriangle.σ_σ_R`, `GX.HypTriangle.σ_mul_σ`), in
  `G_n` as `R_i snRot(2α_i) R_i⁻¹` (`GX.HypTriangle.hypGnOfLorentz_σ_mul_σ`).
* **The Klein picture** `GX.HypTriangle.K = {k ∈ ℂ : ⟨n_i, (1, k)⟩ ≥ 0}`: convex, compact, inside the
  open unit disc (`GX.HypTriangle.K_subset_ball`), with nonempty interior
  (`GX.HypTriangle.interior_K_nonempty`); `T = hypPt '' K` (`GX.HypTriangle.T_eq_image`); the
  homeomorphism `GX.HypTriangle.eK` onto the closed disc (`GX.HypTriangle.eK_image_K`).
* **Existence and necessity.** **`GX.exists_hypTriangle_iff`**: a hyperbolic triangle with angles
  `α` exists iff `α_i > 0` and `α_0 + α_1 + α_2 < π` (`GX.exists_hypTriangle`; the necessity
  `GX.HypTriangle.angle_sum_lt_pi`, Gauss–Bonnet-free: `GX.HypTriangle.sin_mul_sin_lt`, the Gram
  determinant of the normals and the signs of the vertices). Instances:
  `GX.exists_hypTriangle_pi_div_four` (`π/4, π/4, π/4`), `GX.exists_hypTriangle_two_three_seven`
  (`π/2, π/3, π/7`); `GX.hypTriangle_angles_of_pi_le` (none with sum `≥ π`).

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « a hyperbolic triangle » (l.2233) | ✓ `GX.HypTriangle`: normals with Gram `−cos α`, vertices future unit time-like on the inner sides, `α_i ∈ ]0, π[`; definitional choice (DEC-213), the printed text gives no definition |
| its angles | ✓ any `α_i > 0` with sum `< π`, and only those (`GX.exists_hypTriangle_iff`) |
| the isometries of `S_n` the double needs (N49 § 1) | ✓ `hypGnOfLorentz` of products of two reflections |

## SCOPE (disclosed)

* **(a) Not the double.** No `HypConeStructure` is built here; the double, its fold and its cone
  charts are T-bbs-hyp-triangle-double. The row `bbsrem:easy_construct_singular_hyperbolic` is not
  marked (its second sentence, the white hole–black hole interaction, has no route yet).
* **(b) The orientation field** `orient : vol3 (n 0) (n 1) (n 2) < 0` fixes the orientation of the
  normals, so that the frames `(v_i, m_i, n_{i+2})` are positive and `R_i` has determinant `1`; the
  mirror triangle satisfies every other field (a definitional choice, as `det_pos` in
  `GX.SphTriangle`).
* **(c) The vertices are data**, constrained by the fields (they are then determined by the
  normals); the angle sum `< π` is a theorem, not a field.
* **(d) Interior of `T`.** `T` lies in the surface `ℍ²₊`, so its interior is read in the Klein chart
  (`interior_K_nonempty`, `T_eq_image`), not in `ℝ^{1,2}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.HypConeSurface`, `GX.BBS.PhotonCircles`
(`mink3`, `vol3`, `det_eq_vol3`), `GX.BTZ.Holonomy` (`IsOrthoFrame2`) (DEC-33).
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-! ## 1. The swap `τ` and the morphism `SO₀(1,2) →* G_n` -/

section Swap

variable {d : ℕ}

/-- **The swap** `τ : (x₀, (t, y)) ↦ (t, (x₀, y))` of `ℝ × ℝ^{1,d}`. -/
def kSwap (d : ℕ) : KAmb d ≃ₗ[ℝ] KAmb d where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem kSwap_apply (p : KAmb d) : kSwap d p = (p.2.1, (p.1, p.2.2)) := rfl

theorem kForm_kSwap (p : KAmb d) : kForm (-1) (kSwap d p) = kForm (-1) p := by
  simp only [kSwap_apply, kForm, Causal.Flat.minkQ]; ring

theorem kPolar_kSwap (p q : KAmb d) :
    kPolar (-1) (kSwap d p) (kSwap d q) = kPolar (-1) p q := by
  simp only [kSwap_apply, kPolar, Causal.Flat.minkB]; ring

theorem kMetric_kSwap (v : KAmb d) : kMetric (-1) (kSwap d v) = kMetric (-1) v := by
  simp only [kSwap_apply, kMetric, Causal.Flat.minkQ]; ring

/-- `τ` reverses the time function of `AdS`. -/
theorem kTime_kSwap (p v : KAmb d) : kTime (-1) (kSwap d p) (kSwap d v) = -kTime (-1) p v := by
  have h : (-1 : ℝ) ≤ 0 := by norm_num
  simp only [kSwap_apply, kTime, if_pos h]; ring

/-- `τ A τ`: `A ∈ SO₀(1,d)` acting on the `(x₀, y)`-coordinates, `t` fixed. -/
def kSwapConj (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : KAmb d ≃ₗ[ℝ] KAmb d :=
  (kSwap d).trans ((kLin A).trans (kSwap d))

theorem kSwapConj_apply (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (p : KAmb d) :
    kSwapConj A p = ((A (p.1, p.2.2)).1, (p.2.1, (A (p.1, p.2.2)).2)) := rfl

theorem kSwapConj_eq (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (p : KAmb d) :
    kSwapConj A p = kSwap d (kLin A (kSwap d p)) := rfl

/-- **`τ A τ ∈ G₋₁`** for `A ∈ SO₀(1,d)`: `F₋₁` and the metric are symmetric in `x₀ ↔ t`, the
determinant is that of `A`, and `τ` exchanges the future and the past. -/
theorem kSwapConj_mem_kGroup {A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d}
    (hA : A ∈ Causal.Flat.lorentz d) : kSwapConj A ∈ kGroup (-1) d := by
  have hL := kLin_mem_kGroup (-1) hA
  have hF : ∀ p, kForm (-1) (kSwapConj A p) = kForm (-1) p := fun p => by
    rw [kSwapConj_eq, kForm_kSwap, hL.1, kForm_kSwap]
  have hM : ∀ v, kMetric (-1) (kSwapConj A v) = kMetric (-1) v := fun v => by
    rw [kSwapConj_eq, kMetric_kSwap, ← kMetric_kSwap (d := d) v]
    simp [kMetric, Causal.Flat.lorentz.minkQ_apply hA]
  refine ⟨hF, fun p _ v _ => hM v, ?_, fun p hp v hv hf => ?_⟩
  · have e : (kSwapConj A : KAmb d →ₗ[ℝ] KAmb d) =
        ((kSwap d : KAmb d ≃ₗ[ℝ] KAmb d) : KAmb d →ₗ[ℝ] KAmb d) ∘ₗ
          (kLin A : KAmb d →ₗ[ℝ] KAmb d) ∘ₗ ((kSwap d).symm : KAmb d →ₗ[ℝ] KAmb d) :=
      LinearMap.ext fun _ => rfl
    rw [e, LinearMap.det_conj, det_kLin]
    exact Causal.Flat.lorentz.det_eq_one hA
  · have hp' : kSwap d p ∈ kModel (-1) d := by
      show kForm (-1) (kSwap d p) = 1; rw [kForm_kSwap]; exact hp
    have hv' : kPolar (-1) (kSwap d p) (-kSwap d v) = 0 := by
      rw [kPolar_neg_right, kPolar_kSwap, hv, neg_zero]
    have hf' : IsKFuture (-1) (kSwap d p) (-kSwap d v) :=
      ⟨by rw [kMetric_neg, kMetric_kSwap]; exact hf.1,
        by rw [kTime_neg, kTime_kSwap, neg_neg]; exact hf.2⟩
    have h := (hL.2.2.2 _ hp' _ hv' hf').2
    refine ⟨by rw [hM]; exact hf.1, ?_⟩
    rw [kSwapConj_eq, kSwapConj_eq, kTime_kSwap]
    rw [map_neg, kTime_neg] at h
    linarith

end Swap

section Gn

/-- The vector `(x₀, 0, y)` of `ℝ × ℝ^{1,2}` over `z = (x₀, y) ∈ ℝ^{1,2}`: the hyperboloid model
`ℍ² ⊂ ℝ^{1,2}` carried into `n^⊥` (`τ (0, z)`). -/
def snEmb (z : Causal.Minkowski 2) : KAmb 2 := (z.1, ((0 : ℝ), z.2))

theorem snEmb_mem_hypSnSet_iff {z : Causal.Minkowski 2} :
    snEmb z ∈ hypSnSet ↔ Causal.Flat.minkQ z = -1 := by
  rw [mem_hypSnSet_iff]
  simp only [snEmb, Causal.Flat.minkQ, true_and]
  constructor <;> intro h <;> linarith

theorem kSwapConj_adsNormalVec (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) :
    kSwapConj A adsNormalVec = adsNormalVec := by
  have h0 : ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) = (0 : Causal.Minkowski 2) := rfl
  simp only [kSwapConj_apply, adsNormalVec, h0, map_zero]
  rfl

/-- **The morphism `SO₀(1,2) →* G_n`**, `A ↦ τ A τ`: `A` acting on `(x₀, y)`, `t` and `n` fixed. -/
def hypGnOfLorentz : Causal.Flat.lorentz 2 →* hypGn where
  toFun A := ⟨kSwapConj (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2),
    kSwapConj_mem_kGroup A.2, kSwapConj_adsNormalVec _⟩
  map_one' := Subtype.ext (LinearEquiv.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (LinearEquiv.ext fun _ => rfl)

theorem hypGnOfLorentz_apply (A : Causal.Flat.lorentz 2) (p : KAmb 2) :
    (hypGnOfLorentz A : KAmb 2 ≃ₗ[ℝ] KAmb 2) p =
      kSwapConj (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) p := rfl

theorem hypGnOfLorentz_injective : Function.Injective hypGnOfLorentz := by
  intro A B h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro z
  have := congrArg (fun g : hypGn => (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb z)) h
  simp only [hypGnOfLorentz_apply, kSwapConj_apply, snEmb] at this
  have e : ∀ w : Causal.Minkowski 2, ((w.1, w.2) : Causal.Minkowski 2) = w := fun _ => rfl
  rw [e] at this
  exact Prod.ext (congrArg (fun q : KAmb 2 => q.1) this) (congrArg (fun q : KAmb 2 => q.2.2) this)

/-- `τ A τ` on `ℍ²`: `τ A τ (snEmb z) = snEmb (A z)`. -/
theorem hypGnOfLorentz_snEmb (A : Causal.Flat.lorentz 2) (z : Causal.Minkowski 2) :
    (hypGnOfLorentz A : KAmb 2 ≃ₗ[ℝ] KAmb 2) (snEmb z) =
      snEmb ((A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z) := rfl

/-- **The rotations `snRot c` are the image of the rotations of the space plane.** -/
theorem hypGnOfLorentz_minkSpaceRot (c : ℝ) :
    hypGnOfLorentz ⟨minkSpaceRot (Circle.exp c), minkSpaceRot_mem_lorentz _⟩ = snRot c :=
  Subtype.ext (LinearEquiv.ext fun _ => rfl)

/-- The point of `S_n` over a point `z` of the hyperboloid `minkQ z = −1`. -/
def hypSnPt (z : Causal.Minkowski 2) (hz : Causal.Flat.minkQ z = -1) : HypSn :=
  ⟨snEmb z, snEmb_mem_hypSnSet_iff.2 hz⟩

theorem hypSnPt_mem_hypUpper {z : Causal.Minkowski 2} (hz : Causal.Flat.minkQ z = -1)
    (h1 : 0 < z.1) : hypSnPt z hz ∈ hypUpper := h1

/-- **`hypGnOfLorentz` is equivariant**: `τ A τ` on `S_n` is `A` on `ℍ²`. -/
theorem hypGnOfLorentz_smul_hypSnPt (A : Causal.Flat.lorentz 2) {z : Causal.Minkowski 2}
    (hz : Causal.Flat.minkQ z = -1) :
    hypGnOfLorentz A • hypSnPt z hz =
      hypSnPt ((A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) z)
        (by rw [Causal.Flat.lorentz.minkQ_apply A.2]; exact hz) :=
  Subtype.ext (by rw [hypGn_smul_coe]; rfl)

/-- **`τ A τ` keeps the upper sheet** `hypUpper`. -/
theorem hypGnOfLorentz_smul_mem_hypUpper (A : Causal.Flat.lorentz 2) {x : HypSn}
    (hx : x ∈ hypUpper) : hypGnOfLorentz A • x ∈ hypUpper := by
  have hxS := (mem_hypSnSet_iff.1 x.2)
  have hft : Causal.Flat.IsFutureTimelike (((x : KAmb 2).1, (x : KAmb 2).2.2) :
      Causal.Minkowski 2) :=
    ⟨hx, by simp only [Causal.Flat.minkQ]; linarith [hxS.2]⟩
  have := Causal.Flat.lorentz.isFutureTimelike_apply A.2 hft
  show 0 < ((hypGnOfLorentz A • x : HypSn) : KAmb 2).1
  rw [hypGn_smul_coe, hypGnOfLorentz_apply, kSwapConj_apply]
  exact this.1

end Gn

/-! ## 2. Reflections of `ℝ^{1,d}` in space-like unit vectors -/

section Refl

open Causal.Flat

variable {d : ℕ}

/-- **The reflection** `σ_n v = v − 2 ⟨n, v⟩ n` in the hyperplane `n^⊥`, `Causal.Flat.minkQ n = 1`. -/
def minkRefl (n : Causal.Minkowski d) (hn : Causal.Flat.minkQ n = 1) :
    Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d where
  toFun v := v - (2 * minkB n v) • n
  invFun v := v - (2 * minkB n v) • n
  map_add' v w := by
    simp only [minkB_add_right]; module
  map_smul' c v := by
    simp only [minkB_smul_right, RingHom.id_apply]; module
  left_inv v := by
    simp only [minkB_sub_right, minkB_smul_right, ← minkQ_eq_minkB, hn]; module
  right_inv v := by
    simp only [minkB_sub_right, minkB_smul_right, ← minkQ_eq_minkB, hn]; module

theorem minkRefl_apply (n : Causal.Minkowski d) (hn : Causal.Flat.minkQ n = 1) (v : Causal.Minkowski d) :
    minkRefl n hn v = v - (2 * minkB n v) • n := rfl

theorem minkRefl_minkRefl (n : Causal.Minkowski d) (hn : Causal.Flat.minkQ n = 1) (v : Causal.Minkowski d) :
    minkRefl n hn (minkRefl n hn v) = v := (minkRefl n hn).symm_apply_apply v

theorem minkRefl_of_minkB_eq_zero {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1)
    {v : Causal.Minkowski d} (hv : minkB n v = 0) : minkRefl n hn v = v := by
  rw [minkRefl_apply, hv]; simp

theorem minkRefl_self {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1) : minkRefl n hn n = -n := by
  rw [minkRefl_apply, ← minkQ_eq_minkB, hn]; module

theorem minkB_minkRefl {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1) (v w : Causal.Minkowski d) :
    minkB (minkRefl n hn v) (minkRefl n hn w) = minkB v w := by
  simp only [minkRefl_apply, minkB_sub_left, minkB_sub_right, minkB_smul_left, minkB_smul_right,
    ← minkQ_eq_minkB, hn, minkB_comm v n]
  ring

theorem minkQ_minkRefl {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1) (v : Causal.Minkowski d) :
    Causal.Flat.minkQ (minkRefl n hn v) = Causal.Flat.minkQ v := by
  rw [minkQ_eq_minkB, minkB_minkRefl, ← minkQ_eq_minkB]

/-- A future time-like vector of `n^⊥`: `u = (‖n_y‖², n_t n_y)`. -/
def reflAxis (n : Causal.Minkowski d) : Causal.Minkowski d := (‖n.2‖ ^ 2, n.1 • n.2)

theorem minkB_reflAxis (n : Causal.Minkowski d) : minkB n (reflAxis n) = 0 := by
  simp only [reflAxis, minkB, inner_smul_right, real_inner_self_eq_norm_sq]; ring

theorem isFutureTimelike_reflAxis {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1) :
    IsFutureTimelike (reflAxis n) := by
  have h1 : ‖n.2‖ ^ 2 = 1 + n.1 ^ 2 := by simp only [Causal.Flat.minkQ] at hn; linarith
  refine ⟨by simp only [reflAxis]; nlinarith [sq_nonneg n.1], ?_⟩
  simp only [Causal.Flat.minkQ, reflAxis, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1]; nlinarith [sq_nonneg n.1]

/-- **A reflection in a space-like unit vector keeps the future cone**: it fixes the future
time-like `reflAxis n ∈ n^⊥`. -/
theorem isFutureCausal_minkRefl {n : Causal.Minkowski d} (hn : Causal.Flat.minkQ n = 1)
    {v : Causal.Minkowski d} (hv : IsFutureCausal v) : IsFutureCausal (minkRefl n hn v) := by
  have hu := isFutureTimelike_reflAxis hn
  have hq : Causal.Flat.minkQ (minkRefl n hn v) ≤ 0 := by rw [minkQ_minkRefl]; exact hv.2
  refine ⟨?_, hq⟩
  by_contra hneg
  push Not at hneg
  have hz : IsFutureCausal (-(minkRefl n hn v)) := ⟨by simp; linarith, by simpa using hq⟩
  have hz0 : -(minkRefl n hn v) ≠ 0 := fun h => by
    have : (minkRefl n hn v).1 = 0 := by simpa using congrArg Prod.fst h
    linarith
  have h1 := minkB_neg_of_future hz hz0 hu
  have hfix : minkRefl n hn (reflAxis n) = reflAxis n :=
    minkRefl_of_minkB_eq_zero hn (minkB_reflAxis n)
  rw [minkB_neg_left, ← hfix, minkB_minkRefl] at h1
  have h2 := minkB_le_zero_of_isFutureCausal hv ⟨hu.1.le, hu.2.le⟩
  linarith

end Refl

/-! ## 3. Coordinates, determinants and orthonormal frames of `ℝ^{1,2}` -/

section Frames

open Causal.Flat

/-- `vol3` is linear in its first argument along the frame `(u, v, w)`. -/
theorem vol3_comb_left (x y z : ℝ) (u v w : Causal.Minkowski 2) :
    vol3 (x • u + y • v + z • w) v w = x * vol3 u v w := by
  rw [vol3_eq, vol3_eq]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- `vol3` is linear in its second argument along `(v, w)`. -/
theorem vol3_comb_mid (x y : ℝ) (u v w : Causal.Minkowski 2) :
    vol3 u (x • v + y • w) w = x * vol3 u v w := by
  rw [vol3_eq, vol3_eq]
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem vol3_cyc (u v w : Causal.Minkowski 2) : vol3 v w u = vol3 u v w := by
  rw [vol3_eq, vol3_eq]; ring

/-- **The Gram identity**: `vol3² = −det Gram` (the form has signature `(−, +, +)`). -/
theorem vol3_sq_eq_neg_gram (u v w : Causal.Minkowski 2) :
    vol3 u v w ^ 2 = -(minkB u u * (minkB v v * minkB w w - minkB v w ^ 2) -
      minkB u v * (minkB u v * minkB w w - minkB v w * minkB u w) +
      minkB u w * (minkB u v * minkB v w - minkB v v * minkB u w)) := by
  rw [vol3_eq]
  simp only [minkB_coords]
  ring

/-- **A reflection has determinant `−1`.** -/
theorem det_minkRefl {n : Causal.Minkowski 2} (hn : Causal.Flat.minkQ n = 1) :
    LinearMap.det (minkRefl n hn : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) = -1 := by
  rw [det_eq_vol3, vol3_eq]
  have hn' := hn
  rw [minkQ_coords] at hn'
  simp only [LinearEquiv.coe_coe, minkRefl_apply, minkB_coords, Prod.fst_sub, Prod.smul_fst,
    Prod.snd_sub, Prod.smul_snd, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mink3_fst,
    mink3_snd_zero, mink3_snd_one]
  linear_combination (-2 : ℝ) * hn' + 0 * hn'

/-- **A product of two reflections in space-like unit vectors lies in `SO₀(1,2)`.** -/
theorem minkRefl_mul_mem_lorentz {m n : Causal.Minkowski 2} (hm : Causal.Flat.minkQ m = 1)
    (hn : Causal.Flat.minkQ n = 1) : minkRefl m hm * minkRefl n hn ∈ lorentz 2 := by
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · show Causal.Flat.minkQ (minkRefl m hm (minkRefl n hn v)) = _
    rw [minkQ_minkRefl, minkQ_minkRefl]
  · exact isFutureCausal_minkRefl hm (isFutureCausal_minkRefl hn hv)
  · show LinearMap.det ((minkRefl m hm : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2) ∘ₗ
      (minkRefl n hn : Causal.Minkowski 2 →ₗ[ℝ] Causal.Minkowski 2)) = 1
    rw [LinearMap.det_comp, det_minkRefl, det_minkRefl]; norm_num

/-- **Reflections are natural**: for `Φ` preserving `minkB`, `σ_{Φ y} ∘ Φ = Φ ∘ σ_y`. -/
theorem minkRefl_map (Φ : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2)
    (hΦ : ∀ x y, minkB (Φ x) (Φ y) = minkB x y) {y : Causal.Minkowski 2}
    (hy : Causal.Flat.minkQ y = 1) (hy' : Causal.Flat.minkQ (Φ y) = 1) (x : Causal.Minkowski 2) :
    minkRefl (Φ y) hy' (Φ x) = Φ (minkRefl y hy x) := by
  rw [minkRefl_apply, minkRefl_apply, hΦ, map_sub, map_smul]

variable {a e₁ e₂ : Causal.Minkowski 2}

/-- An orthonormal frame has `vol3 = ±1`. -/
theorem IsOrthoFrame2.vol3_sq (F : IsOrthoFrame2 a e₁ e₂) : vol3 a e₁ e₂ ^ 2 = 1 := by
  rw [vol3_sq_eq_neg_gram, F.aa, F.e₁e₁, F.e₂e₂, F.ae₁, F.ae₂, F.e₁e₂]; norm_num

/-- **The linear map of a frame**: `(x₀, x₁, x₂) ↦ x₀ a + x₁ e₁ + x₂ e₂`. -/
def IsOrthoFrame2.toLin (F : IsOrthoFrame2 a e₁ e₂) :
    Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 where
  toFun x := x.1 • a + x.2 0 • e₁ + x.2 1 • e₂
  invFun y := mink3 (-minkB y a) (minkB y e₁) (minkB y e₂)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_smul,
      RingHom.id_apply, smul_add]
  left_inv x := by
    apply mink3_ext <;>
      simp only [minkB_add_left, minkB_smul_left, F.aa, F.e₁a, F.e₂a, F.ae₁, F.ae₂, F.e₁e₁,
        F.e₂e₂, F.e₁e₂, F.e₂e₁, mink3_fst, mink3_snd_zero, mink3_snd_one] <;> ring
  right_inv y := by
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    exact (F.expand y).symm

theorem IsOrthoFrame2.toLin_apply (F : IsOrthoFrame2 a e₁ e₂) (x : Causal.Minkowski 2) :
    F.toLin x = x.1 • a + x.2 0 • e₁ + x.2 1 • e₂ := rfl

theorem IsOrthoFrame2.toLin_mink3 (F : IsOrthoFrame2 a e₁ e₂) (t x y : ℝ) :
    F.toLin (mink3 t x y) = t • a + x • e₁ + y • e₂ := by
  rw [F.toLin_apply, mink3_fst, mink3_snd_zero, mink3_snd_one]

theorem IsOrthoFrame2.minkB_toLin (F : IsOrthoFrame2 a e₁ e₂) (x y : Causal.Minkowski 2) :
    minkB (F.toLin x) (F.toLin y) = minkB x y := by
  simp only [F.toLin_apply, minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right,
    F.aa, F.e₁a, F.e₂a, F.ae₁, F.ae₂, F.e₁e₁, F.e₂e₂, F.e₁e₂, F.e₂e₁, minkB_coords x y]
  ring

theorem IsOrthoFrame2.minkQ_toLin (F : IsOrthoFrame2 a e₁ e₂) (x : Causal.Minkowski 2) :
    Causal.Flat.minkQ (F.toLin x) = Causal.Flat.minkQ x := by
  rw [minkQ_eq_minkB, F.minkB_toLin, ← minkQ_eq_minkB]

/-- **A positively oriented orthonormal frame with `a` future gives an element of
`SO₀(1,2)`.** -/
theorem IsOrthoFrame2.toLin_mem_lorentz (F : IsOrthoFrame2 a e₁ e₂) (ha : 0 < a.1)
    (hvol : vol3 a e₁ e₂ = 1) : F.toLin ∈ lorentz 2 := by
  have he : IsFutureTimelike (mink3 1 0 0) := ⟨by simp, by rw [minkQ_coords]; simp⟩
  refine mem_lorentz_of_future F.minkQ_toLin he ?_ ?_
  · rw [F.toLin_mink3]
    simp only [one_smul, zero_smul, add_zero]
    exact ⟨ha, by rw [minkQ_eq_minkB, F.aa]; norm_num⟩
  · rw [det_eq_vol3]
    simp only [LinearEquiv.coe_coe, F.toLin_mink3, one_smul, zero_smul, add_zero, zero_add]
    exact hvol

/-- If `vol3 a e₁ e₂ > 0`, it is `1`. -/
theorem IsOrthoFrame2.vol3_eq_one (F : IsOrthoFrame2 a e₁ e₂) (h : 0 < vol3 a e₁ e₂) :
    vol3 a e₁ e₂ = 1 := by
  have := F.vol3_sq
  nlinarith

/-- The reflection `y ↦ −y` of the space plane, `σ_{e_y}` in coordinates. -/
theorem minkRefl_mink3_ey (x : Causal.Minkowski 2) (h : Causal.Flat.minkQ (mink3 0 0 1) = 1) :
    minkRefl (mink3 0 0 1) h x = mink3 x.1 (x.2 0) (-x.2 1) := by
  apply mink3_ext
  · simp [minkRefl_apply, minkB_coords]
  · simp [minkRefl_apply, minkB_coords]
  · simp [minkRefl_apply, minkB_coords]; ring

/-- The rotation `minkSpaceRot` in coordinates. -/
theorem minkSpaceRot_mink3 (a : Circle) (x : Causal.Minkowski 2) :
    minkSpaceRot a x = mink3 x.1 ((a : ℂ).re * x.2 0 - (a : ℂ).im * x.2 1)
      ((a : ℂ).im * x.2 0 + (a : ℂ).re * x.2 1) := by
  apply mink3_ext
  · rfl
  · simp [minkSpaceRot_apply, spaceRot, rotation_apply,
      Complex.orthonormalBasisOneI_repr_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  · simp [minkSpaceRot_apply, spaceRot, rotation_apply,
      Complex.orthonormalBasisOneI_repr_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
    ring

/-- **Two reflections in lines of the space plane at angle `θ` make the rotation by `2θ`**:
`σ_{(0, sin θ, −cos θ)} ∘ σ_{e_y} = R_{2θ}`. -/
theorem minkRefl_comp_minkRefl_ey (θ : ℝ)
    (h1 : Causal.Flat.minkQ (mink3 0 (Real.sin θ) (-Real.cos θ)) = 1)
    (h2 : Causal.Flat.minkQ (mink3 0 0 1) = 1) (x : Causal.Minkowski 2) :
    minkRefl (mink3 0 (Real.sin θ) (-Real.cos θ)) h1 (minkRefl (mink3 0 0 1) h2 x) =
      minkSpaceRot (Circle.exp (2 * θ)) x := by
  rw [minkRefl_mink3_ey, minkSpaceRot_mink3, Circle.coe_exp]
  simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hsc := Real.sin_sq_add_cos_sq θ
  apply mink3_ext <;>
    simp [minkRefl_apply, minkB_coords] <;>
    first | ring1 | linear_combination (-2 * x.2 0) * hsc

end Frames

/-! ## 4. The hyperbolic triangle -/

section Triangle

open Causal.Flat

/-- **A hyperbolic triangle with angles `α_i`**, in the hyperboloid model `ℍ² ⊂ ℝ^{1,2}`, given
by the inward unit normals `n_k` of its sides `e_k` (the side `e_k` is opposite the vertex `v_k`)
and by its vertices: the angle at `v_i`, between `e_{i+1}` and `e_{i+2}`, is `α_i`
(`⟨n_{i+1}, n_{i+2}⟩ = −cos α_i`); `v_i` is the future unit time-like vector orthogonal to
`n_{i+1}` and `n_{i+2}`, on the inner side of `e_i`; the normals are negatively oriented
(`vol3 (n 0) (n 1) (n 2) < 0`, the orientation for which the frames at the vertices are positive).
The triangle is `{z ∈ ℍ²₊ : ⟨n_k, z⟩ ≥ 0}` (`HypTriangle.T`). The angle sum `< π` is not a field: it
is a theorem (`HypTriangle.angle_sum_lt_pi`). -/
structure HypTriangle where
  /-- The angles. -/
  α : Fin 3 → ℝ
  /-- The inward unit normals of the sides. -/
  n : Fin 3 → Causal.Minkowski 2
  /-- The vertices. -/
  v : Fin 3 → Causal.Minkowski 2
  α_pos : ∀ i, 0 < α i
  α_lt_pi : ∀ i, α i < π
  unit : ∀ k, Causal.Flat.minkQ (n k) = 1
  gram : ∀ i, minkB (n (i + 1)) (n (i + 2)) = -Real.cos (α i)
  v_unit : ∀ i, Causal.Flat.minkQ (v i) = -1
  v_fst_pos : ∀ i, 0 < (v i).1
  v_orth₁ : ∀ i, minkB (n (i + 1)) (v i) = 0
  v_orth₂ : ∀ i, minkB (n (i + 2)) (v i) = 0
  v_inside : ∀ i, 0 < minkB (n i) (v i)
  orient : vol3 (n 0) (n 1) (n 2) < 0

/-- The Klein point `(1, k)` of `ℝ^{1,2}` over `k ∈ ℂ`. -/
def kleinPt (k : ℂ) : Causal.Minkowski 2 := mink3 1 k.re k.im

/-- The point of `ℍ²₊` over a point `k` of the open unit disc (Klein model). -/
def hypPt (k : ℂ) : Causal.Minkowski 2 := (√(1 - ‖k‖ ^ 2))⁻¹ • kleinPt k

theorem minkB_kleinPt (w : Causal.Minkowski 2) (k : ℂ) :
    minkB w (kleinPt k) = -w.1 + w.2 0 * k.re + w.2 1 * k.im := by
  rw [kleinPt, minkB_coords]; simp

theorem continuous_kleinPt : Continuous kleinPt := by
  unfold kleinPt mink3
  refine continuous_const.prodMk ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re
    · exact Complex.continuous_im)

namespace HypTriangle

variable (t : HypTriangle)

/-- **The closed triangle** in the upper sheet `ℍ²₊`. -/
def T : Set (Causal.Minkowski 2) :=
  {z | Causal.Flat.minkQ z = -1 ∧ 0 < z.1 ∧ ∀ k, 0 ≤ minkB (t.n k) z}

theorem sin_pos (i : Fin 3) : 0 < Real.sin (t.α i) :=
  Real.sin_pos_of_pos_of_lt_pi (t.α_pos i) (t.α_lt_pi i)

theorem n_v (i j : Fin 3) (h : j ≠ i) : minkB (t.n j) (t.v i) = 0 := by
  have h1 := t.v_orth₁ i
  have h2 := t.v_orth₂ i
  fin_cases i <;> fin_cases j <;> simp_all

theorem v_isFutureTimelike (i : Fin 3) : IsFutureTimelike (t.v i) :=
  ⟨t.v_fst_pos i, by rw [t.v_unit]; norm_num⟩

theorem v_mem_T (i : Fin 3) : t.v i ∈ t.T := by
  refine ⟨t.v_unit i, t.v_fst_pos i, fun k => ?_⟩
  rcases eq_or_ne k i with rfl | h
  · exact (t.v_inside k).le
  · rw [t.n_v i k h]

theorem minkB_v_v_neg (i j : Fin 3) : minkB (t.v i) (t.v j) < 0 := by
  have hi := t.v_isFutureTimelike i
  refine minkB_neg_of_future ⟨hi.1.le, hi.2.le⟩ (fun h => ?_) (t.v_isFutureTimelike j)
  have := congrArg Prod.fst h
  simp only [Prod.fst_zero] at this
  linarith [hi.1]

/-- The barycentric coordinates of the cone over `T`: `μ_i(z) = ⟨n_i, z⟩ / ⟨n_i, v_i⟩`. -/
def μ (z : Causal.Minkowski 2) (i : Fin 3) : ℝ := minkB (t.n i) z / minkB (t.n i) (t.v i)

theorem μ_nonneg {z : Causal.Minkowski 2} (hz : ∀ k, 0 ≤ minkB (t.n k) z) (i : Fin 3) :
    0 ≤ t.μ z i :=
  div_nonneg (hz i) (t.v_inside i).le

/-- The second vector of the frame at `v_i`: the unit tangent of `e_{i+2}` at `v_i`, inside. -/
def m (i : Fin 3) : Causal.Minkowski 2 :=
  (Real.sin (t.α i))⁻¹ • (t.n (i + 1) + Real.cos (t.α i) • t.n (i + 2))

theorem minkB_n_self (k : Fin 3) : minkB (t.n k) (t.n k) = 1 := by
  rw [← minkQ_eq_minkB, t.unit]

/-- **The orthonormal frame `(v_i, m_i, n_{i+2})` at the vertex `v_i`.** -/
theorem frame (i : Fin 3) : IsOrthoFrame2 (t.v i) (t.m i) (t.n (i + 2)) := by
  have hs := (t.sin_pos i).ne'
  have hsc := Real.sin_sq_add_cos_sq (t.α i)
  have hg := t.gram i
  have hg' : minkB (t.n (i + 2)) (t.n (i + 1)) = -Real.cos (t.α i) := by rw [minkB_comm]; exact hg
  have h1 := t.v_orth₁ i
  have h2 := t.v_orth₂ i
  refine ⟨by rw [← minkQ_eq_minkB, t.v_unit], ?_, t.minkB_n_self _, ?_, ?_, ?_⟩
  · simp only [m, minkB_smul_left, minkB_smul_right, minkB_add_left, minkB_add_right, hg, hg',
      t.minkB_n_self]
    field_simp
    linear_combination (-1 : ℝ) * hsc
  · rw [minkB_comm]
    simp only [m, minkB_smul_left, minkB_add_left, h1, h2]; ring
  · rw [minkB_comm]; exact h2
  · simp only [m, minkB_smul_left, minkB_add_left, hg, t.minkB_n_self]; ring

/-- The expansion of `n_i` in the frame at `v_i`. -/
theorem minkB_n_m (i : Fin 3) :
    minkB (t.n i) (t.m i) =
      -(Real.sin (t.α i))⁻¹ * (Real.cos (t.α (i + 2)) + Real.cos (t.α i) * Real.cos (t.α (i + 1))) := by
  have e1 : minkB (t.n i) (t.n (i + 1)) = -Real.cos (t.α (i + 2)) := by
    have := t.gram (i + 2)
    have h3 : i + 2 + 1 = i := by fin_cases i <;> rfl
    have h4 : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl
    rw [h3, h4] at this; exact this
  have e2 : minkB (t.n i) (t.n (i + 2)) = -Real.cos (t.α (i + 1)) := by
    have := t.gram (i + 1)
    have h3 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
    have h4 : i + 1 + 2 = i := by fin_cases i <;> rfl
    rw [h3, h4, minkB_comm] at this; exact this
  simp only [m, minkB_smul_right, minkB_add_right, e1, e2]; ring

/-- **The frame at `v_i` is positively oriented.** -/
theorem vol3_frame_pos (i : Fin 3) : 0 < vol3 (t.v i) (t.m i) (t.n (i + 2)) := by
  have F := t.frame i
  have hs := t.sin_pos i
  have h1 : vol3 (t.n i) (t.m i) (t.n (i + 2)) =
      -minkB (t.n i) (t.v i) * vol3 (t.v i) (t.m i) (t.n (i + 2)) := by
    conv_lhs => rw [F.expand (t.n i)]
    exact vol3_comb_left _ _ _ _ _ _
  have hm : t.m i = (Real.sin (t.α i))⁻¹ • t.n (i + 1) +
      ((Real.sin (t.α i))⁻¹ * Real.cos (t.α i)) • t.n (i + 2) := by
    rw [m, smul_add, smul_smul]
  have h2 : vol3 (t.n i) (t.m i) (t.n (i + 2)) =
      (Real.sin (t.α i))⁻¹ * vol3 (t.n i) (t.n (i + 1)) (t.n (i + 2)) := by
    rw [hm]; exact vol3_comb_mid _ _ _ _ _
  have h3 : vol3 (t.n i) (t.n (i + 1)) (t.n (i + 2)) = vol3 (t.n 0) (t.n 1) (t.n 2) := by
    fin_cases i
    · rfl
    · exact vol3_cyc _ _ _
    · exact (vol3_cyc _ _ _).symm
  have hW := t.orient
  have hB := t.v_inside i
  have hsi : 0 < (Real.sin (t.α i))⁻¹ := inv_pos.2 hs
  rw [h1, h3] at h2
  by_contra hle
  push Not at hle
  nlinarith [mul_pos hsi (neg_pos.2 hW), mul_nonneg hB.le (neg_nonneg.2 hle)]

/-- **The isometry `R_i ∈ SO₀(1,2)` carrying `e_t` to the vertex `v_i`**, `e_x` to `m_i`, `e_y`
to `n_{i+2}`. -/
def R (i : Fin 3) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 := (t.frame i).toLin

theorem R_mem (i : Fin 3) : t.R i ∈ lorentz 2 :=
  (t.frame i).toLin_mem_lorentz (t.v_fst_pos i) ((t.frame i).vol3_eq_one (t.vol3_frame_pos i))

theorem R_mink3 (i : Fin 3) (a b c : ℝ) :
    t.R i (mink3 a b c) = a • t.v i + b • t.m i + c • t.n (i + 2) :=
  (t.frame i).toLin_mink3 a b c

theorem R_et (i : Fin 3) : t.R i (mink3 1 0 0) = t.v i := by
  rw [R_mink3]; simp

theorem R_ey (i : Fin 3) : t.R i (mink3 0 0 1) = t.n (i + 2) := by
  rw [R_mink3]; simp

theorem R_side (i : Fin 3) :
    t.R i (mink3 0 (Real.sin (t.α i)) (-Real.cos (t.α i))) = t.n (i + 1) := by
  rw [R_mink3, m, smul_smul, mul_inv_cancel₀ (t.sin_pos i).ne', one_smul, zero_smul, zero_add]
  module

theorem minkB_R (i : Fin 3) (x y : Causal.Minkowski 2) :
    minkB (t.R i x) (t.R i y) = minkB x y := (t.frame i).minkB_toLin x y

/-- **The reflection `σ_k` of `ℍ²` in the side `e_k`.** -/
def σ (k : Fin 3) : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2 := minkRefl (t.n k) (t.unit k)

/-- `σ_k` fixes the side `e_k` pointwise. -/
theorem σ_of_minkB_eq_zero (k : Fin 3) {z : Causal.Minkowski 2} (hz : minkB (t.n k) z = 0) :
    t.σ k z = z := minkRefl_of_minkB_eq_zero _ hz

theorem minkQ_mink3_ey : Causal.Flat.minkQ (mink3 0 0 1) = 1 := by
  rw [minkQ_coords]; simp

theorem minkQ_mink3_side (θ : ℝ) :
    Causal.Flat.minkQ (mink3 0 (Real.sin θ) (-Real.cos θ)) = 1 := by
  rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  linear_combination Real.sin_sq_add_cos_sq θ

/-- **At `v_i` the reflection in `e_{i+2}` is `y ↦ −y`**: `R_i⁻¹ σ_{i+2} R_i = ρ`. -/
theorem R_σ_add_two (i : Fin 3) (x : Causal.Minkowski 2) :
    t.σ (i + 2) (t.R i x) = t.R i (mink3 x.1 (x.2 0) (-x.2 1)) := by
  have h := minkRefl_map (t.R i) (t.minkB_R i) minkQ_mink3_ey
    (by rw [t.R_ey]; exact t.unit _) x
  rw [← minkRefl_mink3_ey x minkQ_mink3_ey, ← h]
  simp only [σ, t.R_ey]

/-- **At `v_i` the reflection in `e_{i+1}` after the one in `e_{i+2}` is the rotation by
`2α_i`**: `R_i⁻¹ σ_{i+1} σ_{i+2} R_i = rot(2α_i)`. -/
theorem σ_σ_R (i : Fin 3) (x : Causal.Minkowski 2) :
    t.σ (i + 1) (t.σ (i + 2) (t.R i x)) =
      t.R i (minkSpaceRot (Circle.exp (2 * t.α i)) x) := by
  have h2 := minkRefl_map (t.R i) (t.minkB_R i) minkQ_mink3_ey
    (by rw [t.R_ey]; exact t.unit _) x
  have h1 := minkRefl_map (t.R i) (t.minkB_R i) (minkQ_mink3_side (t.α i))
    (by rw [t.R_side]; exact t.unit _) (minkRefl (mink3 0 0 1) minkQ_mink3_ey x)
  rw [← minkRefl_comp_minkRefl_ey (t.α i) (minkQ_mink3_side _) minkQ_mink3_ey, ← h1, ← h2]
  simp only [σ, t.R_ey, t.R_side]

theorem σ_mul_σ (i : Fin 3) :
    t.σ (i + 1) * t.σ (i + 2) =
      t.R i * minkSpaceRot (Circle.exp (2 * t.α i)) * (t.R i).symm := by
  apply LinearEquiv.ext
  intro x
  have := t.σ_σ_R i ((t.R i).symm x)
  rw [LinearEquiv.apply_symm_apply] at this
  simpa [LinearEquiv.mul_apply] using this

theorem σ_mul_σ_mem (i : Fin 3) : t.σ (i + 1) * t.σ (i + 2) ∈ lorentz 2 :=
  minkRefl_mul_mem_lorentz _ _

/-- **The chart change at `v_i` of the double lies in `G_n`**, and it is the rotation `snRot (2α_i)`
conjugated by `R_i`. -/
theorem hypGnOfLorentz_σ_mul_σ (i : Fin 3) :
    hypGnOfLorentz ⟨_, t.σ_mul_σ_mem i⟩ =
      hypGnOfLorentz ⟨t.R i, t.R_mem i⟩ * snRot (2 * t.α i) *
        (hypGnOfLorentz ⟨t.R i, t.R_mem i⟩)⁻¹ := by
  have e : (⟨_, t.σ_mul_σ_mem i⟩ : lorentz 2) = ⟨t.R i, t.R_mem i⟩ *
      ⟨minkSpaceRot (Circle.exp (2 * t.α i)), minkSpaceRot_mem_lorentz _⟩ *
        (⟨t.R i, t.R_mem i⟩ : lorentz 2)⁻¹ :=
    Subtype.ext (t.σ_mul_σ i)
  rw [e, map_mul, map_mul, map_inv, hypGnOfLorentz_minkSpaceRot]

/-! ### The cone over `T` -/

/-- **The cone over `T` is spanned by the vertices**: `z = ∑ μ_i(z) v_i`. -/
theorem eq_sum (z : Causal.Minkowski 2) : z = ∑ i, t.μ z i • t.v i := by
  set y := z - ∑ i, t.μ z i • t.v i with hy
  have hμ : ∀ j, t.μ z j * minkB (t.n j) (t.v j) = minkB (t.n j) z := fun j =>
    div_mul_cancel₀ _ (t.v_inside j).ne'
  have hB : ∀ j, minkB (t.n j) y = 0 := by
    intro j
    simp only [hy, Fin.sum_univ_three, minkB_sub_right, minkB_add_right, minkB_smul_right]
    have h01 := t.n_v 1 0 (by decide)
    have h02 := t.n_v 2 0 (by decide)
    have h10 := t.n_v 0 1 (by decide)
    have h12 := t.n_v 2 1 (by decide)
    have h20 := t.n_v 0 2 (by decide)
    have h21 := t.n_v 1 2 (by decide)
    have e0 := hμ 0
    have e1 := hμ 1
    have e2 := hμ 2
    fin_cases j
    · simp only [Fin.zero_eta, h01, h02]; linarith
    · simp only [Fin.mk_one, h10, h12]; linarith
    · simp only [Fin.reduceFinMk, h20, h21]; linarith
  have F := t.frame 0
  have hy0 : y = (-minkB y (t.v 0)) • t.v 0 := by
    have e := F.expand y
    have h2 : minkB y (t.n (0 + 2)) = 0 := by rw [minkB_comm]; exact hB _
    have h1 : minkB y (t.m 0) = 0 := by
      rw [minkB_comm]
      simp only [m, minkB_smul_left, minkB_add_left, hB]; ring
    rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at e
    exact e
  have hv : minkB y (t.v 0) = 0 := by
    have h := hB 0
    rw [hy0, minkB_smul_right] at h
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h (t.v_inside 0).ne'
  have h0 : y = 0 := by rw [hy0, hv, neg_zero, zero_smul]
  rw [hy, sub_eq_zero] at h0
  exact h0

theorem minkQ_le {z : Causal.Minkowski 2} (hz : ∀ k, 0 ≤ minkB (t.n k) z) :
    Causal.Flat.minkQ z ≤ -∑ i, t.μ z i ^ 2 := by
  have hvv : ∀ i, minkB (t.v i) (t.v i) = -1 := fun i => by rw [← minkQ_eq_minkB, t.v_unit]
  have hμ := t.μ_nonneg hz
  have hn : ∀ i j, t.μ z i * t.μ z j * minkB (t.v i) (t.v j) ≤ 0 := fun i j =>
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hμ i) (hμ j)) (t.minkB_v_v_neg i j).le
  rw [minkQ_eq_minkB]
  conv_lhs => rw [t.eq_sum z]
  simp only [Fin.sum_univ_three, minkB_add_left, minkB_add_right, minkB_smul_left,
    minkB_smul_right, hvv]
  have := hn 0 1; have := hn 0 2; have := hn 1 0; have := hn 1 2; have := hn 2 0; have := hn 2 1
  nlinarith

theorem fst_eq_sum (z : Causal.Minkowski 2) :
    z.1 = t.μ z 0 * (t.v 0).1 + t.μ z 1 * (t.v 1).1 + t.μ z 2 * (t.v 2).1 := by
  conv_lhs => rw [t.eq_sum z]
  simp [Fin.sum_univ_three]

theorem fst_nonneg {z : Causal.Minkowski 2} (hz : ∀ k, 0 ≤ minkB (t.n k) z) : 0 ≤ z.1 := by
  rw [t.fst_eq_sum]
  have hμ := t.μ_nonneg hz
  have := t.v_fst_pos 0; have := t.v_fst_pos 1; have := t.v_fst_pos 2
  have := hμ 0; have := hμ 1; have := hμ 2
  positivity

theorem T_eq : t.T = {z | Causal.Flat.minkQ z = -1 ∧ ∀ k, 0 ≤ minkB (t.n k) z} := by
  ext z
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, lt_of_le_of_ne (t.fst_nonneg h.2) fun h0 => ?_, h.2⟩⟩
  have := minkQ_nonneg_of_fst_eq_zero h0.symm
  linarith [h.1]

theorem continuous_minkB_fixLeft (w : Causal.Minkowski 2) :
    Continuous fun z : Causal.Minkowski 2 => minkB w z :=
  ((minkForm 2) w).continuous_of_finiteDimensional

theorem isClosed_T : IsClosed t.T := by
  rw [T_eq, setOf_and, setOf_forall]
  exact (isClosed_eq continuous_minkQ continuous_const).inter
    (isClosed_iInter fun k => isClosed_le continuous_const (continuous_minkB_fixLeft _))

theorem isBounded_T : Bornology.IsBounded t.T := by
  refine (Metric.isBounded_closedBall (x := (0 : Causal.Minkowski 2))
    (r := ‖t.v 0‖ + ‖t.v 1‖ + ‖t.v 2‖)).subset fun z hz => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hz' := hz.2.2
  have hμ := t.μ_nonneg hz'
  have hQ := t.minkQ_le hz'
  rw [hz.1, Fin.sum_univ_three] at hQ
  have q0 := sq_nonneg (t.μ z 0); have q1 := sq_nonneg (t.μ z 1)
  have q2 := sq_nonneg (t.μ z 2)
  have hle0 : t.μ z 0 ≤ 1 := by nlinarith [hμ 0]
  have hle1 : t.μ z 1 ≤ 1 := by nlinarith [hμ 1]
  have hle2 : t.μ z 2 ≤ 1 := by nlinarith [hμ 2]
  rw [t.eq_sum z, Fin.sum_univ_three]
  refine (norm_add₃_le).trans ?_
  simp only [norm_smul, Real.norm_of_nonneg (hμ _)]
  have := mul_le_of_le_one_left (norm_nonneg (t.v 0)) hle0
  have := mul_le_of_le_one_left (norm_nonneg (t.v 1)) hle1
  have := mul_le_of_le_one_left (norm_nonneg (t.v 2)) hle2
  linarith

/-- **The triangle is compact.** -/
theorem isCompact_T : IsCompact t.T :=
  Metric.isCompact_of_isClosed_isBounded t.isClosed_T t.isBounded_T

/-! ### The Klein picture -/

/-- **The triangle in the Klein model**: `K = {k ∈ ℂ : ⟨n_i, (1, k)⟩ ≥ 0}`, a Euclidean
triangle. -/
def K : Set ℂ := {k | ∀ i, 0 ≤ minkB (t.n i) (kleinPt k)}

theorem convex_K : Convex ℝ t.K := by
  intro x hx y hy a b ha hb hab i
  have e : minkB (t.n i) (kleinPt (a • x + b • y)) =
      a * minkB (t.n i) (kleinPt x) + b * minkB (t.n i) (kleinPt y) := by
    simp only [minkB_kleinPt, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    linear_combination (t.n i).1 * hab
  rw [e]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem continuous_minkB_kleinPt (i : Fin 3) :
    Continuous fun k => minkB (t.n i) (kleinPt k) := by
  simp only [minkB_kleinPt]
  fun_prop

theorem isClosed_K : IsClosed t.K := by
  simp only [K, setOf_forall]
  exact isClosed_iInter fun i =>
    isClosed_le continuous_const (t.continuous_minkB_kleinPt i)

/-- **`K` lies in the open unit disc.** -/
theorem minkQ_kleinPt (k : ℂ) : Causal.Flat.minkQ (kleinPt k) = -1 + ‖k‖ ^ 2 := by
  rw [kleinPt, minkQ_coords, Complex.sq_norm, Complex.normSq_apply]; simp; ring

theorem K_subset_ball : t.K ⊆ Metric.ball 0 1 := by
  intro k hk
  rw [mem_ball_zero_iff]
  have hQ := t.minkQ_le hk
  have h1 := t.fst_eq_sum (kleinPt k)
  have hμ := t.μ_nonneg hk
  rw [minkQ_kleinPt, Fin.sum_univ_three] at hQ
  rw [show (kleinPt k).1 = 1 from rfl] at h1
  by_contra hge
  push Not at hge
  have hk1 : 1 ≤ ‖k‖ ^ 2 := by nlinarith
  have z0 : t.μ (kleinPt k) 0 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm (by nlinarith [sq_nonneg (t.μ (kleinPt k) 1), sq_nonneg (t.μ (kleinPt k) 2)])
      (sq_nonneg _))
  have z1 : t.μ (kleinPt k) 1 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm (by nlinarith [sq_nonneg (t.μ (kleinPt k) 0), sq_nonneg (t.μ (kleinPt k) 2)])
      (sq_nonneg _))
  have z2 : t.μ (kleinPt k) 2 = 0 := pow_eq_zero_iff (n := 2) two_ne_zero |>.1
    (le_antisymm (by nlinarith [sq_nonneg (t.μ (kleinPt k) 0), sq_nonneg (t.μ (kleinPt k) 1)])
      (sq_nonneg _))
  rw [z0, z1, z2] at h1
  simp at h1

theorem isBounded_K : Bornology.IsBounded t.K :=
  Metric.isBounded_ball.subset t.K_subset_ball

theorem isCompact_K : IsCompact t.K :=
  Metric.isCompact_of_isClosed_isBounded t.isClosed_K t.isBounded_K

theorem interior_K_nonempty : (interior t.K).Nonempty := by
  set w := t.v 0 + t.v 1 + t.v 2 with hw
  have hw1 : 0 < w.1 := by
    have := t.v_fst_pos 0; have := t.v_fst_pos 1; have := t.v_fst_pos 2
    simp only [hw, Prod.fst_add]; linarith
  set k₀ : ℂ := ⟨w.2 0 / w.1, w.2 1 / w.1⟩
  have hk : kleinPt k₀ = w.1⁻¹ • w := by
    apply mink3_ext
    · simp [kleinPt, hw1.ne']
    · simp [kleinPt, k₀, div_eq_inv_mul]
    · simp [kleinPt, k₀, div_eq_inv_mul]
  have hpos : ∀ j, 0 < minkB (t.n j) (kleinPt k₀) := by
    intro j
    rw [hk, minkB_smul_right]
    refine mul_pos (inv_pos.2 hw1) ?_
    have h01 := t.n_v 1 0 (by decide)
    have h02 := t.n_v 2 0 (by decide)
    have h10 := t.n_v 0 1 (by decide)
    have h12 := t.n_v 2 1 (by decide)
    have h20 := t.n_v 0 2 (by decide)
    have h21 := t.n_v 1 2 (by decide)
    have := t.v_inside j
    simp only [hw, minkB_add_right]
    fin_cases j
    · simp only [Fin.zero_eta] at this ⊢; rw [h01, h02]; linarith
    · simp only [Fin.mk_one] at this ⊢; rw [h10, h12]; linarith
    · simp only [Fin.reduceFinMk] at this ⊢; rw [h20, h21]; linarith
  set U : Set ℂ := ⋂ j, {k : ℂ | 0 < minkB (t.n j) (kleinPt k)}
  have hUo : IsOpen U :=
    isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (t.continuous_minkB_kleinPt j)
  have hUK : U ⊆ t.K := fun k hk j => (mem_iInter.1 hk j).le
  exact ⟨k₀, interior_maximal hUK hUo (mem_iInter.2 hpos)⟩

/-- The homeomorphism of the plane taking the triangle `K` onto the closed unit disc
(`gaugeRescaleHomeomorph`, through mathlib's
`exists_homeomorph_image_interior_closure_frontier_eq_unitBall`). -/
def eK : ℂ ≃ₜ ℂ :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall t.convex_K t.interior_K_nonempty
    t.isBounded_K).choose

theorem eK_spec : t.eK '' interior t.K = Metric.ball 0 1 ∧
    t.eK '' closure t.K = Metric.closedBall 0 1 ∧
    t.eK '' frontier t.K = Metric.sphere 0 1 :=
  (exists_homeomorph_image_interior_closure_frontier_eq_unitBall t.convex_K t.interior_K_nonempty
    t.isBounded_K).choose_spec

theorem eK_image_K : t.eK '' t.K = Metric.closedBall 0 1 := by
  rw [← t.isClosed_K.closure_eq]; exact t.eK_spec.2.1

/-- **`T` and `K` correspond** through `hypPt`. -/
theorem hypPt_mem_T_iff {k : ℂ} (hk : ‖k‖ < 1) : hypPt k ∈ t.T ↔ k ∈ t.K := by
  have h1 : 0 < 1 - ‖k‖ ^ 2 := by nlinarith [norm_nonneg k]
  set r := √(1 - ‖k‖ ^ 2) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 h1
  have hr2 : r ^ 2 = 1 - ‖k‖ ^ 2 := Real.sq_sqrt h1.le
  have hQ : Causal.Flat.minkQ (hypPt k) = -1 := by
    rw [hypPt, minkQ_smul, minkQ_kleinPt, ← hr, inv_pow, hr2]
    field_simp
    ring
  have hf : 0 < (hypPt k).1 := by
    simp only [hypPt, ← hr, Prod.smul_fst, kleinPt, mink3_fst, smul_eq_mul, mul_one]
    exact inv_pos.2 hr0
  have hB : ∀ i, minkB (t.n i) (hypPt k) = r⁻¹ * minkB (t.n i) (kleinPt k) := fun i => by
    rw [hypPt, minkB_smul_right]
  constructor
  · intro h i
    have := h.2.2 i
    rw [hB] at this
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 hr0)).1 this
  · intro h
    exact ⟨hQ, hf, fun i => by rw [hB]; exact mul_nonneg (inv_pos.2 hr0).le (h i)⟩

theorem T_eq_image : t.T = hypPt '' t.K := by
  ext z
  constructor
  · intro hz
    have hz1 := hz.2.1
    set k : ℂ := ⟨z.2 0 / z.1, z.2 1 / z.1⟩
    have hk : kleinPt k = z.1⁻¹ • z := by
      apply mink3_ext
      · simp [kleinPt, hz1.ne']
      · simp [kleinPt, k, div_eq_inv_mul]
      · simp [kleinPt, k, div_eq_inv_mul]
    have hQ := hz.1
    rw [minkQ_coords] at hQ
    have hn : ‖k‖ ^ 2 = 1 - (z.1⁻¹) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [k]
      field_simp
      linarith
    have hs : √(1 - ‖k‖ ^ 2) = z.1⁻¹ := by
      rw [hn, sub_sub_cancel, Real.sqrt_sq (inv_pos.2 hz1).le]
    refine ⟨k, fun i => ?_, ?_⟩
    · rw [hk, minkB_smul_right]
      exact mul_nonneg (inv_pos.2 hz1).le (hz.2.2 i)
    · rw [hypPt, hs, hk, inv_inv, smul_smul, mul_inv_cancel₀ hz1.ne', one_smul]
  · rintro ⟨k, hk, rfl⟩
    have hb := t.K_subset_ball hk
    rw [mem_ball_zero_iff] at hb
    exact (t.hypPt_mem_T_iff hb).2 hk

/-! ### The angle sum -/

/-- At the vertex `v_i`: `sin α_i sin α_{i+1} < cos α_{i+2} + cos α_i cos α_{i+1}` (the Gram
determinant of the normals is negative, and the entry `(i, i+1)` of its inverse is negative). -/
theorem sin_mul_sin_lt (i : Fin 3) :
    Real.sin (t.α i) * Real.sin (t.α (i + 1)) <
      Real.cos (t.α (i + 2)) + Real.cos (t.α i) * Real.cos (t.α (i + 1)) := by
  have F := t.frame i
  set X := Real.cos (t.α (i + 2)) + Real.cos (t.α i) * Real.cos (t.α (i + 1)) with hX
  have hs := t.sin_pos i
  have hs1 := t.sin_pos (i + 1)
  have hsc1 := Real.sin_sq_add_cos_sq (t.α (i + 1))
  have hnm := t.minkB_n_m i
  have e2 : minkB (t.n i) (t.n (i + 2)) = -Real.cos (t.α (i + 1)) := by
    have := t.gram (i + 1)
    have h3 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
    have h4 : i + 1 + 2 = i := by fin_cases i <;> rfl
    rw [h3, h4, minkB_comm] at this; exact this
  -- the norm of `n_i` in the frame at `v_i`
  have hN := F.minkB_eq (t.n i) (t.n i)
  rw [t.minkB_n_self, e2] at hN
  -- the sign, from `⟨n_i, v_{i+1}⟩ = 0`
  have hz : minkB (t.n i) (t.v (i + 1)) = 0 := t.n_v (i + 1) i (by fin_cases i <;> decide)
  have hS := F.minkB_eq (t.n i) (t.v (i + 1))
  have hvn : minkB (t.v (i + 1)) (t.n (i + 2)) = 0 := by
    have := t.v_orth₁ (i + 1)
    have h3 : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl
    rw [h3, minkB_comm] at this; exact this
  have hvm : minkB (t.v (i + 1)) (t.m i) =
      (Real.sin (t.α i))⁻¹ * minkB (t.n (i + 1)) (t.v (i + 1)) := by
    rw [minkB_comm, m, minkB_smul_left, minkB_add_left, minkB_smul_left, minkB_comm (t.n (i + 2)),
      hvn]
    ring
  rw [hz, hvn, hvm] at hS
  have hP : 0 < (Real.sin (t.α i))⁻¹ * minkB (t.n (i + 1)) (t.v (i + 1)) :=
    mul_pos (inv_pos.2 hs) (t.v_inside _)
  have hvv := t.minkB_v_v_neg (i + 1) i
  have hBi := t.v_inside i
  have hnm_neg : minkB (t.n i) (t.m i) < 0 := by
    by_contra hge
    push Not at hge
    nlinarith [mul_nonneg hge hP.le, mul_pos hBi (neg_pos.2 hvv)]
  have hXpos : 0 < X := by
    rw [hnm] at hnm_neg
    have : 0 < (Real.sin (t.α i))⁻¹ * X := by linarith
    exact pos_of_mul_pos_right this (inv_pos.2 hs).le
  have hX2 : (Real.sin (t.α i) * Real.sin (t.α (i + 1))) ^ 2 < X ^ 2 := by
    have hm2 : minkB (t.n i) (t.m i) * Real.sin (t.α i) = -X := by
      rw [hnm, hX]; field_simp
    have : minkB (t.n i) (t.m i) ^ 2 = 1 + minkB (t.n i) (t.v i) ^ 2 - Real.cos (t.α (i + 1)) ^ 2 := by
      linear_combination -hN
    have hX' : X ^ 2 = Real.sin (t.α i) ^ 2 * minkB (t.n i) (t.m i) ^ 2 := by
      rw [← neg_sq X, ← hm2]; ring
    rw [hX', this, mul_pow]
    have := sq_pos_of_pos hBi
    have := sq_pos_of_pos hs
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hXpos.le hX2

/-- **The angle sum of a hyperbolic triangle is `< π`** (Gauss–Bonnet-free: from the Gram
determinant of the normals and the signs of the vertices). -/
theorem angle_sum_lt_pi : t.α 0 + t.α 1 + t.α 2 < π := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ π → |y| ≤ π → Real.cos y < Real.cos x → x < |y| := by
    intro x y hx0 hxπ hy h
    by_contra hle
    push Not at hle
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) hxπ hle
    rw [Real.cos_abs] at this
    linarith
  have a0 := t.α_pos 0; have a1 := t.α_pos 1; have a2 := t.α_pos 2
  have b0 := t.α_lt_pi 0; have b1 := t.α_lt_pi 1; have b2 := t.α_lt_pi 2
  have h0 := t.sin_mul_sin_lt 0
  have h2 := t.sin_mul_sin_lt 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h0 h2
  have k0 : Real.cos (π - (t.α 0 + t.α 1)) < Real.cos (t.α 2) := by
    rw [Real.cos_pi_sub, Real.cos_add]; linarith
  have k2 : Real.cos (π - (t.α 2 + t.α 0)) < Real.cos (t.α 1) := by
    rw [Real.cos_pi_sub, Real.cos_add]; linarith
  have l0 := key _ _ a2.le b2.le (abs_le.2 ⟨by linarith, by linarith⟩) k0
  have l2 := key _ _ a1.le b1.le (abs_le.2 ⟨by linarith, by linarith⟩) k2
  rcases abs_cases (π - (t.α 0 + t.α 1)) with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
    rcases abs_cases (π - (t.α 2 + t.α 0)) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e0] at l0 <;> rw [e2] at l2 <;> linarith

end HypTriangle

/-- **A hyperbolic triangle with prescribed angles `α_i > 0`, `α_0 + α_1 + α_2 < π`, exists.**
The normals: `n_0 = e_x`, `n_1 = (0, −cos α_2, sin α_2)`, `n_2 = (t_3, −cos α_1, p)` with
`p = −(cos α_0 + cos α_1 cos α_2)/sin α_2` and `t_3 = −√(cos² α_1 + p² − 1)`; `t_3² > 0` is the
hyperbolic condition. -/
theorem exists_hypTriangle (α : Fin 3 → ℝ) (hpos : ∀ i, 0 < α i)
    (hsum : α 0 + α 1 + α 2 < π) : ∃ t : HypTriangle, t.α = α := by
  have a0 := hpos 0; have a1 := hpos 1; have a2 := hpos 2
  have hlt : ∀ i, α i < π := fun i => by fin_cases i <;> simp <;> linarith
  set c0 := Real.cos (α 0) with hc0
  set c1 := Real.cos (α 1) with hc1
  set c2 := Real.cos (α 2) with hc2
  set s0 := Real.sin (α 0) with hs0
  set s1 := Real.sin (α 1) with hs1
  set s2 := Real.sin (α 2) with hs2
  have p0 : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi a0 (hlt 0)
  have p1 : 0 < s1 := Real.sin_pos_of_pos_of_lt_pi a1 (hlt 1)
  have p2 : 0 < s2 := Real.sin_pos_of_pos_of_lt_pi a2 (hlt 2)
  have q0 : s0 ^ 2 + c0 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have q1 : s1 ^ 2 + c1 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have q2 : s2 ^ 2 + c2 ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  -- the hyperbolic condition, at two vertices
  have K0 : s1 * s2 < c0 + c1 * c2 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi a0.le (by linarith : π - (α 1 + α 2) ≤ π)
      (by linarith : α 0 < π - (α 1 + α 2))
    rw [Real.cos_pi_sub, Real.cos_add] at h
    linarith
  have K1 : s0 * s2 < c1 + c0 * c2 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi a1.le (by linarith : π - (α 0 + α 2) ≤ π)
      (by linarith : α 1 < π - (α 0 + α 2))
    rw [Real.cos_pi_sub, Real.cos_add] at h
    linarith
  set p := -(c0 + c1 * c2) / s2 with hp
  have hp' : p * s2 = -(c0 + c1 * c2) := by rw [hp]; field_simp
  have hpneg : p < 0 := by
    rw [hp]; exact div_neg_of_neg_of_pos (by nlinarith [mul_pos p1 p2]) p2
  have hq : 0 < c1 ^ 2 + p ^ 2 - 1 := by
    have h1 : (s1 * s2) ^ 2 < (c0 + c1 * c2) ^ 2 :=
      pow_lt_pow_left₀ K0 (mul_pos p1 p2).le two_ne_zero
    have h2 : (p * s2) ^ 2 = (c0 + c1 * c2) ^ 2 := by rw [hp']; ring
    nlinarith [sq_nonneg p, sq_pos_of_pos p2]
  set t3 := -√(c1 ^ 2 + p ^ 2 - 1) with ht3
  have ht3neg : t3 < 0 := neg_lt_zero.2 (Real.sqrt_pos.2 hq)
  have ht3sq : t3 ^ 2 = c1 ^ 2 + p ^ 2 - 1 := by rw [ht3, neg_sq, Real.sq_sqrt hq.le]
  set mm := p * c2 - c1 * s2 with hmm
  have hm' : mm * s2 = -(c0 * c2 + c1) := by
    rw [hmm]; linear_combination c2 * hp' - c1 * q2
  have hmneg : mm < 0 := by
    have : mm * s2 < 0 := by rw [hm']; nlinarith [mul_pos p0 p2]
    exact neg_of_mul_neg_left this p2.le
  have key : mm ^ 2 - t3 ^ 2 = s0 ^ 2 := by
    have : (mm ^ 2 - t3 ^ 2 - s0 ^ 2) * s2 ^ 2 = 0 := by
      rw [ht3sq]
      linear_combination (mm * s2 - (c0 * c2 + c1)) * hm' - (p * s2 - (c0 + c1 * c2)) * hp' +
        (c0 ^ 2 - c1 ^ 2) * q2 - s2 ^ 2 * q0
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd h (pow_ne_zero 2 p2.ne')
  clear_value p t3 mm c0 c1 c2 s0 s1 s2
  subst hc0 hc1 hc2
  refine ⟨⟨α, ![mink3 0 1 0, mink3 0 (-Real.cos (α 2)) s2, mink3 t3 (-Real.cos (α 1)) p],
    ![mink3 (-mm / s0) (-t3 * s2 / s0) (-t3 * Real.cos (α 2) / s0), mink3 (-p / s1) 0 (-t3 / s1),
      mink3 1 0 0], hpos, hlt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro k; fin_cases k <;> simp [minkQ_coords]
    · linear_combination q2
    · linear_combination -ht3sq
  · intro i; fin_cases i <;> simp [minkB_coords]
    · linear_combination hp'
  · intro i; fin_cases i <;> simp [minkQ_coords]
    · field_simp
      linear_combination -key + t3 ^ 2 * q2
    · field_simp
      linear_combination ht3sq + q1
  · intro i; fin_cases i <;> simp
    · exact div_pos (neg_pos.2 hmneg) p0
    · exact div_pos (neg_pos.2 hpneg) p1
  · intro i; fin_cases i <;> simp [minkB_coords]
    · ring
    · ring
  · intro i; fin_cases i <;> simp [minkB_coords]
    · field_simp; rw [hmm]; ring
  · intro i; fin_cases i <;> simp [minkB_coords]
    · exact div_pos (by nlinarith) p0
    · exact mul_pos p2 (div_pos (neg_pos.2 ht3neg) p1)
    · linarith
  · have e : vol3 (mink3 0 1 0) (mink3 0 (-Real.cos (α 2)) s2) (mink3 t3 (-Real.cos (α 1)) p) =
        s2 * t3 := by
      rw [vol3_eq]; simp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [e]
    exact mul_neg_of_pos_of_neg p2 ht3neg

/-- **The angles of the hyperbolic triangles**: exactly the positive triples of sum `< π`. -/
theorem exists_hypTriangle_iff (α : Fin 3 → ℝ) :
    (∃ t : HypTriangle, t.α = α) ↔ (∀ i, 0 < α i) ∧ α 0 + α 1 + α 2 < π := by
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.α_pos, t.angle_sum_lt_pi⟩
  · rintro ⟨h1, h2⟩
    exact exists_hypTriangle α h1 h2

/-- Instance: the equilateral triangle of angles `π/4`. -/
theorem exists_hypTriangle_pi_div_four : ∃ t : HypTriangle, t.α = fun _ => π / 4 :=
  exists_hypTriangle _ (fun _ => by positivity) (by linarith [Real.pi_pos])

/-- Instance: the `(2, 3, 7)` triangle, angles `π/2, π/3, π/7`. -/
theorem exists_hypTriangle_two_three_seven : ∃ t : HypTriangle, t.α = ![π / 2, π / 3, π / 7] :=
  exists_hypTriangle _ (fun i => by fin_cases i <;> simp <;> positivity)
    (by simp; linarith [Real.pi_pos])

/-- The necessity: no hyperbolic triangle has angle sum `≥ π`. -/
theorem hypTriangle_angles_of_pi_le (α : Fin 3 → ℝ) (h : π ≤ α 0 + α 1 + α 2) :
    ¬ ∃ t : HypTriangle, t.α = α := by
  rintro ⟨t, rfl⟩
  exact absurd t.angle_sum_lt_pi (not_lt.2 h)

end Triangle

end GX
