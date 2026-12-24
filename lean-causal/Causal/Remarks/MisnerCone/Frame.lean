import Causal.Remarks.MisnerCone.Regular
import Causal.Flat.Cla.G9

/-!
# Timelike half-planes with a spacelike edge, and the isometries fixing the edge

**No label is certified here**; used in `Causal.Remarks.MisnerCone.Thesis`.

* `exists_lorentz_frame`: an orthonormal pair (future timelike, spacelike) is the image of `∂_t`,
  `∂_{x₂}` by an element of `SO₀(1,2)`.
* `exists_eq_axisBoost`: the elements of `SO₀(1,2)` fixing `∂_{x₂}` are the boosts of the plane
  `(t, x₁)`.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology
open scoped Real

namespace Misner

open E0 (nullToMink)

/-- The vector of Minkowski space with coordinates `(t, x₁, x₂)`. -/
noncomputable def vec (t x y : ℝ) : Minkowski 2 := (t, WithLp.toLp 2 ![x, y])

@[simp] theorem vec_fst (t x y : ℝ) : (vec t x y).1 = t := rfl
@[simp] theorem vec_snd_zero (t x y : ℝ) : (vec t x y).2 0 = x := rfl
@[simp] theorem vec_snd_one (t x y : ℝ) : (vec t x y).2 1 = y := rfl

theorem vec_eta (m : Minkowski 2) : vec m.1 (m.2 0) (m.2 1) = m := by
  refine Prod.ext rfl ?_
  ext i; fin_cases i <;> rfl

theorem mink_ext {m n : Minkowski 2} (h : m.1 = n.1) (h0 : m.2 0 = n.2 0) (h1 : m.2 1 = n.2 1) :
    m = n := by
  rw [← vec_eta m, ← vec_eta n, h, h0, h1]

theorem minkQ_coord (m : Minkowski 2) :
    Flat.minkQ m = -m.1 ^ 2 + m.2 0 ^ 2 + m.2 1 ^ 2 :=
  Flat.minkQ_two m

theorem minkB_coord (m n : Minkowski 2) :
    Flat.minkB m n = -(m.1 * n.1) + m.2 0 * n.2 0 + m.2 1 * n.2 1 := by
  simp only [Flat.minkB, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial];
      ring

theorem vec_add_smul (a b c : ℝ) (t x y t' x' y' t'' x'' y'' : ℝ) :
    a • vec t x y + b • vec t' x' y' + c • vec t'' x'' y'' =
      vec (a * t + b * t' + c * t'') (a * x + b * x' + c * x'') (a * y + b * y' + c * y'') :=
  mink_ext rfl (by simp) (by simp)

theorem nullToMink_eq_vec (R : ℝ × ℝ × ℝ) :
    nullToMink R = vec ((R.1 + R.2.1) / 2) ((R.1 - R.2.1) / 2) R.2.2 := rfl

/-- A linear map preserving `minkQ` is a linear equivalence. -/
noncomputable def equivOfMinkQ (A : Minkowski 2 →ₗ[ℝ] Minkowski 2)
    (hA : ∀ m, Flat.minkQ (A m) = Flat.minkQ m) : Minkowski 2 ≃ₗ[ℝ] Minkowski 2 :=
  LinearMap.equivOfDetNeZero A fun h0 => by
    have h := Flat.det_sq_of_minkQ hA
    rw [h0] at h; norm_num at h

theorem equivOfMinkQ_apply (A : Minkowski 2 →ₗ[ℝ] Minkowski 2)
    (hA : ∀ m, Flat.minkQ (A m) = Flat.minkQ m) (m : Minkowski 2) : equivOfMinkQ A hA m = A m :=
        rfl

/-- **A unit future timelike vector and a unit spacelike vector orthogonal to it are the images of
`∂_t` and `∂_{x₂}` by an element of `SO₀(1, 2)`.** -/
theorem exists_lorentz_frame {u v : Minkowski 2} (hu : Flat.minkQ u = -1) (hu0 : 0 < u.1)
    (hv : Flat.minkQ v = 1) (huv : Flat.minkB u v = 0) :
    ∃ A : Minkowski 2 ≃ₗ[ℝ] Minkowski 2, A ∈ Flat.lorentz 2 ∧ A (vec 1 0 0) = u ∧
      A (vec 0 0 1) = v := by
  -- the cross product
  set w : Minkowski 2 := vec (-(u.2 0 * v.2 1 - u.2 1 * v.2 0)) (-(u.1 * v.2 1 - u.2 1 * v.1))
    (u.1 * v.2 0 - u.2 0 * v.1) with hw
  rw [minkQ_coord] at hu hv
  rw [minkB_coord] at huv
  have hwQ : -w.1 ^ 2 + w.2 0 ^ 2 + w.2 1 ^ 2 = 1 := by
    simp only [hw, vec_fst, vec_snd_zero, vec_snd_one]
    linear_combination (-(-v.1 ^ 2 + v.2 0 ^ 2 + v.2 1 ^ 2)) * hu + hv +
      (-(u.1 * v.1) + u.2 0 * v.2 0 + u.2 1 * v.2 1) * huv
  have huw : -(u.1 * w.1) + u.2 0 * w.2 0 + u.2 1 * w.2 1 = 0 := by
    simp only [hw, vec_fst, vec_snd_zero, vec_snd_one]; ring
  have hvw : -(v.1 * w.1) + v.2 0 * w.2 0 + v.2 1 * w.2 1 = 0 := by
    simp only [hw, vec_fst, vec_snd_zero, vec_snd_one]; ring
  let A₀ : Minkowski 2 →ₗ[ℝ] Minkowski 2 :=
    { toFun := fun m => m.1 • u + m.2 0 • w + m.2 1 • v
      map_add' := fun m n => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul]; abel
      map_smul' := fun c m => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add] }
  have hA₀ : ∀ m, A₀ m = m.1 • u + m.2 0 • w + m.2 1 • v := fun _ => rfl
  have hQ : ∀ m, Flat.minkQ (A₀ m) = Flat.minkQ m := fun m => by
    rw [minkQ_coord, minkQ_coord, hA₀]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    linear_combination m.1 ^ 2 * hu + m.2 0 ^ 2 * hwQ + m.2 1 ^ 2 * hv +
      2 * m.1 * m.2 0 * huw + 2 * m.1 * m.2 1 * huv + 2 * m.2 0 * m.2 1 * hvw
  have he0 : A₀ (vec 1 0 0) = u := by rw [hA₀]; simp
  have he2 : A₀ (vec 0 0 1) = v := by rw [hA₀]; simp
  have ht : Flat.timeUnit 2 = vec 1 0 0 := mink_ext rfl (by simp [Flat.timeUnit])
    (by simp [Flat.timeUnit])
  rcases sq_eq_one_iff.1 (Flat.det_sq_of_minkQ hQ) with hd | hd
  · refine ⟨equivOfMinkQ A₀ hQ, Flat.mem_lorentz_of hQ ?_ hd, he0, he2⟩
    rw [equivOfMinkQ_apply, ht, he0]; exact hu0
  · have hr0 : Flat.Cla.spaceRefl 1 (vec 1 0 0) = vec 1 0 0 :=
      mink_ext rfl (by simp) (by
        show Flat.Cla.coordRefl 1 (vec 1 0 0).2 (Fin.succ 0) = _
        rw [Flat.Cla.coordRefl_apply_succ]; rfl)
    have hr2 : Flat.Cla.spaceRefl 1 (vec 0 0 1) = vec 0 0 1 :=
      mink_ext rfl (by simp) (by
        show Flat.Cla.coordRefl 1 (vec 0 0 1).2 (Fin.succ 0) = _
        rw [Flat.Cla.coordRefl_apply_succ]; rfl)
    refine ⟨(Flat.Cla.spaceRefl 1).trans (equivOfMinkQ A₀ hQ), Flat.mem_lorentz_of (fun m => ?_)
        ?_ ?_,
      ?_, ?_⟩
    · rw [LinearEquiv.trans_apply, equivOfMinkQ_apply, hQ, Flat.Cla.minkQ_spaceRefl]
    · rw [LinearEquiv.trans_apply, ht, hr0, equivOfMinkQ_apply, he0]; exact hu0
    · rw [LinearEquiv.coe_trans, LinearMap.det_comp, Flat.Cla.det_spaceRefl]
      have : LinearMap.det ((equivOfMinkQ A₀ hQ : Minkowski 2 ≃ₗ[ℝ] Minkowski 2) :
        Minkowski 2 →ₗ[ℝ] Minkowski 2) = -1 := hd
      rw [this]; norm_num
    · rw [LinearEquiv.trans_apply, hr0, equivOfMinkQ_apply, he0]
    · rw [LinearEquiv.trans_apply, hr2, equivOfMinkQ_apply, he2]

/-- **The elements of `SO₀(1, 2)` fixing `∂_{x₂}` are the boosts of the plane `(t, x₁)`.** -/
theorem exists_eq_axisBoost {B : Minkowski 2 ≃ₗ[ℝ] Minkowski 2} (hB : B ∈ Flat.lorentz 2)
    (h2 : B (vec 0 0 1) = vec 0 0 1) : ∃ s : ℝ, ∀ m, B m = Flat.axisBoost (d := 1) s m := by
  have hBB : ∀ m n, Flat.minkB (B m) (B n) = Flat.minkB m n := Flat.lorentz.minkB_apply hB
  set e := B (vec 1 0 0) with he
  have he2 : e.2 1 = 0 := by
    have h := hBB (vec 1 0 0) (vec 0 0 1)
    rw [h2, minkB_coord, minkB_coord] at h
    simpa using h
  have heQ : -e.1 ^ 2 + e.2 0 ^ 2 = -1 := by
    have h := Flat.lorentz.minkQ_apply hB (vec 1 0 0)
    rw [minkQ_coord, minkQ_coord, ← he, he2] at h
    simpa using h
  have ht : Flat.IsFutureTimelike (vec 1 0 0) := ⟨by simp, by rw [minkQ_coord]; simp⟩
  have he1 : 0 < e.1 := (Flat.lorentz.isFutureTimelike_apply hB ht).1
  set s := Real.arsinh (e.2 0) with hs
  have hsh : Real.sinh s = e.2 0 := Real.sinh_arsinh _
  have hch : Real.cosh s = e.1 := by
    refine (sq_eq_sq₀ (Real.cosh_pos s).le he1.le).1 ?_
    rw [Real.cosh_sq, hsh]; linarith
  -- the composite with the inverse boost fixes `∂_t` and `∂_{x₂}`
  set D : Minkowski 2 ≃ₗ[ℝ] Minkowski 2 := B.trans (Flat.axisBoost (d := 1) (-s)) with hD
  have hDm : D ∈ Flat.lorentz 2 := (Flat.lorentz 2).mul_mem (Flat.axisBoost_mem_lorentz (-s)) hB
  have hboost : ∀ (r : ℝ) (m : Minkowski 2), Flat.axisBoost (d := 1) r m =
      vec (Real.cosh r * m.1 + Real.sinh r * m.2 0) (Real.sinh r * m.1 + Real.cosh r * m.2 0)
        (m.2 1) := fun r m =>
    mink_ext rfl (Flat.axisBoostL_snd_zero r m) (Flat.axisBoostL_snd_succ r m 0)
  have hD0 : D (vec 1 0 0) = vec 1 0 0 := by
    rw [hD, LinearEquiv.trans_apply, ← he, hboost, he2, Real.cosh_neg, Real.sinh_neg, hsh, hch]
    refine mink_ext ?_ ?_ rfl
    · simp only [vec_fst]; linarith
    · simp only [vec_snd_zero]; ring
  have hD2 : D (vec 0 0 1) = vec 0 0 1 := by
    rw [hD, LinearEquiv.trans_apply, h2, hboost]
    refine mink_ext ?_ ?_ ?_ <;> simp
  have hDB : ∀ m n, Flat.minkB (D m) (D n) = Flat.minkB m n := Flat.lorentz.minkB_apply hDm
  set f := D (vec 0 1 0) with hf
  have hf0 : f.1 = 0 := by
    have h := hDB (vec 0 1 0) (vec 1 0 0)
    rw [hD0, minkB_coord, minkB_coord] at h
    simpa using h
  have hf2 : f.2 1 = 0 := by
    have h := hDB (vec 0 1 0) (vec 0 0 1)
    rw [hD2, minkB_coord, minkB_coord] at h
    simpa using h
  have hf1 : f.2 0 = 1 ∨ f.2 0 = -1 := by
    have h := Flat.lorentz.minkQ_apply hDm (vec 0 1 0)
    rw [minkQ_coord, minkQ_coord, ← hf, hf0, hf2] at h
    refine sq_eq_one_iff.1 ?_
    simpa using h
  have hdec : ∀ m : Minkowski 2, m = m.1 • vec 1 0 0 + m.2 0 • vec 0 1 0 + m.2 1 • vec 0 0 1 :=
    fun m => mink_ext (by simp) (by simp) (by simp)
  have hDe : ∀ m, D m = vec m.1 (m.2 0 * f.2 0) (m.2 1) := fun m => by
    conv_lhs => rw [hdec m]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hD0, hD2, ← hf]
    refine mink_ext ?_ ?_ ?_ <;> simp [hf0, hf2]
  have hf1' : f.2 0 = 1 := by
    refine hf1.resolve_right fun h => ?_
    have hrefl : (D : Minkowski 2 →ₗ[ℝ] Minkowski 2) = Flat.Cla.spaceReflL 1 := by
      refine LinearMap.ext fun m => ?_
      show D m = _
      rw [hDe, h]
      refine mink_ext rfl (by simp) ?_
      show m.2 1 = Flat.Cla.coordRefl 1 m.2 (Fin.succ 0)
      rw [Flat.Cla.coordRefl_apply_succ]; rfl
    have h1 := Flat.lorentz.det_eq_one hDm
    rw [hrefl] at h1
    have h2 := Flat.Cla.det_spaceRefl (n := 1)
    rw [show (Flat.Cla.spaceRefl 1 : Minkowski 2 →ₗ[ℝ] Minkowski 2) = Flat.Cla.spaceReflL 1 from
        rfl,
      h1] at h2
    norm_num at h2
  refine ⟨s, fun m => ?_⟩
  have h := hDe m
  rw [hf1', mul_one, vec_eta] at h
  have h' := congrArg (Flat.axisBoost (d := 1) s) h
  rw [hD, LinearEquiv.trans_apply] at h'
  rw [← h']
  show B m = Flat.axisBoostL s (Flat.axisBoostL (-s) (B m))
  rw [Flat.axisBoostL_add, add_neg_cancel, Flat.axisBoostL_zero]

end Misner

end Causal
