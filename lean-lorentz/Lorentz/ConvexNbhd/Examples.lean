import Lorentz.ConvexNbhd.Manifold

/-!
# Convex sets of Minkowski space and of a conformally flat metric

* `minkowski_isConvexNormal`: in Minkowski space `ℝ × F` every convex open set is convex for the
  geodesics, with `w x y = y - x`.
* `conformalMinkowski_isConvexNormal`: for `e^{2x} (-dt² + dx²)` on `ℝ × ℝ`, an open set `V` is convex for
  the geodesics when its image by `conformalNullMap (t, x) = (e^{x + t}, e^{x - t})` is convex, with an explicit
  `w` (`conformalVel`); in particular the whole space is (`conformalMinkowski_isConvexNormal_univ`),
  although `exp` is not defined on all of `TM` there.
* `exists_isConvexNormal_curved`: the theorem for `e^{2x²} (-dt² + dx²)`, a curved metric.
* `conformalMinkowski_not_isConvexNormal`: for this metric the half-plane `{x < 0}`, a convex set of the
  coordinates, is **not** convex for the geodesics. So Whitehead's theorem has to take small balls.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` a Hilbert space | ✓ carried, as for `minkowski_exp` |

## SCOPE (disclosed)

* The metric `e^{2x} (-dt² + dx²)` is flat (`Lorentz/Exp/Examples.lean`): it tests `Γ ≠ 0`, not curvature.
* That `e^{2x²} (-dt² + dx²)` is curved is a remark here. The curvature is defined in `Lorentz/Ricci/`, where the Ricci tensor of
  `e^{x²} (-dt² + dx²)` is computed (`curvedPlane_ricci`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- **Every convex open set of Minkowski space is convex for the geodesics**, `w x y = y - x`. -/
theorem minkowski_isConvexNormal (m : ℕ∞ω) {V : Set (ℝ × F)} (hV : IsOpen V) (hc : Convex ℝ V) :
    (minkowski F).IsConvexNormal m V (fun x y : ℝ × F ↦ (y - x : ℝ × F)) where
  isOpen := hV
  exp_eq x _ y _ := by
    obtain ⟨h1, h2⟩ := minkowski_exp x (y - x)
    exact ⟨h1, h2.trans (add_sub_cancel _ _)⟩
  exp_smul_mem x hx y hy t ht := by
    have h := (minkowski_exp x (t • (y - x))).2
    have h1 := hc.add_smul_sub_mem hx hy ht
    rw [← h] at h1
    exact h1
  velocity_eq γ hγ _ := by
    obtain ⟨a, b, hab⟩ := (minkowski_isGeodesicOn_iff ordConnected_Icc).1 hγ
    have h1 : HasDerivWithinAt γ b (Icc 0 1) 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a).hasDerivWithinAt (s := Icc 0 1)
      rw [one_smul] at h
      exact h.congr_of_mem hab (by simp)
    refine (Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one 0 (by simp))
      h1.hasFDerivWithinAt.hasMFDerivWithinAt).trans ?_
    rw [hab 0 (by simp), hab 1 (by simp)]
    simp
  contMDiffOn := contMDiffOn_tangent_of_contDiffOn (contDiff_snd.sub contDiff_fst).contDiffOn
  exists_normal x _ := by
    refine ⟨(Homeomorph.addLeft x).toOpenPartialHomeomorph, mem_univ _, ?_,
      fun v _ ↦ (minkowski_exp x v).2, fun v _ ↦ (minkowski_exp x v).1, subset_univ _,
      fun y _ ↦ ?_, ?_, ?_⟩
    · exact convex_univ.starConvex (mem_univ _)
    · change -x + y = y - x
      abel
    · exact (contDiff_const.add contDiff_id).contDiffOn.contMDiffOn
    · exact (contDiff_const.add contDiff_id).contDiffOn.contMDiffOn

end Minkowski

section Conformal

/-- The map `(t, x) ↦ (e^{x + t}, e^{x - t})`. In these coordinates `X ± T` the metric `e^{2x} (-dt² + dx²)`
is `d(X + T) d(X - T)` and its geodesics are the affine lines. -/
def conformalNullMap (p : ℝ × ℝ) : ℝ × ℝ := (Real.exp (p.2 + p.1), Real.exp (p.2 - p.1))

theorem conformalNullMap_injective : Function.Injective conformalNullMap := fun p q h ↦ by
  have h1 := Real.exp_injective (congrArg Prod.fst h)
  have h2 := Real.exp_injective (congrArg Prod.snd h)
  exact Prod.ext (by linarith) (by linarith)

/-- The initial velocity of the geodesic from `p` to `q` for `e^{2x} (-dt² + dx²)`. -/
def conformalVel (p q : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.exp (q.2 + q.1 - (p.2 + p.1)) - Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2,
    (Real.exp (q.2 + q.1 - (p.2 + p.1)) + Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2 - 1)

local notation "gR" => conformalMinkowski ℝ Prod.snd continuous_snd

theorem conformalMinkowski_snd_isCkMetric (n : ℕ∞ω) : (gR).IsCkMetric n :=
  conformalMinkowski_isCkMetric _ contDiff_snd

/-- The geodesic equation of `e^{2x} (-dt² + dx²)`, for the velocity of the curve. -/
theorem conformalMinkowski_isGeodesicOn_iff {γ : ℝ → ℝ × ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    (gR).IsGeodesicOn γ J ↔ ∃ v : ℝ → ℝ × ℝ, ∀ t ∈ J, HasDerivWithinAt γ (v t) J t ∧
      HasDerivWithinAt v (-(2 * (v t).1 * (v t).2, (v t).1 ^ 2 + (v t).2 ^ 2)) J t := by
  rw [Metric.isGeodesicOn_iff_isGeodesicIn (conformalMinkowski_snd_isCkMetric 1)
    (refl_mem_maximalAtlas 2) hJ fun _ _ ↦ mem_univ _]
  constructor
  · rintro ⟨-, v, hv⟩
    refine ⟨v, fun t ht ↦ ?_⟩
    have h := Metric.isIntegralCurveOn_sprayIn_iff.1 hv t ht
    rw [conformalMinkowski_christoffelIn_self] at h
    exact h
  · rintro ⟨v, hv⟩
    refine ⟨fun _ _ ↦ mem_univ _, v, Metric.isIntegralCurveOn_sprayIn_iff.2 fun t ht ↦ ?_⟩
    rw [conformalMinkowski_christoffelIn_self]
    exact hv t ht

/-- The exponential map at any point: the metric at `p + q` is a constant multiple of the one at `q`, so
the translations preserve the geodesics. -/
theorem conformalMinkowski_exp_apply (p : ℝ × ℝ) {u w : ℝ} (h1 : 0 < 1 + (w + u))
    (h2 : 0 < 1 + (w - u)) :
    (⟨p, (u, w)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (gR).expDomain ∧
      (gR).exp ⟨p, (u, w)⟩ = p + ((Real.log (1 + (w + u)) - Real.log (1 + (w - u))) / 2,
          (Real.log (1 + (w + u)) + Real.log (1 + (w - u))) / 2) := by
  obtain ⟨h3, h4⟩ := conformalMinkowski_exp h1 h2
  obtain ⟨γ, hγ, h5, h6⟩ := Metric.exists_exp_eq h3
  rw [h4] at h6
  have h0 : γ 0 = (0, 0) := congrArg (fun q : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ↦ q.1) h5
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 := uniqueDiffOn_Icc_zero_one 0 (by simp)
  obtain ⟨v, hv⟩ := (conformalMinkowski_isGeodesicOn_iff uniqueDiffOn_Icc_zero_one).1 hγ
  have h7 : v 0 = (u, w) := by
    have h8 := Metric.velocityOn_of_hasMFDerivWithinAt hu
      (hv 0 (by simp)).1.hasFDerivWithinAt.hasMFDerivWithinAt
    rw [← h8]
    exact eq_of_heq (TotalSpace.mk.inj h5).2
  have hγ' : (gR).IsGeodesicOn (fun t ↦ p + γ t) (Icc 0 1) :=
    (conformalMinkowski_isGeodesicOn_iff uniqueDiffOn_Icc_zero_one).2
      ⟨v, fun t ht ↦ ⟨(hv t ht).1.const_add p, (hv t ht).2⟩⟩
  have h8 : (Metric.velocityOn (E := ℝ × ℝ) (fun t ↦ p + γ t) (Icc 0 1) 0 : ℝ × ℝ) = (u, w) := by
    rw [← h7]
    exact Metric.velocityOn_of_hasMFDerivWithinAt hu
      ((hv 0 (by simp)).1.const_add p).hasFDerivWithinAt.hasMFDerivWithinAt
  have h9 := hγ'.exp_eq (conformalMinkowski_snd_isCkMetric 2)
  have h10 : ∀ r : ℝ × ℝ, r = p → (⟨r, (u, w)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = ⟨p, (u, w)⟩ := by
    rintro r rfl; rfl
  rw [h8, h10 _ (by rw [h0]; exact add_zero p), ← h6] at h9
  exact h9

/-- `exp (p, t w (p, q))` is the point whose image by `conformalNullMap` is `(1 - t) conformalNullMap p + t conformalNullMap q`. -/
theorem conformalMinkowski_exp_smul_vel (p q : ℝ × ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (⟨p, t • conformalVel p q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (gR).expDomain ∧
      conformalNullMap ((gR).exp ⟨p, t • conformalVel p q⟩) = (1 - t) • conformalNullMap p + t • conformalNullMap q := by
  have hpos : ∀ a : ℝ, 0 < 1 + t * (Real.exp a - 1) := fun a ↦ by
    have h0 := Real.exp_pos a
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h h0, ht.2]
  have h1 := hpos (q.2 + q.1 - (p.2 + p.1))
  have h2 := hpos (q.2 - q.1 - (p.2 - p.1))
  have h3 : (t * ((Real.exp (q.2 + q.1 - (p.2 + p.1)) + Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2 - 1)) +
      t * ((Real.exp (q.2 + q.1 - (p.2 + p.1)) - Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2) =
      t * (Real.exp (q.2 + q.1 - (p.2 + p.1)) - 1) := by ring
  have h4 : (t * ((Real.exp (q.2 + q.1 - (p.2 + p.1)) + Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2 - 1)) -
      t * ((Real.exp (q.2 + q.1 - (p.2 + p.1)) - Real.exp (q.2 - q.1 - (p.2 - p.1))) / 2) =
      t * (Real.exp (q.2 - q.1 - (p.2 - p.1)) - 1) := by ring
  have h5 := conformalMinkowski_exp_apply p (by rw [h3]; exact h1) (by rw [h4]; exact h2)
  rw [h3, h4] at h5
  refine ⟨h5.1, ?_⟩
  have h6 : (gR).exp ⟨p, t • conformalVel p q⟩ = _ := h5.2
  rw [h6]
  ext
  · change Real.exp (p.2 + _ + (p.1 + _)) =
      (1 - t) * Real.exp (p.2 + p.1) + t * Real.exp (q.2 + q.1)
    rw [show ∀ a b : ℝ, p.2 + (a + b) / 2 + (p.1 + (a - b) / 2) = p.2 + p.1 + a by intros; ring,
      Real.exp_add, Real.exp_log h1, Real.exp_sub (q.2 + q.1)]
    have hP := (Real.exp_pos (p.2 + p.1)).ne'
    generalize Real.exp (p.2 + p.1) = P at hP ⊢
    field_simp
    ring
  · change Real.exp (p.2 + _ - (p.1 + _)) =
      (1 - t) * Real.exp (p.2 - p.1) + t * Real.exp (q.2 - q.1)
    rw [show ∀ a b : ℝ, p.2 + (a + b) / 2 - (p.1 + (a - b) / 2) = p.2 - p.1 + b by intros; ring,
      Real.exp_add, Real.exp_log h2, Real.exp_sub (q.2 - q.1)]
    have hP := (Real.exp_pos (p.2 - p.1)).ne'
    generalize Real.exp (p.2 - p.1) = P at hP ⊢
    field_simp
    ring

theorem conformalMinkowski_exp_vel (p q : ℝ × ℝ) :
    (⟨p, conformalVel p q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (gR).expDomain ∧
      (gR).exp ⟨p, conformalVel p q⟩ = q := by
  have h := conformalMinkowski_exp_smul_vel p q (t := 1) (by simp)
  rw [one_smul, sub_self, zero_smul, zero_add, one_smul] at h
  exact ⟨h.1, conformalNullMap_injective h.2⟩

/-- Along a geodesic `e^{x ± t}` is affine, so its initial velocity is `conformalVel`. -/
theorem conformalMinkowski_velocityOn {γ : ℝ → ℝ × ℝ} (hγ : (gR).IsGeodesicOn γ (Icc 0 1)) :
    (Metric.velocityOn (E := ℝ × ℝ) γ (Icc 0 1) 0 : ℝ × ℝ) = conformalVel (γ 0) (γ 1) := by
  obtain ⟨v, hv⟩ := (conformalMinkowski_isGeodesicOn_iff uniqueDiffOn_Icc_zero_one).1 hγ
  have key : ∀ (a b : ℝ → ℝ), (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt a (b t) (Icc 0 1) t) →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt b (-(b t) ^ 2) (Icc 0 1) t) →
      b 0 = Real.exp (a 1 - a 0) - 1 := by
    intro a b ha hb
    have h1 : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (a t) * b t = Real.exp (a 0) * b 0 := fun t ht ↦
      eq_of_hasDerivWithinAt_zero (c := fun s ↦ Real.exp (a s) * b s) (convex_Icc 0 1).ordConnected
        (fun s hs ↦ (((ha s hs).exp).mul (hb s hs)).congr_deriv (by ring)) ht (by simp)
    have h2 : Real.exp (a 1) - 1 * (Real.exp (a 0) * b 0) =
        Real.exp (a 0) - 0 * (Real.exp (a 0) * b 0) :=
      eq_of_hasDerivWithinAt_zero (c := fun s ↦ Real.exp (a s) - s * (Real.exp (a 0) * b 0))
        (convex_Icc 0 1).ordConnected (fun s hs ↦ ((ha s hs).exp.sub
          ((hasDerivAt_id s).mul_const (Real.exp (a 0) * b 0)).hasDerivWithinAt).congr_deriv
            (by rw [h1 s hs]; ring)) (by simp) (by simp)
    rw [Real.exp_sub]
    have := Real.exp_pos (a 0)
    field_simp
    linarith
  have hγ1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).1) (v t).1 (Icc 0 1) t :=
    fun t ht ↦ (hv t ht).1.fst
  have hγ2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (γ t).2) (v t).2 (Icc 0 1) t :=
    fun t ht ↦ (hv t ht).1.snd
  have hv1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (v t).1) (-(2 * (v t).1 * (v t).2))
    (Icc 0 1) t := fun t ht ↦ (hv t ht).2.fst
  have hv2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t ↦ (v t).2) (-((v t).1 ^ 2 + (v t).2 ^ 2))
    (Icc 0 1) t := fun t ht ↦ (hv t ht).2.snd
  have h1 : (v 0).2 + (v 0).1 = Real.exp ((γ 1).2 + (γ 1).1 - ((γ 0).2 + (γ 0).1)) - 1 :=
    key (fun t ↦ (γ t).2 + (γ t).1) (fun t ↦ (v t).2 + (v t).1)
      (fun t ht ↦ (hγ2 t ht).add (hγ1 t ht))
      (fun t ht ↦ ((hv2 t ht).add (hv1 t ht)).congr_deriv (by ring))
  have h2 : (v 0).2 - (v 0).1 = Real.exp ((γ 1).2 - (γ 1).1 - ((γ 0).2 - (γ 0).1)) - 1 :=
    key (fun t ↦ (γ t).2 - (γ t).1) (fun t ↦ (v t).2 - (v t).1)
      (fun t ht ↦ (hγ2 t ht).sub (hγ1 t ht))
      (fun t ht ↦ ((hv2 t ht).sub (hv1 t ht)).congr_deriv (by ring))
  refine (Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc_zero_one 0 (by simp))
    (hv 0 (by simp)).1.hasFDerivWithinAt.hasMFDerivWithinAt).trans ?_
  refine Prod.ext (?_ : (v 0).1 = _) (?_ : (v 0).2 = _)
  · simp only [conformalVel]; linarith
  · simp only [conformalVel]; linarith

theorem contDiff_conformalVel {m : ℕ∞ω} : ContDiff ℝ m fun p : (ℝ × ℝ) × ℝ × ℝ ↦
    conformalVel p.1 p.2 := by
  unfold conformalVel
  fun_prop

/-- **The convex sets of `e^{2x} (-dt² + dx²)`**: an open `V` is convex for the geodesics when its image by
`conformalNullMap` is a convex set of `ℝ × ℝ`. -/
theorem conformalMinkowski_isConvexNormal (m : ℕ∞ω) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hc : Convex ℝ (conformalNullMap '' V)) : (gR).IsConvexNormal m V conformalVel where
  isOpen := hV
  exp_eq p _ q _ := conformalMinkowski_exp_vel p q
  exp_smul_mem p hp q hq t ht := by
    obtain ⟨r, hr, h1⟩ := hc (mem_image_of_mem _ hp) (mem_image_of_mem _ hq) (sub_nonneg.2 ht.2) ht.1
      (sub_add_cancel 1 t)
    rw [← (conformalMinkowski_exp_smul_vel p q ht).2] at h1
    exact conformalNullMap_injective h1 ▸ hr
  velocity_eq γ hγ _ := conformalMinkowski_velocityOn hγ
  contMDiffOn := contMDiffOn_tangent_of_contDiffOn contDiff_conformalVel.contDiffOn
  exists_normal p _ := by
    set f : ℝ × ℝ → ℝ × ℝ := fun v ↦
      p + ((Real.log (1 + (v.2 + v.1)) - Real.log (1 + (v.2 - v.1))) / 2,
        (Real.log (1 + (v.2 + v.1)) + Real.log (1 + (v.2 - v.1))) / 2) with hf
    set S : Set (ℝ × ℝ) := {v | 0 < 1 + (v.2 + v.1) ∧ 0 < 1 + (v.2 - v.1)} with hS
    have hfS : ContDiffOn ℝ ω f S := by
      have h1 : ContDiffOn ℝ ω (fun v : ℝ × ℝ ↦ Real.log (1 + (v.2 + v.1))) S :=
        (by fun_prop : ContDiff ℝ ω fun v : ℝ × ℝ ↦ 1 + (v.2 + v.1)).contDiffOn.log
          fun v hv ↦ hv.1.ne'
      have h2 : ContDiffOn ℝ ω (fun v : ℝ × ℝ ↦ Real.log (1 + (v.2 - v.1))) S :=
        (by fun_prop : ContDiff ℝ ω fun v : ℝ × ℝ ↦ 1 + (v.2 - v.1)).contDiffOn.log
          fun v hv ↦ hv.2.ne'
      exact contDiffOn_const.add (((h1.sub h2).div_const 2).prodMk ((h1.add h2).div_const 2))
    have hvel : ContDiff ℝ ω (conformalVel p) :=
      contDiff_conformalVel.comp (contDiff_const.prodMk contDiff_id)
    have hmem : ∀ q, conformalVel p q ∈ S := fun q ↦ by
      constructor
      · have := Real.exp_pos (q.2 + q.1 - (p.2 + p.1))
        simp only [conformalVel]; linarith
      · have := Real.exp_pos (q.2 - q.1 - (p.2 - p.1))
        simp only [conformalVel]; linarith
    have hE : ∀ v ∈ S, (⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) ∈ (gR).expDomain ∧
        (gR).exp ⟨p, v⟩ = f v := fun v hv ↦ conformalMinkowski_exp_apply p hv.1 hv.2
    refine ⟨{ toFun := f, invFun := conformalVel p, source := S, target := univ
              map_source' := fun _ _ ↦ mem_univ _
              map_target' := fun q _ ↦ hmem q
              left_inv' := fun v hv ↦ ?_
              right_inv' := fun q _ ↦ ?_
              open_source := ?_
              open_target := isOpen_univ
              continuousOn_toFun := hfS.continuousOn
              continuousOn_invFun := hvel.continuous.continuousOn }, ?_, ?_, fun v hv ↦ (hE v hv).2,
      fun v hv ↦ (hE v hv).1, subset_univ _, fun _ _ ↦ rfl, (hfS.of_le le_top).contMDiffOn,
      (hvel.of_le le_top).contDiffOn.contMDiffOn⟩
    · have h1 : ∀ a b : ℝ, p.2 + (a + b) / 2 + (p.1 + (a - b) / 2) - (p.2 + p.1) = a := by
        intros; ring
      have h2 : ∀ a b : ℝ, p.2 + (a + b) / 2 - (p.1 + (a - b) / 2) - (p.2 - p.1) = b := by
        intros; ring
      simp only [conformalVel, hf, Prod.fst_add, Prod.snd_add, h1, h2, Real.exp_log hv.1,
        Real.exp_log hv.2]
      ext
      · simp only; ring
      · simp only; ring
    · rw [← (hE _ (hmem q)).2]
      exact (conformalMinkowski_exp_vel p q).2
    · exact (isOpen_lt continuous_const
        (by fun_prop : Continuous fun v : ℝ × ℝ ↦ 1 + (v.2 + v.1))).inter
        (isOpen_lt continuous_const (by fun_prop : Continuous fun v : ℝ × ℝ ↦ 1 + (v.2 - v.1)))
    · change (0 : ℝ × ℝ) ∈ S
      simp [hS]
    · change StarConvex ℝ 0 S
      rw [starConvex_zero_iff]
      intro v hv t ht0 ht1
      simp only [hS, mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv ⊢
      constructor
      · nlinarith [mul_nonneg ht0 hv.1.le]
      · nlinarith [mul_nonneg ht0 hv.2.le]

theorem conformalNullMap_image_univ : conformalNullMap '' univ = Ioi 0 ×ˢ Ioi 0 := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨p, -, hp⟩
    rw [← hp]
    exact ⟨Real.exp_pos _, Real.exp_pos _⟩
  · rintro ⟨ha, hb⟩
    refine ⟨((Real.log a - Real.log b) / 2, (Real.log a + Real.log b) / 2), mem_univ _, ?_⟩
    ext
    · simp only [conformalNullMap]
      rw [show (Real.log a + Real.log b) / 2 + (Real.log a - Real.log b) / 2 = Real.log a by ring,
        Real.exp_log ha]
    · simp only [conformalNullMap]
      rw [show (Real.log a + Real.log b) / 2 - (Real.log a - Real.log b) / 2 = Real.log b by ring,
        Real.exp_log hb]

/-- **The whole space is convex for `e^{2x} (-dt² + dx²)`**: any two points are joined by exactly one
geodesic. But the space is not complete for the geodesics (`conformalMinkowski_notMem_expDomain`). -/
theorem conformalMinkowski_isConvexNormal_univ (m : ℕ∞ω) :
    (gR).IsConvexNormal m univ conformalVel :=
  conformalMinkowski_isConvexNormal m isOpen_univ (by
    rw [conformalNullMap_image_univ]; exact (convex_Ioi 0).prod (convex_Ioi 0))

/-- **A convex set of the coordinates that is not convex for the geodesics**: `{x < 0}`, for
`e^{2x} (-dt² + dx²)`. The geodesic from `(-1, -1/4)` to `(1, -1/4)` crosses `x = 0`. -/
theorem conformalMinkowski_not_isConvexNormal (m : ℕ∞ω)
    (w : ∀ x : ℝ × ℝ, ℝ × ℝ → TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    ¬ (gR).IsConvexNormal m {p | p.2 < 0} w := fun h ↦ by
  have hp : ((-1, -1 / 4) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 < 0} := by norm_num
  have hq : ((1, -1 / 4) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 < 0} := by norm_num
  obtain ⟨γ, ⟨h1, h2, h3, h4⟩, -⟩ := h.existsUnique (conformalMinkowski_snd_isCkMetric 2) hp hq
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h5 := (conformalMinkowski_isConvexNormal_univ m).eq_exp (conformalMinkowski_snd_isCkMetric 2)
    h1 (fun _ _ ↦ mem_univ _) ht
  have h6 : conformalNullMap (γ (1 / 2)) = (1 - 1 / 2 : ℝ) • conformalNullMap (γ 0) + (1 / 2 : ℝ) • conformalNullMap (γ 1) := by
    rw [h5]; exact (conformalMinkowski_exp_smul_vel (γ 0) (γ 1) ht).2
  rw [h3, h4] at h6
  have h7 := congrArg Prod.fst h6
  have h8 := congrArg Prod.snd h6
  simp only [conformalNullMap, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h7 h8
  norm_num at h7 h8
  have h9 : (γ (1 / 2)).2 < 0 := h2 ht
  have h10 : Real.exp ((γ (1 / 2)).2 + (γ (1 / 2)).1) * Real.exp ((γ (1 / 2)).2 - (γ (1 / 2)).1) < 1 := by
    rw [← Real.exp_add]
    have h13 := Real.exp_lt_exp.2 (show (γ (1 / 2)).2 + (γ (1 / 2)).1 + ((γ (1 / 2)).2 - (γ (1 / 2)).1) < 0
      by linarith)
    rwa [Real.exp_zero] at h13
  have h11 := Real.quadratic_le_exp_of_nonneg (x := 3 / 4) (by norm_num)
  have h12 := Real.exp_pos (-5 / 4 : ℝ)
  norm_num at h7 h8 h10 h11 h12
  rw [h7, h8] at h10
  nlinarith

/-- **A curved instance**, `e^{2x²} (-dt² + dx²)`: here `f = x²` has `f_xx - f_tt = 2 ≠ 0`, and the scalar
curvature is a non-zero multiple of `e^{-2f} (f_xx - f_tt)`. -/
theorem exists_isConvexNormal_curved (x₀ : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 x₀) :
    ∃ V ⊆ U, x₀ ∈ V ∧ IsConnected V ∧ ∃ w, (conformalMinkowski ℝ (fun p ↦ p.2 ^ 2)
      (by fun_prop)).IsConvexNormal ∞ V w :=
  Metric.exists_isConvexNormal (m := ⊤) (by simp) (n := ω) (k := ω) le_top le_top
    (conformalMinkowski_isCkMetric _ (by fun_prop)) hU

end Conformal

end Lorentz
