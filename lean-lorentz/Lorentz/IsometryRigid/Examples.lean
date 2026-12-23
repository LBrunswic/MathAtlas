import Lorentz.IsometryRigid.Rigid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Isometric maps of Minkowski space: instances of the rigidity, and what its hypotheses are for

Target T-loc-vacuum-rigid (`programme/roadmap.toml`). No label is marked; the lemma is in
`IsometryRigid/Rigid.lean`.

* `minkowski_isMorOn`: `x ↦ L x + a` is a morphism (`TimeOrientation.IsMorOn`) of Minkowski space
  `ℝ × F`, for `L` a linear isometry of the form with `L ∂_t` future-directed; the translations
  (`minkowski_translation_isMorOn`) and the boosts of the plane (`boost_isMorOn`) are instances.
* `minkowski_eqOn_of_eqOn`: a morphism on a connected open set which is such a map on a non-empty open
  subset is that map everywhere on it.
* `reflection_isMorOn_ne`: the identity and `(t, x) ↦ (t, -x)` are morphisms that agree at `0`, even on
  the whole time axis, and are different: **agreement of the differentials is needed** in Lemma 3.1.
* `timeAxis_hyperbola`: the time axis and `t ↦ (sinh t, cosh t - 1)`, from the timelike line to the
  Minkowski plane, are isometric, agree to first order at `0`, and are different: **the equality of the
  dimensions is needed**.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` finite-dimensional | ✓ carried in `minkowski_eqOn_of_eqOn` only |

## SCOPE (disclosed)

* That the target must be Hausdorff is not shown here on a Lorentzian manifold. The pinned lean-causal has
  it for causalities, on the line with a doubled half-line (`Causal.CBG.not_isRigidFor_branchingLine`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

section Affine

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The Poincaré maps that keep the future**: `x ↦ L x + a`, `L` a linear isometry of the Minkowski
form with `L ∂_t` future-directed, is a morphism on every open set, of every class. -/
theorem minkowski_isMorOn (L : (ℝ × F) →L[ℝ] (ℝ × F)) (a : ℝ × F)
    (hL : ∀ v w, minkowskiForm F (L v) (L w) = minkowskiForm F v w) (hT : 0 < (L (1, 0)).1)
    (n : ℕ∞ω) (W : Opens (ℝ × F)) :
    (minkowskiTime F).IsMorOn (minkowskiTime F) n W (fun x ↦ L x + a) := by
  have hd : ∀ x v : ℝ × F,
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun x ↦ L x + a) x v : ℝ × F) = L v := fun x v ↦ by
    rw [mfderiv_eq_fderiv, fderiv_add_const, L.fderiv]; rfl
  refine ⟨⟨(L.contDiff.add contDiff_const).contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩
  · change minkowskiForm F (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun x ↦ L x + a) x v : ℝ × F)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun x ↦ L x + a) x w : ℝ × F) = minkowskiForm F v w
    rw [hd, hd, hL]
  · change minkowskiForm F (1, 0)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun x ↦ L x + a) x ((1, 0) : ℝ × F) : ℝ × F) < 0
    rw [hd]
    simpa using hT

/-- A translation is a morphism. -/
theorem minkowski_translation_isMorOn (a : ℝ × F) (n : ℕ∞ω) (W : Opens (ℝ × F)) :
    (minkowskiTime F).IsMorOn (minkowskiTime F) n W (fun x ↦ x + a) :=
  minkowski_isMorOn (.id ℝ _) a (fun _ _ ↦ rfl) (by simp) n W

/-- **Rigidity in Minkowski space of finite dimension**: a morphism, of class C², on a connected open
set `V` which is a Poincaré map on some non-empty open subset is that Poincaré map on `V`. -/
theorem minkowski_eqOn_of_eqOn [FiniteDimensional ℝ F] (L : (ℝ × F) →L[ℝ] (ℝ × F)) (a : ℝ × F)
    (hL : ∀ v w, minkowskiForm F (L v) (L w) = minkowskiForm F v w) (hT : 0 < (L (1, 0)).1)
    {V O : Opens (ℝ × F)} (hV : IsConnected (V : Set (ℝ × F))) (hOV : O ≤ V)
    (hO : (O : Set (ℝ × F)).Nonempty) {f : ℝ × F → ℝ × F}
    (hf : (minkowskiTime F).IsMorOn (minkowskiTime F) 2 V f) (h : EqOn f (fun x ↦ L x + a) O) :
    EqOn f (fun x ↦ L x + a) V :=
  TimeOrientation.isRigidFor rfl (minkowski_isCkMetric F 2) (minkowski_isCkMetric F 2)
    (minkowskiTime F) (minkowskiTime F) le_rfl V hV f _ hf (minkowski_isMorOn L a hL hT 2 V) O hOV
    hO h

end Affine

section Plane

/-- The linear map `(t, x) ↦ (c t + s x, s t + c x)`. -/
def boost (c s : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (c • fst ℝ ℝ ℝ + s • snd ℝ ℝ ℝ).prod (s • fst ℝ ℝ ℝ + c • snd ℝ ℝ ℝ)

theorem boost_apply (c s : ℝ) (v : ℝ × ℝ) :
    boost c s v = (c * v.1 + s * v.2, s * v.1 + c * v.2) := rfl

/-- A boost, `c² - s² = 1` and `c > 0`, is a morphism of the Minkowski plane. -/
theorem boost_isMorOn {c s : ℝ} (h : c ^ 2 - s ^ 2 = 1) (hc : 0 < c) (n : ℕ∞ω)
    (W : Opens (ℝ × ℝ)) : (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) n W (boost c s) := by
  have h1 := minkowski_isMorOn (boost c s) 0 (fun v w ↦ ?_) (by simpa [boost] using hc) n W
  · simpa using h1
  · simp only [boost_apply, minkowskiForm_apply, RCLike.inner_apply, conj_trivial]
    linear_combination (v.2 * w.2 - v.1 * w.1) * h

/-- The reflection `(t, x) ↦ (t, -x)`. -/
def reflection : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (fst ℝ ℝ ℝ).prod (-snd ℝ ℝ ℝ)

/-- **Agreement at a point is not enough**: the identity and the reflection `(t, x) ↦ (t, -x)` are
morphisms of the Minkowski plane, equal at `0` (indeed on the whole time axis), not to first order,
and they are different. -/
theorem reflection_isMorOn_ne :
    (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) ω ⊤ id ∧
      (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) ω ⊤ reflection ∧
      (∀ t : ℝ, reflection (t, 0) = id (t, 0)) ∧
      ¬ FirstOrderEqAt (ℝ × ℝ) (ℝ × ℝ) reflection id 0 ∧ ⇑reflection ≠ id := by
  have hne : ⇑reflection ≠ id := fun h ↦ by
    have := congrArg Prod.snd (congrFun h (0, 1))
    norm_num [reflection] at this
  have hR : (minkowskiTime ℝ).IsMorOn (minkowskiTime ℝ) ω ⊤ reflection := by
    have h1 := minkowski_isMorOn reflection 0 (fun v w ↦ ?_) (by simp [reflection]) ω ⊤
    · simpa using h1
    · simp [reflection, minkowskiForm_apply]
  refine ⟨.id _ _ _, hR, fun t ↦ by simp [reflection], fun h ↦ hne ?_, hne⟩
  exact Metric.IsIsometricMap.eq_of_firstOrderEqAt rfl (minkowski_isCkMetric ℝ 2)
    (minkowski_isCkMetric ℝ 2) ⟨reflection.contDiff.contMDiff, fun x ↦ hR.val_mfderiv x trivial⟩
    ⟨contMDiff_id, fun x ↦ (TimeOrientation.IsMorOn.id (minkowskiTime ℝ) 1 ⊤).val_mfderiv x trivial⟩
    reflection.contDiff.contMDiff contMDiff_id h

/-- The hyperbola `t ↦ (sinh t, cosh t - 1)`, parametrised by proper time: a uniformly accelerated
observer. -/
def hyperbola (p : ℝ × PUnit.{1}) : ℝ × ℝ := (Real.sinh p.1, Real.cosh p.1 - 1)

/-- **The equality of the dimensions cannot be dropped from Lemma 3.1**: the time axis and the
hyperbola `t ↦ (sinh t, cosh t - 1)`, from the timelike line to the Minkowski plane, are analytic
isometric maps preserving the time orientation, agree to first order at `0`, and are different. -/
theorem timeAxis_hyperbola :
    (minkowskiTime PUnit.{1}).IsMorOn (minkowskiTime ℝ) ω ⊤ timeAxis ∧
      (minkowskiTime PUnit.{1}).IsMorOn (minkowskiTime ℝ) ω ⊤ hyperbola ∧
      FirstOrderEqAt (ℝ × PUnit.{1}) (ℝ × ℝ) timeAxis hyperbola 0 ∧ ⇑timeAxis ≠ hyperbola := by
  obtain ⟨h1, h2, -, -⟩ := timeAxis_isIsometricMap_not_isOpenEmbedding
  have hd : ∀ x v : ℝ × PUnit.{1}, (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) hyperbola x v : ℝ × ℝ) =
      (Real.cosh x.1 * v.1, Real.sinh x.1 * v.1) := fun x v ↦ by
    have h3 : HasFDerivAt hyperbola ((Real.cosh x.1 • fst ℝ ℝ PUnit.{1}).prod
        (Real.sinh x.1 • fst ℝ ℝ PUnit.{1})) x :=
      ((Real.hasDerivAt_sinh x.1).comp_hasFDerivAt x hasFDerivAt_fst).prodMk
        (((Real.hasDerivAt_cosh x.1).comp_hasFDerivAt x hasFDerivAt_fst).sub_const 1)
    rw [mfderiv_eq_fderiv, h3.fderiv]
    rfl
  have hc : ContDiff ℝ ω hyperbola :=
    (Real.contDiff_sinh.comp contDiff_fst).prodMk
      ((Real.contDiff_cosh.comp contDiff_fst).sub contDiff_const)
  refine ⟨⟨.of_isIsometricMap h1 timeAxis.contDiff.contMDiff ⊤, fun x _ ↦ h2 x⟩,
    ⟨⟨hc.contMDiff.contMDiffOn, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · change minkowskiForm ℝ (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) hyperbola x v : ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) hyperbola x w : ℝ × ℝ) = minkowskiForm PUnit v w
    rw [hd, hd, minkowskiForm_apply, minkowskiForm_apply]
    simp only [RCLike.inner_apply, conj_trivial, Subsingleton.elim v.2 0, inner_zero_left]
    linear_combination -(v.1 * w.1) * Real.cosh_sq_sub_sinh_sq x.1
  · change minkowskiForm ℝ (1, 0) (mfderiv 𝓘(ℝ, ℝ × PUnit.{1}) 𝓘(ℝ, ℝ × ℝ) hyperbola x
      ((1, 0) : ℝ × PUnit.{1}) : ℝ × ℝ) < 0
    rw [hd]
    simpa using Real.cosh_pos x.1
  · refine firstOrderEqAt_iff.2 ⟨by simp [timeAxis, hyperbola], fun v ↦ ?_⟩
    rw [hd, mfderiv_eq_fderiv, timeAxis.fderiv]
    simp [timeAxis]
    rfl
  · have h3 := congrArg Prod.snd (congrFun h (1, PUnit.unit))
    have h4 : (0 : ℝ) = Real.cosh 1 - 1 := h3
    linarith [Real.one_lt_cosh.2 (one_ne_zero : (1 : ℝ) ≠ 0)]

end Plane

end Lorentz
