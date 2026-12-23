import Lorentz.InteriorReach.Reach
import Lorentz.NoUGHDFlat
import Lorentz.C0Extension

/-!
# The hypersurfaces `{r = r₀}` are Cauchy hypersurfaces of the Schwarzschild interior

Programme target T-loc-schw-interior-reach (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 6 (`InexSchwarzschild2.tex`). **No label is marked.**

> […] this observation, together with the bound (BoundTVel) proved below, shows that the surfaces of constant `r` are Cauchy hypersurfaces of `M_int`. (`:1453`)

* **`intTime_globallyHyperbolic`**: `M_int` is globally hyperbolic in ETT's sense (ladder `globally_hyperbolic`), which is O'Neill's.
* **`int_isCauchySurface`**: `{r = r₀}` is a Cauchy surface for the continuous causal curves (ETT's notion).
* `radLevel`: the hypersurface `(t, θ) ↦ (t, r₀, θ)`, smooth, embedded, spacelike. **`int_isCauchyHypersurface`**, `int_hasCauchyHypersurface`: a Cauchy hypersurface of Definition 2.12, so `M_int` is globally hyperbolic
  in the sense of that definition.
* `lineTime_restrict_globallyHyperbolic`, `lineTime_restrict_isCauchySurface`: an open interval of the line with `-ds²`.

The proof: `M_int` lies over the line of the time function `-r`, and `(t, θ)` moves along `≤` by at most a function of `r` (`int_abs_le_of_le`, `int_angle_le`), `HasBoundedFibres` (`Lorentz.NoUGHDFlat.Bounded`).

## SCOPE (disclosed)

* The open sets `{r < r̃}` and the set `N` of Theorem 4.11, Step 2, are not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter InnerProductGeometry Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### An open interval of the line with `-ds²` -/

section Line

variable {J : Opens ℝ} (hJ : (J : Set ℝ).OrdConnected)
include hJ

/-- `≤` on an open interval of the line. -/
theorem lineTime_restrict_le_iff {s t : J} : (WarpedProduct.lineTime.restrict J).causality.le ⊤ s t ↔ s.1 ≤ t.1 := by
  constructor
  · intro h
    exact (WarpedProduct.lineTime_eq_or_lt_of_le ((WarpedProduct.lineTime.restrict_precausality_le_iff _ _ _).1 h)).elim le_of_eq le_of_lt
  · intro h
    rcases h.eq_or_lt with h | h
    · rw [Subtype.ext h]; exact (WarpedProduct.lineTime.restrict J).causality.le_refl trivial
    · refine (WarpedProduct.lineTime.restrict J).causality.le_of_lt ((WarpedProduct.lineTime.restrict_precausality_lt_iff _ _ _).2 (WarpedProduct.lineTime_lt h fun u hu ↦ ?_))
      exact Causal.val_mem_imageOpens (x := (⟨u, hJ.out s.2 t.2 hu⟩ : J)).2 trivial

/-- An open interval of the line is globally hyperbolic. -/
theorem lineTime_restrict_globallyHyperbolic : (WarpedProduct.lineTime.restrict J).causality.GloballyHyperbolic := by
  refine ⟨WarpedProduct.lineTime_restrict_isCausal J, fun p q ↦ ?_⟩
  have h1 : (WarpedProduct.lineTime.restrict J).causality.diamond ⊤ p q = Subtype.val ⁻¹' Icc p.1 q.1 := by
    ext x
    rw [Causal.Causality.mem_diamond, lineTime_restrict_le_iff hJ, lineTime_restrict_le_iff hJ]; rfl
  rw [h1, IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 (hJ.out p.2 q.2)]
  exact isCompact_Icc

/-- **A point is a Cauchy surface of an open interval of the line**, for the continuous causal curves (ETT's notion). -/
theorem lineTime_restrict_isCauchySurface (s₀ : J) : (WarpedProduct.lineTime.restrict J).causality.IsCauchySurface {s₀} := by
  set D := (WarpedProduct.lineTime.restrict J).causality with hD
  have hG : D.GloballyHyperbolic := lineTime_restrict_globallyHyperbolic hJ
  have hC : D.CausallyArcConnected := (WarpedProduct.lineTime.restrict J).causality_causallyArcConnected
  have hT : D.Tarentin := (WarpedProduct.lineTime.restrict J).causality_tarentin
  have hle : ∀ {s t : J}, D.le ⊤ s t ↔ s.1 ≤ t.1 := lineTime_restrict_le_iff hJ
  have hJpm := fun x : J ↦ Jplus_Jminus_ne_singleton hG.1 x
  intro I c hc
  obtain ⟨ψ, -, -, hψ, hd⟩ := hc.reparam hC hG.1 (fun x ↦ (hJpm x).2) (fun x ↦ (hJpm x).1)
  set δ : ℝ → J := c ∘ ψ with hδ
  have hmono : ∀ s s', s ≤ s' → (δ s).1 ≤ (δ s').1 := fun s s' hss ↦ hle.1 (hd.1.le_of_le trivial trivial hss)
  have hdc : Continuous fun s ↦ (δ s).1 := continuous_subtype_val.comp hd.1.continuous
  have hmeet : ∃ s, (δ s).1 = s₀.1 := by
    by_contra hno
    push Not at hno
    have h1 : ¬ ∀ s, (δ s).1 < s₀.1 := fun h ↦ by
      have hbdd : BddAbove (range fun s ↦ (δ s).1) := ⟨s₀.1, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
      have hp : (⨆ s, (δ s).1) ∈ J := hJ.out (δ 0).2 s₀.2 ⟨le_ciSup hbdd 0, ciSup_le fun s ↦ (h s).le⟩
      exact hd.2 (Causal.Causality.futureExtensible_of_forall_ge hT hG hC (fun x ↦ (hJpm x).1) hd.1 (q := ⟨_, hp⟩) fun s ↦ hle.2 (le_ciSup hbdd s)).extensible
    have h2 : ¬ ∀ s, s₀.1 < (δ s).1 := fun h ↦ by
      have hbdd : BddBelow (range fun s ↦ (δ s).1) := ⟨s₀.1, by rintro _ ⟨s, rfl⟩; exact (h s).le⟩
      have hp : (⨅ s, (δ s).1) ∈ J := hJ.out s₀.2 (δ 0).2 ⟨le_ciInf fun s ↦ (h s).le, ciInf_le hbdd 0⟩
      exact hd.2 (Causal.Causality.pastExtensible_of_forall_le hT hG hC (fun x ↦ (hJpm x).2) hd.1 (q := ⟨_, hp⟩) fun s ↦ hle.2 (ciInf_le hbdd s)).extensible
    push Not at h1 h2
    obtain ⟨s₁, h1⟩ := h1
    obtain ⟨s₂, h2⟩ := h2
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hdc ⟨s₂, h2⟩ ⟨s₁, h1⟩
    exact hno s hs
  obtain ⟨s, hs⟩ := hmeet
  exact ⟨s₀, ⟨⟨ψ s, hψ ▸ mem_range_self s, Subtype.ext hs⟩, rfl⟩, fun y hy ↦ hy.2⟩

end Line

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)]

/-! ### `M_int` over the line of `-r` -/

variable (d m) in
/-- The interval `]-r₊, 0[` of the time function `-r`. -/
def radLine : Opens ℝ := ⟨Ioo (-rPlus d m) 0, isOpen_Ioo⟩

variable (d m) in
/-- The time function `-r` of `M_int`, with values in `]-r₊, 0[`. -/
def negRadius : C(Interior d m, radLine d m) where
  toFun x := ⟨-x.1.1.2, neg_lt_neg x.1.2.2, neg_lt_zero.2 x.1.2.1⟩
  continuous_toFun := by fun_prop

omit hd hm in
theorem ordConnected_radLine : (radLine d m : Set ℝ).OrdConnected := ordConnected_Ioo

/-- `(t, θ)`, in the vector space `ℝ × ℝ^d`. -/
def timeAngle (x : Interior d m) : ℝ × EuclideanSpace ℝ (Fin d) := (x.1.1.1, x.2)

omit hd hm in
theorem isClosedEmbedding_negRadius : IsClosedEmbedding fun x : Interior d m ↦ (negRadius d m x, timeAngle x) := by
  let k : radLine d m × (ℝ × Sph d) → Interior d m := fun p ↦ (⟨(p.2.1, -p.1.1), by linarith [p.1.2.2], by linarith [p.1.2.1]⟩, p.2.2)
  have hk : Continuous k := by fun_prop
  let e : Interior d m ≃ₜ radLine d m × (ℝ × Sph d) :=
    { toFun := fun x ↦ (negRadius d m x, (x.1.1.1, x.2))
      invFun := k
      left_inv := fun x ↦ Prod.ext (Subtype.ext (Prod.ext rfl (neg_neg _))) rfl
      right_inv := fun p ↦ Prod.ext (Subtype.ext (neg_neg _)) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := hk }
  have h1 : IsClosedEmbedding (Subtype.val : Sph d → EuclideanSpace ℝ (Fin d)) := Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  exact ((IsClosedEmbedding.id (X := radLine d m)).prodMap ((IsClosedEmbedding.id (X := ℝ)).prodMap h1)).comp e.isClosedEmbedding

/-- **`M_int` has bounded fibres over the line of `-r`**: along `x ≤ y`, `(t, θ)` moves by at most the increase of `r^*_int - Θ`, a
function of `r` that increases when `r` decreases. -/
theorem hasBoundedFibres_int : HasBoundedFibres (intTime d m).causality (WarpedProduct.lineTime.restrict (radLine d m)).causality (negRadius d m) (timeAngle (d := d) (m := m)) where
  isClosedEmbedding := isClosedEmbedding_negRadius
  map_le U x y hxy := by
    have hc : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) 1 (negRadius d m) := fun x ↦
      (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ((contMDiff_neg_r_int (d := d) (m := m)).of_le (by simp) x)
    refine TimeOrientation.le_map_of_cones hc (fun x v hv ↦ ?_) (fun x hx ↦ hx) hxy
    have h1 := (mfderiv_opens_val_comp (E := Model d) (E' := ℝ) (hc.mdifferentiable one_ne_zero x) v)
    refine (WarpedProduct.lineTime.restrict_isFutureCausal_iff).2 (WarpedProduct.lineTime_isFutureCausal_iff.2 ?_)
    have h2 := (hasMFDerivAt_lift (φ := fun p ↦ -p.2) (x := x) hasFDerivAt_snd.neg).mfderiv
    have h3 := congrArg (fun A : Model d →L[ℝ] ℝ ↦ A v) h2
    exact (h1.symm.trans h3).symm ▸ neg_pos.2 (int_dual_nonneg hv).1
  bound s := by
    refine ⟨⊤, trivial, fun s ↦ rStarInt d m (-s.1) - angleReach d m (-s.1), ?_, fun x y hxy ↦ ?_⟩
    · have h1 : ContinuousAt (rStarInt d m) (-s.1) := (hasDerivAt_rStarInt (by linarith [s.2.2]) (by linarith [s.2.1])).continuousAt
      have h2 : ContinuousAt (fun s : radLine d m ↦ -s.1) s := by fun_prop
      exact (ContinuousAt.comp (g := rStarInt d m) (f := fun s : radLine d m ↦ -s.1) h1 h2).sub ((continuous_angleReach (d := d) (m := m)).continuousAt.comp h2)
    · have h1 := int_abs_le_of_le hxy
      have h2 := int_angle_le hxy
      have h3 := norm_sub_le_angle (norm_eq_of_mem_sphere x.2) (norm_eq_of_mem_sphere y.2)
      have h4 := abs_nonneg (y.1.1.1 - x.1.1.1)
      have h5 := angle_nonneg (x.2 : EuclideanSpace ℝ (Fin d)) y.2
      change ‖(y.1.1.1 - x.1.1.1, (y.2 : EuclideanSpace ℝ (Fin d)) - x.2)‖ ≤ (rStarInt d m (- -y.1.1.2) - angleReach d m (- -y.1.1.2)) - (rStarInt d m (- -x.1.1.2) - angleReach d m (- -x.1.1.2))
      rw [neg_neg, neg_neg]
      refine max_le (by rw [Real.norm_eq_abs]; linarith) ?_
      change ‖(y.2 : EuclideanSpace ℝ (Fin d)) - x.2‖ ≤ _
      rw [norm_sub_rev]; linarith

/-- **`M_int` is globally hyperbolic**, in ETT's sense, which is O'Neill's (`Lorentz.TimeOrientation.globallyHyperbolic_iff_oNeill`). -/
theorem intTime_globallyHyperbolic : (intTime d m).causality.GloballyHyperbolic :=
  hasBoundedFibres_int.globallyHyperbolic (intTime d m).causality_causallyArcConnected (WarpedProduct.lineTime.restrict (radLine d m)).causality_tarentin
    (lineTime_restrict_globallyHyperbolic ordConnected_radLine) (isLocallyClosedLE_causality (intMetric_isCkMetric 2) _)

/-- **`{r = r₀}` is a Cauchy surface of `M_int` for the continuous causal curves** (ETT's notion). -/
theorem int_isCauchySurface {r₀ : ℝ} (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) : (intTime d m).causality.IsCauchySurface {x | x.1.1.2 = r₀} := by
  have hc := (intTime_globallyHyperbolic (d := d) (m := m)).1
  have h1 := hasBoundedFibres_int.isCauchySurface (intTime d m).causality_causallyArcConnected (WarpedProduct.lineTime.restrict (radLine d m)).causality_tarentin
    (lineTime_restrict_globallyHyperbolic ordConnected_radLine) (isLocallyClosedLE_causality (intMetric_isCkMetric 2) _)
    (WarpedProduct.lineTime.restrict (radLine d m)).causality_causallyArcConnected (fun x ↦ (Jplus_Jminus_ne_singleton hc x).1) (fun x ↦ (Jplus_Jminus_ne_singleton hc x).2)
    (intTime d m).causality_tarentin (lineTime_restrict_isCauchySurface (ordConnected_radLine (d := d) (m := m)) ⟨-r₀, neg_lt_neg h₀', neg_lt_zero.2 h₀⟩)
  convert h1 using 1
  ext x
  simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff, Subtype.ext_iff]
  exact neg_inj.symm

/-! ### `{r = r₀}` as a hypersurface -/

/-- The hypersurface `{r = r₀}` of `M_int`, `ℝ × S^{d-1} → M_int`, `(t, θ) ↦ (t, r₀, θ)`. -/
def radLevel {r₀ : ℝ} (h : 0 < r₀ ∧ r₀ < rPlus d m) (q : ℝ × Sph d) : Interior d m := (⟨(q.1, r₀), h⟩, q.2)

variable {r₀ : ℝ} (h : 0 < r₀ ∧ r₀ < rPlus d m)

omit hd hm in
theorem range_radLevel : range (radLevel h) = {x : Interior d m | x.1.1.2 = r₀} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(x.1.1.1, x.2), Prod.ext (Subtype.ext (Prod.ext rfl hx.symm)) rfl⟩⟩
  rintro ⟨q, rfl⟩; rfl

omit hm in
theorem contMDiff_radLevel (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (d - 1))) 𝓘(ℝ, Model d) n (radLevel h) := by
  refine WarpedProduct.contMDiff_prodMk (f := fun q : ℝ × Sph d ↦ (⟨(q.1, r₀), h⟩ : intPlane d m)) (fun q ↦ ?_) WarpedProduct.contMDiff_snd
  have h1 : ContDiff ℝ n fun t : ℝ ↦ ((t, r₀) : ℝ × ℝ) := by fun_prop
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 ((h1.contMDiff.comp WarpedProduct.contMDiff_fst) q)

omit hm in
theorem mfderiv_radLevel (q : ℝ × Sph d) (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))) :
    (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (d - 1))) 𝓘(ℝ, Model d) (radLevel h) q v : Model d) = ((v.1, 0), v.2) := by
  have hd1 := (contMDiff_radLevel h 1).mdifferentiable one_ne_zero q
  have a1 := (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (radLevel h q)).comp q hd1.hasMFDerivAt
  have a2 := (WarpedProduct.hasMFDerivAt_snd (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (radLevel h q)).comp q hd1.hasMFDerivAt
  have hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : intPlane d m → ℝ × ℝ) := (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have a3 := (hv (radLevel h q).1).hasMFDerivAt.comp q a1
  have b1 : HasFDerivAt (fun t : ℝ ↦ ((t, r₀) : ℝ × ℝ)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) q.1 := (hasFDerivAt_id q.1).prodMk (hasFDerivAt_const r₀ q.1)
  have a4 := b1.hasMFDerivAt.comp q (WarpedProduct.hasMFDerivAt_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) q)
  have e1 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] ℝ × ℝ ↦ L v) (hasMFDerivAt_unique a3 a4)
  have e2 := congrArg (fun L : ℝ × EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) ↦ L v)
    (hasMFDerivAt_unique a2 (WarpedProduct.hasMFDerivAt_snd (E := ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) q))
  set w : Model d := mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (d - 1))) 𝓘(ℝ, Model d) (radLevel h) q v with hw
  have e3 := mfderiv_opens_val (E' := ℝ × ℝ) (intPlane d m) (radLevel h q).1 w.1
  exact Prod.ext (e3.symm.trans e1) e2

/-- **`{r = r₀}` is spacelike**: the induced metric is `|D(r₀)| dt² + r₀² γ̊`. -/
theorem isSpacelikeHypersurface_radLevel : (intMetric d m).IsSpacelikeHypersurface (ℝ × EuclideanSpace ℝ (Fin (d - 1))) (radLevel h) where
  contMDiff := contMDiff_radLevel h 1
  injective q q' hq := by
    have h1 := congrArg (fun x : Interior d m ↦ (x.1.1.1, x.2)) hq
    exact h1
  finrank_add_one := by
    have := hd.out
    simp only [Model, finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega
  val_pos q v hv := by
    change 0 < (intMetric d m).form (radLevel h q) (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (d - 1))) 𝓘(ℝ, Model d) (radLevel h) q v : Model d)
      (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (d - 1))) 𝓘(ℝ, Model d) (radLevel h) q v : Model d)
    rw [mfderiv_radLevel, intMetric_form]
    change 0 < -(D d m r₀ * ((v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).1 * (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).1)) + _ * (0 * 0) + r₀ ^ 2 * _
    have hD := D_neg h.1 h.2
    have h1 := mul_self_nonneg (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).1
    have h2 := sphForm_nonneg q.2 (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).2
    have h3 : 0 < r₀ ^ 2 := pow_pos h.1 2
    rw [mul_zero, mul_zero, add_zero, ← neg_mul]
    by_cases h4 : (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).2 = 0
    · have h5 : (v : ℝ × EuclideanSpace ℝ (Fin (d - 1))).1 ≠ 0 := fun h5 ↦ hv (Prod.ext h5 h4)
      exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.2 hD) (mul_self_pos.2 h5)) (mul_nonneg h3.le h2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (neg_pos.2 hD).le h1) (mul_pos h3 (sphForm_pos q.2 h4))

omit hd hm in
theorem isEmbedding_radLevel : IsEmbedding (radLevel h) := by
  have h1 : Continuous (radLevel h) := by unfold radLevel; fun_prop
  exact .of_leftInverse (f := fun x : Interior d m ↦ (x.1.1.1, x.2)) (fun _ ↦ rfl) (by fun_prop) h1

theorem isEmbeddedHypersurface_radLevel : IsEmbeddedHypersurface (Model d) (ℝ × EuclideanSpace ℝ (Fin (d - 1))) (radLevel h) :=
  (isSpacelikeHypersurface_radLevel h).isEmbeddedHypersurface (contMDiff_radLevel h ∞) (isEmbedding_radLevel h)

/-- **`{r = r₀}` is a Cauchy hypersurface of `M_int` in the sense of Definition 2.12** (`:1453`): a smooth embedded hypersurface met exactly once by every inextendible timelike curve. -/
theorem int_isCauchyHypersurface : (intTime d m).IsCauchyHypersurface (ℝ × EuclideanSpace ℝ (Fin (d - 1))) (radLevel h) := by
  refine TimeOrientation.isCauchyHypersurface_of_isCauchySurface ?_ (isEmbeddedHypersurface_radLevel h) (by rw [range_radLevel]; exact int_isCauchySurface h.1 h.2)
  rw [finrank_model]; have := hd.out; omega

variable (d m) in
/-- **`M_int` is globally hyperbolic in the sense of Definition 2.12**: it has a Cauchy hypersurface. -/
theorem int_hasCauchyHypersurface : (intTime d m).HasCauchyHypersurface :=
  ⟨ℝ × EuclideanSpace ℝ (Fin (d - 1)), inferInstance, inferInstance, ℝ × Sph d, inferInstance, inferInstance,
    radLevel ⟨half_pos rPlus_pos, half_lt_self rPlus_pos⟩, int_isCauchyHypersurface _⟩

/-- **An instance**, `d = 4`, `m = 1/2`, `r₊ = 1`: the surface `{r = 1/2}` is a Cauchy surface in both senses, and causally related points are at an angle `< π/2`. -/
theorem int_instance_five : haveI : Fact (3 ≤ 4) := ⟨by norm_num⟩; haveI : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
    (∃ h : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < rPlus 4 (1 / 2), (intTime 4 (1 / 2)).IsCauchyHypersurface (ℝ × EuclideanSpace ℝ (Fin (4 - 1))) (radLevel h)) ∧
      (intTime 4 (1 / 2)).causality.IsCauchySurface {x | x.1.1.2 = 1 / 2} ∧
      ∀ x y, (intTime 4 (1 / 2)).causality.le ⊤ x y → angle (x.2 : EuclideanSpace ℝ (Fin 4)) y.2 < Real.pi / 2 := by
  haveI : Fact (3 ≤ 4) := ⟨by norm_num⟩
  haveI : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
  have h : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < rPlus 4 (1 / 2) := by rw [rPlus_four_half]; norm_num
  refine ⟨⟨h, int_isCauchyHypersurface h⟩, int_isCauchySurface h.1 h.2, fun x y hxy ↦ ?_⟩
  have h1 := int_angle_lt_pi hxy
  norm_num at h1 ⊢
  exact h1

end Schwarzschild

end Lorentz
