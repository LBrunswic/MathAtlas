import Lorentz.OsgoodDuality.Statement
import Lorentz.OsgoodWavesN.Mollify
import Lorentz.OsgoodWavesN.Curves
import Lorentz.OsgoodWavesN.Coordinates
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Uniqueness on `ℝ × ℝⁿ`, from the estimate of `Lorentz.OsgoodDuality`

Programme target `T-lor-osgood-waves-dimension-n` (`programme/roadmap.toml`). **No label is marked.**

`B(t, x)` is a bounded continuous field of linear maps from the covectors of `ℝ × ℝⁿ` to its vectors, symmetric, with `B(dt, dt) ≤ -c`, `B(b, b) ≥ c |b|²` for the covectors `b` of `ℝⁿ`, and of modulus `C ω` in `t`; in `x` it is
only continuous.

* `DualityEstimate ω`: the conclusion of `OsgoodDuality.ae_eq_zero` for the modulus `ω`, for all the data, as a proposition.
* `riesz`, `riesz_op`: the covectors of `ℝ × ℝⁿ` as vectors of the Hilbert space `ℝ ⊕ ℝⁿ`, and the operator of `B` there.
* **`ae_eq_zero_slab`**: a function of `H¹(ℝ × ℝⁿ)`, zero off a compact set of `{t ≥ t₀}`, `t₀ > 0`, which satisfies `∫ D(B dψ) = 0` for the test functions of class `C¹` with support in `{t < T'}`, is `0` almost everywhere on
  `{t ≤ T}`, `T < T'`, if `DualityEstimate m₂`, for a multiple `m₂` of the modulus `m` of `B`.

`H = L²(ℝⁿ; ℝ ⊕ ℝⁿ)`, `𝒱 = C_c^∞(ℝⁿ)`, `J e = (e, 0)`, `D e = (0, ∇e)`, `G t` the multiplication by `B(t, ·)`. The energy limit is `IsH1On.exists_separated`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.OsgoodWavesN

/-- **The estimate of `Lorentz.OsgoodDuality`, as a proposition**: for the modulus `ω`, a weak solution `(w, W)` which is an energy limit is `0` almost everywhere on `[0, T]`. -/
def DualityEstimate (ω₀ : ℝ → ℝ) : Prop :=
  ∀ (𝒱 H : Type) [AddCommGroup 𝒱] [Module ℝ 𝒱] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (T c τ : ℝ) (J D : 𝒱 →ₗ[ℝ] H) (G : ℝ → H →L[ℝ] H) (w W : ℝ → H),
    0 ≤ T → 0 < c → 0 < τ → Function.Injective J → OsgoodDuality.Coefficients ω₀ T c J D G → MemLp w 2 (volume.restrict (Ioc 0 T)) → MemLp W 2 (volume.restrict (Ioc 0 T)) →
    OsgoodDuality.IsWeakSolution J D G T τ W → OsgoodDuality.IsEnergyLimit J D T w W → w =ᵐ[volume.restrict (Ioc 0 T)] 0

variable {n : ℕ}

instance instIsAddHaarMeasureVolumeProd : (volume : Measure (ℝ × Space n)).IsAddHaarMeasure := inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure (Space n))).IsAddHaarMeasure

/-- The Hilbert space `ℝ ⊕ ℝⁿ`. -/
abbrev HSpace (n : ℕ) : Type := WithLp 2 (ℝ × Space n)

/-- The identity of `ℝ ⊕ ℝⁿ` and `ℝ × ℝⁿ`. -/
abbrev kap (n : ℕ) : HSpace n ≃L[ℝ] ℝ × Space n := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Space n)

/-! ### Covectors as vectors of a Hilbert space -/

/-- The vector of `ℝ ⊕ ℝⁿ` which represents a covector. -/
def riesz (n : ℕ) : (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α ↦ (InnerProductSpace.toDual ℝ (HSpace n)).symm (α ∘L (kap n : HSpace n →L[ℝ] ℝ × Space n))
      map_add' := fun α β ↦ by rw [ContinuousLinearMap.add_comp, map_add]
      map_smul' := fun c α ↦ by rw [ContinuousLinearMap.smul_comp]; simp }

theorem inner_riesz (α : ℝ × Space n →L[ℝ] ℝ) (x : HSpace n) : ⟪riesz n α, x⟫ = α (kap n x) := by
  change ⟪(InnerProductSpace.toDual ℝ (HSpace n)).symm (α ∘L (kap n : HSpace n →L[ℝ] ℝ × Space n)), x⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]; rfl

/-- The covector of a vector. -/
def coriesz (n : ℕ) : HSpace n →L[ℝ] (ℝ × Space n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (ℝ × Space n) (HSpace n) ℝ).flip ((kap n).symm : ℝ × Space n →L[ℝ] HSpace n) ∘L innerSL ℝ

theorem coriesz_apply (x : HSpace n) (z : ℝ × Space n) : coriesz n x z = ⟪x, (kap n).symm z⟫ := rfl

theorem coriesz_riesz (α : ℝ × Space n →L[ℝ] ℝ) : coriesz n (riesz n α) = α := by
  ext z <;> rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coriesz_apply, inner_riesz, ContinuousLinearEquiv.apply_symm_apply]

theorem riesz_coriesz (x : HSpace n) : riesz n (coriesz n x) = x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [inner_riesz, coriesz_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- The operator of `ℝ ⊕ ℝⁿ` of a map from the covectors to the vectors. -/
def opL (n : ℕ) : ((ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n) →L[ℝ] (HSpace n →L[ℝ] HSpace n) :=
  (ContinuousLinearMap.compL ℝ (HSpace n) (ℝ × Space n) (HSpace n) ((kap n).symm : ℝ × Space n →L[ℝ] HSpace n)) ∘L
    (ContinuousLinearMap.compL ℝ (HSpace n) (ℝ × Space n →L[ℝ] ℝ) (ℝ × Space n)).flip (coriesz n)

theorem opL_apply (B : (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n) (x : HSpace n) : opL n B x = (kap n).symm (B (coriesz n x)) := rfl

theorem inner_opL (B : (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n) (x y : HSpace n) : ⟪opL n B x, y⟫ = coriesz n y (B (coriesz n x)) := by
  rw [real_inner_comm]; rfl

theorem inner_opL_riesz (B : (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n) (α β : ℝ × Space n →L[ℝ] ℝ) : ⟪opL n B (riesz n α), riesz n β⟫ = β (B α) := by
  rw [inner_opL, coriesz_riesz, coriesz_riesz]

theorem norm_riesz_fst (a : ℝ) : ‖riesz n (a • ContinuousLinearMap.fst ℝ ℝ (Space n))‖ ^ 2 = a ^ 2 := by
  have h : riesz n (a • ContinuousLinearMap.fst ℝ ℝ (Space n)) = (kap n).symm (a, 0) := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_riesz, WithLp.prod_inner_apply]
    simp [mul_comm]
  rw [← real_inner_self_eq_norm_sq, inner_riesz, h]
  simp [sq]

theorem norm_riesz_snd (b : Space n →L[ℝ] ℝ) : ‖riesz n (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n))‖ ^ 2 = ‖b‖ ^ 2 := by
  have h : riesz n (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) = (kap n).symm (0, (InnerProductSpace.toDual ℝ (Space n)).symm b) := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [inner_riesz, WithLp.prod_inner_apply]
    simp
  rw [← real_inner_self_eq_norm_sq, inner_riesz, h]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_snd']
  have h1 := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (InnerProductSpace.toDual ℝ (Space n)).symm b) (y := b)
  rw [← h1, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]

/-! ### The data -/

/-- The test functions of the space variable. -/
def spaceTest (n : ℕ) : Submodule ℝ (Space n → ℝ) where
  carrier := {e | ContDiff ℝ ∞ e ∧ HasCompactSupport e}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  smul_mem' c _ h := ⟨contDiff_const.smul h.1, h.2.smul_left (f := fun _ ↦ c)⟩

theorem spaceTest.hasFDerivAt (e : spaceTest n) (x : Space n) : HasFDerivAt (e : Space n → ℝ) (fderiv ℝ (e : Space n → ℝ) x) x :=
  (e.2.1.differentiable (by simp) x).hasFDerivAt

/-- A continuous function with compact support on `ℝⁿ`, as a covector field with values in `ℝ ⊕ ℝⁿ`. -/
theorem memLp_riesz {f : Space n → ℝ × Space n →L[ℝ] ℝ} (hf : Continuous f) (h : HasCompactSupport f) : MemLp (fun x ↦ riesz n (f x)) 2 (volume : Measure (Space n)) :=
  ((riesz n).continuous.comp hf).memLp_of_hasCompactSupport (h.comp_left (map_zero _))

/-- `e ↦ e dt`. -/
def timeForm (e : Space n → ℝ) (x : Space n) : ℝ × Space n →L[ℝ] ℝ := e x • ContinuousLinearMap.fst ℝ ℝ (Space n)

/-- `e ↦ de`. -/
def spaceForm (e : Space n → ℝ) (x : Space n) : ℝ × Space n →L[ℝ] ℝ := fderiv ℝ e x ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)

theorem memLp_timeForm (e : spaceTest n) : MemLp (fun x ↦ riesz n (timeForm e x)) 2 (volume : Measure (Space n)) :=
  memLp_riesz (e.2.1.continuous.smul continuous_const) (e.2.2.smul_right)

theorem memLp_spaceForm (e : spaceTest n) : MemLp (fun x ↦ riesz n (spaceForm e x)) 2 (volume : Measure (Space n)) :=
  memLp_riesz ((e.2.1.continuous_fderiv (by simp)).clm_comp continuous_const) ((e.2.2.fderiv ℝ).comp_left (g := fun b : Space n →L[ℝ] ℝ ↦ b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) (ContinuousLinearMap.zero_comp _))

/-- `J e = (e, 0)`. -/
def Jmap (n : ℕ) : spaceTest n →ₗ[ℝ] Lp (HSpace n) 2 (volume : Measure (Space n)) where
  toFun e := (memLp_timeForm e).toLp
  map_add' e e' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, ← map_add]
    simp [timeForm, add_smul]
  map_smul' c e := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, ← map_smul]
    simp [timeForm, mul_smul]

/-- `D e = (0, ∇e)`. -/
def Dmap (n : ℕ) : spaceTest n →ₗ[ℝ] Lp (HSpace n) 2 (volume : Measure (Space n)) where
  toFun e := (memLp_spaceForm e).toLp
  map_add' e e' := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.add_apply, ← map_add]
    have h : fderiv ℝ ((e + e' : spaceTest n) : Space n → ℝ) x = _ := ((spaceTest.hasFDerivAt e x).add (spaceTest.hasFDerivAt e' x)).fderiv
    change riesz n (fderiv ℝ ((e + e' : spaceTest n) : Space n → ℝ) x ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) = _
    rw [h, ContinuousLinearMap.add_comp]; rfl
  map_smul' c e := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun x ↦ ?_)
    rw [Pi.smul_apply, ← map_smul]
    have h : fderiv ℝ ((c • e : spaceTest n) : Space n → ℝ) x = _ := ((spaceTest.hasFDerivAt e x).const_smul c).fderiv
    change riesz n (fderiv ℝ ((c • e : spaceTest n) : Space n → ℝ) x ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) = _
    rw [h, ContinuousLinearMap.smul_comp]; rfl

theorem injective_Jmap : Function.Injective (Jmap n) := by
  refine (injective_iff_map_eq_zero _).2 fun e he ↦ ?_
  have h1 : (fun x ↦ riesz n (timeForm e x)) =ᵐ[volume] 0 := (memLp_timeForm e).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 he)
  have h2 : (e : Space n → ℝ) =ᵐ[volume] fun _ ↦ 0 := h1.mono fun x hx ↦ by
    have := norm_riesz_fst (n := n) ((e : Space n → ℝ) x)
    have hx : riesz n ((e : Space n → ℝ) x • ContinuousLinearMap.fst ℝ ℝ (Space n)) = 0 := hx
    rw [hx] at this
    simpa using this.symm
  have h3 := Continuous.ae_eq_iff_eq volume e.2.1.continuous continuous_const |>.1 h2
  exact Subtype.ext h3

/-- The differential of `c(t) e(x)`. -/
theorem fderiv_separated {c : ℝ → ℝ} {e : Space n → ℝ} {z : ℝ × Space n} (hc : DifferentiableAt ℝ c z.1) (he : DifferentiableAt ℝ e z.2) :
    fderiv ℝ (fun z : ℝ × Space n ↦ c z.1 * e z.2) z = deriv c z.1 • timeForm e z.2 + c z.1 • spaceForm e z.2 := by
  have h1 := (hc.hasDerivAt.hasFDerivAt.comp z (hasFDerivAt_fst (p := z))).mul (he.hasFDerivAt.comp z (hasFDerivAt_snd (p := z)))
  have h2 : fderiv ℝ (fun z : ℝ × Space n ↦ c z.1 * e z.2) z = _ := h1.fderiv
  rw [h2]
  ext v
  · simp [timeForm, spaceForm]; ring
  · simp [timeForm, spaceForm]

theorem toLp_sum {ι : Type*} (s : Finset ι) {f : ι → Space n → HSpace n} (hf : ∀ i, MemLp (f i) 2 (volume : Measure (Space n))) (h : MemLp (∑ i ∈ s, f i) 2 (volume : Measure (Space n))) :
    h.toLp = ∑ i ∈ s, (hf i).toLp := by
  refine Lp.ext ?_
  filter_upwards [h.coeFn_toLp, Lp.coeFn_finsetSum s fun i ↦ (hf i).toLp, (Finset.eventually_all s).2 fun i _ ↦ (hf i).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦ (h3 i hi).symm

/-- The sums of the energy limits are the curves of the functions with separated variables. -/
theorem curve_separated_deriv {m : ℕ} {c : Fin m → ℝ → ℝ} (e : Fin m → spaceTest n) (hc : ∀ i, Differentiable ℝ (c i)) (t : ℝ) :
    MemLp (fun x ↦ riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) (t, x))) 2 (volume : Measure (Space n)) ∧
      curve volume (fun z ↦ riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) z)) t = ∑ i, (deriv (c i) t • Jmap n (e i) + c i t • Dmap n (e i)) := by
  have h1 : (fun x ↦ riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) (t, x))) =
      ∑ i, (deriv (c i) t • (fun x ↦ riesz n (timeForm (e i) x)) + c i t • fun x ↦ riesz n (spaceForm (e i) x)) := by
    funext x
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_separated (hc i t) ((e i).2.1.differentiable (by simp) x), map_add, map_smul, map_smul]; rfl
  have hm : ∀ i, MemLp (deriv (c i) t • (fun x ↦ riesz n (timeForm (e i) x)) + c i t • fun x ↦ riesz n (spaceForm (e i) x)) 2 (volume : Measure (Space n)) := fun i ↦
    ((memLp_timeForm (e i)).const_smul _).add ((memLp_spaceForm (e i)).const_smul _)
  have h2 := memLp_finsetSum' Finset.univ fun i _ ↦ hm i
  refine ⟨h1 ▸ h2, ?_⟩
  rw [curve_of_memLp (φ := fun z ↦ riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) z)) (h1 ▸ h2)]
  refine (MemLp.toLp_congr _ h2 (Eventually.of_forall fun x ↦ congrFun h1 x)).trans ?_
  rw [toLp_sum Finset.univ hm h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MemLp.toLp_add ((memLp_timeForm (e i)).const_smul _) ((memLp_spaceForm (e i)).const_smul _), MemLp.toLp_const_smul _ (memLp_timeForm (e i)), MemLp.toLp_const_smul _ (memLp_spaceForm (e i))]; rfl

theorem curve_separated {m : ℕ} (c : Fin m → ℝ → ℝ) (e : Fin m → spaceTest n) (t : ℝ) :
    MemLp (fun x ↦ riesz n ((∑ i, c i t * (e i : Space n → ℝ) x) • ContinuousLinearMap.fst ℝ ℝ (Space n))) 2 (volume : Measure (Space n)) ∧
      curve volume (fun z : ℝ × Space n ↦ riesz n ((∑ i, c i z.1 * (e i : Space n → ℝ) z.2) • ContinuousLinearMap.fst ℝ ℝ (Space n))) t = ∑ i, c i t • Jmap n (e i) := by
  have h1 : (fun x ↦ riesz n ((∑ i, c i t * (e i : Space n → ℝ) x) • ContinuousLinearMap.fst ℝ ℝ (Space n))) = ∑ i, (c i t • fun x ↦ riesz n (timeForm (e i) x)) := by
    funext x
    rw [Finset.sum_smul, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul, map_smul]; rfl
  have hm : ∀ i, MemLp (c i t • (fun x ↦ riesz n (timeForm (e i) x))) 2 (volume : Measure (Space n)) := fun i ↦ (memLp_timeForm (e i)).const_smul _
  have h2 := memLp_finsetSum' Finset.univ fun i _ ↦ hm i
  refine ⟨h1 ▸ h2, ?_⟩
  rw [curve_of_memLp (φ := fun z : ℝ × Space n ↦ riesz n ((∑ i, c i z.1 * (e i : Space n → ℝ) z.2) • ContinuousLinearMap.fst ℝ ℝ (Space n))) (h1 ▸ h2)]
  refine (MemLp.toLp_congr _ h2 (Eventually.of_forall fun x ↦ congrFun h1 x)).trans ?_
  rw [toLp_sum Finset.univ hm h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MemLp.toLp_const_smul _ (memLp_timeForm (e i))]; rfl

/-! ### The energy limit -/

/-- The curve `t ↦ (w(t, ·), 0)`. -/
def waveCurve (w : ℝ × Space n → ℝ) : ℝ → Lp (HSpace n) 2 (volume : Measure (Space n)) := curve volume fun z ↦ riesz n (w z • ContinuousLinearMap.fst ℝ ℝ (Space n))

/-- The curve of the gradients. -/
def gradCurve (D : ℝ × Space n → ℝ × Space n →L[ℝ] ℝ) : ℝ → Lp (HSpace n) 2 (volume : Measure (Space n)) := curve volume fun z ↦ riesz n (D z)

section Limit

variable {w : ℝ × Space n → ℝ} {D : ℝ × Space n → ℝ × Space n →L[ℝ] ℝ}

theorem IsH1On.memLp_univ (h : IsH1On volume w D univ) : MemLp w 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
  have := h.memLp; rw [Measure.restrict_univ] at this; exact this

theorem IsH1On.memLp_deriv_univ (h : IsH1On volume w D univ) : MemLp D 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
  have := h.memLp_deriv; rw [Measure.restrict_univ] at this; exact this

theorem IsH1On.memLp_rieszW (h : IsH1On volume w D univ) : MemLp (fun z ↦ riesz n (w z • ContinuousLinearMap.fst ℝ ℝ (Space n))) 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) :=
  (riesz n).comp_memLp' (((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ (Space n))).comp_memLp' h.memLp_univ)

theorem IsH1On.memLp_rieszD (h : IsH1On volume w D univ) : MemLp (fun z ↦ riesz n (D z)) 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) :=
  (riesz n).comp_memLp' h.memLp_deriv_univ

/-- The sums with separated variables, in the Hilbert space. -/
theorem IsH1On.exists_sums (h : IsH1On volume w D univ) {K : Set (ℝ × Space n)} (hK : IsCompact K) (hw0 : ∀ z ∉ K, w z = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) (hKt : ∀ z ∈ K, t₀ ≤ z.1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ) (c : Fin k → ℝ → ℝ) (e : Fin k → spaceTest n), (∀ i, ContDiff ℝ 1 (c i)) ∧ (∀ i, c i 0 = 0) ∧
      eLpNorm (fun z : ℝ × Space n ↦ riesz n (w z • ContinuousLinearMap.fst ℝ ℝ (Space n)) - riesz n ((∑ i, c i z.1 * (e i : Space n → ℝ) z.2) • ContinuousLinearMap.fst ℝ ℝ (Space n))) 2
        ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal ε ∧
      eLpNorm (fun z ↦ riesz n (D z) - riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) z)) 2 ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal ε := by
  have hr : 0 < ‖riesz n‖ + 1 := by positivity
  have hε' : 0 < min ε (ε / (‖riesz n‖ + 1)) := lt_min hε (by positivity)
  obtain ⟨k, c, e, hc, he, hes, hct, h1, h2⟩ := h.exists_separated hK hw0 ht₀ hε'
  refine ⟨k, c, fun i ↦ ⟨e i, he i, hes i⟩, fun i ↦ (hc i).of_le (by norm_cast), fun i ↦ ?_, ?_, ?_⟩
  · obtain ⟨y, hy, hy0⟩ := hct i
    exact hy0 0 (by rw [zero_sub, abs_neg]; exact (hKt y hy).trans (le_abs_self _))
  · refine le_trans (eLpNorm_mono_ae (Eventually.of_forall fun z ↦ le_of_eq ?_)) (h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    rw [← map_sub, ← sub_smul, Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), norm_riesz_fst, sq_abs]
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ‖riesz n‖) (g := fun z ↦ D z - ∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * e i z.2) z) (Eventually.of_forall fun z ↦ ?_) 2).trans ?_
    · rw [← map_sub]
      exact (riesz n).le_opNorm _
    · refine (mul_le_mul_right (h2.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _).trans ?_
      rw [← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ hr]
      nlinarith [norm_nonneg (riesz n)]

variable {k : ℕ} {c : Fin k → ℝ → ℝ} (e : Fin k → spaceTest n)

theorem continuous_sumW (hc : ∀ i, ContDiff ℝ 1 (c i)) : Continuous fun z : ℝ × Space n ↦ riesz n ((∑ i, c i z.1 * (e i : Space n → ℝ) z.2) • ContinuousLinearMap.fst ℝ ℝ (Space n)) := by
  refine (riesz n).continuous.comp ((continuous_finsetSum _ fun i _ ↦ ?_).smul continuous_const)
  exact ((hc i).continuous.comp continuous_fst).mul ((e i).2.1.continuous.comp continuous_snd)

theorem continuous_sumD (hc : ∀ i, ContDiff ℝ 1 (c i)) : Continuous fun z : ℝ × Space n ↦ riesz n (∑ i, fderiv ℝ (fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2) z) := by
  refine (riesz n).continuous.comp (continuous_finsetSum _ fun i _ ↦ ?_)
  have : ContDiff ℝ 1 fun z : ℝ × Space n ↦ c i z.1 * (e i : Space n → ℝ) z.2 := ((hc i).comp contDiff_fst).mul (((e i).2.1.of_le (by norm_cast)).comp contDiff_snd)
  exact this.continuous_fderiv one_ne_zero

theorem continuous_curveW (hc : ∀ i, ContDiff ℝ 1 (c i)) : Continuous fun t ↦ ∑ i, c i t • Jmap n (e i) :=
  continuous_finsetSum _ fun i _ ↦ (hc i).continuous.smul continuous_const

theorem continuous_curveD (hc : ∀ i, ContDiff ℝ 1 (c i)) : Continuous fun t ↦ ∑ i, (deriv (c i) t • Jmap n (e i) + c i t • Dmap n (e i)) :=
  continuous_finsetSum _ fun i _ ↦ (((hc i).continuous_deriv le_rfl).smul continuous_const).add ((hc i).continuous.smul continuous_const)

theorem memLp_of_sub {φ ψ : ℝ × Space n → HSpace n} {ε : ℝ} (h1 : MemLp φ 2 ((volume : Measure ℝ).prod (volume : Measure (Space n)))) (h2 : Continuous ψ)
    (h3 : eLpNorm (fun z ↦ φ z - ψ z) 2 ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal ε) : MemLp ψ 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) := by
  have h4 : MemLp (fun z ↦ φ z - ψ z) 2 ((volume : Measure ℝ).prod volume) := ⟨h1.1.sub h2.aestronglyMeasurable, h3.trans_lt ENNReal.ofReal_lt_top⟩
  have h5 : ψ = φ - fun z ↦ φ z - ψ z := by funext z; simp
  rw [h5]; exact h1.sub h4

theorem IsH1On.memLp_waveCurve (h : IsH1On volume w D univ) {K : Set (ℝ × Space n)} (hK : IsCompact K) (hw0 : ∀ z ∉ K, w z = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) (hKt : ∀ z ∈ K, t₀ ≤ z.1) :
    MemLp (waveCurve w) 2 volume := by
  refine memLp_curve h.memLp_rieszW (aestronglyMeasurable_curve h.memLp_rieszW fun ε hε ↦ ?_)
  obtain ⟨k, c, e, hc, -, h1, -⟩ := h.exists_sums hK hw0 ht₀ hKt hε
  refine ⟨_, memLp_of_sub h.memLp_rieszW (continuous_sumW e hc) h1, ?_, h1⟩
  exact (continuous_curveW e hc).aestronglyMeasurable.congr (Eventually.of_forall fun t ↦ (curve_separated c e t).2.symm)

theorem IsH1On.memLp_gradCurve (h : IsH1On volume w D univ) {K : Set (ℝ × Space n)} (hK : IsCompact K) (hw0 : ∀ z ∉ K, w z = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) (hKt : ∀ z ∈ K, t₀ ≤ z.1) :
    MemLp (gradCurve D) 2 volume := by
  refine memLp_curve h.memLp_rieszD (aestronglyMeasurable_curve h.memLp_rieszD fun ε hε ↦ ?_)
  obtain ⟨k, c, e, hc, -, -, h1⟩ := h.exists_sums hK hw0 ht₀ hKt hε
  refine ⟨_, memLp_of_sub h.memLp_rieszD (continuous_sumD e hc) h1, ?_, h1⟩
  exact (continuous_curveD e hc).aestronglyMeasurable.congr (Eventually.of_forall fun t ↦ (curve_separated_deriv e (fun i ↦ (hc i).differentiable one_ne_zero) t).2.symm)

theorem integral_curve_sub_le {φ ψ : ℝ × Space n → HSpace n} {S : ℝ → Lp (HSpace n) 2 (volume : Measure (Space n))} {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (h1 : MemLp φ 2 ((volume : Measure ℝ).prod (volume : Measure (Space n)))) (h2 : Continuous ψ) (h3 : ∀ t, MemLp (fun x ↦ ψ (t, x)) 2 volume ∧ curve volume ψ t = S t)
    (h4 : eLpNorm (fun z ↦ φ z - ψ z) 2 ((volume : Measure ℝ).prod volume) ≤ ENNReal.ofReal ε) : ∫ t in (0 : ℝ)..T, ‖curve volume φ t - S t‖ ^ 2 ≤ ε ^ 2 := by
  have a5 : MemLp (fun z ↦ φ z - ψ z) 2 ((volume : Measure ℝ).prod volume) := ⟨h1.1.sub h2.aestronglyMeasurable, h4.trans_lt ENNReal.ofReal_lt_top⟩
  have a6 : (fun t ↦ ‖curve volume φ t - S t‖ ^ 2) =ᵐ[volume] fun t ↦ ‖curve volume (fun z ↦ φ z - ψ z) t‖ ^ 2 := (ae_memLp h1).mono fun t ht ↦ by
    dsimp only
    rw [curve_sub ht (h3 t).1, (h3 t).2]
  rw [intervalIntegral.integral_of_le hT]
  refine (setIntegral_le_integral ((integrable_norm_sq_curve a5).congr a6.symm) (Eventually.of_forall fun t ↦ by positivity)).trans ?_
  rw [integral_congr_ae a6, integral_norm_sq_curve a5]
  exact integral_norm_sq_le a5 hε h4

/-- **The energy limit.** -/
theorem IsH1On.isEnergyLimit (h : IsH1On volume w D univ) {K : Set (ℝ × Space n)} (hK : IsCompact K) (hw0 : ∀ z ∉ K, w z = 0) {t₀ : ℝ} (ht₀ : 0 < t₀) (hKt : ∀ z ∈ K, t₀ ≤ z.1) {T : ℝ} (hT : 0 ≤ T) :
    OsgoodDuality.IsEnergyLimit (Jmap n) (Dmap n) T (waveCurve w) (gradCurve D) := by
  intro ε hε
  have hε' : 0 < min 1 ε := lt_min one_pos hε
  have hsq : min 1 ε ^ 2 ≤ ε := by
    have h1 := min_le_left 1 ε
    have h2 := min_le_right 1 ε
    nlinarith
  obtain ⟨k, c, e, hc, hc0, h1, h2⟩ := h.exists_sums hK hw0 ht₀ hKt hε'
  exact ⟨k, e, c, hc, hc0, (integral_curve_sub_le hT hε'.le h.memLp_rieszW (continuous_sumW e hc) (fun t ↦ curve_separated c e t) h1).trans hsq,
    (integral_curve_sub_le hT hε'.le h.memLp_rieszD (continuous_sumD e hc) (fun t ↦ curve_separated_deriv e (fun i ↦ (hc i).differentiable one_ne_zero) t) h2).trans hsq⟩

end Limit

/-! ### The coefficients and the equation -/

section Coefficients

variable {B : ℝ × Space n → (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n} {M : ℝ}

/-- The field of operators at the time `t`. -/
def opField (hB : Continuous B) (hM : ∀ z, ‖B z‖ ≤ M) (t : ℝ) : Space n →ᵇ (HSpace n →L[ℝ] HSpace n) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ opL n (B (t, x))) ((opL n).continuous.comp (hB.comp (by fun_prop))) (‖opL n‖ * M)
    fun _ ↦ ((opL n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))

theorem opField_apply (hB : Continuous B) (hM : ∀ z, ‖B z‖ ≤ M) (t : ℝ) (x : Space n) : opField hB hM t x = opL n (B (t, x)) := rfl

theorem integrable_opField (hB : Continuous B) (hM : ∀ z, ‖B z‖ ≤ M) (t : ℝ) {f g : Space n → HSpace n} (hf : MemLp f 2 (volume : Measure (Space n))) (hg : MemLp g 2 (volume : Measure (Space n))) :
    Integrable fun x ↦ ⟪opField hB hM t x (f x), g x⟫ := by
  refine ((L2.integrable_inner (𝕜 := ℝ) (mulOp volume (opField hB hM t) hf.toLp) hg.toLp)).congr ?_
  filter_upwards [coeFn_mulOp (opField hB hM t) hf.toLp, hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]

theorem coefficients (hB : Continuous B) (hM : ∀ z, ‖B z‖ ≤ M) (hsymm : ∀ z, ∀ α β : ℝ × Space n →L[ℝ] ℝ, α (B z β) = β (B z α))
    {c : ℝ} (htime : ∀ z, ContinuousLinearMap.fst ℝ ℝ (Space n) (B z (ContinuousLinearMap.fst ℝ ℝ (Space n))) ≤ -c)
    (hspace : ∀ z, ∀ b : Space n →L[ℝ] ℝ, c * ‖b‖ ^ 2 ≤ (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) (B z (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n))))
    {m : ℝ → ℝ} (hm : ∀ s t x, ‖B (s, x) - B (t, x)‖ ≤ m |s - t|) {m₂ : ℝ → ℝ} (hm₂ : ∀ s, 0 ≤ s → ‖opL n‖ * m s ≤ m₂ s) (T : ℝ) :
    OsgoodDuality.Coefficients m₂ T c (Jmap n) (Dmap n) fun t ↦ mulOp volume (opField hB hM t) := by
  refine ⟨fun s _ t _ ↦ ?_, fun t _ ↦ mulOp_symm fun x v y ↦ ?_, fun t _ e ↦ ?_, fun t _ e ↦ ?_⟩
  · have h1 : ∀ x, ‖opField hB hM t x - opField hB hM s x‖ ≤ ‖opL n‖ * m |t - s| := fun x ↦ by
      rw [opField_apply, opField_apply, ← map_sub]
      exact ((opL n).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hm t s x) (norm_nonneg _))
    exact (norm_mulOp_sub_le ((norm_nonneg _).trans (h1 0)) h1).trans (hm₂ _ (abs_nonneg _))
  · rw [opField_apply, real_inner_comm (opL n (B (t, x)) y) v, inner_opL, inner_opL]
    exact hsymm _ _ _
  · have h1 : ⟪mulOp volume (opField hB hM t) (Jmap n e), Jmap n e⟫ = ∫ x, ⟪opField hB hM t x (riesz n (timeForm e x)), riesz n (timeForm e x)⟫ := inner_mulOp_toLp _ (memLp_timeForm e) (memLp_timeForm e)
    have h2 : ‖Jmap n e‖ ^ 2 = ∫ x, ‖riesz n (timeForm e x)‖ ^ 2 := norm_sq_toLp (memLp_timeForm e)
    rw [h1, h2, ← integral_const_mul]
    refine integral_mono (integrable_opField hB hM t (memLp_timeForm e) (memLp_timeForm e)) (((memLp_two_iff_integrable_sq_norm (memLp_timeForm e).1).1 (memLp_timeForm e)).const_mul _) fun x ↦ ?_
    dsimp only
    rw [opField_apply, inner_opL_riesz, timeForm, norm_riesz_fst, map_smul, smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (htime (t, x)) (sq_nonneg ((e : Space n → ℝ) x))]
  · have h1 : ⟪mulOp volume (opField hB hM t) (Dmap n e), Dmap n e⟫ = ∫ x, ⟪opField hB hM t x (riesz n (spaceForm e x)), riesz n (spaceForm e x)⟫ := inner_mulOp_toLp _ (memLp_spaceForm e) (memLp_spaceForm e)
    have h2 : ‖Dmap n e‖ ^ 2 = ∫ x, ‖riesz n (spaceForm e x)‖ ^ 2 := norm_sq_toLp (memLp_spaceForm e)
    rw [h1, h2, ← integral_const_mul]
    refine integral_mono (((memLp_two_iff_integrable_sq_norm (memLp_spaceForm e).1).1 (memLp_spaceForm e)).const_mul _) (integrable_opField hB hM t (memLp_spaceForm e) (memLp_spaceForm e)) fun x ↦ ?_
    dsimp only
    rw [opField_apply, inner_opL_riesz, spaceForm, norm_riesz_snd]
    exact hspace (t, x) _

/-- **The equation for the curves.** -/
theorem isWeakSolution (hB : Continuous B) (hM : ∀ z, ‖B z‖ ≤ M) (hsymm : ∀ z, ∀ α β : ℝ × Space n →L[ℝ] ℝ, α (B z β) = β (B z α)) {w : ℝ × Space n → ℝ} {D : ℝ × Space n → ℝ × Space n →L[ℝ] ℝ}
    (h : IsH1On volume w D univ) {t₀ : ℝ} (ht₀ : 0 < t₀) (hw0 : ∀ z : ℝ × Space n, z.1 < t₀ → w z = 0) {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T < T')
    (heq : ∀ ψ, IsTest 1 ψ {z : ℝ × Space n | z.1 < T'} → ∫ z, D z (B z (fderiv ℝ ψ z)) = 0) :
    OsgoodDuality.IsWeakSolution (Jmap n) (Dmap n) (fun t ↦ mulOp volume (opField hB hM t)) T 1 (gradCurve D) := by
  intro e c hc hc1 hc2
  set ψ : ℝ × Space n → ℝ := fun z ↦ c z.1 * (e : Space n → ℝ) z.2 with hψ
  have hψK : tsupport ψ ⊆ Icc (-1) T ×ˢ tsupport (e : Space n → ℝ) := by
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_Icc.prod (isClosed_tsupport _))
    have hz : c z.1 * (e : Space n → ℝ) z.2 ≠ 0 := hz
    refine ⟨⟨?_, ?_⟩, subset_tsupport _ (right_ne_zero_of_mul hz)⟩
    · by_contra hcon; exact left_ne_zero_of_mul hz (hc1 _ (not_le.1 hcon).le)
    · by_contra hcon; exact left_ne_zero_of_mul hz (hc2 _ (not_le.1 hcon).le)
  have hψt : IsTest 1 ψ {z : ℝ × Space n | z.1 < T'} :=
    ⟨((hc.of_le (by norm_num)).comp contDiff_fst).mul ((e.2.1.of_le (by norm_cast)).comp contDiff_snd), (isCompact_Icc.prod e.2.2).of_isClosed_subset (isClosed_tsupport _) hψK,
      fun z hz ↦ lt_of_le_of_lt (hψK hz).1.2 hTT'⟩
  have hint : Integrable (fun z ↦ D z (B z (fderiv ℝ ψ z))) ((volume : Measure ℝ).prod (volume : Measure (Space n))) := h.integrable_flux hB.continuousOn le_rfl (hψt.mono (subset_univ _))
  have hdψ : ∀ t x, fderiv ℝ ψ (t, x) = deriv c t • timeForm e x + c t • spaceForm e x := fun t x ↦
    fderiv_separated (hc.differentiable (by norm_num) t) (e.2.1.differentiable (by simp) x)
  have h1 : ∀ᵐ t, ⟪mulOp volume (opField hB hM t) (gradCurve D t), deriv c t • Jmap n e + c t • Dmap n e⟫ = ∫ x, D (t, x) (B (t, x) (fderiv ℝ ψ (t, x))) := by
    filter_upwards [ae_memLp h.memLp_rieszD] with t ht
    have a1 : deriv c t • Jmap n e + c t • Dmap n e = (((memLp_timeForm e).const_smul (deriv c t)).add ((memLp_spaceForm e).const_smul (c t))).toLp := by
      rw [MemLp.toLp_add ((memLp_timeForm e).const_smul _) ((memLp_spaceForm e).const_smul _), MemLp.toLp_const_smul _ (memLp_timeForm e), MemLp.toLp_const_smul _ (memLp_spaceForm e)]; rfl
    rw [a1, gradCurve, curve_of_memLp ht, inner_mulOp_toLp]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have a2 : (deriv c t • (fun x ↦ riesz n (timeForm e x)) + c t • fun x ↦ riesz n (spaceForm e x)) x = riesz n (fderiv ℝ ψ (t, x)) := by
      rw [hdψ, map_add, map_smul, map_smul]; rfl
    dsimp only
    rw [a2, opField_apply, inner_opL_riesz, hsymm]
  have hD0 : ∀ᵐ t, ∀ᵐ x, t < t₀ → D (t, x) = 0 := by
    have := h.ae_eq_zero (isOpen_lt continuous_fst continuous_const : IsOpen {z : ℝ × Space n | z.1 < t₀}) (subset_univ _) (Eventually.of_forall fun z hz ↦ hw0 z hz)
    exact Measure.ae_ae_of_ae_prod this
  have h2 : ∫ t in (0 : ℝ)..T, ⟪mulOp volume (opField hB hM t) (gradCurve D t), deriv c t • Jmap n e + c t • Dmap n e⟫ = ∫ t, ∫ x, D (t, x) (B (t, x) (fderiv ℝ ψ (t, x))) := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_ae measurableSet_Ioc (h1.mono fun t ht _ ↦ ht)]
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (hD0.mono fun t ht htc ↦ ?_)
    rw [← integral_zero (Space n) ℝ (μ := volume)]
    refine integral_congr_ae (ht.mono fun x hx ↦ ?_)
    dsimp only
    rcases le_or_gt t 0 with h3 | h3
    · rw [hx (h3.trans_lt ht₀)]; rfl
    · have h4 : T < t := by by_contra hcon; exact htc ⟨h3, not_lt.1 hcon⟩
      rw [fderiv_eq_zero_of_notMem_tsupport fun hcon ↦ absurd (hψK hcon).1.2 (not_le.2 h4), map_zero, map_zero]
  rw [h2, ← integral_prod (fun z ↦ D z (B z (fderiv ℝ ψ z))) hint]
  exact heq ψ hψt

end Coefficients

/-! ### The theorem -/

/-- **Uniqueness on `ℝ × ℝⁿ`.** -/
theorem ae_eq_zero_slab {B : ℝ × Space n → (ℝ × Space n →L[ℝ] ℝ) →L[ℝ] ℝ × Space n} (hB : Continuous B) {M : ℝ} (hM : ∀ z, ‖B z‖ ≤ M) (hsymm : ∀ z, ∀ α β : ℝ × Space n →L[ℝ] ℝ, α (B z β) = β (B z α))
    {c : ℝ} (hc : 0 < c) (htime : ∀ z, ContinuousLinearMap.fst ℝ ℝ (Space n) (B z (ContinuousLinearMap.fst ℝ ℝ (Space n))) ≤ -c)
    (hspace : ∀ z, ∀ b : Space n →L[ℝ] ℝ, c * ‖b‖ ^ 2 ≤ (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n)) (B z (b ∘L ContinuousLinearMap.snd ℝ ℝ (Space n))))
    {m : ℝ → ℝ} (hm : ∀ s t x, ‖B (s, x) - B (t, x)‖ ≤ m |s - t|) {m₂ : ℝ → ℝ} (hm₂ : ∀ s, 0 ≤ s → ‖opL n‖ * m s ≤ m₂ s) (hest : DualityEstimate m₂)
    {w : ℝ × Space n → ℝ} {D : ℝ × Space n → ℝ × Space n →L[ℝ] ℝ} (h : IsH1On volume w D univ) {K : Set (ℝ × Space n)} (hK : IsCompact K) (hw0 : ∀ z ∉ K, w z = 0)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hKt : ∀ z ∈ K, t₀ ≤ z.1) {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T < T') (heq : ∀ ψ, IsTest 1 ψ {z : ℝ × Space n | z.1 < T'} → ∫ z, D z (B z (fderiv ℝ ψ z)) = 0) :
    ∀ᵐ z : ℝ × Space n, z.1 ≤ T → w z = 0 := by
  have hw1 : ∀ z : ℝ × Space n, z.1 < t₀ → w z = 0 := fun z hz ↦ hw0 z fun hc ↦ absurd (hKt z hc) (not_le.2 hz)
  have hfin := hest (spaceTest n) (Lp (HSpace n) 2 (volume : Measure (Space n))) T c 1 (Jmap n) (Dmap n) _ _ _ hT hc one_pos injective_Jmap (coefficients hB hM hsymm htime hspace hm hm₂ T)
    ((h.memLp_waveCurve hK hw0 ht₀ hKt).mono_measure Measure.restrict_le_self) ((h.memLp_gradCurve hK hw0 ht₀ hKt).mono_measure Measure.restrict_le_self)
    (isWeakSolution hB hM hsymm h ht₀ hw1 hT hTT' heq) (h.isEnergyLimit hK hw0 ht₀ hKt hT)
  have hfin' := (ae_restrict_iff' measurableSet_Ioc).1 hfin
  -- back to the function
  set S : Set (ℝ × Space n) := {z | z.1 ∈ Ioc 0 T} with hS
  have hSm : MeasurableSet S := measurable_fst measurableSet_Ioc
  set φ : ℝ × Space n → HSpace n := S.indicator fun z ↦ riesz n (w z • ContinuousLinearMap.fst ℝ ℝ (Space n)) with hφ
  have hφ2 : MemLp φ 2 ((volume : Measure ℝ).prod (volume : Measure (Space n))) := h.memLp_rieszW.indicator hSm
  have h1 : ∫ z, ‖φ z‖ ^ 2 ∂((volume : Measure ℝ).prod (volume : Measure (Space n))) = 0 := by
    rw [← integral_norm_sq_curve hφ2, ← integral_zero ℝ ℝ (μ := volume)]
    refine integral_congr_ae ?_
    filter_upwards [hfin', ae_memLp h.memLp_rieszW] with t ht1 ht2
    by_cases ht : t ∈ Ioc 0 T
    · have e1 : curve volume φ t = waveCurve w t := by
        exact curve_congr fun x ↦ indicator_of_mem (show (t, x) ∈ S from ht) _
      rw [e1, ht1 ht]; simp
    · have e2 : ∀ x : Space n, φ (t, x) = 0 := fun x ↦ indicator_of_notMem (show (t, x) ∉ S from ht) _
      have e3 : MemLp (fun x ↦ φ (t, x)) 2 (volume : Measure (Space n)) := by simp only [e2]; exact MemLp.zero
      rw [norm_sq_curve e3]; simp [e2]
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z ↦ by positivity) ((memLp_two_iff_integrable_sq_norm hφ2.1).1 hφ2)).1 h1
  refine (show ∀ᵐ z ∂((volume : Measure ℝ).prod (volume : Measure (Space n))), _ from h2.mono fun z hz hzT ↦ ?_)
  rcases le_or_gt z.1 0 with h3 | h3
  · exact hw1 z (h3.trans_lt ht₀)
  · have h4 : φ z = riesz n (w z • ContinuousLinearMap.fst ℝ ℝ (Space n)) := indicator_of_mem (show z ∈ S from ⟨h3, hzT⟩) _
    have h5 : ‖φ z‖ ^ 2 = 0 := hz
    rw [h4, norm_riesz_fst] at h5
    exact pow_eq_zero_iff two_ne_zero |>.1 h5

end Lorentz.OsgoodWavesN
