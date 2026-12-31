import Lorentz.Dominating.Examples
import Causal.Model.DominatingConverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The energy current is causal: the wave equation on `ℝ × F`

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes:
`lectures/ett/16-dominating.tex`; their labels are given between brackets.

> Let $\partial_t^2u=\Delta u$ on $\R\times\R^n$, with $u$ of class $C^2$. For $(a,b,z)=(\partial_tu,\nabla_xu,u)$, this gives the symmetric system $\partial_ta=\operatorname{div}b$,
> $\partial_tb=\nabla_xa$, $\partial_tz=a$. The energy current is $E(a,b,z)=(a^2+|b|^2+z^2,-2ab)$. […] So the light cone is the smallest one which the criterion allows.
> (`ex:energy-cones` (b))

* `uniqueAcross_of_jet`: from the uniqueness for a new unknown `J u`, made of `u` and its derivatives, to the uniqueness for `u`.
* `waveSystem G`, `waveForm_self`, `waveForm_mem`, `solvesAt_waveJet`: the symmetric system for `(∂ₜ u, ∇ₓ u, u)`, and its energy current, in the light cone.
* `image_waveForm`, **`waveForm_mem_iff`**: the energy currents are exactly the vectors of the light cone, so it is the smallest cone which the criterion allows.
* **`lightCone_dominates_waveEquation`**, `minkowski_dominates_waveEquation`: the light cones dominate `∂ₜ² u = Δ u` on `ℝ × F`, `F` Euclidean of any finite dimension, for the
  solutions of class `C^k`, `k ≥ 2`; for `F = ℝⁿ` it is Minkowski's causality.
* `lightCone_dominates_semilinearWaveEquation`: `∂ₜ² u = Δ u + G(p, u, du)`; `lightCone_dominates_linearWaveEquation`: `∂ₜ² u = Δ u + X(u) + a u + h`; `kleinGordon_example`: an
  instance.

* **`dominates_waveEquation_iff`**: in every dimension, a cone field along which `t` increases dominates `∂ₜ² u = Δ u` if and only if it contains the light cones. The necessity is
  `Causal.slopeClosed_subset_of_determinedByPast_waveEquation` (plane waves). For `F = ℝ` it is `Causal.dominates_waveEquation_real_iff`.

The equation `∂ₜ² u = Δ u` is `Causal.waveEquation F k` (`Causal.Model.DominatingConverse`).

## Hypothesis checklist

| the text | here |
|---|---|
| `ℝ × ℝⁿ` | ⚠ weakened: `ℝ × F`, `F` a Euclidean space of finite dimension, `0` included |
| `u` of class `C²` | ✓ `C^k`, `k ≥ 2` |
| the scalar product `a a' + ⟨b, b'⟩ + z z'` on the unknowns | ✓ in the energy form `waveForm`; the norm of `WaveState F` is another one, which plays no role |

## SCOPE (disclosed)

* `waveSystem` is a `FormSystem`, given by its energy form, and not a `SymmetricSystem`: the unknowns are in `ℝ × F × ℝ`, whose norm is not Euclidean.
* `LowerOrder G`: `G` is Lipschitz in `(u, du)`, locally uniformly in `p`; nothing is asked of its dependence on `p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff RealInnerProductSpace
open Causal (Equation localEquation localEquation_isSolution_iff mem_localEquation_iff zeroExt zeroExt_of_mem zeroExt_restrict_eventuallyEq ClosedConeField ConePair IsRegularCone
  coneAt slopeClosed slopePair UniqueAcross IncAt WaveAt waveEquation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace SymmetricHyperbolic

universe u v w

/-! ### An equation which becomes a system for a new unknown -/

section Jet

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {B B' : Type*} [Zero B] {𝓔 : Equation M B} {𝓔' : Equation M B'} {C : ClosedConeField E M} {u : M → B}

/-- **An equation for `u`, and an equation for `J u`**, where `J u` is a new unknown made of `u` and its derivatives. If the solutions `v` of the first on an open set
give solutions `J v` of the second, if `J v` near a point depends on `v` near this point only, and gives it back, and if `J u` is unique across the hypersurfaces of
`C`, then `u` is so. -/
theorem uniqueAcross_of_jet {J : (M → B) → M → B'} (hJ : ∀ f g p, f =ᶠ[𝓝 p] g → J f p = J g p)
    (hJ' : ∀ f g p, J f =ᶠ[𝓝 p] J g → f =ᶠ[𝓝 p] g) (hsol : ∀ V, ∀ v ∈ 𝓔.Sol V, (fun x : V ↦ J (zeroExt V v) x) ∈ 𝓔'.Sol V)
    (h : UniqueAcross C 𝓔' (J u)) : UniqueAcross C 𝓔 u := by
  have key : ∀ (V : Opens M) (p : M), p ∈ V → ∀ v ∈ 𝓔.Sol V, (∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, J (zeroExt V v) z = J u z) →
      ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ V, v ⟨z, hz⟩ = u z := fun V p hp v _ h1 ↦ by
    have h2 : J (zeroExt V v) =ᶠ[𝓝 p] J u := by
      filter_upwards [h1, V.isOpen.mem_nhds hp] with z hz hzV using hz hzV
    filter_upwards [hJ' _ _ p h2] with z hz hzV
    rw [← hz, zeroExt_of_mem hzV]
  have key' : ∀ (V : Opens M) (v : V → B) {O : Set M}, IsOpen O → O ⊆ V → (∀ z : V, (z : M) ∈ O → v z = u z) → ∀ z ∈ O,
      J (zeroExt V v) z = J u z := fun V v O hO hOV hvu z hz ↦ hJ _ _ z (by
    filter_upwards [hO.mem_nhds hz] with y hy
    rw [zeroExt_of_mem (hOV hy)]
    exact hvu ⟨y, hOV hy⟩ hy)
  constructor
  · intro V p hp v hv φ hφ hinc hvu
    refine key V p hp v hv (h.1 V p hp _ (hsol V v hv) φ hφ hinc fun z hz ↦ ?_)
    exact key' V v (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Iio) inter_subset_left (fun z hz ↦ hvu z hz.2) z ⟨z.2, hz⟩
  · intro V p hp v hv φ hφ hinc hvu
    refine key V p hp v hv (h.2 V p hp _ (hsol V v hv) φ hφ hinc fun z hz ↦ ?_)
    exact key' V v (hφ.continuousOn.isOpen_inter_preimage V.isOpen isOpen_Ioi) inter_subset_left (fun z hz ↦ hvu z hz.2) z ⟨z.2, hz⟩

end Jet

/-! ### The system of the wave equation -/

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

variable (F) in
/-- The unknowns `(a, b, z) = (∂ₜ u, ∇ₓ u, u)`. -/
abbrev WaveState := ℝ × F × ℝ

variable (F) in
/-- The component `a`. -/
def stA : WaveState F →L[ℝ] ℝ := .fst ℝ ℝ (F × ℝ)

variable (F) in
/-- The component `b`. -/
def stB : WaveState F →L[ℝ] F := (ContinuousLinearMap.fst ℝ F ℝ).comp (.snd ℝ ℝ (F × ℝ))

variable (F) in
/-- The component `z`. -/
def stZ : WaveState F →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ F ℝ).comp (.snd ℝ ℝ (F × ℝ))

variable (F) in
/-- **The energy form of the system `∂ₜ a = div b`, `∂ₜ b = ∇ₓ a`, `∂ₜ z = a`**, for the inner product `a a' + ⟨b, b'⟩ + z z'`. -/
def waveForm : WaveState F →L[ℝ] WaveState F →L[ℝ] ℝ × F :=
  (ContinuousLinearMap.compL ℝ (WaveState F) ℝ (ℝ × F) (.inl ℝ ℝ F)) ∘L ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (stA F) (stA F) +
      (Lorentz.innerForm F).bilinearComp (stB F) (stB F) + (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (stZ F) (stZ F)) -
    (ContinuousLinearMap.compL ℝ (WaveState F) F (ℝ × F) (.inr ℝ ℝ F)) ∘L (((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp (stA F) (stB F)) +
      ((ContinuousLinearMap.lsmul ℝ ℝ).bilinearComp (stA F) (stB F)).flip)

theorem waveForm_apply (w w' : WaveState F) : waveForm F w w' =
    (w.1 * w'.1 + ⟪w.2.1, w'.2.1⟫ + w.2.2 * w'.2.2, -(w.1 • w'.2.1 + w'.1 • w.2.1)) := by
  have : waveForm F w w' = ((w.1 * w'.1 + ⟪w.2.1, w'.2.1⟫ + w.2.2 * w'.2.2, (0 : F)) : ℝ × F) - ((0 : ℝ), w.1 • w'.2.1 + w'.1 • w.2.1) := rfl
  rw [this]; simp

/-- **The energy current of the wave equation** (`ex:energy-cones` (b)): `E(a, b, z) = (a² + |b|² + z², -2 a b)`. -/
theorem waveForm_self (a : ℝ) (b : F) (z : ℝ) : waveForm F (a, b, z) (a, b, z) = (a ^ 2 + ‖b‖ ^ 2 + z ^ 2, -(2 * a) • b) := by
  rw [waveForm_apply, real_inner_self_eq_norm_sq]
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; module

/-- **It is in the light cone.** -/
theorem waveForm_mem {w : WaveState F} (hw : w ≠ 0) : waveForm F w w ∈ slopeClosed F 1 := by
  obtain ⟨a, b, z⟩ := w
  rw [waveForm_self]
  have h1 : ‖-(2 * a) • b‖ = 2 * |a| * ‖b‖ := by rw [norm_smul, norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 := sq_nonneg (|a| - ‖b‖)
  have h3 := sq_abs a
  refine ⟨fun h ↦ hw ?_, ?_⟩
  · have h4 : a ^ 2 + ‖b‖ ^ 2 + z ^ 2 = 0 := congrArg Prod.fst h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg ‖b‖, sq_nonneg z]
    have hz : z = 0 := by nlinarith [sq_nonneg a, sq_nonneg ‖b‖, sq_nonneg z]
    have hb : ‖b‖ = 0 := by nlinarith [sq_nonneg a, sq_nonneg ‖b‖, sq_nonneg z]
    rw [ha, hz, norm_eq_zero.1 hb]; rfl
  · simp only [h1, one_mul]
    nlinarith [sq_nonneg z]

/-- **The energy currents are exactly the vectors of the light cone**; the light-like ones are obtained with `z = 0`, `|a| = |b|`. -/
theorem image_waveForm : (fun w ↦ waveForm F w w) '' {w | w ≠ 0} = slopeClosed F 1 := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw ↦ waveForm_mem hw) fun v hv ↦ ?_
  have ht := Causal.fst_pos_of_slopeClosed one_pos hv
  have hx : ‖v.2‖ ≤ v.1 := by simpa using hv.2
  set a := √(v.1 / 2) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = v.1 / 2 := Real.sq_sqrt (by positivity)
  set b : F := -((2 * a)⁻¹ • v.2) with hb
  have hb2 : ‖b‖ ^ 2 ≤ v.1 / 2 := by
    rw [hb, norm_neg, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, inv_pow, mul_pow, ha2, inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v.2]
  refine ⟨(a, b, √(v.1 / 2 - ‖b‖ ^ 2)), fun h ↦ ha0.ne' (congrArg Prod.fst h), ?_⟩
  simp only [waveForm_self]
  refine Prod.ext ?_ ?_
  · simp only [Real.sq_sqrt (sub_nonneg.2 hb2), ha2]; ring
  · have h2 : 2 * a ≠ 0 := by positivity
    simp only [hb]
    rw [neg_smul, smul_neg, neg_neg, smul_inv_smul₀ h2]

/-- The covector `a dt + ⟨b, ·⟩` of the unknowns `(a, b, z)`: it is `du`. -/
def stCovector : WaveState F →L[ℝ] ℝ × F →L[ℝ] ℝ :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × F) ℝ (.fst ℝ ℝ F)) ∘L stA F +
    ((ContinuousLinearMap.compL ℝ (ℝ × F) F ℝ).flip (.snd ℝ ℝ F)) ∘L Lorentz.innerForm F ∘L stB F

theorem stCovector_apply (w : WaveState F) (v : ℝ × F) : stCovector w v = v.1 * w.1 + ⟪w.2.1, v.2⟫ := rfl

/-- **The lower order terms**: `G(p, u, du)`, Lipschitz in `(u, du)`, locally uniformly in `p`. Nothing is asked of the dependence on `p`. -/
def LowerOrder (G : ℝ × F → ℝ → (ℝ × F →L[ℝ] ℝ) → ℝ) : Prop :=
  ∀ (p₀ : ℝ × F) (z₀ : ℝ × (ℝ × F →L[ℝ] ℝ)), ∃ K, ∃ Z ∈ 𝓝 z₀, ∀ᶠ p in 𝓝 p₀, LipschitzOnWith K (fun z : ℝ × (ℝ × F →L[ℝ] ℝ) ↦ G p z.1 z.2) Z

/-- **The system for `(a, b, z) = (∂ₜ u, ∇ₓ u, u)`** of the equation `∂ₜ² u = Δ u + G(p, u, du)`: `∂ₜ a = div b + G`, `∂ₜ b = ∇ₓ a`, `∂ₜ z = a`. -/
def waveSystem (G : ℝ × F → ℝ → (ℝ × F →L[ℝ] ℝ) → ℝ) (hG : LowerOrder G) : FormSystem (ℝ × F) (ℝ × F) (WaveState F) where
  form _ _ := waveForm F
  source p z := G p z.2.2 (stCovector z) • stA F + z.1 • stZ F
  symm _ _ w w' := by
    change waveForm F w w' = waveForm F w' w
    rw [waveForm_apply, waveForm_apply, real_inner_comm, add_comm (w.1 • _)]
    simp only [mul_comm]
  contDiffOn_form x₀ := by
    refine (contDiffOn_const (c := waveForm F)).congr fun p _ ↦ ?_
    simp only [readForm, chartD_self]
    ext <;> rfl
  lipschitz_source p₀ z₀ := by
    obtain ⟨K, Z, hZ, h⟩ := hG p₀ (z₀.2.2, stCovector z₀)
    let L : WaveState F →L[ℝ] ℝ × (ℝ × F →L[ℝ] ℝ) := (stZ F).prod stCovector
    refine ⟨‖(ContinuousLinearMap.toSpanSingleton ℝ (stA F))‖₊ * (K * ‖L‖₊) +
      ‖(ContinuousLinearMap.toSpanSingleton ℝ (stZ F))‖₊ * ‖stA F‖₊, L ⁻¹' Z, L.continuous.continuousAt hZ, h.mono fun p hp ↦ ?_⟩
    refine LipschitzOnWith.add ?_ ?_
    · exact (ContinuousLinearMap.toSpanSingleton ℝ (stA F)).lipschitz.comp_lipschitzOnWith
        (hp.comp L.lipschitz.lipschitzOnWith (mapsTo_preimage L Z))
    · exact ((ContinuousLinearMap.toSpanSingleton ℝ (stZ F)).lipschitz.comp (stA F).lipschitz).lipschitzOnWith

/-! ### The derivatives of second order -/

variable [FiniteDimensional ℝ F] {f g : ℝ × F → ℝ} {p : ℝ × F} {k : ℕ∞ω} {G : ℝ × F → ℝ → (ℝ × F →L[ℝ] ℝ) → ℝ}

omit [FiniteDimensional ℝ F] in
theorem iteratedDeriv_two_slice (hf : ContDiffAt ℝ 2 f p) :
    iteratedDeriv 2 (fun s ↦ f (s, p.2)) p.1 = fderiv ℝ (fderiv ℝ f) p (1, 0) (1, 0) :=
  Causal.iteratedDeriv_two_line (g := f) (c := fun s ↦ (s, p.2)) (fun s ↦ (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2)) hf

theorem laplacian_slice (hf : ContDiffAt ℝ 2 f p) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ F) :
    Laplacian.laplacian (fun x ↦ f (p.1, x)) p.2 = ∑ i, fderiv ℝ (fderiv ℝ f) p (0, e i) (0, e i) := by
  have hl : ∀ x : F, HasFDerivAt (fun x : F ↦ (p.1, x)) (ContinuousLinearMap.inr ℝ ℝ F) x := fun x ↦ hasFDerivAt_prodMk_right p.1 x
  have h1 : fderiv ℝ (fun x ↦ f (p.1, x)) =ᶠ[𝓝 p.2] fun x ↦ (fderiv ℝ f (p.1, x)).comp (.inr ℝ ℝ F) := by
    have h2 : ∀ᶠ x in 𝓝 p.2, ContDiffAt ℝ 2 f (p.1, x) := (hl p.2).continuousAt.eventually (hf.eventually (by simp))
    filter_upwards [h2] with x hx
    exact (HasFDerivAt.comp (f := fun x : F ↦ (p.1, x)) x (hx.differentiableAt two_ne_zero).hasFDerivAt (hl x)).fderiv
  have h3 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h4 : HasFDerivAt (fun x ↦ (fderiv ℝ f (p.1, x)).comp (.inr ℝ ℝ F)) _ p.2 :=
    ((ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip (.inr ℝ ℝ F)).hasFDerivAt.comp p.2 (HasFDerivAt.comp (f := fun x : F ↦ (p.1, x)) p.2 h3 (hl p.2))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, h1.fderiv_eq, h4.fderiv]
  rfl

/-- The trace of an endomorphism of `ℝ × F`. -/
theorem traceL_prod {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ F) (T : ℝ × F →L[ℝ] ℝ × F) :
    traceL (ℝ × F) T = (T (1, 0)).1 + ∑ i, ⟪e i, (T (0, e i)).2⟫ := by
  classical
  rw [traceL_apply, LinearMap.trace_eq_matrix_trace ℝ ((Basis.singleton Unit ℝ).prod e.toBasis), Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]

/-! ### The wave equation -/

/-- **The new unknown** `(∂ₜ f, ∇ₓ f, f)`. -/
def waveJet (f : ℝ × F → ℝ) (p : ℝ × F) : WaveState F :=
  (fderiv ℝ f p (1, 0), (InnerProductSpace.toDual ℝ F).symm ((fderiv ℝ f p).comp (.inr ℝ ℝ F)), f p)

theorem inner_waveJet (f : ℝ × F → ℝ) (p : ℝ × F) (y : F) : ⟪(waveJet f p).2.1, y⟫ = fderiv ℝ f p (0, y) :=
  InnerProductSpace.toDual_symm_apply

theorem stCovector_waveJet (f : ℝ × F → ℝ) (p : ℝ × F) : stCovector (waveJet f p) = fderiv ℝ f p := by
  ext v
  · simp [stCovector_apply, waveJet]
  · rw [ContinuousLinearMap.comp_apply, stCovector_apply, inner_waveJet]; simp

theorem hasFDerivAt_waveJet (hf : ContDiffAt ℝ 2 f p) : ContDiffAt ℝ 1 (waveJet f) p ∧ ∀ v : ℝ × F,
    (fderiv ℝ (waveJet f) p v).1 = fderiv ℝ (fderiv ℝ f) p v (1, 0) ∧
    (∀ y, ⟪(fderiv ℝ (waveJet f) p v).2.1, y⟫ = fderiv ℝ (fderiv ℝ f) p v (0, y)) ∧ (fderiv ℝ (waveJet f) p v).2.2 = fderiv ℝ f p v := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) p := hf.fderiv_right (by norm_num)
  let R₀ : (F →L[ℝ] ℝ) →ₗ[ℝ] F :=
    { toFun := (InnerProductSpace.toDual ℝ F).symm, map_add' := map_add _, map_smul' := fun c l ↦ by simp }
  let R : (ℝ × F →L[ℝ] ℝ) →L[ℝ] F := LinearMap.toContinuousLinearMap R₀ ∘L
    (ContinuousLinearMap.compL ℝ F (ℝ × F) ℝ).flip (.inr ℝ ℝ F)
  let A : (ℝ × F →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × F)
  have e : waveJet f = fun p ↦ (A (fderiv ℝ f p), R (fderiv ℝ f p), f p) := rfl
  have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt
  have h3 := (A.hasFDerivAt.comp p h2).prodMk ((R.hasFDerivAt.comp p h2).prodMk (hf.differentiableAt two_ne_zero).hasFDerivAt)
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [e]
    exact (A.contDiff.contDiffAt.comp p h1).prodMk ((R.contDiff.contDiffAt.comp p h1).prodMk (hf.of_le (by norm_num)))
  · have h4 : fderiv ℝ (waveJet f) p = _ := h3.fderiv
    rw [h4]
    exact ⟨rfl, fun y ↦ InnerProductSpace.toDual_symm_apply, rfl⟩

variable (k G) in
/-- `f` is of class `C^k` at `p`, and `∂ₜ² f = Δ f + G(p, f, df)` at `p`. -/
def SemilinearWaveAt (f : ℝ × F → ℝ) (p : ℝ × F) : Prop :=
  ContDiffAt ℝ k f p ∧ iteratedDeriv 2 (fun s ↦ f (s, p.2)) p.1 = Laplacian.laplacian (fun x ↦ f (p.1, x)) p.2 + G p (f p) (fderiv ℝ f p)

theorem SemilinearWaveAt.congr (f g : ℝ × F → ℝ) (p : ℝ × F) (h : f =ᶠ[𝓝 p] g) (hf : SemilinearWaveAt k G f p) : SemilinearWaveAt k G g p := by
  have h1 : (fun s ↦ f (s, p.2)) =ᶠ[𝓝 p.1] fun s ↦ g (s, p.2) :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s, p.2)).continuousAt.eventually h
  have h2 : (fun x ↦ f (p.1, x)) =ᶠ[𝓝 p.2] fun x ↦ g (p.1, x) :=
    (by fun_prop : Continuous fun x : F ↦ (p.1, x)).continuousAt.eventually h
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, ?_⟩
  rw [← (h1.iteratedDeriv 2).self_of_nhds, hf.2, h.self_of_nhds, h.fderiv_eq]
  exact congrArg (· + _) (InnerProductSpace.laplacian_congr_nhds h2).self_of_nhds

variable (F k G) in
/-- **The semilinear wave equation** `∂ₜ² u = Δ u + G(p, u, du)` on `ℝ × F`, with the solutions of class `C^k`, `2 ≤ k`. -/
def semilinearWaveEquation : Equation (ℝ × F) ℝ := localEquation (SemilinearWaveAt k G) SemilinearWaveAt.congr

theorem semilinearWaveEquation_isSolution_iff : (semilinearWaveEquation F k G).IsSolution f ↔ ContDiff ℝ k f ∧
    ∀ t x, iteratedDeriv 2 (fun s ↦ f (s, x)) t = Laplacian.laplacian (fun y ↦ f (t, y)) x + G (t, x) (f (t, x)) (fderiv ℝ f (t, x)) :=
  localEquation_isSolution_iff.trans ⟨fun h ↦ ⟨contDiff_iff_contDiffAt.2 fun p ↦ (h p).1, fun t x ↦ (h (t, x)).2⟩,
    fun h p ↦ ⟨h.1.contDiffAt, h.2 p.1 p.2⟩⟩

/-- **A solution of the wave equation gives a solution of the symmetric system.** -/
theorem solvesAt_waveJet (hk : 2 ≤ k) (hG : LowerOrder G) (h : SemilinearWaveAt k G f p) : (waveSystem G hG).SolvesAt (waveJet f) p := by
  have hf : ContDiffAt ℝ 2 f p := h.1.of_le hk
  obtain ⟨h1, h2⟩ := hasFDerivAt_waveJet hf
  refine ⟨contMDiffAt_iff_contDiffAt.2 h1, fun w' ↦ ?_⟩
  rw [dMap_eq_fderiv]
  set D := fderiv ℝ (waveJet f) p
  let e := stdOrthonormalBasis ℝ F
  have e1 : ∀ v, ((waveForm F).flip w' ∘L D) v = waveForm F (D v) w' := fun v ↦ rfl
  have hsym := hf.isSymmSndFDerivAt (by simp)
  have e2 : traceL (ℝ × F) ((waveForm F).flip w' ∘L D) = w'.1 * G p (f p) (fderiv ℝ f p) + fderiv ℝ f p (1, 0) * w'.2.2 := by
    rw [traceL_prod e]
    simp only [e1, waveForm_apply, (h2 _).1, (h2 _).2.1, (h2 _).2.2, inner_neg_right, inner_add_right, real_inner_smul_right]
    have e3 : ∑ i, fderiv ℝ (fderiv ℝ f) p (0, e i) (1, 0) * ⟪e i, w'.2.1⟫ = fderiv ℝ (fderiv ℝ f) p (0, w'.2.1) (1, 0) := by
      have h3 : ((0 : ℝ), w'.2.1) = ∑ i, ⟪e i, w'.2.1⟫ • ((0 : ℝ), e i) := by
        have h4 := congrArg (ContinuousLinearMap.inr ℝ ℝ F) (e.sum_repr' w'.2.1)
        simpa only [map_sum, map_smul, ContinuousLinearMap.inr_apply] using h4.symm
      conv_rhs => rw [h3]
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, mul_comm]
    have e4 : ∀ i, ⟪e i, (D (0, e i)).2.1⟫ = fderiv ℝ (fderiv ℝ f) p (0, e i) (0, e i) := fun i ↦ by
      rw [real_inner_comm]; exact (h2 _).2.1 _
    simp only [e4, Finset.sum_neg_distrib, Finset.sum_add_distrib, e3, ← Finset.mul_sum]
    rw [← laplacian_slice hf e, ← iteratedDeriv_two_slice hf, h.2, hsym (0, w'.2.1) (1, 0)]
    ring
  refine e2.trans ?_
  change _ = G p (f p) (stCovector (waveJet f p)) * w'.1 + fderiv ℝ f p (1, 0) * w'.2.2
  rw [stCovector_waveJet, mul_comm w'.1]

/-- **The solutions of the wave equation are unique across the hypersurfaces of the light cones.** -/
theorem semilinearWaveEquation_uniqueAcross (hk : 2 ≤ k) (hG : LowerOrder G) (hf : (semilinearWaveEquation F k G).IsSolution f) :
    UniqueAcross (slopePair F 1 1 one_pos le_rfl).causal (semilinearWaveEquation F k G) f := by
  refine uniqueAcross_of_jet (J := waveJet) (𝓔' := (waveSystem G hG).equation) (fun f g p h ↦ ?_) (fun f g p h ↦ ?_) (fun V v hv ↦ ?_) ?_
  · simp only [waveJet, h.fderiv_eq, h.self_of_nhds]
  · exact h.mono fun q hq ↦ congrArg (fun w : WaveState F ↦ w.2.2) hq
  · exact mem_localEquation_iff.2 fun p hp ↦ solvesAt_waveJet hk hG (hv p hp)
  · refine FormSystem.uniqueAcross ((FormSystem.isSolution_iff _).2 fun p ↦ solvesAt_waveJet hk hG (localEquation_isSolution_iff.1 hf p)) fun p w hw ↦ ?_
    exact waveForm_mem hw

/-- **The light cones dominate the semilinear wave equation** `∂ₜ² u = Δ u + G(p, u, du)` on `ℝ × F`, at every solution of class `C^k`, `k ≥ 2`. -/
theorem lightCone_dominates_semilinearWaveEquation (hk : 2 ≤ k) (hG : LowerOrder G) :
    (slopePair F 1 1 one_pos le_rfl).causality.DominatesEquation (semilinearWaveEquation F k G) := fun _ hf ↦
  (semilinearWaveEquation_uniqueAcross hk hG hf).dominates lightCone_regular

/-! ### Without lower order terms -/

theorem waveAt_iff : WaveAt k f p ↔ SemilinearWaveAt k (fun _ _ _ ↦ 0) f p := by rw [WaveAt, SemilinearWaveAt, add_zero]

omit [FiniteDimensional ℝ F] in
theorem lowerOrder_zero : LowerOrder fun (_ : ℝ × F) _ _ ↦ (0 : ℝ) := fun _ _ ↦
  ⟨0, univ, univ_mem, Eventually.of_forall fun _ ↦ (LipschitzWith.const 0).lipschitzOnWith⟩

/-- **The light cones dominate the wave equation** `∂ₜ² u = Δ u` on `ℝ × F`, `F` Euclidean of any finite dimension, at every solution of class `C^k`, `k ≥ 2`
(`ex:energy-cones` (b)). -/
theorem lightCone_dominates_waveEquation (hk : 2 ≤ k) :
    (slopePair F 1 1 one_pos le_rfl).causality.DominatesEquation (waveEquation F k) := fun f hf ↦
  Causal.Causality.Dominates.of_sol_subset (E := semilinearWaveEquation F k fun _ _ _ ↦ 0) (fun _ _ hv p hp ↦ waveAt_iff.1 (hv p hp))
    (lightCone_dominates_semilinearWaveEquation hk lowerOrder_zero f
      (localEquation_isSolution_iff.2 fun p ↦ waveAt_iff.1 (localEquation_isSolution_iff.1 hf p)))

/-- **Minkowski's causality dominates the wave equation on `ℝ × ℝⁿ`**, for every `n`. -/
theorem minkowski_dominates_waveEquation (n : ℕ) (hk : 2 ≤ k) :
    (Causal.minkowski n).DominatesEquation (waveEquation (EuclideanSpace ℝ (Fin n)) k) :=
  Causal.slopePair_one_one_causality n ▸ lightCone_dominates_waveEquation hk

/-- **Which cone fields dominate the wave equation**, on `ℝ × F`, `F` Euclidean of any finite dimension: let `t` increase along the closed cone field, and `u` be a solution of
class `C^k`, `2 ≤ k ≤ ∞`. The causality of the cone field dominates the equation at `u` if and only if each of its fibres contains the light cone. -/
theorem dominates_waveEquation_iff (hk : 2 ≤ k) (hk' : k ≤ ∞) (hf : (waveEquation F k).IsSolution f) {P : ConePair (ℝ × F) (ℝ × F)}
    (ht : ∀ p w : ℝ × F, w ∈ coneAt P.causal.carrier p → 0 < w.1) :
    P.causality.Dominates (waveEquation F k) f ↔ ∀ p : ℝ × F, slopeClosed F 1 ⊆ coneAt P.causal.carrier p := by
  refine ⟨fun h p ↦ Causal.slopeClosed_subset_of_determinedByPast_waveEquation hk hk' hf h.1 (ht p), fun h ↦ ?_⟩
  refine (lightCone_dominates_waveEquation hk f hf).of_faster fun U x y hxy ↦ ?_
  exact Causal.ConeLe.mono hxy (union_subset_union_left _ fun z hz ↦ h z.1 hz) Subset.rfl

omit [FiniteDimensional ℝ F] in
/-- **The light cones are the smallest which the criterion allows** (`ex:energy-cones` (b)): a closed cone field contains the energy currents `E(a, b, z)`, if and only if
it contains the light cones. -/
theorem waveForm_mem_iff (C : ClosedConeField (ℝ × F) (ℝ × F)) :
    (∀ (p : ℝ × F) (w : WaveState F), w ≠ 0 → (⟨p, waveForm F w w⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ C.carrier) ↔
      (slopePair F 1 1 one_pos le_rfl).causal.carrier ⊆ C.carrier := by
  refine ⟨?_, fun h p w hw ↦ h (show waveForm F w w ∈ slopeClosed F 1 from waveForm_mem hw)⟩
  rintro h ⟨p, v⟩ hv
  obtain ⟨w, hw, h1⟩ := (image_waveForm (F := F)).symm.subset (show (v : ℝ × F) ∈ slopeClosed F 1 from hv)
  have h2 : (v : ℝ × F) = waveForm F w w := h1.symm
  subst h2
  exact h p w hw

/-! ### Linear lower order terms -/

omit [FiniteDimensional ℝ F] in
/-- `X(u) + a u + h` is of lower order, if `X` and `a` are continuous. Nothing is asked of `h`. -/
theorem lowerOrder_linear {X : ℝ × F → ℝ × F} {a h : ℝ × F → ℝ} (hX : Continuous X) (ha : Continuous a) :
    LowerOrder fun p s ℓ ↦ ℓ (X p) + a p * s + h p := fun p₀ z₀ ↦ by
  refine ⟨(‖X p₀‖₊ + 1) + (‖a p₀‖₊ + 1), univ, univ_mem, ?_⟩
  filter_upwards [hX.norm.continuousAt.eventually_lt_const (lt_add_one ‖X p₀‖), ha.norm.continuousAt.eventually_lt_const (lt_add_one ‖a p₀‖)]
    with p h1 h2
  refine LipschitzOnWith.of_dist_le_mul fun z _ z' _ ↦ ?_
  have e : z.2 (X p) + a p * z.1 + h p - (z'.2 (X p) + a p * z'.1 + h p) = (z - z').2 (X p) + a p * (z - z').1 := by
    simp only [Prod.snd_sub, Prod.fst_sub, sub_apply]; ring
  rw [Real.dist_eq, e, dist_eq_norm]
  have b1 : |(z - z').2 (X p)| ≤ ‖z - z'‖ * (‖X p₀‖ + 1) :=
    ((z - z').2.le_opNorm _).trans (mul_le_mul (norm_snd_le _) h1.le (norm_nonneg _) (norm_nonneg _))
  have b2 : |a p * (z - z').1| ≤ (‖a p₀‖ + 1) * ‖z - z'‖ := by
    rw [abs_mul]; exact mul_le_mul h2.le ((Real.norm_eq_abs _).symm.trans_le (norm_fst_le _)) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add b1 b2).trans_eq ?_)
  push_cast
  ring

/-- **The light cones dominate `∂ₜ² u = Δ u + X(u) + a u + h`**, `X` and `a` continuous, `h` any function, at every solution. -/
theorem lightCone_dominates_linearWaveEquation (hk : 2 ≤ k) {X : ℝ × F → ℝ × F} {a h : ℝ × F → ℝ} (hX : Continuous X) (ha : Continuous a) :
    (slopePair F 1 1 one_pos le_rfl).causality.DominatesEquation (semilinearWaveEquation F k fun p s ℓ ↦ ℓ (X p) + a p * s + h p) :=
  lightCone_dominates_semilinearWaveEquation hk (lowerOrder_linear hX ha)

/-- **An instance**: `cos t` is a solution of the equation of Klein and Gordon `∂ₜ² u = Δ u - u` on `ℝ × F`, and the light cones dominate the equation there. -/
theorem kleinGordon_example : (semilinearWaveEquation F ∞ fun p s ℓ ↦ ℓ ((fun _ ↦ 0) p) + (fun _ ↦ -1) p * s + (fun _ ↦ 0) p).IsSolution
      (fun p ↦ Real.cos p.1) ∧ (slopePair F 1 1 one_pos le_rfl).causality.Dominates
        (semilinearWaveEquation F ∞ fun p s ℓ ↦ ℓ ((fun _ ↦ 0) p) + (fun _ ↦ -1) p * s + (fun _ ↦ 0) p) fun p ↦ Real.cos p.1 := by
  have h : (semilinearWaveEquation F ∞ fun p s ℓ ↦ ℓ ((fun _ ↦ 0) p) + (fun _ ↦ -1) p * s + (fun _ ↦ 0) p).IsSolution fun p ↦ Real.cos p.1 := by
    refine semilinearWaveEquation_isSolution_iff.2 ⟨Real.contDiff_cos.comp contDiff_fst, fun t x ↦ ?_⟩
    have h1 : iteratedDeriv 2 (fun s : ℝ ↦ Real.cos s) t = -Real.cos t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
    simp only [h1, InnerProductSpace.laplacian_const]
    simp
  exact ⟨h, lightCone_dominates_linearWaveEquation (by norm_cast) continuous_const continuous_const _ h⟩

end SymmetricHyperbolic
