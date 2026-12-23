import Lorentz.QuasilinearEquation.Theorems

/-!
# The equation: instances

Programme target T-loc-quasilinear-equation (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

1. **The wave equation**, `waveG`: `g = m`. `formTrace_minkowskiForm`: the operator is `-∂_t² + Δ`. `planeWave_isSolution`: the plane
   waves `φ(t + ⟨a, x⟩)`, `|a| = 1`; `sq_not_isSolution`: not `t²`. `waveCausality_waveG`: its causality is Minkowski's.
2. **`not_uniqueNear_sqrt`**: `UniqueNear` is false for `m^{μν} ∂_μ ∂_ν u = -12 |u|^{1/2}`, which has the smooth solutions `0` and `t⁴`.
3. **A metric that depends on `u` and `du`**: `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u = t`, on the band `{a < t < b}`: a GHD and an
   m-GHD of its data on `{t = 0}`, in every dimension (`exData_isGHD`, `exData_isMGHD`).
   `instance_ers_remark_4_67`: Remark 4.67, second part, applied; `not_followsSolution_reverse`: it needs its hypothesis on the
   time orientations.
4. **Theorems 4.79 and 4.80 with every hypothesis proved**, `sol` the solutions of the wave equation, in dimension `0 + 1`
   (`waveData_instance`).

## SCOPE (disclosed)

* 4 is an ordinary differential equation, `u'' = 0`; there the hypotheses of the theorems hold for an elementary reason. (The MUGHD is
  the whole line, which is not stated.) In dimension `1 + d`, `d ≥ 1`, `hlocal` and `hstep` need uniqueness for the wave equation. Near a
  point it is `Quasilinear.smoothUniqueNear` (`Lorentz.WaveUniqueness`), from which they are not derived here; of the hypotheses only `hex` is
  proved, for the data of 3. That they are consistent for the wave equation is argued in
  the SCOPE of `Theorems`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ### The wave equation -/

/-- `g(u, du) = m`: (4.61) is the wave equation `m^{μν} ∂_μ ∂_ν u = F(u, du)`. -/
def waveG (_ : ℝ) (_ : (ℝ × X) →L[ℝ] ℝ) : (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ := minkowskiForm X

theorem waveG_isLorentzForm (a : ℝ) (p : (ℝ × X) →L[ℝ] ℝ) : IsLorentzForm (waveG X a p) :=
  (minkowski X).isLorentzForm_form (0 : ℝ × X)

theorem contDiff_waveG (n : ℕ∞ω) : ContDiff ℝ n (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ waveG X p.1 p.2) := contDiff_const

theorem waveG_isSubluminal : IsSubluminal (waveG X) := fun _ _ _ _ _ h ↦ h

variable [FiniteDimensional ℝ X]

/-- **`m^{μν} T_{μν} = -T_{00} + ∑_i T_{ii}`**, for an orthonormal basis of `X`: the sign of the wave operator,
`-∂_t² + Δ`. -/
theorem formTrace_minkowskiForm {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ X)
    (T : (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ) :
    formTrace (minkowskiForm X) T = -T (1, 0) (1, 0) + ∑ i, T (0, e i) (0, e i) := by
  classical
  have hb : (minkowskiForm X).IsInvertible := (waveG_isLorentzForm X 0 0).isInvertible
  have hr : ∀ v, raise (minkowskiForm X) T v = (-T v (1, 0), ∑ i, T v (0, e i) • e i) := fun v ↦ by
    refine (eq_raise hb fun w ↦ ?_).symm
    have hw : w = w.1 • ((1, 0) : ℝ × X) + ∑ i, inner ℝ (e i) w.2 • ((0, e i) : ℝ × X) := by
      refine Prod.ext (by simp [Prod.fst_sum]) ?_
      simpa [Prod.snd_sum] using (e.sum_repr' w.2).symm
    conv_rhs => rw [hw]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    simp [sum_inner, inner_smul_left, mul_comm]
  let B := (Basis.singleton Unit ℝ).prod e.toBasis
  rw [formTrace, LinearMap.trace_eq_matrix_trace ℝ B, Matrix.trace, Fintype.sum_sum_type]
  simp [B, LinearMap.toMatrix_apply, hr]

/-- `t + ⟨a, x⟩`. -/
def phase (a : X) : (ℝ × X) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ X + (innerForm X a) ∘L ContinuousLinearMap.snd ℝ ℝ X

omit [FiniteDimensional ℝ X] in
@[simp] theorem phase_apply (a : X) (x : ℝ × X) : phase X a x = x.1 + inner ℝ a x.2 := rfl

/-- **The wave operator on `φ(t + ⟨a, x⟩)`** is `(|a|² - 1) φ''(t + ⟨a, x⟩)`. -/
theorem formTrace_comp_phase (a : X) {φ φ' φ'' : ℝ → ℝ} (h1 : ∀ s, HasDerivAt φ (φ' s) s)
    (h2 : ∀ s, HasDerivAt φ' (φ'' s) s) (x : ℝ × X) :
    fderiv ℝ (fun y ↦ φ (phase X a y)) x = φ' (phase X a x) • phase X a ∧
      formTrace (minkowskiForm X) (fderiv ℝ (fderiv ℝ fun y ↦ φ (phase X a y)) x) =
        (‖a‖ ^ 2 - 1) * φ'' (phase X a x) := by
  have e1 : ∀ y, fderiv ℝ (fun y ↦ φ (phase X a y)) y = φ' (phase X a y) • phase X a := fun y ↦
    ((h1 _).comp_hasFDerivAt y (phase X a).hasFDerivAt).fderiv
  refine ⟨e1 x, ?_⟩
  have e2 : fderiv ℝ (fderiv ℝ fun y ↦ φ (phase X a y)) x =
      (phase X a).smulRight (φ'' (phase X a x) • phase X a) := by
    rw [show fderiv ℝ (fun y ↦ φ (phase X a y)) = fun y ↦ φ' (phase X a y) • phase X a from funext e1]
    refine (((h2 _).comp_hasFDerivAt x (phase X a).hasFDerivAt).smul_const (phase X a)).fderiv.trans ?_
    ext v w <;> simp [mul_comm, mul_left_comm]
  have hn : minkowskiForm X (-1, a) = phase X a := by
    ext w <;> simp
  have hb : (minkowskiForm X).IsInvertible := (waveG_isLorentzForm X 0 0).isInvertible
  rw [e2, formTrace_smulRight hb hn, phase_apply X a (-1, a), real_inner_self_eq_norm_sq]
  ring

/-- **Solutions of the wave equation**: every plane wave `φ(t + ⟨a, x⟩)`, `|a| = 1`, `φ` smooth, on every open set. -/
theorem planeWave_isSolution {a : X} (ha : ‖a‖ = 1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (U : Opens (ℝ × X)) :
    IsSolution (waveG X) (fun _ _ ↦ 0) U fun x ↦ φ (phase X a x) := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  refine ⟨(hφ.comp (phase X a).contDiff).contDiffOn, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ ?_⟩
  have := (formTrace_comp_phase X a (fun s ↦ (hφ.differentiable (by simp) s).hasDerivAt)
    (fun s ↦ (h1.differentiable (by simp) s).hasDerivAt) x).2
  rw [ha] at this
  exact this.trans (by ring)

/-- `t²` solves the wave equation on no non-empty open set. -/
theorem sq_not_isSolution {U : Opens (ℝ × X)} (hU : (U : Set (ℝ × X)).Nonempty) :
    ¬ IsSolution (waveG X) (fun _ _ ↦ 0) U fun x ↦ phase X 0 x ^ 2 := fun h ↦ by
  obtain ⟨x, hx⟩ := hU
  have h1 := (formTrace_comp_phase X 0 (φ := fun s ↦ s ^ 2) (φ' := fun s ↦ 2 * s) (φ'' := fun _ ↦ 2)
    (fun s ↦ by simpa using hasDerivAt_pow 2 s) (fun s ↦ by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)) x).2
  have h2 := h1.symm.trans (h.equation x hx)
  norm_num at h2

/-- **`UniqueNear` is not true for every continuous `F`**: for `m^{μν} ∂_μ ∂_ν u = -12 |u|^{1/2}` the smooth solutions `0`
and `t⁴` have the same data on `{t = 0}`. So a regularity of `F` is a hypothesis where `UniqueNear` is proved: `F` is locally
Lipschitz in `Quasilinear.uniqueNear` (`Lorentz.WaveUniqueness.Linear`), and this one is not. -/
theorem not_uniqueNear_sqrt : ¬ UniqueNear (waveG X) (fun a _ ↦ -12 * √|a|) := fun H ↦ by
  have d1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * s ^ 3) s := fun s ↦ by simpa using hasDerivAt_pow 4 s
  have d2 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s ^ 3) (12 * s ^ 2) s := fun s ↦ by
    have h := (hasDerivAt_pow 3 s).const_mul (4 : ℝ)
    rwa [show (4 : ℝ) * ((3 : ℕ) * s ^ (3 - 1)) = 12 * s ^ 2 by norm_num; ring] at h
  have F4 := formTrace_comp_phase X 0 d1 d2
  have h4 : IsSolution (waveG X) (fun a _ ↦ -12 * √|a|) ⊤ fun x ↦ phase X 0 x ^ 4 := by
    refine ⟨((phase X 0).contDiff.pow 4).contDiffOn, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ (F4 x).2.trans ?_⟩
    have e : |phase X 0 x ^ 4| = (phase X 0 x ^ 2) ^ 2 := by rw [abs_of_nonneg (by positivity)]; ring
    simp only [e]
    rw [Real.sqrt_sq (by positivity), norm_zero]
    ring
  have h0 : IsSolution (waveG X) (fun a _ ↦ -12 * √|a|) ⊤ fun _ ↦ 0 := by
    refine ⟨contDiffOn_const, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ ?_⟩
    simp
  have key := H ⊤ _ _ (phase X 0) h4 h0 (phase X 0).contDiff.contDiffOn (fun x _ hx ↦ ⟨by simp only [hx]; norm_num, by
    rw [(F4 x).1, hx]; simp⟩) 0 trivial (map_zero _) ⟨(-1, 0), by
      change minkowskiForm X (-1, 0) (-1, 0) < 0
      simp, by
      rw [(phase X 0).fderiv]
      change minkowskiForm X (-1, 0) = _
      ext w <;> simp⟩
  have hc : Continuous fun s : ℝ ↦ ((s, 0) : ℝ × X) := by fun_prop
  have h5 : ∀ᶠ s : ℝ in 𝓝 0, s ^ 4 = 0 := by
    have := (hc.tendsto 0).eventually key
    simpa using this
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have := @h6 (ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
  have : 0 < (ε / 2) ^ 4 := by positivity
  linarith

/-- **For the wave equation the causality of every function is Minkowski's.** -/
theorem waveCausality_waveG (u : ℝ × X → ℝ) :
    waveCausality (waveG_isSubluminal X) u = (minkowskiTime X).causality := by
  have h : IsHyperbolicOn (waveG X) u ⊤ := ⟨fun _ _ ↦ waveG_isLorentzForm X _ _, continuousOn_const⟩
  let σ : TimeOrientation (metric h) := (minkowskiTime X).restrict ⊤
  have h1 : IsForwardCausalityOf (waveG X) (minkowskiTime X).causality u ⊤ := by
    refine ⟨h, σ, fun _ ↦ one_pos, (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).2 fun O hO x y ↦ ?_⟩
    have := (minkowskiTime X).restrict_ambientCausality_iff hO ⟨x, trivial⟩ ⟨y, trivial⟩
    exact ⟨this.1.symm, this.2.symm⟩
  have := (isForwardCausalityOf_iff (waveG_isSubluminal X) h _).1 h1
  apply Causal.causality_eq_of_toPrecausality
  ext O x y
  · exact (this O le_top x y).1.symm
  · exact (this O le_top x y).2.symm

/-! ### `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `u = t` -/

omit [FiniteDimensional ℝ X] in
/-- **`u = t` solves `g^{μν}(u, du) ∂_μ ∂_ν u = 0`** for the metric `exG`, which depends on `u` and `du`. -/
theorem exU_isSolution (U : Opens (ℝ × X)) : IsSolution (exG X) (fun _ _ ↦ 0) U (exU X) :=
  ⟨contDiff_fst.contDiffOn, fun _ _ ↦ exG_isLorentzForm X _ _, fun x _ ↦ by rw [fderiv_fderiv_exU, formTrace_zero]⟩

/-- **The data of `u = t` on `S = {t = 0}`**: `f₀ = 0`, `α₀ = dt`, for `exG`. -/
def exData : WaveData (exG X) X X :=
  WaveData.ofSolution (exU_isSolution X ⊤) (ι := graphMap (0 : X))
    (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (graphMap (0 : X)).continuous)
    (graphMap (0 : X)).contDiff.contMDiff (by simp [finrank_prod, add_comm]) (fun _ ↦ trivial) fun p v hv ↦ by
      have e := diffAt_graphMap (0 : X) p v
      have key : ∀ z : ℝ × X, z = graphMap (0 : X) v → 0 < field (exG X) (exU X) (graphMap (0 : X) p) z z := by
        rintro _ rfl
        have h0 : (v : X) ≠ 0 := hv
        have h1 : 0 < inner ℝ (show X from v) (show X from v) := by rw [real_inner_self_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 h0) 2
        rw [field_exU, stretchForm_apply]
        simp only [graphMap_apply, inner_zero_left, mul_zero, neg_zero, zero_add]
        positivity
      exact key _ e

theorem exData_surface : (exData X).surface = {z : ℝ × X | z.1 = 0} := range_graphMap_zero

theorem exData_isAcausal : (minkowskiTime X).causality.IsAcausal (exData X).surface := by
  rw [exData_surface]
  intro x hx y hy h
  have h1 := minkowskiTime_norm_le_of_le h
  rw [show x.1 = 0 from hx, show y.1 = 0 from hy, sub_zero, norm_le_zero_iff, sub_eq_zero] at h1
  exact Prod.ext ((show x.1 = 0 from hx).trans (show y.1 = 0 from hy).symm) h1.symm

/-- **A GHD of a genuinely quasilinear equation**: `u = t` on the band `{a < t < b}`, `a < 0 < b`, in every dimension. The
hypothesis `hex` of Theorems 4.79 and 4.80 holds for these data. -/
theorem exData_isGHD {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (exData X).IsGHD (fun _ _ ↦ 0) (band X a b) (exU X) :=
  ⟨⟨exU_isSolution X _, fun _ _ ↦ ⟨rfl, rfl⟩⟩, by rw [exData_surface]; exact zero_subset_band X ha hb,
    exU_isHyperbolicOn X _, bandTime X a b, bandTime_globallyHyperbolic X a b, by
      rw [exData_surface]; exact bandTime_isTimelikeCauchyOn X ha hb (by simp)⟩

/-- It is also an m-GHD. -/
theorem exData_isMGHD {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (exData X).IsMGHD (fun _ _ ↦ 0) (band X a b) (exU X) := by
  have h := ((exData X).isGHD_iff (exG_isSubluminal X) (contDiff_exG X ∞)).1 (exData_isGHD X ha hb)
  refine ((exData X).isMGHD_iff (exG_isSubluminal X) (contDiff_exG X ∞) (exData_isAcausal X)).2 ⟨⟨h.1, ?_⟩, h.2⟩
  rw [exData_surface]
  exact minkowskiTime_isCauchySurfaceOn_band X ha hb

/-- **Remark 4.67, second part, applied**: `u₁ = u₂ = t`, on `U₁ = {-1 < t < 1}` and `U₂ = {-2 < t < 2}`, both time-oriented to
increasing `t`; every hypothesis is proved. -/
theorem instance_ers_remark_4_67 : ∀ x ∈ band X (-1) 1 ⊓ band X (-2) 2,
    (x ∈ (bandTime X (-1) 1).ambientCausality.Jplus (band X (-1) 1) {z : ℝ × X | z.1 = 0} →
      x ∈ (bandTime X (-2) 2).ambientCausality.Jplus (band X (-2) 2) {z : ℝ × X | z.1 = 0}) ∧
    (x ∈ (bandTime X (-1) 1).ambientCausality.Jminus (band X (-1) 1) {z : ℝ × X | z.1 = 0} →
      x ∈ (bandTime X (-2) 2).ambientCausality.Jminus (band X (-2) 2) {z : ℝ × X | z.1 = 0}) := by
  have hle : band X (-1) 1 ≤ band X (-2) 2 := fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨h1, h2, h3⟩ := (band_isCommonDevelopment X hle (fun _ _ ↦ rfl)).edge
  exact ers_remark_4_67_orientation_of_sameOrientationAt _ _ (contDiff_exG X 1) contDiff_fst.contDiffOn
    (bandTime_globallyHyperbolic X _ _) (bandTime_isCauchySurface X (by norm_num) one_pos)
    (by rw [inf_eq_left.2 hle]; exact isPreconnected_band X _ _)
    (sameOrientationAt_of_forward ((exG_isSubluminal X).isSubluminalOn (exU_isHyperbolicOn X _)) (fun _ ↦ one_pos)
      (fun _ ↦ one_pos) (x := (0, 0)) (by constructor <;> norm_num) (by constructor <;> norm_num) rfl) h1 h2 h3

omit [FiniteDimensional ℝ X] in
/-- **The condition on the time orientations cannot be dropped**: with the opposite orientation of the same metric, `≤` does
not follow the solution. -/
theorem not_followsSolution_reverse : ¬ Causal.Causality.FollowsSolution (bandTime X (-1) 1).ambientCausality
    (bandTime X (-1) 1).reverse.ambientCausality (fun O : Opens (ℝ × X) ↦ EqOn (exU X) (exU X) O)
      (band X (-1) 1 ⊓ band X (-1) 1) := fun H ↦ by
  rw [inf_idem, TimeOrientation.reverse_ambientCausality] at H
  have h0 : ((0, 0) : ℝ × X) ∈ band X (-1) 1 := by constructor <;> norm_num
  have h1 : ((1 / 2, 0) : ℝ × X) ∈ band X (-1) 1 := by constructor <;> norm_num
  have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ band X (-1) 1))) (band X (-1) 1) = ⊤ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩
  have key : (bandTime X (-1) 1).ambientCausality.le (band X (-1) 1) (0, 0) (1 / 2, 0) := by
    refine ((bandTime X (-1) 1).ambientCausality_le_iff le_rfl ⟨_, h0⟩ ⟨_, h1⟩).2 ?_
    rw [e, bandTime_le_iff]
    have := bandClock_strictMono (show (0 : ℝ) < 1 / 2 by norm_num)
    simp only [sub_self, norm_zero]
    linarith
  have h2 : (bandTime X (-1) 1).ambientCausality.le (band X (-1) 1) (1 / 2, 0) (0, 0) := H (fun _ _ ↦ rfl) key
  have h3 := ((bandTime X (-1) 1).ambientCausality_le_iff le_rfl ⟨_, h1⟩ ⟨_, h0⟩).1 h2
  rw [e, bandTime_le_iff] at h3
  have h4 := bandClock_strictMono (show (0 : ℝ) < 1 / 2 by norm_num)
  have h5 := (norm_nonneg _).trans h3
  simp only at h5
  linarith

/-! ### Dimension `0 + 1`: every hypothesis of Theorems 4.79 and 4.80 -/

/-- The data `u = 0`, `du = dt` on `S = {t = 0}` for the wave equation. -/
def waveData : WaveData (waveG X) X X :=
  WaveData.ofSolution (g := waveG X) (F := fun _ _ ↦ 0) (u := exU X) (U := ⊤)
    ⟨contDiff_fst.contDiffOn, fun _ _ ↦ waveG_isLorentzForm X _ _, fun x _ ↦ by
      rw [fderiv_fderiv_exU, formTrace_zero]⟩ (ι := graphMap (0 : X))
    (IsEmbedding.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (graphMap (0 : X)).continuous)
    (graphMap (0 : X)).contDiff.contMDiff (by simp [finrank_prod, add_comm]) (fun _ ↦ trivial)
    fun p v hv ↦ (minkowski_slice_isSpacelikeHypersurface X).val_pos p v hv

theorem waveData_surface : (waveData X).surface = {z : ℝ × X | z.1 = 0} := range_graphMap_zero

section ZeroDim

variable [Subsingleton X]

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
/-- A preconnected open set is an interval of times. -/
theorem mem_of_isPreconnected {U : Set (ℝ × X)} (hU : IsPreconnected U) {x y z : ℝ × X} (hx : x ∈ U) (hy : y ∈ U)
    (h1 : x.1 ≤ z.1) (h2 : z.1 ≤ y.1) : z ∈ U := by
  obtain ⟨w, hw, e⟩ := (hU.image Prod.fst continuousOn_fst).ordConnected.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨h1, h2⟩
  rwa [Prod.ext e (Subsingleton.elim _ _)] at hw

/-- **Theorems 4.79 and 4.80 applied in dimension `0 + 1`**, every hypothesis proved, the three edge hypotheses
included, for `sol` the solutions of the equation: `u'' = 0`, `u(0) = 0`, `u'(0) = 1`. -/
theorem waveData_instance :
    (∃ U u, (waveData X).IsMUGHD (fun _ _ ↦ 0) U u) ∧ ∃ U u, (waveData X).IsMaximalMGHD (fun _ _ ↦ 0) U u := by
  haveI := FiniteDimensional.proper ℝ X
  haveI : PreconnectedSpace X := inferInstance
  set D := waveData X with hDdef
  have hsub := waveG_isSubluminal X
  have hg := contDiff_waveG X ∞
  have hS : D.surface = {z : ℝ × X | z.1 = 0} := waveData_surface X
  have h0 : ((0, 0) : ℝ × X) ∈ D.surface := by rw [hS]; rfl
  have hac : (minkowskiTime X).causality.IsAcausal D.surface := by
    rw [hS, ← exData_surface]; exact exData_isAcausal X
  have mle : ∀ {O : Opens (ℝ × X)} {x y : ℝ × X}, (minkowskiTime X).causality.le O x y → x.1 ≤ y.1 := fun h ↦ by
    exact sub_nonneg.1 ((norm_nonneg _).trans (minkowskiTime_norm_le_of_le h))
  -- a preconnected open set that contains `S` is an m-GHD domain
  have geom : ∀ U : Opens (ℝ × X), D.surface ⊆ U → IsPreconnected (U : Set (ℝ × X)) →
      (minkowskiTime X).causality.GloballyHyperbolicOn U ∧
        (minkowskiTime X).causality.IsCauchySurfaceOn U D.surface := fun U hSU hU ↦ by
    have hc : (minkowskiTime X).causality.CausallyConvexIn (U : Set (ℝ × X)) ⊤ :=
      ⟨fun _ _ ↦ trivial, fun p hp q hq z hz ↦ by
        have hz := Causal.Causality.mem_diamond.1 hz
        exact mem_of_isPreconnected X hU hp hq (mle hz.1) (mle hz.2)⟩
    refine ⟨.of_causallyConvexIn (B := ⊤) (minkowskiTime X).causality_causallyArcConnected
      (Causal.Causality.globallyHyperbolicOn_top.2 minkowskiTime_globallyHyperbolic) hc, ?_⟩
    rw [hS] at hSU ⊢
    exact .of_causallyConvexIn (B := ⊤) minkowskiTime_isCauchySurface hc hSU
  have conn : ∀ (U : Opens (ℝ × X)) u, Causal.IsDevelopment (D.Solves fun _ _ ↦ 0) (waveCausality hsub) D.surface U u →
      IsPreconnected (U : Set (ℝ × X)) := fun U u h ↦
    Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface h.subset h.cauchy
  have ghd : ∀ (U : Opens (ℝ × X)) u, D.Solves (fun _ _ ↦ 0) U u → D.surface ⊆ U → IsPreconnected (U : Set (ℝ × X)) →
      D.IsGHD (fun _ _ ↦ 0) U u := fun U u h1 h2 h3 ↦ by
    refine (D.isGHD_iff hsub hg).2 ⟨⟨h1, h2, ?_⟩, ?_⟩ <;> rw [waveCausality_waveG]
    exacts [(geom U h2 h3).2, (geom U h2 h3).1]
  have conn' : ∀ (U : Opens (ℝ × X)) u, D.IsGHD (fun _ _ ↦ 0) U u → IsPreconnected (U : Set (ℝ × X)) := fun U u h ↦
    conn U u ((D.isGHD_iff hsub hg).1 h).1
  -- the solutions are affine in time
  have hess : ∀ (U : Opens (ℝ × X)) u, D.Solves (fun _ _ ↦ 0) U u → ∀ x ∈ U, fderiv ℝ (fderiv ℝ u) x = 0 :=
    fun U u h x hx ↦ by
      have h1 : formTrace (minkowskiForm X) (fderiv ℝ (fderiv ℝ u) x) = 0 := h.1.equation x hx
      rw [formTrace_minkowskiForm X (stdOrthonormalBasis ℝ X)] at h1
      have e : ∀ i, ((0, stdOrthonormalBasis ℝ X i) : ℝ × X) = 0 := fun i ↦ Prod.ext rfl (Subsingleton.elim _ _)
      simp only [e, map_zero, Finset.sum_const_zero, add_zero, neg_eq_zero] at h1
      have e2 : ∀ v : ℝ × X, v = v.1 • (1, 0) := fun v ↦ Prod.ext (by simp) (Subsingleton.elim _ _)
      refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
      rw [e2 v, e2 w, map_smul, map_smul, smul_apply, h1]
      simp
  have uniq : ∀ (O U₁ U₂ : Opens (ℝ × X)) u₁ u₂, D.Solves (fun _ _ ↦ 0) U₁ u₁ → D.Solves (fun _ _ ↦ 0) U₂ u₂ →
      O ≤ U₁ ⊓ U₂ → D.surface ⊆ O → IsPreconnected (O : Set (ℝ × X)) → EqOn u₁ u₂ O :=
    fun O U₁ U₂ u₁ u₂ h₁ h₂ hO hSO hc ↦ by
      obtain ⟨p, hp⟩ := h0
      have hpO : D.emb p ∈ O := hSO ⟨p, rfl⟩
      have d1 := h₁.2 p (hO hpO).1
      have d2 := h₂.2 p (hO hpO).2
      have s1 : ContDiffOn ℝ ∞ u₁ O := h₁.1.contDiffOn.mono fun x hx ↦ (hO hx).1
      have s2 : ContDiffOn ℝ ∞ u₂ O := h₂.1.contDiffOn.mono fun x hx ↦ (hO hx).2
      have df : ∀ {u : ℝ × X → ℝ}, ContDiffOn ℝ ∞ u O → DifferentiableOn ℝ (fderiv ℝ u) O := fun h x hx ↦
        (((h.contDiffAt (O.isOpen.mem_nhds hx)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
          one_ne_zero).differentiableWithinAt
      have e1 : EqOn (fderiv ℝ u₁) (fderiv ℝ u₂) O := O.isOpen.eqOn_of_fderiv_eq hc (df s1) (df s2)
        (fun x hx ↦ by rw [hess U₁ u₁ h₁ x (hO hx).1, hess U₂ u₂ h₂ x (hO hx).2]) hpO (d1.2.trans d2.2.symm)
      exact O.isOpen.eqOn_of_fderiv_eq hc (s1.differentiableOn (by simp)) (s2.differentiableOn (by simp)) e1 hpO
        (d1.1.trans d2.1.symm)
  have inter : ∀ (U₁ U₂ : Opens (ℝ × X)) u₁ u₂, D.IsGHD (fun _ _ ↦ 0) U₁ u₁ → D.IsGHD (fun _ _ ↦ 0) U₂ u₂ →
      D.IsGHD (fun _ _ ↦ 0) (U₁ ⊓ U₂) u₁ ∧ EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × X)) := fun U₁ U₂ u₁ u₂ h₁ h₂ ↦ by
    have hc : IsPreconnected ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) := by
      have e : ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) = (fun t : ℝ ↦ ((t, 0) : ℝ × X)) ''
          ((fun t : ℝ ↦ ((t, 0) : ℝ × X)) ⁻¹' (U₁ ⊓ U₂ : Opens (ℝ × X))) := by
        ext z
        have hz : z = (z.1, 0) := Prod.ext rfl (Subsingleton.elim _ _)
        exact ⟨fun h ↦ ⟨z.1, by change (z.1, 0) ∈ U₁ ⊓ U₂; rwa [← hz], hz.symm⟩, fun ⟨t, ht, e⟩ ↦ e ▸ ht⟩
      rw [e]
      refine (OrdConnected.isPreconnected ⟨fun s hs t ht r hr ↦ ?_⟩).image _ (by fun_prop)
      exact ⟨mem_of_isPreconnected X (conn' _ _ h₁) hs.1 ht.1 hr.1 hr.2,
        mem_of_isPreconnected X (conn' _ _ h₂) hs.2 ht.2 hr.1 hr.2⟩
    have hSO : D.surface ⊆ (U₁ ⊓ U₂ : Opens (ℝ × X)) := subset_inter h₁.2.1 h₂.2.1
    exact ⟨ghd _ _ (D.solves_solutionRestricts inf_le_left h₁.1) hSO hc, uniq _ U₁ U₂ _ _ h₁.1 h₂.1 le_rfl hSO hc⟩
  have hex : ∃ U u, D.IsGHD (fun _ _ ↦ 0) U u := ⟨⊤, exU X, ghd ⊤ (exU X) (WaveData.ofSolution_solves _ _ _ _ _ _)
    (subset_univ _) isPreconnected_univ⟩
  have hDm : ∀ U u, D.IsGHD (fun _ _ ↦ 0) U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
      (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface :=
    fun U u h ↦ have G := geom U h.2.1 (conn' U u h)
      ⟨U, le_rfl, h.2.1, G.1, TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) G.2⟩
  have hG : ∀ U u, Causal.IsDevelopment (D.Solves fun _ _ ↦ 0) (waveCausality hsub) D.surface U u →
      (waveCausality hsub u).GloballyHyperbolicOn U := fun U u h ↦ by
    rw [waveCausality_waveG]; exact (geom U h.subset (conn U u h)).1
  have hlocal : ∀ U₁ u₁ U₂ u₂, D.IsMGHD (fun _ _ ↦ 0) U₁ u₁ → D.IsGHD (fun _ _ ↦ 0) U₂ u₂ →
      ∃ O ≤ U₁ ⊓ U₂, D.IsGHD (fun _ _ ↦ 0) O u₁ ∧ EqOn u₁ u₂ O := fun U₁ u₁ U₂ u₂ h₁ h₂ ↦
    ⟨U₁ ⊓ U₂, le_rfl, inter U₁ U₂ u₁ u₂ h₁.1 h₂⟩
  have hstay : ∀ U₁ u₁ U₂ u₂, D.IsMGHD (fun _ _ ↦ 0) U₁ u₁ → D.IsGHD (fun _ _ ↦ 0) U₂ u₂ → ∀ O ≤ U₁ ⊓ U₂,
      D.IsGHD (fun _ _ ↦ 0) O u₁ → EqOn u₁ u₂ O →
      (waveCausality hsub u₁).FrontierStaysIn U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) := by
    intro U₁ u₁ U₂ u₂ h₁ h₂ O _ _ _ q hq
    have hc := conn' _ _ (inter U₁ U₂ u₁ u₂ h₁.1 h₂).1
    have hSO : D.surface ⊆ (U₁ ⊓ U₂ : Opens (ℝ × X)) := subset_inter h₁.1.2.1 h₂.2.1
    rw [waveCausality_waveG]
    refine ⟨fun _ r hr ↦ ?_, fun _ r hr ↦ ?_⟩
    · obtain ⟨⟨⟨_, rfl, h1⟩, s, hs, h2⟩, -⟩ := hr
      exact mem_of_isPreconnected X hc (hSO hs) hq.2 (mle h2) (mle h1)
    · obtain ⟨⟨⟨_, rfl, h1⟩, s, hs, h2⟩, -⟩ := hr
      exact mem_of_isPreconnected X hc hq.2 (hSO hs) (mle h1) (mle h2)
  have hstep : ∀ U₁ u₁ U₂ u₂, D.IsMGHD (fun _ _ ↦ 0) U₁ u₁ → D.IsGHD (fun _ _ ↦ 0) U₂ u₂ → ∀ O ≤ U₁ ⊓ U₂,
      D.IsGHD (fun _ _ ↦ 0) O u₁ → EqOn u₁ u₂ O →
      (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦
        ∃ O' ≤ U₁ ⊓ U₂, D.IsGHD (fun _ _ ↦ 0) O' u₁ ∧ EqOn u₁ u₂ O' ∧ O < O') := by
    intro U₁ u₁ U₂ u₂ h₁ h₂ O hO _ _ p hp _
    obtain ⟨a, b⟩ := inter U₁ U₂ u₁ u₂ h₁.1 h₂
    refine ⟨U₁ ⊓ U₂, le_rfl, a, b, lt_of_le_of_ne hO ?_⟩
    rintro rfl
    exact ((U₁ ⊓ U₂).isOpen.frontier_eq ▸ hp.1).2 hp.2
  exact ⟨D.ers_theorem_4_79_printed hsub hg hac hex hDm hG hlocal hstay hstep,
    D.ers_theorem_4_80_printed hsub hg hac hex hDm hG hlocal hstay hstep⟩

end ZeroDim

end Quasilinear

end Lorentz
