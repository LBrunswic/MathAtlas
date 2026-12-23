import Lorentz.VacuumReduced.Data

/-!
# The reduced system of the vacuum equation, and uniqueness for metrics `-dt² + h(t, y)`

Target T-loc-vacuum-reduced-system (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* **`reduced_system`**: for a Ricci-flat metric `B = -dt² + h(t, y)`, in a parallel frame `A`, the transport equations of `A` and `ω` and the equations of
  evolution of `F_j = 𝓡(∂_t, k_j)`, `G_ij = 𝓡(k_i, k_j)`, with the left sides and the signs of `SymmetricHyperbolic.exists_nhds_forall_eq_zero_maxwell`, for
  `Y = ∂_t`, `X_i = A k_i`, `H = gramInv B k`. The right sides are functions of `(A, ω, 𝓡)` and `H`, without a derivative.
* **`IsGaussianForm.eventuallyEq_of_slice`**: two such metrics, equal with their time derivatives at `t = 0` near `(0, y₀)`, are equal near `(0, y₀)`.

For the differences of the unknowns the proof takes `X_i = A₁ k_i`: the equations of the second solution have `A₂ k_i` in place of `A₁ k_i`, and the terms
`∂_{(A₁ - A₂) k_i} F₂`, `∂_{(A₁ - A₂) k_i} G₂` are `O(|A₁ - A₂|)`. `transportRhs`, `electricRhs`, `magneticRhs` are the right sides, with these
terms; they are C¹ functions of the unknowns, hence the estimates (`exists_lipschitz_along`).

## Hypothesis checklist (`IsGaussianForm.eventuallyEq_of_slice`)

| the target | here |
|---|---|
| metrics of class C^∞ | ⚠ weakened: C³ at `(0, y₀)` |
| `B = -dt² + h(t, y)`, `h` positive definite | ✓ carried, `IsGaussianForm` |
| `Ric = 0` near `(0, y₀)` | ✓ carried, for both |
| the same first jet at `t = 0` | ⚠ weakened: `B₁ = B₂`, `∂_t B₁ = ∂_t B₂` there |
| `K` of finite dimension | ✓ carried |

## SCOPE (disclosed)

* The neighbourhood on which the metrics are equal depends on both; no domain of dependence is given.
* No existence theorem. No cosmological constant.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter ContinuousLinearMap
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-! ### The reduced system of one metric -/

section System

variable [FiniteDimensional ℝ K] {B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ} {y₀ : K} {A : ℝ × K → ℝ × K →L[ℝ] ℝ × K}
  {ι : Type*} [Fintype ι]

/-- The components `F_j = 𝓡(∂_t, k_j)` of the curvature in the frame `A`, for the basis `k` of `K`. -/
abbrev sliceElectric (B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ) (A : ℝ × K → ℝ × K →L[ℝ] ℝ × K) (k : Module.Basis ι ℝ K) :
    ℝ × K → ι → ℝ × K →L[ℝ] ℝ × K := frameElectric (christoffel B) A (1, 0) fun i ↦ (0, k i)

/-- The components `G_ij = 𝓡(k_i, k_j)` of the curvature in the frame `A`, for the basis `k` of `K`. -/
abbrev sliceMagnetic (B : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ) (A : ℝ × K → ℝ × K →L[ℝ] ℝ × K) (k : Module.Basis ι ℝ K) :
    ℝ × K → ι → ι → ℝ × K →L[ℝ] ℝ × K := frameMagnetic (christoffel B) A fun i ↦ (0, k i)

-- without this the unifier unfolds these definitions
attribute [local irreducible] christoffel frameConn frameCurvature gramInv connAct

/-- **The vacuum equation in a parallel frame**, for a Ricci-flat metric `B = -dt² + h(t, y)` of class C³. With `ω` the connection and `𝓡` the curvature in
the parallel frame `A`, `F_j = 𝓡(∂_t, k_j)`, `G_ij = 𝓡(k_i, k_j)`, `X_i = A k_i` and `H` the inverse of the Gram matrix of `h(0, y)`, near `(0, y₀)`:

* `∂_t A u = -A ω(u)∂_t`; `∂_t ω(u)v = 𝓡(∂_t, u)v - ω(ω(u)∂_t)v`;
* `∂_t F_j - ∑ i l, H i l ∂_{X_i} G_lj = ∑ i l, H i l [ω(k_i) · 𝓡](k_l, k_j)`;
* `∂_t G_ij - (∂_{X_i} F_j - ∂_{X_j} F_i) = [ω(k_i) · 𝓡](∂_t, k_j) - [ω(k_j) · 𝓡](∂_t, k_i)`.

`Ric = 0` is used for the third equation only. -/
theorem reduced_system (h : IsGaussianForm B y₀) (hB : ContDiffAt ℝ 3 B (0, y₀))
    (hRic : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ricciTrace (curvature (christoffel B) p) = 0) (hA : IsParallelFrame (christoffel B) 2 A y₀)
    (k : Module.Basis ι ℝ K) : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀),
      (∀ u, fderiv ℝ A p (1, 0) u = -A p (frameConn (christoffel B) A p u (1, 0))) ∧
      (∀ u v, fderiv ℝ (frameConn (christoffel B) A) p (1, 0) u v =
        frameCurvature (christoffel B) A p (1, 0) u v - frameConn (christoffel B) A p (frameConn (christoffel B) A p u (1, 0)) v) ∧
      (∀ j, fderiv ℝ (sliceElectric B A k) p (1, 0) j - ∑ i, ∑ l, gramInv B k p i l • fderiv ℝ (sliceMagnetic B A k) p (A p (0, k i)) l j =
        ∑ i, ∑ l, gramInv B k p i l •
          connAct (frameCurvature (christoffel B) A p) (frameConn (christoffel B) A p (0, k i)) (0, k l) (0, k j)) ∧
      ∀ i j, fderiv ℝ (sliceMagnetic B A k) p (1, 0) i j -
          (fderiv ℝ (sliceElectric B A k) p (A p (0, k i)) j - fderiv ℝ (sliceElectric B A k) p (A p (0, k j)) i) =
        connAct (frameCurvature (christoffel B) A p) (frameConn (christoffel B) A p (0, k i)) (1, 0) (0, k j) -
          connAct (frameCurvature (christoffel B) A p) (frameConn (christoffel B) A p (0, k j)) (1, 0) (0, k i) := by
  classical
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨g1, s1, z1⟩ := h.christoffel_spec hB
  have hi := h.isInvertible hB.continuousAt
  have hc : ContinuousAt (christoffel B) (0, y₀) := g1.continuousAt
  have hft : ∀ {P : ℝ × K → Prop}, (∀ᶠ p in 𝓝 ((0 : ℝ), y₀), P p) → ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), P (0, p.2) := fun hP ↦
    eventually_foot (eventually_slice hP)
  filter_upwards [hA.fderiv_time (by norm_num) hc z1 s1, hA.fderiv_frameConn_time (g1.of_le (by norm_num)) z1 s1,
    hB.eventually (by simp), g1.eventually (by simp), s1, h.symm.eventually_nhds, hi.eventually_nhds, hA.contDiffAt, hA.isInvertible.eventually_nhds,
    hRic.eventually_nhds, hA.frameConn_time (by norm_num) hc z1, hA.apply_time (by norm_num) hc z1,
    h.frame_gram (hB.of_le (by norm_num)) (hA.of_le (by norm_num)), hft h.time, hft hi]
    with p a1 a2 b1 b2 b3 b4 b5 c1 c2 c3 c4 c5 c6 c7 c8
  have c1' : ContDiffAt ℝ 1 A p := c1.of_le (by norm_num)
  refine ⟨a1, a2, fun j ↦ ?_, fun i j ↦ ?_⟩
  · have key := fderiv_frameElectric_sub b1 b4 b5 c1' c2 c3 (sliceBasis k) (h := gramInv B k p) (by rw [sliceBasis_none]; exact c4)
      (by rw [c6, sliceBasis_none, c7]) (fun i ↦ by rw [c6, sliceBasis_none, c7, sliceBasis_some]; exact neg_zero)
      (fun i j ↦ by simp only [c6, sliceBasis_some]; exact gramInv_mul c8 c7 i j) j
    simp only [sliceBasis_none, sliceBasis_some, c5] at key
    exact key
  · have key := fderiv_frameMagnetic_sub b2 c1' c2 b3 (e₀ := ((1 : ℝ), (0 : K))) c4 (fun i ↦ ((0 : ℝ), k i)) i j
    rw [c5] at key
    exact key

end System

/-! ### The right sides as functions of `(A, ω, 𝓡)` -/

section Fields

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The values of `(A, ω, 𝓡)`. -/
abbrev FrameSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  (V →L[ℝ] V) × (V →L[ℝ] V →L[ℝ] V) × (V →L[ℝ] V →L[ℝ] V →L[ℝ] V)

theorem contDiff_connAct_apply {n : ℕ∞ω} (a b c : V) : ContDiff ℝ n fun x : FrameSpace V ↦ connAct x.2.2 (x.2.1 c) a b := by
  have e : (fun x : FrameSpace V ↦ connAct x.2.2 (x.2.1 c) a b) = fun x ↦
      (x.2.1 c) ∘L (x.2.2 a b) - x.2.2 (x.2.1 c a) b - x.2.2 a (x.2.1 c b) - (x.2.2 a b) ∘L (x.2.1 c) := by
    funext x; ext u; rfl
  rw [e]
  have h1 : ContDiff ℝ n fun x : FrameSpace V ↦ x.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ n fun x : FrameSpace V ↦ x.2.2 := contDiff_snd.comp contDiff_snd
  have h3 : ∀ c, ContDiff ℝ n fun x : FrameSpace V ↦ x.2.1 c := fun c ↦ h1.clm_apply contDiff_const
  have h4 := (h2.clm_apply (contDiff_const (c := a))).clm_apply (contDiff_const (c := b))
  exact ((((h3 c).clm_comp h4).sub ((h2.clm_apply ((h3 c).clm_apply contDiff_const)).clm_apply contDiff_const)).sub
    ((h2.clm_apply contDiff_const).clm_apply ((h3 c).clm_apply contDiff_const))).sub (h4.clm_comp (h3 c))

/-- The right sides of the transport equations of `A` and `ω`. -/
def transportRhs (e₀ : V) (x : FrameSpace V) : (V →L[ℝ] V) × (V →L[ℝ] V →L[ℝ] V) :=
  (-(x.1 ∘L (ContinuousLinearMap.apply ℝ V e₀ ∘L x.2.1)), x.2.2 e₀ - x.2.1 ∘L (ContinuousLinearMap.apply ℝ V e₀ ∘L x.2.1))

theorem contDiff_transportRhs {n : ℕ∞ω} (e₀ : V) : ContDiff ℝ n (transportRhs e₀) := by
  have h1 : ContDiff ℝ n fun x : FrameSpace V ↦ x.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ n fun x : FrameSpace V ↦ x.2.2 := contDiff_snd.comp contDiff_snd
  have h3 := (contDiff_const (c := ContinuousLinearMap.apply ℝ V e₀)).clm_comp h1
  exact (contDiff_fst.clm_comp h3).neg.prodMk ((h2.clm_apply contDiff_const).sub (h1.clm_comp h3))

variable {ι : Type*} [Fintype ι]

/-- The values of `(H, DF₂, DG₂)`: the matrix `H` and the first derivatives of a second solution. -/
abbrev JetSpace (ι V : Type*) [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V] : Type _ :=
  (ι → ι → ℝ) × (V →L[ℝ] ι → V →L[ℝ] V) × (V →L[ℝ] ι → ι → V →L[ℝ] V)

/-- The right side of the equation of `F`, with the first order terms of a second solution. -/
def electricRhs (e : ι → V) (θ : JetSpace ι V) (x : FrameSpace V) (j : ι) : V →L[ℝ] V :=
  ∑ i, ∑ l, θ.1 i l • (connAct x.2.2 (x.2.1 (e i)) (e l) (e j) + θ.2.2 (x.1 (e i)) l j)

/-- The right side of the equation of `G`, with the first order terms of a second solution. -/
def magneticRhs (e₀ : V) (e : ι → V) (θ : JetSpace ι V) (x : FrameSpace V)
    (i j : ι) : V →L[ℝ] V :=
  connAct x.2.2 (x.2.1 (e i)) e₀ (e j) - connAct x.2.2 (x.2.1 (e j)) e₀ (e i) + (θ.2.1 (x.1 (e i)) j - θ.2.1 (x.1 (e j)) i)

theorem contDiff_electricRhs {n : ℕ∞ω} (e : ι → V) : ContDiff ℝ n fun q : JetSpace ι V × FrameSpace V ↦ electricRhs e q.1 q.2 := by
  refine contDiff_pi.2 fun j ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun l _ ↦ ?_
  have h1 : ContDiff ℝ n fun q : JetSpace ι V × FrameSpace V ↦ q.1.1 i l :=
    contDiff_pi.1 (contDiff_pi.1 (contDiff_fst.comp contDiff_fst) i) l
  have h2 : ContDiff ℝ n fun q : JetSpace ι V × FrameSpace V ↦ q.1.2.2 (q.2.1 (e i)) :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).clm_apply ((contDiff_fst.comp contDiff_snd).clm_apply contDiff_const)
  exact h1.smul (((contDiff_connAct_apply _ _ _).comp contDiff_snd).add (contDiff_pi.1 (contDiff_pi.1 h2 l) j))

theorem contDiff_magneticRhs {n : ℕ∞ω} (e₀ : V) (e : ι → V) :
    ContDiff ℝ n fun q : JetSpace ι V × FrameSpace V ↦ magneticRhs e₀ e q.1 q.2 := by
  refine contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ ?_
  have h2 : ∀ i j, ContDiff ℝ n fun q : JetSpace ι V × FrameSpace V ↦ q.1.2.1 (q.2.1 (e i)) j := fun i j ↦
    contDiff_pi.1 ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).clm_apply ((contDiff_fst.comp contDiff_snd).clm_apply contDiff_const)) j
  exact (((contDiff_connAct_apply _ _ _).comp contDiff_snd).sub ((contDiff_connAct_apply _ _ _).comp contDiff_snd)).add ((h2 i j).sub (h2 j i))

omit [NormedSpace ℝ V] in
theorem norm_apply₂_le (f : ι → ι → V) (i j : ι) : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)

omit [Fintype ι] in
/-- A C¹ function `P(θ, x)`, at two points `x₁`, `x₂` that tend to the same limit. -/
theorem exists_lipschitz_along {X Θ W P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter P} {f : Θ × X → W} {θ₀ : Θ} {x₀ : X} (hf : ContDiffAt ℝ 1 f (θ₀, x₀)) {θ : P → Θ}
    {x₁ x₂ : P → X} (hθ : Tendsto θ l (𝓝 θ₀)) (h₁ : Tendsto x₁ l (𝓝 x₀)) (h₂ : Tendsto x₂ l (𝓝 x₀)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ p in l, ‖f (θ p, x₁ p) - f (θ p, x₂ p)‖ ≤ C * ‖x₁ p - x₂ p‖ := by
  obtain ⟨C, t, ht, hC⟩ := hf.exists_lipschitzOnWith
  refine ⟨C, C.2, ?_⟩
  filter_upwards [(hθ.prodMk_nhds h₁).eventually ht, (hθ.prodMk_nhds h₂).eventually ht] with p h1 h2
  refine (hC.norm_sub_le h1 h2).trans_eq ?_
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]

end Fields

/-! ### Uniqueness -/

section Uniqueness

variable [FiniteDimensional ℝ K] {B₁ B₂ : ℝ × K → ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ} {y₀ : K}

-- without this the unifier unfolds these definitions
attribute [local irreducible] christoffel frameConn frameCurvature gramInv connAct

set_option maxHeartbeats 400000 in
/-- **Two Ricci-flat metrics `-dt² + h₁(t, y)`, `-dt² + h₂(t, y)` of class C³ near `(0, y₀)`, with `h₁ = h₂` and `∂_t h₁ = ∂_t h₂` at `t = 0`, are equal
near `(0, y₀)`**, on both sides of the slice. `K` is of finite dimension. -/
theorem IsGaussianForm.eventuallyEq_of_slice (h₁ : IsGaussianForm B₁ y₀) (h₂ : IsGaussianForm B₂ y₀) (hB₁ : ContDiffAt ℝ 3 B₁ (0, y₀))
    (hB₂ : ContDiffAt ℝ 3 B₂ (0, y₀)) (hRic₁ : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ricciTrace (curvature (christoffel B₁) p) = 0)
    (hRic₂ : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), ricciTrace (curvature (christoffel B₂) p) = 0) (hJ : ∀ᶠ y in 𝓝 y₀, B₁ (0, y) = B₂ (0, y))
    (hJ' : ∀ᶠ y in 𝓝 y₀, fderiv ℝ B₁ (0, y) (1, 0) = fderiv ℝ B₂ (0, y) (1, 0)) : B₁ =ᶠ[𝓝 ((0 : ℝ), y₀)] B₂ := by
  classical
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  obtain ⟨A₁, hA₁⟩ := h₁.exists_isParallelFrame (m := 2) two_ne_zero ((hB₁.eventually (by simp)).mono fun p hp ↦ hp.of_le (by norm_num))
  obtain ⟨A₂, hA₂⟩ := h₂.exists_isParallelFrame (m := 2) two_ne_zero ((hB₂.eventually (by simp)).mono fun p hp ↦ hp.of_le (by norm_num))
  replace hA₁ : IsParallelFrame (christoffel B₁) 2 A₁ y₀ := hA₁
  replace hA₂ : IsParallelFrame (christoffel B₂) 2 A₂ y₀ := hA₂
  set k := Module.finBasis ℝ K with hk
  have i₁ := h₁.isInvertible hB₁.continuousAt
  have g₁ := (h₁.christoffel_spec hB₁).1
  have g₂ := (h₂.christoffel_spec hB₂).1
  have a₁ : ContDiffAt ℝ 2 A₁ (0, y₀) := hA₁.contDiffAt.self_of_nhds
  have a₂ : ContDiffAt ℝ 2 A₂ (0, y₀) := hA₂.contDiffAt.self_of_nhds
  have n₁ := hA₁.isInvertible.self_of_nhds
  have n₂ := hA₂.isInvertible.self_of_nhds
  -- regularity of the unknowns
  have w₁ : ContDiffAt ℝ 1 (frameConn (christoffel B₁) A₁) (0, y₀) := contDiffAt_frameConn (n := 2) (by norm_num) (g₁.of_le (by norm_num)) a₁ n₁
  have w₂ : ContDiffAt ℝ 1 (frameConn (christoffel B₂) A₂) (0, y₀) := contDiffAt_frameConn (n := 2) (by norm_num) (g₂.of_le (by norm_num)) a₂ n₂
  have r₁ : ContDiffAt ℝ 1 (frameCurvature (christoffel B₁) A₁) (0, y₀) := contDiffAt_frameCurvature (n := 2) (by norm_num) g₁ (a₁.of_le (by norm_num)) n₁
  have r₂ : ContDiffAt ℝ 1 (frameCurvature (christoffel B₂) A₂) (0, y₀) := contDiffAt_frameCurvature (n := 2) (by norm_num) g₂ (a₂.of_le (by norm_num)) n₂
  have f₁ : ContDiffAt ℝ 1 (sliceElectric B₁ A₁ k) (0, y₀) := contDiffAt_frameElectric g₁ (a₁.of_le (by norm_num)) n₁ _ _
  have f₂ : ContDiffAt ℝ 1 (sliceElectric B₂ A₂ k) (0, y₀) := contDiffAt_frameElectric g₂ (a₂.of_le (by norm_num)) n₂ _ _
  have m₁ : ContDiffAt ℝ 1 (sliceMagnetic B₁ A₁ k) (0, y₀) := contDiffAt_frameMagnetic g₁ (a₁.of_le (by norm_num)) n₁ _
  have m₂ : ContDiffAt ℝ 1 (sliceMagnetic B₂ A₂ k) (0, y₀) := contDiffAt_frameMagnetic g₂ (a₂.of_le (by norm_num)) n₂ _
  -- the data
  have hdata := frame_data_eq_slice h₁ h₂ hB₁ hB₂ hJ hJ' (eventually_slice hRic₁) (eventually_slice hRic₂) two_ne_zero hA₁ hA₂
  have hd0 := hdata.self_of_nhds
  let x₁ : ℝ × K → FrameSpace (ℝ × K) := fun p ↦ (A₁ p, frameConn (christoffel B₁) A₁ p, frameCurvature (christoffel B₁) A₁ p)
  let x₂ : ℝ × K → FrameSpace (ℝ × K) := fun p ↦ (A₂ p, frameConn (christoffel B₂) A₂ p, frameCurvature (christoffel B₂) A₂ p)
  have t₁ : Tendsto x₁ (𝓝 (0, y₀)) (𝓝 (x₁ (0, y₀))) := a₁.continuousAt.prodMk (w₁.continuousAt.prodMk r₁.continuousAt)
  have hx : x₂ (0, y₀) = x₁ (0, y₀) := by simp only [x₁, x₂, hd0.1, hd0.2.1, hd0.2.2]
  have t₂ : Tendsto x₂ (𝓝 (0, y₀)) (𝓝 (x₁ (0, y₀))) := by
    rw [← hx]; exact a₂.continuousAt.prodMk (w₂.continuousAt.prodMk r₂.continuousAt)
  -- the estimates
  let θ : ℝ × K → JetSpace (Fin (Module.finrank ℝ K)) (ℝ × K) := fun p ↦
    (gramInv B₁ k p, fderiv ℝ (sliceElectric B₂ A₂ k) p, fderiv ℝ (sliceMagnetic B₂ A₂ k) p)
  have hH : ContDiffAt ℝ 1 (gramInv B₁ k) (0, y₀) := contDiffAt_gramInv k (hB₁.of_le (by norm_num)) i₁.self_of_nhds
  have tθ : Tendsto θ (𝓝 (0, y₀)) (𝓝 (θ (0, y₀))) := hH.continuousAt.prodMk
    ((f₂.fderiv_right (m := 0) (by norm_num)).continuousAt.prodMk (m₂.fderiv_right (m := 0) (by norm_num)).continuousAt)
  let e : Fin (Module.finrank ℝ K) → ℝ × K := fun i ↦ (0, k i)
  obtain ⟨C₁, hC₁, E₁⟩ := exists_lipschitz_along (f := fun q : JetSpace (Fin (Module.finrank ℝ K)) (ℝ × K) × FrameSpace (ℝ × K) ↦
    transportRhs ((1 : ℝ), (0 : K)) q.2) ((contDiff_transportRhs _).comp contDiff_snd).contDiffAt tθ t₁ t₂
  obtain ⟨C₂, hC₂, E₂⟩ := exists_lipschitz_along (contDiff_electricRhs e).contDiffAt tθ t₁ t₂
  obtain ⟨C₃, hC₃, E₃⟩ := exists_lipschitz_along (contDiff_magneticRhs ((1 : ℝ), (0 : K)) e).contDiffAt tθ t₁ t₂
  obtain ⟨C₀, hC₀, E₀⟩ := exists_norm_le_of_antisymm (Z := ℝ × K →L[ℝ] ℝ × K) (sliceBasis k)
  let v : ℝ × K → (ℝ × K →L[ℝ] ℝ × K) × (ℝ × K →L[ℝ] ℝ × K →L[ℝ] ℝ × K) := fun p ↦
    (A₁ p - A₂ p, frameConn (christoffel B₁) A₁ p - frameConn (christoffel B₂) A₂ p)
  let F := fun p ↦ sliceElectric B₁ A₁ k p - sliceElectric B₂ A₂ k p
  let G := fun p ↦ sliceMagnetic B₁ A₁ k p - sliceMagnetic B₂ A₂ k p
  have hx12 : ∀ p, ‖x₁ p - x₂ p‖ ≤ (1 + C₀) * (‖v p‖ + ‖F p‖ + ‖G p‖) := fun p ↦ by
    have q1 : ‖A₁ p - A₂ p‖ ≤ ‖v p‖ := norm_fst_le (v p)
    have q2 : ‖frameConn (christoffel B₁) A₁ p - frameConn (christoffel B₂) A₂ p‖ ≤ ‖v p‖ := norm_snd_le (v p)
    have q3 := E₀ (frameCurvature (christoffel B₁) A₁ p - frameCurvature (christoffel B₂) A₂ p) fun a b ↦ by
      rw [sub_apply, sub_apply, sub_apply, sub_apply, frameCurvature_antisymm a b, frameCurvature_antisymm (Γ := christoffel B₂) a b]; abel
    simp only [sliceBasis_none, sliceBasis_some] at q3
    replace q3 : ‖frameCurvature (christoffel B₁) A₁ p - frameCurvature (christoffel B₂) A₂ p‖ ≤ C₀ * (‖F p‖ + ‖G p‖) := q3
    have p1 := norm_nonneg (v p)
    have p2 := norm_nonneg (F p)
    have p3 := norm_nonneg (G p)
    have p4 := mul_nonneg hC₀ p1
    have p5 := mul_nonneg hC₀ (add_nonneg p2 p3)
    have p6 : (1 + C₀) * (‖v p‖ + ‖F p‖ + ‖G p‖) = ‖v p‖ + ‖F p‖ + ‖G p‖ + C₀ * ‖v p‖ + C₀ * (‖F p‖ + ‖G p‖) := by ring
    rw [p6]
    exact max_le (q1.trans (by linarith)) (max_le (q2.trans (by linarith)) (q3.trans (by linarith)))
  have hbd : ∀ {C : ℝ}, 0 ≤ C → C ≤ C₁ + C₂ + C₃ → ∀ p, C * ‖x₁ p - x₂ p‖ ≤ (C₁ + C₂ + C₃) * (1 + C₀) * (‖v p‖ + ‖F p‖ + ‖G p‖) :=
    fun h0 h p ↦ (mul_le_mul h (hx12 p) (norm_nonneg _) (h0.trans h)).trans_eq (by ring)
  have hdiff : ∀ {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] {f g : ℝ × K → W}, ContDiffAt ℝ 1 f (0, y₀) → ContDiffAt ℝ 1 g (0, y₀) →
      ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), fderiv ℝ (fun p ↦ f p - g p) p = fderiv ℝ f p - fderiv ℝ g p := fun hf hg ↦ by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with p h1 h2
    exact fderiv_fun_sub (h1.differentiableAt one_ne_zero) (h2.differentiableAt one_ne_zero)
  have hgram : ∀ᶠ p in 𝓝 ((0 : ℝ), y₀), gramInv B₂ k p = gramInv B₁ k p :=
    (eventually_foot hJ).mono fun p hp ↦ by funext i j; rw [gramInv, gramInv, hp]
  have S₁ := reduced_system h₁ hB₁ hRic₁ hA₁ k
  have S₂ := reduced_system h₂ hB₂ hRic₂ hA₂ k
  have hfst : fderiv ℝ (fun p : ℝ × K ↦ p.1) (0, y₀) = ContinuousLinearMap.fst ℝ ℝ K := hasFDerivAt_fst.fderiv
  have key := SymmetricHyperbolic.eventuallyEq_zero_maxwell (v := v) (F := F) (G := G) (C := (C₁ + C₂ + C₃) * (1 + C₀)) (H := gramInv B₁ k)
    (X := fun i p ↦ A₁ p (0, k i)) (Y := fun _ ↦ ((1 : ℝ), (0 : K))) (φ := fun p ↦ p.1) (x₀ := ((0 : ℝ), y₀)) contDiffAt_const
    (fun i ↦ (a₁.of_le (by norm_num)).clm_apply contDiffAt_const) hH ?_ (h₁.gramInv_pos i₁.self_of_nhds) contDiffAt_fst rfl (by simp [hfst])
    (fun i ↦ by simp [hfst, hA₁.zero.self_of_nhds]) (((a₁.sub a₂).of_le (by norm_num)).prodMk (w₁.sub w₂)) (f₁.sub f₂) (m₁.sub m₂)
    (.of_forall fun p i j ↦ ?_) ?_ ?_ ?_ ?_
  · filter_upwards [key.1, h₁.frame_gram (hB₁.of_le (by norm_num)) (hA₁.of_le (by norm_num)),
      h₂.frame_gram (hB₂.of_le (by norm_num)) (hA₂.of_le (by norm_num)), hA₁.isInvertible, eventually_foot hJ] with p q1 q2 q3 q4 q5
    have q6 : A₁ p = A₂ p := sub_eq_zero.1 (congrArg Prod.fst q1)
    refine ContinuousLinearMap.ext fun a' ↦ ContinuousLinearMap.ext fun b' ↦ ?_
    obtain ⟨a, rfl⟩ := q4.surjective a'
    obtain ⟨b, rfl⟩ := q4.surjective b'
    rw [q2, q5, ← q3, q6]
  · filter_upwards [eventually_foot (eventually_slice i₁), eventually_foot (eventually_slice h₁.symm)] with p q1 q2 i j
    exact gramInv_symm q1 q2 i j
  · change sliceMagnetic B₁ A₁ k p i j - sliceMagnetic B₂ A₂ k p i j = -(sliceMagnetic B₁ A₁ k p j i - sliceMagnetic B₂ A₂ k p j i)
    rw [show sliceMagnetic B₁ A₁ k p i j = -sliceMagnetic B₁ A₁ k p j i from frameMagnetic_antisymm _ i j,
      show sliceMagnetic B₂ A₂ k p i j = -sliceMagnetic B₂ A₂ k p j i from frameMagnetic_antisymm _ i j]
    abel
  · filter_upwards [S₁, S₂, E₁, hdiff (a₁.of_le (by norm_num)) (a₂.of_le (by norm_num)), hdiff w₁ w₂, (a₁.sub a₂).eventually (by simp),
      (w₁.sub w₂).eventually (by simp)] with p s₁ s₂ q1 q2 q3 q4 q5
    refine (le_of_eq ?_).trans (q1.trans (hbd hC₁ (by linarith) p))
    have dv := ((q4.differentiableAt two_ne_zero).hasFDerivAt.prodMk (q5.differentiableAt one_ne_zero).hasFDerivAt).fderiv
    congr 1
    refine (congrArg (fun L : ℝ × K →L[ℝ] _ ↦ L (1, 0)) dv).trans (Prod.ext ?_ ?_)
    · refine (congrArg (fun L : ℝ × K →L[ℝ] _ ↦ L (1, 0)) q2).trans (ContinuousLinearMap.ext fun u ↦ ?_)
      change fderiv ℝ A₁ p (1, 0) u - fderiv ℝ A₂ p (1, 0) u = _
      rw [s₁.1, s₂.1]; rfl
    · refine (congrArg (fun L : ℝ × K →L[ℝ] _ ↦ L (1, 0)) q3).trans (ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_)
      change fderiv ℝ (frameConn (christoffel B₁) A₁) p (1, 0) u w - fderiv ℝ (frameConn (christoffel B₂) A₂) p (1, 0) u w = _
      rw [s₁.2.1, s₂.2.1]; rfl
  · filter_upwards [S₁, S₂, E₂, hdiff f₁ f₂, hdiff m₁ m₂, hgram] with p s₁ s₂ q1 q2 q3 q4 j
    refine (le_of_eq ?_).trans ((norm_le_pi_norm _ j).trans (q1.trans (hbd hC₂ (by linarith) p)))
    congr 1
    have o1 := s₁.2.2.1 j
    have o2 := s₂.2.2.1 j
    rw [sub_eq_iff_eq_add] at o1 o2
    change fderiv ℝ (fun p ↦ sliceElectric B₁ A₁ k p - sliceElectric B₂ A₂ k p) p (1, 0) j - ∑ i, ∑ l, gramInv B₁ k p i l •
      fderiv ℝ (fun p ↦ sliceMagnetic B₁ A₁ k p - sliceMagnetic B₂ A₂ k p) p (A₁ p (0, k i)) l j =
      electricRhs e (θ p) (x₁ p) j - electricRhs e (θ p) (x₂ p) j
    rw [q2, q3, sub_apply, Pi.sub_apply, o1, o2, q4]
    simp only [electricRhs, sub_apply, Pi.sub_apply, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, θ, x₁, x₂, e]
    abel
  · filter_upwards [S₁, S₂, E₃, hdiff f₁ f₂, hdiff m₁ m₂] with p s₁ s₂ q1 q2 q3 i j
    refine (le_of_eq ?_).trans ((norm_apply₂_le _ i j).trans (q1.trans (hbd hC₃ (by linarith) p)))
    congr 1
    have o1 := s₁.2.2.2 i j
    have o2 := s₂.2.2.2 i j
    rw [sub_eq_iff_eq_add] at o1 o2
    change fderiv ℝ (fun p ↦ sliceMagnetic B₁ A₁ k p - sliceMagnetic B₂ A₂ k p) p (1, 0) i j -
      (fderiv ℝ (fun p ↦ sliceElectric B₁ A₁ k p - sliceElectric B₂ A₂ k p) p (A₁ p (0, k i)) j -
        fderiv ℝ (fun p ↦ sliceElectric B₁ A₁ k p - sliceElectric B₂ A₂ k p) p (A₁ p (0, k j)) i) =
      magneticRhs (1, 0) e (θ p) (x₁ p) i j - magneticRhs (1, 0) e (θ p) (x₂ p) i j
    rw [q2, q3, sub_apply, Pi.sub_apply, Pi.sub_apply, o1, o2]
    simp only [magneticRhs, sub_apply, Pi.sub_apply, θ, x₁, x₂, e]
    abel
  · filter_upwards [eventually_foot hdata] with p hp hp0
    have hp1 : p = (0, p.2) := Prod.ext hp0 rfl
    have z1 := hp.1
    have z2 := hp.2.1
    have z3 := hp.2.2
    rw [← hp1] at z1 z2 z3
    refine ⟨Prod.ext (sub_eq_zero.2 z1) (sub_eq_zero.2 z2), funext fun j ↦ ?_, funext fun i ↦ funext fun j ↦ ?_⟩
    · change frameCurvature (christoffel B₁) A₁ p _ _ - frameCurvature (christoffel B₂) A₂ p _ _ = 0
      rw [z3, sub_self]
    · change frameCurvature (christoffel B₁) A₁ p _ _ - frameCurvature (christoffel B₂) A₂ p _ _ = 0
      rw [z3, sub_self]

end Uniqueness

end Lorentz
