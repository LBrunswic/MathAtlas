import Causal.Cone.Step.Cap
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth step functions at a future set of a wider open cone field

Target `T-cone-step-function`. No label of ETT is certified. Compare Bernard–Suhr, arXiv 1512.08410:

> Proposition 4.1. Let A₀ be a trapping domain, let F_i be a closed set contained in A₀, let F_e be a closed set disjoint
> from Ā₀, and let θ₀ be a point in the boundary of A₀. Then there exists a smooth (near D(C)) trapping domain A′₀ which
> contains F_i, whose boundary contains θ₀, and whose closure is disjoint from F_e.

> Proposition 5.1. Let A be smooth trapping domain, then there exists a (smooth) Lyapounov function τ : M → [−1, 1] such that
> A = {τ > 0} and all values in ]−1, 1[ are regular values of A (hence ∂A = {τ = 0}). If F_i and F_e are closed sets
> contained in A and disjoint from Ā, respectively, we can moreover impose that τ = 1 on F_i and τ = −1 on F_e.

`M` is a manifold of class `C^n`, `1 ≤ n ≤ ∞`, of finite dimension, Hausdorff and paracompact; the functions are `C^n`: they are
`C^∞` when `M` is. `C` is a closed cone field, `Ω` an open one, `A` a future set of `Ω`: `I⁺_Ω(A) ⊆ A`.

* **`exists_step`**: `C ⊆ Ω` at the points of `∂A`, `N` an open set with `∂A ⊆ N`. There is `F : M → [0, 1]`, `F = 1` on
  `closure A`, `F = 0` off `A ∪ N`, and `dF(v) ≥ 0` for `v ∈ C`, everywhere.
* **`exists_step_strict`**: moreover `dF(v) > 0` for `v ∈ C(x)`, for `x ∉ closure A` near `closure A`. How near is said
  first: `O` a neighbourhood of `x`; there is a neighbourhood `V` of `x`, which depends on `x`, `O`, `C`, `Ω` only, such that this holds for
  each future set `A` whose closure meets `V`, and each `N` which contains `O`.
* `exists_not_strict_step`: `F = 0` off a given neighbourhood of `closure A` and `dF > 0` at `x` are not compatible for every
  neighbourhood, however near `x` is to `A`: `N` has to contain `x`.
* `exists_rising`: a function `h ≥ 0` with support in `N`, `h > 1` on `∂A`, `dh ≥ 0` on `C` outside `A`.

The proof. `h` is a locally finite sum of caps (`exists_cap`) at the points of `∂A`, and `F = ψ(h)` outside `A`, `1` on `A`, with
`ψ = Real.smoothTransition`; `F = 1` near `∂A`. For the strict form a small multiple of a cap at `x` is added, and `N` is
replaced by `N` less `x` for the rest.

## Hypothesis checklist

| the target (`programme/roadmap.toml`) | here |
|---|---|
| `C` without singular point | ⚠ weakened: not asked, except at `x` in the strict form. At a singular point of `C`, `Ω` has the full cone, and such a point is not on `∂A` |
| `Ω` nowhere empty | ⚠ weakened: not asked. Where `Ω` is empty `C` is, and there the cap is a bump |
| `C ⊆ Ω` | ⚠ weakened: at the points of `∂A` (and at `x`) |
| `A` open | ⚠ weakened: any set with `I⁺_Ω(A) ⊆ A` |
| `N` a neighbourhood of `closure A` | ⚠ weakened: `N ⊇ ∂A`, and `F = 0` off `A ∪ N` |
| `F` of class `C^∞` on a `C^∞` manifold, sigma-compact | ⚠ weakened: class `C^n` on a `C^n` one, `1 ≤ n ≤ ∞`, paracompact |
| `A = I⁺_Ω(q)`, `q` near `x`, `q ∈ I⁺_Ω(x)` | ⚠ weakened: `closure A` meets `V`; `x ≪ q` is not used. ⚠ corrected: `N ⊇ O` is asked |

## SCOPE (disclosed)

* The level sets of `F` are not said to be regular: critical points are allowed in `]0, 1[`, unlike Proposition 5.1 of the
  source. The target does not ask it.
* No Lorentzian metric, no Riemannian metric; a norm of the model space is used in the proofs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {C : ClosedConeField E M} {Ω : OpenConeField E M} {A : Set M} {n : ℕ∞ω}

/-! ### From a rising function to a step -/

/-- `h > 1` on `∂A` and `dh ≥ 0` on `C` outside `A` give a step: `1` on `A`, `ψ(h)` outside. -/
theorem exists_step_of_rising (hn1 : 1 ≤ n) (hn : n ≤ ∞) {h : M → ℝ} (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n h)
    (h1 : ∀ z ∈ frontier A, 1 < h z) (h2 : ∀ z ∉ A, NondecAt C h z) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ closure A, F z = 1) ∧
      (∀ z ∉ A, F z = Real.smoothTransition (h z)) ∧ (∀ z, NondecAt C F z) ∧
      ∀ z ∉ closure A, 0 < h z → h z < 1 → IncAt C h z → IncAt C F z := by
  classical
  set F : M → ℝ := fun z ↦ if z ∈ A then 1 else Real.smoothTransition (h z) with hF
  have hin : ∀ z ∈ closure A, F =ᶠ[𝓝 z] fun _ ↦ 1 := by
    intro z hz
    by_cases hi : z ∈ interior A
    · filter_upwards [isOpen_interior.mem_nhds hi] with y hy using if_pos (interior_subset hy)
    · filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds (h1 z ⟨hz, hi⟩))] with y hy
      by_cases hyA : y ∈ A
      · exact if_pos hyA
      · rw [hF]; simp only [hyA, if_false]; exact Real.smoothTransition.one_of_one_le hy.le
  have hout : ∀ z ∉ closure A, F =ᶠ[𝓝 z] fun y ↦ Real.smoothTransition (h y) := by
    intro z hz
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy using if_neg fun h ↦ hy (subset_closure h)
  have hψ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff (n := ⊤)
  have hψd : Differentiable ℝ Real.smoothTransition := hψ.differentiable (by simp)
  have hd : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h z := fun z ↦
    (hh z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  refine ⟨F, fun z ↦ ?_, fun z ↦ ?_, fun z hz ↦ (hin z hz).self_of_nhds, fun z hz ↦ if_neg hz, fun z ↦ ?_,
    fun z hz h3 h4 h5 ↦ ?_⟩
  · by_cases hz : z ∈ closure A
    · exact contMDiffAt_const.congr_of_eventuallyEq (hin z hz)
    · exact ((contMDiffAt_iff_contDiffAt.2 (hψ.of_le hn).contDiffAt).comp z (hh z)).congr_of_eventuallyEq (hout z hz)
  · by_cases hz : z ∈ A
    · simp [hF, hz]
    · simp only [hF, hz, if_false]
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · by_cases hz : z ∈ closure A
    · exact (nondecAt_const 1).congr (hin z hz)
    · exact ((h2 z fun h ↦ hz (subset_closure h)).comp (hψd _) Real.smoothTransition.monotone.deriv_nonneg
        (hd z)).congr (hout z hz)
  · exact (h5.comp (hψd _) (deriv_smoothTransition_pos h3 h4) (hd z)).congr (hout z hz)

/-! ### Rising functions -/

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) n M]

/-- A cap at a point of the boundary of a future set. The point is not singular for `C`. -/
theorem IsFutureSet.exists_cap_frontier (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hA : IsFutureSet Ω A) {p : M} (hp : p ∈ frontier A)
    (hCΩ : coneAt C.carrier p ⊆ coneAt Ω.carrier p) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ f : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f ∧ (∀ z, 0 ≤ f z) ∧ tsupport f ⊆ O ∧ 0 < f p ∧
      ∀ z ∉ A, NondecAt C f z := by
  have hreg : IsRegularCone (coneAt C.carrier p) := (C.full_or_regular p).resolve_left fun hf ↦
    hp.2 (hA.mem_interior_of_zero_mem hp.1 (hCΩ (hf ▸ trivial : (0 : TangentSpace 𝓘(ℝ, E) p) ∈ coneAt C.carrier p)))
  obtain ⟨V, hV, h⟩ := exists_cap (n := n) hn1 hn hCΩ hreg hO
  obtain ⟨f, h1, h2, h3, h4, -, h5⟩ := h A hA p (mem_of_mem_nhds hV) hp.1
  exact ⟨f, h1, h2, h3, h4, h5⟩

/-- A rising function at a compact part of the boundary. -/
theorem IsFutureSet.exists_rising_compact (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hA : IsFutureSet Ω A)
    (hCΩ : ∀ p ∈ frontier A, coneAt C.carrier p ⊆ coneAt Ω.carrier p) {Q O : Set M} (hQ : IsCompact Q)
    (hQA : Q ⊆ frontier A) (hO : IsOpen O) (hQO : Q ⊆ O) :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n h ∧ (∀ z, 0 ≤ h z) ∧ tsupport h ⊆ O ∧ (∀ z ∈ Q, 1 < h z) ∧
      ∀ z ∉ A, NondecAt C h z := by
  have hd : ∀ {f : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z :=
    fun hf z ↦ (hf z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  refine hQ.induction_on (p := fun s ↦ ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n h ∧ (∀ z, 0 ≤ h z) ∧
    tsupport h ⊆ O ∧ (∀ z ∈ s, 1 < h z) ∧ ∀ z ∉ A, NondecAt C h z) ?_ ?_ ?_ ?_
  · exact ⟨fun _ ↦ 0, contMDiff_const, fun _ ↦ le_rfl, by
      rw [show (fun _ : M ↦ (0 : ℝ)) = 0 from rfl, tsupport_zero]; exact empty_subset _, by simp,
      fun _ _ ↦ nondecAt_const 0⟩
  · rintro s t hst ⟨h, h1, h2, h3, h4, h5⟩
    exact ⟨h, h1, h2, h3, fun z hz ↦ h4 z (hst hz), h5⟩
  · rintro s t ⟨h, h1, h2, h3, h4, h5⟩ ⟨h', h1', h2', h3', h4', h5'⟩
    refine ⟨fun z ↦ h z + h' z, h1.add h1', fun z ↦ add_nonneg (h2 z) (h2' z), ?_, ?_,
      fun z hz ↦ (h5 z hz).add (h5' z hz) (hd h1 z) (hd h1' z)⟩
    · refine (closure_minimal ?_ ((isClosed_tsupport h).union (isClosed_tsupport h'))).trans (union_subset h3 h3')
      exact (Function.support_add h h').trans (union_subset_union (subset_tsupport h) (subset_tsupport h'))
    · rintro z (hz | hz)
      · linarith [h4 z hz, h2' z]
      · linarith [h4' z hz, h2 z]
  · intro p hp
    obtain ⟨f, h1, h2, h3, h4, h5⟩ := hA.exists_cap_frontier (n := n) hn1 hn (hQA hp) (hCΩ p (hQA hp))
      (hO.mem_nhds (hQO hp))
    have hc : 0 < 2 / f p := div_pos two_pos h4
    have hcs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n fun z ↦ 2 / f p * f z := contMDiff_const.mul h1
    refine ⟨{z | 1 < 2 / f p * f z}, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const hcs.continuous).mem_nhds ?_), fun z ↦ 2 / f p * f z, hcs,
      fun z ↦ mul_nonneg hc.le (h2 z), ?_, fun z hz ↦ hz, fun z hz ↦ (h5 z hz).const_mul hc.le (hd h1 z)⟩
    · rw [mem_setOf_eq, div_mul_cancel₀ _ h4.ne']; norm_num
    · refine (closure_mono fun z hz ↦ ?_).trans h3
      exact fun h0 ↦ hz (by simp only [h0, mul_zero])

/-- **A rising function**: `h ≥ 0` with support in `N`, `h > 1` on `∂A`, `dh ≥ 0` on `C` outside `A`. -/
theorem IsFutureSet.exists_rising [ParacompactSpace M] (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hA : IsFutureSet Ω A)
    (hCΩ : ∀ p ∈ frontier A, coneAt C.carrier p ⊆ coneAt Ω.carrier p) {N : Set M} (hN : IsOpen N)
    (hAN : frontier A ⊆ N) :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n h ∧ (∀ z, 0 ≤ h z) ∧ (∀ z ∉ N, h z = 0) ∧ (∀ z ∈ frontier A, 1 < h z) ∧
      ∀ z ∉ A, NondecAt C h z := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hU : ∀ p : frontier A, ∃ W : Set M, IsOpen W ∧ (p : M) ∈ W ∧ W ⊆ N ∧ IsCompact (closure W) := fun p ↦ by
    obtain ⟨W, h1, h2, h3⟩ := exists_isOpen_mem_isCompact_closure (p : M)
    exact ⟨W ∩ N, h1.inter hN, ⟨h2, hAN p.2⟩, inter_subset_right,
      h3.of_isClosed_subset isClosed_closure (closure_mono inter_subset_left)⟩
  choose W hWo hWp hWN hWc using hU
  obtain ⟨v, hvo, hvc, hvf, hvW⟩ := precise_refinement_set (isClosed_frontier (s := A)) W hWo
    fun p hp ↦ mem_iUnion.2 ⟨⟨p, hp⟩, hWp ⟨p, hp⟩⟩
  obtain ⟨w, hwc, hwcl, hwv⟩ := exists_subset_iUnion_closed_subset (isClosed_frontier (s := A)) hvo
    (fun x _ ↦ hvf.point_finite x) hvc
  have hQ : ∀ i, IsCompact (w i ∩ frontier A) := fun i ↦ (hWc i).of_isClosed_subset ((hwcl i).inter isClosed_frontier)
    (inter_subset_left.trans ((hwv i).trans ((hvW i).trans subset_closure)))
  choose h h1 h2 h3 h4 h5 using fun i ↦ hA.exists_rising_compact (n := n) hn1 hn hCΩ (hQ i) inter_subset_right (hvo i)
    (inter_subset_left.trans (hwv i))
  have hlf : LocallyFinite fun i ↦ Function.support (h i) := hvf.subset fun i ↦ (subset_tsupport _).trans (h3 i)
  refine ⟨fun z ↦ ∑ᶠ i, h i z, contMDiff_finsum h1 hlf, fun z ↦ finsum_nonneg fun i ↦ h2 i z, fun z hz ↦ ?_,
    fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    by_contra h0
    exact hz (hWN i (hvW i (h3 i (subset_tsupport _ h0))))
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hwc hz)
    refine (h4 i z ⟨hi, hz⟩).trans_le (single_le_finsum i ?_ fun j ↦ h2 j z)
    exact hlf.point_finite z
  · obtain ⟨I, hI⟩ := finsum_eventually_eq_sum hlf z
    refine NondecAt.congr (f := fun z ↦ ∑ i ∈ I, h i z) (fun v hv ↦ ?_) hI
    rw [(dAt_sum (v := v) I fun i _ ↦ ((h1 i) z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne').2]
    exact Finset.sum_nonneg fun i _ ↦ h5 i z hz v hv

/-! ### The step functions -/

/-- **The step function at a future set.** `A` contains its chronological future for the open cone field `Ω`; the closed cone
field `C` is inside `Ω` at the points of `∂A`; `N` is open and contains `∂A`. There is `F : M → [0, 1]`, of the class
of `M` up to `C^∞`, `1` on the closure of `A`, `0` off `A ∪ N`, with `dF(v) ≥ 0` for every `v ∈ C`. -/
theorem IsFutureSet.exists_step [ParacompactSpace M] (hn1 : 1 ≤ n) (hn : n ≤ ∞) (hA : IsFutureSet Ω A)
    (hCΩ : ∀ p ∈ frontier A, coneAt C.carrier p ⊆ coneAt Ω.carrier p) {N : Set M} (hN : IsOpen N)
    (hAN : frontier A ⊆ N) :
    ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ closure A, F z = 1) ∧
      (∀ z, z ∉ A → z ∉ N → F z = 0) ∧ ∀ z, NondecAt C F z := by
  obtain ⟨h, h1, -, h3, h4, h5⟩ := hA.exists_rising (n := n) hn1 hn hCΩ hN hAN
  obtain ⟨F, k1, k2, k3, k4, k5, -⟩ := exists_step_of_rising hn1 hn h1 h4 h5
  exact ⟨F, k1, k2, k3, fun z hz hzN ↦ by rw [k4 z hz, h3 z hzN, Real.smoothTransition.zero], k5⟩

/-- **The step function, strict at a point near the future set.** `x` is not a singular point of `C`, `C(x) ⊆ Ω(x)`, `O` is a
neighbourhood of `x`. There is a neighbourhood `V` of `x` such that, for every future set `A` of `Ω` whose closure
meets `V` and does not contain `x`, and every open `N ⊇ ∂A ∪ O`, the step function can be chosen with
`dF(v) > 0` for every `v ∈ C(x)`. -/
theorem exists_step_strict [ParacompactSpace M] (hn1 : 1 ≤ n) (hn : n ≤ ∞) {x : M}
    (hCx : coneAt C.carrier x ⊆ coneAt Ω.carrier x) (hreg : IsRegularCone (coneAt C.carrier x)) {O : Set M}
    (hO : O ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∀ A : Set M, IsFutureSet Ω A → (V ∩ closure A).Nonempty → x ∉ closure A →
      (∀ p ∈ frontier A, coneAt C.carrier p ⊆ coneAt Ω.carrier p) → ∀ N : Set M, IsOpen N → frontier A ⊆ N → O ⊆ N →
      ∃ F : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n F ∧ (∀ z, F z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ closure A, F z = 1) ∧
        (∀ z, z ∉ A → z ∉ N → F z = 0) ∧ (∀ z, NondecAt C F z) ∧ IncAt C F x := by
  obtain ⟨V, hV, hcap⟩ := exists_cap (n := n) hn1 hn hCx hreg hO
  refine ⟨V, hV, fun A hA ⟨q, hqV, hqA⟩ hxA hCΩ N hN hAN hON ↦ ?_⟩
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := hcap A hA q hqV hqA
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := hA.exists_rising (n := n) hn1 hn hCΩ (hN.sdiff isClosed_singleton)
    (N := N \ {x}) fun p hp ↦ ⟨hAN hp, fun h ↦ hxA (h ▸ hp.1)⟩
  have hd : ∀ {f : M → ℝ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n f → ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f z :=
    fun hf z ↦ (hf z).mdifferentiableAt (zero_lt_one.trans_le hn1).ne'
  set c := 1 / (2 * f x) with hc
  have hc0 : 0 < c := by positivity
  have hcs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n fun z ↦ c * f z := contMDiff_const.mul f1
  have hcx : h x + c * f x = 1 / 2 := by
    rw [h3 x fun h ↦ h.2 rfl, hc]; field_simp; ring
  obtain ⟨F, k1, k2, k3, k4, k5, k6⟩ := exists_step_of_rising (C := C) (A := A) (h := fun z ↦ h z + c * f z) hn1 hn
    (h1.add hcs) (fun z hz ↦ by have := h4 z hz; have := mul_nonneg hc0.le (f2 z); linarith)
    fun z hz ↦ (h5 z hz).add ((f6 z hz).const_mul hc0.le (hd f1 z)) (hd h1 z) (hd hcs z)
  refine ⟨F, k1, k2, k3, fun z hz hzN ↦ ?_, k5, k6 x hxA (by rw [hcx]; norm_num) (by rw [hcx]; norm_num) ?_⟩
  · have h0 : f z = 0 := by
      by_contra h0
      exact hzN (hON (f3 (subset_tsupport _ h0)))
    rw [k4 z hz, h3 z fun h ↦ hzN h.1, h0, mul_zero, add_zero, Real.smoothTransition.zero]
  · exact (h5 x fun h ↦ hxA (subset_closure h)).add_incAt (f5.const_mul hc0 (hd f1 x)) (hd h1 x) (hd hcs x)

omit [T2Space M] [IsManifold 𝓘(ℝ, E) n M] in
/-- **`N` has to contain `x`.** `x` is not in the closure of `A`, `C(x)` is not empty. Some open `N ⊇ closure A` is
such that no function which is `0` off `N` increases along `C(x)`. So « `F = 0` off a given neighbourhood of
the closure of `A` » and « `dF > 0` on `C(x)` » exclude each other for some `N`, however near `x` is to `A`. -/
theorem exists_not_strict_step [T2Space M] {x : M} (hx : x ∉ closure A) (hne : (coneAt C.carrier x).Nonempty) :
    ∃ N : Set M, IsOpen N ∧ closure A ⊆ N ∧ ∀ F : M → ℝ, (∀ z ∉ N, F z = 0) → ¬ IncAt C F x := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, hK, hKs, hc⟩ := local_compact_nhds (isClosed_closure.isOpen_compl.mem_nhds hx)
  refine ⟨Kᶜ, hc.isClosed.isOpen_compl, fun z hz h ↦ hKs h hz, fun F hF hinc ↦ ?_⟩
  obtain ⟨v, hv⟩ := hne
  have h1 : F =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hK] with z hz using hF z fun h ↦ h hz
  have h2 := hinc v hv
  rw [dAt_congr h1, dAt_const] at h2
  exact lt_irrefl _ h2

end Causal
