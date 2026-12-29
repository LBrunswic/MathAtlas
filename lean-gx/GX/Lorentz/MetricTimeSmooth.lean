import GX.Lorentz.SmoothTimeFunction
import GX.Lorentz.MetricCaps

/-!
# BBS § 6.3: a Lorentzian manifold has a time function if and only if it is stably causal, and then it has a `C^∞` one

* **`bbsthm:stabletime`** — `colI_v1.tex:2394` — `LorentzMetric.bbsthm_stabletime`, in the readings of record DEC-336, DEC-340,
  DEC-342.

Target `T-bbs-s6-metric-time-smooth` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md` N71 § 2). `l.` is
a line of `papers/bbs/legacy/labeled/colI_v1.tex`. No `sorry`, standard axioms only.

> A Lorentzian manifold $(M, g)$ admits a time function if and only if it is \textit{stably causal.} Moreover, when a time
> function exists, then there is a smooth time function. (l.2395–2398)
>
> maps $T: M \to \RR$ which are strictly increasing along any future oriented causal curve (l.2375–2376)

The paper cites [beem]; here the theorem is proved. With time functions strictly increasing along the `C¹` causal arcs only, it is
`LorentzMetric.bbsthm_stabletime_arcs` (`GX/Lorentz/MetricArcs.lean`), see SCOPE (d).

## Main declarations

All is in `GX.MetricDomination`; `(g, V)` is a time-oriented `LorentzMetric` on `X`, a Hausdorff `C^∞` manifold of finite
dimension, without boundary, second countable (σ-compact, in the lemmas).
* **`LorentzMetric.bbsthm_stabletime`**: `g` is stably causal if and only if it has a time function; and if it has one, it has
  one, `S`, that is `C^∞` on `X`, and `dS(v) > 0` for every future causal `v`.
  `LorentzMetric.stableTimeTheorem`: the first sentence, `StableTimeTheorem` of `GX/Lorentz/TemporalMetric.lean`.
* `LorentzMetric.IsTimeFunction.exists_smooth`: the `C^∞` function, from a time function of `g` alone.
  `LorentzMetric.IsTimeFunction.isStablyCausal`: hence `g` is stably causal, by `isStablyCausal_of_temporal`. The other
  implication is `IsStablyCausal.exists_isTimeFunction` (`GX/Lorentz/HawkingTime.lean`).
* `LorentzMetric.IsTimeFunction.exists_step`: at each `z`, a `C^∞` `τ : X → [0, 1]`, `dτ(v) ≥ 0` for `v` future causal, and
  `> 0` near `z`. `LorentzMetric.IsNondecAt`: `C^∞` at `x`, and `df(v) ≥ 0` there.
* `LorentzMetric.exists_contMDiff_sum`: countably many `C^∞` functions on a σ-compact manifold have a sum with small constants
  that is `C^∞` and is differentiated term by term.
* Instances. `wave`: the metric `dx² − dt² − (dt + cos(x) dx/2)²` of the plane, whose cones vary (`wave_cones_vary`).
  `wave_corner_stabletime`: `t + |x|/3` is a time function of it (`wave_isTimeFunction_corner`), not differentiable at the
  points of the line `x = 0` (`corner_mdifferentiableAt_false`); so `wave` is stably causal and has a `C^∞` time function.
  `wave_stabletime`: the same from stable causality. `wave_exists_isMetricCap`. `plane_corner_exists_smooth`: from
  `t + |x|/2`, for `dx² − dt²`. `nullCylinder_stabletime`: on `ℝ × 𝕊¹`, `−du dv`, both sides are false.

## The proof

*The step at `z`.* Let `f₀` be the function of a cap at `z` (`IsMetricCap.exists_capFun`), `C^∞` where `T < T(z) + η₀`; take
`c` with `T(z) < c < T(z) + η₀`, then at each point of the level `{T = c}` functions of caps that are zero at `z`. Their
supports are as small as one wants, so there is a locally finite family `f_a` of them whose supports cover
the level. Shrink this cover to closed sets; on each, in the level, `f_a` has a positive minimum, so there are `k_a > 0` with
`Ψ = Σ k_a f_a ≥ 2` on the level. `Φ = f₀ + Ψ` is `C^∞` at the points of `{T ≤ c}`, `dΦ(v) ≥ 0`, `Φ(z) = f₀(z) ∈ (0, 1)`. Then
`τ = smoothTransition ∘ Φ` for `T < c`, and `1` elsewhere: near the level it is `1`.

*The sum.* The open sets where the steps are strict cover `X`; countably many do. `S = Σ c_k τ_k`, `c_k` small enough for all
the derivatives in countably many charts.

## Hypothesis checklist

| the paper | here |
|---|---|
| « Lorentzian manifold $(M, g)$ » | ✓ `LorentzMetric I X`: `X` a `C^∞` manifold, `g` `C^∞` (DEC-336 (b)) |
| not printed | ⚠ added: `X` Hausdorff, second countable, of finite dimension, without boundary, see (a) |
| « time oriented » (l.497), « future oriented » (l.2376) | ✓ `V`, a continuous time-like field, see (b) |
| « stably causal » | ✓ `IsStablyCausal`, as printed l.2389–2391 (DEC-336) |
| « time function » (l.2375–2376) | ✓ `IsTimeFunction`: strict along every causal curve that is not constant; ⚠ « continuous » is added (DEC-340 (a)), see (c) |
| « causal curve » | ✓ `IsCausalCurveOn`, the reading DEC-340 (b), see (d) |
| « if and only if » | ✓ both implications |
| « when a time function exists » | ✓ nothing more is asked: not that `g` is stably causal |
| « there is a smooth time function » | ✓ a time function in the same sense, `C^∞` on all of `X`; more: `dS(v) > 0` for `v` future causal |

## SCOPE (disclosed)

* **(a) The manifold.** Second countability is used through a countable cover, and for the measure of
  `GX/Lorentz/HawkingTime.lean`; by hand it can be left out, component by component (SCOPE (a) there). Nothing is claimed for a
  manifold that is not Hausdorff, has a boundary, or is of infinite dimension.
* **(b) Time orientation.** By hand it does not follow from « stably causal »: the quotient of the plane `dx² − dt²` by
  `(t, x) ↦ (−t, x + 1)` is stably causal and has none; « future oriented » has no meaning there. That `X` be oriented
  (l.497) is not used.
* **(c) Continuous.** If time functions may be discontinuous, the two sentences are false:
  `GX.ContinuousNeeded.slitCylinder_continuous_needed`, `slitAdS_stabletime_continuous_needed`.
* **(d) The curves.** The class has the piecewise `C¹` future causal curves (`isCausalCurveOn_of_locally`), so `S` increases
  strictly along these. In « time function ⇒ » a large class is, in form, a hypothesis more. It is none: a continuous `T`
  that is strict along the `C¹` causal arcs is a time function here, `isTimeFunction_iff_arcs`
  (`GX/Lorentz/MetricArcs.lean`). Not proved: that it is enough to be strict along the `C^∞` causal curves.
* **(e) Dimension.** `dim X ≥ 1` if `X ≠ ∅`, since there is a metric; dimension `1` is allowed.
* **(f) Not here**: the singular `g₀` of `bbsrem:stablecausal` and `bbslem:singstable`: `GX/Lorentz/SingularDomination.lean`, `GX/Lorentz/RegularMetric.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

open Bundle Set TopologicalSpace Relation Filter Topology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace GX.MetricDomination.LorentzMetric

local notation "𝔼 " n => EuclideanSpace ℝ (Fin n)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type v} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type w} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : LorentzMetric I X} {V : ∀ x : X, TangentSpace I x}

/-! ### § 1. Functions that do not decrease to the future, at one point -/

/-- `f` is `C^∞` at `x`, and `df(v) ≥ 0` for every future causal vector `v` at `x`. -/
def IsNondecAt (g : LorentzMetric I X) (V : ∀ x : X, TangentSpace I x) (f : X → ℝ) (x : X) : Prop :=
  ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x ∧ ∀ v : TangentSpace I x, g.IsCausal v → g.val x (V x) v < 0 → 0 ≤ dreal f x v

omit [IsManifold I ∞ X] in
theorem hasMFDerivAt_dreal {f : X → ℝ} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) :
    HasMFDerivAt I 𝓘(ℝ, ℝ) f x (dreal f x) := (hf.mdifferentiableAt (by simp)).hasMFDerivAt

omit [IsManifold I ∞ X] in
theorem dreal_congr {f h : X → ℝ} {x : X} (hfh : f =ᶠ[𝓝 x] h) : (dreal f x : TangentSpace I x →L[ℝ] ℝ) = dreal h x :=
  hfh.mfderiv_eq

omit [IsManifold I ∞ X] in
theorem dreal_add {f h : X → ℝ} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hh : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ h x)
    (v : TangentSpace I x) : dreal (fun y => f y + h y) x v = dreal f x v + dreal h x v :=
  congrArg (fun Λ : TangentSpace I x →L[ℝ] ℝ => Λ v) ((hasMFDerivAt_dreal hf).add (hasMFDerivAt_dreal hh)).mfderiv

omit [IsManifold I ∞ X] in
/-- The chain rule for `G ∘ f`, `G` a function of one variable. -/
theorem dreal_comp_real {f : X → ℝ} {G : ℝ → ℝ} {x : X} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x) (hG : DifferentiableAt ℝ G (f x))
    (v : TangentSpace I x) : dreal (fun y => G (f y)) x v = deriv G (f x) * dreal f x v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) G (f x) (fderiv ℝ G (f x)) := hG.hasFDerivAt.hasMFDerivAt
  have h2 := (h1.comp x (hasMFDerivAt_dreal hf)).mfderiv
  refine (congrArg (fun Λ : TangentSpace I x →L[ℝ] ℝ => Λ v) h2).trans ?_
  show fderiv ℝ G (f x) (dreal f x v) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

namespace IsNondecAt

variable {f h : X → ℝ} {x : X}

theorem congr (hf : g.IsNondecAt V f x) (hfh : h =ᶠ[𝓝 x] f) : g.IsNondecAt V h x :=
  ⟨hf.1.congr_of_eventuallyEq hfh, fun v hv hVv => by rw [dreal_congr hfh]; exact hf.2 v hv hVv⟩

theorem const (c : ℝ) : g.IsNondecAt V (fun _ => c) x :=
  ⟨contMDiffAt_const, fun v _ _ => by rw [dreal, mfderiv_const]; exact le_rfl⟩

theorem add (hf : g.IsNondecAt V f x) (hh : g.IsNondecAt V h x) : g.IsNondecAt V (fun y => f y + h y) x :=
  ⟨hf.1.add hh.1, fun v hv hVv => by rw [dreal_add hf.1 hh.1]; exact add_nonneg (hf.2 v hv hVv) (hh.2 v hv hVv)⟩

theorem const_mul (hf : g.IsNondecAt V f x) {k : ℝ} (hk : 0 ≤ k) : g.IsNondecAt V (fun y => k * f y) x := by
  refine ⟨contMDiffAt_const.mul hf.1, fun v hv hVv => ?_⟩
  rw [dreal_comp_real (G := fun s => k * s) hf.1 (by fun_prop), deriv_const_mul_field, deriv_id'', mul_one]
  exact mul_nonneg hk (hf.2 v hv hVv)

theorem sum {ι : Type*} {f : ι → X → ℝ} (s : Finset ι) (hf : ∀ i ∈ s, g.IsNondecAt V (f i) x) :
    g.IsNondecAt V (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end IsNondecAt

/-! ### § 2. A step -/

/-- **A step under a level of the time function `T`, at `z`**: `τ : X → [0, 1]`, `C^∞` on `X`, with `dτ(v) ≥ 0` for the future
causal `v`, and `dτ(v) > 0` near `z`. -/
theorem IsTimeFunction.exists_step [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) (z : X) :
    ∃ (τ : X → ℝ) (U : Set X), IsOpen U ∧ z ∈ U ∧ (∀ x, τ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, g.IsNondecAt V τ x) ∧
      ∀ x ∈ U, ∀ v : TangentSpace I x, g.IsCausal v → g.val x (V x) v < 0 → 0 < dreal τ x v := by
  classical
  haveI : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  haveI := g.nontrivial z
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
  -- the function of a cap at `p`, in `N`
  have hcap : ∀ p : X, ∀ N ∈ 𝓝 p, ∃ (f : X → ℝ) (K : Set X) (η : ℝ), IsCompact K ∧ K ⊆ N ∧ 0 < η ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ Function.support f ⊆ K ∧ f p ∈ Ioo (0 : ℝ) 1 ∧ ∀ x, T x < T p + η → g.IsNondecAt V f x ∧
        (f x ∈ Ioo (0 : ℝ) 1 → ∀ v : TangentSpace I x, g.IsCausal v → g.val x (V x) v < 0 → 0 < dreal f x v) := by
    intro p N hN
    obtain ⟨ψ, w, r, β, κ, η, hc⟩ := hT.exists_isMetricCap hV hn p hN one_pos
    obtain ⟨f, K, h1, h2, h3, h4, h5, h6⟩ := hc.exists_capFun
    exact ⟨f, K, η, h1, h2, hc.η_pos, h3, fun x hx => (h4 x hx).1, h5, fun x hx =>
      ⟨⟨(h6 x hx).1, fun v hv hVv => ((h6 x hx).2 v hv hVv).1⟩, fun h v hv hVv => ((h6 x hx).2 v hv hVv).2 h⟩⟩
  obtain ⟨f₀, K₀, η₀, -, -, hη₀, h01, -, hz0, hf₀⟩ := hcap z univ univ_mem
  obtain ⟨c, hzc, hcη⟩ := exists_between (lt_add_of_pos_right (T z) hη₀)
  -- a locally finite cover of the level `T = c` by the supports of functions of caps, zero at `z`
  let P : X → (X → ℝ) → Prop := fun p f => f z = 0 ∧ 0 < f p ∧ (∀ x, 0 ≤ f x) ∧ (∃ K, IsCompact K ∧ Function.support f ⊆ K) ∧
    ∃ η > 0, ∀ x, T x < T p + η → g.IsNondecAt V f x
  have hS : IsClosed {x | T x = c} := isClosed_eq hT.1 continuous_const
  have hbasis : ∀ p ∈ {x | T x = c}, (𝓝 p).HasBasis (P p) fun f => Function.support f := fun p hp => ⟨fun t => by
    constructor
    · intro ht
      have hpz : p ≠ z := by rintro rfl; exact hzc.ne hp
      obtain ⟨f, K, η, h1, h2, h3, h4, h5, h6, h7⟩ := hcap p _ (inter_mem ht (isOpen_compl_singleton.mem_nhds hpz))
      refine ⟨f, ⟨?_, h6.1, fun x => (h4 x).1, ⟨K, h1, h5⟩, η, h3, fun x hx => (h7 x hx).1⟩, h5.trans (h2.trans inter_subset_left)⟩
      by_contra h0
      exact (h2 (h5 h0)).2 rfl
    · rintro ⟨f, ⟨-, h1, -, -, η, h3, h4⟩, h5⟩
      have h6 := (h4 p (by linarith)).1.continuousAt
      exact mem_of_superset (h6.eventually_ne h1.ne') h5⟩
  obtain ⟨α, p, f, hf, hcov, hlf⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set hS hbasis
  -- the functions are smooth at the points of `T ≤ c`
  have hnd : ∀ a x, T x ≤ c → g.IsNondecAt V (f a) x := fun a x hx => by
    obtain ⟨-, -, -, -, η, h3, h4⟩ := (hf a).2
    have : T (p a) = c := (hf a).1
    exact h4 x (by linarith)
  -- weights that make the sum `≥ 2` on the level
  obtain ⟨S, hSc, hScl, hSs⟩ := exists_subset_iUnion_closed_subset (u := fun a => interior (Function.support (f a))) hS
    (fun a => isOpen_interior) (fun x _ => (hlf.point_finite x).subset fun a ha =>
      interior_subset (s := Function.support (f a)) ha) fun x hx => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hcov hx)
      exact mem_iUnion.2 ⟨a, mem_interior_iff_mem_nhds.2 ((hnd a x (le_of_eq hx)).1.continuousAt.eventually_ne ha)⟩
  have hk : ∀ a, ∃ k : ℝ, 0 < k ∧ ∀ x ∈ S a, T x = c → 2 ≤ k * f a x := fun a => by
    obtain ⟨-, -, h0, ⟨K, hK, hfK⟩, -⟩ := (hf a).2
    have hcpt : IsCompact (S a ∩ {x | T x = c}) :=
      hK.of_isClosed_subset ((hScl a).inter hS) fun x hx => hfK (interior_subset (hSs a hx.1))
    rcases (S a ∩ {x | T x = c}).eq_empty_or_nonempty with h1 | h1
    · exact ⟨1, one_pos, fun x hx hx' => absurd (show x ∈ S a ∩ {x | T x = c} from ⟨hx, hx'⟩) (by simp [h1])⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hcpt.exists_isMinOn h1 fun x hx => (hnd a x (le_of_eq hx.2)).1.continuousAt.continuousWithinAt
      have h2 : 0 < f a x₁ := lt_of_le_of_ne (h0 x₁) (Ne.symm (interior_subset (hSs a hx₁.1)))
      refine ⟨2 / f a x₁, by positivity, fun x hx hx' => ?_⟩
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      have : f a x₁ ≤ f a x := hmin ⟨hx, hx'⟩
      linarith
  choose k hk0 hk2 using hk
  have hlf' : LocallyFinite fun a => Function.support fun x => k a * f a x := hlf.subset fun a x hx h => hx (by
    show k a * f a x = 0
    rw [h, mul_zero])
  set Ψ : X → ℝ := fun x => ∑ᶠ a, k a * f a x with hΨ
  have hΨn : ∀ x, T x ≤ c → g.IsNondecAt V Ψ x := fun x hx => by
    obtain ⟨s, hs⟩ := finsum_eventually_eq_sum hlf' x
    exact (IsNondecAt.sum s fun a _ => (hnd a x hx).const_mul (hk0 a).le).congr hs
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x => finsum_nonneg fun a => mul_nonneg (hk0 a).le ((hf a).2.2.2.1 x)
  have hΨz : Ψ z = 0 := by
    have : ∀ a, k a * f a z = 0 := fun a => by rw [(hf a).2.1, mul_zero]
    simp only [hΨ, this, finsum_zero]
  have hΨ2 : ∀ x, T x = c → 2 ≤ Ψ x := fun x hx => by
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hSc hx)
    exact (hk2 a x ha hx).trans (single_le_finsum a (hlf'.point_finite x) fun b => mul_nonneg (hk0 b).le ((hf b).2.2.2.1 x))
  -- the step
  set Φ : X → ℝ := fun x => f₀ x + Ψ x with hΦ
  have hΦn : ∀ x, T x ≤ c → g.IsNondecAt V Φ x := fun x hx => (hf₀ x (by linarith)).1.add (hΨn x hx)
  set τ : X → ℝ := fun x => if T x < c then Real.smoothTransition (Φ x) else 1 with hτ
  have hst : ∀ s, DifferentiableAt ℝ Real.smoothTransition s := fun s =>
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s
  have hτ1 : ∀ x, T x < c → τ =ᶠ[𝓝 x] fun y => Real.smoothTransition (Φ y) := fun x hx => by
    filter_upwards [(isOpen_lt hT.1 continuous_const).mem_nhds hx] with y hy
    exact if_pos hy
  have hτ2 : ∀ x, c ≤ T x → τ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · have h1 : 1 < Φ x := by have := hΨ2 x h.symm; have := (h01 x).1; simp only [hΦ]; linarith
      filter_upwards [(hΦn x h.symm.le).1.continuousAt.eventually_const_lt h1] with y hy
      simp only [hτ]
      split_ifs
      · exact Real.smoothTransition.one_of_one_le hy.le
      · rfl
    · filter_upwards [(isOpen_lt continuous_const hT.1).mem_nhds h] with y hy
      exact if_neg (not_lt.2 (le_of_lt hy))
  have hderiv : ∀ x, T x < c → ∀ v : TangentSpace I x, dreal τ x v = deriv Real.smoothTransition (Φ x) * dreal Φ x v :=
    fun x hx v => by rw [dreal_congr (hτ1 x hx), dreal_comp_real (hΦn x hx.le).1 (hst _)]
  refine ⟨τ, {x | T x < c} ∩ {x | f₀ x ∈ Ioo (0 : ℝ) 1 ∧ Φ x ∈ Ioo (0 : ℝ) 1}, ?_, ⟨hzc, hz0, ?_⟩, fun x => ?_, fun x => ?_, ?_⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 := (hf₀ x (by linarith [show T x < c from hx.1])).1.1.continuousAt
    have h2 := (hΦn x (le_of_lt hx.1)).1.continuousAt
    exact inter_mem ((isOpen_lt hT.1 continuous_const).mem_nhds hx.1)
      (inter_mem (h1 (isOpen_Ioo.mem_nhds hx.2.1)) (h2 (isOpen_Ioo.mem_nhds hx.2.2)))
  · simpa only [hΦ, hΨz, add_zero] using hz0
  · simp only [hτ]
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp
  · rcases lt_or_ge (T x) c with hx | hx
    · refine ⟨((show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).contMDiff.contMDiffAt.comp x (hΦn x hx.le).1).congr_of_eventuallyEq
        (hτ1 x hx), fun v hv hVv => ?_⟩
      rw [hderiv x hx]
      exact mul_nonneg GX.TimeStep.smoothTransition_monotone.deriv_nonneg ((hΦn x hx.le).2 v hv hVv)
    · exact (IsNondecAt.const 1).congr (hτ2 x hx)
  · rintro x ⟨hx, h0, h1⟩ v hv hVv
    have hx' : T x < c := hx
    rw [hderiv x hx', show Φ = fun y => f₀ y + Ψ y from rfl,
      dreal_add (hf₀ x (by linarith)).1.1 (hΨn x hx'.le).1]
    exact mul_pos (GX.TimeStep.deriv_smoothTransition_pos h1.1 h1.2)
      (add_pos_of_pos_of_nonneg ((hf₀ x (by linarith)).2 h0 v hv hVv) ((hΨn x hx'.le).2 v hv hVv))

/-! ### § 3. A countable sum of `C^∞` functions on a manifold -/

omit [IsManifold I ∞ X] in
/-- The chain rule through a chart. -/
theorem dreal_comp_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ψ : X → F} {G : F → ℝ} {f : X → ℝ} {x : X}
    (hψ : MDifferentiableAt I 𝓘(ℝ, F) ψ x) (hG : DifferentiableAt ℝ G (ψ x)) (hf : f =ᶠ[𝓝 x] G ∘ ψ) (v : TangentSpace I x) :
    dreal f x v = fderiv ℝ G (ψ x) (mfderiv I 𝓘(ℝ, F) ψ x v) := by
  rw [dreal_congr hf]
  exact congrArg (fun Λ : TangentSpace I x →L[ℝ] ℝ => Λ v) (hG.hasFDerivAt.hasMFDerivAt.comp x hψ.hasMFDerivAt).mfderiv

omit [IsManifold I ∞ X] in
/-- **A countable sum with small constants.** On a σ-compact manifold with `C^∞` charts to open sets of a space `F` of finite
dimension, for `C^∞` functions `τ_k` there are `c_k > 0` such that `Σ c_k τ_k` is `C^∞` and is differentiated term by term. -/
theorem exists_contMDiff_sum [SigmaCompactSpace X] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (hch : ∀ z : X, ∃ ψ : OpenPartialHomeomorph X F, z ∈ ψ.source ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ ψ ψ.source ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ ψ.symm ψ.target)
    {τ : ℕ → X → ℝ} (hτ : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (τ k)) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k ∧ c k ≤ (1 / 2) ^ k) ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => ∑' k, c k * τ k x) ∧
      ∀ (x : X) (v : TangentSpace I x), HasSum (fun k => c k * dreal (τ k) x v) (dreal (fun x => ∑' k, c k * τ k x) x v) := by
  have hloc : ∀ z : X, ∃ (ψ : OpenPartialHomeomorph X F) (W : Set X) (G : ℕ → F → ℝ) (B : ℕ → ℕ → ℝ), W ∈ 𝓝 z ∧ IsOpen W ∧
      (∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, F) ∞ ψ x) ∧ (∀ k, ContDiff ℝ ∞ (G k)) ∧ (∀ k, ∀ x ∈ W, τ k x = G k (ψ x)) ∧
        ∀ i k e, ‖iteratedFDeriv ℝ i (G k) e‖ ≤ B i k := by
    intro z
    obtain ⟨ψ, hz, h1, h2⟩ := hch z
    obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds (ψ.map_source hz))
    let χ : ContDiffBump (ψ z) := ⟨r / 2, r, by linarith, by linarith⟩
    have hG : ∀ k, ContDiff ℝ ∞ fun e => χ e * τ k (ψ.symm e) := fun k => contDiff_iff_contDiffAt.2 fun e => by
      by_cases he : e ∈ Metric.closedBall (ψ z) r
      · have h3 : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞ (fun e => τ k (ψ.symm e)) e :=
          (hτ k).contMDiffAt.comp e (h2.contMDiffAt (ψ.open_target.mem_nhds (hrt he)))
        exact χ.contDiff.contDiffAt.mul h3.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds he] with e' he'
        rw [χ.zero_of_le_dist (le_of_lt (not_le.1 he')), zero_mul]
    have hGc : ∀ k, HasCompactSupport fun e => χ e * τ k (ψ.symm e) := fun k => χ.hasCompactSupport.mul_right
    have hB : ∀ i k, ∃ B, ∀ e, ‖iteratedFDeriv ℝ i (fun e => χ e * τ k (ψ.symm e)) e‖ ≤ B := fun i k =>
      ((hGc k).iteratedFDeriv i).exists_bound_of_continuous ((hG k).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose B hB using hB
    have hWo : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball (ψ z) (r / 2)) := ψ.isOpen_inter_preimage Metric.isOpen_ball
    refine ⟨ψ, _, fun k e => χ e * τ k (ψ.symm e), B, hWo.mem_nhds ⟨hz, Metric.mem_ball_self (by linarith)⟩, hWo,
      fun x hx => h1.contMDiffAt (ψ.open_source.mem_nhds hx.1), hG, fun k x hx => ?_, hB⟩
    simp only [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2), one_mul, ψ.left_inv hx.1]
  choose ψ W G B hWz hWo hψ hG hτG hB using hloc
  obtain ⟨D, hD, hDc⟩ := countable_cover_nhds_of_sigmaCompact hWz
  haveI : Countable D := hD.to_subtype
  obtain ⟨c, hc1, hc2⟩ := GX.SmoothTimeFunction.exists_constants fun z : D => B z
  have key : ∀ x, ∃ z, x ∈ W z ∧ ContDiff ℝ ∞ (fun e => ∑' k, c k * G z k e) ∧
      ∀ e v, HasSum (fun k => c k * fderiv ℝ (G z k) e v) (fderiv ℝ (fun e => ∑' k, c k * G z k e) e v) := fun x => by
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hDc.symm.subset (mem_univ x))
    obtain ⟨n, hn⟩ := hc2 ⟨z, hz⟩
    exact ⟨z, hxz, GX.SmoothTimeFunction.contDiff_sum (hG z) (hB z) (fun k => (hc1 k).1) hn⟩
  have heq : ∀ x z, x ∈ W z → (fun x => ∑' k, c k * τ k x) =ᶠ[𝓝 x] (fun e => ∑' k, c k * G z k e) ∘ ψ z := fun x z hx => by
    filter_upwards [(hWo z).mem_nhds hx] with y hy
    simp only [Function.comp_apply, hτG z _ y hy]
  refine ⟨c, hc1, fun x => ?_, fun x v => ?_⟩
  · obtain ⟨z, hx, h1, -⟩ := key x
    exact (h1.contMDiff.contMDiffAt.comp x (hψ z x hx)).congr_of_eventuallyEq (heq x z hx)
  · obtain ⟨z, hx, h1, h2⟩ := key x
    have hd := (hψ z x hx).mdifferentiableAt (by simp)
    rw [dreal_comp_chart hd (h1.differentiable (by simp) _) (heq x z hx)]
    convert h2 (ψ z x) (mfderiv I 𝓘(ℝ, F) (ψ z) x v) using 3 with k
    exact dreal_comp_chart hd ((hG z k).differentiable (by simp) _)
      (by filter_upwards [(hWo z).mem_nhds hx] with y hy using hτG z k y hy) v

/-! ### § 4. The theorem -/

/-- **From a time function to a `C^∞` one**, with `dS(v) > 0` for every future causal vector `v`. -/
theorem IsTimeFunction.exists_smooth [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) :
    ∃ S : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ S ∧
      ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → g.val x (V x) v < 0 → 0 < dreal S x v := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ => 0, contMDiff_const, fun x => isEmptyElim x⟩
  haveI := g.nontrivial x₀
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
  choose τ U hUo hzU h01 hnd hpos using hT.exists_step hV
  obtain ⟨D, hD, hDc⟩ := countable_cover_nhds_of_sigmaCompact fun z => (hUo z).mem_nhds (hzU z)
  have hDn : D.Nonempty := by
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hDc.symm.subset (mem_univ x₀))
    exact ⟨z, hz⟩
  obtain ⟨p, hp⟩ := hD.exists_eq_range hDn
  let e : (ℝ × 𝔼 n) ≃L[ℝ] WithLp 2 (ℝ × 𝔼 n) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (𝔼 n)).symm
  obtain ⟨c, hc, hS, hsum⟩ := exists_contMDiff_sum (F := WithLp 2 (ℝ × 𝔼 n)) (τ := fun k => τ (p k)) (fun z => by
    obtain ⟨ψ, w, r, β, κ, η, hψ⟩ := hT.exists_isMetricCap hV hn z univ_mem one_pos
    refine ⟨ψ.trans e.toHomeomorph.toOpenPartialHomeomorph, by simpa using hψ.mem, ?_, ?_⟩
    · exact (e.contDiff.contMDiff.comp_contMDiffOn hψ.contMDiffOn).mono (by simp)
    · exact hψ.contMDiffOn_symm.comp e.symm.contDiff.contMDiff.contMDiffOn (fun q hq => by simpa using hq))
    fun k x => (hnd (p k) x).1
  refine ⟨_, hS, fun x v hv hVv => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hDc.symm.subset (mem_univ x))
  obtain ⟨k, rfl⟩ := hp.subset hz
  rw [← (hsum x v).tsum_eq]
  exact (hsum x v).summable.tsum_pos (fun j => mul_nonneg (hc j).1.le ((hnd (p j) x).2 v hv hVv)) k
    (mul_pos (hc k).1 (hpos (p k) x hxz v hv hVv))

/-- **A metric with a time function is stably causal**. -/
theorem IsTimeFunction.isStablyCausal [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SigmaCompactSpace X]
    (hV : g.IsTimeOrientation V) {T : X → ℝ} (hT : g.IsTimeFunction V T) : g.IsStablyCausal := by
  obtain ⟨S, hS, hpos⟩ := hT.exists_smooth hV
  refine isStablyCausal_of_temporal g hS fun x v hv => ?_
  rcases lt_or_gt_of_ne ((hV.timelike x).val_ne_zero hv) with h | h
  · exact (hpos x v hv h).ne'
  · have h1 := hpos x (-v) ⟨neg_ne_zero.2 hv.1, by simpa using hv.2⟩ (by simpa using h)
    intro h0
    rw [map_neg, h0, neg_zero] at h1
    exact h1.false

/-- **The theorem of l.2394–2398** (`bbsthm:stabletime`), in the readings of record DEC-336, DEC-340, DEC-342: `g` is stably causal
if and only if it has a time function; if it has one, it has a `C^∞` one, `S`, and `S` can be taken with `dS(v) > 0` for every future causal `v`. -/
theorem bbsthm_stabletime [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SecondCountableTopology X]
    (hV : g.IsTimeOrientation V) :
    (g.IsStablyCausal ↔ ∃ T : X → ℝ, g.IsTimeFunction V T) ∧
      ((∃ T : X → ℝ, g.IsTimeFunction V T) → ∃ S : X → ℝ, g.IsTimeFunction V S ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ S ∧
        ∀ (x : X) (v : TangentSpace I x), g.IsCausal v → g.val x (V x) v < 0 → 0 < dreal S x v) := by
  haveI : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional I
  refine ⟨⟨fun h => h.exists_isTimeFunction hV, fun ⟨T, hT⟩ => hT.isStablyCausal hV⟩, fun ⟨T, hT⟩ => ?_⟩
  obtain ⟨S, hS, hpos⟩ := hT.exists_smooth hV
  exact ⟨S, isTimeFunction_of_temporal hV hS hpos, hS, hpos⟩

/-- The first sentence, under the name of `GX/Lorentz/TemporalMetric.lean`. -/
theorem stableTimeTheorem [FiniteDimensional ℝ E] [BoundarylessManifold I X] [T2Space X] [SecondCountableTopology X] :
    StableTimeTheorem I X := fun _ _ hV => (bbsthm_stabletime hV).1

end GX.MetricDomination.LorentzMetric

/-! ### § 5. Instances -/

namespace GX.MetricDomination

open LorentzMetric
open scoped LorentzMetric

/-- `T = t + sin(x)/2` on the plane. -/
def waveTime (p : ℝ × ℝ) : ℝ := p.1 + Real.sin p.2 / 2

theorem contMDiff_waveTime : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ waveTime := by
  have : ContDiff ℝ ∞ waveTime := by unfold waveTime; fun_prop
  exact this.contMDiff

theorem dreal_waveTime (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    dreal waveTime p v = v.1 + Real.cos p.2 / 2 * v.2 := by
  have h : HasFDerivAt waveTime (ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2⁻¹ : ℝ) • (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sin.const_smul (2⁻¹ : ℝ))
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show q.1 + Real.sin q.2 / 2 = q.1 + 2⁻¹ * Real.sin q.2
    ring
  rw [dreal, mfderiv_eq_fderiv, h.fderiv]
  show v.1 + 2⁻¹ * (Real.cos p.2 * v.2) = _
  ring

theorem waveTime_ne_zero (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) (hv : (plane 1 one_pos).IsCausal v) :
    dreal waveTime p v ≠ 0 := fun h => by
  rw [dreal_waveTime] at h
  have h1 := hv.2
  rw [plane_val] at h1
  have h2 := Real.cos_sq_le_one p.2
  have h3 : v.1 = -(Real.cos p.2 / 2 * v.2) := by linarith
  have h4 : v.2 = 0 := by
    have : v.2 * v.2 ≤ 0 := by rw [h3] at h1; nlinarith [mul_nonneg (sub_nonneg.2 h2) (mul_self_nonneg v.2)]
    exact mul_self_eq_zero.1 (le_antisymm this (mul_self_nonneg _))
  exact hv.1 (Prod.ext (by rw [h3, h4, mul_zero, neg_zero]; rfl) h4)

/-- **The metric `dx² − dt² − (dt + cos(x) dx/2)²` of the plane**: its cones depend on `x`. -/
def wave : LorentzMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) := (plane 1 one_pos).subDiffSq waveTime contMDiff_waveTime waveTime_ne_zero

theorem wave_val (p : ℝ × ℝ) (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p) :
    wave.val p v v = v.2 * v.2 - v.1 * v.1 - (v.1 + Real.cos p.2 / 2 * v.2) ^ 2 := by
  rw [wave, subDiffSq_val, plane_val, dreal_waveTime]; ring

/-- The cones vary: `∂_t − (6/5) ∂_x` is time-like on the line `x = π/2` and is not causal on the line `x = 0`. -/
theorem wave_cones_vary : wave.val (0, Real.pi / 2) ((1 : ℝ), (-(6 / 5) : ℝ)) ((1 : ℝ), (-(6 / 5) : ℝ)) < 0 ∧
    0 < wave.val (0, 0) ((1 : ℝ), (-(6 / 5) : ℝ)) ((1 : ℝ), (-(6 / 5) : ℝ)) := by
  constructor <;> rw [wave_val] <;> norm_num

theorem wave_isTimeOrientation : wave.IsTimeOrientation fun _ ↦ ((1 : ℝ), (0 : ℝ)) :=
  Dominates.isTimeOrientation (g := plane 1 one_pos) (g' := wave) (dominates_subSq
    (hℓ := contMDiff_sq_dreal contMDiff_waveTime) (hd := waveTime_ne_zero)) (plane_isTimeOrientation 1 one_pos)

theorem wave_isStablyCausal : wave.IsStablyCausal :=
  isStablyCausal_of_temporal wave contMDiff_waveTime fun p v hv h0 => by
    have h1 := hv.2
    rw [wave, subDiffSq_val, h0, mul_zero, sub_zero] at h1
    exact waveTime_ne_zero p v ⟨hv.1, h1⟩ h0

/-- All the hypotheses at once, with cones that vary: both sides of the theorem are true, and there is a `C^∞` time function. -/
theorem wave_stabletime : ∃ T : ℝ × ℝ → ℝ, wave.IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) T ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ T := by
  have h := bbsthm_stabletime wave_isTimeOrientation
  obtain ⟨S, h1, h2, -⟩ := h.2 (h.1.1 wave_isStablyCausal)
  exact ⟨S, h1, h2⟩

/-- Caps at every point, for a metric whose cones vary and some time function of it. -/
theorem wave_exists_isMetricCap (z : ℝ × ℝ) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 z) :
    ∃ (T : ℝ × ℝ → ℝ) (ψ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × EuclideanSpace ℝ (Fin 1))) (w : EuclideanSpace ℝ (Fin 1) → ℝ)
      (r β κ η : ℝ), wave.IsMetricCap (fun _ ↦ ((1 : ℝ), (0 : ℝ))) T z N 1 ψ w r β κ η := by
  obtain ⟨T, hT⟩ := wave_isStablyCausal.exists_isTimeFunction wave_isTimeOrientation
  exact ⟨T, hT.exists_isMetricCap wave_isTimeOrientation (by simp) z hN one_pos⟩

/-! A time function that is not differentiable, for a metric whose cones vary. -/

/-- A function `t + |x|/k` of the plane is not differentiable at the points of the line `x = 0`. -/
theorem corner_mdifferentiableAt_false {k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    ¬ MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => p.1 + |p.2| / k) (t, 0) := fun h => by
  have h1 : DifferentiableAt ℝ (fun s : ℝ => t + |s| / k) 0 :=
    h.differentiableAt.comp (0 : ℝ) (f := fun s : ℝ => (t, s)) (by fun_prop)
  refine not_differentiableAt_abs_zero (((h1.sub_const t).mul_const k).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  show |s| = (t + |s| / k - t) * k
  field_simp
  ring

/-- The cones of `wave` are in those of `dx² − 8 dt²`. -/
theorem wave_dominates : wave ≺ plane 8 (by norm_num) := fun p v hv => by
  show (plane 8 _).val p v v < 0
  have h1 := hv.2
  rw [wave_val] at h1
  rw [plane_val]
  have h2 := Real.cos_sq_le_one p.2
  set c := Real.cos p.2
  by_contra hn
  push Not at hn
  have h3 : v.2 * v.2 ≤ 0 := by
    nlinarith [sq_nonneg (3 * c * v.1 - v.2), mul_nonneg (sub_nonneg.2 h2) (mul_self_nonneg v.2),
      mul_nonneg (sub_nonneg.2 h2) (mul_self_nonneg v.1), sq_nonneg (3 * v.1 - c * v.2)]
  have h4 : v.2 = 0 := mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _))
  have h5 : v.1 = 0 := mul_self_eq_zero.1 (le_antisymm (by rw [h4] at hn; linarith) (mul_self_nonneg _))
  exact hv.1 (Prod.ext h5 h4)

/-- `t + |x|/3` is a time function of `wave`. -/
theorem wave_isTimeFunction_corner : wave.IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) fun p : ℝ × ℝ => p.1 + |p.2| / 3 := by
  refine IsTimeFunction.of_dominates ⟨by fun_prop, fun J c hc r hr r' hr' hne => ?_⟩ wave_dominates
  have h1 := hc.chron (g' := plane 9 (by norm_num)) ((plane_dominates_iff _ _).2 (by norm_num)) hr hr' hne
  have key : ∀ k : ℝ, |k| = 1 / 3 → (c r).1 + k * (c r).2 < (c r').1 + k * (c r').2 := fun k hk => by
    set Λ : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + k • ContinuousLinearMap.snd ℝ ℝ ℝ with hΛ
    refine h1.lt (f := Λ) (fun x _ => Λ.differentiableAt.mdifferentiableAt) fun x _ v hv hVv => ?_
    have h2 : dreal (I := 𝓘(ℝ, ℝ × ℝ)) Λ x v = v.1 + k * v.2 := by
      rw [dreal, mfderiv_eq_fderiv, Λ.fderiv]; rfl
    rw [h2]
    have h3 : (plane 9 (by norm_num)).val x v v < 0 := hv
    rw [plane_val] at h3 hVv
    simp only [zero_mul, zero_sub] at hVv
    have h4 : 0 < v.1 := by linarith
    have h5 : k ^ 2 = 1 / 9 := by rw [← sq_abs, hk]; norm_num
    by_contra hn
    push Not at hn
    have h6 : v.1 ^ 2 ≤ (k * v.2) ^ 2 := by nlinarith
    rw [mul_pow, h5] at h6
    nlinarith
  have k1 := key (1 / 3) (by norm_num)
  have k2 := key (-(1 / 3)) (by norm_num)
  show (c r).1 + |(c r).2| / 3 < (c r').1 + |(c r').2| / 3
  rcases abs_cases (c r).2 with h | h <;> rw [h.1] <;> linarith [le_abs_self (c r').2, neg_abs_le (c r').2]

/-- **All at once**: cones that vary, a time function that is not differentiable at the points of a line; the theorem gives that
the metric is stably causal, and a `C^∞` time function. -/
theorem wave_corner_stabletime : wave.IsStablyCausal ∧ ∃ S : ℝ × ℝ → ℝ, wave.IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) S ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ S := by
  have h := bbsthm_stabletime wave_isTimeOrientation
  obtain ⟨S, h1, h2, -⟩ := h.2 ⟨_, wave_isTimeFunction_corner⟩
  exact ⟨h.1.2 ⟨_, wave_isTimeFunction_corner⟩, S, h1, h2⟩

/-- From the time function `t + |x|/2` of `dx² − dt²`, whose levels have a corner, a `C^∞` one. -/
theorem plane_corner_exists_smooth : ∃ S : ℝ × ℝ → ℝ, (plane 1 one_pos).IsTimeFunction (fun _ ↦ ((1 : ℝ), (0 : ℝ))) S ∧
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ S := by
  obtain ⟨S, h1, h2, -⟩ := (bbsthm_stabletime (plane_isTimeOrientation 1 one_pos)).2 ⟨_, plane_isTimeFunction_corner⟩
  exact ⟨S, h1, h2⟩

/-- The null cylinder `ℝ × 𝕊¹`, `−du dv`, has the hypotheses of the theorem, and both sides of the equivalence are false. -/
theorem nullCylinder_stabletime : (nullCylinder.IsStablyCausal ↔
    ∃ T : ℝ × Circle → ℝ, nullCylinder.IsTimeFunction nullOrientation T) ∧ ¬ nullCylinder.IsStablyCausal :=
  ⟨(bbsthm_stabletime nullCylinder_isTimeOrientation).1, nullCylinder_isStablyCausal_false⟩

end GX.MetricDomination
