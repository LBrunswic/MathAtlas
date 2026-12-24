import GX.Lorentz.TimeStep
import GX.Lorentz.CauchyGloballyHyperbolic
import GX.Lorentz.HypTriangleDoubleCone
import GX.BBS.InextensibleCurves

/-!
# BBS § 6.4: a globally hyperbolic singular AdS spacetime with particles has a time function whose levels are all smooth Cauchy surfaces

* **`bbsprop:ghtime`** — `colI_v1.tex:2476` — `bbsprop_ghtime`; with no Causality, `ghtime_of_curves`.

In the readings of record DEC-338. Target `T-bbs-s6-ghtime-smooth` (`roadmap/roadmap.toml`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N70 § 2). `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**,
standard axioms only.

> Let `M` be a singular AdS spacetime without interaction and with singular set reduced to massive particles. Assume
> that `M` is globally hyperbolic. Then `M` admits a time function `T : M → ℝ` such that every level `T⁻¹(t)` is a
> Cauchy surface. (l.2479–2483)

The words. Time functions are « maps `T : M → ℝ` which are strictly increasing along any future oriented causal
curve » (l.2375–2376). « A singular AdS spacetime is globally hyperbolic if it admits a Cauchy surface » (l.2465). « A
space-like surface `S` is a Cauchy surface if it is acausal and intersects every inextendible causal curve in `M` »
(l.2451); a space-like surface is « a closed edgeless locally acausal subset whose intersection with the regular part
is a smooth embedded space-like surface » (l.2368–2369).

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1, `C` its Causality of record.
* **`GX.SmoothTimeFunction.bbsprop_ghtime`**: the row, from `A.IsGloballyHyperbolicFor C`. One `T : M → ℝ`, a Cauchy
  time function, strictly increasing along the causal curves, and for every `t ∈ ℝ` the level `T⁻¹(t)` is a Cauchy
  surface of record, `C^∞` off the lines. More than printed: `T` is `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0`
  future causal, and onto `ℝ`.
* **`ghtime_of_curves`**: the printed words with no Causality, in the causal curves of record of `A`.
* `exists_smoothTimeFunction`: from a Cauchy surface, smooth or not (`IsTopCauchySurfaceFor`).
* `lt_along_curve`, `strictMonoOn_along_curve`: from « `x ≤ y`, `x ≠ y` » to the curves.
* The sum. `exists_constants`, `contDiff_sum`, `exists_smooth_sum`: for countably many functions `C^∞` off the lines
  there are constants `c_k > 0` for which `Σ c_k f_k` is `C^∞` off the lines and differentiated term by term.
  `exists_bounded`: the sum of the steps, with values in `]0, s[`. `chg`: `log u − log(s − u)`.
* The levels. `exists_implicit_nhds`, `isSpacelikeSmooth_level`: off the lines, a `C^∞` graph of slope `< 1`.
  `isCauchySurfaceFor_of_isSpacelikeC1`: a Cauchy surface which is `C¹` off the lines is of record.
* `isCauchyTimeFunction_of_strict`: continuous, strict, with Cauchy levels, is a Cauchy time function of record.
* Instances: `exists_smoothTimeFunction_instance`, `ℝ × HypPlaneCone θ`, any `θ > 0`, with a particle, no level
  compact (`noncompact_of_isCauchySurface`); `exists_smoothTimeFunction_instance_compact`, `ℝ × S`, `S` a cone sphere
  with three cone points of angle `π/2`, a compact Cauchy surface.

The proof is not the printed one: no metric is perturbed. A Cauchy surface gives global hyperbolicity
(`GX.Lorentz.CauchyGloballyHyperbolic`), so Geroch's function `T₀`, continuous. Countably many steps `τ_k` between
levels of `T₀` have strict sets that cover `M` (`GX.TimeStep.exists_countable_timeSteps`). `T₁ = Σ c_k τ_k`,
`s = Σ c_k`; if `Σ_{k<n} c_k > max(t, s − t)`, then `T₁ < t` before all the steps `k < n` and `T₁ > t` after them, so
`T₁` takes the value `t` once on each inextensible causal curve. `T = log(T₁/(s − T₁))`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS spacetime, no interaction, singular set reduced to massive particles (l.2479–2481, l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « spacetime », a manifold | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible hypotheses, see (a); DEC-338 (a) |
| the causal curves of `M` | ✓ `C` with `C.toPrecausality = A.precausality`, a clause of `hG`; it is unique. In `ghtime_of_curves`, the curves of `A` |
| « globally hyperbolic » (l.2465) | ✓ `A.IsGloballyHyperbolicFor C`, of record; ⚠ weakened in `exists_smoothTimeFunction`: the surface need not be smooth |
| « a time function `T : M → ℝ` » (l.2375–2376) | ✓ strictly increasing along every causal curve over any interval, see (b); stronger: continuous, `C.IsCauchyTimeFunction T` |
| « every level `T⁻¹(t)` » | ✓ every `t ∈ ℝ`, not only the `t` in the range |
| « is a Cauchy surface » (l.2451) | ✓ `IsSmoothCauchySurfaceFor`: of record, and `C^∞` off the lines |

## SCOPE (disclosed)

* **(a) Hausdorff and second countable** are not printed. They are of record for this row by DEC-338 (a), as for
  `bbsrem:defined_cauchy_surfaces_smooth` by DEC-337 (c).
* **(b) « Strictly increasing »**: a causal curve of record may stay at a point, and there `T` stays too. So
  `T(γ r) < T(γ r')`, `r < r'`, is stated when `γ` is not constant on `[r, r']`. This is the most that holds for
  every map `T`; for an injective curve it is `StrictMonoOn` (DEC-338 (b)).
* **(c) On the lines** `T` is continuous and strictly increasing; no smoothness of `T` is claimed there, for the atlas
  of § 6.1. At the points of the lines a level has the clauses of l.2368, closed, edgeless, locally acausal, and no
  tangent cone is described (DEC-337 (d)).
* **(d) Not here**: the decomposition `M ≈ S × ℝ`, in `GX/Lorentz/ParticleSplitting.lean`, and the printed proof; the remarks on it are with
  the row, in the ledger.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the
strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.AdSCover GX.GraphReplace
open GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.TimeStep GX.InextensibleCurves

namespace GX.SmoothTimeFunction

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. A countable sum of `C^∞` functions with small constants -/

section Sum

/-- **The constants.** For countably many families of bounds `B j i k` there are `0 < c k ≤ 2^{-k}` with, for
each `j`, `c k * B j i k ≤ 2^{-k}` for `i ≤ k` and `k` large. -/
theorem exists_constants {J : Type*} [Countable J] (B : J → ℕ → ℕ → ℝ) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k ∧ c k ≤ (1 / 2) ^ k) ∧
      ∀ j, ∃ n, ∀ i k, i ≤ k → n ≤ k → c k * B j i k ≤ (1 / 2) ^ k := by
  obtain ⟨g, hg⟩ := exists_injective_nat J
  have hfin : ∀ k, {j | g j ≤ k}.Finite := fun k => (finite_Iic k).preimage hg.injOn
  set D : ℕ → ℝ := fun k => 1 + ∑ j ∈ (hfin k).toFinset, ∑ i ∈ Finset.range (k + 1), |B j i k| with hD
  have hD1 : ∀ k, 1 ≤ D k := fun k => by
    have : 0 ≤ ∑ j ∈ (hfin k).toFinset, ∑ i ∈ Finset.range (k + 1), |B j i k| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    simp only [hD]; linarith
  have hp : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  refine ⟨fun k => (1 / 2) ^ k / D k, fun k => ⟨div_pos (hp k) (one_pos.trans_le (hD1 k)),
    div_le_self (hp k).le (hD1 k)⟩, fun j => ⟨g j, fun i k hi hk => ?_⟩⟩
  have h1 : B j i k ≤ D k := by
    have h2 : |B j i k| ≤ ∑ i ∈ Finset.range (k + 1), |B j i k| :=
      Finset.single_le_sum (f := fun i => |B j i k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    have h3 : ∑ i ∈ Finset.range (k + 1), |B j i k| ≤
        ∑ j ∈ (hfin k).toFinset, ∑ i ∈ Finset.range (k + 1), |B j i k| :=
      Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (k + 1), |B j i k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) ((hfin k).mem_toFinset.2 hk)
    simp only [hD]; linarith [le_abs_self (B j i k)]
  show (1 / 2) ^ k / D k * B j i k ≤ (1 / 2) ^ k
  rw [div_mul_eq_mul_div, div_le_iff₀ (one_pos.trans_le (hD1 k))]
  exact mul_le_mul_of_nonneg_left h1 (hp k).le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The sum is `C^∞`, and is differentiated term by term.** -/
theorem contDiff_sum {f : ℕ → E → ℝ} {B : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {n : ℕ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hB : ∀ i k x, ‖iteratedFDeriv ℝ i (f k) x‖ ≤ B i k) (hc0 : ∀ k, 0 < c k)
    (hc : ∀ i k, i ≤ k → n ≤ k → c k * B i k ≤ (1 / 2) ^ k) :
    ContDiff ℝ ∞ (fun x => ∑' k, c k * f k x) ∧
      ∀ x v, HasSum (fun k => c k * fderiv ℝ (f k) x v) (fderiv ℝ (fun x => ∑' k, c k * f k x) x v) := by
  have hgeo : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k := summable_geometric_two
  have hg : ∀ k, ContDiff ℝ ∞ fun x => c k * f k x := fun k => contDiff_const.mul (hf k)
  have hit : ∀ i k x, ‖iteratedFDeriv ℝ i (fun x => c k * f k x) x‖ ≤ c k * B i k := fun i k x => by
    have h1 : iteratedFDeriv ℝ i (fun x => c k * f k x) x = c k • iteratedFDeriv ℝ i (f k) x :=
      iteratedFDeriv_const_smul_apply (a := c k) ((hf k).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [h1, norm_smul, Real.norm_of_nonneg (hc0 k).le]
    exact mul_le_mul_of_nonneg_left (hB i k x) (hc0 k).le
  have hev : ∀ i, ∀ᶠ k in (cofinite : Filter ℕ), c k * B i k ≤ (1 / 2) ^ k := fun i => by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop (max i n)] with k hk
    exact hc i k ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk)
  have hB0 : ∀ i k, 0 ≤ c k * B i k := fun i k => (norm_nonneg _).trans (hit i k 0)
  have hsum : ∀ i, Summable fun k => c k * B i k := fun i =>
    Summable.of_norm_bounded_eventually hgeo ((hev i).mono fun k hk => by
      rwa [Real.norm_of_nonneg (hB0 i k)])
  refine ⟨contDiff_tsum_of_eventually hg (v := fun _ k => (1 / 2 : ℝ) ^ k) (fun _ _ => hgeo)
    fun i _ => (hev i).mono fun k hk x => (hit i k x).trans hk, fun x v => ?_⟩
  have h1 : ∀ k x, ‖fderiv ℝ (fun x => c k * f k x) x‖ ≤ c k * B 1 k := fun k x => by
    rw [← norm_iteratedFDeriv_one]; exact hit 1 k x
  have h0 : Summable fun k => c k * f k 0 := (hsum 0).of_norm_bounded fun k => by
    have := hit 0 k 0; rwa [norm_iteratedFDeriv_zero] at this
  have h2 := hasFDerivAt_tsum (hsum 1)
    (fun k x => ((hg k).differentiable infty_ne x).hasFDerivAt) h1 h0 x
  have h3 : Summable fun k => fderiv ℝ (fun x => c k * f k x) x := (hsum 1).of_norm_bounded fun k => h1 k x
  have h4 := (ContinuousLinearMap.apply ℝ ℝ v).hasSum h3.hasSum
  rw [h2.fderiv]
  have h5 : (fun k => c k * fderiv ℝ (f k) x v) = fun k => fderiv ℝ (fun x => c k * f k x) x v :=
    funext fun k => by rw [fderiv_const_mul ((hf k).differentiable infty_ne x)]; rfl
  rw [h5]
  exact h4

end Sum

/-! ## 2. The sum on `M` -/

section SumM

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **Countable sums of functions which are `C^∞` off the lines**: there are constants `0 < c k ≤ 2^{-k}` for
which the sum is `C^∞` off the lines, with the sum of the derivatives. -/
theorem exists_smooth_sum [SecondCountableTopology M] {f : ℕ → M → ℝ} (hf : ∀ k, IsSmoothOffLines A (f k)) :
    ∃ c : ℕ → ℝ, (∀ k, 0 < c k ∧ c k ≤ (1 / 2) ^ k) ∧
      IsSmoothOffLines A (fun x => ∑' k, c k * f k x) ∧
      ∀ x ∉ A.sing, (∀ k, IsNondecAt A (f k) x) → (∃ k, IsIncAt A (f k) x) →
        IsIncAt A (fun x => ∑' k, c k * f k x) x := by
  by_cases hne : ∃ x, x ∉ A.sing
  swap
  · push Not at hne
    exact ⟨fun k => (1 / 2) ^ k, fun k => ⟨by positivity, le_rfl⟩, fun x hx => absurd (hne x) hx,
      fun x hx => absurd (hne x) hx⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨Γ₀, -⟩ := exists_isIso_adsCover hx₀
  -- a chart and a cut-off at each regular point
  have hloc : ∀ x : M, ∃ (Γ : OpenPartialHomeomorph M (AdSCover 2)) (χ : ℝ × 𝔼 → ℝ) (B : ℕ → ℕ → ℝ),
      x ∉ A.sing → A.IsIso adsCoverStructure Γ ∧ x ∈ Γ.source ∧ (∀ᶠ p in 𝓝 (coords (Γ x)), χ p = 1) ∧
        (∀ k, ContDiff ℝ ∞ fun p => χ p * readIn (f k) Γ p) ∧
        ∀ i k p, ‖iteratedFDeriv ℝ i (fun p => χ p * readIn (f k) Γ p) p‖ ≤ B i k := by
    intro x
    by_cases hx : x ∈ A.sing
    · exact ⟨Γ₀, 0, 0, fun h => absurd hx h⟩
    obtain ⟨Γ, hxΓ, hΓs, hΓ⟩ := exists_isIso_adsCover hx
    have hO : IsOpen {p : ℝ × 𝔼 | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} :=
      Γ.open_target.preimage continuous_mk
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO (coords (Γ x)) (Γ.map_source hxΓ)
    let χ : ContDiffBump (coords (Γ x)) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
    have hts : tsupport χ ⊆ {p : ℝ × 𝔼 | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} := by
      rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (show ρ / 2 < ρ by linarith)).trans hball
    have hsm : ∀ k, ContDiff ℝ ∞ fun p => χ p * readIn (f k) Γ p := fun k => by
      refine contDiff_iff_contDiffAt.2 fun p => ?_
      by_cases hp : p ∈ tsupport χ
      · have h1 := hts hp
        have h2 := hf k _ (hΓs (Γ.map_target h1)) Γ hΓ (Γ.map_target h1)
        rw [Γ.right_inv h1] at h2
        exact χ.contDiffAt.mul h2
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hp] with q hq
        rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    have hcs : ∀ k, HasCompactSupport fun p => χ p * readIn (f k) Γ p := fun k => χ.hasCompactSupport.mul_right
    have hbd : ∀ i k, ∃ b, ∀ p, ‖iteratedFDeriv ℝ i (fun p => χ p * readIn (f k) Γ p) p‖ ≤ b := fun i k =>
      ((hcs k).iteratedFDeriv i).exists_bound_of_continuous
        ((hsm k).continuous_iteratedFDeriv (by exact_mod_cast le_top))
    choose B hB using hbd
    exact ⟨Γ, χ, B, fun _ => ⟨hΓ, hxΓ, χ.eventuallyEq_one, hsm, hB⟩⟩
  choose Γ χ B h using hloc
  -- countably many of them cover the regular part
  set W : M → Set M := fun x => interior ((Γ x).source ∩ {z | ∀ᶠ p in 𝓝 (coords (Γ x z)), χ x p = 1}) with hW
  have hWx : ∀ x ∈ A.singᶜ, W x ∈ 𝓝[A.singᶜ] x := fun x hx => by
    obtain ⟨-, h2, h3, -⟩ := h x hx
    refine mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 (inter_mem ((Γ x).open_source.mem_nhds h2) ?_))
    have hc : ContinuousAt (fun z => coords (Γ x z)) x :=
      (continuous_angle.prodMk continuous_space).continuousAt.comp ((Γ x).continuousAt h2)
    exact hc.eventually h3.eventually_nhds
  obtain ⟨D, hDs, hD, hcov⟩ := countable_cover_nhdsWithin hWx
  haveI : Countable D := hD.to_subtype
  obtain ⟨c, hc1, hc2⟩ := exists_constants fun j : D => B j
  have key : ∀ x ∉ A.sing, ∃ G : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure G ∧ x ∈ G.source ∧
      ContDiffAt ℝ ∞ (readIn (fun x => ∑' k, c k * f k x) G) (coords (G x)) ∧
      ∀ v, HasSum (fun k => c k * fderiv ℝ (readIn (f k) G) (coords (G x)) v)
        (fderiv ℝ (readIn (fun x => ∑' k, c k * f k x) G) (coords (G x)) v) := by
    intro x hx
    obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcov hx)
    obtain ⟨h1, h2, h3, h4, h5⟩ := h z (hDs hz)
    obtain ⟨hxG, hχ⟩ := interior_subset hxz
    obtain ⟨n, hn⟩ := hc2 ⟨z, hz⟩
    obtain ⟨k1, k2⟩ := contDiff_sum h4 h5 (fun k => (hc1 k).1) hn
    have k3 : readIn (fun x => ∑' k, c k * f k x) (Γ z) =ᶠ[𝓝 (coords (Γ z x))]
        fun p => ∑' k, c k * (χ z p * readIn (f k) (Γ z) p) := hχ.mono fun p hp => by
      show ∑' k, c k * readIn (f k) (Γ z) p = _
      simp only [show χ z p = 1 from hp, one_mul]
    have k4 : ∀ k, (fun p => χ z p * readIn (f k) (Γ z) p) =ᶠ[𝓝 (coords (Γ z x))] readIn (f k) (Γ z) :=
      fun k => hχ.mono fun p hp => by simp only [show χ z p = 1 from hp, one_mul]
    refine ⟨Γ z, h1, hxG, k1.contDiffAt.congr_of_eventuallyEq k3, fun v => ?_⟩
    rw [k3.fderiv_eq]
    convert k2 (coords (Γ z x)) v using 3 with k
    rw [(k4 k).fderiv_eq]
  refine ⟨c, hc1, fun x hx => ?_, fun x hx hn ⟨k, hk⟩ => ?_⟩
  · obtain ⟨G, h1, h2, h3, -⟩ := key x hx
    exact isSmoothAt_of_chart h1 h2 h3
  · obtain ⟨G, h1, h2, h3, h4⟩ := key x hx
    refine (of_chart h1 h2 h3).2.2 fun v hv hv0 => ?_
    rw [← (h4 v).tsum_eq]
    exact (h4 v).summable.tsum_pos (fun j => mul_nonneg (hc1 j).1.le (hn j G h1 h2 v hv)) k
      (mul_pos (hc1 k).1 (hk G h1 h2 v hv hv0))

end SumM

/-! ## 3. The levels off the lines -/

section Level

/-- A linear form which is positive on the non-zero future causal vectors vanishes on planes of slope `< 1`. -/
theorem slopeLT_of_eq_zero {D : ℝ × 𝔼 →L[ℝ] ℝ} {y : 𝔼} (hinc : ∀ v, IsFutureCausal y v → v ≠ 0 → 0 < D v)
    {ℓ : 𝔼 →L[ℝ] ℝ} (h : ∀ w, D (ℓ w, w) = 0) : SlopeLT y ℓ := fun w hw => by
  by_contra hn
  have hn' : ‖w‖ ^ 2 ≤ adsRad y ^ 2 * (ℓ w) ^ 2 + inner ℝ y w ^ 2 / adsRad y ^ 2 := not_lt.1 hn
  have hne : ((ℓ w, w) : ℝ × 𝔼) ≠ 0 := fun h => hw (congrArg Prod.snd h)
  rcases le_total 0 (ℓ w) with h0 | h0
  · have h1 : IsFutureCausal y (ℓ w, w) := ⟨h0, by
      show ‖w‖ ^ 2 ≤ adsRad y ^ 2 * (ℓ w) ^ 2 + inner ℝ y w ^ 2 / adsRad y ^ 2
      exact hn'⟩
    exact (hinc _ h1 hne).ne' (h w)
  · have h1 : IsFutureCausal y (-(ℓ w), -w) := ⟨neg_nonneg.2 h0, by
      show ‖-w‖ ^ 2 ≤ adsRad y ^ 2 * (-(ℓ w)) ^ 2 + inner ℝ y (-w) ^ 2 / adsRad y ^ 2
      rw [norm_neg, inner_neg_right, neg_sq, neg_sq]; exact hn'⟩
    have h2 : ((-(ℓ w), -w) : ℝ × 𝔼) = -(ℓ w, w) := rfl
    refine (hinc _ h1 (h2 ▸ neg_ne_zero.2 hne)).ne' ?_
    rw [h2, map_neg, h w, neg_zero]

/-- **The implicit function**: a level of a function which increases on the future causal vectors is, near a
point, the graph of a `C^∞` function of slope `< 1`. -/
theorem exists_implicit {F : ℝ × 𝔼 → ℝ} {p : ℝ × 𝔼} (hF : ContDiffAt ℝ ∞ F p)
    (hinc : ∀ v, IsFutureCausal p.2 v → v ≠ 0 → 0 < fderiv ℝ F p v) :
    ∃ u : 𝔼 → ℝ, u p.2 = p.1 ∧ ContDiffAt ℝ ∞ u p.2 ∧ SlopeLT p.2 (fderiv ℝ u p.2) ∧
      ∀ᶠ q in 𝓝 p, F q = F p ↔ q.1 = u q.2 := by
  set f : 𝔼 × ℝ → ℝ := fun q => F (q.2, q.1) with hf
  have hs : ContDiffAt ℝ ∞ (fun q : 𝔼 × ℝ => (q.2, q.1)) (p.2, p.1) := contDiffAt_snd.prodMk contDiffAt_fst
  have hfc : ContDiffAt ℝ ∞ f (p.2, p.1) := ContDiffAt.comp (g := F) _ hF hs
  have hsw : HasFDerivAt (fun q : 𝔼 × ℝ => (q.2, q.1))
      ((ContinuousLinearMap.snd ℝ 𝔼 ℝ).prod (ContinuousLinearMap.fst ℝ 𝔼 ℝ)) (p.2, p.1) :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  have hFd : HasFDerivAt F (fderiv ℝ F p) p := (hF.differentiableAt infty_ne).hasFDerivAt
  have hfd : fderiv ℝ f (p.2, p.1) = (fderiv ℝ F p).comp
      ((ContinuousLinearMap.snd ℝ 𝔼 ℝ).prod (ContinuousLinearMap.fst ℝ 𝔼 ℝ)) :=
    (HasFDerivAt.comp (g := F) (p.2, p.1) hFd hsw).fderiv
  have ha : 0 < fderiv ℝ F p (1, 0) := hinc _ ⟨zero_le_one, by simp; positivity⟩ (by simp)
  have hinv : (fderiv ℝ f (p.2, p.1) ∘L .inr ℝ 𝔼 ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ ha.ne'), ?_⟩
    ext
    simp [hfd]
  obtain ⟨u, h1, h2, h3, h4⟩ : ∃ u : 𝔼 → ℝ, u p.2 = p.1 ∧ ContDiffAt ℝ ∞ u p.2 ∧
      (∀ᶠ q in 𝓝 (p.2, p.1), F (q.2, q.1) = F p ↔ u q.1 = q.2) ∧ ∀ᶠ y in 𝓝 p.2, F (u y, y) = F p :=
    ⟨hfc.implicitFunction infty_ne hinv, hfc.implicitFunction_apply_self infty_ne hinv,
      hfc.contDiffAt_implicitFunction infty_ne hinv, hfc.eventually_apply_eq_iff_implicitFunction infty_ne hinv,
      hfc.eventually_apply_implicitFunction infty_ne hinv⟩
  refine ⟨u, h1, h2, slopeLT_of_eq_zero hinc fun w => ?_, ?_⟩
  · have hud := (h2.differentiableAt infty_ne).hasFDerivAt
    have k1 : HasFDerivAt (fun y => F (u y, y)) ((fderiv ℝ F p).comp
        ((fderiv ℝ u p.2).prod (ContinuousLinearMap.id ℝ 𝔼))) p.2 :=
      HasFDerivAt.comp (g := F) p.2 (by simpa only [h1] using hFd) (hud.prodMk (hasFDerivAt_id p.2))
    have k2 : HasFDerivAt (fun y => F (u y, y)) (0 : 𝔼 →L[ℝ] ℝ) p.2 :=
      (hasFDerivAt_const (F p) p.2).congr_of_eventuallyEq h4
    exact congrArg (fun K : 𝔼 →L[ℝ] ℝ => K w) (k1.unique k2)
  · have k : Tendsto (fun q : ℝ × 𝔼 => (q.2, q.1)) (𝓝 p) (𝓝 (p.2, p.1)) :=
      (continuous_snd.prodMk continuous_fst).tendsto p
    filter_upwards [k.eventually h3] with q hq
    exact hq.trans eq_comm

/-- The same on a neighbourhood. -/
theorem exists_implicit_nhds {F : ℝ × 𝔼 → ℝ} {p : ℝ × 𝔼} {O : Set (ℝ × 𝔼)} (hO : IsOpen O) (hp : p ∈ O)
    (h : ∀ q ∈ O, ContDiffAt ℝ ∞ F q ∧ ∀ v, IsFutureCausal q.2 v → v ≠ 0 → 0 < fderiv ℝ F q v) :
    ∃ (u : 𝔼 → ℝ) (N : Set 𝔼), IsOpen N ∧ (∀ y ∈ N, ContDiffAt ℝ ∞ u y ∧ SlopeLT y (fderiv ℝ u y)) ∧
      ∀ᶠ q in 𝓝 p, q.2 ∈ N ∧ (F q = F p ↔ q.1 = u q.2) := by
  obtain ⟨u, h1, h2, -, h4⟩ := exists_implicit (h p hp).1 (h p hp).2
  have hgr : ContinuousAt (fun y => (u y, y)) p.2 := h2.continuousAt.prodMk continuousAt_id
  have hgr' : Tendsto (fun y => (u y, y)) (𝓝 p.2) (𝓝 p) := by
    have := hgr.tendsto; rwa [h1] at this
  have hev : ∀ᶠ y in 𝓝 p.2, ContDiffAt ℝ 1 u y ∧ (u y, y) ∈ O ∧
      ∀ᶠ q in 𝓝 (u y, y), F q = F p ↔ q.1 = u q.2 :=
    ((h2.of_le (by exact_mod_cast le_top)).eventually (by simp)).and
      ((hgr'.eventually (hO.mem_nhds hp)).and (hgr'.eventually h4.eventually_nhds))
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨u, N, hNo, fun y hy => ?_, (continuous_snd.continuousAt.eventually (hNo.mem_nhds hpN)).and h4⟩
  obtain ⟨k1, k2, k3⟩ := hN hy
  obtain ⟨u', m1, m2, m3, m4⟩ := exists_implicit (h _ k2).1 (h _ k2).2
  have hy0 : F (u y, y) = F p := k3.self_of_nhds.2 rfl
  have hyc : Tendsto (fun y' => (u y', y')) (𝓝 y) (𝓝 (u y, y)) := k1.continuousAt.prodMk continuousAt_id
  have heq : u =ᶠ[𝓝 y] u' := by
    filter_upwards [hyc.eventually k3, hyc.eventually m4] with y' q1 q2
    exact q2.1 ((q1.2 rfl).trans hy0.symm)
  exact ⟨m2.congr_of_eventuallyEq heq, by rw [heq.fderiv_eq]; exact m3⟩

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **The levels off the lines** are `C^∞` space-like surfaces. -/
theorem isSpacelikeSmooth_level {T : M → ℝ} (hT : IsSmoothOffLines A T) (hinc : ∀ x ∉ A.sing, IsIncAt A T x)
    (a : ℝ) : IsSpacelikeSmooth A (T ⁻¹' {a} ∩ A.singᶜ) := by
  refine (isSpacelikeSmooth_iff_graph inter_subset_right).2 fun x hx => ?_
  obtain ⟨Γ, hxΓ, hΓs, hΓ⟩ := exists_isIso_adsCover hx.2
  have hO : IsOpen {p : ℝ × 𝔼 | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} := Γ.open_target.preimage continuous_mk
  obtain ⟨u, N, hN, hu, hev⟩ := exists_implicit_nhds (F := readIn T Γ) (p := coords (Γ x)) hO
    (Γ.map_source hxΓ) fun q hq => by
      have h1 := Γ.map_target hq
      have h2 := hT _ (hΓs h1) Γ hΓ h1
      have h3 := hinc _ (hΓs h1) Γ hΓ h1
      rw [Γ.right_inv hq] at h2 h3
      exact ⟨h2, h3⟩
  refine ⟨Γ, u, N, hΓ, hxΓ, hN, hu, ?_⟩
  have hc : ContinuousAt (fun z => coords (Γ z)) x :=
    (continuous_angle.prodMk continuous_space).continuousAt.comp (Γ.continuousAt hxΓ)
  filter_upwards [hc.eventually hev, Γ.open_source.mem_nhds hxΓ] with z hz hzΓ
  rw [readIn_coords hzΓ, readIn_coords hxΓ, show T x = a from hx.1] at hz
  exact ⟨hz.1, fun h => hz.2.1 h.1, fun h => ⟨hz.2.2 h, hΓs hzΓ⟩⟩

/-- **A Cauchy surface, `C¹` off the lines, is of record**: at the points of the lines nothing is left to prove,
the surface being a strict graph in the static charts. -/
theorem isCauchySurfaceFor_of_isSpacelikeC1 [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    {S : Set M} (hS : IsTopCauchySurfaceFor A C S) (h : A.IsSpacelikeC1 (S ∩ A.singᶜ)) :
    A.IsCauchySurfaceFor C S := by
  have hC := hS.1
  obtain ⟨-, hs, hgr, hcl, -⟩ := sides_and_graph hA hC hS.2.2.2.2.1 hS.2.2.2.2.2
  have key : ∀ (X : Type) [MetricSpace X] [Causal.GeodesicSpace X] (e : OpenPartialHomeomorph M (ℝ × X))
      (a : X) (ν : X → ℝ) (w₀ : 𝔼), IsStaticChart A e a ν w₀ → ∀ z ∈ e.source, z ∈ S → ClausesAt A S z := by
    intro X _ _ e a ν w₀ hchart z hz hzS
    obtain ⟨f, ρ, hρ, hb, hf, hst⟩ := hgr X e a ν w₀ hchart z hz hzS
    have h1 : (e z).1 = f (e z).2 := (hf _ (mem_ball_self hρ)).1 (by rwa [e.left_inv hz])
    have h2 : (f (e z).2, (e z).2) = e z := Prod.ext h1.symm rfl
    have h3 := clausesAt_of_strict hchart hC hb hst hf (y := (e z).2) (by rw [h2]; exact mem_ball_self hρ)
      fun _ => ⟨univ, isOpen_univ, trivial, _, h, inter_subset_left, inter_subset_left⟩
    rwa [h2, e.left_inv hz] at h3
  refine isCauchySurfaceFor_of_isSided hC (isSpacelikeSurface_of_clausesAt hcl fun z hz => ?_) hs hS.2.2.2.2.2
  by_cases hx : z ∈ A.sing
  · obtain ⟨α, _, e, hxe, -, hchart, -⟩ := exists_isStaticChart_singular hA hx
    exact key _ e _ _ _ hchart z hxe hz
  · obtain ⟨e, ν, w₀, hxe, hchart, -⟩ := exists_isStaticChart_regular hx
    exact key _ e _ ν w₀ hchart z hxe hz

end Level

/-! ## 4. The time function -/

section Time

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **A step increases strictly from every point of its strict set**, also towards the points off this set. -/
theorem timeStep_lt [T2Space M] {S₀ S U : Set M} {τ : M → ℝ} (h : IsTimeStep A C S₀ S U τ)
    (hC : C.toPrecausality = A.precausality) {x y : M} (hx : x ∈ U) (hxy : C.le ⊤ x y) (hne : x ≠ y) :
    τ x < τ y := by
  obtain ⟨c, hc, h0, h1⟩ := (causallyArcConnected hC ⊤ le_rfl x y).1.1 hxy
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsU, hsx⟩ := (isPreconnected_Icc.image c hcc) U {x}ᶜ h.isOpen isOpen_compl_singleton
    (fun w _ => (em (w = x)).elim (fun e => Or.inl (e ▸ hx)) Or.inr) ⟨x, ⟨0, hz, h0⟩, hx⟩ ⟨y, ⟨1, ho, h1⟩, hne.symm⟩
  have k1 : C.le ⊤ x (c s) := h0 ▸ hc.le_of_le le_rfl hs.1 hs.2
  have k2 : C.le ⊤ (c s) y := h1 ▸ hc.le_of_le hs.1 hs.2 le_rfl
  exact (h.strict x hx _ hsU k1 (Ne.symm hsx)).trans_le (h.mono _ _ k2)

/-- `GX.TimeStep.IsSmoothAt.comp` for a function `ψ` which is `C^∞` at the point `T x` only. -/
theorem comp_at {T : M → ℝ} {x : M} {ψ : ℝ → ℝ} (hψ : ContDiffAt ℝ ∞ ψ (T x)) (h : IsSmoothAt A T x) :
    IsSmoothAt A (fun y => ψ (T y)) x ∧
      (0 < deriv ψ (T x) → IsIncAt A T x → IsIncAt A (fun y => ψ (T y)) x) := by
  refine ⟨fun Γ hΓ hx => ?_, fun h0 hT Γ hΓ hx v hv hv0 => ?_⟩
  · rw [← readIn_coords (T := T) hx] at hψ
    exact ContDiffAt.comp (g := ψ) _ hψ (h Γ hΓ hx)
  · have h1 : HasDerivAt ψ (deriv ψ (T x)) (readIn T Γ (coords (Γ x))) := by
      rw [readIn_coords hx]; exact (hψ.differentiableAt infty_ne).hasDerivAt
    have h2 := h1.comp_hasFDerivAt (coords (Γ x)) ((h Γ hΓ hx).differentiableAt infty_ne).hasFDerivAt
    rw [show readIn (fun y => ψ (T y)) Γ = ψ ∘ readIn T Γ from rfl, h2.fderiv]
    exact mul_pos h0 (hT Γ hΓ hx v hv hv0)

/-- **From a time function with Cauchy levels, one which is `C^∞` off the lines**, with values in `]0, s[`; every
level between is met exactly once by every inextensible causal curve. -/
theorem exists_bounded [T2Space M] [SecondCountableTopology M] [Nonempty M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T₀ : M → ℝ} (hTc : Continuous T₀)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T₀ x < T₀ y) (hlev : ∀ a, C.IsCauchySurface (T₀ ⁻¹' {a})) :
    ∃ (s : ℝ) (T : M → ℝ), Continuous T ∧ (∀ x, T x ∈ Ioo 0 s) ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      IsSmoothOffLines A T ∧ (∀ x ∉ A.sing, IsIncAt A T x) ∧
      ∀ t ∈ Ioo 0 s, C.IsCauchySurface (T ⁻¹' {t}) := by
  obtain ⟨D, η, U, τ, hD, hDU, hτ⟩ := exists_countable_timeSteps hA hC hTc hT hlev
  have hDn : D.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨z, hz, -⟩ := mem_iUnion₂.1 (hDU ▸ mem_univ x : x ∈ ⋃ z ∈ D, U z)
    exact ⟨z, hz⟩
  obtain ⟨e, rfl⟩ := hD.exists_eq_range hDn
  have hcov : ∀ x, ∃ k, x ∈ U (e k) := fun x => by
    obtain ⟨_, ⟨k, rfl⟩, hz⟩ := mem_iUnion₂.1 (hDU ▸ mem_univ x : x ∈ ⋃ z ∈ range e, U z)
    exact ⟨k, hz⟩
  have hσ := fun k => (hτ (e k)).2
  obtain ⟨c, hc, hsm, hinc⟩ := exists_smooth_sum fun k => (hσ k).smooth
  have hcs : Summable c := summable_geometric_two.of_nonneg_of_le (fun k => (hc k).1.le) fun k => (hc k).2
  have hle : ∀ k x, 0 ≤ c k * τ (e k) x ∧ c k * τ (e k) x ≤ c k := fun k x => by
    have h1 := (hσ k).mem_Icc x
    exact ⟨mul_nonneg (hc k).1.le h1.1, mul_le_of_le_one_right (hc k).1.le h1.2⟩
  have hsx : ∀ x, Summable fun k => c k * τ (e k) x := fun x =>
    hcs.of_nonneg_of_le (fun k => (hle k x).1) fun k => (hle k x).2
  set T : M → ℝ := fun x => ∑' k, c k * τ (e k) x with hTdef
  set s : ℝ := ∑' k, c k with hs
  have hstrict : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y := fun x y hxy hne => by
    obtain ⟨k, hk⟩ := hcov x
    exact Summable.tsum_lt_tsum (fun j => mul_le_mul_of_nonneg_left ((hσ j).mono x y hxy) (hc j).1.le)
      (mul_lt_mul_of_pos_left (timeStep_lt (hσ k) hC hk hxy hne) (hc k).1) (hsx x) (hsx y)
  have hTc' : Continuous T := continuous_tsum (fun k => continuous_const.mul (hσ k).continuous) hcs fun k x => by
    rw [Real.norm_of_nonneg (hle k x).1]; exact (hle k x).2
  have hl := isTopCauchySurfaceFor_level hA hC hT hlev
  have hzero : ∀ k x, T₀ x < T₀ (e k) - η (e k) → τ (e k) x = 0 := fun k x hx => by
    obtain ⟨w, hw, hxw⟩ : x ∈ C.Iminus ⊤ (T₀ ⁻¹' {T₀ (e k) - η (e k)}) := by rw [(hl _).2.2]; exact hx
    exact (hσ k).zero x ⟨w, hw, C.le_of_lt hxw⟩
  have hone : ∀ k x, T₀ (e k) + η (e k) < T₀ x → τ (e k) x = 1 := fun k x hx => by
    obtain ⟨w, hw, hxw⟩ : x ∈ C.Iplus ⊤ (T₀ ⁻¹' {T₀ (e k) + η (e k)}) := by rw [(hl _).2.1]; exact hx
    exact (hσ k).one x ⟨w, hw, C.le_of_lt hxw⟩
  -- far in the past `T` is small, far in the future it is near `s`
  have hends : ∀ t ∈ Ioo 0 s, ∃ a b, (∀ x, T₀ x < a → T x < t) ∧ ∀ x, b < T₀ x → t < T x := by
    rintro t ⟨ht0, hts⟩
    obtain ⟨n, hn⟩ := ((hcs.hasSum.tendsto_sum_nat).eventually
      (lt_mem_nhds (show max t (s - t) < s from max_lt hts (by linarith)))).exists
    obtain ⟨a, ha⟩ := ((Finset.range n).image fun k => T₀ (e k) - η (e k)).bddBelow
    obtain ⟨b, hb⟩ := ((Finset.range n).image fun k => T₀ (e k) + η (e k)).bddAbove
    refine ⟨a, b, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : ∑ k ∈ Finset.range n, c k ≤ ∑' k, (c k - c k * τ (e k) x) := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
          ((hcs.sub (hsx x)).sum_le_tsum (Finset.range n) fun k _ => sub_nonneg.2 (hle k x).2)
        rw [hzero k x (hx.trans_le (ha (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk)))), mul_zero, sub_zero]
      rw [hcs.tsum_sub (hsx x)] at h1
      have h2 := (le_max_right t (s - t)).trans_lt hn
      show ∑' k, c k * τ (e k) x < t
      linarith
    · have h1 : ∑ k ∈ Finset.range n, c k ≤ ∑' k, c k * τ (e k) x := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_))
          ((hsx x).sum_le_tsum (Finset.range n) fun k _ => (hle k x).1)
        rw [hone k x ((hb (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))).trans_lt hx), mul_one]
      exact ((le_max_left t (s - t)).trans_lt hn).trans_le h1
  refine ⟨s, T, hTc', fun x => ⟨?_, ?_⟩, hstrict, hsm, fun x hx => hinc x hx (fun k => (hσ k).nondec x hx) ?_, ?_⟩
  · obtain ⟨X, _, _, _, g, hxg, hg⟩ := (isLocStatic_particle hA hC).dual x
    obtain ⟨w, h1, h2⟩ := (tendsto_vertical hg hxg).2.exists
    exact (tsum_nonneg fun k => (hle k _).1).trans_lt (hstrict _ x (C.le_of_lt h1) h2)
  · obtain ⟨X, _, _, _, g, hxg, hg⟩ := isLocStatic_particle hA hC x
    obtain ⟨w, h1, h2⟩ := (tendsto_vertical hg hxg).2.exists
    exact (hstrict x _ (C.le_of_lt h1) h2.symm).trans_le ((hsx _).tsum_le_tsum (fun k => (hle k _).2) hcs)
  · obtain ⟨k, hk⟩ := hcov x
    exact ⟨k, (hσ k).inc x hk hx⟩
  · intro t ht I γ hγ
    obtain ⟨a, b, ha, hb⟩ := hends t ht
    obtain ⟨_, ⟨⟨s₁, hs₁, rfl⟩, h1⟩, -⟩ := hlev (a - 1) I γ hγ
    obtain ⟨_, ⟨⟨s₂, hs₂, rfl⟩, h2⟩, -⟩ := hlev (b + 1) I γ hγ
    have h1' := ha (γ s₁) (by rw [show T₀ (γ s₁) = a - 1 from h1]; linarith)
    have h2' := hb (γ s₂) (by rw [show T₀ (γ s₂) = b + 1 from h2]; linarith)
    have hsub : uIcc s₁ s₂ ⊆ I := hγ.1.ordConnected.uIcc_subset hs₁ hs₂
    have hcont : ContinuousOn (fun r => T (γ r)) (uIcc s₁ s₂) := hTc'.comp_continuousOn
      (Causal.CurveOn.continuousOn C.isRelFamily_le
        (hγ.1.curve _ (hsub ⟨le_rfl, min_le_max⟩) _ (hsub ⟨min_le_max, le_rfl⟩)))
    obtain ⟨r, hr, hrt⟩ := intermediate_value_uIcc hcont
      (show t ∈ uIcc (T (γ s₁)) (T (γ s₂)) from Icc_subset_uIcc ⟨h1'.le, h2'.le⟩)
    refine ⟨γ r, ⟨⟨r, hsub hr, rfl⟩, hrt⟩, ?_⟩
    rintro _ ⟨⟨r', hr', rfl⟩, hrt'⟩
    have e : T (γ r) = T (γ r') := hrt.trans (show T (γ r') = t from hrt').symm
    by_contra hne
    rcases le_total r r' with h | h
    · exact (hstrict _ _ (hγ.1.le_of_le (hsub hr) hr' h) (Ne.symm hne)).ne e
    · exact (hstrict _ _ (hγ.1.le_of_le hr' (hsub hr) h) hne).ne e.symm

/-- The change of parameter `]0, s[ → ℝ`, `u ↦ log(u/(s − u))`. -/
def chg (s u : ℝ) : ℝ := Real.log u - Real.log (s - u)

theorem chg_spec {s u : ℝ} (hu : u ∈ Ioo 0 s) : ContDiffAt ℝ ∞ (chg s) u ∧ 0 < deriv (chg s) u := by
  have h1 := hu.1
  have h2 := sub_pos.2 hu.2
  refine ⟨(contDiffAt_id.log h1.ne').sub ((contDiffAt_const.sub contDiffAt_id).log h2.ne'), ?_⟩
  have h3 : HasDerivAt (chg s) (u⁻¹ - (-1) / (s - u)) u :=
    (Real.hasDerivAt_log h1.ne').sub (((hasDerivAt_id u).const_sub s).log h2.ne')
  rw [h3.deriv]
  have := div_pos one_pos h2
  rw [neg_div]; have := inv_pos.2 h1; linarith

theorem chg_strictMonoOn (s : ℝ) : StrictMonoOn (chg s) (Ioo 0 s) :=
  strictMonoOn_of_deriv_pos (convex_Ioo 0 s) (fun _ hu => (chg_spec hu).1.continuousAt.continuousWithinAt)
    fun u hu => by rw [interior_Ioo] at hu; exact (chg_spec hu).2

theorem exists_chg {s : ℝ} (hs : 0 < s) (t : ℝ) : ∃ u ∈ Ioo 0 s, chg s u = t := by
  have h0 := Real.exp_pos t
  refine ⟨s * Real.exp t / (1 + Real.exp t), ⟨by positivity, ?_⟩, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · have h1 : s - s * Real.exp t / (1 + Real.exp t) = s / (1 + Real.exp t) := by field_simp; ring
    rw [chg, h1, ← Real.log_div (by positivity) (by positivity)]
    have h2 : s * Real.exp t / (1 + Real.exp t) / (s / (1 + Real.exp t)) = Real.exp t := by field_simp
    rw [h2, Real.log_exp]

/-- Near `T x`, from above, a function that increases strictly along the causal curves takes every value on every
neighbourhood of `x`. -/
theorem image_mem_nhdsGE (hl : IsLocStatic C) {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {x : M} {V : Set M} (hV : V ∈ 𝓝 x) : T '' V ∈ 𝓝[≥] T x := by
  obtain ⟨X, _, _, _, e, hx, he⟩ := hl x
  obtain ⟨h1, h2⟩ := tendsto_vertical he hx
  set f : ℝ → M := fun s => e.symm ((e x).1 + s, (e x).2) with hf
  have hv : Continuous fun s : ℝ => ((e x).1 + s, (e x).2) := by fun_prop
  have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ((e x).1 + s, (e x).2) ∈ e.target :=
    ((hv.tendsto 0).eventually (by simpa using e.open_target.mem_nhds (e.map_source hx))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((h1.eventually hV).and (h2.and h3))
  have hδ0 : 0 < δ := hδ
  have ha : δ / 2 ∈ Ioo 0 δ := ⟨by linarith, by linarith⟩
  have hlt := hT x _ (C.le_of_lt (hsub ha).2.1.1) (hsub ha).2.1.2.symm
  refine mem_of_superset (Ico_mem_nhdsGE hlt) fun t ht => ?_
  rcases ht.1.eq_or_lt with rfl | h0
  · exact ⟨x, mem_of_mem_nhds hV, rfl⟩
  obtain ⟨s, hs1, hs2⟩ := (((hTc.tendsto x).comp h1).eventually (gt_mem_nhds h0)).and
    (Ioo_mem_nhdsGT ha.1) |>.exists
  have hI : Icc s (δ / 2) ⊆ Ioo 0 δ := fun r hr => ⟨hs2.1.trans_le hr.1, hr.2.trans_lt ha.2⟩
  have hc : ContinuousOn (fun r => T (f r)) (Icc s (δ / 2)) := hTc.comp_continuousOn
    (e.continuousOn_symm.comp hv.continuousOn fun r hr => (hsub (hI hr)).2.2)
  obtain ⟨r, hr, hrt⟩ := intermediate_value_Icc hs2.2.le hc ⟨(show T (f s) < t from hs1).le, ht.2.le⟩
  exact ⟨f r, (hsub (hI hr)).1, hrt⟩

/-- **A time function of record** (DEC-259 (c)): continuous and strictly increasing along the causal curves is enough;
it is then an open map. It is Cauchy if its levels are Cauchy surfaces. -/
theorem isCauchyTimeFunction_of_strict [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t})) :
    C.IsCauchyTimeFunction T := by
  have hl := isLocStatic_particle hA hC
  have hle : ∀ x y, C.le ⊤ x y → T x ≤ T y := fun x y h => by
    by_cases hne : x = y
    · rw [hne]
    · exact (hT x y h hne).le
  refine ⟨?_, fun γ hγ => ?_⟩
  · rw [Causal.Causality.isTimeFunction_iff_order (causallyArcConnected hC), Causal.Causality.isTimeFunctionOrder_iff]
    refine ⟨hTc, isOpenMap_iff_nhds_le.2 fun x V' hV' => ?_, hle, fun x y hxy => ?_⟩
    · obtain ⟨V, hV, hVV⟩ : ∃ V ∈ 𝓝 x, T '' V ⊆ V' := ⟨T ⁻¹' V', hV', image_preimage_subset _ _⟩
      have h1 := image_mem_nhdsGE hl hTc hT hV
      have h2 := image_mem_nhdsGE hl.dual (T := fun x => -T x) hTc.neg
        (fun x y h hne => neg_lt_neg (hT y x h (Ne.symm hne))) hV
      have h3 : T '' V ∈ 𝓝[≤] T x := by
        filter_upwards [tendsto_neg_nhdsLE.eventually h2] with t ⟨y, hy, hyt⟩
        exact ⟨y, hy, neg_injective hyt⟩
      rw [← nhdsLE_sup_nhdsGE]
      exact mem_of_superset (show T '' V ∈ 𝓝[≤] T x ⊔ 𝓝[≥] T x from ⟨h3, h1⟩) hVV
    · have h := (isTopCauchySurfaceFor_level hA hC hT hlev (T x)).2.1
      have h1 : y ∈ C.Iplus ⊤ (T ⁻¹' {T x}) := ⟨x, rfl, hxy⟩
      rw [h] at h1
      exact h1
  · have hm : Monotone (T ∘ γ) := fun a b hab => hle _ _ (hγ.1.le_of_le trivial trivial hab)
    have hs : ∀ t, ∃ a, T (γ a) = t := fun t => by
      obtain ⟨_, ⟨⟨a, -, rfl⟩, h⟩, -⟩ := hlev t univ γ hγ
      exact ⟨a, h⟩
    exact ⟨hm.tendsto_atBot_atBot fun b => (hs b).imp fun _ h => h.le,
      hm.tendsto_atTop_atTop fun b => (hs b).imp fun _ h => h.ge⟩

/-- **The time function, from a Cauchy surface, smooth or not.** `A` a Hausdorff, second countable particle structure
at κ = −1, `C` its Causality of record, with a Cauchy surface, smooth or not. There is a Cauchy time function
`T : M → ℝ`, continuous, strictly increasing along the causal curves, `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0`
future causal, onto `ℝ` if `M` is not empty, and for **every** `t ∈ ℝ` the level `T⁻¹(t)` is a Cauchy surface of
record, `C^∞` off the lines. -/
theorem exists_smoothTimeFunction [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : ∃ S, IsTopCauchySurfaceFor A C S) :
    ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      IsSmoothOffLines A T ∧ (∀ x ∉ A.sing, IsIncAt A T x) ∧ (Nonempty M → Function.Surjective T) ∧
      ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) := by
  obtain ⟨S, hS⟩ := hG
  have hC := hS.1
  suffices h : ∃ T : M → ℝ, Continuous T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧ IsSmoothOffLines A T ∧
      (∀ x ∉ A.sing, IsIncAt A T x) ∧ ∀ t : ℝ, C.IsCauchySurface (T ⁻¹' {t}) by
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := h
    have hsm := isSpacelikeSmooth_level h3 h4
    refine ⟨T, isCauchyTimeFunction_of_strict hA hC h1 h2 h5, h2, h3, h4, fun ⟨x⟩ t => ?_, fun t =>
      ⟨isCauchySurfaceFor_of_isSpacelikeC1 hA
      (isTopCauchySurfaceFor_level hA hC h2 h5 t).1 (hsm t).isSpacelikeC1, hsm t⟩⟩
    obtain ⟨J, γ, hγ, -⟩ := Causal.Causality.exists_inextensible_of_timeFunction (C := C) (W := ⊤) h1 h2
      (Causal.Causality.CausalCurveOn.causalCurveIn_Icc
        (Causal.Causality.causalCurveOn_const (a := 0) (b := 0) (show x ∈ (⊤ : Opens M) from trivial)) le_rfl)
    obtain ⟨y, hy, -⟩ := h5 t J γ hγ
    exact ⟨y, hy.2⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, continuous_const, fun x => (hM.false x).elim, fun x => (hM.false x).elim,
      fun x => (hM.false x).elim, fun t I γ _ => (hM.false (γ 0)).elim⟩
  obtain ⟨T₀, h1, h2, h3⟩ := hA.exists_cauchyTimeFunction hC
    (hA.globallyHyperbolic_of_isCauchySurface hC hS.2.2.2.2.1 hS.2.2.2.2.2).1
  obtain ⟨s, T, k1, k2, k3, k4, k5, k6⟩ := exists_bounded hA hC h1.1.continuous h2 h3
  have hs : 0 < s := (k2 hM.some).1.trans (k2 hM.some).2
  refine ⟨fun x => chg s (T x), continuous_iff_continuousAt.2 fun x =>
      ContinuousAt.comp (g := chg s) (chg_spec (k2 x)).1.continuousAt k1.continuousAt,
    fun x y hxy hne => chg_strictMonoOn s (k2 x) (k2 y) (k3 x y hxy hne),
    fun x hx => (comp_at (chg_spec (k2 x)).1 (k4 x hx)).1,
    fun x hx => (comp_at (chg_spec (k2 x)).1 (k4 x hx)).2 (chg_spec (k2 x)).2 (k5 x hx), fun t => ?_⟩
  obtain ⟨u, hu, rfl⟩ := exists_chg hs t
  convert k6 u hu using 1
  ext x
  exact ⟨fun h => (chg_strictMonoOn s).injOn (k2 x) hu h, fun h => congrArg (chg s) h⟩

/-- **« Strictly increasing along any future oriented causal curve »** (l.2375–2376), for a causal curve `γ` over
an interval `I`: `T(γ r) < T(γ r')` for `r < r'` as soon as `γ` is not constant on `[r, r']`; its two ends need not
be supposed different. -/
theorem lt_along_curve {T : M → ℝ} (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {I : Set ℝ} {γ : ℝ → M}
    (hγ : C.CausalCurveIn ⊤ I γ) {r r' : ℝ} (hr : r ∈ I) (hr' : r' ∈ I) (hne : ∃ s ∈ Icc r r', γ s ≠ γ r) :
    T (γ r) < T (γ r') := by
  obtain ⟨s, hs, hsr⟩ := hne
  have hsI : s ∈ I := hγ.ordConnected.out hr hr' hs
  have h1 := hT _ _ (hγ.le_of_le hr hsI hs.1) (Ne.symm hsr)
  by_cases h : γ s = γ r'
  · rwa [h] at h1
  · exact h1.trans (hT _ _ (hγ.le_of_le hsI hr' hs.2) h)

/-- On an injective causal curve `T` is strictly monotone in the usual sense. -/
theorem strictMonoOn_along_curve {T : M → ℝ} (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {I : Set ℝ} {γ : ℝ → M}
    (hγ : C.CausalCurveIn ⊤ I γ) (hi : InjOn γ I) : StrictMonoOn (T ∘ γ) I := fun _ hr _ hr' h =>
  hT _ _ (hγ.le_of_le hr hr' h.le) fun e => h.ne (hi hr hr' e)

/-- The row `bbsprop:ghtime` (l.2476–2484), from « globally hyperbolic » of record (l.2465). `T` is a Cauchy time
function; it increases strictly from `x` to `y` if `x ≤ y`, `x ≠ y`, and along every causal curve of `C` over an
interval, between two parameters where the curve is not constant; for **every** `t ∈ ℝ` the level `T⁻¹(t)` is a
Cauchy surface of record, `C^∞` off the lines. More than printed: `T` is `C^∞` off the lines with `dT(v) > 0` for
`v ≠ 0` future causal, and onto `ℝ` if `M` is not empty. -/
theorem bbsprop_ghtime [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : A.IsGloballyHyperbolicFor C) :
    ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      (∀ (I : Set ℝ) (γ : ℝ → M), C.CausalCurveIn ⊤ I γ → ∀ r ∈ I, ∀ r' ∈ I, (∃ s ∈ Icc r r', γ s ≠ γ r) →
        T (γ r) < T (γ r')) ∧
      IsSmoothOffLines A T ∧ (∀ x ∉ A.sing, IsIncAt A T x) ∧ (Nonempty M → Function.Surjective T) ∧
      ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) := by
  obtain ⟨S, hS⟩ := hG
  obtain ⟨T, h1, h2, h3⟩ := exists_smoothTimeFunction hA ⟨S, isTopCauchySurfaceFor_of_record hS⟩
  exact ⟨T, h1, h2, fun _ _ hγ _ hr _ hr' hne => lt_along_curve h2 hγ hr hr' hne, h3⟩

/-- **The same in the printed words, with no Causality**: the causal curves are those of record of `A`
(`GX.InextensibleCurves.IsCausalCurveOver`), « inextendible » is maximal among them. If `M` has a space-like surface
(l.2368–2369), acausal, which meets every inextensible causal curve (l.2451, l.2465), there is a continuous
`T : M → ℝ`, strictly increasing along every causal curve (l.2375–2376), every level of which is a space-like surface,
`C^∞` off the lines, acausal, which meets every inextensible causal curve. -/
theorem ghtime_of_curves [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : ∃ S, IsCauchySurfaceOfCurves A S) :
    ∃ T : M → ℝ, Continuous T ∧
      (∀ (I : Set ℝ) (γ : ℝ → M), IsCausalCurveOver A I γ → ∀ r ∈ I, ∀ r' ∈ I, (∃ s ∈ Icc r r', γ s ≠ γ r) →
        T (γ r) < T (γ r')) ∧
      ∀ t : ℝ, IsSmoothSpacelikeSurface A (T ⁻¹' {t}) ∧ A.IsAcausal (T ⁻¹' {t}) ∧
        ∀ (I : Set ℝ) (γ : ℝ → M), IsMaximalCausalCurve A I γ → (γ '' I ∩ T ⁻¹' {t}).Nonempty := by
  have hC := A.adsParticleCausality_toPrecausality hA
  have hκ : (-1 : ℝ) ≤ 0 := by norm_num
  obtain ⟨T, h1, -, h3, -, -, -, h7⟩ := bbsprop_ghtime hA
    (((isGloballyHyperbolic_iff_curves hA).2 hG).isGloballyHyperbolicFor hC)
  refine ⟨T, h1.1.continuous, fun I γ hγ => h3 I γ ((causalCurveIn_iff hκ hC).2 hγ), fun t => ?_⟩
  obtain ⟨k1, k2, k3⟩ := (isSmoothCauchySurfaceFor_iff_printed hA hC).1 (h7 t)
  exact ⟨k1, k2, fun I γ hγ => k3 I γ ((inextensible_iff hκ hC).2 hγ)⟩

end Time

/-! ## 5. Instances -/

section Instance

/-- In `ℝ × X`, `X` not compact, no Cauchy surface is compact: each one meets all the vertical lines. -/
theorem noncompact_of_isCauchySurface {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [NoncompactSpace X]
    {S : Set (ℝ × X)} (hS : (Causal.staticCausality X).IsCauchySurface S) : ¬ IsCompact S := fun hK => by
  refine noncompact_univ X ((hK.image continuous_snd).of_isClosed_subset isClosed_univ fun y _ => ?_)
  have hv : (Causal.staticCausality X).CausalCurveIn ⊤ univ fun τ => (τ, y) := by
    refine ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ => ?_⟩
    rcases le_or_gt a b with hab | hab
    · exact Causal.staticCausality.causalCurveOn_graph (W := ⊤) (γ := fun _ => y)
        ⟨fun τ _ τ' _ => by simp, fun _ _ => trivial⟩
    · exact Causal.CurveOn.of_lt hab
  have hi := Causal.Causality.inextensible_of_unbounded (f := Prod.fst)
    (fun x y h => by
      have := Causal.staticCausality.le_top_iff.1 h
      linarith [dist_nonneg (x := x.2) (y := y.2)]) hv (fun b => ⟨b + 1, by simp⟩) (fun b => ⟨b - 1, by simp⟩)
  obtain ⟨_, ⟨⟨τ, -, rfl⟩, hS'⟩, -⟩ := hS univ _ hi
  exact ⟨_, hS', rfl⟩

open HypPlaneCone in
/-- **Instance, not compact, with a particle**: `ℝ × HypPlaneCone θ`, any cone angle `θ > 0`. Every hypothesis of
`bbsprop_ghtime` holds, the singular set is not empty, there is such a `T`, and no level of it is compact. -/
theorem exists_smoothTimeFunction_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      A.sing.Nonempty ∧ A.IsGloballyHyperbolicFor C ∧
      ∃ T : ℝ × HypPlaneCone θ → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
        IsSmoothOffLines A T ∧ (∀ x ∉ A.sing, IsIncAt A T x) ∧ Function.Surjective T ∧
        ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) ∧ ¬ IsCompact (T ⁻¹' {t}) := by
  intro A C
  obtain ⟨S₀, S, z, -, -, hA, hS₀, -, -, -, -, hz, -⟩ := exists_timeStep_instance θ
  have hG : A.IsGloballyHyperbolicFor C := (exists_isTopCauchySurfaceFor_iff hA hS₀.1).1 ⟨S₀, hS₀⟩
  obtain ⟨T, h1, h2, -, h3, h4, h5, h6⟩ := bbsprop_ghtime hA hG
  haveI : NoncompactSpace (HypPlaneCone θ) := (polarHomeo (α := θ)).symm.isClosedEmbedding.noncompactSpace
  exact ⟨inferInstance, inferInstance, hA, ⟨z, hz⟩, hG, T, h1, h2, h3, h4, h5 ⟨z⟩,
    fun t => ⟨h6 t, noncompact_of_isCauchySurface (h6 t).1.2.2.2.2.2⟩⟩

/-- **Instance with compact Cauchy surfaces and massive particles**: `ℝ × S`, `S` the hyperbolic cone sphere with three
cone points of angle `π/2`. Every hypothesis of `bbsprop_ghtime` holds, and there is such a `T`. -/
theorem exists_smoothTimeFunction_instance_compact :
    ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularKStructure (-1) (ℝ × S)) (C : Causal.Causality (ℝ × S))
      (S₀ : Set (ℝ × S)), T2Space (ℝ × S) ∧ SecondCountableTopology (ℝ × S) ∧ A.IsMassiveParticleStructure ∧
      A.IsParticleStructure ∧ A.sing.Nonempty ∧ A.IsCauchySurfaceFor C S₀ ∧ IsCompact S₀ ∧
      ∃ T : ℝ × S → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
        IsSmoothOffLines A T ∧ (∀ x ∉ A.sing, IsIncAt A T x) ∧ Function.Surjective T ∧
        ∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t}) := by
  obtain ⟨t, -⟩ := exists_hypTriangle (fun _ => Real.pi / 4) (fun _ => by positivity) (by linarith [Real.pi_pos])
  obtain ⟨hm, -, hmass, hsing, -, -, -, hC⟩ := t.fuchsK_cauchyClass
  have hS := ((hC _ (t.coneStructure.toPrecausality_staticCausality hm)).2.2.2.1 0)
  have hA := hmass.isParticleStructure
  obtain ⟨T, h1, h2, -, h3, h4, h5, h6⟩ := bbsprop_ghtime hA ⟨_, hS.1⟩
  exact ⟨t.HypDouble, inferInstance, t.coneStructure.fuchsK, Causal.staticCausality t.HypDouble, _, inferInstance,
    inferInstance, hmass, hA, ⟨(0, t.vertex 0), by rw [hsing]; exact ⟨trivial, 0, rfl⟩⟩, hS.1, hS.2.1,
    T, h1, h2, h3, h4, h5 ⟨(0, t.vertex 0)⟩, h6⟩

end Instance

end GX.SmoothTimeFunction
