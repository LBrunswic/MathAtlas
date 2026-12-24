import GX.Lorentz.CauchySmoothing

/-!
# BBS § 6.4, research: step functions under a Cauchy surface, `C^∞` off the lines

Target `T-bbs-s6-time-step` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N70 § 2). No ledger label is marked: this is a tool for `bbsprop:ghtime`
(`colI_v1.tex` l.2476–2484), with smooth levels. **0 `sorry`**, standard axioms only.

> *Step functions.* For `z ∈ M` there is a continuous `τ : M → [0, 1]`, non-decreasing along the causal
> curves, `0` below a Cauchy surface `S₀`, `1` above a Cauchy surface `S`, `C^∞` off the lines with
> `dτ(v) ≥ 0` for `v` causal, and `dτ(v) > 0` for `v ≠ 0` causal at the regular points near `z`, `τ` strictly
> increasing near `z`. (N70 § 2)

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1, `C` its Causality of record; `S₀`, `S`
are Cauchy surfaces, smooth or not (`GX.CauchySmoothing.IsTopCauchySurfaceFor`).
* **`GX.TimeStep.IsTimeStep A C S₀ S U τ`**: the clauses above; `τ = 0` on `J⁻(S₀)`, `τ = 1` on `J⁺(S)`, strict
  on the open set `U`.
* **`GX.TimeStep.exists_timeStep`**, the target: `S₀ ⊆ I⁻(S)`, `z ∈ I⁺(S₀) ∩ I⁻(S)`, a radial cap at `z` under
  `S` (`IsRadialCap`); there is a step, strict on a neighbourhood of `z`.
* **The hypothesis on `z` is proved**: `exists_isRadialCap`, a cap at every point of a Cauchy surface `L`, under
  every surface whose future contains a compact `N ⊆ I⁺(L)`; `exists_timeStep_near`;
  **`exists_timeStep_of_timeFunction`**: `T` continuous, strictly increasing, with Cauchy levels; at every `z` a
  step between `T⁻¹(T(z) − η)` and `T⁻¹(T(z) + η)`, `η ≤ ε`. **`exists_countable_timeSteps`**: countably many
  whose strict sets cover `M`.
* **`C^∞` functions off the lines**: `IsSmoothAt A T x`, `IsSmoothOffLines A T`; the sign of the derivative on
  the future causal vectors, `IsNondecAt` (`≥ 0`), `IsIncAt` (`> 0` for `v ≠ 0`). They are read in every chart
  to `ũAdS₃`; `of_chart`: one is enough. `exists_transition`: a change of charts is `C^∞` and sends the non-zero
  future causal vectors to such vectors. `isFutureCausal_iff`: these are those of the κ-model.
  `IsSmoothAt.comp`, `isSmoothAt_sum`, `.congr`.
* **Caps**: `IsCap`, any strict graph `w`, `C^∞` of slope `< 1` off the lines; `IsCap.le_region`: a causal curve
  of the past of `S` that enters the region of a cap stays there; `IsCap.height_lt`: `t − w` increases;
  `IsCap.capFun_smooth`: the function `g(t − w)`. `IsRadialCap.exists_isCap`: a radial cap at `z` can be raised
  above `S₀`. `IsRising`, `IsRising.finsum`, `exists_rising`: a locally finite sum of caps, `≥ 2` on `S`.
* Instances, `ℝ × HypPlaneCone θ`: `exists_timeStep_instance`, `S` not of record and not compact, `z` on the
  particle; `exists_countable_timeSteps_instance`, `T` the time `t`.

The proof. `f = g(t − w)` in the region between `w` and the ceiling of the box, `0` elsewhere. Near a point of
`J⁻(S)`, `f` is `g(t − w)` or `0`, because the closed region does not meet `J⁻(S)` over the edge nor at the
ceiling. `Φ = k f₀ + Σ kᵢ fᵢ`, `f₀` the cap of `z`, raised above `S₀`, the others at the points of `S`, off a
neighbourhood of `z`; `Φ ≥ 2` on `S`, `Φ(z) = 1/2`; `τ = ψ ∘ Φ` on `I⁻(S)`, `ψ = Real.smoothTransition`, and `1`
elsewhere, so that `τ = 1` near `S`: nothing is asked of the smoothness of `S`.

## Hypothesis checklist

| the target | here |
|---|---|
| `A` Hausdorff, second countable, κ = −1, `C` its Causality of record | ✓ |
| `S₀`, `S` Cauchy surfaces, smooth or not, `S₀ ⊆ I⁻(S)` | ✓ `IsTopCauchySurfaceFor` |
| `z ∈ I⁺(S₀) ∩ I⁻(S)` near `S`, a radial cap `w = G(d(·, a))`, `G` flat near `0`, slope `< 1`, `w(a) < t(z)`, `w` above `S` at the edge | ✓ `IsRadialCap`, `a` the foot of `z`; it says also what a box is, see (a) |
| `x ≤ y ⇒ τ x ≤ τ y` | ✓ for `C.le ⊤` |
| `τ = 0` on `J⁻(S₀)`, `1` on `J⁺(S)` | ✓ |
| `C^∞` at the regular points, in the charts to `ũAdS₃` | ✓ in every such chart |
| `dτ(v) ≥ 0`, `v` causal | ✓ `v` future causal, `0` included, at every regular point of `M` |
| near `z` strictly increasing, `dτ(v) > 0` | ✓ on one open `U ∋ z` |

## SCOPE (disclosed)

* **(a) The box.** The title does not say it: the chart contains `{w ≤ t ≤ β}` over a compact ball, with the
  ceiling `t = β` in `I⁺(S)` and above `z`; the radial graphs about the foot of `z` are `C^∞` off the lines over
  this ball (`centre`). All this is proved for the caps of `exists_isRadialCap`.
* **(b) `w` above `S₀` is not asked**, and the title does not ask it: without it `g(t − w)` may be positive on
  `J⁻(S₀)`. The proof replaces `w` by a higher cap (`IsRadialCap.exists_isCap`).
* **(c) On the lines** `τ` is continuous and monotone; no derivative is asked there.
* **(d) Not here**: the sum of countably many steps, its levels, the row.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.RadialGraph GX.AdSCover GX.GraphReplace
open GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap

namespace GX.TimeStep

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Functions `C^∞` off the lines, and their derivative on the causal vectors -/

section Smooth

/-- The coordinates `(θ, y)` of a point of `ũAdS₃`. -/
def coords (w : AdSCover 2) : ℝ × 𝔼 := (w.angle, w.space)

/-- The function `T` read in the chart `Γ` to `ũAdS₃`: `(θ, y) ↦ T(Γ⁻¹(θ, y))`. -/
def readIn {M : Type*} [TopologicalSpace M] (T : M → ℝ) (Γ : OpenPartialHomeomorph M (AdSCover 2))
    (p : ℝ × 𝔼) : ℝ := T (Γ.symm (mk p.1 p.2))

/-- **The future causal vectors `v = (θ̇, ẏ)`** at a point of gnomonic coordinate `y`, for the metric
`|dy|² − ⟨y, dy⟩²/(1 + |y|²) − (1 + |y|²) dθ²` of `ũAdS₃`: `v = 0` is one. -/
def IsFutureCausal (y : 𝔼) (v : ℝ × 𝔼) : Prop :=
  0 ≤ v.1 ∧ ‖v.2‖ ^ 2 ≤ adsRad y ^ 2 * v.1 ^ 2 + inner ℝ y v.2 ^ 2 / adsRad y ^ 2

/-- A covector of slope `< 1` is less than `θ̇` on the future causal vectors. -/
theorem IsFutureCausal.lt {y : 𝔼} {v : ℝ × 𝔼} (h : IsFutureCausal y v) (hv : v ≠ 0) {ℓ : 𝔼 →L[ℝ] ℝ}
    (hℓ : SlopeLT y ℓ) : ℓ v.2 < v.1 := by
  by_cases h2 : v.2 = 0
  · rw [h2, map_zero]
    exact h.1.lt_of_ne fun h1 => hv (Prod.ext h1.symm h2)
  · have h3 := hℓ _ h2
    have h4 : adsRad y ^ 2 * ℓ v.2 ^ 2 < adsRad y ^ 2 * v.1 ^ 2 := by linarith [h.2]
    have h5 := lt_of_mul_lt_mul_left h4 (sq_nonneg _)
    exact lt_of_abs_lt (abs_lt_of_sq_lt_sq h5 h.1)

/-- The covering map in coordinates, `(θ, y) ↦ (r cos θ, r sin θ, y)`. -/
def coverMap (p : ℝ × 𝔼) : KAmb 2 := adsCoverMap (mk p.1 p.2)

/-- Its differential. -/
def coverDeriv (p : ℝ × 𝔼) : ℝ × 𝔼 →L[ℝ] KAmb 2 := fderiv ℝ coverMap p

theorem contDiff_coverMap : ContDiff ℝ ∞ coverMap := by
  have hr : ContDiff ℝ ∞ (adsRad (d := 2)) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  have h2 := hr.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := 𝔼))
  show ContDiff ℝ ∞ fun p : ℝ × 𝔼 => (adsRad p.2 * Real.cos p.1, (adsRad p.2 * Real.sin p.1, p.2))
  exact (h2.mul contDiff_fst.cos).prodMk ((h2.mul contDiff_fst.sin).prodMk contDiff_snd)

theorem coverDeriv_apply (p v : ℝ × 𝔼) : coverDeriv p v =
    (adsRad p.2 * (-Real.sin p.1 * v.1) + Real.cos p.1 * (inner ℝ p.2 v.2 / adsRad p.2),
      (adsRad p.2 * (Real.cos p.1 * v.1) + Real.sin p.1 * (inner ℝ p.2 v.2 / adsRad p.2), v.2)) := by
  have hr := (adsRad_pos p.2).ne'
  have h1 : HasFDerivAt (fun p : ℝ × 𝔼 => adsRad p.2) _ p :=
    (hasFDerivAt_adsRad p.2).comp p hasFDerivAt_snd
  have hf : HasFDerivAt (fun p : ℝ × 𝔼 => p.1) (ContinuousLinearMap.fst ℝ ℝ 𝔼) p := hasFDerivAt_fst
  have h : HasFDerivAt coverMap _ p := (h1.mul hf.cos).prodMk ((h1.mul hf.sin).prodMk hasFDerivAt_snd)
  rw [coverDeriv, h.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> simp <;> field_simp <;> simp

theorem kMetric_coverDeriv (p v : ℝ × 𝔼) : kMetric (-1) (coverDeriv p v) =
    ‖v.2‖ ^ 2 - (adsRad p.2 ^ 2 * v.1 ^ 2 + inner ℝ p.2 v.2 ^ 2 / adsRad p.2 ^ 2) := by
  have hr := (adsRad_pos p.2).ne'
  rw [coverDeriv_apply]
  simp only [kMetric, Causal.Flat.minkQ]
  field_simp
  linear_combination (-(adsRad p.2 ^ 4 * v.1 ^ 2) - (inner ℝ p.2 v.2) ^ 2) * Real.sin_sq_add_cos_sq p.1

theorem kTime_coverDeriv (p v : ℝ × 𝔼) :
    kTime (-1) (coverMap p) (coverDeriv p v) = adsRad p.2 ^ 2 * v.1 := by
  rw [coverDeriv_apply, kTime, if_pos (by norm_num)]
  simp only [coverMap, adsCoverMap, angle_mk, space_mk]
  linear_combination (adsRad p.2 ^ 2 * v.1) * Real.sin_sq_add_cos_sq p.1

/-- The future causal vectors are those of the model. -/
theorem isFutureCausal_iff (p v : ℝ × 𝔼) :
    IsFutureCausal p.2 v ↔ IsKFuture (-1) (coverMap p) (coverDeriv p v) := by
  rw [IsKFuture, kMetric_coverDeriv, kTime_coverDeriv, IsFutureCausal, and_comm]
  have := pow_pos (adsRad_pos p.2) 2
  exact and_congr (by rw [sub_nonpos]) (by rw [mul_nonneg_iff_of_pos_left this])

theorem coverDeriv_ne_zero {p v : ℝ × 𝔼} (hv : v ≠ 0) : coverDeriv p v ≠ 0 := fun h => by
  have h1 := kTime_coverDeriv p v
  rw [h, kTime_zero] at h1
  have h2 : (coverDeriv p v).2.2 = 0 := by rw [h]; rfl
  rw [coverDeriv_apply] at h2
  exact hv (Prod.ext ((mul_eq_zero.1 h1.symm).resolve_left (pow_pos (adsRad_pos p.2) 2).ne') h2)

theorem exists_coverChart (w : AdSCover 2) : ∃ h ∈ adsCoverStructure.atlas, w ∈ h.source ∧
    ∀ y, (h y : KAmb 2) = adsCoverMap y := by
  obtain ⟨h, hwh, hh⟩ := (isCoveringMap_adsCover (d := 2)).isLocalHomeomorph w
  refine ⟨h, ?_, hwh, fun y => by rw [← hh]; rfl⟩
  show h ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2)
  rw [maximalAtlas_adsCover]
  intro x _
  refine ⟨1, Eventually.of_forall fun y => ?_⟩
  rw [one_smul, ← hh]; rfl

theorem tendsto_mk_coords (w : AdSCover 2) :
    Tendsto (fun p : ℝ × 𝔼 => (mk p.1 p.2 : AdSCover 2)) (𝓝 (coords w)) (𝓝 w) :=
  continuous_mk.tendsto (coords w)

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The change of charts**, between two charts to `ũAdS₃`: near the point it is `C^∞`, and it sends the
non-zero future causal vectors to non-zero future causal vectors. -/
theorem exists_transition {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') {x : M} (hx : x ∈ Γ.source) (hx' : x ∈ Γ'.source) :
    ∃ Φ : ℝ × 𝔼 → ℝ × 𝔼, ContDiffAt ℝ ∞ Φ (coords (Γ' x)) ∧ Φ (coords (Γ' x)) = coords (Γ x) ∧
      (∀ T : M → ℝ, readIn T Γ' =ᶠ[𝓝 (coords (Γ' x))] readIn T Γ ∘ Φ) ∧
      ∀ v, IsFutureCausal (Γ' x).space v →
        IsFutureCausal (Γ x).space (fderiv ℝ Φ (coords (Γ' x)) v) ∧
          (v ≠ 0 → fderiv ℝ Φ (coords (Γ' x)) v ≠ 0) := by
  set σ := Γ'.symm.trans Γ with hσ
  have hσi : adsCoverStructure.IsIso adsCoverStructure σ := hΓ'.symm.trans hΓ
  have hσx : σ (Γ' x) = Γ x := by simp [hσ, Γ'.left_inv hx']
  have hσs : Γ' x ∈ σ.source := by
    rw [hσ, OpenPartialHomeomorph.trans_source]
    exact ⟨Γ'.map_source hx', by simpa [Γ'.left_inv hx'] using hx⟩
  obtain ⟨h', hh', hxh', hc'⟩ := exists_coverChart (Γ' x)
  obtain ⟨h, hh, hxh, hc⟩ := exists_coverChart (Γ x)
  obtain ⟨g, hg⟩ := hσi.2 _ hσs (by simp) h' hh' hxh' h hh (by rw [hσx]; exact hxh)
  have hg' : ∀ᶠ w in 𝓝 (Γ' x), adsCoverMap (σ w) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap w) :=
    hg.mono fun w hw => by rw [← hc, ← hc', hw]; rfl
  set L : KAmb 2 →L[ℝ] KAmb 2 := LinearMap.toContinuousLinearMap
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hL
  have hLa : ∀ q, L q = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q := fun q => rfl
  set p₀ := coords (Γ' x) with hp₀
  set θ₀ := (Γ x).angle with hθ₀
  set Φ : ℝ × 𝔼 → ℝ × 𝔼 := fun p => (angleNear θ₀ (L (coverMap p)), (L (coverMap p)).2.2) with hΦ
  have hσc : Tendsto σ (𝓝 (Γ' x)) (𝓝 (Γ x)) := by
    have := σ.continuousAt hσs
    rwa [ContinuousAt, hσx] at this
  have hang : ∀ᶠ w in 𝓝 (Γ' x), |(σ w).angle - θ₀| < Real.pi / 2 := by
    have h1 : {w : AdSCover 2 | |w.angle - θ₀| < Real.pi / 2} ∈ 𝓝 (Γ x) :=
      (isOpen_lt (continuous_angle.sub continuous_const).abs continuous_const).mem_nhds
        (by simp [hθ₀, Real.pi_pos])
    exact hσc h1
  have hΦw : ∀ᶠ w in 𝓝 (Γ' x), Φ (coords w) = coords (σ w) := by
    filter_upwards [hg', hang] with w h1 h2
    have h3 : L (coverMap (coords w)) = adsCoverMap (σ w) := by rw [hLa, h1]; rfl
    show (angleNear θ₀ (L (coverMap (coords w))), (L (coverMap (coords w))).2.2) = _
    rw [h3, angleNear_adsCoverMap h2]; rfl
  have hΦx : Φ p₀ = coords (Γ x) := by rw [hp₀, hΦw.self_of_nhds, hσx]
  have hL₀ : L (coverMap p₀) = adsCoverMap (Γ x) := by
    rw [hLa, ← hσx, hg'.self_of_nhds]; rfl
  have hLc : ContDiff ℝ ∞ fun p => L (coverMap p) := L.contDiff.comp contDiff_coverMap
  have hΦc : ContDiffAt ℝ ∞ Φ p₀ := by
    refine ContDiffAt.prodMk (ContDiffAt.comp (g := angleNear θ₀) p₀ ?_ hLc.contDiffAt)
      ((contDiff_snd.comp contDiff_snd).comp hLc).contDiffAt
    rw [hL₀]
    exact contDiffAt_angleNear_infty (by simp [hθ₀, Real.pi_pos])
  have hΦp : ∀ᶠ p in 𝓝 p₀, mk (Φ p).1 (Φ p).2 = σ (mk p.1 p.2) :=
    ((tendsto_mk_coords _).eventually hΦw).mono fun p hp => by
      have : Φ p = coords (σ (mk p.1 p.2)) := hp
      rw [this]; rfl
  refine ⟨Φ, hΦc, hΦx, fun T => ?_, fun v hv => ?_⟩
  · filter_upwards [hΦp, (tendsto_mk_coords _).eventually (σ.open_source.mem_nhds hσs)] with p h1 h2
    rw [hσ, OpenPartialHomeomorph.trans_source] at h2
    show T (Γ'.symm _) = T (Γ.symm (mk (Φ p).1 (Φ p).2))
    rw [h1]
    show _ = T (Γ.symm (Γ (Γ'.symm _)))
    rw [Γ.left_inv h2.2]
  · -- the differential of the relation `coverMap ∘ Φ = L ∘ coverMap`
    have h1 : coverMap ∘ Φ =ᶠ[𝓝 p₀] fun p => L (coverMap p) := by
      filter_upwards [hΦp, (tendsto_mk_coords _).eventually hg'] with p h1 h2
      show adsCoverMap (mk (Φ p).1 (Φ p).2) = _
      rw [h1, h2]; rfl
    have hd : ∀ p, HasFDerivAt coverMap (coverDeriv p) p := fun p =>
      (contDiff_coverMap.differentiable infty_ne p).hasFDerivAt
    have h2 := (hd (Φ p₀)).comp p₀ (hΦc.differentiableAt infty_ne).hasFDerivAt
    have h3 := h2.unique ((L.hasFDerivAt.comp p₀ (hd p₀)).congr_of_eventuallyEq h1)
    have h4 : coverDeriv (Φ p₀) (fderiv ℝ Φ p₀ v) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (coverDeriv p₀ v) :=
      congrArg (fun K : ℝ × 𝔼 →L[ℝ] KAmb 2 => K v) h3
    have htan : kPolar (-1) (coverMap p₀) (coverDeriv p₀ v) = 0 :=
      kPolar_fderiv_eq_zero_of_eventually (contDiff_coverMap.differentiable infty_ne p₀)
        (Eventually.of_forall fun p => adsCoverMap_mem _) v
    have h5 := g.2.2.2.2 _ (adsCoverMap_mem (mk p₀.1 p₀.2)) _ htan ((isFutureCausal_iff p₀ v).1 hv)
    constructor
    · have h6 : IsFutureCausal (Φ p₀).2 (fderiv ℝ Φ p₀ v) := by
        rw [isFutureCausal_iff, h4]
        convert h5 using 1
        show adsCoverMap (mk (Φ p₀).1 (Φ p₀).2) = _
        rw [hΦx]
        exact hL₀.symm
      rwa [hΦx] at h6
    · intro hv0 h0
      rw [h0, map_zero] at h4
      exact coverDeriv_ne_zero hv0 ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2).map_eq_zero_iff.1 h4.symm)

/-- **`T` is `C^∞` at the regular point `x`**: read in every chart to `ũAdS₃`, an isomorphism of an open set
of `M` onto an open set of `ũAdS₃`, it is `C^∞` at the coordinates of `x`. One chart is enough:
`isSmoothAt_of_chart`. No such chart has a singular point in its source, so the clause says nothing at one. -/
def IsSmoothAt (A : SingularKStructure (-1) M) (T : M → ℝ) (x : M) : Prop :=
  ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
    ContDiffAt ℝ ∞ (readIn T Γ) (coords (Γ x))

/-- **`C^∞` off the lines.** -/
def IsSmoothOffLines (A : SingularKStructure (-1) M) (T : M → ℝ) : Prop := ∀ x ∉ A.sing, IsSmoothAt A T x

/-- **`dT(v) ≥ 0` for every future causal vector `v` at `x`**, in every chart to `ũAdS₃`. To be read with
`IsSmoothAt`: where `T` is not differentiable, `fderiv` is `0` and the clause holds for nothing. -/
def IsNondecAt (A : SingularKStructure (-1) M) (T : M → ℝ) (x : M) : Prop :=
  ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
    ∀ v, IsFutureCausal (Γ x).space v → 0 ≤ fderiv ℝ (readIn T Γ) (coords (Γ x)) v

/-- **`dT(v) > 0` for every future causal vector `v ≠ 0` at `x`**, in every chart to `ũAdS₃`. -/
def IsIncAt (A : SingularKStructure (-1) M) (T : M → ℝ) (x : M) : Prop :=
  ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
    ∀ v, IsFutureCausal (Γ x).space v → v ≠ 0 → 0 < fderiv ℝ (readIn T Γ) (coords (Γ x)) v

variable {T T' : M → ℝ} {x : M}

/-- **One chart is enough**, for the three clauses. -/
theorem of_chart {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hx : x ∈ Γ.source) (h : ContDiffAt ℝ ∞ (readIn T Γ) (coords (Γ x))) :
    IsSmoothAt A T x ∧
      ((∀ v, IsFutureCausal (Γ x).space v → 0 ≤ fderiv ℝ (readIn T Γ) (coords (Γ x)) v) →
        IsNondecAt A T x) ∧
      ((∀ v, IsFutureCausal (Γ x).space v → v ≠ 0 → 0 < fderiv ℝ (readIn T Γ) (coords (Γ x)) v) →
        IsIncAt A T x) := by
  have key : ∀ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ' → x ∈ Γ'.source →
      ContDiffAt ℝ ∞ (readIn T Γ') (coords (Γ' x)) ∧ ∀ v, IsFutureCausal (Γ' x).space v →
        ∃ v', IsFutureCausal (Γ x).space v' ∧ (v ≠ 0 → v' ≠ 0) ∧
          fderiv ℝ (readIn T Γ') (coords (Γ' x)) v = fderiv ℝ (readIn T Γ) (coords (Γ x)) v' := by
    intro Γ' hΓ' hx'
    obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_transition hΓ hΓ' hx hx'
    have h5 : ContDiffAt ℝ ∞ (readIn T Γ) (Φ (coords (Γ' x))) := by rw [h2]; exact h
    refine ⟨(h5.comp _ h1).congr_of_eventuallyEq (h3 T), fun v hv => ⟨_, (h4 v hv).1, (h4 v hv).2, ?_⟩⟩
    rw [(h3 T).fderiv_eq, fderiv_comp _ (h5.differentiableAt infty_ne) (h1.differentiableAt infty_ne), h2]
    rfl
  refine ⟨fun Γ' hΓ' hx' => (key Γ' hΓ' hx').1, fun hn Γ' hΓ' hx' v hv => ?_, fun hn Γ' hΓ' hx' v hv h0 => ?_⟩
  · obtain ⟨v', k1, -, k3⟩ := (key Γ' hΓ' hx').2 v hv
    rw [k3]; exact hn v' k1
  · obtain ⟨v', k1, k2, k3⟩ := (key Γ' hΓ' hx').2 v hv
    rw [k3]; exact hn v' k1 (k2 h0)

theorem isSmoothAt_of_chart {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hx : x ∈ Γ.source) (h : ContDiffAt ℝ ∞ (readIn T Γ) (coords (Γ x))) : IsSmoothAt A T x :=
  (of_chart hΓ hx h).1

theorem tendsto_symm {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hx : x ∈ Γ.source) :
    Tendsto (fun p : ℝ × 𝔼 => Γ.symm (mk p.1 p.2)) (𝓝 (coords (Γ x))) (𝓝 x) := by
  have h := Γ.continuousAt_symm (Γ.map_source hx)
  rw [ContinuousAt, Γ.left_inv hx] at h
  exact h.comp (tendsto_mk_coords _)

theorem readIn_congr (h : T' =ᶠ[𝓝 x] T) {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hx : x ∈ Γ.source) :
    readIn T' Γ =ᶠ[𝓝 (coords (Γ x))] readIn T Γ := (tendsto_symm hx).eventually h

theorem readIn_coords {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hx : x ∈ Γ.source) :
    readIn T Γ (coords (Γ x)) = T x := congrArg T (Γ.left_inv hx)

theorem IsSmoothAt.congr (h : IsSmoothAt A T x) (he : T' =ᶠ[𝓝 x] T) : IsSmoothAt A T' x :=
  fun Γ hΓ hx => (h Γ hΓ hx).congr_of_eventuallyEq (readIn_congr he hx)

theorem IsNondecAt.congr (h : IsNondecAt A T x) (he : T' =ᶠ[𝓝 x] T) : IsNondecAt A T' x :=
  fun Γ hΓ hx v hv => by rw [(readIn_congr he hx).fderiv_eq]; exact h Γ hΓ hx v hv

theorem IsIncAt.congr (h : IsIncAt A T x) (he : T' =ᶠ[𝓝 x] T) : IsIncAt A T' x :=
  fun Γ hΓ hx v hv h0 => by rw [(readIn_congr he hx).fderiv_eq]; exact h Γ hΓ hx v hv h0

theorem isSmoothAt_const (c : ℝ) : IsSmoothAt A (fun _ => c) x := fun _ _ _ => contDiffAt_const

theorem isNondecAt_const (c : ℝ) : IsNondecAt A (fun _ => c) x := fun Γ _ _ v _ => by
  rw [show readIn (fun _ : M => c) Γ = fun _ => c from rfl]; simp

/-- **A smooth function of a smooth function**, with the sign of its derivative. -/
theorem IsSmoothAt.comp {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (h : IsSmoothAt A T x) :
    IsSmoothAt A (fun y => ψ (T y)) x ∧ (0 ≤ deriv ψ (T x) → IsNondecAt A T x →
      IsNondecAt A (fun y => ψ (T y)) x) ∧ (0 < deriv ψ (T x) → IsIncAt A T x →
        IsIncAt A (fun y => ψ (T y)) x) := by
  have hd : ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → x ∈ Γ.source →
      ∀ v, fderiv ℝ (readIn (fun y => ψ (T y)) Γ) (coords (Γ x)) v =
        deriv ψ (T x) * fderiv ℝ (readIn T Γ) (coords (Γ x)) v := fun Γ hΓ hx v => by
    have h1 := ((hψ.differentiable infty_ne (readIn T Γ (coords (Γ x)))).hasDerivAt).comp_hasFDerivAt
      (coords (Γ x)) ((h Γ hΓ hx).differentiableAt infty_ne).hasFDerivAt
    rw [show readIn (fun y => ψ (T y)) Γ = ψ ∘ readIn T Γ from rfl, h1.fderiv, readIn_coords hx]
    rfl
  exact ⟨fun Γ hΓ hx => hψ.contDiffAt.comp _ (h Γ hΓ hx),
    fun h0 hT Γ hΓ hx v hv => by rw [hd Γ hΓ hx]; exact mul_nonneg h0 (hT Γ hΓ hx v hv),
    fun h0 hT Γ hΓ hx v hv hv0 => by rw [hd Γ hΓ hx]; exact mul_pos h0 (hT Γ hΓ hx v hv hv0)⟩

/-- **Finite sums.** -/
theorem isSmoothAt_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ}
    (h : ∀ i ∈ s, IsSmoothAt A (f i) x ∧ IsNondecAt A (f i) x) :
    IsSmoothAt A (fun y => ∑ i ∈ s, f i y) x ∧ IsNondecAt A (fun y => ∑ i ∈ s, f i y) x := by
  refine ⟨fun Γ hΓ hx => ContDiffAt.sum fun i hi => (h i hi).1 Γ hΓ hx, fun Γ hΓ hx v hv => ?_⟩
  rw [show readIn (fun y => ∑ i ∈ s, f i y) Γ = fun p => ∑ i ∈ s, readIn (f i) Γ p from rfl,
    fderiv_fun_sum fun i hi => ((h i hi).1 Γ hΓ hx).differentiableAt infty_ne]
  simp only [sum_apply]
  exact Finset.sum_nonneg fun i hi => (h i hi).2 Γ hΓ hx v hv

end Smooth

/-! ## 2. Caps under a surface -/

section Cap

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F : Set M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ a : X} {ν : X → ℝ} {w₀ : 𝔼} {w : X → ℝ} {ρ β : ℝ}
  {g : ℝ → ℝ} {x p q : M}

/-- **A cap under a surface of future side `F`**, in the static chart `e`: the graph of `w` over the ball of
radius `ρ` about `a`, strict, `C^∞` of slope `< 1` at the regular feet. What is above it in the chart, up to
the height `β`, is in the source; the ceiling `t = β`, and the graph over the edge, are in `F`. -/
structure IsCap (A : SingularKStructure (-1) M) (F : Set M) (e : OpenPartialHomeomorph M (ℝ × X)) (a₀ : X)
    (ν : X → ℝ) (w₀ : 𝔼) (w : X → ℝ) (a : X) (ρ β : ℝ) : Prop where
  chart : IsStaticChart A e a₀ ν w₀
  compact : IsCompact (closedBall a ρ)
  strict : ∀ y ∈ closedBall a ρ, ∀ y' ∈ closedBall a ρ, y ≠ y' → |w y - w y'| < dist y y'
  smooth : ∀ y ∈ ball a ρ, IsRegFoot A e y → HasSmoothSlope A e ν w₀ w y
  target : ∀ y ∈ closedBall a ρ, ∀ t ∈ Icc (w y) β, (t, y) ∈ e.target
  top : ∀ y ∈ closedBall a ρ, w y ≤ β → e.symm (β, y) ∈ F
  edge : ∀ y, dist y a = ρ → w y ≤ β → e.symm (w y, y) ∈ F

/-- The open region between the cap and the ceiling. -/
def capRegion (e : OpenPartialHomeomorph M (ℝ × X)) (w : X → ℝ) (a : X) (ρ β : ℝ) : Set M :=
  {x | x ∈ e.source ∧ dist (e x).2 a < ρ ∧ w (e x).2 < (e x).1 ∧ (e x).1 < β}

/-- The height over the cap. -/
def height (e : OpenPartialHomeomorph M (ℝ × X)) (w : X → ℝ) (x : M) : ℝ := (e x).1 - w (e x).2

open Classical in
/-- **The function of a cap**: `g(t − w(y))` in the region, `0` elsewhere. -/
def capFun (g : ℝ → ℝ) (e : OpenPartialHomeomorph M (ℝ × X)) (w : X → ℝ) (a : X) (ρ β : ℝ) (x : M) : ℝ :=
  if x ∈ capRegion e w a ρ β then g (height e w x) else 0

/-- The closed region. -/
def capBody (e : OpenPartialHomeomorph M (ℝ × X)) (w : X → ℝ) (a : X) (ρ β : ℝ) : Set M :=
  {x | x ∈ e.source ∧ dist (e x).2 a ≤ ρ ∧ w (e x).2 ≤ (e x).1 ∧ (e x).1 ≤ β}

omit [Causal.GeodesicSpace X] in
theorem capRegion_subset : capRegion e w a ρ β ⊆ capBody e w a ρ β :=
  fun _ h => ⟨h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

namespace IsCap

variable (h : IsCap A F e a₀ ν w₀ w a ρ β)
include h

theorem continuousOn : ContinuousOn w (closedBall a ρ) := GX.GraphReplace.lipschitz_of_strict h.strict

theorem isOpen_region : IsOpen (capRegion e w a ρ β) := by
  have h1 : IsOpen ((Prod.snd ⁻¹' ball a ρ : Set (ℝ × X)) ∩ (fun p : ℝ × X => (p.1 - w p.2, p.1)) ⁻¹'
      (Ioi 0 ×ˢ Iio β)) := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ball.preimage continuous_snd) (isOpen_Ioi.prod isOpen_Iio)
    exact (continuousOn_fst.sub ((h.continuousOn.mono ball_subset_closedBall).comp continuousOn_snd
      fun p hp => hp)).prodMk continuousOn_fst
  convert e.isOpen_inter_preimage h1 using 1
  ext x
  simp only [capRegion, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_ball, mem_prod, mem_Ioi, mem_Iio, sub_pos]

theorem isCompact_body : IsCompact (capBody e w a ρ β) := by
  have h1 : IsCompact (closedBall a ρ ∩ w ⁻¹' Iic β) :=
    h.compact.of_isClosed_subset (h.continuousOn.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic)
      inter_subset_left
  have h2 : ContinuousOn (fun p : X × ℝ => ((w p.1 + p.2 * (β - w p.1), p.1) : ℝ × X))
      ((closedBall a ρ ∩ w ⁻¹' Iic β) ×ˢ Icc (0 : ℝ) 1) := by
    have hw : ContinuousOn (fun p : X × ℝ => w p.1) ((closedBall a ρ ∩ w ⁻¹' Iic β) ×ˢ Icc (0 : ℝ) 1) :=
      h.continuousOn.comp continuousOn_fst fun p hp => hp.1.1
    exact (hw.add (continuousOn_snd.mul (continuousOn_const.sub hw))).prodMk continuousOn_fst
  have h3 : ∀ p ∈ (closedBall a ρ ∩ w ⁻¹' Iic β) ×ˢ Icc (0 : ℝ) 1,
      w p.1 + p.2 * (β - w p.1) ∈ Icc (w p.1) β := fun p hp => by
    have k1 : w p.1 ≤ β := hp.1.2
    exact ⟨by nlinarith [hp.2.1], by nlinarith [hp.2.2]⟩
  have h4 := (h1.prod isCompact_Icc).image_of_continuousOn (e.continuousOn_symm.comp h2
    fun p hp => h.target _ hp.1.1 _ (h3 p hp))
  convert h4 using 1
  ext x
  constructor
  · rintro ⟨k1, k2, k3, k4⟩
    rcases (k3.trans k4).eq_or_lt with h0 | h0
    · refine ⟨((e x).2, 0), ⟨⟨k2, k3.trans k4⟩, le_rfl, zero_le_one⟩, ?_⟩
      show e.symm (w (e x).2 + 0 * (β - w (e x).2), (e x).2) = x
      rw [zero_mul, add_zero, show w (e x).2 = (e x).1 by linarith]
      exact e.left_inv k1
    · refine ⟨((e x).2, ((e x).1 - w (e x).2) / (β - w (e x).2)), ⟨⟨k2, h0.le⟩, ?_, ?_⟩, ?_⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact (div_le_one (by linarith)).2 (by linarith)
      · show e.symm (w (e x).2 + _ * (β - w (e x).2), (e x).2) = x
        rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel]
        exact e.left_inv k1
  · rintro ⟨p, hp, rfl⟩
    have k := h.target _ hp.1.1 _ (h3 p hp)
    refine ⟨e.map_target k, ?_⟩
    simp only [Function.comp_apply]
    rw [e.right_inv k]
    exact ⟨hp.1.1, h3 p hp⟩

/-- In the chart, a point above a point of `F` is in `F`. -/
theorem mem_future (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality) {y : X}
    (hy : y ∈ closedBall a ρ) {t t' : ℝ} (h0 : w y ≤ t) (ht : t ≤ t') (ht' : t' ≤ β)
    (hF : e.symm (t, y) ∈ F) : e.symm (t', y) ∈ F := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact hF
  · exact hs.mem_future_of_lt (lt_of_vertical h.chart hC y hlt fun τ hτ =>
      h.target y hy τ ⟨h0.trans hτ.1, hτ.2.trans ht'⟩) (Or.inr hF)

/-- **On or below the surface, the closed region does not reach the edge nor the ceiling.** -/
theorem lt_of_mem (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hx : x ∈ capBody e w a ρ β) (hxS : x ∈ S ∪ P) : dist (e x).2 a < ρ ∧ (e x).1 < β := by
  have hxF : x ∉ F := fun hF => hxS.elim (fun k => disjoint_left.1 hs.disjoint_future k hF)
    fun k => disjoint_left.1 hs.disjoint k hF
  obtain ⟨k1, k2, k3, k4⟩ := hx
  have hxe : e.symm ((e x).1, (e x).2) = x := e.left_inv k1
  refine ⟨k2.lt_of_ne fun h0 => hxF ?_, k4.lt_of_ne fun h0 => hxF ?_⟩
  · rw [← hxe]
    exact h.mem_future hs hC k2 le_rfl k3 k4 (h.edge _ h0 (k3.trans k4))
  · rw [← hxe, h0]
    exact h.top _ k2 (k3.trans k4)

/-- **Near such a point the function of the cap is `g(t − w(y))`.** -/
theorem capFun_eventually (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hg : ∀ s ≤ 0, g s = 0) (hx : x ∈ capBody e w a ρ β) (hxS : x ∈ S ∪ P) :
    ∀ᶠ x' in 𝓝 x, x' ∈ e.source ∧ dist (e x').2 a < ρ ∧ capFun g e w a ρ β x' = g (height e w x') := by
  obtain ⟨h1, h2⟩ := h.lt_of_mem hs hC hx hxS
  have hc := e.continuousAt hx.1
  filter_upwards [e.open_source.mem_nhds hx.1, hc (((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)).mem_nhds ⟨h2, h1⟩)] with x' k1 k2
  obtain ⟨k2, k3⟩ : (e x').1 < β ∧ dist (e x').2 a < ρ := k2
  refine ⟨k1, k3, ?_⟩
  by_cases h0 : w (e x').2 < (e x').1
  · rw [capFun, if_pos ⟨k1, k3, h0, k2⟩]
  · rw [capFun, if_neg fun h => h0 h.2.2.1, hg _ (by rw [height]; linarith [not_lt.1 h0])]

theorem capFun_eventually_zero [T2Space M] (hx : x ∉ capBody e w a ρ β) :
    ∀ᶠ x' in 𝓝 x, capFun g e w a ρ β x' = 0 := by
  filter_upwards [h.isCompact_body.isClosed.isOpen_compl.mem_nhds hx] with x' hx'
  rw [capFun, if_neg fun k => hx' (capRegion_subset k)]

/-- The height increases along the relations of the chart. -/
theorem height_le {x y : M} (hx : dist (e x).2 a ≤ ρ) (hy : dist (e y).2 a ≤ ρ)
    (hd : dist (e x).2 (e y).2 ≤ (e y).1 - (e x).1) :
    height e w x ≤ height e w y ∧ (e x ≠ e y → height e w x < height e w y) := by
  have key : e x ≠ e y → height e w x < height e w y := fun hne => by
    rw [height, height]
    by_cases h2 : (e x).2 = (e y).2
    · rw [h2, dist_self] at hd
      have : (e x).1 ≠ (e y).1 := fun h1 => hne (Prod.ext h1 h2)
      rw [h2]
      have := lt_of_le_of_ne (sub_nonneg.1 hd) this
      linarith
    · have := (abs_lt.1 (h.strict _ hx _ hy h2)).1
      linarith
  refine ⟨?_, key⟩
  by_cases h0 : e x = e y
  · rw [height, height, h0]
  · exact (key h0).le

/-- **A causal curve of the past of the surface that enters the region stays there.** -/
theorem le_region [T2Space M] (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hp : p ∈ capRegion e w a ρ β) (hpq : C.le ⊤ p q) (hq : q ∈ S ∪ P) :
    q ∈ capRegion e w a ρ β ∧ C.le ⟨_, h.isOpen_region⟩ p q := by
  set U : Opens M := ⟨_, h.isOpen_region⟩ with hU
  have hUe : U ≤ Causal.chartSource e := fun x hx => hx.1
  obtain ⟨c, hc, h0, h1⟩ := (causallyArcConnected hC ⊤ le_rfl p q).1.1 hpq
  have hcS : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ S ∪ P := fun s hs' =>
    hs.le_mem_past (hc.le_of_le hs'.1 hs'.2 le_rfl) (h1 ▸ hq)
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  have hp0 : 0 < height e w p := sub_pos.2 hp.2.2.1
  set Z : Set M := {x | x ∈ capBody e w a ρ β ∧ height e w p ≤ height e w x} with hZ
  have hZc : IsClosed Z := by
    refine ContinuousOn.preimage_isClosed_of_isClosed (f := height e w) (t := Ici (height e w p)) ?_
      h.isCompact_body.isClosed isClosed_Ici
    have he : ContinuousOn e (capBody e w a ρ β) := e.continuousOn.mono fun x hx => hx.1
    exact (continuous_fst.comp_continuousOn he).sub (h.continuousOn.comp
      (continuous_snd.comp_continuousOn he) fun x hx => hx.2.1)
  have hZU : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ Z → c s ∈ U := fun s hs' hsZ => by
    obtain ⟨k1, k2⟩ := h.lt_of_mem hs hC hsZ.1 (hcS s hs')
    exact ⟨hsZ.1.1, k1, sub_pos.1 (hp0.trans_le hsZ.2), k2⟩
  have hall : Icc (0 : ℝ) 1 ⊆ c ⁻¹' Z := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · rw [inter_comm]; exact hcc.preimage_isClosed_of_isClosed isClosed_Icc hZc
    · show c 0 ∈ Z
      rw [h0]; exact ⟨capRegion_subset hp, le_rfl⟩
    · rintro s ⟨hsZ, hs1⟩ y hy
      have hs' : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs1
      have hsU := hZU s hs' hsZ
      obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel s hs' U le_top hsU
      obtain ⟨s', k1, k2⟩ := exists_between (lt_min (show s < y from hy) (lt_min hu hs1.2))
      have k3 := k2.trans_le (min_le_left _ _)
      have k4 := k2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have k5 := k2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hle := hrel s hs' s' ⟨hs1.1.trans k1.le, k5.le⟩ hl k1 k4
      have hs'U := C.le_mem_right hle
      have hd := ((h.chart.iso C hC U hUe _ hsU _ hs'U).1.1 hle).dist_le
      exact ⟨s', ⟨capRegion_subset hs'U, hsZ.2.trans (h.height_le hsU.2.1.le hs'U.2.1.le hd).1⟩, k1, k3.le⟩
  have hcU : C.CausalCurveOn U c 0 1 := Causal.CurveOn.restrict hc le_rfl le_rfl le_top
    fun t ht => hZU t ht (hall ht)
  have hle := hcU.le_of_le le_rfl zero_le_one le_rfl
  rw [h0, h1] at hle
  exact ⟨C.le_mem_right hle, hle⟩

/-- **The height increases** along the causal curves of the past of the surface that enter the region. -/
theorem height_lt [T2Space M] (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hp : p ∈ capRegion e w a ρ β) (hpq : C.le ⊤ p q) (hq : q ∈ S ∪ P) :
    q ∈ capRegion e w a ρ β ∧ height e w p ≤ height e w q ∧ (p ≠ q → height e w p < height e w q) := by
  obtain ⟨hqU, hle⟩ := h.le_region hs hC hp hpq hq
  have hd := ((h.chart.iso C hC ⟨_, h.isOpen_region⟩ (fun x hx => hx.1) _ hp _ hqU).1.1 hle).dist_le
  obtain ⟨k1, k2⟩ := h.height_le hp.2.1.le hqU.2.1.le hd
  exact ⟨hqU, k1, fun hne => k2 fun h0 => hne (e.injOn hp.1 hqU.1 h0)⟩

/-- **The function of a cap is `C^∞` at the regular points**, on or below the surface, with
`df(v) ≥ 0` on the future causal vectors, and `df(v) > 0` in the region if `g′ > 0` on `]0, ∞[`. -/
theorem capFun_smooth [T2Space M] (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hg : ContDiff ℝ ∞ g) (hg0 : ∀ s ≤ 0, g s = 0) (hgm : Monotone g) (hxS : x ∈ S ∪ P) (hxs : x ∉ A.sing) :
    IsSmoothAt A (capFun g e w a ρ β) x ∧ IsNondecAt A (capFun g e w a ρ β) x ∧
      ((∀ s > 0, 0 < deriv g s) → x ∈ capRegion e w a ρ β → IsIncAt A (capFun g e w a ρ β) x) := by
  by_cases hx : x ∈ capBody e w a ρ β
  swap
  · have h0 := h.capFun_eventually_zero (g := g) hx
    exact ⟨(isSmoothAt_const 0).congr h0, (isNondecAt_const 0).congr h0,
      fun _ hxU => absurd (capRegion_subset hxU) hx⟩
  have hev := h.capFun_eventually hs hC hg0 hx hxS
  obtain ⟨Γ, V, i, hsec, hxV, u, N, hN, hu, hw⟩ :=
    h.smooth _ (h.lt_of_mem hs hC hx hxS).1 ⟨x, hx.1, hxs, rfl⟩
  obtain ⟨hxΓ, hΓx⟩ := hsec.chart x hx.1 hxV
  obtain ⟨hu1, hu2⟩ := hu _ (hw _ hxV).1
  have hsp : (Γ x).space = (i (e x).2).coord := by rw [hΓx]; rfl
  have hxV' : ∀ᶠ x' in 𝓝 x, (e x').2 ∈ V :=
    (continuous_snd.continuousAt.comp (e.continuousAt hx.1)).eventually (hsec.isOpen.mem_nhds hxV)
  -- the function read in the sector
  have hread : readIn (capFun g e w a ρ β) Γ =ᶠ[𝓝 (coords (Γ x))] fun p => g (p.1 - u p.2) := by
    filter_upwards [(tendsto_symm hxΓ).eventually (hev.and hxV'),
      (tendsto_mk_coords (Γ x)).eventually (Γ.open_target.mem_nhds (Γ.map_source hxΓ))] with p hp hpt
    obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hp
    have k5 := (hsec.chart _ k1 k4).2
    rw [Γ.right_inv hpt] at k5
    obtain ⟨k6, k7⟩ := AdSCover.ext_iff'.1 k5
    simp only [angle_mk, space_mk] at k6 k7
    show capFun g e w a ρ β _ = _
    rw [k3, height, (hw _ k4).2, ← k6, ← k7]
  have hu1' : ContDiffAt ℝ ∞ u (coords (Γ x)).2 := by
    show ContDiffAt ℝ ∞ u (Γ x).space
    rw [hsp]; exact hu1
  have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × 𝔼 => g (p.1 - u p.2)) (coords (Γ x)) :=
    hg.contDiffAt.comp _ (contDiffAt_fst.sub (hu1'.comp _ contDiffAt_snd))
  have hht : (coords (Γ x)).1 - u (coords (Γ x)).2 = height e w x := by
    show (Γ x).angle - u (Γ x).space = _
    rw [hsp, height, (hw _ hxV).2, hΓx]; rfl
  have hd : ∀ v, fderiv ℝ (readIn (capFun g e w a ρ β) Γ) (coords (Γ x)) v =
      deriv g (height e w x) * (v.1 - fderiv ℝ u (Γ x).space v.2) := fun v => by
    have k1 : HasFDerivAt (fun p : ℝ × 𝔼 => p.1 - u p.2) _ (coords (Γ x)) :=
      hasFDerivAt_fst.sub ((hu1'.differentiableAt infty_ne).hasFDerivAt.comp _ hasFDerivAt_snd)
    have k2 := ((hg.differentiable infty_ne ((coords (Γ x)).1 - u (coords (Γ x)).2)).hasDerivAt).comp_hasFDerivAt
      (coords (Γ x)) k1
    rw [hread.fderiv_eq, show (fun p : ℝ × 𝔼 => g (p.1 - u p.2)) = g ∘ fun p : ℝ × 𝔼 => p.1 - u p.2 from rfl,
      k2.fderiv, hht]
    rfl
  have hpos : ∀ v, IsFutureCausal (Γ x).space v → v ≠ 0 → 0 < v.1 - fderiv ℝ u (Γ x).space v.2 :=
    fun v hv h0 => sub_pos.2 (hv.lt h0 (by rw [hsp]; exact hu2))
  obtain ⟨r1, r2, r3⟩ := of_chart hsec.isIso hxΓ (hsm.congr_of_eventuallyEq hread)
  refine ⟨r1, r2 fun v hv => ?_, fun hg1 hxU => r3 fun v hv h0 => ?_⟩
  · rw [hd]
    by_cases h0 : v = 0
    · rw [h0]; simp
    · exact mul_nonneg (hgm.deriv_nonneg) (hpos v hv h0).le
  · rw [hd]
    exact mul_pos (hg1 _ (sub_pos.2 hxU.2.2.1)) (hpos v hv h0)

/-- The function of a cap is continuous at the points on or below the surface, lines included. -/
theorem continuousAt_capFun [T2Space M] (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality)
    (hg : Continuous g) (hg0 : ∀ s ≤ 0, g s = 0) (hxS : x ∈ S ∪ P) :
    ContinuousAt (capFun g e w a ρ β) x := by
  by_cases hx : x ∈ capBody e w a ρ β
  · refine ContinuousAt.congr ?_ ((h.capFun_eventually hs hC hg0 hx hxS).mono fun x' hx' => hx'.2.2.symm)
    have hc := e.continuousAt hx.1
    have hw : ContinuousAt w (e x).2 := h.continuousOn.continuousAt
      (mem_of_superset (isOpen_ball.mem_nhds (h.lt_of_mem hs hC hx hxS).1) ball_subset_closedBall)
    exact hg.continuousAt.comp ((continuous_fst.continuousAt.comp hc).sub
      (hw.comp (f := fun x' => (e x').2) (continuous_snd.continuousAt.comp hc)))
  · exact continuousAt_const.congr ((h.capFun_eventually_zero hx).mono fun x' hx' => hx'.symm)

end IsCap

omit [Causal.GeodesicSpace X] in
theorem capFun_of_notMem (hx : x ∉ capRegion e w a ρ β) : capFun g e w a ρ β x = 0 := if_neg hx

omit [Causal.GeodesicSpace X] in
theorem capFun_of_mem (hx : x ∈ capRegion e w a ρ β) : capFun g e w a ρ β x = g (height e w x) := if_pos hx

omit [Causal.GeodesicSpace X] in
theorem capFun_nonneg (hg0 : ∀ s ≤ 0, g s = 0) (hgm : Monotone g) (x : M) : 0 ≤ capFun g e w a ρ β x := by
  by_cases hx : x ∈ capRegion e w a ρ β
  · rw [capFun_of_mem hx, ← hg0 0 le_rfl]
    exact hgm (sub_pos.2 hx.2.2.1).le
  · rw [capFun_of_notMem hx]

/-- **It does not decrease** along the causal curves of the past of the surface. -/
theorem IsCap.capFun_mono [T2Space M] (h : IsCap A F e a₀ ν w₀ w a ρ β) (hs : IsSided C S P F)
    (hC : C.toPrecausality = A.precausality) (hg0 : ∀ s ≤ 0, g s = 0) (hgm : Monotone g)
    (hpq : C.le ⊤ p q) (hq : q ∈ S ∪ P) : capFun g e w a ρ β p ≤ capFun g e w a ρ β q := by
  by_cases hp : p ∈ capRegion e w a ρ β
  · obtain ⟨hqU, hle, -⟩ := h.height_lt hs hC hp hpq hq
    rw [capFun_of_mem hp, capFun_of_mem hqU]
    exact hgm hle
  · rw [capFun_of_notMem hp]; exact capFun_nonneg hg0 hgm q

end Cap

/-! ## 3. Radial caps -/

section Radial

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F S₀ P₀ F₀ : Set M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
  {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {G : ℝ → ℝ} {z : M} {ρ β : ℝ}

/-- **A radial cap at `z` under a surface of future side `F`**: in a static chart `e` at `z`, `a` the foot of
`z`, the graph `w = G(d(·, a))` over the ball of radius `ρ`, `G` of class `C^∞`, flat near `0`, `|G′| < 1`.
It passes under `z`; over the edge `d(y, a) = ρ` it is in `F`; the chart contains what is above it up to a
ceiling `t = β`, which is in `F` and above `z`. `centre`: the radial graphs about `a` are `C^∞` off the lines
over this ball, which holds for every `ρ` if `z` is on a line, for `ρ` small if not. -/
structure IsRadialCap (A : SingularKStructure (-1) M) (F : Set M) (e : OpenPartialHomeomorph M (ℝ × X))
    (a₀ : X) (ν : X → ℝ) (w₀ : 𝔼) (G : ℝ → ℝ) (z : M) (ρ β : ℝ) : Prop where
  chart : IsStaticChart A e a₀ ν w₀
  mem_source : z ∈ e.source
  radius_pos : 0 < ρ
  compact : IsCompact (closedBall (e z).2 ρ)
  centre : IsCapCentre A e ν w₀ (e z).2 ρ
  contDiff : ContDiff ℝ ∞ G
  flat : ∀ᶠ s in 𝓝 0, G s = G 0
  slope : ∀ s, |deriv G s| < 1
  below : G 0 < (e z).1
  lt_ceiling : (e z).1 < β
  target : ∀ y ∈ closedBall (e z).2 ρ, ∀ t ∈ Icc (G (dist y (e z).2)) β, (t, y) ∈ e.target
  top : ∀ y ∈ closedBall (e z).2 ρ, G (dist y (e z).2) ≤ β → e.symm (β, y) ∈ F
  edge : ∀ y, dist y (e z).2 = ρ → G ρ ≤ β → e.symm (G ρ, y) ∈ F

omit [Causal.GeodesicSpace X] in
theorem radial_strict (hG : ContDiff ℝ ∞ G) (hG' : ∀ s, |deriv G s| < 1) {a y y' : X} (hne : y ≠ y') :
    |G (dist y a) - G (dist y' a)| < dist y y' := by
  refine abs_comp_dist_sub_lt (R := max (dist y a) (dist y' a) + 1) hG.continuous.continuousOn
    (fun s _ => ⟨hG.differentiable infty_ne s, hG' s⟩) ?_ ?_ hne
  · rw [mem_ball]; linarith [le_max_left (dist y a) (dist y' a)]
  · rw [mem_ball]; linarith [le_max_right (dist y a) (dist y' a)]

theorem IsRadialCap.isCap (h : IsRadialCap A F e a₀ ν w₀ G z ρ β) :
    IsCap A F e a₀ ν w₀ (fun y => G (dist y (e z).2)) (e z).2 ρ β where
  chart := h.chart
  compact := h.compact
  strict _ _ _ _ hne := radial_strict h.contDiff h.slope hne
  smooth y hy hr := h.centre G h.contDiff h.flat h.slope y hy hr
  target := h.target
  top := h.top
  edge y hy hle := by simp only [hy] at hle ⊢; exact h.edge y hy hle

theorem IsRadialCap.mem_region (h : IsRadialCap A F e a₀ ν w₀ G z ρ β) :
    z ∈ capRegion e (fun y => G (dist y (e z).2)) (e z).2 ρ β :=
  ⟨h.mem_source, by rw [dist_self]; exact h.radius_pos, by simp only [dist_self]; exact h.below, h.lt_ceiling⟩

/-- **A radial cap at `z` can be raised above a surface which is in the past of `z`**: the `C^∞` maximum
with a cone of slope near `1` whose vertex is just under `z`. -/
theorem IsRadialCap.exists_isCap (h : IsRadialCap A F e a₀ ν w₀ G z ρ β) (hs : IsSided C S P F)
    (hC : C.toPrecausality = A.precausality) (hs₀ : IsSided C S₀ P₀ F₀) (hz : z ∈ F₀) :
    ∃ w : X → ℝ, IsCap A F e a₀ ν w₀ w (e z).2 ρ β ∧ z ∈ capRegion e w (e z).2 ρ β ∧
      capRegion e w (e z).2 ρ β ⊆ F₀ := by
  set a := (e z).2 with ha
  have hcap := h.isCap
  have hm := h.radius_pos
  -- a point `(t₁, a)` under `z`, in `F₀`
  obtain ⟨t₁, ht₁, ht₁z, ht₁F⟩ : ∃ t₁, G 0 < t₁ ∧ t₁ < (e z).1 ∧ e.symm (t₁, a) ∈ F₀ := by
    have h1 : Tendsto (fun t : ℝ => e.symm (t, a)) (𝓝 (e z).1) (𝓝 z) := by
      have h2 := e.continuousAt_symm (e.map_source h.mem_source)
      rw [ContinuousAt, e.left_inv h.mem_source] at h2
      exact h2.comp ((by fun_prop : Continuous fun t : ℝ => (t, a)).tendsto (e z).1)
    have h3 := (h1.eventually (hs₀.isOpen_future.mem_nhds hz)).filter_mono (nhdsWithin_le_nhds (s := Iio (e z).1))
    obtain ⟨t, k1, k2, k3⟩ := (h3.and ((Ioo_mem_nhdsLT h.below))).exists
    exact ⟨t, k2, k3, k1⟩
  set δ := ((e z).1 - t₁) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨q, hq0, hq1, hqρ⟩ : ∃ q : ℝ, 0 < q ∧ q ≤ 1 / 2 ∧ q * ρ ≤ δ / 2 :=
    ⟨min (1 / 2) (δ / (2 * ρ)), lt_min (by norm_num) (by positivity), min_le_left _ _, by
      calc _ ≤ δ / (2 * ρ) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hm.le
        _ = δ / 2 := by field_simp⟩
  set r := δ / 4 with hr
  have hr0 : 0 < r := by positivity
  set G' : ℝ → ℝ := fun s => t₁ + δ + (1 - q) * smoothPos r (s - 2 * r) with hG'
  have hder : ∀ s, HasDerivAt G' ((1 - q) * smoothWeight r (s - 2 * r)) s := fun s => by
    have h1 := (hasDerivAt_smoothPos r (s - 2 * r)).comp_sub_const s (2 * r)
    exact (h1.const_mul (1 - q)).const_add (t₁ + δ)
  have hG'c : ContDiff ℝ ∞ G' := contDiff_const.add (contDiff_const.mul
      ((contDiff_smoothPos r).comp (contDiff_id.sub contDiff_const)))
  have hG'0 : G' 0 = t₁ + δ := by
    simp only [hG']; rw [smoothPos_of_le hr0 (by linarith)]; ring
  have hG'f : ∀ᶠ s in 𝓝 0, G' s = G' 0 := by
    filter_upwards [gt_mem_nhds hr0] with s hs'
    rw [hG'0]; simp only [hG']; rw [smoothPos_of_le hr0 (by linarith)]; ring
  have hG's : ∀ s, |deriv G' s| < 1 := fun s => by
    have h1 := smoothWeight_mem r (s - 2 * r)
    rw [(hder s).deriv, abs_of_nonneg (mul_nonneg (by linarith) h1.1)]
    nlinarith [h1.1, h1.2]
  have hG'b : ∀ s, s ≤ ρ → t₁ + s ≤ G' s := fun s hs' => by
    have h1 := (le_max_left _ _).trans (smoothPos_mem hr0 (s - 2 * r)).1
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - q by linarith)
    have h3 := mul_le_mul_of_nonneg_left hs' hq0.le
    simp only [hG']
    nlinarith
  set η := δ / 2 with hη
  have hη0 : 0 < η := by positivity
  set w : X → ℝ := fun y => smax η (G (dist y a)) (G' (dist y a)) with hw
  have hw1 : ∀ y, G (dist y a) ≤ w y := fun y => (le_max_left _ _).trans (smax_mem hη0 _ _).1
  have hw2 : ∀ y, G' (dist y a) ≤ w y := fun y => (le_max_right _ _).trans (smax_mem hη0 _ _).1
  have hwa : w a < (e z).1 := by
    refine (smax_mem hη0 _ _).2.trans_lt ?_
    rw [dist_self, hG'0, max_eq_right (by linarith)]
    linarith
  refine ⟨w, ⟨h.chart, h.compact, fun y _ y' _ hne => abs_smax_sub_lt (f := fun y => G (dist y a))
    (g := fun y => G' (dist y a)) (radial_strict h.contDiff h.slope hne) (radial_strict hG'c hG's hne),
    fun y hy hreg => ?_, fun y hy t ht => h.target y hy t ⟨(hw1 y).trans ht.1, ht.2⟩,
    fun y hy hle => h.top y hy ((hw1 y).trans hle), fun y hy hle => ?_⟩,
    ⟨h.mem_source, by rw [← ha, dist_self]; exact hm, hwa, h.lt_ceiling⟩, ?_⟩
  · have k1 := h.centre G h.contDiff h.flat h.slope y hy hreg
    have k2 := h.centre G' hG'c hG'f hG's y hy hreg
    obtain ⟨z', hz', -, rfl⟩ := hreg
    exact HasSmoothSlope.smax hz' k1 k2
  · exact hcap.mem_future hs hC hy.le le_rfl (hw1 y) hle (hcap.edge y hy ((hw1 y).trans hle))
  · rintro x ⟨hxe, hxρ, hxw, hxβ⟩
    set y := (e x).2 with hy
    set t := (e x).1 with ht
    have hd : t₁ + dist y a ≤ t := (hG'b _ hxρ.le).trans ((hw2 y).trans hxw.le)
    have hxeq : e.symm (t, y) = x := e.left_inv hxe
    rcases (show t₁ ≤ t by linarith [dist_nonneg (x := y) (y := a)]).eq_or_lt with h0 | h0
    · have h1 : y = a := dist_le_zero.1 (by linarith)
      rw [← hxeq, ← h0, h1]; exact ht₁F
    -- the segment from `(t₁, a)` to `(t, y)` is above the first cap
    obtain ⟨γ, g1, g2, hγ⟩ := Causal.exists_lipOn_segment (X := X) (p := (t₁, a)) (q := (t, y)) h0
    simp only at g1 g2 hγ
    have hK : dist a y / (t - t₁) ≤ 1 := (div_le_one (sub_pos.2 h0)).2 (by rw [dist_comm]; linarith)
    have hmem : ∀ τ ∈ Icc t₁ t, (τ, γ τ) ∈ e.target := fun τ hτ => by
      have k1 := hγ τ hτ t₁ ⟨le_rfl, h0.le⟩
      rw [g1, abs_of_nonneg (by linarith [hτ.1])] at k1
      have k0 : 0 ≤ dist a y / (t - t₁) := div_nonneg dist_nonneg (by linarith)
      have k2 : dist (γ τ) a ≤ τ - t₁ := k1.trans (mul_le_of_le_one_left (by linarith [hτ.1]) hK)
      have k3 : dist (γ τ) a ≤ ρ := by
        have k4 : dist a y / (t - t₁) * (τ - t₁) ≤ dist a y / (t - t₁) * (t - t₁) :=
          mul_le_mul_of_nonneg_left (by linarith [hτ.2]) k0
        rw [div_mul_cancel₀ _ (by linarith)] at k4
        rw [dist_comm a y] at k4 k1
        exact (k1.trans k4).trans hxρ.le
      refine h.target _ k3 τ ⟨?_, hτ.2.trans hxβ.le⟩
      by_cases h1 : γ τ = a
      · rw [← ha, h1, dist_self]; linarith [hτ.1]
      · have k5 := (abs_lt.1 (radial_strict h.contDiff h.slope (a := a) h1)).2
        rw [dist_self] at k5
        rw [← ha]; linarith
    have hle : C.le (Causal.chartSource e) (e.symm (t₁, a)) x := by
      have m1 := hmem t₁ ⟨le_rfl, h0.le⟩
      rw [g1] at m1
      refine (h.chart.iso C hC _ le_rfl _ (e.map_target m1) _ hxe).1.2 ?_
      rw [e.right_inv m1]
      refine ⟨h0.le, γ, g1, g2, ⟨hγ.mono hK, fun τ hτ => ?_⟩⟩
      exact ⟨e.symm (τ, γ τ), ⟨e.map_target (hmem τ hτ), e.map_target (hmem τ hτ)⟩, e.right_inv (hmem τ hτ)⟩
    rcases hs₀.future _ _ (C.le_mono le_top hle) (Or.inr ht₁F) with h1 | h1
    · rw [h1]; exact ht₁F
    · exact h1

/-- **There is a radial cap at every point `z` of a strict graph `L`**, in any neighbourhood of `z`, in one
static chart: it is a cap under every surface whose future contains a compact set `N` of the future of `L`. -/
theorem exists_isRadialCap_of_chart [LocallyCompactSpace X] {L : Set M} (hs : IsSided C L P F)
    (hC : C.toPrecausality = A.precausality) (hchart : IsStaticChart A e a₀ ν w₀) (hz : z ∈ e.source)
    (hcap : ∃ ρ > 0, IsCapCentre A e ν w₀ (e z).2 ρ) (hzL : z ∈ L) {W : Set M} (hW : W ∈ 𝓝 z) :
    ∃ (G : ℝ → ℝ) (ρ β : ℝ) (N : Set M), IsCompact N ∧ N ⊆ F ∧
      capRegion e (fun y => G (dist y (e z).2)) (e z).2 ρ β ⊆ W ∧
      ∀ F', N ⊆ F' → IsRadialCap A F' e a₀ ν w₀ G z ρ β := by
  obtain ⟨f, ρ₁, hgr⟩ := exists_isGraphAt_of_isSided hs (hchart.iso C hC) hz hzL
  obtain ⟨ρ₀, hρ₀, hcen⟩ := hcap
  obtain ⟨ρ₂, hρ₂, hKc⟩ := Metric.exists_isCompact_closedBall (e z).2
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (e z) := by
    have := e.continuousAt_symm (e.map_source hz)
    rw [ContinuousAt, e.left_inv hz] at this
    exact this hW
  obtain ⟨ρ₃, hρ₃, hWb⟩ := Metric.mem_nhds_iff.1 hW'
  set c := e z with hc
  obtain ⟨r, hr, hr0, hr1, hr2, hr3⟩ : ∃ r > 0, r ≤ ρ₀ ∧ 3 * r ≤ ρ₁ ∧ r ≤ ρ₂ ∧ 3 * r ≤ ρ₃ := by
    refine ⟨min (min ρ₀ (ρ₁ / 3)) (min ρ₂ (ρ₃ / 3)), lt_min (lt_min hρ₀ (by linarith [hgr.1]))
      (lt_min hρ₂ (by linarith)), ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith [(min_le_left (min ρ₀ (ρ₁ / 3)) (min ρ₂ (ρ₃ / 3))).trans (min_le_right _ _)]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (min ρ₀ (ρ₁ / 3)) (min ρ₂ (ρ₃ / 3))).trans (min_le_right _ _)]
  have hK : IsCompact (closedBall c.2 r) :=
    hKc.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr2)
  have hfc : c.1 = f c.2 := (hgr.2.2.1 _ (mem_ball_self hgr.1)).1 (by rw [e.left_inv hz]; exact hzL)
  have hfK : ∀ y ∈ closedBall c.2 r, ∀ y' ∈ closedBall c.2 r, y ≠ y' → |f y - f y'| < dist y y' :=
    fun y hy y' hy' => hgr.2.2.2 y (closedBall_subset_ball (by linarith) hy) y'
      (closedBall_subset_ball (by linarith) hy')
  have hfd : ∀ y ∈ closedBall c.2 r, |f y - c.1| ≤ r := fun y hy => by
    by_cases h : y = c.2
    · rw [h, ← hfc, sub_self, abs_zero]; exact hr.le
    · have := hfK y hy _ (mem_closedBall_self hr.le) h
      rw [← hfc] at this
      exact this.le.trans hy
  -- the cap, in the reversed time
  obtain ⟨H, H1, H2, H3, H4, H5, μ, hμ, H6⟩ := SmoothGraph.exists_cap (f := fun y => -f y) hK
    (fun y hy y' hy' hne => by
      rw [neg_sub_neg, abs_sub_comm]; exact hfK y hy y' hy' hne) (mem_closedBall_self hr.le) hr hr
  have hstr : ∀ s, |deriv (fun s => -H s) s| < 1 := fun s => by rw [deriv.fun_neg, abs_neg]; exact H3 s
  have hGc : ContDiff ℝ ∞ fun s => -H s := H1.neg
  have hlow : ∀ y ∈ closedBall c.2 r, c.1 - 2 * r ≤ -H (dist y c.2) := fun y hy => by
    linarith [H5 y hy, (abs_le.1 (hfd y hy)).1]
  have hup : ∀ y ∈ closedBall c.2 r, -H (dist y c.2) < c.1 + r := fun y hy => by
    by_cases h : y = c.2
    · rw [h, dist_self]; linarith
    · have k1 := (abs_lt.1 (radial_strict hGc hstr (a := c.2) h)).2
      rw [dist_self] at k1
      have k2 : dist y c.2 ≤ r := hy
      linarith
  have hin : ∀ y ∈ closedBall c.2 r, ∀ t, c.1 - 2 * r ≤ t → t ≤ c.1 + 2 * r → (t, y) ∈ ball c (3 * r) :=
    fun y hy t h1 h2 => mem_ball_iff.2 ⟨by rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith,
      closedBall_subset_ball (by linarith) hy⟩
  have hb1 : ball c (3 * r) ⊆ ball c ρ₁ := ball_subset_ball hr1
  have hb3 : ball c (3 * r) ⊆ e.target := hb1.trans hgr.2.1
  have hF : ∀ y ∈ closedBall c.2 r, ∀ t, c.1 - 2 * r ≤ t → t ≤ c.1 + 2 * r → f y < t → e.symm (t, y) ∈ F :=
    fun y hy t h1 h2 h3 => by
      obtain ⟨k1, k2, -⟩ := lt_graph hchart hC hgr hz hzL (hb1 (hin y hy t h1 h2))
      exact hs.mem_future_of_lt (k2 h3) (Or.inl k1)
  have hsph : IsCompact (sphere c.2 r) := hK.of_isClosed_subset isClosed_sphere sphere_subset_closedBall
  set N : Set M := (fun y => e.symm (c.1 + 2 * r, y)) '' closedBall c.2 r ∪
    (fun y => e.symm (-H r, y)) '' sphere c.2 r with hN
  have hedge : ∀ y ∈ sphere c.2 r, c.1 - 2 * r ≤ -H r ∧ -H r ≤ c.1 + 2 * r ∧ f y < -H r := fun y hy => by
    have hy' := sphere_subset_closedBall hy
    have hyr : dist y c.2 = r := hy
    have k1 := hlow y hy'
    have k2 := hup y hy'
    have k3 := H6 y hy' hyr.ge
    rw [hyr] at k1 k2 k3
    exact ⟨k1, by linarith, by linarith⟩
  refine ⟨fun s => -H s, r, c.1 + 2 * r, N, ?_, ?_, ?_, fun F' hNF => ⟨hchart, hz, hr, hK, ?_, hGc, ?_, hstr, ?_, ?_,
    ?_, fun y hy _ => ?_, fun y hy _ => ?_⟩⟩
  · refine IsCompact.union (hK.image_of_continuousOn (e.continuousOn_symm.comp (by fun_prop) fun y hy => ?_))
      (hsph.image_of_continuousOn (e.continuousOn_symm.comp (by fun_prop) fun y hy => ?_))
    · exact hb3 (hin y hy _ (by linarith) le_rfl)
    · exact hb3 (hin y (sphere_subset_closedBall hy) _ (hedge y hy).1 (hedge y hy).2.1)
  · rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact hF y hy _ (by linarith) le_rfl (by linarith [(abs_le.1 (hfd y hy)).2])
    · exact hF y (sphere_subset_closedBall hy) _ (hedge y hy).1 (hedge y hy).2.1 (hedge y hy).2.2
  · rintro x ⟨k1, k2, k3, k4⟩
    have k5 := hWb (ball_subset_ball hr3 (hin _ k2.le _ ((hlow _ k2.le).trans k3.le) k4.le))
    have k6 : e.symm (e x) ∈ W := k5
    rwa [e.left_inv k1] at k6
  · exact fun G' g1 g2 g3 y hy => hcen G' g1 g2 g3 y (hy.trans_le hr0)
  · filter_upwards [H2] with s hs'
    rw [hs']
  · show -H 0 < c.1
    linarith
  · show c.1 < c.1 + 2 * r
    linarith
  · exact fun y hy t ht => hb3 (hin y hy t ((hlow y hy).trans ht.1) ht.2)
  · exact hNF (Or.inl ⟨y, hy, rfl⟩)
  · exact hNF (Or.inr ⟨y, hy, rfl⟩)

/-- **There is a radial cap at every point of a Cauchy surface**, rough or not, on a line or not. -/
theorem exists_isRadialCap (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) {L : Set M}
    (hs : IsSided C L P F) (hzL : z ∈ L) {W : Set M} (hW : W ∈ 𝓝 z) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (e : OpenPartialHomeomorph M (ℝ × X))
      (a₀ : X) (ν : X → ℝ) (w₀ : 𝔼) (G : ℝ → ℝ) (ρ β : ℝ) (N : Set M), IsCompact N ∧ N ⊆ F ∧
      capRegion e (fun y => G (dist y (e z).2)) (e z).2 ρ β ⊆ W ∧
      ∀ F', N ⊆ F' → IsRadialCap A F' e a₀ ν w₀ G z ρ β := by
  by_cases hx : z ∈ A.sing
  · obtain ⟨α, _, e, hxe, -, hchart, hap, -⟩ := exists_isStaticChart_singular hA hx
    exact ⟨_, _, _, e, _, _, _, exists_isRadialCap_of_chart hs hC hchart hxe
      ⟨1, one_pos, by rw [(hap z hxe).2 hx]; exact isCapCentre_apex hchart hap 1⟩ hzL hW⟩
  · obtain ⟨e, ν, w₀, hxe, hchart, hreg⟩ := exists_isStaticChart_regular hx
    obtain ⟨ρ, h1, -, h2⟩ := exists_isCapCentre_regular hchart ⟨z, hxe, hreg hxe, rfl⟩ univ_mem
    exact ⟨_, _, _, e, _, ν, w₀, exists_isRadialCap_of_chart hs hC hchart hxe ⟨ρ, h1, h2⟩ hzL hW⟩

/-- **The points just under `z`** have the same radial cap. -/
theorem IsRadialCap.eventually (h : IsRadialCap A F e a₀ ν w₀ G z ρ β) (hC : C.toPrecausality = A.precausality) :
    Tendsto (fun t => e.symm (t, (e z).2)) (𝓝[<] (e z).1) (𝓝 z) ∧
      ∀ᶠ t in 𝓝[<] (e z).1, IsRadialCap A F e a₀ ν w₀ G (e.symm (t, (e z).2)) ρ β ∧
        C.lt ⊤ (e.symm (t, (e z).2)) z ∧ (e.symm (t, (e z).2) ∈ A.sing ↔ z ∈ A.sing) := by
  have h2 := e.continuousAt_symm (e.map_source h.mem_source)
  rw [ContinuousAt, e.left_inv h.mem_source] at h2
  refine ⟨(h2.comp ((by fun_prop : Continuous fun t : ℝ => (t, (e z).2)).tendsto (e z).1)).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [Ioo_mem_nhdsLT h.below] with t ht
  have hmem : ∀ τ ∈ Icc t (e z).1, (τ, (e z).2) ∈ e.target := fun τ hτ =>
    h.target _ (mem_closedBall_self h.radius_pos.le) τ
      ⟨by rw [dist_self]; linarith [hτ.1, ht.1], hτ.2.trans h.lt_ceiling.le⟩
  have ht' := hmem t ⟨le_rfl, ht.2.le⟩
  have he : e (e.symm (t, (e z).2)) = (t, (e z).2) := e.right_inv ht'
  have hsrc := e.map_target ht'
  have h2 : (e (e.symm (t, (e z).2))).2 = (e z).2 := by rw [he]
  refine ⟨⟨h.chart, hsrc, h.radius_pos, by rw [h2]; exact h.compact, by rw [h2]; exact h.centre, h.contDiff,
    h.flat, h.slope, by rw [he]; exact ht.1, by rw [he]; exact ht.2.trans h.lt_ceiling,
    by rw [h2]; exact h.target, by rw [h2]; exact h.top, by rw [h2]; exact h.edge⟩, ?_,
    h.chart.mem_sing _ hsrc _ h.mem_source h2, h.chart.mem_sing _ h.mem_source _ hsrc h2.symm⟩
  have := lt_of_vertical h.chart hC (e z).2 ht.2 hmem
  rwa [show e.symm ((e z).1, (e z).2) = z from e.left_inv h.mem_source] at this

end Radial

/-! ## 4. The profiles, and the functions that increase under a surface -/

section Rising

theorem deriv_expNegInvGlue_pos {s : ℝ} (hs : 0 < s) : 0 < deriv expNegInvGlue s := by
  have h1 : expNegInvGlue =ᶠ[𝓝 s] fun s => Real.exp (-s⁻¹) := by
    filter_upwards [lt_mem_nhds hs] with t ht
    rw [expNegInvGlue, if_neg (not_le.2 ht)]
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s⁻¹)) (Real.exp (-s⁻¹) * (- -(s ^ 2)⁻¹)) s :=
    (hasDerivAt_inv hs.ne').neg.exp
  rw [h1.deriv_eq, h2.deriv, neg_neg]
  positivity

theorem contDiff_expNegInvGlue : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff

theorem deriv_smoothTransition_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < deriv Real.smoothTransition s := by
  have hd : ∀ t, HasDerivAt expNegInvGlue (deriv expNegInvGlue t) t := fun t =>
    (contDiff_expNegInvGlue.differentiable infty_ne t).hasDerivAt
  have h2 : HasDerivAt (fun t => expNegInvGlue (1 - t)) (-deriv expNegInvGlue (1 - s)) s := by
    simpa using (hd (1 - s)).comp_const_sub 1 s
  have h3 := (hd s).div ((hd s).add h2) (Real.smoothTransition.pos_denom s).ne'
  have h4 : deriv Real.smoothTransition s = _ := h3.deriv
  rw [h4]
  refine div_pos ?_ (pow_pos (Real.smoothTransition.pos_denom s) 2)
  have k1 := deriv_expNegInvGlue_pos h0
  have k2 := deriv_expNegInvGlue_pos (sub_pos.2 h1)
  have k3 := expNegInvGlue.pos_of_pos h0
  have k4 := expNegInvGlue.pos_of_pos (sub_pos.2 h1)
  simp only [Pi.add_apply]
  nlinarith [mul_pos k1 k4, mul_pos k3 k2]

theorem smoothTransition_strictMonoOn : StrictMonoOn Real.smoothTransition (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn fun s hs => by
    rw [interior_Icc] at hs; exact deriv_smoothTransition_pos hs.1 hs.2

theorem smoothTransition_monotone : Monotone Real.smoothTransition := fun s t hst => by
  rcases le_or_gt s 0 with h0 | h0
  · rw [Real.smoothTransition.zero_of_nonpos h0]; exact Real.smoothTransition.nonneg _
  rcases le_or_gt 1 t with h1 | h1
  · rw [Real.smoothTransition.one_of_one_le h1]; exact Real.smoothTransition.le_one _
  · exact smoothTransition_strictMonoOn.monotoneOn ⟨h0.le, hst.trans h1.le⟩ ⟨h0.le.trans hst, h1.le⟩ hst

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F : Set M}

/-- **A function that increases under a surface**: `≥ 0`, positive exactly on `U`; on the set `J` of the points
on or below the surface it is continuous, `C^∞` at the regular points with `df(v) ≥ 0` for `v` future causal, and
it does not decrease along the causal curves. -/
structure IsRising (A : SingularKStructure (-1) M) (C : Causal.Causality M) (J U : Set M) (f : M → ℝ) :
    Prop where
  zero : ∀ x ∉ U, f x = 0
  pos : ∀ x ∈ U, 0 < f x
  cont : ∀ x ∈ J, ContinuousAt f x
  smooth : ∀ x ∈ J, x ∉ A.sing → IsSmoothAt A f x ∧ IsNondecAt A f x
  mono : ∀ p q, C.le ⊤ p q → q ∈ J → f p ≤ f q

theorem IsRising.nonneg {J U : Set M} {f : M → ℝ} (h : IsRising A C J U f) (x : M) : 0 ≤ f x := by
  by_cases hx : x ∈ U
  · exact (h.pos x hx).le
  · exact (h.zero x hx).ge

theorem IsRising.const_mul {J U : Set M} {f : M → ℝ} (h : IsRising A C J U f) {k : ℝ} (hk : 0 < k) :
    IsRising A C J U fun x => k * f x where
  zero x hx := by simp only [h.zero x hx, mul_zero]
  pos x hx := mul_pos hk (h.pos x hx)
  cont x hx := continuousAt_const.mul (h.cont x hx)
  smooth x hx hs := by
    obtain ⟨h1, h2⟩ := h.smooth x hx hs
    obtain ⟨k1, k2, -⟩ := h1.comp (ψ := fun s => k * s) (contDiff_const.mul contDiff_id)
    refine ⟨k1, k2 ?_ h2⟩
    rw [deriv_const_mul_field, deriv_id'', mul_one]; exact hk.le
  mono p q hpq hq := mul_le_mul_of_nonneg_left (h.mono p q hpq hq) hk.le

/-- A cap gives such a function. -/
theorem IsCap.isRising [T2Space M] {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ a : X} {ν : X → ℝ} {w₀ : 𝔼} {w : X → ℝ} {ρ β : ℝ}
    (h : IsCap A F e a₀ ν w₀ w a ρ β) (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality) :
    IsRising A C (S ∪ P) (capRegion e w a ρ β) (capFun expNegInvGlue e w a ρ β) where
  zero _ hx := capFun_of_notMem hx
  pos x hx := by rw [capFun_of_mem hx]; exact expNegInvGlue.pos_of_pos (sub_pos.2 hx.2.2.1)
  cont _ hx := h.continuousAt_capFun hs hC contDiff_expNegInvGlue.continuous
    (fun _ => expNegInvGlue.zero_of_nonpos) hx
  smooth _ hx hxs := by
    obtain ⟨h1, h2, -⟩ := h.capFun_smooth hs hC contDiff_expNegInvGlue (fun _ => expNegInvGlue.zero_of_nonpos)
      expNegInvGlue.monotone hx hxs
    exact ⟨h1, h2⟩
  mono _ _ hpq hq := h.capFun_mono hs hC (fun _ => expNegInvGlue.zero_of_nonpos) expNegInvGlue.monotone hpq hq

/-- **Locally finite sums** of such functions. -/
theorem IsRising.finsum {ι : Type*} {J : Set M} {U : ι → Set M} {f : ι → M → ℝ} (hU : LocallyFinite U)
    (h : ∀ i, IsRising A C J (U i) (f i)) : IsRising A C J (⋃ i, U i) fun x => ∑ᶠ i, f i x := by
  have hsupp : ∀ x, (Function.support fun i => f i x) ⊆ {i | x ∈ U i} := fun x i hi => by
    by_contra hn; exact hi ((h i).zero x hn)
  have hev : ∀ x, ∃ s : Finset ι, ∀ᶠ y in 𝓝 x, ∑ᶠ i, f i y = ∑ i ∈ s, f i y := fun x => by
    obtain ⟨V, hV, hfin⟩ := hU x
    refine ⟨hfin.toFinset, ?_⟩
    filter_upwards [hV] with y hy
    exact finsum_eq_sum_of_support_subset _ fun i hi =>
      hfin.mem_toFinset.2 ⟨y, hsupp y hi, hy⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hxs => ?_, fun p q hpq hq => ?_⟩
  · exact finsum_eq_zero_of_forall_eq_zero fun i => (h i).zero x fun hi => hx (mem_iUnion.2 ⟨i, hi⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact finsum_pos (fun i => (h i).nonneg x) ⟨i, (h i).pos x hi⟩ ((hU.point_finite x).subset (hsupp x))
  · obtain ⟨s, hs⟩ := hev x
    refine ContinuousAt.congr ?_ (hs.mono fun y hy => hy.symm)
    exact tendsto_finsetSum s fun i _ => (h i).cont x hx
  · obtain ⟨s, hs⟩ := hev x
    obtain ⟨h1, h2⟩ := isSmoothAt_sum s fun i _ => (h i).smooth x hx hxs
    exact ⟨h1.congr hs, h2.congr hs⟩
  · classical
    have hp := hU.point_finite p
    have hq' := hU.point_finite q
    show ∑ᶠ i, f i p ≤ ∑ᶠ i, f i q
    rw [finsum_eq_sum_of_support_subset (s := hp.toFinset ∪ hq'.toFinset) _ fun i hi => by
        simpa using Or.inl (hsupp p hi),
      finsum_eq_sum_of_support_subset (s := hp.toFinset ∪ hq'.toFinset) _ fun i hi => by
        simpa using Or.inr (hsupp q hi)]
    exact Finset.sum_le_sum fun i _ => (h i).mono p q hpq hq

/-- **Caps all along a Cauchy surface.** In every open `O ⊇ S` there is a function that increases under `S`,
is `0` off `O` and `≥ 2` on `S`: a locally finite sum of caps. -/
theorem exists_rising [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F) (hcl : IsClosed S) {O : Set M}
    (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ (U : Set M) (f : M → ℝ), IsRising A C (S ∪ P) U f ∧ U ⊆ O ∧ ∀ x ∈ S, 2 ≤ f x := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  -- the regions of the caps are a basis at each point of `S`
  let R : Set M → Prop := fun U => IsOpen U ∧ (∃ K, IsCompact K ∧ U ⊆ K) ∧ ∃ f, IsRising A C (S ∪ P) U f
  have hbas : ∀ x ∈ S, (𝓝 x).HasBasis (fun U : Set M => (x ∈ U ∧ R U) ∧ U ⊆ O) id := by
    refine fun x hx => ⟨fun W => ⟨fun hW => ?_, fun ⟨U, ⟨⟨h1, h2⟩, _⟩, h3⟩ => mem_of_superset (h2.1.mem_nhds h1) h3⟩⟩
    obtain ⟨X, _, _, e, a₀, ν, w₀, G, ρ, β, N, -, hNF, hreg, hcap⟩ :=
      exists_isRadialCap hA hC hs hx (inter_mem hW (hO.mem_nhds (hSO hx)))
    have h := hcap F hNF
    exact ⟨_, ⟨⟨h.mem_region, h.isCap.isOpen_region, ⟨_, h.isCap.isCompact_body, capRegion_subset⟩, _,
      h.isCap.isRising hs hC⟩, hreg.trans inter_subset_right⟩, hreg.trans inter_subset_left⟩
  obtain ⟨ι, c, U, hU, hcov, hlf⟩ :=
    refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set hcl hbas
  simp only [id] at hcov hlf
  choose f hf using fun i => (hU i).2.1.2.2.2
  obtain ⟨v, hv, hvc, hvU⟩ := exists_subset_iUnion_closed_subset hcl (fun i => (hU i).2.1.2.1)
    (fun x _ => hlf.point_finite x) hcov
  -- a factor for each cap
  have hk : ∀ i, ∃ k > 0, ∀ x ∈ v i ∩ S, 2 ≤ k * f i x := fun i => by
    obtain ⟨K, hK, hUK⟩ := (hU i).2.1.2.2.1
    have hKc : IsCompact (v i ∩ S) :=
      hK.of_isClosed_subset ((hvc i).inter hcl) (inter_subset_left.trans ((hvU i).trans hUK))
    rcases (v i ∩ S).eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_pos, fun x hx => absurd hx (by rw [h0]; exact notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn h0
      (f := f i) fun x hx => ((hf i).cont x (Or.inl hx.2)).continuousWithinAt
    have h1 := (hf i).pos x₀ (hvU i hx₀.1)
    refine ⟨2 / f i x₀, by positivity, fun x hx => ?_⟩
    have h2 : f i x₀ ≤ f i x := hmin hx
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    linarith
  choose k hk0 hk using hk
  have hr := IsRising.finsum hlf fun i => (hf i).const_mul (hk0 i)
  refine ⟨_, _, hr, iUnion_subset fun i => (hU i).2.2, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hv hx)
  refine (hk i x ⟨hi, hx⟩).trans ?_
  refine single_le_finsum i ((hlf.point_finite x).subset fun j hj => ?_) fun j =>
    ((hf j).const_mul (hk0 j)).nonneg x
  by_contra hn
  exact hj (((hf j).const_mul (hk0 j)).zero x hn)

end Rising

/-! ## 5. The step -/

section Step

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S S₀ : Set M} {z : M}

/-- **A time step** from `S₀` to `S`, strict on `U`: a continuous `τ : M → [0, 1]` that does not decrease along
the causal curves, `0` on `J⁻(S₀)`, `1` on `J⁺(S)`, `C^∞` off the lines with `dτ(v) ≥ 0` for `v` future causal; on
the open `U` it increases strictly, with `dτ(v) > 0` for `v ≠ 0` at the regular points. -/
structure IsTimeStep (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S₀ S U : Set M) (τ : M → ℝ) :
    Prop where
  continuous : Continuous τ
  mem_Icc : ∀ x, τ x ∈ Icc (0 : ℝ) 1
  mono : ∀ x y, C.le ⊤ x y → τ x ≤ τ y
  zero : ∀ x ∈ C.Jminus ⊤ S₀, τ x = 0
  one : ∀ x ∈ C.Jplus ⊤ S, τ x = 1
  smooth : IsSmoothOffLines A τ
  nondec : ∀ x ∉ A.sing, IsNondecAt A τ x
  isOpen : IsOpen U
  strict : ∀ x ∈ U, ∀ y ∈ U, C.le ⊤ x y → x ≠ y → τ x < τ y
  inc : ∀ x ∈ U, x ∉ A.sing → IsIncAt A τ x

/-- **The step above any cap** whose region is in the future of `S₀`. -/
theorem exists_timeStep_of_isCap [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hach₀ : C.IsAchronal S₀) (hS₀ : C.IsCauchySurface S₀)
    (hach : C.IsAchronal S) (hS : C.IsCauchySurface S) (hsub : S₀ ⊆ C.Iminus ⊤ S)
    {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ a : X}
    {ν : X → ℝ} {w₀ : 𝔼} {w : X → ℝ} {ρ β : ℝ} (hcap : IsCap A (C.Iplus ⊤ S) e a₀ ν w₀ w a ρ β)
    (hreg : capRegion e w a ρ β ⊆ C.Iplus ⊤ S₀) (hz : z ∈ capRegion e w a ρ β) (hzS : z ∈ C.Iminus ⊤ S) :
    ∃ U τ, z ∈ U ∧ IsTimeStep A C S₀ S U τ := by
  obtain ⟨hu, hs, -, hcl, -⟩ := sides_and_graph hA hC hach hS
  obtain ⟨hu₀, hs₀, -, -, -⟩ := sides_and_graph hA hC hach₀ hS₀
  haveI := locallyCompactSpace_of_isParticleStructure hA
  set P := C.Iminus ⊤ S with hP
  set F := C.Iplus ⊤ S with hF
  have hSF₀ : S ⊆ C.Iplus ⊤ S₀ := fun x hx => by
    have hxP : x ∉ P := fun h => disjoint_left.1 hs.disjoint_past h hx
    rcases (hu₀ ▸ mem_univ x : x ∈ C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with (⟨s, h1, h2⟩ | h) | h
    · exact absurd (hs.mem_past_of_lt h2 (Or.inr (hsub h1))) hxP
    · exact absurd (hsub h) hxP
    · exact h
  -- the other caps avoid a neighbourhood of `z`
  obtain ⟨V, hV, hVc, hVP⟩ := exists_mem_nhds_isClosed_subset (hs.isOpen_past.mem_nhds hzS)
  obtain ⟨U₁, f₁, hf₁, hU₁, hf₁S⟩ := exists_rising hA hC hs hcl (hs₀.isOpen_future.inter hVc.isOpen_compl)
    fun x hx => ⟨hSF₀ hx, fun h => disjoint_left.1 hs.disjoint_past (hVP h) hx⟩
  set f := capFun expNegInvGlue e w a ρ β with hf
  have hfr : IsRising A C (S ∪ P) (capRegion e w a ρ β) f := hcap.isRising hs hC
  have hfz := hfr.pos z hz
  set k := 1 / (2 * f z) with hk
  have hk0 : 0 < k := by positivity
  set Φ : M → ℝ := fun x => k * f x + f₁ x with hΦ
  have hΦ0 : ∀ x, 0 ≤ Φ x := fun x => add_nonneg (mul_nonneg hk0.le (hfr.nonneg x)) (hf₁.nonneg x)
  have hΦc : ∀ x ∈ S ∪ P, ContinuousAt Φ x := fun x hx =>
    (continuousAt_const.mul (hfr.cont x hx)).add (hf₁.cont x hx)
  have hΦs : ∀ x ∈ S ∪ P, x ∉ A.sing → IsSmoothAt A Φ x ∧ IsNondecAt A Φ x := fun x hx hxs => by
    have := isSmoothAt_sum (A := A) (x := x) (Finset.univ : Finset (Fin 2))
      (f := ![fun x => k * f x, f₁]) fun i _ => by
        fin_cases i
        · exact (hfr.const_mul hk0).smooth x hx hxs
        · exact hf₁.smooth x hx hxs
    simpa [Fin.sum_univ_two] using this
  have hΦm : ∀ p q, C.le ⊤ p q → q ∈ S ∪ P → Φ p ≤ Φ q := fun p q h hq =>
    add_le_add ((hfr.const_mul hk0).mono p q h hq) (hf₁.mono p q h hq)
  have hΦV : ∀ x ∈ V, Φ x = k * f x := fun x hx => by
    rw [hΦ]; simp only [hf₁.zero x fun h => (hU₁ h).2 hx, add_zero]
  have hzV := mem_of_mem_nhds hV
  have hΦz : Φ z = 1 / 2 := by rw [hΦV z hzV, hk]; field_simp
  classical
  set τ : M → ℝ := fun x => if x ∈ P then Real.smoothTransition (Φ x) else 1 with hτ
  have hτP : ∀ x ∈ P, τ x = Real.smoothTransition (Φ x) := fun x hx => if_pos hx
  have hτ1 : ∀ x ∉ P, τ x = 1 := fun x hx => if_neg hx
  have hnP : ∀ x ∈ P, τ =ᶠ[𝓝 x] fun y => Real.smoothTransition (Φ y) := fun x hx => by
    filter_upwards [hs.isOpen_past.mem_nhds hx] with y hy using hτP y hy
  have hn1 : ∀ x ∉ P, τ =ᶠ[𝓝 x] fun _ => 1 := fun x hx => by
    rcases (hu ▸ mem_univ x : x ∈ P ∪ S ∪ F) with (h | h) | h
    · exact absurd h hx
    · have h1 : 1 < Φ x := by
        have := hf₁S x h
        have h2 := mul_nonneg hk0.le (hfr.nonneg x)
        simp only [hΦ]; linarith
      filter_upwards [(hΦc x (Or.inl h)).eventually (lt_mem_nhds h1)] with y hy
      by_cases hyP : y ∈ P
      · rw [hτP y hyP, Real.smoothTransition.one_of_one_le hy.le]
      · exact hτ1 y hyP
    · filter_upwards [hs.isOpen_future.mem_nhds h] with y hy
      exact hτ1 y fun h' => disjoint_left.1 hs.disjoint h' hy
  -- the strict region
  set U : Set M := interior V ∩ (P ∩ capRegion e w a ρ β ∩ Φ ⁻¹' Iio 1) with hUdef
  have hUo : IsOpen U := by
    refine isOpen_interior.inter (ContinuousOn.isOpen_inter_preimage ?_
      (hs.isOpen_past.inter hcap.isOpen_region) isOpen_Iio)
    exact fun x hx => (hΦc x (Or.inr hx.1)).continuousWithinAt
  have hU01 : ∀ x ∈ U, 0 < Φ x ∧ Φ x < 1 := fun x hx => by
    refine ⟨?_, hx.2.2⟩
    rw [hΦV x (interior_subset hx.1)]
    exact mul_pos hk0 (hfr.pos x hx.2.1.2)
  have hglue : StrictMonoOn expNegInvGlue (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_expNegInvGlue.continuous.continuousOn fun s hs' => by
      rw [interior_Ici] at hs'; exact deriv_expNegInvGlue_pos hs'
  refine ⟨U, τ, ⟨mem_interior_iff_mem_nhds.2 hV, ⟨hzS, hz⟩, by rw [mem_preimage, hΦz, mem_Iio]; norm_num⟩,
    ⟨continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_,
      fun x hxs => ?_, fun x hxs => ?_, hUo, fun x hx y hy hxy hne => ?_, fun x hx hxs => ?_⟩⟩
  · by_cases hx : x ∈ P
    · exact (Real.smoothTransition.continuous.continuousAt.comp (hΦc x (Or.inr hx))).congr
        ((hnP x hx).mono fun y hy => hy.symm)
    · exact continuousAt_const.congr ((hn1 x hx).mono fun y hy => hy.symm)
  · by_cases hx : x ∈ P
    · rw [hτP x hx]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · rw [hτ1 x hx]; exact ⟨zero_le_one, le_rfl⟩
  · by_cases hy : y ∈ P
    · have hx : x ∈ P := (hs.past x y hxy (Or.inr hy)).elim (fun h => h ▸ hy) id
      rw [hτP x hx, hτP y hy]
      exact smoothTransition_monotone (hΦm x y hxy (Or.inr hy))
    · rw [hτ1 y hy]
      by_cases hx : x ∈ P
      · rw [hτP x hx]; exact Real.smoothTransition.le_one _
      · rw [hτ1 x hx]
  · obtain ⟨s, hsS, hxs⟩ := hx
    have hxP : x ∈ P := (hs.past x s hxs (Or.inr (hsub hsS))).elim (fun h => h ▸ hsub hsS) id
    have hxF : x ∉ C.Iplus ⊤ S₀ := fun h =>
      (hs₀.le_mem_past hxs (Or.inl hsS)).elim (fun h' => disjoint_left.1 hs₀.disjoint_future h' h)
        fun h' => disjoint_left.1 hs₀.disjoint h' h
    rw [hτP x hxP, hΦ]
    simp only [hfr.zero x fun h => hxF (hreg h), hf₁.zero x fun h => hxF (hU₁ h).1, mul_zero, add_zero]
    exact Real.smoothTransition.zero
  · obtain ⟨s, hsS, hsx⟩ := hx
    exact hτ1 x fun h => (hs.le_mem hsx (Or.inl hsS)).elim (disjoint_left.1 hs.disjoint_past h)
      (disjoint_left.1 hs.disjoint h)
  · by_cases hx : x ∈ P
    · exact ((hΦs x (Or.inr hx) hxs).1.comp Real.smoothTransition.contDiff).1.congr (hnP x hx)
    · exact (isSmoothAt_const 1).congr (hn1 x hx)
  · by_cases hx : x ∈ P
    · obtain ⟨h1, h2⟩ := hΦs x (Or.inr hx) hxs
      exact ((h1.comp Real.smoothTransition.contDiff).2.1 smoothTransition_monotone.deriv_nonneg h2).congr
        (hnP x hx)
    · exact (isNondecAt_const 1).congr (hn1 x hx)
  · rw [hτP x hx.2.1.1, hτP y hy.2.1.1]
    refine smoothTransition_strictMonoOn ⟨(hU01 x hx).1.le, (hU01 x hx).2.le⟩
      ⟨(hU01 y hy).1.le, (hU01 y hy).2.le⟩ ?_
    rw [hΦV x (interior_subset hx.1), hΦV y (interior_subset hy.1), hf, capFun_of_mem hx.2.1.2,
      capFun_of_mem hy.2.1.2]
    have h1 := (hcap.height_lt hs hC hx.2.1.2 hxy (Or.inr hy.2.1.1)).2.2 hne
    exact mul_lt_mul_of_pos_left (hglue (sub_pos.2 hx.2.1.2.2.2.1).le (sub_pos.2 hy.2.1.2.2.2.1).le h1) hk0
  · -- near `x` the function is `ψ(k f)`
    have h1 := hcap.capFun_smooth hs hC contDiff_expNegInvGlue (fun _ => expNegInvGlue.zero_of_nonpos)
      expNegInvGlue.monotone (Or.inr hx.2.1.1) hxs
    have h2 := h1.2.2 (fun s hs' => deriv_expNegInvGlue_pos hs') hx.2.1.2
    obtain ⟨k1, -, k3⟩ := h1.1.comp (ψ := fun s => k * s) (contDiff_const.mul contDiff_id)
    have h3 := k3 (by rw [deriv_const_mul_field, deriv_id'', mul_one]; exact hk0) h2
    have h4 := (k1.comp Real.smoothTransition.contDiff).2.2 (by
      have h5 := hU01 x hx
      rw [hΦV x (interior_subset hx.1)] at h5
      exact deriv_smoothTransition_pos h5.1 h5.2) h3
    refine h4.congr ?_
    filter_upwards [hnP x hx.2.1.1, isOpen_interior.mem_nhds hx.1] with y hy hyV
    rw [hy, hΦV y (interior_subset hyV)]

/-- **Step functions under a Cauchy surface**, the target. `A` a Hausdorff, second countable particle structure
at κ = −1, `C` its Causality of record, `S₀`, `S` Cauchy surfaces, smooth or not, `S₀ ⊆ I⁻(S)`, and
`z ∈ I⁺(S₀) ∩ I⁻(S)`, with a radial cap at `z` under `S`. -/
theorem exists_timeStep [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hS₀ : IsTopCauchySurfaceFor A C S₀) (hS : IsTopCauchySurfaceFor A C S) (hsub : S₀ ⊆ C.Iminus ⊤ S)
    (hz₀ : z ∈ C.Iplus ⊤ S₀) (hz : z ∈ C.Iminus ⊤ S)
    {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {a₀ : X}
    {ν : X → ℝ} {w₀ : 𝔼} {G : ℝ → ℝ} {ρ β : ℝ} (hcap : IsRadialCap A (C.Iplus ⊤ S) e a₀ ν w₀ G z ρ β) :
    ∃ U τ, z ∈ U ∧ IsTimeStep A C S₀ S U τ := by
  have hC := hS.1
  obtain ⟨-, hs, -⟩ := sides_and_graph hA hC hS.2.2.2.2.1 hS.2.2.2.2.2
  obtain ⟨-, hs₀, -⟩ := sides_and_graph hA hC hS₀.2.2.2.2.1 hS₀.2.2.2.2.2
  obtain ⟨w, h1, h2, h3⟩ := hcap.exists_isCap hs hC hs₀ hz₀
  exact exists_timeStep_of_isCap hA hC hS₀.2.2.2.2.1 hS₀.2.2.2.2.2 hS.2.2.2.2.1 hS.2.2.2.2.2 hsub h1 h3 h2 hz

/-- **The cap comes with a Cauchy surface `L` through `z`**: there is a compact `N ⊆ I⁺(L)` such that there is a
step for every `S₀ ⊆ I⁻(S)` with `z` between them and `N ⊆ I⁺(S)`: `S` is « near `z` ». -/
theorem exists_timeStep_near [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure) {L : Set M}
    (hL : IsTopCauchySurfaceFor A C L) (hzL : z ∈ L) :
    ∃ N, IsCompact N ∧ N ⊆ C.Iplus ⊤ L ∧ ∀ S₀ S : Set M, IsTopCauchySurfaceFor A C S₀ →
      IsTopCauchySurfaceFor A C S → S₀ ⊆ C.Iminus ⊤ S → z ∈ C.Iplus ⊤ S₀ → z ∈ C.Iminus ⊤ S →
      N ⊆ C.Iplus ⊤ S → ∃ U τ, z ∈ U ∧ IsTimeStep A C S₀ S U τ := by
  obtain ⟨-, hs, -⟩ := sides_and_graph hA hL.1 hL.2.2.2.2.1 hL.2.2.2.2.2
  obtain ⟨X, _, _, e, a₀, ν, w₀, G, ρ, β, N, h1, h2, -, h3⟩ := exists_isRadialCap hA hL.1 hs hzL univ_mem
  exact ⟨N, h1, h2, fun S₀ S hS₀ hS hsub hz₀ hz hN => exists_timeStep hA hS₀ hS hsub hz₀ hz (h3 _ hN)⟩

/-- **The levels and their sides**, for a function that increases strictly along the causal curves and whose
levels are met exactly once by every inextensible causal curve. -/
theorem isTopCauchySurfaceFor_level [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y)
    (hlev : ∀ a, C.IsCauchySurface (T ⁻¹' {a})) (a : ℝ) :
    IsTopCauchySurfaceFor A C (T ⁻¹' {a}) ∧ C.Iplus ⊤ (T ⁻¹' {a}) = {x | a < T x} ∧
      C.Iminus ⊤ (T ⁻¹' {a}) = {x | T x < a} := by
  have hlt : ∀ x y, C.lt ⊤ x y → T x < T y := fun x y hxy => by
    by_cases hne : x = y
    · subst hne
      obtain ⟨X, _, _, _, e, hxe, he⟩ := isLocStatic_particle hA hC x
      obtain ⟨h1, h2⟩ := tendsto_vertical he hxe
      obtain ⟨s, ⟨h3, h4⟩, h5⟩ := (h2.and (h1.eventually ((C.isOpen_lt_left ⊤ x).mem_nhds hxy))).exists
      exact absurd (hT _ _ (C.le_of_lt h3) h4.symm) (hT _ _ (C.le_of_lt h5) h4).not_gt
    · exact hT x y (C.le_of_lt hxy) hne
  have hach : C.IsAchronal (T ⁻¹' {a}) := fun x hx y hy hxy => by
    have h1 : T x = a := hx
    have h2 : T y = a := hy
    exact absurd (hlt x y hxy) (by rw [h1, h2]; exact lt_irrefl a)
  obtain ⟨hu, -⟩ := sides_and_graph hA hC hach (hlev a)
  have hp : ∀ x ∈ C.Iplus ⊤ (T ⁻¹' {a}), a < T x := fun x ⟨s, hs, hsx⟩ => (hs : T s = a) ▸ hlt s x hsx
  have hm : ∀ x ∈ C.Iminus ⊤ (T ⁻¹' {a}), T x < a := fun x ⟨s, hs, hsx⟩ => (hs : T s = a) ▸ hlt x s hsx
  refine ⟨(isTopCauchySurfaceFor_iff hA hC).2 ⟨hach, hlev a⟩, Subset.antisymm hp fun x hx => ?_,
    Subset.antisymm hm fun x hx => ?_⟩ <;>
  rcases (hu ▸ mem_univ x : x ∈ C.Iminus ⊤ (T ⁻¹' {a}) ∪ T ⁻¹' {a} ∪ C.Iplus ⊤ (T ⁻¹' {a})) with (h | h) | h
  · exact absurd (hm x h) (lt_asymm hx)
  · exact absurd (h : T x = a) (ne_of_gt hx)
  · exact h
  · exact h
  · exact absurd (h : T x = a) (ne_of_lt hx)
  · exact absurd (hp x h) (lt_asymm hx)

/-- **At every point, a step between two levels of a time function**, as close to `z` as one likes: `T`
continuous, strictly increasing along the causal curves, its levels met exactly once by every inextensible
causal curve. Nothing is asked of the smoothness of `T`; no hypothesis on `z` is left. -/
theorem exists_timeStep_of_timeFunction [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ a, C.IsCauchySurface (T ⁻¹' {a})) (z : M) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η ∈ Ioc 0 ε, ∃ U τ, z ∈ U ∧ IsTimeStep A C (T ⁻¹' {T z - η}) (T ⁻¹' {T z + η}) U τ := by
  have hl := isTopCauchySurfaceFor_level hA hC hT hlev
  obtain ⟨N, hN, hNL, hstep⟩ := exists_timeStep_near hA (hl (T z)).1 (show z ∈ T ⁻¹' {T z} from rfl)
  rw [(hl (T z)).2.1] at hNL
  obtain ⟨η, hη, hηε, hηN⟩ : ∃ η > 0, η ≤ ε ∧ ∀ x ∈ N, T z + η < T x := by
    rcases N.eq_empty_or_nonempty with rfl | hne
    · exact ⟨ε, hε, le_rfl, fun x hx => absurd hx (notMem_empty x)⟩
    obtain ⟨x₀, hx₀, hmin⟩ := hN.exists_isMinOn hne hTc.continuousOn
    have h0 : T z < T x₀ := hNL hx₀
    refine ⟨min ε ((T x₀ - T z) / 2), lt_min hε (by linarith), min_le_left _ _, fun x hx => ?_⟩
    have h1 : T x₀ ≤ T x := hmin hx
    linarith [min_le_right ε ((T x₀ - T z) / 2)]
  refine ⟨η, ⟨hη, hηε⟩, hstep _ _ (hl _).1 (hl _).1 ?_ ?_ ?_ ?_⟩
  · rw [(hl _).2.2]
    intro x hx
    have : T x = T z - η := hx
    show T x < T z + η
    linarith
  · rw [(hl _).2.1]; show T z - η < T z; linarith
  · rw [(hl _).2.2]; show T z < T z + η; linarith
  · rw [(hl _).2.1]; exact fun x hx => hηN x hx

/-- **Countably many steps whose strict regions cover `M`**, each between two levels of `T`. -/
theorem exists_countable_timeSteps [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {T : M → ℝ} (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ a, C.IsCauchySurface (T ⁻¹' {a})) :
    ∃ (D : Set M) (η : M → ℝ) (U : M → Set M) (τ : M → M → ℝ), D.Countable ∧ ⋃ z ∈ D, U z = univ ∧
      ∀ z, 0 < η z ∧ IsTimeStep A C (T ⁻¹' {T z - η z}) (T ⁻¹' {T z + η z}) (U z) (τ z) := by
  choose η hη U τ hU hτ using fun z => exists_timeStep_of_timeFunction hA hC hTc hT hlev z one_pos
  obtain ⟨D, hD, hDU⟩ := TopologicalSpace.countable_cover_nhds fun z => (hτ z).isOpen.mem_nhds (hU z)
  exact ⟨D, η, U, τ, hD, hDU, fun z => ⟨(hη z).1, hτ z⟩⟩

end Step

/-! ## 6. An instance: a rough surface, a point on the particle -/

section Instance

open HypPlaneCone in
/-- **Instance**: `ℝ × HypPlaneCone θ`, the static spacetime of the hyperbolic plane with one cone point of
any angle `θ > 0`. `S` is the graph of `min(d(·, b), 1)/2`, `b` off the apex: a Cauchy surface, not one of record,
not compact; `S₀ = {t = −1}`; `z` is on the particle, under `S`. All the hypotheses of `exists_timeStep` hold
at once, so there is a step. -/
theorem exists_timeStep_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    ∃ (S₀ S : Set (ℝ × HypPlaneCone θ)) (z : ℝ × HypPlaneCone θ), T2Space (ℝ × HypPlaneCone θ) ∧
      SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧ IsTopCauchySurfaceFor A C S₀ ∧
      IsTopCauchySurfaceFor A C S ∧ ¬ A.IsCauchySurfaceFor C S ∧ ¬ IsCompact S ∧ S₀ ⊆ C.Iminus ⊤ S ∧ z ∈ A.sing ∧
      z ∈ C.Iplus ⊤ S₀ ∧ z ∈ C.Iminus ⊤ S ∧
      (∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
        (e : OpenPartialHomeomorph (ℝ × HypPlaneCone θ) (ℝ × X)) (a₀ : X) (ν : X → ℝ) (w₀ : 𝔼) (G : ℝ → ℝ)
        (ρ β : ℝ), IsRadialCap A (C.Iplus ⊤ S) e a₀ ν w₀ G z ρ β) ∧
      ∃ U τ, z ∈ U ∧ IsTimeStep A C S₀ S U τ := by
  intro A C
  have hA : A.IsParticleStructure := (selfConeStructure θ).fuchsK_isParticleStructure
  have hC : C.toPrecausality = A.precausality :=
    (selfConeStructure θ).toPrecausality_staticCausality (isConeMetric_self θ)
  obtain ⟨b, hb⟩ : ∃ b : HypPlaneCone θ, b ≠ apex := by
    refine ⟨polarHomeo.symm 1, fun h => ?_⟩
    have := congrArg polarHomeo h
    rw [Homeomorph.apply_symm_apply, polarHomeo_apex] at this
    exact one_ne_zero this
  set g : HypPlaneCone θ → ℝ := fun y => min (dist y b) 1 / 2 with hg
  have hgL : ∀ x y, |g x - g y| ≤ 1 / 2 * dist x y := fun x y => by
    have h1 := abs_min_sub_min_le_max (dist x b) 1 (dist y b) 1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h1
    have h2 := h1.trans (abs_dist_sub_le x y b)
    rw [hg, show min (dist x b) 1 / 2 - min (dist y b) 1 / 2 =
      1 / 2 * (min (dist x b) 1 - min (dist y b) 1) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  have hg0 : ∀ x, 0 ≤ g x := fun x => by
    have := le_min (dist_nonneg (x := x) (y := b)) zero_le_one
    rw [hg]; simp only; linarith
  have hgB : ∀ x, |g x| ≤ 1 := fun x => by
    have h1 := min_le_right (dist x b) 1
    rw [abs_of_nonneg (hg0 x), hg]; simp only; linarith
  have hcL : ∀ x y : HypPlaneCone θ, |(-1 : ℝ) - -1| ≤ 1 / 2 * dist x y := fun x y => by
    rw [sub_self, abs_zero]; positivity
  have hs := isSided_graph (by norm_num) hgL
  have hs₀ := isSided_graph (X := HypPlaneCone θ) (g := fun _ => -1) (by norm_num) hcL
  have hS : IsTopCauchySurfaceFor A C {p | p.1 = g p.2} :=
    (isTopCauchySurfaceFor_iff hA hC).2 ⟨hs.isAchronal, isCauchySurface_graph (by norm_num) hgL hgB⟩
  have hS₀ : IsTopCauchySurfaceFor A C {p | p.1 = -1} :=
    (isTopCauchySurfaceFor_iff hA hC).2 ⟨hs₀.isAchronal,
      isCauchySurface_graph (g := fun _ => -1) (by norm_num) hcL (B := 1) fun x => by norm_num⟩
  have hsub : ({p | p.1 = -1} : Set (ℝ × HypPlaneCone θ)) ⊆ C.Iminus ⊤ {p | p.1 = g p.2} := fun p hp =>
    ⟨(g p.2, p.2), rfl, Causal.staticCausality.lt_top_iff.2 (by
      have : p.1 = -1 := hp
      rw [dist_self, this]; linarith [hg0 p.2])⟩
  -- a cap under `S` at its point of the particle, then a point under it
  obtain ⟨-, hsS, -⟩ := sides_and_graph hA hC hS.2.2.2.2.1 hS.2.2.2.2.2
  set x : ℝ × HypPlaneCone θ := (g apex, apex) with hx
  have hxS : x ∈ {p : ℝ × HypPlaneCone θ | p.1 = g p.2} := rfl
  have hxS₀ : x ∈ C.Iplus ⊤ {p | p.1 = -1} := ⟨(-1, apex), rfl, Causal.staticCausality.lt_top_iff.2 (by
    rw [dist_self]; show 0 < g apex - -1; linarith [hg0 apex])⟩
  obtain ⟨X, i1, i2, e, a₀, ν, w₀, G, ρ, β, N, -, hN, -, hcap⟩ := exists_isRadialCap hA hC hsS hxS univ_mem
  obtain ⟨h1, h2⟩ := (hcap _ hN).eventually hC
  obtain ⟨t, ⟨h3, h4, h5⟩, h6⟩ := (h2.and (h1.eventually (C.isOpen_Iplus.mem_nhds hxS₀))).exists
  have hz : e.symm (t, (e x).2) ∈ C.Iminus ⊤ {p | p.1 = g p.2} := ⟨x, hxS, h4⟩
  refine ⟨_, _, e.symm (t, (e x).2), inferInstance, inferInstance, hA, hS₀, hS, fun h => rough_graph θ hb h.2.1,
    fun h => ?_, hsub, h5.2 ⟨trivial, rfl⟩, h6, hz, ⟨X, i1, i2, e, a₀, ν, w₀, G, ρ, β, h3⟩,
    exists_timeStep hA hS₀ hS hsub h6 hz h3⟩
  have h1 := h.image (f := fun p : ℝ × HypPlaneCone θ => polarHomeo p.2) (by fun_prop)
  exact noncompact_univ ℂ (h1.of_isClosed_subset isClosed_univ fun w _ =>
    ⟨(g (polarHomeo.symm w), polarHomeo.symm w), rfl, polarHomeo.apply_symm_apply w⟩)

open HypPlaneCone in
/-- **Instance** of `exists_countable_timeSteps`: the same spacetime, `T` the time coordinate `t`. -/
theorem exists_countable_timeSteps_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    A.IsParticleStructure ∧ C.toPrecausality = A.precausality ∧
      (∀ x y, C.le ⊤ x y → x ≠ y → x.1 < y.1) ∧
      (∀ a : ℝ, C.IsCauchySurface ((Prod.fst : ℝ × HypPlaneCone θ → ℝ) ⁻¹' {a})) ∧
      ∃ (D : Set (ℝ × HypPlaneCone θ)) (η : ℝ × HypPlaneCone θ → ℝ)
        (U : ℝ × HypPlaneCone θ → Set (ℝ × HypPlaneCone θ))
        (τ : ℝ × HypPlaneCone θ → ℝ × HypPlaneCone θ → ℝ), D.Countable ∧ ⋃ z ∈ D, U z = univ ∧
        ∀ z, 0 < η z ∧ IsTimeStep A C (Prod.fst ⁻¹' {z.1 - η z}) (Prod.fst ⁻¹' {z.1 + η z}) (U z) (τ z) := by
  intro A C
  have hA : A.IsParticleStructure := (selfConeStructure θ).fuchsK_isParticleStructure
  have hC : C.toPrecausality = A.precausality :=
    (selfConeStructure θ).toPrecausality_staticCausality (isConeMetric_self θ)
  have h1 : ∀ x y, C.le ⊤ x y → x ≠ y → x.1 < y.1 := fun x y h hne => Causal.staticCausality.fst_lt_of_le h hne
  have h2 : ∀ a : ℝ, C.IsCauchySurface ((Prod.fst : ℝ × HypPlaneCone θ → ℝ) ⁻¹' {a}) := fun a =>
    isCauchySurface_graph (X := HypPlaneCone θ) (g := fun _ => a) (k := 1 / 2) (by norm_num)
      (fun x y => by rw [sub_self, abs_zero]; positivity) (B := |a|) fun _ => le_rfl
  exact ⟨hA, hC, h1, h2, exists_countable_timeSteps hA hC continuous_fst h1 h2⟩

end Instance

end GX.TimeStep
