import Lorentz.Schwarzschild.Regions

/-!
# The null coordinates of the Schwarzschild regions, and what increases along timelike curves

Programme target T-loc-schw-regions (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex`). **No label is marked**: § 4.1 has no
ledger row.

* `TimeOrientation.lt_of_lt_of_mfderiv_pos`, `eq_or_lt_of_le_of_mfderiv_pos`, `le_of_le_of_mfderiv_nonneg`: a C¹ function whose differential is positive (`≥ 0`) on the future
  vectors increases along `≪` and `≤`, for any metric.
* **`vStar`** `= t + r^*` (`:758`), **`vStarInt`** `= r^*_int + t`, **`uStarInt`** `= r^*_int - t` (`:1872`), as functions of `p = (t, r)`, with their differentials; smooth on
  the regions. `uStar = r^* - t`.
* `kruskalU`, `kruskalV`: the coordinates `u`, `v` of the maximal extension as functions of `(t, r)`: `u < 0 < v` in the exterior (region I), `u, v > 0` in the interior
  (region II). `kruskal_mul`: `-uv = F̃(r)`;
  `t_eq_log`: (TFunction) for I and II; `vStar_eq_log`: (VRel); `uStar_eq_log`.
* The metric: `planeForm_null`, in `u^*`, `v^*`; `extMetric_eddington`, (MetricEd); `planeForm_kruskal`, the form of `g_max` (`:750`) on the plane.
* **Monotony.** `ext_strictMonoOn`: along a future-directed timelike curve of `M_ext`, `t`, `v^*`, `u`, `v` increase and `u^*` decreases. `int_strictMonoOn`: along one of
  `M_int`, `r` decreases (`:1453`) and `v^*_int`, `u^*_int`,
  `u`, `v` increase. The same for `≪` and `≤` in every open set: `ext_lt_of_lt`, `ext_le_of_le`, `int_lt_of_lt`, `int_le_of_le`; so `|r^*(y) - r^*(x)| ≤ t(y) - t(x)` for `x
  ≤ y` in `M_ext`, and
  `|t(y) - t(x)| ≤ r^*_int(y) - r^*_int(x)` in `M_int`.
* Both regions are causal.

## SCOPE (disclosed)

* The normalisation: `r^*(c) = 0`. The paper takes `c > r₊` for `d > 3` and (RStar) for `d = 3`; here any `c ≥ 0`. Another `c` changes `r^*` by a constant (`rStar_sub_rStar`, on `r ≥ 0`).
* `u`, `v` are functions on the regions. The maximal extension, `r(u, v)`, the regions III and IV and the isometries onto the regions of `g_max` are not here.
* `u` and `v` are not shown to be coordinates (a diffeomorphism onto an open set of the plane).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

/-! ### Functions that increase along the future vectors -/

section TimeFunctions

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {f k : M → ℝ} {U : Opens M} {x y : M}

/-- If `df(v) > 0` for every future timelike vector `v`, then `x ≪_U y` gives `f(x) < f(y)`. -/
theorem TimeOrientation.lt_of_lt_of_mfderiv_pos (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureTimelike v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) (hxy : τ.causality.lt U x y) : f x < f y :=
  WarpedProduct.lineTime_lt_of_lt (U := ⊤) (TimeOrientation.lt_map_of_cones hf (fun x v hv ↦ WarpedProduct.lineTime_isFutureTimelike_iff.2 (h x v hv)) (fun _ _ ↦ trivial) hxy)

/-- If `df(v) > 0` for every future causal vector `v`, then `x ≤_U y` gives `x = y` or `f(x) < f(y)`. -/
theorem TimeOrientation.eq_or_lt_of_le_of_mfderiv_pos (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) (hxy : τ.causality.le U x y) : x = y ∨ f x < f y := by
  rcases hxy with ⟨h1, -⟩ | h1
  · exact .inl h1
  · right
    have h2 : TransGen (WarpedProduct.lineTime.CausalStep ⊤) (f x) (f y) := h1.lift f fun _ _ ⟨γ, hγ⟩ ↦
      ⟨f ∘ γ, hγ.map hf (W := ⊤) (fun x v hv ↦ WarpedProduct.lineTime_isFutureCausal_iff.2 (h x v hv)) fun _ _ ↦ trivial⟩
    generalize f x = a at h2
    generalize f y = b at h2
    induction h2 with
    | single h => exact WarpedProduct.lineTime_lt_of_causalStep h
    | tail _ h ih => exact ih.trans (WarpedProduct.lineTime_lt_of_causalStep h)

/-- If `df(v) ≥ 0` for every future causal vector `v`, and some `k` has `dk(v) > 0`, then `x ≤_U y` gives `f(x) ≤ f(y)`. -/
theorem TimeOrientation.le_of_le_of_mfderiv_nonneg (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 f) (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 k)
    (h : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) ≤ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v)
    (h' : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), τ.IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x v) (hxy : τ.causality.le U x y) : f x ≤ f y := by
  have h1 : ∀ ε > 0, f x + ε * k x ≤ f y + ε * k y := fun ε hε ↦ by
    have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun x ↦ f x + ε * k x := hf.add (contMDiff_const.mul hk)
    refine (TimeOrientation.eq_or_lt_of_le_of_mfderiv_pos (τ := τ) hc (fun x v hv ↦ ?_) hxy).elim (fun h ↦ by rw [h]) le_of_lt
    have a1 := (hf.mdifferentiable one_ne_zero x).hasMFDerivAt
    have a2 := (hk.mdifferentiable one_ne_zero x).hasMFDerivAt
    let A : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x
    let B : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) k x
    have a3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ f x + ε * k x) x (A + ε • B) :=
      ⟨a1.1.add (continuousAt_const.mul a2.1), a1.2.add (a2.2.const_mul ε)⟩
    rw [a3.mfderiv]
    exact add_pos_of_nonneg_of_pos (h x v hv) (mul_pos hε (h' x v hv))
  have h2 : Filter.Tendsto (fun ε ↦ f x + ε * k x) (𝓝[>] 0) (𝓝 (f x)) := by
    have : Filter.Tendsto (fun ε ↦ f x + ε * k x) (𝓝 0) (𝓝 (f x + 0 * k x)) := Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have h3 : Filter.Tendsto (fun ε ↦ f y + ε * k y) (𝓝[>] 0) (𝓝 (f y)) := by
    have : Filter.Tendsto (fun ε ↦ f y + ε * k y) (𝓝 0) (𝓝 (f y + 0 * k y)) := Continuous.tendsto (by fun_prop) 0
    simpa using this.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h2 h3 (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ h1 ε hε)

end TimeFunctions

private theorem one_le_infty : (1 : ℕ∞ω) ≤ ∞ := by simp

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-! ### The functions, on the plane of the coordinates `p = (t, r)` -/

/-- **The coordinate `v^* = t + r^*(r)`** (`:758`), `r^*` normalised by `r^*(c) = 0`. -/
def vStar (c : ℝ) (p : ℝ × ℝ) : ℝ := p.1 + rStar d m c p.2

/-- `u^* = r^*(r) - t`. The paper uses it in the interior only. -/
def uStar (c : ℝ) (p : ℝ × ℝ) : ℝ := rStar d m c p.2 - p.1

/-- **`v^*_int = r^*_int + t`** (`:1872`). -/
def vStarInt (p : ℝ × ℝ) : ℝ := rStarInt d m p.2 + p.1

/-- **`u^*_int = r^*_int - t`** (`:1872`). -/
def uStarInt (p : ℝ × ℝ) : ℝ := rStarInt d m p.2 - p.1

/-- The coordinate `v` of the maximal extension, as a function of `(t, r)`: `v = e^{(d-2) v^*/(2 r₊)}`, positive. -/
def kruskalV (c : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (vStar d m c p / (2 * scale d m))

/-- The coordinate `u` of the maximal extension, as a function of `(t, r)`: `∓ e^{(d-2) u^*/(2 r₊)}`, negative for `r > r₊` (region I), positive for `r < r₊` (region II). -/
def kruskalU (c : ℝ) (p : ℝ × ℝ) : ℝ := (if rPlus d m < p.2 then -1 else 1) * Real.exp (uStar d m c p / (2 * scale d m))

/-- `dv^* = dt + D⁻¹ dr` at radius `r`. -/
def dVStar (r : ℝ) : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + (D d m r)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- `du^* = D⁻¹ dr - dt` at radius `r`. -/
def dUStar (r : ℝ) : ℝ × ℝ →L[ℝ] ℝ := (D d m r)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ

variable {d m}

@[simp] theorem dVStar_apply (r : ℝ) (v : ℝ × ℝ) : dVStar d m r v = v.1 + (D d m r)⁻¹ * v.2 := rfl

@[simp] theorem dUStar_apply (r : ℝ) (v : ℝ × ℝ) : dUStar d m r v = (D d m r)⁻¹ * v.2 - v.1 := rfl

theorem kruskalV_pos (c : ℝ) (p : ℝ × ℝ) : 0 < kruskalV d m c p := Real.exp_pos _

theorem kruskalU_eq_of_lt (c : ℝ) {p : ℝ × ℝ} (hp : rPlus d m < p.2) : kruskalU d m c p = -Real.exp (uStar d m c p / (2 * scale d m)) := by
  rw [kruskalU, if_pos hp, neg_one_mul]

theorem kruskalU_eq_of_gt (c : ℝ) {p : ℝ × ℝ} (hp : p.2 < rPlus d m) : kruskalU d m c p = Real.exp (uStar d m c p / (2 * scale d m)) := by
  rw [kruskalU, if_neg hp.not_gt, one_mul]

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {c : ℝ} {p : ℝ × ℝ}

theorem hasFDerivAt_vStar (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) : HasFDerivAt (vStar d m c) (dVStar d m p.2) p :=
  hasFDerivAt_fst.add ((hasDerivAt_rStar hc hp hp').comp_hasFDerivAt p hasFDerivAt_snd)

theorem hasFDerivAt_uStar (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) : HasFDerivAt (uStar d m c) (dUStar d m p.2) p :=
  ((hasDerivAt_rStar hc hp hp').comp_hasFDerivAt p hasFDerivAt_snd).sub hasFDerivAt_fst

/-- `v^*_int` and `v^*` differ by a constant, and so do `u^*_int` and `u^*` (`:1872`). -/
theorem vStar_eq_add (hc : 0 ≤ c) (hp : 0 ≤ p.2) (hp' : p.2 < rPlus d m) :
    vStar d m c p = vStarInt d m p + rStar d m c 0 ∧ uStar d m c p = uStarInt d m p + rStar d m c 0 := by
  unfold vStar uStar vStarInt uStarInt
  rw [rStar_eq_rStarInt_add hc hp hp']
  constructor <;> ring

theorem hasFDerivAt_vStarInt (hp : 0 < p.2) (hp' : p.2 < rPlus d m) : HasFDerivAt (vStarInt d m) (dVStar d m p.2) p := by
  refine (((hasDerivAt_rStarInt hp hp').comp_hasFDerivAt p hasFDerivAt_snd).add hasFDerivAt_fst).congr_fderiv ?_
  rw [dVStar, add_comm]

theorem hasFDerivAt_uStarInt (hp : 0 < p.2) (hp' : p.2 < rPlus d m) : HasFDerivAt (uStarInt d m) (dUStar d m p.2) p :=
  ((hasDerivAt_rStarInt hp hp').comp_hasFDerivAt p hasFDerivAt_snd).sub hasFDerivAt_fst

/-- `dv = ((d-2)/(2 r₊)) v dv^*`. -/
theorem hasFDerivAt_kruskalV (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) :
    HasFDerivAt (kruskalV d m c) ((kruskalV d m c p / (2 * scale d m)) • dVStar d m p.2) p := by
  have h1 := ((hasFDerivAt_vStar hc hp hp').mul_const (2 * scale d m)⁻¹).exp
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ by simp only [kruskalV, div_eq_mul_inv])
  rw [smul_smul, kruskalV, div_eq_mul_inv, div_eq_mul_inv]

/-- `du = ((d-2)/(2 r₊)) u du^*`. -/
theorem hasFDerivAt_kruskalU (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) :
    HasFDerivAt (kruskalU d m c) ((kruskalU d m c p / (2 * scale d m)) • dUStar d m p.2) p := by
  have h1 := (((hasFDerivAt_uStar hc hp hp').mul_const (2 * scale d m)⁻¹).exp).const_mul (if rPlus d m < p.2 then -1 else 1)
  refine (h1.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · rw [smul_smul, smul_smul, kruskalU, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
  · have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, (rPlus d m < q.2 ↔ rPlus d m < p.2) := by
      rcases hp'.lt_or_gt with h | h
      · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq
        exact iff_of_false (not_lt.2 (le_of_lt hq)) h.not_gt
      · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq
        exact iff_of_true hq h
    filter_upwards [h2] with q hq
    simp only [kruskalU, hq, div_eq_mul_inv]

/-- **`-uv = F̃(r)`** in both regions: the paper's definition of `r(u, v)` (`:748`). -/
theorem kruskal_mul (hp' : p.2 ≠ rPlus d m) : -(kruskalU d m c p * kruskalV d m c p) = tildeF d m c p.2 := by
  have h1 : Real.exp (uStar d m c p / (2 * scale d m)) * kruskalV d m c p = Real.exp (rStar d m c p.2 / scale d m) := by
    rw [kruskalV, ← Real.exp_add]
    congr 1
    have := (scale_pos (d := d) (m := m)).ne'
    unfold uStar vStar
    field_simp
    ring
  rcases hp'.lt_or_gt with h | h
  · rw [kruskalU_eq_of_gt c h, h1, tildeF_eq_neg_exp h]
  · rw [kruskalU_eq_of_lt c h, neg_mul, neg_neg, h1, tildeF_eq_exp h]

/-- **`t = (r₊/(d-2)) log |v/u|`**: (TFunction) for `d = 3`, with `2m` replaced by `r₊/(d-2)` (`:752`). `Real.log x` is `log |x|`; the sign is `-v/u > 0` in region I. -/
theorem t_eq_log : p.1 = scale d m * Real.log (kruskalV d m c p / kruskalU d m c p) := by
  have h := (scale_pos (d := d) (m := m)).ne'
  have h0 : Real.log (kruskalU d m c p) = uStar d m c p / (2 * scale d m) := by
    unfold kruskalU
    split_ifs
    · rw [neg_one_mul, Real.log_neg_eq_log, Real.log_exp]
    · rw [one_mul, Real.log_exp]
  have h1 : kruskalU d m c p ≠ 0 := by
    unfold kruskalU
    exact mul_ne_zero (by split_ifs <;> norm_num) (Real.exp_pos _).ne'
  rw [Real.log_div (kruskalV_pos c p).ne' h1, h0, kruskalV, Real.log_exp]
  unfold uStar vStar
  field_simp
  ring

/-- **(VRel)**: `v^* = (2 r₊/(d-2)) log v` (`:763`). -/
theorem vStar_eq_log : vStar d m c p = 2 * rPlus d m / ((d : ℝ) - 2) * Real.log (kruskalV d m c p) := by
  have h := (scale_pos (d := d) (m := m)).ne'
  rw [kruskalV, Real.log_exp, mul_div_assoc, ← scale]
  field_simp

/-- In the interior, `u^* = (2 r₊/(d-2)) log u` (`:1872`). -/
theorem uStar_eq_log (hp : p.2 < rPlus d m) : uStar d m c p = 2 * rPlus d m / ((d : ℝ) - 2) * Real.log (kruskalU d m c p) := by
  have h := (scale_pos (d := d) (m := m)).ne'
  rw [kruskalU_eq_of_gt c hp, Real.log_exp, mul_div_assoc, ← scale]
  field_simp

/-! ### The metric in these coordinates -/

/-- **`-D dt² + D⁻¹ dr² = (D/2) (du^* ⊗ dv^* + dv^* ⊗ du^*)`**: `u^*`, `v^*` are null coordinates of the plane. -/
theorem planeForm_null (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v w : ℝ × ℝ) :
    planeForm d m p v w = D d m p.2 / 2 * (dUStar d m p.2 v * dVStar d m p.2 w + dVStar d m p.2 v * dUStar d m p.2 w) := by
  have h := (D_ne_zero_iff hp).2 hp'
  rw [planeForm_apply, dUStar_apply, dUStar_apply, dVStar_apply, dVStar_apply]
  field_simp
  ring

/-- **(MetricEd)** on the plane (`:768`): `-D (dv^*)² + dv^* ⊗ dr + dr ⊗ dv^*`. -/
theorem planeForm_eddington (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v w : ℝ × ℝ) :
    planeForm d m p v w = -(D d m p.2 * (dVStar d m p.2 v * dVStar d m p.2 w)) + (dVStar d m p.2 v * w.2 + v.2 * dVStar d m p.2 w) := by
  have h := (D_ne_zero_iff hp).2 hp'
  rw [planeForm_apply, dVStar_apply, dVStar_apply]
  field_simp
  ring

/-- **The form of `g_max`** (`:750`): `-D dt² + D⁻¹ dr² = -(2 r₊/((d-2) F̃′(r))) (du ⊗ dv + dv ⊗ du)`, with `du`, `dv` the differentials of `kruskalU`, `kruskalV`. -/
theorem planeForm_kruskal (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v w : ℝ × ℝ) :
    planeForm d m p v w = -(2 * rPlus d m / (((d : ℝ) - 2) * deriv (tildeF d m c) p.2)) *
      (fderiv ℝ (kruskalU d m c) p v * fderiv ℝ (kruskalV d m c) p w + fderiv ℝ (kruskalV d m c) p v * fderiv ℝ (kruskalU d m c) p w) := by
  have h1 := (scale_pos (d := d) (m := m)).ne'
  have h2 := (sub_two_pos (d := d)).ne'
  have h3 := (D_ne_zero_iff hp).2 hp'
  have h4 := kruskal_mul (c := c) hp'
  have h5 : deriv (tildeF d m c) p.2 = -(kruskalU d m c p * kruskalV d m c p) / (scale d m * D d m p.2) := by
    rw [h4]
    rcases hp'.lt_or_gt with h | h
    · have h6 : tildeF d m c =ᶠ[𝓝 p.2] fun r ↦ -Real.exp (rStar d m c r / scale d m) := by
        filter_upwards [Iio_mem_nhds h] with r hr using tildeF_eq_neg_exp hr
      rw [h6.deriv_eq, (HasDerivAt.fun_neg ((hasDerivAt_rStar hc hp hp').div_const (scale d m)).exp).deriv, tildeF_eq_neg_exp h]
      field_simp
    · have h6 : tildeF d m c =ᶠ[𝓝 p.2] fun r ↦ Real.exp (rStar d m c r / scale d m) := by
        filter_upwards [Ioi_mem_nhds h] with r hr using tildeF_eq_exp hr
      rw [h6.deriv_eq, (((hasDerivAt_rStar hc hp hp').div_const (scale d m)).exp).deriv, tildeF_eq_exp h]
      field_simp
  have h7 : kruskalU d m c p ≠ 0 := by
    unfold kruskalU
    exact mul_ne_zero (by split_ifs <;> norm_num) (Real.exp_pos _).ne'
  have h8 := (kruskalV_pos (d := d) (m := m) c p).ne'
  have h9 : 2 * rPlus d m / (((d : ℝ) - 2) * deriv (tildeF d m c) p.2) = 2 * scale d m / deriv (tildeF d m c) p.2 := by
    unfold scale; field_simp
  rw [h9, h5, (hasFDerivAt_kruskalU hc hp hp').fderiv, (hasFDerivAt_kruskalV hc hp hp').fderiv, planeForm_null hp hp']
  simp only [smul_apply, smul_eq_mul]
  field_simp

/-- **(MetricEd)** (`:766–769`) for `g_ext`, with `r² γ̊`, `γ̊` the metric of `S^{d-1}`. -/
theorem extMetric_eddington (x : Exterior d m) (v w : Model d) : (extMetric d m).form x v w =
    -(D d m x.1.1.2 * (dVStar d m x.1.1.2 v.1 * dVStar d m x.1.1.2 w.1)) + (dVStar d m x.1.1.2 v.1 * w.1.2 + v.1.2 * dVStar d m x.1.1.2 w.1) +
      x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2 :=
  congrArg (· + x.1.1.2 ^ 2 * sphForm d x.2 v.2 w.2) (planeForm_eddington (ext_radius_pos x.1) (ne_of_gt x.1.2) v.1 w.1)

/-! ### Differentials and regularity on the regions -/

section Lift

omit hd hm

variable {W : Opens (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} [Fact (3 ≤ d)]

/-- A function of `(t, r)`, read on `W × S^{d-1}`: its differential. -/
theorem hasMFDerivAt_lift {x : W × Sph d} {L : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivAt φ L x.1.1) :
    HasMFDerivAt 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) (fun x : W × Sph d ↦ φ x.1.1) x (L ∘L ContinuousLinearMap.fst ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin (d - 1)))) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : W → ℝ × ℝ) x.1 (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    have h2 := chartAt_opens_symm_eventuallyEq (E := ℝ × ℝ) x.1 x.1 (mem_chart_source (ℝ × ℝ) x.1.1)
    exact (hasFDerivAt_id (𝕜 := ℝ) x.1.1).hasFDerivWithinAt.congr_of_eventuallyEq (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds h2) fun y hy ↦ hy) h2.self_of_nhds
  exact h.hasMFDerivAt.comp x (h1.comp x (WarpedProduct.hasMFDerivAt_fst x))

theorem contMDiff_lift {n : ℕ∞ω} (h : ContDiffOn ℝ n φ W) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) n (fun x : W × Sph d ↦ φ x.1.1) := fun x ↦
  ((contMDiffAt_iff_contDiffAt.2 (h.contDiffAt (W.isOpen.mem_nhds x.1.2))).comp x ((contMDiff_subtype_val (U := W) x.1).comp x (WarpedProduct.contMDiff_fst x)))

end Lift

theorem contDiffOn_vStar_uStar (hc : 0 ≤ c) {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, 0 < p.2 ∧ p.2 ≠ rPlus d m) :
    ContDiffOn ℝ ∞ (vStar d m c) U ∧ ContDiffOn ℝ ∞ (uStar d m c) U := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ rStar d m c p.2) U := (contDiffOn_rStar hc).comp contDiffOn_snd fun p hp ↦ ⟨(hU p hp).1, (hU p hp).2⟩
  exact ⟨contDiffOn_fst.add h1, h1.sub contDiffOn_fst⟩

/-- **`v^*` is smooth on `M_ext`**. -/
theorem contMDiff_vStar_ext (hc : 0 ≤ c) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Exterior d m ↦ vStar d m c x.1.1) :=
  contMDiff_lift (contDiffOn_vStar_uStar hc fun _ hp ↦ ⟨rPlus_pos.trans hp, ne_of_gt hp⟩).1

theorem contMDiff_uStar_ext (hc : 0 ≤ c) : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Exterior d m ↦ uStar d m c x.1.1) :=
  contMDiff_lift (contDiffOn_vStar_uStar hc fun _ hp ↦ ⟨rPlus_pos.trans hp, ne_of_gt hp⟩).2

/-- **`v^*_int`, `u^*_int` are smooth on `M_int`**. -/
theorem contMDiff_vStarInt : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Interior d m ↦ vStarInt d m x.1.1) :=
  contMDiff_lift ((((contDiffOn_vStar_uStar (c := 0) le_rfl fun _ hp ↦ ⟨hp.1, hp.2.ne⟩).1).sub (contDiffOn_const (c := rStar d m 0 0))).congr
    fun p hp ↦ by rw [(vStar_eq_add le_rfl hp.1.le hp.2).1, add_sub_cancel_right])

theorem contMDiff_uStarInt : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Interior d m ↦ uStarInt d m x.1.1) :=
  contMDiff_lift ((((contDiffOn_vStar_uStar (c := 0) le_rfl fun _ hp ↦ ⟨hp.1, hp.2.ne⟩).2).sub (contDiffOn_const (c := rStar d m 0 0))).congr
    fun p hp ↦ by rw [(vStar_eq_add le_rfl hp.1.le hp.2).2, add_sub_cancel_right])

/-- `grad v^*` is null: a vector of the plane is null if and only if it is tangent to a level of `v^*` or of `u^*`. -/
theorem planeForm_self_eq_zero_iff (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v : ℝ × ℝ) : planeForm d m p v v = 0 ↔ dVStar d m p.2 v = 0 ∨ dUStar d m p.2 v = 0 := by
  have h := (D_ne_zero_iff hp).2 hp'
  have h1 : planeForm d m p v v = D d m p.2 * (dVStar d m p.2 v * dUStar d m p.2 v) := by rw [planeForm_null hp hp']; ring
  rw [h1, mul_eq_zero, mul_eq_zero]
  simp [h]

/-! ### What increases in the exterior -/

private theorem lift_mfderiv {W : Opens (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} {x : W × Sph d} {L : ℝ × ℝ →L[ℝ] ℝ} (h : HasFDerivAt φ L x.1.1) (v : Model d) :
    (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) (fun x : W × Sph d ↦ φ x.1.1) x v : ℝ) = L v.1 :=
  congrArg (fun A : Model d →L[ℝ] ℝ ↦ A v) (hasMFDerivAt_lift h).mfderiv

/-- For a future timelike vector of `M_ext`, `dt > 0`, `dv^* > 0` and `du^* < 0`. -/
theorem ext_dual_pos {x : Exterior d m} {v : Model d} (hv : (extTime d m).IsFutureTimelike (x := x) v) :
    0 < v.1.1 ∧ 0 < dVStar d m x.1.1.2 v.1 ∧ dUStar d m x.1.1.2 v.1 < 0 := by
  obtain ⟨h1, h2⟩ := extTime_isFutureTimelike_iff.1 hv
  have h3 := D_pos x.1.2
  have h4 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  have h5 : |(D d m x.1.1.2)⁻¹ * v.1.2| < v.1.1 := by
    refine abs_lt_of_sq_lt_sq ?_ h1.le
    have h6 : (D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 < D d m x.1.1.2 * v.1.1 ^ 2 := by linarith
    have h7 := mul_lt_mul_of_pos_left h6 (inv_pos.2 h3)
    rw [inv_mul_cancel_left₀ h3.ne'] at h7
    linarith [mul_pow (D d m x.1.1.2)⁻¹ v.1.2 2]
  rw [abs_lt] at h5
  exact ⟨h1, by rw [dVStar_apply]; linarith [h5.1], by rw [dUStar_apply]; linarith [h5.2]⟩

/-- For a future causal vector of `M_ext`, `dt > 0`, `dv^* ≥ 0` and `du^* ≤ 0`. -/
theorem ext_dual_nonneg {x : Exterior d m} {v : Model d} (hv : (extTime d m).IsFutureCausal (x := x) v) :
    0 < v.1.1 ∧ 0 ≤ dVStar d m x.1.1.2 v.1 ∧ dUStar d m x.1.1.2 v.1 ≤ 0 := by
  obtain ⟨h1, h2⟩ := extTime_isFutureCausal_iff.1 hv
  have h3 := D_pos x.1.2
  have h4 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  have h5 : |(D d m x.1.1.2)⁻¹ * v.1.2| ≤ v.1.1 := by
    refine abs_le_of_sq_le_sq ?_ h1.le
    have h6 : (D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 ≤ D d m x.1.1.2 * v.1.1 ^ 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (inv_pos.2 h3).le
    rw [inv_mul_cancel_left₀ h3.ne'] at h7
    linarith [mul_pow (D d m x.1.1.2)⁻¹ v.1.2 2]
  rw [abs_le] at h5
  exact ⟨h1, by rw [dVStar_apply]; linarith [h5.1], by rw [dUStar_apply]; linarith [h5.2]⟩

variable {U : Opens (Exterior d m)} {x y : Exterior d m}

omit hm in
theorem contMDiff_t_ext : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Exterior d m ↦ x.1.1.1) := contMDiff_lift (φ := Prod.fst) contDiffOn_fst

/-- **`x ≪_U y` in `M_ext` gives `t(x) < t(y)`, `v^*(x) < v^*(y)`, `u^*(y) < u^*(x)`**, in every open `U`. -/
theorem ext_lt_of_lt (hc : 0 ≤ c) (hxy : (extTime d m).causality.lt U x y) :
    x.1.1.1 < y.1.1.1 ∧ vStar d m c x.1.1 < vStar d m c y.1.1 ∧ uStar d m c y.1.1 < uStar d m c x.1.1 := by
  refine ⟨TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Exterior d m ↦ x.1.1.1) (contMDiff_t_ext.of_le one_le_infty) (fun x v hv ↦ ?_) hxy,
    TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Exterior d m ↦ vStar d m c x.1.1) ((contMDiff_vStar_ext hc).of_le one_le_infty) (fun x v hv ↦ ?_) hxy, ?_⟩
  · exact (lift_mfderiv hasFDerivAt_fst v).symm ▸ (ext_dual_pos hv).1
  · exact (lift_mfderiv (hasFDerivAt_vStar hc (ext_radius_pos x.1) (ne_of_gt x.1.2)) v).symm ▸ (ext_dual_pos hv).2.1
  · refine neg_lt_neg_iff.1 (TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Exterior d m ↦ -uStar d m c x.1.1) ((contMDiff_uStar_ext hc).neg.of_le one_le_infty) (fun x v hv ↦ ?_) hxy)
    have h1 := lift_mfderiv (x := x) (φ := fun p ↦ -uStar d m c p) (hasFDerivAt_uStar hc (ext_radius_pos x.1) (ne_of_gt x.1.2)).neg v
    exact h1.symm ▸ neg_pos.2 (ext_dual_pos hv).2.2

/-- **`x ≤_U y` in `M_ext`** gives `x = y` or `t(x) < t(y)`, and `v^*(x) ≤ v^*(y)`, `u^*(y) ≤ u^*(x)`. -/
theorem ext_le_of_le (hc : 0 ≤ c) (hxy : (extTime d m).causality.le U x y) :
    (x = y ∨ x.1.1.1 < y.1.1.1) ∧ vStar d m c x.1.1 ≤ vStar d m c y.1.1 ∧ uStar d m c y.1.1 ≤ uStar d m c x.1.1 := by
  have ht : ∀ (x : Exterior d m) (v : TangentSpace 𝓘(ℝ, Model d) x), (extTime d m).IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) (fun x : Exterior d m ↦ x.1.1.1) x v :=
    fun x v hv ↦ (lift_mfderiv hasFDerivAt_fst v).symm ▸ (ext_dual_nonneg hv).1
  have ht' := contMDiff_t_ext (d := d) (m := m) |>.of_le one_le_infty
  refine ⟨TimeOrientation.eq_or_lt_of_le_of_mfderiv_pos ht' ht hxy,
    TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : Exterior d m ↦ vStar d m c x.1.1) ((contMDiff_vStar_ext hc).of_le one_le_infty) ht' (fun x v hv ↦ ?_) ht hxy, ?_⟩
  · exact (lift_mfderiv (hasFDerivAt_vStar hc (ext_radius_pos x.1) (ne_of_gt x.1.2)) v).symm ▸ (ext_dual_nonneg hv).2.1
  · refine neg_le_neg_iff.1 (TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : Exterior d m ↦ -uStar d m c x.1.1) ((contMDiff_uStar_ext hc).neg.of_le one_le_infty) ht' (fun x v hv ↦ ?_) ht hxy)
    have h1 := lift_mfderiv (x := x) (φ := fun p ↦ -uStar d m c p) (hasFDerivAt_uStar hc (ext_radius_pos x.1) (ne_of_gt x.1.2)).neg v
    exact h1.symm ▸ neg_nonneg.2 (ext_dual_nonneg hv).2.2

/-- `x ≪ y` in `M_ext` gives `|r^*(y) - r^*(x)| < t(y) - t(x)`. -/
theorem ext_abs_lt_of_lt (hc : 0 ≤ c) (hxy : (extTime d m).causality.lt U x y) : |rStar d m c y.1.1.2 - rStar d m c x.1.1.2| < y.1.1.1 - x.1.1.1 := by
  obtain ⟨-, h1, h2⟩ := ext_lt_of_lt hc hxy
  unfold vStar at h1; unfold uStar at h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- `x ≤ y` in `M_ext` gives `|r^*(y) - r^*(x)| ≤ t(y) - t(x)`. -/
theorem ext_abs_le_of_le (hc : 0 ≤ c) (hxy : (extTime d m).causality.le U x y) : |rStar d m c y.1.1.2 - rStar d m c x.1.1.2| ≤ y.1.1.1 - x.1.1.1 := by
  obtain ⟨-, h1, h2⟩ := ext_le_of_le hc hxy
  unfold vStar at h1; unfold uStar at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

variable {n : ℕ∞ω} {I : Set ℝ} {γ : ℝ → Exterior d m}

/-- **Along a future-directed timelike curve of `M_ext`** (Definitions 2.1, 2.2), `t`, `v^*`, `-u^*` and the coordinates `u`, `v` of region I increase strictly. -/
theorem ext_strictMonoOn (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (extTime d m).IsFutureDirectedCurve n I γ) :
    StrictMonoOn (fun s ↦ (γ s).1.1.1) I ∧ StrictMonoOn (fun s ↦ vStar d m c (γ s).1.1) I ∧ StrictAntiOn (fun s ↦ uStar d m c (γ s).1.1) I ∧
      StrictMonoOn (fun s ↦ kruskalU d m c (γ s).1.1) I ∧ StrictMonoOn (fun s ↦ kruskalV d m c (γ s).1.1) I := by
  have h1 := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2
  have h2 : ∀ {s s'}, s ∈ I → s' ∈ I → s < s' → _ := fun hs hs' hss ↦ ext_lt_of_lt hc (h1.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' hss)
  have h3 : 0 < 2 * scale d m := mul_pos two_pos scale_pos
  refine ⟨fun s hs s' hs' h ↦ (h2 hs hs' h).1, fun s hs s' hs' h ↦ (h2 hs hs' h).2.1, fun s hs s' hs' h ↦ (h2 hs hs' h).2.2, fun s hs s' hs' h ↦ ?_, fun s hs s' hs' h ↦ ?_⟩
  · change kruskalU d m c _ < kruskalU d m c _
    rw [kruskalU_eq_of_lt c (γ s).1.2, kruskalU_eq_of_lt c (γ s').1.2]
    exact neg_lt_neg (Real.exp_lt_exp.2 (div_lt_div_of_pos_right (h2 hs hs' h).2.2 h3))
  · exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right (h2 hs hs' h).2.1 h3)

/-- `M_ext` is causal. -/
theorem extTime_isCausal : (extTime d m).causality.IsCausal := fun x y h1 h2 ↦ by
  rcases (ext_le_of_le (c := 0) le_rfl h1).1 with h | h
  · exact h
  · rcases (ext_le_of_le (c := 0) le_rfl h2).1 with h' | h'
    · exact h'.symm
    · exact absurd h h'.not_gt

/-! ### What increases in the interior -/

/-- For a future timelike vector of `M_int`, `dr < 0`, `dv^* > 0` and `du^* > 0`. -/
theorem int_dual_pos {x : Interior d m} {v : Model d} (hv : (intTime d m).IsFutureTimelike (x := x) v) :
    v.1.2 < 0 ∧ 0 < dVStar d m x.1.1.2 v.1 ∧ 0 < dUStar d m x.1.1.2 v.1 := by
  obtain ⟨h1, h2⟩ := intTime_isFutureTimelike_iff.1 hv
  have h3 := D_neg x.1.2.1 x.1.2.2
  have h4 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  have h5 : |v.1.1| < (D d m x.1.1.2)⁻¹ * v.1.2 := by
    refine abs_lt_of_sq_lt_sq ?_ (mul_pos_of_neg_of_neg (inv_lt_zero.2 h3) h1).le
    have h6 : -D d m x.1.1.2 * v.1.1 ^ 2 < -(D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 := by linarith
    have h7 := mul_lt_mul_of_pos_left h6 (neg_pos.2 (inv_lt_zero.2 h3))
    rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h3.ne, one_mul] at h7
    linarith [mul_pow (D d m x.1.1.2)⁻¹ v.1.2 2]
  rw [abs_lt] at h5
  exact ⟨h1, by rw [dVStar_apply]; linarith [h5.1], by rw [dUStar_apply]; linarith [h5.2]⟩

/-- For a future causal vector of `M_int`, `dr < 0`, `dv^* ≥ 0` and `du^* ≥ 0`. -/
theorem int_dual_nonneg {x : Interior d m} {v : Model d} (hv : (intTime d m).IsFutureCausal (x := x) v) :
    v.1.2 < 0 ∧ 0 ≤ dVStar d m x.1.1.2 v.1 ∧ 0 ≤ dUStar d m x.1.1.2 v.1 := by
  obtain ⟨h1, h2⟩ := intTime_isFutureCausal_iff.1 hv
  have h3 := D_neg x.1.2.1 x.1.2.2
  have h4 : 0 ≤ x.1.1.2 ^ 2 * sphForm d x.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
  have h5 : |v.1.1| ≤ (D d m x.1.1.2)⁻¹ * v.1.2 := by
    refine abs_le_of_sq_le_sq ?_ (mul_pos_of_neg_of_neg (inv_lt_zero.2 h3) h1).le
    have h6 : -D d m x.1.1.2 * v.1.1 ^ 2 ≤ -(D d m x.1.1.2)⁻¹ * v.1.2 ^ 2 := by linarith
    have h7 := mul_le_mul_of_nonneg_left h6 (neg_pos.2 (inv_lt_zero.2 h3)).le
    rw [← mul_assoc, neg_mul_neg, inv_mul_cancel₀ h3.ne, one_mul] at h7
    linarith [mul_pow (D d m x.1.1.2)⁻¹ v.1.2 2]
  rw [abs_le] at h5
  exact ⟨h1, by rw [dVStar_apply]; linarith [h5.1], by rw [dUStar_apply]; linarith [h5.2]⟩

section Interior

variable {U : Opens (Interior d m)} {x y : Interior d m} {γ : ℝ → Interior d m}

omit hd hm in
theorem contMDiff_neg_r_int [Fact (3 ≤ d)] : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) ∞ (fun x : Interior d m ↦ -x.1.1.2) := contMDiff_lift (φ := fun p ↦ -p.2) contDiffOn_snd.neg

/-- **`x ≪_U y` in `M_int` gives `r(y) < r(x)`, `v^*_int(x) < v^*_int(y)`, `u^*_int(x) < u^*_int(y)`**, in every open `U`. -/
theorem int_lt_of_lt (hxy : (intTime d m).causality.lt U x y) :
    y.1.1.2 < x.1.1.2 ∧ vStarInt d m x.1.1 < vStarInt d m y.1.1 ∧ uStarInt d m x.1.1 < uStarInt d m y.1.1 := by
  refine ⟨neg_lt_neg_iff.1 (TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Interior d m ↦ -x.1.1.2) (contMDiff_neg_r_int.of_le one_le_infty) (fun x v hv ↦ ?_) hxy),
    TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Interior d m ↦ vStarInt d m x.1.1) (contMDiff_vStarInt.of_le one_le_infty) (fun x v hv ↦ ?_) hxy,
    TimeOrientation.lt_of_lt_of_mfderiv_pos (f := fun x : Interior d m ↦ uStarInt d m x.1.1) (contMDiff_uStarInt.of_le one_le_infty) (fun x v hv ↦ ?_) hxy⟩
  · exact (lift_mfderiv (x := x) (φ := fun p ↦ -p.2) hasFDerivAt_snd.neg v).symm ▸ neg_pos.2 (int_dual_pos hv).1
  · exact (lift_mfderiv (hasFDerivAt_vStarInt x.1.2.1 x.1.2.2) v).symm ▸ (int_dual_pos hv).2.1
  · exact (lift_mfderiv (hasFDerivAt_uStarInt x.1.2.1 x.1.2.2) v).symm ▸ (int_dual_pos hv).2.2

/-- **`x ≤_U y` in `M_int`** gives `x = y` or `r(y) < r(x)`, and `v^*_int(x) ≤ v^*_int(y)`, `u^*_int(x) ≤ u^*_int(y)`. -/
theorem int_le_of_le (hxy : (intTime d m).causality.le U x y) :
    (x = y ∨ y.1.1.2 < x.1.1.2) ∧ vStarInt d m x.1.1 ≤ vStarInt d m y.1.1 ∧ uStarInt d m x.1.1 ≤ uStarInt d m y.1.1 := by
  have ht : ∀ (x : Interior d m) (v : TangentSpace 𝓘(ℝ, Model d) x), (intTime d m).IsFutureCausal v → (0 : ℝ) < mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ) (fun x : Interior d m ↦ -x.1.1.2) x v :=
    fun x v hv ↦ (lift_mfderiv (x := x) (φ := fun p ↦ -p.2) hasFDerivAt_snd.neg v).symm ▸ neg_pos.2 (int_dual_nonneg hv).1
  have ht' := contMDiff_neg_r_int (d := d) (m := m) |>.of_le one_le_infty
  refine ⟨(TimeOrientation.eq_or_lt_of_le_of_mfderiv_pos ht' ht hxy).imp id neg_lt_neg_iff.1,
    TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : Interior d m ↦ vStarInt d m x.1.1) (contMDiff_vStarInt.of_le one_le_infty) ht' (fun x v hv ↦ ?_) ht hxy,
    TimeOrientation.le_of_le_of_mfderiv_nonneg (f := fun x : Interior d m ↦ uStarInt d m x.1.1) (contMDiff_uStarInt.of_le one_le_infty) ht' (fun x v hv ↦ ?_) ht hxy⟩
  · exact (lift_mfderiv (hasFDerivAt_vStarInt x.1.2.1 x.1.2.2) v).symm ▸ (int_dual_nonneg hv).2.1
  · exact (lift_mfderiv (hasFDerivAt_uStarInt x.1.2.1 x.1.2.2) v).symm ▸ (int_dual_nonneg hv).2.2

/-- `x ≪ y` in `M_int` gives `|t(y) - t(x)| < r^*_int(y) - r^*_int(x)`. -/
theorem int_abs_lt_of_lt (hxy : (intTime d m).causality.lt U x y) : |y.1.1.1 - x.1.1.1| < rStarInt d m y.1.1.2 - rStarInt d m x.1.1.2 := by
  obtain ⟨-, h1, h2⟩ := int_lt_of_lt hxy
  unfold vStarInt at h1; unfold uStarInt at h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- `x ≤ y` in `M_int` gives `|t(y) - t(x)| ≤ r^*_int(y) - r^*_int(x)`. -/
theorem int_abs_le_of_le (hxy : (intTime d m).causality.le U x y) : |y.1.1.1 - x.1.1.1| ≤ rStarInt d m y.1.1.2 - rStarInt d m x.1.1.2 := by
  obtain ⟨-, h1, h2⟩ := int_le_of_le hxy
  unfold vStarInt at h1; unfold uStarInt at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Along a future-directed timelike curve of `M_int`** (Definitions 2.1, 2.2), `r` decreases strictly (`:1453`), and `v^*_int`, `u^*_int` and the coordinates `u`, `v` of region II increase
strictly. -/
theorem int_strictMonoOn (hn : n ≠ 0) (hc : 0 ≤ c) (hγ : (intTime d m).IsFutureDirectedCurve n I γ) :
    StrictAntiOn (fun s ↦ (γ s).1.1.2) I ∧ StrictMonoOn (fun s ↦ vStarInt d m (γ s).1.1) I ∧ StrictMonoOn (fun s ↦ uStarInt d m (γ s).1.1) I ∧
      StrictMonoOn (fun s ↦ kruskalU d m c (γ s).1.1) I ∧ StrictMonoOn (fun s ↦ kruskalV d m c (γ s).1.1) I := by
  have h1 := ((TimeOrientation.isFutureDirectedCurve_iff hn).1 hγ).2
  have h2 : ∀ {s s'}, s ∈ I → s' ∈ I → s < s' → _ := fun hs hs' hss ↦ int_lt_of_lt (h1.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hs hs' hss)
  have h3 : 0 < 2 * scale d m := mul_pos two_pos scale_pos
  refine ⟨fun s hs s' hs' h ↦ (h2 hs hs' h).1, fun s hs s' hs' h ↦ (h2 hs hs' h).2.1, fun s hs s' hs' h ↦ (h2 hs hs' h).2.2, fun s hs s' hs' h ↦ ?_, fun s hs s' hs' h ↦ ?_⟩
  · change kruskalU d m c _ < kruskalU d m c _
    rw [kruskalU_eq_of_gt c (γ s).1.2.2, kruskalU_eq_of_gt c (γ s').1.2.2, (vStar_eq_add hc (γ s).1.2.1.le (γ s).1.2.2).2, (vStar_eq_add hc (γ s').1.2.1.le (γ s').1.2.2).2]
    exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right (add_lt_add_left (h2 hs hs' h).2.2 _) h3)
  · change kruskalV d m c _ < kruskalV d m c _
    rw [kruskalV, kruskalV, (vStar_eq_add hc (γ s).1.2.1.le (γ s).1.2.2).1, (vStar_eq_add hc (γ s').1.2.1.le (γ s').1.2.2).1]
    exact Real.exp_lt_exp.2 (div_lt_div_of_pos_right (add_lt_add_left (h2 hs hs' h).2.1 _) h3)

/-- `M_int` is causal. -/
theorem intTime_isCausal : (intTime d m).causality.IsCausal := fun x y h1 h2 ↦ by
  rcases (int_le_of_le h1).1 with h | h
  · exact h
  · rcases (int_le_of_le h2).1 with h' | h'
    · exact h'.symm
    · exact absurd h h'.not_gt

end Interior

end Schwarzschild
end Lorentz
