import Lorentz.FlrwHyperbolicModel.Space

/-!
# FLRW spacetimes with `K = -1` are open parts of a light cone, up to a conformal factor

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (Footnote 12, `:875–876`) Note that the exact Milne spacetime has the same conformal metric h. Exact Milne spacetime embeds isometrically into Minkowski spacetime.

`J` is an open interval of times, `t₀ ∈ J`, `a > 0` continuous on `J`, `ρ(t) = exp ∫_{t₀}^t dt'/a` (`flrwRadius`), `|X| = √(X₀² - |x|²)` the Lorentzian norm of `X = (X₀, x)` (`coneNorm`).

* **`coneDiffeo`**: `(t, x) ↦ ρ(t) (√(1 + |x|²), x)` is a diffeomorphism of `J × ℍ` onto `coneBand V ρ(J) = {X ∈ I⁺(0), |X| ∈ ρ(J)}`, of class C^{m+1} when `a` is of class C^m: C³ for the `a` of the paper.
* **`coneDiffeo_isConformalMap`**, `minkowskiForm_mfderiv_coneMap`: it pulls Minkowski's metric back to `(ρ/a)² (-dt² + a² h)`. `coneDiffeo_isCausalIso`: it is a causal isomorphism.
* `coneBand_causallyConvexIn`: the image is causally convex in Minkowski space. `convex_coneBand`: it is convex when `ρ(J)` is not bounded above;
  `not_convex_coneBand`: when `ρ(J)` is bounded above it is not, if `d ≥ 1`. Particle horizons do not matter for this: they concern the lower end of `ρ(J)`.
* `Ioc_subset_radiusInterval`, `exists_pos_le_of_not_hasNoHorizon`: `inf ρ(J) = 0` exactly when there are no particle horizons.

## Hypothesis checklist

| paper | here |
|---|---|
| `a` of class C² on `]0, ∞[` | ⚠ weakened: continuous on an open interval `J`, `m = 0`, for the causal isomorphism |
| `d ≥ 2` | ⚠ weakened: any inner product space |

## SCOPE (disclosed)

* The general lemma, a conformal diffeomorphism is a causal isomorphism, is `Metric.IsConformalMap.isCausalIso` (`Lorentz.BornInfeldCausal.Conformal`).
* `m` is a natural number or `∞`; the analytic class is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Polar coordinates in the light cone -/

/-- The Lorentzian norm `√(t² - |y|²)`. -/
def coneNorm {V : Type w} [NormedAddCommGroup V] (X : ℝ × V) : ℝ := √(X.1 ^ 2 - ‖X.2‖ ^ 2)

omit [InnerProductSpace ℝ V] in
theorem cone_radicand_pos {X : ℝ × V} (hX : ‖X.2‖ < X.1) : 0 < X.1 ^ 2 - ‖X.2‖ ^ 2 :=
  sub_pos.2 (pow_lt_pow_left₀ hX (norm_nonneg _) two_ne_zero)

omit [InnerProductSpace ℝ V] in
theorem coneNorm_pos {X : ℝ × V} (hX : ‖X.2‖ < X.1) : 0 < coneNorm X := Real.sqrt_pos.2 (cone_radicand_pos hX)

omit [InnerProductSpace ℝ V] in
theorem coneNorm_sq {X : ℝ × V} (hX : ‖X.2‖ < X.1) : coneNorm X ^ 2 = X.1 ^ 2 - ‖X.2‖ ^ 2 := Real.sq_sqrt (cone_radicand_pos hX).le

variable (V) in
/-- **The part `{|y| < t, |(t, y)| ∈ K}` of the future light cone of the origin**, `K` an open set of values of the Lorentzian norm. For `K = ]0, ∞[` it is the light cone. -/
def coneBand (K : Opens ℝ) : Opens (ℝ × V) :=
  ⟨{X | ‖X.2‖ < X.1 ∧ coneNorm X ∈ K}, by
    have h1 : IsOpen {X : ℝ × V | ‖X.2‖ < X.1} := isOpen_lt (by fun_prop) (by fun_prop)
    have h2 : Continuous (coneNorm (V := V)) := by unfold coneNorm; fun_prop
    exact h1.inter (K.isOpen.preimage h2)⟩

omit [InnerProductSpace ℝ V] in
theorem mem_coneBand {K : Opens ℝ} {X : ℝ × V} : X ∈ coneBand V K ↔ ‖X.2‖ < X.1 ∧ coneNorm X ∈ K := Iff.rfl

theorem coneNorm_smul_hypPoint {r : ℝ} (hr : 0 < r) (x : V) : coneNorm (r • hypPoint x) = r := by
  have h : (r • hypPoint x).1 ^ 2 - ‖(r • hypPoint x).2‖ ^ 2 = r ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, hypPoint, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mul_pow, mul_pow, hypW_sq]; ring
  rw [coneNorm, h, Real.sqrt_sq hr.le]

theorem smul_hypPoint_mem_cone {r : ℝ} (hr : 0 < r) (x : V) : ‖(r • hypPoint x).2‖ < (r • hypPoint x).1 := by
  simp only [Prod.smul_fst, Prod.smul_snd, hypPoint, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_mul_of_pos_left (norm_lt_hypW x) hr

theorem hypPoint_inv_smul {X : ℝ × V} (hX : ‖X.2‖ < X.1) : coneNorm X • hypPoint ((coneNorm X)⁻¹ • X.2) = X := by
  have h := coneNorm_pos hX
  have h1 : hypW ((coneNorm X)⁻¹ • X.2) = X.1 / coneNorm X := by
    have h2 : 1 + ‖(coneNorm X)⁻¹ • X.2‖ ^ 2 = (X.1 / coneNorm X) ^ 2 := by
      rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg h.le, div_pow]
      have := coneNorm_sq hX
      field_simp
      linarith
    rw [hypW, h2, Real.sqrt_sq (div_nonneg ((norm_nonneg _).trans hX.le) h.le)]
  refine Prod.ext ?_ ?_
  · change coneNorm X * hypW _ = _
    rw [h1]; field_simp
  · change coneNorm X • ((coneNorm X)⁻¹ • X.2) = X.2
    rw [smul_inv_smul₀ h.ne']

theorem contDiffAt_coneNorm {n : ℕ∞ω} {X : ℝ × V} (hX : ‖X.2‖ < X.1) : ContDiffAt ℝ n (coneNorm (V := V)) X :=
  ((contDiff_fst.pow 2).sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt.sqrt (cone_radicand_pos hX).ne'

omit [InnerProductSpace ℝ V] in
/-- **The Lorentzian norm does not decrease along `≤` in the cone.** -/
theorem coneNorm_le {X Y : ℝ × V} (hX : ‖X.2‖ < X.1) (h : ‖Y.2 - X.2‖ ≤ Y.1 - X.1) : ‖Y.2‖ < Y.1 ∧ coneNorm X ≤ coneNorm Y := by
  have h1 : ‖Y.2‖ ≤ ‖X.2‖ + ‖Y.2 - X.2‖ := by simpa using norm_add_le X.2 (Y.2 - X.2)
  have h2 : ‖X.2‖ ≤ ‖Y.2‖ + ‖Y.2 - X.2‖ := by simpa [norm_sub_rev] using norm_add_le Y.2 (X.2 - Y.2)
  have h3 := norm_nonneg X.2
  have h4 := norm_nonneg Y.2
  refine ⟨by linarith, Real.sqrt_le_sqrt ?_⟩
  nlinarith [mul_le_mul (show X.1 - ‖X.2‖ ≤ Y.1 - ‖Y.2‖ by linarith) (show X.1 + ‖X.2‖ ≤ Y.1 + ‖Y.2‖ by linarith) (by linarith) (by linarith)]

/-- **A band of the cone is causally convex in Minkowski space** when `K` is an interval, though it need not be convex (`not_convex_coneBand`). -/
theorem coneBand_causallyConvexIn {K : Opens ℝ} (hK : (K : Set ℝ).OrdConnected) : (minkowskiTime V).causality.CausallyConvexIn (coneBand V K : Set (ℝ × V)) ⊤ := by
  refine ⟨subset_univ _, fun p hp q hq z hz ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
  obtain ⟨h3, h4⟩ := coneNorm_le hp.1 (minkowskiTime_le_iff.1 h1)
  exact ⟨h3, hK.out hp.2 hq.2 ⟨h4, (coneNorm_le h3 (minkowskiTime_le_iff.1 h2)).2⟩⟩

/-- **The band is convex when `K` is not bounded above**, by the reverse triangle inequality. -/
theorem convex_coneBand {K : Opens ℝ} (hK : ∀ r ∈ K, Ici r ⊆ (K : Set ℝ)) : Convex ℝ (coneBand V K : Set (ℝ × V)) := by
  intro X hX Y hY b c hb hc hbc
  have h1 := coneNorm_pos hX.1
  have h2 := coneNorm_pos hY.1
  set r := coneNorm X with hr
  set s := coneNorm Y with hs
  have hc0 : ‖(b • X + c • Y).2‖ < (b • X + c • Y).1 := by
    have h3 : ‖b • X.2 + c • Y.2‖ ≤ b * ‖X.2‖ + c * ‖Y.2‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc]
    refine h3.trans_lt ?_
    change _ < b * X.1 + c * Y.1
    rcases hb.eq_or_lt with rfl | hb
    · obtain rfl : c = 1 := by linarith
      simpa using hY.1
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hX.1 hb) (mul_le_mul_of_nonneg_left hY.1.le hc)
  have hmin : min r s ∈ K := by rcases min_choice r s with h | h <;> rw [h]; exacts [hX.2, hY.2]
  refine ⟨hc0, hK _ hmin (Real.le_sqrt_of_sq_le ?_)⟩
  -- `|b X + c Y|² = b² r² + c² s² + 2 b c r s C ≥ (b r + c s)²`
  have eX := hypPoint_inv_smul hX.1
  have eY := hypPoint_inv_smul hY.1
  set x := (coneNorm X)⁻¹ • X.2
  set y := (coneNorm Y)⁻¹ • Y.2
  have h4 : ∀ Z : ℝ × V, Z.1 ^ 2 - ‖Z.2‖ ^ 2 = -minkowskiForm V Z Z := fun Z ↦ by rw [minkowskiForm_apply, real_inner_self_eq_norm_sq]; ring
  have h5 : (b • X + c • Y).1 ^ 2 - ‖(b • X + c • Y).2‖ ^ 2 = b ^ 2 * r ^ 2 + c ^ 2 * s ^ 2 + 2 * b * c * (r * s) * hypCosh x y := by
    rw [h4, ← eX, ← eY]
    have e1 : minkowskiForm V (hypPoint x) (hypPoint x) = -1 := by linarith [hypCosh_eq x x, hypCosh_self x]
    have e2 : minkowskiForm V (hypPoint y) (hypPoint y) = -1 := by linarith [hypCosh_eq y y, hypCosh_self y]
    have e3 : minkowskiForm V (hypPoint x) (hypPoint y) = -hypCosh x y := by linarith [hypCosh_eq x y]
    have e4 : minkowskiForm V (hypPoint y) (hypPoint x) = -hypCosh x y := by linarith [hypCosh_eq y x, hypCosh_comm x y]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, e1, e2, e3, e4]
    ring
  rw [h5]
  have h6 : min r s ≤ b * r + c * s := by
    have h7 := mul_le_mul_of_nonneg_left (min_le_left r s) hb
    have h8 := mul_le_mul_of_nonneg_left (min_le_right r s) hc
    have h9 : min r s = b * min r s + c * min r s := by rw [← add_mul, hbc, one_mul]
    linarith
  have h7 : 0 ≤ b * c * (r * s) * (hypCosh x y - 1) := mul_nonneg (mul_nonneg (mul_nonneg hb hc) (mul_pos h1 h2).le) (sub_nonneg.2 (one_le_hypCosh x y))
  linarith [pow_le_pow_left₀ (lt_min h1 h2).le h6 2, sq (b * r + c * s)]

/-- **The band is not convex when `K` is bounded above**, `d ≥ 1`: the midpoint of `r (√(1 + |x|²), x)` and `r (√(1 + |x|²), -x)` is `(r √(1 + |x|²), 0)`, whose Lorentzian norm is as large as one wants. -/
theorem not_convex_coneBand [Nontrivial V] {K : Opens ℝ} {r c : ℝ} (hr : 0 < r) (hrK : r ∈ K) (hK : ∀ s ∈ K, s ≤ c) : ¬ Convex ℝ (coneBand V K : Set (ℝ × V)) := by
  intro hc
  obtain ⟨x, hx⟩ := exists_norm_eq V (div_nonneg (hr.le.trans (hK r hrK)) hr.le)
  have h1 : ∀ y : V, r • hypPoint y ∈ (coneBand V K : Set (ℝ × V)) := fun y ↦ ⟨smul_hypPoint_mem_cone hr y, by rwa [coneNorm_smul_hypPoint hr]⟩
  have h2 := hK _ (hc (h1 x) (h1 (-x)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)).2
  have h3 : (1 / 2 : ℝ) • r • hypPoint x + (1 / 2 : ℝ) • r • hypPoint (-x) = (r * hypW x, 0) := by
    refine Prod.ext ?_ ?_
    · change (1 / 2 : ℝ) * (r * hypW x) + 1 / 2 * (r * hypW (-x)) = r * hypW x
      rw [hypW_neg]; ring
    · change (1 / 2 : ℝ) • r • x + (1 / 2 : ℝ) • r • (-x) = 0
      module
  have h4 : coneNorm ((r * hypW x, 0) : ℝ × V) = r * hypW x := by simp [coneNorm, Real.sqrt_sq (mul_pos hr (hypW_pos x)).le]
  rw [h3, h4] at h2
  have h5 := mul_lt_mul_of_pos_left (norm_lt_hypW x) hr
  rw [hx, mul_div_cancel₀ _ hr.ne'] at h5
  linarith

/-! ### The radius `e^{τ(t)}` -/

section Radius

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ}

variable (a t₀) in
/-- The radius `ρ(t) = exp ∫_{t₀}^t dt'/a`. -/
def flrwRadius (t : ℝ) : ℝ := Real.exp (flrwConformalTime a t₀ t)

theorem flrwRadius_pos (t : ℝ) : 0 < flrwRadius a t₀ t := Real.exp_pos _

@[simp] theorem flrwRadius_self : flrwRadius a t₀ t₀ = 1 := by simp [flrwRadius, flrwConformalTime]

variable (hJ : (J : Set ℝ).OrdConnected) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) (h₀ : t₀ ∈ J)
include hJ ha ha0 h₀

theorem hasDerivAt_flrwRadius {t : ℝ} (ht : t ∈ J) : HasDerivAt (flrwRadius a t₀) (flrwRadius a t₀ t * (a t)⁻¹) t :=
  (hasDerivAt_flrwConformalTime hJ ha ha0 h₀ ht).exp

theorem flrwRadius_strictMonoOn : StrictMonoOn (flrwRadius a t₀) J := fun s hs t ht hst ↦ by
  have h1 := flrwConformalTime_sub hJ ha ha0 h₀ hs ht
  have h2 := flrwConformalTime_pos hJ ha ha0 hs ht hst
  exact Real.exp_lt_exp.2 (by linarith)

omit h₀ in
/-- `τ` is of class C^{m+1} when `a` is of class C^m. -/
theorem contDiffOn_flrwConformalTime_succ (h₀ : t₀ ∈ J) {m : ℕ∞} (ham : ContDiffOn ℝ m a J) : ContDiffOn ℝ ((m : ℕ∞ω) + 1) (flrwConformalTime a t₀) J := by
  have hd := fun t ht ↦ hasDerivAt_flrwConformalTime hJ ha ha0 h₀ (t := t) ht
  rw [contDiffOn_succ_iff_deriv_of_isOpen J.isOpen]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
  exact (ham.inv fun u hu ↦ (ha0 u hu).ne').congr fun t ht ↦ (hd t ht).deriv

theorem contDiffOn_flrwRadius {m : ℕ∞} (ham : ContDiffOn ℝ m a J) : ContDiffOn ℝ ((m : ℕ∞ω) + 1) (flrwRadius a t₀) J :=
  (contDiffOn_flrwConformalTime_succ hJ ha ha0 h₀ ham).exp

theorem isOpenMap_flrwRadius : IsOpenMap ((J : Set ℝ).restrict (flrwRadius a t₀)) := by
  refine isOpenMap_iff_nhds_le.2 fun t ↦ ?_
  have h1 : HasStrictDerivAt (flrwRadius a t₀) (flrwRadius a t₀ t * (a t)⁻¹) t := by
    have h2 := ((contDiffOn_flrwRadius hJ ha ha0 h₀ (m := 0) (by simpa using ha)).contDiffAt (J.isOpen.mem_nhds t.2)).hasStrictDerivAt (by simp)
    rwa [(hasDerivAt_flrwRadius hJ ha ha0 h₀ t.2).deriv] at h2
  have h3 := h1.map_nhds_eq (mul_pos (flrwRadius_pos _) (inv_pos.2 (ha0 _ t.2))).ne'
  change 𝓝 (flrwRadius a t₀ t) ≤ map (flrwRadius a t₀ ∘ Subtype.val) (𝓝 t)
  rw [← Filter.map_map, map_nhds_subtype_coe_eq_nhds t.2 (J.isOpen.mem_nhds t.2), h3]

/-- The function `ρ` as a homeomorphism of `J` onto the open interval `ρ(J)`. -/
def flrwRadiusHomeo : OpenPartialHomeomorph ℝ ℝ :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict ((flrwRadius_strictMonoOn hJ ha ha0 h₀).injOn.toPartialEquiv (flrwRadius a t₀) J)
    (fun _ ht ↦ (hasDerivAt_flrwRadius hJ ha ha0 h₀ ht).continuousAt.continuousWithinAt) (isOpenMap_flrwRadius hJ ha ha0 h₀) J.isOpen

/-- **The open interval `]b, c[ = ρ(J)`** of the values of the radius. -/
def radiusInterval : Opens ℝ := ⟨flrwRadius a t₀ '' J, (flrwRadiusHomeo hJ ha ha0 h₀).open_target⟩

variable {hJ ha ha0 h₀}

theorem mem_radiusInterval {r : ℝ} : r ∈ radiusInterval hJ ha ha0 h₀ ↔ ∃ t ∈ J, flrwRadius a t₀ t = r := Iff.rfl

theorem flrwRadius_mem (t : J) : flrwRadius a t₀ t ∈ radiusInterval hJ ha ha0 h₀ := ⟨t, t.2, rfl⟩

theorem radiusInterval_pos {r : ℝ} (hr : r ∈ radiusInterval hJ ha ha0 h₀) : 0 < r := by
  obtain ⟨t, -, rfl⟩ := hr; exact flrwRadius_pos t

theorem one_mem_radiusInterval : (1 : ℝ) ∈ radiusInterval hJ ha ha0 h₀ := ⟨t₀, h₀, flrwRadius_self⟩

theorem ordConnected_radiusInterval : (radiusInterval hJ ha ha0 h₀ : Set ℝ).OrdConnected :=
  (hJ.isPreconnected.image _ fun _ ht ↦ (hasDerivAt_flrwRadius hJ ha ha0 h₀ ht).continuousAt.continuousWithinAt).ordConnected

/-- **Without particle horizons `b = 0`**: the radius takes all small positive values. -/
theorem Ioc_subset_radiusInterval (hH : HasNoHorizon J a) {r : ℝ} (hr : r ∈ radiusInterval hJ ha ha0 h₀) : Ioc 0 r ⊆ (radiusInterval hJ ha ha0 h₀ : Set ℝ) := fun s hs ↦ by
  obtain ⟨t, ht, -, h1⟩ := hH t₀ h₀ (-Real.log s)
  have h2 := flrwConformalTime_sub hJ ha ha0 h₀ ht h₀
  have h3 : flrwConformalTime a t₀ t₀ = 0 := intervalIntegral.integral_same
  refine ordConnected_radiusInterval.out ⟨t, ht, rfl⟩ hr ⟨?_, hs.2⟩
  rw [← Real.exp_log hs.1]
  exact Real.exp_le_exp.2 (by linarith)

/-- Conversely, with particle horizons the radii are bounded below by a positive number. -/
theorem exists_pos_le_of_not_hasNoHorizon (hH : ¬ HasNoHorizon J a) : ∃ b > 0, ∀ r ∈ radiusInterval hJ ha ha0 h₀, b ≤ r := by
  rw [HasNoHorizon] at hH
  push Not at hH
  obtain ⟨s, hs, L, hL⟩ := hH
  refine ⟨flrwRadius a t₀ s * Real.exp (-max L 0), mul_pos (flrwRadius_pos _) (Real.exp_pos _), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have h1 := flrwConformalTime_sub hJ ha ha0 h₀ ht hs
  rw [flrwRadius, flrwRadius, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rcases lt_or_ge t s with h | h
  · linarith [hL t ht h, le_max_left L 0]
  · rcases h.eq_or_lt with rfl | h
    · linarith [le_max_right L 0]
    · have h2 := flrwConformalTime_sub hJ ha ha0 h₀ hs ht
      linarith [flrwConformalTime_pos hJ ha ha0 hs ht h, le_max_right L 0]

end Radius

/-! ### The conformal diffeomorphism -/

section Map

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (hJ : (J : Set ℝ).OrdConnected) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) (h₀ : t₀ ∈ J)

/-- The map `(t, x) ↦ ρ(t) (√(1 + |x|²), x)` to Minkowski space. -/
def coneMap (a : ℝ → ℝ) (t₀ : ℝ) (z : J × V) : ℝ × V := flrwRadius a t₀ z.1 • hypPoint z.2

@[simp] theorem coneNorm_coneMap (z : J × V) : coneNorm (coneMap a t₀ z) = flrwRadius a t₀ z.1 := coneNorm_smul_hypPoint (flrwRadius_pos _) _

theorem coneMap_mem_cone (z : J × V) : ‖(coneMap a t₀ z).2‖ < (coneMap a t₀ z).1 := smul_hypPoint_mem_cone (flrwRadius_pos _) _

variable (V) in
/-- **`J × ℍ` and the band `{ρ(t)}` of the light cone are diffeomorphic**, of class C^{m+1} for `a` of class C^m: `(t, x) ↦ ρ(t) (√(1 + |x|²), x)`, `ρ(t) = exp ∫_{t₀}^t dt'/a`. -/
def coneDiffeo {m : ℕ∞} (ham : ContDiffOn ℝ m a J) : (J × V) ≃ₘ^((m : ℕ∞ω) + 1)⟮𝓘(ℝ, ℝ × V), 𝓘(ℝ, ℝ × V)⟯ (coneBand V (radiusInterval hJ ha ha0 h₀)) where
  toFun z := ⟨coneMap a t₀ z, coneMap_mem_cone z, by rw [coneNorm_coneMap]; exact flrwRadius_mem z.1⟩
  invFun X := (⟨(flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1), (flrwRadiusHomeo hJ ha ha0 h₀).map_target X.2.2⟩, (coneNorm X.1)⁻¹ • X.1.2)
  left_inv z := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change (flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm (coneMap a t₀ z)) = z.1
      rw [coneNorm_coneMap]; exact (flrwRadiusHomeo hJ ha ha0 h₀).left_inv z.1.2
    · change (coneNorm (coneMap a t₀ z))⁻¹ • (flrwRadius a t₀ z.1 • z.2) = z.2
      rw [coneNorm_coneMap, inv_smul_smul₀ (flrwRadius_pos _).ne']
  right_inv X := by
    refine Subtype.ext ?_
    change flrwRadius a t₀ ((flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1)) • hypPoint ((coneNorm X.1)⁻¹ • X.1.2) = X.1
    rw [show flrwRadius a t₀ ((flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1)) = coneNorm X.1 from (flrwRadiusHomeo hJ ha ha0 h₀).right_inv X.2.2, hypPoint_inv_smul X.2.1]
  contMDiff_toFun z := by
    refine contMDiffAt_opens_val_comp_iff.1 ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ((m : ℕ∞ω) + 1) (fun z : J × V ↦ flrwRadius a t₀ z.1) z :=
      ((contMDiffAt_subtype_iff (U := J)).2 (((contDiffOn_flrwRadius hJ ha ha0 h₀ ham).contDiffAt (J.isOpen.mem_nhds z.1.2)).contMDiffAt)).comp z (contMDiff_fst (E := ℝ) (E' := V) z)
    exact h1.smul ((contDiff_hypPoint.contMDiff.comp (contMDiff_snd (E := ℝ) (E' := V))) z)
  contMDiff_invFun X := by
    have hc := contDiffAt_coneNorm (n := (m : ℕ∞ω) + 1) X.2.1
    have hv : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) ((m : ℕ∞ω) + 1) (Subtype.val : coneBand V (radiusInterval hJ ha ha0 h₀) → ℝ × V) X := contMDiff_subtype_val X
    obtain ⟨t, ht, hte⟩ := X.2.2
    have h1 : ContDiffAt ℝ ((m : ℕ∞ω) + 1) (flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1) := by
      have h2 : (flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1) = t := by rw [← hte]; exact (flrwRadiusHomeo hJ ha ha0 h₀).left_inv ht
      refine (flrwRadiusHomeo hJ ha ha0 h₀).contDiffAt_symm_deriv (f₀' := flrwRadius a t₀ t * (a t)⁻¹) (mul_pos (flrwRadius_pos _) (inv_pos.2 (ha0 _ ht))).ne' X.2.2 ?_ ?_
      · rw [h2]; exact hasDerivAt_flrwRadius hJ ha ha0 h₀ ht
      · rw [h2]; exact (contDiffOn_flrwRadius hJ ha ha0 h₀ ham).contDiffAt (J.isOpen.mem_nhds ht)
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) ((m : ℕ∞ω) + 1) (fun X : coneBand V (radiusInterval hJ ha ha0 h₀) ↦ (coneNorm X.1)⁻¹ • X.1.2) X :=
      ((hc.inv (coneNorm_pos X.2.1).ne').smul contDiff_snd.contDiffAt).contMDiffAt.comp X hv
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ) ((m : ℕ∞ω) + 1) (fun X : coneBand V (radiusInterval hJ ha ha0 h₀) ↦ (flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1)) X :=
      (h1.comp X.1 hc).contMDiffAt.comp X hv
    have h5 := (contMDiffAt_opens_val_comp_iff (g := fun X : coneBand V (radiusInterval hJ ha ha0 h₀) ↦
      (⟨(flrwRadiusHomeo hJ ha ha0 h₀).symm (coneNorm X.1), (flrwRadiusHomeo hJ ha ha0 h₀).map_target X.2.2⟩ : J))).1 h4
    rw [modelWithCornersSelf_prod] at h3 h5 ⊢
    exact h5.prodMk h3

variable {hJ ha ha0 h₀}

@[simp] theorem coe_coneDiffeo {m : ℕ∞} (ham : ContDiffOn ℝ m a J) (z : J × V) : (coneDiffeo V hJ ha ha0 h₀ ham z : ℝ × V) = coneMap a t₀ z := rfl

/-- The differential of `coneMap` on `(s, b)`: `ρ (s/a) ι(x) + ρ dι_x b`. -/
theorem mfderiv_coneMap (hJ : (J : Set ℝ).OrdConnected) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) (h₀ : t₀ ∈ J) (z : J × V) (v : ℝ × V) :
    (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneMap (V := V) (J := J) a t₀) z v : ℝ × V) =
      (flrwRadius a t₀ z.1 * (a z.1)⁻¹ * v.1) • hypPoint z.2 + flrwRadius a t₀ z.1 • hypTan z.2 v.2 := by
  have h1 : HasFDerivAt (fun y : ℝ × V ↦ flrwRadius a t₀ y.1 • hypPoint y.2) _ (z.1.1, z.2) :=
    HasFDerivAt.fun_smul (HasFDerivAt.comp (g := flrwRadius a t₀) (f := (Prod.fst : ℝ × V → ℝ)) (z.1.1, z.2) (hasDerivAt_flrwRadius hJ ha ha0 h₀ z.1.2).hasFDerivAt hasFDerivAt_fst)
      (HasFDerivAt.comp (g := hypPoint (V := V)) (f := (Prod.snd : ℝ × V → V)) (z.1.1, z.2) (hasFDerivAt_hypPoint z.2) hasFDerivAt_snd)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) z.1 _ := ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := J)).mdifferentiable one_ne_zero z.1).hasMFDerivAt
  have h3 := hasMFDerivAt_prodMk_space (h2.comp z (hasMFDerivAt_fst (E := ℝ) (E' := V) z)) (hasMFDerivAt_snd (E := ℝ) (E' := V) z)
  have h4 := (HasMFDerivAt.comp z h1.hasMFDerivAt h3).mfderiv
  refine (congrArg (fun L : ℝ × V →L[ℝ] ℝ × V ↦ L v) h4).trans ?_
  have h5 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) z.1 v.1 : ℝ) = v.1 := mfderiv_opens_val J z.1 v.1
  have key : ∀ s : ℝ, s = v.1 → flrwRadius a t₀ z.1 • hypTan z.2 v.2 + (s • (flrwRadius a t₀ z.1 * (a z.1)⁻¹)) • hypPoint z.2 =
      (flrwRadius a t₀ z.1 * (a z.1)⁻¹ * v.1) • hypPoint z.2 + flrwRadius a t₀ z.1 • hypTan z.2 v.2 := by
    rintro _ rfl; rw [add_comm, smul_eq_mul, mul_comm v.1]
  exact key _ h5

/-- **`Φ^* m = (ρ/a)² (-dt² + a² h)`**, `m` the metric of Minkowski space. -/
theorem minkowskiForm_mfderiv_coneMap (hJ : (J : Set ℝ).OrdConnected) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) (h₀ : t₀ ∈ J) (z : J × V) (v w : ℝ × V) :
    minkowskiForm V (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneMap (V := V) (J := J) a t₀) z v : ℝ × V) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneMap (V := V) (J := J) a t₀) z w : ℝ × V) =
      (flrwRadius a t₀ z.1 / a z.1) ^ 2 * (flrwMetric J (hypMetric V) ha ha0).val z v w := by
  have h1 : (flrwMetric J (hypMetric V) ha ha0).val z v w = -(v.1 * w.1) + a z.1 ^ 2 * hypForm z.2 v.2 w.2 := rfl
  have h2 : ∀ x b : V, minkowskiForm V (hypTan x b) (hypPoint x) = 0 := fun x b ↦ by
    have := (hypW_pos x).ne'
    rw [minkowskiForm_apply]; simp only [hypTan_apply, hypPoint, real_inner_comm x b]; field_simp; ring
  have h2' : ∀ x b : V, minkowskiForm V (hypPoint x) (hypTan x b) = 0 := fun x b ↦ ((minkowski V).symm (0 : ℝ × V) _ _).trans (h2 x b)
  have h3 : ∀ x : V, minkowskiForm V (hypPoint x) (hypPoint x) = -1 := fun x ↦ by
    have := hypCosh_eq x x; rw [hypCosh_self] at this; linarith
  have ha' := (ha0 _ z.1.2).ne'
  rw [mfderiv_coneMap hJ ha ha0 h₀, mfderiv_coneMap hJ ha ha0 h₀, h1, hypForm_eq_minkowskiForm]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h2, h2', h3]
  field_simp
  ring

/-- **The FLRW metric with `K = -1` is conformal to Minkowski's.** -/
theorem coneDiffeo_isConformalMap {m : ℕ∞} (ham : ContDiffOn ℝ m a J) :
    (flrwMetric J (hypMetric V) ha ha0).IsConformalMap ((minkowski V).restrict (coneBand V (radiusInterval hJ ha ha0 h₀))) (coneDiffeo V hJ ha ha0 h₀ ham) := by
  have hC := (coneDiffeo V hJ ha ha0 h₀ ham).contMDiff
  refine ⟨hC.of_le le_add_self, fun z ↦ ⟨(flrwRadius a t₀ z.1 / a z.1) ^ 2, pow_pos (div_pos (flrwRadius_pos _) (ha0 _ z.1.2)) 2, fun v w ↦ ?_⟩⟩
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneDiffeo V hJ ha ha0 h₀ ham) z := hC.mdifferentiable (by simp) z
  rw [← minkowskiForm_mfderiv_coneMap hJ ha ha0 h₀]
  have h2 := fun v : ℝ × V ↦ mfderiv_opens_val_comp h1 v
  change minkowskiForm V (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneDiffeo V hJ ha ha0 h₀ ham) z v : ℝ × V) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneDiffeo V hJ ha ha0 h₀ ham) z w : ℝ × V) = _
  rw [← h2, ← h2]
  rfl

/-- It preserves the time orientations. -/
theorem coneDiffeo_preservesTimeOrientation {m : ℕ∞} (ham : ContDiffOn ℝ m a J) :
    (flrwTime J (hypMetric V) ha ha0).PreservesTimeOrientation ((minkowskiTime V).restrict (coneBand V (radiusInterval hJ ha ha0 h₀))) (coneDiffeo V hJ ha ha0 h₀ ham) := fun z ↦ by
  have hC := (coneDiffeo V hJ ha ha0 h₀ ham).contMDiff
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneDiffeo V hJ ha ha0 h₀ ham) z := hC.mdifferentiable (by simp) z
  change minkowskiForm V (1, 0) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneDiffeo V hJ ha ha0 h₀ ham) z ((1, 0) : ℝ × V) : ℝ × V) < 0
  rw [← mfderiv_opens_val_comp h1 (1, 0)]
  change minkowskiForm V (1, 0) (mfderiv 𝓘(ℝ, ℝ × V) 𝓘(ℝ, ℝ × V) (coneMap (V := V) (J := J) a t₀) z ((1, 0) : ℝ × V) : ℝ × V) < 0
  rw [mfderiv_coneMap hJ ha ha0 h₀, minkowskiForm_apply]
  simp only [map_zero, smul_zero, add_zero, Prod.smul_fst, hypPoint, inner_zero_left, smul_eq_mul, mul_one, one_mul, neg_lt_zero]
  exact mul_pos (mul_pos (flrwRadius_pos _) (inv_pos.2 (ha0 _ z.1.2))) (hypW_pos _)

/-- **It is a causal isomorphism onto the band of the light cone**: `≤_U` and `≪_U` correspond on every open set `U`. -/
theorem coneDiffeo_isCausalIso {m : ℕ∞} (ham : ContDiffOn ℝ m a J) :
    Causal.IsCausalIso (flrwTime J (hypMetric V) ha ha0).causality ((minkowskiTime V).restrict (coneBand V (radiusInterval hJ ha ha0 h₀))).causality
      (coneDiffeo V hJ ha ha0 h₀ ham).toHomeomorph :=
  (coneDiffeo_isConformalMap ham).isCausalIso (by simp) (coneDiffeo_preservesTimeOrientation ham)

end Map

end WarpedProduct

end Lorentz
