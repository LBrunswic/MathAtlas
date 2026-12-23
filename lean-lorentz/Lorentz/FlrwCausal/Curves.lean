import Lorentz.InteriorReach.Cauchy

/-!
# How far causal curves of `-dt² + a(t)² h` go, and how far they can go

Programme target T-loc-flrw-causal (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.6, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`.

* `flrwConformalTime a s t`: `∫_s^t dt'/a(t')`.
* **`flrwTime_norm_sub_le`**: along `(s, p) ≤ (t, q)` a map `j` of `F` to a Euclidean space, with `|dj(b)| ≤ K |b|_h`, moves by at most `K ∫_s^t dt'/a`.
* `JoinedWithSpeed h L`: any two points of `F` are joined by a C¹ curve over `[0, 1]` of speed at most `L`.
* **`flrwTime_lt_of_flrwConformalTime`**: then `(s, p) ≪ (t, q)` for all `p`, `q` as soon as `∫_s^t dt'/a > L` (`:725–736`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `J` an interval, `a > 0` continuous on `J` | ✓ carried; ⚠ weakened: the paper has `J = ]0, ∞[` and `a` of class C² |
| `F = S^d` with the round metric | ⚠ weakened: any `F` with a map `j` as above, or with `JoinedWithSpeed h L` |

## SCOPE (disclosed)

* `a` is continuous and positive on the interval `J`; `F` is any manifold with a Riemannian metric `h`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter MeasureTheory Relation
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u' v' w

namespace WarpedProduct

variable {J : Opens ℝ} {a : ℝ → ℝ}

/-! ### The conformal time -/

variable (a) in
/-- **The conformal time** `∫_{t₀}^t dt'/a(t')`. -/
def flrwConformalTime (t₀ t : ℝ) : ℝ := ∫ u in t₀..t, (a u)⁻¹

section Clock

variable (hJ : (J : Set ℝ).OrdConnected) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t)
include hJ ha ha0

theorem continuousOn_inv_scale {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : ContinuousOn (fun u ↦ (a u)⁻¹) (uIcc s t) :=
  (ha.inv₀ fun u hu ↦ (ha0 u hu).ne').mono (hJ.uIcc_subset hs ht)

theorem flrwConformalTime_sub {t₀ s t : ℝ} (h₀ : t₀ ∈ J) (hs : s ∈ J) (ht : t ∈ J) : flrwConformalTime a t₀ t - flrwConformalTime a t₀ s = flrwConformalTime a s t :=
  intervalIntegral.integral_interval_sub_left (continuousOn_inv_scale hJ ha ha0 h₀ ht).intervalIntegrable (continuousOn_inv_scale hJ ha ha0 h₀ hs).intervalIntegrable

theorem hasDerivAt_flrwConformalTime {t₀ t : ℝ} (h₀ : t₀ ∈ J) (ht : t ∈ J) : HasDerivAt (flrwConformalTime a t₀) (a t)⁻¹ t := by
  have hc : ContinuousOn (fun u ↦ (a u)⁻¹) J := ha.inv₀ fun u hu ↦ (ha0 u hu).ne'
  exact intervalIntegral.integral_hasDerivAt_right (continuousOn_inv_scale hJ ha ha0 h₀ ht).intervalIntegrable (hc.stronglyMeasurableAtFilter J.isOpen t ht)
    (hc.continuousAt (J.isOpen.mem_nhds ht))

theorem contDiffOn_flrwConformalTime {t₀ : ℝ} (h₀ : t₀ ∈ J) : ContDiffOn ℝ 1 (flrwConformalTime a t₀) J := by
  have hd := fun t ht ↦ hasDerivAt_flrwConformalTime hJ ha ha0 h₀ (t := t) ht
  rw [show (1 : ℕ∞ω) = 0 + 1 by simp, contDiffOn_succ_iff_deriv_of_isOpen J.isOpen]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact (ha.inv₀ fun u hu ↦ (ha0 u hu).ne').congr fun t ht ↦ (hd t ht).deriv

theorem flrwConformalTime_pos {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) : 0 < flrwConformalTime a s t :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuousOn_inv_scale hJ ha ha0 hs ht).intervalIntegrable
    (fun u hu ↦ inv_pos.2 (ha0 u (hJ.out hs ht (Ioo_subset_Icc_self hu)))) hst

end Clock

variable {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : Type v'} [TopologicalSpace F] [ChartedSpace E' F] [IsManifold 𝓘(ℝ, E') 1 F]
  {n : ℕ∞ω} {h : ContMDiffRiemannianMetric 𝓘(ℝ, E') n E' (fun x : F ↦ TangentSpace 𝓘(ℝ, E') x)} {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}

/-! ### How far a causal curve goes -/

section Bound

variable {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {j : F → W} {K : ℝ}

/-- **Along `(s, p) ≤ (t, q)` a map `j : F → W` with `|dj(b)| ≤ K |b|_h` moves by at most `K ∫_s^t dt'/a`**: the bound on `|σ̇|` of (3.7), integrated. -/
theorem flrwTime_norm_sub_le (hJ : (J : Set ℝ).OrdConnected) (hj : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, W) 1 j) (hK : 0 < K)
    (hjK : ∀ (q : F) (b : E'), ‖diffAt W E' j q b‖ ^ 2 ≤ K ^ 2 * formAt h.inner q b b) {U : Opens (J × F)} {x y : J × F}
    (hxy : (flrwTime J h ha ha0).causality.le U x y) : ‖j y.2 - j x.2‖ ≤ K * flrwConformalTime a x.1 y.1 := by
  have h₀ := x.1.2
  -- `(t, q) ↦ (K ∫ dt/a, j q)`, to Minkowski space
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : J ↦ K * flrwConformalTime a x.1 t) := fun t ↦
    contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.mul ((contDiffOn_flrwConformalTime hJ ha ha0 h₀).contDiffAt (J.isOpen.mem_nhds t.2))))
  have hc : ContMDiff 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × W) 1 (fun z : J × F ↦ (K * flrwConformalTime a x.1 z.1, j z.2)) :=
    ContMDiff.prodMk_space (hc1.comp contMDiff_fst) (hj.comp contMDiff_snd)
  have h1 : (minkowskiTime W).causality.le ⊤ (K * flrwConformalTime a x.1 x.1, j x.2) (K * flrwConformalTime a x.1 y.1, j y.2) := by
    refine TimeOrientation.le_map_of_cones hc (fun z v hv ↦ ?_) (fun _ _ ↦ trivial) hxy
    obtain ⟨hv0, hv1⟩ := flrwTime_isFutureCausal_iff.1 hv
    have ha' := ha0 z.1 z.1.2
    -- the differential
    have d1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ K * flrwConformalTime a x.1 t) z.1.1 (ContinuousLinearMap.toSpanSingleton ℝ (K * (a z.1)⁻¹)) :=
      ((hasDerivAt_flrwConformalTime hJ ha ha0 h₀ z.1.2).const_mul K).hasFDerivAt.hasMFDerivAt
    have d2 := (d1.comp z.1 ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := 1) (U := J)).mdifferentiable one_ne_zero z.1).hasMFDerivAt).comp z
      (hasMFDerivAt_fst (E := ℝ) (E' := E') z)
    have d3 := ((hj.mdifferentiable one_ne_zero z.2).hasMFDerivAt).comp z (hasMFDerivAt_snd (E := ℝ) (E' := E') z)
    have d4 := (hasMFDerivAt_prodMk_space d2 d3).mfderiv
    have e : (mfderiv 𝓘(ℝ, ℝ × E') 𝓘(ℝ, ℝ × W) (fun z : J × F ↦ (K * flrwConformalTime a x.1 z.1, j z.2)) z v : ℝ × W) =
        (v.1 * (K * (a z.1)⁻¹), diffAt W E' j z.2 v.2) := by
      refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × W ↦ L v) d4).trans (Prod.ext ?_ rfl)
      exact congrArg (fun r : ℝ ↦ r * (K * (a z.1)⁻¹)) (mfderiv_opens_val (E' := ℝ) J z.1 v.1)
    have key : ∀ (y : ℝ × W) (w w' : ℝ × W), w = w' → 0 < w'.1 → ‖w'.2‖ ^ 2 ≤ w'.1 ^ 2 → (minkowskiTime W).IsFutureCausal (x := y) w := by
      rintro y w _ rfl h1 h2
      refine ⟨⟨fun h ↦ h1.ne' (congrArg Prod.fst h), ?_⟩, ?_⟩
      · change minkowskiForm W w w ≤ 0
        rw [minkowskiForm_apply, real_inner_self_eq_norm_sq]; nlinarith
      · change minkowskiForm W (1, 0) w < 0
        rw [minkowskiForm_apply]; simpa using h1
    refine key _ _ _ e (by positivity) ((hjK _ _).trans ?_)
    change K ^ 2 * _ ≤ (v.1 * (K * (a z.1)⁻¹)) ^ 2
    rw [mul_pow, mul_pow, inv_pow, ← mul_assoc, mul_comm (v.1 ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos ha' 2), mul_comm]
    exact hv1
  have h2 := minkowskiTime_norm_le_of_le h1
  have h3 : flrwConformalTime a x.1 x.1 = 0 := intervalIntegral.integral_same
  simpa [h3] using h2

end Bound

/-! ### A curve of `F` run at a speed below `1/a` -/

section Chronal

variable (h) in
/-- **Any two points of `F` are joined by a C¹ curve over `[0, 1]` of `h`-speed at most `L`**: the curves are given on `ℝ`. For `L` the diameter of a complete `F` it is so by the Hopf-Rinow theorem; here a
hypothesis, proved for the sphere with `L = π`. -/
def JoinedWithSpeed (L : ℝ) : Prop :=
  ∀ p q : F, ∃ σ : ℝ → F, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 σ ∧ σ 0 = p ∧ σ 1 = q ∧
    ∀ u : ℝ, formAt h.inner (σ u) (diffAt E' ℝ σ u 1) (diffAt E' ℝ σ u 1) ≤ L ^ 2

/-- **The lift of a curve of `F` to a timelike curve** (`:719–726`, `:731–736`): if `L < ∫_s^t dt'/a`, then `(s, p) ≪ (t, q)` for all `p` and `q`. -/
theorem flrwTime_lt_of_flrwConformalTime (hJ : (J : Set ℝ).OrdConnected) {L : ℝ} (hL : 0 ≤ L) (hF : JoinedWithSpeed h L) {s t : J} (hst : s.1 < t.1)
    (hI : L < flrwConformalTime a s t) (p q : F) : (flrwTime J h ha ha0).causality.lt ⊤ (s, p) (t, q) := by
  obtain ⟨σ, hσ, h0, h1, hv⟩ := hF p q
  set I := flrwConformalTime a s t with hIdef
  have hI0 : 0 < I := hL.trans_lt hI
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, s.1 + u * (t.1 - s.1) ∈ Icc s.1 t.1 := fun u hu ↦ by
    have := sub_pos.2 hst; exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  -- the time, a map to `J`
  let α : ℝ → J := fun u ↦ ⟨projIcc s.1 t.1 hst.le (s.1 + u * (t.1 - s.1)), hJ.out s.2 t.2 (projIcc s.1 t.1 hst.le _).2⟩
  have hα : ∀ u ∈ Icc (0 : ℝ) 1, (α u).1 = s.1 + u * (t.1 - s.1) := fun u hu ↦ by
    change (projIcc s.1 t.1 hst.le (s.1 + u * (t.1 - s.1))).1 = _
    rw [projIcc_of_mem hst.le (hmem u hu)]
  have hαv : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun u ↦ (α u).1) (Icc 0 1) := (contMDiffOn_segment s.1 t.1).congr hα
  have hαc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 α (Icc 0 1) := contMDiffOn_curve_opens_iff.1 hαv
  have hα' : ∀ u ∈ Icc (0 : ℝ) 1, (velocity (E := ℝ) α u : ℝ) = t.1 - s.1 := fun u hu ↦ by
    rw [← velocity_opens hαc hu]
    refine velocity_eq_of_hasDerivWithinAt hu (HasDerivWithinAt.congr ?_ hα (hα u hu))
    simpa using (((hasDerivAt_id u).mul_const (t.1 - s.1)).const_add s.1).hasDerivWithinAt
  -- the parameter of `σ`
  let Λ : ℝ → ℝ := fun u ↦ flrwConformalTime a s (s.1 + u * (t.1 - s.1)) / I
  have hΛd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Λ ((a (s.1 + u * (t.1 - s.1)))⁻¹ * (t.1 - s.1) / I) u := fun u hu ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ s.1 + u * (t.1 - s.1)) (t.1 - s.1) u := by simpa using ((hasDerivAt_id u).mul_const (t.1 - s.1)).const_add s.1
    exact ((hasDerivAt_flrwConformalTime hJ ha ha0 s.2 (hJ.out s.2 t.2 (hmem u hu))).comp u h2).div_const I
  have hΛc : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 Λ (Icc 0 1) := by
    refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.div_const ?_ I)
    exact (contDiffOn_flrwConformalTime hJ ha ha0 s.2).comp (f := fun u : ℝ ↦ s.1 + u * (t.1 - s.1)) (by fun_prop) fun u hu ↦ hJ.out s.2 t.2 (hmem u hu)
  have hσΛ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E') 1 (σ ∘ Λ) (Icc 0 1) := hσ.comp_contMDiffOn hΛc
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine TransGen.single ⟨fun u ↦ (α u, (σ ∘ Λ) u), contMDiffOn_prodMk hαc hσΛ, fun _ _ ↦ trivial, fun u hu ↦ ?_, Prod.ext (Subtype.ext ?_) ?_, Prod.ext (Subtype.ext ?_) ?_⟩
  · have e1 := velocity_prodMk hαc hσΛ hu
    refine (iff_of_eq (congrArg (fun v : ℝ × E' ↦ (flrwTime J h ha ha0).IsFutureTimelike (x := (α u, (σ ∘ Λ) u)) v) e1)).2 (flrwTime_isFutureTimelike_iff.2 ?_)
    have e2 : (velocity (E := ℝ) Λ u : ℝ) = (a (α u))⁻¹ * (t.1 - s.1) / I := by
      rw [hα u hu]; exact velocity_eq_of_hasDerivWithinAt hu (hΛd u hu).hasDerivWithinAt
    set c := (a (α u))⁻¹ * (t.1 - s.1) / I with hc
    have e3 : (velocity (E := E') (σ ∘ Λ) u : E') = c • (diffAt E' ℝ σ (Λ u) 1) := by
      refine (velocity_comp (E := ℝ) (E' := E') hu (hσ.mdifferentiable one_ne_zero (Λ u)) ((hΛc u hu).mdifferentiableWithinAt one_ne_zero)).trans ?_
      let A : ℝ →L[ℝ] E' := diffAt E' ℝ σ (Λ u)
      change A (velocity (E := ℝ) Λ u : ℝ) = c • A 1
      rw [e2, ← A.map_smul, smul_eq_mul, mul_one]
    have gen : ∀ (x y : ℝ) (b b' : E'), x = y → b = b' → 0 < y ∧ a (α u) ^ 2 * formAt h.inner (σ (Λ u)) b' b' < y ^ 2 →
        0 < x ∧ a (α u) ^ 2 * formAt h.inner (σ (Λ u)) b b < x ^ 2 := by rintro x _ b _ rfl rfl h; exact h
    refine gen _ _ _ _ (hα' u hu) e3 ⟨sub_pos.2 hst, ?_⟩
    rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    have ha' := ha0 _ (α u).2
    have h5 := hv (Λ u)
    set N := formAt h.inner (σ (Λ u)) (diffAt E' ℝ σ (Λ u) 1) (diffAt E' ℝ σ (Λ u) 1) with hN
    have hts : 0 < (t.1 - s.1) ^ 2 := pow_pos (sub_pos.2 hst) 2
    have e4 : a (α u) ^ 2 * (c * (c * N)) = (t.1 - s.1) ^ 2 * (N / I ^ 2) := by rw [hc]; field_simp
    rw [e4]
    have h6 : N / I ^ 2 < 1 := by
      rw [div_lt_one (pow_pos hI0 2)]
      exact h5.trans_lt (pow_lt_pow_left₀ hI hL two_ne_zero)
    nlinarith
  · rw [hα 0 i0]; simp
  · change σ (flrwConformalTime a s (s.1 + 0 * (t.1 - s.1)) / I) = p
    rw [zero_mul, add_zero, flrwConformalTime, intervalIntegral.integral_same, zero_div, h0]
  · rw [hα 1 i1]; ring
  · change σ (flrwConformalTime a s (s.1 + 1 * (t.1 - s.1)) / I) = q
    rw [one_mul, add_sub_cancel, div_self hI0.ne', h1]

end Chronal

end WarpedProduct
end Lorentz
