import Lorentz.TimeSeparation.Length

/-!
# The time separation: Minkowski space, `e^{2x} (-dt² + dx²)`, a curved metric

Target T-lor-time-separation.

* `Lorentz.minkowski_pastTimeSep`: in a convex open set of Minkowski space,
  **`τ_q(r) = √((Δt)² - |Δx|²)` if `|Δx| < Δt`, and `0` otherwise**; `Lorentz.minkowski_pastTimeSep_sq`.
  `Lorentz.minkowski_convex_lt_iff`: `≪_V` is `|Δx| < Δt`.
* `Lorentz.minkowski_level_zero_not_acausal`: the level `{τ_q = 0}` is not acausal, so `c > 0` is needed in
  `Metric.IsConvexNormal.isAcausalOn_level`.
* `Lorentz.rindler_pastTimeSep_sq`: for `e^{2x} (-dt² + dx²)`, whose geodesics are not affine,
  `τ_q(r)² = (e^{x_q + t_q} - e^{x_r + t_r}) (e^{x_r - t_r} - e^{x_q - t_q})` for `r ≪ q`; it is `-ΔU ΔV` in the
  coordinates `conformalNullMap`, where this metric is flat.
* `Lorentz.curved_exists_level`: for the curved metric `e^{2x²} (-dt² + dx²)`, in every neighbourhood of a point
  `q`, a convex `V ∋ q` with a non-empty level set `{τ_q = c}`, `c > 0`, acausal in `V`, of timelike gradient.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` a Hilbert space, `V` open and convex | ✓ carried, for Minkowski space |

## SCOPE (disclosed)

* `e^{2x} (-dt² + dx²)` is flat: it tests geodesics that are not affine, not curvature. The curved instance is
  existential: `V`, `w` and `τ_q` are not computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u

section Minkowski

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {V : Opens (ℝ × F)} {q r : ℝ × F}

/-- **`≪_V` of a convex open set of Minkowski space**: the open light cone. -/
theorem minkowski_convex_lt_iff (hV : Convex ℝ (V : Set (ℝ × F))) (hr : r ∈ V) (hq : q ∈ V) :
    (minkowskiTime F).causality.lt V r q ↔ ‖q.2 - r.2‖ < q.1 - r.1 := by
  rw [(minkowski_isConvexNormal 1 V.isOpen hV).lt_iff one_ne_zero (minkowski_isCkMetric F 2) hr hq]
  change minkowskiForm F (q - r) (q - r) < 0 ∧ minkowskiForm F (1, 0) (q - r) < 0 ↔ _
  simp only [minkowskiForm_apply, Prod.fst_sub, Prod.snd_sub, real_inner_self_eq_norm_mul_norm,
    inner_zero_left]
  have h1 := norm_nonneg (q.2 - r.2)
  constructor
  · rintro ⟨h2, h3⟩
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by nlinarith)
  · intro h2
    exact ⟨by nlinarith, by linarith⟩

omit [CompleteSpace F] in
theorem minkowski_neg_val (q r : ℝ × F) :
    -(minkowski F).val q (r - q : ℝ × F) (r - q : ℝ × F) = (q.1 - r.1) ^ 2 - ‖q.2 - r.2‖ ^ 2 := by
  change -minkowskiForm F (r - q) (r - q) = _
  rw [minkowskiForm_apply, real_inner_self_eq_norm_mul_norm, Prod.fst_sub, Prod.snd_sub,
    norm_sub_rev r.2 q.2]
  ring

open Classical in
/-- **The time separation of Minkowski space**, in a convex open set. -/
theorem minkowski_pastTimeSep (hV : Convex ℝ (V : Set (ℝ × F))) (hq : q ∈ V) (hr : r ∈ V) :
    (minkowskiTime F).pastTimeSep V (fun x y : ℝ × F ↦ (y - x : ℝ × F)) q r =
      if ‖q.2 - r.2‖ < q.1 - r.1 then √((q.1 - r.1) ^ 2 - ‖q.2 - r.2‖ ^ 2) else 0 := by
  split_ifs with h
  · rw [TimeOrientation.pastTimeSep_of_lt ((minkowski_convex_lt_iff hV hr hq).2 h)]
    exact congrArg Real.sqrt (minkowski_neg_val q r)
  · exact TimeOrientation.pastTimeSep_of_not_lt (mt (minkowski_convex_lt_iff hV hr hq).1 h)

/-- **`τ_q(r)² = (Δt)² - |Δx|²`** for `r ≪_V q`. -/
theorem minkowski_pastTimeSep_sq (hV : Convex ℝ (V : Set (ℝ × F)))
    (h : (minkowskiTime F).causality.lt V r q) :
    (minkowskiTime F).pastTimeSep V (fun x y : ℝ × F ↦ (y - x : ℝ × F)) q r ^ 2 =
      (q.1 - r.1) ^ 2 - ‖q.2 - r.2‖ ^ 2 :=
  ((minkowski_isConvexNormal 1 V.isOpen hV).pastTimeSep_sq one_ne_zero (minkowski_isCkMetric F 2) h).trans
    (minkowski_neg_val q r)

/-- **The level `{τ_q = 0}` is not acausal**: `q = 0` and `(1, 0)` are in it and `0 ≤ (1, 0)`. -/
theorem minkowski_level_zero_not_acausal : ¬ (minkowskiTime F).causality.IsAcausalOn ⊤
    {r | (minkowskiTime F).pastTimeSep ⊤ (fun x y : ℝ × F ↦ (y - x : ℝ × F)) 0 r = 0} := by
  have hV : Convex ℝ ((⊤ : Opens (ℝ × F)) : Set (ℝ × F)) := convex_univ
  have h1 : (minkowskiTime F).causality.lt ⊤ (0 : ℝ × F) (1, 0) :=
    (minkowski_convex_lt_iff hV trivial trivial).2 (by simp)
  intro h
  have h2 := h 0 (TimeOrientation.pastTimeSep_of_not_lt fun h3 ↦ by
      simpa using (minkowski_convex_lt_iff hV trivial trivial).1 h3) (1, 0)
    (TimeOrientation.pastTimeSep_of_not_lt fun h3 ↦ by
      have h4 := (minkowski_convex_lt_iff hV trivial trivial).1 h3
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, norm_zero] at h4
      linarith) ((minkowskiTime F).causality.le_of_lt h1)
  exact zero_ne_one (congrArg Prod.fst h2)

end Minkowski

section Conformal

/-- **The time separation of `e^{2x} (-dt² + dx²)`**, on the whole plane. -/
theorem rindler_pastTimeSep_sq {q r : ℝ × ℝ} (h : rindlerTime.causality.lt ⊤ r q) :
    rindlerTime.pastTimeSep ⊤ conformalVel q r ^ 2 =
      (Real.exp (q.2 + q.1) - Real.exp (r.2 + r.1)) * (Real.exp (r.2 - r.1) - Real.exp (q.2 - q.1)) := by
  refine ((rindler_plane_isConvexNormal 1).pastTimeSep_sq one_ne_zero (rindler_isCkMetric 2) h).trans ?_
  change -(Real.exp (2 * q.2) * minkowskiForm ℝ (conformalVel q r) (conformalVel q r)) = _
  have h1 : Real.exp (2 * q.2) = Real.exp (q.2 + q.1) * Real.exp (q.2 - q.1) := by
    rw [← Real.exp_add]; ring_nf
  have h2 := (Real.exp_pos (q.2 + q.1)).ne'
  have h3 := (Real.exp_pos (q.2 - q.1)).ne'
  simp only [minkowskiForm_apply, conformalVel, real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs,
    abs_mul_abs_self, Real.exp_sub (r.2 + r.1), Real.exp_sub (r.2 - r.1), h1]
  field_simp
  ring

/-- **A curved instance**, `e^{2x²} (-dt² + dx²)`: near every `q`, a convex `V` and a level set `{τ_q = c}`,
`c > 0`, not empty, acausal in `V`, on which `dτ_q` is not zero and its kernel is spacelike. -/
theorem curved_exists_level (q : ℝ × ℝ) {U : Set (ℝ × ℝ)} (hU : U ∈ 𝓝 q) :
    let g := conformalMinkowski ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)
    let τ := conformalTime ℝ (fun p ↦ p.2 ^ 2) (by fun_prop)
    ∃ (V : Opens (ℝ × ℝ)) (w : ∀ x : ℝ × ℝ, ℝ × ℝ → TangentSpace 𝓘(ℝ, ℝ × ℝ) x) (c : ℝ), q ∈ V ∧
      (V : Set (ℝ × ℝ)) ⊆ U ∧ g.IsConvexNormal ∞ V w ∧ 0 < c ∧
      {r | τ.pastTimeSep V w q r = c}.Nonempty ∧
      τ.causality.IsAcausalOn V {r | τ.pastTimeSep V w q r = c} ∧
      ∀ r, τ.pastTimeSep V w q r = c →
        ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (τ.pastTimeSep V w q) r ∧
        mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (τ.pastTimeSep V w q) r ≠ 0 ∧
        ∀ u : TangentSpace 𝓘(ℝ, ℝ × ℝ) r, mvfderiv 𝓘(ℝ, ℝ × ℝ) (τ.pastTimeSep V w q) r u = 0 → u ≠ 0 →
          0 < g.val r u u := by
  intro g τ
  obtain ⟨V, hVU, hq, -, w, h⟩ := exists_isConvexNormal_curved q hU
  have hg : g.IsCkMetric 2 := conformalMinkowski_isCkMetric _ (by fun_prop)
  have h' : g.IsConvexNormal ∞ ((⟨V, h.isOpen⟩ : Opens (ℝ × ℝ)) : Set (ℝ × ℝ)) w := h
  have hm : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨c, hc, r, -, hr⟩ := h'.exists_level_nonempty hm hg τ hq Filter.univ_mem
  refine ⟨⟨V, h.isOpen⟩, w, c, hq, hVU, h, hc, ⟨r, hr⟩, h'.isAcausalOn_level hm hg q hc, fun s hs ↦ ?_⟩
  have hs' := TimeOrientation.lt_of_pastTimeSep_pos (hc.trans_eq hs.symm)
  exact ⟨(h'.contMDiffOn_pastTimeSep hm hg q).contMDiffAt ((τ.isOpen_setOf_lt _ q).mem_nhds hs'),
    h'.mfderiv_pastTimeSep_ne_zero hm hg hs',
    fun u hu h0 ↦ h'.pos_of_mfderiv_pastTimeSep_eq_zero hm hg hs' hu h0⟩

end Conformal

end Lorentz
