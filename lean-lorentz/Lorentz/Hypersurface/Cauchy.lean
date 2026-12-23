import Lorentz.Hypersurface.Rigid
import Lorentz.GloballyHyperbolic
import Causal.CurvesExtendSecondCountable

/-!
# Sets without timelike tangent: the first-order step along a Cauchy surface

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 3. No label is
marked; the corollary, `mghdcor:welldefined`, is in `Hypersurface/TimelikeCauchy.lean`.

* `Metric.HasNoTimelikeTangent g S p`: a differentiable function that vanishes on `S` near `p`, and whose
  differential at `p` vanishes on one timelike vector, has zero differential at `p`. It replaces the
  tangent hyperplane of a spacelike hypersurface when `S` is only a set.
* `TimeOrientation.exists_isArc_notMem`, `hasNoTimelikeTangent_of_forall_arc`: `S` has this property at `p` if
  no short timelike arc from the past of `p` to its future avoids `S`.
* `TimeOrientation.hasNoTimelikeTangent_of_isCauchySurface`: ETT's Cauchy surfaces have it, for a continuous
  metric. For the surfaces met once by the timelike curves, `Hypersurface/TimelikeCauchy.lean`.
* `TimeOrientation.firstOrderEqAt_of_hasNoTimelikeTangent`: **the first-order step**, two morphisms that agree
  on `S` near `p ∈ S` have the same differential at `p`; `firstOrderEqAt_of_isCauchySurface`.

**The proof.** If `dh_p(v) = 0` and `dh_p(s) = 1`, the curve `t ↦ p + εs + tv` of a chart is timelike, goes
from `I⁻(p)` to `I⁺(p)` and does not meet `{h = 0}`, for `ε` small. It lies on an inextensible causal
curve, which meets `S` at `σ`; `σ` is after its beginning and before its end, `S` being acausal; `J⁻(σ)` and
`J⁺(σ)` are closed and cover the curve, so it passes through `σ`: a contradiction. Applied to the
coordinates of `ψ₁ - ψ₂`, the property says that the differentials `L₁`, `L₂` of the two maps satisfy the
hypothesis of `IsLorentzForm.eq_of_forall_dual`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `S` a spacelike hypersurface | ⚠ weakened: any set without timelike tangent |
| the metrics smooth | ⚠ weakened: continuous |
| the maps smooth | ⚠ weakened: C¹ |
| the same dimension | ✓ carried: `finrank E = finrank E'` |

## SCOPE (disclosed)

* `HasNoTimelikeTangent` is about functions, not curves: no tangent cone of `S` is defined.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}

/-! ### Straight timelike arcs of a chart -/

theorem chartVec_self (p : N) (v : E) : chartVec p (chartAt E p p, v) = ⟨p, v⟩ := by
  have hp := mem_chart_source E p
  have hea : chartAt E p ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N := IsManifold.chart_mem_maximalAtlas p
  have h1 := Metric.dsymm_comp_dchart hea hp
  have h2 : Metric.dsymm (chartAt E p) (chartAt E p p) v = v := by
    have h3 := congrArg (fun L : E →L[ℝ] E ↦ L v) h1
    rw [Metric.dchart_chartAt] at h3
    simpa using h3
  have key : ∀ (q : N) (w : E), q = p → w = v →
      (⟨q, w⟩ : TangentBundle 𝓘(ℝ, E) N) = ⟨p, v⟩ := by rintro _ _ rfl rfl; rfl
  exact key _ _ ((chartAt E p).left_inv hp) h2

namespace TimeOrientation

/-- **Short segments of a chart in directions near a future timelike vector are timelike arcs**, of class
C^m on a C^m manifold. -/
theorem exists_isArc_segment (τ : TimeOrientation gN) (m : ℕ∞ω) [IsManifold 𝓘(ℝ, E) m N] {p : N} {v : E}
    (hv : τ.IsFutureTimelike (x := p) v) : ∃ ρ > 0, ∀ (a w : E) (k : ℝ), 0 < k → ‖w - v‖ < ρ →
      ‖a - chartAt E p p‖ < ρ → ‖a + k • w - chartAt E p p‖ < ρ →
        IsArc (fun v ↦ τ.IsFutureTimelike v) ⊤ (fun t : ℝ ↦ (chartAt E p).symm (a + t • (k • w)))
          ((chartAt E p).symm a) ((chartAt E p).symm (a + k • w)) ∧
        ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m (fun t : ℝ ↦ (chartAt E p).symm (a + t • (k • w))) (Icc 0 1) := by
  set e := chartAt E p with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N := IsManifold.chart_mem_maximalAtlas p
  set 𝒞 : Set (E × E) := (e.target ×ˢ univ) ∩ chartVec p ⁻¹' {q | τ.IsFutureTimelike q.2} with h𝒞
  have hCo : IsOpen 𝒞 := (continuousOn_chartVec p).isOpen_inter_preimage
    (e.open_target.prod isOpen_univ) τ.isOpen_isFutureTimelike
  have hmem : (e p, v) ∈ 𝒞 := by
    refine ⟨⟨e.map_source (mem_chart_source E p), trivial⟩, ?_⟩
    rw [mem_preimage, chartVec_self]
    exact hv
  obtain ⟨ρ, hρ, hball⟩ := _root_.Metric.isOpen_iff.1 hCo _ hmem
  refine ⟨ρ, hρ, fun a w k hk hw ha hb ↦ ?_⟩
  set c : ℝ → E := fun t ↦ a + t • (k • w) with hc
  have hcC : ∀ t ∈ Icc (0 : ℝ) 1, (c t, w) ∈ 𝒞 := fun t ht ↦ by
    refine hball ?_
    rw [_root_.Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    refine ⟨?_, hw⟩
    have h1 : c t - e p = (1 - t) • (a - e p) + t • (a + k • w - e p) := by
      simp only [hc]; module
    have h2 := (convex_ball (0 : E) ρ) (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb)
      (sub_nonneg.2 ht.2) ht.1 (by ring)
    rw [h1]
    exact mem_ball_zero_iff.1 h2
  have hcd : ∀ t, HasDerivAt c (k • w) t := fun t ↦ by
    have := ((hasDerivAt_id t).smul_const (k • w)).const_add a
    rw [one_smul] at this
    exact this
  have hcs : ∀ l : ℕ∞ω, ContDiff ℝ l c := fun l ↦ contDiff_const.add (contDiff_id.smul contDiff_const)
  refine ⟨⟨(contMDiffOn_symm_of_mem_maximalAtlas hea).comp (hcs 1).contMDiff.contMDiffOn
    fun t ht ↦ (hcC t ht).1.1, fun _ _ ↦ trivial, fun t ht ↦ ?_, by simp, by simp⟩,
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).comp
      (hcs m).contMDiff.contMDiffOn fun t ht ↦ (hcC t ht).1.1⟩
  have h1 := velocity_chart_symm (y := p) (γ := fun t ↦ e.symm (c t)) ht (hcd t).hasDerivWithinAt
    (hcC t ht).1.1 EventuallyEq.rfl
  have h2 : τ.IsFutureTimelike (x := e.symm (c t))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c t) w) := (hcC t ht).2
  have h3 : τ.IsFutureTimelike (chartVec p (c t, k • w)).2 := by
    have h4 : (chartVec p (c t, k • w)).2 = k • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c t) w : E) :=
      map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (c t)) k w
    exact h4 ▸ h2.smul hk
  rw [← h1] at h3
  exact h3

/-! ### Functions vanishing on a Cauchy surface -/

/-- **An arc that avoids `{h = 0}`**: `S` is any set, `p ∈ S`, and `h` vanishes on `S` near `p`. If
`dh_p ≠ 0` vanishes on a future timelike `v`, a timelike arc `t ↦ p + εs + tv`, of class C^m on a C^m
manifold, goes from `a ≪ p` to `b ≫ p` without meeting `S`. -/
theorem exists_isArc_notMem (m : ℕ∞ω) [IsManifold 𝓘(ℝ, E) m N] {S : Set N} {p : N} (hp : p ∈ S) {h : N → ℝ} (hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p)
    (hz : ∀ᶠ x in 𝓝 p, x ∈ S → h x = 0) {l : E →L[ℝ] ℝ}
    (hl : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p : E →L[ℝ] ℝ) = l) {v : E}
    (hv : τN.IsFutureTimelike (x := p) v) (h0 : l v = 0) (hl0 : l ≠ 0) :
    ∃ (a b : N) (γ : ℝ → N), τN.causality.lt ⊤ a p ∧ τN.causality.lt ⊤ p b ∧
      IsArc (fun v ↦ τN.IsFutureTimelike v) ⊤ γ a b ∧ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m γ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∉ S := by
  obtain ⟨s, hs⟩ : ∃ s, l s = 1 := by
    obtain ⟨s, hs⟩ : ∃ s, l s ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hl0 (ContinuousLinearMap.ext hn)
    exact ⟨(l s)⁻¹ • s, by simp [hs]⟩
  set e := chartAt E p with he
  set y₀ := e p with hy₀
  have hps : p ∈ e.source := mem_chart_source E p
  have hep : e.symm y₀ = p := e.left_inv hps
  -- the derivative in the chart
  have hD : HasFDerivAt (h ∘ e.symm) l y₀ := by
    have h1 := hd.hasMFDerivAt.2
    rw [hl] at h1
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ] at h1
    exact h1
  have hh0 : h p = 0 := hz.self_of_nhds hp
  obtain ⟨ρ, hρ, harc⟩ := τN.exists_isArc_segment m hv
  -- the slope `C` and the size `K`
  set C : ℝ := (‖s‖ + 1) / ρ with hC
  have hC0 : 0 < C := by positivity
  have hsC : ‖C⁻¹ • s‖ < ρ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hC0.le, inv_mul_lt_iff₀ hC0, hC,
      div_mul_cancel₀ _ hρ.ne']
    linarith
  set K : ℝ := ‖s‖ + C * ‖v‖ with hK
  have hK0 : 0 ≤ K := by positivity
  -- near `y₀`
  have h2 : ∀ᶠ z in 𝓝 (0 : E), |h (e.symm (y₀ + z)) - l z| ≤ (1 / (2 * (K + 1))) * ‖z‖ ∧
      (e.symm (y₀ + z) ∈ S → h (e.symm (y₀ + z)) = 0) := by
    have h3 := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hD).def
      (by positivity : 0 < 1 / (2 * (K + 1)))
    have h4 : Tendsto (fun z ↦ e.symm (y₀ + z)) (𝓝 (0 : E)) (𝓝 p) := by
      have h5 : Tendsto (fun z : E ↦ y₀ + z) (𝓝 0) (𝓝 y₀) := by
        have h7 : Continuous fun z : E ↦ y₀ + z := by fun_prop
        simpa only [add_zero] using h7.tendsto 0
      have h6 := (e.continuousAt_symm (e.map_source hps)).tendsto
      rw [e.left_inv hps] at h6
      exact h6.comp h5
    filter_upwards [h3, h4.eventually hz] with z hz1 hz2
    refine ⟨?_, hz2⟩
    simpa [hep, hh0, Real.norm_eq_abs] using hz1
  obtain ⟨r, hr, hball⟩ := _root_.Metric.eventually_nhds_iff_ball.1 h2
  set ε : ℝ := min r ρ / (2 * (K + 1)) with hε
  have hε0 : 0 < ε := div_pos (lt_min hr hρ) (by positivity)
  have hεK : ε * K < min r ρ := by
    have : ε * (2 * (K + 1)) = min r ρ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hnorm : ∀ t : ℝ, |t| ≤ ε * C → ‖ε • s + t • v‖ ≤ ε * K := fun t ht ↦ by
    calc ‖ε • s + t • v‖ ≤ ε * ‖s‖ + |t| * ‖v‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε0.le, Real.norm_eq_abs]
      _ ≤ ε * ‖s‖ + (ε * C) * ‖v‖ := by gcongr
      _ = ε * K := by rw [hK]; ring
  have hpos : ∀ t : ℝ, |t| ≤ ε * C → e.symm (y₀ + (ε • s + t • v)) ∉ S := fun t ht hmem ↦ by
    have h3 := hnorm t ht
    obtain ⟨h4, h5⟩ := hball (ε • s + t • v)
      (mem_ball_zero_iff.2 (h3.trans_lt (hεK.trans_le (min_le_left _ _))))
    rw [h5 hmem, map_add, map_smul, map_smul, hs, h0] at h4
    have h6 : |(0 : ℝ) - (ε • (1 : ℝ) + t • (0 : ℝ))| = ε := by
      simp [abs_of_pos hε0]
    rw [h6] at h4
    have h7 : (1 / (2 * (K + 1))) * ‖ε • s + t • v‖ ≤ (1 / (2 * (K + 1))) * (ε * K) := by gcongr
    have h8 : (1 / (2 * (K + 1))) * (ε * K) < ε := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- the three arcs
  set a : E := y₀ + (ε • s + (-(ε * C)) • v) with ha
  set b : E := y₀ + (ε • s + (ε * C) • v) with hb
  have hεC : 0 < ε * C := mul_pos hε0 hC0
  have hab : ∀ t : ℝ, |t| ≤ ε * C → ‖y₀ + (ε • s + t • v) - y₀‖ < ρ := fun t ht ↦ by
    rw [add_sub_cancel_left]
    exact (hnorm t ht).trans_lt (hεK.trans_le (min_le_right _ _))
  have hb' : a + (2 * (ε * C)) • v = b := by rw [ha, hb]; module
  obtain ⟨h3, h3m⟩ := harc a v (2 * (ε * C)) (by positivity) (by simpa using hρ)
    (hab _ (by rw [abs_neg, abs_of_pos hεC])) (by rw [hb']; exact hab _ (abs_of_pos hεC).le)
  have hsmul : (ε * C) • C⁻¹ • s = ε • s := by rw [smul_smul, mul_assoc, mul_inv_cancel₀ hC0.ne', mul_one]
  have hp1 : y₀ + (ε * C) • (v + C⁻¹ • s) = b := by
    rw [smul_add, hsmul, hb]; abel
  have hp2 : a + (ε * C) • (v - C⁻¹ • s) = y₀ := by
    rw [smul_sub, hsmul, ha]; module
  obtain ⟨h4, -⟩ := harc y₀ (v + C⁻¹ • s) (ε * C) hεC (by simpa using hsC) (by rwa [sub_self, norm_zero])
    (by rw [hp1]; exact hab _ (abs_of_pos hεC).le)
  obtain ⟨h5, -⟩ := harc a (v - C⁻¹ • s) (ε * C) hεC (by simpa using hsC)
    (hab _ (by rw [abs_neg, abs_of_pos hεC])) (by rwa [hp2, sub_self, norm_zero])
  rw [hb'] at h3
  rw [hp1, hep] at h4
  rw [hp2, hep] at h5
  refine ⟨e.symm a, e.symm b, _, Relation.TransGen.single ⟨_, h5⟩, Relation.TransGen.single ⟨_, h4⟩, h3, h3m,
    fun t ht ↦ ?_⟩
  -- the long arc misses `S`
  have h6 : a + t • ((2 * (ε * C)) • v) = y₀ + (ε • s + (-(ε * C) + t * (2 * (ε * C))) • v) := by
    rw [ha]; module
  rw [h6]
  refine hpos _ (abs_le.2 ⟨?_, ?_⟩)
  · nlinarith [mul_nonneg ht.1 hεC.le]
  · nlinarith [mul_le_mul_of_nonneg_right ht.2 hεC.le]

variable (gN) in
/-- **`S` has no timelike tangent at `p`**: if `h` is differentiable at `p` and vanishes on `S` near `p`, and
`dh_p` vanishes on a timelike vector, then `dh_p = 0`. A timelike line has one; a Cauchy surface has none. -/
def _root_.Lorentz.Metric.HasNoTimelikeTangent (S : Set N) (p : N) : Prop :=
  ∀ h : N → ℝ, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p → (∀ᶠ x in 𝓝 p, x ∈ S → h x = 0) →
    ∀ v : TangentSpace 𝓘(ℝ, E) p, gN.IsTimelike v → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p v = 0 →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p = 0

/-- To have no timelike tangent at `p ∈ S`, it is enough that no timelike arc from `a ≪ p` to `b ≫ p` avoids
`S`. -/
theorem hasNoTimelikeTangent_of_forall_arc (m : ℕ∞ω) [IsManifold 𝓘(ℝ, E) m N] {S : Set N} {p : N}
    (hp : p ∈ S) (H : ∀ (a b : N) (γ : ℝ → N), τN.causality.lt ⊤ a p → τN.causality.lt ⊤ p b →
      IsArc (fun v ↦ τN.IsFutureTimelike v) ⊤ γ a b → ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m γ (Icc 0 1) →
      ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S) : gN.HasNoTimelikeTangent S p := by
  intro h hd hz v hv h0
  have key : ∀ v : E, τN.IsFutureTimelike (x := p) v →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p : E →L[ℝ] ℝ) v = 0 → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p = 0 :=
    fun v hv h0 ↦ by
      by_contra hl0
      obtain ⟨a, b, γ, h1, h2, h3, h4, h5⟩ := exists_isArc_notMem m hp hd hz rfl hv h0 hl0
      obtain ⟨t, ht, htS⟩ := H a b γ h1 h2 h3 h4
      exact h5 t ht htS
  rcases lt_or_gt_of_ne (τN.val_field_ne_zero hv.isCausalVector) with h1 | h1
  · exact key v ⟨hv, h1⟩ h0
  · refine key (-v) ⟨?_, ?_⟩ ?_
    · unfold Metric.IsTimelike at hv ⊢
      rw [map_neg, map_neg]
      simpa using hv
    · rw [map_neg]
      simpa using h1
    · exact (map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) h p) v).trans (by rw [h0]; exact neg_zero)

/-- **An ETT Cauchy surface has no timelike tangent**, for a continuous metric. -/
theorem hasNoTimelikeTangent_of_isCauchySurface [T2Space N] [SecondCountableTopology N]
    (hGH : τN.causality.GloballyHyperbolic) {S : Set N} (hS : τN.causality.IsCauchySurface S) {p : N}
    (hp : p ∈ S) : gN.HasNoTimelikeTangent S p := by
  refine hasNoTimelikeTangent_of_forall_arc (τN := τN) 1 hp fun a b γ hap' hpb' h3 _ ↦ ?_
  by_contra hmiss
  push Not at hmiss
  have hpb := τN.causality.le_of_lt hpb'
  have hap := τN.causality.le_of_lt hap'
  have hγc : τN.causality.CausalCurveOn ⊤ γ 0 1 := IsArc.causalCurveOn
    ⟨h3.contMDiffOn, h3.mem, fun t ht ↦ (h3.velocity t ht).isFutureCausal, h3.source, h3.target⟩
  obtain ⟨I, c, hc, hsub⟩ := τN.causality_curvesExtend γ 0 1 zero_le_one hγc
  obtain ⟨σ, ⟨⟨i, hi, rfl⟩, hσ⟩, -⟩ := hS I c hc
  have hcmp : ∀ t ∈ Icc (0 : ℝ) 1, τN.causality.le ⊤ (γ t) (c i) ∨ τN.causality.le ⊤ (c i) (γ t) :=
    fun t ht ↦ by
      obtain ⟨j, hj, hjt⟩ := hsub ⟨t, ht, rfl⟩
      rw [← hjt]
      exact (le_total j i).imp (hc.1.le_of_le hj hi) (hc.1.le_of_le hi hj)
  have hac := isAcausal_of_isCauchySurface hS
  have hcaus := hGH.1
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hγ0 : γ 0 = a := h3.source
  have hγ1 : γ 1 = b := h3.target
  have hfirst : τN.causality.le ⊤ (γ 0) (c i) := by
    refine (hcmp 0 h01).resolve_right fun hle ↦ hmiss 0 h01 ?_
    rw [hγ0] at hle ⊢
    have h6 := hac _ hσ _ hp (τN.causality.le_trans hle hap)
    rw [h6] at hle
    rw [hcaus hap hle]
    exact hp
  have hlast : τN.causality.le ⊤ (c i) (γ 1) := by
    refine (hcmp 1 h11).resolve_left fun hle ↦ hmiss 1 h11 ?_
    rw [hγ1] at hle ⊢
    have h6 := hac _ hp _ hσ (τN.causality.le_trans hpb hle)
    rw [← h6] at hle
    rw [hcaus hle hpb]
    exact hp
  -- the two closed pieces
  have hcl := (isClosed_le_of_globallyHyperbolic hGH).1
  have hγcont : ContinuousOn γ (Icc 0 1) := h3.contMDiffOn.continuousOn
  have hP : IsClosed (Icc (0 : ℝ) 1 ∩ {t | τN.causality.le ⊤ (γ t) (c i)}) :=
    (hγcont.prodMk continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc hcl
  have hQ : IsClosed (Icc (0 : ℝ) 1 ∩ {t | τN.causality.le ⊤ (c i) (γ t)}) :=
    (continuousOn_const.prodMk hγcont).preimage_isClosed_of_isClosed isClosed_Icc hcl
  obtain ⟨t, ht, h6, h7⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _
    hP hQ (fun t ht ↦ (hcmp t ht).imp (fun h ↦ ⟨ht, h⟩) fun h ↦ ⟨ht, h⟩) ⟨0, h01, h01, hfirst⟩
    ⟨1, h11, h11, hlast⟩
  refine hmiss t ht ?_
  rw [hcaus h6.2 h7.2]
  exact hσ

/-! ### Morphisms that agree on a Cauchy surface -/

section Morphisms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hdim : finrank ℝ E = finrank ℝ E') {n : ℕ∞ω} {W W' : Opens N} {ψ₁ ψ₂ : N → M} {S : Set N}
include hdim

/-- **The first-order step of Sbierski's Cor 3.2, along any set without timelike tangent**: two morphisms of
class C¹ that agree on `S` near `p ∈ S` have the same differential at `p`. -/
theorem firstOrderEqAt_of_hasNoTimelikeTangent (hn : n ≠ 0) (h₁ : τN.IsMorOn τM n W ψ₁)
    (h₂ : τN.IsMorOn τM n W' ψ₂) {p : N} (hS : gN.HasNoTimelikeTangent S p) (hp : p ∈ S) (hpW : p ∈ W) (hpW' : p ∈ W') (heq : ∀ᶠ x in 𝓝 p, x ∈ S → ψ₁ x = ψ₂ x) :
    FirstOrderEqAt E E' ψ₁ ψ₂ p := by
  have h0 : ψ₁ p = ψ₂ p := heq.self_of_nhds hp
  let L₁ : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₁ p
  let L₂ : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ₂ p
  have hf₂ : gM.form (ψ₁ p) (τM.field (ψ₁ p)) (L₂ (τN.field p)) < 0 := by
    have key : ∀ (y z : M) (a : E'), y = z →
      gM.form y (τM.field y) a = gM.form z (τM.field z) a := by rintro y _ a rfl; rfl
    rw [key _ _ _ h0]
    exact h₂.val_field_neg p hpW'
  have hL₂ : ∀ v w, gM.form (ψ₁ p) (L₂ v) (L₂ w) = gN.form p v w := fun v w ↦ by
    rw [h0]
    exact h₂.val_mfderiv p hpW' v w
  -- the coordinates of `ψ₁` and `ψ₂`
  set e := chartAt E' (ψ₁ p) with he
  have hes : ψ₁ p ∈ e.source := mem_chart_source E' (ψ₁ p)
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M := IsManifold.chart_mem_maximalAtlas _
  have hedq : ∀ q : M, q = ψ₁ p → HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') e q (.id ℝ E') := by
    rintro _ rfl
    have h1 := ((Metric.mdifferentiable_of_mem_maximalAtlas hea).mdifferentiableAt hes).hasMFDerivAt
    have h2 : mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E') e (ψ₁ p) = .id ℝ E' := Metric.dchart_chartAt (ψ₁ p)
    rwa [h2] at h1
  have hd₁ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ e (ψ₁ x)) p L₁ :=
    (hedq _ rfl).comp p (h₁.mdifferentiableAt hn hpW).hasMFDerivAt
  have hd₂ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') (fun x ↦ e (ψ₂ x)) p L₂ :=
    (hedq _ h0.symm).comp p (h₂.mdifferentiableAt hn hpW').hasMFDerivAt
  have h4 : L₁ = L₂ := by
    refine (gN.isLorentzForm_form p).eq_of_forall_dual (gM.isLorentzForm_form (ψ₁ p)) hdim
      (τN.timelike p) (τM.timelike (ψ₁ p)) (h₁.val_mfderiv p hpW) hL₂ (h₁.val_field_neg p hpW) hf₂ ?_
    intro l t ht hlt v
    have hd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun x ↦ l (e (ψ₁ x) - e (ψ₂ x))) p
        (l.comp (L₁ - L₂)) := (l.hasMFDerivAt (x := e (ψ₁ p) - e (ψ₂ p))).comp p (hd₁.sub hd₂)
    have h5 := hS _ hd.mdifferentiableAt
      (heq.mono fun x hx hxS ↦ by rw [hx hxS, sub_self, map_zero]) t ht
      (by rw [hd.mfderiv]; exact hlt)
    rw [hd.mfderiv] at h5
    exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h5
  exact firstOrderEqAt_iff.2 ⟨h0, fun v ↦ congrArg (fun L : E →L[ℝ] E' ↦ L v) h4⟩

/-- The step for an ETT Cauchy surface, with continuous metrics. -/
theorem firstOrderEqAt_of_isCauchySurface [T2Space N] [SecondCountableTopology N] (hn : n ≠ 0)
    (hGH : τN.causality.GloballyHyperbolic) (hS : τN.causality.IsCauchySurface S)
    (h₁ : τN.IsMorOn τM n W ψ₁) (h₂ : τN.IsMorOn τM n W' ψ₂) {p : N} (hp : p ∈ S) (hpW : p ∈ W)
    (hpW' : p ∈ W') (heq : ∀ᶠ x in 𝓝 p, x ∈ S → ψ₁ x = ψ₂ x) : FirstOrderEqAt E E' ψ₁ ψ₂ p :=
  firstOrderEqAt_of_hasNoTimelikeTangent hdim hn h₁ h₂ (hasNoTimelikeTangent_of_isCauchySurface hGH hS hp)
    hp hpW hpW' heq

end Morphisms

end TimeOrientation

end Lorentz
