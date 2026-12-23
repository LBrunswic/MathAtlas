import Lorentz.FlrwCausal.Cauchy
import Lorentz.WarpedProduct.Examples

/-!
# FLRW spacetimes with `K = +1` (Sbierski 2312.07443, Proposition 3.6)

Programme target T-loc-flrw-causal (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.6, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`.

`flrwSphere V n`: `(]0, ∞[ × S^n, -dt² + a(t)² g_{S^n})`, `S^n` the unit sphere of a Euclidean space `V` of dimension `n + 1`; `n` is the `d` of the paper.

* **`flrwSphere_globallyHyperbolic`**, **`flrwSphere_isCauchySurface`**, `flrwSphere_isCauchyHypersurface`: with or without particle horizons.
* `NoParticleHorizons a`: `∫_0^1 dt/a = ∞`; `hasNoHorizon_iff`.
* **`flrwSphere_prop_3_6`**: the proposition as printed, for `n ≥ 1`.
* **`flrwSphere_condA`**, **`flrwSphere_condB`**: the hypotheses (A) and (B) of `Causal.Causality.not_pastBoundaryChart_of_flrwType` and of its forms for an extension.
* `not_slice_subset_past_of_horizons`: with particle horizons the second statement of the proposition fails. `flrwSphere_instance`: `a(t) = t` on `]0, ∞[ × S³`.
* `isBoundedEmbedding_flat`: `F` a Euclidean space, so `K = 0` is globally hyperbolic too (`flrwFlat_globallyHyperbolic`).

## Hypothesis checklist

| paper | here |
|---|---|
| `a : ]0, ∞[ → ]0, ∞[` of class C² (`:115–116`) | C² for the Cauchy surfaces and (A), (B); continuous for `flrwSphere_prop_3_6` |
| `a(t) → 0` for `t → 0` (`:115–116`) | not used, not asked |
| no particle horizons (`:119–123`), in Section 3 | `NoParticleHorizons a`, where it is used |
| `d ≥ 1` | `1 ≤ n`, for the statements that use `diam S^d = π`; `S⁰` has two points |
| `γ` timelike, parametrised by `t` | the parametrisation only |

## SCOPE (disclosed)

* Theorem 1.5 is not here: it needs the past boundary chart and the future one-connectedness.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter MeasureTheory
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

/-! ### The interval `]0, ∞[` -/

theorem ordConnected_posLine : (posLine : Set ℝ).OrdConnected := ordConnected_Ioi

/-- **« The spacetime does not possess particle horizons »** (`:119–123`): `∫_0^1 dt/a(t) = ∞`. -/
def NoParticleHorizons (a : ℝ → ℝ) : Prop := ∫⁻ t in Ioc 0 1, ENNReal.ofReal (a t)⁻¹ = ⊤

variable {a : ℝ → ℝ}

/-- It is `∫_t^s dt'/a → ∞` as `t → 0`, for one and for every `s > 0`. -/
theorem hasNoHorizon_iff (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) : HasNoHorizon posLine a ↔ NoParticleHorizons a := by
  have hc : ContinuousOn (fun t ↦ (a t)⁻¹) (Ioi 0) := ha.inv₀ fun u hu ↦ (ha0 u hu).ne'
  have hm : ∀ {s : ℝ}, AEStronglyMeasurable (fun t ↦ (a t)⁻¹) (volume.restrict (Ioc 0 s)) := fun {s} ↦
    (hc.mono fun _ hu ↦ hu.1).aestronglyMeasurable measurableSet_Ioc
  have hpos : ∀ s : ℝ, ∀ᵐ t ∂volume.restrict (Ioc 0 s), 0 ≤ (a t)⁻¹ := fun s ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using (inv_pos.2 (ha0 t ht.1)).le
  have hint : ∀ {s t : ℝ}, 0 < s → IntegrableOn (fun t ↦ (a t)⁻¹) (Ioc s t) := fun {s t} hs ↦
    ((hc.mono fun u hu ↦ hs.trans_le hu.1).integrableOn_Icc (a := s) (b := t)).mono_set Ioc_subset_Icc_self
  have h1 : NoParticleHorizons a ↔ ¬ IntegrableOn (fun t ↦ (a t)⁻¹) (Ioc 0 1) := by
    rw [NoParticleHorizons, IntegrableOn, Integrable, and_iff_right hm, hasFiniteIntegral_iff_ofReal (hpos 1), lt_top_iff_ne_top, not_not]
  rw [h1]
  constructor
  · intro H hi
    obtain ⟨t, ht, ht1, h2⟩ := H 1 (show (0 : ℝ) < 1 from one_pos) (∫ t in Ioc 0 1, (a t)⁻¹)
    have ht : 0 < t := ht
    rw [flrwConformalTime, intervalIntegral.integral_of_le ht1.le] at h2
    exact absurd h2 (not_lt.2 (setIntegral_mono_set hi (hpos 1) (HasSubset.Subset.eventuallyLE (Ioc_subset_Ioc_left ht.le))))
  · intro H s hs L
    have hs : 0 < s := hs
    by_contra hno
    push Not at hno
    have h2 : IntegrableOn (fun t ↦ (a t)⁻¹) (Ioc 0 s) := by
      have hk : ∀ k : ℕ, 0 < s / ((k : ℝ) + 2) ∧ s / ((k : ℝ) + 2) < s := fun k ↦ by
        have h3 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        exact ⟨by positivity, (div_lt_iff₀ h3).2 (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])⟩
      refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (l := atTop) (a := fun k : ℕ ↦ s / ((k : ℝ) + 2)) (I := L) (fun k ↦ hint (hk k).1) ?_ (.of_forall fun k ↦ ?_)
      · exact Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      · have h4 := hno _ (show s / ((k : ℝ) + 2) ∈ posLine from (hk k).1) (hk k).2
        rw [flrwConformalTime, intervalIntegral.integral_of_le (hk k).2.le] at h4
        refine (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).trans_le h4
        exact Real.norm_of_nonneg (inv_pos.2 (ha0 t ((hk k).1.trans ht.1))).le
    refine H ?_
    rcases le_total 1 s with h3 | h3
    · exact h2.mono_set (Ioc_subset_Ioc_right h3)
    · rw [← Ioc_union_Ioc_eq_Ioc hs.le h3]; exact h2.union (hint hs)

/-! ### The round sphere -/

section Sphere

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ} [Fact (finrank ℝ V = n + 1)]

/-- `S^n ⊆ V` is a bounded embedding, with `K = 1`. -/
theorem isBoundedEmbedding_sphere : IsBoundedEmbedding (roundMetric V n) (Subtype.val : Metric.sphere (0 : V) 1 → V) 1 where
  isClosedEmbedding := Metric.isClosed_sphere.isClosedEmbedding_subtypeVal
  contMDiff := contMDiff_coe_sphere
  pos := one_pos
  bound q b := by rw [one_pow, one_mul, roundMetric_inner, real_inner_self_eq_norm_sq]

/-- **The diameter of `S^n` is `π`**, `n ≥ 1` (`:734`): any two points are joined by an arc of a great circle, run at the speed `∠(p, q) ≤ π`. For `n = 0` it is false. -/
theorem joinedWithSpeed_sphere (hn : 1 ≤ n) : JoinedWithSpeed (roundMetric V n) Real.pi := fun p q ↦ by
  haveI := finiteDimensional_of_fact V n
  obtain ⟨e, he, hpe, hq⟩ := exists_eq_greatCircle (by rw [(inferInstance : Fact (finrank ℝ V = n + 1)).out]; omega) (norm_eq_of_mem_sphere p) (norm_eq_of_mem_sphere q)
  set θ := InnerProductGeometry.angle (p : V) q with hθ
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 fun u : ℝ ↦ circlePoint p he hpe (θ * u) :=
    (contMDiff_circlePoint p he hpe).comp (contMDiff_iff_contDiff.2 (by fun_prop : ContDiff ℝ 1 fun u : ℝ ↦ θ * u))
  refine ⟨fun u ↦ circlePoint p he hpe (θ * u), hc, by simp, by simp only [mul_one]; exact Subtype.ext hq.symm, fun u ↦ ?_⟩
  rw [roundMetric_inner, real_inner_self_eq_norm_sq]
  have h1 := mfderiv_comp u ((contMDiff_coe_sphere (E := V) (n := n) (m := 1)).mdifferentiable one_ne_zero _) (hc.mdifferentiable one_ne_zero u)
  have h2 : HasDerivAt (fun u : ℝ ↦ greatCircle (p : V) e (θ * u)) (θ • (-Real.sin (θ * u) • (p : V) + Real.cos (θ * u) • e)) u := by
    have h6 : HasDerivAt (fun u : ℝ ↦ θ * u) θ u := by simpa using (hasDerivAt_id u).const_mul θ
    exact (hasDerivAt_greatCircle (p := (p : V)) (e := e) (θ * u)).scomp u h6
  have h3 := h2.hasFDerivAt.hasMFDerivAt.mfderiv
  have h4 : diffAt V (EuclideanSpace ℝ (Fin n)) (Subtype.val : Metric.sphere (0 : V) 1 → V) (circlePoint p he hpe (θ * u))
      (diffAt (EuclideanSpace ℝ (Fin n)) ℝ (fun u ↦ circlePoint p he hpe (θ * u)) u 1) = θ • (-Real.sin (θ * u) • (p : V) + Real.cos (θ * u) • e) := by
    have h5 := congrArg (fun L : ℝ →L[ℝ] V ↦ L 1) (h1.symm.trans h3)
    refine h5.trans ?_
    change (1 : ℝ) • (θ • (-Real.sin (θ * u) • (p : V) + Real.cos (θ * u) • e)) = _
    rw [one_smul]
  rw [h4, norm_smul, norm_deriv_greatCircle (norm_eq_of_mem_sphere p) he hpe, mul_one, Real.norm_eq_abs, sq_abs]
  exact pow_le_pow_left₀ (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _) 2

/-! ### The FLRW spacetimes with `K = +1` -/

variable (V n) in
/-- **The FLRW spacetime with `K = +1`** (`:113–117`): `(]0, ∞[ × S^n, -dt² + a(t)² g_{S^n})`, time-oriented by `∂_t`; `S^n` is the unit sphere of `V`, of dimension `n + 1`. -/
abbrev flrwSphere (ha : ContinuousOn a posLine) (ha0 : ∀ t ∈ posLine, 0 < a t) : TimeOrientation (flrwMetric posLine (roundMetric V n) ha ha0) :=
  flrwTime posLine (roundMetric V n) ha ha0

section Main

variable {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t}

section Regular

variable (haC : ContDiffOn ℝ 2 a posLine)
include haC

/-- **An FLRW spacetime with `K = +1` is globally hyperbolic** (`:117–119`), in ETT's sense, which is O'Neill's; with or without particle horizons. -/
theorem flrwSphere_globallyHyperbolic : (flrwSphere V n ha ha0).causality.GloballyHyperbolic := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_globallyHyperbolic isBoundedEmbedding_sphere ordConnected_posLine haC (isCkForm_roundMetric 2)

/-- **Every slice `{t₀} × S^n` is a Cauchy surface** (`:1143`), for the continuous causal curves. -/
theorem flrwSphere_isCauchySurface (t₀ : posLine) : (flrwSphere V n ha ha0).causality.IsCauchySurface {x | x.1 = t₀} := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_isCauchySurface isBoundedEmbedding_sphere ordConnected_posLine haC (isCkForm_roundMetric 2) t₀

/-- **Every slice is a Cauchy hypersurface in Sbierski's sense**, `n ≥ 1`. -/
theorem flrwSphere_isCauchyHypersurface (hn : 1 ≤ n) (t₀ : posLine) :
    (flrwSphere V n ha ha0).IsCauchyHypersurface (EuclideanSpace ℝ (Fin n)) (timeSlice (F := Metric.sphere (0 : V) 1) t₀) := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_isCauchyHypersurface isBoundedEmbedding_sphere ordConnected_posLine haC (isCkForm_roundMetric 2) (by rwa [finrank_euclideanSpace_fin]) t₀

/-- **A past-inextensible causal curve meets every slice that is before one of its points**: `t → 0` along it (`:1061`). -/
theorem flrwSphere_exists_mem_slice {I : Set ℝ} {c : ℝ → posLine × Metric.sphere (0 : V) 1} (hc : (flrwSphere V n ha ha0).causality.PastInextensible ⊤ I c) {u : ℝ} (hu : u ∈ I)
    {t₀ : posLine} (ht₀ : t₀ < (c u).1) : ∃ v ∈ I, (c v).1 = t₀ := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_exists_mem_slice isBoundedEmbedding_sphere ordConnected_posLine haC (isCkForm_roundMetric 2) hc hu ht₀

end Regular

variable (hn : 1 ≤ n) (hH : NoParticleHorizons a)
include hn hH

/-- **The claim of the proof of Proposition 3.6** (`:731–736`), in dimension `d = n ≥ 1`: two points `(t, p)` and `(s, q)` are related as soon as `∫_t^s dt'/a > π`; so the past of every point
contains a slice as early as one wants. -/
theorem flrwSphere_exists_slice_subset_past (x : posLine × Metric.sphere (0 : V) 1) (s : posLine) :
    ∃ t₀ : posLine, t₀ < s ∧ {y : posLine × Metric.sphere (0 : V) 1 | y.1 = t₀} ⊆ (flrwSphere V n ha ha0).causality.Iminus ⊤ {x} :=
  exists_slice_subset_past ordConnected_posLine Real.pi_pos.le (joinedWithSpeed_sphere hn) ((hasNoHorizon_iff ha ha0).2 hH) x s

/-- **Proposition 3.6 as printed** (`:704–712`), with Sbierski's `I^±`, by piecewise smooth timelike curves. `γ : ]0, 1[ → M` is parametrised by `t`; that it is timelike is not used. The scale factor is
continuous and positive. The first clause of the conclusion is what the proof shows first, the union is all of `M`. -/
theorem flrwSphere_prop_3_6 {γ : ℝ → posLine × Metric.sphere (0 : V) 1} (hγ : ∀ s ∈ Ioo (0 : ℝ) 1, (γ s).1.1 = s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ⋃ s ∈ Ioo 0 s₀, (flrwSphere V n ha ha0).timelikeFuture ∞ (γ s) = univ ∧
    (⋃ s ∈ Ioo 0 s₀, (flrwSphere V n ha ha0).timelikeFuture ∞ (γ s)) ∩ (flrwSphere V n ha ha0).timelikePast ∞ (γ s₀) = (flrwSphere V n ha ha0).timelikePast ∞ (γ s₀) ∧
    ∃ t₀ > (0 : ℝ), {x : posLine × Metric.sphere (0 : V) 1 | x.1.1 = t₀} ⊆ (flrwSphere V n ha ha0).timelikePast ∞ (γ s₀) := by
  have hinf : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1 : ⋃ s ∈ Ioo 0 s₀, (flrwSphere V n ha ha0).timelikeFuture ∞ (γ s) = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨t₀, h1, h2⟩ := flrwSphere_exists_slice_subset_past (ha := ha) (ha0 := ha0) hn hH x ⟨s₀, hs₀.1⟩
    have h3 : t₀.1 ∈ Ioo 0 s₀ := ⟨t₀.2, h1⟩
    refine mem_iUnion₂.2 ⟨t₀.1, h3, ?_⟩
    rw [TimeOrientation.timelikeFuture_eq hinf]
    exact Causal.Precausality.mem_Iplus_singleton.2 (Causal.Precausality.mem_Iminus_singleton.1 (h2 (Subtype.ext (hγ _ ⟨h3.1, h3.2.trans hs₀.2⟩))))
  refine ⟨h1, by rw [h1, univ_inter], ?_⟩
  obtain ⟨t₀, -, h2⟩ := flrwSphere_exists_slice_subset_past (ha := ha) (ha0 := ha0) hn hH (γ s₀) ⟨s₀, hs₀.1⟩
  refine ⟨t₀, t₀.2, fun x hx ↦ ?_⟩
  rw [TimeOrientation.timelikePast_eq hinf]
  exact h2 (Subtype.ext hx)

variable (haC : ContDiffOn ℝ 2 a posLine)
include haC

/-- **Hypothesis (A)** of `Causal.Causality.not_pastBoundaryChart_of_flrwType`, for the spacetime itself, as its form for an extension takes it: the chronological futures of the points
of a past-inextensible chronal curve cover the spacetime. It holds for the causal curves too (`flrwTime_iUnion_future`). -/
theorem flrwSphere_condA (I : Set ℝ) (γ : ℝ → posLine × Metric.sphere (0 : V) 1) (hγ : (flrwSphere V n ha ha0).causality.PastInextensible ⊤ I γ)
    (_ : ∀ a' ∈ I, ∀ b ∈ I, (flrwSphere V n ha ha0).causality.ChronalCurveOn ⊤ γ a' b) :
    ⋃ t ∈ I, (flrwSphere V n ha ha0).causality.Iplus ⊤ {γ t} = univ := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_iUnion_future ordConnected_posLine Real.pi_pos.le (joinedWithSpeed_sphere hn) ((hasNoHorizon_iff ha ha0).2 hH) isBoundedEmbedding_sphere haC (isCkForm_roundMetric 2) hγ

/-- **Hypothesis (B)** of the same theorem: the chronological past of every point contains a Cauchy surface. -/
theorem flrwSphere_condB (x : posLine × Metric.sphere (0 : V) 1) :
    ∃ S : Set (posLine × Metric.sphere (0 : V) 1), (flrwSphere V n ha ha0).causality.IsCauchySurface S ∧ S ⊆ (flrwSphere V n ha ha0).causality.Iminus ⊤ {x} := by
  haveI := finiteDimensional_of_fact V n
  exact flrwTime_exists_isCauchySurface_subset_past ordConnected_posLine Real.pi_pos.le (joinedWithSpeed_sphere hn) ((hasNoHorizon_iff ha ha0).2 hH) isBoundedEmbedding_sphere haC
    (isCkForm_roundMetric 2) x

end Main

/-! ### An instance, and why the horizons matter -/

/-- **The scale factor `a(t) = t`** has no particle horizons. -/
theorem noParticleHorizons_id : NoParticleHorizons id := by
  refine (hasNoHorizon_iff continuousOn_id fun t ht ↦ ht).1 fun s hs L ↦ ?_
  have hs : 0 < s := hs
  refine ⟨s * Real.exp (-(|L| + 1)), mul_pos hs (Real.exp_pos _), mul_lt_of_lt_one_right hs (by simpa using Real.exp_lt_exp.2 (show -(|L| + 1) < 0 by linarith [abs_nonneg L])), ?_⟩
  have h1 : flrwConformalTime id (s * Real.exp (-(|L| + 1))) s = |L| + 1 := by
    simp only [flrwConformalTime, id]
    rw [integral_inv_of_pos (mul_pos hs (Real.exp_pos _)) hs, div_mul_cancel_left₀ hs.ne', ← Real.exp_neg, neg_neg, Real.log_exp]
  rw [h1]; linarith [le_abs_self L]

/-- **With particle horizons the second statement of Proposition 3.6 fails**, in every dimension: there is a time `s` such that the past of a point `(s, q)` contains no slice. In `]0, s[ × S^n` a causal
curve goes less far than from `q` to `-q`. -/
theorem not_slice_subset_past_of_horizons {ha : ContinuousOn a posLine} {ha0 : ∀ t ∈ posLine, 0 < a t} (hH : ¬ NoParticleHorizons a) :
    ∃ s : posLine, ∀ (q : Metric.sphere (0 : V) 1) (t₀ : posLine),
      ¬ {y : posLine × Metric.sphere (0 : V) 1 | y.1 = t₀} ⊆ (flrwSphere V n ha ha0).causality.Iminus ⊤ {(s, q)} := by
  have hJ := ordConnected_posLine
  rw [← hasNoHorizon_iff ha ha0, HasNoHorizon] at hH
  push Not at hH
  obtain ⟨s, hs, L, hL⟩ := hH
  -- `s'` with `∫_t^{s'} ≤ 1` for all `t < s'`
  obtain ⟨s', hs', h1⟩ : ∃ s' ∈ posLine, ∀ t ∈ posLine, t < s' → flrwConformalTime a t s' ≤ 1 := by
    set A : Set ℝ := {r | ∃ t ∈ posLine, t < s ∧ flrwConformalTime a t s = r} with hA
    have hb : BddAbove A := ⟨L, by rintro _ ⟨t, ht, hts, rfl⟩; exact hL t ht hts⟩
    have hne : A.Nonempty := ⟨_, s / 2, half_pos (show 0 < s from hs), half_lt_self hs, rfl⟩
    obtain ⟨_, ⟨t₁, ht₁, ht₁s, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hne (sub_one_lt (sSup A))
    refine ⟨t₁, ht₁, fun t ht htt ↦ ?_⟩
    have h3 := le_csSup hb ⟨t, ht, htt.trans ht₁s, rfl⟩
    have h4 := flrwConformalTime_sub hJ ha ha0 ht ht₁ hs
    linarith
  refine ⟨⟨s', hs'⟩, fun q t₀ hsub ↦ ?_⟩
  have h2 := Causal.Precausality.mem_Iminus_singleton.1 (hsub (show ((t₀, -q) : posLine × Metric.sphere (0 : V) 1) ∈ {y | y.1 = t₀} from rfl))
  have h3 := flrwTime_norm_sub_le hJ (isBoundedEmbedding_sphere (V := V) (n := n)).contMDiff one_pos (isBoundedEmbedding_sphere (V := V) (n := n)).bound ((flrwSphere V n ha ha0).causality.le_of_lt h2)
  have h4 : ‖(q : V) - ((-q : Metric.sphere (0 : V) 1) : V)‖ = 2 := by
    rw [coe_neg_sphere, sub_neg_eq_add, ← two_smul ℝ (q : V), norm_smul, norm_eq_of_mem_sphere]; norm_num
  have h5 := h1 t₀ t₀.2 (flrwTime_lt_of_lt h2)
  rw [one_mul] at h3
  change ‖(q : V) - ((-q : Metric.sphere (0 : V) 1) : V)‖ ≤ flrwConformalTime a t₀ s' at h3
  linarith

/-- **An instance**: `a(t) = t` on `]0, ∞[ × S³` has all the hypotheses, and the conclusions (A) and (B). -/
theorem flrwSphere_instance : haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    ∀ (ha : ContinuousOn (id : ℝ → ℝ) (posLine : Set ℝ)) (ha0 : ∀ t ∈ posLine, 0 < (id : ℝ → ℝ) t),
      (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.GloballyHyperbolic ∧
      (∀ I c, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.PastInextensible ⊤ I c → (∀ u ∈ I, ∀ v ∈ I, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.ChronalCurveOn ⊤ c u v) →
        ⋃ t ∈ I, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.Iplus ⊤ {c t} = univ) ∧
      ∀ x, ∃ S, (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.IsCauchySurface S ∧ S ⊆ (flrwSphere (EuclideanSpace ℝ (Fin 4)) 3 ha ha0).causality.Iminus ⊤ {x} :=
  haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  fun _ _ ↦ ⟨flrwSphere_globallyHyperbolic contDiffOn_id, flrwSphere_condA (by norm_num) noParticleHorizons_id contDiffOn_id,
    flrwSphere_condB (by norm_num) noParticleHorizons_id contDiffOn_id⟩

end Sphere

/-! ### `K = 0` -/

section Flat

variable (V : Type w) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A Euclidean space is a bounded embedding in itself. -/
theorem isBoundedEmbedding_flat : IsBoundedEmbedding (riemannianMetricVectorSpace V) (id : V → V) 1 where
  isClosedEmbedding := .id
  contMDiff := contMDiff_id
  pos := one_pos
  bound q b := by
    have h1 : diffAt V V (id : V → V) q b = b := congrArg (fun L : V →L[ℝ] V ↦ L b) (mfderiv_id (I := 𝓘(ℝ, V)) (x := q))
    rw [h1, one_pow, one_mul]
    exact (real_inner_self_eq_norm_sq b).ge

/-- **The FLRW spacetimes with `K = 0` are globally hyperbolic** (`:117–119`): `-dt² + a(t)² |dx|²` on `J × V`, `J` an interval. -/
theorem flrwFlat_globallyHyperbolic [FiniteDimensional ℝ V] {J : Opens ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}
    (haC : ContDiffOn ℝ 2 a J) : (flrwTime J (riemannianMetricVectorSpace V) ha ha0).causality.GloballyHyperbolic :=
  flrwTime_globallyHyperbolic (isBoundedEmbedding_flat V) hJ haC ((riemannianMetricVectorSpace V).contMDiff.of_le le_top)

end Flat

end WarpedProduct
end Lorentz
