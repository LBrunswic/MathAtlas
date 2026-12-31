import Causal.Cone.DominatingInvariants
import Causal.Cone.Ladder
import Causal.Cone.TimelikeLimits.Approx
import Causal.Cone.TimelikeLimits.Causality
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# The limits of timelike curves dominate the transport along a continuous causal vector field

Target `T-loc-timelike-limits` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. Source: `programme/pde/atlas.toml`,
result R6, and `programme/pde/QUESTIONS.md`, R6 (the text of 2026-12-31, corrected since after this file).

> *Let g be a continuous Lorentzian metric, V a continuous causal vector field towards the future, w continuous and constant along all the integral
> curves of V. Let C_lim be the causality whose curves are the finite chains of uniform limits of time-like curves. If w = 0 near each y ≠ p before p
> for C_lim, then w = 0 near p.*

* `transportAlong V B`: the equation « `u` is constant along each integral curve of `V` », `continuousTransportAlong V B`: and `u` is continuous. The
  integral curves are those of mathlib, over `[a, b]`; they need not be unique.
* **`ConePair.limCausality_dominatesEquation_transportAlong`**: if `V` is continuous, has no zero, and `V x` is in the closure of `Ω x`, the causality
  `P.limCausality` dominates `transportAlong V B`, by the past and by the future. **The maps need not be continuous.**
* `ConePair.limCausality_dominatesEquation_continuousTransportAlong`: for the continuous ones, as in the text.
* The hypothesis « `V x` in the closure of `Ω x` »: it follows from `V + εT ∈ Ω` for `ε > 0`, for a field `T` which need not be continuous
  (`mem_closure_of_add_smul_mem`, `…_of_add_smul`); it holds if `V` is in the closed cones and `Ω x` is the interior of `C x` and is not empty, since the cones are convex
  (`IsCone.add_smul_mem_interior`, `…_of_interior`), and if the cones match (`ConePair.IsMatched`, `…_of_isMatched`).
* `ConePair.limCausality_dominatesEquation_invariants`, `…_invariants_causality`: with no field `V`, if `Ω` has no empty fibre and `C` no full one, the maps constant
  along the limits of timelike curves, and those constant along all the causal curves of `C`, are dominated by `limCausality`. This says little: since no open
  cone is empty, both classes are the **locally constant maps** (`Causality.mem_invariants_iff_isLocallyConstant`, `ConePair.limCausality_mem_invariants_iff`,
  `ConePair.mem_invariants_iff_isLocallyConstant`). `ConePair.dominatesEquation_invariants` has a content for thin cones, where the open ones are empty.

## The proof

That of the text, by sequences. In a chart, `q_n → p` with `v(q_n) ≠ u(q_n)`. An integral curve `z_n` of `V` ends at `q_n`, and it is the uniform limit of
timelike curves ending at `q_n` (`exists_solution_tendsto`); choose one, `c_n`, at a distance `≤ 1/n` of `z_n`. By Ascoli, a subsequence of `c_n`
converges to a curve `d`, which ends at `p` and is a limit of timelike curves; it starts at `y ≠ p`, since `V` is almost constant in the chart, and `v = u`
near `y`. As `z_n` starts near `y`, and `v` and `u` are constant along `z_n`, `v(q_n) = u(q_n)`.

The text compares `w = v - u` with `0`, and takes `w` continuous, with `w(p) = 0`. This is not used: `w = 0` near `y` and the constancy along `z_n` are enough.

## Hypothesis checklist

| the text | here |
|---|---|
| `g` a continuous Lorentzian metric | ⚠ weakened: any `P : ConePair E M`, on a `C¹` manifold of finite dimension |
| `V` continuous, causal, towards the future | ✓ `V x ≠ 0`, `V x ∈ closure (Ω x)`; it is then in `C x` |
| `T` timelike | ⚠ weakened: not needed |
| `w` continuous | ⚠ weakened: not used |
| Hausdorff, countable basis | ⚠ weakened: not used |

## SCOPE (disclosed)

* « Constant along the integral curves » is asked of all of them. A weaker meaning (almost everywhere, distributions) is another equation: the examples
  are in `Causal.Model.TimelikeLimits`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Metric
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] {B : Type w}

/-! ### The equation -/

variable (B) in
/-- **The equation « `u` is constant along each integral curve of `V` ».** -/
def transportAlong (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Equation M B where
  Sol U := {u | ∀ (γ : ℝ → M) (a b : ℝ) (hab : a ≤ b) (h : ∀ t ∈ Icc a b, γ t ∈ U), IsMIntegralCurveOn γ V (Icc a b) →
    u ⟨γ a, h a ⟨le_rfl, hab⟩⟩ = u ⟨γ b, h b ⟨hab, le_rfl⟩⟩}
  restrict hUV _ hu γ a b hab h hγ := hu γ a b hab (fun t ht ↦ hUV (h t ht)) hγ
  glue := by
    intro U 𝒪 h𝒪 hcov u hu γ a b hab h hγ
    haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
    have hloc : IsLocallyConstant fun t : Icc a b ↦ u ⟨γ t, h t t.2⟩ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      obtain ⟨O, hO, htO⟩ := hcov (γ t) (h t t.2)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ t t.2).continuousWithinAt (O.isOpen.mem_nhds htO))
      have key : ∀ s s' : Icc a b, s ∈ ball t δ → s' ∈ ball t δ → s ≤ s' → u ⟨γ s, h s s.2⟩ = u ⟨γ s', h s' s'.2⟩ := by
        intro s s' hs hs' hss'
        have hsub : Icc (s : ℝ) s' ⊆ Icc a b := Icc_subset_Icc s.2.1 s'.2.2
        have hm : ∀ r ∈ Icc (s : ℝ) s', γ r ∈ O := fun r hr ↦ hball ⟨by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs hs'
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩, hsub hr⟩
        exact hu O hO γ s s' hss' hm (hγ.mono hsub)
      filter_upwards [ball_mem_nhds t hδ] with s hs
      rcases le_total s t with hst | hst
      exacts [key s t hs (mem_ball_self hδ) hst, (key t s (mem_ball_self hδ) hs hst).symm]
    exact hloc.apply_eq_of_preconnectedSpace ⟨a, le_rfl, hab⟩ ⟨b, hab, le_rfl⟩

variable (B) in
/-- **The equation « `u` is continuous, and constant along each integral curve of `V` ».** -/
def continuousTransportAlong [TopologicalSpace B] (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) : Equation M B where
  Sol U := {u | Continuous u ∧ u ∈ (transportAlong B V).Sol U}
  restrict h _ hu := ⟨hu.1.comp (by fun_prop), (transportAlong B V).restrict h hu.2⟩
  glue := by
    intro U 𝒪 h𝒪 hcov u hu
    refine ⟨continuous_iff_continuousAt.2 fun x ↦ ?_, (transportAlong B V).glue 𝒪 h𝒪 hcov u fun O hO ↦ (hu O hO).2⟩
    obtain ⟨O, hO, hx⟩ := hcov x x.2
    have h1 : IsOpenEmbedding fun z : O ↦ (⟨z, h𝒪 O hO z.2⟩ : U) := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (by fun_prop) (fun a b h ↦ Subtype.ext (congrArg (fun z : U ↦ z.1) h)) (O.isOpen.isOpenMap_inclusion (h𝒪 O hO))
    exact (h1.continuousAt_iff (f := fun z : O ↦ (⟨z, h𝒪 O hO z.2⟩ : U)) (x := ⟨x, hx⟩)).1 (hu O hO).1.continuousAt

/-- A solution for `V` is one for `-V`. -/
theorem transportAlong_subset_neg (V : (x : M) → TangentSpace 𝓘(ℝ, E) x) (U : Opens M) :
    (transportAlong B V).Sol U ⊆ (transportAlong B (-V)).Sol U := by
  intro u hu γ a b hab h hγ
  have h1 := hγ.comp_mul (-1)
  rw [neg_one_smul, neg_neg] at h1
  have hs : ∀ t ∈ Icc (-b) (-a), t * (-1) ∈ Icc a b := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 := hu (γ ∘ (· * (-1))) (-b) (-a) (neg_le_neg hab) (fun t ht ↦ h _ (hs t ht)) (h1.mono hs)
  simp only [Function.comp_apply, neg_mul_neg, mul_one] at h2
  exact h2.symm

/-! ### Curves of a chart -/

variable [IsManifold 𝓘(ℝ, E) 1 M] {S : Set (TangentBundle 𝓘(ℝ, E) M)} {U : Set M}

/-- **A limit of timelike curves, read in a chart.** -/
theorem isTimeLimit_of_chart {y : M} {c : ℕ → ℝ → E} {d : ℝ → E} {K : ℝ≥0} (hLip : ∀ n, LipschitzOnWith K (c n) (Icc 0 1))
    (hc : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, c n t ∈ (chartAt E y).target ∧ ContDiffAt ℝ 1 (c n) t ∧ ∃ w, chartVec y (c n t, w) ∈ S ∧ HasDerivAt (c n) w t)
    (hd : ContinuousOn d (Icc 0 1)) (hdt : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ (chartAt E y).target)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (d t)))
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, (chartAt E y).symm (d t) ∈ U) : IsTimeLimit S U ((chartAt E y).symm ∘ d) 0 1 := by
  set e := chartAt E y with he
  refine ⟨zero_lt_one, hU, fun t ht ↦ (e.continuousAt_symm (hdt t ht)).comp_continuousWithinAt (hd t ht), fun n ↦ e.symm ∘ c n, fun n ↦ ?_,
    fun t ht ↦ (e.continuousAt_symm (hdt t ht)).tendsto.comp (hlim t ht), fun t ht ↦ ?_⟩
  · refine IsTimeArc.isTimePath ⟨zero_lt_one, fun _ _ ↦ trivial, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact (contMDiffAt_chart_symm (hc n t ht).1).comp t (contMDiffAt_iff_contDiffAt.2 (hc n t ht).2.1)
    · obtain ⟨h1, -, w, hw, h2⟩ := hc n t ht
      have h3 := vel_chart_symm (M := M) h2 h1
      change vel E (fun t ↦ e.symm (c n t)) t ∈ S
      rw [h3]; exact hw
  · -- a change of charts is locally Lipschitz
    set e' := chartAt E ((e.symm ∘ d) t) with he'
    have h1 : ContDiffAt ℝ 1 (fun q ↦ e' (e.symm q)) (d t) := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_chart (mem_chart_source E _)).comp _ (contMDiffAt_chart_symm (M := M) (hdt t ht)))
    obtain ⟨K', T, hT, hK'⟩ := h1.exists_lipschitzOnWith
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hlim t ht).eventually hT)
    refine ⟨K' * K, {s | Q s} ∩ Icc 0 1, inter_mem hQ self_mem_nhdsWithin, hP.mono fun n hn ↦ ?_⟩
    exact hK'.comp ((hLip n).mono inter_subset_right) fun s hs ↦ hPQ hn hs.1

/-- **An integral curve, read in a chart.** -/
theorem isMIntegralCurveOn_of_chart {y : M} {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} {z : ℝ → E} {I : Set ℝ} (hz : ∀ t ∈ I, z t ∈ (chartAt E y).target)
    (h : ∀ t ∈ I, HasDerivWithinAt z (chartCoord y ⟨(chartAt E y).symm (z t), V ((chartAt E y).symm (z t))⟩) I t) :
    IsMIntegralCurveOn ((chartAt E y).symm ∘ z) V I := by
  set e := chartAt E y with he
  intro t ht
  set w := chartCoord y (⟨e.symm (z t), V (e.symm (z t))⟩ : TangentBundle 𝓘(ℝ, E) M) with hw
  have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) z I t (ContinuousLinearMap.toSpanSingleton ℝ w) := (h t ht).hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := (contMDiffAt_chart_symm (M := M) (hz t ht)).mdifferentiableAt one_ne_zero |>.hasMFDerivAt
  have h3 := h2.comp_hasMFDerivWithinAt t h1
  refine h3.congr_mfderiv ?_
  have h4 := chartVec_chartCoord (y := y) (p := (⟨e.symm (z t), V (e.symm (z t))⟩ : TangentBundle 𝓘(ℝ, E) M)) (e.map_target (hz t ht))
  have h5 : e (e.symm (z t)) = z t := e.right_inv (hz t ht)
  change chartVec y (e (e.symm (z t)), w) = _ at h4
  rw [h5] at h4
  have h6 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (z t) w = V (e.symm (z t)) := eq_of_heq (TotalSpace.mk.inj h4).2
  ext
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (z t) ((1 : ℝ) • w) = (1 : ℝ) • V (e.symm (z t))
  rw [one_smul, one_smul]; exact h6

/-! ### The core of the proof -/

/-- **The core.** `V` is continuous near `p`, `V p ≠ 0`, and `V x` is in the closure of the open cone at `x` for `x` near `p`. Then `p` has small open
neighbourhoods `U` such that two maps on `U` are equal near `p` as soon as they are equal near each `y ≠ p` before `p` in `U` for the limits of timelike curves, and
are both constant along the curves of `U` which are at the same time integral curves of a positive multiple of `V` and limits of timelike curves. -/
theorem OpenConeField.exists_opens_eq_near [FiniteDimensional ℝ E] (Ω : OpenConeField E M) {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M} {N : Set M}
    (hN : N ∈ 𝓝 p) (hV : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) N) (h0 : V p ≠ 0)
    (hcl : ∀ x ∈ N, V x ∈ closure (coneAt Ω.carrier x)) :
    ∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ ∀ (B : Type w) (v v' : U → B),
      (∀ (s : ℝ) (γ : ℝ → M), 0 < s → IsMIntegralCurveOn γ (s • V) (Icc 0 1) → ∀ h : IsTimeLimit Ω.carrier (U : Set M) γ 0 1,
        v ⟨γ 0, h.mem 0 ⟨le_rfl, zero_le_one⟩⟩ = v ⟨γ 1, h.mem 1 ⟨zero_le_one, le_rfl⟩⟩ ∧
        v' ⟨γ 0, h.mem 0 ⟨le_rfl, zero_le_one⟩⟩ = v' ⟨γ 1, h.mem 1 ⟨zero_le_one, le_rfl⟩⟩) →
      (∀ y, LimLe Ω.carrier (U : Set M) y p → y ≠ p → ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, v ⟨z, hz⟩ = v' ⟨z, hz⟩) →
      ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, v ⟨z, hz⟩ = v' ⟨z, hz⟩ := by
  set e := chartAt E p with he
  set q₀ := e p with hq₀'
  have hp : p ∈ e.source := mem_chart_source E p
  have hq₀ : q₀ ∈ e.target := e.map_source hp
  -- `V` in the chart
  set f : E → E := fun q ↦ chartCoord p (⟨e.symm q, V (e.symm q)⟩ : TangentBundle 𝓘(ℝ, E) M) with hf
  set A : Set E := e.target ∩ e.symm ⁻¹' N with hA
  have hAn : A ∈ 𝓝 q₀ := inter_mem (e.open_target.mem_nhds hq₀) ((e.continuousAt_symm hq₀).preimage_mem_nhds (by rwa [e.left_inv hp]))
  have hfA : ContinuousOn f A := (continuousOn_chartCoord p).comp (hV.comp (e.continuousOn_symm.mono inter_subset_left) fun q hq ↦ hq.2)
    fun q hq ↦ e.map_target hq.1
  have hf0 : 0 < ‖f q₀‖ := by
    refine norm_pos_iff.2 fun h ↦ ?_
    have h1 := (chartCoord_eq_zero (y := p) (p := (⟨e.symm q₀, V (e.symm q₀)⟩ : TangentBundle 𝓘(ℝ, E) M)) (e.map_target hq₀)).1 h
    change V (e.symm (e p)) = 0 at h1
    rw [e.left_inv hp] at h1
    exact h0 h1
  set m := ‖f q₀‖ with hm
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hAn ((hfA.continuousAt hAn).preimage_mem_nhds (ball_mem_nhds _ (half_pos hf0))))
  -- the field `s V`, bounded by `R / 2`
  set s := R / (4 * m) with hs
  have hs0 : 0 < s := by positivity
  have hsm : s * m = R / 4 := by rw [hs]; field_simp
  set F : E → E := fun q ↦ s • f q with hF
  have hFc : ContinuousOn F (closedBall q₀ R) := (hfA.mono fun q hq ↦ (hball hq).1).const_smul s
  have hFd : ∀ q ∈ closedBall q₀ R, ‖F q - F q₀‖ ≤ R / 8 := fun q hq ↦ by
    have h1 : dist (f q) (f q₀) < m / 2 := (hball hq).2
    rw [hF, ← smul_sub, norm_smul, Real.norm_of_nonneg hs0.le, ← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left h1.le hs0.le
    linarith
  have hF0 : ‖F q₀‖ = R / 4 := by rw [hF, norm_smul, Real.norm_of_nonneg hs0.le, ← hm, hsm]
  have hFL : ∀ q ∈ closedBall q₀ R, ‖F q‖ < R / 2 := fun q hq ↦ by
    have h1 := norm_le_norm_add_norm_sub' (F q) (F q₀)
    linarith [hFd q hq]
  -- the open cones in the chart
  set 𝒞 : Set (E × E) := (e.target ×ˢ univ) ∩ chartVec p ⁻¹' Ω.carrier with h𝒞
  have h𝒞o : IsOpen 𝒞 := (continuousOn_chartVec p).isOpen_inter_preimage (e.open_target.prod isOpen_univ) Ω.isOpen
  have hsub : ∀ q ∈ closedBall q₀ R, q ∈ e.target := fun q hq ↦ (hball hq).1.1
  have hconv : ∀ q ∈ closedBall q₀ R, Convex ℝ {w | (q, w) ∈ 𝒞} := fun q hq ↦ by
    refine IsCone.convex ⟨fun k w hk hw ↦ ⟨hw.1, ?_⟩, fun w w' hw hw' ↦ ⟨hw.1, ?_⟩⟩
    · have := (Ω.isCone _).smul hk hw.2
      rw [← map_smul] at this
      exact this
    · have := (Ω.isCone _).add hw.2 hw'.2
      rw [← map_add] at this
      exact this
  have hclF : ∀ q ∈ closedBall q₀ R, F q ∈ closure {w | (q, w) ∈ 𝒞} := fun q hq ↦ by
    have hqt := hsub q hq
    have hc : Continuous fun v : TangentSpace 𝓘(ℝ, E) (e.symm q) ↦ chartCoord p (⟨e.symm q, s • v⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm q)).continuous.comp (continuous_const_smul s)
    have h1 := map_mem_closure hc (hcl _ (hball hq).1.2) (t := {w | (q, w) ∈ 𝒞}) fun v hv ↦ by
      refine ⟨⟨hqt, trivial⟩, ?_⟩
      have h2 := chartVec_chartCoord (y := p) (p := (⟨e.symm q, s • v⟩ : TangentBundle 𝓘(ℝ, E) M)) (e.map_target hqt)
      change chartVec p (e (e.symm q), _) = _ at h2
      rw [e.right_inv hqt] at h2
      rw [mem_preimage, h2]
      exact (Ω.isCone _).smul hs0 hv
    rwa [chartCoord_smul] at h1
  -- the open set
  set U : Opens M := ⟨e.source ∩ e ⁻¹' ball q₀ R, e.isOpen_inter_preimage isOpen_ball⟩ with hU
  have hUe : ∀ q ∈ ball q₀ R, e.symm q ∈ U := fun q hq ↦ by
    have hqt := hsub q (ball_subset_closedBall hq)
    exact ⟨e.map_target hqt, by rw [mem_preimage, e.right_inv hqt]; exact hq⟩
  have hpU : p ∈ U := ⟨hp, mem_ball_self hR⟩
  refine ⟨U, hpU, fun x hx ↦ ?_, fun B v v' hvv hbef ↦ ?_⟩
  · have := (hball (ball_subset_closedBall hx.2)).1.2
    rwa [mem_preimage, e.left_inv hx.1] at this
  by_contra hbad
  -- the bad points `x_n → p`
  have hx : ∀ n : ℕ, ∃ x, ∃ hx : x ∈ U, dist (e x) q₀ < R / 4 ∧ dist (e x) q₀ < 1 / ((n : ℝ) + 1) ∧ v ⟨x, hx⟩ ≠ v' ⟨x, hx⟩ := fun n ↦ by
    have h1 : ∀ᶠ x in 𝓝 p, dist (e x) q₀ < min (R / 4) (1 / ((n : ℝ) + 1)) :=
      (e.continuousAt hp).preimage_mem_nhds (ball_mem_nhds _ (lt_min (by positivity) (by positivity)))
    obtain ⟨x, h2, h3⟩ := ((not_eventually.1 hbad).and_eventually h1).exists
    push Not at h2
    obtain ⟨hxU, h2⟩ := h2
    exact ⟨x, hxU, h3.trans_le (min_le_left _ _), h3.trans_le (min_le_right _ _), h2⟩
  choose x hxU hxR hxn hxv using hx
  have hin : ∀ n, closedBall (e (x n)) (R / 2) ⊆ closedBall q₀ (3 * R / 4) := fun n ↦
    closedBall_subset_closedBall' (by linarith [hxR n])
  have hin' : closedBall q₀ (3 * R / 4) ⊆ ball q₀ R := closedBall_subset_ball (by linarith)
  have hin'' : ∀ n, closedBall (e (x n)) (R / 2) ⊆ closedBall q₀ R := fun n ↦ (hin n).trans (hin'.trans ball_subset_closedBall)
  -- the integral curves `z_n` and the timelike curves `c_n k` which tend to them
  choose z c hz1 hc1 hz hc hcL hcz hczu using fun n ↦ exists_solution_tendsto hFc h𝒞o hconv hclF (by positivity) hFL (hin'' n)
  have hk : ∀ n : ℕ, ∃ k, ∀ t ∈ Icc (0 : ℝ) 1, dist (z n t) (c n k t) < 1 / ((n : ℝ) + 1) := fun n ↦
    (Metric.tendstoUniformlyOn_iff.1 (hczu n) _ (by positivity)).exists
  choose k hk using hk
  -- a limit of the `c_n (k n)`
  obtain ⟨φ, d, hφ, hdL, hdB, hlim⟩ := exists_subseq_of_lipschitzOnWith (isCompact_closedBall q₀ (3 * R / 4)) (fun n ↦ hcL n (k n))
    fun n t ht ↦ hin n (hc n (k n) t ht).1
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ e.target := fun t ht ↦ hsub _ (ball_subset_closedBall (hin' (hdB t ht)))
  have hzero : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hzd : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ z (φ n) t) atTop (𝓝 (d t)) := fun t ht ↦ by
    refine tendsto_of_tendsto_of_dist ((hlim t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))) ?_
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hzero
    rw [dist_comm]; exact (hk (φ n) t ht).le
  have hd1 : d 1 = q₀ := by
    refine tendsto_nhds_unique (hzd 1 hI1) ?_
    simp only [hz1]
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hxn (φ n)).le) hzero)
  -- the limit `d` is not constant
  have hd01 : d 0 ≠ d 1 := fun h ↦ by
    have h1 : ∀ n, ‖z (φ n) 1 - z (φ n) 0 - F q₀‖ ≤ R / 8 := fun n ↦ by
      have h2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t ↦ z (φ n) t - t • F q₀) (f' := fun t ↦ F (z (φ n) t) - (1 : ℝ) • F q₀)
        (C := R / 8) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1) (fun t ht ↦ (hz (φ n) t ht).2.sub ((hasDerivWithinAt_id t _).smul_const _))
        (fun t ht ↦ by rw [one_smul]; exact hFd _ (hin'' _ (hz (φ n) t ht).1)) (convex_Icc 0 1) hI0 hI1
      simpa [sub_right_comm] using h2
    have h3 := le_of_tendsto (((hzd 1 hI1).sub (hzd 0 hI0)).sub_const (F q₀)).norm (Eventually.of_forall h1)
    rw [h, sub_self, zero_sub, norm_neg, hF0] at h3
    linarith
  -- the limit curve
  have hlimc : IsTimeLimit Ω.carrier (U : Set M) (e.symm ∘ d) 0 1 := by
    refine isTimeLimit_of_chart (c := fun n ↦ c (φ n) (k (φ n))) (fun n ↦ hcL _ _) (fun n t ht ↦ ?_) hdL.continuousOn hdt hlim
      fun t ht ↦ hUe _ (hin' (hdB t ht))
    obtain ⟨h1, h2, w, h3, h4⟩ := hc (φ n) (k (φ n)) t ht
    exact ⟨hsub _ (hin'' _ h1), h2, w, h3.2, h4⟩
  set y := e.symm (d 0) with hy
  have hyp : LimLe Ω.carrier (U : Set M) y p := .of_step ⟨_, 0, 1, hlimc, rfl, by simp only [Function.comp_apply, hd1]; exact e.left_inv hp⟩
  have hyne : y ≠ p := fun h ↦ by
    have h1 := congrArg e h
    rw [hy, e.right_inv (hdt 0 hI0)] at h1
    exact hd01 (h1.trans hd1.symm)
  -- `z_n` starts near `y`
  obtain ⟨n, hn⟩ := (((e.continuousAt_symm (hdt 0 hI0)).tendsto.comp (hzd 0 hI0)).eventually (hbef y hyp hyne)).exists
  have hzt : ∀ t ∈ Icc (0 : ℝ) 1, z (φ n) t ∈ e.target := fun t ht ↦ hsub _ (hin'' _ (hz (φ n) t ht).1)
  have hzl : IsTimeLimit Ω.carrier (U : Set M) (e.symm ∘ z (φ n)) 0 1 := by
    refine isTimeLimit_of_chart (c := c (φ n)) (fun i ↦ hcL _ _) (fun i t ht ↦ ?_) (fun t ht ↦ (hz (φ n) t ht).2.continuousWithinAt) hzt (hcz _)
      fun t ht ↦ hUe _ (hin' (hin _ (hz (φ n) t ht).1))
    obtain ⟨h1, h2, w, h3, h4⟩ := hc (φ n) i t ht
    exact ⟨hsub _ (hin'' _ h1), h2, w, h3.2, h4⟩
  have hzi : IsMIntegralCurveOn (e.symm ∘ z (φ n)) (s • V) (Icc 0 1) := isMIntegralCurveOn_of_chart hzt fun t ht ↦ by
    have h1 := (hz (φ n) t ht).2
    have h2 : F (z (φ n) t) = chartCoord p (⟨e.symm (z (φ n) t), (s • V) (e.symm (z (φ n) t))⟩ : TangentBundle 𝓘(ℝ, E) M) :=
      (chartCoord_smul p _ s _).symm
    rwa [h2] at h1
  obtain ⟨h1, h2⟩ := hvv s _ hs0 hzi hzl
  have h3 : ∀ hh : (e.symm ∘ z (φ n)) 1 ∈ U, (⟨(e.symm ∘ z (φ n)) 1, hh⟩ : U) = ⟨x (φ n), hxU _⟩ := fun hh ↦ Subtype.ext (by
    simp only [Function.comp_apply, hz1]
    exact e.left_inv (hxU _).1)
  rw [h3] at h1 h2
  exact hxv (φ n) (h1.symm.trans ((hn _).trans h2))

/-! ### The domination -/

namespace ConePair

variable [FiniteDimensional ℝ E] {P : ConePair E M} {V : (x : M) → TangentSpace 𝓘(ℝ, E) x} {u : M → B}

/-- **The maps which are constant along the integral curves of `V` are determined by the past**, for the limits of timelike curves. -/
theorem limCausality_determinedByPast_transportAlong (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (h0 : ∀ x, V x ≠ 0)
    (hcl : ∀ x, V x ∈ closure (coneAt P.timelike.carrier x)) (hu : (transportAlong B V).IsSolution u) :
    P.limCausality.DeterminedByPast (transportAlong B V) u := by
  intro p N hN
  obtain ⟨U, hpU, hUN, h⟩ := P.timelike.exists_opens_eq_near hN hV.continuousOn (h0 p) fun x _ ↦ hcl x
  refine ⟨U, hpU, hUN, fun v hv hbef ↦ h B v (fun x ↦ u x) (fun s γ hs hγ hγl ↦ ?_) hbef⟩
  have h1 := hγ.comp_mul s⁻¹
  rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul] at h1
  have hsub : ∀ t ∈ Icc 0 s, t * s⁻¹ ∈ Icc (0 : ℝ) 1 := fun t ht ↦
    ⟨mul_nonneg ht.1 (inv_pos.2 hs).le, by rw [← div_eq_mul_inv]; exact (div_le_one hs).2 ht.2⟩
  have h2 := h1.mono hsub
  have k1 := hv _ 0 s hs.le (fun t ht ↦ hγl.mem _ (hsub t ht)) h2
  have k2 := hu _ 0 s hs.le (fun _ _ ↦ trivial) h2
  simp only [Function.comp_apply, zero_mul, mul_inv_cancel₀ hs.ne'] at k1 k2
  exact ⟨k1, k2⟩

/-- **The causality of the limits of timelike curves dominates the transport along `V`**: `V` is a continuous vector field without zero, with `V x` in
the closure of the open cone at `x`. The integral curves need not be unique, and the maps need not be continuous. -/
theorem limCausality_dominatesEquation_transportAlong (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (h0 : ∀ x, V x ≠ 0)
    (hcl : ∀ x, V x ∈ closure (coneAt P.timelike.carrier x)) : P.limCausality.DominatesEquation (transportAlong B V) := by
  intro u hu
  refine ⟨limCausality_determinedByPast_transportAlong hV h0 hcl hu, ?_⟩
  have h1 : P.reverse.limCausality.DeterminedByPast (transportAlong B V) u := by
    refine .of_sol_subset (transportAlong_subset_neg V) (limCausality_determinedByPast_transportAlong (P := P.reverse) (V := -V)
      (continuous_negVec.comp hV) (fun x ↦ neg_ne_zero.2 (h0 x)) (fun x ↦ ?_) (transportAlong_subset_neg V ⊤ hu))
    refine map_mem_closure (f := fun v : TangentSpace 𝓘(ℝ, E) x ↦ -v) continuous_neg (hcl x) fun v hv ↦ ?_
    change - -v ∈ coneAt P.timelike.carrier x
    rwa [neg_neg]
  rwa [limCausality_reverse] at h1

/-- **The same for the continuous maps** (R6). -/
theorem limCausality_dominatesEquation_continuousTransportAlong [TopologicalSpace B] (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (h0 : ∀ x, V x ≠ 0) (hcl : ∀ x, V x ∈ closure (coneAt P.timelike.carrier x)) :
    P.limCausality.DominatesEquation (continuousTransportAlong B V) :=
  (limCausality_dominatesEquation_transportAlong hV h0 hcl).of_sol_subset fun _ _ hu ↦ hu.2

/-- So the causality of the closed cones dominates it too. -/
theorem dominatesEquation_transportAlong (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (h0 : ∀ x, V x ≠ 0)
    (hcl : ∀ x, V x ∈ closure (coneAt P.timelike.carrier x)) : P.causality.DominatesEquation (transportAlong B V) :=
  (limCausality_dominatesEquation_transportAlong hV h0 hcl).of_faster P.limCausality_leNested

end ConePair

/-! ### The hypothesis on `V` -/

section Vec

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]

/-- If `v + εt ∈ S` for each `ε > 0`, `v` is in the closure of `S`. -/
theorem mem_closure_of_add_smul_mem {S : Set W} {v t : W} (h : ∀ ε : ℝ, 0 < ε → v + ε • t ∈ S) : v ∈ closure S := by
  have hc : Continuous fun ε : ℝ ↦ v + ε • t := by fun_prop
  have h1 : Tendsto (fun ε : ℝ ↦ v + ε • t) (𝓝[>] 0) (𝓝 v) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using h ε hε

/-- **A vector of a convex cone plus a positive multiple of an interior one is interior.** -/
theorem IsCone.add_smul_mem_interior {C : Set W} (hC : IsCone C) {v t : W} (hv : v ∈ C) (ht : t ∈ interior C) {ε : ℝ} (hε : 0 < ε) :
    v + ε • t ∈ interior C := by
  have h1 : IsOpen ((fun w ↦ ε⁻¹ • (w - v)) ⁻¹' interior C) := isOpen_interior.preimage (by fun_prop)
  refine interior_maximal (fun w hw ↦ ?_) h1 ?_
  · have h2 := hC.add hv (hC.smul hε (interior_subset hw))
    rwa [smul_inv_smul₀ hε.ne', add_sub_cancel] at h2
  · rw [mem_preimage, add_sub_cancel_left, inv_smul_smul₀ hε.ne']; exact ht

end Vec

namespace ConePair

variable [FiniteDimensional ℝ E] {P : ConePair E M} {V : (x : M) → TangentSpace 𝓘(ℝ, E) x}

/-- **The hypothesis of the text**: `V + εT ∈ Ω` for `ε > 0`. The field `T` need not be continuous. -/
theorem limCausality_dominatesEquation_transportAlong_of_add_smul (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (h0 : ∀ x, V x ≠ 0)
    {T : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hT : ∀ x, ∀ ε : ℝ, 0 < ε → V x + ε • T x ∈ coneAt P.timelike.carrier x) :
    P.limCausality.DominatesEquation (transportAlong B V) :=
  limCausality_dominatesEquation_transportAlong hV h0 fun x ↦ mem_closure_of_add_smul_mem (hT x)

/-- **`V` in the closed cones, the open cones being the interiors of the closed ones, and not empty.** No closed cone is full. -/
theorem limCausality_dominatesEquation_transportAlong_of_interior (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hint : ∀ x, coneAt P.timelike.carrier x = interior (coneAt P.causal.carrier x)) (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (hVC : ∀ x, V x ∈ coneAt P.causal.carrier x) :
    P.limCausality.DominatesEquation (transportAlong B V) := by
  refine limCausality_dominatesEquation_transportAlong hV (fun x h ↦ (hreg x).zero_notMem (h ▸ hVC x)) fun x ↦ ?_
  obtain ⟨t, ht⟩ := hne x
  rw [hint] at ht ⊢
  exact mem_closure_of_add_smul_mem fun ε hε ↦ (P.causal.isCone x).add_smul_mem_interior (hVC x) ht hε

/-- **`V` in the closed cones, for matching cones.** No closed cone is full. -/
theorem limCausality_dominatesEquation_transportAlong_of_isMatched (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (hm : P.IsMatched)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) (hVC : ∀ x, V x ∈ coneAt P.causal.carrier x) :
    P.limCausality.DominatesEquation (transportAlong B V) := by
  refine limCausality_dominatesEquation_transportAlong hV (fun x h ↦ (hreg x).zero_notMem (h ▸ hVC x)) fun x ↦ ?_
  obtain ⟨t, ht⟩ := (hm x).1
  exact mem_closure_of_add_smul_mem fun ε hε ↦ (hm x).2 _ (hVC x) _ ((P.timelike.isCone x).smul hε ht)

/-! ### The maps constant along all the limits of timelike curves -/

end ConePair

/-- A locally constant map is constant along `≤`, for every causality. -/
theorem Causality.mem_invariants_of_isLocallyConstant {X : Type v} [TopologicalSpace X] (C : Causality X) {U : Opens X} {v : U → B}
    (h : IsLocallyConstant v) : v ∈ (C.invariants B).Sol U := by
  let O : U → Opens X := fun p ↦ ⟨Subtype.val '' {z | v z = v p}, U.isOpen.isOpenMap_subtype_val _ (h.isOpen_fiber (v p))⟩
  refine Equation.glue_family (ι := U) O (fun p ↦ ?_) (fun x hx ↦ ⟨⟨x, hx⟩, ⟨x, hx⟩, rfl, rfl⟩) fun p ↦ ?_
  · rintro _ ⟨z, -, rfl⟩
    exact z.2
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ -
    exact hx.trans hy.symm

/-- **If each point has a point before it for `≪`, in every open set, the maps constant along `≤` are the locally constant ones.** -/
theorem Causality.mem_invariants_iff_isLocallyConstant {X : Type v} [TopologicalSpace X] {C : Causality X}
    (hC : ∀ (U : Opens X), ∀ p ∈ U, ∃ y ∈ U, C.lt U y p) {U : Opens X} {v : U → B} : v ∈ (C.invariants B).Sol U ↔ IsLocallyConstant v := by
  refine ⟨fun hv ↦ (IsLocallyConstant.iff_eventually_eq v).2 fun p ↦ ?_, C.mem_invariants_of_isLocallyConstant⟩
  obtain ⟨y, hy, hlt⟩ := hC U p p.2
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds ((C.isOpen_lt_right U y).mem_nhds hlt)] with z hz
  exact (hv ⟨y, hy⟩ z (C.le_of_lt hz)).symm.trans (hv ⟨y, hy⟩ p (C.le_of_lt hlt))

namespace ConePair

variable {P : ConePair E M}

/-- **With no empty open cone, the maps constant along all the causal curves of the closed cones are the locally constant ones.** -/
theorem mem_invariants_iff_isLocallyConstant (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) {U : Opens M} {v : U → B} :
    v ∈ (P.causality.invariants B).Sol U ↔ IsLocallyConstant v :=
  Causality.mem_invariants_iff_isLocallyConstant fun U p hp ↦
    let ⟨a, ha, _, _, h, _⟩ := exists_lt_lt (hne p) hp (U.isOpen.mem_nhds hp)
    ⟨a, ha, h⟩

/-- **With no empty open cone, the maps constant along the limits of timelike curves are the locally constant ones.** -/
theorem limCausality_mem_invariants_iff (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) {U : Opens M} {v : U → B} :
    v ∈ (P.limCausality.invariants B).Sol U ↔ IsLocallyConstant v :=
  Causality.mem_invariants_iff_isLocallyConstant (C := P.limCausality) fun U p hp ↦
    let ⟨a, ha, _, _, h, _⟩ := exists_lt_lt (hne p) hp (U.isOpen.mem_nhds hp)
    ⟨a, ha, h⟩

variable [FiniteDimensional ℝ E]

/-- The maps constant along the limits of timelike curves are determined by the past. -/
theorem limCausality_determinedByPast_invariants (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) {u : M → B} (hu : (P.limCausality.invariants B).IsSolution u) :
    P.limCausality.DeterminedByPast (P.limCausality.invariants B) u := by
  intro p N hN
  obtain ⟨τ, hτ⟩ := hne p
  -- a field which is constant in the chart
  set e := chartAt E p with he
  have hp : p ∈ e.source := mem_chart_source E p
  set w := chartCoord p (⟨p, τ⟩ : TangentBundle 𝓘(ℝ, E) M) with hw
  let V : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun x ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) w : E)
  have hVc : ∀ x ∈ e.source, (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M) = chartVec p (e x, w) := fun x hx ↦ by
    have h1 : e.symm (e x) = x := e.left_inv hx
    exact TotalSpace.ext h1.symm (HEq.rfl)
  have hcont : ContinuousOn (fun x ↦ (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M)) e.source := by
    refine ContinuousOn.congr ?_ hVc
    exact (continuousOn_chartVec p).comp (e.continuousOn.prodMk continuousOn_const) fun x hx ↦ ⟨e.map_source hx, trivial⟩
  have hVp : (⟨p, V p⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨p, τ⟩ := (hVc p hp).trans (chartVec_chartCoord (p := ⟨p, τ⟩) hp)
  have hVp' : V p = τ := eq_of_heq (TotalSpace.mk.inj hVp).2
  have hN' : N ∩ (e.source ∩ {x | (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.timelike.carrier}) ∈ 𝓝 p := by
    refine inter_mem hN ((hcont.isOpen_inter_preimage e.open_source P.timelike.isOpen).mem_nhds ⟨hp, ?_⟩)
    rw [mem_preimage, hVp]; exact hτ
  obtain ⟨U, hpU, hUN, h⟩ := P.timelike.exists_opens_eq_near hN' (hcont.mono fun x hx ↦ hx.2.1)
    (fun h0 ↦ (hreg p).zero_notMem (P.subset (show (⟨p, 0⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ P.timelike.carrier by rw [← h0, hVp]; exact hτ)))
    fun x hx ↦ subset_closure hx.2.2
  refine ⟨U, hpU, hUN.trans inter_subset_left, fun v hv hbef ↦ h B v (fun x ↦ u x) (fun s γ hs _ hγ ↦ ?_) hbef⟩
  have h1 : P.limCausality.le U (γ 0) (γ 1) := LimLe.of_step ⟨γ, 0, 1, hγ, rfl, rfl⟩
  exact ⟨hv _ _ h1, hu ⟨_, trivial⟩ ⟨_, trivial⟩ (P.limCausality.le_mono le_top h1)⟩

/-- **The maps constant along the limits of timelike curves are dominated by them**: no open cone is empty, no closed cone is full. No vector field is
given. Since no open cone is empty, these maps are the locally constant ones (`limCausality_mem_invariants_iff`). -/
theorem limCausality_dominatesEquation_invariants (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : P.limCausality.DominatesEquation (P.limCausality.invariants B) := by
  intro u hu
  refine ⟨limCausality_determinedByPast_invariants hreg hne hu, ?_⟩
  have hsub : ∀ U, (P.limCausality.invariants B).Sol U ⊆ (P.reverse.limCausality.invariants B).Sol U := fun U v hv x y hxy ↦ by
    rw [limCausality_reverse] at hxy
    exact (hv y x hxy).symm
  have h1 : P.reverse.limCausality.DeterminedByPast (P.limCausality.invariants B) u := by
    refine .of_sol_subset hsub (limCausality_determinedByPast_invariants (P := P.reverse) (fun x ↦ ?_) (fun x ↦ ?_) (hsub ⊤ hu))
    · obtain ⟨l, hl⟩ := hreg x
      exact ⟨-l, fun v hv ↦ by simpa using hl (-v) hv⟩
    · obtain ⟨v, hv⟩ := hne x
      refine ⟨-v, ?_⟩
      change - -v ∈ coneAt P.timelike.carrier x
      rwa [neg_neg]
  rwa [limCausality_reverse] at h1

/-- **For the maps constant along all the causal curves of the closed cones** the limits of timelike curves are enough, if no open cone is empty. These maps
are then the locally constant ones (`mem_invariants_iff_isLocallyConstant`). -/
theorem limCausality_dominatesEquation_invariants_causality (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x))
    (hne : ∀ x, (coneAt P.timelike.carrier x).Nonempty) : P.limCausality.DominatesEquation (P.causality.invariants B) :=
  .of_sol_subset (E := P.limCausality.invariants B) (fun _ _ hu x y hxy ↦ hu x y (P.limCausality_leNested hxy))
    (limCausality_dominatesEquation_invariants hreg hne)

end ConePair

end Causal
