import Causal.Cone.Reparam
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# The causality of a closed cone field is locally closed at its regular points

Target `T-cone-local-closedness`. No label of ETT is certified; cited: `theo:geroch` — `ETT.tex:1256`, DEC-148.
Source of the limit argument: Bernard–Suhr, arXiv 1512.08410, Lemma 2.12.

`M` is a `C¹` manifold modelled on a normed space of finite dimension, `P` a cone pair.

* **`ConePair.exists_opens_closure_le`**: at a point `x₀` where the closed cone is regular (perhaps empty), every
  neighbourhood `N` contains open sets `U ∋ x₀` and `V ⊇ U` such that
  1. `≤_U` is closed in `U × U`;
  2. a causal curve of `V` with ends in `U` stays in `U`, so `≤_V` and `≤_U` agree on `U`;
  3. `≤_V` is antisymmetric.
* `ConePair.exists_closedOn`: without singular point, every point has an open `U` with `≤_U` closed in `U × U`, the second
  reading of DEC-148.
* `ConePair.localLimits_le`: then every point has an open `U` such that a limit in `U × U` of pairs related in `U` is
  related in `M`. This is `LocalLimitsLe` of the scaffold (`CausalScaffold.CauchyClosedOrder`), written out.

## The argument

In a chart at `x₀`, a linear form `p` satisfies `δ ‖w‖ ≤ p w` on the cones near `x₀`. Along a causal curve,
`p - δ ‖· - q₀‖` does not decrease and `p + δ ‖· - q₀‖` does not decrease; so
`U = {δ ‖q - q₀‖ < r + p (q - q₀), δ ‖q - q₀‖ < r - p (q - q₀)}` keeps the causal curves that start and end in it. The curves
that realise `x_n ≤_U y_n` are given a common Lipschitz constant (`IsLipCurve.exists_reparam`), a subsequence converges
(Arzelà–Ascoli), and the limit is causal (`IsLipCurve.of_tendsto_const`).

## Hypothesis checklist

| | here |
|---|---|
| closed cone field (Bernard–Suhr, Definition 1.2) | ✓ |
| no singular point | ✓ asked at the point only; degenerate points (empty cone) allowed |
| open cones, push-up, tarentin, strong causality, causality | not used |
| `M` Hausdorff, second countable | not used |
| finite dimension | ✓ asked |

## SCOPE (disclosed)

* A singular point cannot be allowed: `Causal.not_localLimits_fullOn_wiggle` (`Causal.Model.ConeFieldClosed`).
* **The first reading of DEC-148**, `≤_M` closed near every point, is not claimed: it also speaks of the curves that leave `U` and
  come back. By hand, the torus with, as cones, the half lines of an irrational flow has every other property here, and `≤_M` closed
  near no point. The two readings agree on a strongly causal spacetime (by hand), and in the presence of a Cauchy surface on a
  causal, tarentin one (`CausalScaffold.CauchyClosedOrder`, `tfae_closed_near`).
* The `≤` is that of locally Lipschitz curves. Nothing is said of the smaller relation of the piecewise `C¹` causal curves.
* `theo:geroch` is neither proved nor marked here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal BoundedContinuousFunction

noncomputable section

namespace Causal

universe u v

/-- **Arzelà–Ascoli for curves over `[0, 1]`** with a common Lipschitz constant in a compact set: a subsequence
converges, jointly in the index and the parameter. -/
theorem exists_subseq_of_lipschitzOnWith {X : Type*} [MetricSpace X] {K : ℝ≥0} {B : Set X} (hB : IsCompact B)
    {c : ℕ → ℝ → X} (hc : ∀ n, LipschitzOnWith K (c n) (Icc 0 1)) (hcB : ∀ n, ∀ t ∈ Icc (0 : ℝ) 1, c n t ∈ B) :
    ∃ (φ : ℕ → ℕ) (d : ℝ → X), StrictMono φ ∧ LipschitzOnWith K d (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, d t ∈ B) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun z : ℕ × ℝ ↦ c (φ z.1) z.2) (atTop ×ˢ 𝓝[Icc 0 1] t) (𝓝 (d t)) := by
  set A : Set (Icc (0 : ℝ) 1 →ᵇ X) := {f | LipschitzWith K f ∧ ∀ x, f x ∈ B} with hA
  have hAc : IsClosed A := by
    have : A = (⋂ (x) (y), {f : Icc (0 : ℝ) 1 →ᵇ X | dist (f x) (f y) ≤ K * dist x y}) ∩ ⋂ x, {f | f x ∈ B} := by
      ext f
      simp only [hA, mem_setOf_eq, mem_inter_iff, mem_iInter, lipschitzWith_iff_dist_le_mul]
    rw [this]
    exact (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_le
      ((continuous_eval_const x).dist (continuous_eval_const y))
        continuous_const).inter
      (isClosed_iInter fun x ↦ hB.isClosed.preimage (continuous_eval_const x))
  have hAk : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂ B hB A hAc (fun f x hf ↦ hf.2 x)
    (LipschitzWith.uniformEquicontinuous _ K fun f ↦ f.2.1).equicontinuous
  set F : ℕ → Icc (0 : ℝ) 1 →ᵇ X := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨(Icc (0 : ℝ) 1).restrict (c n), (hc n).continuousOn.restrict⟩ with hF
  have hFA : ∀ n, F n ∈ A := fun n ↦ ⟨(hc n).to_restrict, fun x ↦ hcB n x x.2⟩
  obtain ⟨f, hf, φ, hφ, hlim⟩ := hAk.tendsto_subseq hFA
  refine ⟨φ, fun t ↦ f (projIcc 0 1 zero_le_one t), hφ, ?_, fun t _ ↦ hf.2 _, fun t ht ↦ ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have := hf.1.dist_le_mul (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one t)
    rwa [projIcc_of_mem _ hs, projIcc_of_mem _ ht] at this ⊢
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ n in atTop, dist (F (φ n)) f < ε / 2 := (Metric.tendsto_nhds.1 hlim) _ (half_pos hε)
    have h2 : ∀ᶠ s in 𝓝[Icc 0 1] t, s ∈ Icc (0 : ℝ) 1 ∧
        dist (f (projIcc 0 1 zero_le_one s)) (f (projIcc 0 1 zero_le_one t)) < ε / 2 :=
      (eventually_mem_nhdsWithin).and (((f.continuous.comp continuous_projIcc).tendsto t).mono_left nhdsWithin_le_nhds
        (Metric.ball_mem_nhds _ (half_pos hε)))
    filter_upwards [h1.prod_mk h2] with z hz
    have h3 : c (φ z.1) z.2 = F (φ z.1) (projIcc 0 1 zero_le_one z.2) := by
      rw [projIcc_of_mem _ hz.2.1]; rfl
    rw [h3]
    calc _ ≤ _ := dist_triangle _ (f (projIcc 0 1 zero_le_one z.2)) _
      _ < ε / 2 + ε / 2 := add_lt_add ((BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hz.1) hz.2.2
      _ = ε := add_halves ε

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- A causal relation is realised by a causal curve over `[0, 1]`. -/
theorem ConeLe.exists_unit {C : ClosedConeField E M} {U : Set M} {x y : M} (h : ConeLe C.withZero U x y) :
    ∃ γ : ℝ → M, IsLipCurve C.withZero U γ 0 1 ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  rcases hγ.le.eq_or_lt with rfl | hab
  · have hx := hγ.mem a ⟨le_rfl, le_rfl⟩
    refine ⟨fun _ ↦ γ a, ⟨zero_le_one, fun _ _ ↦ hx, fun t _ ↦ ⟨continuousWithinAt_const, 0, univ, univ_mem,
      (LipschitzWith.const _).lipschitzOnWith⟩, Eventually.of_forall fun t _ ↦ ⟨mdifferentiableAt_const, Or.inr ?_⟩⟩,
      rfl, rfl⟩
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ ↦ γ a) t (1 : ℝ) = 0
    rw [mfderiv_const]; rfl
  · have hk : 0 < b - a := sub_pos.2 hab
    refine ⟨_, hγ.comp_affine (k := b - a) (m := a) hk.ne' zero_le_one (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      fun p hp ↦ C.smul_mem_withZero p hp _ hk.le, by simp, by simp⟩
    · exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- **Local closedness of `≤` at a regular point** of a closed cone field. Every neighbourhood of `x₀` contains open sets
`U ∋ x₀` and `V ⊇ U` with: `≤_U` closed in `U × U`; every causal curve of `V` with ends in `U` stays in `U`; `≤_V`
antisymmetric. -/
theorem ClosedConeField.exists_opens_closure_coneLe [FiniteDimensional ℝ E] (C : ClosedConeField E M) {x₀ : M}
    (hreg : IsRegularCone (coneAt C.carrier x₀)) {N : Set M} (hN : N ∈ 𝓝 x₀) :
    ∃ U V : Opens M, x₀ ∈ U ∧ U ≤ V ∧ (V : Set M) ⊆ N ∧
      closure {z : M × M | ConeLe C.withZero (U : Set M) z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | ConeLe C.withZero (U : Set M) z.1 z.2} ∧
      (∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve C.withZero (V : Set M) γ a b → γ a ∈ U → γ b ∈ U →
        IsLipCurve C.withZero (U : Set M) γ a b) ∧
      ∀ x y, ConeLe C.withZero (V : Set M) x y → ConeLe C.withZero (V : Set M) y x → x = y := by
  set e := chartAt E x₀ with he
  set q₀ := e x₀ with hq₀'
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have hq₀ : q₀ ∈ e.target := e.map_source hx₀
  -- the form
  obtain ⟨p, hp⟩ : IsRegularCone (C.inChart x₀ q₀) := by
    obtain ⟨p', hp'⟩ : IsRegularCone (coneAt C.carrier (e.symm q₀)) := by rwa [e.left_inv hx₀]
    exact ⟨p'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm q₀), fun v hv ↦ hp' _ hv⟩
  obtain ⟨δ, hδ, hev⟩ := C.exists_norm_le_form hq₀ hp
  have hN' : e.symm ⁻¹' N ∈ 𝓝 q₀ := (e.continuousAt_symm hq₀).preimage_mem_nhds (by rwa [e.left_inv hx₀])
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hev (inter_mem (e.open_target.mem_nhds hq₀) hN'))
  -- the open set `V`
  set V : Opens M := ⟨e.source ∩ e ⁻¹' Metric.ball q₀ R, e.isOpen_inter_preimage Metric.isOpen_ball⟩ with hV
  have hVsrc : ∀ x ∈ V, x ∈ e.source := fun x hx ↦ hx.1
  have hVp : ∀ x ∈ V, ∀ w, chartVec x₀ (e x, w) ∈ C.withZero → δ * ‖w‖ ≤ p w := fun x hx ↦ (hball hx.2).1
  have hVe : ∀ {q}, q ∈ Metric.ball q₀ R → e.symm q ∈ V := fun {q} hq ↦ by
    have hq' := (hball hq).2.1
    exact ⟨e.map_target hq', by rw [mem_preimage, e.right_inv hq']; exact hq⟩
  have hcurve : ∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve C.withZero (V : Set M) γ a b → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      s ≤ t → δ * ‖e (γ t) - e (γ s)‖ ≤ p (e (γ t)) - p (e (γ s)) := by
    intro γ a b hγ s hs t ht hst
    rw [← map_sub]
    exact hγ.norm_sub_le_form hδ.le (fun t ht ↦ hVsrc _ (hγ.mem t ht)) (fun t ht ↦ hVp _ (hγ.mem t ht)) hs ht hst
  -- the open set `U`
  set r : ℝ := δ * R / 2 with hr
  have hr0 : 0 < r := by positivity
  set G : Set E := {q | δ * ‖q - q₀‖ < r + p (q - q₀)} ∩ {q | δ * ‖q - q₀‖ < r - p (q - q₀)} with hG
  have hGo : IsOpen G := (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hGb : ∀ q ∈ G, δ * ‖q - q₀‖ < r := fun q hq ↦ by
    have h1 : δ * ‖q - q₀‖ < r + p (q - q₀) := hq.1
    have h2 : δ * ‖q - q₀‖ < r - p (q - q₀) := hq.2
    linarith
  have hBR : ∀ q, δ * ‖q - q₀‖ ≤ r → q ∈ Metric.ball q₀ R := fun q hq ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    by_contra hc
    have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hδ.le
    rw [hr] at hq
    nlinarith [mul_pos hδ hR]
  set U : Opens M := ⟨e.source ∩ e ⁻¹' G, e.isOpen_inter_preimage hGo⟩ with hU
  have hUV : U ≤ V := fun x hx ↦ ⟨hx.1, hBR _ (hGb _ hx.2).le⟩
  have hx₀U : x₀ ∈ U := ⟨hx₀, by simp [hG, ← hq₀', hr0]⟩
  -- curves of `V` with ends in `U` stay in `U`
  have hconv : ∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve C.withZero (V : Set M) γ a b → γ a ∈ U → γ b ∈ U →
      IsLipCurve C.withZero (U : Set M) γ a b := by
    intro γ a b hγ ha hb
    have hIa : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
    have hIb : b ∈ Icc a b := ⟨hγ.le, le_rfl⟩
    refine hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ ⟨hVsrc _ (hγ.mem t ht), ?_, ?_⟩
    · have h1 := hcurve γ a b hγ a hIa t ht ht.1
      have h2 : δ * ‖e (γ a) - q₀‖ < r + p (e (γ a) - q₀) := ha.2.1
      have h3 := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (e (γ t)) (e (γ a)) q₀) hδ.le
      change δ * ‖e (γ t) - q₀‖ < r + p (e (γ t) - q₀)
      rw [map_sub] at h2 ⊢
      linarith
    · have h1 := hcurve γ a b hγ t ht b hIb ht.2
      have h2 : δ * ‖e (γ b) - q₀‖ < r - p (e (γ b) - q₀) := hb.2.2
      have h3 := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub (e (γ t)) (e (γ b)) q₀) hδ.le
      rw [norm_sub_rev (e (γ t)) (e (γ b))] at h3
      change δ * ‖e (γ t) - q₀‖ < r - p (e (γ t) - q₀)
      rw [map_sub] at h2 ⊢
      linarith
  refine ⟨U, V, hx₀U, hUV, fun x hx ↦ ?_, ?_, hconv, ?_⟩
  · have := (hball hx.2).2.2
    rwa [mem_preimage, e.left_inv hx.1] at this
  · -- closedness
    rintro ⟨x, y⟩ ⟨hcl, hx, hy⟩
    have hxs : x ∈ e.source := hx.1
    have hys : y ∈ e.source := hy.1
    -- sequences, in the chart
    have hcont : ContinuousAt (fun z : M × M ↦ (e z.1, e z.2)) (x, y) :=
      ((e.continuousAt hxs).comp continuousAt_fst).prodMk ((e.continuousAt hys).comp continuousAt_snd)
    have hcl' := hcont.continuousWithinAt.mem_closure_image hcl
    obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.1 hcl'
    choose w hw hwz using hz
    have hγex : ∀ n, ∃ γ : ℝ → M, IsLipCurve C.withZero (U : Set M) γ 0 1 ∧ γ 0 = (w n).1 ∧ γ 1 = (w n).2 :=
      fun n ↦ ConeLe.exists_unit (hw n)
    choose γ hγ hγ0 hγ1 using hγex
    -- a common Lipschitz constant
    set Λ : ℝ := 2 * r + 1 with hΛ
    have hΛn : ∀ n, p (e (γ n 1) - e (γ n 0)) + 1 ≤ Λ := by
      intro n
      have h0 : γ n 0 ∈ U := (hγ n).mem 0 ⟨le_rfl, zero_le_one⟩
      have h1 : γ n 1 ∈ U := (hγ n).mem 1 ⟨zero_le_one, le_rfl⟩
      have h2 : δ * ‖e (γ n 0) - q₀‖ < r + p (e (γ n 0) - q₀) := h0.2.1
      have h3 : δ * ‖e (γ n 1) - q₀‖ < r - p (e (γ n 1) - q₀) := h1.2.2
      have h4 := mul_nonneg hδ.le (norm_nonneg (e (γ n 0) - q₀))
      have h5 := mul_nonneg hδ.le (norm_nonneg (e (γ n 1) - q₀))
      rw [map_sub] at h2 h3 ⊢
      rw [hΛ]; linarith
    have hrep : ∀ n, ∃ γ' : ℝ → M, IsLipCurve C.withZero (U : Set M) γ' 0 1 ∧ γ' 0 = γ n 0 ∧ γ' 1 = γ n 1 ∧
        LipschitzOnWith (Real.toNNReal (Λ / δ)) (fun t ↦ e (γ' t)) (Icc 0 1) := fun n ↦
      (hγ n).exists_reparam hδ (fun t ht ↦ ((hγ n).mem t ht).1)
        (fun t ht ↦ hVp _ (hUV ((hγ n).mem t ht))) (hΛn n)
    choose c hc hc0 hc1 hcL using hrep
    -- a convergent subsequence
    haveI : ProperSpace E := FiniteDimensional.proper_real E
    have hB : IsCompact (Metric.closedBall q₀ (r / δ)) := isCompact_closedBall _ _
    have hBball : ∀ q ∈ Metric.closedBall q₀ (r / δ), q ∈ Metric.ball q₀ R := fun q hq ↦ hBR q (by
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hδ] at hq
      linarith)
    obtain ⟨φ, d, hφ, hdL, hdB, hlim⟩ := exists_subseq_of_lipschitzOnWith hB hcL fun n t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, le_div_iff₀ hδ, mul_comm]
      exact (hGb _ ((hc n).mem t ht).2).le
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ Metric.ball q₀ R := fun t ht ↦ hBball _ (hdB t ht)
    have hdt : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ e.target := fun t ht ↦ (hball (hd t ht)).2.1
    -- its limit is causal
    have hcausal : IsLipCurve C.withZero (V : Set M) (e.symm ∘ d) 0 1 := by
      refine IsLipCurve.of_tendsto_const (V := (U : Set M)) (c := fun n ↦ c (φ n)) zero_le_one (fun n ↦ hc (φ n))
        (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ hVe (hd t ht)
      · have h1 := (e.continuousAt_symm (hdt t ht)).tendsto.comp (hlim t ht)
        refine h1.congr' ?_
        have h2 : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝[Icc 0 1] t, z.2 ∈ Icc (0 : ℝ) 1 :=
          tendsto_snd.eventually eventually_mem_nhdsWithin
        filter_upwards [h2] with z hz
        exact e.left_inv ((hc (φ z.1)).mem z.2 hz).1
      · have h1 : LipAt E d (Icc 0 1) t := ⟨hdL.continuousOn t ht, _, Icc 0 1, self_mem_nhdsWithin, hdL⟩
        exact h1.comp (contMDiffAt_chart_symm (hdt t ht))
    -- its ends are `x` and `y`
    have hends : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ e (c (φ n) t)) atTop (𝓝 (d t)) := fun t ht ↦
      (hlim t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
    have hd0 : d 0 = e x := by
      refine tendsto_nhds_unique (hends 0 ⟨le_rfl, zero_le_one⟩) ?_
      have h1 : Tendsto (fun n ↦ (z n).1) atTop (𝓝 (e x)) := (continuous_fst.tendsto _).comp hzlim
      refine (h1.comp hφ.tendsto_atTop).congr fun n ↦ ?_
      simp only [Function.comp_apply]
      rw [hc0, hγ0, ← hwz]
    have hd1 : d 1 = e y := by
      refine tendsto_nhds_unique (hends 1 ⟨zero_le_one, le_rfl⟩) ?_
      have h1 : Tendsto (fun n ↦ (z n).2) atTop (𝓝 (e y)) := (continuous_snd.tendsto _).comp hzlim
      refine (h1.comp hφ.tendsto_atTop).congr fun n ↦ ?_
      simp only [Function.comp_apply]
      rw [hc1, hγ1, ← hwz]
    have h0 : (e.symm ∘ d) 0 = x := by rw [Function.comp_apply, hd0, e.left_inv hxs]
    have h1 : (e.symm ∘ d) 1 = y := by rw [Function.comp_apply, hd1, e.left_inv hys]
    exact ⟨_, 0, 1, hconv _ 0 1 hcausal (h0 ▸ hx) (h1 ▸ hy), h0, h1⟩
  · -- antisymmetry
    rintro x y ⟨γ, a, b, hγ, rfl, rfl⟩ ⟨γ', a', b', hγ', h1, h2⟩
    have h3 := hcurve γ a b hγ a ⟨le_rfl, hγ.le⟩ b ⟨hγ.le, le_rfl⟩ hγ.le
    have h4 := hcurve γ' a' b' hγ' a' ⟨le_rfl, hγ'.le⟩ b' ⟨hγ'.le, le_rfl⟩ hγ'.le
    rw [h1, h2] at h4
    have h5 := mul_nonneg hδ.le (norm_nonneg (e (γ a) - e (γ b)))
    have h6 : δ * ‖e (γ b) - e (γ a)‖ ≤ 0 := by linarith
    have h7 : ‖e (γ b) - e (γ a)‖ ≤ 0 := nonpos_of_mul_nonpos_right h6 hδ
    exact (e.injOn (hVsrc _ (hγ.mem b ⟨hγ.le, le_rfl⟩)) (hVsrc _ (hγ.mem a ⟨le_rfl, hγ.le⟩))
      (sub_eq_zero.1 (norm_le_zero_iff.1 h7))).symm

namespace ConePair

variable [FiniteDimensional ℝ E] (P : ConePair E M)

/-- **The causality of a cone pair is locally closed at the regular points**: every neighbourhood of `x₀` contains open
sets `U ∋ x₀` and `V ⊇ U` with `≤_U` closed in `U × U`, `≤_V` equal to `≤_U` on `U`, and `≤_V` antisymmetric. -/
theorem exists_opens_closure_le {x₀ : M} (hreg : IsRegularCone (coneAt P.causal.carrier x₀)) {N : Set M}
    (hN : N ∈ 𝓝 x₀) : ∃ U V : Opens M, x₀ ∈ U ∧ U ≤ V ∧ (V : Set M) ⊆ N ∧
      closure {z : M × M | P.causality.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
        {z : M × M | P.causality.le U z.1 z.2} ∧
      (∀ x ∈ U, ∀ y ∈ U, P.causality.le V x y → P.causality.le U x y) ∧
      ∀ x y, P.causality.le V x y → P.causality.le V y x → x = y := by
  obtain ⟨U, V, h1, h2, h3, h4, h5, h6⟩ := P.causal.exists_opens_closure_coneLe hreg hN
  refine ⟨U, V, h1, h2, h3, h4, ?_, h6⟩
  rintro x hx y hy ⟨γ, a, b, hγ, rfl, rfl⟩
  exact ⟨γ, a, b, h5 γ a b hγ hx hy, rfl, rfl⟩

/-- **Without singular point, every point has an open `U` with `≤_U` closed in `U × U`** (the second reading of
DEC-148). -/
theorem exists_closedOn (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ closure {z : M × M | P.causality.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | P.causality.le U z.1 z.2} := by
  obtain ⟨U, -, h1, -, -, h4, -⟩ := P.exists_opens_closure_le (hreg x₀) univ_mem
  exact ⟨U, h1, h4⟩

/-- **Without singular point, local limits are related**: `LocalLimitsLe` of the scaffold, written out. -/
theorem localLimits_le (hreg : ∀ x, IsRegularCone (coneAt P.causal.carrier x)) (x₀ : M) :
    ∃ U : Opens M, x₀ ∈ U ∧ closure {z : M × M | P.causality.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
      {z : M × M | P.causality.le ⊤ z.1 z.2} := by
  obtain ⟨U, h1, h2⟩ := P.exists_closedOn hreg x₀
  exact ⟨U, h1, fun _ hz ↦ P.causality.le_mono le_top (h2 hz)⟩

end ConePair

end Causal
