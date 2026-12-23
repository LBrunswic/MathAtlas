import Lorentz.SmoothCausal
import Lorentz.NullGeodesic.Corner

/-!
# Two maps with the same first jet at the foot of a geodesic

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
The step « We now claim that $\psi = \phi$ holds in $N \cap \overline{U}$ » of Sbierski's proof of Thm 3.6
(arXiv:1309.7591, `Maximal_GHD2.tex:697`), near one point of the slice.

* `Metric.eq_of_firstOrderEqAt_foot`: `γ` is a geodesic over `[0, 1]` with `γ(]0, 1]) ⊆ U`, `ψ` is isometric on `U` and is
  the restriction of a C¹ map `φ` defined near `γ([0, 1])`, `f` is isometric near `γ([0, 1])`. **If `f` and `φ` agree to
  first order at `γ 0`, then `f(γ 1) = ψ(γ 1)`.** The foot `γ 0` may be on `∂U`: `φ` need not be isometric beyond `U`.
* `TimeOrientation.IsSlice.eventually_exists_foot`: **the points of `U` near a point of the slice are reached from the slice
  by a geodesic that stays in `U` after its foot**. It is the geodesic through `q`, whose time separation defines the
  slice; the foot is `exp_q((c / τ_q(x)) exp_q⁻¹(x))`.

The paper applies « the same continuity argument as in the proof of Lemma 3.1 » to `N ∩ closure U`. The geodesics that this
argument uses must stay in `closure U`; the radial geodesics of `q` do. No Cauchy property of the slice is used.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | ⚠ weakened: C² metrics on C³ manifolds, `ψ` and `f` C², `φ` C¹ |
| `U` globally hyperbolic with Cauchy surface `S` | ⚠ weakened in the foot lemma: causally convex |

## SCOPE (disclosed)

* Local statements, near one point of the slice.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {N : Type v'} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') 1 N]

/-! ### The image of a geodesic at its end point -/

namespace Metric

section Foot

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N]
  [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E') 3 N] {gM : Metric E M} {gN : Metric E' N}

omit [FiniteDimensional ℝ E'] [IsManifold 𝓘(ℝ, E) 3 M] [IsManifold 𝓘(ℝ, E') 1 N] [T2Space N]
  [IsManifold 𝓘(ℝ, E') 3 N] [FiniteDimensional ℝ E] in
/-- The velocity of a C¹ curve is a continuous curve of the tangent bundle. -/
theorem continuousOn_velocityOn_of_contMDiffOn {γ : ℝ → M} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ J) :
    ContinuousOn (fun t ↦ (⟨γ t, velocityOn γ J t⟩ : TangentBundle 𝓘(ℝ, E) M)) J := by
  have h1 := hγ.continuousOn_tangentMapWithin le_rfl hJ.uniqueMDiffOn
  have h2 : Continuous fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
    have : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ).tangent 0 fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ) := by
      intro t
      rw [Bundle.contMDiffAt_totalSpace]
      exact ⟨contMDiffAt_id, by simpa using contMDiffAt_const⟩
    exact this.continuous
  exact h1.comp h2.continuousOn fun t ht ↦ ht

/-- **Two maps with the same first jet at the foot of a geodesic have the same value at its end.** -/
theorem eq_of_firstOrderEqAt_foot (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hgM : gM.IsCkMetric 2)
    (hgN : gN.IsCkMetric 2) {l : ℕ∞ω} (hl : 2 ≤ l) {U O : Opens M} {ψ f φ : M → N} {s : Set M} (hs : IsOpen s)
    (hψ : gM.IsIsometricOn gN l U ψ) (hf : gM.IsIsometricOn gN l O f) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') 1 φ s)
    (hφψ : EqOn φ ψ (s ∩ U)) {γ : ℝ → M} (hγ : gM.IsGeodesicOn γ (Icc 0 1)) (hγO : MapsTo γ (Icc 0 1) O)
    (hγs : MapsTo γ (Icc 0 1) s) (hγU : MapsTo γ (Ioc 0 1) U) (h : FirstOrderEqAt E E' f φ (γ 0)) :
    f (γ 1) = ψ (γ 1) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 N := .of_le (n := 3) (by norm_num)
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hgM1 := hgM.of_le (m := 1) (by norm_num)
  have hgN1 := hgN.of_le (m := 1) (by norm_num)
  have hsub : Ioc (0 : ℝ) 1 ⊆ Icc 0 1 := Ioc_subset_Icc_self
  -- the image by `f`
  have h1 := (hf.isGeodesicOn_comp hdim hl hgM1 hgN1 hγ hγO).exp_eq hgN
  have h2 : (velocityOn (E := E') (fun t ↦ f (γ t)) (Icc 0 1) 0 : E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ 0) (velocityOn (E := E) γ (Icc 0 1) 0) :=
    hγ.velocityOn_comp_of_mdifferentiableAt uniqueDiffOn_Icc_zero_one h01 (hf.mdifferentiableAt hl0 (hγO h01))
  -- the image by `φ`, over `]0, 1]`
  have h3 : gN.IsGeodesicOn (fun t ↦ φ (γ t)) (Ioc 0 1) :=
    (hψ.isGeodesicOn_comp hdim hl hgM1 hgN1 (hγ.mono hsub) hγU).congr fun t ht ↦
      hφψ ⟨hγs (hsub ht), hγU ht⟩
  let G : ℝ → TangentBundle 𝓘(ℝ, E') N := fun t ↦
    ⟨φ (γ t), (1 - t) • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') φ (γ t) (velocityOn (E := E) γ (Icc 0 1) t) : E')⟩
  have hG : ∀ t ∈ Ioo (0 : ℝ) 1, gN.exp (G t) = φ (γ 1) := fun t ht ↦ by
    rw [← (h3.exp_sub_smul hgN ordConnected_Ioc (uniqueDiffOn_Ioc 0 1) ⟨ht.1, ht.2.le⟩ ⟨one_pos, le_rfl⟩).2]
    refine congrArg gN.exp (tangentBundle_mk_eq (E := E') rfl (congrArg (fun a : E' ↦ (1 - t) • a) ?_))
    have h4 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') φ (γ t) := ((hφ _ (hγs (Ioo_subset_Icc_self ht))).contMDiffAt
      (hs.mem_nhds (hγs (Ioo_subset_Icc_self ht)))).mdifferentiableAt one_ne_zero
    have h5 := (hγ.mono hsub).velocityOn_comp_of_mdifferentiableAt (uniqueDiffOn_Ioc 0 1)
      (Ioo_subset_Ioc_self ht) h4
    have h6 := hγ.velocityOn_mono uniqueDiffOn_Icc_zero_one hsub (Ioo_subset_Ioc_self ht)
      (uniqueDiffOn_Ioc 0 1 t (Ioo_subset_Ioc_self ht))
    rw [h5, h6]
  have hG0 : G 0 = ⟨f (γ 0), velocityOn (fun t ↦ f (γ t)) (Icc 0 1) 0⟩ := by
    refine Eq.trans ?_ ((h (velocityOn γ (Icc 0 1) 0)).symm.trans (tangentBundle_mk_eq (E := E') rfl h2.symm))
    exact tangentBundle_mk_eq (E := E') rfl (by rw [sub_zero, one_smul])
  -- `G` is continuous at `0`
  have hGc : ContinuousWithinAt G (Icc 0 1) 0 := by
    have h4 := continuousOn_velocityOn_of_contMDiffOn uniqueDiffOn_Icc_zero_one
      ((hγ.contMDiffOn hgM1 uniqueDiffOn_Icc_zero_one).of_le (by norm_num))
    have h5 := (hφ.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn).comp h4 fun t ht ↦ hγs ht
    have h6 := continuous_smul_tangentBundle.comp_continuousOn (h5.prodMk
      (by fun_prop : ContinuousOn (fun t : ℝ ↦ 1 - t) (Icc 0 1)))
    refine (h6 0 h01).congr (fun t ht ↦ ?_) ?_
    · change G t = ⟨φ (γ t), (1 - t) • (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') φ s (γ t) _ : E')⟩
      rw [mfderivWithin_of_isOpen hs (hγs ht)]
    · change G 0 = ⟨φ (γ 0), (1 - (0 : ℝ)) • (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E') φ s (γ 0) _ : E')⟩
      rw [mfderivWithin_of_isOpen hs (hγs h01)]
  have hexp : ContinuousAt gN.exp (G 0) := by
    rw [hG0]
    exact (contMDiffOn_exp (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num)
      hgN).continuousOn.continuousAt ((isOpen_expDomain hgN).mem_nhds h1.1)
  have hlim : Tendsto (fun t ↦ gN.exp (G t)) (𝓝[>] 0) (𝓝 (f (γ 1))) := by
    have h4 := hexp.tendsto.comp hGc
    rw [hG0, h1.2] at h4
    refine h4.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using Ioo_subset_Icc_self ht
  have hlim' : Tendsto (fun t ↦ gN.exp (G t)) (𝓝[>] 0) (𝓝 (φ (γ 1))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht using (hG t ht).symm
  rw [tendsto_nhds_unique hlim hlim']
  exact hφψ ⟨hγs h11, hγU ⟨one_pos, le_rfl⟩⟩

end Foot

end Metric

/-! ### The foot on the slice -/

namespace TimeOrientation

variable {g : Metric E M} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]
  {m : ℕ∞ω} {S : Set M} {U W V : Opens M} {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} {p q r₀ : M} {c : ℝ}

/-- **The foot on the slice.** For `x ∈ U` near the point `r₀` of the slice there is a geodesic `γ` over `[0, 1]`, in a given
neighbourhood `G` of `r₀`, from a point `γ 0` of the slice to `γ 1 = x`, with `γ(]0, 1]) ⊆ U`. -/
theorem IsSlice.eventually_exists_foot (hm : m ≠ 0) (hg : g.IsCkMetric 2) (h : τ.IsSlice m S U W V w p q r₀ c)
    (hU : τ.causality.CausallyConvexIn (U : Set M) ⊤) {G : Set M} (hG : G ∈ 𝓝 r₀) :
    ∀ᶠ x in 𝓝 r₀, x ∈ U → ∃ γ : ℝ → M, g.IsGeodesicOn γ (Icc 0 1) ∧ MapsTo γ (Icc 0 1) G ∧ γ 1 = x ∧
      γ 0 ∈ W ∧ γ 0 ∈ τ.causality.Iplus ⊤ S ∧ τ.pastTimeSep V w q (γ 0) = c ∧ MapsTo γ (Ioc 0 1) U := by
  have hWV : W ≤ V := subset_closure.trans h.closure_subset
  have hqV : q ∈ V := hWV h.mem'
  have hr₀V : r₀ ∈ V := hWV h.point_mem
  have hV := h.convex
  obtain ⟨Φ, -, -, hΦe, hΦd, hVΦ, hΦw, -⟩ := hV.exists_normal q hqV
  -- the set where everything stays
  set G' : Set M := G ∩ (W ∩ τ.causality.Iplus ⊤ S) with hG'
  have hG'n : G' ∈ 𝓝 r₀ := inter_mem hG (inter_mem (W.isOpen.mem_nhds h.point_mem)
    (Causal.Causality.isOpen_Iplus.mem_nhds h.point_mem_Iplus))
  let u : M → E := fun x ↦ w q x
  have hu : ContinuousAt u r₀ := ((hV.contMDiffOn_right hqV).continuousOn r₀ hr₀V).continuousAt
    (V.isOpen.mem_nhds hr₀V)
  have hu₀ : u r₀ ∈ Φ.source := by
    have := Φ.map_target (hVΦ hr₀V); rwa [hΦw r₀ hr₀V] at this
  have hΦu : ∀ x ∈ V, Φ (u x) = x := fun x hx ↦ by
    change Φ (w q x) = x
    rw [← hΦw x hx, Φ.right_inv (hVΦ hx)]
  have hH : ∀ᶠ z : ℝ × M in 𝓝 (1, r₀), z.1 • u z.2 ∈ Φ.source ∧ Φ (z.1 • u z.2) ∈ G' := by
    have h1 : ContinuousAt (fun z : ℝ × M ↦ z.1 • u z.2) (1, r₀) :=
      continuousAt_fst.smul (ContinuousAt.comp (f := Prod.snd) (g := u) hu continuousAt_snd)
    have h2 : Φ.source ∩ Φ ⁻¹' G' ∈ 𝓝 ((1 : ℝ) • u r₀) := by
      rw [one_smul]
      refine inter_mem (Φ.open_source.mem_nhds hu₀) ((Φ.continuousAt hu₀).preimage_mem_nhds ?_)
      rwa [hΦu r₀ hr₀V]
    exact h1 h2
  rw [nhds_prod_eq] at hH
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hH
  obtain ⟨ε, hε, hεa⟩ := _root_.Metric.eventually_nhds_iff_ball.1 ha
  -- the ratio `c / τ_q(x)`
  have hτ : ContinuousAt (τ.pastTimeSep V w q) r₀ :=
    (hV.continuousOn_pastTimeSep hm hg hqV r₀ hr₀V).continuousAt (V.isOpen.mem_nhds hr₀V)
  have hratio : ∀ᶠ x in 𝓝 r₀, c / τ.pastTimeSep V w q x ∈ _root_.Metric.ball (1 : ℝ) ε := by
    have h1 : ContinuousAt (fun x ↦ c / τ.pastTimeSep V w q x) r₀ :=
      continuousAt_const.div hτ (by rw [h.point_eq]; exact h.pos.ne')
    refine h1.preimage_mem_nhds ?_
    rw [h.point_eq, div_self h.pos.ne']; exact _root_.Metric.ball_mem_nhds _ hε
  have hltq : τ.causality.lt V r₀ q :=
    TimeOrientation.lt_of_pastTimeSep_pos (h.pos.trans_eq h.point_eq.symm)
  filter_upwards [hb, hratio, (τ.isOpen_setOf_lt V q).mem_nhds hltq, V.isOpen.mem_nhds hr₀V] with x hx hsx hxq hxV hxU
  have hτx : 0 < τ.pastTimeSep V w q x := (hV.pastTimeSep_pos_iff hm hg).2 hxq
  set s := c / τ.pastTimeSep V w q x with hs
  have hs0 : 0 < s := div_pos h.pos hτx
  have hsc : s * τ.pastTimeSep V w q x = c := div_mul_cancel₀ _ hτx.ne'
  have h1ε : (1 : ℝ) ∈ _root_.Metric.ball (1 : ℝ) ε := _root_.Metric.mem_ball_self hε
  -- the points `Φ (σ u)`, `σ` between `s` and `1`
  have hpt : ∀ σ ∈ _root_.Metric.ball (1 : ℝ) ε, σ • u x ∈ Φ.source ∧ Φ (σ • u x) ∈ G' :=
    fun σ hσ ↦ hab (hεa σ hσ) hx
  have hsep : ∀ σ ∈ _root_.Metric.ball (1 : ℝ) ε, 0 < σ →
      (w q (Φ (σ • u x)) : E) = σ • u x ∧ τ.causality.lt V (Φ (σ • u x)) q ∧
        τ.pastTimeSep V w q (Φ (σ • u x)) = σ * τ.pastTimeSep V w q x := by
    intro σ hσ hσ0
    obtain ⟨h1, h2⟩ := hpt σ hσ
    have hzV : Φ (σ • u x) ∈ V := hWV h2.2.1
    have h3 : (w q (Φ (σ • u x)) : E) = σ • u x := by rw [← hΦw _ hzV, Φ.left_inv h1]
    have h4 : τ.causality.lt V (Φ (σ • u x)) q := by
      rw [hV.lt_iff_past hm hg hqV hzV]
      have h5 := ((hV.lt_iff_past hm hg hqV hxV).1 hxq).smul hσ0
      have h6 : (-(w q (Φ (σ • u x)) : E)) = σ • (-(u x)) := by
        rw [h3]; exact (smul_neg σ (u x)).symm
      exact (iff_of_eq (congrArg (fun a : E ↦ τ.IsFutureTimelike (x := q) a) h6)).2 h5
    refine ⟨h3, h4, ?_⟩
    rw [TimeOrientation.pastTimeSep_of_lt h4, TimeOrientation.pastTimeSep_of_lt hxq]
    have h5 : g.val q (w q (Φ (σ • u x))) (w q (Φ (σ • u x))) = σ ^ 2 * g.val q (w q x) (w q x) := by
      change g.form q (w q (Φ (σ • u x)) : E) (w q (Φ (σ • u x)) : E) = _
      rw [h3]
      change g.form q (σ • u x) (σ • u x) = σ ^ 2 * g.form q (u x) (u x)
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h5, ← mul_neg, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ0.le]
  -- the geodesic
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, (1 - s) * t + s ∈ _root_.Metric.ball (1 : ℝ) ε ∧ 0 < (1 - s) * t + s := by
    intro t ht
    constructor
    · rw [_root_.Metric.mem_ball, Real.dist_eq] at hsx ⊢
      have h1 : (1 - s) * t + s - 1 = (1 - t) * (s - 1) := by ring
      rw [h1, abs_mul, abs_of_nonneg (by linarith [ht.2])]
      have h2 := abs_nonneg (s - 1)
      nlinarith [ht.1, ht.2]
    · rcases le_total s 1 with h1 | h1
      · nlinarith [ht.1, ht.2]
      · nlinarith [ht.1, ht.2]
  let γ : ℝ → M := fun t ↦ g.exp ⟨q, ((1 - s) * t + s) • w q x⟩
  have hγΦ : ∀ t ∈ Icc (0 : ℝ) 1, γ t = Φ (((1 - s) * t + s) • u x) := fun t ht ↦ hΦe (hpt _ (hσ t ht).1).1
  have hγ : g.IsGeodesicOn γ (Icc 0 1) :=
    ((Metric.isGeodesicOn_geodesicTimes hg (x := q) (v := w q x)).2.1.comp_affine (1 - s) s).mono
      fun t ht ↦ hΦd _ (hpt _ (hσ t ht).1).1
  have hγ1 : γ 1 = x := by
    rw [hγΦ 1 (by simp), show (1 - s) * 1 + s = 1 by ring, one_smul, hΦu x hxV]
  have hγ0 : γ 0 = Φ (s • u x) := by rw [hγΦ 0 (by simp), show (1 - s) * 0 + s = s by ring]
  obtain ⟨hy1, hy2, hy3⟩ := hsep s hsx hs0
  have hyG := (hpt s hsx).2
  rw [hsc] at hy3
  refine ⟨γ, hγ, fun t ht ↦ ?_, hγ1, ?_, ?_, ?_, fun t ht ↦ ?_⟩
  · rw [hγΦ t ht]; exact (hpt _ (hσ t ht).1).2.1
  · rw [hγ0]; exact hyG.2.1
  · rw [hγ0]; exact hyG.2.2
  · rw [hγ0]; exact hy3
  · have ht' := Ioc_subset_Icc_self ht
    rw [hγΦ t ht']
    set σ := (1 - s) * t + s with hσd
    obtain ⟨hσb, hσ0⟩ := hσ t ht'
    obtain ⟨hz1, hz2, hz3⟩ := hsep σ hσb hσ0
    have hzG := (hpt σ hσb).2
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · -- farther from `q` than the slice
      refine h.mem_of_lt _ hzG.2.1 (Causal.Causality.Iplus_subset_Jplus hzG.2.2) ?_
      rw [hz3, ← hsc]
      have : s < σ := by rw [hσd]; nlinarith [ht.1]
      gcongr
    · have : σ = 1 := by rw [hσd, hs1]; ring
      rw [this, one_smul, hΦu x hxV]; exact hxU
    · -- nearer to `q`: between a point of `closure U` and `x`
      have hσs : σ < s := by rw [hσd]; nlinarith [ht.1]
      have hσ1 : 1 ≤ σ := by rw [hσd]; nlinarith [ht.2]
      set y := Φ (s • u x) with hy
      have hyV : y ∈ V := hWV hyG.2.1
      have hycl : y ∈ closure (U : Set M) :=
        h.mem_closure y hyG.2.1 (Causal.Causality.Iplus_subset_Jplus hyG.2.2) hy3
      have hqy : τ.reverse.causality.lt V q y := TimeOrientation.reverse_lt_iff.2 hy2
      -- the points of the geodesic from `q` to `y`
      have hpy : ∀ σ ∈ _root_.Metric.ball (1 : ℝ) ε, g.exp ⟨q, (σ / s) • w q y⟩ = Φ (σ • u x) := fun σ hσb ↦ by
        have h1 : ((σ / s) • w q y : E) = σ • u x := by
          rw [hy1]
          exact (smul_smul (σ / s) s (u x)).trans (by rw [div_mul_cancel₀ _ hs0.ne'])
        exact (congrArg (fun a : E ↦ g.exp ⟨q, a⟩) h1).trans (hΦe (hpt σ hσb).1)
      have h2 : τ.causality.lt V y (Φ (σ • u x)) := by
        have h3 := hV.lt_exp_smul hm hg hqy (s := σ / s) (t := 1) (by positivity)
          ((div_lt_one hs0).2 hσs) le_rfl
        rw [hpy σ hσb, one_smul, (hV.exp_eq q hqV y hyV).2] at h3
        exact TimeOrientation.reverse_lt_iff.1 h3
      have h3 : τ.causality.le ⊤ (Φ (σ • u x)) x := by
        rcases hσ1.eq_or_lt with h4 | h4
        · rw [← h4, one_smul, hΦu x hxV]; exact τ.causality.le_refl trivial
        · have h5 := hV.lt_exp_smul hm hg hqy (s := 1 / s) (t := σ / s) (by positivity)
            (div_lt_div_of_pos_right h4 hs0) ((div_le_one hs0).2 hσs.le)
          rw [hpy σ hσb, hpy 1 h1ε, one_smul, hΦu x hxV] at h5
          exact τ.causality.le_mono le_top (τ.causality.le_of_lt (TimeOrientation.reverse_lt_iff.1 h5))
      exact Causal.Causality.mem_of_le_of_lt_of_mem_closure (C := τ.causality.dual)
        (Causal.Causality.dual_causallyConvexIn.2 hU) hxU h3 (τ.causality.lt_mono le_top h2) hycl

end TimeOrientation

end Lorentz
