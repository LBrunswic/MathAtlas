import Causal.Cone.Time.Converse
import Causal.Cone.Viability
import Causal.Geroch
import Causal.StrongCausalityCriteria

/-!
# Smooth Cauchy time functions for cone fields

Target `T-cone-smooth-cauchy-time`. No label of ETT is certified; cited: `def:cauchy_time_function` — `ETT.tex:1251`, `def:cauchy_surface` — `ETT.tex:999`,
`theo:geroch` — `ETT.tex:1256`.
Compare Bernard–Suhr, arXiv 1512.08410:

> Theorem 3. The closed cone field C is hyperbolic if and only if it admits a (smooth) Lyapounov function which is steep with respect to a
> complete Riemannian metric. Then, the relations J_C and F_C are identical.
> As a consequence, each globally hyperbolic cone field has a Cauchy temporal function.

and, before it, « All their level sets are Cauchy hypersurfaces in the sense that every inextendible causal curve intersects them exactly once ».

`P` is a cone pair whose closed cones are nowhere empty; its open cones are free, they may be empty. `T` is steep for a proper function `ρ`
(`IsSteep`): `dT(v) > 0` and `|dρ(v)| ≤ dT(v)` on the closed cones.

* `IsSteep.isTimeFunction`: `T` is a time function of `P.causality`: continuous, open, non-decreasing along `≤_U`, increasing along `≪_U`.
* **`IsSteep.isCauchyTimeFunction`**: `T` tends to `±∞` along every inextensible causal curve.
* **`IsSteep.isCauchySurface_level`**: every level `T⁻¹(s)` is a Cauchy surface.
* `IsSteep.mfderiv_ne_zero`: `T` has no critical point.
* **`exists_smooth_cauchyTimeFunction`**: all this for some `T` of the class of the manifold, when an open enlargement of the closed cones has a
  hyperbolic hull; **`exists_smooth_cauchyTimeFunction_of_stable`**: for a hyperbolic field, under the stability of hyperbolicity.

## Hypothesis checklist

| Bernard–Suhr, Theorem 3 | here |
|---|---|
| `C` hyperbolic | ⚠ strengthened: an open enlargement with a hyperbolic hull, or `hstab` (Corollary 1.7, `T-cone-hyperbolic-stable`) |
| « globally hyperbolic »: hyperbolic and `C` nowhere empty (GH0) | ✓ the closed cones nowhere empty. Needed: at a point where they are empty, a causal curve may stop, and the constant curve there may be inextensible |
| steep with respect to a complete Riemannian metric | ⚠ another form, the same by hand (SCOPE of `Steep`): steep for a proper `ρ`, any one of class `C¹` |
| smooth | ⚠ weakened: class `C^n`, `1 ≤ n ≤ ∞` |

## SCOPE (disclosed)

* **Inextensible** is the notion of the library (`Causality.Inextensible`): the curves are continuous, and near each parameter in the order `≤_N` of
  the small open sets `N`; no strict extension adds a point. Every locally Lipschitz curve with velocity in the cones is such a curve
  (`IsLipCurve.curveOn`), so the result covers those which are inextensible in this sense. Bernard–Suhr say « complete »: of infinite length for the
  metric. By hand, for cones nowhere empty and a function `T` steep for a proper `ρ`, the two agree: an inextensible curve leaves every compact set, so its length is infinite at both
  ends; along a complete one `T` goes from `-∞` to `+∞`, and nothing can be added.
* **The levels** are the levels of a function of class `C^n` without critical point, transverse to every closed cone (`dT > 0`). That they are embedded
  submanifolds is the implicit function theorem, not stated.
* The hypotheses « strongly causal », « `≤` closed », « `J^±(p) ≠ {p}` » of the library's lemmas are proved, not assumed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {C : ClosedConeField E M} {P : ConePair E M}
  {ρ T : M → ℝ}

namespace IsSteep

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem _root_.Causal.dAt_sub_const (T : M → ℝ) (s : ℝ) (p : TangentBundle 𝓘(ℝ, E) M) : dAt (fun z ↦ T z - s) p = dAt T p := by
  by_cases hT : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T p.1
  · have h1 := dAt_comp (E := E) (φ := fun t ↦ t - s) (x := p.1) (v := p.2) (by fun_prop) hT
    have h2 : deriv (fun t : ℝ ↦ t - s) (T p.1) = 1 := by simp
    rw [h2, one_mul] at h1
    exact h1
  · have hT' : ¬ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ T z - s) p.1 := fun h ↦ hT (by
      have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun z ↦ (T z - s) + s) p.1 := h.add mdifferentiableAt_const
      simpa using h1)
    unfold dAt
    rw [mfderiv_zero_of_not_mdifferentiableAt hT, mfderiv_zero_of_not_mdifferentiableAt hT']
    rfl

/-- A constant may be subtracted. -/
theorem sub_const (h : IsSteep C ρ T) (s : ℝ) : IsSteep C ρ fun z ↦ T z - s :=
  ⟨fun x v hv ↦ by rw [dAt_sub_const]; exact h.incAt x v hv, fun x v hv ↦ by rw [dAt_sub_const]; exact h.abs_dAt_le x v hv⟩

/-- **No critical point**, where the cone is not empty. -/
theorem mfderiv_ne_zero (h : IsSteep C ρ T) {x : M} (hx : (coneAt C.carrier x).Nonempty) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0 := fun h0 ↦ by
  obtain ⟨v, hv⟩ := hx
  have h1 := h.incAt x v hv
  have h2 : dAt T (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) M) = 0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) h0
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- `T` is an open map when the cones are nowhere empty: it increases along the segments of the charts. -/
theorem isOpenMap (h : IsSteep C ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hne : ∀ x, (coneAt C.carrier x).Nonempty) :
    IsOpenMap T := by
  refine IsOpenMap.of_nhds_le fun x ↦ ?_
  set e := chartAt E x with he
  have hxs : x ∈ e.source := mem_chart_source E x
  have hq : e x ∈ e.target := e.map_source hxs
  obtain ⟨v, hv⟩ := hne x
  obtain ⟨w, hw⟩ := exists_chartVec_eq_of_mem hxs v
  have h1 : ContDiffAt ℝ 1 (T ∘ e.symm) (e x) :=
    contMDiffAt_iff_contDiffAt.1 ((hT _).comp _ (contMDiffAt_chart_symm (M := M) hq))
  have h2 : HasStrictDerivAt (fun t : ℝ ↦ e x + t • w) w 0 := by
    simpa using ((hasStrictDerivAt_id (0 : ℝ)).smul_const w).const_add (e x)
  have h3 : HasStrictDerivAt (fun t : ℝ ↦ (T ∘ e.symm) (e x + t • w)) (fderiv ℝ (T ∘ e.symm) (e x) w) 0 := by
    have k1 : HasStrictFDerivAt (T ∘ e.symm) (fderiv ℝ (T ∘ e.symm) (e x)) (e x + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]
      exact h1.hasStrictFDerivAt one_ne_zero
    exact k1.comp_hasStrictDerivAt (0 : ℝ) h2
  have h4 : 0 < fderiv ℝ (T ∘ e.symm) (e x) w := by
    rw [← dAt_chartVec hq ((hT _).mdifferentiableAt one_ne_zero), hw]
    exact h.incAt x v hv
  have h5 := h3.map_nhds_eq h4.ne'
  simp only [Function.comp_apply, zero_smul, add_zero] at h5
  rw [e.left_inv hxs] at h5
  have hc : Tendsto (fun t : ℝ ↦ e.symm (e x + t • w)) (𝓝 0) (𝓝 x) := by
    have h6 : ContinuousAt (fun t : ℝ ↦ e.symm (e x + t • w)) 0 := by
      refine ContinuousAt.comp (g := e.symm) ?_ (by fun_prop)
      rw [zero_smul, add_zero]
      exact e.continuousAt_symm hq
    have h7 := h6.tendsto
    rwa [zero_smul, add_zero, e.left_inv hxs] at h7
  rw [← h5]
  exact fun S hS ↦ hc hS

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **A steep function is a time function** (`defi:fonction_temps`) of the causality of the pair. -/
theorem isTimeFunction (h : IsSteep P.causal ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T)
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) : P.causality.IsTimeFunction T := by
  have hanti : ∀ x y, P.causality.le ⊤ x y → P.causality.le ⊤ y x → x = y := fun x y hxy hyx ↦ by
    by_contra hn
    exact lt_asymm (h.lt_of_coneLe hT hxy hn) (h.lt_of_coneLe hT hyx (Ne.symm hn))
  have hle : ∀ (U : Opens ℝ) (V : Opens M), (V : Set M) = T ⁻¹' U → ∀ x y, P.causality.le V x y →
      T x ≤ T y ∧ Icc (T x) (T y) ⊆ (U : Set ℝ) := fun U V hV x y hxy ↦ by
    refine ⟨le_of_coneLe hT (fun z _ ↦ (h.incAt z).nondecAt) hxy, ?_⟩
    obtain ⟨c, hc, rfl, rfl⟩ := P.exists_curveOn_le V x y hxy
    exact Causality.Icc_subset_of_curveOn P.causality.isRelFamily_le hT.continuous hc fun z hz ↦ hV.subset hz
  refine ⟨hT.continuous, h.isOpenMap hT hne, fun U V hV x y hxy ↦ hle U V hV x y hxy, fun U V hV x y hxy ↦ ?_⟩
  have hxy' : P.causality.lt ⊤ x y := P.causality.lt_mono le_top hxy
  refine ⟨h.lt_of_coneLe hT (P.causality.le_of_lt hxy) fun hxe ↦ ?_, (hle U V hV x y (P.causality.le_of_lt hxy)).2⟩
  subst hxe
  have hnx : (coneAt P.timelike.carrier x).Nonempty := by
    by_contra h0
    exact ConePair.not_lt_of_coneAt_eq_empty_left (not_nonempty_iff_eq_empty.1 h0) hxy'
  exact ConePair.not_lt_self hnx (h.isRegular x) (hanti x) hxy'

variable [SigmaCompactSpace M]

/-- What the causality of the pair has when there is a steep function for a proper one. -/
private theorem facts (h : IsSteep P.causal ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) :
    P.causality.IsCausal ∧ P.causality.StronglyCausal ∧ (∀ x, IsClosed (P.causality.Jplus ⊤ {x})) ∧
      (∀ x, IsClosed (P.causality.Jminus ⊤ {x})) ∧ (∀ x, P.causality.Jminus ⊤ {x} ≠ {x}) ∧
        ∀ x, P.causality.Jplus ⊤ {x} ≠ {x} := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hcaus : P.causality.IsCausal := (h.isHyperbolic hT hρ hprop).isCausal
  have hcl : IsClosed {z : M × M | P.causality.le ⊤ z.1 z.2} := h.isClosed_le hT hρ hprop
  refine ⟨hcaus, Causality.stronglyCausal_of_isClosed_le P.causality_causallyArcConnected hcaus hcl,
    fun x ↦ P.causality.isClosed_Jplus_of_isCompact hcl isCompact_singleton,
    fun x ↦ P.causality.isClosed_Jminus_of_isCompact hcl isCompact_singleton, fun x he ↦ ?_, fun x he ↦ ?_⟩
  · obtain ⟨y, h1, h2⟩ := P.causal.exists_ne_coneLe_left h.isRegular hne x
    exact h2 (he.subset (Precausality.mem_Jminus_singleton.2 h1))
  · obtain ⟨y, h1, h2⟩ := P.causal.exists_ne_coneLe h.isRegular hne x
    exact h2 (he.subset (Precausality.mem_Jplus_singleton.2 h1))

/-- **A steep function for a proper function is a Cauchy time function.** -/
theorem isCauchyTimeFunction (h : IsSteep P.causal ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) :
    P.causality.IsCauchyTimeFunction T := by
  obtain ⟨hcaus, hSC, hcp, hcm, hJm, hJp⟩ := h.facts hT hρ hprop hne
  refine ⟨h.isTimeFunction hT hne, fun c hc ↦ ?_⟩
  have hout : ∀ r : ℝ, (∃ t₁, ∀ t ≥ t₁, r < |ρ (c t)|) ∧ ∃ t₁, ∀ t ≤ t₁, r < |ρ (c t)| := fun r ↦ by
    have hK : IsCompact (ρ ⁻¹' Icc (-r) r) := hprop.isCompact_preimage isCompact_Icc
    obtain ⟨⟨t₁, -, h1⟩, t₂, -, h2⟩ := hc.forall_notMem_of_isCompact P.causality_causallyArcConnected hcaus hSC hcp hcm hJm hJp hK
    exact ⟨⟨t₁, fun t ht ↦ not_le.1 fun h3 ↦ h1 t trivial ht (abs_le.1 h3)⟩,
      ⟨t₂, fun t ht ↦ not_le.1 fun h3 ↦ h2 t trivial ht (abs_le.1 h3)⟩⟩
  constructor
  · refine tendsto_atBot.2 fun b ↦ ?_
    obtain ⟨-, t₁, h1⟩ := hout (|ρ (c 0)| + (T (c 0) - b))
    filter_upwards [eventually_le_atBot (min t₁ 0)] with t ht
    have h2 := h1 t (ht.trans (min_le_left _ _))
    have h3 := h.abs_sub_le hT hρ (hc.1.le_of_le (s := t) (s' := 0) trivial trivial (ht.trans (min_le_right _ _)))
    have h4 := abs_sub_abs_le_abs_sub (ρ (c t)) (ρ (c 0))
    rw [abs_sub_comm] at h4
    change T (c t) ≤ b
    linarith
  · refine tendsto_atTop.2 fun b ↦ ?_
    obtain ⟨⟨t₁, h1⟩, -⟩ := hout (|ρ (c 0)| + (b - T (c 0)))
    filter_upwards [eventually_ge_atTop (max t₁ 0)] with t ht
    have h2 := h1 t ((le_max_left _ _).trans ht)
    have h3 := h.abs_sub_le hT hρ (hc.1.le_of_le (s := 0) (s' := t) trivial trivial ((le_max_right _ _).trans ht))
    have h4 := abs_sub_abs_le_abs_sub (ρ (c t)) (ρ (c 0))
    change b ≤ T (c t)
    linarith

/-- **Every level of a steep function for a proper function is a Cauchy surface.** -/
theorem isCauchySurface_level (h : IsSteep P.causal ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) (s : ℝ) :
    P.causality.IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨-, hSC, -, -, hJm, hJp⟩ := h.facts hT hρ hprop hne
  have h' := h.sub_const s
  have hT' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ T z - s := hT.sub contMDiff_const
  have h1 := (h'.isCauchyTimeFunction hT' hρ hprop hne).isCauchySurface P.causality_causallyArcConnected hSC hJm hJp
    fun x y hxy hn ↦ h'.lt_of_coneLe hT' hxy hn
  have h2 : (fun z ↦ T z - s) ⁻¹' {0} = T ⁻¹' {s} := by
    ext z; simp [sub_eq_zero]
  rwa [h2] at h1

end IsSteep

variable [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M]

/-- **A smooth Cauchy time function.** The closed cones of `P` are nowhere empty and inside an open cone field `Ω` whose closed hull is hyperbolic. For
every proper `ρ` of class `C¹` there is `T`, of the class of the manifold up to `C^∞`, with `dT(v) > 0` and `dT(v) ≥ |dρ(v)|` on the closed cones, strictly
increasing along `≤`, without critical point; it is a Cauchy time function, and each of its levels is a Cauchy surface. -/
theorem exists_smooth_cauchyTimeFunction (hn1 : 1 ≤ n) (hn : n ≤ ∞) (P : ConePair E M)
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) {Ω : OpenConeField E M} (hPΩ : P.causal.carrier ⊆ Ω.carrier)
    (hΩ : (ClosedConeField.hull Ω.carrier).IsHyperbolic) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ) (hprop : IsProperMap ρ) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep P.causal ρ T ∧
      (∀ x y, P.causality.le ⊤ x y → x ≠ y → T x < T y) ∧ (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) ∧
        P.causality.IsCauchyTimeFunction T ∧ ∀ s, P.causality.IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨T, hT, h⟩ := exists_isSteep (n := n) hn1 hn hPΩ hΩ hρ
  have hT1 := hT.of_le hn1
  exact ⟨T, hT, h, fun x y hxy hxy' ↦ h.lt_of_coneLe hT1 hxy hxy', fun x ↦ h.mfderiv_ne_zero (hne x),
    h.isCauchyTimeFunction hT1 hρ hprop hne, h.isCauchySurface_level hT1 hρ hprop hne⟩

/-- **The same for hyperbolic closed cones**, given the stability of hyperbolicity (Bernard–Suhr, Corollary 1.7). -/
theorem exists_smooth_cauchyTimeFunction_of_stable (hn1 : 1 ≤ n) (hn : n ≤ ∞) (P : ConePair E M)
    (hstab : P.causal.IsHyperbolic → ∃ Ω : OpenConeField E M, P.causal.carrier ⊆ Ω.carrier ∧
      (ClosedConeField.hull Ω.carrier).IsHyperbolic)
    (hne : ∀ x, (coneAt P.causal.carrier x).Nonempty) (hP : P.causal.IsHyperbolic) :
    ∃ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ (∀ x, IncAt P.causal T x) ∧
      (∀ x y, P.causality.le ⊤ x y → x ≠ y → T x < T y) ∧ (∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T x ≠ 0) ∧
        P.causality.IsCauchyTimeFunction T ∧ ∀ s, P.causality.IsCauchySurface (T ⁻¹' {s}) := by
  obtain ⟨Ω, hPΩ, hΩ⟩ := hstab hP
  obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap E M (n := 1) le_rfl (by exact_mod_cast le_top)
  obtain ⟨T, h1, h2, h3⟩ := exists_smooth_cauchyTimeFunction (n := n) hn1 hn P hne hPΩ hΩ hρ hprop
  exact ⟨T, h1, h2.incAt, h3⟩

end Causal
