import GX.Lorentz.AdSStaticDomains
import GX.Lorentz.SphericalCone
import GX.BTZ.AbsMax

/-!
# BBS § 6.5, toward (K): a static domain `{-g(x) < t < f(x)}` over a geodesic space with compact superlevel sets is causally convex, globally hyperbolic, Tarentin and push-up, with no `ProperSpace`

Target `T-bbs-ads-static-domain-causal` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N38 § 1). No ledger label of its own: **nothing is marked**. It
serves (K), `GX.SingularChartStructure.NoCorrCausal` (`GX/Lorentz/NoCorresponding.lean`): the
clauses « globally hyperbolic, Tarentin, push-up » for the static domain of `ũAdS₃`, which
lean-causal's `Causal.staticCausality.globallyHyperbolic` does not give because it asks
`ProperSpace X` and `AdSHemi 2` is not proper. Lives under `GX/Lorentz/` (DEC-33).

> (N38 § 1) The static domain does not need it. It is causally convex in `ℝ × X`, and its
> diamonds lie in `[t(p), t(q)] × ({f ≥ c} ∪ {g ≥ c})` for some `c > 0`. Those superlevel sets
> are compact for `AdSHemi 2` and for `H_α`. Tarentin and push-up are local, and hold on every
> open subset of a static spacetime.

## Main declarations

* **Model-free.** `GX.StaticDomainCausal.restrict_toSubtype_diamond_top` (a diamond of the
  subtype `↥W` is the preimage of the diamond of `W`); `GX.StaticDomainCausal.tarentin_restrict_toSubtype`
  (the Tarentin property of `W` read as an open set, lean-causal's `TarentinOn W` unfolded, makes
  `(C.restrict W).toSubtype` Tarentin); `GX.StaticDomainCausal.pushUp_restrict_toSubtype`
  (`C.PushUpOn W` makes it push-up); `GX.StaticDomainCausal.globallyHyperbolicOn_of_causallyConvexIn`
  (a causally convex open set of a causal, causally arc-connected spacetime whose diamonds between
  its points are compact is globally hyperbolic: no global compactness asked);
  `GX.StaticDomainCausal.tarentinOn_of_isCausalIso` (the unfolded `TarentinOn` crosses a causal
  isomorphism).
* **Every open set of a static spacetime** is Tarentin as a space:
  `GX.StaticDomainCausal.staticCausality_tarentinOn`, `GX.StaticDomainCausal.staticCausality_tarentin_toSubtype`,
  `GX.StaticDomainCausal.staticCausality_pushUp_toSubtype` (every metric geodesic `X`).
* **The static domain.** For `X` a metric `Causal.GeodesicSpace`, `f, g : X → ℝ` 1-Lipschitz,
  `W = GX.staticDomain g f`: `GX.StaticDomainCausal.staticDomain_causallyConvexIn` (no further
  hypothesis); `GX.StaticDomainCausal.staticDomain_diamond_subset` (for `p, q ∈ W` there is
  `c > 0` with `J(p, q) ⊆ [t_p, t_q] × ({f ≥ c} ∪ {g ≥ c})`);
  `GX.StaticDomainCausal.isClosed_diamond_staticDomain` (`J_W(p, q) = J(p, q)`, closed); and, with `{f ≥ c}`, `{g ≥ c}`
  compact for every `c > 0`, **`GX.StaticDomainCausal.globallyHyperbolicOn_staticDomain`**
  (`(staticCausality X).GloballyHyperbolicOn W`) and **`GX.StaticDomainCausal.staticDomain_causalInputs`**
  (the subtype `((staticCausality X).restrict W).toSubtype` is globally hyperbolic, Tarentin
  and push-up).
* **Instance (i), `ũAdS₃`**: `GX.StaticDomainCausal.adsStaticDomainOf_causalInputs` (every
  1-Lipschitz `f` on `AdSHemi 2` with compact superlevel sets, through
  `GX.isCausalIso_adsStaticHomeo`), `GX.AdSHemi.isCompact_superlevel_pole`, and
  **`GX.StaticDomainCausal.adsStaticDomain_causalInputs`**: `(adsCoverCausality.restrict
  adsStaticDomain).toSubtype` is globally hyperbolic, Tarentin and push-up.
* **Instance (ii), `ℝ × H_α`**: `GX.SphHemiCone.isCompact_superlevel_timeBound` and
  **`GX.StaticDomainCausal.sphHemiCone_staticDomain_causalInputs`** (every `α > 0`), with the
  concrete `α = π` in `GX.StaticDomainCausal.sphHemiCone_pi_staticDomain_causalInputs`.

## Hypothesis checklist

| N38 § 1 / roadmap | here |
|---|---|
| `X` metric `Causal.GeodesicSpace` | ✓ carried |
| `f, g` 1-Lipschitz | ✓ carried (`LipschitzWith 1`) |
| `0 < f ↔ 0 < g` | ⚠ weakened: not assumed (convexity and the diamond bound use only the Lipschitz bounds) |
| `{f ≥ c}`, `{g ≥ c}` compact, `c > 0` | ✓ carried, only for global hyperbolicity |
| causally convex | ✓ `CausallyConvexIn W ⊤`, no compactness asked |
| diamonds closed and in `[t_p, t_q] × ({f ≥ c} ∪ {g ≥ c})` | ✓ |
| `GloballyHyperbolicOn W`, subtype GH | ✓ |
| Tarentin, push-up of the subtype | ✓ for every open `W` of `ℝ × X` (⚠ weakened: no hypothesis on `W`) |
| ũAdS₃'s `adsStaticDomain`, `H_α`'s static domain | ✓ both, and every `adsStaticDomainOf f` with compact superlevel sets |

## SCOPE (disclosed)

* **(a) The slab clause of (K)** (`J⁺(T) ∩ J⁻(x)` compact for every Cauchy surface) is not here:
  it is `GX/Lorentz/CauchySlabs.lean`; the assembly into `noSingTargets` is
  `T-bbs-ads-static-domain-member`.
* **(b) Tarentin is proved in the unfolded form** of lean-causal's `Causality.TarentinOn`
  (`Causal/ErsUniqueness.lean`), whose module is not built at lean-gx's pin; the hypothesis of
  `tarentin_restrict_toSubtype` is that definition verbatim.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Real TopologicalSpace

namespace GX

namespace StaticDomainCausal

/-! ## 1. Model-free: the subtype of an open set -/

section ModelFree

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M}

/-- The relation of `⊤` in the subtype `↥W` is the relation of `W`. -/
theorem restrict_toSubtype_le_top_iff (x y : W) :
    ((C.restrict W).toSubtype).le ⊤ x y ↔ C.le W x y := by
  show C.le (Causal.imageOpens (⊤ : Opens W)) x y ↔ _
  rw [Causal.imageOpens_top]

/-- A diamond of the subtype `↥W` is the preimage of the diamond of `W`. -/
theorem restrict_toSubtype_diamond_top (p q : W) :
    ((C.restrict W).toSubtype).diamond ⊤ p q = Subtype.val ⁻¹' C.diamond W p q := by
  ext z
  rw [mem_preimage, Causal.Causality.mem_diamond, Causal.Causality.mem_diamond,
    restrict_toSubtype_le_top_iff, restrict_toSubtype_le_top_iff]

/-- **The subtype of a Tarentin open set is Tarentin.** The hypothesis is lean-causal's
`Causality.TarentinOn W`, unfolded: every neighbourhood of every `x ∈ W` contains `p, q` with `x`
in the interior of `J_W(p, q)`. -/
theorem tarentin_restrict_toSubtype
    (h : ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ C.openDiamond W p q) :
    ((C.restrict W).toSubtype).Tarentin := by
  intro x N hN
  obtain ⟨u, hu, hsub⟩ := (mem_nhds_subtype _ x N).1 hN
  obtain ⟨p, hp, q, hq, hx⟩ :=
    h x.1 x.2 (u ∩ W) (inter_mem hu (W.isOpen.mem_nhds x.2))
  refine ⟨⟨p, hp.2⟩, hsub hp.1, ⟨q, hq.2⟩, hsub hq.1, ?_⟩
  show x ∈ interior (((C.restrict W).toSubtype).diamond ⊤ ⟨p, hp.2⟩ ⟨q, hq.2⟩)
  rw [restrict_toSubtype_diamond_top]
  exact preimage_interior_subset_interior_preimage continuous_subtype_val hx

/-- **The subtype of an open set with push-up has push-up.** -/
theorem pushUp_restrict_toSubtype (h : C.PushUpOn W) : ((C.restrict W).toSubtype).PushUp := by
  rw [Causal.Causality.pushUp_iff]
  intro V x y z
  exact h (Causal.imageOpens V) (Causal.imageOpens_le V) (x := x.1) (y := y.1) (z := z.1)

/-- **A causally convex open set whose diamonds are compact is globally hyperbolic**, in a causal,
causally arc-connected spacetime: `J_W(p, q) = J(p, q)` for `p, q ∈ W`, and is empty otherwise.
Only the diamonds between points of `W` are asked to be compact. -/
theorem globallyHyperbolicOn_of_causallyConvexIn (hc : C.IsCausal) (hC : C.CausallyArcConnected)
    (hW : C.CausallyConvexIn (W : Set M) ⊤)
    (hK : ∀ p ∈ W, ∀ q ∈ W, IsCompact (C.diamond ⊤ p q)) : C.GloballyHyperbolicOn W := by
  refine ⟨fun x y hxy hyx => hc (C.le_mono le_top hxy) (C.le_mono le_top hyx), fun p q => ?_⟩
  by_cases hp : p ∈ W
  · by_cases hq : q ∈ W
    · rw [E0AbsMax.diamond_eq_of_subset hC (hW.2 p hp q hq)]
      exact hK p hp q hq
    · rw [E0AbsMax.diamond_eq_empty_of_notMem (Or.inr hq)]; exact isCompact_empty
  · rw [E0AbsMax.diamond_eq_empty_of_notMem (Or.inl hp)]; exact isCompact_empty

/-- **The unfolded `TarentinOn` crosses a causal isomorphism.** -/
theorem tarentinOn_of_isCausalIso {N : Type*} [TopologicalSpace N] {D : Causal.Causality N}
    {e : M ≃ₜ N} (h : Causal.IsCausalIso C D e)
    (hD : ∀ y ∈ e.opensCongr W, ∀ U ∈ 𝓝 y, ∃ p ∈ U, ∃ q ∈ U,
      y ∈ D.openDiamond (e.opensCongr W) p q) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ p ∈ U, ∃ q ∈ U, x ∈ C.openDiamond W p q := by
  intro x hx U hU
  obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, hy⟩ :=
    hD (e x) ((Causal.mem_opensCongr e).2 hx) (e '' U) (e.isOpenMap.image_mem_nhds hU)
  rw [h.openDiamond_image] at hy
  exact ⟨p, hp, q, hq, e.injective.mem_set_image.1 hy⟩

end ModelFree

/-! ## 2. Every open set of a static spacetime is Tarentin and push-up -/

section Static

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **Every open set `W` of a static spacetime is Tarentin as a space** (lean-causal's
`TarentinOn W`, unfolded): the small vertical diamond about `x` whose ball lies in `W ∩ N`. -/
theorem staticCausality_tarentinOn (W : Opens (ℝ × X)) :
    ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ p ∈ N, ∃ q ∈ N, x ∈ (Causal.staticCausality X).openDiamond W p q := by
  intro x hx N hN
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hN (W.isOpen.mem_nhds hx))
  have hW : ∀ w : ℝ × X, dist w x < ε → w ∈ W := fun w hw => (hball (Metric.mem_ball.2 hw)).2
  have hv : ∀ s : ℝ, dist ((x.1 + s, x.2) : ℝ × X) x = |s| := fun s => by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
    exact max_eq_left (abs_nonneg s)
  set δ := ε / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set p : ℝ × X := (x.1 + -δ, x.2) with hp
  set q : ℝ × X := (x.1 + δ, x.2) with hq
  have hpx : dist p x = δ := by rw [hv, abs_neg, abs_of_pos hδ0]
  have hqx : dist q x = δ := by rw [hv, abs_of_pos hδ0]
  refine ⟨p, (hball (Metric.mem_ball.2 (by linarith))).1, q,
    (hball (Metric.mem_ball.2 (by linarith))).1, ?_⟩
  refine mem_interior.2 ⟨Metric.ball x (δ / 2), fun z hz => ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by linarith)⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at hz
  obtain ⟨⟨hz1, hz1'⟩, hz2⟩ := hz
  have hzx : dist z x < δ / 2 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]; exact ⟨⟨hz1, hz1'⟩, hz2⟩
  rw [Causal.Causality.mem_diamond, Causal.staticCausality.le_iff, Causal.staticCausality.le_iff]
  constructor
  · refine Causal.staticLe_of_ball (ρ := ε / 2) (fun w hw => hW w ?_) ?_ ?_ ?_
    · linarith [dist_triangle w p x]
    · simp only [p]; linarith
    · simp only [p]; rw [dist_comm]; linarith
    · simp only [p]; linarith
  · refine Causal.staticLe_of_ball (ρ := ε / 2) (fun w hw => hW w ?_) ?_ ?_ ?_
    · linarith [dist_triangle w z x]
    · simp only [q]; linarith
    · simp only [q]; linarith [dist_triangle z.2 x.2 x.2, dist_self x.2]
    · simp only [q]; linarith

/-- The subtype of every open set of a static spacetime is Tarentin. -/
theorem staticCausality_tarentin_toSubtype (W : Opens (ℝ × X)) :
    (((Causal.staticCausality X).restrict W).toSubtype).Tarentin :=
  tarentin_restrict_toSubtype (staticCausality_tarentinOn W)

/-- The subtype of every open set of a static spacetime has push-up. -/
theorem staticCausality_pushUp_toSubtype (W : Opens (ℝ × X)) :
    (((Causal.staticCausality X).restrict W).toSubtype).PushUp :=
  pushUp_restrict_toSubtype (Causal.staticCausality.pushUpOn W)

/-! ## 3. The static domain `{-g(x) < t < f(x)}` -/

omit [Causal.GeodesicSpace X] in
/-- A 1-Lipschitz real function grows by at most the distance. -/
theorem le_add_dist_of_lipschitzWith {f : X → ℝ} (hf : LipschitzWith 1 f) (a b : X) :
    f a ≤ f b + dist a b := by
  have := hf.dist_le_mul a b
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at this
  linarith [le_abs_self (f a - f b)]

variable {f g : X → ℝ}

/-- **The static domain is causally convex in `ℝ × X`**, for `f, g` 1-Lipschitz: along `J(p, q)`,
`f(x) − t ≥ f(x_q) − t_q > 0` and `g(x) + t ≥ g(x_p) + t_p > 0`. -/
theorem staticDomain_causallyConvexIn (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f) :
    (Causal.staticCausality X).CausallyConvexIn
      (staticDomain g f hg.continuous hf.continuous : Set (ℝ × X)) ⊤ := by
  refine ⟨fun z _ => by simp, fun p hp q hq z hz => ?_⟩
  rw [Causal.Causality.mem_diamond, Causal.staticCausality.le_top_iff,
    Causal.staticCausality.le_top_iff] at hz
  rw [SetLike.mem_coe, mem_staticDomain] at hp hq ⊢
  have h1 := le_add_dist_of_lipschitzWith hf q.2 z.2
  have h2 := le_add_dist_of_lipschitzWith hg p.2 z.2
  rw [dist_comm] at h1
  constructor <;> linarith [hz.1, hz.2, hp.1, hq.2]

/-- **The diamonds of the static domain lie in `[t_p, t_q] × ({f ≥ c} ∪ {g ≥ c})`** for some
`c > 0`. -/
theorem staticDomain_diamond_subset (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f)
    {p q : ℝ × X} (hp : p ∈ staticDomain g f hg.continuous hf.continuous)
    (hq : q ∈ staticDomain g f hg.continuous hf.continuous) :
    ∃ c > 0, (Causal.staticCausality X).diamond ⊤ p q ⊆
      Icc p.1 q.1 ×ˢ ({x | c ≤ f x} ∪ {x | c ≤ g x}) := by
  rw [mem_staticDomain] at hp hq
  refine ⟨min (f q.2 - q.1) (g p.2 + p.1), lt_min (by linarith [hq.2]) (by linarith [hp.1]),
    fun z hz => ?_⟩
  rw [Causal.Causality.mem_diamond, Causal.staticCausality.le_top_iff,
    Causal.staticCausality.le_top_iff] at hz
  have h1 := le_add_dist_of_lipschitzWith hf q.2 z.2
  have h2 := le_add_dist_of_lipschitzWith hg p.2 z.2
  rw [dist_comm] at h1
  have hm1 := min_le_left (f q.2 - q.1) (g p.2 + p.1)
  have hm2 := min_le_right (f q.2 - q.1) (g p.2 + p.1)
  have hd1 := dist_nonneg (x := p.2) (y := z.2)
  have hd2 := dist_nonneg (x := z.2) (y := q.2)
  refine ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
  rcases le_or_gt 0 z.1 with h0 | h0
  · left; show _ ≤ f z.2; linarith [hz.2]
  · right; show _ ≤ g z.2; linarith [hz.1]

/-- **The diamonds of the static domain are those of `ℝ × X`, hence closed**: `J_W(p, q) = J(p, q)`
for `p, q ∈ W` (causal convexity and causal arc-connectedness), empty otherwise. -/
theorem isClosed_diamond_staticDomain (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f)
    (p q : ℝ × X) :
    IsClosed ((Causal.staticCausality X).diamond (staticDomain g f hg.continuous hf.continuous) p q) := by
  by_cases hp : p ∈ staticDomain g f hg.continuous hf.continuous
  · by_cases hq : q ∈ staticDomain g f hg.continuous hf.continuous
    · rw [E0AbsMax.diamond_eq_of_subset Causal.staticCausality.causallyArcConnected
        ((staticDomain_causallyConvexIn hg hf).2 p hp q hq)]
      exact (Causal.staticCausality.isClosed_Jminus_top q).inter
        (Causal.staticCausality.isClosed_Jplus_top p)
    · rw [E0AbsMax.diamond_eq_empty_of_notMem (Or.inr hq)]; exact isClosed_empty
  · rw [E0AbsMax.diamond_eq_empty_of_notMem (Or.inl hp)]; exact isClosed_empty

/-- **The static domain is globally hyperbolic** (`GloballyHyperbolicOn`) when the superlevel sets
`{f ≥ c}`, `{g ≥ c}` are compact for every `c > 0`; no `ProperSpace X`. -/
theorem globallyHyperbolicOn_staticDomain (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f)
    (hcg : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ g x})
    (hcf : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ f x}) :
    (Causal.staticCausality X).GloballyHyperbolicOn
      (staticDomain g f hg.continuous hf.continuous) := by
  refine globallyHyperbolicOn_of_causallyConvexIn Causal.staticCausality.isCausal
    Causal.staticCausality.causallyArcConnected (staticDomain_causallyConvexIn hg hf)
    fun p hp q hq => ?_
  obtain ⟨c, hc, hsub⟩ := staticDomain_diamond_subset hg hf hp hq
  exact (isCompact_Icc.prod ((hcf c hc).union (hcg c hc))).of_isClosed_subset
    ((Causal.staticCausality.isClosed_Jminus_top q).inter
      (Causal.staticCausality.isClosed_Jplus_top p)) hsub

/-- **The causal inputs of a static domain**: the subtype
`((staticCausality X).restrict W).toSubtype`, `W = {-g(x) < t < f(x)}`, is globally hyperbolic,
Tarentin and push-up. -/
theorem staticDomain_causalInputs (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f)
    (hcg : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ g x})
    (hcf : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ f x}) :
    let D := ((Causal.staticCausality X).restrict
      (staticDomain g f hg.continuous hf.continuous)).toSubtype
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp :=
  ⟨Causal.Causality.globallyHyperbolic_toSubtype (globallyHyperbolicOn_staticDomain hg hf hcg hcf),
    staticCausality_tarentin_toSubtype _, staticCausality_pushUp_toSubtype _⟩

end Static

end StaticDomainCausal

/-! ## 4. Compact superlevel sets of the two models -/

/-- The superlevel sets of `π/2 − d(·, Y₀)` on the gnomonic hemisphere are **compact** for
`c > 0` (the proof of `AdSHemi.isComplete_superlevel_pole`, which exports completeness only). -/
theorem AdSHemi.isCompact_superlevel_pole {d : ℕ} {c : ℝ} (hc : 0 < c) :
    IsCompact {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} := by
  set r := π / 2 - c with hr
  have hS : IsClosed {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} :=
    isClosed_le continuous_const (continuous_const.sub (continuous_id.dist continuous_const))
  have hsub : {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} ⊆
      AdSHemi.of '' Metric.closedBall 0 (Real.cos r)⁻¹ := by
    intro y hy
    simp only [mem_setOf_eq] at hy
    have hδ0 := dist_nonneg (x := y) (y := AdSHemi.of 0)
    have hδr : dist y (AdSHemi.of 0) ≤ r := by linarith
    have hcos : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have hcd : Real.cos r ≤ Real.cos (dist y (AdSHemi.of 0)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [pi_pos]) hδr
    have he : Real.cos (dist y (AdSHemi.of 0)) = (adsRad y.coord)⁻¹ := by
      have := cos_adsSphDist_adsCentre (d := d) 0 (AdSCover.mk 0 y.coord)
      rw [dist_comm, AdSHemi.dist_eq]
      exact this
    rw [he] at hcd
    have hR : adsRad y.coord ≤ (Real.cos r)⁻¹ := (le_inv_comm₀ hcos (adsRad_pos _)).1 hcd
    have hn : ‖y.coord‖ ≤ adsRad y.coord := by
      have := Real.abs_le_sqrt (x := ‖y.coord‖) (y := 1 + ‖y.coord‖ ^ 2) (by linarith)
      rwa [abs_of_nonneg (norm_nonneg _)] at this
    exact ⟨y.coord, mem_closedBall_zero_iff.2 (hn.trans hR), rfl⟩
  exact ((isCompact_closedBall _ _).image AdSHemi.continuous_of).of_isClosed_subset hS hsub

/-- The superlevel sets of `π/2 − d(apex, ·)` on `H_α` are **compact** for `c > 0`. -/
theorem SphHemiCone.isCompact_superlevel_timeBound {α : ℝ} [Fact (0 < α)] {c : ℝ} (hc : 0 < c) :
    IsCompact {x : SphHemiCone α | c ≤ π / 2 - SphHemiCone.rad x} := by
  have hS : IsClosed {x : SphHemiCone α | c ≤ π / 2 - SphHemiCone.rad x} :=
    isClosed_le continuous_const SphHemiCone.lipschitzWith_timeBound.continuous
  refine (SphHemiCone.isCompact_closedBall_apex (α := α) (R := π / 2 - c)
    (by linarith)).of_isClosed_subset hS fun x hx => ?_
  rw [Metric.mem_closedBall, dist_comm]
  simp only [mem_setOf_eq] at hx
  show SphHemiCone.rad x ≤ π / 2 - c
  linarith

namespace StaticDomainCausal

/-! ## 5. Instance (i): the static domains of `ũAdS₃` -/

/-- **The causal inputs of `adsStaticDomainOf f`**, `f` 1-Lipschitz on `AdSHemi 2` with compact
superlevel sets: `(adsCoverCausality.restrict (adsStaticDomainOf f)).toSubtype` is globally
hyperbolic, Tarentin and push-up (through `isCausalIso_adsStaticHomeo`). -/
theorem adsStaticDomainOf_causalInputs {f : AdSHemi 2 → ℝ} (hf : LipschitzWith 1 f)
    (hcf : ∀ c : ℝ, 0 < c → IsCompact {x | c ≤ f x}) :
    let D := (adsCoverCausality.restrict (adsStaticDomainOf f hf.continuous)).toSubtype
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp := by
  intro D
  have hW := adsStaticHomeo_opensCongr_adsStaticDomainOf hf.continuous
  refine ⟨Causal.Causality.globallyHyperbolic_toSubtype ?_, tarentin_restrict_toSubtype ?_,
    pushUp_restrict_toSubtype ?_⟩
  · rw [isCausalIso_adsStaticHomeo.globallyHyperbolicOn_iff, hW]
    exact globallyHyperbolicOn_staticDomain hf hf hcf hcf
  · refine tarentinOn_of_isCausalIso isCausalIso_adsStaticHomeo ?_
    rw [hW]
    exact staticCausality_tarentinOn _
  · rw [isCausalIso_adsStaticHomeo.pushUpOn_iff, hW]
    exact Causal.staticCausality.pushUpOn _

/-- **Instance (i)**: `(adsCoverCausality.restrict adsStaticDomain).toSubtype` is globally
hyperbolic, Tarentin and push-up. -/
theorem adsStaticDomain_causalInputs :
    let D := (adsCoverCausality.restrict adsStaticDomain).toSubtype
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp := by
  have := adsStaticDomainOf_causalInputs AdSHemi.lipschitzWith_pole
    fun _ hc => AdSHemi.isCompact_superlevel_pole hc
  rwa [adsStaticDomainOf_pole] at this

/-! ## 6. Instance (ii): the static domain of `ℝ × H_α` -/

/-- **Instance (ii)**: the static domain `{|t| < π/2 − d(apex, x)}` of `ℝ × H_α`, every `α > 0`,
is globally hyperbolic, Tarentin and push-up as a space. -/
theorem sphHemiCone_staticDomain_causalInputs {α : ℝ} [Fact (0 < α)] :
    let D := ((Causal.staticCausality (SphHemiCone α)).restrict
      (staticDomain _ _ SphHemiCone.lipschitzWith_timeBound.continuous
        SphHemiCone.lipschitzWith_timeBound.continuous)).toSubtype
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp :=
  staticDomain_causalInputs SphHemiCone.lipschitzWith_timeBound
    SphHemiCone.lipschitzWith_timeBound (fun _ hc => SphHemiCone.isCompact_superlevel_timeBound hc)
    (fun _ hc => SphHemiCone.isCompact_superlevel_timeBound hc)

/-- The concrete `α = π`. -/
theorem sphHemiCone_pi_staticDomain_causalInputs :
    haveI : Fact (0 < π) := ⟨pi_pos⟩
    let D := ((Causal.staticCausality (SphHemiCone π)).restrict
      (staticDomain _ _ SphHemiCone.lipschitzWith_timeBound.continuous
        SphHemiCone.lipschitzWith_timeBound.continuous)).toSubtype
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp :=
  haveI : Fact (0 < π) := ⟨pi_pos⟩
  sphHemiCone_staticDomain_causalInputs

end StaticDomainCausal

end GX
