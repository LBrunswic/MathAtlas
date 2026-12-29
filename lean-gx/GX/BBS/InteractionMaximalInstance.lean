import GX.BBS.InteractionClauseCauchy

/-!
# BBS § 6.5: the spacetime with a collision has a Cauchy surface before its interaction; two extensions of one spacetime, each maximal for its own interactions, that no spacetime contains together

Target `T-bbs-s6-max-instance` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N75 § 2), towards `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2766–2779). No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> From now we assume that $M$ is globally hyperbolic, admitting a compact Cauchy surface $S$. (l.2578)

> The uniqueness of the maximal globally hyperbolic AdS extension is no longer true if we allow interactions. (l.2767–2768)

> The point is to consider the maximal extension in the future of a Cauchy surface in the future of all interactions, and the maximal extension in the past of a Cauchy surface contained in the past of all interactions. (l.2775–2777)

`M₁` is a globally hyperbolic particle structure, `p` a point of a particle of cone angle `< 2π`. In `M₂` the past of `p` is replaced by the past cone of the interaction `p₀` of `e(Σ)`, `Σ` the double of a triangle (`GX.CollisionGlue`).

## Main declarations

* **`M₂` with a Cauchy surface before `p₀`** `exists_two_extensions_before`: the conclusions of `GX.CollisionCauchy.exists_two_extensions` for every such `M₁` and `p`, and a Cauchy surface `S₁` of `M₂` with `p₀` neither on it nor before it (`HasSurfaceBefore`). `S` and `S₁` are compact if `M₁` has a compact Cauchy surface. Here the common part is `N₀ = M₁ ∖ J⁻(p)`: SCOPE (a).
* **The hypotheses of the second paragraph** (l.2773–2779) `hypotheses`: `M₂` has every hypothesis of `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`.
* **Two maximal extensions** `exists_two_maximal_no_common`: `(N₀, S)` has an extension `N ⊇ M₁` with particles only and an extension `X ⊇ M₂` with one interaction, each maximal among the extensions with no other interaction than its own (`AreTwoMaximal`); no Hausdorff singular spacetime receives `N` and `X` by isometric embeddings that agree on `N₀`.
* **Instances**, no hypothesis left: `instance_before`, `ℝ × HypPlaneCone θ`, every `θ ∈ ]0, 2π[`; `instance_before_compact`, `ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`, every point of its particles, `S` and `S₁` compact.
* **The surface** `IsWholeChart.exists_before`, `IsWholeChart.meets`, `IsWholeChart.mem_Fo`. **Tools** `extensible_of_compact_on`: no imprisonment, with a time function on an open part only; `past_end`, `extensible_low`; `le_of_cone_future`; `isCompact_slab`: a slab between two levels is compact if a Cauchy surface is.

## The proof

*Why not a level of one time.* `τ`, the time of `M₁` with `τ(p) = 0`, is not defined in the past cone of `p₀`; the static time `t` is defined in the tube only, and it is `τ` there only if `M₁` is static near `p`. So the surface is made of two pieces.
*The surface.* `σ` is the distance to the axis. The points on or after it are those of `N₀` with `τ ≥ −c`, and those of a tube `{|t| ≤ ρ, σ ≤ ρ}` with `min((2 + b)t + b, (1 + b)t + b − σ) ≥ 0`. This function increases along every causal curve of the tube, through the cone on `[v₁, v₂]` and `p₀` too (`grow`), and is `b > 0` at `p₀`. On `σ = ρ` the points with `τ ≤ 0` have `t ≤ t₀ < ρ`, by compactness, since `t ≥ σ` is after `p`; so for `b` small the cone is above `τ = 0` there, and the pieces fit. In the past cone, `τ < −c` where the function is `≤ b/2`, for `c` small; so the union is closed (`isClosed_Fc`), `limit` giving the points of the past cone seen from `N₀`.
*It is met.* `P`, the part before `p₀`, is `N₀ ∩ {τ < 0}` with the past cone of `p₀` less `p₀`; it is an open past set with particles only. A causal curve of `P` that stays before the surface goes on in the future; one that stays after it goes on in the past, in `N₀` or in a compact part of the tube away from `p₀`. So the frontier is acausal and met by every inextensible curve of `P`; near it there is a smooth Cauchy surface of `P` (`GX.CauchySmoothing.exists_isSmoothCauchySurfaceFor`), closed in `M₂`.
*In `M₂`.* Every inextensible curve of `M₂` has a point in `P` (`meets_bef`): one that has none is at `p₀`, or is in `N₀` after `τ = 0`, and goes on in the past, by `p₀` if it tends to `p` in `M₁`.

## Hypothesis checklist

| the target | here |
|---|---|
| `M₁` globally hyperbolic, particles only | ✓ `IsParticleStructure`, `IsGloballyHyperbolicFor`; ⚠ Hausdorff and second countable (DEC-338 (a)) |
| `p` a point of a particle of angle `< 2π` | ✓ `IsSingLinePointVia` over a time-like point, `coneAngle < 2π` |
| a Cauchy surface of `M₂` before `p₀` | ✓ `IsCauchySurfaceV A₂ S₁`, `p₀ ∉ reached false A₂ S₁`: not on `S₁`, and no causal curve goes from `p₀` to `S₁` |
| compact Cauchy surfaces (l.2578) | ✓ not needed; `S` and `S₁` are compact if `M₁` has a compact one |
| maximal | ⚠ `IsMaximalNoNew`: SCOPE (b) |

## SCOPE (disclosed)

* **(a) `M₂`** is not the one of `GX.CollisionCauchy.exists_two_extensions`, which keeps only the part of `M₁` after the lower slice `S₋` of a tube: here all of `M₁ ∖ J⁻(p)` is kept, and `N₀` is larger. Nothing is proved on the smaller one.
* **(b) « Maximal »** is among the extensions whose interactions are those of the spacetime and whose other singular points are on particles. A maximal extension among all the spacetimes with interactions is not built here, and it is not said that `N` or `X` is one: two that are, `GX.InteractionExists.exists_two_maximal_extensions`. The latter is the statement of record of l.2767–2768 (DEC-352).
* **(c) `S₁`** is `C^∞` off the lines by its construction; the statement says « Cauchy surface » (space-like surface of record) only. That `S₁` is before `S` is not stated.
* **(d) Not here**: particles of angle `≥ 2π`; the surgery of l.3053–3059.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `extensible_of_compact_on`, `extensible_low`, `past_end` and part of `exists_two_extensions_before` follow `GX.CollisionCauchy`; `le_of_cone_future` follows `GX.CollisionGlue.le_of_cone`; `exists_two_maximal` is from `lean-gx/campaign/T-bbs-s6-max-unique/AUDIT-1.json`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.HSTri GX.HSTri.SideTriangle GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.InextensibleCurves GX.SliceFlat
open GX.CollisionCauchy GX.InteractionExtension GX.InteractionMaximal GX.InteractionClauseCauchy

namespace GX.InteractionMaximalInstance

universe u v

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The ends of a causal curve of the common part -/

section Ends

variable {M₁ X : Type*} [TopologicalSpace M₁] [TopologicalSpace X] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {A : SingularKStructure (-1) X} {E : OpenPartialHomeomorph M₁ X} {I : Set ℝ} {c : ℝ → X}

/-- **A causal curve that is, from a time on, in the common part and below a level `m`, goes on in the future**, if the common part is a future set below a higher level `m'`
(`GX.CollisionCauchy.extensible_of_low` with the levels free). -/
theorem extensible_low [T1Space X] (hτ : IsCauchyTime A₁ C τ) (hE : A₁.IsIso A E) {m m' : ℝ} (hm : m < m') (hfut : ∀ x ∈ E.source, ∀ y, C.le ⊤ x y → τ y < m' → y ∈ E.source)
    (hcaus : (leCausality A).IsCausal) (hc : (leCausality A).CausalCurveIn ⊤ I c) {s₀ : ℝ} (hs₀ : s₀ ∈ I)
    (hlow : ∀ s ∈ I, s₀ ≤ s → c s ∈ E.target ∧ τ (E.symm (c s)) ≤ m) : (leCausality A).Extensible ⊤ I c := by
  have hsub : I ∩ Ici s₀ ⊆ I := inter_subset_left
  have hc' := causalCurveIn_symm hτ.record hE hc hsub ⟨s₀, hs₀, self_mem_Ici⟩ (hc.ordConnected.inter ordConnected_Ici) fun s hs => (hlow s hs.1 hs.2).1
  obtain ⟨γ, hγ, hγτ, hγc⟩ := hτ.exists_curve hc'
  have hle : ∀ t t' : ℝ, t ≤ t' → C.le ⊤ (γ t) (γ t') := fun t t' h => hγ.le_of_le trivial trivial h
  have hcont : Continuous γ := hγ.continuous
  have hcE : ∀ s ∈ I, s₀ ≤ s → c s = E (γ (τ (E.symm (c s)))) := fun s hs h => by
    have := hγc s ⟨hs, h⟩
    simp only [Function.comp_apply] at this
    rw [this, E.right_inv (hlow s hs h).1]
  set H : Set ℝ := (fun s => τ (E.symm (c s))) '' (I ∩ Ici s₀) with hH
  have hHne : H.Nonempty := ⟨_, mem_image_of_mem _ ⟨hs₀, self_mem_Ici⟩⟩
  have hHb : BddAbove H := ⟨m, by rintro _ ⟨s, hs, rfl⟩; exact (hlow s hs.1 hs.2).2⟩
  set k := sSup H with hk
  have hk1 : k ≤ m := csSup_le hHne (by rintro _ ⟨s, hs, rfl⟩; exact (hlow s hs.1 hs.2).2)
  have hhk : ∀ s ∈ I, s₀ ≤ s → τ (E.symm (c s)) ≤ k := fun s hs h => le_csSup hHb (mem_image_of_mem _ ⟨hs, h⟩)
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s₀ ≤ s → s ≤ s' → τ (E.symm (c s)) ≤ τ (E.symm (c s')) := fun s hs s' hs' h h' => by
    have h1 := hc'.le_of_le ⟨hs, h⟩ ⟨hs', h.trans h'⟩ h'
    by_cases e : (E.symm ∘ c) s = (E.symm ∘ c) s'
    · exact (congrArg τ e).le
    · exact (hτ.strict _ _ h1 e).le
  have hsrc : ∀ t, τ (E.symm (c s₀)) ≤ t → t < m' → γ t ∈ E.source := fun t ht ht' => by
    refine hfut (γ (τ (E.symm (c s₀)))) ?_ _ (hle _ _ ht) (by rw [hγτ]; exact ht')
    have := hγc s₀ ⟨hs₀, self_mem_Ici⟩
    simp only [Function.comp_apply] at this
    rw [this]; exact E.map_target (hlow s₀ hs₀ le_rfl).1
  have h0k := hhk s₀ hs₀ le_rfl
  have hks := hsrc k h0k (hk1.trans_lt hm)
  have hq := hsrc ((m + m') / 2) (by linarith) (by linarith)
  refine GX.CauchyTrap.extensible_of_le_future causallyArcConnected hcaus hc (p := E (γ k)) (q := E (γ ((m + m') / 2)))
    (le_image hτ.record hE hγ (by linarith) fun t ht => ⟨hsrc t (h0k.trans ht.1) (by linarith [ht.2]), trivial⟩) (fun e => ?_) fun N hN => ?_
  · have := congrArg τ (E.injOn hq hks e)
    rw [hγτ, hγτ] at this
    linarith
  · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((E.isOpen_inter_preimage N.isOpen).preimage hcont) k ⟨hks, hN⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hHne (show k - d < k by linarith)
    refine ⟨s, hs.1, fun s' hs' h => ?_⟩
    have h2 : s₀ ≤ s' := le_trans hs.2 h
    have h3 := hmono s hs.1 s' hs' hs.2 h
    rw [hcE s' hs' h2]
    refine le_image hτ.record hE hγ (hhk s' hs' h2) fun t ht => hball ?_
    have h1 : k - d < τ (E.symm (c s)) := h1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- **The past end of a causal curve of the common part, above a level `m`**: it is on a curve `γ` of `M₁` parametrised by `τ`, the infimum of `τ` is `k ≥ m`; if `γ k` is in the common
part, the curve goes on in the past. -/
theorem past_end [T1Space X] (hτ : IsCauchyTime A₁ C τ) (hE : A₁.IsIso A E) {m : ℝ}
    (hcaus : (leCausality A).IsCausal) (hc : (leCausality A).CausalCurveIn ⊤ I c)
    (hhigh : ∀ s ∈ I, c s ∈ E.target ∧ m ≤ τ (E.symm (c s))) :
    ∃ (γ : ℝ → M₁) (k : ℝ), C.CausalCurveIn ⊤ univ γ ∧ (∀ t, τ (γ t) = t) ∧ (∀ s ∈ I, E.symm (c s) = γ (τ (E.symm (c s)))) ∧ m ≤ k ∧ (∀ s ∈ I, k ≤ τ (E.symm (c s))) ∧
      (∀ ε > 0, ∃ s₁ ∈ I, ∀ s ∈ I, s ≤ s₁ → τ (E.symm (c s)) < k + ε) ∧ (γ k ∈ E.source → (leCausality A).Extensible ⊤ I c) := by
  have hc' := causalCurveIn_symm hτ.record hE hc subset_rfl hc.nonempty hc.ordConnected fun s hs => (hhigh s hs).1
  obtain ⟨γ, hγ, hγτ, hγc⟩ := hτ.exists_curve hc'
  have hcont : Continuous γ := hγ.continuous
  have hcE : ∀ s ∈ I, c s = E (γ (τ (E.symm (c s)))) := fun s hs => by
    have := hγc s hs
    simp only [Function.comp_apply] at this
    rw [this, E.right_inv (hhigh s hs).1]
  set H : Set ℝ := (fun s => τ (E.symm (c s))) '' I with hH
  have hHne : H.Nonempty := hc.nonempty.image _
  have hHb : BddBelow H := ⟨m, by rintro _ ⟨s, hs, rfl⟩; exact (hhigh s hs).2⟩
  set k := sInf H with hk
  have hk1 : m ≤ k := le_csInf hHne (by rintro _ ⟨s, hs, rfl⟩; exact (hhigh s hs).2)
  have hhk : ∀ s ∈ I, k ≤ τ (E.symm (c s)) := fun s hs => csInf_le hHb (mem_image_of_mem _ hs)
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → τ (E.symm (c s)) ≤ τ (E.symm (c s')) := fun s hs s' hs' h' => by
    have h1 := hc'.le_of_le hs hs' h'
    by_cases e : (E.symm ∘ c) s = (E.symm ∘ c) s'
    · exact (congrArg τ e).le
    · exact (hτ.strict _ _ h1 e).le
  have hinf : ∀ ε > 0, ∃ s₁ ∈ I, ∀ s ∈ I, s ≤ s₁ → τ (E.symm (c s)) < k + ε := fun ε hε => by
    obtain ⟨_, ⟨s, hs, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hHne (show k < k + ε by linarith)
    exact ⟨s, hs, fun s' hs' h => (hmono s' hs' s hs h).trans_lt h1⟩
  refine ⟨γ, k, hγ, hγτ, fun s hs => (hγc s hs).symm, hk1, hhk, hinf, fun hks => ?_⟩
  obtain ⟨d₀, hd₀, hball₀⟩ := Metric.isOpen_iff.1 (E.open_source.preimage hcont) k hks
  have hin₀ : ∀ t ∈ Icc (k - d₀ / 2) k, γ t ∈ E.source := fun t ht => hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  refine GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc (p := E (γ k)) (q := E (γ (k - d₀ / 2)))
    (le_image hτ.record hE hγ (by linarith) fun t ht => ⟨hin₀ t ht, trivial⟩) (fun e => ?_) fun N hN => ?_
  · have := congrArg τ (E.injOn (hin₀ _ ⟨le_rfl, by linarith⟩) hks e)
    rw [hγτ, hγτ] at this
    linarith
  · obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 ((E.isOpen_inter_preimage N.isOpen).preimage hcont) k ⟨hks, hN⟩
    obtain ⟨s, hs, h1⟩ := hinf d hd
    refine ⟨s, hs, fun s' hs' h => ?_⟩
    rw [hcE s' hs']
    refine le_image hτ.record hE hγ (hhk s' hs') fun t ht => hball ?_
    have h2 := h1 s' hs' h
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

end Ends

/-! ## 2. A causal curve that stays in a compact part of the tube -/

section Trap

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {I : Set ℝ} {c : ℝ → M}

/-- **No imprisonment, in an open part `O`** with a time function (`GX.CollisionCauchy.extensible_of_compact`, where the time function is on the whole space): a causal curve that
stays, from a time on, in a compact set of `O`, is extensible. -/
theorem extensible_of_compact_on [T2Space M] (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hl : GX.CauchyTrap.IsLocStatic C) {O₁ : Opens M} {f : M → ℝ}
    (hf : ContinuousOn f O₁) (hfs : ∀ x y, C.le O₁ x y → x ≠ y → f x < f y) {K : Set M} (hK : IsCompact K) (hKO : K ⊆ O₁) (hc : C.CausalCurveIn ⊤ I c) {s₁ : ℝ}
    (hs₁ : s₁ ∈ I) (hmem : ∀ s ∈ I, s₁ ≤ s → c s ∈ K) : C.Extensible ⊤ I c := by
  have hmono : ∀ s ∈ I, ∀ s' ∈ I, s₁ ≤ s → s ≤ s' → f (c s) ≤ f (c s') := fun s hs s' hs' h1 h => by
    by_cases e : c s = c s'
    · rw [e]
    · have h2 : C.CausalCurveOn O₁ c s s' := (hc.curve s hs s' hs').restrict le_rfl le_rfl le_top fun u hu =>
        hKO (hmem u (hc.ordConnected.out hs hs' hu) (h1.trans hu.1))
      exact (hfs _ _ (h2.le_of_le le_rfl h le_rfl) e).le
  haveI : Nonempty I := ⟨⟨s₁, hs₁⟩⟩
  obtain ⟨z, hzK, hz⟩ := hK.exists_mapClusterPt (f := (atTop : Filter I)) (u := fun s : I => c s)
    (le_principal_iff.2 (mem_map.2 (by filter_upwards [eventually_ge_atTop (⟨s₁, hs₁⟩ : I)] with s hs using hmem s s.2 hs)))
  rw [mapClusterPt_iff_frequently] at hz
  have hfz : ∀ s ∈ I, s₁ ≤ s → f (c s) ≤ f z := fun s hs h1s => by
    by_contra hn
    obtain ⟨s', h1, h2⟩ := ((hz _ ((hf.continuousAt (O₁.isOpen.mem_nhds (hKO hzK))).eventually (gt_mem_nhds (not_le.1 hn)))).and_eventually (eventually_ge_atTop (⟨s, hs⟩ : I))).exists
    exact absurd (hmono s hs s' s'.2 h1s h2) (not_le.2 h1)
  obtain ⟨X, _, _, _, e, hze, he⟩ := hl z
  obtain ⟨R₀, hR₀, hK₀⟩ := Metric.exists_isCompact_closedBall (e z)
  obtain ⟨R₁, hR₁, ht₁⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm O₁.isOpen) _ ⟨e.map_source hze, by rw [mem_preimage, e.left_inv hze]; exact hKO hzK⟩
  obtain ⟨R, hR, h1, h2⟩ : ∃ R, 0 < R ∧ R ≤ R₀ ∧ R < R₁ :=
    ⟨min R₀ (R₁ / 2), lt_min hR₀ (by linarith), min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hKR : IsCompact (Metric.closedBall (e z) R) := hK₀.of_isClosed_subset Metric.isClosed_closedBall (Metric.closedBall_subset_closedBall h1)
  have ht₁' : Metric.ball (e z) R₁ ⊆ e.target := fun q hq => (ht₁ hq).1
  have hsub : Metric.closedBall (e z) R ⊆ e.target := (Metric.closedBall_subset_ball h2).trans ht₁'
  have hsubO : ∀ q ∈ Metric.closedBall (e z) R, e.symm q ∈ (O₁ : Set M) := fun q hq => (ht₁ (Metric.closedBall_subset_ball h2 hq)).2
  -- the points of the sphere where `f ≤ f z` are not after `z`
  set Q : Set (ℝ × X) := Metric.closedBall (e z) R ∩ {q | R ≤ dist q (e z) ∧ f (e.symm q) ≤ f z} with hQ
  have hQc : IsCompact Q := by
    refine hKR.of_isClosed_subset ?_ inter_subset_left
    have h3 : ContinuousOn (fun q => (dist q (e z), f (e.symm q))) (Metric.closedBall (e z) R) :=
      (continuous_id.dist continuous_const).continuousOn.prodMk (hf.comp (e.continuousOn_symm.mono hsub) hsubO)
    have h4 := h3.preimage_isClosed_of_isClosed Metric.isClosed_closedBall (t := {w : ℝ × ℝ | R ≤ w.1 ∧ w.2 ≤ f z})
      ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_snd continuous_const))
    exact h4
  have hQpos : ∀ q ∈ Q, 0 < dist (e z).2 q.2 - (q.1 - (e z).1) := fun q hq => by
    by_contra hn
    have h3 : dist (e z).2 q.2 ≤ q.1 - (e z).1 := by linarith
    have h4 : q.1 - (e z).1 < R₁ := by
      have := hq.1
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at this
      linarith [le_abs_self (q.1 - (e z).1), this.1]
    have h5 := (GX.CauchyTrap.rel_of_ball he (N := O₁) (p := e z) (q := q) ht₁' (fun _ h => (ht₁ h).2) h4).1 h3
    rw [e.left_inv hze] at h5
    have hne : z ≠ e.symm q := fun h => by
      have h6 : e z = q := by rw [h, e.right_inv (hsub hq.1)]
      have h7 : R ≤ dist q (e z) := hq.2.1
      rw [h6, dist_self] at h7; linarith
    exact absurd (hfs _ _ h5 hne) (not_lt.2 hq.2.2)
  obtain ⟨m, hm, hmQ⟩ : ∃ m > 0, ∀ q ∈ Q, m ≤ dist (e z).2 q.2 - (q.1 - (e z).1) := by
    rcases Q.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun q hq => by rw [h] at hq; exact absurd hq (notMem_empty _)⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hQc.exists_isMinOn h (f := fun q => dist (e z).2 q.2 - (q.1 - (e z).1)) (by fun_prop)
      exact ⟨_, hQpos q₀ hq₀, fun q hq => hmin hq⟩
  -- a time at which the curve is very near `z`
  obtain ⟨δ, hδ, hδR, hδm⟩ : ∃ δ, 0 < δ ∧ δ < R ∧ 2 * δ < m := ⟨min (R / 2) (m / 4), lt_min (by linarith) (by linarith),
    (min_le_left _ _).trans_lt (by linarith), by linarith [min_le_right (R / 2) (m / 4)]⟩
  obtain ⟨s₂, ⟨h3, h4⟩, h12⟩ := ((hz _ ((e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    (⟨hze, Metric.mem_ball_self hδ⟩ : z ∈ e.source ∩ e ⁻¹' Metric.ball (e z) δ))).and_eventually (eventually_ge_atTop (⟨s₁, hs₁⟩ : I))).exists
  have h12 : s₁ ≤ s₂ := h12
  -- from then on it stays in the ball
  set O : Set M := e.source ∩ e ⁻¹' Metric.ball (e z) R with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage Metric.isOpen_ball
  have hcl : closure O ⊆ e.source ∩ e ⁻¹' Metric.closedBall (e z) R := by
    have h5 : IsClosed (e.symm '' Metric.closedBall (e z) R) := (hKR.image_of_continuousOn (e.continuousOn_symm.mono hsub)).isClosed
    have h6 : O ⊆ e.symm '' Metric.closedBall (e z) R := fun x hx => ⟨e x, Metric.ball_subset_closedBall hx.2, e.left_inv hx.1⟩
    intro x hx
    obtain ⟨q, hq, rfl⟩ := closure_minimal h6 h5 hx
    exact ⟨e.map_target (hsub hq), by rw [mem_preimage, e.right_inv (hsub hq)]; exact hq⟩
  have hstay : ∀ s ∈ I, (s₂ : ℝ) ≤ s → c s ∈ O := by
    intro s₃ hs₃ h23
    by_contra hn
    have hcont : ContinuousOn c (Icc s₂ s₃) := Causal.CurveOn.continuousOn C.isRelFamily_le (hc.curve s₂ s₂.2 s₃ hs₃)
    have hZ : IsCompact (Icc (s₂ : ℝ) s₃ ∩ c ⁻¹' Oᶜ) :=
      isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc hOo.isClosed_compl) inter_subset_left
    obtain ⟨σ, ⟨hσ, hσO⟩, hmin⟩ := hZ.exists_isLeast ⟨s₃, right_mem_Icc.2 h23, hn⟩
    have hs₂O : c s₂ ∈ O := ⟨h3, Metric.ball_subset_ball hδR.le h4⟩
    have hlt : (s₂ : ℝ) < σ := lt_of_le_of_ne hσ.1 fun h => hσO (h ▸ hs₂O)
    have hσI : σ ∈ I := hc.ordConnected.out s₂.2 hs₃ hσ
    have hin : ∀ u ∈ Ico (s₂ : ℝ) σ, c u ∈ O := fun u hu => by
      by_contra hu'
      exact absurd (hmin ⟨⟨hu.1, hu.2.le.trans hσ.2⟩, hu'⟩) (not_le.2 hu.2)
    have hσcl : c σ ∈ closure O := by
      haveI : (𝓝[<] σ).NeBot := inferInstance
      have hle : 𝓝[<] σ ≤ 𝓝[Icc (s₂ : ℝ) s₃] σ := by
        refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
        filter_upwards [Ico_mem_nhdsLT hlt] with u hu using ⟨hu.1, hu.2.le.trans hσ.2⟩
      exact mem_closure_of_tendsto ((hcont σ hσ).mono_left hle) (by filter_upwards [Ico_mem_nhdsLT hlt] with u hu using hin u hu)
    obtain ⟨g1, g2⟩ := hcl hσcl
    have hall : ∀ u ∈ Icc (s₂ : ℝ) σ, c u ∈ e.source := fun u hu => by
      rcases hu.2.eq_or_lt with h | h
      · rw [h]; exact g1
      · exact (hin u ⟨hu.1, h⟩).1
    have h5 : C.CausalCurveOn (Causal.chartSource e) c s₂ σ := (hc.curve s₂ s₂.2 σ hσI).restrict le_rfl le_rfl le_top hall
    have h6 := h5.le_of_le le_rfl hlt.le le_rfl
    have h7 := Causal.staticLe.dist_le ((he _ le_rfl _ (C.le_mem_left h6) _ (C.le_mem_right h6)).1.1 h6)
    have hq : e (c σ) ∈ Q := by
      refine ⟨g2, ?_, ?_⟩
      · by_contra h8
        exact hσO ⟨g1, not_le.1 h8⟩
      · rw [e.left_inv g1]; exact hfz σ hσI (h12.trans hlt.le)
    have h8 := hmQ _ hq
    have h9 : dist (e (c s₂)) (e z) < δ := h4
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h9
    have h10 := dist_triangle (e z).2 (e (c s₂)).2 (e (c σ)).2
    rw [dist_comm (e z).2 (e (c s₂)).2] at h10
    linarith [(abs_lt.1 h9.1).1, h9.2]
  exact GX.CauchyTrap.extensible_of_mem_closedBall hC hcaus he h2 hKR ht₁' hc s₂.2 fun s hs h => ⟨(hstay s hs h).1, Metric.ball_subset_closedBall (hstay s hs h).2⟩

end Trap

section Tube

variable {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {θ : ℝ} [Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {K : OpenPartialHomeomorph (Susp Dbl) X} {I : Set ℝ} {c : ℝ → X}

/-- **No imprisonment in the tube**: `X` has particles only, `K` reads in it a part of `e(Σ)`, `|t| < π/2`; a causal curve that stays, at one of its ends, in a compact part of it, is extensible. -/
theorem extensible_tube [T2Space X] {C : Causal.Causality X} (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hcaus : C.IsCausal) (h : IsFoldModel T B J V)
    (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hK : (B.kSuspStructure (-1)).IsIso A K) (htm : ∀ z ∈ K.source, |tm (V z)| < Real.pi / 2)
    (hc : C.CausalCurveIn ⊤ I c) {Q : Set (Susp Dbl)} (hQ : IsCompact Q) (hQK : Q ⊆ K.source)
    {s₁ : ℝ} (hs₁ : s₁ ∈ I) (hmem : (∀ s ∈ I, s ≤ s₁ → c s ∈ K '' Q) ∨ ∀ s ∈ I, s₁ ≤ s → c s ∈ K '' Q) : C.Extensible ⊤ I c := by
  have L := hA.localInputs hC
  let O₁ : Opens X := ⟨K.target, K.open_target⟩
  have hf : ContinuousOn (fun x => tm (V (K.symm x))) O₁ := (continuous_tm.comp h.cont).comp_continuousOn K.continuousOn_symm
  have hstrict : ∀ x y, C.le O₁ x y → x ≠ y → tm (V (K.symm x)) < tm (V (K.symm y)) := fun x y hxy hne => by
    obtain ⟨γ, hγ, hγO, rfl, rfl⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1
      ((le_iff_of_toPrecausality hC _ _ _).1 hxy)
    refine time_strict (γ := K.symm ∘ γ) h hB hB' (hK.symm.isCurve (isKInvariant_kle _) hγ hγO) le_rfl le_rfl (fun s hs => htm _ (K.map_target (hγO s hs)))
      ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hne (K.symm.injOn (hγO 0 ⟨le_rfl, zero_le_one⟩) (hγO 1 ⟨zero_le_one, le_rfl⟩) e.symm)⟩
  have hQ' : IsCompact (K '' Q) := hQ.image_of_continuousOn (K.continuousOn.mono hQK)
  have hQO : K '' Q ⊆ O₁ := by rintro _ ⟨z, hz, rfl⟩; exact K.map_source (hQK hz)
  rcases hmem with h1 | h1
  · exact Causal.Causality.Extensible.of_dual_reverse (extensible_of_compact_on (C := C.dual) (O₁ := O₁) L.dual.arc (Causal.Causality.dual_isCausal.2 hcaus) L.dual.static
      (f := fun x => -tm (V (K.symm x))) hf.neg (fun x y h2 hne => neg_lt_neg (hstrict y x h2 (Ne.symm hne))) hQ' hQO hc.reverse (s₁ := -s₁) (by simpa using hs₁)
      fun s hs hss => h1 (-s) hs (by linarith))
  · exact extensible_of_compact_on L.arc hcaus L.static hf hstrict hQ' hQO hc hs₁ h1

/-- « Extensible » for a Causality of record and for `leCausality`. -/
theorem extensible_iff {C : Causal.Causality X} (hC : C.toPrecausality = A.precausality) : C.Extensible ⊤ I c ↔ (leCausality A).Extensible ⊤ I c :=
  exists_congr fun _ => exists_congr fun _ => (strictlyExtends_iff (by norm_num) hC).trans
    ⟨fun h => ⟨(CollisionCauchy.causalCurveIn_iff (by norm_num)).2 h.1, h.2, h.3⟩, fun h => ⟨(CollisionCauchy.causalCurveIn_iff (by norm_num)).1 h.1, h.2, h.3⟩⟩

theorem curveIn_iff {C : Causal.Causality X} (hC : C.toPrecausality = A.precausality) : C.CausalCurveIn ⊤ I c ↔ (leCausality A).CausalCurveIn ⊤ I c :=
  (InextensibleCurves.causalCurveIn_iff (by norm_num) hC).trans (CollisionCauchy.causalCurveIn_iff (by norm_num)).symm

end Tube

/-! ## 3. `M₁` less the past of `p`, with the past cone of `p₀` in its place -/

section Chart

variable {M₁ : Type*} [TopologicalSpace M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {E : OpenPartialHomeomorph M₁ X} {K : OpenPartialHomeomorph (Susp Dbl) X}
  {δ r : ℝ} {p₀ : X} {ψ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {p : M₁}

/-- The static time of the tube, read in `X`. -/
def tt (V : Susp Dbl → 𝕄) (K : OpenPartialHomeomorph (Susp Dbl) X) (x : X) : ℝ := tm (V (K.symm x))

/-- The distance to the axis of the tube, read in `X`. -/
def rr (V : Susp Dbl → 𝕄) (K : OpenPartialHomeomorph (Susp Dbl) X) (x : X) : ℝ := rd (V (K.symm x))

/-- **The spacetime with the collision, in which nothing of `M₁` off `J⁻(p)` is lost**: `GX.CollisionCauchy.IsCollisionChart` with `N₀ = M₁ ∖ J⁻(p)`, `τ(p) = 0`, and the tube of `M₁` about `p`,
`ψ`, that corresponds to that of `e(Σ)`. -/
structure IsWholeChart (A₁ : SingularKStructure (-1) M₁) (C : Causal.Causality M₁) (τ : M₁ → ℝ) (A : SingularKStructure (-1) X) (B : LiftedSingularHSStructure Dbl)
    (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄) (E : OpenPartialHomeomorph M₁ X) (K : OpenPartialHomeomorph (Susp Dbl) X) (δ r : ℝ) (p₀ : X)
    (ψ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (p : M₁) : Prop extends IsCollisionChart A₁ C τ A B V E K δ r p₀ where
  source : ∀ x, x ∈ E.source ↔ ¬ C.le ⊤ x p
  zero : τ p = 0
  chart : p ∈ ψ.source
  centre : ψ p = (0, apex)
  room : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ.target
  glue₁ : ∀ x ∈ E.source, E x ∈ K.target → x ∈ ψ.source ∧ K.symm (E x) ∈ J.source ∧ ψ x = J (K.symm (E x))
  glue₂ : ∀ x ∈ E.source, x ∈ ψ.source → |(ψ x).1| < δ → rad (ψ x).2 < r → E x ∈ K.target
  before : ∀ w : ParticleSpace θ, |w.1| ≤ δ → rad w.2 ≤ -w.1 → C.le ⊤ (ψ.symm w) p
  after : ∀ w : ParticleSpace θ, |w.1| ≤ δ → rad w.2 ≤ w.1 → C.le ⊤ p (ψ.symm w)

/-- The closed tubes of `𝒫_θ` are compact. -/
theorem isCompact_box {a b : ℝ} (hb : b < Real.pi / 2) : IsCompact {w : ParticleSpace θ | |w.1| ≤ a ∧ rad w.2 ≤ b} := by
  have h2 : {w : ParticleSpace θ | |w.1| ≤ a ∧ rad w.2 ≤ b} = Icc (-a) a ×ˢ Metric.closedBall (apex : SphHemiCone θ) b := by
    ext w
    rw [mem_prod, Metric.mem_closedBall, dist_apex, mem_Icc, ← abs_le]; rfl
  rw [h2]; exact isCompact_Icc.prod (isCompact_closedBall_apex hb)

/-- A point of `e(Σ)` that `J` does not read, the vertex apart, is in the open past cone. -/
theorem rd_lt_of_notMem (h : IsFoldModel T B J V) {z : Susp Dbl} (hz : z ∉ J.source) (hO : z ∉ (Susp.O : Set (Susp Dbl))) : rd (V z) < -tm (V z) := by
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
  have h0 : 0 < r := Susp.notMem_O_iff.1 hO
  have hy0 : bary y 0 = 0 := le_antisymm (not_lt.1 fun hy => hz (by rw [h.source]; exact ⟨(y, r), ⟨hy, h0⟩, rfl⟩)) (bary_nonneg y 0)
  refine rd_lt_neg_tm ?_
  have h1 := T.past_of_μ (z := T.foldV y) (by rw [T.μ_foldV, hy0]) (by rw [T.μ_foldV]; exact bary_nonneg y 1) (by rw [T.μ_foldV]; exact bary_nonneg y 2) (T.foldV_ne_zero y)
  have h2 := Causal.Flat.lorentz.isFutureTimelike_apply g.2 h1
  have h3 : (0 : ℝ) < ((r * ρ y : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (mul_pos h0 (hρ0 y))
  rw [hV, ← smul_neg, ← map_neg]
  refine ⟨mul_pos h3 h2.1, ?_⟩
  rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos h3 2) h2.2

theorem continuousOn_tt (h : IsFoldModel T B J V) : ContinuousOn (tt V K) K.target := (continuous_tm.comp h.cont).comp_continuousOn K.continuousOn_symm

theorem continuousOn_rr (h : IsFoldModel T B J V) : ContinuousOn (rr V K) K.target := (continuous_rd.comp h.cont).comp_continuousOn K.continuousOn_symm

namespace IsWholeChart

variable (H : IsWholeChart A₁ C τ A B J V E K δ r p₀ ψ p) (h : IsFoldModel T B J V)

include H

omit hθ0 in
theorem notMem_iff' {y : X} : y ∉ E.target ↔ y ∈ K.target ∧ rr V K y ≤ -tt V K y := H.notMem_iff

omit hθ0 in
theorem tube' {y : X} (hy : y ∈ K.target) : |tt V K y| < δ ∧ rr V K y < r := H.tube hy

include h in
theorem coords {x : M₁} (hx : x ∈ E.source) (hK : E x ∈ K.target) : x ∈ ψ.source ∧ (ψ x).1 = tt V K (E x) ∧ rad (ψ x).2 = rr V K (E x) := by
  obtain ⟨h1, h2, h3⟩ := H.glue₁ x hx hK
  obtain ⟨h4, h5⟩ := h.coord _ h2
  exact ⟨h1, by rw [h3]; exact h4, by rw [h3]; exact h5⟩


include h in
theorem mem_K_p₀ : p₀ ∈ K.target ∧ tt V K p₀ = 0 ∧ rr V K p₀ = 0 := by
  have hO : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  have h1 := H.vertex_mem h hO
  have h2 := H.vertex _ hO
  rw [← h2, tt, rr, K.left_inv h1, h.vertex _ hO]
  exact ⟨K.map_source h1, tm_zero, rd_zero⟩

include h in
theorem p₀_notMem : p₀ ∉ E.target := H.notMem_iff'.2 ⟨(H.mem_K_p₀ h).1, by rw [(H.mem_K_p₀ h).2.1, (H.mem_K_p₀ h).2.2, neg_zero]⟩

include h in
theorem eq_p₀ {y : X} (hy : y ∈ K.target) (h1 : tt V K y = 0) (h2 : rr V K y = 0) : y = p₀ := by
  rw [← K.right_inv hy]; exact H.vertex _ (mem_O_of_tm_rd h h1 h2)

include h in
/-- Near `p`, off its past, `E` is near `p₀`. -/
theorem tendsto_p₀ : Tendsto E (𝓝[E.source] p) (𝓝 p₀) := by
  intro N hN
  obtain ⟨N', hN', hNo, hpN⟩ := mem_nhds_iff.1 hN
  have hO : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  obtain ⟨ε, hε, h1⟩ := exists_tube_subset h (K.isOpen_inter_preimage hNo) hO ⟨H.vertex_mem h hO, by rw [mem_preimage, H.vertex _ hO]; exact hpN⟩
  have hδ := H.small.1
  have hr := H.small.2.1
  have hW : {x | x ∈ ψ.source ∧ |(ψ x).1| < min ε δ ∧ rad (ψ x).2 < min ε δ} ∈ 𝓝 p := by
    have h2 : IsOpen {w : ParticleSpace θ | |w.1| < min ε δ ∧ rad w.2 < min ε δ} :=
      (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const)
    refine (ψ.isOpen_inter_preimage h2).mem_nhds ⟨H.chart, ?_⟩
    rw [mem_preimage, H.centre]
    show |(0 : ℝ)| < _ ∧ rad (apex : SphHemiCone θ) < _
    rw [abs_zero, rad_eq_zero.2 rfl]
    exact ⟨lt_min hε hδ, lt_min hε hδ⟩
  show ∀ᶠ x in 𝓝[E.source] p, E x ∈ N
  filter_upwards [mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with x ⟨h2, h3, h4⟩ hx
  have hK := H.glue₂ x hx h2 (h3.trans_le (min_le_right _ _)) ((h4.trans_le (min_le_right _ _)).trans hr)
  obtain ⟨-, e1, e2⟩ := H.coords h hx hK
  have := (h1 (K.symm (E x)) (by show |tt V K (E x)| ≤ ε; rw [← e1]; exact (h3.trans_le (min_le_left _ _)).le) (by show rr V K (E x) ≤ ε; rw [← e2]; exact (h4.trans_le (min_le_left _ _)).le)).2
  rw [mem_preimage, K.right_inv hK] at this
  exact hN' this

include h in
/-- **The points of the closed past cone of `p₀`, seen from `N₀`**: none of `N₀` is near, or `E⁻¹` has a limit there, a point of the past cone of `p` with the same coordinates. -/
theorem limit {y : X} (hy : y ∉ E.target) : E.targetᶜ ∈ 𝓝 y ∨ ∃ x₀ ∈ ψ.source, (ψ x₀).1 = tt V K y ∧ rad (ψ x₀).2 = rr V K y ∧ C.le ⊤ x₀ p ∧
    Tendsto E.symm (𝓝[E.target] y) (𝓝 x₀) ∧ (y ≠ p₀ → x₀ ≠ p) := by
  obtain ⟨hyK, hyr⟩ := H.notMem_iff'.1 hy
  have ct := (continuousOn_tt h).continuousAt (K.open_target.mem_nhds hyK)
  have cr := (continuousOn_rr h).continuousAt (K.open_target.mem_nhds hyK)
  rcases hyr.lt_or_eq with h1 | h1
  · left
    filter_upwards [K.open_target.mem_nhds hyK, cr.eventually_lt ct.neg h1] with y' h2 h3
    exact H.notMem_iff'.2 ⟨h2, h3.le⟩
  right
  obtain ⟨ht1, ht2⟩ := H.tube' hyK
  by_cases hO : K.symm y ∈ (Susp.O : Set (Susp Dbl))
  · have e1 : tt V K y = 0 := by rw [tt, h.vertex _ hO, tm_zero]
    have e2 : rr V K y = 0 := by rw [rr, h.vertex _ hO, rd_zero]
    refine ⟨p, H.chart, by rw [H.centre, e1], by rw [H.centre, e2]; exact rad_eq_zero.2 rfl, C.le_refl trivial, ?_, fun hne => absurd (H.eq_p₀ h hyK e1 e2) hne⟩
    have h2 : Tendsto (fun y' => ψ (E.symm y')) (𝓝[E.target] y) (𝓝 ((0, apex) : ParticleSpace θ)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h3 : Tendsto (fun y' => max |tt V K y'| (rr V K y')) (𝓝 y) (𝓝 (max |tt V K y| (rr V K y))) := ct.abs.max cr
      rw [e1, e2, abs_zero, max_self] at h3
      refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (K.open_target.mem_nhds hyK)] with y' h4 h5
      obtain ⟨-, e3, e4⟩ := H.coords h (E.map_target h4) (by rw [E.right_inv h4]; exact h5)
      rw [E.right_inv h4] at e3 e4
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex, e3, e4]
    have h3 := (ψ.continuousAt_symm (ψ.map_source H.chart)).tendsto
    rw [ψ.left_inv H.chart, H.centre] at h3
    refine (h3.comp h2).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (K.open_target.mem_nhds hyK)] with y' h4 h5
    exact ψ.left_inv (H.coords h (E.map_target h4) (by rw [E.right_inv h4]; exact h5)).1
  have hJ : K.symm y ∈ J.source := by
    by_contra hJ
    exact absurd h1 (rd_lt_of_notMem h hJ hO).ne
  obtain ⟨e1, e2⟩ := h.coord _ hJ
  have hw : J (K.symm y) ∈ ψ.target := H.room ⟨by rw [e1]; exact ht1.le, by rw [e2]; exact ht2.le⟩
  refine ⟨ψ.symm (J (K.symm y)), ψ.map_target hw, by rw [ψ.right_inv hw]; exact e1, by rw [ψ.right_inv hw]; exact e2,
    H.before _ (by rw [e1]; exact ht1.le) (by rw [e1, e2]; exact hyr), ?_, fun _ e => h.apex_notMem ?_⟩
  · have h2 : ContinuousAt (fun y' => ψ.symm (J (K.symm y'))) y :=
      (ψ.continuousAt_symm hw).comp_of_eq (f := fun y' => J (K.symm y')) ((J.continuousAt hJ).comp_of_eq (f := K.symm) (K.continuousAt_symm hyK) rfl) rfl
    refine (h2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (K.open_target.mem_nhds hyK)] with y' h4 h5
    obtain ⟨k1, -, k3⟩ := H.glue₁ _ (E.map_target h4) (by rw [E.right_inv h4]; exact h5)
    rw [E.right_inv h4] at k3
    rw [← k3, ψ.left_inv k1]
  · rw [← H.centre, ← e, ψ.right_inv hw]; exact J.map_source hJ

end IsWholeChart

end Chart

/-! ## 4. The sizes -/

section Sizes

variable {M₁ : Type*} [TopologicalSpace M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {θ : ℝ} [hθ0 : Fact (0 < θ)] {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {E : OpenPartialHomeomorph M₁ X} {K : OpenPartialHomeomorph (Susp Dbl) X}
  {δ r : ℝ} {p₀ : X} {ψ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {p : M₁}

/-- **The height over the cone** `{σ = (1 + b) t + b}`, whose vertex is on the axis before `p₀`; in the past cone of `p₀` it depends on `t` only. It is `b` at `p₀`. -/
def hh (b t s : ℝ) : ℝ := min ((2 + b) * t + b) ((1 + b) * t + b - s)

theorem exists_neg_bound {Y : Type*} [TopologicalSpace Y] {Q : Set Y} (hQ : IsCompact Q) {f : Y → ℝ} (hf : ContinuousOn f Q) (h : ∀ w ∈ Q, f w < 0) : ∃ c > 0, ∀ w ∈ Q, f w < -c := by
  rcases Q.eq_empty_or_nonempty with e | e
  · exact ⟨1, one_pos, fun w hw => by rw [e] at hw; exact absurd hw (notMem_empty _)⟩
  · obtain ⟨w₀, h0, hmax⟩ := hQ.exists_isMaxOn e hf
    have := h w₀ h0
    exact ⟨-f w₀ / 2, by linarith, fun w hw => by have : f w ≤ f w₀ := hmax hw; linarith⟩

/-- **The sizes**: `ρ` the size of the tube that is used, `b` the height of the cone, `c` the level of `τ` outside. -/
structure IsSize (C : Causal.Causality M₁) (τ : M₁ → ℝ) (ψ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (p : M₁) (δ ρ b c : ℝ) : Prop where
  pos : 0 < ρ ∧ ρ < δ ∧ 0 < b ∧ b ≤ ρ ∧ 0 < c
  side : ∀ w : ParticleSpace θ, |w.1| ≤ ρ → rad w.2 = ρ → 0 ≤ hh b w.1 (rad w.2) → 0 < τ (ψ.symm w)
  cone : ∀ w : ParticleSpace θ, |w.1| ≤ δ → rad w.2 ≤ -w.1 → -c ≤ τ (ψ.symm w) → b / 2 < hh b w.1 (rad w.2)
  past : ∀ x, C.le ⊤ x p → -(2 * c) ≤ τ x → x ∈ ψ.source ∧ |(ψ x).1| < ρ ∧ rad (ψ x).2 < ρ

theorem IsWholeChart.exists_size [T2Space M₁] (H : IsWholeChart A₁ C τ A B J V E K δ r p₀ ψ p) (hτ : IsCauchyTime A₁ C τ) (hJm : IsClosed {x | C.le ⊤ x p}) : ∃ ρ b c, IsSize C τ ψ p δ ρ b c := by
  have hπ := Real.pi_lt_four
  obtain ⟨hδ, hδr, hr⟩ := H.small
  have hbox : ∀ {a b' : ℝ}, a ≤ δ → b' ≤ δ → {w : ParticleSpace θ | |w.1| ≤ a ∧ rad w.2 ≤ b'} ⊆ ψ.target := fun ha hb w hw => H.room ⟨hw.1.trans ha, (hw.2.trans hb).trans hδr.le⟩
  have cτ : ContinuousOn (fun w => τ (ψ.symm w)) ψ.target := hτ.cont.comp_continuousOn ψ.continuousOn_symm
  have hlt : ∀ x, C.le ⊤ x p → x ≠ p → τ x < 0 := fun x h1 h2 => H.zero ▸ hτ.strict _ _ h1 h2
  have hne : ∀ w ∈ ψ.target, w ≠ (0, apex) → ψ.symm w ≠ p := fun w hw h1 e => h1 (by rw [← H.centre, ← e, ψ.right_inv hw])
  have crad : Continuous fun w : ParticleSpace θ => rad w.2 := continuous_rad.comp continuous_snd
  set ρ := δ / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  -- the height of the cone
  obtain ⟨t₀, ht₀, hside⟩ : ∃ t₀ < ρ, ∀ w : ParticleSpace θ, |w.1| ≤ ρ → rad w.2 = ρ → τ (ψ.symm w) ≤ 0 → w.1 ≤ t₀ := by
    have hQ : IsCompact ({w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} ∩ ((fun w => (rad w.2, τ (ψ.symm w))) ⁻¹' ({ρ} ×ˢ Iic 0))) := by
      have h1 := isCompact_box (θ := θ) (a := ρ) (b := ρ) (by linarith)
      refine h1.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ h1.isClosed (isClosed_singleton.prod isClosed_Iic)) inter_subset_left
      exact crad.continuousOn.prodMk (cτ.mono (hbox (by linarith) (by linarith)))
    obtain ⟨d, hd, h2⟩ := exists_neg_bound hQ (f := fun w => w.1 - ρ) (by fun_prop) (by
      rintro w ⟨⟨h1, h2⟩, h3, h4⟩
      have h3 : rad w.2 = ρ := h3
      have h4 : τ (ψ.symm w) ≤ 0 := h4
      have h5 : w.1 ≤ ρ := (abs_le.1 h1).2
      refine sub_neg.2 (h5.lt_of_ne fun e => ?_)
      have hw := hbox (by linarith) (by linarith) ⟨h1, h2⟩
      have h6 := H.after w (by linarith) (by rw [h3, e])
      have h7 := hτ.strict _ _ h6 (Ne.symm (hne w hw fun e' => by rw [e'] at e; exact hρ0.ne e))
      rw [H.zero] at h7
      exact absurd h4 (not_le.2 h7))
    exact ⟨ρ - d, by linarith, fun w h1 h3 h4 => by have := h2 w ⟨⟨h1, h3.le⟩, h3, h4⟩; linarith⟩
  set b := min ρ ((ρ - t₀) / 4) with hb
  have hb0 : 0 < b := lt_min hρ0 (by linarith)
  have hb1 : b ≤ ρ := min_le_left _ _
  have hb2 : b ≤ (ρ - t₀) / 4 := min_le_right _ _
  -- the level of `τ`
  have chh : Continuous fun w : ParticleSpace θ => hh b w.1 (rad w.2) := by unfold hh; fun_prop
  obtain ⟨c₂, hc₂, h2⟩ := exists_neg_bound (Q := {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ∩ {w | rad w.2 ≤ -w.1 ∧ hh b w.1 (rad w.2) ≤ b / 2}) (f := fun w => τ (ψ.symm w))
    ((isCompact_box (by linarith)).inter_right ((isClosed_le crad continuous_fst.neg).inter (isClosed_le chh continuous_const)))
    (cτ.mono (inter_subset_left.trans (hbox le_rfl le_rfl))) (by
      rintro w ⟨h1, h3, h4⟩
      refine hlt _ (H.before w h1.1 h3) (hne w (hbox le_rfl le_rfl h1) fun e => ?_)
      rw [e] at h4
      have h4 : min ((2 + b) * 0 + b) ((1 + b) * 0 + b - rad (apex : SphHemiCone θ)) ≤ b / 2 := h4
      rw [rad_eq_zero.2 rfl, mul_zero, mul_zero, zero_add, sub_zero, min_self] at h4
      linarith)
  have hρbox := hbox (a := ρ) (b' := ρ) (by linarith) (by linarith)
  obtain ⟨c₃, hc₃, h3⟩ := exists_neg_bound (Q := {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} ∩ (fun w => (max |w.1| (rad w.2), ψ.symm w)) ⁻¹' (Ici ρ ×ˢ {x | C.le ⊤ x p})) (f := fun w => τ (ψ.symm w))
    (by
      have h1 := isCompact_box (θ := θ) (a := ρ) (b := ρ) (by linarith)
      refine h1.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed ?_ h1.isClosed (isClosed_Ici.prod hJm)) inter_subset_left
      exact (continuous_fst.abs.max crad).continuousOn.prodMk (ψ.continuousOn_symm.mono hρbox))
    (cτ.mono (inter_subset_left.trans hρbox)) (by
      rintro w ⟨h1, h3, h4⟩
      refine hlt _ h4 (hne w (hρbox h1) fun e => ?_)
      have h3 : ρ ≤ max |w.1| (rad w.2) := h3
      rw [e] at h3
      have h3 : ρ ≤ max |(0 : ℝ)| (rad (apex : SphHemiCone θ)) := h3
      rw [rad_eq_zero.2 rfl, abs_zero, max_self] at h3
      linarith)
  refine ⟨ρ, b, min c₂ (c₃ / 2), ⟨⟨hρ0, by linarith, hb0, hb1, lt_min hc₂ (by linarith)⟩, fun w h1 h4 h5 => ?_, fun w h1 h4 h5 => ?_, fun x hx h5 => ?_⟩⟩
  · by_contra hn
    have h6 := hside w h1 h4 (not_lt.1 hn)
    have h7 := h5.trans (min_le_right _ _)
    rw [h4] at h7
    have h8 := (abs_le.1 h1).2
    nlinarith
  · by_contra hn
    have h6 := h2 w ⟨⟨h1, h4.trans (by linarith [neg_le_of_abs_le h1])⟩, h4, not_lt.1 hn⟩
    have h7 := min_le_left c₂ (c₃ / 2)
    have h6 : τ (ψ.symm w) < -c₂ := h6
    linarith
  · have h7 := min_le_right c₂ (c₃ / 2)
    let O : Set M₁ := ψ.source ∩ ψ ⁻¹' {w | |w.1| < ρ ∧ rad w.2 < ρ}
    have hO : IsOpen O := ψ.isOpen_inter_preimage ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt crad continuous_const))
    by_contra hxO
    have hxO : x ∉ O := hxO
    have hpO : p ∈ O := ⟨H.chart, by
      rw [mem_preimage, H.centre]
      show |(0 : ℝ)| < ρ ∧ rad (apex : SphHemiCone θ) < ρ
      rw [rad_eq_zero.2 rfl, abs_zero]; exact ⟨hρ0, hρ0⟩⟩
    obtain ⟨γ, hγ, -, hγ0, hγ1⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1
      ((le_iff_of_toPrecausality hτ.record _ _ _).1 hx)
    have hZ : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' Oᶜ) := isCompact_Icc.of_isClosed_subset (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) inter_subset_left
    obtain ⟨z, ⟨hz, hzO⟩, hmax⟩ := hZ.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, hγ0]; exact hxO⟩
    have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun e => hzO (by rw [e, hγ1]; exact hpO)
    have hcl : γ z ∈ ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ} := by
      have h8 : IsClosed (ψ.symm '' {w : ParticleSpace θ | |w.1| ≤ ρ ∧ rad w.2 ≤ ρ}) :=
        ((isCompact_box (by linarith)).image_of_continuousOn (ψ.continuousOn_symm.mono hρbox)).isClosed
      haveI : (𝓝[>] z).NeBot := inferInstance
      have hle : 𝓝[>] z ≤ 𝓝[Icc 0 1] z := le_inf nhdsWithin_le_nhds (le_principal_iff.2 (by
        filter_upwards [Ioc_mem_nhdsGT hz1] with u hu using ⟨hz.1.trans hu.1.le, hu.2⟩))
      refine h8.mem_of_tendsto ((hγ.1 z hz).mono_left hle) ?_
      filter_upwards [Ioc_mem_nhdsGT hz1] with u hu
      have h9 : γ u ∈ O := by
        by_contra hn
        exact absurd (hmax ⟨⟨hz.1.trans hu.1.le, hu.2⟩, hn⟩) (not_le.2 hu.1)
      exact ⟨ψ (γ u), ⟨h9.2.1.le, h9.2.2.le⟩, ψ.left_inv h9.1⟩
    obtain ⟨w, hw, hwz⟩ := hcl
    have hwt := hρbox hw
    have h8 := h3 w ⟨hw, by
      show ρ ≤ max |w.1| (rad w.2)
      by_contra hn
      obtain ⟨k1, k2⟩ := max_lt_iff.1 (not_le.1 hn)
      exact hzO (by show γ z ∈ O; rw [← hwz]; exact ⟨ψ.map_target hwt, by rw [mem_preimage, ψ.right_inv hwt]; exact ⟨k1, k2⟩⟩), by
      show C.le ⊤ (ψ.symm w) p
      rw [hwz, ← hγ1]; exact le_of_curve hτ.record hγ hz.1 hz.2 le_rfl⟩
    have h8 : τ (ψ.symm w) < -c₃ := h8
    rw [hwz] at h8
    have h9 : C.le ⊤ x (γ z) := hγ0 ▸ le_of_curve hτ.record hγ le_rfl hz.1 hz.2
    have h10 : τ x ≤ τ (γ z) := by
      by_cases e : x = γ z
      · rw [← e]
      · exact (hτ.strict _ _ h9 e).le
    linarith

end Sizes

/-! ## 5. The surface before `p₀`, a cone about the axis and a level of `τ` outside -/

section Surface

variable {M₁ : Type*} [TopologicalSpace M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {τ : M₁ → ℝ}
  {X : Type*} [TopologicalSpace X] {A : SingularKStructure (-1) X} {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {E : OpenPartialHomeomorph M₁ X} {K : OpenPartialHomeomorph (Susp Dbl) X}
  {δ r ρ b c c' m : ℝ} {p₀ : X} {ψ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {p : M₁}

/-- The points of `N₀` after the level `-c` of `τ`. -/
def aft (τ : M₁ → ℝ) (E : OpenPartialHomeomorph M₁ X) (c : ℝ) : Set X := E.target ∩ E.symm ⁻¹' (τ ⁻¹' Ioi (-c))

/-- The points on or after the surface; `c'`, `m` are the levels. -/
def Fc (τ : M₁ → ℝ) (E : OpenPartialHomeomorph M₁ X) (V : Susp Dbl → 𝕄) (K : OpenPartialHomeomorph (Susp Dbl) X) (ρ b c' m : ℝ) : Set X :=
  (E.target ∩ {y | -c' ≤ τ (E.symm y)}) ∪ {y | y ∈ K.target ∧ |tt V K y| ≤ ρ ∧ rr V K y ≤ ρ ∧ m ≤ hh b (tt V K y) (rr V K y)}

/-- The points after the surface. -/
def Fo (τ : M₁ → ℝ) (E : OpenPartialHomeomorph M₁ X) (V : Susp Dbl → 𝕄) (K : OpenPartialHomeomorph (Susp Dbl) X) (ρ b c' m : ℝ) : Set X :=
  aft τ E c' ∪ {y | y ∈ K.target ∧ |tt V K y| < ρ ∧ rr V K y < ρ ∧ m < hh b (tt V K y) (rr V K y)}

/-- **The part before `p₀`**: `N₀` before the level `τ = 0`, and the closed past cone of `p₀` without `p₀`. -/
def bef (τ : M₁ → ℝ) (E : OpenPartialHomeomorph M₁ X) (p₀ : X) : Set X := (E.target ∩ {y | τ (E.symm y) < 0}) ∪ {y | y ∉ E.target ∧ y ≠ p₀}

theorem continuousOn_hh (h : IsFoldModel T B J V) : ContinuousOn (fun y => hh b (tt V K y) (rr V K y)) K.target := by
  have h1 : Continuous fun q : ℝ × ℝ => hh b q.1 q.2 := by unfold hh; fun_prop
  exact h1.comp_continuousOn ((continuousOn_tt (K := K) h).prodMk (continuousOn_rr h))

theorem isOpen_aft (hτ : Continuous τ) : IsOpen (aft τ E c) := E.isOpen_inter_preimage_symm (isOpen_Ioi.preimage hτ)

theorem isOpen_Fo (h : IsFoldModel T B J V) (hτ : Continuous τ) : IsOpen (Fo τ E V K ρ b c' m) := by
  refine (isOpen_aft hτ).union ?_
  have h1 := (((continuousOn_tt (K := K) h).abs.prodMk (continuousOn_rr h)).prodMk (continuousOn_hh (b := b) h)).isOpen_inter_preimage K.open_target ((isOpen_Iio (a := ρ)).prod (isOpen_Iio (a := ρ)) |>.prod (isOpen_Ioi (a := m)))
  convert h1 using 1
  ext y
  exact ⟨fun ⟨a1, a2, a3, a4⟩ => ⟨a1, ⟨a2, a3⟩, a4⟩, fun ⟨a1, ⟨a2, a3⟩, a4⟩ => ⟨a1, a2, a3, a4⟩⟩

theorem rr_nonneg (y : X) : 0 ≤ rr V K y := rd_nonneg _

namespace IsWholeChart

variable (H : IsWholeChart A₁ C τ A B J V E K δ r p₀ ψ p) (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B)
  (hτ : IsCauchyTime A₁ C τ) (Z : IsSize C τ ψ p δ ρ b c)

include H h

theorem isCompact_tube (hρ : ρ < δ) : IsCompact {y | y ∈ K.target ∧ |tt V K y| ≤ ρ ∧ rr V K y ≤ ρ ∧ m ≤ hh b (tt V K y) (rr V K y)} := by
  obtain ⟨hδ, hδr, hr⟩ := H.small
  have h1 : IsCompact ({z | |tm (V z)| ≤ ρ ∧ rd (V z) ≤ ρ} ∩ {z | m ≤ hh b (tm (V z)) (rd (V z))}) := by
    refine (h.isCompact_tube (by linarith) (by linarith)).inter_right (isClosed_le continuous_const ?_)
    have h1 : Continuous fun q : ℝ × ℝ => hh b q.1 q.2 := by unfold hh; fun_prop
    exact h1.comp ((continuous_tm.comp h.cont).prodMk (continuous_rd.comp h.cont))
  have h2 : {z | |tm (V z)| ≤ ρ ∧ rd (V z) ≤ ρ} ∩ {z | m ≤ hh b (tm (V z)) (rd (V z))} ⊆ K.source := fun z hz => by
    rw [H.sourceK]; exact ⟨hz.1.1.trans_lt hρ, (hz.1.2.trans_lt hρ).trans hδr⟩
  convert h1.image_of_continuousOn (K.continuousOn.mono h2) using 1
  ext y
  constructor
  · rintro ⟨a1, a2, a3, a4⟩; exact ⟨K.symm y, ⟨⟨a2, a3⟩, a4⟩, K.right_inv a1⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' := h2 hz
    refine ⟨K.map_source hz', ?_⟩
    rw [tt, rr, K.left_inv hz']; exact ⟨hz.1.1, hz.1.2, hz.2⟩

theorem isClosed_tube [T2Space X] (hρ : ρ < δ) : IsClosed {y | y ∈ K.target ∧ |tt V K y| ≤ ρ ∧ rr V K y ≤ ρ ∧ m ≤ hh b (tt V K y) (rr V K y)} := (H.isCompact_tube h hρ).isClosed

include hτ

/-- What is on or after the surface is closed. -/
theorem isClosed_Fc [T2Space X] (hρ : ρ < δ) (hcone : ∀ w : ParticleSpace θ, |w.1| ≤ δ → rad w.2 ≤ -w.1 → -c' ≤ τ (ψ.symm w) → m ≤ hh b w.1 (rad w.2)) (hcρ : ∀ x, C.le ⊤ x p → -c' ≤ τ x → |(ψ x).1| < ρ ∧ rad (ψ x).2 < ρ) :
    IsClosed (Fc τ E V K ρ b c' m) := by
  have hK := H.isClosed_tube h (b := b) (m := m) hρ
  rw [← closure_subset_iff_isClosed, Fc, closure_union, hK.closure_eq]
  refine union_subset (fun y hy => ?_) subset_union_right
  have hfr : ∃ᶠ y' in 𝓝[E.target] y, -c' ≤ τ (E.symm y') := frequently_nhdsWithin_iff.2 ((mem_closure_iff_frequently.1 hy).mono fun y' h1 => ⟨h1.2, h1.1⟩)
  by_cases hyE : y ∈ E.target
  · refine Or.inl ⟨hyE, ?_⟩
    by_contra hn
    have h1 : ∀ᶠ y' in 𝓝 y, τ (E.symm y') < -c' := (hτ.cont.continuousAt.comp (E.continuousAt_symm hyE)).eventually (gt_mem_nhds (not_le.1 hn))
    obtain ⟨y', h2, h3⟩ := (hfr.and_eventually (h1.filter_mono nhdsWithin_le_nhds)).exists
    exact absurd h2 (not_le.2 h3)
  rcases H.limit h hyE with h1 | ⟨x₀, hx₀, e1, e2, h2, h3, -⟩
  · obtain ⟨y', -, h2, h3⟩ := (hfr.and_eventually ((show ∀ᶠ y' in 𝓝[E.target] y, y' ∈ E.targetᶜ from mem_nhdsWithin_of_mem_nhds h1).and self_mem_nhdsWithin)).exists
    exact absurd h3 h2
  · have h4 : -c' ≤ τ x₀ := by
      by_contra hn
      obtain ⟨y', h5, h6⟩ := (hfr.and_eventually ((hτ.cont.continuousAt.tendsto.comp h3).eventually (gt_mem_nhds (not_le.1 hn)))).exists
      exact absurd h5 (not_le.2 h6)
    obtain ⟨h5, h6⟩ := H.notMem_iff'.1 hyE
    obtain ⟨h7, h8⟩ := hcρ x₀ h2 h4
    rw [e1] at h7; rw [e2] at h8
    refine Or.inr ⟨h5, h7.le, h8.le, ?_⟩
    have := hcone (ψ x₀) (by rw [e1]; exact (H.tube' h5).1.le) (by rw [e1, e2]; exact h6) (by rw [ψ.left_inv hx₀]; exact h4)
    rwa [e1, e2] at this

theorem isOpen_bef [T1Space X] : IsOpen (bef τ E p₀) := by
  rw [isOpen_iff_mem_nhds]
  rintro y (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · refine mem_of_superset ((E.isOpen_inter_preimage_symm (isOpen_Iio.preimage hτ.cont)).mem_nhds ⟨h1, h2⟩) fun y' h3 => Or.inl h3
  rcases H.limit h h1 with h3 | ⟨x₀, hx₀, e1, e2, h4, h5, h6⟩
  · filter_upwards [h3, isOpen_compl_singleton.mem_nhds h2] with y' h4 h5 using Or.inr ⟨h4, h5⟩
  · have h7 : τ x₀ < 0 := H.zero ▸ hτ.strict _ _ h4 (h6 h2)
    have h8 := (hτ.cont.continuousAt.tendsto.comp h5).eventually (gt_mem_nhds h7)
    filter_upwards [eventually_nhdsWithin_iff.1 h8, isOpen_compl_singleton.mem_nhds h2] with y' h9 h10
    by_cases h11 : y' ∈ E.target
    · exact Or.inl ⟨h11, h9 h11⟩
    · exact Or.inr ⟨h11, h10⟩

include Z in
/-- On the rim of the tube the cone is above the level of `τ`. -/
theorem rim {y : X} (hy : y ∈ K.target) (h1 : |tt V K y| ≤ ρ) (h2 : rr V K y ≤ ρ) (h3 : 0 ≤ hh b (tt V K y) (rr V K y)) (h4 : y ∉ aft τ E c) : |tt V K y| < ρ ∧ rr V K y < ρ := by
  obtain ⟨hρ, hρδ, hb, hbρ, hc⟩ := Z.pos
  have h5 := h3.trans (min_le_left _ _)
  have hlow : -ρ < tt V K y := by nlinarith
  have hE : ¬ rr V K y ≤ -tt V K y → y ∈ E.target := fun h6 => by
    by_contra h7; exact h6 (H.notMem_iff'.1 h7).2
  constructor
  · refine abs_lt.2 ⟨hlow, (abs_le.1 h1).2.lt_of_ne fun e => h4 ?_⟩
    have hyE := hE (by rw [e]; have := rr_nonneg (V := V) (K := K) y; intro h6; linarith)
    obtain ⟨k1, k2, k3⟩ := H.coords h (E.map_target hyE) (by rw [E.right_inv hyE]; exact hy)
    rw [E.right_inv hyE] at k2 k3
    refine ⟨hyE, ?_⟩
    have h6 := H.after (ψ (E.symm y)) (by rw [k2]; exact h1.trans hρδ.le) (by rw [k2, k3, e]; exact h2)
    rw [ψ.left_inv k1] at h6
    have h7 : 0 ≤ τ (E.symm y) := by
      by_cases e' : p = E.symm y
      · rw [← e', H.zero]
      · exact H.zero ▸ (hτ.strict _ _ h6 e').le
    show -c < τ (E.symm y)
    linarith
  · refine h2.lt_of_ne fun e => h4 ?_
    have hyE := hE (by rw [e]; intro h6; linarith)
    obtain ⟨k1, k2, k3⟩ := H.coords h (E.map_target hyE) (by rw [E.right_inv hyE]; exact hy)
    rw [E.right_inv hyE] at k2 k3
    refine ⟨hyE, ?_⟩
    have h6 := Z.side (ψ (E.symm y)) (by rw [k2]; exact h1) (by rw [k3]; exact e) (by rw [k2, k3]; exact h3)
    rw [ψ.left_inv k1] at h6
    show -c < τ (E.symm y)
    linarith

omit hτ in
include hB hB' in
/-- **The static time and the height over the cone increase** along a causal curve of the tube. -/
theorem grow (hb : 0 < b) {γ : ℝ → X} (hγ : A.IsCurve (KLe (-1)) γ) (hK : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K.target) (hne : γ 0 ≠ γ 1) :
    tt V K (γ 0) < tt V K (γ 1) ∧ hh b (tt V K (γ 0)) (rr V K (γ 0)) < hh b (tt V K (γ 1)) (rr V K (γ 1)) := by
  have hγ' := H.isoK.symm.isCurve (isKInvariant_kle _) hγ hK
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hC : ∀ s ∈ Icc (0 : ℝ) 1, |tm (V ((K.symm ∘ γ) s))| < Real.pi / 2 := fun s hs => H.tube_lt (hK s hs)
  have ht : tt V K (γ 0) < tt V K (γ 1) := time_strict (γ := K.symm ∘ γ) h hB hB' hγ' le_rfl le_rfl hC ⟨1, i1, fun e => hne (K.symm.injOn (hK 0 i0) (hK 1 i1) e.symm)⟩
  refine ⟨ht, ?_⟩
  have h0 : hh b (tt V K (γ 0)) (rr V K (γ 0)) ≤ (2 + b) * tt V K (γ 0) + b := min_le_left _ _
  have h0' : hh b (tt V K (γ 0)) (rr V K (γ 0)) ≤ (1 + b) * tt V K (γ 0) + b - rr V K (γ 0) := min_le_right _ _
  refine lt_min (h0.trans_lt (by nlinarith)) ?_
  rcases exists_exit (γ := K.symm ∘ γ) h hγ' with h1 | ⟨s, hs, h1, h2⟩
  · have h1 : rr V K (γ 1) ≤ -tt V K (γ 1) := h1
    exact h0.trans_lt (by nlinarith)
  · have h2 : |rr V K (γ 1) - rr V K (γ s)| ≤ tt V K (γ 1) - tt V K (γ s) := h2
    have h3 := (abs_le.1 h2).2
    rcases h1 with rfl | h1
    · exact h0'.trans_lt (by nlinarith)
    · have h1 : rr V K (γ s) ≤ -tt V K (γ s) := h1
      have h4 : tt V K (γ 0) ≤ tt V K (γ s) := tm_le (γ := K.symm ∘ γ) h hB hB' hγ' le_rfl hs.1 hs.2 fun u hu => hC u ⟨hu.1, hu.2.trans hs.2⟩
      exact h0.trans_lt (by nlinarith)

omit hτ in
include hB hB' in
theorem grow_sub (hb : 0 < b) {γ : ℝ → X} (hγ : A.IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) (hK : ∀ s ∈ Icc u v, γ s ∈ K.target) :
    hh b (tt V K (γ u)) (rr V K (γ u)) ≤ hh b (tt V K (γ v)) (rr V K (γ v)) := by
  by_cases hne : γ u = γ v
  · rw [hne]
  have h1 := (H.grow h hB hB' hb (hγ.comp_affine hu huv hv) (fun s hs => hK _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩) (by simpa using hne)).2
  simpa using h1.le

omit hτ in
/-- `N₀` after a level of `τ` is a future set. -/
theorem aft_future (hτ : IsCauchyTime A₁ C τ) {y y' : X} (hy : y ∈ aft τ E c) (hle : (leCausality A).le ⊤ y y') : y' ∈ aft τ E c := by
  obtain ⟨h1, h2⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) hle hy.1
  refine ⟨h1, lt_of_lt_of_le (show -c < τ (E.symm y) from hy.2) ?_⟩
  by_cases e : E.symm y = E.symm y'
  · rw [e]
  · exact (hτ.strict _ _ h2 e).le

include hB hB' Z in
/-- **What is on the surface or after it is followed by what is after it.** -/
theorem mem_Fo [T2Space X] {y y' : X} (hy : y ∈ Fc τ E V K ρ b c 0) (hle : (leCausality A).le ⊤ y y') (hne : y ≠ y') : y' ∈ Fo τ E V K ρ b c 0 := by
  obtain ⟨hρ, hρδ, hb, hbρ, hc⟩ := Z.pos
  rcases hy with ⟨h1, h2⟩ | hy
  · obtain ⟨h3, h4⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) hle h1
    exact Or.inl ⟨h3, lt_of_le_of_lt h2 (hτ.strict _ _ h4 fun e => hne (E.symm.injOn h1 h3 e))⟩
  by_cases hy' : y' ∈ aft τ E c
  · exact Or.inl hy'
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := (CollisionCauchy.le_iff (by norm_num)).1 hle
  have hcc := (CollisionCauchy.causalCurveIn_iff (A := A) (by norm_num)).2 (isCausalCurveOver_Icc_iff.2 hγ)
  have hoff : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ aft τ E c := fun s hs h1 => hy' (H.aft_future h hτ h1 (hcc.le_of_le hs ⟨zero_le_one, le_rfl⟩ hs.2))
  let U : Set X := {y | y ∈ K.target ∧ |tt V K y| < ρ ∧ rr V K y < ρ}
  have hU : IsOpen U := by
    convert ((continuousOn_tt (K := K) h).abs.prodMk (continuousOn_rr h)).isOpen_inter_preimage K.open_target ((isOpen_Iio (a := ρ)).prod (isOpen_Iio (a := ρ))) using 1
    ext y
    exact ⟨fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3⟩, fun ⟨a1, a2, a3⟩ => ⟨a1, a2, a3⟩⟩
  have hall : Icc (0 : ℝ) 1 ⊆ {s | γ s ∈ {y | y ∈ K.target ∧ |tt V K y| ≤ ρ ∧ rr V K y ≤ ρ ∧ 0 ≤ hh b (tt V K y) (rr V K y)}} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hy fun s ⟨hs, hs01⟩ => ?_
    · rw [inter_comm]; exact hγ.1.preimage_isClosed_of_isClosed isClosed_Icc (H.isClosed_tube h hρδ)
    · obtain ⟨k1, k2, k3, k4⟩ := hs
      obtain ⟨k5, k6⟩ := H.rim h hτ Z k1 k2 k3 k4 (hoff s ⟨hs01.1, hs01.2.le⟩)
      obtain ⟨ε, hε, hw⟩ := exists_parWin (hγ.1 s ⟨hs01.1, hs01.2.le⟩) (hU.mem_nhds ⟨k1, k5, k6⟩)
      filter_upwards [Ioo_mem_nhdsGT (show s < min 1 (s + ε) from lt_min hs01.2 (by linarith))] with u hu
      have hu1 := hu.2.trans_le (min_le_left _ _)
      have hu2 := hu.2.trans_le (min_le_right _ _)
      have hin : ∀ v ∈ Icc s u, γ v ∈ U := fun v hv => hw v ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, hs01.1.trans hv.1, hv.2.trans hu1.le⟩
      obtain ⟨j1, j2, j3⟩ := hin u ⟨hu.1.le, le_rfl⟩
      exact ⟨j1, j2.le, j3.le, k4.trans (H.grow_sub h hB hB' hb hγ hs01.1 hu.1 hu1.le fun v hv => (hin v hv).1)⟩
  have h5 := (H.grow h hB hB' hb hγ (fun s hs => (hall hs).1) hne).2
  obtain ⟨k1, k2, k3, k4⟩ := hall (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  obtain ⟨k5, k6⟩ := H.rim h hτ Z k1 k2 k3 k4 hy'
  exact Or.inr ⟨k1, k5, k6, hy.2.2.2.trans_lt h5⟩

omit hτ in
include Z in
theorem p₀_mem_Fo {m : ℝ} (hm : m < b) : p₀ ∈ Fo τ E V K ρ b c' m := by
  obtain ⟨hρ, hρδ, hb, hbρ, hc⟩ := Z.pos
  obtain ⟨h1, h2, h3⟩ := H.mem_K_p₀ h
  refine Or.inr ⟨h1, by rw [h2, abs_zero]; exact hρ, by rw [h3]; exact hρ, ?_⟩
  rw [h2, h3, hh, mul_zero, mul_zero, zero_add, sub_zero, min_self]; exact hm

omit H h hτ hθ0 in
theorem Fo_subset_Fc : Fo τ E V K ρ b c 0 ⊆ Fc τ E V K ρ b c 0 := by
  rintro y (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
  · exact Or.inl ⟨h1, (show -c < τ (E.symm y) from h2).le⟩
  · exact Or.inr ⟨h1, h2.le, h3.le, h4.le⟩

omit hτ in
include Z in
/-- The surface is before `p₀`. -/
theorem surf_subset {y : X} (hy : y ∉ Fo τ E V K ρ b c 0) : y ∈ bef τ E p₀ := by
  by_cases hyE : y ∈ E.target
  · refine Or.inl ⟨hyE, ?_⟩
    have h1 : ¬ -c < τ (E.symm y) := fun h1 => hy (Or.inl ⟨hyE, h1⟩)
    have := Z.pos.2.2.2.2
    show τ (E.symm y) < 0
    linarith [not_lt.1 h1]
  · exact Or.inr ⟨hyE, fun e => hy (e ▸ H.p₀_mem_Fo h Z Z.pos.2.2.1)⟩

omit hτ in
/-- In the past cone, off `p₀`, the static time is negative. -/
theorem tt_neg {y : X} (hyE : y ∉ E.target) (hne : y ≠ p₀) : tt V K y < 0 := by
  obtain ⟨h1, h2⟩ := H.notMem_iff'.1 hyE
  have h3 := rr_nonneg (V := V) (K := K) y
  exact lt_of_le_of_ne (by linarith) fun e => hne (H.eq_p₀ h h1 e (by linarith))

include hB hB' in
/-- **The part before `p₀` is a past set.** -/
theorem bef_past {x y : X} (hle : (leCausality A).le ⊤ x y) (hy : y ∈ bef τ E p₀) : x ∈ bef τ E p₀ := by
  by_cases hxE : x ∈ E.target
  · refine Or.inl ⟨hxE, ?_⟩
    obtain ⟨h1, h2⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) hle hxE
    have h3 : τ (E.symm y) < 0 := by
      rcases hy with h4 | h4
      · exact h4.2
      · exact absurd h1 h4.1
    show τ (E.symm x) < 0
    by_cases e : E.symm x = E.symm y
    · rw [e]; exact h3
    · exact (hτ.strict _ _ h2 e).trans h3
  refine Or.inr ⟨hxE, ?_⟩
  rintro rfl
  by_cases hyE : y ∈ E.target
  swap
  · have h1 := hy.resolve_left fun h1 => hyE h1.1
    rcases (H.tm_lt h hB hB' hle hyE).2 with e | e
    · exact h1.2 e.symm
    · have e : tt V K x < tt V K y := e
      rw [(H.mem_K_p₀ h).2.1] at e
      exact absurd (H.tt_neg h hyE h1.2) (not_lt.2 e.le)
  have h3 : τ (E.symm y) < 0 := hy.elim (fun h4 => h4.2) fun h4 => absurd hyE h4.1
  obtain ⟨γ, hγ, -, h0, rfl⟩ := (CollisionCauchy.le_iff (by norm_num)).1 hle
  have hQ : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' E.targetᶜ) := isCompact_Icc.of_isClosed_subset (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc E.open_target.isClosed_compl) inter_subset_left
  obtain ⟨z, ⟨hz, hzE⟩, hmax⟩ := hQ.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [mem_preimage, h0]; exact hxE⟩
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun e => hzE (e ▸ hyE)
  have hcc := (CollisionCauchy.causalCurveIn_iff (A := A) (by norm_num)).2 (isCausalCurveOver_Icc_iff.2 hγ)
  have hzp : γ z = x := by
    by_contra hne
    rcases (H.tm_lt h hB hB' (h0 ▸ hcc.le_of_le ⟨le_rfl, zero_le_one⟩ hz hz.1) hzE).2 with e | e
    · exact hne e.symm
    · have e : tt V K x < tt V K (γ z) := e
      rw [(H.mem_K_p₀ h).2.1] at e
      exact absurd (H.tt_neg h hzE hne) (not_lt.2 e.le)
  obtain ⟨ε, hε, hw⟩ := exists_parWin (hγ.1 z hz) (K.open_target.mem_nhds (by rw [hzp]; exact (H.mem_K_p₀ h).1))
  obtain ⟨u, hu1, hu2⟩ := exists_between (show z < min 1 (z + ε) from lt_min hz1 (by linarith))
  have hu3 := hu2.trans_le (min_le_left _ _)
  have hu4 := hu2.trans_le (min_le_right _ _)
  have hsub : ∀ s ∈ Icc z u, γ s ∈ K.target := fun s hs => hw s ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz.1.trans hs.1, hs.2.trans hu3.le⟩
  have hc1 := H.isCurve_sub hγ hz.1 hu1 hu3.le hsub
  have hO : K.symm (γ (z + (u - z) * 0)) ∈ (Susp.O : Set (Susp Dbl)) := by
    rw [mul_zero, add_zero, hzp]; exact mem_O_of_tm_rd h (H.mem_K_p₀ h).2.1 (H.mem_K_p₀ h).2.2
  have h4 := rd_le_tm_of_vertex h hB hB' hc1 le_rfl zero_le_one le_rfl (fun s hs => H.tube_lt (hsub _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)) hO
  rw [mul_one, add_sub_cancel] at h4
  have h4 : rr V K (γ u) ≤ tt V K (γ u) := h4
  have huE : γ u ∈ E.target := by
    by_contra hn
    exact absurd (hmax ⟨⟨hz.1.trans hu1.le, hu3.le⟩, hn⟩) (not_le.2 hu1)
  have huK := hsub u ⟨hu1.le, le_rfl⟩
  obtain ⟨k1, k2, k3⟩ := H.coords h (E.map_target huE) (by rw [E.right_inv huE]; exact huK)
  rw [E.right_inv huE] at k2 k3
  have h6 := H.after (ψ (E.symm (γ u))) (by rw [k2]; exact (H.tube' huK).1.le) (by rw [k2, k3]; exact h4)
  rw [ψ.left_inv k1] at h6
  have h7 := (le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) (hcc.le_of_le ⟨hz.1.trans hu1.le, hu3.le⟩ ⟨zero_le_one, le_rfl⟩ hu3.le) huE).2
  have h8 := C.le_trans h6 h7
  by_cases e : p = E.symm (γ 1)
  · rw [← e, H.zero] at h3; exact lt_irrefl _ h3
  · have := hτ.strict _ _ h8 e
    rw [H.zero] at this; linarith

end IsWholeChart

/-- **A reading, in an open part `G` of the target.** -/
theorem exists_in {κ : ℝ} {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {A₀ : SingularKStructure κ N} {A' : SingularKStructure κ Y} {F : OpenPartialHomeomorph N Y} (hF : A₀.IsIso A' F)
    (G : Opens Y) (hG : Nonempty G) : ∃ F' : OpenPartialHomeomorph N G, F'.source = F.source ∩ F ⁻¹' G ∧ (∀ x ∈ F'.source, (F' x : Y) = F x) ∧ (∀ g : G, F'.symm g = F.symm g) ∧
      (∀ g : G, g ∈ F'.target ↔ (g : Y) ∈ F.target) ∧ A₀.IsIso (A'.restrictOpens G) F' := by
  let χ := G.openPartialHomeomorphSubtypeCoe hG
  have e1 : χ.target = G := G.openPartialHomeomorphSubtypeCoe_target hG
  have e2 : χ.source = univ := G.openPartialHomeomorphSubtypeCoe_source hG
  have hs : (F.trans χ.symm).source = F.source ∩ F ⁻¹' G := by rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, e1]
  refine ⟨F.trans χ.symm, hs, fun x hx => ?_, fun g => rfl, fun g => ?_, hF.trans (A'.isIso_restrictOpens_incl G hG).symm⟩
  · rw [hs] at hx
    exact χ.right_inv (x := F x) (by rw [e1]; exact hx.2)
  · rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, e2, univ_inter]; exact Iff.rfl

/-! ## 6. Every inextensible causal curve of the part before `p₀` meets the surface -/

namespace IsWholeChart

variable (H : IsWholeChart A₁ C τ A B J V E K δ r p₀ ψ p) (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B)
  (hτ : IsCauchyTime A₁ C τ) (Z : IsSize C τ ψ p δ ρ b c)

include H h hB hB' hτ

/-- In the part before `p₀`, a causal curve that is in the closed tube of size `ρ` before some time goes on in the past. -/
theorem extensible_tail [T2Space X] (hρ : ρ < δ) {G : Opens X} (hG : (G : Set X) = bef τ E p₀) (hGp : (A.restrictOpens G).IsParticleStructure) {D : Causal.Causality G}
    (hD : D.toPrecausality = (A.restrictOpens G).precausality) (hcaus : D.IsCausal) (hle : ∀ x y : G, D.le ⊤ x y → (leCausality A).le ⊤ (x : X) y) {I : Set ℝ} {c : ℝ → G}
    (hc : D.CausalCurveIn ⊤ I c) {s₁ : ℝ} (hs₁ : s₁ ∈ I) (hmem : ∀ s ∈ I, s ≤ s₁ → (c s : X) ∈ K.target ∧ |tt V K (c s)| ≤ ρ ∧ rr V K (c s) ≤ ρ) : D.Extensible ⊤ I c := by
  obtain ⟨hδ, hδr, hr⟩ := H.small
  have hGm : ∀ y, y ∈ G ↔ y ∈ bef τ E p₀ := fun y => by rw [← hG]; exact Iff.rfl
  obtain ⟨K', K1, K2, K3, K4, K5⟩ := exists_in H.isoK G ⟨c s₁⟩
  have hK'tm : ∀ z ∈ K'.source, |tm (V z)| < Real.pi / 2 := fun z hz => by
    rw [K1, H.sourceK] at hz; exact hz.1.1.trans (by linarith)
  -- the compact set
  obtain ⟨Q, hQ, hQK, hQm⟩ : ∃ Q : Set (Susp Dbl), IsCompact Q ∧ Q ⊆ K'.source ∧ ∃ s₂ ∈ I, ∀ s ∈ I, s ≤ s₂ → K.symm (c s) ∈ Q ∧ (c s : X) ∈ K.target := by
    have hbox : {z | |tm (V z)| ≤ ρ ∧ rd (V z) ≤ ρ} ⊆ K.source := fun z hz => by rw [H.sourceK]; exact ⟨hz.1.trans_lt hρ, (hz.2.trans_lt hρ).trans hδr⟩
    have hcomp := h.isCompact_tube (δ := ρ) (r := ρ) (by linarith) (by linarith)
    have ct := continuous_tm.comp h.cont
    have cr := continuous_rd.comp h.cont
    by_cases hE : ∃ s₂ ∈ I, s₂ ≤ s₁ ∧ (c s₂ : X) ∉ E.target
    · obtain ⟨s₂, hs₂, h12, h2E⟩ := hE
      have hneg := H.tt_neg h h2E ((((hGm _).1 (c s₂).2).resolve_left fun h1 => h2E h1.1).2)
      refine ⟨{z | |tm (V z)| ≤ ρ ∧ rd (V z) ≤ ρ} ∩ {z | rd (V z) ≤ -tm (V z) ∧ tm (V z) ≤ tt V K (c s₂)}, hcomp.inter_right ((isClosed_le cr ct.neg).inter (isClosed_le ct continuous_const)), ?_,
        s₂, hs₂, fun s hs hss => ?_⟩
      · rintro z ⟨h1, h2, h3⟩
        have hz := hbox h1
        have e1 : tt V K (K z) = tm (V z) := by rw [tt, K.left_inv hz]
        have e2 : rr V K (K z) = rd (V z) := by rw [rr, K.left_inv hz]
        rw [K1]
        refine ⟨hz, (hGm _).2 (Or.inr ⟨H.notMem_iff'.2 ⟨K.map_source hz, by rw [e1, e2]; exact h2⟩, fun e => ?_⟩)⟩
        rw [e, (H.mem_K_p₀ h).2.1] at e1
        rw [← e1] at h3; linarith
      · obtain ⟨k1, k2, k3⟩ := hmem s hs (hss.trans h12)
        obtain ⟨k4, k5⟩ := H.tm_lt h hB hB' (hle _ _ (hc.le_of_le hs hs₂ hss)) h2E
        refine ⟨⟨⟨k2, k3⟩, (H.notMem_iff'.1 k4).2, ?_⟩, k1⟩
        rcases k5 with e | e
        · show tt V K (c s) ≤ _; rw [e]
        · exact le_of_lt e
    · push Not at hE
      have hk : τ (E.symm (c s₁)) < 0 := (((hGm _).1 (c s₁).2).resolve_right fun h1 => h1.1 (hE s₁ hs₁ le_rfl)).2
      set k := τ (E.symm (c s₁)) with hkdef
      obtain ⟨ε, hε, hεp⟩ : ∃ ε > 0, ∀ y ∈ E.target, y ∈ K.target → max |tt V K y| (rr V K y) < ε → k < τ (E.symm y) := by
        have h1 : ContinuousAt (fun w => τ (ψ.symm w)) (0, apex) := hτ.cont.continuousAt.comp (ψ.continuousAt_symm (by rw [← H.centre]; exact ψ.map_source H.chart))
        have h2 : k < τ (ψ.symm (0, apex)) := by rw [← H.centre, ψ.left_inv H.chart, H.zero]; exact hk
        obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (h1.eventually (lt_mem_nhds h2))
        refine ⟨ε, hε, fun y hy hyK h3 => ?_⟩
        obtain ⟨k1, k2, k3⟩ := H.coords h (E.map_target hy) (by rw [E.right_inv hy]; exact hyK)
        rw [E.right_inv hy] at k2 k3
        have h4 := hb (show ψ (E.symm y) ∈ Metric.ball _ ε by rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex, k2, k3]; exact h3)
        have h4 : k < τ (ψ.symm (ψ (E.symm y))) := h4
        rwa [ψ.left_inv k1] at h4
      have hopen : IsOpen (E.target ∩ E.symm ⁻¹' (τ ⁻¹' Ioi k)) := E.isOpen_inter_preimage_symm (isOpen_Ioi.preimage hτ.cont)
      refine ⟨({z | |tm (V z)| ≤ ρ ∧ rd (V z) ≤ ρ} ∩ K ⁻¹' (E.target ∩ E.symm ⁻¹' (τ ⁻¹' Ioi k))ᶜ) ∩ {z | ε ≤ max |tm (V z)| (rd (V z))}, ?_, ?_, s₁, hs₁, fun s hs hss => ?_⟩
      · exact (hcomp.of_isClosed_subset ((K.continuousOn.mono hbox).preimage_isClosed_of_isClosed hcomp.isClosed hopen.isClosed_compl) inter_subset_left).inter_right
          (isClosed_le continuous_const (ct.abs.max cr))
      · rintro z ⟨⟨h1, h2⟩, h3⟩
        have hz := hbox h1
        rw [K1]
        refine ⟨hz, (hGm _).2 ?_⟩
        by_cases h4 : K z ∈ E.target
        · refine Or.inl ⟨h4, ?_⟩
          have h5 : ¬ k < τ (E.symm (K z)) := fun h5 => h2 ⟨h4, h5⟩
          exact (not_lt.1 h5).trans_lt hk
        · refine Or.inr ⟨h4, fun e => ?_⟩
          have e1 : tt V K (K z) = tm (V z) := by rw [tt, K.left_inv hz]
          have e2 : rr V K (K z) = rd (V z) := by rw [rr, K.left_inv hz]
          rw [e, (H.mem_K_p₀ h).2.1] at e1
          rw [e, (H.mem_K_p₀ h).2.2] at e2
          have h3 : ε ≤ max |tm (V z)| (rd (V z)) := h3
          rw [← e1, ← e2, abs_zero, max_self] at h3
          linarith
      · obtain ⟨k1, k2, k3⟩ := hmem s hs hss
        have hsE := hE s hs hss
        have h5 : τ (E.symm (c s)) ≤ k := by
          obtain ⟨-, h6⟩ := le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) (hle _ _ (hc.le_of_le hs hs₁ hss)) hsE
          by_cases e : E.symm (c s) = E.symm (c s₁)
          · rw [e]
          · exact (hτ.strict _ _ h6 e).le
        refine ⟨⟨⟨⟨k2, k3⟩, ?_⟩, ?_⟩, k1⟩
        · rw [mem_preimage, K.right_inv k1]; exact fun h6 => absurd h5 (not_le.2 h6.2)
        · by_contra hn
          exact absurd (hεp _ hsE k1 (not_le.1 hn)) (not_lt.2 h5)
  obtain ⟨s₂, hs₂, hQm⟩ := hQm
  refine extensible_tube hGp hD hcaus h hB hB' K5 hK'tm hc hQ hQK hs₂ (Or.inl fun s hs hss => ?_)
  obtain ⟨h1, h2⟩ := hQm s hs hss
  exact ⟨K.symm (c s), h1, Subtype.ext ((K2 _ (hQK h1)).trans (K.right_inv h2))⟩

include Z in
/-- **Every inextensible causal curve of the part before `p₀` meets the surface.** -/
theorem meets [T2Space X] {G : Opens X} (hG : (G : Set X) = bef τ E p₀) (hGp : (A.restrictOpens G).IsParticleStructure) {D : Causal.Causality G}
    (hD : D.toPrecausality = (A.restrictOpens G).precausality) (hcaus : D.IsCausal) (hle : ∀ x y : G, D.le ⊤ x y → (leCausality A).le ⊤ (x : X) y) {I : Set ℝ} {c' : ℝ → G}
    (hc : D.Inextensible ⊤ I c') : ∃ s ∈ I, (c' s : X) ∈ Fc τ E V K ρ b c 0 \ Fo τ E V K ρ b c 0 := by
  obtain ⟨hδ, hδr, hr⟩ := H.small
  obtain ⟨hρ, hρδ, hb, hbρ, hc0⟩ := Z.pos
  have hGm : ∀ y, y ∈ G ↔ y ∈ bef τ E p₀ := fun y => by rw [← hG]; exact Iff.rfl
  obtain ⟨s₁, hs₁⟩ := hc.1.nonempty
  obtain ⟨hc1, hc2⟩ := hc
  haveI : Nonempty G := ⟨c' s₁⟩
  obtain ⟨K', K1, K2, K3, K4, K5⟩ := exists_in H.isoK G inferInstance
  obtain ⟨E', E1, E2, E3, E4, E5⟩ := exists_in H.iso G inferInstance
  have hK'tm : ∀ z ∈ K'.source, |tm (V z)| < Real.pi / 2 := fun z hz => by
    rw [K1, H.sourceK] at hz; exact hz.1.1.trans (by linarith)
  have hcL := (curveIn_iff hD).1 hc1
  have hcausL : (leCausality (A.restrictOpens G)).IsCausal := fun x y h1 h2 => hcaus ((le_iff_of_toPrecausality hD ⊤ x y).2 h1) ((le_iff_of_toPrecausality hD ⊤ y x).2 h2)
  have hordX : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → (leCausality A).le ⊤ (c' s : X) (c' s') := fun s hs s' hs' h1 => hle _ _ (hc1.le_of_le hs hs' h1)
  have hEmono : ∀ s ∈ I, ∀ s' ∈ I, s ≤ s' → (c' s : X) ∈ E.target → (c' s' : X) ∈ E.target := fun s hs s' hs' h1 h2 =>
    (le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) (hordX s hs s' hs' h1) h2).1
  by_contra hno
  push Not at hno
  have hcl : IsClosed (Fc τ E V K ρ b c 0) := H.isClosed_Fc h hτ hρδ (fun w h1 h2 h3 => by have := Z.cone w h1 h2 h3; linarith) fun x h1 h2 => (Z.past x h1 (by linarith)).2
  have hpre : IsPreconnected ((fun s => (c' s : X)) '' I) := by
    have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∃ t ⊆ (fun s => (c' s : X)) '' I, (c' a : X) ∈ t ∧ (c' b : X) ∈ t ∧ IsPreconnected t := fun a ha b hb hab =>
      ⟨(fun s => (c' s : X)) '' Icc a b, image_mono (hc1.ordConnected.out ha hb), mem_image_of_mem _ (left_mem_Icc.2 hab), mem_image_of_mem _ (right_mem_Icc.2 hab),
        isPreconnected_Icc.image _ (continuous_subtype_val.comp_continuousOn (Causal.CurveOn.continuousOn D.isRelFamily_le (hc1.curve a ha b hb)))⟩
    refine isPreconnected_of_forall_pair ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases le_total a b with hab | hab
    · exact key a ha b hb hab
    · obtain ⟨t, h1, h2, h3, h4⟩ := key b hb a ha hab
      exact ⟨t, h1, h3, h2, h4⟩
  have hsub : (fun s => (c' s : X)) '' I ⊆ Fo τ E V K ρ b c 0 ∪ (Fc τ E V K ρ b c 0)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases h1 : (c' s : X) ∈ Fc τ E V K ρ b c 0
    · exact Or.inl (by by_contra h2; exact hno s hs ⟨h1, h2⟩)
    · exact Or.inr h1
  rcases hpre.subset_or_subset (isOpen_Fo h hτ.cont) hcl.isOpen_compl (disjoint_compl_right.mono_left Fo_subset_Fc) hsub with h1 | h1
  · -- the curve is after the surface: it goes on in the past
    have hin : ∀ s ∈ I, (c' s : X) ∈ Fo τ E V K ρ b c 0 := fun s hs => h1 (mem_image_of_mem _ hs)
    by_cases ha : ∃ s₀ ∈ I, (c' s₀ : X) ∉ aft τ E c
    · obtain ⟨s₀, hs₀, h2⟩ := ha
      refine hc2 (H.extensible_tail h hB hB' hτ hρδ hG hGp hD hcaus hle hc1 hs₀ fun s hs hss => ?_)
      have h3 := (hin s hs).resolve_left fun h3 => h2 (H.aft_future h hτ h3 (hordX s hs s₀ hs₀ hss))
      exact ⟨h3.1, h3.2.1.le, h3.2.2.1.le⟩
    push Not at ha
    obtain ⟨γ, k, g1, g2, g3, g4, g5, g6, g7⟩ := past_end hτ E5 (m := -c) hcausL hcL fun s hs => ⟨(E4 _).2 (ha s hs).1, by rw [E3]; exact (show -c < τ (E.symm (c' s)) from (ha s hs).2).le⟩
    have hneg : ∀ s ∈ I, τ (E.symm (c' s)) < 0 := fun s hs => (((hGm _).1 (c' s).2).resolve_right fun h2 => h2.1 (ha s hs).1).2
    have hk0 : k < 0 := (g5 s₁ hs₁).trans_lt (by rw [E3]; exact hneg s₁ hs₁)
    by_cases hkE : γ k ∈ E.source
    · refine hc2 ((extensible_iff hD).2 (g7 ?_))
      rw [E1]
      exact ⟨hkE, (hGm _).2 (Or.inl ⟨E.map_source hkE, by show τ (E.symm (E (γ k))) < 0; rw [E.left_inv hkE, g2]; exact hk0⟩)⟩
    · have hkp : C.le ⊤ (γ k) p := by by_contra h2; exact hkE ((H.source _).2 h2)
      obtain ⟨q1, q2, q3⟩ := Z.past _ hkp (by rw [g2]; linarith)
      have hO : IsOpen (ψ.source ∩ ψ ⁻¹' {w : ParticleSpace θ | |w.1| < ρ ∧ rad w.2 < ρ}) := ψ.isOpen_inter_preimage
        ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
      obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (hO.preimage g1.continuous) k ⟨q1, q2, q3⟩
      obtain ⟨s₂, hs₂, g8⟩ := g6 d hd
      refine hc2 (H.extensible_tail h hB hB' hτ hρδ hG hGp hD hcaus hle hc1 hs₂ fun s hs hss => ?_)
      have g9 := g8 s hs hss
      have g10 := g5 s hs
      obtain ⟨q4, q5, q6⟩ : γ (τ (E'.symm (c' s))) ∈ ψ.source ∩ ψ ⁻¹' {w : ParticleSpace θ | |w.1| < ρ ∧ rad w.2 < ρ} := hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [← g3 s hs, E3] at q4 q5 q6
      have hsE := (ha s hs).1
      have hsK := H.glue₂ _ (E.map_target hsE) q4 (q5.trans hρδ) ((q6.trans hρδ).trans hδr)
      obtain ⟨-, k2, k3⟩ := H.coords h (E.map_target hsE) hsK
      rw [E.right_inv hsE] at hsK k2 k3
      exact ⟨hsK, by rw [← k2]; exact q5.le, by rw [← k3]; exact q6.le⟩
  · -- the curve is before the surface: it goes on in the future
    have hin : ∀ s ∈ I, (c' s : X) ∉ Fc τ E V K ρ b c 0 := fun s hs => h1 (mem_image_of_mem _ hs)
    by_cases ha : ∃ s₀ ∈ I, (c' s₀ : X) ∈ E.target
    · obtain ⟨s₀, hs₀, h2⟩ := ha
      refine hc2 ((extensible_iff hD).2 (extensible_low hτ E5 (m := -c) (m' := 0) (by linarith) (fun x hx y hxy hy => ?_) hcausL hcL hs₀ fun s hs hss => ?_))
      · rw [E1] at hx ⊢
        have h3 := H.future x hx.1 y hxy
        exact ⟨h3, (hGm _).2 (Or.inl ⟨E.map_source h3, by show τ (E.symm (E y)) < 0; rw [E.left_inv h3]; exact hy⟩)⟩
      · have h3 := hEmono s₀ hs₀ s hs hss h2
        refine ⟨(E4 _).2 h3, ?_⟩
        rw [E3]
        by_contra hn
        exact hin s hs (Or.inl ⟨h3, (not_le.1 hn).le⟩)
    push Not at ha
    have hε : 0 < b / (2 + b) := by positivity
    have hεb : (2 + b) * (b / (2 + b)) = b := by field_simp
    have hbd : ∀ s ∈ I, tt V K (c' s) ≤ -(b / (2 + b)) := fun s hs => by
      by_contra hn
      push Not at hn
      obtain ⟨k1, k2⟩ := H.notMem_iff'.1 (ha s hs)
      have k3 := rr_nonneg (V := V) (K := K) (c' s : X)
      have k4 : b / (2 + b) ≤ ρ := by
        have : b / (2 + b) ≤ b := div_le_self hb.le (by linarith)
        linarith
      refine hin s hs (Or.inr ⟨k1, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, le_min ?_ ?_⟩) <;> nlinarith
    have hte : ∀ {z}, z ∈ K.source → tt V K (K z) = tm (V z) ∧ rr V K (K z) = rd (V z) := fun hz => by rw [tt, rr, K.left_inv hz]; exact ⟨rfl, rfl⟩
    have h1δ := (abs_lt.1 (H.tube' (H.notMem_iff'.1 (ha s₁ hs₁)).1).1).1
    have ct := continuous_tm.comp h.cont
    have cr := continuous_rd.comp h.cont
    refine hc2 (extensible_tube hGp hD hcaus h hB hB' K5 hK'tm hc1
      (Q := {z | |tm (V z)| ≤ -tt V K (c' s₁) ∧ rd (V z) ≤ -tt V K (c' s₁)} ∩ {z | tm (V z) ≤ -(b / (2 + b)) ∧ rd (V z) ≤ -tm (V z)})
      ((h.isCompact_tube (by linarith) (by linarith)).inter_right ((isClosed_le ct continuous_const).inter (isClosed_le cr ct.neg))) ?_ hs₁ (Or.inr fun s hs hss => ?_))
    · rintro z ⟨⟨k1, k2⟩, k3, k4⟩
      have hz : z ∈ K.source := by rw [H.sourceK]; exact ⟨k1.trans_lt (by linarith), k2.trans_lt (by linarith)⟩
      obtain ⟨e1, e2⟩ := hte hz
      rw [K1]
      refine ⟨hz, (hGm _).2 (Or.inr ⟨H.notMem_iff'.2 ⟨K.map_source hz, by rw [e1, e2]; exact k4⟩, fun e => ?_⟩)⟩
      rw [e, (H.mem_K_p₀ h).2.1] at e1
      rw [← e1] at k3; linarith
    · obtain ⟨k1, k2⟩ := H.notMem_iff'.1 (ha s hs)
      have k3 : tt V K (c' s₁) ≤ tt V K (c' s) := by
        rcases (H.tm_lt h hB hB' (hordX s₁ hs₁ s hs hss) (ha s hs)).2 with e | e
        · rw [e]
        · exact le_of_lt e
      have k4 := hbd s hs
      have hzQ : K.symm (c' s) ∈ {z | |tm (V z)| ≤ -tt V K (c' s₁) ∧ rd (V z) ≤ -tt V K (c' s₁)} ∩ {z | tm (V z) ≤ -(b / (2 + b)) ∧ rd (V z) ≤ -tm (V z)} :=
        ⟨⟨abs_le.2 ⟨by show - -tt V K (c' s₁) ≤ tt V K (c' s); linarith, by show tt V K (c' s) ≤ _; linarith⟩, by show rr V K (c' s) ≤ _; linarith⟩, k4, k2⟩
      refine ⟨K.symm (c' s), hzQ, Subtype.ext ((K2 _ ?_).trans (K.right_inv k1))⟩
      rw [K1]
      exact ⟨K.map_target k1, by rw [mem_preimage, K.right_inv k1]; exact (c' s).2⟩

/-- **Every inextensible causal curve of `X` has a point before `p₀`.** One that has none is at `p₀` or in `N₀` after `τ = 0`; it goes on in the past, before `p₀` if it tends to `p` in `M₁`. -/
theorem meets_bef [T2Space X] {I : Set ℝ} {c' : ℝ → X} (hc : (leCausality A).Inextensible ⊤ I c') : ∃ s ∈ I, c' s ∈ bef τ E p₀ := by
  have hcaus := H.isCausal h hB hB' hτ
  obtain ⟨hc1, hc2⟩ := hc
  by_contra hno
  push Not at hno
  have hin : ∀ s ∈ I, c' s = p₀ ∨ (c' s ∈ E.target ∧ 0 ≤ τ (E.symm (c' s))) := fun s hs => by
    by_cases hE : c' s ∈ E.target
    · exact Or.inr ⟨hE, by by_contra hn; exact hno s hs (Or.inl ⟨hE, not_le.1 hn⟩)⟩
    · exact Or.inl (by by_contra hn; exact hno s hs (Or.inr ⟨hE, hn⟩))
  -- a point before `p₀`
  obtain ⟨q, hq, hqne⟩ : ∃ q, (leCausality A).le ⊤ q p₀ ∧ q ≠ p₀ := by
    have hO : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
    have hoK := H.vertex_mem h hO
    have hKo := H.vertex _ hO
    obtain ⟨γ, hγ, h1, h0, h2⟩ := exists_curve_to_vertex h hB hB' K.open_source hO hoK
    refine ⟨K (γ 0), (CollisionCauchy.le_iff (by norm_num)).2 ⟨K ∘ γ, H.isoK.isCurve (isKInvariant_kle _) hγ h2, fun _ _ => trivial, rfl, ?_⟩, fun e => h0 ?_⟩
    · show K (γ 1) = p₀
      rw [h1, hKo]
    · rw [← hKo] at e
      rw [K.injOn (h2 0 ⟨le_rfl, zero_le_one⟩) hoK e]; exact hO
  by_cases hv : ∃ s₀ ∈ I, c' s₀ = p₀
  · obtain ⟨s₀, hs₀, h0⟩ := hv
    refine hc2 (GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc1 hq hqne fun N hN => ⟨s₀, hs₀, fun s hs hss => ?_⟩)
    have h1 : c' s = p₀ := (hin s hs).resolve_right fun h1 => H.p₀_notMem h
      (h0 ▸ (le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) (hc1.le_of_le hs hs₀ hss) h1.1).1)
    rw [h1]; exact (leCausality A).le_refl hN
  push Not at hv
  have hin' : ∀ s ∈ I, c' s ∈ E.target ∧ 0 ≤ τ (E.symm (c' s)) := fun s hs => (hin s hs).resolve_left (hv s hs)
  obtain ⟨γ, k, g1, g2, g3, g4, g5, g6, g7⟩ := past_end hτ H.iso hcaus hc1 hin'
  by_cases hkE : γ k ∈ E.source
  · exact hc2 (g7 hkE)
  have hkp : C.le ⊤ (γ k) p := by by_contra h2; exact hkE ((H.source _).2 h2)
  have hkp' : γ k = p := by
    by_contra hne
    have := hτ.strict _ _ hkp hne
    rw [g2, H.zero] at this; linarith
  refine hc2 (GX.CauchyTrap.extensible_of_le_past causallyArcConnected hcaus hc1 hq hqne
    (le_of_tendsto_start (by norm_num) H.interaction hc1 (fun b hb => ?_) fun N hN => ?_))
  · -- the first point would be `p`
    have h1 : τ (E.symm (c' b)) = k := le_antisymm (le_of_forall_pos_lt_add fun ε hε => by
      obtain ⟨s₁, hs₁, h2⟩ := g6 ε hε; exact h2 b hb.1 (hb.2 hs₁)) (g5 b hb.1)
    have h2 := g3 b hb.1
    rw [h1] at h2
    exact hkE (h2 ▸ E.map_target (hin' b hb.1).1)
  · have h1 := H.tendsto_p₀ h (N.isOpen.mem_nhds hN)
    rw [mem_map, mem_nhdsWithin] at h1
    obtain ⟨O, hO, hpO, h2⟩ := h1
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 (hO.preimage g1.continuous) k (by rw [mem_preimage, hkp']; exact hpO)
    obtain ⟨s₁, hs₁, h3⟩ := g6 d hd
    refine ⟨s₁, hs₁, fun s hs hss => ?_⟩
    have h4 := h3 s hs hss
    have h5 := g5 s hs
    have h6 : γ (τ (E.symm (c' s))) ∈ O := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [← g3 s hs] at h6
    have h7 : E (E.symm (c' s)) ∈ N := h2 ⟨h6, E.map_target (hin' s hs).1⟩
    rwa [E.right_inv (hin' s hs).1] at h7

include Z in
/-- **A Cauchy surface before the interaction** (l.2775–2777). It is in the part before `p₀`; it is compact if the slabs of `τ` are. -/
theorem exists_before [T2Space X] [SecondCountableTopology X] (hX : IsOneInteractionSpacetime A p₀) :
    ∃ S₁ : Set X, IsCauchySurfaceV A S₁ ∧ S₁ ⊆ bef τ E p₀ ∧ (IsCompact {x | -(2 * c) ≤ τ x ∧ τ x ≤ 0} → IsCompact S₁) := by
  obtain ⟨hρ, hρδ, hb, hbρ, hc⟩ := Z.pos
  obtain ⟨hδ, hδr, hr⟩ := H.small
  let G : Opens X := ⟨bef τ E p₀, H.isOpen_bef h hτ⟩
  have hGm : ∀ y, y ∈ G ↔ y ∈ bef τ E p₀ := fun y => Iff.rfl
  have hGp : (A.restrictOpens G).IsParticleStructure := fun x hx => by
    have hne : (x : X) ≠ p₀ := fun e => by
      rcases x.2 with h1 | h1
      · exact H.p₀_notMem h (e ▸ h1.1)
      · exact h1.2 e
    obtain ⟨L, _, Γ, Δ, k1, k2⟩ := hX.particles x hx hne
    exact ⟨L, _, Γ, Δ, k1.restrictOpens, k2⟩
  set D := (A.restrictOpens G).adsParticleCausality hGp with hDdef
  have hD : D.toPrecausality = (A.restrictOpens G).precausality := (A.restrictOpens G).adsParticleCausality_toPrecausality hGp
  have hle : ∀ x y : G, D.le ⊤ x y → (leCausality A).le ⊤ (x : X) y := fun x y => le_val hGp
  have hcX := H.isCausal h hB hB' hτ
  have hcaus : D.IsCausal := fun x y h1 h2 => Subtype.ext (hcX (hle _ _ h1) (hle _ _ h2))
  let S : Set G := {g | (g : X) ∈ Fc τ E V K ρ b c 0 \ Fo τ E V K ρ b c 0}
  have hac : ∀ x ∈ S, ∀ y ∈ S, D.le ⊤ x y → x = y := fun x hx y hy hxy => by
    by_contra hne
    exact hy.2 (H.mem_Fo h hB hB' hτ Z hx.1 (hle _ _ hxy) fun e => hne (Subtype.ext e))
  have hach : D.IsAchronal S := fun x hx y hy hxy => by
    have e := hac x hx y hy (D.le_of_lt hxy)
    subst e
    exact irrefl_of_particles hGp hD hcaus x hxy
  have hS : D.IsCauchySurface S := fun I c' hc' => by
    obtain ⟨t, ht, h0⟩ := H.meets h hB hB' hτ Z rfl hGp hD hcaus hle hc'
    refine ⟨c' t, ⟨mem_image_of_mem c' ht, h0⟩, ?_⟩
    rintro _ ⟨⟨u, hu, rfl⟩, hu0⟩
    rcases le_total u t with h1 | h1
    · exact hac _ hu0 _ h0 (hc'.1.le_of_le hu ht h1)
    · exact (hac _ h0 _ hu0 (hc'.1.le_of_le ht hu h1)).symm
  -- a smooth one near it
  have hcl2 : IsClosed (Fc τ E V K ρ b (c / 2) (b / 2)) :=
    H.isClosed_Fc h hτ hρδ (fun w h1 h2 h3 => (Z.cone w h1 h2 (by linarith)).le) fun x h1 h2 => (Z.past x h1 (by linarith)).2
  let O : Set G := {g | (g : X) ∉ Fc τ E V K ρ b (c / 2) (b / 2) ∧ (g : X) ∈ Fo τ E V K ρ b (2 * c) (-(b / 2))}
  have hO : IsOpen O := (hcl2.isOpen_compl.preimage continuous_subtype_val).inter ((isOpen_Fo h hτ.cont).preimage continuous_subtype_val)
  have hSO : S ⊆ O := by
    rintro g ⟨h1, h2⟩
    have hna : (g : X) ∉ aft τ E c := fun h3 => h2 (Or.inl h3)
    have hrim : ∀ (hK : (g : X) ∈ K.target) (_ : |tt V K (g : X)| ≤ ρ) (_ : rr V K (g : X) ≤ ρ) (_ : 0 ≤ hh b (tt V K (g : X)) (rr V K (g : X))), |tt V K (g : X)| < ρ ∧ rr V K (g : X) < ρ :=
      fun hK k1 k2 k3 => H.rim h hτ Z hK k1 k2 k3 hna
    constructor
    · rintro (⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩)
      · have k2 : -(c / 2) ≤ τ (E.symm g) := k2
        exact hna ⟨k1, show -c < τ (E.symm g) by linarith⟩
      · obtain ⟨k5, k6⟩ := hrim k1 k2 k3 (by linarith)
        exact h2 (Or.inr ⟨k1, k5, k6, by linarith⟩)
    · rcases h1 with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩
      · have k2 : -c ≤ τ (E.symm g) := k2
        exact Or.inl ⟨k1, show -(2 * c) < τ (E.symm g) by linarith⟩
      · obtain ⟨k5, k6⟩ := hrim k1 k2 k3 k4
        exact Or.inr ⟨k1, k5, k6, by linarith⟩
  obtain ⟨Φ, h1, h2, -⟩ := exists_isSmoothCauchySurfaceFor hGp hD hach hS hO hSO
  set S' : Set G := Φ '' S with hS'def
  have hS' : IsCauchySurfaceV (A.restrictOpens G) S' := (isCauchySurfaceV_iff (by norm_num) hGp.not_isInteraction hD).2 h1.1
  -- it is closed in `X`
  have hcl : IsClosed (Subtype.val '' S' : Set X) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have h3 : x ∉ Fo τ E V K ρ b (c / 2) (b / 2) := fun h3 => by
      obtain ⟨_, h4, g, hg, rfl⟩ := mem_closure_iff.1 hx _ (isOpen_Fo h hτ.cont) h3
      refine (h2 hg).1 ?_
      rcases h4 with ⟨k1, k2⟩ | ⟨k1, k2, k3, k4⟩
      · exact Or.inl ⟨k1, (show -(c / 2) < τ (E.symm g) from k2).le⟩
      · exact Or.inr ⟨k1, k2.le, k3.le, k4.le⟩
    have hxG : x ∈ G := by
      by_cases hxE : x ∈ E.target
      · refine Or.inl ⟨hxE, ?_⟩
        have h4 : ¬ -(c / 2) < τ (E.symm x) := fun h4 => h3 (Or.inl ⟨hxE, h4⟩)
        show τ (E.symm x) < 0
        linarith [not_lt.1 h4]
      · exact Or.inr ⟨hxE, fun e => h3 (e ▸ H.p₀_mem_Fo h Z (by linarith))⟩
    have h4 : (⟨x, hxG⟩ : G) ∈ closure S' := by rw [closure_subtype]; exact hx
    rw [hS'.1.1.closure_eq] at h4
    exact ⟨_, h4, rfl⟩
  have hcurve : ∀ γ, A.IsCurveV (KLe (-1)) γ → γ 1 ∈ G → γ 0 ∈ G := fun γ hγ h3 =>
    H.bef_past h hB hB' hτ ((CollisionCauchy.le_iff (by norm_num)).2 ⟨γ, hγ.isCurve, fun _ _ => trivial, rfl, rfl⟩) h3
  have hmeet : ∀ I c', IsInextendibleFor (A.IsCurveV (KLe (-1))) I c' → ∃ s ∈ I, c' s ∈ G := fun I c' hc' => by
    have e : A.IsCurveV (KLe (-1)) = A.IsCurve (KLe (-1)) := funext fun γ => propext (H.isCurveV_iff h hB hB')
    rw [e] at hc'
    exact H.meets_bef h hB hB' hτ ((CollisionCauchy.inextensible_iff (by norm_num)).2 (isInextendibleFor_iff.1 hc'))
  haveI : Nonempty G := by
    have hO : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
    have hoK := H.vertex_mem h hO
    obtain ⟨γ, hγ, h1, h0, h2⟩ := exists_curve_to_vertex h hB hB' K.open_source hO hoK
    have h3 : (leCausality A).le ⊤ (K (γ 0)) p₀ := (CollisionCauchy.le_iff (by norm_num)).2 ⟨K ∘ γ, H.isoK.isCurve (isKInvariant_kle _) hγ h2, fun _ _ => trivial, rfl, by
      show K (γ 1) = p₀; rw [h1, H.vertex _ hO]⟩
    refine ⟨⟨K (γ 0), Or.inr ⟨fun h4 => H.p₀_notMem h (le_symm hτ.record H.iso (fun γ hγ h0 => H.stay h hγ h0) h3 h4).1, fun e => h0 ?_⟩⟩⟩
    rw [← H.vertex _ hO] at e
    rw [K.injOn (h2 0 ⟨le_rfl, zero_le_one⟩) hoK e]; exact hO
  refine ⟨Subtype.val '' S', isCauchySurfaceV_of_part true hGp hS' hcl hcurve hmeet, by rintro _ ⟨g, -, rfl⟩; exact g.2, fun hslab => ?_⟩
  -- compact
  let Bx : Set M₁ := ψ.source ∩ ψ ⁻¹' {w : ParticleSpace θ | |w.1| < ρ ∧ rad w.2 < ρ}
  have hBx : IsOpen Bx := ψ.isOpen_inter_preimage
    ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
  have hsrc : {x | -(2 * c) ≤ τ x ∧ τ x ≤ 0} \ Bx ⊆ E.source := fun x hx => by
    refine (H.source x).2 fun h3 => hx.2 ?_
    obtain ⟨k1, k2, k3⟩ := Z.past x h3 hx.1.1
    exact ⟨k1, k2, k3⟩
  have hK1 := (hslab.diff hBx).image_of_continuousOn (E.continuousOn.mono hsrc)
  have hK2 := H.isCompact_tube h (b := b) (m := -((2 + b) * ρ)) hρδ
  refine (hK1.union hK2).of_isClosed_subset hcl ?_
  have htube : ∀ y ∈ K.target, |tt V K y| ≤ ρ → rr V K y ≤ ρ → -((2 + b) * ρ) ≤ hh b (tt V K y) (rr V K y) := fun y _ k1 k2 => by
    have k3 := (abs_le.1 k1).1
    exact le_min (by nlinarith) (by nlinarith)
  rintro _ ⟨g, hg, rfl⟩
  rcases (h2 hg).2 with ⟨k1, k2⟩ | ⟨k1, k2, k3, -⟩
  · have k2 : -(2 * c) < τ (E.symm g) := k2
    have k3 : τ (E.symm g) < 0 := (g.2.resolve_right fun h3 => h3.1 k1).2
    by_cases hB' : E.symm (g : X) ∈ Bx
    · right
      obtain ⟨q1, q2, q3⟩ := hB'
      have hK := H.glue₂ _ (E.map_target k1) q1 (q2.trans hρδ) ((q3.trans hρδ).trans hδr)
      obtain ⟨-, e1, e2⟩ := H.coords h (E.map_target k1) hK
      rw [E.right_inv k1] at hK e1 e2
      have q2 : |tt V K (g : X)| ≤ ρ := by rw [← e1]; exact q2.le
      have q3 : rr V K (g : X) ≤ ρ := by rw [← e2]; exact q3.le
      exact ⟨hK, q2, q3, htube _ hK q2 q3⟩
    · exact Or.inl ⟨E.symm g, ⟨⟨k2.le, k3.le⟩, hB'⟩, E.right_inv k1⟩
  · exact Or.inr ⟨k1, k2.le, k3.le, htube _ k1 k2.le k3.le⟩

end IsWholeChart

end Surface

/-! ## 7. The assembly -/

section Assembly

/-- **A slab between two levels is compact**, if some Cauchy surface is. -/
theorem isCompact_slab {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {τ : M → ℝ}
    (hA : A.IsParticleStructure) (hτ : IsCauchyTime A C τ) (hl : ∀ t : ℝ, A.IsCauchySurfaceFor C (τ ⁻¹' {t})) {S₀ : Set M} (h₀ : A.IsCauchySurfaceFor C S₀) (hK : IsCompact S₀) (a b : ℝ) :
    IsCompact {x | a ≤ τ x ∧ τ x ≤ b} := by
  obtain ⟨T, F, -, -, hF, hlev⟩ := GX.ParticleSplitting.exists_splitting_of_isGloballyHyperbolicFor hA ⟨S₀, h₀⟩
  have h0 : IsCompact (T ⁻¹' {0} : Set M) := by
    have e : {x | (F x).2 = 0} = T ⁻¹' {0} := by ext x; simp [hF.time]
    rw [← e]; exact isCompact_of_isCauchySurfaceFor hA h₀ (hlev 0).1 hK
  haveI := isCompact_iff_compactSpace.1 h0
  have hc : Continuous fun x => (F x).2 := continuous_snd.comp F.continuous
  obtain ⟨α, hα⟩ := ((isCompact_of_isCauchySurfaceFor hA h₀ (hl a) hK).image hc).bddBelow
  obtain ⟨β, hβ⟩ := ((isCompact_of_isCauchySurfaceFor hA h₀ (hl b) hK).image hc).bddAbove
  have hQ : IsCompact (F ⁻¹' (univ ×ˢ Icc α β)) := F.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
  refine hQ.of_isClosed_subset ((isClosed_le continuous_const hτ.cont).inter (isClosed_le hτ.cont continuous_const)) fun x ⟨h1, h2⟩ => ?_
  have hγ := hF.inextensible (F x).1
  have hx : F.symm ((F x).1, (F x).2) = x := F.symm_apply_apply x
  have hmono : ∀ s t : ℝ, s ≤ t → τ (F.symm ((F x).1, s)) ≤ τ (F.symm ((F x).1, t)) ∧ (τ (F.symm ((F x).1, s)) = τ (F.symm ((F x).1, t)) → s = t) := fun s t hst => by
    have h3 := hγ.1.le_of_le (mem_univ s) (mem_univ t) hst
    by_cases e : F.symm ((F x).1, s) = F.symm ((F x).1, t)
    · exact ⟨by rw [e], fun _ => congrArg Prod.snd (F.symm.injective e)⟩
    · have := hτ.strict _ _ h3 e; exact ⟨this.le, fun h4 => absurd h4 this.ne⟩
  obtain ⟨_, ⟨⟨s, -, rfl⟩, hs⟩, -⟩ := hτ.cauchy a univ _ hγ
  obtain ⟨_, ⟨⟨t, -, rfl⟩, ht⟩, -⟩ := hτ.cauchy b univ _ hγ
  have hs : τ (F.symm ((F x).1, s)) = a := hs
  have ht : τ (F.symm ((F x).1, t)) = b := ht
  have h3 : α ≤ s := hα ⟨_, hs, by show (F (F.symm ((F x).1, s))).2 = s; rw [F.apply_symm_apply]⟩
  have h4 : t ≤ β := hβ ⟨_, ht, by show (F (F.symm ((F x).1, t))).2 = t; rw [F.apply_symm_apply]⟩
  refine ⟨mem_univ _, ?_, ?_⟩
  · refine h3.trans (le_of_not_gt fun h5 => ?_)
    obtain ⟨k1, k2⟩ := hmono _ _ h5.le
    rw [hx, hs] at k1 k2
    exact h5.ne (k2 (le_antisymm k1 h1))
  · refine le_trans (le_of_not_gt fun h5 => ?_) h4
    obtain ⟨k1, k2⟩ := hmono _ _ h5.le
    rw [hx, ht] at k1 k2
    exact h5.ne (k2 (le_antisymm k1 h2))

/-- A point of the closed future cone is after `p` (`GX.CollisionGlue.le_of_cone` for the other direction of time). -/
theorem le_of_cone_future {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {δ : ℝ}
    (hC : C.toPrecausality = A.precausality) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex))
    (ht : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ⊆ ψ.target) {w : ParticleSpace θ} (h1 : w.1 ≤ δ) (h2 : rad w.2 ≤ w.1) : C.le ⊤ p (ψ.symm w) := by
  obtain ⟨t, y⟩ := w
  change t ≤ δ at h1
  change rad y ≤ t at h2
  have hr0 := rad_nonneg y
  have hpe : ψ.symm (0, apex) = p := by rw [← h0, ψ.left_inv hp]
  rcases (show 0 ≤ t by linarith).eq_or_lt with e | ht0
  · subst e
    have : y = apex := rad_eq_zero.1 (le_antisymm h2 hr0)
    subst this
    rw [hpe]; exact C.le_refl trivial
  obtain ⟨g, g0, g1, g2, g3⟩ := exists_radial y
  have hmem : ∀ s ∈ Icc 0 t, 1 - s / t ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by have : s / t ≤ 1 := (div_le_one ht0).2 hs.2
        linarith, by have := div_nonneg hs.1 ht0.le; linarith⟩
  have hLip : Causal.LipOn (rad y / t) (fun s => g (1 - s / t)) 0 t := fun s hs s' hs' => by
    show dist (g _) (g _) ≤ _
    rw [g2 _ (hmem s hs) _ (hmem s' hs'), show 1 - s / t - (1 - s' / t) = -((s - s') / t) by ring, abs_neg, abs_div, abs_of_pos ht0]
    exact le_of_eq (by ring)
  obtain ⟨c1, -⟩ := ParticleChart.isCurve_particleGraph (θ := θ) (by rw [div_le_one ht0]; exact h2 : rad y / t ≤ 1) ht0 hLip
  have htgt : ∀ u ∈ Icc (0 : ℝ) 1, (0 + (t - 0) * u, g (1 - (0 + (t - 0) * u) / t)) ∈ ψ.target := fun u hu => by
    have e : 0 + (t - 0) * u ∈ Icc 0 t := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ht ⟨abs_le.2 ⟨by linarith [e.1], by linarith [e.2]⟩, ?_⟩
    show rad (g _) ≤ δ
    rw [g3 _ (hmem _ e)]
    have := (hmem _ e).1
    nlinarith
  refine (le_iff_of_toPrecausality hC _ _ _).2 (.single ⟨_, hψ.symm.isCurve (isKInvariant_kle _) c1 htgt, fun _ _ => trivial, ?_, ?_⟩)
  · show ψ.symm (0 + (t - 0) * 0, g (1 - (0 + (t - 0) * 0) / t)) = p
    rw [mul_zero, add_zero, zero_div, sub_zero, g1, hpe]
  · show ψ.symm (0 + (t - 0) * 1, g (1 - (0 + (t - 0) * 1) / t)) = ψ.symm (t, y)
    rw [mul_one, zero_add, sub_zero, div_self ht0.ne', sub_self, g0]

/-- **What `M₂` has**: with `GX.CollisionCauchy.AreTwoExtensions`, a Cauchy surface `S₁` of `M₂` before the interaction `p₀`; and `S` is after it. -/
structure HasSurfaceBefore {M₁ M₂ : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] (S : Set M₁) (N₀ : Opens M₁) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂) (S₁ : Set M₂) : Prop where
  cauchy : IsCauchySurfaceV A₂ S₁
  before : ∀ x, A₂.IsInteraction x → x ∉ reached false A₂ S₁
  after : ∀ x, A₂.IsInteraction x → x ∉ reached true A₂ (e '' (Subtype.val ⁻¹' S))

/-- **`GX.CollisionCauchy.exists_two_extensions`, with a Cauchy surface of `M₂` before the interaction.** `M₁` is a Hausdorff, second countable, globally hyperbolic particle structure at κ = −1, `p` a
point of a particle of cone angle `< 2π`. Here the common part `N₀` is all of `M₁ ∖ J⁻(p)`, and `M₂` is `N₀` with the past cone of `p₀` in the tube. If `M₁` has a compact Cauchy surface (l.2578), `S` and `S₁` are compact. -/
theorem exists_two_extensions_before {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (S : Set M₁) (N₀ : Opens M₁) (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂) (S₁ : Set M₂),
      (∀ x, x ∈ N₀ ↔ ¬ C.le ⊤ x p) ∧ p₀ ∉ range e ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧ HasSurfaceBefore S N₀ A₂ e p₀ S₁ ∧
      (∀ S₀, A₁.IsCauchySurfaceFor C S₀ → IsCompact S₀ → IsCompact S ∧ IsCompact S₁) ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : M₁ → M₃) (j₂ : M₂ → M₃), A₁.IsIsometricEmbedding A₃ j₁ ∧ A₂.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ Subtype.val = j₂ ∘ e := by
  haveI hθ0 : Fact (0 < Γ.coneAngle) := ⟨Γ.coneAngle_pos_of_timelike hQ⟩
  have h0 : 0 < Γ.coneAngle := hθ0.out
  obtain ⟨T, hT⟩ := HSTriangle.exists_angle (Γ.coneAngle / 2) (by linarith) (by linarith)
  obtain ⟨B, hB, hB'⟩ := T.interaction.1
  obtain ⟨τ, ψ₁, J, V, r₀, a1, a2, a3, a4, a5, a6, a7, h, a9, a10, a11⟩ :=
    exists_collision_of_globallyHyperbolic (θ := Γ.coneAngle) hA hG hv hQ rfl (T := T) (B := B) (by rw [hT]; ring) hB hB' univ_mem
  obtain ⟨hroom, -, Sm, Sp, Mo, Uo, No, Co, c1, -, -, c4, c5, -, c7, -, c9, -, c11, -, hNMo, hNUo, Mt, _, Ao, io, ko, po, -, -, -, Do⟩ :=
    a11 (r₀ / 2) r₀ (by linarith) (by linarith) le_rfl
  have hC : C.toPrecausality = A₁.precausality := (a3 1).1.1
  have hτ : IsCauchyTime A₁ C τ := ⟨hC, a1.1.continuous, a2, fun t => (a3 t).1.2.2.2.2.2⟩
  set δ := r₀ / 2 with hδ
  have hδ0 : 0 < δ := by linarith
  have hδr : δ < r₀ := by linarith
  have hS := (a3 1).1
  -- the common part, `M₁` less the past of `p`
  have hJm : IsClosed {x | C.le ⊤ x p} := by
    have h1 := (GX.CauchyReach.isClosed_Jplus_Jminus (hA.localInputs hC) ⟨hS.2.2.2.2.1, hS.2.2.2.2.2⟩ p).2
    convert h1 using 1
    ext x
    exact ⟨fun h2 => ⟨p, rfl, h2⟩, fun ⟨q, hq, h2⟩ => by rw [mem_singleton_iff.1 hq] at h2; exact h2⟩
  let N₀ : Opens M₁ := ⟨{x | C.le ⊤ x p}ᶜ, hJm.isOpen_compl⟩
  have hmem : ∀ x, x ∈ N₀ ↔ ¬ C.le ⊤ x p := fun x => Iff.rfl
  -- in the tube the past of `p` is the closed past cone
  have hcone : ∀ x ∈ particleTube ψ₁ 0 δ r₀, C.le ⊤ x p ↔ x ∈ pastCone ψ₁ δ r₀ := fun x hx => by
    rw [← c9]; exact ⟨fun h1 => ⟨c11 hx, p, rfl, h1⟩, fun ⟨_, q, hq, h1⟩ => by rw [mem_singleton_iff.1 hq] at h1; exact h1⟩
  let M' : Opens M₁ := N₀ ⊔ ⟨particleTube ψ₁ 0 δ r₀, isOpen_particleTube ψ₁ δ r₀⟩
  have hTM : particleTube ψ₁ 0 δ r₀ ⊆ M' := fun x hx => Or.inr hx
  have hNcone : (M' : Set M₁) \ pastCone ψ₁ δ r₀ = N₀ := by
    ext x
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact fun h3 => h2 ((hcone x h1).1 h3)
    · exact fun h1 => ⟨Or.inl h1, fun h2 => h1 ((hcone x h2.1).2 h2)⟩
  have hδπ : δ ≤ Real.pi / 2 := by linarith
  let U : Opens M₁ := ⟨(M' : Set M₁) \ kapCone ψ₁ J δ r₀, isOpen_diff_kapCone h hδπ (by rw [hNcone]; exact N₀.isOpen)⟩
  let C₀ : Opens (Susp Dbl) := ⟨piece V δ r₀, isOpen_piece h δ r₀⟩
  have hNU : N₀ ≤ U := fun x hx => by
    have h1 : x ∈ (M' : Set M₁) \ pastCone ψ₁ δ r₀ := by rw [hNcone]; exact hx
    exact ⟨h1.1, fun h2 => h1.2 (kapCone_subset h hδπ h2)⟩
  obtain ⟨M₂, _, A₂, i, k, p₀, H⟩ := exists_collision hA.isSingularAdSSpacetime hA a5 hB hB' h hδ0 a9 a10.le (fun w hw => hroom ⟨hw.1.le, hw.2.le⟩) hTM (U := U) rfl (C₀ := C₀) rfl
  haveI : T2Space M₂ := H.spacetime.spacetime.1.t2Space
  haveI : SecondCountableTopology M₂ := by
    haveI : SecondCountableTopology (Susp Dbl) := (suspHomeoR3 homeoSph2).secondCountableTopology
    let W : Bool → Set M₂ := fun b => if b then range i else range k
    haveI : ∀ b, SecondCountableTopology (W b) := fun b => by
      cases b
      · exact (H.emb₂.isOpenEmbedding.isEmbedding.toHomeomorph).symm.secondCountableTopology
      · exact (H.emb₁.isOpenEmbedding.isEmbedding.toHomeomorph).symm.secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := W) (fun b => ?_) (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
    · cases b
      exacts [H.emb₂.isOpenEmbedding.isOpen_range, H.emb₁.isOpenEmbedding.isOpen_range]
    · rcases (H.cover ▸ mem_univ x : x ∈ range i ∪ range k) with h1 | h1
      exacts [⟨true, h1⟩, ⟨false, h1⟩]
  have hOv : Susp.mk (HSTri.vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  have hOC : ∀ z ∈ (Susp.O : Set (Susp Dbl)), z ∈ C₀ := fun z hz => by
    show |tm (V z)| < δ ∧ rd (V z) < r₀
    rw [h.vertex _ hz, tm_zero, rd_zero, abs_zero]; exact ⟨hδ0, a9⟩
  haveI hC₀ne : Nonempty C₀ := ⟨⟨_, hOC _ hOv⟩⟩
  -- `p` is in the closure of the common part
  have hpcl : p ∈ closure (N₀ : Set M₁) := by
    obtain ⟨F, f1, f2, -⟩ := Do.limit
    refine mem_closure_of_tendsto f2 (Eventually.of_forall fun z h1 => ?_)
    have h2 : (z : M₁) ∈ (No : Set M₁) := z.2
    rw [c7] at h2
    exact h2.2 ⟨p, rfl, h1⟩
  haveI hN₀ne : Nonempty N₀ := (closure_nonempty_iff.1 ⟨p, hpcl⟩).to_subtype
  set e : N₀ → M₂ := i ∘ opensIncl hNU with he
  have hemb : (A₁.restrictOpens N₀).IsIsometricEmbedding A₂ e := IsIsoEmbedding.comp (A₁.isIsoEmbedding_opensIncl hNU) H.emb₁
  have hNm : ∀ z : M₁, z ∈ N₀ ↔ z ∈ M' ∧ z ∉ pastCone ψ₁ δ r₀ := fun z => by
    have := Set.ext_iff.1 hNcone z; exact this.symm
  -- a point of `C₀` off the past cone is a point of `N₀`
  have hback : ∀ c : C₀, ¬ rd (V c) ≤ -tm (V c) → ∃ z : N₀, e z = k c := fun c hc' => by
    have hcJ := mem_source_of_not_past h hc'
    obtain ⟨e1, e2⟩ := h.coord c hcJ
    obtain ⟨b1, b2⟩ := (show |tm (V c)| < δ ∧ rd (V c) < r₀ from c.2)
    rw [← e1] at b1; rw [← e2] at b2
    have hw : J c ∈ ψ₁.target := hroom ⟨b1.le, b2.le⟩
    have hz1 : ψ₁.symm (J c) ∈ particleTube ψ₁ 0 δ r₀ := ⟨ψ₁.map_target hw, by rw [ψ₁.right_inv hw, sub_zero]; exact b1, by rw [ψ₁.right_inv hw]; exact b2⟩
    have hz : ψ₁.symm (J c) ∈ N₀ := (hNm _).2 ⟨hTM hz1, fun h1 => hc' (by have := h1.2; rw [ψ₁.right_inv hw, e1, e2] at this; exact this)⟩
    exact ⟨⟨_, hz⟩, (H.glue _ _).2 ⟨hz1, hcJ, ψ₁.right_inv hw⟩⟩
  obtain ⟨E, E1, E2, E3, E4⟩ := exists_reading hN₀ne hemb
  obtain ⟨K, K1, K2, K3, K4⟩ := exists_reading hC₀ne H.emb₂
  have hrange : (range e)ᶜ = K '' {z | z ∈ piece V δ r₀ ∧ rd (V z) ≤ -tm (V z)} := by
    ext x
    constructor
    · intro hx
      have hkc : ∀ c : C₀, x = k c → x ∈ K '' {z | z ∈ piece V δ r₀ ∧ rd (V z) ≤ -tm (V z)} := fun c hc => by
        refine ⟨c, ⟨c.2, ?_⟩, (K3 c).trans hc.symm⟩
        by_contra h1
        obtain ⟨z, hz⟩ := hback c h1
        exact hx ⟨z, hz.trans hc.symm⟩
      rcases (H.cover ▸ mem_univ x : x ∈ range i ∪ range k) with ⟨u, rfl⟩ | ⟨c, rfl⟩
      · have hu : (u : M₁) ∈ pastCone ψ₁ δ r₀ := by
          by_contra hu; exact hx ⟨⟨u, (hNm _).2 ⟨u.2.1, hu⟩⟩, rfl⟩
        have hut : ψ₁ u ∈ J.target := by by_contra h1; exact u.2.2 ⟨hu.1, h1⟩
        have hs := J.map_target hut
        have hri := J.right_inv hut
        obtain ⟨e1, e2⟩ := h.coord _ hs
        rw [hri] at e1 e2
        have b1 := hu.1.2.1
        rw [sub_zero, e1] at b1
        have b2 := hu.1.2.2
        rw [e2] at b2
        exact hkc ⟨J.symm (ψ₁ u), b1, b2⟩ ((H.glue _ _).2 ⟨hu.1, hs, hri.symm⟩)
      · exact hkc c rfl
    · rintro ⟨c, ⟨hc, hc'⟩, rfl⟩ ⟨z, hz⟩
      have hz : i (opensIncl hNU z) = k ⟨c, hc⟩ := hz.trans (K3 ⟨c, hc⟩)
      obtain ⟨h1, h2, h3⟩ := (H.glue _ _).1 hz
      obtain ⟨e1, e2⟩ := h.coord c h2
      refine ((hNm _).1 z.2).2 ⟨h1, ?_⟩
      have h3 : ψ₁ z = J c := h3
      rw [h3, e1, e2]; exact hc'
  have hgl : ∀ x ∈ E.source, E x ∈ K.target → x ∈ particleTube ψ₁ 0 δ r₀ ∧ K.symm (E x) ∈ J.source ∧ ψ₁ x = J (K.symm (E x)) := fun x hx hK => by
    rw [E1] at hx
    have hz := K.map_target hK
    rw [K1] at hz
    refine (H.glue (opensIncl hNU ⟨x, hx⟩) ⟨K.symm (E x), hz⟩).1 ?_
    rw [← K3 ⟨K.symm (E x), hz⟩]
    show e ⟨x, hx⟩ = K (K.symm (E x))
    rw [K.right_inv hK]; exact (E3 ⟨x, hx⟩).symm
  have hbox : {w : ParticleSpace Γ.coneAngle | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ⊆ ψ₁.target := fun w hw => hroom ⟨hw.1, hw.2.trans hδr.le⟩
  have hW : IsWholeChart A₁ C τ A₂ B J V E K δ r₀ p₀ ψ₁ p :=
    { iso := E4
      future := by rw [E1]; exact fun x hx y hxy h1 => hx (C.le_trans hxy h1)
      level := by
        rw [E1]
        intro x hx h1
        by_cases e' : x = p
        · rw [e', a4] at hx; linarith
        · have := a2 x p h1 e'; rw [a4] at this; linarith
      isoK := K4
      sourceK := K1
      small := ⟨hδ0, hδr, a10⟩
      target := by rw [E2, ← hrange, compl_compl]
      low := fun x hx hK => by
        have h1 := (c1.subset (hgl x hx hK).1).2
        obtain ⟨y, hy, h2⟩ := h1
        have h3 := (abs_lt.1 (show |τ y| < 1 from c4 (Or.inr hy))).2
        by_cases e' : x = y
        · rw [e']; exact h3
        · exact (a2 x y (C.le_of_lt h2) e').trans h3
      vertex := fun z hz => (K3 ⟨z, hOC z hz⟩).trans (H.vertex _ hz)
      interaction := H.spacetime.interaction
      unique := fun x hx => by
        by_contra hne
        obtain ⟨L', _, Γ', Δ', k1, -⟩ := H.spacetime.particles x (isInteraction_iff.1 hx).1 hne
        exact (isInteraction_iff.1 hx).2 ⟨(isInteraction_iff.1 hx).1, L', _, Γ', Δ', k1⟩
      source := fun x => by rw [E1]; exact hmem x
      zero := a4
      chart := a6
      centre := a7
      room := hroom
      glue₁ := fun x hx hK => ⟨(hgl x hx hK).1.1, (hgl x hx hK).2⟩
      glue₂ := fun x hx h1 h2 h3 => by
        rw [E1] at hx
        have hxt : x ∈ particleTube ψ₁ 0 δ r₀ := ⟨h1, by rw [sub_zero]; exact h2, h3⟩
        have hJ : ψ₁ x ∈ J.target := by by_contra h4; exact (hNU hx).2 ⟨hxt, h4⟩
        have hs := J.map_target hJ
        obtain ⟨e1, e2⟩ := h.coord _ hs
        rw [J.right_inv hJ] at e1 e2
        have hcC : J.symm (ψ₁ x) ∈ C₀ := ⟨by rw [← e1]; exact h2, by rw [← e2]; exact h3⟩
        have h5 : i (opensIncl hNU ⟨x, hx⟩) = k ⟨_, hcC⟩ := (H.glue _ _).2 ⟨hxt, hs, (J.right_inv hJ).symm⟩
        rw [E3 ⟨x, hx⟩, K2]
        exact ⟨_, h5.symm⟩
      before := fun w h1 h2 => (le_of_cone hC a5 a6 a7 hbox (abs_le.1 h1).1 h2).1
      after := fun w h1 h2 => le_of_cone_future hC a5 a6 a7 hbox (abs_le.1 h1).2 h2 }
  have hchart := hW.toIsCollisionChart
  obtain ⟨ρ, b, c, Z⟩ := hW.exists_size hτ hJm
  obtain ⟨S₁, s1, s2, s3⟩ := hW.exists_before h hB hB' hτ Z H.spacetime
  -- the surface after the interaction, as in `GX.CollisionCauchy.exists_two_extensions`
  have hS1N : τ ⁻¹' {1} ⊆ N₀ := fun x hx => by
    have := hW.level x (le_of_eq (show τ x = 1 from hx).symm)
    rwa [E1] at this
  have himg : E '' (τ ⁻¹' {1}) = e '' (Subtype.val ⁻¹' (τ ⁻¹' {1})) := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hS1N hz⟩, hz, (E3 ⟨z, hS1N hz⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, E3 z⟩
  have hcom := isCauchySurfaceFor_common hA hτ hS hN₀ne (fun x hx y hxy h1 => hx (C.le_trans hxy h1)) fun x hx => by
    have := hW.level x hx; rwa [E1] at this
  have hsec := hchart.isCauchySurfaceV h hB hB' hτ hS
  rw [himg] at hsec
  have hp₀E := hW.p₀_notMem h
  have hp₀ : p₀ ∉ range e := E2 ▸ hp₀E
  -- a filter of `N₀` that tends to `p` and to `p₀`
  have hlim1 : Tendsto (Subtype.val : N₀ → M₁) (comap Subtype.val (𝓝 p)) (𝓝 p) := tendsto_comap
  haveI hlne : (comap (Subtype.val : N₀ → M₁) (𝓝 p)).NeBot := mem_closure_iff_comap_neBot.1 hpcl
  have hlim2 : Tendsto e (comap Subtype.val (𝓝 p)) (𝓝 p₀) := by
    have h1 : Tendsto (Subtype.val : N₀ → M₁) (comap Subtype.val (𝓝 p)) (𝓝[E.source] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim1, Eventually.of_forall fun z => by rw [E1]; exact z.2⟩
    exact ((hW.tendsto_p₀ h).comp h1).congr E3
  haveI : (𝓝[≠] p₀).NeBot := (hlne.map e).mono (tendsto_nhdsWithin_iff.2 ⟨hlim2, Eventually.of_forall fun z hz => hp₀ ⟨z, hz⟩⟩)
  refine ⟨τ ⁻¹' {1}, N₀, M₂, _, A₂, e, p₀, S₁, hmem, hp₀,
    { subset := hS1N
      common_record := hcom
      common := (isCauchySurfaceV_iff (by norm_num) hA.restrictOpens.not_isInteraction hcom.1).2 hcom
      first_record := a3 1
      first_emb := A₁.isIsometricEmbedding_restrictOpens N₀
      first := (isCauchySurfaceV_iff (by norm_num) hA.not_isInteraction hC).2 hS
      second_t2 := inferInstance
      second_countable := inferInstance
      second_spacetime := H.spacetime
      second_emb := hemb
      second := hsec
      second_curves := fun _ => hchart.isCurveV_iff h hB hB'
      second_causal := fun γ hγ h01 s hs => by
        have h1 := (CollisionCauchy.causalCurveIn_iff (A := A₂) (by norm_num)).2 (isCausalCurveOver_Icc_iff.2 hγ.isCurve)
        exact (hchart.isCausal h hB hB' hτ (h1.le_of_le ⟨le_rfl, zero_le_one⟩ hs hs.1) (h01 ▸ h1.le_of_le hs ⟨zero_le_one, le_rfl⟩ hs.2)).symm
      second_no_causality := fun Q hQ' => hchart.causality_false (hchart.isCausal h hB hB' hτ) Q hQ' },
    ⟨s1, fun x hx h1 => ?_, fun x hx h1 => ?_⟩, fun S₀ h1 h2 => ⟨isCompact_of_isCauchySurfaceFor hA h1 hS h2, s3 (isCompact_slab hA hτ (fun t => (a3 t).1) h1 h2 _ _)⟩,
    fun M₃ _ _ A₃ => no_common_extension hlim1 hlim2 (hA.not_isInteraction p) H.spacetime.interaction⟩
  · -- `p₀` is not before `S₁`
    rw [hchart.unique x hx] at h1
    rw [reached_false (fun γ hγ => (hchart.isCurveV_iff h hB hB').2 hγ)] at h1
    obtain ⟨s, hs, h2⟩ := h1
    rcases hW.bef_past h hB hB' hτ h2 (s2 hs) with h3 | h3
    · exact hp₀E h3.1
    · exact h3.2 rfl
  · -- nor after `S`
    rw [hchart.unique x hx] at h1
    obtain ⟨γ, hγ, ⟨z, -, h2⟩, h3⟩ := h1
    have hγ : A₂.IsCurveV (KLe (-1)) γ := hγ
    have h4 := hchart.stay h hγ.isCurve (by rw [E2, ← h2]; exact ⟨z, rfl⟩) 1 ⟨zero_le_one, le_rfl⟩
    rw [h3] at h4
    exact hp₀E h4

/-! ## 8. Two maximal extensions that no spacetime contains together -/

/-- In a spacetime with one interaction, whose other singular points are on particles, the lines are particles in the sense of `GX.InteractionMaximal`. -/
theorem hasParticleLines_of_one {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {p₀ : M} (h : IsOneInteractionSpacetime A p₀) : HasParticleLines A :=
  fun x hx hn => h.particles x hx fun e => hn (e ▸ h.interaction)

/-- **Two maximal extensions of one spacetime** `(W, S)`: `N` has particles only, `X` has one interaction; `S` is a Cauchy surface of both; each is maximal among the extensions with no other
interaction than its own (`IsMaximalNoNew`; for `N`, that has none, this follows from « maximal » of record, l.2650–2652). -/
structure AreTwoMaximal {W N X : Type u} [TopologicalSpace W] [TopologicalSpace N] [TopologicalSpace X] (Q : SingularKStructure (-1) W) (S : Set W) (𝒩 : SingularKStructure (-1) N)
    (𝒳 : SingularKStructure (-1) X) (f : W → N) (i : W → X) : Prop where
  first_spacetime : IsSingularAdSSpacetime N 𝒩
  first_particles : 𝒩.IsParticleStructure
  first_emb : Q.IsIsometricEmbedding 𝒩 f
  first_cauchy : IsCauchySurfaceV 𝒩 (f '' S)
  first_maximal : IsMaximalNoNew 𝒩 (f '' S)
  second_spacetime : IsSingularAdSSpacetime X 𝒳
  second_lines : HasParticleLines 𝒳
  second_emb : Q.IsIsometricEmbedding 𝒳 i
  second_cauchy : IsCauchySurfaceV 𝒳 (i '' S)
  second_maximal : IsMaximalNoNew 𝒳 (i '' S)
  second_interaction : ∃! x, 𝒳.IsInteraction x

section Pair

variable {M₁ M₂ : Type u} [TopologicalSpace M₁] [TopologicalSpace M₂] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} {A₂ : SingularKStructure (-1) M₂} {S : Set M₁} {N₀ : Opens M₁}
  {e : N₀ → M₂} {p₀ : M₂} {S₁ : Set M₂}

/-- **`M₂` has every hypothesis of `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`**, with `S₁` before `p₀` and `S` after it. -/
theorem hypotheses (H : AreTwoExtensions A₁ C S N₀ A₂ e p₀) (Z : HasSurfaceBefore S N₀ A₂ e p₀ S₁) : Nonempty M₂ ∧ SecondCountableTopology M₂ ∧ IsSingularAdSSpacetime M₂ A₂ ∧ HasParticleLines A₂ ∧
    IsCauchySurfaceV A₂ S₁ ∧ IsCauchySurfaceV A₂ (e '' (Subtype.val ⁻¹' S)) ∧ (∀ x, A₂.IsInteraction x → x ∉ reached false A₂ S₁) ∧
    ∀ x, A₂.IsInteraction x → x ∉ reached true A₂ (e '' (Subtype.val ⁻¹' S)) :=
  ⟨⟨p₀⟩, H.second_countable, H.second_spacetime.spacetime, hasParticleLines_of_one H.second_spacetime, Z.cauchy, H.second, Z.before, Z.after⟩

/-- **`M₁` and `M₂` have extensions, each maximal for its own interactions.** What contains the two maximal extensions, over the common part `N₀`, contains `M₁` and `M₂`. -/
theorem exists_two_maximal [T2Space M₁] [SecondCountableTopology M₁] (hA : A₁.IsParticleStructure) (hS : A₁.IsCauchySurfaceFor C S) (H : AreTwoExtensions A₁ C S N₀ A₂ e p₀)
    (Z : HasSurfaceBefore S N₀ A₂ e p₀ S₁) :
    ∃ (N X : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : M₁ → N) (i : M₂ → X),
      A₁.IsIsometricEmbedding 𝒩 f ∧ IsExtensionNoNew A₂ (e '' (Subtype.val ⁻¹' S)) 𝒳 i ∧
      AreTwoMaximal (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) (i ∘ e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hypotheses H Z
  obtain ⟨N, _, _, _, 𝒩, D, f, n1, n2, n3⟩ := exists_maximal hA hS
  obtain ⟨X, _, 𝒳, i, E, hm, -⟩ := exists_unique_maximal_of_cauchy h3 h4 h5 h6 h7 h8 h6
  have hi : ∀ x, A₂.IsInteraction x → x = p₀ := fun x hx => by
    by_contra hne
    obtain ⟨L, _, Γ, Δ, k1, -⟩ := H.second_spacetime.particles x hx.1 hne
    exact (isInteraction_iff.1 hx).2 ⟨hx.1, L, _, Γ, Δ, k1⟩
  have e1 : (f ∘ Subtype.val) '' (Subtype.val ⁻¹' S : Set N₀) = f '' S := by
    rw [image_comp, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 H.subset]
  have e2 : (i ∘ e) '' (Subtype.val ⁻¹' S : Set N₀) = i '' (e '' (Subtype.val ⁻¹' S)) := image_comp _ _ _
  refine ⟨N, X, _, _, 𝒩, 𝒳, f, i, n2.1, E, n1.isSingularAdSSpacetime, n1, n2.1.comp H.first_emb, ?_, ?_, E.spacetime, E.lines, E.emb.comp H.second_emb, by rw [e2]; exact E.cauchy,
    by rw [e2]; exact hm, i p₀, (isInteraction_iff_of_embedding E.emb p₀).1 H.second_spacetime.interaction, fun x hx => ?_⟩
  · rw [e1]; exact (isCauchySurfaceV_iff (by norm_num) n1.not_isInteraction n2.2.2.1).2 n2.2.2
  · rw [e1]; exact isMaximalNoNew_of_particles n1 n2.2.2 n3
  · obtain ⟨m, rfl⟩ := E.noNew x hx
    rw [hi m ((isInteraction_iff_of_embedding E.emb m).2 hx)]

end Pair

/-- **One spacetime, two maximal extensions that nothing contains together** (towards l.2766–2771). `M₁` is any Hausdorff, second countable, globally hyperbolic particle structure at κ = −1 and `p` any point of
a particle of cone angle `< 2π`. The part `N₀ = M₁ ∖ J⁻(p)` of `M₁` has a Cauchy surface `S` and two extensions, `N`, of `M₁`, with particles only, and `X`, with one interaction, each
maximal among the extensions with no other interaction than its own. No Hausdorff singular spacetime, with interactions or not, receives `N` and `X` by isometric embeddings that agree on `N₀`. If `M₁` has a
compact Cauchy surface (l.2578), `S` is compact. -/
theorem exists_two_maximal_no_common {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁}
    (hA : A₁.IsParticleStructure) (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle < 2 * Real.pi) :
    ∃ (S : Set M₁) (N₀ : Opens M₁) (N X : Type u) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : M₁ → N) (i : N₀ → X),
      A₁.IsCauchySurfaceFor C S ∧ S ⊆ N₀ ∧ (∀ x, x ∈ N₀ ↔ ¬ C.le ⊤ x p) ∧ IsCauchySurfaceV (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) ∧ A₁.IsIsometricEmbedding 𝒩 f ∧
      AreTwoMaximal (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) i ∧ (∀ S₀, A₁.IsCauchySurfaceFor C S₀ → IsCompact S₀ → IsCompact S) ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : N → M₃) (j₂ : X → M₃), 𝒩.IsIsometricEmbedding A₃ j₁ ∧ 𝒳.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ f ∘ Subtype.val = j₂ ∘ i := by
  obtain ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, h1, -, H, Z, h2, h3⟩ := exists_two_extensions_before.{u, v} hA hG hv hQ hθ
  obtain ⟨N, X, _, _, 𝒩, 𝒳, f, i, k1, k2, k3⟩ := exists_two_maximal hA H.first_record.1 H Z
  refine ⟨S, N₀, N, X, _, _, 𝒩, 𝒳, f, i ∘ e, H.first_record.1, H.subset, h1, H.common, k1, k3, fun S₀ g1 g2 => (h2 S₀ g1 g2).1, ?_⟩
  rintro M₃ _ _ A₃ ⟨j₁, j₂, g1, g2, g3⟩
  exact h3 M₃ _ ‹_› A₃ ⟨j₁ ∘ f, j₂ ∘ i, g1.comp k1, g2.comp k2.emb, g3⟩

/-- **Instance**, every `θ ∈ ]0, 2π[`: `M₁ = ℝ × HypPlaneCone θ`, `p = (0, apex)`. There are the two extensions `M₁`, `M₂` (`GX.CollisionCauchy.AreTwoExtensions`), a Cauchy surface `S₁` of `M₂` before `p₀`, and the two
maximal extensions; no hypothesis is left. -/
theorem instance_before {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A₁ := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    ∃ (S : Set (ℝ × HypPlaneCone θ)) (N₀ : Opens (ℝ × HypPlaneCone θ)) (M₂ : Type) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂) (S₁ : Set M₂)
      (N X : Type) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : ℝ × HypPlaneCone θ → N) (i : M₂ → X),
      p ∉ N₀ ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧ HasSurfaceBefore S N₀ A₂ e p₀ S₁ ∧ AreTwoMaximal (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) (i ∘ e) ∧
      ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
        ¬ ∃ (j₁ : N → M₃) (j₂ : X → M₃), 𝒩.IsIsometricEmbedding A₃ j₁ ∧ 𝒳.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ f ∘ Subtype.val = j₂ ∘ i ∘ e := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A₁ C p
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  haveI := a1; haveI := a2
  obtain ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, h1, -, H, Z, -, h3⟩ := exists_two_extensions_before.{0, v} a3 ⟨_, a4.1⟩ a6 a7 (a8.trans_lt h2)
  obtain ⟨N, X, _, _, 𝒩, 𝒳, f, i, k1, k2, k3⟩ := exists_two_maximal a3 H.first_record.1 H Z
  refine ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, N, X, _, _, 𝒩, 𝒳, f, i, fun h4 => (h1 _).1 h4 (C.le_refl trivial), H, Z, k3, ?_⟩
  rintro M₃ _ _ A₃ ⟨j₁, j₂, g1, g2, g3⟩
  exact h3 M₃ _ ‹_› A₃ ⟨j₁ ∘ f, j₂ ∘ i, g1.comp k1, g2.comp k2.emb, g3⟩

/-- **Instance with compact Cauchy surfaces**, the standing hypothesis of § 6.5 (l.2578): `M₁ = ℝ × Q`, `Q` a hyperbolic sphere with three cone points of angle `π/2`, `p` any point of its particles. `S`, after
the interaction of `M₂`, and `S₁`, before it, are compact. -/
theorem instance_before_compact :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (A₁ : SingularKStructure (-1) (ℝ × Q)) (C : Causal.Causality (ℝ × Q)),
      T2Space (ℝ × Q) ∧ SecondCountableTopology (ℝ × Q) ∧ A₁.IsMassiveParticleStructure ∧ A₁.IsGloballyHyperbolicFor C ∧ A₁.sing.Nonempty ∧
      ∀ p ∈ A₁.sing, ∃ (S : Set (ℝ × Q)) (N₀ : Opens (ℝ × Q)) (M₂ : Type) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (e : N₀ → M₂) (p₀ : M₂) (S₁ : Set M₂)
        (N X : Type) (_ : TopologicalSpace N) (_ : TopologicalSpace X) (𝒩 : SingularKStructure (-1) N) (𝒳 : SingularKStructure (-1) X) (f : ℝ × Q → N) (i : M₂ → X),
        IsCompact S ∧ IsCompact S₁ ∧ p ∉ N₀ ∧ AreTwoExtensions A₁ C S N₀ A₂ e p₀ ∧ HasSurfaceBefore S N₀ A₂ e p₀ S₁ ∧
        AreTwoMaximal (A₁.restrictOpens N₀) (Subtype.val ⁻¹' S) 𝒩 𝒳 (f ∘ Subtype.val) (i ∘ e) ∧
        ∀ (M₃ : Type v) (_ : TopologicalSpace M₃) (_ : T2Space M₃) (A₃ : SingularKStructure (-1) M₃),
          ¬ ∃ (j₁ : N → M₃) (j₂ : X → M₃), 𝒩.IsIsometricEmbedding A₃ j₁ ∧ 𝒳.IsIsometricEmbedding A₃ j₂ ∧ j₁ ∘ f ∘ Subtype.val = j₂ ∘ i ∘ e := by
  obtain ⟨Q, _, A₁, C, S₀, h1, h2, h3, h4, h5, h6, h7, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance_compact
  haveI := h1; haveI := h2
  refine ⟨Q, _, A₁, C, h1, h2, h3, ⟨S₀, h6⟩, h5, fun p hp => ?_⟩
  obtain ⟨L, _, Γ, Δ, k1, k2, k3⟩ := h3 p hp
  obtain ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, g1, -, H, Z, g2, g3⟩ := exists_two_extensions_before.{0, v} h4 ⟨S₀, h6⟩ k1 k2 k3
  obtain ⟨N, X, _, _, 𝒩, 𝒳, f, i, l1, l2, l3⟩ := exists_two_maximal h4 H.first_record.1 H Z
  refine ⟨S, N₀, M₂, _, A₂, e, p₀, S₁, N, X, _, _, 𝒩, 𝒳, f, i, (g2 S₀ h6 h7).1, (g2 S₀ h6 h7).2, fun h8 => (g1 _).1 h8 (C.le_refl trivial), H, Z, l3, ?_⟩
  rintro M₃ _ _ A₃ ⟨j₁, j₂, q1, q2, q3⟩
  exact g3 M₃ _ ‹_› A₃ ⟨j₁ ∘ f, j₂ ∘ i, q1.comp l1, q2.comp l2.emb, q3⟩

end Assembly

end GX.InteractionMaximalInstance
