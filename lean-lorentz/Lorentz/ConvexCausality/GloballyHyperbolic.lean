import Lorentz.ConvexCausality.Lens

/-!
# Every point has arbitrarily small convex globally hyperbolic neighbourhoods

For a C² Lorentzian metric on a Hausdorff C³ manifold of finite dimension, every point `x₀` has arbitrarily
small open neighbourhoods `V` that are at once convex for the geodesics, relatively compact, and globally
hyperbolic as spacetimes.

* `Metric.exists_lens_basis`: there are a convex `V₀ ∋ x₀`, in any given neighbourhood, and `w`, such that
  every neighbourhood of `x₀` contains the compact closure of an open `V ∋ x₀`, `V ⊆ V₀`, which is convex
  **with the same `w`**, causally convex in `V₀`, and globally hyperbolic.
* `Metric.exists_isConvexNormal_globallyHyperbolic`: the same without `V₀`. The conclusion is ETT's
  `Causal.Causality.GloballyHyperbolic` for `(τ.restrict V).causality`;
  `Metric.exists_isConvexNormal_oNeill`: hence O'Neill's Definition 14.20.
* `Metric.IsConvexNormal.isConnected`: a nonempty convex set is connected.

**Which `V`.** Neither a chart ball nor a diamond. A round ball is convex but need not be globally
hyperbolic: its diamonds are cut near the equator (`Lorentz.disc_not_globallyHyperbolic`). The `V` are the
lenses `|t| < a - c |x|²` of the chart at `x₀`, where `t` is the time of `g_{x₀}` along the orienting field and
`|x|` the norm of its orthogonal, both up to the length of the orienting field at `x₀`. The constant `c` is
large with respect to the Christoffel symbols, which gives convexity; then `a` is small, which makes the walls
spacelike (`ConvexCausality.Lens`). The diamonds `I⁺(p) ∩ I⁻(q)` of a convex set are not used: nothing here
says that they are convex.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `g` of class C², `M` of class C³ and Hausdorff, `E` finite-dimensional | ✓ carried |
| the class C^m of `w`, for a C^n metric on a C^k manifold, `m + 1 ≤ n`, `n + 1 ≤ k` | ✓ carried |
| `M` strongly causal | not used; so `V` is causally convex in `V₀`, not in `M` |

## SCOPE (disclosed)

* `V` is a neighbourhood of one point; no uniformity over a compact set is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter TopologicalSpace ContinuousLinearMap Relation
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {τ : TimeOrientation g}

/-- **A nonempty convex set is connected**: its points are joined to one of them by geodesics. -/
theorem IsConvexNormal.isConnected [g.IsStrong] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M] {m : ℕ∞ω} {V : Set M}
    {w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x} (h : g.IsConvexNormal m V w) (hg : g.IsCkMetric 2)
    (hne : V.Nonempty) : IsConnected V := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨⟨x, hx⟩, isPreconnected_of_forall x fun y hy ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.isGeodesicOn hg hx hy
  exact ⟨_, image_subset_iff.2 (h.exp_smul_mem x hx y hy), ⟨0, by simp, h2⟩, ⟨1, by simp, h3⟩,
    isPreconnected_Icc.image _ h1.continuousOn⟩

/-- **The walls of a lens are crossed in one direction**: along `≤_V` the function `a + ℓ - c S` of the chart
at `x₀` increases and `a - ℓ - c S` decreases, when the causal vectors of `V` are in the cone
`S ≤ 4 ℓ²` and `16 c² S ≤ 1` on `V`. -/
theorem lens_le_of_le {x₀ : M} {V : Opens M} (hVe : (V : Set M) ⊆ (chartAt E x₀).source) {ℓ : E →L[ℝ] ℝ}
    {S : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, S v w = S w v) (hS : ∀ v, 0 ≤ S v v) {c a : ℝ} {y₀ : E}
    (hz : ∀ x ∈ V, 16 * c ^ 2 * S (chartAt E x₀ x - y₀) (chartAt E x₀ x - y₀) ≤ 1)
    (hcone : ∀ x ∈ V, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      0 < ℓ (dchart (chartAt E x₀) x v) ∧ S (dchart (chartAt E x₀) x v) (dchart (chartAt E x₀) x v) ≤
        4 * ℓ (dchart (chartAt E x₀) x v) ^ 2) {p q : M} (hpq : τ.causality.le V p q) :
    lens ℓ S c a (chartAt E x₀ p - y₀) ≤ lens ℓ S c a (chartAt E x₀ q - y₀) ∧
      lens (-ℓ) S c a (chartAt E x₀ q - y₀) ≤ lens (-ℓ) S c a (chartAt E x₀ p - y₀) := by
  set e := chartAt E x₀
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M := IsManifold.chart_mem_maximalAtlas x₀
  have hd : ∀ (ℓ' : E →L[ℝ] ℝ) {γ : ℝ → M} {p q : M},
      TimeOrientation.IsArc (fun v ↦ τ.IsFutureCausal v) V γ p q → ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ lens ℓ' S c a (e (γ s) - y₀))
          ((ℓ' - (2 * c) • S (e (γ t) - y₀)) (dchart e (γ t) (velocity (E := E) γ t))) (Icc 0 1) t := by
    intro ℓ' γ p q hγ t ht
    have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (γ t) (dchart (E := E) e (γ t)) :=
      ((mdifferentiable_of_mem_maximalAtlas hea).mdifferentiableAt (hVe (hγ.mem t ht))).hasMFDerivAt
    have h2 : HasDerivWithinAt (F := E) (fun s ↦ e (γ s)) (dchart e (γ t) (velocity (E := E) γ t))
        (Icc 0 1) t := hasDerivWithinAt_comp_of_isArc (G := E) hγ ht h1
    exact (hasFDerivAt_lens (ℓ := ℓ') (c := c) (a := a) hs (e (γ t) - y₀)).comp_hasDerivWithinAt t
      (h2.sub_const (F := E) y₀)
  have hstep : ∀ {p q : M}, τ.CausalStep V p q →
      lens ℓ S c a (e p - y₀) ≤ lens ℓ S c a (e q - y₀) ∧
        lens (-ℓ) S c a (e q - y₀) ≤ lens (-ℓ) S c a (e p - y₀) := by
    rintro p q ⟨γ, hγ⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, |2 * c * S (e (γ t) - y₀) (dchart e (γ t) (velocity (E := E) γ t))| ≤
        ℓ (dchart e (γ t) (velocity (E := E) γ t)) := fun t ht ↦ by
      obtain ⟨h2, h3⟩ := hcone _ (hγ.mem t ht) _ (hγ.velocity t ht)
      exact lens_deriv_nonneg hs hS (hz _ (hγ.mem t ht)) h2 h3
    have h2 : MonotoneOn (fun s ↦ lens ℓ S c a (e (γ s) - y₀)) (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hd ℓ hγ t ht).continuousWithinAt)
        (fun t ht ↦ (hd ℓ hγ t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
          have h3 := (abs_le.1 (hb t (interior_subset ht))).2
          simp only [sub_apply, smul_apply, smul_eq_mul]
          linarith
    have h3 : AntitoneOn (fun s ↦ lens (-ℓ) S c a (e (γ s) - y₀)) (Icc 0 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hd (-ℓ) hγ t ht).continuousWithinAt)
        (fun t ht ↦ (hd (-ℓ) hγ t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
          have h3 := (abs_le.1 (hb t (interior_subset ht))).1
          simp only [sub_apply, smul_apply, smul_eq_mul, neg_apply]
          linarith
    have h4 := h2 h0 h1 zero_le_one
    have h5 := h3 h0 h1 zero_le_one
    simp only [hγ.source, hγ.target] at h4 h5
    exact ⟨h4, h5⟩
  rcases hpq with ⟨rfl, -⟩ | hpq
  · exact ⟨le_rfl, le_rfl⟩
  · induction hpq with
    | single h1 => exact hstep h1
    | tail _ h1 ih =>
      obtain ⟨h2, h3⟩ := hstep h1
      exact ⟨ih.1.trans h2, h3.trans ih.2⟩

section Main

variable [FiniteDimensional ℝ E] [T2Space M] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
  (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n)
include hm hmn hk hg

/-- **A basis of convex globally hyperbolic neighbourhoods, with one `w`.** In every neighbourhood `U` of
`x₀` there is a convex `V₀ ∋ x₀`, and every neighbourhood `N` of `x₀` contains the closure, compact and
contained in `V₀`, of an open `V ∋ x₀` that is convex with the `w` of `V₀`, causally convex in `V₀`, and
globally hyperbolic as a spacetime. -/
theorem exists_lens_basis (τ : TimeOrientation g) (x₀ : M) {U : Set M} (hU : U ∈ 𝓝 x₀) :
    ∃ V₀ : Opens M, x₀ ∈ V₀ ∧ (V₀ : Set M) ⊆ U ∧ ∃ w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x,
      g.IsConvexNormal m V₀ w ∧ ∀ N ∈ 𝓝 x₀, ∃ V : Opens M, x₀ ∈ V ∧ V ≤ V₀ ∧
        IsCompact (closure (V : Set M)) ∧ closure (V : Set M) ⊆ N ∩ V₀ ∧ g.IsConvexNormal m V w ∧
          τ.causality.CausallyConvexIn V V₀ ∧ (τ.restrict V).causality.GloballyHyperbolic := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hg2 := hg.of_le h2
  have hm' : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  set e := chartAt E x₀ with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 2 M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  set y₀ := e x₀ with hy₀
  have hy₀t : y₀ ∈ e.target := e.map_source hx₀
  -- the time `ℓ` and the form `S` at `x₀`
  obtain ⟨S, hs, hS, hSv, K, hK, hKS⟩ := exists_lensForm (g.form x₀) (g.symm x₀) (T := τ.field x₀)
    (τ.timelike x₀) fun v hv hv0 ↦ (τ.timelike x₀).pos_of_orthogonal (x := x₀) hv hv0
  set ℓ : E →L[ℝ] ℝ := -g.form x₀ (τ.field x₀) with hℓ
  have hKS' : ∀ v, ‖v‖ ^ 2 ≤ K * (S v v + ℓ v ^ 2) := fun v ↦ by
    have h4 : ℓ v = -g.form x₀ (τ.field x₀) v := rfl
    rw [h4, neg_sq]
    exact hKS v
  -- `c` is chosen from the bound `C` of the Christoffel map
  have hΓc : ContinuousAt (g.christoffelIn e) y₀ :=
    (contDiffOn_christoffelIn (m := 0) (n := 1) (k := 2) (by norm_num) (by norm_num)
      (hg2.of_le (by norm_num)) hea).continuousOn.continuousAt (e.open_target.mem_nhds hy₀t)
  set C : ℝ := ‖g.christoffelIn e y₀‖ + 1
  have hC : 0 < C := by positivity
  set c : ℝ := K * C * (‖ℓ‖ + ‖S‖ + 1) with hc
  have hc0 : 0 < c := by positivity
  have hΓ : ∀ᶠ x in 𝓝 x₀, ‖g.christoffelIn e (e x)‖ < C :=
    (e.continuousAt hx₀).eventually (hΓc.norm.eventually_lt continuousAt_const (by simp [C]))
  have hz : ∀ᶠ x in 𝓝 x₀, 16 * c ^ 2 * S (e x - y₀) (e x - y₀) < 1 := by
    have h4 : Continuous fun y : E ↦ 16 * c ^ 2 * S (y - y₀) (y - y₀) := by fun_prop
    exact (e.continuousAt hx₀).eventually (h4.continuousAt.eventually_lt continuousAt_const
      (by rw [← hy₀, sub_self]; simp))
  -- the large convex set
  obtain ⟨R, hR, w, -, hxV, hVU, hconv, -⟩ := exists_isConvexNormal_chartBall toEuclidean hm hmn hk hg
    (IsManifold.chart_mem_maximalAtlas x₀) hx₀
      (inter_mem hU (inter_mem hΓ (inter_mem hz (eventually_cone τ x₀ hSv))))
  set V₀ : Opens M := ⟨chartBall toEuclidean e (e x₀) R, hconv.isOpen⟩ with hV₀
  have hV₀e : (V₀ : Set M) ⊆ e.source := fun x hx ↦ hx.1
  refine ⟨V₀, hxV, fun x hx ↦ (hVU hx).1, w, hconv, fun N hN ↦ ?_⟩
  -- the radius `r`, then `a`
  obtain ⟨r, hr, hrN⟩ := _root_.Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem
    (e.open_target.mem_nhds hy₀t) ((e.symm.continuousAt hy₀t).preimage_mem_nhds
      (by rw [e.left_inv hx₀]; exact inter_mem hN (V₀.isOpen.mem_nhds hxV) : N ∩ V₀ ∈ 𝓝 (e.symm y₀))))
  obtain ⟨a, ha0, ha⟩ : ∃ a > 0, K * (a / c + a ^ 2) ≤ r ^ 2 := by
    have h4 : 0 < r ^ 2 / (K * (1 / c + 1)) := by positivity
    refine ⟨min 1 (r ^ 2 / (K * (1 / c + 1))), lt_min one_pos h4, ?_⟩
    set a := min 1 (r ^ 2 / (K * (1 / c + 1)))
    have h5 : 0 < a := lt_min one_pos h4
    have h6 : a ≤ 1 := min_le_left _ _
    have h7 : a * (K * (1 / c + 1)) ≤ r ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc K * (a / c + a ^ 2) ≤ K * (a / c + a) := by gcongr; nlinarith
      _ = a * (K * (1 / c + 1)) := by ring
      _ ≤ r ^ 2 := h7
  set f₁ : E → ℝ := fun y ↦ lens ℓ S c a (y - y₀) with hf₁
  set f₂ : E → ℝ := fun y ↦ lens (-ℓ) S c a (y - y₀) with hf₂
  have hf₁c : Continuous f₁ := continuous_lens.comp (by fun_prop)
  have hf₂c : Continuous f₂ := continuous_lens.comp (by fun_prop)
  have hball : ∀ y, 0 < f₁ y → 0 < f₂ y → y ∈ _root_.Metric.closedBall y₀ r := fun y h4 h5 ↦ by
    simp only [hf₁, hf₂, lens, neg_apply] at h4 h5
    have h6 := hS (y - y₀)
    have h7 : S (y - y₀) (y - y₀) ≤ a / c := by rw [le_div_iff₀ hc0]; linarith
    have h8 : ℓ (y - y₀) ^ 2 ≤ a ^ 2 := by
      have : 0 ≤ c * S (y - y₀) (y - y₀) := by positivity
      exact sq_le_sq' (by linarith) (by linarith)
    rw [mem_closedBall_iff_norm]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 ((hKS' _).trans (le_trans ?_ ha))
    gcongr
  set V : Opens M := ⟨e.source ∩ e ⁻¹' {y | 0 < f₁ y ∧ 0 < f₂ y}, e.isOpen_inter_preimage
    ((isOpen_lt continuous_const hf₁c).inter (isOpen_lt continuous_const hf₂c))⟩ with hV
  have hVb : ∀ x ∈ V, e x ∈ _root_.Metric.closedBall y₀ r := fun x hx ↦ hball _ hx.2.1 hx.2.2
  have hVV₀ : V ≤ V₀ := fun x hx ↦ by
    have h4 := (hrN (hVb x hx)).2.2
    rwa [e.left_inv hx.1] at h4
  have hx₀V : x₀ ∈ V := ⟨hx₀, by
    change 0 < f₁ y₀ ∧ 0 < f₂ y₀
    simp [hf₁, hf₂, lens, ha0]⟩
  -- the closure
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hKc : IsCompact (e.symm '' _root_.Metric.closedBall y₀ r) :=
    (isCompact_closedBall y₀ r).image_of_continuousOn
      (e.continuousOn_symm.mono fun y hy ↦ (hrN hy).1)
  have hVK : (V : Set M) ⊆ e.symm '' _root_.Metric.closedBall y₀ r := fun x hx ↦
    ⟨e x, hVb x hx, e.left_inv hx.1⟩
  have hclK : closure (V : Set M) ⊆ e.symm '' _root_.Metric.closedBall y₀ r :=
    closure_minimal hVK hKc.isClosed
  -- the walls along `≤`
  have hle : ∀ {p q : M}, τ.causality.le V₀ p q → f₁ (e p) ≤ f₁ (e q) ∧ f₂ (e q) ≤ f₂ (e p) :=
    fun hpq ↦ lens_le_of_le (V := V₀) (ℓ := ℓ) (y₀ := y₀) hV₀e hs hS (fun x hx ↦ (hVU hx).2.2.1.le)
      (fun x hx ↦ (hVU hx).2.2.2) hpq
  -- convexity
  have hVconv : g.IsConvexNormal m V w := by
    refine hconv.mono V.isOpen hVV₀ fun x hx y hy t ht ↦ ?_
    have hx' := hVV₀ hx
    have hy' := hVV₀ hy
    obtain ⟨h4, h5, h6⟩ := hconv.isGeodesicOn hg2 hx' hy'
    have h7 := hconv.exp_smul_mem x hx' y hy'
    obtain ⟨-, v, hv⟩ := (isGeodesicOn_iff_isGeodesicIn (hg2.of_le (by norm_num)) hea
      uniqueDiffOn_Icc_zero_one fun s hs ↦ (h7 s hs).1).1 h4
    rw [isIntegralCurveOn_sprayIn_iff] at hv
    have h8 : ∀ s ∈ Icc (0 : ℝ) 1, ‖g.christoffelIn e (e (g.exp ⟨x, s • w x y⟩)) (v s) (v s)‖ ≤
        C * ‖v s‖ ^ 2 := fun s hs' ↦ by
      refine (le_opNorm₂ _ _ _).trans ?_
      rw [mul_assoc, ← sq]
      gcongr
      exact (hVU (h7 s hs')).2.1.le
    have h9 : ∀ s ∈ Icc (0 : ℝ) 1, 8 * c ^ 2 * S (e (g.exp ⟨x, s • w x y⟩) - y₀)
        (e (g.exp ⟨x, s • w x y⟩) - y₀) ≤ 1 := fun s hs' ↦ by
      have h10 : 16 * c ^ 2 * S _ _ < 1 := (hVU (h7 s hs')).2.2.1
      have h11 := mul_nonneg (sq_nonneg c) (hS (e (g.exp ⟨x, s • w x y⟩) - y₀))
      linarith
    have key : ∀ ℓ' : E →L[ℝ] ℝ, ‖ℓ'‖ = ‖ℓ‖ → (∀ v, ℓ' v ^ 2 = ℓ v ^ 2) →
        0 < lens ℓ' S c a (e x - y₀) → 0 < lens ℓ' S c a (e y - y₀) →
          0 < lens ℓ' S c a (e (g.exp ⟨x, t • w x y⟩) - y₀) := fun ℓ' h10 h11 h12 h13 ↦ by
      have h14 := min_lens_le_of_geodesic (ℓ := ℓ') (a := a) hs hS hK.le hC.le
        (fun v ↦ by rw [h11]; exact hKS' v) (by rw [h10])
        (y := fun s ↦ e (g.exp ⟨x, s • w x y⟩) - y₀) (v := v)
        (fun s hs' ↦ (hv s hs').1.sub_const y₀) (fun s hs' ↦ (hv s hs').2) h8 h9 ht
      refine lt_of_lt_of_le ?_ h14
      simp only [h5, h6]
      exact lt_min h12 h13
    exact ⟨(h7 t ht).1, key ℓ rfl (fun _ ↦ rfl) hx.2.1 hy.2.1,
      key (-ℓ) (norm_neg _) (fun v ↦ by simp) hx.2.2 hy.2.2⟩
  refine ⟨V, hx₀V, hVV₀, hKc.of_isClosed_subset isClosed_closure hclK, fun x hx ↦ ?_, hVconv,
    ⟨hVV₀, fun p hp q hq z hz ↦ ?_⟩, hVconv.isCausal hm' hg2, fun p q ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hclK hx
    exact (hrN hy).2
  · -- causally convex in `V₀`
    rw [Causal.Causality.mem_diamond] at hz
    exact ⟨hV₀e (τ.causality.le_mem_right hz.1), hp.2.1.trans_le (hle hz.1).1,
      hq.2.2.trans_le (hle hz.2).2⟩
  · -- the diamonds are compact
    set D : Set E := {y | f₁ (e p.1) ≤ f₁ y ∧ f₂ (e q.1) ≤ f₂ y}
    have hD : ∀ y ∈ D, 0 < f₁ y ∧ 0 < f₂ y := fun y hy ↦
      ⟨p.2.2.1.trans_le hy.1, q.2.2.2.trans_le hy.2⟩
    have hDb : D ⊆ _root_.Metric.closedBall y₀ r := fun y hy ↦ hball y (hD y hy).1 (hD y hy).2
    have hDc : IsCompact D := (isCompact_closedBall y₀ r).of_isClosed_subset
      ((isClosed_le continuous_const hf₁c).inter (isClosed_le continuous_const hf₂c)) hDb
    have hDK : IsCompact (e.symm '' D) := hDc.image_of_continuousOn
      (e.continuousOn_symm.mono fun y hy ↦ (hrN (hDb hy)).1)
    have hDV : e.symm '' D ⊆ V := by
      rintro _ ⟨y, hy, rfl⟩
      have h4 := (hrN (hDb hy)).1
      refine ⟨e.map_target h4, ?_⟩
      rw [mem_preimage, e.right_inv h4]
      exact hD y hy
    have hDK' : IsCompact (Subtype.val ⁻¹' (e.symm '' D) : Set V) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hDV]
      exact hDK
    refine hDK'.of_isClosed_subset ?_ fun z hz ↦ ?_
    · exact (hVconv.isClosed_Jminus hm' hg2 q).inter (hVconv.isClosed_Jplus hm' hg2 p)
    · rw [Causal.Causality.mem_diamond, τ.restrict_le_top_iff, τ.restrict_le_top_iff] at hz
      exact ⟨e z.1, ⟨(hle (τ.causality.le_mono hVV₀ hz.1)).1, (hle (τ.causality.le_mono hVV₀ hz.2)).2⟩,
        e.left_inv z.2.1⟩

/-- **Every point has arbitrarily small, relatively compact, connected open neighbourhoods that are convex
for the geodesics and globally hyperbolic** as spacetimes, in ETT's sense
(`Causal.Causality.GloballyHyperbolic`). -/
theorem exists_isConvexNormal_globallyHyperbolic (τ : TimeOrientation g) (x₀ : M) {U : Set M}
    (hU : U ∈ 𝓝 x₀) : ∃ V : Opens M, x₀ ∈ V ∧ IsCompact (closure (V : Set M)) ∧
      closure (V : Set M) ⊆ U ∧ IsConnected (V : Set M) ∧ (∃ w, g.IsConvexNormal m V w) ∧
        (τ.restrict V).causality.GloballyHyperbolic := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  obtain ⟨V₀, -, hV₀U, w, -, h⟩ := exists_lens_basis hm hmn hk hg τ x₀ hU
  obtain ⟨V, hx, -, hc, hcl, hconv, -, hgh⟩ := h U hU
  exact ⟨V, hx, hc, hcl.trans inter_subset_left, hconv.isConnected (hg.of_le h2) ⟨x₀, hx⟩, ⟨w, hconv⟩, hgh⟩

/-- **O'Neill's global hyperbolicity** (Def. 14.20) for the same neighbourhoods: strongly causal, with
compact `J⁺(p) ∩ J⁻(q)`. -/
theorem exists_isConvexNormal_oNeill (τ : TimeOrientation g) (x₀ : M) {U : Set M}
    (hU : U ∈ 𝓝 x₀) : ∃ V : Opens M, x₀ ∈ V ∧ IsCompact (closure (V : Set M)) ∧
      closure (V : Set M) ⊆ U ∧ IsConnected (V : Set M) ∧ (∃ w, g.IsConvexNormal m V w) ∧
        (τ.restrict V).causality.StronglyCausal ∧ ∀ p q : V, IsCompact
          ((τ.restrict V).causality.Jplus ⊤ {p} ∩ (τ.restrict V).causality.Jminus ⊤ {q}) := by
  obtain ⟨V, h1, h2, h3, h4, h5, h6⟩ := exists_isConvexNormal_globallyHyperbolic hm hmn hk hg τ x₀ hU
  exact ⟨V, h1, h2, h3, h4, h5, (τ.restrict V).globallyHyperbolic_iff.1 h6⟩

end Main

end Metric

end Lorentz
