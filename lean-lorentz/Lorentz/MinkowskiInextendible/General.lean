import Lorentz.MinkowskiInextendible.Curves

/-!
# A timelike curve along which the distance diverges does not extend: the general form of Theorem 3.1

Target T-loc-minkowski-c0-inextendible (`programme/roadmap.toml`; layer 3, model C0), part 2. No label is marked in this file. Source:
Sbierski, arXiv 1507.00601, proof of `schwthm:MinkInex`, Step 3 (`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:619–623`), for a
spacetime `N` in the place of Minkowski space:

> We claim that $\iota \circ \Gamma$ actually maps into $\tilde{U}$. This is seen as follows: Let $I \subset [0,1]$ denote the set of
> all $t \in [0,1]$ such that $\iota \circ \Gamma (t, \cdot)$ is a timelike curve in $\tilde{U}$. Clearly, $I$ is non-empty [...]
> Moreover, the openness of $\tilde{U}$ implies the openness of $I$, and since we have chosen $s_0 \in (0, \varepsilon)$ such that the
> closure of $I^-\big(\tilde{\gamma}(0), \tilde{U}\big) \cap I^+\big(\tilde{\gamma}(-s_0), \tilde{U}\big)$ in $\tilde{M}$ is contained
> in $\tilde{U}$, it also follows that $I$ is closed in $[0,1]$. This yields $I = [0,1]$ and hence proves the claim.

The proof of Theorem 4.10 (`:1077–1079`) is « analogous to the proof of Theorem 3.1 », with other sources for the two facts on `N`.

* `mem_closedConeDiamond_of_curve`: in a near-Minkowskian chart, a timelike curve of `M` that stays in the domain `U` and goes from
  `(-s₀, 0)` to `(-s₁, 0)`, `0 < s₁ < s₀`, stays in the closed double cone from `(-s₀, 0)` to `0`. `M` has no time orientation: on `(U, g|_U)`
  the curve is future-directed for `∂/∂x₀`, since `x₀` increases from its first point to its last.
* `timelikeHomotopy_mapsTo_chart`: **the confinement**: a continuous family of such curves, one of which is in `U`, is in `U`.
* `exists_lorentzDist_le_of_extends`: **the bound**. `N` is future one-connected (Definition 2.13), `ι : N → M` is isometric into a Hausdorff
  `M` with a continuous metric, and `ι ∘ γ` extends to `[-1, 0]` as a timelike curve. Then near the end of `γ` the distance *of `N`*
  is at most a constant times the time: `d(γ(r), γ(s)) ≤ C (s - r)` for `r₀ ≤ r < s < 0`.
* `not_extends_of_forall_exists_lt_lorentzDist`, `not_extends_of_tendsto_lorentzDist`: **the general form of Theorem 3.1**: if
  `d(γ(r), γ(s)) → ∞` as `s → 0`, for every `r ∈ [-1, 0)`, then `ι ∘ γ` does not extend to `[-1, 0]` as a timelike curve. The first asks less:
  the distance between points of `γ` arbitrarily near the end is not bounded.
* `TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist`: the same for a C^k-extension of Definition 2.15, `k ≥ 0`.

« For every `r` » is not « for one `r` »: with one starting point the statement is false, `funnelPast_counterexample`
(`MinkowskiInextendible/OneStartingPoint.lean`).

## Hypothesis checklist

| paper hypothesis (Theorems 3.1, 4.10) | here |
|---|---|
| `M̃` without a time orientation | ✓ none is asked |
| `M̃` Hausdorff, `g̃` continuous | ✓ carried |
| the curve `γ̃` timelike up to its end point | ✓ carried |
| `N` future one-connected | ✓ carried, Definition 2.13 |
| `ι` a smooth isometric embedding, onto a proper subset, in equal dimension | ⚠ weakened: isometric, of the class of the curves; injectivity, properness and the dimension of `N` are not used |
| `γ̃(0) ∉ ι(N)`; `γ` inextendible | ⚠ weakened: not used |
| connected, second countable, dimension at least 2 | ⚠ weakened: not used; the model space of `M` is finite-dimensional |
| smooth | ⚠ weakened: class C^k, `k ≠ 0` |

## SCOPE (disclosed)

* `γ` is future-directed. For a past-directed curve, use the opposite orientation, or a map of `N` that reverses the time.
* Step 3 of the paper uses the closure of the diamond; here the closed double cone, compact in the box, which contains it.
* The paper does not say why a slice of `ι ∘ Γ` in `Ũ` is future-directed for `∂/∂x₀`. It is: the slices all start at `γ̃(-s₀)`, where the orientation carried by `ι` and `∂/∂x₀`
  agree on `γ̃'`. The proof here reads it off the two ends instead.
* `C` depends on the extension; its value, `√(39/32) / κ` with `κ` the change of parameter of Lemma 2.4, is not in the statement.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-! ## 1. The confinement -/

section Confinement

variable {d : ℕ} {n m : ℕ∞ω} {ε : ℝ} {φ : OpenPartialHomeomorph M (CoordSpace d)} {s₀ s₁ : ℝ}

/-- **A timelike curve of `U` from `(-s₀, 0, …, 0)` to `(-s₁, 0, …, 0)`, `0 < s₁ < s₀`, stays in the closed double cone from `(-s₀, 0, …, 0)`
to `0`**, `U` the domain of the near-Minkowskian chart `φ`. No time orientation of `M`. -/
theorem mem_closedConeDiamond_of_curve (hn : n ≠ 0) (hm : m ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ) (h1 : 0 < s₁)
    (h2 : s₁ < s₀) {c : ℝ → M} (hc : g.IsPiecewiseTimelikeCurve m (Icc 0 1) c) (hU : ∀ u ∈ Icc (0 : ℝ) 1, c u ∈ φ.source)
    (hc0 : φ (c 0) = -s₀ • stdVec 0) (hc1 : φ (c 1) = -s₁ • stdVec 0) : ∀ u ∈ Icc (0 : ℝ) 1, φ (c u) ∈ closedConeDiamond d s₀ := by
  classical
  obtain ⟨σ, hσ⟩ := TimeOrientation.exists_isChartOrientation hn h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- the curve as a curve of `(U, g|_U)`
  let c' : ℝ → chartDomain φ := fun t ↦ if h : c t ∈ φ.source then ⟨c t, h⟩ else ⟨c 0, hU 0 h0⟩
  have hc' : EqOn (fun t ↦ (c' t).1) c (Icc 0 1) := fun t ht ↦ by simp only [c', dif_pos (hU t ht)]
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, φ (c' t) = φ (c t) := fun t ht ↦ congrArg φ (hc' ht)
  have key : ∀ x y : chartDomain φ, σ.causality.lt ⊤ x y → 5 / 8 * ‖φ y - φ x‖ < (φ y - φ x) 0 := fun x y hxy ↦
    (mem_conePlus (by norm_num)).1 ((hσ.cones hn h x y).2.1 hxy)
  have e0 : (stdVec 0 : CoordSpace d) 0 = 1 := by simp
  -- it is future-directed, since `x₀` increases from its first point to its last
  have hfut : σ.IsPiecewiseTimelike m (Icc 0 1) c' := by
    refine ((Metric.isPiecewiseTimelikeCurve_iff σ hm).1 (hc.lift_opens hc')).2.resolve_right fun h5 ↦ ?_
    have h6 := h5.lt_of_lt hm (W := ⊤) (fun _ _ ↦ trivial) h0 h1' zero_lt_one
    rw [TimeOrientation.reverse_lt_iff] at h6
    have h7 := key _ _ h6
    rw [hv 0 h0, hv 1 h1', hc0, hc1] at h7
    have h8 := (by positivity : (0 : ℝ) ≤ 5 / 8 * ‖(-s₀ • stdVec 0 - -s₁ • stdVec 0 : CoordSpace d)‖).trans_lt h7
    simp only [PiLp.sub_apply, PiLp.smul_apply, e0, smul_eq_mul] at h8
    linarith
  have hlt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → 5 / 8 * ‖φ (c t) - φ (c s)‖ < (φ (c t) - φ (c s)) 0 := by
    intro s hs t ht hst
    have := key _ _ (hfut.lt_of_lt hm (W := ⊤) (fun _ _ ↦ trivial) hs ht hst)
    rwa [hv t ht, hv s hs] at this
  intro u hu
  constructor
  · rcases hu.1.eq_or_lt with rfl | h5
    · rw [hc0]; simp
    · have h7 := hlt 0 h0 u hu h5
      rw [hc0, neg_smul, sub_neg_eq_add] at h7
      simpa using h7.le
  · have h8 : 5 / 8 * ‖φ (c 1)‖ ≤ -φ (c 1) 0 := by
      rw [hc1, norm_smul]; simp [abs_of_pos h1]; linarith
    rcases hu.2.eq_or_lt with rfl | h5
    · exact h8
    · have h7 := hlt u hu 1 h1' h5
      rw [PiLp.sub_apply] at h7
      have h9 : ‖φ (c u)‖ ≤ ‖φ (c 1)‖ + ‖φ (c 1) - φ (c u)‖ := by
        have := norm_sub_le (φ (c 1)) (φ (c 1) - φ (c u)); rwa [sub_sub_cancel] at this
      linarith

/-- **The confinement of Step 3** (`:621`), with no time orientation of `M`, Hausdorff: `H` is a continuous family of timelike curves
over `[0, 1]`, from the point `(-s₀, 0, …, 0)` of the chart to the point `(-s₁, 0, …, 0)`, `0 < s₁ < s₀ < ε`. If the curve `H(0, ·)` is in the domain
of the chart, all are. -/
theorem timelikeHomotopy_mapsTo_chart [T2Space M] (hn : n ≠ 0) (hm : m ≠ 0) (h : g.IsNearMinkowskiChart n (coneDelta d) ε φ)
    (h1 : 0 < s₁) (h2 : s₁ < s₀) (h3 : s₀ < ε) {H : ℝ → ℝ → M}
    (hH : ContinuousOn (uncurry H) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, g.IsPiecewiseTimelikeCurve m (Icc 0 1) (H t))
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1, H t 0 = φ.symm (-s₀ • stdVec 0)) (h5 : ∀ t ∈ Icc (0 : ℝ) 1, H t 1 = φ.symm (-s₁ • stdVec 0))
    (h0 : ∀ u ∈ Icc (0 : ℝ) 1, H 0 u ∈ φ.source) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, H t u ∈ φ.source := by
  -- `K`, the points of `U` in the closed double cone, is compact, so closed in `M`
  obtain ⟨hK, hKb⟩ := isCompact_closedConeDiamond (d := d) (s := s₀) (ε := ε) ⟨h1.trans h2, h3⟩
  have hKt : closedConeDiamond d s₀ ⊆ φ.target := fun y hy ↦ h.mem_target.2 (hKb hy)
  set K : Set M := φ.symm '' closedConeDiamond d s₀ with hKdef
  have hKc : IsClosed K := (hK.image_of_continuousOn (φ.continuousOn_symm.mono hKt)).isClosed
  have hKs : K ⊆ φ.source := by rintro _ ⟨y, hy, rfl⟩; exact φ.map_target (hKt hy)
  have ht0 : -s₀ • stdVec 0 ∈ φ.target := h.mem_target.2 (neg_smul_mem_coordBox ⟨h1.trans h2, h3⟩)
  have ht1 : -s₁ • stdVec 0 ∈ φ.target := h.mem_target.2 (neg_smul_mem_coordBox ⟨h1, h2.trans h3⟩)
  let X := Icc (0 : ℝ) 1
  let f : X × X → M := fun z ↦ H z.1 z.2
  have hf : Continuous f := hH.comp_continuous (f := fun z : X × X ↦ ((z.1 : ℝ), (z.2 : ℝ))) (by fun_prop) fun z ↦ ⟨z.1.2, z.2.2⟩
  -- `S`, the paper's `I`: in `U` or in `K` is the same
  let S : Set X := {t | ∀ u, f (t, u) ∈ φ.source}
  have hS : S = {t | ∀ u, f (t, u) ∈ K} := by
    refine Subset.antisymm (fun t ht u ↦ ?_) fun t ht u ↦ hKs (ht u)
    exact ⟨_, mem_closedConeDiamond_of_curve hn hm h h1 h2 (hc t t.2) (fun u hu ↦ ht ⟨u, hu⟩) (by rw [h4 t t.2, φ.right_inv ht0])
      (by rw [h5 t t.2, φ.right_inv ht1]) u u.2, φ.left_inv (ht u)⟩
  have hcl : IsClosed S := by
    rw [hS, setOf_forall]
    exact isClosed_iInter fun u ↦ hKc.preimage (hf.comp (by fun_prop))
  have hop : IsOpen S := by
    have h6 : Sᶜ = Prod.fst '' (f ⁻¹' φ.sourceᶜ) := by ext t; simp [S, f]
    rw [← isClosed_compl_iff, h6]
    exact isClosedMap_fst_of_compactSpace _ (φ.open_source.isClosed_compl.preimage hf)
  haveI : PreconnectedSpace X := Subtype.preconnectedSpace isPreconnected_Icc
  have h7 : S = univ := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨0, left_mem_Icc.2 zero_le_one⟩, fun u ↦ h0 u u.2⟩
  intro t ht u hu
  exact (h7 ▸ mem_univ (⟨t, ht⟩ : X) : (⟨t, ht⟩ : X) ∈ S) ⟨u, hu⟩

end Confinement

/-! ## 2. The bound on the distance, and the general form of Theorem 3.1 -/

section General

variable [FiniteDimensional ℝ E] [T2Space M] {k : ℕ∞} [IsManifold 𝓘(ℝ, E) k M]
  {E₁ : Type u'} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {N : Type v'} [TopologicalSpace N] [ChartedSpace E₁ N]
  [IsManifold 𝓘(ℝ, E₁) 1 N] {gN : Metric E₁ N} {τ : TimeOrientation gN} {ι : N → M} {γ : ℝ → N}

/-- **The bound on the distance of `N` near the end of a curve that extends** (Steps 1 and 3 of the proof of Theorem 3.1). `(N, gN)` is future
one-connected (Definition 2.13), `ι : N → M` is isometric into a Hausdorff manifold with a continuous metric and no time orientation, `γ : [-1, 0) → N` is a
future-directed timelike curve, and `ι ∘ γ` is the restriction of a timelike curve over `[-1, 0]`. Then there are `r₀ ∈ [-1, 0)` and `C > 0` with
`d(γ(r), γ(s)) ≤ C (s - r)` for `r₀ ≤ r < s < 0`. -/
theorem exists_lorentzDist_le_of_extends (hk : k ≠ 0) (hι : gN.IsIsometricMap g ι) (hιk : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) k ι)
    (hN : τ.IsFutureOneConnected k) (hγ : τ.IsFutureDirectedCurve k (Ico (-1) 0) γ)
    (hext : ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve k (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0)) :
    ∃ r₀ ∈ Ico (-1 : ℝ) 0, ∃ C > (0 : ℝ), ∀ r s, r₀ ≤ r → r < s → s < 0 →
      τ.lorentzDist k (γ r) (γ s) ≤ ENNReal.ofReal (C * (s - r)) := by
  obtain ⟨γ', h1, h2⟩ := hext
  have hk' : (k : ℕ∞ω) ≠ 0 := by exact_mod_cast hk
  -- the dimension of `M` is not zero
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ E = d + 1 := by
    obtain ⟨t, ht, -⟩ := g.signature (γ' 0)
    have ht0 : (t : E) ≠ 0 := by
      rintro rfl
      simp at ht
    haveI : Nontrivial E := ⟨⟨t, 0, ht0⟩⟩
    exact ⟨_, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
  -- the chart of Steps 1.1–1.3
  obtain ⟨κ, hκ, h3⟩ := g.exists_chart_step_1_3 hd hk h1
  obtain ⟨ε, φ, h4, -, -, -, h7, -, -⟩ := h3 univ univ_mem
  have hε := h4.pos
  have haxis : ∀ r, κ * -(ε / 2) ≤ r → r < 0 → r ∈ Ico (-1 : ℝ) 0 ∧ 0 < -(r / κ) ∧ -(r / κ) < ε ∧ ι (γ r) ∈ φ.source ∧
      φ (ι (γ r)) = -(-(r / κ)) • stdVec 0 := by
    intro r hr hr0
    have e1 : κ * (r / κ) = r := by field_simp
    have h8 : r / κ < 0 := div_neg_of_neg_of_pos hr0 hκ
    have h9 : -(ε / 2) ≤ r / κ := by rw [le_div_iff₀ hκ]; linarith
    obtain ⟨h10, h11, h12⟩ := h7 (r / κ) ⟨by linarith, h8.le⟩
    rw [e1] at h10 h11 h12
    have h13 : r ∈ Ico (-1 : ℝ) 0 := ⟨h10.1, hr0⟩
    rw [h2 h13] at h11 h12
    exact ⟨h13, by linarith, by linarith, h11, by rw [h12, neg_neg]⟩
  refine ⟨κ * -(ε / 2), (haxis _ le_rfl (by nlinarith)).1, √(39 / 32) / κ, by positivity, fun r s hr hrs hs ↦ ?_⟩
  obtain ⟨hrI, hr1, hr2, hrU, hrφ⟩ := haxis r hr (hrs.trans hs)
  obtain ⟨hsI, hs1, -, hsU, hsφ⟩ := haxis s (hr.trans hrs.le) hs
  have hsr : -(s / κ) < -(r / κ) := neg_lt_neg (div_lt_div_of_pos_right hrs hκ)
  -- a curve `c` of `N` from `γ(r)` to `γ(s)`, and the homotopy from `γ|[r, s]` to it
  refine TimeOrientation.lorentzDist_le fun c hc hc0 hc1 ↦ ENNReal.ofReal_le_ofReal ?_
  have hsub : Icc r s ⊆ Ico (-1) 0 := fun t ht ↦ ⟨hrI.1.trans ht.1, ht.2.trans_lt hs⟩
  have htime : ∀ u ∈ Icc (0 : ℝ) 1, (s - r) * u + r ∈ Icc r s := fun u hu ↦ by
    have := sub_pos.2 hrs
    exact ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hγ1 : τ.IsFutureDirectedCurve k (Icc 0 1) fun u ↦ γ ((s - r) * u + r) := by
    have h13 := (((TimeOrientation.isFutureDirectedCurve_iff hk').1 hγ).2.mono hsub ordConnected_Icc).comp_affine hk' (sub_pos.2 hrs) r
    refine (TimeOrientation.isFutureDirectedCurve_iff hk').2 ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, ?_⟩
    convert h13 using 1
    ext u
    refine ⟨htime u, fun ⟨h5, h6⟩ ↦ ?_⟩
    have := sub_pos.2 hrs
    constructor <;> nlinarith
  obtain ⟨-, -, -, -, Γ, hΓ⟩ := hN (γ r) (γ s) _ c hγ1 (by simp) (by simp) hc hc0 hc1
  -- `ι ∘ Γ` stays in the chart
  have hconf := timelikeHomotopy_mapsTo_chart hk' hk' h4 hs1 hsr hr2 (H := fun t u ↦ ι (Γ t u))
    (hι.contMDiff.continuous.comp_continuousOn hΓ.continuousOn)
    (fun t ht ↦ hι.isPiecewiseTimelikeCurve_comp τ hk' hιk (hΓ.futureDirected t ht).1)
    (fun t ht ↦ by rw [hΓ.source t ht, ← hrφ, φ.left_inv hrU]; simp)
    (fun t ht ↦ by rw [hΓ.target t ht, ← hsφ, φ.left_inv hsU]; simp)
    (fun u hu ↦ by
      have hv := htime u hu
      rw [hΓ.eqOn_zero hu]
      exact (haxis _ (hr.trans hv.1) (hv.2.trans_lt hs)).2.2.2.1)
  -- so `c` is not longer than the bound of Step 1.3
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h15 := hι.lorentzLength_le_chart τ hιk h4 hk' hk' le_rfl zero_lt_one hc.1 fun u hu ↦ by
    have := hconf 1 hone u hu; rwa [hΓ.eqOn_one hu] at this
  rw [hc0, hc1, hrφ, hsφ, chartSpeed_coneDelta] at h15
  refine h15.trans_eq ?_
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_true, mul_one, neg_neg]
  rw [abs_of_pos (by linarith)]
  field_simp

/-- **The general form of Theorem 3.1, with the weaker hypothesis on the distance**: if arbitrarily near the end of `γ` the distance between two points
of `γ` is not bounded, then `ι ∘ γ` is not the restriction of a timelike curve over `[-1, 0]`. -/
theorem not_extends_of_forall_exists_lt_lorentzDist (hk : k ≠ 0) (hι : gN.IsIsometricMap g ι)
    (hιk : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) k ι) (hN : τ.IsFutureOneConnected k) (hγ : τ.IsFutureDirectedCurve k (Ico (-1) 0) γ)
    (hdist : ∀ r₀ ∈ Ico (-1 : ℝ) 0, ∀ C : ℝ, ∃ r s, r₀ ≤ r ∧ r < s ∧ s < 0 ∧ ENNReal.ofReal C < τ.lorentzDist k (γ r) (γ s)) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve k (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  intro hext
  obtain ⟨r₀, hr₀, C, hC, h⟩ := exists_lorentzDist_le_of_extends hk hι hιk hN hγ hext
  obtain ⟨r, s, h1, h2, h3, h4⟩ := hdist r₀ hr₀ C
  refine absurd ((h r s h1 h2 h3).trans (ENNReal.ofReal_le_ofReal ?_)) (not_le.2 h4)
  nlinarith [hr₀.1]

/-- **The general form of Theorem 3.1.** `(N, gN)` is future one-connected (Definition 2.13); `γ : [-1, 0) → N` is a future-directed timelike curve with
`d(γ(r), γ(s)) → ∞` as `s → 0`, **for every** `r ∈ [-1, 0)`; `ι : N → M` is isometric into a Hausdorff manifold with a continuous metric, which
has no time orientation. Then `ι ∘ γ` is not the restriction of a timelike curve over `[-1, 0]`. -/
theorem not_extends_of_tendsto_lorentzDist (hk : k ≠ 0) (hι : gN.IsIsometricMap g ι) (hιk : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E) k ι)
    (hN : τ.IsFutureOneConnected k) (hγ : τ.IsFutureDirectedCurve k (Ico (-1) 0) γ)
    (hdist : ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ τ.lorentzDist k (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤)) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve k (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) :=
  not_extends_of_forall_exists_lt_lorentzDist hk hι hιk hN hγ fun r₀ hr₀ C ↦ by
    obtain ⟨s, hs, hs'⟩ := (((hdist r₀ hr₀).eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := C)))).and
      (Ioo_mem_nhdsLT hr₀.2)).exists
    exact ⟨r₀, s, le_rfl, hs'.1, hs'.2, hs⟩

end General

/-- **The general form of Theorem 3.1 for the extensions of Definition 2.15**, as the proof of Theorem 4.10 uses it: `ι : N → M` is a C^k-extension of
`(N, gN)`, `k ≥ 0`, and `(N, gN)` is future one-connected. A future-directed timelike curve `γ : [-1, 0) → N` with `d(γ(r), γ(s)) → ∞` as `s → 0`, for
every `r ∈ [-1, 0)`, is not such that `ι ∘ γ` extends to `[-1, 0]` as a timelike curve. No time orientation of `M`. -/
theorem TimeOrientation.IsCkExtension.not_extends_of_tendsto_lorentzDist
    {E₁ : Type u'} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {N : Type v'} [TopologicalSpace N] [ChartedSpace E₁ N]
    [IsManifold 𝓘(ℝ, E₁) 1 N] {gN : Metric E₁ N} {τ : TimeOrientation gN} {ι : N → M} {γ : ℝ → N} {k : ℕ∞} (h : τ.IsCkExtension g k ι)
    (hN : τ.IsFutureOneConnected ∞) (hγ : τ.IsFutureDirectedCurve ∞ (Ico (-1) 0) γ)
    (hdist : ∀ r ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ τ.lorentzDist ∞ (γ r) (γ s)) (𝓝[<] 0) (𝓝 ⊤)) :
    ¬ ∃ γ' : ℝ → M, g.IsPiecewiseTimelikeCurve ∞ (Icc (-1) 0) γ' ∧ EqOn γ' (fun s ↦ ι (γ s)) (Ico (-1) 0) := by
  haveI := h.setting.finiteDimensional
  haveI := h.setting.smooth
  haveI := h.setting.t2
  exact Lorentz.not_extends_of_tendsto_lorentzDist (k := ⊤) (by simp) h.isIsometricMap h.contMDiff hN hγ hdist

end Lorentz
