import GX.Lorentz.StaticDomainCausal

/-!
# BBS § 6.1, research, model-free: near a point of the vertical line of a static diamond, a closed achronal set with open projection is the graph of a 1-Lipschitz function, extended over the line, which separates the diamond

Target `T-bbs-s6-closure-graph` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N42 § 4a, with N17 § 5). No ledger label of its own: **nothing is
marked**. It is the model-free core of the edgelessness half of
`bbslem:closure_closed_edgeless_achronal` at a line point (`GX/BBS/ClosureAchronal.lean`, SCOPE
(a)); the curve bridge is `T-bbs-s6-particle-static-curves`, the assembly
`T-bbs-s6-closure-lemma`. Imports the strict `GX.Lorentz.StaticDomainCausal` only (lean-causal
through it, DEC-33).

> The acausal subset is then the graph of a $1$-Lipschitz map $\varphi$ over the disk minus the
> wedge. (`colI_v1.tex` l.2352–2353)

> This extension over the entire $D \setminus \{ 0 \}$ is then clearly $1$-Lipschitz. It
> therefore extends to $0$. (`colI_v1.tex` l.2359–2360)

> **§ 4a, model-free.** Steps (L)–(K) and the separation in (E), stated for: `X` a metric space,
> `a ∈ X`, `t₀ ∈ ℝ`, `r > 0`; `S′ ⊆ ℝ × X` a subset of the diamond off the vertical through `a`,
> relatively closed there; the Lipschitz bound (L) on `S′`, the openness (O) of its projection,
> `(t₀, a) ∈ closure S′`; the punctured ball `B(a, r/2) ∖ {a}` preconnected. Conclusion: a
> 1-Lipschitz `f̄ : X → ℝ` with `f̄ a = t₀`, the graph equality, and the separation for every
> continuous path in the small diamond. Plus the instance for `H_α`:
> `SphHemiCone.isPreconnected_ball_diff_apex`. (N42 § 4a, **[r]**)

## Main declarations

* § 1 **The static diamond** `D_r = {|t − t₀| < r − d(a, x)}`: `GX.StaticGraph.staticDiamond`
  (an `Opens (ℝ × X)`, defined as the strict `GX.staticDomain` of the two 1-Lipschitz bounds),
  `GX.StaticGraph.mem_staticDiamond`.
* § 2 **Chronological convexity** (X metric geodesic): `GX.StaticGraph.staticDomain_lt_iff` —
  for `f, g` 1-Lipschitz and `p, q` in the static domain `W = {−g < t < f}`,
  `p ≪_W q ↔ d(x_p, x_q) < t_q − t_p` for `staticCausality X` (the chronological analogue of
  the strict `staticDomain_causallyConvexIn`); `GX.StaticGraph.staticDiamond_lt_iff`, its
  instance on `D_r`.
* § 3 **The graph lemma.** `GX.StaticGraph.diamondOverHalfBall a t₀ r = D_r ∩ (ℝ × B(a, r/2))`
  (the « diamond over `B(a, r/2)` », `D′`), and **`GX.StaticGraph.exists_lipschitz_graph`**:
  under the hypotheses of § 4a (with `r > 0` dropped: it follows), there is a 1-Lipschitz
  `f̄ : X → ℝ` with `f̄ a = t₀` such that (1) `closure S′ ∩ D′` is the graph of `f̄` over
  `B(a, r/2)`; (2) a point `p ∈ D′` lies in `closure S′` iff `t_p = f̄(x_p)`; (3) every
  preconnected `K ⊆ D′` with a point below the graph and a point above it meets `closure S′`.
  Corollaries: `GX.StaticGraph.exists_mem_closure_of_continuousOn` (every continuous path in
  `D′` over a preconnected parameter set from `{t < f̄ ∘ x}` to `{t > f̄ ∘ x}` meets
  `closure S′`), `GX.StaticGraph.lt_of_lt_sub_dist`, `GX.StaticGraph.lt_of_add_dist_lt` and
  `GX.StaticGraph.lt_of_staticLt` (the points of `I⁻(t₀, a)` lie strictly below every 1-Lipschitz
  `f̄` with `f̄ a = t₀`, and dually: the two ends of (E)).
* § 4 **The instance for `H_α`**: **`GX.SphHemiCone.isPreconnected_ball_diff_apex`** (every
  `α`, every radius: the image of `]0, R] × ℝ/αℤ` in polar coordinates, a union of a chain);
  `GX.StaticGraph.exists_lipschitz_graph_slice` (the hypotheses of § 3 hold for the punctured
  slice `{0} × (B(apex, ρ) ∖ {apex})` of `ℝ × H_α`, every `α`, `0 < ρ`: a non-vacuous
  instance); `GX.StaticGraph.real_halfSlice_needs_preconnected` (in `ℝ × ℝ` the conclusion fails for
  the half slice `{0} × ]0, 1[`, whose punctured ball `]−1/2, 1/2[ ∖ {0}` is not preconnected:
  the hypothesis (K) cannot be dropped).

## Hypothesis checklist

| N42 § 4a / roadmap | here |
|---|---|
| `X` a metric space | ✓ carried (`MetricSpace`); § 2 also asks `Causal.GeodesicSpace X`, as `staticCausality` does |
| `a ∈ X`, `t₀ ∈ ℝ`, `r > 0` | ✓; ⚠ weakened: `r > 0` not assumed (it follows from `(t₀, a) ∈ closure S′`) |
| `S′ ⊆ D_r ∖ (ℝ × {a})`, relatively closed there | ✓ carried, the latter as `closure S′ ∩ (D_r ∖ ℝ × {a}) ⊆ S′` |
| (L) `|t_p − t_q| ≤ d(x_p, x_q)` on `S′` | ✓ carried |
| (O) the projection of `S′` open | ✓ carried (`IsOpen (Prod.snd '' S′)`) |
| `(t₀, a) ∈ closure S′` | ✓ carried |
| (K) `B(a, r/2) ∖ {a}` preconnected | ✓ carried; necessary (`real_halfSlice_needs_preconnected`) |
| 1-Lipschitz `f̄`, `f̄ a = t₀`, graph over `B(a, r/2)` is `closure S′ ∩ D′` | ✓ |
| every continuous path in `D′` from below to above meets it | ✓, generalised: every preconnected subset of `D′` |
| (i) static diamond chronologically convex | ✓, generalised: every static domain `{−g < t < f}`, `f, g` 1-Lipschitz, as an iff |
| (ii) `SphHemiCone.isPreconnected_ball_diff_apex` | ✓ every `α` (no `0 < α`), every radius |

## SCOPE (disclosed)

* **(a) Reading of `D′`.** « The diamond over `B(a, r/2)` » is read as `D_r ∩ (ℝ × B(a, r/2))`.
  Under this reading the graph of `f̄` over the whole of `B(a, r/2)` lies in `D′`
  (`|f̄ − t₀| ≤ d(a, ·) < r/2 < r − d(a, ·)`), which the graph equality needs; the smaller
  symmetric diamond `D_{r/2}` is a subset of `D′`, so clause (2) of
  `exists_lipschitz_graph` restricts to it (and to every subset of `D′`).
* **(b) No model here.** The transfer to a particle structure (the `ChartIso` and the curves of
  record) is `T-bbs-s6-particle-static-curves`; the assembly is `T-bbs-s6-closure-lemma`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Real TopologicalSpace Metric

namespace GX

namespace StaticGraph

variable {X : Type*} [MetricSpace X]

/-! ## 1. The static diamond -/

/-- The two bounds of the diamond are 1-Lipschitz. -/
theorem lipschitzWith_diamondBound (a : X) (c : ℝ) : LipschitzWith 1 fun x : X => c - dist a x :=
  LipschitzWith.mk_one fun x y => by
    rw [Real.dist_eq, show c - dist a x - (c - dist a y) = -(dist x a - dist y a) by
      rw [dist_comm a x, dist_comm a y]; ring, abs_neg]
    exact abs_dist_sub_le x y a

/-- **The static diamond** `D_r = {(t, x) | |t − t₀| < r − d(a, x)}` of `ℝ × X` about `(t₀, a)`,
as the static domain `{−g < t < f}` with `f = (t₀ + r) − d(a, ·)`, `g = (r − t₀) − d(a, ·)`. -/
def staticDiamond (a : X) (t₀ r : ℝ) : Opens (ℝ × X) :=
  staticDomain (fun x => (r - t₀) - dist a x) (fun x => (t₀ + r) - dist a x)
    (lipschitzWith_diamondBound a _).continuous (lipschitzWith_diamondBound a _).continuous

theorem mem_staticDiamond {a : X} {t₀ r : ℝ} {p : ℝ × X} :
    p ∈ staticDiamond a t₀ r ↔ |p.1 - t₀| < r - dist a p.2 := by
  rw [staticDiamond, mem_staticDomain, abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-! ## 2. Chronological convexity -/

section Convex

variable [Causal.GeodesicSpace X] {f g : X → ℝ}

/-- **A static domain is chronologically convex**: for `f, g` 1-Lipschitz and `p, q` in
`W = {−g < t < f}`, `p ≪_W q` for `staticCausality X` iff `d(x_p, x_q) < t_q − t_p`; the geodesic
segment from `p` to `q` stays in `W`, since `f(γ τ) − τ ≥ f(x_q) − t_q` and
`g(γ τ) + τ ≥ g(x_p) + t_p` along it. -/
theorem staticDomain_lt_iff (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f) {p q : ℝ × X}
    (hp : p ∈ staticDomain g f hg.continuous hf.continuous)
    (hq : q ∈ staticDomain g f hg.continuous hf.continuous) :
    (Causal.staticCausality X).lt (staticDomain g f hg.continuous hf.continuous) p q ↔
      dist p.2 q.2 < q.1 - p.1 := by
  show Causal.staticLt _ p q ↔ _
  refine ⟨Causal.staticLt.dist_lt, fun hd => ?_⟩
  rw [mem_staticDomain] at hp hq
  have hlt : p.1 < q.1 := by linarith [dist_nonneg (x := p.2) (y := q.2)]
  obtain ⟨γ, h0, h1, hγ⟩ := Causal.exists_lipOn_segment hlt
  have hK : dist p.2 q.2 / (q.1 - p.1) < 1 := (div_lt_one (sub_pos.2 hlt)).2 hd
  refine ⟨hlt, _, hK, γ, h0, h1, hγ, fun τ hτ => ?_⟩
  rw [SetLike.mem_coe, mem_staticDomain]
  have e1 := hγ τ hτ q.1 ⟨hlt.le, le_rfl⟩
  have e2 := hγ p.1 ⟨le_rfl, hlt.le⟩ τ hτ
  rw [h1] at e1
  rw [h0] at e2
  rw [abs_of_nonpos (by linarith [hτ.2])] at e1
  rw [abs_of_nonpos (by linarith [hτ.1])] at e2
  have m1 := mul_le_of_le_one_left (by linarith [hτ.2] : (0 : ℝ) ≤ -(τ - q.1)) hK.le
  have m2 := mul_le_of_le_one_left (by linarith [hτ.1] : (0 : ℝ) ≤ -(p.1 - τ)) hK.le
  have l1 := StaticDomainCausal.le_add_dist_of_lipschitzWith hf q.2 (γ τ)
  have l2 := StaticDomainCausal.le_add_dist_of_lipschitzWith hg p.2 (γ τ)
  rw [dist_comm] at l1
  constructor <;> linarith [hp.1, hq.2]

/-- **A static diamond is chronologically convex**: two points of `D_r` with
`t_q − t_p > d(x_p, x_q)` are `≪` inside `D_r`. -/
theorem staticDiamond_lt_iff {a : X} {t₀ r : ℝ} {p q : ℝ × X} (hp : p ∈ staticDiamond a t₀ r)
    (hq : q ∈ staticDiamond a t₀ r) :
    (Causal.staticCausality X).lt (staticDiamond a t₀ r) p q ↔ dist p.2 q.2 < q.1 - p.1 :=
  staticDomain_lt_iff (lipschitzWith_diamondBound a _) (lipschitzWith_diamondBound a _) hp hq

end Convex

/-! ## 3. The graph lemma -/

/-- **The diamond over `B(a, r/2)`**: `D′ = D_r ∩ (ℝ × B(a, r/2))`. -/
def diamondOverHalfBall (a : X) (t₀ r : ℝ) : Set (ℝ × X) :=
  {p | p ∈ staticDiamond a t₀ r ∧ dist p.2 a < r / 2}

theorem isOpen_diamondOverHalfBall (a : X) (t₀ r : ℝ) : IsOpen (diamondOverHalfBall a t₀ r) :=
  (staticDiamond a t₀ r).isOpen.inter
    (isOpen_lt (continuous_snd.dist continuous_const) continuous_const)

/-- **The graph lemma at a point of the line** (N42 § 4a, steps (L)–(K) and the separation of
(E)). Let `S ⊆ D_r ∖ (ℝ × {a})` be relatively closed there, with `|t_p − t_q| ≤ d(x_p, x_q)` on
`S`, an open projection, and `(t₀, a) ∈ closure S`, and let `B(a, r/2) ∖ {a}` be preconnected.
Then there is a 1-Lipschitz `f : X → ℝ` with `f a = t₀` such that
(1) the graph of `f` over `B(a, r/2)` is `closure S ∩ D′`;
(2) a point `p ∈ D′` lies in `closure S` iff `t_p = f(x_p)`;
(3) every preconnected `K ⊆ D′` with a point below the graph and a point above it meets
`closure S`. -/
theorem exists_lipschitz_graph {a : X} {t₀ r : ℝ} {S : Set (ℝ × X)}
    (hSD : S ⊆ (staticDiamond a t₀ r : Set (ℝ × X)) \ {p | p.2 = a})
    (hSc : closure S ∩ ((staticDiamond a t₀ r : Set (ℝ × X)) \ {p | p.2 = a}) ⊆ S)
    (hL : ∀ p ∈ S, ∀ q ∈ S, |p.1 - q.1| ≤ dist p.2 q.2)
    (hO : IsOpen (Prod.snd '' S))
    (hcl : (t₀, a) ∈ closure S)
    (hK : IsPreconnected (ball a (r / 2) \ {a})) :
    ∃ f : X → ℝ, LipschitzWith 1 f ∧ f a = t₀ ∧
      (fun x => (f x, x)) '' ball a (r / 2) = closure S ∩ diamondOverHalfBall a t₀ r ∧
      (∀ p ∈ diamondOverHalfBall a t₀ r, p ∈ closure S ↔ p.1 = f p.2) ∧
      ∀ K ⊆ diamondOverHalfBall a t₀ r, IsPreconnected K →
        (∃ p ∈ K, p.1 < f p.2) → (∃ q ∈ K, f q.2 < q.1) → (K ∩ closure S).Nonempty := by
  -- (L) passes to the closure
  have hLc : ∀ p ∈ closure S, ∀ q ∈ closure S, |p.1 - q.1| ≤ dist p.2 q.2 := by
    have hC : IsClosed {z : (ℝ × X) × (ℝ × X) | |z.1.1 - z.2.1| ≤ dist z.1.2 z.2.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro p hp q hq
    have hsub : closure (S ×ˢ S) ⊆ _ := closure_minimal (fun z hz => hL _ hz.1 _ hz.2) hC
    rw [closure_prod_eq] at hsub
    exact hsub (show (p, q) ∈ closure S ×ˢ closure S from ⟨hp, hq⟩)
  -- the function on the projection of `closure S`, then its McShane extension
  classical
  let g : X → ℝ := fun x => if h : ∃ p ∈ closure S, p.2 = x then h.choose.1 else 0
  have hg : ∀ p ∈ closure S, g p.2 = p.1 := by
    intro p hp
    have h : ∃ q ∈ closure S, q.2 = p.2 := ⟨p, hp, rfl⟩
    simp only [g, dif_pos h]
    have := hLc _ h.choose_spec.1 p hp
    rw [h.choose_spec.2, dist_self] at this
    linarith [abs_nonneg (h.choose.1 - p.1), abs_sub_le_iff.1 this]
  have hgL : LipschitzOnWith 1 g (Prod.snd '' closure S) := by
    refine LipschitzOnWith.mk_one ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hg p hp, hg q hq, Real.dist_eq]
    exact hLc p hp q hq
  obtain ⟨f, hf, hfg⟩ := hgL.extend_real
  have hfc : ∀ p ∈ closure S, f p.2 = p.1 := fun p hp =>
    (hfg ⟨p, hp, rfl⟩).symm.trans (hg p hp)
  have hfa : f a = t₀ := hfc _ hcl
  have hfb : ∀ x, |f x - t₀| ≤ dist x a := fun x => by
    have := hf.dist_le_mul x a
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, hfa] at this
  -- `r > 0`
  obtain ⟨p₀, hp₀⟩ := closure_nonempty_iff.1 ⟨_, hcl⟩
  have hp₀D := (hSD hp₀).1
  rw [SetLike.mem_coe, mem_staticDiamond] at hp₀D
  have hr : 0 < r := by linarith [abs_nonneg (p₀.1 - t₀), dist_nonneg (x := a) (y := p₀.2)]
  -- the graph over `B(a, r/2)` lies in `D′`
  have hmem : ∀ x ∈ ball a (r / 2), (f x, x) ∈ diamondOverHalfBall a t₀ r := by
    intro x hx
    rw [mem_ball] at hx
    refine ⟨?_, hx⟩
    rw [mem_staticDiamond, dist_comm]
    linarith [hfb x]
  -- (K): the projection of `S` covers the punctured ball
  have hcov : ball a (r / 2) \ {a} ⊆ Prod.snd '' S := by
    refine hK.subset_of_closure_inter_subset hO ?_ ?_
    · obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hcl (r / 2) (by linarith)
      have hb2 : dist b.2 a < r / 2 := by
        rw [dist_comm]
        exact lt_of_le_of_lt (by rw [Prod.dist_eq]; exact le_max_right _ _) hd
      exact ⟨b.2, ⟨hb2, (hSD hb).2⟩, b, hb, rfl⟩
    · rintro x ⟨hxc, hxb, hxa⟩
      have himg : (fun y => (f y, y)) '' Prod.snd '' S ⊆ S := by
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        show (f p.2, p.2) ∈ S
        rw [hfc p (subset_closure hp)]
        exact hp
      have hx : (f x, x) ∈ closure S :=
        closure_mono himg (image_closure_subset_closure_image (hf.continuous.prodMk continuous_id)
          ⟨x, hxc, rfl⟩)
      exact ⟨_, hSc ⟨hx, (hmem x hxb).1, hxa⟩, rfl⟩
  -- (2)
  have h2 : ∀ p ∈ diamondOverHalfBall a t₀ r, p ∈ closure S ↔ p.1 = f p.2 := by
    intro p hp
    refine ⟨fun h => (hfc p h).symm, fun h => ?_⟩
    by_cases hpa : p.2 = a
    · have : p = (t₀, a) := Prod.ext (by rw [h, hpa, hfa]) hpa
      rw [this]; exact hcl
    · obtain ⟨q, hq, hqp⟩ := hcov ⟨hp.2, hpa⟩
      have : p = q := Prod.ext (by rw [h, ← hqp, hfc q (subset_closure hq)]) hqp.symm
      rw [this]; exact subset_closure hq
  refine ⟨f, hf, hfa, ?_, h2, ?_⟩
  · ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(h2 _ (hmem x hx)).2 rfl, hmem x hx⟩
    · rintro ⟨hpS, hpD⟩
      exact ⟨p.2, hpD.2, Prod.ext (hfc p hpS) rfl⟩
  · intro K hKD hKc ⟨p, hpK, hp⟩ ⟨q, hqK, hq⟩
    have hφ : Continuous fun z : ℝ × X => z.1 - f z.2 := by
      have := hf.continuous; fun_prop
    obtain ⟨z, hzK, hz⟩ := hKc.intermediate_value hpK hqK hφ.continuousOn
      (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc (p.1 - f p.2) (q.1 - f q.2))
    exact ⟨z, hzK, (h2 z (hKD hzK)).2 (by linarith)⟩

/-- **The separation for paths**: a path continuous on a preconnected parameter set `I`, with
values in `D′`, from a point below the graph of `f` to a point above it, meets `closure S`;
`f` and `closure S` as in clause (2) of `exists_lipschitz_graph`. -/
theorem exists_mem_closure_of_continuousOn {a : X} {t₀ r : ℝ} {S : Set (ℝ × X)} {f : X → ℝ}
    (hf : Continuous f)
    (hgraph : ∀ p ∈ diamondOverHalfBall a t₀ r, p ∈ closure S ↔ p.1 = f p.2)
    {I : Set ℝ} (hI : IsPreconnected I) {γ : ℝ → ℝ × X} (hγ : ContinuousOn γ I)
    (hγD : ∀ s ∈ I, γ s ∈ diamondOverHalfBall a t₀ r) {s₀ s₁ : ℝ} (hs₀ : s₀ ∈ I) (hs₁ : s₁ ∈ I)
    (h₀ : (γ s₀).1 < f (γ s₀).2) (h₁ : f (γ s₁).2 < (γ s₁).1) :
    ∃ s ∈ I, γ s ∈ closure S := by
  have hφ : Continuous fun z : ℝ × X => z.1 - f z.2 := by fun_prop
  obtain ⟨s, hsI, hs⟩ := hI.intermediate_value hs₀ hs₁ (hφ.comp_continuousOn hγ)
    (⟨by simp only [Function.comp]; linarith, by simp only [Function.comp]; linarith⟩ :
      (0 : ℝ) ∈ Icc _ _)
  exact ⟨s, hsI, (hgraph _ (hγD s hsI)).2 (by simp only [Function.comp] at hs; linarith)⟩

/-- A point strictly below the past cone of `(t₀, a)` lies strictly below every 1-Lipschitz `f`
with `f a = t₀`. -/
theorem lt_of_lt_sub_dist {a : X} {t₀ : ℝ} {f : X → ℝ} (hf : LipschitzWith 1 f) (hfa : f a = t₀)
    {p : ℝ × X} (hp : p.1 < t₀ - dist a p.2) : p.1 < f p.2 := by
  have := StaticDomainCausal.le_add_dist_of_lipschitzWith hf a p.2
  rw [hfa] at this
  linarith

/-- Dually, a point strictly above the future cone of `(t₀, a)` lies strictly above `f`. -/
theorem lt_of_add_dist_lt {a : X} {t₀ : ℝ} {f : X → ℝ} (hf : LipschitzWith 1 f) (hfa : f a = t₀)
    {p : ℝ × X} (hp : t₀ + dist a p.2 < p.1) : f p.2 < p.1 := by
  have := StaticDomainCausal.le_add_dist_of_lipschitzWith hf p.2 a
  rw [hfa, dist_comm] at this
  linarith

/-- **The two ends of (E)**: a point of `I⁻_W(t₀, a)` lies strictly below `f`, a point of
`I⁺_W(t₀, a)` strictly above, for every open `W` and every 1-Lipschitz `f` with `f a = t₀`. -/
theorem lt_of_staticLt [Causal.GeodesicSpace X] {a : X} {t₀ : ℝ} {f : X → ℝ}
    (hf : LipschitzWith 1 f) (hfa : f a = t₀) (W : Opens (ℝ × X)) {p q : ℝ × X}
    (hp : (Causal.staticCausality X).lt W p (t₀, a))
    (hq : (Causal.staticCausality X).lt W (t₀, a) q) :
    p.1 < f p.2 ∧ f q.2 < q.1 := by
  have h1 : dist p.2 a < t₀ - p.1 := Causal.staticLt.dist_lt hp
  have h2 : dist a q.2 < q.1 - t₀ := Causal.staticLt.dist_lt hq
  rw [dist_comm] at h1
  exact ⟨lt_of_lt_sub_dist hf hfa (by linarith), lt_of_add_dist_lt hf hfa (by linarith)⟩

end StaticGraph

/-! ## 4. The instance for `H_α` -/

namespace SphHemiCone

variable {α : ℝ}

/-- **The punctured balls about the apex of `H_α` are preconnected**, every `α`, every radius:
`B(apex, ρ) ∖ {apex}` is the union of the images of `]0, R] × ℝ/αℤ` in polar coordinates,
`R < min ρ (π/2)`, a chain of preconnected sets through one point. -/
theorem isPreconnected_ball_diff_apex (ρ : ℝ) :
    IsPreconnected (ball (apex : SphHemiCone α) ρ \ {apex}) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.2 hρ, empty_sdiff]; exact isPreconnected_empty
  set m := min ρ (π / 2) with hm
  have hm0 : 0 < m := lt_min hρ (by positivity)
  -- the polar point of radius `u ∈ [0, R]`
  have hpc : ∀ {R : ℝ} (hR0 : 0 ≤ R) (hR : R < π / 2) {u : ℝ} (hu : u ∈ Icc 0 R)
      (θ : AddCircle α), polarClamp hR0 hR (u, θ) =
        mk ⟨u, θ, hu.1, lt_of_le_of_lt hu.2 hR⟩ := by
    intro R hR0 hR u hu θ
    rw [polarClamp]
    congr 1
    ext
    · simp [projIcc, hu.1, hu.2]
    · rfl
  let ι := {R : ℝ // m / 2 ≤ R ∧ R < m}
  have h0 : ∀ i : ι, 0 ≤ i.1 := fun i => by linarith [i.2.1]
  have hπ : ∀ i : ι, i.1 < π / 2 := fun i => lt_of_lt_of_le i.2.2 (min_le_right _ _)
  let s : ι → Set (SphHemiCone α) := fun i =>
    polarClamp (h0 i) (hπ i) '' (Ioc 0 i.1 ×ˢ univ)
  have hs : ball (apex : SphHemiCone α) ρ \ {apex} = ⋃ i, s i := by
    ext x
    constructor
    · rintro ⟨hxb, hxa⟩
      obtain ⟨q, rfl⟩ := mk_surjective x
      have hq0 : 0 < q.σ := by
        rw [← rad_mk]
        exact lt_of_le_of_ne (rad_nonneg _) (fun h => hxa (rad_eq_zero.1 h.symm))
      have hqρ : q.σ < ρ := by
        rw [← rad_mk, rad, dist_comm]; exact hxb
      have hqm : q.σ < m := lt_min hqρ q.σ_lt
      let i : ι := ⟨max (m / 2) q.σ, le_max_left _ _, max_lt (by linarith) hqm⟩
      refine mem_iUnion.2 ⟨i, (q.σ, q.θ), ⟨⟨hq0, le_max_right _ _⟩, trivial⟩, ?_⟩
      rw [hpc (h0 i) (hπ i) ⟨hq0.le, le_max_right _ _⟩]
    · intro hx
      obtain ⟨i, y, ⟨hy, -⟩, rfl⟩ := mem_iUnion.1 hx
      rw [show y = (y.1, y.2) from rfl, hpc (h0 i) (hπ i) ⟨hy.1.le, hy.2⟩]
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_comm, ← rad, rad_mk]
        exact lt_of_le_of_lt hy.2 (lt_of_lt_of_le i.2.2 (min_le_left _ _))
      · have := congrArg rad h
        rw [rad_mk, rad, dist_self] at this
        exact hy.1.ne' this
  rw [hs]
  refine isPreconnected_iUnion ?_ fun i =>
    (isPreconnected_Ioc.prod isPreconnected_univ).image _ (continuous_polarClamp _ _).continuousOn
  refine ⟨mk ⟨m / 2, 0, by linarith, by linarith [min_le_right ρ (π / 2)]⟩, mem_iInter.2 fun i => ?_⟩
  refine ⟨(m / 2, 0), ⟨⟨by linarith, i.2.1⟩, trivial⟩, ?_⟩
  exact hpc (h0 i) (hπ i) ⟨by linarith, i.2.1⟩ 0

end SphHemiCone

namespace StaticGraph

/-- **A non-vacuous instance of `exists_lipschitz_graph`**: in `ℝ × H_α` (every `α`), the
punctured slice `S = {0} × (B(apex, ρ) ∖ {apex})`, `0 < ρ`, satisfies every hypothesis with
`a = apex`, `t₀ = 0`, `r = ρ`; its conclusion follows. -/
theorem exists_lipschitz_graph_slice {α ρ : ℝ} (hρ : 0 < ρ) :
    ∃ f : SphHemiCone α → ℝ, LipschitzWith 1 f ∧ f SphHemiCone.apex = 0 ∧
      (fun x => (f x, x)) '' ball SphHemiCone.apex (ρ / 2) =
        closure {p : ℝ × SphHemiCone α | p.1 = 0 ∧ p.2 ∈ ball SphHemiCone.apex ρ \ {SphHemiCone.apex}} ∩
          diamondOverHalfBall SphHemiCone.apex 0 ρ := by
  set S : Set (ℝ × SphHemiCone α) :=
    {p | p.1 = 0 ∧ p.2 ∈ ball SphHemiCone.apex ρ \ {SphHemiCone.apex}}
  have hproj : Prod.snd '' S = ball SphHemiCone.apex ρ \ {SphHemiCone.apex} := by
    ext x
    exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp.2, fun hx => ⟨(0, x), ⟨rfl, hx⟩, rfl⟩⟩
  have hSD : S ⊆ (staticDiamond (SphHemiCone.apex : SphHemiCone α) 0 ρ : Set (ℝ × SphHemiCone α)) \
      {p | p.2 = SphHemiCone.apex} := by
    rintro p ⟨hp1, hpb, hpa⟩
    refine ⟨?_, hpa⟩
    rw [SetLike.mem_coe, mem_staticDiamond, hp1, sub_zero, abs_zero, dist_comm]
    rw [mem_ball] at hpb
    linarith
  have hSc : closure S ∩ ((staticDiamond (SphHemiCone.apex : SphHemiCone α) 0 ρ :
      Set (ℝ × SphHemiCone α)) \
      {p | p.2 = SphHemiCone.apex}) ⊆ S := by
    rintro p ⟨hpc, hpD, hpa⟩
    have hcl : closure S ⊆ {p | p.1 = 0} :=
      closure_minimal (fun q hq => hq.1) (isClosed_eq continuous_fst continuous_const)
    have hp1 : p.1 = 0 := hcl hpc
    rw [SetLike.mem_coe, mem_staticDiamond, hp1, sub_zero, abs_zero] at hpD
    refine ⟨hp1, ?_, hpa⟩
    rw [mem_ball, dist_comm]; linarith
  have hcl : ((0 : ℝ), SphHemiCone.apex) ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set σ := min (min ε ρ) (π / 2) / 2 with hσ
    have hσ0 : 0 < σ := by positivity
    have hσ1 : σ < min (min ε ρ) (π / 2) := by linarith
    have hσε : σ < ε := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_left _ _))
    have hσρ : σ < ρ := lt_of_lt_of_le hσ1 ((min_le_left _ _).trans (min_le_right _ _))
    have hσπ : σ < π / 2 := lt_of_lt_of_le hσ1 (min_le_right _ _)
    let y : SphHemiCone α := SphHemiCone.mk ⟨σ, 0, hσ0.le, hσπ⟩
    have hy : dist SphHemiCone.apex y = σ := SphHemiCone.rad_mk _
    refine ⟨(0, y), ⟨rfl, ?_, fun h => ?_⟩, ?_⟩
    · rw [mem_ball, dist_comm, hy]; exact hσρ
    · have h' : y = SphHemiCone.apex := h
      rw [h', dist_self] at hy; linarith
    · rw [Prod.dist_eq, dist_self, hy, max_eq_right hσ0.le]; exact hσε
  obtain ⟨f, hf, hfa, hgr, -⟩ := exists_lipschitz_graph hSD hSc
    (fun p hp q hq => by rw [hp.1, hq.1, sub_self, abs_zero]; exact dist_nonneg)
    (by rw [hproj]; exact isOpen_ball.sdiff isClosed_singleton) hcl
    (SphHemiCone.isPreconnected_ball_diff_apex _)
  exact ⟨f, hf, hfa, hgr⟩

/-- **(K) cannot be dropped**: in `ℝ × ℝ`, `a = 0`, `t₀ = 0`, `r = 1`, the half slice
`S = {0} × ]0, 1[` satisfies every hypothesis of `exists_lipschitz_graph` but (K) (the punctured
interval `]−1/2, 1/2[ ∖ {0}` is not preconnected), and no function has `closure S ∩ D′` as its
graph over `B(0, 1/2)`. -/
theorem real_halfSlice_needs_preconnected :
    let S : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ p.2 ∈ Ioo 0 1}
    (S ⊆ (staticDiamond (0 : ℝ) 0 1 : Set (ℝ × ℝ)) \ {p | p.2 = 0}) ∧
    (closure S ∩ ((staticDiamond (0 : ℝ) 0 1 : Set (ℝ × ℝ)) \ {p | p.2 = 0}) ⊆ S) ∧
    (∀ p ∈ S, ∀ q ∈ S, |p.1 - q.1| ≤ dist p.2 q.2) ∧ IsOpen (Prod.snd '' S) ∧
    ((0 : ℝ), (0 : ℝ)) ∈ closure S ∧ ¬ IsPreconnected (ball (0 : ℝ) (1 / 2) \ {0}) ∧
    ∀ f : ℝ → ℝ, (fun x => (f x, x)) '' ball (0 : ℝ) (1 / 2) ≠
      closure S ∩ diamondOverHalfBall (0 : ℝ) 0 1 := by
  intro S
  have hcl : closure S ⊆ {p | p.1 = 0 ∧ 0 ≤ p.2} :=
    closure_minimal (fun q hq => ⟨hq.1, hq.2.1.le⟩)
      ((isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_const continuous_snd))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨hp1, hp0, hp1'⟩
    refine ⟨?_, fun h => (show p.2 ≠ 0 from hp0.ne') h⟩
    rw [SetLike.mem_coe, mem_staticDiamond, hp1, Real.dist_eq]
    simp only [sub_self, abs_zero, zero_sub, abs_neg, abs_of_pos hp0]; linarith
  · rintro p ⟨hpc, hpD, hpa⟩
    obtain ⟨hp1, hp0⟩ := hcl hpc
    rw [SetLike.mem_coe, mem_staticDiamond, hp1, Real.dist_eq] at hpD
    simp only [sub_self, abs_zero, zero_sub, abs_neg] at hpD
    exact ⟨hp1, lt_of_le_of_ne hp0 (Ne.symm hpa), by linarith [le_abs_self p.2]⟩
  · intro p hp q hq; rw [hp.1, hq.1, sub_self, abs_zero]; exact dist_nonneg
  · have : Prod.snd '' S = Ioo 0 1 := by
      ext x
      exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp.2, fun hx => ⟨(0, x), ⟨rfl, hx⟩, rfl⟩⟩
    rw [this]; exact isOpen_Ioo
  · rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨(0, min (ε / 2) (1 / 2)), ⟨rfl, by positivity, by
      linarith [min_le_right (ε / 2) (1 / 2)]⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity),
      max_eq_right (by positivity)]
    linarith [min_le_left (ε / 2) (1 / 2)]
  · intro h
    have hoc := (isPreconnected_iff_ordConnected.1 h).out
      (show (-(1 / 4) : ℝ) ∈ ball (0 : ℝ) (1 / 2) \ {0} by
        refine ⟨?_, by norm_num⟩
        rw [mem_ball, Real.dist_eq]; norm_num [abs_of_pos])
      (show (1 / 4 : ℝ) ∈ ball (0 : ℝ) (1 / 2) \ {0} by
        refine ⟨?_, by norm_num⟩
        rw [mem_ball, Real.dist_eq]; norm_num [abs_of_pos])
    exact (hoc ⟨by norm_num, by norm_num⟩).2 rfl
  · intro f hf
    have hx : (-(1 / 4) : ℝ) ∈ ball (0 : ℝ) (1 / 2) := by
      rw [mem_ball, Real.dist_eq]; norm_num [abs_of_pos]
    have hm : (f (-(1 / 4)), -(1 / 4)) ∈ (fun x => (f x, x)) '' ball (0 : ℝ) (1 / 2) :=
      ⟨_, hx, rfl⟩
    rw [hf] at hm
    have h2 := (hcl hm.1).2
    norm_num at h2

end StaticGraph

end GX
