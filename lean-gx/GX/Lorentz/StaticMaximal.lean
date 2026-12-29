import GX.Lorentz.CauchyGloballyHyperbolic
import GX.Lorentz.FuchsianLevels
import GX.BBS.AdSCauchyEmbedding
import GX.Lorentz.FuchsianChart
import Causal.Remarks.SingularRigid.Morphism

/-!
# BBS § 6.5: a globally hyperbolic spacetime with a static Causality is maximal: the Fuchsian spacetimes `M(S)`, with particles of any angles, `S` compact or not, and the static domain of `ũAdS₃`

Target `T-bbs-s6-static-maximal` (`roadmap/roadmap.toml`, paper `bbs`). No label of the ledger is certified here: the
file gives `bbsprop:extension1`, `bbsprop:extension2` explicit maximal spacetimes. `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only.

« `(M, S)` is maximal if every Cauchy embedding `i : M → M'` into a singular AdS spacetime is onto, i.e. an
isometric homeomorphism » (l.2651): `GX.SingularChartStructure.IsMaximalCauchy`, the reading of record.

## Main declarations

* `surjective`, for Causalities alone. `X` a geodesic metric space with two points; `N` Hausdorff, second
  countable, `D` a Causality of `N` with `GX.CauchyReach.LocalInputs`; `i : ℝ × X → N` an open embedding that is an
  abstract morphism from the static Causality to `D`, with `i({t = c})` a rough Cauchy surface. Then `i` is onto.
  `surjective_of_noncompact`: the form asked by the target, `X` not compact.
* `exists_extension_of_point`: for `X` a point it is false, by `t ↦ −e^{−t}`.
* `isMaximalCauchy_of_static`: a singular structure at κ = −1 whose Causality is static is maximal;
  `surjective_of_isCauchyEmbeddingFor`: the same with targets in any universe.
* `GX.HypConeStructure.isMaximalCauchy_level`: `M(S) = ℝ × S`, marked by any level, is maximal, `S` a hyperbolic
  surface with cone points of any angles, with a compatible geodesic metric.
* `particle_isMaximalCauchy`: one particle of angle `α`, every `α > 0`; `particle_pi_isMaximalCauchy`, `α = π`.
* `exists_compact_isMaximalCauchy`: three particles of angle `π/2`, `S` a sphere, the Cauchy surface compact.
* `adsStaticDomain_isMaximalCauchy`: the static domain of `ũAdS₃`, marked by `θ = 0`.
* `adsStaticSubdomain_maximal_extension`: it is the maximal extension of its sub-domain `adsStaticSubdomain`, which is
  not maximal, and the only one up to isometry.

## The proof

Let `Σ = i({t = c})` and `y ∉ i(ℝ × X)`, `y` after `Σ`. A causal curve from `Σ` to `y` leaves the range at `y₀`, a
limit of points `i(w)`, `w = (t, x)`, `t ≥ c` (`exists_first_out`). Take `y* ≫ y₀`. The ball of radius `t − c` about `x`
is, by `i`, in the shadow `J⁻(y*) ∩ Σ`, which is compact (`isCompact_shadow`); let `K` be the shadow read in `X`.
*If the times `t` are bounded near `y₀`*, `w` stays in a compact set and `y₀` is in the range: absurd.
*If not*, take `t − c > diam K`. In a geodesic space a ball of radius `r` that is not the whole space has a point at
distance `r` from the centre; so the ball is `X`, `X ⊆ K` is bounded, every `i(p)` is before some `i(w)` close to `y₀`,
and `i(ℝ × X) ⊆ J⁻(y₀)` (`range_le_of_limit`). This ends the proof for `X` not compact.
*`X` compact* (`future_subset_range`). Let `z ≤ y₀`, `z ≠ y₀`, `z` after `Σ`. Then `z` is in the range: else the range
is in `J⁻(y₁)` for some `y₁ ≤ z`, so `y₀ ≤ y₁ ≤ z`. So `z ≪ y₀`. Hence near `y₀` the set `J⁻(y₀) ∖ {y₀}`, closed in the
complement of `y₀`, is open. In a static chart `ℝ × Y` at `y₀ = (t₀, a)`, `Y` has two points because `X` has (`nontrivial_base`), and the segment
`{(t₀ + s, b) : |s| ≤ d(a, b)}`, `b ≠ a`, starts in `J⁻(y₀)`, ends in `J⁺(y₀)` and misses `y₀`: absurd.

## Hypothesis checklist

| the target | here |
|---|---|
| (1) `X` metric, geodesic | ✓ |
| `X` proper | not asked; it follows from the others, by hand: a closed ball is in a compact shadow (`isCompact_shadow`) |
| `X` not compact | ⚠ weakened: `X` has two points; needed, `exists_extension_of_point` |
| `N` Hausdorff, second countable, `LocalInputs D` | ✓ |
| `i` an open embedding, `IsEMorphism`, `i({0} × X)` rough Cauchy | ✓, any level `c` |
| (2) `HypPlaneCone α`, every `α > 0`, `S = {t = 0}` | ⚠ generalised: every `HypConeStructure` with `IsConeMetric`, any level, any Causality of record |
| (3) the static domain, `θ = 0` | ✓ |
| (4) the sub-domain | ✓ |

`SecondCountableTopology S` is asked of the surface in `isMaximalCauchy_level`. Completeness is not: without it the
level is not a Cauchy surface and nothing is claimed.

## SCOPE (disclosed)

* The class of targets. That of `IsMaximalCauchy`: singular AdS spacetimes all of whose singular points are on
  particles, of any cone angle. A target with an interaction is not in it, and nothing is said of one. By hand, « maximal »
  fails if interactions are allowed in the target: for `S` a sphere with cone points, as in `exists_compact_isMaximalCauchy`,
  the metric near `t = π/2` is `−ds² + sin² s h`, `s = π/2 − t`, a cone over `S`, and its vertex can be added to `M(S)`.
* `X` compact is allowed. `]−∞, 1[ × X` in `ℝ × X` is no counterexample if `X` has two points: `]−∞, 1[ × X` with the induced Causality is not static, and every Cauchy
  embedding of the static `ℝ × X` in `ℝ × X` is onto (`surjective`). What fails for `X` compact is the first half of the
  proof only, since a large ball is then all of `X`. The statement fails for `X` a point.
* So `−dt² + cos² t h` over a closed hyperbolic surface, which is `M(S)`, is maximal.
* Minkowski space in a conformal extension is no counterexample: `{t = 0}` is not a Cauchy surface of a larger `N`.
* `M` is maximal, not « the » maximal extension of a given `(M₀, S₀)`: for that see
  `GX.SingularChartStructure.maximal_extension_unique`, used in § 6, for one sub-domain. There the other maximal
  extensions are in `Type`, the universe of the sub-domain.
* Nothing is said of spacetimes that are not static. No developing map, no splitting is used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.CauchyReach GX.CauchyTrap

namespace GX.StaticMaximal

/-! ## 1. Geodesic spaces -/

section Geodesic

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- A point at every distance `≤ d(x, z)` from `x`. -/
theorem exists_dist_eq {x z : X} {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ dist x z) : ∃ y, dist x y = r := by
  rcases h0.eq_or_lt with h1 | h1
  · exact ⟨x, by rw [dist_self, h1]⟩
  obtain ⟨g, hg0, -, hg⟩ := Causal.GeodesicSpace.exists_geodesic x z
  have h2 : 0 < dist x z := h1.trans_le h
  have h3 : r / dist x z ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h2).2 h⟩
  refine ⟨g (r / dist x z), ?_⟩
  have := hg 0 ⟨le_rfl, zero_le_one⟩ _ h3
  rw [hg0, zero_sub, abs_neg, abs_of_nonneg h3.1, div_mul_cancel₀ _ h2.ne'] at this
  exact this

/-- Near every point of a geodesic space with two points there is another point. -/
theorem exists_dist_pos_lt [Nontrivial X] (x : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ y, 0 < dist x y ∧ dist x y < ε := by
  obtain ⟨z, hz⟩ := exists_ne x
  have h := dist_pos.2 hz.symm
  obtain ⟨y, hy⟩ := exists_dist_eq (x := x) (z := z) (r := min (ε / 2) (dist x z))
    (le_min (by linarith) h.le) (min_le_right _ _)
  exact ⟨y, by rw [hy]; exact lt_min (by linarith) h,
    by rw [hy]; exact (min_le_left _ _).trans_lt (by linarith)⟩

omit [Causal.GeodesicSpace X] in
/-- A point of a ball at the same time. -/
theorem mk_mem_ball {w : ℝ × X} {x : X} {δ : ℝ} (h : dist w.2 x < δ) : (w.1, x) ∈ ball w δ := by
  rw [mem_ball, Prod.dist_eq, dist_self, dist_comm]
  exact max_lt (dist_nonneg.trans_lt h) h

end Geodesic

/-! ## 2. What leaves the range -/

section Core

variable {X N : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [TopologicalSpace N]
  {D : Causal.Causality N} {i : ℝ × X → N} {c : ℝ}

theorem le_map (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i) {p q : ℝ × X}
    (h : dist p.2 q.2 ≤ q.1 - p.1) : D.le ⊤ (i p) (i q) :=
  hφ.map_le ⊤ ⊤ le_rfl (fun _ _ => trivial) (Causal.staticCausality.le_top_iff.2 h)

theorem lt_map (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i) {p q : ℝ × X}
    (h : dist p.2 q.2 < q.1 - p.1) : D.lt ⊤ (i p) (i q) :=
  hφ.map_lt ⊤ ⊤ le_rfl (fun _ _ => trivial) (Causal.staticCausality.lt_top_iff.2 h)

/-- `y` is a limit of points `i(t, x)`, `t ≥ c`. -/
def IsLimitAbove (i : ℝ × X → N) (c : ℝ) (y : N) : Prop := ∀ O ∈ 𝓝 y, ∃ w : ℝ × X, c ≤ w.1 ∧ i w ∈ O

/-- **The first point out of the range**: under a point `y` out of the range and in the future of `i({t = c})`
there is one that is a limit of points `i(t, x)`, `t ≥ c`. -/
theorem exists_first_out (G : LocalInputs D) (hi : IsOpenEmbedding i)
    (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i)
    (h : IsRoughCauchy D (i '' {p | p.1 = c})) {y : N} (hy : y ∈ D.Jplus ⊤ (i '' {p | p.1 = c}))
    (hyr : y ∉ range i) : ∃ y₀, y₀ ∉ range i ∧ D.le ⊤ y₀ y ∧ IsLimitAbove i c y₀ := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨γ, hγ, h0, h1⟩ := (G.arc ⊤ le_rfl s y).1.1 hsy
  have hc : ContinuousOn γ (Icc 0 1) := Causal.CurveOn.continuousOn D.isRelFamily_le hγ
  set A : Set ℝ := Icc 0 1 ∩ γ ⁻¹' (range i)ᶜ with hA
  have hAc : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc hi.isOpen_range.isClosed_compl) inter_subset_left
  have hAne : A.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [mem_preimage, h1]; exact hyr⟩
  have ha := hAc.sInf_mem hAne
  set a := sInf A
  have hlt : ∀ u, 0 ≤ u → u < a → γ u ∈ range i := fun u h2 h3 => by
    by_contra h4
    exact absurd (csInf_le hAc.bddBelow (show u ∈ A from ⟨⟨h2, h3.le.trans ha.1.2⟩, h4⟩)) (not_le.2 h3)
  have ha0 : 0 < a := lt_of_le_of_ne ha.1.1 fun h2 => ha.2 (by
    rw [← h2, h0]; exact image_subset_range _ _ hs)
  refine ⟨γ a, ha.2, ?_, fun O hO => ?_⟩
  · have := hγ.le_of_le ha.1.1 ha.1.2 le_rfl
    rwa [h1] at this
  · have h2 : ∀ᶠ u in 𝓝[<] a, γ u ∈ O := by
      have h3 : 𝓝[<] a ≤ 𝓝[Icc 0 1] a := by
        rw [← nhdsWithin_inter_of_mem' (s := Iio a) (t := Icc 0 1)]
        · exact nhdsWithin_mono _ inter_subset_right
        · filter_upwards [Ioo_mem_nhdsLT ha0] with u hu using ⟨hu.1.le, hu.2.le.trans ha.1.2⟩
      exact h3 (hc a ha.1 hO)
    obtain ⟨u, h3, h4⟩ := (h2.and (Ioo_mem_nhdsLT ha0)).exists
    obtain ⟨w, hw⟩ := hlt u h4.1.le h4.2
    refine ⟨w, ?_, hw ▸ h3⟩
    by_contra h5
    push Not at h5
    have h6 : D.le ⊤ s (i w) := by
      have := hγ.le_of_le le_rfl h4.1.le (h4.2.le.trans ha.1.2)
      rwa [h0, ← hw] at this
    have h7 : D.lt ⊤ (i w) (i (c, w.2)) := lt_map hφ (by simpa using h5)
    exact h.1 s hs _ ⟨_, rfl, rfl⟩ (G.pushUp.lt_of_le_of_lt h6 h7)

variable [T2Space N] [SecondCountableTopology N]

omit [T2Space N] [SecondCountableTopology N] in
/-- Chronal neighbours, from the static charts. -/
theorem chronalNeighbours (G : LocalInputs D) : D.ChronalNeighbours := by
  have key : ∀ {D : Causal.Causality N}, LocalInputs D → D.ChronalFutureNeighbours := fun {D} G V v hv => by
    obtain ⟨Y, _, _, _, e, hve, he⟩ := G.static v
    have hb := e.map_source hve
    have hO : e.target ∩ e.symm ⁻¹' (V : Set N) ∈ 𝓝 (e v) := inter_mem (e.open_target.mem_nhds hb)
      ((e.continuousAt_symm hb).preimage_mem_nhds (by rw [e.left_inv hve]; exact V.isOpen.mem_nhds hv))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hO
    have hq : ((e v).1 + δ / 2, (e v).2) ∈ ball (e v) δ := by
      rw [mem_ball_prod]; simp only [add_sub_cancel_left, dist_self]
      exact ⟨by rw [abs_of_pos (by linarith)]; linarith, hδ⟩
    refine ⟨e.symm ((e v).1 + δ / 2, (e v).2), (hball hq).2, ?_⟩
    have := (rel_of_ball he (N := V) (p := e v) (q := ((e v).1 + δ / 2, (e v).2)) (δ := δ)
      (fun z hz => (hball hz).1) (fun z hz => (hball hz).2) (by simp only; linarith)).2
      (by simp only [dist_self]; linarith)
    rwa [e.left_inv hve] at this
  exact ⟨key G.dual, key G⟩

/-- **Causal shadows on a rough Cauchy surface are compact**: `J⁻(q) ∩ S`. -/
theorem isCompact_shadow (G : LocalInputs D) {S : Set N} (h : IsRoughCauchy D S) (q : N) :
    IsCompact (D.Jminus ⊤ {q} ∩ S) := by
  have hc := (Causal.Causality.compactSlabs_of_isCauchySurface (GX.CauchyReach.globallyHyperbolic G h) G.arc G.pushUp
    (chronalNeighbours G) h.2 q).1
  obtain ⟨hu, hs⟩ := sides G h
  have hS : IsClosed S := by
    have : S = (D.Iminus ⊤ S ∪ D.Iplus ⊤ S)ᶜ := by
      ext z
      have hz : (z ∈ D.Iminus ⊤ S ∨ z ∈ S) ∨ z ∈ D.Iplus ⊤ S := by
        have := mem_univ z; rwa [← hu] at this
      constructor
      · rintro h1 (h2 | h2)
        · exact disjoint_left.1 hs.disjoint_past h2 h1
        · exact disjoint_left.1 hs.disjoint_future h1 h2
      · intro h1
        rcases hz with (h2 | h2) | h2
        · exact absurd (Or.inl h2) h1
        · exact h2
        · exact absurd (Or.inr h2) h1
    rw [this]; exact (hs.isOpen_past.union hs.isOpen_future).isClosed_compl
  have : D.Jminus ⊤ {q} ∩ S = D.Jminus ⊤ {q} ∩ D.Jplus ⊤ S ∩ S := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, z, hz.2, D.le_refl trivial⟩, hz.2⟩, fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [this]; exact hc.inter_right hS

/-- **The dichotomy.** A limit out of the range of points `i(t, x)`, `t ≥ c`, exists only if `X` is bounded, and
then the whole range is in its past. -/
theorem range_le_of_limit (G : LocalInputs D) (hi : IsOpenEmbedding i)
    (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i)
    (h : IsRoughCauchy D (i '' {p | p.1 = c})) {y₀ : N} (hy : y₀ ∉ range i) (hl : IsLimitAbove i c y₀) :
    Bornology.IsBounded (univ : Set X) ∧ ∀ p, D.le ⊤ (i p) y₀ := by
  obtain ⟨y', hy'⟩ := G.static.exists_lt y₀
  set S := i '' {p : ℝ × X | p.1 = c} with hS
  have hj : IsInducing fun x : X => i (c, x) := hi.isInducing.comp (IsInducing.of_comp (by fun_prop) continuous_snd
    (IsInducing.id : IsInducing (id : X → X)))
  have hK : IsCompact ((fun x : X => i (c, x)) ⁻¹' (D.Jminus ⊤ {y'} ∩ S)) := by
    refine (hj.isCompact_preimage_iff ?_).2 (isCompact_shadow G h y')
    rintro _ ⟨-, ⟨t, x⟩, rfl, rfl⟩
    exact ⟨x, rfl⟩
  set K := (fun x : X => i (c, x)) ⁻¹' (D.Jminus ⊤ {y'} ∩ S)
  have hO : {z | D.lt ⊤ z y'} ∈ 𝓝 y₀ := (D.isOpen_lt_left ⊤ y').mem_nhds hy'
  have hball : ∀ w : ℝ × X, D.lt ⊤ (i w) y' → ∀ x, dist x w.2 ≤ w.1 - c → x ∈ K := fun w hw x hx =>
    ⟨⟨y', rfl, D.le_trans (le_map hφ (p := (c, x)) hx) (D.le_of_lt hw)⟩, ⟨_, rfl, rfl⟩⟩
  -- the times are not bounded
  have hub : ∀ R : ℝ, ∃ O ∈ 𝓝 y₀, ∀ w : ℝ × X, c ≤ w.1 → i w ∈ O → R < w.1 := by
    by_contra hno
    push Not at hno
    obtain ⟨R, hR⟩ := hno
    have hcp : IsCompact (i '' (Icc c R ×ˢ K)) := (isCompact_Icc.prod hK).image hi.continuous
    have : y₀ ∈ closure (i '' (Icc c R ×ˢ K)) := by
      refine mem_closure_iff_nhds.2 fun O hO' => ?_
      obtain ⟨w, h1, h2, h3⟩ := hR _ (inter_mem hO' hO)
      exact ⟨i w, h2.1, w, ⟨⟨h1, h3⟩, hball w h2.2 _ (by rw [dist_self]; linarith)⟩, rfl⟩
    exact hy (image_subset_range _ _ (hcp.isClosed.closure_eq ▸ this))
  -- so `X` is in `K`
  have hXK : ∀ x, x ∈ K := by
    obtain ⟨O, hO', h1⟩ := hub (c + diam K)
    obtain ⟨w, h2, h3, h4⟩ := hl _ (inter_mem hO' hO)
    have h5 := h1 w h2 h3
    have hwK := hball w h4 w.2 (by rw [dist_self]; linarith)
    intro x
    refine hball w h4 x ?_
    by_contra h6
    push Not at h6
    obtain ⟨z, hz⟩ := exists_dist_eq (x := w.2) (z := x) (r := w.1 - c) (by linarith) (by rw [dist_comm]; exact h6.le)
    have h7 := dist_le_diam_of_mem hK.isBounded hwK (hball w h4 z (by rw [dist_comm, hz]))
    linarith
  refine ⟨hK.isBounded.subset fun x _ => hXK x, fun p => ?_⟩
  have hcl := (isClosed_Jplus_Jminus G h (i p)).1
  have : y₀ ∈ closure (D.Jplus ⊤ {i p}) := by
    refine mem_closure_iff_nhds.2 fun O hO' => ?_
    obtain ⟨O₁, h1, h2⟩ := hub (p.1 + diam K)
    obtain ⟨w, h3, h4, h5⟩ := hl _ (inter_mem hO' h1)
    refine ⟨i w, h4, i p, rfl, le_map hφ ?_⟩
    have := dist_le_diam_of_mem hK.isBounded (hXK p.2) (hXK w.2)
    linarith [h2 w h3 h5]
  rw [hcl.closure_eq] at this
  obtain ⟨_, rfl, h1⟩ := this
  exact h1

omit [T2Space N] [SecondCountableTopology N] in
/-- **A static chart at a limit of the range has a base with two points**, if `X` has two points: an open set of
`ℝ × X` is not an open interval. -/
theorem nontrivial_base [Nontrivial X] (hi : IsOpenEmbedding i)
    (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i) {Y : Type*} [MetricSpace Y] [Causal.GeodesicSpace Y]
    {e : OpenPartialHomeomorph N (ℝ × Y)} (he : Causal.ChartIso D (Causal.staticCausality Y) e)
    {w : ℝ × X} (hw : i w ∈ e.source) : Nontrivial Y := by
  by_contra hY
  rw [not_nontrivial_iff_subsingleton] at hY
  obtain ⟨V, -, hwV, -, hm⟩ := hφ.locally w trivial
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (V.isOpen.mem_nhds hwV)
    (hi.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hw)))
  obtain ⟨x₁, h1, h2⟩ := exists_dist_pos_lt w.2 hδ
  let V' : Opens (ℝ × X) := ⟨ball w δ, isOpen_ball⟩
  let U : Opens N := ⟨i '' V', hi.isOpenMap _ V'.isOpen⟩
  have hUe : U ≤ Causal.chartSource e := by rintro _ ⟨z, hz, rfl⟩; exact (hb hz).2
  have hV : V' ≤ V := fun z hz => (hb hz).1
  have hw0 : (w.1, w.2) ∈ V' := mem_ball_self hδ
  have hw1 : (w.1, x₁) ∈ V' := by
    exact mk_mem_ball h2
  obtain ⟨g, hg0, hg1, hg⟩ := Causal.GeodesicSpace.exists_geodesic w.2 x₁
  have hgc : ContinuousOn (fun s => (e (i (w.1, g s))).1) (Icc 0 1) := by
    have h3 : ContinuousOn g (Icc 0 1) := (LipschitzOnWith.of_dist_le_mul (K := ⟨dist w.2 x₁, dist_nonneg⟩)
      fun s hs s' hs' => by rw [hg s hs s' hs', mul_comm, Real.dist_eq]; exact le_rfl).continuousOn
    refine continuous_fst.comp_continuousOn (e.continuousOn.comp (hi.continuous.comp_continuousOn
      (continuousOn_const.prodMk h3)) fun s hs => (hb ?_).2)
    have := hg 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [hg0, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
    refine mk_mem_ball ?_
    rw [this]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt h2
  have hgV : ∀ s ∈ Icc (0 : ℝ) 1, (w.1, g s) ∈ V' := fun s hs => by
    have := hg 0 ⟨le_rfl, zero_le_one⟩ s hs
    rw [hg0, zero_sub, abs_neg, abs_of_nonneg hs.1] at this
    refine mk_mem_ball ?_
    rw [this]
    exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt h2
  have hpre : IsPreconnected ((fun s => (e (i (w.1, g s))).1) '' Icc 0 1) := isPreconnected_Icc.image _ hgc
  have hI := hpre.ordConnected
  -- two points of the curve are comparable in `U`, hence in `V'`
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (e (i (w.1, g s))).1 ≤ (e (i (w.1, g s'))).1 → g s = g s' := fun s hs s' hs' hle => by
    have h3 : D.le U (i (w.1, g s)) (i (w.1, g s')) := by
      refine (he U hUe _ ⟨_, hgV s hs, rfl⟩ _ ⟨_, hgV s' hs', rfl⟩).1.2 ?_
      rw [Causal.staticCausality.le_iff]
      refine ⟨hle, fun _ => (e (i (w.1, g s))).2, rfl, Subsingleton.elim _ _,
        ⟨fun τ _ τ' _ => by simp only [dist_self]; positivity, fun τ hτ => ?_⟩⟩
      obtain ⟨σ, hσ, hσe⟩ := hI.out ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩ hτ
      rw [Causal.coe_chartImage_of_le hUe]
      exact ⟨_, ⟨_, hgV σ hσ, rfl⟩, Prod.ext hσe (Subsingleton.elim _ _)⟩
    have h4 := ((hm V' hV U rfl _ (hgV s hs) _ (hgV s' hs')).1).2 h3
    rw [Causal.staticCausality.le_iff] at h4
    have h5 := h4.dist_le
    simp only [sub_self] at h5
    exact dist_le_zero.1 h5
  have h01 : g 0 = g 1 := by
    have a0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have a1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    rcases le_total (e (i (w.1, g 0))).1 (e (i (w.1, g 1))).1 with h3 | h3
    · exact key 0 a0 1 a1 h3
    · exact (key 1 a1 0 a0 h3).symm
  rw [hg0, hg1] at h01
  rw [h01, dist_self] at h1
  exact lt_irrefl _ h1

/-- **The future of `i({t = c})` is in the range.** -/
theorem future_subset_range [Nontrivial X] (G : LocalInputs D) (hi : IsOpenEmbedding i)
    (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i)
    (h : IsRoughCauchy D (i '' {p | p.1 = c})) : D.Jplus ⊤ (i '' {p | p.1 = c}) ⊆ range i := by
  intro y hy
  by_contra hyr
  obtain ⟨y₀, h0, -, hl⟩ := exists_first_out G hi hφ h hy hyr
  have hle := (range_le_of_limit G hi hφ h h0 hl).2
  have hlt : ∀ p, D.lt ⊤ (i p) y₀ := fun p =>
    G.pushUp.lt_of_lt_of_le (lt_map hφ (q := (p.1 + 1, p.2)) (by simp)) (hle _)
  have hcaus := (GX.CauchyReach.globallyHyperbolic G h).1
  set S := i '' {p : ℝ × X | p.1 = c} with hS
  -- the causal past of `y₀`, near `y₀`, is in its chronological past
  have key : ∀ z ∈ D.Iplus ⊤ S, D.le ⊤ z y₀ → z ≠ y₀ → D.lt ⊤ z y₀ := by
    rintro z ⟨s, hs, hsz⟩ hz hne
    by_cases hzr : z ∈ range i
    · obtain ⟨p, rfl⟩ := hzr; exact hlt p
    · exfalso
      obtain ⟨y₁, h1, h2, h3⟩ := exists_first_out G hi hφ h ⟨s, hs, D.le_of_lt hsz⟩ hzr
      have h4 := (range_le_of_limit G hi hφ h h1 h3).2
      have h5 : y₀ ∈ closure (D.Jminus ⊤ {y₁}) := mem_closure_iff_nhds.2 fun O hO => by
        obtain ⟨w, -, hw⟩ := hl O hO
        exact ⟨i w, hw, y₁, rfl, h4 w⟩
      rw [(isClosed_Jplus_Jminus G h y₁).2.closure_eq] at h5
      obtain ⟨_, rfl, h6⟩ := h5
      exact hne (hcaus hz (D.le_trans h6 h2))
  obtain ⟨Y, _, _, _, e, he0, he⟩ := G.static y₀
  obtain ⟨w, hwc, hw⟩ := hl _ (e.open_source.mem_nhds he0)
  haveI := nontrivial_base hi hφ he hw
  have hyF : y₀ ∈ D.Iplus ⊤ S := ⟨_, ⟨(c, w.2), rfl, rfl⟩, hlt _⟩
  have hb0 := e.map_source he0
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds hb0)
    ((e.continuousAt_symm hb0).preimage_mem_nhds (by
      rw [e.left_inv he0]; exact (D.isOpen_Iplus).mem_nhds hyF)))
  obtain ⟨x₁, h1, h2⟩ := exists_dist_pos_lt (e y₀).2 (ε := ε / 4) (by linarith)
  set δ := dist (e y₀).2 x₁
  set t₀ := (e y₀).1
  -- the vertical path beside `y₀`
  have hσ : ∀ s ∈ Icc (-δ) δ, (t₀ + s, x₁) ∈ ball (e y₀) (ε / 2) := fun s hs => by
    rw [mem_ball_prod]
    refine ⟨?_, by rw [dist_comm]; show δ < _; linarith⟩
    simp only [t₀, add_sub_cancel_left]
    exact (abs_le.2 hs).trans_lt (by linarith)
  have hσ' : ∀ s ∈ Icc (-δ) δ, (t₀ + s, x₁) ∈ ball (e y₀) ε := fun s hs =>
    ball_subset_ball (by linarith) (hσ s hs)
  set σ : ℝ → N := fun s => e.symm (t₀ + s, x₁) with hσd
  have hσc : ContinuousOn σ (Icc (-δ) δ) := e.continuousOn_symm.comp (by fun_prop) fun s hs => (hb (hσ' s hs)).1
  have hσne : ∀ s ∈ Icc (-δ) δ, σ s ≠ y₀ := fun s hs heq => by
    have := congrArg e heq
    rw [hσd] at this
    simp only [e.right_inv (hb (hσ' s hs)).1] at this
    have h3 : x₁ = (e y₀).2 := congrArg Prod.snd this
    have : δ = 0 := by show dist (e y₀).2 x₁ = 0; rw [h3, dist_self]
    linarith
  have hsub : ∀ p ∈ ball (e y₀) (ε / 2), ball p (ε / 2) ⊆ ball (e y₀) ε := fun p hp =>
    ball_subset_ball' (by rw [mem_ball] at hp; linarith)
  have hlow : D.le ⊤ (σ (-δ)) y₀ := by
    have hm : (-δ) ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
    have := (rel_of_ball he (N := ⊤) (p := (t₀ + -δ, x₁)) (q := e y₀) (δ := ε / 2)
      (fun z hz => (hb (hsub _ (hσ _ hm) hz)).1) (fun _ _ => trivial) (by show t₀ - _ < _; linarith)).1
      (by show dist x₁ (e y₀).2 ≤ t₀ - (t₀ + -δ); rw [dist_comm]; show δ ≤ _; linarith)
    rwa [e.left_inv he0] at this
  have hhigh : D.le ⊤ y₀ (σ δ) := by
    have := (rel_of_ball he (N := ⊤) (p := e y₀) (q := (t₀ + δ, x₁)) (δ := ε / 2)
      (fun z hz => (hb (ball_subset_ball (by linarith) hz)).1) (fun _ _ => trivial) (by show t₀ + δ - t₀ < _; linarith)).1
      (by show dist (e y₀).2 x₁ ≤ t₀ + δ - t₀; show δ ≤ _; linarith)
    rwa [e.left_inv he0] at this
  have hall : Icc (-δ) δ ⊆ {s | D.le ⊤ (σ s) y₀} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hlow ?_
    · have h3 := hσc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Jplus_Jminus G h y₀).2
      rw [inter_comm]
      convert h3 using 2
      ext s
      exact ⟨fun h => ⟨y₀, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1 ▸ h2⟩
    · rintro s ⟨hs, hs1⟩
      have hs' : s ∈ Icc (-δ) δ := ⟨hs1.1, hs1.2.le⟩
      have h3 := key _ (hb (hσ' s hs')).2 hs (hσne s hs')
      have h4 : {s | D.lt ⊤ (σ s) y₀} ∈ 𝓝[Icc (-δ) δ] s :=
        hσc s hs' ((D.isOpen_lt_left ⊤ y₀).mem_nhds h3)
      have h5 : 𝓝[>] s ≤ 𝓝[Icc (-δ) δ] s := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hs1.2]
        exact nhdsWithin_mono _ fun u hu => ⟨hs1.1.trans hu.1.le, hu.2.le⟩
      filter_upwards [h5 h4] with u hu using D.le_of_lt hu
  have hm : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
  exact hσne δ hm (hcaus (hall hm) hhigh)

omit [T2Space N] [SecondCountableTopology N] in
/-- The map read in the reversed time. -/
theorem isEMorphism_flip (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i) :
    Causal.IsEMorphism (Causal.staticCausality X) D.dual (i ∘ Causal.flipT) := by
  have hc : Continuous i := by
    have := hφ.continuousOn; rwa [Opens.coe_top, continuousOn_univ] at this
  let F : Opens (ℝ × X) → Opens (ℝ × X) := fun V => ⟨Causal.flipT ⁻¹' V, V.isOpen.preimage Causal.continuous_flipT⟩
  have hF : ∀ V : Opens (ℝ × X), (i ∘ Causal.flipT) '' V = i '' (F V) := fun V => by
    rw [image_comp]
    congr 1
    ext p
    exact ⟨by rintro ⟨q, hq, rfl⟩; show Causal.flipT (Causal.flipT q) ∈ V; rwa [Causal.flipT_flipT],
      fun hp => ⟨_, hp, Causal.flipT_flipT⟩⟩
  refine ⟨(hc.comp Causal.continuous_flipT).continuousOn, fun V _ => ?_, fun V U _ hm x y hxy => ?_,
    fun V U _ hm x y hxy => ?_, fun x _ => ?_⟩
  · rw [hF]; exact hφ.isOpen_image (F V) le_top
  · exact hφ.map_le (F V) U le_top (fun z hz => by have := hm hz; simpa using this) (Causal.staticLe.flip hxy)
  · exact hφ.map_lt (F V) U le_top (fun z hz => by have := hm hz; simpa using this) (Causal.staticLt.flip hxy)
  · obtain ⟨V, -, hV, hinj, hm⟩ := hφ.locally (Causal.flipT x) trivial
    refine ⟨F V, le_top, hV, fun a ha b hb hab => ?_, fun V' hV' U hU y hy z hz => ?_⟩
    · have := congrArg Causal.flipT (hinj ha hb hab)
      simpa using this
    · have h1 := hm (F V') (fun p hp => by have := hV' hp; simpa [F] using this) U (by rw [hU, hF])
        (Causal.flipT z) (by show Causal.flipT (Causal.flipT z) ∈ V'; rwa [Causal.flipT_flipT])
        (Causal.flipT y) (by show Causal.flipT (Causal.flipT y) ∈ V'; rwa [Causal.flipT_flipT])
      exact ⟨Causal.staticLe_flip_iff.symm.trans h1.1, Causal.staticLt_flip_iff.symm.trans h1.2⟩

/-- **A static spacetime has no larger Cauchy extension.** -/
theorem surjective [Nontrivial X] (G : LocalInputs D) (hi : IsOpenEmbedding i)
    (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i)
    (h : IsRoughCauchy D (i '' {p | p.1 = c})) : Function.Surjective i := by
  let f : ℝ × X ≃ₜ ℝ × X := ⟨⟨Causal.flipT, Causal.flipT, fun _ => Causal.flipT_flipT, fun _ => Causal.flipT_flipT⟩,
    Causal.continuous_flipT, Causal.continuous_flipT⟩
  have himg : (i ∘ Causal.flipT) '' {p : ℝ × X | p.1 = -c} = i '' {p | p.1 = c} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Causal.flipT p, by show -p.1 = c; rw [show p.1 = -c from hp, neg_neg], rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Causal.flipT p, by show -p.1 = -c; rw [show p.1 = c from hp], by simp⟩
  have h1 := future_subset_range G hi hφ h
  have h2 := future_subset_range (c := -c) G.dual (hi.comp f.isOpenEmbedding) (isEMorphism_flip hφ)
    (by show IsRoughCauchy _ ((i ∘ Causal.flipT) '' _); rw [himg]; exact h.dual)
  change D.dual.Jplus ⊤ ((i ∘ Causal.flipT) '' _) ⊆ _ at h2
  rw [himg] at h2
  intro y
  have := mem_univ y
  rw [← (sides G h).1] at this
  rcases this with (⟨s, hs, hy⟩ | ⟨p, -, rfl⟩) | ⟨s, hs, hy⟩
  · obtain ⟨p, hp⟩ := h2 ⟨s, hs, D.le_of_lt hy⟩
    exact ⟨_, hp⟩
  · exact ⟨p, rfl⟩
  · exact h1 ⟨s, hs, D.le_of_lt hy⟩

end Core

/-- **The form with `X` not compact.** `X` is not asked to be proper. -/
theorem surjective_of_noncompact {X N : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [NoncompactSpace X]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] {D : Causal.Causality N} {i : ℝ × X → N} {c : ℝ}
    (G : LocalInputs D) (hi : IsOpenEmbedding i) (hφ : Causal.IsEMorphism (Causal.staticCausality X) D i)
    (h : IsRoughCauchy D (i '' {p | p.1 = c})) : Function.Surjective i := by
  haveI : Nontrivial X := by
    by_contra hX
    rw [not_nontrivial_iff_subsingleton] at hX
    exact noncompact_univ X (Set.subsingleton_univ).isCompact
  exact surjective G hi hφ h

/-! ## 3. One point is not enough -/

section Point

/-- `ℝ × {point} → ℝ × {point}`, `t ↦ −e^{−t}`, an isomorphism onto the half-line `t < 0`. -/
def pointMap (p : ℝ × Unit) : ℝ × Unit := (-Real.exp (-p.1), p.2)

theorem isOpenEmbedding_pointMap : IsOpenEmbedding pointMap := by
  have h : IsOpenEmbedding fun t : ℝ => -Real.exp (-t) := (Homeomorph.neg ℝ).isOpenEmbedding.comp
    (Real.isOpenEmbedding_exp.comp (Homeomorph.neg ℝ).isOpenEmbedding)
  exact h.prodMap IsOpenEmbedding.id

theorem isEMorphism_pointMap : Causal.IsEMorphism (Causal.staticCausality Unit) (Causal.staticCausality Unit) pointMap := by
  have h1 : Causal.ChartIso (Causal.staticCausality Unit) (Causal.staticCausality Unit)
      (isOpenEmbedding_pointMap.toOpenPartialHomeomorph pointMap) :=
    chartIso_staticCausality_of_dist _ (fun p _ q _ => by simp [pointMap]) (fun p _ q _ => by simp [pointMap])
  have h2 := h1.isEMorphismOn
  have h3 : Causal.chartSource (isOpenEmbedding_pointMap.toOpenPartialHomeomorph pointMap) = ⊤ := by
    ext x; simp
  rw [h3] at h2
  exact h2

/-- **The hypothesis « `X` has two points » is needed**: every other hypothesis of `surjective` holds for
`X` a point and `N = ℝ × X`, and the map is not onto. -/
theorem exists_extension_of_point :
    LocalInputs (Causal.staticCausality Unit) ∧ IsOpenEmbedding pointMap ∧
      Causal.IsEMorphism (Causal.staticCausality Unit) (Causal.staticCausality Unit) pointMap ∧
      IsRoughCauchy (Causal.staticCausality Unit) (pointMap '' {p | p.1 = 0}) ∧ ¬ Function.Surjective pointMap := by
  refine ⟨⟨Causal.staticCausality.causallyArcConnected, fun x => ⟨Unit, inferInstance, inferInstance, inferInstance,
    OpenPartialHomeomorph.refl _, trivial, Causal.chartIso_refl _⟩⟩, isOpenEmbedding_pointMap, isEMorphism_pointMap, ?_, fun h => ?_⟩
  · have : pointMap '' {p | p.1 = 0} = {p | p.1 = -1} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩; simp [pointMap, show q.1 = 0 from hq]
      · intro hp; exact ⟨(0, p.2), rfl, Prod.ext (by simp [pointMap, show p.1 = -1 from hp]) rfl⟩
    rw [this]
    exact ⟨fun x hx y hy => (staticCausality_slice_acausal_achronal ⊤ (-1) hx hy).2,
      staticCausality_isCauchySurface_level (-1)⟩
  · obtain ⟨p, hp⟩ := h (0, ())
    have := congrArg Prod.fst hp
    simp [pointMap] at this

end Point

/-! ## 4. Singular AdS spacetimes whose Causality is static -/

section Structure

open GX.SingularChartStructure

universe u v

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X] [Nontrivial X] {Ψ : ℝ × X → M} {c : ℝ}

/-- **Every Cauchy embedding of a spacetime with a static Causality is onto**, for a target in any universe. The
target is a Hausdorff particle structure; it is asked neither second countable nor causal. -/
theorem surjective_of_isCauchyEmbeddingFor [SecondCountableTopology S]
    (hΨ : Causal.IsEMorphism (Causal.staticCausality X) C Ψ) (hinj : Function.Injective Ψ)
    (hS : Ψ '' {p | p.1 = c} = S) {N : Type v} [TopologicalSpace N] [T2Space N] {B : SingularKStructure (-1) N}
    {D : Causal.Causality N} {i : M → N} (hB : B.IsParticleStructure) (hi : A.IsCauchyEmbeddingFor B C D i S) :
    Function.Surjective i := by
  haveI : SecondCountableTopology (i '' S) :=
    (hi.1.isOpenEmbedding.isEmbedding.homeomorphImage S).symm.secondCountableTopology
  haveI : SecondCountableTopology N := (hB.causalExtensionTargets_of_isCauchySurfaceFor hi.2.2).1.2.1
  have hφ : Causal.IsEMorphism (Causal.staticCausality X) D (i ∘ Ψ) :=
    (hi.1.isEMorphism hi.2.1.1 hi.2.2.1).comp hΨ
  have hc : Continuous (i ∘ Ψ) := by
    have := hφ.continuousOn; rwa [Opens.coe_top, continuousOn_univ] at this
  have ho : IsOpenEmbedding (i ∘ Ψ) := .of_continuous_injective_isOpenMap hc (hi.1.injective.comp hinj)
    fun V hV => hφ.isOpen_image ⟨V, hV⟩ le_top
  refine (surjective (c := c) (hB.localInputs hi.2.2.1) ho hφ ?_).of_comp
  rw [image_comp, hS]
  exact ⟨hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩

/-- An empty spacetime is maximal: the target has an empty Cauchy surface, so it is empty. -/
theorem isMaximalCauchy_of_isEmpty [IsEmpty M] : A.IsMaximalCauchy C S := fun N _ B D i hP hi => by
  haveI := particleTargets_t2Space hP
  have h0 : i '' S = ∅ := by rw [Set.eq_empty_of_isEmpty S, image_empty]
  haveI : SecondCountableTopology (i '' S) := by
    rw [h0]; infer_instance
  haveI : SecondCountableTopology N := (hP.2.causalExtensionTargets_of_isCauchySurfaceFor hi.2.2).1.2.1
  have h1 := (sides (hP.2.localInputs hi.2.2.1) ⟨hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2⟩).1
  rw [h0] at h1
  intro y
  have h2 := mem_univ y
  rw [← h1] at h2
  rcases h2 with (⟨s, hs, -⟩ | hs) | ⟨s, hs, -⟩ <;> exact absurd hs (notMem_empty _)

/-- **A spacetime with a static Causality is maximal** (l.2650–2652). -/
theorem isMaximalCauchy_of_static [SecondCountableTopology S]
    (hΨ : Causal.IsEMorphism (Causal.staticCausality X) C Ψ) (hinj : Function.Injective Ψ)
    (hS : Ψ '' {p | p.1 = c} = S) : A.IsMaximalCauchy C S := fun N _ B D i hP hi => by
  haveI := particleTargets_t2Space hP
  exact surjective_of_isCauchyEmbeddingFor hΨ hinj hS hP.2 hi

end Structure

/-! ## 5. The Fuchsian spacetimes `M(S)` -/

section Fuchsian

open GX.SingularChartStructure

universe u v

/-- A space with a chart at a point into a space where the image is not isolated has two points. -/
theorem nontrivial_of_chart {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] (φ : OpenPartialHomeomorph S Y)
    {x : S} (hx : x ∈ φ.source) (h : (𝓝[≠] (φ x)).NeBot) : Nontrivial S := by
  by_contra hS
  rw [not_nontrivial_iff_subsingleton] at hS
  have h1 : φ.target ⊆ {φ x} := fun y hy => by
    rw [← φ.right_inv hy, Subsingleton.elim (φ.symm y) x]; rfl
  have h2 : ({φ x} : Set Y) ∈ 𝓝 (φ x) := mem_of_superset (φ.open_target.mem_nhds (φ.map_source hx)) h1
  exact h.ne (by rw [nhdsWithin, inf_principal_eq_bot, compl_compl]; exact h2)

instance nontrivial_hypPlaneCone (α : ℝ) : Nontrivial (HypPlaneCone α) :=
  ⟨⟨HypPlaneCone.mk ⟨0, 0, le_rfl⟩, HypPlaneCone.mk ⟨1, 0, zero_le_one⟩, fun h => by
    have := congrArg HypPlaneCone.rad h
    simp [HypPlaneCone.rad_mk] at this⟩⟩

/-- A surface with a hyperbolic cone structure has two points. -/
theorem nontrivial_of_hypConeStructure {S : Type*} [MetricSpace S] (A : HypConeStructure S) (hM : A.IsConeMetric)
    (x : S) : Nontrivial S := by
  obtain ⟨V, hV, ⟨e, -, h, -⟩ | ⟨α, _, φ, h, -⟩⟩ := hM x
  · have hx := h (mem_of_mem_nhds hV)
    obtain ⟨k, hk⟩ := hypSn_exists_chart (e x)
    exact nontrivial_of_chart (e.trans k) (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hk⟩) inferInstance
  · refine nontrivial_of_chart φ (h (mem_of_mem_nhds hV)) ?_
    rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, h1, h2⟩ := exists_dist_pos_lt (φ x) hε
    exact ⟨y, fun h => by rw [show y = φ x from h, dist_self] at h1; exact lt_irrefl _ h1, h2⟩

/-- **The Fuchsian spacetime `M(S)` is maximal**: `S` a hyperbolic surface with cone points of any angles, with a
compatible geodesic metric, compact or not, marked by any level. `S` complete is not asked: without it no level is a Cauchy
surface, and the statement is empty. -/
theorem _root_.GX.HypConeStructure.isMaximalCauchy_level {S : Type u} [MetricSpace S] [Causal.GeodesicSpace S]
    [SecondCountableTopology S] (A : HypConeStructure S) (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (c : ℝ) :
    A.fuchsK.IsMaximalCauchy C {p : ℝ × S | p.1 = c} := by
  obtain rfl := A.eq_staticCausality hM hC
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · exact isMaximalCauchy_of_isEmpty
  · haveI := nontrivial_of_hypConeStructure A hM x
    exact isMaximalCauchy_of_static (Ψ := id) (c := c) Causal.IsEMorphism.id Function.injective_id (image_id _)

/-- **One particle of angle `α`, every `α > 0`**: `M = ℝ × HypPlaneCone α`, marked by a level, is a singular AdS
spacetime without interaction, singular along the line of the apex, with cone angle `α` there; the level is a Cauchy
surface, not compact; and `M` is maximal. -/
theorem particle_isMaximalCauchy (α : ℝ) (hα : 0 < α) (c : ℝ) : haveI : Fact (0 < α) := ⟨hα⟩
    let A := (HypPlaneCone.selfConeStructure α).fuchsK
    let C := Causal.staticCausality (HypPlaneCone α)
    let S : Set (ℝ × HypPlaneCone α) := {p | p.1 = c}
    IsSingularAdSSpacetime (ℝ × HypPlaneCone α) A ∧ A.IsParticleStructure ∧ A.sing = univ ×ˢ {HypPlaneCone.apex} ∧
      (∀ s : ℝ, ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData),
        Γ.coneAngle = α ∧ Causal.Flat.minkQ ((Γ.pt : HS 2) : Causal.Minkowski 2) < 0 ∧
          A.IsSingLinePointVia (s, HypPlaneCone.apex) Δ) ∧
      A.IsCauchySurfaceFor C S ∧ ¬ IsCompact S ∧ A.IsMaximalCauchy C S := by
  haveI : Fact (0 < α) := ⟨hα⟩
  obtain ⟨hM, -, -, -, h1, h2, h3, h4, -, -⟩ := HypPlaneCone.spacetime_particle_corresponding_singular_self α
  have hC := (HypPlaneCone.selfConeStructure α).toPrecausality_staticCausality hM
  refine ⟨h1, h2, h3, h4, (HypPlaneCone.selfConeStructure α).isCauchySurfaceFor_level hM hC c, fun hK => ?_,
    (HypPlaneCone.selfConeStructure α).isMaximalCauchy_level hM hC c⟩
  have h5 : Continuous fun p : ℝ × HypPlaneCone α => HypPlaneCone.rad p.2 := by
    unfold HypPlaneCone.rad; fun_prop
  obtain ⟨R, hR⟩ := (hK.image h5).bddAbove
  have h6 := hR ⟨(c, HypPlaneCone.mk ⟨max R 0 + 1, 0, by positivity⟩), rfl, rfl⟩
  change HypPlaneCone.rad (HypPlaneCone.mk _) ≤ R at h6
  rw [HypPlaneCone.rad_mk] at h6
  have := le_max_left R 0
  simp only at h6
  linarith

/-- **Instance `α = π`.** -/
theorem particle_pi_isMaximalCauchy : haveI : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
    (HypPlaneCone.selfConeStructure Real.pi).fuchsK.IsMaximalCauchy (Causal.staticCausality (HypPlaneCone Real.pi))
      {p : ℝ × HypPlaneCone Real.pi | p.1 = 0} := (particle_isMaximalCauchy Real.pi Real.pi_pos 0).2.2.2.2.2.2

/-- **Instance with a compact Cauchy surface**, the standing hypothesis of § 6.5 (l.2578): `S` the double of a
hyperbolic triangle of angles `π/4`, a sphere with three cone points of angle `π/2`. `M(S)` has three massive particles,
the level is a compact Cauchy surface, and `M(S)` is maximal. -/
theorem exists_compact_isMaximalCauchy : ∃ (S : Type) (_ : MetricSpace S) (_ : Causal.GeodesicSpace S)
    (A : HypConeStructure S) (p : Fin 3 → S), Nonempty (S ≃ₜ Sph2) ∧ Function.Injective p ∧ A.sing = range p ∧
      (∀ i, ∃ (_ : Fact (0 < 2 * (Real.pi / 4))) (φ : OpenPartialHomeomorph S (HypPlaneCone (2 * (Real.pi / 4)))),
        p i ∈ φ.source ∧ φ (p i) = HypPlaneCone.apex ∧
          A.toSingularChartStructure.IsIso (hypConeStructure (2 * (Real.pi / 4))) φ) ∧
      IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧ A.fuchsK.IsMassiveParticleStructure ∧
      ∀ c : ℝ, A.fuchsK.IsCauchySurfaceFor (Causal.staticCausality S) {x | x.1 = c} ∧
        IsCompact {x : ℝ × S | x.1 = c} ∧ A.fuchsK.IsMaximalCauchy (Causal.staticCausality S) {x | x.1 = c} := by
  obtain ⟨S, _, _, _, A, p, h1, h2, h3, h4, h8, h5, h6, -, -, -, h7⟩ :=
    exists_hypConeStructure_double_cauchy (fun _ => Real.pi / 4) (fun _ => by positivity)
      (by linarith [Real.pi_pos])
  exact ⟨S, inferInstance, inferInstance, A, p, h1, h2, h3, h8, h5, h6, fun c => ⟨(h7 c).1, (h7 c).2,
    A.isMaximalCauchy_level h4 (A.toPrecausality_staticCausality h4) c⟩⟩

end Fuchsian

/-! ## 6. The static domain of `ũAdS₃` -/

section AdS

open GX.SingularChartStructure

/-- The Fuchsian chart at `α = 2π`, with values in the static domain. -/
def staticDomainMap (p : ℝ × HypPlaneCone (2 * Real.pi)) : adsStaticDomain :=
  ⟨fuchsAdSChart p, by rw [← SetLike.mem_coe, ← image_fuchsAdSChart]; exact ⟨p, trivial, rfl⟩⟩

theorem isEMorphism_staticDomainMap : Causal.IsEMorphism (Causal.staticCausality (HypPlaneCone (2 * Real.pi)))
    ((adsCoverCausality.restrict adsStaticDomain).toSubtype) staticDomainMap := by
  have h2 := chartIso_fuchsAdSChart.isEMorphismOn
  have h3 : Causal.chartSource fuchsAdSChart = ⊤ := by
    ext x; show x ∈ fuchsAdSChart.source ↔ _; rw [fuchsAdSChart_source]; simp
  rw [h3] at h2
  exact Causal.IsEMorphism.codRestrict h2 fun p => (staticDomainMap p).2

theorem injective_staticDomainMap : Function.Injective staticDomainMap := fun p q h =>
  fuchsAdSChart.injOn (by rw [fuchsAdSChart_source]; trivial) (by rw [fuchsAdSChart_source]; trivial)
    (congrArg Subtype.val h)

theorem image_staticDomainMap : staticDomainMap '' {p | p.1 = 0} = Subtype.val ⁻¹' adsSlice 0 := by
  have h : ∀ p, (fuchsAdSChart p).angle = 0 ↔ p.1 = 0 := fun p =>
    (Iff.rfl : (fuchsAdSChart p).angle = 0 ↔ fuchsTime p.1 (HypPlaneCone.rad p.2) = 0).trans fuchsTime_eq_zero_iff
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩; exact (h p).2 hp
  · intro hz
    have hz' : (z : AdSCover 2) ∈ fuchsAdSChart '' univ := by rw [image_fuchsAdSChart]; exact z.2
    obtain ⟨p, -, hp⟩ := hz'
    exact ⟨p, (h p).1 (by rw [hp]; exact hz), Subtype.ext hp⟩

/-- **The static domain `{|θ| + d(Y, Y₀) < π/2}` of `ũAdS₃`, marked by `θ = 0`, is maximal.** -/
theorem adsStaticDomain_isMaximalCauchy : (adsCoverStructure.restrictOpens adsStaticDomain).IsMaximalCauchy
    ((adsCoverCausality.restrict adsStaticDomain).toSubtype) (Subtype.val ⁻¹' adsSlice 0) := by
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  exact isMaximalCauchy_of_static isEMorphism_staticDomainMap injective_staticDomainMap image_staticDomainMap

/-- **The maximal extension of the sub-domain `{|θ| < min(1, π/2 − d(Y, Y₀))}`**, which is not maximal, is the static
domain: the inclusion is a Cauchy embedding, it is not onto, its target is maximal, and every maximal extension of
the sub-domain is isometric to the static domain, by a map that is the identity on the sub-domain. -/
theorem adsStaticSubdomain_maximal_extension :
    let V := adsNestedOpens adsStaticDomain adsStaticSubdomain
    let B := adsCoverStructure.restrictOpens adsStaticDomain
    let D := (adsCoverCausality.restrict adsStaticDomain).toSubtype
    let S : Set V := Subtype.val ⁻¹' (Subtype.val ⁻¹' adsSlice 0)
    (B.restrictOpens V).IsCauchyEmbeddingFor B (D.restrict V).toSubtype D Subtype.val S ∧
      ¬ Function.Surjective (Subtype.val : V → adsStaticDomain) ∧ B.IsMaximalCauchy D (Subtype.val '' S) ∧
      ∀ (N : Type) [TopologicalSpace N] (B' : SingularKStructure (-1) N) (D' : Causal.Causality N) (i : V → N),
        IsSingularAdSSpacetime N B' → B'.IsParticleStructure →
        (B.restrictOpens V).IsCauchyEmbeddingFor B' (D.restrict V).toSubtype D' i S → B'.IsMaximalCauchy D' (i '' S) →
        ∃ φ : adsStaticDomain ≃ₜ N, B.IsIso B' φ.toOpenPartialHomeomorph ∧ φ ∘ Subtype.val = i ∧
          φ '' (Subtype.val '' S) = i '' S := by
  intro V B D S
  haveI : SecondCountableTopology (AdSCover 2) :=
    inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2)))
  haveI : T2Space (AdSCover 2) := adsCover_isTopologicalManifold.t2Space
  have hB : B.IsParticleStructure := IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure
  have hS : Subtype.val '' S = Subtype.val ⁻¹' adsSlice 0 := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe]
    exact inter_eq_left.2 fun z hz => adsSlice_zero_subset_adsStaticSubdomain hz
  have hm : B.IsMaximalCauchy D (Subtype.val '' S) := by rw [hS]; exact adsStaticDomain_isMaximalCauchy
  refine ⟨adsStatic_isCauchyEmbeddingFor, adsStatic_not_surjective, hm, fun N _ B' D' i h1 h2 h3 h4 => ?_⟩
  exact maximal_extension_unique hB.isSingularAdSSpacetime hB h1 h2 adsStatic_isCauchyEmbeddingFor h3 hm h4

end AdS

end GX.StaticMaximal
