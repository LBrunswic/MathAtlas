import Lorentz.GaussLemma.Manifold
import Lorentz.GloballyHyperbolic

/-!
# A connected Hausdorff manifold of finite dimension with a C² Lorentzian metric is second countable (Geroch)

Target T-lor-second-countable of `programme/roadmap.toml`: no paper, no label. The theorem is Geroch's
(*Spinor structure of space-times in general relativity I*, 1968, appendix), for a smooth metric in the
citation of Sbierski (arXiv:1309.7591, proof of Theorem 2.8, item 5); here the metric is C². The proof is
not his: it uses the exponential maps in place of the bundle of frames.

* `secondCountableTopology_of_isLindelof_reach`: pure topology. In a preconnected space where every point
  has a second countable open neighbourhood, suppose that each `p` reaches a Lindelöf set `F p` and that
  every `q` is reached from all the points near `q`. Then the space is second countable.
* `Metric.isLindelof_image_expAt`: `exp_p` of its whole domain is Lindelöf, for a separable `E`.
  `Metric.eventually_mem_image_expAt`: `q` is `exp_p v` for some `v`, for every `p` near `q`.
* `Metric.secondCountableTopology`: **Geroch's theorem**.
  `Metric.secondCountableTopology_of_isStrong`: the same for `E` second countable, of finite or infinite
  dimension, and a strong metric (`g.IsStrong`: at every point `v ↦ g(v, ·)` is an isomorphism of the
  tangent space onto its dual; automatic in finite dimension).
* `TimeOrientation.secondCountable_of_cauchy`: the statement of the field `secondCountable_of_cauchy` of
  `Causal.CBG.Geometry`, for the causality of a time-oriented C² metric. Its three hypotheses
  (globally hyperbolic, `S` a Cauchy surface, `S` second countable) are **not used**.
* `minkowski_secondCountableTopology`, `minkowski_secondCountable_of_cauchy`: Minkowski space satisfies the
  hypotheses.

The proof of the first item: let `O x` be second countable open neighbourhoods and `D x` a countable dense
subset of `O x`. Each `F p` is covered by countably many `O y`. Close a point `x₀` under « the `y` that
cover `F p`, for `p ∈ D x` »: this gives a countable set `S`. The union of the `O x`, `x ∈ S`, is closed: a
point `q` of its closure is reached from all the points of a neighbourhood, which contains some `p ∈ D x`
with `x ∈ S`, and `F p` is in the union. So it is the whole space.

## Hypothesis checklist

| target's hypothesis | here |
|---|---|
| `M` connected | ⚠ weakened to `PreconnectedSpace M`; `ConnectedSpace M` in the field |
| `M` Hausdorff | ✓ carried: the end point of a geodesic is then unique |
| `E` finite-dimensional | ✓ carried; ⚠ weakened to `E` second countable and `g.IsStrong` in `secondCountableTopology_of_isStrong` |
| `g` a C² Lorentzian metric | ✓ carried, on a C³ manifold (the package's convention for a C² metric) |
| no countability of `M` | ✓ none asked, here or in the lemmas used |
| field: globally hyperbolic, `S` a Cauchy surface, `S` second countable | ✓ carried and not used |

## SCOPE (disclosed)

* The metric is Lorentzian (`Lorentz.Metric`). The proof uses only its geodesics, so it would hold for any
  C¹ connection, but the package has geodesics for these metrics only.
* A metric that is only C¹ or Lipschitz is not treated.
* That connectedness and separation cannot be dropped is not formalized.
* `Causal.CBG.Geometry` asks a type `Str M` of structures, here `LorentzStructure` (`Lorentz/StructureGlue/`); the field
  for the one of `campaign/T-loc-vacuum-rigid/Probe.lean` is checked in
  `campaign/T-lor-second-countable/Probe.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ### Topology -/

/-- **A preconnected, locally second countable space is second countable** if each `p` has a Lindelöf set
`F p` such that every `q` belongs to `F p` for all `p` near `q`. -/
theorem secondCountableTopology_of_isLindelof_reach {X : Type v} [TopologicalSpace X]
    [PreconnectedSpace X] (hX : ∀ x : X, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ SecondCountableTopology O)
    (F : X → Set X) (hF : ∀ p, IsLindelof (F p)) (hq : ∀ q, ∀ᶠ p in 𝓝 q, q ∈ F p) :
    SecondCountableTopology X := by
  rcases isEmpty_or_nonempty X with hX0 | ⟨⟨x₀⟩⟩
  · exact (Finite.toSecondCountableTopology : SecondCountableTopology X)
  choose O hOo hxO hO2 using hX
  -- a countable dense subset `D x` of `O x`
  have hD : ∀ x, ∃ D : Set X, D.Countable ∧ ∀ U : Set X, IsOpen U → (U ∩ O x).Nonempty →
      (U ∩ D).Nonempty := fun x ↦ by
    haveI := hO2 x
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (O x)
    refine ⟨Subtype.val '' D, hDc.image _, ?_⟩
    rintro U hU ⟨y, hyU, hyO⟩
    obtain ⟨z, hzU, hzD⟩ := hDd.inter_open_nonempty _ (hU.preimage continuous_subtype_val) ⟨⟨y, hyO⟩, hyU⟩
    exact ⟨z, hzU, z, hzD, rfl⟩
  choose D hDc hDd using hD
  -- countably many `O y` cover `F p`
  have hc : ∀ p, ∃ c : Set X, c.Countable ∧ F p ⊆ ⋃ y ∈ c, O y := fun p ↦ by
    obtain ⟨c, hc, -, h⟩ := (hF p).elim_nhds_subcover O fun x _ ↦ (hOo x).mem_nhds (hxO x)
    exact ⟨c, hc, h⟩
  choose c hcc hcF using hc
  -- the closure of `x₀` under the two operations
  let S : ℕ → Set X := fun n ↦ Nat.rec {x₀} (fun _ A ↦ ⋃ x ∈ A, ⋃ p ∈ D x, c p) n
  have hSc : ∀ n, (S n).Countable := fun n ↦ by
    induction n with
    | zero => exact countable_singleton x₀
    | succ n ih => exact ih.biUnion fun x _ ↦ (hDc x).biUnion fun p _ ↦ hcc p
  have hTc : (⋃ n, S n).Countable := countable_iUnion hSc
  have hVo : IsOpen (⋃ x ∈ ⋃ n, S n, O x) := isOpen_biUnion fun x _ ↦ hOo x
  have hVc : IsClosed (⋃ x ∈ ⋃ n, S n, O x) := by
    refine isClosed_of_closure_subset fun q hqV ↦ ?_
    obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.1 (hq q)
    obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hqV W hWo hqW
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hyV
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    obtain ⟨p, hpW, hpD⟩ := hDd x W hWo ⟨y, hyW, hyx⟩
    obtain ⟨z, hz, hqz⟩ := mem_iUnion₂.1 (hcF p (hW p hpW))
    exact mem_iUnion₂.2 ⟨z, mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨x, hn, mem_iUnion₂.2 ⟨p, hpD, hz⟩⟩⟩, hqz⟩
  have hV : (⋃ x ∈ ⋃ n, S n, O x) = univ := IsClopen.eq_univ ⟨hVc, hVo⟩
    ⟨x₀, mem_iUnion₂.2 ⟨x₀, mem_iUnion.2 ⟨0, mem_singleton x₀⟩, hxO x₀⟩⟩
  haveI := hTc.to_subtype
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun x : ↥(⋃ n, S n) ↦ O x) (fun x ↦ hOo x) (by rwa [← biUnion_eq_iUnion (t := fun x _ ↦ O x)])

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ### The exponential maps -/

namespace Metric

variable {g : Metric E M} [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]

/-- The set `exp_p (dom exp_p)` of the points reached by the geodesics from `p` is Lindelöf. -/
theorem isLindelof_image_expAt [SecondCountableTopology E] (hg : g.IsCkMetric 2) (p : M) :
    IsLindelof (g.expAt p '' g.expDomainAt p) :=
  (HereditarilyLindelofSpace.isLindelof _).image_of_continuousOn
    (contMDiffOn_expAt (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg
      p).2.continuousOn

/-- Every `q` is reached by a geodesic from each of the points `p` near `q`. -/
theorem eventually_mem_image_expAt (hg : g.IsCkMetric 2) (q : M) :
    ∀ᶠ p in 𝓝 q, q ∈ g.expAt p '' g.expDomainAt p := by
  obtain ⟨Φ, h1, h2⟩ := isLocalDiffeomorphAt_prod_exp (m := 1) one_ne_zero (n := 2) (k := 3)
    (by norm_num) (by norm_num) hg q
  have h3 : (fun p : TangentBundle 𝓘(ℝ, E) M ↦ (p.1, g.exp p)) =ᶠ[𝓝 ⟨q, 0⟩]
      Φ.toOpenPartialHomeomorph := eventually_of_mem (Φ.open_source.mem_nhds h1) h2
  have h4 : map (fun p : TangentBundle 𝓘(ℝ, E) M ↦ (p.1, g.exp p)) (𝓝 ⟨q, 0⟩) = 𝓝 (q, q) := by
    rw [map_congr h3, Φ.toOpenPartialHomeomorph.map_nhds_eq h1]
    congr 1
    exact (h2 h1).symm.trans (Prod.ext rfl (exp_zero hg q).2)
  have h5 : (fun p : TangentBundle 𝓘(ℝ, E) M ↦ (p.1, g.exp p)) '' g.expDomain ∈ 𝓝 (q, q) := by
    rw [← h4]
    exact image_mem_map ((isOpen_expDomain hg).mem_nhds (exp_zero hg q).1)
  have h6 : Tendsto (fun p : M ↦ (p, q)) (𝓝 q) (𝓝 (q, q)) :=
    (continuous_id.prodMk continuous_const).tendsto q
  filter_upwards [h6 h5] with p hp
  obtain ⟨⟨p', v⟩, hv, h7⟩ := hp
  obtain ⟨rfl, h8⟩ := Prod.mk.inj h7
  exact ⟨v, hv, h8⟩

/-! ### Geroch's theorem -/

/-- Geroch's theorem for a second countable model space `E` of any dimension and a strong metric. -/
theorem secondCountableTopology_of_isStrong [SecondCountableTopology E] [PreconnectedSpace M]
    (hg : g.IsCkMetric 2) : SecondCountableTopology M :=
  secondCountableTopology_of_isLindelof_reach
    (fun x ↦ ⟨(chartAt E x).source, (chartAt E x).open_source, mem_chart_source E x,
      (chartAt E x).secondCountableTopology_source⟩)
    _ (isLindelof_image_expAt hg) (eventually_mem_image_expAt hg)

omit [g.IsStrong] in
/-- **Geroch's theorem** (1968, there for a smooth metric): a connected Hausdorff manifold of finite
dimension with a C² Lorentzian metric is second countable. -/
theorem secondCountableTopology [FiniteDimensional ℝ E] [PreconnectedSpace M] (hg : g.IsCkMetric 2) :
    SecondCountableTopology M :=
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  secondCountableTopology_of_isStrong hg

end Metric

/-- **The field `secondCountable_of_cauchy` of `Causal.CBG.Geometry`** for the causality of a time-oriented
C² Lorentzian metric in finite dimension. Global hyperbolicity, the Cauchy surface and its second
countability are not used: this is `Metric.secondCountableTopology`. -/
theorem TimeOrientation.secondCountable_of_cauchy [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M] [ConnectedSpace M] {g : Metric E M} (hg : g.IsCkMetric 2)
    (τ : TimeOrientation g) : τ.causality.GloballyHyperbolic → ∀ S : Set M,
      τ.causality.IsCauchySurface S → SecondCountableTopology S → SecondCountableTopology M :=
  fun _ _ _ _ ↦ Metric.secondCountableTopology hg

/-! ### Minkowski space -/

section Minkowski

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- An instance of `Metric.secondCountableTopology_of_isStrong`: `ℝ × F`, `F` a separable Hilbert space,
of infinite dimension if one wants. -/
theorem minkowski_secondCountableTopology [CompleteSpace F] [SecondCountableTopology F] :
    SecondCountableTopology (ℝ × F) :=
  Metric.secondCountableTopology_of_isStrong (minkowski_isCkMetric F 2)

/-- An instance of `TimeOrientation.secondCountable_of_cauchy`, its three hypotheses included: Minkowski
space is globally hyperbolic and `{t = 0}` is a second countable Cauchy surface. -/
theorem minkowski_secondCountable_of_cauchy [FiniteDimensional ℝ F] :
    SecondCountableTopology (ℝ × F) :=
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  (minkowskiTime F).secondCountable_of_cauchy (minkowski_isCkMetric F 2)
    minkowskiTime_globallyHyperbolic _ minkowskiTime_isCauchySurface inferInstance

end Minkowski

end Lorentz
