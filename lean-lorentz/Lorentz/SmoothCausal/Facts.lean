import Lorentz.SmoothCausal.TimelikeSlabs
import Causal.CauchySliceCausal
import Causal.CBG.A2Facts

/-!
# The causal facts of `Causal.CBG.KGeometry` for the metrics of the package

Target T-loc-smooth-causal-ladder (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). **No label is marked.**

1. Used from lean-causal (module `Causal.CBG.A2Facts`): `Causal.CBG.A2Facts C sing₀`, the bodies of the fields A2 of
   `Causal.CBG.KGeometry` for one causality (the eight facts of DEC-311, the time function, which is a theorem over a geometry,
   and the two slabs), and
   `Causal.CBG.kSide_empty`, the `K`-calculus `KSide C S ∅`
   from global hyperbolicity, push-up and chronal neighbours.
2. **A locally Lipschitz metric and ETT's Cauchy surfaces**, `sing₀ = ∅`:
   `TimeOrientation.causality_a2Facts` (`Metric.IsCkMetric.a2Facts` for a C¹ metric); `causality_compactSlabs`,
   `causality_compactSlabs_opens`; `causality_kSide`, `causality_kSide_dual`; the fields A4
   `causality_slice_future`, `causality_slice_past`, from `Causal.CauchySliceCausal`.
3. **A C² metric and the Cauchy surfaces of the timelike curves** (`IsTimelikeCauchyOn`, implied by ETT's):
   `IsTimelikeCauchyOn.kSide`, `kSide_dual`; `exists_isSlice_of_isTimelikeCauchyOn` and its past form:
   `exists_isSlice` without the hypothesis `CompactSlabs`.

## Hypothesis checklist

| target | here |
|---|---|
| C¹ metric on a C² manifold | ⚠ weakened in part 2: locally Lipschitz; ⚠ strengthened in part 3: C² on a C³ manifold |
| Hausdorff, finite dimension | ✓ carried |
| second countable | ✓ carried in part 2; ⚠ replaced by connected in part 3 (Geroch's theorem) |
| globally hyperbolic | ✓ carried |
| the vacuum equations | not used |

## SCOPE (disclosed)

* No `Causal.CBG.Geometry` is built here: `glue` and `transport` are in `Lorentz/StructureGlue/`, the restart in
  `Lorentz/VacuumRestart/`, the assembly in `Lorentz/VacuumGeometry/Geometry.lean` (`classGeometry`). That a
  `KGeometry` gives `A2Facts` for each of its structures is `Causal.CBG.KGeometry.a2Facts`.
* The twelfth field A2, `secondCountable_of_cauchy`, is `Lorentz.TimeOrientation.secondCountable_of_cauchy`, for a C²
  metric. For a C¹ or Lipschitz one it is open here.
* The fields of `Geometry` name `IsCauchySurface`, ETT's; so does part 2.
* The nine facts of `A2Facts` that name no Cauchy surface are also in `causality_geometryFacts`
  (`Lorentz.GloballyHyperbolic`), as a conjunction.
* `slice_future` and `slice_past` are fields of `Causal.CBG.GermGeometry` at the pinned lean-causal, no longer of
  `Causal.CBG.Geometry`, which has the restart in their place.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace Lorentz

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace TimeOrientation

variable {g : Metric E M} (τ : TimeOrientation g)

/-! ## 2. A locally Lipschitz metric, ETT's Cauchy surfaces -/

section Lipschitz

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] [T2Space M] [SecondCountableTopology M]
  (hg : g.IsLocallyLipschitz)
include hg

/-- **The slabs under a Cauchy surface (ETT's) of a globally hyperbolic locally Lipschitz metric are
compact.** -/
theorem causality_compactSlabs (hG : τ.causality.GloballyHyperbolic) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : τ.causality.CompactSlabs ⊤ S :=
  Causal.Causality.compactSlabs_of_isCauchySurface hG τ.causality_causallyArcConnected
    (τ.causality_pushUp hg) τ.causality_chronalNeighbours hS

/-- **The form on an open set `W`**: `W` globally hyperbolic, `S` a Cauchy surface of `W`. -/
theorem causality_compactSlabs_opens {W : Opens M} (hG : τ.causality.GloballyHyperbolicOn W)
    {S : Set M} (hS : τ.causality.IsCauchySurfaceOn W S) : τ.causality.CompactSlabs W S :=
  Causal.Causality.compactSlabs_of_isCauchySurfaceOn_of_ladder hG τ.causality_causallyArcConnected
    (τ.causality_pushUp hg) τ.causality_chronalNeighbours hS

/-- **The facts A2 of `Causal.CBG.KGeometry` hold for a globally hyperbolic locally Lipschitz metric, with an
empty singular set.** A C¹ metric is locally Lipschitz: `Metric.IsCkMetric.a2Facts`. -/
theorem causality_a2Facts (hG : τ.causality.GloballyHyperbolic) :
    Causal.CBG.A2Facts τ.causality ∅ :=
  Causal.CBG.a2Facts_empty hG τ.causality_causallyArcConnected (τ.causality_pushUp hg)
    τ.causality_chronalNeighbours

/-- **The `K`-calculus of a locally Lipschitz metric, to the future of a Cauchy surface (ETT's)**, with no
singular point. -/
theorem causality_kSide (hG : τ.causality.GloballyHyperbolic) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : Causal.CBG.KSide τ.causality S ∅ :=
  Causal.CBG.kSide_empty hG (τ.causality_pushUp hg) τ.causality_chronalNeighbours
    (fun y hy ↦ Causal.Causality.Jplus_mem_nhds_of_mem_Iplus (hS.mem_Iplus_of_mem_Jplus_diff hG.1
      τ.causality_causallyArcConnected (τ.causality_pushUp hg)
      (Causal.Causality.Iminus_nonempty_of_mem_Zminus (τ.causality_chronalPastNeighbours.mem_Zminus y)) hy))
    fun x ↦ by rw [inter_comm]; exact (τ.causality_compactSlabs hg hG hS x).1

/-- **To the past of a Cauchy surface (ETT's)**: the `K`-calculus of the time-reversed causality. -/
theorem causality_kSide_dual (hG : τ.causality.GloballyHyperbolic) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : Causal.CBG.KSide τ.causality.dual S ∅ := by
  rw [← reverse_causality]
  refine τ.reverse.causality_kSide hg ?_ ?_ <;> rw [reverse_causality]
  exacts [Causal.Causality.dual_globallyHyperbolic.2 hG, Causal.Causality.dual_isCauchySurfaceOn.2 hS]

/-- **The field A4 `slice_future` of `Causal.CBG.GermGeometry`** for a locally Lipschitz metric. The global
hyperbolicity of `U` is not used. -/
theorem causality_slice_future (U : Opens M) (S : Set M) (hG : τ.causality.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : τ.causality.IsCauchySurface S) (hS' : τ.causality.IsCauchySurfaceOn U S)
    (p : M) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S = {p})
    (O : Opens M) (hO : p ∈ O) : ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.GloballyHyperbolicOn U' ∧ τ.causality.IsCauchySurfaceOn U' S := by
  obtain ⟨U', -, h1, h2, -, h3⟩ := Causal.Causality.exists_cauchy_slice_future_of_isCauchySurface hG
    τ.causality_causallyArcConnected (τ.causality_pushUp hg) τ.causality_chronalNeighbours hSU hS hS' hp
    hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3⟩

/-- **The field A4 `slice_past`.** -/
theorem causality_slice_past (U : Opens M) (S : Set M) (hG : τ.causality.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : τ.causality.IsCauchySurface S) (hS' : τ.causality.IsCauchySurfaceOn U S)
    (p : M) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ τ.causality.Jminus ⊤ S)
    (h310 : τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S = {p})
    (O : Opens M) (hO : p ∈ O) : ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      τ.causality.GloballyHyperbolicOn U' ∧ τ.causality.IsCauchySurfaceOn U' S := by
  obtain ⟨U', -, h1, h2, -, h3⟩ := Causal.Causality.exists_cauchy_slice_past_of_isCauchySurface hG
    τ.causality_causallyArcConnected (τ.causality_pushUp hg) τ.causality_chronalNeighbours hSU hS hS' hp
    hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3⟩

end Lipschitz

/-- **The facts A2 for a C^n metric, `n ≥ 1`**, on a C² manifold. -/
theorem _root_.Lorentz.Metric.IsCkMetric.a2Facts [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M]
    [T2Space M] [SecondCountableTopology M] {n : ℕ∞ω} (hn : 1 ≤ n) (hg : g.IsCkMetric n)
    (hG : τ.causality.GloballyHyperbolic) : Causal.CBG.A2Facts τ.causality ∅ :=
  τ.causality_a2Facts (hg.isLocallyLipschitz_of_one_le hn) hG

/-! ## 3. A C² metric, the Cauchy surfaces of the timelike curves -/

section Timelike

variable {τ} [FiniteDimensional ℝ E] [T2Space M]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M}
include hm hmn hk hg

/-- A connected spacetime of class C² is second countable (Geroch), in the classes of the package. -/
theorem secondCountableTopology_of_succ_le [PreconnectedSpace M] : SecondCountableTopology M := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  exact Metric.secondCountableTopology (hg.of_le (two_le_of_succ_le hm hmn))

/-- **The `K`-calculus to the future of a Cauchy surface of the timelike curves**, with no singular point. -/
theorem IsTimelikeCauchyOn.kSide [PreconnectedSpace M] (hG : τ.causality.GloballyHyperbolic)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) : Causal.CBG.KSide τ.causality S ∅ := by
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  exact Causal.CBG.kSide_empty hG (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
      (hg.of_le (two_le_of_succ_le hm hmn))).2.1 τ.causality_chronalNeighbours
    (fun y hy ↦ Causal.Causality.Jplus_mem_nhds_of_mem_Iplus
      (hS.Jplus_diff_subset_Iplus hm hmn hk hg hG.1 hy))
    fun x ↦ by rw [inter_comm]; exact (hS.compactSlabs hm hmn hk hg hG x).1

/-- **To the past of a Cauchy surface of the timelike curves.** -/
theorem IsTimelikeCauchyOn.kSide_dual [PreconnectedSpace M] (hG : τ.causality.GloballyHyperbolic)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) : Causal.CBG.KSide τ.causality.dual S ∅ := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  rw [← reverse_causality]
  refine (hS.reverse hm0).kSide hm hmn hk hg ?_
  rw [reverse_causality]
  exact Causal.Causality.dual_globallyHyperbolic.2 hG

/-- **The spacelike slice at a boundary point with (3.10), without the hypothesis on the slabs**:
`exists_isSlice` for a connected `M`. -/
theorem exists_isSlice_of_isTimelikeCauchyOn [PreconnectedSpace M] {U : Opens M}
    (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S) {p : M}
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ τ.causality.Jplus ⊤ S)
    (h310 : τ.causality.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.IsSlice m S U W V w p q r₀ c ∧
      τ.causality.Jminus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jplus ⊤ S ⊆ {r₀} :=
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg
  exists_isSlice hm hmn hk hg hG hSU hS hS' (hS.compactSlabs hm hmn hk hg hG) hp hpS h310 hO

/-- **The past form.** -/
theorem exists_isSlice_past_of_isTimelikeCauchyOn [PreconnectedSpace M] {U : Opens M}
    (hG : τ.causality.GloballyHyperbolic) (hSU : S ⊆ U)
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hS' : τ.IsTimelikeCauchyOn m U S) {p : M}
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ τ.causality.Jminus ⊤ S)
    (h310 : τ.causality.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S ⊆ {p})
    {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (V W : Opens M) (w : ∀ x : M, M → TangentSpace 𝓘(ℝ, E) x) (q r₀ : M) (c : ℝ),
      closure (V : Set M) ⊆ O ∧ τ.reverse.IsSlice m S U W V w p q r₀ c ∧
      τ.causality.Jplus ⊤ {r₀} ∩ frontier (U : Set M) ∩ τ.causality.Jminus ⊤ S ⊆ {r₀} :=
  haveI := secondCountableTopology_of_succ_le hm hmn hk hg
  exists_isSlice_past hm hmn hk hg hG hSU hS hS' (hS.compactSlabs hm hmn hk hg hG) hp hpS h310 hO

end Timelike

end TimeOrientation

end Lorentz
