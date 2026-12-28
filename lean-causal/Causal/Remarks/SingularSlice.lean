import Causal.CauchySliceOrder
import Causal.Remarks.SingularRowsDiamondPast
import Causal.Remarks.SingularRowsCauchyExt

/-!
# The enlargement past a spacelike boundary point, at every singular flat spacetime

ETT programme, layer 3 (T-abs-cauchy-slice-order): the instances of `Causal.CauchySliceOrder`. **No label is marked.**

* `SingularSlice.exists_cauchy_slice_future`, `…_past`: at every globally hyperbolic, Hausdorff, second countable
  `E_{≥0}`-manifold, for every spacelike boundary point, regular, massive or BTZ. The compact slabs are
  `SingularRowsDiamond` and `SingularRowsDiamondPast`. Connectedness is not used.
* `SingularSlice.e0_future_btz`, `SingularSlice.e0_past_btz`: `E₀`, with a Cauchy time function `T`, `S = T⁻¹(0)`, and `p`
  the BTZ point with `T p = 1`, `U = {T < 1}`, or `T p = -1`, `U = {T > -1}`. `I⁻(p) = ∅`, so
  `Causality.exists_cauchy_slice_future_of_stronglyTarentin` does not apply: `Z⁻(M) = M` fails at `p`.

## SCOPE (disclosed)

* Only the causality is enlarged: no morphism, no singular `(G,X)`-structure on the new open set beyond that of `M`.
* In the two examples `∂U` is a level of `T`, so it is spacelike at every point; what is new is that `p` is a BTZ point.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace SingularSlice

section Manifold

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} {U : Opens M} {S : Set M} {p : M}

/-- **The enlargement at a future boundary point of an `E_{≥0}`-manifold**, BTZ points included. -/
theorem exists_cauchy_slice_future
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : C.IsCauchySurface S) (hSU' : C.IsCauchySurfaceOn U S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jplus ⊤ S) (h310 : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧ C.IsCauchySurfaceOn U' S :=
  Causality.exists_cauchy_slice_future_of_tarentin hG (SFALocal.tarentin hC)
    (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hSU hS hSU'
    (SingularRowsDiamond.isCompact_Jplus_inter_Jminus C.absolutelyMinimal hC hG hS)
    (SingularRowsDiamondPast.isCompact_Jminus_inter_Jplus C.absolutelyMinimal hC hG hS) hp hpS h310 hO

/-- **The enlargement at a past boundary point of an `E_{≥0}`-manifold**, BTZ points included. -/
theorem exists_cauchy_slice_past
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hG : C.GloballyHyperbolic)
    (hSU : S ⊆ U) (hS : C.IsCauchySurface S) (hSU' : C.IsCauchySurfaceOn U S) (hp : p ∈ frontier (U : Set M))
    (hpS : p ∈ C.Jminus ⊤ S) (h310 : C.Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jminus ⊤ S ⊆ {p}) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∃ U' : Opens M, p ∈ U' ∧ U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      C.CausallyConvexIn (U' : Set M) ⊤ ∧ C.GloballyHyperbolicOn U' ∧ C.IsCauchySurfaceOn U' S :=
  Causality.exists_cauchy_slice_past_of_tarentin hG (SFALocal.tarentin hC)
    (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hSU hS hSU'
    (SingularRowsDiamond.isCompact_Jplus_inter_Jminus C.absolutelyMinimal hC hG hS)
    (SingularRowsDiamondPast.isCompact_Jminus_inter_Jplus C.absolutelyMinimal hC hG hS) hp hpS h310 hO

end Manifold

/-! ### Two BTZ points of `E₀` -/

section E0

open SingularRowsCauchyExt SingularRowsSplitting

attribute [local instance] E0GX.singularGX

/-- **A BTZ point on the future boundary of a sub-development of `E₀`**: every hypothesis holds, `I⁻(p) = ∅`, and `U`
enlarges past `p` inside every neighbourhood of `p`. -/
theorem e0_future_btz : ∃ (U : Opens E0) (S : Set E0) (p : E0),
    S ⊆ U ∧ E0.causality.IsCauchySurface S ∧ E0.causality.IsCauchySurfaceOn U S ∧ p ∈ frontier (U : Set E0) ∧
      p ∈ E0.causality.Jplus ⊤ S ∧ p ∈ SFALocal.sing E0 0 ∧ E0.causality.Iminus ⊤ {p} = ∅ ∧
      ∀ O ∈ 𝓝 p, ∃ U' : Opens E0, p ∈ U' ∧ U < U' ∧ (U' : Set E0) ⊆ U ∪ O ∧
        E0.causality.CausallyConvexIn (U' : Set E0) ⊤ ∧ E0.causality.GloballyHyperbolicOn U' ∧
        E0.causality.IsCauchySurfaceOn U' S := by
  obtain ⟨T, hT, hTs⟩ := exists_cauchyTimeFunction
  have hTc := hT.1.continuous
  obtain ⟨t₀, ht₀⟩ := exists_tauFlow_level hT hTs ((0 : ℝ), (0 : ℂ)) 0
  obtain ⟨t₁, ht₁⟩ := exists_tauFlow_level hT hTs ((0 : ℝ), (0 : ℂ)) 1
  have h01 : t₀ < t₁ := lt_of_time_lt hTs _ (by rw [ht₀, ht₁]; exact zero_lt_one)
  set p := tauFlow t₁ ((0 : ℝ), (0 : ℂ)) with hp
  have hpax : p ∈ SFALocal.sing E0 0 := by
    rw [SFALocal.nonvacuous_e0.2.2.1]; exact tauFlow_mem_axis.2 rfl
  have hsub := level_subset_sublevel hTc (zero_lt_one (α := ℝ))
  have hS := isCauchySurface_level hT hTs 0
  have hSU' := isCauchySurfaceOn_sublevel hT hTs (zero_lt_one (α := ℝ))
  have hpU : p ∉ sublevel hTc 1 := fun h => by
    have h' : T p < 1 := h
    linarith
  have hpf : p ∈ frontier (sublevel hTc 1 : Set E0) := by
    rw [(sublevel hTc 1).isOpen.frontier_eq]
    have hc : Continuous fun s : ℝ => tauFlow s ((0 : ℝ), (0 : ℂ)) :=
      tauFlow.continuous continuous_id continuous_const
    refine ⟨mem_closure_of_tendsto ((hc.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Iio t₁)))
      (eventually_nhdsWithin_of_forall fun s hs => ?_), hpU⟩
    show T _ < 1
    have h' := time_lt_of_lt hTs ((0 : ℝ), (0 : ℂ)) (show s < t₁ from hs)
    rw [ht₁] at h'
    exact h'
  have hpS : p ∈ E0.causality.Jplus ⊤ (T ⁻¹' {0}) := ⟨_, ht₀, isCausalFlow_tauFlow.le _ h01.le⟩
  refine ⟨sublevel hTc 1, T ⁻¹' {0}, p, hsub, hS, hSU', hpf, hpS, hpax,
    SFALocal.e0_singularFlatAxioms.Iminus_eq_empty p hpax, fun O hO => ?_⟩
  refine exists_cauchy_slice_future SFALocal.nonvacuous_e0.2.1 E0.globallyHyperbolic hsub hS hSU' hpf hpS ?_ hO
  rintro y ⟨⟨hyp, hyf⟩, -⟩
  by_contra hne
  have h1 : T y = 1 := frontier_lt_subset_eq hTc continuous_const hyf
  have h2 := hTs y p (Precausality.mem_Jminus_singleton.1 hyp) hne
  rw [h1, ht₁] at h2
  exact lt_irrefl _ h2

/-- **A BTZ point on the past boundary of a sub-development of `E₀`**: `U = {T > -1}`. -/
theorem e0_past_btz : ∃ (U : Opens E0) (S : Set E0) (p : E0),
    S ⊆ U ∧ E0.causality.IsCauchySurface S ∧ E0.causality.IsCauchySurfaceOn U S ∧ p ∈ frontier (U : Set E0) ∧
      p ∈ E0.causality.Jminus ⊤ S ∧ p ∈ SFALocal.sing E0 0 ∧ E0.causality.Iminus ⊤ {p} = ∅ ∧
      ∀ O ∈ 𝓝 p, ∃ U' : Opens E0, p ∈ U' ∧ U < U' ∧ (U' : Set E0) ⊆ U ∪ O ∧
        E0.causality.CausallyConvexIn (U' : Set E0) ⊤ ∧ E0.causality.GloballyHyperbolicOn U' ∧
        E0.causality.IsCauchySurfaceOn U' S := by
  obtain ⟨T, hT, hTs⟩ := exists_cauchyTimeFunction
  have hTc := hT.1.continuous
  obtain ⟨t₀, ht₀⟩ := exists_tauFlow_level hT hTs ((0 : ℝ), (0 : ℂ)) 0
  obtain ⟨t₁, ht₁⟩ := exists_tauFlow_level hT hTs ((0 : ℝ), (0 : ℂ)) (-1)
  have h01 : t₁ < t₀ := lt_of_time_lt hTs _ (by rw [ht₀, ht₁]; norm_num)
  set p := tauFlow t₁ ((0 : ℝ), (0 : ℂ)) with hp
  have hpax : p ∈ SFALocal.sing E0 0 := by
    rw [SFALocal.nonvacuous_e0.2.2.1]; exact tauFlow_mem_axis.2 rfl
  let U : Opens E0 := ⟨{x | -1 < T x}, isOpen_lt continuous_const hTc⟩
  have hsub : T ⁻¹' {0} ⊆ U := fun x hx => by
    show -1 < T x
    rw [show T x = 0 from hx]; norm_num
  have hS := isCauchySurface_level hT hTs 0
  have hconv : E0.causality.CausallyConvexIn (U : Set E0) ⊤ := ⟨fun _ _ => trivial, fun a ha b _ z hz =>
    lt_of_lt_of_le (show -1 < T a from ha) (time_le_of_le hTs (Causality.mem_diamond.1 hz).1)⟩
  have hSU' := Causality.IsCauchySurfaceOn.of_causallyConvexIn hS hconv hsub
  have hpU : p ∉ U := fun h => by
    have h' : -1 < T p := h
    linarith
  have hpf : p ∈ frontier (U : Set E0) := by
    rw [U.isOpen.frontier_eq]
    have hc : Continuous fun s : ℝ => tauFlow s ((0 : ℝ), (0 : ℂ)) :=
      tauFlow.continuous continuous_id continuous_const
    refine ⟨mem_closure_of_tendsto ((hc.tendsto t₁).mono_left (nhdsWithin_le_nhds (s := Ioi t₁)))
      (eventually_nhdsWithin_of_forall fun s hs => ?_), hpU⟩
    show -1 < T _
    have h' := time_lt_of_lt hTs ((0 : ℝ), (0 : ℂ)) (show t₁ < s from hs)
    rw [ht₁] at h'
    exact h'
  have hpS : p ∈ E0.causality.Jminus ⊤ (T ⁻¹' {0}) := ⟨_, ht₀, isCausalFlow_tauFlow.le _ h01.le⟩
  refine ⟨U, T ⁻¹' {0}, p, hsub, hS, hSU', hpf, hpS, hpax,
    SFALocal.e0_singularFlatAxioms.Iminus_eq_empty p hpax, fun O hO => ?_⟩
  refine exists_cauchy_slice_past SFALocal.nonvacuous_e0.2.1 E0.globallyHyperbolic hsub hS hSU' hpf hpS ?_ hO
  rintro y ⟨⟨hyp, hyf⟩, -⟩
  by_contra hne
  have h1 : -1 = T y := frontier_lt_subset_eq continuous_const hTc hyf
  have h2 := hTs p y (Precausality.mem_Jplus_singleton.1 hyp) (Ne.symm hne)
  rw [← h1, ht₁] at h2
  exact lt_irrefl _ h2

end E0

end SingularSlice

end Causal
