import Causal.Remarks.SingularRestart
import Causal.Remarks.SingularSlice

/-!
# The restart at a BTZ line and at a massive line, future and past

Instances of `Causal.Remarks.SingularRestart` (T-loc-singular-restart), layer 3. **No label is marked.** `S = T⁻¹(0)` for a
Cauchy time function `T`, and `p` is a singular point on `∂U`, where `U = {T < 1}`, or `U = {T > -1}`. The condition on `p`,
`J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}` or its time dual, is a conjunct of each statement; the other hypotheses of `exists_restart_future`, or
of `exists_restart_past`, are checked in the proofs, where `U`, `S` and `p` are as said here. A morphism on some `U' ∋ p`
extends `ψ`.

* `e0_restart_future`, `e0_restart_past`: in `E₀`, `p` a BTZ point.
* `epi_restart_future`, `epi_restart_past`: in `E_π`, `T = t`, `p = (1, apex)`, or `(-1, apex)`, on the massive line.

`ψ` is `cutId U c`, a map on the whole space equal to the identity on `U` and to a constant `c ≠ p` off `U`. The statement
`¬ ContinuousAt ψ p` is about the value `ψ p = c` only. On `U`, `ψ` is the identity and has the limit `p` at `p`: it says that
`U' = M`, `ψ' = ψ` is no answer, and no more.

## SCOPE (disclosed)

* On `U`, `ψ` is the identity, and `∂U` is a level of `T`: spacelike at each of its points. No instance here has another `ψ`, or
  a `∂U` which is spacelike at some of its points only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

universe u

open Set TopologicalSpace Topology Filter Function SingularRigid

namespace SingularRestart

open SingularRowsCauchyExt SingularRowsSplitting

/-! ### The identity on an open set, a constant off it -/

section CutId

variable {M : Type u} [TopologicalSpace M]

open Classical in
/-- The identity on `U`, a constant off `U`. -/
noncomputable def cutId (U : Opens M) (c : M) (x : M) : M := if x ∈ U then x else c

theorem cutId_eqOn (U : Opens M) (c : M) : EqOn (cutId U c) id U := fun _ hx => if_pos hx

theorem isMor_cutId (s : massPreGeometry.{u}.Str M) (U : Opens M) (c : M) : massPreGeometry.IsMor s s U (cutId U c) :=
  massPreGeometry_laws.2.2.2.2.1 (massPreGeometry_laws.2.2.1 s U) (cutId_eqOn U c).symm

theorem image_cutId {U : Opens M} (c : M) {A : Set M} (hA : A ⊆ U) : cutId U c '' A = A := by
  rw [((cutId_eqOn U c).mono hA).image_eq, image_id]

variable {U : Opens M} {c p : M}

theorem mapClusterPt_cutId (hp : p ∈ frontier (U : Set M)) : MapClusterPt p (𝓝[(U : Set M)] p) (cutId U c) := by
  haveI : (𝓝[(U : Set M)] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hp)
  refine Tendsto.mapClusterPt ?_
  exact (tendsto_id.mono_left (nhdsWithin_le_nhds (s := (U : Set M)))).congr'
    (eventually_nhdsWithin_of_forall fun x hx => (cutId_eqOn U c hx).symm)

theorem not_continuousAt_cutId [T2Space M] (hp : p ∈ frontier (U : Set M)) (hc : c ≠ p) : ¬ ContinuousAt (cutId U c) p := by
  intro h
  haveI : (𝓝[(U : Set M)] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hp)
  have hpU : p ∉ U := by rw [U.isOpen.frontier_eq] at hp; exact hp.2
  have h1 : Tendsto (cutId U c) (𝓝[(U : Set M)] p) (𝓝 p) :=
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := (U : Set M)))).congr'
      (eventually_nhdsWithin_of_forall fun x hx => (cutId_eqOn U c hx).symm)
  have h2 : cutId U c p = c := if_neg hpU
  exact hc (h2 ▸ tendsto_nhds_unique (h.mono_left nhdsWithin_le_nhds) h1)

/-- The Cauchy surfaces of `ψ(U)`, for `ψ = cutId U c`. -/
theorem image_isCauchySurfaceOn (s : massPreGeometry.{u}.Str M) {S : Set M} (hSU : S ⊆ U)
    (h : (massPreGeometry.causality s).IsCauchySurfaceOn U S) :
    (massPreGeometry.causality s).IsCauchySurfaceOn
      ((massPreGeometry_isEMorphismOn (isMor_cutId s U c)).imageOpens U le_rfl) (cutId U c '' S) := by
  have he : (massPreGeometry_isEMorphismOn (isMor_cutId s U c)).imageOpens U le_rfl = U :=
    Opens.ext (image_cutId c subset_rfl)
  rw [he, image_cutId c hSU]
  exact h

end CutId

/-! ### A BTZ line -/

section BTZ

attribute [local instance] E0GX.singularGX

/-- `E₀`, as an object of `massPreGeometry`. -/
noncomputable def e0Str : massPreGeometry.{0}.Str E0 := ⟨E0GX.singularGX, SFAManifolds.nonvacuous_e0_natural.1⟩

/-- Its causality is that of `E₀`. -/
theorem causality_e0Str : massPreGeometry.causality e0Str = E0.causality :=
  ((SingularGeneral.eq_atlasCausality_iff_isoChartsCover
    (SingularGeneral.massCovered_Ici.2 SFAManifolds.nonvacuous_e0_natural.1)).2
      SFALocal.nonvacuous_e0.2.1).symm

/-- **The restart at a BTZ point in the future of a Cauchy surface of `E₀`.** -/
theorem e0_restart_future : ∃ (U : Opens E0) (S : Set E0) (p : E0) (ψ : E0 → E0),
    S ⊆ U ∧ E0.causality.IsCauchySurface S ∧ p ∈ frontier (U : Set E0) ∧ p ∈ SFALocal.sing E0 0 ∧
      E0.causality.Iminus ⊤ {p} = ∅ ∧ p ∈ E0.causality.Jplus ⊤ S ∧
      E0.causality.Jminus ⊤ {p} ∩ frontier (U : Set E0) ∩ E0.causality.Jplus ⊤ S = {p} ∧ massPreGeometry.IsMor e0Str e0Str U ψ ∧
      ¬ ContinuousAt ψ p ∧
      ∃ (U' : Opens E0) (ψ' : E0 → E0), p ∈ U' ∧ U < U' ∧ massPreGeometry.IsMor e0Str e0Str U' ψ' ∧ EqOn ψ' ψ U ∧
        E0.causality.GloballyHyperbolicOn U' ∧ E0.causality.IsCauchySurfaceOn U' S := by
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
  have hsp : E0.causality.Jminus ⊤ {p} ∩ frontier (sublevel hTc 1 : Set E0) ∩ E0.causality.Jplus ⊤ (T ⁻¹' {0}) = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨Precausality.mem_Jminus_singleton.2 (E0.causality.le_refl trivial), hpf⟩, hpS⟩)
    rintro y ⟨⟨hyp, hyf⟩, -⟩
    by_contra hne
    have h1 : T y = 1 := frontier_lt_subset_eq hTc continuous_const hyf
    have h2 := hTs y p (Precausality.mem_Jminus_singleton.1 hyp) hne
    rw [h1, ht₁] at h2
    exact lt_irrefl _ h2
  have hc : (p.1 + 1, p.2) ≠ p := fun h => by
    have := congrArg Prod.fst h
    simp at this
  clear hpU
  have hG := E0.globallyHyperbolic
  generalize sublevel hTc 1 = U at hsub hSU' hpf hsp ⊢
  refine ⟨U, T ⁻¹' {0}, p, cutId _ (p.1 + 1, p.2), hsub, hS, hpf, hpax,
    SFALocal.e0_singularFlatAxioms.Iminus_eq_empty p hpax, hpS, hsp, isMor_cutId _ _ _, not_continuousAt_cutId hpf hc, ?_⟩
  rw [← causality_e0Str] at hS hSU' hsp hG ⊢
  exact exists_restart_future (isMor_cutId _ _ _) ((cutId_eqOn _ _).injOn_iff.2 (injOn_id _)) hG hG hsub hS hSU'
    (by rwa [image_cutId _ hsub]) (image_isCauchySurfaceOn _ hsub hSU') hpf hsp (mapClusterPt_cutId hpf)

/-- **The restart at a BTZ point in the past of a Cauchy surface of `E₀`.** -/
theorem e0_restart_past : ∃ (U : Opens E0) (S : Set E0) (p : E0) (ψ : E0 → E0),
    S ⊆ U ∧ E0.causality.IsCauchySurface S ∧ p ∈ frontier (U : Set E0) ∧ p ∈ SFALocal.sing E0 0 ∧
      E0.causality.Iminus ⊤ {p} = ∅ ∧ p ∈ E0.causality.Jminus ⊤ S ∧
      E0.causality.Jplus ⊤ {p} ∩ frontier (U : Set E0) ∩ E0.causality.Jminus ⊤ S = {p} ∧ massPreGeometry.IsMor e0Str e0Str U ψ ∧
      ¬ ContinuousAt ψ p ∧
      ∃ (U' : Opens E0) (ψ' : E0 → E0), p ∈ U' ∧ U < U' ∧ massPreGeometry.IsMor e0Str e0Str U' ψ' ∧ EqOn ψ' ψ U ∧
        E0.causality.GloballyHyperbolicOn U' ∧ E0.causality.IsCauchySurfaceOn U' S := by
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
  have hsp : E0.causality.Jplus ⊤ {p} ∩ frontier (U : Set E0) ∩ E0.causality.Jminus ⊤ (T ⁻¹' {0}) = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨Precausality.mem_Jplus_singleton.2 (E0.causality.le_refl trivial), hpf⟩, hpS⟩)
    rintro y ⟨⟨hyp, hyf⟩, -⟩
    by_contra hne
    have h1 : -1 = T y := frontier_lt_subset_eq continuous_const hTc hyf
    have h2 := hTs p y (Precausality.mem_Jplus_singleton.1 hyp) (Ne.symm hne)
    rw [← h1, ht₁] at h2
    exact lt_irrefl _ h2
  have hc : (p.1 + 1, p.2) ≠ p := fun h => by
    have := congrArg Prod.fst h
    simp at this
  refine ⟨U, T ⁻¹' {0}, p, cutId _ (p.1 + 1, p.2), hsub, hS, hpf, hpax,
    SFALocal.e0_singularFlatAxioms.Iminus_eq_empty p hpax, hpS, hsp, isMor_cutId _ _ _, not_continuousAt_cutId hpf hc, ?_⟩
  have hG := E0.globallyHyperbolic
  rw [← causality_e0Str] at hS hSU' hsp hG ⊢
  exact exists_restart_past (isMor_cutId _ _ _) ((cutId_eqOn _ _).injOn_iff.2 (injOn_id _)) hG hG hsub hS hSU'
    (by rwa [image_cutId _ hsub]) (image_isCauchySurfaceOn _ hsub hSU') hpf hsp (mapClusterPt_cutId hpf)

end BTZ

/-! ### A massive line -/

section Massive

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- `E_π`, as an object of `massPreGeometry`. -/
noncomputable def epiStr : massPreGeometry.{0}.Str (Massive Real.pi) :=
  ⟨EAlphaGX.singularGX Real.pi, SFAManifolds.nonvacuous_epi_massive.1⟩

/-- Its causality is that of `E_π`. -/
theorem causality_epiStr : massPreGeometry.causality epiStr = massive Real.pi :=
  ((SingularGeneral.eq_atlasCausality_iff_isoChartsCover
    (SingularGeneral.massCovered_Ici.2 SFAManifolds.nonvacuous_epi_massive.1)).2 SFALocal.nonvacuous_epi.2.1).symm

/-- `t` increases strictly along `≤`. -/
theorem massive_fst_lt {x y : Massive Real.pi} (h : (massive Real.pi).le ⊤ x y) (hne : x ≠ y) : x.1 < y.1 := by
  have h1 := staticCausality.le_top_iff.1 h
  refine lt_of_le_of_ne (sub_nonneg.1 (dist_nonneg.trans h1)) fun h2 => hne (Prod.ext h2 ?_)
  rw [h2, sub_self] at h1
  exact dist_le_zero.1 h1

/-- The line `t ↦ (t, apex)`. -/
theorem massive_axis_le {a b : ℝ} (h : a ≤ b) :
    (massive Real.pi).le ⊤ ((a, Cone.apex) : Massive Real.pi) (b, Cone.apex) :=
  staticCausality.le_top_iff.2 (by rw [dist_self]; exact sub_nonneg.2 h)

theorem massive_axis_mem (a : ℝ) : ((a, Cone.apex) : Massive Real.pi) ∈ SFALocal.sing (Massive Real.pi) Real.pi := by
  rw [SFALocal.nonvacuous_epi.2.2.1]; exact rfl

/-- **The restart at a point of a massive line in the future of a Cauchy surface.** -/
theorem epi_restart_future : ∃ (U : Opens (Massive Real.pi)) (S : Set (Massive Real.pi)) (p : Massive Real.pi)
    (ψ : Massive Real.pi → Massive Real.pi),
    S ⊆ U ∧ (massive Real.pi).IsCauchySurface S ∧ p ∈ frontier (U : Set (Massive Real.pi)) ∧
      p ∈ SFALocal.sing (Massive Real.pi) Real.pi ∧ p ∈ (massive Real.pi).Jplus ⊤ S ∧
      (massive Real.pi).Jminus ⊤ {p} ∩ frontier (U : Set (Massive Real.pi)) ∩ (massive Real.pi).Jplus ⊤ S = {p} ∧
      massPreGeometry.IsMor epiStr epiStr U ψ ∧ ¬ ContinuousAt ψ p ∧
      ∃ (U' : Opens (Massive Real.pi)) (ψ' : Massive Real.pi → Massive Real.pi), p ∈ U' ∧ U < U' ∧
        massPreGeometry.IsMor epiStr epiStr U' ψ' ∧ EqOn ψ' ψ U ∧
        (massive Real.pi).GloballyHyperbolicOn U' ∧ (massive Real.pi).IsCauchySurfaceOn U' S := by
  let U : Opens (Massive Real.pi) := ⟨{x | x.1 < 1}, isOpen_lt continuous_fst continuous_const⟩
  let S : Set (Massive Real.pi) := {x | x.1 = 0}
  let p : Massive Real.pi := (1, Cone.apex)
  have hsub : S ⊆ U := fun x hx => by
    show x.1 < 1
    rw [show x.1 = 0 from hx]; exact one_pos
  have hS : (massive Real.pi).IsCauchySurface S := massive_isCauchySurface_zero
  have hle : ∀ x y : Massive Real.pi, (massive Real.pi).le ⊤ x y → x.1 ≤ y.1 := fun x y h =>
    sub_nonneg.1 (dist_nonneg.trans (staticCausality.le_top_iff.1 h))
  have hconv : (massive Real.pi).CausallyConvexIn (U : Set (Massive Real.pi)) ⊤ := ⟨fun _ _ => trivial,
    fun a _ b hb z hz => lt_of_le_of_lt (hle _ _ (Causality.mem_diamond.1 hz).2) (show b.1 < 1 from hb)⟩
  have hSU' := Causality.IsCauchySurfaceOn.of_causallyConvexIn hS hconv hsub
  have hpf : p ∈ frontier (U : Set (Massive Real.pi)) := by
    rw [U.isOpen.frontier_eq]
    have hc : Continuous fun s : ℝ => ((s, Cone.apex) : Massive Real.pi) := continuous_id.prodMk continuous_const
    exact ⟨mem_closure_of_tendsto ((hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      (eventually_nhdsWithin_of_forall fun s hs => hs), fun h => lt_irrefl (1 : ℝ) h⟩
  have hpS : p ∈ (massive Real.pi).Jplus ⊤ S := ⟨(0, Cone.apex), rfl, massive_axis_le zero_le_one⟩
  have hsp : (massive Real.pi).Jminus ⊤ {p} ∩ frontier (U : Set (Massive Real.pi)) ∩ (massive Real.pi).Jplus ⊤ S = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨Precausality.mem_Jminus_singleton.2 ((massive Real.pi).le_refl trivial), hpf⟩, hpS⟩)
    rintro y ⟨⟨hyp, hyf⟩, -⟩
    by_contra hne
    have h1 : y.1 = 1 := frontier_lt_subset_eq continuous_fst continuous_const hyf
    have h2 : y.1 < 1 := massive_fst_lt (Precausality.mem_Jminus_singleton.1 hyp) hne
    exact h2.ne h1
  have hc : ((5, Cone.apex) : Massive Real.pi) ≠ p := fun h => by
    have : (5 : ℝ) = 1 := congrArg Prod.fst h
    norm_num at this
  refine ⟨U, S, p, cutId U (5, Cone.apex), hsub, hS, hpf, massive_axis_mem 1, hpS, hsp, isMor_cutId _ _ _,
    not_continuousAt_cutId hpf hc, ?_⟩
  have hG : (massive Real.pi).GloballyHyperbolic := massive_globallyHyperbolic
  rw [← causality_epiStr] at hS hSU' hsp hG ⊢
  exact exists_restart_future (isMor_cutId _ _ _) ((cutId_eqOn _ _).injOn_iff.2 (injOn_id _)) hG hG hsub hS hSU'
    (by rwa [image_cutId _ hsub]) (image_isCauchySurfaceOn _ hsub hSU') hpf hsp (mapClusterPt_cutId hpf)

/-- **The restart at a point of a massive line in the past of a Cauchy surface.** -/
theorem epi_restart_past : ∃ (U : Opens (Massive Real.pi)) (S : Set (Massive Real.pi)) (p : Massive Real.pi)
    (ψ : Massive Real.pi → Massive Real.pi),
    S ⊆ U ∧ (massive Real.pi).IsCauchySurface S ∧ p ∈ frontier (U : Set (Massive Real.pi)) ∧
      p ∈ SFALocal.sing (Massive Real.pi) Real.pi ∧ p ∈ (massive Real.pi).Jminus ⊤ S ∧
      (massive Real.pi).Jplus ⊤ {p} ∩ frontier (U : Set (Massive Real.pi)) ∩ (massive Real.pi).Jminus ⊤ S = {p} ∧
      massPreGeometry.IsMor epiStr epiStr U ψ ∧ ¬ ContinuousAt ψ p ∧
      ∃ (U' : Opens (Massive Real.pi)) (ψ' : Massive Real.pi → Massive Real.pi), p ∈ U' ∧ U < U' ∧
        massPreGeometry.IsMor epiStr epiStr U' ψ' ∧ EqOn ψ' ψ U ∧
        (massive Real.pi).GloballyHyperbolicOn U' ∧ (massive Real.pi).IsCauchySurfaceOn U' S := by
  let U : Opens (Massive Real.pi) := ⟨{x | -1 < x.1}, isOpen_lt continuous_const continuous_fst⟩
  let S : Set (Massive Real.pi) := {x | x.1 = 0}
  let p : Massive Real.pi := (-1, Cone.apex)
  have hsub : S ⊆ U := fun x hx => by
    show -1 < x.1
    rw [show x.1 = 0 from hx]; norm_num
  have hS : (massive Real.pi).IsCauchySurface S := massive_isCauchySurface_zero
  have hle : ∀ x y : Massive Real.pi, (massive Real.pi).le ⊤ x y → x.1 ≤ y.1 := fun x y h =>
    sub_nonneg.1 (dist_nonneg.trans (staticCausality.le_top_iff.1 h))
  have hconv : (massive Real.pi).CausallyConvexIn (U : Set (Massive Real.pi)) ⊤ := ⟨fun _ _ => trivial,
    fun a ha b _ z hz => lt_of_lt_of_le (show -1 < a.1 from ha) (hle _ _ (Causality.mem_diamond.1 hz).1)⟩
  have hSU' := Causality.IsCauchySurfaceOn.of_causallyConvexIn hS hconv hsub
  have hpf : p ∈ frontier (U : Set (Massive Real.pi)) := by
    rw [U.isOpen.frontier_eq]
    have hc : Continuous fun s : ℝ => ((s, Cone.apex) : Massive Real.pi) := continuous_id.prodMk continuous_const
    exact ⟨mem_closure_of_tendsto ((hc.tendsto (-1)).mono_left (nhdsWithin_le_nhds (s := Ioi (-1))))
      (eventually_nhdsWithin_of_forall fun s hs => hs), fun h => lt_irrefl (-1 : ℝ) h⟩
  have hpS : p ∈ (massive Real.pi).Jminus ⊤ S := ⟨(0, Cone.apex), rfl, massive_axis_le (by norm_num)⟩
  have hsp : (massive Real.pi).Jplus ⊤ {p} ∩ frontier (U : Set (Massive Real.pi)) ∩ (massive Real.pi).Jminus ⊤ S = {p} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨⟨Precausality.mem_Jplus_singleton.2 ((massive Real.pi).le_refl trivial), hpf⟩, hpS⟩)
    rintro y ⟨⟨hyp, hyf⟩, -⟩
    by_contra hne
    have h1 : -1 = y.1 := frontier_lt_subset_eq continuous_const continuous_fst hyf
    have h2 : -1 < y.1 := massive_fst_lt (Precausality.mem_Jplus_singleton.1 hyp) (Ne.symm hne)
    exact h2.ne h1
  have hc : ((5, Cone.apex) : Massive Real.pi) ≠ p := fun h => by
    have : (5 : ℝ) = -1 := congrArg Prod.fst h
    norm_num at this
  refine ⟨U, S, p, cutId U (5, Cone.apex), hsub, hS, hpf, massive_axis_mem (-1), hpS, hsp, isMor_cutId _ _ _,
    not_continuousAt_cutId hpf hc, ?_⟩
  have hG : (massive Real.pi).GloballyHyperbolic := massive_globallyHyperbolic
  rw [← causality_epiStr] at hS hSU' hsp hG ⊢
  exact exists_restart_past (isMor_cutId _ _ _) ((cutId_eqOn _ _).injOn_iff.2 (injOn_id _)) hG hG hsub hS hSU'
    (by rwa [image_cutId _ hsub]) (image_isCauchySurfaceOn _ hsub hSU') hpf hsp (mapClusterPt_cutId hpf)

end Massive

end SingularRestart

end Causal
