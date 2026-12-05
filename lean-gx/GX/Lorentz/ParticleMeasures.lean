import GX.Lorentz.ParticleCausalLocal
import GX.Lorentz.StaticParticleDomain
import Causal.MeasureTransfer
import Causal.Model.MeasuresEAlpha
import Causal.Model.StaticCauchy

/-!
# BBS § 6.4, research: measures admissible in the past and in the future on every T2, second countable, strongly causal particle structure at κ = −1 (the engine-free input of `bbsprop:ghtime` through Geroch's (i)⇒(ii))

Target `T-bbs-s6-particle-measures` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N43 § 2, with N42; DEC-213, DEC-214, DEC-286, DEC-287). No ledger label
of its own: **nothing is marked**. Imports the strict `GX.Lorentz.ParticleCausalLocal` and
`GX.Lorentz.StaticParticleDomain`, and lean-causal's `Causal.MeasureTransfer`,
`Causal.Model.MeasuresEAlpha`, `Causal.Model.StaticCauchy` directly (DEC-33: a `Lorentz` module).

> So every T2, second countable, strongly causal particle structure at κ = −1 carries measures
> admissible in the past and in the future. (N43 § 2, **[r]**)

The hypothesis « strongly causal » is ETT's own in `prop:mesure_admissible`, quoted in the header of
lean-causal's `Causal.Model.MeasuresEAlpha`: « Let $M$ be a strongly causal
$\mass{\geq 0}$-manifold. Then $M$ carries a measure $\mu_-$ admissible in the past and a measure
$\mu_+$ admissible in the future. » (`ETT.tex:1726–1727`).

## Main declarations

* § 1 **The static model `ℝ × X`**, `X` a separable metric geodesic space whose σ-compactness the
  lean-causal restriction lemmas ask: `GX.denseDiracMeasure` (`∑ₙ δ_{xₙ}`, `(xₙ)` dense; s-finite,
  positive on non-empty open sets, `GX.denseDiracMeasure_isOpenPosMeasure`);
  `GX.staticCausality_measuresNear` — every neighbourhood of every point of `ℝ × X` contains an
  open neighbourhood, causally convex in `ℝ × X`, carrying **one** measure admissible in the past
  and in the future on it (`(dt ⊗ ν).toFinite` restricted).
* § 2 **The two models are separable**: `GX.SphHemiCone.sigmaCompactSpace` (the closed balls
  about the apex of radius `< π/2` exhaust `H_α`), `GX.SphHemiCone.separableSpace`,
  `GX.AdSHemi.separableSpace` (the continuous surjection `of` from `ℝ^d`).
* § 3 **One separable static chart at every point**:
  `GX.SingularChartStructure.exists_separableStaticChartIso` — `exists_staticChartIso` with the
  model `X` moreover separable (the same proof, the two models of § 2).
* § 4 **The measures** (κ = −1, `A.IsParticleStructure`, `C` any Causality of record, strongly
  causal):
  `GX.SingularChartStructure.IsParticleStructure.modelMeasuresLocal` (lean-causal's
  `ModelMeasuresLocal`: admissible measures on a causally convex open set inside every
  neighbourhood of every point; `R1Space` only), `…exists_admissiblePast_of_lindelof`,
  `…exists_admissibleFuture_of_lindelof` (T2, Lindelöf, first countable), and the statement of the
  target, `…exists_admissiblePast`, `…exists_admissibleFuture`, `…exists_admissible_past_future`
  (T2, second countable).
* § 5 **Instance**: `GX.exists_particleMeasures_instance` — the static diamond domain `M_c` about
  the vertex of `e(𝔢(L))`, cone angle `π` (`exists_staticParticleDomain_instance`): T2, second
  countable, singular set non-empty, its Causality of record `adsParticleCausality` strongly causal
  (globally hyperbolic and Tarentin), with its Borel σ-algebra a measure admissible in the past and
  one admissible in the future.

## Hypothesis checklist

| the target (roadmap, N43 § 2) | here |
|---|---|
| `A.IsParticleStructure` at κ = −1, `C` of record (`C.toPrecausality = A.precausality`) | ✓ verbatim |
| `M` T2, second countable | ✓ carried (`exists_admissiblePast`); generalised: T2, Lindelöf, first countable (`…_of_lindelof`); the local form needs only `R1Space` |
| `C` strongly causal (DEC-7's `StronglyCausal`) | ✓ carried |
| `M`'s Borel σ-algebra | ✓ `[MeasurableSpace M] [BorelSpace M]` |
| (a) `ν` a weighted Dirac sum on a dense sequence, `μ = (dt ⊗ ν).toFinite` on a small causally convex open set | ✓ `denseDiracMeasure` (weights 1: s-finite suffices), `staticCausality_measuresNear`; the open set is lean-causal's `staticCausality.stronglyCausalOpen` rather than a static diamond |
| (a) `X` σ-compact | ✓ proved for both models (§ 2) |
| (b) transfer by `ChartIso.exists_admissiblePastOn` / `…FutureOn` | ✓ |
| (c) gluing by `exists_admissiblePast_of_local` / `…Future…`, `hK` by `K_monotone` with `S = ∅` | ✓ |
| instance: the static diamond `M_c` | ✓ `exists_particleMeasures_instance` |

## SCOPE (disclosed)

* **(a) Two measures, not one.** In the model one measure does both (`staticCausality_measuresNear`).
  The gluing lemmas of lean-causal return each measure existentially, so the global statement gives
  `μ₋` and `μ₊` separately, as `prop:mesure_admissible` prints it. Whether one measure is admissible
  both ways (N43 § 2: « left to the closer and is not asked ») is not attempted.
* **(b) Not here**: Geroch's (i)⇒(ii) at a particle structure (T-bbs-s6-ghtime-geroch), and lean-causal
  global hyperbolicity from the record's (T-bbs-s6-cbg-causal-inputs).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin.
-/

noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace

namespace GX

/-! ## 1. The static model -/

section Static

variable (X : Type*) [MetricSpace X]

/-- **A Dirac sum on a dense sequence**: `∑ₙ δ_{xₙ}`, `(xₙ)` the dense sequence of a separable
non-empty space; s-finite and positive on non-empty open sets. -/
def denseDiracMeasure [MeasurableSpace X] [SeparableSpace X] [Nonempty X] : Measure X :=
  Measure.sum fun n => Measure.dirac (denseSeq X n)

/-- `denseDiracMeasure` is s-finite (a countable sum of finite measures). -/
instance denseDiracMeasure_sFinite [MeasurableSpace X] [SeparableSpace X] [Nonempty X] :
    SFinite (denseDiracMeasure X) := by
  unfold denseDiracMeasure; infer_instance

/-- `denseDiracMeasure` is positive on non-empty open sets. -/
instance denseDiracMeasure_isOpenPosMeasure [MeasurableSpace X] [OpensMeasurableSpace X]
    [SeparableSpace X] [Nonempty X] : (denseDiracMeasure X).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    obtain ⟨n, hn⟩ := (denseRange_denseSeq X).exists_mem_open hU hne
    refine (zero_lt_one.trans_le ?_).ne'
    rw [denseDiracMeasure, Measure.sum_apply _ hU.measurableSet]
    exact (Measure.dirac_apply_of_mem hn).symm.le.trans (ENNReal.le_tsum n)⟩

variable {X} [Causal.GeodesicSpace X]

/-- **Admissible measures in every neighbourhood of a static `ℝ × X`** (N43 § 2 (a)), `X` a
separable, σ-compact metric geodesic space with its Borel σ-algebra: every neighbourhood of every
point contains an open neighbourhood, causally convex in `ℝ × X`, carrying one measure admissible
in the past and in the future on it, `(dt ⊗ ν).toFinite` restricted, `ν = denseDiracMeasure X`. -/
theorem staticCausality_measuresNear [SeparableSpace X] [SigmaCompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (p : ℝ × X) {N : Set (ℝ × X)} (hN : N ∈ 𝓝 p) :
    ∃ U : Opens (ℝ × X), p ∈ U ∧ (U : Set (ℝ × X)) ⊆ N ∧
      (Causal.staticCausality X).CausallyConvexIn (U : Set (ℝ × X)) ⊤ ∧
      ∃ μ : Measure (ℝ × X), (Causal.staticCausality X).AdmissiblePastOn U μ ∧
        (Causal.staticCausality X).AdmissibleFutureOn U μ := by
  haveI : Nonempty X := ⟨p.2⟩
  obtain ⟨U, hpU, hUN, hU⟩ := Causal.staticCausality.stronglyCausalOpen p N hN
  set ν := denseDiracMeasure X
  set μ := ((volume : Measure ℝ).prod ν).toFinite
  have hO : ∀ O : Set (ℝ × X), IsOpen O → O.Nonempty → 0 < μ O := fun O hO hne =>
    pos_iff_ne_zero.2 fun h0 =>
      (hO.measure_pos ((volume : Measure ℝ).prod ν) hne).ne' (absolutelyContinuous_toFinite _ h0)
  exact ⟨U, hpU, hUN, hU, μ.restrict U,
    Causal.MeasuresEAlpha.static_admissiblePastOn_restrict_of ν
      (toFinite_absolutelyContinuous _) hO hU,
    Causal.MeasuresEAlpha.static_admissibleFutureOn_restrict_of ν
      (toFinite_absolutelyContinuous _) hO hU⟩

end Static

/-! ## 2. The two models are separable -/

/-- **`H_α` is σ-compact**: the closed balls about the apex of radius `π/2 − 1/(n+2)` are compact
(`isCompact_closedBall_apex`) and exhaust `H_α` (`rad_lt`). -/
theorem SphHemiCone.sigmaCompactSpace (α : ℝ) [Fact (0 < α)] : SigmaCompactSpace (SphHemiCone α) :=
  ⟨⟨fun n => Metric.closedBall SphHemiCone.apex (Real.pi / 2 - 1 / ((n : ℝ) + 2)),
    fun n => SphHemiCone.isCompact_closedBall_apex (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith),
    by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      have hx := SphHemiCone.rad_lt x
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      refine ⟨n, ?_⟩
      rw [Metric.mem_closedBall, dist_comm]
      have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      show SphHemiCone.rad x ≤ _
      linarith⟩⟩

/-- **`H_α` is separable** (σ-compact metric). -/
theorem SphHemiCone.separableSpace (α : ℝ) [Fact (0 < α)] : SeparableSpace (SphHemiCone α) := by
  haveI := SphHemiCone.sigmaCompactSpace α
  infer_instance

/-- **The hemisphere `AdSHemi d` is separable**: the image of `ℝ^d` under the continuous surjection
`of`. -/
theorem AdSHemi.separableSpace (d : ℕ) : SeparableSpace (AdSHemi d) :=
  (Function.Surjective.denseRange (f := AdSHemi.of (d := d)) fun y => ⟨y.coord, rfl⟩).separableSpace
    AdSHemi.continuous_of

/-! ## 3. One separable static chart at every point -/

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **A separable static chart at every point of a particle structure** (κ = −1):
`exists_staticChartIso` with the model `X` moreover separable (`SphHemiCone α` or `AdSHemi 2`). -/
theorem exists_separableStaticChartIso (hA : A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (_ : SeparableSpace X) (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨L, _, C₀, Δ, ⟨φ, hyφ, hφO, hφ⟩, hp⟩ := hA x hx
    have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
    haveI : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
    obtain ⟨e, hOe, he⟩ := vertexStaticChartIso L C₀ Δ hp'
    have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
      ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
        SingularChartStructure.isIso_refl _, hp'⟩
    refine ⟨SphHemiCone C₀.coneAngle, inferInstance, inferInstance,
      SphHemiCone.locallyCompactSpace, SphHemiCone.separableSpace _, φ.trans e, ⟨hyφ, hOe hφO⟩,
      fun C hC => ?_⟩
    exact E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (he _ rfl)
  · obtain ⟨ψ, hxψ, -, hψ⟩ := exists_isIso_adsCover hx
    exact ⟨AdSHemi 2, inferInstance, inferInstance, inferInstance, AdSHemi.separableSpace 2,
      ψ.trans adsStaticHomeo.toOpenPartialHomeomorph, by simp [hxψ], fun C hC =>
        ChartIso.trans_isCausalIso (hψ.chartIso hC rfl) isCausalIso_adsStaticHomeo⟩

/-! ## 4. The measures -/

variable {C : Causal.Causality M} [MeasurableSpace M] [BorelSpace M]

/-- **Admissible measures in every neighbourhood of a strongly causal particle structure**
(κ = −1, every Causality of record; N43 § 2 (a)–(b)): lean-causal's `ModelMeasuresLocal`, through
the separable static chart of every point (`exists_separableStaticChartIso`) and
`ChartIso.exists_admissiblePastOn` / `…FutureOn`. Only `R1Space` is asked of `M`. -/
theorem IsParticleStructure.modelMeasuresLocal [R1Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hSC : C.StronglyCausal) :
    Causal.MeasuresManifolds.ModelMeasuresLocal C := by
  refine ⟨fun p N hN => ?_, fun p N hN => ?_⟩
  · obtain ⟨X, _, _, _, _, e, hx, he⟩ := exists_separableStaticChartIso hA p
    letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    obtain ⟨U, h1, h2, -, h3, -, h4⟩ :=
      Causal.MeasuresManifolds.ChartIso.exists_admissiblePastOn (he C hC)
        (causallyArcConnected hC) hSC hx (fun N' hN' => by
          obtain ⟨U', a, b, c, μ, hμ, -⟩ := staticCausality_measuresNear (e p) hN'
          exact ⟨U', a, b, c, μ, hμ⟩) hN
    exact ⟨U, h1, h2, h3, h4⟩
  · obtain ⟨X, _, _, _, _, e, hx, he⟩ := exists_separableStaticChartIso hA p
    letI : MeasurableSpace X := borel X
    haveI : BorelSpace X := ⟨rfl⟩
    obtain ⟨U, h1, h2, -, h3, -, h4⟩ :=
      Causal.MeasuresManifolds.ChartIso.exists_admissibleFutureOn (he C hC)
        (causallyArcConnected hC) hSC hx (fun N' hN' => by
          obtain ⟨U', a, b, c, μ, -, hμ⟩ := staticCausality_measuresNear (e p) hN'
          exact ⟨U', a, b, c, μ, hμ⟩) hN
    exact ⟨U, h1, h2, h3, h4⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The `K^∓` monotonicity of a strongly causal particle structure**: `K_monotone` with
`S = ∅` (its BTZ clauses vacuous); `IsCausal` from `StronglyCausal.isCausal`, push-up from
`pushUp_particle`, `Z^±` at every point from `mem_Zminus_inter_Zplus`. -/
theorem IsParticleStructure.K_monotone_of_stronglyCausal [T1Space M] [FirstCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hSC : C.StronglyCausal) {p q : M} (hqp : C.le ⊤ q p) :
    C.Kminus ⊤ {q} ⊆ C.Kminus ⊤ {p} ∧ C.Kplus ⊤ {p} ⊆ C.Kplus ⊤ {q} :=
  Causal.Causality.K_monotone hSC.isCausal (pushUp_particle hA hC) (S := ∅)
    (fun x => (hA.mem_Zminus_inter_Zplus hC x).2) (fun x _ => (hA.mem_Zminus_inter_Zplus hC x).1)
    (by simp) (by simp) (by simp) hqp

/-- **A measure admissible in the past** on a T2, Lindelöf, first countable, strongly causal
particle structure (κ = −1, every Causality of record): N43 § 2 (c),
`exists_admissiblePast_of_local` over `modelMeasuresLocal`. -/
theorem IsParticleStructure.exists_admissiblePast_of_lindelof [T2Space M] [LindelofSpace M]
    [FirstCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hSC : C.StronglyCausal) :
    ∃ μ : Measure M, C.AdmissiblePast μ := by
  have hloc := (hA.modelMeasuresLocal hC hSC).past
  refine Causal.Causality.exists_admissiblePast_of_local (causallyArcConnected hC)
    (fun p => ?_) (fun p q hqp => (hA.K_monotone_of_stronglyCausal hC hSC hqp).1)
  obtain ⟨U, h1, -, h2, h3⟩ := hloc p univ univ_mem
  exact ⟨U, h1, h2, h3⟩

/-- **A measure admissible in the future** (as `exists_admissiblePast_of_lindelof`). -/
theorem IsParticleStructure.exists_admissibleFuture_of_lindelof [T2Space M] [LindelofSpace M]
    [FirstCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hSC : C.StronglyCausal) :
    ∃ μ : Measure M, C.AdmissibleFuture μ := by
  have hloc := (hA.modelMeasuresLocal hC hSC).future
  refine Causal.Causality.exists_admissibleFuture_of_local (causallyArcConnected hC)
    (fun p => ?_) (fun p q hpq => (hA.K_monotone_of_stronglyCausal hC hSC hpq).2)
  obtain ⟨U, h1, -, h2, h3⟩ := hloc p univ univ_mem
  exact ⟨U, h1, h2, h3⟩

/-- **The target's statement, past** (N43 § 2): every T2, second countable, strongly causal particle
structure at κ = −1, with its Borel σ-algebra, carries a measure admissible in the past for every
Causality of record. -/
theorem IsParticleStructure.exists_admissiblePast [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hSC : C.StronglyCausal) : ∃ μ : Measure M, C.AdmissiblePast μ :=
  hA.exists_admissiblePast_of_lindelof hC hSC

/-- **The target's statement, future** (N43 § 2). -/
theorem IsParticleStructure.exists_admissibleFuture [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hSC : C.StronglyCausal) : ∃ μ : Measure M, C.AdmissibleFuture μ :=
  hA.exists_admissibleFuture_of_lindelof hC hSC

/-- **The target's statement** (N43 § 2), in the shape of `prop:mesure_admissible`: a measure `μ₋`
admissible in the past and a measure `μ₊` admissible in the future. -/
theorem IsParticleStructure.exists_admissible_past_future [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hSC : C.StronglyCausal) :
    (∃ μm : Measure M, C.AdmissiblePast μm) ∧ ∃ μp : Measure M, C.AdmissibleFuture μp :=
  ⟨hA.exists_admissiblePast hC hSC, hA.exists_admissibleFuture hC hSC⟩

end SingularChartStructure

/-! ## 5. Instance -/

open SingularChartStructure in
/-- **Instance**: the static diamond domain `M_c` about the vertex of `e(𝔢(L))`, `L` the elliptic
circle of cone angle `π` (`exists_staticParticleDomain_instance`): an open `M` of `Susp (BiSusp L)`,
T2 and second countable, on which the restricted structure is a particle structure with a non-empty
singular set, whose Causality of record `adsParticleCausality` is strongly causal (globally
hyperbolic and Tarentin) and, with `M`'s Borel σ-algebra, carries a measure admissible in the past
and one admissible in the future. -/
theorem exists_particleMeasures_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧
      ∃ (M : Opens (Susp (BiSusp L)))
        (hB : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsParticleStructure),
        T2Space M ∧ SecondCountableTopology M ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing.Nonempty ∧
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
          hB).StronglyCausal ∧
        letI : MeasurableSpace M := borel M
        (∃ μm : Measure M,
          (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
            hB).AdmissiblePast μm) ∧
        ∃ μp : Measure M,
          (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
            hB).AdmissibleFuture μp := by
  obtain ⟨L, _, C, Δ, hθ, M, -, hB, hT2, hsc, -, hne, hG, -, -, -⟩ :=
    exists_staticParticleDomain_instance
  have hrec :=
    ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality_toPrecausality hB
  have hSC := hG.stronglyCausal (tarentin_particle hB hrec)
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  exact ⟨L, inferInstance, C, Δ, hθ, M, hB, hT2, hsc, hne, hSC,
    hB.exists_admissible_past_future hrec hSC⟩

end GX
