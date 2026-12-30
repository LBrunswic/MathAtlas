import Causal.Remarks.SingularCauchyCausal.ClosedLine
import Causal.Remarks.SingularCauchyCausal.ClosedLineModel

/-!
# A singular flat spacetime with a Cauchy surface is causal

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`; layer 3, model `E_{≥0}`).
**No label is marked.** It serves `theo:geroch_sing`, (iii) ⇒ (i) — `ETT.tex:1771–1779` — whose (i), global
hyperbolicity, contains causality (`def:globally_hyperbolic`, `ETT.tex:995–997`):

> $M$ is globally hyperbolic if $M$ is causal and if $J_M(p,q)$ is compact for all $p,q\in M$.

## The argument

Suppose `p ≤ q ≤ p`, `p ≠ q`. By `Causality.IsCauchySurfaceOn.exists_forced_point` there are a point `s` of
the Cauchy surface `S` and a point `q' ≠ s` with `s ≤ q' ≤ s`, such that every inextensible causal curve
which meets the class `[s] = {x | s ≤ x ≤ s}` passes through `s`.

* If `s ≪ s`, a chronal detour at `s` gives a curve that avoids `s`. There is one at every point,
  singular ones included, by the time charts (`Causality.IsTimeChart.hasChronalDetourAt`).
* If not `s ≪ s` and `q'` is not a BTZ point, `I^±(q')` are not empty, and a chronal curve through `q'`
  avoids `s`.
* If `q'` is a BTZ point, so is `s`, and `[s]` is a closed BTZ line. Each causal curve which meets it
  came along it, so **avoidance fails** (by hand). What is contradicted there is the Cauchy property itself:
  near the line there are inextensible causal curves which follow it for ever at a constant radius
  `r > 0`, in `J⁺(s)`; `S` meets `J⁺(s)` only at `s`, which is not on them
  (`eq_of_le_of_le_of_mem_sing_zero`).

A class which contains a BTZ point contains only BTZ points, since the past of a BTZ point does: no loop
meets a BTZ point without being on a closed BTZ line.

## What is proved (no `sorry` in this file)

* **`isCausal_of_isCauchySurface`**: a Hausdorff, second countable `E_{≥0}`-manifold with a Cauchy
  surface is causal. `flow_apply_ne_of_isCauchySurface`: so a causal flow has no closed orbit, singular lines
  included.
* Hence, with no causality asked: **`exists_splitting_of_isCauchySurface`** (`M ≃ₜ S × ℝ` by a causal
  flow), **`isClosed_and_exists_chart`** (`S` is a closed, locally flat surface),
  `nonempty_homeomorph` (two Cauchy surfaces are homeomorphic).
* **`closedModel_not_isCausal_and_no_cauchySurface`**: `E_α` modulo a translation along its line, `α ≥ 0`,
  `α ≠ 2π`, is not causal, and has no Cauchy surface. It refutes `rem:singular_flat_spacetime_therefore` as
  printed (« satisfies all the hypotheses of Geroch's Theorem »), and not `theo:geroch_sing`: (i) contains
  causality, (ii) with a strictly increasing time function (DEC-15) implies it, and (iii) fails.
* `e0_instance`, `epi_instance`: `E₀` with `{τ = a}`, `E_π` with `{t = a}`: every hypothesis, a singular line,
  and the conclusion out of the theorem.

## Hypothesis checklist

| paper | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25`; ⚠ weakened: connected not used |
| Hausdorff, second countable | ✓ carried |
| strongly causal (DEC-18) | ⚠ weakened: not asked |
| `Σ` a Cauchy surface | ✓ carried: ETT's, a subset (`def:cauchy_surface`, DEC-14), « exactly once » counted on the image |

## SCOPE (disclosed)

* Causality only. That the diamonds are compact, so (iii) ⇒ (i) in full, is not here; nor is strong
  causality. Both follow from causality and a Cauchy surface by `Causal.CauchyClosedOrder`
  (`Causal.SingularBTZMaximalPaper.gh_iff`).
* No Geroch engine: no import of `Causal.GerochClosedOnly` nor of `CausalScaffold.Geroch*`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace SingularCauchyCausal

open SingularSmooth MassAModelsInstance

/-- The plane `ℝ²`. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- **A chronal detour at every point of an `E_{≥0}`-manifold**, singular points included. -/
theorem hasChronalDetourAt
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (s : M) :
    C.HasChronalDetourAt ⊤ s := by
  haveI := SFABTZ.t1Space_of_isoChartsCover hC
  haveI : ∀ y : E², (𝓝[≠] y).NeBot := fun y => Module.punctured_nhds_neBot ℝ E² y
  obtain ⟨e, hse, he⟩ := SingularCauchySurfaces.exists_isTimeChart hC s
  exact he.hasChronalDetourAt (SFALocal.causallyArcConnected C.absolutelyMinimal hC) hse

variable [T2Space M] [SecondCountableTopology M] {S S' : Set M}

/-- **A singular flat spacetime with a Cauchy surface is causal**: a Hausdorff, second countable
`E_{≥0}`-manifold in which some set meets every inextensible causal curve exactly once. No causality
condition is assumed. -/
theorem isCausal_of_isCauchySurface
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hS : C.IsCauchySurface S) : C.IsCausal := by
  have harc := SFALocal.causallyArcConnected C.absolutelyMinimal hC
  have hP := Causality.pushUpOn_top.2 (SFALocal.pushUp C.absolutelyMinimal hC)
  intro x y hxy hyx
  by_contra hne
  obtain ⟨s, hsS, -, ⟨q, hqs, h1, h2⟩, hforced⟩ := hS.exists_forced_point harc hxy hyx hne
  -- a curve through `q` which avoids `s` is impossible
  have key : ¬ ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c ∧ (∃ t ∈ I, c t = q) ∧
      ∀ t ∈ I, c t ≠ s := by
    rintro ⟨I, c, hc, ⟨t, ht, htq⟩, havoid⟩
    obtain ⟨t', ht', hts⟩ := hforced I c hc ⟨t, ht, by rw [htq]; exact ⟨h1, h2⟩⟩
    exact havoid t' ht' hts
  by_cases hs : C.lt ⊤ s s
  · exact key (Causality.exists_inextensible_avoiding_of_lt_self harc hP hqs h1 h2 hs
      (hasChronalDetourAt hC s))
  by_cases hq : q ∈ SFALocal.sing M 0
  · exact hqs (eq_of_le_of_le_of_mem_sing_zero hC hS hsS
      (SFABTZ.mem_sing_zero_of_le C.absolutelyMinimal hC hq h1) h1 h2)
  · exact key (Causality.exists_inextensible_avoiding_of_not_lt_self harc hP hqs h1 h2
      (Causality.Iplus_nonempty_of_mem_Zplus (SFALocal.mem_Zplus hC q))
      (Causality.Iminus_nonempty_of_mem_Zminus (SFALocal.mem_Zminus_of_notMem hC hq)) hs)

/-- **No closed singular line** in presence of a Cauchy surface: a causal flow has no periodic
orbit. -/
theorem flow_apply_ne_of_isCauchySurface
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hS : C.IsCauchySurface S) {φ : Flow ℝ M} (hφ : C.IsCausalFlow φ) (x : M) {t : ℝ} (ht : t ≠ 0) :
    φ t x ≠ x :=
  fun h => ht (hφ.eq_zero_of_apply_eq (isCausal_of_isCauchySurface hC hS) h)

/-- **The « Moreover » of `theo:geroch_sing` with no causality assumed**: `M ≃ₜ S × ℝ`, by a causal
flow. -/
theorem exists_splitting_of_isCauchySurface
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hS : C.IsCauchySurface S) : ∃ φ : Flow ℝ M, C.IsCausalFlow φ ∧ ∃ ψ : S × ℝ ≃ₜ M,
      (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) ∧ C.IsCauchySplitting S ψ := by
  obtain ⟨φ, hφ, ψ, h1, h2, -⟩ := exists_splitting hC (isCausal_of_isCauchySurface hC hS) hS
  exact ⟨φ, hφ, ψ, h1, h2⟩

/-- **Every Cauchy surface is a closed, locally flat topological surface**, with no causality
assumed. -/
theorem isClosed_and_exists_chart
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hS : C.IsCauchySurface S) : IsClosed S ∧
      ∀ p : M, ∃ E : OpenPartialHomeomorph M (ℝ × E²), p ∈ E.source ∧
        ∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0 :=
  SingularCauchySurfaces.isClosed_and_exists_chart_isCauchySurface hC
    (isCausal_of_isCauchySurface hC hS) hS

/-- Two Cauchy surfaces are homeomorphic, with no causality assumed. -/
theorem nonempty_homeomorph
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hS : C.IsCauchySurface S) (hS' : C.IsCauchySurface S') : Nonempty (S ≃ₜ S') :=
  SingularCauchySurfaces.nonempty_homeomorph_isCauchySurface hC (isCausal_of_isCauchySurface hC hS)
    hS hS'

end Manifold

/-! ### Instances -/

/-- **`E_α` modulo a translation along its line** (DEC-18's example), `α ≥ 0`, `α ≠ 2π`: an
`E_{≥0}`-manifold, Hausdorff, second countable, connected, with its natural causality; its singular locus is
a circle on which any two points are causally related; it is not causal, and **it has no Cauchy
surface**. At `o = none` (`α = 0`) the circle is a closed BTZ line. -/
theorem closedModel_not_isCausal_and_no_cauchySurface {o : Option {κ : ℝ // 0 < κ}}
    (ho : o ≠ some twoPi) :
    T2Space ClosedModel ∧ SecondCountableTopology ClosedModel ∧ ConnectedSpace ClosedModel ∧
    ∃ S : SingularGXStructure (Flat.isom 2) (Minkowski 2) ClosedModel, letI := S;
      ∃ C : Causality ClosedModel,
        IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality ∧
        (∀ a, IsAEChart (Flat.isom 2) (Minkowski 2) (lineChart o a) ∧
          ChartIso C (massAModelCausality o) (lineChart o a)) ∧
        (∀ q : ClosedModel, q ∈ Sing (Flat.isom 2) (Minkowski 2) ClosedModel ↔ q.2 = 0) ∧
        (∀ q : ClosedModel, q.2 = 0 → q ∈ SFALocal.sing ClosedModel (SFALocal.angle o)) ∧
        (∀ s t : ℝ, C.le ⊤ ((s : UnitAddCircle), 0) ((t : UnitAddCircle), 0)) ∧ ¬ C.IsCausal ∧
        ¬ ∃ T : Set ClosedModel, C.IsCauchySurface T := by
  obtain ⟨h1, h2, h3, S, C, hC, h4, h5, h6, h7, h8⟩ := exists_closedModel ho
  letI := S
  exact ⟨h1, h2, h3, S, C, hC, h4, h5, h6, h7, h8,
    fun ⟨_, hT⟩ => h8 (isCausal_of_isCauchySurface hC hT)⟩

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- **`E₀` and the Cauchy surface `{τ = a}`**, through its BTZ point `(a, 0)`: the hypotheses, and
causality out of the theorem. -/
theorem e0_instance (a : ℝ) :
    IsoChartsCoverDEC25 (Flat.isom 2) E0.causality (minkowski 2) massAModelCausality ∧
      E0.causality.IsCauchySurface {x : E0 | x.1 = a} ∧ ((a, 0) : E0) ∈ SFALocal.sing E0 0 ∧
      E0.causality.IsCausal := by
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_e0
  have hS := SingularCauchySurfaces.isCauchySurface_tau a
  exact ⟨hC, hS, by rw [hsing]; rfl, isCausal_of_isCauchySurface hC hS⟩

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- **`E_π` and the Cauchy surface `{t = a}`**, through the point `(a, apex)` of its massive line. -/
theorem epi_instance (a : ℝ) :
    IsoChartsCoverDEC25 (Flat.isom 2) (massive Real.pi) (minkowski 2) massAModelCausality ∧
      (massive Real.pi).IsCauchySurface {x : Massive Real.pi | x.1 = a} ∧
      ((a, Cone.apex) : Massive Real.pi) ∈ SFALocal.sing (Massive Real.pi) Real.pi ∧
      (massive Real.pi).IsCausal := by
  haveI : SecondCountableTopology (Massive Real.pi) := vecteur_nonvacuous_epi.2.1
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_epi
  have hS := massive_isCauchySurface_slice (α := Real.pi) a
  exact ⟨hC, hS, by rw [hsing]; rfl, isCausal_of_isCauchySurface hC hS⟩

end WitnessEPi

end SingularCauchyCausal

end Causal
