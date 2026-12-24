import GX.Lorentz.ParticleMeasures
import Causal.Geroch

/-!
# BBS § 6.4, research: Geroch's (i)⇒(ii) at every globally hyperbolic particle structure at κ = −1 — a Cauchy time function strictly increasing along `≤`, every level a lean-causal Cauchy surface (the engine-free half of `bbsprop:ghtime`)

Target `T-bbs-s6-ghtime-geroch` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N43 § 3, with N42 and N43 § 2; DEC-213, DEC-214, DEC-286, DEC-287). No
ledger label of its own: **nothing is marked**. `bbsprop:ghtime` itself is T-bbs-s6-ghtime
(needs-ruling: whether lean-causal levels, not smooth space-like ones, are of record). Imports the
strict `GX.Lorentz.ParticleMeasures`, and lean-causal's `Causal.Geroch` directly (DEC-33: a
`Lorentz` module).

> Then $M$ admits a time function $T: M \to \RR$ such that every level $T^{-1}(t)$ is a Cauchy
> surface. (`colI_v1.tex` l.2482–2483, `bbsprop:ghtime`)

The printed proof perturbs the metric `g₀` to a smooth `g′` (l.2511–2546); the κ-layer carries no
metric (DEC-262 (b)). Here Geroch's theorem is applied to `g₀`'s Causality of record directly
(N43 § 3): lean-causal's `geroch_i_imp_ii` with the measures of `ParticleMeasures`.

## Main declarations

* `GX.SingularChartStructure.IsParticleStructure.Jminus_ne_singleton`,
  `…Jplus_ne_singleton` — on a T2 particle structure at κ = −1, `J^∓(p) ≠ {p}` at every point for
  every Causality of record (`Z^∓` at every point and no isolated point).
* `GX.SingularChartStructure.IsParticleStructure.exists_cauchyTimeFunction` — **the target**: a T2,
  second countable particle structure at κ = −1 whose Causality of record `C` is globally
  hyperbolic (lean-causal) carries a Cauchy time function `T` (lean-causal's
  `IsCauchyTimeFunction`) strictly increasing along `≤` and every level `T⁻¹{a}` of which is a
  lean-causal Cauchy surface.
* `GX.exists_particleGeroch_instance` — the static diamond domain `M_c` about the vertex of
  `e(𝔢(L))` (`exists_staticParticleDomain_instance`): the conclusion holds there, with a non-empty
  singular set.

## Hypothesis checklist

| the target (roadmap, N43 § 3) | here |
|---|---|
| `A.IsParticleStructure` at κ = −1, `C` of record (`C.toPrecausality = A.precausality`) | ✓ verbatim |
| `M` T2, second countable | ✓ carried; first countability, Lindelöf and `R1` follow by instance |
| `C.GloballyHyperbolic` (lean-causal) | ✓ carried; from a Cauchy surface it is `GX.Lorentz.CauchyGloballyHyperbolic` |
| the measures (`T-bbs-s6-particle-measures`), strong causality from `GloballyHyperbolic.stronglyCausal` and `tarentin_particle` | ✓ `IsParticleStructure.exists_admissible_past_future` with `M`'s Borel σ-algebra chosen inside the proof (no measurable structure in the statement) |
| `causallyArcConnected` | ✓ `SingularChartStructure.causallyArcConnected` |
| `J^±(p) ≠ {p}` (roadmap: the line at a singular point, a time-like curve of `ũAdS₃` at a regular one) | ✓ by another route: `Z^±` at every point (`mem_Zminus_inter_Zplus`) and no isolated point (`IsParticleStructure.noIsolatedPoint`, T2) — uniform in the point, no case split |
| `T` strictly increasing along `≤`, every level a Cauchy surface | ✓ `geroch_i_imp_ii`, then the argument of `GX.E0Spear.isCauchySurface_level` (`GX/BTZ/Spear.lean`) at every level, inlined because that lemma is stated for `X : Type` only and `M` here is universe-polymorphic |
| instance: the static diamond `M_c` (`diamondDomain_isGHParticle`) | ✓ `exists_particleGeroch_instance`, through `exists_staticParticleDomain_instance` |

## SCOPE (disclosed)

* **(a) The levels are lean-causal Cauchy surfaces** (`Causality.IsCauchySurface`: met exactly once
  by every inextensible causal curve of record), not smooth space-like surfaces as l.2451 defines
  Cauchy surfaces. Whether this form is of record for `bbsprop:ghtime` is the author's
  (T-bbs-s6-ghtime, needs-ruling); `bbsprop:ghtime` is not marked.
* **(b) Global hyperbolicity is lean-causal's** (`Causality.GloballyHyperbolic`). Its derivation
  from the record's (BBS's Cauchy-surface definition) is
  `IsParticleStructure.globallyHyperbolic_of_isCauchySurface` (`GX.Lorentz.CauchyGloballyHyperbolic`).
* **(c) The time function** is lean-causal's `IsTimeFunction` (continuous, monotone along `≤`),
  here moreover strictly increasing along `≤` off the diagonal. No smoothness is claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin.
-/

noncomputable section

open Set Filter Topology MeasureTheory TopologicalSpace

namespace GX

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M}

/-! ## 1. No endpoint -/

/-- **No past endpoint at a T2 particle structure** (κ = −1, every Causality of record):
`J⁻(p) ≠ {p}`, by `Z⁻` at every point (`mem_Zminus_inter_Zplus`) and no isolated point
(`noIsolatedPoint`), through `CauchySlabsLevin.noPastEndpoint_of_mem_Zminus`. -/
theorem IsParticleStructure.Jminus_ne_singleton [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (p : M) : C.Jminus ⊤ {p} ≠ {p} :=
  Causal.Causality.noPastEndpoint_def.1
    (CauchySlabsLevin.noPastEndpoint_of_mem_Zminus
      (fun x => (hA.mem_Zminus_inter_Zplus hC x).1) hA.noIsolatedPoint) p

/-- **No future endpoint at a T2 particle structure**: `J⁺(p) ≠ {p}`. If `J⁺(p) = {p}`, the point
of `I⁺(p)` that `Z⁺` gives is `p`, so `{p} = I⁺(p)` is open, against `noIsolatedPoint`. -/
theorem IsParticleStructure.Jplus_ne_singleton [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (p : M) : C.Jplus ⊤ {p} ≠ {p} := by
  intro hp
  obtain ⟨y, hy, -⟩ := (hA.mem_Zminus_inter_Zplus hC p).2 univ Filter.univ_mem
  have hsub : C.Iplus ⊤ {p} ⊆ {p} := fun z hz => hp ▸ C.Iplus_subset_Jplus hz
  have hyp : y = p := hsub hy
  subst hyp
  have heq : C.Iplus ⊤ {y} = {y} := Subset.antisymm hsub (singleton_subset_iff.2 hy)
  exact hA.noIsolatedPoint y (heq ▸ C.isOpen_Iplus)

/-! ## 2. Geroch's (i)⇒(ii) -/

/-- **Geroch's (i)⇒(ii) at a particle structure** (N43 § 3; the engine-free half of
`bbsprop:ghtime`, not marked): on a T2, second countable particle structure at κ = −1 whose
Causality of record `C` is globally hyperbolic, there is a Cauchy time function `T` strictly
increasing along `≤` off the diagonal, every level `T⁻¹{a}` of which is a (lean-causal) Cauchy
surface. Inputs: Tarentin (`tarentin_particle`), strong causality
(`GloballyHyperbolic.stronglyCausal`), the measures of `exists_admissible_past_future` for `M`'s
Borel σ-algebra, arc-connectedness (`causallyArcConnected`), `J^± ≠ {p}` (§ 1), then
`Causal.Causality.geroch_i_imp_ii`, and the argument of `GX.E0Spear.isCauchySurface_level` for
the levels (reparametrise, intermediate values, strict monotonicity). -/
theorem IsParticleStructure.exists_cauchyTimeFunction [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hG : C.GloballyHyperbolic) :
    ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ (∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
      ∀ a : ℝ, C.IsCauchySurface (T ⁻¹' {a}) := by
  have hT := tarentin_particle hA hC
  have hSC := hG.stronglyCausal hT
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  obtain ⟨⟨μm, hμm⟩, μp, hμp⟩ := hA.exists_admissible_past_future hC hSC
  have hac := causallyArcConnected hC
  have hJm := hA.Jminus_ne_singleton hC
  have hJp := hA.Jplus_ne_singleton hC
  obtain ⟨τ, hτ, hstrict⟩ := Causal.Causality.geroch_i_imp_ii hμp hμm hT hac hJm hJp hG
  refine ⟨τ, hτ, hstrict, fun a => ?_⟩
  -- `GX.E0Spear.isCauchySurface_level`'s argument, which is stated for `X : Type` only
  intro I c hc
  obtain ⟨ψ, -, -, hψr, hcψ⟩ := hc.reparam hac hSC.isCausal hJm hJp
  obtain ⟨hbot, htop⟩ := hτ.2 _ hcψ
  have hcont : Continuous (τ ∘ (c ∘ ψ)) := hτ.1.continuous.comp hcψ.1.continuous
  obtain ⟨s₁, hs₁⟩ := (hbot.eventually (eventually_le_atBot a)).exists
  obtain ⟨s₂, hs₂⟩ := (htop.eventually (eventually_ge_atTop a)).exists
  obtain ⟨s, hs⟩ := intermediate_value_univ s₁ s₂ hcont ⟨hs₁, hs₂⟩
  refine ⟨c (ψ s), ⟨⟨ψ s, hψr ▸ mem_range_self s, rfl⟩, hs⟩, ?_⟩
  rintro y ⟨⟨t, ht, rfl⟩, hy0⟩
  have hy0' : τ (c t) = a := hy0
  have hs' : τ (c (ψ s)) = a := hs
  have hψs : ψ s ∈ I := hψr ▸ mem_range_self s
  by_contra hne
  rcases le_total (ψ s) t with h | h
  · have := hstrict _ _ (hc.1.le_of_le hψs ht h) (Ne.symm hne)
    linarith
  · have := hstrict _ _ (hc.1.le_of_le ht hψs h) hne
    linarith

end SingularChartStructure

/-! ## 3. Instance -/

open SingularChartStructure in
/-- **Instance**: the static diamond domain `M_c` about the vertex of `e(𝔢(L))`, `L` the elliptic
circle of cone angle `π` (`exists_staticParticleDomain_instance`): an open `M` of
`Susp (BiSusp L)`, T2 and second countable, on which the restricted structure is a particle
structure with a non-empty singular set, whose Causality of record `adsParticleCausality` is
globally hyperbolic, and which carries a Cauchy time function strictly increasing along `≤`, every
level of which is a Cauchy surface (`exists_cauchyTimeFunction`). -/
theorem exists_particleGeroch_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.coneAngle = Real.pi ∧
      ∃ (M : Opens (Susp (BiSusp L)))
        (hB : ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsParticleStructure),
        T2Space M ∧ SecondCountableTopology M ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing.Nonempty ∧
        (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
          hB).GloballyHyperbolic ∧
        ∃ T : M → ℝ,
          (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
            hB).IsCauchyTimeFunction T ∧
          (∀ x y, (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
            hB).le ⊤ x y → x ≠ y → T x < T y) ∧
          ∀ a : ℝ, (((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality
            hB).IsCauchySurface (T ⁻¹' {a}) := by
  obtain ⟨L, _, C, Δ, hθ, M, -, hB, hT2, hsc, -, hne, hG, -, -, -⟩ :=
    exists_staticParticleDomain_instance
  have hrec :=
    ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).adsParticleCausality_toPrecausality hB
  exact ⟨L, inferInstance, C, Δ, hθ, M, hB, hT2, hsc, hne, hG,
    hB.exists_cauchyTimeFunction hrec hG⟩

end GX
