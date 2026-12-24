import Causal.Remarks.SingularFlow
import Causal.CauchySurfacesHomeo

/-!
# Two Cauchy surfaces of a causal singular flat spacetime are homeomorphic, cone angles included

Programme target T-abs-cauchy-surfaces-homeomorphic (`programme/roadmap.toml`), its consequence on
the `E_{≥0}`-manifolds (layer 3). **No label is marked.** Cited: `theo:geroch_sing`,
`ETT.tex:1771–1779`, its « Moreover »:

> Moreover, if $\Sigma$ is a Cauchy surface of $M$, then $M$ is homeomorphic to
> $\Sigma\times \RR$. (`ETT.tex:1778`)

So `Σ` is determined by `M` up to homeomorphism. The homeomorphism is
`Causal.IsFlowSection.slide` for the complete causal flow of `Causal.Remarks.SingularFlow`: the flow is
causal, and is not chronal as soon as `M` has a BTZ point (no flow is), and `J^±(Σ)` are closed by
`lem:Sigma_separe`.

## What is proved (no `sorry` in this file)

* `apply_mem_sing`: a flow which keeps `Sing(M)` keeps each `sing_α(M)`.
* `continuous_hitTime`: for every causal flow, the hitting time of a Cauchy surface is continuous.
* **`exists_homeomorph_isCauchySurface`**: `S ≃ₜ S'` for any two Cauchy surfaces, by a homeomorphism
  with each point causally related to its image, which maps `S ∩ sing_α(M)` onto `S' ∩ sing_α(M)`
  for every `α`. `nonempty_homeomorph_isCauchySurface`: `S ≃ₜ S'`.

## Hypothesis checklist

| paper | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25`; ⚠ weakened: connected not used |
| Hausdorff, second countable | ✓ carried |
| strongly causal (DEC-18) | ⚠ weakened: causal |
| `Σ` a Cauchy surface | ✓ carried (DEC-14) |

## SCOPE (disclosed)

* A homeomorphism, not an isometry; nothing is said of a smooth or a flat structure on `S`.
* The equivalence of `theo:geroch_sing` is not used and not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace SingularCauchySurfaces

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M} {φ : Flow ℝ M}

/-- **A flow which keeps the singular locus keeps each `sing_α(M)`**: the `sing_α(M)` are disjoint and
open in `Sing(M)`, and an orbit is connected. -/
theorem apply_mem_sing (hcov : SFALocal.MassACovered M)
    (hφ : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
      φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M) {α : ℝ} {x : M} (hx : x ∈ SFALocal.sing M α)
    (t : ℝ) : φ t x ∈ SFALocal.sing M α := by
  have hcont : Continuous fun s => φ s x := φ.continuous continuous_id continuous_const
  have hS : ∀ s, φ s x ∈ Sing (Flat.isom 2) (Minkowski 2) M := hφ x (SFALocal.sing_subset α hx)
  have hopen : ∀ β, IsOpen {s | φ s x ∈ SFALocal.sing M β} := fun β => by
    obtain ⟨V, hV, hVeq⟩ := SFALocal.exists_isOpen_sing_eq_inter (M := M) β
    convert hV.preimage hcont using 1
    ext s
    simp only [mem_setOf_eq, mem_preimage, hVeq, mem_inter_iff, hS s, and_true]
  have hclopen : IsClopen {s | φ s x ∈ SFALocal.sing M α} := by
    refine ⟨isOpen_compl_iff.1 ?_, hopen α⟩
    have : {s | φ s x ∈ SFALocal.sing M α}ᶜ =
        ⋃ (β : ℝ) (_ : β ≠ α), {s | φ s x ∈ SFALocal.sing M β} := by
      ext s
      simp only [mem_compl_iff, mem_setOf_eq, mem_iUnion, exists_prop]
      constructor
      · intro hs
        obtain ⟨β, -, hβ⟩ := (SFALocal.mem_sing_iff hcov _).1 (hS s)
        exact ⟨β, fun h => hs (h ▸ hβ), hβ⟩
      · rintro ⟨β, hne, o, ho, hoβ⟩ ⟨o', ho', hoα⟩
        exact hne (by rw [← ho, ← ho', SFALocal.eq_of_mem_singAt hoβ hoα])
    rw [this]
    exact isOpen_iUnion fun β => isOpen_iUnion fun _ => hopen β
  have h0 : (0 : ℝ) ∈ {s | φ s x ∈ SFALocal.sing M α} := by
    simpa [Flow.map_zero_apply] using hx
  exact (hclopen.eq_univ ⟨0, h0⟩).ge (mem_univ t)

section

variable [T2Space M] [SecondCountableTopology M]
  (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal)
include hC hc

/-- **The hitting time of a Cauchy surface is continuous** for every causal flow of a causal,
Hausdorff, second countable `E_{≥0}`-manifold. -/
theorem continuous_hitTime (hφ : C.IsCausalFlow φ) {S : Set M} (hS : C.IsCauchySurface S)
    (h : IsFlowSection φ S) : Continuous h.hitTime := by
  obtain ⟨h1, h2, -⟩ := SingularRowsCauchy.sigma_separe_of_isCausal C.absolutelyMinimal hC hc hS
  exact (Causality.IsCauchySurface.continuous_hitTime_iff hc hφ.inextensible h
    (hS.isAcausal_of_t1_secondCountable
      (SFALocal.causallyArcConnected C.absolutelyMinimal hC))).2 ⟨h1, h2⟩

/-- **Any two Cauchy surfaces of a causal, Hausdorff, second countable `E_{≥0}`-manifold are
homeomorphic**, by a homeomorphism with each point causally related to its image, which preserves the
singular points and their cone angles. -/
theorem exists_homeomorph_isCauchySurface {S S' : Set M} (hS : C.IsCauchySurface S)
    (hS' : C.IsCauchySurface S') : ∃ h : S ≃ₜ S',
      (∀ x : S, C.le ⊤ x (h x) ∨ C.le ⊤ (h x) x) ∧
      ∀ (α : ℝ) (x : S), (h x : M) ∈ SFALocal.sing M α ↔ (x : M) ∈ SFALocal.sing M α := by
  obtain ⟨-, -, φ, -, -, -, hφ, hφS⟩ := SingularSmooth.exists_vecteur_isCausalFlow hC
    SingularSmooth.AxisChange.refl
  have h := hS.isFlowSection hc hφ.inextensible hφ.nonstationary
  have h' := hS'.isFlowSection hc hφ.inextensible hφ.nonstationary
  refine ⟨h.slide h' (continuous_hitTime hC hc hφ hS' h').continuousOn
    (continuous_hitTime hC hc hφ hS h).continuousOn, fun x => ?_, fun α x =>
    h.slide_apply_mem_iff h' _ _ (fun y hy t =>
      apply_mem_sing (SFALocal.massACovered_of_isoChartsCover hC) hφS hy t) x⟩
  rw [h.slide_apply]
  rcases le_total 0 (h'.hitTime x) with h0 | h0
  · left
    simpa [Flow.map_zero_apply] using hφ.le (x : M) h0
  · right
    simpa [Flow.map_zero_apply] using hφ.le (x : M) h0

/-- Any two Cauchy surfaces are homeomorphic. -/
theorem nonempty_homeomorph_isCauchySurface {S S' : Set M} (hS : C.IsCauchySurface S)
    (hS' : C.IsCauchySurface S') : Nonempty (S ≃ₜ S') :=
  let ⟨h, _⟩ := exists_homeomorph_isCauchySurface hC hc hS hS'
  ⟨h⟩

end

end SingularCauchySurfaces

end Causal
