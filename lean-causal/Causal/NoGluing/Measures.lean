import Causal.Measure
import Causal.NoGluing.Basic

/-!
# The continuously reachable sets and the admissible measures of a precausality

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label of `ETT.tex` is certified by this file. ETT-layer imports only.

* **The copied predicates**, each `Causal.Precausality.X`, word for word the original: `Kplus`,
  `Kminus` (`defi:futur_continue`), `AdmissiblePast`, `AdmissibleFuture` (`defi:mesure_dieckmann`).
* **The bridges**: `Causality.Kplus_eq_toPrecausality`, `Kminus_eq_toPrecausality` (`rfl`),
  `admissiblePast_iff_toPrecausality`, `admissibleFuture_iff_toPrecausality` (field by field).
* `Precausality.not_admissiblePast_and_admissibleFuture` — the obstruction of
  `rem:mesure_unilaterale_ptr`, for a precausality; its proof uses neither axiom (c) nor openness.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a causality `C` | ⚠ weakened: any precausality |

## SCOPE (disclosed)

* The theory of `K^±` and of the admissible measures stays on `Causality`; only what the pointed
  lines of `Causal.NoGluing` need is here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory

open scoped ENNReal

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Precausality

section Defs

variable (P : Precausality M)

/-- `defi:futur_continue`: the continuously reachable future `K^+_U(A)`. -/
def Kplus (U : Opens M) (A : Set M) : Set M :=
  ⋃ p ∈ A, ⋂ (u : ℕ → M) (_ : Tendsto u atTop (𝓝 p)),
    ⋃ N : ℕ, interiorWithin (P.Jplus U {p}) (P.Jplus U {p} ∩ ⋂ n ≥ N, P.Jplus U {u n})

/-- `defi:futur_continue`: the continuously reachable past `K^-_U(A)`. -/
def Kminus (U : Opens M) (A : Set M) : Set M :=
  ⋃ p ∈ A, ⋂ (u : ℕ → M) (_ : Tendsto u atTop (𝓝 p)),
    ⋃ N : ℕ, interiorWithin (P.Jminus U {p}) (P.Jminus U {p} ∩ ⋂ n ≥ N, P.Jminus U {u n})

end Defs

variable {P : Precausality M} {U : Opens M} {p q y : M}

theorem mem_Kplus : y ∈ P.Kplus U A ↔ ∃ p ∈ A, ∀ u : ℕ → M, Tendsto u atTop (𝓝 p) →
    ∃ N : ℕ, y ∈ interiorWithin (P.Jplus U {p}) (P.Jplus U {p} ∩ ⋂ n ≥ N, P.Jplus U {u n}) := by
  simp only [Kplus, mem_iUnion, mem_iInter, exists_prop]

theorem mem_Kplus_singleton : y ∈ P.Kplus U {p} ↔ ∀ u : ℕ → M, Tendsto u atTop (𝓝 p) →
    ∃ N : ℕ, y ∈ interiorWithin (P.Jplus U {p}) (P.Jplus U {p} ∩ ⋂ n ≥ N, P.Jplus U {u n}) := by
  simp [mem_Kplus]

variable [MeasurableSpace M]

/-- `defi:mesure_dieckmann`, past. Property 4. is read for the outer measure, as
`rem:mesure_bord` asks: `μ s` is defined for every set `s`. -/
structure AdmissiblePast (P : Precausality M) (μ : Measure M) : Prop where
  /-- 1. -/
  regular : μ.Regular
  /-- 2. -/
  finite : μ univ < ∞
  /-- 3. -/
  pos : ∀ ⦃p q : M⦄, P.le ⊤ p q → p ≠ q → 0 < μ (P.Jminus ⊤ {q} \ P.Jminus ⊤ {p})
  /-- 4. -/
  null : ∀ A : Set M, μ (P.Jminus ⊤ A \ P.Kminus ⊤ A) = 0

/-- `defi:mesure_dieckmann`, future. -/
structure AdmissibleFuture (P : Precausality M) (μ : Measure M) : Prop where
  /-- 1. -/
  regular : μ.Regular
  /-- 2. -/
  finite : μ univ < ∞
  /-- 3. -/
  pos : ∀ ⦃p q : M⦄, P.le ⊤ p q → p ≠ q → 0 < μ (P.Jplus ⊤ {p} \ P.Jplus ⊤ {q})
  /-- 4. -/
  null : ∀ A : Set M, μ (P.Jplus ⊤ A \ P.Kplus ⊤ A) = 0

/-- `rem:mesure_unilaterale_ptr`, the obstruction. -/
theorem not_admissiblePast_and_admissibleFuture {μ : Measure M} (hpq : P.le ⊤ p q)
    (hne : p ≠ q) (hline : P.Jminus ⊤ {q} \ P.Jminus ⊤ {p} ⊆ P.Jplus ⊤ {p})
    (hempty : ∀ r ∈ P.Jminus ⊤ {q} \ P.Jminus ⊤ {p}, P.Iminus ⊤ {r} = ∅)
    (hK : P.Kplus ⊤ {p} ⊆ P.Iplus ⊤ {p}) :
    ¬ (P.AdmissiblePast μ ∧ P.AdmissibleFuture μ) := by
  rintro ⟨h1, h2⟩
  have hsub : P.Jminus ⊤ {q} \ P.Jminus ⊤ {p} ⊆ P.Jplus ⊤ {p} \ P.Kplus ⊤ {p} := by
    intro r hr
    refine ⟨hline hr, fun hrK => ?_⟩
    have hpr : P.lt ⊤ p r := by simpa using hK hrK
    have : p ∈ P.Iminus ⊤ {r} := by simpa using hpr
    rw [hempty r hr] at this
    exact this
  exact (h1.pos hpq hne).ne' (measure_mono_null hsub (h2.null {p}))

end Precausality

/-! ### The bridges -/

namespace Causality

variable (C : Causality M)

theorem Kplus_eq_toPrecausality (U : Opens M) (A : Set M) :
    C.Kplus U A = C.toPrecausality.Kplus U A := rfl

theorem Kminus_eq_toPrecausality (U : Opens M) (A : Set M) :
    C.Kminus U A = C.toPrecausality.Kminus U A := rfl

theorem admissiblePast_iff_toPrecausality [MeasurableSpace M] (μ : Measure M) :
    C.AdmissiblePast μ ↔ C.toPrecausality.AdmissiblePast μ :=
  ⟨fun h => ⟨h.regular, h.finite, h.pos, h.null⟩, fun h => ⟨h.regular, h.finite, h.pos, h.null⟩⟩

theorem admissibleFuture_iff_toPrecausality [MeasurableSpace M] (μ : Measure M) :
    C.AdmissibleFuture μ ↔ C.toPrecausality.AdmissibleFuture μ :=
  ⟨fun h => ⟨h.regular, h.finite, h.pos, h.null⟩, fun h => ⟨h.regular, h.finite, h.pos, h.null⟩⟩

end Causality

end Causal
