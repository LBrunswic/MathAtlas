import Lorentz.SecondFundamentalForm.Converse

/-!
# Local uniqueness, stated on the data `(ḡ, k̄)`

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 6. No label is
marked. Source: Sbierski 1309.7591, Thm 2.6 (`Maximal_GHD2.tex:403–408`):

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD.

* `LocalUniquenessOfData E K P`: the second half, for a class `P` of metrics: `LocalUniqueness` with « the same induced metric and the same
  second fundamental form » in place of the diffeomorphism `φ` of `FirstJetAgree`.
* `localUniqueness_iff_ofData`: **the two hypotheses are equivalent**, for every class `P`.
* `localUniquenessOfData_flat`: it holds for the flat metrics: two flat developments of the same `(ḡ, k̄)` are isometric near
  each point of the hypersurface, by an isometry that commutes with the embeddings.

## From Thm 2.6 as printed to `LocalUniquenessOfData` for `P` = vacuum

For the vacuum equation `LocalUniquenessOfData` is proved directly, `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`). From Thm 2.6 it follows thus:

1. Nothing for the class: it is `IsRicciFlat`, and it passes to open subsets (`passesToOpens_isRicciFlat`, `Lorentz/Ricci/`).
2. Def. 2.1 asks that `M` itself is the development, connected, and here it is the
   open subset `A` of `M`. So Thm 2.6 is applied to the manifold `A` with the restricted metric: the data are the
   same (`sameDataAt_of_isMorOn` for the inclusion), and one needs that `A` is connected, and that `GloballyHyperbolicOn A` and `IsTimelikeCauchyOn A` pass to the manifold `A`: `isGHD_restrict` and
   `CommonDevelopment.localUniqueness`, in `Lorentz/InitialData.lean`.
3. Initial data satisfy the constraint equations. For the data induced by a vacuum metric they follow from the equations of Gauss and
   Codazzi: `Metric.IsSpacelikeHypersurface.satisfiesVacuumConstraints_initialData` (`Lorentz/Constraints/Hypersurface.lean`).
4. The conclusion here is weaker than a CGHD: a morphism near each point. Nothing is needed.

That the metrics have the same data, which was in the step 2 by hand of `Lorentz/VacuumRestart/LocalUniqueness.lean`, is now proved, and so is
the converse.

## Hypothesis checklist

| Thm 2.6, second half | in `LocalUniquenessOfData` |
|---|---|
| `Ric = 0` | replaced by the class `P` |
| two GHDs of the same `(ḡ, k̄)` | open sets `A`, `B` that are developments of hypersurfaces with the same `(ḡ, k̄)` |
| `M̄` connected | ✓ carried |
| a CGHD exists | ⚠ weakened: a morphism near each point of the hypersurface |
| dimension `d + 1`, `d ≥ 1` | `d = 0` is not excluded |

## SCOPE (disclosed)

* `(ḡ, k̄)` is not given by itself on `Sig`: two hypersurfaces are compared (`SameDataAt`). It is in `Lorentz/InitialData.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

variable (E K) in
/-- **Local uniqueness from the data `(ḡ, k̄)`, for a class `P` of metrics.** `gM` and `gN` are smooth metrics of the class `P`; the open sets
`A ⊆ M` and `B ⊆ N` are globally hyperbolic developments of the embedded spacelike hypersurfaces `ι : Sig → M` and `ι' : Sig → N`, `Sig`
connected, with **the same induced metric and the same second fundamental form** for the future unit normals. Then near each
point of `ι(Sig)` there is an isometry `f`, preserving the time orientation, with `f ∘ ι = ι'`.

For `Ric = 0` it is a theorem, `vacuumLocalUniqueness` (`Lorentz/VacuumUniqueness/Local.lean`), and the content of Sbierski's Thm 2.6, second half
(Choquet-Bruhat 1952). Equivalent to `LocalUniqueness` (`localUniqueness_iff_ofData`). -/
def LocalUniquenessOfData (P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop) : Prop :=
  ∀ {M N Sig : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [TopologicalSpace Sig] [ChartedSpace K Sig]
    [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig]
    {gM : Metric E M} {gN : Metric E N}, gM.IsCkMetric ∞ → gN.IsCkMetric ∞ → P M gM → P N gN →
    ∀ (τM : TimeOrientation gM) (τN : TimeOrientation gN) (A : Opens M) (B : Opens N) (ι : Sig → M) (ι' : Sig → N)
      (h : τM.IsDevelopmentOf K A ι) (h' : τN.IsDevelopmentOf K B ι'),
      (∀ x, h.isSpacelikeHypersurface.SameDataAt τM h'.isSpacelikeHypersurface τN x) →
      ∀ x : Sig, ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ ∀ y : Sig, ι y ∈ O → f (ι y) = ι' y

/-- **Local uniqueness on the first jets and on the data `(ḡ, k̄)` are the same hypothesis.** -/
theorem localUniqueness_iff_ofData {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M],
    Metric E M → Prop} : LocalUniqueness.{u, v, w} E K P ↔ LocalUniquenessOfData.{u, v, w} E K P := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  constructor
  · intro hP M N Sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN hgM hgN hPM hPN τM τN A B ι ι' h h' hdata x
    obtain ⟨φ, hφ, hφ', hs, rfl, hjet⟩ := exists_firstJetAgree_of_sameData_of_connected h.isSpacelikeHypersurface τM
      h'.isSpacelikeHypersurface τN hgM hgN h.contMDiff h'.contMDiff h.isEmbedding h'.isEmbedding hdata
    exact hP hgM hgN hPM hPN τM τN A B ι φ hφ hφ' hs hjet h h' x
  · intro hP M N Sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN hgM hgN hPM hPN τM τN A B ι φ hφ hφ' hs hjet h h' x
    refine hP hgM hgN hPM hPN τM τN A B ι (φ ∘ ι) h h' (fun y ↦ ?_) x
    have hy := hs (mem_range_self y)
    exact hjet.sameDataAt h.isSpacelikeHypersurface h'.isSpacelikeHypersurface (hgM.of_le (by simp)) (hgN.of_le (by simp))
      (h.contMDiff.of_le h2i) (h'.contMDiff.of_le h2i) (mem_range_self y)
      (((hφ _ hy).contMDiffAt (φ.open_source.mem_nhds hy)).of_le h2i) .rfl

/-- **Local uniqueness from the data `(ḡ, k̄)` holds for the flat metrics**: an instance of `LocalUniquenessOfData`, with no cited
hypothesis. -/
theorem localUniquenessOfData_flat {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] :
    LocalUniquenessOfData.{u, v, w} (ℝ × F) K (fun M _ _ _ g ↦ IsFlatMetric F M g) :=
  localUniqueness_iff_ofData.1 localUniqueness_flat

end Lorentz
