import GX.Topology.PortlyExamples

/-!
# An annulus is not a disc: `Circle × ℝ` is not homeomorphic to the plane

Target `T-bbs-pospos-counterexample` (`roadmap/roadmap.toml`; research, `papers/bbs/NOTES-3+1.md`
N62 § 1), general part. **No label is marked.** `papers/bbs/legacy/labeled/colI_v1.tex` l.2066–2067
uses the alternative for a de Sitter region:

> If $T$ is a disk, we are done. Hence we can assume that $T$ is homeomorphic to the annulus.
> (l.2066–2067)

## Main declarations (all proved, 0 `sorry`)

* `GX.AnnulusDisk.no_circle_retraction`: a simply connected, locally path connected space `X`
  has no continuous `r : X → Circle` with a continuous section `s : Circle → X`, `r ∘ s = id`. `r`
  lifts through the covering `Circle.exp`; the lift along `s` is a section `G` of `Circle.exp`, and
  `t ↦ G(exp t) − t` has values in `2πℤ`, so is constant, against `exp 0 = exp 2π`.
* `GX.AnnulusDisk.isEmpty_homeomorph_circle_prod`: such an `X` is not homeomorphic to
  `Circle × Y`, `Y` non-empty.
* `GX.AnnulusDisk.isEmpty_annulus_homeomorph_plane`: `Circle × ℝ` is not homeomorphic to
  `EuclideanSpace ℝ (Fin 2)`.
* `GX.AnnulusDisk.not_plane_of_annulus`: a subset of a topological space is not homeomorphic
  to both. (For `GX.IsOpenAnnulus` and `GX.IsOpenDisk`, which live in `GX.BBS`:
  `GX.HyphypNonPositive.not_isOpenDisk_of_isOpenAnnulus`.)

## Hypothesis checklist

| roadmap | here |
|---|---|
| « Circle × ℝ is not homeomorphic to ℝ² » | ✓ no hypothesis |
| « IsOpenAnnulus and IsOpenDisk exclude each other » | in `GX.BBS.HSHyphypNonPositive`; here for sets homeomorphic to the two models |

Instance: `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ` (`isEmpty_annulus_homeomorph_plane`).

## SCOPE (disclosed)

* **(a)** No fundamental group is computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`IsCoveringMap.existsUnique_continuousMap_lifts`, `Circle.isCoveringMap_exp`,
`SimplyConnectedSpace.ofContractible`; `GX.int_valued_eq_of_isPreconnected`
(`GX.Topology.PortlyExamples`).
-/

open Set Topology

namespace GX

namespace AnnulusDisk

/-- **A simply connected, locally path connected space does not retract onto a circle**: there are
no continuous `r : X → Circle` and `s : Circle → X` with `r ∘ s = id`. -/
theorem no_circle_retraction {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocPathConnectedSpace X] {r : X → Circle} {s : Circle → X} (hr : Continuous r)
    (hs : Continuous s) (h : ∀ z, r (s z) = z) : False := by
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (r (s 1))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨r, hr⟩ (s 1) e₀ he₀
  have hF' : ∀ x, Circle.exp (F x) = r x := fun x => congrFun hF x
  set g : ℝ → ℝ := fun t => (F (s (Circle.exp t)) - t) / (2 * Real.pi) with hg
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  have hgc : Continuous g :=
    ((F.continuous.comp (hs.comp Circle.exp.continuous)).sub continuous_id).div_const _
  have hint : ∀ t ∈ (univ : Set ℝ), ∃ n : ℤ, g t = n := fun t _ => by
    have h1 : Circle.exp (F (s (Circle.exp t))) = Circle.exp t := by rw [hF', h]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine ⟨n, ?_⟩
    simp only [hg]
    rw [hn]
    field_simp
    ring
  have h02 := GX.int_valued_eq_of_isPreconnected isPreconnected_univ hgc.continuousOn hint
    (mem_univ 0) (mem_univ (2 * Real.pi))
  have he : Circle.exp (2 * Real.pi) = Circle.exp 0 := by simp
  simp only [hg] at h02
  rw [he] at h02
  field_simp at h02
  linarith [Real.pi_pos]

/-- **A simply connected, locally path connected space is not a product `Circle × Y`**, `Y`
non-empty. -/
theorem isEmpty_homeomorph_circle_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocPathConnectedSpace X] [Nonempty Y] :
    IsEmpty (X ≃ₜ Circle × Y) :=
  ⟨fun e => no_circle_retraction (continuous_fst.comp e.continuous)
    (s := fun z => e.symm (z, Classical.arbitrary Y))
    (e.symm.continuous.comp (continuous_id.prodMk continuous_const)) fun z => by simp⟩

/-- **`Circle × ℝ` is not homeomorphic to `ℝ²`.** -/
theorem isEmpty_annulus_homeomorph_plane :
    IsEmpty (Circle × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  ⟨fun e => (isEmpty_homeomorph_circle_prod (EuclideanSpace ℝ (Fin 2)) ℝ).false e.symm⟩

/-- A set homeomorphic to `Circle × ℝ` is not homeomorphic to `ℝ²`. -/
theorem not_plane_of_annulus {M : Type*} [TopologicalSpace M] {U : Set M}
    (h : Nonempty (U ≃ₜ Circle × ℝ)) : ¬ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) :=
  fun ⟨e⟩ => isEmpty_annulus_homeomorph_plane.false (h.some.symm.trans e)

end AnnulusDisk

end GX
