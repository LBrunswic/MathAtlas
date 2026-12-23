import Lorentz.VacuumUniqueness.Local
import Lorentz.PrintedDefinitions.Theorems

/-!
# Sbierski's Theorems 2.7, 3.4, 3.6 and 3.13 on the printed definitions, with nothing cited

Target T-loc-vacuum-local-uniqueness (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 3. Certified, with nothing cited (Sbierski, *On the existence
of a maximal Cauchy development*, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`):

* **`mghdthm:CommonExtension`** — Theorem 2.7, `:411–414`: `Lorentz.GHD.exists_isExtension`.
* **`mghdthm:ExMCGHD`** — Theorem 3.4, `:485–490`: `Lorentz.GHD.existsUnique_isMCGHD`.
* **`mghdthm:NotMCGHD`** — Theorem 3.6, `:537–540`: `Lorentz.GHD.IsCGHDIn.exists_larger`.
* **`mghdthm:TNDVersion`** — Theorem 3.13, `:708–711`: `Lorentz.GHD.IsMCGHD.not_corresponding`.

Not certified here: Theorems 2.6 (`:403`), whose first half is not proved, and 2.8 (`:417`), which needs it.

> […] for any two GHDs of the same initial data, there exists a CGHD. (Thm 2.6, second half)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an extension of $M$ and
> $M'$. (Thm 2.7)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a unique CGHD $U$ of $M$ and $M'$ with the property that if
> $V$ is another CGHD of $M$ and $M'$, then $U$ is an extension of $V$. We call $U$ the \emph{maximal common globally
> hyperbolic development (MCGHD) of $M$ and $M'$}. (Thm 3.4)

> Let $M$ and $M'$ be GHDs of the same initial data, and say $U$ is a CGHD of $M$ and $M'$. If there are corresponding boundary
> points of $U$ in $M$ and $M'$, then there exists a strictly larger extension of $U$ that is also a CGHD of $M$ and $M'$. In
> particular, $U$ is not the MCGHD of $M$ and $M'$. (Thm 3.6)

> Let $M$ and $M'$ be GHDs of the same initial data, and let $U$ be the MCGHD of $M$ and $M'$. Then $U$ does not have
> corresponding boundary points in $M$ and $M'$. (Thm 3.13)

* `GHD.exists_isCGHD`, `GHD.exists_isCGHDIn`: Theorem 2.6, second half, for the two notions of CGHD (Defs 2.3, 2.4).
* **`GHD.exists_isExtension`**: Theorem 2.7. **`GHD.existsUnique_isMCGHD`**: Theorem 3.4; `GHD.exists_maximal_isCGHD`: the same with the CGHDs of Def 2.3,
  unique up to isometry. **`GHD.IsCGHDIn.exists_larger`**: Theorem 3.6. **`GHD.IsMCGHD.not_corresponding`**: Theorem 3.13.
* `GHD.consequences_of_not_isExtension`: the three theorems on two GHDs, neither an extension of the other.
* `GHD.exists_isMGHD`: the conclusion of Theorem 2.8 for initial data that have a development `M`; `GHD.existsUnique_isometryClass_of_ghd`: on the isometry
  classes. `VacuumDevelopmentExists.exists_isMGHD`: Theorem 2.8 from the first half of Theorem 2.6, cited.

`Lorentz/PrintedDefinitions/Theorems.lean` has these theorems from Theorem 2.6, both halves, as a hypothesis. Here its second half is a theorem,
`vacuumCommonDevelopment`.

## Hypothesis checklist

| paper | here |
|---|---|
| two GHDs of the same initial data, Def 2.1 | ✓ carried: `GHD E D`: smooth, connected, time oriented, `Ric = 0`, `ι` an embedding, `ι^* g = ḡ`, `ι^* k = k̄` for the future normal |
| manifolds Hausdorff, second countable | ✓ carried; second countability of `M` is derived (`GHD.secondCountableTopology`) |
| dimension `d + 1`, `d ≥ 1` | ✓ carried, any `d ≥ 1`: `VacuumData.one_le_finrank`, `GHD.finrank_add_one` |
| globally hyperbolic | ✓ carried, in O'Neill's sense (`isGHD_iff_printed`), the paper's reference for causality (`:556`) |
| `ι(M̄)` a Cauchy surface | ✓ carried: met once by every inextendible piecewise smooth timelike curve; ETT's notion gives the same GHDs (`isGHD_iff_causal`) |
| the constraint equations | ✓ carried, in `VacuumData` |
| CGHD, extension, corresponding boundary points | ✓ carried: Defs 2.4, 2.2, 3.5; `U` is a subset of `M`, the paper's choice (`:397`) |
| Theorem 2.6 (Choquet-Bruhat 1952) | ✓ second half proved; ⚠ first half cited, a hypothesis of `VacuumDevelopmentExists.exists_isMGHD` only |

## SCOPE (disclosed)

* The model spaces: `M̄` is modelled on `K`, the developments on `E`, real normed spaces of dimensions `d` and `d + 1`; the spacetimes and `M̄` are in the
  universe of `E`.
* « Unique » in Theorem 3.4 is as an open subset of `M`. A CGHD in the sense of Def 2.3 can only be unique up to isometry.
* Theorem 2.8 as printed needs the existence of a development for all data that satisfy the constraint equations; that is not proved.
* `Ric = 0` only, as in the paper (`:345`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

namespace GHD

variable {D : VacuumData.{u} K}

/-- **Theorem 2.6, second half** (Sbierski 1309.7591, `Maximal_GHD2.tex:403`): two GHDs of the same initial data have a CGHD, in the sense of Def 2.3. -/
theorem exists_isCGHD (M M' : GHD E D) : ∃ U : GHD E D, U.IsCGHD M M' := by
  obtain ⟨U, _, _, _, t, κ, h1, h2, h3⟩ := vacuumCommonDevelopment M.finrank_add_one D.data M.str M'.str M.emb M'.emb M.isGHD M'.isGHD
  exact ⟨⟨U, t, κ, h1⟩, isExtension_iff_isExtensionOf.2 h2, isExtension_iff_isExtensionOf.2 h3⟩

/-- Theorem 2.6, second half, with the CGHDs of Def 2.4, open subsets of `M`. -/
theorem exists_isCGHDIn (M M' : GHD E D) : ∃ U : Opens M.carrier, M.IsCGHDIn M' U := exists_isCGHD_iff.1 (M.exists_isCGHD M')

/-- **Global uniqueness** (Sbierski 1309.7591, Theorem 2.7, `Maximal_GHD2.tex:411`): two GHDs of the same initial data have a common extension, a GHD of
these data. -/
theorem exists_isExtension (M M' : GHD E D) : ∃ N : GHD E D, N.IsExtension M ∧ N.IsExtension M' := by
  obtain ⟨N, _, _, _, -, t, κ, h1, h2, h3⟩ := vacuum_ghd_exists_common_extension (vacuumCommonDevelopment M.finrank_add_one) M.isGHD M'.isGHD
  exact ⟨⟨N, t, κ, h1⟩, isExtension_iff_isExtensionOf.2 h2, isExtension_iff_isExtensionOf.2 h3⟩

/-- **Existence of the maximal common globally hyperbolic development** (Sbierski 1309.7591, Theorem 3.4, `Maximal_GHD2.tex:485`): there is a unique CGHD
`U ⊆ M` of `M` and `M'` that is an extension of every other. -/
theorem existsUnique_isMCGHD (M M' : GHD E D) : ∃! U : Opens M.carrier, M.IsMCGHD M' U := by
  obtain ⟨U, ψ, h1, h2, -⟩ := vacuum_exists_maximal_isCommonGHD (vacuumCommonDevelopment M.finrank_add_one) M.isGHD M'.isGHD
  have h3 : M.IsMCGHD M' U := isMCGHD_iff.2 ⟨isCGHDIn_iff.2 ⟨ψ, h1⟩, fun V hV ↦ let ⟨χ, h4⟩ := isCGHDIn_iff.1 hV; (h2 V χ h4).1⟩
  exact ⟨U, h3, fun U' h' ↦ le_antisymm ((isMCGHD_iff.1 h3).2 _ (isMCGHD_iff.1 h').1) ((isMCGHD_iff.1 h').2 _ (isMCGHD_iff.1 h3).1)⟩

/-- **Theorem 3.4 with the CGHDs of Def 2.3**: `M` and `M'` have a CGHD that is an extension of every other, unique up to isometry. -/
theorem exists_maximal_isCGHD (M M' : GHD E D) : ∃ U : GHD E D, U.IsCGHD M M' ∧ (∀ V : GHD E D, V.IsCGHD M M' → U.IsExtension V) ∧
    ∀ U' : GHD E D, U'.IsCGHD M M' → (∀ V : GHD E D, V.IsCGHD M M' → U'.IsExtension V) → U.IsIsometric U' := by
  obtain ⟨U, ⟨hU, hmax⟩, -⟩ := M.existsUnique_isMCGHD M'
  have h1 : (M.restrict U hU.choose).IsCGHD M M' := hU.isCGHD.choose_spec
  have h2 : ∀ V : GHD E D, V.IsCGHD M M' → (M.restrict U hU.choose).IsExtension V := fun V hV ↦ by
    obtain ⟨W, hW, -, h3, h4⟩ := hV.exists_isCGHDIn hV.1.choose_spec
    exact (hmax W h4).trans h3.isExtension
  exact ⟨_, h1, h2, fun U' h h' ↦ (h' _ h1).isIsometric (h2 U' h)⟩

/-- **Theorem 3.6** (Sbierski 1309.7591, `Maximal_GHD2.tex:537`): if a CGHD `U` of `M` and `M'` has corresponding boundary points, there is a strictly
larger CGHD `U'`, an extension of `U`; in particular `U` is not the MCGHD. -/
theorem IsCGHDIn.exists_larger {M M' : GHD E D} {U : Opens M.carrier} (hU : M.IsCGHDIn M' U)
    (hc : ∃ p p', M.IsCorrespondingBoundaryPoints M' U p p') :
    (∃ (U' : Opens M.carrier) (h' : M.IsCGHDIn M' U'), U < U' ∧ (M.restrict U' h'.choose).IsExtension (M.restrict U hU.choose)) ∧ ¬ M.IsMCGHD M' U := by
  obtain ⟨ψ, h1⟩ := isCGHDIn_iff.1 hU
  obtain ⟨p, p', h2⟩ := hc
  obtain ⟨h3, h4, h5⟩ := (isCorrespondingBoundaryPoints_iff_corresponds h1).1 h2
  obtain ⟨⟨U', ψ', hlt, -, h6⟩, -⟩ := vacuum_isCommonGHD_exists_larger (vacuumCommonDevelopment M.finrank_add_one) M.isGHD M'.isGHD h1
    ⟨p, h3, p', h4, h5⟩
  have h7 : M.IsCGHDIn M' U' := isCGHDIn_iff.2 ⟨ψ', h6⟩
  exact ⟨⟨U', h7, hlt, (isExtension_restrict_iff _ _).2 hlt.le⟩, fun hm ↦ not_le_of_gt hlt ((isMCGHD_iff.1 hm).2 U' h7)⟩

/-- **Theorem 3.13** (Sbierski 1309.7591, `Maximal_GHD2.tex:708`): the MCGHD of `M` and `M'` has no corresponding boundary points. -/
theorem IsMCGHD.not_corresponding {M M' : GHD E D} {U : Opens M.carrier} (hU : M.IsMCGHD M' U) (p : M.carrier) (p' : M'.carrier) :
    ¬ M.IsCorrespondingBoundaryPoints M' U p p' :=
  fun hc ↦ (IsCGHDIn.exists_larger hU.choose ⟨p, p', hc⟩).2 hU

/-- Two GHDs `M`, `M'` of the same data, neither an extension of the other: they have a common extension `N`, isometric to neither as a development
of the data (`GHD.IsIsometric`), and their MCGHD `U ⊆ M` is
not `M` and has no corresponding boundary points. -/
theorem consequences_of_not_isExtension {M M' : GHD E D} (h : ¬ M'.IsExtension M) (h' : ¬ M.IsExtension M') :
    (∃ N : GHD E D, N.IsExtension M ∧ N.IsExtension M' ∧ ¬ N.IsIsometric M ∧ ¬ N.IsIsometric M') ∧
      ∃ U : Opens M.carrier, M.IsMCGHD M' U ∧ U ≠ ⊤ ∧ ∀ p p', ¬ M.IsCorrespondingBoundaryPoints M' U p p' := by
  constructor
  · obtain ⟨N, a, b⟩ := M.exists_isExtension M'
    exact ⟨N, a, b, fun c ↦ h' (c.isExtension.trans b), fun c ↦ h (c.isExtension.trans a)⟩
  · obtain ⟨U, hU, -⟩ := M.existsUnique_isMCGHD M'
    refine ⟨U, hU, ?_, hU.not_corresponding⟩
    rintro rfl
    obtain ⟨ψ, a⟩ := isCGHDIn_iff.1 hU.choose
    exact h ⟨ψ, a.isMor, fun x y hxy ↦ a.injOn trivial trivial hxy, a.comp_eq⟩

/-- **The conclusion of Theorem 2.8 for initial data that have a development** (Sbierski 1309.7591, `Maximal_GHD2.tex:417`): a GHD that is an extension of
any other, unique up to isometry. That all data satisfying the constraint equations have a development `M` is Theorem 2.6, first half, not proved here. -/
theorem exists_isMGHD (M : GHD E D) : ∃ Q : GHD E D, Q.IsMGHD ∧ ∀ Q' : GHD E D, Q'.IsMGHD → Q.IsIsometric Q' := by
  obtain ⟨Q, _, _, _, -, t, κ, h1, -⟩ := vacuum_ghd_exists_isMaximalGHD (vacuumCommonDevelopment M.finrank_add_one) M.isGHD
  have h2 : (⟨Q, t, κ, h1.1⟩ : GHD E D).IsMGHD := fun N ↦ isExtension_iff_isExtensionOf.2 (h1.2 N.carrier N.str N.emb N.isGHD)
  exact ⟨_, h2, fun Q' h' ↦ h2.isIsometric h'⟩

/-- **On the isometry classes the maximal development is unique** (Remark 2.5 (1), `Maximal_GHD2.tex:392`), for initial data that have a development. -/
theorem existsUnique_isometryClass_of_ghd (M : GHD E D) : ∃! q : IsometryClass E D, ∀ c, q.IsExtension c := by
  obtain ⟨Q, h1, h2⟩ := M.exists_isMGHD
  refine ⟨Q.isometryClass, fun c ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨N, rfl⟩ := Quotient.exists_rep c; exact h1 N
  · obtain ⟨Q', rfl⟩ := Quotient.exists_rep q
    exact (isometryClass_eq_iff.2 (h2 Q' fun N ↦ hq N.isometryClass)).symm

end GHD

/-- **Existence of the maximal globally hyperbolic development** (Sbierski 1309.7591, Theorem 2.8, `Maximal_GHD2.tex:417`), from the first half of Theorem 2.6
only, the existence of a development, cited. -/
theorem VacuumDevelopmentExists.exists_isMGHD (h : VacuumDevelopmentExists.{u, w} E K) (hK : finrank ℝ K + 1 = finrank ℝ E) (D : VacuumData.{u} K) :
    ∃ Q : GHD E D, Q.IsMGHD ∧ ∀ Q' : GHD E D, Q'.IsMGHD → Q.IsIsometric Q' := by
  obtain ⟨M, _, _, _, s, ι, h1⟩ := h D.one_le_finrank hK D.data D.constraints
  exact GHD.exists_isMGHD ⟨M, s, ι, h1⟩

end Lorentz
