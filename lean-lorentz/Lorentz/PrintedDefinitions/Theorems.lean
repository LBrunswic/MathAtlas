import Lorentz.PrintedDefinitions.Remark

/-!
# Sbierski's Theorems 2.7, 2.8, 3.4, 3.6 and 3.13 on the printed definitions, from Theorem 2.6

Target T-loc-vacuum-definitions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 3. No label is marked.
Source: Sbierski, arXiv:1309.7591, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex`: Theorems 2.6 (`:403`), 2.7 (`:411`), 2.8 (`:417`),
3.4 (`:485`), 3.6 (`:537`), 3.13 (`:708`).

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of the same initial data,
> there exists a CGHD. (Thm 2.6)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an extension of $M$ and
> $M'$. (Thm 2.7)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same initial data. The GHD
> $\tilde{M}$ is unique up to isometry and is called the maximal globally hyperbolic development (MGHD) of the given initial
> data. (Thm 2.8)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a unique CGHD $U$ of $M$ and $M'$ with the property that if
> $V$ is another CGHD of $M$ and $M'$, then $U$ is an extension of $V$. (Thm 3.4)

> Let $M$ and $M'$ be GHDs of the same initial data, and say $U$ is a CGHD of $M$ and $M'$. If there are corresponding boundary
> points of $U$ in $M$ and $M'$, then there exists a strictly larger extension of $U$ that is also a CGHD of $M$ and $M'$. In
> particular, $U$ is not the MCGHD of $M$ and $M'$. (Thm 3.6)

> Let $M$ and $M'$ be GHDs of the same initial data, and let $U$ be the MCGHD of $M$ and $M'$. Then $U$ does not have
> corresponding boundary points in $M$ and $M'$. (Thm 3.13)

* `vacuumLocalTheory_iff_ghd`: **Theorem 2.6 on the printed definitions** is `VacuumLocalTheory E K`; a proposition, whose first half is cited. Its second half is
  proved in `Lorentz/VacuumUniqueness/`, and there Theorems 2.7, 3.4, 3.6 and 3.13 have no cited hypothesis (`GHD.exists_isExtension`, `GHD.existsUnique_isMCGHD`,
  `GHD.IsCGHDIn.exists_larger`, `GHD.IsMCGHD.not_corresponding`).
* `VacuumLocalTheory.ghd_exists_isExtension`: **Theorem 2.7.**
* `VacuumLocalTheory.ghd_exists_isMGHD`: **Theorem 2.8**; `VacuumLocalTheory.existsUnique_isometryClass`: on the isometry classes, where the
  uniqueness is strict.
* `VacuumLocalTheory.ghd_existsUnique_isMCGHD`: **Theorem 3.4.** `VacuumLocalTheory.isCGHDIn_exists_larger`: **Theorem 3.6.**
  `VacuumLocalTheory.isMCGHD_not_corresponding`: **Theorem 3.13.**

The proofs only translate `Lorentz/CommonDevelopments.lean` and `Lorentz/Constraints/Development.lean`.

## Hypothesis checklist

| paper | here |
|---|---|
| Theorem 2.6 (Choquet-Bruhat 1952) | ⚠ `VacuumLocalTheory E K`, a named hypothesis, as printed; only its first half is cited |
| Definitions 2.1–2.4, 3.5 | ✓ carried, as in `Basic.lean` |
| dimension of the developments, in Theorem 2.8 | ✓ `finrank ℝ K + 1 = finrank ℝ E`, on the model spaces; in the others it follows from the given developments |

## SCOPE (disclosed)

* Theorem 2.6 is asked for the model spaces `E` and `K` of the statement only.
* « Any other GHD », in Theorem 2.8, is every GHD of the data in the universe of `E`.
* Whether Theorem 2.6, first half, cited, is accepted as the hypothesis of a mark of Theorem 2.8 is OQ-186, open. The other theorems do not depend on it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

open Causal.CBG

universe u w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- **Theorem 2.6 on the printed definitions** (`Maximal_GHD2.tex:403`): `VacuumLocalTheory E K` says that all initial data for the vacuum
Einstein equations have a GHD, and that any two GHDs of the same initial data have a CGHD. -/
theorem vacuumLocalTheory_iff_ghd (hK : finrank ℝ K + 1 = finrank ℝ E) : VacuumLocalTheory E K ↔
    ∀ D : VacuumData.{u} K, Nonempty (GHD E D) ∧ ∀ M M' : GHD E D, ∃ U : GHD E D, U.IsCGHD M M' := by
  constructor
  · intro h D
    obtain ⟨⟨M, _, _, _, s, ι, h1⟩, h2⟩ := h D.one_le_finrank hK D.data D.constraints
    refine ⟨⟨⟨M, s, ι, h1⟩⟩, fun M M' ↦ ?_⟩
    obtain ⟨U, _, _, _, t, κ, h3, h4, h5⟩ := h2 M.str M'.str M.emb M'.emb M.isGHD M'.isGHD
    exact ⟨⟨U, t, κ, h3⟩, GHD.isExtension_iff_isExtensionOf.2 h4, GHD.isExtension_iff_isExtensionOf.2 h5⟩
  · intro h hd _ Sig _ _ _ _ _ _ _ D hD
    obtain ⟨⟨M⟩, h2⟩ := h ⟨Sig, D, hD, hd⟩
    refine ⟨⟨M.carrier, M.top, M.t2, M.conn, M.str, M.emb, M.isGHD⟩, fun {M₁ M₂} _ _ _ _ _ _ s₁ s₂ ι₁ ι₂ h₁ h₂ ↦ ?_⟩
    obtain ⟨U, h4, h5⟩ := h2 ⟨M₁, s₁, ι₁, h₁⟩ ⟨M₂, s₂, ι₂, h₂⟩
    exact ⟨U.carrier, U.top, U.t2, U.conn, U.str, U.emb, U.isGHD, GHD.isExtension_iff_isExtensionOf.1 h4,
      GHD.isExtension_iff_isExtensionOf.1 h5⟩

namespace GHD

variable {D : VacuumData.{u} K} {M M' : GHD E D}

/-- **`Q` is a maximal globally hyperbolic development of the initial data** (Theorem 2.8, `Maximal_GHD2.tex:417`): « an extension of any other GHD of
the same initial data ». -/
def IsMGHD (Q : GHD E D) : Prop := ∀ M : GHD E D, Q.IsExtension M

/-- Two maximal developments are isometric; this uses no theorem on the Einstein equations. -/
theorem IsMGHD.isIsometric {Q Q' : GHD E D} (h : Q.IsMGHD) (h' : Q'.IsMGHD) : Q.IsIsometric Q' := (h' Q).isIsometric (h Q')

/-- **`U ⊆ M` is the maximal common globally hyperbolic development of `M` and `M'`** (Theorem 3.4, `Maximal_GHD2.tex:485–489`): a CGHD in the sense
of Def 2.4 that is an extension of every other. -/
def IsMCGHD (M M' : GHD E D) (U : Opens M.carrier) : Prop :=
  ∃ h : M.IsCGHDIn M' U, ∀ (V : Opens M.carrier) (h' : M.IsCGHDIn M' V), (M.restrict U h.choose).IsExtension (M.restrict V h'.choose)

/-- For open sub-developments of `M`, « `U` is an extension of `V` » is `V ⊆ U`. -/
theorem isExtension_restrict_iff {U V : Opens M.carrier} (hU : M.IsSubGHD U) (hV : M.IsSubGHD V) :
    (M.restrict U hU).IsExtension (M.restrict V hV) ↔ V ≤ U := by
  constructor
  · rintro ⟨f, hf⟩ x hx
    have h1 := ((isExtensionMap_val hU).comp hf).eq (isExtensionMap_val hV)
    have h2 : (f ⟨x, hx⟩).1 = x := congrFun h1 ⟨x, hx⟩
    rw [← h2]; exact (f ⟨x, hx⟩).2
  · intro h
    refine ⟨fun x ↦ ⟨x.1, h x.2⟩, ?_, fun x y hxy ↦ Subtype.ext (Subtype.mk.inj hxy), rfl⟩
    exact (TimeOrientation.IsMorOn.corestrict_iff (τM := M.orientation) (V := U) (n := ∞) (by simp)).2 (isExtensionMap_val hV).isMorOn

/-- The maximal common development contains every other. -/
theorem isMCGHD_iff {U : Opens M.carrier} : M.IsMCGHD M' U ↔ M.IsCGHDIn M' U ∧ ∀ V, M.IsCGHDIn M' V → V ≤ U :=
  ⟨fun ⟨h, h1⟩ ↦ ⟨h, fun V h' ↦ (isExtension_restrict_iff _ _).1 (h1 V h')⟩,
    fun ⟨h, h1⟩ ↦ ⟨h, fun V h' ↦ (isExtension_restrict_iff _ _).2 (h1 V h')⟩⟩

end GHD

namespace VacuumLocalTheory

variable {D : VacuumData.{u} K} (h : VacuumLocalTheory E K)
include h

/-- The second half of Theorem 2.6, from a given development. -/
theorem vacuumCommonDevelopment (M : GHD E D) : VacuumCommonDevelopment E K :=
  ((vacuumLocalTheory_iff D.one_le_finrank M.finrank_add_one).1 h).2

/-- **Global uniqueness** (Sbierski 1309.7591, Theorem 2.7, `Maximal_GHD2.tex:411`), from Theorem 2.6. With no hypothesis: `GHD.exists_isExtension`. -/
theorem ghd_exists_isExtension (M M' : GHD E D) : ∃ N : GHD E D, N.IsExtension M ∧ N.IsExtension M' := by
  obtain ⟨Q, _, _, _, -, t, κ, h1, h2, h3⟩ := h.exists_common_extension D.one_le_finrank M.isGHD M'.isGHD
  exact ⟨⟨Q, t, κ, h1⟩, GHD.isExtension_iff_isExtensionOf.2 h2, GHD.isExtension_iff_isExtensionOf.2 h3⟩

/-- **Existence of the maximal globally hyperbolic development** (Sbierski 1309.7591, Theorem 2.8, `Maximal_GHD2.tex:417`), from Theorem 2.6, cited:
the initial data `D` have a GHD that is an extension of any other, unique up to isometry. -/
theorem ghd_exists_isMGHD (hK : finrank ℝ K + 1 = finrank ℝ E) (D : VacuumData.{u} K) :
    ∃ Q : GHD E D, Q.IsMGHD ∧ ∀ Q' : GHD E D, Q'.IsMGHD → Q.IsIsometric Q' := by
  obtain ⟨Q, _, _, _, -, t, κ, h1, -⟩ := h.exists_isMaximalGHD D.one_le_finrank hK D.constraints
  have h2 : (⟨Q, t, κ, h1.1⟩ : GHD E D).IsMGHD := fun M ↦
    GHD.isExtension_iff_isExtensionOf.2 (h1.2 M.carrier M.str M.emb M.isGHD)
  exact ⟨_, h2, fun Q' h' ↦ h2.isIsometric h'⟩

/-- **Theorem 2.8 on the isometry classes**, « uniqueness … in the strict meaning of this word » (Remark 2.5, `Maximal_GHD2.tex:392`): exactly one
isometry class of GHDs is an extension of every other. -/
theorem existsUnique_isometryClass (hK : finrank ℝ K + 1 = finrank ℝ E) (D : VacuumData.{u} K) :
    ∃! q : GHD.IsometryClass E D, ∀ c, q.IsExtension c := by
  obtain ⟨Q, h1, h2⟩ := h.ghd_exists_isMGHD hK D
  refine ⟨Q.isometryClass, fun c ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨M, rfl⟩ := Quotient.exists_rep c; exact h1 M
  · obtain ⟨Q', rfl⟩ := Quotient.exists_rep q
    exact (GHD.isometryClass_eq_iff.2 (h2 Q' fun M ↦ hq M.isometryClass)).symm

/-- **Existence of the maximal common globally hyperbolic development** (Sbierski 1309.7591, Theorem 3.4, `Maximal_GHD2.tex:485`), from Theorem 2.6
(with no hypothesis: `GHD.existsUnique_isMCGHD`): there is a unique CGHD `U ⊆ M` of `M` and `M'` that is an extension of every other. -/
theorem ghd_existsUnique_isMCGHD (M M' : GHD E D) : ∃! U : Opens M.carrier, M.IsMCGHD M' U := by
  obtain ⟨U, ψ, h1, h2, -⟩ := vacuum_exists_maximal_isCommonGHD (h.vacuumCommonDevelopment M) M.isGHD M'.isGHD
  have h3 : M.IsMCGHD M' U := GHD.isMCGHD_iff.2 ⟨GHD.isCGHDIn_iff.2 ⟨ψ, h1⟩, fun V hV ↦
    let ⟨χ, h4⟩ := GHD.isCGHDIn_iff.1 hV; (h2 V χ h4).1⟩
  exact ⟨U, h3, fun U' h' ↦ le_antisymm ((GHD.isMCGHD_iff.1 h3).2 _ (GHD.isMCGHD_iff.1 h').1)
    ((GHD.isMCGHD_iff.1 h').2 _ (GHD.isMCGHD_iff.1 h3).1)⟩

/-- **Theorem 3.6** (Sbierski 1309.7591, `Maximal_GHD2.tex:537`), from Theorem 2.6 (with no hypothesis: `GHD.IsCGHDIn.exists_larger`): if a CGHD `U` of `M` and `M'` has corresponding boundary points,
there is a strictly larger CGHD `U'`, an extension of `U`; in particular `U` is not the MCGHD. -/
theorem isCGHDIn_exists_larger {M M' : GHD E D} {U : Opens M.carrier} (hU : M.IsCGHDIn M' U)
    (hc : ∃ p p', M.IsCorrespondingBoundaryPoints M' U p p') :
    (∃ (U' : Opens M.carrier) (h' : M.IsCGHDIn M' U'), U < U' ∧
      (M.restrict U' h'.choose).IsExtension (M.restrict U hU.choose)) ∧ ¬ M.IsMCGHD M' U := by
  obtain ⟨ψ, h1⟩ := GHD.isCGHDIn_iff.1 hU
  obtain ⟨p, p', h2⟩ := hc
  obtain ⟨h3, h4, h5⟩ := (GHD.isCorrespondingBoundaryPoints_iff_corresponds h1).1 h2
  obtain ⟨⟨U', ψ', hlt, -, h6⟩, -⟩ := vacuum_isCommonGHD_exists_larger (h.vacuumCommonDevelopment M) M.isGHD M'.isGHD h1
    ⟨p, h3, p', h4, h5⟩
  have h7 : M.IsCGHDIn M' U' := GHD.isCGHDIn_iff.2 ⟨ψ', h6⟩
  exact ⟨⟨U', h7, hlt, (GHD.isExtension_restrict_iff _ _).2 hlt.le⟩, fun hm ↦
    not_le_of_gt hlt ((GHD.isMCGHD_iff.1 hm).2 U' h7)⟩

/-- **Theorem 3.13** (Sbierski 1309.7591, `Maximal_GHD2.tex:708`), from Theorem 2.6 (with no hypothesis: `GHD.IsMCGHD.not_corresponding`): the MCGHD of `M` and `M'`
has no corresponding boundary points. -/
theorem isMCGHD_not_corresponding {M M' : GHD E D} {U : Opens M.carrier} (hU : M.IsMCGHD M' U) (p : M.carrier) (p' : M'.carrier) :
    ¬ M.IsCorrespondingBoundaryPoints M' U p p' :=
  fun hc ↦ (h.isCGHDIn_exists_larger hU.choose ⟨p, p', hc⟩).2 hU

end VacuumLocalTheory

end Lorentz
