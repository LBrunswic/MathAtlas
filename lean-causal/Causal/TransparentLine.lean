import Causal.Lines

/-!
# A line with a transparent point: absolute minimality is not hereditary

**Moved** (T-abs-gluing-field; DEC-167, DEC-309). A causality glues, so the objects which do not
glue are precausalities, and what is proved of them is stated on precausalities. From this module,
under the same full names unless said: `transparentLine`, `transparentLine_le`,
`transparentLine_lt`, `transparentLine_le_iff`, `transparentLine_le_of_timelike`,
`transparentLine_lt_of_timelike`, `transparentLine_causallyPlain`, `transparentLine_chain_le`,
`transparentLine_chain_lt`, `transparentLine_exists_crossing`,
`transparentLine_absolutelyMinimalOn_top`, `transparentLine_absolutelyMinimal`,
`transparentLine_not_absolutelyMinimalOn`, `point_transparent`, in
`Causal.NoGluing.TransparentLine`. Where the text below calls one of them a causality, read a
precausality with an open chronology.

Not marked here since the gluing field, but in `Causal.NoGluing.TransparentLine` (DEC-378): `cexemple:point_transparent` — `ETT.tex:472`, whose line is a
precausality and no causality (DEC-167); its assertions are proved in `Causal.NoGluing.TransparentLine`.
`rem:minimalite_non_hereditaire` — `ETT.tex:485`.

> Endow $M=\RR$ with the following causality: for $\W$ open and $x,y\in \W$,
> $$x\leq_\W y \iff x\leq y \text{ and } [x,y]\subset \W\cup\{0\}, \qquad
>   x\ll_\W y \iff x< y \text{ and } [x,y]\subset \W\cup\{0\},$$
> that is, the timelike line except that the point $0$ is \emph{transparent} […]
> This is a topological spacetime, and it is even causally plain. […]
> It is absolutely minimal on $\RR$. […]
> Its restriction to the open subset $\U:=\RR\setminus\{0\}$ is \emph{not} absolutely minimal.

> The obstruction is structural. For $\U$ open and $\mathcal O$ an open cover of $M$, restriction
> commutes with generation: $\mathrm{Gen}(\mathcal O,P)|_\U=\mathrm{Gen}(\mathcal O|_\U,P|_\U)$,
> where $\mathcal O|_\U=(\O_a\cap \U)_a$. So the covers of $\U$ reachable from covers of $M$ are
> the ones refined by some trace $\mathcal O|_\U$; quantifying over arbitrarily fine covers of
> $\U$ this forces $\overline\U\cap(M\setminus \U)=\emptyset$, i.e. $\U$ clopen. Absolute
> minimality is hereditary only for clopen subsets.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `cexemple:point_transparent`: `M = ℝ`, the relations above | ✓ carried (`transparentLine`) |
| — "for `W` open and `x, y ∈ W`" | ✓ carried: `x ∈ W ∧ y ∈ W` is part of both relations |
| `rem:minimalite_non_hereditaire`, "restriction commutes with generation" | ✓ carried, for any precausality on any space (`generated_restrict_le`, `generated_restrict_lt`) |
| — "hereditary only for clopen subsets", the direction *clopen ⇒ hereditary* | ✓ proved, ⚠ weakened: `U` closed in `M` (it is open), absolute minimality asked on any open `W ⊇ U` (`Precausality.AbsolutelyMinimalOn.of_isClosed`) |

## SCOPE (disclosed)

* `cexemple:point_transparent`: the relations form a precausality with an open chronology
  (`transparentLine`), not a topological spacetime as the paper says; it is causally plain (`transparentLine_causallyPlain`), absolutely
  minimal (`transparentLine_absolutelyMinimal`), and whose restriction to `ℝ ∖ {0}` is not
  absolutely minimal (`transparentLine_not_absolutelyMinimalOn`), by the paper's cover and the
  paper's `W`. The paper's "equivalently, … the same connected component of `W ∪ {0}`" is
  `transparentLine_le_iff`. The paper's justification of openness (`I^+_W(x) = ]x,b[ ∩ W`) is
  not followed: openness is proved directly.
* `rem:minimalite_non_hereditaire` is **not marked**. It is an argument, and its content is taken
  to be three assertions. (1) Restriction commutes with generation: proved. (2) A clopen subset
  inherits absolute minimality: proved. (3) "Absolute minimality is hereditary *only* for clopen
  subsets". The reading for one precausality (`P|_U` absolutely minimal ⇒ `U` clopen) cannot
  be the intended one, since it contradicts `lem:precausalite_restriction_minimale`
  (`ETT.tex:491`); it is ruled out formally by the timelike line, absolutely minimal on
  `]0,+∞[` (`timelikeLine_rules_out_per_precausality_reading`). The fair reading is the subset
  one (`U` open and non-clopen ⇒ some absolutely minimal precausality on `M` restricts to a
  non-absolutely-minimal one on `U`); it is decided in
  `Causal.NoGluing.MinimalitySubset` (DEC-172): true when `M` is Hausdorff and locally path-connected,
  `ℝ` and `]0,+∞[` included, false for some second countable Hausdorff `M`. The paper's sentence
  "quantifying over arbitrarily fine covers this forces `Ū ∩ (M ∖ U) = ∅`" is there too, as a
  statement about covers. The hypothesis on `M` is a question for the author.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation

/-! ### The construction -/

/-- The chronological future of a point of the transparent line is open. -/
theorem isOpen_transparent_right (U : Opens ℝ) (x : ℝ) :
    IsOpen {y : ℝ | x ∈ U ∧ y ∈ U ∧ x < y ∧ Icc x y ⊆ (U : Set ℝ) ∪ {0}} := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨hxU, hyU, hxy, hsub⟩
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (U.isOpen.mem_nhds hyU)
  refine Filter.mem_of_superset (Ioo_mem_nhds (max_lt hxy hl) hu) ?_
  rintro y' ⟨hy'1, hy'2⟩
  refine ⟨hxU, hlu ⟨(le_max_right _ _).trans_lt hy'1, hy'2⟩,
    (le_max_left _ _).trans_lt hy'1, ?_⟩
  rintro z ⟨hz1, hz2⟩
  by_cases hzy : z ≤ y
  · exact hsub ⟨hz1, hzy⟩
  · exact Or.inl (hlu ⟨hl.trans (not_le.1 hzy), hz2.trans_lt hy'2⟩)

/-- The chronological past of a point of the transparent line is open. -/
theorem isOpen_transparent_left (U : Opens ℝ) (y : ℝ) :
    IsOpen {x : ℝ | x ∈ U ∧ y ∈ U ∧ x < y ∧ Icc x y ⊆ (U : Set ℝ) ∪ {0}} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hxU, hyU, hxy, hsub⟩
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (U.isOpen.mem_nhds hxU)
  refine Filter.mem_of_superset (Ioo_mem_nhds hl (lt_min hxy hu)) ?_
  rintro x' ⟨hx'1, hx'2⟩
  refine ⟨hlu ⟨hx'1, hx'2.trans_le (min_le_right _ _)⟩, hyU,
    hx'2.trans_le (min_le_left _ _), ?_⟩
  rintro z ⟨hz1, hz2⟩
  by_cases hxz : x ≤ z
  · exact hsub ⟨hxz, hz2⟩
  · exact Or.inl (hlu ⟨hx'1.trans_le hz1, (not_le.1 hxz).trans hu⟩)

theorem Icc_subset_union_of_trans {S : Set ℝ} {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z)
    (h₁ : Icc x y ⊆ S) (h₂ : Icc y z ⊆ S) : Icc x z ⊆ S := by
  have := hxy; have := hyz
  exact Icc_subset_Icc_union_Icc.trans (union_subset h₁ h₂)

variable {U V W : Opens ℝ} {x y : ℝ}

/-! ### Absolutely minimal on `ℝ` -/

section Minimal

variable {S : Set (Opens ℝ)}

/-- If `[x,y] ⊂ V ∪ {0}` with `x, y ∈ V`, either `[x,y] ⊂ V` or `x < 0 < y`. -/
theorem Icc_subset_or_cross (hx : x ∈ V) (hy : y ∈ V) (hsub : Icc x y ⊆ (V : Set ℝ) ∪ {0}) :
    Icc x y ⊆ (V : Set ℝ) ∨ (x < 0 ∧ 0 < y) := by
  by_cases h : Icc x y ⊆ (V : Set ℝ)
  · exact Or.inl h
  · right
    obtain ⟨z, hz, hzV⟩ := not_subset.1 h
    have hz0 : z = 0 := (hsub hz).resolve_left hzV
    subst hz0
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
    · rintro rfl; exact hzV hx
    · rintro rfl; exact hzV hy

end Minimal

/-! ### The restriction to `ℝ ∖ {0}` is not absolutely minimal -/

/-- The open subset `ℝ ∖ {0}`. -/
def realMinusZero : Opens ℝ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-! ### `rem:minimalite_non_hereditaire` -/

section NonHereditary

universe u v

variable {M : Type u} [TopologicalSpace M] {ι : Type v} {P : Precausality M} {O : ι → Opens M}
  {hO : ∀ x : M, ∃ i, x ∈ O i} {U V : Opens M} {x y : M}

/-- `rem:minimalite_non_hereditaire`, "restriction commutes with generation", causal half: in an
open `V ⊂ U`, the precausality generated by `𝒪` is the one generated by its trace
`𝒪|_U = (O_a ∩ U)_a`. -/
theorem generated_restrict_le (hVU : V ≤ U) :
    (Precausality.generated O hO (fun _ => P)).le V x y ↔
      TransGen (Precausality.LinkLe (fun i => O i ⊓ U) (fun _ => P) V) x y := by
  have : ∀ i, V ⊓ (O i ⊓ U) = V ⊓ O i := fun i => by
    rw [inf_comm (O i) U, ← inf_assoc, inf_eq_left.2 hVU]
  have hfun : Precausality.LinkLe (fun i => O i ⊓ U) (fun _ => P) V =
      Precausality.LinkLe O (fun _ => P) V := by
    funext a b
    simp only [Precausality.LinkLe, this]
  rw [Precausality.generated_le, hfun]

/-- `rem:minimalite_non_hereditaire`, "restriction commutes with generation", chronological
half. -/
theorem generated_restrict_lt (hVU : V ≤ U) :
    (Precausality.generated O hO (fun _ => P)).lt V x y ↔
      TransGen (Precausality.LinkLt (fun i => O i ⊓ U) (fun _ => P) V) x y := by
  have : ∀ i, V ⊓ (O i ⊓ U) = V ⊓ O i := fun i => by
    rw [inf_comm (O i) U, ← inf_assoc, inf_eq_left.2 hVU]
  have hfun : Precausality.LinkLt (fun i => O i ⊓ U) (fun _ => P) V =
      Precausality.LinkLt O (fun _ => P) V := by
    funext a b
    simp only [Precausality.LinkLt, this]
  rw [Precausality.generated_lt, hfun]

/-- `rem:minimalite_non_hereditaire`, the direction it asserts implicitly: absolute minimality is
inherited by an open subset which is closed. -/
theorem Precausality.AbsolutelyMinimalOn.of_isClosed {W : Opens M} (h : P.AbsolutelyMinimalOn W)
    (hUW : U ≤ W) (hU : IsClosed (U : Set M)) : P.AbsolutelyMinimalOn U := by
  intro S hS V hVU x y
  let Uc : Opens M := ⟨(U : Set M)ᶜ, hU.isOpen_compl⟩
  have hS' : ∀ z ∈ W, ∃ N ∈ insert Uc S, z ∈ N := by
    intro z _
    by_cases hz : z ∈ U
    · obtain ⟨N, hN, hzN⟩ := hS z hz
      exact ⟨N, mem_insert_of_mem _ hN, hzN⟩
    · exact ⟨Uc, mem_insert _ _, hz⟩
  -- a step localised in `V ∩ (M ∖ U)` is impossible, since `V ⊂ U`
  have hnot : ∀ {a : M}, a ∈ V ⊓ Uc → False := fun ha => ha.2 (hVU ha.1)
  obtain ⟨h₁, h₂⟩ := h (insert Uc S) hS' V (hVU.trans hUW) x y
  refine ⟨fun hxy => TransGen.mono ?_ (h₁ hxy), fun hxy => TransGen.mono ?_ (h₂ hxy)⟩
  · rintro a b ⟨N, hN, hab⟩
    rcases hN with rfl | hN
    · exact (hnot (P.le_mem_left hab)).elim
    · exact ⟨N, hN, hab⟩
  · rintro a b ⟨N, hN, hab⟩
    rcases hN with rfl | hN
    · exact (hnot (P.lt_mem_left hab)).elim
    · exact ⟨N, hN, hab⟩

/-- `rem:minimalite_non_hereditaire`: an absolutely minimal precausality restricts to an
absolutely minimal one on every clopen subset. -/
theorem Precausality.AbsolutelyMinimal.absolutelyMinimalOn_of_isClopen
    (h : P.AbsolutelyMinimal) (hU : IsClopen (U : Set M)) : P.AbsolutelyMinimalOn U :=
  Precausality.AbsolutelyMinimalOn.of_isClosed (Precausality.absolutelyMinimal_iff.1 h) le_top hU.1

end NonHereditary

/-- Rules out the per-precausality reading of the last sentence of
`rem:minimalite_non_hereditaire` ("`P|_U` absolutely minimal ⇒ `U` clopen"), which is not the
paper's intent (it would contradict `lem:precausalite_restriction_minimale`): the timelike line
is absolutely minimal, and so is its restriction to `]0,+∞[`, which is not clopen in `ℝ`. The
subset reading is in `Causal.NoGluing.MinimalitySubset`. -/
theorem timelikeLine_rules_out_per_precausality_reading :
    timelikeLine.AbsolutelyMinimal ∧
      ∃ U : Opens ℝ, timelikeLine.AbsolutelyMinimalOn U ∧ ¬ IsClopen (U : Set ℝ) := by
  refine ⟨timelikeLine_absolutelyMinimal, ⟨Ioi 0, isOpen_Ioi⟩,
    timelikeLine_absolutelyMinimalOn _, ?_⟩
  intro h
  rcases isClopen_iff.1 h with h | h
  · have h1 : (1 : ℝ) ∈ ((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ) := (one_pos : (0 : ℝ) < 1)
    rw [h] at h1
    exact h1
  · have h0 : (0 : ℝ) ∈ ((⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) : Set ℝ) := by rw [h]; trivial
    exact lt_irrefl (0 : ℝ) h0

end Causal
