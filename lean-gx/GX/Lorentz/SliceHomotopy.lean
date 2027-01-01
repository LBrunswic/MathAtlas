import GX.BBS.AcausalSlice

/-!
# BBS § 7.2, the slab about an acausal slice: it is a deformation retract of `M` exactly when the slice is a homotopy equivalence

Target `T-bbs-s7-slice-homotopy` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N70 § 3; DEC-291); `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only. The second sentence of
`bbsrem:itemize_spacelike_slice_through` (l.3031) for a slice that is not a Cauchy surface; the author means a Cauchy surface
(OQ-211, DEC-389), and the row is marked in `GX/Lorentz/SmoothSlices.lean`.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. (l.3020)
>
> There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. (l.3038)

Read with DEC-291: `M'` is the open slab between `S₋` and `S₊`, its closure a strong deformation retract of `M`, itself a
weak one.

## Main declarations

* `HasOpenCollar.isStrongDeformationRetract_iff`, the topological lemma: a closed subset `W` with an open collar, in a
  normal space `X`, is a strong deformation retract of `X` if and only if `W → X` is a homotopy equivalence
  (`IsHEquivInclusion`, with mathlib's `ContinuousMap.HomotopyEquiv`). `IsNDR.isStrongDeformationRetract_iff`: the same for
  an NDR pair (`IsNDR`), with no separation axiom; `isNDR_of_nhds`: a closed set that is a deformation retract of a
  neighbourhood. mathlib `fabf563a` has no cofibration of topological spaces and no homotopy extension property.
* `slab_iff`: slabs `S × [−1, 1]` in an open `S × ℝ` of a normal space, for the closed and for the open slab.
* `exists_larger_slab`, `slab_iff_of_isPushOffSeq`: every slab between two push-offs of `S` in a particle structure is in
  a larger one, and the equivalence holds for it.
* `itemize_spacelike_slice_through_iff`: **the second sentence for an acausal slice**. `S₀` is `C^∞` off the lines, its
  points regular or on particles; `M` may have other lines, SCOPE (b). For arbitrarily small `U ∋ p` and slabs
  `M' ⊇ S₀`: `closure M'` is a strong deformation retract of `M`, `M'` a weak one, if and only if `S₀ → M` is a homotopy
  equivalence. `itemize_spacelike_slice_through_iff_of_isParticleStructure`: for a particle structure, `M` Hausdorff.
* `isStrongDeformationRetract_of_isCauchySurface`: a Cauchy surface, smooth or not, is a strong deformation retract of `M`.
* `well_instance`, **the counterexample for an acausal slice**: `M` is `ℝ × HypPlaneCone θ` less a vertical half-line, the
  chimney, over `b`, and less a line, the wire, that passes under it. `M ≃ₜ S₀ × ℝ`, `S₀ = {t = h}` a punctured plane,
  closed, space-like, `C^∞`, acausal, `p ∈ S₀` on the particle; no set above the wire is a deformation retract of `M`, no
  slab between push-offs of `S₀` is, and in every neighbourhood of `p` and of `S₀` there are cylinders and slabs with
  their slices whose `M'` is not one.
* `cut_retract_instance`: the sentence holds, without a Cauchy surface: `ℝ × HypPlaneCone θ` less the chimney.

## The proof

`W → X` a homotopy equivalence of inverse `g`. With `u` of zero set `W` and a homotopy `E` of `X` rel `W` that takes
`{u < 1}` in `W`, `g ∘ E₁` is changed near `W` into a retraction `r`, and `id ≃ r` by some `H`, not at rest on `W`. The
homotopy `H(su(x), x)`, then `H(u(x), E(s, x))`, then `H((1 − s)u(x), r(E(1, x)))` is at rest on `W` and ends in `W`; no
homotopy extension theorem is used. *The larger slab.* `H(S)`, `H'(S)` are the images of `S` by homeomorphisms of `M`; the
coordinates between `S` and `H(S)`, moved by `H`, are those of a collar beyond `H(S)`. *The well.* The chimney is removed
by `v = ρ − d/ρ`, a homeomorphism of `ρ > 0` on `ℝ` for `d > 0`, on `]0, ∞[` for `d = 0`, `d` the distance to `b`. What is
above the wire slides to the height `1/2`, under the chimney, and then to `b`; if its inclusion were a homotopy equivalence
`M` would be contractible, and there is no logarithm on `ℂ ∖ {0}`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular spacetime | ⚠ `T3Space M`, `SecondCountableTopology M`, any structure at `κ = −1` with a Causality of record; for a particle structure `T2Space M` |
| `M` homeomorphic to `S × ℝ` | ⚠ `T ≃ₜ S₀`, `T` the printed `S` (DEC-292); `M ≃ₜ T × ℝ` is not used, and does not replace the next line: `well_instance` |
| (not printed) | ⚠ `S₀ → M` is a homotopy equivalence: necessary and sufficient |
| a space-like slice through `p` | ⚠ read: a smooth space-like surface of record, acausal; not a Cauchy surface |
| an open retract `M'` | ⚠ DEC-291 |

## SCOPE (disclosed)

* (a) `S₀` is `C^∞` off the lines, as l.2369 prints « smooth ». For a rough one `GX.AcausalSlice.exists_isSlabFor_of_isAcausal`
  gives slabs about a smooth surface near it; that both inclusions are homotopy equivalences together is not proved.
* (b) As in `GX.AcausalSlice`: `S₀` crosses no line but particles, and `C` has the relations of record.
* (c) The equivalence is about slabs with `S₀ ⊆ M'`, `S₀` being the level `0`. When `S₀ → M` is not a homotopy equivalence
  another slice through `p` may bound a good slab (by hand, N70 § 3).
* (d) `well_instance` says « no slab between push-offs of `S₀` » and « nothing above the wire », so no `M'` whose closure is
  near `S₀`. That for a small `U` every connected `M'` of frontier `S₋ ∪ S₊`, `S₋`, `S₊` any slices as in the definition,
  is above the wire is by hand, in `campaign/T-bbs-s7-slice-homotopy/REPORT.json`. « Connected » is needed: the union of
  what is above `S₊` and of what is below `S₋` has closure `M`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the
strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.SmoothGraph
open GX.CauchySmoothing GX.CauchyTrap GX.CylindricalCaps GX.CylindricalBasis GX.CylindricalRetract
open GX.SmoothSlices GX.RadialGraph GX.GraphReplace GX.AcausalSlice
open scoped unitInterval ContinuousMap

namespace GX.SliceHomotopy

/-! ## 1. Inclusions that are homotopy equivalences -/

section Inclusion

variable {X : Type*} [TopologicalSpace X] {W S Q : Set X}

/-- **The inclusion of `W` in `X` is a homotopy equivalence**: some homotopy equivalence `W ≃ₕ X` of mathlib is, as a
map, the inclusion. -/
def IsHEquivInclusion (W : Set X) : Prop := ∃ h : W ≃ₕ X, ∀ w : W, h w = w

/-- A map homotopic to a homotopy equivalence is one. -/
theorem exists_hequiv_of_homotopic {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (h : Y ≃ₕ Z) {f : C(Y, Z)}
    (hf : f.Homotopic h.toFun) : ∃ h' : Y ≃ₕ Z, h'.toFun = f :=
  ⟨⟨f, h.invFun, ((ContinuousMap.Homotopic.refl h.invFun).comp hf).trans h.left_inv,
    (hf.comp (ContinuousMap.Homotopic.refl h.invFun)).trans h.right_inv⟩, rfl⟩

/-- **Two out of three**, for `S ⊆ Q ⊆ X`, `S → Q` being a homotopy equivalence. -/
theorem isHEquivInclusion_iff (e : S ≃ₕ Q) (he : ∀ s : S, (e s : X) = s) :
    IsHEquivInclusion Q ↔ IsHEquivInclusion S := by
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨e.trans h, fun s => (hh _).trans (he s)⟩
  · rintro ⟨h, hh⟩
    let i : C(Q, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : i.comp e.toFun = h.toFun := ContinuousMap.ext fun s => (he s).trans (hh s).symm
    have h2 : i.Homotopic (e.symm.trans h).toFun := by
      have := (ContinuousMap.Homotopic.refl i).comp e.right_inv.symm
      rwa [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, h1] at this
    obtain ⟨h', hh'⟩ := exists_hequiv_of_homotopic _ h2
    exact ⟨h', fun q => congrArg (fun f : C(Q, X) => f q) hh'⟩

/-- **Only if**: a deformation retract, even in the weak sense, is included by a homotopy equivalence. -/
theorem isHEquivInclusion_of_isWeakDeformationRetract (h : IsWeakDeformationRetract W) : IsHEquivInclusion W := by
  obtain ⟨H, hc, h0, h1, hW⟩ := h
  let i : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(X, W) := ⟨fun x => ⟨H (1, x), h1 x⟩, by fun_prop⟩
  refine ⟨⟨i, g, ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => ⟨H (p.1, p.2), hW _ _ p.2.2⟩, by fun_prop⟩,
    fun w => Subtype.ext (h0 w), fun w => rfl⟩⟩, ContinuousMap.Homotopic.symm ⟨⟨⟨fun p => H (p.1, p.2), by fun_prop⟩,
    h0, fun x => rfl⟩⟩⟩, fun w => rfl⟩

/-- Contractible subspaces of contractible spaces. -/
theorem isHEquivInclusion_of_contractible [ContractibleSpace X] [ContractibleSpace W] : IsHEquivInclusion W := by
  obtain ⟨h⟩ := ContractibleSpace.hequiv W X
  let i : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  have key : ∀ f : C(W, X), f.Homotopic (ContinuousMap.const W y) := fun f => hy.comp (.refl f)
  obtain ⟨h', hh'⟩ := exists_hequiv_of_homotopic h ((key i).trans (key _).symm)
  exact ⟨h', fun q => congrArg (fun f : C(W, X) => f q) hh'⟩

/-- If the inclusion of `S` is null-homotopic and a homotopy equivalence, `S` is contractible. -/
theorem contractibleSpace_of_nullhomotopic {i : C(S, X)} (hi : ∀ s, i s = s) (hn : i.Nullhomotopic)
    (h : IsHEquivInclusion S) : ContractibleSpace S := by
  obtain ⟨h, hh⟩ := h
  have e : h.toFun = i := ContinuousMap.ext fun s => (hh s).trans (hi s).symm
  rw [contractible_iff_id_nullhomotopic]
  obtain ⟨y, hy⟩ := (e ▸ hn : h.toFun.Nullhomotopic).comp_right h.invFun
  exact ⟨y, h.left_inv.symm.trans hy⟩

end Inclusion

/-! ## 2. The topological lemma -/

section NDR

variable {X : Type*} [TopologicalSpace X] {W : Set X}

/-- **`(X, W)` is an NDR pair** (neighbourhood deformation retract): `W` is the zero set of a continuous
`u : X → [0, 1]`, and a homotopy of `X`, from the identity and at rest on `W`, takes `{u < 1}` into `W`. -/
def IsNDR (W : Set X) : Prop :=
  ∃ (u : X → I) (E : I × X → X), Continuous u ∧ Continuous E ∧ (∀ x, u x = 0 ↔ x ∈ W) ∧ (∀ x, E (0, x) = x) ∧
    (∀ t, ∀ w ∈ W, E (t, w) = w) ∧ ∀ x, u x < 1 → E (1, x) ∈ W

/-- In an NDR pair whose inclusion is a homotopy equivalence `W` is a retract. -/
theorem IsNDR.exists_retraction (hW : IsNDR W) (h : IsHEquivInclusion W) : ∃ r : C(X, W), ∀ w : W, r w = w := by
  obtain ⟨u, E, hu, hE, hu0, hE0, hEW, hE1⟩ := hW
  obtain ⟨h, hh⟩ := h
  obtain ⟨G⟩ := h.left_inv
  have hG0 : ∀ w : W, G (0, w) = h.invFun w := fun w => by
    have := G.apply_zero w
    rw [this]; exact congrArg h.invFun (hh w)
  have hmem : ∀ x, (u x : ℝ) ≤ 1 / 2 → E (1, x) ∈ W := fun x hx => hE1 x (by
    rw [← Subtype.coe_lt_coe]; exact hx.trans_lt (by norm_num))
  let r : X → W := fun x => if hx : (u x : ℝ) ≤ 1 / 2 then
    G (projIcc 0 1 zero_le_one (1 - 2 * (u x : ℝ)), ⟨E (1, x), hmem x hx⟩) else h.invFun (E (1, x))
  have hrc : Continuous r := by
    have c1 : IsClosed {x | (u x : ℝ) ≤ 1 / 2} := isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {x | 1 / 2 ≤ (u x : ℝ)} := isClosed_le continuous_const (by fun_prop)
    rw [← continuousOn_univ, show (univ : Set X) = {x | (u x : ℝ) ≤ 1 / 2} ∪ {x | 1 / 2 ≤ (u x : ℝ)} from
      (eq_univ_of_forall fun x => le_total (u x : ℝ) (1 / 2)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ c1 c2
    · rw [continuousOn_iff_continuous_restrict]
      have : Continuous fun x : {x | (u x : ℝ) ≤ 1 / 2} =>
          G (projIcc 0 1 zero_le_one (1 - 2 * (u x : ℝ)), ⟨E (1, x), hmem x x.2⟩) := by
        refine G.continuous.comp (Continuous.prodMk (continuous_projIcc.comp (by fun_prop)) (by fun_prop))
      convert this using 1
      ext x
      simp only [restrict_apply, r]; rw [dif_pos (show (u x : ℝ) ≤ 1 / 2 from x.2)]
    · refine (show Continuous fun x => h.invFun (E (1, x)) by fun_prop).continuousOn.congr
        fun x hx => ?_
      by_cases h' : (u x : ℝ) ≤ 1 / 2
      · have e : (u x : ℝ) = 1 / 2 := le_antisymm h' hx
        simp only [r]
        rw [dif_pos h', e, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num, projIcc_left]
        exact hG0 _
      · simp only [r]; rw [dif_neg h']
  refine ⟨⟨r, hrc⟩, fun w => ?_⟩
  have h0 : u w = 0 := (hu0 w).2 w.2
  have h1 : (u w : ℝ) ≤ 1 / 2 := by rw [h0]; norm_num
  show r w = w
  simp only [r]
  rw [dif_pos h1, h0]
  have : projIcc (0 : ℝ) 1 zero_le_one (1 - 2 * ((0 : I) : ℝ)) = 1 := by
    simp
  rw [this, G.apply_one]
  exact Subtype.ext (hEW 1 w w.2)

/-- **The topological lemma.** If `(X, W)` is an NDR pair and `W → X` is a homotopy equivalence, `W` is a strong
deformation retract of `X`. -/
theorem IsNDR.isStrongDeformationRetract (hW : IsNDR W) (h : IsHEquivInclusion W) : IsStrongDeformationRetract W := by
  obtain ⟨r, hr⟩ := hW.exists_retraction h
  obtain ⟨u, E, hu, hE, hu0, hE0, hEW, hE1⟩ := hW
  obtain ⟨h, hh⟩ := h
  let i : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have ei : h.toFun = i := ContinuousMap.ext hh
  obtain ⟨H⟩ : (ContinuousMap.id X).Homotopic (i.comp r) := by
    have h1 : (i.comp h.invFun).Homotopic (ContinuousMap.id X) := ei ▸ h.right_inv
    have h2 := (ContinuousMap.Homotopic.refl (i.comp r)).comp h1
    rw [ContinuousMap.comp_id, ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc r,
      show r.comp i = ContinuousMap.id W from ContinuousMap.ext hr, ContinuousMap.id_comp] at h2
    exact h1.symm.trans h2
  have H0 : ∀ x, H (0, x) = x := fun x => H.apply_zero x
  have H1 : ∀ x, H (1, x) = r x := fun x => H.apply_one x
  have hrW : ∀ x (hx : x ∈ W), (r x : X) = x := fun x hx => congrArg Subtype.val (hr ⟨x, hx⟩)
  have hjoin : ∀ x, H (u x, E (1, x)) = H (u x, r (E (1, x))) := fun x => by
    rcases lt_or_eq_of_le (show u x ≤ 1 from unitInterval.le_one') with hx | hx
    · rw [hrW _ (hE1 x hx)]
    · rw [hx, H1, H1, hrW _ (r _).2]
  let f₁ : C(X, X) := ⟨fun x => H (u x, x), by fun_prop⟩
  let f₂ : C(X, X) := ⟨fun x => H (u x, E (1, x)), by fun_prop⟩
  let f₃ : C(X, X) := ⟨fun x => r (E (1, x)), by fun_prop⟩
  let F₁ : (ContinuousMap.id X).HomotopyRel f₁ W :=
    ⟨⟨⟨fun p => H (p.1 * u p.2, p.2), by fun_prop⟩, fun x => by simp [H0], fun x => by simp [f₁]⟩, fun t x hx => by
      simp [(hu0 x).2 hx, H0]⟩
  let F₂ : f₁.HomotopyRel f₂ W :=
    ⟨⟨⟨fun p => H (u p.2, E (p.1, p.2)), by fun_prop⟩, fun x => by simp [hE0, f₁], fun x => by simp [f₂]⟩,
      fun t x hx => by simp [hEW t x hx, f₁]⟩
  let F₃ : f₂.HomotopyRel f₃ W :=
    ⟨⟨⟨fun p => H (unitInterval.symm p.1 * u p.2, r (E (1, p.2))), by fun_prop⟩, fun x => by simp [hjoin, f₂],
      fun x => by simp [H0, f₃]⟩, fun t x hx => by simp [(hu0 x).2 hx, H0, hEW 1 x hx, hrW x hx, f₂]⟩
  let K := (F₁.trans F₂).trans F₃
  exact ⟨K, K.continuous, fun x => K.apply_zero x, fun x => by rw [K.apply_one]; exact (r _).2,
    fun t w hw => K.eq_fst t hw⟩

/-- **The same, as an equivalence.** -/
theorem IsNDR.isStrongDeformationRetract_iff (hW : IsNDR W) : IsStrongDeformationRetract W ↔ IsHEquivInclusion W :=
  ⟨fun h => isHEquivInclusion_of_isWeakDeformationRetract h.isWeakDeformationRetract, hW.isStrongDeformationRetract⟩

/-- **A closed set that is a deformation retract of a neighbourhood gives an NDR pair**, `X` normal: `N ⊇ W` open, `D` a
homotopy of `N` in `X` rel `W` that ends in `W`, `s ≥ 0` a function on `N` of zero set `W`. -/
theorem isNDR_of_nhds [NormalSpace X] (hW : IsClosed W) {N : Set X} (hN : IsOpen N) (hWN : W ⊆ N) {D : I × X → X}
    (hD : ContinuousOn D (univ ×ˢ N)) (hD0 : ∀ x ∈ N, D (0, x) = x) (hDW : ∀ t, ∀ w ∈ W, D (t, w) = w)
    (hD1 : ∀ x ∈ N, D (1, x) ∈ W) {s : X → ℝ} (hs : ContinuousOn s N) (hs0 : ∀ x ∈ N, 0 ≤ s x ∧ (s x = 0 ↔ x ∈ W)) :
    IsNDR W := by
  classical
  obtain ⟨f, hf0, hf1, hfI⟩ := exists_continuous_zero_one_of_isClosed hW hN.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hWN)
  let v : X → ℝ := fun x => if x ∈ N then min 1 (max (f x) (s x)) else 1
  have hvc : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ N
    · have : ContinuousAt (fun x => min 1 (max (f x) (s x))) x :=
        continuousAt_const.min (f.continuous.continuousAt.max (hs.continuousAt (hN.mem_nhds hx)))
      exact this.congr (by filter_upwards [hN.mem_nhds hx] with y hy; simp only [v]; rw [if_pos hy])
    · have h1 : v x = 1 := if_neg hx
      rw [ContinuousAt, h1]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := f) (h := fun _ => 1)
        (by have := f.continuous.tendsto x; rwa [hf1 hx] at this) tendsto_const_nhds (fun y => ?_) fun y => ?_
      · simp only [v]; split_ifs
        exacts [le_min (hfI y).2 (le_max_left _ _), (hfI y).2]
      · simp only [v]; split_ifs
        exacts [min_le_left _ _, le_rfl]
  have hv0 : ∀ x, 0 ≤ v x := fun x => by
    simp only [v]; split_ifs
    exacts [le_min zero_le_one (le_max_of_le_left (hfI x).1), zero_le_one]
  have hvW : ∀ x, v x = 0 ↔ x ∈ W := fun x => by
    by_cases hx : x ∈ N
    · simp only [v]; rw [if_pos hx]
      constructor
      · intro h
        have h1 : max (f x) (s x) ≤ 0 := by
          by_contra h'
          exact absurd h (ne_of_gt (lt_min one_pos (not_le.1 h')))
        exact (hs0 x hx).2.1 (le_antisymm ((le_max_right _ _).trans h1) (hs0 x hx).1)
      · intro h
        rw [hf0 h, (hs0 x hx).2.2 h]; simp
    · simp only [v]; rw [if_neg hx]
      exact ⟨fun h => absurd h one_ne_zero, fun h => absurd (hWN h) hx⟩
  have hvN : ∀ x, v x < 1 → x ∈ N := fun x h => by
    by_contra hx; exact absurd h (by simp only [v]; rw [if_neg hx]; exact lt_irrefl _)
  let l : X → I := fun x => projIcc 0 1 zero_le_one (3 - 4 * v x)
  have hl : Continuous l := continuous_projIcc.comp (by fun_prop)
  let E : I × X → X := fun p => if p.2 ∈ N then D (l p.2 * p.1, p.2) else p.2
  refine ⟨fun x => projIcc 0 1 zero_le_one (2 * v x), E, continuous_projIcc.comp (by fun_prop), ?_, fun x => ?_,
    fun x => ?_, fun t w hw => ?_, fun x hx => ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases hx : x ∈ N
    · have h1 : ContinuousAt D (l x * t, x) := hD.continuousAt (prod_mem_nhds univ_mem (hN.mem_nhds hx))
      have h2 : ContinuousAt (fun p : I × X => D (l p.2 * p.1, p.2)) (t, x) :=
        ContinuousAt.comp (g := D) (f := fun p : I × X => (l p.2 * p.1, p.2)) h1 (by fun_prop)
      refine h2.congr ?_
      filter_upwards [(hN.preimage continuous_snd).mem_nhds hx] with p hp
      simp only [E]; rw [if_pos (show p.2 ∈ N from hp)]
    · have h1 : v x = 1 := if_neg hx
      refine continuousAt_snd.congr ?_
      filter_upwards [(isOpen_lt continuous_const (hvc.comp continuous_snd) :
        IsOpen {p : I × X | 3 / 4 < v p.2}).mem_nhds (by show 3 / 4 < v x; rw [h1]; norm_num)] with p hp
      simp only [E]; split_ifs with h
      · have : l p.2 = 0 := projIcc_of_le_left _ (by have : 3 / 4 < v p.2 := hp; linarith)
        rw [this, zero_mul, hD0 _ h]
      · rfl
  · rw [← hvW]
    show projIcc 0 1 _ (2 * v x) = 0 ↔ _
    rw [show (0 : I) = ⟨0, left_mem_Icc.2 zero_le_one⟩ from rfl, projIcc_eq_left zero_lt_one]
    have := hv0 x
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · simp only [E]; split_ifs with h
    · rw [mul_zero, hD0 _ h]
    · rfl
  · simp only [E]; rw [if_pos (hWN hw), hDW _ w hw]
  · have h1 : 2 * v x < 1 := by
      by_contra h'
      exact absurd hx (not_lt.2 (projIcc_of_right_le zero_le_one (not_lt.1 h')).ge)
    have h2 : x ∈ N := hvN x (by linarith [hv0 x])
    have h3 : l x = 1 := projIcc_of_right_le _ (by linarith)
    simp only [E]; rw [if_pos h2, h3, one_mul]; exact hD1 x h2

/-- **An open collar of `W`**: an embedding `e` of `∂W × [0, 1[`, `e(f, 0) = f`, that meets `W` in `∂W` only, `W` and
the collar being together open. -/
def HasOpenCollar (W : Set X) : Prop :=
  ∃ e : frontier W × Ico (0 : ℝ) 1 → X, IsEmbedding e ∧ (∀ f, e (f, ⟨0, by simp⟩) = f) ∧
    (∀ p, e p ∈ W → (p.2 : ℝ) = 0) ∧ IsOpen (W ∪ range e)

/-- **A closed set with an open collar gives an NDR pair**, `X` normal. -/
theorem HasOpenCollar.isNDR [NormalSpace X] (hW : IsClosed W) (h : HasOpenCollar W) : IsNDR W := by
  obtain ⟨e, he, he0, heW, hO⟩ := h
  have hinj := he.injective
  let m : I × (frontier W × Ico (0 : ℝ) 1) → frontier W × Ico (0 : ℝ) 1 := fun p =>
    (p.2.1, ⟨unitInterval.symm p.1 * p.2.2, mul_nonneg (unitInterval.symm p.1).2.1 p.2.2.2.1,
      (mul_le_of_le_one_left p.2.2.2.1 (unitInterval.symm p.1).2.2).trans_lt p.2.2.2.2⟩)
  have hm : Continuous m := by fun_prop
  let D : I × X → X := fun p => Function.extend e (fun q => e (m (p.1, q))) id p.2
  let s : X → ℝ := Function.extend e (fun q => (q.2 : ℝ)) 0
  have hDe : ∀ t q, D (t, e q) = e (m (t, q)) := fun t q => hinj.extend_apply _ _ _
  have hse : ∀ q, s (e q) = q.2 := fun q => hinj.extend_apply _ _ _
  have hfix : ∀ q : frontier W × Ico (0 : ℝ) 1, (q.2 : ℝ) = 0 → e q = q.1 := fun q hq => by
    have : q = (q.1, ⟨0, by simp⟩) := Prod.ext rfl (Subtype.ext hq)
    rw [this]; exact he0 _
  have hDW : ∀ t, ∀ w ∈ W, D (t, w) = w := fun t w hw => by
    by_cases hr : ∃ q, e q = w
    · obtain ⟨q, rfl⟩ := hr
      have h0 := heW q hw
      rw [hDe, hfix q h0, hfix _ (by show _ * (q.2 : ℝ) = 0; rw [h0, mul_zero])]
    · exact Function.extend_apply' _ _ _ hr
  have hsW : ∀ w ∈ W, s w = 0 := fun w hw => by
    by_cases hr : ∃ q, e q = w
    · obtain ⟨q, rfl⟩ := hr
      rw [hse, heW q hw]
    · exact Function.extend_apply' _ _ _ hr
  have hint : ∀ x ∈ W, x ∉ range e → 𝓝[range e] x = ⊥ := fun x hx hr => by
    rw [← notMem_closure_iff_nhdsWithin_eq_bot]
    intro hcl
    have hxi : x ∈ interior W := by
      by_contra hi
      exact hr ⟨(⟨x, subset_closure hx, hi⟩, ⟨0, by simp⟩), he0 _⟩
    obtain ⟨_, h1, q, rfl⟩ := mem_closure_iff.1 hcl _ isOpen_interior hxi
    have h2 := hfix q (heW q (interior_subset h1))
    exact q.1.2.2 (h2 ▸ h1)
  have hbot : ∀ x ∉ W, 𝓝[W] x = ⊥ := fun x hx =>
    notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hW.closure_eq])
  refine isNDR_of_nhds hW hO subset_union_left (D := D) (s := s) ?_ (fun x hx => ?_) hDW (fun x hx => ?_) ?_
    fun x hx => ?_
  · rintro ⟨t, x⟩ ⟨-, hx⟩
    rw [prod_union]
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hxW : x ∈ W
      · exact continuousWithinAt_snd.congr (fun p hp => hDW p.1 p.2 hp.2) (hDW t x hxW)
      · have : 𝓝[univ ×ˢ W] (t, x) = ⊥ := by
          rw [nhdsWithin_prod_eq, hbot x hxW, Filter.prod_bot]
        rw [ContinuousWithinAt, this]; exact tendsto_bot
    · by_cases hxr : x ∈ range e
      · obtain ⟨q, rfl⟩ := hxr
        have hj : IsEmbedding (Prod.map (id : I → I) e) := IsEmbedding.id.prodMap he
        have h1 := hj.map_nhds_eq (t, q)
        rw [range_prodMap, range_id] at h1
        rw [ContinuousWithinAt, show ((t, e q) : I × X) = Prod.map id e (t, q) from rfl, ← h1, tendsto_map'_iff]
        have h2 : D ∘ Prod.map id e = fun p => e (m p) := funext fun p => hDe p.1 p.2
        rw [h2, show D (Prod.map id e (t, q)) = e (m (t, q)) from hDe t q]
        exact (he.continuous.comp hm).continuousAt
      · have : 𝓝[univ ×ˢ range e] (t, x) = ⊥ := by
          rw [nhdsWithin_prod_eq, hint x (hx.resolve_right hxr) hxr, Filter.prod_bot]
        rw [ContinuousWithinAt, this]; exact tendsto_bot
  · rcases hx with hx | ⟨q, rfl⟩
    · exact hDW 0 x hx
    · rw [hDe]; congr 1; exact Prod.ext rfl (Subtype.ext (by simp [m]))
  · rcases hx with hx | ⟨q, rfl⟩
    · rw [hDW 1 x hx]; exact hx
    · rw [hDe, hfix _ (by simp [m])]
      exact hW.frontier_subset q.1.2
  · intro x hx
    refine ContinuousWithinAt.union ?_ ?_
    · by_cases hxW : x ∈ W
      · exact (continuousWithinAt_const (b := (0 : ℝ))).congr hsW (hsW x hxW)
      · rw [ContinuousWithinAt, hbot x hxW]
        exact tendsto_bot
    · by_cases hxr : x ∈ range e
      · obtain ⟨q, rfl⟩ := hxr
        rw [ContinuousWithinAt, ← he.map_nhds_eq q, tendsto_map'_iff, hse,
          show s ∘ e = fun q => (q.2 : ℝ) from funext hse]
        exact Continuous.tendsto (by fun_prop) q
      · rw [ContinuousWithinAt, hint x (hx.resolve_right hxr) hxr]; exact tendsto_bot
  · rcases hx with hx | ⟨q, rfl⟩
    · rw [hsW x hx]; exact ⟨le_rfl, by simp [hx]⟩
    · rw [hse]
      exact ⟨q.2.2.1, fun h => by rw [hfix q h]; exact hW.frontier_subset q.1.2, heW q⟩

/-- **A closed subset with an open collar** in a normal space is a strong deformation retract if and only if its
inclusion is a homotopy equivalence. -/
theorem HasOpenCollar.isStrongDeformationRetract_iff [NormalSpace X] (hW : IsClosed W) (h : HasOpenCollar W) :
    IsStrongDeformationRetract W ↔ IsHEquivInclusion W := (h.isNDR hW).isStrongDeformationRetract_iff

end NDR

/-! ## 3. Slabs in a larger slab -/

section Slab

variable {X : Type*} [TopologicalSpace X] {S : Set X} {Ψ : S × ℝ → X}

/-- The clamp to `[−1, 1]`. -/
def clip (s : ℝ) : ℝ := max (-1) (min 1 s)

theorem continuous_clip : Continuous clip := by unfold clip; fun_prop

theorem clip_mem (s : ℝ) : clip s ∈ Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_of_mem {s : ℝ} (h : s ∈ Icc (-1 : ℝ) 1) : clip s = s := by
  rw [clip, min_eq_right h.2, max_eq_right h.1]

/-- The level `0` is included in a band about it by a homotopy equivalence. -/
theorem exists_hequiv_level (hΨ : IsEmbedding Ψ) (h0 : ∀ z, Ψ (z, 0) = z) {J : Set ℝ} (hJ0 : (0 : ℝ) ∈ J)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ J, t * s ∈ J) :
    ∃ e : S ≃ₕ (Ψ '' (univ ×ˢ J) : Set X), ∀ s : S, (e s : X) = s := by
  set B : Set X := Ψ '' (univ ×ˢ J)
  let κ : B → S × ℝ := fun k => hΨ.toHomeomorph.symm ⟨k, image_subset_range _ _ k.2⟩
  have hκc : Continuous κ := hΨ.toHomeomorph.symm.continuous.comp (by fun_prop)
  have hΨκ : ∀ k, Ψ (κ k) = k := fun k => congrArg Subtype.val (hΨ.toHomeomorph.apply_symm_apply _)
  have hκJ : ∀ k, (κ k).2 ∈ J := fun k => by
    obtain ⟨p, hp, h⟩ := k.2
    have : κ k = p := hΨ.injective ((hΨκ k).trans h.symm)
    rw [this]; exact hp.2
  have hΨc := hΨ.continuous
  let i : C(S, B) := ⟨fun s => ⟨Ψ (s, 0), (s, 0), ⟨trivial, hJ0⟩, rfl⟩, by fun_prop⟩
  let g : C(B, S) := ⟨fun k => (κ k).1, by fun_prop⟩
  refine ⟨⟨i, g, ?_, ⟨⟨⟨fun p => ⟨Ψ ((κ p.2).1, p.1 * (κ p.2).2), _, ⟨trivial, hJ _ p.1.2 _ (hκJ _)⟩, rfl⟩,
    by fun_prop⟩, fun k => ?_, fun k => ?_⟩⟩⟩, h0⟩
  · have : g.comp i = ContinuousMap.id S := ContinuousMap.ext fun s =>
      congrArg Prod.fst (hΨ.injective (hΨκ (i s)) : κ (i s) = (s, 0))
    rw [this]
  · exact Subtype.ext (by simp [i, g])
  · exact Subtype.ext (by simp [hΨκ])

/-- **A closed slab inside a larger open one gives an NDR pair**, `X` normal. -/
theorem isNDR_slab [NormalSpace X] (hΨ : IsOpenEmbedding Ψ) (hc : IsClosed (Ψ '' (univ ×ˢ Icc (-1) 1))) :
    IsNDR (Ψ '' (univ ×ˢ Icc (-1) 1)) := by
  have hinj := hΨ.injective
  let m : I × (S × ℝ) → S × ℝ := fun p => (p.2.1, (1 - p.1) * p.2.2 + p.1 * clip p.2.2)
  have hm : Continuous m := by have := continuous_clip; fun_prop
  let D : I × X → X := fun p => Function.extend Ψ (fun q => Ψ (m (p.1, q))) id p.2
  let s : X → ℝ := Function.extend Ψ (fun q => |q.2 - clip q.2|) 0
  have hDe : ∀ t q, D (t, Ψ q) = Ψ (m (t, q)) := fun t q => hinj.extend_apply _ _ _
  have hse : ∀ q, s (Ψ q) = |q.2 - clip q.2| := fun q => hinj.extend_apply _ _ _
  have hmem : ∀ q, Ψ q ∈ Ψ '' (univ ×ˢ Icc (-1) 1) ↔ clip q.2 = q.2 := fun q => by
    rw [hinj.mem_set_image]
    exact ⟨fun h => clip_of_mem h.2, fun h => ⟨trivial, h ▸ clip_mem _⟩⟩
  refine isNDR_of_nhds hc hΨ.isOpen_range (image_subset_range _ _) (D := D) (s := s) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨t, _⟩ ⟨-, q, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hj : IsOpenEmbedding (Prod.map (id : I → I) Ψ) := IsOpenEmbedding.id.prodMap hΨ
    refine (hj.continuousAt_iff (x := (t, q))).1 ?_
    rw [show D ∘ Prod.map id Ψ = fun p => Ψ (m p) from funext fun p => hDe p.1 p.2]
    exact (hΨ.continuous.comp hm).continuousAt
  · rintro _ ⟨q, rfl⟩
    rw [hDe]; congr 1; exact Prod.ext rfl (by simp [m])
  · rintro t _ ⟨q, hq, rfl⟩
    rw [hDe]; congr 1
    refine Prod.ext rfl ?_
    simp only [m]; rw [clip_of_mem hq.2]; ring
  · rintro _ ⟨q, rfl⟩
    rw [hDe]
    exact ⟨_, ⟨trivial, by simpa [m] using clip_mem q.2⟩, rfl⟩
  · rintro _ ⟨q, rfl⟩
    refine ContinuousAt.continuousWithinAt (hΨ.continuousAt_iff.1 ?_)
    rw [show s ∘ Ψ = fun q => |q.2 - clip q.2| from funext hse]
    have := continuous_clip
    exact Continuous.continuousAt (by fun_prop)
  · rintro _ ⟨q, rfl⟩
    rw [hse, hmem, abs_eq_zero, sub_eq_zero]
    exact ⟨abs_nonneg _, eq_comm⟩

/-- The closure of the open band. -/
theorem closure_band (hΨ : Continuous Ψ) (hc : IsClosed (Ψ '' (univ ×ˢ Icc (-1) 1))) :
    closure (Ψ '' (univ ×ˢ Ioo (-1) 1)) = Ψ '' (univ ×ˢ Icc (-1) 1) := by
  refine Subset.antisymm (closure_minimal (image_mono (Set.prod_mono subset_rfl Ioo_subset_Icc_self)) hc) ?_
  have := image_closure_subset_closure_image hΨ (s := univ ×ˢ Ioo (-1 : ℝ) 1)
  rwa [closure_prod_eq, closure_univ, closure_Ioo (by norm_num)] at this

/-- **The slab about `S` and the inclusion of `S`.** `X` normal, `Ψ : S × ℝ → X` an open embedding, the identity on
`S × {0}`, with `Ψ(S × [−1, 1])` closed in `X`. The closed slab `Ψ(S × [−1, 1])`, closure of the open one, is a strong
deformation retract of `X`, and the open slab a weak one, if and only if `S → X` is a homotopy equivalence. -/
theorem slab_iff [NormalSpace X] (hΨ : IsOpenEmbedding Ψ) (h0 : ∀ z, Ψ (z, 0) = z)
    (hc : IsClosed (Ψ '' (univ ×ˢ Icc (-1) 1))) :
    (IsStrongDeformationRetract (closure (Ψ '' (univ ×ˢ Ioo (-1) 1))) ↔ IsHEquivInclusion S) ∧
      (IsWeakDeformationRetract (Ψ '' (univ ×ˢ Ioo (-1) 1)) ↔ IsHEquivInclusion S) := by
  have hstar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, t * s ∈ Icc (-1 : ℝ) 1 := fun t ht s hs =>
    abs_le.1 (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (abs_nonneg _) (abs_le.2 hs))
  have hstar' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (-1 : ℝ) 1, t * s ∈ Ioo (-1 : ℝ) 1 := fun t ht s hs =>
    abs_lt.1 (by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.2 hs))
  obtain ⟨e, he⟩ := exists_hequiv_level hΨ.isEmbedding h0 (J := Icc (-1) 1) (by norm_num) hstar
  obtain ⟨e', he'⟩ := exists_hequiv_level hΨ.isEmbedding h0 (J := Ioo (-1) 1) (by norm_num) hstar'
  have h1 : IsStrongDeformationRetract (Ψ '' (univ ×ˢ Icc (-1) 1)) ↔ IsHEquivInclusion S :=
    (isNDR_slab hΨ hc).isStrongDeformationRetract_iff.trans (isHEquivInclusion_iff e he)
  rw [closure_band hΨ.continuous hc]
  refine ⟨h1, fun h => (isHEquivInclusion_iff e' he').1 (isHEquivInclusion_of_isWeakDeformationRetract h),
    fun h => ?_⟩
  obtain ⟨H, hHc, H0, H1, HK⟩ := h1.2 h
  -- then a shrinking of the closed slab
  let sh : I × X → X := fun p => Function.extend Ψ (fun q => Ψ (q.1, (1 - p.1 / 2) * q.2)) id p.2
  have hsh : ∀ t q, sh (t, Ψ q) = Ψ (q.1, (1 - t / 2) * q.2) := fun t q => hΨ.injective.extend_apply _ _ _
  have hshc : ContinuousOn sh (univ ×ˢ range Ψ) := by
    rintro ⟨t, _⟩ ⟨-, q, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hj : IsOpenEmbedding (Prod.map (id : I → I) Ψ) := IsOpenEmbedding.id.prodMap hΨ
    refine (hj.continuousAt_iff (x := (t, q))).1 ?_
    rw [show sh ∘ Prod.map id Ψ = fun p => Ψ (p.2.1, (1 - p.1 / 2) * p.2.2) from funext fun p => hsh p.1 p.2]
    exact (hΨ.continuous.comp (by fun_prop)).continuousAt
  have hr : ∀ x, H (1, x) ∈ range Ψ := fun x => image_subset_range _ _ (H1 x)
  have hp : ∀ a : ℝ, Continuous fun p : I × X => projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - a) := fun a =>
    continuous_projIcc.comp (by fun_prop)
  have hp0 : projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := projIcc_left _
  have hp1 : projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := projIcc_right _
  have hsh0 : ∀ x ∈ range Ψ, sh (0, x) = x := by
    rintro _ ⟨q, rfl⟩
    rw [hsh]; congr 1; exact Prod.ext rfl (by simp)
  refine ⟨fun p => if (p.1 : ℝ) ≤ 1 / 2 then H (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 0), p.2) else
    sh (projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), H (1, p.2)), ?_, fun x => ?_, fun x => ?_, fun t a ha => ?_⟩
  · refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun p hp' => ?_
    · exact hHc.comp ((hp 0).prodMk continuous_snd)
    · exact hshc.comp_continuous ((hp 1).prodMk (hHc.comp (by fun_prop))) fun p => ⟨trivial, hr _⟩
    · rw [hp', show (2 : ℝ) * (1 / 2) - 0 = 1 by norm_num, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, hp0, hp1,
        hsh0 _ (hr _)]
  · have : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [if_pos this]
    rw [show 2 * ((0 : I) : ℝ) - 0 = 0 by simp, hp0, H0]
  · have : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [if_neg this]
    rw [show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, hp1]
    obtain ⟨q, hq, hqx⟩ := H1 x
    rw [← hqx, hsh]
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    have := hq.2
    constructor
    · simp only [Icc.coe_one]; linarith [this.1]
    · simp only [Icc.coe_one]; linarith [this.2]
  · have haK := image_mono (Set.prod_mono subset_rfl Ioo_subset_Icc_self) ha
    simp only [HK _ a haK]
    split_ifs
    · exact ha
    · obtain ⟨q, hq, rfl⟩ := ha
      rw [hsh]
      set τ := projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)
      exact ⟨_, ⟨trivial, hstar' _ ⟨by linarith [τ.2.2], by linarith [τ.2.1]⟩ _ hq.2⟩, rfl⟩

end Slab

/-! ## 4. The slab between two push-offs is in a larger one -/

section Collar

/-- The homeomorphism `s ↦ 2s/(1 + |s|)` of `ℝ` on `]−2, 2[`, that fixes `−1`, `0`, `1`. -/
def bandHomeo : ℝ ≃ₜ Ioo (-2 : ℝ) 2 where
  toFun s := ⟨2 * s / (1 + |s|), abs_lt.1 (by
    have := abs_nonneg s
    rw [abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 + |s|), div_lt_iff₀ (by linarith)]
    linarith)⟩
  invFun t := t / (2 - |(t : ℝ)|)
  left_inv s := by
    have h := abs_nonneg s
    have h1 : 0 < 1 + |s| := by linarith
    simp only [abs_div, abs_mul, abs_two, abs_of_pos h1]
    field_simp
    ring
  right_inv t := by
    refine Subtype.ext ?_
    have h : 0 < 2 - |(t : ℝ)| := by linarith [abs_lt.2 t.2]
    simp only [abs_div, abs_of_pos h]
    field_simp
    ring
  continuous_toFun := Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun s => by
    have := abs_nonneg s; linarith) _
  continuous_invFun := Continuous.div (by fun_prop) (by fun_prop) fun t => by
    linarith [abs_lt.2 t.2]

theorem bandHomeo_zero : (bandHomeo 0 : ℝ) = 0 := by simp [bandHomeo]

theorem abs_bandHomeo (s : ℝ) : |(bandHomeo s : ℝ)| = 2 * |s| / (1 + |s|) := by
  have := abs_nonneg s
  show |2 * s / (1 + |s|)| = _
  rw [abs_div, abs_mul, abs_two, abs_of_pos (by linarith : 0 < 1 + |s|)]

theorem bandHomeo_mem_Icc (s : ℝ) : (bandHomeo s : ℝ) ∈ Icc (-1 : ℝ) 1 ↔ s ∈ Icc (-1 : ℝ) 1 := by
  have := abs_nonneg s
  rw [mem_Icc, mem_Icc, ← abs_le, ← abs_le, abs_bandHomeo, div_le_one (by linarith)]
  constructor <;> intro h <;> linarith

theorem bandHomeo_mem_Ioo (s : ℝ) : (bandHomeo s : ℝ) ∈ Ioo (-1 : ℝ) 1 ↔ s ∈ Ioo (-1 : ℝ) 1 := by
  have := abs_nonneg s
  rw [mem_Ioo, mem_Ioo, ← abs_lt, ← abs_lt, abs_bandHomeo, div_lt_one (by linarith)]
  constructor <;> intro h <;> linarith

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S O : Set M} {b : ℕ → PushBox A O} {r r' : ℕ → ℝ} {φ : M → ℝ} {H H' : M ≃ₜ M}

/-- **The slab between the two push-offs `H'(S)`, `H(S)` is in a larger one**: an open embedding `Ψ` of `S × ℝ`, the
identity on `S × {0}`, takes `S × ]−1, 1[` onto the slab and `S × [−1, 1]` onto a closed set of `M`. Beyond `H(S)` it is
`H` of the coordinates between `S` and `H(S)`; before `H'(S)` it is `H'` of those between `H'(S)` and `S`. -/
theorem exists_larger_slab [T2Space M] (h : IsPushOffSeq A C S b r r' φ H H') (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    ∃ Ψ : S × ℝ → M, IsOpenEmbedding Ψ ∧ (∀ z, Ψ (z, 0) = z) ∧
      Ψ '' (univ ×ˢ Ioo (-1) 1) = C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S) ∧
      IsClosed (Ψ '' (univ ×ˢ Icc (-1) 1)) := by
  have hφ := h.future.continuous_exh
  have hφc := h.future.isCompact_exh
  have hS := h.isClosed
  have hs := h.isSided
  have hsn := h.future.sided
  have hsn' := h.past.sided
  have hne : ∀ {z w : M}, z ∈ S → C.lt ⊤ z w ∨ C.lt ⊤ w z → w ≠ z := by
    rintro z _ hz hw rfl
    exact h.isSided.isAchronal _ hz _ hz (hw.elim id id)
  haveI : WeaklyLocallyCompactSpace M := ⟨fun x => ⟨_, hφc (φ x + 1),
    mem_of_superset (hφ.continuousAt.eventually (gt_mem_nhds (lt_add_one (φ x))))
      fun _ h => le_of_lt (mem_setOf_eq ▸ h)⟩⟩
  obtain ⟨Θ, hc, hinj, hI, hO, e0, e1, e2, hmono, hbd⟩ := exists_slabMap hs hsn hsn' h.future.image_union
    h.future.hasTracks h.past.hasTracks (fun z hz => hne hz (Or.inl (h.lt_top hz)))
    fun z hz => hne hz (Or.inr (h.bot_lt hz))
  set P := C.Iminus ⊤ S
  set F := C.Iplus ⊤ S
  have hQ : H' '' F ∩ H '' P = C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S) := by
    rw [(h.sided_top hA hC).2.1, (h.sided_bot hA hC).2.2]
  have hOo : Θ '' (S ×ˢ Ioo (-1) 1) = H' '' F ∩ H '' P := hO
  -- the closed slab is closed
  let i : S × Icc (-1 : ℝ) 1 → M := fun p => Θ (p.1, p.2)
  have hic : Continuous i := hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, p.2.2⟩
  have hi : IsClosedMap i := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hic, fun Q hQ => ?_⟩).isClosedMap
    obtain ⟨c, hcQ⟩ := (hQ.image hφ).bddAbove
    have hc1 : IsCompact ((Subtype.val ⁻¹' {z | φ z ≤ c + 1} : Set S) ×ˢ (univ : Set (Icc (-1 : ℝ) 1))) :=
      (hS.isClosedEmbedding_subtypeVal.isCompact_preimage (hφc _)).prod isCompact_univ
    refine hc1.of_isClosed_subset (hQ.isClosed.preimage hic) fun p hp => ⟨?_, trivial⟩
    have h1 : φ (i p) ≤ c := hcQ (mem_image_of_mem φ hp)
    have h2 := (abs_le.1 (hbd (p.1, p.2) ⟨p.1.2, p.2.2⟩)).1
    show φ p.1 ≤ c + 1
    simp only [i] at h1 h2
    linarith
  -- the coordinates on `S × ℝ`, constant beyond `±2`
  let T : S × ℝ → M := fun p => Θ (p.1, clip p.2)
  have hTc : Continuous T := by
    have := continuous_clip
    exact hc.comp_continuous (by fun_prop) fun p => ⟨p.1.2, clip_mem _⟩
  have hTe : ∀ z s, s ∈ Icc (-1 : ℝ) 1 → T (z, s) = Θ (z, s) := fun z s hs => by
    show Θ (z, clip s) = _; rw [clip_of_mem hs]
  let J : S × ℝ → M := fun p => if p.2 ≤ 1 then (if -1 ≤ p.2 then T p else H' (T (p.1, p.2 + 1)))
    else H (T (p.1, p.2 - 1))
  have hT0 : ∀ z : S, T (z, 0) = z := fun z => (hTe z 0 (by norm_num)).trans (e0 z z.2)
  have hT1 : ∀ z : S, T (z, 1) = H z := fun z => (hTe z 1 (by norm_num)).trans (e1 z z.2)
  have hT2 : ∀ z : S, T (z, -1) = H' z := fun z => (hTe z (-1) (by norm_num)).trans (e2 z z.2)
  have hJc : Continuous J := by
    refine Continuous.if_le (Continuous.if_le hTc (H'.continuous.comp (hTc.comp (by fun_prop))) continuous_const
      continuous_snd fun p hp => ?_) (H.continuous.comp (hTc.comp (by fun_prop))) continuous_snd continuous_const
      fun p hp => ?_
    · obtain ⟨z, s⟩ := p
      obtain rfl : -1 = s := hp
      show T (z, -1) = H' (T (z, -1 + 1))
      rw [hT2, neg_add_cancel, hT0]
    · obtain ⟨z, s⟩ := p
      obtain rfl : s = 1 := hp
      show (if (-1 : ℝ) ≤ 1 then T (z, 1) else _) = H (T (z, 1 - 1))
      rw [if_pos (by norm_num), hT1, sub_self, hT0]
  have hJm : ∀ z s, s ∈ Icc (-1 : ℝ) 1 → J (z, s) = Θ (z, s) := fun z s hs => by
    rw [← hTe z s hs]; show (if s ≤ 1 then (if -1 ≤ s then _ else _) else _) = _
    rw [if_pos hs.2, if_pos hs.1]
  have hJp : ∀ (z : S) s, s ∈ Icc (1 : ℝ) 2 → J (z, s) = H (Θ (z, s - 1)) := fun z s hs => by
    rcases hs.1.eq_or_lt with rfl | h1
    · rw [hJm z 1 (by norm_num), sub_self, e0 z z.2, e1 z z.2]
    · rw [← hTe z (s - 1) ⟨by linarith, by linarith [hs.2]⟩]
      show (if s ≤ 1 then _ else _) = _
      rw [if_neg (not_le.2 h1)]
  have hJn : ∀ (z : S) s, s ∈ Icc (-2 : ℝ) (-1) → J (z, s) = H' (Θ (z, s + 1)) := fun z s hs => by
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [hJm z (-1) (by norm_num), neg_add_cancel, e0 z z.2, e2 z z.2]
    · rw [← hTe z (s + 1) ⟨by linarith [hs.1], by linarith⟩]
      show (if s ≤ 1 then (if -1 ≤ s then _ else _) else _) = _
      rw [if_pos (by linarith), if_neg (not_le.2 h1)]
  -- where the pieces are
  have hF : ∀ (z : S) s, s ∈ Ioc (0 : ℝ) 1 → Θ (z, s) ∈ F := fun z s hs' =>
    hs.mem_future_of_lt (a := Θ (z, 0)) (hmono z z.2 0 s (by norm_num) hs'.1 hs'.2) (Or.inl (by rw [e0 z z.2]; exact z.2))
  have hP : ∀ (z : S) s, s ∈ Ico (-1 : ℝ) 0 → Θ (z, s) ∈ P := fun z s hs' =>
    hs.mem_past_of_lt (b := Θ (z, 0)) (hmono z z.2 s 0 hs'.1 hs'.2 (by norm_num)) (Or.inl (by rw [e0 z z.2]; exact z.2))
  have aF : H '' F ⊆ F := h.future.image_future_subset
  have aP : H' '' P ⊆ P := h.past.image_future_subset
  have hmid : ∀ (z : S) s, s ∈ Icc (-1 : ℝ) 1 → Θ (z, s) ∉ H '' F ∧ Θ (z, s) ∉ H' '' P := fun z s hs' => by
    have : Θ (z, s) ∈ IsPushChain.region S P F H ∪ IsPushChain.region S F P H' := hI ▸ ⟨(z, s), ⟨z.2, hs'⟩, rfl⟩
    rcases this with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · refine ⟨fun hf => a2.elim (disjoint_right.1 hsn.disjoint_future hf)
        (disjoint_right.1 hsn.disjoint hf), fun hf => a1.elim (disjoint_left.1 hs.disjoint_past (aP hf))
        (disjoint_left.1 hs.disjoint (aP hf))⟩
    · refine ⟨fun hf => a1.elim (disjoint_right.1 hs.disjoint_future (aF hf))
        (disjoint_right.1 hs.disjoint (aF hf)), fun hf => a2.elim (disjoint_right.1 hsn'.disjoint_future hf)
        (disjoint_right.1 hsn'.disjoint hf)⟩
  have hJF : ∀ (z : S) s, s ∈ Ioc (1 : ℝ) 2 → J (z, s) ∈ H '' F := fun z s hs' => by
    rw [hJp z s ⟨hs'.1.le, hs'.2⟩]
    exact ⟨_, hF z _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩
  have hJP : ∀ (z : S) s, s ∈ Ico (-2 : ℝ) (-1) → J (z, s) ∈ H' '' P := fun z s hs' => by
    rw [hJn z s ⟨hs'.1, hs'.2.le⟩]
    exact ⟨_, hP z _ ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩
  have hΘ : ∀ {z z' : S} {s s' : ℝ}, s ∈ Icc (-1 : ℝ) 1 → s' ∈ Icc (-1 : ℝ) 1 → Θ (z, s) = Θ (z', s') →
      z = z' ∧ s = s' := fun {z z' s s'} h1 h2 h3 => by
    have := @hinj ((z : M), s) ⟨z.2, h1⟩ ((z' : M), s') ⟨z'.2, h2⟩ h3
    exact ⟨Subtype.ext (congrArg Prod.fst this), congrArg Prod.snd this⟩
  have hJinj : ∀ p ∈ (univ : Set S) ×ˢ Icc (-2 : ℝ) 2, ∀ p' ∈ (univ : Set S) ×ˢ Icc (-2 : ℝ) 2, J p = J p' →
      p = p' := by
    rintro ⟨z, s⟩ ⟨-, hs1⟩ ⟨z', s'⟩ ⟨-, hs2⟩ he
    simp only at hs1 hs2
    have tri : ∀ t ∈ Icc (-2 : ℝ) 2, t ∈ Ico (-2 : ℝ) (-1) ∨ t ∈ Icc (-1 : ℝ) 1 ∨ t ∈ Ioc (1 : ℝ) 2 := fun t ht => by
      rcases lt_or_ge t (-1) with h1 | h1
      · exact Or.inl ⟨ht.1, h1⟩
      · rcases le_or_gt t 1 with h2 | h2
        exacts [Or.inr (Or.inl ⟨h1, h2⟩), Or.inr (Or.inr ⟨h2, ht.2⟩)]
    have d1 : ∀ {w}, w ∈ H '' F → w ∉ H' '' P := fun h1 h2 => disjoint_left.1 hs.disjoint (aP h2) (aF h1)
    rcases tri s hs1 with a | a | a <;> rcases tri s' hs2 with a' | a' | a'
    · rw [hJn z s ⟨a.1, a.2.le⟩, hJn z' s' ⟨a'.1, a'.2.le⟩] at he
      obtain ⟨h1, h2⟩ := hΘ ⟨by linarith [a.1], by linarith [a.2]⟩ ⟨by linarith [a'.1], by linarith [a'.2]⟩
        (H'.injective he)
      exact Prod.ext h1 (by simp only; linarith)
    · exact absurd (he ▸ hJP z s a) (by rw [hJm z' s' a']; exact (hmid z' s' a').2)
    · exact absurd (he ▸ hJP z s a) (d1 (hJF z' s' a'))
    · exact absurd (he.symm ▸ hJP z' s' a') (by rw [hJm z s a]; exact (hmid z s a).2)
    · rw [hJm z s a, hJm z' s' a'] at he
      obtain ⟨h1, h2⟩ := hΘ a a' he
      exact Prod.ext h1 h2
    · exact absurd (he.symm ▸ hJF z' s' a') (by rw [hJm z s a]; exact (hmid z s a).1)
    · exact absurd (he.symm ▸ hJP z' s' a') (d1 (hJF z s a))
    · exact absurd (he ▸ hJF z s a) (by rw [hJm z' s' a']; exact (hmid z' s' a').1)
    · rw [hJp z s ⟨a.1.le, a.2⟩, hJp z' s' ⟨a'.1.le, a'.2⟩] at he
      obtain ⟨h1, h2⟩ := hΘ ⟨by linarith [a.1], by linarith [a.2]⟩ ⟨by linarith [a'.1], by linarith [a'.2]⟩
        (H.injective he)
      exact Prod.ext h1 (by simp only; linarith)
  -- a closed embedding of `S × [−2, 2]`
  let j : S × Icc (-2 : ℝ) 2 → M := fun p => J (p.1, p.2)
  have hjc : Continuous j := hJc.comp (by fun_prop)
  have hj : IsClosedEmbedding j := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hjc (fun p p' he => ?_) fun B hB => ?_
    · have := hJinj (p.1, p.2) ⟨trivial, p.2.2⟩ (p'.1, p'.2) ⟨trivial, p'.2.2⟩ he
      simp only [Prod.mk.injEq] at this
      exact Prod.ext this.1 (Subtype.ext this.2)
    · let a₀ : S × Icc (-1 : ℝ) 1 → S × Icc (-2 : ℝ) 2 := fun p =>
        (p.1, ⟨p.2, by linarith [p.2.2.1], by linarith [p.2.2.2]⟩)
      let a₁ : S × Icc (-1 : ℝ) 1 → S × Icc (-2 : ℝ) 2 := fun p =>
        (p.1, ⟨max (p.2 : ℝ) 0 + 1, by linarith [le_max_right (p.2 : ℝ) 0],
          by linarith [max_le p.2.2.2 (zero_le_one (α := ℝ))]⟩)
      let a₂ : S × Icc (-1 : ℝ) 1 → S × Icc (-2 : ℝ) 2 := fun p =>
        (p.1, ⟨min (p.2 : ℝ) 0 - 1, by linarith [le_min p.2.2.1 (by norm_num : (-1 : ℝ) ≤ 0)],
          by linarith [min_le_right (p.2 : ℝ) 0]⟩)
      have k₀ : Continuous a₀ := by fun_prop
      have k₁ : Continuous a₁ := by fun_prop
      have k₂ : Continuous a₂ := by fun_prop
      have hB1 : IsClosed (H '' (i '' (a₁ ⁻¹' B ∩ {p | 0 ≤ (p.2 : ℝ)}))) := H.isClosed_image.2
        (hi _ ((hB.preimage k₁).inter (isClosed_le continuous_const (by fun_prop))))
      have hB2 : IsClosed (H' '' (i '' (a₂ ⁻¹' B ∩ {p | (p.2 : ℝ) ≤ 0}))) := H'.isClosed_image.2
        (hi _ ((hB.preimage k₂).inter (isClosed_le (by fun_prop) continuous_const)))
      convert ((hi _ (hB.preimage k₀)).union hB1).union hB2 using 1
      have v₁ : ∀ p : S × Icc (-1 : ℝ) 1, 0 ≤ (p.2 : ℝ) → j (a₁ p) = H (i p) := fun p hp => by
        show J (p.1, max (p.2 : ℝ) 0 + 1) = _
        rw [max_eq_left hp, hJp _ _ ⟨by linarith, by linarith [p.2.2.2]⟩, add_sub_cancel_right]
      have v₂ : ∀ p : S × Icc (-1 : ℝ) 1, (p.2 : ℝ) ≤ 0 → j (a₂ p) = H' (i p) := fun p hp => by
        show J (p.1, min (p.2 : ℝ) 0 - 1) = _
        rw [min_eq_left hp, hJn _ _ ⟨by linarith [p.2.2.1], by linarith⟩, sub_add_cancel]
      apply Subset.antisymm
      · rintro _ ⟨⟨z, s, hs'⟩, hp, rfl⟩
        rcases lt_or_ge s (-1) with h1 | h1
        · have h0 : s + 1 ≤ 0 := by linarith
          have e : a₂ (z, ⟨s + 1, by linarith [hs'.1], by linarith⟩) = (z, ⟨s, hs'⟩) :=
            Prod.ext rfl (Subtype.ext (by simp only [a₂]; rw [min_eq_left h0]; ring))
          refine Or.inr ⟨_, ⟨(z, ⟨s + 1, by linarith [hs'.1], by linarith⟩), ⟨by rw [mem_preimage, e]; exact hp, h0⟩,
            rfl⟩, ?_⟩
          rw [← v₂ _ h0, e]
        · rcases le_or_gt s 1 with h2 | h2
          · exact Or.inl (Or.inl ⟨(z, ⟨s, h1, h2⟩), hp, (hJm z s ⟨h1, h2⟩).symm⟩)
          · have h0 : 0 ≤ s - 1 := by linarith
            have e : a₁ (z, ⟨s - 1, by linarith, by linarith [hs'.2]⟩) = (z, ⟨s, hs'⟩) :=
              Prod.ext rfl (Subtype.ext (by simp only [a₁]; rw [max_eq_left h0]; ring))
            refine Or.inl (Or.inr ⟨_, ⟨(z, ⟨s - 1, by linarith, by linarith [hs'.2]⟩),
              ⟨by rw [mem_preimage, e]; exact hp, h0⟩, rfl⟩, ?_⟩)
            rw [← v₁ _ h0, e]
      · rintro w ((⟨p, hp, rfl⟩ | ⟨_, ⟨p, ⟨hp, h0⟩, rfl⟩, rfl⟩) | ⟨_, ⟨p, ⟨hp, h0⟩, rfl⟩, rfl⟩)
        · exact ⟨_, hp, hJm _ _ p.2.2⟩
        · exact ⟨_, hp, v₁ p h0⟩
        · exact ⟨_, hp, v₂ p h0⟩
  -- the image of `S × ]−2, 2[` is open
  have hopen : IsOpen (J '' (univ ×ˢ Ioo (-2 : ℝ) 2)) := by
    set Q := H' '' F ∩ H '' P with hQd
    have hQo : IsOpen Q := hsn'.isOpen_past.inter hsn.isOpen_past
    have m0 : Q ⊆ J '' (univ ×ˢ Ioo (-2 : ℝ) 2) := by
      rw [← hOo]
      rintro _ ⟨⟨z, s⟩, ⟨hz, hs'⟩, rfl⟩
      exact ⟨(⟨z, hz⟩, s), ⟨trivial, by linarith [hs'.1], by linarith [hs'.2]⟩, hJm ⟨z, hz⟩ s ⟨hs'.1.le, hs'.2.le⟩⟩
    have m1 : H '' Q ⊆ J '' (univ ×ˢ Ioo (-2 : ℝ) 2) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hy
      rw [← hOo] at hy'
      obtain ⟨⟨z, s⟩, ⟨hz, hs'⟩, rfl⟩ := hy'
      rcases lt_or_ge s 0 with h1 | h1
      · refine m0 ⟨?_, ⟨_, hP ⟨z, hz⟩ s ⟨hs'.1.le, h1⟩, rfl⟩⟩
        have hle := h.future.le_limit 0 (Θ (z, s))
        rw [stack_zero] at hle
        rcases hsn'.past _ _ hle (Or.inr hy.1) with e | e
        · rw [e]; exact hy.1
        · exact e
      · refine ⟨(⟨z, hz⟩, s + 1), ⟨trivial, by linarith, by linarith [hs'.2]⟩, ?_⟩
        rw [hJp ⟨z, hz⟩ (s + 1) ⟨by linarith, by linarith [hs'.2]⟩, add_sub_cancel_right]
    have m2 : H' '' Q ⊆ J '' (univ ×ˢ Ioo (-2 : ℝ) 2) := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := hy
      rw [← hOo] at hy'
      obtain ⟨⟨z, s⟩, ⟨hz, hs'⟩, rfl⟩ := hy'
      rcases lt_or_ge 0 s with h1 | h1
      · refine m0 ⟨⟨_, hF ⟨z, hz⟩ s ⟨h1, hs'.2.le⟩, rfl⟩, ?_⟩
        have hle := h.past.le_limit 0 (Θ (z, s))
        rw [stack_zero] at hle
        rcases hsn.past _ _ hle (Or.inr hy.2) with e | e
        · rw [e]; exact hy.2
        · exact e
      · refine ⟨(⟨z, hz⟩, s - 1), ⟨trivial, by linarith [hs'.1], by linarith⟩, ?_⟩
        rw [hJn ⟨z, hz⟩ (s - 1) ⟨by linarith [hs'.1], by linarith⟩, sub_add_cancel]
    have : J '' (univ ×ˢ Ioo (-2 : ℝ) 2) = Q ∪ H '' Q ∪ H' '' Q := by
      refine Subset.antisymm ?_ (union_subset (union_subset m0 m1) m2)
      rintro _ ⟨⟨z, s⟩, ⟨-, hs'⟩, rfl⟩
      have q : ∀ t ∈ Ioo (-1 : ℝ) 1, Θ (z, t) ∈ Q := fun t ht => hOo ▸ ⟨(z, t), ⟨z.2, ht⟩, rfl⟩
      rcases le_or_gt s (-1) with h1 | h1
      · rw [hJn z s ⟨hs'.1.le, h1⟩]
        exact Or.inr ⟨_, q _ ⟨by linarith [hs'.1], by linarith⟩, rfl⟩
      · rcases lt_or_ge s 1 with h2 | h2
        · rw [hJm z s ⟨h1.le, h2.le⟩]; exact Or.inl (Or.inl (q s ⟨h1, h2⟩))
        · rw [hJp z s ⟨h2, hs'.2.le⟩]
          exact Or.inl (Or.inr ⟨_, q _ ⟨by linarith, by linarith [hs'.2]⟩, rfl⟩)
    rw [this]
    exact (hQo.union (H.isOpen_image.2 hQo)).union (H'.isOpen_image.2 hQo)
  -- conclusion
  let c : S × ℝ → S × Icc (-2 : ℝ) 2 := Prod.map id (inclusion Ioo_subset_Icc_self ∘ bandHomeo)
  have hcE : IsEmbedding c := IsEmbedding.id.prodMap
    ((IsEmbedding.inclusion Ioo_subset_Icc_self).comp bandHomeo.isEmbedding)
  have himg : ∀ B B' : Set ℝ, (∀ s : ℝ, (bandHomeo s : ℝ) ∈ B' ↔ s ∈ B) → B' ⊆ Ioo (-2 : ℝ) 2 →
      (j ∘ c) '' (univ ×ˢ B) = J '' (univ ×ˢ B') := fun B B' hBB hB' => by
    ext w
    constructor
    · rintro ⟨⟨z, s⟩, ⟨-, hs'⟩, rfl⟩
      exact ⟨(z, bandHomeo s), ⟨trivial, (hBB s).2 hs'⟩, rfl⟩
    · rintro ⟨⟨z, s⟩, ⟨-, hs'⟩, rfl⟩
      have e : (bandHomeo (bandHomeo.symm ⟨s, hB' hs'⟩) : ℝ) = s := by rw [bandHomeo.apply_symm_apply]
      refine ⟨(z, bandHomeo.symm ⟨s, hB' hs'⟩), ⟨trivial, (hBB _).1 (by rw [e]; exact hs')⟩, ?_⟩
      show J (z, (bandHomeo (bandHomeo.symm ⟨s, hB' hs'⟩) : ℝ)) = _
      rw [e]
  refine ⟨j ∘ c, ⟨hj.isEmbedding.comp hcE, ?_⟩, fun z => ?_, ?_, ?_⟩
  · rw [← image_univ, ← univ_prod_univ, himg univ (Ioo (-2) 2) (fun s => ⟨fun _ => trivial, fun _ => (bandHomeo s).2⟩)
      subset_rfl]
    exact hopen
  · show J (z, (bandHomeo 0 : ℝ)) = z
    rw [bandHomeo_zero, hJm z 0 (by norm_num), e0 z z.2]
  · rw [himg _ _ bandHomeo_mem_Ioo (Ioo_subset_Ioo (by norm_num) (by norm_num)), ← hQ, ← hOo]
    ext w
    constructor
    · rintro ⟨⟨z, s⟩, ⟨-, hs'⟩, rfl⟩
      exact ⟨(z, s), ⟨z.2, hs'⟩, (hJm z s ⟨hs'.1.le, hs'.2.le⟩).symm⟩
    · rintro ⟨⟨z, s⟩, ⟨hz, hs'⟩, rfl⟩
      exact ⟨(⟨z, hz⟩, s), ⟨trivial, hs'⟩, hJm ⟨z, hz⟩ s ⟨hs'.1.le, hs'.2.le⟩⟩
  · rw [himg _ _ bandHomeo_mem_Icc fun s hs' => ⟨by linarith [hs'.1], by linarith [hs'.2]⟩]
    convert hi.isClosed_range using 1
    ext w
    constructor
    · rintro ⟨⟨z, s⟩, ⟨-, hs'⟩, rfl⟩
      exact ⟨(z, ⟨s, hs'⟩), (hJm z s hs').symm⟩
    · rintro ⟨⟨z, s⟩, rfl⟩
      exact ⟨(z, s), ⟨trivial, s.2⟩, hJm z s s.2⟩

/-- **The slab between two push-offs, in the space where they are**: `M` normal, `A` a particle structure, `H'(S)`,
`H(S)` two push-offs of `S`. The closure of the slab is a strong deformation retract of `M`, and the slab a weak one,
if and only if `S → M` is a homotopy equivalence. -/
theorem slab_iff_of_isPushOffSeq [T2Space M] [NormalSpace M] (h : IsPushOffSeq A C S b r r' φ H H')
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    (IsStrongDeformationRetract (closure (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S))) ↔ IsHEquivInclusion S) ∧
      (IsWeakDeformationRetract (C.Iplus ⊤ (H' '' S) ∩ C.Iminus ⊤ (H '' S)) ↔ IsHEquivInclusion S) := by
  obtain ⟨Ψ, h1, h2, h3, h4⟩ := exists_larger_slab h hA hC
  rw [← h3]
  exact slab_iff h1 h2 h4

end Collar

/-! ## 5. The second sentence of the remark, for an acausal slice -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {S₀ O N : Set M} {p : M}

/-- The slab about a smooth `S₀` whose sides fill `M`, with a cylindrical neighbourhood of `p`, inside a larger one. -/
theorem exists_slab_with_collar [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S₀ (C.Iminus ⊤ S₀) (C.Iplus ⊤ S₀))
    (hu : C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀ = univ) (hS : IsSmoothSpacelikeSurface A S₀)
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧
      IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧
      closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧ HasRegion C (S₀ ∪ C.Iplus ⊤ S₀) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      HasRegion C.dual (S₀ ∪ C.Iminus ⊤ S₀) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧
      ∃ Ψ : S₀ × ℝ → M, IsOpenEmbedding Ψ ∧ (∀ z, Ψ (z, 0) = z) ∧
        Ψ '' (univ ×ˢ Ioo (-1) 1) = C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp ∧ IsClosed (Ψ '' (univ ×ˢ Icc (-1) 1)) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hSs := (isSmoothSpacelikeSurface_iff.1 hS).1
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs hp (hO.mem_nhds (hSO hp))
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOffSeq_smooth hA hC hS hs.isAcausal
    hs.isAchronal hO hSO (by rw [hu]; exact subset_univ _) b₀ hp hpV hSK
  have HB := b₀.isPushBox
  have hpe := HB.core_subset (HB.nhd_subset hpV).1
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, -, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe hp hg hN
  obtain ⟨hsz, hsub⟩ := hsize _ (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨s, s', J, J', -, -, -, hP, hsm, hgr⟩ := hall _ (lt_min hε₀ hε₁) (min_le_left _ _) (fun _ => 1)
    fun _ => one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ (min ε₀ ε₁) (J' '' S₀) (J '' S₀) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP hgr
  have hiso := HB.isStaticChart.iso C hC
  obtain ⟨k1, k2, k3⟩ := isCylindrical_chartTube (causallyArcConnected hC) hiso hpe hpol hp hs hg hSS hsz
  have hsl := isSmoothSlab_of_isPushOffSeq hA hC hSO hP hsm
  obtain ⟨r1, r2⟩ := hasRegion_of_slab hs hu hs hu
    (fun z hz => hSO (hs.mem_inter hz.1 hz.2)) (fun z hz => hSO (hs.mem_inter hz.2 hz.1)) hsl
  exact ⟨_, _, _, hsub, isSlabFor_of_slab hsl hSS hT k1 (k2.1.trans k2.2.symm) (k3.1.trans k3.2.symm)
    (chartTube_subset_slab hiso hpe hp hg hSS hsz), hsm.2, hsm.1, hsl.closure_subset, r1, r2, hsl.mid_subset,
    exists_larger_slab hP hA hC⟩

/-- **The second sentence of the remark for an acausal slice** (l.3038, in the form of DEC-291). `M` regular Hausdorff,
second countable; `A` any singular structure at κ = −1, `C` its Causality of record; `S₀ ≃ₜ T` a space-like surface of
record, `C^∞` off the lines, acausal, its points regular or on particles, not asked to be a Cauchy surface; `p ∈ S₀`,
`N` a neighbourhood of `p`, `O ⊇ S₀` open. There are a cylindrical `U ⊆ N` and the slab `M'` between its slices, with
`S₀ ⊆ M'`, `closure M' ⊆ O`, such that `closure M'` is a strong deformation retract of `M`, and `M'` a weak one, **if
and only if the inclusion `S₀ → M` is a homotopy equivalence**. -/
theorem itemize_spacelike_slice_through_iff [T3Space M] [SecondCountableTopology M]
    (hC : C.toPrecausality = A.precausality) (hS : IsSmoothSpacelikeSurface A S₀) (hac : C.IsAcausal S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O)
    (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧ IsSmoothSpacelikeSurface A Sm ∧
      IsSmoothSpacelikeSurface A Sp ∧ S₀ ⊆ M' ∧ closure M' ⊆ O ∧
      (IsStrongDeformationRetract (closure M') ↔ IsHEquivInclusion S₀) ∧
      (IsWeakDeformationRetract M' ↔ IsHEquivInclusion S₀) := by
  have hSs := (isSmoothSpacelikeSurface_iff.1 hS).1
  have hcl : IsClosed S₀ := hSs.1
  obtain ⟨W, hpW, O₁, hO₁, hSO₁, hOW, -, hA', hC', hs, hu, hT', key⟩ :=
    exists_reduction hC hcl hSs.2.1 hac hreg hT hp hO hSO
  have hSW : S₀ ⊆ W := hSO₁.trans (subset_closure.trans hOW)
  obtain ⟨U, Sm, Sp, h1, h2, h3, h4, h5, h6, h7, h8, Ψ, hΨ, hΨ0, hΨo, hΨc⟩ := exists_slab_with_collar hA' hC' hs hu
    (isSmoothSpacelikeSurface_restrict hSW hS ⟨⟨p, hpW⟩⟩) hT' (p := ⟨p, hpW⟩) hp
    (hO₁.preimage continuous_subtype_val) (fun z hz => hSO₁ hz)
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN))
  obtain ⟨k1, k2, k3, k4, -⟩ := key h2 h3 h4 h5 h6 h7
  -- the coordinates in `M`
  let E : S₀ ≃ₜ (Subtype.val ⁻¹' S₀ : Set W) :=
    { toFun := fun z => ⟨⟨z, hSW z.2⟩, z.2⟩
      invFun := fun z => ⟨z, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let Φ : S₀ × ℝ → M := fun q => (Ψ (E q.1, q.2) : M)
  have hΦ : IsOpenEmbedding Φ := W.isOpen.isOpenEmbedding_subtypeVal.comp
    (hΨ.comp (E.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have himg : ∀ J : Set ℝ, Φ '' (univ ×ˢ J) = Subtype.val '' (Ψ '' (univ ×ˢ J)) := fun J => by
    ext w
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨_, ⟨(E q.1, q.2), ⟨trivial, hq.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨(E.symm q.1, q.2), ⟨trivial, hq.2⟩, rfl⟩
  have hcl' : IsClosed (Φ '' (univ ×ˢ Icc (-1) 1)) := by
    rw [himg]
    refine isClosed_image_val hOW hΨc ?_
    rw [← closure_band hΨ.continuous hΨc, hΨo]; exact h5
  obtain ⟨r1, r2⟩ := slab_iff hΦ (fun z => congrArg Subtype.val (hΨ0 (E z))) hcl'
  rw [himg, hΨo] at r1 r2
  exact ⟨_, _, _, _, image_subset_iff.2 h1, k1, k2, k3, fun z hz => ⟨⟨z, hSW hz⟩, h8 hz, rfl⟩, k4, r1, r2⟩

/-- **The same for a particle structure**, `M` Hausdorff and second countable. -/
theorem itemize_spacelike_slice_through_iff_of_isParticleStructure [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hS : IsSmoothSpacelikeSurface A S₀)
    (hac : C.IsAcausal S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧ IsSmoothSpacelikeSurface A Sm ∧
      IsSmoothSpacelikeSurface A Sp ∧ S₀ ⊆ M' ∧ closure M' ⊆ O ∧
      (IsStrongDeformationRetract (closure M') ↔ IsHEquivInclusion S₀) ∧
      (IsWeakDeformationRetract M' ↔ IsHEquivInclusion S₀) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact itemize_spacelike_slice_through_iff hC hS hac (fun x _ => hA x) hT hp hO hSO hN

end Main

/-! ## 6. A Cauchy surface is such a slice -/

section Cauchy

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S₀ : Set M}

/-- **A Cauchy surface is a strong deformation retract of `M`**, so its inclusion is a homotopy equivalence: `A` a
particle structure, `S₀` achronal and met by every inextensible curve, smooth or not. -/
theorem isStrongDeformationRetract_of_isCauchySurface [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S₀)
    (hCS : C.IsCauchySurface S₀) : IsStrongDeformationRetract S₀ := by
  obtain ⟨u0, h0, -⟩ := sides_and_graph hA hC hach hCS
  obtain ⟨⟨Ψ, k0⟩, Φ, k0'⟩ := exists_clocks (locStatic_of_particle hA hC).isPushable h0 hCS
  obtain ⟨K, cK, K0, K1, Kf, -, -⟩ := exists_retraction h0 u0 k0
  obtain ⟨L, cL, L0, L1, Lf, -, Ls⟩ := exists_retraction h0.dual
    (by rw [← u0]; ext; simp only [mem_union]; tauto) k0'
  refine ⟨fun q => L (q.1, K q), cL.comp (continuous_fst.prodMk cK), fun z => by
    simp only [K0, L0], fun z => ?_, fun u z hz => by simp only [Kf u z (Or.inl hz), Lf u z (Or.inl hz)]⟩
  by_cases h : K (1, z) ∈ S₀ ∪ C.Iminus ⊤ S₀
  · simp only [Lf 1 _ h]
    exact h0.mem_inter (K1 z) h
  · have h' : K (1, z) ∈ C.Iplus ⊤ S₀ ∪ S₀ := by rw [union_comm]; exact K1 z
    have := Ls 1 _ h'
    exact h0.mem_inter (by rwa [union_comm] at this) (L1 _)

end Cauchy

/-! ## 7. The punctured plane is not contractible -/

section Punctured

/-- **`ℂ ∖ {0}` is not contractible**: there is no continuous logarithm on it. -/
theorem punctured_contractible_false (h : ContractibleSpace {z : ℂ // z ≠ 0}) : False := by
  haveI : SimplyConnectedSpace {z : ℂ // z ≠ 0} := SimplyConnectedSpace.ofContractible _
  haveI : LocPathConnectedSpace {z : ℂ // z ≠ 0} := (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).locPathConnectedSpace
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (⟨Subtype.val, continuous_subtype_val⟩ : C({z : ℂ // z ≠ 0}, ℂ)) (a₀ := ⟨1, one_ne_zero⟩) (e₀ := 0)
    (by simp) (fun z => z.2)
  have hL' : ∀ z : {z : ℂ // z ≠ 0}, Complex.exp (L z) = z := fun z => congrFun hL z
  let c : ℝ → {z : ℂ // z ≠ 0} := fun t => ⟨Complex.exp (t * Complex.I), Complex.exp_ne_zero _⟩
  have hc : Continuous c := by fun_prop
  have key : (fun t : ℝ => L (c t)) = fun t : ℝ => L (c 0) + t * Complex.I := by
    refine Complex.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => Subtype.ext ?_) 0
      (by simp)
    show Complex.exp (L (c t)) = Complex.exp (L (c 0) + t * Complex.I)
    rw [Complex.exp_add, hL', hL']; simp [c]
  have h1 := congrFun key (2 * Real.pi)
  have h2 : c (2 * Real.pi) = c 0 := Subtype.ext (by simp [c])
  simp only [h2] at h1
  have h3 : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 0 := by linear_combination -h1
  simp [Real.pi_ne_zero] at h3

end Punctured

/-! ## 8. A slice `S₀ ≃ S` in `M ≃ S × ℝ`, `S` the annulus, that is not a homotopy equivalence -/

section Example

open HypPlaneCone

/-- The positive root of `ρ² − vρ − d = 0`. -/
def posRoot (v d : ℝ) : ℝ := (v + √(v ^ 2 + 4 * d)) / 2

theorem posRoot_pos {v d : ℝ} (hd : 0 ≤ d) (h : 0 < v ∨ 0 < d) : 0 < posRoot v d := by
  have hs : v ^ 2 ≤ v ^ 2 + 4 * d := by linarith
  rcases h with h | h
  · have := Real.sqrt_nonneg (v ^ 2 + 4 * d)
    unfold posRoot; linarith
  · have h1 : |v| < √(v ^ 2 + 4 * d) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
    unfold posRoot; linarith [neg_abs_le v]

theorem posRoot_spec {v d : ℝ} (hd : 0 ≤ d) (h : 0 < v ∨ 0 < d) : posRoot v d - d / posRoot v d = v := by
  have h0 := posRoot_pos hd h
  have h1 : posRoot v d ^ 2 - v * posRoot v d - d = 0 := by
    have := Real.sq_sqrt (add_nonneg (sq_nonneg v) (by linarith) : 0 ≤ v ^ 2 + 4 * d)
    unfold posRoot; linear_combination (1 / 4) * this
  field_simp
  linear_combination h1

theorem posRoot_eq {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) : posRoot (ρ - d / ρ) d = ρ := by
  have h0 : 0 ≤ d / ρ := by positivity
  have h1 : (ρ - d / ρ) ^ 2 + 4 * d = (ρ + d / ρ) ^ 2 := by field_simp; ring
  rw [posRoot, h1, Real.sqrt_sq (by linarith)]; ring

theorem continuous_posRoot : Continuous fun p : ℝ × ℝ => posRoot p.1 p.2 := by unfold posRoot; fun_prop

variable {θ : ℝ} [Fact (0 < θ)]

/-- The coordinate of `HypPlaneCone θ` in `ℂ`, with `b` at `0`. -/
def centred (b : HypPlaneCone θ) : HypPlaneCone θ ≃ₜ ℂ := polarHomeo.trans (Homeomorph.subRight (polarHomeo b))

theorem centred_eq_zero {b x : HypPlaneCone θ} : centred b x = 0 ↔ x = b := by
  rw [show centred b x = polarHomeo x - polarHomeo b from rfl, sub_eq_zero, polarHomeo.injective.eq_iff]

/-- **The well**: `ℝ × HypPlaneCone θ` less the half-line (the chimney) `{(s, b) | 1 ≤ s}` and less the line (the wire)
`{(−2 d(x, b), x) | Im (centred b x) = 0}`, a closed line over a line of the cone through `b`. -/
def wellOpens (b : HypPlaneCone θ) : Opens (ℝ × HypPlaneCone θ) :=
  cutOpens b ⊓ ⟨{z | ¬ (z.1 = -2 * dist z.2 b ∧ (centred b z.2).im = 0)}, by
    have h1 : IsClosed {z : ℝ × HypPlaneCone θ | z.1 = -2 * dist z.2 b} := isClosed_eq (by fun_prop) (by fun_prop)
    have h2 : IsClosed {z : ℝ × HypPlaneCone θ | (centred b z.2).im = 0} := isClosed_eq
      (Complex.continuous_im.comp ((centred b).continuous.comp continuous_snd)) continuous_const
    exact (h1.inter h2).isOpen_compl⟩

theorem mem_wellOpens {b : HypPlaneCone θ} {z : ℝ × HypPlaneCone θ} :
    z ∈ wellOpens b ↔ (z.1 < 1 ∨ z.2 ≠ b) ∧ ¬ (z.1 = -2 * dist z.2 b ∧ (centred b z.2).im = 0) := Iff.rfl

/-- Above the wire only the chimney matters. -/
theorem mem_wellOpens_of_lt {b : HypPlaneCone θ} {z : ℝ × HypPlaneCone θ} (h1 : z.1 < 1 ∨ z.2 ≠ b)
    (h2 : -2 * dist z.2 b < z.1) : z ∈ wellOpens b := ⟨h1, fun h => absurd h.1 h2.ne'⟩

/-- **The well is homeomorphic to `(ℂ ∖ {0}) × ℝ`**, that is to annulus `× ℝ`. -/
def wellHomeo (b : HypPlaneCone θ) : wellOpens b ≃ₜ {z : ℂ // z ≠ 0} × ℝ := by
  let g : HypPlaneCone θ → ℝ := fun x => Real.log (posRoot (1 + 2 * dist x b) (dist x b))
  let ρ : ℂ × ℝ → HypPlaneCone θ → ℝ := fun z x => Real.exp (z.1.re + g x)
  let x : ℂ × ℝ → HypPlaneCone θ := fun z => (centred b).symm (z.2 + z.1.im * Complex.I)
  have hv : ∀ z : wellOpens b, 0 < 1 - (z : ℝ × HypPlaneCone θ).1 ∨ 0 < dist (z : ℝ × HypPlaneCone θ).2 b := fun z =>
    z.2.1.imp (fun h => by linarith) dist_pos.2
  have hpos : ∀ y : HypPlaneCone θ, 0 < posRoot (1 + 2 * dist y b) (dist y b) := fun y =>
    posRoot_pos dist_nonneg (Or.inl (by linarith [dist_nonneg (x := y) (y := b)]))
  have hg : Continuous g := Continuous.log (continuous_posRoot.comp
    (f := fun x : HypPlaneCone θ => (1 + 2 * dist x b, dist x b)) (by fun_prop)) fun y => (hpos y).ne'
  have hx : ∀ z, centred b (x z) = z.2 + z.1.im * Complex.I := fun z => (centred b).apply_symm_apply _
  have hxi : ∀ z, (centred b (x z)).im = z.1.im := fun z => by rw [hx]; simp
  have hxr : ∀ z, (centred b (x z)).re = z.2 := fun z => by rw [hx]; simp
  have hrt : ∀ y : HypPlaneCone θ, ∀ r > 0, posRoot (r - dist y b / r) (dist y b) = r := fun y r hr =>
    posRoot_eq hr dist_nonneg
  let tw : wellOpens b → ℂ := fun z =>
    ⟨Real.log (posRoot (1 - (z : ℝ × HypPlaneCone θ).1) (dist (z : ℝ × HypPlaneCone θ).2 b)) -
      g (z : ℝ × HypPlaneCone θ).2, (centred b (z : ℝ × HypPlaneCone θ).2).im⟩
  have hto : ∀ z, tw z ≠ 0 := fun z h => by
    have h1 : Real.log (posRoot (1 - (z : ℝ × HypPlaneCone θ).1) (dist (z : ℝ × HypPlaneCone θ).2 b)) =
        g (z : ℝ × HypPlaneCone θ).2 := sub_eq_zero.1 (congrArg Complex.re h)
    have h2 : (centred b (z : ℝ × HypPlaneCone θ).2).im = 0 := congrArg Complex.im h
    have h3 := Real.log_injOn_pos (posRoot_pos dist_nonneg (hv z)) (hpos _) h1
    have h4 := posRoot_spec dist_nonneg (hv z)
    rw [h3, posRoot_spec dist_nonneg (Or.inl (by linarith [dist_nonneg (x := (z : ℝ × HypPlaneCone θ).2) (y := b)]))]
      at h4
    exact z.2.2 ⟨by linarith, h2⟩
  let inv : ℂ × ℝ → ℝ × HypPlaneCone θ := fun z => (1 - (ρ z (x z) - dist (x z) b / ρ z (x z)), x z)
  have hρ : ∀ z y, 0 < ρ z y := fun z y => Real.exp_pos _
  have hinv : ∀ z : {z : ℂ // z ≠ 0} × ℝ, inv (z.1, z.2) ∈ wellOpens b := fun z => by
    set z' : ℂ × ℝ := (z.1, z.2)
    refine ⟨?_, ?_⟩
    · by_cases hb : x z' = b
      · refine Or.inl ?_
        show 1 - (ρ z' (x z') - dist (x z') b / ρ z' (x z')) < 1
        rw [hb, dist_self, zero_div]; linarith [hρ z' b]
      · exact Or.inr hb
    · rintro ⟨h1, h2⟩
      have h1' : 1 - (ρ z' (x z') - dist (x z') b / ρ z' (x z')) = -2 * dist (x z') b := h1
      have h3 := hrt (x z') _ (hρ z' (x z'))
      rw [show ρ z' (x z') - dist (x z') b / ρ z' (x z') = 1 + 2 * dist (x z') b by linarith] at h3
      have h4 : g (x z') = z'.1.re + g (x z') := by
        show Real.log (posRoot (1 + 2 * dist (x z') b) (dist (x z') b)) = _
        rw [h3]; exact Real.log_exp _
      have h5 : z'.1.im = 0 := (hxi z').symm.trans h2
      exact z.1.2 (Complex.ext (by show z'.1.re = 0; linarith) h5)
  have hxc : Continuous x := (centred b).symm.continuous.comp (by fun_prop)
  have hρc : Continuous fun z : ℂ × ℝ => ρ z (x z) := Real.continuous_exp.comp
    ((Complex.continuous_re.comp continuous_fst).add (hg.comp hxc))
  refine
    { toFun := fun z => (⟨tw z, hto z⟩, (centred b (z : ℝ × HypPlaneCone θ).2).re)
      invFun := fun z => ⟨inv (z.1, z.2), hinv z⟩
      left_inv := fun z => ?_
      right_inv := fun z => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · have e : x (tw z, (centred b (z : ℝ × HypPlaneCone θ).2).re) = (z : ℝ × HypPlaneCone θ).2 := by
      show (centred b).symm _ = _
      rw [(centred b).symm_apply_eq]
      exact Complex.ext (by simp [tw]) (by simp [tw])
    refine Subtype.ext (Prod.ext ?_ e)
    show 1 - (ρ _ (x _) - dist (x _) b / ρ _ (x _)) = _
    rw [e]
    have e2 : ρ (tw z, (centred b (z : ℝ × HypPlaneCone θ).2).re) (z : ℝ × HypPlaneCone θ).2 =
        posRoot (1 - (z : ℝ × HypPlaneCone θ).1) (dist (z : ℝ × HypPlaneCone θ).2 b) := by
      show Real.exp (Real.log _ - g _ + g _) = _
      rw [sub_add_cancel, Real.exp_log (posRoot_pos dist_nonneg (hv z))]
    rw [e2, posRoot_spec dist_nonneg (hv z)]; ring
  · set z' : ℂ × ℝ := (z.1, z.2)
    refine Prod.ext (Subtype.ext (Complex.ext ?_ (hxi z'))) (hxr z')
    show Real.log (posRoot (1 - (1 - (ρ z' (x z') - dist (x z') b / ρ z' (x z')))) (dist (x z') b)) - g (x z') = _
    rw [sub_sub_cancel, hrt _ _ (hρ z' (x z'))]
    show Real.log (Real.exp (z'.1.re + g (x z'))) - g (x z') = _
    rw [Real.log_exp, add_sub_cancel_right]
  · have c1 : Continuous fun z : wellOpens b =>
        posRoot (1 - (z : ℝ × HypPlaneCone θ).1) (dist (z : ℝ × HypPlaneCone θ).2 b) := continuous_posRoot.comp
      (f := fun z : wellOpens b => (1 - (z : ℝ × HypPlaneCone θ).1, dist (z : ℝ × HypPlaneCone θ).2 b)) (by fun_prop)
    have c2 : Continuous fun z : wellOpens b => centred b (z : ℝ × HypPlaneCone θ).2 :=
      (centred b).continuous.comp (by fun_prop)
    have c3 : Continuous fun z => tw z := by
      have a1 : Continuous fun z => (tw z).re :=
        (c1.log fun z => (posRoot_pos dist_nonneg (hv z)).ne').sub (hg.comp (by fun_prop))
      have a2 : Continuous fun z => (tw z).im :=
        (Complex.continuous_im.comp c2 : Continuous fun z : wellOpens b => (centred b (z : ℝ × HypPlaneCone θ).2).im)
      exact Complex.equivRealProdCLM.symm.continuous.comp (a1.prodMk a2)
    exact (c3.subtype_mk _).prodMk (Complex.continuous_re.comp c2)
  · have c1 : Continuous inv := Continuous.prodMk (continuous_const.sub (hρc.sub ((hxc.dist continuous_const).div hρc
      fun z => (hρ _ _).ne'))) hxc
    exact Continuous.subtype_mk (c1.comp (by fun_prop)) _

/-- The slice of the well at the height `h`: a punctured plane. -/
def wellSlice (b : HypPlaneCone θ) (h : ℝ) : Set (wellOpens b) := {w | (w : ℝ × HypPlaneCone θ).1 = h}

/-- The slice at a height `≥ 1` is an annulus. -/
def wellSliceHomeo (b : HypPlaneCone θ) {h : ℝ} (hh : 1 ≤ h) : wellSlice b h ≃ₜ {z : ℂ // z ≠ 0} where
  toFun w := ⟨centred b (w : ℝ × HypPlaneCone θ).2, fun e => by
    have h1 := centred_eq_zero.1 e
    rcases w.1.2.1 with h2 | h2
    · have h3 : ((w : wellOpens b) : ℝ × HypPlaneCone θ).1 = h := w.2
      linarith
    · exact h2 h1⟩
  invFun z := ⟨⟨(h, (centred b).symm z), mem_wellOpens_of_lt (Or.inr fun e => z.2 (by
    rw [← (centred b).apply_symm_apply z]; exact centred_eq_zero.2 e))
      (by linarith [dist_nonneg (x := (centred b).symm z) (y := b)])⟩, rfl⟩
  left_inv w := Subtype.ext (Subtype.ext (Prod.ext (Eq.symm w.2) ((centred b).symm_apply_apply _)))
  right_inv z := Subtype.ext ((centred b).apply_symm_apply _)
  continuous_toFun := Continuous.subtype_mk ((centred b).continuous.comp (by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk
    ((centred b).symm.continuous.comp continuous_subtype_val)) _) _

/-- **What is above the wire contracts in the well**: slide to the height `1/2`, under the chimney and above the wire,
then to `b`. -/
theorem nullhomotopic_of_above (b : HypPlaneCone θ) {B : Set (wellOpens b)}
    (hB : ∀ w ∈ B, -2 * dist (w : ℝ × HypPlaneCone θ).2 b < (w : ℝ × HypPlaneCone θ).1) :
    (⟨Subtype.val, continuous_subtype_val⟩ : C(B, wellOpens b)).Nullhomotopic := by
  have hd : ∀ x : HypPlaneCone θ, 0 ≤ dist x b := fun x => dist_nonneg
  let f : C(B, wellOpens b) := ⟨fun w => ⟨(1 / 2, ((w : wellOpens b) : ℝ × HypPlaneCone θ).2),
    mem_wellOpens_of_lt (Or.inl (by norm_num)) (by simp only; linarith [hd ((w : wellOpens b) : ℝ × HypPlaneCone θ).2])⟩,
    by fun_prop⟩
  have hc : Continuous fun p : I × B => (centred b).symm
      ((1 - (p.1 : ℝ) : ℂ) * centred b ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).2) := by
    refine (centred b).symm.continuous.comp (Continuous.mul (by fun_prop) ((centred b).continuous.comp (by fun_prop)))
  refine ⟨⟨(1 / 2, b), mem_wellOpens_of_lt (Or.inl (by norm_num)) (by simp)⟩, ContinuousMap.Homotopic.trans (g := f)
    ⟨⟨⟨fun p => ⟨(((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).1 +
      p.1 * (1 / 2 - ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).1), ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).2),
      mem_wellOpens_of_lt ?_ ?_⟩, by fun_prop⟩, fun w => ?_, fun w => ?_⟩⟩
    ⟨⟨⟨fun p => ⟨(1 / 2, (centred b).symm ((1 - (p.1 : ℝ) : ℂ) * centred b ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).2)),
      mem_wellOpens_of_lt (Or.inl (by norm_num)) (by simp only; linarith [hd ((centred b).symm ((1 - (p.1 : ℝ) : ℂ) *
        centred b ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).2))])⟩, by fun_prop⟩, fun w => ?_, fun w => ?_⟩⟩⟩
  · have h0 := p.1.2.1
    have h1 := p.1.2.2
    refine (p.2 : wellOpens b).2.1.imp (fun h => ?_) id
    show ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).1 + (p.1 : ℝ) * (1 / 2 - _) < 1
    rcases h0.eq_or_lt with h' | h'
    · rw [← h']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le)]
  · have h0 := p.1.2.1
    have h1 := p.1.2.2
    have h2 := hB _ p.2.2
    have h3 := hd ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).2
    show _ < ((p.2 : wellOpens b) : ℝ × HypPlaneCone θ).1 + (p.1 : ℝ) * (1 / 2 - _)
    simp only at h2 ⊢
    rcases h0.eq_or_lt with h' | h'
    · rw [← h']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2.le), mul_nonneg h0 h3]
  · exact Subtype.ext (Prod.ext (by simp) rfl)
  · exact Subtype.ext (Prod.ext (by simp [f]) rfl)
  · exact Subtype.ext (Prod.ext rfl (by simp [f]))
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp only [ContinuousMap.const_apply, Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul]
    exact (centred b).symm_apply_eq.2 (centred_eq_zero.2 rfl).symm

/-- **Nothing above the wire is a deformation retract of the well**, even in the weak sense. -/
theorem isHEquivInclusion_false_of_above (b : HypPlaneCone θ) {B : Set (wellOpens b)}
    (hB : ∀ w ∈ B, -2 * dist (w : ℝ × HypPlaneCone θ).2 b < (w : ℝ × HypPlaneCone θ).1) : ¬ IsHEquivInclusion B := by
  intro h
  haveI : ContractibleSpace B := contractibleSpace_of_nullhomotopic (fun _ => rfl) (nullhomotopic_of_above b hB) h
  obtain ⟨e, -⟩ := h
  haveI : ContractibleSpace (wellOpens b) := e.symm.contractibleSpace
  haveI : ContractibleSpace ({z : ℂ // z ≠ 0} × ℝ) := (wellHomeo b).symm.contractibleSpace
  haveI := (ContinuousMap.HomotopyEquiv.prodCongr (ContinuousMap.HomotopyEquiv.refl {z : ℂ // z ≠ 0})
    (ContractibleSpace.hequiv ℝ PUnit.{1}).some).symm.contractibleSpace
  exact punctured_contractible_false (Homeomorph.prodPUnit {z : ℂ // z ≠ 0}).symm.contractibleSpace

end Example

section Instances

open GX.AnnulusIso GX.EndsProjective GX.SurgeryKey GX.SphHemiCone GX.SliceFlat GX.ParticleChart GX.ConeSlice
open GX.SurgeryCorollary GX.HypPlaneCone

/-- The part in an open `W` of a smooth space-like surface is one of the restriction to `W`; the surface is not asked to
be inside `W`. -/
theorem isSmoothSpacelikeSurface_restrict_inter {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
    {S : Set M} (hS : IsSmoothSpacelikeSurface A S) (W : Opens M) (hne : Nonempty W) :
    IsSmoothSpacelikeSurface (A.restrictOpens W) (Subtype.val ⁻¹' S) := by
  have e0 : (Subtype.val ⁻¹' (S ∩ W) : Set W) = Subtype.val ⁻¹' S := by ext z; simp
  set ψ := W.openPartialHomeomorphSubtypeCoe hne
  have htgt : ψ.symm.source = W := W.openPartialHomeomorphSubtypeCoe_target hne
  have hψ : A.IsIso (A.restrictOpens W) ψ.symm := (A.isIso_restrictOpens_incl W hne).symm
  have himg : ∀ T : Set M, ψ.symm '' (T ∩ W) = Subtype.val ⁻¹' T := fun T => by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      show (ψ (ψ.symm q) : M) ∈ T
      rw [ψ.right_inv (show q ∈ ψ.symm.source by rw [htgt]; exact hq.2)]; exact hq.1
    · intro hz
      refine ⟨z, ⟨hz, z.2⟩, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
  refine ⟨hS.1.preimage continuous_subtype_val, ?_, ?_, ?_⟩
  · rw [← e0]
    exact isEdgeless_restrict inter_subset_right (isEdgeless_inter hS.2.1 W) hne
  · rw [← himg S]
    exact hψ.isLocallyAchronalFor_image (isKInvariant_kle _) (by rw [htgt]; exact inter_subset_right)
      (hS.2.2.1.mono_set inter_subset_left)
  · have h1 : IsSpacelikeSmooth A ((S ∩ A.singᶜ) ∩ W) := IsSpacelikeSmooth.of_local fun z hz =>
      ⟨W, W.isOpen, hz.2, _, hS.2.2.2, fun w hw => hw.1.1, fun w hw => hw⟩
    have h2 := isSpacelikeSmooth_image hψ (by rw [htgt]; exact inter_subset_right)
      (fun w hw => hw.1.2) h1
    rw [himg] at h2
    exact h2

variable (θ : ℝ) [Fact (0 < θ)]

/-- **The hypotheses on the slice, for the level `{t = h}` of an open part `W` of the static spacetime of a particle**:
`M = W` in `ℝ × HypPlaneCone θ`, `A` its structure, `C` its Causality. -/
theorem level_facts (W : Opens (ℝ × HypPlaneCone θ)) (hne : Nonempty W) (h : ℝ) :
    let A := (selfConeStructure θ).fuchsK.restrictOpens W
    let C := sub (Causal.staticCausality (HypPlaneCone θ)) W
    let S₀ : Set W := {w | (w : ℝ × HypPlaneCone θ).1 = h}
    A.IsParticleStructure ∧ C.toPrecausality = A.precausality ∧ IsSmoothSpacelikeSurface A S₀ ∧ C.IsAcausal S₀ := by
  intro A C S₀
  have hM := isConeMetric_self θ
  have hC0 := (selfConeStructure θ).toPrecausality_staticCausality hM
  have hl := isSmoothCauchySurfaceFor_level _ hM hC0 h
  have hs := isSided_graph (X := HypPlaneCone θ) (g := fun _ => h) (k := 0) one_pos fun x y => by simp
  exact ⟨(selfConeStructure θ).fuchsK_isParticleStructure.restrictOpens, toPrecausality_restrict_toSubtype hC0,
    isSmoothSpacelikeSurface_restrict_inter (isSmoothSpacelikeSurface_iff.2 ⟨hl.1.2.1, hl.2⟩) W hne,
    fun x hx y hy hxy => Subtype.ext
      (hs.isAcausal x hx y hy (Causal.Precausality.le_mono _ le_top (sub_le_iff.1 hxy)))⟩

/-- **The counterexample to the second sentence**, every `θ > 0`, `b` off the apex: `M` is the well, the static spacetime
`ℝ × HypPlaneCone θ` less a chimney and less a wire (`wellOpens`), `S₀` its slice at the height `2 + d(apex, b)`,
`p = (2 + d(apex, b), apex)`, on the particle of cone angle `θ`. `M ≃ₜ S₀ × ℝ`, `S₀` is an annulus, closed, space-like,
`C^∞`, acausal; and `S₀ → M` is not a homotopy equivalence, so no slab between two push-offs of `S₀` is a deformation
retract of `M`, even in the weak sense, nor is its closure. No set above the wire is one either; so no `M'` whose closure
is in the neighbourhood `O` of `S₀` is as in the remark. -/
theorem well_instance (b : HypPlaneCone θ) (hb : b ≠ HypPlaneCone.apex) :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (wellOpens b)
    let C := sub (Causal.staticCausality (HypPlaneCone θ)) (wellOpens b)
    let S₀ := wellSlice b (2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b)
    let O : Set (wellOpens b) := {w | -2 * dist (w : ℝ × HypPlaneCone θ).2 b < (w : ℝ × HypPlaneCone θ).1}
    (ConnectedSpace (wellOpens b) ∧ T3Space (wellOpens b) ∧ SecondCountableTopology (wellOpens b) ∧
      A.IsParticleStructure ∧ C.toPrecausality = A.precausality ∧ Nonempty (wellOpens b ≃ₜ S₀ × ℝ) ∧
      Nonempty (S₀ ≃ₜ {z : ℂ // z ≠ 0}) ∧ IsSmoothSpacelikeSurface A S₀ ∧ C.IsAcausal S₀) ∧
    ¬ IsHEquivInclusion S₀ ∧ IsOpen O ∧ S₀ ⊆ O ∧
    (∀ B ⊆ O, ¬ IsWeakDeformationRetract B ∧ ¬ IsStrongDeformationRetract B) ∧
    (∀ (O' : Set (wellOpens b)) (β : ℕ → PushBox A O') (r r' : ℕ → ℝ) (φ : wellOpens b → ℝ)
      (H H' : wellOpens b ≃ₜ wellOpens b), IsPushOffSeq A C S₀ β r r' φ H H' →
      ¬ IsStrongDeformationRetract (closure (C.Iplus ⊤ (H' '' S₀) ∩ C.Iminus ⊤ (H '' S₀))) ∧
      ¬ IsWeakDeformationRetract (C.Iplus ⊤ (H' '' S₀) ∩ C.Iminus ⊤ (H '' S₀))) ∧
    ∃ p ∈ S₀, p ∈ A.sing ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), A.IsSingLinePointVia p Δ ∧
        Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0 ∧ Γ.coneAngle = θ) ∧
      ∀ O' N : Set (wellOpens b), IsOpen O' → S₀ ⊆ O' → N ∈ 𝓝 p → ∃ U M' Sm Sp : Set (wellOpens b), U ⊆ N ∧
        IsSlabFor A C S₀ p U M' Sm Sp ∧ S₀ ⊆ M' ∧ closure M' ⊆ O' ∧ ¬ IsStrongDeformationRetract (closure M') ∧
        ¬ IsWeakDeformationRetract M' := by
  intro A C S₀ O
  have hd : 0 ≤ dist (HypPlaneCone.apex : HypPlaneCone θ) b := dist_nonneg
  have hpW : ((2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b, HypPlaneCone.apex) : ℝ × HypPlaneCone θ) ∈
      wellOpens b := mem_wellOpens_of_lt (Or.inr hb.symm) (by simp only; linarith)
  obtain ⟨hA, hC, hS, hac⟩ := level_facts θ (wellOpens b) ⟨⟨_, hpW⟩⟩
    (2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b)
  have hOo : IsOpen O := isOpen_lt (by fun_prop) (by fun_prop)
  have hSO : S₀ ⊆ O := fun w hw => by
    have h1 : (w : ℝ × HypPlaneCone θ).1 = 2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b := hw
    show -2 * dist (w : ℝ × HypPlaneCone θ).2 b < (w : ℝ × HypPlaneCone θ).1
    rw [h1]; linarith [dist_nonneg (x := (w : ℝ × HypPlaneCone θ).2) (y := b)]
  have hno : ∀ B ⊆ O, ¬ IsHEquivInclusion B := fun B hB => isHEquivInclusion_false_of_above b hB
  have hS0 := hno S₀ hSO
  let E := wellSliceHomeo b (show 1 ≤ 2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b by linarith)
  haveI : ConnectedSpace {z : ℂ // z ≠ 0} := isConnected_iff_connectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ))
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := HypPlaneCone.spacetime_particle_corresponding_singular_self θ
  obtain ⟨L, _, Γ, Δ, a1, a2, a3⟩ := h7 (2 + dist (HypPlaneCone.apex : HypPlaneCone θ) b)
  refine ⟨⟨(wellHomeo b).symm.surjective.connectedSpace (wellHomeo b).symm.continuous, inferInstance, inferInstance,
    hA, hC, ⟨(wellHomeo b).trans (E.symm.prodCongr (Homeomorph.refl ℝ))⟩, ⟨E⟩, hS, hac⟩, hS0, hOo, hSO, fun B hB => ?_,
    fun O' β r r' φ H H' h => ?_, ⟨_, hpW⟩, rfl, ⟨trivial, rfl⟩,
    ⟨L, _, Γ, Δ, IsSingLinePointVia.restrictOpens a3, a2, a1⟩, fun O' N hO' hSO' hN => ?_⟩
  · have := fun h => hno B hB (isHEquivInclusion_of_isWeakDeformationRetract h)
    exact ⟨this, fun h => this h.isWeakDeformationRetract⟩
  · obtain ⟨k1, k2⟩ := slab_iff_of_isPushOffSeq h hA hC
    exact ⟨fun h => hS0 (k1.1 h), fun h => hS0 (k2.1 h)⟩
  · obtain ⟨U, M', Sm, Sp, h1, h2, -, -, h3, h4, k1, k2⟩ := itemize_spacelike_slice_through_iff_of_isParticleStructure
      (T := S₀) hA hC hS hac ⟨Homeomorph.refl _⟩ (p := (⟨_, hpW⟩ : wellOpens b)) rfl hO' hSO' hN
    exact ⟨U, M', Sm, Sp, h1, h2, h3, h4, fun h => hS0 (k1.1 h), fun h => hS0 (k2.1 h)⟩

/-- **The second sentence holds without a Cauchy surface**, every `θ > 0`: `M` is `ℝ × HypPlaneCone θ` less the chimney
`{(s, b) | 1 ≤ s}`, `b` off the apex, homeomorphic to `ℝ × HypPlaneCone θ`; it has no Cauchy surface; `S₀ = {t = 0}` is
closed, space-like, `C^∞`, acausal, and `M` deforms on it along the verticals. For `p = (0, apex)`, on the particle, there
are cylindrical neighbourhoods as small as one likes whose slices bound a slab as in the remark. -/
theorem cut_retract_instance (b : HypPlaneCone θ) (hb : b ≠ HypPlaneCone.apex) :
    let A := (selfConeStructure θ).fuchsK.restrictOpens (cutOpens b)
    let C := sub (Causal.staticCausality (HypPlaneCone θ)) (cutOpens b)
    let S₀ : Set (cutOpens b) := {w | (w : ℝ × HypPlaneCone θ).1 = 0}
    (T3Space (cutOpens b) ∧ SecondCountableTopology (cutOpens b) ∧ A.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ (∀ S, ¬ C.IsCauchySurface S) ∧ Nonempty (cutOpens b ≃ₜ ℝ × HypPlaneCone θ) ∧
      IsSmoothSpacelikeSurface A S₀ ∧ C.IsAcausal S₀) ∧ IsHEquivInclusion S₀ ∧
    ∃ p ∈ S₀, p ∈ A.sing ∧ ∀ O' N : Set (cutOpens b), IsOpen O' → S₀ ⊆ O' → N ∈ 𝓝 p →
      ∃ U M' Sm Sp : Set (cutOpens b), U ⊆ N ∧ IsSlabFor A C S₀ p U M' Sm Sp ∧ IsSmoothSpacelikeSurface A Sm ∧
        IsSmoothSpacelikeSurface A Sp ∧ S₀ ⊆ M' ∧ closure M' ⊆ O' ∧ IsStrongDeformationRetract (closure M') ∧
        IsWeakDeformationRetract M' := by
  intro A C S₀
  have hpW : ((0, HypPlaneCone.apex) : ℝ × HypPlaneCone θ) ∈ cutOpens b := Or.inl one_pos
  obtain ⟨hA, hC, hS, hac⟩ := level_facts θ (cutOpens b) ⟨⟨_, hpW⟩⟩ 0
  have hret : IsStrongDeformationRetract S₀ := by
    have hm : ∀ q : I × cutOpens b, (((1 - (q.1 : ℝ)) * (q.2 : ℝ × HypPlaneCone θ).1, (q.2 : ℝ × HypPlaneCone θ).2) :
        ℝ × HypPlaneCone θ) ∈ cutOpens b := fun q => by
      refine q.2.2.imp (fun h => ?_) id
      show (1 - (q.1 : ℝ)) * (q.2 : ℝ × HypPlaneCone θ).1 < 1
      have h0 := q.1.2.1
      have h1 := q.1.2.2
      rcases h0.eq_or_lt with h' | h'
      · rw [← h']; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.le)]
    refine ⟨fun q => ⟨_, hm q⟩, Continuous.subtype_mk (by fun_prop) _,
      fun w => Subtype.ext (Prod.ext (by simp) rfl), fun w => ?_, fun t w hw => Subtype.ext (Prod.ext ?_ rfl)⟩
    · show (1 - ((1 : I) : ℝ)) * _ = 0
      simp
    · have : (w : ℝ × HypPlaneCone θ).1 = 0 := hw
      simp only [this, mul_zero]
  have hE : IsHEquivInclusion S₀ := isHEquivInclusion_of_isWeakDeformationRetract hret.isWeakDeformationRetract
  refine ⟨⟨inferInstance, inferInstance, hA, hC, fun S hS => ?_, nonempty_cutOpens_homeo b, hS, hac⟩, hE, ⟨_, hpW⟩, rfl,
    ⟨trivial, rfl⟩, fun O' N hO' hSO' hN => ?_⟩
  · exact isCauchySurfaceOn_cutOpens_false hb.symm _ ((isCauchySurface_restrict_toSubtype_iff _ _ S).1 hS)
  · obtain ⟨U, M', Sm, Sp, h1, h2, h3, h4, h5, h6, k1, k2⟩ := itemize_spacelike_slice_through_iff_of_isParticleStructure
      (T := S₀) hA hC hS hac ⟨Homeomorph.refl _⟩ (p := (⟨_, hpW⟩ : cutOpens b)) rfl hO' hSO' hN
    exact ⟨U, M', Sm, Sp, h1, h2, h3, h4, h5, h6, k1.2 hE, k2.2 hE⟩

end Instances
end GX.SliceHomotopy
