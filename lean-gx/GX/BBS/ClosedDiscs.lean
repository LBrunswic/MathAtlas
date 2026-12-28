import GX.BBS.AnnulusCollar
import GX.Topology.CollaredDisc

/-!
# The closed hyperbolic parts of a HS-sphere as in the key lemma of the surgery are closed discs (BBS § 7.2)

Research target `T-bbs-s7-collared-disc` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N73 § 3), the application; `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards the slab of `bbsprop:example`; no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only. The general theorem on a collared circle is `GX/Topology/CollaredDisc.lean`; the namespace is the same.

> Take an open deformation retract $M'\subset M$ with spacelike boundary such that
> $\partial_\pm C\subset\partial M'$. […] we get a spacetime $\hat M$ homeomorphic to
> $\Sigma\times\mathbb R$ (l.3053–3057)

`o` is the end `0` of `[0, 1[`; the closed unit disc is `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

* **The application** `closure_hypPart`: for `Σ` as in `bbslem:surgery_key` (`GX.SurgeryExample.IsKeySphere`) and both signs `b`, the frontier of `ℍ²_b(Σ)` is a circle, and every homeomorphism of it onto the unit circle extends to one of the closure of `ℍ²_b(Σ)` onto the closed unit disc. `closure_discs`: the same for `Hp`, `Cp` and `Hm`, `Cm` of any `GX.Thierry.RegularPicture` of `Σ`.
* `exists_collar`: the collar of a circle of photons in the closure of a hyperbolic part.
* **Instance** `instance_closure_discs`: every `θ > 0`, a `Σ` with three singular points, the third a regular point declared singular, of cone angle `2π` (`GX.SurgeryExample.instance_three_lines`).

## The proof

`GX.AnnulusCollar.iso_suspension_collar` gives an isomorphism `Θ` from a neighbourhood of the closed de Sitter region of `Σ` onto one in the suspension of an elliptic circle, where the parts are the bands `{t < π/4}`, `{π/4 < t < 3π/4}`, `{t > 3π/4}` up to a homeomorphism (`GX.EndsProjective.exists_timelike_parts`). The half-band beside `C_±`, taken back by `Θ`, is the collar; `ℍ²_±(Σ)` is an open disc by the picture.

## Hypothesis checklist

| the target | here |
|---|---|
| « for `Σ` as in `bbslem:surgery_key`, the closures of `ℍ²₊(Σ)` and of `ℍ²₋(Σ)` in `Σ` are closed discs » | ✓ `closure_hypPart`, `closure_discs`, `IsKeySphere A θ`: the hypotheses of `GX.SurgeryKey.surgery_key` |

## SCOPE (disclosed)

* **(a) Nothing on `bbsprop:example` itself**: no slab, no `M' ≃ₜ S × ℝ`. This is the first step of `T-bbs-s7-example-slab`.
* **(b) `h` is a homeomorphism only**: nothing is said on smoothness, nor on the cone points of `Σ`, whose images are not controlled.
* **(c) The collar of `exists_collar`** is not explicit; only its circle is given. `closure_hypPart` controls `h` on the frontier, not near it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.CollaredDisc

/-! ## The closed hyperbolic parts of a HS-sphere as in the key lemma -/

section Hyperbolic

open GX.AnnulusIso GX.EndsProjective GX.SurgeryExample GX.HyphypNonPositive

variable {S : Type*} [TopologicalSpace S] {A : SingularHSStructure S}

/-- At a regular point the parts are the regular pieces. -/
theorem mem_hypPart_iff_regPiece {x : S} (hx : x ∉ A.sing) (b : Bool) : x ∈ A.hypPart b ↔ x ∈ A.regPiece (hypPiece b) :=
  ⟨fun h => h.resolve_right fun h' => hx (A.singPiece_subset_sing _ h'), Or.inl⟩

theorem mem_dsPart_iff_regPiece {x : S} (hx : x ∉ A.sing) : x ∈ A.dsPart ↔ x ∈ A.regPiece .deSitter :=
  ⟨fun h => h.resolve_right fun h' => hx (A.singPiece_subset_sing _ h'), Or.inl⟩

/-- **The collar.** `Θ` is an isomorphism of record from a neighbourhood of the photons of `Σ` onto one of the photons of the suspension `𝔢(L)` of an elliptic circle. A circle `Z` of photons, one of two disjoint closed sets of union the photons, contained in the frontier of `ℍ²_b(Σ)` and away from `ℍ²_{-b}(Σ)`, has a collar in the closure of `ℍ²_b(Σ)`. -/
theorem exists_collar {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hp : C.pt ∈ HS.piece 2 .hypPlus) {Θ : OpenPartialHomeomorph S (BiSusp L)} (h1 : ∀ x ∈ Θ.source, x ∉ A.sing) (h2 : ∀ y ∈ Θ.target, y ∉ Δ.suspStructure.sing)
    (h3 : ∀ x ∈ Θ.source, ∀ P, Θ x ∈ Δ.suspStructure.regPiece P ↔ x ∈ A.regPiece P) (h4 : A.photonPart ⊆ Θ.source) (h5 : Δ.suspStructure.photonPart ⊆ Θ.target)
    {Z Z' : Set S} (hZ : IsConnected Z) (hZc : IsClosed Z) (hZc' : IsClosed Z') (hZZ : Disjoint Z Z') (hph : A.photonPart = Z ∪ Z') {b : Bool} (hf : Z ⊆ closure (A.hypPart b)) (hf' : Disjoint Z (closure (A.hypPart !b))) :
    ∃ c : Circle × Ico (0 : ℝ) 1 → closure (A.hypPart b), IsOpenEmbedding c ∧ ∀ x : closure (A.hypPart b), (∃ u, c (u, o) = x) ↔ (x : S) ∈ Z := by
  haveI := C.nonempty
  obtain ⟨e⟩ := id C.isCircle
  haveI : ConnectedSpace L := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : CompactSpace L := e.symm.compactSpace
  have hπ := Real.pi_pos
  obtain ⟨G, gp, gm, gd⟩ := exists_timelike_parts Δ hp
  set A' := Δ.suspStructure
  -- the parts, read by the height
  have qt : ∀ x ∈ Θ.source, x ∈ A.hypPart true ↔ BiSusp.ht (G (Θ x)) < Real.pi / 4 := fun x hx => by
    rw [mem_hypPart_iff_regPiece (h1 x hx), ← h3 x hx, ← mem_hypPart_iff_regPiece (h2 _ (Θ.map_source hx)), gp]; rfl
  have qf : ∀ x ∈ Θ.source, x ∈ A.hypPart false ↔ 3 * Real.pi / 4 < BiSusp.ht (G (Θ x)) := fun x hx => by
    rw [mem_hypPart_iff_regPiece (h1 x hx), ← h3 x hx, ← mem_hypPart_iff_regPiece (h2 _ (Θ.map_source hx)), gm]; rfl
  have qd : ∀ x ∈ Θ.source, x ∈ A.dsPart ↔ Real.pi / 4 < BiSusp.ht (G (Θ x)) ∧ BiSusp.ht (G (Θ x)) < 3 * Real.pi / 4 := fun x hx => by
    rw [mem_dsPart_iff_regPiece (h1 x hx), ← h3 x hx, ← mem_dsPart_iff_regPiece (h2 _ (Θ.map_source hx)), gd]; rfl
  have qp : ∀ x ∈ Θ.source, x ∈ A.photonPart ↔ BiSusp.ht (G (Θ x)) = Real.pi / 4 ∨ BiSusp.ht (G (Θ x)) = 3 * Real.pi / 4 := fun x hx => by
    simp only [SingularHSStructure.photonPart, mem_compl_iff, mem_union, qt x hx, qf x hx, qd x hx]
    constructor
    · intro h
      push Not at h
      obtain ⟨⟨a1, a2⟩, a3⟩ := h
      rcases a1.eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm a2 (a3 h))
    · rintro (h | h) <;> rw [h] <;> push Not <;> refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith⟩
  have qp' : ∀ y, BiSusp.ht (G y) = Real.pi / 4 ∨ BiSusp.ht (G y) = 3 * Real.pi / 4 → y ∈ A'.photonPart := fun y h => by
    simp only [SingularHSStructure.photonPart, mem_compl_iff, mem_union, gp, gm, gd, mem_preimage, mem_setOf_eq]
    rcases h with h | h <;> rw [h] <;> push Not <;> refine ⟨⟨by linarith, by linarith⟩, fun _ => by linarith⟩
  -- the coordinates `L × ]0, π[`
  set J : L × Ioo (0 : ℝ) Real.pi → BiSusp L := G.symm ∘ regMap with hJ
  have hJo : IsOpenEmbedding J := G.symm.isOpenEmbedding.comp isOpenEmbedding_regMap
  have hJt : ∀ q, BiSusp.ht (G (J q)) = q.2 := fun q => by rw [hJ, Function.comp_apply, G.apply_symm_apply, ht_regMap]
  have hJs : ∀ y t (ht : t ∈ Ioo (0 : ℝ) Real.pi), BiSusp.ht (G y) = t → ∃ l, J (l, ⟨t, ht⟩) = y := fun y t ht h => by
    obtain ⟨l, t', ht'⟩ := BiSusp.mk_surjective (G y)
    rw [← ht', BiSusp.ht_mk] at h
    subst h
    exact ⟨l, (G.symm_apply_eq).2 ht'⟩
  -- the height of `Z`
  have hZs : Z ⊆ Θ.source := fun x hx => h4 (hph ▸ Or.inl hx)
  obtain ⟨x₁, hx₁⟩ := hZ.nonempty
  obtain ⟨s, hs⟩ : ∃ s, s = BiSusp.ht (G (Θ x₁)) := ⟨_, rfl⟩
  have hsc : s = Real.pi / 4 ∨ s = 3 * Real.pi / 4 := by rw [hs]; exact (qp x₁ (hZs hx₁)).1 (hph ▸ Or.inl hx₁)
  have hs0 : s ∈ Ioo (0 : ℝ) Real.pi := by rcases hsc with h | h <;> rw [h] <;> constructor <;> linarith
  have hZht : ∀ x ∈ Z, BiSusp.ht (G (Θ x)) = s := fun x hx => by
    rw [hs]
    refine hZ.isPreconnected.constant_of_mapsTo (Set.toFinite _).isDiscrete (T := ({Real.pi / 4, 3 * Real.pi / 4} : Set ℝ)) (f := fun x => BiSusp.ht (G (Θ x))) ?_ ?_ hx hx₁
    · exact (BiSusp.continuous_ht.comp G.continuous).comp_continuousOn (Θ.continuousOn.mono hZs)
    · exact fun x hx => (qp x (hZs hx)).1 (hph ▸ Or.inl hx)
  have hJT : ∀ l, J (l, ⟨s, hs0⟩) ∈ Θ.target := fun l => h5 (qp' _ (by rw [hJt]; exact hsc))
  have hcirc : ∀ l, Θ.symm (J (l, ⟨s, hs0⟩)) ∈ Z := by
    have hcont : Continuous fun l => Θ.symm (J (l, ⟨s, hs0⟩)) :=
      Θ.continuousOn_symm.comp_continuous (hJo.continuous.comp (by fun_prop)) hJT
    have hsub : range (fun l => Θ.symm (J (l, ⟨s, hs0⟩))) ⊆ Z ∪ Z' := by
      rintro _ ⟨l, rfl⟩
      rw [← hph, qp _ (Θ.map_target (hJT l)), Θ.right_inv (hJT l), hJt]; exact hsc
    obtain ⟨l, hl⟩ := hJs (Θ x₁) s hs0 hs.symm
    have hl' : Θ.symm (J (l, ⟨s, hs0⟩)) = x₁ := by rw [hl, Θ.left_inv (hZs hx₁)]
    intro l'
    by_contra hn
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hcont) Z Z' hZc hZc' hsub ⟨x₁, ⟨l, hl'⟩, hx₁⟩ ⟨_, ⟨l', rfl⟩, (hsub ⟨l', rfl⟩).resolve_left hn⟩
    exact Set.disjoint_left.1 hZZ hy hy'
  -- a band about the circle
  obtain ⟨δ, hδ, hδ', hband⟩ : ∃ δ > 0, δ ≤ Real.pi / 4 ∧ ∀ q : L × Ioo (0 : ℝ) Real.pi, |(q.2 : ℝ) - s| < δ → J q ∈ Θ.target ∧ Θ.symm (J q) ∉ closure (A.hypPart !b) := by
    have hO : IsOpen (J ⁻¹' (Θ.target ∩ Θ.symm ⁻¹' (closure (A.hypPart !b))ᶜ)) :=
      (Θ.isOpen_inter_preimage_symm isClosed_closure.isOpen_compl).preimage hJo.continuous
    obtain ⟨U, V, -, hV, hU, hsV, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := L)) (isCompact_singleton (x := (⟨s, hs0⟩ : Ioo (0 : ℝ) Real.pi))) hO (by
      rintro ⟨l, t⟩ ⟨-, ht⟩
      obtain rfl : t = ⟨s, hs0⟩ := ht
      exact ⟨hJT l, fun h => Set.disjoint_left.1 hf' (hcirc l) h⟩)
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hV _ (hsV rfl)
    refine ⟨min δ (Real.pi / 4), lt_min hδ (by linarith), min_le_right _ _, fun q hq => hUV ⟨hU trivial, h ?_⟩⟩
    exact lt_of_lt_of_le hq (min_le_left _ _)
  -- `σ`, the side of `ℍ²_b ∪ ℍ²_{-b}`
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (s = Real.pi / 4 ∧ σ = -1) ∨ (s = 3 * Real.pi / 4 ∧ σ = 1) := by
    rcases hsc with h | h
    · exact ⟨-1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hσ0 : σ * δ ≠ 0 := by rcases hσ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [hδ.ne']
  have hσa : ∀ x : ℝ, |x| < 1 → |σ * δ * x| < δ := fun x hx => by
    have : |σ| = 1 := by rcases hσ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp
    rw [abs_mul, abs_mul, this, one_mul, abs_of_pos hδ]
    nlinarith
  have hin : ∀ x : Ioo (-1 : ℝ) 1, s + σ * δ * x ∈ Ioo (0 : ℝ) Real.pi := fun x => by
    have h := abs_lt.1 (hσa x (abs_lt.2 x.2))
    rcases hσ with ⟨h', -⟩ | ⟨h', -⟩ <;> constructor <;> linarith [h.1, h.2]
  let a : Ioo (-1 : ℝ) 1 → Ioo (0 : ℝ) Real.pi := fun x => ⟨s + σ * δ * x, hin x⟩
  have ha : IsOpenEmbedding a := by
    refine IsOpenEmbedding.of_comp a isOpen_Ioo.isOpenEmbedding_subtypeVal ?_
    exact (((Homeomorph.mulLeft₀ _ hσ0).trans (Homeomorph.addLeft s)).isOpenEmbedding).comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  let κ : Circle × Ioo (-1 : ℝ) 1 → L × Ioo (0 : ℝ) Real.pi := Prod.map e.symm a
  have hκ : IsOpenEmbedding κ := e.symm.isOpenEmbedding.prodMap ha
  have hκb : ∀ p, J (κ p) ∈ Θ.target ∧ Θ.symm (J (κ p)) ∉ closure (A.hypPart !b) := fun p => hband _ (by
    show |s + σ * δ * p.2 - s| < δ
    rw [add_sub_cancel_left]; exact hσa _ (abs_lt.2 p.2.2))
  let j : Circle × Ioo (-1 : ℝ) 1 → S := fun p => Θ.symm (J (κ p))
  have hjo : IsOpenEmbedding j := by
    have hm : ∀ p, J (κ p) ∈ Θ.symm.source := fun p => (hκb p).1
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact Θ.continuousOn_symm.comp_continuous (hJo.continuous.comp hκ.continuous) hm
    · exact fun p p' h => hκ.injective (hJo.injective (Θ.symm.injOn (hm p) (hm p') h))
    · intro U hU
      have := Θ.symm.isOpen_image_of_subset_source ((hJo.comp hκ).isOpenMap U hU) (by rintro _ ⟨p, -, rfl⟩; exact hm p)
      rwa [image_image] at this
  have hjs : ∀ p, j p ∈ Θ.source := fun p => Θ.map_target (hκb p).1
  have hjt : ∀ p, BiSusp.ht (G (Θ (j p))) = s + σ * δ * p.2 := fun p => by
    show BiSusp.ht (G (Θ (Θ.symm (J (κ p))))) = _
    rw [Θ.right_inv (hκb p).1, hJt]; rfl
  have hj0 : ∀ p, (p.2 : ℝ) = 0 → j p ∈ Z := fun p hp => by
    have : a p.2 = ⟨s, hs0⟩ := Subtype.ext (show s + σ * δ * (p.2 : ℝ) = s by rw [hp, mul_zero, add_zero])
    show Θ.symm (J (e.symm p.1, a p.2)) ∈ Z
    rw [this]; exact hcirc _
  have hjZ : ∀ p, j p ∈ Z → (p.2 : ℝ) = 0 := fun p hp => by
    have h := hjt p
    rw [hZht _ hp] at h
    exact (mul_eq_zero.1 (by linarith : σ * δ * (p.2 : ℝ) = 0)).resolve_left hσ0
  have hjc : ∀ p, j p ∈ closure (A.hypPart b) ↔ 0 ≤ (p.2 : ℝ) := fun p => by
    have h := hσa _ (abs_lt.2 p.2.2)
    rw [abs_lt] at h
    constructor
    · intro hc
      by_contra hn
      have hn' := not_le.1 hn
      have hd : j p ∈ A.dsPart := by
        rw [qd _ (hjs p), hjt p]
        have h' : 0 < δ * -(p.2 : ℝ) := mul_pos hδ (by linarith)
        rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2] at h ⊢ <;> constructor <;> nlinarith [h.1, h.2]
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hc _ A.isOpen_dsPart hd
      exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hy' hy
    · intro h0
      rcases h0.eq_or_lt with h0 | h0
      · exact hf (hj0 p h0.symm)
      · have h' : 0 < δ * (p.2 : ℝ) := mul_pos hδ h0
        have hor : j p ∈ A.hypPart true ∨ j p ∈ A.hypPart false := by
          rcases hσ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; rw [qt _ (hjs p), hjt p, h1, h2]; linarith
          · right; rw [qf _ (hjs p), hjt p, h1, h2]; linarith
        have hn := fun h => (hκb p).2 (subset_closure h)
        cases b
        · exact subset_closure (hor.resolve_left hn)
        · exact subset_closure (hor.resolve_right hn)
  -- the half with `0 ≤ x`
  have hh : ∀ p : Circle × Ico (0 : ℝ) 1, (p.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := fun p => ⟨by linarith [p.2.2.1], p.2.2.2⟩
  let H : Circle × Ico (0 : ℝ) 1 ≃ₜ j ⁻¹' closure (A.hypPart b) :=
    { toFun := fun p => ⟨(p.1, ⟨p.2, hh p⟩), (hjc _).2 p.2.2.1⟩
      invFun := fun q => (q.1.1, ⟨q.1.2, (hjc _).1 q.2, q.1.2.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨(closure (A.hypPart b)).restrictPreimage j ∘ H, (hjo.restrictPreimage _).comp H.isOpenEmbedding, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact hj0 _ rfl
  · obtain ⟨l, hl⟩ := hJs (Θ x) s hs0 (hZht x hx)
    refine ⟨e l, Subtype.ext ?_⟩
    show Θ.symm (J (e.symm (e l), a ⟨0, _⟩)) = x
    have h0 : ∀ h, a ⟨0, h⟩ = ⟨s, hs0⟩ := fun h => Subtype.ext (show s + σ * δ * 0 = s by rw [mul_zero, add_zero])
    rw [h0, e.symm_apply_apply, hl, Θ.left_inv (hZs hx)]

/-- **The closures of `ℍ²₊(Σ)` and of `ℍ²₋(Σ)` are closed discs**, `Σ` as in the key lemma of the surgery (`GX.SurgeryExample.IsKeySphere`): the frontier of `ℍ²_b(Σ)` is a circle, and every homeomorphism `ψ` of it onto the unit circle extends to a homeomorphism of the closure of `ℍ²_b(Σ)` onto the closed unit disc, in which only the frontier goes to the unit circle. -/
theorem closure_hypPart {θ : ℝ} (hA : IsKeySphere A θ) (b : Bool) :
    Nonempty (frontier (A.hypPart b) ≃ₜ Circle) ∧ ∀ ψ : frontier (A.hypPart b) ≃ₜ Circle, ∃ h : closure (A.hypPart b) ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : frontier (A.hypPart b), (h ⟨z, frontier_subset_closure z.2⟩ : ℂ) = ψ z) ∧ ∀ x, ‖(h x : ℂ)‖ = 1 ↔ (x : S) ∈ frontier (A.hypPart b) := by
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hA.angle
  have hS := hA.regular
  haveI := hS.surface.1.t2Space
  haveI : CompactSpace S := hS.sphere.some.symm.compactSpace
  obtain ⟨-, -, ⟨L, _, C, ⟨Δ⟩, hp, hC⟩, -⟩ := iso_suspension hS hP hf he hθ
  obtain ⟨T', Hm', Hp', Cm', Cp', hP', ⟨φ, hφ⟩, hΘ⟩ := GX.AnnulusCollar.iso_suspension_collar hS hP hf he hθ C Δ hp hC
  obtain ⟨Θ, k1, k2, -, -, k3, k4, -, k5⟩ := hΘ φ hφ
  have ep : Hp = A.hypPart true := by rw [← A.sUnion_hypRegions, hP.future, sUnion_singleton]
  have em : Hm = A.hypPart false := by rw [← A.sUnion_hypRegions, hP.past, sUnion_singleton]
  have hph : A.photonPart ⊆ Θ.source := by
    rw [hP.photons]; exact union_subset ((hP.adj_past.subset.trans inter_subset_left).trans k1) ((hP.adj_future.subset.trans inter_subset_left).trans k1)
  have hph' : Δ.suspStructure.photonPart ⊆ Θ.target := by
    rw [hP'.photons]; exact union_subset ((hP'.adj_past.subset.trans inter_subset_left).trans k2) ((hP'.adj_future.subset.trans inter_subset_left).trans k2)
  -- the two circles, by the sign
  obtain ⟨hc, hc', hu, ⟨ψ₀⟩, hD⟩ : Disjoint (frontier (A.hypPart b)) (frontier (A.hypPart !b)) ∧ Disjoint (frontier (A.hypPart b)) (A.hypPart !b) ∧ A.photonPart = frontier (A.hypPart b) ∪ frontier (A.hypPart !b) ∧
      Nonempty (frontier (A.hypPart b) ≃ₜ Circle) ∧ Nonempty (A.hypPart b ≃ₜ EuclideanSpace ℝ (Fin 2)) := by
    have cp : frontier (A.hypPart true) = Cp := ep ▸ hP.frontier_future
    have cm : frontier (A.hypPart false) = Cm := em ▸ hP.frontier_past
    have hd : ∀ {Z : Set S} (c : Bool), Z ⊆ A.photonPart → Disjoint Z (A.hypPart c) := fun c hZ => Set.disjoint_left.2 fun x hx hx' => hZ hx (by cases c; exacts [Or.inl (Or.inr hx'), Or.inl (Or.inl hx')])
    cases b
    · show Disjoint (frontier (A.hypPart false)) (frontier (A.hypPart true)) ∧ Disjoint (frontier (A.hypPart false)) (A.hypPart true) ∧ A.photonPart = frontier (A.hypPart false) ∪ frontier (A.hypPart true) ∧ _
      rw [cp, cm]
      exact ⟨hP.disjoint, hd _ (hP.photons ▸ subset_union_left), hP.photons, hP.adj_past.circle, em ▸ hP.disc_past.2⟩
    · show Disjoint (frontier (A.hypPart true)) (frontier (A.hypPart false)) ∧ Disjoint (frontier (A.hypPart true)) (A.hypPart false) ∧ A.photonPart = frontier (A.hypPart true) ∪ frontier (A.hypPart false) ∧ _
      rw [cp, cm]
      exact ⟨hP.disjoint.symm, hd _ (hP.photons ▸ subset_union_right), hP.photons.trans (union_comm _ _), hP.adj_future.circle, ep ▸ hP.disc_future.2⟩
  have hconn : IsConnected (frontier (A.hypPart b)) := isConnected_iff_connectedSpace.2 (ψ₀.symm.surjective.connectedSpace ψ₀.symm.continuous)
  obtain ⟨c, hco, hcZ⟩ := exists_collar Δ hp k3 k4 k5 hph hph' hconn isClosed_frontier isClosed_frontier hc hu frontier_subset_closure
    (by rw [closure_eq_self_union_frontier]; exact hc'.union_right hc)
  haveI : CompactSpace (closure (A.hypPart b)) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hZ0 : range (fun u => c (u, o)) = {x : closure (A.hypPart b) | (x : S) ∈ frontier (A.hypPart b)} := ext fun x => hcZ x
  have hint : ∀ x ∈ closure (A.hypPart b), x ∉ frontier (A.hypPart b) → x ∈ A.hypPart b := fun x hx hx' => by
    rw [closure_eq_self_union_frontier] at hx; exact hx.resolve_right hx'
  have hint' : ∀ x ∈ A.hypPart b, x ∉ frontier (A.hypPart b) := fun x hx hx' => by
    rw [(A.isOpen_hypPart b).frontier_eq] at hx'; exact hx'.2 hx
  let r : (({x | (x : S) ∈ frontier (A.hypPart b)}ᶜ : Set (closure (A.hypPart b)))) ≃ₜ A.hypPart b :=
    { toFun := fun x => ⟨x.1.1, hint _ x.1.2 x.2⟩
      invFun := fun x => ⟨⟨x.1, subset_closure x.2⟩, hint' _ x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q : {x : closure (A.hypPart b) | (x : S) ∈ frontier (A.hypPart b)} ≃ₜ frontier (A.hypPart b) :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, frontier_subset_closure x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨ψ₀⟩, fun ψ => ?_⟩
  obtain ⟨h, h1, h2⟩ := exists_homeo_extending hco hZ0 (hD.map fun d => (r.trans d).trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph) (q.trans ψ)
  exact ⟨h, fun z => h1 (q.symm z), h2⟩

/-- `closure_hypPart` in the words of the picture `(T, ℍ²₋, ℍ²₊, C₋, C₊)` of `Σ`, any such picture: the closures of `Hp = ℍ²₊(Σ)` and of `Hm = ℍ²₋(Σ)` are closed discs, by homeomorphisms that extend any coordinates on the circles of photons `C₊`, `C₋`. -/
theorem closure_discs {θ : ℝ} (hA : IsKeySphere A θ) {T Hm Hp Cm Cp : Set S} (hP : Thierry.RegularPicture A T Hm Hp Cm Cp) :
    (∀ ψ : Cp ≃ₜ Circle, ∃ h : closure Hp ≃ₜ closedBall (0 : ℂ) 1, (∀ (z : S) (hz : z ∈ Cp) (hz' : z ∈ closure Hp), (h ⟨z, hz'⟩ : ℂ) = ψ ⟨z, hz⟩) ∧ ∀ x, ‖(h x : ℂ)‖ = 1 ↔ (x : S) ∈ Cp) ∧
      ∀ ψ : Cm ≃ₜ Circle, ∃ h : closure Hm ≃ₜ closedBall (0 : ℂ) 1, (∀ (z : S) (hz : z ∈ Cm) (hz' : z ∈ closure Hm), (h ⟨z, hz'⟩ : ℂ) = ψ ⟨z, hz⟩) ∧ ∀ x, ‖(h x : ℂ)‖ = 1 ↔ (x : S) ∈ Cm := by
  have ep : Hp = A.hypPart true := by rw [← A.sUnion_hypRegions, hP.future, sUnion_singleton]
  have em : Hm = A.hypPart false := by rw [← A.sUnion_hypRegions, hP.past, sUnion_singleton]
  have cp := hP.frontier_future
  have cm := hP.frontier_past
  subst ep em cp cm
  refine ⟨fun ψ => ?_, fun ψ => ?_⟩
  · obtain ⟨h, h1, h2⟩ := (closure_hypPart hA true).2 ψ
    exact ⟨h, fun z hz _ => h1 ⟨z, hz⟩, h2⟩
  · obtain ⟨h, h1, h2⟩ := (closure_hypPart hA false).2 ψ
    exact ⟨h, fun z hz _ => h1 ⟨z, hz⟩, h2⟩

/-- **Instance**, every `θ > 0`: a `Σ` as in the key lemma with three singular points, the third a regular point declared singular (cone angle `2π`), of picture `(T, Hm, Hp, C₋, C₊)`, and homeomorphisms of the closures of its two hyperbolic parts onto the closed unit disc. -/
theorem instance_closure_discs {θ : ℝ} (hθ : 0 < θ) : ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularHSStructure S) (T Hm Hp Cm Cp : Set S), IsKeySphere A θ ∧ Thierry.RegularPicture A T Hm Hp Cm Cp ∧
    (∃ a₁ ∈ A.sing, ∃ a₂ ∈ A.sing, ∃ a₃ ∈ A.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧ Nonempty (closure Hp ≃ₜ closedBall (0 : ℂ) 1) ∧ Nonempty (closure Hm ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨S, _, B, x, -, hK, h3, -⟩ := instance_three_lines hθ
  obtain ⟨T, Hm, Hp, Cm, Cp, -, hP, -⟩ := hK.angle
  obtain ⟨h1, h2⟩ := closure_discs hK hP
  obtain ⟨ψ⟩ := hP.adj_future.circle
  obtain ⟨ψ'⟩ := hP.adj_past.circle
  exact ⟨S, inferInstance, B.toSingular, T, Hm, Hp, Cm, Cp, hK, hP, h3, ⟨(h1 ψ).choose⟩, ⟨(h2 ψ').choose⟩⟩

end Hyperbolic

end GX.CollaredDisc
