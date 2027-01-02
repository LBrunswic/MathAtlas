import GX.BBS.SurgerySeveralSlice

/-!
# The exchanged surface is a Cauchy surface

Research target `T-gx-surgery-several-particles` (`roadmap/roadmap.toml`), second file of four, for `thm:freedom` of `lectures/particles/13-anti-de-sitter.tex`. No ledger label is claimed. 0 `sorry`.

> A causal curve of `M_Σ` which comes from the past of `o` crosses this disc, and the other ones, followed to the past, are outside `I⁻(o)` and are causal curves of `M`. (proof of `thm:freedom`)

## Main declarations (namespace `GX.SurgerySeveral`)

* `IsExchange`, **the exchange of both cones**: `X` is `M ∖ (J⁺(p) ∪ J⁻(p))` glued with a tube of `e(Σ)` along what is in neither cone. So nothing of `M` is lost but the two closed cones of `p`, and the past cone of `e(Σ)` is there on the length of the tube.
* `joined i K Y E`: the set of `X` which is `Y` in `M` and `E` in the tube. With `Y = Z ∪ I⁺(Z)` and `Y = I⁺(Z)` it gives what is not before, and what is after, **the exchanged surface**: `Z` outside the past cone, the slice of `e(Σ)` in it. `IsExchange.smooth`: it is smooth and space-like. `IsExchange.cross`: every causal curve of `X` crosses it in one direction only.
* `IsExchange.before_`, **the spacetime which is not after the collision**: `X` less the closed future cone. It has particles only (`isParticleStructure_before`), and no closed causal curve (`isCausal`). `IsExchange.stay`: a causal curve of it which is once in `M` does not enter the past cone afterwards.
* `IsExchange.isCauchySurfaceV_surface`, **the initial surface**: the exchanged surface `IsExchange.surface` is a Cauchy surface of this spacetime.
* `exists_end`, `exists_start`, `extensible_of_end`, `extensible_of_start`: in a globally hyperbolic spacetime, a causal curve which is never after a Cauchy surface has an end in the future; a causal curve with an end goes on.

## The proof

*The surface is met.* Let a causal curve of the spacetime before the collision miss the surface. It is always before it, or always after it, since it crosses in one direction only. If it is before, follow it to the future: either it is in the past cone for ever, and it stays in a compact set without the vertex, where the time of the model increases, so it goes on; or it is in `M` from an instant
on, before `Z`, and it has an end in `M`, which is not in the cones of `p`, so it goes on. If it is after, follow it to the past: either it enters the past cone, and it stays in the compact part which is after the slice; or it is in `M` all the time, after `Z`, and it has an end in `M`. This end can be on the past cone of light of `p`, and there the past cone of `e(Σ)` is glued: it goes on.

## Hypothesis checklist

| the target | here |
|---|---|
| « the spacetime in which both cones of `p` are replaced » | ✓ `IsExchange`; the past cone of `e(Σ)` is truncated, SCOPE (a) |
| « a Cauchy surface of it before the collision, obtained from `Z` by exchanging its disc » | ✓ `IsExchange.surface` |

## SCOPE (disclosed)

* **(a)** In `M ∖ J⁻(p)` everything is kept. The new past cone goes only to the bottom of the tube; below it, the spacetime ends. It is globally hyperbolic all the same. Nothing is said of its extensions to the past.
* **(b)** `IsExchange` is a list of data; it exists by `exists_exchange` (`SurgerySeveralScatter.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. `isParticleStructure_before` follows `GX.SurgeryAnyCollision.exists_universe`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SurgerySlice GX.SliceFlat
open GX.SingularChartStructure GX.CylindricalRetract GX.CauchySmoothing GX.CollisionGlue GX.CollisionCauchy GX.ConeValue GX.InextensibleCurves
open GX.ConeSlice GX.ConeSliceSmooth GX.AnnulusCollar GX.SmoothGraph GX.RadialGraph GX.SurgeryAnyCollision
open GX.AnnulusNormalForm (leafSign leafSign_sq)

namespace GX.SurgerySeveral

universe u v

local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Curves through two open pieces -/

section Pieces

variable {X : Type*} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {N : Type*} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {i : N → X} {E F : Set X} {γ : ℝ → X}

/-- On an open set in which every causal curve crosses in one direction only, this is seen near every parameter. -/
theorem locCross_of_open {O : Set X} (hO : IsOpen O) (hγ : Ax.IsCurve (KLe (-1)) γ) (h : ∀ γ', Ax.IsCurve (KLe (-1)) γ' → (∀ s ∈ Icc (0 : ℝ) 1, γ' s ∈ O) → CrossStep E F γ' 0 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hsO : γ s ∈ O) : LocCross E F γ s := by
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (hO.mem_nhds hsO)
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rcases h12.eq_or_lt with e | h12
  · exact Or.inl (by rw [e])
  have h1 := h _ (hγ.comp_affine h₁.2.1 h12 h₂.2.2) fun u hu => hw _ (parWin_ordConnected h₁ h₂ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩)
  simpa [CrossStep] using h1

/-- An isometric embedding has an inverse on its image, which carries the causal curves of the image. -/
theorem exists_inv_curve (hi : A₀.IsIsometricEmbedding Ax i) : ∃ g : X → N, (∀ x, g (i x) = x) ∧ ContinuousOn g (range i) ∧
    ∀ γ : ℝ → X, Ax.IsCurve (KLe (-1)) γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range i) → A₀.IsCurve (KLe (-1)) (g ∘ γ) := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := hi
  have ht : ∀ y ∈ range (ψ : N → X), y ∈ ψ.target := by rintro _ ⟨x, rfl⟩; exact ψ.map_source (hs ▸ mem_univ x)
  exact ⟨ψ.symm, fun x => ψ.left_inv (hs ▸ mem_univ x), ψ.continuousOn_symm.mono ht, fun γ hγ h => hψ.symm.isCurve (isKInvariant_kle _) hγ fun s hs => ht _ (h s hs)⟩

end Pieces

/-! ## 2. The exchanged surface, and its two sides -/

section Exchange

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)} {Z : Set M}

/-- What is at, or after, the flat part of a surface just before `p`. -/
theorem IsSurfaceBefore.sides (hA : A.IsParticleStructure) (hT : IsDoubleTube A C ψ p r₀) (hb : IsSurfaceBefore A C ψ p r₀ d Z) {w : ParticleSpace θ} (h1 : |w.1| ≤ r₀) (h2 : rad w.2 ≤ r₀) :
    (ψ.symm w ∈ Z ∪ C.Iplus ⊤ Z ↔ -d ≤ w.1) ∧ (ψ.symm w ∈ C.Iplus ⊤ Z ↔ -d < w.1) := by
  have hC := hb.cauchy.1.1
  obtain ⟨-, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA hC hb.cauchy.1.2.2.2.2.1 hb.cauchy.1.2.2.2.2.2
  have hiso := (ParticleChart.isStaticChart_of_isIso hT.iso).iso C hC
  obtain ⟨t, y⟩ := w
  change |t| ≤ r₀ at h1
  change rad y ≤ r₀ at h2
  show (_ ↔ -d ≤ t) ∧ (_ ↔ -d < t)
  have hd := hb.pos
  have hZ : ψ.symm (-d, y) ∈ Z := (hb.flat (-d, y) (by rw [abs_neg, abs_of_pos hd.1]; exact hd.2.le) h2).2 rfl
  have hseg : ∀ a b : ℝ, |a| ≤ r₀ → |b| ≤ r₀ → ∀ τ ∈ Icc a b, (τ, y) ∈ ψ.target := fun a b ha hb' τ hτ => hT.target ⟨abs_le.2 ⟨(abs_le.1 ha).1.trans hτ.1, hτ.2.trans (abs_le.1 hb').2⟩, h2⟩
  have hdr : |(-d)| ≤ r₀ := by rw [abs_neg, abs_of_pos hd.1]; exact hd.2.le
  rcases lt_trichotomy t (-d) with h | h | h
  · have h3 : ψ.symm (t, y) ∈ C.Iminus ⊤ Z := ⟨_, hZ, GX.CylindricalCaps.lt_vertical hiso y h (hseg _ _ h1 hdr)⟩
    have h4 : ψ.symm (t, y) ∉ C.Iplus ⊤ Z := fun h4 => disjoint_left.1 hs.disjoint h3 h4
    have h5 : ψ.symm (t, y) ∉ Z := fun h5 => disjoint_left.1 hs.disjoint_past h3 h5
    exact ⟨iff_of_false (fun h6 => h6.elim h5 h4) (not_le.2 h), iff_of_false h4 (not_lt.2 h.le)⟩
  · subst h
    exact ⟨iff_of_true (Or.inl hZ) le_rfl, iff_of_false (fun h4 => disjoint_left.1 hs.disjoint_future hZ h4) (lt_irrefl _)⟩
  · have h3 : ψ.symm (t, y) ∈ C.Iplus ⊤ Z := ⟨_, hZ, GX.CylindricalCaps.lt_vertical hiso y h (hseg _ _ hdr h1)⟩
    exact ⟨iff_of_true (Or.inr h3) h.le, iff_of_true h3 h⟩

variable {hA : A.IsParticleStructure} {hZ : A.IsCauchySurfaceFor C Z} {Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : offCones hA hZ p → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

/-- **The data of the exchange**: a tube of `p`, a surface just before `p`, a model of `e(Σ)` with a slice, and the gluing `X` of the tube of `e(Σ)` to `M` less both cones of `p`. -/
structure IsExchange (hA : A.IsParticleStructure) (hZ : A.IsCauchySurfaceFor C Z) (ψ : OpenPartialHomeomorph M (ParticleSpace θ)) (p : M) (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (β : Set Bool)
    (J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)) (V : Susp S → 𝕄) (r₀ d : ℝ) (E F : Set (Susp S)) (Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)) (Ax : SingularKStructure (-1) X) (i : offCones hA hZ p → X)
    (K : OpenPartialHomeomorph (Susp S) X) (p₀ : X) : Prop where
  tube : IsDoubleTube A C ψ p r₀
  before : IsSurfaceBefore A C ψ p r₀ d Z
  lifted : IsLiftedSingularHSSurface S B
  timelike : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.singPiece (hypPiece b)
  sphere : Nonempty (S ≃ₜ Sph2)
  model : IsModel B ω β J V
  slice : IsSlice B J V r₀ d E F
  source : Φ.source = {z | z ∈ SurgeryAnyCollision.tube V r₀ r₀ ∧ |tm (V z)| < rd (V z)}
  place : ∀ z ∈ Φ.source, z ∈ J.source ∧ ((Φ z : offCones hA hZ p) : M) = ψ.symm (J z)
  reach : ∀ x : offCones hA hZ p, (x : M) ∈ ψ.source → |(ψ x).1| < r₀ → rad (ψ x).2 < r₀ → ∃ z ∈ Φ.source, Φ z = x
  glued : IsGlued (A.restrictOpens (offCones hA hZ p)) B V r₀ r₀ Φ Ax i K p₀

/-- The set of `X` which is `Y` in `M` and `E` in the tube of `e(Σ)`. -/
def joined (i : offCones hA hZ p → X) (K : OpenPartialHomeomorph (Susp S) X) (Y : Set M) (E : Set (Susp S)) : Set X := i '' (Subtype.val ⁻¹' Y) ∪ K '' (K.source ∩ E)

namespace IsExchange

variable (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀)
include H

theorem compactSpace : CompactSpace S := H.sphere.some.symm.compactSpace

theorem t2 : T2Space X := H.glued.spacetime.1.t2Space

theorem pos : 0 < r₀ ∧ r₀ ≤ r₀ ∧ r₀ < Real.pi / 2 := ⟨H.tube.small.1, le_rfl, H.tube.small.2⟩

theorem inj : Function.Injective i := H.glued.emb.isOpenEmbedding.injective

/-- The two readings agree: what is not before, or after, the surface. -/
theorem compat : ∀ z ∈ Φ.source, (((Φ z : offCones hA hZ p) : M) ∈ Z ∪ C.Iplus ⊤ Z ↔ z ∈ E) ∧ (((Φ z : offCones hA hZ p) : M) ∈ C.Iplus ⊤ Z ↔ z ∈ F) := fun z hz => by
  obtain ⟨h1, h2⟩ := H.place z hz
  have h3 := hz
  rw [H.source] at h3
  obtain ⟨k1, k2⟩ := H.model.coord z h1
  obtain ⟨k3, k4⟩ := H.slice.read z h1 h3.2
  obtain ⟨k5, k6⟩ := H.before.sides hA H.tube (w := J z) (by rw [k1]; exact h3.1.1.le) (by rw [k2]; exact h3.1.2.le)
  rw [h2, k5, k6, k1, k3, k4]; exact ⟨Iff.rfl, Iff.rfl⟩

variable {Y : Set M} {E' : Set (Susp S)}

theorem mem_joined_i (hY : ∀ z ∈ Φ.source, (((Φ z : offCones hA hZ p) : M) ∈ Y ↔ z ∈ E')) {n : offCones hA hZ p} : i n ∈ joined i K Y E' ↔ (n : M) ∈ Y := by
  constructor
  · rintro (⟨n', h1, h2⟩ | ⟨z, ⟨h1, h2⟩, h3⟩)
    · exact H.inj h2 ▸ h1
    · have h4 := (H.glued.mem_iff z h1).1 (h3 ▸ mem_range_self n)
      rw [H.glued.glue z h4] at h3
      rw [← H.inj h3]; exact (hY z h4).2 h2
  · exact fun h => Or.inl ⟨n, h, rfl⟩

theorem mem_joined_K (hY : ∀ z ∈ Φ.source, (((Φ z : offCones hA hZ p) : M) ∈ Y ↔ z ∈ E')) {z : Susp S} (hz : z ∈ K.source) : K z ∈ joined i K Y E' ↔ z ∈ E' := by
  constructor
  · rintro (⟨n, h1, h2⟩ | ⟨z', ⟨h1, h2⟩, h3⟩)
    · have h4 := (H.glued.mem_iff z hz).1 (h2 ▸ mem_range_self n)
      rw [H.glued.glue z h4] at h2
      refine (hY z h4).1 ?_
      rw [← H.inj h2]; exact h1
    · exact K.injOn h1 hz h3 ▸ h2
  · exact fun h => Or.inr ⟨z, ⟨hz, h⟩, rfl⟩

omit H in
theorem isOpen_joined (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀) (h1 : IsOpen Y) (h2 : IsOpen E') : IsOpen (joined i K Y E') :=
  (H.glued.emb.isOpenEmbedding.isOpenMap _ (h1.preimage continuous_subtype_val)).union (K.isOpen_image_of_subset_source (K.open_source.inter h2) inter_subset_left)

/-- What is not before the exchanged surface, and what is after it. -/
theorem isOpen_afterX : IsOpen (joined i K (C.Iplus ⊤ Z) F) := isOpen_joined H C.isOpen_Iplus H.slice.isOpen

theorem isClosed_sinceX : IsClosed (joined i K (Z ∪ C.Iplus ⊤ Z) E) := by
  obtain ⟨h0, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA H.before.cauchy.1.1 H.before.cauchy.1.2.2.2.2.1 H.before.cauchy.1.2.2.2.2.2
  have h1 : (joined i K (Z ∪ C.Iplus ⊤ Z) E)ᶜ = joined i K (C.Iminus ⊤ Z) Eᶜ := by
    have hP : ∀ x : M, x ∈ C.Iminus ⊤ Z ↔ x ∉ Z ∪ C.Iplus ⊤ Z := fun x => by
      constructor
      · exact fun h2 h3 => h3.elim (disjoint_left.1 hs.disjoint_past h2) (disjoint_left.1 hs.disjoint h2)
      · intro h2
        have h3 : x ∈ C.Iminus ⊤ Z ∪ Z ∪ C.Iplus ⊤ Z := h0 ▸ mem_univ x
        rcases h3 with (h3 | h3) | h3
        exacts [h3, absurd (Or.inl h3) h2, absurd (Or.inr h3) h2]
    have hc : ∀ z ∈ Φ.source, (((Φ z : offCones hA hZ p) : M) ∈ C.Iminus ⊤ Z ↔ z ∈ Eᶜ) := fun z hz => by rw [hP, (H.compat z hz).1]; rfl
    ext x
    rcases H.glued.cover x with ⟨n, rfl⟩ | hx
    · rw [mem_compl_iff, H.mem_joined_i fun z hz => (H.compat z hz).1, H.mem_joined_i hc, hP]
    · rw [← K.right_inv hx, mem_compl_iff, H.mem_joined_K (fun z hz => (H.compat z hz).1) (K.map_target hx), H.mem_joined_K hc (K.map_target hx)]; rfl
  rw [← isOpen_compl_iff, h1]
  exact isOpen_joined H C.isOpen_Iminus H.slice.isClosed.isOpen_compl

theorem after_subset : joined i K (C.Iplus ⊤ Z) F ⊆ joined i K (Z ∪ C.Iplus ⊤ Z) E :=
  union_subset_union (image_mono fun _ h => Or.inr h) (image_mono fun _ h => ⟨h.1, H.slice.subset h.2⟩)

/-- **The exchanged surface is crossed in one direction only** by the causal curves of `X`. -/
theorem locCross {γ : ℝ → X} (hγ : Ax.IsCurve (KLe (-1)) γ) {s : ℝ} (hs' : s ∈ Icc (0 : ℝ) 1) : LocCross (joined i K (Z ∪ C.Iplus ⊤ Z) E) (joined i K (C.Iplus ⊤ Z) F) γ s := by
  have hC := H.before.cauchy.1.1
  obtain ⟨-, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA hC H.before.cauchy.1.2.2.2.2.1 H.before.cauchy.1.2.2.2.2.2
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases hx : γ s ∈ range i
  · refine locCross_of_open H.glued.emb.isOpenEmbedding.isOpen_range hγ (fun γ' hγ' hin => ?_) hs' hx
    obtain ⟨g, hg, -, hg'⟩ := exists_inv_curve H.glued.emb
    have h1 := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (hg' γ' hγ' hin)
    have h2 := le_of_curve hC h1 le_rfl zero_le_one le_rfl
    obtain ⟨n₀, e₀⟩ := hin 0 i0
    obtain ⟨n₁, e₁⟩ := hin 1 i1
    have h2 : C.le ⊤ (g (γ' 0) : M) (g (γ' 1) : M) := h2
    rw [← e₀, ← e₁, hg, hg] at h2
    unfold CrossStep
    rw [← e₀, ← e₁, H.mem_joined_i fun z hz => (H.compat z hz).1, H.mem_joined_i fun z hz => (H.compat z hz).2]
    by_cases h3 : (n₀ : M) ∈ Z ∪ C.Iplus ⊤ Z
    · rcases hs.future _ _ h2 h3 with h4 | h4
      · exact Or.inl (by rw [Subtype.ext h4])
      · exact Or.inr fun _ => h4
    · exact Or.inr fun h4 => absurd h4 h3
  · have hx := (H.glued.cover _).resolve_left hx
    refine locCross_of_open K.open_target hγ (fun γ' hγ' hin => ?_) hs' hx
    have h1 := H.slice.cross _ (H.glued.iso.symm.isCurve (isKInvariant_kle _) hγ' hin)
    have h0 := K.map_target (hin 0 i0)
    have h1' := K.map_target (hin 1 i1)
    unfold CrossStep
    rw [← K.right_inv (hin 0 i0), ← K.right_inv (hin 1 i1), H.mem_joined_K (fun z hz => (H.compat z hz).1) h0, H.mem_joined_K (fun z hz => (H.compat z hz).2) h1']
    exact h1.imp (fun h => congrArg K h) id

theorem cross {γ : ℝ → X} (hγ : Ax.IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : CrossStep (joined i K (Z ∪ C.Iplus ⊤ Z) E) (joined i K (C.Iplus ⊤ Z) F) γ a b :=
  cross_of_loc H.after_subset ha hab hb fun _ hs => H.locCross hγ ⟨ha.trans hs.1, hs.2.trans hb⟩

/-- **The exchanged surface is smooth and space-like.** -/
theorem smooth : IsSmoothSpacelikeSurface Ax (joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F) := by
  obtain ⟨-, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA H.before.cauchy.1.1 H.before.cauchy.1.2.2.2.2.1 H.before.cauchy.1.2.2.2.2.2
  refine isSmoothSpacelikeSurface_of_clausesAt (H.isClosed_sinceX.sdiff H.isOpen_afterX) fun x hx => ?_
  rcases H.glued.cover x with ⟨n, rfl⟩ | hxK
  · have hM : ∀ n : offCones hA hZ p, i n ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F ↔ (n : M) ∈ Z := fun n => by
      rw [Set.mem_sdiff, H.mem_joined_i fun z hz => (H.compat z hz).1, H.mem_joined_i fun z hz => (H.compat z hz).2]
      exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.1 hs.disjoint_future h⟩⟩
    have hnZ := (hM n).1 hx
    haveI : Nonempty (offCones hA hZ p) := ⟨n⟩
    obtain ⟨χ, h1, h2, h3⟩ := (A.isIsometricEmbedding_restrictOpens (offCones hA hZ p))
    obtain ⟨χ', h1', h2', h3'⟩ := H.glued.emb
    have h4 := smoothClausesAt_of_surface (isSmoothSpacelikeSurface_iff.2 ⟨H.before.cauchy.1.2.1, H.before.cauchy.2⟩) hnZ
    have hχ : ∀ n, χ n = (n : M) := fun n => congrFun h2 n
    have hχ' : ∀ n, χ' n = i n := fun n => congrFun h2' n
    have hnt : (n : M) ∈ χ.target := by rw [← hχ]; exact χ.map_source (h1 ▸ mem_univ n)
    have h5 := GX.SurgerySlab.smoothClausesAt_image (h3.symm.trans h3') (z := (n : M)) (by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hnt, h1' ▸ mem_univ _⟩) hnZ h4
    have e1 : (χ.symm.trans χ') (n : M) = i n := by
      show χ' (χ.symm (n : M)) = i n
      rw [← hχ n, χ.left_inv (h1 ▸ mem_univ n), hχ']
    rw [e1] at h5
    refine smoothClausesAt_congr H.glued.emb.isOpenEmbedding.isOpen_range (mem_range_self n) (fun w hw => ?_) h5
    obtain ⟨m, rfl⟩ := hw
    rw [hM m]
    constructor
    · refine fun hm => ⟨m, ⟨hm, ?_⟩, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source]
        exact ⟨by rw [← hχ]; exact χ.map_source (h1 ▸ mem_univ m), h1' ▸ mem_univ _⟩
      · show χ' (χ.symm (m : M)) = i m
        rw [← hχ m, χ.left_inv (h1 ▸ mem_univ m), hχ']
    · rintro ⟨y, ⟨hy, hy'⟩, h6⟩
      rw [OpenPartialHomeomorph.trans_source] at hy'
      have h6 : χ' (χ.symm y) = i m := h6
      rw [hχ'] at h6
      have h7 := H.inj h6
      have h8 : χ (χ.symm y) = y := χ.right_inv hy'.1
      rw [h7, hχ] at h8
      rw [h8]; exact hy
  · have hK : ∀ z ∈ K.source, K z ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F ↔ z ∈ E \ F := fun z hz => by
      rw [Set.mem_sdiff, H.mem_joined_K (fun z hz => (H.compat z hz).1) hz, H.mem_joined_K (fun z hz => (H.compat z hz).2) hz]; rfl
    have hz := K.map_target hxK
    have h1 : K.symm x ∈ E \ F := (hK _ hz).1 (by rw [K.right_inv hxK]; exact hx)
    have h2 := GX.SurgerySlab.smoothClausesAt_image H.glued.iso hz h1 (H.slice.smooth _ h1)
    rw [K.right_inv hxK] at h2
    refine smoothClausesAt_congr K.open_target hxK (fun w hw => ?_) h2
    have h3 := K.map_target hw
    constructor
    · exact fun h4 => ⟨K.symm w, ⟨(hK _ h3).1 (by rw [K.right_inv hw]; exact h4), h3⟩, K.right_inv hw⟩
    · rintro ⟨z, ⟨h4, h5⟩, rfl⟩
      exact (hK z h5).2 h4

end IsExchange

end Exchange

/-! ## 3. Ends of causal curves -/

section Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] {C : Causal.Causality M} {I : Set ℝ} {c : ℝ → M} {x : M}

/-- **A causal curve which has an end in the future is extensible.** -/
theorem extensible_of_end (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hl : GX.CauchyTrap.IsLocStatic C) (hc : C.CausalCurveIn ⊤ I c)
    (hx : ∀ U ∈ 𝓝 x, ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → c s ∈ U) : C.Extensible ⊤ I c := by
  haveI := hl.locallyCompactSpace
  obtain ⟨X, _, _, _, e, hxe, he⟩ := hl x
  obtain ⟨K, hK, hKe, hKc⟩ := local_compact_nhds (e.open_source.mem_nhds hxe)
  obtain ⟨s₀, hs₀, h0⟩ := hx K hK
  refine GX.InteractionMaximalInstance.extensible_of_compact_on hC hcaus hl (O₁ := Causal.chartSource e) (f := fun z => (e z).1) (continuous_fst.comp_continuousOn e.continuousOn) (fun y z hyz hne => ?_) hKc hKe hc hs₀ h0
  have h1 := Causal.staticLe.dist_le ((he _ le_rfl _ (C.le_mem_left hyz) _ (C.le_mem_right hyz)).1.1 hyz)
  rcases (dist_nonneg.trans h1).eq_or_lt with h2 | h2
  · refine absurd (e.injOn (C.le_mem_left hyz) (C.le_mem_right hyz) (Prod.ext (by linarith) (dist_le_zero.1 (h1.trans h2.symm.le)))) hne
  · exact sub_pos.1 h2

/-- The same in the past. -/
theorem extensible_of_start (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) (hl : GX.CauchyTrap.IsLocStatic C) (hc : C.CausalCurveIn ⊤ I c)
    (hx : ∀ U ∈ 𝓝 x, ∃ s₀ ∈ I, ∀ s ∈ I, s ≤ s₀ → c s ∈ U) : C.Extensible ⊤ I c := by
  have hd := GX.CauchyReach.LocalInputs.dual ⟨hC, hl⟩
  refine Causal.Causality.Extensible.of_dual_reverse (extensible_of_end (x := x) hd.arc (Causal.Causality.dual_isCausal.2 hcaus) hd.static hc.reverse fun U hU => ?_)
  obtain ⟨s₀, hs₀, h0⟩ := hx U hU
  exact ⟨-s₀, by simpa using hs₀, fun s hs hss => h0 (-s) hs (by linarith)⟩

/-- **A causal curve which is never after the Cauchy surface `Z` has an end in the future**, before `Z` or on it. -/
theorem exists_end [SecondCountableTopology M] {Z : Set M} (hZ : C.IsCauchySurface Z) (hc : C.CausalCurveIn ⊤ I c) (hb : ∀ s ∈ I, ∀ z ∈ Z, ¬ C.le ⊤ z (c s)) :
    ∃ x, (∀ U ∈ 𝓝 x, ∃ s₀ ∈ I, ∀ s ∈ I, s₀ ≤ s → c s ∈ U) ∧ (∀ s ∈ I, C.le ⊤ (c s) x) ∧ ∃ z ∈ Z, C.le ⊤ x z := by
  obtain ⟨L, γ, φ, hγ, hφ, hφL, -, hφc⟩ := exists_inextensible_monotone_of_t1_secondCountable hc
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huZ⟩, -⟩ := hZ L γ hγ
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  have hlt : ∀ s ∈ I, φ s < u := fun s hs => by
    by_contra hn
    refine hb s hs _ huZ ?_
    rw [← hφc s hs]; exact hγ.1.le_of_le hu (hφL hs) (not_lt.1 hn)
  have hbd : BddAbove (φ '' I) := ⟨u, by rintro _ ⟨s, hs, rfl⟩; exact (hlt s hs).le⟩
  have hne : (φ '' I).Nonempty := ⟨_, s₁, hs₁, rfl⟩
  set t := sSup (φ '' I) with ht
  have h1 : ∀ s ∈ I, φ s ≤ t := fun s hs => le_csSup hbd ⟨s, hs, rfl⟩
  have h2 : t ≤ u := csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (hlt s hs).le)
  have htL : t ∈ L := hγ.1.ordConnected.out (hφL hs₁) hu ⟨h1 s₁ hs₁, h2⟩
  refine ⟨γ t, fun U hU => ?_, fun s hs => ?_, γ u, huZ, hγ.1.le_of_le htL hu h2⟩
  · have hcont : ContinuousOn γ (Icc (φ s₁) u) := Causal.CurveOn.continuousOn C.isRelFamily_le (hγ.1.curve _ (hφL hs₁) _ hu)
    obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 (hcont t ⟨h1 s₁ hs₁, h2⟩ hU)
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, h4⟩ := exists_lt_of_lt_csSup hne (show t - ε < sSup (φ '' I) by rw [← ht]; linarith)
    refine ⟨max s₀ s₁, by rcases max_choice s₀ s₁ with e | e <;> rw [e] <;> assumption, fun s hs hss => ?_⟩
    have h5 := hφ hs₀ hs ((le_max_left _ _).trans hss)
    have h6 := hφ hs₁ hs ((le_max_right _ _).trans hss)
    have h7 : γ (φ s) ∈ U := h3 ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h1 s hs], h6, (hlt s hs).le⟩
    rwa [hφc s hs] at h7
  · rw [← hφc s hs]; exact hγ.1.le_of_le (hφL hs) htL (h1 s hs)

/-- **A causal curve which is never before the Cauchy surface `Z` has an end in the past**, after `Z` or on it. -/
theorem exists_start [SecondCountableTopology M] {Z : Set M} (hZ : C.IsCauchySurface Z) (hc : C.CausalCurveIn ⊤ I c) (hb : ∀ s ∈ I, ∀ z ∈ Z, ¬ C.le ⊤ (c s) z) :
    ∃ x, (∀ U ∈ 𝓝 x, ∃ s₀ ∈ I, ∀ s ∈ I, s ≤ s₀ → c s ∈ U) ∧ (∀ s ∈ I, C.le ⊤ x (c s)) ∧ ∃ z ∈ Z, C.le ⊤ z x := by
  obtain ⟨x, h1, h2, h3⟩ := exists_end (C := C.dual) (Causal.Causality.dual_isCauchySurfaceOn.2 hZ) hc.reverse fun s hs z hz => hb (-s) hs z hz
  refine ⟨x, fun U hU => ?_, fun s hs => ?_, h3⟩
  · obtain ⟨s₀, hs₀, h0⟩ := h1 U hU
    exact ⟨-s₀, hs₀, fun s hs hss => by simpa using h0 (-s) (by simpa using hs) (by linarith)⟩
  · have := h2 (-s) (by simpa using hs)
    simpa using this

end Ends

/-! ## 4. The spacetime which is not after the collision, and its Cauchy surface -/

section Before

open GX.InteractionExtension

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)} {Z : Set M}
  {hA : A.IsParticleStructure} {hZ : A.IsCauchySurfaceFor C Z} {Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : offCones hA hZ p → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X}

namespace IsExchange

variable (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀)
include H

theorem tube_of {x : X} (hx : x ∈ K.target) : |tm (V (K.symm x))| < r₀ ∧ rd (V (K.symm x)) < r₀ := by
  have := K.map_target hx
  rwa [H.glued.source] at this

theorem half {x : X} (hx : x ∈ K.target) : |tm (V (K.symm x))| < Real.pi / 2 := (H.tube_of hx).1.trans H.pos.2.2

theorem mem_i_iff {z : Susp S} (hz : z ∈ K.source) : K z ∈ range i ↔ |tm (V z)| < rd (V z) := by
  rw [H.glued.mem_iff z hz, H.source]
  rw [H.glued.source] at hz
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

theorem compat_not : ∀ z ∈ Φ.source, (((Φ z : offCones hA hZ p) : M) ∈ (univ : Set M) ↔ z ∈ {z | tm (V z) < rd (V z)}) := fun z hz => by
  rw [H.source] at hz
  exact iff_of_true trivial ((le_abs_self _).trans_lt hz.2)

/-- **The part of `X` which is not after the collision**: `M` less both cones of `p`, with the open past cone of `e(Σ)`, and its light cone, in the place of those of `p`. -/
def before_ : Opens X := ⟨joined i K univ {z | tm (V z) < rd (V z)}, by
  haveI := H.compactSpace
  exact isOpen_joined H isOpen_univ (isOpen_lt (continuous_tm.comp H.model.continuous) (continuous_rd.comp H.model.continuous))⟩

theorem i_mem (n : offCones hA hZ p) : i n ∈ H.before_ := (H.mem_joined_i H.compat_not).2 trivial

theorem K_mem_iff {z : Susp S} (hz : z ∈ K.source) : K z ∈ H.before_ ↔ tm (V z) < rd (V z) := H.mem_joined_K H.compat_not hz

/-- A point which is not after the collision is in `M`, or in the past cone of `e(Σ)`. -/
theorem past_of {x : X} (hx : x ∈ H.before_) (hi : x ∉ range i) : x ∈ K.target ∧ rd (V (K.symm x)) ≤ -tm (V (K.symm x)) ∧ tm (V (K.symm x)) < 0 := by
  have hxK := (H.glued.cover x).resolve_left hi
  have hz := K.map_target hxK
  have h1 := (H.K_mem_iff hz).1 (by rwa [K.right_inv hxK])
  have h2 : ¬ |tm (V (K.symm x))| < rd (V (K.symm x)) := fun h => hi (by have := (H.mem_i_iff hz).2 h; rwa [K.right_inv hxK] at this)
  have h3 : rd (V (K.symm x)) ≤ -tm (V (K.symm x)) := by
    by_contra hn
    exact h2 (abs_lt.2 ⟨by linarith, h1⟩)
  exact ⟨hxK, h3, by linarith [rd_nonneg (V (K.symm x))]⟩

theorem isParticleStructure_before : (Ax.restrictOpens H.before_).IsParticleStructure := by
  intro x hx
  haveI : Nonempty H.before_ := ⟨x⟩
  have hx' : (x : X) ∈ Ax.sing := hx
  have key : ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), Ax.IsSingLinePointVia (x : X) Δ ∧ Causal.Flat.minkQ ((Γ.pt : HS 2) : 𝕄) < 0 := by
    by_cases hxi : (x : X) ∈ range i
    · obtain ⟨n, hn⟩ := hxi
      obtain ⟨χe, k1, k2, k3⟩ := H.glued.emb
      have k4 : n ∈ χe.source := k1 ▸ mem_univ n
      have k5 : χe n = x := (congrFun k2 n).trans hn
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := (hA.restrictOpens (U := offCones hA hZ p)) n ((k3.1 n k4).1 (k5.symm ▸ hx'))
      refine ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso k3.symm (by rw [← k5]; exact χe.map_source k4) ?_, l2⟩
      rw [← k5, χe.left_inv k4]; exact l1
    · obtain ⟨hxK, h1, h2⟩ := H.past_of x.2 hxi
      have k1 := K.map_target hxK
      have k2 := K.right_inv hxK
      have hzO : K.symm x ∉ (Susp.O : Set (Susp S)) := fun h3 => by rw [H.model.vertex h3, tm_zero] at h2; exact lt_irrefl _ h2
      have hr := Susp.notMem_O_iff.1 hzO
      have hσ : (K.symm x).dir ∈ B.sing := (LiftedSingularHSStructure.mem_kSuspSing_iff_dir (κ := -1) hr).1 ((H.glued.iso.1 _ k1).1 (k2.symm ▸ hx'))
      obtain ⟨L, tL, Γ, Δ, l1, l2⟩ := BigBangFuture.exists_ray_link H.lifted (-1) hσ
      obtain ⟨b, hb⟩ := H.timelike _ hσ
      exact ⟨L, tL, Γ, Δ, isSingLinePointVia_of_isIso H.glued.iso.symm hxK (l2 _ (LiftedSingularHSStructure.mem_suspCone_iff.2 ⟨hr, rfl⟩)),
        minkQ_lt_zero_of_mem_hypPiece ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 hb).2 L tL Γ l1)⟩
  obtain ⟨L, tL, Γ, Δ, h1, h2⟩ := key
  exact ⟨L, tL, Γ, Δ, h1.restrictOpens, h2⟩

/-- **A causal curve which starts in `M` and is never after the collision stays in `M`**: it does not enter the past cone. -/
theorem stay {γ : ℝ → X} (hγ : Ax.IsCurve (KLe (-1)) γ) (hin : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ H.before_) (h0 : γ 0 ∈ range i) : γ 1 ∈ range i := by
  haveI := H.compactSpace
  by_contra hn
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hE : IsCompact (Icc (0 : ℝ) 1 ∩ γ ⁻¹' (range i)ᶜ) := isCompact_Icc.of_isClosed_subset (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc H.glued.emb.isOpenEmbedding.isOpen_range.isClosed_compl) inter_subset_left
  obtain ⟨σ, ⟨hσ, hσO⟩, hmin⟩ := hE.exists_isLeast ⟨1, i1, hn⟩
  have hσ0 : 0 < σ := lt_of_le_of_ne hσ.1 fun e => hσO (e ▸ h0)
  obtain ⟨k1, k2, -⟩ := H.past_of (hin σ hσ) hσO
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hσ (K.open_target.mem_nhds k1)
  obtain ⟨u, hu0, hu1, hu2⟩ : ∃ u, 0 ≤ u ∧ σ - ε < u ∧ u < σ := ⟨max 0 (σ - ε / 2), le_max_left _ _, (by linarith : σ - ε < σ - ε / 2).trans_le (le_max_right _ _), max_lt hσ0 (by linarith)⟩
  have huw : u ∈ parWin σ ε := ⟨⟨hu1, by linarith⟩, hu0, hu2.le.trans hσ.2⟩
  have hsw : σ ∈ parWin σ ε := ⟨⟨by linarith, by linarith⟩, hσ⟩
  have hui : γ u ∈ range i := by
    by_contra h
    exact absurd (hmin ⟨⟨hu0, hu2.le.trans hσ.2⟩, h⟩) (not_le.2 hu2)
  have hK : ∀ s ∈ Icc (0 : ℝ) 1, γ (u + (σ - u) * s) ∈ K.target := fun s hs => hw _ (parWin_ordConnected huw hsw ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩)
  have hcur := H.glued.iso.symm.isCurve (isKInvariant_kle _) (hγ.comp_affine hu0 hu2 hσ.2) hK
  have h1 := H.model.past_stay hcur le_rfl zero_le_one le_rfl (fun s hs => H.half (hK s hs)) (by
    show rd (V (K.symm (γ (u + (σ - u) * 1)))) ≤ -tm (V (K.symm (γ (u + (σ - u) * 1))))
    rw [show u + (σ - u) * 1 = σ by ring]; exact k2)
  have huK := hw u huw
  have h2 := (H.mem_i_iff (K.map_target huK)).1 (by rwa [K.right_inv huK])
  have h1 : rd (V (K.symm (γ (u + (σ - u) * 0)))) ≤ -tm (V (K.symm (γ (u + (σ - u) * 0)))) := h1
  rw [show u + (σ - u) * 0 = u by ring] at h1
  linarith [neg_le_abs (tm (V (K.symm (γ u))))]

/-- The time of the model steps along the causal curves of the tube. -/
theorem step_tube {γ : ℝ → X} (hγ : Ax.IsCurve (KLe (-1)) γ) (hin : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ K.target) : γ 0 = γ 1 ∨ tm (V (K.symm (γ 0))) < tm (V (K.symm (γ 1))) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases H.model.strict _ (H.glued.iso.symm.isCurve (isKInvariant_kle _) hγ hin) 0 1 le_rfl zero_le_one le_rfl fun s hs => H.half (hin s hs) with h | h
  · exact Or.inl (K.symm.injOn (hin 0 i0) (hin 1 i1) h)
  · exact Or.inr h

/-- The Causality of the spacetime which is not after the collision. -/
def caus : Causal.Causality H.before_ := (Ax.restrictOpens H.before_).adsParticleCausality H.isParticleStructure_before

theorem caus_prec : H.caus.toPrecausality = (Ax.restrictOpens H.before_).precausality := rfl

theorem exists_curve {O : Opens H.before_} {x y : H.before_} (h : H.caus.le O x y) :
    ∃ γ : ℝ → H.before_, Ax.IsCurve (KLe (-1)) (fun s => (γ s : X)) ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ O) ∧ γ 0 = x ∧ γ 1 = y := by
  obtain ⟨γ, hγ, h1, h2, h3⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle (-1)) (isLocTrans_kle_of_nonpos (by norm_num))).1 ((le_iff_of_toPrecausality H.caus_prec _ _ _).1 h)
  exact ⟨γ, (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ, h1, h2, h3⟩

theorem stay_le {x y : H.before_} (h : H.caus.le ⊤ x y) (hx : (x : X) ∈ range i) : (y : X) ∈ range i := by
  obtain ⟨γ, hγ, -, rfl, rfl⟩ := H.exists_curve h
  exact H.stay hγ (fun s _ => (γ s).2) hx

/-- In `M`, the causal relation is that of `M`. -/
theorem le_of_le_i {n m : offCones hA hZ p} (h : H.caus.le ⊤ ⟨i n, H.i_mem n⟩ ⟨i m, H.i_mem m⟩) : C.le ⊤ (n : M) (m : M) := by
  obtain ⟨γ, hγ, -, h0, h1⟩ := H.exists_curve h
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, (γ s : X) ∈ range i := fun s hs => by
    rcases hs.1.eq_or_lt with e | e
    · rw [← e, h0]; exact mem_range_self n
    have h2 := H.stay (hγ.comp_affine le_rfl e hs.2) (fun u _ => (γ _).2) (by
      show (γ (0 + (s - 0) * 0) : X) ∈ _
      rw [show (0 : ℝ) + (s - 0) * 0 = 0 by ring, h0]; exact mem_range_self n)
    have h2 : (γ (0 + (s - 0) * 1) : X) ∈ range i := h2
    rwa [show (0 : ℝ) + (s - 0) * 1 = s by ring] at h2
  obtain ⟨g, hg, -, hg'⟩ := exists_inv_curve H.glued.emb
  have h3 := le_of_curve hZ.1 ((isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (hg' _ hγ hin)) le_rfl zero_le_one le_rfl
  have h3 : C.le ⊤ ((g (γ 0) : offCones hA hZ p) : M) ((g (γ 1) : offCones hA hZ p) : M) := h3
  rw [h0, h1] at h3
  have h3 : C.le ⊤ ((g (i n) : offCones hA hZ p) : M) ((g (i m) : offCones hA hZ p) : M) := h3
  rwa [hg, hg] at h3

omit H in
theorem isCausal_M (_ : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀) : C.IsCausal := by
  obtain ⟨τ, -, t2, -⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA ⟨Z, hZ⟩
  exact fun x y h1 h2 => by
    by_contra hn
    exact absurd (t2 x y h1 hn) (not_lt.2 (t2 y x h2 (Ne.symm hn)).le)

/-- **No closed causal curve.** -/
theorem isCausal : H.caus.IsCausal := fun x y h1 h2 => by
  by_cases hx : (x : X) ∈ range i
  · have hy := H.stay_le h1 hx
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    have ex : x = ⟨i n, H.i_mem n⟩ := Subtype.ext hn.symm
    have ey : y = ⟨i m, H.i_mem m⟩ := Subtype.ext hm.symm
    subst ex ey
    have h3 := H.isCausal_M (H.le_of_le_i h1) (H.le_of_le_i h2)
    exact Subtype.ext (congrArg i (Subtype.ext h3))
  · have hy : (y : X) ∉ range i := fun h => hx (H.stay_le h2 h)
    have key : ∀ {a b : H.before_}, H.caus.le ⊤ a b → (b : X) ∉ range i → a = b ∨ tm (V (K.symm a)) < tm (V (K.symm b)) := fun {a b} h hb => by
      obtain ⟨γ, hγ, -, rfl, rfl⟩ := H.exists_curve h
      refine (H.step_tube hγ fun s hs => (H.past_of (γ s).2 fun h3 => hb ?_).1).imp (fun h => Subtype.ext h) id
      rcases hs.2.eq_or_lt with e | e
      · rw [← e]; exact h3
      have h4 := H.stay (hγ.comp_affine hs.1 e le_rfl) (fun u _ => (γ _).2) (by
        show (γ (s + (1 - s) * 0) : X) ∈ _
        rw [show s + (1 - s) * 0 = s by ring]; exact h3)
      have h4 : (γ (s + (1 - s) * 1) : X) ∈ range i := h4
      rwa [show s + (1 - s) * 1 = 1 by ring] at h4
    rcases key h1 hy with h3 | h3
    · exact h3
    rcases key h2 hx with h4 | h4
    · exact h4.symm
    · exact absurd h3 (not_lt.2 h4.le)

theorem localInputs : GX.CauchyReach.LocalInputs H.caus := ⟨GX.SingularChartStructure.causallyArcConnected H.caus_prec, GX.CauchyTrap.isLocStatic_particle H.isParticleStructure_before H.caus_prec⟩

end IsExchange

end Before

/-! ## 5. The exchanged surface is a Cauchy surface -/

section Cauchy

open GX.InteractionExtension

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M}
  {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {ω : S → 𝕄} {β : Set Bool} {J : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} {V : Susp S → 𝕄} {r₀ d : ℝ} {E F : Set (Susp S)} {Z : Set M}
  {hA : A.IsParticleStructure} {hZ : A.IsCauchySurfaceFor C Z} {Φ : OpenPartialHomeomorph (Susp S) (offCones hA hZ p)} {X : Type u} [TopologicalSpace X] {Ax : SingularKStructure (-1) X} {i : offCones hA hZ p → X}
  {K : OpenPartialHomeomorph (Susp S) X} {p₀ : X} {I : Set ℝ}

namespace IsExchange

variable (H : IsExchange hA hZ ψ p B ω β J V r₀ d E F Φ Ax i K p₀)
include H

theorem lift_curve {c : ℝ → H.before_} (hc : H.caus.CausalCurveIn ⊤ I c) (hin : ∀ s ∈ I, (c s : X) ∈ range i) :
    ∃ c' : ℝ → offCones hA hZ p, C.CausalCurveIn ⊤ I (fun s => (c' s : M)) ∧ ∀ s ∈ I, i (c' s) = c s := by
  obtain ⟨g, hg, -, hg'⟩ := exists_inv_curve H.glued.emb
  have hgc : ∀ s ∈ I, i (g (c s)) = c s := fun s hs => by obtain ⟨n, hn⟩ := hin s hs; rw [← hn, hg]
  refine ⟨fun s => g (c s), (InextensibleCurves.causalCurveIn_iff (by norm_num) hZ.1).2 ?_, hgc⟩
  obtain ⟨h1, h2, h3⟩ := (InextensibleCurves.causalCurveIn_iff (by norm_num) H.caus_prec).1 hc
  refine ⟨h1, h2, fun a ha b hb hab => ?_⟩
  have h4 := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (h3 a ha b hb hab)
  exact (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 (hg' _ h4 fun s hs => hin _ (h2.out ha hb ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩))

theorem nhds_i {n : offCones hA hZ p} {U : Set H.before_} (hU : U ∈ 𝓝 (⟨i n, H.i_mem n⟩ : H.before_)) : ∃ W ∈ 𝓝 (n : M), ∀ m : offCones hA hZ p, (m : M) ∈ W → (⟨i m, H.i_mem m⟩ : H.before_) ∈ U := by
  have hc : Continuous fun m : offCones hA hZ p => (⟨i m, H.i_mem m⟩ : H.before_) := H.glued.emb.isOpenEmbedding.continuous.subtype_mk _
  refine ⟨Subtype.val '' ((fun m : offCones hA hZ p => (⟨i m, H.i_mem m⟩ : H.before_)) ⁻¹' U), (offCones hA hZ p).isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds (hc.continuousAt hU), ?_⟩
  rintro m ⟨m', h1, h2⟩
  rw [← Subtype.ext h2]; exact h1

/-- The time of the model, in the part of the spacetime which is in the tube. -/
theorem time_lt {x y : H.before_} (h : H.caus.le ⟨Subtype.val ⁻¹' K.target, K.open_target.preimage continuous_subtype_val⟩ x y) (hne : x ≠ y) : tm (V (K.symm x)) < tm (V (K.symm y)) := by
  obtain ⟨γ, hγ, h1, rfl, rfl⟩ := H.exists_curve h
  exact (H.step_tube hγ h1).resolve_left fun h => hne (Subtype.ext h)

theorem continuousOn_time : ContinuousOn (fun x : H.before_ => tm (V (K.symm x))) (Subtype.val ⁻¹' K.target) := by
  haveI := H.compactSpace
  exact (continuous_tm.comp H.model.continuous).comp_continuousOn (K.continuousOn_symm.comp continuous_subtype_val.continuousOn fun _ h => h)

theorem isCompact_part {Y : Set (Susp S)} (hY : IsCompact Y) (h1 : ∀ z ∈ Y, z ∈ K.source ∧ tm (V z) < rd (V z)) : IsCompact (Subtype.val ⁻¹' (K '' Y) : Set H.before_) := by
  refine (Topology.IsInducing.subtypeVal.isCompact_preimage_iff ?_).2 (hY.image_of_continuousOn (K.continuousOn.mono fun z hz => (h1 z hz).1))
  rintro _ ⟨z, hz, rfl⟩
  rw [Subtype.range_coe]
  exact (H.K_mem_iff (h1 z hz).1).2 (h1 z hz).2

/-- The side of a point of `M`. -/
theorem sides_M : (∀ n : offCones hA hZ p, i n ∉ joined i K (Z ∪ C.Iplus ⊤ Z) E → ∀ z ∈ Z, ¬ C.le ⊤ z (n : M)) ∧
    ∀ n : offCones hA hZ p, i n ∈ joined i K (C.Iplus ⊤ Z) F → ∀ z ∈ Z, ¬ C.le ⊤ (n : M) z := by
  obtain ⟨-, hs, -⟩ := GX.CauchyTrap.sides_and_graph hA H.before.cauchy.1.1 H.before.cauchy.1.2.2.2.2.1 H.before.cauchy.1.2.2.2.2.2
  refine ⟨fun n hn z hz h => ?_, fun n hn z hz h => ?_⟩
  · rw [H.mem_joined_i fun z hz => (H.compat z hz).1] at hn
    rcases hs.future _ _ h (Or.inl hz) with h1 | h1
    · exact hn (Or.inl (h1 ▸ hz))
    · exact hn (Or.inr h1)
  · rw [H.mem_joined_i fun z hz => (H.compat z hz).2] at hn
    rcases hs.past _ _ h (Or.inl hz) with h1 | h1
    · exact disjoint_left.1 hs.disjoint_future (h1 ▸ hz) hn
    · exact disjoint_left.1 hs.disjoint h1 hn

/-- **A causal curve which is before the surface goes on in the future.** -/
theorem extensible_before {c : ℝ → H.before_} (hc : H.caus.CausalCurveIn ⊤ I c) (hb : ∀ s ∈ I, (c s : X) ∉ joined i K (Z ∪ C.Iplus ⊤ Z) E) : H.caus.Extensible ⊤ I c := by
  haveI := H.t2
  haveI := H.compactSpace
  obtain ⟨harc, hstat⟩ := H.localInputs
  by_cases hex : ∃ s₁ ∈ I, (c s₁ : X) ∈ range i
  · obtain ⟨s₁, hs₁, h1⟩ := hex
    have hin : ∀ s ∈ I, s₁ ≤ s → (c s : X) ∈ range i := fun s hs hss => H.stay_le (hc.le_of_le hs₁ hs hss) h1
    have hc₁ : H.caus.CausalCurveIn ⊤ (I ∩ Ici s₁) c := ⟨⟨s₁, hs₁, self_mem_Ici⟩, hc.ordConnected.inter ordConnected_Ici, fun a ha b hb => hc.curve a ha.1 b hb.1⟩
    obtain ⟨c', k1, k2⟩ := H.lift_curve hc₁ fun s hs => hin s hs.1 hs.2
    obtain ⟨x, l1, l2, z, hz, l3⟩ := exists_end hZ.2.2.2.2.2 k1 fun s hs z hz => H.sides_M.1 (c' s) (by rw [k2 s hs]; exact hb s hs.1) z hz
    have hx : x ∈ offCones hA hZ p := ⟨fun h => H.before.before z hz (C.le_trans h l3), fun h => (c' s₁).2.2 (C.le_trans (l2 s₁ ⟨hs₁, self_mem_Ici⟩) h)⟩
    refine extensible_of_end (x := (⟨i ⟨x, hx⟩, H.i_mem _⟩ : H.before_)) harc H.isCausal hstat hc fun U hU => ?_
    obtain ⟨W, hW, hWU⟩ := H.nhds_i hU
    obtain ⟨s₀, hs₀, h2⟩ := l1 W hW
    refine ⟨s₀, hs₀.1, fun s hs hss => ?_⟩
    have hs' : s ∈ I ∩ Ici s₁ := ⟨hs, le_trans hs₀.2 hss⟩
    have h3 := hWU (c' s) (h2 s hs' hss)
    rwa [show (⟨i (c' s), H.i_mem _⟩ : H.before_) = c s from Subtype.ext (k2 s hs')] at h3
  · push Not at hex
    obtain ⟨s₁, hs₁⟩ := hc.nonempty
    have hP : ∀ s ∈ I, _ := fun s hs => H.past_of (c s).2 (hex s hs)
    have hVc := H.model.continuous
    set t₁ := tm (V (K.symm (c s₁))) with ht₁
    have ht₁r : -r₀ < t₁ := (abs_lt.1 (H.tube_of (hP s₁ hs₁).1).1).1
    have hnE : ∀ s ∈ I, K.symm (c s) ∉ E := fun s hs h => hb s hs (by
      have := (H.mem_joined_K (fun z hz => (H.compat z hz).1) (K.map_target (hP s hs).1)).2 h
      rwa [K.right_inv (hP s hs).1] at this)
    have hYc : IsCompact {z : Susp S | t₁ ≤ tm (V z) ∧ rd (V z) ≤ -tm (V z) ∧ z ∉ F} := by
      refine (H.model.isCompact_tube (δ := -t₁) (r := -t₁) (by linarith [H.pos.2.2]) (by linarith [H.pos.2.2])).of_isClosed_subset ((isClosed_le continuous_const (continuous_tm.comp hVc)).inter
        ((isClosed_le (continuous_rd.comp hVc) (continuous_tm.comp hVc).neg).inter H.slice.isOpen.isClosed_compl)) fun z hz => ⟨abs_le.2 ⟨by linarith [hz.1], by linarith [hz.1, hz.2.1, rd_nonneg (V z)]⟩, by linarith [hz.1, hz.2.1]⟩
    have hY : ∀ z ∈ {z : Susp S | t₁ ≤ tm (V z) ∧ rd (V z) ≤ -tm (V z) ∧ z ∉ F}, z ∈ K.source ∧ tm (V z) < rd (V z) := fun z hz => by
      have h1 := rd_nonneg (V z)
      refine ⟨?_, ?_⟩
      · rw [H.glued.source]
        exact ⟨abs_lt.2 ⟨by linarith [hz.1], by linarith [hz.2.1, H.pos.1]⟩, by linarith [hz.1, hz.2.1]⟩
      · by_contra hn
        exact hz.2.2 (H.slice.future z (not_lt.1 hn))
    refine GX.InteractionMaximalInstance.extensible_of_compact_on harc H.isCausal hstat (O₁ := ⟨Subtype.val ⁻¹' K.target, K.open_target.preimage continuous_subtype_val⟩) H.continuousOn_time (fun x y h hne => H.time_lt h hne)
      (H.isCompact_part hYc hY) ?_ hc hs₁ fun s hs hss => ?_
    · rintro x ⟨z, hz, hzx⟩
      show (x : X) ∈ K.target
      rw [← hzx]; exact K.map_source (hY z hz).1
    · refine ⟨K.symm (c s), ⟨?_, (hP s hs).2.1, fun h => hnE s hs (H.slice.subset h)⟩, K.right_inv (hP s hs).1⟩
      obtain ⟨γ, hγ, -, e1, e2⟩ := H.exists_curve (hc.le_of_le hs₁ hs hss)
      have h3 := H.step_tube hγ fun u hu => (H.past_of (γ u).2 fun h3 => hex s hs (by
        rcases hu.2.eq_or_lt with e | e
        · rw [← e2, ← e]; exact h3
        have h4 := H.stay (hγ.comp_affine hu.1 e le_rfl) (fun u _ => (γ _).2) (by
          show (γ (u + (1 - u) * 0) : X) ∈ _
          rw [show u + (1 - u) * 0 = u by ring]; exact h3)
        have h4 : (γ (u + (1 - u) * 1) : X) ∈ range i := h4
        rwa [show u + (1 - u) * 1 = 1 by ring, e2] at h4)).1
      rw [e1, e2] at h3
      rcases h3 with h3 | h3
      · rw [ht₁, h3]
      · exact h3.le

/-- **A causal curve which is after the surface goes on in the past.** -/
theorem extensible_after {c : ℝ → H.before_} (hc : H.caus.CausalCurveIn ⊤ I c) (hb : ∀ s ∈ I, (c s : X) ∈ joined i K (C.Iplus ⊤ Z) F) : H.caus.Extensible ⊤ I c := by
  haveI := H.t2
  haveI := H.compactSpace
  have hLI := H.localInputs
  by_cases hex : ∃ s₁ ∈ I, (c s₁ : X) ∉ range i
  · obtain ⟨s₁, hs₁, h1⟩ := hex
    have hin : ∀ s ∈ I, s ≤ s₁ → (c s : X) ∉ range i := fun s hs hss h => h1 (H.stay_le (hc.le_of_le hs hs₁ hss) h)
    have hP : ∀ s ∈ I, s ≤ s₁ → _ := fun s hs hss => H.past_of (c s).2 (hin s hs hss)
    have hVc := H.model.continuous
    set t₁ := tm (V (K.symm (c s₁))) with ht₁
    have ht₁0 : t₁ < 0 := (hP s₁ hs₁ le_rfl).2.2
    have hYc : IsCompact {z : Susp S | (z ∈ E ∧ rd (V z) ≤ -tm (V z)) ∧ tm (V z) ≤ t₁} := H.slice.compact.inter_right (isClosed_le (continuous_tm.comp hVc) continuous_const)
    have hY : ∀ z ∈ {z : Susp S | (z ∈ E ∧ rd (V z) ≤ -tm (V z)) ∧ tm (V z) ≤ t₁}, z ∈ K.source ∧ tm (V z) < rd (V z) := fun z hz =>
      ⟨by rw [H.glued.source]; exact H.slice.small z hz.1.1 hz.1.2, by linarith [hz.2, rd_nonneg (V z)]⟩
    have hd := hLI.dual
    refine Causal.Causality.Extensible.of_dual_reverse (GX.InteractionMaximalInstance.extensible_of_compact_on hd.arc (Causal.Causality.dual_isCausal.2 H.isCausal) hd.static (O₁ := ⟨Subtype.val ⁻¹' K.target, K.open_target.preimage continuous_subtype_val⟩)
      (f := fun x : H.before_ => -tm (V (K.symm x))) H.continuousOn_time.neg (fun x y h hne => neg_lt_neg (H.time_lt h hne.symm))
      (H.isCompact_part hYc hY) ?_ hc.reverse (s₁ := -s₁) (by simpa using hs₁) fun s hs hss => ?_)
    · rintro x ⟨z, hz, hzx⟩
      show (x : X) ∈ K.target
      rw [← hzx]; exact K.map_source (hY z hz).1
    · have hs' : -s ∈ I := hs
      have hss' : -s ≤ s₁ := by linarith
      obtain ⟨k1, k2, k3⟩ := hP _ hs' hss'
      have hzE : K.symm (c (-s)) ∈ F := (H.mem_joined_K (fun z hz => (H.compat z hz).2) (K.map_target k1)).1 (by rw [K.right_inv k1]; exact hb _ hs')
      refine ⟨K.symm (c (-s)), ⟨⟨H.slice.subset hzE, k2⟩, ?_⟩, K.right_inv k1⟩
      obtain ⟨γ, hγ, -, e1, e2⟩ := H.exists_curve (hc.le_of_le hs' hs₁ hss')
      have h3 := H.step_tube hγ fun u hu => (H.past_of (γ u).2 fun h3 => h1 (by
        rcases hu.2.eq_or_lt with e | e
        · rw [← e2, ← e]; exact h3
        have h4 := H.stay (hγ.comp_affine hu.1 e le_rfl) (fun u _ => (γ _).2) (by
          show (γ (u + (1 - u) * 0) : X) ∈ _
          rw [show u + (1 - u) * 0 = u by ring]; exact h3)
        have h4 : (γ (u + (1 - u) * 1) : X) ∈ range i := h4
        rwa [show u + (1 - u) * 1 = 1 by ring, e2] at h4)).1
      rw [e1, e2] at h3
      rcases h3 with h3 | h3
      · rw [ht₁, h3]
      · exact h3.le
  · push Not at hex
    obtain ⟨c', k1, k2⟩ := H.lift_curve hc hex
    obtain ⟨s₁, hs₁⟩ := hc.nonempty
    obtain ⟨x, l1, l2, z, hz, l3⟩ := exists_start hZ.2.2.2.2.2 k1 fun s hs z hz => H.sides_M.2 (c' s) (by rw [k2 s hs]; exact hb s hs) z hz
    have hxp : ¬ C.le ⊤ p x := fun h => (c' s₁).2.1 (C.le_trans h (l2 s₁ hs₁))
    by_cases hxq : C.le ⊤ x p
    · -- the end is on the light cone of `p`, where the past cone of `e(Σ)` is glued
      obtain ⟨m1, m2, m3⟩ := H.before.cone z hz x l3 hxq
      have hrx : rad (ψ x).2 < r₀ := by linarith [neg_le_abs (ψ x).1]
      have hwin : ∀ᶠ y in 𝓝 x, y ∈ ψ.source ∧ |(ψ y).1| < r₀ ∧ rad (ψ y).2 < r₀ := by
        have hψc := ψ.continuousAt m1
        have h1 : ContinuousAt (fun y => |(ψ y).1|) x := (continuous_abs.comp continuous_fst).continuousAt.comp hψc
        have h2 : ContinuousAt (fun y => rad (ψ y).2) x := (continuous_rad.comp continuous_snd).continuousAt.comp hψc
        filter_upwards [ψ.open_source.mem_nhds m1, h1.eventually_lt continuousAt_const m2, h2.eventually_lt continuousAt_const hrx] with y a1 a2 a3 using ⟨a1, a2, a3⟩
      have hle : |(ψ x).1| ≤ rad (ψ x).2 := by
        by_contra hn
        have h1 : ∀ᶠ y in 𝓝 x, rad (ψ y).2 < |(ψ y).1| := ((continuous_rad.comp continuous_snd).continuousAt.comp (ψ.continuousAt m1)).eventually_lt ((continuous_abs.comp continuous_fst).continuousAt.comp (ψ.continuousAt m1)) (not_le.1 hn)
        obtain ⟨s₀, hs₀, h2⟩ := l1 _ (h1.and hwin)
        obtain ⟨a1, a2, a3, a4⟩ := h2 s₀ hs₀ le_rfl
        exact absurd ((H.tube.mem_off_iff a2 a3.le a4.le).1 (c' s₀).2) (not_lt.2 a1.le)
      have ht : (ψ x).1 < 0 := by
        rcases lt_trichotomy (ψ x).1 0 with h | h | h
        · exact h
        · exfalso
          rw [h, neg_zero] at m3
          have h1 : ψ x = (0, apex) := Prod.ext h (rad_eq_zero.1 (le_antisymm m3 (rad_nonneg _)))
          have h2 : x = p := ψ.injOn m1 H.tube.mem (h1.trans H.tube.zero.symm)
          exact hxp (h2 ▸ C.le_refl trivial)
        · linarith [rad_nonneg (ψ x).2]
      have heq : rad (ψ x).2 = |(ψ x).1| := le_antisymm (by rw [abs_of_neg ht]; exact m3) hle
      have hJx : ψ x ∈ J.target := by
        by_contra hn
        rcases H.model.target (ψ x) (by linarith [H.pos.2.2]) hn with h5 | ⟨b, -, h5⟩
        · rw [h5] at ht; exact lt_irrefl _ ht
        · linarith [le_abs_of_leafSign b (ψ x).1]
      obtain ⟨n1, n2⟩ := H.model.coord _ (J.map_target hJx)
      rw [J.right_inv hJx] at n1 n2
      have hzs : J.symm (ψ x) ∈ K.source := by rw [H.glued.source]; exact ⟨by rw [← n1]; exact m2, by rw [← n2, heq]; exact m2⟩
      have hzN : K (J.symm (ψ x)) ∈ H.before_ := (H.K_mem_iff hzs).2 (by rw [← n1, ← n2]; linarith [rad_nonneg (ψ x).2])
      refine extensible_of_start (x := (⟨_, hzN⟩ : H.before_)) hLI.arc H.isCausal hLI.static hc fun U hU => ?_
      obtain ⟨U', hU', hU'U⟩ := mem_nhds_induced _ _ _ |>.1 hU
      have hcont : ContinuousAt (fun y => K (J.symm (ψ y))) x := ContinuousAt.comp (f := fun y => J.symm (ψ y)) (K.continuousAt hzs) (ContinuousAt.comp (f := ψ) (J.continuousAt_symm hJx) (ψ.continuousAt m1))
      obtain ⟨s₀, hs₀, h2⟩ := l1 _ ((hcont.eventually hU').and (hwin.and ((ψ.continuousAt m1).eventually (J.open_target.mem_nhds hJx))))
      refine ⟨s₀, hs₀, fun s hs hss => hU'U ?_⟩
      obtain ⟨a1, ⟨a2, a3, a4⟩, a5⟩ := h2 s hs hss
      obtain ⟨z', b1, b2⟩ := H.reach (c' s) a2 a3 a4
      obtain ⟨b3, b4⟩ := H.place z' b1
      have b5 : J.symm (ψ (c' s)) = z' := by
        have h3 := H.model.coord z' b3
        rw [H.source] at b1
        have h4 : J z' ∈ ψ.target := H.tube.target ⟨by rw [h3.1]; exact b1.1.1.le, by rw [h3.2]; exact b1.1.2.le⟩
        rw [← b2, b4, ψ.right_inv h4, J.left_inv b3]
      rw [b5, H.glued.glue z' b1, b2, k2 s hs] at a1
      exact a1
    · have hx : x ∈ offCones hA hZ p := ⟨hxp, hxq⟩
      refine extensible_of_start (x := (⟨i ⟨x, hx⟩, H.i_mem _⟩ : H.before_)) hLI.arc H.isCausal hLI.static hc fun U hU => ?_
      obtain ⟨W, hW, hWU⟩ := H.nhds_i hU
      obtain ⟨s₀, hs₀, h2⟩ := l1 W hW
      refine ⟨s₀, hs₀, fun s hs hss => ?_⟩
      have h3 := hWU (c' s) (h2 s hs hss)
      rwa [show (⟨i (c' s), H.i_mem _⟩ : H.before_) = c s from Subtype.ext (k2 s hs)] at h3

/-- **The exchanged surface**, in the spacetime which is not after the collision: `Z` outside the past cone of `p`, the slice of `e(Σ)` in it. -/
def surface : Set H.before_ := Subtype.val ⁻¹' (joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F)

theorem surface_subset : joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F ⊆ H.before_ := fun x hx => by
  rcases H.glued.cover x with ⟨n, rfl⟩ | hxK
  · exact H.i_mem n
  have hz := K.map_target hxK
  rw [← K.right_inv hxK]
  refine (H.K_mem_iff hz).2 ?_
  by_contra hn
  refine hx.2 ?_
  rw [← K.right_inv hxK]
  exact (H.mem_joined_K (fun z hz => (H.compat z hz).2) hz).2 (H.slice.future _ (not_lt.1 hn))

/-- **The exchanged surface is a Cauchy surface of the spacetime which is not after the collision.** -/
theorem isCauchySurfaceV_surface (hne : Nonempty H.before_) : IsCauchySurfaceV (Ax.restrictOpens H.before_) H.surface := by
  have hno : ∀ γ : ℝ → H.before_, (Ax.restrictOpens H.before_).IsCurveV (KLe (-1)) γ ↔ (Ax.restrictOpens H.before_).IsCurve (KLe (-1)) γ := fun γ =>
    ⟨fun h => h.isCurve, hasClause_of_particles H.isParticleStructure_before γ⟩
  rw [isCauchySurfaceV_iff_of_forall hno]
  refine ⟨isSpacelikeSurface_restrict H.surface_subset (isSmoothSpacelikeSurface_iff.1 H.smooth).1 hne, ?_, fun I c hc => ?_⟩
  · intro γ hγ _ h0 h1 ⟨s, hs, hsne⟩
    have hγ' := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 hγ
    have h0 : (γ 0 : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F := h0
    have h1 : (γ 1 : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E \ joined i K (C.Iplus ⊤ Z) F := h1
    have h2 := H.cross hγ' le_rfl hs.1 hs.2
    have h3 := H.cross hγ' hs.1 hs.2 le_rfl
    rcases h2 with h2 | h2
    · exact hsne (Subtype.ext h2).symm
    have h4 := h2 h0.1
    rcases h3 with h3 | h3
    · exact h1.2 ((show (γ s : X) = γ 1 from h3) ▸ h4)
    · exact h1.2 (h3 (H.after_subset h4))
  · rw [← InextensibleCurves.inextensible_iff (by norm_num) H.caus_prec] at hc
    by_contra hmiss
    have hno : ∀ s ∈ I, (c s : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E → (c s : X) ∈ joined i K (C.Iplus ⊤ Z) F := fun s hs h1 => by
      by_contra h2
      exact hmiss ⟨c s, ⟨s, hs, rfl⟩, h1, h2⟩
    by_cases hall : ∀ s ∈ I, (c s : X) ∉ joined i K (Z ∪ C.Iplus ⊤ Z) E
    · exact hc.2 (H.extensible_before hc.1 hall)
    push Not at hall
    obtain ⟨s₁, hs₁, h1⟩ := hall
    refine hc.2 (H.extensible_after hc.1 fun s hs => ?_)
    by_contra h2
    have h2' : (c s : X) ∉ joined i K (Z ∪ C.Iplus ⊤ Z) E := fun h => h2 (hno s hs h)
    have hcont : ∀ a ∈ I, ∀ b ∈ I, ContinuousOn (fun s => (c s : X)) (Icc a b) := fun a ha b hb => continuous_subtype_val.comp_continuousOn (Causal.CurveOn.continuousOn H.caus.isRelFamily_le (hc.1.curve a ha b hb))
    have key : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → s ∈ Icc a b → s₁ ∈ Icc a b → False := fun a ha b hb hab h3 h4 => by
      have hpre := (isPreconnected_Icc (a := a) (b := b)).image _ (hcont a ha b hb)
      obtain ⟨_, -, ⟨k1, k2⟩⟩ := hpre _ _ H.isOpen_afterX H.isClosed_sinceX.isOpen_compl (by
        rintro _ ⟨u, hu, rfl⟩
        by_cases h5 : (c u : X) ∈ joined i K (Z ∪ C.Iplus ⊤ Z) E
        · exact Or.inl (hno u (hc.1.ordConnected.out ha hb hu) h5)
        · exact Or.inr h5) ⟨_, ⟨s₁, h4, rfl⟩, hno s₁ hs₁ h1⟩ ⟨_, ⟨s, h3, rfl⟩, h2'⟩
      exact k2 (H.after_subset k1)
    rcases le_total s s₁ with h3 | h3
    · exact key s hs s₁ hs₁ h3 ⟨le_rfl, h3⟩ ⟨h3, le_rfl⟩
    · exact key s₁ hs₁ s hs h3 ⟨h3, le_rfl⟩ ⟨le_rfl, h3⟩

end IsExchange

end Cauchy

end GX.SurgerySeveral
