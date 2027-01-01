import GX.BBS.SurgerySlab
import GX.BBS.CollisionGlue

/-!
# The surgery backwards (BBS § 7.2) for every `M̂`, slab included, with no hypothesis added

Research target `T-bbs-s7-example-every` (`roadmap/roadmap.toml`), for `bbsprop:example` (`papers/bbs/legacy/labeled/colI_v1.tex` l.3062–3071). `l.` is a line of that file. 0 `sorry`, standard axioms only.

* **`bbsprop:example`** — `colI_v1.tex:3062` — `example_every`, marked under DEC-291, DEC-331, DEC-335 and DEC-353, « a subset » (l.3069) being any open part. Not certified: a large `M'`, the `S` of l.3064, and the rest of SCOPE.

> Take an open deformation retract $M'\subset M$ with spacelike boundary such that $\partial_\pm C\subset\partial M'$. Thus let us glue $M'\setminus ( I^+(p)\cup I^-(p))$ and $C_0$ by identifying $C\setminus (I^+(p)\cup I^-(p))$ to $C_0\cap e(D)$. In this way we get a spacetime $\hat M$ homeomorphic to $\Sigma\times\mathbb R$ with an interaction point modelled on $e(\Sigma)$. We say that $\hat M$ is obtained by a surgery on $M'$. (l.3053–3059)
>
> Let $\hat M$ be a spacetime with conical singularities homeomorphic to $S\times\mathbb R$ containing only one interaction between particles. Suppose moreover that a neighborhood of the interaction point is isometric to an open subset in $e(\Sigma)$ […]. Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. (l.3064–3070)

The definition asks for a retract and a space-like boundary in the spacetime `M` without interaction, not in `M̂`; the proposition says « a subset ». `GX.SurgerySlab.example_slab` needs a slice of `M̂` through the interaction `p₀`, which some `M̂` have not; every neighbourhood of `p₀` contains a ball that has one.

## Main declarations

* **`example_every`**, the theorem: `M̂`, `p₀`, `φ`, `Σ`, `θ` as in `GX.SurgeryExample.example_surgery`, nothing more. Every neighbourhood of `p₀` contains an open ball `W ∋ p₀`, and in `W` an open `M' ∋ p₀` of `M̂`, `≃ₜ ℂ × ℝ`, obtained by the surgery with its slab from a spacetime `M⁰ ≃ₜ ℂ × ℝ` without interaction.
* The words of the text: `IsParticleSpacetime`, the spacetime of l.3044–3046; `IsSlabSurgery`, the surgery of l.3053–3059; `IsSlabPairIn`, the slab in `W ⊆ M̂`, `IsSlabPairIn.isSlabPair` if the closure of `M'` is in `W`.
* **`example_slab_open`**: the same for any open `W ∋ p₀` that has a slice through `p₀`, with the surface of this slice in the place of `ℂ`; the frontier of `M'` is known in `W` only.
* **`example_slab_closed`**: the conclusion of `example_slab`, frontier and retraction in `M̂` included, for a surface `S₀ ∋ p₀` closed in `M̂` and acausal in an open `W ⊇ S₀` only. `M̂` may have closed time-like curves.
* `exists_ball_slice`: small balls with a slice `≃ₜ ℂ` through `p₀`. `isSurgery_up`, `isSlabPairIn_up`, `isOneInteraction_restrict`, `slice_pull`: between `W`, `M̂` and `e(Σ)`.
* `compact_of_closed`: in a small `W` the slices of `M'` are not closed in `M̂`, a plane not being compact.
* **Instance** `instance_every`: two particles collide and produce one, every `θ ∈ ]0, 2π[`.

## The proof

`e(Σ)` has the slice `{t = t₀}` through its vertex (`GX.SurgerySlice.isInteractionSlice_levelSlice`), and small cylindrical neighbourhoods of the vertex that correspond by `Φ` to tubes `{|t − t₀| < δ, σ < R}` of `𝒫_θ` (`GX.SurgerySlab.exists_cores`). `W` is `φ⁻¹` of one: a ball, and the slice in it is the disc `{t = t₀, σ < R}`. `example_slab` for `W` gives `M'`, and all is read in `M̂`: `M'` with its atlas from `W` is `M'` with its atlas from `M̂`. For `example_slab_closed` only the first stage is made in `W`; the slab is made in `M̂`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M̂`, « only one interaction », `Σ`, « isometric » (l.3064–3069) | ✓ as in `example_surgery`; no slice, no countable base |
| `M̂` « homeomorphic to `S × ℝ` » (l.3064–3065) | ⚠ weakened: not asked |
| `M` `≃ S × ℝ`, « a particle of angle `θ` », « a spacelike slice through `p` » (l.3044–3046) | ✓ `IsParticleSpacetime`, `S = ℂ` |
| `C`, `C₀` cylindrical (l.3047–3049) | ✓ `C` in `M⁰`, `C₀` in `e(Σ)` (DEC-331) |
| « open deformation retract $M'\subset M$ » (l.3053) | ✓ `N₀` in `M⁰`, in the form of DEC-291 |
| « spacelike boundary », « $\partial_\pm C\subset\partial M'$ » (l.3053–3054) | ✓ `IsSlabPairIn.slab` |
| the gluing (l.3055–3056) | ✓ `GX.SurgeryExample.IsSurgery`; `I^±(p)` of record in `M⁰` |
| the result `≃ Σ × ℝ` (l.3057) | ✓ `M' ≃ₜ ℂ × ℝ`; `Σ` is read `S`, the surface of `M⁰` |
| « a subset of `M` » (l.3069) | ✓ `M'`, open in `M̂` |

## SCOPE (disclosed)

* **(a) The surface is a plane, `M'` is small.** The `S` of l.3064 is not found again, and `M'` is not said to be « the retract `M'` of `M̂` » of the proof (l.3084): it is a deformation retract of `W`, and by hand not of `M̂` if `M̂` is not contractible. The words of the proposition do not say either. The statement is about `M̂` near `p₀` only: by hand, that `M̂` is `≃ₜ S × ℝ`, and has no other interaction, plays no part in it.
* **(b) The frontier of `M'` is known in `W`**, where it is two closed space-like surfaces with the caps of `C₀`. In `M̂` it has other points if the closure of `W` is compact (`compact_of_closed`). The definition asks nothing of the boundary of the result.
* **(c)** A large `M'`: `example_slab_closed`, if there is `S₀`; whether every `M̂` has one is not known here. By hand (`campaign/T-bbs-s7-example-every/REPORT.json`) an `M̂` that has no slice in the sense of `example_slab` has such an `S₀`.
* **(d)** (b) and (d) of the SCOPE of `GX/BBS/SurgerySlab.lean` hold here: `C₀` is not said to be cylindrical in `M̂`; in `example_slab_open` and `example_slab_closed`, `M⁰` may have other singular lines (l.3087 says « only one »). By hand, the `M⁰` of `example_every` has only one: `W` is in the source of `φ`, and the singular lines of `e(Σ)` are in the open cones of its vertex. The slice through `p` in `M⁰` is closed, edgeless and acausal; that it is a Cauchy surface of `M⁰` is not said (at l.3046 the author means a Cauchy surface, OQ-211, DEC-389).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33). `slice_pull`, `isOneInteraction_restrict`: from the source compiled in `campaign/T-bbs-s7-example-slab/OPINION-1.json`. The proof of `example_slab_closed` is a copy of that of `example_slab` after its first stage.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Metric
open scoped NNReal
open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample GX.ParticleChart GX.SurgerySlice GX.SliceFlat GX.SmoothGraph GX.SmoothSlices GX.CylindricalRetract GX.AcausalSlice GX.SliceHomotopy GX.SurgerySlab

namespace GX.SurgeryEvery

universe u v w

/-! ## 1. Open sets of an open set `W`, read in `M̂` -/

section Up

variable {M : Type u} [TopologicalSpace M] {W : Opens M}

/-- An open set of `W`, as an open set of the whole space. -/
def up (O : Opens W) : Opens M := ⟨Subtype.val '' (O : Set W), W.isOpen.isOpenMap_subtype_val _ O.isOpen⟩

theorem mem_up {O : Opens W} (y : W) : (y : M) ∈ up O ↔ y ∈ O :=
  ⟨fun ⟨_, hz, e⟩ => Subtype.ext e ▸ hz, fun h => ⟨y, h, rfl⟩⟩

theorem up_le (O : Opens W) : up O ≤ W := by rintro _ ⟨y, -, rfl⟩; exact y.2

theorem up_mono {O O' : Opens W} (h : O ≤ O') : up O ≤ up O' := image_mono h

theorem closure_image_inter (T : Set W) : closure (Subtype.val '' T : Set M) ∩ W = Subtype.val '' closure T := by
  have e : closure T = Subtype.val ⁻¹' closure (Subtype.val '' T : Set M) := IsInducing.subtypeVal.closure_eq_preimage_closure_image T
  rw [e, image_preimage_eq_inter_range, Subtype.range_coe]

theorem frontier_up_inter (O : Opens W) : frontier (up O : Set M) ∩ W = Subtype.val '' frontier (O : Set W) := by
  rw [(up O).isOpen.frontier_eq, O.isOpen.frontier_eq, image_sdiff Subtype.val_injective, ← closure_image_inter]
  ext y; exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

end Up

/-! ## 2. The surgery and the slab, read in `M̂` -/

section Transport

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ} [hθ0 : Fact (0 < θ)]
  {N : Type w} [TopologicalSpace N] {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {x : Susp S} {t₀ δ R : ℝ} {Φ : offFutures B x → ParticleSpace θ} {D W : Opens M}

/-- **`IsSurgery` in an open `W ⊆ M̂` is `IsSurgery` in `M̂`**, with the same map `Ψ`. -/
theorem isSurgery_up {hW : p₀ ∈ W} {C₀ M' : Opens W} {hp : (⟨p₀, hW⟩ : W) ∈ M'} {Ψ : offCones B x (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩) → N}
    (h : IsSurgery A₀ ψ ((𝓐.restrictOpens W).restrictOpens M') (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩) B x t₀ Φ Ψ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hD : (D : Set M) ⊆ φ.source)
    (hCD : (C₀ : Set W) ⊆ (localChart φ D W ⟨p₀, hW⟩).source) (hCM : C₀ ≤ M') (hp' : p₀ ∈ up M') :
    ∃ Ψ' : offCones B x (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩) → N, IsSurgery A₀ ψ (𝓐.restrictOpens (up M')) (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩) B x t₀ Φ Ψ' ∧ range Ψ' = range Ψ ∧
      ∀ T : Set N, {m : M | ∃ y : offCones B x (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩), ((y : up M') : M) = m ∧ Ψ' y ∈ T} =
        Subtype.val '' {m : W | ∃ y : offCones B x (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩), ((y : M') : W) = m ∧ Ψ y ∈ T} := by
  have hC₀ : (up C₀ : Set M) ⊆ φ.source := by
    rintro _ ⟨y, hy, rfl⟩; exact hD ((mem_localChart_source hD).1 (hCD hy))
  have hs₁ := fun y => mem_localChart_source (φ := localChart φ D W ⟨p₀, hW⟩) (C₀ := C₀) (M' := M') (p := ⟨⟨p₀, hW⟩, hp⟩) (y := y) hCD
  have hs₂ := fun y => mem_localChart_source (φ := φ) (C₀ := up C₀) (M' := up M') (p := ⟨p₀, hp'⟩) (y := y) hC₀
  let k : up M' ≃ₜ M' :=
    { toFun := fun y => ⟨⟨y, up_le M' y.2⟩, (mem_up _).1 y.2⟩, invFun := fun y => ⟨((y : W) : M), (mem_up _).2 y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hs : ∀ y : up M', y ∈ (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩).source ↔ k y ∈ (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩).source := fun y => by
    rw [hs₁, hs₂]; exact mem_up (W := W) (O := C₀) ⟨y, up_le M' y.2⟩
  have hoff : ∀ y : up M', y ∈ offCones B x (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩) ↔ k y ∈ offCones B x (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩) := fun y =>
    not_congr ⟨fun ⟨k1, k2⟩ => ⟨(hs y).1 k1, k2⟩, fun ⟨k1, k2⟩ => ⟨(hs y).2 k1, k2⟩⟩
  let j : offCones B x (localChart φ (up C₀) (up M') ⟨p₀, hp'⟩) ≃ₜ offCones B x (localChart (localChart φ D W ⟨p₀, hW⟩) C₀ M' ⟨⟨p₀, hW⟩, hp⟩) := k.subtype hoff
  refine ⟨Ψ ∘ j, ⟨h.key, h.iso, h.mem, isIso_localChart hφ _, ?_, h.closed, ?_, ⟨h.emb.embedding.comp j.isEmbedding, fun y => h.emb.sing (j y), ?_⟩, ?_, fun y => (h.source_iff (j y)).trans (hs y).symm, fun y hy => h.reads (j y) ((hs y).1 hy)⟩, j.surjective.range_comp Ψ, fun T => ?_⟩
  · obtain ⟨y, hy, e⟩ := (mem_localChart_target hCD hCM).1 h.mem'
    exact (mem_localChart_target hC₀ (up_mono hCM)).2 ⟨y, (mem_up y).2 hy, e⟩
  · convert h.closed'.preimage k.continuous using 1
    ext y
    exact ⟨fun ⟨k1, k2⟩ => ⟨(hs y).1 k1, k2⟩, fun ⟨k1, k2⟩ => ⟨(hs y).2 k1, k2⟩⟩
  · rintro y _ ⟨f, hf, hne, rfl⟩ hy e' he' hy'
    have hy1 : ((y : up M') : M) ∈ f.source := by rwa [OpenPartialHomeomorph.subtypeRestr_source] at hy
    obtain ⟨g, hg⟩ := h.emb.reads (j y) _ ⟨_, ⟨f, hf, ⟨⟨p₀, hW⟩⟩, rfl⟩, ⟨⟨⟨p₀, hW⟩, hp⟩⟩, rfl⟩ (by
      rw [OpenPartialHomeomorph.subtypeRestr_source, mem_preimage, OpenPartialHomeomorph.subtypeRestr_source]; exact hy1) e' he' hy'
    exact ⟨g, j.continuous.continuousAt.eventually hg⟩
  · rw [j.surjective.range_comp]; exact h.range
  · ext m
    constructor
    · rintro ⟨y, rfl, hy⟩; exact ⟨_, ⟨j y, rfl, hy⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl, hy⟩, rfl⟩
      exact ⟨j.symm y, rfl, by show Ψ (j (j.symm y)) ∈ T; rwa [j.apply_symm_apply]⟩

omit hθ0 in
/-- A smooth space-like surface of `W`, read in `M̂`: all the clauses but « closed », which holds in `W`. -/
theorem smooth_up {Y : Set W} (h : IsSmoothSpacelikeSurface (𝓐.restrictOpens W) Y) (hne : Nonempty W) :
    closure (Subtype.val '' Y : Set M) ∩ W ⊆ Subtype.val '' Y ∧ 𝓐.IsEdgeless (Subtype.val '' Y) ∧ 𝓐.IsLocallyAcausal (Subtype.val '' Y) ∧ IsSpacelikeSmooth 𝓐 (Subtype.val '' Y ∩ 𝓐.singᶜ) := by
  have hi := 𝓐.isIso_restrictOpens_incl W hne
  have hs : ∀ T : Set W, T ⊆ (W.openPartialHomeomorphSubtypeCoe hne).source := fun T => by rw [W.openPartialHomeomorphSubtypeCoe_source]; exact subset_univ _
  refine ⟨by rw [closure_image_inter, h.1.closure_eq], hi.isEdgeless_image (hs _) h.2.1, hi.isLocallyAchronalFor_image (isKInvariant_kle _) (hs _) h.2.2.1, ?_⟩
  have := isSpacelikeSmooth_image hi (hs _) inter_subset_right h.2.2.2
  convert this using 1
  ext z
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h2⟩; exact ⟨y, ⟨hy, h2⟩, rfl⟩
  · rintro ⟨y, ⟨hy, h2⟩, rfl⟩; exact ⟨⟨y, hy, rfl⟩, h2⟩

omit hθ0 in
/-- The type of the slices may be replaced by a homeomorphic one. -/
theorem isSlabFor_congr {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T'] (e : T ≃ₜ T') {C : Causal.Causality N} {p : N} {U M' Sm Sp : Set N} (h : IsSlabFor A₀ C T p U M' Sm Sp) : IsSlabFor A₀ C T' p U M' Sm Sp := by
  obtain ⟨c1, c2, c3, c4, c5, Sm', Sp', c6, c7, c8, ⟨c9⟩, ⟨c10⟩, c11⟩ := h.cyl
  obtain ⟨a⟩ := h.homeo_past
  obtain ⟨b⟩ := h.homeo_future
  obtain ⟨c⟩ := h.homeo
  exact { h with
    cyl := ⟨c1, c2, c3, c4, c5, Sm', Sp', c6, c7, c8, ⟨c9.trans e⟩, ⟨c10.trans e⟩, c11⟩
    homeo_past := ⟨a.trans e⟩
    homeo_future := ⟨b.trans e⟩
    homeo := ⟨c.trans (e.prodCongr (Homeomorph.refl ℝ))⟩ }

/-- **The slab of a part of `M̂`**: `GX.SurgerySlab.IsSlabPair`, whose words are used, for an open `M₂ ⊆ W ⊆ M̂`. Every clause is read in `M̂`, and is the one of `IsSlabPair`, but two: in `W`, and not in `M̂`, the frontier of `M₂` is `S₋′ ∪ S₊′` (`frontier_eq`), and `S₋′`, `S₊′` are closed (`closed`). The closure of `C₂` in `M̂` is in `W` (`closure_sub`). With the closure of `M₂` in `W` it is `IsSlabPair` (`IsSlabPairIn.isSlabPair`). -/
structure IsSlabPairIn (W : Opens M) (T : Type*) [TopologicalSpace T] (𝓐 : SingularKStructure (-1) M) (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (p₀ : M) (t₀ δ R : ℝ) (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ))
    (C₂ M₂ : Opens M) (N₂ : Opens N) (Sm Sp : Set N) (Y : Bool → Set M) : Prop where
  slab : IsSlabFor A₀ C T (ψ.symm (t₀, apex)) (tubeOpens ψ t₀ δ R) N₂ Sm Sp
  smooth_past : IsSmoothSpacelikeSurface A₀ Sm
  smooth_future : IsSmoothSpacelikeSurface A₀ Sp
  mem : p₀ ∈ C₂
  C_sub : C₂ ≤ M₂
  closure_sub : closure (C₂ : Set M) ⊆ φ.source ∩ W
  cyl : IsSmoothCylindricalFor (B.kSuspStructure (-1)) (SurgeryCorollary.ownLt B) ℂ (φ p₀) (φ '' C₂)
  sub : M₂ ≤ W
  homeo : Nonempty (M₂ ≃ₜ T × ℝ)
  frontier_eq : frontier (M₂ : Set M) ∩ W = Y false ∪ Y true
  disjoint : Disjoint (Y false) (Y true)
  closed : ∀ b, closure (Y b) ∩ W ⊆ Y b
  edgeless : ∀ b, 𝓐.IsEdgeless (Y b)
  acausal : ∀ b, 𝓐.IsLocallyAcausal (Y b)
  smooth : ∀ b, IsSpacelikeSmooth 𝓐 (Y b ∩ 𝓐.singᶜ)
  homeo_slice : ∀ b, Nonempty (Y b ≃ₜ T)
  caps : ∀ b, frontier (C₂ : Set M) ∩ φ ⁻¹' B.causHull b ⊆ Y b

variable {T T' : Type*} [TopologicalSpace T] [TopologicalSpace T'] {C : Causal.Causality N} {N₂ : Opens N} {Sm Sp : Set N}

omit hθ0 in
/-- With the closure of `M₂` in `W`, it is the slab of `M̂` of `GX.SurgerySlab`: closed surfaces, frontier in `M̂`. -/
theorem IsSlabPairIn.isSlabPair {C₂ M₂ : Opens M} {Y : Bool → Set M} (h : IsSlabPairIn W T 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₂ M₂ N₂ Sm Sp Y) (hcl : closure (M₂ : Set M) ⊆ W) :
    IsSlabPair T 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₂ M₂ N₂ Sm Sp Y := by
  have hf : frontier (M₂ : Set M) = Y false ∪ Y true := by rw [← h.frontier_eq, inter_eq_left.2 (frontier_subset_closure.trans hcl)]
  have hY : ∀ b, Y b ⊆ frontier (M₂ : Set M) := fun b => by rw [hf]; cases b; exacts [subset_union_left, subset_union_right]
  exact ⟨h.slab, h.smooth_past, h.smooth_future, h.mem, h.C_sub, h.closure_sub.trans inter_subset_left, h.cyl, h.homeo, hf, h.disjoint,
    fun b => ⟨isClosed_of_closure_subset fun y hy => h.closed b ⟨hy, hcl (frontier_subset_closure (closure_minimal (hY b) isClosed_frontier hy))⟩, h.edgeless b, h.acausal b, h.smooth b⟩, h.homeo_slice, h.caps⟩

omit hθ0 in
/-- **A slab of `W` is a slab in `W` of `M̂`.** -/
theorem isSlabPairIn_up (e : T ≃ₜ T') {hW : p₀ ∈ W} {C₂ M₂ : Opens W} {Y : Bool → Set W} (h : IsSlabPair T (𝓐.restrictOpens W) (localChart φ D W ⟨p₀, hW⟩) B ⟨p₀, hW⟩ t₀ δ R A₀ C ψ C₂ M₂ N₂ Sm Sp Y) (hcl : closure (up C₂ : Set M) ⊆ φ.source ∩ W) :
    IsSlabPairIn W T' 𝓐 φ B p₀ t₀ δ R A₀ C ψ (up C₂) (up M₂) N₂ Sm Sp fun b => Subtype.val '' Y b := by
  have hY := fun b => smooth_up (h.smooth b) ⟨⟨p₀, hW⟩⟩
  have hh : ∀ Q : Set W, Nonempty ((Subtype.val '' Q : Set M) ≃ₜ Q) := fun Q => ⟨(IsEmbedding.subtypeVal.homeomorphImage Q).symm⟩
  refine ⟨isSlabFor_congr e h.slab, h.smooth_past, h.smooth_future, (mem_up _).2 h.mem, up_mono h.C_sub, hcl, ?_, up_le _, ?_, ?_, ?_, fun b => (hY b).1, fun b => (hY b).2.1, fun b => (hY b).2.2.1, fun b => (hY b).2.2.2, fun b => ?_, fun b => ?_⟩
  · have : φ '' (up C₂ : Set M) = localChart φ D W ⟨p₀, hW⟩ '' C₂ := image_image _ _ _
    rw [this]; exact h.cyl
  · obtain ⟨a⟩ := h.homeo; obtain ⟨c⟩ := hh (M₂ : Set W)
    exact ⟨c.trans (a.trans (e.prodCongr (Homeomorph.refl ℝ)))⟩
  · rw [frontier_up_inter, h.frontier_eq, image_union]
  · exact disjoint_image_of_injective Subtype.val_injective h.disjoint
  · obtain ⟨a⟩ := h.homeo_slice b; obtain ⟨c⟩ := hh (Y b)
    exact ⟨c.trans (a.trans e)⟩
  · rintro y ⟨h1, h2⟩
    have h3 : y ∈ frontier (up C₂ : Set M) ∩ W := ⟨h1, (hcl (frontier_subset_closure h1)).2⟩
    rw [frontier_up_inter] at h3
    obtain ⟨z, hz, rfl⟩ := h3
    exact ⟨z, h.caps b ⟨hz, h2⟩, rfl⟩

omit hθ0 in
/-- **A slice of an open `W ∋ p₀` in the source of `φ`, from one of `e(Σ)` through the vertex.** -/
theorem slice_pull {W : Opens M} (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp : p₀ ∈ W) (hW : (W : Set M) ⊆ φ.source) {T : Set (Susp S)}
    (h : IsInteractionSlice (B.kSuspStructure (-1)) B (OpenPartialHomeomorph.refl (Susp S)) (φ p₀) T) :
    IsInteractionSlice (𝓐.restrictOpens W) B (localChart φ W W ⟨p₀, hp⟩) ⟨p₀, hp⟩ {y : W | φ y ∈ T} := by
  set χ := localChart φ W W ⟨p₀, hp⟩ with hχ
  have hs : ∀ y : W, y ∈ χ.source := fun y => (mem_localChart_source hW).2 y.2
  have hc : Continuous fun y : W => φ y := continuousOn_univ.1 (χ.continuousOn.mono fun y _ => hs y)
  have hi : (𝓐.restrictOpens W).IsIso (B.kSuspStructure (-1)) χ := isIso_localChart hφ _
  refine ⟨h.closed.preimage hc, h.mem, ?_, ?_, ?_, ?_⟩
  · have h1 := isEdgeless_inter h.edgeless ⟨χ.target, χ.open_target⟩
    have h2 := hi.symm.isEdgeless_image (T := (T \ {φ p₀}) ∩ χ.target) inter_subset_right h1
    convert h2 using 1
    ext y
    constructor
    · rintro ⟨k1, k2⟩
      exact ⟨χ y, ⟨⟨k1, fun e => k2 (χ.injOn (hs _) (hs _) e)⟩, χ.map_source (hs y)⟩, χ.left_inv (hs y)⟩
    · rintro ⟨z, ⟨⟨k1, k2⟩, k3⟩, rfl⟩
      have e : φ (χ.symm z) = z := χ.right_inv k3
      exact ⟨show φ (χ.symm z) ∈ T by rw [e]; exact k1, fun k => k2 (by rw [mem_singleton_iff] at k ⊢; rw [← e, k])⟩
  · rintro γ hγ hne g0 g1 ⟨s, hs', hn⟩
    exact h.acausal _ (hi.isCurve (isKInvariant_kle _) hγ fun s _ => hs _) (fun s k e => hne s k (χ.injOn (hs _) (hs _) e)) g0 g1 ⟨s, hs', fun e => hn (χ.injOn (hs _) (hs _) e)⟩
  · filter_upwards [(hc.tendsto (⟨p₀, hp⟩ : W)).eventually h.cones] with y k1 k2 k3
    exact χ.injOn (hs _) (hs _) (k1 k2 k3)
  · obtain ⟨O, hO, h1⟩ := h.crossing
    refine ⟨O ∩ χ.target, inter_mem hO (χ.open_target.mem_nhds (χ.map_source (hs ⟨p₀, hp⟩))), fun Γ g1 g2 g3 g4 => ?_⟩
    obtain ⟨s, k, z, ⟨k1, -⟩, k3⟩ := h1 Γ g1 (fun s hs => (g2 s hs).1) g3 g4
    have k3 : z = Γ s := k3
    subst k3
    exact ⟨s, k, χ.symm (Γ s), ⟨show φ (χ.symm (Γ s)) ∈ T by rw [show φ (χ.symm (Γ s)) = Γ s from χ.right_inv (g2 s k).2]; exact k1, hs _⟩, χ.right_inv (g2 s k).2⟩

omit hθ0 in
/-- An open part that contains the interaction is a spacetime with one interaction. -/
theorem isOneInteraction_restrict (h : IsOneInteractionSpacetime 𝓐 p₀) (hp : p₀ ∈ W) : IsOneInteractionSpacetime (𝓐.restrictOpens W) ⟨p₀, hp⟩ := by
  refine ⟨h.spacetime.restrictOpens W, ?_, fun x hx' hne => ?_⟩
  · have k := GX.CollisionGlue.isInteraction_of_isIso (𝓐.isIso_restrictOpens_incl W ⟨⟨p₀, hp⟩⟩).symm (z := p₀) (by rw [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]; exact hp) h.interaction
    have e : (W.openPartialHomeomorphSubtypeCoe ⟨⟨p₀, hp⟩⟩).symm p₀ = ⟨p₀, hp⟩ := Subtype.ext ((W.openPartialHomeomorphSubtypeCoe ⟨⟨p₀, hp⟩⟩).right_inv (x := p₀) (by rw [Opens.openPartialHomeomorphSubtypeCoe_target]; exact hp))
    rwa [e] at k
  · obtain ⟨L, tL, C, Δ, k1, k2⟩ := h.particles x hx' fun e => hne (Subtype.ext e)
    exact ⟨L, tL, C, Δ, k1.restrictOpens, k2⟩

end Transport

/-! ## 3. The surgery on a spacetime without interaction, for a slice of an open part of `M̂` -/

section Main

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ}

/-- **The spacetime `M⁰` of l.3044–3046**: a singular AdS spacetime homeomorphic to `T × ℝ`, with particles only, so without interaction, `C` its Causality of record, containing a particle of angle `θ`: `ψ` is an isometry of a neighbourhood of a point `p = ψ⁻¹(t₀, c)` of a line on an open part of `𝒫_θ`; and a closed, edgeless, acausal slice `≃ₜ T` passes through `p`. -/
structure IsParticleSpacetime [Fact (0 < θ)] {N : Type w} [TopologicalSpace N] (T : Type*) [TopologicalSpace T] (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (t₀ : ℝ) : Prop where
  spacetime : IsSingularAdSSpacetime N A₀
  particle : A₀.IsParticleStructure
  no_interaction : ∀ z, ¬ A₀.IsInteraction z
  record : C.toPrecausality = A₀.precausality
  homeo : Nonempty (N ≃ₜ T × ℝ)
  iso : A₀.IsIso (particleStructure θ) ψ
  mem : (t₀, apex) ∈ ψ.target
  slice : ∃ S₁ : Set N, ψ.symm (t₀, apex) ∈ S₁ ∧ IsClosed S₁ ∧ A₀.IsEdgeless S₁ ∧ C.IsAcausal S₁ ∧ Nonempty (S₁ ≃ₜ T)

/-- **« `M'`, a subset of `M̂`, is obtained by a surgery on a spacetime without interaction »** (l.3053–3059, l.3069–3070), for the sizes `δ`, `R`: `N₀` is the open deformation retract of `M⁰` (l.3053), of space-like boundary `S₋ ∪ S₊`, `C = {|t − t₀| < δ, σ < R} ⊆ N₀` the cylindrical neighbourhood of `p`, `C₀` that of the interaction; `N₀ ∖ (I⁺(p) ∪ I⁻(p))` and `C₀` are glued, by `Φ`, and the result is `M' ⊆ W`. -/
def IsSlabSurgery [Fact (0 < θ)] {N : Type w} [TopologicalSpace N] (W : Opens M) (T : Type*) [TopologicalSpace T] (𝓐 : SingularKStructure (-1) M) (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (p₀ : M) (t₀ δ R : ℝ) (Φ : offFutures B (φ p₀) → ParticleSpace θ)
    (A₀ : SingularKStructure (-1) N) (C : Causal.Causality N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (C₀ M' : Opens M) : Prop :=
  ∃ (N₀ : Opens N) (Sm Sp : Set N) (Y : Bool → Set M), IsSlabPairIn W T 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₀ M' N₀ Sm Sp Y ∧
    (IsStrongDeformationRetract (closure (N₀ : Set N)) ∧ IsWeakDeformationRetract (N₀ : Set N)) ∧
    ∃ (hp : p₀ ∈ M') (hpN : ψ.symm (t₀, apex) ∈ N₀) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hp⟩) → N₀), IsSurgery (A₀.restrictOpens N₀) (subChart ψ (tubeOpens ψ t₀ δ R) N₀ ⟨_, hpN⟩) (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hp⟩) B (φ p₀) t₀ Φ Ψ ∧
      ∀ z : N₀, z ∈ range Ψ ↔ (z : N) ∉ C.Iplus ⊤ {ψ.symm (t₀, apex)} ∪ C.Iminus ⊤ {ψ.symm (t₀, apex)}

/-- **The surgery backwards, for a slice of an open part `W` of `M̂`**, `M̂` as in the proposition. `W ∋ p₀` is open, second countable, and has a slice `S₀ ≃ₜ T` through `p₀`: closed, edgeless and acausal in `W`, not in `M̂`. Then `M̂` has an open part `M' ⊆ W`, `≃ₜ T × ℝ`, obtained by the surgery from an `M⁰ ≃ₜ T × ℝ` without interaction, one `M⁰` serving all the sizes; and if the inclusion of `S₀` in `W` is a homotopy equivalence, `M'` is a deformation retract of `W` (DEC-291). -/
theorem example_slab_open {W : Opens M} [SecondCountableTopology W] (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ)
    {D : Opens M} (hD : (D : Set M) ⊆ φ.source) (hpD : p₀ ∈ D) (hW : p₀ ∈ W) {S₀ : Set W} (hS₀ : IsInteractionSlice (𝓐.restrictOpens W) B (localChart φ D W ⟨p₀, hW⟩) ⟨p₀, hW⟩ S₀) {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧
        ∃ (M₀ : Type u) (_ : TopologicalSpace M₀) (A₀ : SingularKStructure (-1) M₀) (C : Causal.Causality M₀) (ψ : OpenPartialHomeomorph M₀ (ParticleSpace θ)), IsParticleSpacetime T A₀ C ψ t₀ ∧
          ∀ U ∈ 𝓝 p₀, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ C₀ M' : Opens M, closure (C₀ : Set M) ⊆ U ∧ IsSlabSurgery W T 𝓐 φ B p₀ t₀ δ R Φ A₀ C ψ C₀ M' ∧
            (IsHEquivInclusion S₀ → IsStrongDeformationRetract (Subtype.val ⁻¹' closure (M' : Set M) : Set W) ∧ IsWeakDeformationRetract (Subtype.val ⁻¹' (M' : Set M) : Set W)) := by
  obtain ⟨e⟩ := hT
  haveI := h.spacetime.1.t2Space
  haveI : LocallyCompactSpace M := locallyCompactSpace_of_manifold h.spacetime.1
  obtain ⟨hx, h0, k⟩ := example_slab (isOneInteraction_restrict h hW) hB hS (isIso_localChart hφ _) ((mem_localChart_source hD).2 hpD) hS₀
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨hx, h0, fun t₀ => ?_⟩
  obtain ⟨Φ, key, M₀, tM, A₀, C, ψ, a1, a2, a3, a4, ⟨a5⟩, a6, a7, ⟨S₁, b1, b2, b3, b4, ⟨b5⟩⟩, m⟩ := k t₀
  refine ⟨Φ, key, M₀, tM, A₀, C, ψ, ⟨a1, a2, a3, a4, ⟨a5.trans (e.prodCongr (Homeomorph.refl ℝ))⟩, a6, a7, S₁, b1, b2, b3, b4, ⟨b5.trans e⟩⟩, fun U hU => ?_⟩
  obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hU ((D ⊓ W).isOpen.mem_nhds ⟨hpD, hW⟩))
  obtain ⟨r₀, r1, r2⟩ := m _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hK)
  refine ⟨r₀, r1, fun δ R hδ hδR hR => ?_⟩
  obtain ⟨C₀, M', N₀, Sm, Sp, Y, p1, p2, p3, ⟨hp, hpN, Ψ, p4, p5⟩, p6⟩ := r2 δ R hδ hδR hR
  have hcl : closure (up C₀ : Set M) ⊆ K := closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact p2 (subset_closure hy)) hKc
  obtain ⟨Ψ', q1, q2, -⟩ := isSurgery_up p4 hφ hD (subset_closure.trans p1.closure_sub) p1.C_sub ((mem_up (W := W) _).2 hp)
  refine ⟨up C₀, up M', hcl.trans (hKs.trans inter_subset_left), ⟨N₀, Sm, Sp, _, isSlabPairIn_up e p1 fun y hy => ⟨hD (hKs (hcl hy)).2.1, (hKs (hcl hy)).2.2⟩, p3, _, hpN, Ψ', q1, fun z => (Set.ext_iff.1 q2 z).trans (p5 z)⟩, fun hh => ?_⟩
  have e1 : (Subtype.val ⁻¹' (up M' : Set M) : Set W) = M' := preimage_image_eq _ Subtype.val_injective
  have e2 : (Subtype.val ⁻¹' closure (up M' : Set M) : Set W) = closure (M' : Set W) := (IsInducing.subtypeVal.closure_eq_preimage_closure_image _).symm
  rw [e1, e2]; exact p6 hh

/-- A disc of `H_θ` is a plane. -/
theorem nonempty_disc_homeo [Fact (0 < θ)] {R : ℝ} (h0 : 0 < R) (h1 : R < Real.pi / 2) : Nonempty (ball (apex : SphHemiCone θ) R ≃ₜ ℂ) := by
  have ht : 0 < Real.tan R := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) (Real.tan R)
  have e1 : e.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have e2 : e.target = ball 0 (Real.tan R) := OpenPartialHomeomorph.univBall_target _ ht
  exact ⟨(polarHomeo.image _).trans ((Homeomorph.setCongr (by rw [polarHomeo_image_ball (by linarith) h1, e2])).trans (e.toHomeomorphSourceTarget.symm.trans ((Homeomorph.setCongr e1).trans (Homeomorph.Set.univ ℂ))))⟩

/-- **Every neighbourhood of `p₀` contains an open ball `W ∋ p₀`, in the source of `φ`, with a slice through `p₀`, homeomorphic to a plane.** `W` is `φ⁻¹` of a cylindrical neighbourhood of the vertex of `e(Σ)`, matched by `Φ` with a tube `{|t − t₀| < δ, σ < R}` of `𝒫_θ`, and the slice is what corresponds to the disc `{t = t₀}` of the tube. -/
theorem exists_ball_slice (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) {U : Set M} (hU : U ∈ 𝓝 p₀) :
    ∃ (W : Opens M) (hW : p₀ ∈ W), (W : Set M) ⊆ U ∩ φ.source ∧ Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
      ∃ S₀ : Set W, IsInteractionSlice (𝓐.restrictOpens W) B (localChart φ W W ⟨p₀, hW⟩) ⟨p₀, hW⟩ S₀ ∧ Nonempty (S₀ ≃ₜ ℂ) := by
  have hx := h.interaction.map_mem_O hB hφ hp₀
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  obtain ⟨h0, -⟩ := iso_suspension hS.regular hP hf he hθ
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨Φ, key, hcores⟩ := exists_cores hB hS hx 0
  have hO : φ '' (interior U ∩ φ.source) ∈ 𝓝 (φ p₀) := (φ.isOpen_image_of_subset_source (isOpen_interior.inter φ.open_source) inter_subset_right).mem_nhds ⟨p₀, ⟨mem_interior_iff_mem_nhds.2 hU, hp₀⟩, rfl⟩
  obtain ⟨r, r1, r2, r3⟩ := hcores _ hO
  obtain ⟨ρ₀, X, hc, hKO⟩ := r3 (r / 2) r (half_pos r1) (half_lt_self r1) le_rfl
  set Q : Set (Susp S) := {z | z.r < ρ₀ z.dir} with hQ
  have hQO : Q ⊆ φ '' (interior U ∩ φ.source) := fun z (hz : z.r < _) => hKO (show z.r ≤ _ from hz.le)
  let W : Opens M := ⟨φ.source ∩ φ ⁻¹' Q, φ.isOpen_inter_preimage hc.cyl.1⟩
  have hWs : (W : Set M) ⊆ φ.source := inter_subset_left
  have hW : p₀ ∈ W := ⟨hp₀, hc.cyl.2.1⟩
  have hφW : φ '' W = Q := by
    ext z
    refine ⟨by rintro ⟨y, hy, rfl⟩; exact hy.2, fun hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hQO hz
    exact ⟨y, ⟨hy.2, hz⟩, rfl⟩
  have hWU : (W : Set M) ⊆ U := fun y hy => by
    obtain ⟨y', hy', e⟩ := hQO hy.2
    rw [← φ.injOn hy'.2 hy.1 e]; exact interior_subset hy'.1
  obtain ⟨b⟩ := hc.cyl.2.2.1
  refine ⟨W, hW, subset_inter hWU hWs, ⟨(φ.homeomorphOfImageSubsetSource hWs hφW).trans b⟩, _, slice_pull hφ hW hWs (isInteractionSlice_levelSlice hB hS.regular hx key).1, ?_⟩
  -- the slice is the disc `{t = 0, σ < r}`
  let E : Set (offFutures B (φ p₀)) := {z | (Φ z).1 = 0 ∧ (z : Susp S) ∈ Q}
  have hE : Φ '' E = {w : ParticleSpace θ | w.1 = 0 ∧ rad w.2 < r} := by
    ext w
    constructor
    · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, ((hc.tube z).2 h2).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ : w ∈ range Φ := by
        rw [key.range]; intro k
        have k : rad w.2 < |w.1 - 0| := k
        rw [h1, sub_self, abs_zero] at k
        exact k.not_ge (rad_nonneg _)
      exact ⟨z, ⟨h1, (hc.tube z).1 ⟨by rw [h1, sub_self, abs_zero]; exact half_pos r1, h2⟩⟩, rfl⟩
  have hs : (Subtype.val '' {y : W | φ y ∈ levelSlice Φ 0} : Set M) ⊆ φ.source := by rintro _ ⟨y, -, rfl⟩; exact hWs y.2
  have h1 : φ '' (Subtype.val '' {y : W | φ y ∈ levelSlice Φ 0}) = Subtype.val '' E := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, ⟨z', hz', e⟩, rfl⟩, rfl⟩
      exact ⟨z', ⟨hz', by rw [e]; exact y.2.2⟩, e⟩
    · rintro ⟨z', ⟨k1, k2⟩, rfl⟩
      rw [← hφW] at k2
      obtain ⟨y, hy, e⟩ := k2
      exact ⟨y, ⟨⟨y, hy⟩, by show φ y ∈ levelSlice Φ 0; rw [e]; exact ⟨z', k1, rfl⟩, rfl⟩, e⟩
  obtain ⟨d⟩ := nonempty_disc_homeo (θ := θ) r1 r2
  have h2 : ({w : ParticleSpace θ | w.1 = 0 ∧ rad w.2 < r} : Set _) ≃ₜ ball (apex : SphHemiCone θ) r :=
    { toFun := fun w => ⟨w.1.2, mem_ball'.2 w.2.2⟩, invFun := fun y => ⟨(0, y.1), rfl, mem_ball'.1 y.2⟩, left_inv := fun w => Subtype.ext (Prod.ext w.2.1.symm rfl), right_inv := fun _ => rfl,
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  exact ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((φ.homeomorphOfImageSubsetSource hs h1).trans ((IsEmbedding.subtypeVal.homeomorphImage E).symm.trans
    ((key.emb.embedding.homeomorphImage E).trans ((Homeomorph.setCongr hE).trans (h2.trans d)))))⟩

/-- **The converse of the surgery for every `M̂` of the proposition** (l.3062–3071), the surgery being that of l.3044–3059, slab included, and no hypothesis added. `M̂` contains only one interaction `p₀` between particles; `φ` is an isometry of a neighbourhood of `p₀` on an open subset of `e(Σ)`, `Σ` as in the key lemma, of angle `θ`. Then `φ p₀` is the vertex, `θ > 0`, and every neighbourhood `U` of `p₀` in `M̂` contains an open ball `W ∋ p₀` in which, for every `t₀`:
* there are an embedding `Φ` as in the key lemma and an `M⁰ ≃ₜ ℂ × ℝ` without interaction, containing a particle of angle `θ`, with a slice `≃ₜ ℂ` through a point `p` of it (`IsParticleSpacetime`);
* for all `0 < δ < R` small there are open sets `C₀ ⊆ M' ⊆ W` of `M̂`, `p₀ ∈ C₀`, such that **`M' ≃ₜ ℂ × ℝ` is obtained by the surgery from an open deformation retract `N₀ ≃ₜ ℂ × ℝ` of `M⁰` with space-like boundary, which contains the caps of a cylindrical neighbourhood `C` of `p`**, `C₀` being cylindrical in `e(Σ)` (`IsSlabSurgery`); `C₀` is in any smaller neighbourhood `U'` of `p₀`;
* besides, the frontier of `M'` in `W` is two disjoint space-like surfaces `≃ₜ ℂ`, which contain the caps of `C₀`, and `M'` is a deformation retract of `W`, in the form of DEC-291. -/
theorem example_every (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ U ∈ 𝓝 p₀, ∃ W : Opens M, p₀ ∈ W ∧ (W : Set M) ⊆ U ∩ φ.source ∧ Nonempty (W ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
        ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧
          ∃ (M₀ : Type u) (_ : TopologicalSpace M₀) (A₀ : SingularKStructure (-1) M₀) (C : Causal.Causality M₀) (ψ : OpenPartialHomeomorph M₀ (ParticleSpace θ)), IsParticleSpacetime ℂ A₀ C ψ t₀ ∧
            ∀ U' ∈ 𝓝 p₀, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ C₀ M' : Opens M, closure (C₀ : Set M) ⊆ U' ∧ IsSlabSurgery W ℂ 𝓐 φ B p₀ t₀ δ R Φ A₀ C ψ C₀ M' ∧
              IsStrongDeformationRetract (Subtype.val ⁻¹' closure (M' : Set M) : Set W) ∧ IsWeakDeformationRetract (Subtype.val ⁻¹' (M' : Set M) : Set W) := by
  obtain ⟨W₁, hW₁, k1, ⟨a₁⟩, S₁, k2, k3⟩ := exists_ball_slice h hB hS hφ hp₀ univ_mem
  haveI := a₁.secondCountableTopology
  obtain ⟨hx, h0, -⟩ := example_slab_open h hB hS hφ (k1.trans inter_subset_right) hW₁ hW₁ k2 k3
  refine ⟨hx, h0, fun U hU => ?_⟩
  obtain ⟨W, hW, l1, ⟨a⟩, S₀, l2, ⟨b⟩⟩ := exists_ball_slice h hB hS hφ hp₀ hU
  haveI := a.secondCountableTopology
  haveI : ContractibleSpace W := a.contractibleSpace
  haveI : ContractibleSpace S₀ := b.contractibleSpace
  refine ⟨W, hW, l1, ⟨a⟩, fun t₀ => ?_⟩
  obtain ⟨-, _, m⟩ := example_slab_open h hB hS hφ (l1.trans inter_subset_right) hW hW l2 ⟨b⟩
  obtain ⟨Φ, key, M₀, tM, A₀, C, ψ, m1, m2⟩ := m t₀
  refine ⟨Φ, key, M₀, tM, A₀, C, ψ, m1, fun U' hU' => ?_⟩
  obtain ⟨r₀, r1, r2⟩ := m2 U' hU'
  refine ⟨r₀, r1, fun δ R hδ hδR hR => ?_⟩
  obtain ⟨C₀, M', n1, n2, n3⟩ := r2 δ R hδ hδR hR
  exact ⟨C₀, M', n1, n2, n3 isHEquivInclusion_of_contractible⟩

/-- **`GX.SurgerySlab.example_slab` for a space-like surface that is acausal near itself only.** `S₀ ∋ p₀` is closed in `M̂`, and a slice of some open `W ⊇ S₀`: edgeless, and acausal for the curves that stay in `W`. `M̂` may have closed time-like curves through every point near `p₀`. The conclusion is that of `example_slab`, word for word: `M' ≃ₜ S₀ × ℝ`, its frontier in `M̂` is two disjoint closed space-like surfaces, and `M'` is a deformation retract of `M̂` if `S₀ → M̂` is a homotopy equivalence. The proof is that of `example_slab`, from the first stage in `W`. -/
theorem example_slab_closed [SecondCountableTopology M] {S₀ : Set M} (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ)
    {D W : Opens M} (hD : (D : Set M) ⊆ φ.source) (hpD : p₀ ∈ D) (hW : p₀ ∈ W) (hcl : IsClosed S₀) (hSW : S₀ ⊆ W) (hS₀ : IsInteractionSlice (𝓐.restrictOpens W) B (localChart φ D W ⟨p₀, hW⟩) ⟨p₀, hW⟩ (Subtype.val ⁻¹' S₀)) :
    φ p₀ ∈ (Susp.O : Set (Susp S)) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧
        ∃ (M₀ : Type u) (_ : TopologicalSpace M₀) (A₀ : SingularKStructure (-1) M₀) (C : Causal.Causality M₀) (ψ : OpenPartialHomeomorph M₀ (ParticleSpace θ)),
          IsSingularAdSSpacetime M₀ A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧ C.toPrecausality = A₀.precausality ∧ Nonempty (M₀ ≃ₜ S₀ × ℝ) ∧ A₀.IsIso (particleStructure θ) ψ ∧ (t₀, apex) ∈ ψ.target ∧
          (∃ S₁ : Set M₀, ψ.symm (t₀, apex) ∈ S₁ ∧ IsClosed S₁ ∧ A₀.IsEdgeless S₁ ∧ C.IsAcausal S₁ ∧ Nonempty (S₁ ≃ₜ S₀)) ∧
          ∀ U ∈ 𝓝 p₀, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ (C₀ M' : Opens M) (N₀ : Opens M₀) (Sm Sp : Set M₀) (Y : Bool → Set M), IsSlabPair S₀ 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₀ M' N₀ Sm Sp Y ∧ closure (C₀ : Set M) ⊆ U ∧
            (IsStrongDeformationRetract (closure (N₀ : Set M₀)) ∧ IsWeakDeformationRetract (N₀ : Set M₀)) ∧
            (∃ (hp : p₀ ∈ M') (hpN : ψ.symm (t₀, apex) ∈ N₀) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hp⟩) → N₀), IsSurgery (A₀.restrictOpens N₀) (subChart ψ (tubeOpens ψ t₀ δ R) N₀ ⟨_, hpN⟩) (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hp⟩) B (φ p₀) t₀ Φ Ψ ∧
              ∀ z : N₀, z ∈ range Ψ ↔ (z : M₀) ∉ C.Iplus ⊤ {ψ.symm (t₀, apex)} ∪ C.Iminus ⊤ {ψ.symm (t₀, apex)}) ∧
            (IsHEquivInclusion S₀ → IsStrongDeformationRetract (closure (M' : Set M)) ∧ IsWeakDeformationRetract (M' : Set M)) := by
  haveI := h.spacetime.1.t2Space
  haveI : LocallyCompactSpace M := locallyCompactSpace_of_manifold h.spacetime.1
  have hp₀ : p₀ ∈ φ.source := hD hpD
  have hx := h.interaction.map_mem_O hB hφ hp₀
  have hA := hS.regular
  obtain ⟨T, Hm, Hp, Cm, Cp, f, hP, hf, he, hθ⟩ := hS.angle
  obtain ⟨h0, -⟩ := iso_suspension hA hP hf he hθ
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨hx, h0, fun t₀ => ?_⟩
  obtain ⟨Φ, key, hcores⟩ := exists_cores hB hS hx t₀
  refine ⟨Φ, key, ?_⟩
  -- the first stage, in `W`, then read in `M̂`
  obtain ⟨N, tN, A₀, C, ψ, C₁', M₁', hp₁', Ψ', S₁, δ₀, R₀, ρ₀, a1, a2, a3, st', a4, ⟨a5'⟩, a6, a7, a8, a9, a10, a11⟩ := exists_stage (isOneInteraction_restrict h hW) hB hS (isIso_localChart hφ _) ((mem_localChart_source hD).2 hpD) hx hS₀ key hcores
  haveI := a2; haveI := a3
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = up C₁' := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M₁, M₁ = up M₁' := ⟨_, rfl⟩
  have hp₁ : p₀ ∈ M₁ := hM₁ ▸ (mem_up (W := W) ⟨p₀, hW⟩).2 hp₁'
  have hsub : (C₁ : Set M) ⊆ φ.source := by
    rw [hC₁]; rintro _ ⟨y, hy, rfl⟩; exact hD ((mem_localChart_source hD).1 (st'.subφ hy))
  have him : φ '' C₁ = {z : Susp S | z.r < ρ₀ z.dir} := by rw [← a10, hC₁]; exact image_image _ _ _
  obtain ⟨Ψ, q1, -, q3⟩ : ∃ Ψ : offCones B (φ p₀) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) → N, IsSurgery A₀ ψ (𝓐.restrictOpens M₁) (localChart φ C₁ M₁ ⟨p₀, hp₁⟩) B (φ p₀) t₀ Φ Ψ ∧ True ∧ corr Ψ S₁ = Subtype.val '' corr Ψ' S₁ := by
    subst hC₁ hM₁
    obtain ⟨Ψ, q1, -, q3⟩ := isSurgery_up st'.surg hφ hD st'.subφ st'.C_sub hp₁
    exact ⟨Ψ, q1, trivial, q3 S₁⟩
  have hcorr : corr Ψ S₁ = S₀ := by rw [q3, a4, image_preimage_eq_inter_range, Subtype.range_coe]; exact inter_eq_left.2 hSW
  have a5 : Nonempty (S₁ ≃ₜ S₀) := by
    refine ⟨a5'.trans ?_⟩
    exact { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, hSW y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have st : IsStage 𝓐 φ B p₀ t₀ Φ C₁ M₁ hp₁ A₀ C ψ Ψ S₁ :=
    ⟨q1, hC₁ ▸ (mem_up (W := W) ⟨p₀, hW⟩).2 st'.memC, by rw [hC₁, hM₁]; exact up_mono st'.C_sub, hsub, st'.particle, st'.caus, st'.closed, st'.edgeless, st'.acausal, st'.mem, st'.cones, by
      have : IsClosed (corr Ψ S₁) := by rw [hcorr]; exact hcl
      exact this⟩
  obtain ⟨E₀, hE₀⟩ := a9.exists_isConeChange hB hS hx key a6 a8
  obtain ⟨Θ₀, hΘ₀, -⟩ := exists_total st.surg hB hA hx hE₀ a7 (by ext z; rw [mem_localChart_target st.subφ st.C_sub, him]) a11
  -- the spacetime `M⁰`, a slab of `N`
  obtain ⟨S', G, s1, s2, s4, sk, s5, g1, g2, r₁', b0', b1⟩ := st.exists_isStep hB hS hx hφ hcores a5 (Filter.univ_mem : (univ : Set M) ∈ 𝓝 p₀)
  obtain ⟨r₁, b0, b2, b3⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ r₁' ∧ r₁ ≤ 1 := ⟨min r₁' 1, lt_min b0' one_pos, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨E₁, ρ₁, X₁, N₁, Y₁, Λ₁, K, n1, n2, n3, n5, n6, n7, Ω₁, i1, i2, i3, -⟩ := b1 (r₁ / 2) r₁ (half_pos b0) (half_lt_self b0) b2
  obtain ⟨hp₂, hpN, Ψ₂, st₂, q⟩ := K.exists_isStage st g1 g2 n3 s1 s2 s5 n5 n6
  have hS2 : Nonempty ((Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) ≃ₜ S₀) := by
    obtain ⟨e⟩ := s4
    refine ⟨Homeomorph.trans ?_ e⟩
    exact { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, n5 y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hpart := st₂.particle
  -- `M⁰` is a slab about the image of `S'`, so the inclusion of this slice in `M⁰` is a homotopy equivalence
  haveI : LocallyCompactSpace (⟨N₁, K.isOpen⟩ : Opens N) := locallyCompactSpace_of_manifold (IsSingularKSpacetime.restrictOpens a1 _).1
  have hN₁ : IsHEquivInclusion (Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) := by
    obtain ⟨e, he⟩ := exists_hequiv_level i1.isEmbedding i2 (J := Ioo (-1) 1) (by norm_num) fun t ht s hs =>
      abs_lt.1 (by rw [abs_mul, abs_of_nonneg ht.1]; exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.2 hs))
    let j : (Subtype.val ⁻¹' S' : Set (⟨N₁, K.isOpen⟩ : Opens N)) ≃ₜ S' :=
      { toFun := fun y => ⟨y.1, y.2⟩, invFun := fun y => ⟨⟨y.1, n5 y.2⟩, y.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
    exact ⟨(j.toHomotopyEquiv.trans e).trans (Homeomorph.setCongr i3).toHomotopyEquiv, fun w => Subtype.ext (he (j w))⟩
  have hδ₁ : r₁ / 2 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  refine ⟨(⟨N₁, K.isOpen⟩ : Opens N), inferInstance, A₀.restrictOpens ⟨N₁, K.isOpen⟩, sub C ⟨N₁, K.isOpen⟩, _, IsSingularKSpacetime.restrictOpens a1 _, hpart, isInteraction_false hpart, st₂.caus, n1.homeo, st₂.surg.iso, st₂.surg.mem, ⟨_, st₂.mem, st₂.closed, st₂.edgeless, st₂.acausal, hS2⟩, fun U hU => ?_⟩
  obtain ⟨S'', G', t1, t2, t4, tk, t5, g1', g2', r₂, c0, c1⟩ := st₂.exists_isStep hB hS hx hφ hcores hS2 hU
  refine ⟨min r₂ (r₁ / 2), lt_min c0 (half_pos b0), fun δ R hδ hδR hR => ?_⟩
  obtain ⟨E₂, ρ₂, X₂, N₂, Y₂, Λ₂, K₂, m1, m2, m3, m5, m6, m7, Ω, o1, o2, o3, o4⟩ := c1 δ R hδ hδR (hR.trans (min_le_left _ _))
  obtain ⟨k1, k2⟩ := K₂.isSlabPair g1' g2' m3 st₂.memC m1 m2 m7
  obtain ⟨hp₃, hpN₃, Ψ₃, st₃, -⟩ := K₂.exists_isStage st₂ g1' g2' m3 t1 t2 t5 m5 m6
  have hN₂ : IsStrongDeformationRetract (closure N₂) ∧ IsWeakDeformationRetract N₂ := by
    have h1 := isHEquivInclusion_image (j := id) IsEmbedding.id tk (by rw [image_id]; exact hN₁)
    have h2 := retract_of_collar (j := id) IsOpenEmbedding.id o1 o2 o3 o4 (by rw [image_id]; exact isClosed_closure) h1
    rwa [image_id] at h2
  refine ⟨K₂.C₂, K₂.M₂, ⟨N₂, K₂.isOpen⟩, Y₂ false, Y₂ true, _, k1, k2, hN₂, ⟨hp₃, hpN₃, Ψ₃, st₃.surg, fun z => ?_⟩, fun hh => ?_⟩
  · rw [← isSurgery_cones_eq st₂.surg st₂.caus K.δR (K.subChart_target _), st₃.surg.range, mem_compl_iff, not_iff_not]
    have hD : (tubeOpens (subChart ψ (tubeOpens ψ t₀ (r₁ / 2) r₁) ⟨N₁, K.isOpen⟩ ⟨_, hpN⟩) t₀ δ R : Set (⟨N₁, K.isOpen⟩ : Opens N)) ⊆ (subChart ψ (tubeOpens ψ t₀ (r₁ / 2) r₁) ⟨N₁, K.isOpen⟩ ⟨_, hpN⟩).source := fun z hz => hz.1
    exact ⟨fun k => ⟨((mem_subChart_source hD).1 k.1).1, k.2⟩, fun k => ⟨(mem_subChart_source hD).2 (K₂.mem_tube z.2 k.1 (particleCones_subset θ t₀ k.2)).1, k.2⟩⟩
  -- the homeomorphism of `M⁰` on the slab of `M̂`, equal to `Λ₂` on the closure of `N₂`
  have h01 : ∀ q, ρ₂ q < ρ₁ q := fun q => by
    have hpos := K₂.core.star.pos q
    have h1 : Susp.mk (q, ρ₂ q) ∈ {z : Susp S | z.r ≤ ρ₂ z.dir} := by
      show ρ₂ q ≤ ρ₂ (Susp.mk (q, ρ₂ q)).dir; rw [Susp.dir_mk_of_pos hpos]
    have h2 := K₂.small h1
    rw [K.image_C₂] at h2
    have h2 : ρ₂ q < ρ₁ (Susp.mk (q, ρ₂ q)).dir := h2
    rwa [Susp.dir_mk_of_pos hpos] at h2
  obtain ⟨E', hE', hEE⟩ := K₂.change.exists_extend K₂.core.star K.core.star hB hS hx key hδ (hδR.trans_le (hR.trans (min_le_right _ _))) hδ₁ h01
  obtain ⟨Θ, hΘ1, hΘ2⟩ := exists_total st₂.surg hB hA hx hE' K.δR (by ext z; rw [mem_localChart_target st₂.subφ st₂.C_sub, K.image_C₂]) (K.subChart_target _)
  have hag := K₂.eq_total hΘ1 hΘ2 hEE h01
  have hj : IsOpenEmbedding fun z => (Θ z : M) := K.M₂.isOpen.isOpenEmbedding_subtypeVal.comp Θ.isOpenEmbedding
  -- the slices of `M̂`
  have hh1 : IsHEquivInclusion (corr Ψ S') := by
    rw [corr_eq st.surg hΘ₀ s5]
    refine isHEquivInclusion_image (IsEmbedding.subtypeVal.comp Θ₀.isEmbedding) sk ?_
    have := corr_eq st.surg hΘ₀ st.cones
    rw [show corr Ψ S₁ = S₀ from hcorr] at this
    exact this ▸ hh
  have hh2 : corr Ψ₂ (Subtype.val ⁻¹' S') = corr Ψ S' := q
  rw [← hh2, corr_eq st₂.surg hΘ1 st₂.cones] at hh1
  have hh3 := isHEquivInclusion_image hj.isEmbedding tk hh1
  have e1 : (K₂.M₂ : Set M) = (fun z => (Θ z : M)) '' N₂ := K₂.pulled_eq hag subset_closure
  have e2 : closure (K₂.M₂ : Set M) = (fun z => (Θ z : M)) '' closure N₂ := (K₂.frontier_pulled g1' g2' m3).1.trans (K₂.pulled_eq hag subset_rfl)
  rw [e1]
  exact retract_of_collar hj o1 o2 o3 o4 (by rw [← e2]; exact isClosed_closure) hh3


/-- **« Closed in `W` » cannot be « closed in `M̂` » in a small `W`**: if the closure of `W` is compact and a slice `S±′` is closed in `M̂`, the surface `T` is compact. So it is never the plane of `example_every`. -/
theorem compact_of_closed [Fact (0 < θ)] {N : Type w} [TopologicalSpace N] {W C₀ M' : Opens M} {T : Type*} [TopologicalSpace T] {t₀ δ R : ℝ} {A₀ : SingularKStructure (-1) N} {C : Causal.Causality N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {N₀ : Opens N} {Sm Sp : Set N} {Y : Bool → Set M}
    (h : IsSlabPairIn W T 𝓐 φ B p₀ t₀ δ R A₀ C ψ C₀ M' N₀ Sm Sp Y) (hW : IsCompact (closure (W : Set M))) {b : Bool} (hb : IsClosed (Y b)) : CompactSpace T := by
  obtain ⟨e⟩ := h.homeo_slice b
  have h1 : Y b ⊆ W := fun y hy => by
    have : y ∈ frontier (M' : Set M) ∩ W := by rw [h.frontier_eq]; cases b; exacts [Or.inl hy, Or.inr hy]
    exact this.2
  haveI := isCompact_iff_compactSpace.1 (hW.of_isClosed_subset hb (h1.trans subset_closure))
  exact e.compactSpace

/-- **Instance, with a true interaction**: every `θ ∈ ]0, 2π[`, `M̂ = e(Σ) ≃ₜ ℂ × ℝ`, `Σ` the double of a triangle of `HS²` with one future vertex and two past ones (l.2844–2848): two particles collide and produce one, of angle `θ`. All the hypotheses of `example_every` hold; those of `example_slab_closed` and of `example_slab_open` too, with `W = M̂`. The part of the conclusion of `example_every` on `M̂` is repeated; the rest is `example_every` applied to these data. -/
theorem instance_every {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) :
    ∃ (T : HSTri.HSTriangle) (B : LiftedSingularHSStructure HSTri.Dbl) (x : Susp HSTri.Dbl), 2 * T.angle 0 = θ ∧ B.toSingular = T.double ∧ Nonempty (Susp HSTri.Dbl ≃ₜ ℂ × ℝ) ∧
      (IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧ IsLiftedSingularHSSurface HSTri.Dbl B ∧ IsKeySphere B.toSingular θ ∧ (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)) ∧ x ∈ (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)).source) ∧
      (SecondCountableTopology (Susp HSTri.Dbl) ∧ ∃ S₀ : Set (Susp HSTri.Dbl), IsClosed S₀ ∧ Nonempty (S₀ ≃ₜ ℂ) ∧ IsInteractionSlice ((B.kSuspStructure (-1)).restrictOpens ⊤) B (localChart (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)) ⊤ ⊤ ⟨x, trivial⟩) ⟨x, trivial⟩ (Subtype.val ⁻¹' S₀)) ∧
      ∀ U ∈ 𝓝 x, ∃ M' : Opens (Susp HSTri.Dbl), x ∈ M' ∧ (M' : Set (Susp HSTri.Dbl)) ⊆ U ∧ Nonempty (M' ≃ₜ ℂ × ℝ) := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨T, B, x, S₀, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := HSTri.instance_slice_triangle h0 h2
  refine ⟨T, B, x, a1, a2, a12, ⟨a7, a3, a5, a8, a9⟩, ⟨a6, S₀, a10.closed, a11, a10.restrict (C₀ := ⊤) (M' := ⊤) trivial le_rfl (fun _ _ => trivial) (subset_univ _)⟩, fun U hU => ?_⟩
  obtain ⟨-, _, k⟩ := example_every a7 a3 a5 a8 a9
  obtain ⟨W, -, l1, -, m⟩ := k U hU
  obtain ⟨Φ, -, M₀, _, A₀, C, ψ, -, m⟩ := m 0
  obtain ⟨r₀, r1, r2⟩ := m U hU
  obtain ⟨C₀, M', -, ⟨N₀, Sm, Sp, Y, p, -⟩, -⟩ := r2 (r₀ / 2) r₀ (half_pos r1) (half_lt_self r1) le_rfl
  exact ⟨M', p.C_sub p.mem, fun y hy => (l1 (p.sub hy)).1, p.homeo⟩

end Main

end GX.SurgeryEvery
