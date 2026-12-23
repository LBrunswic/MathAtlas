import Causal.CBG.Pgcd
import Causal.CExtConnexeSecondCountable
import Causal.ErsUnions
import Causal.GluingGeneric.Basic
import Causal.GluedArcs

/-!
# The abstract `prop:Cauchy_pgcd` holds for causalities that glue, on second countable spaces

Programme target `T-abs-gluing-retype-dens`, its question on causalities that glue. No label of
`ETT.tex` is certified by this file (SCOPE); cited: `prop:Cauchy_pgcd` — `ETT.tex:1945`,
`def:common_sub_extension` — `ETT.tex:1914`, `rem:CBG_analytique` — `ETT.tex:1903`. ETT-layer imports
only, no model, no metric notion.

> There exists a common sub-extension $\pgcd$ of $M_1$ and $M_2$ which is maximal, and it is
> unique up to equivalence. (`ETT.tex:1947–1948`)

> A topological spacetime is a second countable Hausdorff topological space endowed with a
> causality. (`ETT.tex:255`)

* **The theorem** (`cauchyPgcd_of_glues_of_isInjRigid`): the conclusion of `Causal.CauchyPgcdAbstract`,
  for `M₁` and `M₂` second countable, `C₁` a causality that glues, and rigidity asked of the injective
  morphisms only (`IsInjRigid`). The equivalence is a bijective morphism, in both directions. With the
  hypotheses of `CauchyPgcdAbstract`, `IsRigid` included, it is `cauchyPgcd_of_glues`.
* **It is greatest** (`exists_greatest_commonSubExtension`): each common sub-extension has a unique
  morphism into one of them, as the paper's proof says (`ETT.tex:1963–1965`).
* **Convexity without causal arc-connectedness** (`Causality.causallyConvexIn_of_glues`): in a globally
  hyperbolic causality that glues, on a Hausdorff second countable space, an open set with a Cauchy
  surface which is a Cauchy surface of the whole space is causally convex, and globally hyperbolic. So
  is the intersection of two Cauchy inclusions (`IsCauchyEmbedding.inf_causallyConvexIn_of_glues`).
  Instance: `timelikeLine_causallyConvexIn_of_glues`. The relative forms, in an open `B` with
  `AbsolutelyMinimalOn B`: `Causality.causallyConvexIn_of_isCauchySurfaceOn_of_glues`,
  `IsCauchyInclusion.causallyConvexIn_of_glues`, `IsCauchyInclusion.inf_causallyConvexIn_of_glues`, and
  the unions `isCauchyInclusion_iSup_of_glues`, `isCauchyInclusion_sSup_of_glues`.

**The proof** follows the paper's. Its set `ℰ` is `PgcdCandidate`: the open sets `W ⊇ i₁(M₀)` of
`M₁` with an injective morphism `f : W → M₂` such that `f ∘ i₁ = i₂`, and with `i₁(Σ)` as a Cauchy
surface.
1. Two candidates agree on `W ∩ W'`, which is connected (`lem:C_ext_connexe`), by rigidity.
2. The union of the candidates is a candidate. Its map is a morphism because `C₁` glues, and
   injective by a connectedness argument on `f(W) ∩ f'(W')` in `M₂`
   (`PgcdCandidate.eq_of_map_eq`); the paper does not argue the injectivity.
3. The union is globally hyperbolic: by gluing, the relations of `M₁` are realised by causal curves
   (`Causal.GluedArcs`), so it is causally convex.
4. The inverse of an injective morphism into a causality that glues is a morphism
   (`IsEMorphismOn.inv_of_glues`), so each common sub-extension is a candidate.

## Hypothesis checklist

| `Causal.CauchyPgcdAbstract` | here |
|---|---|
| `M₀` connected; `M₁`, `M₂` Hausdorff | ✓ carried |
| `i₁`, `i₂` Cauchy embeddings | ✓ carried |
| `IsRigid C₁ C₂` | ⚠ weakened: `IsInjRigid C₁ C₂`, injective morphisms only; it cannot be dropped (`timelikeLine_not_isInjRigid`) |
| (none) `M₁`, `M₂` second countable | ⚠ strengthened: instances; ETT's (`ETT.tex:255`), and needed (`Causal.LongRayPgcd`) |
| (none) gluing | ⚠ strengthened: `C₁.Glues`, ETT's (DEC-167), and needed (`NoGluing.not_cauchyPgcdAbstract`); nothing asked of `C₀`, `C₂`, or the carriers |

## SCOPE (disclosed)

* **The label stays unmarked.** The paper's morphisms are rigid morphisms of singular
  `(G, X)`-manifolds (DEC-60), and the row's anchor is `Causal.CBG.ett_cauchy_pgcd`. Here they are
  abstract morphisms, and rigidity is the hypothesis `IsInjRigid C₁ C₂` on causal morphisms, false on
  the timelike line (`timelikeLine_not_isRigid`). This file decides the abstract form only.
* **Rigidity is needed, and no rich instance of it is known with the other hypotheses.** Without it the
  uniqueness fails: on the timelike line, which glues, the half-line has two maximal common
  sub-extensions which are not equivalent (`Causal.CBG.causal_pgcd_not_unique`), so `IsInjRigid` fails
  there. The hypotheses hold together on the point space (`pointSpace_cauchyPgcd_of_glues`), a
  degenerate instance. Minkowski space of dimension at least 3 would be a rich one, by a local
  Alexandrov–Zeeman theorem which the library does not have.
* **It cannot serve for the paper's proposition as it stands.** The rigidity of the causal morphisms of
  the `E₀`-manifolds is not known, and causal morphisms include homotheties, which are no
  `𝕄≥0`-morphisms (DEC-60). The convexity and the injectivity steps can serve.
* The carriers of the common sub-extensions are any causalities, as in `CommonSubExtension`. They
  glue automatically: each is isomorphic to an open subset of `M₁`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function
open Relation (TransGen)

universe u v w

/-! ### Morphisms and gluing -/

namespace IsEMorphismOn

variable {M : Type u} {N : Type v} {L : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace L] {C : Causality M} {D : Causality N} {E : Causality L} {W : Opens M} {f : M → N}

/-- **An injective morphism into a causality that glues reflects the relations**: a relation of
`f(V)`, `V ⊆ W` open, between images of points of `V` is a relation of `V`. -/
theorem rel_of_glues (h : IsEMorphismOn C D W f) (hinj : InjOn f W) {V : Opens M} (hVW : V ≤ W)
    {U : Opens N} (hU : (U : Set N) = f '' V) (hD : D.AbsolutelyMinimalOn U) {x y : M} (hx : x ∈ V)
    (hy : y ∈ V) :
    (D.le U (f x) (f y) → C.le V x y) ∧ (D.lt U (f x) (f y) → C.lt V x y) := by
  let S : Set (Opens N) := {O | ∃ V' : Opens M, V' ≤ V ∧ (O : Set N) = f '' V' ∧
    ∀ a ∈ V', ∀ b ∈ V', (C.le V' a b ↔ D.le O (f a) (f b)) ∧ (C.lt V' a b ↔ D.lt O (f a) (f b))}
  have hS : ∀ z ∈ U, ∃ O ∈ S, z ∈ O := by
    intro z hz
    rw [← SetLike.mem_coe, hU] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨V₁, hV₁W, haV₁, -, hm⟩ := h.locally a (hVW ha)
    exact ⟨h.imageOpens (V ⊓ V₁) (inf_le_left.trans hVW),
      ⟨V ⊓ V₁, inf_le_left, rfl, hm _ inf_le_right _ rfl⟩, a, ⟨ha, haV₁⟩, rfl⟩
  have hinf : ∀ O ∈ S, U ⊓ O = O := by
    rintro O ⟨V', hV', hO, -⟩
    refine inf_eq_right.2 fun z hz => ?_
    rw [← SetLike.mem_coe, hO] at hz
    rw [← SetLike.mem_coe, hU]
    exact image_mono hV' hz
  have hmem : ∀ {O : Opens N} {V' : Opens M}, V' ≤ V → (O : Set N) = f '' V' → ∀ {a : M}, a ∈ V →
      f a ∈ O → a ∈ V' := by
    intro O V' hV' hO a ha hfa
    rw [← SetLike.mem_coe, hO] at hfa
    obtain ⟨b, hb, hab⟩ := hfa
    exact hinj (hVW (hV' hb)) (hVW ha) hab ▸ hb
  have hUV : ∀ {z : N}, z ∈ U → ∃ b ∈ V, f b = z := fun {z} hz => by
    rwa [← SetLike.mem_coe, hU] at hz
  constructor
  · intro hxy
    have key : ∀ v, TransGen (fun a b => ∃ O ∈ S, D.le (U ⊓ O) a b) (f x) v →
        ∀ b ∈ V, f b = v → C.le V x b := by
      have step : ∀ a ∈ V, ∀ b ∈ V, (∃ O ∈ S, D.le (U ⊓ O) (f a) (f b)) → C.le V a b := by
        rintro a ha b hb ⟨O, hO, hab⟩
        rw [hinf O hO] at hab
        obtain ⟨V', hV', hO', hm⟩ := hO
        exact C.le_mono hV' ((hm a (hmem hV' hO' ha (D.le_mem_left hab)) b
          (hmem hV' hO' hb (D.le_mem_right hab))).1.2 hab)
      intro v hv
      induction hv with
      | single hl => rintro b hb rfl; exact step _ hx _ hb hl
      | tail _ hl ih =>
        rintro b hb rfl
        obtain ⟨c, hc, rfl⟩ := hUV (let ⟨O, _, h'⟩ := hl; (D.le_mem_left h').1)
        exact C.le_trans (ih c hc rfl) (step _ hc _ hb hl)
    exact key _ ((hD S hS U le_rfl _ _).1 hxy) y hy rfl
  · intro hxy
    have key : ∀ v, TransGen (fun a b => ∃ O ∈ S, D.lt (U ⊓ O) a b) (f x) v →
        ∀ b ∈ V, f b = v → C.lt V x b := by
      have step : ∀ a ∈ V, ∀ b ∈ V, (∃ O ∈ S, D.lt (U ⊓ O) (f a) (f b)) → C.lt V a b := by
        rintro a ha b hb ⟨O, hO, hab⟩
        rw [hinf O hO] at hab
        obtain ⟨V', hV', hO', hm⟩ := hO
        exact C.lt_mono hV' ((hm a (hmem hV' hO' ha (D.lt_mem_left hab)) b
          (hmem hV' hO' hb (D.lt_mem_right hab))).2.2 hab)
      intro v hv
      induction hv with
      | single hl => rintro b hb rfl; exact step _ hx _ hb hl
      | tail _ hl ih =>
        rintro b hb rfl
        obtain ⟨c, hc, rfl⟩ := hUV (let ⟨O, _, h'⟩ := hl; (D.lt_mem_left h').1)
        exact C.lt_trans (ih c hc rfl) (step _ hc _ hb hl)
    exact key _ ((hD S hS U le_rfl _ _).2 hxy) y hy rfl

/-- **The inverse of an injective morphism into a causality that glues is a morphism.** -/
theorem inv_of_glues (h : IsEMorphismOn C D W f) (hinj : InjOn f W) (hD : D.Glues) {g : N → M}
    (hg : LeftInvOn g f W) : IsEMorphismOn D C (h.imageOpens W le_rfl) g := by
  have hpre : ∀ V : Opens N, IsOpen ((W : Set M) ∩ f ⁻¹' V) := fun V =>
    h.continuousOn.isOpen_inter_preimage W.isOpen V.isOpen
  -- `V ⊆ f(W)` is the image of `W ∩ f⁻¹(V)`
  have himg : ∀ V : Opens N, V ≤ h.imageOpens W le_rfl →
      (V : Set N) = f '' ((W : Set M) ∩ f ⁻¹' V) := by
    intro V hV
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := hV hz
      exact ⟨a, ⟨ha, hz⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ha.2
  have hgV : ∀ V : Opens N, V ≤ h.imageOpens W le_rfl → g '' V = (W : Set M) ∩ f ⁻¹' V := by
    intro V hV
    ext a
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hV hz
      rw [hg ha]; exact ⟨ha, hz⟩
    · rintro ⟨ha, hz⟩; exact ⟨f a, hz, hg ha⟩
  have hmem : ∀ {z : N}, z ∈ h.imageOpens W le_rfl → g z ∈ W ∧ f (g z) = z := by
    rintro _ ⟨a, ha, rfl⟩; rw [hg ha]; exact ⟨ha, rfl⟩
  refine ⟨?_, fun V hV => ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_open_iff (h.imageOpens W le_rfl).isOpen).2 fun O hO => ?_
    have : ((h.imageOpens W le_rfl : Opens N) : Set N) ∩ g ⁻¹' O =
        f '' ((W ⊓ ⟨O, hO⟩ : Opens M) : Set M) := by
      ext z
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hz⟩
        rw [mem_preimage, hg ha] at hz
        exact ⟨a, ⟨ha, hz⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha.1, rfl⟩, by rw [mem_preimage, hg ha.1]; exact ha.2⟩
    rw [this]; exact h.isOpen_image _ inf_le_left
  · rw [hgV V hV]; exact hpre V
  · intro V U hV hmaps x y hxy
    have hx := hmem (hV (D.le_mem_left hxy)); have hy := hmem (hV (D.le_mem_right hxy))
    have hxy' : D.le V (f (g x)) (f (g y)) := by rw [hx.2, hy.2]; exact hxy
    refine C.le_mono (V := ⟨_, hpre V⟩) (fun a ha => ?_)
      ((h.rel_of_glues hinj (V := ⟨_, hpre V⟩) inter_subset_left (himg V hV) (hD V)
        ⟨hx.1, D.le_mem_left hxy'⟩ ⟨hy.1, D.le_mem_right hxy'⟩).1 hxy')
    have := hmaps ha.2
    rwa [hg ha.1] at this
  · intro V U hV hmaps x y hxy
    have hx := hmem (hV (D.lt_mem_left hxy)); have hy := hmem (hV (D.lt_mem_right hxy))
    have hxy' : D.lt V (f (g x)) (f (g y)) := by rw [hx.2, hy.2]; exact hxy
    refine C.lt_mono (V := ⟨_, hpre V⟩) (fun a ha => ?_)
      ((h.rel_of_glues hinj (V := ⟨_, hpre V⟩) inter_subset_left (himg V hV) (hD V)
        ⟨hx.1, D.lt_mem_left hxy'⟩ ⟨hy.1, D.lt_mem_right hxy'⟩).2 hxy')
    have := hmaps ha.2
    rwa [hg ha.1] at this
  · intro x hx
    refine ⟨_, le_rfl, hx, fun a ha b hb hab => ?_, fun V hV U hU y hy z hz => ?_⟩
    · rw [← (hmem ha).2, ← (hmem hb).2, hab]
    · have hUV : (U : Set M) = (W : Set M) ∩ f ⁻¹' V := hU.trans (hgV V hV)
      have hVU : (V : Set N) = f '' U := by rw [hUV]; exact himg V hV
      have hUW : U ≤ W := fun a ha => by
        rw [← SetLike.mem_coe, hUV] at ha; exact ha.1
      have hy' := hmem (hV hy); have hz' := hmem (hV hz)
      have hgy : g y ∈ U := by
        rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem g hy
      have hgz : g z ∈ U := by
        rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem g hz
      have hmaps : MapsTo f U V := fun a ha => (hUV.subset ha).2
      have hr := h.rel_of_glues hinj hUW hVU (hD V) hgy hgz
      rw [hy'.2, hz'.2] at hr
      refine ⟨⟨hr.1, fun h' => ?_⟩, ⟨hr.2, fun h' => ?_⟩⟩
      · have := h.map_le U V hUW hmaps h'; rwa [hy'.2, hz'.2] at this
      · have := h.map_lt U V hUW hmaps h'; rwa [hy'.2, hz'.2] at this

/-- Morphisms on open sets compose. -/
theorem comp_mapsTo {W' : Opens N} {g : N → L} (hg : IsEMorphismOn D E W' g)
    (hf : IsEMorphismOn C D W f) (hmaps : MapsTo f W W') : IsEMorphismOn C E W (g ∘ f) := by
  have hle : ∀ {V : Opens M} (hV : V ≤ W), hf.imageOpens V hV ≤ W' := by
    rintro V hV _ ⟨a, ha, rfl⟩; exact hmaps (hV ha)
  refine ⟨hg.continuousOn.comp hf.continuousOn hmaps, fun V hV => ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [image_comp]; exact hg.isOpen_image (hf.imageOpens V hV) (hle hV)
  · intro V U hV hm x y hxy
    exact hg.map_le (hf.imageOpens V hV) U (hle hV) (by rintro _ ⟨a, ha, rfl⟩; exact hm ha)
      (hf.map_le V (hf.imageOpens V hV) hV (fun a ha => ⟨a, ha, rfl⟩) hxy)
  · intro V U hV hm x y hxy
    exact hg.map_lt (hf.imageOpens V hV) U (hle hV) (by rintro _ ⟨a, ha, rfl⟩; exact hm ha)
      (hf.map_lt V (hf.imageOpens V hV) hV (fun a ha => ⟨a, ha, rfl⟩) hxy)
  · obtain ⟨V₁, hV₁W, hx₁, hinj₁, hm₁⟩ := hf.locally x hx
    obtain ⟨V₂, -, hx₂, hinj₂, hm₂⟩ := hg.locally (f x) (hmaps hx)
    let V : Opens M :=
      V₁ ⊓ ⟨(W : Set M) ∩ f ⁻¹' V₂, hf.continuousOn.isOpen_inter_preimage W.isOpen V₂.isOpen⟩
    refine ⟨V, inf_le_left.trans hV₁W, ⟨hx₁, hx, hx₂⟩, fun y hy z hz h =>
      hinj₁ hy.1 hz.1 (hinj₂ hy.2.2 hz.2.2 h), fun V' hV' U hU y hy z hz => ?_⟩
    have hV'W : V' ≤ W := hV'.trans (inf_le_left.trans hV₁W)
    have h1 := hm₁ V' (hV'.trans inf_le_left) (hf.imageOpens V' hV'W) rfl y hy z hz
    have h2 := hm₂ (hf.imageOpens V' hV'W) (by rintro _ ⟨a, ha, rfl⟩; exact (hV' ha).2.2) U
      (by rw [hU, image_comp]; rfl) (f y) ⟨y, hy, rfl⟩ (f z) ⟨z, hz, rfl⟩
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- **Being a morphism is local**, out of a causality that glues. -/
theorem of_locally (hC : C.Glues)
    (h : ∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ IsEMorphismOn C D V f) :
    IsEMorphismOn C D W f := by
  refine ⟨fun x hx => ?_, fun V hV => isOpen_iff_mem_nhds.2 ?_, ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨V, -, hxV, hf⟩ := h x hx
    exact (hf.continuousOn.continuousAt (V.isOpen.mem_nhds hxV)).continuousWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨V', -, hxV', hf⟩ := h x (hV hx)
    exact Filter.mem_of_superset ((hf.isOpen_image (V ⊓ V') inf_le_right).mem_nhds
      ⟨x, ⟨hx, hxV'⟩, rfl⟩) (image_mono inter_subset_left)
  · intro V U hV hmaps x y hxy
    have hc := (hC W {V' | IsEMorphismOn C D V' f} (fun z hz =>
      let ⟨V', _, hzV', hf⟩ := h z hz; ⟨V', hf, hzV'⟩) V hV x y).1 hxy
    have step : ∀ a b, (∃ O ∈ {V' : Opens M | IsEMorphismOn C D V' f}, C.le (V ⊓ O) a b) →
        D.le U (f a) (f b) := by
      rintro a b ⟨O, hO, hab⟩
      exact IsEMorphismOn.map_le hO (V ⊓ O) U inf_le_right (fun z hz => hmaps hz.1) hab
    clear hxy
    induction hc with
    | single hl => exact step _ _ hl
    | tail _ hl ih => exact D.le_trans ih (step _ _ hl)
  · intro V U hV hmaps x y hxy
    have hc := (hC W {V' | IsEMorphismOn C D V' f} (fun z hz =>
      let ⟨V', _, hzV', hf⟩ := h z hz; ⟨V', hf, hzV'⟩) V hV x y).2 hxy
    have step : ∀ a b, (∃ O ∈ {V' : Opens M | IsEMorphismOn C D V' f}, C.lt (V ⊓ O) a b) →
        D.lt U (f a) (f b) := by
      rintro a b ⟨O, hO, hab⟩
      exact IsEMorphismOn.map_lt hO (V ⊓ O) U inf_le_right (fun z hz => hmaps hz.1) hab
    clear hxy
    induction hc with
    | single hl => exact step _ _ hl
    | tail _ hl ih => exact D.lt_trans ih (step _ _ hl)
  · obtain ⟨V, hVW, hxV, hf⟩ := h x hx
    obtain ⟨V₁, hV₁, hxV₁, hinj, hm⟩ := hf.locally x hxV
    exact ⟨V₁, hV₁.trans hVW, hxV₁, hinj, hm⟩

end IsEMorphismOn

section Subtype

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M}
  {D : Causality N}

/-- The inclusion of an open subset, with the restricted causality, is a morphism. -/
theorem isEMorphism_val_restrict (C : Causality M) (U : Opens M) :
    IsEMorphism ((C.restrict U).toSubtype) C (Subtype.val : U → M) where
  continuousOn := continuous_subtype_val.continuousOn
  isOpen_image V _ := (imageOpens V).isOpen
  map_le V U' _ hmaps x y hxy := C.le_mono (V := imageOpens V)
    (by rintro _ ⟨z, hz, rfl⟩; exact hmaps hz) hxy
  map_lt V U' _ hmaps x y hxy := C.lt_mono (V := imageOpens V)
    (by rintro _ ⟨z, hz, rfl⟩; exact hmaps hz) hxy
  locally x _ := ⟨⊤, le_rfl, trivial, Subtype.val_injective.injOn, fun V' _ U' hU y _ z _ => by
    have : U' = imageOpens V' := SetLike.coe_injective hU
    subst this
    exact ⟨Iff.rfl, Iff.rfl⟩⟩

/-- A morphism with values in an open set `U` is a morphism into `U` with the restricted
causality. -/
theorem IsEMorphism.codRestrict {f : N → M} (hf : IsEMorphism D C f) {U : Opens M}
    (hU : ∀ x, f x ∈ U) :
    IsEMorphism D ((C.restrict U).toSubtype) (fun x => (⟨f x, hU x⟩ : U)) := by
  have hfc : Continuous f := by
    have := hf.continuousOn; rwa [Opens.coe_top, continuousOn_univ] at this
  have himg : ∀ V : Set N, (Subtype.val : U → M) '' ((fun x => (⟨f x, hU x⟩ : U)) '' V) = f '' V :=
    fun V => by rw [image_image]
  refine ⟨(hfc.subtype_mk hU).continuousOn, fun V hV => ?_, ?_, ?_, fun x hx => ?_⟩
  · have : (fun x => (⟨f x, hU x⟩ : U)) '' V = Subtype.val ⁻¹' (f '' V) := by
      rw [← himg, preimage_image_eq _ Subtype.val_injective]
    rw [this]; exact (hf.isOpen_image V hV).preimage continuous_subtype_val
  · intro V U' hV hmaps x y hxy
    exact hf.map_le V (imageOpens U') hV (fun z hz => ⟨_, hmaps hz, rfl⟩) hxy
  · intro V U' hV hmaps x y hxy
    exact hf.map_lt V (imageOpens U') hV (fun z hz => ⟨_, hmaps hz, rfl⟩) hxy
  · obtain ⟨V, hV, hxV, hinj, hm⟩ := hf.locally x hx
    refine ⟨V, hV, hxV, fun a ha b hb hab => hinj ha hb (congrArg Subtype.val hab),
      fun V' hV' U' hU' y hy z hz => hm V' hV' (imageOpens U') ?_ y hy z hz⟩
    show Subtype.val '' (U' : Set U) = f '' V'
    rw [hU', himg]

end Subtype

/-! ### Convexity and global hyperbolicity without causal arc-connectedness -/

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-- In a Hausdorff second countable space, an open `B` globally hyperbolic and absolutely minimal
realises each `p ≤_B q` by a causal curve (`Precausality.GloballyHyperbolicOn.exists_causalCurveOn`). -/
theorem exists_causalCurveOn_of_glues [T2Space M] [SecondCountableTopology M] {B : Opens M}
    (hG : C.GloballyHyperbolicOn B) (hA : C.AbsolutelyMinimalOn B) {p q : M} (hpq : C.le B p q) :
    ∃ γ : ℝ → M, C.CausalCurveOn B γ 0 1 ∧ γ 0 = p ∧ γ 1 = q :=
  Precausality.GloballyHyperbolicOn.exists_causalCurveOn (P := C.toPrecausality) hG hA hpq

/-- **An open set causally convex in an open `B`, globally hyperbolic and absolutely minimal, is
globally hyperbolic**, on a Hausdorff second countable space: its diamonds are those of `B`. It is
`GloballyHyperbolicOn.of_causallyConvexIn` with gluing in place of causal arc-connectedness. -/
theorem GloballyHyperbolicOn.of_causallyConvexIn_of_glues [T2Space M]
    [SecondCountableTopology M] {A B : Opens M} (hG : C.GloballyHyperbolicOn B)
    (hA : C.AbsolutelyMinimalOn B) (hconv : C.CausallyConvexIn (A : Set M) B) : C.GloballyHyperbolicOn A := by
  have hAB : A ≤ B := hconv.1
  have hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y := hG.1
  -- a relation of `B` between points of `A` is one of `A`: its curve stays in `A`
  have hle : ∀ {x y : M}, x ∈ A → y ∈ A → C.le B x y → C.le A x y := by
    intro x y hx hy hxy
    obtain ⟨γ, hγ, rfl, rfl⟩ := exists_causalCurveOn_of_glues hG hA hxy
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A := fun t ht => hconv.2 _ hx _ hy (mem_diamond.2
      ⟨hγ.le_of_le le_rfl ht.1 ht.2, hγ.le_of_le ht.1 ht.2 le_rfl⟩)
    exact (show C.CausalCurveOn A γ 0 1 from
      CurveOn.restrict hγ le_rfl le_rfl hAB hmem).le_of_le le_rfl zero_le_one le_rfl
  refine ⟨fun x y hxy hyx => hanti (C.le_mono hAB hxy) (C.le_mono hAB hyx),
    fun p q => ?_⟩
  by_cases hpq : p ∈ A ∧ q ∈ A
  · have heq : C.diamond A p q = C.diamond B p q := by
      ext z
      rw [mem_diamond, mem_diamond]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨C.le_mono hAB h1, C.le_mono hAB h2⟩
      · rintro ⟨h1, h2⟩
        have hz : z ∈ A := hconv.2 p hpq.1 q hpq.2 (mem_diamond.2 ⟨h1, h2⟩)
        exact ⟨hle hpq.1 hz h1, hle hz hpq.2 h2⟩
    rw [heq]; exact hG.2 p q
  · have heq : C.diamond A p q = ∅ := eq_empty_of_forall_notMem fun z hz =>
      hpq ⟨C.le_mem_left (mem_diamond.1 hz).1, C.le_mem_right (mem_diamond.1 hz).2⟩
    rw [heq]; exact isCompact_empty

/-- **An open set `A ≤ B` with a Cauchy surface which is one of `B` is causally convex in `B`, and
globally hyperbolic**, for `B` globally hyperbolic and absolutely minimal, on a Hausdorff second
countable space. It is `causallyConvexIn_of_isCauchySurfaceOn` with `AbsolutelyMinimalOn B` in place of
`CausallyArcConnectedOn B`, and with `B` globally hyperbolic where that form asks `≤_B` antisymmetric only. -/
theorem causallyConvexIn_of_isCauchySurfaceOn_of_glues [T2Space M] [SecondCountableTopology M]
    {A B : Opens M} (hG : C.GloballyHyperbolicOn B) (hA : C.AbsolutelyMinimalOn B) (hAB : A ≤ B)
    {S : Set M} (hSA : S ⊆ A)
    (hAS : C.IsCauchySurfaceOn A S) (hS : C.IsCauchySurfaceOn B S) :
    C.CausallyConvexIn (A : Set M) B ∧ C.GloballyHyperbolicOn A := by
  have hext := curvesExtendOn_of_t1_secondCountable C B
  have hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y := hG.1
  have hcurve : ∀ {p q : M}, C.le B p q → ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible B I c ∧
      p ∈ c '' I ∧ q ∈ c '' I := by
    intro p q hpq
    obtain ⟨γ, hγ, h0, h1⟩ := exists_causalCurveOn_of_glues hG hA hpq
    obtain ⟨I, c, hc, hsub⟩ := hext γ 0 1 zero_le_one hγ
    exact ⟨I, c, hc, h0 ▸ hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩,
      h1 ▸ hsub ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have hacausal : ∀ {x y : M}, x ∈ S → y ∈ S → C.le B x y → x = y := by
    intro x y hx hy hxy
    obtain ⟨I, c, hc, hxc, hyc⟩ := hcurve hxy
    exact (hS I c hc).unique ⟨hxc, hx⟩ ⟨hyc, hy⟩
  have hconv : C.CausallyConvexIn (A : Set M) B := by
    refine ⟨hAB, fun p hp q hq r hr => ?_⟩
    obtain ⟨hpr, hrq⟩ := mem_diamond.1 hr
    by_contra hrA
    obtain ⟨I₁, c₁, hc₁, ⟨tp, htp, hctp⟩, ⟨tr, htr, hctr⟩⟩ := hcurve hpr
    have hptr : tp ≤ tr := le_of_not_gt fun h => hrA (by
      have h' := hc₁.1.le_of_le htr htp h.le
      rw [hctp, hctr] at h'
      rw [← hanti hpr h']; exact hp)
    obtain ⟨τ₁, hτ₁, hτ₁S, h₁, -⟩ := exists_mem_cauchy_side hanti hAB hAS hc₁ htp
      (by rw [hctp]; exact hp) (by rw [hctr]; exact hrA)
    have hs₁r : C.le B (c₁ τ₁) r := by
      rw [← hctr]; exact hc₁.1.le_of_le hτ₁ htr (h₁ hptr).le
    obtain ⟨I₂, c₂, hc₂, ⟨tr', htr', hctr'⟩, ⟨tq, htq, hctq⟩⟩ := hcurve hrq
    have hrtq : tr' ≤ tq := le_of_not_gt fun h => hrA (by
      have h' := hc₂.1.le_of_le htq htr' h.le
      rw [hctq, hctr'] at h'
      rw [hanti hrq h']; exact hq)
    obtain ⟨τ₂, hτ₂, hτ₂S, -, h₂⟩ := exists_mem_cauchy_side hanti hAB hAS hc₂ htq
      (by rw [hctq]; exact hq) (by rw [hctr']; exact hrA)
    have hrs₂ : C.le B r (c₂ τ₂) := by
      rw [← hctr']; exact hc₂.1.le_of_le htr' hτ₂ (h₂ hrtq).le
    rw [← hacausal hτ₁S hτ₂S (C.le_trans hs₁r hrs₂)] at hrs₂
    exact hrA (hanti hrs₂ hs₁r ▸ hSA hτ₁S)
  exact ⟨hconv, hG.of_causallyConvexIn_of_glues hA hconv⟩

/-- The case `B = ⊤`. -/
theorem causallyConvexIn_of_glues [T2Space M] [SecondCountableTopology M]
    (hG : C.GloballyHyperbolic) (hA : C.AbsolutelyMinimal) {A : Opens M} {S : Set M} (hSA : S ⊆ A)
    (hAS : C.IsCauchySurfaceOn A S) (hS : C.IsCauchySurface S) :
    C.CausallyConvexIn (A : Set M) ⊤ ∧ C.GloballyHyperbolicOn A :=
  causallyConvexIn_of_isCauchySurfaceOn_of_glues (B := ⊤) hG
    (Precausality.absolutelyMinimal_iff.1 hA) le_top hSA hAS hS

end Causality

section Inclusion

variable {M : Type u} [TopologicalSpace M] {C : Causality M} [T2Space M] [SecondCountableTopology M]

/-- **A Cauchy inclusion `A → B` is causally convex in `B`**, for `B` absolutely minimal: the form
`IsCauchyInclusion.causallyConvexIn_of_secondCountable` with gluing in place of causal
arc-connectedness. -/
theorem IsCauchyInclusion.causallyConvexIn_of_glues {A B : Opens M} (h : IsCauchyInclusion C A B)
    (hA : C.AbsolutelyMinimalOn B) : C.CausallyConvexIn (A : Set M) B := by
  obtain ⟨hAB, -, hGB, S, hSA, hAS, hBS⟩ := h
  exact (Causality.causallyConvexIn_of_isCauchySurfaceOn_of_glues hGB hA hAB hSA hAS hBS).1

/-- **The union of Cauchy inclusions is a Cauchy inclusion, causally convex in `B`**: the form
`isCauchyInclusion_iSup_of_secondCountable` with `AbsolutelyMinimalOn B` in place of
`CausallyArcConnectedOn B`. -/
theorem isCauchyInclusion_iSup_of_glues {ι : Sort*} [Nonempty ι] {A B : Opens M} {W : ι → Opens M}
    (hA : C.AbsolutelyMinimalOn B) (hB : IsCauchyInclusion C A B)
    (hW : ∀ i, IsCauchyInclusion C A (W i)) (hWB : ∀ i, W i ≤ B) :
    IsCauchyInclusion C A (⨆ i, W i) ∧ C.CausallyConvexIn ((⨆ i, W i : Opens M) : Set M) B := by
  obtain ⟨-, hGA, hGB, S, hSA, hSA', hSB⟩ := hB
  have hSW : ∀ i, C.IsCauchySurfaceOn (W i) S := fun i => by
    obtain ⟨hAW, -, hGW, S', hS'A, hS'A', hS'W⟩ := hW i
    exact Causality.IsCauchySurfaceOn.of_le hGW.1 hAW hS'A hSA hS'A' hSA' hS'W
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hAU : A ≤ ⨆ i, W i := (hW i₀).1.trans (le_iSup W i₀)
  have hSU := Causality.isCauchySurfaceOn_iSup_of_secondCountable hGB.1 hWB hSW hSB
  have h := Causality.causallyConvexIn_of_isCauchySurfaceOn_of_glues hGB hA (iSup_le hWB)
    (fun _ hx => hAU (hSA hx)) hSU hSB
  exact ⟨⟨hAU, hGA, h.2, S, hSA, hSA', hSU⟩, h.1⟩

/-- `isCauchyInclusion_iSup_of_glues` for a set of open sets. -/
theorem isCauchyInclusion_sSup_of_glues {A B : Opens M} {𝒲 : Set (Opens M)} (hne : 𝒲.Nonempty)
    (hA : C.AbsolutelyMinimalOn B) (hB : IsCauchyInclusion C A B)
    (hW : ∀ W ∈ 𝒲, IsCauchyInclusion C A W) (hWB : ∀ W ∈ 𝒲, W ≤ B) :
    IsCauchyInclusion C A (sSup 𝒲) ∧ C.CausallyConvexIn ((sSup 𝒲 : Opens M) : Set M) B := by
  haveI : Nonempty 𝒲 := hne.to_subtype
  rw [sSup_eq_iSup']
  exact isCauchyInclusion_iSup_of_glues hA hB (fun W => hW W.1 W.2) fun W => hWB W.1 W.2

/-- **The intersection of two Cauchy inclusions `R → A`, `R → A'` in an open `B` is causally convex in
`B`, and globally hyperbolic**, for `B` absolutely minimal and `R` Cauchy-included in `B`. -/
theorem IsCauchyInclusion.inf_causallyConvexIn_of_glues {R A A' B : Opens M}
    (hR : IsCauchyInclusion C R B) (hA : IsCauchyInclusion C R A) (hA' : IsCauchyInclusion C R A')
    (hAB : A ≤ B) (hAB' : A' ≤ B) (hB : C.AbsolutelyMinimalOn B) :
    C.CausallyConvexIn ((A ⊓ A' : Opens M) : Set M) B ∧ C.GloballyHyperbolicOn (A ⊓ A') := by
  have hAc := (hA.of_le hR hAB).causallyConvexIn_of_glues hB
  have hAc' := (hA'.of_le hR hAB').causallyConvexIn_of_glues hB
  have hconv : C.CausallyConvexIn ((A ⊓ A' : Opens M) : Set M) B :=
    ⟨inter_subset_left.trans hAB, fun p hp q hq z hz =>
      ⟨hAc.2 p hp.1 q hq.1 hz, hAc'.2 p hp.2 q hq.2 hz⟩⟩
  exact ⟨hconv, hR.2.2.1.of_causallyConvexIn_of_glues hB hconv⟩

end Inclusion

/-- **The intersection of two Cauchy inclusions is causally convex, and globally hyperbolic**, for a
causality that glues on a Hausdorff second countable space: `IsCauchyEmbedding.inf_causallyConvexIn`
with gluing in place of causal arc-connectedness. -/
theorem IsCauchyEmbedding.inf_causallyConvexIn_of_glues {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    {C : Causality M} {D : Causality N} {φ : M → N} (hφ : IsCauchyEmbedding C D φ)
    (hD : D.AbsolutelyMinimal) {A B : Opens N} (hA : IsCauchyInclusion D hφ.rangeOpens A)
    (hB : IsCauchyInclusion D hφ.rangeOpens B) :
    D.CausallyConvexIn ((A ⊓ B : Opens N) : Set N) ⊤ ∧ D.GloballyHyperbolicOn (A ⊓ B) := by
  obtain ⟨S, hS, hS'⟩ := hφ.exists_cauchy
  have hG := hφ.globallyHyperbolic_target
  have hsub : φ '' S ⊆ (hφ.rangeOpens : Set N) := by
    rw [IsCauchyEmbedding.coe_rangeOpens]; exact image_subset_range φ S
  have hAc := (Causality.causallyConvexIn_of_glues hG hD (hsub.trans hA.1)
    (hφ.isCauchySurfaceOn_of_isCauchyInclusion hA hS) hS').1
  have hBc := (Causality.causallyConvexIn_of_glues hG hD (hsub.trans hB.1)
    (hφ.isCauchySurfaceOn_of_isCauchyInclusion hB hS) hS').1
  have hconv : D.CausallyConvexIn ((A ⊓ B : Opens N) : Set N) ⊤ :=
    ⟨fun _ _ => trivial, fun p hp q hq z hz =>
      ⟨hAc.2 p hp.1 q hq.1 hz, hBc.2 p hp.2 q hq.2 hz⟩⟩
  exact ⟨hconv, Causality.GloballyHyperbolicOn.of_causallyConvexIn_of_glues (B := ⊤) hG
    (Precausality.absolutelyMinimal_iff.1 hD) hconv⟩

/-- **An instance of the convexity theorem** (kb/0011): on the timelike line, `]-1, 1[` with its Cauchy
surface `{0}`. -/
theorem timelikeLine_causallyConvexIn_of_glues :
    timelikeLine.CausallyConvexIn (ersWitnessIoo : Set ℝ) ⊤ ∧
      timelikeLine.GloballyHyperbolicOn ersWitnessIoo :=
  Causality.causallyConvexIn_of_glues timelikeLine_globallyHyperbolic timelikeLine_absolutelyMinimal
    (S := {0}) (by rw [singleton_subset_iff]; exact ⟨by norm_num, one_pos⟩)
    (timelikeLine_isCauchySurfaceOn_Ioo one_pos rfl) timelikeLine_isCauchySurface_zero

/-! ### Rigidity of injective morphisms -/

/-- **Rigidity of the injective morphisms**: two abstract morphisms, both injective on a connected open
set and agreeing on a non-empty open subset of it, agree on it. It is `IsRigid` for injective maps
only, and the proof of `prop:Cauchy_pgcd` needs no more. -/
def IsInjRigid {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (C : Causality M)
    (D : Causality N) : Prop :=
  ∀ V : Opens M, IsConnected (V : Set M) → ∀ f g : M → N, InjOn f V → InjOn g V →
    IsEMorphismOn C D V f → IsEMorphismOn C D V g → ∀ O : Opens M, O ≤ V → (O : Set M).Nonempty →
      EqOn f g O → EqOn f g V

theorem IsRigid.isInjRigid {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {C : Causality M} {D : Causality N} (h : IsRigid C D) : IsInjRigid C D :=
  fun V hV f g _ _ hf hg => h V hV f g hf hg

/-! ### The candidates: the set `ℰ` of the paper's proof -/

section Pgcd

variable {M₀ M₁ M₂ : Type u} [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {C₀ : Causality M₀} {C₁ : Causality M₁} {C₂ : Causality M₂} {i₁ : M₀ → M₁} {i₂ : M₀ → M₂}
  {S : Set M₀}

/-- **The set `ℰ`** of the proof of `prop:Cauchy_pgcd` (`ETT.tex:1951–1955`), with `f` injective and
the Cauchy surface `i₁(S)` fixed: an open `W ⊇ i₁(M₀)` of `M₁` of which `i₁(S)` is a Cauchy surface,
and an injective morphism `f` on `W` such that `f ∘ i₁ = i₂`. -/
structure PgcdCandidate (C₁ : Causality M₁) (C₂ : Causality M₂) (i₁ : M₀ → M₁) (i₂ : M₀ → M₂)
    (S : Set M₀) (W : Opens M₁) (f : M₁ → M₂) : Prop where
  range_subset : range i₁ ⊆ W
  cauchy : C₁.IsCauchySurfaceOn W (i₁ '' S)
  mor : IsEMorphismOn C₁ C₂ W f
  comm : f ∘ i₁ = i₂
  injOn : InjOn f W

variable [T2Space M₁] [T2Space M₂]

omit [T2Space M₁] [T2Space M₂] in
/-- `i₁(M₀)` with `i₂ ∘ i₁⁻¹` is a candidate. -/
theorem pgcdCandidate_range [Nonempty M₀] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (h₂ : IsCauchyEmbedding C₀ C₂ i₂) (hg₁ : C₁.Glues) (hS : C₀.IsCauchySurface S) :
    PgcdCandidate C₁ C₂ i₁ i₂ S h₁.rangeOpens (i₂ ∘ invFun i₁) := by
  have hg : LeftInvOn (invFun i₁) i₁ ((⊤ : Opens M₀) : Set M₀) := fun x _ =>
    leftInverse_invFun h₁.injective x
  refine ⟨h₁.coe_rangeOpens.ge, (h₁.isEMorphism.isCauchySurface_iff h₁.injective S).1 hS,
    IsEMorphismOn.comp_mapsTo h₂.isEMorphism (h₁.isEMorphism.inv_of_glues h₁.injective.injOn hg₁ hg)
      fun _ _ => trivial, ?_, ?_⟩
  · funext x
    show i₂ (invFun i₁ (i₁ x)) = i₂ x
    rw [leftInverse_invFun h₁.injective x]
  · intro a ha b hb hab
    rw [IsCauchyEmbedding.coe_rangeOpens] at ha hb
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    simp only [comp_apply, leftInverse_invFun h₁.injective x, leftInverse_invFun h₁.injective y] at hab
    rw [h₂.injective hab]

namespace PgcdCandidate

variable {W W' : Opens M₁} {f f' : M₁ → M₂}

omit [TopologicalSpace M₀] [T2Space M₁] [T2Space M₂] in
/-- The image `f(W)` has `i₂(S)` as a Cauchy surface. -/
theorem cauchy_image (h : PgcdCandidate C₁ C₂ i₁ i₂ S W f) :
    C₂.IsCauchySurfaceOn (h.mor.imageOpens W le_rfl) (i₂ '' S) := by
  have himg : i₂ '' S = f '' (i₁ '' S) := by rw [← image_comp, h.comm]
  rw [himg]
  exact (h.mor.isCauchySurfaceOn_image_iff h.injOn le_rfl rfl
    ((image_subset_range _ _).trans h.range_subset)).1 h.cauchy

omit [T2Space M₂] in
/-- **Two candidates agree on `W ∩ W'`**, which is connected, by rigidity (`ETT.tex:1956–1960`). -/
theorem eqOn [ConnectedSpace M₀] [SecondCountableTopology M₁] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (hS : C₀.IsCauchySurface S) (hrig : IsInjRigid C₁ C₂) (h : PgcdCandidate C₁ C₂ i₁ i₂ S W f)
    (h' : PgcdCandidate C₁ C₂ i₁ i₂ S W' f') : EqOn f f' (W ⊓ W' : Opens M₁) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M₀)
  have hsub : range i₁ ⊆ ((W ⊓ W' : Opens M₁) : Set M₁) := fun x hx =>
    ⟨h.range_subset hx, h'.range_subset hx⟩
  have hconn : IsConnected ((W ⊓ W' : Opens M₁) : Set M₁) := ⟨⟨i₁ x₀, hsub ⟨x₀, rfl⟩⟩,
    Causality.isPreconnected_inf_of_subset h₁.globallyHyperbolic_target.1
      (Causality.curvesExtend_of_t1_secondCountable C₁)
      (h₁.isCauchySurface_image hS).inter_subsingleton h.cauchy h'.cauchy (image_subset_range _ _)
      hsub (isPreconnected_range h₁.isOpenEmbedding.continuous)⟩
  refine hrig (W ⊓ W') hconn f f' (h.injOn.mono inter_subset_left)
    (h'.injOn.mono inter_subset_right) (h.mor.mono inf_le_left) (h'.mor.mono inf_le_right)
    h₁.rangeOpens (fun x hx => hsub (h₁.coe_rangeOpens.le hx))
    ⟨i₁ x₀, h₁.coe_rangeOpens.ge ⟨x₀, rfl⟩⟩ fun y hy => ?_
  obtain ⟨x, rfl⟩ := h₁.coe_rangeOpens.le hy
  exact (congrFun h.comm x).trans (congrFun h'.comm x).symm

/-- **Two candidates take a common value at one point only**: `f x = f' x'` implies `x = x'`. On
`Y = f(W) ∩ f'(W')`, which is connected (`lem:C_ext_connexe` in `M₂`), the inverses of `f` and `f'`
agree on a set which is open, closed and not empty. The paper does not argue that the glued map is
injective (`ETT.tex:1953–1960`). -/
theorem eq_of_map_eq [ConnectedSpace M₀] [SecondCountableTopology M₁] [SecondCountableTopology M₂]
    (h₁ : IsCauchyEmbedding C₀ C₁ i₁) (h₂ : IsCauchyEmbedding C₀ C₂ i₂)
    (hS : C₀.IsCauchySurface S) (hrig : IsInjRigid C₁ C₂)
    (h : PgcdCandidate C₁ C₂ i₁ i₂ S W f) (h' : PgcdCandidate C₁ C₂ i₁ i₂ S W' f') {x x' : M₁}
    (hx : x ∈ W) (hx' : x' ∈ W') (hxx' : f x = f' x') : x = x' := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M₀)
  haveI : Nonempty M₁ := ⟨i₁ x₀⟩
  have hff' := h.eqOn h₁ hS hrig h'
  set g := invFunOn f W
  set g' := invFunOn f' W'
  have hg : LeftInvOn g f W := h.injOn.leftInvOn_invFunOn
  have hg' : LeftInvOn g' f' W' := h'.injOn.leftInvOn_invFunOn
  let Y : Opens M₂ := h.mor.imageOpens W le_rfl ⊓ h'.mor.imageOpens W' le_rfl
  have hcont : ∀ {W : Opens M₁} {f : M₁ → M₂} (hf : IsEMorphismOn C₁ C₂ W f) {g : M₂ → M₁},
      LeftInvOn g f W → ContinuousOn g (hf.imageOpens W le_rfl) := by
    intro W f hf g hg
    refine (continuousOn_open_iff (hf.imageOpens W le_rfl).isOpen).2 fun O hO => ?_
    have : ((hf.imageOpens W le_rfl : Opens M₂) : Set M₂) ∩ g ⁻¹' O =
        f '' ((W ⊓ ⟨O, hO⟩ : Opens M₁) : Set M₁) := by
      ext z
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hz⟩
        rw [mem_preimage, hg ha] at hz
        exact ⟨a, ⟨ha, hz⟩, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha.1, rfl⟩, by rw [mem_preimage, hg ha.1]; exact ha.2⟩
    rw [this]; exact hf.isOpen_image _ inf_le_left
  have hgY : ContinuousOn g Y := (hcont h.mor hg).mono inter_subset_left
  have hgY' : ContinuousOn g' Y := (hcont h'.mor hg').mono inter_subset_right
  have hRsub : range i₂ ⊆ (Y : Set M₂) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨i₁ a, h.range_subset ⟨a, rfl⟩, congrFun h.comm a⟩,
      ⟨i₁ a, h'.range_subset ⟨a, rfl⟩, congrFun h'.comm a⟩⟩
  have hYconn : IsPreconnected (Y : Set M₂) :=
    Causality.isPreconnected_inf_of_subset h₂.globallyHyperbolic_target.1
      (Causality.curvesExtend_of_t1_secondCountable C₂)
      (h₂.isCauchySurface_image hS).inter_subsingleton h.cauchy_image h'.cauchy_image
      (image_subset_range _ _) hRsub (isPreconnected_range h₂.isOpenEmbedding.continuous)
  -- where `g y ∈ W'`, the inverses agree
  have hagree : ∀ y ∈ Y, g y ∈ W' → g y = g' y := by
    rintro y ⟨⟨a, ha, hay⟩, ⟨a', ha', hay'⟩⟩ hy
    have hga : g y = a := by rw [← hay]; exact hg ha
    rw [hga] at hy ⊢
    have h3 : f' a = y := by rw [← hff' ⟨ha, hy⟩]; exact hay
    rw [← h3]; exact (hg' hy).symm
  have hmem' : ∀ y ∈ Y, g' y ∈ W' := by
    rintro y ⟨-, ⟨a', ha', rfl⟩⟩; rw [hg' ha']; exact ha'
  have hu : IsOpen ((Y : Set M₂) ∩ g ⁻¹' W') := hgY.isOpen_inter_preimage Y.isOpen W'.isOpen
  have hYsub : (Y : Set M₂) ⊆ (Y : Set M₂) ∩ g ⁻¹' W' := by
    refine hYconn.subset_of_closure_inter_subset hu ?_ ?_
    · refine ⟨i₂ x₀, hRsub ⟨x₀, rfl⟩, hRsub ⟨x₀, rfl⟩, ?_⟩
      have : g (i₂ x₀) = i₁ x₀ := by
        rw [← congrFun h.comm x₀]; exact hg (h.range_subset ⟨x₀, rfl⟩)
      rw [mem_preimage, this]; exact h'.range_subset ⟨x₀, rfl⟩
    · rintro y ⟨hy, hyY⟩
      refine ⟨hyY, ?_⟩
      have hc := hgY.continuousAt (Y.isOpen.mem_nhds hyY)
      have hc' := hgY'.continuousAt (Y.isOpen.mem_nhds hyY)
      have : g y = g' y := by
        haveI : (𝓝[(Y : Set M₂) ∩ g ⁻¹' W'] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy
        refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[(Y : Set M₂) ∩ g ⁻¹' W'] y)
          (hc.mono_left nhdsWithin_le_nhds) (hc'.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact hagree z hz.1 hz.2
      rw [mem_preimage, this]; exact hmem' y hyY
  have hy : f x ∈ Y := ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'.symm⟩⟩
  have := hagree _ hy (hYsub hy).2
  rw [hg hx, hxx', hg' hx'] at this
  exact this

end PgcdCandidate

/-- The union `M₁ ∧ M₂` of the candidates. -/
def pgcdUnion (C₁ : Causality M₁) (C₂ : Causality M₂) (i₁ : M₀ → M₁) (i₂ : M₀ → M₂) (S : Set M₀) :
    Opens M₁ :=
  ⨆ p : {p : Opens M₁ × (M₁ → M₂) // PgcdCandidate C₁ C₂ i₁ i₂ S p.1 p.2}, p.1.1

variable [SecondCountableTopology M₁] [SecondCountableTopology M₂]

/-- **The union of the candidates is a candidate**, and it is the greatest. -/
theorem exists_pgcdCandidate_union [ConnectedSpace M₀] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (h₂ : IsCauchyEmbedding C₀ C₂ i₂) (hg₁ : C₁.Glues) (hrig : IsInjRigid C₁ C₂)
    (hS : C₀.IsCauchySurface S) :
    ∃ F : M₁ → M₂, PgcdCandidate C₁ C₂ i₁ i₂ S (pgcdUnion C₁ C₂ i₁ i₂ S) F ∧
      ∀ W f, PgcdCandidate C₁ C₂ i₁ i₂ S W f →
        W ≤ pgcdUnion C₁ C₂ i₁ i₂ S ∧ EqOn F f W := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M₀)
  let ι := {p : Opens M₁ × (M₁ → M₂) // PgcdCandidate C₁ C₂ i₁ i₂ S p.1 p.2}
  have h0 := pgcdCandidate_range h₁ h₂ hg₁ hS
  have hle : ∀ W f, PgcdCandidate C₁ C₂ i₁ i₂ S W f → W ≤ pgcdUnion C₁ C₂ i₁ i₂ S := fun W f h =>
    le_iSup (fun p : ι => p.1.1) ⟨(W, f), h⟩
  have hex : ∀ x ∈ pgcdUnion C₁ C₂ i₁ i₂ S, ∃ p : ι, x ∈ p.1.1 := fun x hx => Opens.mem_iSup.1 hx
  let F : M₁ → M₂ := fun x =>
    if hx : ∃ p : ι, x ∈ p.1.1 then (Classical.choose hx).1.2 x else i₂ x₀
  have hF : ∀ W f, PgcdCandidate C₁ C₂ i₁ i₂ S W f → EqOn F f W := by
    intro W f h x hx
    have hx' : ∃ p : ι, x ∈ p.1.1 := ⟨⟨(W, f), h⟩, hx⟩
    simp only [F, dif_pos hx']
    exact (Classical.choose hx').2.eqOn h₁ hS hrig h ⟨Classical.choose_spec hx', hx⟩
  refine ⟨F, ⟨h0.range_subset.trans (hle _ _ h0), ?_, ?_, ?_, ?_⟩, fun W f h => ⟨hle W f h, hF W f h⟩⟩
  · exact Causality.isCauchySurfaceOn_iSup_of_secondCountable (B := ⊤)
      h₁.globallyHyperbolic_target.1 (fun _ => le_top) (fun p : ι => p.2.cauchy)
      (h₁.isCauchySurface_image hS)
  · refine IsEMorphismOn.of_locally hg₁ fun x hx => ?_
    obtain ⟨p, hp⟩ := hex x hx
    exact ⟨p.1.1, hle _ _ p.2, hp, p.2.mor.congr (hF _ _ p.2).symm⟩
  · funext x
    exact (hF _ _ h0 (h0.range_subset ⟨x, rfl⟩)).trans (congrFun h0.comm x)
  · intro a ha b hb hab
    obtain ⟨p, hp⟩ := hex a ha
    obtain ⟨p', hp'⟩ := hex b hb
    rw [hF _ _ p.2 hp, hF _ _ p'.2 hp'] at hab
    exact p.2.eq_of_map_eq h₁ h₂ hS hrig p'.2 hp hp' hab

omit [T2Space M₂] [SecondCountableTopology M₁] [SecondCountableTopology M₂] in
/-- **A common sub-extension is a candidate** (`ETT.tex:1963–1964`): the open set `b(X)`, with
`c ∘ b⁻¹`. -/
theorem CommonSubExtension.pgcdCandidate [Nonempty M₀] (X : CommonSubExtension C₀ C₁ C₂ i₁ i₂)
    (hg₁ : C₁.Glues) (hS : C₀.IsCauchySurface S) :
    haveI : Nonempty X.carrier := ⟨X.a (Classical.arbitrary M₀)⟩
    PgcdCandidate C₁ C₂ i₁ i₂ S X.hb.rangeOpens (X.c ∘ invFun X.b) := by
  haveI : Nonempty X.carrier := ⟨X.a (Classical.arbitrary M₀)⟩
  haveI : T2Space X.carrier := X.hb.t2Space
  have h := pgcdCandidate_range X.hb X.hc hg₁ (X.ha.isCauchySurface_image hS)
  refine ⟨?_, ?_, h.mor, ?_, h.injOn⟩
  · rintro _ ⟨x, rfl⟩
    exact h.range_subset ⟨X.a x, congrFun X.comm₁ x⟩
  · have := h.cauchy
    rwa [← image_comp, X.comm₁] at this
  · funext x
    have h1 := congrFun X.comm₁ x
    have h2 := congrFun X.comm₂ x
    simp only [comp_apply] at h1 h2 ⊢
    rw [← h1, leftInverse_invFun X.hb.injective]; exact h2

/-- **The greatest common sub-extension** (`ETT.tex:1963–1965`), for causalities that glue: a common
sub-extension `Z`, its causality gluing, into which each common sub-extension has a morphism, and
only one. -/
theorem exists_greatest_commonSubExtension [ConnectedSpace M₀] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (h₂ : IsCauchyEmbedding C₀ C₂ i₂) (hg₁ : C₁.Glues) (hrig : IsInjRigid C₁ C₂) :
    ∃ Z : CommonSubExtension C₀ C₁ C₂ i₁ i₂, Z.causality.Glues ∧
      ∀ X : CommonSubExtension C₀ C₁ C₂ i₁ i₂, ∃! f, X.IsMorphism Z f := by
  obtain ⟨S, hS, -⟩ := h₁.exists_cauchy
  obtain ⟨F, hF, hmax⟩ := exists_pgcdCandidate_union h₁ h₂ hg₁ hrig hS
  set U := pgcdUnion C₁ C₂ i₁ i₂ S with hUdef
  have hTU : i₁ '' S ⊆ U := (image_subset_range _ _).trans hF.range_subset
  have hGU : C₁.GloballyHyperbolicOn U := (Causality.causallyConvexIn_of_glues
    h₁.globallyHyperbolic_target (Precausality.absolutelyMinimal_iff.2 (hg₁ ⊤)) hTU hF.cauchy
    (h₁.isCauchySurface_image hS)).2
  -- the causality of `U`
  let CU : Causality U := (C₁.restrict U).toSubtype
  have hGCU : CU.GloballyHyperbolic := Causality.globallyHyperbolic_toSubtype hGU
  have hval : IsEMorphism CU C₁ Subtype.val := isEMorphism_val_restrict C₁ U
  have hmem : ∀ x, i₁ x ∈ U := fun x => hF.range_subset ⟨x, rfl⟩
  let a : M₀ → U := fun x => ⟨i₁ x, hmem x⟩
  have himg : (Subtype.val : U → M₁) '' (a '' S) = i₁ '' S := by rw [image_image]
  have hSU : CU.IsCauchySurface (a '' S) := by
    refine (hval.isCauchySurfaceOn_image_iff Subtype.val_injective.injOn le_rfl (U := U) ?_
      (subset_univ _)).2 (by rw [himg]; exact hF.cauchy)
    rw [Opens.coe_top, image_univ, Subtype.range_coe]
  have hFval : IsEMorphism CU C₂ (F ∘ Subtype.val) :=
    IsEMorphismOn.comp_mapsTo hF.mor hval fun x _ => x.2
  let Z : CommonSubExtension C₀ C₁ C₂ i₁ i₂ :=
    { carrier := U
      causality := CU
      a := a
      b := Subtype.val
      c := F ∘ Subtype.val
      ha := ⟨h₁.globallyHyperbolic_source, hGCU, h₁.isEMorphism.codRestrict hmem,
        fun x y hxy => h₁.injective (congrArg Subtype.val hxy), S, hS, hSU⟩
      hb := ⟨hGCU, h₁.globallyHyperbolic_target, hval, Subtype.val_injective, a '' S, hSU, by
        rw [himg]; exact h₁.isCauchySurface_image hS⟩
      hc := ⟨hGCU, h₂.globallyHyperbolic_target, hFval,
        fun x y hxy => Subtype.ext (hF.injOn x.2 y.2 hxy), a '' S, hSU, by
          rw [image_comp, himg, ← image_comp, hF.comm]; exact h₂.isCauchySurface_image hS⟩
      comm₁ := rfl
      comm₂ := hF.comm }
  refine ⟨Z, Causality.restrict_toSubtype_absolutelyMinimalOn_all hg₁ U, fun X => ?_⟩
  haveI : Nonempty X.carrier := ⟨X.a (Classical.arbitrary M₀)⟩
  obtain ⟨hle, heq⟩ := hmax _ _ (X.pgcdCandidate hg₁ hS)
  have hbU : ∀ x, X.b x ∈ X.hb.rangeOpens := fun x => X.hb.coe_rangeOpens.ge ⟨x, rfl⟩
  refine ⟨fun x => ⟨X.b x, hle (hbU x)⟩, ⟨X.hb.isEMorphism.codRestrict _, rfl, ?_⟩, ?_⟩
  · funext x
    show F (X.b x) = X.c x
    rw [heq (hbU x), comp_apply, leftInverse_invFun X.hb.injective]
  · rintro f ⟨-, hf, -⟩
    funext x
    exact Subtype.ext (congrFun hf x)

omit [T2Space M₁] [T2Space M₂] [SecondCountableTopology M₁] [SecondCountableTopology M₂] in
/-- A bijective morphism of common sub-extensions onto one whose causality glues has an inverse
morphism. -/
theorem CommonSubExtension.IsMorphism.exists_inverse {X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂}
    [Nonempty X.carrier] (hY : Y.causality.Glues) {f : X.carrier → Y.carrier}
    (hf : X.IsMorphism Y f) (hbij : Bijective f) :
    ∃ g, Y.IsMorphism X g ∧ Bijective g := by
  have hg : LeftInverse (invFun f) f := leftInverse_invFun hbij.1
  have hg' : RightInverse (invFun f) f := rightInverse_invFun hbij.2
  have hinv := IsEMorphismOn.inv_of_glues hf.1 hbij.1.injOn hY (g := invFun f) fun x _ => hg x
  have htop : IsEMorphismOn.imageOpens hf.1 ⊤ le_rfl = ⊤ := SetLike.coe_injective (by
    rw [IsEMorphismOn.coe_imageOpens, Opens.coe_top, image_univ_of_surjective hbij.2, Opens.coe_top])
  rw [htop] at hinv
  refine ⟨invFun f, ⟨hinv, funext fun y => ?_, funext fun y => ?_⟩, hg'.injective, hg.surjective⟩
  · rw [comp_apply, ← congrFun hf.2.1, comp_apply, hg' y]
  · rw [comp_apply, ← congrFun hf.2.2, comp_apply, hg' y]

omit [T2Space M₁] [T2Space M₂] [SecondCountableTopology M₁] [SecondCountableTopology M₂] in
/-- Morphisms of common sub-extensions compose. -/
theorem CommonSubExtension.IsMorphism.comp {X Y Z : CommonSubExtension C₀ C₁ C₂ i₁ i₂}
    {g : Y.carrier → Z.carrier} {f : X.carrier → Y.carrier} (hg : Y.IsMorphism Z g)
    (hf : X.IsMorphism Y f) : X.IsMorphism Z (g ∘ f) :=
  ⟨hg.1.comp hf.1, by rw [← Function.comp_assoc, hg.2.1, hf.2.1],
    by rw [← Function.comp_assoc, hg.2.2, hf.2.2]⟩

omit [T2Space M₁] [T2Space M₂] [SecondCountableTopology M₁] [SecondCountableTopology M₂] in
/-- A morphism of common sub-extensions is injective. -/
theorem CommonSubExtension.IsMorphism.injective {X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂}
    {f : X.carrier → Y.carrier} (hf : X.IsMorphism Y f) : Injective f := fun x y hxy =>
  X.hb.injective (by rw [← hf.2.1, comp_apply, comp_apply, hxy])

/-- **The abstract `prop:Cauchy_pgcd` for causalities that glue** (`ETT.tex:1945`): with the hypotheses
of `Causal.CauchyPgcdAbstract`, its rigidity asked of injective morphisms only, `M₁` and `M₂` second countable (`ETT.tex:255`) and `C₁` gluing
(DEC-167), a maximal common sub-extension exists, and any two are equivalent. The equivalence goes
both ways, so it does not matter that `Equivalent` is directional. -/
theorem cauchyPgcd_of_glues_of_isInjRigid [ConnectedSpace M₀] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (h₂ : IsCauchyEmbedding C₀ C₂ i₂) (hg₁ : C₁.Glues) (hrig : IsInjRigid C₁ C₂) :
    (∃ X : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal) ∧
      ∀ X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal → Y.IsMaximal →
        X.Equivalent Y ∧ Y.Equivalent X := by
  obtain ⟨Z, hZ, hmax⟩ := exists_greatest_commonSubExtension h₁ h₂ hg₁ hrig
  have hne : ∀ X : CommonSubExtension C₀ C₁ C₂ i₁ i₂, Nonempty X.carrier := fun X =>
    ⟨X.a (Classical.arbitrary M₀)⟩
  have key : ∀ X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal → Y.IsMaximal →
      X.Equivalent Y := by
    intro X Y hX hY
    obtain ⟨gX, hgX, -⟩ := hmax X
    obtain ⟨gY, hgY, -⟩ := hmax Y
    haveI := hne Y
    obtain ⟨k, hk, hkb⟩ := hgY.exists_inverse hZ (hY Z gY hgY)
    exact ⟨k ∘ gX, hk.comp hgX, hkb.comp (hX Z gX hgX)⟩
  refine ⟨⟨Z, fun Y f hf => ⟨hf.injective, ?_⟩⟩, fun X Y hX hY => ⟨key X Y hX hY, key Y X hY hX⟩⟩
  -- `Z → Y → Z` is the identity
  obtain ⟨g, hg, -⟩ := hmax Y
  have hid : g ∘ f = id := (hmax Z).unique (hg.comp hf) Z.isMorphism_id
  intro y
  exact ⟨g y, hg.injective (by rw [← comp_apply (f := g), hid]; rfl)⟩

/-- **The abstract `prop:Cauchy_pgcd` for causalities that glue, with the hypotheses of
`Causal.CauchyPgcdAbstract`**, `M₁` and `M₂` second countable (`ETT.tex:255`) and `C₁` gluing (DEC-167).
-/
theorem cauchyPgcd_of_glues [ConnectedSpace M₀] (h₁ : IsCauchyEmbedding C₀ C₁ i₁)
    (h₂ : IsCauchyEmbedding C₀ C₂ i₂) (hg₁ : C₁.Glues) (hrig : IsRigid C₁ C₂) :
    (∃ X : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal) ∧
      ∀ X Y : CommonSubExtension C₀ C₁ C₂ i₁ i₂, X.IsMaximal → Y.IsMaximal →
        X.Equivalent Y ∧ Y.Equivalent X :=
  cauchyPgcd_of_glues_of_isInjRigid h₁ h₂ hg₁ hrig.isInjRigid

end Pgcd

/-- **Rigidity cannot be dropped**: on the timelike line, which glues, the half-line has two maximal
common sub-extensions which are not equivalent (`Causal.CBG.causal_pgcd_not_unique`). So the timelike
line is not rigid, even for injective morphisms. -/
theorem timelikeLine_not_isInjRigid : ¬ IsInjRigid timelikeLine timelikeLine := by
  intro h
  obtain ⟨X, Y, hX, hY, hXY⟩ := CBG.causal_pgcd_not_unique
  exact hXY ((cauchyPgcd_of_glues_of_isInjRigid CBG.halfLineDev.isCauchyEmbedding
    CBG.halfLineDev.isCauchyEmbedding
    timelikeLine_absolutelyMinimalOn h).2 X Y hX hY).1

/-- **The hypotheses of `cauchyPgcd_of_glues` hold together** (kb/0011), on the point space, along the
identities. The instance is degenerate (module SCOPE). -/
theorem pointSpace_cauchyPgcd_of_glues :
    (∃ X : CommonSubExtension pointSpace pointSpace pointSpace id id, X.IsMaximal) ∧
      ∀ X Y : CommonSubExtension pointSpace pointSpace pointSpace id id, X.IsMaximal → Y.IsMaximal →
        X.Equivalent Y ∧ Y.Equivalent X :=
  cauchyPgcd_of_glues pointSpace_isCauchyEmbedding_id pointSpace_isCauchyEmbedding_id
    (Precausality.absolutelyMinimalOn_of_subsingleton _) isRigid_of_subsingleton

end Causal
