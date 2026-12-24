import GX.BBS.ExtensionSeq
import GX.BBS.CauchyConvex
import Causal.CBG.Ppcm

/-!
# BBS § 6.5, toward `bbsprop:extension2`: two extensions glued along any common sub-extension form a particle structure whose Causality of record is a two-piece spacetime, causal, and, once the gluing is Hausdorff, an extension above both; two maximal extensions with a Hausdorff gluing are isometric

Target `T-bbs-s6-extension-glue` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N35 § 3, N28 § 1; DEC-213, DEC-214, DEC-279). No ledger label of its
own: nothing is marked. `bbsprop:extension2` (`colI_v1.tex` l.2686–2765) is marked in
`GX.Lorentz.CauchyGloballyHyperbolic`: the Hausdorffness of the gluing by maximality (l.2708–2750)
is `GX.Lorentz.NoCorresponding`, over an interface, and is a hypothesis here (`T2Space (Causal.Gluing j₁ j₂)`), exactly as the roadmap states the step.
Source `papers/bbs/legacy/labeled/colI_v1.tex`. Imports the strict `GX.BBS.ExtensionSeq`,
`GX.BBS.CauchyConvex` and lean-causal's `Causal.CBG.Ppcm` (for `Causal.Causality.TwoPiece`,
DEC-33: this file lives under `GX/Lorentz`).

> Define $\widehat{M}$ as the union of $(\widehat{M}_1, S_1)$ and $(\widehat{M}_2, S_2)$,
> identified along their respective embedded copies of $(M', S')$, through
> $\varphi:=\varphi_2 \circ \varphi_1^{-1}$, equipped with the quotient topology.
> (l.2707–2708)
>
> Observe that $S_1$ and $S_2$ projects in $\widehat{M}$ onto the same space-like surface
> $\widehat{S}$. Let $l$ be any inextendible curve in $\widehat{M}$. [...] It follows that $l$
> intersects $\widehat{S}$. Finally, if some causal curve links two points in $\widehat{S}$, then
> it must be contained in $W_1$ since globally hyperbolic open subsets are causally convex. It
> would contradict the acausality of $S_1$ inside $\widehat{M}_1$. (l.2752–2759)
>
> The conclusion is that $\widehat{M}$ is globally hyperbolic, and that $\widehat{S}$ is a Cauchy
> surface in $\widehat{M}$. In other words, the projection of $\widehat{M}_i$ into
> $\widehat{M}$ is a Cauchy embedding. Since $\widehat{M}_i$ is a maximal extension, these
> projections are onto. Hence $\widehat{M}_1$ and $\widehat{M}_2$ are isometric. (l.2760–2765)

## Main declarations

Setting: a class `P` of targets inside DEC-279's `causalExtensionTargets` (hypothesis `hP`;
`P = causalExtensionTargets` with `hP = fun _ _ _ _ h => h`), three extensions
`e₁ e₂ e' : ExtensionFor P A C S` with morphisms `hj₁ : Mor e' e₁ j₁`, `hj₂ : Mor e' e₂ j₂`
(any common sub-extension, not only a maximal one).

* § 1, tools of general use: `GX.SingularChartStructure.transGen_curveJoin_of_between` (a chain of
  curves whose intermediate points all lie in `U` is a chain inside `U`);
  `…IsIsometricEmbedding.transGen_curveJoin_range_iff`, `…le_range_iff`, `…lt_range_iff` (an
  isometric embedding carries the chains, `≤` and `≪` of the source onto those of its image);
  `…IsCauchyEmbeddingFor.le_iff` (a Cauchy embedding into a Hausdorff, second countable, causal
  target reflects `≤_⊤`, by causal convexity of its image); `…lt_of_lt_top_of_twoPiece` (in a
  two-piece spacetime of record, `≪` between two points of a piece is the piece's);
  `…IsParticleStructure.pairGlue` (the pair form of `IsParticleStructure.familyGlue`, every κ);
  `GX.secondCountableTopology_gluing`.
* § 2 (i): the glued structure `…ExtensionFor.pairGlueStructure` (KStructureGlue's `glue`), a
  particle structure (`pairGlue_isParticleStructure`), second countable
  (`pairGlue_secondCountable`); its Causality of record `pairGlueCausality` (forced, DEC-279,
  N28 § 1); `ι₁`, `ι₂` isometric embeddings with no non-emptiness hypothesis
  (`pairGlue_isIsometricEmbedding_ι₁`, `…_ι₂`).
* § 3 (ii): **`…ExtensionFor.pairGlue_twoPiece`**: `TwoPiece D̂ (range ι₁) (range ι₂)`
  (`pairGluePiece₁`, `pairGluePiece₂`); **`pairGlueCausality_isCausal`** (no Hausdorff
  hypothesis).
* § 4 (iii), under `T2Space (Causal.Gluing j₁ j₂)`: **`pairGlue_isCauchySurfaceFor`** (`Ŝ =
  ι₁(e₁.i(S)) = ι₂(e₂.i(S))`, `pairGlue_image_eq`, a Cauchy surface of record, every clause);
  the gluing as an extension `pairGlueExt` (any class containing it), in DEC-279's class
  (`pairGlue_causalExtensionTargets`), with `Mor e₁ ê ι₁` and `Mor e₂ ê ι₂` (`mor_pairGlueExt₁`,
  `mor_pairGlueExt₂`).
* § 5 (iv): **`…ExtensionFor.antisymmRel_of_isMax_of_pairGlue`** (two maximal elements with a
  Hausdorff gluing along a common sub-extension are equivalent; any class `P ⊆
  causalExtensionTargets` containing the gluing) and
  **`…exists_isIso_of_isMax_of_pairGlue_causal`** (DEC-279's class: an isometric homeomorphism
  `φ : e₁.N ≃ₜ e₂.N` with `φ ∘ e₁.i = e₂.i`); the `IsMaximalFor` form
  `exists_isIso_of_isMaximalFor_of_pairGlue_causal`.
* § 6 instances: `GX.adsStaticPairGlueSelf` (the static base glued to itself along the identity:
  Hausdorff, two-piece, causal, an extension above it, and (iv)'s conclusion);
  `GX.adsStaticPairGlueStep` (the static domain glued to itself along the static base, a common
  sub-extension that is not all of `e₁`: two-piece and causal).

## Hypothesis checklist

| roadmap / l.2707–2765 | here |
|---|---|
| `e₁ e₂ e'` in `causalExtensionTargets`, `Mor e' e₁ j₁`, `Mor e' e₂ j₂` | ⚠ weakened: any class `P ⊆ causalExtensionTargets`; any common sub-extension |
| (i) particle structure, second countable | ✓ no further hypothesis |
| (ii) `TwoPiece D̂ (range ι₁) (range ι₂)` | ✓ no Hausdorff hypothesis; causality of `D̂` likewise |
| (iii) `T2Space` of the gluing ⇒ Cauchy surface of record, `ê` extension, `Mor e_k ê ι_k` | ✓ `T2Space` the only added hypothesis (the roadmap's) |
| (iv) `e₁`, `e₂` maximal, a Hausdorff gluing ⇒ isomorphic | ✓ (`IsMax`, and `IsMaximalFor` for DEC-279's class) |

## SCOPE (disclosed)

* `bbsprop:extension2` is not marked here: the Hausdorffness of the gluing along the maximal common
  sub-extension (l.2708–2750) is a hypothesis here (T-bbs-s6-glue-hausdorff), and the maximal
  common sub-extension itself is T-bbs-s6-common-sub.
* Finding on the proof (not the statement), l.2758–2759: the paper confines a causal curve
  linking two points of `Ŝ` to `W₁` « since globally hyperbolic open subsets are causally
  convex ». The Lean route uses the convexity of the overlap `ι₁(j₁(M'))` in each piece instead
  (`IsCauchyEmbeddingFor.causallyConvexIn_range` for `j₁`, `j₂`), then the exit/re-entry
  argument of lean-causal's `TwoPiece.mem_of_le_top`: the convexity of `W₁` in `\widehat{M}` is
  a consequence, not an input, and needs no global hyperbolicity of `\widehat{M}`.
* The paper does not argue second countability of `\widehat{M}`; it is immediate here
  (two second countable open pieces, `secondCountableTopology_gluing`).
* `adsStaticPairGlueStep` is not shown to be non-Hausdorff (it is, by `nonT2_gluing_self` at a
  frontier point of the static base in the static domain, not computed here); it serves as the
  instance of (i)–(ii), which ask no separation.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
(`Causal.CBG.Ppcm`, `Causal.PushoutCausal`, `Causal.Pushout`) at the pin `51cbb004`.
-/

noncomputable section

open Set Function Relation Topology

universe u

namespace GX

/-! ## 1. Tools -/

/-- **A gluing of two second countable spaces along open embeddings is second countable** (an
open quotient of the second countable `X ⊕ Y`). -/
theorem secondCountableTopology_gluing {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {j₁ : W → X} {j₂ : W → Y} (hj₁ : IsOpenEmbedding j₁)
    (hj₂ : IsOpenEmbedding j₂) [SecondCountableTopology X] [SecondCountableTopology Y] :
    SecondCountableTopology (Causal.Gluing j₁ j₂) :=
  isQuotientMap_quot_mk.secondCountableTopology (Causal.Gluing.isOpenMap_mk hj₁ hj₂)

namespace SingularChartStructure

section Chains

/-- **A chain of curves whose intermediate points all lie in `U` is a chain inside `U`**: every
point of a curve of the chain is reached from `x` and reaches `y` (sub-arcs, `hΓ0`, `hΓ1`). -/
theorem transGen_curveJoin_of_between {N : Type*} {Γ : (ℝ → N) → Prop} {U : Set N} {x y : N}
    (hΓ0 : ∀ γ, Γ γ → ∀ s ∈ Icc (0 : ℝ) 1, ReflTransGen (CurveJoin Γ univ) (γ 0) (γ s))
    (hΓ1 : ∀ γ, Γ γ → ∀ s ∈ Icc (0 : ℝ) 1, ReflTransGen (CurveJoin Γ univ) (γ s) (γ 1))
    (hU : ∀ w, ReflTransGen (CurveJoin Γ univ) x w → ReflTransGen (CurveJoin Γ univ) w y → w ∈ U)
    (h : TransGen (CurveJoin Γ univ) x y) : TransGen (CurveJoin Γ U) x y := by
  suffices key : ∀ b, TransGen (CurveJoin Γ univ) x b → ReflTransGen (CurveJoin Γ univ) b y →
      TransGen (CurveJoin Γ U) x b from key y h ReflTransGen.refl
  intro b hxb
  induction hxb with
  | single hab =>
    intro hby
    obtain ⟨γ, hγ, -, h0, h1⟩ := hab
    refine TransGen.single ⟨γ, hγ, fun s hs => hU _ ?_ ?_, h0, h1⟩
    · rw [← h0]; exact hΓ0 γ hγ s hs
    · have := hΓ1 γ hγ s hs
      rw [h1] at this
      exact this.trans hby
  | tail hxc hcb ih =>
    intro hby
    have ih' := ih (ReflTransGen.head hcb hby)
    obtain ⟨γ, hγ, -, h0, h1⟩ := hcb
    refine TransGen.tail ih' ⟨γ, hγ, fun s hs => hU _ ?_ ?_, h0, h1⟩
    · have := hΓ0 γ hγ s hs
      rw [h0] at this
      exact hxc.to_reflTransGen.trans this
    · have := hΓ1 γ hγ s hs
      rw [h1] at this
      exact this.trans hby

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A : SingularKStructure κ M} {B : SingularKStructure κ N} {k : M → N}

/-- **An isometric embedding carries the chains of the source onto those of its image**, both
ways. -/
theorem IsIsometricEmbedding.transGen_curveJoin_range_iff (h : A.IsIsometricEmbedding B k)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) (x y : M) :
    TransGen (CurveJoin (B.IsCurve R) (range k)) (k x) (k y) ↔
      TransGen (CurveJoin (A.IsCurve R) univ) x y := by
  obtain ⟨ψ, hs, rfl, hψ⟩ := h
  have hV : (univ : Set M) ⊆ ψ.source := by rw [hs]
  have himg : ψ '' univ = range ψ := image_univ
  constructor
  · intro h
    rw [← himg] at h
    have := hψ.transGen_curveJoin_symm hR hV h
    rwa [ψ.left_inv (hV trivial), ψ.left_inv (hV trivial)] at this
  · intro h
    exact hψ.transGen_curveJoin hR hV (U := range ψ) (fun z _ => mem_range_self z) h

/-- **An isometric embedding carries `≤_⊤` of the source onto `≤` of its image** (Causalities of
record on both sides). -/
theorem IsIsometricEmbedding.le_range_iff (h : A.IsIsometricEmbedding B k)
    {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) (x y : M) :
    D.le h.rangeOpens (k x) (k y) ↔ C.le ⊤ x y := by
  rw [le_iff_of_toPrecausality hD, le_iff_of_toPrecausality hC, TopologicalSpace.Opens.coe_top]
  exact h.transGen_curveJoin_range_iff (isKInvariant_kle κ) x y

/-- **The same for `≪`.** -/
theorem IsIsometricEmbedding.lt_range_iff (h : A.IsIsometricEmbedding B k)
    {C : Causal.Causality M} {D : Causal.Causality N} (hC : C.toPrecausality = A.precausality)
    (hD : D.toPrecausality = B.precausality) (x y : M) :
    D.lt h.rangeOpens (k x) (k y) ↔ C.lt ⊤ x y := by
  rw [lt_iff_of_toPrecausality hD, lt_iff_of_toPrecausality hC, TopologicalSpace.Opens.coe_top]
  exact h.transGen_curveJoin_range_iff (isKInvariant_klt κ) x y

/-- **A Cauchy embedding reflects `≤_⊤`** into a Hausdorff, second countable target with a causal
Causality: its image is causally convex (`causallyConvexIn_range`), so a relation between two
points of the image is one of the image (`Causal.Causality.le_of_causallyConvexIn`), hence of the
source. -/
theorem IsCauchyEmbeddingFor.le_iff [T2Space N] [SecondCountableTopology N]
    {C : Causal.Causality M} {D : Causal.Causality N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D k S) (hD : D.IsCausal) (x y : M) :
    D.le ⊤ (k x) (k y) ↔ C.le ⊤ x y := by
  constructor
  · intro hxy
    have h1 := Causal.Causality.le_of_causallyConvexIn (causallyArcConnected h.2.2.1)
      (h.causallyConvexIn_range hD) (N := h.1.rangeOpens) (fun _ hz => hz) (mem_range_self x)
      (mem_range_self y) hxy
    exact (h.1.le_range_iff h.2.1.1 h.2.2.1 x y).1 h1
  · intro hxy
    exact D.le_mono le_top ((h.1.le_range_iff h.2.1.1 h.2.2.1 x y).2 hxy)

/-- **In a two-piece spacetime of record, `≪` between two points of a piece is the piece's**
(every point of a chronal chain from `x` to `y` lies between them for `≤_⊤`, hence in the piece,
`TwoPiece.mem_of_le_top`). -/
theorem lt_of_lt_top_of_twoPiece {D : Causal.Causality N} (hD : D.toPrecausality = B.precausality)
    {U V : TopologicalSpace.Opens N} (h : D.TwoPiece U V) {x y : N} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : D.lt ⊤ x y) : D.lt U x y := by
  rw [lt_iff_of_toPrecausality hD, TopologicalSpace.Opens.coe_top] at hxy
  rw [lt_iff_of_toPrecausality hD]
  have hle : ∀ a b, ReflTransGen (CurveJoin (B.IsCurve (KLt κ)) univ) a b → D.le ⊤ a b := by
    intro a b hab
    rcases reflTransGen_iff_eq_or_transGen.1 hab with h | hab
    · rw [h]; exact D.le_refl (show a ∈ (⊤ : TopologicalSpace.Opens N) from trivial)
    · exact D.le_of_lt ((lt_iff_of_toPrecausality hD ⊤ a b).2
        (by rw [TopologicalSpace.Opens.coe_top]; exact hab))
  exact transGen_curveJoin_of_between
    (fun γ hγ s hs => hγ.reflTransGen_zero (U := univ) (fun _ _ => trivial) hs)
    (fun γ hγ s hs => hγ.reflTransGen_one (U := univ) (fun _ _ => trivial) hs)
    (fun w hxw hwy => h.mem_of_le_top hx hy (hle _ _ hxw) (hle _ _ hwy)) hxy

/-- **A singular point carried by an embedding of structures keeps its local model**: the
particle condition at `x` gives it at `k x`. -/
theorem isParticlePoint_of_isIsoEmbedding (h : A.IsIsoEmbedding B k) {x : M}
    (hx : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      B.IsSingLinePointVia (k x) Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0 := by
  obtain ⟨ψ, hs, rfl, hI⟩ := h
  obtain ⟨L, tL, C, Δ, ⟨φ, hxφ, hO, hφ⟩, hp⟩ := hx
  have hxs : x ∈ ψ.source := by rw [hs]; trivial
  refine ⟨L, tL, C, Δ, ⟨ψ.symm.trans φ, ?_, ?_, hI.symm.trans hφ⟩, hp⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source hxs, by show ψ.symm (ψ x) ∈ φ.source; rw [ψ.left_inv hxs]; exact hxφ⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ψ.left_inv hxs]; exact hO

/-- **The pair gluing of two particle structures is a particle structure** (every κ; the pair
form of `IsParticleStructure.familyGlue`). -/
theorem IsParticleStructure.pairGlue {W M₁ M₂ : Type*} [TopologicalSpace W] [TopologicalSpace M₁]
    [TopologicalSpace M₂] {B : SingularKStructure κ W} {A₁ : SingularKStructure κ M₁}
    {A₂ : SingularKStructure κ M₂} {j₁ : W → M₁} {j₂ : W → M₂} (h₁ : B.IsIsoEmbedding A₁ j₁)
    (h₂ : B.IsIsoEmbedding A₂ j₂) (hP₁ : A₁.IsParticleStructure)
    (hP₂ : A₂.IsParticleStructure) : (glue h₁ h₂).IsParticleStructure := by
  intro z hz
  rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have hx : x ∈ A₁.sing := (ι₁_mem_glueSing_iff h₁ h₂ x).1 hz
    haveI : Nonempty M₁ := ⟨x⟩
    exact isParticlePoint_of_isIsoEmbedding (isIsoEmbedding_glue_ι₁ h₁ h₂) (hP₁ x hx)
  · have hy : y ∈ A₂.sing := (ι₂_mem_glueSing_iff h₁ h₂ y).1 hz
    haveI : Nonempty M₂ := ⟨y⟩
    exact isParticlePoint_of_isIsoEmbedding (isIsoEmbedding_glue_ι₂ h₁ h₂) (hP₂ y hy)

end Chains

/-! ## 2. (i) The gluing of two extensions along a common sub-extension -/

namespace ExtensionFor

variable {M : Type u} [TopologicalSpace M]
  {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N → Causal.Causality N → Prop}
  {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
  {e₁ e₂ e' : ExtensionFor P A C S} {j₁ : e'.N → e₁.N} {j₂ : e'.N → e₂.N}
  (hj₁ : Mor e' e₁ j₁) (hj₂ : Mor e' e₂ j₂)

/-- **The glued structure** on `Causal.Gluing j₁ j₂` (KStructureGlue's `glue`, l.2707–2708). -/
def pairGlueStructure : SingularKStructure (-1) (Causal.Gluing j₁ j₂) :=
  glue hj₁.1.1 hj₂.1.1

/-- The piece `ι₁(N₁)`. -/
def pairGluePiece₁ : TopologicalSpace.Opens (Causal.Gluing j₁ j₂) :=
  ⟨range (Causal.Gluing.ι₁ j₁ j₂), (Causal.Gluing.isOpenEmbedding_ι₁ hj₁.1.1.isOpenEmbedding
    hj₂.1.1.isOpenEmbedding).isOpen_range⟩

/-- The piece `ι₂(N₂)`. -/
def pairGluePiece₂ : TopologicalSpace.Opens (Causal.Gluing j₁ j₂) :=
  ⟨range (Causal.Gluing.ι₂ j₁ j₂), (Causal.Gluing.isOpenEmbedding_ι₂ hj₁.1.1.isOpenEmbedding
    hj₂.1.1.isOpenEmbedding).isOpen_range⟩

/-- An empty `M` empties every extension and the gluing. -/
theorem isEmpty_gluing_of_isEmpty [IsEmpty M] : IsEmpty (Causal.Gluing j₁ j₂) := by
  have hE : ∀ e : ExtensionFor P A C S, IsEmpty e.N := fun e => by
    obtain ⟨ψ, -, -, -⟩ := e.isCauchy.1
    exact ⟨fun y => isEmptyElim (ψ.symm y)⟩
  haveI := hE e₁
  haveI := hE e₂
  exact ⟨fun z => by
    rcases Causal.Gluing.exists_ι z with ⟨x, -⟩ | ⟨y, -⟩
    · exact isEmptyElim x
    · exact isEmptyElim y⟩

/-- **`ι₁` is an isometric embedding** (no non-emptiness hypothesis). -/
theorem pairGlue_isIsometricEmbedding_ι₁ :
    e₁.B.IsIsometricEmbedding (pairGlueStructure hj₁ hj₂) (Causal.Gluing.ι₁ j₁ j₂) := by
  by_cases hM : Nonempty M
  · haveI : Nonempty e₁.N := ⟨e₁.i hM.some⟩
    exact isIsoEmbedding_glue_ι₁ hj₁.1.1 hj₂.1.1
  · haveI : IsEmpty M := not_nonempty_iff.1 hM
    haveI := isEmpty_gluing_of_isEmpty (j₁ := j₁) (j₂ := j₂)
    haveI : IsEmpty e₁.N := ⟨fun x => isEmptyElim (Causal.Gluing.ι₁ j₁ j₂ x)⟩
    exact ⟨(Homeomorph.empty : e₁.N ≃ₜ Causal.Gluing j₁ j₂).toOpenPartialHomeomorph,
      by simp, funext fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

/-- **`ι₂` is an isometric embedding** (no non-emptiness hypothesis). -/
theorem pairGlue_isIsometricEmbedding_ι₂ :
    e₂.B.IsIsometricEmbedding (pairGlueStructure hj₁ hj₂) (Causal.Gluing.ι₂ j₁ j₂) := by
  by_cases hM : Nonempty M
  · haveI : Nonempty e₂.N := ⟨e₂.i hM.some⟩
    exact isIsoEmbedding_glue_ι₂ hj₁.1.1 hj₂.1.1
  · haveI : IsEmpty M := not_nonempty_iff.1 hM
    haveI := isEmpty_gluing_of_isEmpty (j₁ := j₁) (j₂ := j₂)
    haveI : IsEmpty e₂.N := ⟨fun x => isEmptyElim (Causal.Gluing.ι₂ j₁ j₂ x)⟩
    exact ⟨(Homeomorph.empty : e₂.N ≃ₜ Causal.Gluing j₁ j₂).toOpenPartialHomeomorph,
      by simp, funext fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x⟩

variable (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
  (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)

include hP in
/-- **(i) The gluing is a particle structure.** -/
theorem pairGlue_isParticleStructure : (pairGlueStructure hj₁ hj₂).IsParticleStructure :=
  IsParticleStructure.pairGlue _ _ (hP _ _ _ e₁.mem).1.2.2 (hP _ _ _ e₂.mem).1.2.2

include hj₁ hj₂ hP in
/-- **(i) The gluing is second countable.** -/
theorem pairGlue_secondCountable : SecondCountableTopology (Causal.Gluing j₁ j₂) := by
  haveI := (hP _ _ _ e₁.mem).1.2.1
  haveI := (hP _ _ _ e₂.mem).1.2.1
  exact secondCountableTopology_gluing hj₁.1.1.isOpenEmbedding hj₂.1.1.isOpenEmbedding

/-- **The Causality of record of the gluing** (forced: DEC-279, N28 § 1). -/
def pairGlueCausality : Causal.Causality (Causal.Gluing j₁ j₂) :=
  (pairGlueStructure hj₁ hj₂).adsParticleCausality (pairGlue_isParticleStructure hj₁ hj₂ hP)

/-! ## 3. (ii) The two-piece structure, and causality -/

theorem pairGlue_le_piece₁_iff (x y : e₁.N) :
    (pairGlueCausality hj₁ hj₂ hP).le (pairGluePiece₁ hj₁ hj₂) (Causal.Gluing.ι₁ j₁ j₂ x)
      (Causal.Gluing.ι₁ j₁ j₂ y) ↔ e₁.D.le ⊤ x y :=
  (pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂).le_range_iff e₁.isCauchy.2.2.1 rfl x y

theorem pairGlue_le_piece₂_iff (x y : e₂.N) :
    (pairGlueCausality hj₁ hj₂ hP).le (pairGluePiece₂ hj₁ hj₂) (Causal.Gluing.ι₂ j₁ j₂ x)
      (Causal.Gluing.ι₂ j₁ j₂ y) ↔ e₂.D.le ⊤ x y :=
  (pairGlue_isIsometricEmbedding_ι₂ hj₁ hj₂).le_range_iff e₂.isCauchy.2.2.1 rfl x y

theorem pairGlue_lt_piece₁_iff (x y : e₁.N) :
    (pairGlueCausality hj₁ hj₂ hP).lt (pairGluePiece₁ hj₁ hj₂) (Causal.Gluing.ι₁ j₁ j₂ x)
      (Causal.Gluing.ι₁ j₁ j₂ y) ↔ e₁.D.lt ⊤ x y :=
  (pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂).lt_range_iff e₁.isCauchy.2.2.1 rfl x y

/-- The overlap, read in the first piece: `ι₁ x ∈ ι₂(N₂)` iff `x ∈ j₁(N')`. -/
theorem ι₁_mem_pairGluePiece₂_iff (x : e₁.N) :
    Causal.Gluing.ι₁ j₁ j₂ x ∈ pairGluePiece₂ hj₁ hj₂ ↔ x ∈ range j₁ := by
  have i₁ := hj₁.1.1.injective
  have i₂ := hj₂.1.1.injective
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, h1, -⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hy.symm
    exact ⟨w, h1⟩
  · rintro ⟨w, rfl⟩
    exact ⟨j₂ w, (Causal.Gluing.ι₁_j₁ w).symm⟩

/-- The overlap, read in the second piece. -/
theorem ι₂_mem_pairGluePiece₁_iff (y : e₂.N) :
    Causal.Gluing.ι₂ j₁ j₂ y ∈ pairGluePiece₁ hj₁ hj₂ ↔ y ∈ range j₂ := by
  have i₁ := hj₁.1.1.injective
  have i₂ := hj₂.1.1.injective
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, -, h2⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂).1 hx
    exact ⟨w, h2⟩
  · rintro ⟨w, rfl⟩
    exact ⟨j₁ w, Causal.Gluing.ι₁_j₁ w⟩

include hj₁ hP in
/-- The relation of `e₁` between two points of `j₁(N')` is that of `e'`. -/
theorem le_iff_of_mor₁ (w w' : e'.N) : e₁.D.le ⊤ (j₁ w) (j₁ w') ↔ e'.D.le ⊤ w w' := by
  obtain ⟨⟨hT2, hSC, -⟩, hcaus⟩ := hP _ _ _ e₁.mem
  exact hj₁.1.le_iff hcaus w w'

include hj₂ hP in
theorem le_iff_of_mor₂ (w w' : e'.N) : e₂.D.le ⊤ (j₂ w) (j₂ w') ↔ e'.D.le ⊤ w w' := by
  obtain ⟨⟨hT2, hSC, -⟩, hcaus⟩ := hP _ _ _ e₂.mem
  exact hj₂.1.le_iff hcaus w w'

/-- **(ii) The Causality of record of the gluing is a two-piece spacetime**: absolutely minimal on
`⊤` (`adsTimelikeCausality_absolutelyMinimalOn`), the overlap `ι₁(j₁(N')) = ι₂(j₂(N'))` causally
convex in each piece (`causallyConvexIn_range` for `j₁`, `j₂`, carried by `ι₁`, `ι₂`), and the two
piece relations equal on it (both are `e'`'s). -/
theorem pairGlue_twoPiece :
    (pairGlueCausality hj₁ hj₂ hP).TwoPiece (pairGluePiece₁ hj₁ hj₂) (pairGluePiece₂ hj₁ hj₂) := by
  set D := pairGlueCausality hj₁ hj₂ hP
  refine ⟨fun z => ?_, adsTimelikeCausality_absolutelyMinimalOn _
    (pairGlue_isParticleStructure hj₁ hj₂ hP).hasTimelikeLines ⊤, ?_, ?_, ?_⟩
  · rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩
  · intro x y z hx hz hxy hyz
    obtain ⟨a, rfl⟩ : x ∈ range (Causal.Gluing.ι₁ j₁ j₂) := D.le_mem_left hxy
    obtain ⟨b, rfl⟩ : y ∈ range (Causal.Gluing.ι₁ j₁ j₂) := D.le_mem_right hxy
    obtain ⟨c, rfl⟩ : z ∈ range (Causal.Gluing.ι₁ j₁ j₂) := D.le_mem_right hyz
    obtain ⟨⟨hT2, hSC, -⟩, hcaus⟩ := hP _ _ _ e₁.mem
    rw [ι₁_mem_pairGluePiece₂_iff] at hx hz ⊢
    exact (hj₁.1.causallyConvexIn_range hcaus).2 a hx c hz (Causal.Causality.mem_diamond.2
      ⟨(pairGlue_le_piece₁_iff hj₁ hj₂ hP a b).1 hxy, (pairGlue_le_piece₁_iff hj₁ hj₂ hP b c).1 hyz⟩)
  · intro x y z hx hz hxy hyz
    obtain ⟨a, rfl⟩ : x ∈ range (Causal.Gluing.ι₂ j₁ j₂) := D.le_mem_left hxy
    obtain ⟨b, rfl⟩ : y ∈ range (Causal.Gluing.ι₂ j₁ j₂) := D.le_mem_right hxy
    obtain ⟨c, rfl⟩ : z ∈ range (Causal.Gluing.ι₂ j₁ j₂) := D.le_mem_right hyz
    obtain ⟨⟨hT2, hSC, -⟩, hcaus⟩ := hP _ _ _ e₂.mem
    rw [ι₂_mem_pairGluePiece₁_iff] at hx hz ⊢
    exact (hj₂.1.causallyConvexIn_range hcaus).2 a hx c hz (Causal.Causality.mem_diamond.2
      ⟨(pairGlue_le_piece₂_iff hj₁ hj₂ hP a b).1 hxy, (pairGlue_le_piece₂_iff hj₁ hj₂ hP b c).1 hyz⟩)
  · intro x y hx₁ hx₂ hy₁ hy₂
    obtain ⟨a, rfl⟩ := hx₁
    obtain ⟨b, rfl⟩ := hy₁
    obtain ⟨w, rfl⟩ := (ι₁_mem_pairGluePiece₂_iff hj₁ hj₂ a).1 hx₂
    obtain ⟨w', rfl⟩ := (ι₁_mem_pairGluePiece₂_iff hj₁ hj₂ b).1 hy₂
    rw [pairGlue_le_piece₁_iff, le_iff_of_mor₁ hj₁ hP, Causal.Gluing.ι₁_j₁,
      Causal.Gluing.ι₁_j₁, pairGlue_le_piece₂_iff, le_iff_of_mor₂ hj₂ hP]

/-- **The gluing is causal** (no Hausdorff hypothesis): each piece relation is antisymmetric,
being that of a causal extension, and `TwoPiece.isCausal`. -/
theorem pairGlueCausality_isCausal : (pairGlueCausality hj₁ hj₂ hP).IsCausal := by
  set D := pairGlueCausality hj₁ hj₂ hP
  refine (pairGlue_twoPiece hj₁ hj₂ hP).isCausal (fun x y hxy hyx => ?_) (fun x y hxy hyx => ?_)
  · obtain ⟨a, rfl⟩ : x ∈ range (Causal.Gluing.ι₁ j₁ j₂) := D.le_mem_left hxy
    obtain ⟨b, rfl⟩ : y ∈ range (Causal.Gluing.ι₁ j₁ j₂) := D.le_mem_right hxy
    rw [(hP _ _ _ e₁.mem).2 ((pairGlue_le_piece₁_iff hj₁ hj₂ hP a b).1 hxy)
      ((pairGlue_le_piece₁_iff hj₁ hj₂ hP b a).1 hyx)]
  · obtain ⟨a, rfl⟩ : x ∈ range (Causal.Gluing.ι₂ j₁ j₂) := D.le_mem_left hxy
    obtain ⟨b, rfl⟩ : y ∈ range (Causal.Gluing.ι₂ j₁ j₂) := D.le_mem_right hxy
    rw [(hP _ _ _ e₂.mem).2 ((pairGlue_le_piece₂_iff hj₁ hj₂ hP a b).1 hxy)
      ((pairGlue_le_piece₂_iff hj₁ hj₂ hP b a).1 hyx)]

/-! ## 4. (iii) The Cauchy surface of the gluing, and the gluing as an extension -/

include hj₁ hj₂ in
/-- **`S₁` and `S₂` project onto the same surface** (l.2752–2753): `ι₁(e₁.i(S)) = ι₂(e₂.i(S))`. -/
theorem pairGlue_image_eq :
    Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S) = Causal.Gluing.ι₂ j₁ j₂ '' (e₂.i '' S) := by
  rw [← hj₁.2, ← hj₂.2]
  simp only [image_image, Function.comp_apply, Causal.Gluing.ι₁_j₁]

include hj₁ hj₂ in
/-- `Ŝ` is closed in the gluing (its traces on both pieces are the closed `e_k.i(S)`). -/
theorem pairGlue_isClosed_image :
    IsClosed (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  have i₁ := hj₁.1.1.injective
  have i₂ := hj₂.1.1.injective
  rw [← isOpen_compl_iff, Causal.Gluing.isOpen_iff, preimage_compl, preimage_compl,
    isOpen_compl_iff, isOpen_compl_iff]
  constructor
  · rw [Causal.Gluing.preimage_ι₁_image_ι₁ i₁ i₂]; exact e₁.isCauchy.2.2.2.1.1
  · rw [pairGlue_image_eq hj₁ hj₂, Causal.Gluing.preimage_ι₂_image_ι₂ i₁ i₂]
    exact e₂.isCauchy.2.2.2.1.1

/-- `Ŝ` is acausal for the gluing's Causality. -/
theorem pairGlueCausality_isAcausal :
    (pairGlueCausality hj₁ hj₂ hP).IsAcausal (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have h := (pairGlue_twoPiece hj₁ hj₂ hP).le_of_le_top ⟨a, rfl⟩ ⟨b, rfl⟩ hab
  rw [e₁.isCauchy.2.2.2.2.2.1 a ha b hb ((pairGlue_le_piece₁_iff hj₁ hj₂ hP a b).1 h)]

/-- `Ŝ` is achronal for the gluing's Causality. -/
theorem pairGlueCausality_isAchronal :
    (pairGlueCausality hj₁ hj₂ hP).IsAchronal (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  have h := lt_of_lt_top_of_twoPiece (B := pairGlueStructure hj₁ hj₂) rfl
    (pairGlue_twoPiece hj₁ hj₂ hP) ⟨a, rfl⟩ ⟨b, rfl⟩ hab
  exact e₁.isCauchy.2.2.2.2.2.2.1 a ha b hb ((pairGlue_lt_piece₁_iff hj₁ hj₂ hP a b).1 h)

include hP in
/-- `Ŝ` is acausal for FutPast's causal curves of the gluing (a curve with ends on `Ŝ` relates
them, so its ends agree, and by causality it is constant). -/
theorem pairGlueStructure_isAcausal :
    (pairGlueStructure hj₁ hj₂).IsAcausal (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  intro γ hγ _ h0 h1 hnt
  set D := pairGlueCausality hj₁ hj₂ hP
  have hD : D.toPrecausality = (pairGlueStructure hj₁ hj₂).precausality := rfl
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (univ : Set (Causal.Gluing j₁ j₂)) := fun _ _ => trivial
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h01 : γ 0 = γ 1 := pairGlueCausality_isAcausal hj₁ hj₂ hP _ h0 _ h1
    (le_of_reflTransGen hD (hγ.reflTransGen_one hu i0))
  obtain ⟨s, hs, hne⟩ := hnt
  refine hne (pairGlueCausality_isCausal hj₁ hj₂ hP ?_ ?_)
  · rw [h01]; exact le_of_reflTransGen hD (hγ.reflTransGen_one hu hs)
  · exact le_of_reflTransGen hD (hγ.reflTransGen_zero hu hs)

/-- `Ŝ` is a space-like surface of the gluing (through `ι₁`, closed by
`pairGlue_isClosed_image`). -/
theorem pairGlueStructure_isSpacelikeSurface :
    (pairGlueStructure hj₁ hj₂).IsSpacelikeSurface (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  obtain ⟨ψ, hs, hcoe, hI⟩ := pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂
  have himg : ψ '' (e₁.i '' S) = Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S) := by rw [hcoe]
  have := hI.isSpacelikeSurface_image (T := e₁.i '' S) (by rw [hs]; exact subset_univ _)
    e₁.isCauchy.2.2.2.1 (by rw [himg]; exact pairGlue_isClosed_image hj₁ hj₂)
  rwa [himg] at this

/-- **(iii) `Ŝ` is a Cauchy surface of record of the Hausdorff gluing** (l.2760–2761), every
clause; the Cauchy clause is lean-causal's `TwoPiece.isCauchySurface`. -/
theorem pairGlue_isCauchySurfaceFor [T2Space (Causal.Gluing j₁ j₂)] :
    (pairGlueStructure hj₁ hj₂).IsCauchySurfaceFor (pairGlueCausality hj₁ hj₂ hP)
      (Causal.Gluing.ι₁ j₁ j₂ '' (e₁.i '' S)) := by
  set D := pairGlueCausality hj₁ hj₂ hP
  have hι₁ := pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂
  have hι₂ := pairGlue_isIsometricEmbedding_ι₂ hj₁ hj₂
  have hE₁ : Causal.IsEMorphism e₁.D D (Causal.Gluing.ι₁ j₁ j₂) :=
    hι₁.isEMorphism e₁.isCauchy.2.2.1 rfl
  have hE₂ : Causal.IsEMorphism e₂.D D (Causal.Gluing.ι₂ j₁ j₂) :=
    hι₂.isEMorphism e₂.isCauchy.2.2.1 rfl
  have hSA := (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff hE₁ hι₁.injective.injOn le_rfl
    (U := pairGluePiece₁ hj₁ hj₂) (by show range _ = _ '' univ; rw [image_univ])
    (S := e₁.i '' S) (subset_univ _)).1 e₁.isCauchy.2.2.2.2.2.2.2
  have hSB := (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff hE₂ hι₂.injective.injOn le_rfl
    (U := pairGluePiece₂ hj₁ hj₂) (by show range _ = _ '' univ; rw [image_univ])
    (S := e₂.i '' S) (subset_univ _)).1 e₂.isCauchy.2.2.2.2.2.2.2
  rw [← pairGlue_image_eq hj₁ hj₂] at hSB
  refine ⟨rfl, pairGlueStructure_isSpacelikeSurface hj₁ hj₂, pairGlueStructure_isAcausal hj₁ hj₂ hP,
    pairGlueCausality_isAcausal hj₁ hj₂ hP, pairGlueCausality_isAchronal hj₁ hj₂ hP, ?_⟩
  refine (pairGlue_twoPiece hj₁ hj₂ hP).isCauchySurface (pairGlueCausality_isCausal hj₁ hj₂ hP)
    (fun _ ⟨x, _, hx⟩ => ⟨x, hx⟩) hSA hSB ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [e₁.isCauchy.2.2.2.2.2.1 a ha b hb ((pairGlue_le_piece₁_iff hj₁ hj₂ hP a b).1 hab)]

/-- **(iii) The Hausdorff gluing as an extension of `(M, S)`** in any class `P` containing it:
`i = ι₁ ∘ e₁.i`. -/
def pairGlueExt [T2Space (Causal.Gluing j₁ j₂)]
    (hmem : P (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂) (pairGlueCausality hj₁ hj₂ hP)) :
    ExtensionFor P A C S where
  N := Causal.Gluing j₁ j₂
  B := pairGlueStructure hj₁ hj₂
  D := pairGlueCausality hj₁ hj₂ hP
  i := Causal.Gluing.ι₁ j₁ j₂ ∘ e₁.i
  mem := hmem
  isCauchy := ⟨(pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂).comp e₁.isCauchy.1, e₁.isCauchy.2.1,
    by rw [image_comp]; exact pairGlue_isCauchySurfaceFor hj₁ hj₂ hP⟩

/-- **(iii) The Hausdorff gluing is in DEC-279's class.** -/
theorem pairGlue_causalExtensionTargets [T2Space (Causal.Gluing j₁ j₂)] :
    causalExtensionTargets (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂)
      (pairGlueCausality hj₁ hj₂ hP) := by
  haveI := pairGlue_secondCountable hj₁ hj₂ hP
  exact ⟨⟨inferInstance, inferInstance, pairGlue_isParticleStructure hj₁ hj₂ hP⟩,
    pairGlueCausality_isCausal hj₁ hj₂ hP⟩

/-- **(iii) `ι₁` is a morphism** `e₁ → ê`. -/
theorem mor_pairGlueExt₁ [T2Space (Causal.Gluing j₁ j₂)]
    (hmem : P (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂) (pairGlueCausality hj₁ hj₂ hP)) :
    Mor e₁ (pairGlueExt hj₁ hj₂ hP hmem) (Causal.Gluing.ι₁ j₁ j₂) :=
  ⟨⟨pairGlue_isIsometricEmbedding_ι₁ hj₁ hj₂, e₁.isCauchy.2.2,
    pairGlue_isCauchySurfaceFor hj₁ hj₂ hP⟩, rfl⟩

/-- **(iii) `ι₂` is a morphism** `e₂ → ê` (`ι₂ ∘ e₂.i = ι₁ ∘ e₁.i`, `glue_ι₁_comp_j₁`). -/
theorem mor_pairGlueExt₂ [T2Space (Causal.Gluing j₁ j₂)]
    (hmem : P (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂) (pairGlueCausality hj₁ hj₂ hP)) :
    Mor e₂ (pairGlueExt hj₁ hj₂ hP hmem) (Causal.Gluing.ι₂ j₁ j₂) := by
  refine ⟨⟨pairGlue_isIsometricEmbedding_ι₂ hj₁ hj₂, e₂.isCauchy.2.2, ?_⟩, ?_⟩
  · have := pairGlue_isCauchySurfaceFor hj₁ hj₂ hP
    rw [pairGlue_image_eq hj₁ hj₂] at this
    exact this
  · funext x
    show Causal.Gluing.ι₂ j₁ j₂ (e₂.i x) = Causal.Gluing.ι₁ j₁ j₂ (e₁.i x)
    rw [← hj₁.2, ← hj₂.2]
    exact (Causal.Gluing.ι₁_j₁ (e'.i x)).symm

/-! ## 5. (iv) `bbsprop:extension2` modulo the Hausdorff property -/

/-- **(iv) Two maximal extensions with a Hausdorff gluing along a common sub-extension are
equivalent** (l.2763–2765: « these projections are onto »): `e₁ ≤ ê`, `e₂ ≤ ê` through `ι₁`, `ι₂`,
and maximality turns both around. Any class `P ⊆ causalExtensionTargets` containing the gluing. -/
theorem antisymmRel_of_isMax_of_pairGlue (h₁ : IsMax e₁) (h₂ : IsMax e₂)
    [T2Space (Causal.Gluing j₁ j₂)]
    (hmem : P (Causal.Gluing j₁ j₂) (pairGlueStructure hj₁ hj₂) (pairGlueCausality hj₁ hj₂ hP)) :
    AntisymmRel (· ≤ ·) e₁ e₂ := by
  have l₁ : e₁ ≤ pairGlueExt hj₁ hj₂ hP hmem := ⟨_, mor_pairGlueExt₁ hj₁ hj₂ hP hmem⟩
  have l₂ : e₂ ≤ pairGlueExt hj₁ hj₂ hP hmem := ⟨_, mor_pairGlueExt₂ hj₁ hj₂ hP hmem⟩
  exact ⟨l₁.trans (h₂ l₂), l₂.trans (h₁ l₁)⟩

end ExtensionFor

section Causal

variable {M : Type u} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {C : Causal.Causality M} {S : Set M}

/-- **(iv) for DEC-279's class: two maximal extensions with a Hausdorff gluing along some common
sub-extension are isometric over `M`**: an isometric homeomorphism `φ : N₁ ≃ₜ N₂` with
`φ ∘ e₁.i = e₂.i` (`antisymmRel_iff`). -/
theorem ExtensionFor.exists_isIso_of_isMax_of_pairGlue_causal
    {e₁ e₂ e' : ExtensionFor causalExtensionTargets A C S} {j₁ : e'.N → e₁.N} {j₂ : e'.N → e₂.N}
    (hj₁ : ExtensionFor.Mor e' e₁ j₁) (hj₂ : ExtensionFor.Mor e' e₂ j₂) (h₁ : IsMax e₁)
    (h₂ : IsMax e₂) [T2Space (Causal.Gluing j₁ j₂)] :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  (ExtensionFor.antisymmRel_iff causalExtensionTargets_sub).1
    (ExtensionFor.antisymmRel_of_isMax_of_pairGlue hj₁ hj₂ (fun _ _ _ _ h => h) h₁ h₂
      (ExtensionFor.pairGlue_causalExtensionTargets hj₁ hj₂ fun _ _ _ _ h => h))

/-- **The same with maximality as `IsMaximalFor`** (`isMax_iff_isMaximalFor`). -/
theorem ExtensionFor.exists_isIso_of_isMaximalFor_of_pairGlue_causal
    {e₁ e₂ e' : ExtensionFor causalExtensionTargets A C S} {j₁ : e'.N → e₁.N} {j₂ : e'.N → e₂.N}
    (hj₁ : ExtensionFor.Mor e' e₁ j₁) (hj₂ : ExtensionFor.Mor e' e₂ j₂)
    (h₁ : IsMaximalFor causalExtensionTargets e₁.B e₁.D (e₁.i '' S))
    (h₂ : IsMaximalFor causalExtensionTargets e₂.B e₂.D (e₂.i '' S))
    [T2Space (Causal.Gluing j₁ j₂)] :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  ExtensionFor.exists_isIso_of_isMax_of_pairGlue_causal hj₁ hj₂
    ((ExtensionFor.isMax_iff_isMaximalFor causalExtensionTargets_sub e₁).2 h₁)
    ((ExtensionFor.isMax_iff_isMaximalFor causalExtensionTargets_sub e₂).2 h₂)

end Causal

end SingularChartStructure

/-! ## 6. Instances -/

section Instance

open SingularChartStructure SingularChartStructure.ExtensionFor

/-- The static base, as an extension of itself in DEC-279's class. -/
abbrev adsStaticCausalBase : ExtensionFor causalExtensionTargets adsStaticBaseStructure
    adsStaticBaseCausality adsStaticBaseSlice :=
  adsStaticCausalStepSeq 0

/-- The identity is a morphism of the static base. -/
theorem adsStaticCausalBase_mor_id : Mor adsStaticCausalBase adsStaticCausalBase _root_.id :=
  ⟨adsStaticCausalBase.isCauchy.id_image, rfl⟩

/-- **The static base glued to itself along the identity is Hausdorff.** -/
theorem adsStaticPairGlueSelf_t2Space :
    T2Space (Causal.Gluing (_root_.id : adsStaticCausalBase.N → adsStaticCausalBase.N)
      (_root_.id : adsStaticCausalBase.N → adsStaticCausalBase.N)) := by
  haveI : T2Space adsStaticCausalBase.N := adsStaticCausalBase.mem.1.1
  rw [t2Space_gluing_iff IsOpenEmbedding.id IsOpenEmbedding.id]
  refine ⟨inferInstance, inferInstance, fun x y ⟨hx, _⟩ => ?_⟩
  rw [range_id, frontier_univ] at hx
  exact hx

/-- **Instance of the hypotheses of (i)–(iii), and of (iv)'s conclusion**: `e₁ = e₂ = e'` the
static base, glued along the identity. The gluing is Hausdorff, a two-piece spacetime, causal, an
extension above the base through `ι₁` and `ι₂`, and (iv)'s conclusion holds. The static base is
not maximal (`adsStaticCausalStepSeq_lt`), so this is not an instance of (iv)'s hypotheses; a
maximal extension (`exists_le_maximal_causalTargets`) glued to itself along `id` is one. -/
theorem adsStaticPairGlueSelf :
    haveI := adsStaticPairGlueSelf_t2Space
    (pairGlueCausality adsStaticCausalBase_mor_id adsStaticCausalBase_mor_id
        (fun _ _ _ _ h => h)).TwoPiece
        (pairGluePiece₁ adsStaticCausalBase_mor_id adsStaticCausalBase_mor_id)
        (pairGluePiece₂ adsStaticCausalBase_mor_id adsStaticCausalBase_mor_id) ∧
      (pairGlueCausality adsStaticCausalBase_mor_id adsStaticCausalBase_mor_id
        (fun _ _ _ _ h => h)).IsCausal ∧
      Mor adsStaticCausalBase
        (pairGlueExt adsStaticCausalBase_mor_id adsStaticCausalBase_mor_id (fun _ _ _ _ h => h)
          (pairGlue_causalExtensionTargets _ _ fun _ _ _ _ h => h))
        (Causal.Gluing.ι₁ _ _) ∧
      ∃ φ : adsStaticCausalBase.N ≃ₜ adsStaticCausalBase.N,
        adsStaticCausalBase.B.IsIso adsStaticCausalBase.B φ.toOpenPartialHomeomorph ∧
          φ ∘ adsStaticCausalBase.i = adsStaticCausalBase.i := by
  haveI := adsStaticPairGlueSelf_t2Space
  have hP : ∀ (N : Type) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), causalExtensionTargets N B D → causalExtensionTargets N B D :=
    fun _ _ _ _ h => h
  refine ⟨pairGlue_twoPiece _ _ hP, pairGlueCausality_isCausal _ _ hP,
    mor_pairGlueExt₁ _ _ hP _, ?_⟩
  exact (ExtensionFor.antisymmRel_iff causalExtensionTargets_sub).1
    ⟨le_rfl, le_rfl⟩

/-- The inclusion of the static base into the static domain, a morphism of extensions. -/
def adsStaticStepMor : adsStaticCausalBase.N → (adsStaticCausalStepSeq 1).N :=
  Classical.choose adsStaticCausalStepSeq_lt.le

theorem adsStaticStepMor_spec : Mor adsStaticCausalBase (adsStaticCausalStepSeq 1) adsStaticStepMor :=
  Classical.choose_spec adsStaticCausalStepSeq_lt.le

/-- **Instance of (i)–(ii) with a common sub-extension that is not all of `e₁`**: the static
domain glued to itself along the static base (`e₁ = e₂ = adsStaticCausalStepSeq 1`, `e'` the
base, strictly below it, `adsStaticCausalStepSeq_lt`). The gluing is a particle structure, second
countable, a two-piece spacetime and causal. -/
theorem adsStaticPairGlueStep :
    adsStaticCausalBase < adsStaticCausalStepSeq 1 ∧
      (pairGlueStructure adsStaticStepMor_spec adsStaticStepMor_spec).IsParticleStructure ∧
      SecondCountableTopology (Causal.Gluing adsStaticStepMor adsStaticStepMor) ∧
      (pairGlueCausality adsStaticStepMor_spec adsStaticStepMor_spec
        (fun _ _ _ _ h => h)).TwoPiece
        (pairGluePiece₁ adsStaticStepMor_spec adsStaticStepMor_spec)
        (pairGluePiece₂ adsStaticStepMor_spec adsStaticStepMor_spec) ∧
      (pairGlueCausality adsStaticStepMor_spec adsStaticStepMor_spec
        (fun _ _ _ _ h => h)).IsCausal := by
  have hP : ∀ (N : Type) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), causalExtensionTargets N B D → causalExtensionTargets N B D :=
    fun _ _ _ _ h => h
  exact ⟨adsStaticCausalStepSeq_lt, pairGlue_isParticleStructure _ _ hP,
    pairGlue_secondCountable adsStaticStepMor_spec adsStaticStepMor_spec hP, pairGlue_twoPiece _ _ hP, pairGlueCausality_isCausal _ _ hP⟩

end Instance

end GX
