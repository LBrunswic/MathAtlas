import GX.BTZ.EGeZeroAbsMax
import GX.BTZ.EGeZeroGluing
import GX.BTZ.EGeZeroSpears
import Causal.Remarks.SingularTwoLines

/-!
# btz § 2.1, l.635: a spear neighbourhood at each point of a BTZ line, in every Cauchy-maximal `𝔼_{≥0}`-manifold

Target `T-btz-egezero-tube` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77 § 5, route (A)). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**,
standard axioms, no added hypothesis, no hypothesis stands for a theorem.

* **`btzlem:tube`** — l.635–638: `btzlem_tube`, massive particles and BTZ lines, `M` connected or not, « globally hyperbolic » being « causal, with compact
  diamonds » (DEC-358, SCOPE), « spear neighborhood » as DEC-116 (c), DEC-361.

> Let $M$ be a globally hyperbolic $\mass{\geq0}$-manifold. If $M$ is Cauchy-maximal then, for any BTZ line $\Delta$ and any $p\in \Delta$, there exists
> a spear neighborhood around $\Delta$ of vertex $p$. (l.636–637)

## Main declarations

* `exists_spear_chart`: the stronger form, used at l.1078: an open embedding `f : W → M`, an a.e. `𝕄`-morphism, `W` an open neighbourhood in `𝔼₀` of the
  whole spear, its rim and its head included, with `f` of the vertex equal to `p`. `btzlem_tube` follows by `GX.EGeZeroSpears.isSpearNbhd_of_chart`.
  `btzlem_tube_of_types`: the same for « Cauchy-maximal among the `𝔼_A`-manifolds ».
* `dom C S U`: the domain of dependence `D(S ∩ U)`. `closure_dom_subset`: the closure of `D(S ∩ V)` is in `D(S ∩ U)` if `V̄ ⊆ U`.
* `mem_range_of_mem_dom`, the localisation of Cauchy-maximality: if `M` is Cauchy-maximal, `φ : D(S ∩ U) → N` a Cauchy embedding, `V` open and `V̄ ⊆ U`, the
  domain of dependence of `φ(S ∩ V)` in `N` is in the image of `φ`. `surjective_of_gluing`: the gluing it rests on.
* `globallyHyperbolic_of_isPart`, `isCauchySurface_of_isPart`: two pieces glued, where the Cauchy surface of the second is only a part of that of the first.
* `past_img_spear`: a causal curve that enters a spear enters it by the head. `exists_spear_subset_dom`: a small spear stays in
  the domain of dependence `D(T ∩ O)` that contains its vertex; so small spears with vertices in disjoint domains are disjoint.
* `exists_instance`: all the hypotheses at once, in a connected `M` with a massive line and a BTZ line.

**The proof** is not the printed one, which glues a spear of `𝔼₀` to `M ∖ J⁺(Π)` (l.643–667). Take a Cauchy surface `S` through `p`, and `U` a neighbourhood of
`p` whose points have type `0`. The singular line of each singular point of `D(S ∩ U)` meets `S` in `U`, so `D(S ∩ U)` is an `𝔼₀`-manifold
(`isEManifold_dom`). Its maximal Cauchy extension `N` has a spear at `p`, by the lemma for `𝔼₀`-manifolds, `GX.E0Spear.lem_tube_e0`, whose proof is the printed one,
with the disc `Π` closed and the piece of `𝔼₀` open (`exists_extension_chart`). A smaller spear is in the domain of dependence `N'` of `S ∩ V` in `N`, `V` a smaller neighbourhood of `p`. Glue `N'` to `M` along
`D(S ∩ V)`. The gluing is Hausdorff at once: a limit in `M` of points of `D(S ∩ V)` is in `D(S ∩ U)`, where `φ` is continuous. It is globally
hyperbolic, with the Cauchy surface `S`. As `M` is Cauchy-maximal, it is `M`: so `N'`, and the spear, are in `M`.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold (l.261, l.273) | ✓ `GX.EGeZeroBridge.IsSpacetime C`, `C` its causality; not asked connected; ⚠ reading: « embeds » is « as an open subset » (DEC-350) |
| globally hyperbolic (l.224) | ⚠ reading: causal, with compact diamonds (DEC-358) |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal C {α \| 0 ≤ α}`: each Cauchy embedding in an `𝔼_{≥0}`-manifold is onto |
| a BTZ line `Δ`, `p ∈ Δ` | ✓ `GX.EGeZeroSpears.IsBTZLine Δ` |
| a spear neighbourhood around `Δ` of vertex `p` (l.611–620) | ✓ `GX.EGeZeroSpears.IsSpearNbhd C Δ p R U`, its head and shaft corrected (DEC-116 (c), DEC-361); the number `v` of the vertex can be prescribed (`GX.EGeZeroSpears.isSpearNbhd_iff_vertex`) |

## SCOPE (disclosed)

* L.224 defines « globally hyperbolic » by a Cauchy surface. For the hypothesis in that sense one needs that an `𝔼_{≥0}`-manifold with a Cauchy surface has
  compact diamonds: it is proved, with no `sorry`, in the scaffold of lean-causal (`Causal.SingularBTZMaximalPaper.gh_iff`), on files that wait on OQ-202.
* The carrier of `M` is in `Type`, as in `IsCauchyMaximal`; by hand, a second countable Hausdorff space has a copy there.
* The radius `R` is not controlled; any smaller one is good too, `f` being the same.
* That Cauchy-maximality is needed is l.630: `GX.EGeZeroSpears.pastHalf_no_spearNbhd`.
* The massive line of the instance has angle `4π`; that the instance is not Cauchy-compact is by hand only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

universe u v w

/-- `Isom₀(𝕄)` -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄` -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroTube

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality
open Causal (Gluing)

/-! ## 1. Two pieces, one of them a domain of dependence -/

section TwoPieces

open Causal Causal.Causality

variable {P X Y : Type u} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y] {D : Causal.Causality P} {A B : Opens P}
  {C : Causal.Causality X} {C' : Causal.Causality Y} {e : X → P} {f : Y → P} {S : Set X} {T : Set Y}

variable (D A B e f S T) in
/-- The Cauchy surface `T` of the piece `B` is the part in `B` of the Cauchy surface `S` of the piece `A`, and a point of `S` that is related in `A` to a
point of the overlap is in the overlap. -/
structure IsPart : Prop where
  exists_right : ∀ x ∈ S, e x ∈ B → ∃ y ∈ T, f y = e x
  exists_left : ∀ y ∈ T, ∃ x ∈ S, e x = f y
  mem_of_le : ∀ u ∈ A, u ∈ B → ∀ x ∈ S, D.le A (e x) u ∨ D.le A u (e x) → e x ∈ B

/-- A diamond from the first piece to the second one is compact. -/
theorem isCompact_diamond_of_isPart [T2Space X] [T2Space Y] (h : D.TwoPiece A B) (he : PieceChart D A C e) (hf : PieceChart D B C' f)
    (hS : CauchySide C S) (hT : CauchySide C' T) (hp : IsPart D A B e f S T) {a : X} {b : Y} (haB : e a ∉ B) (hbA : f b ∉ A) :
    IsCompact (D.diamond ⊤ (e a) (f b)) := by
  have hK : IsCompact (T ∩ C'.Jminus ⊤ {b}) :=
    (hT.isCompact_future b).of_isClosed_subset
      (hT.isClosed.inter (isClosed_Jminus_of_isCompact hT.isClosed_le isCompact_singleton))
      (fun y hy => ⟨⟨y, hy.1, C'.le_refl trivial⟩, hy.2⟩)
  set F : Set X := e ⁻¹' (f '' (T ∩ C'.Jminus ⊤ {b})) ∩ C.Jplus ⊤ {a} with hFdef
  set G : Set Y := f ⁻¹' (e '' F) with hGdef
  have hFc : IsCompact F := by
    refine IsCompact.inter_right (he.isOpenEmbedding.isInducing.isCompact_preimage'
      (hK.image hf.isOpenEmbedding.continuous) ?_) (isClosed_Jplus_of_isCompact hS.isClosed_le isCompact_singleton)
    rintro _ ⟨τ, ⟨hτT, -⟩, rfl⟩
    obtain ⟨σ, -, e'⟩ := hp.exists_left τ hτT
    exact ⟨σ, e'⟩
  have hGc : IsCompact G := by
    refine hf.isOpenEmbedding.isInducing.isCompact_preimage' (hFc.image he.isOpenEmbedding.continuous) ?_
    rintro _ ⟨σ, ⟨⟨τ, -, e'⟩, -⟩, rfl⟩
    exact ⟨τ, e'⟩
  have hK₁ : IsCompact (C.Jminus ⊤ S ∩ C.Jplus ⊤ {a} ∩ C.Jminus ⊤ F) :=
    (hS.isCompact_past a).inter_right (isClosed_Jminus_of_isCompact hS.isClosed_le hFc)
  have hK₂ : IsCompact (C'.Jplus ⊤ T ∩ C'.Jminus ⊤ {b} ∩ C'.Jplus ⊤ G) :=
    (hT.isCompact_future b).inter_right (isClosed_Jplus_of_isCompact hT.isClosed_le hGc)
  suffices heq : D.diamond ⊤ (e a) (f b) = e '' (C.Jminus ⊤ S ∩ C.Jplus ⊤ {a} ∩ C.Jminus ⊤ F) ∪
      f '' (C'.Jplus ⊤ T ∩ C'.Jminus ⊤ {b} ∩ C'.Jplus ⊤ G) by
    rw [heq]
    exact (hK₁.image he.isOpenEmbedding.continuous).union (hK₂.image hf.isOpenEmbedding.continuous)
  -- the two ways to be in the right-hand side
  have E1 : ∀ c σ τ, σ ∈ S → τ ∈ T → f τ = e σ → C.le ⊤ a c → C.le ⊤ c σ → C'.le ⊤ τ b →
      c ∈ C.Jminus ⊤ S ∩ C.Jplus ⊤ {a} ∩ C.Jminus ⊤ F := fun c σ τ hσ hτ hστ h1 h2 h3 =>
    ⟨⟨⟨σ, hσ, h2⟩, a, rfl, h1⟩, σ, ⟨⟨τ, ⟨hτ, b, rfl, h3⟩, hστ⟩, a, rfl, C.le_trans h1 h2⟩, h2⟩
  have E2 : ∀ d σ τ, τ ∈ T → f τ = e σ → C.le ⊤ a σ → C'.le ⊤ τ d → C'.le ⊤ d b →
      d ∈ C'.Jplus ⊤ T ∩ C'.Jminus ⊤ {b} ∩ C'.Jplus ⊤ G := fun d σ τ hτ hστ h1 h2 h3 =>
    ⟨⟨⟨τ, hτ, h2⟩, b, rfl, h3⟩, τ, ⟨σ, ⟨⟨τ, ⟨hτ, b, rfl, C'.le_trans h2 h3⟩, hστ⟩, a, rfl, h1⟩, hστ.symm⟩, h2⟩
  ext z
  constructor
  swap
  · rintro (⟨c, ⟨⟨-, a', ha', hac⟩, σ, ⟨⟨τ, ⟨-, b', hb', hτb⟩, hστ⟩, -⟩, hcσ⟩, rfl⟩ |
      ⟨d, ⟨⟨-, b', hb', hdb⟩, τ, ⟨σ, ⟨-, a', ha', haσ⟩, hστ⟩, hτd⟩, rfl⟩)
    · obtain rfl : a' = a := ha'
      obtain rfl : b' = b := hb'
      refine mem_diamond.2 ⟨D.le_mono le_top ((he.le_iff _ _).2 hac), D.le_trans (D.le_mono le_top ((he.le_iff _ _).2 hcσ)) ?_⟩
      rw [← hστ]
      exact D.le_mono le_top ((hf.le_iff _ _).2 hτb)
    · obtain rfl : a' = a := ha'
      obtain rfl : b' = b := hb'
      refine mem_diamond.2 ⟨D.le_trans (D.le_mono le_top ((he.le_iff _ _).2 haσ)) ?_, D.le_mono le_top ((hf.le_iff _ _).2 hdb)⟩
      rw [hστ]
      exact D.le_mono le_top ((hf.le_iff _ _).2 hτd)
  intro hz
  obtain ⟨haz, hzb⟩ := mem_diamond.1 hz
  obtain ⟨u₀, hu₀A, hu₀B, hau₀, hu₀b⟩ := h.exists_mid (he.mem a) (hf.mem b) (D.le_trans haz hzb)
  have hfA : ∀ τ ∈ T, f τ ∈ A := fun τ hτ => by
    obtain ⟨σ, -, e'⟩ := hp.exists_left τ hτ
    rw [← e']; exact he.mem σ
  have ha : a ∈ C.Jminus ⊤ S := by
    rcases hS.cover a with ⟨σ, hσ, hσa⟩ | ha
    · have h1 := (he.le_iff σ a).2 hσa
      exact absurd (h.convex_left _ _ _ (hp.mem_of_le u₀ hu₀A hu₀B σ hσ (Or.inl (D.le_trans h1 hau₀))) hu₀B h1 hau₀) haB
    · exact ha
  have hb : b ∈ C'.Jplus ⊤ T := by
    rcases hT.cover b with hb | ⟨τ, hτ, hbτ⟩
    · exact hb
    · exact absurd (h.convex_right _ _ _ hu₀A (hfA τ hτ) hu₀b ((hf.le_iff b τ).2 hbτ)) hbA
  by_cases hzA : z ∈ A
  · obtain ⟨c, rfl⟩ := he.exists_eq hzA
    have hac : C.le ⊤ a c := (he.le_iff a c).1 (h.le_of_le_top (he.mem a) (he.mem c) haz)
    obtain ⟨u, huA, huB, hcu, hub⟩ := h.exists_mid (he.mem c) (hf.mem b) hzb
    obtain ⟨u₁, rfl⟩ := he.exists_eq huA
    obtain ⟨u₂, hu₂⟩ := hf.exists_eq huB
    have hcu' : C.le ⊤ c u₁ := (he.le_iff c u₁).1 hcu
    have hub' : C'.le ⊤ u₂ b := (hf.le_iff u₂ b).1 (hu₂ ▸ hub)
    rcases hS.cover c with ⟨σ₀, hσ₀, hσ₀c⟩ | hcS
    · have h1 := (he.le_iff σ₀ c).2 hσ₀c
      have hzB := h.convex_left _ _ _ (hp.mem_of_le _ huA huB σ₀ hσ₀ (Or.inl (D.le_trans h1 hcu))) huB h1 hcu
      obtain ⟨d, hd⟩ := hf.exists_eq hzB
      obtain ⟨σ, hσ, haσ, hσc⟩ := hS.crossing a c ha ⟨σ₀, hσ₀, hσ₀c⟩ hac
      have h2 := (he.le_iff σ c).2 hσc
      have hσB := hp.mem_of_le _ (he.mem c) hzB σ hσ (Or.inl h2)
      obtain ⟨τ, hτ, hτσ⟩ := hp.exists_right σ hσ hσB
      have h3 := (h.agree _ _ (he.mem σ) hσB (he.mem c) hzB).1 h2
      rw [← hτσ, ← hd] at h3
      have h4 : D.le B (f d) (f b) := h.symm.le_of_le_top (hf.mem d) (hf.mem b) (hd ▸ hzb)
      exact Or.inr ⟨d, E2 d σ τ hτ hτσ haσ ((hf.le_iff τ d).1 h3) ((hf.le_iff d b).1 h4), hd⟩
    · refine Or.inl ⟨c, ?_, rfl⟩
      rcases hT.cover u₂ with ⟨τ', hτ', hτ'u⟩ | huT
      · obtain ⟨σ', hσ', hστ'⟩ := hp.exists_left τ' hτ'
        have h1 := (hf.le_iff τ' u₂).2 hτ'u
        rw [← hστ', hu₂] at h1
        have h2 := (h.agree _ _ (he.mem σ') (hστ' ▸ hf.mem τ') huA huB).2 h1
        obtain ⟨σ, hσ, hcσ, hσu⟩ := hS.crossing c u₁ hcS ⟨σ', hσ', (he.le_iff σ' u₁).1 h2⟩ hcu'
        have h3 := (he.le_iff σ u₁).2 hσu
        have hσB := hp.mem_of_le _ huA huB σ hσ (Or.inl h3)
        obtain ⟨τ, hτ, hτσ⟩ := hp.exists_right σ hσ hσB
        have h4 := (h.agree _ _ (he.mem σ) hσB huA huB).1 h3
        rw [← hτσ, ← hu₂] at h4
        exact E1 c σ τ hσ hτ hτσ hac hcσ (C'.le_trans ((hf.le_iff τ u₂).1 h4) hub')
      · obtain ⟨τ, hτ, huτ, hτb⟩ := hT.crossing u₂ b huT hb hub'
        obtain ⟨σ, hσ, hστ⟩ := hp.exists_left τ hτ
        have h1 := (hf.le_iff u₂ τ).2 huτ
        rw [← hστ, hu₂] at h1
        have h2 := (h.agree _ _ huA huB (he.mem σ) (hστ ▸ hf.mem τ)).2 h1
        exact E1 c σ τ hσ hτ hστ.symm hac (C.le_trans hcu' ((he.le_iff u₁ σ).1 h2)) hτb
  · obtain ⟨d, rfl⟩ := hf.exists_eq ((h.cover z).resolve_left hzA)
    have hdb : C'.le ⊤ d b := (hf.le_iff d b).1 (h.symm.le_of_le_top (hf.mem d) (hf.mem b) hzb)
    obtain ⟨u, huA, huB, hau, hud⟩ := h.exists_mid (he.mem a) (hf.mem d) haz
    obtain ⟨u₁, rfl⟩ := he.exists_eq huA
    obtain ⟨u₂, hu₂⟩ := hf.exists_eq huB
    have hau' : C.le ⊤ a u₁ := (he.le_iff a u₁).1 hau
    have hud' : C'.le ⊤ u₂ d := (hf.le_iff u₂ d).1 (hu₂ ▸ hud)
    refine Or.inr ⟨d, ?_, rfl⟩
    rcases hT.cover d with hdT | ⟨τ, hτ, hdτ⟩
    · rcases hT.cover u₂ with ⟨τ', hτ', hτ'u⟩ | huT
      · obtain ⟨σ', hσ', hστ'⟩ := hp.exists_left τ' hτ'
        have h1 := (hf.le_iff τ' u₂).2 hτ'u
        rw [← hστ', hu₂] at h1
        have h2 := (h.agree _ _ (he.mem σ') (hστ' ▸ hf.mem τ') huA huB).2 h1
        obtain ⟨σ, hσ, haσ, hσu⟩ := hS.crossing a u₁ ha ⟨σ', hσ', (he.le_iff σ' u₁).1 h2⟩ hau'
        have h3 := (he.le_iff σ u₁).2 hσu
        have hσB := hp.mem_of_le _ huA huB σ hσ (Or.inl h3)
        obtain ⟨τ, hτ, hτσ⟩ := hp.exists_right σ hσ hσB
        have h4 := (h.agree _ _ (he.mem σ) hσB huA huB).1 h3
        rw [← hτσ, ← hu₂] at h4
        exact E2 d σ τ hτ hτσ haσ (C'.le_trans ((hf.le_iff τ u₂).1 h4) hud') hdb
      · obtain ⟨τ, hτ, huτ, hτd⟩ := hT.crossing u₂ d huT hdT hud'
        obtain ⟨σ, hσ, hστ⟩ := hp.exists_left τ hτ
        have h1 := (hf.le_iff u₂ τ).2 huτ
        rw [← hστ, hu₂] at h1
        have h2 := (h.agree _ _ huA huB (he.mem σ) (hστ ▸ hf.mem τ)).2 h1
        exact E2 d σ τ hτ hστ.symm (C.le_trans hau' ((he.le_iff u₁ σ).1 h2)) hτd hdb
    · exact absurd (h.convex_right _ _ _ huA (hfA τ hτ) hud ((hf.le_iff d τ).2 hdτ)) hzA

/-- Two pieces, for the reversed time. -/
theorem twoPiece_dual (h : D.TwoPiece A B) : D.dual.TwoPiece A B where
  cover := h.cover
  absolutelyMinimalOn := D.dual.glues ⊤
  convex_left x y z hx hz h1 h2 := h.convex_left z y x hz hx h2 h1
  convex_right x y z hx hz h1 h2 := h.convex_right z y x hz hx h2 h1
  agree x y hx hx' hy hy' := h.agree y x hy hy' hx hx'

/-- A chart of a piece, for the reversed time. -/
theorem pieceChart_dual (he : PieceChart D A C e) : PieceChart D.dual A C.dual e := ⟨he.1, he.2, fun a b => he.3 b a⟩

/-- The two sides of a Cauchy surface, for the reversed time. -/
theorem cauchySide_dual (hS : CauchySide C S) : CauchySide C.dual S where
  cover x := (hS.cover x).symm
  crossing x y hx hy hxy := by
    obtain ⟨σ, hσ, h1, h2⟩ := hS.crossing y x hy hx hxy
    exact ⟨σ, hσ, h2, h1⟩
  isClosed_le := hS.isClosed_le.preimage (continuous_snd.prodMk continuous_fst)
  isClosed := hS.isClosed
  isCompact_future := hS.isCompact_past
  isCompact_past := hS.isCompact_future

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- `IsPart` for the reversed time. -/
theorem IsPart.dual (hp : IsPart D A B e f S T) : IsPart D.dual A B e f S T := ⟨hp.1, hp.2, fun u hu hu' x hx h => hp.3 u hu hu' x hx h.symm⟩

/-- **Two pieces, the second one being a domain of dependence of an open part of a Cauchy surface of the first one: the whole is globally hyperbolic.** -/
theorem globallyHyperbolic_of_isPart [T2Space X] [T2Space Y] (h : D.TwoPiece A B) (he : PieceChart D A C e) (hf : PieceChart D B C' f)
    (hG : C.GloballyHyperbolic) (hG' : C'.GloballyHyperbolic) (hS : CauchySide C S) (hT : CauchySide C' T) (hp : IsPart D A B e f S T) :
    D.GloballyHyperbolic := by
  refine ⟨h.isCausal (he.antisymm hG.1) (hf.antisymm hG'.1), fun p q => ?_⟩
  by_cases hpA : p ∈ A
  · by_cases hqA : q ∈ A
    · exact he.isCompact_diamond h hG hpA hqA
    have hqB : q ∈ B := (h.cover q).resolve_left hqA
    by_cases hpB : p ∈ B
    · exact hf.isCompact_diamond h.symm hG' hpB hqB
    · obtain ⟨a, rfl⟩ := he.exists_eq hpA
      obtain ⟨b, rfl⟩ := hf.exists_eq hqB
      exact isCompact_diamond_of_isPart h he hf hS hT hp hpB hqA
  · have hpB : p ∈ B := (h.cover p).resolve_left hpA
    by_cases hqB : q ∈ B
    · exact hf.isCompact_diamond h.symm hG' hpB hqB
    obtain ⟨a, rfl⟩ := he.exists_eq ((h.cover q).resolve_right hqB)
    obtain ⟨b, rfl⟩ := hf.exists_eq hpB
    have key := isCompact_diamond_of_isPart (twoPiece_dual h) (pieceChart_dual he) (pieceChart_dual hf) (cauchySide_dual hS) (cauchySide_dual hT) hp.dual
      hqB hpA
    rwa [dual_diamond] at key

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- **The Cauchy surface of the first piece is one of the whole.** -/
theorem isCauchySurface_of_isPart [T2Space P] (h : D.TwoPiece A B) (hcaus : D.IsCausal) (hp : IsPart D A B e f S T) (hSA : D.IsCauchySurfaceOn A (e '' S))
    (hSB : D.IsCauchySurfaceOn B (f '' T)) (heA : ∀ x, e x ∈ A) (hac : ∀ x ∈ S, ∀ y ∈ S, D.le A (e x) (e y) → e x = e y) : D.IsCauchySurface (e '' S) := by
  intro I c hc
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  have key : ∀ (W : Opens P) (R : Set P), D.IsCauchySurfaceOn W R → c t₀ ∈ W → ∃ x, x ∈ c '' I ∩ R := fun W R hW hmem => by
    obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hxS⟩, -⟩ := hW _ c
      (inextensible_ordConnectedComponent_of_le (U := ⊤) (fun x y h₁ h₂ => hcaus h₁ h₂) le_top hc ht₀ hmem)
    exact ⟨c τ, ⟨τ, (ordConnectedComponent_subset hτ).1, rfl⟩, hxS⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ c '' I ∩ e '' S := by
    rcases h.cover (c t₀) with h' | h'
    · exact key A _ hSA h'
    · obtain ⟨x, hx, y, hy, rfl⟩ := key B _ hSB h'
      obtain ⟨σ, hσ, hσy⟩ := hp.exists_left y hy
      exact ⟨_, hx, σ, hσ, hσy⟩
  refine ⟨x, hx, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, ⟨y, hy, hys⟩⟩
  obtain ⟨⟨t, ht, rfl⟩, ⟨z, hz, hzt⟩⟩ := hx
  rw [← hys, ← hzt]
  rcases le_total s t with hst | hts
  · exact hac _ hy _ hz (h.le_of_le_top (heA y) (heA z) (by rw [hys, hzt]; exact hc.1.le_of_le hs ht hst))
  · exact (hac _ hz _ hy (h.le_of_le_top (heA z) (heA y) (by rw [hys, hzt]; exact hc.1.le_of_le ht hs hts))).symm

end TwoPieces

/-! ## 2. The domain of dependence of an open part of a Cauchy surface -/

section Domain

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S U V : Set M}

/-- A Cauchy surface of a globally hyperbolic `𝔼_{≥0}`-manifold is acausal. -/
theorem isAcausal (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) : C.IsAcausal S := by
  obtain ⟨T, hTc, hT⟩ := EGeZeroAbsMax.exists_time hC hG
  exact hS.isAcausal_of_timeFunction (singularFlatAxioms hC).causallyArcConnected hTc hT

/-- The two sides of a Cauchy surface of a globally hyperbolic `𝔼_{≥0}`-manifold. -/
theorem cauchySide (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) : Causal.Causality.CauchySide C S := by
  obtain ⟨T, hTc, hT⟩ := EGeZeroAbsMax.exists_time hC hG
  have hs := singularFlatAxioms hC
  haveI := hC.t2
  have hext := Causal.Causality.curvesExtend_of_timeFunction hTc hT
  have hac := isAcausal hC hG hS
  refine ⟨Causal.Causality.mem_Jplus_union_Jminus_of_isCauchySurface hext hS,
    fun x y hx hy hxy => Causal.Causality.exists_mem_cauchy_between hG.1 hs.causallyArcConnected hext hS hac hx hy hxy, hG.isClosed_le hs.tarentin, ?_,
    E0LM.sfa_isCompact_Jplus_inter_Jminus hs hG hTc hT hS, E0LM.sfa_isCompact_Jminus_inter_Jplus hs hG hTc hT hS⟩
  rw [← Causal.Causality.Jplus_inter_Jminus_eq hG.1 hac]
  exact (E0LM.sfa_isClosed_Jplus_cauchy hs hG hext hS).inter (E0LM.sfa_isClosed_Jminus_cauchy hs hG hext hS)

variable (C S U) in
/-- The domain of dependence `D(S ∩ U)` of the part of `S` in `U`: the points `x` such that `J⁻(x) ∩ S` and `J⁺(x) ∩ S` are in `U`. -/
def dom : Set M := {x | C.Jminus ⊤ {x} ∩ S ⊆ U ∧ C.Jplus ⊤ {x} ∩ S ⊆ U}

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- The same, point by point. -/
theorem mem_dom_iff {x : M} : x ∈ dom C S U ↔ (∀ z ∈ S, C.le ⊤ z x → z ∈ U) ∧ ∀ z ∈ S, C.le ⊤ x z → z ∈ U := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun z hz h => h1 ⟨⟨x, rfl, h⟩, hz⟩, fun z hz h => h2 ⟨⟨x, rfl, h⟩, hz⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun z ⟨⟨_, hx, h⟩, hz⟩ => h1 z hz (by cases hx; exact h), fun z ⟨⟨_, hx, h⟩, hz⟩ => h2 z hz (by cases hx; exact h)⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- It is a domain `GX.E0AbsMax.cauchyDomain`, for the open set `(S ∖ U)ᶜ`. -/
theorem dom_eq : dom C S U = E0AbsMax.cauchyDomain C S (S \ U)ᶜ := by
  ext x
  constructor
  · exact fun h => ⟨fun z hz hzS => hzS.2 (h.1 ⟨hz.1, hzS.1⟩), fun z hz hzS => hzS.2 (h.2 ⟨hz.1, hzS.1⟩)⟩
  · exact fun h => ⟨fun z hz => by_contra fun hzU => h.1 ⟨hz.1, z, hz.2, C.le_refl trivial⟩ ⟨hz.2, hzU⟩,
      fun z hz => by_contra fun hzU => h.2 ⟨hz.1, z, hz.2, C.le_refl trivial⟩ ⟨hz.2, hzU⟩⟩

/-- The points of `S ∩ U` are in it. -/
theorem mem_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {s : M} (hs : s ∈ S) (hsU : s ∈ U) : s ∈ dom C S U := by
  rw [dom_eq]
  exact E0AbsMax.mem_cauchyDomain hG.1 (isAcausal hC hG hS) hs fun h => h.2 hsU

/-- It is open. -/
theorem isOpen_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hU : IsOpen U) : IsOpen (dom C S U) := by
  haveI := hC.t2
  have h := cauchySide hC hG hS
  rw [dom_eq]
  exact E0AbsMax.isOpen_cauchyDomain (singularFlatAxioms hC).tarentin hG h.isCompact_future h.isCompact_past (h.isClosed.sdiff hU).isOpen_compl

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- It is causally convex. -/
theorem causallyConvexIn_dom : C.CausallyConvexIn (dom C S U) ⊤ := by
  rw [dom_eq]; exact E0AbsMax.causallyConvexIn_cauchyDomain

/-- **If `V̄ ⊆ U`, the closure of `D(S ∩ V)` is in `D(S ∩ U)`.** -/
theorem closure_dom_subset (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hVU : closure V ⊆ U) :
    closure (dom C S V) ⊆ dom C S U := by
  haveI := hC.t2
  have hs := singularFlatAxioms hC
  have h := cauchySide hC hG hS
  have hac := isAcausal hC hG hS
  -- the small domain around a point of `S` that is not in the closure of `V`
  have key : ∀ z ∈ S, z ∉ U → ∃ Z : Set M, IsOpen Z ∧ z ∈ Z ∧ ∀ z' ∈ Z, (∀ σ ∈ S, C.le ⊤ σ z' → σ ∉ V) ∧ ∀ σ ∈ S, C.le ⊤ z' σ → σ ∉ V := by
    intro z hz hzU
    refine ⟨E0AbsMax.cauchyDomain C S (closure V)ᶜ, E0AbsMax.isOpen_cauchyDomain hs.tarentin hG h.isCompact_future h.isCompact_past
      isClosed_closure.isOpen_compl, E0AbsMax.mem_cauchyDomain hG.1 hac hz fun h' => hzU (hVU h'), fun z' hz' => ⟨fun σ hσ h1 hσV => ?_, fun σ hσ h1 hσV => ?_⟩⟩
    · exact hz'.1 ⟨⟨z', rfl, h1⟩, σ, hσ, C.le_refl trivial⟩ (subset_closure hσV)
    · exact hz'.2 ⟨⟨z', rfl, h1⟩, σ, hσ, C.le_refl trivial⟩ (subset_closure hσV)
  intro x hx
  refine mem_dom_iff.2 ⟨fun z hz hzx => by_contra fun hzU => ?_, fun z hz hxz => by_contra fun hzU => ?_⟩
  · obtain ⟨Z, hZo, hzZ, hZ⟩ := key z hz hzU
    obtain ⟨d, ⟨z', hz', hz'd⟩, hd⟩ := mem_closure_iff_nhds.1 hx _ ((E0LM.sfa_isOpen_Jplus hs hZo).mem_nhds ⟨z, hzZ, hzx⟩)
    obtain ⟨hd1, hd2⟩ := mem_dom_iff.1 hd
    rcases h.cover z' with ⟨σ, hσ, hσz⟩ | hz'S
    · exact (hZ z' hz').1 σ hσ hσz (hd1 σ hσ (C.le_trans hσz hz'd))
    · rcases h.cover d with hdS | ⟨σ, hσ, hdσ⟩
      · obtain ⟨σ, hσ, h1, h2⟩ := h.crossing z' d hz'S hdS hz'd
        exact (hZ z' hz').2 σ hσ h1 (hd1 σ hσ h2)
      · exact (hZ z' hz').2 σ hσ (C.le_trans hz'd hdσ) (hd2 σ hσ hdσ)
  · obtain ⟨Z, hZo, hzZ, hZ⟩ := key z hz hzU
    obtain ⟨d, ⟨z', hz', hdz'⟩, hd⟩ := mem_closure_iff_nhds.1 hx _ ((E0LM.sfa_isOpen_Jminus hs hZo).mem_nhds ⟨z, hzZ, hxz⟩)
    obtain ⟨hd1, hd2⟩ := mem_dom_iff.1 hd
    rcases h.cover z' with hz'S | ⟨σ, hσ, hzσ⟩
    · rcases h.cover d with ⟨σ, hσ, hσd⟩ | hdS
      · exact (hZ z' hz').1 σ hσ (C.le_trans hσd hdz') (hd1 σ hσ hσd)
      · obtain ⟨σ, hσ, h1, h2⟩ := h.crossing d z' hdS hz'S hdz'
        exact (hZ z' hz').1 σ hσ h2 (hd2 σ hσ h1)
    · exact (hZ z' hz').2 σ hσ hzσ (hd2 σ hσ (C.le_trans hdz' hzσ))

/-- The relation of a causally convex open set is that of `M`. -/
theorem le_opens_iff (hC : IsSpacetime C) {W : Opens M} (hW : C.CausallyConvexIn (W : Set M) ⊤) (a b : W) :
    (openCausality C W).le ⊤ a b ↔ C.le ⊤ (a : M) b := by
  change C.le (Causal.imageOpens (⊤ : Opens W)) (a : M) b ↔ _
  rw [Causal.imageOpens_top]
  exact ⟨C.le_mono le_top, fun h => Causal.Causality.le_of_causallyConvexIn (singularFlatAxioms hC).causallyArcConnected hW subset_rfl a.2 b.2 h⟩

/-- An open set is an `𝔼_{≥0}`-manifold. -/
theorem isSpacetime_open (hC : IsSpacetime C) (W : Opens M) : IsSpacetime (openCausality C W) := isSpacetime_opens hC W (C.glues W)

/-- A causally convex open set is globally hyperbolic. -/
theorem globallyHyperbolic_open (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) {W : Opens M} (hW : C.CausallyConvexIn (W : Set M) ⊤) :
    (openCausality C W).GloballyHyperbolic :=
  Causal.Causality.globallyHyperbolic_toSubtype (E0AbsMax.globallyHyperbolicOn_of_causallyConvexIn hG (singularFlatAxioms hC).causallyArcConnected hW)

/-- **`S` is a Cauchy surface of `D(S ∩ U)`.** -/
theorem isCauchySurface_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {W : Opens M} (hW : (W : Set M) = dom C S U) :
    (openCausality C W).IsCauchySurface (Subtype.val ⁻¹' S) := by
  obtain ⟨T, hTc, hT⟩ := EGeZeroAbsMax.exists_time hC hG
  have h := (E0AbsMax.isCauchySurfaceOn_cauchyDomain (singularFlatAxioms hC).causallyArcConnected hG.1 hTc hT hS (hW.trans dom_eq)).toSubtype
  rwa [preimage_inter, show (Subtype.val ⁻¹' (W : Set M) : Set W) = univ from eq_univ_of_forall fun x => x.2, inter_univ] at h

end Domain

/-! ## 3. A Cauchy extension of `D(S ∩ U)` does not enlarge `D(S ∩ V)`, `V̄ ⊆ U`, when `M` is Cauchy-maximal -/

section Localisation

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
  {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N}

attribute [local instance] causalStr in
/-- A Cauchy embedding sends each Cauchy surface to one. -/
theorem image_cauchy (hC : IsSpacetime C) (hD : IsSpacetime D) {φ : M → N} (hφ : E0Class.IsCauchyEmb C D φ) {S : Set M} (hS : C.IsCauchySurface S) :
    D.IsCauchySurface (φ '' S) := by
  haveI := hC.t2; haveI := hD.t2; haveI := hC.secondCountable; haveI := hD.secondCountable
  obtain ⟨-, -, -, c4, c5⟩ := isSpacetime_iff.1 hC
  obtain ⟨-, -, -, d4, d5⟩ := isSpacetime_iff.1 hD
  exact (Causal.SingularRowsCauchy.cauchy_plongement_toutes_manifolds c4 c5 hφ.1 d4 d5 hφ.2 (EGeZeroAbsMax.isEMorphism hC hD hφ.3 hφ.4.injective)
    hφ.4.injective).1 hφ.5 S hS

/-- The image of a Cauchy embedding is causally convex. -/
theorem causallyConvexIn_range (hC : IsSpacetime C) (hD : IsSpacetime D) {φ : M → N} (hφ : E0Class.IsCauchyEmb C D φ) :
    D.CausallyConvexIn (range φ) ⊤ := by
  haveI := hD.t2; haveI := hD.secondCountable
  obtain ⟨S, hS, hS'⟩ := hφ.5
  have hE := EGeZeroAbsMax.isEMorphism hC hD hφ.3 hφ.4.injective
  have h1 := (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff hE hφ.4.injective.injOn (V := ⊤) le_rfl (U := ⟨range φ, hφ.4.isOpen_range⟩)
    (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ S)).1 hS
  exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable (A := ⟨range φ, hφ.4.isOpen_range⟩) (B := ⊤) (fun x y h h' => hφ.2.1 h h')
    (singularFlatAxioms hD).causallyArcConnected le_top (image_subset_range _ _) h1 hS'

/-- A Cauchy embedding keeps and reflects `≤`. -/
theorem le_iff_of_cauchyEmb (hC : IsSpacetime C) (hD : IsSpacetime D) {φ : M → N} (hφ : E0Class.IsCauchyEmb C D φ) (a b : M) :
    D.le ⊤ (φ a) (φ b) ↔ C.le ⊤ a b := by
  rw [← EGeZeroAbsMax.le_range_iff hC hD hφ.3 hφ.4.injective (V := ⟨range φ, hφ.4.isOpen_range⟩) rfl a b]
  exact ⟨fun h => Causal.Causality.le_of_causallyConvexIn (singularFlatAxioms hD).causallyArcConnected (causallyConvexIn_range hC hD hφ) subset_rfl
    ⟨a, rfl⟩ ⟨b, rfl⟩ h, D.le_mono le_top⟩

/-- **The gluing.** `M` is globally hyperbolic and Cauchy-maximal, `S` a Cauchy surface; `N` is globally hyperbolic, with the Cauchy surface `T`;
`M'` is open in `M` and `j : M' → N` is an open embedding and an a.e. morphism; `j(S ∩ M') = T`, and a point of `S` related to a point of `M'` is in `M'`.
If the graph of `j` is closed in `M × N`, that is if the gluing of `M` and `N` along `M'` is Hausdorff, then `j` is onto. -/
theorem surjective_of_gluing (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) {S : Set M}
    (hS : C.IsCauchySurface S) (hN : IsSpacetime D) (hGN : D.GloballyHyperbolic) {T : Set N} (hT : D.IsCauchySurface T) {M' : Opens M} {j : M' → N}
    (hjo : IsOpenEmbedding j) (hja : IsAEMorphism 𝐆 𝐗 j) (hgraph : IsClosed (Gluing.graph (Subtype.val : M' → M) j))
    (hle : ∀ m m' : M', D.le ⊤ (j m) (j m') ↔ C.le ⊤ (m : M) m') (hM'c : ∀ a b c, a ∈ M' → c ∈ M' → C.le ⊤ a b → C.le ⊤ b c → b ∈ M')
    (hjc : ∀ (m m' : M') (y : N), D.le ⊤ (j m) y → D.le ⊤ y (j m') → y ∈ range j) (hST : ∀ m : M', (m : M) ∈ S → j m ∈ T)
    (hTS : ∀ y ∈ T, ∃ m : M', (m : M) ∈ S ∧ j m = y) (hdep : ∀ m : M', ∀ x ∈ S, C.le ⊤ x m ∨ C.le ⊤ (m : M) x → x ∈ M') : Surjective j := by
  haveI := hC.t2; haveI := hN.t2; haveI := hC.secondCountable; haveI := hN.secondCountable
  let i : M' → M := Subtype.val
  have hio : IsOpenEmbedding i := M'.isOpen.isOpenEmbedding_subtypeVal
  have hia : IsAEMorphism 𝐆 𝐗 i := isAEMorphism_opensSingular_val M'
  obtain ⟨s, hs, h1, h2⟩ := EGeZeroGluing.exists_structure (M₀ := .ofSpacetime (isSpacetime_open hC M')) (M₁ := .ofSpacetime hC)
    (M₂ := .ofSpacetime hN) (i := i) (j := j) hio hia hjo hja
  have e1 := Gluing.isOpenEmbedding_ι₁ hio hjo
  have e2 := Gluing.isOpenEmbedding_ι₂ hio hjo
  have hij : ∀ m, Gluing.ι₁ i j (i m) = Gluing.ι₂ i j (j m) := Gluing.ι₁_j₁
  haveI ht2 : T2Space (Gluing i j) :=
    (Gluing.t2Space_iff hio hjo).2 ⟨inferInstance, inferInstance, hgraph⟩
  haveI hsc : SecondCountableTopology (Gluing i j) := isQuotientMap_quot_mk.secondCountableTopology (Gluing.isOpenMap_mk hio hjo)
  obtain ⟨E, hE, -⟩ := existsUnique_isNatural hs
  have hEs : IsSpacetime E := ⟨ht2, hsc, hs, hE.1, hE.2⟩
  -- the two pieces
  let A : Opens (Gluing i j) := ⟨range (Gluing.ι₁ i j), e1.isOpen_range⟩
  let B : Opens (Gluing i j) := ⟨range (Gluing.ι₂ i j), e2.isOpen_range⟩
  have hpA : Causal.Causality.PieceChart E A C (Gluing.ι₁ i j) := ⟨e1, rfl, fun a b => (EGeZeroGluing.rel_range_iff hC hEs h1 e1.injective (V := A) rfl a b).1⟩
  have hpB : Causal.Causality.PieceChart E B D (Gluing.ι₂ i j) :=
    ⟨e2, rfl, fun a b => (EGeZeroGluing.rel_range_iff hN hEs h2 e2.injective (V := B) rfl a b).1⟩
  have hAB : ∀ x, Gluing.ι₁ i j x ∈ B → x ∈ M' := by
    rintro x ⟨y, hy⟩
    obtain ⟨m, rfl, -⟩ := (Gluing.ι₁_eq_ι₂_iff hio.injective hjo.injective).1 hy.symm
    exact m.2
  have hBA : ∀ y, Gluing.ι₂ i j y ∈ A → ∃ m, j m = y := by
    rintro y ⟨x, hx⟩
    obtain ⟨m, -, rfl⟩ := (Gluing.ι₁_eq_ι₂_iff hio.injective hjo.injective).1 hx
    exact ⟨m, rfl⟩
  have hTP : E.TwoPiece A B := by
    refine ⟨fun z => (Gluing.exists_ι z).imp id id, E.glues ⊤, ?_, ?_, ?_⟩
    · intro x y z hx hz hxy hyz
      obtain ⟨a, rfl⟩ := E.le_mem_left hxy
      obtain ⟨b, rfl⟩ := E.le_mem_left hyz
      obtain ⟨c, rfl⟩ := E.le_mem_right hyz
      have hb := hM'c a b c (hAB a hx) (hAB c hz) ((hpA.le_iff _ _).1 hxy) ((hpA.le_iff _ _).1 hyz)
      exact ⟨j ⟨b, hb⟩, (hij ⟨b, hb⟩).symm⟩
    · intro x y z hx hz hxy hyz
      obtain ⟨a, rfl⟩ := E.le_mem_left hxy
      obtain ⟨b, rfl⟩ := E.le_mem_left hyz
      obtain ⟨c, rfl⟩ := E.le_mem_right hyz
      obtain ⟨m, rfl⟩ := hBA a hx
      obtain ⟨m', rfl⟩ := hBA c hz
      obtain ⟨m'', hm''⟩ := hjc m m' b ((hpB.le_iff _ _).1 hxy) ((hpB.le_iff _ _).1 hyz)
      exact ⟨i m'', (hij m'').trans (congrArg _ hm'')⟩
    · intro x y hx hx' hy hy'
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have ha := hAB a hx'
      have hb := hAB b hy'
      rw [hpA.le_iff, show Gluing.ι₁ i j a = _ from hij ⟨a, ha⟩, show Gluing.ι₁ i j b = _ from hij ⟨b, hb⟩, hpB.le_iff]
      exact (hle ⟨a, _⟩ ⟨b, _⟩).symm
  have hpart : IsPart E A B (Gluing.ι₁ i j) (Gluing.ι₂ i j) S T := by
    refine ⟨fun x hx hxB => ?_, fun y hy => ?_, fun u hu hu' x hx hxu => ?_⟩
    · have hm := hAB x hxB
      exact ⟨j ⟨x, hm⟩, hST _ hx, (hij ⟨x, hm⟩).symm⟩
    · obtain ⟨m, hm, rfl⟩ := hTS y hy
      exact ⟨m, hm, hij m⟩
    · obtain ⟨m, rfl⟩ := hu
      have hxM := hdep ⟨m, hAB m hu'⟩ x hx (hxu.imp (hpA.le_iff _ _).1 (hpA.le_iff _ _).1)
      exact ⟨j ⟨x, hxM⟩, (hij ⟨x, hxM⟩).symm⟩
  have hGE : E.GloballyHyperbolic := globallyHyperbolic_of_isPart hTP hpA hpB hG hGN (cauchySide hC hG hS) (cauchySide hN hGN hT) hpart
  have himg : ∀ {X : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] {CX : Causal.Causality X} (_ : IsSpacetime CX) {ι : X → Gluing i j}
      (_ : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {R : Set X} (_ : CX.IsCauchySurface R), E.IsCauchySurfaceOn ⟨range ι, ho.isOpen_range⟩ (ι '' R) :=
    fun hX ι hι ho R hR => (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism hX hEs hι ho.injective) ho.injective.injOn (V := ⊤) le_rfl
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ R)).1 hR
  have hSE : E.IsCauchySurface (Gluing.ι₁ i j '' S) := isCauchySurface_of_isPart hTP hGE.1 hpart (himg hC h1 e1 hS) (himg hN h2 e2 hT)
    hpA.mem fun x hx y hy hxy => congrArg _ (isAcausal hC hG hS x hx y hy ((hpA.le_iff _ _).1 hxy))
  intro y
  obtain ⟨x, hx⟩ := hmax (Gluing i j) E (Gluing.ι₁ i j) hEs hs ⟨hG, hGE, h1, e1, S, hS, hSE⟩ (Gluing.ι₂ i j y)
  obtain ⟨m, -, hm⟩ := (Gluing.ι₁_eq_ι₂_iff hio.injective hjo.injective).1 hx
  exact ⟨m, hm⟩

set_option maxHeartbeats 400000 in
/-- **The localisation of Cauchy-maximality.** `M` is globally hyperbolic and Cauchy-maximal, `S` a Cauchy surface, `W = D(S ∩ U)`, `V` open with
`V̄ ⊆ U`. For every Cauchy embedding `φ : W → N`, the domain of dependence in `N` of `φ(S ∩ V)` is in `φ(W)`: else the gluing of `M` and of this domain would
be a larger Cauchy extension of `M`. The gluing is Hausdorff because the closure of `D(S ∩ V)` in `M` is in `W`. -/
theorem mem_range_of_mem_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) {S U V : Set M}
    (hS : C.IsCauchySurface S) (hV : IsOpen V) (hVU : closure V ⊆ U) {W : Opens M} (hW : (W : Set M) = dom C S U) (hD : IsSpacetime D) {φ : W → N}
    (hφ : E0Class.IsCauchyEmb (openCausality C W) D φ) {y : N}
    (hy : y ∈ dom D (φ '' (Subtype.val ⁻¹' S)) (φ '' (Subtype.val ⁻¹' V))) : y ∈ range φ := by
  haveI := hC.t2; haveI := hD.t2; haveI := hC.secondCountable; haveI := hD.secondCountable
  haveI := hC.isEManifold.locallyConnectedSpace; haveI := hD.isEManifold.locallyConnectedSpace
  have hW' := isSpacetime_open hC W
  have hDG := hφ.2
  have hWc : C.CausallyConvexIn (W : Set M) ⊤ := hW ▸ causallyConvexIn_dom
  obtain ⟨T, hTdef⟩ : ∃ T : Set N, T = φ '' (Subtype.val ⁻¹' S) := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O : Set N, O = φ '' (Subtype.val ⁻¹' V) := ⟨_, rfl⟩
  rw [← hTdef, ← hOdef] at hy
  have hT : D.IsCauchySurface T := hTdef ▸ image_cauchy hW' hD hφ (isCauchySurface_dom hC hG hS hW)
  have hO : IsOpen O := hOdef ▸ hφ.4.isOpenMap _ (hV.preimage continuous_subtype_val)
  have hmemT : ∀ w : W, φ w ∈ T ↔ (w : M) ∈ S := fun w => by
    rw [hTdef]
    exact ⟨fun ⟨w', h1, h2⟩ => hφ.4.injective h2 ▸ h1, fun h => ⟨w, h, rfl⟩⟩
  have hmemO : ∀ w : W, φ w ∈ O ↔ (w : M) ∈ V := fun w => by
    rw [hOdef]
    exact ⟨fun ⟨w', h1, h2⟩ => hφ.4.injective h2 ▸ h1, fun h => ⟨w, h, rfl⟩⟩
  have hle : ∀ a b : W, D.le ⊤ (φ a) (φ b) ↔ C.le ⊤ (a : M) b := fun a b => (le_iff_of_cauchyEmb hW' hD hφ a b).trans (le_opens_iff hC hWc a b)
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hSW : ∀ z ∈ S, z ∈ U → z ∈ W := fun z hz hzU => by
    rw [← SetLike.mem_coe, hW]; exact mem_dom hC hG hS hz hzU
  obtain ⟨N', hN'eq⟩ : ∃ N' : Opens N, (N' : Set N) = dom D T O := ⟨⟨dom D T O, isOpen_dom hD hDG hT hO⟩, rfl⟩
  have hN'c : D.CausallyConvexIn (N' : Set N) ⊤ := hN'eq ▸ causallyConvexIn_dom
  have hyN : y ∈ N' := by rw [← SetLike.mem_coe, hN'eq]; exact hy
  obtain ⟨M', hM'⟩ : ∃ M' : Opens M, ∀ m, m ∈ M' ↔ ∃ h : m ∈ W, φ ⟨m, h⟩ ∈ N' :=
    ⟨⟨Subtype.val '' (φ ⁻¹' N'), W.isOpen.isOpenMap_subtype_val _ (N'.isOpen.preimage hφ.4.continuous)⟩, fun m =>
      ⟨by rintro ⟨w, h1, rfl⟩; exact ⟨w.2, h1⟩, fun ⟨h, h1⟩ => ⟨⟨m, h⟩, h1, rfl⟩⟩⟩
  have hM'W : ∀ m : M', (m : M) ∈ W := fun m => ((hM' m).1 m.2).1
  have hM'N : ∀ m : M', φ ⟨m, hM'W m⟩ ∈ N' := fun m => ((hM' m).1 m.2).2
  have hM'mk : ∀ w : W, φ w ∈ N' → (w : M) ∈ M' := fun w h => (hM' w).2 ⟨w.2, h⟩
  -- the overlap is in `D(S ∩ V)`
  have hM'V : ∀ m : M', (∀ z ∈ S, C.le ⊤ z m → z ∈ V) ∧ ∀ z ∈ S, C.le ⊤ m z → z ∈ V := by
    intro m
    have h1 := mem_dom_iff.1 (show (m : M) ∈ dom C S U from hW ▸ hM'W m)
    have h2 := mem_dom_iff.1 (show φ ⟨m, hM'W m⟩ ∈ dom D T O from hN'eq ▸ hM'N m)
    refine ⟨fun z hz hzm => ?_, fun z hz hmz => ?_⟩
    · have hzW := hSW z hz (h1.1 z hz hzm)
      exact (hmemO ⟨z, hzW⟩).1 (h2.1 _ ((hmemT ⟨z, hzW⟩).2 hz) ((hle ⟨z, hzW⟩ ⟨m, hM'W m⟩).2 hzm))
    · have hzW := hSW z hz (h1.2 z hz hmz)
      exact (hmemO ⟨z, hzW⟩).1 (h2.2 _ ((hmemT ⟨z, hzW⟩).2 hz) ((hle ⟨m, hM'W m⟩ ⟨z, hzW⟩).2 hmz))
  have hSM' : ∀ z ∈ S, z ∈ V → z ∈ M' := fun z hz hzV =>
    hM'mk ⟨z, hSW z hz (hVU' hzV)⟩ (by rw [← SetLike.mem_coe, hN'eq]; exact mem_dom hD hDG hT ((hmemT _).2 hz) ((hmemO _).2 hzV))
  have hM'c : ∀ a b c, a ∈ M' → c ∈ M' → C.le ⊤ a b → C.le ⊤ b c → b ∈ M' := by
    intro a b c ha hc hab hbc
    have hbW : b ∈ W := hWc.2 a (hM'W ⟨a, ha⟩) c (hM'W ⟨c, hc⟩) (Causal.Causality.mem_diamond.2 ⟨hab, hbc⟩)
    exact hM'mk ⟨b, hbW⟩ (hN'c.2 _ (hM'N ⟨a, ha⟩) _ (hM'N ⟨c, hc⟩) (Causal.Causality.mem_diamond.2
      ⟨(hle ⟨a, _⟩ ⟨b, hbW⟩).2 hab, (hle ⟨b, hbW⟩ ⟨c, _⟩).2 hbc⟩))
  -- the gluing
  let i : M' → M := Subtype.val
  let j : M' → N' := fun m => ⟨φ ⟨m, hM'W m⟩, hM'N m⟩
  have hN' := isSpacetime_open hD N'
  have hle0 : M' ≤ W := fun m hm => hM'W ⟨m, hm⟩
  have hjv : (Subtype.val : N' → N) ∘ j = φ ∘ fun m : M' => (⟨m, hle0 m.2⟩ : W) := rfl
  have hja : IsAEMorphism 𝐆 𝐗 j := isAEMorphism_of_val_comp N' (by rw [hjv]; exact hφ.3.comp (isAEMorphism_opensInclusion hle0))
  have hjo : IsOpenEmbedding j := IsOpenEmbedding.of_comp _ N'.isOpen.isOpenEmbedding_subtypeVal
    (show IsOpenEmbedding (φ ∘ fun m : M' => (⟨m, hle0 m.2⟩ : W)) from hφ.4.comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion hle0))
  have hTN' : (openCausality D N').IsCauchySurface (Subtype.val ⁻¹' T) := isCauchySurface_dom hD hDG hT hN'eq
  have hgraph : IsClosed (Gluing.graph i j) := by
    refine closure_subset_iff_isClosed.1 ?_
    rintro ⟨x, y⟩ hxy
    have hx : x ∈ W := by
      rw [← SetLike.mem_coe, hW]
      refine closure_dom_subset hC hG hS hVU (mem_closure_iff_nhds.2 fun Z hZ => ?_)
      obtain ⟨_, hm, ⟨m, rfl⟩⟩ := mem_closure_iff_nhds.1 hxy _ (prod_mem_nhds hZ univ_mem)
      exact ⟨m, hm.1, mem_dom_iff.2 (hM'V m)⟩
    have hxy' : φ ⟨x, hx⟩ = y := by
      by_contra hne
      obtain ⟨O₁, O₂, ho1, ho2, hm1, hm2, hd⟩ := t2_separation hne
      obtain ⟨_, hm, ⟨m, rfl⟩⟩ := mem_closure_iff_nhds.1 hxy _ (prod_mem_nhds
        ((W.isOpen.isOpenMap_subtype_val _ (ho1.preimage hφ.4.continuous)).mem_nhds ⟨⟨x, hx⟩, hm1, rfl⟩)
        ((ho2.preimage continuous_subtype_val).mem_nhds hm2))
      obtain ⟨⟨w, hw, hwm⟩, h3⟩ := hm
      have : w = ⟨m, hM'W m⟩ := Subtype.ext hwm
      exact disjoint_left.1 hd (show φ w ∈ O₁ from hw) (by rw [this]; exact h3)
    exact ⟨⟨x, hM'mk ⟨x, hx⟩ (by rw [hxy']; exact y.2)⟩, Prod.ext rfl (Subtype.ext hxy')⟩
  obtain ⟨m, hm⟩ := surjective_of_gluing hC hG hmax hS hN' (globallyHyperbolic_open hD hDG hN'c) hTN' hjo hja hgraph
    (fun a b => (le_opens_iff hD hN'c _ _).trans (hle _ _)) hM'c
    (by
      rintro m m' b hab hbc
      obtain ⟨w, hw⟩ := (causallyConvexIn_range hW' hD hφ).2 _ ⟨_, rfl⟩ _ ⟨_, rfl⟩ (Causal.Causality.mem_diamond.2
        ⟨(le_opens_iff hD hN'c _ _).1 hab, (le_opens_iff hD hN'c _ _).1 hbc⟩)
      exact ⟨⟨w, hM'mk w (by rw [hw]; exact b.2)⟩, Subtype.ext hw⟩)
    (fun m hm => (hmemT _).2 hm)
    (by
      intro y hyT
      obtain ⟨w, hw, hwy⟩ : (y : N) ∈ φ '' (Subtype.val ⁻¹' S) := hTdef ▸ hyT
      exact ⟨⟨w, hM'mk w (by rw [hwy]; exact y.2)⟩, hw, Subtype.ext hwy⟩)
    (fun m x hx h => hSM' x hx (h.elim ((hM'V m).1 x hx) ((hM'V m).2 x hx))) ⟨y, hyN⟩
  exact ⟨_, congrArg Subtype.val hm⟩

end Localisation

/-! ## 4. The past of a spear -/

section Past

open EGeZeroSpears

/-- In `𝔼₀`: a causal relation inside `W` from a point out of the spear to a point of the spear goes through the head. -/
theorem exists_mem_head {W : Opens Mod0} {a b : Mod0} {v R : ℝ} (h : (modelCausality none).le W a b) (hb : b ∈ spear v R) (ha : a ∉ spear v R) :
    ∃ w ∈ EGeZeroSpears.head v R, (modelCausality none).le W a w := by
  have hco : ∀ {x y : Mod0}, (modelCausality none).le ⊤ x y → E0.causality.le ⊤ (co x) (co y) := fun h => (isCausalIso_modelIso none).le_top_iff.1 h
  have hrad : ∀ {x y : Mod0}, (modelCausality none).le ⊤ x y → E0.rad (co x) ≤ E0.rad (co y) := fun h => (E0.calculus_le (hco h)).2.2.2.1
  obtain ⟨γ, hγ, h0, h1⟩ := (causallyArcConnected_model none W le_top a b).1.1 h
  have hb' : v ≤ E0.fcoord (co b) ∧ E0.rad (co b) ≤ R := hb
  have ha' : E0.fcoord (co a) < v := by
    by_contra hv
    exact ha ⟨not_lt.1 hv, (hrad ((modelCausality none).le_mono le_top h)).trans hb'.2⟩
  have hc : ContinuousOn (fun t => E0.fcoord (co (γ t))) (Icc 0 1) :=
    ((show Continuous (fun x : E0 => E0.fcoord x) by unfold E0.fcoord E0.rad; fun_prop).comp co.continuous).comp_continuousOn
      (hγ.continuousOn (modelCausality none).isRelFamily_le)
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc zero_le_one hc (show v ∈ Icc _ _ from ⟨by rw [h0]; exact ha'.le, by rw [h1]; exact hb'.1⟩)
  have h2 : (modelCausality none).le ⊤ (γ t) b := by rw [← h1]; exact (modelCausality none).le_mono le_top (hγ.le_of_le ht.1 ht.2 le_rfl)
  exact ⟨γ t, ⟨htv, (hrad h2).trans hb'.2⟩, by rw [← h0]; exact hγ.le_of_le le_rfl ht.1 ht.2⟩

/-- The head is in the spear. -/
theorem head_subset_spear (v R : ℝ) : EGeZeroSpears.head v R ⊆ spear v R := fun _ h => ⟨h.1.ge, h.2⟩

variable {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} {W : Opens Mod0} {F : W → N} {v R : ℝ}

/-- The relations of the model are kept by a chart. -/
theorem le_chart_iff (hD : IsSpacetime D) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (a b : W) :
    D.le ⟨range F, ho.isOpen_range⟩ (F a) (F b) ↔ (modelCausality none).le W (a : Mod0) b := by
  rw [(EGeZeroGluing.rel_range_iff (isSpacetime_opens (isSpacetime_model none) W ((modelCausality none).glues W)) hD hF ho.injective rfl a b).1]
  change (modelCausality none).le (Causal.imageOpens (⊤ : Opens W)) (a : Mod0) b ↔ _
  rw [Causal.imageOpens_top]

/-- The vertex is before each point of the spear. -/
theorem vertex_le (hD : IsSpacetime D) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (hR : 0 < R) (hW : spear v R ⊆ W) {y : N}
    (hy : y ∈ img F (spear v R)) : D.le ⊤ (F ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩) y := by
  obtain ⟨x, hx, rfl⟩ := hy
  refine D.le_mono le_top ((le_chart_iff hD hF ho _ _).2 ?_)
  have hv : vertex v ∈ spear v R := vertex_mem_spear hR.le le_rfl
  have h1 : (modelCausality none).le ⊤ (vertex v) x := Causal.Precausality.mem_Jplus_singleton.1 ((spear_eq v R).subset hx).1
  obtain ⟨γ, hγ, h0, h2⟩ := (causallyArcConnected_model none ⊤ le_rfl _ _).1.1 h1
  refine (causallyArcConnected_model none W le_top _ _).1.2 ⟨γ, Causal.CurveOn.restrict hγ le_rfl le_rfl le_top fun t ht => hW ?_, h0, h2⟩
  rw [spear_eq]
  refine ⟨Causal.Precausality.mem_Jplus_singleton.2 (by rw [← h0]; exact hγ.le_of_le le_rfl ht.1 ht.2), ?_⟩
  have h3 : (modelCausality none).le ⊤ (γ t) x := by rw [← h2]; exact hγ.le_of_le ht.1 ht.2 le_rfl
  exact (E0.calculus_le ((isCausalIso_modelIso none).le_top_iff.1 h3)).2.2.2.1.trans (show E0.rad (co x) ≤ R from hx.2)

/-- **The past of a spear is made of the spear and of the past of its head.** -/
theorem past_img_spear (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (hR : 0 < R)
    (hW : spear v R ⊆ W) {y z : N} (hy : y ∈ img F (spear v R)) (hzy : D.le ⊤ z y) :
    z ∈ img F (spear v R) ∨ ∃ w ∈ img F (EGeZeroSpears.head v R), D.le ⊤ z w := by
  have hcl := isClosed_img hD hG hF ho hR hW
  let A : Opens N := ⟨range F, ho.isOpen_range⟩
  let B : Opens N := ⟨(img F (spear v R))ᶜ, hcl.isOpen_compl⟩
  have step : ∀ a b, (∃ O ∈ ({A, B} : Set (Opens N)), D.le (⊤ ⊓ O) a b) → (b ∈ img F (spear v R) ∨ ∃ w ∈ img F (EGeZeroSpears.head v R), D.le ⊤ b w) →
      (a ∈ img F (spear v R) ∨ ∃ w ∈ img F (EGeZeroSpears.head v R), D.le ⊤ a w) := by
    rintro a b ⟨O, hO, hab⟩ hb
    rw [top_inf_eq] at hab
    rcases hb with hb | ⟨w, hw, hbw⟩
    swap
    · exact Or.inr ⟨w, hw, D.le_trans (D.le_mono le_top hab) hbw⟩
    rcases hO with rfl | rfl
    · obtain ⟨a, rfl⟩ := D.le_mem_left hab
      obtain ⟨b, hb, rfl⟩ := hb
      by_cases ha : (a : Mod0) ∈ spear v R
      · exact Or.inl ⟨a, ha, rfl⟩
      · obtain ⟨w, hw, haw⟩ := exists_mem_head ((le_chart_iff hD hF ho a b).1 hab) hb ha
        have hwW : w ∈ W := hW (head_subset_spear v R hw)
        exact Or.inr ⟨F ⟨w, hwW⟩, ⟨⟨w, hwW⟩, hw, rfl⟩, D.le_mono le_top ((le_chart_iff hD hF ho a ⟨w, hwW⟩).2 haw)⟩
    · exact absurd hb (D.le_mem_right hab)
  have hc := (D.glues ⊤ {A, B} (fun x _ => by
    by_cases hx : x ∈ img F (spear v R)
    · obtain ⟨x, -, rfl⟩ := hx
      exact ⟨A, Or.inl rfl, x, rfl⟩
    · exact ⟨B, Or.inr rfl, hx⟩) ⊤ le_rfl z y).1 hzy
  exact Relation.TransGen.head_induction_on (motive := fun a _ => a ∈ img F (spear v R) ∨ ∃ w ∈ img F (EGeZeroSpears.head v R), D.le ⊤ a w) hc
    (fun h => step _ _ h (Or.inl hy)) fun h _ ih => step _ _ h ih

omit [SingularGXStructure 𝐆 𝐗 N] in
/-- The head of a small spear is near the vertex. -/
theorem exists_head_subset (hF : Continuous F) (hR : 0 < R) (hW : spear v R ⊆ W) {O : Set N} (hO : IsOpen O)
    (hq : F ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ ∈ O) : ∃ R', 0 < R' ∧ R' ≤ R ∧ img F (EGeZeroSpears.head v R') ⊆ O := by
  have h1 : IsOpen (co.symm ⁻¹' (Subtype.val '' (F ⁻¹' O))) :=
    (W.isOpen.isOpenMap_subtype_val _ (hO.preimage hF)).preimage co.symm.continuous
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 h1 (v, 0) ⟨_, hq, rfl⟩
  refine ⟨min R (ε / 2), lt_min hR (by linarith), min_le_left _ _, ?_⟩
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
  have hx3 : ‖(co (x : Mod0)).2‖ ≤ ε / 2 := hx2.trans (min_le_right _ _)
  have hx4 : (co (x : Mod0)).1 - ‖(co (x : Mod0)).2‖ / 2 = v := hx1
  have h2 : co (x : Mod0) ∈ Metric.ball ((v, 0) : E0) ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right, abs_lt]
    have := norm_nonneg (co (x : Mod0)).2
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨x', hx', he⟩ := hεO h2
  rw [Homeomorph.symm_apply_apply] at he
  rwa [← Subtype.ext he]

/-- **A small spear, its vertex in the domain of dependence of the part in `O` of a Cauchy surface `T`, is in this domain**, though a spear is not compact:
its past is in that of its head, and its future in that of its vertex. The vertex may be on `T`, or below it as at l.1090. -/
theorem exists_spear_subset_dom (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (hR : 0 < R)
    (hW : spear v R ⊆ W) {T O : Set N} (hT : D.IsCauchySurface T) (hO : IsOpen O)
    (hq : F ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ ∈ dom D T O) : ∃ R', 0 < R' ∧ R' ≤ R ∧ img F (spear v R') ⊆ dom D T O := by
  obtain ⟨R', h0, hR', hhead⟩ := exists_head_subset ho.continuous hR hW (isOpen_dom hD hG hT hO) hq
  have hW' : spear v R' ⊆ W := fun x hx => hW ⟨hx.1, hx.2.trans hR'⟩
  refine ⟨R', h0, hR', fun y hy => mem_dom_iff.2 ⟨fun z hz hzy => ?_, fun z hz hyz => ?_⟩⟩
  · rcases past_img_spear hD hG hF ho h0 hW' hy hzy with h | ⟨w, hw, hzw⟩
    · exact (mem_dom_iff.1 hq).2 z hz (vertex_le hD hF ho h0 hW' h)
    · exact (mem_dom_iff.1 (hhead hw)).1 z hz hzw
  · exact (mem_dom_iff.1 hq).2 z hz (D.le_trans (vertex_le hD hF ho h0 hW' hy) hyz)

end Past

/-! ## 5. The lemma -/

section Main

open EGeZeroSpears E0Class

open Causal.SingularComponents Causal.SingularGeneral Causal.SingularCBG in
/-- The connected component of a point in a Cauchy-maximal spacetime is globally hyperbolic and Cauchy-maximal. -/
theorem exists_component {N : Type} [TopologicalSpace N] [Causal.SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} (h : IsMassManifold D)
    (hG : D.GloballyHyperbolic) (hmax : IsCauchyMax.{0, 0} D) (q : N) : ∃ P : Opens N, q ∈ P ∧ ConnectedSpace P ∧ (openCausality D P).GloballyHyperbolic ∧
      ∀ (Y : Type) [TopologicalSpace Y] [Causal.SingularGXStructure 𝐆 𝐗 Y] (B : Causal.Causality Y) (ψ : P → Y), IsMassSpacetime (Ici 0) B →
        IsMassCauchyEmbedding (openCausality D P) B ψ → Surjective ψ :=
  ⟨comp h (ConnectedComponents.mk q), rfl, isConnected_iff_connectedSpace.1 (isConnected_comp h _), (pieces_components h).globallyHyperbolic_iff.1 hG _,
    fun _ _ _ _ _ hY hψ => EGeZeroAbsMax.surjective_of_comp h hG hmax _ hY hψ⟩

attribute [local instance] btzE0Structure causalStr e0YStr

/-- A connected, globally hyperbolic and Cauchy-maximal `𝔼₀`-manifold: the charted lemma `GX.E0Spear.lem_tube_e0`, with an open embedding of a
neighbourhood of the spear of `𝔼₀`. -/
theorem exists_chart_of_e0 {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} [ConnectedSpace N] (hD : IsSpacetime D)
    (hG : D.GloballyHyperbolic) (h0 : BTZType.IsEManifold N {0}) (hmax : IsCauchyMaximal D {0}) {q : N} (hq : q ∈ singType N 0) :
    ∃ (v R : ℝ) (hR : 0 < R) (W : Opens Mod0) (F : W → N) (hW : spear v R ⊆ W), IsAEMorphism 𝐆 𝐗 F ∧ IsOpenEmbedding F ∧
      F ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ = q := by
  haveI := hD.t2; haveI := hD.secondCountable
  letI := e0ChartedSpace h0
  have hs : IsSame N := isSame_e0ChartedSpace h0
  haveI := hs.hasGroupoid
  have hCE := hs.eq_CE hD.4 hD.5
  obtain ⟨R, U, hU⟩ := E0Spear.lem_tube_e0 (hCE ▸ hG) ((hs.isCauchyMaximal_iff hD (A := {0}) (mem_singleton _)).1 hmax) (p := q) (hs.singType_eq ▸ hq)
  obtain ⟨hR, -, v, h, hh, hsub, hv, -⟩ := hs.isSpearNbhd_iff.1 hU
  let W : Opens Mod0 := ⟨Sum.inr ⁻¹' h.source, h.open_source.preimage continuous_inr⟩
  let F : W → N := fun x => h (Sum.inr (x : Mod0))
  have hW : spear v R ⊆ W := fun x hx => hsub ⟨co x, hx, congrArg (Sum.inr : BTZE0 → E0Y) (co.symm_apply_apply x)⟩
  have hιo : IsOpenEmbedding (Sum.inr ∘ Subtype.val : W → E0Y) := IsOpenEmbedding.inr.comp W.isOpen.isOpenEmbedding_subtypeVal
  have hιa : IsAEMorphism 𝐆 𝐗 (Sum.inr ∘ Subtype.val : W → E0Y) := isAEMorphism_inrY.comp (isAEMorphism_opensSingular_val W)
  have hFc : Continuous F := h.continuousOn.comp_continuous hιo.continuous fun x => x.2
  have hFo : IsOpenEmbedding F := by
    refine .of_continuous_injective_isOpenMap hFc (fun x y hxy => hιo.injective (h.injOn x.2 y.2 hxy)) fun Z hZ => ?_
    have h1 := h.isOpen_image_of_subset_source (hιo.isOpenMap Z hZ) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    rwa [← image_comp] at h1
  haveI : Nonempty W := ⟨⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩⟩
  have hFa : IsAEMorphism 𝐆 𝐗 F := by
    refine EGeZeroGluing.isAEMorphism_of_isAEChart hFc
      (e := (hιo.toOpenPartialHomeomorph _).trans h) ((isAEChart_of_isOpenEmbedding hιa hιo rfl).trans (isIsoChart_iff.1 hh)) ?_ fun x => rfl
    ext x
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, mem_univ, iff_true]
    exact ⟨trivial, x.2⟩
  exact ⟨v, R, hR, W, F, hW, hFa, hFo, hv⟩

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- There is a Cauchy surface through each point. -/
theorem exists_cauchy_through (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (p : M) : ∃ S : Set M, C.IsCauchySurface S ∧ p ∈ S := by
  haveI := hC.t2; haveI := hC.secondCountable
  have hs := singularFlatAxioms hC
  obtain ⟨-, -, -, c4, c5⟩ := isSpacetime_iff.1 hC
  obtain ⟨T, hT, hTs⟩ := Causal.SingularRowsGeroch.geroch_sing_i_imp_ii c4 c5 hG
  exact ⟨T ⁻¹' {T p}, E0Spear.isCauchySurface_level hs.causallyArcConnected hG.1 hs.Jminus_ne_singleton hs.Jplus_ne_singleton hT hTs _, rfl⟩

/-- Around a BTZ point there are only points of type `0`. -/
theorem exists_open_type_zero {p : M} (hp : p ∈ singType M 0) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, BTZType.HasType 0 x := by
  obtain ⟨o, ho, e, he, hpe⟩ := hasType_iff_exists_chart.1 hp.2
  exact ⟨e.source, e.open_source, hpe, fun x hx => hasType_iff_exists_chart.2 ⟨o, ho, e, he, hx⟩⟩

/-- **If all the points of `U` have type `0`, `D(S ∩ U)` is an `𝔼₀`-manifold**: the singular line through a point of `D(S ∩ U)` meets `S` in `U`. -/
theorem isEManifold_dom (hC : IsSpacetime C) {S U : Set M} (hS : C.IsCauchySurface S) (hU : ∀ x ∈ U, BTZType.HasType 0 x) {W : Opens M}
    (hW : (W : Set M) = dom C S U) : BTZType.IsEManifold W {0} := by
  haveI := hC.isEManifold.locallyConnectedSpace
  intro x hx
  obtain ⟨α, hα, hxα⟩ := (isSpacetime_open hC W).isEManifold x hx
  refine ⟨α, ?_, hxα⟩
  have hx' : (x : M) ∈ singType M α :=
    (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal).2 ⟨hx, hxα⟩
  obtain ⟨γ, h0, -, hγ, hr⟩ := exists_line hC hx'.1
  obtain ⟨_, ⟨⟨t, -, rfl⟩, htS⟩, -⟩ := hS univ γ hγ
  have ht : γ t ∈ singType M α := by
    have h1 : γ t ∈ connectedComponentIn (Sing 𝐆 𝐗 M) (x : M) := hr ▸ mem_range_self t
    rw [connectedComponentIn_sing hC.isEManifold hx'] at h1
    exact connectedComponentIn_subset _ _ h1
  have hxW : (x : M) ∈ dom C S U := hW ▸ x.2
  have htU : γ t ∈ U := by
    rcases le_total t 0 with h | h
    · exact (mem_dom_iff.1 hxW).1 _ htS (by rw [← h0]; exact hγ.1.le_of_le trivial trivial h)
    · exact (mem_dom_iff.1 hxW).2 _ htS (by rw [← h0]; exact hγ.1.le_of_le trivial trivial h)
  exact ht.2.unique ht.1 (hU _ htU)

/-- **Every globally hyperbolic `𝔼₀`-manifold has a Cauchy extension in which the point `q` of a BTZ line is the vertex of a spear.** -/
theorem exists_extension_chart {X : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] {B : Causal.Causality X} (hB : IsSpacetime B)
    (hG : B.GloballyHyperbolic) (h0 : BTZType.IsEManifold X {0}) {q : X} (hq : q ∈ singType X 0) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (φ : X → N), IsSpacetime D ∧ IsCauchyEmb B D φ ∧
      ∃ (v R : ℝ) (hR : 0 < R) (W : Opens Mod0) (F : W → N) (hW : spear v R ⊆ W), IsAEMorphism 𝐆 𝐗 F ∧ IsOpenEmbedding F ∧
        F ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ = φ q := by
  obtain ⟨N, _, s, D, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hB) hG
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm s
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb B D φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hB hD).2 h2
  have hN0 := hφ.isEManifold hD h0
  obtain ⟨P, hqP, _, hPG, hPm⟩ := exists_component (isSpacetime_iff_isMassManifold.1 hD) hφ.2 h3 (φ q)
  haveI := hD.isEManifold.locallyConnectedSpace
  have hPs := isSpacetime_open hD P
  have hPm' : IsCauchyMaximal (openCausality D P) {0} := by
    intro Y _ _ B' ψ hY _ hψ
    haveI := hψ.connectedSpace hY
    have h4 := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hPs hY).1 hψ
    rw [causalStr_opens] at h4
    exact hPm Y B' ψ (isSpacetime_iff_isMassManifold.1 hY).space h4
  have hqS : (⟨φ q, hqP⟩ : P) ∈ singType P 0 :=
    (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val P) P.isOpen.isOpenEmbedding_subtypeVal).1
      (mem_singType_image hφ.3 hφ.4 hq)
  obtain ⟨v, R, hR, W, F, hW, hFa, hFo, hFv⟩ := exists_chart_of_e0 hPs hPG (EGeZeroExtensions.isEManifold_opens hN0 P) hPm' hqS
  exact ⟨N, _, _, D, φ, hD, hφ, v, R, hR, W, Subtype.val ∘ F, hW, (isAEMorphism_opensSingular_val P).comp hFa,
    P.isOpen.isOpenEmbedding_subtypeVal.comp hFo, congrArg Subtype.val hFv⟩

/-- A chart `F` that sends the subset `K` of its domain in the image of an open embedding `φ` gives a chart into the source of `φ`. -/
theorem exists_restrict {X N : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {φ : X → N}
    (hφa : IsAEMorphism 𝐆 𝐗 φ) (hφo : IsOpenEmbedding φ) {Z : Opens Mod0} {F : Z → N} (hFa : IsAEMorphism 𝐆 𝐗 F) (hFo : IsOpenEmbedding F)
    {K : Set Mod0} (hK : K ⊆ Z) (hr : ∀ x : Z, (x : Mod0) ∈ K → F x ∈ range φ) :
    ∃ (Z' : Opens Mod0) (g : Z' → X), K ⊆ Z' ∧ IsAEMorphism 𝐆 𝐗 g ∧ IsOpenEmbedding g ∧
      ∀ (x : Mod0) (h : x ∈ Z') (h' : x ∈ Z), φ (g ⟨x, h⟩) = F ⟨x, h'⟩ := by
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Opens Mod0, ∀ x, x ∈ Z' ↔ ∃ h : x ∈ Z, F ⟨x, h⟩ ∈ range φ :=
    ⟨⟨Subtype.val '' (F ⁻¹' range φ), Z.isOpen.isOpenMap_subtype_val _ (hφo.isOpen_range.preimage hFo.continuous)⟩, fun x =>
      ⟨by rintro ⟨w, h1, rfl⟩; exact ⟨w.2, h1⟩, fun ⟨h, h1⟩ => ⟨⟨x, h⟩, h1, rfl⟩⟩⟩
  have hZZ : Z' ≤ Z := fun x hx => ((hZ' x).1 hx).1
  have hka : IsAEMorphism 𝐆 𝐗 (F ∘ fun x : Z' => (⟨x, hZZ x.2⟩ : Z)) := hFa.comp (isAEMorphism_opensInclusion hZZ)
  have hko : IsOpenEmbedding (F ∘ fun x : Z' => (⟨x, hZZ x.2⟩ : Z)) := hFo.comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion hZZ)
  obtain ⟨g, hga, hgk⟩ := EGeZeroExtensions.exists_factor hφo hφa hka (by rintro _ ⟨x, rfl⟩; exact ((hZ' x).1 x.2).2)
  exact ⟨Z', g, fun x hx => (hZ' x).2 ⟨hK hx, hr _ hx⟩, hga, IsOpenEmbedding.of_comp _ hφo (hgk ▸ hko), fun x h _ => congrFun hgk ⟨x, h⟩⟩

/-- `btzlem:tube` (`BTZ_1.tex:635–638`), in the stronger form with a chart around the whole spear: `M` an `𝔼_{≥0}`-manifold, massive lines included, globally hyperbolic and
Cauchy-maximal; for every BTZ point `p` there are a spear `J⁺((v, 0, 0)) ∩ {r ≤ R}` of `𝔼₀`, an open neighbourhood `W` of it, and an open embedding
`f : W → M` that is an a.e. `𝕄`-morphism with `f(v, 0, 0) = p`. -/
theorem exists_spear_chart (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : IsCauchyMaximal C {α | 0 ≤ α}) {p : M} (hp : p ∈ singType M 0) :
    ∃ (v R : ℝ) (hR : 0 < R) (W : Opens Mod0) (f : W → M) (hW : spear v R ⊆ W), IsAEMorphism 𝐆 𝐗 f ∧ IsOpenEmbedding f ∧
      f ⟨vertex v, hW (vertex_mem_spear hR.le le_rfl)⟩ = p := by
  haveI := hC.t2; haveI := hC.secondCountable
  haveI := (singularFlatAxioms hC).locallyCompact
  obtain ⟨S, hS, hpS⟩ := exists_cauchy_through hC hG p
  obtain ⟨U, hUo, hpU, hU⟩ := exists_open_type_zero hp
  obtain ⟨V', hV', hV'c, hV'U⟩ := exists_mem_nhds_isClosed_subset (hUo.mem_nhds hpU)
  obtain ⟨V, hVo, hpV, hVU⟩ : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U :=
    ⟨interior V', isOpen_interior, mem_interior_iff_mem_nhds.2 hV', (closure_minimal interior_subset hV'c).trans hV'U⟩
  obtain ⟨W, hW⟩ : ∃ W : Opens M, (W : Set M) = dom C S U := ⟨⟨_, isOpen_dom hC hG hS hUo⟩, rfl⟩
  have hpW : p ∈ W := by rw [← SetLike.mem_coe, hW]; exact mem_dom hC hG hS hpS hpU
  have hW' := isSpacetime_open hC W
  have hW0 := isEManifold_dom hC hS hU hW
  have hWG := globallyHyperbolic_open hC hG (W := W) (hW ▸ causallyConvexIn_dom)
  have hpS0 : (⟨p, hpW⟩ : W) ∈ singType W 0 :=
    (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal).1 hp
  -- a Cauchy extension of `D(S ∩ U)` with a spear, and a small spear in the image of `D(S ∩ U)`
  obtain ⟨N, _, _, D, φ, hD, hφ, v, R, hR, Z, F, hZ, hFa, hFo, hFv⟩ := exists_extension_chart hW' hWG hW0 hpS0
  haveI := hD.t2; haveI := hD.isEManifold.locallyConnectedSpace
  have hT := image_cauchy hW' hD hφ (isCauchySurface_dom hC hG hS hW)
  obtain ⟨R', hR', hRR', hsub⟩ := exists_spear_subset_dom hD hφ.2 hFa hFo hR hZ hT (O := φ '' (Subtype.val ⁻¹' V))
    (hφ.4.isOpenMap _ (hVo.preimage continuous_subtype_val)) (by rw [hFv]; exact mem_dom hD hφ.2 hT ⟨_, hpS, rfl⟩ ⟨_, hpV, rfl⟩)
  obtain ⟨Z', g, hZ', hga, hgo, hgv⟩ := exists_restrict hφ.3 hφ.4 hFa hFo
    (fun x hx => hZ ⟨hx.1, hx.2.trans hRR'⟩) fun x hx => mem_range_of_mem_dom hC hG hmax hS hVo hVU hW hD hφ (hsub ⟨x, hx, rfl⟩)
  refine ⟨v, R', hR', Z', Subtype.val ∘ g, hZ', (isAEMorphism_opensSingular_val W).comp hga, W.isOpen.isOpenEmbedding_subtypeVal.comp hgo, ?_⟩
  have h4 : φ (g ⟨vertex v, hZ' (vertex_mem_spear hR'.le le_rfl)⟩) = φ ⟨p, hpW⟩ := (hgv _ _ _).trans hFv
  exact congrArg Subtype.val (hφ.4.injective h4)

/-- `btzlem:tube` (`BTZ_1.tex:635–638`), for every `𝔼_{≥0}`-manifold `M`, massive particles and BTZ lines, connected or not: if `M` is globally hyperbolic
and Cauchy-maximal, then for any BTZ line `Δ` and any `p ∈ Δ` there is a spear neighbourhood around `Δ` of vertex `p`. -/
theorem btzlem_tube (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : IsCauchyMaximal C {α | 0 ≤ α}) {Δ : Set M} (hΔ : IsBTZLine Δ) {p : M}
    (hp : p ∈ Δ) : ∃ (R : ℝ) (U : Set M), IsSpearNbhd C Δ p R U := by
  obtain ⟨v, R, hR, W, f, hW, hfa, hfo, hfv⟩ := exists_spear_chart hC hG hmax (hΔ.subset hC.isEManifold hp)
  refine ⟨R, img f (spear v R), ?_⟩
  have h := isSpearNbhd_of_chart hC hG hfa hfo hR hW
  rwa [hfv, ← hΔ.eq_of_mem hp] at h

/-- The same for an `𝔼_A`-manifold that is Cauchy-maximal among the `𝔼_A`-manifolds, `A` a set of angles `≥ 0`: a Cauchy extension creates no type. -/
theorem btzlem_tube_of_types {A : Set ℝ} (hA : A ⊆ {α | 0 ≤ α}) (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic)
    (hmax : IsCauchyMaximal C A) {Δ : Set M} (hΔ : IsBTZLine Δ) {p : M} (hp : p ∈ Δ) : ∃ (R : ℝ) (U : Set M), IsSpearNbhd C Δ p R U :=
  btzlem_tube hC hG ((isCauchyMaximal_iff_of_subset hM hA).2 hmax) hΔ hp

/-- **An instance of all the hypotheses at once, with a massive line and a BTZ line in a connected manifold**: the maximal Cauchy extension of
lean-causal's `Causal.TwoLines`. So `btzlem_tube` gives spears in a manifold that is not an `𝔼₀`-manifold. -/
theorem exists_instance : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), ConnectedSpace M ∧
    IsSpacetime C ∧ C.GloballyHyperbolic ∧ IsCauchyMaximal C {α | 0 ≤ α} ∧ (∃ κ : ℝ, 0 < κ ∧ κ ≠ 2 * π ∧ (singType M κ).Nonempty) ∧
      ∃ (Δ : Set M) (p : M) (R : ℝ) (U : Set M), IsBTZLine Δ ∧ p ∈ Δ ∧ IsSpearNbhd C Δ p R U := by
  obtain ⟨X, _, s, B, hB, hBG, ⟨b, hb⟩, κ, hκ, hκ2, x, hx⟩ := Causal.TwoLines.exists_two_lines
  letI : SingularGXStructure 𝐆 𝐗 X := (strEquiv 𝐆 𝐗 X).symm s
  haveI := hB.connected
  have hBs : IsSpacetime B := isSpacetime_iff_isMassManifold.2 hB.manifold
  obtain ⟨M, _, s', C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} hB.manifold hBG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s'
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb B C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hBs hC).2 h2
  have hmax : IsCauchyMaximal C {α | 0 ≤ α} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).2 h3
  have hp : φ b ∈ singType M 0 := mem_singType_image hφ.3 hφ.4 (by rw [singType_eq_sing]; exact hb)
  have hΔ : IsBTZLine (connectedComponentIn (Sing 𝐆 𝐗 M) (φ b)) := ⟨_, hp, rfl⟩
  have hpΔ : φ b ∈ connectedComponentIn (Sing 𝐆 𝐗 M) (φ b) := mem_connectedComponentIn hp.1
  obtain ⟨R, U, hU⟩ := btzlem_tube hC hφ.2 hmax hΔ hpΔ
  exact ⟨M, _, _, C, hφ.connectedSpace hC, hC, hφ.2, hmax, ⟨κ, hκ, hκ2, _, mem_singType_image hφ.3 hφ.4 (by rw [singType_eq_sing]; exact hx)⟩,
    _, _, R, U, hΔ, hpΔ, hU⟩

end Main

end EGeZeroTube
end GX
