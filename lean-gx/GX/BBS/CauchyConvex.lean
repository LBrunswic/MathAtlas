import GX.BBS.CauchyEmbedding
import GX.BBS.GHNonGH
import GX.BTZ.CBG

/-!
# BBS § 6.5, the image of a Cauchy embedding is causally convex; the chain Causality of every singular κ-structure is causally arc-connected

Target `T-bbs-s6-causalconvex` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-273 (b), DEC-274 (a);
`papers/bbs/NOTES-3+1.md` N17 § 1). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.2620–2633.
Imports the strict `GX.BBS.CauchyEmbedding`, `GX.BBS.GHNonGH` and `GX.BTZ.CBG` (lean-causal's
`Causal.CBG.CausalConvex` and `Causal.CurvesExtendSecondCountable` through the last; DEC-33: no
`Causal.*` import). 0 `sorry`, standard axioms only.

* **`bbslem:causalconvex`** — `colI_v1.tex:2620` — in the ruled reading DEC-274 (a) (the target
  second countable and its Causality causal, as hypotheses; the Cauchy embedding of record
  DEC-273 (b)): `GX.SingularChartStructure.IsCauchyEmbeddingFor.causallyConvexIn_range`
  (lean-causal's form, `D.CausallyConvexIn (range i) ⊤`, every κ) and the printed form, « any
  causal curve in `M'` admitting extremities in `i(M)` lies inside `i(M)` »:
  `…IsCauchyEmbeddingFor.mem_range_of_isCurve` (a causal curve of record of `N`, FutPast's
  `B.IsCurve (KLe κ)`), `…mem_range_of_isCurve_past` (a past-directed one), and
  `…mem_range_of_causalCurveOn` (a lean-causal causal curve of `D`); for the printed class of
  targets (`particleTargets`, Hausdorff automatically) `…causallyConvexIn_range_of_particleTargets`.

> Let $i: M \to M'$ be a Cauchy embedding into a singular AdS spacetime. Then, the image of $i$ is
> causally convex, i.e. any causal curve in $M'$ admitting extremities in $i(M)$ lies inside
> $i(M)$. (l.2622–2624)
>
> Let $l$ be a causal segment in $M'$ with extremities in $i(M)$. We extend it as an inextendible
> causal curve $\hat{l}$. Let $l'$ be a connected component of $\hat{l} \cap i(M)$: it is an
> inextendible causal curve inside $i(M)$. Thus, its intersection with $i(S)$ is non-empty. But
> $\hat{l} \cap i(S)$ contains at most one point: it follows that $\hat{l} \cap i(M)$ admits only
> one connected component, which contains $l$. (l.2628–2632)

## Main declarations

* § 1 **The chain Causality of every singular κ-structure is causally arc-connected**
  (`GX.SingularChartStructure.causallyArcConnected`: every Causality `C` with
  `C.toPrecausality = A.precausality`, every κ): a chain of FutPast curves inside `U` is a
  lean-causal causal (chronal) curve of `U` (`IsCurve.curveOn_Icc`, concatenated by
  `Causal.CurveOn.exists_concat`; the general step `GX.exists_curveOn_of_transGen_curveJoin`).
* § 2 the lemma, as above; it is lean-causal's convexity of a Cauchy inclusion
  (`Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn`, with the curves extending on a T1
  second countable space, `Causal.Causality.curvesExtendOn_of_t1_secondCountable`) applied to the
  open image `range i` (`IsIsometricEmbedding.rangeOpens`), whose Cauchy surface `i(S)` is transported along the abstract
  `𝕄≥0`-morphism `i` (`Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff`); the printed form from
  the diamond, a curve of record relating its ends to each of its points (`le_of_reflTransGen`).
* § 3 instance: the identity of the flat sheet marked by `t = 0`
  (`GX.sheetStructure_causalconvex_instance`: every hypothesis met, `𝕄` second countable and
  Hausdorff, `Causal.minkowski 2` causal).

## Hypothesis checklist

| BBS | here |
|---|---|
| `i : M → M'` a Cauchy embedding (l.2622) | ✓ `A.IsCauchyEmbeddingFor B C D i S` (DEC-273 (b)) |
| « into a singular AdS spacetime » | ⚠ weakened: every κ, every singular κ-structure (DEC-214); the printed class `particleTargets` at κ = −1 in `…_of_particleTargets` |
| `M'` Hausdorff | ✓ carried as `[T2Space N]` (automatic in the printed class, `particleTargets_t2Space`) |
| `M'` second countable | ⚠ strengthened, DEC-274 (a): `[SecondCountableTopology N]` (`IsTopologicalManifold` carries no countability); it discharges the extension of causal curves the proof uses (« We extend it as an inextendible causal curve », l.2629; DEC-190) |
| `M'` causal | ⚠ strengthened, DEC-274 (a): `D.IsCausal`, a hypothesis of lean-causal's convexity lemma (its antisymmetry on `⊤`), not a step of the paper's proof, whose « $\hat{l} \cap i(S)$ contains at most one point » is the Cauchy property of `i(S)`; the paper's smooth globally hyperbolic setting gives it implicitly |
| « causal curve in $M'$ » | ✓ FutPast's curve of record `B.IsCurve (KLe κ)`, future or past directed, and lean-causal's `D.CausalCurveOn` |
| « causally convex » | ✓ lean-causal's `CausallyConvexIn (range i) ⊤` (every diamond `J(p, q)`, `p, q ∈ i(M)`, inside `i(M)`), stronger than the curve form |

## SCOPE (disclosed)

* The proof is lean-causal's, not the paper's connected-component argument; the two hypotheses
  of DEC-274 (a) are those of the lean-causal lemma. Without second countability the lemma holds
  under `D.CurvesExtendOn ⊤` (`Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn`), which is
  not restated here.
* The two generic lean-causal lemmas (`causallyConvexIn_of_isCauchySurfaceOn`,
  `curvesExtendOn_of_t1_secondCountable`) are reached through `import GX.BTZ.CBG`, i.e. through the
  BTZ/E0 layer (a third witness of the import-tier edge BBS → Lorentzian). The cleaner path, on the
  worklist, is a thin bridge under `GX/Lorentz/` importing `Causal.CBG.CausalConvex` and
  `Causal.CurvesExtendSecondCountable`, the import then switched to it.
* Non-vacuity at κ = 0 only (the flat sheet's identity Cauchy embedding); a proper image waits on
  the restriction of a structure to an open set (T-bbs-s6-restrict, DEC-274 (b)).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Relation Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Causal arc-connectedness of the chain Causality -/

/-- **A chain of curves is a lean-causal curve**: if every `Γ`-curve joining `x` to `y` inside the
open `U` is a `Causal.CurveOn r U` over `[0, 1]` (for a relation family `r`), then so is every chain
of them, reparametrised to `[0, 1]` (`Causal.CurveOn.exists_concat`). -/
theorem exists_curveOn_of_transGen_curveJoin {M : Type*} [TopologicalSpace M]
    {r : TopologicalSpace.Opens M → M → M → Prop} (hr : Causal.IsRelFamily r)
    {Γ : (ℝ → M) → Prop} {U : TopologicalSpace.Opens M}
    (hΓ : ∀ γ, Γ γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) → Causal.CurveOn r U γ 0 1)
    {x y : M} (h : TransGen (CurveJoin Γ U) x y) :
    ∃ c, Causal.CurveOn r U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  induction h with
  | single hab =>
    obtain ⟨γ, hγ, hγU, rfl, rfl⟩ := hab
    exact ⟨γ, hΓ γ hγ hγU, rfl, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨c₁, hc₁, rfl, hc₁1⟩ := ih
    obtain ⟨γ, hγ, hγU, hγ0, rfl⟩ := hbc
    obtain ⟨c, hc, hc0, hc1⟩ :=
      Causal.CurveOn.exists_concat hr hc₁ (hΓ γ hγ hγU) (hc₁1.trans hγ0.symm)
    exact ⟨c, hc, hc0, hc1⟩

namespace SingularChartStructure

universe u v

variable {κ : ℝ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- **The chain Causality of a singular κ-structure is causally arc-connected**
(`def:causal_arc_connectedness`): for every Causality `C` extending `A.precausality`, `≤_U` and
`≪_U` are realised by lean-causal causal and chronal curves of `U`, every open `U`, every κ. -/
theorem causallyArcConnected {A : SingularKStructure κ M} {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) : C.CausallyArcConnected := by
  have hle : C.le = fun (V : TopologicalSpace.Opens M) =>
      TransGen (CurveJoin (A.IsCurve (KLe κ)) (V : Set M)) := by
    funext V x y; exact propext (le_iff_of_toPrecausality hC V x y)
  have hlt : C.lt = fun (V : TopologicalSpace.Opens M) =>
      TransGen (CurveJoin (A.IsCurve (KLt κ)) (V : Set M)) := by
    funext V x y; exact propext (lt_iff_of_toPrecausality hC V x y)
  rw [Causal.Causality.CausallyArcConnected, Causal.Causality.causallyArcConnectedOn_iff]
  intro U _ p q
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine exists_curveOn_of_transGen_curveJoin C.isRelFamily_le
      (fun γ hγ hγU => ?_) ((le_iff_of_toPrecausality hC U p q).1 h)
    rw [hle]; exact hγ.curveOn_Icc le_rfl le_rfl hγU
  · refine exists_curveOn_of_transGen_curveJoin C.isRelFamily_lt
      (fun γ hγ hγU => ?_) ((lt_iff_of_toPrecausality hC U p q).1 h)
    rw [hlt]; exact hγ.curveOn_Icc le_rfl le_rfl hγU

/-! ## 2. The image of a Cauchy embedding is causally convex -/

variable {A : SingularKStructure κ M} {B : SingularKStructure κ N}
  {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}

/-- A reflexive chain of causal curves of record of `N` relates its ends in every Causality
extending `B.precausality`. -/
theorem le_of_reflTransGen (hD : D.toPrecausality = B.precausality) {x y : N}
    (h : ReflTransGen (CurveJoin (B.IsCurve (KLe κ)) univ) x y) : D.le ⊤ x y := by
  rcases h.cases_head with rfl | ⟨z, hz, hzy⟩
  · exact D.le_refl (show x ∈ (⊤ : TopologicalSpace.Opens N) from trivial)
  · exact (le_iff_of_toPrecausality hD ⊤ x y).2 (TransGen.head' hz hzy)

/-- The image of an isometric embedding, as an open set. -/
def IsIsometricEmbedding.rangeOpens (h : A.IsIsometricEmbedding B i) :
    TopologicalSpace.Opens N :=
  ⟨range i, h.isOpenEmbedding.isOpen_range⟩

/-- **`bbslem:causalconvex`, lean-causal's form** (l.2622–2624; DEC-274 (a)): the image of a Cauchy
embedding is causally convex in `N` (`D.CausallyConvexIn (range i) ⊤`), for `N` Hausdorff and
second countable and `D` causal. -/
theorem IsCauchyEmbeddingFor.causallyConvexIn_range [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) :
    D.CausallyConvexIn (range i) ⊤ := by
  obtain ⟨hiso, hCS, hDS⟩ := h
  have he : Causal.IsEMorphism C D i := hiso.isEMorphism hCS.1 hDS.1
  have hinj := hiso.injective
  have hW : (hiso.rangeOpens : Set N) = i '' ((⊤ : TopologicalSpace.Opens M) : Set M) := by
    simp [IsIsometricEmbedding.rangeOpens]
  have hSW : D.IsCauchySurfaceOn hiso.rangeOpens (i '' S) :=
    (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff he (fun _ _ _ _ hxy => hinj hxy) le_rfl hW
      (fun _ _ => trivial)).1 hCS.2.2.2.2.2
  exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn (C := D) (A := hiso.rangeOpens)
    hD (causallyArcConnected hDS.1) (Causal.Causality.curvesExtendOn_of_t1_secondCountable D ⊤)
    le_top (image_subset_range i S) hSW hDS.2.2.2.2.2

/-- **`bbslem:causalconvex`, the printed form** (l.2623–2624): a causal curve of record of `N`
(FutPast's `B.IsCurve (KLe κ)`) with ends in `i(M)` lies inside `i(M)`. -/
theorem IsCauchyEmbeddingFor.mem_range_of_isCurve [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) {γ : ℝ → N}
    (hγ : B.IsCurve (KLe κ) γ) (h0 : γ 0 ∈ range i) (h1 : γ 1 ∈ range i) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range i := by
  intro s hs
  have hu : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (univ : Set N) := fun _ _ => trivial
  have hDB := h.2.2.1
  exact (h.causallyConvexIn_range hD).2 _ h0 _ h1
    ⟨⟨γ 1, rfl, le_of_reflTransGen hDB (hγ.reflTransGen_one hu hs)⟩,
      ⟨γ 0, rfl, le_of_reflTransGen hDB (hγ.reflTransGen_zero hu hs)⟩⟩

/-- **The printed form, past-directed**: a past-directed causal curve of record (`γ ∘ (1 - ·)` is
future-directed) with ends in `i(M)` lies inside `i(M)`. -/
theorem IsCauchyEmbeddingFor.mem_range_of_isCurve_past [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) {γ : ℝ → N}
    (hγ : B.IsCurve (KLe κ) (fun t => γ (1 - t))) (h0 : γ 0 ∈ range i) (h1 : γ 1 ∈ range i) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ range i := by
  intro s hs
  have h' := h.mem_range_of_isCurve hD hγ (by simpa using h1) (by simpa using h0) (1 - s)
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simpa using h'

/-- **The printed form for lean-causal's causal curves**: a causal curve of `D` over `[a, b]` with
ends in `i(M)` lies inside `i(M)`. -/
theorem IsCauchyEmbeddingFor.mem_range_of_causalCurveOn [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) {c : ℝ → N} {a b : ℝ}
    (hc : D.CausalCurveOn ⊤ c a b) (ha : c a ∈ range i) (hb : c b ∈ range i) :
    ∀ t ∈ Icc a b, c t ∈ range i := by
  intro t ht
  exact (h.causallyConvexIn_range hD).2 _ ha _ hb
    ⟨⟨c b, rfl, hc.le_of_le ht.1 ht.2 le_rfl⟩, ⟨c a, rfl, hc.le_of_le le_rfl ht.1 ht.2⟩⟩

end SingularChartStructure

/-- **`bbslem:causalconvex` for the printed class of targets** (κ = −1, a singular AdS spacetime
whose singular points are time-like lines, `particleTargets`; Hausdorff automatically): the image
of a Cauchy embedding into a second countable member with a causal Causality is causally convex. -/
theorem SingularChartStructure.IsCauchyEmbeddingFor.causallyConvexIn_range_of_particleTargets
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [SecondCountableTopology N]
    {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N} {C : Causal.Causality M}
    {D : Causal.Causality N} {i : M → N} {S : Set M}
    (hP : SingularChartStructure.particleTargets N B D) (h : A.IsCauchyEmbeddingFor B C D i S)
    (hD : D.IsCausal) : D.CausallyConvexIn (range i) ⊤ := by
  haveI := particleTargets_t2Space hP
  exact h.causallyConvexIn_range hD

/-! ## 3. Instance -/

open SingularChartStructure in
/-- **Instance of every hypothesis of `bbslem:causalconvex`**: the identity Cauchy embedding of the
flat sheet marked by `t = 0`, into `𝕄` (second countable, Hausdorff) with `sheetCausality =
Causal.minkowski 2` causal; its image is causally convex. -/
theorem sheetStructure_causalconvex_instance :
    sheetStructure.IsCauchyEmbeddingFor sheetStructure sheetCausality sheetCausality
        (id : 𝕄 → 𝕄) {p : 𝕄 | p.1 = 0} ∧
      SecondCountableTopology 𝕄 ∧ T2Space 𝕄 ∧ sheetCausality.IsCausal ∧
      sheetCausality.CausallyConvexIn (range (id : 𝕄 → 𝕄)) ⊤ := by
  have hcaus : sheetCausality.IsCausal := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_isCausal
  exact ⟨sheetStructure_isCauchyEmbeddingFor_id, inferInstance, inferInstance, hcaus,
    sheetStructure_isCauchyEmbeddingFor_id.causallyConvexIn_range hcaus⟩

end GX
