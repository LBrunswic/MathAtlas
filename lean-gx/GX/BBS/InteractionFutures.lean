import GX.BBS.InteractionClauseCompact
import GX.BBS.VertexOwnFutures
import GX.BBS.BigBangFuture

/-!
# BBS l.1040–1042 at every interaction of a singular AdS spacetime: the local future of `x` is `e(ℍ⁺_x)`, its local past `e(ℍ⁻_x)`

Target `T-bbs-interaction-futures` (research target, no ledger row is claimed). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1026–1042 (`sub.futpast`). 0 `sorry`, standard axioms only.

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a space-like singular line,
> or to go for a while along a time-like or a light-like singular line. (l.1032–1034)
>
> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to $M$, is the open
> domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in $e(\Sigma_{x})$ is $e(\HH^-_{x})$.
> (l.1040–1042)

At a point of a singular line this is `GX.SingularChartStructure.futIn_ball_eq_all`; here `x` is an interaction.

## Main declarations

* `GX.SingularChartStructure.IsCurveVSurf`: the curve of record of an arbitrary `M` (DEC-269 (c)), where the local model
  in which an interaction is read is the suspension of a singular HS-surface, as in the paper. `FutInSurf`, `PastInSurf`:
  the local futures and pasts in an open set. Every `IsCurveVSurf` is an `IsCurveV` (`IsCurveVSurf.isCurveV`).
* `GX.isCurveVSurf_iff_isOwnCurve`: in `e(Σ)`, `Σ` compact, the vertex on no singular line, these curves are the own
  curves of `GX.BBS.VertexOwnFutures`, for every `κ` and every relation invariant under `G_κ`. They may meet the
  singular rays.
* `GX.interaction_futures`, **the statement of the text**: `M` a singular AdS spacetime, `x` an interaction. A local model
  `e(Σ_x)` exists. In every local model `Σ_x` is compact and `x` is at the vertex, and in every ball `U_ε` contained in
  the model the local future of `x` is `e(ℍ⁺_x)` and its local past `e(ℍ⁻_x)`, singular points included.
* `GX.futInSurf_ball_eq`: the same in a given model, with the causal future and past too:
  `{x} ∪ e(ℍ^± ∪ ∂ℍ^±)`.
* `GX.SingularChartStructure.IsIso.isCurveVSurf`, `IsIso.isInteraction_iff`: an isomorphism carries the curves and the
  interactions. `GX.compactSpace_of_model`.
* `GX.instance_hypDouble_futures`: the double of a hyperbolic triangle, three singular points.

## The proof

Off the interactions the two notions have the same clauses, those of `GX.SingularChartStructure.IsCurve`: a singular line
is read in some local model in both. So no independence is to be proved along the singular rays, and only the vertex is left, which is
`GX.LiftedSingularHSStructure.ClauseIn.transfer`. Then the futures of the own curves are known
(`ownChronFuture_vertex`), the radial curves stay in the ball, and an isomorphism carries all this to `M`. `Σ_x` is
compact because `M` is a manifold, so locally compact.

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS spacetime (l.957–961) | ✓ `GX.IsSingularAdSSpacetime` |
| `x` an interaction (l.968–973) | ✓ `GX.SingularChartStructure.IsInteraction` |
| `Σ_x` homeomorphic to the sphere (l.964–965) | ✓ weakened: compact, and this is proved |
| causal curves through an interaction (l.1032–1034) | ⚠ reading: `IsCurveVSurf`, DEC-269 (c), DEC-396 and SCOPE (a) |
| « the local future of `x` » | ✓ in the balls `U_ε`, a basis of neighbourhoods of `x`, as at the points of a line (DEC-213) |
| `ℍ^±_x`, « time-like elements » (l.1039) | ✓ `hypPart`, singular points included |

## SCOPE (disclosed)

* **(a) The local models.** `GX.SingularChartStructure.VertexClause` lets the clause be read in the suspension of any lifted
  singular HS-structure `Σ'`; `VertexClauseSurf` asks that `Σ'` be a surface, as the paper's are (l.957–961, DEC-396).
  With surfaces, « some local model » and « every local model » are the same at an interaction (`ClauseIn.transfer`,
  `compactSpace_of_model`). For `𝒮 = ∅` the restriction changes nothing (`isCurveV_iff_isVCurve`). With singular points
  it is not proved in Lean that it changes nothing, so the theorem is not stated for `IsCurveV`; only `⊇` follows, by
  `IsCurveVSurf.isCurveV`. By hand the two notions agree in every singular AdS spacetime.
* **(b) Other neighbourhoods.** Nothing is claimed in a neighbourhood which is not a ball of a model.
* **(c)** `interaction_futures` is for `κ = −1`; the passage from `M` to the model (`mem_futInSurf_iff`) is for every `κ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped NNReal
open GX.LiftedSingularHSStructure

namespace GX

/-! ## 1. The curves of record with the local models of the paper -/

section Record

variable {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

namespace SingularChartStructure

/-- **The vertex clause, read in a local model of the paper**: `GX.SingularChartStructure.VertexClause`, where the model
is the suspension `e(Σ)` of a singular HS-surface, as in `bbsdef:singular_ads_spacetime_manifold`. -/
def VertexClauseSurf (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)),
    IsLiftedSingularHSSurface S B ∧ A.IsIso (B.kSuspStructure κ) φ ∧ φ (γ s) ∈ (Susp.O : Set (Susp S)) ∧
      B.ClauseIn κ φ R γ s

/-- **The curve of record, with the local models of the paper**: `GX.SingularChartStructure.IsCurve` (the regular points
and the singular lines), and at an interaction the vertex clause in the suspension of some singular HS-surface. -/
def IsCurveVSurf (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → M) : Prop :=
  A.IsCurve R γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, A.IsInteraction (γ s) → A.VertexClauseSurf R γ s

/-- **The local future of `x` in `U`** for these curves. -/
def FutInSurf (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, A.IsCurveVSurf R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = x ∧ γ 1 = y}

/-- **The local past of `x` in `U`** for these curves. -/
def PastInSurf (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, A.IsCurveVSurf R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = y ∧ γ 1 = x}

variable {A : SingularKStructure κ M} {A' : SingularKStructure κ N} {R : KAmb 2 → KAmb 2 → Prop}

theorem IsCurveVSurf.isCurveV {γ : ℝ → M} (h : A.IsCurveVSurf R γ) : A.IsCurveV R γ :=
  ⟨h.1, fun s hs hi => by
    obtain ⟨S, tS, B, φ, -, h1, h2, h3⟩ := h.2 s hs hi
    exact ⟨S, tS, B, φ, h1, h2, h3⟩⟩

/-- A singular-line point goes to a singular-line point. -/
theorem IsIso.isSingLinePoint {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso A' ψ) {x : M} (hx : x ∈ ψ.source)
    (h : A.IsSingLinePoint x) : A'.IsSingLinePoint (ψ x) := by
  obtain ⟨hs, L, tL, C, Δ, φ, h1, h2, h3⟩ := h
  refine ⟨(hψ.1 x hx).2 hs, L, tL, C, Δ, ψ.symm.trans φ, ?_, ?_, hψ.symm.trans h3⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨ψ.map_source hx, by rw [mem_preimage, ψ.left_inv hx]; exact h1⟩
  · show φ (ψ.symm (ψ x)) ∈ _
    rw [ψ.left_inv hx]; exact h2

/-- Interactions are kept by isomorphisms. -/
theorem IsIso.isInteraction_iff {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso A' ψ) {x : M} (hx : x ∈ ψ.source) :
    A'.IsInteraction (ψ x) ↔ A.IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff, SingularChartStructure.isInteraction_iff, hψ.1 x hx]
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, hψ.isSingLinePoint hx⟩
  have := hψ.symm.isSingLinePoint (ψ.map_source hx) h
  rwa [ψ.left_inv hx] at this

/-- **An isomorphism carries the curves of record.** -/
theorem IsIso.isCurveVSurf {ψ : OpenPartialHomeomorph M N} (hψ : A.IsIso A' ψ) (hR : IsKInvariant κ R) {γ : ℝ → M}
    (hγ : A.IsCurveVSurf R γ) (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ψ.source) : A'.IsCurveVSurf R (ψ ∘ γ) := by
  refine ⟨hψ.isCurve hR hγ.1 hS, fun s hs hi => ?_⟩
  obtain ⟨S, tS, B, φ, hB, hφ, hO, ε, hε, hsrc, hw⟩ := hγ.2 s hs ((hψ.isInteraction_iff (hS s hs)).1 hi)
  have e : ∀ t ∈ Icc (0 : ℝ) 1, (ψ.symm.trans φ) ((ψ ∘ γ) t) = φ (γ t) := fun t ht => by
    show φ (ψ.symm (ψ (γ t))) = _
    rw [ψ.left_inv (hS t ht)]
  refine ⟨S, tS, B, ψ.symm.trans φ, hB, hψ.symm.trans hφ, by rw [e s hs]; exact hO, ε, hε, fun t ht => ?_,
    fun s₁ h₁ s₂ h₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨ψ.map_source (hS t ht.2), ?_⟩
    rw [mem_preimage, Function.comp_apply, ψ.left_inv (hS t ht.2)]
    exact hsrc t ht
  · rw [e s₁ h₁.2] at hone hq₁
    rw [e s₂ h₂.2] at hone hq₂
    exact hw s₁ h₁ s₂ h₂ h12 hone q₁ q₂ hq₁ hq₂

end SingularChartStructure

end Record

/-! ## 2. In `e(Σ)` they are the own curves -/

section Own

variable {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop}

/-- **The curves of record of `e(Σ)` are its own curves**, `Σ` a compact lifted singular HS-surface whose vertex is not a
singular-line point (so an interaction), every `κ`, every relation invariant under `G_κ`; singular points are allowed,
and the curves may meet the singular rays. -/
theorem isCurveVSurf_iff_isOwnCurve [CompactSpace S] (hB : IsLiftedSingularHSSurface S B)
    (hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x) (hR : IsKInvariant κ R)
    {Γ : ℝ → Susp S} : (B.kSuspStructure κ).IsCurveVSurf R Γ ↔ B.IsOwnCurve κ R Γ := by
  constructor
  · intro h
    refine ⟨h.1.1, fun s hs => ⟨h.1.2.1 s hs, fun _ => h.1.2.2 s hs, fun hO => ?_⟩⟩
    obtain ⟨S', tS', B', φ, hB', hφ, hO', hcl⟩ :=
      h.2 s hs (SingularChartStructure.isInteraction_iff.2 ⟨Or.inl hO, hint _ hO⟩)
    obtain ⟨ε, hε, -, hw⟩ := ClauseIn.transfer hB hB' (φ := OpenPartialHomeomorph.refl _)
      (B.kSuspStructure κ).isIso_refl hφ hR h.1.1 hs (mem_univ _) hO hO' hcl
    exact ⟨ε, hε, hw⟩
  · intro h
    have hV := h.isCurveV hB hint
    refine ⟨hV.1, fun s hs hi => ?_⟩
    obtain ⟨hsing, hnl⟩ := SingularChartStructure.isInteraction_iff.1 hi
    have hO : Γ s ∈ (Susp.O : Set (Susp S)) := by
      by_contra hO
      obtain ⟨-, -, -, -, -, L, tL, C, Δ, -, -, -, hv⟩ := B.isSingLinePoint_of_notMem_O κ hB hsing hO
      exact hnl ⟨hsing, L, tL, C, Δ, hv⟩
    obtain ⟨ε, hε, hv⟩ := (h.2 s hs).2.2 hO
    exact ⟨S, inferInstance, B, OpenPartialHomeomorph.refl _, hB, (B.kSuspStructure κ).isIso_refl, hO, ε, hε,
      fun _ _ => mem_univ _, hv⟩

end Own

/-! ## 3. l.1040–1042 at an interaction of a singular AdS spacetime -/

section Main

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {S : Type} [TopologicalSpace S] {B : LiftedSingularHSStructure S}

/-- **A local model at a point of a locally compact space has a compact `Σ`.** -/
theorem compactSpace_of_model [LocallyCompactSpace M] {φ : OpenPartialHomeomorph M (Susp S)} {x : M}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp S))) : CompactSpace S := by
  obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (φ.open_source.mem_nhds hx)
  obtain ⟨δ, hδ, hδs⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 (φ.image_mem_nhds hx hK)
  have hT : IsCompact (φ '' K ∩ {y : Susp S | y.r = δ / 2}) :=
    (hKc.image_of_continuousOn (φ.continuousOn.mono hKs)).inter_right (isClosed_singleton.preimage Susp.continuous_r)
  have h1 : Susp.dir '' (φ '' K ∩ {y : Susp S | y.r = δ / 2}) = univ := eq_univ_of_forall fun σ =>
    ⟨Susp.mk (σ, δ / 2), ⟨hδs (show δ / 2 < δ from half_lt_self hδ), rfl⟩, Susp.dir_mk_of_pos (half_pos hδ)⟩
  refine ⟨h1 ▸ hT.image_of_continuousOn fun y hy => ?_⟩
  exact (Susp.continuousAt_dir (show 0 < y.r by
    rw [show y.r = δ / 2 from hy.2]; exact half_pos hδ)).continuousWithinAt

theorem IsTopologicalManifold.locallyCompact {n : ℕ} (h : IsTopologicalManifold n M) : LocallyCompactSpace M := by
  letI : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := univ, chartAt := fun x => (h.exists_chart x).choose
      mem_chart_source := fun x => (h.exists_chart x).choose_spec, chart_mem_atlas := fun _ => trivial }
  exact ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) M

/-- **The passage from `e(Σ_x)` to `M`** (every `κ`): in the ball `U_ε` of a local model at an interaction `x`, the
local futures of `x` in `M` are those of the vertex for the own curves of `e(Σ_x)` in the ball. -/
theorem mem_futInSurf_iff [CompactSpace S] {A : SingularKStructure κ M} (hB : IsLiftedSingularHSSurface S B)
    {φ : OpenPartialHomeomorph M (Susp S)} (hφ : A.IsIso (B.kSuspStructure κ) φ) {x : M} (hx : x ∈ φ.source)
    (hi : A.IsInteraction x) {ε : ℝ≥0} (hε : Susp.ball ε ⊆ φ.target) {R : KAmb 2 → KAmb 2 → Prop}
    (hR : IsKInvariant κ R) {a b : M} (ha : a ∈ φ.source) (hb : b ∈ φ.source) :
    (∃ γ, A.IsCurveVSurf R γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.source ∩ φ ⁻¹' Susp.ball ε) ∧ γ 0 = a ∧ γ 1 = b) ↔
      ∃ Γ, B.IsOwnCurve κ R Γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ Susp.ball ε) ∧ Γ 0 = φ a ∧ Γ 1 = φ b := by
  have hint : ∀ y ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint y := fun y hy => by
    rw [Susp.eq_of_mem_O hy (hi.map_mem_O hB hφ hx)]
    exact (SingularChartStructure.isInteraction_iff.1 ((hφ.isInteraction_iff hx).2 hi)).2
  constructor
  · rintro ⟨γ, hγ, hU, rfl, rfl⟩
    exact ⟨φ ∘ γ, (isCurveVSurf_iff_isOwnCurve hB hint hR).1 (hφ.isCurveVSurf hR hγ fun s hs => (hU s hs).1),
      fun s hs => (hU s hs).2, rfl, rfl⟩
  · rintro ⟨Γ, hΓ, hU, h0, h1⟩
    refine ⟨φ.symm ∘ Γ, hφ.symm.isCurveVSurf hR ((isCurveVSurf_iff_isOwnCurve hB hint hR).2 hΓ)
      (fun s hs => hε (hU s hs)), fun s hs => ⟨φ.map_target (hε (hU s hs)), ?_⟩, ?_, ?_⟩
    · show φ (φ.symm (Γ s)) ∈ (Susp.ball ε : Set (Susp S))
      rw [φ.right_inv (hε (hU s hs))]; exact hU s hs
    · rw [Function.comp_apply, h0, φ.left_inv ha]
    · rw [Function.comp_apply, h1, φ.left_inv hb]

omit [TopologicalSpace S] in
theorem rayCurve_mem_ball (b : Bool) (σ : S) {r ε : ℝ≥0} (h0 : 0 < r) (hr : r < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    rayCurve b σ (r : ℝ) s ∈ (Susp.ball ε : Set (Susp S)) := by
  refine lt_of_le_of_lt ?_ hr
  show Real.toNNReal _ ≤ r
  rw [← Real.toNNReal_coe (r := r)]
  refine Real.toNNReal_le_toNNReal ?_
  have h1 : (0 : ℝ) < r := NNReal.coe_pos.2 h0
  cases b <;> simp only [GammaLinkCircle.DevData.radPar, Bool.false_eq_true, if_false, if_true, Real.toNNReal_coe] <;>
    nlinarith [hs.1, hs.2]

/-- **l.1040–1042 at an interaction**, in a given local model (`κ = −1`): `x` an interaction of `M`, `e(Σ)` a local
model at `x`, `Σ` compact, `U_ε` the ball of radius `ε` of the model. The local future of `x` in `U_ε` is `e(ℍ⁺)`, its
local past `e(ℍ⁻)`, and the causal ones are `{x} ∪ e(ℍ^± ∪ ∂ℍ^±)`, singular points included. -/
theorem futInSurf_ball_eq [CompactSpace S] {A : SingularKStructure (-1) M} (hB : IsLiftedSingularHSSurface S B)
    {φ : OpenPartialHomeomorph M (Susp S)} (hφ : A.IsIso (B.kSuspStructure (-1)) φ) {x : M} (hx : x ∈ φ.source)
    (hi : A.IsInteraction x) {ε : ℝ≥0} (h0 : 0 < ε) (hε : Susp.ball ε ⊆ φ.target) :
    A.FutInSurf (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart true) ∩ Susp.ball ε) ∧
      A.PastInSurf (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart false) ∩ Susp.ball ε) ∧
      A.FutInSurf (KLe (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        insert x (φ.source ∩ φ ⁻¹' (suspCone (B.causPart true) ∩ Susp.ball ε)) ∧
      A.PastInSurf (KLe (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
        insert x (φ.source ∩ φ ⁻¹' (suspCone (B.causPart false) ∩ Susp.ball ε)) := by
  have hO := hi.map_mem_O hB hφ hx
  have e0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have e1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hlt := isKInvariant_klt (-1)
  have hle := isKInvariant_kle (-1)
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, (fun _ : ℝ => φ x) s ∈ (Susp.ball ε : Set (Susp S)) := fun _ _ =>
    Susp.O_subset_ball h0 hO
  have hinj : ∀ {y}, y ∈ φ.source → φ y ∈ (Susp.O : Set (Susp S)) → y = x := fun hy h =>
    φ.injOn hy hx (Susp.eq_of_mem_O h hO)
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro y ⟨γ, hγ, hU, h0', rfl⟩
    obtain ⟨Γ, h1, h2, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hlt hx (hU 1 e1).1).1 ⟨γ, hγ, hU, h0', rfl⟩
    refine ⟨(hU 1 e1).1, ?_, (hU 1 e1).2⟩
    rw [← ownChronFuture_vertex hB hO]; exact ⟨Γ, h1, h3, h4⟩
  · rintro y ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩
    have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
    exact (mem_futInSurf_iff hB hφ hx hi hε hlt hx hy).2 ⟨_, isOwnCurve_rayCurve_klt hB (b := true) hσ (NNReal.coe_pos.2 hr),
      fun s hs => rayCurve_mem_ball true σ hr hrε hs,
      Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hO, by simpa [he] using rayCurve_end true σ r⟩
  · rintro y ⟨γ, hγ, hU, rfl, h0'⟩
    obtain ⟨Γ, h1, h2, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hlt (hU 0 e0).1 hx).1 ⟨γ, hγ, hU, rfl, h0'⟩
    refine ⟨(hU 0 e0).1, ?_, (hU 0 e0).2⟩
    rw [← ownChronPast_vertex hB hO]; exact ⟨Γ, h1, h3, h4⟩
  · rintro y ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩
    have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
    exact (mem_futInSurf_iff hB hφ hx hi hε hlt hy hx).2 ⟨_, isOwnCurve_rayCurve_klt hB (b := false) hσ (NNReal.coe_pos.2 hr),
      fun s hs => rayCurve_mem_ball false σ hr hrε hs, by simpa [he] using rayCurve_end false σ r,
      Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hO⟩
  · rintro y ⟨γ, hγ, hU, h0', rfl⟩
    obtain ⟨Γ, h1, h2, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hle hx (hU 1 e1).1).1 ⟨γ, hγ, hU, h0', rfl⟩
    rcases ownCausalFuture_subset hB _ hO ⟨Γ, h1, h3, h4⟩ with h | h
    · exact Or.inl (hinj (hU 1 e1).1 h)
    · exact Or.inr ⟨(hU 1 e1).1, h, (hU 1 e1).2⟩
  · rintro y (rfl | ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩)
    · exact (mem_futInSurf_iff hB hφ hx hi hε hle hx hx).2 ⟨_, B.isOwnCurve_const _ (φ y), hconst, rfl, rfl⟩
    · have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
      exact (mem_futInSurf_iff hB hφ hx hi hε hle hx hy).2 ⟨_, isOwnCurve_rayCurve_kle hB (b := true) hσ (NNReal.coe_pos.2 hr),
        fun s hs => rayCurve_mem_ball true σ hr hrε hs,
        Susp.eq_of_mem_O (by simpa using rayCurve_start true σ (r : ℝ)) hO, by simpa [he] using rayCurve_end true σ r⟩
  · rintro y ⟨γ, hγ, hU, rfl, h0'⟩
    obtain ⟨Γ, h1, h2, h3, h4⟩ := (mem_futInSurf_iff hB hφ hx hi hε hle (hU 0 e0).1 hx).1 ⟨γ, hγ, hU, rfl, h0'⟩
    rcases ownCausalPast_subset hB _ hO ⟨Γ, h1, h3, h4⟩ with h | h
    · exact Or.inl (hinj (hU 0 e0).1 h)
    · exact Or.inr ⟨(hU 0 e0).1, h, (hU 0 e0).2⟩
  · rintro y (rfl | ⟨hy, ⟨⟨σ, r⟩, ⟨hσ, hr⟩, he⟩, hyε⟩)
    · exact (mem_futInSurf_iff hB hφ hx hi hε hle hx hx).2 ⟨_, B.isOwnCurve_const _ (φ y), hconst, rfl, rfl⟩
    · have hrε : r < ε := by have h' : φ y ∈ Susp.ball ε := hyε; rw [← he] at h'; exact h'
      exact (mem_futInSurf_iff hB hφ hx hi hε hle hy hx).2 ⟨_, isOwnCurve_rayCurve_kle hB (b := false) hσ (NNReal.coe_pos.2 hr),
        fun s hs => rayCurve_mem_ball false σ hr hrε hs, by simpa [he] using rayCurve_end false σ r,
        Susp.eq_of_mem_O (by simpa using rayCurve_start false σ (r : ℝ)) hO⟩

/-- **l.1040–1042 at every interaction of a singular AdS spacetime.** An interaction `x` has a local model `e(Σ_x)`,
`Σ_x` a compact singular HS-surface, `x` at the vertex; and in every such model, in every ball `U_ε` contained in it,
the local future of `x` is `e(ℍ⁺_x)` and its local past `e(ℍ⁻_x)`. -/
theorem interaction_futures {A : SingularKStructure (-1) M} (hM : IsSingularAdSSpacetime M A) {x : M}
    (hi : A.IsInteraction x) :
    (∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)),
      IsLiftedSingularHSSurface S B ∧ x ∈ φ.source ∧ A.IsIso (B.kSuspStructure (-1)) φ) ∧
    ∀ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (φ : OpenPartialHomeomorph M (Susp S)),
      IsLiftedSingularHSSurface S B → x ∈ φ.source → A.IsIso (B.kSuspStructure (-1)) φ →
        CompactSpace S ∧ φ x ∈ (Susp.O : Set (Susp S)) ∧ (∃ ε₀ : ℝ≥0, 0 < ε₀ ∧ Susp.ball ε₀ ⊆ φ.target) ∧
        ∀ ε : ℝ≥0, 0 < ε → Susp.ball ε ⊆ φ.target →
          A.FutInSurf (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
              φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart true) ∩ Susp.ball ε) ∧
            A.PastInSurf (KLt (-1)) (φ.source ∩ φ ⁻¹' Susp.ball ε) x =
              φ.source ∩ φ ⁻¹' (suspCone (B.toSingular.hypPart false) ∩ Susp.ball ε) := by
  haveI := hM.1.locallyCompact
  refine ⟨?_, fun S _ B φ hB hx hφ => ?_⟩
  · obtain ⟨S, tS, B, hB, φ, hx, hφ⟩ := hM.2 x hi.1
    exact ⟨S, tS, B, φ, hB, hx, hφ⟩
  · have hO := hi.map_mem_O hB hφ hx
    haveI := compactSpace_of_model hx hO
    obtain ⟨ε₀, h1, h2⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 (φ.open_target.mem_nhds (φ.map_source hx))
    refine ⟨inferInstance, hO, ⟨ε₀, h1, h2⟩, fun ε h0 hε => ?_⟩
    obtain ⟨k1, k2, -⟩ := futInSurf_ball_eq hB hφ hx hi h0 hε
    exact ⟨k1, k2⟩

end Main

/-! ## 4. An instance -/

/-- **Instance**: the double of a hyperbolic triangle, a sphere with three singular points of time-like type. In the
spacetime `e(Σ)` the vertex is an interaction, and its future for the curves of record is everything but itself, the
singular rays included. -/
theorem instance_hypDouble_futures (t : HypTriangle) :
    ∃ B : LiftedSingularHSStructure t.HypDouble, IsLiftedSingularHSSurface t.HypDouble B ∧
      B.sing = range t.vertex ∧ Function.Injective t.vertex ∧
      IsSingularAdSSpacetime (Susp t.HypDouble) (B.kSuspStructure (-1)) ∧
      ∀ x ∈ (Susp.O : Set (Susp t.HypDouble)), (B.kSuspStructure (-1)).IsInteraction x ∧
        (B.kSuspStructure (-1)).FutInSurf (KLt (-1)) univ x = {x}ᶜ := by
  obtain ⟨-, ⟨f⟩, hbb, -, hinj, hsing, B, hBA, hB, hsp, hx⟩ := BigBangFuture.instance_hypDouble t
  haveI : CompactSpace t.HypDouble := f.symm.compactSpace
  have hi : ∀ x ∈ (Susp.O : Set (Susp t.HypDouble)), (B.kSuspStructure (-1)).IsInteraction x := fun x h =>
    BigBangFuture.isInteraction_vertex hB (b := true) (hBA ▸ hbb) h
  refine ⟨B, hB, by rw [← hsing, ← hBA]; rfl, hinj, hsp, fun x h => ⟨hi x h, ?_⟩⟩
  rw [← (hx x h).2]
  ext y
  simp only [SingularChartStructure.FutInSurf, ownChronFuture, mem_setOf_eq, mem_univ, implies_true, true_and,
    isCurveVSurf_iff_isOwnCurve hB (fun z hz => (SingularChartStructure.isInteraction_iff.1 (hi z hz)).2)
      (isKInvariant_klt (-1))]

end GX
