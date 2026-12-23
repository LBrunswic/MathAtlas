import GX.BBS.CTCOnlyIf

/-!
# BBS § 3.6 at interactions: the vertex clause of a causal curve (DEC-269 (c)); in `e(Σ)` the local future and past of the vertex are `e(ℍ^±(Σ))`, and no closed causal curve passes through the vertex

Target `T-bbs-interaction-clause` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-269 (c), the
reading of `papers/bbs/NOTES-3+1.md` N13 § 3.4). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.1026–1042 and l.1066–1101. A research target (no ledger row is marked here). Imports the strict
`GX.BBS.CTCOnlyIf` (and through it `FutPast`, `CTCVertex`, `CausalFutPast`).

* `sub.futpast` l.1032–1033 — the curve notion of record at an interaction, DEC-269 (c):
  `GX.SingularChartStructure.IsCurveV` (FutPast's `IsCurve` plus the vertex clause
  `GX.SingularChartStructure.VertexClause` at every interaction parameter).
* `sub.futpast` l.1040–1042 at an interaction — in the local model `e(Σ)` itself, every lifted
  singular HS-structure `Σ`, `κ = −1`, for the model's own curves (the vertex read through
  `p₀ = kBase`, the singular set met only at the vertex):
  `GX.LiftedSingularHSStructure.vChronFuture_vertex`, `…vChronPast_vertex`.
* `bbslem:CTC` — `colI_v1.tex:1066` — its vertex half of « only if », every `κ`:
  `GX.LiftedSingularHSStructure.not_isClosedVCurve_vertex` (no closed causal curve of `e(Σ)`
  through the vertex), `…bbslem_CTC_onlyIf_vertex` (a closed causal curve of `e(Σ)` meeting the
  singular set at most at the vertex projects to one of `Σ ∖ 𝒮`).

> Hence, we can extend the notion of causal curves, allowing them to cross an interaction or a
> space-like singular line, or to go for a while along a time-like or a light-like singular line.
> (l.1032–1034)
>
> It is easy to see that the local future of $x$ in $e(\Sigma_{x})$, which is locally isometric to
> $M$, is the open domain $e(\HH^+_{x}) \subset e(\Sigma_{x})$. Similarly, the past of $x$ in
> $e(\Sigma_{x})$ is $e(\HH^-_{x})$. (l.1040–1042)
>
> As we have already observed, the future of $\bar{p}$ is the suspension $e(\HH^+_{\bar{p}})$.
> [...] any future oriented time-like line entering in the future of $\bar{p}$ remains trapped
> therein and cannot escape anymore: such a curve cannot be part of a CCC. (l.1075–1079)

## Main declarations

* **The curve of record at an interaction** (§ 1, every `κ`, every singular κ-structure `A`):
  the developed values `GX.LiftedSingularHSStructure.IsVDevVal` of a point of `e(Σ)` (the vertex
  goes to `p₀ = kBase`, a regular point to its cone-chart values); the vertex clause
  `GX.SingularChartStructure.VertexClause A R γ s` (in **some** local model `e(Σ)` through an
  isomorphism `φ` with `φ (γ s)` the vertex, every pair of parameters near `s` with one end at the
  vertex is `R`-related through the developed values); `GX.SingularChartStructure.IsCurveV`,
  `chronFutureV`, `chronPastV`, `causalFutureV`, `causalPastV`, `IsClosedCurveV`.
  **Relation to FutPast's `IsCurve`** (the former reading, continuity only at an interaction,
  DEC-255 (a)): `GX.SingularChartStructure.IsCurveV.isCurve` (every `IsCurveV` is an `IsCurve`),
  `GX.SingularChartStructure.isCurveV_iff_of_not_interaction` (equal on curves meeting no
  interaction), `chronFutureV_subset` etc.
* **One clause scheme** (§ 2): `GX.GammaLinkCircle.DevData.vClause_of_lineClause` — at the vertex
  of `e(𝔢(L))` FutPast's `LineClause` (through `lineVal`, value `kBase` at the vertex) contains
  the vertex clause.
* **The model's own curves** (§ 3): `GX.LiftedSingularHSStructure.IsVCurve` (regular clause,
  the vertex clause read in `e(Σ)` itself, no singular point but the vertex), `vChronFuture`,
  `vChronPast`, `IsClosedVCurve`; `GX.LiftedSingularHSStructure.hypRegion` (`ℍ^±(Σ) ∖ 𝒮`).
* **l.1040–1042 at the vertex of `e(Σ)`** (§ 4, `κ = −1`): `vChronFuture_vertex`,
  `vChronPast_vertex` — `⊆` by the clause at the start and the barrier lemma along the curve,
  `⊇` by the radial curves (`klt_radial`).
* **The vertex half of `bbslem:CTC`** (§ 5, every `κ`): the trapping lemma
  `GX.LiftedSingularHSStructure.trap_forward` (a causal curve, from the vertex or from the closed
  future cone, stays in the closed future cone), `not_isClosedVCurve_vertex`,
  `bbslem_CTC_onlyIf_vertex`.
* **Transport to the curve of record** (§ 6): `GX.LiftedSingularHSStructure.isCurveV_of_isVCurve`
  (when the vertex of `e(Σ)` is not a singular-line point, the model's curves are curves of
  record of `e(Σ)` as a singular κ-structure); `not_isSingLinePoint_vertex` and
  `isInteraction_vertex` (`𝒮 = ∅`: the vertex is an interaction); `suspCone_subset_chronFutureV`.
* **Tools** (§ 4–5): `GX.isFutureCausal_of_kle_kBase_kStraight`,
  `GX.isFutureCausal_neg_of_kle_kStraight_kBase` (every `κ`: a `KLe` chord from (to) `p₀` ends
  in the closed future (past) cone), `GX.eq_zero_of_isFutureCausal_neg`,
  `LiftedSingularHSStructure.exists_read_of_regClause`, `…exists_kLin_cone`, `…IsFutV`,
  `…isFutV_iff`, `…isFutV_step`, `…isFutV_start`.
* **Instances** (§ 7): `GX.exists_hs2_vertex_clause` (`e(HS²)`: the vertex is an interaction,
  `[pole, 1]` is in `chronFutureV` of the vertex through a curve of record, and the model
  future is `e(ℍ⁺)`); `GX.exists_hs2_crossing` (a curve of record crossing the vertex at the
  interior parameter `1/2`, from `e(ℍ⁻)` to `e(ℍ⁺)`, the clause witnessed). Both are degenerate
  in paper terms: the vertex of `e(HS²)` is an interaction only because `kSuspStructure` declares
  it singular; for the paper it is regular (l.1028–1030). No instance at a vertex singular in the
  paper is built here (it needs a `Σ` whose vertex is not a line point with `𝒮 ≠ ∅`). For `Σ` a lifted singular
  HS-surface that is a Big Bang or a Big Crunch the vertex is an interaction, `κ = −1`
  (`GX.BigBangFuture.isInteraction_vertex`), and the curves of record from it reach every point of `e(Σ)` in a Big Bang
  (`GX.BigBangFuture.exists_isCurveV`; an instance with three singular points: `GX.BigBangFuture.instance_hypDouble`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « extend the notion of causal curves » across an interaction (l.1032–1033) | ⚠ definitional choice of record, DEC-269 (c): the vertex clause, SCOPE (a) |
| `x` an interaction, `e(Σ_x)` its local model (l.1028–1029), in the definitions | ⚠ reading: the witness class of `VertexClause` is any lifted singular HS-structure (existential, the most inclusive: a weaker clause, more curves), SCOPE (a), (c) |
| `Σ_x` a singular HS-surface, in the theorems on `e(Σ)` | ⚠ weakened: any lifted singular HS-structure `B` (no surface hypothesis used), every `κ` for § 5, `κ = −1` for § 4 |
| `ℍ^±_x`, « future (resp. past) time-like elements of `Σ_x` » (l.1039) | ⚠ `hypRegion`: the regular ones, `ℍ^± ∖ 𝒮` (the curves of § 4 avoid the rays over `𝒮`): SCOPE (b) |
| « the local future of `x` in `e(Σ_x)` » (l.1040) | ⚠ computed for the model's own curves (`IsVCurve`), singular set met only at the vertex: SCOPE (b), (c) |
| « trapped therein » (l.1076–1078) | ✓ `trap_forward`, from the vertex (the clause) and from the closed cone (`eventually_kle_future`) |

## SCOPE (disclosed)

* **(a) The reading** (DEC-269 (c), delegated, recommended by N13 § 3.4). « Cross an interaction »
  is read as crossing from the past cone of the vertex to its future cone: at a parameter `s`
  where `γ s` is an interaction, in **some** local model `e(Σ)` (`φ (γ s)` the vertex), the pairs
  `s₁ < s₂` near `s` with one end at the vertex are `R`-related, the vertex developed to `p₀`, the
  other end through a cone chart (a point on a ray over `𝒮` has no developed value here: such pairs
  are not constrained by this clause, only by the clause at their own parameter). The former
  reading, FutPast's `IsCurve` (continuity only at an interaction), is the more inclusive class
  and is kept: `IsCurveV.isCurve`. At a singular-line point the curve is FutPast's.
* **(b) The rays over `𝒮`.** § 4 and § 5 are proved for the curves of `e(Σ)` meeting the singular
  set at most at the vertex (all of them when `𝒮 = ∅`); `ℍ^±` is taken
  regular accordingly. With the rays `e(s)`, `s ∈ 𝒮`, allowed, for `Σ` a lifted singular HS-surface:
  `GX.BBS.VertexOwnFutures` (`ownChronFuture_vertex`, `ownChronPast_vertex`, `κ = −1`;
  `IsClosedOwnCurve.notMem_causHull`, every `κ`).
* **(c) Germ independence at an interaction.** § 4 is for the model's own clause (`IsVCurve`, the
  vertex read in `e(Σ)` itself), as FutPast's `chronFuture_vertex` was for `DevData.IsCurve`. The
  curve of record reads the vertex in *some* local model: `⊇` transports
  (`suspCone_subset_chronFutureV`), `⊆` needs that a germ isomorphism of `e(Σ)` at its vertex onto
  any local model `e(Σ′)` at its vertex develops the vertex to `p₀` in both (for `Σ = 𝔢(L)` this is
  `vertex_germ_rigidity_all`; for a general `Σ` it is not proved): the statement is the scaffold
  module `GXScaffold.BBS.InteractionClauseOpen`, with its tagged `sorry`. This file is sorry-free.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The vertex clause and the curve of record at an interaction -/

section Record

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **The developed values of a point of `e(Σ)` for the vertex clause**: the vertex goes to
`p₀ = kBase` (every cone chart change `diag(1, g)` fixes it), a regular point to its values in the
cone charts; a point of a ray over `𝒮` has none. -/
def IsVDevVal (κ : ℝ) (z : Susp S) (q : KAmb 2) : Prop :=
  (z ∉ (B.kSuspStructure κ).sing ∧ ∃ a ∈ B.atlas, z ∈ (a.kConeChart κ).source ∧
      q = (a.kConeChart κ z : KAmb 2)) ∨
    (z ∈ (Susp.O : Set (Susp S)) ∧ q = kBase 2)

/-- **The vertex clause in the model `e(Σ)`** at a parameter `s`: near `s`, every pair of
parameters `s₁ < s₂` one of which is at the vertex is `R`-related through the developed values. -/
def VClause (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → Susp S) (s : ℝ) : Prop :=
  ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
    (γ s₁ ∈ (Susp.O : Set (Susp S)) ∨ γ s₂ ∈ (Susp.O : Set (Susp S))) →
    ∀ q₁ q₂, B.IsVDevVal κ (γ s₁) q₁ → B.IsVDevVal κ (γ s₂) q₂ → R q₁ q₂

end LiftedSingularHSStructure

/-- **The vertex clause** (DEC-269 (c); NOTES-3+1 N13 § 3.4) at a parameter `s` of a curve of a
singular κ-spacetime: in **some** local model `e(Σ)`, through an isomorphism `φ` sending `γ s` to
the vertex, every pair of parameters `s₁ < s₂` near `s` one of which is sent to the vertex is
`R`-related, the vertex developed to `p₀` (`LiftedSingularHSStructure.IsVDevVal`). -/
def SingularChartStructure.VertexClause (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop)
    (γ : ℝ → M) (s : ℝ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S)
    (φ : OpenPartialHomeomorph M (Susp S)),
    A.IsIso (B.kSuspStructure κ) φ ∧ φ (γ s) ∈ (Susp.O : Set (Susp S)) ∧ ∃ ε > 0,
      (∀ s₁ ∈ parWin s ε, γ s₁ ∈ φ.source) ∧
      ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
        (φ (γ s₁) ∈ (Susp.O : Set (Susp S)) ∨ φ (γ s₂) ∈ (Susp.O : Set (Susp S))) →
        ∀ q₁ q₂, B.IsVDevVal κ (φ (γ s₁)) q₁ → B.IsVDevVal κ (φ (γ s₂)) q₂ → R q₁ q₂

/-- **The causal curve of record** (DEC-269 (c)): FutPast's `IsCurve` (continuous; read in a chart
at a regular parameter, in some local model `e(𝔢(L))` at a singular-line parameter), and at every
parameter where the curve is at an interaction, the vertex clause. The former reading of record
at an interaction (DEC-255 (a), continuity only) is `SingularChartStructure.IsCurve` itself, which
every `IsCurveV` is (`IsCurveV.isCurve`), with equality off the interactions
(`isCurveV_iff_of_not_interaction`). -/
def SingularChartStructure.IsCurveV (A : SingularKStructure κ M) (R : KAmb 2 → KAmb 2 → Prop)
    (γ : ℝ → M) : Prop :=
  A.IsCurve R γ ∧ ∀ s ∈ Icc (0 : ℝ) 1, A.IsInteraction (γ s) → A.VertexClause R γ s

namespace SingularChartStructure

variable (A : SingularKStructure κ M)

/-- **`I⁺(x)`, curves of record.** -/
def chronFutureV (x : M) : Set M := {y | ∃ γ, A.IsCurveV (KLt κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`I⁻(x)`, curves of record.** -/
def chronPastV (x : M) : Set M := {y | ∃ γ, A.IsCurveV (KLt κ) γ ∧ γ 0 = y ∧ γ 1 = x}

/-- **`J⁺(x)`, curves of record.** -/
def causalFutureV (x : M) : Set M := {y | ∃ γ, A.IsCurveV (KLe κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`J⁻(x)`, curves of record.** -/
def causalPastV (x : M) : Set M := {y | ∃ γ, A.IsCurveV (KLe κ) γ ∧ γ 0 = y ∧ γ 1 = x}

/-- **A closed `R`-curve of record**: closed, not constant. -/
def IsClosedCurveV (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → M) : Prop :=
  A.IsCurveV R γ ∧ γ 0 = γ 1 ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, γ s₁ ≠ γ s₂

variable {A}

/-- **The curve of record is a curve of FutPast** (the clause only removes curves). -/
theorem IsCurveV.isCurve {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (h : A.IsCurveV R γ) :
    A.IsCurve R γ :=
  h.1

/-- **Off the interactions the two readings agree**: a curve meeting no interaction is a curve of
record iff it is a curve of FutPast. -/
theorem isCurveV_iff_of_not_interaction {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ¬ A.IsInteraction (γ s)) : A.IsCurveV R γ ↔ A.IsCurve R γ :=
  ⟨fun hγ => hγ.1, fun hγ => ⟨hγ, fun s hs hi => absurd hi (h s hs)⟩⟩

theorem IsClosedCurveV.isClosedCurve {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M}
    (h : A.IsClosedCurveV R γ) : A.IsClosedCurve R γ :=
  ⟨h.1.1, h.2⟩

variable (A)

theorem chronFutureV_subset (x : M) : A.chronFutureV x ⊆ A.chronFuture x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, hγ.1, h0, h1⟩

theorem chronPastV_subset (x : M) : A.chronPastV x ⊆ A.chronPast x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, hγ.1, h0, h1⟩

theorem causalFutureV_subset (x : M) : A.causalFutureV x ⊆ A.causalFuture x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, hγ.1, h0, h1⟩

theorem causalPastV_subset (x : M) : A.causalPastV x ⊆ A.causalPast x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, hγ.1, h0, h1⟩

end SingularChartStructure

end Record

/-! ## 2. One clause scheme: at the vertex of `e(𝔢(L))`, the line clause contains the vertex clause -/

section Scheme

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The developed values of the vertex clause are developed values of the line**: at the vertex
`lineVal` is `kBase`, and the regular values are the chart values in both. -/
theorem GammaLinkCircle.DevData.isDevVal_of_isVDevVal (Δ : C.DevData) {κ : ℝ}
    {z : Susp (BiSusp L)} {q : KAmb 2} (h : Δ.liftedSusp.IsVDevVal κ z q) : Δ.IsDevVal κ z q := by
  rcases h with ⟨hz, a, ha, hza, rfl⟩ | ⟨hO, rfl⟩
  · exact Or.inl ⟨hz, _, ⟨a, ha, rfl⟩, hza, rfl⟩
  · refine Or.inr ⟨Δ.mem_sing_of_mem_O hO, ?_⟩
    rw [GammaLinkCircle.lineVal, pageA_of_mem_O hO, zero_smul, kStraight_zero]

/-- **One clause scheme** (N13 § 3.4): at the vertex of `e(𝔢(L))`, FutPast's line clause (pairs
with one end on the line, through `lineVal`) gives the vertex clause (pairs with one end at the
vertex, through `p₀`). -/
theorem GammaLinkCircle.DevData.vClause_of_lineClause (Δ : C.DevData) {κ : ℝ}
    {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → Susp (BiSusp L)} {s : ℝ} (h : Δ.LineClause κ R γ s) :
    Δ.liftedSusp.VClause κ R γ s := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 hO q₁ q₂ hq₁ hq₂ => h s₁ h₁ s₂ h₂ h12
    (hO.imp (Δ.mem_sing_of_mem_O) (Δ.mem_sing_of_mem_O)) q₁ q₂ (Δ.isDevVal_of_isVDevVal hq₁)
    (Δ.isDevVal_of_isVDevVal hq₂)⟩

end Scheme

/-! ## 3. The model's own curves of `e(Σ)` -/

section Model

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **An `R`-curve of `e(Σ)` through its vertex, the model's own** (κ any): continuous on `[0, 1]`,
read in the cone charts at its regular parameters, meeting the singular set only at the vertex,
where it satisfies the vertex clause read in `e(Σ)` itself (the vertex developed to `p₀`). -/
def IsVCurve (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → Susp S) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (B.kSuspStructure κ).sing →
      (B.kSuspStructure κ).RegClause R γ s) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (B.kSuspStructure κ).sing →
      γ s ∈ (Susp.O : Set (Susp S)) ∧ B.VClause κ R γ s

/-- **`I⁺(x)` in `e(Σ)`, the model's curves.** -/
def vChronFuture (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ γ, B.IsVCurve κ (KLt κ) γ ∧ γ 0 = x ∧ γ 1 = y}

/-- **`I⁻(x)` in `e(Σ)`, the model's curves.** -/
def vChronPast (κ : ℝ) (x : Susp S) : Set (Susp S) :=
  {y | ∃ γ, B.IsVCurve κ (KLt κ) γ ∧ γ 0 = y ∧ γ 1 = x}

/-- **A closed `R`-curve of `e(Σ)`, the model's**: closed, not constant. -/
def IsClosedVCurve (κ : ℝ) (R : KAmb 2 → KAmb 2 → Prop) (γ : ℝ → Susp S) : Prop :=
  B.IsVCurve κ R γ ∧ γ 0 = γ 1 ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, γ s₁ ≠ γ s₂

/-- **`ℍ⁺(Σ) ∖ 𝒮`** (`b = true`) and **`ℍ⁻(Σ) ∖ 𝒮`** (`b = false`): the regular points of `Σ`
whose lifts are future (past) time-like, in every lifted chart. -/
def hypRegion (b : Bool) : Set S :=
  {σ | σ ∉ B.sing ∧ ∀ a ∈ B.atlas, σ ∈ a.chart.source → HypCone b (a.lift σ)}

end LiftedSingularHSStructure

end Model

/-! ## 4. l.1040–1042 at the vertex of `e(Σ)`, `κ = −1` -/

section Vertex

/-- The open future and past cones of `p₀` are disjoint. -/
theorem openCone_not_mem_both {b : Bool} {q : KAmb 2} (h₁ : q ∈ openCone b)
    (h₂ : q ∈ openCone (!b)) : False := by
  cases b
  · simp only [openCone, tSign, Bool.not_false, if_true, Bool.false_eq_true, if_false,
      mem_setOf_eq] at h₁ h₂
    linarith [h₁.2.2, h₂.2.2]
  · simp only [openCone, tSign, Bool.not_true, if_true, Bool.false_eq_true, if_false,
      mem_setOf_eq] at h₁ h₂
    linarith [h₁.2.2, h₂.2.2]

/-- `p₀` is not in its own local chronological future. -/
theorem not_klt_kBase_self : ¬ KLt (-1) (kBase 2) (kBase 2) := by
  rintro ⟨-, h, -⟩
  simp [kPolar, kBase, kMetric] at h

theorem eventually_icc_of_continuousOn_susp {S : Type*} [TopologicalSpace S] {γ : ℝ → Susp S}
    (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : Set (Susp S)}
    (ht : t ∈ 𝓝 (γ s)) : ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1, |u - s| < ε → γ u ∈ t := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ s hs).preimage_mem_nhdsWithin ht)
  exact ⟨ε, hε, fun u hu hus => h ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hus, hu⟩⟩

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

theorem notMem_sing_of_mem_cone {κ : ℝ} {e : OpenPartialHomeomorph (Susp S) (kModel κ 2)}
    (he : e ∈ (B.kSuspStructure κ).atlas) {y : Susp S} (hy : y ∈ e.source) :
    y ∉ (B.kSuspStructure κ).sing := by
  have : y ∈ support (B.kSuspStructure κ).atlas := mem_support.2 ⟨e, he, hy⟩
  rw [(B.kSuspStructure κ).support_eq] at this
  exact this

/-- **Two cone charts at a point differ by `diag(1, A)`**, `A ∈ SO₀(1,2)`, which fixes `p₀`. -/
theorem exists_kLin_cone {κ : ℝ} {e e' : OpenPartialHomeomorph (Susp S) (kModel κ 2)}
    (he : e ∈ (B.kSuspStructure κ).atlas) (he' : e' ∈ (B.kSuspStructure κ).atlas) {y : Susp S}
    (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∃ A : Causal.Flat.lorentz 2, (e' y : KAmb 2) = kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (e y : KAmb 2) := by
  obtain ⟨a, ha, rfl⟩ := he
  obtain ⟨b, hb, rfl⟩ := he'
  obtain ⟨g, hg⟩ := B.exists_radial_eq ha hb hy hy'
  exact ⟨g, by rw [LiftedChart.coe_kConeChart, LiftedChart.coe_kConeChart, hg,
    kStraight_lorentz κ g.2]⟩

/-- **A point of the open local future (`b = true`) or past of the vertex of `e(Σ)`**: a regular
point whose values in every cone chart lie in the open cone of `p₀`. -/
def IsFutV (b : Bool) (y : Susp S) : Prop :=
  y ∉ (B.kSuspStructure (-1)).sing ∧ ∀ e ∈ (B.kSuspStructure (-1)).atlas, y ∈ e.source →
    (e y : KAmb 2) ∈ openCone b

theorem isFutV_of_chart {b : Bool} {y : Susp S} {e : OpenPartialHomeomorph (Susp S) (kModel (-1) 2)}
    (he : e ∈ (B.kSuspStructure (-1)).atlas) (hy : y ∈ e.source)
    (h : (e y : KAmb 2) ∈ openCone b) : B.IsFutV b y := by
  refine ⟨B.notMem_sing_of_mem_cone he hy, fun e' he' hy' => ?_⟩
  obtain ⟨A, hA⟩ := B.exists_kLin_cone he he' hy hy'
  rw [hA]
  exact (kLin_mem_openCone_iff A (e y).2).2 h

theorem isOpen_isFutV (b : Bool) : IsOpen {y | B.IsFutV b y} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  obtain ⟨e, he, hye⟩ := (B.kSuspStructure (-1)).exists_chart hy.1
  have hcont : ∀ᶠ y' in 𝓝 y, (e y' : KAmb 2) ∈ openCone b :=
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hye)).preimage_mem_nhds
      ((isOpen_openCone b).mem_nhds (hy.2 e he hye))
  filter_upwards [hcont, e.open_source.mem_nhds hye] with y' h1 h2
  exact B.isFutV_of_chart he h2 h1

theorem mem_closedCone_of_mem_closureV {b : Bool} {y : Susp S}
    (hy : y ∈ closure {y | B.IsFutV b y}) {e : OpenPartialHomeomorph (Susp S) (kModel (-1) 2)}
    (he : e ∈ (B.kSuspStructure (-1)).atlas) (hye : y ∈ e.source) :
    (e y : KAmb 2) ∈ closedCone b := by
  rw [mem_closure_iff_nhds] at hy
  by_contra hqc
  have hN : (closedCone b)ᶜ ∈ 𝓝 (e y : KAmb 2) :=
    (isClosed_closedCone b).isOpen_compl.mem_nhds hqc
  have hc : ContinuousAt (fun y' => (e y' : KAmb 2)) y :=
    continuous_subtype_val.continuousAt.comp (e.continuousAt hye)
  obtain ⟨y', ⟨h1, h2⟩, h3⟩ := hy _ (inter_mem (hc.preimage_mem_nhds hN)
    (e.open_source.mem_nhds hye))
  exact h1 (openCone_subset_closedCone b (h3.2 e he h2))

/-- **The open local future (past) of the vertex is `e(ℍ^±(Σ) ∖ 𝒮)`.** -/
theorem isFutV_iff (b : Bool) (y : Susp S) : B.IsFutV b y ↔ y ∈ suspCone (B.hypRegion b) := by
  constructor
  · rintro ⟨hs, h⟩
    obtain ⟨e, he, hye⟩ := (B.kSuspStructure (-1)).exists_chart hs
    obtain ⟨a, ha, rfl⟩ := he
    have hye' := hye
    rw [LiftedChart.kConeChart_source] at hye'
    obtain ⟨⟨σ, r⟩, ⟨hσ, hr⟩, rfl⟩ := hye'
    refine ⟨(σ, r), ⟨⟨?_, fun a' ha' hσ' => ?_⟩, hr⟩, rfl⟩
    · have : σ ∈ support (LiftedChart.chart '' B.atlas) :=
        mem_support.2 ⟨a.chart, ⟨a, ha, rfl⟩, hσ⟩
      rw [B.support_eq] at this
      exact this
    · have hz' : Susp.mk (σ, r) ∈ (a'.kConeChart (-1)).source := by
        rw [LiftedChart.kConeChart_source]; exact ⟨(σ, r), ⟨hσ', hr⟩, rfl⟩
      have := h _ ⟨a', ha', rfl⟩ hz'
      rwa [LiftedChart.kConeChart_mk, GammaLinkCircle.DevData.kStraight_mem_openCone_iff,
        hypCone_smul (NNReal.coe_pos.2 hr)] at this
  · rintro ⟨⟨σ, r⟩, ⟨⟨hσs, hσ⟩, hr⟩, rfl⟩
    have hs : Susp.mk (σ, r) ∉ (B.kSuspStructure (-1)).sing := by
      show Susp.mk (σ, r) ∉ B.kSuspSing
      rw [← mem_compl_iff, compl_kSuspSing]
      exact ⟨(σ, r), ⟨hσs, hr⟩, rfl⟩
    refine ⟨hs, fun e he hye => ?_⟩
    obtain ⟨a, ha, rfl⟩ := he
    rw [LiftedChart.kConeChart_source] at hye
    obtain ⟨q, ⟨hq1, hq2⟩, he'⟩ := hye
    have hq := Susp.eq_of_mk_eq_of_pos he' hq2
    subst hq
    rw [← he', LiftedChart.kConeChart_mk, GammaLinkCircle.DevData.kStraight_mem_openCone_iff,
      hypCone_smul (NNReal.coe_pos.2 hq2)]
    exact hσ a ha hq1

/-- **The step of the barrier argument**, in `e(Σ)`. -/
theorem isFutV_step {b : Bool} {γ : ℝ → Susp S} (hγ : B.IsVCurve (-1) (KLt (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hcl : γ s ∈ closure {y | B.IsFutV b y})
    (hnb : ∀ ε > 0, ∃ w ∈ parWin s ε, (if b then w < s else s < w) ∧ B.IsFutV b (γ w)) :
    B.IsFutV b (γ s) := by
  have hsW : ∀ ε > 0, s ∈ parWin s ε := fun ε hε => ⟨⟨by linarith, by linarith⟩, hs⟩
  by_cases hsing : γ s ∈ (B.kSuspStructure (-1)).sing
  · exfalso
    obtain ⟨hO, ε, hε, hcl'⟩ := hγ.2.2 s hs hsing
    obtain ⟨w, hw, hord, hfw⟩ := hnb ε hε
    obtain ⟨e, he, hwe⟩ := (B.kSuspStructure (-1)).exists_chart hfw.1
    obtain ⟨a, ha, rfl⟩ := he
    have hq₁ : B.IsVDevVal (-1) (γ w) (a.kConeChart (-1) (γ w) : KAmb 2) :=
      Or.inl ⟨hfw.1, a, ha, hwe, rfl⟩
    have hq : B.IsVDevVal (-1) (γ s) (kBase 2) := Or.inr ⟨hO, rfl⟩
    have hm := (a.kConeChart (-1) (γ w)).2
    have hF := hfw.2 _ ⟨a, ha, rfl⟩ hwe
    cases b
    · simp only [Bool.false_eq_true, if_false] at hord
      have hr := hcl' s (hsW ε hε) w hw hord (Or.inl hO) _ _ hq hq₁
      have h2 : (a.kConeChart (-1) (γ w) : KAmb 2) ∈ openCone (!false) :=
        (mem_openCone_iff hm).2 (by simpa [baseRel] using hr)
      exact openCone_not_mem_both hF h2
    · simp only [if_true] at hord
      have hr := hcl' w hw s (hsW ε hε) hord (Or.inr hO) _ _ hq₁ hq
      have h2 : (a.kConeChart (-1) (γ w) : KAmb 2) ∈ openCone (!true) :=
        (mem_openCone_iff hm).2 (by simpa [baseRel] using hr)
      exact openCone_not_mem_both hF h2
  · obtain ⟨e, he, ε, hε, hreg⟩ := hγ.2.1 s hs hsing
    obtain ⟨w, hw, hord, hfw⟩ := hnb ε hε
    have hes := (hreg s (hsW ε hε)).1
    have hew := (hreg w hw).1
    have h1 : -1 < (e (γ s) : KAmb 2).1 := by
      obtain ⟨a, ha, rfl⟩ := he
      rw [LiftedChart.coe_kConeChart]; exact (kStraight_mem_kE (-1) _).2
    refine B.isFutV_of_chart he hes (mem_openCone_of_barrier (e (γ w)).2 (e (γ s)).2 h1
      (hfw.2 e he hew) ?_ (B.mem_closedCone_of_mem_closureV hcl he hes))
    cases b
    · simp only [Bool.false_eq_true, if_false] at hord ⊢
      exact ((hreg s (hsW ε hε)).2 w hw hord).kle
    · simp only [if_true] at hord ⊢
      exact ((hreg w hw).2 s (hsW ε hε) hord).kle

/-- **The start**: right after leaving the vertex (right before reaching it), a time-like curve
of `e(Σ)` is in the open local future (past) of the vertex: the vertex clause. -/
theorem isFutV_start {b : Bool} {γ : ℝ → Susp S} (hγ : B.IsVCurve (-1) (KLt (-1)) γ)
    {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) (hγx : γ (if b then 0 else 1) = x) :
    ∃ ε > 0, ∀ w ∈ parWin (if b then 0 else 1) ε, w ≠ (if b then 0 else 1) →
      B.IsFutV b (γ w) := by
  have hs₀ : (if b then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 := by
    split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  have hO : γ (if b then 0 else 1) ∈ (Susp.O : Set (Susp S)) := hγx ▸ hx
  obtain ⟨-, ε, hε, hcl⟩ := hγ.2.2 _ hs₀ (Or.inl hO)
  have hs₀W : (if b then (0 : ℝ) else 1) ∈ parWin (if b then 0 else 1) ε :=
    ⟨⟨by linarith, by linarith⟩, hs₀⟩
  have hq₀ : B.IsVDevVal (-1) (γ (if b then 0 else 1)) (kBase 2) := Or.inr ⟨hO, rfl⟩
  have rel : ∀ w ∈ parWin (if b then 0 else 1) ε, w ≠ (if b then 0 else 1) →
      ∀ q, B.IsVDevVal (-1) (γ w) q → baseRel (KLt (-1)) b q := by
    intro w hw hne q hq
    cases b
    · simp only [Bool.false_eq_true, if_false] at hw hne hcl hq₀ hs₀W hO ⊢
      simp only [baseRel, Bool.false_eq_true, if_false]
      exact hcl w hw 1 hs₀W (lt_of_le_of_ne hw.2.2 hne) (Or.inr hO) _ _ hq hq₀
    · simp only [if_true] at hw hne hcl hq₀ hs₀W hO ⊢
      simp only [baseRel, if_true]
      exact hcl 0 hs₀W w hw (lt_of_le_of_ne hw.2.1 (Ne.symm hne)) (Or.inl hO) _ _ hq₀ hq
  refine ⟨ε, hε, fun w hw hne => ?_⟩
  have hreg : γ w ∉ (B.kSuspStructure (-1)).sing := by
    intro hs
    have hOw := (hγ.2.2 w hw.2 hs).1
    have h := rel w hw hne (kBase 2) (Or.inr ⟨hOw, rfl⟩)
    cases b <;> simp only [baseRel, Bool.false_eq_true, if_false, if_true] at h <;>
      exact not_klt_kBase_self h
  refine ⟨hreg, fun e he hwe => ?_⟩
  obtain ⟨a, ha, rfl⟩ := he
  rw [mem_openCone_iff (a.kConeChart (-1) (γ w)).2]
  exact rel w hw hne _ (Or.inl ⟨hreg, a, ha, hwe, rfl⟩)

/-- **l.1040–1042, `⊆`, the future**, in `e(Σ)`. -/
theorem vChronFuture_subset {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.vChronFuture (-1) x ⊆ suspCone (B.hypRegion true) := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h1, ← B.isFutV_iff]
  have key : Ioc (0 : ℝ) 1 ⊆ {s | B.IsFutV true (γ s)} := by
    refine GammaLinkCircle.DevData.Ioc_subset_of_init _ ?_ ?_ ?_
    · obtain ⟨ε, hε, h⟩ := B.isFutV_start (b := true) hγ hx (by simpa using h0)
      refine ⟨ε, hε, fun s hs hsε => h s ?_ ?_⟩
      · simp only [if_true]
        exact ⟨⟨by linarith [hs.1], by linarith⟩, hs.1.le, hs.2⟩
      · simp only [if_true]; exact hs.1.ne'
    · intro s hs h
      obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn_susp hγ.1 ⟨hs.1.le, hs.2⟩
        ((B.isOpen_isFutV true).mem_nhds h)
      exact ⟨ε, hε, fun u hu' hus => hu u ⟨hu'.1.le, hu'.2⟩ hus⟩
    · intro s hs hT
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      refine B.isFutV_step hγ hsI ?_ fun ε hε => ?_
      · rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn_susp hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := GammaLinkCircle.DevData.exists_left_pt hs.1 hε
        exact ⟨γ u, hu u ⟨hu0.le, (hus.trans_le hs.2).le⟩
          (by rw [abs_of_neg (by linarith)]; linarith), hT u ⟨hu0, hus⟩⟩
      · obtain ⟨u, hu0, hus, hεu⟩ := GammaLinkCircle.DevData.exists_left_pt hs.1 hε
        refine ⟨u, ⟨⟨hεu, by linarith⟩, hu0.le, (hus.trans_le hs.2).le⟩, ?_, hT u ⟨hu0, hus⟩⟩
        simpa using hus
  exact key ⟨zero_lt_one, le_rfl⟩

/-- **l.1040–1042, `⊆`, the past**, in `e(Σ)`. -/
theorem vChronPast_subset {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.vChronPast (-1) x ⊆ suspCone (B.hypRegion false) := by
  rintro y ⟨γ, hγ, h0, h1⟩
  rw [← h0, ← B.isFutV_iff]
  have key : Ioc (0 : ℝ) 1 ⊆ {s | B.IsFutV false (γ (1 - s))} := by
    refine GammaLinkCircle.DevData.Ioc_subset_of_init _ ?_ ?_ ?_
    · obtain ⟨ε, hε, h⟩ := B.isFutV_start (b := false) hγ hx (by simpa using h1)
      refine ⟨ε, hε, fun s hs hsε => h (1 - s) ?_ ?_⟩
      · simp only [Bool.false_eq_true, if_false]
        exact ⟨⟨by linarith, by linarith [hs.1]⟩, by linarith [hs.2], by linarith [hs.1]⟩
      · simp only [Bool.false_eq_true, if_false]; linarith [hs.1]
    · intro s hs h
      obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn_susp hγ.1
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ ((B.isOpen_isFutV false).mem_nhds h)
      refine ⟨ε, hε, fun u hu' hus => hu (1 - u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩ ?_⟩
      rw [show 1 - u - (1 - s) = -(u - s) by ring, abs_neg]; exact hus
    · intro s hs hT
      have hsI : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      refine B.isFutV_step hγ hsI ?_ fun ε hε => ?_
      · rw [mem_closure_iff_nhds]
        intro t ht
        obtain ⟨ε, hε, hu⟩ := eventually_icc_of_continuousOn_susp hγ.1 hsI ht
        obtain ⟨u, hu0, hus, hεu⟩ := GammaLinkCircle.DevData.exists_left_pt hs.1 hε
        refine ⟨γ (1 - u), hu (1 - u) ⟨by linarith [hs.2], by linarith⟩ ?_, hT u ⟨hu0, hus⟩⟩
        rw [show 1 - u - (1 - s) = s - u by ring, abs_of_pos (by linarith)]; linarith
      · obtain ⟨u, hu0, hus, hεu⟩ := GammaLinkCircle.DevData.exists_left_pt hs.1 hε
        refine ⟨1 - u, ⟨⟨by linarith, by linarith⟩, by linarith [hs.2], by linarith⟩, ?_,
          hT u ⟨hu0, hus⟩⟩
        simp only [Bool.false_eq_true, if_false]; linarith
  have := key ⟨zero_lt_one, le_rfl⟩
  simpa using this

/-- **l.1040–1042, `⊇`, in `e(Σ)`**: every point of `e(ℍ^±(Σ) ∖ 𝒮)` is reached from (reaches) the
vertex along the radial time-like curve. -/
theorem suspCone_subset_vRadial {x₀ : Susp S} (hx₀ : x₀ ∈ (Susp.O : Set (Susp S))) (b : Bool)
    {y : Susp S} (hy : y ∈ suspCone (B.hypRegion b)) :
    ∃ γ, B.IsVCurve (-1) (KLt (-1)) γ ∧ γ (if b then 0 else 1) = x₀ ∧
      γ (if b then 1 else 0) = y := by
  obtain ⟨⟨σ, r⟩, ⟨⟨hσs, hσ⟩, hr⟩, rfl⟩ := hy
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr
  set ρ : ℝ → ℝ := GammaLinkCircle.DevData.radPar b (r : ℝ) with hρ
  set γ : ℝ → Susp S := fun s => Susp.mk (σ, Real.toNNReal (ρ s))
  have hγc : Continuous γ := Susp.continuous_mk.comp (continuous_const.prodMk
    (continuous_real_toNNReal.comp (GammaLinkCircle.DevData.continuous_radPar b _)))
  have hstart : ρ (if b then 0 else 1) = 0 := by
    cases b <;> simp [ρ, GammaLinkCircle.DevData.radPar]
  have hend : ρ (if b then 1 else 0) = r := by
    cases b <;> simp [ρ, GammaLinkCircle.DevData.radPar]
  have hnn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ ρ s := fun s hs =>
    GammaLinkCircle.DevData.radPar_nonneg b hr' hs
  have hO : ∀ s, ρ s = 0 → γ s ∈ (Susp.O : Set (Susp S)) := fun s h => by
    show Real.toNNReal _ = 0; rw [h, Real.toNNReal_zero]
  have hreg : ∀ s, 0 < ρ s → γ s ∉ (B.kSuspStructure (-1)).sing := fun s h => by
    show γ s ∉ B.kSuspSing
    rw [← mem_compl_iff, compl_kSuspSing]
    exact ⟨(σ, Real.toNNReal (ρ s)), ⟨hσs, Real.toNNReal_pos.2 h⟩, rfl⟩
  have hzero : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (B.kSuspStructure (-1)).sing → ρ s = 0 :=
    fun s hs h => by
      rcases (hnn s hs).lt_or_eq with hp | hp
      · exact absurd h (hreg s hp)
      · exact hp.symm
  obtain ⟨_, ⟨a, ha, rfl⟩, hσa⟩ := mem_support.1
    (show σ ∈ support (LiftedChart.chart '' B.atlas) by rw [B.support_eq]; exact hσs)
  have hsrc : ∀ s', 0 < ρ s' → γ s' ∈ (a.kConeChart (-1)).source := fun s' h => by
    rw [LiftedChart.kConeChart_source]
    exact ⟨(σ, Real.toNNReal (ρ s')), ⟨hσa, Real.toNNReal_pos.2 h⟩, rfl⟩
  -- the developed values along the ray
  have hdv : ∀ s' ∈ Icc (0 : ℝ) 1, ∀ q, B.IsVDevVal (-1) (γ s') q →
      (ρ s' = 0 → q = kBase 2) ∧
      (0 < ρ s' → ∃ w, HypCone b w ∧ q = kStraight (-1) (ρ s' • w)) := by
    intro s' hs' q hq
    refine ⟨fun h0 => ?_, fun hp => ?_⟩
    · rcases hq with ⟨hs, -⟩ | ⟨-, rfl⟩
      · exact absurd (Or.inl (hO s' h0)) hs
      · rfl
    · rcases hq with ⟨-, a', ha', hz, rfl⟩ | ⟨hO', -⟩
      · have hz' := hz
        rw [LiftedChart.kConeChart_source] at hz'
        obtain ⟨q', ⟨hq1, hq2⟩, he'⟩ := hz'
        have := Susp.eq_of_mk_eq_of_pos he' hq2
        rw [this] at hq1
        refine ⟨a'.lift σ, hσ a' ha' hq1, ?_⟩
        show (a'.kConeChart (-1) (Susp.mk (σ, Real.toNNReal (ρ s'))) : KAmb 2) = _
        rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ hp.le]
      · exact absurd (show (Real.toNNReal (ρ s') : ℝ≥0) = 0 from hO') (Real.toNNReal_pos.2 hp).ne'
  refine ⟨γ, ⟨hγc.continuousOn, ?_, ?_⟩, Susp.eq_of_mem_O (hO _ hstart) hx₀, ?_⟩
  · -- the regular clause: one chart along the ray
    intro s hs hsing
    have hpos : 0 < ρ s := by
      rcases (hnn s hs).lt_or_eq with h | h
      · exact h
      · exact absurd (Or.inl (hO s h.symm)) hsing
    refine ⟨a.kConeChart (-1), ⟨a, ha, rfl⟩, ρ s / r, div_pos hpos hr', fun s₁ hs₁ => ?_⟩
    have hpos₁ : 0 < ρ s₁ := by
      have hw := hs₁.1
      rw [mem_Ioo] at hw
      simp only [ρ, GammaLinkCircle.DevData.radPar] at hpos hw ⊢
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hpos hw ⊢ <;>
        rw [mul_div_cancel_right₀ _ hr'.ne'] at hw
      · exact mul_pos (by linarith [hw.2]) hr'
      · exact mul_pos (by linarith [hw.1]) hr'
    refine ⟨hsrc s₁ hpos₁, fun s₂ hs₂ h12 => ?_⟩
    have hval : ∀ s', 0 ≤ ρ s' → ((a.kConeChart (-1)) (γ s') : KAmb 2) =
        kStraight (-1) (ρ s' • a.lift σ) := fun s' h => by
      show ((a.kConeChart (-1)) (Susp.mk (σ, _)) : KAmb 2) = _
      rw [LiftedChart.kConeChart_mk, Real.coe_toNNReal _ h]
    rw [hval s₁ (hnn s₁ hs₁.2), hval s₂ (hnn s₂ hs₂.2)]
    exact GammaLinkCircle.DevData.klt_radial (hσ a ha hσa) hr' hs₁.2 hs₂.2 h12
  · -- the vertex clause
    intro s hs hsing
    refine ⟨hO s (hzero s hs hsing), 1, one_pos,
      fun s₁ hs₁ s₂ hs₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
    have hz : ∀ s' ∈ Icc (0 : ℝ) 1, γ s' ∈ (Susp.O : Set (Susp S)) → ρ s' = 0 :=
      fun s' hs' h => hzero s' hs' (Or.inl h)
    have hne : ρ s₁ ≠ ρ s₂ := fun h =>
      h12.ne (GammaLinkCircle.DevData.radPar_injective b hr' h)
    have hb0 : ∀ w : 𝕄, kBase 2 = kStraight (-1) ((0 : ℝ) • w) := fun w => by
      rw [zero_smul, kStraight_zero]
    rcases hone with h1 | h2
    · have z1 := hz s₁ hs₁.2 h1
      have p2 : 0 < ρ s₂ := lt_of_le_of_ne (hnn s₂ hs₂.2) (z1 ▸ hne)
      obtain ⟨w, hw, rfl⟩ := (hdv s₂ hs₂.2 q₂ hq₂).2 p2
      rw [(hdv s₁ hs₁.2 q₁ hq₁).1 z1, hb0 w, ← z1]
      exact GammaLinkCircle.DevData.klt_radial hw hr' hs₁.2 hs₂.2 h12
    · have z2 := hz s₂ hs₂.2 h2
      have p1 : 0 < ρ s₁ :=
        lt_of_le_of_ne (hnn s₁ hs₁.2) (fun h => hne (h.symm.trans z2.symm))
      obtain ⟨w, hw, rfl⟩ := (hdv s₁ hs₁.2 q₁ hq₁).2 p1
      rw [(hdv s₂ hs₂.2 q₂ hq₂).1 z2, hb0 w, ← z2]
      exact GammaLinkCircle.DevData.klt_radial hw hr' hs₁.2 hs₂.2 h12
  · show Susp.mk (σ, Real.toNNReal (ρ (if b then 1 else 0))) = _
    rw [hend, Real.toNNReal_coe]

/-- **l.1040–1042 at the vertex of `e(Σ)`, the future**: the local future of the vertex, for the
model's curves, is `e(ℍ⁺(Σ) ∖ 𝒮)`. -/
theorem vChronFuture_vertex {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.vChronFuture (-1) x = suspCone (B.hypRegion true) := by
  refine (B.vChronFuture_subset hx).antisymm fun y hy => ?_
  obtain ⟨γ, hγ, h0, h1⟩ := B.suspCone_subset_vRadial hx true hy
  exact ⟨γ, hγ, by simpa using h0, by simpa using h1⟩

/-- **l.1040–1042 at the vertex of `e(Σ)`, the past.** -/
theorem vChronPast_vertex {x : Susp S} (hx : x ∈ (Susp.O : Set (Susp S))) :
    B.vChronPast (-1) x = suspCone (B.hypRegion false) := by
  refine (B.vChronPast_subset hx).antisymm fun y hy => ?_
  obtain ⟨γ, hγ, h0, h1⟩ := B.suspCone_subset_vRadial hx false hy
  exact ⟨γ, hγ, by simpa using h1, by simpa using h0⟩

end LiftedSingularHSStructure

end Vertex

/-! ## 5. The vertex half of `bbslem:CTC`, every `κ` -/

section CTC

/-- **Leaving `p₀` causally is entering its closed future cone** (every `κ`): `KLe(p₀, Ξ_κ(u))`
forces `u` future causal. -/
theorem isFutureCausal_of_kle_kBase_kStraight {κ : ℝ} {u : 𝕄} (h : KLe κ (kBase 2) (kStraight κ u)) :
    Causal.Flat.IsFutureCausal u := by
  obtain ⟨-, hm, ht⟩ := h
  set m := kStrM (κ * Causal.Flat.minkQ u) with hmdef
  have hm0 : 0 < m := kStrM_pos _
  have e : kStraight κ u - kPolar κ (kBase 2) (kStraight κ u) • kBase 2 = ((0 : ℝ), m • u) := by
    rw [kPolar_kBase]
    refine Prod.ext ?_ ?_
    · simp [kBase]
    · simp [kBase, kStraight, m]
  rw [e] at hm ht
  rw [kTime_kBase] at ht
  simp only [kMetric, Causal.Flat.minkQ_smul] at hm
  have ht' : 0 ≤ m * u.1 := ht
  have hm' : m ^ 2 * Causal.Flat.minkQ u ≤ 0 := by simpa using hm
  refine ⟨nonneg_of_mul_nonneg_right ?_ hm0, ?_⟩
  · linarith [ht']
  · exact nonpos_of_mul_nonpos_right hm' (by positivity)

theorem isFutureCausal_neg_of_kle_kStraight_kBase {κ : ℝ} {u : 𝕄} (h : KLe κ (kStraight κ u) (kBase 2)) :
    Causal.Flat.IsFutureCausal (-u) := by
  have hk : kStraight κ u = (kStrX (κ * Causal.Flat.minkQ u),
      kStrM (κ * Causal.Flat.minkQ u) • u) := rfl
  have hm0 : 0 < kStrM (κ * Causal.Flat.minkQ u) := kStrM_pos _
  have hsq := kStrX_sq_add (κ * Causal.Flat.minkQ u)
  have hXd : ∀ hy : κ * Causal.Flat.minkQ u ≤ 0, kStrX (κ * Causal.Flat.minkQ u) =
      √(1 - κ * Causal.Flat.minkQ u) := fun hy => kStrX_of_nonpos hy
  rw [hk] at h
  generalize kStrX (κ * Causal.Flat.minkQ u) = X at h hsq hXd
  generalize kStrM (κ * Causal.Flat.minkQ u) = m at h hsq hm0
  generalize hQ' : Causal.Flat.minkQ u = Q at h hsq hXd
  obtain ⟨-, hm, ht⟩ := h
  have hP : kPolar κ ((X, m • u) : KAmb 2) (kBase 2) = X := by
    rw [kPolar_comm, kPolar_kBase]
  have e : kBase 2 - kPolar κ ((X, m • u) : KAmb 2) (kBase 2) • ((X, m • u) : KAmb 2) =
      (1 - X ^ 2, (-(X * m)) • u) := by
    rw [hP]
    refine Prod.ext ?_ ?_
    · simp [kBase, sq]
    · simp [kBase, smul_smul]
  rw [e] at hm ht
  have hmet : kMetric κ ((1 - X ^ 2, (-(X * m)) • u) : KAmb 2) = m ^ 2 * Q := by
    simp only [kMetric, Causal.Flat.minkQ_smul, hQ']
    by_cases hκ : κ = 0
    · subst hκ
      have : X ^ 2 = 1 := by simpa using hsq
      simp only [div_zero, zero_add]
      linear_combination (m ^ 2 * Q) * this
    · have h1 : 1 - X ^ 2 = m ^ 2 * κ * Q := by linarith
      rw [h1, show (m ^ 2 * κ * Q) ^ 2 / κ = m ^ 4 * κ * Q ^ 2 by field_simp]
      linear_combination (m ^ 2 * Q) * hsq
  rw [hmet] at hm
  have hQ : Q ≤ 0 := nonpos_of_mul_nonpos_right hm (by positivity)
  have hu1 : u.1 ≤ 0 := by
    unfold kTime at ht
    split_ifs at ht with hκ
    · simp only [Prod.smul_fst, smul_eq_mul] at ht
      have : 0 ≤ -(m * u.1) := by linear_combination ht
      by_contra hc
      push Not at hc
      have := mul_pos hm0 hc
      linarith
    · push Not at hκ
      have hX : 1 ≤ X := by
        rw [hXd (by nlinarith)]
        exact Real.one_le_sqrt.2 (by nlinarith)
      simp only [Prod.smul_fst, smul_eq_mul] at ht
      have hXm : 0 < X * m := by positivity
      by_contra hc
      push Not at hc
      have := mul_pos hXm hc
      linarith
  refine ⟨by simp only [Prod.fst_neg]; linarith, ?_⟩
  rw [show -u = (-1 : ℝ) • u by simp, Causal.Flat.minkQ_smul, hQ']
  simpa using hQ

theorem eq_zero_of_isFutureCausal_neg {v : 𝕄} (h1 : Causal.Flat.IsFutureCausal v)
    (h2 : Causal.Flat.IsFutureCausal (-v)) : v = 0 := by
  have a := norm_snd_le_of_isFutureCausal h1
  have b := norm_snd_le_of_isFutureCausal h2
  simp only [Prod.snd_neg, norm_neg, Prod.fst_neg] at b
  have h0 : v.1 = 0 := by linarith [norm_nonneg v.2]
  have h3 : v.2 = 0 := norm_le_zero_iff.1 (by linarith)
  exact Prod.ext h0 h3



namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

theorem exists_read_of_regClause {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ : ℝ → Susp S}
    (hc : ContinuousOn Γ (Icc 0 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hreg : (B.kSuspStructure κ).RegClause R Γ s)
    (hRinv : ∀ (g : kGroup κ 2) {a : KAmb 2}, a ∈ kModel κ 2 → ∀ b : KAmb 2,
      R ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) a) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) b) ↔ R a b)
    {a : LiftedChart S} (ha : a ∈ B.atlas) (hza : Γ s ∈ (a.kConeChart κ).source) :
    ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
      R (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))) := by
  obtain ⟨e, he, ε, hε, hw⟩ := hreg
  have hse : Γ s ∈ e.source := (hw s ⟨⟨by linarith, by linarith⟩, hs⟩).1
  have he' : a.kConeChart κ ∈ (B.kSuspStructure κ).atlas := mem_image_of_mem _ ha
  obtain ⟨g, hg⟩ :=
    eventually_smul_eq_of_mem_gxGroupoid ((B.kSuspStructure κ).compatible e he _ he') hse hza
  have hev : ∀ᶠ z in 𝓝 (Γ s), a.kConeChart κ z = g • e z ∧ z ∈ (a.kConeChart κ).source :=
    hg.and ((a.kConeChart κ).open_source.mem_nhds hza)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc s hs).preimage_mem_nhdsWithin hev)
  have hin : ∀ t ∈ parWin s (min ε δ₀), t ∈ parWin s ε ∧
      a.kConeChart κ (Γ t) = g • e (Γ t) ∧ Γ t ∈ (a.kConeChart κ).source := fun t ht => by
    have h1 : t ∈ parWin s ε := ⟨⟨by linarith [ht.1.1, min_le_left ε δ₀],
      by linarith [ht.1.2, min_le_left ε δ₀]⟩, ht.2⟩
    have h2 : t ∈ Metric.ball s δ₀ ∩ Icc 0 1 := by
      refine ⟨?_, ht.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [ht.1.1, ht.1.2, min_le_right ε δ₀]
    exact ⟨h1, hball h2⟩
  refine ⟨min ε δ₀, lt_min hε hδ₀, fun s₁ h₁ => ⟨(hin s₁ h₁).2.2, fun s₂ h₂ h12 => ?_⟩⟩
  have hk := (hw s₁ (hin s₁ h₁).1).2 s₂ (hin s₂ h₂).1 h12
  rw [← LiftedChart.coe_kConeChart, ← LiftedChart.coe_kConeChart, (hin s₁ h₁).2.1,
    (hin s₂ h₂).2.1]
  exact (hRinv g (e (Γ s₁)).2 _).2 hk

theorem notMem_source_of_mem_O {κ : ℝ} {a : LiftedChart S} {z : Susp S}
    (hz : z ∈ (Susp.O : Set (Susp S))) : z ∉ (a.kConeChart κ).source := fun h =>
  (ne_of_gt (a.r_pos_of_mem_source h)) (by rw [show (z.r : ℝ) = 0 from by rw [hz]; rfl])

theorem trap_forward (κ : ℝ) (Cone : 𝕄 → Prop) (R : KAmb 2 → KAmb 2 → Prop)
    (hCcl : IsClosed {v : 𝕄 | Cone v})
    (hCinv : ∀ (g : Causal.Flat.lorentz 2) (v : 𝕄), Cone ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) ↔ Cone v)
    (hH : ∀ v : 𝕄, Cone v → v ≠ 0 → ∀ᶠ p in 𝓝 (v, v), Cone p.1 →
      R (kStraight κ p.1) (kStraight κ p.2) → Cone p.2)
    (hbase : ∀ u : 𝕄, R (kBase 2) (kStraight κ u) → Cone u)
    {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1))
    (hcov : ∀ s ∈ Icc (0 : ℝ) 1,
      Γ s ∈ (Susp.O : Set (Susp S)) ∨ ∃ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source)
    (hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      ∃ δ > 0, ∀ s₁ ∈ parWin s δ, Γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        R (kStraight κ (a.radial (Γ s₁))) (kStraight κ (a.radial (Γ s₂))))
    (hvert : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ (Susp.O : Set (Susp S)) → ∃ δ > 0,
      ∀ s₂ ∈ parWin s δ, s < s₂ → ∀ a ∈ B.atlas, Γ s₂ ∈ (a.kConeChart κ).source →
        R (kBase 2) (kStraight κ (a.radial (Γ s₂))))
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαT : ∀ a ∈ B.atlas, Γ α ∈ (a.kConeChart κ).source → Cone (a.radial (Γ α))) :
    ∀ s ∈ Icc (0 : ℝ) 1, α ≤ s → ∀ a ∈ B.atlas, Γ s ∈ (a.kConeChart κ).source →
      Cone (a.radial (Γ s)) := by
  have hinv : ∀ {t : ℝ} {a b : LiftedChart S}, a ∈ B.atlas → b ∈ B.atlas →
      Γ t ∈ (a.kConeChart κ).source → Γ t ∈ (b.kConeChart κ).source →
      Cone (a.radial (Γ t)) → Cone (b.radial (Γ t)) := fun ha hb hza hzb h => by
    obtain ⟨g, hg⟩ := B.exists_radial_eq ha hb hza hzb
    rw [hg, hCinv]; exact h
  have win : ∀ {s δ₁ δ₂ : ℝ}, ∀ t ∈ parWin s (min δ₁ δ₂), t ∈ parWin s δ₁ ∧ t ∈ parWin s δ₂ :=
    fun {s δ₁ δ₂} t ht =>
      ⟨⟨⟨by linarith [ht.1.1, min_le_left δ₁ δ₂], by linarith [ht.1.2, min_le_left δ₁ δ₂]⟩, ht.2⟩,
       ⟨⟨by linarith [ht.1.1, min_le_right δ₁ δ₂], by linarith [ht.1.2, min_le_right δ₁ δ₂]⟩,
        ht.2⟩⟩
  set FT : ℝ → Prop := fun t => ∀ a ∈ B.atlas, Γ t ∈ (a.kConeChart κ).source →
    Cone (a.radial (Γ t)) with hFT
  have hT := Icc_subset_of_step {t | t < α ∨ FT t} ?_ ?_ ?_
  · intro s hs hαs a ha hz
    rcases hT hs with h | h
    · linarith
    · exact h a ha hz
  · rcases hα.1.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr (h ▸ hαT)
  · intro s hs hsT
    rcases hsT with hlt | hF
    · exact ⟨α - s, by linarith, fun u _ _ hu => Or.inl (by linarith)⟩
    rcases hcov s hs with hO | ⟨a, ha, hza⟩
    · obtain ⟨δ, hδ, hv⟩ := hvert s hs hO
      refine ⟨δ, hδ, fun u hu hsu huδ => Or.inr ?_⟩
      rcases hsu.lt_or_eq with hlt | rfl
      · exact fun b hb hz => hbase _ (hv u ⟨⟨by linarith, by linarith⟩, hu⟩ hlt b hb hz)
      · exact hF
    · obtain ⟨δ₁, hδ₁, hr⟩ := hread s hs a ha hza
      obtain ⟨δ₂, hδ₂, hw⟩ := a.exists_window hc hs hza (P := fun x y => Cone x →
        R (kStraight κ x) (kStraight κ y) → Cone y) (hH _ (hF a ha hza) (a.radial_ne_zero hza))
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hsu huδ => Or.inr ?_⟩
      rcases hsu.lt_or_eq with hlt | rfl
      · have hs' : s ∈ parWin s (min δ₁ δ₂) := ⟨⟨by linarith [lt_min hδ₁ hδ₂], by
          linarith [lt_min hδ₁ hδ₂]⟩, hs⟩
        have hu' : u ∈ parWin s (min δ₁ δ₂) := ⟨⟨by linarith, by linarith⟩, hu⟩
        have hC : Cone (a.radial (Γ u)) := hw s (win s hs').2 u (win u hu').2 (hF a ha hza)
          ((hr s (win s hs').1).2 u (win u hu').1 hlt)
        exact fun b hb hzb => hinv ha hb (hr u (win u hu').1).1 hzb hC
      · exact hF
  · intro s hs hT'
    rcases lt_trichotomy s α with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr (heq ▸ hαT)
    right
    intro a ha hza
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hu : ContinuousWithinAt (fun t => a.radial (Γ t)) (Icc 0 1) s :=
      (a.radialChart.continuousAt (a.mem_radialChart_source hza)).comp_continuousWithinAt
        (hc s hs')
    have hsub : Ioo α s ⊆ Icc (0 : ℝ) 1 := fun t ht => ⟨hα.1.trans ht.1.le, ht.2.le.trans hs.2⟩
    haveI : (𝓝[Ioo α s] s).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hgt]; infer_instance
    refine hCcl.mem_of_tendsto (hu.mono hsub).tendsto ?_
    have hsrc : ∀ᶠ t in 𝓝[Ioo α s] s, Γ t ∈ (a.kConeChart κ).source :=
      ((hc s hs').mono hsub).tendsto.eventually ((a.kConeChart κ).open_source.mem_nhds hza)
    filter_upwards [hsrc, self_mem_nhdsWithin] with t h1 h2
    rcases hT' t ⟨hα.1.trans h2.1.le, h2.2⟩ with h | h
    · exact absurd h2.1 (not_lt.2 h.le)
    · exact h a ha h1


/-- **No closed causal curve of `e(Σ)` passes through the vertex** (every `κ`): leaving the vertex
it is in the closed future cone (the clause) and trapped there, arriving it is in the closed past
cone; a closed curve would have every regular point in both, so it would sit at the vertex. -/
theorem not_isClosedVCurve_vertex (κ : ℝ) {γ : ℝ → Susp S} (hγ : B.IsClosedVCurve κ (KLe κ) γ) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Susp.O : Set (Susp S)) := by
  obtain ⟨⟨hc, hreg, hsing⟩, h01, s₁, hs₁, s₂, hs₂, hne⟩ := hγ
  intro s₀ hs₀ hO₀
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcov : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (Susp.O : Set (Susp S)) ∨
      ∃ a ∈ B.atlas, γ s ∈ (a.kConeChart κ).source := by
    intro s hs
    by_cases h : γ s ∈ (B.kSuspStructure κ).sing
    · exact Or.inl (hsing s hs h).1
    · right
      rw [← mem_compl_iff, ← (B.kSuspStructure κ).support_eq] at h
      obtain ⟨_, ⟨a, ha, rfl⟩, hz⟩ := mem_support.1 h
      exact ⟨a, ha, hz⟩
  have hregA : ∀ t, ∀ a ∈ B.atlas, γ t ∈ (a.kConeChart κ).source →
      γ t ∉ (B.kSuspStructure κ).sing := fun t a ha hz h => by
    have : γ t ∈ support (B.kSuspStructure κ).atlas := mem_support.2 ⟨_, ⟨a, ha, rfl⟩, hz⟩
    rw [(B.kSuspStructure κ).support_eq] at this
    exact this h
  have hread : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ B.atlas, γ s ∈ (a.kConeChart κ).source →
      ∃ δ > 0, ∀ s₁ ∈ parWin s δ, γ s₁ ∈ (a.kConeChart κ).source ∧ ∀ s₂ ∈ parWin s δ, s₁ < s₂ →
        KLe κ (kStraight κ (a.radial (γ s₁))) (kStraight κ (a.radial (γ s₂))) :=
    fun s hs a ha hz => B.exists_read_of_regClause hc hs (hreg s hs (hregA s a ha hz))
      (fun g {_} ha' b => kle_smul_iff g ha' b) ha hz
  have hvc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (Susp.O : Set (Susp S)) → ∃ δ > 0,
      ∀ t ∈ parWin s δ, ∀ a ∈ B.atlas, γ t ∈ (a.kConeChart κ).source →
        (s < t → KLe κ (kBase 2) (kStraight κ (a.radial (γ t)))) ∧
        (t < s → KLe κ (kStraight κ (a.radial (γ t))) (kBase 2)) := by
    intro s hs hO
    obtain ⟨-, δ, hδ, hv⟩ := hsing s hs (Or.inl hO)
    have hsW : s ∈ parWin s δ := ⟨⟨by linarith, by linarith⟩, hs⟩
    refine ⟨δ, hδ, fun t ht a ha hz => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
    · have := hv s hsW t ht hlt (Or.inl hO) _ _ (Or.inr ⟨hO, rfl⟩)
        (Or.inl ⟨hregA t a ha hz, a, ha, hz, rfl⟩)
      rwa [LiftedChart.coe_kConeChart] at this
    · have := hv t ht s hsW hlt (Or.inr hO) _ _ (Or.inl ⟨hregA t a ha hz, a, ha, hz, rfl⟩)
        (Or.inr ⟨hO, rfl⟩)
      rwa [LiftedChart.coe_kConeChart] at this
  have hFcl : IsClosed {v : 𝕄 | Causal.Flat.IsFutureCausal v} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le Causal.Flat.continuous_minkQ continuous_const)
  -- the future: from the vertex, then around through `γ 0 = γ 1`
  have fwd : ∀ α ∈ Icc (0 : ℝ) 1, (∀ a ∈ B.atlas, γ α ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (a.radial (γ α))) → ∀ s ∈ Icc (0 : ℝ) 1, α ≤ s →
      ∀ a ∈ B.atlas, γ s ∈ (a.kConeChart κ).source →
        Causal.Flat.IsFutureCausal (a.radial (γ s)) := fun α hα hαT =>
    B.trap_forward κ Causal.Flat.IsFutureCausal (KLe κ) hFcl
      (fun g v => Causal.Flat.lorentz.isFutureCausal_apply_iff g.2)
      (fun v hv hv0 => (eventually_kle_future hv hv0).mono fun p hp h1 h2 => (hp h1 h2).1)
      (fun u h => isFutureCausal_of_kle_kBase_kStraight h) hc hcov hread
      (fun s hs hO => by
        obtain ⟨δ, hδ, h⟩ := hvc s hs hO
        exact ⟨δ, hδ, fun t ht hlt a ha hz => (h t ht a ha hz).1 hlt⟩) hα hαT
  have hvac : ∀ a ∈ B.atlas, γ s₀ ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (a.radial (γ s₀)) := fun a _ hz =>
    absurd hz (notMem_source_of_mem_O hO₀)
  have hF0 : ∀ a ∈ B.atlas, γ 0 ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (a.radial (γ 0)) := by
    rw [h01]; exact fwd s₀ hs₀ hvac 1 h1I hs₀.2
  have hF := fwd 0 h0I hF0
  -- the past: the reversed curve
  have bwd : ∀ α ∈ Icc (0 : ℝ) 1, (∀ a ∈ B.atlas, γ (1 - α) ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (-a.radial (γ (1 - α)))) → ∀ s ∈ Icc (0 : ℝ) 1, α ≤ s →
      ∀ a ∈ B.atlas, γ (1 - s) ∈ (a.kConeChart κ).source →
        Causal.Flat.IsFutureCausal (-a.radial (γ (1 - s))) := fun α hα hαT =>
    B.trap_forward κ (fun v => Causal.Flat.IsFutureCausal (-v)) (fun x y => KLe κ y x)
      (hFcl.preimage continuous_neg)
      (fun g v => by
        show Causal.Flat.IsFutureCausal (-((g : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ↔ Causal.Flat.IsFutureCausal (-v)
        rw [← map_neg]; exact Causal.Flat.lorentz.isFutureCausal_apply_iff g.2)
      (fun v hv hv0 => (eventually_kle_past hv hv0).mono fun p hp h1 h2 => (hp h1 h2).1)
      (fun u h => isFutureCausal_neg_of_kle_kStraight_kBase h) (Γ := fun t => γ (1 - t))
      (hc.comp (continuousOn_const.sub continuousOn_id) hI) (fun t ht => hcov _ (hI t ht))
      (fun t ht a ha hz => by
        obtain ⟨δ, hδ, hr⟩ := hread (1 - t) (hI t ht) a ha hz
        have hm : ∀ x ∈ parWin t δ, 1 - x ∈ parWin (1 - t) δ := fun x hx =>
          ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hI x hx.2⟩
        exact ⟨δ, hδ, fun t₁ h₁ => ⟨(hr _ (hm t₁ h₁)).1, fun t₂ h₂ h12 =>
          (hr _ (hm t₂ h₂)).2 _ (hm t₁ h₁) (by linarith)⟩⟩)
      (fun t ht hO => by
        obtain ⟨δ, hδ, h⟩ := hvc (1 - t) (hI t ht) hO
        refine ⟨δ, hδ, fun t₂ ht₂ hlt a ha hz => (h (1 - t₂) ?_ a ha hz).2 (by linarith)⟩
        exact ⟨⟨by linarith [ht₂.1.2], by linarith [ht₂.1.1]⟩, hI t₂ ht₂.2⟩) hα hαT
  have hvac' : ∀ a ∈ B.atlas, γ (1 - (1 - s₀)) ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (-a.radial (γ (1 - (1 - s₀)))) := fun a _ hz => by
    rw [sub_sub_cancel] at hz
    exact absurd hz (notMem_source_of_mem_O hO₀)
  have hP1 := bwd (1 - s₀) (hI s₀ hs₀) hvac' 1 h1I (by linarith [hs₀.1])
  have hP0 : ∀ a ∈ B.atlas, γ (1 - 0) ∈ (a.kConeChart κ).source →
      Causal.Flat.IsFutureCausal (-a.radial (γ (1 - 0))) := by
    rw [sub_zero, ← h01]
    simpa using hP1
  have hP := bwd 0 h0I hP0
  -- a regular point is in both cones
  have hnc : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Susp.O : Set (Susp S)) := by
    by_contra hn
    push Not at hn
    exact hne (Susp.eq_of_mem_O (hn s₁ hs₁) (hn s₂ hs₂))
  obtain ⟨s, hs, hsO⟩ := hnc
  rcases hcov s hs with h | ⟨a, ha, hz⟩
  · exact hsO h
  have h1 := hF s hs hs.1 a ha hz
  have h2 := hP (1 - s) (hI s hs) (by linarith [hs.2]) a ha (by rw [sub_sub_cancel]; exact hz)
  rw [sub_sub_cancel] at h2
  exact a.radial_ne_zero hz (eq_zero_of_isFutureCausal_neg h1 h2)

/-- **`bbslem:CTC`, « only if », with the vertex**: a closed causal curve of `e(Σ)` meeting the
singular set at most at the vertex projects to a closed causal curve of `Σ ∖ 𝒮` (every `κ`). -/
theorem bbslem_CTC_onlyIf_vertex (κ : ℝ) (h : ∃ γ, B.IsClosedVCurve κ (KLe κ) γ) :
    B.toSingular.HasCCC := by
  obtain ⟨γ, hγ⟩ := h
  have hns : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (B.kSuspStructure κ).sing := fun s hs hsg =>
    B.not_isClosedVCurve_vertex κ hγ s hs (hγ.1.2.2 s hs hsg).1
  exact B.bbslem_CTC_onlyIf_reg κ
    ⟨γ, ⟨⟨hγ.1.1, hγ.1.2.1, fun s hs hl => absurd hl.1 (hns s hs)⟩, hγ.2⟩, hns⟩

end LiftedSingularHSStructure

end CTC

/-! ## 6. Transport to the curve of record -/

section Transport

namespace LiftedSingularHSStructure

variable {S : Type} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-- **The model's curves are curves of record** when the vertex is not a singular-line point (so
an interaction): the vertex clause is witnessed by `e(Σ)` itself. -/
theorem isCurveV_of_isVCurve {κ : ℝ}
    (hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x)
    {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → Susp S} (hγ : B.IsVCurve κ R γ) :
    (B.kSuspStructure κ).IsCurveV R γ := by
  obtain ⟨hc, hreg, hsing⟩ := hγ
  refine ⟨⟨hc, hreg, fun s hs hl => absurd hl (hint _ (hsing s hs hl.1).1)⟩, fun s hs hi => ?_⟩
  obtain ⟨hO, ε, hε, hv⟩ := hsing s hs hi.1
  exact ⟨S, inferInstance, B, OpenPartialHomeomorph.refl _, (B.kSuspStructure κ).isIso_refl, hO,
    ε, hε, fun _ _ => mem_univ _, hv⟩

theorem vChronFuture_subset_chronFutureV {κ : ℝ}
    (hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x)
    (x : Susp S) : B.vChronFuture κ x ⊆ (B.kSuspStructure κ).chronFutureV x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, B.isCurveV_of_isVCurve hint hγ, h0, h1⟩

theorem vChronPast_subset_chronPastV {κ : ℝ}
    (hint : ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x)
    (x : Susp S) : B.vChronPast κ x ⊆ (B.kSuspStructure κ).chronPastV x :=
  fun _ ⟨γ, hγ, h0, h1⟩ => ⟨γ, B.isCurveV_of_isVCurve hint hγ, h0, h1⟩

/-- **With `𝒮 = ∅` the vertex is not a singular-line point**: a germ of `e(𝔢(L))` at its vertex
contains points of the line other than the vertex, and `e(Σ)` has no singular point but the
vertex. -/
theorem not_isSingLinePoint_vertex (hB : B.sing = ∅) (κ : ℝ) :
    ∀ x ∈ (Susp.O : Set (Susp S)), ¬ (B.kSuspStructure κ).IsSingLinePoint x := by
  rintro x hx ⟨-, L, _, C, Δ, φ, hxφ, hφO, hiso⟩
  haveI : Nonempty L := C.nonempty
  obtain ⟨δ, hδ, hball⟩ := (Susp.hasBasis_nhds_O hφO).mem_iff.1
    (φ.open_target.mem_nhds (φ.map_source hxφ))
  set z' : Susp (BiSusp L) := Susp.mk (BiSusp.north L, δ / 2) with hz'
  have hz't : z' ∈ φ.target := hball (show (δ / 2 : ℝ≥0) < δ from half_lt_self hδ)
  have hz's : z' ∈ (Δ.liftedSusp.kSuspStructure κ).sing :=
    Or.inr ⟨(BiSusp.north L, δ / 2), ⟨Or.inl rfl, trivial⟩, rfl⟩
  have hsrc := φ.map_target hz't
  have hφz : φ (φ.symm z') = z' := φ.right_inv hz't
  have hsing : φ.symm z' ∈ (B.kSuspStructure κ).sing := (hiso.1 _ hsrc).1 (hφz.symm ▸ hz's)
  have hO' : φ.symm z' ∈ (Susp.O : Set (Susp S)) := by
    rcases hsing with h | ⟨q, ⟨hq, -⟩, -⟩
    · exact h
    · rw [hB] at hq; exact hq.elim
  rw [Susp.eq_of_mem_O hO' hx] at hφz
  have h0 : z' ∈ (Susp.O : Set (Susp (BiSusp L))) := hφz ▸ hφO
  exact (half_pos hδ).ne' h0

/-- **With `𝒮 = ∅` the vertex is an interaction** (`bbsdef:singline`). -/
theorem isInteraction_vertex (hB : B.sing = ∅) (κ : ℝ) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) : (B.kSuspStructure κ).IsInteraction x :=
  SingularChartStructure.isInteraction_iff.2 ⟨Or.inl hx, B.not_isSingLinePoint_vertex hB κ x hx⟩

/-- **`⊇` of l.1040–1042 for the curves of record**, `𝒮 = ∅`, `κ = −1`. -/
theorem suspCone_subset_chronFutureV (hB : B.sing = ∅) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    suspCone (B.hypRegion true) ⊆ (B.kSuspStructure (-1)).chronFutureV x := fun y hy =>
  B.vChronFuture_subset_chronFutureV (B.not_isSingLinePoint_vertex hB (-1)) x
    (by rw [B.vChronFuture_vertex hx]; exact hy)

theorem suspCone_subset_chronPastV (hB : B.sing = ∅) {x : Susp S}
    (hx : x ∈ (Susp.O : Set (Susp S))) :
    suspCone (B.hypRegion false) ⊆ (B.kSuspStructure (-1)).chronPastV x := fun y hy =>
  B.vChronPast_subset_chronPastV (B.not_isSingLinePoint_vertex hB (-1)) x
    (by rw [B.vChronPast_vertex hx]; exact hy)

end LiftedSingularHSStructure

end Transport

/-! ## 7. Instances -/

section Instances

/-- **The instance `e(HS²)`** (`𝒮 = ∅`, `κ = −1`): its vertex is an interaction, `[pole, 1]` is
reached from it by a time-like curve of record (the vertex clause witnessed), and the model
future of the vertex is `e(ℍ⁺(HS²))`. -/
theorem exists_hs2_vertex_clause :
    ∃ x : Susp (HS 2), x ∈ (Susp.O : Set (Susp (HS 2))) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).IsInteraction x ∧
      Susp.mk (HS.pole 2, 1) ∈ (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).chronFutureV x ∧
      LiftedSingularHSStructure.hs2.vChronFuture (-1) x =
        suspCone (LiftedSingularHSStructure.hs2.hypRegion true) := by
  have hx : Susp.mk (HS.pole 2, 0) ∈ (Susp.O : Set (Susp (HS 2))) := rfl
  have hB : LiftedSingularHSStructure.hs2.sing = ∅ := rfl
  refine ⟨_, hx, LiftedSingularHSStructure.hs2.isInteraction_vertex hB (-1) hx,
    LiftedSingularHSStructure.hs2.suspCone_subset_chronFutureV hB hx
      ⟨(HS.pole 2, 1), ⟨⟨notMem_empty _, fun a ha _ => ?_⟩, show (0 : ℝ≥0) < 1 from one_pos⟩, rfl⟩,
    LiftedSingularHSStructure.hs2.vChronFuture_vertex hx⟩
  rw [mem_singleton_iff.1 ha]
  exact ⟨by simp [LiftedChart.hs2, HS.pole], minkQ_pole_neg⟩

/-- **A crossing instance** (`e(HS²)`, `κ = −1`): the past radial ray over `−pole` into the vertex
followed by the future radial ray over `pole` out of it, `s ↦ Ξ₋₁((2s − 1) pole)` in the chart, is
a time-like curve of record crossing the vertex at the interior parameter `s = 1/2`, where the
vertex is an interaction and the vertex clause is witnessed. As in `exists_hs2_vertex_clause`, the
vertex of `e(HS²)` is an interaction in Lean's sense only (`kSuspStructure` declares it singular);
for the paper it is a regular point (l.1028–1030). -/
theorem exists_hs2_crossing :
    ∃ γ : ℝ → Susp (HS 2),
      (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).IsCurveV (KLt (-1)) γ ∧
      γ 0 = Susp.mk (-HS.pole 2, 1) ∧ γ 1 = Susp.mk (HS.pole 2, 1) ∧
      γ (1 / 2) ∈ (Susp.O : Set (Susp (HS 2))) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).IsInteraction (γ (1 / 2)) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure (-1)).VertexClause (KLt (-1)) γ (1 / 2) := by
  set B := LiftedSingularHSStructure.hs2 with hBdef
  set a := LiftedChart.hs2 with hadef
  have ha : a ∈ B.atlas := rfl
  have hB : B.sing = ∅ := rfl
  set p : 𝕄 := ((HS.pole 2 : HS 2) : 𝕄) with hp
  have hw : Causal.Flat.IsFutureTimelike p := ⟨by simp [p, HS.pole], minkQ_pole_neg⟩
  set γ : ℝ → Susp (HS 2) := fun s => if s ≤ 1 / 2 then Susp.mk (-HS.pole 2, Real.toNNReal (1 - 2 * s))
    else Susp.mk (HS.pole 2, Real.toNNReal (2 * s - 1)) with hγdef
  have hγc : Continuous γ := by
    refine Continuous.if_le (Susp.continuous_mk.comp (continuous_const.prodMk
      (continuous_real_toNNReal.comp (by fun_prop)))) (Susp.continuous_mk.comp
      (continuous_const.prodMk (continuous_real_toNNReal.comp (by fun_prop)))) continuous_id
      continuous_const fun x hx => ?_
    refine Susp.eq_of_mem_O ?_ ?_
    · show Real.toNNReal (1 - 2 * x) = 0; rw [hx]; norm_num
    · show Real.toNNReal (2 * x - 1) = 0; rw [hx]; norm_num
  -- the chart value along the whole curve
  have hval : ∀ s, (a.kConeChart (-1) (γ s) : KAmb 2) = kStraight (-1) ((2 * s - 1) • p) := by
    intro s
    rw [LiftedChart.coe_kConeChart]
    congr 1
    simp only [γ]
    split_ifs with h
    · rw [LiftedChart.radial_mk, Real.coe_toNNReal _ (by linarith)]
      show (1 - 2 * s) • ((-HS.pole 2 : HS 2) : 𝕄) = _
      rw [coe_neg_sphere, smul_neg, ← neg_smul]; congr 1; ring
    · rw [LiftedChart.radial_mk, Real.coe_toNNReal _ (by linarith)]; rfl
  have hO_iff : ∀ s, γ s ∈ (Susp.O : Set (Susp (HS 2))) → s = 1 / 2 := by
    intro s h
    have h' : (γ s).r = 0 := h
    simp only [γ] at h'
    split_ifs at h' with hs
    · rw [Susp.r_mk, Real.toNNReal_eq_zero] at h'; linarith
    · rw [Susp.r_mk, Real.toNNReal_eq_zero] at h'; linarith
  have hsing_iff : ∀ s, γ s ∈ (B.kSuspStructure (-1)).sing → γ s ∈ (Susp.O : Set (Susp (HS 2))) := by
    intro s h
    rcases h with h | ⟨q, ⟨hq, -⟩, -⟩
    · exact h
    · rw [hB] at hq; exact hq.elim
  have hsrc : ∀ s, s ≠ 1 / 2 → γ s ∈ (a.kConeChart (-1)).source := by
    intro s hs
    rw [LiftedChart.kConeChart_source]
    simp only [γ]
    split_ifs with h
    · have hlt : s < 1 / 2 := lt_of_le_of_ne h hs
      exact ⟨(-HS.pole 2, Real.toNNReal (1 - 2 * s)), ⟨trivial,
        show (0 : ℝ≥0) < Real.toNNReal (1 - 2 * s) from Real.toNNReal_pos.2 (by linarith)⟩, rfl⟩
    · push Not at h
      exact ⟨(HS.pole 2, Real.toNNReal (2 * s - 1)), ⟨trivial,
        show (0 : ℝ≥0) < Real.toNNReal (2 * s - 1) from Real.toNNReal_pos.2 (by linarith)⟩, rfl⟩
  have hdv : ∀ s q, B.IsVDevVal (-1) (γ s) q → q = kStraight (-1) ((2 * s - 1) • p) := by
    intro s q hq
    rcases hq with ⟨-, a', ha', -, rfl⟩ | ⟨hO, rfl⟩
    · rw [mem_singleton_iff.1 ha']; exact hval s
    · rw [hO_iff s hO]; norm_num
  have hklt : ∀ s₁ s₂ : ℝ, s₁ < s₂ → 0 ≤ (2 * s₁ - 1) * (2 * s₂ - 1) →
      KLt (-1) (kStraight (-1) ((2 * s₁ - 1) • p)) (kStraight (-1) ((2 * s₂ - 1) • p)) :=
    fun s₁ s₂ h12 h0 => klt_kStraight_smul hw (by linarith) h0
  have hV : B.IsVCurve (-1) (KLt (-1)) γ := by
    refine ⟨hγc.continuousOn, fun s hs hreg => ?_, fun s hs hsg => ?_⟩
    · have hne : s ≠ 1 / 2 := fun h => hreg (Or.inl (by
        show (γ s).r = 0
        simp only [γ, h]; norm_num))
      refine ⟨a.kConeChart (-1), ⟨a, ha, rfl⟩, |s - 1 / 2|, abs_pos.2 (sub_ne_zero.2 hne),
        fun s₁ h₁ => ?_⟩
      have hside : ∀ t ∈ parWin s |s - 1 / 2|, 0 < (2 * t - 1) * (2 * s - 1) := by
        intro t ht
        have h1 := ht.1.1; have h2 := ht.1.2
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg (by linarith)] at h1 h2; nlinarith
        · rw [abs_of_pos (by linarith)] at h1 h2; nlinarith
      have hne' : ∀ t ∈ parWin s |s - 1 / 2|, t ≠ 1 / 2 := fun t ht h => by
        have := hside t ht; rw [h] at this; norm_num at this
      refine ⟨hsrc s₁ (hne' s₁ h₁), fun s₂ h₂ h12 => ?_⟩
      rw [hval, hval]
      refine hklt s₁ s₂ h12 ?_
      have e1 := hside s₁ h₁; have e2 := hside s₂ h₂
      have : 0 < (2 * s - 1) ^ 2 := by
        have : 2 * s - 1 ≠ 0 := fun h => hne (by linarith)
        positivity
      nlinarith [mul_pos e1 e2]
    · have hO := hsing_iff s hsg
      refine ⟨hO, 1, one_pos, fun s₁ h₁ s₂ h₂ h12 hone q₁ q₂ hq₁ hq₂ => ?_⟩
      rw [hdv s₁ q₁ hq₁, hdv s₂ q₂ hq₂]
      refine hklt s₁ s₂ h12 ?_
      rcases hone with h | h
      · rw [hO_iff s₁ h]; norm_num
      · rw [hO_iff s₂ h]; norm_num
  have hcv := B.isCurveV_of_isVCurve (B.not_isSingLinePoint_vertex hB (-1)) hV
  have hOh : γ (1 / 2) ∈ (Susp.O : Set (Susp (HS 2))) := by
    show (γ (1 / 2)).r = 0
    simp only [γ]; norm_num
  have hI := B.isInteraction_vertex hB (-1) hOh
  refine ⟨γ, hcv, ?_, ?_, hOh, hI, hcv.2 _ ⟨by norm_num, by norm_num⟩ hI⟩
  · simp only [γ]; norm_num
  · simp only [γ]; norm_num

end Instances

end GX

